module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae san Kim, "Probabilistic
   bivariate Bell polynomials", arXiv:2403.16670, https://arxiv.org/abs/2403.16670. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.RBell
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.Moments.IntegrableExpMul
public import Mathlib.RingTheory.Polynomial.Pochhammer

import Mathlib.Data.Fin.VecNotation
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.MGFAnalytic
import Papers.arxiv_2403_16670.AnalyticCalculus

/-!
# Probabilistic Stirling Numbers and Classical Bivariate Bell Polynomials

This module formalizes the Section 1 preliminaries of Kim and Kim's paper *Probabilistic bivariate
Bell polynomials* (`arXiv:2403.16670`):

- The classical bivariate Bell polynomials `bivarBell` (`\eqref{7}`) and bivariate $r$-Bell
  polynomials `bivarRBell` (`\eqref{8}`), together with their `x / y` limits as `y → 0`.
- The canonical infinite-product probability space `copyMeasure Y μ` on `ℕ → ℝ` and partial sums
  `copyPartialSum`, proving law invariance across arbitrary sequences of mutually independent copies
  of `Y` (`integral_comp_eq_integral_copyMeasure`).
- Probabilistic Stirling numbers of the second kind `probStirlingSecond` (`\eqref{12}`),
  probabilistic Bell polynomials `probBell` (`\eqref{13}`), probabilistic $r$-Stirling numbers of
  the second kind `probRStirlingSecond` (`\eqref{14}`), and probabilistic $r$-Bell polynomials
  `probRBell` (`\eqref{15}`), together with their `Y = 1` reductions and MGF derivative identities.

## Main declarations

- `Papers.arxiv_2403_16670.bivarBell`, `Papers.arxiv_2403_16670.bivarRBell`,
  `Papers.arxiv_2403_16670.tendsto_bivarBell_div_zero`,
  `Papers.arxiv_2403_16670.tendsto_bivarRBell_div_zero`: classical bivariate Bell and
  $r$-Bell polynomials and their univariate Touchard / $r$-Bell limits.
- `Papers.arxiv_2403_16670.copyMeasure`, `Papers.arxiv_2403_16670.copyPartialSum`,
  `Papers.arxiv_2403_16670.integral_comp_eq_integral_copyMeasure`,
  `Papers.arxiv_2403_16670.mgf_copyPartialSum`: canonical i.i.d. product model and
  partial-sum moment-generating identities.
- `Papers.arxiv_2403_16670.probStirlingSecond`, `Papers.arxiv_2403_16670.probBell`,
  `Papers.arxiv_2403_16670.probRStirlingSecond`, `Papers.arxiv_2403_16670.probRBell`:
  probabilistic Stirling numbers and Bell polynomials, `Y = 1` specializations, and MGF
  iterated-derivative evaluations `iteratedDeriv_mgf_sub_one_pow_zero` and
  `iteratedDeriv_mgf_sub_one_pow_mul_exp_zero`.
- `Papers.arxiv_2403_16670.iteratedDeriv_fin_prod_mgf_zero` and
  `Papers.arxiv_2403_16670.iteratedDeriv_exp_mul_fin_prod_mgf_zero`: mixed moment identities for
  partial sums and coordinate products of independent copies.

## Source correspondence

- `\eqref{1}`–`\eqref{2}`, `\eqref{7}`–`\eqref{8}`, and unnumbered limit after `\eqref{8}` in
  Section 1 of `main.tex` (`arXiv:2403.16670`).
- `\eqref{12}`–`\eqref{15}` and unnumbered `Y = 1` remarks in Section 1 of
  `main.tex` (`arXiv:2403.16670`).

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped Nat Topology

namespace Papers.arxiv_2403_16670

section ClassicalBivariate

/-- The classical bivariate Bell polynomial
$\phi_n(x, y) = \sum_{k=0}^n \genfrac{\{}{\}}{0pt}{}{n}{k} (x)_k y^k$
over a commutative ring `R`. -/
noncomputable def bivarBell {R : Type*} [CommRing R] (n : ℕ) (x y : R) : R :=
  ∑ k ∈ Finset.range (n + 1),
    (n.stirlingSecond k : R) * (descPochhammer R k).eval x * y ^ k

/-- Definitional unfolding of `bivarBell`. -/
theorem bivarBell_def {R : Type*} [CommRing R] (n : ℕ) (x y : R) :
    bivarBell n x y =
      ∑ k ∈ Finset.range (n + 1),
        (n.stirlingSecond k : R) * (descPochhammer R k).eval x * y ^ k := by
  unfold bivarBell
  rfl

/-- Base evaluation `bivarBell 0 x y = 1`. -/
@[simp]
theorem bivarBell_zero {R : Type*} [CommRing R] (x y : R) : bivarBell 0 x y = 1 := by
  simp [bivarBell_def]

/-- Evaluation at `y = 1` recovers `x ^ n`. -/
@[simp]
theorem bivarBell_one_right {R : Type*} [CommRing R] (n : ℕ) (x : R) :
    bivarBell n x 1 = x ^ n := by
  rw [bivarBell_def]
  have h := add_pow_eq_sum_rStirlingSecond_mul_descPochhammer_eval 0 n x
  simp only [Nat.cast_zero, add_zero, Nat.rStirlingSecond_zero_left] at h
  rw [h]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp

/-- Limit `lim_{y → 0} bivarBell n (x / y) y = touchardBellPoly n x`. -/
theorem tendsto_bivarBell_div_zero (n : ℕ) (x : ℝ) :
    Tendsto (fun y : ℝ ↦ bivarBell n (x / y) y) (𝓝[≠] 0)
      (𝓝 (Combinatorics.touchardBellPoly n x)) := by
  have heq : (fun y : ℝ ↦ bivarBell n (x / y) y) =
      fun y ↦ ∑ k ∈ Finset.range (n + 1),
        (n.stirlingSecond k : ℝ) * ((descPochhammer ℝ k).eval (x / y) * y ^ k) := by
    ext y
    rw [bivarBell_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [heq, Combinatorics.touchardBellPoly_def]
  refine tendsto_finsetSum _ fun k _ ↦ ?_
  exact (tendsto_descPochhammer_div_mul_pow k x).const_mul _

/-- The classical bivariate $r$-Bell polynomial
$\phi_{n, r}(x, y) = \sum_{k=0}^n \genfrac{\{}{\}}{0pt}{}{n+r}{k+r}_r (x)_k y^k$ over a
commutative ring `R`. -/
noncomputable def bivarRBell {R : Type*} [CommRing R] (r n : ℕ) (x y : R) : R :=
  ∑ k ∈ Finset.range (n + 1),
    (Nat.rStirlingSecond r (n + r) (k + r) : R) * (descPochhammer R k).eval x * y ^ k

/-- Definitional unfolding of `bivarRBell`. -/
theorem bivarRBell_def {R : Type*} [CommRing R] (r n : ℕ) (x y : R) :
    bivarRBell r n x y =
      ∑ k ∈ Finset.range (n + 1),
        (Nat.rStirlingSecond r (n + r) (k + r) : R) * (descPochhammer R k).eval x * y ^ k := by
  unfold bivarRBell
  rfl

/-- Specialization at `r = 0`: `bivarRBell 0 n x y = bivarBell n x y`. -/
@[simp]
theorem bivarRBell_zero_left {R : Type*} [CommRing R] (n : ℕ) (x y : R) :
    bivarRBell 0 n x y = bivarBell n x y := by
  simp [bivarRBell_def, bivarBell_def]

/-- Base evaluation `bivarRBell r 0 x y = 1`. -/
@[simp]
theorem bivarRBell_zero_right {R : Type*} [CommRing R] (r : ℕ) (x y : R) :
    bivarRBell r 0 x y = 1 := by
  simp [bivarRBell_def]

/-- Evaluation at `y = 1` recovers `(x + r) ^ n`. -/
@[simp]
theorem bivarRBell_one_right {R : Type*} [CommRing R] (r n : ℕ) (x : R) :
    bivarRBell r n x 1 = (x + (r : R)) ^ n := by
  rw [bivarRBell_def, add_pow_eq_sum_rStirlingSecond_mul_descPochhammer_eval r n x]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp

/-- Limit `lim_{y → 0} bivarRBell r n (x / y) y = rBellPoly r n x`. -/
theorem tendsto_bivarRBell_div_zero (r n : ℕ) (x : ℝ) :
    Tendsto (fun y : ℝ ↦ bivarRBell r n (x / y) y) (𝓝[≠] 0)
      (𝓝 (Combinatorics.rBellPoly r n x)) := by
  have heq : (fun y : ℝ ↦ bivarRBell r n (x / y) y) =
      fun y ↦ ∑ k ∈ Finset.range (n + 1),
        (Nat.rStirlingSecond r (n + r) (k + r) : ℝ) *
          ((descPochhammer ℝ k).eval (x / y) * y ^ k) := by
    ext y
    rw [bivarRBell_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [heq, Combinatorics.rBellPoly_def]
  refine tendsto_finsetSum _ fun k _ ↦ ?_
  exact (tendsto_descPochhammer_div_mul_pow k x).const_mul _

end ClassicalBivariate

section CopySpace

/-- Canonical infinite product probability measure of i.i.d. copies of `Y : Ω → ℝ` under `μ`. -/
noncomputable def copyMeasure {Ω : Type*} [MeasurableSpace Ω] (Y : Ω → ℝ) (μ : Measure Ω) :
    Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ : ℕ ↦ μ.map Y

/-- Definitional unfolding of `copyMeasure`. -/
theorem copyMeasure_def {Ω : Type*} [MeasurableSpace Ω] (Y : Ω → ℝ) (μ : Measure Ω) :
    copyMeasure Y μ = Measure.infinitePi fun _ : ℕ ↦ μ.map Y := by
  unfold copyMeasure
  rfl

/-- Partial sum `S_k = ω 0 + ... + ω (k - 1)` on the canonical sequence space `ℕ → ℝ`. -/
def copyPartialSum (k : ℕ) (ω : ℕ → ℝ) : ℝ :=
  ∑ j ∈ Finset.range k, ω j

/-- Definitional unfolding of `copyPartialSum`. -/
theorem copyPartialSum_def (k : ℕ) (ω : ℕ → ℝ) :
    copyPartialSum k ω = ∑ j ∈ Finset.range k, ω j := by
  unfold copyPartialSum
  rfl

/-- Zeroth partial sum vanishes: `copyPartialSum 0 ω = 0`. -/
@[simp]
theorem copyPartialSum_zero (ω : ℕ → ℝ) : copyPartialSum 0 ω = 0 := by
  simp [copyPartialSum_def]

/-- Successor recurrence for partial sums: `copyPartialSum (k + 1) ω = copyPartialSum k ω + ω k`. -/
theorem copyPartialSum_succ (k : ℕ) (ω : ℕ → ℝ) :
    copyPartialSum (k + 1) ω = copyPartialSum k ω + ω k := by
  simp [copyPartialSum_def, Finset.sum_range_succ]

/-- Measurability of `copyPartialSum k` on `ℕ → ℝ`. -/
@[fun_prop]
theorem measurable_copyPartialSum (k : ℕ) : Measurable (copyPartialSum k) := by
  unfold copyPartialSum
  fun_prop

/-- For a constant random variable `ω ↦ c` under a probability measure `μ`, `copyMeasure` is the
Dirac measure at the constant sequence `fun _ ↦ c`. -/
theorem copyMeasure_const {Ω : Type*} [MeasurableSpace Ω] (c : ℝ) (μ : Measure Ω)
    [IsProbabilityMeasure μ] :
    copyMeasure (fun _ : Ω ↦ c) μ = Measure.dirac (fun _ : ℕ ↦ c) := by
  rw [copyMeasure_def]
  have hmap : μ.map (fun _ : Ω ↦ c) = Measure.dirac c := by
    rw [Measure.map_const, measure_univ, one_smul]
  simp_rw [hmap]
  exact Measure.infinitePi_dirac fun _ ↦ c

/-- The canonical copy measure is a probability measure whenever `μ` is a probability measure. -/
theorem isProbabilityMeasure_copyMeasure {Ω : Type*} [MeasurableSpace Ω] (Y : Ω → ℝ)
    (μ : Measure Ω) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (copyMeasure Y μ) := by
  rw [copyMeasure_def]
  infer_instance

/-- The coordinate projections on `(ℕ → ℝ, copyMeasure Y μ)` are mutually independent. -/
theorem iIndepFun_eval_copyMeasure {Ω : Type*} [MeasurableSpace Ω] {Y : Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] :
    iIndepFun (fun (j : ℕ) (ω : ℕ → ℝ) ↦ ω j) (copyMeasure Y μ) := by
  rw [copyMeasure_def]
  exact iIndepFun_infinitePi (P := fun _ : ℕ ↦ μ.map Y) (X := fun _ x ↦ x)
    fun _ ↦ measurable_id

/-- Each coordinate projection on `(ℕ → ℝ, copyMeasure Y μ)` has the same distribution as `Y`. -/
theorem identDistrib_eval_copyMeasure {Ω : Type*} [MeasurableSpace Ω] {Y : Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hY : AEMeasurable Y μ) (j : ℕ) :
    IdentDistrib (fun ω : ℕ → ℝ ↦ ω j) Y (copyMeasure Y μ) μ := by
  refine ⟨(measurable_pi_apply j).aemeasurable, hY, ?_⟩
  rw [copyMeasure_def, Measure.infinitePi_map_eval]

/-- Any sequence `(Yseq j)` of mutually independent copies of `Y` pushes forward to
`copyMeasure Y μ`. -/
theorem identDistrib_seq_copyMeasure {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {Y : Ω → ℝ} {μ : Measure Ω} {Yseq : ℕ → Ω' → ℝ} {ν : Measure Ω'}
    (hInd : iIndepFun Yseq ν) (hIdent : ∀ j : ℕ, IdentDistrib (Yseq j) Y ν μ) :
    IdentDistrib (fun ω' j ↦ Yseq j ω') id ν (copyMeasure Y μ) := by
  refine ⟨aemeasurable_pi_iff.2 fun j ↦ (hIdent j).aemeasurable_fst, aemeasurable_id, ?_⟩
  rw [hInd.map_fun_eq_infinitePi_map₀' fun j ↦ (hIdent j).aemeasurable_fst, Measure.map_id]
  simp_rw [(hIdent _).map_eq]
  rw [copyMeasure_def]

/-- Law invariance for expectations of measurable functionals of a sequence of independent copies
of `Y`. -/
theorem integral_comp_eq_integral_copyMeasure {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {Y : Ω → ℝ} {μ : Measure Ω} {Yseq : ℕ → Ω' → ℝ} {ν : Measure Ω'}
    (hInd : iIndepFun Yseq ν) (hIdent : ∀ j : ℕ, IdentDistrib (Yseq j) Y ν μ)
    {F : (ℕ → ℝ) → ℝ} (hF : Measurable F) :
    ∫ ω', F (fun j ↦ Yseq j ω') ∂ν = ∫ ω, F ω ∂(copyMeasure Y μ) :=
  ((identDistrib_seq_copyMeasure hInd hIdent).comp hF).integral_eq

/-- The moment-generating function of the `k`-th canonical partial sum equals `mgf Y μ t ^ k`. -/
theorem mgf_copyPartialSum {Ω : Type*} [MeasurableSpace Ω] {Y : Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hY : AEMeasurable Y μ) (k : ℕ) (t : ℝ) :
    mgf (copyPartialSum k) (copyMeasure Y μ) t = mgf Y μ t ^ k := by
  have hind := iIndepFun_eval_copyMeasure (Y := Y) (μ := μ)
  have hsum : copyPartialSum k = ∑ j ∈ Finset.range k, fun ω : ℕ → ℝ ↦ ω j := by
    ext ω
    simp [copyPartialSum_def]
  rw [hsum, hind.mgf_sum (fun j ↦ measurable_pi_apply j) (Finset.range k)]
  have hcongr : ∀ j ∈ Finset.range k,
      mgf (fun ω : ℕ → ℝ ↦ ω j) (copyMeasure Y μ) t = mgf Y μ t := fun j _ ↦
    mgf_congr_of_identDistrib _ _ (identDistrib_eval_copyMeasure hY j) t
  rw [Finset.prod_congr rfl hcongr, Finset.prod_const, Finset.card_range]

/-- If `0 ∈ interior (integrableExpSet Y μ)`, then `0 ∈ interior` of
`integrableExpSet (copyPartialSum k) (copyMeasure Y μ)`. -/
theorem zero_mem_interior_integrableExpSet_copyPartialSum {Ω : Type*} [MeasurableSpace Ω]
    {Y : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hY : 0 ∈ interior (integrableExpSet Y μ)) (k : ℕ) :
    0 ∈ interior (integrableExpSet (copyPartialSum k) (copyMeasure Y μ)) := by
  have hYm := aemeasurable_of_mem_interior_integrableExpSet hY
  have _ : IsProbabilityMeasure (copyMeasure Y μ) := isProbabilityMeasure_copyMeasure Y μ
  have hind := iIndepFun_eval_copyMeasure (Y := Y) (μ := μ)
  obtain ⟨U, hUsub, hUopen, h0U⟩ := mem_interior.mp hY
  refine mem_interior.mpr ⟨U, fun t ht ↦ ?_, hUopen, h0U⟩
  have hsum : copyPartialSum k = ∑ j ∈ Finset.range k, fun ω : ℕ → ℝ ↦ ω j := by
    ext ω
    simp [copyPartialSum_def]
  rw [integrableExpSet, Set.mem_ofPred_eq, hsum]
  refine hind.integrable_exp_mul_sum (fun j ↦ measurable_pi_apply j) fun j _ ↦ ?_
  have hintY : Integrable (fun ω ↦ Real.exp (t * Y ω)) μ := hUsub ht
  have hid : IdentDistrib (fun ω ↦ Real.exp (t * Y ω))
      (fun ω : ℕ → ℝ ↦ Real.exp (t * ω j)) μ (copyMeasure Y μ) :=
    (identDistrib_eval_copyMeasure hYm j).symm.comp (measurable_id.const_mul t).exp
  exact hid.integrable_snd hintY

/-- If `0 ∈ interior (integrableExpSet Y μ)`, then `0` also lies in the interior of
`integrableExpSet (fun ω ↦ copyPartialSum k ω + r) (copyMeasure Y μ)`. -/
theorem zero_mem_interior_integrableExpSet_copyPartialSum_add_nat {Ω : Type*} [MeasurableSpace Ω]
    {Y : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hY : 0 ∈ interior (integrableExpSet Y μ)) (k r : ℕ) :
    0 ∈ interior (integrableExpSet (fun ω ↦ copyPartialSum k ω + (r : ℝ)) (copyMeasure Y μ)) := by
  obtain ⟨U, hUsub, hUopen, h0U⟩ :=
    mem_interior.mp (zero_mem_interior_integrableExpSet_copyPartialSum hY k)
  refine mem_interior.mpr ⟨U, fun t ht ↦ ?_, hUopen, h0U⟩
  have hSk : Integrable (fun ω ↦ Real.exp (t * copyPartialSum k ω)) (copyMeasure Y μ) := hUsub ht
  have heq : (fun ω : ℕ → ℝ ↦ Real.exp (t * (copyPartialSum k ω + (r : ℝ)))) =
      fun ω ↦ Real.exp (t * (r : ℝ)) * Real.exp (t * copyPartialSum k ω) := by
    ext ω
    rw [mul_add, Real.exp_add]
    ring
  rw [integrableExpSet, Set.mem_ofPred_eq, heq]
  exact hSk.const_mul _

/-- Iterated derivative of `(mgf Y μ t) ^ k` at `0` equals the `n`-th moment of
`copyPartialSum k`. -/
theorem iteratedDeriv_mgf_pow_zero {Ω : Type*} [MeasurableSpace Ω] {Y : Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hY : 0 ∈ interior (integrableExpSet Y μ)) (n k : ℕ) :
    iteratedDeriv n (fun t ↦ mgf Y μ t ^ k) 0 =
      ∫ ω, copyPartialSum k ω ^ n ∂(copyMeasure Y μ) := by
  have hYm := aemeasurable_of_mem_interior_integrableExpSet hY
  have hfun : (fun t ↦ mgf Y μ t ^ k) = mgf (copyPartialSum k) (copyMeasure Y μ) := by
    ext t
    exact (mgf_copyPartialSum hYm k t).symm
  rw [hfun]
  simpa using iteratedDeriv_mgf_zero (zero_mem_interior_integrableExpSet_copyPartialSum hY k) n

/-- Iterated derivative of `(mgf Y μ t) ^ k * Real.exp (r * t)` at `0` equals
`E[(S_k + r) ^ n]`. -/
theorem iteratedDeriv_mgf_pow_mul_exp_zero {Ω : Type*} [MeasurableSpace Ω] {Y : Ω → ℝ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hY : 0 ∈ interior (integrableExpSet Y μ)) (r n k : ℕ) :
    iteratedDeriv n (fun t ↦ mgf Y μ t ^ k * Real.exp ((r : ℝ) * t)) 0 =
      ∫ ω, (copyPartialSum k ω + (r : ℝ)) ^ n ∂(copyMeasure Y μ) := by
  have hYm := aemeasurable_of_mem_interior_integrableExpSet hY
  have hfun : (fun t ↦ mgf Y μ t ^ k * Real.exp ((r : ℝ) * t)) =
      mgf (fun ω ↦ copyPartialSum k ω + (r : ℝ)) (copyMeasure Y μ) := by
    ext t
    rw [mgf_add_const, mgf_copyPartialSum hYm k t, mul_comm t (r : ℝ)]
  rw [hfun]
  simpa using iteratedDeriv_mgf_zero
    (zero_mem_interior_integrableExpSet_copyPartialSum_add_nat hY k r) n

end CopySpace

section ProbabilisticStirlingAndBell

/-- The probabilistic Stirling number of the second kind associated with `Y`:
$${n \brace k}_Y = \frac{1}{k!} \sum_{i=0}^k \binom{k}{i} (-1)^{k-i} E[S_i^n]$$
for `0 ≤ k ≤ n`, and `0` for `n < k`. -/
noncomputable def probStirlingSecond {Ω : Type*} [MeasurableSpace Ω] (Y : Ω → ℝ)
    (μ : Measure Ω) (n k : ℕ) : ℝ :=
  if k ≤ n then
    (k ! : ℝ)⁻¹ * ∑ i ∈ Finset.range (k + 1),
      (k.choose i : ℝ) * (-1 : ℝ) ^ (k - i) *
        ∫ ω, copyPartialSum i ω ^ n ∂(copyMeasure Y μ)
  else 0

/-- Definitional unfolding of `probStirlingSecond`. -/
theorem probStirlingSecond_def {Ω : Type*} [MeasurableSpace Ω] (Y : Ω → ℝ)
    (μ : Measure Ω) (n k : ℕ) :
    probStirlingSecond Y μ n k =
      if k ≤ n then
        (k ! : ℝ)⁻¹ * ∑ i ∈ Finset.range (k + 1),
          (k.choose i : ℝ) * (-1 : ℝ) ^ (k - i) *
            ∫ ω, copyPartialSum i ω ^ n ∂(copyMeasure Y μ)
      else 0 := by
  unfold probStirlingSecond
  rfl

/-- Vanishing above the diagonal: `probStirlingSecond Y μ n k = 0` for `n < k`. -/
theorem probStirlingSecond_eq_zero_of_lt {Ω : Type*} [MeasurableSpace Ω] (Y : Ω → ℝ)
    (μ : Measure Ω) {n k : ℕ} (h : n < k) : probStirlingSecond Y μ n k = 0 := by
  rw [probStirlingSecond_def]
  split_ifs with hkn
  · omega
  · rfl

/-- Agreement of `probStirlingSecond` with the alternating sum over any i.i.d. sequence of copies
`Yseq`: for `k ≤ n`,
`probStirlingSecond Y μ n k = (k!)⁻¹ * ∑ i, C(k, i) * (-1)^(k-i) * E[(∑_{j < i} Yseq j)^n]`. -/
theorem probStirlingSecond_eq_of_iIndepFun {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {Y : Ω → ℝ} {μ : Measure Ω} {Yseq : ℕ → Ω' → ℝ} {ν : Measure Ω'}
    (hInd : iIndepFun Yseq ν) (hIdent : ∀ j : ℕ, IdentDistrib (Yseq j) Y ν μ)
    {n k : ℕ} (hkn : k ≤ n) :
    probStirlingSecond Y μ n k =
      (k ! : ℝ)⁻¹ * ∑ i ∈ Finset.range (k + 1),
        (k.choose i : ℝ) * (-1 : ℝ) ^ (k - i) *
          ∫ ω', (∑ j ∈ Finset.range i, Yseq j ω') ^ n ∂ν := by
  rw [probStirlingSecond_def]
  split_ifs
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  have hmeas : Measurable (fun ω : ℕ → ℝ ↦ copyPartialSum i ω ^ n) :=
    (measurable_copyPartialSum i).pow_const n
  simpa [copyPartialSum_def] using (integral_comp_eq_integral_copyMeasure hInd hIdent hmeas).symm

/-- Base evaluation `probStirlingSecond Y μ 0 0 = 1` for a probability measure `μ`. -/
@[simp]
theorem probStirlingSecond_zero_zero {Ω : Type*} [MeasurableSpace Ω] (Y : Ω → ℝ)
    (μ : Measure Ω) [IsProbabilityMeasure μ] :
    probStirlingSecond Y μ 0 0 = 1 := by
  have _ : IsProbabilityMeasure (copyMeasure Y μ) := isProbabilityMeasure_copyMeasure Y μ
  simp [probStirlingSecond_def]

/-- Specialization `Y = 1`: `probStirlingSecond (fun _ ↦ 1) μ n k = (n.stirlingSecond k : ℝ)`. -/
theorem probStirlingSecond_const_one {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (n k : ℕ) :
    probStirlingSecond (fun _ : Ω ↦ (1 : ℝ)) μ n k = (n.stirlingSecond k : ℝ) := by
  by_cases hkn : k ≤ n
  · rw [probStirlingSecond_def]
    split_ifs
    rw [copyMeasure_const 1 μ]
    have hint : ∀ i : ℕ,
        ∫ ω : ℕ → ℝ, copyPartialSum i ω ^ n ∂(Measure.dirac fun _ ↦ (1 : ℝ)) = (i : ℝ) ^ n :=
      fun i ↦ by simp [copyPartialSum_def]
    simp_rw [hint]
    have halt := Nat.factorial_mul_rStirlingSecond_eq_alternating_sum 0 n k
    rw [Nat.rStirlingSecond_zero_left] at halt
    have haltR : ((k ! * n.stirlingSecond k : ℕ) : ℝ) =
        ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (-1 : ℝ) ^ (k - i) * (i : ℝ) ^ n := by
      have hz := congrArg (algebraMap ℤ ℝ) halt
      simpa [mul_comm, mul_left_comm, mul_assoc] using hz
    rw [← haltR, Nat.cast_mul, ← mul_assoc,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), one_mul]
  · have hlt : n < k := by omega
    rw [probStirlingSecond_eq_zero_of_lt _ _ hlt, Nat.stirlingSecond_eq_zero_of_lt hlt,
      Nat.cast_zero]

/-- For `0 ∈ interior (integrableExpSet Y μ)`, the `n`-th derivative of `(mgf Y μ t - 1) ^ k` at
`0` equals `k! * probStirlingSecond Y μ n k` for all `n, k : ℕ`. -/
theorem iteratedDeriv_mgf_sub_one_pow_zero {Ω : Type*} [MeasurableSpace Ω] {Y : Ω → ℝ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hY : 0 ∈ interior (integrableExpSet Y μ)) (n k : ℕ) :
    iteratedDeriv n (fun t ↦ (mgf Y μ t - 1) ^ k) 0 =
      (k ! : ℝ) * probStirlingSecond Y μ n k := by
  by_cases hkn : k ≤ n
  · rw [probStirlingSecond_def]
    split_ifs
    have hkf : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    rw [← mul_assoc, mul_inv_cancel₀ hkf, one_mul]
    have hbin : (fun t ↦ (mgf Y μ t - 1) ^ k) =
        fun t ↦ ∑ i ∈ Finset.range (k + 1),
          (k.choose i : ℝ) * (-1 : ℝ) ^ (k - i) * mgf Y μ t ^ i := by
      ext t
      rw [sub_eq_add_neg, add_pow]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    have hcont : ∀ i ∈ Finset.range (k + 1),
        ContDiffAt ℝ n (fun t ↦ (k.choose i : ℝ) * (-1 : ℝ) ^ (k - i) * mgf Y μ t ^ i) 0 := by
      intro i _
      exact (analyticAt_const.mul ((analyticAt_mgf hY).pow i)).contDiffAt
    rw [hbin, iteratedDeriv_fun_sum hcont]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_mgf_pow_zero hY n i]
  · have hlt : n < k := by omega
    rw [probStirlingSecond_eq_zero_of_lt _ _ hlt, mul_zero]
    have hu : ContDiffAt ℝ n (fun t ↦ mgf Y μ t - 1) 0 :=
      ((analyticAt_mgf hY).sub analyticAt_const).contDiffAt
    rw [iteratedDeriv_pow_eq_sum_piAntidiag_pos (by simp) hu]
    refine Finset.sum_eq_zero fun l hl ↦ ?_
    exfalso
    rw [Finset.mem_filter, Finset.mem_piAntidiag] at hl
    have hn : ∑ i : Fin k, l i = n := hl.1.1
    have hle : k ≤ ∑ i : Fin k, l i := by
      calc
        k = ∑ _i : Fin k, 1 := by simp
        _ ≤ ∑ i : Fin k, l i := Finset.sum_le_sum fun i _ ↦ hl.2 i
    omega

/-- Unconditional alternating-sum consistency: for `0 ∈ interior (integrableExpSet Y μ)`, the
alternating sum defining `probStirlingSecond` vanishes automatically when `n < k`. -/
theorem probStirlingSecond_eq_altSum_of_mem_interior {Ω : Type*} [MeasurableSpace Ω] {Y : Ω → ℝ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hY : 0 ∈ interior (integrableExpSet Y μ)) (n k : ℕ) :
    probStirlingSecond Y μ n k =
      (k ! : ℝ)⁻¹ * ∑ i ∈ Finset.range (k + 1),
        (k.choose i : ℝ) * (-1 : ℝ) ^ (k - i) *
          ∫ ω, copyPartialSum i ω ^ n ∂(copyMeasure Y μ) := by
  by_cases hkn : k ≤ n
  · rw [probStirlingSecond_def]
    split_ifs
    rfl
  · have hlt : n < k := by omega
    have hzero : iteratedDeriv n (fun t ↦ (mgf Y μ t - 1) ^ k) 0 = 0 := by
      rw [iteratedDeriv_mgf_sub_one_pow_zero hY n k, probStirlingSecond_eq_zero_of_lt _ _ hlt,
        mul_zero]
    have hbin : (fun t ↦ (mgf Y μ t - 1) ^ k) =
        fun t ↦ ∑ i ∈ Finset.range (k + 1),
          (k.choose i : ℝ) * (-1 : ℝ) ^ (k - i) * mgf Y μ t ^ i := by
      ext t
      rw [sub_eq_add_neg, add_pow]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    have hcont : ∀ i ∈ Finset.range (k + 1),
        ContDiffAt ℝ n (fun t ↦ (k.choose i : ℝ) * (-1 : ℝ) ^ (k - i) * mgf Y μ t ^ i) 0 := by
      intro i _
      exact (analyticAt_const.mul ((analyticAt_mgf hY).pow i)).contDiffAt
    rw [hbin, iteratedDeriv_fun_sum hcont] at hzero
    have hsum : ∑ i ∈ Finset.range (k + 1),
        (k.choose i : ℝ) * (-1 : ℝ) ^ (k - i) *
          ∫ ω, copyPartialSum i ω ^ n ∂(copyMeasure Y μ) = 0 := by
      simpa [iteratedDeriv_const_mul_field, iteratedDeriv_mgf_pow_zero hY n] using hzero
    rw [probStirlingSecond_eq_zero_of_lt _ _ hlt, hsum, mul_zero]

/-- The probabilistic Bell polynomial associated with `Y`:
$\phi_n^Y(x) = \sum_{k=0}^n {n \brace k}_Y x^k$. -/
noncomputable def probBell {Ω : Type*} [MeasurableSpace Ω] (Y : Ω → ℝ) (μ : Measure Ω)
    (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), probStirlingSecond Y μ n k * x ^ k

/-- Definitional unfolding of `probBell`. -/
theorem probBell_def {Ω : Type*} [MeasurableSpace Ω] (Y : Ω → ℝ) (μ : Measure Ω)
    (n : ℕ) (x : ℝ) :
    probBell Y μ n x = ∑ k ∈ Finset.range (n + 1), probStirlingSecond Y μ n k * x ^ k := by
  unfold probBell
  rfl

/-- Base evaluation `probBell Y μ 0 x = 1`. -/
@[simp]
theorem probBell_zero {Ω : Type*} [MeasurableSpace Ω] (Y : Ω → ℝ) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (x : ℝ) :
    probBell Y μ 0 x = 1 := by
  simp [probBell_def]

/-- Specialization `Y = 1`: `probBell (fun _ ↦ 1) μ n x = touchardBellPoly n x`. -/
theorem probBell_const_one {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (n : ℕ) (x : ℝ) :
    probBell (fun _ : Ω ↦ (1 : ℝ)) μ n x = Combinatorics.touchardBellPoly n x := by
  rw [probBell_def, Combinatorics.touchardBellPoly_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [probStirlingSecond_const_one]

/-- The probabilistic $r$-Stirling number of the second kind associated with `Y`:
$${n + r \brace k + r}_{r, Y} = \frac{1}{k!} \sum_{j=0}^k \binom{k}{j} (-1)^{k-j} E[(S_j + r)^n]$$
for `0 ≤ k ≤ n`, and `0` for `n < k`. -/
noncomputable def probRStirlingSecond {Ω : Type*} [MeasurableSpace Ω] (Y : Ω → ℝ)
    (μ : Measure Ω) (r n k : ℕ) : ℝ :=
  if k ≤ n then
    (k ! : ℝ)⁻¹ * ∑ j ∈ Finset.range (k + 1),
      (k.choose j : ℝ) * (-1 : ℝ) ^ (k - j) *
        ∫ ω, (copyPartialSum j ω + (r : ℝ)) ^ n ∂(copyMeasure Y μ)
  else 0

/-- Definitional unfolding of `probRStirlingSecond`. -/
theorem probRStirlingSecond_def {Ω : Type*} [MeasurableSpace Ω] (Y : Ω → ℝ)
    (μ : Measure Ω) (r n k : ℕ) :
    probRStirlingSecond Y μ r n k =
      if k ≤ n then
        (k ! : ℝ)⁻¹ * ∑ j ∈ Finset.range (k + 1),
          (k.choose j : ℝ) * (-1 : ℝ) ^ (k - j) *
            ∫ ω, (copyPartialSum j ω + (r : ℝ)) ^ n ∂(copyMeasure Y μ)
      else 0 := by
  unfold probRStirlingSecond
  rfl

/-- Specialization at `r = 0`: `probRStirlingSecond Y μ 0 n k = probStirlingSecond Y μ n k`. -/
@[simp]
theorem probRStirlingSecond_zero_left {Ω : Type*} [MeasurableSpace Ω] (Y : Ω → ℝ)
    (μ : Measure Ω) (n k : ℕ) :
    probRStirlingSecond Y μ 0 n k = probStirlingSecond Y μ n k := by
  simp [probRStirlingSecond_def, probStirlingSecond_def]

/-- Vanishing above the diagonal: `probRStirlingSecond Y μ r n k = 0` for `n < k`. -/
theorem probRStirlingSecond_eq_zero_of_lt {Ω : Type*} [MeasurableSpace Ω] (Y : Ω → ℝ)
    (μ : Measure Ω) (r : ℕ) {n k : ℕ} (h : n < k) :
    probRStirlingSecond Y μ r n k = 0 := by
  rw [probRStirlingSecond_def]
  split_ifs with hkn
  · omega
  · rfl

/-- Agreement of `probRStirlingSecond` with the alternating sum over any i.i.d. sequence of
copies `Yseq`. -/
theorem probRStirlingSecond_eq_of_iIndepFun {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {Y : Ω → ℝ} {μ : Measure Ω} {Yseq : ℕ → Ω' → ℝ} {ν : Measure Ω'}
    (hInd : iIndepFun Yseq ν) (hIdent : ∀ j : ℕ, IdentDistrib (Yseq j) Y ν μ)
    (r : ℕ) {n k : ℕ} (hkn : k ≤ n) :
    probRStirlingSecond Y μ r n k =
      (k ! : ℝ)⁻¹ * ∑ j ∈ Finset.range (k + 1),
        (k.choose j : ℝ) * (-1 : ℝ) ^ (k - j) *
          ∫ ω', ((∑ m ∈ Finset.range j, Yseq m ω') + (r : ℝ)) ^ n ∂ν := by
  rw [probRStirlingSecond_def]
  split_ifs
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  have hmeas : Measurable (fun ω : ℕ → ℝ ↦ (copyPartialSum j ω + (r : ℝ)) ^ n) :=
    ((measurable_copyPartialSum j).add measurable_const).pow_const n
  simpa [copyPartialSum_def] using (integral_comp_eq_integral_copyMeasure hInd hIdent hmeas).symm

/-- Base evaluation `probRStirlingSecond Y μ r 0 0 = 1` for a probability measure `μ`. -/
@[simp]
theorem probRStirlingSecond_zero_zero {Ω : Type*} [MeasurableSpace Ω] (Y : Ω → ℝ)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (r : ℕ) :
    probRStirlingSecond Y μ r 0 0 = 1 := by
  have _ : IsProbabilityMeasure (copyMeasure Y μ) := isProbabilityMeasure_copyMeasure Y μ
  simp [probRStirlingSecond_def]

/-- Specialization `Y = 1`: `probRStirlingSecond (fun _ ↦ 1) μ r n k =
(Nat.rStirlingSecond r (n + r) (k + r) : ℝ)`. -/
theorem probRStirlingSecond_const_one {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (r n k : ℕ) :
    probRStirlingSecond (fun _ : Ω ↦ (1 : ℝ)) μ r n k =
      (Nat.rStirlingSecond r (n + r) (k + r) : ℝ) := by
  by_cases hkn : k ≤ n
  · rw [probRStirlingSecond_def]
    split_ifs
    rw [copyMeasure_const 1 μ]
    have hint : ∀ j : ℕ,
        ∫ ω : ℕ → ℝ, (copyPartialSum j ω + (r : ℝ)) ^ n ∂(Measure.dirac fun _ ↦ (1 : ℝ)) =
          ((j + r : ℕ) : ℝ) ^ n := fun j ↦ by
      simp [copyPartialSum_def]
    simp_rw [hint]
    have halt := Nat.factorial_mul_rStirlingSecond_eq_alternating_sum r n k
    have haltR : ((k ! * Nat.rStirlingSecond r (n + r) (k + r) : ℕ) : ℝ) =
        ∑ j ∈ Finset.range (k + 1),
          (k.choose j : ℝ) * (-1 : ℝ) ^ (k - j) * ((j + r : ℕ) : ℝ) ^ n := by
      have hz := congrArg (algebraMap ℤ ℝ) halt
      simpa [mul_comm, mul_left_comm, mul_assoc] using hz
    rw [← haltR, Nat.cast_mul, ← mul_assoc,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), one_mul]
  · have hlt : n < k := by omega
    rw [probRStirlingSecond_eq_zero_of_lt _ _ r hlt,
      Nat.rStirlingSecond_eq_zero_of_lt (by omega : n + r < k + r), Nat.cast_zero]

/-- For `0 ∈ interior (integrableExpSet Y μ)`, the `n`-th derivative of
`(mgf Y μ t - 1) ^ k * Real.exp (r * t)` at `0` equals `k! * probRStirlingSecond Y μ r n k`. -/
theorem iteratedDeriv_mgf_sub_one_pow_mul_exp_zero {Ω : Type*} [MeasurableSpace Ω] {Y : Ω → ℝ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hY : 0 ∈ interior (integrableExpSet Y μ)) (r n k : ℕ) :
    iteratedDeriv n (fun t ↦ (mgf Y μ t - 1) ^ k * Real.exp ((r : ℝ) * t)) 0 =
      (k ! : ℝ) * probRStirlingSecond Y μ r n k := by
  by_cases hkn : k ≤ n
  · rw [probRStirlingSecond_def]
    split_ifs
    have hkf : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    rw [← mul_assoc, mul_inv_cancel₀ hkf, one_mul]
    have hbin : (fun t ↦ (mgf Y μ t - 1) ^ k * Real.exp ((r : ℝ) * t)) =
        fun t ↦ ∑ j ∈ Finset.range (k + 1),
          (k.choose j : ℝ) * (-1 : ℝ) ^ (k - j) *
            (mgf Y μ t ^ j * Real.exp ((r : ℝ) * t)) := by
      ext t
      rw [sub_eq_add_neg, add_pow, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have hcont : ∀ j ∈ Finset.range (k + 1),
        ContDiffAt ℝ n
          (fun t ↦ (k.choose j : ℝ) * (-1 : ℝ) ^ (k - j) *
            (mgf Y μ t ^ j * Real.exp ((r : ℝ) * t))) 0 := by
      intro j _
      have hexp : AnalyticAt ℝ (fun t : ℝ ↦ Real.exp ((r : ℝ) * t)) 0 := by fun_prop
      exact (analyticAt_const.mul (((analyticAt_mgf hY).pow j).mul hexp)).contDiffAt
    rw [hbin, iteratedDeriv_fun_sum hcont]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_mgf_pow_mul_exp_zero hY r n j]
  · have hlt : n < k := by omega
    rw [probRStirlingSecond_eq_zero_of_lt _ _ r hlt, mul_zero]
    have hc1 : ContDiffAt ℝ n (fun t ↦ (mgf Y μ t - 1) ^ k) 0 :=
      (((analyticAt_mgf hY).sub analyticAt_const).pow k).contDiffAt
    have hc2 : ContDiffAt ℝ n (fun t : ℝ ↦ Real.exp ((r : ℝ) * t)) 0 := by fun_prop
    rw [show (fun t ↦ (mgf Y μ t - 1) ^ k * Real.exp ((r : ℝ) * t)) =
        (fun t ↦ (mgf Y μ t - 1) ^ k) * (fun t ↦ Real.exp ((r : ℝ) * t)) from rfl]
    rw [iteratedDeriv_mul hc1 hc2]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj_lt : j < k := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hlt
    rw [iteratedDeriv_mgf_sub_one_pow_zero hY j k, probStirlingSecond_eq_zero_of_lt _ _ hj_lt,
      mul_zero, mul_zero, zero_mul]

/-- Binomial relation between `probRStirlingSecond` and `probStirlingSecond`:
$${n+r \brace k+r}_{r, Y} = \sum_{j=0}^n \binom{n}{j} {j \brace k}_Y r^{n-j}.$$ -/
theorem probRStirlingSecond_eq_sum_choose_probStirlingSecond {Ω : Type*} [MeasurableSpace Ω]
    {Y : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hY : 0 ∈ interior (integrableExpSet Y μ)) (r n k : ℕ) :
    probRStirlingSecond Y μ r n k =
      ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℝ) * probStirlingSecond Y μ j k * (r : ℝ) ^ (n - j) := by
  have hkf : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [← mul_right_inj' hkf, ← iteratedDeriv_mgf_sub_one_pow_mul_exp_zero hY r n k, Finset.mul_sum]
  have hc1 : ContDiffAt ℝ n (fun t ↦ (mgf Y μ t - 1) ^ k) 0 :=
    (((analyticAt_mgf hY).sub analyticAt_const).pow k).contDiffAt
  have hc2 : ContDiffAt ℝ n (fun t ↦ Real.exp ((r : ℝ) * t)) 0 := by fun_prop
  rw [show (fun t ↦ (mgf Y μ t - 1) ^ k * Real.exp ((r : ℝ) * t)) =
      (fun t ↦ (mgf Y μ t - 1) ^ k) * (fun t ↦ Real.exp ((r : ℝ) * t)) from rfl]
  rw [iteratedDeriv_mul hc1 hc2]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [iteratedDeriv_mgf_sub_one_pow_zero hY j k, iteratedDeriv_exp_const_mul_zero]
  ring

/-- The probabilistic $r$-Bell polynomial associated with `Y`:
$\phi_{n, r}^Y(x) = \sum_{k=0}^n {n+r \brace k+r}_{r, Y} x^k$. -/
noncomputable def probRBell {Ω : Type*} [MeasurableSpace Ω] (Y : Ω → ℝ) (μ : Measure Ω)
    (r n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), probRStirlingSecond Y μ r n k * x ^ k

/-- Definitional unfolding of `probRBell`. -/
theorem probRBell_def {Ω : Type*} [MeasurableSpace Ω] (Y : Ω → ℝ) (μ : Measure Ω)
    (r n : ℕ) (x : ℝ) :
    probRBell Y μ r n x = ∑ k ∈ Finset.range (n + 1), probRStirlingSecond Y μ r n k * x ^ k := by
  unfold probRBell
  rfl

/-- Specialization at `r = 0`: `probRBell Y μ 0 n x = probBell Y μ n x`. -/
@[simp]
theorem probRBell_zero_left {Ω : Type*} [MeasurableSpace Ω] (Y : Ω → ℝ) (μ : Measure Ω)
    (n : ℕ) (x : ℝ) : probRBell Y μ 0 n x = probBell Y μ n x := by
  simp [probRBell_def, probBell_def]

/-- Base evaluation `probRBell Y μ r 0 x = 1`. -/
@[simp]
theorem probRBell_zero_right {Ω : Type*} [MeasurableSpace Ω] (Y : Ω → ℝ) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (r : ℕ) (x : ℝ) :
    probRBell Y μ r 0 x = 1 := by
  simp [probRBell_def]

/-- Specialization `Y = 1`: `probRBell (fun _ ↦ 1) μ r n x = rBellPoly r n x`. -/
theorem probRBell_const_one {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (r n : ℕ) (x : ℝ) :
    probRBell (fun _ : Ω ↦ (1 : ℝ)) μ r n x = Combinatorics.rBellPoly r n x := by
  rw [probRBell_def, Combinatorics.rBellPoly_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [probRStirlingSecond_const_one]

end ProbabilisticStirlingAndBell

section MixedMoments

private lemma integrable_fin_prod_pow_copyMeasure {Ω : Type*} [MeasurableSpace Ω]
    {Y : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hY : 0 ∈ interior (integrableExpSet Y μ)) {k : ℕ} (m : Fin k → ℕ) :
    Integrable (fun ω : ℕ → ℝ ↦ ∏ i : Fin k, ω i.1 ^ m i) (copyMeasure Y μ) := by
  have hYm := aemeasurable_of_mem_interior_integrableExpSet hY
  have _ : IsProbabilityMeasure (copyMeasure Y μ) := isProbabilityMeasure_copyMeasure Y μ
  have hind : iIndepFun (fun i : Fin k ↦ fun ω : ℕ → ℝ ↦ ω i.1 ^ m i) (copyMeasure Y μ) := by
    have h0 := (iIndepFun_eval_copyMeasure (Y := Y) (μ := μ)).precomp
      (g := (Fin.val : Fin k → ℕ)) Fin.val_injective
    exact h0.comp (fun i x ↦ x ^ m i) fun i ↦ measurable_id.pow_const (m i)
  have hmem : ∀ i : Fin k, Integrable (fun ω : ℕ → ℝ ↦ ω i.1 ^ m i) (copyMeasure Y μ) := by
    intro i
    have hid : IdentDistrib (fun ω ↦ Y ω ^ m i) (fun ω : ℕ → ℝ ↦ ω i.1 ^ m i)
        μ (copyMeasure Y μ) :=
      (identDistrib_eval_copyMeasure hYm i.1).symm.comp (measurable_id.pow_const (m i))
    exact hid.integrable_snd (integrable_pow_of_mem_interior_integrableExpSet hY (m i))
  have hmeas : ∀ i : Fin k, Measurable (fun ω : ℕ → ℝ ↦ ω i.1 ^ m i) := fun i ↦
    (measurable_pi_apply i.1).pow_const (m i)
  suffices hs : ∀ s : Finset (Fin k),
      Integrable (fun ω : ℕ → ℝ ↦ ∏ i ∈ s, ω i.1 ^ m i) (copyMeasure Y μ) from
    hs Finset.univ
  intro s
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s his ih =>
    have heq : (fun ω : ℕ → ℝ ↦ ∏ j ∈ insert i s, ω j.1 ^ m j) =
        (fun ω ↦ ω i.1 ^ m i) * (fun ω ↦ ∏ j ∈ s, ω j.1 ^ m j) := by
      ext ω
      simp [Finset.prod_insert his]
    rw [heq]
    have hfun : (∏ j ∈ s, fun ω : ℕ → ℝ ↦ ω j.1 ^ m j) =
        fun ω : ℕ → ℝ ↦ ∏ j ∈ s, ω j.1 ^ m j := by
      ext ω
      simp
    have hind_is : (fun ω : ℕ → ℝ ↦ ω i.1 ^ m i) ⟂ᵢ[copyMeasure Y μ]
        (fun ω : ℕ → ℝ ↦ ∏ j ∈ s, ω j.1 ^ m j) := by
      rw [← hfun]
      exact (hind.indepFun_finsetProd_of_notMem hmeas his).symm
    exact hind_is.integrable_mul (hmem i) ih

/-- Integrability of mixed moments `(∑_{j < k} Yseq j) ^ q * ∏_{i : Fin k} Yseq i ^ l i`
for any sequence of mutually independent copies of `Y`. -/
theorem integrable_partialSum_pow_mul_prod_pow {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {Y : Ω → ℝ} {μ : Measure Ω} {Yseq : ℕ → Ω' → ℝ} {ν : Measure Ω'}
    [IsProbabilityMeasure μ]
    (hY : 0 ∈ interior (integrableExpSet Y μ))
    (hInd : iIndepFun Yseq ν) (hIdent : ∀ j : ℕ, IdentDistrib (Yseq j) Y ν μ)
    (q : ℕ) {k : ℕ} (l : Fin k → ℕ) :
    Integrable (fun ω' ↦ (∑ j ∈ Finset.range k, Yseq j ω') ^ q *
      ∏ i : Fin k, Yseq i.1 ω' ^ l i) ν := by
  let F : (ℕ → ℝ) → ℝ := fun ω ↦ copyPartialSum k ω ^ q * ∏ i : Fin k, ω i.1 ^ l i
  have hFmeas : Measurable F :=
    ((measurable_copyPartialSum k).pow_const q).mul
      (Finset.measurable_prod _ fun i _ ↦ (measurable_pi_apply i.1).pow_const (l i))
  have hFc : Integrable F (copyMeasure Y μ) := by
    have hpow : ∀ ω : ℕ → ℝ, copyPartialSum k ω ^ q * ∏ i : Fin k, ω i.1 ^ l i =
        ∑ a ∈ Finset.piAntidiag (Finset.univ : Finset (Fin k)) q,
          (Nat.multinomial Finset.univ a : ℝ) * ∏ i : Fin k, ω i.1 ^ (a i + l i) := by
      intro ω
      have hsum : copyPartialSum k ω = ∑ i : Fin k, ω i.1 := by
        simpa [copyPartialSum_def] using (Fin.sum_univ_eq_sum_range (fun j ↦ ω j) k).symm
      rw [hsum, Finset.sum_pow_eq_sum_piAntidiag, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [mul_assoc, ← Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [pow_add]
    simp_rw [F, hpow]
    refine integrable_finsetSum _ fun a _ ↦ ?_
    exact (integrable_fin_prod_pow_copyMeasure hY fun i ↦ a i + l i).const_mul _
  have hid : IdentDistrib (F ∘ fun ω' j ↦ Yseq j ω') F ν (copyMeasure Y μ) :=
    (identDistrib_seq_copyMeasure hInd hIdent).comp hFmeas
  have heq : (fun ω' ↦ (∑ j ∈ Finset.range k, Yseq j ω') ^ q *
      ∏ i : Fin k, Yseq i.1 ω' ^ l i) = F ∘ fun ω' j ↦ Yseq j ω' := by
    ext ω'
    simp [F, copyPartialSum_def]
  rw [heq]
  exact hid.symm.integrable_snd hFc

/-- Mixed moment identity: for any i.i.d. sequence `Yseq` of copies of `Y`,
`iteratedDeriv q (fun t ↦ ∏ i : Fin k, iteratedDeriv (l i) (mgf Y μ) t) 0` equals
`E[S_k ^ q * ∏ i, Yseq i ^ l i]`. -/
theorem iteratedDeriv_fin_prod_mgf_zero {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {Y : Ω → ℝ} {μ : Measure Ω} {Yseq : ℕ → Ω' → ℝ} {ν : Measure Ω'}
    [IsProbabilityMeasure μ]
    (hY : 0 ∈ interior (integrableExpSet Y μ))
    (hInd : iIndepFun Yseq ν) (hIdent : ∀ j : ℕ, IdentDistrib (Yseq j) Y ν μ)
    (q : ℕ) {k : ℕ} (l : Fin k → ℕ) :
    iteratedDeriv q (fun t ↦ ∏ i : Fin k, iteratedDeriv (l i) (mgf Y μ) t) 0 =
      ∫ ω', (∑ j ∈ Finset.range k, Yseq j ω') ^ q * ∏ i : Fin k, Yseq i.1 ω' ^ l i ∂ν := by
  have hYm := aemeasurable_of_mem_interior_integrableExpSet hY
  have _ : IsProbabilityMeasure (copyMeasure Y μ) := isProbabilityMeasure_copyMeasure Y μ
  have hind := iIndepFun_eval_copyMeasure (Y := Y) (μ := μ)
  have hFmeas : Measurable (fun ω : ℕ → ℝ ↦
      copyPartialSum k ω ^ q * ∏ i : Fin k, ω i.1 ^ l i) :=
    ((measurable_copyPartialSum k).pow_const q).mul
      (Finset.measurable_prod _ fun i _ ↦ (measurable_pi_apply i.1).pow_const (l i))
  rw [show (∫ ω', (∑ j ∈ Finset.range k, Yseq j ω') ^ q * ∏ i : Fin k, Yseq i.1 ω' ^ l i ∂ν) =
      ∫ ω, copyPartialSum k ω ^ q * ∏ i : Fin k, ω i.1 ^ l i ∂(copyMeasure Y μ) from by
    simpa [copyPartialSum_def] using integral_comp_eq_integral_copyMeasure hInd hIdent hFmeas]
  have hcont : ∀ i : Fin k, ContDiffAt ℝ q (iteratedDeriv (l i) (mgf Y μ)) 0 := fun i ↦
    (analyticAt_iteratedDeriv_mgf hY (l i)).contDiffAt
  rw [iteratedDeriv_fin_prod _ hcont]
  have hpow : ∀ ω : ℕ → ℝ, copyPartialSum k ω ^ q * ∏ i : Fin k, ω i.1 ^ l i =
      ∑ a ∈ Finset.piAntidiag (Finset.univ : Finset (Fin k)) q,
        (Nat.multinomial Finset.univ a : ℝ) * ∏ i : Fin k, ω i.1 ^ (a i + l i) := by
    intro ω
    have hsum : copyPartialSum k ω = ∑ i : Fin k, ω i.1 := by
      simpa [copyPartialSum_def] using (Fin.sum_univ_eq_sum_range (fun j ↦ ω j) k).symm
    rw [hsum, Finset.sum_pow_eq_sum_piAntidiag, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [pow_add]
  simp_rw [hpow]
  rw [integral_finsetSum _ fun a _ ↦
    (integrable_fin_prod_pow_copyMeasure hY fun i ↦ a i + l i).const_mul _]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [integral_const_mul]
  congr 1
  have hindk : iIndepFun (fun i : Fin k ↦ fun ω : ℕ → ℝ ↦ ω i.1) (copyMeasure Y μ) :=
    hind.precomp (g := (Fin.val : Fin k → ℕ)) Fin.val_injective
  have hae : ∀ i : Fin k, AEMeasurable (fun ω : ℕ → ℝ ↦ ω i.1) (copyMeasure Y μ) := fun i ↦
    (measurable_pi_apply i.1).aemeasurable
  have hprod := hindk.integral_fun_prod_comp (f := fun i x ↦ x ^ (a i + l i)) hae
    (fun i ↦ (measurable_id.pow_const (a i + l i)).aestronglyMeasurable)
  rw [hprod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [iteratedDeriv_add_nat, iteratedDeriv_mgf_zero hY]
  have hid : IdentDistrib (fun ω : ℕ → ℝ ↦ ω i.1 ^ (a i + l i))
      (fun ω ↦ Y ω ^ (a i + l i)) (copyMeasure Y μ) μ :=
    (identDistrib_eval_copyMeasure hYm i.1).comp (measurable_id.pow_const (a i + l i))
  simpa using hid.integral_eq.symm

/-- Shifted mixed moment identity:
`iteratedDeriv q (fun t ↦ Real.exp (r * t) * ∏ i : Fin k, iteratedDeriv (l i) (mgf Y μ) t) 0`
equals `E[(S_k + r) ^ q * ∏ i, Yseq i ^ l i]`. -/
theorem iteratedDeriv_exp_mul_fin_prod_mgf_zero {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {Y : Ω → ℝ} {μ : Measure Ω} {Yseq : ℕ → Ω' → ℝ} {ν : Measure Ω'}
    [IsProbabilityMeasure μ]
    (hY : 0 ∈ interior (integrableExpSet Y μ))
    (hInd : iIndepFun Yseq ν) (hIdent : ∀ j : ℕ, IdentDistrib (Yseq j) Y ν μ)
    (r q : ℕ) {k : ℕ} (l : Fin k → ℕ) :
    iteratedDeriv q
        (fun t ↦ Real.exp ((r : ℝ) * t) * ∏ i : Fin k, iteratedDeriv (l i) (mgf Y μ) t) 0 =
      ∫ ω', ((∑ j ∈ Finset.range k, Yseq j ω') + (r : ℝ)) ^ q *
        ∏ i : Fin k, Yseq i.1 ω' ^ l i ∂ν := by
  have hc1 : ContDiffAt ℝ q (fun t : ℝ ↦ Real.exp ((r : ℝ) * t)) 0 := by fun_prop
  have hc2 : ContDiffAt ℝ q (fun t ↦ ∏ i : Fin k, iteratedDeriv (l i) (mgf Y μ) t) 0 :=
    contDiffAt_prod fun i _ ↦ (analyticAt_iteratedDeriv_mgf hY (l i)).contDiffAt
  rw [show (fun t ↦ Real.exp ((r : ℝ) * t) * ∏ i : Fin k, iteratedDeriv (l i) (mgf Y μ) t) =
      (fun t : ℝ ↦ Real.exp ((r : ℝ) * t)) *
        (fun t ↦ ∏ i : Fin k, iteratedDeriv (l i) (mgf Y μ) t) from rfl]
  rw [iteratedDeriv_mul hc1 hc2]
  have hsum : (fun ω' ↦ ((∑ j ∈ Finset.range k, Yseq j ω') + (r : ℝ)) ^ q *
      ∏ i : Fin k, Yseq i.1 ω' ^ l i) =
      fun ω' ↦ ∑ a ∈ Finset.range (q + 1),
        (q.choose a : ℝ) * (r : ℝ) ^ a *
          ((∑ j ∈ Finset.range k, Yseq j ω') ^ (q - a) * ∏ i : Fin k, Yseq i.1 ω' ^ l i) := by
    ext ω'
    rw [add_comm _ (r : ℝ), add_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    ring
  rw [hsum, integral_finsetSum _ fun a _ ↦
    (integrable_partialSum_pow_mul_prod_pow hY hInd hIdent (q - a) l).const_mul _]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [integral_const_mul, ← iteratedDeriv_fin_prod_mgf_zero hY hInd hIdent (q - a) l,
    iteratedDeriv_exp_const_mul_zero]

end MixedMoments

end Papers.arxiv_2403_16670
