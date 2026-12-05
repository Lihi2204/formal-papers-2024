module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chirag Wadhwa, Laura Lewis, Elham Kashefi,
   Mina Doosti, "Agnostic Process Tomography", arXiv:2410.11957,
   https://arxiv.org/abs/2410.11957, DOI: https://doi.org/10.1103/q2nb-zg9m. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.Finset.Median
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Probability.Product
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Papers.arxiv_2410_11957.Defs
public import Papers.arxiv_2410_11957.UnitaryPauliEstimation
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Median-of-Means and Random Pauli Classical Shadows (Lemma 4, Parts 2 and 3)

This module proves:
1. A general finite-`PMF` Median-of-Means concentration theorem (`pmf_medianOfMeans_simultaneous`)
   for simultaneous estimation of `M` observables with bounded variance `≤ Vmax` using
   `N = K * B` i.i.d. samples (`B ≥ 4 Vmax / ε²`, `K ≥ 8 log(M / δ)`).
2. **Lemma 4, Part 2** (`lemma_4_pauli_k_local`): random Pauli classical shadows estimate `M`
   arbitrary `k`-local Hermitian observables `‖O_i‖_∞ ≤ 1` to error `ε` with probability at least
   `1 - δ` using `N = O(4^k log(M / δ) / ε²)` copies of `ρ`.
3. **Lemma 4, Part 3** (`lemma_4_pauli_k_local_pauli`): random Pauli classical shadows estimate
   `M` `k`-local Pauli observables to error `ε` with probability at least `1 - δ` using
   `N = O(3^k log(M / δ) / ε²)` copies of `ρ`, with explicit `O(k N M)` classical post-processing
   factorization (`pauliShadowObs_pauliStringMatrix_eq_prod_support` and
   `pauliShadowObs_tensorProd_kLocal`).

All proofs are unconditional under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `pmfBatchMean`, `pmfMedianOfMeans`, `pmfBatchedSamples`: Median-of-Means over a general `PMF`.
* `PauliBasis`, `pauliEigenket`, `pauliProj`, `pauliProdProj`, `pauliShadowPMF`: random single-qubit
  Pauli measurement primitive on an `n`-qubit state `ρ`.
* `pauliSnapshot`, `pauliShadowObs`: classical shadow snapshot `⊗_j (3 |b_j⟩⟨b_j| - I)` and
  single-shot observable estimator `Re Tr(O ρ̂)`.

## Main results

* `pmf_medianOfMeans_simultaneous`: general `PMF` Median-of-Means simultaneous error guarantee.
* `pauliShadowObs_expect`: unbiasedness `𝔼[Re Tr(O ρ̂)] = Re Tr(O ρ)`.
* `pauliShadowObs_variance_le_four_pow`: variance bound `≤ 4^k` for `k`-local `‖O‖_∞ ≤ 1`.
* `pauliShadowObs_variance_pauli_le_three_pow`: variance bound `≤ 3^k` for `k`-local Paulis.
* `lemma_4_pauli_k_local`: Lemma 4, Part 2 (`\label{lem:classical-shadows}`, `main.tex:377-384`).
* `lemma_4_pauli_k_local_pauli`: Lemma 4, Part 3 (`\label{lem:classical-shadows}`,
  `main.tex:385-391`).
-/

public section

namespace Papers.arxiv_2410_11957

open Matrix Finset Cslib.Quantum Cslib.Probability
open scoped BigOperators ComplexOrder

/-! ### General finite-`PMF` Median-of-Means concentration -/

/-- Empirical mean of `f` over a single batch of `B` samples. -/
noncomputable def pmfBatchMean {α : Type*} {B : ℕ} (f : α → ℝ) (batch : Fin B → α) : ℝ :=
  (∑ b : Fin B, f (batch b)) / (B : ℝ)

/-- Median-of-Means estimator of `f` over `K` batches of size `B`. -/
noncomputable def pmfMedianOfMeans {α : Type*} {K B : ℕ} (f : α → ℝ)
    (samples : Fin K → Fin B → α) : ℝ :=
  Cslib.median (fun j : Fin K => pmfBatchMean f (samples j))

/-- Distribution of `K` independent batches of `B` i.i.d. draws from `p` (`N = K * B` total). -/
noncomputable def pmfBatchedSamples {α : Type*} [Fintype α] (p : PMF α) (K B : ℕ) :
    PMF (Fin K → Fin B → α) :=
  Cslib.Probability.PMF.pi (fun _ : Fin K => Cslib.Probability.PMF.pi (fun _ : Fin B => p))

/-- Finite union bound in `ℝ` for any `PMF`. -/
theorem pmf_toOuterMeasure_biUnion_toReal_le {α ι : Type*} (p : PMF α) (s : Finset ι)
    (E : ι → Set α) :
    (p.toOuterMeasure (⋃ i ∈ s, E i)).toReal ≤ ∑ i ∈ s, (p.toOuterMeasure (E i)).toReal := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert a t ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (pmf_toOuterMeasure_union_toReal_le p (E a) (⋃ i ∈ t, E i)).trans (by linarith)

/-- Expectation of a product of two observables on distinct coordinates of an i.i.d. `PMF.pi`
factorizes as the product of expectations. -/
private theorem sum_pi_mul_pair_ne {α : Type*} [Fintype α] {B : ℕ} (p : PMF α)
    {i j : Fin B} (hij : i ≠ j) (g1 g2 : α → ℝ) :
    ∑ ω : Fin B → α, (Cslib.Probability.PMF.pi (fun _ : Fin B => p) ω).toReal *
        (g1 (ω i) * g2 (ω j)) =
      (∑ a : α, (p a).toReal * g1 a) * (∑ b : α, (p b).toReal * g2 b) := by
  have hbind : Cslib.Probability.PMF.pi (fun _ : Fin B => p) =
      p.bind (fun a => Cslib.Probability.PMF.pi
        (Function.update (fun _ : Fin B => p) i (PMF.pure a))) :=
    (Cslib.Probability.PMF.pi_bind_update (fun _ : Fin B => p) i).symm
  rw [hbind, Cslib.Probability.PMF.sum_bind_mul]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_assoc]
  congr 1
  let q := Cslib.Probability.PMF.pi (Function.update (fun _ : Fin B => p) i (PMF.pure a))
  have hpt : ∀ ω : Fin B → α, (q ω).toReal * (g1 (ω i) * g2 (ω j)) =
      g1 a * ((q ω).toReal * g2 (ω j)) := by
    intro ω
    by_cases hω : ω i = a
    · rw [hω]; ring
    · have hq0 : q ω = 0 := by
        simp only [q, Cslib.Probability.PMF.pi_apply]
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        rw [Function.update_self]
        exact PMF.pure_apply_of_ne a (ω i) hω
      simp [hq0]
  trans ∑ ω : Fin B → α, g1 a * ((q ω).toReal * g2 (ω j))
  · exact Finset.sum_congr rfl fun ω _ => hpt ω
  · rw [← Finset.mul_sum]
    congr 1
    have heval := Cslib.Probability.PMF.sum_pi_mul_eval
      (Function.update (fun _ : Fin B => p) i (PMF.pure a)) j g2
    have hupd : Function.update (fun _ : Fin B => p) i (PMF.pure a) j = p :=
      Function.update_of_ne (Ne.symm hij) _ _
    rwa [hupd] at heval

/-- Exact variance of a batch mean of `B ≥ 1` i.i.d. samples from `p`:
`Var[bar_f] = Var[f] / B`. -/
theorem pmf_batchMean_variance_eq {α : Type*} [Fintype α] (p : PMF α) (f : α → ℝ)
    {B : ℕ} (hB : 1 ≤ B) :
    let μ := ∑ a : α, (p a).toReal * f a
    let V := ∑ a : α, (p a).toReal * (f a - μ) ^ 2
    ∑ batch : Fin B → α, (Cslib.Probability.PMF.pi (fun _ : Fin B => p) batch).toReal *
        (pmfBatchMean f batch - μ) ^ 2 = V / (B : ℝ) := by
  intro μ V
  have hBpos : (0 : ℝ) < (B : ℝ) := by positivity
  have hBne : (B : ℝ) ≠ 0 := hBpos.ne'
  let g : α → ℝ := fun a => f a - μ
  have hg0 : ∑ a : α, (p a).toReal * g a = 0 := by
    simp only [g, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      Cslib.Probability.PMF.sum_toReal, one_mul]
    exact sub_self μ
  have hdiff : ∀ batch : Fin B → α,
      (pmfBatchMean f batch - μ) ^ 2 =
        (∑ i : Fin B, ∑ j : Fin B, g (batch i) * g (batch j)) / (B : ℝ) ^ 2 := by
    intro batch
    have h1 : pmfBatchMean f batch - μ = (∑ i : Fin B, g (batch i)) / (B : ℝ) := by
      simp only [pmfBatchMean, g, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      field_simp [hBne]
    rw [h1, div_pow, sq, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
  simp_rw [hdiff, mul_div_assoc', ← Finset.sum_div]
  have hswap :
      (∑ batch : Fin B → α, (Cslib.Probability.PMF.pi (fun _ : Fin B => p) batch).toReal *
          ∑ i : Fin B, ∑ j : Fin B, g (batch i) * g (batch j)) =
        ∑ i : Fin B, ∑ j : Fin B, ∑ batch : Fin B → α,
          (Cslib.Probability.PMF.pi (fun _ : Fin B => p) batch).toReal *
            (g (batch i) * g (batch j)) := by
    trans ∑ batch : Fin B → α, ∑ i : Fin B, ∑ j : Fin B,
        (Cslib.Probability.PMF.pi (fun _ : Fin B => p) batch).toReal *
          (g (batch i) * g (batch j))
    · refine Finset.sum_congr rfl fun batch _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
  rw [hswap]
  have hpair : ∀ i j : Fin B,
      (∑ batch : Fin B → α, (Cslib.Probability.PMF.pi (fun _ : Fin B => p) batch).toReal *
          (g (batch i) * g (batch j))) = if i = j then V else 0 := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, ← sq]
      exact Cslib.Probability.PMF.sum_pi_mul_eval (fun _ : Fin B => p) i (fun a => g a ^ 2)
    · rw [ite_eq_right_iff.mpr (fun h => (hij h).elim)]
      rw [sum_pi_mul_pair_ne p hij g g, hg0, mul_zero]
  simp_rw [hpair]
  simp only [Finset.sum_ite_eq Finset.univ, Finset.mem_univ, ↓reduceIte, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hBne]

/-- Chebyshev bound for a single batch mean: if `Var[f] ≤ Vmax` and `B ≥ 4 Vmax / ε²`,
then `Pr[|bar_f - μ| > ε] ≤ 1/4`. -/
theorem pmf_batchMean_chebyshev {α : Type*} [Fintype α] (p : PMF α) (f : α → ℝ)
    {Vmax ε : ℝ} (hε : 0 < ε) {B : ℕ} (hB_pos : 1 ≤ B)
    (hvar : ∑ a : α, (p a).toReal * (f a - ∑ b : α, (p b).toReal * f b) ^ 2 ≤ Vmax)
    (hB : 4 * Vmax / ε ^ 2 ≤ (B : ℝ)) :
    let μ := ∑ a : α, (p a).toReal * f a
    ((Cslib.Probability.PMF.pi (fun _ : Fin B => p)).toOuterMeasure
      {batch | ε < |pmfBatchMean f batch - μ|}).toReal ≤ 1 / 4 := by
  intro μ
  classical
  let q := Cslib.Probability.PMF.pi (fun _ : Fin B => p)
  have hε2 : 0 < ε ^ 2 := by positivity
  have hBpos : (0 : ℝ) < (B : ℝ) := by positivity
  have hmarkov : ε ^ 2 * (q.toOuterMeasure {batch | ε < |pmfBatchMean f batch - μ|}).toReal ≤
      ∑ batch : Fin B → α, (q batch).toReal * (pmfBatchMean f batch - μ) ^ 2 := by
    rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite, Finset.mul_sum]
    refine Finset.sum_le_sum fun batch _ => ?_
    have hqnn : 0 ≤ (q batch).toReal := ENNReal.toReal_nonneg
    by_cases hgt : batch ∈ {batch : Fin B → α | ε < |pmfBatchMean f batch - μ|}
    · simp only [hgt, ↓reduceIte, mul_one]
      have hgt' : ε < |pmfBatchMean f batch - μ| := hgt
      have hsq : ε ^ 2 ≤ (pmfBatchMean f batch - μ) ^ 2 := by
        rw [← sq_abs (pmfBatchMean f batch - μ)]
        nlinarith [abs_nonneg (pmfBatchMean f batch - μ)]
      nlinarith
    · simp only [hgt, ↓reduceIte, mul_zero]
      exact mul_nonneg hqnn (sq_nonneg _)
  have hvar_batch := pmf_batchMean_variance_eq p f hB_pos
  have hVB : (∑ a : α, (p a).toReal * (f a - μ) ^ 2) / (B : ℝ) ≤ ε ^ 2 / 4 := by
    calc
      (∑ a : α, (p a).toReal * (f a - μ) ^ 2) / (B : ℝ)
          ≤ Vmax / (B : ℝ) := div_le_div_of_nonneg_right hvar hBpos.le
      _ ≤ ε ^ 2 / 4 := by
        rw [div_le_div_iff₀ hBpos (by norm_num : (0 : ℝ) < 4)]
        have hmul : 4 * Vmax ≤ (B : ℝ) * ε ^ 2 := by
          exact (div_le_iff₀ hε2).mp hB
        linarith
  have hprod : ε ^ 2 * (q.toOuterMeasure {batch | ε < |pmfBatchMean f batch - μ|}).toReal ≤
      ε ^ 2 * (1 / 4) := by
    linarith
  exact le_of_mul_le_mul_left hprod hε2

/-- Single-observable Median-of-Means exponential tail bound:
if `Var[f] ≤ Vmax`, `B ≥ 4 Vmax / ε²`, and `K ≥ 1`, then
`Pr[|MoM(f) - μ| > ε] ≤ exp(-K / 8)`. -/
theorem pmf_medianOfMeans_tail {α : Type*} [Fintype α] (p : PMF α) (f : α → ℝ)
    {Vmax ε : ℝ} (hε : 0 < ε) {K B : ℕ} (hB_pos : 1 ≤ B)
    (hvar : ∑ a : α, (p a).toReal * (f a - ∑ b : α, (p b).toReal * f b) ^ 2 ≤ Vmax)
    (hB : 4 * Vmax / ε ^ 2 ≤ (B : ℝ)) :
    let μ := ∑ a : α, (p a).toReal * f a
    ((pmfBatchedSamples p K B).toOuterMeasure
      {ω | ε < |pmfMedianOfMeans f ω - μ|}).toReal ≤ Real.exp (-(K : ℝ) / 8) := by
  intro μ
  classical
  let q := Cslib.Probability.PMF.pi (fun _ : Fin B => p)
  let score : (Fin B → α) → ℝ := fun batch =>
    if ε < |pmfBatchMean f batch - μ| then 1 else 0
  have hscore_icc : ∀ (_ : Fin K) (batch : Fin B → α), batch ∈ q.support →
      score batch ∈ Set.Icc (0 : ℝ) 1 := by
    intro _ batch _
    dsimp only [score]
    split_ifs <;> norm_num
  have hmean_score : ∑ batch : Fin B → α, (q batch).toReal * score batch ≤ 1 / 4 := by
    have heq : (q.toOuterMeasure {batch | ε < |pmfBatchMean f batch - μ|}).toReal =
        ∑ batch : Fin B → α, (q batch).toReal * score batch := by
      simpa only [score, Set.mem_ofPred_eq] using
        Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite q
          {batch | ε < |pmfBatchMean f batch - μ|}
    rw [← heq]
    exact pmf_batchMean_chebyshev p f hε hB_pos hvar hB
  have hsub : {ω : Fin K → Fin B → α | ε < |pmfMedianOfMeans f ω - μ|} ⊆
      {ω : Fin K → Fin B → α |
        (∑ _j : Fin K, ∑ batch : Fin B → α, (q batch).toReal * score batch) +
          (Fintype.card (Fin K) : ℝ) * (1 / 4 : ℝ) ≤ ∑ j : Fin K, score (ω j)} := by
    intro ω hω
    change ε < |Cslib.median (fun j : Fin K => pmfBatchMean f (ω j)) - μ| at hω
    have hnot_maj : ¬ (Fintype.card (Fin K) <
        2 * (Finset.univ.filter fun j : Fin K => |pmfBatchMean f (ω j) - μ| ≤ ε).card) := by
      intro hmaj
      have hle := Cslib.abs_median_sub_le hmaj
      linarith
    push Not at hnot_maj
    have hpart := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin K))) (p := fun j => |pmfBatchMean f (ω j) - μ| ≤ ε)
    simp only [Finset.card_univ, Fintype.card_fin, not_le] at hpart hnot_maj
    have hbad_card : K ≤
        2 * (Finset.univ.filter fun j : Fin K => ε < |pmfBatchMean f (ω j) - μ|).card := by
      omega
    have hsum_score : ∑ j : Fin K, score (ω j) =
        ((Finset.univ.filter fun j : Fin K => ε < |pmfBatchMean f (ω j) - μ|).card : ℝ) := by
      simp only [score, Finset.sum_boole]
    have hbad_real : (K : ℝ) / 2 ≤ ∑ j : Fin K, score (ω j) := by
      rw [hsum_score]
      have hcast : (K : ℝ) ≤
          2 * ((Finset.univ.filter fun j : Fin K => ε < |pmfBatchMean f (ω j) - μ|).card : ℝ) := by
        exact_mod_cast hbad_card
      linarith
    have hlhs : (∑ _j : Fin K, ∑ batch : Fin B → α, (q batch).toReal * score batch) +
        (Fintype.card (Fin K) : ℝ) * (1 / 4 : ℝ) ≤ (K : ℝ) / 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hKnn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
      nlinarith
    exact hlhs.trans hbad_real
  have hhoef := Cslib.Probability.PMF.pi_sum_ge_mean_add_card_mul (fun _ : Fin K => q)
    (fun _ => score) hscore_icc (γ := 1 / 4) (by norm_num)
  have hexp : Real.exp (-2 * (Fintype.card (Fin K) : ℝ) * (1 / 4 : ℝ) ^ 2) =
      Real.exp (-(K : ℝ) / 8) := by
    rw [Fintype.card_fin]
    congr 1
    ring
  rw [hexp] at hhoef
  exact (pmf_toOuterMeasure_toReal_mono (pmfBatchedSamples p K B) hsub).trans hhoef

/-- Simultaneous Median-of-Means guarantee over `M` observables:
given any finite `PMF` `p`, `M` functions `f_1, …, f_M : α → ℝ` each having variance `≤ Vmax`,
batch size `B ≥ 4 Vmax / ε²` (`B ≥ 1`), and number of batches `K ≥ 8 log(M / δ)` (`K ≥ 1`),
`N = K * B` i.i.d. draws satisfy `|MoM(f_i) - 𝔼[f_i]| ≤ ε` simultaneously for all `i ∈ Fin M`
with probability at least `1 - δ`. -/
theorem pmf_medianOfMeans_simultaneous {α : Type*} [Fintype α] (p : PMF α)
    {M : ℕ} (f : Fin M → α → ℝ) {Vmax ε δ : ℝ}
    (hvar : ∀ i : Fin M,
      ∑ a : α, (p a).toReal * (f i a - ∑ b : α, (p b).toReal * f i b) ^ 2 ≤ Vmax)
    (hε : 0 < ε) (hδ : 0 < δ) {K B : ℕ} (hB_pos : 1 ≤ B)
    (hB : 4 * Vmax / ε ^ 2 ≤ (B : ℝ)) (hK : 8 * Real.log ((M : ℝ) / δ) ≤ (K : ℝ)) :
    1 - δ ≤ ((pmfBatchedSamples p K B).toOuterMeasure
      {ω | ∀ i : Fin M,
        |pmfMedianOfMeans (f i) ω - ∑ a : α, (p a).toReal * f i a| ≤ ε}).toReal := by
  let π := pmfBatchedSamples p K B
  let good : Set (Fin K → Fin B → α) :=
    {ω | ∀ i : Fin M, |pmfMedianOfMeans (f i) ω - ∑ a : α, (p a).toReal * f i a| ≤ ε}
  by_cases hM : M = 0
  · subst hM
    have hgood_univ : good = Set.univ := by
      ext ω
      simp [good]
    have huniv : (π.toOuterMeasure Set.univ).toReal = 1 := by
      rw [PMF.toOuterMeasure_apply, Set.indicator_univ, π.tsum_coe, ENNReal.toReal_one]
    change 1 - δ ≤ (π.toOuterMeasure good).toReal
    rw [hgood_univ, huniv]
    linarith
  · have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM)
    let bad : Fin M → Set (Fin K → Fin B → α) := fun i =>
      {ω | ε < |pmfMedianOfMeans (f i) ω - ∑ a : α, (p a).toReal * f i a|}
    have hsub : goodᶜ ⊆ ⋃ i ∈ (Finset.univ : Finset (Fin M)), bad i := by
      intro ω hω
      simp only [Set.mem_compl_iff, good, Set.mem_ofPred_eq, not_forall, not_le] at hω
      obtain ⟨i, hi⟩ := hω
      exact Set.mem_biUnion (Finset.mem_univ i) hi
    have htail : ∀ i : Fin M, (π.toOuterMeasure (bad i)).toReal ≤ δ / (M : ℝ) := by
      intro i
      have ht := pmf_medianOfMeans_tail p (f i) hε (K := K) hB_pos (hvar i) hB
      refine ht.trans ?_
      have harg : -(K : ℝ) / 8 ≤ -Real.log ((M : ℝ) / δ) := by linarith
      calc
        Real.exp (-(K : ℝ) / 8) ≤ Real.exp (-Real.log ((M : ℝ) / δ)) :=
          Real.exp_le_exp.mpr harg
        _ = (Real.exp (Real.log ((M : ℝ) / δ)))⁻¹ := Real.exp_neg _
        _ = ((M : ℝ) / δ)⁻¹ := by rw [Real.exp_log (div_pos hMpos hδ)]
        _ = δ / (M : ℝ) := by field_simp [hMpos.ne', hδ.ne']
    have hbad_le : (π.toOuterMeasure goodᶜ).toReal ≤ δ := by
      calc
        (π.toOuterMeasure goodᶜ).toReal
            ≤ (π.toOuterMeasure (⋃ i ∈ (Finset.univ : Finset (Fin M)), bad i)).toReal :=
          pmf_toOuterMeasure_toReal_mono π hsub
        _ ≤ ∑ i : Fin M, (π.toOuterMeasure (bad i)).toReal :=
          pmf_toOuterMeasure_biUnion_toReal_le π Finset.univ bad
        _ ≤ ∑ _i : Fin M, δ / (M : ℝ) := Finset.sum_le_sum fun i _ => htail i
        _ = (M : ℝ) * (δ / (M : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = δ := mul_div_cancel₀ δ hMpos.ne'
    linarith [pmf_toOuterMeasure_compl_add π good]

/-! ### Random single-qubit Pauli measurement primitive and classical shadows -/

/-- The three single-qubit Pauli measurement bases `{X, Y, Z}`. -/
inductive PauliBasis : Type
  /-- Measurement in the Pauli-`X` eigenbasis `{|+⟩, |-⟩}`. -/
  | X
  /-- Measurement in the Pauli-`Y` eigenbasis `{|+i⟩, |-i⟩}`. -/
  | Y
  /-- Measurement in the Pauli-`Z` computational basis `{|0⟩, |1⟩}`. -/
  | Z
  deriving DecidableEq, Repr

instance instFintypePauliBasis : Fintype PauliBasis where
  elems := {.X, .Y, .Z}
  complete := fun B => by cases B <;> simp

@[simp] theorem card_pauliBasis : Fintype.card PauliBasis = 3 := rfl

/-- Embed a measurement basis `{X, Y, Z}` into `Pauli1`. -/
def PauliBasis.toPauli1 : PauliBasis → Pauli1
  | .X => .X
  | .Y => .Y
  | .Z => .Z

/-- Single-qubit unit eigenstate `|b⟩_B` of `σ_B` with eigenvalue `(-1)^b`. -/
noncomputable def pauliEigenket (B : PauliBasis) (b : Bool) : EuclideanSpace ℂ Bool :=
  let c : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
  match B, b with
  | .Z, false => ket false
  | .Z, true => ket true
  | .X, false => WithLp.toLp 2 fun q => if q then c else c
  | .X, true => WithLp.toLp 2 fun q => if q then -c else c
  | .Y, false => WithLp.toLp 2 fun q => if q then Complex.I * c else c
  | .Y, true => WithLp.toLp 2 fun q => if q then -Complex.I * c else c

/-- Rank-1 eigenstate projector `|b⟩_B⟨b|_B = (I + (-1)^b σ_B) / 2`. -/
noncomputable def pauliProj (B : PauliBasis) (b : Bool) : Matrix Bool Bool ℂ :=
  (1 / 2 : ℂ) • (1 + (if b then (-1 : ℂ) else 1) • pauli1Matrix B.toPauli1)

/-- The explicit eigenstate outer product `|b⟩_B⟨b|_B` equals `(I + (-1)^b σ_B) / 2`. -/
theorem pureState_pauliEigenket (B : PauliBasis) (b : Bool) :
    pureState (pauliEigenket B b) = pauliProj B b := by
  have hc2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 = 1 / 2 := by
    rw [sq, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    push_cast
    ring
  cases B <;> cases b <;> ext i j <;> cases i <;> cases j <;>
    simp only [pureState_apply, pauliEigenket, pauliProj, PauliBasis.toPauli1,
      Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, pauli1Matrix_X, pauli1Matrix_Y,
      pauli1Matrix_Z, Cslib.Quantum.pauliX_apply, Cslib.Quantum.pauliY_apply,
      Cslib.Quantum.pauliZ_apply, ket_apply, smul_eq_mul, ↓reduceIte, Bool.true_eq_false,
      Bool.false_eq_true, Bool.not_false, Bool.not_true, star_mul', star_neg, Complex.star_def,
      Complex.conj_ofReal, Complex.conj_I, map_one, map_zero] <;>
    ring_nf <;>
    simp only [hc2, Complex.I_sq] <;>
    ring

/-- Sum of the two single-qubit projectors in basis `B` is the identity. -/
theorem sum_pauliProj (B : PauliBasis) : ∑ b : Bool, pauliProj B b = 1 := by
  rw [Fintype.sum_bool]
  ext i j
  simp only [pauliProj, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    ↓reduceIte, Bool.false_eq_true]
  ring

/-- `n`-qubit product eigenstate `|b⟩_B = ⊗_{j=1}^n |b_j⟩_{B_j}`. -/
noncomputable def pauliProdKet {n : ℕ} (B : Fin n → PauliBasis) (b : Fin n → Bool) :
    EuclideanSpace ℂ (Fin n → Bool) :=
  WithLp.toLp 2 fun u => ∏ j : Fin n, (pauliEigenket (B j) (b j)).ofLp (u j)

/-- `n`-qubit product measurement projector `|b⟩_B⟨b|_B = ⊗_{j=1}^n |b_j⟩_{B_j}⟨b_j|_{B_j}`. -/
noncomputable def pauliProdProj {n : ℕ} (B : Fin n → PauliBasis) (b : Fin n → Bool) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  fun u v => ∏ j : Fin n, pauliProj (B j) (b j) (u j) (v j)

theorem pauliProdProj_eq_pureState {n : ℕ} (B : Fin n → PauliBasis) (b : Fin n → Bool) :
    pauliProdProj B b = pureState (pauliProdKet B b) := by
  ext u v
  simp only [pauliProdProj, pureState_apply, pauliProdKet,
    ← pureState_pauliEigenket, Complex.star_def, map_prod, ← Finset.prod_mul_distrib]

theorem sum_pauliProdProj {n : ℕ} (B : Fin n → PauliBasis) :
    ∑ b : Fin n → Bool, pauliProdProj B b = 1 := by
  ext u v
  simp only [Matrix.sum_apply, pauliProdProj]
  rw [(Fintype.prod_sum (fun j bj => pauliProj (B j) bj (u j) (v j))).symm]
  have h1 : ∀ j : Fin n, ∑ bj : Bool, pauliProj (B j) bj (u j) (v j) =
      (1 : Matrix Bool Bool ℂ) (u j) (v j) := by
    intro j
    rw [← Matrix.sum_apply, sum_pauliProj]
  simp_rw [h1, Matrix.one_apply]
  by_cases h : u = v
  · subst h; simp
  · rw [ite_eq_right_iff.mpr (fun heq => (h heq).elim)]
    have hex : ∃ j : Fin n, u j ≠ v j := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    obtain ⟨j, hj⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

/-- Joint `PMF` of a single random Pauli measurement on an `n`-qubit state `ρ`:
choose `B : Fin n → PauliBasis` uniformly (`1 / 3^n`), then measure `ρ` in the product eigenbasis
`{|b⟩_B}` with Born probability `Tr(ρ |b⟩_B⟨b|_B)`. -/
noncomputable def pauliShadowPMF {n : ℕ} {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hρ : IsDensityMatrix ρ) : PMF ((Fin n → PauliBasis) × (Fin n → Bool)) :=
  PMF.ofFintype
    (fun s => ENNReal.ofReal ((3 : ℝ)⁻¹ ^ n * (ρ * pauliProdProj s.1 s.2).trace.re))
    (by
      have hnn : ∀ s : (Fin n → PauliBasis) × (Fin n → Bool),
          0 ≤ (3 : ℝ)⁻¹ ^ n * (ρ * pauliProdProj s.1 s.2).trace.re := by
        intro ⟨B, b⟩
        rw [pauliProdProj_eq_pureState]
        have htr := (Complex.nonneg_iff.mp
          (hρ.posSemidef.trace_mul_nonneg (posSemidef_pureState (pauliProdKet B b)))).1
        exact mul_nonneg (by positivity) htr
      rw [← ENNReal.ofReal_sum_of_nonneg (fun s _ => hnn s)]
      have hsum : ∑ s : (Fin n → PauliBasis) × (Fin n → Bool),
          (3 : ℝ)⁻¹ ^ n * (ρ * pauliProdProj s.1 s.2).trace.re = 1 := by
        rw [Fintype.sum_prod_type]
        have hB : ∀ B : Fin n → PauliBasis,
            ∑ b : Fin n → Bool, (3 : ℝ)⁻¹ ^ n * (ρ * pauliProdProj B b).trace.re =
              (3 : ℝ)⁻¹ ^ n := by
          intro B
          rw [← Finset.mul_sum, ← Complex.re_sum, ← Matrix.trace_sum, ← Finset.mul_sum,
            sum_pauliProdProj, mul_one, hρ.trace_eq_one, Complex.one_re, mul_one]
        simp_rw [hB]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, card_pauliBasis,
          Fintype.card_fin, nsmul_eq_mul, inv_pow]
        have h3 : (3 : ℝ) ^ n ≠ 0 := by positivity
        push_cast
        field_simp [h3]
      rw [hsum, ENNReal.ofReal_one])

theorem pauliShadowPMF_toReal {n : ℕ} {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hρ : IsDensityMatrix ρ) (B : Fin n → PauliBasis) (b : Fin n → Bool) :
    (pauliShadowPMF hρ (B, b)).toReal =
      (3 : ℝ)⁻¹ ^ n * (ρ * pauliProdProj B b).trace.re := by
  have htr : 0 ≤ (ρ * pauliProdProj B b).trace.re := by
    rw [pauliProdProj_eq_pureState]
    exact (Complex.nonneg_iff.mp
      (hρ.posSemidef.trace_mul_nonneg (posSemidef_pureState (pauliProdKet B b)))).1
  simp only [pauliShadowPMF, PMF.ofFintype_apply]
  exact ENNReal.toReal_ofReal (mul_nonneg (by positivity) htr)

/-- Classical shadow snapshot `ρ̂(B, b) = ⊗_{j=1}^n (3 |b_j⟩_{B_j}⟨b_j|_{B_j} - I)`. -/
noncomputable def pauliSnapshot {n : ℕ} (B : Fin n → PauliBasis) (b : Fin n → Bool) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  fun u v => ∏ j : Fin n, ((3 : ℂ) • pauliProj (B j) (b j) - 1) (u j) (v j)

/-- Single-shot random-Pauli classical shadow estimator `Re Tr(O ρ̂(B, b))`. -/
noncomputable def pauliShadowObs {n : ℕ} (O : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (s : (Fin n → PauliBasis) × (Fin n → Bool)) : ℝ :=
  (O * pauliSnapshot s.1 s.2).trace.re

/-- Single-qubit Pauli shadow factor `Tr(σ_p (3 |b⟩_B⟨b|_B - I))`:
`1` if `p = I`, `3 (-1)^b` if `p = B`, and `0` otherwise. -/
def pauliSingleFactor (p : Pauli1) (B : PauliBasis) (b : Bool) : ℝ :=
  match p with
  | .I => 1
  | _ => if p = B.toPauli1 then (if b then -3 else 3) else 0

private theorem trace_pauli1_mul_snapshot1 (p : Pauli1) (B : PauliBasis) (b : Bool) :
    (pauli1Matrix p * ((3 : ℂ) • pauliProj B b - 1)).trace =
      (pauliSingleFactor p B b : ℂ) := by
  cases p <;> cases B <;> cases b <;>
    simp only [pauliSingleFactor, pauliProj, PauliBasis.toPauli1,
      Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.add_apply, Matrix.one_apply, pauli1Matrix_I, pauli1Matrix_X, pauli1Matrix_Y,
      pauli1Matrix_Z, Cslib.Quantum.pauliX_apply, Cslib.Quantum.pauliY_apply,
      Cslib.Quantum.pauliZ_apply, Fintype.sum_bool, smul_eq_mul,
      ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true, Bool.not_false, Bool.not_true,
      reduceCtorEq] <;>
    push_cast <;>
    ring_nf <;>
    simp only [Complex.I_sq] <;>
    ring

/-- Exact product formula for a Pauli string's classical-shadow estimate:
`Tr(σ_P ρ̂(B, b)) = ∏_{j=1}^n pauliSingleFactor (P j) (B j) (b j)`. -/
theorem trace_pauliStringMatrix_mul_pauliSnapshot {n : ℕ} (P : PauliString n)
    (B : Fin n → PauliBasis) (b : Fin n → Bool) :
    (pauliStringMatrix P * pauliSnapshot B b).trace =
      ((∏ j : Fin n, pauliSingleFactor (P j) (B j) (b j) : ℝ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, pauliStringMatrix_apply, pauliSnapshot]
  trans ∑ u : Fin n → Bool, ∑ v : Fin n → Bool,
      ∏ j : Fin n, (pauli1Matrix (P j) (u j) (v j) *
        ((3 : ℂ) • pauliProj (B j) (b j) - 1) (v j) (u j))
  · refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
      (Finset.prod_mul_distrib).symm
  · have hinner : ∀ u : Fin n → Bool,
        (∑ v : Fin n → Bool, ∏ j : Fin n, (pauli1Matrix (P j) (u j) (v j) *
          ((3 : ℂ) • pauliProj (B j) (b j) - 1) (v j) (u j))) =
        ∏ j : Fin n, ∑ vj : Bool, pauli1Matrix (P j) (u j) vj *
          ((3 : ℂ) • pauliProj (B j) (b j) - 1) vj (u j) :=
      fun u => (Fintype.prod_sum (fun j vj => pauli1Matrix (P j) (u j) vj *
        ((3 : ℂ) • pauliProj (B j) (b j) - 1) vj (u j))).symm
    simp_rw [hinner]
    rw [(Fintype.prod_sum (fun j uj => ∑ vj : Bool, pauli1Matrix (P j) uj vj *
      ((3 : ℂ) • pauliProj (B j) (b j) - 1) vj uj)).symm]
    rw [Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    simpa only [Matrix.trace, Matrix.diag, Matrix.mul_apply] using
      trace_pauli1_mul_snapshot1 (P j) (B j) (b j)

theorem pauliShadowObs_pauliStringMatrix {n : ℕ} (P : PauliString n)
    (B : Fin n → PauliBasis) (b : Fin n → Bool) :
    pauliShadowObs (pauliStringMatrix P) (B, b) =
      ∏ j : Fin n, pauliSingleFactor (P j) (B j) (b j) := by
  rw [pauliShadowObs, trace_pauliStringMatrix_mul_pauliSnapshot, Complex.ofReal_re]

/-- Exact `O(k)` per-snapshot factorization for any `k`-local Pauli string `P`:
evaluating `pauliShadowObs (pauliStringMatrix P) (B, b)` only touches the `≤ k` coordinates
in `pauliSupport P` (`main.tex:388-391`). -/
theorem pauliShadowObs_pauliStringMatrix_eq_prod_support {n : ℕ} (P : PauliString n)
    (B : Fin n → PauliBasis) (b : Fin n → Bool) :
    pauliShadowObs (pauliStringMatrix P) (B, b) =
      ∏ j ∈ pauliSupport P, pauliSingleFactor (P j) (B j) (b j) := by
  rw [pauliShadowObs_pauliStringMatrix]
  symm
  refine Finset.prod_subset (Finset.subset_univ _) fun j _ hj => ?_
  rw [mem_pauliSupport, not_not] at hj
  rw [hj]
  rfl

/-- Exact `O(k)` per-snapshot factorization for any tensor-product `k`-local observable
`O = ⊗_{j ∈ S} localOp_j ⊗ I_{Sᶜ}` (`main.tex:381-384`): evaluating `pauliShadowObs O (B, b)`
only computes `|S| ≤ k` single-qubit `2 × 2` traces. -/
theorem pauliShadowObs_tensorProd_kLocal {n : ℕ} (S : Finset (Fin n))
    (localOp : Fin n → Matrix Bool Bool ℂ)
    (B : Fin n → PauliBasis) (b : Fin n → Bool) :
    let O : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
      fun u v => ∏ j : Fin n, (if j ∈ S then localOp j else 1) (u j) (v j)
    pauliShadowObs O (B, b) =
      (∏ j ∈ S, (localOp j * ((3 : ℂ) • pauliProj (B j) (b j) - 1)).trace).re := by
  intro O
  rw [pauliShadowObs]
  congr 1
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, O]
  trans ∑ u : Fin n → Bool, ∑ v : Fin n → Bool,
      ∏ j : Fin n, ((if j ∈ S then localOp j else 1) (u j) (v j) *
        ((3 : ℂ) • pauliProj (B j) (b j) - 1) (v j) (u j))
  · refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
      (Finset.prod_mul_distrib).symm
  · have hinner : ∀ u : Fin n → Bool,
        (∑ v : Fin n → Bool, ∏ j : Fin n, ((if j ∈ S then localOp j else 1) (u j) (v j) *
          ((3 : ℂ) • pauliProj (B j) (b j) - 1) (v j) (u j))) =
        ∏ j : Fin n, ∑ vj : Bool, (if j ∈ S then localOp j else 1) (u j) vj *
          ((3 : ℂ) • pauliProj (B j) (b j) - 1) vj (u j) :=
      fun u => (Fintype.prod_sum (fun j vj => (if j ∈ S then localOp j else 1) (u j) vj *
        ((3 : ℂ) • pauliProj (B j) (b j) - 1) vj (u j))).symm
    simp_rw [hinner]
    rw [(Fintype.prod_sum (fun j uj => ∑ vj : Bool, (if j ∈ S then localOp j else 1) uj vj *
      ((3 : ℂ) • pauliProj (B j) (b j) - 1) vj uj)).symm]
    trans ∏ j ∈ S, ∑ uj : Bool, ∑ vj : Bool, (if j ∈ S then localOp j else 1) uj vj *
        ((3 : ℂ) • pauliProj (B j) (b j) - 1) vj uj
    · symm
      refine Finset.prod_subset (Finset.subset_univ S) fun j _ hj => ?_
      simp only [hj, ↓reduceIte]
      have htr := trace_pauli1_mul_snapshot1 .I (B j) (b j)
      simpa only [Matrix.trace, Matrix.diag, Matrix.mul_apply, pauli1Matrix_I,
        pauliSingleFactor, Complex.ofReal_one] using htr
    · refine Finset.prod_congr rfl fun j hj => ?_
      simp only [hj, ↓reduceIte]

/-- Expansion of `pauliShadowObs O` in the Pauli basis for any observable `O`. -/
theorem pauliShadowObs_eq_sum_pauliCoeff {n : ℕ}
    (O : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (B : Fin n → PauliBasis) (b : Fin n → Bool) :
    pauliShadowObs O (B, b) =
      ∑ P : PauliString n,
        (pauliCoeff O P).re * ∏ j : Fin n, pauliSingleFactor (P j) (B j) (b j) := by
  rw [pauliShadowObs]
  conv_lhs => rw [pauli_expansion O]
  rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
    trace_pauliStringMatrix_mul_pauliSnapshot, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero]

/-! ### Unbiasedness and variance bounds for random Pauli shadows -/

/-- Single-qubit Pauli shadow reconstruction identity:
`(1 / 3) ∑_{B, b} pauliSingleFactor p B b • |b⟩_B⟨b|_B = σ_p`. -/
private theorem single_pauli_shadow_reconstruct (p : Pauli1) :
    ((3 : ℂ)⁻¹) • ∑ B : PauliBasis, ∑ b : Bool,
      (pauliSingleFactor p B b : ℂ) • pauliProj B b = pauli1Matrix p := by
  have hsumB : ∀ f : PauliBasis → Matrix Bool Bool ℂ,
      ∑ B : PauliBasis, f B = f .X + f .Y + f .Z := by
    intro f
    change Finset.sum ({.X, .Y, .Z} : Finset PauliBasis) f = _
    simp [add_assoc]
  rw [hsumB]
  cases p <;> ext i j <;> cases i <;> cases j <;>
    simp only [pauliSingleFactor, pauliProj, PauliBasis.toPauli1, Fintype.sum_bool,
      Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, pauli1Matrix_I, pauli1Matrix_X,
      pauli1Matrix_Y, pauli1Matrix_Z, Cslib.Quantum.pauliX_apply, Cslib.Quantum.pauliY_apply,
      Cslib.Quantum.pauliZ_apply, smul_eq_mul, ↓reduceIte, Bool.true_eq_false,
      Bool.false_eq_true, Bool.not_false, Bool.not_true, reduceCtorEq] <;>
    push_cast <;> ring

/-- Unbiasedness on any Pauli string `P`. -/
theorem pauliShadowObs_expect_pauli {n : ℕ}
    {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hρ : IsDensityMatrix ρ) (P : PauliString n) :
    ∑ s : (Fin n → PauliBasis) × (Fin n → Bool),
      (pauliShadowPMF hρ s).toReal * pauliShadowObs (pauliStringMatrix P) s =
      (pauliStringMatrix P * ρ).trace.re := by
  have hM : ((3 : ℂ)⁻¹ ^ n) • ∑ B : Fin n → PauliBasis, ∑ b : Fin n → Bool,
      ((∏ j : Fin n, pauliSingleFactor (P j) (B j) (b j) : ℝ) : ℂ) • pauliProdProj B b =
      pauliStringMatrix P := by
    ext u v
    simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, pauliProdProj,
      pauliStringMatrix_apply, Complex.ofReal_prod]
    trans ((3 : ℂ)⁻¹ ^ n) * ∑ B : Fin n → PauliBasis, ∑ b : Fin n → Bool,
        ∏ j : Fin n, ((pauliSingleFactor (P j) (B j) (b j) : ℂ) * pauliProj (B j) (b j) (u j) (v j))
    · congr 1
      refine Finset.sum_congr rfl fun B _ => Finset.sum_congr rfl fun b _ =>
        (Finset.prod_mul_distrib).symm
    · have hinner : ∀ B : Fin n → PauliBasis,
          (∑ b : Fin n → Bool, ∏ j : Fin n,
            ((pauliSingleFactor (P j) (B j) (b j) : ℂ) * pauliProj (B j) (b j) (u j) (v j))) =
          ∏ j : Fin n, ∑ bj : Bool,
            (pauliSingleFactor (P j) (B j) bj : ℂ) * pauliProj (B j) bj (u j) (v j) :=
        fun B => (Fintype.prod_sum (fun j bj =>
          (pauliSingleFactor (P j) (B j) bj : ℂ) * pauliProj (B j) bj (u j) (v j))).symm
      simp_rw [hinner]
      rw [(Fintype.prod_sum (fun j Bj => ∑ bj : Bool,
        (pauliSingleFactor (P j) Bj bj : ℂ) * pauliProj Bj bj (u j) (v j))).symm]
      have hpow : ((3 : ℂ)⁻¹ ^ n) = ∏ _j : Fin n, (3 : ℂ)⁻¹ := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [hpow, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      have h1 := congrFun (congrFun (single_pauli_shadow_reconstruct (P j)) (u j)) (v j)
      simpa only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul] using h1
  rw [Fintype.sum_prod_type]
  have hlhs : ∑ B : Fin n → PauliBasis, ∑ b : Fin n → Bool,
      (pauliShadowPMF hρ (B, b)).toReal * pauliShadowObs (pauliStringMatrix P) (B, b) =
      (ρ * (((3 : ℂ)⁻¹ ^ n) • ∑ B : Fin n → PauliBasis, ∑ b : Fin n → Bool,
        ((∏ j : Fin n, pauliSingleFactor (P j) (B j) (b j) : ℝ) : ℂ) •
          pauliProdProj B b)).trace.re := by
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Finset.mul_sum, Matrix.trace_sum,
      Complex.mul_re]
    have him3 : ((3 : ℂ)⁻¹ ^ n).im = 0 := by
      have hcast : ((3 : ℂ)⁻¹ ^ n) = (((3 : ℝ)⁻¹ ^ n : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.ofReal_im]
    have hre3 : ((3 : ℂ)⁻¹ ^ n).re = (3 : ℝ)⁻¹ ^ n := by
      have hcast : ((3 : ℂ)⁻¹ ^ n) = (((3 : ℝ)⁻¹ ^ n : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.ofReal_re]
    rw [him3, hre3, zero_mul, sub_zero, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [Finset.mul_sum, Matrix.trace_sum, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [pauliShadowPMF_toReal, pauliShadowObs_pauliStringMatrix, Matrix.mul_smul,
      Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    ring
  rw [hlhs, hM, Matrix.trace_mul_comm]

/-- Unbiasedness of random Pauli classical shadows for any Hermitian observable `O`. -/
theorem pauliShadowObs_expect {n : ℕ}
    {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hρ : IsDensityMatrix ρ)
    {O : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hO : O.IsHermitian) :
    ∑ s : (Fin n → PauliBasis) × (Fin n → Bool),
      (pauliShadowPMF hρ s).toReal * pauliShadowObs O s = (O * ρ).trace.re := by
  have h1 : ∑ s : (Fin n → PauliBasis) × (Fin n → Bool),
      (pauliShadowPMF hρ s).toReal * pauliShadowObs O s =
      ∑ P : PauliString n, (pauliCoeff O P).re *
        ∑ s : (Fin n → PauliBasis) × (Fin n → Bool),
          (pauliShadowPMF hρ s).toReal * pauliShadowObs (pauliStringMatrix P) s := by
    trans ∑ s : (Fin n → PauliBasis) × (Fin n → Bool), ∑ P : PauliString n,
        (pauliCoeff O P).re *
          ((pauliShadowPMF hρ s).toReal * pauliShadowObs (pauliStringMatrix P) s)
    · refine Finset.sum_congr rfl fun ⟨B, b⟩ _ => ?_
      rw [pauliShadowObs_eq_sum_pauliCoeff O, Finset.mul_sum]
      refine Finset.sum_congr rfl fun P _ => ?_
      rw [pauliShadowObs_pauliStringMatrix]
      ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun P _ => (Finset.mul_sum _ _ _).symm
  rw [h1]
  simp_rw [pauliShadowObs_expect_pauli hρ]
  conv_rhs => rw [pauli_expansion O]
  rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
    pauliCoeff_im_eq_zero_of_isHermitian hO, zero_mul, sub_zero]

/-- Single-qubit Pauli shadow second-moment kernel:
`1` if `p = I` or `q = I`, `3` if `p = q ≠ I`, and `0` otherwise. -/
def pauliKernel1 (p q : Pauli1) : ℝ :=
  if p = .I ∨ q = .I then 1 else if p = q then 3 else 0

/-- Phase-free single-qubit product operator paired with `pauliKernel1`:
equals `q` when `p = I`, `p` when `q = I`, and `I` otherwise (where `p = q` or kernel is `0`). -/
def pauliProd1 (p q : Pauli1) : Pauli1 :=
  if p = .I then q else if q = .I then p else .I

private theorem pauliKernel1_nonneg (p q : Pauli1) : 0 ≤ pauliKernel1 p q := by
  cases p <;> cases q <;> simp [pauliKernel1]

private theorem pauliKernel1_symm (p q : Pauli1) : pauliKernel1 p q = pauliKernel1 q p := by
  cases p <;> cases q <;> simp [pauliKernel1]

private theorem sum_pauliKernel1_eq_four (p : Pauli1) :
    ∑ q : Pauli1, pauliKernel1 p q = 4 := by
  have hsum : ∀ f : Pauli1 → ℝ, ∑ q : Pauli1, f q = f .I + f .X + f .Y + f .Z := by
    intro f
    change Finset.sum ({.I, .X, .Y, .Z} : Finset Pauli1) f = _
    simp [add_assoc]
  rw [hsum]
  cases p <;> simp [pauliKernel1] <;> norm_num

/-- Single-qubit second-moment operator identity:
`(1 / 3) ∑_{B, b} (f_p(B, b) f_q(B, b)) • |b⟩_B⟨b|_B = pauliKernel1 p q • σ_{pauliProd1 p q}`. -/
private theorem single_pauli_shadow_second_moment (p q : Pauli1) :
    ((3 : ℂ)⁻¹) • ∑ B : PauliBasis, ∑ b : Bool,
      ((pauliSingleFactor p B b * pauliSingleFactor q B b : ℝ) : ℂ) • pauliProj B b =
      (pauliKernel1 p q : ℂ) • pauli1Matrix (pauliProd1 p q) := by
  have hsumB : ∀ f : PauliBasis → Matrix Bool Bool ℂ,
      ∑ B : PauliBasis, f B = f .X + f .Y + f .Z := by
    intro f
    change Finset.sum ({.X, .Y, .Z} : Finset PauliBasis) f = _
    simp [add_assoc]
  rw [hsumB]
  cases p <;> cases q <;> ext i j <;> cases i <;> cases j <;>
    simp only [pauliSingleFactor, pauliKernel1, pauliProd1, pauliProj, PauliBasis.toPauli1,
      Fintype.sum_bool, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, pauli1Matrix_I,
      pauli1Matrix_X, pauli1Matrix_Y, pauli1Matrix_Z, Cslib.Quantum.pauliX_apply,
      Cslib.Quantum.pauliY_apply, Cslib.Quantum.pauliZ_apply, smul_eq_mul, ↓reduceIte,
      Bool.true_eq_false, Bool.false_eq_true, Bool.not_false, Bool.not_true, reduceCtorEq,
      or_self, or_true, or_false] <;>
    push_cast <;> ring

/-- Exact second-moment identity for any pair of `n`-qubit Pauli strings `P, Q`. -/
theorem pauliShadowObs_second_moment_pauli {n : ℕ}
    {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hρ : IsDensityMatrix ρ)
    (P Q : PauliString n) :
    ∑ s : (Fin n → PauliBasis) × (Fin n → Bool),
      (pauliShadowPMF hρ s).toReal *
        (pauliShadowObs (pauliStringMatrix P) s * pauliShadowObs (pauliStringMatrix Q) s) =
      (∏ j : Fin n, pauliKernel1 (P j) (Q j)) *
        (ρ * pauliStringMatrix (fun j => pauliProd1 (P j) (Q j))).trace.re := by
  have hM : ((3 : ℂ)⁻¹ ^ n) • ∑ B : Fin n → PauliBasis, ∑ b : Fin n → Bool,
      (((∏ j : Fin n, pauliSingleFactor (P j) (B j) (b j)) *
        (∏ j : Fin n, pauliSingleFactor (Q j) (B j) (b j)) : ℝ) : ℂ) • pauliProdProj B b =
      ((∏ j : Fin n, pauliKernel1 (P j) (Q j) : ℝ) : ℂ) •
        pauliStringMatrix (fun j => pauliProd1 (P j) (Q j)) := by
    ext u v
    simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, pauliProdProj,
      pauliStringMatrix_apply, ← Finset.prod_mul_distrib, Complex.ofReal_prod]
    have hinner : ∀ B : Fin n → PauliBasis,
        (∑ b : Fin n → Bool, ∏ j : Fin n, (((pauliSingleFactor (P j) (B j) (b j) *
          pauliSingleFactor (Q j) (B j) (b j) : ℝ) : ℂ) *
          pauliProj (B j) (b j) (u j) (v j))) =
        ∏ j : Fin n, ∑ bj : Bool, (((pauliSingleFactor (P j) (B j) bj *
          pauliSingleFactor (Q j) (B j) bj : ℝ) : ℂ) * pauliProj (B j) bj (u j) (v j)) :=
      fun B => (Fintype.prod_sum (fun j bj => (((pauliSingleFactor (P j) (B j) bj *
        pauliSingleFactor (Q j) (B j) bj : ℝ) : ℂ) * pauliProj (B j) bj (u j) (v j)))).symm
    simp_rw [hinner]
    rw [(Fintype.prod_sum (fun j Bj => ∑ bj : Bool,
      (((pauliSingleFactor (P j) Bj bj * pauliSingleFactor (Q j) Bj bj : ℝ) : ℂ) *
        pauliProj Bj bj (u j) (v j)))).symm]
    have hpow : ((3 : ℂ)⁻¹ ^ n) = ∏ _j : Fin n, (3 : ℂ)⁻¹ := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hpow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    have h1 := congrFun (congrFun (single_pauli_shadow_second_moment (P j) (Q j)) (u j)) (v j)
    simpa only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul] using h1
  rw [Fintype.sum_prod_type]
  have hlhs : ∑ B : Fin n → PauliBasis, ∑ b : Fin n → Bool,
      (pauliShadowPMF hρ (B, b)).toReal *
        (pauliShadowObs (pauliStringMatrix P) (B, b) *
          pauliShadowObs (pauliStringMatrix Q) (B, b)) =
      (ρ * (((3 : ℂ)⁻¹ ^ n) • ∑ B : Fin n → PauliBasis, ∑ b : Fin n → Bool,
        (((∏ j : Fin n, pauliSingleFactor (P j) (B j) (b j)) *
          (∏ j : Fin n, pauliSingleFactor (Q j) (B j) (b j)) : ℝ) : ℂ) •
          pauliProdProj B b)).trace.re := by
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Finset.mul_sum, Matrix.trace_sum,
      Complex.mul_re]
    have him3 : ((3 : ℂ)⁻¹ ^ n).im = 0 := by
      have hcast : ((3 : ℂ)⁻¹ ^ n) = (((3 : ℝ)⁻¹ ^ n : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.ofReal_im]
    have hre3 : ((3 : ℂ)⁻¹ ^ n).re = (3 : ℝ)⁻¹ ^ n := by
      have hcast : ((3 : ℂ)⁻¹ ^ n) = (((3 : ℝ)⁻¹ ^ n : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.ofReal_re]
    rw [him3, hre3, zero_mul, sub_zero, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [Finset.mul_sum, Matrix.trace_sum, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [pauliShadowPMF_toReal, pauliShadowObs_pauliStringMatrix,
      pauliShadowObs_pauliStringMatrix, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    ring
  rw [hlhs, hM, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- For any density matrix `ρ` and any `n`-qubit Pauli string `R`, `|Re Tr(ρ σ_R)| ≤ 1`. -/
theorem abs_trace_mul_pauliStringMatrix_le_one {n : ℕ}
    {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hρ : IsDensityMatrix ρ) (R : PauliString n) :
    |(ρ * pauliStringMatrix R).trace.re| ≤ 1 := by
  have hH := pauliStringMatrix_isHermitian R
  have hsq := pauliStringMatrix_mul_self R
  have hhalf_nn : (0 : ℂ) ≤ (1 / 2 : ℂ) := Complex.nonneg_iff.mpr ⟨by norm_num, by norm_num⟩
  have hpsd_sub : (1 - pauliStringMatrix R).PosSemidef := by
    have heq : 1 - pauliStringMatrix R =
        (1 / 2 : ℂ) • ((1 - pauliStringMatrix R)ᴴ * (1 - pauliStringMatrix R)) := by
      rw [conjTranspose_sub, conjTranspose_one, hH.eq, sub_mul, mul_sub, mul_sub, one_mul,
        mul_one, one_mul, hsq]
      ext i j
      simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
      ring
    rw [heq]
    exact (Matrix.posSemidef_conjTranspose_mul_self _).smul hhalf_nn
  have hpsd_add : (1 + pauliStringMatrix R).PosSemidef := by
    have heq : 1 + pauliStringMatrix R =
        (1 / 2 : ℂ) • ((1 + pauliStringMatrix R)ᴴ * (1 + pauliStringMatrix R)) := by
      rw [conjTranspose_add, conjTranspose_one, hH.eq, add_mul, mul_add, mul_add, one_mul,
        mul_one, one_mul, hsq]
      ext i j
      simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
      ring
    rw [heq]
    exact (Matrix.posSemidef_conjTranspose_mul_self _).smul hhalf_nn
  have h1 := (Complex.nonneg_iff.mp (hρ.posSemidef.trace_mul_nonneg hpsd_sub)).1
  have h2 := (Complex.nonneg_iff.mp (hρ.posSemidef.trace_mul_nonneg hpsd_add)).1
  rw [mul_sub, mul_one, Matrix.trace_sub, hρ.trace_eq_one, Complex.sub_re, Complex.one_re] at h1
  rw [mul_add, mul_one, Matrix.trace_add, hρ.trace_eq_one, Complex.add_re, Complex.one_re] at h2
  rw [abs_le]
  constructor <;> linarith

/-- Row-sum identity for the `n`-qubit Pauli shadow kernel restricted to a subset `S` of qubits:
for any `P` supported inside `S`, `∑_{supp(Q) ⊆ S} K(P, Q) = 4^{|S|}`. -/
private theorem sum_pauliKernel_filter_subset {n : ℕ} (S : Finset (Fin n))
    {P : PauliString n} (hP : pauliSupport P ⊆ S) :
    ∑ Q ∈ Finset.univ.filter (fun Q : PauliString n => pauliSupport Q ⊆ S),
      ∏ j : Fin n, pauliKernel1 (P j) (Q j) = (4 : ℝ) ^ S.card := by
  have hfilt :
      ∑ Q ∈ Finset.univ.filter (fun Q : PauliString n => pauliSupport Q ⊆ S),
        ∏ j : Fin n, pauliKernel1 (P j) (Q j) =
      ∑ Q : PauliString n, ∏ j : Fin n,
        (if j ∈ S then pauliKernel1 (P j) (Q j) else if Q j = .I then 1 else 0) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun Q _ => ?_
    by_cases hQ : pauliSupport Q ⊆ S
    · simp only [hQ, ↓reduceIte]
      refine Finset.prod_congr rfl fun j _ => ?_
      by_cases hj : j ∈ S
      · simp [hj]
      · have hPj : P j = .I := by
          by_contra hne
          exact hj (hP (mem_pauliSupport.mpr hne))
        have hQj : Q j = .I := by
          by_contra hne
          exact hj (hQ (mem_pauliSupport.mpr hne))
        simp [hj, hPj, hQj, pauliKernel1]
    · rw [ite_eq_right_iff.mpr (fun h => (hQ h).elim)]
      have hex : ∃ j : Fin n, j ∉ S ∧ Q j ≠ .I := by
        by_contra hall
        push Not at hall
        apply hQ
        intro j hj
        by_contra hjS
        exact mem_pauliSupport.mp hj (hall j hjS)
      obtain ⟨j, hjS, hjQ⟩ := hex
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hjS, hjQ])
  rw [hfilt, (Fintype.prod_sum (fun j q =>
    if j ∈ S then pauliKernel1 (P j) q else if q = .I then (1 : ℝ) else 0)).symm]
  have hcoord : ∀ j : Fin n,
      (∑ q : Pauli1, if j ∈ S then pauliKernel1 (P j) q else if q = .I then (1 : ℝ) else 0) =
        if j ∈ S then (4 : ℝ) else 1 := by
    intro j
    by_cases hj : j ∈ S
    · simp only [hj, ↓reduceIte, sum_pauliKernel1_eq_four]
    · simp only [hj, ↓reduceIte, Finset.sum_ite_eq' Finset.univ Pauli1.I, Finset.mem_univ]
  simp_rw [hcoord, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
    Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- Variance bound `Var[pauliShadowObs O] ≤ 4^k` for any `k`-local observable `O` with
`‖O‖_∞ ≤ 1` (proved via Schur's test on the exact Pauli second-moment kernel). -/
theorem pauliShadowObs_variance_le_four_pow {n k : ℕ}
    {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hρ : IsDensityMatrix ρ)
    {O : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hOnorm : OpNormLE O 1) (hOloc : IsKLocal k O) :
    ∑ s : (Fin n → PauliBasis) × (Fin n → Bool),
      (pauliShadowPMF hρ s).toReal *
        (pauliShadowObs O s -
          ∑ t : (Fin n → PauliBasis) × (Fin n → Bool),
            (pauliShadowPMF hρ t).toReal * pauliShadowObs O t) ^ 2 ≤ (4 : ℝ) ^ k := by
  obtain ⟨S, hScard, hS⟩ := isKLocal_iff.mp hOloc
  let μ := ∑ t : (Fin n → PauliBasis) × (Fin n → Bool),
    (pauliShadowPMF hρ t).toReal * pauliShadowObs O t
  have hvar_le_second :
      ∑ s : (Fin n → PauliBasis) × (Fin n → Bool),
        (pauliShadowPMF hρ s).toReal * (pauliShadowObs O s - μ) ^ 2 ≤
      ∑ s : (Fin n → PauliBasis) × (Fin n → Bool),
        (pauliShadowPMF hρ s).toReal * pauliShadowObs O s ^ 2 := by
    have hexp :
        ∑ s : (Fin n → PauliBasis) × (Fin n → Bool),
          (pauliShadowPMF hρ s).toReal * (pauliShadowObs O s - μ) ^ 2 =
        (∑ s : (Fin n → PauliBasis) × (Fin n → Bool),
          (pauliShadowPMF hρ s).toReal * pauliShadowObs O s ^ 2) - μ ^ 2 := by
      have h1 : ∀ s : (Fin n → PauliBasis) × (Fin n → Bool),
          (pauliShadowPMF hρ s).toReal * (pauliShadowObs O s - μ) ^ 2 =
            (pauliShadowPMF hρ s).toReal * pauliShadowObs O s ^ 2 -
              2 * μ * ((pauliShadowPMF hρ s).toReal * pauliShadowObs O s) +
              μ ^ 2 * (pauliShadowPMF hρ s).toReal := fun s => by ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Cslib.Probability.PMF.sum_toReal]
      change _ - 2 * μ * μ + μ ^ 2 * 1 = _
      ring
    rw [hexp]
    linarith [sq_nonneg μ]
  refine hvar_le_second.trans ?_
  let F : Finset (PauliString n) := Finset.univ.filter fun P => pauliSupport P ⊆ S
  have hobsF : ∀ s : (Fin n → PauliBasis) × (Fin n → Bool),
      pauliShadowObs O s =
        ∑ P ∈ F, (pauliCoeff O P).re * pauliShadowObs (pauliStringMatrix P) s := by
    intro ⟨B, b⟩
    rw [pauliShadowObs_eq_sum_pauliCoeff O]
    simp_rw [← pauliShadowObs_pauliStringMatrix]
    symm
    refine Finset.sum_subset (Finset.subset_univ F) fun P _ hPF => ?_
    have hcoeff0 : pauliCoeff O P = 0 := by
      by_contra hne
      exact hPF (Finset.mem_filter.mpr ⟨Finset.mem_univ P, hS P hne⟩)
    simp [hcoeff0]
  have hsecond :
      ∑ s : (Fin n → PauliBasis) × (Fin n → Bool),
        (pauliShadowPMF hρ s).toReal * pauliShadowObs O s ^ 2 =
      ∑ P ∈ F, ∑ Q ∈ F, (pauliCoeff O P).re * (pauliCoeff O Q).re *
        ((∏ j : Fin n, pauliKernel1 (P j) (Q j)) *
          (ρ * pauliStringMatrix (fun j => pauliProd1 (P j) (Q j))).trace.re) := by
    trans ∑ s : (Fin n → PauliBasis) × (Fin n → Bool), ∑ P ∈ F, ∑ Q ∈ F,
        (pauliCoeff O P).re * (pauliCoeff O Q).re *
          ((pauliShadowPMF hρ s).toReal *
            (pauliShadowObs (pauliStringMatrix P) s * pauliShadowObs (pauliStringMatrix Q) s))
    · refine Finset.sum_congr rfl fun s _ => ?_
      rw [hobsF s, sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun P _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun Q _ => by ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun P _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun Q _ => ?_
      rw [← Finset.mul_sum, pauliShadowObs_second_moment_pauli hρ P Q]
  rw [hsecond]
  let K : PauliString n → PauliString n → ℝ := fun P Q => ∏ j : Fin n, pauliKernel1 (P j) (Q j)
  have hKnn : ∀ P Q, 0 ≤ K P Q := fun P Q =>
    Finset.prod_nonneg fun j _ => pauliKernel1_nonneg (P j) (Q j)
  have hKsymm : ∀ P Q, K P Q = K Q P := fun P Q =>
    Finset.prod_congr rfl fun j _ => pauliKernel1_symm (P j) (Q j)
  have hterm : ∀ P Q : PauliString n,
      (pauliCoeff O P).re * (pauliCoeff O Q).re *
        (K P Q * (ρ * pauliStringMatrix (fun j => pauliProd1 (P j) (Q j))).trace.re) ≤
        ((pauliCoeff O P).re ^ 2 + (pauliCoeff O Q).re ^ 2) / 2 * K P Q := by
    intro P Q
    have htr : |(ρ * pauliStringMatrix (fun j => pauliProd1 (P j) (Q j))).trace.re| ≤ 1 :=
      abs_trace_mul_pauliStringMatrix_le_one hρ _
    have habs : (pauliCoeff O P).re * (pauliCoeff O Q).re *
        (K P Q * (ρ * pauliStringMatrix (fun j => pauliProd1 (P j) (Q j))).trace.re) ≤
        |(pauliCoeff O P).re| * |(pauliCoeff O Q).re| * K P Q := by
      calc
        (pauliCoeff O P).re * (pauliCoeff O Q).re *
            (K P Q * (ρ * pauliStringMatrix (fun j => pauliProd1 (P j) (Q j))).trace.re)
            ≤ |(pauliCoeff O P).re * (pauliCoeff O Q).re *
                (K P Q * (ρ * pauliStringMatrix (fun j => pauliProd1 (P j) (Q j))).trace.re)| :=
          le_abs_self _
        _ = |(pauliCoeff O P).re| * |(pauliCoeff O Q).re| *
              (K P Q * |(ρ * pauliStringMatrix (fun j => pauliProd1 (P j) (Q j))).trace.re|) := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (hKnn P Q)]
        _ ≤ |(pauliCoeff O P).re| * |(pauliCoeff O Q).re| * (K P Q * 1) := by
          gcongr
          exact hKnn P Q
        _ = |(pauliCoeff O P).re| * |(pauliCoeff O Q).re| * K P Q := by ring
    refine habs.trans ?_
    have hamgm : |(pauliCoeff O P).re| * |(pauliCoeff O Q).re| ≤
        ((pauliCoeff O P).re ^ 2 + (pauliCoeff O Q).re ^ 2) / 2 := by
      have hsq : 0 ≤ (|(pauliCoeff O P).re| - |(pauliCoeff O Q).re|) ^ 2 := sq_nonneg _
      nlinarith [sq_abs (pauliCoeff O P).re, sq_abs (pauliCoeff O Q).re]
    exact mul_le_mul_of_nonneg_right hamgm (hKnn P Q)
  calc
    ∑ P ∈ F, ∑ Q ∈ F, (pauliCoeff O P).re * (pauliCoeff O Q).re *
        (K P Q * (ρ * pauliStringMatrix (fun j => pauliProd1 (P j) (Q j))).trace.re)
        ≤ ∑ P ∈ F, ∑ Q ∈ F, ((pauliCoeff O P).re ^ 2 + (pauliCoeff O Q).re ^ 2) / 2 * K P Q :=
      Finset.sum_le_sum fun P _ => Finset.sum_le_sum fun Q _ => hterm P Q
    _ = ∑ P ∈ F, (pauliCoeff O P).re ^ 2 * ∑ Q ∈ F, K P Q := by
      have hsplit : ∑ P ∈ F, ∑ Q ∈ F,
          ((pauliCoeff O P).re ^ 2 + (pauliCoeff O Q).re ^ 2) / 2 * K P Q =
          (∑ P ∈ F, ∑ Q ∈ F, (pauliCoeff O P).re ^ 2 * K P Q) / 2 +
          (∑ P ∈ F, ∑ Q ∈ F, (pauliCoeff O Q).re ^ 2 * K P Q) / 2 := by
        simp_rw [add_div, add_mul, div_mul_eq_mul_div, Finset.sum_add_distrib, ← Finset.sum_div]
      rw [hsplit]
      have hsym : ∑ P ∈ F, ∑ Q ∈ F, (pauliCoeff O Q).re ^ 2 * K P Q =
          ∑ P ∈ F, ∑ Q ∈ F, (pauliCoeff O P).re ^ 2 * K P Q := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun Q _ => ?_
        rw [hKsymm]
      rw [hsym, add_halves]
      refine Finset.sum_congr rfl fun P _ => (Finset.mul_sum _ _ _).symm
    _ = (4 : ℝ) ^ S.card * ∑ P ∈ F, (pauliCoeff O P).re ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun P hPF => ?_
      have hPsub : pauliSupport P ⊆ S := (Finset.mem_filter.mp hPF).2
      rw [show ∑ Q ∈ F, K P Q = (4 : ℝ) ^ S.card from sum_pauliKernel_filter_subset S hPsub]
      ring
    _ ≤ (4 : ℝ) ^ k * 1 := by
      have hpow : (4 : ℝ) ^ S.card ≤ (4 : ℝ) ^ k :=
        pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) hScard
      have hsum_le : ∑ P ∈ F, (pauliCoeff O P).re ^ 2 ≤ 1 := by
        have h1 : ∑ P ∈ F, (pauliCoeff O P).re ^ 2 ≤ ∑ P : PauliString n, ‖pauliCoeff O P‖ ^ 2 := by
          refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ F)
            (fun _ _ _ => sq_nonneg _)).trans ?_
          refine Finset.sum_le_sum fun P _ => ?_
          rw [Complex.sq_norm, Complex.normSq_apply]
          nlinarith [sq_nonneg (pauliCoeff O P).im]
        exact h1.trans (sum_norm_pauliCoeff_sq_le_one hOnorm)
      have hsum_nn : 0 ≤ ∑ P ∈ F, (pauliCoeff O P).re ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      exact mul_le_mul hpow hsum_le hsum_nn (by positivity)
    _ = (4 : ℝ) ^ k := mul_one _

/-- Tighter variance bound `Var[pauliShadowObs (pauliStringMatrix P)] ≤ 3^k` for any `k`-local
Pauli string `P` (`pauliWeight P ≤ k`). -/
theorem pauliShadowObs_variance_pauli_le_three_pow {n k : ℕ}
    {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hρ : IsDensityMatrix ρ)
    {P : PauliString n} (hP : pauliWeight P ≤ k) :
    ∑ s : (Fin n → PauliBasis) × (Fin n → Bool),
      (pauliShadowPMF hρ s).toReal *
        (pauliShadowObs (pauliStringMatrix P) s -
          ∑ t : (Fin n → PauliBasis) × (Fin n → Bool),
            (pauliShadowPMF hρ t).toReal * pauliShadowObs (pauliStringMatrix P) t) ^ 2 ≤
      (3 : ℝ) ^ k := by
  let μ := ∑ t : (Fin n → PauliBasis) × (Fin n → Bool),
    (pauliShadowPMF hρ t).toReal * pauliShadowObs (pauliStringMatrix P) t
  have hvar_le_second :
      ∑ s : (Fin n → PauliBasis) × (Fin n → Bool),
        (pauliShadowPMF hρ s).toReal * (pauliShadowObs (pauliStringMatrix P) s - μ) ^ 2 ≤
      ∑ s : (Fin n → PauliBasis) × (Fin n → Bool),
        (pauliShadowPMF hρ s).toReal * pauliShadowObs (pauliStringMatrix P) s ^ 2 := by
    have hexp :
        ∑ s : (Fin n → PauliBasis) × (Fin n → Bool),
          (pauliShadowPMF hρ s).toReal * (pauliShadowObs (pauliStringMatrix P) s - μ) ^ 2 =
        (∑ s : (Fin n → PauliBasis) × (Fin n → Bool),
          (pauliShadowPMF hρ s).toReal * pauliShadowObs (pauliStringMatrix P) s ^ 2) - μ ^ 2 := by
      have h1 : ∀ s : (Fin n → PauliBasis) × (Fin n → Bool),
          (pauliShadowPMF hρ s).toReal * (pauliShadowObs (pauliStringMatrix P) s - μ) ^ 2 =
            (pauliShadowPMF hρ s).toReal * pauliShadowObs (pauliStringMatrix P) s ^ 2 -
              2 * μ * ((pauliShadowPMF hρ s).toReal * pauliShadowObs (pauliStringMatrix P) s) +
              μ ^ 2 * (pauliShadowPMF hρ s).toReal := fun s => by ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Cslib.Probability.PMF.sum_toReal]
      change _ - 2 * μ * μ + μ ^ 2 * 1 = _
      ring
    rw [hexp]
    linarith [sq_nonneg μ]
  refine hvar_le_second.trans ?_
  simp_rw [sq]
  rw [pauliShadowObs_second_moment_pauli hρ P P]
  have hprod_id : (fun j : Fin n => pauliProd1 (P j) (P j)) = pauliId n := by
    funext j
    cases h : P j <;> simp [pauliProd1, pauliId_apply]
  rw [hprod_id, pauliStringMatrix_pauliId, mul_one, hρ.trace_eq_one, Complex.one_re, mul_one]
  have hkern : (∏ j : Fin n, pauliKernel1 (P j) (P j)) = (3 : ℝ) ^ (pauliSupport P).card := by
    have hpt : ∀ j : Fin n, pauliKernel1 (P j) (P j) = if j ∈ pauliSupport P then 3 else 1 := by
      intro j
      cases h : P j <;> simp [pauliKernel1, mem_pauliSupport, h]
    simp_rw [hpt, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
      Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [hkern, ← pauliWeight_eq_card]
  exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hP

/-! ### Lemma 4, Parts 2 and 3: Random Pauli Classical Shadows -/

/-- **Lemma 4, Part 2** (`\label{lem:classical-shadows}`, `main.tex:377-384`):
for any `n`-qubit quantum state `ρ` and `M` `k`-local Hermitian observables `O_1, …, O_M`
satisfying `‖O_i‖_∞ ≤ 1`, random Pauli classical shadows with `N = K * B` copies of `ρ`, where
`B ≥ 4 · 4^k / ε²` (`B ≥ 1`) and `K ≥ 8 log(M / δ)` (hence `N = O(4^k log(M / δ) / ε²)`),
produce Median-of-Means estimates `ô_i` satisfying `|ô_i - Re Tr(O_i ρ)| ≤ ε` simultaneously
for all `i ∈ Fin M` with probability at least `1 - δ`. -/
theorem lemma_4_pauli_k_local {n k M : ℕ}
    {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hρ : IsDensityMatrix ρ)
    (O : Fin M → Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (hOherm : ∀ i : Fin M, (O i).IsHermitian)
    (hOnorm : ∀ i : Fin M, OpNormLE (O i) 1)
    (hOloc : ∀ i : Fin M, IsKLocal k (O i))
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) {K B : ℕ} (hB_pos : 1 ≤ B)
    (hB : 4 * (4 : ℝ) ^ k / ε ^ 2 ≤ (B : ℝ))
    (hK : 8 * Real.log ((M : ℝ) / δ) ≤ (K : ℝ)) :
    1 - δ ≤ ((pmfBatchedSamples (pauliShadowPMF hρ) K B).toOuterMeasure
      {ω | ∀ i : Fin M,
        |pmfMedianOfMeans (pauliShadowObs (O i)) ω - (O i * ρ).trace.re| ≤ ε}).toReal := by
  have h := pmf_medianOfMeans_simultaneous (pauliShadowPMF hρ)
    (fun i => pauliShadowObs (O i)) (Vmax := (4 : ℝ) ^ k)
    (fun i => pauliShadowObs_variance_le_four_pow hρ (hOnorm i) (hOloc i))
    hε hδ hB_pos hB hK
  have hmean : ∀ i : Fin M,
      ∑ s : (Fin n → PauliBasis) × (Fin n → Bool),
        (pauliShadowPMF hρ s).toReal * pauliShadowObs (O i) s = (O i * ρ).trace.re :=
    fun i => pauliShadowObs_expect hρ (hOherm i)
  simpa only [hmean] using h

/-- **Lemma 4, Part 3** (`\label{lem:classical-shadows}`, `main.tex:385-391`):
for any `n`-qubit quantum state `ρ` and `M` `k`-local Pauli strings `P_1, …, P_M`
(`pauliWeight (P i) ≤ k`), random Pauli classical shadows with `N = K * B` copies of `ρ`, where
`B ≥ 4 · 3^k / ε²` (`B ≥ 1`) and `K ≥ 8 log(M / δ)` (hence `N = O(3^k log(M / δ) / ε²)`),
produce Median-of-Means estimates `ô_i` satisfying `|ô_i - Re Tr(σ_{P_i} ρ)| ≤ ε` simultaneously
for all `i ∈ Fin M` with probability at least `1 - δ`. By
`pauliShadowObs_pauliStringMatrix_eq_prod_support`, each of the `N * M` single-shot estimates
requires multiplying at most `k` single-qubit factors (`O(k N M)` classical post-processing). -/
theorem lemma_4_pauli_k_local_pauli {n k M : ℕ}
    {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hρ : IsDensityMatrix ρ)
    (P : Fin M → PauliString n) (hP : ∀ i : Fin M, pauliWeight (P i) ≤ k)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) {K B : ℕ} (hB_pos : 1 ≤ B)
    (hB : 4 * (3 : ℝ) ^ k / ε ^ 2 ≤ (B : ℝ))
    (hK : 8 * Real.log ((M : ℝ) / δ) ≤ (K : ℝ)) :
    1 - δ ≤ ((pmfBatchedSamples (pauliShadowPMF hρ) K B).toOuterMeasure
      {ω | ∀ i : Fin M,
        |pmfMedianOfMeans (pauliShadowObs (pauliStringMatrix (P i))) ω -
          (pauliStringMatrix (P i) * ρ).trace.re| ≤ ε}).toReal := by
  have h := pmf_medianOfMeans_simultaneous (pauliShadowPMF hρ)
    (fun i => pauliShadowObs (pauliStringMatrix (P i))) (Vmax := (3 : ℝ) ^ k)
    (fun i => pauliShadowObs_variance_pauli_le_three_pow hρ (hP i))
    hε hδ hB_pos hB hK
  have hmean : ∀ i : Fin M,
      ∑ s : (Fin n → PauliBasis) × (Fin n → Bool),
        (pauliShadowPMF hρ s).toReal * pauliShadowObs (pauliStringMatrix (P i)) s =
        (pauliStringMatrix (P i) * ρ).trace.re :=
    fun i => pauliShadowObs_expect_pauli hρ (P i)
  simpa only [hmean] using h

/-- Non-vacuity witness for Lemma 4, Parts 2 and 3 on a 2-qubit state `|00⟩⟨00|` with `M = 2`
distinct `1`-local Pauli observables (`X ⊗ I` and `I ⊗ Z`), `ε = 1/2`, `δ = 1/4`, `B = 64`,
`K = 64`. -/
theorem lemma_4_pauli_nonvacuity_witness :
    let ρ := pureState (ket (fun _ : Fin 2 => false))
    let hρ : IsDensityMatrix ρ := isDensityMatrix_pureState (norm_ket _)
    let P : Fin 2 → PauliString 2 := fun i j =>
      if i.1 = 0 then (if j.1 = 0 then Pauli1.X else Pauli1.I)
      else (if j.1 = 1 then Pauli1.Z else Pauli1.I)
    (3 / 4 : ℝ) ≤ ((pmfBatchedSamples (pauliShadowPMF hρ) 64 64).toOuterMeasure
      {ω | ∀ i : Fin 2,
        |pmfMedianOfMeans (pauliShadowObs (pauliStringMatrix (P i))) ω -
          (pauliStringMatrix (P i) * ρ).trace.re| ≤ (1 / 2 : ℝ)}).toReal := by
  intro ρ hρ P
  have hP : ∀ i : Fin 2, pauliWeight (P i) ≤ 1 := by
    intro i
    fin_cases i
    · have hsub : pauliSupport (P 0) ⊆ {0} := by
        intro j hj
        fin_cases j <;> simp [P, mem_pauliSupport] at hj ⊢
      have hkl : pauliWeight (P 0) ≤ 1 := by
        rw [pauliWeight_eq_card]
        exact (Finset.card_le_card hsub).trans (by simp)
      exact hkl
    · have hsub : pauliSupport (P 1) ⊆ {1} := by
        intro j hj
        fin_cases j <;> simp [P, mem_pauliSupport] at hj ⊢
      have hkl : pauliWeight (P 1) ≤ 1 := by
        rw [pauliWeight_eq_card]
        exact (Finset.card_le_card hsub).trans (by simp)
      exact hkl
  have hlog : Real.log ((2 : ℝ) / (1 / 4 : ℝ)) ≤ 7 := by
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (2 : ℝ) / (1 / 4 : ℝ) by norm_num)
    linarith
  have hB : 4 * (3 : ℝ) ^ 1 / (1 / 2 : ℝ) ^ 2 ≤ (64 : ℕ) := by norm_num
  have hK : 8 * Real.log ((2 : ℕ) / (1 / 4 : ℝ)) ≤ (64 : ℕ) := by
    push_cast
    linarith
  have h := lemma_4_pauli_k_local_pauli hρ P hP (ε := 1 / 2) (δ := 1 / 4)
    (by norm_num) (by norm_num) (by decide) hB hK
  simpa only [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num] using h

end Papers.arxiv_2410_11957
