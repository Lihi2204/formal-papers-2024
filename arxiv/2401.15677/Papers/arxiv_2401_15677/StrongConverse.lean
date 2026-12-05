module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daiki Suruga, "A probabilistic analysis on
   general probabilistic scheduling problems", arXiv:2401.15677 (v1),
   https://arxiv.org/abs/2401.15677, DOI: https://doi.org/10.1109/ISIT57864.2024.10619582.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Papers.arxiv_2401_15677.Defs
public import Papers.arxiv_2401_15677.Markov
public import Papers.arxiv_2401_15677.RateCharacterization

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Papers.arxiv_2401_15677.BasicBounds

/-!
# Strong Converse Theorem for General Probabilistic Scheduling

This module formalizes the strong converse property for general $m$-machine probabilistic
scheduling problems $\mathcal{S}_m = (\mathcal{J}, T, \mathcal{V}, \mathcal{P})$, proves the
necessary and sufficient spectral-rate characterization $\bar{E}(\mathcal{S}_m) =
\underline{E}(\mathcal{S}_m)$ under standard Lean axioms, derives the strong converse property
for i.i.d. and unichain Markovian job distributions, and constructs an explicit two-component
i.i.d. mixture counterexample where $\underline{E}(\mathcal{S}_m) = 0 < 1 =
\bar{E}(\mathcal{S}_m)$ and the strong converse fails.

## Main declarations

- **Strong converse property**: `Papers.«arxiv-2401.15677».ProbSchedulingProblem.HasStrongConverse`,
  `Papers.«arxiv-2401.15677».ProbSchedulingProblem.hasStrongConverse_def`, and their exports
  `Papers.«arxiv-2401.15677».HasStrongConverse` and
  `Papers.«arxiv-2401.15677».hasStrongConverse_def`.
- **Spectral-rate characterization (Theorem 3)**:
  `Papers.«arxiv-2401.15677».hasStrongConverse_of_upperSpecRate_eq_lowerSpecRate`,
  `Papers.«arxiv-2401.15677».upperSpecRate_eq_lowerSpecRate_of_hasStrongConverse`, and
  `Papers.«arxiv-2401.15677».hasStrongConverse_iff_upperSpecRate_eq_lowerSpecRate`.
- **i.i.d. and Markov strong converse corollaries**:
  `Papers.«arxiv-2401.15677».hasStrongConverse_of_iid`,
  `Papers.«arxiv-2401.15677».hasStrongConverse_ofIID`,
  `Papers.«arxiv-2401.15677».hasStrongConverse_of_markov_unichain`,
  `Papers.«arxiv-2401.15677».hasStrongConverse_of_markov_irreducible`, and
  `Papers.«arxiv-2401.15677».hasStrongConverse_of_markov_matrix_unichain`.
- **Two-component i.i.d. mixture and reducible Markov counterexamples**:
  `Papers.«arxiv-2401.15677».exampleMixtureNoStrongConverse`,
  `Papers.«arxiv-2401.15677».exampleMixtureNoStrongConverse_lowerSpecRate`,
  `Papers.«arxiv-2401.15677».exampleMixtureNoStrongConverse_upperSpecRate`,
  `Papers.«arxiv-2401.15677».exampleMixtureNoStrongConverse_optRate`,
  `Papers.«arxiv-2401.15677».exampleMixtureNoStrongConverse_not_hasStrongConverse`, and
  `Papers.«arxiv-2401.15677».exampleMixtureNoStrongConverse_reducible_markov_counterexample`.

## Source correspondence

Corresponds to `arXiv:2401.15677v1` Appendix A (`Converse.tex`):
- Definition 6 (`Converse.tex`, lines 8–12 — strong converse property):
  `ProbSchedulingProblem.HasStrongConverse` and `ProbSchedulingProblem.hasStrongConverse_def`.
- Theorem 3 (`Converse.tex`, lines 16–22 — necessary and sufficient condition
  $\bar{E}(\mathcal{S}_m) = \underline{E}(\mathcal{S}_m)$):
  `hasStrongConverse_of_upperSpecRate_eq_lowerSpecRate`,
  `upperSpecRate_eq_lowerSpecRate_of_hasStrongConverse`, and
  `hasStrongConverse_iff_upperSpecRate_eq_lowerSpecRate`.
- Remark 1 (`Converse.tex`, lines 23–25 — i.i.d. and Markovian cases):
  `hasStrongConverse_of_iid`, `hasStrongConverse_ofIID`,
  `hasStrongConverse_of_markov_unichain`, `hasStrongConverse_of_markov_irreducible`, and
  `hasStrongConverse_of_markov_matrix_unichain`.
- Remark 1 (`Converse.tex`, line 26 — failure for mixture distributions and reducible Markov
  chains): `exampleMixtureNoStrongConverse`, `exampleMixtureNoStrongConverse_lowerSpecRate`,
  `exampleMixtureNoStrongConverse_upperSpecRate`,
  `exampleMixtureNoStrongConverse_not_hasStrongConverse`, and
  `exampleMixtureNoStrongConverse_reducible_markov_counterexample`.
-/

open Filter MeasureTheory Set
open scoped Topology

@[expose] public section

namespace Papers.arxiv_2401_15677

private lemma measurableSet_of_finite {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (s : Set α) : MeasurableSet s := by
  classical
  have := Fintype.ofFinite α
  have heq : s = ⋃ x ∈ (Finset.univ.filter (fun x ↦ x ∈ s)), ({x} : Set α) := by
    ext x
    simp
  rw [heq]
  exact Finset.measurableSet_biUnion _ fun x _ ↦ measurableSet_singleton x

section Core

variable {J M : Type*} [Fintype J] [Nonempty J] [MeasurableSpace J]
  [MeasurableSingletonClass J] [Fintype M] [Nonempty M]

namespace ProbSchedulingProblem

/-! ### 1. Strong Converse Property (Definition 6) -/

/-- A probabilistic scheduling problem $\mathcal{S}_m$ satisfies the **strong converse property**
if for every $\varepsilon > 0$ and every sequence of schedules $(\phi_n, S_n)$ with $S_n \neq
\mathcal{J}^n$ and asymptotic normalized worst-case cost
$\limsup_{n \to \infty} n^{-1} \mathrm{COST}(\phi_n, S_n) \le R(\mathcal{S}_m) - \varepsilon$,
the discarded-set probability $P_{\mathcal{J}^n}(S_n)$ converges to $1$. -/
def HasStrongConverse (S : ProbSchedulingProblem J M) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∀ (φ : (n : ℕ) → (Fin n → J) → (Fin n → M)) (discard : (n : ℕ) → Set (Fin n → J)),
      (∀ n, discard n ≠ Set.univ) →
      Filter.limsup (fun n : ℕ ↦ (n : ℝ)⁻¹ * S.cost (φ n) (discard n)) atTop ≤ S.optRate - ε →
      Tendsto (fun n : ℕ ↦ (S.dist n).real (discard n)) atTop (𝓝 1)

/-- Definitional unfolding of `ProbSchedulingProblem.HasStrongConverse`. -/
lemma hasStrongConverse_def (S : ProbSchedulingProblem J M) :
    S.HasStrongConverse =
      (∀ ε : ℝ, 0 < ε →
        ∀ (φ : (n : ℕ) → (Fin n → J) → (Fin n → M)) (discard : (n : ℕ) → Set (Fin n → J)),
          (∀ n, discard n ≠ Set.univ) →
          Filter.limsup (fun n : ℕ ↦ (n : ℝ)⁻¹ * S.cost (φ n) (discard n)) atTop ≤
            S.optRate - ε →
          Tendsto (fun n : ℕ ↦ (S.dist n).real (discard n)) atTop (𝓝 1)) :=
  rfl

/-! ### 2. Spectral-Rate Characterization of the Strong Converse (Theorem 3) -/

/-- **Strong converse theorem (sufficiency)**: if the upper and lower spectral rates of `S`
coincide (`S.upperSpecRate = S.lowerSpecRate`), then `S` satisfies the strong converse property. -/
theorem hasStrongConverse_of_upperSpecRate_eq_lowerSpecRate (S : ProbSchedulingProblem J M)
    (heq : S.upperSpecRate = S.lowerSpecRate) :
    S.HasStrongConverse := by
  rw [hasStrongConverse_def]
  intro ε hε φ discard hdiscard hlimsup
  rw [optRate_eq_upperSpecRate S, heq] at hlimsup
  let β : ℝ := S.lowerSpecRate - ε / 4
  have hlt_mid : S.lowerSpecRate - ε < S.lowerSpecRate - ε / 2 := by linarith
  have hev_cost : ∀ᶠ n : ℕ in atTop,
      (n : ℝ)⁻¹ * S.cost (φ n) (discard n) ≤ S.lowerSpecRate - ε / 2 :=
    ((Filter.limsup_le_iff' (S.isCoboundedUnder_inv_mul_cost φ discard)
      (S.isBoundedUnder_inv_mul_cost φ discard)).mp hlimsup)
      (S.lowerSpecRate - ε / 2) hlt_mid
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev_cost
  have hβ0 : 0 ≤ β := by
    let n₀ : ℕ := max N₀ 1
    have hn₀_N : N₀ ≤ n₀ := le_max_left _ _
    have hn₀_pos : (0 : ℝ) < n₀ := Nat.cast_pos.mpr (by omega)
    obtain ⟨js₀, hjs₀⟩ := Set.nonempty_compl.mpr (hdiscard n₀)
    have hnorm_nn : 0 ≤ S.normTotalProcTime js₀ := S.normTotalProcTime_nonneg js₀
    have hwork : (S.totalProcTime js₀ : ℝ) / S.vSum ≤ S.span (φ n₀) js₀ :=
      S.totalProcTime_div_vSum_le_span (φ n₀) js₀
    have hcost : S.span (φ n₀) js₀ ≤ S.cost (φ n₀) (discard n₀) :=
      S.span_le_cost (φ n₀) hjs₀
    have hnorm_le : S.normTotalProcTime js₀ ≤ (n₀ : ℝ)⁻¹ * S.cost (φ n₀) (discard n₀) := by
      rw [S.normTotalProcTime_def, ← div_div, div_right_comm, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (hwork.trans hcost) (inv_nonneg.mpr hn₀_pos.le)
    have hmid_le : S.lowerSpecRate - ε / 2 ≤ β := by dsimp only [β]; linarith
    exact hnorm_nn.trans ((hnorm_le.trans (hN₀ n₀ hn₀_N)).trans hmid_le)
  have hβ_lt : β < S.lowerSpecRate := by dsimp only [β]; linarith
  have htend_lt : Tendsto (fun n : ℕ ↦
      (S.dist n).real {js : Fin n → J | S.normTotalProcTime js < β}) atTop (𝓝 0) :=
    S.tendsto_prob_normTotalProcTime_lt_of_lt_lowerSpecRate hβ0 hβ_lt
  have hlower : Tendsto (fun n : ℕ ↦
      1 - (S.dist n).real {js : Fin n → J | S.normTotalProcTime js < β}) atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub htend_lt
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower tendsto_const_nhds ?_ ?_
  · refine Filter.eventually_atTop.mpr ⟨max N₀ 1, fun n hn ↦ ?_⟩
    have hn_N : N₀ ≤ n := (le_max_left _ _).trans hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hcompl_sub : (discard n)ᶜ ⊆ {js : Fin n → J | S.normTotalProcTime js < β} := by
      intro js hjs
      rw [Set.mem_compl_iff] at hjs
      rw [Set.mem_ofPred_eq]
      have hwork : (S.totalProcTime js : ℝ) / S.vSum ≤ S.span (φ n) js :=
        S.totalProcTime_div_vSum_le_span (φ n) js
      have hcost : S.span (φ n) js ≤ S.cost (φ n) (discard n) :=
        S.span_le_cost (φ n) hjs
      have hnorm_le : S.normTotalProcTime js ≤ (n : ℝ)⁻¹ * S.cost (φ n) (discard n) := by
        rw [S.normTotalProcTime_def, ← div_div, div_right_comm, div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left (hwork.trans hcost) (inv_nonneg.mpr hn_pos.le)
      have hmid_lt : S.lowerSpecRate - ε / 2 < β := by dsimp only [β]; linarith
      exact (hnorm_le.trans (hN₀ n hn_N)).trans_lt hmid_lt
    have hcompl_eq : (S.dist n).real (discard n)ᶜ = 1 - (S.dist n).real (discard n) :=
      probReal_compl_eq_one_sub (measurableSet_of_finite (discard n))
    have hmono : (S.dist n).real (discard n)ᶜ ≤
        (S.dist n).real {js : Fin n → J | S.normTotalProcTime js < β} :=
      measureReal_mono hcompl_sub
    linarith
  · exact Eventually.of_forall fun n ↦ (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

/-- **Strong converse theorem (necessity)**: if `S` satisfies the strong converse property, then
the upper and lower spectral rates of `S` coincide (`S.upperSpecRate = S.lowerSpecRate`). -/
theorem upperSpecRate_eq_lowerSpecRate_of_hasStrongConverse (S : ProbSchedulingProblem J M)
    (hSC : S.HasStrongConverse) :
    S.upperSpecRate = S.lowerSpecRate := by
  refine le_antisymm ?_ S.lowerSpecRate_le_upperSpecRate
  by_contra! hlt
  let ε : ℝ := (S.upperSpecRate - S.lowerSpecRate) / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith
  let β : ℝ := S.upperSpecRate - ε
  have hlow_lt_β : S.lowerSpecRate < β := by dsimp only [β, ε]; linarith
  have hβ0 : 0 ≤ β := S.lowerSpecRate_nonneg.trans hlow_lt_β.le
  have hβ_pos : 0 < β := S.lowerSpecRate_nonneg.trans_lt hlow_lt_β
  let discard : (n : ℕ) → Set (Fin n → J) :=
    fun n ↦ {js : Fin n → J | β ≤ S.normTotalProcTime js}
  have hdiscard : ∀ n : ℕ, discard n ≠ Set.univ := by
    intro n huniv
    rcases eq_or_ne n 0 with rfl | hn
    · have hmem : (fun _ : Fin 0 ↦ Classical.arbitrary J) ∈ discard 0 := by
        rw [huniv]
        exact Set.mem_univ _
      rw [Set.mem_ofPred_eq, S.normTotalProcTime_def, Nat.cast_zero, zero_mul, div_zero] at hmem
      exact hβ_pos.not_ge hmem
    · have hn_pos : 1 ≤ n := Nat.pos_of_ne_zero hn
      have hn_real : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
      obtain ⟨j_min, hj_min⟩ := S.exists_procTime_eq_tMin
      let js_min : Fin n → J := fun _ ↦ j_min
      have hmem : js_min ∈ discard n := by
        rw [huniv]
        exact Set.mem_univ _
      rw [Set.mem_ofPred_eq] at hmem
      have hnorm_min : S.normTotalProcTime js_min = (S.tMin : ℝ) / S.vSum := by
        rw [S.normTotalProcTime_def, S.totalProcTime_const, hj_min, Nat.cast_mul,
          mul_div_mul_left _ _ hn_real.ne']
      rw [hnorm_min] at hmem
      have htend0 : Tendsto (fun k : ℕ ↦
          (S.dist k).real {js : Fin k → J | S.normTotalProcTime js < β}) atTop (𝓝 0) := by
        refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩)
        dsimp only
        have hemp : {js : Fin k → J | S.normTotalProcTime js < β} = ∅ := by
          ext js
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
          exact hmem.trans (S.tMin_div_vSum_le_normTotalProcTime hk js)
        rw [hemp, measureReal_empty]
      exact hlow_lt_β.not_ge (S.le_lowerSpecRate_of_tendsto hβ0 htend0)
  let φ : (n : ℕ) → (Fin n → J) → (Fin n → M) := fun n ↦ S.optScheduler n
  have hcost_bound : ∀ᶠ n : ℕ in atTop,
      (n : ℝ)⁻¹ * S.cost (φ n) (discard n) ≤ β + (n : ℝ)⁻¹ * ((S.tMax : ℝ) / S.vMin) := by
    refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hne_compl : (discard n)ᶜ.Nonempty := Set.nonempty_compl.mpr (hdiscard n)
    have hcost_le : S.cost (φ n) (discard n) ≤ (n : ℝ) * β + (S.tMax : ℝ) / S.vMin := by
      refine (S.cost_le_iff (φ n) hne_compl _).mpr fun js hjs ↦ ?_
      rw [Set.mem_ofPred_eq, not_le] at hjs
      have htot : (S.totalProcTime js : ℝ) / S.vSum ≤ (n : ℝ) * β := by
        rw [S.normTotalProcTime_def, ← div_div, div_right_comm, div_lt_iff₀ hn_pos] at hjs
        linarith
      exact (S.span_optScheduler_le_totalProcTime_div_vSum_add n js).trans (by linarith)
    calc
      (n : ℝ)⁻¹ * S.cost (φ n) (discard n)
        ≤ (n : ℝ)⁻¹ * ((n : ℝ) * β + (S.tMax : ℝ) / S.vMin) :=
          mul_le_mul_of_nonneg_left hcost_le (inv_nonneg.mpr hn_pos.le)
      _ = β + (n : ℝ)⁻¹ * ((S.tMax : ℝ) / S.vMin) := by
          rw [mul_add, inv_mul_cancel_left₀ hn_pos.ne']
  have hlimsup : Filter.limsup (fun n : ℕ ↦ (n : ℝ)⁻¹ * S.cost (φ n) (discard n)) atTop ≤
      S.optRate - ε := by
    have hlim_rhs : Tendsto (fun n : ℕ ↦ β + (n : ℝ)⁻¹ * ((S.tMax : ℝ) / S.vMin))
        atTop (𝓝 β) := by
      simpa only [Function.comp_def, add_zero, zero_mul] using
        tendsto_const_nhds.add
          ((tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).mul_const _)
    rw [optRate_eq_upperSpecRate S]
    exact (Filter.limsup_le_limsup hcost_bound
      (S.isCoboundedUnder_inv_mul_cost φ discard) hlim_rhs.isBoundedUnder_le).trans_eq
      hlim_rhs.limsup_eq
  rw [hasStrongConverse_def] at hSC
  have htend1 : Tendsto (fun n : ℕ ↦ (S.dist n).real (discard n)) atTop (𝓝 1) :=
    hSC ε hε φ discard hdiscard hlimsup
  have htend0 : Tendsto (fun n : ℕ ↦
      (S.dist n).real {js : Fin n → J | S.normTotalProcTime js < β}) atTop (𝓝 0) := by
    have hsub1 : Tendsto (fun n : ℕ ↦ 1 - (S.dist n).real (discard n)) atTop (𝓝 0) := by
      simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub htend1
    refine hsub1.congr fun n ↦ ?_
    have hcompl_set : {js : Fin n → J | S.normTotalProcTime js < β} = (discard n)ᶜ := by
      ext js
      simp only [discard, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
    rw [hcompl_set, probReal_compl_eq_one_sub (measurableSet_of_finite (discard n))]
  exact hlow_lt_β.not_ge (S.le_lowerSpecRate_of_tendsto hβ0 htend0)

/-- **Strong converse theorem (equivalence)**: `S` satisfies the strong converse property if and
only if its upper and lower spectral rates coincide (`S.upperSpecRate = S.lowerSpecRate`). -/
theorem hasStrongConverse_iff_upperSpecRate_eq_lowerSpecRate (S : ProbSchedulingProblem J M) :
    S.HasStrongConverse ↔ S.upperSpecRate = S.lowerSpecRate :=
  ⟨S.upperSpecRate_eq_lowerSpecRate_of_hasStrongConverse,
    S.hasStrongConverse_of_upperSpecRate_eq_lowerSpecRate⟩

/-! ### 3. i.i.d. and Markovian Specializations (Remark 1) -/

/-- **Strong converse for i.i.d. scheduling problems**: every probabilistic scheduling problem
with i.i.d. job arrivals `S.dist n = Measure.pi (fun _ : Fin n ↦ μ)` satisfies the strong
converse property. -/
theorem hasStrongConverse_of_iid (S : ProbSchedulingProblem J M) (μ : Measure J)
    [IsProbabilityMeasure μ] (hdist : ∀ n : ℕ, S.dist n = Measure.pi (fun _ : Fin n ↦ μ)) :
    S.HasStrongConverse :=
  S.hasStrongConverse_of_upperSpecRate_eq_lowerSpecRate
    (lowerSpecRate_eq_upperSpecRate_of_iid S μ hdist).symm

/-- **Strong converse for unichain Markovian scheduling problems**: every probabilistic scheduling
problem with Markovian job distributions driven by a unichain Markov transition kernel satisfies
the strong converse property. -/
theorem hasStrongConverse_of_markov_unichain (S : ProbSchedulingProblem J M)
    {ν : Measure J} [IsProbabilityMeasure ν] {κ : ProbabilityTheory.Kernel J J}
    [ProbabilityTheory.IsMarkovKernel κ] (hMarkov : S.IsMarkovDist ν κ)
    (hκ : κ.IsUnichain) :
    S.HasStrongConverse :=
  S.hasStrongConverse_of_upperSpecRate_eq_lowerSpecRate
    (S.lowerSpecRate_eq_upperSpecRate_of_markov_unichain hMarkov hκ).symm

/-- **Strong converse for irreducible Markovian scheduling problems**: every probabilistic
scheduling problem with Markovian job distributions driven by an irreducible finite Markov
transition kernel satisfies the strong converse property. -/
theorem hasStrongConverse_of_markov_irreducible (S : ProbSchedulingProblem J M)
    {ν : Measure J} [IsProbabilityMeasure ν] {κ : ProbabilityTheory.Kernel J J}
    [ProbabilityTheory.IsMarkovKernel κ] [ProbabilityTheory.Kernel.IsIrreducible Measure.count κ]
    (hMarkov : S.IsMarkovDist ν κ) :
    S.HasStrongConverse :=
  S.hasStrongConverse_of_upperSpecRate_eq_lowerSpecRate
    (S.lowerSpecRate_eq_upperSpecRate_of_markov_irreducible hMarkov).symm

/-- **Strong converse for matrix-driven unichain Markovian scheduling problems**: every
probabilistic scheduling problem with Markovian job distributions driven by a unichain
row-stochastic matrix satisfies the strong converse property. -/
theorem hasStrongConverse_of_markov_matrix_unichain [DecidableEq J]
    (S : ProbSchedulingProblem J M) {ν : Measure J} [IsProbabilityMeasure ν]
    {P : Matrix J J ℝ} (hP : P.IsUnichain)
    (hMarkov : S.IsMarkovDist ν
      (Matrix.rowStochastic.toKernel
        (ProbabilityTheory.IsStochasticMatrix.toRowStochastic hP.isStochasticMatrix))) :
    S.HasStrongConverse :=
  S.hasStrongConverse_of_markov_unichain hMarkov
    ((Matrix.isUnichain_iff_isUnichain_toKernel_of_isStochasticMatrix
      hP.isStochasticMatrix).mp hP)

end ProbSchedulingProblem

/-- Specialization of `ProbSchedulingProblem.hasStrongConverse_of_iid` to the i.i.d. constructor
`ProbSchedulingProblem.ofIID`. -/
theorem hasStrongConverse_ofIID (procTime : J → ℕ) (speed : M → ℝ)
    (speed_pos : ∀ i : M, 0 < speed i) (μ : Measure J) [IsProbabilityMeasure μ] :
    (ProbSchedulingProblem.ofIID procTime speed speed_pos μ).HasStrongConverse :=
  (ProbSchedulingProblem.ofIID procTime speed speed_pos μ)
    |>.hasStrongConverse_of_upperSpecRate_eq_lowerSpecRate
      (lowerSpecRate_eq_upperSpecRate_ofIID procTime speed speed_pos μ).symm

export ProbSchedulingProblem (
  HasStrongConverse
  hasStrongConverse_def
  hasStrongConverse_of_upperSpecRate_eq_lowerSpecRate
  upperSpecRate_eq_lowerSpecRate_of_hasStrongConverse
  hasStrongConverse_iff_upperSpecRate_eq_lowerSpecRate
  hasStrongConverse_of_iid
  hasStrongConverse_of_markov_unichain
  hasStrongConverse_of_markov_irreducible
  hasStrongConverse_of_markov_matrix_unichain
)

end Core

/-! ### 4. Mixture Counterexample Where the Strong Converse Fails (Remark 1) -/

section MixtureCounterexample

/-- Two-component i.i.d. mixture scheduling problem on `Fin 2` jobs with unit-speed processing
times `![0, 1]` and `Fin 1` unit-speed machine `![1]`, where the `n`-job law is an equal mixture
`1/2 • (δ_0)^{⊗ n} + 1/2 • (δ_1)^{⊗ n}` of all-zero and all-one job sequences. -/
noncomputable def exampleMixtureNoStrongConverse : ProbSchedulingProblem (Fin 2) (Fin 1) where
  procTime := ![0, 1]
  speed := ![1]
  speed_pos := fun i ↦ by fin_cases i; norm_num
  dist := fun n ↦
    ENNReal.ofReal (1 / 2) • Measure.pi (fun _ : Fin n ↦ Measure.dirac (0 : Fin 2)) +
      ENNReal.ofReal (1 / 2) • Measure.pi (fun _ : Fin n ↦ Measure.dirac (1 : Fin 2))
  isProbabilityMeasure_dist := fun _ ↦
    { measure_univ := by
        simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
          measure_univ, smul_eq_mul, mul_one]
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        norm_num }

/-- Unit-speed processing times of `exampleMixtureNoStrongConverse` equal `![0, 1]`. -/
lemma exampleMixtureNoStrongConverse_procTime :
    exampleMixtureNoStrongConverse.procTime = ![0, 1] := rfl

/-- Machine speeds of `exampleMixtureNoStrongConverse` equal `![1]`. -/
lemma exampleMixtureNoStrongConverse_speed :
    exampleMixtureNoStrongConverse.speed = ![1] := rfl

/-- The `n`-job distribution of `exampleMixtureNoStrongConverse` is an equal two-component i.i.d.
Dirac mixture. -/
lemma exampleMixtureNoStrongConverse_dist (n : ℕ) :
    exampleMixtureNoStrongConverse.dist n =
      ENNReal.ofReal (1 / 2) • Measure.pi (fun _ : Fin n ↦ Measure.dirac 0) +
        ENNReal.ofReal (1 / 2) • Measure.pi (fun _ : Fin n ↦ Measure.dirac 1) := rfl

private lemma exampleMixtureNoStrongConverse_vSum :
    exampleMixtureNoStrongConverse.vSum = 1 := by
  rw [ProbSchedulingProblem.vSum_def, exampleMixtureNoStrongConverse_speed, Fin.sum_univ_one]
  norm_num

/-- The lower spectral rate of `exampleMixtureNoStrongConverse` equals `0`. -/
theorem exampleMixtureNoStrongConverse_lowerSpecRate :
    exampleMixtureNoStrongConverse.lowerSpecRate = 0 := by
  refine le_antisymm ?_ exampleMixtureNoStrongConverse.lowerSpecRate_nonneg
  refine csSup_le exampleMixtureNoStrongConverse.nonempty_lowerSpecRate_set ?_
  rintro β ⟨_, htend⟩
  by_contra! hβ
  have hge_half : ∀ n : ℕ, (1 / 2 : ℝ) ≤
      (exampleMixtureNoStrongConverse.dist n).real
        {js : Fin n → Fin 2 | exampleMixtureNoStrongConverse.normTotalProcTime js < β} := by
    intro n
    let A : Set (Fin n → Fin 2) :=
      {js : Fin n → Fin 2 | exampleMixtureNoStrongConverse.normTotalProcTime js < β}
    let js₀ : Fin n → Fin 2 := fun _ ↦ 0
    have hjs₀_mem : js₀ ∈ A := by
      rw [Set.mem_ofPred_eq, ProbSchedulingProblem.normTotalProcTime_def,
        ProbSchedulingProblem.totalProcTime_def, exampleMixtureNoStrongConverse_procTime]
      simp [js₀, hβ]
    have hsub : ({js₀} : Set (Fin n → Fin 2)) ⊆ A := Set.singleton_subset_iff.mpr hjs₀_mem
    let μ₀ : Measure (Fin n → Fin 2) := Measure.pi (fun _ : Fin n ↦ Measure.dirac 0)
    let μ₁ : Measure (Fin n → Fin 2) := Measure.pi (fun _ : Fin n ↦ Measure.dirac 1)
    have hpi0 : μ₀ {js₀} = 1 := by
      rw [Measure.pi_singleton]
      simp [js₀]
    have hpi0_real : μ₀.real {js₀} = 1 := by
      rw [measureReal_def, hpi0, ENNReal.toReal_one]
    have hfin0 : (ENNReal.ofReal (1 / 2) • μ₀) A ≠ ⊤ := by
      rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
    have hfin1 : (ENNReal.ofReal (1 / 2) • μ₁) A ≠ ⊤ := by
      rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
    have hdist_A : (exampleMixtureNoStrongConverse.dist n).real A =
        (1 / 2 : ℝ) * μ₀.real A + (1 / 2 : ℝ) * μ₁.real A := by
      rw [exampleMixtureNoStrongConverse_dist n, measureReal_add_apply hfin0 hfin1]
      congr 1
      · rw [measureReal_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
          ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num), ← measureReal_def]
      · rw [measureReal_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
          ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num), ← measureReal_def]
    have hmono0 : (1 : ℝ) ≤ μ₀.real A := by
      rw [← hpi0_real]
      exact measureReal_mono hsub
    have hnn1 : 0 ≤ (1 / 2 : ℝ) * μ₁.real A :=
      mul_nonneg (by norm_num) measureReal_nonneg
    dsimp only [A] at hdist_A
    linarith
  have hle0 := le_of_tendsto_of_tendsto tendsto_const_nhds htend (Eventually.of_forall hge_half)
  linarith

/-- The upper spectral rate of `exampleMixtureNoStrongConverse` equals `1`. -/
theorem exampleMixtureNoStrongConverse_upperSpecRate :
    exampleMixtureNoStrongConverse.upperSpecRate = 1 := by
  rw [upperSpecRate_of_two_iid_mixture exampleMixtureNoStrongConverse
    (Measure.dirac (0 : Fin 2)) (Measure.dirac (1 : Fin 2))
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    exampleMixtureNoStrongConverse_dist]
  rw [integral_dirac, integral_dirac, exampleMixtureNoStrongConverse_procTime,
    exampleMixtureNoStrongConverse_vSum]
  norm_num

/-- The optimal achievable rate of `exampleMixtureNoStrongConverse` equals `1`. -/
theorem exampleMixtureNoStrongConverse_optRate :
    exampleMixtureNoStrongConverse.optRate = 1 :=
  (optRate_eq_upperSpecRate exampleMixtureNoStrongConverse).trans
    exampleMixtureNoStrongConverse_upperSpecRate

/-- The two-component i.i.d. mixture scheduling problem `exampleMixtureNoStrongConverse` does not
satisfy the strong converse property, since its upper spectral rate (`1`) strictly exceeds its
lower spectral rate (`0`). -/
theorem exampleMixtureNoStrongConverse_not_hasStrongConverse :
    ¬ exampleMixtureNoStrongConverse.HasStrongConverse := by
  rw [exampleMixtureNoStrongConverse.hasStrongConverse_iff_upperSpecRate_eq_lowerSpecRate,
    exampleMixtureNoStrongConverse_upperSpecRate, exampleMixtureNoStrongConverse_lowerSpecRate]
  exact one_ne_zero

/-- **Reducible Markov-chain counterexample** (necessity of the unichain / unique-stationary-law
assumption in Proposition 2, Corollary 5, and Remark 1): `exampleMixtureNoStrongConverse` is
generated by the reducible identity Markov transition kernel `ProbabilityTheory.Kernel.id` on
`Fin 2` from the stationary initial distribution `ν = (1 / 2) • δ_0 + (1 / 2) • δ_1`, yet its
upper spectral rate (`1`) strictly exceeds the stationary expectation rate (`1 / 2`) and the
strong converse property fails. -/
theorem exampleMixtureNoStrongConverse_reducible_markov_counterexample :
    ∃ ν : Measure (Fin 2), IsProbabilityMeasure ν ∧
      exampleMixtureNoStrongConverse.IsMarkovDist ν ProbabilityTheory.Kernel.id ∧
      ProbabilityTheory.Kernel.id.Invariant ν ∧
      ¬ (ProbabilityTheory.Kernel.id : ProbabilityTheory.Kernel (Fin 2) (Fin 2)).IsUnichain ∧
      exampleMixtureNoStrongConverse.upperSpecRate ≠
        (∫ j : Fin 2, (exampleMixtureNoStrongConverse.procTime j : ℝ) ∂ν) /
          exampleMixtureNoStrongConverse.vSum ∧
      ¬ exampleMixtureNoStrongConverse.HasStrongConverse := by
  let ν : Measure (Fin 2) :=
    ENNReal.ofReal (1 / 2) • Measure.dirac (0 : Fin 2) +
      ENNReal.ofReal (1 / 2) • Measure.dirac (1 : Fin 2)
  have hprob : IsProbabilityMeasure ν :=
    { measure_univ := by
        dsimp [ν]
        simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
          measure_univ, smul_eq_mul, mul_one]
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        norm_num }
  have hmarkov : exampleMixtureNoStrongConverse.IsMarkovDist ν ProbabilityTheory.Kernel.id := by
    rw [ProbSchedulingProblem.isMarkovDist_iff_singleton]
    intro m w
    rw [exampleMixtureNoStrongConverse_dist (m + 1)]
    simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Measure.pi_singleton, ProbabilityTheory.Kernel.id_apply, Measure.dirac_apply]
    by_cases hconst : ∀ i : Fin m, w i.castSucc = w i.succ
    · have hw_eq : ∀ k : Fin (m + 1), w k = w 0 := by
        intro ⟨k, hk⟩
        induction k with
        | zero => rfl
        | succ k ih =>
            have hk' : k < m := Nat.lt_of_succ_lt_succ hk
            exact (hconst ⟨k, hk'⟩).symm.trans (ih (Nat.lt_trans hk' (Nat.lt_succ_self m)))
      have hprod1 :
          (∏ i : Fin m, ({w i.succ} : Set (Fin 2)).indicator (1 : Fin 2 → ENNReal) (w i.castSucc)) =
            1 :=
        Finset.prod_eq_one fun i _ ↦ by simp [hconst i]
      by_cases h0 : w 0 = 0
      · have hpi0 :
            (∏ i : Fin (m + 1), ({w i} : Set (Fin 2)).indicator (1 : Fin 2 → ENNReal) 0) = 1 :=
          Finset.prod_eq_one fun i _ ↦ by simp [hw_eq i, h0]
        have hpi1 :
            (∏ i : Fin (m + 1), ({w i} : Set (Fin 2)).indicator (1 : Fin 2 → ENNReal) 1) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (m + 1))) (by simp [h0])
        rw [hpi0, hpi1, hprod1, mul_one, mul_zero, add_zero, mul_one]
        dsimp [ν]
        simp [h0]
      · have h1 : w 0 = 1 := by omega
        have hpi0 :
            (∏ i : Fin (m + 1), ({w i} : Set (Fin 2)).indicator (1 : Fin 2 → ENNReal) 0) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (m + 1))) (by simp [h1])
        have hpi1 :
            (∏ i : Fin (m + 1), ({w i} : Set (Fin 2)).indicator (1 : Fin 2 → ENNReal) 1) = 1 :=
          Finset.prod_eq_one fun i _ ↦ by simp [hw_eq i, h1]
        rw [hpi0, hpi1, hprod1, mul_zero, zero_add, mul_one, mul_one]
        dsimp [ν]
        simp [h1]
    · push Not at hconst
      obtain ⟨i, hi⟩ := hconst
      have hprod0 :
          (∏ j : Fin m, ({w j.succ} : Set (Fin 2)).indicator (1 : Fin 2 → ENNReal) (w j.castSucc)) =
            0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
      have hpi0 :
          (∏ j : Fin (m + 1), ({w j} : Set (Fin 2)).indicator (1 : Fin 2 → ENNReal) 0) = 0 := by
        by_cases h1 : w i.castSucc = 0
        · have h2 : w i.succ ≠ 0 := fun h ↦ hi (h1.trans h.symm)
          exact Finset.prod_eq_zero (Finset.mem_univ i.succ) (by simp [h2])
        · exact Finset.prod_eq_zero (Finset.mem_univ i.castSucc) (by simp [h1])
      have hpi1 :
          (∏ j : Fin (m + 1), ({w j} : Set (Fin 2)).indicator (1 : Fin 2 → ENNReal) 1) = 0 := by
        by_cases h1 : w i.castSucc = 1
        · have h2 : w i.succ ≠ 1 := fun h ↦ hi (h1.trans h.symm)
          exact Finset.prod_eq_zero (Finset.mem_univ i.succ) (by simp [h2])
        · exact Finset.prod_eq_zero (Finset.mem_univ i.castSucc) (by simp [h1])
      rw [hpi0, hpi1, hprod0]; simp
  have hinv : ProbabilityTheory.Kernel.id.Invariant ν := by
    simp [ProbabilityTheory.Kernel.Invariant]
  have hnot_uni :
      ¬ (ProbabilityTheory.Kernel.id : ProbabilityTheory.Kernel (Fin 2) (Fin 2)).IsUnichain :=
    ProbabilityTheory.Kernel.not_isUnichain_id_fin_two.2
  have hint_ν : (∫ j : Fin 2, (exampleMixtureNoStrongConverse.procTime j : ℝ) ∂ν) = 1 / 2 := by
    dsimp [ν]
    have h0 : Integrable (fun j : Fin 2 ↦ (exampleMixtureNoStrongConverse.procTime j : ℝ))
        (ENNReal.ofReal (1 / 2) • Measure.dirac (0 : Fin 2)) :=
      (Integrable.of_finite (μ := Measure.dirac (0 : Fin 2))).smul_measure ENNReal.ofReal_ne_top
    have h1 : Integrable (fun j : Fin 2 ↦ (exampleMixtureNoStrongConverse.procTime j : ℝ))
        (ENNReal.ofReal (1 / 2) • Measure.dirac (1 : Fin 2)) :=
      (Integrable.of_finite (μ := Measure.dirac (1 : Fin 2))).smul_measure ENNReal.ofReal_ne_top
    rw [integral_add_measure h0 h1, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac, exampleMixtureNoStrongConverse_procTime]
    norm_num [ENNReal.toReal_ofReal]
  refine ⟨ν, hprob, hmarkov, hinv, hnot_uni, ?_,
    exampleMixtureNoStrongConverse_not_hasStrongConverse⟩
  rw [exampleMixtureNoStrongConverse_upperSpecRate, hint_ν, exampleMixtureNoStrongConverse_vSum]
  norm_num

end MixtureCounterexample

end Papers.arxiv_2401_15677

end
