module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Mastikhina, Oleg Senkevich, Dmitry
   Sirotkin, Danila Demin, Stanislav Moiseev, "An improvement of degree-based hashing (DBH)
   graph partition method, using a novel metric", arXiv:2404.07624,
   https://arxiv.org/abs/2404.07624. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2404_07624.Algorithms
public import Papers.arxiv_2404_07624.Metrics

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Expected Replication Factor for Random Vertex-Cut, DBH, and DBH-X

Formalization of Section 5.1 (**Theorem 5.1**, `main.tex:321-327`; **Theorem 5.2**,
`main.tex:333-349`; equation `\label{comparison_05}`, `main.tex:360-366`;
binomial expectation identity, `main.tex:376`) and Section 5.2 (`\label{eq:DBH}`,
`main.tex:432-453`) of Mastikhina, Senkevich, Sirotkin, Demin, and Moiseev,
*An improvement of degree-based hashing (DBH) graph partition method, using a novel metric*
(`arXiv:2404.07624`), proved under standard Lean axioms.

## Main results

- `expect_exists_mem_eq`: for a uniform random function `f : α → Fin m` (`m > 0`) and finite
  subset `S : Finset α`, the probability that `j` is hit by `S` is `1 - (1 - 1 / m) ^ |S|`.
- `random_expected_replicationFactor` and `random_pmf_expected_replicationFactor`:
  **Theorem 5.1** (`main.tex:321-327`), expected replication factor of randomized vertex-cut.
- `vertexHashed_expected_replicationFactor` and `vertexHashed_expected_replicationFactor_le_random`:
  expected replication factor and upper bound for any vertex-based endpoint selector
  (`main.tex:333-352, 360-366`).
- `dbh_expected_replicationFactor` and `dbh_pmf_expected_replicationFactor`:
  **Theorem 5.2** (`\label{th_dbh}`, `main.tex:333-349`) for DBH.
- `dbh_expected_rf_split_high_low`, `dbhX_expected_rf_split_high_low`, and
  `dbh_sub_dbhX_expected_rf_eq_low`: Section 5.2 decomposition (`eq:DBH`, `eq:DBH-X`,
  `main.tex:434-453`) showing DBH and DBH-X differ only on `V_low`.
- `binomial_expected_h_add_g`: `E[h_i + g_i] = b_i * d_i + 1 - b_i ^ d_i ≤ b_i * d_i + 1`
  (`main.tex:376`).
- `triangle_dbh_strict_improvement_witness`: concrete non-degenerate witness on `K_3` (`m = 2`)
  achieving `4 / 3 < 3 / 2`.
-/

public section

namespace Papers.arxiv_2404_07624

open scoped BigOperators

section FiniteUniformExpectation

/-- Under `Cslib.Probability.PMF.uniformOfFintype Ω`, the PMF expectation of `X : Ω → ℝ` equals
Mathlib's `Finset.expect` (`𝔼 ω : Ω, X ω`). -/
theorem sum_uniformOfFintype_toReal_mul {Ω : Type*} [Fintype Ω] [Nonempty Ω] (X : Ω → ℝ) :
    ∑ ω : Ω, (Cslib.Probability.PMF.uniformOfFintype Ω ω).toReal * X ω = 𝔼 ω : Ω, X ω := by
  rw [Fintype.expect_eq_sum_div_card]
  simp_rw [Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, inv_mul_eq_div]
  rw [Finset.sum_div]

/-- Exact hit probability under a uniform random assignment `f : α → Fin m` (`m > 0`): for any
subset `S : Finset α` and target `j : Fin m`, the expected indicator of `∃ x ∈ S, f x = j` is
`1 - (1 - 1 / m) ^ |S|`. -/
theorem expect_exists_mem_eq {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) {m : ℕ} (hm : 0 < m) (j : Fin m) :
    𝔼 f : α → Fin m, (if ∃ x ∈ S, f x = j then (1 : ℝ) else 0) =
      1 - (1 - 1 / (m : ℝ)) ^ S.card := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hcomp : ∀ f : α → Fin m,
      (if ∃ x ∈ S, f x = j then (1 : ℝ) else 0) =
        1 - (if ∀ x ∈ S, f x ≠ j then (1 : ℝ) else 0) := by
    intro f
    by_cases h : ∃ x ∈ S, f x = j
    · have hnot : ¬ ∀ x ∈ S, f x ≠ j := fun hall ↦
        let ⟨x, hx, hfx⟩ := h; hall x hx hfx
      rw [ite_eq_left_of_eq_true _ _ (eq_true h),
        ite_eq_right_of_eq_false _ _ (eq_false hnot), sub_zero]
    · have hall : ∀ x ∈ S, f x ≠ j := fun x hx hfx ↦ h ⟨x, hx, hfx⟩
      rw [ite_eq_right_of_eq_false _ _ (eq_false h),
        ite_eq_left_of_eq_true _ _ (eq_true hall), sub_self]
  simp_rw [hcomp]
  rw [Finset.expect_sub_distrib, Fintype.expect_const]
  congr 1
  rw [Fintype.expect_eq_sum_div_card, Finset.sum_boole]
  let T : α → Finset (Fin m) := fun x ↦ if x ∈ S then Finset.univ.erase j else Finset.univ
  have hfilter :
      (Finset.univ.filter fun f : α → Fin m ↦ ∀ x ∈ S, f x ≠ j) = Fintype.piFinset T := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, T]
    constructor
    · intro h x
      by_cases hx : x ∈ S
      · simp only [hx, ↓reduceIte, Finset.mem_erase, Finset.mem_univ, and_true]
        exact h x hx
      · simp only [hx, ↓reduceIte, Finset.mem_univ]
    · intro h x hx
      have hx' := h x
      simp only [hx, ↓reduceIte, Finset.mem_erase, Finset.mem_univ, and_true] at hx'
      exact hx'
  rw [hfilter, Fintype.card_piFinset, Fintype.card_fun, Fintype.card_fin]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
  have hden : ((m ^ Fintype.card α : ℕ) : ℝ) = ∏ _x : α, (m : ℝ) := by
    rw [Finset.prod_const, Finset.card_univ, Nat.cast_pow]
  rw [Nat.cast_prod, hden, ← Finset.prod_div_distrib]
  have hterm : ∀ x : α, ((T x).card : ℝ) / (m : ℝ) = if x ∈ S then 1 - 1 / (m : ℝ) else 1 := by
    intro x
    by_cases hx : x ∈ S
    · simp only [T, hx, ↓reduceIte, Finset.card_erase_of_mem (Finset.mem_univ j),
        Finset.card_univ, Fintype.card_fin]
      have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        simpa [Nat.cast_one] using Nat.cast_sub (R := ℝ) (Nat.succ_le_of_lt hm)
      rw [hcast]
      field_simp
    · simp only [T, hx, ↓reduceIte, Finset.card_univ, Fintype.card_fin]
      exact div_self hm_ne
  simp_rw [hterm]
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  have hfilt : (Finset.univ.filter fun x : α ↦ x ∈ S) = S := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hfilt]

end FiniteUniformExpectation

section ExpectedReplicationFactor

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Helper: number of edges in `G.edgeFinset` incident to `v` equals `G.degree v`. -/
private theorem card_incident_edges_eq_degree (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (Finset.univ.filter fun e : G.edgeFinset ↦ v ∈ (e : Sym2 V)).card = G.degree v := by
  rw [← G.card_incidenceFinset_eq_degree v]
  refine Finset.card_bij (fun e _ ↦ (e : Sym2 V)) ?_ ?_ ?_
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    rw [SimpleGraph.mem_incidenceFinset]
    exact ⟨SimpleGraph.mem_edgeFinset.mp e.property, he⟩
  · intro e₁ _ e₂ _ h
    exact Subtype.ext h
  · intro s hs
    rw [SimpleGraph.mem_incidenceFinset] at hs
    exact ⟨⟨s, SimpleGraph.mem_edgeFinset.mpr hs.1⟩,
      by simp only [Finset.mem_filter, Finset.mem_univ, true_and, hs.2], rfl⟩

/-- **Theorem 5.1** (`main.tex:321-327`): a uniform randomized vertex-cut of `G = (V, E)` into
`m > 0` partitions has expected replication factor
`E[(1 / |V|) * ∑_{v ∈ V} |A(v)|] = (m / |V|) * ∑_{v ∈ V} (1 - (1 - 1 / m) ^ d_v)`. -/
theorem random_expected_replicationFactor (G : SimpleGraph V) [DecidableRel G.Adj]
    {m : ℕ} (hm : 0 < m) :
    𝔼 π : G.edgeFinset → Fin m, replicationFactor G π =
      (m : ℝ) / (Fintype.card V : ℝ) *
        ∑ v : V, (1 - (1 - 1 / (m : ℝ)) ^ G.degree v) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  simp_rw [replicationFactor_eq_avg_vertexReplication]
  rw [← Finset.mul_expect, Finset.expect_sum_comm]
  have hv_exp : ∀ v : V,
      𝔼 π : G.edgeFinset → Fin m, (vertexReplication G π v : ℝ) =
        (m : ℝ) * (1 - (1 - 1 / (m : ℝ)) ^ G.degree v) := by
    intro v
    have hcard : ∀ π : G.edgeFinset → Fin m,
        (vertexReplication G π v : ℝ) =
          ∑ j : Fin m, if ∃ e ∈ Finset.univ.filter (fun e : G.edgeFinset ↦ v ∈ (e : Sym2 V)),
            π e = j then (1 : ℝ) else 0 := by
      intro π
      rw [vertexReplication_eq_sum_indicator]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hiff : v ∈ partVertices G π j ↔
          ∃ e ∈ Finset.univ.filter (fun e : G.edgeFinset ↦ v ∈ (e : Sym2 V)), π e = j := by
        rw [mem_partVertices_iff]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_comm]
      by_cases h : v ∈ partVertices G π j
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h),
          ite_eq_left_of_eq_true _ _ (eq_true (hiff.mp h))]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h),
          ite_eq_right_of_eq_false _ _ (eq_false (mt hiff.mpr h))]
    simp_rw [hcard]
    rw [Finset.expect_sum_comm]
    have hj : ∀ j : Fin m,
        𝔼 π : G.edgeFinset → Fin m,
            (if ∃ e ∈ Finset.univ.filter (fun e : G.edgeFinset ↦ v ∈ (e : Sym2 V)),
              π e = j then (1 : ℝ) else 0) =
          1 - (1 - 1 / (m : ℝ)) ^ G.degree v := by
      intro j
      rw [← card_incident_edges_eq_degree G v]
      refine (Finset.expect_congr rfl fun π _ ↦ ?_).trans
        (expect_exists_mem_eq (Finset.univ.filter fun e : G.edgeFinset ↦ v ∈ (e : Sym2 V)) hm j)
      by_cases h : ∃ e ∈ Finset.univ.filter (fun e : G.edgeFinset ↦ v ∈ (e : Sym2 V)), π e = j
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true h)]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h),
          ite_eq_right_of_eq_false _ _ (eq_false h)]
    simp_rw [hj]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp_rw [hv_exp, ← Finset.mul_sum]
  ring

/-- PMF formulation of **Theorem 5.1** (`main.tex:321-327`) using
`Cslib.Probability.PMF.uniformOfFintype (G.edgeFinset → Fin m)`. -/
theorem random_pmf_expected_replicationFactor (G : SimpleGraph V)
    [DecidableRel G.Adj] {m : ℕ} [NeZero m] :
    ∑ π : G.edgeFinset → Fin m,
        (Cslib.Probability.PMF.uniformOfFintype (G.edgeFinset → Fin m) π).toReal *
          replicationFactor G π =
      (m : ℝ) / (Fintype.card V : ℝ) *
        ∑ v : V, (1 - (1 - 1 / (m : ℝ)) ^ G.degree v) := by
  rw [sum_uniformOfFintype_toReal_mul]
  exact random_expected_replicationFactor G (NeZero.pos m)

/-- General vertex-hashed expected replication factor (`main.tex:333-352`): for ANY endpoint
selector `orient : EndpointSelector G` and uniform random vertex hash `vh : V → Fin m` (`m > 0`),
`E[RF] = (m / |V|) * ∑_{v ∈ V} (1 - (1 - 1 / m) ^ (h_v + g_v))`. -/
theorem vertexHashed_expected_replicationFactor (G : SimpleGraph V)
    [DecidableRel G.Adj] (orient : EndpointSelector G) {m : ℕ} (hm : 0 < m) :
    𝔼 vh : V → Fin m, replicationFactor G (vertexHashedPartition G orient vh) =
      (m : ℝ) / (Fintype.card V : ℝ) *
        ∑ v : V, (1 - (1 - 1 / (m : ℝ)) ^
          (decentralCount G orient v + centralIndicator G orient v)) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  simp_rw [replicationFactor_eq_avg_vertexReplication]
  rw [← Finset.mul_expect, Finset.expect_sum_comm]
  have hv_exp : ∀ v : V,
      𝔼 vh : V → Fin m, (vertexReplication G (vertexHashedPartition G orient vh) v : ℝ) =
        (m : ℝ) * (1 - (1 - 1 / (m : ℝ)) ^
          (decentralCount G orient v + centralIndicator G orient v)) := by
    intro v
    have hcard : ∀ vh : V → Fin m,
        (vertexReplication G (vertexHashedPartition G orient vh) v : ℝ) =
          ∑ j : Fin m, if ∃ w ∈ hashedEndpoints G orient v, vh w = j then (1 : ℝ) else 0 := by
      intro vh
      rw [vertexReplication_eq_sum_indicator]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      exact if_congr (mem_partVertices_vertexHashedPartition_iff G orient vh j v) rfl rfl
    simp_rw [hcard]
    rw [Finset.expect_sum_comm]
    have hj : ∀ j : Fin m,
        𝔼 vh : V → Fin m,
            (if ∃ w ∈ hashedEndpoints G orient v, vh w = j then (1 : ℝ) else 0) =
          1 - (1 - 1 / (m : ℝ)) ^
            (decentralCount G orient v + centralIndicator G orient v) := by
      intro j
      rw [← card_hashedEndpoints_eq G orient v]
      convert expect_exists_mem_eq (hashedEndpoints G orient v) hm j using 1
    simp_rw [hj]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp_rw [hv_exp, ← Finset.mul_sum]
  ring

/-- Inequality `\label{comparison_05}` (`main.tex:339, 360-366`): for any endpoint selector `orient`
and `m > 0`, the vertex-hashed expected replication factor is at most the randomized vertex-cut
expected replication factor. -/
theorem vertexHashed_expected_replicationFactor_le_random (G : SimpleGraph V)
    [DecidableRel G.Adj] (orient : EndpointSelector G) {m : ℕ} (hm : 0 < m) :
    𝔼 vh : V → Fin m, replicationFactor G (vertexHashedPartition G orient vh) ≤
      𝔼 π : G.edgeFinset → Fin m, replicationFactor G π := by
  rw [vertexHashed_expected_replicationFactor G orient hm,
    random_expected_replicationFactor G hm]
  have hcoef : (0 : ℝ) ≤ (m : ℝ) / (Fintype.card V : ℝ) := by positivity
  refine mul_le_mul_of_nonneg_left ?_ hcoef
  refine Finset.sum_le_sum fun v _ ↦ ?_
  have hbase_nn : (0 : ℝ) ≤ 1 - 1 / (m : ℝ) := by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hdiv : 1 / (m : ℝ) ≤ 1 := div_le_one_of_le₀ hm1 (by linarith)
    linarith
  have hbase_le : 1 - 1 / (m : ℝ) ≤ 1 := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hdiv : 0 < 1 / (m : ℝ) := div_pos one_pos hm_pos
    linarith
  have hexp : decentralCount G orient v + centralIndicator G orient v ≤ G.degree v :=
    decentralCount_add_centralIndicator_le_degree G orient v
  have hpow : (1 - 1 / (m : ℝ)) ^ G.degree v ≤
      (1 - 1 / (m : ℝ)) ^ (decentralCount G orient v + centralIndicator G orient v) :=
    pow_le_pow_of_le_one hbase_nn hbase_le hexp
  linarith

end ExpectedReplicationFactor

section DBHAndDBHXExpectedRF

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- **Theorem 5.2** (`\label{th_dbh}`, `main.tex:333-349`): DBH for `m > 0` partitions has
expected replication factor `(m / |V|) * ∑_{v ∈ V} (1 - (1 - 1 / m)^(h_v + g_v))`, which is at
most the randomized vertex-cut expected replication factor
`(m / |V|) * ∑_{v ∈ V} (1 - (1 - 1 / m)^(d_v))`. -/
theorem dbh_expected_replicationFactor (G : SimpleGraph V) [DecidableRel G.Adj]
    {m : ℕ} (hm : 0 < m) :
    𝔼 vh : V → Fin m, replicationFactor G (vertexHashedPartition G (dbhSelector G) vh) =
      (m : ℝ) / (Fintype.card V : ℝ) *
        ∑ v : V, (1 - (1 - 1 / (m : ℝ)) ^
          (decentralCount G (dbhSelector G) v + centralIndicator G (dbhSelector G) v)) ∧
    𝔼 vh : V → Fin m, replicationFactor G (vertexHashedPartition G (dbhSelector G) vh) ≤
      (m : ℝ) / (Fintype.card V : ℝ) *
        ∑ v : V, (1 - (1 - 1 / (m : ℝ)) ^ G.degree v) := by
  refine ⟨vertexHashed_expected_replicationFactor G (dbhSelector G) hm, ?_⟩
  rw [← random_expected_replicationFactor G hm]
  exact vertexHashed_expected_replicationFactor_le_random G (dbhSelector G) hm

/-- PMF formulation of **Theorem 5.2** (`\label{th_dbh}`, `main.tex:333-349`) using
`Cslib.Probability.PMF.uniformOfFintype (V → Fin m)`. -/
theorem dbh_pmf_expected_replicationFactor (G : SimpleGraph V) [DecidableRel G.Adj]
    {m : ℕ} [NeZero m] :
    ∑ vh : V → Fin m,
        (Cslib.Probability.PMF.uniformOfFintype (V → Fin m) vh).toReal *
          replicationFactor G (vertexHashedPartition G (dbhSelector G) vh) =
      (m : ℝ) / (Fintype.card V : ℝ) *
        ∑ v : V, (1 - (1 - 1 / (m : ℝ)) ^
          (decentralCount G (dbhSelector G) v + centralIndicator G (dbhSelector G) v)) := by
  rw [sum_uniformOfFintype_toReal_mul]
  exact (dbh_expected_replicationFactor G (NeZero.pos m)).1

/-- Equation `\label{eq:DBH}` (`main.tex:434-439`): decomposition of the DBH expected replication
factor into high-degree (`d_v > τ`) and low-degree (`d_v ≤ τ`) vertex sums. -/
theorem dbh_expected_rf_split_high_low (G : SimpleGraph V) [DecidableRel G.Adj]
    (τ : ℕ) {m : ℕ} (hm : 0 < m) :
    𝔼 vh : V → Fin m, replicationFactor G (vertexHashedPartition G (dbhSelector G) vh) =
      (m : ℝ) / (Fintype.card V : ℝ) *
        (∑ v ∈ highDegreeVertices G τ, (1 - (1 - 1 / (m : ℝ)) ^
            (decentralCount G (dbhSelector G) v + centralIndicator G (dbhSelector G) v)) +
         ∑ v ∈ lowDegreeVertices G τ, (1 - (1 - 1 / (m : ℝ)) ^
            (decentralCount G (dbhSelector G) v + centralIndicator G (dbhSelector G) v))) := by
  rw [(dbh_expected_replicationFactor G hm).1]
  congr 1
  rw [← Finset.sum_union (disjoint_high_low_degreeVertices G τ),
    high_union_low_degreeVertices_eq_univ G τ]

/-- Equation `\label{eq:DBH-X}` (`main.tex:445-450`): decomposition of the threshold-`τ` DBH-X
expected replication factor into high-degree (`d_v > τ`) and low-degree (`d_v ≤ τ`) vertex sums.
-/
theorem dbhX_expected_rf_split_high_low (G : SimpleGraph V) [DecidableRel G.Adj]
    (τ : ℕ) {m : ℕ} (hm : 0 < m) :
    𝔼 vh : V → Fin m, replicationFactor G (vertexHashedPartition G (dbhXSelector G τ) vh) =
      (m : ℝ) / (Fintype.card V : ℝ) *
        (∑ v ∈ highDegreeVertices G τ, (1 - (1 - 1 / (m : ℝ)) ^
            (decentralCount G (dbhXSelector G τ) v +
              centralIndicator G (dbhXSelector G τ) v)) +
         ∑ v ∈ lowDegreeVertices G τ, (1 - (1 - 1 / (m : ℝ)) ^
            (decentralCount G (dbhXSelector G τ) v +
              centralIndicator G (dbhXSelector G τ) v))) := by
  rw [vertexHashed_expected_replicationFactor G (dbhXSelector G τ) hm]
  congr 1
  rw [← Finset.sum_union (disjoint_high_low_degreeVertices G τ),
    high_union_low_degreeVertices_eq_univ G τ]

/-- High-degree cancellation (`main.tex:452`): the difference between DBH and DBH-X expected
replication factors depends exclusively on low-degree vertices `v ∈ V_low`. -/
theorem dbh_sub_dbhX_expected_rf_eq_low (G : SimpleGraph V) [DecidableRel G.Adj]
    (τ : ℕ) {m : ℕ} (hm : 0 < m) :
    (𝔼 vh : V → Fin m, replicationFactor G (vertexHashedPartition G (dbhSelector G) vh)) -
        (𝔼 vh : V → Fin m, replicationFactor G (vertexHashedPartition G (dbhXSelector G τ) vh)) =
      (m : ℝ) / (Fintype.card V : ℝ) *
        (∑ v ∈ lowDegreeVertices G τ, (1 - (1 - 1 / (m : ℝ)) ^
            (decentralCount G (dbhSelector G) v + centralIndicator G (dbhSelector G) v)) -
         ∑ v ∈ lowDegreeVertices G τ, (1 - (1 - 1 / (m : ℝ)) ^
            (decentralCount G (dbhXSelector G τ) v +
              centralIndicator G (dbhXSelector G τ) v))) := by
  rw [dbh_expected_rf_split_high_low G τ hm, dbhX_expected_rf_split_high_low G τ hm]
  have hhigh :
      ∑ v ∈ highDegreeVertices G τ, (1 - (1 - 1 / (m : ℝ)) ^
          (decentralCount G (dbhXSelector G τ) v + centralIndicator G (dbhXSelector G τ) v)) =
      ∑ v ∈ highDegreeVertices G τ, (1 - (1 - 1 / (m : ℝ)) ^
          (decentralCount G (dbhSelector G) v + centralIndicator G (dbhSelector G) v)) := by
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    rw [decentralCount_dbhX_eq_dbh_of_high G τ hv, centralIndicator_dbhX_eq_dbh_of_high G τ hv]
  rw [hhigh]
  ring

end DBHAndDBHXExpectedRF

section BinomialExpectation

/-- Binomial expectation identity (`main.tex:376`): if each of `d` incident edges is independently
decentrally hashed with probability `b ∈ [0, 1]`, then
`E[h_i + g_i] = b * d + 1 - b ^ d ≤ b * d + 1`. -/
theorem binomial_expected_h_add_g (d : ℕ) {b : ℝ} (hb0 : 0 ≤ b) :
    (∑ k ∈ Finset.range (d + 1),
        (d.choose k : ℝ) * b ^ k * (1 - b) ^ (d - k) *
          ((k : ℝ) + if k < d then (1 : ℝ) else 0) =
      b * (d : ℝ) + 1 - b ^ d) ∧
    b * (d : ℝ) + 1 - b ^ d ≤ b * (d : ℝ) + 1 := by
  have hpow_nn : 0 ≤ b ^ d := pow_nonneg hb0 d
  refine ⟨?_, by linarith⟩
  have hsplit :
      ∑ k ∈ Finset.range (d + 1),
          (d.choose k : ℝ) * b ^ k * (1 - b) ^ (d - k) *
            ((k : ℝ) + if k < d then (1 : ℝ) else 0) =
        (∑ k ∈ Finset.range (d + 1),
          (d.choose k : ℝ) * b ^ k * (1 - b) ^ (d - k) * (k : ℝ)) +
        (∑ k ∈ Finset.range (d + 1),
          (d.choose k : ℝ) * b ^ k * (1 - b) ^ (d - k) * (if k < d then (1 : ℝ) else 0)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsplit]
  have hbinom : ∀ n : ℕ,
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * b ^ k * (1 - b) ^ (n - k) = 1 := by
    intro n
    calc ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * b ^ k * (1 - b) ^ (n - k)
        = ∑ k ∈ Finset.range (n + 1), b ^ k * (1 - b) ^ (n - k) * (n.choose k : ℝ) :=
          Finset.sum_congr rfl fun k _ ↦ by ring
      _ = (b + (1 - b)) ^ n := (add_pow b (1 - b) n).symm
      _ = 1 := by rw [add_sub_cancel, one_pow]
  have hsecond :
      ∑ k ∈ Finset.range (d + 1),
          (d.choose k : ℝ) * b ^ k * (1 - b) ^ (d - k) * (if k < d then (1 : ℝ) else 0) =
        1 - b ^ d := by
    rw [Finset.sum_range_succ]
    have hlast : ¬ d < d := lt_irrefl d
    simp only [hlast, ↓reduceIte, mul_zero, add_zero]
    have hpre :
        ∑ k ∈ Finset.range d,
            (d.choose k : ℝ) * b ^ k * (1 - b) ^ (d - k) * (if k < d then (1 : ℝ) else 0) =
          ∑ k ∈ Finset.range d, (d.choose k : ℝ) * b ^ k * (1 - b) ^ (d - k) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hlt : k < d := Finset.mem_range.mp hk
      simp only [hlt, ↓reduceIte, mul_one]
    rw [hpre]
    have hfull := hbinom d
    rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero,
      mul_one] at hfull
    linarith
  have hfirst :
      ∑ k ∈ Finset.range (d + 1),
          (d.choose k : ℝ) * b ^ k * (1 - b) ^ (d - k) * (k : ℝ) = b * (d : ℝ) := by
    cases d with
    | zero => simp
    | succ n =>
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, mul_zero, add_zero]
      have hrew :
          ∑ k ∈ Finset.range (n + 1),
              ((n + 1).choose (k + 1) : ℝ) * b ^ (k + 1) * (1 - b) ^ (n + 1 - (k + 1)) *
                ((k + 1 : ℕ) : ℝ) =
            b * ((n + 1 : ℕ) : ℝ) *
              ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * b ^ k * (1 - b) ^ (n - k) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hch : (n + 1) * n.choose k = (n + 1).choose (k + 1) * (k + 1) :=
          Nat.add_one_mul_choose_eq n k
        have hchR : ((n + 1 : ℕ) : ℝ) * (n.choose k : ℝ) =
            ((n + 1).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) := by
          exact_mod_cast hch
        have hsub : n + 1 - (k + 1) = n - k := by omega
        rw [hsub, pow_succ]
        calc ((n + 1).choose (k + 1) : ℝ) * (b ^ k * b) * (1 - b) ^ (n - k) * ((k + 1 : ℕ) : ℝ)
            = (((n + 1).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ)) *
                (b * (b ^ k * (1 - b) ^ (n - k))) := by ring
          _ = (((n + 1 : ℕ) : ℝ) * (n.choose k : ℝ)) *
                (b * (b ^ k * (1 - b) ^ (n - k))) := by rw [← hchR]
          _ = b * ((n + 1 : ℕ) : ℝ) * ((n.choose k : ℝ) * b ^ k * (1 - b) ^ (n - k)) := by ring
      rw [hrew, hbinom n, mul_one]
  linarith

end BinomialExpectation

section ConcreteWitness

/-- Non-degenerate concrete witness for **Theorems 5.1 and 5.2**: on the triangle `K_3` with
`m = 2` partitions, randomized vertex-cut has expected replication factor `3 / 2`, while DBH
achieves expected replication factor `4 / 3 < 3 / 2`. -/
theorem triangle_dbh_strict_improvement_witness :
    (𝔼 π : (⊤ : SimpleGraph (Fin 3)).edgeFinset → Fin 2,
        replicationFactor (⊤ : SimpleGraph (Fin 3)) π) = (3 / 2 : ℝ) ∧
    (𝔼 vh : Fin 3 → Fin 2,
        replicationFactor (⊤ : SimpleGraph (Fin 3))
          (vertexHashedPartition (⊤ : SimpleGraph (Fin 3))
            (dbhSelector (⊤ : SimpleGraph (Fin 3))) vh)) = (4 / 3 : ℝ) ∧
    (𝔼 vh : Fin 3 → Fin 2,
        replicationFactor (⊤ : SimpleGraph (Fin 3))
          (vertexHashedPartition (⊤ : SimpleGraph (Fin 3))
            (dbhSelector (⊤ : SimpleGraph (Fin 3))) vh)) <
      (𝔼 π : (⊤ : SimpleGraph (Fin 3)).edgeFinset → Fin 2,
        replicationFactor (⊤ : SimpleGraph (Fin 3)) π) := by
  have hrand :
      (𝔼 π : (⊤ : SimpleGraph (Fin 3)).edgeFinset → Fin 2,
          replicationFactor (⊤ : SimpleGraph (Fin 3)) π) = (3 / 2 : ℝ) := by
    rw [random_expected_replicationFactor (⊤ : SimpleGraph (Fin 3)) (by omega)]
    have hd : ∀ v : Fin 3, (⊤ : SimpleGraph (Fin 3)).degree v = 2 := by decide
    simp_rw [hd]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have hdbh :
      (𝔼 vh : Fin 3 → Fin 2,
          replicationFactor (⊤ : SimpleGraph (Fin 3))
            (vertexHashedPartition (⊤ : SimpleGraph (Fin 3))
              (dbhSelector (⊤ : SimpleGraph (Fin 3))) vh)) = (4 / 3 : ℝ) := by
    rw [(dbh_expected_replicationFactor (⊤ : SimpleGraph (Fin 3)) (by omega)).1]
    have h0 :
        decentralCount (⊤ : SimpleGraph (Fin 3)) (dbhSelector (⊤ : SimpleGraph (Fin 3))) 0 +
          centralIndicator (⊤ : SimpleGraph (Fin 3)) (dbhSelector (⊤ : SimpleGraph (Fin 3))) 0 =
        1 := by
      rw [centralIndicator_eq_ite, decentralCount_dbh_eq]
      decide
    have h1 :
        decentralCount (⊤ : SimpleGraph (Fin 3)) (dbhSelector (⊤ : SimpleGraph (Fin 3))) 1 +
          centralIndicator (⊤ : SimpleGraph (Fin 3)) (dbhSelector (⊤ : SimpleGraph (Fin 3))) 1 =
        2 := by
      rw [centralIndicator_eq_ite, decentralCount_dbh_eq]
      decide
    have h2 :
        decentralCount (⊤ : SimpleGraph (Fin 3)) (dbhSelector (⊤ : SimpleGraph (Fin 3))) 2 +
          centralIndicator (⊤ : SimpleGraph (Fin 3)) (dbhSelector (⊤ : SimpleGraph (Fin 3))) 2 =
        2 := by
      rw [centralIndicator_eq_ite, decentralCount_dbh_eq]
      decide
    rw [Fin.sum_univ_three, h0, h1, h2]
    norm_num
  exact ⟨hrand, hdbh, by linarith⟩

end ConcreteWitness

end Papers.arxiv_2404_07624
