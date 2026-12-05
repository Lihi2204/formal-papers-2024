module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Dobrick, Florian G. Martin,
   "Well-posedness and long-term behaviour of buffered flows in infinite networks",
   arXiv:2404.14090, https://arxiv.org/abs/2404.14090. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_14090.FlowOperator
public import Papers.arxiv_2404_14090.ConcreteNetworks

import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.Semigroups.Generator.Uniqueness
import TauCeti.LinearAlgebra.LinearPMap.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Well-Posedness of Buffered Network Flows

This module proves well-posedness of the unperturbed diagonal-transport problem `u' = C u` and of
the full buffered network flow problem `u' = A u` on the canonical state space
`StateSpace net = ℓ¹(E; L¹((0, 1))) ×₁ ℓ¹(B)` for arbitrary countable locally finite buffered
networks `net : BufferedNetwork V` (finite or infinite buffer set `B`, bounded or unbounded
positive release rates `(k_v)_{v ∈ B}`), together with the graph-norm analysis of the buffer-inflow
perturbation `A - C`:

1. **Bounded diagonal operators on `ℓ¹` and Neumann invertibility**: `diagOfBounded`,
   `norm_diagOfBounded_le`, and `isUnit_diagOfBounded_sub_of_norm_lt` (building on `diagL1` and
   `isUnit_diagL1_sub_of_norm_lt_sInf` from `BufferedNetwork`), proving invertibility of
   `diag(y) - T` whenever `inf_i y_i > ‖T‖`.
2. **Density of `flowDomain net` in `StateSpace net`**: `dense_flowDomain`, proved for all
   `net : BufferedNetwork V` via finite-support buffer truncation, local finiteness of outgoing
   edge sets, and boundary-prescribed `W^{1,1}((0, 1))` density in `L¹((0, 1))`.
3. **Surjectivity of `λ I - C` and well-posedness of the unperturbed problem**:
   `exists_unperturbedResolvent_solution` (giving the explicit edge-ODE and buffer resolvent
   representation), `exists_surjective_smul_sub_unperturbedGenerator`,
   `exists_positive_contractionSemigroup_unperturbedGenerator`, `unperturbedSemigroup`, and
   positivity and contractivity of `(unperturbedGenerator net).resolvent μ` for all `μ > 0`.
4. **Graph-norm boundedness, positivity, finite-buffer compactness, and infinite-buffer
   counterexample for `A - C`**:
   - `bufferInflowGraphCLM`: `A - C` as a positive continuous linear operator
     `GraphDomain (unperturbedGenerator net) →L[ℝ] StateSpace net` with
     `perturbByGraphCLM (unperturbedGenerator net) (bufferInflowGraphCLM net) = flowGenerator net`;
   - `isCompactOperator_bufferInflowGraphCLM_of_finite_buffered`: compactness of
     `bufferInflowGraphCLM net` whenever `[Finite net.Buf]`, yielding stochastic generation via
     `exists_stochastic_contractionSemigroup_perturbByGraphCLM_of_positive`
     (`exists_stochastic_contractionSemigroup_flowGenerator_of_finite_buffered`);
   - `not_isCompactOperator_bufferInflowGraphCLM_bilateralPath`: explicit counterexample on
     `bilateralPathBufferedNetwork` (`V = ℤ`, `B = ℤ`, `c_e ≡ 1`, `k_v ≡ 1`) showing that
     `bufferInflowGraphCLM` is **not** compact when `B` is infinite.
5. **Unconditional stochastic generation for the full flow operator `A`**:
   `exists_surjective_smul_sub_flowGenerator`,
   `exists_stochastic_contractionSemigroup_flowGenerator`, the canonical stochastic contraction
   semigroup `flowSemigroup net`, and generator uniqueness `eq_flowSemigroup_of_generator_eq` —
   valid unconditionally for all `net : BufferedNetwork V` (including infinite `B` and unbounded
   release rates `k_v`).

## Main declarations

- `Papers.«arxiv-2404.14090».diagOfBounded`
- `Papers.«arxiv-2404.14090».isUnit_diagOfBounded_sub_of_norm_lt`
- `Papers.«arxiv-2404.14090».dense_flowDomain`
- `Papers.«arxiv-2404.14090».exists_unperturbedResolvent_solution`
- `Papers.«arxiv-2404.14090».exists_surjective_smul_sub_unperturbedGenerator`
- `Papers.«arxiv-2404.14090».exists_positive_contractionSemigroup_unperturbedGenerator`
- `Papers.«arxiv-2404.14090».unperturbedSemigroup`
- `Papers.«arxiv-2404.14090».bufferInflowGraphCLM`
- `Papers.«arxiv-2404.14090».isPositive_bufferInflowGraphCLM`
- `Papers.«arxiv-2404.14090».isCompactOperator_bufferInflowGraphCLM_of_finite_buffered`
- `Papers.«arxiv-2404.14090».not_isCompactOperator_bufferInflowGraphCLM_bilateralPath`
- `Papers.«arxiv-2404.14090».exists_surjective_smul_sub_flowGenerator`
- `Papers.«arxiv-2404.14090».exists_stochastic_contractionSemigroup_flowGenerator`
- `Papers.«arxiv-2404.14090».flowSemigroup`
- `Papers.«arxiv-2404.14090».isStochasticSemigroup_flowSemigroup`
- `Papers.«arxiv-2404.14090».eq_flowSemigroup_of_generator_eq`

## Source correspondence

- Section 4 (`\label{section:well-posedness-of-the-network-flow}`, `arXiv:2404.14090v2`):
  - Diagonal lower-bound lemma (`\label{lemma:bounded-below}`, lines 581–595):
    `diagOfBounded`, `isUnit_diagOfBounded_sub_of_norm_lt`.
  - Surjectivity of `λ - C` and explicit ODE solution (`\label{lemma:lambda-C-is-surjective}`,
    `\eqref{eq:resolvent-c}`, lines 597–642):
    `exists_unperturbedResolvent_solution`, `exists_surjective_smul_sub_unperturbedGenerator`,
    `mem_resolventSet_and_isPositive_resolvent_unperturbedGenerator`.
  - Unperturbed well-posedness and domain density
    (`\label{proposition:well-posedness-of-network-flow-without-perturbation}`, lines 644–658):
    `dense_flowDomain`, `exists_positive_contractionSemigroup_unperturbedGenerator`,
    `unperturbedSemigroup`.
  - Perturbation compactness (`\label{lemma:compact-perturbation}`, lines 682–704):
    `bufferInflowGraphCLM`, `isCompactOperator_bufferInflowGraphCLM_of_finite_buffered`,
    `not_isCompactOperator_bufferInflowGraphCLM_bilateralPath`.
  - Full network flow well-posedness (`\label{theorem:well-posedness-of-network-flow-problem}`,
    lines 708–714):
    `exists_stochastic_contractionSemigroup_flowGenerator_of_finite_buffered`,
    `exists_surjective_smul_sub_flowGenerator`,
    `exists_stochastic_contractionSemigroup_flowGenerator`, `flowSemigroup`.

## Formalization notes

- In Lemma 4.8 (`\label{lemma:compact-perturbation}`, `arXiv:2404.14090v2`, lines 682–704), the
  estimate `\eqref{eq:operator-norm-estimate}` bounds `‖(A - C) - K_n‖_{D(A) → X}` by
  `∑_{e ∈ E} c_e(0) ∑_{v ∈ B_{n + 1}} φ^+_{v, e}` and applies the dominated convergence theorem as
  `n → ∞`. Because each edge `e` has a unique head vertex, `∑_{v ∈ B_{n + 1}} φ^+_{v, e}` equals `1`
  whenever `head(e) ∈ B_{n + 1}`, so whenever `B` is infinite this series over `e ∈ E` is `+∞`
  for every `n` rather than dominated by an `ℓ¹(E)` majorant. In fact, Lemma 4.8 does not hold for
  infinite `B`: on `bilateralPathBufferedNetwork` (`V = ℤ`, `B = ℤ`, `c_e ≡ 1`, `k_v ≡ 1`),
  `not_isCompactOperator_bufferInflowGraphCLM_bilateralPath` exhibits a graph-norm-bounded sequence
  in `D(A)` whose images under `A - C` are the standard unit basis vectors `(0, δ_{n + 1})` at
  pairwise `ℓ¹`-distance `2`. Compactness holds when `[Finite net.Buf]`
  (`isCompactOperator_bufferInflowGraphCLM_of_finite_buffered`), and Theorem 4.9 itself remains
  unconditionally valid for all `net : BufferedNetwork V` (including infinite `B` and unbounded
  release rates `k_v`) via direct surjectivity of `λ I - A` and Phillips' theorem
  (`exists_stochastic_contractionSemigroup_flowGenerator`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2404_14090

open Filter MeasureTheory Set TauCeti.Semigroups
open scoped ENNReal NNReal Topology

/-! ### 1. PreLp-Free `ℓ¹` Helpers and Bounded Diagonal Operators on `ℓ¹` -/

private lemma lp_zero_apply' {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
    {p : ℝ≥0∞} (i : ι) : (0 : lp E p) i = 0 := rfl

private lemma lp_neg_apply' {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
    {p : ℝ≥0∞} (x : lp E p) (i : ι) : (-x) i = -(x i) := rfl

private lemma lp_add_apply' {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
    {p : ℝ≥0∞} (x y : lp E p) (i : ι) : (x + y) i = x i + y i := rfl

private lemma lp_sub_apply' {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
    {p : ℝ≥0∞} (x y : lp E p) (i : ι) : (x - y) i = x i - y i := rfl

private lemma lp_smul_apply' {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, NormedSpace ℝ (E i)] {p : ℝ≥0∞} (c : ℝ) (x : lp E p) (i : ι) :
    (c • x) i = c • (x i) := rfl

private lemma summable_norm_lp_one' {ι : Type*} {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] (x : lp E 1) :
    Summable (fun i : ι ↦ ‖x i‖) := by
  simpa using (lp.hasSum_norm (by simp : 0 < (1 : ℝ≥0∞).toReal) x).summable

private lemma norm_lp_one_eq_tsum' {ι : Type*} {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] (x : lp E 1) :
    ‖x‖ = ∑' i : ι, ‖x i‖ := by
  simpa using (lp.hasSum_norm (by simp : 0 < (1 : ℝ≥0∞).toReal) x).tsum_eq.symm

section DiagonalL1

/-- Continuous linear diagonal multiplication operator `x ↦ (y_i x_i)_{i ∈ ι}` on `ℓ¹(ι)`
associated to a uniformly bounded multiplier `y : ι → ℝ`, wrapping `diagL1` on `ℓ^∞(ι)`. -/
def diagOfBounded {ι : Type*} (y : ι → ℝ) (hy : ∃ M : ℝ, ∀ i : ι, |y i| ≤ M) :
    lp (fun _ : ι ↦ ℝ) 1 →L[ℝ] lp (fun _ : ι ↦ ℝ) 1 :=
  diagL1 ⟨y, memℓp_infty ⟨hy.choose, by
    rintro _ ⟨i, rfl⟩
    simpa [Real.norm_eq_abs] using hy.choose_spec i⟩⟩

@[simp, grind =]
theorem diagOfBounded_apply {ι : Type*} (y : ι → ℝ) (hy : ∃ M : ℝ, ∀ i : ι, |y i| ≤ M)
    (x : lp (fun _ : ι ↦ ℝ) 1) (i : ι) :
    diagOfBounded y hy x i = y i * x i := rfl

theorem norm_diagOfBounded_le {ι : Type*} {y : ι → ℝ} (hy : ∃ M : ℝ, ∀ i : ι, |y i| ≤ M)
    {B : ℝ} (hB0 : 0 ≤ B) (hBy : ∀ i : ι, |y i| ≤ B) :
    ‖diagOfBounded y hy‖ ≤ B := by
  refine ContinuousLinearMap.opNorm_le_bound _ hB0 fun x ↦ ?_
  rw [norm_lp_one_eq_tsum', norm_lp_one_eq_tsum', ← tsum_mul_left]
  refine (summable_norm_lp_one' (diagOfBounded y hy x)).tsum_le_tsum (fun i ↦ ?_)
    ((summable_norm_lp_one' x).mul_left B)
  rw [diagOfBounded_apply, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hBy i) (abs_nonneg _)

/-- If a bounded sequence `y : ι → ℝ` satisfies `m ≤ y i` with `‖T‖ < m`, then
`diagOfBounded y hy - T` is an invertible bounded linear operator (`IsUnit`) on `ℓ¹(ι)`. -/
theorem isUnit_diagOfBounded_sub_of_norm_lt {ι : Type*} {y : ι → ℝ}
    (hy : ∃ M : ℝ, ∀ i : ι, |y i| ≤ M)
    {T : lp (fun _ : ι ↦ ℝ) 1 →L[ℝ] lp (fun _ : ι ↦ ℝ) 1} {m : ℝ}
    (hm_lt : ‖T‖ < m) (hmy : ∀ i : ι, m ≤ y i) :
    IsUnit (diagOfBounded y hy - T) := by
  by_cases hne : Nonempty ι
  · refine isUnit_diagL1_sub_of_norm_lt_sInf T _ (hm_lt.trans_le ?_)
    exact le_csInf (Set.range_nonempty _) (by rintro _ ⟨i, rfl⟩; exact hmy i)
  · have hEmpty : IsEmpty ι := not_nonempty_iff.mp hne
    have hsub : Subsingleton (lp (fun _ : ι ↦ ℝ) 1 →L[ℝ] lp (fun _ : ι ↦ ℝ) 1) :=
      ⟨fun A B ↦ by ext x i; exact hEmpty.elim i⟩
    rw [Subsingleton.elim (diagOfBounded y hy - T) 1]
    exact isUnit_one

end DiagonalL1

/-! ### 2. Density of `flowDomain net` in `StateSpace net` -/

section Density

variable {V : Type*} [Nonempty V] [Countable V] (net : BufferedNetwork V)

private lemma exists_finset_tail_tsum_lt {ι : Type*} [DecidableEq ι] {f : ι → ℝ}
    (hf : ∀ i, 0 ≤ f i) (hsum : Summable f) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset ι, (∑' i : ι, if i ∈ s then 0 else f i) < ε := by
  obtain ⟨s, hs⟩ := Metric.tendsto_atTop.mp hsum.hasSum ε hε
  refine ⟨s, ?_⟩
  have hsplit : (∑' i : ι, f i) = (∑ i ∈ s, f i) + ∑' i : ι, (if i ∈ s then 0 else f i) := by
    have hcongr : f = fun i ↦ (if i ∈ s then f i else 0) + (if i ∈ s then 0 else f i) := by
      funext i; by_cases hi : i ∈ s <;> simp [hi]
    have hs1 : Summable (fun i ↦ if i ∈ s then f i else 0) :=
      summable_of_ne_finset_zero fun i hi ↦ ite_eq_right_iff.mpr fun hp ↦ (hi hp).elim
    have hs2 : Summable (fun i ↦ if i ∈ s then 0 else f i) :=
      Summable.of_nonneg_of_le (fun i ↦ by split_ifs <;> [exact le_rfl; exact hf i])
        (fun i ↦ by split_ifs <;> [exact hf i; exact le_rfl]) hsum
    conv_lhs => rw [hcongr]
    rw [hs1.tsum_add hs2,
      tsum_eq_sum fun i hi ↦ ite_eq_right_iff.mpr fun hp ↦ (hi hp).elim]
    congr 1
    exact Finset.sum_congr rfl fun i hi ↦ ite_eq_left_iff.mpr fun hn ↦ (hn hi).elim
  have hdist := hs s le_rfl
  rw [Real.dist_eq] at hdist
  have hnonneg : 0 ≤ ∑' i : ι, (if i ∈ s then 0 else f i) :=
    tsum_nonneg fun i ↦ by split_ifs <;> [exact le_rfl; exact hf i]
  linarith [abs_lt.mp hdist]

private def edgeValueLpOfSummable
    (u : net.Edge → UnitIntervalW11) (hu_sum : Summable (fun e : net.Edge ↦ ‖u e‖)) :
    lp (fun _ : net.Edge ↦ EdgeFuncSpace) 1 :=
  ⟨fun e ↦ TauCeti.W1p.value (u e), by
    change Memℓp (fun e ↦ TauCeti.W1p.value (u e)) 1
    rw [memℓp_gen_iff (by simp : 0 < (1 : ℝ≥0∞).toReal)]
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun e ↦ ?_) hu_sum
    exact (Real.rpow_one ‖TauCeti.W1p.value (u e)‖).le.trans (TauCeti.W1p.norm_value_le (u e))⟩

/-- The operator domain `flowDomain net` is norm-dense in `StateSpace net` for every
`net : BufferedNetwork V` (finite or infinite `B`, bounded or unbounded release rates `k_v`). -/
theorem dense_flowDomain : Dense (flowDomain net : Set (StateSpace net)) := by
  classical
  rw [Metric.dense_iff]
  intro f ε hε
  let g := f.ofLp.1
  let b := f.ofLp.2
  obtain ⟨sB, hsB⟩ := exists_finset_tail_tsum_lt (fun v : net.Buf ↦ norm_nonneg (b v))
    (summable_norm_lp_one' b) (by positivity : 0 < ε / 3)
  let b' : net.BufL1 := ⟨fun v ↦ if v ∈ sB then b v else 0, by
    change Memℓp (fun v ↦ if v ∈ sB then b v else 0) 1
    rw [memℓp_gen_iff (by simp : 0 < (1 : ℝ≥0∞).toReal)]
    exact (summable_of_ne_finset_zero (s := sB) fun v hv ↦ by simp [hv])⟩
  have hb_dist : ‖b' - b‖ < ε / 3 := by
    rw [norm_lp_one_eq_tsum']
    refine lt_of_le_of_lt (le_of_eq ?_) hsB
    refine tsum_congr fun v ↦ ?_
    rw [lp_sub_apply']
    change ‖(if v ∈ sB then b v else 0) - b v‖ = if v ∈ sB then 0 else ‖b v‖
    by_cases hv : v ∈ sB <;> simp [hv]
  obtain ⟨sE₀, hsE₀⟩ := exists_finset_tail_tsum_lt (fun e : net.Edge ↦ norm_nonneg (g e))
    (summable_norm_lp_one' g) (by positivity : 0 < ε / 3)
  let sOut : Finset net.Edge :=
    sB.biUnion fun v ↦ (net.finite_edge_tail_eq v.1).toFinset
  let F : Finset net.Edge := sE₀ ∪ sOut
  let targetOne : net.Edge → ℝ := fun e ↦
    if hmem : net.tail e ∈ net.buffered then
      (net.velOne e)⁻¹ * (net.weight (net.tail e) e *
        (net.rate ⟨net.tail e, hmem⟩ * b' ⟨net.tail e, hmem⟩))
    else 0
  have hδ_pos : 0 < (ε / 3) / ((F.card : ℝ) + 1) := by positivity
  have hex_edge : ∀ e : net.Edge, ∃ u_e : UnitIntervalW11,
      evalZeroL u_e = 0 ∧ evalOneL u_e = targetOne e ∧
        ‖TauCeti.W1p.value u_e - g e‖ < (ε / 3) / ((F.card : ℝ) + 1) := by
    intro e
    obtain ⟨u_e, hu0, hu1, hdist, -⟩ :=
      exists_unitIntervalW11_trace_and_l1_approx (g e) 0 (targetOne e) hδ_pos
    exact ⟨u_e, hu0, hu1, hdist⟩
  choose uF huF0 huF1 huF_dist using hex_edge
  let u : net.Edge → UnitIntervalW11 := fun e ↦ if e ∈ F then uF e else 0
  have hu_sum : Summable (fun e : net.Edge ↦ ‖u e‖) :=
    summable_of_ne_finset_zero (s := F) fun e he ↦ by simp [u, he]
  have hu0_all : ∀ e : net.Edge, evalZeroL (u e) = 0 := fun e ↦ by
    by_cases he : e ∈ F
    · simp only [u, he, ↓reduceIte, huF0 e]
    · simp only [u, he, ↓reduceIte, map_zero]
  have hu_buf : SatisfiesBufferBC net u b' := by
    intro v e
    by_cases hve : v.1 = net.tail e
    · have hmem : net.tail e ∈ net.buffered := hve ▸ v.2
      have hv_eq : (⟨net.tail e, hmem⟩ : net.Buf) = v := Subtype.ext hve.symm
      rw [net.outgoingIncidence_of_eq hve, one_mul]
      by_cases heF : e ∈ F
      · simp only [u, heF, ↓reduceIte, huF1 e, targetOne, hmem, ↓reduceDIte, hv_eq]
        rw [← mul_assoc, mul_inv_cancel₀ (net.velOne_pos e).ne', one_mul, hve]
      · have hv_not_sB : v ∉ sB := by
          intro hvsB
          apply heF
          refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨v, hvsB, ?_⟩)
          rw [Set.Finite.mem_toFinset]
          exact hve.symm
        have hb'0 : b' v = 0 := ite_eq_right_iff.mpr fun hp ↦ (hv_not_sB hp).elim
        simp only [u, heF, ↓reduceIte, map_zero, mul_zero, hb'0]
    · rw [net.outgoingIncidence_of_ne hve, zero_mul, net.weight_eq_zero_of_ne_tail v.1 e hve,
        zero_mul]
  have hu_unbuf : SatisfiesUnbufBC net u := by
    intro v e
    simp_rw [hu0_all, mul_zero, tsum_zero, mul_zero]
    by_cases hve : v.1 = net.tail e
    · have hnotmem : net.tail e ∉ net.buffered := hve ▸ v.2
      by_cases heF : e ∈ F
      · simp only [u, heF, ↓reduceIte, huF1 e, targetOne, hnotmem, ↓reduceDIte, mul_zero]
      · simp only [u, heF, ↓reduceIte, map_zero, mul_zero]
    · rw [net.outgoingIncidence_of_ne hve, zero_mul]
  let g' : lp (fun _ : net.Edge ↦ EdgeFuncSpace) 1 := edgeValueLpOfSummable net u hu_sum
  let f' : StateSpace net := WithLp.toLp 1 (g', b')
  have hf'_mem : f' ∈ flowDomain net := ⟨u, fun _ ↦ rfl, hu_sum, hu_buf, hu_unbuf⟩
  have hg_dist : ‖g' - g‖ < 2 * (ε / 3) := by
    rw [norm_lp_one_eq_tsum']
    have hcongr : (fun e : net.Edge ↦ ‖(g' - g) e‖) =
        fun e : net.Edge ↦
          (if e ∈ F then ‖TauCeti.W1p.value (uF e) - g e‖ else 0) +
            (if e ∈ F then 0 else ‖g e‖) := by
      funext e
      rw [lp_sub_apply']
      change ‖TauCeti.W1p.value (u e) - g e‖ = _
      by_cases he : e ∈ F
      · simp [u, he]
      · simp [u, he, ← TauCeti.W1p.valueL_apply]
    have hs1 : Summable (fun e : net.Edge ↦
        if e ∈ F then ‖TauCeti.W1p.value (uF e) - g e‖ else 0) :=
      summable_of_ne_finset_zero (s := F) fun e he ↦
        ite_eq_right_iff.mpr fun hp ↦ (he hp).elim
    have hs2 : Summable (fun e : net.Edge ↦ if e ∈ F then 0 else ‖g e‖) :=
      Summable.of_nonneg_of_le (fun e ↦ by split_ifs <;> [exact le_rfl; exact norm_nonneg _])
        (fun e ↦ by split_ifs <;> [exact norm_nonneg _; exact le_rfl])
        (summable_norm_lp_one' g)
    rw [hcongr, hs1.tsum_add hs2,
      tsum_eq_sum fun e he ↦ ite_eq_right_iff.mpr fun hp ↦ (he hp).elim]
    have hF_sum : (∑ e ∈ F, if e ∈ F then ‖TauCeti.W1p.value (uF e) - g e‖ else 0) < ε / 3 := by
      calc (∑ e ∈ F, if e ∈ F then ‖TauCeti.W1p.value (uF e) - g e‖ else 0)
          = ∑ e ∈ F, ‖TauCeti.W1p.value (uF e) - g e‖ :=
            Finset.sum_congr rfl fun e he ↦ ite_eq_left_iff.mpr fun hn ↦ (hn he).elim
        _ ≤ ∑ _e ∈ F, (ε / 3) / ((F.card : ℝ) + 1) :=
            Finset.sum_le_sum fun e _ ↦ (huF_dist e).le
        _ = (F.card : ℝ) * ((ε / 3) / ((F.card : ℝ) + 1)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ < ((F.card : ℝ) + 1) * ((ε / 3) / ((F.card : ℝ) + 1)) :=
            mul_lt_mul_of_pos_right (lt_add_one _) hδ_pos
        _ = ε / 3 := mul_div_cancel₀ _ (by positivity)
    have htail_le : (∑' e : net.Edge, if e ∈ F then 0 else ‖g e‖) ≤
        ∑' e : net.Edge, if e ∈ sE₀ then 0 else ‖g e‖ := by
      refine hs2.tsum_le_tsum (fun e ↦ ?_)
        (Summable.of_nonneg_of_le (fun e ↦ by split_ifs <;> [exact le_rfl; exact norm_nonneg _])
          (fun e ↦ by split_ifs <;> [exact norm_nonneg _; exact le_rfl])
          (summable_norm_lp_one' g))
      by_cases he0 : e ∈ sE₀
      · have heF : e ∈ F := Finset.mem_union_left _ he0
        simp [he0, heF]
      · by_cases heF : e ∈ F <;> simp [he0, heF]
    linarith
  refine ⟨f', ?_, hf'_mem⟩
  rw [Metric.mem_ball, dist_eq_norm]
  have hnorm_sub : ‖f' - f‖ = ‖g' - g‖ + ‖b' - b‖ := by
    change ‖WithLp.toLp 1 (g' - g, b' - b)‖ = ‖g' - g‖ + ‖b' - b‖
    rw [WithLp.prod_norm_eq_add (by norm_num : 0 < (1 : ℝ≥0∞).toReal)]
    simp
  linarith

end Density

/-! ### 3. Surjectivity of `λ I - C` and Well-Posedness of the Unperturbed Flow -/

section UnperturbedWellPosedness

variable {V : Type*} [Nonempty V] [Countable V] (net : BufferedNetwork V)

private lemma cMin_le_w11Rep_vel (e : net.Edge) (x : Icc (0 : ℝ) 1) :
    net.cMin ≤ w11Rep (net.vel e) x := by
  rw [w11Rep_def]
  exact net.cMin_le_vel e x

private lemma w11Rep_vel_le_cMax (e : net.Edge) (x : Icc (0 : ℝ) 1) :
    w11Rep (net.vel e) x ≤ net.cMax := by
  rw [w11Rep_def]
  exact net.vel_le_cMax e x

private lemma cMax_pos : 0 < net.cMax :=
  lt_of_lt_of_le net.cMin_pos
    ((net.cMin_le_velZero (Classical.arbitrary _)).trans
      (net.velZero_le_cMax (Classical.arbitrary _)))

/-- Diagonal multiplication by `(c_e(0))_{e ∈ E}` on `ℓ¹(E)`. -/
def velZeroDiag : net.EdgeL1 →L[ℝ] net.EdgeL1 :=
  diagOfBounded net.velZero ⟨net.cMax, fun e ↦ by
    rw [abs_of_pos (net.velZero_pos e)]
    exact net.velZero_le_cMax e⟩

@[simp, grind =]
theorem velZeroDiag_apply (x : net.EdgeL1) (e : net.Edge) :
    velZeroDiag net x e = net.velZero e * x e := rfl

theorem norm_velZeroDiag_le : ‖velZeroDiag net‖ ≤ net.cMax :=
  norm_diagOfBounded_le _ (cMax_pos net).le fun e ↦ by
    rw [abs_of_pos (net.velZero_pos e)]
    exact net.velZero_le_cMax e

/-- Diagonal multiplication by `(c_e(1) exp(D_{λ, e}(1)))_{e ∈ E}` on `ℓ¹(E)` for `λ > 0`. -/
def velOneExpDiag {lam : ℝ} (hlam : 0 < lam) : net.EdgeL1 →L[ℝ] net.EdgeL1 :=
  diagOfBounded (fun e ↦ net.velOne e * Real.exp (odeExponent (net.vel e) lam 1))
    ⟨net.cMax * Real.exp ((lam + net.w11Bound) / net.cMin), fun e ↦ by
      rw [abs_mul, abs_of_pos (net.velOne_pos e), abs_of_pos (Real.exp_pos _)]
      refine mul_le_mul (net.velOne_le_cMax e) (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _)
        (cMax_pos net).le
      exact (le_abs_self _).trans (abs_odeExponent_le net.cMin_pos (cMin_le_w11Rep_vel net e)
        (net.norm_vel_le e) hlam (Set.right_mem_Icc.mpr zero_le_one))⟩

@[simp, grind =]
theorem velOneExpDiag_apply {lam : ℝ} (hlam : 0 < lam) (x : net.EdgeL1) (e : net.Edge) :
    velOneExpDiag net hlam x e = net.velOne e * Real.exp (odeExponent (net.vel e) lam 1) * x e :=
  rfl

/-- Diagonal operator `z ↦ ((λ + k_v)⁻¹ z_v)_{v ∈ B}` on `ℓ¹(B)` for `λ > 0`. -/
def invShiftRateOp {lam : ℝ} (hlam : 0 < lam) : net.BufL1 →L[ℝ] net.BufL1 :=
  diagOfBounded (fun v ↦ (lam + net.rate v)⁻¹) ⟨lam⁻¹, fun v ↦ by
    have hpos : 0 < lam + net.rate v := add_pos hlam (net.rate_pos v)
    rw [abs_of_pos (inv_pos.mpr hpos)]
    exact inv_anti₀ hlam (by linarith [net.rate_pos v])⟩

@[simp, grind =]
theorem invShiftRateOp_apply {lam : ℝ} (hlam : 0 < lam) (z : net.BufL1) (v : net.Buf) :
    invShiftRateOp net hlam z v = (lam + net.rate v)⁻¹ * z v := rfl

/-- Diagonal operator `z ↦ ((k_v / (λ + k_v)) z_v)_{v ∈ B}` on `ℓ¹(B)` for `λ > 0`, bounded in
operator norm by `1` without any upper bound assumption on `k_v`. -/
def rateRatioOp {lam : ℝ} (hlam : 0 < lam) : net.BufL1 →L[ℝ] net.BufL1 :=
  diagOfBounded (fun v ↦ net.rate v / (lam + net.rate v)) ⟨1, fun v ↦ by
    have hpos : 0 < lam + net.rate v := add_pos hlam (net.rate_pos v)
    have hdiv_pos : 0 < net.rate v / (lam + net.rate v) := div_pos (net.rate_pos v) hpos
    rw [abs_of_pos hdiv_pos, div_le_one hpos]
    linarith⟩

@[simp, grind =]
theorem rateRatioOp_apply {lam : ℝ} (hlam : 0 < lam) (z : net.BufL1) (v : net.Buf) :
    rateRatioOp net hlam z v = (net.rate v / (lam + net.rate v)) * z v := rfl

theorem norm_rateRatioOp_le_one {lam : ℝ} (hlam : 0 < lam) :
    ‖rateRatioOp net hlam‖ ≤ 1 :=
  norm_diagOfBounded_le _ zero_le_one fun v ↦ by
    have hpos : 0 < lam + net.rate v := add_pos hlam (net.rate_pos v)
    rw [abs_of_pos (div_pos (net.rate_pos v) hpos), div_le_one hpos]
    linarith

/-- Edge-integral vector `q_e = ∫_0^1 (w_e(y) / c_e(y)) exp(-D_{λ, e}(y)) dy` in `ℓ¹(E)` for
`w : ℓ¹(E; L¹((0, 1)))` and `λ > 0`. -/
def odeIntegralVec {lam : ℝ} (hlam : 0 < lam)
    (w : lp (fun _ : net.Edge ↦ EdgeFuncSpace) 1) : net.EdgeL1 :=
  ⟨fun e ↦ ∫ y in (0 : ℝ)..1,
      (w e y / w11Rep (net.vel e) (Set.projIcc 0 1 zero_le_one y)) *
        Real.exp (-odeExponent (net.vel e) lam y), by
    change Memℓp _ 1
    rw [memℓp_gen_iff (by simp : 0 < (1 : ℝ≥0∞).toReal)]
    set C := Real.exp ((lam + net.w11Bound) / net.cMin) / net.cMin
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun e ↦ ?_)
      ((summable_norm_lp_one' w).mul_left C)
    refine (Real.rpow_one _).le.trans ?_
    rw [Real.norm_eq_abs]
    exact abs_integral_div_mul_exp_neg_odeExponent_le net.cMin_pos (cMin_le_w11Rep_vel net e)
      (net.norm_vel_le e) hlam (w e) (Set.left_mem_Icc.mpr zero_le_one)⟩

@[grind =]
theorem odeIntegralVec_apply {lam : ℝ} (hlam : 0 < lam)
    (w : lp (fun _ : net.Edge ↦ EdgeFuncSpace) 1) (e : net.Edge) :
    odeIntegralVec net hlam w e =
      ∫ y in (0 : ℝ)..1,
        (w e y / w11Rep (net.vel e) (Set.projIcc 0 1 zero_le_one y)) *
          Real.exp (-odeExponent (net.vel e) lam y) := rfl

private lemma summable_odeResolventW11_family {lam : ℝ} (hlam : 0 < lam)
    (w : lp (fun _ : net.Edge ↦ EdgeFuncSpace) 1) (μ : net.EdgeL1) :
    Summable (fun e : net.Edge ↦
      ‖odeResolventW11 (net.vel e) (vel_w11Rep_pos net e) lam (w e) (μ e)‖) := by
  set C := odeResolventNormConst net.cMin net.w11Bound lam
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun e ↦ norm_odeResolventW11_le net.cMin_pos (cMin_le_w11Rep_vel net e)
      (net.norm_vel_le e) hlam (w e) (μ e))
    (((summable_norm_lp_one' μ).add (summable_norm_lp_one' w)).mul_left C)

/-- Explicit solution formula for `(λ I - C) f = g` whenever `λ > 0` satisfies
`‖𝔹_{NB} ∘ diag(c(0))‖ < cMin * exp(λ / cMax)`: for every `g = (w, z) ∈ StateSpace net`, there
exists `μ ∈ ℓ¹(E)` such that `u_e = odeResolventW11 (net.vel e) _ λ w_e μ_e` and
`b_v = z_v / (λ + k_v)` define `f ∈ flowDomain net` solving
`λ • f - unperturbedGenerator net f = g`. -/
theorem exists_unperturbedResolvent_solution {lam : ℝ} (hlam : 0 < lam)
    (hdom : ‖net.adjOpNB.comp (velZeroDiag net)‖ < net.cMin * Real.exp (lam / net.cMax))
    (g : StateSpace net) :
    ∃ (μ : net.EdgeL1) (f : flowDomain net),
      (∀ e : net.Edge,
        edgeW11 net f e = odeResolventW11 (net.vel e) (vel_w11Rep_pos net e) lam (g.ofLp.1 e)
          (μ e)) ∧
      (∀ v : net.Buf,
        (f : StateSpace net).ofLp.2 v = g.ofLp.2 v / (lam + net.rate v)) ∧
      lam • (f : StateSpace net) - unperturbedGenerator net f = g := by
  let w := g.ofLp.1
  let z := g.ofLp.2
  let D := velOneExpDiag net hlam
  let T := net.adjOpNB.comp (velZeroDiag net)
  have hD_ge : ∀ e : net.Edge,
      net.cMin * Real.exp (lam / net.cMax) ≤
        net.velOne e * Real.exp (odeExponent (net.vel e) lam 1) := fun e ↦ by
    rw [← evalOneL_vel net e]
    exact cMin_mul_exp_le_evalOne_mul_exp_odeExponent net.cMin_pos (cMin_le_w11Rep_vel net e)
      (w11Rep_vel_le_cMax net e) hlam
  obtain ⟨uOp, huOp⟩ := isUnit_diagOfBounded_sub_of_norm_lt _ hdom hD_ge
  let q := odeIntegralVec net hlam w
  let b : net.BufL1 := invShiftRateOp net hlam z
  let kb : net.BufL1 := rateRatioOp net hlam z
  let rhs : net.EdgeL1 := T q + net.adjOpB kb
  let μ : net.EdgeL1 := (↑uOp⁻¹ : net.EdgeL1 →L[ℝ] net.EdgeL1) rhs
  have hμ_eq : (D - T) μ = rhs := by
    have h1 : ((uOp : net.EdgeL1 →L[ℝ] net.EdgeL1) * (↑uOp⁻¹ : net.EdgeL1 →L[ℝ] net.EdgeL1)) rhs =
        rhs := by rw [uOp.mul_inv]; rfl
    rwa [huOp] at h1
  let u : net.Edge → UnitIntervalW11 :=
    fun e ↦ odeResolventW11 (net.vel e) (vel_w11Rep_pos net e) lam (w e) (μ e)
  have hu_sum : Summable (fun e : net.Edge ↦ ‖u e‖) :=
    summable_odeResolventW11_family net hlam w μ
  let uVal : lp (fun _ : net.Edge ↦ EdgeFuncSpace) 1 := edgeValueLpOfSummable net u hu_sum
  let f₀ : StateSpace net := WithLp.toLp 1 (uVal, b)
  have hhead_eq : headFluxOfW11 net u hu_sum = velZeroDiag net (μ + q) := by
    ext e
    rw [headFluxOfW11_apply, velZeroDiag_apply, lp_add_apply']
    dsimp only [u]
    rw [evalZeroL_odeResolventW11, ← odeIntegralVec_apply net hlam w e]
  have htail_eq : tailFluxOfW11 net u hu_sum = D μ := by
    ext e
    rw [tailFluxOfW11_apply, velOneExpDiag_apply]
    dsimp only [u]
    rw [evalOneL_odeResolventW11]
    ring
  have hkb_eq : ∀ v : net.Buf, kb v = net.rate v * f₀.ofLp.2 v := fun v ↦ by
    change (net.rate v / (lam + net.rate v)) * z v = net.rate v * ((lam + net.rate v)⁻¹ * z v)
    rw [div_eq_mul_inv, mul_assoc]
  have hf₀_mem : f₀ ∈ flowDomain net := by
    rw [mem_flowDomain_iff_exists_rateBuf net (u := u) (fun _ ↦ rfl) hu_sum]
    refine ⟨kb, hkb_eq, ?_⟩
    have hsub : D μ = T μ + rhs := sub_eq_iff_eq_add'.mp hμ_eq
    rw [htail_eq, hhead_eq, map_add, map_add, hsub]
    dsimp only [T, rhs]
    simp only [ContinuousLinearMap.comp_apply]
    abel
  let f : flowDomain net := ⟨f₀, hf₀_mem⟩
  have hedge_f : edgeW11 net f = u := edgeW11_eq_of_value_eq net f fun _ ↦ rfl
  refine ⟨μ, f, fun e ↦ congrFun hedge_f e, fun v ↦ ?_, ?_⟩
  · change (lam + net.rate v)⁻¹ * z v = z v / (lam + net.rate v)
    rw [div_eq_inv_mul]
  · have hlhs : lam • (f : StateSpace net) - unperturbedGenerator net f =
        WithLp.toLp 1 (lam • uVal - edgeDerivL1 net f, lam • b - (-rateBuf net f)) := by
      rw [unperturbedGenerator_apply, ← WithLp.toLp_smul, ← WithLp.toLp_sub]
      rfl
    rw [hlhs]
    refine congrArg (WithLp.toLp 1) (Prod.ext ?_ ?_)
    · refine Subtype.ext (funext fun e ↦ ?_)
      rw [lp_sub_apply', lp_smul_apply', edgeDerivL1_apply, congrFun hedge_f e]
      exact odeResolventW11_ode (net.vel e) (vel_w11Rep_pos net e) lam (w e) (μ e)
    · ext v
      rw [lp_sub_apply', lp_smul_apply', lp_neg_apply', rateBuf_apply, smul_eq_mul]
      have hfb : (f : StateSpace net).ofLp.2 = b := rfl
      have hgz : g.ofLp.2 = z := rfl
      rw [hfb, hgz]
      dsimp only [b]
      rw [invShiftRateOp_apply]
      have hpos : (lam + net.rate v) ≠ 0 := (add_pos hlam (net.rate_pos v)).ne'
      calc lam * ((lam + net.rate v)⁻¹ * z v) - -(net.rate v * ((lam + net.rate v)⁻¹ * z v))
          = (lam + net.rate v) * (lam + net.rate v)⁻¹ * z v := by ring
        _ = z v := by rw [mul_inv_cancel₀ hpos, one_mul]

/-- For all sufficiently large `λ > 0`, `λ I - unperturbedGenerator net` is surjective onto
`StateSpace net`. -/
theorem exists_surjective_smul_sub_unperturbedGenerator :
    ∃ lam : ℝ, 0 < lam ∧
      Function.Surjective (fun f : (unperturbedGenerator net).domain ↦
        lam • (f : StateSpace net) - unperturbedGenerator net f) := by
  have hcMax_pos : 0 < net.cMax := cMax_pos net
  set K : ℝ := ‖net.adjOpNB.comp (velZeroDiag net)‖ + 1
  have hK_pos : 0 < K := by positivity
  let lam : ℝ := max 1 (net.cMax * Real.log (K / net.cMin))
  have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hdom : ‖net.adjOpNB.comp (velZeroDiag net)‖ < net.cMin * Real.exp (lam / net.cMax) := by
    have hlog_le : Real.log (K / net.cMin) ≤ lam / net.cMax := by
      rw [le_div_iff₀ hcMax_pos, mul_comm]
      exact le_max_right 1 _
    have hexp_ge : K / net.cMin ≤ Real.exp (lam / net.cMax) := by
      rw [← Real.exp_log (div_pos hK_pos net.cMin_pos)]
      exact Real.exp_le_exp.mpr hlog_le
    have hK_le : K ≤ net.cMin * Real.exp (lam / net.cMax) := by
      calc K = net.cMin * (K / net.cMin) := (mul_div_cancel₀ K net.cMin_pos.ne').symm
        _ ≤ net.cMin * Real.exp (lam / net.cMax) :=
          mul_le_mul_of_nonneg_left hexp_ge net.cMin_pos.le
    dsimp only [K] at hK_le
    linarith
  refine ⟨lam, hlam_pos, fun g ↦ ?_⟩
  obtain ⟨_, f, -, -, hf⟩ := exists_unperturbedResolvent_solution net hlam_pos hdom g
  exact ⟨⟨f.1, f.2⟩, hf⟩

/-- The unperturbed diagonal-transport operator `unperturbedGenerator net` (`C`) generates a
positive strongly continuous contraction semigroup on `StateSpace net`. -/
theorem exists_positive_contractionSemigroup_unperturbedGenerator :
    ∃ S : ContractionSemigroup (StateSpace net),
      IsPositiveSemigroup S.toStronglyContinuousSemigroup ∧
        S.toStronglyContinuousSemigroup.generator = unperturbedGenerator net :=
  (exists_positive_contractionSemigroup_generator_eq_iff (unperturbedGenerator net)).mpr
    ⟨by rw [unperturbedGenerator_domain]; exact dense_flowDomain net,
      isDispersive_unperturbedGenerator net,
      exists_surjective_smul_sub_unperturbedGenerator net⟩

/-- Canonical positive contraction semigroup on `StateSpace net` generated by
`unperturbedGenerator net`. -/
def unperturbedSemigroup : ContractionSemigroup (StateSpace net) :=
  (exists_positive_contractionSemigroup_unperturbedGenerator net).choose

theorem isPositiveSemigroup_unperturbedSemigroup :
    IsPositiveSemigroup (unperturbedSemigroup net).toStronglyContinuousSemigroup :=
  (exists_positive_contractionSemigroup_unperturbedGenerator net).choose_spec.1

@[simp]
theorem unperturbedSemigroup_generator :
    (unperturbedSemigroup net).toStronglyContinuousSemigroup.generator =
      unperturbedGenerator net :=
  (exists_positive_contractionSemigroup_unperturbedGenerator net).choose_spec.2

/-- Every `μ > 0` belongs to the resolvent set of `unperturbedGenerator net`, and the resolvent
`R(μ, C)` is a positive operator of norm `≤ μ⁻¹`. -/
theorem mem_resolventSet_and_isPositive_resolvent_unperturbedGenerator {μ : ℝ} (hμ : 0 < μ) :
    μ ∈ (unperturbedGenerator net).resolventSet ∧
      IsPositiveOperator ((unperturbedGenerator net).resolvent μ) ∧
      ‖(unperturbedGenerator net).resolvent μ‖ ≤ μ⁻¹ := by
  let S := unperturbedSemigroup net
  have hgen : S.toStronglyContinuousSemigroup.generator = unperturbedGenerator net :=
    unperturbedSemigroup_generator net
  have hmd := S.isMDissipative_generator
  have hmem : μ ∈ (unperturbedGenerator net).resolventSet := hgen ▸ hmd.mem_resolventSet hμ
  have hnorm : ‖(unperturbedGenerator net).resolvent μ‖ ≤ μ⁻¹ :=
    hgen ▸ hmd.norm_resolvent_le hμ
  have hb : S.toStronglyContinuousSemigroup.HasGrowthBound 0 1 :=
    S.toStronglyContinuousSemigroup.hasGrowthBound_of_bound le_rfl fun t _ ↦ by
      rw [zero_mul, Real.exp_zero, mul_one]
      exact S.contracting_real t
  have hpos : IsPositiveOperator ((unperturbedGenerator net).resolvent μ) :=
    hgen ▸ (isPositiveSemigroup_unperturbedSemigroup net).isPositiveOperator_generator_resolvent
      hb hμ
  exact ⟨hmem, hpos, hnorm⟩

end UnperturbedWellPosedness

/-! ### 4. Graph-Norm Perturbation `A - C`: Finite-Buffer Compactness & Infinite-Buffer Erratum -/

section GraphPerturbationAndErratum

variable {V : Type*} [Nonempty V] [Countable V] (net : BufferedNetwork V)

/-- Continuous linear embedding `ℓ¹(B) →L[ℝ] StateSpace net` sending `y ↦ (0, y)`. -/
def bufSectorEmbed : net.BufL1 →L[ℝ] StateSpace net :=
  LinearMap.mkContinuous
    { toFun y := WithLp.toLp 1 (0, y)
      map_add' y₁ y₂ := by
        rw [← WithLp.toLp_add]
        exact congrArg (WithLp.toLp 1) (Prod.ext (zero_add 0).symm rfl)
      map_smul' c y := by
        rw [RingHom.id_apply, ← WithLp.toLp_smul]
        exact congrArg (WithLp.toLp 1) (Prod.ext (smul_zero c).symm rfl) }
    1 fun y ↦ by
      rw [one_mul, WithLp.prod_norm_eq_add (by norm_num : 0 < (1 : ℝ≥0∞).toReal)]
      simp

@[simp, grind =]
theorem bufSectorEmbed_apply (y : net.BufL1) :
    bufSectorEmbed net y = WithLp.toLp 1 (0, y) := rfl

/-- Pointwise bound on `‖headFlux net f‖` in terms of the graph norm of `unperturbedGenerator net`.
-/
theorem norm_headFlux_le_graphNorm (x : GraphDomain (unperturbedGenerator net)) :
    ‖headFlux net ⟨(x.val : StateSpace net), x.val.2⟩‖ ≤
      (net.cMax * ‖w11Rep‖ * edgeGraphEquivConst net) * ‖x‖ := by
  let f : flowDomain net := ⟨(x.val : StateSpace net), x.val.2⟩
  let u := edgeW11 net f
  have hcMax_nn : 0 ≤ net.cMax := (cMax_pos net).le
  have hw11_nn : 0 ≤ net.w11Bound :=
    (norm_nonneg (net.vel (Classical.arbitrary _))).trans (net.norm_vel_le _)
  have heq_const_nn : 0 ≤ edgeGraphEquivConst net := by
    have hcMin_pos := net.cMin_pos
    rw [edgeGraphEquivConst_def]
    positivity
  have hedge_le : ∀ e : net.Edge, ‖headFlux net f e‖ ≤
      (net.cMax * ‖w11Rep‖ * edgeGraphEquivConst net) *
        (‖(f : StateSpace net).ofLp.1 e‖ + ‖(unperturbedGenerator net f).ofLp.1 e‖) := by
    intro e
    rw [headFlux_apply, Real.norm_eq_abs, abs_mul, abs_of_pos (net.velZero_pos e), evalZeroL_apply]
    have hrep : |w11Rep (u e) ⟨0, Set.left_mem_Icc.2 zero_le_one⟩| ≤
        ‖w11Rep‖ * ‖u e‖ :=
      (ContinuousMap.norm_coe_le_norm (w11Rep (u e)) _).trans (w11Rep.le_opNorm (u e))
    have hu_le : ‖u e‖ ≤ edgeGraphEquivConst net *
        (‖(f : StateSpace net).ofLp.1 e‖ + ‖(unperturbedGenerator net f).ofLp.1 e‖) := by
      have h1 := norm_w11_le_edgeGraphEquivConst net e (u e)
      rwa [value_edgeW11 net f e, ← unperturbedGenerator_fst_apply net f e] at h1
    calc net.velZero e * |w11Rep (u e) ⟨0, Set.left_mem_Icc.2 zero_le_one⟩|
        ≤ net.cMax * (‖w11Rep‖ * ‖u e‖) :=
          mul_le_mul (net.velZero_le_cMax e) hrep (abs_nonneg _) hcMax_nn
      _ ≤ net.cMax * (‖w11Rep‖ * (edgeGraphEquivConst net *
            (‖(f : StateSpace net).ofLp.1 e‖ + ‖(unperturbedGenerator net f).ofLp.1 e‖))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hu_le (norm_nonneg w11Rep)) hcMax_nn
      _ = (net.cMax * ‖w11Rep‖ * edgeGraphEquivConst net) *
            (‖(f : StateSpace net).ofLp.1 e‖ + ‖(unperturbedGenerator net f).ofLp.1 e‖) := by ring
  have hsum_dom : Summable (fun e : net.Edge ↦
      ‖(f : StateSpace net).ofLp.1 e‖ + ‖(unperturbedGenerator net f).ofLp.1 e‖) :=
    (summable_norm_lp_one' (f : StateSpace net).ofLp.1).add
      (summable_norm_lp_one' (unperturbedGenerator net f).ofLp.1)
  calc ‖headFlux net f‖
      = ∑' e : net.Edge, ‖headFlux net f e‖ := norm_lp_one_eq_tsum' _
    _ ≤ ∑' e : net.Edge, (net.cMax * ‖w11Rep‖ * edgeGraphEquivConst net) *
          (‖(f : StateSpace net).ofLp.1 e‖ + ‖(unperturbedGenerator net f).ofLp.1 e‖) :=
        (summable_norm_lp_one' (headFlux net f)).tsum_le_tsum hedge_le
          (hsum_dom.mul_left _)
    _ = (net.cMax * ‖w11Rep‖ * edgeGraphEquivConst net) *
          ((∑' e : net.Edge, ‖(f : StateSpace net).ofLp.1 e‖) +
            ∑' e : net.Edge, ‖(unperturbedGenerator net f).ofLp.1 e‖) := by
        rw [tsum_mul_left,
          (summable_norm_lp_one' (f : StateSpace net).ofLp.1).tsum_add
            (summable_norm_lp_one' (unperturbedGenerator net f).ofLp.1)]
    _ ≤ (net.cMax * ‖w11Rep‖ * edgeGraphEquivConst net) * ‖x‖ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [GraphDomain.norm_def]
        have hx1 : ‖(x : StateSpace net)‖ =
            (∑' e : net.Edge, ‖(f : StateSpace net).ofLp.1 e‖) +
              ‖(f : StateSpace net).ofLp.2‖ := by
          rw [WithLp.prod_norm_eq_add (by norm_num : 0 < (1 : ℝ≥0∞).toReal),
            norm_lp_one_eq_tsum']
          simp [f]
        have hx2 : ‖unperturbedGenerator net x.val‖ =
            (∑' e : net.Edge, ‖(unperturbedGenerator net f).ofLp.1 e‖) +
              ‖(unperturbedGenerator net f).ofLp.2‖ := by
          change ‖unperturbedGenerator net f‖ = _
          rw [WithLp.prod_norm_eq_add (by norm_num : 0 < (1 : ℝ≥0∞).toReal),
            norm_lp_one_eq_tsum']
          simp
        linarith [norm_nonneg (f : StateSpace net).ofLp.2,
          norm_nonneg (unperturbedGenerator net f).ofLp.2]

/-- Continuous linear head-flux trace `GraphDomain (unperturbedGenerator net) →L[ℝ] net.EdgeL1`. -/
def headFluxGraphCLM : GraphDomain (unperturbedGenerator net) →L[ℝ] net.EdgeL1 :=
  LinearMap.mkContinuous
    { toFun x := headFlux net ⟨(x.val : StateSpace net), x.val.2⟩
      map_add' x y := (headFlux net).map_add ⟨(x.val : StateSpace net), x.val.2⟩
        ⟨(y.val : StateSpace net), y.val.2⟩
      map_smul' c x := (headFlux net).map_smul c ⟨(x.val : StateSpace net), x.val.2⟩ }
    (net.cMax * ‖w11Rep‖ * edgeGraphEquivConst net) (norm_headFlux_le_graphNorm net)

@[simp, grind =]
theorem headFluxGraphCLM_apply (x : GraphDomain (unperturbedGenerator net)) :
    headFluxGraphCLM net x = headFlux net ⟨(x.val : StateSpace net), x.val.2⟩ := rfl

/-- The buffer-inflow perturbation `A - C` realized as a continuous linear operator
`GraphDomain (unperturbedGenerator net) →L[ℝ] StateSpace net`. -/
def bufferInflowGraphCLM : GraphDomain (unperturbedGenerator net) →L[ℝ] StateSpace net :=
  (bufSectorEmbed net).comp (net.inflowOpB.comp (headFluxGraphCLM net))

@[simp, grind =]
theorem bufferInflowGraphCLM_apply (x : GraphDomain (unperturbedGenerator net)) :
    bufferInflowGraphCLM net x =
      bufferInflowPerturbation net ⟨(x.val : StateSpace net), x.val.2⟩ := rfl

/-- `perturbByGraphCLM (unperturbedGenerator net) (bufferInflowGraphCLM net)` coincides with
`flowGenerator net`. -/
theorem perturbByGraphCLM_unperturbedGenerator_eq_flowGenerator :
    perturbByGraphCLM (unperturbedGenerator net) (bufferInflowGraphCLM net) =
      flowGenerator net := by
  refine LinearPMap.ext rfl fun x _ hy ↦ ?_
  change unperturbedGenerator net ⟨x, hy⟩ + bufferInflowPerturbation net ⟨x, hy⟩ =
    flowGenerator net ⟨x, hy⟩
  exact (flowGenerator_apply_eq_add net ⟨x, hy⟩).symm

/-- Positivity of `bufferInflowGraphCLM net`: `0 ≤ (x : StateSpace net)` implies
`0 ≤ bufferInflowGraphCLM net x`. -/
theorem isPositive_bufferInflowGraphCLM (x : GraphDomain (unperturbedGenerator net))
    (hx : 0 ≤ (x : StateSpace net)) :
    0 ≤ bufferInflowGraphCLM net x := by
  let f : flowDomain net := ⟨(x.val : StateSpace net), x.val.2⟩
  have hx' : (0 : lp (fun _ : net.Edge ↦ EdgeFuncSpace) 1 × net.BufL1) ≤
      (f : StateSpace net).ofLp := hx
  have hhead_nn : 0 ≤ headFlux net f := fun e ↦ by
    change (0 : ℝ) ≤ headFlux net f e
    rw [headFlux_apply, evalZeroL_apply]
    refine mul_nonneg (net.velZero_pos e).le ?_
    refine nonneg_w11Rep_of_value_nonneg ?_ _
    rw [value_edgeW11]
    exact hx'.1 e
  change (0 : lp (fun _ : net.Edge ↦ EdgeFuncSpace) 1 × net.BufL1) ≤
    (0, net.inflowOpB (headFlux net f))
  exact ⟨le_rfl, net.inflowOpB_nonneg hhead_nn⟩

private lemma finiteDimensional_lp_one_of_finite {ι : Type*} [Finite ι] :
    FiniteDimensional ℝ (lp (fun _ : ι ↦ ℝ) 1) := by
  cases nonempty_fintype ι
  let equiv : lp (fun _ : ι ↦ ℝ) 1 ≃ₗ[ℝ] (ι → ℝ) :=
    { toFun x := (x : ι → ℝ)
      invFun f := ⟨f, by
        change Memℓp f 1
        rw [memℓp_gen_iff (by simp : 0 < (1 : ℝ≥0∞).toReal)]
        exact (hasSum_fintype _).summable⟩
      map_add' x y := funext fun i ↦ lp_add_apply' x y i
      map_smul' c x := funext fun i ↦ lp_smul_apply' c x i
      left_inv _ := Subtype.ext rfl
      right_inv _ := rfl }
  exact equiv.symm.finiteDimensional

/-- When the buffered vertex set `net.Buf` is finite, `bufferInflowGraphCLM net` is a compact
operator from `GraphDomain (unperturbedGenerator net)` to `StateSpace net`. -/
theorem isCompactOperator_bufferInflowGraphCLM_of_finite_buffered [Finite net.Buf] :
    IsCompactOperator (bufferInflowGraphCLM net) := by
  have hfd : FiniteDimensional ℝ net.BufL1 := finiteDimensional_lp_one_of_finite
  have hid : IsCompactOperator (_root_.id : net.BufL1 → net.BufL1) :=
    (isCompactOperator_id_iff_finiteDimensional (𝕜 := ℝ) (E := net.BufL1)).mpr hfd
  exact (hid.comp_clm (net.inflowOpB.comp (headFluxGraphCLM net))).clm_comp (bufSectorEmbed net)

/-- Finite-buffer perturbation proof that `flowGenerator net` generates a stochastic contraction
semigroup via `unperturbedSemigroup`, `isCompactOperator_bufferInflowGraphCLM_of_finite_buffered`,
and `exists_stochastic_contractionSemigroup_perturbByGraphCLM_of_positive`. -/
theorem exists_stochastic_contractionSemigroup_flowGenerator_of_finite_buffered [Finite net.Buf] :
    ∃ T : ContractionSemigroup (StateSpace net),
      IsStochasticSemigroup T.toStronglyContinuousSemigroup ∧
        T.toStronglyContinuousSemigroup.generator = flowGenerator net := by
  rw [← perturbByGraphCLM_unperturbedGenerator_eq_flowGenerator net]
  refine exists_stochastic_contractionSemigroup_perturbByGraphCLM_of_positive
    (unperturbedSemigroup net).toStronglyContinuousSemigroup
    (isPositiveSemigroup_unperturbedSemigroup net)
    (unperturbedSemigroup_generator net)
    (isCompactOperator_bufferInflowGraphCLM_of_finite_buffered net)
    (isPositive_bufferInflowGraphCLM net) ?_
  intro x
  let f : flowDomain net := ⟨(x : StateSpace net), x.2⟩
  have hxeq : perturbByGraphCLM (unperturbedGenerator net) (bufferInflowGraphCLM net) x =
      flowGenerator net f := by
    change unperturbedGenerator net f + bufferInflowPerturbation net f = flowGenerator net f
    exact (flowGenerator_apply_eq_add net f).symm
  rw [hxeq]
  exact alNormFunctional_flowGenerator_eq_zero net ⟨f.1, f.2⟩

/-- **Non-compactness of the buffer-inflow perturbation for infinite buffer sets**: on
`bilateralPathBufferedNetwork` (`V = ℤ`, `Adj m n ↔ n = m + 1`, `buffered = Set.univ`, `c_e ≡ 1`,
`k_v ≡ 1`), the operator `bufferInflowGraphCLM bilateralPathBufferedNetwork` (`A - C : D(A) → X`)
is **not** compact. -/
theorem not_isCompactOperator_bufferInflowGraphCLM_bilateralPath :
    ¬ IsCompactOperator (bufferInflowGraphCLM bilateralPathBufferedNetwork) := by
  classical
  let net := bilateralPathBufferedNetwork
  obtain ⟨φ, hφ0, hφ1, -, -⟩ := exists_unitIntervalW11_trace_and_l1_approx 0 1 0 zero_lt_one
  let edgeAt : ℕ → net.Edge := fun n ↦
    ⟨((n : ℤ), (n : ℤ) + 1), (bilateralPathBufferedNetwork_adj (n : ℤ) ((n : ℤ) + 1)).mpr rfl⟩
  let uSeq : ℕ → net.Edge → UnitIntervalW11 := fun n e ↦ if e = edgeAt n then φ else 0
  have hu_sum : ∀ n : ℕ, Summable (fun e : net.Edge ↦ ‖uSeq n e‖) := fun n ↦
    summable_of_ne_finset_zero (s := {edgeAt n}) fun e he ↦ by
      rw [Finset.mem_singleton] at he
      simp [uSeq, he]
  have hu_buf : ∀ n : ℕ, SatisfiesBufferBC net (uSeq n) 0 := fun n v e ↦ by
    have h1 : evalOneL (uSeq n e) = 0 := by
      dsimp only [uSeq]
      split_ifs
      · exact hφ1
      · exact map_zero evalOneL
    rw [h1, mul_zero, mul_zero, lp_zero_apply', mul_zero, mul_zero]
  have hu_unbuf : ∀ n : ℕ, SatisfiesUnbufBC net (uSeq n) := fun _ v ↦ by
    exfalso
    let v₀ : ℤ := v.1
    have hmem : v₀ ∈ bilateralPathBufferedNetwork.buffered := by
      rw [bilateralPathBufferedNetwork_buffered]
      trivial
    exact v.2 hmem
  let gSeq : ℕ → lp (fun _ : net.Edge ↦ EdgeFuncSpace) 1 := fun n ↦
    ⟨fun e ↦ TauCeti.W1p.value (uSeq n e), by
      change Memℓp (fun e ↦ TauCeti.W1p.value (uSeq n e)) 1
      rw [memℓp_gen_iff (by simp : 0 < (1 : ℝ≥0∞).toReal)]
      exact summable_of_ne_finset_zero (s := {edgeAt n}) fun e he ↦ by
        rw [Finset.mem_singleton] at he
        simp [uSeq, he, ← TauCeti.W1p.valueL_apply]⟩
  let fSeq : ℕ → flowDomain net := fun n ↦
    ⟨WithLp.toLp 1 (gSeq n, 0), uSeq n, fun _ ↦ rfl, hu_sum n, hu_buf n, hu_unbuf n⟩
  let xSeq : ℕ → GraphDomain (unperturbedGenerator net) := fun n ↦ ⟨⟨(fSeq n).1, (fSeq n).2⟩⟩
  set R : ℝ := ‖TauCeti.W1p.gradient φ‖ + ‖TauCeti.W1p.value φ‖ + 1
  have hx_norm : ∀ n : ℕ, ‖xSeq n‖ ≤ R := by
    intro n
    have hedge_eq : edgeW11 net (fSeq n) = uSeq n :=
      edgeW11_eq_of_value_eq net (fSeq n) fun _ ↦ rfl
    have hzero_buf_sum : (∑' v : net.Buf, |(0 : net.BufL1) v|) = 0 := by
      refine (tsum_congr fun v ↦ ?_).trans tsum_zero
      rw [lp_zero_apply', abs_zero]
    have hnorm_x : ‖(xSeq n : StateSpace net)‖ = ‖TauCeti.W1p.value φ‖ := by
      change ‖WithLp.toLp 1 (gSeq n, (0 : net.BufL1))‖ = _
      rw [norm_stateSpace_eq]
      dsimp only [WithLp.ofLp_toLp]
      rw [hzero_buf_sum, add_zero, tsum_eq_single (edgeAt n)]
      · change ‖TauCeti.W1p.value (uSeq n (edgeAt n))‖ = _
        simp [uSeq]
      · intro e he
        change ‖TauCeti.W1p.value (uSeq n e)‖ = 0
        simp [uSeq, he, ← TauCeti.W1p.valueL_apply]
    have hrate_zero : rateBuf net (fSeq n) = 0 := by
      ext v
      rw [rateBuf_apply, lp_zero_apply']
      change net.rate v * (0 : net.BufL1) v = 0
      rw [lp_zero_apply', mul_zero]
    have hw11_eq : w11Mul (net.vel (edgeAt n)) φ = φ := by
      apply w11Rep_injective
      ext x
      rw [w11Rep_w11Mul_apply, w11Rep_def, ← net.velRep_def (edgeAt n),
        bilateralPathBufferedNetwork_velRep, one_mul]
    have hnorm_C : ‖unperturbedGenerator net (xSeq n).val‖ = ‖TauCeti.W1p.gradient φ‖ := by
      change ‖unperturbedGenerator net (fSeq n)‖ = _
      rw [unperturbedGenerator_apply, hrate_zero, neg_zero, norm_stateSpace_eq]
      dsimp only [WithLp.ofLp_toLp]
      rw [hzero_buf_sum, add_zero, tsum_eq_single (edgeAt n)]
      · rw [edgeDerivL1_apply, congrFun hedge_eq (edgeAt n)]
        simp only [uSeq, ↓reduceIte, hw11_eq]
      · intro e he
        rw [edgeDerivL1_apply, congrFun hedge_eq e]
        simp [uSeq, he, w11Mul_zero, ← TauCeti.W1p.gradientL_apply]
    rw [GraphDomain.norm_def, hnorm_C, hnorm_x]
    dsimp only [R]
    linarith
  let ySeq : ℕ → StateSpace net := fun n ↦ bufferInflowGraphCLM net (xSeq n)
  have hy_snd : ∀ (n : ℕ) (v : net.Buf),
      (ySeq n).ofLp.2 v = if v.1 = (n : ℤ) + 1 then 1 else 0 := by
    intro n v
    have hedge_eq : edgeW11 net (fSeq n) = uSeq n :=
      edgeW11_eq_of_value_eq net (fSeq n) fun _ ↦ rfl
    change (bufferInflowPerturbation net (fSeq n)).ofLp.2 v = _
    rw [bufferInflowPerturbation_snd_apply, tsum_eq_single (edgeAt n)]
    · rw [congrFun hedge_eq (edgeAt n)]
      have hv0 : net.velZero (edgeAt n) = 1 := by
        rw [net.velZero_def]
        exact bilateralPathBufferedNetwork_velRep (edgeAt n) _
      simp only [uSeq, ↓reduceIte, hv0, hφ0, mul_one]
      by_cases hv : v.1 = (n : ℤ) + 1
      · rw [ite_eq_left_iff.mpr fun hn ↦ (hn hv).elim, net.incomingIncidence_of_eq hv]
      · rw [ite_eq_right_iff.mpr fun hp ↦ (hv hp).elim, net.incomingIncidence_of_ne hv]
    · intro e he
      rw [congrFun hedge_eq e]
      simp [uSeq, he]
  have hy_dist : ∀ {m n : ℕ}, m ≠ n → 2 ≤ dist (ySeq m) (ySeq n) := by
    intro m n hmn
    rw [dist_eq_norm, norm_stateSpace_eq]
    have hedge_nn : 0 ≤ ∑' e : net.Edge, ‖(ySeq m - ySeq n).ofLp.1 e‖ :=
      tsum_nonneg fun _ ↦ norm_nonneg _
    let vm : net.Buf := ⟨(m : ℤ) + 1, by rw [bilateralPathBufferedNetwork_buffered]; trivial⟩
    let vn : net.Buf := ⟨(n : ℤ) + 1, by rw [bilateralPathBufferedNetwork_buffered]; trivial⟩
    have hvmn : vm ≠ vn := fun h ↦ hmn (by
      have h1 : (m : ℤ) + 1 = (n : ℤ) + 1 := congrArg Subtype.val h
      omega)
    have hpair : (∑ v ∈ ({vm, vn} : Finset net.Buf), |(ySeq m - ySeq n).ofLp.2 v|) = 2 := by
      rw [Finset.sum_pair hvmn]
      have hm_eq : (ySeq m - ySeq n).ofLp.2 vm = 1 - 0 := by
        rw [WithLp.ofLp_sub, Prod.snd_sub, lp_sub_apply', hy_snd m vm, hy_snd n vm]
        have hne : ((m : ℤ) + 1) ≠ (n : ℤ) + 1 := by omega
        simp [vm, hne]
      have hn_eq : (ySeq m - ySeq n).ofLp.2 vn = 0 - 1 := by
        rw [WithLp.ofLp_sub, Prod.snd_sub, lp_sub_apply', hy_snd m vn, hy_snd n vn]
        have hne : ((n : ℤ) + 1) ≠ (m : ℤ) + 1 := by omega
        simp [vn, hne]
      rw [hm_eq, hn_eq]
      norm_num
    have hbuf_ge : 2 ≤ ∑' v : net.Buf, |(ySeq m - ySeq n).ofLp.2 v| := by
      rw [← hpair]
      have hsum_abs : Summable (fun v : net.Buf ↦ |(ySeq m - ySeq n).ofLp.2 v|) := by
        simpa only [Real.norm_eq_abs] using summable_norm_lp_one' (ySeq m - ySeq n).ofLp.2
      exact hsum_abs.sum_le_tsum ({vm, vn} : Finset net.Buf) fun _ _ ↦ abs_nonneg _
    linarith
  intro hcomp
  obtain ⟨K, hK_compact, hK_sub⟩ := hcomp.image_closedBall_subset_compact R
  have hy_in_K : ∀ n : ℕ, ySeq n ∈ K := fun n ↦
    hK_sub ⟨xSeq n, by simp only [Metric.mem_closedBall, dist_zero_right]; exact hx_norm n, rfl⟩
  obtain ⟨z, _, ψ, hψ_mono, hψ_lim⟩ := hK_compact.tendsto_subseq hy_in_K
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hψ_lim.cauchySeq 1 zero_lt_one
  have hlt : dist (ySeq (ψ N)) (ySeq (ψ (N + 1))) < 1 :=
    hN N le_rfl (N + 1) (Nat.le_succ N)
  have hne : ψ N ≠ ψ (N + 1) := (hψ_mono.lt_iff_lt.mpr (Nat.lt_succ_self N)).ne
  linarith [hy_dist hne]

end GraphPerturbationAndErratum

/-! ### 5. Unconditional Well-Posedness of the Full Network Flow Problem -/

section FullWellPosedness

variable {V : Type*} [Nonempty V] [Countable V] (net : BufferedNetwork V)

/-- Effective edge-to-edge boundary transfer operator
`𝔹_{NB} + 𝔹_B ∘ diag(k_v / (λ + k_v)) ∘ (Φ^+)_B` on `ℓ¹(E)` for the full resolvent system at
`λ > 0`. -/
def effTransferOp {lam : ℝ} (hlam : 0 < lam) : net.EdgeL1 →L[ℝ] net.EdgeL1 :=
  net.adjOpNB + net.adjOpB.comp ((rateRatioOp net hlam).comp net.inflowOpB)

theorem norm_effTransferOp_le {lam : ℝ} (hlam : 0 < lam) :
    ‖effTransferOp net hlam‖ ≤ ‖net.adjOpNB‖ + ‖net.adjOpB‖ * ‖net.inflowOpB‖ := by
  have hcomp : ‖net.adjOpB.comp ((rateRatioOp net hlam).comp net.inflowOpB)‖ ≤
      ‖net.adjOpB‖ * ‖net.inflowOpB‖ := by
    calc ‖net.adjOpB.comp ((rateRatioOp net hlam).comp net.inflowOpB)‖
        ≤ ‖net.adjOpB‖ * ‖(rateRatioOp net hlam).comp net.inflowOpB‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖net.adjOpB‖ * (‖rateRatioOp net hlam‖ * ‖net.inflowOpB‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
      _ ≤ ‖net.adjOpB‖ * (1 * ‖net.inflowOpB‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (norm_rateRatioOp_le_one net hlam) (norm_nonneg _))
            (norm_nonneg _)
      _ = ‖net.adjOpB‖ * ‖net.inflowOpB‖ := by ring
  exact (norm_add_le net.adjOpNB
    (net.adjOpB.comp ((rateRatioOp net hlam).comp net.inflowOpB))).trans (by linarith)

/-- Direct surjectivity of `λ I - flowGenerator net` onto `StateSpace net` for all sufficiently
large `λ > 0`, holding unconditionally for all `net : BufferedNetwork V` (finite or infinite
buffers, bounded or unbounded release rates). -/
theorem exists_surjective_smul_sub_flowGenerator :
    ∃ lam : ℝ, 0 < lam ∧
      Function.Surjective (fun f : (flowGenerator net).domain ↦
        lam • (f : StateSpace net) - flowGenerator net f) := by
  have hcMax_pos : 0 < net.cMax := cMax_pos net
  set K₀ : ℝ := (‖net.adjOpNB‖ + ‖net.adjOpB‖ * ‖net.inflowOpB‖) * net.cMax + 1
  have hK₀_pos : 0 < K₀ := by positivity
  let lam : ℝ := max 1 (net.cMax * Real.log (K₀ / net.cMin))
  have hlam : 0 < lam := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let D := velOneExpDiag net hlam
  let E := effTransferOp net hlam
  let M := E.comp (velZeroDiag net)
  have hM_lt : ‖M‖ < net.cMin * Real.exp (lam / net.cMax) := by
    have hM_le : ‖M‖ ≤ (‖net.adjOpNB‖ + ‖net.adjOpB‖ * ‖net.inflowOpB‖) * net.cMax :=
      (ContinuousLinearMap.opNorm_comp_le E (velZeroDiag net)).trans
        (mul_le_mul (norm_effTransferOp_le net hlam) (norm_velZeroDiag_le net)
          (norm_nonneg _) (by positivity))
    have hlog_le : Real.log (K₀ / net.cMin) ≤ lam / net.cMax := by
      rw [le_div_iff₀ hcMax_pos, mul_comm]
      exact le_max_right 1 _
    have hexp_ge : K₀ / net.cMin ≤ Real.exp (lam / net.cMax) := by
      rw [← Real.exp_log (div_pos hK₀_pos net.cMin_pos)]
      exact Real.exp_le_exp.mpr hlog_le
    have hK₀_le : K₀ ≤ net.cMin * Real.exp (lam / net.cMax) := by
      calc K₀ = net.cMin * (K₀ / net.cMin) := (mul_div_cancel₀ K₀ net.cMin_pos.ne').symm
        _ ≤ net.cMin * Real.exp (lam / net.cMax) :=
          mul_le_mul_of_nonneg_left hexp_ge net.cMin_pos.le
    dsimp only [K₀] at hK₀_le
    linarith
  have hD_ge : ∀ e : net.Edge,
      net.cMin * Real.exp (lam / net.cMax) ≤
        net.velOne e * Real.exp (odeExponent (net.vel e) lam 1) := fun e ↦ by
    rw [← evalOneL_vel net e]
    exact cMin_mul_exp_le_evalOne_mul_exp_odeExponent net.cMin_pos (cMin_le_w11Rep_vel net e)
      (w11Rep_vel_le_cMax net e) hlam
  obtain ⟨uOp, huOp⟩ := isUnit_diagOfBounded_sub_of_norm_lt _ hM_lt hD_ge
  refine ⟨lam, hlam, fun g ↦ ?_⟩
  let w := g.ofLp.1
  let z := g.ofLp.2
  let q := odeIntegralVec net hlam w
  let rhs : net.EdgeL1 := E (velZeroDiag net q) + net.adjOpB (rateRatioOp net hlam z)
  let μ : net.EdgeL1 := (↑uOp⁻¹ : net.EdgeL1 →L[ℝ] net.EdgeL1) rhs
  have hμ_eq : (D - M) μ = rhs := by
    have h1 : ((uOp : net.EdgeL1 →L[ℝ] net.EdgeL1) * (↑uOp⁻¹ : net.EdgeL1 →L[ℝ] net.EdgeL1)) rhs =
        rhs := by rw [uOp.mul_inv]; rfl
    rwa [huOp] at h1
  let u : net.Edge → UnitIntervalW11 :=
    fun e ↦ odeResolventW11 (net.vel e) (vel_w11Rep_pos net e) lam (w e) (μ e)
  have hu_sum : Summable (fun e : net.Edge ↦ ‖u e‖) :=
    summable_odeResolventW11_family net hlam w μ
  let hFlux : net.EdgeL1 := velZeroDiag net (μ + q)
  let b : net.BufL1 := invShiftRateOp net hlam (z + net.inflowOpB hFlux)
  let kb : net.BufL1 := rateRatioOp net hlam (z + net.inflowOpB hFlux)
  let uVal : lp (fun _ : net.Edge ↦ EdgeFuncSpace) 1 := edgeValueLpOfSummable net u hu_sum
  let f₀ : StateSpace net := WithLp.toLp 1 (uVal, b)
  have hhead_eq : headFluxOfW11 net u hu_sum = hFlux := by
    ext e
    rw [headFluxOfW11_apply, velZeroDiag_apply, lp_add_apply']
    dsimp only [u]
    rw [evalZeroL_odeResolventW11, ← odeIntegralVec_apply net hlam w e]
  have htail_eq : tailFluxOfW11 net u hu_sum = D μ := by
    ext e
    rw [tailFluxOfW11_apply, velOneExpDiag_apply]
    dsimp only [u]
    rw [evalOneL_odeResolventW11]
    ring
  have hkb_eq : ∀ v : net.Buf, kb v = net.rate v * f₀.ofLp.2 v := fun v ↦ by
    change (net.rate v / (lam + net.rate v)) * (z + net.inflowOpB hFlux) v =
      net.rate v * ((lam + net.rate v)⁻¹ * (z + net.inflowOpB hFlux) v)
    rw [div_eq_mul_inv, mul_assoc]
  have hf₀_mem : f₀ ∈ flowDomain net := by
    rw [mem_flowDomain_iff_exists_rateBuf net (u := u) (fun _ ↦ rfl) hu_sum]
    refine ⟨kb, hkb_eq, ?_⟩
    rw [htail_eq, hhead_eq]
    have hsub : D μ = M μ + rhs := sub_eq_iff_eq_add'.mp hμ_eq
    rw [hsub]
    dsimp only [M, rhs, E, effTransferOp, kb, hFlux]
    simp only [add_apply, ContinuousLinearMap.comp_apply, map_add]
    abel
  let f : flowDomain net := ⟨f₀, hf₀_mem⟩
  have hedge_f : edgeW11 net f = u := edgeW11_eq_of_value_eq net f fun _ ↦ rfl
  have hhead_f : headFlux net f = hFlux := by
    ext e
    rw [headFlux_apply, congrFun hedge_f e, ← headFluxOfW11_apply net u hu_sum e, hhead_eq]
  refine ⟨⟨f.1, f.2⟩, ?_⟩
  change lam • (f : StateSpace net) - flowGenerator net f = g
  have hlhs : lam • (f : StateSpace net) - flowGenerator net f =
      WithLp.toLp 1 (lam • uVal - edgeDerivL1 net f,
        lam • b - (-rateBuf net f + net.inflowOpB (headFlux net f))) := by
    rw [flowGenerator_apply, ← WithLp.toLp_smul, ← WithLp.toLp_sub]
    rfl
  rw [hlhs, hhead_f]
  refine congrArg (WithLp.toLp 1) (Prod.ext ?_ ?_)
  · refine Subtype.ext (funext fun e ↦ ?_)
    rw [lp_sub_apply', lp_smul_apply', edgeDerivL1_apply, congrFun hedge_f e]
    exact odeResolventW11_ode (net.vel e) (vel_w11Rep_pos net e) lam (w e) (μ e)
  · ext v
    rw [lp_sub_apply', lp_smul_apply', lp_add_apply', lp_neg_apply', rateBuf_apply, smul_eq_mul]
    have hfb : (f : StateSpace net).ofLp.2 = b := rfl
    have hgz : g.ofLp.2 = z := rfl
    rw [hfb, hgz]
    dsimp only [b]
    rw [invShiftRateOp_apply, lp_add_apply']
    have hpos : (lam + net.rate v) ≠ 0 := (add_pos hlam (net.rate_pos v)).ne'
    calc lam * ((lam + net.rate v)⁻¹ * (z v + net.inflowOpB hFlux v)) -
          (-(net.rate v * ((lam + net.rate v)⁻¹ * (z v + net.inflowOpB hFlux v))) +
            net.inflowOpB hFlux v)
        = (lam + net.rate v) * (lam + net.rate v)⁻¹ * (z v + net.inflowOpB hFlux v) -
            net.inflowOpB hFlux v := by ring
      _ = z v := by rw [mul_inv_cancel₀ hpos, one_mul]; ring

/-- **Well-posedness of the buffered network flow problem**: for every countable locally finite
buffered network `net : BufferedNetwork V`, the full buffered network flow operator
`flowGenerator net` (`A`) generates a stochastic `C₀`-semigroup of contractions on
`StateSpace net`. -/
theorem exists_stochastic_contractionSemigroup_flowGenerator :
    ∃ T : ContractionSemigroup (StateSpace net),
      IsStochasticSemigroup T.toStronglyContinuousSemigroup ∧
        T.toStronglyContinuousSemigroup.generator = flowGenerator net := by
  obtain ⟨T, hTpos, hTgen⟩ :=
    (exists_positive_contractionSemigroup_generator_eq_iff (flowGenerator net)).mpr
      ⟨by rw [flowGenerator_domain]; exact dense_flowDomain net,
        isDispersive_flowGenerator net,
        exists_surjective_smul_sub_flowGenerator net⟩
  have hker : ∀ w : T.toStronglyContinuousSemigroup.generator.domain,
      NormedSpace.alNormFunctional (T.toStronglyContinuousSemigroup.generator w) = 0 := by
    intro w
    have hw : (w : StateSpace net) ∈ (flowGenerator net).domain := hTgen ▸ w.2
    rw [LinearPMap.congr_fun hTgen w.2 hw]
    exact alNormFunctional_flowGenerator_eq_zero net ⟨(w : StateSpace net), hw⟩
  refine ⟨T, fun t ↦ ⟨hTpos t, fun x hx ↦ ?_⟩, hTgen⟩
  rw [← NormedSpace.alNormFunctional_apply_of_nonneg (hTpos t hx),
    ← NormedSpace.alNormFunctional_apply_of_nonneg hx]
  have h0 : NormedSpace.alNormFunctional
      (T.toStronglyContinuousSemigroup t x - x) = 0 := by
    rw [← T.toStronglyContinuousSemigroup.realOperator_coe,
      ← T.toStronglyContinuousSemigroup.generator_integral_orbit x (t : ℝ)]
    exact hker _
  rw [map_sub] at h0
  exact sub_eq_zero.mp h0

/-- Canonical stochastic contraction semigroup `(T(t))_{t ≥ 0}` on `StateSpace net` generated by
`flowGenerator net`. -/
def flowSemigroup : ContractionSemigroup (StateSpace net) :=
  (exists_stochastic_contractionSemigroup_flowGenerator net).choose

theorem isStochasticSemigroup_flowSemigroup :
    IsStochasticSemigroup (flowSemigroup net).toStronglyContinuousSemigroup :=
  (exists_stochastic_contractionSemigroup_flowGenerator net).choose_spec.1

theorem isPositiveSemigroup_flowSemigroup :
    IsPositiveSemigroup (flowSemigroup net).toStronglyContinuousSemigroup :=
  (isStochasticSemigroup_flowSemigroup net).isPositiveSemigroup

@[simp]
theorem flowSemigroup_generator :
    (flowSemigroup net).toStronglyContinuousSemigroup.generator = flowGenerator net :=
  (exists_stochastic_contractionSemigroup_flowGenerator net).choose_spec.2

/-- Uniqueness of the strongly continuous semigroup generated by `flowGenerator net`. -/
theorem eq_flowSemigroup_of_generator_eq (S : StronglyContinuousSemigroup (StateSpace net))
    (hS : S.generator = flowGenerator net) :
    S = (flowSemigroup net).toStronglyContinuousSemigroup :=
  StronglyContinuousSemigroup.eq_of_generator_eq (hS.trans (flowSemigroup_generator net).symm)

/-- Every `μ > 0` belongs to the resolvent set of `flowGenerator net`, with positive resolvent of
operator norm `≤ μ⁻¹`. -/
theorem mem_resolventSet_and_isPositive_resolvent_flowGenerator {μ : ℝ} (hμ : 0 < μ) :
    μ ∈ (flowGenerator net).resolventSet ∧
      IsPositiveOperator ((flowGenerator net).resolvent μ) ∧
      ‖(flowGenerator net).resolvent μ‖ ≤ μ⁻¹ := by
  let T := flowSemigroup net
  have hgen : T.toStronglyContinuousSemigroup.generator = flowGenerator net :=
    flowSemigroup_generator net
  have hmd := T.isMDissipative_generator
  have hmem : μ ∈ (flowGenerator net).resolventSet := hgen ▸ hmd.mem_resolventSet hμ
  have hnorm : ‖(flowGenerator net).resolvent μ‖ ≤ μ⁻¹ := hgen ▸ hmd.norm_resolvent_le hμ
  have hb : T.toStronglyContinuousSemigroup.HasGrowthBound 0 1 :=
    T.toStronglyContinuousSemigroup.hasGrowthBound_of_bound le_rfl fun t _ ↦ by
      rw [zero_mul, Real.exp_zero, mul_one]
      exact T.contracting_real t
  have hpos : IsPositiveOperator ((flowGenerator net).resolvent μ) :=
    hgen ▸ (isPositiveSemigroup_flowSemigroup net).isPositiveOperator_generator_resolvent hb hμ
  exact ⟨hmem, hpos, hnorm⟩

end FullWellPosedness

end Papers.arxiv_2404_14090

end
