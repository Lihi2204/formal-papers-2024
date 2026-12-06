module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Lotfi, Ian McQuillan, Steven Rayan, "A
   Graph-Based Classical and Quantum Approach to Deterministic L-System Inference",
   arXiv:2411.19906, https://arxiv.org/abs/2411.19906. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# QUBO Formulation of the Maximum Independent Set Problem

This module formalizes the QUBO characterization of Maximum Independent Set in Section 4
(`def-Quant-MIS`, `main.tex:388–482`) of Lotfi, McQuillan, and Rayan, *"A Graph-Based Classical
and Quantum Approach to Deterministic L-System Inference"* (`arXiv:2411.19906`):

* Proposition 4.1 (`prop:mis-minimization`, `main.tex:399–401`) and its three internal claims:
  Claim `clm:reduce-nonindependent` (`main.tex:410–412`), Claim `clm:reduce-to-independent`
  (`main.tex:430–432`), and Claim `clm:independent-set-comparison` (`main.tex:438–443`).
* The cardinality-penalized modified QUBO objective `cost(x) = xᵀ Q x + λ (xᵀ 1̄ - k)²`
  (`main.tex:472–482`), its corrected matrix expansion `Q + λ J` (where `J` is the all-ones
  matrix), and explicit counterexamples witnessing the algebraic discrepancy `(∑ x_i)² ≠ xᵀ I x`
  in `main.tex:477`.

## Main definitions

* `Papers.arxiv_2411_19906.quboMatrix`: the QUBO matrix `Q` of a simple graph `G`
  (`Q_{i,i} = -1`, `Q_{i,j} = 1` for `{i,j} ∈ E(G)`, `0` otherwise).
* `Papers.arxiv_2411_19906.quboCost`: the quadratic cost `f(x) = xᵀ Q x`.
* `Papers.arxiv_2411_19906.indicatorVec`: binary indicator vector `x_T ∈ {0, 1}^V`.
* `Papers.arxiv_2411_19906.penalizedQuboCost`, `Papers.arxiv_2411_19906.penalizedQuboMatrix`:
  the cardinality-penalized QUBO objective and its exact quadratic matrix `Q + λ J`.

## Main results

* `Papers.arxiv_2411_19906.quboCost_indicatorVec`: `f(x_T) = -|T| + 2 |E(G[T])|`.
* `Papers.arxiv_2411_19906.exists_ssubset_quboCost_lt_of_not_isIndepSet`:
  Claim `clm:reduce-nonindependent`.
* `Papers.arxiv_2411_19906.exists_ssubset_isIndepSet_quboCost_lt`:
  Claim `clm:reduce-to-independent`.
* `Papers.arxiv_2411_19906.quboCost_lt_of_isIndepSet_of_card_lt`:
  Claim `clm:independent-set-comparison`.
* `Papers.arxiv_2411_19906.quboCost_le_of_isMaximumIndepSet`,
  `Papers.arxiv_2411_19906.isMaximumIndepSet_iff_quboCost_min`:
  Proposition `prop:mis-minimization` and its exact characterization.
* `Papers.arxiv_2411_19906.penalizedQuboCost_min_iff_of_indepNum_eq`:
  exact optimality of the cardinality-penalized QUBO when `α(G) = k`.
* `Papers.arxiv_2411_19906.modified_qubo_identity_counterexample`,
  `Papers.arxiv_2411_19906.paper_modified_qubo_mis_counterexample`:
  witnesses for the `main.tex:477` expansion discrepancy.
-/

public section

namespace Papers.arxiv_2411_19906

open Matrix

universe u

section QuboDefs

variable {V : Type u} [DecidableEq V]

/-- The QUBO matrix `Q` of a simple graph `G` (`main.tex:390–394`):
`Q_{i,i} = -1`, `Q_{i,j} = 1` when `G.Adj i j`, and `0` otherwise. -/
def quboMatrix (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℝ :=
  Matrix.of fun i j ↦ if i = j then (-1 : ℝ) else if G.Adj i j then 1 else 0

theorem quboMatrix_apply (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) :
    quboMatrix G i j = if i = j then (-1 : ℝ) else if G.Adj i j then 1 else 0 := by
  rfl

@[simp]
theorem quboMatrix_diag (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) :
    quboMatrix G i i = -1 := by
  simp [quboMatrix]

theorem quboMatrix_of_adj (G : SimpleGraph V) [DecidableRel G.Adj] {i j : V} (h : G.Adj i j) :
    quboMatrix G i j = 1 := by
  have hne : i ≠ j := G.ne_of_adj h
  simp [quboMatrix, hne, h]

theorem quboMatrix_of_ne_of_not_adj (G : SimpleGraph V) [DecidableRel G.Adj] {i j : V}
    (hne : i ≠ j) (h : ¬ G.Adj i j) : quboMatrix G i j = 0 := by
  simp [quboMatrix, hne, h]

theorem quboMatrix_isSymm (G : SimpleGraph V) [DecidableRel G.Adj] :
    (quboMatrix G).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, quboMatrix, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    simp only [hij, hji, ↓reduceIte]
    by_cases hadj : G.Adj i j
    · simp [hadj, hadj.symm]
    · have hnot : ¬ G.Adj j i := fun h ↦ hadj h.symm
      simp [hadj, hnot]

/-- The binary indicator vector `x_T ∈ {0, 1}^V` of a finite vertex subset `T : Finset V`. -/
def indicatorVec (T : Finset V) : V → ℝ :=
  fun v ↦ if v ∈ T then 1 else 0

theorem indicatorVec_apply (T : Finset V) (v : V) :
    indicatorVec T v = if v ∈ T then 1 else 0 := by
  rfl

theorem indicatorVec_zero_or_one (T : Finset V) (v : V) :
    indicatorVec T v = 0 ∨ indicatorVec T v = 1 := by
  by_cases h : v ∈ T <;> simp [indicatorVec, h]

/-- Every binary vector `x : V → ℝ` with entries in `{0, 1}` is the indicator vector of its
support `Finset.univ.filter (fun v ↦ x v = 1)`. -/
theorem eq_indicatorVec_of_binary [Finite V] {x : V → ℝ}
    (hx : ∀ v : V, x v = 0 ∨ x v = 1) :
    ∃ T : Finset V, x = indicatorVec T := by
  classical
  have := Fintype.ofFinite V
  refine ⟨Finset.univ.filter fun v ↦ x v = 1, funext fun v ↦ ?_⟩
  rcases hx v with hv | hv
  · simp [indicatorVec, hv]
  · simp [indicatorVec, hv]

end QuboDefs

section QuboCost

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- The quadratic QUBO objective `f(x) = xᵀ Q x` (`main.tex:396, 400`). -/
def quboCost (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) : ℝ :=
  x ⬝ᵥ (quboMatrix G *ᵥ x)

theorem quboCost_eq_sum (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) :
    quboCost G x = ∑ i : V, ∑ j : V, x i * quboMatrix G i j * x j := by
  simp only [quboCost, dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

theorem quboCost_indicatorVec_eq_double_sum (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : Finset V) :
    quboCost G (indicatorVec T) = ∑ i ∈ T, ∑ j ∈ T, quboMatrix G i j := by
  rw [quboCost_eq_sum]
  calc
    ∑ i : V, ∑ j : V, indicatorVec T i * quboMatrix G i j * indicatorVec T j
      = ∑ i : V, if i ∈ T then ∑ j : V, quboMatrix G i j * indicatorVec T j else 0 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases hi : i ∈ T <;> simp [indicatorVec, hi]
    _ = ∑ i ∈ T, ∑ j : V, quboMatrix G i j * indicatorVec T j := by
          rw [Finset.sum_ite_mem, Finset.univ_inter]
    _ = ∑ i ∈ T, ∑ j ∈ T, quboMatrix G i j := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hinner : (∑ j : V, quboMatrix G i j * indicatorVec T j) =
              ∑ j : V, if j ∈ T then quboMatrix G i j else 0 := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            by_cases hj : j ∈ T <;> simp [indicatorVec, hj]
          rw [hinner, Finset.sum_ite_mem, Finset.univ_inter]

/-- Closed-form evaluation (`main.tex:417`): `f(x_T) = -|T| + 2 |E(G[T])|` for every vertex subset
`T : Finset V`. -/
theorem quboCost_indicatorVec (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) :
    quboCost G (indicatorVec T) =
      -(T.card : ℝ) + 2 * ((G.induce (T : Set V)).edgeFinset.card : ℝ) := by
  classical
  rw [quboCost_indicatorVec_eq_double_sum]
  have hrow : ∀ i ∈ T,
      (∑ j ∈ T, quboMatrix G i j) = -1 + ((T.filter (G.Adj i)).card : ℝ) := by
    intro i hi
    have hsplit := Finset.add_sum_erase T (fun j ↦ quboMatrix G i j) hi
    rw [← hsplit, quboMatrix_diag]
    congr 1
    have herase : ∀ j ∈ T.erase i, quboMatrix G i j = if G.Adj i j then (1 : ℝ) else 0 := by
      intro j hj
      have hne : i ≠ j := Ne.symm (Finset.ne_of_mem_erase hj)
      simp [quboMatrix, hne]
    rw [Finset.sum_congr rfl herase, Finset.sum_boole]
    congr 2
    ext j
    simp only [Finset.mem_filter, Finset.mem_erase, and_assoc]
    constructor
    · rintro ⟨-, hj, hadj⟩; exact ⟨hj, hadj⟩
    · rintro ⟨hj, hadj⟩; exact ⟨(G.ne_of_adj hadj).symm, hj, hadj⟩
  rw [Finset.sum_congr rfl hrow, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    mul_neg_one]
  congr 1
  have hdeg : ∀ u : (T : Set V),
      (G.induce (T : Set V)).degree u = (T.filter (G.Adj u.val)).card := by
    intro u
    rw [SimpleGraph.degree]
    refine Finset.card_bij (fun w _ ↦ w.val) ?_ ?_ ?_
    · intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      exact Finset.mem_filter.2 ⟨w.property, hw⟩
    · intro w₁ _ w₂ _ h
      exact Subtype.ext h
    · intro v hv
      rcases Finset.mem_filter.1 hv with ⟨hvT, hadj⟩
      exact ⟨⟨v, hvT⟩, (SimpleGraph.mem_neighborFinset (G.induce (T : Set V)) u ⟨v, hvT⟩).2 hadj,
        rfl⟩
  have hhandshake : ∑ u : (T : Set V), (G.induce (T : Set V)).degree u =
      2 * (G.induce (T : Set V)).edgeFinset.card :=
    SimpleGraph.sum_degrees_eq_twice_card_edges (G.induce (T : Set V))
  have hsum : (∑ i ∈ T, (T.filter (G.Adj i)).card) =
      ∑ u : (T : Set V), (G.induce (T : Set V)).degree u := by
    rw [← Finset.sum_attach T (fun i ↦ (T.filter (G.Adj i)).card)]
    refine Finset.sum_bij (fun u _ ↦ ⟨u.val, u.property⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro u₁ _ u₂ _ h; exact Subtype.ext (congrArg Subtype.val h)
    · intro u _; exact ⟨⟨u.val, u.property⟩, Finset.mem_attach _ _, rfl⟩
    · intro u _; exact (hdeg ⟨u.val, u.property⟩).symm
  have hcast : (∑ i ∈ T, ((T.filter (G.Adj i)).card : ℝ)) =
      ((∑ i ∈ T, (T.filter (G.Adj i)).card : ℕ) : ℝ) := by
    push_cast; rfl
  rw [hcast, hsum, hhandshake]
  push_cast
  rfl

/-- For an independent set `S`, the QUBO cost equals `-|S|`. -/
theorem quboCost_indicatorVec_of_isIndepSet {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} (hS : G.IsIndepSet (S : Set V)) :
    quboCost G (indicatorVec S) = -(S.card : ℝ) := by
  classical
  rw [quboCost_indicatorVec]
  have hedge : (G.induce (S : Set V)).edgeFinset = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro e he
    rw [SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : G.Adj u.val v.val := he
      exact hS u.property v.property (G.ne_of_adj hadj) hadj
  simp [hedge]

/-- Difference identity when removing a single vertex `b ∈ T`:
`f(x_T) = f(x_{T \ {b}}) - 1 + 2 |{u ∈ T \ {b} : b ~ u}|`. -/
theorem quboCost_indicatorVec_erase {G : SimpleGraph V} [DecidableRel G.Adj]
    {T : Finset V} {b : V} (hb : b ∈ T) :
    quboCost G (indicatorVec T) =
      quboCost G (indicatorVec (T.erase b)) - 1 +
        2 * (((T.erase b).filter (G.Adj b)).card : ℝ) := by
  rw [quboCost_indicatorVec_eq_double_sum, quboCost_indicatorVec_eq_double_sum]
  have houter := Finset.add_sum_erase T (fun i ↦ ∑ j ∈ T, quboMatrix G i j) hb
  rw [← houter]
  have hinner_b := Finset.add_sum_erase T (fun j ↦ quboMatrix G b j) hb
  rw [← hinner_b, quboMatrix_diag]
  have hinner_rest : ∀ i ∈ T.erase b,
      (∑ j ∈ T, quboMatrix G i j) = quboMatrix G i b + ∑ j ∈ T.erase b, quboMatrix G i j := by
    intro i _
    exact (Finset.add_sum_erase T (fun j ↦ quboMatrix G i j) hb).symm
  rw [Finset.sum_congr rfl hinner_rest, Finset.sum_add_distrib]
  have hsym : ∑ i ∈ T.erase b, quboMatrix G i b = ∑ j ∈ T.erase b, quboMatrix G b j := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h := congrFun (congrFun (quboMatrix_isSymm G) b) i
    simpa [Matrix.transpose_apply] using h
  have hcount : (∑ j ∈ T.erase b, quboMatrix G b j) =
      (((T.erase b).filter (G.Adj b)).card : ℝ) := by
    have hval : ∀ j ∈ T.erase b, quboMatrix G b j = if G.Adj b j then (1 : ℝ) else 0 := by
      intro j hj
      have hne : b ≠ j := Ne.symm (Finset.ne_of_mem_erase hj)
      simp [quboMatrix, hne]
    rw [Finset.sum_congr rfl hval, Finset.sum_boole]
  rw [hsym, hcount]
  ring

/-- **Claim `clm:reduce-nonindependent`** (`main.tex:410–412`): for any non-independent set `T`,
there exists a proper subset `S ⊂ T` with strictly smaller QUBO cost `f(x_S) < f(x_T)`. -/
theorem exists_ssubset_quboCost_lt_of_not_isIndepSet {G : SimpleGraph V} [DecidableRel G.Adj]
    {T : Finset V} (hT : ¬ G.IsIndepSet (T : Set V)) :
    ∃ S : Finset V, S ⊂ T ∧ quboCost G (indicatorVec S) < quboCost G (indicatorVec T) := by
  have hex : ∃ a ∈ T, ∃ b ∈ T, G.Adj a b := by
    by_contra h
    push Not at h
    exact hT fun a ha b hb _ hadj ↦ h a ha b hb hadj
  obtain ⟨a, ha, b, hb, hab⟩ := hex
  refine ⟨T.erase b, Finset.erase_ssubset hb, ?_⟩
  rw [quboCost_indicatorVec_erase hb]
  have ha_mem : a ∈ (T.erase b).filter (G.Adj b) :=
    Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨G.ne_of_adj hab, ha⟩, hab.symm⟩
  have hpos : (1 : ℝ) ≤ (((T.erase b).filter (G.Adj b)).card : ℝ) := by
    exact_mod_cast Finset.card_pos.2 ⟨a, ha_mem⟩
  linarith

/-- **Claim `clm:reduce-to-independent`** (`main.tex:430–432`): for any non-independent set `T`,
there exists an independent proper subset `S ⊂ T` with `f(x_S) < f(x_T)`. -/
theorem exists_ssubset_isIndepSet_quboCost_lt {G : SimpleGraph V} [DecidableRel G.Adj]
    {T : Finset V} (hT : ¬ G.IsIndepSet (T : Set V)) :
    ∃ S : Finset V, S ⊂ T ∧ G.IsIndepSet (S : Set V) ∧
      quboCost G (indicatorVec S) < quboCost G (indicatorVec T) := by
  suffices h : ∀ n : ℕ, ∀ U : Finset V, U.card = n → ¬ G.IsIndepSet (U : Set V) →
      ∃ S : Finset V, S ⊂ U ∧ G.IsIndepSet (S : Set V) ∧
        quboCost G (indicatorVec S) < quboCost G (indicatorVec U) from
    h T.card T rfl hT
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro U hcard hU
    obtain ⟨S', hS'U, hlt⟩ := exists_ssubset_quboCost_lt_of_not_isIndepSet hU
    by_cases hS' : G.IsIndepSet (S' : Set V)
    · exact ⟨S', hS'U, hS', hlt⟩
    · have hlt_card : S'.card < n := hcard ▸ Finset.card_lt_card hS'U
      obtain ⟨S, hSS', hS_indep, hlt'⟩ := ih S'.card hlt_card S' rfl hS'
      exact ⟨S, hSS'.trans hS'U, hS_indep, hlt'.trans hlt⟩

/-- **Claim `clm:independent-set-comparison`** (`main.tex:438–443`): if `M` and `N` are
independent sets with `|N| < |M|`, then `f(x_M) < f(x_N)`. -/
theorem quboCost_lt_of_isIndepSet_of_card_lt {G : SimpleGraph V} [DecidableRel G.Adj]
    {M N : Finset V} (hM : G.IsIndepSet (M : Set V)) (hN : G.IsIndepSet (N : Set V))
    (hcard : N.card < M.card) :
    quboCost G (indicatorVec M) < quboCost G (indicatorVec N) := by
  rw [quboCost_indicatorVec_of_isIndepSet hM, quboCost_indicatorVec_of_isIndepSet hN]
  have hcast : (N.card : ℝ) < (M.card : ℝ) := by exact_mod_cast hcard
  linarith

/-- **Proposition 4.1 (`prop:mis-minimization`, `main.tex:399–401`)**: any maximum independent set
`M` of `G` minimizes `f(x) = xᵀ Q x` over all binary vectors `x ∈ {0, 1}^V`. -/
theorem quboCost_le_of_isMaximumIndepSet {G : SimpleGraph V} [DecidableRel G.Adj]
    {M : Finset V} (hM : G.IsMaximumIndepSet M)
    {x : V → ℝ} (hx : ∀ v : V, x v = 0 ∨ x v = 1) :
    quboCost G (indicatorVec M) ≤ quboCost G x := by
  obtain ⟨T, rfl⟩ := eq_indicatorVec_of_binary hx
  by_cases hT : G.IsIndepSet (T : Set V)
  · have hle : T.card ≤ M.card := hM.maximum T hT
    rw [quboCost_indicatorVec_of_isIndepSet hM.isIndepSet,
      quboCost_indicatorVec_of_isIndepSet hT]
    have hcast : (T.card : ℝ) ≤ (M.card : ℝ) := by exact_mod_cast hle
    linarith
  · obtain ⟨N, -, hN, hlt⟩ := exists_ssubset_isIndepSet_quboCost_lt hT
    have hle : N.card ≤ M.card := hM.maximum N hN
    have hMN : quboCost G (indicatorVec M) ≤ quboCost G (indicatorVec N) := by
      rw [quboCost_indicatorVec_of_isIndepSet hM.isIndepSet,
        quboCost_indicatorVec_of_isIndepSet hN]
      have hcast : (N.card : ℝ) ≤ (M.card : ℝ) := by exact_mod_cast hle
      linarith
    exact hMN.trans hlt.le

/-- Any non-MIS subset `T` has strictly larger QUBO cost than every MIS `M`. -/
theorem quboCost_lt_of_isMaximumIndepSet_of_not_isMaximumIndepSet {G : SimpleGraph V}
    [DecidableRel G.Adj] {M T : Finset V} (hM : G.IsMaximumIndepSet M)
    (hT : ¬ G.IsMaximumIndepSet T) :
    quboCost G (indicatorVec M) < quboCost G (indicatorVec T) := by
  by_cases hT_indep : G.IsIndepSet (T : Set V)
  · have hle : T.card ≤ M.card := hM.maximum T hT_indep
    have hlt : T.card < M.card := by
      by_contra hnot
      have heq : T.card = M.card := by omega
      exact hT ⟨hT_indep, fun U hU ↦ heq ▸ hM.maximum U hU⟩
    exact quboCost_lt_of_isIndepSet_of_card_lt hM.isIndepSet hT_indep hlt
  · obtain ⟨N, -, hN, hlt⟩ := exists_ssubset_isIndepSet_quboCost_lt hT_indep
    have hle : N.card ≤ M.card := hM.maximum N hN
    have hMN : quboCost G (indicatorVec M) ≤ quboCost G (indicatorVec N) := by
      rw [quboCost_indicatorVec_of_isIndepSet hM.isIndepSet,
        quboCost_indicatorVec_of_isIndepSet hN]
      have hcast : (N.card : ℝ) ≤ (M.card : ℝ) := by exact_mod_cast hle
      linarith
    exact lt_of_le_of_lt hMN hlt

/-- Exact QUBO characterization of maximum independent sets: `M` is an MIS of `G` iff `x_M`
minimizes `f(x) = xᵀ Q x` over all indicator vectors `x_T`. -/
theorem isMaximumIndepSet_iff_quboCost_min {G : SimpleGraph V} [DecidableRel G.Adj]
    (M : Finset V) :
    G.IsMaximumIndepSet M ↔
      ∀ T : Finset V, quboCost G (indicatorVec M) ≤ quboCost G (indicatorVec T) := by
  constructor
  · intro hM T
    exact quboCost_le_of_isMaximumIndepSet hM (indicatorVec_zero_or_one T)
  · intro hmin
    have hM_indep : G.IsIndepSet (M : Set V) := by
      by_contra hnot
      obtain ⟨S, -, hlt⟩ := exists_ssubset_quboCost_lt_of_not_isIndepSet hnot
      exact not_lt_of_ge (hmin S) hlt
    refine ⟨hM_indep, fun T hT ↦ ?_⟩
    have hle := hmin T
    rw [quboCost_indicatorVec_of_isIndepSet hM_indep,
      quboCost_indicatorVec_of_isIndepSet hT] at hle
    exact_mod_cast (by linarith : (T.card : ℝ) ≤ (M.card : ℝ))

/-! ### Cardinality-penalized QUBO (`main.tex:472–482`) -/

/-- The cardinality-penalized QUBO objective `cost(x) = xᵀ Q x + λ (xᵀ 1̄ - k)²`
(`main.tex:474`). -/
def penalizedQuboCost (G : SimpleGraph V) [DecidableRel G.Adj] (lam : ℝ) (k : ℕ)
    (x : V → ℝ) : ℝ :=
  quboCost G x + lam * ((∑ v : V, x v) - (k : ℝ)) ^ 2

/-- Evaluating `penalizedQuboCost` on the indicator vector of a vertex subset `T`. -/
theorem penalizedQuboCost_indicatorVec (G : SimpleGraph V) [DecidableRel G.Adj] (lam : ℝ)
    (k : ℕ) (T : Finset V) :
    penalizedQuboCost G lam k (indicatorVec T) =
      quboCost G (indicatorVec T) + lam * ((T.card : ℝ) - (k : ℝ)) ^ 2 := by
  simp only [penalizedQuboCost, indicatorVec, Finset.sum_ite_mem, Finset.univ_inter,
    Finset.sum_const, nsmul_eq_mul, mul_one]

omit [Fintype V] in
/-- The exact symmetric quadratic matrix `Q + λ J` (where `J` is the all-ones matrix) arising from
expanding `xᵀ Q x + λ (∑_i x_i - k)²`. -/
def penalizedQuboMatrix (G : SimpleGraph V) [DecidableRel G.Adj] (lam : ℝ) : Matrix V V ℝ :=
  quboMatrix G + lam • Matrix.of fun _ _ ↦ (1 : ℝ)

omit [Fintype V] in
theorem penalizedQuboMatrix_apply (G : SimpleGraph V) [DecidableRel G.Adj] (lam : ℝ) (i j : V) :
    penalizedQuboMatrix G lam i j = quboMatrix G i j + lam := by
  simp [penalizedQuboMatrix]

omit [Fintype V] in
theorem penalizedQuboMatrix_isSymm (G : SimpleGraph V) [DecidableRel G.Adj] (lam : ℝ) :
    (penalizedQuboMatrix G lam).IsSymm := by
  ext i j
  have hQ := congrFun (congrFun (quboMatrix_isSymm G) i) j
  simp only [Matrix.transpose_apply, penalizedQuboMatrix, Matrix.add_apply, Matrix.smul_apply,
    Matrix.of_apply, smul_eq_mul, mul_one] at hQ ⊢
  rw [hQ]

/-- Exact algebraic expansion of `cost(x) = xᵀ Q x + λ (∑_i x_i - k)²`:
`cost(x) = xᵀ (Q + λ J) x - 2 λ k (∑_i x_i) + λ k²` (correcting the identity matrix `I`
and dropped factor of `2` in `main.tex:477–479`). -/
theorem penalizedQuboCost_eq_quad_sub_linear (G : SimpleGraph V) [DecidableRel G.Adj]
    (lam : ℝ) (k : ℕ) (x : V → ℝ) :
    penalizedQuboCost G lam k x =
      x ⬝ᵥ (penalizedQuboMatrix G lam *ᵥ x) -
        2 * lam * (k : ℝ) * (∑ v : V, x v) + lam * (k : ℝ) ^ 2 := by
  have hJ : x ⬝ᵥ ((Matrix.of fun _ _ : V ↦ (1 : ℝ)) *ᵥ x) = (∑ v : V, x v) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, one_mul, sq, Finset.sum_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hquad : x ⬝ᵥ (penalizedQuboMatrix G lam *ᵥ x) =
      quboCost G x + lam * (∑ v : V, x v) ^ 2 := by
    rw [penalizedQuboMatrix, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul, hJ, quboCost]
  rw [penalizedQuboCost, hquad]
  ring

/-- Exact optimality of the cardinality-penalized QUBO when `α(G) = k` and `λ ≥ 0`: a vertex
subset `M` minimizes `penalizedQuboCost G lam k` over all binary indicator vectors iff `M` is an
MIS of `G` (hence of size `k`). -/
theorem penalizedQuboCost_min_iff_of_indepNum_eq {G : SimpleGraph V} [DecidableRel G.Adj]
    {lam : ℝ} (hlam : 0 ≤ lam) {k : ℕ} (hk : G.indepNum = k) (M : Finset V) :
    (∀ T : Finset V,
        penalizedQuboCost G lam k (indicatorVec M) ≤
          penalizedQuboCost G lam k (indicatorVec T)) ↔
      G.IsMaximumIndepSet M := by
  have hex : ∃ M₀ : Finset V, G.IsNIndepSet k M₀ := hk ▸ G.exists_isNIndepSet_indepNum
  obtain ⟨M₀, hM₀⟩ := hex
  have hM₀_mis : G.IsMaximumIndepSet M₀ :=
    ⟨hM₀.isIndepSet, fun T hT ↦ by rw [hM₀.card_eq, ← hk]; exact hT.card_le_indepNum⟩
  have hsum_ind : ∀ T : Finset V, (∑ v : V, indicatorVec T v) = (T.card : ℝ) := fun T ↦ by
    simp [indicatorVec]
  have hM₀_val : penalizedQuboCost G lam k (indicatorVec M₀) = -(k : ℝ) := by
    rw [penalizedQuboCost, quboCost_indicatorVec_of_isIndepSet hM₀.isIndepSet, hsum_ind,
      hM₀.card_eq]
    ring
  constructor
  · intro hmin
    have hle := hmin M₀
    rw [hM₀_val] at hle
    have hbase : -(k : ℝ) ≤ quboCost G (indicatorVec M) := by
      have h := quboCost_le_of_isMaximumIndepSet hM₀_mis (indicatorVec_zero_or_one M)
      rw [quboCost_indicatorVec_of_isIndepSet hM₀.isIndepSet, hM₀.card_eq] at h
      exact h
    have hpen : 0 ≤ lam * ((∑ v : V, indicatorVec M v) - (k : ℝ)) ^ 2 :=
      mul_nonneg hlam (sq_nonneg _)
    have hEq : quboCost G (indicatorVec M) = -(k : ℝ) := by
      rw [penalizedQuboCost] at hle
      linarith
    by_contra hnot
    have hlt := quboCost_lt_of_isMaximumIndepSet_of_not_isMaximumIndepSet hM₀_mis hnot
    rw [quboCost_indicatorVec_of_isIndepSet hM₀.isIndepSet, hM₀.card_eq] at hlt
    linarith
  · intro hM T
    have hM_card : M.card = k := by
      have h1 : M.card ≤ M₀.card := hM₀_mis.maximum M hM.isIndepSet
      have h2 : M₀.card ≤ M.card := hM.maximum M₀ hM₀.isIndepSet
      have h3 : M₀.card = k := hM₀.card_eq
      omega
    have hM_val : penalizedQuboCost G lam k (indicatorVec M) = -(k : ℝ) := by
      rw [penalizedQuboCost, quboCost_indicatorVec_of_isIndepSet hM.isIndepSet, hsum_ind, hM_card]
      ring
    rw [hM_val, penalizedQuboCost]
    have hbase : -(k : ℝ) ≤ quboCost G (indicatorVec T) := by
      have h := quboCost_le_of_isMaximumIndepSet hM (indicatorVec_zero_or_one T)
      rw [quboCost_indicatorVec_of_isIndepSet hM.isIndepSet, hM_card] at h
      exact h
    have hpen : 0 ≤ lam * ((∑ v : V, indicatorVec T v) - (k : ℝ)) ^ 2 :=
      mul_nonneg hlam (sq_nonneg _)
    linarith

/-! ### Source-note counterexamples & non-vacuity witness -/

/-- Counterexample to `main.tex:477`: on `Fin 2` with binary vector `x = (1, 1)`,
`(∑_i x_i)² = 4 ≠ 2 = xᵀ I x`. -/
theorem modified_qubo_identity_counterexample :
    let x : Fin 2 → ℝ := ![1, 1]
    (∀ i, x i = 0 ∨ x i = 1) ∧
      (∑ i : Fin 2, x i) ^ 2 ≠ x ⬝ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x) := by
  refine ⟨fun i ↦ by fin_cases i <;> simp, ?_⟩
  norm_num [Fin.sum_univ_two, dotProduct, Matrix.mulVec]

/-- Counterexample showing that replacing `(∑ x_i)²` by `xᵀ I x` in `main.tex:477–478` breaks MIS
minimization: for `G = K₂` (`α(K₂) = 1`), `k = 1`, and `λ = 2`, the paper's `Q + λ I` objective
strictly prefers the non-independent set `{0, 1}` over the MIS `{0}`. -/
theorem paper_modified_qubo_mis_counterexample :
    let G : SimpleGraph (Fin 2) := ⊤
    let Q := quboMatrix G
    let lam : ℝ := 2
    let k : ℕ := 1
    let paperObj := fun x : Fin 2 → ℝ ↦
      x ⬝ᵥ ((Q + lam • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ x) - 2 * lam * (k : ℝ) * (∑ i, x i)
    G.IsMaximumIndepSet ({0} : Finset (Fin 2)) ∧
      ¬ G.IsIndepSet ((Finset.univ : Finset (Fin 2)) : Set (Fin 2)) ∧
      paperObj (indicatorVec Finset.univ) < paperObj (indicatorVec {0}) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro u hu v hv huv
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hu hv
    exact (huv (hu.trans hv.symm)).elim
  · intro T hT
    by_contra hlt
    have hcard : 2 ≤ T.card := by simp at hlt; omega
    have h0 : (0 : Fin 2) ∈ T := by
      by_contra h0
      have hsub : T ⊆ {1} := fun x hx ↦ by
        fin_cases x
        · exact (h0 hx).elim
        · simp
      have := Finset.card_le_card hsub
      simp at this; omega
    have h1 : (1 : Fin 2) ∈ T := by
      by_contra h1
      have hsub : T ⊆ {0} := fun x hx ↦ by
        fin_cases x
        · simp
        · exact (h1 hx).elim
      have := Finset.card_le_card hsub
      simp at this; omega
    exact hT h0 h1 (by decide) (by decide)
  · intro h
    exact h (Finset.mem_univ (0 : Fin 2)) (Finset.mem_univ (1 : Fin 2)) (by decide) (by decide)
  · norm_num [quboMatrix, indicatorVec, Fin.sum_univ_two, dotProduct, Matrix.mulVec]

/-- Joint non-vacuity witness for Proposition 4.1 (`prop:mis-minimization`) and the penalized
QUBO theorem on the 4-cycle `C₄` (nontrivial graph with `|V| = 4`, `|E| = 4`, `α(C₄) = 2`,
and MIS `{0, 2}`). -/
theorem qubo_mis_witness_c4 :
    let G : SimpleGraph (Fin 4) := SimpleGraph.fromRel fun i j ↦
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 0)
    let M : Finset (Fin 4) := {0, 2}
    G.IsMaximumIndepSet M ∧ G.indepNum = 2 ∧
      quboCost G (indicatorVec M) = -2 ∧
      penalizedQuboCost G 3 2 (indicatorVec M) = -2 := by
  classical
  let G : SimpleGraph (Fin 4) := SimpleGraph.fromRel fun i j ↦
    (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 0)
  let M : Finset (Fin 4) := {0, 2}
  have hM_indep : G.IsIndepSet (M : Set (Fin 4)) := by
    intro u hu v hv huv hadj
    simp only [M, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
      simp_all [G, SimpleGraph.fromRel_adj]
  have hM_max : ∀ T : Finset (Fin 4), G.IsIndepSet (T : Set (Fin 4)) → T.card ≤ M.card := by
    intro T hT
    have h01 : ¬ ((0 : Fin 4) ∈ T ∧ (1 : Fin 4) ∈ T) := fun ⟨h0, h1⟩ ↦
      hT h0 h1 (by decide) (by simp [G, SimpleGraph.fromRel_adj])
    have h23 : ¬ ((2 : Fin 4) ∈ T ∧ (3 : Fin 4) ∈ T) := fun ⟨h2, h3⟩ ↦
      hT h2 h3 (by decide) (by simp [G, SimpleGraph.fromRel_adj])
    have hcard_le : T.card ≤ 2 := by
      have hpart : T = (T ∩ {0, 1}) ∪ (T ∩ {2, 3}) := by
        ext x; fin_cases x <;> simp
      have h1 : (T ∩ {0, 1}).card ≤ 1 := by
        by_contra hgt
        have h2 : 2 ≤ (T ∩ {0, 1}).card := by omega
        have heq : T ∩ {0, 1} = {0, 1} := Finset.eq_of_subset_of_card_le
          Finset.inter_subset_right (by simpa using h2)
        have h0 : (0 : Fin 4) ∈ T ∩ {0, 1} := by rw [heq]; simp
        have h1' : (1 : Fin 4) ∈ T ∩ {0, 1} := by rw [heq]; simp
        exact h01 ⟨(Finset.mem_inter.1 h0).1, (Finset.mem_inter.1 h1').1⟩
      have h2 : (T ∩ {2, 3}).card ≤ 1 := by
        by_contra hgt
        have h2' : 2 ≤ (T ∩ {2, 3}).card := by omega
        have heq : T ∩ {2, 3} = {2, 3} := Finset.eq_of_subset_of_card_le
          Finset.inter_subset_right (by simpa using h2')
        have h2m : (2 : Fin 4) ∈ T ∩ {2, 3} := by rw [heq]; simp
        have h3m : (3 : Fin 4) ∈ T ∩ {2, 3} := by rw [heq]; simp
        exact h23 ⟨(Finset.mem_inter.1 h2m).1, (Finset.mem_inter.1 h3m).1⟩
      calc T.card = ((T ∩ {0, 1}) ∪ (T ∩ {2, 3})).card := by rw [← hpart]
        _ ≤ (T ∩ {0, 1}).card + (T ∩ {2, 3}).card := Finset.card_union_le _ _
        _ ≤ 1 + 1 := Nat.add_le_add h1 h2
    have hMc : M.card = 2 := by decide
    omega
  have hMis : G.IsMaximumIndepSet M := ⟨hM_indep, hM_max⟩
  have hindep : G.indepNum = 2 := by
    have hle : G.indepNum ≤ 2 := by
      obtain ⟨T, hT⟩ := G.exists_isNIndepSet_indepNum
      have h1 := hM_max T hT.isIndepSet
      have hMc : M.card = 2 := by decide
      have hTc : T.card = G.indepNum := hT.card_eq
      omega
    have hge : 2 ≤ G.indepNum := by
      have h := hM_indep.card_le_indepNum
      have hMc : M.card = 2 := by decide
      omega
    omega
  have hcost : quboCost G (indicatorVec M) = -2 := by
    rw [quboCost_indicatorVec_of_isIndepSet hM_indep]
    have hMc : M.card = 2 := by decide
    rw [hMc]
    norm_num
  have hpen : penalizedQuboCost G 3 2 (indicatorVec M) = -2 := by
    rw [penalizedQuboCost, hcost]
    have hsum : (∑ v : Fin 4, indicatorVec M v) = 2 := by
      simp only [indicatorVec, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
      have hMc : M.card = 2 := by decide
      rw [hMc]; norm_num
    rw [hsum]
    norm_num
  exact ⟨hMis, hindep, hcost, hpen⟩

end QuboCost

attribute [nolint defsWithUnderscore]
  quboMatrix indicatorVec quboCost penalizedQuboCost penalizedQuboMatrix

end Papers.arxiv_2411_19906
