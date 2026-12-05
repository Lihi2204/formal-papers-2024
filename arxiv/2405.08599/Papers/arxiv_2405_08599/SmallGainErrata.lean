module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanqiu Mo, He Wang, "The distributed
   biased min-consensus protocol revisited: pre-specified finite time control strategies and
   small-gain based analysis", arXiv:2405.08599 (v1), https://arxiv.org/abs/2405.08599. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2405_08599.PerturbedDBMC

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Nodewise Error Trajectories, Gain Matrix, and Small-Gain Cycle Condition

Formalization of Lemma 11 (`\label{le:trajectory}`, Eqs. (45)–(46) `\label{eq:fors}` and
`\label{eq:forns}`), the gain matrix and induced max-plus / diagonal operators Eqs. (47)–(51), and
Lemma 12 from Section IV and the Appendix of
Yuanqiu Mo and He Wang, *"The distributed biased min-consensus protocol revisited: pre-specified
finite time control strategies and small-gain based analysis"* (`arXiv:2405.08599v1`), under
standard Lean axioms, together with counterexamples and repairs for Section IV statement and
typographical discrepancies.

## Main declarations

- `Papers.arxiv_2405_08599.source_abs_errorVec_eq_zero`,
  `Papers.arxiv_2405_08599.source_error_eq_zero_of_isCaratheodorySol`,
  `Papers.arxiv_2405_08599.source_abs_error_eq_zero_of_isCaratheodorySol`: source-node error
  invariance $|e_i(t)| = 0$ for $i \in S$ (Eq. (45)) for classical and
  Carathéodory solutions.
- `Papers.arxiv_2405_08599.perturbedErrorVecField_le_of_mem_trueParents`,
  `Papers.arxiv_2405_08599.neg_perturbedErrorVecField_le_of_mem_curParents_of_mem_trueParents`,
  `Papers.arxiv_2405_08599.neg_perturbedErrorVecField_le_of_mem_curParents_of_notMem_trueParents`:
  pointwise coordinate drift bounds for `perturbedErrorVecField` on `G.Dart → ℝ`.
- `Papers.arxiv_2405_08599.abs_errorVec_dini_le_of_pos`,
  `Papers.arxiv_2405_08599.abs_errorVec_dini_le_of_neg_of_mem_trueParents`,
  `Papers.arxiv_2405_08599.abs_errorVec_dini_le_of_neg_of_notMem_trueParents`,
  `Papers.arxiv_2405_08599.abs_error_trajectory_implication_of_hasDerivWithinAt_Ioi`,
  `Papers.arxiv_2405_08599.lemma11_trajectory_implication`,
  `Papers.arxiv_2405_08599.lemma11_trajectory_implication_of_isCaratheodorySol`,
  `Papers.arxiv_2405_08599.lemma11_trajectory`: nodewise upper right Dini derivative bounds and
  full Lemma 11 (`\label{le:trajectory}`, Eqs. (45)–(46)) for all $i \in V$, including $e_i(t) = 0$.
- `Papers.arxiv_2405_08599.rawGainMatrix`, `Papers.arxiv_2405_08599.gainMatrix`,
  `Papers.arxiv_2405_08599.gainAdjacencyMatrix`,
  `Papers.arxiv_2405_08599.gainAdjacencyMatrix_eq_one`,
  `Papers.arxiv_2405_08599.eq_tra_repaired`,
  `Papers.arxiv_2405_08599.eq_tra_repaired_of_isCaratheodorySol`,
  `Papers.arxiv_2405_08599.gainMaxPlusOp`, `Papers.arxiv_2405_08599.diagScaleOp`:
  verbatim and repaired Eqs. (47)–(51).
- `Papers.arxiv_2405_08599.lemma12_le_D_counterexample`,
  `Papers.arxiv_2405_08599.finCycle_gainMatrix_prod_le`,
  `Papers.arxiv_2405_08599.listCycle_gainMatrix_prod_le`,
  `Papers.arxiv_2405_08599.lemma12_le_D_repaired`: counterexample to Lemma 12
  under $1 < \eta < 1/\zeta$, cyclic gain-product bound, and repaired Lemma 12 under
  $\zeta \eta^{\mathcal{D}(G)-1} < 1$.

## Source correspondence

Corresponds to `manuscript.tex`:
- Non-parent gain ratio Eq. (44): lines 781–784 (defined in
  `ParentLayers.lean`).
- Lemma 11 (`\label{le:trajectory}`, Eqs. (45)–(46) `\label{eq:fors}`):
  lines 788–798 and Appendix lines 1137–1157 (`\label{eq:inp}`–`\label{eq:c2}`). Note that
  Eq. (46) holds unconditionally for all $i \in V \setminus S$, including at $e_i(t) = 0$, by
  selecting the true-parent disjunct when $\dot{e}_i(t) \ge 0$ and the current-parent disjunct
  when $\dot{e}_i(t) < 0$.
- Gain matrix, adjacency matrix, max-plus operator, and diagonal operator Eqs. (47)–(51):
  lines 799–836.
- Lemma 12: lines 839–841 and Appendix lines 1159–1168.

## Formalization notes

1. **Eqs. (47)–(49) typographical discrepancies (lines 800–815)**: Eq. (47)
   swaps $\zeta \eta$ and $\eta$ between $j \in \mathcal{P}(i)$ and $j \notin \mathcal{P}(i)$
   relative to Lemma 11 (line 797) and Lemma 12's proof (line 1162); Eq. (48)
   prints $a_{ij} = 0$ otherwise instead of $1$ (contradicting line 818); and Eq. (49) repeats
   $V_1(e_1(t))$ at the end of the maximum instead of $V_n(e_n(t))$.
2. **Lemma 12 (`\label{le:D}`, line 840) cycle condition**: $1 < \eta < 1/\zeta$ is insufficient
   for mixed cycles combining true-parent and non-parent edges; a counterexample is proved in
   `lemma12_le_D_counterexample` and a sharp repair under $\zeta \eta^{\mathcal{D}(G)-1} < 1$ is
   proved in `lemma12_le_D_repaired`.
-/

public section

namespace Papers.arxiv_2405_08599

open SimpleGraph

section NodewiseErrorTrajectories

variable {V : Type*}

private lemma hasDerivWithinAt_errorVec_coord_Ioi [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → V → ℝ) (wPert : ℝ → V → V → ℝ) (S : Set V)
    [DecidablePred (· ∈ S)] (η : ℝ) {x : ℝ → V → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hx : HasDerivWithinAt x (perturbedDbmcVecField G (wPert t) S η (x t)) (Set.Ici 0) t)
    (i : V) :
    HasDerivWithinAt (fun s ↦ errorVec G w S (x s) i)
      (perturbedDbmcVecField G (wPert t) S η (x t) i) (Set.Ioi t) t := by
  have h1 := hasDerivWithinAt_errorVec_of_perturbedDbmc G w wPert S η hx
  rw [perturbedErrorVecField_eq_perturbedDbmcVecField] at h1
  have h2 := ((ContinuousLinearMap.proj (R := ℝ) i).hasFDerivAt).comp_hasDerivWithinAt t h1
  exact h2.mono (fun _ (hs : t < _) ↦ ht.trans hs.le)

private lemma upperRightDini_abs_eq_of_pos {f : ℝ → ℝ} {d t : ℝ}
    (hf : HasDerivWithinAt f d (Set.Ioi t) t) (hpos : 0 < f t) :
    Real.upperRightDini (fun s ↦ |f s|) t = (d : EReal) := by
  have hev : ∀ᶠ s in nhdsWithin t (Set.Ioi t), 0 < f s :=
    hf.continuousWithinAt.preimage_mem_nhdsWithin (Ioi_mem_nhds hpos)
  exact (Real.hasDerivWithinAt_Ioi_iff_dini.mp
    (hf.congr_of_eventuallyEq (hev.mono fun _ hs ↦ abs_of_pos hs) (abs_of_pos hpos))).1

private lemma upperRightDini_abs_eq_of_neg {f : ℝ → ℝ} {d t : ℝ}
    (hf : HasDerivWithinAt f d (Set.Ioi t) t) (hneg : f t < 0) :
    Real.upperRightDini (fun s ↦ |f s|) t = ((-d : ℝ) : EReal) := by
  simpa only [abs_neg] using
    upperRightDini_abs_eq_of_pos (f := fun s ↦ -f s) hf.neg (neg_pos.mpr hneg)

private lemma upperRightDini_abs_eq_abs_of_zero {f : ℝ → ℝ} {d t : ℝ}
    (hf : HasDerivWithinAt f d (Set.Ioi t) t) (hz : f t = 0) :
    Real.upperRightDini (fun s ↦ |f s|) t = ((|d| : ℝ) : EReal) := by
  have hslope := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl t)).mp hf
  have hcont : Filter.Tendsto (fun s ↦ |slope f t s|)
      (nhdsWithin t (Set.Ioi t)) (nhds |d|) :=
    continuous_abs.continuousAt.tendsto.comp hslope
  have habs_deriv : HasDerivWithinAt (fun s ↦ |f s|) |d| (Set.Ioi t) t := by
    rw [hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl t)]
    refine hcont.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : t < s)
    have hsub : 0 < s - t := sub_pos.mpr hs
    simp [slope_def_field, hz, abs_div, abs_of_pos hsub]
  exact (Real.hasDerivWithinAt_Ioi_iff_dini.mp habs_deriv).1

private lemma curParents_deviatedWeight_edgeWeightDeviation [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w wPert : V → V → ℝ) (S : Set V) (x : V → ℝ) (i : V) :
    curParents G (deviatedWeight G w (edgeWeightDeviation G w wPert)) S x i =
      curParents G wPert S x i := by
  ext j
  simp only [mem_curParents_iff, dbmcNeighborMin_deviatedWeight_edgeWeightDeviation]
  constructor
  · rintro ⟨hi, hadj, hmin⟩
    refine ⟨hi, hadj, ?_⟩
    rwa [deviatedWeight_edgeWeightDeviation G w wPert hadj] at hmin
  · rintro ⟨hi, hadj, hmin⟩
    refine ⟨hi, hadj, ?_⟩
    rwa [deviatedWeight_edgeWeightDeviation G w wPert hadj]

/-- Equation (45): along any solution `x` to Eq. (34) on `Set.Ici 0` with
`x 0 i = 0` on `S`, every source node `i ∈ S` satisfies `|e_i(t)| = 0` for all `t ≥ 0`. -/
theorem source_abs_errorVec_eq_zero [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : V → V → ℝ} {wPert : ℝ → V → V → ℝ} {S : Set V} [DecidablePred (· ∈ S)]
    (hG : IsDBMCGraph G w S) {η : ℝ} {x : ℝ → V → ℝ}
    (hx : ∀ s ≥ 0, HasDerivWithinAt x (perturbedDbmcVecField G (wPert s) S η (x s)) (Set.Ici 0) s)
    {i : V} (hi : i ∈ S) (hx0 : x 0 i = 0) {t : ℝ} (ht : 0 ≤ t) :
    |errorVec G w S (x t) i| = 0 := by
  have hxt : x t i = 0 := by
    rcases ht.eq_or_lt with rfl | hpos
    · exact hx0
    · let projI : (V → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) i
      have hcoord : ∀ s ≥ 0,
          HasDerivWithinAt (fun r ↦ x r i)
            (perturbedDbmcVecField G (wPert s) S η (x s) i) (Set.Ici 0) s :=
        fun s hs ↦ (projI.hasFDerivAt).comp_hasDerivWithinAt s (hx s hs)
      have hcont : ContinuousOn (fun s ↦ x s i) (Set.Icc 0 t) :=
        fun s hs ↦ (hcoord s hs.1).continuousWithinAt.mono Set.Icc_subset_Ici_self
      have hderiv : ∀ s ∈ Set.Ioo (0 : ℝ) t, HasDerivAt (fun r ↦ x r i) 0 s := fun s hs ↦ by
        have h1 : HasDerivWithinAt (fun r ↦ x r i)
            (perturbedDbmcVecField G (wPert s) S η (x s) i) (Set.Icc 0 t) s :=
          (hcoord s hs.1.le).mono Set.Icc_subset_Ici_self
        rw [perturbedDbmcVecField_of_mem G (wPert s) S η (x s) hi] at h1
        exact h1.hasDerivAt (Icc_mem_nhds hs.1 hs.2)
      obtain ⟨_, _, hc⟩ :=
        exists_hasDerivAt_eq_slope (fun r ↦ x r i) (fun _ ↦ (0 : ℝ)) hpos hcont hderiv
      rw [hx0, sub_zero, sub_zero, eq_comm, div_eq_zero_iff] at hc
      exact hc.resolve_right hpos.ne'
  rw [errorVec_of_mem_sources hG (x t) hi, hxt, abs_zero]

/-- Carathéodory version of Eq. (45): along any Carathéodory solution `e`
to `perturbedErrorVecField G w S η` with `e₀ i = 0` on `S`, every source node `i ∈ S` satisfies
`e t i = 0` for all `t ≥ 0`. -/
theorem source_error_eq_zero_of_isCaratheodorySol [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → V → ℝ) (S : Set V) [DecidablePred (· ∈ S)] (η : ℝ)
    {uFull : ℝ → G.Dart → ℝ} {e₀ : V → ℝ} {e : ℝ → V → ℝ}
    (he : IsCaratheodorySol (perturbedErrorVecField G w S η) uFull e₀ e)
    {i : V} (hi : i ∈ S) (he₀ : e₀ i = 0) {t : ℝ} (ht : 0 ≤ t) :
    e t i = 0 :=
  (he.eval_const_of_zero
    (fun s _ ↦ perturbedErrorVecField_of_mem G w S η (e s) (uFull s) hi) t ht).trans he₀

/-- Carathéodory version of Eq. (45): along any Carathéodory solution `e`
to `perturbedErrorVecField G w S η` with `e₀ i = 0` on `S`, `|e t i| = 0` for all `t ≥ 0`. -/
theorem source_abs_error_eq_zero_of_isCaratheodorySol [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → V → ℝ) (S : Set V) [DecidablePred (· ∈ S)] (η : ℝ)
    {uFull : ℝ → G.Dart → ℝ} {e₀ : V → ℝ} {e : ℝ → V → ℝ}
    (he : IsCaratheodorySol (perturbedErrorVecField G w S η) uFull e₀ e)
    {i : V} (hi : i ∈ S) (he₀ : e₀ i = 0) {t : ℝ} (ht : 0 ≤ t) :
    |e t i| = 0 := by
  rw [source_error_eq_zero_of_isCaratheodorySol G w S η he hi he₀ ht, abs_zero]

/-- Pointwise coordinate upper bound for `perturbedErrorVecField` when `i ∉ S` and
`j ∈ trueParents G w S i` (Appendix `\label{eq:inp}`–`\label{eq:c1}`, lines 1139–1144). -/
theorem perturbedErrorVecField_le_of_mem_trueParents [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {w : V → V → ℝ} {S : Set V} [DecidablePred (· ∈ S)]
    {η : ℝ} (hη : 0 < η) (e : V → ℝ) {u₀ : G.Dart → ℝ} {uNorm : ℝ}
    (hu : ∀ d : G.Dart, |u₀ d| ≤ uNorm) {i : V} (hi : i ∉ S)
    {j : V} (hj : j ∈ trueParents G w S i) :
    perturbedErrorVecField G w S η e u₀ i ≤ -η * e i + η * e j + η * uNorm := by
  obtain ⟨_, hadj, hdist⟩ := (mem_trueParents_iff G w S i j).mp hj
  have hmin := dbmcNeighborMin_le_add_weight G (deviatedWeight G w u₀)
    (fun k ↦ sourceDist G w S k + e k) hadj
  rw [deviatedWeight_of_adj G w u₀ hadj] at hmin
  have hu_ij : u₀ ⟨(i, j), hadj⟩ ≤ uNorm := (le_abs_self _).trans (hu ⟨(i, j), hadj⟩)
  rw [perturbedErrorVecField_of_notMem G w S η e u₀ hi]
  nlinarith

/-- Pointwise negated coordinate upper bound for `perturbedErrorVecField` when `i ∉ S` and
`j ∈ curParents G (deviatedWeight G w u₀) S (fun k ↦ sourceDist G w S k + e k) i ∩
trueParents G w S i`. -/
theorem neg_perturbedErrorVecField_le_of_mem_curParents_of_mem_trueParents [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {w : V → V → ℝ} {S : Set V}
    [DecidablePred (· ∈ S)] {η : ℝ} (hη : 0 < η) (e : V → ℝ) {u₀ : G.Dart → ℝ} {uNorm : ℝ}
    (hu : ∀ d : G.Dart, |u₀ d| ≤ uNorm) {i : V} (hi : i ∉ S)
    {j : V}
    (hjCur : j ∈ curParents G (deviatedWeight G w u₀) S (fun k ↦ sourceDist G w S k + e k) i)
    (hjTrue : j ∈ trueParents G w S i) :
    -perturbedErrorVecField G w S η e u₀ i ≤ η * e i - η * e j + η * uNorm := by
  obtain ⟨_, hadj, hmin⟩ := (mem_curParents_iff G (deviatedWeight G w u₀) S
    (fun k ↦ sourceDist G w S k + e k) i j).mp hjCur
  obtain ⟨_, _, hdist⟩ := (mem_trueParents_iff G w S i j).mp hjTrue
  rw [deviatedWeight_of_adj G w u₀ hadj] at hmin
  have hu_ij : -u₀ ⟨(i, j), hadj⟩ ≤ uNorm := (neg_le_abs _).trans (hu ⟨(i, j), hadj⟩)
  rw [perturbedErrorVecField_of_notMem G w S η e u₀ hi]
  nlinarith

/-- Pointwise negated coordinate upper bound for `perturbedErrorVecField` when `i ∉ S` and
`j ∈ curParents G (deviatedWeight G w u₀) S (fun k ↦ sourceDist G w S k + e k) i \
trueParents G w S i` (Appendix `\label{eq:hj}`–`\label{eq:c2}`, lines 1150–1155). -/
theorem neg_perturbedErrorVecField_le_of_mem_curParents_of_notMem_trueParents [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {w : V → V → ℝ} {S : Set V}
    [DecidablePred (· ∈ S)] (hG : IsDBMCGraph G w S)
    {ζ : ℝ} (hζ : IsNonParentGainRatio G w S ζ) {η : ℝ} (hη : 0 < η)
    (e : V → ℝ) {j : V} (hxj_nonneg : 0 ≤ sourceDist G w S j + e j)
    {u₀ : G.Dart → ℝ} {uNorm : ℝ} (hu : ∀ d : G.Dart, |u₀ d| ≤ uNorm)
    {i : V} (hi : i ∉ S)
    (hjCur : j ∈ curParents G (deviatedWeight G w u₀) S (fun k ↦ sourceDist G w S k + e k) i)
    (hjNotTrue : j ∉ trueParents G w S i) :
    -perturbedErrorVecField G w S η e u₀ i ≤ η * e i - (ζ * η) * e j + η * uNorm := by
  obtain ⟨_, hadj, hmin⟩ := (mem_curParents_iff G (deviatedWeight G w u₀) S
    (fun k ↦ sourceDist G w S k + e k) i j).mp hjCur
  rw [deviatedWeight_of_adj G w u₀ hadj] at hmin
  have hratio := hζ.le_mul hadj hjNotTrue
  have hw_nonneg := hG.isPosEdgeWeight.nonneg hadj
  have hrem_nonneg : 0 ≤ (1 - ζ) * (sourceDist G w S j + e j + w i j) :=
    mul_nonneg (by linarith [hζ.lt_one]) (by linarith)
  have hu_ij : -u₀ ⟨(i, j), hadj⟩ ≤ uNorm := (neg_le_abs _).trans (hu ⟨(i, j), hadj⟩)
  have _hstep : sourceDist G w S i + e i - (sourceDist G w S j + e j + w i j +
      u₀ ⟨(i, j), hadj⟩) ≤ e i - ζ * e j + uNorm := by linarith
  rw [perturbedErrorVecField_of_notMem G w S η e u₀ hi]
  nlinarith

/-- Nodewise upper right Dini derivative bound when `e_i(t) > 0` and `j ∈ trueParents G w S i`
(Appendix lines 1138–1144, `\label{eq:inp}`–`\label{eq:c1}`). -/
theorem abs_errorVec_dini_le_of_pos [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : V → V → ℝ} {wPert : ℝ → V → V → ℝ} {S : Set V} [DecidablePred (· ∈ S)]
    {η : ℝ} (hη : 0 < η) {x : ℝ → V → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hx : HasDerivWithinAt x (perturbedDbmcVecField G (wPert t) S η (x t)) (Set.Ici 0) t)
    {uFull : ℝ → G.Dart → ℝ} (hu : SupNormBoundedInput uFull)
    (hu_eq : uFull t = edgeWeightDeviation G w (wPert t))
    {i : V} (hi : i ∉ S) (hpos : 0 < errorVec G w S (x t) i)
    {j : V} (hj : j ∈ trueParents G w S i) :
    Real.upperRightDini (fun s ↦ |errorVec G w S (x s) i|) t ≤
      ((-η * |errorVec G w S (x t) i| + η * |errorVec G w S (x t) j| +
        η * inputSupNorm uFull : ℝ) : EReal) := by
  have hle := perturbedErrorVecField_le_of_mem_trueParents hη (errorVec G w S (x t))
    (abs_dart_le_inputSupNorm hu ht) hi hj
  rw [hu_eq, perturbedErrorVecField_eq_perturbedDbmcVecField] at hle
  rw [upperRightDini_abs_eq_of_pos (hasDerivWithinAt_errorVec_coord_Ioi G w wPert S η ht hx i) hpos,
    EReal.coe_le_coe_iff, abs_of_pos hpos]
  have hej : errorVec G w S (x t) j ≤ |errorVec G w S (x t) j| := le_abs_self _
  nlinarith

/-- Nodewise upper right Dini derivative bound when `e_i(t) < 0` and
`j ∈ curParents G (wPert t) S (x t) i ∩ trueParents G w S i`. -/
theorem abs_errorVec_dini_le_of_neg_of_mem_trueParents [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {w : V → V → ℝ} {wPert : ℝ → V → V → ℝ} {S : Set V}
    [DecidablePred (· ∈ S)] {η : ℝ} (hη : 0 < η) {x : ℝ → V → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hx : HasDerivWithinAt x (perturbedDbmcVecField G (wPert t) S η (x t)) (Set.Ici 0) t)
    {uFull : ℝ → G.Dart → ℝ} (hu : SupNormBoundedInput uFull)
    (hu_eq : uFull t = edgeWeightDeviation G w (wPert t))
    {i : V} (hi : i ∉ S) (hneg : errorVec G w S (x t) i < 0)
    {j : V} (hjCur : j ∈ curParents G (wPert t) S (x t) i)
    (hjTrue : j ∈ trueParents G w S i) :
    Real.upperRightDini (fun s ↦ |errorVec G w S (x s) i|) t ≤
      ((-η * |errorVec G w S (x t) i| + η * |errorVec G w S (x t) j| +
        η * inputSupNorm uFull : ℝ) : EReal) := by
  have hcur' : j ∈ curParents G (deviatedWeight G w (uFull t)) S
      (fun k ↦ sourceDist G w S k + errorVec G w S (x t) k) i := by
    have hsum : (fun k ↦ sourceDist G w S k + errorVec G w S (x t) k) = x t := by
      ext k; simp [errorVec_apply]
    rwa [hsum, hu_eq, curParents_deviatedWeight_edgeWeightDeviation]
  have hle := neg_perturbedErrorVecField_le_of_mem_curParents_of_mem_trueParents hη
    (errorVec G w S (x t)) (abs_dart_le_inputSupNorm hu ht) hi hcur' hjTrue
  rw [hu_eq, perturbedErrorVecField_eq_perturbedDbmcVecField] at hle
  rw [upperRightDini_abs_eq_of_neg (hasDerivWithinAt_errorVec_coord_Ioi G w wPert S η ht hx i) hneg,
    EReal.coe_le_coe_iff, abs_of_neg hneg]
  have hej : -errorVec G w S (x t) j ≤ |errorVec G w S (x t) j| := neg_le_abs _
  nlinarith

/-- Nodewise upper right Dini derivative bound when `e_i(t) < 0` and
`j ∈ curParents G (wPert t) S (x t) i \ trueParents G w S i`
(Appendix lines 1150–1155). -/
theorem abs_errorVec_dini_le_of_neg_of_notMem_trueParents [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {w : V → V → ℝ} {S : Set V} [DecidablePred (· ∈ S)]
    (hG : IsDBMCGraph G w S) {ζ : ℝ} (hζ : IsNonParentGainRatio G w S ζ)
    {wPert : ℝ → V → V → ℝ} {η : ℝ} (hη : 0 < η) {x : ℝ → V → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hx : HasDerivWithinAt x (perturbedDbmcVecField G (wPert t) S η (x t)) (Set.Ici 0) t)
    {j : V} (hxj_nonneg : 0 ≤ x t j)
    {uFull : ℝ → G.Dart → ℝ} (hu : SupNormBoundedInput uFull)
    (hu_eq : uFull t = edgeWeightDeviation G w (wPert t))
    {i : V} (hi : i ∉ S) (hneg : errorVec G w S (x t) i < 0)
    (hjCur : j ∈ curParents G (wPert t) S (x t) i)
    (hjNotTrue : j ∉ trueParents G w S i) :
    Real.upperRightDini (fun s ↦ |errorVec G w S (x s) i|) t ≤
      ((-η * |errorVec G w S (x t) i| + (ζ * η) * |errorVec G w S (x t) j| +
        η * inputSupNorm uFull : ℝ) : EReal) := by
  have hsum : (fun k ↦ sourceDist G w S k + errorVec G w S (x t) k) = x t := by
    ext k; simp [errorVec_apply]
  have hcur' : j ∈ curParents G (deviatedWeight G w (uFull t)) S
      (fun k ↦ sourceDist G w S k + errorVec G w S (x t) k) i := by
    rwa [hsum, hu_eq, curParents_deviatedWeight_edgeWeightDeviation]
  have hxj' : 0 ≤ sourceDist G w S j + errorVec G w S (x t) j := by
    simpa [errorVec_apply] using hxj_nonneg
  have hle := neg_perturbedErrorVecField_le_of_mem_curParents_of_notMem_trueParents hG hζ hη
    (errorVec G w S (x t)) hxj' (abs_dart_le_inputSupNorm hu ht) hi hcur' hjNotTrue
  rw [hu_eq, perturbedErrorVecField_eq_perturbedDbmcVecField] at hle
  rw [upperRightDini_abs_eq_of_neg (hasDerivWithinAt_errorVec_coord_Ioi G w wPert S η ht hx i) hneg,
    EReal.coe_le_coe_iff, abs_of_neg hneg]
  have hej : -errorVec G w S (x t) j ≤ |errorVec G w S (x t) j| := neg_le_abs _
  have hζη : 0 < ζ * η := mul_pos hζ.pos hη
  nlinarith

/-- Right-hand derivative error-system version of Eq. (46): for any curve
`e : ℝ → V → ℝ` with `HasDerivWithinAt e (perturbedErrorVecField G w S η (e t) (uFull t))
(Set.Ioi t) t` and nonnegative shifted state `0 ≤ sourceDist G w S k + e t k`, the implication of
Lemma 11 holds for every `i ∉ S` (including `e t i = 0`). -/
theorem abs_error_trajectory_implication_of_hasDerivWithinAt_Ioi [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {w : V → V → ℝ} {S : Set V}
    [DecidablePred (· ∈ S)] (hG : IsDBMCGraph G w S)
    {ζ : ℝ} (hζ : IsNonParentGainRatio G w S ζ) {η : ℝ} (hη : 0 < η)
    {e : ℝ → V → ℝ} {t : ℝ} (ht : 0 ≤ t)
    {uFull : ℝ → G.Dart → ℝ} (hu : SupNormBoundedInput uFull)
    (he : HasDerivWithinAt e (perturbedErrorVecField G w S η (e t) (uFull t)) (Set.Ioi t) t)
    (hx_nonneg : ∀ k : V, 0 ≤ sourceDist G w S k + e t k)
    {i : V} (hi : i ∉ S) :
    (∃ j ∈ trueParents G w S i,
      η * |e t j| + η * inputSupNorm uFull ≤ |e t i| →
      Real.upperRightDini (fun s ↦ |e s i|) t ≤
        ((-((η - 1) * |e t i|) : ℝ) : EReal)) ∨
    (∃ j ∈ curParents G (deviatedWeight G w (uFull t)) S
        (fun k ↦ sourceDist G w S k + e t k) i,
      (ζ * η) * |e t j| + η * inputSupNorm uFull ≤ |e t i| →
      Real.upperRightDini (fun s ↦ |e s i|) t ≤
        ((-((η - 1) * |e t i|) : ℝ) : EReal)) := by
  let d : ℝ := perturbedErrorVecField G w S η (e t) (uFull t) i
  have hcoord : HasDerivWithinAt (fun s ↦ e s i) d (Set.Ioi t) t := by
    have h := ((ContinuousLinearMap.proj (R := ℝ) i).hasFDerivAt).comp_hasDerivWithinAt t he
    exact h
  rcases lt_trichotomy (e t i) 0 with hneg | hz | hpos
  · obtain ⟨j, hjCur⟩ := curParents_perturbed_nonempty_of_notMem hG (deviatedWeight G w (uFull t))
      (fun k ↦ sourceDist G w S k + e t k) hi
    by_cases hjTrue : j ∈ trueParents G w S i
    · refine Or.inl ⟨j, hjTrue, fun himp ↦ ?_⟩
      have hle := neg_perturbedErrorVecField_le_of_mem_curParents_of_mem_trueParents hη (e t)
        (abs_dart_le_inputSupNorm hu ht) hi hjCur hjTrue
      rw [upperRightDini_abs_eq_of_neg hcoord hneg, EReal.coe_le_coe_iff]
      have hei : |e t i| = -e t i := abs_of_neg hneg
      have hej : -e t j ≤ |e t j| := neg_le_abs _
      change -d ≤ -((η - 1) * |e t i|); nlinarith
    · refine Or.inr ⟨j, hjCur, fun himp ↦ ?_⟩
      have hle := neg_perturbedErrorVecField_le_of_mem_curParents_of_notMem_trueParents hG hζ hη
        (e t) (hx_nonneg j) (abs_dart_le_inputSupNorm hu ht) hi hjCur hjTrue
      rw [upperRightDini_abs_eq_of_neg hcoord hneg, EReal.coe_le_coe_iff]
      have hei : |e t i| = -e t i := abs_of_neg hneg
      have hej : -e t j ≤ |e t j| := neg_le_abs _
      have hζη : 0 < ζ * η := mul_pos hζ.pos hη
      change -d ≤ -((η - 1) * |e t i|); nlinarith
  · by_cases hd : 0 ≤ d
    · obtain ⟨j, hjTrue⟩ := trueParents_nonempty_of_notMem hG hi
      refine Or.inl ⟨j, hjTrue, fun himp ↦ ?_⟩
      have hle := perturbedErrorVecField_le_of_mem_trueParents hη (e t)
        (abs_dart_le_inputSupNorm hu ht) hi hjTrue
      rw [upperRightDini_abs_eq_abs_of_zero hcoord hz, hz, abs_zero, mul_zero, neg_zero,
        EReal.coe_le_coe_iff]
      rw [hz, abs_zero] at himp
      have hej : e t j ≤ |e t j| := le_abs_self _
      rw [abs_of_nonneg hd]; change d ≤ 0; nlinarith
    · have hd_neg : d < 0 := lt_of_not_ge hd
      obtain ⟨j, hjCur⟩ := curParents_perturbed_nonempty_of_notMem hG (deviatedWeight G w (uFull t))
        (fun k ↦ sourceDist G w S k + e t k) hi
      by_cases hjTrue : j ∈ trueParents G w S i
      · refine Or.inl ⟨j, hjTrue, fun himp ↦ ?_⟩
        have hle := neg_perturbedErrorVecField_le_of_mem_curParents_of_mem_trueParents hη (e t)
          (abs_dart_le_inputSupNorm hu ht) hi hjCur hjTrue
        rw [upperRightDini_abs_eq_abs_of_zero hcoord hz, hz, abs_zero, mul_zero, neg_zero,
          EReal.coe_le_coe_iff]
        rw [hz, abs_zero] at himp
        have hej : -e t j ≤ |e t j| := neg_le_abs _
        rw [abs_of_neg hd_neg]; change -d ≤ 0; nlinarith
      · refine Or.inr ⟨j, hjCur, fun himp ↦ ?_⟩
        have hle := neg_perturbedErrorVecField_le_of_mem_curParents_of_notMem_trueParents hG hζ hη
          (e t) (hx_nonneg j) (abs_dart_le_inputSupNorm hu ht) hi hjCur hjTrue
        rw [upperRightDini_abs_eq_abs_of_zero hcoord hz, hz, abs_zero, mul_zero, neg_zero,
          EReal.coe_le_coe_iff]
        rw [hz, abs_zero] at himp
        have hej : -e t j ≤ |e t j| := neg_le_abs _
        have hζη : 0 < ζ * η := mul_pos hζ.pos hη
        rw [abs_of_neg hd_neg]; change -d ≤ 0; nlinarith
  · obtain ⟨j, hjTrue⟩ := trueParents_nonempty_of_notMem hG hi
    refine Or.inl ⟨j, hjTrue, fun himp ↦ ?_⟩
    have hle := perturbedErrorVecField_le_of_mem_trueParents hη (e t)
      (abs_dart_le_inputSupNorm hu ht) hi hjTrue
    rw [upperRightDini_abs_eq_of_pos hcoord hpos, EReal.coe_le_coe_iff]
    have hei : |e t i| = e t i := abs_of_pos hpos
    have hej : e t j ≤ |e t j| := le_abs_self _
    change d ≤ -((η - 1) * |e t i|); nlinarith

/-- **Lemma 11 (`\label{le:trajectory}`, Eq. (46) `\label{eq:forns}`)**: for every non-source
node `i ∉ S` along a solution to Eq. (34) with nonnegative state `0 ≤ x t k` across all nodes
(including at `e_i(t) = 0`), either there exists a true parent `j ∈ trueParents G w S i` with
gain `η`, or a current parent `j ∈ curParents G (wPert t) S (x t) i` with gain `ζ * η`, such that
`|e_i(t)| ≥ λ_{ij} |e_j(t)| + η ‖u‖_∞ → D^+ |e_i(t)| ≤ -(η - 1) |e_i(t)|`. -/
theorem lemma11_trajectory_implication [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : V → V → ℝ} {S : Set V} [DecidablePred (· ∈ S)] (hG : IsDBMCGraph G w S)
    {ζ : ℝ} (hζ : IsNonParentGainRatio G w S ζ) {wPert : ℝ → V → V → ℝ}
    {η : ℝ} (hη : 0 < η) {x : ℝ → V → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hx : HasDerivWithinAt x (perturbedDbmcVecField G (wPert t) S η (x t)) (Set.Ici 0) t)
    (hx_nonneg : ∀ k : V, 0 ≤ x t k)
    {uFull : ℝ → G.Dart → ℝ} (hu : SupNormBoundedInput uFull)
    (hu_eq : uFull t = edgeWeightDeviation G w (wPert t))
    {i : V} (hi : i ∉ S) :
    (∃ j ∈ trueParents G w S i,
      η * |errorVec G w S (x t) j| + η * inputSupNorm uFull ≤ |errorVec G w S (x t) i| →
      Real.upperRightDini (fun s ↦ |errorVec G w S (x s) i|) t ≤
        ((-((η - 1) * |errorVec G w S (x t) i|) : ℝ) : EReal)) ∨
    (∃ j ∈ curParents G (wPert t) S (x t) i,
      (ζ * η) * |errorVec G w S (x t) j| + η * inputSupNorm uFull ≤ |errorVec G w S (x t) i| →
      Real.upperRightDini (fun s ↦ |errorVec G w S (x s) i|) t ≤
        ((-((η - 1) * |errorVec G w S (x t) i|) : ℝ) : EReal)) := by
  have he_deriv : HasDerivWithinAt (fun s ↦ errorVec G w S (x s))
      (perturbedErrorVecField G w S η (errorVec G w S (x t)) (uFull t)) (Set.Ioi t) t := by
    have h1 := hasDerivWithinAt_errorVec_of_perturbedDbmc G w wPert S η hx
    rw [← hu_eq] at h1
    exact h1.mono (fun _ (hs : t < _) ↦ ht.trans hs.le)
  have hsum : (fun k ↦ sourceDist G w S k + errorVec G w S (x t) k) = x t := by
    ext k; simp [errorVec_apply]
  have hcore := abs_error_trajectory_implication_of_hasDerivWithinAt_Ioi hG hζ hη ht hu he_deriv
    (fun k ↦ by simpa [errorVec_apply] using hx_nonneg k) hi
  rwa [hsum, hu_eq, curParents_deviatedWeight_edgeWeightDeviation] at hcore

/-- Complete **Lemma 11 (`\label{le:trajectory}`, Eqs. (45)–(46) `\label{eq:fors}`)**: combining
source-node error vanishing `|e_i(t)| = 0` (`i ∈ S`) and the
non-source trajectory implication (`i ∉ S`) for all `t ≥ 0`. -/
theorem lemma11_trajectory [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : V → V → ℝ} {S : Set V} [DecidablePred (· ∈ S)] (hG : IsDBMCGraph G w S)
    {ζ : ℝ} (hζ : IsNonParentGainRatio G w S ζ) {wPert : ℝ → V → V → ℝ}
    {η : ℝ} (hη : 0 < η) {x : ℝ → V → ℝ}
    (hx : ∀ s ≥ 0, HasDerivWithinAt x (perturbedDbmcVecField G (wPert s) S η (x s)) (Set.Ici 0) s)
    (hxS : ∀ i ∈ S, x 0 i = 0) (hx_nonneg : ∀ t ≥ 0, ∀ k : V, 0 ≤ x t k)
    {uFull : ℝ → G.Dart → ℝ} (hu : SupNormBoundedInput uFull)
    (hu_eq : ∀ t ≥ 0, uFull t = edgeWeightDeviation G w (wPert t))
    {t : ℝ} (ht : 0 ≤ t) :
    (∀ i ∈ S, |errorVec G w S (x t) i| = 0) ∧
    (∀ i ∉ S,
      (∃ j ∈ trueParents G w S i,
        η * |errorVec G w S (x t) j| + η * inputSupNorm uFull ≤ |errorVec G w S (x t) i| →
        Real.upperRightDini (fun s ↦ |errorVec G w S (x s) i|) t ≤
          ((-((η - 1) * |errorVec G w S (x t) i|) : ℝ) : EReal)) ∨
      (∃ j ∈ curParents G (wPert t) S (x t) i,
        (ζ * η) * |errorVec G w S (x t) j| + η * inputSupNorm uFull ≤ |errorVec G w S (x t) i| →
        Real.upperRightDini (fun s ↦ |errorVec G w S (x s) i|) t ≤
          ((-((η - 1) * |errorVec G w S (x t) i|) : ℝ) : EReal))) :=
  ⟨fun i hi ↦ source_abs_errorVec_eq_zero hG hx hi (hxS i hi) ht,
   fun _ hi ↦ lemma11_trajectory_implication hG hζ hη ht (hx t ht) (hx_nonneg t ht) hu
     (hu_eq t ht) hi⟩

/-- Carathéodory almost-everywhere version of Eq. (46) for solutions to
`perturbedErrorVecField G w S η` driven by `uFull : ℝ → G.Dart → ℝ`. -/
theorem lemma11_trajectory_implication_of_isCaratheodorySol [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {w : V → V → ℝ} {S : Set V} [DecidablePred (· ∈ S)]
    (hG : IsDBMCGraph G w S) {ζ : ℝ} (hζ : IsNonParentGainRatio G w S ζ)
    {η : ℝ} (hη : 0 < η) {uFull : ℝ → G.Dart → ℝ} (hu : SupNormBoundedInput uFull)
    {e₀ : V → ℝ} {e : ℝ → V → ℝ}
    (he : IsCaratheodorySol (perturbedErrorVecField G w S η) uFull e₀ e)
    (he_nonneg : ∀ t ≥ 0, ∀ k : V, 0 ≤ sourceDist G w S k + e t k)
    {i : V} (hi : i ∉ S) {T : ℝ} (hT : 0 ≤ T) :
    ∀ᵐ t ∂MeasureTheory.volume, t ∈ Set.Ioo 0 T →
      (∃ j ∈ trueParents G w S i,
        η * |e t j| + η * inputSupNorm uFull ≤ |e t i| →
        Real.upperRightDini (fun s ↦ |e s i|) t ≤
          ((-((η - 1) * |e t i|) : ℝ) : EReal)) ∨
      (∃ j ∈ curParents G (deviatedWeight G w (uFull t)) S
          (fun k ↦ sourceDist G w S k + e t k) i,
        (ζ * η) * |e t j| + η * inputSupNorm uFull ≤ |e t i| →
        Real.upperRightDini (fun s ↦ |e s i|) t ≤
          ((-((η - 1) * |e t i|) : ℝ) : EReal)) := by
  filter_upwards [he.ae_hasDerivAt hT] with t ht ht_mem
  exact abs_error_trajectory_implication_of_hasDerivWithinAt_Ioi hG hζ hη ht_mem.1.le hu
    (ht ht_mem).hasDerivWithinAt (he_nonneg t ht_mem.1.le) hi

end NodewiseErrorTrajectories

section GainMatrixAndOperators

variable {V : Type*}

/-- Verbatim gain matrix from compiled Eq. (47), which swaps `ζ * η`
(`j ∈ trueParents`) and `η` (`j ∉ trueParents`). -/
noncomputable def rawGainMatrix (G : SimpleGraph V) (w : V → V → ℝ) (S : Set V)
    [DecidablePred (· ∈ S)] (ζ η : ℝ) (i j : V) : ℝ :=
  let _ : Decidable (j ∈ trueParents G w S i) := Classical.propDecidable _
  if i ∈ S then 0.5 / η ^ (effectiveDiameter G w S - 1)
  else if j ∈ trueParents G w S i then ζ * η
  else η

/-- Repaired gain matrix $\Gamma = (\bar{\lambda}_{ij})$ from Eq. (47):
`0.5 / η ^ (effectiveDiameter G w S - 1)` for `i ∈ S`, `η` for `i ∉ S` and `j ∈ trueParents`, and
`ζ * η` for `i ∉ S` and `j ∉ trueParents`. -/
noncomputable def gainMatrix (G : SimpleGraph V) (w : V → V → ℝ) (S : Set V)
    [DecidablePred (· ∈ S)] (ζ η : ℝ) (i j : V) : ℝ :=
  let _ : Decidable (j ∈ trueParents G w S i) := Classical.propDecidable _
  if i ∈ S then 0.5 / η ^ (effectiveDiameter G w S - 1)
  else if j ∈ trueParents G w S i then η
  else ζ * η

lemma gainMatrix_of_mem_sources (G : SimpleGraph V) (w : V → V → ℝ) (S : Set V)
    [DecidablePred (· ∈ S)] (ζ η : ℝ) {i : V} (hi : i ∈ S) (j : V) :
    gainMatrix G w S ζ η i j = 0.5 / η ^ (effectiveDiameter G w S - 1) := by
  simp [gainMatrix, hi]

lemma gainMatrix_of_notMem_of_mem_trueParents (G : SimpleGraph V) (w : V → V → ℝ) (S : Set V)
    [DecidablePred (· ∈ S)] (ζ η : ℝ) {i j : V} (hi : i ∉ S) (hj : j ∈ trueParents G w S i) :
    gainMatrix G w S ζ η i j = η := by
  classical
  simp [gainMatrix, hi, hj]

lemma gainMatrix_of_notMem_of_notMem_trueParents (G : SimpleGraph V) (w : V → V → ℝ) (S : Set V)
    [DecidablePred (· ∈ S)] (ζ η : ℝ) {i j : V} (hi : i ∉ S) (hj : j ∉ trueParents G w S i) :
    gainMatrix G w S ζ η i j = ζ * η := by
  classical
  simp [gainMatrix, hi, hj]

theorem gainMatrix_pos (G : SimpleGraph V) (w : V → V → ℝ) (S : Set V)
    [DecidablePred (· ∈ S)] {ζ η : ℝ} (hζ : 0 < ζ) (hη : 0 < η) (i j : V) :
    0 < gainMatrix G w S ζ η i j := by
  classical
  dsimp [gainMatrix]; split_ifs <;> positivity

theorem gainMatrix_le_eta {G : SimpleGraph V} {w : V → V → ℝ} {S : Set V}
    [DecidablePred (· ∈ S)] {ζ : ℝ} (hζ : IsNonParentGainRatio G w S ζ)
    {η : ℝ} (hη : 1 ≤ η) (i j : V) :
    gainMatrix G w S ζ η i j ≤ η := by
  classical
  dsimp [gainMatrix]; split_ifs
  · have hpow : (1 : ℝ) ≤ η ^ (effectiveDiameter G w S - 1) := one_le_pow₀ hη
    have hdiv : (0.5 : ℝ) / η ^ (effectiveDiameter G w S - 1) ≤ 0.5 / 1 :=
      div_le_div_of_nonneg_left (by norm_num) zero_lt_one hpow
    linarith
  · exact le_rfl
  · nlinarith [hζ.lt_one]

/-- Repaired adjacency matrix $A_\Gamma$ of the gain matrix $\Gamma$ (Eq. (48),
correcting the misprint $a_{ij} = 0$ otherwise to $a_{ij} = 1$). -/
noncomputable def gainAdjacencyMatrix (G : SimpleGraph V) (w : V → V → ℝ) (S : Set V)
    [DecidablePred (· ∈ S)] (ζ η : ℝ) (i j : V) : ℝ :=
  if gainMatrix G w S ζ η i j = 0 then 0 else 1

/-- Irreducibility entry positivity (line 818): when `0 < ζ` and `0 < η`, every entry of
`gainAdjacencyMatrix` equals `1`. -/
theorem gainAdjacencyMatrix_eq_one (G : SimpleGraph V) (w : V → V → ℝ) (S : Set V)
    [DecidablePred (· ∈ S)] {ζ η : ℝ} (hζ : 0 < ζ) (hη : 0 < η) (i j : V) :
    gainAdjacencyMatrix G w S ζ η i j = 1 := by
  simp [gainAdjacencyMatrix, (gainMatrix_pos G w S hζ hη i j).ne']

/-- **Repaired Eq. (49)**: nodewise small-gain implication using `gainMatrix`
and $\max_{k \in V} \bar{\lambda}_{ik} |e_k(t)|$ (correcting the trailing index `V_1(e_1(t))` to
`V_n(e_n(t))`), holding unconditionally for every `i : V` including at `e_i(t) = 0`. -/
theorem eq_tra_repaired [Fintype V] [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : V → V → ℝ} {S : Set V} [DecidablePred (· ∈ S)] (hG : IsDBMCGraph G w S)
    {ζ : ℝ} (hζ : IsNonParentGainRatio G w S ζ) {wPert : ℝ → V → V → ℝ}
    {η : ℝ} (hη : 0 < η) {x : ℝ → V → ℝ}
    (hx : ∀ s ≥ 0, HasDerivWithinAt x (perturbedDbmcVecField G (wPert s) S η (x s)) (Set.Ici 0) s)
    (hxS : ∀ k ∈ S, x 0 k = 0) {t : ℝ} (ht : 0 ≤ t) (hx_nonneg : ∀ k : V, 0 ≤ x t k)
    {uFull : ℝ → G.Dart → ℝ} (hu : SupNormBoundedInput uFull)
    (hu_eq : uFull t = edgeWeightDeviation G w (wPert t)) (i : V)
    (himp : Finset.univ.sup' Finset.univ_nonempty
      (fun k : V ↦ gainMatrix G w S ζ η i k * |errorVec G w S (x t) k|) +
      η * inputSupNorm uFull ≤ |errorVec G w S (x t) i|) :
    Real.upperRightDini (fun s ↦ |errorVec G w S (x s) i|) t ≤
      ((-((η - 1) * |errorVec G w S (x t) i|) : ℝ) : EReal) := by
  by_cases hiS : i ∈ S
  · have hzero : ∀ s ≥ 0, |errorVec G w S (x s) i| = 0 :=
      fun s hs ↦ source_abs_errorVec_eq_zero hG hx hiS (hxS i hiS) hs
    have hd : HasDerivWithinAt (fun s ↦ |errorVec G w S (x s) i|) 0 (Set.Ioi t) t := by
      have hcongr : (fun s ↦ |errorVec G w S (x s) i|) =ᶠ[nhdsWithin t (Set.Ioi t)] fun _ ↦ 0 := by
        filter_upwards [self_mem_nhdsWithin] with s (hts : t < s); exact hzero s (ht.trans hts.le)
      exact (hasDerivWithinAt_const t (Set.Ioi t) (0 : ℝ)).congr_of_eventuallyEq hcongr (hzero t ht)
    rw [(Real.hasDerivWithinAt_Ioi_iff_dini.mp hd).1, hzero t ht]; norm_num
  · rcases lemma11_trajectory_implication hG hζ hη ht (hx t ht) hx_nonneg hu hu_eq hiS with
      ⟨j, hjTrue, hbound⟩ | ⟨j, _, hbound⟩
    · apply hbound
      have hsup := Finset.le_sup'
        (f := fun k : V ↦ gainMatrix G w S ζ η i k * |errorVec G w S (x t) k|)
        (Finset.mem_univ j)
      rw [gainMatrix_of_notMem_of_mem_trueParents G w S ζ η hiS hjTrue] at hsup; linarith
    · apply hbound
      have hsup := Finset.le_sup'
        (f := fun k : V ↦ gainMatrix G w S ζ η i k * |errorVec G w S (x t) k|)
        (Finset.mem_univ j)
      by_cases hjTrue : j ∈ trueParents G w S i
      · rw [gainMatrix_of_notMem_of_mem_trueParents G w S ζ η hiS hjTrue] at hsup
        have hzeta_le : (ζ * η) * |errorVec G w S (x t) j| ≤ η * |errorVec G w S (x t) j| :=
          mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hη.le hζ.lt_one.le) (abs_nonneg _)
        linarith
      · rw [gainMatrix_of_notMem_of_notMem_trueParents G w S ζ η hiS hjTrue] at hsup; linarith

/-- Carathéodory almost-everywhere version of Eq. (49) for solutions to
`perturbedErrorVecField G w S η` driven by `uFull : ℝ → G.Dart → ℝ`. -/
theorem eq_tra_repaired_of_isCaratheodorySol [Fintype V] [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {w : V → V → ℝ} {S : Set V} [DecidablePred (· ∈ S)]
    (hG : IsDBMCGraph G w S) {ζ : ℝ} (hζ : IsNonParentGainRatio G w S ζ)
    {η : ℝ} (hη : 0 < η) {uFull : ℝ → G.Dart → ℝ} (hu : SupNormBoundedInput uFull)
    {e₀ : V → ℝ} {e : ℝ → V → ℝ}
    (he : IsCaratheodorySol (perturbedErrorVecField G w S η) uFull e₀ e)
    (heS : ∀ k ∈ S, e₀ k = 0)
    (he_nonneg : ∀ t ≥ 0, ∀ k : V, 0 ≤ sourceDist G w S k + e t k)
    (i : V) {T : ℝ} (hT : 0 ≤ T) :
    ∀ᵐ t ∂MeasureTheory.volume, t ∈ Set.Ioo 0 T →
      Finset.univ.sup' Finset.univ_nonempty
        (fun k : V ↦ gainMatrix G w S ζ η i k * |e t k|) + η * inputSupNorm uFull ≤ |e t i| →
      Real.upperRightDini (fun s ↦ |e s i|) t ≤ ((-((η - 1) * |e t i|) : ℝ) : EReal) := by
  by_cases hiS : i ∈ S
  · refine Filter.Eventually.of_forall fun t ht_mem _ ↦ ?_
    have hzero : ∀ s ≥ 0, |e s i| = 0 :=
      fun s hs ↦ source_abs_error_eq_zero_of_isCaratheodorySol G w S η he hiS (heS i hiS) hs
    have hd : HasDerivWithinAt (fun s ↦ |e s i|) 0 (Set.Ioi t) t := by
      have hcongr : (fun s ↦ |e s i|) =ᶠ[nhdsWithin t (Set.Ioi t)] fun _ ↦ 0 := by
        filter_upwards [self_mem_nhdsWithin] with s (hts : t < s)
        exact hzero s (ht_mem.1.le.trans hts.le)
      exact (hasDerivWithinAt_const t (Set.Ioi t) (0 : ℝ)).congr_of_eventuallyEq hcongr
        (hzero t ht_mem.1.le)
    rw [(Real.hasDerivWithinAt_Ioi_iff_dini.mp hd).1, hzero t ht_mem.1.le]; norm_num
  · filter_upwards [lemma11_trajectory_implication_of_isCaratheodorySol hG hζ hη hu he
      he_nonneg hiS hT] with t ht ht_mem himp
    rcases ht ht_mem with ⟨j, hjTrue, hbound⟩ | ⟨j, _, hbound⟩
    · apply hbound
      have hsup := Finset.le_sup'
        (f := fun k : V ↦ gainMatrix G w S ζ η i k * |e t k|) (Finset.mem_univ j)
      rw [gainMatrix_of_notMem_of_mem_trueParents G w S ζ η hiS hjTrue] at hsup; linarith
    · apply hbound
      have hsup := Finset.le_sup'
        (f := fun k : V ↦ gainMatrix G w S ζ η i k * |e t k|) (Finset.mem_univ j)
      by_cases hjTrue : j ∈ trueParents G w S i
      · rw [gainMatrix_of_notMem_of_mem_trueParents G w S ζ η hiS hjTrue] at hsup
        have hzeta_le : (ζ * η) * |e t j| ≤ η * |e t j| :=
          mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hη.le hζ.lt_one.le) (abs_nonneg _)
        linarith
      · rw [gainMatrix_of_notMem_of_notMem_trueParents G w S ζ η hiS hjTrue] at hsup; linarith

/-- Gain-matrix induced max-plus operator $\Gamma_{\bigoplus} : \mathbb{R}^V \to \mathbb{R}^V$
(Eq. (50)). -/
noncomputable def gainMaxPlusOp [Fintype V] [Nonempty V] (G : SimpleGraph V) (w : V → V → ℝ)
    (S : Set V) [DecidablePred (· ∈ S)] (ζ η : ℝ) (s : V → ℝ) (i : V) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun k : V ↦ gainMatrix G w S ζ η i k * s k)

lemma gainMaxPlusOp_def [Fintype V] [Nonempty V] (G : SimpleGraph V) (w : V → V → ℝ)
    (S : Set V) [DecidablePred (· ∈ S)] (ζ η : ℝ) (s : V → ℝ) (i : V) :
    gainMaxPlusOp G w S ζ η s i =
      Finset.univ.sup' Finset.univ_nonempty (fun k : V ↦ gainMatrix G w S ζ η i k * s k) := by
  rfl

lemma le_gainMaxPlusOp [Fintype V] [Nonempty V] (G : SimpleGraph V) (w : V → V → ℝ)
    (S : Set V) [DecidablePred (· ∈ S)] (ζ η : ℝ) (s : V → ℝ) (i k : V) :
    gainMatrix G w S ζ η i k * s k ≤ gainMaxPlusOp G w S ζ η s i :=
  Finset.le_sup' (f := fun j : V ↦ gainMatrix G w S ζ η i j * s j) (Finset.mem_univ k)

/-- Diagonal scaling operator $D : \mathbb{R}^V \to \mathbb{R}^V$ with factor `d`
(Eq. (51)). -/
def diagScaleOp (d : ℝ) (s : V → ℝ) (i : V) : ℝ := d * s i

@[grind =]
lemma diagScaleOp_apply (d : ℝ) (s : V → ℝ) (i : V) : diagScaleOp d s i = d * s i := by rfl

end GainMatrixAndOperators

section SmallGainCycleCondition

variable {V : Type*}

private def path4Graph : SimpleGraph (Fin 4) where
  Adj i j :=
    (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨
    (i = 2 ∧ j = 1) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2)
  symm := ⟨fun _ _ h ↦ by rcases h with h | h | h | h | h | h <;> tauto⟩
  loopless := ⟨fun i h ↦ by fin_cases i <;> simp at h⟩

private instance instDecidableRelPath4GraphAdj : DecidableRel path4Graph.Adj := fun i j ↦
  inferInstanceAs (Decidable
    ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨
     (i = 2 ∧ j = 1) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2)))

private lemma isDBMCGraph_path4 : IsDBMCGraph path4Graph (fun _ _ ↦ 1) {0} := by
  rw [isDBMCGraph_iff]
  refine ⟨inferInstance, ⟨fun i j ↦ ?_⟩, ⟨fun _ _ _ ↦ zero_lt_one, fun _ _ ↦ rfl⟩,
    ⟨0, rfl⟩, fun h ↦ by have : (1 : Fin 4) ∈ ({0} : Set (Fin 4)) := h ▸ trivial; simp at this⟩
  have h0 : ∀ v : Fin 4, path4Graph.Reachable v 0 := fun v ↦ by
    fin_cases v
    · exact Reachable.refl 0
    · exact Adj.reachable (by simp [path4Graph])
    · exact (Adj.reachable (by simp [path4Graph] : path4Graph.Adj 2 1)).trans
        (Adj.reachable (by simp [path4Graph] : path4Graph.Adj 1 0))
    · exact (Adj.reachable (by simp [path4Graph] : path4Graph.Adj 3 2)).trans
        ((Adj.reachable (by simp [path4Graph] : path4Graph.Adj 2 1)).trans
          (Adj.reachable (by simp [path4Graph] : path4Graph.Adj 1 0)))
  exact (h0 i).trans (h0 j).symm

private lemma sourceDist_path4 : sourceDist path4Graph (fun _ _ ↦ 1) {0} = ![0, 1, 2, 3] := by
  refine (eq_sourceDist_of_bellman isDBMCGraph_path4 (fun i hi ↦ by simp at hi; simp [hi])
    fun i hi ↦ ?_).symm
  fin_cases i
  · exact absurd rfl hi
  · refine ⟨fun j h ↦ by fin_cases j <;> simp [path4Graph] at h ⊢, 0, by simp [path4Graph], by simp⟩
  · refine ⟨fun j h ↦ by fin_cases j <;> simp [path4Graph] at h ⊢ <;> norm_num,
      1, by simp [path4Graph], by simp; norm_num⟩
  · refine ⟨fun j h ↦ by fin_cases j <;> simp [path4Graph] at h ⊢; norm_num,
      2, by simp [path4Graph], by simp; norm_num⟩

private lemma effectiveDiameter_path4 :
    effectiveDiameter path4Graph (fun _ _ ↦ 1) {0} = 4 := by
  refine le_antisymm (by simpa using effectiveDiameter_le_card isDBMCGraph_path4) ?_
  have hchain : IsTrueParentChain path4Graph (fun _ _ ↦ 1) {0} [3, 2, 1, 0] := by
    rw [isTrueParentChain_iff]
    refine ⟨by simp, ?_⟩
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true, mem_trueParents_iff]
    refine ⟨⟨by simp, by simp [path4Graph], by simp [sourceDist_path4]; norm_num⟩,
      ⟨by simp, by simp [path4Graph], by simp [sourceDist_path4]; norm_num⟩,
      ⟨by simp, by simp [path4Graph], by simp [sourceDist_path4]⟩⟩
  exact hchain.length_le_effectiveDiameter isDBMCGraph_path4

private lemma isNonParentGainRatio_path4 :
    IsNonParentGainRatio path4Graph (fun _ _ ↦ 1) {0} (1 / 2) := by
  rw [isNonParentGainRatio_iff]
  refine ⟨by norm_num, by norm_num, fun i l hadj hnot ↦ ?_⟩
  rw [mem_trueParents_iff, sourceDist_path4] at hnot
  rw [sourceDist_path4]
  dsimp [path4Graph] at hadj
  rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp_all [path4Graph]
  all_goals try norm_num at hnot
  all_goals norm_num

/-- **Counterexample to Lemma 12 (`\label{le:D}`, line 840)**:
Even after repairing Eq. (47), the hypothesis `1 < η < 1 / ζ` in Lemma 12
is insufficient because cycles mixing true-parent and non-parent edges can have gain product `≥ 1`.
On the unit-weight 4-vertex path `0 - 1 - 2 - 3` (`S = {0}`, `effectiveDiameter = 4`,
`ζ = 1 / 2`, `η = 9 / 5`), the strictly positive vector `s = ![1 / 100, 1 / 100, 1, 3 / 2]`
satisfies `s i ≤ diagScaleOp d (gainMaxPlusOp ... s) i` for every `d > 1` and `i : Fin 4` (via
the 2-cycle `2 ↔ 3` of gain `(9 / 10) * (9 / 5) = 81 / 50 > 1`). -/
theorem lemma12_le_D_counterexample :
    ∃ (G : SimpleGraph (Fin 4)) (w : Fin 4 → Fin 4 → ℝ) (S : Set (Fin 4))
      (_ : DecidablePred (· ∈ S)) (ζ η : ℝ) (s : Fin 4 → ℝ),
      IsDBMCGraph G w S ∧ IsNonParentGainRatio G w S ζ ∧
      1 < η ∧ η < 1 / ζ ∧ (∀ i : Fin 4, 0 < s i) ∧
      ∀ d : ℝ, 1 < d → ∀ i : Fin 4, s i ≤ diagScaleOp d (gainMaxPlusOp G w S ζ η s) i := by
  classical
  let s : Fin 4 → ℝ := ![1 / 100, 1 / 100, 1, 3 / 2]
  have hgmp : ∀ i : Fin 4,
      s i ≤ gainMaxPlusOp path4Graph (fun _ _ ↦ 1) {0} (1 / 2) (9 / 5) s i := by
    intro i; fin_cases i
    · refine le_trans ?_ (le_gainMaxPlusOp path4Graph (fun _ _ ↦ 1) {0} (1 / 2) (9 / 5) s 0 3)
      rw [gainMatrix_of_mem_sources _ _ _ _ _ (by simp) 3, effectiveDiameter_path4]
      simp [s]; norm_num
    · refine le_trans ?_ (le_gainMaxPlusOp path4Graph (fun _ _ ↦ 1) {0} (1 / 2) (9 / 5) s 1 3)
      rw [gainMatrix_of_notMem_of_notMem_trueParents _ _ _ _ _ (by simp)
        (by simp [mem_trueParents_iff, path4Graph])]; simp [s]; norm_num
    · refine le_trans ?_ (le_gainMaxPlusOp path4Graph (fun _ _ ↦ 1) {0} (1 / 2) (9 / 5) s 2 3)
      rw [gainMatrix_of_notMem_of_notMem_trueParents _ _ _ _ _ (by simp)
        (by rw [mem_trueParents_iff, sourceDist_path4]; simp; norm_num)]; simp [s]; norm_num
    · refine le_trans ?_ (le_gainMaxPlusOp path4Graph (fun _ _ ↦ 1) {0} (1 / 2) (9 / 5) s 3 2)
      rw [gainMatrix_of_notMem_of_mem_trueParents _ _ _ _ _ (by simp)
        ((mem_trueParents_iff _ _ _ _ _).mpr
          ⟨by simp, by simp [path4Graph], by rw [sourceDist_path4]; simp; norm_num⟩)]
      simp [s]; norm_num
  have hs_pos : ∀ i : Fin 4, 0 < s i := fun i ↦ by fin_cases i <;> simp [s]
  refine ⟨path4Graph, fun _ _ ↦ 1, {0}, inferInstance, 1 / 2, 9 / 5, s,
    isDBMCGraph_path4, isNonParentGainRatio_path4, by norm_num, by norm_num, hs_pos,
    fun d hd i ↦ ?_⟩
  rw [diagScaleOp_apply]; have hsi := (hs_pos i).le; nlinarith [hgmp i]

/-- Cyclic successor index `(k + 1) mod r` on `Fin r` for `0 < r`. -/
def cycleNext {r : ℕ} (hr : 0 < r) (k : Fin r) : Fin r := ⟨(k.1 + 1) % r, Nat.mod_lt _ hr⟩

private lemma cycleNext_bijective {r : ℕ} (hr : 0 < r) : Function.Bijective (cycleNext hr) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun a b h ↦ ?_, rfl⟩
  have hmod : (a.1 + 1) % r = (b.1 + 1) % r := congrArg Fin.val h
  rcases eq_or_lt_of_le (show a.1 + 1 ≤ r by omega) with ha | ha <;>
    rcases eq_or_lt_of_le (show b.1 + 1 ≤ r by omega) with hb | hb
  · ext; omega
  · rw [ha, Nat.mod_self, Nat.mod_eq_of_lt hb] at hmod; omega
  · rw [hb, Nat.mod_self, Nat.mod_eq_of_lt ha] at hmod; omega
  · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hmod; ext; omega

private lemma prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx]
    exact mul_le_mul (hfg x (Finset.mem_insert_self x s))
      (ih (fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))
      (le_trans (h0 x (Finset.mem_insert_self x s)) (hfg x (Finset.mem_insert_self x s)))

private lemma prod_le_one_of_nonneg {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  simpa using prod_le_prod_of_nonneg s (g := fun _ ↦ 1) h0 h1

private lemma prod_zpow_eq_zpow_sum {ι : Type*} (s : Finset ι) {a : ℝ} (ha : a ≠ 0) (f : ι → ℤ) :
    ∏ i ∈ s, a ^ f i = a ^ ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih => rw [Finset.prod_insert hx, ih, Finset.sum_insert hx, zpow_add₀ ha]

private noncomputable def cycleStepFactor (G : SimpleGraph V) (w : V → V → ℝ) (S : Set V)
    [DecidablePred (· ∈ S)] (ζ η : ℝ) (u v : V) : ℝ :=
  let _ : Decidable (v ∈ trueParents G w S u) := Classical.propDecidable _
  if u ∈ S then 1 / 2 else if v ∈ trueParents G w S u then 1
  else ζ * η ^ (effectiveDiameter G w S - 1)

private lemma gainMatrix_le_cycleStepFactor_mul_zpow {G : SimpleGraph V} {w : V → V → ℝ}
    {S : Set V} [DecidablePred (· ∈ S)] (hG : IsDBMCGraph G w S)
    {ζ : ℝ} (hζ : IsNonParentGainRatio G w S ζ) {η : ℝ} (hη : 1 < η) (u v : V) :
    gainMatrix G w S ζ η u v ≤
      cycleStepFactor G w S ζ η u v *
        η ^ ((maxShortestPathHops G w S u : ℤ) - (maxShortestPathHops G w S v : ℤ)) := by
  classical
  have hη_pos : 0 < η := zero_lt_one.trans hη
  set D : ℕ := effectiveDiameter G w S
  have hD : 2 ≤ D := two_le_effectiveDiameter hG
  by_cases hu : u ∈ S
  · rw [gainMatrix_of_mem_sources G w S ζ η hu v]
    have hsf : cycleStepFactor G w S ζ η u v = 1 / 2 := by simp [cycleStepFactor, hu]
    have hu0 : (maxShortestPathHops G w S u : ℤ) = 0 := by
      exact_mod_cast (maxShortestPathHops_eq_zero_iff hG u).mpr hu
    have hv_lt : maxShortestPathHops G w S v < D := maxShortestPathHops_lt_effectiveDiameter hG v
    have hzpow : η ^ (-(D - 1 : ℕ) : ℤ) ≤
        η ^ ((maxShortestPathHops G w S u : ℤ) - (maxShortestPathHops G w S v : ℤ)) :=
      zpow_le_zpow_right₀ hη.le (by omega)
    rw [zpow_neg, zpow_natCast, inv_eq_one_div] at hzpow; rw [hsf]
    calc (0.5 : ℝ) / η ^ (D - 1) = (1 / 2) * (1 / η ^ (D - 1)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hzpow (by norm_num)
  · by_cases hv : v ∈ trueParents G w S u
    · rw [gainMatrix_of_notMem_of_mem_trueParents G w S ζ η hu hv]
      have hsf : cycleStepFactor G w S ζ η u v = 1 := by simp [cycleStepFactor, hu, hv]
      have hlt := maxShortestPathHops_lt_of_mem_trueParents hG hv
      rw [hsf, one_mul]
      simpa using zpow_le_zpow_right₀ hη.le
        (show (1 : ℤ) ≤ (maxShortestPathHops G w S u : ℤ) - (maxShortestPathHops G w S v : ℤ) by
          omega)
    · rw [gainMatrix_of_notMem_of_notMem_trueParents G w S ζ η hu hv]
      have hsf : cycleStepFactor G w S ζ η u v = ζ * η ^ (D - 1) := by
        simp [cycleStepFactor, hu, hv, D]
      have hu_pos := maxShortestPathHops_pos_of_notMem hG hu
      have hv_lt : maxShortestPathHops G w S v < D := maxShortestPathHops_lt_effectiveDiameter hG v
      have hexp : (1 : ℤ) ≤ ((D - 1 : ℕ) : ℤ) +
          ((maxShortestPathHops G w S u : ℤ) - (maxShortestPathHops G w S v : ℤ)) := by omega
      have hzpow : η ≤ η ^ (((D - 1 : ℕ) : ℤ) +
          ((maxShortestPathHops G w S u : ℤ) - (maxShortestPathHops G w S v : ℤ))) := by
        simpa using zpow_le_zpow_right₀ hη.le hexp
      rw [zpow_add₀ hη_pos.ne', zpow_natCast] at hzpow; rw [hsf]
      calc ζ * η ≤ ζ * (η ^ (D - 1) *
            η ^ ((maxShortestPathHops G w S u : ℤ) - (maxShortestPathHops G w S v : ℤ))) :=
          mul_le_mul_of_nonneg_left hzpow hζ.pos.le
        _ = _ := by ring

/-- **Cyclic gain-product bound**: around any closed cycle `c : Fin r → V` (`1 ≤ r`), the product
of `gainMatrix` entries is at most `max (1 / 2) (ζ * η ^ (effectiveDiameter G w S - 1)) < 1`
whenever `1 < η` and `ζ * η ^ (effectiveDiameter G w S - 1) < 1`. -/
theorem finCycle_gainMatrix_prod_le {G : SimpleGraph V} {w : V → V → ℝ}
    {S : Set V} [DecidablePred (· ∈ S)] (hG : IsDBMCGraph G w S)
    {ζ : ℝ} (hζ : IsNonParentGainRatio G w S ζ) {η : ℝ} (hη : 1 < η)
    (hsg : ζ * η ^ (effectiveDiameter G w S - 1) < 1)
    {r : ℕ} (hr : 1 ≤ r) (c : Fin r → V) :
    ∏ k : Fin r, gainMatrix G w S ζ η (c k) (c (cycleNext (Nat.pos_of_ne_zero (by omega)) k)) ≤
      max (1 / 2) (ζ * η ^ (effectiveDiameter G w S - 1)) := by
  classical
  have hr_pos : 0 < r := Nat.pos_of_ne_zero (by omega)
  have hη_pos : 0 < η := zero_lt_one.trans hη
  have hζ_pos : 0 < ζ := hζ.pos
  let next := cycleNext hr_pos
  let ρ : ℝ := max (1 / 2) (ζ * η ^ (effectiveDiameter G w S - 1))
  change ∏ k : Fin r, gainMatrix G w S ζ η (c k) (c (next k)) ≤ ρ
  have hsf_pos : ∀ k : Fin r, 0 < cycleStepFactor G w S ζ η (c k) (c (next k)) := fun k ↦ by
    dsimp [cycleStepFactor]; split_ifs <;> positivity
  have hsf_le_one : ∀ k : Fin r, cycleStepFactor G w S ζ η (c k) (c (next k)) ≤ 1 := fun k ↦ by
    dsimp [cycleStepFactor]
    split_ifs
    · norm_num
    · exact le_rfl
    · exact hsg.le
  have hexists_le_ρ : ∃ k₀ : Fin r, cycleStepFactor G w S ζ η (c k₀) (c (next k₀)) ≤ ρ := by
    by_contra hall; push Not at hall
    have hall_tp : ∀ k : Fin r, c (next k) ∈ trueParents G w S (c k) := fun k ↦ by
      have hk := hall k; dsimp [cycleStepFactor] at hk
      split_ifs at hk with h1 h2
      · linarith [le_max_left (1 / 2 : ℝ) (ζ * η ^ (effectiveDiameter G w S - 1))]
      · exact h2
      · linarith [le_max_right (1 / 2 : ℝ) (ζ * η ^ (effectiveDiameter G w S - 1))]
    have hsum_lt : ∑ k : Fin r, maxShortestPathHops G w S (c (next k)) <
        ∑ k : Fin r, maxShortestPathHops G w S (c k) :=
      Finset.sum_lt_sum_of_nonempty ⟨⟨0, hr_pos⟩, Finset.mem_univ _⟩
        fun k _ ↦ maxShortestPathHops_lt_of_mem_trueParents hG (hall_tp k)
    have hsum_eq : ∑ k : Fin r, maxShortestPathHops G w S (c (next k)) =
        ∑ k : Fin r, maxShortestPathHops G w S (c k) :=
      Fintype.sum_bijective next (cycleNext_bijective hr_pos) _ _ (fun _ ↦ rfl)
    omega
  have hprod_sf : ∏ k : Fin r, cycleStepFactor G w S ζ η (c k) (c (next k)) ≤ ρ := by
    obtain ⟨k₀, hk₀⟩ := hexists_le_ρ
    calc ∏ k : Fin r, cycleStepFactor G w S ζ η (c k) (c (next k))
        = cycleStepFactor G w S ζ η (c k₀) (c (next k₀)) *
            ∏ k ∈ Finset.univ.erase k₀, cycleStepFactor G w S ζ η (c k) (c (next k)) :=
          (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀)).symm
      _ ≤ ρ * 1 := mul_le_mul hk₀
          (prod_le_one_of_nonneg _ (fun k _ ↦ (hsf_pos k).le) (fun k _ ↦ hsf_le_one k))
          (Finset.prod_nonneg fun k _ ↦ (hsf_pos k).le)
          (le_trans (by norm_num) (le_max_left _ _))
      _ = ρ := mul_one ρ
  have hsum_zpow : ∑ k : Fin r,
      ((maxShortestPathHops G w S (c k) : ℤ) -
        (maxShortestPathHops G w S (c (next k)) : ℤ)) = 0 := by
    rw [Finset.sum_sub_distrib, sub_eq_zero]
    exact (Fintype.sum_bijective next (cycleNext_bijective hr_pos) _ _ (fun _ ↦ rfl)).symm
  have hprod_zpow : ∏ k : Fin r,
      η ^ ((maxShortestPathHops G w S (c k) : ℤ) - (maxShortestPathHops G w S (c (next k)) : ℤ)) =
      1 := by rw [prod_zpow_eq_zpow_sum Finset.univ hη_pos.ne', hsum_zpow, zpow_zero]
  calc ∏ k : Fin r, gainMatrix G w S ζ η (c k) (c (next k))
      ≤ ∏ k : Fin r, (cycleStepFactor G w S ζ η (c k) (c (next k)) *
          η ^ ((maxShortestPathHops G w S (c k) : ℤ) -
            (maxShortestPathHops G w S (c (next k)) : ℤ))) :=
        prod_le_prod_of_nonneg Finset.univ
          (fun k _ ↦ (gainMatrix_pos G w S hζ_pos hη_pos _ _).le)
          (fun k _ ↦ gainMatrix_le_cycleStepFactor_mul_zpow hG hζ hη (c k) (c (next k)))
    _ = (∏ k : Fin r, cycleStepFactor G w S ζ η (c k) (c (next k))) *
          (∏ k : Fin r, η ^ ((maxShortestPathHops G w S (c k) : ℤ) -
            (maxShortestPathHops G w S (c (next k)) : ℤ))) := Finset.prod_mul_distrib
    _ ≤ ρ * 1 := by rw [hprod_zpow]; exact mul_le_mul_of_nonneg_right hprod_sf zero_le_one
    _ = ρ := mul_one ρ

/-- List-indexed specialization of `finCycle_gainMatrix_prod_le` for any cycle `c : List V`
of length `r ≥ 2`. -/
theorem listCycle_gainMatrix_prod_le {G : SimpleGraph V} {w : V → V → ℝ}
    {S : Set V} [DecidablePred (· ∈ S)] (hG : IsDBMCGraph G w S)
    {ζ : ℝ} (hζ : IsNonParentGainRatio G w S ζ) {η : ℝ} (hη : 1 < η)
    (hsg : ζ * η ^ (effectiveDiameter G w S - 1) < 1)
    {c : List V} (hc : 2 ≤ c.length) :
    ∏ k : Fin c.length,
      gainMatrix G w S ζ η c[k] c[cycleNext (Nat.pos_of_ne_zero (by omega)) k] ≤
      max (1 / 2) (ζ * η ^ (effectiveDiameter G w S - 1)) :=
  finCycle_gainMatrix_prod_le hG hζ hη hsg (by omega) (fun k : Fin c.length ↦ c[k])

private lemma pow_le_one_add_mul {d : ℝ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2) (k : ℕ) :
    d ^ k ≤ 1 + (k : ℝ) * 2 ^ k * (d - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hpow_nonneg : 0 ≤ (k : ℝ) * 2 ^ k * (d - 1) := by positivity
    have hstep : d ^ (k + 1) ≤ (1 + (k : ℝ) * 2 ^ k * (d - 1)) * d := by
      rw [pow_succ]; exact mul_le_mul_of_nonneg_right ih (by linarith)
    have hquad : (k : ℝ) * 2 ^ k * (d - 1) * d ≤ (k : ℝ) * 2 ^ k * 2 * (d - 1) := by nlinarith
    have h1 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    have h2d : d - 1 ≤ 2 ^ k * 2 * (d - 1) := by nlinarith
    have _hexp1 : (1 + (k : ℝ) * 2 ^ k * (d - 1)) * d =
        1 + (d - 1) + (k : ℝ) * 2 ^ k * (d - 1) * d := by ring
    have hexp2 : ((k : ℝ) + 1) * (2 ^ k * 2) * (d - 1) =
        2 ^ k * 2 * (d - 1) + (k : ℝ) * 2 ^ k * 2 * (d - 1) := by ring
    push_cast; rw [pow_succ 2 k, hexp2]; linarith

/-- **Repaired Lemma 12 (`\label{le:D}`, line 840)**: under `IsDBMCGraph G w S`,
`IsNonParentGainRatio G w S ζ`, `1 < η`, and `ζ * η ^ (effectiveDiameter G w S - 1) < 1`, there
exists a diagonal scaling factor `d > 1` such that `D(Γ_⊕(s)) ≱ s` for every nonzero vector
`s ≥ 0`. -/
theorem lemma12_le_D_repaired [Fintype V] [Nonempty V] {G : SimpleGraph V} {w : V → V → ℝ}
    {S : Set V} [DecidablePred (· ∈ S)] (hG : IsDBMCGraph G w S)
    {ζ : ℝ} (hζ : IsNonParentGainRatio G w S ζ) {η : ℝ} (hη : 1 < η)
    (hsg : ζ * η ^ (effectiveDiameter G w S - 1) < 1) :
    ∃ d : ℝ, 1 < d ∧ ∀ s : V → ℝ, (∀ i : V, 0 ≤ s i) → (∃ i : V, 0 < s i) →
      ¬ ∀ i : V, s i ≤ diagScaleOp d (gainMaxPlusOp G w S ζ η s) i := by
  have hη_pos : 0 < η := zero_lt_one.trans hη
  let n : ℕ := Fintype.card V
  have _hn_pos : 0 < n := Fintype.card_pos
  let ρ : ℝ := max (1 / 2) (ζ * η ^ (effectiveDiameter G w S - 1))
  have hρ_pos : 0 < ρ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hρ_lt_one : ρ < 1 := max_lt (by norm_num) hsg
  let δ : ℝ := min (1 / 2) ((1 - ρ) / (2 * (n : ℝ) * 2 ^ n * ρ))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  let d : ℝ := 1 + δ
  have hd1 : 1 < d := by linarith
  have hd2 : d ≤ 2 := by linarith [min_le_left (1 / 2 : ℝ) ((1 - ρ) / (2 * (n : ℝ) * 2 ^ n * ρ))]
  have hdn_ρ_lt : d ^ n * ρ < 1 := by
    have hpow := pow_le_one_add_mul hd1.le hd2 n
    have h1 : δ * (2 * (n : ℝ) * 2 ^ n * ρ) ≤ 1 - ρ :=
      (le_div_iff₀ (by positivity : 0 < 2 * (n : ℝ) * 2 ^ n * ρ)).mp (min_le_right _ _)
    nlinarith
  refine ⟨d, hd1, fun s hs_nonneg ⟨i₀, hi₀⟩ h_le ↦ ?_⟩
  have hexists_next : ∀ u : V, ∃ v : V, s u ≤ d * gainMatrix G w S ζ η u v * s v := fun u ↦ by
    obtain ⟨v, _, hv⟩ := Finset.exists_mem_eq_sup' (s := (Finset.univ : Finset V))
      Finset.univ_nonempty (fun k : V ↦ gainMatrix G w S ζ η u k * s k)
    have hu := h_le u
    rw [diagScaleOp_apply, gainMaxPlusOp_def, hv, ← mul_assoc] at hu; exact ⟨v, hu⟩
  choose nextV hnextV using hexists_next
  let v : ℕ → V := fun m ↦ nextV^[m] i₀
  have hv_succ : ∀ m : ℕ, v (m + 1) = nextV (v m) := fun m ↦ Function.iterate_succ_apply' nextV m i₀
  have hv_pos : ∀ m : ℕ, 0 < s (v m) := fun m ↦ by
    induction m with
    | zero => exact hi₀
    | succ m ih =>
      have hstep := hnextV (v m); rw [← hv_succ] at hstep
      have hgm := gainMatrix_pos G w S hζ.pos hη_pos (v m) (v (m + 1))
      by_contra hnp; push Not at hnp
      have hzero : s (v (m + 1)) = 0 := le_antisymm hnp (hs_nonneg _)
      rw [hzero, mul_zero] at hstep; linarith
  obtain ⟨x, y, hxy_ne, hxy_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun k : Fin (n + 1) ↦ v k.1) (by simp [n])
  obtain ⟨a, b, hab_lt, hab_eq⟩ : ∃ a b : Fin (n + 1), a.1 < b.1 ∧ v a.1 = v b.1 := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hxy_ne) with hlt | hgt
    · exact ⟨x, y, hlt, hxy_eq⟩
    · exact ⟨y, x, hgt, hxy_eq.symm⟩
  let r : ℕ := b.1 - a.1
  have hr1 : 1 ≤ r := by omega
  have hrn : r ≤ n := by omega
  let c : Fin r → V := fun k ↦ v (a.1 + k.1)
  have hc_step : ∀ k : Fin r, c (cycleNext (by omega) k) = nextV (c k) := fun k ↦ by
    dsimp [c, cycleNext]
    rcases eq_or_lt_of_le (show k.1 + 1 ≤ r by omega) with hk | hk
    · rw [hk, Nat.mod_self, Nat.add_zero, hab_eq, ← show a.1 + k.1 + 1 = b.1 by omega, hv_succ]
    · rw [Nat.mod_eq_of_lt hk, show a.1 + (k.1 + 1) = a.1 + k.1 + 1 by omega, hv_succ]
  have hprod_le : ∏ k : Fin r, s (c k) ≤
      (d ^ r * ∏ k : Fin r, gainMatrix G w S ζ η (c k) (c (cycleNext (by omega) k))) *
        ∏ k : Fin r, s (c (cycleNext (by omega) k)) := by
    calc ∏ k : Fin r, s (c k)
        ≤ ∏ k : Fin r, ((d * gainMatrix G w S ζ η (c k) (c (cycleNext (by omega) k))) *
            s (c (cycleNext (by omega) k))) :=
          prod_le_prod_of_nonneg Finset.univ (fun k _ ↦ (hv_pos _).le)
            (fun k _ ↦ by rw [hc_step k]; exact hnextV (c k))
      _ = _ := by
          rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
            Finset.card_univ, Fintype.card_fin]
  have hprod_eq : ∏ k : Fin r, s (c (cycleNext (by omega) k)) = ∏ k : Fin r, s (c k) :=
    Fintype.prod_bijective (cycleNext (by omega)) (cycleNext_bijective (by omega)) _ _ (fun _ ↦ rfl)
  have hprod_pos : 0 < ∏ k : Fin r, s (c k) := Finset.prod_pos fun k _ ↦ hv_pos _
  rw [hprod_eq] at hprod_le
  have hfactor_ge : 1 ≤ d ^ r *
      ∏ k : Fin r, gainMatrix G w S ζ η (c k) (c (cycleNext (by omega) k)) := by nlinarith
  have hcyc := finCycle_gainMatrix_prod_le hG hζ hη hsg hr1 c
  have hgm_pos : 0 < ∏ k : Fin r, gainMatrix G w S ζ η (c k) (c (cycleNext (by omega) k)) :=
    Finset.prod_pos fun k _ ↦ gainMatrix_pos G w S hζ.pos hη_pos _ _
  have hcontra := mul_le_mul (pow_le_pow_right₀ hd1.le hrn) hcyc hgm_pos.le (by positivity)
  linarith

-- Joint non-vacuity witness for `lemma12_le_D_repaired`.
example : ∃ d : ℝ, 1 < d ∧ ∀ s : Fin 4 → ℝ, (∀ i : Fin 4, 0 ≤ s i) → (∃ i : Fin 4, 0 < s i) →
    ¬ ∀ i : Fin 4, s i ≤ diagScaleOp d (gainMaxPlusOp path4Graph (fun _ _ ↦ 1) {0}
      (1 / 2) (11 / 10) s) i :=
  lemma12_le_D_repaired isDBMCGraph_path4 isNonParentGainRatio_path4 (by norm_num)
    (by rw [effectiveDiameter_path4]; norm_num)

-- Joint non-vacuity witness for `lemma11_trajectory_implication` and `eq_tra_repaired`.
example :
    ∃ (x : ℝ → Fin 4 → ℝ) (u : ℝ → path4Graph.Dart → ℝ),
      (∀ s ≥ 0, HasDerivWithinAt x
        (perturbedDbmcVecField path4Graph (fun _ _ ↦ 1) {0} (3 / 2) (x s))
        (Set.Ici 0) s) ∧
      (∀ i ∈ ({0} : Set (Fin 4)), x 0 i = 0) ∧
      (∀ k : Fin 4, 0 ≤ x 0 k) ∧
      SupNormBoundedInput u ∧
      u 0 = edgeWeightDeviation path4Graph (fun _ _ ↦ 1) (fun _ _ ↦ 1) ∧
      Finset.univ.sup' Finset.univ_nonempty
        (fun k : Fin 4 ↦ gainMatrix path4Graph (fun _ _ ↦ 1) {0} (1 / 2) (3 / 2) 2 k *
          |errorVec path4Graph (fun _ _ ↦ 1) {0} (x 0) k|) +
        (3 / 2) * inputSupNorm u ≤
          |errorVec path4Graph (fun _ _ ↦ 1) {0} (x 0) 2| := by
  classical
  let w : Fin 4 → Fin 4 → ℝ := fun _ _ ↦ 1
  let x₀ : Fin 4 → ℝ := ![0, 1 + 1 / 4, 2 + 1, 3 + 1 / 2]
  let e : ℝ → Fin 4 → ℝ :=
    ODE.nonautFlowGlobal (fun _ y ↦ perturbedErrorVecField path4Graph w {0} (3 / 2) y 0) 0
      (errorVec path4Graph w {0} x₀)
  let x : ℝ → Fin 4 → ℝ := fun t i ↦ sourceDist path4Graph w {0} i + e t i
  have he0 : e 0 = errorVec path4Graph w {0} x₀ := ODE.nonautFlowGlobal_init _ 0 _
  have hx0 : x 0 = x₀ := by ext k; simp [x, he0, errorVec_apply]
  have hx_deriv : ∀ s ≥ 0, HasDerivWithinAt x
      (perturbedDbmcVecField path4Graph w {0} (3 / 2) (x s)) (Set.Ici 0) s := by
    intro s _
    have h1 := hasDerivAt_perturbedError_nonautFlowGlobal path4Graph w {0} (3 / 2)
      (continuous_const : Continuous (fun _ : ℝ ↦ (0 : path4Graph.Dart → ℝ)))
      (errorVec path4Graph w {0} x₀) s
    have h2 : HasDerivWithinAt x
        (perturbedErrorVecField path4Graph w {0} (3 / 2) (e s) 0) (Set.Ici 0) s := by
      have hsub : (fun t ↦ sourceDist path4Graph w {0} + e t) = x := by ext t i; rfl
      rw [← hsub]
      exact (h1.hasDerivWithinAt).const_add (sourceDist path4Graph w {0})
    have herr : e s = errorVec path4Graph w {0} (x s) := by ext k; simp [x, errorVec_apply]
    have h0_eq : (0 : path4Graph.Dart → ℝ) = edgeWeightDeviation path4Graph w w := by
      ext d; simp [edgeWeightDeviation_apply]
    rwa [herr, h0_eq, perturbedErrorVecField_eq_perturbedDbmcVecField] at h2
  have hu0_eq : (0 : ℝ → path4Graph.Dart → ℝ) 0 = edgeWeightDeviation path4Graph w w := by
    ext d; simp [edgeWeightDeviation_apply]
  have hsup_le : Finset.univ.sup' Finset.univ_nonempty
      (fun k : Fin 4 ↦ gainMatrix path4Graph w {0} (1 / 2) (3 / 2) 2 k *
        |errorVec path4Graph w {0} (x 0) k|) +
      (3 / 2) * inputSupNorm (0 : ℝ → path4Graph.Dart → ℝ) ≤
        |errorVec path4Graph w {0} (x 0) 2| := by
    rw [inputSupNorm_zero, mul_zero, add_zero, Finset.sup'_le_iff]
    intro k _
    have hne2 : (2 : Fin 4) ∉ ({0} : Set (Fin 4)) := by simp
    have h1_tp : (1 : Fin 4) ∈ trueParents path4Graph w {0} 2 := by
      rw [mem_trueParents_iff]; dsimp only [w]; rw [sourceDist_path4]
      simp [path4Graph]; norm_num
    rw [hx0]
    fin_cases k <;> dsimp
    · rw [gainMatrix_of_notMem_of_notMem_trueParents _ _ _ _ _ hne2
        (by rw [mem_trueParents_iff]; dsimp only [w]; rw [sourceDist_path4]; simp [path4Graph])]
      dsimp only [w]; simp only [errorVec_apply, sourceDist_path4, x₀]; norm_num
    · rw [gainMatrix_of_notMem_of_mem_trueParents _ _ _ _ _ hne2 h1_tp]
      dsimp only [w]; simp only [errorVec_apply, sourceDist_path4, x₀]; norm_num
    · rw [gainMatrix_of_notMem_of_notMem_trueParents _ _ _ _ _ hne2
        (by simp [mem_trueParents_iff, path4Graph])]
      dsimp only [w]; simp only [errorVec_apply, sourceDist_path4, x₀]; norm_num
    · rw [gainMatrix_of_notMem_of_notMem_trueParents _ _ _ _ _ hne2
        (by rw [mem_trueParents_iff]; dsimp only [w]; rw [sourceDist_path4]
            simp [path4Graph]; norm_num)]
      dsimp only [w]; simp only [errorVec_apply, sourceDist_path4, x₀]; norm_num
  refine ⟨x, 0, hx_deriv, fun i hi ↦ ?_, fun k ↦ ?_,
    (supNormBoundedInput_iff _).mpr ⟨0, fun _ _ ↦ by simp⟩, hu0_eq, hsup_le⟩
  · simp at hi; simp [hi, hx0, x₀]
  · fin_cases k <;> simp [hx0, x₀] <;> norm_num

end SmallGainCycleCondition

end Papers.arxiv_2405_08599
