module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Ali Khan, Raviraj Adve, "Percentile
   Optimization in Wireless Networks- Part I: Power Control for Max-Min-Rate to Sum-Rate
   Maximization (and Everything in Between)", arXiv:2403.16344 (v1),
   https://arxiv.org/abs/2403.16344v1, DOI: https://doi.org/10.1109/TSP.2024.3372250. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Papers.arxiv_2403_16344.ShortTermProperties

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Appendix A Graph-to-Channel Reduction and Exact Optimal SLqP Rate

Formalizes Appendix A of `arXiv:2403.16344v1` under standard Lean axioms: the Luo–Zhang-style
graph-to-channel reduction `graphChannel`, clamping of isolated cell-center users, reduction to
the induced cell-edge sum-rate `edgeGraphSumRate`, binary extreme-point optimality, strict gap on
non-independent binary supports, and exact optimal SLqP objective value characterization in terms
of maximum independent set cardinality (`SimpleGraph.indepNum`).

## Main declarations

- **Graph-to-channel reduction and structural lemmas**:
  `Papers.arxiv_2403_16344.graphChannel`,
  `Papers.arxiv_2403_16344.edgeGraphSumRate`,
  `Papers.arxiv_2403_16344.clampCenterPower`,
  `Papers.arxiv_2403_16344.shortTermSLqPObj_le_clampCenterPower`,
  `Papers.arxiv_2403_16344.shortTermSLqPObj_eq_edgeGraphSumRate`,
  `Papers.arxiv_2403_16344.indepPowerVec`,
  `Papers.arxiv_2403_16344.shortTermSLqPObj_indepPowerVec`.
- **Binary optimality, errata witnesses, and exact optimal value**:
  `Papers.arxiv_2403_16344.edgeGraphSumRate_secondDeriv_neg_witness`,
  `Papers.arxiv_2403_16344.isMaxOn_edgeGraphSumRate_binary`,
  `Papers.arxiv_2403_16344.edgeGraphSumRate_indepNum_witness`,
  `Papers.arxiv_2403_16344.edgeGraphSumRate_lt_of_not_isIndepSet`,
  `Papers.arxiv_2403_16344.exists_isMaxOn_graphChannel_shortTermSLqPObj`,
  `Papers.arxiv_2403_16344.sSup_graphChannel_shortTermSLqPObj`,
  `Papers.arxiv_2403_16344.sSup_graphChannel_eq_iff_indepNum`,
  `Papers.arxiv_2403_16344.exists_le_graphChannel_shortTermSLqPObj_iff_le_indepNum`,
  `Papers.arxiv_2403_16344.graphChannel_percentile_floor_iff_le_indepNum`,
  `Papers.arxiv_2403_16344.graphChannel_minRate_special_case`.

## Source correspondence

- `bare_jrnl.tex` (`arXiv:2403.16344v1`, Appendix A, lines
  889–991): `\label{NP_hardness_proof}`, and
  `\label{bound_line1}`.

## Formalization Notes

- **Appendix A, Eq. (31) (`\label{Hessian_graph_component}`, lines 964–968)**: The displayed
  diagonal second derivative omits the negative term from the numerator of $\log(1 + p_j / B_j)$
  for neighbors $v_j$ of $v_k$ and replaces $1 / (L K_q^2)$ by $K_q^{-2}$ (while also printing
  $(v_k, v_j)$ instead of $(v_l, v_j)$ in the inner neighbor sum), leading to the claim that
  $\partial^2 f / \partial p_k^2 \ge 0$ everywhere on $[0, 1]^K$ whenever the subgraph is
  connected. When neighbor powers vanish ($p_j = 0$), those neighbor contributions cancel to $0$
  and the actual second derivative is $-1 / (p_k + L)^2 < 0$
  (`edgeGraphSumRate_secondDeriv_neg_witness`). Binary optimality holds unconditionally for every
  simple graph $H$ on $m \ge 2$ vertices with $L > m$ via the first-order stationarity identity at
  any interior coordinate $p_k \in (0, 1)$, which forces positive neighbor power and hence a
  strictly positive second derivative (`isMaxOn_edgeGraphSumRate_binary`).
- **Appendix A, Eq. (33a–b) (`\label{bound_line1}`, lines 981–986)**: As literally written with
  $f^{\mathrm{opt}}$ on the left and strict inequality $<$ on the right, evaluating at a maximum
  independent set gives equality $|I| \log(1 + 1 / L)$ rather than strict inequality
  (`edgeGraphSumRate_indepNum_witness`). The strict upper bound holds for every binary support $S$
  that is not an independent set (`edgeGraphSumRate_lt_of_not_isIndepSet`), establishing the exact
  optimal value $|I_{\max}| \log(1 + 1 / L)$ (`sSup_graphChannel_shortTermSLqPObj`).
-/

public section

namespace Papers.arxiv_2403_16344

open scoped ContDiff

private lemma slqp_eq_sum_of_forall_le {K m : ℕ} {x : Fin K → ℝ} {S : Finset (Fin K)}
    (hS : S.card = m) (hle : ∀ i ∈ S, ∀ j ∉ S, x i ≤ x j) :
    slqp m x = ∑ i ∈ S, x i := by
  classical
  have hmK : m ≤ K := by simpa [hS] using S.card_le_univ
  refine le_antisymm (hS ▸ slqp_le_sum_subset x S) ?_
  obtain ⟨T, hT, hTsum⟩ := exists_subset_sum_eq_slqp hmK x
  rw [← hTsum]
  have hScard_split : (S ∩ T).card + (S \ T).card = m := by simp [hS]
  have hTcard_split : (T ∩ S).card + (T \ S).card = m := by simp [hT]
  have hinter : S ∩ T = T ∩ S := Finset.inter_comm S T
  have hdiff_card : (S \ T).card = (T \ S).card := by rw [← hinter] at hTcard_split; omega
  have hS_decomp : ∑ i ∈ S, x i = (∑ i ∈ S \ T, x i) + ∑ i ∈ S ∩ T, x i := by
    conv_lhs => rw [← Finset.sdiff_union_inter S T]
    exact Finset.sum_union (Finset.disjoint_sdiff_inter S T)
  have hT_decomp : ∑ i ∈ T, x i = (∑ i ∈ T \ S, x i) + ∑ i ∈ S ∩ T, x i := by
    conv_lhs => rw [← Finset.sdiff_union_inter T S]
    rw [Finset.sum_union (Finset.disjoint_sdiff_inter T S), hinter]
  rw [hS_decomp, hT_decomp]
  suffices hsub : ∑ i ∈ S \ T, x i ≤ ∑ i ∈ T \ S, x i by linarith
  rcases (S \ T).eq_empty_or_nonempty with hemp | hne
  · simp [hemp, Finset.card_eq_zero.mp (by simpa [hemp] using hdiff_card.symm : (T \ S).card = 0)]
  · let M := (S \ T).sup' hne x
    have hle_M : ∑ i ∈ S \ T, x i ≤ ((S \ T).card : ℝ) * M := by
      simpa [Finset.sum_const, nsmul_eq_mul] using
        Finset.sum_le_sum (f := x) (g := fun _ ↦ M) fun i hi ↦ Finset.le_sup' x hi
    have hge_M : ((T \ S).card : ℝ) * M ≤ ∑ j ∈ T \ S, x j := by
      simpa [Finset.sum_const, nsmul_eq_mul] using
        Finset.sum_le_sum (f := fun _ ↦ M) (g := x) fun j hj ↦ Finset.sup'_le hne x fun i hi ↦
          hle i (Finset.mem_sdiff.mp hi).1 j (Finset.mem_sdiff.mp hj).2
    rw [hdiff_card] at hle_M; exact hle_M.trans hge_M

private lemma continuousOn_shortTermSLqPObj_graph {K : ℕ} (m : ℕ) (h : Fin K → Fin K → ℂ)
    {σSq : ℝ} (hσ : 0 < σSq) (Pmax : ℝ) :
    ContinuousOn (shortTermSLqPObj m h σSq) (shortTermFeasibleSet K Pmax) := by
  have hrate : ContinuousOn (interfRate h σSq) (shortTermFeasibleSet K Pmax) :=
    continuousOn_pi.mpr fun i ↦ by
      simpa using (contDiffOn_infty_subsetSum_interfRate h hσ Pmax {i}).continuousOn
  rw [show shortTermSLqPObj m h σSq = (slqp m : (Fin K → ℝ) → ℝ) ∘ interfRate h σSq by
    ext p; simp [shortTermSLqPObj_apply]]
  exact (continuous_slqp m).comp_continuousOn hrate


/-- Complex $K$-user channel matrix constructed from a simple graph $H$ on $m$ vertices and
interference scale $L \in \mathbb{R}$: direct gains equal $1$, the first $K - m$ users are
completely isolated, and distinct users among the last $m$ indices have off-diagonal gain
$\sqrt{L}\,m$ when adjacent in $H$ and $0$ otherwise. -/
noncomputable def graphChannel (K : ℕ) {m : ℕ} (H : SimpleGraph (Fin m)) (L : ℝ)
    (j k : Fin K) : ℂ := by
  classical
  exact if j = k then 1
    else if hjk : K - m ≤ j.val ∧ K - m ≤ k.val then
      if H.Adj ⟨j.val - (K - m), by omega⟩ ⟨k.val - (K - m), by omega⟩ then
        ((Real.sqrt L * (m : ℝ) : ℝ) : ℂ) else 0
    else 0

lemma graphChannel_def (K : ℕ) {m : ℕ} (H : SimpleGraph (Fin m)) (L : ℝ) (j k : Fin K) :
    graphChannel K H L j k = (by
      classical
      exact if j = k then 1
        else if hjk : K - m ≤ j.val ∧ K - m ≤ k.val then
          if H.Adj ⟨j.val - (K - m), by omega⟩ ⟨k.val - (K - m), by omega⟩ then
            ((Real.sqrt L * (m : ℝ) : ℝ) : ℂ) else 0
        else 0) := by rfl

@[simp]
theorem graphChannel_diag (K : ℕ) {m : ℕ} (H : SimpleGraph (Fin m)) (L : ℝ) (k : Fin K) :
    graphChannel K H L k k = 1 := by
  classical
  simp [graphChannel_def]

theorem graphChannel_apply_decidable (K : ℕ) {m : ℕ} (H : SimpleGraph (Fin m))
    [DecidableRel H.Adj] (L : ℝ) (j k : Fin K) :
    graphChannel K H L j k =
      if j = k then 1
      else if hjk : K - m ≤ j.val ∧ K - m ≤ k.val then
        if H.Adj ⟨j.val - (K - m), by omega⟩ ⟨k.val - (K - m), by omega⟩ then
          ((Real.sqrt L * (m : ℝ) : ℝ) : ℂ)
        else 0
      else 0 := by
  rw [graphChannel_def]
  split_ifs <;> rfl

/-- Squared off-diagonal gain $\eta_{j \to k} = |h_{j \to k}|^2$ of `graphChannel`: for
$j \ne k$ and $L \ge 0$, equals $L m^2$ when both indices lie in the last $m$ users and are
adjacent in $H$, and $0$ otherwise. -/
theorem norm_sq_graphChannel_offDiag (K : ℕ) {m : ℕ} (H : SimpleGraph (Fin m)) {L : ℝ}
    (hL : 0 ≤ L) {j k : Fin K} (hne : j ≠ k) :
    ‖graphChannel K H L j k‖ ^ 2 =
      if hjk : K - m ≤ j.val ∧ K - m ≤ k.val then
        (by
          classical
          exact if H.Adj ⟨j.val - (K - m), by omega⟩ ⟨k.val - (K - m), by omega⟩ then
            L * (m : ℝ) ^ 2
          else 0)
      else 0 := by
  classical
  rw [graphChannel_def]
  simp only [hne, ↓reduceIte]
  split_ifs with hjk hadj
  · have h1 : ‖((Real.sqrt L * (m : ℝ) : ℝ) : ℂ)‖ = |Real.sqrt L * (m : ℝ)| :=
      Complex.norm_real _
    rw [h1, sq_abs, mul_pow, Real.sq_sqrt hL]
  · simp
  · simp

/-- Sum-rate on the $m$-vertex induced cell-edge subgraph $H$ with noise $L$ and adjacent-link
gain $L m^2$. -/
noncomputable def edgeGraphSumRate {m : ℕ} (H : SimpleGraph (Fin m)) (L : ℝ)
    (y : Fin m → ℝ) : ℝ :=
  by
    classical
    exact ∑ u : Fin m, Real.log
      (1 + y u / (L + L * (m : ℝ) ^ 2 * ∑ v ∈ Finset.univ.filter (fun v ↦ H.Adj v u), y v))

lemma edgeGraphSumRate_def {m : ℕ} (H : SimpleGraph (Fin m)) (L : ℝ) :
    edgeGraphSumRate H L =
      fun y ↦ (by
        classical
        exact ∑ u : Fin m, Real.log
          (1 + y u / (L + L * (m : ℝ) ^ 2 *
            ∑ v ∈ Finset.univ.filter (fun v ↦ H.Adj v u), y v))) := by rfl

@[simp]
theorem edgeGraphSumRate_apply {m : ℕ} (H : SimpleGraph (Fin m)) (L : ℝ) (y : Fin m → ℝ) :
    edgeGraphSumRate H L y =
      (by
        classical
        exact ∑ u : Fin m, Real.log
          (1 + y u / (L + L * (m : ℝ) ^ 2 *
            ∑ v ∈ Finset.univ.filter (fun v ↦ H.Adj v u), y v))) := by rfl

theorem edgeGraphSumRate_eq_sum {m : ℕ} (H : SimpleGraph (Fin m)) [DecidableRel H.Adj]
    (L : ℝ) (y : Fin m → ℝ) :
    edgeGraphSumRate H L y =
      ∑ u : Fin m, Real.log
        (1 + y u / (L + L * (m : ℝ) ^ 2 * ∑ v ∈ Finset.univ.filter (fun v ↦ H.Adj v u), y v)) := by
  rw [edgeGraphSumRate_apply]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hflt : @Finset.filter (Fin m) (fun v ↦ H.Adj v u) (Classical.decPred _) Finset.univ =
      Finset.univ.filter (fun v ↦ H.Adj v u) := by
    ext v; simp
  rw [hflt]

private def edgeEmb {K m : ℕ} (hmK : m ≤ K) : Fin m ↪ Fin K :=
  ⟨fun v ↦ ⟨K - m + v.val, by omega⟩, fun v₁ v₂ h ↦ by
    have hv : K - m + v₁.val = K - m + v₂.val := congrArg Fin.val h
    exact Fin.ext (by omega)⟩

@[simp]
private lemma edgeEmb_val {K m : ℕ} (hmK : m ≤ K) (v : Fin m) :
    (edgeEmb hmK v).val = K - m + v.val := rfl

private lemma interfRate_graphChannel_center {K m : ℕ} (H : SimpleGraph (Fin m)) (L : ℝ)
    (p : Fin K → ℝ) {k : Fin K} (hk : k.val < K - m) :
    interfRate (graphChannel K H L) L p k = Real.log (1 + p k / L) := by
  have hB : interfNoisePower (graphChannel K H L) L p k = L := by
    rw [interfNoisePower_apply]
    have hsum : ∑ j ∈ Finset.univ.erase k, p j * ‖graphChannel K H L j k‖ ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hne : j ≠ k := (Finset.mem_erase.mp hj).1
      have hnot : ¬ (K - m ≤ j.val ∧ K - m ≤ k.val) := fun h ↦ by omega
      classical
      rw [graphChannel_def, ite_eq_right_iff.mpr (fun h ↦ (hne h).elim),
        dite_eq_right_iff.mpr (fun h ↦ (hnot h).elim)]
      simp
    linarith
  rw [interfRate_apply, signalPower_apply, graphChannel_diag, hB]; simp

private lemma interfRate_graphChannel_edge {K m : ℕ} (hmK : m ≤ K) (H : SimpleGraph (Fin m))
    {L : ℝ} (hL : 0 ≤ L) (p : Fin K → ℝ) (u : Fin m) :
    interfRate (graphChannel K H L) L p (edgeEmb hmK u) =
      (by
        classical
        exact Real.log (1 + p (edgeEmb hmK u) /
          (L + L * (m : ℝ) ^ 2 * ∑ v ∈ Finset.univ.filter (fun v ↦ H.Adj v u),
            p (edgeEmb hmK v)))) := by
  classical
  let emb := edgeEmb hmK
  have hB : interfNoisePower (graphChannel K H L) L p (emb u) =
      L + L * (m : ℝ) ^ 2 * ∑ v ∈ Finset.univ.filter (fun v ↦ H.Adj v u), p (emb v) := by
    rw [interfNoisePower_apply]
    have hsub : (Finset.univ.erase u).map emb ⊆ Finset.univ.erase (emb u) := fun j hj ↦ by
      rcases Finset.mem_map.mp hj with ⟨v, hv, rfl⟩
      exact Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hv).1 (emb.injective h),
        Finset.mem_univ _⟩
    have hsum_eq : ∑ j ∈ Finset.univ.erase (emb u), p j * ‖graphChannel K H L j (emb u)‖ ^ 2 =
        ∑ j ∈ (Finset.univ.erase u).map emb, p j * ‖graphChannel K H L j (emb u)‖ ^ 2 := by
      refine (Finset.sum_subset hsub fun j hj hj_not ↦ ?_).symm
      have hne : j ≠ emb u := (Finset.mem_erase.mp hj).1
      have hj_lt : j.val < K - m := by
        by_contra hj_ge; push Not at hj_ge
        let v : Fin m := ⟨j.val - (K - m), by omega⟩
        have hj_emb : emb v = j := Fin.ext (by simp [emb, v]; omega)
        have hv_ne : v ≠ u := fun hvu ↦ hne (hj_emb ▸ hvu ▸ rfl)
        exact hj_not (Finset.mem_map.mpr ⟨v, Finset.mem_erase.mpr ⟨hv_ne, Finset.mem_univ _⟩,
          hj_emb⟩)
      have hnot : ¬ (K - m ≤ j.val ∧ K - m ≤ (emb u).val) := fun h ↦ by omega
      rw [norm_sq_graphChannel_offDiag K H hL hne, dite_eq_right_iff.mpr (fun h ↦ (hnot h).elim),
        mul_zero]
    rw [hsum_eq, Finset.sum_map]
    have hmap_sum : ∑ v ∈ Finset.univ.erase u,
        p (emb v) * ‖graphChannel K H L (emb v) (emb u)‖ ^ 2 =
        ∑ v ∈ Finset.univ, (if H.Adj v u then p (emb v) * (L * (m : ℝ) ^ 2) else 0) := by
      have herase : ∑ v ∈ Finset.univ.erase u,
          (if H.Adj v u then p (emb v) * (L * (m : ℝ) ^ 2) else 0) =
          ∑ v ∈ Finset.univ, (if H.Adj v u then p (emb v) * (L * (m : ℝ) ^ 2) else 0) :=
        Finset.sum_subset (Finset.erase_subset u Finset.univ) fun v _ hv_not ↦ by
          have hvu : v = u := by simpa using hv_not
          subst hvu; simp
      rw [← herase]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hv_ne : emb v ≠ emb u := fun h ↦ (Finset.mem_erase.mp hv).1 (emb.injective h)
      have hjk : K - m ≤ (emb v).val ∧ K - m ≤ (emb u).val := by simp [emb]
      have hv_idx : (⟨(emb v).val - (K - m), by omega⟩ : Fin m) = v := Fin.ext (by simp [emb])
      have hu_idx : (⟨(emb u).val - (K - m), by omega⟩ : Fin m) = u := Fin.ext (by simp [emb])
      rw [norm_sq_graphChannel_offDiag K H hL hv_ne]
      split_ifs <;> simp_all
    rw [hmap_sum, ← Finset.sum_filter, Finset.mul_sum]
    have hfactor : ∑ v ∈ Finset.univ.filter (fun v ↦ H.Adj v u), p (emb v) * (L * (m : ℝ) ^ 2) =
        ∑ v ∈ Finset.univ.filter (fun v ↦ H.Adj v u), L * (m : ℝ) ^ 2 * p (emb v) :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith
  have hsig : signalPower (graphChannel K H L) p (emb u) = p (emb u) := by
    rw [signalPower_apply, graphChannel_diag]; simp
  rw [interfRate_apply, hsig, hB]

/-- Power allocation clamping the first $K - m$ cell-center coordinates of $p$ to $1$ and
preserving the last $m$ cell-edge coordinates. -/
def clampCenterPower (K m : ℕ) (p : Fin K → ℝ) (k : Fin K) : ℝ :=
  if k.val < K - m then 1 else p k

lemma clampCenterPower_def (K m : ℕ) (p : Fin K → ℝ) :
    clampCenterPower K m p = fun k ↦ if k.val < K - m then 1 else p k := by rfl

@[simp]
theorem clampCenterPower_apply (K m : ℕ) (p : Fin K → ℝ) (k : Fin K) :
    clampCenterPower K m p k = if k.val < K - m then 1 else p k := by rfl

theorem clampCenterPower_mem_shortTermFeasibleSet {K m : ℕ} {p : Fin K → ℝ}
    (hp : p ∈ shortTermFeasibleSet K 1) :
    clampCenterPower K m p ∈ shortTermFeasibleSet K 1 := by
  rw [mem_shortTermFeasibleSet_iff] at hp ⊢
  intro k; rw [clampCenterPower_apply]; split_ifs; exacts [⟨zero_le_one, le_rfl⟩, hp k]

/-- Clamping the first $K - m$ isolated users to unit power never decreases the SLqP objective
on `graphChannel K H L` for $m \le K$ and $L > 0$. -/
theorem shortTermSLqPObj_le_clampCenterPower {K m : ℕ} (hmK : m ≤ K) (H : SimpleGraph (Fin m))
    {L : ℝ} (hL : 0 < L) {p : Fin K → ℝ} (hp : p ∈ shortTermFeasibleSet K 1) :
    shortTermSLqPObj m (graphChannel K H L) L p ≤
      shortTermSLqPObj m (graphChannel K H L) L (clampCenterPower K m p) := by
  rw [mem_shortTermFeasibleSet_iff] at hp
  rw [shortTermSLqPObj_apply, shortTermSLqPObj_apply]
  refine slqp_mono m fun k ↦ ?_
  by_cases hk : k.val < K - m
  · rw [interfRate_graphChannel_center H L p hk,
      interfRate_graphChannel_center H L (clampCenterPower K m p) hk, clampCenterPower_apply]
    simp only [hk, ↓reduceIte]
    exact Real.log_le_log (by linarith [div_nonneg (hp k).1 hL.le])
      (by linarith [div_le_div_of_nonneg_right (hp k).2 hL.le])
  · let u : Fin m := ⟨k.val - (K - m), by omega⟩
    have hk_eq : k = edgeEmb hmK u := Fin.ext (by simp [u]; omega)
    rw [hk_eq, interfRate_graphChannel_edge hmK H hL.le p u,
      interfRate_graphChannel_edge hmK H hL.le (clampCenterPower K m p) u]
    have hclamp : ∀ v : Fin m, clampCenterPower K m p (edgeEmb hmK v) = p (edgeEmb hmK v) :=
      fun v ↦ by rw [clampCenterPower_apply, ite_eq_right_iff.mpr (by simp)]
    simp only [hclamp, le_rfl]

/-- Whenever a feasible power vector $p \in [0, 1]^K$ assigns unit power to the first $K - m$
isolated users ($m \le K$, $L > 0$), `shortTermSLqPObj m (graphChannel K H L) L p` equals the
induced cell-edge sum-rate `edgeGraphSumRate H L` on the last $m$ coordinates. -/
theorem shortTermSLqPObj_eq_edgeGraphSumRate {K m : ℕ} (hmK : m ≤ K) (H : SimpleGraph (Fin m))
    {L : ℝ} (hL : 0 < L) {p : Fin K → ℝ} (hp : p ∈ shortTermFeasibleSet K 1)
    (hcenter : ∀ k : Fin K, k.val < K - m → p k = 1) :
    shortTermSLqPObj m (graphChannel K H L) L p =
      edgeGraphSumRate H L (fun u : Fin m ↦ p ⟨K - m + u.val, by omega⟩) := by
  classical
  rw [mem_shortTermFeasibleSet_iff] at hp
  let emb := edgeEmb hmK; let S : Finset (Fin K) := Finset.univ.map emb
  have hScard : S.card = m := by simp [S]
  rw [shortTermSLqPObj_apply, slqp_eq_sum_of_forall_le hScard]
  · rw [Finset.sum_map, edgeGraphSumRate_apply]
    exact Finset.sum_congr rfl fun u _ ↦ interfRate_graphChannel_edge hmK H hL.le p u
  · intro i hi j hj
    rcases Finset.mem_map.mp hi with ⟨u, _, rfl⟩
    have hj_lt : j.val < K - m := by
      by_contra hj_ge; push Not at hj_ge
      exact hj (Finset.mem_map.mpr ⟨⟨j.val - (K - m), by omega⟩, Finset.mem_univ _,
        Fin.ext (by simp [emb]; omega)⟩)
    rw [interfRate_graphChannel_center H L p hj_lt, hcenter j hj_lt,
      interfRate_graphChannel_edge hmK H hL.le p u]
    have hpu := hp (emb u)
    have hsum_nonneg : 0 ≤ ∑ v ∈ Finset.univ.filter (fun v ↦ H.Adj v u), p (emb v) :=
      Finset.sum_nonneg fun v _ ↦ (hp (emb v)).1
    have hD_ge : L ≤ L + L * (m : ℝ) ^ 2 *
        ∑ v ∈ Finset.univ.filter (fun v ↦ H.Adj v u), p (emb v) :=
      by linarith [show 0 ≤ L * (m : ℝ) ^ 2 *
        ∑ v ∈ Finset.univ.filter (fun v ↦ H.Adj v u), p (emb v) by positivity]
    have hD_pos : 0 < L + L * (m : ℝ) ^ 2 *
        ∑ v ∈ Finset.univ.filter (fun v ↦ H.Adj v u), p (emb v) := lt_of_lt_of_le hL hD_ge
    have hfrac_le := (div_le_div_of_nonneg_right hpu.2 hD_pos.le).trans
      (one_div_le_one_div_of_le hL hD_ge)
    exact Real.log_le_log (by linarith [div_nonneg hpu.1 hD_pos.le]) (by linarith)

/-- Binary power vector activating the first $K - m$ isolated users together with a vertex subset
$S \subseteq \mathrm{Fin}\,m$ of the last $m$ cell-edge users. -/
def indepPowerVec (K : ℕ) {m : ℕ} (S : Finset (Fin m)) (k : Fin K) : ℝ :=
  if hk : k.val < K - m then 1 else if ⟨k.val - (K - m), by omega⟩ ∈ S then 1 else 0

lemma indepPowerVec_def (K : ℕ) {m : ℕ} (S : Finset (Fin m)) :
    indepPowerVec K S = fun k ↦
      if hk : k.val < K - m then 1 else if ⟨k.val - (K - m), by omega⟩ ∈ S then 1 else 0 := by rfl

@[simp]
theorem indepPowerVec_apply (K : ℕ) {m : ℕ} (S : Finset (Fin m)) (k : Fin K) :
    indepPowerVec K S k =
      if hk : k.val < K - m then 1 else if ⟨k.val - (K - m), by omega⟩ ∈ S then 1 else 0 := by rfl

theorem indepPowerVec_mem_shortTermFeasibleSet (K : ℕ) {m : ℕ} (S : Finset (Fin m)) :
    indepPowerVec K S ∈ shortTermFeasibleSet K 1 := by
  rw [mem_shortTermFeasibleSet_iff]; intro k; rw [indepPowerVec_apply]; split_ifs <;> simp

/-- Sum-rate on $H$ evaluated at the indicator of an independent set $S \subseteq \mathrm{Fin}\,m$
equals $|S| \log(1 + 1 / L)$. -/
theorem edgeGraphSumRate_indepSet {m : ℕ} {H : SimpleGraph (Fin m)} (L : ℝ)
    {S : Finset (Fin m)} (hS : H.IsIndepSet (S : Set (Fin m))) :
    edgeGraphSumRate H L (fun u ↦ if u ∈ S then 1 else 0) =
      (S.card : ℝ) * Real.log (1 + 1 / L) := by
  classical
  rw [edgeGraphSumRate_apply]
  have hterm : ∀ u ∈ (Finset.univ : Finset (Fin m)),
      Real.log (1 + (if u ∈ S then (1 : ℝ) else 0) /
        (L + L * (m : ℝ) ^ 2 *
          ∑ v ∈ Finset.univ.filter (fun v ↦ H.Adj v u), (if v ∈ S then (1 : ℝ) else 0))) =
      if u ∈ S then Real.log (1 + 1 / L) else 0 := fun u _ ↦ by
    by_cases hu : u ∈ S
    · have hz : ∑ v ∈ Finset.univ.filter (fun v ↦ H.Adj v u),
          (if v ∈ S then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun v hv ↦ by
          have hadj := (Finset.mem_filter.mp hv).2
          simp [show v ∉ S from fun hvS ↦ hS hvS hu hadj.ne hadj]
      rw [hz]; simp [hu]
    · simp [hu]
  rw [Finset.sum_congr rfl hterm]; simp [nsmul_eq_mul]

/-- Achievability for `graphChannel`: for any independent set $S$ of $H$ ($m \le K$, $L > 0$),
`indepPowerVec K S` is feasible in $[0, 1]^K$ and achieves SLqP rate
$|S| \log(1 + 1 / L)$. -/
theorem shortTermSLqPObj_indepPowerVec {K m : ℕ} (hmK : m ≤ K) {H : SimpleGraph (Fin m)}
    {L : ℝ} (hL : 0 < L) {S : Finset (Fin m)} (hS : H.IsIndepSet (S : Set (Fin m))) :
    indepPowerVec K S ∈ shortTermFeasibleSet K 1 ∧
      shortTermSLqPObj m (graphChannel K H L) L (indepPowerVec K S) =
        (S.card : ℝ) * Real.log (1 + 1 / L) := by
  refine ⟨indepPowerVec_mem_shortTermFeasibleSet K S, ?_⟩
  rw [shortTermSLqPObj_eq_edgeGraphSumRate hmK H hL (indepPowerVec_mem_shortTermFeasibleSet K S)
    (fun k hk ↦ by simp [indepPowerVec_apply, hk])]
  have hedge : (fun u : Fin m ↦ indepPowerVec K S ⟨K - m + u.val, by omega⟩) =
      fun u : Fin m ↦ if u ∈ S then 1 else 0 := by
    ext u
    have hidx : (⟨K - m + u.val - (K - m), by omega⟩ : Fin m) = u := Fin.ext (by simp)
    rw [indepPowerVec_apply]; split_ifs <;> simp_all
  rw [hedge, edgeGraphSumRate_indepSet L hS]

/-- Witness that on the connected $2$-vertex complete graph
$\top : \mathrm{SimpleGraph}\,(\mathrm{Fin}\,2)$ with $L = 3 > 2$, at $y = (1/2, 0) \in [0, 1]^2$,
the second derivative of $t \mapsto \mathrm{edgeGraphSumRate}\,\top\,3\,(t, 0)$ at $t = 1/2$
equals $-(1 / (1/2 + 3)^2) < 0$. -/
theorem edgeGraphSumRate_secondDeriv_neg_witness :
    (⊤ : SimpleGraph (Fin 2)).Connected ∧
      ![(1 / 2 : ℝ), 0] ∈ Set.pi Set.univ (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) ∧
      deriv (deriv (fun t : ℝ ↦ edgeGraphSumRate (⊤ : SimpleGraph (Fin 2)) 3 ![t, 0])) (1 / 2) =
        -(1 / (1 / 2 + 3 : ℝ) ^ 2) ∧
      deriv (deriv (fun t : ℝ ↦ edgeGraphSumRate (⊤ : SimpleGraph (Fin 2)) 3 ![t, 0])) (1 / 2) <
        0 := by
  have hd2_val :
      deriv (deriv (fun t : ℝ ↦ edgeGraphSumRate (⊤ : SimpleGraph (Fin 2)) 3 ![t, 0])) (1 / 2) =
        -(1 / (1 / 2 + 3 : ℝ) ^ 2) := by
    have hfun : (fun t : ℝ ↦ edgeGraphSumRate (⊤ : SimpleGraph (Fin 2)) 3 ![t, 0]) =
        fun t : ℝ ↦ Real.log (1 + t / 3) := by
      ext t; rw [edgeGraphSumRate_eq_sum, Fin.sum_univ_two]
      rw [show Finset.univ.filter (fun v : Fin 2 ↦ (⊤ : SimpleGraph (Fin 2)).Adj v 0) = {1} by
          decide,
        show Finset.univ.filter (fun v : Fin 2 ↦ (⊤ : SimpleGraph (Fin 2)).Adj v 1) = {0} by
          decide]
      simp
    rw [hfun]
    have hd1_eq : Filter.EventuallyEq (nhds (1 / 2 : ℝ))
        (deriv (fun t : ℝ ↦ Real.log (1 + t / 3))) (fun t : ℝ ↦ (t + 3)⁻¹) := by
      filter_upwards [Ioi_mem_nhds (by norm_num : (-3 : ℝ) < 1 / 2)] with t ht
      have ht_pos : 0 < t + 3 := by simp only [Set.mem_Ioi] at ht; linarith
      have h3t : 3 + t ≠ 0 := by linarith
      have harg_pos : 0 < 1 + t / 3 := by linarith
      have hlin : HasDerivAt (fun s : ℝ ↦ 1 + s / 3) (1 / 3) t := by
        simpa using (hasDerivAt_id t).div_const (3 : ℝ) |>.const_add 1
      rw [(hlin.log harg_pos.ne').deriv]
      field_simp [ht_pos.ne', h3t, harg_pos.ne']; ring
    rw [hd1_eq.deriv_eq]
    have hlin : HasDerivAt (fun t : ℝ ↦ t + 3) 1 (1 / 2 : ℝ) := by
      simpa using (hasDerivAt_id (1 / 2 : ℝ)).add_const (3 : ℝ)
    have hd2' : HasDerivAt (fun t : ℝ ↦ (t + 3)⁻¹) (-(1 / (1 / 2 + 3 : ℝ) ^ 2)) (1 / 2) := by
      convert hlin.inv (by norm_num : (1 / 2 : ℝ) + 3 ≠ 0) using 1; ring
    exact hd2'.deriv
  refine ⟨SimpleGraph.Connected.mk fun u v ↦ ?_, fun u _ ↦ by fin_cases u <;> norm_num,
    hd2_val, by rw [hd2_val]; norm_num⟩
  fin_cases u <;> fin_cases v
  · exact SimpleGraph.Reachable.refl _
  · exact SimpleGraph.Adj.reachable (by decide)
  · exact SimpleGraph.Adj.reachable (by decide)
  · exact SimpleGraph.Reachable.refl _

private lemma not_le_of_hasDerivAt_zero_pos {φ φ₁ : ℝ → ℝ} {t₀ φ₂ : ℝ}
    (ht0 : 0 < t₀) (ht1 : t₀ < 1) (hmax : ∀ t ∈ Set.Icc (0 : ℝ) 1, φ t ≤ φ t₀)
    (hd1 : ∀ t, 0 < t → HasDerivAt φ (φ₁ t) t)
    (hz : φ₁ t₀ = 0) (hd2 : HasDerivAt φ₁ φ₂ t₀) (hpos : 0 < φ₂) : False := by
  obtain ⟨r, hr, hball⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp hd2.tendsto_slope_zero_right φ₂ hpos
  let δ : ℝ := min (r / 2) ((1 - t₀) / 2)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
  have htδ_lt1 : t₀ + δ < 1 := by linarith [min_le_right (r / 2) ((1 - t₀) / 2)]
  have hcont : ContinuousOn φ (Set.Icc t₀ (t₀ + δ)) := fun s hs ↦
    (hd1 s (lt_of_lt_of_le ht0 hs.1)).continuousAt.continuousWithinAt
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope φ φ₁ (a := t₀) (b := t₀ + δ)
    (by linarith) hcont (fun s hs ↦ hd1 s (lt_trans ht0 hs.1))
  have hξ_sub_pos : 0 < ξ - t₀ := by linarith [hξ.1]
  have hξ_dist : dist (ξ - t₀) 0 < r := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hξ_sub_pos]
    linarith [hξ.2, min_le_left (r / 2) ((1 - t₀) / 2)]
  have hnear := hball hξ_sub_pos hξ_dist
  rw [Real.dist_eq, hz, sub_zero, show t₀ + (ξ - t₀) = ξ by ring, smul_eq_mul] at hnear
  have hmul_pos : 0 < (ξ - t₀)⁻¹ * φ₁ ξ := by linarith [(abs_lt.mp hnear).1]
  have hφ₁_pos : 0 < φ₁ ξ := by
    by_contra hle; push Not at hle
    linarith [mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr hξ_sub_pos).le hle]
  have hdiv_nonpos : (φ (t₀ + δ) - φ t₀) / (t₀ + δ - t₀) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith [hmax (t₀ + δ) ⟨by linarith, htδ_lt1.le⟩])
      (by linarith)
  linarith

/-- Binary extreme-point optimality of `edgeGraphSumRate`: for every simple graph $H$ on $m \ge 2$
vertices and any $L > m$, every global maximizer $y \in [0, 1]^m$ of `edgeGraphSumRate H L` on
$[0, 1]^m$ is binary ($y_k \in \{0, 1\}$ for all $k$). -/
theorem isMaxOn_edgeGraphSumRate_binary {m : ℕ} {H : SimpleGraph (Fin m)} {L : ℝ}
    (hm : 2 ≤ m) (hL : (m : ℝ) < L) {y : Fin m → ℝ}
    (hy : y ∈ Set.pi Set.univ fun _ : Fin m ↦ Set.Icc (0 : ℝ) 1)
    (hmax : IsMaxOn (edgeGraphSumRate H L) (Set.pi Set.univ fun _ : Fin m ↦ Set.Icc (0 : ℝ) 1)
      y) :
    ∀ k : Fin m, y k = 0 ∨ y k = 1 := by
  classical
  have hm_real : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hL0 : 0 < L := by linarith
  intro k
  obtain ⟨hy0, hy1⟩ := hy k (Set.mem_univ k)
  by_contra hnot_bin; push Not at hnot_bin
  have hk0 : 0 < y k := lt_of_le_of_ne hy0 hnot_bin.1.symm
  have hk1 : y k < 1 := lt_of_le_of_ne hy1 hnot_bin.2
  let a : ℝ := L * (m : ℝ) ^ 2
  have ha_pos : 0 < a := by positivity
  let D_k : ℝ := L + a * ∑ v ∈ Finset.univ.filter (fun v ↦ H.Adj v k), y v
  have hDk_ge : L ≤ D_k := by
    have hs := Finset.sum_nonneg fun v (_ : v ∈ Finset.univ.filter (fun v ↦ H.Adj v k)) ↦
      (hy v (Set.mem_univ v)).1
    nlinarith
  have hDk_pos : 0 < D_k := lt_of_lt_of_le hL0 hDk_ge
  let C_u : Fin m → ℝ := fun u ↦
    L + a * ∑ v ∈ (Finset.univ.filter (fun v ↦ H.Adj v u)).erase k, y v
  have hCu_pos : ∀ u, 0 < C_u u := fun u ↦ by
    have hs := Finset.sum_nonneg
      fun v (_ : v ∈ (Finset.univ.filter (fun v ↦ H.Adj v u)).erase k) ↦
        (hy v (Set.mem_univ v)).1
    exact lt_of_lt_of_le hL0 (by dsimp [C_u]; nlinarith)
  let E_u : Fin m → ℝ := fun u ↦ C_u u + a * y k
  let N_k : Finset (Fin m) := Finset.univ.filter (fun u ↦ H.Adj k u)
  let R_k : Finset (Fin m) := (Finset.univ.erase k).filter (fun u ↦ ¬ H.Adj k u)
  let c_rest : ℝ := ∑ u ∈ R_k,
    Real.log (1 + y u / (L + a * ∑ v ∈ Finset.univ.filter (fun v ↦ H.Adj v u), y v))
  let φ : ℝ → ℝ := fun t ↦ edgeGraphSumRate H L (Function.update y k t)
  let ψ : ℝ → ℝ := fun t ↦
    (Real.log (t + D_k) - Real.log D_k) +
      (∑ u ∈ N_k, (Real.log (y u + (C_u u + a * t)) - Real.log (C_u u + a * t))) + c_rest
  have hφ_eq_ψ : ∀ t : ℝ, 0 < t → φ t = ψ t := by
    intro t ht; dsimp [φ, ψ]
    rw [edgeGraphSumRate_eq_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ k),
      ← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase k) (fun u ↦ H.Adj k u)]
    have hNk_eq : (Finset.univ.erase k).filter (fun u ↦ H.Adj k u) = N_k := by
      ext u; by_cases huk : u = k <;> simp [N_k, huk]
    rw [hNk_eq]
    have hterm_k : Real.log (1 + Function.update y k t k /
        (L + L * (m : ℝ) ^ 2 * ∑ v ∈ Finset.univ.filter (fun v ↦ H.Adj v k),
          Function.update y k t v)) = Real.log (t + D_k) - Real.log D_k := by
      have hsum_k : ∑ v ∈ Finset.univ.filter (fun v ↦ H.Adj v k), Function.update y k t v =
          ∑ v ∈ Finset.univ.filter (fun v ↦ H.Adj v k), y v :=
        Finset.sum_congr rfl fun v hv ↦ Function.update_of_ne (Finset.mem_filter.mp hv).2.ne _ _
      rw [Function.update_self, hsum_k]
      change Real.log (1 + t / D_k) = Real.log (t + D_k) - Real.log D_k
      rw [show 1 + t / D_k = (t + D_k) / D_k by field_simp [hDk_pos.ne']; ring,
        Real.log_div (by linarith) hDk_pos.ne']
    have hterm_Nk : ∑ u ∈ N_k, Real.log (1 + Function.update y k t u /
        (L + L * (m : ℝ) ^ 2 * ∑ v ∈ Finset.univ.filter (fun v ↦ H.Adj v u),
          Function.update y k t v)) =
        ∑ u ∈ N_k, (Real.log (y u + (C_u u + a * t)) - Real.log (C_u u + a * t)) := by
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      have hadj : H.Adj k u := (Finset.mem_filter.mp hu).2
      have hk_mem : k ∈ Finset.univ.filter (fun v ↦ H.Adj v u) := by simp [hadj]
      have hsum_u : ∑ v ∈ Finset.univ.filter (fun v ↦ H.Adj v u), Function.update y k t v =
          t + ∑ v ∈ (Finset.univ.filter (fun v ↦ H.Adj v u)).erase k, y v := by
        rw [← Finset.add_sum_erase _ _ hk_mem, Function.update_self]
        exact congrArg (t + ·) (Finset.sum_congr rfl fun v hv ↦
          Function.update_of_ne (Finset.mem_erase.mp hv).1 _ _)
      rw [Function.update_of_ne hadj.ne', hsum_u, show L + L * (m : ℝ) ^ 2 *
          (t + ∑ v ∈ (Finset.univ.filter (fun v ↦ H.Adj v u)).erase k, y v) = C_u u + a * t by
        dsimp [C_u, a]; ring]
      have hCu_t_pos : 0 < C_u u + a * t := by have := hCu_pos u; positivity
      have hyu_nonneg : 0 ≤ y u := (hy u (Set.mem_univ u)).1
      rw [show 1 + y u / (C_u u + a * t) = (y u + (C_u u + a * t)) / (C_u u + a * t) by
        field_simp [hCu_t_pos.ne']; ring, Real.log_div (by linarith) hCu_t_pos.ne']
    have hterm_Rk : ∑ u ∈ R_k, Real.log (1 + Function.update y k t u /
        (L + L * (m : ℝ) ^ 2 * ∑ v ∈ Finset.univ.filter (fun v ↦ H.Adj v u),
          Function.update y k t v)) = c_rest :=
      Finset.sum_congr rfl fun u hu ↦ by
        have hu_mem := Finset.mem_filter.mp hu
        have hu_ne : u ≠ k := (Finset.mem_erase.mp hu_mem.1).1
        have hsum_u : ∑ v ∈ Finset.univ.filter (fun v ↦ H.Adj v u), Function.update y k t v =
            ∑ v ∈ Finset.univ.filter (fun v ↦ H.Adj v u), y v :=
          Finset.sum_congr rfl fun v hv ↦ Function.update_of_ne
            (fun hvk ↦ hu_mem.2 (by have hadj := (Finset.mem_filter.mp hv).2; rwa [← hvk])) _ _
        rw [Function.update_of_ne hu_ne, hsum_u]
    rw [hterm_k, hterm_Nk, show (Finset.univ.erase k).filter (fun u ↦ ¬ H.Adj k u) = R_k from rfl,
      hterm_Rk, add_assoc]
  let φ₁ : ℝ → ℝ := fun t ↦
    (t + D_k)⁻¹ + ∑ u ∈ N_k, (a * (y u + (C_u u + a * t))⁻¹ - a * (C_u u + a * t)⁻¹)
  have hd1 : ∀ t : ℝ, 0 < t → HasDerivAt φ (φ₁ t) t := fun t ht ↦ by
    have hd_k : HasDerivAt (fun s ↦ Real.log (s + D_k) - Real.log D_k) ((t + D_k)⁻¹) t := by
      have hlin : HasDerivAt (fun s ↦ s + D_k) 1 t := by simpa using (hasDerivAt_id t).add_const D_k
      simpa [one_div] using (hlin.log (by linarith : t + D_k ≠ 0)).sub_const (Real.log D_k)
    have hd_Nk : HasDerivAt
        (fun s ↦ ∑ u ∈ N_k, (Real.log (y u + (C_u u + a * s)) - Real.log (C_u u + a * s)))
        (∑ u ∈ N_k, (a * (y u + (C_u u + a * t))⁻¹ - a * (C_u u + a * t)⁻¹)) t :=
      HasDerivAt.fun_sum fun u _ ↦ by
        have hCu_t_pos : 0 < C_u u + a * t := by have := hCu_pos u; positivity
        have hyu_nonneg : 0 ≤ y u := (hy u (Set.mem_univ u)).1
        have hlin1 : HasDerivAt (fun s ↦ C_u u + a * s) a t := by
          simpa using ((hasDerivAt_id t).const_mul a).const_add (C_u u)
        have hlin2 : HasDerivAt (fun s ↦ y u + (C_u u + a * s)) a t := by
          simpa using hlin1.const_add (y u)
        have hsub := (hlin2.log (by linarith)).sub (hlin1.log hCu_t_pos.ne')
        rw [div_eq_mul_inv, div_eq_mul_inv] at hsub
        exact hsub.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by simp)
    refine ((hd_k.add hd_Nk).add_const c_rest).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht] with s hs
    simpa [ψ, Pi.add_apply] using hφ_eq_ψ s hs
  have hmax_φ : ∀ t ∈ Set.Icc (0 : ℝ) 1, φ t ≤ φ (y k) := fun t ht ↦ by
    have hupd_mem : Function.update y k t ∈
        Set.pi Set.univ (fun _ : Fin m ↦ Set.Icc (0 : ℝ) 1) := fun u _ ↦ by
      by_cases huk : u = k
      · subst huk; simpa using ht
      · rw [Function.update_of_ne huk]; exact hy u (Set.mem_univ u)
    simpa [φ, Function.update_eq_self] using hmax hupd_mem
  have hz : φ₁ (y k) = 0 :=
    IsLocalMax.hasDerivAt_eq_zero (Filter.eventually_of_mem (Icc_mem_nhds hk0 hk1) hmax_φ)
      (hd1 (y k) hk0)
  let φ₂ : ℝ :=
    -1 / (y k + D_k) ^ 2 + ∑ u ∈ N_k, (a * (-a / (y u + E_u u) ^ 2) - a * (-a / E_u u ^ 2))
  have hd2 : HasDerivAt φ₁ φ₂ (y k) := by
    have hlin_k : HasDerivAt (fun s ↦ s + D_k) 1 (y k) := by
      simpa using (hasDerivAt_id (y k)).add_const D_k
    have hd2_sum : HasDerivAt
        (fun s ↦ ∑ u ∈ N_k, (a * (y u + (C_u u + a * s))⁻¹ - a * (C_u u + a * s)⁻¹))
        (∑ u ∈ N_k, (a * (-a / (y u + E_u u) ^ 2) - a * (-a / E_u u ^ 2))) (y k) :=
      HasDerivAt.fun_sum fun u _ ↦ by
        have hEu_pos : 0 < E_u u := by have := hCu_pos u; dsimp [E_u]; positivity
        have hyu_nonneg : 0 ≤ y u := (hy u (Set.mem_univ u)).1
        have hlin1 : HasDerivAt (fun s ↦ C_u u + a * s) a (y k) := by
          simpa using ((hasDerivAt_id (y k)).const_mul a).const_add (C_u u)
        have hlin2 : HasDerivAt (fun s ↦ y u + (C_u u + a * s)) a (y k) := by
          simpa using hlin1.const_add (y u)
        exact (((hlin2.inv (by dsimp [E_u] at hEu_pos; linarith)).const_mul a).sub
          ((hlin1.inv hEu_pos.ne').const_mul a)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ ↦ by simp)
    exact ((hlin_k.inv (by linarith)).add hd2_sum).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ by simp [φ₁])
  have hpos_φ₂ : 0 < φ₂ := by
    let α : Fin m → ℝ := fun u ↦ a * y u / (E_u u * (y u + E_u u))
    have hα_nonneg : ∀ u, 0 ≤ α u := fun u ↦ by
      have hEu_pos : 0 < E_u u := by have := hCu_pos u; dsimp [E_u]; positivity
      have hyu_nonneg : 0 ≤ y u := (hy u (Set.mem_univ u)).1
      exact div_nonneg (mul_nonneg ha_pos.le hyu_nonneg) (mul_nonneg hEu_pos.le (by linarith))
    have hsum_α : ∑ u ∈ N_k, α u = (y k + D_k)⁻¹ := by
      have h1 : ∑ u ∈ N_k, (a * (y u + E_u u)⁻¹ - a * (E_u u)⁻¹) = ∑ u ∈ N_k, (-α u) :=
        Finset.sum_congr rfl fun u _ ↦ by
          have hEu_pos : 0 < E_u u := by have := hCu_pos u; dsimp [E_u]; positivity
          have hyEu_pos : 0 < y u + E_u u := by have := (hy u (Set.mem_univ u)).1; linarith
          dsimp [α]; field_simp [hEu_pos.ne', hyEu_pos.ne']; ring
      have hz' : (y k + D_k)⁻¹ + ∑ u ∈ N_k, (a * (y u + E_u u)⁻¹ - a * (E_u u)⁻¹) = 0 := hz
      rw [h1, Finset.sum_neg_distrib] at hz'; linarith
    have hsum_term : (∑ u ∈ N_k, α u) * (1 / (m : ℝ)) ≤
        ∑ u ∈ N_k, (a * (-a / (y u + E_u u) ^ 2) - a * (-a / E_u u ^ 2)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun u hu ↦ ?_
      have hadj : H.Adj k u := (Finset.mem_filter.mp hu).2
      have hEu_eq : E_u u = L + a * ∑ v ∈ Finset.univ.filter (fun v ↦ H.Adj v u), y v := by
        have hk_mem : k ∈ Finset.univ.filter (fun v ↦ H.Adj v u) := by simp [hadj]
        dsimp [E_u, C_u]; rw [← Finset.add_sum_erase _ _ hk_mem]; ring
      have hEu_le : E_u u ≤ L * (m : ℝ) ^ 3 := by
        rw [hEu_eq]
        have hsub : Finset.univ.filter (fun v ↦ H.Adj v u) ⊆ Finset.univ.erase u := fun v hv ↦
          Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hv).2.ne, Finset.mem_univ v⟩
        have hsum_le : ∑ v ∈ Finset.univ.filter (fun v ↦ H.Adj v u), y v ≤ (m : ℝ) - 1 := by
          have h1 : ∑ v ∈ Finset.univ.filter (fun v ↦ H.Adj v u), y v ≤
              ∑ _v ∈ Finset.univ.filter (fun v ↦ H.Adj v u), (1 : ℝ) :=
            Finset.sum_le_sum fun v _ ↦ (hy v (Set.mem_univ v)).2
          have h2 : ((Finset.univ.filter (fun v ↦ H.Adj v u)).card : ℝ) ≤
              ((Finset.univ.erase u).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
          have hcard : ((Finset.univ.erase u).card : ℝ) = (m : ℝ) - 1 := by
            rw [show (Finset.univ.erase u).card = m - 1 by simp, Nat.cast_sub (by omega)]; simp
          simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h1; linarith
        dsimp [a]; nlinarith [sq_nonneg ((m : ℝ) - 2)]
      have hEu_pos : 0 < E_u u := by have := hCu_pos u; dsimp [E_u]; positivity
      have hyEu_pos : 0 < y u + E_u u := by have := (hy u (Set.mem_univ u)).1; linarith
      have hfactor : a * (-a / (y u + E_u u) ^ 2) - a * (-a / E_u u ^ 2) =
          α u * (a / E_u u + a / (y u + E_u u)) := by
        dsimp [α]; field_simp [hEu_pos.ne', hyEu_pos.ne']; ring
      rw [hfactor]
      have ha_div_ge : 1 / (m : ℝ) ≤ a / E_u u := by
        have hm_pos : (0 : ℝ) < m := by linarith
        calc
          1 / (m : ℝ) = a / (L * (m : ℝ) ^ 3) := by dsimp [a]; field_simp [hL0.ne', hm_pos.ne']
          _ ≤ a / E_u u := div_le_div_of_nonneg_left ha_pos.le hEu_pos hEu_le
      have hpos2 : 0 ≤ a / (y u + E_u u) := by positivity
      exact mul_le_mul_of_nonneg_left (by linarith) (hα_nonneg u)
    rw [hsum_α] at hsum_term
    have hinv_pos : 0 < (y k + D_k)⁻¹ := inv_pos.mpr (by linarith)
    have hinv_lt : (y k + D_k)⁻¹ < 1 / (m : ℝ) := by
      rw [← one_div]; exact one_div_lt_one_div_of_lt (by linarith) (by linarith)
    have hstrict := mul_lt_mul_of_pos_left hinv_lt hinv_pos
    have hsq_eq : -1 / (y k + D_k) ^ 2 = -((y k + D_k)⁻¹ * (y k + D_k)⁻¹) := by
      field_simp [(by linarith : y k + D_k ≠ 0)]
    dsimp [φ₂]; linarith
  exact not_le_of_hasDerivAt_zero_pos hk0 hk1 hmax_φ hd1 hz hd2 hpos_φ₂

/-- Witness that on any maximum independent set $S$ of $H$, `edgeGraphSumRate` equals
`H.indepNum * log(1 + 1 / L)` (attaining equality rather than strict inequality). -/
theorem edgeGraphSumRate_indepNum_witness {m : ℕ} (H : SimpleGraph (Fin m)) (L : ℝ) :
    ∃ S : Finset (Fin m), H.IsIndepSet (S : Set (Fin m)) ∧ S.card = H.indepNum ∧
      edgeGraphSumRate H L (fun u ↦ if u ∈ S then 1 else 0) =
        (H.indepNum : ℝ) * Real.log (1 + 1 / L) := by
  obtain ⟨S, hS⟩ := H.exists_isNIndepSet_indepNum
  exact ⟨S, hS.isIndepSet, hS.card_eq, by rw [edgeGraphSumRate_indepSet L hS.isIndepSet,
    hS.card_eq]⟩

/-- Strict gap for non-independent binary supports: for every simple graph $H$ on $m \ge 2$
vertices, any $L > m$, and any subset $S \subseteq \mathrm{Fin}\,m$ that is not an independent set
in $H$, `edgeGraphSumRate H L` at the indicator of $S$ is strictly less than
`H.indepNum * log(1 + 1 / L)`. -/
theorem edgeGraphSumRate_lt_of_not_isIndepSet {m : ℕ} {H : SimpleGraph (Fin m)} {L : ℝ}
    (hm : 2 ≤ m) (hL : (m : ℝ) < L) {S : Finset (Fin m)} (hS : ¬ H.IsIndepSet (S : Set (Fin m))) :
    edgeGraphSumRate H L (fun u ↦ if u ∈ S then 1 else 0) <
      (H.indepNum : ℝ) * Real.log (1 + 1 / L) := by
  classical
  have hm_real : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hL0 : 0 < L := by linarith
  obtain ⟨u₀, hu₀S, v₀, hv₀S, hadj₀⟩ : ∃ u₀ ∈ S, ∃ v₀ ∈ S, H.Adj u₀ v₀ := by
    by_contra hall; push Not at hall; exact hS fun u hu v hv _ hadj ↦ hall u hu v hv hadj
  let S_iso : Finset (Fin m) := S.filter fun u ↦ ∀ v ∈ S, ¬ H.Adj u v
  have hu₀_not : u₀ ∉ S_iso := fun h ↦ (Finset.mem_filter.mp h).2 v₀ hv₀S hadj₀
  have hindep_ins : H.IsIndepSet ((insert u₀ S_iso : Finset (Fin m)) : Set (Fin m)) := by
    intro x hx y hy hne hadj
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
    rcases hx with rfl | hx_iso
    · rcases hy with rfl | hy_iso
      · exact hne rfl
      · exact (Finset.mem_filter.mp hy_iso).2 x hu₀S hadj.symm
    · exact (Finset.mem_filter.mp hx_iso).2 y
        (by rcases hy with rfl | hy_iso; exacts [hu₀S, (Finset.mem_filter.mp hy_iso).1]) hadj
  have hcard_le : S_iso.card + 1 ≤ H.indepNum := by
    simpa [Finset.card_insert_of_notMem hu₀_not] using hindep_ins.card_le_indepNum
  rw [edgeGraphSumRate_eq_sum]
  let term : Fin m → ℝ := fun u ↦
    Real.log (1 + (if u ∈ S then (1 : ℝ) else 0) /
      (L + L * (m : ℝ) ^ 2 *
        ∑ v ∈ Finset.univ.filter (fun v ↦ H.Adj v u), (if v ∈ S then (1 : ℝ) else 0)))
  have hsum_S : ∑ u : Fin m, term u = ∑ u ∈ S, term u :=
    (Finset.sum_subset (Finset.subset_univ S) fun u _ hu_not ↦ by simp [term, hu_not]).symm
  rw [show (∑ u : Fin m, _) = ∑ u : Fin m, term u from rfl, hsum_S,
    ← Finset.sum_filter_add_sum_filter_not S (fun u ↦ ∀ v ∈ S, ¬ H.Adj u v)]
  have hsum_iso : ∑ u ∈ S_iso, term u = (S_iso.card : ℝ) * Real.log (1 + 1 / L) := by
    have hcongr : ∀ u ∈ S_iso, term u = Real.log (1 + 1 / L) := fun u hu ↦ by
      obtain ⟨huS, hiso⟩ := Finset.mem_filter.mp hu
      have hz : ∑ v ∈ Finset.univ.filter (fun v ↦ H.Adj v u),
          (if v ∈ S then (1 : ℝ) else 0) = 0 := Finset.sum_eq_zero fun v hv ↦ by
        simp [show v ∉ S from fun hvS ↦ hiso v hvS (Finset.mem_filter.mp hv).2.symm]
      dsimp [term]; rw [hz]; simp [huS]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
  let S_bad := S.filter fun u ↦ ¬ ∀ v ∈ S, ¬ H.Adj u v
  have hsum_bad : ∑ u ∈ S_bad, term u ≤ (m : ℝ) / (L * (1 + (m : ℝ) ^ 2)) := by
    have hub : ∀ u ∈ S_bad, term u ≤ 1 / (L * (1 + (m : ℝ) ^ 2)) := fun u hu ↦ by
      obtain ⟨huS, hnot_iso⟩ := Finset.mem_filter.mp hu
      push Not at hnot_iso; obtain ⟨v₁, hv₁S, hadj₁⟩ := hnot_iso
      have hdeg_ge1 : (1 : ℝ) ≤ ∑ v ∈ Finset.univ.filter (fun v ↦ H.Adj v u),
          (if v ∈ S then (1 : ℝ) else 0) := by
        simpa [hv₁S] using Finset.single_le_sum (f := fun v ↦ if v ∈ S then (1 : ℝ) else 0)
          (fun v _ ↦ by split_ifs <;> norm_num)
          (by simp [hadj₁.symm] : v₁ ∈ Finset.univ.filter (fun v ↦ H.Adj v u))
      have hLm2_nonneg : 0 ≤ L * (m : ℝ) ^ 2 := by positivity
      have hD_ge : L * (1 + (m : ℝ) ^ 2) ≤ L + L * (m : ℝ) ^ 2 *
          ∑ v ∈ Finset.univ.filter (fun v ↦ H.Adj v u), (if v ∈ S then (1 : ℝ) else 0) := by
        nlinarith
      have hLm_pos : 0 < L * (1 + (m : ℝ) ^ 2) := by positivity
      have hD_pos := lt_of_lt_of_le hLm_pos hD_ge
      have hterm_le_log : term u ≤ Real.log (1 + 1 / (L * (1 + (m : ℝ) ^ 2))) := by
        dsimp [term]; simp only [huS, ↓reduceIte]
        exact Real.log_le_log (by positivity)
          (by linarith [one_div_le_one_div_of_le hLm_pos hD_ge])
      linarith [Real.log_le_sub_one_of_pos (x := 1 + 1 / (L * (1 + (m : ℝ) ^ 2))) (by positivity)]
    have h1 := Finset.sum_le_sum hub; simp only [Finset.sum_const, nsmul_eq_mul] at h1
    have hcard_m : (S_bad.card : ℝ) ≤ m := by
      exact_mod_cast (S_bad.card_le_univ.trans_eq (Fintype.card_fin m))
    calc
      ∑ u ∈ S_bad, term u ≤ (S_bad.card : ℝ) * (1 / (L * (1 + (m : ℝ) ^ 2))) := h1
      _ ≤ (m : ℝ) * (1 / (L * (1 + (m : ℝ) ^ 2))) :=
        mul_le_mul_of_nonneg_right hcard_m (by positivity)
      _ = (m : ℝ) / (L * (1 + (m : ℝ) ^ 2)) := by ring
  have hlog_lb : 1 / (L + 1) ≤ Real.log (1 + 1 / L) := by
    have h := Real.log_le_sub_one_of_pos (x := L / (L + 1)) (by positivity)
    have hinv : L / (L + 1) = (1 + 1 / L)⁻¹ := by field_simp [hL0.ne']
    rw [hinv, Real.log_inv] at h
    have hsub : (1 + 1 / L)⁻¹ - 1 = -(1 / (L + 1)) := by
      rw [← hinv]; field_simp [(by linarith : L + 1 ≠ 0)]; ring
    linarith
  have hstrict_frac : (m : ℝ) / (L * (1 + (m : ℝ) ^ 2)) < 1 / (L + 1) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith [sq_nonneg ((m : ℝ) - 2)]
  have hlog_pos : 0 ≤ Real.log (1 + 1 / L) := by
    linarith [show (0 : ℝ) < 1 / (L + 1) by positivity]
  have hcard_cast : (S_iso.card : ℝ) + 1 ≤ (H.indepNum : ℝ) := by exact_mod_cast hcard_le
  change (∑ u ∈ S_iso, term u) + ∑ u ∈ S_bad, term u < _
  rw [hsum_iso]
  calc
    (S_iso.card : ℝ) * Real.log (1 + 1 / L) + ∑ u ∈ S_bad, term u
      < ((S_iso.card : ℝ) + 1) * Real.log (1 + 1 / L) := by linarith
    _ ≤ (H.indepNum : ℝ) * Real.log (1 + 1 / L) :=
      mul_le_mul_of_nonneg_right hcard_cast hlog_pos

private lemma edgeGraphSumRate_le_indepNum {m : ℕ} {H : SimpleGraph (Fin m)} {L : ℝ}
    (hm : 2 ≤ m) (hL : (m : ℝ) < L) {y : Fin m → ℝ}
    (hy : y ∈ Set.pi Set.univ fun _ : Fin m ↦ Set.Icc (0 : ℝ) 1) :
    edgeGraphSumRate H L y ≤ (H.indepNum : ℝ) * Real.log (1 + 1 / L) := by
  classical
  have hm_real : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hL0 : 0 < L := by linarith
  let B : Set (Fin m → ℝ) := Set.pi Set.univ fun _ : Fin m ↦ Set.Icc (0 : ℝ) 1
  have hB_eq : shortTermFeasibleSet m 1 = B := shortTermFeasibleSet_eq_pi_Icc m 1
  have hcont : ContinuousOn (edgeGraphSumRate H L) B :=
    (hB_eq ▸ continuousOn_shortTermSLqPObj_graph m (graphChannel m H L) hL0 1).congr fun z hz ↦ by
      simpa using (shortTermSLqPObj_eq_edgeGraphSumRate (le_refl m) H hL0 (hB_eq.symm ▸ hz)
        (by simp)).symm
  obtain ⟨yStar, hyStar_mem, hyStar_max⟩ :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).exists_isMaxOn ⟨y, hy⟩ hcont
  have hbin := isMaxOn_edgeGraphSumRate_binary hm hL hyStar_mem hyStar_max
  let S : Finset (Fin m) := Finset.univ.filter fun u ↦ yStar u = 1
  have hyStar_eq : yStar = fun u ↦ if u ∈ S then 1 else 0 := by
    ext u; rcases hbin u with h0 | h1 <;> simp [S, *]
  have hy_le : edgeGraphSumRate H L y ≤ edgeGraphSumRate H L yStar := hyStar_max hy
  rw [hyStar_eq] at hy_le
  by_cases hS : H.IsIndepSet (S : Set (Fin m))
  · rw [edgeGraphSumRate_indepSet L hS] at hy_le
    have hcard : (S.card : ℝ) ≤ H.indepNum := by exact_mod_cast hS.card_le_indepNum
    exact hy_le.trans (mul_le_mul_of_nonneg_right hcard
      (Real.log_nonneg (by linarith [one_div_pos.mpr hL0])))
  · exact hy_le.trans (edgeGraphSumRate_lt_of_not_isIndepSet hm hL hS).le

/-- Exact attainment of the optimal short-term SLqP objective value on `graphChannel K H L`: for
every simple graph $H$ on $m \ge 2$ vertices with $m \le K$ and $L > m$, there exists a feasible
power allocation $p \in [0, 1]^K$ maximizing `shortTermSLqPObj m (graphChannel K H L) L` on
`shortTermFeasibleSet K 1` with optimal value `H.indepNum * log(1 + 1 / L)`. -/
theorem exists_isMaxOn_graphChannel_shortTermSLqPObj {K m : ℕ} (hm : 2 ≤ m) (hmK : m ≤ K)
    (H : SimpleGraph (Fin m)) {L : ℝ} (hL : (m : ℝ) < L) :
    ∃ p ∈ shortTermFeasibleSet K 1,
      IsMaxOn (shortTermSLqPObj m (graphChannel K H L) L) (shortTermFeasibleSet K 1) p ∧
        shortTermSLqPObj m (graphChannel K H L) L p =
          (H.indepNum : ℝ) * Real.log (1 + 1 / L) := by
  have hm_real : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hL0 : 0 < L := by linarith
  obtain ⟨S, hS⟩ := H.exists_isNIndepSet_indepNum
  obtain ⟨hp_mem, hp_val⟩ := shortTermSLqPObj_indepPowerVec hmK hL0 hS.isIndepSet
  rw [hS.card_eq] at hp_val
  refine ⟨indepPowerVec K S, hp_mem, fun q hq ↦ ?_, hp_val⟩
  rw [hp_val]
  have hclamp_mem := clampCenterPower_mem_shortTermFeasibleSet (m := m) hq
  have heq2 := shortTermSLqPObj_eq_edgeGraphSumRate hmK H hL0 hclamp_mem
    (fun k hk ↦ by simp [clampCenterPower_apply, hk])
  exact (shortTermSLqPObj_le_clampCenterPower hmK H hL0 hq).trans (heq2.trans_le
    (edgeGraphSumRate_le_indepNum hm hL fun u _ ↦
      (mem_shortTermFeasibleSet_iff.mp hclamp_mem) ⟨K - m + u.val, by omega⟩))

/-- Exact supremum of `shortTermSLqPObj m (graphChannel K H L) L` over `shortTermFeasibleSet K 1`
for $2 \le m \le K$ and $L > m$. -/
theorem sSup_graphChannel_shortTermSLqPObj {K m : ℕ} (hm : 2 ≤ m) (hmK : m ≤ K)
    (H : SimpleGraph (Fin m)) {L : ℝ} (hL : (m : ℝ) < L) :
    sSup (shortTermSLqPObj m (graphChannel K H L) L '' shortTermFeasibleSet K 1) =
      (H.indepNum : ℝ) * Real.log (1 + 1 / L) := by
  obtain ⟨p, hp, hmax, hval⟩ := exists_isMaxOn_graphChannel_shortTermSLqPObj hm hmK H hL
  exact IsGreatest.csSup_eq ⟨⟨p, hp, hval⟩, by rintro _ ⟨q, hq, rfl⟩; exact hval ▸ hmax hq⟩

/-- Equality biconditional between the optimal SLqP rate on `graphChannel K H L` and the
independence number of $H$ for $2 \le m \le K$ and $L > m$. -/
theorem sSup_graphChannel_eq_iff_indepNum {K m : ℕ} (hm : 2 ≤ m) (hmK : m ≤ K)
    (H : SimpleGraph (Fin m)) {L : ℝ} (hL : (m : ℝ) < L) (k : ℕ) :
    sSup (shortTermSLqPObj m (graphChannel K H L) L '' shortTermFeasibleSet K 1) =
        (k : ℝ) * Real.log (1 + 1 / L) ↔
      H.indepNum = k := by
  have hm_real : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hdiv : 0 < 1 / L := one_div_pos.mpr (by linarith)
  have hlog_pos : 0 < Real.log (1 + 1 / L) := Real.log_pos (by linarith)
  rw [sSup_graphChannel_shortTermSLqPObj hm hmK H hL, mul_eq_mul_right_iff]
  exact ⟨fun h ↦ Nat.cast_inj.mp (h.resolve_right hlog_pos.ne'), fun h ↦ Or.inl (by rw [h])⟩

/-- Decision-threshold biconditional: for $2 \le m \le K$ and $L > m$, a feasible power vector
$p \in [0, 1]^K$ achieves SLqP rate at least $k \log(1 + 1 / L)$ on `graphChannel K H L` if and
only if $k \le H.\mathrm{indepNum}$. -/
theorem exists_le_graphChannel_shortTermSLqPObj_iff_le_indepNum {K m : ℕ} (hm : 2 ≤ m)
    (hmK : m ≤ K) (H : SimpleGraph (Fin m)) {L : ℝ} (hL : (m : ℝ) < L) (k : ℕ) :
    (∃ p ∈ shortTermFeasibleSet K 1,
        (k : ℝ) * Real.log (1 + 1 / L) ≤
          shortTermSLqPObj m (graphChannel K H L) L p) ↔
      k ≤ H.indepNum := by
  have hm_real : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hdiv : 0 < 1 / L := one_div_pos.mpr (by linarith)
  have hlog_pos : 0 < Real.log (1 + 1 / L) := Real.log_pos (by linarith)
  obtain ⟨pStar, hpStar, hmax, hval⟩ := exists_isMaxOn_graphChannel_shortTermSLqPObj hm hmK H hL
  refine ⟨fun ⟨p, hp, hge⟩ ↦ ?_, fun hk ↦ ⟨pStar, hpStar, hval ▸ mul_le_mul_of_nonneg_right
    (by exact_mod_cast hk) hlog_pos.le⟩⟩
  exact_mod_cast le_of_mul_le_mul_right (hge.trans ((hmax hp).trans_eq hval)) hlog_pos

/-- Instantiation of the graph-to-channel reduction at percentile level $q \in (0, 100]$ with user
count $K = \lfloor 100 m / q \rfloor_+$ (`percentileNum K q = m`). -/
theorem graphChannel_percentile_floor_iff_le_indepNum {m : ℕ} (hm : 2 ≤ m) {q : ℝ}
    (hq0 : 0 < q) (hq100 : q ≤ 100) (H : SimpleGraph (Fin m)) {L : ℝ} (hL : (m : ℝ) < L)
    (k : ℕ) :
    let K := ⌊100 * (m : ℝ) / q⌋₊
    percentileNum K q = m ∧
      ((∃ p ∈ shortTermFeasibleSet K 1,
          (k : ℝ) * Real.log (1 + 1 / L) ≤
            shortTermSLqPObj (percentileNum K q) (graphChannel K H L) L p) ↔
        k ≤ H.indepNum) := by
  dsimp only
  obtain ⟨hmK, hperc⟩ := percentileNum_floor_witness (by omega : 1 ≤ m) hq0 hq100
  refine ⟨hperc, ?_⟩
  rw [hperc]
  exact exists_le_graphChannel_shortTermSLqPObj_iff_le_indepNum hm hmK H hL k

/-- Max-min boundary case ($m = 1$, $K \ge 1$, $L > 0$): every simple graph on $\mathrm{Fin}\,1$
is edgeless with independence number $1$, and the optimal SLqP objective value on
`graphChannel K H L` equals $1 \cdot \log(1 + 1 / L)$. -/
theorem graphChannel_minRate_special_case {K : ℕ} (hK : 1 ≤ K) (H : SimpleGraph (Fin 1))
    {L : ℝ} (hL : 0 < L) :
    H = ⊥ ∧ H.indepNum = 1 ∧
      sSup (shortTermSLqPObj 1 (graphChannel K H L) L '' shortTermFeasibleSet K 1) =
        1 * Real.log (1 + 1 / L) := by
  have hbot : H = ⊥ := by ext u v; fin_cases u; fin_cases v; simp
  have hindep : H.indepNum = 1 := by
    obtain ⟨S, hS⟩ := H.exists_isNIndepSet_indepNum
    have hle1 : H.indepNum ≤ 1 := hS.card_eq ▸ S.card_le_univ.trans_eq (Fintype.card_fin 1)
    have h1_indep : H.IsIndepSet ((Finset.univ : Finset (Fin 1)) : Set (Fin 1)) :=
      fun u _ v _ hne ↦ (hne (Subsingleton.elim u v)).elim
    have hge1 : 1 ≤ H.indepNum := by simpa using h1_indep.card_le_indepNum
    omega
  refine ⟨hbot, hindep, ?_⟩
  obtain ⟨hp_mem, hp_val⟩ := shortTermSLqPObj_indepPowerVec hK hL (H := H) (S := {0})
    (fun u _ v _ hne ↦ (hne (Subsingleton.elim u v)).elim)
  simp only [Finset.card_singleton, Nat.cast_one] at hp_val
  refine IsGreatest.csSup_eq ⟨⟨indepPowerVec K {0}, hp_mem, hp_val⟩, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  have hclamp_mem := clampCenterPower_mem_shortTermFeasibleSet (m := 1) hq
  have heq2 := shortTermSLqPObj_eq_edgeGraphSumRate hK H hL hclamp_mem
    (fun k hk ↦ by simp [clampCenterPower_apply, hk])
  have hedge_le : edgeGraphSumRate H L
      (fun u : Fin 1 ↦ clampCenterPower K 1 q ⟨K - 1 + u.val, by omega⟩) ≤
      1 * Real.log (1 + 1 / L) := by
    rw [hbot, edgeGraphSumRate_eq_sum, Fin.sum_univ_one,
      show Finset.univ.filter (fun v : Fin 1 ↦ (⊥ : SimpleGraph (Fin 1)).Adj v 0) = ∅ by decide]
    simp only [Fin.val_zero, add_zero, Finset.sum_empty, mul_zero, one_mul]
    have hq_mem := (mem_shortTermFeasibleSet_iff.mp hclamp_mem) ⟨K - 1, by omega⟩
    exact Real.log_le_log (by linarith [div_nonneg hq_mem.1 hL.le])
      (by linarith [div_le_div_of_nonneg_right hq_mem.2 hL.le])
  exact (shortTermSLqPObj_le_clampCenterPower hK H hL hq).trans (heq2.trans_le hedge_le)

end Papers.arxiv_2403_16344
