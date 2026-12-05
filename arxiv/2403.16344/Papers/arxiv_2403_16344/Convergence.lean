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

public import Papers.arxiv_2403_16344.MinorizationMaximization

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Convergence of QFT and LFT Alternating Maximization Algorithms (Section IV-B)

Formalizes Section IV-B (Algorithms 1–2 and Theorems 3, 4, and 7) of `arXiv:2403.16344v1` under
standard Lean axioms on top of the Appendix C non-smooth MM framework in
`Papers.arxiv_2403_16344.MinorizationMaximization`: step and orbit existence for both QFT and
LFT, monotone objective ascent, directional stationarity of cluster points, and an intended-domain
multiuser witness.

## Main declarations

- **Algorithm 1 (QFT), Theorem 3, & Theorem 4**:
  `Papers.arxiv_2403_16344.qftStepDomain`, `Papers.arxiv_2403_16344.IsQFTOrbit`,
  `Papers.arxiv_2403_16344.exists_qft_step`, `Papers.arxiv_2403_16344.exists_isQFTOrbit`,
  `Papers.arxiv_2403_16344.qft_iteration_chain`, `Papers.arxiv_2403_16344.qft_monotone`,
  `Papers.arxiv_2403_16344.qft_tendsto_obj`,
  `Papers.arxiv_2403_16344.qft_minorizing_inequalities`,
  `Papers.arxiv_2403_16344.qft_zero_boundary_counterexample`,
  `Papers.arxiv_2403_16344.qft_lowerDiniDeriv_eq`,
  `Papers.arxiv_2403_16344.qft_clusterPt_stationary`,
  `Papers.arxiv_2403_16344.qft_tendsto_stationary`.
- **Algorithm 2 (LFT), Theorem 7, & Multiuser Witness**:
  `Papers.arxiv_2403_16344.IsLFTOrbit`, `Papers.arxiv_2403_16344.continuousOn_lftMinorant`,
  `Papers.arxiv_2403_16344.exists_isLFTOrbit`,
  `Papers.arxiv_2403_16344.lft_lowerDiniDeriv_eq`,
  `Papers.arxiv_2403_16344.lft_convergence`,
  `Papers.arxiv_2403_16344.multiuser_qft_lft_nonvacuity_witness`.

## Source correspondence

- `bare_jrnl.tex` (`arXiv:2403.16344v1`, Section IV-B, lines
  639–759, and Appendix C, lines 1040–1063): `\label{QFTAlg}`,
  `\label{convergence_proof_line_1}`–`\label{convergence_proof_line_4}`, and
  `\label{minorizing_inequalities}`.

## Formalization Notes

In Theorem 4 (`\label{QFT_convergence}`, line 672) and Appendix C Condition 2 (lines 1033–1036
and 1058), the QFT auxiliary rate $\hat{r}_k(x_k, p)$ involves $\sqrt{A_k(p)} =
\sqrt{p_k |h_{k \to k}|^2}$, which is non-differentiable at the boundary $p_k = 0$ whenever
$h_{k \to k} \ne 0$: at $p = 0$, $x_{\mathrm{opt}}(0) = 0$ makes the QFT surrogate identically
$0$ (directional derivative $0$), whereas the true SLqP objective has positive directional
derivative along $\mathbf{1}$ (`qft_zero_boundary_counterexample`). Condition 2 and Theorem 4 hold
sharply at every cluster point $p^*$ with $\forall k,\, p^*_k > 0 \lor h_{k \to k} = 0$
(`qft_clusterPt_stationary`), while Theorem 7 (`lft_convergence`) holds unconditionally on the
entire box $[0, P_{\max}]^K$ including boundary points with $p_k = 0$.
-/

public section

namespace Papers.arxiv_2403_16344

open Filter Topology

private lemma continuousAt_log_comp' {X : Type*} [TopologicalSpace X] {g : X → ℝ} {x : X}
    (hg : ContinuousAt g x) (hne : g x ≠ 0) :
    ContinuousAt (fun z ↦ Real.log (g z)) x :=
  ContinuousAt.comp (g := Real.log) (f := g) (Real.continuousAt_log hne) hg

/-! ### 1. Algorithm 1 (QFT) Orbits, Theorem 3, and Theorem 4 -/

/-- Fixed-$x$ feasible power domain $\{ p \in \mathcal{P} \mid \forall k,\,
0 < \mathrm{qftInnerArg}(x, p)_k \}$ for the power-update step of Algorithm 1. -/
def qftStepDomain {K : ℕ} (h : Fin K → Fin K → ℂ) (σSq Pmax : ℝ) (x : Fin K → ℝ) :
    Set (Fin K → ℝ) :=
  {p ∈ shortTermFeasibleSet K Pmax | ∀ k, 0 < qftInnerArg h σSq x p k}

lemma qftStepDomain_def {K : ℕ} (h : Fin K → Fin K → ℂ) (σSq Pmax : ℝ) (x : Fin K → ℝ) :
    qftStepDomain h σSq Pmax x =
      {p ∈ shortTermFeasibleSet K Pmax | ∀ k, 0 < qftInnerArg h σSq x p k} := by rfl

@[simp]
theorem mem_qftStepDomain_iff {K : ℕ} {h : Fin K → Fin K → ℂ} {σSq Pmax : ℝ}
    {x p : Fin K → ℝ} :
    p ∈ qftStepDomain h σSq Pmax x ↔
      p ∈ shortTermFeasibleSet K Pmax ∧ ∀ k, 0 < qftInnerArg h σSq x p k := by rfl

/-- Exact trajectory specification for Algorithm 1 (QFT alternating maximization). -/
def IsQFTOrbit {K : ℕ} (m : ℕ) (h : Fin K → Fin K → ℂ) (σSq Pmax : ℝ)
    (x p : ℕ → Fin K → ℝ) : Prop :=
  p 0 ∈ shortTermFeasibleSet K Pmax ∧
    ∀ i, x (i + 1) = qftOptX h σSq (p i) ∧
      p (i + 1) ∈ qftStepDomain h σSq Pmax (x (i + 1)) ∧
      IsMaxOn (qftAuxObj m h σSq (x (i + 1))) (qftStepDomain h σSq Pmax (x (i + 1))) (p (i + 1))

lemma IsQFTOrbit_def {K : ℕ} (m : ℕ) (h : Fin K → Fin K → ℂ) (σSq Pmax : ℝ)
    (x p : ℕ → Fin K → ℝ) :
    IsQFTOrbit m h σSq Pmax x p ↔
      p 0 ∈ shortTermFeasibleSet K Pmax ∧
        ∀ i, x (i + 1) = qftOptX h σSq (p i) ∧
          p (i + 1) ∈ qftStepDomain h σSq Pmax (x (i + 1)) ∧
          IsMaxOn (qftAuxObj m h σSq (x (i + 1)))
            (qftStepDomain h σSq Pmax (x (i + 1))) (p (i + 1)) := by rfl

@[simp]
theorem isQFTOrbit_iff {K : ℕ} {m : ℕ} {h : Fin K → Fin K → ℂ} {σSq Pmax : ℝ}
    {x p : ℕ → Fin K → ℝ} :
    IsQFTOrbit m h σSq Pmax x p ↔
      p 0 ∈ shortTermFeasibleSet K Pmax ∧
        ∀ i, x (i + 1) = qftOptX h σSq (p i) ∧
          p (i + 1) ∈ qftStepDomain h σSq Pmax (x (i + 1)) ∧
          IsMaxOn (qftAuxObj m h σSq (x (i + 1)))
            (qftStepDomain h σSq Pmax (x (i + 1))) (p (i + 1)) := by rfl

/-- Every iterate $p_i$ of an Algorithm 1 (QFT) trajectory belongs to `shortTermFeasibleSet`. -/
theorem IsQFTOrbit.mem_shortTermFeasibleSet {K : ℕ} {m : ℕ} {h : Fin K → Fin K → ℂ}
    {σSq Pmax : ℝ} {x p : ℕ → Fin K → ℝ} (horb : IsQFTOrbit m h σSq Pmax x p) (i : ℕ) :
    p i ∈ shortTermFeasibleSet K Pmax := by
  cases i with
  | zero => exact horb.1
  | succ j => exact (horb.2 j).2.1.1

/-- Existence of a global maximizer for the fixed-$x$ QFT power-update subproblem whenever
`qftStepDomain h σSq Pmax x` is nonempty. -/
theorem exists_qft_step {K : ℕ} (m : ℕ) (h : Fin K → Fin K → ℂ) {σSq Pmax : ℝ}
    (hσ : 0 < σSq) {x pRef : Fin K → ℝ} (hpRef : pRef ∈ qftStepDomain h σSq Pmax x) :
    ∃ pNext ∈ qftStepDomain h σSq Pmax x,
      IsMaxOn (qftAuxObj m h σSq x) (qftStepDomain h σSq Pmax x) pNext := by
  by_cases hm0 : m = 0
  · subst hm0
    refine ⟨pRef, hpRef, fun q _ ↦ ?_⟩
    change qftAuxObj 0 h σSq x q ≤ qftAuxObj 0 h σSq x pRef
    simp [qftAuxObj_apply]
  by_cases hK0 : K = 0
  · subst hK0
    refine ⟨pRef, hpRef, fun q _ ↦ ?_⟩
    change qftAuxObj m h σSq x q ≤ qftAuxObj m h σSq x pRef
    rw [Subsingleton.elim q pRef]
  have hK_pos : 0 < K := Nat.pos_of_ne_zero hK0
  let _ : NeZero K := ⟨hK0⟩
  set m' := min m K
  have hm'1 : 1 ≤ m' := le_min (Nat.pos_of_ne_zero hm0) hK_pos
  have hm'K : m' ≤ K := min_le_right m K
  have hobj_eq : qftAuxObj m h σSq x = qftAuxObj m' h σSq x := by
    ext q
    rcases le_or_gt m K with hle | hgt
    · simp [m', min_eq_left hle]
    · have hm'_eq : m' = K := min_eq_right hgt.le
      rw [hm'_eq, qftAuxObj_apply, qftAuxObj_apply, slqp_full_eq_sum, slqp_def,
        TauCeti.prefixSum_of_le hgt.le, TauCeti.sum_incSort]
  rw [hobj_eq]
  have hPmax_nn : 0 ≤ Pmax :=
    (mem_shortTermFeasibleSet_iff.mp hpRef.1 ⟨0, hK_pos⟩).1.trans
      (mem_shortTermFeasibleSet_iff.mp hpRef.1 ⟨0, hK_pos⟩).2
  let M_k : Fin K → ℝ := fun k ↦
    Real.log (1 + 2 * |x k| * Real.sqrt (Pmax * ‖h k k‖ ^ 2))
  have hMk_nn : ∀ k, 0 ≤ M_k k := fun k ↦ by
    have hnn : 0 ≤ 2 * |x k| * Real.sqrt (Pmax * ‖h k k‖ ^ 2) := by positivity
    exact Real.log_nonneg (by linarith)
  let M : ℝ := ∑ k, M_k k
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun k _ ↦ hMk_nn k
  have hrate_ub : ∀ q ∈ qftStepDomain h σSq Pmax x, ∀ k, qftAuxRate h σSq x q k ≤ M := by
    intro q hq k
    have hq_nn : ∀ j, 0 ≤ q j := fun j ↦ (mem_shortTermFeasibleSet_iff.mp hq.1 j).1
    have hqk_le : q k ≤ Pmax := (mem_shortTermFeasibleSet_iff.mp hq.1 k).2
    have hB_pos := interfNoisePower_pos h hσ hq_nn k
    have hsq_le : Real.sqrt (signalPower h q k) ≤ Real.sqrt (Pmax * ‖h k k‖ ^ 2) :=
      Real.sqrt_le_sqrt
        (by rw [signalPower_apply]; exact mul_le_mul_of_nonneg_right hqk_le (sq_nonneg _))
    have harg_le : qftInnerArg h σSq x q k ≤
        1 + 2 * |x k| * Real.sqrt (Pmax * ‖h k k‖ ^ 2) := by
      rw [qftInnerArg_apply]
      have h1 : 2 * x k * Real.sqrt (signalPower h q k) ≤
          2 * |x k| * Real.sqrt (signalPower h q k) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_abs_self _) zero_le_two)
          (Real.sqrt_nonneg _)
      have h2 : 2 * |x k| * Real.sqrt (signalPower h q k) ≤
          2 * |x k| * Real.sqrt (Pmax * ‖h k k‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hsq_le (mul_nonneg zero_le_two (abs_nonneg _))
      have h3 : 0 ≤ (x k) ^ 2 * interfNoisePower h σSq q k := mul_nonneg (sq_nonneg _) hB_pos.le
      linarith
    have hle_Mk : qftAuxRate h σSq x q k ≤ M_k k := by
      rw [qftAuxRate_apply]
      exact Real.log_le_log (hq.2 k) harg_le
    exact hle_Mk.trans (Finset.single_le_sum (fun j _ ↦ hMk_nn j) (Finset.mem_univ k))
  let c₀ := qftAuxObj m' h σSq x pRef
  let δ := min (Real.exp (c₀ - (m' : ℝ) * M - 1))
    (Finset.univ.inf' Finset.univ_nonempty fun k ↦ qftInnerArg h σSq x pRef k)
  have hδ_pos : 0 < δ := lt_min (Real.exp_pos _)
    ((Finset.lt_inf'_iff _).mpr fun k _ ↦ hpRef.2 k)
  let C : Set (Fin K → ℝ) :=
    {q ∈ shortTermFeasibleSet K Pmax | ∀ k, δ ≤ qftInnerArg h σSq x q k}
  have hpRef_C : pRef ∈ C :=
    ⟨hpRef.1, fun k ↦ (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ k))⟩
  have hC_sub : C ⊆ qftStepDomain h σSq Pmax x := fun q hq ↦
    ⟨hq.1, fun k ↦ hδ_pos.trans_le (hq.2 k)⟩
  have harg_cont : ∀ k, Continuous (fun q : Fin K → ℝ ↦ qftInnerArg h σSq x q k) := fun k ↦
    (continuous_qftInnerArg_pair h σSq k).comp (continuous_const.prodMk continuous_id)
  have hC_closed : IsClosed C := by
    have heq : C = shortTermFeasibleSet K Pmax ∩
        ⋂ k : Fin K, {q : Fin K → ℝ | δ ≤ qftInnerArg h σSq x q k} := by
      ext q; simp [C]
    rw [heq]
    exact (isClosed_shortTermFeasibleSet K Pmax).inter
      (isClosed_iInter fun k ↦ isClosed_le continuous_const (harg_cont k))
  have hC_comp : IsCompact C :=
    (isCompact_shortTermFeasibleSet K Pmax).of_isClosed_subset hC_closed fun _ hq ↦ hq.1
  have haux_cont : ContinuousOn (qftAuxObj m' h σSq x) C := by
    have hr : ContinuousOn (qftAuxRate h σSq x) C := by
      rw [continuousOn_pi]
      intro k q hq
      have hpos : 0 < qftInnerArg h σSq x q k := hδ_pos.trans_le (hq.2 k)
      have hc : ContinuousAt (fun y ↦ Real.log (qftInnerArg h σSq x y k)) q :=
        continuousAt_log_comp' (harg_cont k).continuousAt hpos.ne'
      have heq : (fun y ↦ qftAuxRate h σSq x y k) =
          fun y ↦ Real.log (qftInnerArg h σSq x y k) := by
        ext y; exact qftAuxRate_apply h σSq x y k
      rw [heq]; exact hc.continuousWithinAt
    have heq : qftAuxObj m' h σSq x = (slqp m') ∘ (qftAuxRate h σSq x) := by
      ext q; exact qftAuxObj_apply m' h σSq x q
    rw [heq]; exact (continuous_slqp m').comp_continuousOn hr
  obtain ⟨pNext, hpNext_C, hpNext_maxC⟩ := hC_comp.exists_isMaxOn ⟨pRef, hpRef_C⟩ haux_cont
  refine ⟨pNext, hC_sub hpNext_C, fun q hq ↦ ?_⟩
  by_cases hqC : q ∈ C
  · exact hpNext_maxC hqC
  · have hnot : ¬ ∀ k, δ ≤ qftInnerArg h σSq x q k := fun hall ↦ hqC ⟨hq.1, hall⟩
    push Not at hnot
    obtain ⟨k₀, hk₀⟩ := hnot
    have hlt_exp : qftInnerArg h σSq x q k₀ < Real.exp (c₀ - (m' : ℝ) * M - 1) :=
      hk₀.trans_le (min_le_left _ _)
    have hrate_lt : qftAuxRate h σSq x q k₀ < c₀ - (m' : ℝ) * M - 1 := by
      rw [qftAuxRate_apply]
      exact (Real.log_lt_iff_lt_exp (hq.2 k₀)).mpr hlt_exp
    have hcard_erase : m' - 1 ≤ (Finset.univ.erase k₀ : Finset (Fin K)).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ k₀), Finset.card_fin]; omega
    obtain ⟨T, hT⟩ := Finset.powersetCard_nonempty.mpr hcard_erase
    obtain ⟨hT_sub, hT_card⟩ := Finset.mem_powersetCard.mp hT
    have hk₀_not_T : k₀ ∉ T := fun hmT ↦ (Finset.mem_erase.mp (hT_sub hmT)).1 rfl
    let S : Finset (Fin K) := insert k₀ T
    have hS_card : S.card = m' := by rw [Finset.card_insert_of_notMem hk₀_not_T, hT_card]; omega
    have hsum_T : ∑ k ∈ T, qftAuxRate h σSq x q k ≤ ((m' - 1 : ℕ) : ℝ) * M := by
      calc
        ∑ k ∈ T, qftAuxRate h σSq x q k ≤ ∑ _k ∈ T, M :=
          Finset.sum_le_sum fun k _ ↦ hrate_ub q hq k
        _ = ((m' - 1 : ℕ) : ℝ) * M := by simp [Finset.sum_const, hT_card, nsmul_eq_mul]
    have hm'_le : ((m' - 1 : ℕ) : ℝ) * M ≤ (m' : ℝ) * M := by
      gcongr; exact_mod_cast Nat.sub_le m' 1
    have hq_lt_c₀ : qftAuxObj m' h σSq x q < c₀ := by
      calc
        qftAuxObj m' h σSq x q = slqp S.card (qftAuxRate h σSq x q) := by
          rw [qftAuxObj_apply, hS_card]
        _ ≤ ∑ k ∈ S, qftAuxRate h σSq x q k := slqp_le_sum_subset _ S
        _ = qftAuxRate h σSq x q k₀ + ∑ k ∈ T, qftAuxRate h σSq x q k :=
          Finset.sum_insert hk₀_not_T
        _ < (c₀ - (m' : ℝ) * M - 1) + (m' : ℝ) * M := by linarith
        _ < c₀ := by linarith
    have hc₀_le : c₀ ≤ qftAuxObj m' h σSq x pNext := hpNext_maxC hpRef_C
    exact hq_lt_c₀.le.trans hc₀_le

/-- Existence of a complete Algorithm 1 (QFT) trajectory starting from any feasible $p_0$. -/
theorem exists_isQFTOrbit {K : ℕ} (m : ℕ) (h : Fin K → Fin K → ℂ) {σSq Pmax : ℝ}
    (hσ : 0 < σSq) {p₀ : Fin K → ℝ} (hp₀ : p₀ ∈ shortTermFeasibleSet K Pmax) :
    ∃ x p : ℕ → Fin K → ℝ, p 0 = p₀ ∧ IsQFTOrbit m h σSq Pmax x p := by
  classical
  have hstep : ∀ q : {q // q ∈ shortTermFeasibleSet K Pmax},
      ∃ qNext ∈ qftStepDomain h σSq Pmax (qftOptX h σSq q.1),
        IsMaxOn (qftAuxObj m h σSq (qftOptX h σSq q.1))
          (qftStepDomain h σSq Pmax (qftOptX h σSq q.1)) qNext := fun q ↦
    exists_qft_step m h hσ ⟨q.2, qftInnerArg_qftOptX_pos h hσ q.2⟩
  let nextSub : {q // q ∈ shortTermFeasibleSet K Pmax} →
      {q // q ∈ shortTermFeasibleSet K Pmax} := fun q ↦
    ⟨Classical.choose (hstep q), (Classical.choose_spec (hstep q)).1.1⟩
  let pSub : ℕ → {q // q ∈ shortTermFeasibleSet K Pmax} :=
    Nat.rec ⟨p₀, hp₀⟩ fun _ prev ↦ nextSub prev
  let p : ℕ → Fin K → ℝ := fun i ↦ (pSub i).1
  let x : ℕ → Fin K → ℝ := fun i ↦
    match i with
    | 0 => qftOptX h σSq p₀
    | j + 1 => qftOptX h σSq (p j)
  refine ⟨x, p, rfl, hp₀, fun i ↦ ⟨rfl, ?_⟩⟩
  exact Classical.choose_spec (hstep (pSub i))

/-- Four-step monotone ascent chain across each iteration of Algorithm 1 (QFT). -/
theorem qft_iteration_chain {K : ℕ} (m : ℕ) (h : Fin K → Fin K → ℂ) {σSq Pmax : ℝ}
    (hσ : 0 < σSq) {x p : ℕ → Fin K → ℝ} (horb : IsQFTOrbit m h σSq Pmax x p) (i : ℕ) :
    shortTermSLqPObj m h σSq (p i) = qftAuxObj m h σSq (x (i + 1)) (p i) ∧
      qftAuxObj m h σSq (x (i + 1)) (p i) ≤ qftAuxObj m h σSq (x (i + 1)) (p (i + 1)) ∧
      qftAuxObj m h σSq (x (i + 1)) (p (i + 1)) ≤ qftAuxObj m h σSq (x (i + 2)) (p (i + 1)) ∧
      qftAuxObj m h σSq (x (i + 2)) (p (i + 1)) = shortTermSLqPObj m h σSq (p (i + 1)) := by
  have hpi := horb.mem_shortTermFeasibleSet i
  have hpi1 := horb.mem_shortTermFeasibleSet (i + 1)
  obtain ⟨hx1, hp1_dom, hp1_max⟩ := horb.2 i
  obtain ⟨hx2, _, _⟩ := horb.2 (i + 1)
  have h1 : shortTermSLqPObj m h σSq (p i) = qftAuxObj m h σSq (x (i + 1)) (p i) := by
    rw [hx1, qftAuxObj_qftOptX m h hσ hpi]
  have h2 : qftAuxObj m h σSq (x (i + 1)) (p i) ≤ qftAuxObj m h σSq (x (i + 1)) (p (i + 1)) := by
    have hmem : p i ∈ qftStepDomain h σSq Pmax (x (i + 1)) := by
      rw [hx1]; exact ⟨hpi, qftInnerArg_qftOptX_pos h hσ hpi⟩
    exact hp1_max hmem
  have h4 : qftAuxObj m h σSq (x (i + 2)) (p (i + 1)) = shortTermSLqPObj m h σSq (p (i + 1)) := by
    rw [hx2, qftAuxObj_qftOptX m h hσ hpi1]
  have h3 : qftAuxObj m h σSq (x (i + 1)) (p (i + 1)) ≤
      qftAuxObj m h σSq (x (i + 2)) (p (i + 1)) := by
    rw [h4]
    exact qftAuxObj_le_shortTermSLqPObj m h hσ
      (mem_qftFeasibleDomain_iff.mpr ⟨hp1_dom.1, hp1_dom.2⟩)
  exact ⟨h1, h2, h3, h4⟩

/-- Objective monotonicity of Algorithm 1 (QFT) across iterations. -/
theorem qft_monotone {K : ℕ} (m : ℕ) (h : Fin K → Fin K → ℂ) {σSq Pmax : ℝ}
    (hσ : 0 < σSq) {x p : ℕ → Fin K → ℝ} (horb : IsQFTOrbit m h σSq Pmax x p) :
    Monotone (fun i ↦ shortTermSLqPObj m h σSq (p i)) :=
  monotone_nat_of_le_succ fun i ↦ by
    obtain ⟨h1, h2, h3, h4⟩ := qft_iteration_chain m h hσ horb i
    linarith

/-- Convergence of the SLqP objective sequence generated by Algorithm 1 (QFT). -/
theorem qft_tendsto_obj {K : ℕ} (m : ℕ) (h : Fin K → Fin K → ℂ) {σSq Pmax : ℝ}
    (hσ : 0 < σSq) {x p : ℕ → Fin K → ℝ} (horb : IsQFTOrbit m h σSq Pmax x p) :
    ∃ vStar : ℝ, Tendsto (fun i ↦ shortTermSLqPObj m h σSq (p i)) atTop (𝓝 vStar) :=
  (mm_monotone_tendsto_and_clusterPt (continuousOn_shortTermSLqPObj m h hσ Pmax)
    horb.mem_shortTermFeasibleSet (qft_monotone m h hσ horb)
    (isCompact_shortTermSLqPObj_superlevel m h hσ Pmax _)).1

/-- Zero minorizer gap and tangent minorization for QFT on `qftStepDomain h σSq Pmax (qftOptX h
σSq q)`. -/
theorem qft_minorizing_inequalities {K : ℕ} (m : ℕ) (h : Fin K → Fin K → ℂ) {σSq Pmax : ℝ}
    (hσ : 0 < σSq) {q : Fin K → ℝ} (hq : q ∈ shortTermFeasibleSet K Pmax) :
    mmMinorizerGap (shortTermSLqPObj m h σSq)
        (fun y r ↦ qftAuxObj m h σSq (qftOptX h σSq r) y) q = 0 ∧
      ∀ y ∈ qftStepDomain h σSq Pmax (qftOptX h σSq q),
        qftAuxObj m h σSq (qftOptX h σSq q) y ≤ qftAuxObj m h σSq (qftOptX h σSq y) y ∧
          qftAuxObj m h σSq (qftOptX h σSq y) y = shortTermSLqPObj m h σSq y := by
  refine ⟨by rw [mmMinorizerGap_apply, qftAuxObj_qftOptX m h hσ hq, sub_self], fun y hy ↦ ?_⟩
  have heq := qftAuxObj_qftOptX m h hσ hy.1
  refine ⟨?_, heq⟩
  rw [heq]
  exact qftAuxObj_le_shortTermSLqPObj m h hσ (mem_qftFeasibleDomain_iff.mpr ⟨hy.1, hy.2⟩)

private lemma slqp_const_of_le {K m : ℕ} (hm : m ≤ K) (c : ℝ) :
    slqp m (fun _ : Fin K ↦ c) = (m : ℝ) * c := by
  obtain ⟨S, hScard, hSsum⟩ := exists_subset_sum_eq_slqp hm (fun _ : Fin K ↦ c)
  rw [← hSsum]
  simp [Finset.sum_const, hScard, nsmul_eq_mul]

private lemma percentileNum_three_sixty : percentileNum 3 60 = 2 := by
  refine le_antisymm (percentileNum_le_of_le (by omega) (by norm_num)) ?_
  obtain ⟨h1, hge⟩ := percentileNum_spec (K := 3) (q := 60) (by omega) (by norm_num)
  by_contra hlt
  have heq1 : percentileNum 3 60 = 1 := by omega
  rw [heq1] at hge
  norm_num at hge

/-- Counterexample at the zero-power boundary $p = 0$ on a 3-user complex interference channel at
the $60^{\mathrm{th}}$ percentile ($K_q = 2$): the constant zero sequence is a valid `IsQFTOrbit`
converging to $0$, yet violates Appendix C Condition 2 in the feasible direction $\mathbf{1}$ and
fails to be a directional stationary point of `shortTermSLqPObj`. -/
theorem qft_zero_boundary_counterexample :
    ∃ (h : Fin 3 → Fin 3 → ℂ) (x p : ℕ → Fin 3 → ℝ) (d : Fin 3 → ℝ),
      percentileNum 3 60 = 2 ∧
      (∀ j k, h j k ≠ 0) ∧
      IsQFTOrbit (percentileNum 3 60) h 1 1 x p ∧
      Tendsto p atTop (𝓝 0) ∧
      (0 : Fin 3 → ℝ) + d ∈ shortTermFeasibleSet 3 1 ∧
      lowerDiniDeriv (shortTermSLqPObj (percentileNum 3 60) h 1) 0 d ≠
        lowerDiniDeriv (qftAuxObj (percentileNum 3 60) h 1 (qftOptX h 1 0)) 0 d ∧
      (0 : Fin 3 → ℝ) ∉ directionalStationarySet
        (shortTermSLqPObj (percentileNum 3 60) h 1) (shortTermFeasibleSet 3 1) := by
  let h : Fin 3 → Fin 3 → ℂ := fun j k ↦ if j = k then 1 else (1 / 2 : ℂ)
  let x : ℕ → Fin 3 → ℝ := fun _ ↦ 0
  let p : ℕ → Fin 3 → ℝ := fun _ ↦ 0
  let d : Fin 3 → ℝ := fun _ ↦ 1
  have hm : percentileNum 3 60 = 2 := percentileNum_three_sixty
  have hh_ne : ∀ j k, h j k ≠ 0 := fun j k ↦ by by_cases hjk : j = k <;> simp [h, hjk]
  have hp0 : (0 : Fin 3 → ℝ) ∈ shortTermFeasibleSet 3 1 :=
    mem_shortTermFeasibleSet_iff.mpr fun _ ↦ ⟨le_rfl, zero_le_one⟩
  have hopt0 : qftOptX h 1 (0 : Fin 3 → ℝ) = 0 := by
    ext k; rw [qftOptX_apply, signalPower_apply]; simp
  have harg0 : ∀ q : Fin 3 → ℝ, ∀ k : Fin 3, qftInnerArg h 1 0 q k = 1 := fun q k ↦ by
    rw [qftInnerArg_apply]; simp
  have haux0 : qftAuxObj (percentileNum 3 60) h 1 0 = fun _ ↦ 0 := by
    ext q
    have hr0 : qftAuxRate h 1 0 q = fun _ ↦ 0 := by
      ext k; rw [qftAuxRate_apply, harg0]; simp
    rw [qftAuxObj_apply, hr0, hm, slqp_const_of_le (by omega) 0]; ring
  have horb : IsQFTOrbit (percentileNum 3 60) h 1 1 x p := by
    refine ⟨hp0, fun i ↦ ⟨hopt0.symm, ⟨hp0, fun k ↦ ?_⟩, fun q _ ↦ ?_⟩⟩
    · change 0 < qftInnerArg h 1 0 0 k; rw [harg0]; exact zero_lt_one
    · change qftAuxObj (percentileNum 3 60) h 1 0 q ≤ qftAuxObj (percentileNum 3 60) h 1 0 0
      rw [haux0]
  have hd_mem : (0 : Fin 3 → ℝ) + d ∈ shortTermFeasibleSet 3 1 := by
    rw [zero_add]; exact mem_shortTermFeasibleSet_iff.mpr fun _ ↦ ⟨zero_le_one, le_rfl⟩
  have hdini_aux : lowerDiniDeriv (qftAuxObj (percentileNum 3 60) h 1 (qftOptX h 1 0)) 0 d = 0 := by
    rw [hopt0, haux0, lowerDiniDeriv_const]
  have hslqp_const : ∀ c : ℝ, slqp 2 (fun _ : Fin 3 ↦ c) = 2 * c := fun c ↦ by
    simpa using slqp_const_of_le (K := 3) (m := 2) (by omega) c
  have hline : HasLineDerivAt ℝ (shortTermSLqPObj (percentileNum 3 60) h 1) 2 0 d := by
    rw [HasLineDerivAt, hm]
    let φ : ℝ → ℝ := fun t ↦ 2 * Real.log (1 + t / (t / 2 + 1))
    have hφ_deriv : HasDerivAt φ 2 0 := by
      have hden : HasDerivAt (fun t : ℝ ↦ t / 2 + 1) (1 / 2) 0 :=
        (((hasDerivAt_id (0 : ℝ)).div_const 2).add_const 1).congr_deriv (by norm_num)
      have hquot : HasDerivAt (fun t : ℝ ↦ t / (t / 2 + 1)) 1 0 :=
        ((hasDerivAt_id (0 : ℝ)).div hden (by norm_num)).congr_deriv (by norm_num)
      have h1add : HasDerivAt (fun t : ℝ ↦ 1 + t / (t / 2 + 1)) 1 0 :=
        hquot.const_add 1
      have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t / (t / 2 + 1))) 1 0 :=
        (h1add.log (by norm_num)).congr_deriv (by norm_num)
      exact (hlog.const_mul 2).congr_deriv (by norm_num)
    refine hφ_deriv.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
    have hrate_eq : interfRate h 1 ((0 : Fin 3 → ℝ) + t • d) =
        fun _ ↦ Real.log (1 + t / (t / 2 + 1)) := by
      ext k
      have hsig : signalPower h ((0 : Fin 3 → ℝ) + t • d) k = t := by
        rw [signalPower_apply]; simp [h, d]
      have hint : interfNoisePower h 1 ((0 : Fin 3 → ℝ) + t • d) k = t / 2 + 1 := by
        fin_cases k <;> norm_num [interfNoisePower_apply, Fin.sum_univ_three, h, d] <;> ring
      rw [interfRate_apply, hsig, hint]
    dsimp [φ]
    rw [shortTermSLqPObj_apply, hrate_eq, hslqp_const]
  have hdini_orig :
      lowerDiniDeriv (shortTermSLqPObj (percentileNum 3 60) h 1) 0 d = (2 : EReal) :=
    hline.lowerDiniDeriv_eq
  have hdini_ne : lowerDiniDeriv (shortTermSLqPObj (percentileNum 3 60) h 1) 0 d ≠
      lowerDiniDeriv (qftAuxObj (percentileNum 3 60) h 1 (qftOptX h 1 0)) 0 d := by
    rw [hdini_orig, hdini_aux]; exact EReal.coe_ne_coe_iff.mpr (by norm_num)
  have hnot_stat : (0 : Fin 3 → ℝ) ∉ directionalStationarySet
      (shortTermSLqPObj (percentileNum 3 60) h 1) (shortTermFeasibleSet 3 1) := by
    intro hstat
    have hle := (mem_directionalStationarySet_iff.mp hstat).2 d hd_mem
    rw [hdini_orig] at hle
    have hle' : (2 : ℝ) ≤ 0 := EReal.coe_le_coe_iff.mp hle
    linarith
  exact ⟨h, x, p, d, hm, hh_ne, horb, tendsto_const_nhds, hd_mem, hdini_ne, hnot_stat⟩

/-- Directional derivative matching (Appendix C Condition 2) for QFT at every feasible $p^*$
satisfying $\forall k,\, p^*_k > 0 \lor h_{k \to k} = 0$. -/
theorem qft_lowerDiniDeriv_eq {K : ℕ} (m : ℕ) (h : Fin K → Fin K → ℂ) {σSq Pmax : ℝ}
    (hσ : 0 < σSq) {pStar : Fin K → ℝ} (hpStar : pStar ∈ shortTermFeasibleSet K Pmax)
    (hreg : ∀ k, 0 < pStar k ∨ h k k = 0) (d : Fin K → ℝ) :
    lowerDiniDeriv (shortTermSLqPObj m h σSq) pStar d =
      lowerDiniDeriv (qftAuxObj m h σSq (qftOptX h σSq pStar)) pStar d := by
  have hval : ∀ k, interfRate h σSq pStar k =
      qftAuxRate h σSq (qftOptX h σSq pStar) pStar k :=
    fun k ↦ (congrFun (qftAuxRate_qftOptX h hσ hpStar) k).symm
  have hL : ∀ k, HasFDerivAt (fun p ↦ interfRate h σSq p k) (interfRateFDeriv h σSq pStar k) pStar ∧
      HasFDerivAt (fun p ↦ qftAuxRate h σSq (qftOptX h σSq pStar) p k)
        (interfRateFDeriv h σSq pStar k) pStar := fun k ↦
    ⟨hasFDerivAt_interfRate h hσ hpStar k,
      hasFDerivAt_qftAuxRate_qftOptX h hσ hpStar k (hreg k)⟩
  have heq1 : shortTermSLqPObj m h σSq = fun p ↦ slqp m (fun k ↦ interfRate h σSq p k) := by
    ext p; exact shortTermSLqPObj_apply m h σSq p
  have heq2 : qftAuxObj m h σSq (qftOptX h σSq pStar) =
      fun p ↦ slqp m (fun k ↦ qftAuxRate h σSq (qftOptX h σSq pStar) p k) := by
    ext p; exact qftAuxObj_apply m h σSq _ p
  rw [heq1, heq2]
  exact lowerDiniDeriv_comp_eq_of_hasFDerivAt (abs_slqp_sub_slqp_le_sum m) hval hL

/-- Repaired Theorem 4: every cluster point $p^*$ of an Algorithm 1 (QFT) trajectory satisfying
$\forall k,\, p^*_k > 0 \lor h_{k \to k} = 0$ is a directional stationary point of
`shortTermSLqPObj` over `shortTermFeasibleSet K Pmax`. -/
theorem qft_clusterPt_stationary {K : ℕ} (m : ℕ) (h : Fin K → Fin K → ℂ) {σSq Pmax : ℝ}
    (hσ : 0 < σSq) {x p : ℕ → Fin K → ℝ} (horb : IsQFTOrbit m h σSq Pmax x p)
    {pStar : Fin K → ℝ} (hclus : MapClusterPt pStar atTop p)
    (hreg : ∀ k, 0 < pStar k ∨ h k k = 0) :
    pStar ∈ directionalStationarySet (shortTermSLqPObj m h σSq) (shortTermFeasibleSet K Pmax) := by
  let P := shortTermFeasibleSet K Pmax
  let f := shortTermSLqPObj m h σSq
  let g : (Fin K → ℝ) → (Fin K → ℝ) → ℝ := fun y q ↦ qftAuxObj m h σSq (qftOptX h σSq q) y
  have hp : ∀ i, p i ∈ P := horb.mem_shortTermFeasibleSet
  have hmono := qft_monotone m h hσ horb
  have hS₀ := isCompact_shortTermSLqPObj_superlevel m h hσ Pmax (f (p 0))
  obtain ⟨ψ, _, hψ_lim⟩ := hclus.tendsto_subseq
  have hpStarP : pStar ∈ P :=
    (isClosed_shortTermFeasibleSet K Pmax).mem_of_tendsto hψ_lim
      (Filter.Eventually.of_forall fun j ↦ hp (ψ j))
  obtain ⟨W, hW, hW_pos, hg_cont⟩ := exists_nhds_qftMinorant_continuousOn m h hσ hpStarP
  have hstep : ∀ i, p i ∈ W ∩ P → ∀ y ∈ W ∩ P,
      g y (p i) + mmMinorizerGap f g (p i) ≤ f (p (i + 1)) := by
    intro i hpiW y hyW
    obtain ⟨hx1, hp1_dom, hp1_max⟩ := horb.2 i
    have hgap0 : mmMinorizerGap f g (p i) = 0 :=
      (qft_minorizing_inequalities m h hσ hpiW.2).1
    have hy_dom : y ∈ qftStepDomain h σSq Pmax (x (i + 1)) := by
      rw [hx1]; exact ⟨hyW.2, hW_pos y hyW (p i) hpiW⟩
    have hle1 : g y (p i) ≤ qftAuxObj m h σSq (x (i + 1)) (p (i + 1)) := by
      dsimp [g]; rw [← hx1]; exact hp1_max hy_dom
    have hle2 : qftAuxObj m h σSq (x (i + 1)) (p (i + 1)) ≤ f (p (i + 1)) :=
      qftAuxObj_le_shortTermSLqPObj m h hσ
        (mem_qftFeasibleDomain_iff.mpr ⟨hp1_dom.1, hp1_dom.2⟩)
    linarith
  exact mm_local_clusterPt_stationary (convex_shortTermFeasibleSet K Pmax)
    (continuousOn_shortTermSLqPObj m h hσ Pmax) hp hmono hS₀ hclus hW hg_cont hstep
    fun d _ ↦ qft_lowerDiniDeriv_eq m h hσ hpStarP hreg d

/-- Directional stationarity of the limit of any convergent Algorithm 1 (QFT) trajectory
satisfying $\forall k,\, p^*_k > 0 \lor h_{k \to k} = 0$. -/
theorem qft_tendsto_stationary {K : ℕ} (m : ℕ) (h : Fin K → Fin K → ℂ) {σSq Pmax : ℝ}
    (hσ : 0 < σSq) {x p : ℕ → Fin K → ℝ} (horb : IsQFTOrbit m h σSq Pmax x p)
    {pStar : Fin K → ℝ} (hlim : Tendsto p atTop (𝓝 pStar))
    (hreg : ∀ k, 0 < pStar k ∨ h k k = 0) :
    pStar ∈ directionalStationarySet (shortTermSLqPObj m h σSq) (shortTermFeasibleSet K Pmax) :=
  qft_clusterPt_stationary m h hσ horb hlim.mapClusterPt hreg

/-! ### 2. Algorithm 2 (LFT) and Unconditional Convergence (Theorem 7) -/

/-- Exact trajectory specification for Algorithm 2 (LFT alternating maximization). -/
def IsLFTOrbit {K : ℕ} (m : ℕ) (h : Fin K → Fin K → ℂ) (σSq Pmax : ℝ)
    (x p : ℕ → Fin K → ℝ) : Prop :=
  p 0 ∈ shortTermFeasibleSet K Pmax ∧
    ∀ i, x (i + 1) = lftOptX h σSq (p i) ∧
      p (i + 1) ∈ shortTermFeasibleSet K Pmax ∧
      IsMaxOn (lftAuxObj m h σSq (x (i + 1))) (shortTermFeasibleSet K Pmax) (p (i + 1))

lemma IsLFTOrbit_def {K : ℕ} (m : ℕ) (h : Fin K → Fin K → ℂ) (σSq Pmax : ℝ)
    (x p : ℕ → Fin K → ℝ) :
    IsLFTOrbit m h σSq Pmax x p ↔
      p 0 ∈ shortTermFeasibleSet K Pmax ∧
        ∀ i, x (i + 1) = lftOptX h σSq (p i) ∧
          p (i + 1) ∈ shortTermFeasibleSet K Pmax ∧
          IsMaxOn (lftAuxObj m h σSq (x (i + 1))) (shortTermFeasibleSet K Pmax) (p (i + 1)) := by
  rfl

@[simp]
theorem isLFTOrbit_iff {K : ℕ} {m : ℕ} {h : Fin K → Fin K → ℂ} {σSq Pmax : ℝ}
    {x p : ℕ → Fin K → ℝ} :
    IsLFTOrbit m h σSq Pmax x p ↔
      p 0 ∈ shortTermFeasibleSet K Pmax ∧
        ∀ i, x (i + 1) = lftOptX h σSq (p i) ∧
          p (i + 1) ∈ shortTermFeasibleSet K Pmax ∧
          IsMaxOn (lftAuxObj m h σSq (x (i + 1))) (shortTermFeasibleSet K Pmax) (p (i + 1)) := by
  rfl

/-- Every iterate $p_i$ of an Algorithm 2 (LFT) trajectory belongs to `shortTermFeasibleSet`. -/
theorem IsLFTOrbit.mem_shortTermFeasibleSet {K : ℕ} {m : ℕ} {h : Fin K → Fin K → ℂ}
    {σSq Pmax : ℝ} {x p : ℕ → Fin K → ℝ} (horb : IsLFTOrbit m h σSq Pmax x p) (i : ℕ) :
    p i ∈ shortTermFeasibleSet K Pmax := by
  cases i with
  | zero => exact horb.1
  | succ j => exact (horb.2 j).2.1

/-- Joint continuity of the LFT minorant $(y, q) \mapsto \mathrm{lftAuxObj}(x_{\mathrm{opt}}(q), y)$
on `shortTermFeasibleSet K Pmax ×ˢ shortTermFeasibleSet K Pmax`. -/
theorem continuousOn_lftMinorant {K : ℕ} (m : ℕ) (h : Fin K → Fin K → ℂ) {σSq : ℝ}
    (hσ : 0 < σSq) (Pmax : ℝ) :
    ContinuousOn
      (fun yq : (Fin K → ℝ) × (Fin K → ℝ) ↦ lftAuxObj m h σSq (lftOptX h σSq yq.2) yq.1)
      (shortTermFeasibleSet K Pmax ×ˢ shortTermFeasibleSet K Pmax) := by
  have hr : ContinuousOn
      (fun yq : (Fin K → ℝ) × (Fin K → ℝ) ↦ lftAuxRate h σSq (lftOptX h σSq yq.2) yq.1)
      (shortTermFeasibleSet K Pmax ×ˢ shortTermFeasibleSet K Pmax) := by
    rw [continuousOn_pi]
    intro k yq ⟨hy, hq⟩
    have hy_nn : ∀ j, 0 ≤ yq.1 j := fun j ↦ (mem_shortTermFeasibleSet_iff.mp hy j).1
    have hq_nn : ∀ j, 0 ≤ yq.2 j := fun j ↦ (mem_shortTermFeasibleSet_iff.mp hq j).1
    have hBq_pos := interfNoisePower_pos h hσ hq_nn k
    have hABy_pos : 0 < signalPower h yq.1 k + interfNoisePower h σSq yq.1 k :=
      add_pos_of_nonneg_of_pos (signalPower_nonneg h (hy_nn k))
        (interfNoisePower_pos h hσ hy_nn k)
    have hx_cont : ContinuousAt (fun z : (Fin K → ℝ) × (Fin K → ℝ) ↦
        1 / interfNoisePower h σSq z.2 k) yq :=
      continuousAt_const.div
        ((continuous_interfNoisePower h σSq k).comp
          (continuous_snd (X := Fin K → ℝ) (Y := Fin K → ℝ))).continuousAt
        hBq_pos.ne'
    have hAB_cont : ContinuousAt (fun z : (Fin K → ℝ) × (Fin K → ℝ) ↦
        signalPower h z.1 k + interfNoisePower h σSq z.1 k) yq :=
      (((continuous_signalPower h k).add (continuous_interfNoisePower h σSq k)).comp
        (continuous_fst (X := Fin K → ℝ) (Y := Fin K → ℝ))).continuousAt
    have hprod_pos : 0 < (1 / interfNoisePower h σSq yq.2 k) *
        (signalPower h yq.1 k + interfNoisePower h σSq yq.1 k) :=
      mul_pos (one_div_pos.mpr hBq_pos) hABy_pos
    have htot : ContinuousAt (fun z : (Fin K → ℝ) × (Fin K → ℝ) ↦
        -(1 / interfNoisePower h σSq z.2 k) * interfNoisePower h σSq z.1 k +
          Real.log ((1 / interfNoisePower h σSq z.2 k) *
            (signalPower h z.1 k + interfNoisePower h σSq z.1 k)) + 1) yq :=
      ((hx_cont.neg.mul
        ((continuous_interfNoisePower h σSq k).comp
          (continuous_fst (X := Fin K → ℝ) (Y := Fin K → ℝ))).continuousAt).add
        (continuousAt_log_comp' (hx_cont.mul hAB_cont) hprod_pos.ne')).add continuousAt_const
    have heq : (fun z : (Fin K → ℝ) × (Fin K → ℝ) ↦ lftAuxRate h σSq (lftOptX h σSq z.2) z.1 k) =
        fun z ↦ -(1 / interfNoisePower h σSq z.2 k) * interfNoisePower h σSq z.1 k +
          Real.log ((1 / interfNoisePower h σSq z.2 k) *
            (signalPower h z.1 k + interfNoisePower h σSq z.1 k)) + 1 := by
      ext z; rw [lftAuxRate_apply, lftOptX_apply]
    rw [heq]; exact htot.continuousWithinAt
  have heq : (fun yq : (Fin K → ℝ) × (Fin K → ℝ) ↦ lftAuxObj m h σSq (lftOptX h σSq yq.2) yq.1) =
      (slqp m) ∘ (fun yq : (Fin K → ℝ) × (Fin K → ℝ) ↦
        lftAuxRate h σSq (lftOptX h σSq yq.2) yq.1) := by
    ext yq; exact lftAuxObj_apply m h σSq _ _
  rw [heq]; exact (continuous_slqp m).comp_continuousOn hr

/-- Existence of a complete Algorithm 2 (LFT) trajectory starting from any feasible $p_0$. -/
theorem exists_isLFTOrbit {K : ℕ} (m : ℕ) (h : Fin K → Fin K → ℂ) {σSq Pmax : ℝ}
    (hσ : 0 < σSq) {p₀ : Fin K → ℝ} (hp₀ : p₀ ∈ shortTermFeasibleSet K Pmax) :
    ∃ x p : ℕ → Fin K → ℝ, p 0 = p₀ ∧ IsLFTOrbit m h σSq Pmax x p := by
  classical
  have hstep : ∀ q : {q // q ∈ shortTermFeasibleSet K Pmax},
      ∃ qNext ∈ shortTermFeasibleSet K Pmax,
        IsMaxOn (lftAuxObj m h σSq (lftOptX h σSq q.1)) (shortTermFeasibleSet K Pmax) qNext := by
    intro q
    have hcont : ContinuousOn (lftAuxObj m h σSq (lftOptX h σSq q.1))
        (shortTermFeasibleSet K Pmax) :=
      (continuousOn_lftMinorant m h hσ Pmax).comp
        (continuousOn_id.prodMk continuousOn_const) fun y hy ↦ ⟨hy, q.2⟩
    exact (isCompact_shortTermFeasibleSet K Pmax).exists_isMaxOn ⟨p₀, hp₀⟩ hcont
  let nextSub : {q // q ∈ shortTermFeasibleSet K Pmax} →
      {q // q ∈ shortTermFeasibleSet K Pmax} := fun q ↦
    ⟨Classical.choose (hstep q), (Classical.choose_spec (hstep q)).1⟩
  let pSub : ℕ → {q // q ∈ shortTermFeasibleSet K Pmax} :=
    Nat.rec ⟨p₀, hp₀⟩ fun _ prev ↦ nextSub prev
  let p : ℕ → Fin K → ℝ := fun i ↦ (pSub i).1
  let x : ℕ → Fin K → ℝ := fun i ↦
    match i with
    | 0 => lftOptX h σSq p₀
    | j + 1 => lftOptX h σSq (p j)
  refine ⟨x, p, rfl, hp₀, fun i ↦ ⟨rfl, ?_⟩⟩
  exact Classical.choose_spec (hstep (pSub i))

/-- Unconditional directional derivative matching (Appendix C Condition 2) for LFT across all of
`shortTermFeasibleSet K Pmax` (including zero-power boundary points). -/
theorem lft_lowerDiniDeriv_eq {K : ℕ} (m : ℕ) (h : Fin K → Fin K → ℂ) {σSq Pmax : ℝ}
    (hσ : 0 < σSq) {p₀ : Fin K → ℝ} (hp₀ : p₀ ∈ shortTermFeasibleSet K Pmax) (d : Fin K → ℝ) :
    lowerDiniDeriv (shortTermSLqPObj m h σSq) p₀ d =
      lowerDiniDeriv (lftAuxObj m h σSq (lftOptX h σSq p₀)) p₀ d := by
  have hval : ∀ k, interfRate h σSq p₀ k = lftAuxRate h σSq (lftOptX h σSq p₀) p₀ k :=
    fun k ↦ (congrFun (lftAuxRate_lftOptX h hσ hp₀) k).symm
  have hL : ∀ k, HasFDerivAt (fun p ↦ interfRate h σSq p k) (interfRateFDeriv h σSq p₀ k) p₀ ∧
      HasFDerivAt (fun p ↦ lftAuxRate h σSq (lftOptX h σSq p₀) p k)
        (interfRateFDeriv h σSq p₀ k) p₀ := fun k ↦
    ⟨hasFDerivAt_interfRate h hσ hp₀ k, hasFDerivAt_lftAuxRate_lftOptX h hσ hp₀ k⟩
  have heq1 : shortTermSLqPObj m h σSq = fun p ↦ slqp m (fun k ↦ interfRate h σSq p k) := by
    ext p; exact shortTermSLqPObj_apply m h σSq p
  have heq2 : lftAuxObj m h σSq (lftOptX h σSq p₀) =
      fun p ↦ slqp m (fun k ↦ lftAuxRate h σSq (lftOptX h σSq p₀) p k) := by
    ext p; exact lftAuxObj_apply m h σSq _ p
  rw [heq1, heq2]
  exact lowerDiniDeriv_comp_eq_of_hasFDerivAt (abs_slqp_sub_slqp_le_sum m) hval hL

/-- Unconditional Theorem 7: Algorithm 2 (LFT) is a zero-gap MM
algorithm whose objective sequence increases monotonically and converges, whose cluster points
all belong to `directionalStationarySet`, and whose iterates approach the directional stationary
set in distance. -/
theorem lft_convergence {K : ℕ} (m : ℕ) (h : Fin K → Fin K → ℂ) {σSq Pmax : ℝ}
    (hσ : 0 < σSq) {x p : ℕ → Fin K → ℝ} (horb : IsLFTOrbit m h σSq Pmax x p) :
    (∀ q ∈ shortTermFeasibleSet K Pmax,
      mmMinorizerGap (shortTermSLqPObj m h σSq)
        (fun y r ↦ lftAuxObj m h σSq (lftOptX h σSq r) y) q = 0) ∧
    (∀ y ∈ shortTermFeasibleSet K Pmax, ∀ q ∈ shortTermFeasibleSet K Pmax,
      lftAuxObj m h σSq (lftOptX h σSq q) y ≤ shortTermSLqPObj m h σSq y) ∧
    Monotone (fun i ↦ shortTermSLqPObj m h σSq (p i)) ∧
    (∃ vStar : ℝ, Tendsto (fun i ↦ shortTermSLqPObj m h σSq (p i)) atTop (𝓝 vStar)) ∧
    (∃ pStar ∈ shortTermFeasibleSet K Pmax,
      MapClusterPt pStar atTop p ∧
        pStar ∈ directionalStationarySet (shortTermSLqPObj m h σSq)
          (shortTermFeasibleSet K Pmax)) ∧
    (∀ pStar, MapClusterPt pStar atTop p →
      pStar ∈ directionalStationarySet (shortTermSLqPObj m h σSq)
        (shortTermFeasibleSet K Pmax)) ∧
    Tendsto (fun i ↦ Metric.infDist (p i)
      (directionalStationarySet (shortTermSLqPObj m h σSq) (shortTermFeasibleSet K Pmax)))
      atTop (𝓝 0) ∧
    (∀ pStar, Tendsto p atTop (𝓝 pStar) →
      pStar ∈ directionalStationarySet (shortTermSLqPObj m h σSq)
        (shortTermFeasibleSet K Pmax)) := by
  let P := shortTermFeasibleSet K Pmax
  let f := shortTermSLqPObj m h σSq
  let g : (Fin K → ℝ) → (Fin K → ℝ) → ℝ := fun y r ↦ lftAuxObj m h σSq (lftOptX h σSq r) y
  have hgap : ∀ q ∈ P, mmMinorizerGap f g q = 0 := fun q hq ↦ by
    rw [mmMinorizerGap_apply]
    dsimp [f, g]
    rw [lftAuxObj_lftOptX m h hσ hq, sub_self]
  have hminor_le : ∀ y ∈ P, ∀ q ∈ P, g y q ≤ f y := fun y hy q hq ↦
    lftAuxObj_le_shortTermSLqPObj m h hσ
      (mem_lftFeasibleDomain_iff.mpr ⟨lftOptX_pos h hσ hq, hy⟩)
  have hminor : ∀ y ∈ P, ∀ q ∈ P, g y q + mmMinorizerGap f g q ≤ f y := fun y hy q hq ↦ by
    rw [hgap q hq, add_zero]; exact hminor_le y hy q hq
  have hmax : ∀ i, IsMaxOn (fun y ↦ g y (p i)) P (p (i + 1)) := fun i ↦ by
    obtain ⟨hx1, _, hmax_i⟩ := horb.2 i
    dsimp [g, P]; rwa [← hx1]
  obtain ⟨hmono, hv, ⟨pStar₀, hpStar₀_S₀, hclus₀, hstat₀⟩, hclus_stat, hdist, hlim_stat⟩ :=
    mm_global_convergence (convex_shortTermFeasibleSet K Pmax)
      (continuousOn_shortTermSLqPObj m h hσ Pmax) (continuousOn_lftMinorant m h hσ Pmax)
      hminor (fun q hq d _ ↦ lft_lowerDiniDeriv_eq m h hσ hq d)
      horb.mem_shortTermFeasibleSet hmax (isCompact_shortTermSLqPObj_superlevel m h hσ Pmax _)
  exact ⟨hgap, hminor_le, hmono, hv, ⟨pStar₀, hpStar₀_S₀.1, hclus₀, hstat₀⟩, hclus_stat, hdist,
    hlim_stat⟩

/-! ### 3. Multiuser Complex Interference Channel Non-Vacuity Witness -/

/-- Joint intended-domain witness on a 4-user complex interference channel at the $50^{\mathrm{th}}$
percentile ($K = 4$, $q = 50$, $K_q = 2$): certifies non-degenerate complex direct and
cross-interference gains, non-triviality of `shortTermFeasibleSet 4 1`, existence and monotone
ascent of both QFT and LFT trajectories from positive initial power $p_0 = \frac{1}{2}\mathbf{1}$,
and non-emptiness of the directional stationary set. -/
theorem multiuser_qft_lft_nonvacuity_witness :
    ∃ (h : Fin 4 → Fin 4 → ℂ) (p₀ : Fin 4 → ℝ),
      percentileNum 4 50 = 2 ∧
      1 < percentileNum 4 50 ∧ percentileNum 4 50 < 4 ∧
      (∀ k, h k k ≠ 0) ∧ (∀ j k, j ≠ k → h j k ≠ 0) ∧
      (∀ k, 0 < p₀ k) ∧ p₀ ∈ shortTermFeasibleSet 4 1 ∧
      (∃ p₁ p₂ : Fin 4 → ℝ, p₁ ∈ shortTermFeasibleSet 4 1 ∧
        p₂ ∈ shortTermFeasibleSet 4 1 ∧ p₁ ≠ p₂) ∧
      (∃ xQ pQ : ℕ → Fin 4 → ℝ, pQ 0 = p₀ ∧
        IsQFTOrbit (percentileNum 4 50) h 1 1 xQ pQ ∧
        Monotone (fun i ↦ shortTermSLqPObj (percentileNum 4 50) h 1 (pQ i))) ∧
      (∃ xL pL : ℕ → Fin 4 → ℝ, pL 0 = p₀ ∧
        IsLFTOrbit (percentileNum 4 50) h 1 1 xL pL ∧
        Monotone (fun i ↦ shortTermSLqPObj (percentileNum 4 50) h 1 (pL i))) ∧
      (directionalStationarySet (shortTermSLqPObj (percentileNum 4 50) h 1)
        (shortTermFeasibleSet 4 1)).Nonempty := by
  let h : Fin 4 → Fin 4 → ℂ := fun j k ↦ if j = k then (1 + Complex.I) else (Complex.I / 2)
  let p₀ : Fin 4 → ℝ := fun _ ↦ 1 / 2
  have hm : percentileNum 4 50 = 2 := by
    refine le_antisymm (percentileNum_le_of_le (by omega) (by norm_num)) ?_
    obtain ⟨h1, hge⟩ := percentileNum_spec (K := 4) (q := 50) (by omega) (by norm_num)
    by_contra hlt
    have heq1 : percentileNum 4 50 = 1 := by omega
    rw [heq1] at hge; norm_num at hge
  have h_diag : ∀ k, h k k ≠ 0 := fun k ↦ by
    intro hc; have him := congrArg Complex.im hc; simp [h] at him
  have h_off : ∀ j k, j ≠ k → h j k ≠ 0 := fun j k hjk hc ↦ by
    have him := congrArg Complex.im hc; simp [h, hjk] at him
  have hp₀_pos : ∀ k, 0 < p₀ k := fun _ ↦ by norm_num [p₀]
  have hp₀_mem : p₀ ∈ shortTermFeasibleSet 4 1 :=
    mem_shortTermFeasibleSet_iff.mpr fun _ ↦ ⟨by norm_num [p₀], by norm_num [p₀]⟩
  have h_nontriv : ∃ p₁ p₂ : Fin 4 → ℝ, p₁ ∈ shortTermFeasibleSet 4 1 ∧
      p₂ ∈ shortTermFeasibleSet 4 1 ∧ p₁ ≠ p₂ := by
    refine ⟨0, p₀, mem_shortTermFeasibleSet_iff.mpr fun _ ↦ ⟨le_rfl, zero_le_one⟩, hp₀_mem, ?_⟩
    intro heq; have h0 := congrFun heq 0; norm_num [p₀] at h0
  obtain ⟨xQ, pQ, hpQ0, horbQ⟩ := exists_isQFTOrbit (percentileNum 4 50) h zero_lt_one hp₀_mem
  obtain ⟨xL, pL, hpL0, horbL⟩ := exists_isLFTOrbit (percentileNum 4 50) h zero_lt_one hp₀_mem
  obtain ⟨_, _, hmonoL, _, ⟨pStar, _, _, hstat⟩, _, _, _⟩ :=
    lft_convergence (percentileNum 4 50) h zero_lt_one horbL
  exact ⟨h, p₀, hm, by omega, by omega, h_diag, h_off, hp₀_pos, hp₀_mem, h_nontriv,
    ⟨xQ, pQ, hpQ0, horbQ, qft_monotone _ h zero_lt_one horbQ⟩,
    ⟨xL, pL, hpL0, horbL, hmonoL⟩, ⟨pStar, hstat⟩⟩

end Papers.arxiv_2403_16344
