module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitris Diamantidis, Takis
   Konstantopoulos, Linglong Yuan, "A combinatorial approach to phase transitions in random
   graph isomorphism problems", arXiv:2410.00214, https://arxiv.org/abs/2410.00214. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2410_00214.EmbedAuxGraph
public import Papers.arxiv_2410_00214.PhaseII

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.LiminfLimsup
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Phase Transition for the Random Graph Embedding Problem

Complete proof of the random graph embedding phase transition for `(G(m(n), p), G(n, 1/2))`
of Diamantidis–Konstantopoulos–Yuan (`arXiv:2410.00214v2`) under standard Lean axioms:

1. Phase II first-moment vanishing limit `tendsto_integral_embedCount_embedUpperSeq` along the
   upper threshold sequence `embedUpperSeq C`.
2. Non-asymptotic second-moment ratio bound `second_moment_ratio_le_embedBoundS` in terms of
   `embedBoundS`, together with the split `embedBoundS_eq_add` into `embedBoundS1` and
   `embedBoundS2`.
3. Phase I asymptotic evaluations `tendsto_embedBoundS1_one` (`limsup_embedBoundS1_eq_one`) and
   `tendsto_embedBoundS2_zero` (`limsup_embedBoundS2_eq_zero`) for `1 / 2 < c < 1`, yielding
   `tendsto_embedBoundS_one` and `limsup_embedBoundS_le_one`.
4. Phase I and Phase II probability limits `tendsto_prob_isEmbeddable_embedLowerSeq` and
   `tendsto_prob_isEmbeddable_embedUpperSeq`, monotonicity extensions for general sequences
   `m : ℕ → ℕ`, the combined phase transition theorem `thm1_phase_transition`, and the joint
   non-vacuity witness `thm1_nonvacuous_witness`.

## Main declarations

- `tendsto_integral_embedCount_embedUpperSeq`
- `embedBoundS`, `embedBoundS_def`, `second_moment_ratio_le_embedBoundS`
- `embedBoundS1`, `embedBoundS1_def`, `embedBoundS2`, `embedBoundS2_def`, `embedBoundS_eq_add`
- `tendsto_embedBoundS1_one`, `limsup_embedBoundS1_eq_one`
- `tendsto_embedBoundS2_zero`, `limsup_embedBoundS2_eq_zero`
- `tendsto_embedBoundS_one`, `limsup_embedBoundS_eq_one`, `limsup_embedBoundS_le_one`
- `embeddable_prob_antitone_le`,
  `tendsto_prob_isEmbeddable_embedLowerSeq`, `tendsto_prob_isEmbeddable_embedUpperSeq`,
  `tendsto_prob_isEmbeddable_of_eventually_le_embedLowerSeq`,
  `tendsto_prob_isEmbeddable_of_eventually_embedUpperSeq_le`,
  `thm1_phase_transition`, `thm1_nonvacuous_witness`

## Source correspondence

- `isomphasetr_arxivV2.tex` `\label{thm1}` (L445–462) and `\label{Wrem}` (vi):
  `tendsto_prob_isEmbeddable_embedLowerSeq`, `tendsto_prob_isEmbeddable_embedUpperSeq`,
  `thm1_phase_transition`, `embeddable_prob_antitone_le`,
  `tendsto_prob_isEmbeddable_of_eventually_le_embedLowerSeq`,
  `tendsto_prob_isEmbeddable_of_eventually_embedUpperSeq_le`.
- `isomphasetr_arxivV2.tex` Sec. 3.1 Lemma (L742–745):
  `tendsto_integral_embedCount_embedUpperSeq`.
- `isomphasetr_arxivV2.tex` `\label{esoteric}`, `\label{SSS}` (L1242–1317):
  `embedBoundS`, `second_moment_ratio_le_embedBoundS`.
- `isomphasetr_arxivV2.tex` `\label{Sdone}`, `\label{S1part}` (L1321–1647):
  `embedBoundS1`, `embedBoundS2`, `embedBoundS_eq_add`, `tendsto_embedBoundS1_one`,
  `limsup_embedBoundS1_eq_one`, `tendsto_embedBoundS2_zero`, `limsup_embedBoundS2_eq_zero`,
  `tendsto_embedBoundS_one`, `limsup_embedBoundS_le_one`.

## Formalization Notes

None in theorem or proposition statements. In the proof of `\label{S1part}` (ii), the exact
eventual floor bound `2 \log_2 n - 1 < m_-(n)` (`eventually_two_logb_sub_one_lt_embedLowerSeq`
from `PhaseII.lean`) is used in place of the prose inequality `m_-(n) \ge 2 \log_2 n`.
-/

public section

namespace Papers.arxiv_2410_00214

open Filter Asymptotics MeasureTheory ProbabilityTheory SimpleGraph
open scoped Finset Nat Topology

/-! ### 1. Phase II Expectation Limit -/

section PhaseIIExpectation

/-- Along the upper threshold sequence `embedUpperSeq C`, the expected number of embeddings of
`G(m_+(n), p)` into `G(n, 1/2)` converges to `0` whenever `C n → ∞`. -/
theorem tendsto_integral_embedCount_embedUpperSeq (p : unitInterval) {C : ℕ → ℝ}
    (hC_top : Tendsto C atTop atTop) :
    Tendsto
      (fun n : ℕ ↦
        ∫ z, (embedCount (Fin (embedUpperSeq C n)) (Fin n) z : ℝ)
          ∂(pairGraphMeasure (Fin (embedUpperSeq C n)) (Fin n) p halfProb))
      atTop (𝓝 0) := by
  refine (tendsto_descFactorial_mul_half_pow_embedUpperSeq hC_top).congr fun n ↦ ?_
  rw [integral_embedCount_half, Fintype.card_fin, Fintype.card_fin]

end PhaseIIExpectation

/-! ### 2. Non-Asymptotic Second-Moment Ratio Bound -/

section SecondMomentBound

/-- Non-asymptotic upper-bound sum `\mathsf{S}` for the normalized second moment
`E[N^2] / (E[N])^2` of the embedding count in `(G(U, p), G(V, 1/2))`. -/
noncomputable def embedBoundS (U V : Type*) [Fintype U] [Fintype V] [DecidableEq U]
    [DecidableEq V] (p : ℝ) : ℝ :=
  1 / ((Fintype.card V).descFactorial (Fintype.card U) : ℝ) ^ 2 *
    ∑ r ∈ Finset.Icc 0 (Fintype.card U),
      (2 : ℝ) ^ r.choose 2 *
        ∑ fg ∈ embedPairSet U V r,
          (max p (1 - p)) ^
            ((Fintype.card U).choose 2 -
              Fintype.card (embedAuxGraph fg.1 fg.2).ConnectedComponent)

/-- Unfolding identity for `embedBoundS`. -/
theorem embedBoundS_def (U V : Type*) [Fintype U] [Fintype V] [DecidableEq U]
    [DecidableEq V] (p : ℝ) :
    embedBoundS U V p =
      1 / ((Fintype.card V).descFactorial (Fintype.card U) : ℝ) ^ 2 *
        ∑ r ∈ Finset.Icc 0 (Fintype.card U),
          (2 : ℝ) ^ r.choose 2 *
            ∑ fg ∈ embedPairSet U V r,
              (max p (1 - p)) ^
                ((Fintype.card U).choose 2 -
                  Fintype.card (embedAuxGraph fg.1 fg.2).ConnectedComponent) := by
  unfold embedBoundS; rfl

/-- Non-asymptotic upper bound `E[N^2] / (E[N])^2 ≤ embedBoundS U V p` for independent random
graphs `(G(U, p), G(V, 1/2))` when `|U| ≤ |V|` and `0 < p < 1`. -/
theorem second_moment_ratio_le_embedBoundS {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] (hmn : Fintype.card U ≤ Fintype.card V)
    (p : unitInterval) (hp : (p : ℝ) ∈ Set.Ioo 0 1) :
    (∫ z, (embedCount U V z : ℝ) ^ 2 ∂(pairGraphMeasure U V p halfProb)) /
        (∫ z, (embedCount U V z : ℝ) ∂(pairGraphMeasure U V p halfProb)) ^ 2 ≤
      embedBoundS U V (p : ℝ) := by
  classical
  set m := Fintype.card U
  set n := Fintype.card V
  set pmax := max (p : ℝ) (1 - (p : ℝ))
  let cExp : (U ↪ V) × (U ↪ V) → ℕ := fun fg ↦
    m.choose 2 - Fintype.card (embedAuxGraph fg.1 fg.2).ConnectedComponent
  have hhalf_ioo : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hpair_bound : ∀ r ∈ Finset.Icc 0 m, ∀ fg ∈ embedPairSet U V r,
      (∏ C : (embedAuxGraph fg.1 fg.2).ConnectedComponent,
          taujk (p : ℝ) (1 / 2)
            (leftCount (embedAuxGraph fg.1 fg.2) C)
            (rightCount (embedAuxGraph fg.1 fg.2) C)) ≤
        pmax ^ cExp fg * ((2 : ℝ) ^ r.choose 2 * ((1 / 2 : ℝ) ^ m.choose 2) ^ 2) := by
    intro r hrI fg hfg
    have hr_le : r ≤ m := (Finset.mem_Icc.mp hrI).2
    have hr_eq := mem_embedPairSet.mp hfg
    have hcomp_pos : ∀ C : (embedAuxGraph fg.1 fg.2).ConnectedComponent,
        1 ≤ leftCount (embedAuxGraph fg.1 fg.2) C := fun C ↦
      (leftCount_pos_and_rightCount_pos (isBipartiteSum_embedAuxGraph fg.1 fg.2)
        (hasDegOneOrTwo_embedAuxGraph fg.1 fg.2) C).1
    have hprod_le :
        (∏ C : (embedAuxGraph fg.1 fg.2).ConnectedComponent,
            taujk (p : ℝ) (1 / 2)
              (leftCount (embedAuxGraph fg.1 fg.2) C)
              (rightCount (embedAuxGraph fg.1 fg.2) C)) ≤
          ∏ C : (embedAuxGraph fg.1 fg.2).ConnectedComponent,
            (pmax ^ (leftCount (embedAuxGraph fg.1 fg.2) C - 1) *
              (1 / 2 : ℝ) ^ rightCount (embedAuxGraph fg.1 fg.2) C) := by
      gcongr with C
      · intro i _; exact (taujk_pos hp hhalf_ioo _ _).le
      · exact taujk_half_le (p : ℝ) hp (hcomp_pos C) _
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum] at hprod_le
    have hsum_L :
        ∑ C : (embedAuxGraph fg.1 fg.2).ConnectedComponent,
          (leftCount (embedAuxGraph fg.1 fg.2) C - 1) = cExp fg := by
      have hadd :
          (∑ C : (embedAuxGraph fg.1 fg.2).ConnectedComponent,
              (leftCount (embedAuxGraph fg.1 fg.2) C - 1)) +
            Fintype.card (embedAuxGraph fg.1 fg.2).ConnectedComponent = m.choose 2 := by
        calc
          (∑ C, (leftCount (embedAuxGraph fg.1 fg.2) C - 1)) +
              Fintype.card (embedAuxGraph fg.1 fg.2).ConnectedComponent
              = (∑ C, (leftCount (embedAuxGraph fg.1 fg.2) C - 1)) + ∑ _C, 1 := by simp
          _ = ∑ C, (leftCount (embedAuxGraph fg.1 fg.2) C - 1 + 1) :=
              (Finset.sum_add_distrib).symm
          _ = ∑ C, leftCount (embedAuxGraph fg.1 fg.2) C :=
              Finset.sum_congr rfl fun C _ ↦ Nat.sub_add_cancel (hcomp_pos C)
          _ = m.choose 2 := by
              rw [sum_leftCount_eq_card (embedAuxGraph fg.1 fg.2), card_edgePair U]
      dsimp [cExp]; omega
    have hsum_R :
        ∑ C : (embedAuxGraph fg.1 fg.2).ConnectedComponent,
          rightCount (embedAuxGraph fg.1 fg.2) C = 2 * m.choose 2 - r.choose 2 := by
      rw [sum_rightCount_eq_card (embedAuxGraph fg.1 fg.2),
        card_embedRightVerts_eq fg.1 fg.2 hr_eq]
    have hhalf_pow :
        (1 / 2 : ℝ) ^ (2 * m.choose 2 - r.choose 2) =
          (2 : ℝ) ^ r.choose 2 * ((1 / 2 : ℝ) ^ m.choose 2) ^ 2 := by
      have hle : r.choose 2 ≤ 2 * m.choose 2 :=
        (Nat.choose_le_choose 2 hr_le).trans (Nat.le_mul_of_pos_left _ two_pos)
      calc
        (1 / 2 : ℝ) ^ (2 * m.choose 2 - r.choose 2)
            = ((2 : ℝ) ^ r.choose 2 * (1 / 2 : ℝ) ^ r.choose 2) *
                (1 / 2 : ℝ) ^ (2 * m.choose 2 - r.choose 2) := by rw [← mul_pow]; norm_num
        _ = (2 : ℝ) ^ r.choose 2 *
              ((1 / 2 : ℝ) ^ r.choose 2 * (1 / 2 : ℝ) ^ (2 * m.choose 2 - r.choose 2)) := by ring
        _ = (2 : ℝ) ^ r.choose 2 * (1 / 2 : ℝ) ^ (2 * m.choose 2) := by
              rw [← pow_add, Nat.add_sub_cancel' hle]
        _ = (2 : ℝ) ^ r.choose 2 * ((1 / 2 : ℝ) ^ m.choose 2) ^ 2 := by rw [pow_mul']
    rwa [hsum_L, hsum_R, hhalf_pow] at hprod_le
  have hsq_le :
      ∫ z, (embedCount U V z : ℝ) ^ 2 ∂(pairGraphMeasure U V p halfProb) ≤
        (∑ r ∈ Finset.Icc 0 m, (2 : ℝ) ^ r.choose 2 *
          ∑ fg ∈ embedPairSet U V r, pmax ^ cExp fg) * ((1 / 2 : ℝ) ^ m.choose 2) ^ 2 := by
    rw [integral_embedCount_sq_eq_prod_comp p, ← Finset.sum_product', Finset.univ_product_univ,
      ← biUnion_embedPairSet U V,
      Finset.sum_biUnion ((pairwiseDisjoint_embedPairSet U V).subset (Set.subset_univ _))]
    refine (Finset.sum_le_sum fun r hr ↦ Finset.sum_le_sum fun fg hfg ↦
      hpair_bound r hr fg hfg).trans_eq ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun fg _ ↦ by ring
  have hdesc_pos : (0 : ℝ) < (n.descFactorial m : ℝ) :=
    Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hmn)
  have hhalf_pos : (0 : ℝ) < ((1 / 2 : ℝ) ^ m.choose 2) ^ 2 := by positivity
  rw [integral_embedCount_half p, embedBoundS_def]
  change (∫ z, (embedCount U V z : ℝ) ^ 2 ∂(pairGraphMeasure U V p halfProb)) /
      ((n.descFactorial m : ℝ) * (1 / 2 : ℝ) ^ m.choose 2) ^ 2 ≤
    1 / (n.descFactorial m : ℝ) ^ 2 *
      ∑ r ∈ Finset.Icc 0 m, (2 : ℝ) ^ r.choose 2 * ∑ fg ∈ embedPairSet U V r, pmax ^ cExp fg
  rw [mul_pow, div_le_iff₀ (mul_pos (pow_pos hdesc_pos 2) hhalf_pos)]
  refine hsq_le.trans_eq ?_
  field_simp [hdesc_pos.ne']

end SecondMomentBound

/-! ### 3. Split of `\mathsf{S}` and Phase I Asymptotic Evaluation -/

section SplitAndAsymptotics

/-- Significant part `\mathsf{S}_{\mathrm{I}}` of `embedBoundS`, summing over `0 ≤ r ≤ c |U|`. -/
noncomputable def embedBoundS1 (U V : Type*) [Fintype U] [Fintype V] [DecidableEq U]
    [DecidableEq V] (p c : ℝ) : ℝ :=
  ∑ r ∈ (Finset.Icc 0 (Fintype.card U)).filter
      (fun r : ℕ ↦ (r : ℝ) ≤ c * (Fintype.card U : ℝ)),
    1 / ((Fintype.card V).descFactorial (Fintype.card U) : ℝ) ^ 2 *
      ((2 : ℝ) ^ r.choose 2 *
        ∑ fg ∈ embedPairSet U V r,
          (max p (1 - p)) ^
            ((Fintype.card U).choose 2 -
              Fintype.card (embedAuxGraph fg.1 fg.2).ConnectedComponent))

/-- Unfolding identity for `embedBoundS1`. -/
theorem embedBoundS1_def (U V : Type*) [Fintype U] [Fintype V] [DecidableEq U]
    [DecidableEq V] (p c : ℝ) :
    embedBoundS1 U V p c =
      ∑ r ∈ (Finset.Icc 0 (Fintype.card U)).filter
          (fun r : ℕ ↦ (r : ℝ) ≤ c * (Fintype.card U : ℝ)),
        1 / ((Fintype.card V).descFactorial (Fintype.card U) : ℝ) ^ 2 *
          ((2 : ℝ) ^ r.choose 2 *
            ∑ fg ∈ embedPairSet U V r,
              (max p (1 - p)) ^
                ((Fintype.card U).choose 2 -
                  Fintype.card (embedAuxGraph fg.1 fg.2).ConnectedComponent)) := by
  unfold embedBoundS1; rfl

/-- Negligible part `\mathsf{S}_{\mathrm{II}}` of `embedBoundS`, summing over `c |U| < r ≤ |U|`. -/
noncomputable def embedBoundS2 (U V : Type*) [Fintype U] [Fintype V] [DecidableEq U]
    [DecidableEq V] (p c : ℝ) : ℝ :=
  ∑ r ∈ (Finset.Icc 0 (Fintype.card U)).filter
      (fun r : ℕ ↦ c * (Fintype.card U : ℝ) < (r : ℝ)),
    1 / ((Fintype.card V).descFactorial (Fintype.card U) : ℝ) ^ 2 *
      ((2 : ℝ) ^ r.choose 2 *
        ∑ fg ∈ embedPairSet U V r,
          (max p (1 - p)) ^
            ((Fintype.card U).choose 2 -
              Fintype.card (embedAuxGraph fg.1 fg.2).ConnectedComponent))

/-- Unfolding identity for `embedBoundS2`. -/
theorem embedBoundS2_def (U V : Type*) [Fintype U] [Fintype V] [DecidableEq U]
    [DecidableEq V] (p c : ℝ) :
    embedBoundS2 U V p c =
      ∑ r ∈ (Finset.Icc 0 (Fintype.card U)).filter
          (fun r : ℕ ↦ c * (Fintype.card U : ℝ) < (r : ℝ)),
        1 / ((Fintype.card V).descFactorial (Fintype.card U) : ℝ) ^ 2 *
          ((2 : ℝ) ^ r.choose 2 *
            ∑ fg ∈ embedPairSet U V r,
              (max p (1 - p)) ^
                ((Fintype.card U).choose 2 -
                  Fintype.card (embedAuxGraph fg.1 fg.2).ConnectedComponent)) := by
  unfold embedBoundS2; rfl

/-- Exact decomposition `embedBoundS U V p = embedBoundS1 U V p c + embedBoundS2 U V p c`. -/
theorem embedBoundS_eq_add (U V : Type*) [Fintype U] [Fintype V] [DecidableEq U]
    [DecidableEq V] (p c : ℝ) :
    embedBoundS U V p = embedBoundS1 U V p c + embedBoundS2 U V p c := by
  rw [embedBoundS_def, Finset.mul_sum, embedBoundS1_def, embedBoundS2_def]
  have hcomp :
      (Finset.Icc 0 (Fintype.card U)).filter (fun r : ℕ ↦ c * (Fintype.card U : ℝ) < (r : ℝ)) =
        (Finset.Icc 0 (Fintype.card U)).filter
          (fun r : ℕ ↦ ¬ (r : ℝ) ≤ c * (Fintype.card U : ℝ)) := by
    ext r; simp [not_le]
  rw [hcomp, Finset.sum_filter_add_sum_filter_not]

private lemma descFactorial_le_pow_aux (n k : ℕ) : n.descFactorial k ≤ n ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, pow_succ']
    exact Nat.mul_le_mul (Nat.sub_le n k) ih

private lemma descFactorial_mono_left {a b : ℕ} (h : a ≤ b) (k : ℕ) :
    a.descFactorial k ≤ b.descFactorial k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ]
    exact Nat.mul_le_mul (Nat.sub_le_sub_right h k) ih

private lemma sub_pow_le_descFactorial (n m : ℕ) :
    (n - m) ^ m ≤ n.descFactorial m := by
  rw [Nat.descFactorial_eq_prod_range]
  have hle : ∀ i ∈ Finset.range m, n - m ≤ n - i := fun i hi ↦
    Nat.sub_le_sub_left (Finset.mem_range.mp hi).le n
  calc
    (n - m) ^ m = ∏ _i ∈ Finset.range m, (n - m) := by simp
    _ ≤ ∏ i ∈ Finset.range m, (n - i) := Finset.prod_le_prod hle

private lemma cast_choose_two_aux (k : ℕ) :
    (k.choose 2 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
  rcases k with _ | r
  · simp
  · rw [Nat.choose_two_right, add_tsub_cancel_right]
    have hdvd : 2 ∣ (r + 1) * r := by
      rcases r.even_or_odd with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · exact ⟨(2 * t + 1) * t, by ring⟩
      · exact ⟨(t + 1) * (2 * t + 1), by ring⟩
    rw [Nat.cast_div hdvd (by norm_num)]; push_cast; ring

private lemma choose_two_succ (r : ℕ) : (r + 1).choose 2 = r.choose 2 + r := by
  rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

private lemma le_max_of_mul_step_mono {a q : ℕ → ℝ} (ha : ∀ r, 0 ≤ a r)
    (hstep : ∀ r, a (r + 1) = a r * q r) (hq_mono : Monotone q)
    {r₁ r r₂ : ℕ} (h₁ : r₁ ≤ r) (h₂ : r ≤ r₂) :
    a r ≤ max (a r₁) (a r₂) := by
  by_cases hqr : q r ≤ 1
  · refine le_trans ?_ (le_max_left _ _)
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h₁
    clear h₁
    induction d with
    | zero => simp
    | succ d ih =>
      have hd_le : r₁ + d ≤ r₁ + (d + 1) := by omega
      have hqd : q (r₁ + d) ≤ 1 := (hq_mono hd_le).trans hqr
      calc
        a (r₁ + (d + 1)) = a (r₁ + d) * q (r₁ + d) := by rw [← add_assoc, hstep]
        _ ≤ a (r₁ + d) * 1 := mul_le_mul_of_nonneg_left hqd (ha _)
        _ = a (r₁ + d) := mul_one _
        _ ≤ a r₁ := ih (by omega) hqd
  · push Not at hqr
    refine le_trans ?_ (le_max_right _ _)
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h₂
    clear h₂
    induction d with
    | zero => simp
    | succ d ih =>
      have hqd : 1 ≤ q (r + d) := hqr.le.trans (hq_mono (Nat.le_add_right r d))
      calc
        a r ≤ a (r + d) := ih
        _ = a (r + d) * 1 := (mul_one _).symm
        _ ≤ a (r + d) * q (r + d) := mul_le_mul_of_nonneg_left hqd (ha _)
        _ = a (r + (d + 1)) := by rw [← add_assoc, ← hstep]

private lemma tendsto_pow_div_natCast_of_isBigO_log {m : ℕ → ℕ}
    (hm : (fun n : ℕ ↦ (m n : ℝ)) =O[atTop] (fun n : ℕ ↦ Real.log (n : ℝ)))
    {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ ↦ (m n : ℝ) ^ k / (n : ℝ)) atTop (𝓝 0) := by
  have hk_pos : (0 : ℝ) < 1 / (k : ℝ) := by positivity
  have hlog : (fun n : ℕ ↦ Real.log (n : ℝ)) =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (1 / (k : ℝ))) :=
    (isLittleO_log_rpow_atTop hk_pos).comp_tendsto tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ) ^ (1 / (k : ℝ))) atTop (𝓝 0) :=
    (hm.trans_isLittleO hlog).tendsto_div_nhds_zero
  have hpow : Tendsto (fun n : ℕ ↦ ((m n : ℝ) / (n : ℝ) ^ (1 / (k : ℝ))) ^ k) atTop (𝓝 0) := by
    simpa [zero_pow (by omega : k ≠ 0)] using ht.pow k
  refine hpow.congr' (Eventually.of_forall fun n ↦ ?_)
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [div_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg n), one_div_mul_cancel hk_ne,
    Real.rpow_one]

private noncomputable def aTerm (n m r : ℕ) : ℝ :=
  (2 : ℝ) ^ r.choose 2 * ((m : ℝ) ^ (2 * r) / (n : ℝ) ^ r)

private lemma aTerm_nonneg (n m r : ℕ) : 0 ≤ aTerm n m r :=
  mul_nonneg (pow_nonneg zero_le_two _)
    (div_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg (Nat.cast_nonneg _) _))

private lemma aTerm_succ (n m r : ℕ) :
    aTerm n m (r + 1) = aTerm n m r * (((m : ℝ) ^ 2 / (n : ℝ)) * (2 : ℝ) ^ r) := by
  dsimp [aTerm]
  rw [choose_two_succ, pow_add, show 2 * (r + 1) = 2 * r + 2 by ring, pow_add, pow_succ]
  ring

private lemma aTerm_ratio_mono (n m : ℕ) :
    Monotone (fun r : ℕ ↦ ((m : ℝ) ^ 2 / (n : ℝ)) * (2 : ℝ) ^ r) :=
  fun _ _ hr₁₂ ↦ mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ one_le_two hr₁₂)
    (div_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _))

/-- Along `embedLowerSeq C`, `embedBoundS1 (Fin (embedLowerSeq C n)) (Fin n) p c` converges to `1`
for any `c ∈ (1 / 2, 1)` and `p ∈ (0, 1)` when `C n → ∞` and `C n / log n → 0`. -/
theorem tendsto_embedBoundS1_one {c p : ℝ} (hc : c ∈ Set.Ioo (1 / 2 : ℝ) 1)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) {C : ℕ → ℝ}
    (hC_top : Tendsto C atTop atTop)
    (hC_div : Tendsto (fun n : ℕ ↦ C n / Real.log n) atTop (𝓝 0)) :
    Tendsto
      (fun n : ℕ ↦ embedBoundS1 (Fin (embedLowerSeq C n)) (Fin n) p c)
      atTop (𝓝 1) := by
  have hm_bigO := isBigO_embedLowerSeq_log hC_div
  have hm_top := tendsto_embedLowerSeq_atTop hC_div
  have hm_coe_top := tendsto_embedLowerSeq_coe_atTop hC_div
  have hc_pos : 0 < c := by linarith [hc.1]
  have hc_lt1 : c < 1 := hc.2
  have hpmax_pos : 0 < max p (1 - p) := lt_of_lt_of_le hp.1 (le_max_left _ _)
  have hpmax_lt1 : max p (1 - p) < 1 := max_lt hp.2 (by linarith [hp.1])
  have hlo := tendsto_sub_descFactorial_div_descFactorial hm_bigO
  have hinv_pow : Tendsto
      (fun n : ℕ ↦ (1 - (embedLowerSeq C n : ℝ) / (n : ℝ)) ^ (embedLowerSeq C n))
      atTop (𝓝 1) := by
    simpa using (tendsto_one_sub_mul_pow_of_isBigO_log hm_bigO 1).1
  have hinv_factor : Tendsto
      (fun n : ℕ ↦ 1 / (1 - (embedLowerSeq C n : ℝ) / (n : ℝ)) ^ (embedLowerSeq C n))
      atTop (𝓝 1) := by
    have h := hinv_pow.inv₀ one_ne_zero
    rw [inv_one] at h
    exact h.congr fun n ↦ (one_div _).symm
  have hma1 : Tendsto
      (fun n : ℕ ↦ (embedLowerSeq C n : ℝ) * aTerm n (embedLowerSeq C n) 1)
      atTop (𝓝 0) := by
    refine (tendsto_pow_div_natCast_of_isBigO_log hm_bigO (by norm_num : 1 ≤ 3)).congr fun n ↦ ?_
    rw [aTerm]; norm_num; ring
  set κ : ℝ := (Real.log 2 / 2) * (c * (1 - c) / 2)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hκ_pos : 0 < κ := by
    have h1c : 0 < 1 - c := sub_pos.mpr hc_lt1
    positivity
  have hlog_m_div : Tendsto
      (fun n : ℕ ↦ Real.log (embedLowerSeq C n : ℝ) / (embedLowerSeq C n : ℝ))
      atTop (𝓝 0) :=
    ((isLittleO_log_rpow_atTop one_pos).tendsto_div_nhds_zero.comp hm_coe_top).congr fun n ↦ by
      simp
  have hmaR : Tendsto
      (fun n : ℕ ↦
        (embedLowerSeq C n : ℝ) *
          aTerm n (embedLowerSeq C n) (Nat.floor (c * (embedLowerSeq C n : ℝ))))
      atTop (𝓝 0) := by
    have hexp0 : Tendsto
        (fun n : ℕ ↦ Real.exp (-(κ / 2) * (embedLowerSeq C n : ℝ))) atTop (𝓝 0) := by
      have htop : Tendsto (fun n : ℕ ↦ (κ / 2) * (embedLowerSeq C n : ℝ)) atTop atTop :=
        hm_coe_top.const_mul_atTop (half_pos hκ_pos)
      exact (Real.tendsto_exp_neg_atTop_nhds_zero.comp htop).congr fun n ↦ by
        dsimp [Function.comp_def]; ring_nf
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp0
      (Eventually.of_forall fun n ↦ mul_nonneg (Nat.cast_nonneg _) (aTerm_nonneg _ _ _)) ?_
    filter_upwards [eventually_ge_atTop 2, hm_top.eventually_ge_atTop 2,
      hC_top.eventually_gt_atTop 0, eventually_embedLowerSeq_le hC_div,
      hm_coe_top.eventually_ge_atTop (2 / c),
      hlog_m_div.eventually (gt_mem_nhds (by positivity : 0 < κ / 6))]
      with n hn2 hm2 hC_pos hm_le hmc2 hlog_small
    set m := embedLowerSeq C n
    set R := Nat.floor (c * (m : ℝ))
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
    have hm_lt : (m : ℝ) < 2 * Real.logb 2 (n : ℝ) + 1 := by
      have hCD_pos : 0 < C n / Real.log (n : ℝ) := div_pos hC_pos hlogn_pos
      linarith
    have hcm_ge2 : 2 ≤ c * (m : ℝ) := (div_le_iff₀' hc_pos).mp hmc2
    have hR_le_cm : (R : ℝ) ≤ c * (m : ℝ) := Nat.floor_le (by positivity)
    have hR_gt : c * (m : ℝ) - 1 < (R : ℝ) := by
      linarith [Nat.lt_floor_add_one (c * (m : ℝ))]
    have hR_ge_half : (c / 2) * (m : ℝ) ≤ (R : ℝ) := by linarith
    have hR_pos : 0 < (R : ℝ) := lt_of_lt_of_le (by positivity) hR_ge_half
    have hR_le_m : (R : ℝ) ≤ (m : ℝ) := hR_le_cm.trans (by nlinarith)
    have hexp_eq :
        (m : ℝ) * aTerm n m R =
          Real.exp ((2 * (R : ℝ) + 1) * Real.log (m : ℝ) +
            (R.choose 2 : ℝ) * Real.log 2 - (R : ℝ) * Real.log (n : ℝ)) := by
      rw [aTerm]
      have h1 : (m : ℝ) * ((2 : ℝ) ^ R.choose 2 * ((m : ℝ) ^ (2 * R) / (n : ℝ) ^ R)) =
          (m : ℝ) ^ (2 * R + 1) * (2 : ℝ) ^ R.choose 2 / (n : ℝ) ^ R := by
        rw [pow_succ']; ring
      have hm_pow : (m : ℝ) ^ (2 * R + 1) = Real.exp ((2 * (R : ℝ) + 1) * Real.log (m : ℝ)) := by
        conv_lhs => rw [← Real.exp_log hm_pos, ← Real.exp_nat_mul]
        push_cast; rfl
      have h2_pow : (2 : ℝ) ^ R.choose 2 = Real.exp ((R.choose 2 : ℝ) * Real.log 2) := by
        conv_lhs => rw [← Real.exp_log two_pos, ← Real.exp_nat_mul]
      have hn_pow : (n : ℝ) ^ R = Real.exp ((R : ℝ) * Real.log (n : ℝ)) := by
        conv_lhs => rw [← Real.exp_log hn_pos, ← Real.exp_nat_mul]
      rw [h1, hm_pow, h2_pow, hn_pow, ← Real.exp_add, ← Real.exp_sub]
    have hlogn_gt : ((m : ℝ) - 1) / 2 * Real.log 2 < Real.log (n : ℝ) := by
      rw [Real.logb] at hm_lt
      have hmul := mul_lt_mul_of_pos_right hm_lt (half_pos hlog2_pos)
      field_simp [hlog2_pos.ne'] at hmul ⊢
      linarith
    have hquad1 :
        (R.choose 2 : ℝ) * Real.log 2 - (R : ℝ) * Real.log (n : ℝ) ≤
          (Real.log 2 / 2) * ((R : ℝ) * ((R : ℝ) - (m : ℝ))) := by
      rw [cast_choose_two_aux]
      nlinarith [mul_le_mul_of_nonneg_left hlogn_gt.le hR_pos.le]
    have hquad2 :
        (Real.log 2 / 2) * ((R : ℝ) * ((R : ℝ) - (m : ℝ))) ≤ -κ * (m : ℝ) ^ 2 := by
      have hRm : (R : ℝ) - (m : ℝ) ≤ -(1 - c) * (m : ℝ) := by linarith
      have h1 : (R : ℝ) * ((R : ℝ) - (m : ℝ)) ≤ (R : ℝ) * (-(1 - c) * (m : ℝ)) :=
        mul_le_mul_of_nonneg_left hRm hR_pos.le
      have hneg : -(1 - c) * (m : ℝ) ≤ 0 := by
        have : 0 ≤ (1 - c) * (m : ℝ) := mul_nonneg (sub_nonneg.mpr hc_lt1.le) hm_pos.le
        linarith
      have h2 : (R : ℝ) * (-(1 - c) * (m : ℝ)) ≤ ((c / 2) * (m : ℝ)) * (-(1 - c) * (m : ℝ)) :=
        mul_le_mul_of_nonpos_right hR_ge_half hneg
      have hcomb : (R : ℝ) * ((R : ℝ) - (m : ℝ)) ≤ -(c * (1 - c) / 2) * (m : ℝ) ^ 2 := by
        nlinarith
      dsimp [κ]
      nlinarith [mul_le_mul_of_nonneg_left hcomb (half_pos hlog2_pos).le]
    have hlog_term :
        (2 * (R : ℝ) + 1) * Real.log (m : ℝ) ≤ (κ / 2) * (m : ℝ) ^ 2 := by
      have hlog_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m))
      have hlog_le : Real.log (m : ℝ) ≤ (κ / 6) * (m : ℝ) :=
        ((div_lt_iff₀ hm_pos).mp hlog_small).le
      have h2R1 : 2 * (R : ℝ) + 1 ≤ 3 * (m : ℝ) := by
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
        linarith
      calc
        (2 * (R : ℝ) + 1) * Real.log (m : ℝ) ≤ (3 * (m : ℝ)) * ((κ / 6) * (m : ℝ)) :=
          mul_le_mul h2R1 hlog_le hlog_nn (by positivity)
        _ = (κ / 2) * (m : ℝ) ^ 2 := by ring
    have hm_sq : (m : ℝ) ≤ (m : ℝ) ^ 2 := by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
      nlinarith
    rw [hexp_eq]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hhi : Tendsto
      (fun n : ℕ ↦
        1 + (1 / (1 - (embedLowerSeq C n : ℝ) / (n : ℝ)) ^ (embedLowerSeq C n)) *
          ((embedLowerSeq C n : ℝ) * aTerm n (embedLowerSeq C n) 1 +
            (embedLowerSeq C n : ℝ) *
              aTerm n (embedLowerSeq C n) (Nat.floor (c * (embedLowerSeq C n : ℝ)))))
      atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add (hinv_factor.mul (hma1.add hmaR))
  have hdiv_mn := tendsto_pow_div_natCast_of_isBigO_log hm_bigO le_rfl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_ge_atTop 2,
      hdiv_mn.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hn2 hmn_half
    set m := embedLowerSeq C n
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hmn_lt : (m : ℝ) < (n : ℝ) := by
      rw [pow_one, div_lt_iff₀ hn_pos] at hmn_half; linarith
    have hmn : m ≤ n := (Nat.cast_lt.mp hmn_lt).le
    have hdesc_pos : (0 : ℝ) < (n.descFactorial m : ℝ) :=
      Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hmn)
    rw [embedBoundS1_def, Fintype.card_fin, Fintype.card_fin]
    have h0_mem : 0 ∈ (Finset.Icc 0 m).filter (fun r : ℕ ↦ (r : ℝ) ≤ c * (m : ℝ)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le m⟩,
        by rw [Nat.cast_zero]; positivity⟩
    have hfg_one : ∀ fg ∈ embedPairSet (Fin m) (Fin n) 0,
        (max p (1 - p)) ^
          (m.choose 2 - Fintype.card (embedAuxGraph fg.1 fg.2).ConnectedComponent) = 1 := by
      intro fg hfg
      have hc0 := card_embedComponents_eq_of_inter_eq_zero fg.1 fg.2 (mem_embedPairSet.mp hfg)
      rw [Fintype.card_fin] at hc0
      rw [hc0, Nat.sub_self, pow_zero]
    refine le_trans ?_ (Finset.single_le_sum (fun r _ ↦ by positivity) h0_mem)
    rw [Finset.sum_congr rfl hfg_one, Finset.sum_const, nsmul_eq_mul, mul_one,
      card_embedPairSet (Fin m) (Fin n) 0, Fintype.card_fin, Fintype.card_fin]
    simp only [Nat.choose_zero_succ, pow_zero, one_mul, Nat.choose_zero_right,
      Nat.descFactorial_zero, mul_one, Nat.sub_zero, Nat.cast_mul]
    exact le_of_eq (by field_simp [hdesc_pos.ne'])
  · filter_upwards [eventually_ge_atTop 2, hm_top.eventually_ge_atTop 2,
      hm_coe_top.eventually_ge_atTop (1 / c),
      hdiv_mn.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
      with n hn2 hm2 hmc1 hmn_half
    set m := embedLowerSeq C n
    set R := Nat.floor (c * (m : ℝ))
    let termS : ℕ → ℝ := fun r ↦
      1 / (n.descFactorial m : ℝ) ^ 2 *
        ((2 : ℝ) ^ r.choose 2 *
          ∑ fg ∈ embedPairSet (Fin m) (Fin n) r,
            (max p (1 - p)) ^
              (m.choose 2 - Fintype.card (embedAuxGraph fg.1 fg.2).ConnectedComponent))
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hmn_lt : 2 * (m : ℝ) < (n : ℝ) := by
      rw [pow_one, div_lt_iff₀ hn_pos] at hmn_half; linarith
    have hmn : m < n := (Nat.cast_lt (α := ℝ)).mp (by linarith [Nat.cast_nonneg (α := ℝ) m])
    have hdesc_pos : (0 : ℝ) < (n.descFactorial m : ℝ) :=
      Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hmn.le)
    have hcm_ge1 : (1 : ℝ) ≤ c * (m : ℝ) := (div_le_iff₀' hc_pos).mp hmc1
    have h1_le_R : 1 ≤ R := Nat.le_floor (by exact_mod_cast hcm_ge1)
    have hR_le_m : R ≤ m := by
      have : c * (m : ℝ) ≤ (m : ℝ) := by nlinarith [show (0 : ℝ) ≤ m by positivity]
      exact (Nat.floor_le_floor this).trans_eq (Nat.floor_natCast m)
    have hfilter_eq :
        (Finset.Icc 0 m).filter (fun r : ℕ ↦ (r : ℝ) ≤ c * (m : ℝ)) =
          insert 0 (Finset.Icc 1 R) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_Icc, zero_le, true_and, Finset.mem_insert]
      rw [← Nat.le_floor_iff (by positivity : 0 ≤ c * (m : ℝ))]
      change r ≤ m ∧ r ≤ R ↔ r = 0 ∨ 1 ≤ r ∧ r ≤ R
      omega
    rw [embedBoundS1_def, Fintype.card_fin, Fintype.card_fin, hfilter_eq]
    change ∑ r ∈ insert 0 (Finset.Icc 1 R), termS r ≤ _
    rw [Finset.sum_insert (by simp)]
    have h0_le_one : termS 0 ≤ 1 := by
      dsimp [termS]
      have hsum0 : ∑ fg ∈ embedPairSet (Fin m) (Fin n) 0,
          (max p (1 - p)) ^
            (m.choose 2 - Fintype.card (embedAuxGraph fg.1 fg.2).ConnectedComponent) ≤
          ((embedPairSet (Fin m) (Fin n) 0).card : ℝ) := by
        refine (Finset.sum_le_sum fun _ _ ↦ pow_le_one₀ hpmax_pos.le hpmax_lt1.le).trans_eq ?_
        simp
      calc
        1 / (n.descFactorial m : ℝ) ^ 2 *
            ((2 : ℝ) ^ (0 : ℕ).choose 2 *
              ∑ fg ∈ embedPairSet (Fin m) (Fin n) 0,
                (max p (1 - p)) ^
                  (m.choose 2 - Fintype.card (embedAuxGraph fg.1 fg.2).ConnectedComponent))
            ≤ 1 / (n.descFactorial m : ℝ) ^ 2 *
                ((2 : ℝ) ^ (0 : ℕ).choose 2 * ((embedPairSet (Fin m) (Fin n) 0).card : ℝ)) := by
              gcongr
        _ = ((n - m).descFactorial m : ℝ) / (n.descFactorial m : ℝ) := by
              rw [card_embedPairSet (Fin m) (Fin n) 0, Fintype.card_fin, Fintype.card_fin]
              simp only [Nat.choose_zero_succ, pow_zero, one_mul, Nat.choose_zero_right,
                Nat.descFactorial_zero, mul_one, Nat.sub_zero, Nat.cast_mul]
              field_simp [hdesc_pos.ne']
        _ ≤ 1 := div_le_one_of_le₀
              (by exact_mod_cast descFactorial_mono_left (Nat.sub_le n m) m)
              hdesc_pos.le
    have hr_bound : ∀ r ∈ Finset.Icc 1 R,
        termS r ≤ (1 / (1 - (m : ℝ) / (n : ℝ)) ^ m) * aTerm n m r := by
      intro r hrI
      dsimp [termS]
      have hr_le_m : r ≤ m := (Finset.mem_Icc.mp hrI).2.trans hR_le_m
      have hsum_fg : ∑ fg ∈ embedPairSet (Fin m) (Fin n) r,
          (max p (1 - p)) ^
            (m.choose 2 - Fintype.card (embedAuxGraph fg.1 fg.2).ConnectedComponent) ≤
          ((embedPairSet (Fin m) (Fin n) r).card : ℝ) :=
        (Finset.sum_le_sum fun _ _ ↦ pow_le_one₀ hpmax_pos.le hpmax_lt1.le).trans_eq (by simp)
      have hchoose_desc : m.choose r * m.descFactorial r ≤ m ^ (2 * r) := by
        have hch : m.choose r ≤ m.descFactorial r := by
          rw [Nat.descFactorial_eq_factorial_mul_choose]
          exact Nat.le_mul_of_pos_left _ (Nat.factorial_pos r)
        have hdp := descFactorial_le_pow_aux m r
        exact (Nat.mul_le_mul (hch.trans hdp) hdp).trans_eq (by rw [← pow_add, two_mul])
      have hnm_pos : (0 : ℝ) < ((n - m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have h1mn_pos : 0 < 1 - (m : ℝ) / (n : ℝ) := by
        rw [sub_pos, div_lt_one hn_pos]; exact_mod_cast hmn
      have hratio_desc :
          (((n - m).descFactorial (m - r) : ℕ) : ℝ) / (n.descFactorial m : ℝ) ≤
            (1 / (1 - (m : ℝ) / (n : ℝ)) ^ m) * (1 / (n : ℝ) ^ r) := by
        have hstep1 :
            (((n - m).descFactorial (m - r) : ℕ) : ℝ) / (n.descFactorial m : ℝ) ≤
              ((n - m : ℕ) : ℝ) ^ (m - r) / ((n - m : ℕ) : ℝ) ^ m :=
          div_le_div₀ (by positivity)
            (by exact_mod_cast descFactorial_le_pow_aux (n - m) (m - r))
            (pow_pos hnm_pos m) (by exact_mod_cast sub_pow_le_descFactorial n m)
        have hstep2 :
            ((n - m : ℕ) : ℝ) ^ (m - r) / ((n - m : ℕ) : ℝ) ^ m =
              (1 / (1 - (m : ℝ) / (n : ℝ)) ^ r) * (1 / (n : ℝ) ^ r) := by
          have hpow_split : ((n - m : ℕ) : ℝ) ^ m =
              ((n - m : ℕ) : ℝ) ^ (m - r) * ((n - m : ℕ) : ℝ) ^ r := by
            rw [← pow_add, Nat.sub_add_cancel hr_le_m]
          have hnm_eq : ((n - m : ℕ) : ℝ) = (n : ℝ) * (1 - (m : ℝ) / (n : ℝ)) := by
            rw [Nat.cast_sub hmn.le]; field_simp [hn_pos.ne']
          rw [hpow_split, div_mul_eq_div_div, div_self (pow_ne_zero _ hnm_pos.ne'),
            hnm_eq, mul_pow]; ring
        have hinv_mono :
            1 / (1 - (m : ℝ) / (n : ℝ)) ^ r ≤ 1 / (1 - (m : ℝ) / (n : ℝ)) ^ m :=
          one_div_le_one_div_of_le (pow_pos h1mn_pos m)
            (pow_le_pow_of_le_one h1mn_pos.le
              (by linarith [show 0 ≤ (m : ℝ) / (n : ℝ) by positivity]) hr_le_m)
        exact hstep1.trans (hstep2.trans_le (mul_le_mul_of_nonneg_right hinv_mono (by positivity)))
      calc
        1 / (n.descFactorial m : ℝ) ^ 2 *
            ((2 : ℝ) ^ r.choose 2 *
              ∑ fg ∈ embedPairSet (Fin m) (Fin n) r,
                (max p (1 - p)) ^
                  (m.choose 2 - Fintype.card (embedAuxGraph fg.1 fg.2).ConnectedComponent))
            ≤ 1 / (n.descFactorial m : ℝ) ^ 2 *
                ((2 : ℝ) ^ r.choose 2 * ((embedPairSet (Fin m) (Fin n) r).card : ℝ)) := by gcongr
        _ = (2 : ℝ) ^ r.choose 2 * ((m.choose r * m.descFactorial r : ℕ) : ℝ) *
              ((((n - m).descFactorial (m - r) : ℕ) : ℝ) / (n.descFactorial m : ℝ)) := by
              rw [card_embedPairSet (Fin m) (Fin n) r, Fintype.card_fin, Fintype.card_fin]
              push_cast; field_simp [hdesc_pos.ne']
        _ ≤ (2 : ℝ) ^ r.choose 2 * ((m ^ (2 * r) : ℕ) : ℝ) *
              ((1 / (1 - (m : ℝ) / (n : ℝ)) ^ m) * (1 / (n : ℝ) ^ r)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (by exact_mod_cast hchoose_desc)
                (by positivity)) hratio_desc (by positivity) (by positivity)
        _ = (1 / (1 - (m : ℝ) / (n : ℝ)) ^ m) * aTerm n m r := by
              rw [aTerm]; push_cast; ring
    have hsum_a :
        ∑ r ∈ Finset.Icc 1 R, aTerm n m r ≤
          (m : ℝ) * aTerm n m 1 + (m : ℝ) * aTerm n m R := by
      have hcard : (Finset.Icc 1 R).card ≤ m := by rw [Nat.card_Icc]; omega
      have hmax_le : max (aTerm n m 1) (aTerm n m R) ≤ aTerm n m 1 + aTerm n m R :=
        max_le (le_add_of_nonneg_right (aTerm_nonneg n m R))
          (le_add_of_nonneg_left (aTerm_nonneg n m 1))
      calc
        ∑ r ∈ Finset.Icc 1 R, aTerm n m r
            ≤ ∑ _r ∈ Finset.Icc 1 R, max (aTerm n m 1) (aTerm n m R) :=
          Finset.sum_le_sum fun r hrI ↦
            le_max_of_mul_step_mono (aTerm_nonneg n m) (aTerm_succ n m) (aTerm_ratio_mono n m)
              (Finset.mem_Icc.mp hrI).1 (Finset.mem_Icc.mp hrI).2
        _ = ((Finset.Icc 1 R).card : ℝ) * max (aTerm n m 1) (aTerm n m R) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (m : ℝ) * (aTerm n m 1 + aTerm n m R) :=
          mul_le_mul (by exact_mod_cast hcard) hmax_le
            (le_max_of_le_left (aTerm_nonneg n m 1)) (Nat.cast_nonneg m)
        _ = (m : ℝ) * aTerm n m 1 + (m : ℝ) * aTerm n m R := by ring
    have h1mn_nn : 0 ≤ 1 / (1 - (m : ℝ) / (n : ℝ)) ^ m := by
      have hpos : 0 < 1 - (m : ℝ) / (n : ℝ) := by
        rw [sub_pos, div_lt_one hn_pos]; exact_mod_cast hmn
      exact one_div_nonneg.mpr (pow_nonneg hpos.le m)
    calc
      termS 0 + ∑ r ∈ Finset.Icc 1 R, termS r
          ≤ 1 + ∑ r ∈ Finset.Icc 1 R, (1 / (1 - (m : ℝ) / (n : ℝ)) ^ m) * aTerm n m r :=
        add_le_add h0_le_one (Finset.sum_le_sum hr_bound)
      _ = 1 + (1 / (1 - (m : ℝ) / (n : ℝ)) ^ m) * ∑ r ∈ Finset.Icc 1 R, aTerm n m r := by
        rw [Finset.mul_sum]
      _ ≤ 1 + (1 / (1 - (m : ℝ) / (n : ℝ)) ^ m) *
            ((m : ℝ) * aTerm n m 1 + (m : ℝ) * aTerm n m R) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum_a h1mn_nn)

/-- Limsup form of `tendsto_embedBoundS1_one`. -/
theorem limsup_embedBoundS1_eq_one {c p : ℝ} (hc : c ∈ Set.Ioo (1 / 2 : ℝ) 1)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) {C : ℕ → ℝ}
    (hC_top : Tendsto C atTop atTop)
    (hC_div : Tendsto (fun n : ℕ ↦ C n / Real.log n) atTop (𝓝 0)) :
    Filter.limsup
      (fun n : ℕ ↦ embedBoundS1 (Fin (embedLowerSeq C n)) (Fin n) p c) atTop = 1 :=
  (tendsto_embedBoundS1_one hc hp hC_top hC_div).limsup_eq

private lemma multinomial_three_eq_choose_mul_choose {l r m : ℕ} (hlr : l ≤ r) (hrm : r ≤ m) :
    Nat.multinomial Finset.univ ![l, r - l, m - r] = m.choose r * r.choose l := by
  have hspec := Nat.multinomial_spec Finset.univ ![l, r - l, m - r]
  simp only [Fin.prod_univ_three, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hspec
  rw [show l + (r - l) + (m - r) = m by omega] at hspec
  apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < l ! * (r - l)! * (m - r)!)
  rw [hspec]; symm
  calc
    l ! * (r - l)! * (m - r)! * (m.choose r * r.choose l)
        = m.choose r * (r.choose l * l ! * (r - l)!) * (m - r)! := by ring
    _ = m.choose r * r ! * (m - r)! := by rw [Nat.choose_mul_factorial_mul_factorial hlr]
    _ = m ! := Nat.choose_mul_factorial_mul_factorial hrm

private lemma choose_succ_mul_eq {m r : ℕ} (hr : r < m) :
    m.choose (r + 1) * (r + 1) = m.choose r * (m - r) := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (Nat.succ_le_of_lt hr)
  have h2 := Nat.choose_mul_factorial_mul_factorial hr.le
  have hfac1 : (r + 1)! = (r + 1) * r ! := Nat.factorial_succ r
  have hfac2 : (m - r)! = (m - r) * (m - (r + 1))! := by
    have hsub : m - r = (m - (r + 1)) + 1 := by omega
    rw [hsub, Nat.factorial_succ, ← hsub]
  apply Nat.eq_of_mul_eq_mul_right (by positivity : 0 < r ! * (m - (r + 1))!)
  calc
    m.choose (r + 1) * (r + 1) * (r ! * (m - (r + 1))!)
        = m.choose (r + 1) * ((r + 1) * r !) * (m - (r + 1))! := by ring
    _ = m ! := by rw [← hfac1]; exact h1
    _ = m.choose r * r ! * ((m - r) * (m - (r + 1))!) := by rw [← hfac2]; exact h2.symm
    _ = m.choose r * (m - r) * (r ! * (m - (r + 1))!) := by ring

private lemma sum_Ico_le_of_two_mul_le {b : ℕ → ℝ} {a d : ℕ} (had : a ≤ d) (hba : 0 ≤ b a)
    (hstep : ∀ r, a ≤ r → r < d → 2 * b r ≤ b (r + 1)) :
    ∑ r ∈ Finset.Ico a d, b r ≤ b d := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le had
  clear had
  induction k with
  | zero => simpa using hba
  | succ k ih =>
    have hk : ∑ r ∈ Finset.Ico a (a + k), b r ≤ b (a + k) :=
      ih fun r har hrd ↦ hstep r har (by omega)
    have hlast : 2 * b (a + k) ≤ b (a + k + 1) :=
      hstep (a + k) (Nat.le_add_right a k) (by omega)
    rw [show a + (k + 1) = (a + k) + 1 by ring, Finset.sum_Ico_succ_top (Nat.le_add_right a k)]
    linarith

/-- Along `embedLowerSeq C`, `embedBoundS2 (Fin (embedLowerSeq C n)) (Fin n) p c` converges to `0`
for any `c ∈ (1 / 2, 1)` and `p ∈ (0, 1)` when `C n → ∞` and `C n / log n → 0`. -/
theorem tendsto_embedBoundS2_zero {c p : ℝ} (hc : c ∈ Set.Ioo (1 / 2 : ℝ) 1)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) {C : ℕ → ℝ}
    (hC_top : Tendsto C atTop atTop)
    (hC_div : Tendsto (fun n : ℕ ↦ C n / Real.log n) atTop (𝓝 0)) :
    Tendsto
      (fun n : ℕ ↦ embedBoundS2 (Fin (embedLowerSeq C n)) (Fin n) p c)
      atTop (𝓝 0) := by
  have hm_bigO := isBigO_embedLowerSeq_log hC_div
  have hm_top := tendsto_embedLowerSeq_atTop hC_div
  have hm_coe_top := tendsto_embedLowerSeq_coe_atTop hC_div
  have hc_pos : 0 < c := by linarith [hc.1]
  have hc_lt1 : c < 1 := hc.2
  have h2c_sub1_pos : 0 < 2 * c - 1 := by linarith [hc.1]
  set pmax := max p (1 - p)
  have hpmax_pos : 0 < pmax := lt_of_lt_of_le hp.1 (le_max_left _ _)
  have hpmax_lt1 : pmax < 1 := max_lt hp.2 (by linarith [hp.1])
  let θ : ℕ → ℝ := fun m ↦ pmax ^ ((c * (m : ℝ) - 3) / 4)
  have hdesc_inv : Tendsto
      (fun n : ℕ ↦
        (n : ℝ) ^ (embedLowerSeq C n) / (n.descFactorial (embedLowerSeq C n) : ℝ))
      atTop (𝓝 1) := by
    have h := (tendsto_descFactorial_div_pow hm_bigO).inv₀ one_ne_zero
    rw [inv_one] at h
    exact h.congr fun n ↦ inv_div _ _
  have hm_theta : Tendsto
      (fun n : ℕ ↦ (1 + (embedLowerSeq C n : ℝ) * θ (embedLowerSeq C n)) ^ (embedLowerSeq C n))
      atTop (𝓝 1) := by
    set α : ℝ := -Real.log pmax
    have hα_pos : 0 < α := neg_pos.mpr (Real.log_neg hpmax_pos hpmax_lt1)
    have hsq_th : Tendsto
        (fun n : ℕ ↦ (embedLowerSeq C n : ℝ) ^ 2 * θ (embedLowerSeq C n))
        atTop (𝓝 0) := by
      have hconst_inv : Tendsto
          (fun n : ℕ ↦ (27 / (α * c / 8) ^ 3) / (embedLowerSeq C n : ℝ))
          atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hm_coe_top
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hconst_inv
        (Eventually.of_forall fun n ↦
          mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hpmax_pos.le _)) ?_
      filter_upwards [hm_coe_top.eventually_ge_atTop (6 / c),
        hm_top.eventually_ge_atTop 1] with n hmc6 hm1
      set m := embedLowerSeq C n
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
      have hcm_ge6 : 6 ≤ c * (m : ℝ) := (div_le_iff₀' hc_pos).mp hmc6
      set u : ℝ := (α * c / 8) * (m : ℝ)
      have hu_pos : 0 < u := by positivity
      have hth_le_exp : θ m ≤ Real.exp (-u) := by
        dsimp [θ]
        rw [Real.rpow_def_of_pos hpmax_pos]
        refine Real.exp_le_exp.mpr ?_
        have hlog_eq : Real.log pmax = -α := by dsimp [α]; ring
        rw [hlog_eq]; dsimp [u]; nlinarith
      have hexp_cube : (u / 3) ^ 3 ≤ Real.exp u := by
        have h1 : u / 3 ≤ Real.exp (u / 3) := by linarith [Real.add_one_le_exp (u / 3)]
        calc
          (u / 3) ^ 3 ≤ (Real.exp (u / 3)) ^ 3 := pow_le_pow_left₀ (by positivity) h1 3
          _ = Real.exp ((3 : ℕ) * (u / 3)) := (Real.exp_nat_mul _ 3).symm
          _ = Real.exp u := by push_cast; ring_nf
      have hexp_neg_le : Real.exp (-u) ≤ 27 / u ^ 3 := by
        rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos u),
          div_mul_eq_mul_div, one_le_div (pow_pos hu_pos 3)]
        linarith
      calc
        (m : ℝ) ^ 2 * θ m ≤ (m : ℝ) ^ 2 * (27 / u ^ 3) :=
          mul_le_mul_of_nonneg_left (hth_le_exp.trans hexp_neg_le) (sq_nonneg _)
        _ = (27 / (α * c / 8) ^ 3) / (m : ℝ) := by
          dsimp [u]; field_simp [hm_pos.ne', hα_pos.ne', hc_pos.ne']
    have hexp1 : Tendsto
        (fun n : ℕ ↦ Real.exp ((embedLowerSeq C n : ℝ) ^ 2 * θ (embedLowerSeq C n)))
        atTop (𝓝 1) := by
      simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp hsq_th
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp1
      (Eventually.of_forall fun _ ↦
        one_le_pow₀ (le_add_of_nonneg_right
          (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hpmax_pos.le _))))
      (Eventually.of_forall fun n ↦ ?_)
    set m := embedLowerSeq C n
    have hnn : 0 ≤ (m : ℝ) * θ m :=
      mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hpmax_pos.le _)
    calc
      (1 + (m : ℝ) * θ m) ^ m ≤ (Real.exp ((m : ℝ) * θ m)) ^ m :=
        pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp ((m : ℝ) * θ m)]) m
      _ = Real.exp ((m : ℝ) ^ 2 * θ m) := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hbm_zero := tendsto_inv_pow_mul_two_pow_choose_embedLowerSeq hC_top hC_div
  have hupper_zero : Tendsto
      (fun n : ℕ ↦
        ((n : ℝ) ^ (embedLowerSeq C n) / (n.descFactorial (embedLowerSeq C n) : ℝ)) *
          ((1 + (embedLowerSeq C n : ℝ) * θ (embedLowerSeq C n)) ^ (embedLowerSeq C n)) *
          (3 * ((1 / (n : ℝ) ^ (embedLowerSeq C n)) * (2 : ℝ) ^ (embedLowerSeq C n).choose 2)))
      atTop (𝓝 0) := by
    simpa using (hdesc_inv.mul hm_theta).mul (hbm_zero.const_mul 3)
  have hdiv_mn := tendsto_pow_div_natCast_of_isBigO_log hm_bigO le_rfl
  have hrpow_top : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (2 * c - 1)) atTop atTop :=
    (tendsto_rpow_atTop h2c_sub1_pos).comp tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_zero
    (Eventually.of_forall fun n ↦ by rw [embedBoundS2_def]; positivity) ?_
  filter_upwards [eventually_ge_atTop 2,
    eventually_two_logb_sub_one_lt_embedLowerSeq hC_div,
    hm_coe_top.eventually_ge_atTop (4 / c),
    hm_coe_top.eventually_ge_atTop (6 / (1 - c)),
    hdiv_mn.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
    hrpow_top.eventually_ge_atTop (16 / (1 - c))]
    with n hn2 hm_gt_logb hmc4 hm1c6 hmn_quarter hn_rpow
  set m := embedLowerSeq C n
  set R := Nat.floor (c * (m : ℝ))
  let cExp : (Fin m ↪ Fin n) × (Fin m ↪ Fin n) → ℕ := fun fg ↦
    m.choose 2 - Fintype.card (embedAuxGraph fg.1 fg.2).ConnectedComponent
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1c_pos : 0 < 1 - c := sub_pos.mpr hc_lt1
  have hcm_ge4 : 4 ≤ c * (m : ℝ) := (div_le_iff₀' hc_pos).mp hmc4
  have h1cm_ge6 : 6 ≤ (1 - c) * (m : ℝ) := (div_le_iff₀' h1c_pos).mp hm1c6
  have hmn_lt : 4 * (m : ℝ) < (n : ℝ) := by
    rw [pow_one, div_lt_iff₀ hn_pos] at hmn_quarter; linarith
  have hmn : m ≤ n := ((Nat.cast_lt (α := ℝ)).mp (by linarith [Nat.cast_nonneg (α := ℝ) m])).le
  have hdesc_pos : (0 : ℝ) < (n.descFactorial m : ℝ) :=
    Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hmn)
  have hR_ge4 : 4 ≤ R := Nat.le_floor hcm_ge4
  have hR_le_cm : (R : ℝ) ≤ c * (m : ℝ) := Nat.floor_le (by positivity)
  have hR_add4_le_m : R + 4 ≤ m :=
    Nat.cast_le.mp (by push_cast; linarith : ((R + 4 : ℕ) : ℝ) ≤ (m : ℝ))
  have hfilter_eq :
      (Finset.Icc 0 m).filter (fun r : ℕ ↦ c * (m : ℝ) < (r : ℝ)) =
        Finset.Icc (R + 1) m := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_Icc, zero_le, true_and]
    rw [← Nat.floor_lt (by positivity : 0 ≤ c * (m : ℝ))]
    change r ≤ m ∧ R < r ↔ R + 1 ≤ r ∧ r ≤ m
    omega
  let bTerm : ℕ → ℝ := fun r ↦
    (1 / (n : ℝ) ^ r) * (m.choose r : ℝ) * (2 : ℝ) ^ r.choose 2
  have hb_nn : ∀ r, 0 ≤ bTerm r := fun r ↦
    mul_nonneg
      (mul_nonneg (one_div_nonneg.mpr (pow_nonneg (Nat.cast_nonneg _) _)) (Nat.cast_nonneg _))
      (pow_nonneg zero_le_two _)
  have hr_bound : ∀ r ∈ Finset.Icc (R + 1) m,
      1 / (n.descFactorial m : ℝ) ^ 2 *
        ((2 : ℝ) ^ r.choose 2 * ∑ fg ∈ embedPairSet (Fin m) (Fin n) r, pmax ^ cExp fg) ≤
        ((n : ℝ) ^ m / (n.descFactorial m : ℝ)) * ((1 + (m : ℝ) * θ m) ^ m) * bTerm r := by
    intro r hrI
    obtain ⟨hR1_le_r, hr_le_m⟩ := Finset.mem_Icc.mp hrI
    have hcm_lt_r : c * (m : ℝ) < (r : ℝ) :=
      (Nat.floor_lt (by positivity : 0 ≤ c * (m : ℝ))).mp (by omega : R < r)
    rw [← biUnion_embedPairAgreeSet (Fin m) (Fin n) r,
      Finset.sum_biUnion ((pairwiseDisjoint_embedPairAgreeSet (Fin m) (Fin n) r).subset
        (Set.subset_univ _))]
    have hl_bound : ∀ l ∈ Finset.Icc 0 r,
        ∑ fg ∈ embedPairAgreeSet (Fin m) (Fin n) r l, pmax ^ cExp fg ≤
        ((n.descFactorial m : ℝ) * ((n : ℝ) ^ (m - r)) * (m.choose r : ℝ)) *
          ((r.choose l : ℝ) * ((m : ℝ) * θ m) ^ (r - l)) := by
      intro l hlI
      have hlr : l ≤ r := (Finset.mem_Icc.mp hlI).2
      have hfg_pow : ∀ fg ∈ embedPairAgreeSet (Fin m) (Fin n) r l,
          pmax ^ cExp fg ≤ θ m ^ (r - l) := by
        intro fg hfg
        obtain ⟨hfg_r, hfg_l⟩ := mem_embedPairAgreeSet.mp hfg
        have hr_fg := mem_embedPairSet.mp hfg_r
        have hcomp_le : Fintype.card (embedAuxGraph fg.1 fg.2).ConnectedComponent ≤ m.choose 2 := by
          simpa using card_embedComponents_le_choose_two fg.1 fg.2
        have hsub_ge := sub_card_embedComponents_ge fg.1 fg.2 hr_fg hfg_l
        rw [Fintype.card_fin] at hsub_ge
        have hexp_le : ((c * (m : ℝ) - 3) / 4) * ((r - l : ℕ) : ℝ) ≤ (cExp fg : ℝ) := by
          dsimp [cExp]
          rw [Nat.cast_sub hlr, Nat.cast_sub hcomp_le]
          have hrl_nn : 0 ≤ (r : ℝ) - (l : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr hlr)
          calc
            ((c * (m : ℝ) - 3) / 4) * ((r : ℝ) - (l : ℝ))
                ≤ (((r : ℝ) - 3) / 4) * ((r : ℝ) - (l : ℝ)) :=
              mul_le_mul_of_nonneg_right (by linarith) hrl_nn
            _ = (((r : ℝ) - (l : ℝ)) * ((r : ℝ) - 3)) / 4 := by ring
            _ ≤ (m.choose 2 : ℝ) -
                  (Fintype.card (embedAuxGraph fg.1 fg.2).ConnectedComponent : ℝ) := hsub_ge
        calc
          pmax ^ cExp fg = pmax ^ (cExp fg : ℝ) := (Real.rpow_natCast _ _).symm
          _ ≤ pmax ^ (((c * (m : ℝ) - 3) / 4) * ((r - l : ℕ) : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_ge hpmax_pos hpmax_lt1.le hexp_le
          _ = θ m ^ (r - l) := by dsimp [θ]; rw [Real.rpow_mul hpmax_pos.le, Real.rpow_natCast]
      have hcard_agree :
          (embedPairAgreeSet (Fin m) (Fin n) r l).card ≤
            n.descFactorial m * m.choose r * r.choose l * m ^ (r - l) * n ^ (m - r) := by
        have hsub : embedPairAgreeSet (Fin m) (Fin n) r l ⊆
            (Finset.Icc l r).biUnion (embedPairAgreeSet (Fin m) (Fin n) r) :=
          Finset.subset_biUnion_of_mem (embedPairAgreeSet (Fin m) (Fin n) r)
            (Finset.mem_Icc.mpr ⟨le_rfl, hlr⟩)
        have hbi := card_biUnion_embedPairAgreeSet_le (Fin m) (Fin n) hlr (by simpa using hr_le_m)
        rw [Fintype.card_fin, Fintype.card_fin,
          multinomial_three_eq_choose_mul_choose hlr hr_le_m] at hbi
        have hd1 : (m - l).descFactorial (r - l) ≤ m ^ (r - l) :=
          (descFactorial_le_pow_aux _ _).trans (Nat.pow_le_pow_left (Nat.sub_le m l) _)
        have hd2 : (n - m).descFactorial (m - r) ≤ n ^ (m - r) :=
          (descFactorial_le_pow_aux _ _).trans (Nat.pow_le_pow_left (Nat.sub_le n m) _)
        exact (Finset.card_le_card hsub).trans
          (hbi.trans ((Nat.mul_le_mul (Nat.mul_le_mul_left _ hd1) hd2).trans_eq (by ring)))
      calc
        ∑ fg ∈ embedPairAgreeSet (Fin m) (Fin n) r l, pmax ^ cExp fg
            ≤ ∑ _fg ∈ embedPairAgreeSet (Fin m) (Fin n) r l, θ m ^ (r - l) :=
          Finset.sum_le_sum hfg_pow
        _ = ((embedPairAgreeSet (Fin m) (Fin n) r l).card : ℝ) * θ m ^ (r - l) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((n.descFactorial m * m.choose r * r.choose l * m ^ (r - l) * n ^ (m - r) : ℕ) : ℝ) *
              θ m ^ (r - l) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_agree)
            (pow_nonneg (Real.rpow_nonneg hpmax_pos.le _) _)
        _ = ((n.descFactorial m : ℝ) * ((n : ℝ) ^ (m - r)) * (m.choose r : ℝ)) *
              ((r.choose l : ℝ) * ((m : ℝ) * θ m) ^ (r - l)) := by
          push_cast; rw [mul_pow]; ring
    have hbinom :
        ∑ l ∈ Finset.Icc 0 r, (r.choose l : ℝ) * ((m : ℝ) * θ m) ^ (r - l) ≤
          (1 + (m : ℝ) * θ m) ^ m := by
      have hIcc : Finset.Icc 0 r = Finset.range (r + 1) := by ext l; simp
      have hpow_r :
          ∑ l ∈ Finset.range (r + 1), (r.choose l : ℝ) * ((m : ℝ) * θ m) ^ (r - l) =
            (1 + (m : ℝ) * θ m) ^ r := by
        rw [add_pow]
        exact Finset.sum_congr rfl fun l _ ↦ by rw [one_pow, one_mul, mul_comm]
      rw [hIcc, hpow_r]
      exact pow_le_pow_right₀
        (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hpmax_pos.le _)))
        hr_le_m
    have hsum_l :
        ∑ l ∈ Finset.Icc 0 r, ∑ fg ∈ embedPairAgreeSet (Fin m) (Fin n) r l, pmax ^ cExp fg ≤
          ((n.descFactorial m : ℝ) * ((n : ℝ) ^ (m - r)) * (m.choose r : ℝ)) *
            ((1 + (m : ℝ) * θ m) ^ m) :=
      (Finset.sum_le_sum hl_bound).trans
        ((Finset.mul_sum _ _ _).symm.trans_le (mul_le_mul_of_nonneg_left hbinom (by positivity)))
    have hpow_sub : (n : ℝ) ^ (m - r) = (n : ℝ) ^ m * (1 / (n : ℝ) ^ r) := by
      have : (n : ℝ) ^ m = (n : ℝ) ^ (m - r) * (n : ℝ) ^ r := by
        rw [← pow_add, Nat.sub_add_cancel hr_le_m]
      rw [this]; field_simp [pow_ne_zero r hn_pos.ne']
    calc
      1 / (n.descFactorial m : ℝ) ^ 2 *
          ((2 : ℝ) ^ r.choose 2 *
            ∑ l ∈ Finset.Icc 0 r, ∑ fg ∈ embedPairAgreeSet (Fin m) (Fin n) r l, pmax ^ cExp fg)
          ≤ 1 / (n.descFactorial m : ℝ) ^ 2 *
              ((2 : ℝ) ^ r.choose 2 *
                (((n.descFactorial m : ℝ) * ((n : ℝ) ^ (m - r)) * (m.choose r : ℝ)) *
                  ((1 + (m : ℝ) * θ m) ^ m))) := by gcongr
      _ = ((n : ℝ) ^ m / (n.descFactorial m : ℝ)) * ((1 + (m : ℝ) * θ m) ^ m) * bTerm r := by
            dsimp [bTerm]; rw [hpow_sub]; field_simp [hdesc_pos.ne']
  let ratioB : ℕ → ℝ := fun r ↦
    (1 / (n : ℝ)) * (((m - r : ℕ) : ℝ) / ((r + 1 : ℕ) : ℝ)) * (2 : ℝ) ^ r
  have hb_step : ∀ r < m, bTerm (r + 1) = bTerm r * ratioB r := by
    intro r hr_lt
    dsimp [bTerm, ratioB]
    have hch : (m.choose (r + 1) : ℝ) * ((r + 1 : ℕ) : ℝ) =
        (m.choose r : ℝ) * ((m - r : ℕ) : ℝ) := by exact_mod_cast choose_succ_mul_eq hr_lt
    have hr1_ne : ((r + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hch_div : (m.choose (r + 1) : ℝ) =
        (m.choose r : ℝ) * (((m - r : ℕ) : ℝ) / ((r + 1 : ℕ) : ℝ)) := by
      calc
        (m.choose (r + 1) : ℝ)
            = (m.choose (r + 1) : ℝ) * ((r + 1 : ℕ) : ℝ) / ((r + 1 : ℕ) : ℝ) :=
          (mul_div_cancel_right₀ _ hr1_ne).symm
        _ = (m.choose r : ℝ) * ((m - r : ℕ) : ℝ) / ((r + 1 : ℕ) : ℝ) := by rw [hch]
        _ = (m.choose r : ℝ) * (((m - r : ℕ) : ℝ) / ((r + 1 : ℕ) : ℝ)) :=
          mul_div_assoc _ _ _
    rw [hch_div, choose_two_succ, pow_add, pow_succ]; ring
  have hratio_mono : ∀ r, R + 1 ≤ r → r + 3 ≤ m → ratioB r ≤ ratioB (r + 1) := by
    intro r hRr hrm3
    dsimp [ratioB]; rw [pow_succ]
    have hr1_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hr2_pos : (0 : ℝ) < ((r + 1 + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hnat_ineq : (m - r) * (r + 2) ≤ 2 * (m - (r + 1)) * (r + 1) := by
      set x := r + 1; set y := m - (r + 1)
      have hx : 3 ≤ x := by omega
      have hy : 2 ≤ y := by omega
      rw [show m - r = y + 1 by omega, show r + 2 = x + 1 by omega]; nlinarith
    have hreal_ineq :
        (((m - r : ℕ) : ℝ) / ((r + 1 : ℕ) : ℝ)) ≤
          2 * (((m - (r + 1) : ℕ) : ℝ) / ((r + 1 + 1 : ℕ) : ℝ)) := by
      rw [← mul_div_assoc, div_le_div_iff₀ hr1_pos hr2_pos]; exact_mod_cast hnat_ineq
    calc
      1 / (n : ℝ) * (((m - r : ℕ) : ℝ) / ((r + 1 : ℕ) : ℝ)) * (2 : ℝ) ^ r
          ≤ 1 / (n : ℝ) * (2 * (((m - (r + 1) : ℕ) : ℝ) / ((r + 1 + 1 : ℕ) : ℝ))) *
              (2 : ℝ) ^ r := by gcongr
      _ = 1 / (n : ℝ) * (((m - (r + 1) : ℕ) : ℝ) / ((r + 1 + 1 : ℕ) : ℝ)) *
            ((2 : ℝ) ^ r * 2) := by ring
  have hratio_base : 2 ≤ ratioB (R + 1) := by
    dsimp [ratioB]
    have hnum_ge : ((1 - c) / 2) * (m : ℝ) ≤ ((m - (R + 1) : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : R + 1 ≤ m)]; push_cast; linarith
    have hden_le : ((R + 1 + 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by
      push_cast
      have : (4 : ℝ) ≤ (m : ℝ) := by linarith [show c * (m : ℝ) ≤ (m : ℝ) by nlinarith]
      linarith
    have hm_pos : (0 : ℝ) < (m : ℝ) :=
      (mul_pos_iff_of_pos_left hc_pos).mp (by linarith : (0 : ℝ) < c * (m : ℝ))
    have hR2_pos : (0 : ℝ) < ((R + 1 + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hfrac_ge : (1 - c) / 4 ≤ (((m - (R + 1) : ℕ) : ℝ) / ((R + 1 + 1 : ℕ) : ℝ)) := by
      calc
        (1 - c) / 4 = (((1 - c) / 2) * (m : ℝ)) / (2 * (m : ℝ)) := by
          field_simp [hm_pos.ne']; ring
        _ ≤ ((m - (R + 1) : ℕ) : ℝ) / ((R + 1 + 1 : ℕ) : ℝ) :=
          div_le_div₀ (by positivity) hnum_ge hR2_pos hden_le
    have hexp_R1 : 2 * c * Real.logb 2 (n : ℝ) - 1 ≤ ((R + 1 : ℕ) : ℝ) := by
      have hfloor_lt : c * (m : ℝ) < (R : ℝ) + 1 := Nat.lt_floor_add_one (c * (m : ℝ))
      have hcm_gt : c * (2 * Real.logb 2 (n : ℝ) - 1) < c * (m : ℝ) :=
        mul_lt_mul_of_pos_left hm_gt_logb hc_pos
      push_cast; nlinarith
    have hpow_ge : (1 / 2 : ℝ) * (n : ℝ) ^ (2 * c - 1) ≤ (1 / (n : ℝ)) * (2 : ℝ) ^ (R + 1) := by
      have h2pow : (2 : ℝ) ^ (2 * c * Real.logb 2 (n : ℝ) - 1) ≤ (2 : ℝ) ^ (R + 1) := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le one_le_two hexp_R1
      have h2eval :
          (2 : ℝ) ^ (2 * c * Real.logb 2 (n : ℝ) - 1) = (1 / 2 : ℝ) * (n : ℝ) ^ (2 * c) := by
        rw [sub_eq_add_neg, Real.rpow_add two_pos,
          show 2 * c * Real.logb 2 (n : ℝ) = Real.logb 2 (n : ℝ) * (2 * c) by ring,
          Real.rpow_mul two_pos.le, Real.rpow_logb two_pos (by norm_num) hn_pos]
        norm_num; ring
      have hn_split : (n : ℝ) ^ (2 * c) = (n : ℝ) * (n : ℝ) ^ (2 * c - 1) := by
        conv_lhs => rw [show 2 * c = 1 + (2 * c - 1) by ring, Real.rpow_add hn_pos, Real.rpow_one]
      calc
        (1 / 2 : ℝ) * (n : ℝ) ^ (2 * c - 1)
            = (1 / (n : ℝ)) * ((1 / 2 : ℝ) * (n : ℝ) ^ (2 * c)) := by
              rw [hn_split]; field_simp [hn_pos.ne']
        _ = (1 / (n : ℝ)) * (2 : ℝ) ^ (2 * c * Real.logb 2 (n : ℝ) - 1) := by rw [h2eval]
        _ ≤ (1 / (n : ℝ)) * (2 : ℝ) ^ (R + 1) :=
              mul_le_mul_of_nonneg_left h2pow (by positivity)
    calc
      (2 : ℝ) = ((1 - c) / 4) * ((1 / 2 : ℝ) * (16 / (1 - c))) := by
        field_simp [h1c_pos.ne']; ring
      _ ≤ ((1 - c) / 4) * ((1 / 2 : ℝ) * (n : ℝ) ^ (2 * c - 1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hn_rpow (by positivity))
          (by positivity)
      _ ≤ (((m - (R + 1) : ℕ) : ℝ) / ((R + 1 + 1 : ℕ) : ℝ)) *
            ((1 / (n : ℝ)) * (2 : ℝ) ^ (R + 1)) :=
        mul_le_mul hfrac_ge hpow_ge (by positivity) (by positivity)
      _ = 1 / (n : ℝ) * (((m - (R + 1) : ℕ) : ℝ) / ((R + 1 + 1 : ℕ) : ℝ)) * (2 : ℝ) ^ (R + 1) := by
        ring
  have hratio_ge2 : ∀ r, R + 1 ≤ r → r + 2 ≤ m → 2 ≤ ratioB r := by
    intro r hRr hrm2
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hRr
    clear hRr
    induction k with
    | zero => simpa using hratio_base
    | succ k ih =>
      rw [show R + 1 + (k + 1) = R + 1 + k + 1 by ring]
      exact (ih (by omega)).trans (hratio_mono (R + 1 + k) (Nat.le_add_right _ _) (by omega))
  have hbm1_le_bm : bTerm (m - 1) ≤ bTerm m := by
    have hlt : m - 1 < m := by omega
    have h1_le : 1 ≤ ratioB (m - 1) := by
      dsimp [ratioB]
      rw [show m - (m - 1) = 1 by omega, show m - 1 + 1 = m by omega]
      have hexp_m1 : 2 * Real.logb 2 (n : ℝ) - 2 ≤ ((m - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ m)]; push_cast; linarith
      have h2pow : (1 / 4 : ℝ) * (n : ℝ) ^ 2 ≤ (2 : ℝ) ^ (m - 1) := by
        have hle : (2 : ℝ) ^ (2 * Real.logb 2 (n : ℝ) - 2) ≤ (2 : ℝ) ^ (m - 1) := by
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le one_le_two hexp_m1
        have heval : (2 : ℝ) ^ (2 * Real.logb 2 (n : ℝ) - 2) = (1 / 4 : ℝ) * (n : ℝ) ^ 2 := by
          rw [sub_eq_add_neg, Real.rpow_add two_pos,
            show 2 * Real.logb 2 (n : ℝ) = Real.logb 2 (n : ℝ) * 2 by ring,
            Real.rpow_mul two_pos.le, Real.rpow_logb two_pos (by norm_num) hn_pos]
          norm_num; ring
        rwa [heval] at hle
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      calc
        (1 : ℝ) ≤ (n : ℝ) / (4 * (m : ℝ)) := by rw [one_le_div (by positivity)]; linarith
        _ = 1 / (n : ℝ) * ((1 : ℝ) / (m : ℝ)) * ((1 / 4 : ℝ) * (n : ℝ) ^ 2) := by
          field_simp [hn_pos.ne', hm_pos.ne']
        _ ≤ 1 / (n : ℝ) * (((1 : ℕ) : ℝ) / (m : ℝ)) * (2 : ℝ) ^ (m - 1) := by
          push_cast; exact mul_le_mul_of_nonneg_left h2pow (by positivity)
    calc
      bTerm (m - 1) = bTerm (m - 1) * 1 := (mul_one _).symm
      _ ≤ bTerm (m - 1) * ratioB (m - 1) :=
        mul_le_mul_of_nonneg_left h1_le (hb_nn _)
      _ = bTerm m := by
        have h := hb_step (m - 1) hlt
        rw [show m - 1 + 1 = m by omega] at h
        exact h.symm
  have hsum_b : ∑ r ∈ Finset.Icc (R + 1) m, bTerm r ≤ 3 * bTerm m := by
    have hIco_le : ∑ r ∈ Finset.Ico (R + 1) (m - 1), bTerm r ≤ bTerm (m - 1) :=
      sum_Ico_le_of_two_mul_le (by omega : R + 1 ≤ m - 1) (hb_nn _)
        (fun r hRr hrm1 ↦ by
          rw [hb_step r (by omega), mul_comm (bTerm r)]
          exact mul_le_mul_of_nonneg_right (hratio_ge2 r hRr (by omega)) (hb_nn r))
    have hsplit : Finset.Icc (R + 1) m =
        insert m (insert (m - 1) (Finset.Ico (R + 1) (m - 1))) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hsplit, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp)]
    linarith
  have hbm_eq : bTerm m = (1 / (n : ℝ) ^ m) * (2 : ℝ) ^ m.choose 2 := by
    dsimp [bTerm]; rw [Nat.choose_self, Nat.cast_one, mul_one]
  rw [embedBoundS2_def, Fintype.card_fin, Fintype.card_fin, hfilter_eq]
  change ∑ r ∈ Finset.Icc (R + 1) m,
    1 / (n.descFactorial m : ℝ) ^ 2 *
      ((2 : ℝ) ^ r.choose 2 * ∑ fg ∈ embedPairSet (Fin m) (Fin n) r, pmax ^ cExp fg) ≤ _
  have hpref_nn :
      0 ≤ ((n : ℝ) ^ m / (n.descFactorial m : ℝ)) * ((1 + (m : ℝ) * θ m) ^ m) :=
    mul_nonneg (div_nonneg (pow_nonneg hn_pos.le m) hdesc_pos.le)
      (pow_nonneg (add_nonneg zero_le_one
        (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hpmax_pos.le _))) m)
  calc
    ∑ r ∈ Finset.Icc (R + 1) m,
        1 / (n.descFactorial m : ℝ) ^ 2 *
          ((2 : ℝ) ^ r.choose 2 * ∑ fg ∈ embedPairSet (Fin m) (Fin n) r, pmax ^ cExp fg)
        ≤ ∑ r ∈ Finset.Icc (R + 1) m,
            ((n : ℝ) ^ m / (n.descFactorial m : ℝ)) * ((1 + (m : ℝ) * θ m) ^ m) * bTerm r :=
      Finset.sum_le_sum hr_bound
    _ = ((n : ℝ) ^ m / (n.descFactorial m : ℝ)) * ((1 + (m : ℝ) * θ m) ^ m) *
          ∑ r ∈ Finset.Icc (R + 1) m, bTerm r := by rw [Finset.mul_sum]
    _ ≤ ((n : ℝ) ^ m / (n.descFactorial m : ℝ)) * ((1 + (m : ℝ) * θ m) ^ m) * (3 * bTerm m) :=
      mul_le_mul_of_nonneg_left hsum_b hpref_nn
    _ = ((n : ℝ) ^ m / (n.descFactorial m : ℝ)) * ((1 + (m : ℝ) * θ m) ^ m) *
          (3 * ((1 / (n : ℝ) ^ m) * (2 : ℝ) ^ m.choose 2)) := by rw [hbm_eq]

/-- Limsup form of `tendsto_embedBoundS2_zero`. -/
theorem limsup_embedBoundS2_eq_zero {c p : ℝ} (hc : c ∈ Set.Ioo (1 / 2 : ℝ) 1)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) {C : ℕ → ℝ}
    (hC_top : Tendsto C atTop atTop)
    (hC_div : Tendsto (fun n : ℕ ↦ C n / Real.log n) atTop (𝓝 0)) :
    Filter.limsup
      (fun n : ℕ ↦ embedBoundS2 (Fin (embedLowerSeq C n)) (Fin n) p c) atTop = 0 :=
  (tendsto_embedBoundS2_zero hc hp hC_top hC_div).limsup_eq

/-- Along `embedLowerSeq C`, `embedBoundS (Fin (embedLowerSeq C n)) (Fin n) p` converges to `1`
for any `p ∈ (0, 1)` when `C n → ∞` and `C n / log n → 0`. -/
theorem tendsto_embedBoundS_one {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) {C : ℕ → ℝ}
    (hC_top : Tendsto C atTop atTop)
    (hC_div : Tendsto (fun n : ℕ ↦ C n / Real.log n) atTop (𝓝 0)) :
    Tendsto
      (fun n : ℕ ↦ embedBoundS (Fin (embedLowerSeq C n)) (Fin n) p)
      atTop (𝓝 1) := by
  have hc : (3 / 4 : ℝ) ∈ Set.Ioo (1 / 2 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hadd := (tendsto_embedBoundS1_one hc hp hC_top hC_div).add
    (tendsto_embedBoundS2_zero hc hp hC_top hC_div)
  rw [add_zero] at hadd
  exact hadd.congr fun n ↦ (embedBoundS_eq_add _ _ p (3 / 4)).symm

/-- Limsup equality `limsup embedBoundS = 1` along `embedLowerSeq C`. -/
theorem limsup_embedBoundS_eq_one {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) {C : ℕ → ℝ}
    (hC_top : Tendsto C atTop atTop)
    (hC_div : Tendsto (fun n : ℕ ↦ C n / Real.log n) atTop (𝓝 0)) :
    Filter.limsup
      (fun n : ℕ ↦ embedBoundS (Fin (embedLowerSeq C n)) (Fin n) p) atTop = 1 :=
  (tendsto_embedBoundS_one hp hC_top hC_div).limsup_eq

/-- Asymptotic upper bound `limsup embedBoundS ≤ 1` along `embedLowerSeq C`. -/
theorem limsup_embedBoundS_le_one {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) {C : ℕ → ℝ}
    (hC_top : Tendsto C atTop atTop)
    (hC_div : Tendsto (fun n : ℕ ↦ C n / Real.log n) atTop (𝓝 0)) :
    Filter.limsup
      (fun n : ℕ ↦ embedBoundS (Fin (embedLowerSeq C n)) (Fin n) p) atTop ≤ 1 :=
  (limsup_embedBoundS_eq_one hp hC_top hC_div).le

end SplitAndAsymptotics

/-! ### 4. Phase Transition Theorem and Non-Vacuity Witness -/

section PhaseTransition

private lemma prob_real_le_one {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (s : Set Ω) :
    P.real s ≤ 1 := by
  rw [MeasureTheory.measureReal_def]
  calc
    (P s).toReal ≤ (P Set.univ).toReal :=
      ENNReal.toReal_mono (measure_ne_top P _) (measure_mono (Set.subset_univ s))
    _ = 1 := by simp

/-- Two-point monotonicity: if `m₁ ≤ m₂`, then the probability that `G(m₂, p)` is embeddable in
`G(n, q)` is at most the probability that `G(m₁, p)` is embeddable in `G(n, q)`. -/
theorem embeddable_prob_antitone_le {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (n : ℕ) (p q : unitInterval) :
    (pairGraphMeasure (Fin m₂) (Fin n) p q).real {z | IsEmbeddable z.1 z.2} ≤
      (pairGraphMeasure (Fin m₁) (Fin n) p q).real {z | IsEmbeddable z.1 z.2} :=
  antitone_nat_of_succ_le
    (f := fun m ↦ (pairGraphMeasure (Fin m) (Fin n) p q).real {z | IsEmbeddable z.1 z.2})
    (fun m ↦ embeddable_prob_antitone m n p q) hm

/-- Phase I of the random graph embedding phase transition: along `embedLowerSeq C`,
`P(G(m_-(n), p) is embeddable in G(n, 1/2)) → 1` for `0 < p < 1`, `C n → ∞`, and
`C n / log n → 0`. -/
theorem tendsto_prob_isEmbeddable_embedLowerSeq (p : unitInterval)
    (hp : (p : ℝ) ∈ Set.Ioo 0 1) {C : ℕ → ℝ}
    (hC_top : Tendsto C atTop atTop)
    (hC_div : Tendsto (fun n : ℕ ↦ C n / Real.log n) atTop (𝓝 0)) :
    Tendsto
      (fun n : ℕ ↦
        (pairGraphMeasure (Fin (embedLowerSeq C n)) (Fin n) p halfProb).real
          {z | IsEmbeddable z.1 z.2})
      atTop (𝓝 1) := by
  have hS := tendsto_embedBoundS_one hp hC_top hC_div
  have hS_inv : Tendsto
      (fun n : ℕ ↦ 1 / embedBoundS (Fin (embedLowerSeq C n)) (Fin n) (p : ℝ))
      atTop (𝓝 1) := by
    have h := hS.inv₀ one_ne_zero
    rw [inv_one] at h
    exact h.congr fun n ↦ (one_div _).symm
  have hdiv_mn := tendsto_pow_div_natCast_of_isBigO_log (isBigO_embedLowerSeq_log hC_div) le_rfl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hS_inv tendsto_const_nhds ?_
    (Eventually.of_forall fun _ ↦ prob_real_le_one _ _)
  filter_upwards [eventually_ge_atTop 1,
    hdiv_mn.eventually (gt_mem_nhds zero_lt_one)] with n hn1 hmn_lt1
  set m := embedLowerSeq C n
  let P := pairGraphMeasure (Fin m) (Fin n) p halfProb
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hmn : m ≤ n := by
    rw [pow_one, div_lt_one hn_pos] at hmn_lt1
    exact (Nat.cast_lt.mp hmn_lt1).le
  have hE_pos : 0 < ∫ z, (embedCount (Fin m) (Fin n) z : ℝ) ∂P := by
    rw [integral_embedCount_half, Fintype.card_fin, Fintype.card_fin]
    have hd : (0 : ℝ) < (n.descFactorial m : ℝ) :=
      Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hmn)
    positivity
  have hE2_ge : ∫ z, (embedCount (Fin m) (Fin n) z : ℝ) ∂P ≤
      ∫ z, (embedCount (Fin m) (Fin n) z : ℝ) ^ 2 ∂P := by
    refine integral_mono (Integrable.of_finite) (Integrable.of_finite) fun z ↦ ?_
    exact_mod_cast Nat.le_self_pow two_ne_zero (embedCount (Fin m) (Fin n) z)
  have hE2_pos : 0 < ∫ z, (embedCount (Fin m) (Fin n) z : ℝ) ^ 2 ∂P :=
    lt_of_lt_of_le hE_pos hE2_ge
  have hratio_pos :
      0 < (∫ z, (embedCount (Fin m) (Fin n) z : ℝ) ^ 2 ∂P) /
            (∫ z, (embedCount (Fin m) (Fin n) z : ℝ) ∂P) ^ 2 :=
    div_pos hE2_pos (pow_pos hE_pos 2)
  have hratio_le :=
    second_moment_ratio_le_embedBoundS (U := Fin m) (V := Fin n) (by simpa using hmn) p hp
  have hpz := second_moment_pos_le_prob P (fun z ↦ Nat.cast_nonneg _) hE_pos
  have hset_eq :
      {z : SimpleGraph (Fin m) × SimpleGraph (Fin n) |
        0 < (embedCount (Fin m) (Fin n) z : ℝ)} =
      {z | IsEmbeddable z.1 z.2} := by
    ext z
    change 0 < (embedCount (Fin m) (Fin n) z : ℝ) ↔ IsEmbeddable z.1 z.2
    rw [Nat.cast_pos, isEmbeddable_iff_embedCount_pos]
  rw [hset_eq] at hpz
  calc
    1 / embedBoundS (Fin m) (Fin n) (p : ℝ)
        ≤ 1 / ((∫ z, (embedCount (Fin m) (Fin n) z : ℝ) ^ 2 ∂P) /
              (∫ z, (embedCount (Fin m) (Fin n) z : ℝ) ∂P) ^ 2) :=
      one_div_le_one_div_of_le hratio_pos hratio_le
    _ = (∫ z, (embedCount (Fin m) (Fin n) z : ℝ) ∂P) ^ 2 /
          (∫ z, (embedCount (Fin m) (Fin n) z : ℝ) ^ 2 ∂P) := one_div_div _ _
    _ ≤ P.real {z | IsEmbeddable z.1 z.2} := hpz

/-- Phase II of the random graph embedding phase transition: along `embedUpperSeq C`,
`P(G(m_+(n), p) is embeddable in G(n, 1/2)) → 0` whenever `C n → ∞`. -/
theorem tendsto_prob_isEmbeddable_embedUpperSeq (p : unitInterval) {C : ℕ → ℝ}
    (hC_top : Tendsto C atTop atTop) :
    Tendsto
      (fun n : ℕ ↦
        (pairGraphMeasure (Fin (embedUpperSeq C n)) (Fin n) p halfProb).real
          {z | IsEmbeddable z.1 z.2})
      atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_integral_embedCount_embedUpperSeq p hC_top)
    (Eventually.of_forall fun _ ↦ MeasureTheory.measureReal_nonneg)
    (Eventually.of_forall fun n ↦ ?_)
  have hset_eq :
      {z : SimpleGraph (Fin (embedUpperSeq C n)) × SimpleGraph (Fin n) |
        IsEmbeddable z.1 z.2} =
      {z | 0 < embedCount (Fin (embedUpperSeq C n)) (Fin n) z} := by
    ext z; exact isEmbeddable_iff_embedCount_pos z
  rw [hset_eq]
  exact prob_count_pos_le_integral _ _

/-- Monotonicity extension of Phase I: for any sequence `m : ℕ → ℕ` eventually bounded above by
`embedLowerSeq C`, `P(G(m(n), p) is embeddable in G(n, 1/2)) → 1`. -/
theorem tendsto_prob_isEmbeddable_of_eventually_le_embedLowerSeq (p : unitInterval)
    (hp : (p : ℝ) ∈ Set.Ioo 0 1) {C : ℕ → ℝ}
    (hC_top : Tendsto C atTop atTop)
    (hC_div : Tendsto (fun n : ℕ ↦ C n / Real.log n) atTop (𝓝 0))
    {m : ℕ → ℕ} (hm : ∀ᶠ n in atTop, m n ≤ embedLowerSeq C n) :
    Tendsto
      (fun n : ℕ ↦
        (pairGraphMeasure (Fin (m n)) (Fin n) p halfProb).real
          {z | IsEmbeddable z.1 z.2})
      atTop (𝓝 1) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_prob_isEmbeddable_embedLowerSeq p hp hC_top hC_div)
    tendsto_const_nhds
    (hm.mono fun n hle ↦ embeddable_prob_antitone_le hle n p halfProb)
    (Eventually.of_forall fun _ ↦ prob_real_le_one _ _)

/-- Monotonicity extension of Phase II: for any sequence `m : ℕ → ℕ` eventually bounded below by
`embedUpperSeq C`, `P(G(m(n), p) is embeddable in G(n, 1/2)) → 0` whenever `C n → ∞`. -/
theorem tendsto_prob_isEmbeddable_of_eventually_embedUpperSeq_le (p : unitInterval) {C : ℕ → ℝ}
    (hC_top : Tendsto C atTop atTop)
    {m : ℕ → ℕ} (hm : ∀ᶠ n in atTop, embedUpperSeq C n ≤ m n) :
    Tendsto
      (fun n : ℕ ↦
        (pairGraphMeasure (Fin (m n)) (Fin n) p halfProb).real
          {z | IsEmbeddable z.1 z.2})
      atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds
    (tendsto_prob_isEmbeddable_embedUpperSeq p hC_top)
    (Eventually.of_forall fun _ ↦ MeasureTheory.measureReal_nonneg)
    (hm.mono fun n hle ↦ embeddable_prob_antitone_le hle n p halfProb)

/-- Phase transition for the random graph embedding problem `(G(m(n), p), G(n, 1/2))` with
`0 < p < 1`, `C n → ∞`, and `C n / log n → 0`: both `embedLowerSeq C` and `embedUpperSeq C`
diverge to `∞`, while `P(X_{m_-(n)} is embeddable in Y_n) → 1` (Phase I) and
`P(X_{m_+(n)} is embeddable in Y_n) → 0` (Phase II). -/
theorem thm1_phase_transition (p : unitInterval) (hp : (p : ℝ) ∈ Set.Ioo 0 1)
    {C : ℕ → ℝ} (hC_top : Tendsto C atTop atTop)
    (hC_div : Tendsto (fun n : ℕ ↦ C n / Real.log n) atTop (𝓝 0)) :
    Tendsto (embedLowerSeq C) atTop atTop ∧
      Tendsto (embedUpperSeq C) atTop atTop ∧
      Tendsto
        (fun n : ℕ ↦
          (pairGraphMeasure (Fin (embedLowerSeq C n)) (Fin n) p halfProb).real
            {z | IsEmbeddable z.1 z.2})
        atTop (𝓝 1) ∧
      Tendsto
        (fun n : ℕ ↦
          (pairGraphMeasure (Fin (embedUpperSeq C n)) (Fin n) p halfProb).real
            {z | IsEmbeddable z.1 z.2})
        atTop (𝓝 0) :=
  ⟨tendsto_embedLowerSeq_atTop hC_div,
    tendsto_embedUpperSeq_atTop hC_div,
    tendsto_prob_isEmbeddable_embedLowerSeq p hp hC_top hC_div,
    tendsto_prob_isEmbeddable_embedUpperSeq p hC_top⟩

/-- Concrete intended-domain non-vacuity witness for `thm1_phase_transition` at `p₀ = 1 / 3` and
`C₀ n = \sqrt{\log n}`, jointly discharging all hypotheses and concluding both Phase I and
Phase II limits. -/
theorem thm1_nonvacuous_witness :
    let p₀ : unitInterval := ⟨1 / 3, by norm_num, by norm_num⟩
    let C₀ : ℕ → ℝ := fun n ↦ Real.sqrt (Real.log n)
    (p₀ : ℝ) ∈ Set.Ioo 0 1 ∧
      Tendsto C₀ atTop atTop ∧
      Tendsto (fun n : ℕ ↦ C₀ n / Real.log n) atTop (𝓝 0) ∧
      Tendsto (embedLowerSeq C₀) atTop atTop ∧
      Tendsto (embedUpperSeq C₀) atTop atTop ∧
      Tendsto
        (fun n : ℕ ↦
          (pairGraphMeasure (Fin (embedLowerSeq C₀ n)) (Fin n) p₀ halfProb).real
            {z | IsEmbeddable z.1 z.2})
        atTop (𝓝 1) ∧
      Tendsto
        (fun n : ℕ ↦
          (pairGraphMeasure (Fin (embedUpperSeq C₀ n)) (Fin n) p₀ halfProb).real
            {z | IsEmbeddable z.1 z.2})
        atTop (𝓝 0) := by
  dsimp only
  let p₀ : unitInterval := ⟨1 / 3, by norm_num, by norm_num⟩
  let C₀ : ℕ → ℝ := fun n ↦ Real.sqrt (Real.log n)
  have hp₀ : (p₀ : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num [p₀], by norm_num [p₀]⟩
  have hlog_top : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hC₀_top : Tendsto C₀ atTop atTop := by
    refine tendsto_atTop.mpr fun b ↦ ?_
    filter_upwards [hlog_top.eventually_ge_atTop (max 0 b ^ 2)] with n hn
    calc
      b ≤ max 0 b := le_max_right 0 b
      _ = Real.sqrt (max 0 b ^ 2) := (Real.sqrt_sq (le_max_left 0 b)).symm
      _ ≤ Real.sqrt (Real.log n) := Real.sqrt_le_sqrt hn
  have hC₀_div : Tendsto (fun n : ℕ ↦ C₀ n / Real.log n) atTop (𝓝 0) := by
    refine (tendsto_inv_atTop_zero.comp hC₀_top).congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn2
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
    have hsqrt_pos : 0 < Real.sqrt (Real.log (n : ℝ)) := Real.sqrt_pos.mpr hlog_pos
    dsimp [C₀, Function.comp_def]
    rw [inv_eq_one_div, div_eq_div_iff hsqrt_pos.ne' hlog_pos.ne', one_mul,
      Real.mul_self_sqrt hlog_pos.le]
  obtain ⟨hmL, hmU, hI, hII⟩ := thm1_phase_transition p₀ hp₀ hC₀_top hC₀_div
  exact ⟨hp₀, hC₀_top, hC₀_div, hmL, hmU, hI, hII⟩

end PhaseTransition

end Papers.arxiv_2410_00214
