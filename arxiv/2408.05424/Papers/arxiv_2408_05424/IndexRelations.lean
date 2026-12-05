module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kinkar Chandra Das, B. R. Rakshith, Wojciech Macek, "Bounds on the Inverse symmetric division deg
index and the relation with other topological indices of graphs", arXiv:2408.05424 (2024-08-09),
https://arxiv.org/abs/2408.05424. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2408.05424/README.md. -/

public import PaperLib.Analysis.Real.Radon
public import Papers.arxiv_2408_05424.ExtremalClasses

/-!
# Section 3: Relations Between ISDD and Other Topological Indices (arXiv:2408.05424)

Formalization of Section 3 of Das, Rakshith, and Macek (2024), relating the inverse symmetric
division deg index ($ISDD$) to the geometric-arithmetic ($GA$), first and second Zagreb
($M_1, M_2$), and forgotten ($F$) topological indices of finite simple graphs, together with
counterexamples and sharp equality characterizations for two connectedness and isolation gaps in
the source statements.

## Main declarations

- **Bounds relating $ISDD$, $GA$, and $M_2$**:
  `Papers.arxiv_2408_05424.secondZagrebIndex_pos`,
  `Papers.arxiv_2408_05424.four_mul_card_mul_maxDegree_sq_sub_two_mul_secondZagrebIndex_pos`,
  `Papers.arxiv_2408_05424.ga_sq_mul_maxDegree_sq_div_le_inverseSymmetricDivisionDegIndex`,
  `Papers.arxiv_2408_05424.inverseSymmetricDivisionDegIndex_eq_ga_bound_iff`,
  `inverseSymmetricDivisionDegIndex_eq_ga_bound_iff_isRegular_of_minDegree_pos`,
  `Papers.arxiv_2408_05424.Connected.inverseSymmetricDivisionDegIndex_eq_ga_bound_iff_isRegular`,
  `Papers.arxiv_2408_05424.ga_sq_div_four_mul_card_le_ga_maxDegree_bound`,
  `Papers.arxiv_2408_05424.ga_sq_div_four_mul_card_lt_ga_maxDegree_bound`,
  `Papers.arxiv_2408_05424.ga_sq_div_four_mul_card_lt_inverseSymmetricDivisionDegIndex`.
- **Counterexample for the $GA$–$M_2$ equality condition ($K_3 \sqcup K_1$)**:
  `Papers.arxiv_2408_05424.erratum1Counterexample`,
  `Papers.arxiv_2408_05424.erratum1Counterexample_nonempty`,
  `Papers.arxiv_2408_05424.erratum1Counterexample_den_pos`,
  `Papers.arxiv_2408_05424.erratum1Counterexample_equality`,
  `Papers.arxiv_2408_05424.erratum1Counterexample_not_isRegular`.
- **Edge degree-ratio constancy characterization**:
  `Papers.arxiv_2408_05424.Connected.forall_edgeDegRatio_eq_iff`.
- **Bounds relating $ISDD$, $M_1$, and $F$**:
  `Papers.arxiv_2408_05424.forgottenIndex_pos`,
  `firstZagrebIndex_sq_div_two_forgottenIndex_sub_le_inverseSymmetricDivisionDegIndex`,
  `inverseSymmetricDivisionDegIndex_eq_zagreb_forgotten_bound_iff_edgeDegRatio_const`,
  `Connected.inverseSymmetricDivisionDegIndex_eq_zagreb_forgotten_bound_iff`.
- **Counterexample for the $M_1$–$F$ equality condition ($K_{3,6} \sqcup K_6$)**:
  `Papers.arxiv_2408_05424.erratum2Counterexample`,
  `Papers.arxiv_2408_05424.erratum2Counterexample_nonempty`,
  `Papers.arxiv_2408_05424.erratum2Counterexample_minDegree_pos`,
  `Papers.arxiv_2408_05424.erratum2Counterexample_forgottenIndex_pos`,
  `Papers.arxiv_2408_05424.erratum2Counterexample_equality`,
  `Papers.arxiv_2408_05424.erratum2Counterexample_isdd_eq`,
  `Papers.arxiv_2408_05424.erratum2Counterexample_not_extremal`.
- **Concrete positive witnesses**:
  `Papers.arxiv_2408_05424.forall_edgeDegRatio_eq_gammaThreeWitness`,
  `inverseSymmetricDivisionDegIndex_eq_zagreb_forgotten_bound_gammaThreeWitness`,
  `Papers.arxiv_2408_05424.forall_edgeDegRatio_eq_pathGraph_three`,
  `inverseSymmetricDivisionDegIndex_eq_zagreb_forgotten_bound_pathGraph_three`,
  `Papers.arxiv_2408_05424.forall_edgeDegRatio_eq_top_fin_three`,
  `inverseSymmetricDivisionDegIndex_eq_zagreb_forgotten_bound_top_fin_three`,
  `Papers.arxiv_2408_05424.inverseSymmetricDivisionDegIndex_eq_ga_bound_top_fin_three`.

## Source correspondence

Corresponds to `main.tex`, Section 3 (lines 513–946):
- Lemma 3.1 (line 516):
  `SimpleGraph.ga_sq_div_four_mul_card_le_inverseSymmetricDivisionDegIndex`.
- Lemma 3.2 (Radon's inequality, lines 520–524):
  `Real.rpow_sum_div_sum_rpow_le` and `Real.rpow_sum_div_sum_rpow_eq_iff` (used at `p = 1` via
  `Real.sq_sum_div_sum_le_sum_sq_div`).
- Theorem 3.3 (Eq. (8), lines 527–566):
  `Papers.arxiv_2408_05424.four_mul_card_mul_maxDegree_sq_sub_two_mul_secondZagrebIndex_pos`,
  `Papers.arxiv_2408_05424.ga_sq_mul_maxDegree_sq_div_le_inverseSymmetricDivisionDegIndex`,
  `Papers.arxiv_2408_05424.inverseSymmetricDivisionDegIndex_eq_ga_bound_iff`,
  `inverseSymmetricDivisionDegIndex_eq_ga_bound_iff_isRegular_of_minDegree_pos`,
  `Papers.arxiv_2408_05424.Connected.inverseSymmetricDivisionDegIndex_eq_ga_bound_iff_isRegular`.
- Remark 3.4 (line 568) and Remark 3.5 (line 572):
  `Papers.arxiv_2408_05424.ga_sq_div_four_mul_card_le_ga_maxDegree_bound`,
  `Papers.arxiv_2408_05424.ga_sq_div_four_mul_card_lt_ga_maxDegree_bound`,
  `Papers.arxiv_2408_05424.ga_sq_div_four_mul_card_lt_inverseSymmetricDivisionDegIndex`.
- Lemma 3.6 (lines 855–910): `Papers.arxiv_2408_05424.Connected.forall_edgeDegRatio_eq_iff`.
- Lemma 3.7 (weighted AM–HM, lines 912–916):
  `Real.weightedHarmonicMean_le_weightedArithmeticMean` and
  `Real.weightedHarmonicMean_eq_weightedArithmeticMean_iff_of_pos`.
- Theorem 3.8 (lines 918–945): `Papers.arxiv_2408_05424.forgottenIndex_pos`,
  `firstZagrebIndex_sq_div_two_forgottenIndex_sub_le_inverseSymmetricDivisionDegIndex`,
  `inverseSymmetricDivisionDegIndex_eq_zagreb_forgotten_bound_iff_edgeDegRatio_const`,
  `Connected.inverseSymmetricDivisionDegIndex_eq_zagreb_forgotten_bound_iff`.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2408_05424

open SimpleGraph

/-! ### 1. Bounds Relating `ISDD`, `GA`, and `M_2` -/

section GaSecondZagrebBounds

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

private lemma adj_degree_pos_nat {u v : V} (h : G.Adj u v) : 0 < G.degree u ∧ 0 < G.degree v := by
  refine ⟨?_, ?_⟩
  · rw [← G.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨v, (G.mem_neighborFinset u v).mpr h⟩
  · rw [← G.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨u, (G.mem_neighborFinset v u).mpr h.symm⟩

private lemma maxDegree_pos_of_nonempty (hne : G.edgeFinset.Nonempty) : 0 < G.maxDegree := by
  obtain ⟨e, he⟩ := hne
  induction e using Sym2.ind with | _ u v =>
    exact lt_of_lt_of_le (adj_degree_pos_nat (G.mem_edgeFinset.mp he)).1 (G.degree_le_maxDegree u)

private lemma card_edgeFinset_pos (hne : G.edgeFinset.Nonempty) :
    (0 : ℝ) < (#G.edgeFinset : ℝ) :=
  Nat.cast_pos.mpr (Finset.card_pos.mpr hne)

/-- Strict positivity of the second Zagreb index $M_2(G)$ on graphs with at least one edge. -/
theorem secondZagrebIndex_pos (hne : G.edgeFinset.Nonempty) : 0 < G.secondZagrebIndex := by
  rw [secondZagrebIndex_def]
  refine G.edgeDegreeSum_pos _ hne fun u v h ↦ ?_
  obtain ⟨hu, hv⟩ := adj_degree_pos_nat h
  have huR : (0 : ℝ) < (G.degree u : ℝ) := Nat.cast_pos.mpr hu
  have hvR : (0 : ℝ) < (G.degree v : ℝ) := Nat.cast_pos.mpr hv
  positivity

/-- Positivity of the denominator $4m\Delta(G)^2 - 2M_2(G)$ whenever $G$ has at least one edge. -/
theorem four_mul_card_mul_maxDegree_sq_sub_two_mul_secondZagrebIndex_pos
    (hne : G.edgeFinset.Nonempty) :
    0 < 4 * (#G.edgeFinset : ℝ) * (G.maxDegree : ℝ) ^ 2 - 2 * G.secondZagrebIndex := by
  have hm : (0 : ℝ) < (#G.edgeFinset : ℝ) := card_edgeFinset_pos hne
  have hΔ : (0 : ℝ) < (G.maxDegree : ℝ) := Nat.cast_pos.mpr (maxDegree_pos_of_nonempty hne)
  have hM2 : G.secondZagrebIndex ≤ (#G.edgeFinset : ℝ) * (G.maxDegree : ℝ) ^ 2 :=
    G.secondZagrebIndex_le_card_mul_maxDegree_sq
  nlinarith [mul_pos hm (sq_pos_of_pos hΔ)]

variable (G) in
private noncomputable def gaSqrtDivSum : Sym2 V → ℝ :=
  Sym2.lift
    ⟨fun u v ↦ Real.sqrt ((G.degree u : ℝ) * (G.degree v : ℝ)) /
      ((G.degree u : ℝ) + (G.degree v : ℝ)),
      fun _ _ ↦ by simp only [mul_comm, add_comm]⟩

variable (G) in
private noncomputable def degSqSumDivSumSq : Sym2 V → ℝ :=
  Sym2.lift
    ⟨fun u v ↦ ((G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2) /
      ((G.degree u : ℝ) + (G.degree v : ℝ)) ^ 2,
      fun _ _ ↦ by simp only [add_comm]⟩

variable (G) in
private noncomputable def twoProdDivSumSq : Sym2 V → ℝ :=
  Sym2.lift
    ⟨fun u v ↦ 2 * ((G.degree u : ℝ) * (G.degree v : ℝ)) /
      ((G.degree u : ℝ) + (G.degree v : ℝ)) ^ 2,
      fun _ _ ↦ by simp only [mul_comm, add_comm]⟩

variable (G) in
private noncomputable def prodDivTwoMaxDegSq : Sym2 V → ℝ :=
  Sym2.lift
    ⟨fun u v ↦ (G.degree u : ℝ) * (G.degree v : ℝ) / (2 * (G.maxDegree : ℝ) ^ 2),
      fun _ _ ↦ by simp only [mul_comm]⟩

private lemma ga_titu_sum_identities (hne : G.edgeFinset.Nonempty) :
    (∑ e ∈ G.edgeFinset, gaSqrtDivSum G e = G.geometricArithmeticIndex / 2) ∧
    (∑ e ∈ G.edgeFinset, gaSqrtDivSum G e ^ 2 / degSqSumDivSumSq G e =
      G.inverseSymmetricDivisionDegIndex) ∧
    (∀ e ∈ G.edgeFinset, 0 < degSqSumDivSumSq G e) ∧
    (∑ e ∈ G.edgeFinset, degSqSumDivSumSq G e =
      (#G.edgeFinset : ℝ) - ∑ e ∈ G.edgeFinset, twoProdDivSumSq G e) ∧
    (G.secondZagrebIndex / (2 * (G.maxDegree : ℝ) ^ 2) =
      ∑ e ∈ G.edgeFinset, prodDivTwoMaxDegSq G e) ∧
    (∀ e ∈ G.edgeFinset, prodDivTwoMaxDegSq G e ≤ twoProdDivSumSq G e) := by
  have hΔ_pos : (0 : ℝ) < (G.maxDegree : ℝ) :=
    Nat.cast_pos.mpr (maxDegree_pos_of_nonempty hne)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [geometricArithmeticIndex_def, edgeDegreeSum_def, edgeWeightSum_def, Finset.sum_div]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    induction e using Sym2.ind with | _ u v =>
      simp only [gaSqrtDivSum, Sym2.lift_mk, gaWeight_def]
      ring
  · rw [inverseSymmetricDivisionDegIndex_def, edgeDegreeSum_def, edgeWeightSum_def]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    induction e using Sym2.ind with | _ u v =>
      obtain ⟨hu, hv⟩ := adj_degree_pos_nat (G.mem_edgeFinset.mp he)
      have huR : (0 : ℝ) < (G.degree u : ℝ) := Nat.cast_pos.mpr hu
      have hvR : (0 : ℝ) < (G.degree v : ℝ) := Nat.cast_pos.mpr hv
      simp only [gaSqrtDivSum, degSqSumDivSumSq, Sym2.lift_mk, isddWeight_def]
      rw [div_pow, Real.sq_sqrt (mul_pos huR hvR).le]
      have hsum : (G.degree u : ℝ) + (G.degree v : ℝ) ≠ 0 := by positivity
      have hsq : (G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2 ≠ 0 := by positivity
      field_simp [hsum, hsq]
  · intro e he
    induction e using Sym2.ind with | _ u v =>
      obtain ⟨hu, hv⟩ := adj_degree_pos_nat (G.mem_edgeFinset.mp he)
      have huR : (0 : ℝ) < (G.degree u : ℝ) := Nat.cast_pos.mpr hu
      have hvR : (0 : ℝ) < (G.degree v : ℝ) := Nat.cast_pos.mpr hv
      simp only [degSqSumDivSumSq, Sym2.lift_mk]
      positivity
  · have hpt : ∀ e ∈ G.edgeFinset, degSqSumDivSumSq G e = 1 - twoProdDivSumSq G e := by
      intro e he
      induction e using Sym2.ind with | _ u v =>
        obtain ⟨hu, hv⟩ := adj_degree_pos_nat (G.mem_edgeFinset.mp he)
        have huR : (0 : ℝ) < (G.degree u : ℝ) := Nat.cast_pos.mpr hu
        have hvR : (0 : ℝ) < (G.degree v : ℝ) := Nat.cast_pos.mpr hv
        have hsum : (G.degree u : ℝ) + (G.degree v : ℝ) ≠ 0 := by positivity
        simp only [degSqSumDivSumSq, twoProdDivSumSq, Sym2.lift_mk]
        field_simp [hsum]
        ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  · rw [secondZagrebIndex_def, edgeDegreeSum_def, edgeWeightSum_def, Finset.sum_div]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    induction e using Sym2.ind with | _ u v =>
      simp only [prodDivTwoMaxDegSq, Sym2.lift_mk]
  · intro e he
    induction e using Sym2.ind with | _ u v =>
      obtain ⟨hu, hv⟩ := adj_degree_pos_nat (G.mem_edgeFinset.mp he)
      have huR : (0 : ℝ) < (G.degree u : ℝ) := Nat.cast_pos.mpr hu
      have hvR : (0 : ℝ) < (G.degree v : ℝ) := Nat.cast_pos.mpr hv
      have huM : (G.degree u : ℝ) ≤ (G.maxDegree : ℝ) :=
        Nat.cast_le.mpr (G.degree_le_maxDegree u)
      have hvM : (G.degree v : ℝ) ≤ (G.maxDegree : ℝ) :=
        Nat.cast_le.mpr (G.degree_le_maxDegree v)
      have hden1 : 0 < 2 * (G.maxDegree : ℝ) ^ 2 := by positivity
      have hden2 : 0 < ((G.degree u : ℝ) + (G.degree v : ℝ)) ^ 2 := by positivity
      simp only [prodDivTwoMaxDegSq, twoProdDivSumSq, Sym2.lift_mk]
      rw [div_le_div_iff₀ hden1 hden2]
      have hsum_sq : ((G.degree u : ℝ) + (G.degree v : ℝ)) ^ 2 ≤ 4 * (G.maxDegree : ℝ) ^ 2 := by
        nlinarith
      nlinarith [mul_pos huR hvR]

/-- Lower bound relating $ISDD(G)$ to the geometric-arithmetic index $GA(G)$, the maximum degree
$\Delta(G)$, and the second Zagreb index $M_2(G)$ on any graph with at least one edge:
$\frac{\Delta(G)^2 GA(G)^2}{4 |E(G)| \Delta(G)^2 - 2 M_2(G)} \le ISDD(G)$. -/
theorem ga_sq_mul_maxDegree_sq_div_le_inverseSymmetricDivisionDegIndex
    (hne : G.edgeFinset.Nonempty) :
    (G.maxDegree : ℝ) ^ 2 * G.geometricArithmeticIndex ^ 2 /
        (4 * (#G.edgeFinset : ℝ) * (G.maxDegree : ℝ) ^ 2 - 2 * G.secondZagrebIndex) ≤
      G.inverseSymmetricDivisionDegIndex := by
  obtain ⟨hga, hisdd, ha_pos, ha_eq, hm2_eq, hpt_le⟩ := ga_titu_sum_identities hne
  have htitu : (∑ e ∈ G.edgeFinset, gaSqrtDivSum G e) ^ 2 /
      (∑ e ∈ G.edgeFinset, degSqSumDivSumSq G e) ≤
      ∑ e ∈ G.edgeFinset, gaSqrtDivSum G e ^ 2 / degSqSumDivSumSq G e :=
    Real.sq_sum_div_sum_le_sum_sq_div ha_pos
  rw [hga, hisdd] at htitu
  have hA_pos : 0 < ∑ e ∈ G.edgeFinset, degSqSumDivSumSq G e := Finset.sum_pos ha_pos hne
  have hΔ_pos : (0 : ℝ) < (G.maxDegree : ℝ) :=
    Nat.cast_pos.mpr (maxDegree_pos_of_nonempty hne)
  have hden_pos :
      0 < 4 * (#G.edgeFinset : ℝ) * (G.maxDegree : ℝ) ^ 2 - 2 * G.secondZagrebIndex :=
    four_mul_card_mul_maxDegree_sq_sub_two_mul_secondZagrebIndex_pos hne
  have hm2_le : G.secondZagrebIndex / (2 * (G.maxDegree : ℝ) ^ 2) ≤
      ∑ e ∈ G.edgeFinset, twoProdDivSumSq G e := by
    rw [hm2_eq]
    exact Finset.sum_le_sum hpt_le
  have hA_le : ∑ e ∈ G.edgeFinset, degSqSumDivSumSq G e ≤
      (#G.edgeFinset : ℝ) - G.secondZagrebIndex / (2 * (G.maxDegree : ℝ) ^ 2) := by
    rw [ha_eq]
    linarith
  have hB_pos : 0 < (#G.edgeFinset : ℝ) - G.secondZagrebIndex / (2 * (G.maxDegree : ℝ) ^ 2) :=
    lt_of_lt_of_le hA_pos hA_le
  have hquot_eq :
      (G.maxDegree : ℝ) ^ 2 * G.geometricArithmeticIndex ^ 2 /
          (4 * (#G.edgeFinset : ℝ) * (G.maxDegree : ℝ) ^ 2 - 2 * G.secondZagrebIndex) =
        (G.geometricArithmeticIndex / 2) ^ 2 /
          ((#G.edgeFinset : ℝ) - G.secondZagrebIndex / (2 * (G.maxDegree : ℝ) ^ 2)) := by
    rw [div_eq_div_iff hden_pos.ne' hB_pos.ne']
    field_simp [hΔ_pos.ne']
    ring
  rw [hquot_eq]
  exact (div_le_div_of_nonneg_left (sq_nonneg _) hA_pos hA_le).trans htitu

/-- Sharp equality characterization for the $ISDD$–$GA$–$M_2$ bound on any graph with at least one
edge: equality holds if and only if every positive-degree vertex has degree $\Delta(G)$. -/
theorem inverseSymmetricDivisionDegIndex_eq_ga_bound_iff (hne : G.edgeFinset.Nonempty) :
    G.inverseSymmetricDivisionDegIndex =
        (G.maxDegree : ℝ) ^ 2 * G.geometricArithmeticIndex ^ 2 /
          (4 * (#G.edgeFinset : ℝ) * (G.maxDegree : ℝ) ^ 2 - 2 * G.secondZagrebIndex) ↔
      ∀ v : V, 0 < G.degree v → G.degree v = G.maxDegree := by
  have hm_pos : (0 : ℝ) < (#G.edgeFinset : ℝ) := card_edgeFinset_pos hne
  have hΔ_pos : (0 : ℝ) < (G.maxDegree : ℝ) :=
    Nat.cast_pos.mpr (maxDegree_pos_of_nonempty hne)
  have hden_pos :
      0 < 4 * (#G.edgeFinset : ℝ) * (G.maxDegree : ℝ) ^ 2 - 2 * G.secondZagrebIndex :=
    four_mul_card_mul_maxDegree_sq_sub_two_mul_secondZagrebIndex_pos hne
  constructor
  · intro heq
    obtain ⟨hga, hisdd, ha_pos, ha_eq, hm2_eq, hpt_le⟩ := ga_titu_sum_identities hne
    have htitu : (G.geometricArithmeticIndex / 2) ^ 2 /
        (∑ e ∈ G.edgeFinset, degSqSumDivSumSq G e) ≤ G.inverseSymmetricDivisionDegIndex := by
      rw [← hga, ← hisdd]
      exact Real.sq_sum_div_sum_le_sum_sq_div ha_pos
    have hA_pos : 0 < ∑ e ∈ G.edgeFinset, degSqSumDivSumSq G e := Finset.sum_pos ha_pos hne
    have hm2_le : G.secondZagrebIndex / (2 * (G.maxDegree : ℝ) ^ 2) ≤
        ∑ e ∈ G.edgeFinset, twoProdDivSumSq G e := by
      rw [hm2_eq]
      exact Finset.sum_le_sum hpt_le
    have hA_le : ∑ e ∈ G.edgeFinset, degSqSumDivSumSq G e ≤
        (#G.edgeFinset : ℝ) - G.secondZagrebIndex / (2 * (G.maxDegree : ℝ) ^ 2) := by
      rw [ha_eq]
      linarith
    have hB_pos : 0 < (#G.edgeFinset : ℝ) - G.secondZagrebIndex / (2 * (G.maxDegree : ℝ) ^ 2) :=
      lt_of_lt_of_le hA_pos hA_le
    have hquot_eq :
        (G.maxDegree : ℝ) ^ 2 * G.geometricArithmeticIndex ^ 2 /
            (4 * (#G.edgeFinset : ℝ) * (G.maxDegree : ℝ) ^ 2 - 2 * G.secondZagrebIndex) =
          (G.geometricArithmeticIndex / 2) ^ 2 /
            ((#G.edgeFinset : ℝ) - G.secondZagrebIndex / (2 * (G.maxDegree : ℝ) ^ 2)) := by
      rw [div_eq_div_iff hden_pos.ne' hB_pos.ne']
      field_simp [hΔ_pos.ne']
      ring
    have hmid_eq :
        (G.geometricArithmeticIndex / 2) ^ 2 / (∑ e ∈ G.edgeFinset, degSqSumDivSumSq G e) =
          (G.geometricArithmeticIndex / 2) ^ 2 /
            ((#G.edgeFinset : ℝ) - G.secondZagrebIndex / (2 * (G.maxDegree : ℝ) ^ 2)) := by
      have hle1 : (G.geometricArithmeticIndex / 2) ^ 2 /
          ((#G.edgeFinset : ℝ) - G.secondZagrebIndex / (2 * (G.maxDegree : ℝ) ^ 2)) ≤
          (G.geometricArithmeticIndex / 2) ^ 2 / (∑ e ∈ G.edgeFinset, degSqSumDivSumSq G e) :=
        div_le_div_of_nonneg_left (sq_nonneg _) hA_pos hA_le
      linarith [heq, hquot_eq, htitu]
    have hGA_pos : 0 < (G.geometricArithmeticIndex / 2) ^ 2 :=
      sq_pos_of_pos (half_pos (G.geometricArithmeticIndex_pos hne))
    have hAB : ∑ e ∈ G.edgeFinset, degSqSumDivSumSq G e =
        (#G.edgeFinset : ℝ) - G.secondZagrebIndex / (2 * (G.maxDegree : ℝ) ^ 2) := by
      rw [div_eq_div_iff hA_pos.ne' hB_pos.ne'] at hmid_eq
      exact mul_left_cancel₀ hGA_pos.ne' hmid_eq.symm
    have hsum_eq : ∑ e ∈ G.edgeFinset, prodDivTwoMaxDegSq G e =
        ∑ e ∈ G.edgeFinset, twoProdDivSumSq G e := by
      linarith [ha_eq, hm2_eq]
    rw [Finset.sum_eq_sum_iff_of_le hpt_le] at hsum_eq
    intro v hv
    rw [← G.card_neighborFinset_eq_degree] at hv
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hv
    have hadj : G.Adj v u := (G.mem_neighborFinset v u).mp hu
    have hpt := hsum_eq s(v, u) (G.mem_edgeFinset.mpr hadj)
    obtain ⟨hv_pos, hu_pos⟩ := adj_degree_pos_nat hadj
    have hvR : (0 : ℝ) < (G.degree v : ℝ) := Nat.cast_pos.mpr hv_pos
    have huR : (0 : ℝ) < (G.degree u : ℝ) := Nat.cast_pos.mpr hu_pos
    have hden1 : 0 < 2 * (G.maxDegree : ℝ) ^ 2 := by positivity
    have hden2 : 0 < ((G.degree v : ℝ) + (G.degree u : ℝ)) ^ 2 := by positivity
    simp only [prodDivTwoMaxDegSq, twoProdDivSumSq, Sym2.lift_mk] at hpt
    rw [div_eq_div_iff hden1.ne' hden2.ne'] at hpt
    have hsq_eq : ((G.degree v : ℝ) + (G.degree u : ℝ)) ^ 2 = (2 * (G.maxDegree : ℝ)) ^ 2 := by
      have hprod : 0 < (G.degree v : ℝ) * (G.degree u : ℝ) := mul_pos hvR huR
      nlinarith
    have hvM : (G.degree v : ℝ) ≤ (G.maxDegree : ℝ) := Nat.cast_le.mpr (G.degree_le_maxDegree v)
    have huM : (G.degree u : ℝ) ≤ (G.maxDegree : ℝ) := Nat.cast_le.mpr (G.degree_le_maxDegree u)
    have hsum_eq' : (G.degree v : ℝ) + (G.degree u : ℝ) = 2 * (G.maxDegree : ℝ) := by nlinarith
    have hv_eq : (G.degree v : ℝ) = (G.maxDegree : ℝ) := by linarith
    exact Nat.cast_injective hv_eq
  · intro hdeg
    have hedge : ∀ u v, G.Adj u v → G.degree u = G.maxDegree ∧ G.degree v = G.maxDegree :=
      fun u v huv ↦ let ⟨hu, hv⟩ := adj_degree_pos_nat huv; ⟨hdeg u hu, hdeg v hv⟩
    have hisdd_eq : G.inverseSymmetricDivisionDegIndex = (#G.edgeFinset : ℝ) * (1 / 2) := by
      rw [inverseSymmetricDivisionDegIndex_def]
      refine (G.edgeDegreeSum_congr _ (fun _ _ ↦ rfl) fun u v huv ↦ ?_).trans
        (G.edgeDegreeSum_const (1 / 2))
      obtain ⟨hu, hv⟩ := hedge u v huv
      rw [hu, hv, isddWeight_self hΔ_pos.ne']
    have hga_eq : G.geometricArithmeticIndex = (#G.edgeFinset : ℝ) := by
      rw [geometricArithmeticIndex_def]
      simpa only [mul_one] using
        (G.edgeDegreeSum_congr _ (fun _ _ ↦ rfl) fun u v huv ↦ by
          obtain ⟨hu, hv⟩ := hedge u v huv
          rw [hu, hv, gaWeight_self hΔ_pos]).trans (G.edgeDegreeSum_const 1)
    have hm2_eq : G.secondZagrebIndex = (#G.edgeFinset : ℝ) * (G.maxDegree : ℝ) ^ 2 := by
      rw [secondZagrebIndex_def]
      refine (G.edgeDegreeSum_congr _ (fun _ _ ↦ rfl) fun u v huv ↦ ?_).trans
        (G.edgeDegreeSum_const ((G.maxDegree : ℝ) ^ 2))
      obtain ⟨hu, hv⟩ := hedge u v huv
      rw [hu, hv, sq]
    rw [hisdd_eq, hga_eq, hm2_eq]
    have hden' :
        4 * (#G.edgeFinset : ℝ) * (G.maxDegree : ℝ) ^ 2 -
            2 * ((#G.edgeFinset : ℝ) * (G.maxDegree : ℝ) ^ 2) ≠ 0 := by
      nlinarith [mul_pos hm_pos (sq_pos_of_pos hΔ_pos)]
    field_simp [hden']
    ring

private lemma edgeFinset_nonempty_of_minDegree_pos (hδ : 0 < G.minDegree) :
    G.edgeFinset.Nonempty := by
  have hneV : Nonempty V := by
    by_contra h
    rw [not_nonempty_iff] at h
    have hzero : G.minDegree = 0 := G.minDegree_of_subsingleton
    omega
  obtain ⟨v⟩ := hneV
  have hdv : 0 < G.degree v := lt_of_lt_of_le hδ (G.minDegree_le_degree v)
  rw [← G.card_neighborFinset_eq_degree] at hdv
  obtain ⟨u, hu⟩ := Finset.card_pos.mp hdv
  exact ⟨s(v, u), G.mem_edgeFinset.mpr ((G.mem_neighborFinset v u).mp hu)⟩

/-- When $\delta(G) > 0$, equality in the $ISDD$–$GA$–$M_2$ bound holds if and only if $G$ is
regular. -/
theorem inverseSymmetricDivisionDegIndex_eq_ga_bound_iff_isRegular_of_minDegree_pos
    (hδ : 0 < G.minDegree) :
    G.inverseSymmetricDivisionDegIndex =
        (G.maxDegree : ℝ) ^ 2 * G.geometricArithmeticIndex ^ 2 /
          (4 * (#G.edgeFinset : ℝ) * (G.maxDegree : ℝ) ^ 2 - 2 * G.secondZagrebIndex) ↔
      G.IsRegular := by
  have hne : G.edgeFinset.Nonempty := edgeFinset_nonempty_of_minDegree_pos hδ
  rw [inverseSymmetricDivisionDegIndex_eq_ga_bound_iff hne]
  have hneV : Nonempty V := by
    obtain ⟨e, _⟩ := hne
    induction e using Sym2.ind with | _ u _ => exact ⟨u⟩
  constructor
  · intro h
    exact ⟨G.maxDegree, fun v ↦ h v (lt_of_lt_of_le hδ (G.minDegree_le_degree v))⟩
  · rintro ⟨d, hd⟩ v _
    rw [hd v, hd.maxDegree_eq]

/-- On a connected graph with at least one edge, equality in the $ISDD$–$GA$–$M_2$ bound holds if
and only if $G$ is regular. -/
theorem Connected.inverseSymmetricDivisionDegIndex_eq_ga_bound_iff_isRegular
    (hc : G.Connected) (hne : G.edgeFinset.Nonempty) :
    G.inverseSymmetricDivisionDegIndex =
        (G.maxDegree : ℝ) ^ 2 * G.geometricArithmeticIndex ^ 2 /
          (4 * (#G.edgeFinset : ℝ) * (G.maxDegree : ℝ) ^ 2 - 2 * G.secondZagrebIndex) ↔
      G.IsRegular := by
  obtain ⟨e, he⟩ := hne
  have hnt : Nontrivial V := by
    induction e using Sym2.ind with | _ u v =>
      exact ⟨⟨u, v, G.ne_of_adj (G.mem_edgeFinset.mp he)⟩⟩
  exact inverseSymmetricDivisionDegIndex_eq_ga_bound_iff_isRegular_of_minDegree_pos
    hc.preconnected.minDegree_pos_of_nontrivial

/-- The $GA$–$M_2$–$\Delta$ lower bound dominates the $GA^2 / (4m)$ lower bound on any graph with
at least one edge. -/
theorem ga_sq_div_four_mul_card_le_ga_maxDegree_bound (hne : G.edgeFinset.Nonempty) :
    G.geometricArithmeticIndex ^ 2 / (4 * (#G.edgeFinset : ℝ)) ≤
      (G.maxDegree : ℝ) ^ 2 * G.geometricArithmeticIndex ^ 2 /
        (4 * (#G.edgeFinset : ℝ) * (G.maxDegree : ℝ) ^ 2 - 2 * G.secondZagrebIndex) := by
  have hm : (0 : ℝ) < (#G.edgeFinset : ℝ) := card_edgeFinset_pos hne
  have hΔ : (0 : ℝ) < (G.maxDegree : ℝ) := Nat.cast_pos.mpr (maxDegree_pos_of_nonempty hne)
  have hden :
      0 < 4 * (#G.edgeFinset : ℝ) * (G.maxDegree : ℝ) ^ 2 - 2 * G.secondZagrebIndex :=
    four_mul_card_mul_maxDegree_sq_sub_two_mul_secondZagrebIndex_pos hne
  have hle :
      4 * (#G.edgeFinset : ℝ) * (G.maxDegree : ℝ) ^ 2 - 2 * G.secondZagrebIndex ≤
        4 * (#G.edgeFinset : ℝ) * (G.maxDegree : ℝ) ^ 2 := by
    linarith [G.secondZagrebIndex_nonneg]
  have hrewrite :
      G.geometricArithmeticIndex ^ 2 / (4 * (#G.edgeFinset : ℝ)) =
        (G.maxDegree : ℝ) ^ 2 * G.geometricArithmeticIndex ^ 2 /
          (4 * (#G.edgeFinset : ℝ) * (G.maxDegree : ℝ) ^ 2) := by
    field_simp [hm.ne', hΔ.ne']
  rw [hrewrite]
  exact div_le_div_of_nonneg_left (by positivity) hden hle

/-- The $GA$–$M_2$–$\Delta$ lower bound strictly dominates the $GA^2 / (4m)$ lower bound on any
graph with at least one edge. -/
theorem ga_sq_div_four_mul_card_lt_ga_maxDegree_bound (hne : G.edgeFinset.Nonempty) :
    G.geometricArithmeticIndex ^ 2 / (4 * (#G.edgeFinset : ℝ)) <
      (G.maxDegree : ℝ) ^ 2 * G.geometricArithmeticIndex ^ 2 /
        (4 * (#G.edgeFinset : ℝ) * (G.maxDegree : ℝ) ^ 2 - 2 * G.secondZagrebIndex) := by
  have hm : (0 : ℝ) < (#G.edgeFinset : ℝ) := card_edgeFinset_pos hne
  have hΔ : (0 : ℝ) < (G.maxDegree : ℝ) := Nat.cast_pos.mpr (maxDegree_pos_of_nonempty hne)
  have hGA : 0 < G.geometricArithmeticIndex := G.geometricArithmeticIndex_pos hne
  have hM2 : 0 < G.secondZagrebIndex := secondZagrebIndex_pos hne
  have hden :
      0 < 4 * (#G.edgeFinset : ℝ) * (G.maxDegree : ℝ) ^ 2 - 2 * G.secondZagrebIndex :=
    four_mul_card_mul_maxDegree_sq_sub_two_mul_secondZagrebIndex_pos hne
  have hlt :
      4 * (#G.edgeFinset : ℝ) * (G.maxDegree : ℝ) ^ 2 - 2 * G.secondZagrebIndex <
        4 * (#G.edgeFinset : ℝ) * (G.maxDegree : ℝ) ^ 2 := by
    linarith
  have hrewrite :
      G.geometricArithmeticIndex ^ 2 / (4 * (#G.edgeFinset : ℝ)) =
        (G.maxDegree : ℝ) ^ 2 * G.geometricArithmeticIndex ^ 2 /
          (4 * (#G.edgeFinset : ℝ) * (G.maxDegree : ℝ) ^ 2) := by
    field_simp [hm.ne', hΔ.ne']
  rw [hrewrite]
  exact div_lt_div_of_pos_left (mul_pos (sq_pos_of_pos hΔ) (sq_pos_of_pos hGA)) hden hlt

/-- Strict inequality $GA(G)^2 / (4 |E(G)|) < ISDD(G)$ on any graph with at least one edge. -/
theorem ga_sq_div_four_mul_card_lt_inverseSymmetricDivisionDegIndex
    (hne : G.edgeFinset.Nonempty) :
    G.geometricArithmeticIndex ^ 2 / (4 * (#G.edgeFinset : ℝ)) <
      G.inverseSymmetricDivisionDegIndex :=
  (ga_sq_div_four_mul_card_lt_ga_maxDegree_bound hne).trans_le
    (ga_sq_mul_maxDegree_sq_div_le_inverseSymmetricDivisionDegIndex hne)

end GaSecondZagrebBounds

/-! ### 2. Counterexample for the `GA`–`M_2` Equality Characterization (`K_3 ⊔ K_1`) -/

section Erratum1

/-- Disjoint union $K_3 \sqcup K_1$ on `Fin 4`: vertices `0, 1, 2` form a triangle and vertex `3`
is isolated. -/
def erratum1Counterexample : SimpleGraph (Fin 4) where
  Adj u v := u ≠ v ∧ u.val < 3 ∧ v.val < 3
  symm := ⟨fun {_ _} h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Decidable adjacency relation for `SimpleGraph.erratum1Counterexample`. -/
instance : DecidableRel erratum1Counterexample.Adj := fun u v ↦
  decidable_of_iff (u ≠ v ∧ u.val < 3 ∧ v.val < 3) Iff.rfl

private lemma erratum1Counterexample_stats :
    #erratum1Counterexample.edgeFinset = 3 ∧ erratum1Counterexample.maxDegree = 2 ∧
      (∀ u v : Fin 4, erratum1Counterexample.Adj u v →
        erratum1Counterexample.degree u = 2 ∧ erratum1Counterexample.degree v = 2) := by
  decide

/-- The counterexample graph $K_3 \sqcup K_1$ has nonempty edge set (`m = 3`). -/
theorem erratum1Counterexample_nonempty : erratum1Counterexample.edgeFinset.Nonempty :=
  ⟨s(0, 1), by decide⟩

private lemma erratum1Counterexample_values :
    (#erratum1Counterexample.edgeFinset : ℝ) = 3 ∧
      (erratum1Counterexample.maxDegree : ℝ) = 2 ∧
      erratum1Counterexample.geometricArithmeticIndex = 3 ∧
      erratum1Counterexample.secondZagrebIndex = 12 ∧
      erratum1Counterexample.inverseSymmetricDivisionDegIndex = 3 / 2 := by
  obtain ⟨hm, hΔ, hdeg⟩ := erratum1Counterexample_stats
  have hmR : (#erratum1Counterexample.edgeFinset : ℝ) = 3 := by exact_mod_cast hm
  have hΔR : (erratum1Counterexample.maxDegree : ℝ) = 2 := by exact_mod_cast hΔ
  have hga : erratum1Counterexample.geometricArithmeticIndex = 3 := by
    rw [geometricArithmeticIndex_def]
    refine (erratum1Counterexample.edgeDegreeSum_congr (w₂ := fun _ _ ↦ (1 : ℝ)) _
      (fun _ _ ↦ rfl) fun u v huv ↦ ?_).trans ?_
    · obtain ⟨hu, hv⟩ := hdeg u v huv
      rw [hu, hv, gaWeight_self (by norm_num)]
    · rw [edgeDegreeSum_const, hmR, mul_one]
  have hm2 : erratum1Counterexample.secondZagrebIndex = 12 := by
    rw [secondZagrebIndex_def]
    refine (erratum1Counterexample.edgeDegreeSum_congr (w₂ := fun _ _ ↦ (4 : ℝ)) _
      (fun _ _ ↦ rfl) fun u v huv ↦ ?_).trans ?_
    · obtain ⟨hu, hv⟩ := hdeg u v huv
      rw [hu, hv]
      norm_num
    · rw [edgeDegreeSum_const, hmR]
      norm_num
  have hisdd : erratum1Counterexample.inverseSymmetricDivisionDegIndex = 3 / 2 := by
    rw [inverseSymmetricDivisionDegIndex_def]
    refine (erratum1Counterexample.edgeDegreeSum_congr (w₂ := fun _ _ ↦ (1 / 2 : ℝ)) _
      (fun _ _ ↦ rfl) fun u v huv ↦ ?_).trans ?_
    · obtain ⟨hu, hv⟩ := hdeg u v huv
      rw [hu, hv, isddWeight_self (by norm_num)]
    · rw [edgeDegreeSum_const, hmR]
      norm_num
  exact ⟨hmR, hΔR, hga, hm2, hisdd⟩

/-- On `erratum1Counterexample`, the denominator $4m\Delta^2 - 2M_2 = 24$ is strictly positive. -/
theorem erratum1Counterexample_den_pos :
    0 < 4 * (#erratum1Counterexample.edgeFinset : ℝ) * (erratum1Counterexample.maxDegree : ℝ) ^ 2 -
      2 * erratum1Counterexample.secondZagrebIndex := by
  obtain ⟨hmR, hΔR, _, hm2, _⟩ := erratum1Counterexample_values
  rw [hmR, hΔR, hm2]
  norm_num

/-- On `erratum1Counterexample` ($K_3 \sqcup K_1$), exact equality holds in the $ISDD$–$GA$–$M_2$
bound (both sides equal `3 / 2`). -/
theorem erratum1Counterexample_equality :
    erratum1Counterexample.inverseSymmetricDivisionDegIndex =
      (erratum1Counterexample.maxDegree : ℝ) ^ 2 *
          erratum1Counterexample.geometricArithmeticIndex ^ 2 /
        (4 * (#erratum1Counterexample.edgeFinset : ℝ) *
            (erratum1Counterexample.maxDegree : ℝ) ^ 2 -
          2 * erratum1Counterexample.secondZagrebIndex) := by
  obtain ⟨hmR, hΔR, hga, hm2, hisdd⟩ := erratum1Counterexample_values
  rw [hisdd, hmR, hΔR, hga, hm2]
  norm_num

/-- The graph $K_3 \sqcup K_1$ is not regular (having vertex degrees `2` and `0`). -/
theorem erratum1Counterexample_not_isRegular : ¬ erratum1Counterexample.IsRegular := by
  rw [isRegular_iff]
  rintro ⟨d, hd⟩
  have h0 : erratum1Counterexample.degree 0 = 2 := by decide
  have h3 : erratum1Counterexample.degree 3 = 0 := by decide
  have e0 := hd 0
  have e3 := hd 3
  omega

end Erratum1

/-! ### 3. Characterization of Constant Edge Degree Ratio on Connected Graphs -/

section EdgeDegRatioClassification

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

private lemma edgeDegRatio_wedge_eq_or_quad
    (hconst : ∀ e₁ ∈ G.edgeFinset, ∀ e₂ ∈ G.edgeFinset, edgeDegRatio G e₁ = edgeDegRatio G e₂)
    (hpos : ∀ v : V, 0 < G.degree v) {i j k : V} (hij : G.Adj i j) (hik : G.Adj i k) :
    G.degree j = G.degree k ∨
      (G.degree i : ℝ) ^ 2 - (G.degree i : ℝ) * ((G.degree j : ℝ) + (G.degree k : ℝ)) -
        (G.degree j : ℝ) * (G.degree k : ℝ) = 0 := by
  have heq := hconst s(i, j) (G.mem_edgeFinset.mpr hij) s(i, k) (G.mem_edgeFinset.mpr hik)
  rw [edgeDegRatio_mk, edgeDegRatio_mk, degSumDivSqSumWeight_def, degSumDivSqSumWeight_def] at heq
  have hi : (0 : ℝ) < (G.degree i : ℝ) := Nat.cast_pos.mpr (hpos i)
  have hden1 : 0 < (G.degree i : ℝ) ^ 2 + (G.degree j : ℝ) ^ 2 := by positivity
  have hden2 : 0 < (G.degree i : ℝ) ^ 2 + (G.degree k : ℝ) ^ 2 := by positivity
  rw [div_eq_div_iff hden1.ne' hden2.ne'] at heq
  have hfac :
      ((G.degree j : ℝ) - (G.degree k : ℝ)) *
          ((G.degree i : ℝ) ^ 2 - (G.degree i : ℝ) * ((G.degree j : ℝ) + (G.degree k : ℝ)) -
            (G.degree j : ℝ) * (G.degree k : ℝ)) = 0 := by
    linarith
  rcases mul_eq_zero.mp hfac with hjk | hquad
  · left
    exact Nat.cast_injective (sub_eq_zero.mp hjk)
  · right
    exact hquad

private lemma walk_degree_eq_maxDegree_of_adj_maxDegree
    (hwedge : ∀ {i j k : V}, G.Adj i j → G.Adj i k →
      G.degree j = G.degree k ∨
        (G.degree i : ℝ) ^ 2 - (G.degree i : ℝ) * ((G.degree j : ℝ) + (G.degree k : ℝ)) -
          (G.degree j : ℝ) * (G.degree k : ℝ) = 0)
    (hpos : ∀ v : V, 0 < G.degree v)
    {a b : V} (w : G.Walk a b)
    (hstart : ∃ c, G.Adj a c ∧ G.degree a = G.maxDegree ∧ G.degree c = G.maxDegree) :
    G.degree b = G.maxDegree := by
  induction w with
  | nil =>
    obtain ⟨_, _, ha, _⟩ := hstart
    exact ha
  | @cons a x b hadj _ ih =>
    obtain ⟨c, hac, ha, hc⟩ := hstart
    have hx : G.degree x = G.maxDegree := by
      rcases hwedge hac hadj with hdeg | hquad
      · exact hc ▸ hdeg.symm
      · exfalso
        have hxpos : (0 : ℝ) < (G.degree x : ℝ) := Nat.cast_pos.mpr (hpos x)
        have hΔpos : (0 : ℝ) < (G.maxDegree : ℝ) := by
          have : 0 < G.degree a := hpos a
          rw [ha] at this
          exact Nat.cast_pos.mpr this
        have haR : (G.degree a : ℝ) = (G.maxDegree : ℝ) := congrArg Nat.cast ha
        have hcR : (G.degree c : ℝ) = (G.maxDegree : ℝ) := congrArg Nat.cast hc
        rw [haR, hcR] at hquad
        nlinarith
    exact ih ⟨a, hadj.symm, hx, ha⟩

private lemma walk_bipartite_good
    (hwedge : ∀ {i j k : V}, G.Adj i j → G.Adj i k →
      G.degree j = G.degree k ∨
        (G.degree i : ℝ) ^ 2 - (G.degree i : ℝ) * ((G.degree j : ℝ) + (G.degree k : ℝ)) -
          (G.degree j : ℝ) * (G.degree k : ℝ) = 0)
    (hpos : ∀ v : V, 0 < G.degree v)
    (hno : ∀ u v : V, G.Adj u v → G.degree u = G.maxDegree → G.degree v ≠ G.maxDegree)
    {a b : V} (w : G.Walk a b)
    (ha : G.degree a = G.maxDegree ∨
      (G.degree a ≠ G.maxDegree ∧ ∃ u, G.degree u = G.maxDegree ∧ G.Adj a u)) :
    G.degree b = G.maxDegree ∨
      (G.degree b ≠ G.maxDegree ∧ ∃ u, G.degree u = G.maxDegree ∧ G.Adj b u) := by
  induction w with
  | nil => exact ha
  | @cons a x b hadj _ ih =>
    apply ih
    rcases ha with haM | ⟨_, u, huM, hau⟩
    · right
      exact ⟨hno a x hadj haM, a, haM, hadj.symm⟩
    · left
      rcases hwedge hau hadj with hux | hquad
      · exact huM ▸ hux.symm
      · exfalso
        have hax : (0 : ℝ) < (G.degree a : ℝ) := Nat.cast_pos.mpr (hpos a)
        have hx : (0 : ℝ) < (G.degree x : ℝ) := Nat.cast_pos.mpr (hpos x)
        have haM : (G.degree a : ℝ) ≤ (G.maxDegree : ℝ) :=
          Nat.cast_le.mpr (G.degree_le_maxDegree a)
        have huR : (G.degree u : ℝ) = (G.maxDegree : ℝ) := congrArg Nat.cast huM
        rw [huR] at hquad
        nlinarith

private lemma gammaThree_involution {Δ δ : ℝ} (hΔ : 0 < Δ) (hδ : 0 ≤ δ) :
    Δ * (Δ - Δ * (Δ - δ) / (Δ + δ)) / (Δ + Δ * (Δ - δ) / (Δ + δ)) = δ := by
  have hsum : Δ + δ ≠ 0 := by linarith
  have hden : Δ + Δ * (Δ - δ) / (Δ + δ) ≠ 0 := by
    have h1 : Δ + Δ * (Δ - δ) / (Δ + δ) = 2 * Δ ^ 2 / (Δ + δ) := by
      field_simp [hsum]
      ring
    rw [h1]
    positivity
  field_simp [hsum, hden, hΔ.ne']
  ring

private lemma walk_mem_W_hasGamma3Deg
    (hwedge : ∀ {i j k : V}, G.Adj i j → G.Adj i k →
      G.degree j = G.degree k ∨
        (G.degree i : ℝ) ^ 2 - (G.degree i : ℝ) * ((G.degree j : ℝ) + (G.degree k : ℝ)) -
          (G.degree j : ℝ) * (G.degree k : ℝ) = 0)
    (hpos : ∀ v : V, 0 < G.degree v)
    (hbip : G.IsBipartiteWith {v | G.degree v = G.maxDegree} {v | G.degree v ≠ G.maxDegree}) :
    ∀ {a b : V}, G.Walk a b →
      a ∈ {v | G.degree v ≠ G.maxDegree} →
      b ∈ {v | G.degree v ≠ G.maxDegree} →
      ((G.degree a : ℝ) = (G.minDegree : ℝ) ∨
        (G.degree a : ℝ) = (G.maxDegree : ℝ) * ((G.maxDegree : ℝ) - (G.minDegree : ℝ)) /
          ((G.maxDegree : ℝ) + (G.minDegree : ℝ))) →
      ((G.degree b : ℝ) = (G.minDegree : ℝ) ∨
        (G.degree b : ℝ) = (G.maxDegree : ℝ) * ((G.maxDegree : ℝ) - (G.minDegree : ℝ)) /
          ((G.maxDegree : ℝ) + (G.minDegree : ℝ)))
  | _, _, .nil, _, _, ha_deg => ha_deg
  | _, _, .cons hadj .nil, haW, hbW, _ =>
    False.elim (hbW (hbip.mem_of_mem_adj' haW hadj.symm))
  | a, b, .cons hadj₁ (.cons hadj₂ w'), haW, hbW, ha_deg => by
    rename_i u c
    have huU : u ∈ {v | G.degree v = G.maxDegree} := by
      rcases hbip.mem_of_adj hadj₁ with ⟨haU, _⟩ | ⟨_, huU⟩
      · exact False.elim (haW haU)
      · exact huU
    have hcW : c ∈ {v | G.degree v ≠ G.maxDegree} := by
      rcases hbip.mem_of_adj hadj₂ with ⟨_, hcW⟩ | ⟨huW, _⟩
      · exact hcW
      · exact False.elim (huW huU)
    have huM : (G.degree u : ℝ) = (G.maxDegree : ℝ) := congrArg Nat.cast huU
    have hΔpos : (0 : ℝ) < (G.maxDegree : ℝ) := by
      have : 0 < G.degree u := hpos u
      rw [huU] at this
      exact Nat.cast_pos.mpr this
    have hc_deg :
        (G.degree c : ℝ) = (G.minDegree : ℝ) ∨
          (G.degree c : ℝ) = (G.maxDegree : ℝ) * ((G.maxDegree : ℝ) - (G.minDegree : ℝ)) /
            ((G.maxDegree : ℝ) + (G.minDegree : ℝ)) := by
      rcases hwedge hadj₁.symm hadj₂ with hdeg | hquad
      · simpa [hdeg] using ha_deg
      · have hapos : (0 : ℝ) < (G.degree a : ℝ) := Nat.cast_pos.mpr (hpos a)
        have haΔpos : (G.maxDegree : ℝ) + (G.degree a : ℝ) ≠ 0 := by positivity
        rw [huM] at hquad
        have hc_eq : (G.degree c : ℝ) =
            (G.maxDegree : ℝ) * ((G.maxDegree : ℝ) - (G.degree a : ℝ)) /
              ((G.maxDegree : ℝ) + (G.degree a : ℝ)) := by
          field_simp [haΔpos]
          linarith
        rcases ha_deg with ha_min | ha_inv
        · right
          rw [hc_eq, ha_min]
        · left
          rw [hc_eq, ha_inv]
          have hδ0 : (0 : ℝ) ≤ (G.minDegree : ℝ) := Nat.cast_nonneg _
          have hid : (G.maxDegree : ℝ) *
              ((G.maxDegree : ℝ) - (G.maxDegree : ℝ) * ((G.maxDegree : ℝ) - (G.minDegree : ℝ)) /
                ((G.maxDegree : ℝ) + (G.minDegree : ℝ))) /
              ((G.maxDegree : ℝ) + (G.maxDegree : ℝ) * ((G.maxDegree : ℝ) - (G.minDegree : ℝ)) /
                ((G.maxDegree : ℝ) + (G.minDegree : ℝ))) = (G.minDegree : ℝ) :=
            gammaThree_involution hΔpos hδ0
          linarith [hid]
    exact walk_mem_W_hasGamma3Deg hwedge hpos hbip w' hcW hbW hc_deg

/-- On a connected finite simple graph, `edgeDegRatio G` is constant across all edges if and only
if `G` is regular, semiregular bipartite, or belongs to $\Gamma_3$. -/
theorem Connected.forall_edgeDegRatio_eq_iff (hc : G.Connected) :
    (∀ e₁ ∈ G.edgeFinset, ∀ e₂ ∈ G.edgeFinset, edgeDegRatio G e₁ = edgeDegRatio G e₂) ↔
      G.IsRegular ∨ G.IsSemiregularBipartiteGraph ∨ IsInGammaThree G := by
  constructor
  · intro hconst
    rcases subsingleton_or_nontrivial V with hsub | hnt
    · left
      refine ⟨0, fun v ↦ ?_⟩
      rw [← G.card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro w hw
      rw [G.mem_neighborFinset] at hw
      exact G.ne_of_adj hw (Subsingleton.elim v w)
    · have hδ : 0 < G.minDegree := hc.preconnected.minDegree_pos_of_nontrivial
      have hpos : ∀ v : V, 0 < G.degree v := fun v ↦ lt_of_lt_of_le hδ (G.minDegree_le_degree v)
      have hwedge : ∀ {i j k : V}, G.Adj i j → G.Adj i k →
          G.degree j = G.degree k ∨
            (G.degree i : ℝ) ^ 2 - (G.degree i : ℝ) * ((G.degree j : ℝ) + (G.degree k : ℝ)) -
              (G.degree j : ℝ) * (G.degree k : ℝ) = 0 :=
        fun hij hik ↦ edgeDegRatio_wedge_eq_or_quad hconst hpos hij hik
      by_cases hE' : ∃ u v : V, G.Adj u v ∧ G.degree u = G.maxDegree ∧ G.degree v = G.maxDegree
      · left
        obtain ⟨u₀, v₀, hadj₀, hu₀, hv₀⟩ := hE'
        refine ⟨G.maxDegree, fun x ↦ ?_⟩
        obtain ⟨w⟩ := hc u₀ x
        exact walk_degree_eq_maxDegree_of_adj_maxDegree hwedge hpos w ⟨v₀, hadj₀, hu₀, hv₀⟩
      · right; right
        push Not at hE'
        let U : Set V := {v | G.degree v = G.maxDegree}
        let W : Set V := {v | G.degree v ≠ G.maxDegree}
        have huniv : U ∪ W = Set.univ := by
          ext v
          simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true, U, W]
          exact em _
        have hdisj : Disjoint U W :=
          Set.disjoint_left.mpr fun v hvU hvW ↦ hvW hvU
        obtain ⟨u₀, hu₀⟩ := G.exists_maximal_degree_vertex
        have hgood : ∀ x : V,
            G.degree x = G.maxDegree ∨
              (G.degree x ≠ G.maxDegree ∧ ∃ u, G.degree u = G.maxDegree ∧ G.Adj x u) := by
          intro x
          obtain ⟨w⟩ := hc u₀ x
          exact walk_bipartite_good hwedge hpos hE' w (Or.inl hu₀.symm)
        have hbip : G.IsBipartiteWith U W := by
          refine ⟨hdisj, fun x y hxy ↦ ?_⟩
          by_cases hx : x ∈ U
          · left
            exact ⟨hx, hE' x y hxy hx⟩
          · right
            refine ⟨hx, ?_⟩
            rcases hgood x with hxM | ⟨_, u, huM, hxu⟩
            · exact False.elim (hx hxM)
            · rcases hwedge hxu hxy with huy | hquad
              · exact huy.symm.trans huM
              · exfalso
                have hxpos : (0 : ℝ) < (G.degree x : ℝ) := Nat.cast_pos.mpr (hpos x)
                have hypos : (0 : ℝ) < (G.degree y : ℝ) := Nat.cast_pos.mpr (hpos y)
                have hxM : (G.degree x : ℝ) ≤ (G.maxDegree : ℝ) :=
                  Nat.cast_le.mpr (G.degree_le_maxDegree x)
                have huR : (G.degree u : ℝ) = (G.maxDegree : ℝ) := congrArg Nat.cast huM
                rw [huR] at hquad
                nlinarith
        obtain ⟨z, hz⟩ := exists_ne u₀
        obtain ⟨wu₀⟩ := hc u₀ z
        have hw₀ : ∃ w₀ : V, G.Adj u₀ w₀ := by
          cases wu₀ with
          | nil => exact absurd rfl hz
          | cons hadj _ => exact ⟨_, hadj⟩
        obtain ⟨w₀, hw₀_adj⟩ := hw₀
        have hw₀W : w₀ ∈ W := hE' u₀ w₀ hw₀_adj hu₀.symm
        have hmin_lt_max : G.minDegree < G.maxDegree :=
          lt_of_le_of_lt (G.minDegree_le_degree w₀)
            (lt_of_le_of_ne (G.degree_le_maxDegree w₀) hw₀W)
        obtain ⟨vmin, hvmin⟩ := G.exists_minimal_degree_vertex
        have hvminW : vmin ∈ W := by
          change G.degree vmin ≠ G.maxDegree
          rw [← hvmin]
          exact hmin_lt_max.ne
        refine ⟨hc, U, W, huniv, hbip, fun u hu ↦ hu, fun w hw ↦ ?_⟩
        obtain ⟨ww⟩ := hc vmin w
        exact walk_mem_W_hasGamma3Deg hwedge hpos hbip ww hvminW hw
          (Or.inl (congrArg Nat.cast hvmin.symm))
  · rintro (hreg | hsr | hg3)
    · rcases hreg with ⟨d, hd⟩
      intro e₁ he₁ e₂ he₂
      rw [IsRegularOfDegree.edgeDegRatio_eq hd he₁, IsRegularOfDegree.edgeDegRatio_eq hd he₂]
    · rcases hsr with ⟨r, s, hrs⟩
      intro e₁ he₁ e₂ he₂
      rw [IsSemiregularBipartite.edgeDegRatio_eq hrs he₁,
        IsSemiregularBipartite.edgeDegRatio_eq hrs he₂]
    · intro e₁ he₁ e₂ he₂
      rw [hg3.edgeDegRatio_eq he₁, hg3.edgeDegRatio_eq he₂]

end EdgeDegRatioClassification

/-! ### 4. Bounds Relating `ISDD`, `M_1`, and `F` -/

section ZagrebForgottenBounds

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Strict positivity of the forgotten topological index $F(G)$ on graphs with at least one edge.
-/
theorem forgottenIndex_pos (hne : G.edgeFinset.Nonempty) : 0 < G.forgottenIndex := by
  rw [forgottenIndex_def]
  refine G.edgeDegreeSum_pos _ hne fun u v h ↦ ?_
  obtain ⟨hu, hv⟩ := adj_degree_pos_nat h
  have huR : (0 : ℝ) < (G.degree u : ℝ) := Nat.cast_pos.mpr hu
  have hvR : (0 : ℝ) < (G.degree v : ℝ) := Nat.cast_pos.mpr hv
  positivity

variable (G) in
private def degSumEdgeWeight : Sym2 V → ℝ :=
  Sym2.lift ⟨fun u v ↦ (G.degree u : ℝ) + (G.degree v : ℝ), fun _ _ ↦ add_comm _ _⟩

variable (G) in
private lemma zagreb_forgotten_am_hm_identities :
    (∀ e ∈ G.edgeFinset, 0 < degSumEdgeWeight G e) ∧
    (∑ e ∈ G.edgeFinset, degSumEdgeWeight G e = G.firstZagrebIndex) ∧
    (∑ e ∈ G.edgeFinset, degSumEdgeWeight G e / edgeDegRatio G e = G.forgottenIndex) ∧
    (∑ e ∈ G.edgeFinset, degSumEdgeWeight G e * edgeDegRatio G e =
      (#G.edgeFinset : ℝ) + 2 * G.inverseSymmetricDivisionDegIndex) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e he
    induction e using Sym2.ind with | _ u v =>
      obtain ⟨hu, hv⟩ := adj_degree_pos_nat (G.mem_edgeFinset.mp he)
      have huR : (0 : ℝ) < (G.degree u : ℝ) := Nat.cast_pos.mpr hu
      have hvR : (0 : ℝ) < (G.degree v : ℝ) := Nat.cast_pos.mpr hv
      simp only [degSumEdgeWeight, Sym2.lift_mk]
      positivity
  · rw [firstZagrebIndex_def, edgeDegreeSum_def, edgeWeightSum_def]
    rfl
  · rw [forgottenIndex_def, edgeDegreeSum_def, edgeWeightSum_def]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    induction e using Sym2.ind with | _ u v =>
      obtain ⟨hu, hv⟩ := adj_degree_pos_nat (G.mem_edgeFinset.mp he)
      have huR : (0 : ℝ) < (G.degree u : ℝ) := Nat.cast_pos.mpr hu
      have hvR : (0 : ℝ) < (G.degree v : ℝ) := Nat.cast_pos.mpr hv
      have hsum : (G.degree u : ℝ) + (G.degree v : ℝ) ≠ 0 := by positivity
      have hsq : (G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2 ≠ 0 := by positivity
      simp only [degSumEdgeWeight, Sym2.lift_mk, edgeDegRatio_mk, degSumDivSqSumWeight_def]
      field_simp [hsum, hsq]
  · have hpt : ∀ e ∈ G.edgeFinset, degSumEdgeWeight G e * edgeDegRatio G e =
        1 + 2 * Sym2.lift ⟨fun u v ↦ isddWeight (G.degree u : ℝ) (G.degree v : ℝ),
          fun _ _ ↦ isddWeight_comm _ _⟩ e := by
      intro e he
      induction e using Sym2.ind with | _ u v =>
        obtain ⟨hu, hv⟩ := adj_degree_pos_nat (G.mem_edgeFinset.mp he)
        have huR : (0 : ℝ) < (G.degree u : ℝ) := Nat.cast_pos.mpr hu
        have hvR : (0 : ℝ) < (G.degree v : ℝ) := Nat.cast_pos.mpr hv
        have hsq : (G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2 ≠ 0 := by positivity
        simp only [degSumEdgeWeight, Sym2.lift_mk, edgeDegRatio_mk, degSumDivSqSumWeight_def,
          isddWeight_def]
        field_simp [hsq]
        ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
      ← Finset.mul_sum, inverseSymmetricDivisionDegIndex_def, edgeDegreeSum_def, edgeWeightSum_def]

/-- Lower bound relating $ISDD(G)$ to the first Zagreb index $M_1(G)$ and the forgotten
topological index $F(G)$ on any graph with at least one edge:
$\frac{M_1(G)^2}{2 F(G)} - \frac{|E(G)|}{2} \le ISDD(G)$. -/
theorem firstZagrebIndex_sq_div_two_forgottenIndex_sub_le_inverseSymmetricDivisionDegIndex
    (hne : G.edgeFinset.Nonempty) :
    G.firstZagrebIndex ^ 2 / (2 * G.forgottenIndex) - (#G.edgeFinset : ℝ) / 2 ≤
      G.inverseSymmetricDivisionDegIndex := by
  obtain ⟨hω, hsum_ω, hsum_div, hsum_mul⟩ := zagreb_forgotten_am_hm_identities G
  have hω₀ : ∀ e ∈ G.edgeFinset, 0 ≤ degSumEdgeWeight G e := fun e he ↦ (hω e he).le
  have hM1_pos : 0 < G.firstZagrebIndex := by
    rw [← hsum_ω]
    exact Finset.sum_pos hω hne
  have hF_pos : 0 < G.forgottenIndex := forgottenIndex_pos hne
  have hamhm := Real.weightedHarmonicMean_le_weightedArithmeticMean hω₀ (hsum_ω ▸ hM1_pos)
    (fun _ he ↦ edgeDegRatio_pos G he)
  rw [hsum_ω, hsum_div, hsum_mul, div_le_div_iff₀ hF_pos hM1_pos] at hamhm
  rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
  nlinarith

/-- Sharp equality characterization for the $ISDD$–$M_1$–$F$ bound on any graph with at least one
edge: equality holds if and only if `edgeDegRatio G` is constant across all edges. -/
theorem inverseSymmetricDivisionDegIndex_eq_zagreb_forgotten_bound_iff_edgeDegRatio_const
    (hne : G.edgeFinset.Nonempty) :
    G.inverseSymmetricDivisionDegIndex =
        G.firstZagrebIndex ^ 2 / (2 * G.forgottenIndex) - (#G.edgeFinset : ℝ) / 2 ↔
      ∀ e₁ ∈ G.edgeFinset, ∀ e₂ ∈ G.edgeFinset, edgeDegRatio G e₁ = edgeDegRatio G e₂ := by
  obtain ⟨hω, hsum_ω, hsum_div, hsum_mul⟩ := zagreb_forgotten_am_hm_identities G
  have hM1_pos : 0 < G.firstZagrebIndex := by
    rw [← hsum_ω]
    exact Finset.sum_pos hω hne
  have hF_pos : 0 < G.forgottenIndex := forgottenIndex_pos hne
  have hamhm := Real.weightedHarmonicMean_eq_weightedArithmeticMean_iff_of_pos hne hω
    (fun _ he ↦ edgeDegRatio_pos G he)
  rw [hsum_ω, hsum_div, hsum_mul, div_eq_div_iff hF_pos.ne' hM1_pos.ne'] at hamhm
  rw [eq_comm, sub_eq_iff_eq_add, div_eq_iff (by positivity)]
  have hcross :
      G.firstZagrebIndex ^ 2 =
          (G.inverseSymmetricDivisionDegIndex + (#G.edgeFinset : ℝ) / 2) *
            (2 * G.forgottenIndex) ↔
        G.firstZagrebIndex * G.firstZagrebIndex =
          ((#G.edgeFinset : ℝ) + 2 * G.inverseSymmetricDivisionDegIndex) * G.forgottenIndex := by
    have hrhs :
        (G.inverseSymmetricDivisionDegIndex + (#G.edgeFinset : ℝ) / 2) * (2 * G.forgottenIndex) =
          ((#G.edgeFinset : ℝ) + 2 * G.inverseSymmetricDivisionDegIndex) * G.forgottenIndex := by
      ring
    rw [sq, hrhs]
  exact hcross.trans hamhm

/-- On a connected graph with at least one edge, equality in the $ISDD$–$M_1$–$F$ bound holds if
and only if $G$ is regular, semiregular bipartite, or belongs to $\Gamma_3$. -/
theorem Connected.inverseSymmetricDivisionDegIndex_eq_zagreb_forgotten_bound_iff
    (hc : G.Connected) (hne : G.edgeFinset.Nonempty) :
    G.inverseSymmetricDivisionDegIndex =
        G.firstZagrebIndex ^ 2 / (2 * G.forgottenIndex) - (#G.edgeFinset : ℝ) / 2 ↔
      G.IsRegular ∨ G.IsSemiregularBipartiteGraph ∨ IsInGammaThree G :=
  (inverseSymmetricDivisionDegIndex_eq_zagreb_forgotten_bound_iff_edgeDegRatio_const hne).trans
    (Connected.forall_edgeDegRatio_eq_iff hc)

end ZagrebForgottenBounds

/-! ### 5. Counterexample for the `M_1`–`F` Equality Characterization (`K_{3,6} ⊔ K_6`) -/

section Erratum2

/-- Disjoint union $K_{3,6} \sqcup K_6$ on `(Fin 3 ⊕ Fin 6) ⊕ Fin 6`, having constant edge degree
ratio `1 / 5` on every edge (`(6 + 3) / (6^2 + 3^2) = 1 / 5` and `(5 + 5) / (5^2 + 5^2) = 1 / 5`)
and minimum degree `3 > 0`. -/
def erratum2Counterexample : SimpleGraph ((Fin 3 ⊕ Fin 6) ⊕ Fin 6) where
  Adj u v := match u, v with
    | Sum.inl x, Sum.inl y => x.isLeft ∧ y.isRight ∨ x.isRight ∧ y.isLeft
    | Sum.inr a, Sum.inr b => a ≠ b
    | _, _ => False
  symm := ⟨fun {u v} huv ↦ by
    cases u with
    | inl x => cases v with
      | inl y => tauto
      | inr _ => exact False.elim huv
    | inr a => cases v with
      | inl _ => exact False.elim huv
      | inr b => exact huv.symm⟩
  loopless := ⟨fun u hu ↦ by
    cases u with
    | inl x => cases x <;> simp at hu
    | inr a => exact hu rfl⟩

/-- Decidable adjacency relation for `SimpleGraph.erratum2Counterexample`. -/
instance : DecidableRel erratum2Counterexample.Adj := fun u v ↦
  match u, v with
  | Sum.inl x, Sum.inl y =>
    decidable_of_iff (x.isLeft ∧ y.isRight ∨ x.isRight ∧ y.isLeft) Iff.rfl
  | Sum.inr a, Sum.inr b => decidable_of_iff (a ≠ b) Iff.rfl
  | Sum.inl _, Sum.inr _ => isFalse id
  | Sum.inr _, Sum.inl _ => isFalse id

private lemma erratum2Counterexample_degree_inl_inl (i : Fin 3) :
    erratum2Counterexample.degree (Sum.inl (Sum.inl i)) = 6 := by
  rw [← card_neighborSet_eq_degree]
  refine Fintype.card_congr
    { toFun := fun ⟨v, hv⟩ ↦ match v with
        | Sum.inl (Sum.inl _) =>
          False.elim (by simp [mem_neighborSet, erratum2Counterexample] at hv)
        | Sum.inl (Sum.inr j) => j
        | Sum.inr _ => False.elim (by simp [mem_neighborSet, erratum2Counterexample] at hv)
      invFun := fun j ↦ ⟨Sum.inl (Sum.inr j), by simp [mem_neighborSet, erratum2Counterexample]⟩
      left_inv := fun ⟨v, hv⟩ ↦ by
        rcases v with (⟨_⟩ | ⟨_⟩) | ⟨_⟩
        · simp [mem_neighborSet, erratum2Counterexample] at hv
        · rfl
        · simp [mem_neighborSet, erratum2Counterexample] at hv
      right_inv := fun _ ↦ rfl } |>.trans (Fintype.card_fin 6)

private lemma erratum2Counterexample_degree_inl_inr (j : Fin 6) :
    erratum2Counterexample.degree (Sum.inl (Sum.inr j)) = 3 := by
  rw [← card_neighborSet_eq_degree]
  refine Fintype.card_congr
    { toFun := fun ⟨v, hv⟩ ↦ match v with
        | Sum.inl (Sum.inl i) => i
        | Sum.inl (Sum.inr _) =>
          False.elim (by simp [mem_neighborSet, erratum2Counterexample] at hv)
        | Sum.inr _ => False.elim (by simp [mem_neighborSet, erratum2Counterexample] at hv)
      invFun := fun i ↦ ⟨Sum.inl (Sum.inl i), by simp [mem_neighborSet, erratum2Counterexample]⟩
      left_inv := fun ⟨v, hv⟩ ↦ by
        rcases v with (⟨_⟩ | ⟨_⟩) | ⟨_⟩
        · rfl
        · simp [mem_neighborSet, erratum2Counterexample] at hv
        · simp [mem_neighborSet, erratum2Counterexample] at hv
      right_inv := fun _ ↦ rfl } |>.trans (Fintype.card_fin 3)

private lemma erratum2Counterexample_degree_inr (a : Fin 6) :
    erratum2Counterexample.degree (Sum.inr a) = 5 := by
  rw [← card_neighborSet_eq_degree]
  have hcard : Fintype.card {b : Fin 6 // b ≠ a} = 5 := by
    have hsub := Fintype.card_subtype_compl (fun b : Fin 6 ↦ b = a)
    simp only [Fintype.card_fin, Fintype.card_unique] at hsub
    exact hsub
  refine Fintype.card_congr
    { toFun := fun ⟨v, hv⟩ ↦ match v with
        | Sum.inl _ => False.elim (by simp [mem_neighborSet, erratum2Counterexample] at hv)
        | Sum.inr b => ⟨b, fun hba ↦ by
            have hadj : a ≠ b := (mem_neighborSet _ _ _).mp hv
            exact hadj hba.symm⟩
      invFun := fun ⟨b, hba⟩ ↦
        ⟨Sum.inr b, (mem_neighborSet _ _ _).mpr hba.symm⟩
      left_inv := fun ⟨v, hv⟩ ↦ by
        cases v with
        | inl _ => simp [mem_neighborSet, erratum2Counterexample] at hv
        | inr _ => rfl
      right_inv := fun _ ↦ rfl } |>.trans hcard

/-- The counterexample graph $K_{3,6} \sqcup K_6$ has nonempty edge set (`m = 33`). -/
theorem erratum2Counterexample_nonempty : erratum2Counterexample.edgeFinset.Nonempty :=
  ⟨s(Sum.inr 0, Sum.inr 1),
    erratum2Counterexample.mem_edgeFinset.mpr (by simp [erratum2Counterexample])⟩

/-- Every vertex of $K_{3,6} \sqcup K_6$ has degree at least `3` ($\delta > 0$). -/
theorem erratum2Counterexample_minDegree_pos : 0 < erratum2Counterexample.minDegree := by
  refine lt_of_lt_of_le (by norm_num : 0 < 3)
    (erratum2Counterexample.le_minDegree_of_forall_le_degree 3 fun v ↦ ?_)
  rcases v with (⟨i⟩ | ⟨j⟩) | ⟨a⟩
  · rw [erratum2Counterexample_degree_inl_inl i]; norm_num
  · rw [erratum2Counterexample_degree_inl_inr j]
  · rw [erratum2Counterexample_degree_inr a]; norm_num

private lemma erratum2Counterexample_card_edges :
    #erratum2Counterexample.edgeFinset = 33 := by
  have h2 := erratum2Counterexample.sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at h2
  simp only [erratum2Counterexample_degree_inl_inl, erratum2Counterexample_degree_inl_inr,
    erratum2Counterexample_degree_inr, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at h2
  omega

private lemma erratum2Counterexample_zagreb_forgotten_eq :
    erratum2Counterexample.firstZagrebIndex = 312 ∧
      erratum2Counterexample.forgottenIndex = 1560 := by
  constructor
  · rw [erratum2Counterexample.firstZagrebIndex_eq_sum_degree_sq, Fintype.sum_sum_type,
      Fintype.sum_sum_type]
    simp only [erratum2Counterexample_degree_inl_inl, erratum2Counterexample_degree_inl_inr,
      erratum2Counterexample_degree_inr, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    norm_num
  · rw [erratum2Counterexample.forgottenIndex_eq_sum_degree_cube, Fintype.sum_sum_type,
      Fintype.sum_sum_type]
    simp only [erratum2Counterexample_degree_inl_inl, erratum2Counterexample_degree_inl_inr,
      erratum2Counterexample_degree_inr, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    norm_num

/-- Strict positivity of the forgotten index on `erratum2Counterexample` (`F = 1560 > 0`). -/
theorem erratum2Counterexample_forgottenIndex_pos :
    0 < erratum2Counterexample.forgottenIndex :=
  forgottenIndex_pos erratum2Counterexample_nonempty

private lemma erratum2Counterexample_edgeDegRatio_eq {e : Sym2 ((Fin 3 ⊕ Fin 6) ⊕ Fin 6)}
    (he : e ∈ erratum2Counterexample.edgeFinset) :
    edgeDegRatio erratum2Counterexample e = 1 / 5 := by
  induction e using Sym2.ind with | _ u v =>
    have hadj : erratum2Counterexample.Adj u v :=
      erratum2Counterexample.mem_edgeFinset.mp he
    rw [edgeDegRatio_mk, degSumDivSqSumWeight_def]
    rcases u with (⟨i⟩ | ⟨j⟩) | ⟨a⟩ <;> rcases v with (⟨i'⟩ | ⟨j'⟩) | ⟨b⟩
    · simp [erratum2Counterexample] at hadj
    · rw [erratum2Counterexample_degree_inl_inl, erratum2Counterexample_degree_inl_inr]; norm_num
    · simp [erratum2Counterexample] at hadj
    · rw [erratum2Counterexample_degree_inl_inr, erratum2Counterexample_degree_inl_inl]; norm_num
    · simp [erratum2Counterexample] at hadj
    · simp [erratum2Counterexample] at hadj
    · simp [erratum2Counterexample] at hadj
    · simp [erratum2Counterexample] at hadj
    · rw [erratum2Counterexample_degree_inr, erratum2Counterexample_degree_inr]; norm_num

/-- On `erratum2Counterexample` ($K_{3,6} \sqcup K_6$), exact equality holds in the $ISDD$–$M_1$–$F$
bound (both sides equal `147 / 10`). -/
theorem erratum2Counterexample_equality :
    erratum2Counterexample.inverseSymmetricDivisionDegIndex =
      erratum2Counterexample.firstZagrebIndex ^ 2 / (2 * erratum2Counterexample.forgottenIndex) -
        (#erratum2Counterexample.edgeFinset : ℝ) / 2 := by
  rw [inverseSymmetricDivisionDegIndex_eq_zagreb_forgotten_bound_iff_edgeDegRatio_const
    erratum2Counterexample_nonempty]
  intro e₁ he₁ e₂ he₂
  rw [erratum2Counterexample_edgeDegRatio_eq he₁, erratum2Counterexample_edgeDegRatio_eq he₂]

/-- Exact evaluation confirming
`erratum2Counterexample.inverseSymmetricDivisionDegIndex = 147 / 10`. -/
theorem erratum2Counterexample_isdd_eq :
    erratum2Counterexample.inverseSymmetricDivisionDegIndex = 147 / 10 := by
  obtain ⟨hm1, hf⟩ := erratum2Counterexample_zagreb_forgotten_eq
  have hm : (#erratum2Counterexample.edgeFinset : ℝ) = 33 := by
    exact_mod_cast erratum2Counterexample_card_edges
  rw [erratum2Counterexample_equality, hm1, hf, hm]
  norm_num

/-- The graph $K_{3,6} \sqcup K_6$ is neither regular, semiregular bipartite, nor in $\Gamma_3$.
-/
theorem erratum2Counterexample_not_extremal :
    ¬ erratum2Counterexample.IsRegular ∧
      ¬ erratum2Counterexample.IsSemiregularBipartiteGraph ∧
      ¬ IsInGammaThree erratum2Counterexample := by
  have hnot_reg : ¬ erratum2Counterexample.IsRegular := by
    rw [isRegular_iff]
    rintro ⟨d, hd⟩
    have h0 := hd (Sum.inl (Sum.inl 0))
    have h1 := hd (Sum.inr 0)
    rw [erratum2Counterexample_degree_inl_inl] at h0
    rw [erratum2Counterexample_degree_inr] at h1
    omega
  have hnot_bip : ¬ erratum2Counterexample.IsBipartite := by
    rintro ⟨c, hc⟩
    have h01 : c (Sum.inr 0) ≠ c (Sum.inr 1) :=
      hc (by simp [erratum2Counterexample])
    have h02 : c (Sum.inr 0) ≠ c (Sum.inr 2) :=
      hc (by simp [erratum2Counterexample])
    have h12 : c (Sum.inr 1) ≠ c (Sum.inr 2) :=
      hc (by simp [erratum2Counterexample])
    omega
  exact ⟨hnot_reg, fun hsr ↦ hnot_bip hsr.isBipartite, fun hg3 ↦ hnot_bip hg3.isBipartite⟩

end Erratum2

/-! ### 6. Concrete Positive Witnesses -/

section PositiveWitnesses

/-- The witness `gammaThreeWitness ∈ Γ₃` has constant edge degree ratio across all edges. -/
theorem forall_edgeDegRatio_eq_gammaThreeWitness :
    ∀ e₁ ∈ gammaThreeWitness.edgeFinset, ∀ e₂ ∈ gammaThreeWitness.edgeFinset,
      edgeDegRatio gammaThreeWitness e₁ = edgeDegRatio gammaThreeWitness e₂ := by
  have hc : gammaThreeWitness.Connected :=
    (isInGammaThree_iff gammaThreeWitness).mp isInGammaThree_gammaThreeWitness |>.1
  exact (Connected.forall_edgeDegRatio_eq_iff hc).mpr
    (Or.inr (Or.inr isInGammaThree_gammaThreeWitness))

/-- The witness `gammaThreeWitness ∈ Γ₃` attains equality in the $ISDD$–$M_1$–$F$ bound. -/
theorem inverseSymmetricDivisionDegIndex_eq_zagreb_forgotten_bound_gammaThreeWitness :
    gammaThreeWitness.inverseSymmetricDivisionDegIndex =
      gammaThreeWitness.firstZagrebIndex ^ 2 / (2 * gammaThreeWitness.forgottenIndex) -
        (#gammaThreeWitness.edgeFinset : ℝ) / 2 := by
  have hc : gammaThreeWitness.Connected :=
    (isInGammaThree_iff gammaThreeWitness).mp isInGammaThree_gammaThreeWitness |>.1
  have hne : gammaThreeWitness.edgeFinset.Nonempty := ⟨s(0, 6), by decide⟩
  exact (Connected.inverseSymmetricDivisionDegIndex_eq_zagreb_forgotten_bound_iff hc hne).mpr
    (Or.inr (Or.inr isInGammaThree_gammaThreeWitness))

/-- The path graph $P_3$ (`pathGraph 3`, semiregular bipartite) has constant edge degree ratio. -/
theorem forall_edgeDegRatio_eq_pathGraph_three :
    ∀ e₁ ∈ (pathGraph 3).edgeFinset, ∀ e₂ ∈ (pathGraph 3).edgeFinset,
      edgeDegRatio (pathGraph 3) e₁ = edgeDegRatio (pathGraph 3) e₂ :=
  (Connected.forall_edgeDegRatio_eq_iff (connected_pathGraph_add_one 2)).mpr
    (Or.inr (Or.inl isSemiregularBipartite_pathGraph_three.isSemiregularBipartiteGraph))

/-- The path graph $P_3$ attains equality in the $ISDD$–$M_1$–$F$ bound. -/
theorem inverseSymmetricDivisionDegIndex_eq_zagreb_forgotten_bound_pathGraph_three :
    (pathGraph 3).inverseSymmetricDivisionDegIndex =
      (pathGraph 3).firstZagrebIndex ^ 2 / (2 * (pathGraph 3).forgottenIndex) -
        (#(pathGraph 3).edgeFinset : ℝ) / 2 := by
  have hne : (pathGraph 3).edgeFinset.Nonempty := ⟨s(0, 1), by decide⟩
  have hcon : (pathGraph 3).Connected := connected_pathGraph_add_one 2
  exact (Connected.inverseSymmetricDivisionDegIndex_eq_zagreb_forgotten_bound_iff hcon hne).mpr
    (Or.inr (Or.inl isSemiregularBipartite_pathGraph_three.isSemiregularBipartiteGraph))

/-- The complete graph $K_3$ (`⊤ : SimpleGraph (Fin 3)`, regular) has constant edge degree ratio.
-/
theorem forall_edgeDegRatio_eq_top_fin_three :
    ∀ e₁ ∈ (⊤ : SimpleGraph (Fin 3)).edgeFinset, ∀ e₂ ∈ (⊤ : SimpleGraph (Fin 3)).edgeFinset,
      edgeDegRatio (⊤ : SimpleGraph (Fin 3)) e₁ = edgeDegRatio (⊤ : SimpleGraph (Fin 3)) e₂ :=
  (Connected.forall_edgeDegRatio_eq_iff connected_top).mpr (Or.inl isRegular_top)

/-- The complete graph $K_3$ attains equality in the $ISDD$–$M_1$–$F$ bound. -/
theorem inverseSymmetricDivisionDegIndex_eq_zagreb_forgotten_bound_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).inverseSymmetricDivisionDegIndex =
      (⊤ : SimpleGraph (Fin 3)).firstZagrebIndex ^ 2 /
          (2 * (⊤ : SimpleGraph (Fin 3)).forgottenIndex) -
        (#(⊤ : SimpleGraph (Fin 3)).edgeFinset : ℝ) / 2 := by
  have hne : (⊤ : SimpleGraph (Fin 3)).edgeFinset.Nonempty := ⟨s(0, 1), by decide⟩
  exact (Connected.inverseSymmetricDivisionDegIndex_eq_zagreb_forgotten_bound_iff
    connected_top hne).mpr (Or.inl isRegular_top)

/-- The complete graph $K_3$ attains equality in the $ISDD$–$GA$–$M_2$ bound. -/
theorem inverseSymmetricDivisionDegIndex_eq_ga_bound_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).inverseSymmetricDivisionDegIndex =
      ((⊤ : SimpleGraph (Fin 3)).maxDegree : ℝ) ^ 2 *
          (⊤ : SimpleGraph (Fin 3)).geometricArithmeticIndex ^ 2 /
        (4 * (#(⊤ : SimpleGraph (Fin 3)).edgeFinset : ℝ) *
            ((⊤ : SimpleGraph (Fin 3)).maxDegree : ℝ) ^ 2 -
          2 * (⊤ : SimpleGraph (Fin 3)).secondZagrebIndex) := by
  have hne : (⊤ : SimpleGraph (Fin 3)).edgeFinset.Nonempty := ⟨s(0, 1), by decide⟩
  exact (Connected.inverseSymmetricDivisionDegIndex_eq_ga_bound_iff_isRegular
    connected_top hne).mpr isRegular_top

end PositiveWitnesses

end Papers.arxiv_2408_05424
