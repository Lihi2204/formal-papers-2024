module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from:
   Christopher O'Neill, Vadim Ponomarenko, and Eric Ren,
   "Perspicacious $l_p$ norm parameters", arXiv:2404.02310 (v1),
   https://arxiv.org/abs/2404.02310.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications / Changes: Formalized in Lean 4; mathematical statements and
   proofs translated and adapted; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2404_02310.EdgeCases

/-!
# Main Theorem and Closing Remarks on $t = 2$ and $\mathcal{T}$ (Section 7)

This module formalizes Theorem 1 (`\label{main}`) and Remark 1 (`paper.tex:L460-L470`) of
`arXiv:2404.02310v1`:

1. **Theorem 1 (`\label{main}`, `paper.tex:L428-L430`)**: for every 2-generated numerical semigroup
   $S = \langle a_1, a_2 \rangle$, $\mathcal{P} \subseteq r_0^{-1}(\mathbb{Q})$, $\mathcal{P}$ is
   countable, and $\mathcal{P}$ is dense in some ray $(T, \infty)$, together with the intrinsic
   coordinate-free theorem for any numerical semigroup $S$ with `S.embeddingDimension = 2`.
2. **Remark 1 (`paper.tex:L460-L470`)**: exact computation
   $r_0(2) = \frac{a_2^2 - a_1^2}{a_2^2 + a_1^2} \in \mathbb{Q}$ and $|\mu_2'(r_0(2))| =
   \frac{1}{a_2}$, showing $2 \notin \mathcal{T}$ while $2 \in r_0^{-1}(\mathbb{Q})$, plus the
   exact characterization $\mathcal{T} = r_0^{-1}(\mathbb{Q}) \cap (2, \infty)$.

## Source correspondence

- Theorem 1 (`\label{main}`, `paper.tex:L428-L430`): `theorem_1_main`,
  `theorem_1_main_embeddingDimension_two`.
- Remark 1 (`paper.tex:L460-L470`): `remark_1_r0Real_two`, `remark_1_abs_slopeParam_two`,
  `remark_1_two_notMem_edgeCaseSet`, `remark_1_edgeCaseSet_eq`.
-/

@[expose] public section

namespace Papers.arxiv_2404_02310

open scoped ENNReal NNReal
open Filter Set Topology

/-! ### 1. Theorem 1 (`\label{main}`, `paper.tex:L428-L430`) -/

/-- Every parameter $t \in (1, \infty)$ with $r_0(t)$ irrational is dull (`paper.tex:L433`). -/
theorem isDull_of_irrational_r0Real {a₁ a₂ : ℕ} (ha₁ : 1 < a₁) (ha : a₁ < a₂)
    (hcop : a₁.Coprime a₂) {t : ℝ} (ht : 1 < t) (hirr : Irrational (r0Real a₁ a₂ t)) :
    IsDull a₁ a₂ t := by
  refine ⟨ht, fun d hd ↦ ?_⟩
  by_cases hle : d ≤ |(a₁ : ℝ) * (a₂ : ℝ) * slopeParam a₁ a₂ t|
  · exact proposition_1_denselow ha₁ ha hcop ht hirr ⟨hd.1, hle⟩
  · push Not at hle
    exact proposition_2_densehigh ha₁ ha hcop ht ⟨hle.le, hd.2⟩

/-- **Theorem 1** (`\label{main}`, `paper.tex:L428-L430`): for every numerical semigroup
$S = \langle a_1, a_2 \rangle$ ($1 < a_1 < a_2$, $\gcd(a_1, a_2) = 1$),
$\mathcal{P} \subseteq r_0^{-1}(\mathbb{Q})$, $\mathcal{P}$ is countable, and $\mathcal{P}$ is
dense in some ray $(T, \infty)$. -/
theorem theorem_1_main {a₁ a₂ : ℕ} (ha₁ : 1 < a₁) (ha : a₁ < a₂) (hcop : a₁.Coprime a₂) :
    perspicaciousSet a₁ a₂ ⊆ r0RatPreimage a₁ a₂ ∧
      (perspicaciousSet a₁ a₂).Countable ∧
      ∃ T : ℝ, 1 < T ∧ Ioi T ⊆ closure (perspicaciousSet a₁ a₂ ∩ Ioi T) := by
  have ha₁_pos : 0 < a₁ := lt_trans zero_lt_one ha₁
  have hsub : perspicaciousSet a₁ a₂ ⊆ r0RatPreimage a₁ a₂ := by
    intro t ht_persp
    refine ⟨ht_persp.1.le, ?_⟩
    by_contra hnot_rat
    have hirr : Irrational (r0Real a₁ a₂ t) := hnot_rat
    have hdull := isDull_of_irrational_r0Real ha₁ ha hcop ht_persp.1 hirr
    exact ((isPerspicacious_iff_not_isDull ht_persp.1).mp ht_persp) hdull
  have hcount : (perspicaciousSet a₁ a₂).Countable :=
    Set.Countable.mono hsub (countable_r0RatPreimage_and_edgeCaseSet ha₁_pos ha).2.1
  obtain ⟨T, hT_gt1, _, hdense_T⟩ := proposition_4_bigTprop ha₁_pos ha
  have hsub_edge : edgeCaseSet a₁ a₂ ∩ Ioi T ⊆ perspicaciousSet a₁ a₂ ∩ Ioi T :=
    Set.inter_subset_inter_left _ (edgeCaseSet_subset_perspicaciousSet ha₁ ha hcop)
  exact ⟨hsub, hcount, T, hT_gt1, hdense_T.trans (closure_mono hsub_edge)⟩

/-- Coordinate-free intrinsic version of **Theorem 1** (`\label{main}`, `paper.tex:L428-L430`) on
any numerical semigroup $S \le \mathbb{N}$ of embedding dimension $2$: the set of parameters
$t \in (1, \infty)$ for which `tDeltaSet (ENNReal.ofReal t) S` fails to be dense in
$[0, \max(\mathrm{minimalGenerators}(S))]$ is countable and dense in some ray $(T, \infty)$. -/
theorem theorem_1_main_embeddingDimension_two {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (he : S.embeddingDimension = 2) :
    ∃ a₁ a₂ : ℕ, 1 < a₁ ∧ a₁ < a₂ ∧ a₁.Coprime a₂ ∧ S = twoGenSemigroup a₁ a₂ ∧
      {t : ℝ | 1 < t ∧ ¬ Icc (0 : ℝ) (a₂ : ℝ) ⊆ closure (tDeltaSet (ENNReal.ofReal t) S)}.Countable
      ∧ ∃ T : ℝ, 1 < T ∧
        Ioi T ⊆ closure ({t : ℝ | 1 < t ∧
          ¬ Icc (0 : ℝ) (a₂ : ℝ) ⊆ closure (tDeltaSet (ENNReal.ofReal t) S)} ∩ Ioi T) := by
  obtain ⟨a₁, a₂, ha₁, ha, hcop, rfl⟩ :=
    exists_unique_twoGenSemigroup_of_embeddingDimension_eq_two hS he
  obtain ⟨_, hcount, hT⟩ := theorem_1_main ha₁ ha hcop
  exact ⟨a₁, a₂, ha₁, ha, hcop, rfl, hcount, hT⟩

/-! ### 2. Remark 1 (`paper.tex:L460-L470`) -/

/-- **Remark 1** (`paper.tex:L463`): for all $0 < a_1 < a_2$,
$r_0(2) = \frac{a_2^2 - a_1^2}{a_2^2 + a_1^2}$. -/
theorem remark_1_r0Real_two {a₁ a₂ : ℕ} (ha₁ : 0 < a₁) (ha : a₁ < a₂) :
    r0Real a₁ a₂ 2 = ((a₂ : ℝ) ^ 2 - (a₁ : ℝ) ^ 2) / ((a₂ : ℝ) ^ 2 + (a₁ : ℝ) ^ 2) := by
  have ha₁_pos : (0 : ℝ) < a₁ := Nat.cast_pos.mpr ha₁
  have ha₂_pos : (0 : ℝ) < a₂ := Nat.cast_pos.mpr (lt_trans ha₁ ha)
  have ha_lt : (a₁ : ℝ) < a₂ := Nat.cast_lt.mpr ha
  let r : ℝ := ((a₂ : ℝ) ^ 2 - (a₁ : ℝ) ^ 2) / ((a₂ : ℝ) ^ 2 + (a₁ : ℝ) ^ 2)
  have hden_pos : 0 < (a₂ : ℝ) ^ 2 + (a₁ : ℝ) ^ 2 := by positivity
  have hr_ico : r ∈ Ico (0 : ℝ) 1 := by
    dsimp [r]
    refine ⟨div_nonneg (by nlinarith) hden_pos.le, ?_⟩
    rw [div_lt_one hden_pos]
    nlinarith
  refine eq_r0Real_of_muAt_eq ha₁ ha one_lt_two hr_ico ?_
  rw [muAt_ofReal_eq zero_lt_two (Ico_subset_Icc_self hr_ico)]
  rw [Real.rpow_two, Real.rpow_two]
  have hsq : (((1 - r) / (a₁ : ℝ)) ^ 2 + (r / (a₂ : ℝ)) ^ 2) = (1 / (a₂ : ℝ)) ^ 2 := by
    dsimp [r]
    field_simp [ha₁_pos.ne', ha₂_pos.ne', hden_pos.ne']
    ring
  rw [hsq, ← Real.rpow_two (1 / (a₂ : ℝ)), ← Real.rpow_mul (by positivity)]
  norm_num

/-- **Remark 1** (`paper.tex:L463`): for all $0 < a_1 < a_2$,
$P(2) = -\frac{1}{a_2}$ and $|\mu_2'(r_0(2))| = \frac{1}{a_2}$. -/
theorem remark_1_abs_slopeParam_two {a₁ a₂ : ℕ} (ha₁ : 0 < a₁) (ha : a₁ < a₂) :
    slopeParam a₁ a₂ 2 = -1 / (a₂ : ℝ) ∧ |slopeParam a₁ a₂ 2| = 1 / (a₂ : ℝ) := by
  have ha₂_pos : (0 : ℝ) < a₂ := Nat.cast_pos.mpr (lt_trans ha₁ ha)
  obtain ⟨hr0_rm, _⟩ := r0Real_mem_Ioo ha₁ ha one_lt_two
  obtain ⟨hrm_ioo, _, _, _⟩ := rMin_spec ha₁ ha one_lt_two
  have hr0_lt1 : r0Real a₁ a₂ 2 < 1 := lt_trans hr0_rm.2 hrm_ioo.2
  have h1_ne : 1 - r0Real a₁ a₂ 2 ≠ 0 := sub_ne_zero.mpr hr0_lt1.ne'
  have hval : slopeParam a₁ a₂ 2 = -1 / (a₂ : ℝ) := by
    rw [slopeParam_eq ha₁ ha one_lt_two]
    have hexp : (2 : ℝ) - 1 = 1 := by ring
    rw [hexp, Real.rpow_one, div_self h1_ne]
    ring
  refine ⟨hval, ?_⟩
  rw [hval, neg_div, abs_neg, abs_of_pos (by positivity)]

/-- **Remark 1** (`paper.tex:L463`): $2 \notin \mathcal{T}$, while $2 \in r_0^{-1}(\mathbb{Q})$. -/
theorem remark_1_two_notMem_edgeCaseSet {a₁ a₂ : ℕ} (ha₁ : 0 < a₁) (ha : a₁ < a₂) :
    (2 : ℝ) ∉ edgeCaseSet a₁ a₂ ∧ (2 : ℝ) ∈ r0RatPreimage a₁ a₂ := by
  refine ⟨?_, ⟨by norm_num, ?_⟩⟩
  · intro hmem
    have habs := (remark_1_abs_slopeParam_two ha₁ ha).2
    linarith [hmem.2.1]
  · rw [remark_1_r0Real_two ha₁ ha]
    refine ⟨((a₂ : ℚ) ^ 2 - (a₁ : ℚ) ^ 2) / ((a₂ : ℚ) ^ 2 + (a₁ : ℚ) ^ 2), ?_⟩
    push_cast
    rfl

/-- **Remark 1** (`paper.tex:L465`): exact characterization
$\mathcal{T} = r_0^{-1}(\mathbb{Q}) \cap (2, \infty)$. -/
theorem remark_1_edgeCaseSet_eq {a₁ a₂ : ℕ} (ha₁ : 0 < a₁) (ha : a₁ < a₂) :
    edgeCaseSet a₁ a₂ = r0RatPreimage a₁ a₂ ∩ Ioi 2 := by
  ext t
  simp only [mem_edgeCaseSet_iff, mem_r0RatPreimage_iff, Set.mem_inter_iff, mem_Ioi]
  constructor
  · rintro ⟨ht1, hP, hrat⟩
    exact ⟨⟨ht1.le, hrat⟩, (one_div_lt_abs_slopeParam_iff_two_lt ha₁ ha ht1).mp hP⟩
  · rintro ⟨⟨_, hrat⟩, ht2⟩
    have ht1 : 1 < t := lt_trans one_lt_two ht2
    exact ⟨ht1, (one_div_lt_abs_slopeParam_iff_two_lt ha₁ ha ht1).mpr ht2, hrat⟩

end Papers.arxiv_2404_02310
