module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zakaria Derbazi, "On a connection between
   total positivity and Bernoulli stopping problems", arXiv:2411.07103,
   https://arxiv.org/abs/2411.07103. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_07103.LastSuccessDefs
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Unimodality of Last-Success Probabilities and Lemma 4.2 Counterexample

This module formalizes Proposition 4.1 and the counterexample and
contiguous-interval repair for Lemma 4.2 in Section 4 of
Zakaria Derbazi, *"On a connection between total positivity and Bernoulli stopping problems"*
(`arXiv:2411.07103`), building on `Papers.arxiv_2411_07103.LastSuccessDefs`.

## Main declarations

- `Papers.arxiv_2411_07103.infSuccessProb_isQuasiUnimodalSeq`,
  `Papers.arxiv_2411_07103.prop_unimodal_sm`: unimodality and
  vanishing at infinity of $k \mapsto s_m(k)$ and $k \mapsto u_m(k; \ell)$.
- `Papers.arxiv_2411_07103.subsetSuccessProb`, `Papers.arxiv_2411_07103.subsetSuccessProb_def`,
  `Papers.arxiv_2411_07103.counterexample_lem_new`,
  `Papers.arxiv_2411_07103.lem_new_contiguous_repair`: strictly positive counterexample to
  Lemma 4.2 and the final Remark (`myopic_20251225.tex:633-635`), together
  with the contiguous-interval repair.
- `Papers.arxiv_2411_07103.lastSuccessRangeEvent`,
  `Papers.arxiv_2411_07103.lastSuccessRangeEvent_def`: event of observing between $\ell$ and $m$
  successes from a stopping rule $\tau$ onward.

## Source correspondence

- `myopic_20251225.tex:557-564`:
  `infSuccessProb_isQuasiUnimodalSeq`, `prop_unimodal_sm`.
- `myopic_20251225.tex:565-576`, `:633-635`:
  `subsetSuccessProb`, `counterexample_lem_new`, `lem_new_contiguous_repair`.
- `myopic_20251225.tex:580-614`: `lastSuccessRangeEvent`.

## Formalization Notes

- Lemma 4.2 (`\label{lem.new}`, `myopic_20251225.tex:565-572`)
  incorrectly asserts unimodality of $v(k; I) = \sum_{j \in I} s_j(k)$ for an arbitrary nonempty
  finite subset $I \subset \mathbb{N}_{\ge 1}$, and the final Remark
  (`myopic_20251225.tex:633-635`) correspondingly claims that the
  associated arbitrary-collection Bernoulli stopping problem is monotone. See
  `counterexample_lem_new` (strictly positive summable profile $p_k \in (0, 1)$ with $p_k = 9/10$
  for $1 \le k \le 5$ and $p_k = 10^{-k}$ for $k \ge 6$, $I = \{1, 3\}$, giving
  $v(4; I) < v(3; I)$, $v(4; I) < v(5; I)$, non-unimodality of $v(\cdot; I)$, and failure of
  monotonicity for $f_k = v(k + 1; \{0, 2\})$) and `lem_new_contiguous_repair`
  ($I = \{\ell, \dots, m\}$).
-/

namespace Papers.arxiv_2411_07103

public section

open Filter Finset MeasureTheory ProbabilityTheory Topology
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory

/-! ### Section 3: Unimodality of $s_m$ and $u_m(\cdot; \ell)$ and Lemma 4.2 counterexample -/

section UnimodalityAndErrata

private def prependZeroProb (p : ℕ → ℝ) (k : ℕ) : ℝ :=
  if k ≤ 1 then 0 else p (k - 1)

private lemma prependZeroProb_bounds {p : ℕ → ℝ} (hp : ∀ j ≥ 1, 0 ≤ p j ∧ p j < 1) (k : ℕ) :
    0 ≤ prependZeroProb p k ∧ prependZeroProb p k < 1 := by
  dsimp [prependZeroProb]
  split_ifs with hk
  · norm_num
  · exact hp (k - 1) (by omega)

private lemma prependZeroProb_summable {p : ℕ → ℝ} (hsum : Summable (fun j : ℕ ↦ p (j + 1))) :
    Summable (fun j : ℕ ↦ prependZeroProb p (j + 1)) := by
  rw [← summable_nat_add_iff 1]
  exact hsum.congr fun j ↦ by dsimp [prependZeroProb]

private lemma tailZeroProb_prependZeroProb {p : ℕ → ℝ} {k : ℕ} (hk : 1 ≤ k) :
    tailZeroProb (prependZeroProb p) (k + 1) = tailZeroProb p k := by
  rw [tailZeroProb_def, tailZeroProb_def]
  congr 1
  ext j
  dsimp [prependZeroProb]
  rw [ite_eq_right_iff.mpr (by omega)]
  congr 2
  omega

private lemma oddsRatio_prependZeroProb {p : ℕ → ℝ} {k : ℕ} (hk : 1 ≤ k) :
    oddsRatio (prependZeroProb p) (k + 1) = oddsRatio p k := by
  rw [oddsRatio_def, oddsRatio_def]
  dsimp [prependZeroProb]
  rw [ite_eq_right_iff.mpr (by omega)]

private lemma finOddsEsymm_prependZeroProb {p : ℕ → ℝ} (m : ℕ) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    finOddsEsymm (prependZeroProb p) m (k + 1) (n + 1) = finOddsEsymm p m k n := by
  rw [finOddsEsymm_def, finOddsEsymm_def]
  symm
  refine Finset.sum_bij (fun S _ ↦ S.image (fun i ↦ i + 1)) ?_ ?_ ?_ ?_
  · intro S hS
    rw [Finset.mem_powersetCard] at hS ⊢
    refine ⟨Finset.image_subset_iff.mpr fun i hi ↦ ?_, ?_⟩
    · have him := Finset.mem_Icc.mp (hS.1 hi)
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · rw [Finset.card_image_of_injective S (fun _ _ h ↦ by omega), hS.2]
  · intro S₁ _ S₂ _ h
    exact Finset.image_injective (fun _ _ h' ↦ by omega) h
  · intro T hT
    rw [Finset.mem_powersetCard] at hT
    refine ⟨T.image (fun i ↦ i - 1), Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
    · refine Finset.image_subset_iff.mpr fun i hi ↦ ?_
      have him := Finset.mem_Icc.mp (hT.1 hi)
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · rw [Finset.card_image_of_injOn, hT.2]
      intro a ha b hb h
      dsimp only at h
      have ham := Finset.mem_Icc.mp (hT.1 ha)
      have hbm := Finset.mem_Icc.mp (hT.1 hb)
      omega
    · ext x
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
        have ham := Finset.mem_Icc.mp (hT.1 ha)
        have hidx : a - 1 + 1 = a := by omega
        rwa [hidx]
      · intro hx
        have hxm := Finset.mem_Icc.mp (hT.1 hx)
        refine ⟨x - 1, ⟨x, hx, rfl⟩, by omega⟩
  · intro S hS
    rw [Finset.prod_image (fun _ _ _ _ h ↦ by omega)]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hik := (Finset.mem_Icc.mp ((Finset.mem_powersetCard.mp hS).1 hi)).1
    exact (oddsRatio_prependZeroProb (by omega)).symm

private lemma infOddsEsymm_prependZeroProb {p : ℕ → ℝ} (hp : ∀ j ≥ 1, 0 ≤ p j ∧ p j < 1)
    (hsum : Summable (fun j : ℕ ↦ p (j + 1))) (m : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    infOddsEsymm (prependZeroProb p) m (k + 1) = infOddsEsymm p m k := by
  have ht1 : Tendsto (fun n : ℕ ↦ finOddsEsymm (prependZeroProb p) m (k + 1) (n + 1)) atTop
      (𝓝 (infOddsEsymm (prependZeroProb p) m (k + 1))) :=
    (tendsto_finOddsEsymm (fun j _ ↦ prependZeroProb_bounds hp j)
      (prependZeroProb_summable hsum) m (by omega)).comp (tendsto_add_atTop_nat 1)
  have ht2 : Tendsto (fun n : ℕ ↦ finOddsEsymm p m k n) atTop (𝓝 (infOddsEsymm p m k)) :=
    tendsto_finOddsEsymm hp hsum m hk
  simp_rw [finOddsEsymm_prependZeroProb m hk] at ht1
  exact tendsto_nhds_unique ht1 ht2

private lemma infSuccessProb_prependZeroProb {p : ℕ → ℝ} (hp : ∀ j ≥ 1, 0 ≤ p j ∧ p j < 1)
    (hsum : Summable (fun j : ℕ ↦ p (j + 1))) (m : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    infSuccessProb (prependZeroProb p) m (k + 1) = infSuccessProb p m k := by
  rw [infSuccessProb_def, infSuccessProb_def,
    tailZeroProb_prependZeroProb hk, infOddsEsymm_prependZeroProb hp hsum m hk]

private noncomputable def shiftedSuccessStateFn (p : ℕ → ℝ) (m : ℕ) : WithTop ℕ → ℝ
  | some k => if 1 ≤ k then infSuccessProb p m (k + 1) else 0
  | none => 0

private lemma shiftedSuccessStateFn_nonneg {p : ℕ → ℝ} (hp : ∀ j ≥ 1, 0 ≤ p j ∧ p j < 1)
    (hsum : Summable (fun j : ℕ ↦ p (j + 1))) (j : WithTop ℕ) :
    0 ≤ shiftedSuccessStateFn p 0 j := by
  cases j with
  | top => simp [shiftedSuccessStateFn]
  | coe b =>
    dsimp [shiftedSuccessStateFn]
    split_ifs with hb
    · exact infSuccessProb_nonneg hp hsum 0 (by omega)
    · exact le_rfl

private lemma shiftedSuccessStateFn_le_one {p : ℕ → ℝ} (hp : ∀ j ≥ 1, 0 ≤ p j ∧ p j < 1)
    (hsum : Summable (fun j : ℕ ↦ p (j + 1))) (j : WithTop ℕ) :
    shiftedSuccessStateFn p 0 j ≤ 1 := by
  cases j with
  | top => simp [shiftedSuccessStateFn]
  | coe b =>
    dsimp [shiftedSuccessStateFn]
    split_ifs with hb
    · exact infSuccessProb_le_one hp hsum 0 (by omega)
    · exact zero_le_one

private lemma embeddedTransitionPow_top_coe (p : ℕ → ℝ) (n b : ℕ) :
    embeddedTransitionPow p n ⊤ (b : WithTop ℕ) = 0 := by
  induction n generalizing b with
  | zero => simp
  | succ m ihm =>
    rw [embeddedTransitionPow_succ]
    have hz' : ∀ x : WithTop ℕ,
        embeddedTransition p ⊤ x * embeddedTransitionPow p m x (b : WithTop ℕ) = 0 := by
      intro x
      cases x with
      | top => rw [ihm, mul_zero]
      | coe c => simp [embeddedTransition_top_coe]
    simp_rw [hz']
    exact tsum_zero

private lemma embeddedSeqApply_shiftedSuccessStateFn {p : ℕ → ℝ}
    (hp : ∀ j ≥ 1, 0 ≤ p j ∧ p j < 1) (hsum : Summable (fun j : ℕ ↦ p (j + 1)))
    (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    embeddedSeqApply p n (shiftedSuccessStateFn p 0) (k : WithTop ℕ) =
      infSuccessProb p n (k + 1) := by
  have hp_icc : ∀ j ≥ 1, 0 ≤ p j ∧ p j ≤ 1 := fun j hj ↦ ⟨(hp j hj).1, (hp j hj).2.le⟩
  induction n generalizing k with
  | zero =>
    rw [embeddedSeqApply_def]
    have hsingle : ∀ j : WithTop ℕ,
        embeddedTransitionPow p 0 (k : WithTop ℕ) j * shiftedSuccessStateFn p 0 j =
          if j = (k : WithTop ℕ) then infSuccessProb p 0 (k + 1) else 0 := by
      intro j
      rw [embeddedTransitionPow_zero]
      by_cases hjk : j = (k : WithTop ℕ)
      · subst hjk
        simp only [↓reduceIte, one_mul, shiftedSuccessStateFn]
        exact ite_eq_left_iff.mpr fun h ↦ absurd hk h
      · simp [hjk, Ne.symm hjk]
    simp_rw [hsingle, tsum_ite_eq]
  | succ n ih =>
    rw [embeddedSeqApply_def]
    let F : WithTop ℕ → WithTop ℕ → ℝ := fun r j ↦
      embeddedTransition p (k : WithTop ℕ) r * embeddedTransitionPow p n r j *
        shiftedSuccessStateFn p 0 j
    have hF_nn : ∀ r j : WithTop ℕ, 0 ≤ F r j := fun r j ↦
      mul_nonneg (mul_nonneg (embeddedTransition_nonneg hp_icc _ _)
        (embeddedTransitionPow_nonneg hp_icc n r j)) (shiftedSuccessStateFn_nonneg hp hsum j)
    have hF_summ_r : ∀ j : WithTop ℕ, Summable (fun r : WithTop ℕ ↦ F r j) := by
      intro j
      refine Summable.of_nonneg_of_le (fun r ↦ hF_nn r j) (fun r ↦ ?_)
        ((summable_embeddedTransition hp_icc (k : WithTop ℕ)).mul_right 1)
      dsimp [F]
      have h1 : embeddedTransitionPow p n r j ≤ 1 :=
        ((hasSum_embeddedTransitionPow hp_icc n r).summable.le_tsum j
          (fun _ _ ↦ embeddedTransitionPow_nonneg hp_icc n r _)).trans_eq
          (embeddedTransitionPow_stochastic hp_icc n r)
      have h2 : embeddedTransitionPow p n r j * shiftedSuccessStateFn p 0 j ≤ 1 := by
        nlinarith [embeddedTransitionPow_nonneg hp_icc n r j,
          shiftedSuccessStateFn_nonneg hp hsum j, shiftedSuccessStateFn_le_one hp hsum j]
      have h3 := mul_le_mul_of_nonneg_left h2 (embeddedTransition_nonneg hp_icc (k : WithTop ℕ) r)
      simpa [mul_assoc] using h3
    have h_inner_sum : ∀ r : WithTop ℕ, Summable (fun j : WithTop ℕ ↦ F r j) := by
      intro r
      have h_eq : (fun j : WithTop ℕ ↦ F r j) = fun j : WithTop ℕ ↦
          embeddedTransition p (k : WithTop ℕ) r *
            (embeddedTransitionPow p n r j * shiftedSuccessStateFn p 0 j) := by
        ext j; dsimp [F]; ring
      rw [h_eq]
      refine ((hasSum_embeddedTransitionPow hp_icc n r).summable.mul_right 1).of_nonneg_of_le
        (fun j ↦ mul_nonneg (embeddedTransitionPow_nonneg hp_icc n r j)
          (shiftedSuccessStateFn_nonneg hp hsum j))
        (fun j ↦ by
          simpa using mul_le_of_le_one_right (embeddedTransitionPow_nonneg hp_icc n r j)
            (shiftedSuccessStateFn_le_one hp hsum j))
        |>.mul_left _
    have h_outer : Summable (fun r : WithTop ℕ ↦ ∑' j : WithTop ℕ, F r j) := by
      refine (summable_embeddedTransition hp_icc (k : WithTop ℕ)).of_nonneg_of_le
        (fun r ↦ tsum_nonneg fun j ↦ hF_nn r j) (fun r ↦ ?_)
      have h_eq : (fun j : WithTop ℕ ↦ F r j) = fun j : WithTop ℕ ↦
          embeddedTransition p (k : WithTop ℕ) r *
            (embeddedTransitionPow p n r j * shiftedSuccessStateFn p 0 j) := by
        ext j; dsimp [F]; ring
      rw [h_eq, tsum_mul_left]
      refine mul_le_of_le_one_right (embeddedTransition_nonneg hp_icc _ _) ?_
      calc
        ∑' j : WithTop ℕ, embeddedTransitionPow p n r j * shiftedSuccessStateFn p 0 j
          ≤ ∑' j : WithTop ℕ, embeddedTransitionPow p n r j :=
            ((hasSum_embeddedTransitionPow hp_icc n r).summable.mul_right 1 |>.of_nonneg_of_le
              (fun j ↦ mul_nonneg (embeddedTransitionPow_nonneg hp_icc n r j)
                (shiftedSuccessStateFn_nonneg hp hsum j))
              (fun j ↦ by
                simpa using mul_le_of_le_one_right (embeddedTransitionPow_nonneg hp_icc n r j)
                  (shiftedSuccessStateFn_le_one hp hsum j))).tsum_le_tsum
              (fun j ↦ mul_le_of_le_one_right (embeddedTransitionPow_nonneg hp_icc n r j)
                (shiftedSuccessStateFn_le_one hp hsum j))
              (hasSum_embeddedTransitionPow hp_icc n r).summable
        _ = 1 := embeddedTransitionPow_stochastic hp_icc n r
    have hprod_summ : Summable (fun q : WithTop ℕ × WithTop ℕ ↦ F q.1 q.2) :=
      (summable_prod_of_nonneg fun q ↦ hF_nn q.1 q.2).mpr ⟨h_inner_sum, h_outer⟩
    have hswap_summ : Summable (fun q : WithTop ℕ × WithTop ℕ ↦ F q.2 q.1) :=
      (Equiv.prodComm (WithTop ℕ) (WithTop ℕ)).summable_iff.mpr hprod_summ
    have hrew : (fun j : WithTop ℕ ↦
        embeddedTransitionPow p (n + 1) (k : WithTop ℕ) j * shiftedSuccessStateFn p 0 j) =
        fun j : WithTop ℕ ↦ ∑' r : WithTop ℕ, F r j := by
      ext j
      rw [embeddedTransitionPow_succ, ← tsum_mul_right]
    rw [hrew, ← hswap_summ.tsum_comm' hF_summ_r h_inner_sum]
    have h_inner_eq : (fun r : WithTop ℕ ↦ ∑' j : WithTop ℕ, F r j) =
        fun r : WithTop ℕ ↦
          embeddedTransition p (k : WithTop ℕ) r *
            embeddedSeqApply p n (shiftedSuccessStateFn p 0) r := by
      ext r
      have h_eq : (fun j : WithTop ℕ ↦ F r j) = fun j : WithTop ℕ ↦
          embeddedTransition p (k : WithTop ℕ) r *
            (embeddedTransitionPow p n r j * shiftedSuccessStateFn p 0 j) := by
        ext j; dsimp [F]; ring
      rw [h_eq, tsum_mul_left, embeddedSeqApply_def]
    rw [h_inner_eq]
    have hg_summ : Summable (fun r : WithTop ℕ ↦
        embeddedTransition p (k : WithTop ℕ) r *
          embeddedSeqApply p n (shiftedSuccessStateFn p 0) r) := by
      rw [← h_inner_eq]
      exact h_outer
    let g : WithTop ℕ → ℝ := fun r ↦
      embeddedTransition p (k : WithTop ℕ) r * embeddedSeqApply p n (shiftedSuccessStateFn p 0) r
    have hg_top : g ⊤ = 0 := by
      dsimp [g]
      rw [embeddedSeqApply_def]
      have hz : ∀ j : WithTop ℕ,
          embeddedTransitionPow p n ⊤ j * shiftedSuccessStateFn p 0 j = 0 := by
        intro j
        cases j with
        | top => simp [shiftedSuccessStateFn]
        | coe b => simp [embeddedTransitionPow_top_coe]
      simp_rw [hz]
      rw [tsum_zero, mul_zero]
    have hnat : Summable (fun r : ℕ ↦ g (r : WithTop ℕ)) :=
      hg_summ.comp_injective (WithTop.coe_injective (α := ℕ))
    have hsplit : ∑' r : WithTop ℕ, g r = g ⊤ + ∑' r : ℕ, g (r : WithTop ℕ) := by
      let g' : WithTop ℕ → ℝ := fun x ↦ if x = ⊤ then 0 else g x
      have hsupp : ∀ x : WithTop ℕ, x ∉ Set.range ((↑) : ℕ → WithTop ℕ) → g' x = 0 := by
        intro x hx; cases x with | top => simp [g'] | coe r => exact absurd ⟨r, rfl⟩ hx
      have hcomp_eq : g' ∘ ((↑) : ℕ → WithTop ℕ) = fun r : ℕ ↦ g (r : WithTop ℕ) := by
        ext r; simp [g']
      have hg' : HasSum g' (∑' r : ℕ, g (r : WithTop ℕ)) :=
        ((WithTop.coe_injective (α := ℕ)).hasSum_iff hsupp).mp (hcomp_eq ▸ hnat.hasSum)
      exact ((hasSum_ite_eq (⊤ : WithTop ℕ) (g ⊤)).add hg').congr_fun
        (fun x ↦ by cases x <;> simp [g']) |>.tsum_eq
    have hshift_nat : ∑' r : ℕ, g (r : WithTop ℕ) =
        ∑' j : ℕ, g ((k + 1 + j : ℕ) : WithTop ℕ) := by
      have h1 := hnat.sum_add_tsum_nat_add (k + 1)
      have hzero_pref : ∑ r ∈ Finset.range (k + 1), g (r : WithTop ℕ) = 0 := by
        refine Finset.sum_eq_zero fun r hr ↦ ?_
        rw [Finset.mem_range] at hr
        dsimp [g]
        rw [embeddedTransition_coe_coe, ite_eq_right (by omega), zero_mul]
      rw [hzero_pref, zero_add] at h1
      rw [← h1]
      congr 1
      ext j
      congr 1
      congr 1
      omega
    change ∑' r : WithTop ℕ, g r = infSuccessProb p (n + 1) (k + 1)
    rw [hsplit, hg_top, zero_add, hshift_nat]
    have hterm_j : (fun j : ℕ ↦ g ((k + 1 + j : ℕ) : WithTop ℕ)) =
        fun j : ℕ ↦ embeddedTransition p (k : WithTop ℕ) ((k + 1 + j : ℕ) : WithTop ℕ) *
          infSuccessProb p n (k + 2 + j) := by
      ext j
      dsimp [g]
      rw [ih (by omega : 1 ≤ k + 1 + j)]
      congr 2
      omega
    rw [hterm_j]
    simpa only [Nat.add_sub_cancel] using
      embeddedTransition_infSuccessProb hp hsum (by omega : 1 ≤ n + 1) k

/-- Quasi-unimodality of $k \mapsto s_m(k)$ for every $m \ge 0$. -/
theorem infSuccessProb_isQuasiUnimodalSeq {p : ℕ → ℝ} (hp : ∀ j ≥ 1, 0 ≤ p j ∧ p j < 1)
    (hsum : Summable (fun j : ℕ ↦ p (j + 1))) (m : ℕ) :
    IsQuasiUnimodalSeq (infSuccessProb p m) := by
  let p' := prependZeroProb p
  have hp' : ∀ j ≥ 1, 0 ≤ p' j ∧ p' j < 1 := fun j _ ↦ prependZeroProb_bounds hp j
  have hsum' : Summable (fun j : ℕ ↦ p' (j + 1)) := prependZeroProb_summable hsum
  have hp'_icc : ∀ j ≥ 1, 0 ≤ p' j ∧ p' j ≤ 1 := fun j hj ↦ ⟨(hp' j hj).1, (hp' j hj).2.le⟩
  have hquasi_base : IsQuasiUnimodalSeq (fun k ↦ shiftedSuccessStateFn p' 0 (k : WithTop ℕ)) := by
    rw [isQuasiUnimodalSeq_iff_min_le]
    intro i j k hi1 hij hjk
    dsimp [shiftedSuccessStateFn]
    rw [ite_eq_left_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega),
      ite_eq_left_iff.mpr (by omega), infSuccessProb_zero, infSuccessProb_zero,
      infSuccessProb_zero]
    exact (min_le_left _ _).trans (tailZeroProb_mono hp' hsum' (by omega) (by omega))
  have hquasi_shift := embeddedSeqApply_preserves_quasiUnimodal hp'_icc m
    ⟨1, fun k hk ↦ by
      dsimp [shiftedSuccessStateFn]
      rw [ite_eq_left_iff.mpr (by omega),
        abs_of_nonneg (infSuccessProb_nonneg hp' hsum' 0 (by omega))]
      exact infSuccessProb_le_one hp' hsum' 0 (by omega)⟩
    (fun k ↦ shiftedSuccessStateFn_nonneg hp' hsum' ((k + 1 : ℕ) : WithTop ℕ))
    rfl hquasi_base
  rw [isQuasiUnimodalSeq_iff_min_le] at hquasi_shift ⊢
  intro i j k hi1 hij hjk
  have h := hquasi_shift i j k hi1 hij hjk
  rw [embeddedSeqApply_shiftedSuccessStateFn hp' hsum' m hi1,
    embeddedSeqApply_shiftedSuccessStateFn hp' hsum' m (by omega : 1 ≤ j),
    embeddedSeqApply_shiftedSuccessStateFn hp' hsum' m (by omega : 1 ≤ k),
    infSuccessProb_prependZeroProb hp hsum m hi1,
    infSuccessProb_prependZeroProb hp hsum m (by omega : 1 ≤ j),
    infSuccessProb_prependZeroProb hp hsum m (by omega : 1 ≤ k)] at h
  exact h

/-- **Unimodality of $s_m$ and $u_m(\cdot; \ell)$**: for $m \ge 1$,
$1 \le \ell \le m$, and $p_j \in [0, 1)$ with $\sum_{j \ge 1} p_j < \infty$, both $k \mapsto s_m(k)$
and $k \mapsto u_m(k; \ell)$ are unimodal sequences on $\mathbb{N}_{\ge 1}$ and vanish at
infinity. -/
theorem prop_unimodal_sm {p : ℕ → ℝ} (hp : ∀ j ≥ 1, 0 ≤ p j ∧ p j < 1)
    (hsum : Summable (fun j : ℕ ↦ p (j + 1))) {l m : ℕ} (hl : 1 ≤ l) (hlm : l ≤ m) :
    IsUnimodalSeq (infSuccessProb p m) ∧
      IsUnimodalSeq (fun k ↦ infRangeSuccessProb p m k l) ∧
      Tendsto (infSuccessProb p m) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ infRangeSuccessProb p m k l) atTop (𝓝 0) := by
  have hp0 : ∀ j ≥ 1, 0 ≤ p j ∧ p j < 1 := hp
  have hm1 : 1 ≤ m := hl.trans hlm
  have ht_sm : Tendsto (infSuccessProb p m) atTop (𝓝 0) := tendsto_infSuccessProb_succ hp0 hsum hm1
  have ht_um : Tendsto (fun k ↦ infRangeSuccessProb p m k l) atTop (𝓝 0) :=
    tendsto_infRangeSuccessProb_succ hp0 hsum hl
  have hsm_uni : IsUnimodalSeq (infSuccessProb p m) := by
    rw [lemma_sign_chg]
    refine ⟨infSuccessProb_isQuasiUnimodalSeq hp0 hsum m, lemma_sup
      (fun k hk ↦ infSuccessProb_nonneg hp0 hsum m hk)
      ⟨1, by rintro _ ⟨k, rfl⟩; exact infSuccessProb_le_one hp0 hsum m (by omega)⟩
      (ht_sm.comp (tendsto_add_atTop_nat 1))⟩
  have hum_uni : IsUnimodalSeq (fun k ↦ infRangeSuccessProb p m k l) := by
    let S := {j : ℕ | 1 ≤ j ∧ infOddsEsymm p m j ≤ infOddsEsymm p (l - 1) j}
    have hS_ne : S.Nonempty := exists_infOddsEsymm_le hp0 hsum hl hlm
    let jStar := sInf S
    have hjStar_mem : jStar ∈ S := Nat.sInf_mem hS_ne
    have hjStar1 : 1 ≤ jStar := hjStar_mem.1
    let kStar := max 1 (jStar - 1)
    have hkStar1 : 1 ≤ kStar := le_max_left 1 (jStar - 1)
    have hge_imp : ∀ j ≥ jStar, infOddsEsymm p m j ≤ infOddsEsymm p (l - 1) j := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base => exact hjStar_mem.2
      | succ r hr ih => exact infOddsEsymm_le_imp_succ hp0 hsum hl hlm (hjStar1.trans hr) ih
    have hlt_imp : ∀ j : ℕ, 1 ≤ j → j < jStar →
        infOddsEsymm p (l - 1) j < infOddsEsymm p m j := by
      intro j hj1 hjj
      by_contra hle
      push Not at hle
      exact not_lt_of_ge (Nat.sInf_le (⟨hj1, hle⟩ : j ∈ S)) hjj
    rw [isUnimodalSeq_def]
    refine ⟨kStar, kStar, hkStar1, le_rfl, ?_, ?_, ?_⟩
    · intro i j hi1 hij hjk
      induction j, hij using Nat.le_induction with
      | base => exact le_rfl
      | succ r hir ih =>
        have hr1 : 1 ≤ r := hi1.trans hir
        have hr_lt : r + 1 < jStar := by
          dsimp [kStar] at hjk
          omega
        have hstep := infRangeSuccessProb_step hp0 hsum hl hlm hr1
        have hdiff : 0 ≤ infOddsEsymm p m (r + 1) - infOddsEsymm p (l - 1) (r + 1) :=
          sub_nonneg.mpr (hlt_imp (r + 1) (by omega) hr_lt).le
        have hprod : 0 ≤ p r * tailZeroProb p (r + 1) *
            (infOddsEsymm p m (r + 1) - infOddsEsymm p (l - 1) (r + 1)) :=
          mul_nonneg (mul_nonneg (hp0 r hr1).1 (tailZeroProb_pos hp0 hsum (by omega)).le) hdiff
        linarith [ih (by omega)]
    · intro i j h1 hij h2
      have : i = j := by omega
      subst this
      rfl
    · intro i j hki hij
      induction j, hij using Nat.le_induction with
      | base => exact le_rfl
      | succ r hir ih =>
        have hr1 : 1 ≤ r := hkStar1.trans (hki.trans hir)
        have hr_ge : jStar ≤ r + 1 := by
          dsimp [kStar] at hki
          omega
        have hstep := infRangeSuccessProb_step hp0 hsum hl hlm hr1
        have hdiff : infOddsEsymm p m (r + 1) - infOddsEsymm p (l - 1) (r + 1) ≤ 0 :=
          sub_nonpos.mpr (hge_imp (r + 1) hr_ge)
        have hprod : p r * tailZeroProb p (r + 1) *
            (infOddsEsymm p m (r + 1) - infOddsEsymm p (l - 1) (r + 1)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos
            (mul_nonneg (hp0 r hr1).1 (tailZeroProb_pos hp0 hsum (by omega)).le) hdiff
        linarith
  exact ⟨hsm_uni, hum_uni, ht_sm, ht_um⟩

/-- Subset success probability $v(k; I) = \sum_{j \in I} s_j(k)$. -/
noncomputable def subsetSuccessProb (p : ℕ → ℝ) (I : Finset ℕ) (k : ℕ) : ℝ :=
  ∑ j ∈ I, infSuccessProb p j k

/-- Definitional unfolding of `subsetSuccessProb`. -/
theorem subsetSuccessProb_def (p : ℕ → ℝ) (I : Finset ℕ) (k : ℕ) :
    subsetSuccessProb p I k = ∑ j ∈ I, infSuccessProb p j k := by
  unfold subsetSuccessProb
  rfl

private lemma one_sub_sum_le_prod {a : ℕ → ℝ} (ha0 : ∀ j, 0 ≤ a j) (ha1 : ∀ j, a j ≤ 1) (N : ℕ) :
    1 - ∑ j ∈ Finset.range N, a j ≤ ∏ j ∈ Finset.range N, (1 - a j) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have haN0 : 0 ≤ a N := ha0 N
    have haN1 : 0 ≤ 1 - a N := sub_nonneg.mpr (ha1 N)
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.range N, a j := Finset.sum_nonneg fun j _ ↦ ha0 j
    nlinarith

private lemma one_sub_tsum_le_tailZeroProb {p : ℕ → ℝ} (hp : ∀ j ≥ 1, 0 ≤ p j ∧ p j < 1)
    (hsum : Summable (fun j : ℕ ↦ p (j + 1))) {k : ℕ} (hk : 1 ≤ k) :
    1 - ∑' j : ℕ, p (k + j) ≤ tailZeroProb p k := by
  have hmult := (multipliable_and_pos_tailZeroProb hp hsum hk).1
  have hsumk : Summable (fun j : ℕ ↦ p (k + j)) :=
    ((summable_nat_add_iff (k - 1)).mpr hsum).congr fun j ↦ by congr 1; omega
  have ht1 : Tendsto (fun N : ℕ ↦ 1 - ∑ j ∈ Finset.range N, p (k + j)) atTop
      (𝓝 (1 - ∑' j : ℕ, p (k + j))) :=
    tendsto_const_nhds.sub hsumk.hasSum.tendsto_sum_nat
  rw [tailZeroProb_def]
  have ht2 : Tendsto (fun N : ℕ ↦ ∏ j ∈ Finset.range N, (1 - p (k + j))) atTop
      (𝓝 (∏' j : ℕ, (1 - p (k + j)))) :=
    hmult.hasProd.tendsto_prod_nat
  exact le_of_tendsto_of_tendsto' ht1 ht2 fun N ↦
    one_sub_sum_le_prod (fun j ↦ (hp (k + j) (by omega)).1)
      (fun j ↦ (hp (k + j) (by omega)).2.le) N

/-- Counterexample showing that $v(k; I) = \sum_{j \in I} s_j(k)$ need not be unimodal for an
arbitrary nonempty finite subset $I \subset \mathbb{N}_{\ge 1}$ even under a strictly positive
summable profile $p_k \in (0, 1)$, and that the associated Bernoulli stopping problem with reward
$f_k = v(k + 1; \{0, 2\})$ and continuation payoff $g_k = v(k + 1; \{1, 3\})$ need not be
monotone. -/
theorem counterexample_lem_new :
    let p : ℕ → ℝ := fun k ↦
      if k = 0 then 0 else if k ≤ 5 then (9 : ℝ) / 10 else ((1 / 10 : ℝ)) ^ k
    let I : Finset ℕ := {1, 3}
    let f : ℕ → ℝ := fun k ↦ subsetSuccessProb p {0, 2} (k + 1)
    (∀ k ≥ 1, 0 < p k ∧ p k < 1) ∧
      Summable (fun k : ℕ ↦ p (k + 1)) ∧
      subsetSuccessProb p I 4 < subsetSuccessProb p I 3 ∧
      subsetSuccessProb p I 4 < subsetSuccessProb p I 5 ∧
      ¬ IsUnimodalSeq (subsetSuccessProb p I) ∧
      ¬ IsMonotoneBernoulliProblem f (continuationPayoff p f) := by
  intro p I f
  have hp_pos : ∀ k ≥ 1, 0 < p k ∧ p k < 1 := by
    intro k hk
    dsimp [p]
    rw [ite_eq_right_iff.mpr (by intro; omega)]
    split_ifs with hk5
    · norm_num
    · exact ⟨pow_pos (by norm_num) k, pow_lt_one₀ (by norm_num) (by norm_num) (by omega)⟩
  have hp : ∀ k ≥ 1, 0 ≤ p k ∧ p k < 1 := fun k hk ↦ ⟨(hp_pos k hk).1.le, (hp_pos k hk).2⟩
  have hp_icc : ∀ k ≥ 1, 0 ≤ p k ∧ p k ≤ 1 := fun k hk ↦ ⟨(hp_pos k hk).1.le, (hp_pos k hk).2.le⟩
  have hp_le5 : ∀ k : ℕ, 1 ≤ k → k ≤ 5 → p k = 9 / 10 := fun k hk1 hk5 ↦ by
    dsimp [p]; rw [ite_eq_right_iff.mpr (by intro; omega), ite_eq_left_iff.mpr (by intro; omega)]
  have hr_le5 : ∀ k : ℕ, 1 ≤ k → k ≤ 5 → oddsRatio p k = 9 := fun k hk1 hk5 ↦ by
    rw [oddsRatio_def, hp_le5 k hk1 hk5]; norm_num
  have hp_ge6 : ∀ j : ℕ, p (6 + j) = (1 / 10 : ℝ) ^ 6 * (1 / 10 : ℝ) ^ j := fun j ↦ by
    dsimp [p]
    rw [ite_eq_right_iff.mpr (by intro; omega), ite_eq_right_iff.mpr (by intro; omega), pow_add]
  have hgeom_sum : Summable (fun j : ℕ ↦ (1 / 10 : ℝ) ^ j) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hsum_p6 : Summable (fun j : ℕ ↦ p (6 + j)) := by
    simp_rw [hp_ge6]; exact hgeom_sum.mul_left ((1 / 10 : ℝ) ^ 6)
  have hsum : Summable (fun k : ℕ ↦ p (k + 1)) := by
    rw [← summable_nat_add_iff 5]
    exact hsum_p6.congr fun j ↦ by congr 1; omega
  have htsum_p6 : ∑' j : ℕ, p (6 + j) = 1 / 900000 := by
    simp_rw [hp_ge6]
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  have htz6_le : tailZeroProb p 6 ≤ 1 := tailZeroProb_le_one hp hsum (by omega)
  have htz6_pos : 0 < tailZeroProb p 6 := tailZeroProb_pos hp hsum (by omega)
  have htz6_ge : (99999 : ℝ) / 100000 ≤ tailZeroProb p 6 := by
    have h1 := one_sub_tsum_le_tailZeroProb hp hsum (by omega : 1 ≤ 6)
    rw [htsum_p6] at h1
    linarith
  have hr_sum6 : Summable (fun j : ℕ ↦ oddsRatio p (6 + j)) :=
    ((summable_nat_add_iff 5).mpr (summable_oddsRatio hp hsum)).congr fun j ↦ by congr 1; omega
  have hr_le6 : ∀ j : ℕ, oddsRatio p (6 + j) ≤ 2 * p (6 + j) := by
    intro j
    have hp_nn : 0 ≤ p (6 + j) := (hp (6 + j) (by omega)).1
    have hp_half : p (6 + j) ≤ 1 / 2 := by
      rw [hp_ge6 j]
      have hpow : (1 / 10 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have h6 : (1 / 10 : ℝ) ^ 6 ≤ 1 / 2 := by norm_num
      nlinarith
    rw [oddsRatio_def, div_le_iff₀ (by linarith)]
    nlinarith
  have htsum_r6 : ∑' j : ℕ, oddsRatio p (6 + j) ≤ 1 / 100000 := by
    calc
      ∑' j : ℕ, oddsRatio p (6 + j)
        ≤ ∑' j : ℕ, 2 * p (6 + j) := hr_sum6.tsum_le_tsum hr_le6 (hsum_p6.mul_left 2)
      _ = 2 * ∑' j : ℕ, p (6 + j) := tsum_mul_left
      _ ≤ 1 / 100000 := by rw [htsum_p6]; norm_num
  have htsum_r6_nn : 0 ≤ ∑' j : ℕ, oddsRatio p (6 + j) :=
    tsum_nonneg fun j ↦ oddsRatio_nonneg (hp (6 + j) (by omega)).1 (hp (6 + j) (by omega)).2
  have he6_le : ∀ m : ℕ, infOddsEsymm p m 6 ≤ ((1 : ℝ) / 100000) ^ m := fun m ↦ by
    rw [infOddsEsymm_def]
    exact (ciSup_le fun n ↦ finOddsEsymm_le_tsum_pow hp hsum m (by omega) n).trans
      (pow_le_pow_left₀ htsum_r6_nn htsum_r6 m)
  have he1_6_nn : 0 ≤ infOddsEsymm p 1 6 := infOddsEsymm_nonneg hp hsum 1 (by omega)
  have he2_6_nn : 0 ≤ infOddsEsymm p 2 6 := infOddsEsymm_nonneg hp hsum 2 (by omega)
  have he3_6_nn : 0 ≤ infOddsEsymm p 3 6 := infOddsEsymm_nonneg hp hsum 3 (by omega)
  have he1_6_le : infOddsEsymm p 1 6 ≤ 1 / 100000 := (he6_le 1).trans (by norm_num)
  have he2_6_le : infOddsEsymm p 2 6 ≤ 1 / 10000000000 := (he6_le 2).trans (by norm_num)
  have he3_6_le : infOddsEsymm p 3 6 ≤ 1 / 1000000000000000 := (he6_le 3).trans (by norm_num)
  have htz5 : tailZeroProb p 5 = (1 / 10 : ℝ) * tailZeroProb p 6 := by
    have h : tailZeroProb p 5 = (1 - p 5) * tailZeroProb p 6 :=
      tailZeroProb_eq_one_sub_mul hp hsum (by omega : 1 ≤ 5)
    rw [h, hp_le5 5 (by omega) (by omega)]; ring
  have htz4 : tailZeroProb p 4 = (1 / 10 : ℝ) ^ 2 * tailZeroProb p 6 := by
    have h : tailZeroProb p 4 = (1 - p 4) * tailZeroProb p 5 :=
      tailZeroProb_eq_one_sub_mul hp hsum (by omega : 1 ≤ 4)
    rw [h, hp_le5 4 (by omega) (by omega), htz5]; ring
  have htz3 : tailZeroProb p 3 = (1 / 10 : ℝ) ^ 3 * tailZeroProb p 6 := by
    have h : tailZeroProb p 3 = (1 - p 3) * tailZeroProb p 4 :=
      tailZeroProb_eq_one_sub_mul hp hsum (by omega : 1 ≤ 3)
    rw [h, hp_le5 3 (by omega) (by omega), htz4]; ring
  have he1_5 : infOddsEsymm p 1 5 = infOddsEsymm p 1 6 + 9 := by
    have h : infOddsEsymm p 1 5 = infOddsEsymm p 1 6 + oddsRatio p 5 * infOddsEsymm p 0 6 :=
      infOddsEsymm_succ_split hp hsum (by omega : 1 ≤ 1) (by omega : 1 ≤ 5)
    rw [h, hr_le5 5 (by omega) (by omega), infOddsEsymm_zero, mul_one]
  have he2_5 : infOddsEsymm p 2 5 = infOddsEsymm p 2 6 + 9 * infOddsEsymm p 1 6 := by
    have h : infOddsEsymm p 2 5 = infOddsEsymm p 2 6 + oddsRatio p 5 * infOddsEsymm p 1 6 :=
      infOddsEsymm_succ_split hp hsum (by omega : 1 ≤ 2) (by omega : 1 ≤ 5)
    rw [h, hr_le5 5 (by omega) (by omega)]
  have he3_5 : infOddsEsymm p 3 5 = infOddsEsymm p 3 6 + 9 * infOddsEsymm p 2 6 := by
    have h : infOddsEsymm p 3 5 = infOddsEsymm p 3 6 + oddsRatio p 5 * infOddsEsymm p 2 6 :=
      infOddsEsymm_succ_split hp hsum (by omega : 1 ≤ 3) (by omega : 1 ≤ 5)
    rw [h, hr_le5 5 (by omega) (by omega)]
  have he1_4 : infOddsEsymm p 1 4 = infOddsEsymm p 1 6 + 18 := by
    have h : infOddsEsymm p 1 4 = infOddsEsymm p 1 5 + oddsRatio p 4 * infOddsEsymm p 0 5 :=
      infOddsEsymm_succ_split hp hsum (by omega : 1 ≤ 1) (by omega : 1 ≤ 4)
    rw [h, hr_le5 4 (by omega) (by omega), infOddsEsymm_zero, he1_5]; ring
  have he2_4 : infOddsEsymm p 2 4 = infOddsEsymm p 2 6 + 18 * infOddsEsymm p 1 6 + 81 := by
    have h : infOddsEsymm p 2 4 = infOddsEsymm p 2 5 + oddsRatio p 4 * infOddsEsymm p 1 5 :=
      infOddsEsymm_succ_split hp hsum (by omega : 1 ≤ 2) (by omega : 1 ≤ 4)
    rw [h, hr_le5 4 (by omega) (by omega), he2_5, he1_5]; ring
  have he3_4 : infOddsEsymm p 3 4 =
      infOddsEsymm p 3 6 + 18 * infOddsEsymm p 2 6 + 81 * infOddsEsymm p 1 6 := by
    have h : infOddsEsymm p 3 4 = infOddsEsymm p 3 5 + oddsRatio p 4 * infOddsEsymm p 2 5 :=
      infOddsEsymm_succ_split hp hsum (by omega : 1 ≤ 3) (by omega : 1 ≤ 4)
    rw [h, hr_le5 4 (by omega) (by omega), he3_5, he2_5]; ring
  have he3_3 : infOddsEsymm p 3 3 =
      infOddsEsymm p 3 6 + 27 * infOddsEsymm p 2 6 + 243 * infOddsEsymm p 1 6 + 729 := by
    have h : infOddsEsymm p 3 3 = infOddsEsymm p 3 4 + oddsRatio p 3 * infOddsEsymm p 2 4 :=
      infOddsEsymm_succ_split hp hsum (by omega : 1 ≤ 3) (by omega : 1 ≤ 3)
    rw [h, hr_le5 3 (by omega) (by omega), he3_4, he2_4]; ring
  have hv3_gt : (7 : ℝ) / 10 < subsetSuccessProb p I 3 := by
    rw [subsetSuccessProb_def, Finset.sum_pair (by decide : (1 : ℕ) ≠ 3)]
    have hs1_nn : 0 ≤ infSuccessProb p 1 3 := infSuccessProb_nonneg hp hsum 1 (by omega)
    have hs3_eq : infSuccessProb p 3 3 =
        (1 / 1000 : ℝ) * (tailZeroProb p 6 *
          (infOddsEsymm p 3 6 + 27 * infOddsEsymm p 2 6 + 243 * infOddsEsymm p 1 6 + 729)) := by
      rw [infSuccessProb_def, htz3, he3_3]; ring
    have hprod : (99999 : ℝ) / 100000 * 729 ≤ tailZeroProb p 6 *
        (infOddsEsymm p 3 6 + 27 * infOddsEsymm p 2 6 + 243 * infOddsEsymm p 1 6 + 729) :=
      mul_le_mul htz6_ge (by linarith) (by norm_num) htz6_pos.le
    linarith
  have hv4_lt : subsetSuccessProb p I 4 < (2 : ℝ) / 10 := by
    rw [subsetSuccessProb_def, Finset.sum_pair (by decide : (1 : ℕ) ≠ 3),
      infSuccessProb_def, infSuccessProb_def, htz4, he1_4, he3_4]
    have hfac : (1 / 10 : ℝ) ^ 2 * tailZeroProb p 6 * (infOddsEsymm p 1 6 + 18) +
        (1 / 10 : ℝ) ^ 2 * tailZeroProb p 6 *
          (infOddsEsymm p 3 6 + 18 * infOddsEsymm p 2 6 + 81 * infOddsEsymm p 1 6) =
        (1 / 100 : ℝ) * (tailZeroProb p 6 *
          (infOddsEsymm p 1 6 + 18 +
            (infOddsEsymm p 3 6 + 18 * infOddsEsymm p 2 6 + 81 * infOddsEsymm p 1 6))) := by ring
    have hprod : tailZeroProb p 6 *
        (infOddsEsymm p 1 6 + 18 +
          (infOddsEsymm p 3 6 + 18 * infOddsEsymm p 2 6 + 81 * infOddsEsymm p 1 6)) ≤ 1 * 19 :=
      mul_le_mul htz6_le (by linarith) (by linarith) zero_le_one
    linarith
  have hv5_gt : (8 : ℝ) / 10 < subsetSuccessProb p I 5 := by
    rw [subsetSuccessProb_def, Finset.sum_pair (by decide : (1 : ℕ) ≠ 3)]
    have hs3_nn : 0 ≤ infSuccessProb p 3 5 := infSuccessProb_nonneg hp hsum 3 (by omega)
    have hs1_eq : infSuccessProb p 1 5 =
        (1 / 10 : ℝ) * (tailZeroProb p 6 * (infOddsEsymm p 1 6 + 9)) := by
      rw [infSuccessProb_def, htz5, he1_5]; ring
    have hprod : (99999 : ℝ) / 100000 * 9 ≤ tailZeroProb p 6 * (infOddsEsymm p 1 6 + 9) :=
      mul_le_mul htz6_ge (by linarith) (by norm_num) htz6_pos.le
    linarith
  have hv4_lt_v3 : subsetSuccessProb p I 4 < subsetSuccessProb p I 3 := hv4_lt.trans (by linarith)
  have hv4_lt_v5 : subsetSuccessProb p I 4 < subsetSuccessProb p I 5 := hv4_lt.trans (by linarith)
  have hnot_uni : ¬ IsUnimodalSeq (subsetSuccessProb p I) := fun huni ↦ by
    have hquasi := (isQuasiUnimodalSeq_iff_min_le _).mp huni.isQuasiUnimodalSeq 3 4 5
      (by omega) (by omega) (by omega)
    rcases min_le_iff.mp hquasi with h1 | h2 <;> linarith
  have hcont : ∀ k : ℕ, continuationPayoff p f k = subsetSuccessProb p I (k + 1) := by
    intro k
    rw [continuationPayoff_def, subsetSuccessProb_def, Finset.sum_pair (by decide : (1 : ℕ) ≠ 3)]
    have hsum_m : ∀ m : ℕ, Summable (fun j : ℕ ↦
        embeddedTransition p (k : WithTop ℕ) ((k + 1 + j : ℕ) : WithTop ℕ) *
          infSuccessProb p m (k + 2 + j)) := fun m ↦ by
      have hbdd : ∀ r ≥ 1, |infSuccessProb p m (r + 1)| ≤ 1 := fun r _ ↦ by
        rw [abs_of_nonneg (infSuccessProb_nonneg hp hsum m (by omega))]
        exact infSuccessProb_le_one hp hsum m (by omega)
      exact (summable_continuationPayoff (f := fun r ↦ infSuccessProb p m (r + 1))
        hp_icc hbdd k).congr fun j ↦ by congr 2; omega
    have hrew : (fun j : ℕ ↦
        embeddedTransition p (k : WithTop ℕ) ((k + 1 + j : ℕ) : WithTop ℕ) * f (k + 1 + j)) =
        fun j : ℕ ↦
          embeddedTransition p (k : WithTop ℕ) ((k + 1 + j : ℕ) : WithTop ℕ) *
            infSuccessProb p 0 (k + 2 + j) +
          embeddedTransition p (k : WithTop ℕ) ((k + 1 + j : ℕ) : WithTop ℕ) *
            infSuccessProb p 2 (k + 2 + j) := by
      ext j
      dsimp [f]
      rw [subsetSuccessProb_def, Finset.sum_pair (by decide : (0 : ℕ) ≠ 2), mul_add]
      have hidx : k + 1 + j + 1 = k + 2 + j := by omega
      rw [hidx]
    rw [hrew, ((hsum_m 0).hasSum.add (hsum_m 2).hasSum).tsum_eq]
    exact congrArg₂ (· + ·)
      (embeddedTransition_infSuccessProb hp hsum (by omega : 1 ≤ 1) k)
      (embeddedTransition_infSuccessProb hp hsum (by omega : 1 ≤ 3) k)
  have hf_bdd : ∃ M : ℝ, ∀ k ≥ 1, |f k| ≤ M := by
    refine ⟨2, fun k _ ↦ ?_⟩
    dsimp [f]
    rw [subsetSuccessProb_def, Finset.sum_pair (by decide : (0 : ℕ) ≠ 2)]
    have h0_nn := infSuccessProb_nonneg hp hsum 0 (by omega : 1 ≤ k + 1)
    have h2_nn := infSuccessProb_nonneg hp hsum 2 (by omega : 1 ≤ k + 1)
    have h0_le := infSuccessProb_le_one hp hsum 0 (by omega : 1 ≤ k + 1)
    have h2_le := infSuccessProb_le_one hp hsum 2 (by omega : 1 ≤ k + 1)
    rw [abs_of_nonneg (by linarith)]
    linarith
  have hnot_mono : ¬ IsMonotoneBernoulliProblem f (continuationPayoff p f) := by
    intro hmono
    have hg3_le_g2 : continuationPayoff p f 3 ≤ continuationPayoff p f 2 := by
      rw [hcont 3, hcont 2]; exact hv4_lt_v3.le
    have hg3_le_f3 : continuationPayoff p f 3 ≤ f 3 :=
      (continuationPayoff_le_pred_iff hp_icc hf_bdd (by omega : 1 ≤ 3)
        (hp_pos 3 (by omega)).1).mp hg3_le_g2
    have hg4_le_f4 : continuationPayoff p f 4 ≤ f 4 :=
      (isMonotoneBernoulliProblem_iff.mp hmono) 3 (by omega) hg3_le_f3
    have hg4_le_g3 : continuationPayoff p f 4 ≤ continuationPayoff p f 3 :=
      (continuationPayoff_le_pred_iff hp_icc hf_bdd (by omega : 1 ≤ 4)
        (hp_pos 4 (by omega)).1).mpr hg4_le_f4
    rw [hcont 4, hcont 3] at hg4_le_g3
    linarith
  exact ⟨hp_pos, hsum, hv4_lt_v3, hv4_lt_v5, hnot_uni, hnot_mono⟩

/-- **Sharp contiguous-interval repair of Lemma 4.2**: when
$I = \{\ell, \dots, m\}$ with $1 \le \ell \le m$ and $p_j \in [0, 1)$ with
$\sum_{j \ge 1} p_j < \infty$, $v(k; I) = u_m(k; \ell)$ is unimodal on $\mathbb{N}_{\ge 1}$. -/
theorem lem_new_contiguous_repair {p : ℕ → ℝ} (hp : ∀ j ≥ 1, 0 ≤ p j ∧ p j < 1)
    (hsum : Summable (fun j : ℕ ↦ p (j + 1))) {l m : ℕ} (hl : 1 ≤ l) (hlm : l ≤ m) :
    IsUnimodalSeq (subsetSuccessProb p (Finset.Icc l m)) := by
  have heq : subsetSuccessProb p (Finset.Icc l m) = fun k ↦ infRangeSuccessProb p m k l := by
    ext k
    rw [subsetSuccessProb_def, infRangeSuccessProb_def]
  rw [heq]
  exact (prop_unimodal_sm hp hsum hl hlm).2.1

end UnimodalityAndErrata

/-! ### Event of observing between $\ell$ and $m$ final successes -/

section RangeEvent

/-- Event that stopping rule `τ` stops at a finite trial `k ≥ 1` with `X k ω = 1` and the total
number of successes from trial `k` onward (inclusive) lies in `[l, m]`. -/
def lastSuccessRangeEvent {Ω : Type*} (X : ℕ → Ω → ℝ) (τ : Ω → WithTop ℕ) (l m : ℕ) : Set Ω :=
  {ω | ∃ k : ℕ, 1 ≤ k ∧ τ ω = (k : WithTop ℕ) ∧ X k ω = 1 ∧
    ∃ c : ℕ, l ≤ c ∧ c ≤ m ∧ HasSum (fun j : ℕ ↦ X (k + j) ω) (c : ℝ)}

/-- Definitional unfolding of `lastSuccessRangeEvent`. -/
theorem lastSuccessRangeEvent_def {Ω : Type*} (X : ℕ → Ω → ℝ) (τ : Ω → WithTop ℕ) (l m : ℕ) :
    lastSuccessRangeEvent X τ l m =
      {ω | ∃ k : ℕ, 1 ≤ k ∧ τ ω = (k : WithTop ℕ) ∧ X k ω = 1 ∧
        ∃ c : ℕ, l ≤ c ∧ c ≤ m ∧ HasSum (fun j : ℕ ↦ X (k + j) ω) (c : ℝ)} := by
  unfold lastSuccessRangeEvent
  rfl

end RangeEvent

end

end Papers.arxiv_2411_07103
