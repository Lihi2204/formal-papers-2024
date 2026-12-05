module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael J. Neely, "Adaptive Optimization
   for Stochastic Renewal Systems", arXiv:2401.07170 (v1), https://arxiv.org/abs/2401.07170.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_07170.Defs
import PaperLib.Probability.StochasticApproximation.MartingaleNoise
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Expectation Region, Sample-Path Convergence, and Deterministic Problem (`arXiv:2401.07170v1`)

This module formalizes Section I-A (`\eqref{eq:Y1}`–`\eqref{eq:Y2}`), Section II-C and the
Appendix ($\Gamma$, $\overline{\Gamma}$, `\eqref{eq:in-gamma}`, Lemma 1(a)–(b) `\label{lem:1}`,
`\eqref{eq:sample-path-dist}`), and Section II-D (`\eqref{eq:det1}`–`\eqref{eq:Slater}`) of
Michael J. Neely, *"Adaptive Optimization for Stochastic Renewal Systems"* (`arXiv:2401.07170v1`),
under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2401_07170

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace Topology

noncomputable section

/-! ### Prefix-average algebra and Section I-A penalty implications -/

/-- Ratio of prefix averages over $m \ge 1$ tasks equals the ratio of cumulative sums. -/
theorem prefixAvg_div_prefixAvg_eq_sum_div_sum {X T : ℕ → ℝ} {m : ℕ} (hm : 1 ≤ m) :
    prefixAvg X m / prefixAvg T m =
      (∑ k ∈ Finset.Ico 1 (1 + m), X k) / ∑ k ∈ Finset.Ico 1 (1 + m), T k := by
  simp only [prefixAvg_def, smul_eq_mul]
  exact mul_div_mul_left _ _ (inv_ne_zero (Nat.cast_ne_zero.mpr (by omega)))

private lemma prefixAvg_mem_Icc (X : ℕ → ℝ) {lo hi : ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hX : ∀ k : ℕ, 1 ≤ k → X k ∈ Set.Icc lo hi) : prefixAvg X m ∈ Set.Icc lo hi := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hcard : ((Finset.Ico 1 (1 + m)).card : ℝ) = m := by simp
  rw [prefixAvg_def, smul_eq_mul]
  refine ⟨(le_inv_mul_iff₀ hm_pos).mpr ?_, (inv_mul_le_iff₀ hm_pos).mpr ?_⟩ <;>
    rw [← hcard, ← nsmul_eq_mul]
  · exact Finset.card_nsmul_le_sum _ _ _ fun k hk ↦ (hX k (Finset.mem_Ico.mp hk).1).1
  · exact Finset.sum_le_card_nsmul _ _ _ fun k hk ↦ (hX k (Finset.mem_Ico.mp hk).1).2

private lemma cobounded_and_bounded_of_Icc (X : ℕ → ℝ) {lo hi : ℝ}
    (h : ∀ m : ℕ, 1 ≤ m → X m ∈ Set.Icc lo hi) :
    IsCoboundedUnder (· ≤ ·) atTop X ∧ IsBoundedUnder (· ≤ ·) atTop X :=
  ⟨isCoboundedUnder_le_of_eventually_le atTop <| eventually_atTop.mpr ⟨1, fun m hm ↦ (h m hm).1⟩,
   isBoundedUnder_of_eventually_le <| eventually_atTop.mpr ⟨1, fun m hm ↦ (h m hm).2⟩⟩

/-- Nonpositive asymptotic average quality penalty implies average quality at least
$q_{\mathrm{av}}$. -/
theorem le_liminf_quality_of_limsup_qualityPenalty_nonpos {qAv qMin qMax : ℝ} {Quality : ℕ → ℝ}
    (hQ : ∀ k : ℕ, 1 ≤ k → Quality k ∈ Set.Icc qMin qMax)
    (hpen : Filter.limsup (fun m ↦ prefixAvg (fun k ↦ qualityPenalty qAv (Quality k)) m)
      atTop ≤ 0) : qAv ≤ Filter.liminf (prefixAvg Quality) atTop := by
  have hQbdd := cobounded_and_bounded_of_Icc (prefixAvg Quality)
    fun m hm ↦ prefixAvg_mem_Icc Quality hm hQ
  have hQbdd_below : IsBoundedUnder (· ≥ ·) atTop (prefixAvg Quality) :=
    ⟨qMin, eventually_map.mpr <| eventually_atTop.mpr
      ⟨1, fun m hm ↦ (prefixAvg_mem_Icc Quality hm hQ).1⟩⟩
  have hpen_bdd := (cobounded_and_bounded_of_Icc
    (fun m ↦ prefixAvg (fun k ↦ qualityPenalty qAv (Quality k)) m) fun m hm ↦
      prefixAvg_mem_Icc (fun k ↦ qualityPenalty qAv (Quality k)) (lo := qAv - qMax)
        (hi := qAv - qMin) hm fun k hk ↦ by
          rcases Set.mem_Icc.mp (hQ k hk) with ⟨h1, h2⟩
          exact ⟨by simp [qualityPenalty_apply]; linarith,
            by simp [qualityPenalty_apply]; linarith⟩).2
  rw [Filter.le_liminf_iff hQbdd.2.isCoboundedUnder_flip hQbdd_below]
  intro y hy
  filter_upwards [Filter.eventually_lt_of_limsup_lt (hpen.trans_lt (sub_pos.mpr hy)) hpen_bdd,
    eventually_ge_atTop 1] with m hm hm1
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrel : prefixAvg (fun k ↦ qualityPenalty qAv (Quality k)) m =
      qAv - prefixAvg Quality m := by
    simp only [prefixAvg_def, qualityPenalty_apply, smul_eq_mul, Finset.sum_sub_distrib,
      Finset.sum_const, Nat.card_Ico, add_tsub_cancel_left, nsmul_eq_mul]
    rw [mul_sub, inv_mul_cancel_left₀ hm_ne]
  linarith

/-- Nonpositive asymptotic average power penalty implies time-average power at most
$p_{\mathrm{av}}$. -/
theorem limsup_energy_div_dur_le_of_limsup_powerPenalty_nonpos {pAv tMin tMax eMin eMax : ℝ}
    {Energy T : ℕ → ℝ} (htMin : 0 < tMin) (hT : ∀ k : ℕ, 1 ≤ k → T k ∈ Set.Icc tMin tMax)
    (hE : ∀ k : ℕ, 1 ≤ k → Energy k ∈ Set.Icc eMin eMax)
    (hpen : Filter.limsup (fun m ↦ prefixAvg (fun k ↦ powerPenalty pAv (Energy k) (T k)) m)
      atTop ≤ 0) : Filter.limsup (fun m ↦ prefixAvg Energy m / prefixAvg T m) atTop ≤ pAv := by
  set B := (|eMin| + |eMax|) / tMin
  have hrbdd := cobounded_and_bounded_of_Icc (fun m ↦ prefixAvg Energy m / prefixAvg T m)
    (lo := -B) (hi := B) fun m hm ↦ by
      rcases Set.mem_Icc.mp (prefixAvg_mem_Icc T hm hT) with ⟨hT1, _⟩
      rcases Set.mem_Icc.mp (prefixAvg_mem_Icc Energy hm hE) with ⟨hE1, hE2⟩
      refine Set.mem_Icc.mp (abs_le.mp ?_)
      rw [abs_div, abs_of_pos (htMin.trans_le hT1)]
      exact (div_le_div_of_nonneg_left (abs_nonneg _) htMin hT1).trans
        ((div_le_div_iff_of_pos_right htMin).mpr (abs_le.mpr
          ⟨by linarith [neg_abs_le eMin, abs_nonneg eMax],
           by linarith [le_abs_self eMax, abs_nonneg eMin]⟩))
  set C := |eMin| + |eMax| + |pAv| * (|tMin| + |tMax|)
  have hpen_bdd := (cobounded_and_bounded_of_Icc
    (fun m ↦ prefixAvg (fun k ↦ powerPenalty pAv (Energy k) (T k)) m) fun m hm ↦
      prefixAvg_mem_Icc (fun k ↦ powerPenalty pAv (Energy k) (T k)) (lo := -C) (hi := C) hm
        fun k hk ↦ by
          rcases Set.mem_Icc.mp (hT k hk) with ⟨hTk1, hTk2⟩
          rcases Set.mem_Icc.mp (hE k hk) with ⟨hEk1, hEk2⟩
          have htabs : |T k| ≤ |tMin| + |tMax| := abs_le.mpr
            ⟨by linarith [neg_abs_le tMin, abs_nonneg tMax],
             by linarith [le_abs_self tMax, abs_nonneg tMin]⟩
          rcases abs_le.mp ((abs_mul pAv (T k)).le.trans
            (mul_le_mul_of_nonneg_left htabs (abs_nonneg pAv))) with ⟨hp1, hp2⟩
          exact ⟨by simp only [powerPenalty_apply, C]; linarith [neg_abs_le eMin, abs_nonneg eMax],
            by simp only [powerPenalty_apply, C]; linarith [le_abs_self eMax, abs_nonneg eMin]⟩).2
  rw [Filter.limsup_le_iff hrbdd.1 hrbdd.2]
  intro y hy
  have hε : 0 < y - pAv := sub_pos.mpr hy
  filter_upwards [Filter.eventually_lt_of_limsup_lt (hpen.trans_lt (mul_pos hε htMin)) hpen_bdd,
    eventually_ge_atTop 1] with m hm hm1
  have hTm := prefixAvg_mem_Icc T hm1 hT
  have hrel : prefixAvg (fun k ↦ powerPenalty pAv (Energy k) (T k)) m =
      prefixAvg Energy m - pAv * prefixAvg T m := by
    simp only [prefixAvg_def, powerPenalty_apply, smul_eq_mul, Finset.sum_sub_distrib,
      ← Finset.mul_sum]; ring
  have hlt := (hrel ▸ hm).trans_le (mul_le_mul_of_nonneg_left hTm.1 hε.le)
  exact (div_lt_iff₀ (htMin.trans_le hTm.1)).mpr (by linarith)

/-! ### Disjoint-block, row-kernel, and row-maximizer constructions -/

@[reducible] private def renewalBlockType (n : ℕ) (o : Option ℕ) : Type :=
  Option.casesOn o ℝ fun _ ↦ TaskMatrix n

@[reducible] private local instance instMeasurableSpaceRenewalBlock (n : ℕ) (o : Option ℕ) :
    MeasurableSpace (renewalBlockType n o) := Option.casesOn o inferInstance fun _ ↦ inferInstance

@[reducible] private def renewalBlockFamily {Ω : Type*} {n : ℕ}
    (A : ℕ → Ω → TaskMatrix n) (U : Ω → ℝ) (o : Option ℕ) : Ω → renewalBlockType n o :=
  Option.casesOn o U fun j ↦ A (j + 1)

private lemma blockSigma_insert_eq {Ω : Type*} {n : ℕ} (A : ℕ → Ω → TaskMatrix n) (U : Ω → ℝ)
    (o : Option ℕ) (S : Set (Option ℕ)) :
    TauCeti.Probability.blockSigma (renewalBlockFamily A U) (insert o S) =
      MeasurableSpace.comap (renewalBlockFamily A U o) inferInstance ⊔
        TauCeti.Probability.blockSigma (renewalBlockFamily A U) S := by
  simp only [TauCeti.Probability.blockSigma_def, _root_.iSup_insert]

private lemma blockSigma_singleton_eq {Ω : Type*} {n : ℕ} (A : ℕ → Ω → TaskMatrix n) (U : Ω → ℝ)
    (o : Option ℕ) : TauCeti.Probability.blockSigma (renewalBlockFamily A U) {o} =
      MeasurableSpace.comap (renewalBlockFamily A U o) inferInstance := by
  simp only [TauCeti.Probability.blockSigma_def, _root_.iSup_singleton]

private lemma blockSigma_history_eq {Ω : Type*} {n : ℕ} (A : ℕ → Ω → TaskMatrix n) (U : Ω → ℝ)
    (k : ℕ) :
    TauCeti.Probability.blockSigma (renewalBlockFamily A U) (some '' {j : ℕ | j + 1 < k}) =
      historyMeasurableSpace A k := by
  rw [TauCeti.Probability.blockSigma_def, historyMeasurableSpace_def]
  refine le_antisymm (iSup₂_le ?_) (iSup₂_le fun m hm ↦ ?_)
  · rintro _ ⟨j, hj, rfl⟩
    exact le_iSup₂ (f := fun m _ ↦ MeasurableSpace.comap (A m) inferInstance) (j + 1)
      (Finset.mem_Ico.mpr ⟨by omega, hj⟩)
  · rcases Finset.mem_Ico.mp hm with ⟨hm1, hmk⟩
    rw [show m = (m - 1) + 1 by omega]
    exact le_iSup₂ (f := fun o _ ↦ MeasurableSpace.comap (renewalBlockFamily A U o) inferInstance)
      (some (m - 1)) ⟨m - 1, by dsimp; omega, rfl⟩

private structure IsRowProbKernel {n : ℕ} (p : ℕ → TaskMatrix n → ℝ) : Prop where
  measurable : ∀ r : ℕ, Measurable (p r)
  nonneg : ∀ r : ℕ, ∀ M : TaskMatrix n, 0 ≤ p r M
  sum_eq_one : ∀ M : TaskMatrix n, ∑ r ∈ Finset.range (numRows M), p r M = 1

private def kernelCumSum {n : ℕ} (p : ℕ → TaskMatrix n → ℝ) (M : TaskMatrix n) (r : ℕ) : ℝ :=
  ∑ j ∈ Finset.range r, p j M

private def expectedRow {n : ℕ} (p : ℕ → TaskMatrix n → ℝ) (M : TaskMatrix n) :
    EuclideanSpace ℝ (Fin (n + 2)) :=
  ∑ r ∈ Finset.range (numRows M), p r M • rowAt M r

private def sampleRow {n : ℕ} (p : ℕ → TaskMatrix n → ℝ) (M : TaskMatrix n) (u : ℝ) :
    EuclideanSpace ℝ (Fin (n + 2)) :=
  (∑ r ∈ Finset.range (numRows M),
    (Set.Ico (kernelCumSum p M r) (kernelCumSum p M (r + 1))).indicator (fun _ ↦ rowAt M r) u) +
    (Set.Ico (0 : ℝ) 1)ᶜ.indicator (fun _ ↦ rowAt M 0) u

private lemma measurable_expectedRow {n : ℕ} {p : ℕ → TaskMatrix n → ℝ} (hp : IsRowProbKernel p) :
    Measurable (expectedRow p) :=
  measurable_from_taskMatrix fun m ↦ by
    have h : (fun rows : Fin m.1 → EuclideanSpace ℝ (Fin (n + 2)) ↦ expectedRow p ⟨m, rows⟩) =
        fun rows ↦ ∑ r ∈ Finset.range m.1, p r ⟨m, rows⟩ • rowAt ⟨m, rows⟩ r := by
      funext rows; simp only [expectedRow, numRows_def]
    have hm : Measurable fun rows : Fin m.1 → EuclideanSpace ℝ (Fin (n + 2)) ↦
        (⟨m, rows⟩ : TaskMatrix n) := fun _ hs ↦ MeasurableSpace.measurableSet_iInf.mp hs m
    exact h ▸ Finset.measurable_sum _ fun r _ ↦
      ((hp.measurable r).comp hm).smul ((measurable_rowAt r).comp hm)

private lemma norm_expectedRow_le {n : ℕ} {tMin tMax rMax c : ℝ} {yMin yMax : Fin n → ℝ}
    {p : ℕ → TaskMatrix n → ℝ} (hp : IsRowProbKernel p)
    (hc : IsBoundConstants tMin tMax rMax c yMin yMax)
    {M : TaskMatrix n} (hM : IsBoundedTaskMatrix tMin tMax rMax c yMin yMax M) :
    ‖expectedRow p M‖ ≤ Real.sqrt (tMax ^ 2 + rMax ^ 2 + c ^ 2) := by
  set B := Real.sqrt (tMax ^ 2 + rMax ^ 2 + c ^ 2)
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun r ↦ p r M * B) fun r hr ↦ ?_).trans
    (by rw [← Finset.sum_mul, hp.sum_eq_one M, one_mul]))
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hp.nonneg r M),
    rowAt_of_lt M (Finset.mem_range.mp hr)]
  exact mul_le_mul_of_nonneg_left
    (norm_le_of_isBoundedTaskRow hc (isBoundedTaskMatrix_iff.mp hM _)) (hp.nonneg r M)

private lemma sampleRow_mem_rowSet {n : ℕ} {p : ℕ → TaskMatrix n → ℝ}
    (hp : IsRowProbKernel p) (M : TaskMatrix n) (u : ℝ) : sampleRow p M u ∈ rowSet M := by
  by_cases hu : u ∈ Set.Ico (0 : ℝ) 1
  · have hmono : Monotone (kernelCumSum p M) := monotone_nat_of_le_succ fun r ↦ by
      simp [kernelCumSum, Finset.sum_range_succ, hp.nonneg r M]
    let S := (Finset.range (numRows M)).filter fun r ↦ kernelCumSum p M r ≤ u
    have h0S : 0 ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (numRows_pos M), by simp [kernelCumSum, hu.1]⟩
    let r₀ := S.max' ⟨0, h0S⟩
    rcases Finset.mem_filter.mp (S.max'_mem ⟨0, h0S⟩) with ⟨hr₀, hle⟩
    have hlt : u < kernelCumSum p M (r₀ + 1) := by
      by_cases h1 : r₀ + 1 < numRows M
      · exact lt_of_not_ge fun hge ↦ Nat.not_succ_le_self r₀
          (S.le_max' (r₀ + 1) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h1, hge⟩))
      · rw [kernelCumSum, show r₀ + 1 = numRows M by have := Finset.mem_range.mp hr₀; omega,
          hp.sum_eq_one M]
        exact hu.2
    have hur₀ : u ∈ Set.Ico (kernelCumSum p M r₀) (kernelCumSum p M (r₀ + 1)) := ⟨hle, hlt⟩
    have hsum : (∑ r ∈ Finset.range (numRows M),
        (Set.Ico (kernelCumSum p M r) (kernelCumSum p M (r + 1))).indicator
          (fun _ ↦ rowAt M r) u) = rowAt M r₀ := by
      rw [Finset.sum_eq_single r₀ (fun r _ hne ↦ Set.indicator_of_notMem (fun hur ↦ ?_) _)
        (fun hr₀' ↦ absurd hr₀ hr₀')]
      · exact Set.indicator_of_mem hur₀ _
      · rcases lt_trichotomy r r₀ with hlt' | rfl | hgt
        · linarith [hmono hlt', (Set.mem_Ico.mp hur).2, hur₀.1]
        · exact hne rfl
        · linarith [hmono hgt, hur₀.2, (Set.mem_Ico.mp hur).1]
    rw [sampleRow, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hu), add_zero, hsum,
      rowAt_of_lt M (Finset.mem_range.mp hr₀), mem_rowSet_iff]
    exact ⟨⟨r₀, by rw [← numRows_def]; exact Finset.mem_range.mp hr₀⟩, rfl⟩
  · have hsum : (∑ r ∈ Finset.range (numRows M),
        (Set.Ico (kernelCumSum p M r) (kernelCumSum p M (r + 1))).indicator
          (fun _ ↦ rowAt M r) u) = 0 :=
      Finset.sum_eq_zero fun r hr ↦ Set.indicator_of_notMem (fun hur ↦ hu ⟨
        (Finset.sum_nonneg fun j _ ↦ hp.nonneg j M).trans (Set.mem_Ico.mp hur).1,
        (Set.mem_Ico.mp hur).2.trans_le (hp.sum_eq_one M ▸ Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (Nat.succ_le_of_lt (Finset.mem_range.mp hr)))
          fun j _ _ ↦ hp.nonneg j M)⟩) _
    rw [sampleRow, hsum, zero_add, Set.indicator_of_mem (Set.mem_compl hu), mem_rowSet_iff]
    exact ⟨⟨0, M.1.2⟩, (rowAt_fin M ⟨0, M.1.2⟩).symm⟩

private lemma measurable_sampleRow_comp {α : Type*} [MeasurableSpace α] {n : ℕ}
    {p : ℕ → TaskMatrix n → ℝ} (hp : IsRowProbKernel p) {g : α → TaskMatrix n} {u : α → ℝ}
    (hg : Measurable g) (hu : Measurable u) : Measurable fun x ↦ sampleRow p (g x) (u x) := by
  have hm_cum : ∀ r : ℕ, Measurable fun x : α ↦ kernelCumSum p (g x) r := fun r ↦
    Finset.measurable_sum _ fun j _ ↦ (hp.measurable j).comp hg
  have hslice : ∀ m : ℕ, Measurable fun x : α ↦
      (∑ r ∈ Finset.range m,
        (Set.Ico (kernelCumSum p (g x) r) (kernelCumSum p (g x) (r + 1))).indicator
          (fun _ ↦ rowAt (g x) r) (u x)) +
        (Set.Ico (0 : ℝ) 1)ᶜ.indicator (fun _ ↦ rowAt (g x) 0) (u x) := fun m ↦ by
    refine (Finset.measurable_sum _ fun r _ ↦ ?_).add ?_
    · have heq : (fun x : α ↦ (Set.Ico (kernelCumSum p (g x) r)
          (kernelCumSum p (g x) (r + 1))).indicator (fun _ ↦ rowAt (g x) r) (u x)) =
          {x | kernelCumSum p (g x) r ≤ u x ∧ u x < kernelCumSum p (g x) (r + 1)}.indicator
            (fun x ↦ rowAt (g x) r) := by
        funext x; by_cases hx : kernelCumSum p (g x) r ≤ u x ∧ u x < kernelCumSum p (g x) (r + 1)
        · rw [Set.indicator_of_mem (Set.mem_Ico.mpr hx), Set.indicator_of_mem hx]
        · rw [Set.indicator_of_notMem fun h ↦ hx (Set.mem_Ico.mp h), Set.indicator_of_notMem hx]
      exact heq ▸ ((measurable_rowAt r).comp hg).indicator
        ((measurableSet_le (hm_cum r) hu).inter (measurableSet_lt hu (hm_cum (r + 1))))
    · have heq : (fun x : α ↦ (Set.Ico (0 : ℝ) 1)ᶜ.indicator (fun _ ↦ rowAt (g x) 0) (u x)) =
          (u ⁻¹' (Set.Ico (0 : ℝ) 1)ᶜ).indicator (fun x ↦ rowAt (g x) 0) := by
        funext x; by_cases hx : u x ∈ (Set.Ico (0 : ℝ) 1)ᶜ
        · have hx' : x ∈ u ⁻¹' (Set.Ico (0 : ℝ) 1)ᶜ := hx
          rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx']
        · have hx' : x ∉ u ⁻¹' (Set.Ico (0 : ℝ) 1)ᶜ := hx
          rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx']
      exact heq ▸ ((measurable_rowAt 0).comp hg).indicator (hu measurableSet_Ico.compl)
  intro s hs
  have hdecomp : (fun x : α ↦ sampleRow p (g x) (u x)) ⁻¹' s = ⋃ m : ℕ, {x | numRows (g x) = m} ∩
      (fun x : α ↦ (∑ r ∈ Finset.range m,
        (Set.Ico (kernelCumSum p (g x) r) (kernelCumSum p (g x) (r + 1))).indicator
          (fun _ ↦ rowAt (g x) r) (u x)) +
        (Set.Ico (0 : ℝ) 1)ᶜ.indicator (fun _ ↦ rowAt (g x) 0) (u x)) ⁻¹' s := by
    ext x; simp only [Set.mem_preimage, mem_iUnion, mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨numRows (g x), rfl, h⟩, fun ⟨_, rfl, h⟩ ↦ h⟩
  exact hdecomp ▸ MeasurableSet.iUnion fun m ↦
    ((measurable_numRows.comp hg) (measurableSet_singleton m)).inter (hslice m hs)

private def pickBetter {n : ℕ} (u x y : EuclideanSpace ℝ (Fin (n + 2))) :
    EuclideanSpace ℝ (Fin (n + 2)) := if ⟪u, y⟫ ≤ ⟪u, x⟫ then x else y

private def bestRow {n : ℕ} (u : EuclideanSpace ℝ (Fin (n + 2))) (M : TaskMatrix n) :
    EuclideanSpace ℝ (Fin (n + 2)) := (List.ofFn M.2).foldl (pickBetter u) (M.2 ⟨0, M.1.2⟩)

private lemma bestRow_spec {n : ℕ} (u : EuclideanSpace ℝ (Fin (n + 2))) (M : TaskMatrix n) :
    bestRow u M ∈ rowSet M ∧ ∀ w ∈ rowSet M, ⟪u, w⟫ ≤ ⟪u, bestRow u M⟫ := by
  have hfold : ∀ (l : List (EuclideanSpace ℝ (Fin (n + 2)))) (acc : EuclideanSpace ℝ (Fin (n + 2))),
      acc ∈ rowSet M → (∀ z ∈ l, z ∈ rowSet M) → l.foldl (pickBetter u) acc ∈ rowSet M ∧
      ⟪u, acc⟫ ≤ ⟪u, l.foldl (pickBetter u) acc⟫ ∧
      ∀ z ∈ l, ⟪u, z⟫ ≤ ⟪u, l.foldl (pickBetter u) acc⟫ := by
    intro l; induction l with
    | nil => exact fun _ hacc _ ↦ ⟨hacc, le_rfl, fun _ hz ↦ nomatch hz⟩
    | cons hd tl ih =>
      intro acc hacc hl
      have hp_mem : pickBetter u acc hd ∈ rowSet M := by
        dsimp [pickBetter]; split_ifs; exacts [hacc, hl hd List.mem_cons_self]
      obtain ⟨hmem, hacc_le, htl_le⟩ :=
        ih (pickBetter u acc hd) hp_mem fun z hz ↦ hl z (List.mem_cons_of_mem _ hz)
      have h1 : ⟪u, acc⟫ ≤ ⟪u, pickBetter u acc hd⟫ := by dsimp [pickBetter]; split_ifs <;> linarith
      have h2 : ⟪u, hd⟫ ≤ ⟪u, pickBetter u acc hd⟫ := by dsimp [pickBetter]; split_ifs <;> linarith
      exact ⟨hmem, h1.trans hacc_le, fun z hz ↦ (List.mem_cons.mp hz).elim
        (fun h ↦ h ▸ h2.trans hacc_le) (htl_le z)⟩
  obtain ⟨hmem, _, hall⟩ := hfold (List.ofFn M.2) (M.2 ⟨0, M.1.2⟩)
    ((mem_rowSet_iff M _).mpr ⟨⟨0, M.1.2⟩, rfl⟩) fun z hz ↦ by
      rcases List.mem_ofFn.mp hz with ⟨r, rfl⟩; exact (mem_rowSet_iff M _).mpr ⟨r, rfl⟩
  exact ⟨hmem, fun w hw ↦ by
    rcases (mem_rowSet_iff M w).mp hw with ⟨r, rfl⟩; exact hall _ (List.mem_ofFn.mpr ⟨r, rfl⟩)⟩

private lemma measurable_bestRow {n : ℕ} (u : EuclideanSpace ℝ (Fin (n + 2))) :
    Measurable (bestRow u) := by
  have hpick : Measurable fun p : EuclideanSpace ℝ (Fin (n + 2)) × EuclideanSpace ℝ (Fin (n + 2)) ↦
      pickBetter u p.1 p.2 :=
    Measurable.ite (isClosed_le (continuous_const.inner continuous_snd)
      (continuous_const.inner continuous_fst)).measurableSet measurable_fst measurable_snd
  refine measurable_from_taskMatrix fun m ↦ ?_
  have hfold : ∀ (l : List (Fin m.1))
      (acc : (Fin m.1 → EuclideanSpace ℝ (Fin (n + 2))) → EuclideanSpace ℝ (Fin (n + 2))),
      Measurable acc → Measurable fun rows : Fin m.1 → EuclideanSpace ℝ (Fin (n + 2)) ↦
        (l.map rows).foldl (pickBetter u) (acc rows) := by
    intro l; induction l with
    | nil => exact fun _ hacc ↦ hacc
    | cons hd tl ih =>
      exact fun acc hacc ↦ ih (fun rows ↦ pickBetter u (acc rows) (rows hd))
        (hpick.comp (hacc.prodMk (continuous_apply hd).measurable))
  have heq : (fun rows : Fin m.1 → EuclideanSpace ℝ (Fin (n + 2)) ↦ bestRow u ⟨m, rows⟩) =
      fun rows ↦ ((List.finRange m.1).map rows).foldl (pickBetter u) (rows ⟨0, m.2⟩) := by
    funext rows; simp [bestRow, List.ofFn_eq_map]
  exact heq ▸ hfold (List.finRange m.1) (fun rows ↦ rows ⟨0, m.2⟩)
    (continuous_apply (⟨0, m.2⟩ : Fin m.1)).measurable

/-! ### Geometry of $\Gamma$ and $\overline{\Gamma}$, Lemma 1(a)–(b), and Section II-D -/

section RenewalModel

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
  {tMin tMax rMax c : ℝ} {yMin yMax : Fin n → ℝ} {A : ℕ → Ω → TaskMatrix n} {U : Ω → ℝ}

private theorem isBoundedTaskRow_of_isDecisionVec
    (hIID : IsIIDRenewalSeq P tMin tMax rMax c yMin yMax A U) {k : ℕ} (hk : 1 ≤ k)
    {V : Ω → EuclideanSpace ℝ (Fin (n + 2))} (hV : IsDecisionVec A k V) (ω : Ω) :
    IsBoundedTaskRow tMin tMax rMax c yMin yMax (V ω) := by
  rcases (mem_rowSet_iff (A k ω) (V ω)).mp ((isDecisionVec_iff.mp hV).2 ω) with ⟨r, hr⟩
  exact hr ▸ isBoundedTaskMatrix_iff.mp ((isIIDRenewalSeq_iff.mp hIID).2.2.2.2.1 k hk ω) r

/-- The expectation set $\Gamma$ is nonempty. -/
theorem expectationSet_nonempty (hIID : IsIIDRenewalSeq P tMin tMax rMax c yMin yMax A U) :
    (expectationSet P A).Nonempty :=
  ⟨∫ ω, rowAt (A 1 ω) 0 ∂P, mem_expectationSet_iff.mpr ⟨fun ω ↦ rowAt (A 1 ω) 0,
    isDecisionVec_iff.mpr ⟨(measurable_rowAt 0).comp ((isIIDRenewalSeq_iff.mp hIID).2.1 1 le_rfl),
      fun ω ↦ (mem_rowSet_iff (A 1 ω) _).mpr
        ⟨⟨0, (A 1 ω).1.2⟩, (rowAt_fin (A 1 ω) ⟨0, (A 1 ω).1.2⟩).symm⟩⟩, rfl⟩⟩

private theorem iIndepFun_renewalBlockFamily
    (hIID : IsIIDRenewalSeq P tMin tMax rMax c yMin yMax A U) :
    iIndepFun (renewalBlockFamily A U) P := by
  rcases isIIDRenewalSeq_iff.mp hIID with ⟨_, _, hA_indep, _, _, _, _, hUA_indep⟩
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S sets hsets
  let S' : Finset ℕ := S.preimage some (Option.some_injective ℕ).injOn
  have hsets' : ∀ j ∈ S', MeasurableSet (sets (some j)) := fun j hj ↦
    hsets (some j) (Finset.mem_preimage.mp hj)
  have hA_prod := iIndepFun_iff_measure_inter_preimage_eq_mul.mp hA_indep S' hsets'
  let E : Set (ℕ → TaskMatrix n) := ⋂ j ∈ S', (fun f : ℕ → TaskMatrix n ↦ f j) ⁻¹' sets (some j)
  have hE_meas : MeasurableSet E :=
    Finset.measurableSet_biInter S' fun j hj ↦ measurable_pi_apply j (hsets' j hj)
  have hpreE : (fun ω (j : ℕ) ↦ A (j + 1) ω) ⁻¹' E = ⋂ j ∈ S', A (j + 1) ⁻¹' sets (some j) := by
    ext ω; simp [E]
  by_cases hnone : (none : Option ℕ) ∈ S
  · have hS_eq : S = insert none (S'.map ⟨some, Option.some_injective ℕ⟩) := by
      ext (_ | j) <;> simp [S', hnone]
    have hInter : (⋂ o ∈ S, renewalBlockFamily A U o ⁻¹' sets o) =
        U ⁻¹' sets none ∩ (fun ω (j : ℕ) ↦ A (j + 1) ω) ⁻¹' E := by
      ext ω; rw [hpreE]
      simp only [hS_eq, Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk,
        mem_iInter, mem_inter_iff, Set.mem_preimage]
      exact ⟨fun h ↦ ⟨h none (Or.inl rfl), fun j hj ↦ h (some j) (Or.inr ⟨j, hj, rfl⟩)⟩,
        by rintro ⟨h0, hj⟩ _ (rfl | ⟨j, hjS, rfl⟩); exacts [h0, hj j hjS]⟩
    rw [hInter, hUA_indep.measure_inter_preimage_eq_mul _ _ (hsets none hnone) hE_meas, hpreE,
      hA_prod, hS_eq, Finset.prod_insert (by simp), Finset.prod_map]; rfl
  · have hS_eq : S = S'.map ⟨some, Option.some_injective ℕ⟩ := by ext (_ | j) <;> simp [S', hnone]
    have hInter : (⋂ o ∈ S, renewalBlockFamily A U o ⁻¹' sets o) =
        ⋂ j ∈ S', A (j + 1) ⁻¹' sets (some j) := by ext ω; simp [hS_eq, renewalBlockFamily]
    rw [hInter, hA_prod, hS_eq, Finset.prod_map]; rfl

private theorem measurable_renewalBlockFamily
    (hIID : IsIIDRenewalSeq P tMin tMax rMax c yMin yMax A U) :
    ∀ o : Option ℕ, Measurable (renewalBlockFamily A U o)
  | none => (isIIDRenewalSeq_iff.mp hIID).2.2.2.2.2.1
  | some j => (isIIDRenewalSeq_iff.mp hIID).2.1 (j + 1) (by omega)

/-- Joint $\sigma$-algebra $\sigma(U, A[k])$ is independent of the history $H[k]$ for $k \ge 1$. -/
theorem indep_comap_U_sup_task_history
    (hIID : IsIIDRenewalSeq P tMin tMax rMax c yMin yMax A U) {k : ℕ} (hk : 1 ≤ k) :
    Indep (MeasurableSpace.comap U inferInstance ⊔ MeasurableSpace.comap (A k) inferInstance)
      (historyMeasurableSpace A k) P := by
  have hdisj : Disjoint ({none, some (k - 1)} : Set (Option ℕ)) (some '' {j : ℕ | j + 1 < k}) := by
    rw [Set.disjoint_left]; rintro _ (rfl | ho) ⟨j, hj, hEq⟩
    · cases hEq
    · simp only [Set.mem_singleton_iff] at ho; subst ho; cases hEq; dsimp at hj; omega
  have hind := TauCeti.Probability.indep_blockSigma_of_disjoint
    (iIndepFun_renewalBlockFamily hIID) (measurable_renewalBlockFamily hIID) hdisj
  rw [blockSigma_insert_eq, blockSigma_singleton_eq, blockSigma_history_eq] at hind
  change Indep (_ ⊔ MeasurableSpace.comap (A (k - 1 + 1)) inferInstance) _ P at hind
  rwa [show k - 1 + 1 = k by omega] at hind

/-- Task matrix $A[k]$ is independent of the history $\sigma$-algebra $H[k]$ for $k \ge 1$. -/
theorem indep_task_history
    (hIID : IsIIDRenewalSeq P tMin tMax rMax c yMin yMax A U) {k : ℕ} (hk : 1 ≤ k) :
    Indep (MeasurableSpace.comap (A k) inferInstance) (historyMeasurableSpace A k) P :=
  indep_of_indep_of_le_left (indep_comap_U_sup_task_history hIID hk) le_sup_right

/-- Augmented causal history $\sigma(U, H[k])$ is independent of $A[k]$ for $k \ge 1$. -/
theorem indep_causalHistory_task
    (hIID : IsIIDRenewalSeq P tMin tMax rMax c yMin yMax A U) {k : ℕ} (hk : 1 ≤ k) :
    Indep (causalHistoryMeasurableSpace A U k) (MeasurableSpace.comap (A k) inferInstance) P := by
  have hdisj : Disjoint (insert none (some '' {j : ℕ | j + 1 < k}))
      ({some (k - 1)} : Set (Option ℕ)) := by
    rw [Set.disjoint_right]; rintro _ rfl (hnone | ⟨j, hj, hEq⟩)
    · cases hnone
    · cases hEq; dsimp at hj; omega
  have hind := TauCeti.Probability.indep_blockSigma_of_disjoint
    (iIndepFun_renewalBlockFamily hIID) (measurable_renewalBlockFamily hIID) hdisj
  rw [blockSigma_insert_eq, blockSigma_history_eq, blockSigma_singleton_eq,
    ← causalHistoryMeasurableSpace_def] at hind
  change Indep _ (MeasurableSpace.comap (A (k - 1 + 1)) inferInstance) P at hind
  rwa [show k - 1 + 1 = k by omega] at hind

/-- The uniform random variable $U$ is independent of $A[k]$ for every $k \ge 1$. -/
theorem indepFun_U_task
    (hIID : IsIIDRenewalSeq P tMin tMax rMax c yMin yMax A U) {k : ℕ} (hk : 1 ≤ k) :
    IndepFun U (A k) P := by
  have h := (iIndepFun_renewalBlockFamily hIID).indepFun (i := none) (j := some (k - 1)) (by simp)
  change IndepFun U (A (k - 1 + 1)) P at h
  rwa [show k - 1 + 1 = k by omega] at h

private lemma isDecisionVec_sampleRow (hIID : IsIIDRenewalSeq P tMin tMax rMax c yMin yMax A U)
    {p : ℕ → TaskMatrix n → ℝ} (hp : IsRowProbKernel p) {k : ℕ} (hk : 1 ≤ k) :
    IsDecisionVec A k (fun ω ↦ sampleRow p (A k ω) (U ω)) :=
  isDecisionVec_iff.mpr ⟨measurable_sampleRow_comp hp ((isIIDRenewalSeq_iff.mp hIID).2.1 k hk)
    (isIIDRenewalSeq_iff.mp hIID).2.2.2.2.2.1, fun ω ↦ sampleRow_mem_rowSet hp (A k ω) (U ω)⟩

private lemma integral_expectedRow_eq_one (hIID : IsIIDRenewalSeq P tMin tMax rMax c yMin yMax A U)
    {p : ℕ → TaskMatrix n → ℝ} (hp : IsRowProbKernel p) {k : ℕ} (hk : 1 ≤ k) :
    (∫ ω, expectedRow p (A k ω) ∂P) = ∫ ω, expectedRow p (A 1 ω) ∂P :=
  (((show k - 1 + 1 = k by omega) ▸ (isIIDRenewalSeq_iff.mp hIID).2.2.2.1 (k - 1)).comp
    (measurable_expectedRow hp)).integral_eq

variable [IsProbabilityMeasure P]

/-- Every decision vector for task $k \ge 1$ is Bochner integrable. -/
theorem integrable_of_isDecisionVec (hIID : IsIIDRenewalSeq P tMin tMax rMax c yMin yMax A U)
    {k : ℕ} (hk : 1 ≤ k) {V : Ω → EuclideanSpace ℝ (Fin (n + 2))} (hV : IsDecisionVec A k V) :
    Integrable V P :=
  Integrable.of_bound (isDecisionVec_iff.mp hV).1.aestronglyMeasurable
    (Real.sqrt (tMax ^ 2 + rMax ^ 2 + c ^ 2)) <| Filter.Eventually.of_forall fun ω ↦
      norm_le_of_isBoundedTaskRow (isIIDRenewalSeq_iff.mp hIID).1
        (isBoundedTaskRow_of_isDecisionVec hIID hk hV ω)

private lemma clm_mem_Icc_of_mem_closure_expectationSet
    (hIID : IsIIDRenewalSeq P tMin tMax rMax c yMin yMax A U)
    (L : EuclideanSpace ℝ (Fin (n + 2)) →L[ℝ] ℝ) {lo hi : ℝ}
    (hL : ∀ w, IsBoundedTaskRow tMin tMax rMax c yMin yMax w → L w ∈ Set.Icc lo hi)
    {v : EuclideanSpace ℝ (Fin (n + 2))} (hv : v ∈ closure (expectationSet P A)) :
    L v ∈ Set.Icc lo hi := by
  refine closure_minimal (fun w hw ↦ ?_) (isClosed_Icc.preimage L.continuous) hv
  rcases mem_expectationSet_iff.mp hw with ⟨V, hV, rfl⟩
  have hInt := integrable_of_isDecisionVec hIID le_rfl hV
  change L (∫ ω, V ω ∂P) ∈ Set.Icc lo hi; rw [← L.integral_comp_comm hInt]
  have hrow := fun ω ↦ hL (V ω) (isBoundedTaskRow_of_isDecisionVec hIID le_rfl hV ω)
  constructor
  · simpa using integral_mono (integrable_const lo) (L.integrable_comp hInt) fun ω ↦ (hrow ω).1
  · simpa using integral_mono (L.integrable_comp hInt) (integrable_const hi) fun ω ↦ (hrow ω).2

/-- Duration coordinate bound $t_{\min} \le t \le t_{\max}$ on $\overline{\Gamma}$. -/
theorem vecDur_mem_Icc_of_mem_closure_expectationSet
    (hIID : IsIIDRenewalSeq P tMin tMax rMax c yMin yMax A U)
    {v : EuclideanSpace ℝ (Fin (n + 2))} (hv : v ∈ closure (expectationSet P A)) :
    vecDur v ∈ Set.Icc tMin tMax := by
  simpa using clm_mem_Icc_of_mem_closure_expectationSet hIID (vecDurCLM n) (fun w hw ↦ by
    rcases isBoundedTaskRow_iff.mp hw with ⟨h1, h2, _⟩; exact ⟨by simpa, by simpa⟩) hv

/-- Reward coordinate bound $0 \le r \le r_{\max}$ on $\overline{\Gamma}$. -/
theorem vecRew_mem_Icc_of_mem_closure_expectationSet
    (hIID : IsIIDRenewalSeq P tMin tMax rMax c yMin yMax A U)
    {v : EuclideanSpace ℝ (Fin (n + 2))} (hv : v ∈ closure (expectationSet P A)) :
    vecRew v ∈ Set.Icc 0 rMax := by
  simpa using clm_mem_Icc_of_mem_closure_expectationSet hIID (vecRewCLM n) (fun w hw ↦ by
    rcases isBoundedTaskRow_iff.mp hw with ⟨_, _, h1, h2, _⟩; exact ⟨by simpa, by simpa⟩) hv

/-- Penalty norm bound $\|y\| \le c$ on $\overline{\Gamma}$. -/
theorem norm_vecPen_le_of_mem_closure_expectationSet
    (hIID : IsIIDRenewalSeq P tMin tMax rMax c yMin yMax A U)
    {v : EuclideanSpace ℝ (Fin (n + 2))} (hv : v ∈ closure (expectationSet P A)) :
    ‖vecPen v‖ ≤ c := by
  refine closure_minimal (fun w hw ↦ ?_)
    (isClosed_le (continuous_norm.comp continuous_vecPen) continuous_const) hv
  rcases mem_expectationSet_iff.mp hw with ⟨V, hV, rfl⟩
  have hInt := integrable_of_isDecisionVec hIID le_rfl hV
  have hcomm := ((vecPenCLM n).integral_comp_comm hInt).symm; rw [vecPenCLM_apply] at hcomm
  change ‖vecPen (∫ ω, V ω ∂P)‖ ≤ c; rw [hcomm]
  refine (norm_integral_le_integral_norm _).trans ?_
  simpa using integral_mono (((vecPenCLM n).integrable_comp hInt).norm) (integrable_const c)
    fun ω ↦ by simpa using (isBoundedTaskRow_iff.mp
      (isBoundedTaskRow_of_isDecisionVec hIID le_rfl hV ω)).2.2.2.2.1

/-- Coordinatewise penalty bound $-y_{i,\min} \le y_i \le y_{i,\max}$ on $\overline{\Gamma}$. -/
theorem vecPen_mem_Icc_of_mem_closure_expectationSet
    (hIID : IsIIDRenewalSeq P tMin tMax rMax c yMin yMax A U)
    {v : EuclideanSpace ℝ (Fin (n + 2))} (hv : v ∈ closure (expectationSet P A)) (i : Fin n) :
    vecPen v i ∈ Set.Icc (-yMin i) (yMax i) := by
  simpa using clm_mem_Icc_of_mem_closure_expectationSet hIID
    ((EuclideanSpace.proj i).comp (vecPenCLM n)) (fun w hw ↦ by
      have hi := (isBoundedTaskRow_iff.mp hw).2.2.2.2.2 i
      exact ⟨by simpa using hi.1, by simpa using hi.2⟩) hv

/-- Euclidean norm bound $\|(t, r, y)\| \le \sqrt{t_{\max}^2 + r_{\max}^2 + c^2}$ on
$\overline{\Gamma}$. -/
theorem norm_le_of_mem_closure_expectationSet
    (hIID : IsIIDRenewalSeq P tMin tMax rMax c yMin yMax A U)
    {v : EuclideanSpace ℝ (Fin (n + 2))} (hv : v ∈ closure (expectationSet P A)) :
    ‖v‖ ≤ Real.sqrt (tMax ^ 2 + rMax ^ 2 + c ^ 2) :=
  norm_le_of_isBoundedTaskRow (isIIDRenewalSeq_iff.mp hIID).1 <| isBoundedTaskRow_iff.mpr
    ⟨(vecDur_mem_Icc_of_mem_closure_expectationSet hIID hv).1,
     (vecDur_mem_Icc_of_mem_closure_expectationSet hIID hv).2,
     (vecRew_mem_Icc_of_mem_closure_expectationSet hIID hv).1,
     (vecRew_mem_Icc_of_mem_closure_expectationSet hIID hv).2,
     norm_vecPen_le_of_mem_closure_expectationSet hIID hv,
     vecPen_mem_Icc_of_mem_closure_expectationSet hIID hv⟩

/-- When $n > 0$, the Slater slack parameter $s$ satisfies $s \le c$. -/
theorem le_c_of_slaterCondition (hIID : IsIIDRenewalSeq P tMin tMax rMax c yMin yMax A U) {s : ℝ}
    {wSlater : EuclideanSpace ℝ (Fin (n + 2))} (hn : 0 < n)
    (hSlater : SlaterCondition (expectationSet P A) s wSlater) : s ≤ c := by
  rcases slaterCondition_iff.mp hSlater with ⟨_, hw, hpen⟩
  let i₀ : Fin n := ⟨0, hn⟩
  have h1 : s ≤ |vecPen wSlater i₀| := by linarith [hpen i₀, neg_abs_le (vecPen wSlater i₀)]
  have h2 : |vecPen wSlater i₀| ≤ ‖vecPen wSlater‖ := by
    rw [← Real.sqrt_sq (abs_nonneg (vecPen wSlater i₀)), EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt ?_
    simpa [Real.norm_eq_abs] using Finset.single_le_sum
      (f := fun i : Fin n ↦ ‖(vecPen wSlater).ofLp i‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ i₀)
  exact h1.trans (h2.trans (norm_vecPen_le_of_mem_closure_expectationSet hIID hw))

/-- The expectation set $\Gamma$ is bounded in $\mathbb{R}^{n+2}$. -/
theorem isBounded_expectationSet (hIID : IsIIDRenewalSeq P tMin tMax rMax c yMin yMax A U) :
    Bornology.IsBounded (expectationSet P A) :=
  isBounded_iff_forall_norm_le.mpr ⟨Real.sqrt (tMax ^ 2 + rMax ^ 2 + c ^ 2), fun _ hv ↦
    norm_le_of_mem_closure_expectationSet hIID (subset_closure hv)⟩

/-- The closure $\overline{\Gamma}$ of the expectation set is compact. -/
theorem isCompact_closure_expectationSet (hIID : IsIIDRenewalSeq P tMin tMax rMax c yMin yMax A U) :
    IsCompact (closure (expectationSet P A)) :=
  Metric.isCompact_of_isClosed_isBounded isClosed_closure (isBounded_expectationSet hIID).closure

private lemma integrable_expectedRow (hIID : IsIIDRenewalSeq P tMin tMax rMax c yMin yMax A U)
    {p : ℕ → TaskMatrix n → ℝ} (hp : IsRowProbKernel p) {k : ℕ} (hk : 1 ≤ k) :
    Integrable (fun ω ↦ expectedRow p (A k ω)) P :=
  Integrable.of_bound
    ((measurable_expectedRow hp).comp ((isIIDRenewalSeq_iff.mp hIID).2.1 k hk)).aestronglyMeasurable
    (Real.sqrt (tMax ^ 2 + rMax ^ 2 + c ^ 2))
    (Filter.Eventually.of_forall fun ω ↦ norm_expectedRow_le hp (isIIDRenewalSeq_iff.mp hIID).1
      ((isIIDRenewalSeq_iff.mp hIID).2.2.2.2.1 k hk ω))

private lemma integral_sampleRow_eq_expectedRow
    (hIID : IsIIDRenewalSeq P tMin tMax rMax c yMin yMax A U)
    {p : ℕ → TaskMatrix n → ℝ} (hp : IsRowProbKernel p) {k : ℕ} (hk : 1 ≤ k) :
    (∫ ω, sampleRow p (A k ω) (U ω) ∂P) = ∫ ω, expectedRow p (A k ω) ∂P := by
  have hA_meas := (isIIDRenewalSeq_iff.mp hIID).2.1 k hk
  have hU_meas := (isIIDRenewalSeq_iff.mp hIID).2.2.2.2.2.1
  have hU_unif := (isIIDRenewalSeq_iff.mp hIID).2.2.2.2.2.2.1
  have hmap_prod : P.map (fun ω ↦ (A k ω, U ω)) = (P.map (A k)).prod (P.map U) :=
    (indepFun_iff_map_prod_eq_prod_map_map hA_meas.aemeasurable hU_meas.aemeasurable).mp
      (indepFun_U_task hIID hk).symm
  let f : TaskMatrix n × ℝ → EuclideanSpace ℝ (Fin (n + 2)) := fun z ↦ sampleRow p z.1 z.2
  have hf_meas : Measurable f := measurable_sampleRow_comp hp measurable_fst measurable_snd
  have hprobA : IsProbabilityMeasure (P.map (A k)) :=
    (Measure.isProbabilityMeasure_map_iff hA_meas.aemeasurable).mpr inferInstance
  have hprobU : IsProbabilityMeasure (P.map U) :=
    (Measure.isProbabilityMeasure_map_iff hU_meas.aemeasurable).mpr inferInstance
  have hf_int : Integrable f ((P.map (A k)).prod (P.map U)) :=
    hmap_prod ▸ (integrable_map_measure hf_meas.stronglyMeasurable.aestronglyMeasurable
      (hA_meas.prodMk hU_meas).aemeasurable).mpr
      (integrable_of_isDecisionVec hIID hk (isDecisionVec_sampleRow hIID hp hk))
  rw [show (∫ ω, sampleRow p (A k ω) (U ω) ∂P) = ∫ z, f z ∂((P.map (A k)).prod (P.map U)) by
    rw [← hmap_prod, integral_map (hA_meas.prodMk hU_meas).aemeasurable
      (hmap_prod ▸ hf_int).aestronglyMeasurable], MeasureTheory.integral_prod f hf_int]
  have hinner : ∀ M : TaskMatrix n, (∫ u, sampleRow p M u ∂(P.map U)) = expectedRow p M :=
    fun M ↦ by
    have hnull : (P.map U) (Set.Ico (0 : ℝ) 1)ᶜ = 0 := by
      rw [Measure.map_apply hU_meas measurableSet_Ico.compl,
        hU_unif.measure_preimage measurableSet_Ico.compl]
      have hinter : Set.Icc (0 : ℝ) 1 ∩ (Set.Ico (0 : ℝ) 1)ᶜ = {(1 : ℝ)} := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_compl_iff, Set.mem_Ico,
          Set.mem_singleton_iff]
        exact ⟨fun ⟨⟨h0, h1⟩, hc⟩ ↦ le_antisymm h1 (not_lt.mp fun hlt ↦ hc ⟨h0, hlt⟩),
          fun hx ↦ by subst hx; norm_num⟩
      simp [hinter]
    have hterm_r : ∀ r ∈ Finset.range (numRows M),
        Integrable (fun u ↦ (Set.Ico (kernelCumSum p M r) (kernelCumSum p M (r + 1))).indicator
          (fun _ ↦ rowAt M r) u) (P.map U) := fun r _ ↦
      (integrable_const (rowAt M r)).indicator measurableSet_Ico
    simp only [sampleRow]
    rw [integral_add (integrable_finsetSum _ hterm_r)
        ((integrable_const (rowAt M 0)).indicator measurableSet_Ico.compl),
      integral_indicator measurableSet_Ico.compl, setIntegral_const, Measure.real, hnull,
      ENNReal.toReal_zero, zero_smul, add_zero, integral_finsetSum _ hterm_r, expectedRow]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [integral_indicator measurableSet_Ico, setIntegral_const, Measure.real,
      Measure.map_apply hU_meas measurableSet_Ico, hU_unif.measure_preimage measurableSet_Ico]
    have hsub : Set.Icc (0 : ℝ) 1 ∩ Set.Ico (kernelCumSum p M r) (kernelCumSum p M (r + 1)) =
        Set.Ico (kernelCumSum p M r) (kernelCumSum p M (r + 1)) :=
      Set.inter_eq_right.mpr fun _ hx ↦ ⟨(Finset.sum_nonneg fun j _ ↦ hp.nonneg j M).trans hx.1,
        hx.2.le.trans (hp.sum_eq_one M ▸ Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (Nat.succ_le_of_lt (Finset.mem_range.mp hr)))
          fun j _ _ ↦ hp.nonneg j M)⟩
    rw [hsub, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, div_one, Real.volume_Ico,
      show kernelCumSum p M (r + 1) - kernelCumSum p M r = p r M by
        simp [kernelCumSum, Finset.sum_range_succ],
      ENNReal.toReal_ofReal (hp.nonneg r M)]
  simp only [f, hinner]
  exact integral_map hA_meas.aemeasurable
    (measurable_expectedRow hp).stronglyMeasurable.aestronglyMeasurable

private lemma exists_rowProbKernel_of_isDecisionVec
    (hIID : IsIIDRenewalSeq P tMin tMax rMax c yMin yMax A U)
    {k : ℕ} (hk : 1 ≤ k) {V : Ω → EuclideanSpace ℝ (Fin (n + 2))} (hV : IsDecisionVec A k V) :
    ∃ p : ℕ → TaskMatrix n → ℝ, IsRowProbKernel p ∧
      (∫ ω, V ω ∂P) = ∫ ω, expectedRow p (A k ω) ∂P := by
  have hA_meas := (isIIDRenewalSeq_iff.mp hIID).2.1 k hk
  rcases isDecisionVec_iff.mp hV with ⟨hV_meas, hV_row⟩
  have hmAk_le : MeasurableSpace.comap (A k) inferInstance ≤ mΩ := hA_meas.comap_le
  let selEvent : ℕ → Set Ω := fun r ↦ {ω | r < numRows (A k ω) ∧ rowAt (A k ω) r = V ω ∧
    ∀ j ∈ Finset.range r, rowAt (A k ω) j ≠ V ω}
  have hsel_meas : ∀ r : ℕ, MeasurableSet (selEvent r) := fun r ↦ by
    have h3 : {ω : Ω | ∀ j ∈ Finset.range r, rowAt (A k ω) j ≠ V ω} =
        ⋂ j ∈ Finset.range r, {ω : Ω | rowAt (A k ω) j = V ω}ᶜ := by ext ω; simp
    exact ((measurable_numRows.comp hA_meas) measurableSet_Ioi).inter
      ((measurableSet_eq_fun ((measurable_rowAt r).comp hA_meas) hV_meas).inter
        (h3 ▸ Finset.measurableSet_biInter _ fun j _ ↦
          (measurableSet_eq_fun ((measurable_rowAt j).comp hA_meas) hV_meas).compl))
  have hsel_disj : Pairwise fun r₁ r₂ ↦ Disjoint (selEvent r₁) (selEvent r₂) :=
    fun r₁ r₂ hne ↦ Set.disjoint_left.mpr fun ω h₁ h₂ ↦ by
      rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
      · exact h₂.2.2 r₁ (Finset.mem_range.mpr hlt) h₁.2.1
      · exact hne rfl
      · exact h₁.2.2 r₂ (Finset.mem_range.mpr hgt) h₂.2.1
  have hsel_exists : ∀ ω : Ω, ∃ r < numRows (A k ω), ω ∈ selEvent r := fun ω ↦ by
    rcases (mem_rowSet_iff (A k ω) (V ω)).mp (hV_row ω) with ⟨r₀, hr₀⟩
    let S := (Finset.range (numRows (A k ω))).filter fun r ↦ rowAt (A k ω) r = V ω
    have hSne : S.Nonempty := ⟨r₀.1, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by rw [numRows_def]; exact r₀.2), by rw [rowAt_fin, hr₀]⟩⟩
    rcases Finset.mem_filter.mp (S.min'_mem hSne) with ⟨hr_lt, hr_eq⟩
    exact ⟨S.min' hSne, Finset.mem_range.mp hr_lt, Finset.mem_range.mp hr_lt, hr_eq,
      fun j hj hjeq ↦ absurd (S.min'_le j (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr ((Finset.mem_range.mp hj).trans (Finset.mem_range.mp hr_lt)),
          hjeq⟩)) (not_le.mpr (Finset.mem_range.mp hj))⟩
  let I : ℕ → Ω → ℝ := fun r ↦ (selEvent r).indicator 1
  have hI_int : ∀ r : ℕ, Integrable (I r) P := fun r ↦
    (integrable_const (1 : ℝ)).indicator (hsel_meas r)
  let g : ℕ → Ω → ℝ := fun r ↦ P[I r | MeasurableSpace.comap (A k) inferInstance]
  have hfactor : ∀ r : ℕ, ∃ q : TaskMatrix n → ℝ, StronglyMeasurable q ∧ g r = q ∘ A k :=
    fun _ ↦ stronglyMeasurable_condExp.exists_eq_measurable_comp
  choose rawQ hrawQ_meas hrawQ_eq using hfactor
  let qClamp : ℕ → TaskMatrix n → ℝ := fun r M ↦ max (rawQ r M) 0
  have hqClamp_meas : ∀ r : ℕ, Measurable (qClamp r) := fun r ↦
    (hrawQ_meas r).measurable.max measurable_const
  have hqClamp_ae : ∀ r : ℕ, (fun ω ↦ qClamp r (A k ω)) =ᵐ[P] g r := fun r ↦ by
    have hnn : 0 ≤ᵐ[P] g r := condExp_nonneg (Filter.Eventually.of_forall fun ω ↦
      Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
    filter_upwards [hnn] with ω hω0
    have hg_eq : g r ω = rawQ r (A k ω) := congr_fun (hrawQ_eq r) ω
    dsimp only [qClamp]; exact hg_eq ▸ max_eq_left hω0
  let Ssum : TaskMatrix n → ℝ := fun M ↦ ∑ r ∈ Finset.range (numRows M), qClamp r M
  have hSsum_meas : Measurable Ssum := measurable_from_taskMatrix fun m ↦ by
    have h : (fun rows : Fin m.1 → EuclideanSpace ℝ (Fin (n + 2)) ↦ Ssum ⟨m, rows⟩) =
        fun rows ↦ ∑ r ∈ Finset.range m.1, qClamp r ⟨m, rows⟩ := by
      funext rows; simp only [Ssum, numRows_def]
    have hm : Measurable fun rows : Fin m.1 → EuclideanSpace ℝ (Fin (n + 2)) ↦
        (⟨m, rows⟩ : TaskMatrix n) := fun _ hs ↦ MeasurableSpace.measurableSet_iInf.mp hs m
    exact h ▸ Finset.measurable_sum (Finset.range m.1) fun r _ ↦ (hqClamp_meas r).comp hm
  let Fm : ℕ → Set Ω := fun m ↦ (A k) ⁻¹' {M : TaskMatrix n | numRows M = m}
  have hFm_mAk : ∀ m : ℕ, @MeasurableSet Ω (MeasurableSpace.comap (A k) inferInstance) (Fm m) :=
    fun m ↦ ⟨{M | numRows M = m}, measurable_numRows (measurableSet_singleton m), rfl⟩
  have hFm_meas : ∀ m : ℕ, MeasurableSet (Fm m) := fun m ↦ hmAk_le _ (hFm_mAk m)
  have hSsum_ae : ∀ᵐ ω ∂P, Ssum (A k ω) = 1 := by
    have hall : ∀ m : ℕ, ∀ᵐ ω ∂P, ω ∈ Fm m → Ssum (A k ω) = 1 := fun m ↦ by
      have hsum_I : (Fm m).indicator (1 : Ω → ℝ) =
          ∑ r ∈ Finset.range m, (Fm m).indicator (I r) := by
        ext ω; rw [Finset.sum_apply]; by_cases hω : ω ∈ Fm m
        · obtain ⟨r₀, hr₀, hmem₀⟩ := hsel_exists ω
          have hr₀m : r₀ ∈ Finset.range m := Finset.mem_range.mpr (hω ▸ hr₀)
          rw [Set.indicator_of_mem hω, Pi.one_apply,
            Finset.sum_eq_single r₀ (fun r _ hne ↦ ?_) (fun h ↦ absurd hr₀m h),
            Set.indicator_of_mem hω]
          · simp [I, hmem₀]
          · simp [I, hω, show ω ∉ selEvent r from fun hr ↦
              Set.disjoint_left.mp (hsel_disj hne) hr hmem₀]
        · simp [hω]
      have hce_lhs : P[(Fm m).indicator (1 : Ω → ℝ) |
          MeasurableSpace.comap (A k) inferInstance] = (Fm m).indicator 1 :=
        condExp_of_stronglyMeasurable hmAk_le (stronglyMeasurable_const.indicator (hFm_mAk m))
          ((integrable_const (1 : ℝ)).indicator (hFm_meas m))
      have hce_sum := condExp_finsetSum (s := Finset.range m)
        (fun r _ ↦ (hI_int r).indicator (hFm_meas m)) (MeasurableSpace.comap (A k) inferInstance)
      have hce_ind := ae_all_iff.mpr fun r ↦ condExp_indicator (hI_int r) (hFm_mAk m)
      filter_upwards [hce_sum, hce_ind, ae_all_iff.mpr hqClamp_ae] with ω hcs hci hq hωm
      have hm_eq : numRows (A k ω) = m := hωm
      have hl : (1 : ℝ) = P[∑ r ∈ Finset.range m, (Fm m).indicator (I r) |
          MeasurableSpace.comap (A k) inferInstance] ω := by
        simpa [hωm, hsum_I] using (congr_fun hce_lhs ω).symm
      rw [hl, hcs, Finset.sum_apply] at *
      simp only [Ssum, hm_eq]
      exact (Finset.sum_congr rfl fun r _ ↦ hq r).trans
        ((Finset.sum_congr rfl fun r _ ↦ by
          rw [hci r, Set.indicator_of_mem hωm]).symm.trans hl.symm)
    filter_upwards [ae_all_iff.mpr hall] with ω hω using hω (numRows (A k ω)) rfl
  let p : ℕ → TaskMatrix n → ℝ := fun r M ↦
    if Ssum M = 1 then qClamp r M else if r = 0 then 1 else 0
  have hp : IsRowProbKernel p :=
    { measurable := fun r ↦ Measurable.ite
        (hSsum_meas (measurableSet_singleton 1)) (hqClamp_meas r) measurable_const
      nonneg := fun r M ↦ by dsimp [p, qClamp]; split_ifs <;> positivity
      sum_eq_one := fun M ↦ by
        by_cases hS : Ssum M = 1
        · exact (Finset.sum_congr rfl fun r _ ↦ by simp [p, hS]).trans hS
        · rw [Finset.sum_eq_single 0 (fun r _ hr0 ↦ by simp [p, hS, hr0])
            (fun h0 ↦ absurd (Finset.mem_range.mpr (numRows_pos M)) h0)]
          simp [p, hS] }
  refine ⟨p, hp, ?_⟩
  have hp_ae : ∀ r : ℕ, (fun ω ↦ p r (A k ω)) =ᵐ[P] g r := fun r ↦ by
    filter_upwards [hSsum_ae, hqClamp_ae r] with ω hS hq using by simp [p, hS, hq]
  set B := Real.sqrt (tMax ^ 2 + rMax ^ 2 + c ^ 2)
  have hFm_disj : Pairwise fun m₁ m₂ ↦ Disjoint (Fm m₁) (Fm m₂) := fun _ _ hne ↦
    Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (h₁.symm.trans h₂)
  have hFm_univ : (⋃ m : ℕ, Fm m) = Set.univ := by ext ω; simp [Fm]
  rw [← Measure.restrict_univ (μ := P), ← hFm_univ,
    integral_iUnion hFm_meas hFm_disj
      (hFm_univ ▸ (integrable_of_isDecisionVec hIID hk hV).integrableOn),
    integral_iUnion hFm_meas hFm_disj
      (hFm_univ ▸ (integrable_expectedRow hIID hp hk).integrableOn)]
  refine tsum_congr fun m ↦ ?_
  let W : ℕ → Ω → EuclideanSpace ℝ (Fin (n + 2)) :=
    fun r ↦ (Fm m).indicator fun ω ↦ rowAt (A k ω) r
  have hW_mAk : ∀ r : ℕ,
      @StronglyMeasurable Ω _ _ (MeasurableSpace.comap (A k) inferInstance) (W r) := fun r ↦
    ((measurable_rowAt r).comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable.indicator
      (hFm_mAk m)
  have hW_bdd : ∀ r ∈ Finset.range m, ∀ ω : Ω, ‖W r ω‖ ≤ B := fun r hr ω ↦ by
    by_cases hω : ω ∈ Fm m
    · have hm_eq : numRows (A k ω) = m := hω
      dsimp only [W]
      rw [Set.indicator_of_mem hω, rowAt_of_lt (A k ω) (hm_eq ▸ Finset.mem_range.mp hr)]
      exact norm_le_of_isBoundedTaskRow (isIIDRenewalSeq_iff.mp hIID).1
        (isBoundedTaskMatrix_iff.mp ((isIIDRenewalSeq_iff.mp hIID).2.2.2.2.1 k hk ω) _)
    · simp [W, hω, B, Real.sqrt_nonneg]
  have hIW_int : ∀ r ∈ Finset.range m, Integrable (fun ω ↦ I r ω • W r ω) P := fun r hr ↦ by
    have heq : (fun ω ↦ I r ω • W r ω) = (selEvent r).indicator (W r) := by
      funext ω; by_cases hω : ω ∈ selEvent r <;> simp [I, hω]
    exact heq ▸ (Integrable.of_bound ((hW_mAk r).mono hmAk_le).aestronglyMeasurable B
      (Filter.Eventually.of_forall (hW_bdd r hr))).indicator (hsel_meas r)
  have hpW_int : ∀ r ∈ Finset.range m, Integrable (fun ω ↦ p r (A k ω) • W r ω) P := fun r hr ↦
    Integrable.of_bound (((hp.measurable r).comp hA_meas).aestronglyMeasurable.smul
      ((hW_mAk r).mono hmAk_le).aestronglyMeasurable) B <| Filter.Eventually.of_forall fun ω ↦ by
        by_cases hω : ω ∈ Fm m
        · have hm_eq : numRows (A k ω) = m := hω
          have hp1 : p r (A k ω) ≤ 1 := hp.sum_eq_one (A k ω) ▸ Finset.single_le_sum
            (fun j _ ↦ hp.nonneg j (A k ω)) (Finset.mem_range.mpr (hm_eq ▸ Finset.mem_range.mp hr))
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hp.nonneg r (A k ω))]
          nlinarith [hW_bdd r hr ω, norm_nonneg (W r ω), hp.nonneg r (A k ω)]
        · simp [W, hω, B, Real.sqrt_nonneg]
  have hFm_V : (Fm m).indicator V = fun ω ↦ ∑ r ∈ Finset.range m, I r ω • W r ω := by
    funext ω; by_cases hω : ω ∈ Fm m
    · obtain ⟨r₀, hr₀, hmem₀⟩ := hsel_exists ω
      have hr₀m : r₀ ∈ Finset.range m := Finset.mem_range.mpr (hω ▸ hr₀)
      rw [Set.indicator_of_mem hω, Finset.sum_eq_single r₀ (fun r _ hne ↦ ?_)
        (fun h ↦ absurd hr₀m h)]
      · simp [I, W, hω, hmem₀, hmem₀.2.1]
      · simp [I, show ω ∉ selEvent r from fun hr ↦ Set.disjoint_left.mp (hsel_disj hne) hr hmem₀]
    · simp [W, hω]
  have hFm_exp : (Fm m).indicator (fun ω ↦ expectedRow p (A k ω)) =
      fun ω ↦ ∑ r ∈ Finset.range m, p r (A k ω) • W r ω := by
    funext ω; by_cases hω : ω ∈ Fm m
    · have hm_eq : numRows (A k ω) = m := hω
      rw [Set.indicator_of_mem hω, expectedRow, hm_eq]
      exact Finset.sum_congr rfl fun r _ ↦ by simp [W, hω]
    · simp [W, hω]
  rw [← integral_indicator (hFm_meas m), ← integral_indicator (hFm_meas m), hFm_V, hFm_exp,
    integral_finsetSum _ hIW_int, integral_finsetSum _ hpW_int]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [← integral_condExp hmAk_le]
  refine integral_congr_ae ((condExp_smul_of_aestronglyMeasurable_right (hI_int r) (hIW_int r hr)
    (hW_mAk r).aestronglyMeasurable).trans ?_)
  filter_upwards [hp_ae r] with ω hpω using by simp [g, hpω]

/-- The expectation of any decision vector at task $k \ge 1$ lies in $\Gamma$. -/
theorem integral_mem_expectationSet_of_isDecisionVec
    (hIID : IsIIDRenewalSeq P tMin tMax rMax c yMin yMax A U)
    {k : ℕ} (hk : 1 ≤ k) {V : Ω → EuclideanSpace ℝ (Fin (n + 2))} (hV : IsDecisionVec A k V) :
    (∫ ω, V ω ∂P) ∈ expectationSet P A := by
  obtain ⟨p, hp, hVp⟩ := exists_rowProbKernel_of_isDecisionVec hIID hk hV
  refine mem_expectationSet_iff.mpr ⟨fun ω ↦ sampleRow p (A 1 ω) (U ω),
    isDecisionVec_sampleRow hIID hp le_rfl, ?_⟩
  rw [integral_sampleRow_eq_expectedRow hIID hp le_rfl, hVp, integral_expectedRow_eq_one hIID hp hk]

/-- The expectation set $\Gamma$ is convex. -/
theorem convex_expectationSet (hIID : IsIIDRenewalSeq P tMin tMax rMax c yMin yMax A U) :
    Convex ℝ (expectationSet P A) := by
  intro v₁ hv₁ v₂ hv₂ a b ha hb hab
  rcases mem_expectationSet_iff.mp hv₁ with ⟨V₁, hV₁, rfl⟩
  rcases mem_expectationSet_iff.mp hv₂ with ⟨V₂, hV₂, rfl⟩
  obtain ⟨p₁, hp₁, hEq₁⟩ := exists_rowProbKernel_of_isDecisionVec hIID le_rfl hV₁
  obtain ⟨p₂, hp₂, hEq₂⟩ := exists_rowProbKernel_of_isDecisionVec hIID le_rfl hV₂
  let p : ℕ → TaskMatrix n → ℝ := fun r M ↦ a * p₁ r M + b * p₂ r M
  have hp : IsRowProbKernel p :=
    { measurable := fun r ↦ ((hp₁.measurable r).const_mul a).add ((hp₂.measurable r).const_mul b)
      nonneg := fun r M ↦ add_nonneg (mul_nonneg ha (hp₁.nonneg r M))
        (mul_nonneg hb (hp₂.nonneg r M))
      sum_eq_one := fun M ↦ by
        simp only [p, Finset.sum_add_distrib, ← Finset.mul_sum, hp₁.sum_eq_one M, hp₂.sum_eq_one M,
          mul_one, hab] }
  refine mem_expectationSet_iff.mpr ⟨fun ω ↦ sampleRow p (A 1 ω) (U ω),
    isDecisionVec_sampleRow hIID hp le_rfl, ?_⟩
  have hcomb : (fun ω ↦ expectedRow p (A 1 ω)) =
      fun ω ↦ a • expectedRow p₁ (A 1 ω) + b • expectedRow p₂ (A 1 ω) := by
    funext ω; simp only [expectedRow, p, add_smul, mul_smul, Finset.sum_add_distrib,
      ← Finset.smul_sum]
  rw [integral_sampleRow_eq_expectedRow hIID hp le_rfl, hEq₁, hEq₂, hcomb,
    integral_add (f := fun ω ↦ a • expectedRow p₁ (A 1 ω))
      (g := fun ω ↦ b • expectedRow p₂ (A 1 ω)) ((integrable_expectedRow hIID hp₁ le_rfl).smul a)
      ((integrable_expectedRow hIID hp₂ le_rfl).smul b), integral_smul, integral_smul]

/-- The closure $\overline{\Gamma}$ of the expectation set is convex. -/
theorem convex_closure_expectationSet (hIID : IsIIDRenewalSeq P tMin tMax rMax c yMin yMax A U) :
    Convex ℝ (closure (expectationSet P A)) := (convex_expectationSet hIID).closure

/-- Interchanging Bochner expectation with empirical prefix averaging over $m$ tasks. -/
theorem integral_prefixAvg_eq_prefixAvg_integral
    (hIID : IsIIDRenewalSeq P tMin tMax rMax c yMin yMax A U)
    {V : ℕ → Ω → EuclideanSpace ℝ (Fin (n + 2))}
    (hV : ∀ k : ℕ, 1 ≤ k → IsDecisionVec A k (V k)) (m : ℕ) :
    (∫ ω, prefixAvg (fun k ↦ V k ω) m ∂P) = prefixAvg (fun k ↦ ∫ ω, V k ω ∂P) m := by
  simp only [prefixAvg_def]
  rw [integral_smul, integral_finsetSum _ fun k hk ↦
    integrable_of_isDecisionVec hIID (Finset.mem_Ico.mp hk).1 (hV k (Finset.mem_Ico.mp hk).1)]

/-- For any decision sequence and $m \ge 1$, the expected empirical average vector lies in
$\Gamma$. -/
theorem integral_prefixAvg_mem_expectationSet
    (hIID : IsIIDRenewalSeq P tMin tMax rMax c yMin yMax A U)
    {V : ℕ → Ω → EuclideanSpace ℝ (Fin (n + 2))}
    (hV : ∀ k : ℕ, 1 ≤ k → IsDecisionVec A k (V k)) {m : ℕ} (hm : 1 ≤ m) :
    (∫ ω, prefixAvg (fun k ↦ V k ω) m ∂P) ∈ expectationSet P A := by
  rw [integral_prefixAvg_eq_prefixAvg_integral hIID hV m, prefixAvg_def, Finset.smul_sum]
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hsum_w : ∑ _k ∈ Finset.Ico 1 (1 + m), (m : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Nat.card_Ico, add_tsub_cancel_left, nsmul_eq_mul,
      mul_inv_cancel₀ hm_pos.ne']
  exact (convex_expectationSet hIID).sum_mem (fun _ _ ↦ inv_nonneg.mpr hm_pos.le) hsum_w
    fun k hk ↦ integral_mem_expectationSet_of_isDecisionVec hIID (Finset.mem_Ico.mp hk).1
      (hV k (Finset.mem_Ico.mp hk).1)

/-- Stationary randomized realization of any $(t, r, y) \in \Gamma$ at task $k \ge 1$ as a
decision vector measurable in $\sigma(U, A[k])$ and independent of $H[k]$. -/
theorem exists_indep_decisionVec_condExp_eq
    (hIID : IsIIDRenewalSeq P tMin tMax rMax c yMin yMax A U)
    {v : EuclideanSpace ℝ (Fin (n + 2))} (hv : v ∈ expectationSet P A) {k : ℕ} (hk : 1 ≤ k) :
    ∃ VStar : Ω → EuclideanSpace ℝ (Fin (n + 2)),
      IsDecisionVec A k VStar ∧
      @Measurable Ω (EuclideanSpace ℝ (Fin (n + 2)))
        (MeasurableSpace.comap U inferInstance ⊔ MeasurableSpace.comap (A k) inferInstance)
        inferInstance VStar ∧
      Indep (MeasurableSpace.comap VStar inferInstance) (historyMeasurableSpace A k) P ∧
      (∫ ω, VStar ω ∂P) = v ∧ P[VStar | historyMeasurableSpace A k] =ᵐ[P] fun _ ↦ v := by
  rcases mem_expectationSet_iff.mp hv with ⟨V₁, hV₁, hV₁_eq⟩
  obtain ⟨p, hp, hEq₁⟩ := exists_rowProbKernel_of_isDecisionVec hIID le_rfl hV₁
  have hVStar_mUAk : @Measurable Ω (EuclideanSpace ℝ (Fin (n + 2)))
      (MeasurableSpace.comap U inferInstance ⊔ MeasurableSpace.comap (A k) inferInstance)
      inferInstance (fun ω ↦ sampleRow p (A k ω) (U ω)) :=
    @measurable_sampleRow_comp Ω
      (MeasurableSpace.comap U inferInstance ⊔ MeasurableSpace.comap (A k) inferInstance)
      n p hp (A k) U ((Measurable.of_comap_le le_rfl).mono le_sup_right le_rfl)
      ((Measurable.of_comap_le le_rfl).mono le_sup_left le_rfl)
  have hmUAk_le :
      MeasurableSpace.comap U inferInstance ⊔ MeasurableSpace.comap (A k) inferInstance ≤ mΩ :=
    sup_le (isIIDRenewalSeq_iff.mp hIID).2.2.2.2.2.1.comap_le
      ((isIIDRenewalSeq_iff.mp hIID).2.1 k hk).comap_le
  have hind_UAk := indep_comap_U_sup_task_history hIID hk
  have hInt_eq : (∫ ω, sampleRow p (A k ω) (U ω) ∂P) = v := by
    rw [integral_sampleRow_eq_expectedRow hIID hp hk, integral_expectedRow_eq_one hIID hp hk,
      ← hEq₁, hV₁_eq]
  refine ⟨fun ω ↦ sampleRow p (A k ω) (U ω), isDecisionVec_sampleRow hIID hp hk, hVStar_mUAk,
    indep_of_indep_of_le_left hind_UAk hVStar_mUAk.comap_le, hInt_eq, ?_⟩
  simpa [hInt_eq] using MeasureTheory.condExp_indep_eq hmUAk_le
    (historyMeasurableSpace_le (isIIDRenewalSeq_iff.mp hIID).2.1 k)
    hVStar_mUAk.stronglyMeasurable hind_UAk

/-- The set of expectations of decision vectors at any task $k \ge 1$ coincides with $\Gamma$. -/
theorem setOf_isDecisionVec_integral_eq_expectationSet
    (hIID : IsIIDRenewalSeq P tMin tMax rMax c yMin yMax A U) {k : ℕ} (hk : 1 ≤ k) :
    {v | ∃ V : Ω → EuclideanSpace ℝ (Fin (n + 2)), IsDecisionVec A k V ∧ (∫ ω, V ω ∂P) = v} =
      expectationSet P A := by
  ext v; refine ⟨fun ⟨V, hV, hEq⟩ ↦ hEq ▸ integral_mem_expectationSet_of_isDecisionVec hIID hk hV,
    fun hv ↦ ?_⟩
  obtain ⟨VStar, hdec, _, _, hint, _⟩ := exists_indep_decisionVec_condExp_eq hIID hv hk
  exact ⟨VStar, hdec, hint⟩

/-- Under any decision vector at task $k \ge 1$, the conditional expectation given
$\sigma(U, H[k])$ almost surely belongs to $\overline{\Gamma}$. -/
theorem condExp_mem_closure_expectationSet_ae
    (hIID : IsIIDRenewalSeq P tMin tMax rMax c yMin yMax A U)
    {k : ℕ} (hk : 1 ≤ k) {Vk : Ω → EuclideanSpace ℝ (Fin (n + 2))} (hVk : IsDecisionVec A k Vk) :
    ∀ᵐ ω ∂P, P[Vk | causalHistoryMeasurableSpace A U k] ω ∈ closure (expectationSet P A) := by
  have hA_meas := (isIIDRenewalSeq_iff.mp hIID).2.1
  have hmCH_le :=
    causalHistoryMeasurableSpace_le hA_meas (isIIDRenewalSeq_iff.mp hIID).2.2.2.2.2.1 k
  have hmAk_le : MeasurableSpace.comap (A k) inferInstance ≤ mΩ := (hA_meas k hk).comap_le
  have hVk_int := integrable_of_isDecisionVec hIID hk hVk
  have hhalfspace : ∀ (u : EuclideanSpace ℝ (Fin (n + 2))) (q : ℝ),
      (∀ z ∈ closure (expectationSet P A), ⟪u, z⟫ ≤ q) →
      ∀ᵐ ω ∂P, ⟪u, P[Vk | causalHistoryMeasurableSpace A U k] ω⟫ ≤ q := fun u q hq ↦ by
    let Wu : Ω → EuclideanSpace ℝ (Fin (n + 2)) := fun ω ↦ bestRow u (A k ω)
    have hWu_mAk : @Measurable Ω _ (MeasurableSpace.comap (A k) inferInstance) inferInstance Wu :=
      (measurable_bestRow u).comp (Measurable.of_comap_le le_rfl)
    have hWu_dec : IsDecisionVec A k Wu := isDecisionVec_iff.mpr
      ⟨hWu_mAk.mono hmAk_le le_rfl, fun ω ↦ (bestRow_spec u (A k ω)).1⟩
    have hWu_int := integrable_of_isDecisionVec hIID hk hWu_dec
    have hWu_le_q : ⟪u, ∫ ω, Wu ω ∂P⟫ ≤ q :=
      hq _ (subset_closure (integral_mem_expectationSet_of_isDecisionVec hIID hk hWu_dec))
    let Lu : EuclideanSpace ℝ (Fin (n + 2)) →L[ℝ] ℝ := innerSL ℝ u
    have hmono : P[fun ω ↦ ⟪u, Vk ω⟫ | causalHistoryMeasurableSpace A U k] ≤ᵐ[P]
        P[fun ω ↦ ⟪u, Wu ω⟫ | causalHistoryMeasurableSpace A U k] :=
      condExp_mono (Lu.integrable_comp hVk_int) (Lu.integrable_comp hWu_int)
        (Filter.Eventually.of_forall fun ω ↦
          (bestRow_spec u (A k ω)).2 _ ((isDecisionVec_iff.mp hVk).2 ω))
    have hind_eq : P[fun ω ↦ ⟪u, Wu ω⟫ | causalHistoryMeasurableSpace A U k] =ᵐ[P]
        fun _ ↦ ∫ ω, ⟪u, Wu ω⟫ ∂P :=
      MeasureTheory.condExp_indep_eq hmAk_le hmCH_le
        (Lu.continuous.measurable.comp hWu_mAk).stronglyMeasurable
        (indep_causalHistory_task hIID hk).symm
    have hint_Lu : (∫ ω, ⟪u, Wu ω⟫ ∂P) = ⟪u, ∫ ω, Wu ω ∂P⟫ := Lu.integral_comp_comm hWu_int
    filter_upwards [Lu.comp_condExp_comm hVk_int, hmono, hind_eq] with ω hc hm hi
    change ⟪u, P[Vk | causalHistoryMeasurableSpace A U k] ω⟫ =
      P[fun ω ↦ ⟪u, Vk ω⟫ | causalHistoryMeasurableSpace A U k] ω at hc
    linarith [hc, hm, hi, hint_Lu, hWu_le_q]
  obtain ⟨D, hD_cnt, hD_dense⟩ :=
    TopologicalSpace.exists_countable_dense (α := EuclideanSpace ℝ (Fin (n + 2)))
  have : Countable D := hD_cnt.to_subtype
  choose zMax hzMax_mem hzMax_le using fun d : D ↦
    (isCompact_closure_expectationSet hIID).exists_isMaxOn (expectationSet_nonempty hIID).closure
      (innerSL ℝ d.1).continuous.continuousOn
  filter_upwards [ae_all_iff.mpr fun d : D ↦
    hhalfspace d.1 ⟪d.1, zMax d⟫ fun z hz ↦ hzMax_le d hz] with ω hω
  by_contra hnot
  obtain ⟨f, α, hf_lt, hα_lt⟩ := geometric_hahn_banach_closed_point
    (convex_closure_expectationSet hIID) isClosed_closure hnot
  let v : EuclideanSpace ℝ (Fin (n + 2)) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (n + 2)))).symm f
  have hfv : ∀ y, f y = ⟪v, y⟫ := fun y ↦
    (@InnerProductSpace.toDual_symm_apply ℝ (EuclideanSpace ℝ (Fin (n + 2))) _ _ _ _ y f).symm
  obtain ⟨z₀, hz₀_mem, hz₀_max⟩ := (isCompact_closure_expectationSet hIID).exists_isMaxOn
    (expectationSet_nonempty hIID).closure (innerSL ℝ v).continuous.continuousOn
  set x := P[Vk | causalHistoryMeasurableSpace A U k] ω
  have hgap : 0 < ⟪v, x⟫ - ⟪v, z₀⟫ := by
    have h1 := hf_lt z₀ hz₀_mem; rw [hfv] at h1 hα_lt; linarith
  set R := ‖x‖ + Real.sqrt (tMax ^ 2 + rMax ^ 2 + c ^ 2) + 1
  have hR_pos : 0 < R := by have := norm_nonneg x; dsimp [R]; positivity
  obtain ⟨d, hd_ball, hdD⟩ := Metric.dense_iff.mp hD_dense v ((⟪v, x⟫ - ⟪v, z₀⟫) / R)
    (div_pos hgap hR_pos)
  have hdv : ‖d - v‖ < (⟪v, x⟫ - ⟪v, z₀⟫) / R := by
    simpa [dist_eq_norm] using Metric.mem_ball.mp hd_ball
  let dSub : D := ⟨d, hdD⟩
  have hdiff_lt : ‖x - zMax dSub‖ < R := (norm_sub_le _ _).trans_lt (by
    have := norm_le_of_mem_closure_expectationSet hIID (hzMax_mem dSub); dsimp [R]; linarith)
  have hcs : |⟪d - v, x - zMax dSub⟫| < ⟪v, x⟫ - ⟪v, z₀⟫ :=
    (abs_real_inner_le_norm (d - v) (x - zMax dSub)).trans_lt <| by
      rcases eq_or_lt_of_le (norm_nonneg (x - zMax dSub)) with h0 | hpos
      · rw [← h0, mul_zero]; exact hgap
      · exact (mul_lt_mul'' hdv hdiff_lt (norm_nonneg _) hpos.le).trans_eq
          (div_mul_cancel₀ _ hR_pos.ne')
  have hv_le : ⟪v, zMax dSub⟫ ≤ ⟪v, z₀⟫ := hz₀_max (hzMax_mem dSub)
  have hd_le : ⟪d, x⟫ ≤ ⟪d, zMax dSub⟫ := hω dSub
  linarith [(abs_lt.mp hcs).1, inner_sub_left (𝕜 := ℝ) d v (x - zMax dSub),
    inner_sub_right (𝕜 := ℝ) d x (zMax dSub), inner_sub_right (𝕜 := ℝ) v x (zMax dSub)]

/-- Under any causal decision policy, the Euclidean distance from the empirical average vector to
$\overline{\Gamma}$ converges to $0$ almost surely as $m \to \infty$. -/
theorem ae_tendsto_infDist_prefixAvg_closure_expectationSet
    (hIID : IsIIDRenewalSeq P tMin tMax rMax c yMin yMax A U)
    {V : ℕ → Ω → EuclideanSpace ℝ (Fin (n + 2))} (hV : IsCausalDecisionPolicy A U V) :
    ∀ᵐ ω ∂P, Tendsto
      (fun m : ℕ ↦ Metric.infDist (prefixAvg (fun k ↦ V k ω) m) (closure (expectationSet P A)))
      atTop (𝓝 0) := by
  have hA_meas := (isIIDRenewalSeq_iff.mp hIID).2.1
  have hU_meas := (isIIDRenewalSeq_iff.mp hIID).2.2.2.2.2.1
  let ℱ := causalHistoryFiltration A U hA_meas hU_meas
  have hV_dec : ∀ k : ℕ, 1 ≤ k → IsDecisionVec A k (V k) := fun k hk ↦ by
    rcases isCausalDecisionPolicy_iff.mp hV k hk with ⟨hm, hrow⟩
    exact isDecisionVec_iff.mpr
      ⟨hm.mono (causalHistoryMeasurableSpace_le hA_meas hU_meas (k + 1)) le_rfl, hrow⟩
  let d : ℕ → Ω → EuclideanSpace ℝ (Fin (n + 2)) :=
    fun j ω ↦ V (j + 1) ω - P[V (j + 1) | ℱ j] ω
  set B := Real.sqrt (tMax ^ 2 + rMax ^ 2 + c ^ 2)
  have hd_meas_succ : ∀ j : ℕ, StronglyMeasurable[ℱ (j + 1)] (d j) := fun j ↦ by
    have hVj : Measurable[ℱ (j + 1)] (V (j + 1)) := by
      rw [causalHistoryFiltration_apply]
      exact (isCausalDecisionPolicy_iff.mp hV (j + 1) (by omega)).1
    exact hVj.stronglyMeasurable.sub (stronglyMeasurable_condExp.mono (ℱ.mono (Nat.le_succ j)))
  have hd_bdd : ∀ j : ℕ, ∀ᵐ ω ∂P, ‖d j ω‖ ≤ 2 * B := fun j ↦ by
    have hV_bdd : ∀ ω : Ω, ‖V (j + 1) ω‖ ≤ B := fun ω ↦
      norm_le_of_isBoundedTaskRow (isIIDRenewalSeq_iff.mp hIID).1
        (isBoundedTaskRow_of_isDecisionVec hIID (by omega) (hV_dec (j + 1) (by omega)) ω)
    filter_upwards [ae_bdd_norm_condExp_of_ae_bdd_norm (Filter.Eventually.of_forall hV_bdd)]
      with ω hcω using (norm_sub_le _ _).trans (by linarith [hV_bdd ω])
  have hd_L2 : ∀ j : ℕ, MemLp (d j) 2 P := fun j ↦
    MemLp.of_bound ((hd_meas_succ j).mono (ℱ.le (j + 1))).aestronglyMeasurable (2 * B) (hd_bdd j)
  have hd_md : IsMartingaleDifference d ℱ P := isMartingaleDifference_iff.mpr
    ⟨hd_meas_succ, fun j ↦ (hd_L2 j).integrable one_le_two, fun j ↦ by
      refine (condExp_sub (integrable_of_isDecisionVec hIID (by omega) (hV_dec (j + 1) (by omega)))
        integrable_condExp (ℱ j)).trans ?_
      rw [condExp_of_stronglyMeasurable (ℱ.le j) stronglyMeasurable_condExp integrable_condExp]
      exact Filter.Eventually.of_forall fun _ ↦ sub_self _⟩
  have hd_sq_bdd : ∃ C : ℝ, ∀ j : ℕ, ∫ ω, ‖d j ω‖ ^ 2 ∂P ≤ C := ⟨(2 * B) ^ 2, fun j ↦ by
    simpa using integral_mono_ae (hd_L2 j).integrable_norm_pow' (integrable_const ((2 * B) ^ 2))
      ((hd_bdd j).mono fun ω hω ↦ sq_le_sq' (by linarith [norm_nonneg (d j ω)]) hω)⟩
  have hcond_mem : ∀ᵐ ω ∂P, ∀ j : ℕ, P[V (j + 1) | ℱ j] ω ∈ closure (expectationSet P A) :=
    ae_all_iff.mpr fun j ↦ by
      rw [causalHistoryFiltration_apply]
      exact condExp_mem_closure_expectationSet_ae hIID (by omega) (hV_dec (j + 1) (by omega))
  filter_upwards [hd_md.ae_tendsto_inv_succ_smul_martingaleSum_zero hd_L2 hd_sq_bdd, hcond_mem]
    with ω hω_slln hω_mem
  have hscale : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1) / (m : ℝ)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun m : ℕ ↦ 1 + (m : ℝ)⁻¹) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    rw [add_zero] at h1; refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
  have havg_d : Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹ • martingaleSum d m ω) atTop (𝓝 0) := by
    have hsmul := hscale.smul hω_slln; rw [one_smul] at hsmul; refine hsmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have : (m : ℝ) + 1 ≠ 0 := by positivity
    rw [smul_smul]; congr 1; field_simp
  refine squeeze_zero_norm' ?_ (tendsto_norm_zero.comp havg_d)
  filter_upwards [eventually_ge_atTop 1] with m hm
  rw [Real.norm_of_nonneg Metric.infDist_nonneg]
  let cAvg := (m : ℝ)⁻¹ • ∑ j ∈ Finset.range m, P[V (j + 1) | ℱ j] ω
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hcAvg_mem : cAvg ∈ closure (expectationSet P A) := by
    have hsum_w : ∑ _j ∈ Finset.range m, (m : ℝ)⁻¹ = 1 := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_inv_cancel₀ hm_pos.ne']
    change (m : ℝ)⁻¹ • ∑ j ∈ Finset.range m, P[V (j + 1) | ℱ j] ω ∈ _; rw [Finset.smul_sum]
    exact (convex_closure_expectationSet hIID).sum_mem (fun _ _ ↦ inv_nonneg.mpr hm_pos.le)
      hsum_w fun j _ ↦ hω_mem j
  refine (Metric.infDist_le_dist_of_mem hcAvg_mem).trans ?_; rw [dist_eq_norm]
  have hdiff : prefixAvg (fun k ↦ V k ω) m - cAvg = (m : ℝ)⁻¹ • martingaleSum d m ω := by
    rw [prefixAvg_def, martingaleSum_def]
    have hreindex : (∑ k ∈ Finset.Ico 1 (1 + m), V k ω) = ∑ j ∈ Finset.range m, V (j + 1) ω :=
      Finset.sum_bij (fun k _ ↦ k - 1)
        (fun k hk ↦ by have := Finset.mem_Ico.mp hk; exact Finset.mem_range.mpr (by omega))
        (fun k₁ hk₁ k₂ hk₂ h ↦ by
          have := Finset.mem_Ico.mp hk₁; have := Finset.mem_Ico.mp hk₂; omega)
        (fun j hj ↦ ⟨j + 1, Finset.mem_Ico.mpr ⟨by omega,
          by have := Finset.mem_range.mp hj; omega⟩, by omega⟩)
        (fun k hk ↦ by have := (Finset.mem_Ico.mp hk).1; congr 1; omega)
    rw [hreindex, ← smul_sub, ← Finset.sum_sub_distrib]
  exact le_of_eq (congr_arg norm hdiff)

/-- If the deterministic problem is feasible, it attains an optimal solution
$w^* \in \overline{\Gamma}$. -/
theorem exists_isDetOptimal_of_exists_isDetFeasible
    (hIID : IsIIDRenewalSeq P tMin tMax rMax c yMin yMax A U)
    (hfeas : ∃ w, IsDetFeasible (expectationSet P A) w) :
    ∃ wStar, IsDetOptimal (expectationSet P A) wStar := by
  have hS_closed : IsClosed {w | IsDetFeasible (expectationSet P A) w} := by
    have hS_eq : {w | IsDetFeasible (expectationSet P A) w} =
        closure (expectationSet P A) ∩ ⋂ i : Fin n, {w | vecPen w i ≤ 0} := by
      ext w; simp [isDetFeasible_iff]
    exact hS_eq ▸ isClosed_closure.inter (isClosed_iInter fun i ↦
      isClosed_le ((EuclideanSpace.proj i).continuous.comp continuous_vecPen) continuous_const)
  have htMin : 0 < tMin := (isBoundConstants_iff.mp (isIIDRenewalSeq_iff.mp hIID).1).1
  obtain ⟨wStar, hwStar_mem, hwStar_max⟩ :=
    ((isCompact_closure_expectationSet hIID).of_isClosed_subset hS_closed
      fun _ hw ↦ (isDetFeasible_iff.mp hw).1).exists_isMaxOn hfeas
      (continuous_vecRew.continuousOn.div continuous_vecDur.continuousOn fun _ hw ↦
        (htMin.trans_le
          (vecDur_mem_Icc_of_mem_closure_expectationSet hIID (isDetFeasible_iff.mp hw).1).1).ne')
  exact ⟨wStar, isDetOptimal_iff.mpr ⟨hwStar_mem, fun _ hw ↦ hwStar_max hw⟩⟩

private lemma exists_causalPolicy_tendsto_of_mem_closure
    (hIID : IsIIDRenewalSeq P tMin tMax rMax c yMin yMax A U)
    {w : EuclideanSpace ℝ (Fin (n + 2))} (hw : w ∈ closure (expectationSet P A)) :
    ∃ V : ℕ → Ω → EuclideanSpace ℝ (Fin (n + 2)), IsCausalDecisionPolicy A U V ∧
      (∀ k : ℕ, 1 ≤ k → IsDecisionVec A k (V k)) ∧
      Tendsto (fun m : ℕ ↦ ∫ ω, prefixAvg (fun k ↦ V k ω) m ∂P) atTop (𝓝 w) := by
  have happrox : ∀ k : ℕ, ∃ v ∈ expectationSet P A, ‖v - w‖ ≤ (1 / 2 : ℝ) ^ k := fun k ↦ by
    obtain ⟨v, hv, hdist⟩ := Metric.mem_closure_iff.mp hw ((1 / 2 : ℝ) ^ k) (by positivity)
    rw [dist_comm, dist_eq_norm] at hdist; exact ⟨v, hv, hdist.le⟩
  choose v hv_mem hv_norm using happrox
  choose Vsucc hVsucc_dec hVsucc_meas _ hVsucc_int _ using fun j : ℕ ↦
    exists_indep_decisionVec_condExp_eq hIID (hv_mem (j + 1)) (k := j + 1) (by omega)
  let V : ℕ → Ω → EuclideanSpace ℝ (Fin (n + 2)) := fun k ↦ if 1 ≤ k then Vsucc (k - 1) else 0
  have hV_eq : ∀ k : ℕ, 1 ≤ k → V k = Vsucc (k - 1) := fun k hk ↦ by simp [V, hk]
  have hV_dec : ∀ k : ℕ, 1 ≤ k → IsDecisionVec A k (V k) := fun k hk ↦
    hV_eq k hk ▸ (show k - 1 + 1 = k by omega) ▸ hVsucc_dec (k - 1)
  have hV_causal : IsCausalDecisionPolicy A U V := isCausalDecisionPolicy_iff.mpr fun k hk ↦ by
    refine ⟨?_, (isDecisionVec_iff.mp (hV_dec k hk)).2⟩
    have hm := (show k - 1 + 1 = k by omega) ▸ hVsucc_meas (k - 1)
    exact hV_eq k hk ▸ hm.mono (causalHistoryMeasurableSpace_def A U (k + 1) ▸
      sup_le_sup_left (measurable_of_mem_history A hk (Nat.lt_succ_self k)).comap_le _) le_rfl
  refine ⟨V, hV_causal, hV_dec, tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero_norm' ?_
    ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop tendsto_natCast_atTop_atTop))⟩
  filter_upwards [eventually_ge_atTop 1] with m hm
  rw [Real.norm_of_nonneg (norm_nonneg _), integral_prefixAvg_eq_prefixAvg_integral hIID hV_dec m]
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hw_avg : w = (m : ℝ)⁻¹ • ∑ _k ∈ Finset.Ico 1 (1 + m), w := by
    rw [Finset.sum_const, Nat.card_Ico, add_tsub_cancel_left, ← Nat.cast_smul_eq_nsmul ℝ m w,
      smul_smul, inv_mul_cancel₀ hm_pos.ne', one_smul]
  conv_lhs => rw [prefixAvg_def, hw_avg, ← smul_sub, ← Finset.sum_sub_distrib]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hm_pos), div_eq_mul_inv, mul_comm]
  refine mul_le_mul_of_nonneg_right ((norm_sum_le _ _).trans ?_) (inv_nonneg.mpr hm_pos.le)
  have hgeom : ∑ k ∈ Finset.range (1 + m), (1 / 2 : ℝ) ^ k ≤ 2 := by
    have := geom_sum_mul_neg (1 / 2 : ℝ) (1 + m)
    have : 0 ≤ (1 / 2 : ℝ) ^ (1 + m) := by positivity
    linarith
  exact (Finset.sum_le_sum fun k hk ↦ by
    have hk1 := (Finset.mem_Ico.mp hk).1
    rw [hV_eq k hk1, hVsucc_int (k - 1), show k - 1 + 1 = k by omega]; exact hv_norm k).trans
    ((Finset.sum_le_sum_of_subset_of_nonneg
      (fun _ hk ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2)
      fun _ _ _ ↦ by positivity).trans hgeom)

private lemma clm_integral_prefixAvg (hIID : IsIIDRenewalSeq P tMin tMax rMax c yMin yMax A U)
    (L : EuclideanSpace ℝ (Fin (n + 2)) →L[ℝ] ℝ) {V : ℕ → Ω → EuclideanSpace ℝ (Fin (n + 2))}
    (hV : ∀ k : ℕ, 1 ≤ k → IsDecisionVec A k (V k)) (m : ℕ) :
    (∫ ω, prefixAvg (fun k ↦ L (V k ω)) m ∂P) = L (∫ ω, prefixAvg (fun k ↦ V k ω) m ∂P) := by
  have hInt : Integrable (fun ω ↦ prefixAvg (fun k ↦ V k ω) m) P := by
    simp only [prefixAvg_def]
    exact (integrable_finsetSum _ fun k hk ↦ integrable_of_isDecisionVec hIID
      (Finset.mem_Ico.mp hk).1 (hV k (Finset.mem_Ico.mp hk).1)).smul ((m : ℝ)⁻¹)
  rw [← L.integral_comp_comm hInt]; congr with ω; simp [prefixAvg_def, map_sum]

/-- Duration projection commutes with expected empirical prefix averages. -/
theorem integral_prefixAvg_vecDur (hIID : IsIIDRenewalSeq P tMin tMax rMax c yMin yMax A U)
    {V : ℕ → Ω → EuclideanSpace ℝ (Fin (n + 2))}
    (hV : ∀ k : ℕ, 1 ≤ k → IsDecisionVec A k (V k)) (m : ℕ) :
    (∫ ω, prefixAvg (fun k ↦ vecDur (V k ω)) m ∂P) =
      vecDur (∫ ω, prefixAvg (fun k ↦ V k ω) m ∂P) := by
  simpa using clm_integral_prefixAvg hIID (vecDurCLM n) hV m

/-- Reward projection commutes with expected empirical prefix averages. -/
theorem integral_prefixAvg_vecRew (hIID : IsIIDRenewalSeq P tMin tMax rMax c yMin yMax A U)
    {V : ℕ → Ω → EuclideanSpace ℝ (Fin (n + 2))}
    (hV : ∀ k : ℕ, 1 ≤ k → IsDecisionVec A k (V k)) (m : ℕ) :
    (∫ ω, prefixAvg (fun k ↦ vecRew (V k ω)) m ∂P) =
      vecRew (∫ ω, prefixAvg (fun k ↦ V k ω) m ∂P) := by
  simpa using clm_integral_prefixAvg hIID (vecRewCLM n) hV m

/-- Penalty coordinate projection commutes with expected empirical prefix averages. -/
theorem integral_prefixAvg_vecPen (hIID : IsIIDRenewalSeq P tMin tMax rMax c yMin yMax A U)
    {V : ℕ → Ω → EuclideanSpace ℝ (Fin (n + 2))}
    (hV : ∀ k : ℕ, 1 ≤ k → IsDecisionVec A k (V k)) (m : ℕ) (i : Fin n) :
    (∫ ω, prefixAvg (fun k ↦ vecPen (V k ω) i) m ∂P) =
      vecPen (∫ ω, prefixAvg (fun k ↦ V k ω) m ∂P) i := by
  simpa using clm_integral_prefixAvg hIID ((EuclideanSpace.proj i).comp (vecPenCLM n)) hV m

private lemma isDetFeasible_of_subseq_tendsto
    (hIID : IsIIDRenewalSeq P tMin tMax rMax c yMin yMax A U)
    {V : ℕ → Ω → EuclideanSpace ℝ (Fin (n + 2))} (hStoch : IsStochFeasible P A V)
    {σ : ℕ → ℕ} (hσ_mono : StrictMono σ) (hσ_pos : ∀ k, 1 ≤ σ k)
    {w : EuclideanSpace ℝ (Fin (n + 2))} (hw_cl : w ∈ closure (expectationSet P A))
    (hlim : Tendsto (fun k ↦ ∫ ω, prefixAvg (fun j ↦ V j ω) (σ k) ∂P) atTop (𝓝 w)) :
    IsDetFeasible (expectationSet P A) w := by
  rcases isStochFeasible_iff.mp hStoch with ⟨hV_dec, hV_pen⟩
  refine isDetFeasible_iff.mpr ⟨hw_cl, fun i ↦ ?_⟩
  let u : ℕ → ℝ := fun m ↦ ∫ ω, prefixAvg (fun k ↦ vecPen (V k ω) i) m ∂P
  have hu_Icc : ∀ m : ℕ, 1 ≤ m → u m ∈ Set.Icc (-yMin i) (yMax i) := fun m hm ↦ by
    change (∫ ω, prefixAvg (fun k ↦ vecPen (V k ω) i) m ∂P) ∈ _
    rw [integral_prefixAvg_vecPen hIID hV_dec m i]
    exact vecPen_mem_Icc_of_mem_closure_expectationSet hIID
      (subset_closure (integral_prefixAvg_mem_expectationSet hIID hV_dec hm)) i
  have hcont : Continuous fun z : EuclideanSpace ℝ (Fin (n + 2)) ↦ vecPen z i :=
    (EuclideanSpace.proj i).continuous.comp continuous_vecPen
  exact (((hcont.tendsto w).comp hlim).congr fun k ↦
    (integral_prefixAvg_vecPen hIID hV_dec (σ k) i).symm).limsup_eq.symm.trans_le <|
    (hσ_mono.tendsto_atTop.limsup_comp_le_limsup
      (isCoboundedUnder_le_of_eventually_le (map σ atTop) <| eventually_map.mpr <|
        Filter.Eventually.of_forall fun k ↦ (hu_Icc (σ k) (hσ_pos k)).1)
      (cobounded_and_bounded_of_Icc u hu_Icc).2).trans (hV_pen i)

private lemma isStochFeasible_of_tendsto (hIID : IsIIDRenewalSeq P tMin tMax rMax c yMin yMax A U)
    {V : ℕ → Ω → EuclideanSpace ℝ (Fin (n + 2))} (hV_dec : ∀ k, 1 ≤ k → IsDecisionVec A k (V k))
    {w : EuclideanSpace ℝ (Fin (n + 2))} (hw_pen : ∀ i, vecPen w i ≤ 0)
    (hV_lim : Tendsto (fun m : ℕ ↦ ∫ ω, prefixAvg (fun k ↦ V k ω) m ∂P) atTop (𝓝 w)) :
    IsStochFeasible P A V :=
  isStochFeasible_iff.mpr ⟨hV_dec, fun i ↦ by
    have hcont : Continuous fun z : EuclideanSpace ℝ (Fin (n + 2)) ↦ vecPen z i :=
      (EuclideanSpace.proj i).continuous.comp continuous_vecPen
    exact (((hcont.tendsto w).comp hV_lim).congr fun m ↦
      (integral_prefixAvg_vecPen hIID hV_dec m i).symm).limsup_eq.trans_le (hw_pen i)⟩

/-- Equivalence of feasibility between the stochastic renewal problem and the deterministic
linear fractional problem on $\overline{\Gamma}$. -/
theorem isStochFeasible_iff_exists_isDetFeasible
    (hIID : IsIIDRenewalSeq P tMin tMax rMax c yMin yMax A U) :
    (∃ V, IsStochFeasible P A V) ↔ ∃ w, IsDetFeasible (expectationSet P A) w := by
  constructor
  · rintro ⟨V, hStoch⟩
    obtain ⟨w, hw_cl, φ, hφ_mono, hφ_lim⟩ :=
      (isCompact_closure_expectationSet hIID).tendsto_subseq fun m ↦
        subset_closure (integral_prefixAvg_mem_expectationSet hIID
          (isStochFeasible_iff.mp hStoch).1 (m := m + 1) (by omega))
    exact ⟨w, isDetFeasible_of_subseq_tendsto hIID hStoch
      (fun _ _ h ↦ Nat.add_lt_add_right (hφ_mono h) 1) (fun _ ↦ by omega) hw_cl hφ_lim⟩
  · rintro ⟨w, hw⟩
    rcases isDetFeasible_iff.mp hw with ⟨hw_cl, hw_pen⟩
    obtain ⟨V, _, hV_dec, hV_lim⟩ := exists_causalPolicy_tendsto_of_mem_closure hIID hw_cl
    exact ⟨V, isStochFeasible_of_tendsto hIID hV_dec hw_pen hV_lim⟩

/-- Every stochastically feasible policy has asymptotic objective value at most $r^* / t^*$. -/
theorem limsup_stochObj_le_detOptimal (hIID : IsIIDRenewalSeq P tMin tMax rMax c yMin yMax A U)
    {wStar : EuclideanSpace ℝ (Fin (n + 2))} (hOpt : IsDetOptimal (expectationSet P A) wStar)
    {V : ℕ → Ω → EuclideanSpace ℝ (Fin (n + 2))} (hStoch : IsStochFeasible P A V) :
    Filter.limsup (fun m : ℕ ↦
      (∫ ω, prefixAvg (fun k ↦ vecRew (V k ω)) m ∂P) /
      (∫ ω, prefixAvg (fun k ↦ vecDur (V k ω)) m ∂P)) atTop ≤
      vecRew wStar / vecDur wStar := by
  have hV_dec := (isStochFeasible_iff.mp hStoch).1
  have htMin : 0 < tMin := (isBoundConstants_iff.mp (isIIDRenewalSeq_iff.mp hIID).1).1
  let x : ℕ → EuclideanSpace ℝ (Fin (n + 2)) := fun m ↦ ∫ ω, prefixAvg (fun k ↦ V k ω) m ∂P
  let obj : ℕ → ℝ := fun m ↦
    (∫ ω, prefixAvg (fun k ↦ vecRew (V k ω)) m ∂P) /
    (∫ ω, prefixAvg (fun k ↦ vecDur (V k ω)) m ∂P)
  have hobj_eq : ∀ m : ℕ, obj m = vecRew (x m) / vecDur (x m) := fun m ↦ by
    simp only [obj, x, integral_prefixAvg_vecRew hIID hV_dec m,
      integral_prefixAvg_vecDur hIID hV_dec m]
  have hx_cl : ∀ m : ℕ, 1 ≤ m → x m ∈ closure (expectationSet P A) := fun m hm ↦
    subset_closure (integral_prefixAvg_mem_expectationSet hIID hV_dec hm)
  have hobj_cobdd : IsCoboundedUnder (· ≤ ·) atTop obj :=
    isCoboundedUnder_le_of_eventually_le atTop <| eventually_atTop.mpr ⟨1, fun m hm ↦ by
      rw [hobj_eq m]
      exact div_nonneg (vecRew_mem_Icc_of_mem_closure_expectationSet hIID (hx_cl m hm)).1
        (htMin.le.trans (vecDur_mem_Icc_of_mem_closure_expectationSet hIID (hx_cl m hm)).1)⟩
  by_contra hlt; push Not at hlt
  obtain ⟨q, hq_gt, hq_lt⟩ := exists_between hlt
  have hfreq : ∃ᶠ m in atTop, 1 ≤ m ∧ q < obj m :=
    ((Filter.frequently_lt_of_lt_limsup hobj_cobdd hq_lt).and_eventually
      (eventually_ge_atTop 1)).mono fun _ ⟨h1, h2⟩ ↦ ⟨h2, h1⟩
  obtain ⟨ψ, hψ_mono, hψ⟩ := Filter.extraction_of_frequently_atTop hfreq
  obtain ⟨w, hw_cl, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_closure_expectationSet hIID).tendsto_subseq fun k ↦ hx_cl (ψ k) (hψ k).1
  have hw_le := (isDetOptimal_iff.mp hOpt).2 w
    (isDetFeasible_of_subseq_tendsto hIID hStoch (hψ_mono.comp hφ_mono)
      (fun k ↦ (hψ (φ k)).1) hw_cl hφ_lim)
  have hw_dur_ne := (htMin.trans_le (vecDur_mem_Icc_of_mem_closure_expectationSet hIID hw_cl).1).ne'
  have hobj_lim : Tendsto (obj ∘ (ψ ∘ φ)) atTop (𝓝 (vecRew w / vecDur w)) :=
    (((continuous_vecRew.tendsto w).comp hφ_lim).div
      ((continuous_vecDur.tendsto w).comp hφ_lim) hw_dur_ne).congr fun k ↦
      (hobj_eq (ψ (φ k))).symm
  linarith [ge_of_tendsto hobj_lim (Filter.Eventually.of_forall fun k ↦ (hψ (φ k)).2.le)]

/-- Given an optimal solution $w^*$ of the deterministic problem, there exists a causal
stochastically feasible policy whose objective converges to $r^* / t^*$. -/
theorem exists_isStochFeasible_tendsto_detOptimal
    (hIID : IsIIDRenewalSeq P tMin tMax rMax c yMin yMax A U)
    {wStar : EuclideanSpace ℝ (Fin (n + 2))} (hOpt : IsDetOptimal (expectationSet P A) wStar) :
    ∃ V : ℕ → Ω → EuclideanSpace ℝ (Fin (n + 2)), IsCausalDecisionPolicy A U V ∧
      IsStochFeasible P A V ∧ Tendsto (fun m : ℕ ↦
        (∫ ω, prefixAvg (fun k ↦ vecRew (V k ω)) m ∂P) /
        (∫ ω, prefixAvg (fun k ↦ vecDur (V k ω)) m ∂P))
        atTop (𝓝 (vecRew wStar / vecDur wStar)) := by
  rcases isDetFeasible_iff.mp (isDetOptimal_iff.mp hOpt).1 with ⟨hw_cl, hw_pen⟩
  obtain ⟨V, hV_causal, hV_dec, hV_lim⟩ := exists_causalPolicy_tendsto_of_mem_closure hIID hw_cl
  have htMin : 0 < tMin := (isBoundConstants_iff.mp (isIIDRenewalSeq_iff.mp hIID).1).1
  have hdur_ne := (htMin.trans_le (vecDur_mem_Icc_of_mem_closure_expectationSet hIID hw_cl).1).ne'
  exact ⟨V, hV_causal, isStochFeasible_of_tendsto hIID hV_dec hw_pen hV_lim,
    (((continuous_vecRew.tendsto wStar).comp hV_lim).congr fun m ↦
      (integral_prefixAvg_vecRew hIID hV_dec m).symm).div
      (((continuous_vecDur.tendsto wStar).comp hV_lim).congr fun m ↦
        (integral_prefixAvg_vecDur hIID hV_dec m).symm) hdur_ne⟩

/-- Equality of optimal objective values between the stochastic renewal problem and the
deterministic problem on $\overline{\Gamma}$. -/
theorem sSup_stochObj_eq_detOptimal (hIID : IsIIDRenewalSeq P tMin tMax rMax c yMin yMax A U)
    {wStar : EuclideanSpace ℝ (Fin (n + 2))} (hOpt : IsDetOptimal (expectationSet P A) wStar) :
    sSup { Filter.limsup (fun m : ℕ ↦
        (∫ ω, prefixAvg (fun k ↦ vecRew (V k ω)) m ∂P) /
        (∫ ω, prefixAvg (fun k ↦ vecDur (V k ω)) m ∂P)) atTop |
      V ∈ {V | IsStochFeasible P A V} } = vecRew wStar / vecDur wStar := by
  refine IsGreatest.csSup_eq ⟨?_, ?_⟩
  · obtain ⟨V, _, hStoch, hlim⟩ := exists_isStochFeasible_tendsto_detOptimal hIID hOpt
    exact ⟨V, hStoch, hlim.limsup_eq⟩
  · rintro _ ⟨V, hStoch, rfl⟩; exact limsup_stochObj_le_detOptimal hIID hOpt hStoch

end RenewalModel

end

end Papers.arxiv_2401_07170
