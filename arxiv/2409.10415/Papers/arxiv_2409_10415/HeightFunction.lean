module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexey Bufetov and Kailun Chen, "Local central limit theorem for Mallows measure",
arXiv:2409.10415 (v1), https://arxiv.org/abs/2409.10415. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
public import PaperLib.GroupTheory.Perm.LehmerCode
public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.MeasureTheory.Measure.Real
public import Papers.arxiv_2409_10415.Mallows
public import Papers.arxiv_2409_10415.QPochhammerBasic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.GroupTheory.Perm.Fin

/-!
# Exact Single-Point Height Function Distribution for the Mallows Measure

This module formalizes Section 3.1 (`\label{def:Height-Function}`, Proposition 3.1
`\label{prop:Height-Function}` / `\label{eq:Height-Function}`, and `\label{eq:inv}`) and Remark 4.10
of Alexey Bufetov and Kailun Chen,
*Local central limit theorem for Mallows measure* (`arXiv:2409.10415v1`). Multi-point height
functions (Section 3.2, Proposition 3.2, and Remark 3.3) are formalized in
`Papers.arxiv_2409_10415.MultiPointHeight`.

## Main declarations

* `Papers.arxiv_2409_10415.heightFun`, `heightFun_def`, `heightFun_inv`, `heightFun_le_left`,
  `heightFun_le_right`, `le_heightFun`, `mallowsMeasure_real_heightFun_eq_zero_of_not_mem`:
  single-point height function $H^{(N)}_{L, K}(w)$, inversion swap identity, and exact support
  bounds $\max\{L + K - N, 0\} \le H^{(N)}_{L, K}(w) \le \min\{L, K\}$.
* `Papers.arxiv_2409_10415.mallowsMeasure_heightFun_inv`,
  `mallowsMeasure_heightFun_swap`: inversion and $(L, K)$-swap symmetry of the single-point
  height distribution.
* `Papers.arxiv_2409_10415.qPochhammer_eq_div_qPochhammerInf`,
  `qPochhammer_self_eq_div_qPochhammerInf`: ratio identity
  $(a; q)_n = (a; q)_\infty / (a q^n; q)_\infty$.
* `Papers.arxiv_2409_10415.wordInvCount`, `sum_pow_wordInvCount_eq_qBinom`,
  `sum_pow_wordInvCount_eq_div_qPochhammer`, `canonicalWordProb_eq_qPochhammer`,
  `prefixHeight`, `heightFun_eq_prefixHeight`, `complementVal_val_lt_iff`,
  `heightInvPoly`, `heightInvPoly_eq`: multiset inversion generating function,
  canonical word probability, prefix/complement slot-counting API, and
  exact inversion-polynomial formula.
* `Papers.arxiv_2409_10415.mallowsMeasure_real_heightFun_eq_qFactorial`,
  `mallowsMeasure_real_heightFun_eq_qPochhammer`,
  `mallowsMeasure_real_heightFun_eq_qPochhammerInf`: Proposition 3.1 and Remark 4.10 expressing
  $\mathcal{M}_N^q(H^{(N)}_{L, K}(w) = s)$
  in $q$-factorial, finite $q$-Pochhammer, and infinite $q$-Pochhammer forms.

## Source correspondence

* Section 3.1: `heightFun`, `mallowsMeasure_heightFun_inv`, `mallowsMeasure_heightFun_swap`,
  `qPochhammer_eq_div_qPochhammerInf`, `canonicalWordProb_eq_qPochhammer`,
  `sum_pow_wordInvCount_eq_div_qPochhammer`, `mallowsMeasure_real_heightFun_eq_qPochhammer`,
  `mallowsMeasure_real_heightFun_eq_qPochhammerInf`.
* Remark 4.10:
  `mallowsMeasure_real_heightFun_eq_qFactorial`.
-/

@[expose] public section

namespace Papers.arxiv_2409_10415

open scoped BigOperators Papers.arxiv_2409_10415
open MeasureTheory Set TauCeti

/-! ### Section 3.1a: Single-Point Height Function and Inversion Symmetry -/

section SinglePointHeight

/-- The single-point height function
$H^{(N)}_{L, K}(w) = \#\{i \in \{0, \dots, N - 1\} : i < L \text{ and } w(i) < K\}$
of a permutation `w` on `Fin N`. -/
def heightFun (L K : ℕ) {N : ℕ} (w : Equiv.Perm (Fin N)) : ℕ :=
  (Finset.univ.filter fun i : Fin N ↦ i.val < L ∧ (w i).val < K).card

/-- Definitional unfolding of `heightFun`. -/
theorem heightFun_def (L K : ℕ) {N : ℕ} (w : Equiv.Perm (Fin N)) :
    heightFun L K w = (Finset.univ.filter fun i : Fin N ↦ i.val < L ∧ (w i).val < K).card := rfl

/-- Taking the inverse permutation swaps the parameters `(L, K)` of `heightFun`:
$H^{(N)}_{L, K}(w^{-1}) = H^{(N)}_{K, L}(w)$. -/
@[simp, grind =]
theorem heightFun_inv (L K : ℕ) {N : ℕ} (w : Equiv.Perm (Fin N)) :
    heightFun L K w⁻¹ = heightFun K L w := by
  rw [heightFun_def, heightFun_def]
  refine Finset.card_bij (fun i _ ↦ w⁻¹ i)
    (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ w⁻¹.injective h) (fun j hj ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact ⟨hi.2, by simpa using hi.1⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact ⟨w j, ⟨hj.2, by simpa using hj.1⟩, w.symm_apply_apply j⟩

/-- Upper bound $H^{(N)}_{L, K}(w) \le L$. -/
theorem heightFun_le_left (L K : ℕ) {N : ℕ} (w : Equiv.Perm (Fin N)) :
    heightFun L K w ≤ L := by
  rw [heightFun_def]
  calc
    (Finset.univ.filter fun i : Fin N ↦ i.val < L ∧ (w i).val < K).card
        ≤ (Finset.univ.filter fun i : Fin N ↦ i.val < L).card :=
          Finset.card_le_card fun i hi ↦
            Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2.1⟩
    _ = min N L := Fin.card_filter_val_lt
    _ ≤ L := Nat.min_le_right N L

/-- Upper bound $H^{(N)}_{L, K}(w) \le K$. -/
theorem heightFun_le_right (L K : ℕ) {N : ℕ} (w : Equiv.Perm (Fin N)) :
    heightFun L K w ≤ K := by
  rw [← heightFun_inv K L w]
  exact heightFun_le_left K L w⁻¹

/-- Lower bound $L + K - N \le H^{(N)}_{L, K}(w)$ when $L \le N$ and $K \le N$. -/
theorem le_heightFun {L K N : ℕ} (hL : L ≤ N) (hK : K ≤ N) (w : Equiv.Perm (Fin N)) :
    L + K - N ≤ heightFun L K w := by
  let A : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦ i.val < L
  let B : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦ (w i).val < K
  have hA : A.card = L := by
    rw [show A.card = min N L from Fin.card_filter_val_lt, Nat.min_eq_right hL]
  have hB : B.card = K := by
    have hbij : B.card = (Finset.univ.filter fun j : Fin N ↦ j.val < K).card := by
      refine Finset.card_bij (fun i _ ↦ w i)
        (fun i hi ↦ by
          simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi)
        (fun _ _ _ _ h ↦ w.injective h)
        (fun j hj ↦ ⟨w⁻¹ j, by
          simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; simpa using hj,
          w.apply_symm_apply j⟩)
    rw [hbij, Fin.card_filter_val_lt, Nat.min_eq_right hK]
  have hAB : A ∩ B = Finset.univ.filter fun i : Fin N ↦ i.val < L ∧ (w i).val < K := by
    ext i
    simp [A, B]
  have hunion : (A ∪ B).card ≤ N := by
    simpa [Fintype.card_fin] using (Finset.card_le_univ (A ∪ B))
  have hcap := Finset.card_union_add_card_inter A B
  rw [hA, hB, hAB, ← heightFun_def] at hcap
  omega

/-- Outside the support $\max\{L + K - N, 0\} \le s \le \min\{L, K\}$, the height event
$\{w : H^{(N)}_{L, K}(w) = s\}$ has Mallows probability `0`. -/
theorem mallowsMeasure_real_heightFun_eq_zero_of_not_mem (q : ℝ) {L K N s : ℕ}
    (hL : L ≤ N) (hK : K ≤ N) (hs : ¬ (L + K - N ≤ s ∧ s ≤ min L K)) :
    (mallowsMeasure q N).real {w | heightFun L K w = s} = 0 := by
  have hemp : ({w : Equiv.Perm (Fin N) | heightFun L K w = s} : Set (Equiv.Perm (Fin N))) = ∅ := by
    ext w
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
    intro hw
    have h1 := le_heightFun hL hK w
    have h2 := heightFun_le_left L K w
    have h3 := heightFun_le_right L K w
    omega
  simp [hemp]

/-- Inversion symmetry of the height distribution: the Mallows probability of
$H^{(N)}_{L, K}(w) = s$ equals that of $H^{(N)}_{L, K}(w^{-1}) = s$. -/
theorem mallowsMeasure_heightFun_inv {q : ℝ} (hq0 : 0 ≤ q) (N L K s : ℕ) :
    (mallowsMeasure q N).real {w | heightFun L K w = s} =
      (mallowsMeasure q N).real {w | heightFun L K w⁻¹ = s} := by
  rw [mallowsMeasure_real_set hq0 N, mallowsMeasure_real_set hq0 N]
  refine Finset.sum_bij (fun w _ ↦ w⁻¹)
    (fun w hw ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, mem_ofPred_eq, true_and, inv_inv] at hw ⊢
      exact hw)
    (fun _ _ _ _ h ↦ inv_injective h)
    (fun w hw ↦ ⟨w⁻¹, by
      simp only [Finset.mem_filter, Finset.mem_univ, mem_ofPred_eq, true_and] at hw ⊢
      exact hw, inv_inv w⟩)
    (fun w _ ↦ (mallowsWeight_inv q w).symm)

/-- Parameter-swap symmetry of the height distribution: the Mallows probability of
$H^{(N)}_{L, K}(w) = s$ equals that of $H^{(N)}_{K, L}(w) = s$. -/
theorem mallowsMeasure_heightFun_swap {q : ℝ} (hq0 : 0 ≤ q) (N L K s : ℕ) :
    (mallowsMeasure q N).real {w | heightFun L K w = s} =
      (mallowsMeasure q N).real {w | heightFun K L w = s} := by
  rw [mallowsMeasure_heightFun_inv hq0]
  simp_rw [heightFun_inv]

end SinglePointHeight

/-! ### Section 3.1b: Finite and Infinite $q$-Pochhammer Ratio Identity -/

section QPochhammerRatio

/-- Finite-to-infinite $q$-Pochhammer ratio identity:
$(a; q)_n = (a; q)_\infty / (a q^n; q)_\infty$ for $0 \le q < 1$ and $a q^n < 1$. -/
theorem qPochhammer_eq_div_qPochhammerInf {a q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) {n : ℕ}
    (ha : a * q ^ n < 1) :
    QAnalogue.qPochhammer a q n =
      TauCeti.qPochhammerInf a q / TauCeti.qPochhammerInf (a * q ^ n) q := by
  have hq_norm : ‖q‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hq0]
    exact hq1
  have hpos : 0 < TauCeti.qPochhammerInf (a * q ^ n) q :=
    qPochhammerInf_pos_of_lt_one ha ⟨hq0, hq1⟩
  have hmul : TauCeti.qPochhammerInf a q =
      TauCeti.qPochhammer a q n * TauCeti.qPochhammerInf (a * q ^ n) q :=
    TauCeti.qPochhammerInf_eq_qPochhammer_mul hq_norm a n
  have hbridge : QAnalogue.qPochhammer a q n = TauCeti.qPochhammer a q n := rfl
  rw [hbridge, hmul, mul_div_cancel_right₀ _ hpos.ne']

/-- Specialization of `qPochhammer_eq_div_qPochhammerInf` at $a = q$:
$(q; q)_n = (q; q)_\infty / (q^{n + 1}; q)_\infty$ for $0 \le q < 1$. -/
theorem qPochhammer_self_eq_div_qPochhammerInf {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (n : ℕ) :
    QAnalogue.qPochhammer q q n =
      TauCeti.qPochhammerInf q q / TauCeti.qPochhammerInf (q ^ (n + 1)) q := by
  have ha : q * q ^ n < 1 := by
    rw [← pow_succ']
    exact pow_lt_one₀ hq0 hq1 (Nat.succ_ne_zero n)
  rw [qPochhammer_eq_div_qPochhammerInf hq0 hq1 ha, pow_succ']

end QPochhammerRatio

/-! ### Section 3.1c: $q$-Combinatorics, Proposition 3.1, and Remark 4.10 -/

section SinglePointFormula

/-- Number of inversions `(i, j)` with `i < j`, `v i = false` ($\beta$), and `v j = true`
($\alpha$) in a binary word `v : Fin L → Bool`. -/
def wordInvCount {L : ℕ} (v : Fin L → Bool) : ℕ :=
  ((Finset.univ ×ˢ Finset.univ).filter fun p : Fin L × Fin L ↦
    p.1 < p.2 ∧ v p.1 = false ∧ v p.2 = true).card

/-- Definitional unfolding of `wordInvCount`. -/
theorem wordInvCount_def {L : ℕ} (v : Fin L → Bool) :
    wordInvCount v =
      ((Finset.univ ×ˢ Finset.univ).filter fun p : Fin L × Fin L ↦
        p.1 < p.2 ∧ v p.1 = false ∧ v p.2 = true).card := rfl

private lemma wordInvCount_cons_true {L : ℕ} (v : Fin L → Bool) :
    wordInvCount (Fin.cons true v) = wordInvCount v := by
  rw [wordInvCount_def, wordInvCount_def]
  refine Finset.card_bij (fun p _ ↦ (p.1.pred (by
      intro h0
      have hp := (Finset.mem_filter.mp ‹_›).2
      simp [h0] at hp), p.2.pred (by
      intro h0
      have hp := (Finset.mem_filter.mp ‹_›).2
      have hlt : (0 : Fin (L + 1)) < p.2 := lt_of_le_of_lt (Fin.zero_le p.1) hp.1
      exact hlt.ne' h0))) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp ⊢
    rcases hp with ⟨hlt, h1, h2⟩
    have hp1 : p.1 ≠ 0 := by intro h0; simp [h0] at h1
    have hp2 : p.2 ≠ 0 := (lt_of_le_of_lt (Fin.zero_le p.1) hlt).ne'
    refine ⟨Fin.pred_lt_pred_iff.mpr hlt, ?_, ?_⟩
    · rw [← Fin.succ_pred p.1 hp1, Fin.cons_succ] at h1; exact h1
    · rw [← Fin.succ_pred p.2 hp2, Fin.cons_succ] at h2; exact h2
  · intro p₁ hp₁ p₂ hp₂ heq
    have hp1_1 : p₁.1 ≠ 0 := by
      intro h0; have := (Finset.mem_filter.mp hp₁).2; simp [h0] at this
    have hp2_1 : p₂.1 ≠ 0 := by
      intro h0; have := (Finset.mem_filter.mp hp₂).2; simp [h0] at this
    have hp1_2 : p₁.2 ≠ 0 :=
      (lt_of_le_of_lt (Fin.zero_le p₁.1) (Finset.mem_filter.mp hp₁).2.1).ne'
    have hp2_2 : p₂.2 ≠ 0 :=
      (lt_of_le_of_lt (Fin.zero_le p₂.1) (Finset.mem_filter.mp hp₂).2.1).ne'
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    dsimp only at h1 h2
    exact Prod.ext (Fin.pred_inj.mp h1) (Fin.pred_inj.mp h2)
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hq ⊢
    refine ⟨(q.1.succ, q.2.succ), ⟨Fin.succ_lt_succ_iff.mpr hq.1, hq.2.1, hq.2.2⟩, ?_⟩
    ext <;> simp

private lemma wordInvCount_cons_false {L : ℕ} (v : Fin L → Bool) :
    wordInvCount (Fin.cons false v) =
      (Finset.univ.filter fun j : Fin L ↦ v j = true).card + wordInvCount v := by
  rw [wordInvCount_def, wordInvCount_def]
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ ×ˢ Finset.univ).filter fun p : Fin (L + 1) × Fin (L + 1) ↦
      p.1 < p.2 ∧ @Fin.cons L (fun _ ↦ Bool) false v p.1 = false ∧
        @Fin.cons L (fun _ ↦ Bool) false v p.2 = true)
    (fun p : Fin (L + 1) × Fin (L + 1) ↦ p.1 = 0)
  rw [← hsplit]
  congr 1
  · refine Finset.card_bij (fun p _ ↦ p.2.pred (by
        have hp := (Finset.mem_filter.mp ‹_›).1
        have hlt := (Finset.mem_filter.mp hp).2.1
        exact (lt_of_le_of_lt (Fin.zero_le p.1) hlt).ne')) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp ⊢
      rcases hp with ⟨⟨hlt, _, h2⟩, hp0⟩
      have hp2 : p.2 ≠ 0 := (lt_of_le_of_lt (Fin.zero_le p.1) hlt).ne'
      rw [← Fin.succ_pred p.2 hp2, Fin.cons_succ] at h2; exact h2
    · intro p₁ hp₁ p₂ hp₂ heq
      have hp1_0 : p₁.1 = 0 := (Finset.mem_filter.mp hp₁).2
      have hp2_0 : p₂.1 = 0 := (Finset.mem_filter.mp hp₂).2
      exact Prod.ext (hp1_0.trans hp2_0.symm) (Fin.pred_inj.mp heq)
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine ⟨(0, j.succ), ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, Fin.cons_zero,
        Fin.cons_succ, hj, and_self, and_true, true_and]
      exact Fin.succ_pos j
  · refine Finset.card_bij (fun p hp ↦ (p.1.pred (by
        exact (Finset.mem_filter.mp hp).2), p.2.pred (by
        have hlt := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1
        exact (lt_of_le_of_lt (Fin.zero_le p.1) hlt).ne'))) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp ⊢
      rcases hp with ⟨⟨hlt, h1, h2⟩, hp1⟩
      have hp2 : p.2 ≠ 0 := (lt_of_le_of_lt (Fin.zero_le p.1) hlt).ne'
      refine ⟨Fin.pred_lt_pred_iff.mpr hlt, ?_, ?_⟩
      · rw [← Fin.succ_pred p.1 hp1, Fin.cons_succ] at h1; exact h1
      · rw [← Fin.succ_pred p.2 hp2, Fin.cons_succ] at h2; exact h2
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      dsimp only at h1 h2
      exact Prod.ext (Fin.pred_inj.mp h1) (Fin.pred_inj.mp h2)
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hq
      refine ⟨(q.1.succ, q.2.succ), ?_, by ext <;> simp⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, Fin.succ_lt_succ_iff,
        hq.1, Fin.cons_succ, hq.2.1, hq.2.2, and_self, Fin.succ_ne_zero, not_false_eq_true]

private lemma card_true_cons {L : ℕ} (b : Bool) (v : Fin L → Bool) :
    (Finset.univ.filter fun i : Fin (L + 1) ↦
      @Fin.cons L (fun _ ↦ Bool) b v i = true).card =
      (if b = true then 1 else 0) +
        (Finset.univ.filter fun i : Fin L ↦ v i = true).card := by
  simp only [Finset.card_filter, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]

/-- MacMahon's multiset inversion generating function: the sum of $q^{\mathrm{inv}(v)}$ over
binary words $v \in \{\alpha, \beta\}^L$ with $s$ copies of $\alpha$ equals the $q$-binomial
coefficient $\begin{bmatrix} L \\ s \end{bmatrix}_q$. -/
theorem sum_pow_wordInvCount_eq_qBinom (q : ℝ) {L s : ℕ} (hs : s ≤ L) :
    (∑ v ∈ Finset.univ.filter (fun v : Fin L → Bool ↦
        (Finset.univ.filter fun i ↦ v i = true).card = s),
      q ^ wordInvCount v) = QAnalogue.qBinom q L s := by
  induction L generalizing s with
  | zero =>
    obtain rfl : s = 0 := Nat.eq_zero_of_le_zero hs
    have hfilt : (Finset.univ.filter fun v : Fin 0 → Bool ↦
        (Finset.univ.filter fun i ↦ v i = true).card = 0) = Finset.univ := by
      ext v; simp
    rw [hfilt, Finset.sum_eq_single (fun _ ↦ false)]
    · simp [wordInvCount_def]
    · intro v _ hv
      exfalso; apply hv; ext i; exact Fin.elim0 i
    · intro h; exact (h (Finset.mem_univ _)).elim
  | succ L ih =>
    cases s with
    | zero =>
      rw [QAnalogue.qBinom_zero_right]
      have hfilt : (Finset.univ.filter fun v : Fin (L + 1) → Bool ↦
          (Finset.univ.filter fun i ↦ v i = true).card = 0) = {fun _ ↦ false} := by
        ext v
        simp [Finset.filter_eq_empty_iff, funext_iff]
      rw [hfilt, Finset.sum_singleton]
      have hinv0 : wordInvCount (fun _ : Fin (L + 1) ↦ false) = 0 := by
        simp [wordInvCount_def]
      rw [hinv0, pow_zero]
    | succ k =>
      rw [QAnalogue.qBinom_succ_succ]
      have hsplit := Finset.sum_filter_add_sum_filter_not
        (Finset.univ.filter fun v : Fin (L + 1) → Bool ↦
          (Finset.univ.filter fun i ↦ v i = true).card = k + 1)
        (fun v : Fin (L + 1) → Bool ↦ v 0 = true)
        (fun v : Fin (L + 1) → Bool ↦ q ^ wordInvCount v)
      rw [← hsplit, add_comm]
      congr 1
      · by_cases hk1 : k + 1 ≤ L
        · have hbij :
              (∑ v ∈ (Finset.univ.filter fun v : Fin (L + 1) → Bool ↦
                  (Finset.univ.filter fun i ↦ v i = true).card = k + 1).filter
                    (fun v ↦ ¬ v 0 = true),
                q ^ wordInvCount v) =
              ∑ u ∈ Finset.univ.filter (fun u : Fin L → Bool ↦
                  (Finset.univ.filter fun i ↦ u i = true).card = k + 1),
                q ^ (k + 1) * q ^ wordInvCount u := by
            refine Finset.sum_bij (fun v _ ↦ Fin.tail v) ?_ ?_ ?_ ?_
            · intro v hv
              simp only [Finset.mem_filter, Finset.mem_univ, Bool.not_eq_true, true_and] at hv ⊢
              have hv0 : v = Fin.cons false (Fin.tail v) := by
                nth_rw 1 [← Fin.cons_self_tail v]; rw [hv.2]
              have hc := card_true_cons false (Fin.tail v)
              rw [← hv0, hv.1] at hc
              simpa using hc.symm
            · intro v₁ hv₁ v₂ hv₂ heq
              have hv₁0 : v₁ 0 = false :=
                Bool.not_eq_true _ |>.mp (Finset.mem_filter.mp hv₁).2
              have hv₂0 : v₂ 0 = false :=
                Bool.not_eq_true _ |>.mp (Finset.mem_filter.mp hv₂).2
              ext i
              refine Fin.cases (hv₁0.trans hv₂0.symm) (fun j ↦ congrFun heq j) i
            · intro u hu
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
              refine ⟨Fin.cons false u, ?_, by ext j; simp⟩
              simp only [Finset.mem_filter, Finset.mem_univ, Fin.cons_zero, Bool.false_eq_true,
                not_false_eq_true, and_true, true_and]
              rw [card_true_cons, hu]; simp
            · intro v hv
              simp only [Finset.mem_filter, Finset.mem_univ, Bool.not_eq_true, true_and] at hv
              have hv0 : v = Fin.cons false (Fin.tail v) := by
                nth_rw 1 [← Fin.cons_self_tail v]; rw [hv.2]
              have hc := card_true_cons false (Fin.tail v)
              rw [← hv0, hv.1] at hc
              simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at hc
              conv_lhs => rw [hv0, wordInvCount_cons_false, ← hc, pow_add]
          rw [hbij, ← Finset.mul_sum, ih hk1]
        · have hle : L < k + 1 := Nat.lt_of_not_ge hk1
          rw [QAnalogue.qBinom_eq_zero_of_lt q hle, mul_zero]
          refine Finset.sum_eq_zero fun v hv ↦ ?_
          exfalso
          simp only [Finset.mem_filter, Finset.mem_univ, Bool.not_eq_true, true_and] at hv
          have hv0 : v = Fin.cons false (Fin.tail v) := by
            nth_rw 1 [← Fin.cons_self_tail v]; rw [hv.2]
          have hc := card_true_cons false (Fin.tail v)
          rw [← hv0, hv.1] at hc
          simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at hc
          have hcard_le : (Finset.univ.filter fun i : Fin L ↦ Fin.tail v i = true).card ≤ L :=
            le_trans (Finset.card_le_univ _) (by simp)
          omega
      · have hbij :
            (∑ v ∈ (Finset.univ.filter fun v : Fin (L + 1) → Bool ↦
                (Finset.univ.filter fun i ↦ v i = true).card = k + 1).filter
                  (fun v ↦ v 0 = true),
              q ^ wordInvCount v) =
            ∑ u ∈ Finset.univ.filter (fun u : Fin L → Bool ↦
                (Finset.univ.filter fun i ↦ u i = true).card = k),
              q ^ wordInvCount u := by
          refine Finset.sum_bij (fun v _ ↦ Fin.tail v) ?_ ?_ ?_ ?_
          · intro v hv
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
            have hv0 : v = Fin.cons true (Fin.tail v) := by
              nth_rw 1 [← Fin.cons_self_tail v]; rw [hv.2]
            have hc := card_true_cons true (Fin.tail v)
            rw [← hv0, hv.1] at hc
            simp only [↓reduceIte] at hc
            omega
          · intro v₁ hv₁ v₂ hv₂ heq
            have hv₁0 : v₁ 0 = true := (Finset.mem_filter.mp hv₁).2
            have hv₂0 : v₂ 0 = true := (Finset.mem_filter.mp hv₂).2
            ext i
            refine Fin.cases (hv₁0.trans hv₂0.symm) (fun j ↦ congrFun heq j) i
          · intro u hu
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
            refine ⟨Fin.cons true u, ?_, by ext j; simp⟩
            simp only [Finset.mem_filter, Finset.mem_univ, Fin.cons_zero, and_true, true_and]
            rw [card_true_cons, hu]; simp [Nat.add_comm]
          · intro v hv
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
            have hv0 : v = Fin.cons true (Fin.tail v) := by
              nth_rw 1 [← Fin.cons_self_tail v]; rw [hv.2]
            conv_lhs => rw [hv0, wordInvCount_cons_true]
        rw [hbij, ih (Nat.le_of_succ_le_succ hs)]

/-- MacMahon's multiset inversion generating function written as a ratio of finite
$q$-Pochhammer symbols $(q; q)_L / ((q; q)_s (q; q)_{L - s})$ for $0 \le q < 1$. -/
theorem sum_pow_wordInvCount_eq_div_qPochhammer {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    {L s : ℕ} (hs : s ≤ L) :
    (∑ v ∈ Finset.univ.filter (fun v : Fin L → Bool ↦
        (Finset.univ.filter fun i ↦ v i = true).card = s),
      q ^ wordInvCount v) =
      QAnalogue.qPochhammer q q L /
        (QAnalogue.qPochhammer q q s * QAnalogue.qPochhammer q q (L - s)) := by
  rw [sum_pow_wordInvCount_eq_qBinom q hs]
  have hq_ne : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.ne'
  have hs_pos : 0 < TauCeti.qPochhammer q q s := qPochhammer_pos hq1 hq0 hq1.le s
  have hLs_pos : 0 < TauCeti.qPochhammer q q (L - s) := qPochhammer_pos hq1 hq0 hq1.le (L - s)
  have h1 := QAnalogue.qBinom_mul_qFactorial_mul_qFactorial q hs
  have hL_p := QAnalogue.qPochhammer_self_eq_one_sub_pow_mul_qFactorial q L
  have hs_p : QAnalogue.qPochhammer q q s = (1 - q) ^ s * QAnalogue.qFactorial q s :=
    QAnalogue.qPochhammer_self_eq_one_sub_pow_mul_qFactorial q s
  have hLs_p : QAnalogue.qPochhammer q q (L - s) =
      (1 - q) ^ (L - s) * QAnalogue.qFactorial q (L - s) :=
    QAnalogue.qPochhammer_self_eq_one_sub_pow_mul_qFactorial q (L - s)
  have hpow : (1 - q) ^ L = (1 - q) ^ s * (1 - q) ^ (L - s) := by
    rw [← pow_add, Nat.add_sub_of_le hs]
  rw [hL_p, hs_p, hLs_p, hpow, ← h1]
  have hs_ne : (1 - q) ^ s * QAnalogue.qFactorial q s ≠ 0 := by
    rw [← hs_p]; exact hs_pos.ne'
  have hLs_ne : (1 - q) ^ (L - s) * QAnalogue.qFactorial q (L - s) ≠ 0 := by
    rw [← hLs_p]; exact hLs_pos.ne'
  have hfs_ne : QAnalogue.qFactorial q s ≠ 0 := right_ne_zero_of_mul hs_ne
  have hfLs_ne : QAnalogue.qFactorial q (L - s) ≠ 0 := right_ne_zero_of_mul hLs_ne
  field_simp [hq_ne, hfs_ne, hfLs_ne]

/-- Product identity expressing the canonical word factor $\alpha^s \beta^{L - s}$ in the
$q$-shuffle construction as a ratio of finite $q$-Pochhammer symbols. -/
theorem canonicalWordProb_eq_qPochhammer {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    {N L K s : ℕ} (hL : L ≤ N) (hK : K ≤ N) (hsL : s ≤ L) (hsK : s ≤ K)
    (hLK : L + K ≤ N + s) :
    (∏ i ∈ Finset.range s, (1 - q ^ (K - i)) / (1 - q ^ (N - i))) *
      (∏ j ∈ Finset.Ico s L, (q ^ (K - s) - q ^ (N - j)) / (1 - q ^ (N - j))) =
      q ^ ((K - s) * (L - s)) *
        (QAnalogue.qPochhammer q q K * QAnalogue.qPochhammer q q (N - K) *
          QAnalogue.qPochhammer q q (N - L)) /
        (QAnalogue.qPochhammer q q (K - s) * QAnalogue.qPochhammer q q (N + s - K - L) *
          QAnalogue.qPochhammer q q N) := by
  have hpos : ∀ m : ℕ, 0 < QAnalogue.qPochhammer q q m := fun m ↦
    qPochhammer_pos hq1 hq0 hq1.le m
  have hprod_desc : ∀ (a b : ℕ), b ≤ a →
      (∏ i ∈ Finset.range b, (1 - q ^ (a - i))) =
        QAnalogue.qPochhammer q q a / QAnalogue.qPochhammer q q (a - b) := by
    intro a b hba
    have hbij : (∏ i ∈ Finset.range b, (1 - q ^ (a - i))) =
        ∏ m ∈ Finset.Ico (a - b) a, (1 - q ^ (m + 1)) := by
      refine Finset.prod_bij (fun i _ ↦ a - 1 - i)
        (fun i hi ↦ Finset.mem_Ico.mpr (by have := Finset.mem_range.mp hi; omega))
        (fun i₁ hi₁ i₂ hi₂ h ↦ by
          have := Finset.mem_range.mp hi₁; have := Finset.mem_range.mp hi₂; omega)
        (fun m hm ↦ ⟨a - 1 - m, Finset.mem_range.mpr (by
          have := Finset.mem_Ico.mp hm; omega), by
          have := Finset.mem_Ico.mp hm; omega⟩)
        (fun i hi ↦ by
          have := Finset.mem_range.mp hi; congr 2; omega)
    have hsplit := Finset.prod_range_mul_prod_Ico (fun m ↦ 1 - q ^ (m + 1)) (Nat.sub_le a b)
    rw [← QAnalogue.qPochhammer_self_eq_prod_range, ← QAnalogue.qPochhammer_self_eq_prod_range]
      at hsplit
    rw [hbij, eq_div_iff (hpos (a - b)).ne', mul_comm, hsplit]
  have hnum1 : (∏ i ∈ Finset.range s, (1 - q ^ (K - i))) =
      QAnalogue.qPochhammer q q K / QAnalogue.qPochhammer q q (K - s) :=
    hprod_desc K s hsK
  have hnum2 : (∏ j ∈ Finset.Ico s L, (q ^ (K - s) - q ^ (N - j))) =
      q ^ ((K - s) * (L - s)) *
        (QAnalogue.qPochhammer q q (N - K) / QAnalogue.qPochhammer q q (N + s - K - L)) := by
    have hfac : (∏ j ∈ Finset.Ico s L, (q ^ (K - s) - q ^ (N - j))) =
        ∏ j ∈ Finset.Ico s L, q ^ (K - s) * (1 - q ^ (N - K + s - j)) := by
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hj' := Finset.mem_Ico.mp hj
      rw [mul_sub, mul_one, ← pow_add]
      congr 2; omega
    rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Ico, ← pow_mul]
    congr 1
    have hshift : (∏ j ∈ Finset.Ico s L, (1 - q ^ (N - K + s - j))) =
        ∏ i ∈ Finset.range (L - s), (1 - q ^ ((N - K) - i)) := by
      refine Finset.prod_bij (fun j _ ↦ j - s)
        (fun j hj ↦ Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hj; omega))
        (fun j₁ hj₁ j₂ hj₂ h ↦ by
          have := Finset.mem_Ico.mp hj₁; have := Finset.mem_Ico.mp hj₂; omega)
        (fun i hi ↦ ⟨s + i, Finset.mem_Ico.mpr (by
          have := Finset.mem_range.mp hi; omega), by omega⟩)
        (fun j hj ↦ by
          have := Finset.mem_Ico.mp hj; congr 2; omega)
    rw [hshift, hprod_desc (N - K) (L - s) (by omega),
      show N - K - (L - s) = N + s - K - L by omega]
  have hden : (∏ i ∈ Finset.range s, (1 - q ^ (N - i))) *
      (∏ j ∈ Finset.Ico s L, (1 - q ^ (N - j))) =
      QAnalogue.qPochhammer q q N / QAnalogue.qPochhammer q q (N - L) := by
    rw [Finset.prod_range_mul_prod_Ico (fun i ↦ 1 - q ^ (N - i)) hsL]
    exact hprod_desc N L hL
  rw [Finset.prod_div_distrib, Finset.prod_div_distrib, div_mul_div_comm, hnum1, hnum2, hden]
  have hne1 : QAnalogue.qPochhammer q q (K - s) ≠ 0 := (hpos _).ne'
  have hne2 : QAnalogue.qPochhammer q q (N + s - K - L) ≠ 0 := (hpos _).ne'
  have hne3 : QAnalogue.qPochhammer q q N ≠ 0 := (hpos _).ne'
  have hne4 : QAnalogue.qPochhammer q q (N - L) ≠ 0 := (hpos _).ne'
  field_simp [hne1, hne2, hne3, hne4]

/-- The inversion generating polynomial
$W(N, K, L, s) = \sum_{w \in S_N : H^{(N)}_{L, K}(w) = s} q^{\mathrm{inv}(w)}$. -/
def heightInvPoly (q : ℝ) (N K L s : ℕ) : ℝ :=
  ∑ w ∈ Finset.univ.filter (fun w : Equiv.Perm (Fin N) ↦ heightFun L K w = s),
    q ^ invCount w

/-- Definitional unfolding of `heightInvPoly`. -/
theorem heightInvPoly_def (q : ℝ) (N K L s : ℕ) :
    heightInvPoly q N K L s =
      ∑ w ∈ Finset.univ.filter (fun w : Equiv.Perm (Fin N) ↦ heightFun L K w = s),
        q ^ invCount w := rfl

/-- Number of prefix indices `i : Fin L` mapped strictly below `K` by a partial permutation
`π : Fin L ↪ Fin N`. -/
def prefixHeight {L N : ℕ} (K : ℕ) (π : Fin L ↪ Fin N) : ℕ :=
  (Finset.univ.filter fun i : Fin L ↦ (π i).val < K).card

/-- Definitional unfolding of `prefixHeight`. -/
theorem prefixHeight_def {L N : ℕ} (K : ℕ) (π : Fin L ↪ Fin N) :
    prefixHeight K π = (Finset.univ.filter fun i : Fin L ↦ (π i).val < K).card := rfl

/-- The single-point height `heightFun L K w` equals `prefixHeight K` of the prefix restriction
`w.restrictPrefix hm`. -/
theorem heightFun_eq_prefixHeight {L N : ℕ} (hm : L ≤ N) (K : ℕ)
    (w : Equiv.Perm (Fin N)) :
    heightFun L K w = prefixHeight K (w.restrictPrefix hm) := by
  rw [heightFun_def, prefixHeight_def]
  refine Finset.card_bij (fun i hi ↦ (⟨i.val, (Finset.mem_filter.mp hi).2.1⟩ : Fin L))
    (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.2⟩)
    (fun i₁ _ i₂ _ h ↦ Fin.ext (congrArg (Fin.val : Fin L → ℕ) h))
    (fun j hj ↦ ⟨Fin.castLE hm j,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt, (Finset.mem_filter.mp hj).2⟩,
      Fin.ext rfl⟩)

/-- If a partial permutation `π : Fin L ↪ Fin N` has `prefixHeight K π = s` with `K ≤ N`, then
its `b`-th sorted complement value `π.complementVal b` lies strictly below `K` if and only if
`b.val < K - s`. -/
theorem complementVal_val_lt_iff {L N K s : ℕ} (hK : K ≤ N)
    (π : Fin L ↪ Fin N) (hπ : prefixHeight K π = s) (b : Fin (N - L)) :
    (π.complementVal b).val < K ↔ b.val < K - s := by
  have hcard_K : (Finset.univ.filter fun x : Fin N ↦ x.val < K).card = K := by
    rw [Fin.card_filter_val_lt, Nat.min_eq_right hK]
  have hcard_img : (Finset.univ.image π ∩
      Finset.univ.filter fun x : Fin N ↦ x.val < K).card = s := by
    have heq : Finset.univ.image π ∩ (Finset.univ.filter fun x : Fin N ↦ x.val < K) =
        (Finset.univ.filter fun i : Fin L ↦ (π i).val < K).image π := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, Finset.mem_filter, true_and]
      exact ⟨fun ⟨⟨i, hi⟩, hx⟩ ↦ ⟨i, hi.symm ▸ hx, hi⟩, fun ⟨i, hi, hx⟩ ↦ ⟨⟨i, hx⟩, hx ▸ hi⟩⟩
    rw [heq, Finset.card_image_of_injective _ π.injective, ← prefixHeight_def, hπ]
  have hcard_comp : (π.complementVals.filter fun x : Fin N ↦ x.val < K).card = K - s := by
    have hsdiff : π.complementVals.filter (fun x : Fin N ↦ x.val < K) =
        (Finset.univ.filter fun x : Fin N ↦ x.val < K) \ Finset.univ.image π := by
      ext x; simp [Function.Embedding.complementVals_def]; tauto
    rw [hsdiff, Finset.card_sdiff, hcard_img, hcard_K]
  constructor
  · intro hlt
    have hsub : (Finset.univ.filter fun c : Fin (N - L) ↦ c.val ≤ b.val).image π.complementVal ⊆
        π.complementVals.filter (fun x : Fin N ↦ x.val < K) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨c, hc, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      refine ⟨π.complementVal_mem c, ?_⟩
      have hle : π.complementVal c ≤ π.complementVal b :=
        π.complementVal.monotone (Fin.le_def.mpr hc)
      exact lt_of_le_of_lt hle hlt
    have hle_card := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ π.complementVal_injective,
      show (Finset.univ.filter fun c : Fin (N - L) ↦ c.val ≤ b.val) =
        Finset.univ.filter fun c : Fin (N - L) ↦ c.val < b.val + 1 by
          ext c; simp,
      Fin.card_filter_val_lt, Nat.min_eq_right (by omega), hcard_comp] at hle_card
    omega
  · intro hb
    by_contra hge
    push Not at hge
    have hsub : (π.complementVals.filter fun x : Fin N ↦ x.val < K) ⊆
        (Finset.univ.filter fun c : Fin (N - L) ↦ c.val < b.val).image π.complementVal := by
      intro x hx
      simp only [Finset.mem_filter] at hx
      have hx_mem : x ∈ Finset.univ.image π.complementVal := by
        simpa [Function.Embedding.image_complementVal_univ] using hx.1
      rcases Finset.mem_image.mp hx_mem with ⟨c, _, rfl⟩
      refine Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      have hlt_val : π.complementVal c < π.complementVal b :=
        Fin.lt_def.mpr (lt_of_lt_of_le hx.2 hge)
      exact Fin.lt_def.mp ((π.complementVal.lt_iff_lt).mp hlt_val)
    have hle_card := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ π.complementVal_injective, Fin.card_filter_val_lt,
      Nat.min_eq_right (by omega), hcard_comp] at hle_card
    omega

private lemma partialInversionCount_finOne {N : ℕ} (π : Fin 1 ↪ Fin (N + 1)) :
    π.partialInversionCount = (π 0).val := by
  let hm : 1 ≤ N + 1 := Nat.succ_le_succ (Nat.zero_le N)
  let w := Equiv.Perm.extendPrefix hm π 1
  have hw_rest : w.restrictPrefix hm = π := Equiv.Perm.restrictPrefix_extendPrefix hm π 1
  have hw0 : w 0 = π 0 := by
    have h := congrFun (congrArg DFunLike.coe hw_rest) 0
    simpa using h
  have hcast0 : Fin.castLE hm (0 : Fin 1) = 0 := rfl
  rw [← hw_rest, Equiv.Perm.partialInversionCount_restrictPrefix, Fin.sum_univ_one,
    Equiv.Perm.lehmerCode_def, hw_rest, hcast0, hw0]
  have heq : (Finset.univ.filter fun j : Fin (N + 1) ↦ (0 : Fin (N + 1)) < j ∧ w j < π 0) =
      (Finset.univ.filter fun x : Fin (N + 1) ↦ x.val < (π 0).val).image w.symm := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_image, true_and]
    constructor
    · intro ⟨_, hlt⟩
      exact ⟨w j, hlt, w.symm_apply_apply j⟩
    · rintro ⟨x, hx, rfl⟩
      rw [w.apply_symm_apply]
      refine ⟨?_, hx⟩
      by_contra h0
      have hj0 : w.symm x = 0 := Fin.ext (Nat.eq_zero_of_not_pos h0)
      have hxw : x = π 0 := by
        calc x = w (w.symm x) := (w.apply_symm_apply x).symm
          _ = w 0 := by rw [hj0]
          _ = π 0 := hw0
      omega
  rw [heq, Finset.card_image_of_injective _ w.symm.injective, Fin.card_filter_val_lt,
    Nat.min_eq_right (π 0).isLt.le]

private lemma heightInvPoly_zero_left (q : ℝ) (N K s : ℕ) :
    heightInvPoly q N K 0 s = if s = 0 then QAnalogue.qFactorial q N else 0 := by
  rw [heightInvPoly_def]
  have h0 : ∀ w : Equiv.Perm (Fin N), heightFun 0 K w = 0 := fun w ↦ by
    simp [heightFun_def]
  split_ifs with hs
  · subst hs
    have hfilt : (Finset.univ.filter fun w : Equiv.Perm (Fin N) ↦ heightFun 0 K w = 0) =
        Finset.univ := by ext w; simp [h0]
    rw [hfilt, sum_pow_invCount_eq_qFactorial]
  · have hfilt : (Finset.univ.filter fun w : Equiv.Perm (Fin N) ↦ heightFun 0 K w = s) = ∅ := by
      ext w; simp [h0, Ne.symm hs]
    rw [hfilt, Finset.sum_empty]

private lemma heightInvPoly_succ_succ (q : ℝ) {N L K s : ℕ} (hK : K ≤ N + 1) :
    heightInvPoly q (N + 1) K (L + 1) s =
      (if 1 ≤ s ∧ 1 ≤ K then
          QAnalogue.qInt q K * heightInvPoly q N (K - 1) L (s - 1)
        else 0) +
        q ^ K * QAnalogue.qInt q (N + 1 - K) * heightInvPoly q N K L s := by
  let hm : 1 ≤ N + 1 := Nat.succ_le_succ (Nat.zero_le N)
  have hdecomp :
      heightInvPoly q (N + 1) K (L + 1) s =
        ∑ π : Fin 1 ↪ Fin (N + 1), ∑ τ : Equiv.Perm (Fin (N + 1 - 1)),
          if heightFun (L + 1) K (Equiv.Perm.extendPrefix hm π τ) = s then
            q ^ (π.partialInversionCount + invCount τ)
          else 0 := by
    rw [heightInvPoly_def, Finset.sum_filter,
      ← Equiv.sum_comp (Equiv.Perm.prefixResidualEquiv hm).symm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun π _ ↦ Finset.sum_congr rfl fun τ _ ↦ ?_
    simp only [Equiv.Perm.prefixResidualEquiv_symm_apply]
    by_cases h : heightFun (L + 1) K (Equiv.Perm.extendPrefix hm π τ) = s
    · simp only [h, ↓reduceIte]
      congr 1
      rw [invCount_def, Equiv.Perm.card_inversions_eq_partial_add_residual _ hm,
        Equiv.Perm.restrictPrefix_extendPrefix, Equiv.Perm.residualPerm_extendPrefix, invCount_def]
    · simp [h]
  let eN := finCongr (Nat.add_sub_cancel N 1)
  have hcast : ∀ (π : Fin 1 ↪ Fin (N + 1)) (τ : Equiv.Perm (Fin (N + 1 - 1))),
      heightFun (L + 1) K (Equiv.Perm.extendPrefix hm π τ) =
        (if (π 0).val < K then 1 else 0) +
          heightFun L (K - (if (π 0).val < K then 1 else 0))
            (Equiv.permCongr eN τ) := by
    intro π τ
    have hπ : prefixHeight K π = if (π 0).val < K then 1 else 0 := by
      simp only [prefixHeight, Finset.card_filter, Fin.sum_univ_one]
    rw [heightFun_def, heightFun_def, Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.zero_lt_succ, true_and, Fin.val_succ, Nat.add_lt_add_iff_right]
    have hw0 : Equiv.Perm.extendPrefix hm π τ 0 = π 0 := by
      rw [Equiv.Perm.extendPrefix_apply_lt hm π τ 0 (Nat.zero_lt_succ 0)]; rfl
    rw [hw0]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hwj : Equiv.Perm.extendPrefix hm π τ j.succ = π.complementVal (τ j) := by
      rw [Equiv.Perm.extendPrefix_apply_ge hm π τ j.succ (Nat.succ_le_succ (Nat.zero_le _))]
      rfl
    have hcong : (Equiv.permCongr eN τ j).val = (τ j).val := rfl
    simp only [hwj, hcong, complementVal_val_lt_iff hK π hπ (τ j)]
  let term : Fin (N + 1) → ℝ := fun x ↦
    q ^ x.val *
      if x.val < K then
        if 1 ≤ s then heightInvPoly q N (K - 1) L (s - 1) else 0
      else heightInvPoly q N K L s
  have hreidx :
      heightInvPoly q (N + 1) K (L + 1) s = ∑ x : Fin (N + 1), term x := by
    rw [hdecomp]
    let eπ : (Fin 1 ↪ Fin (N + 1)) ≃ Fin (N + 1) :=
      { toFun := fun π ↦ π 0
        invFun := fun x ↦ ⟨fun _ ↦ x, fun i j _ ↦ Subsingleton.elim i j⟩
        left_inv := fun π ↦ Function.Embedding.ext fun i ↦ congrArg π (Subsingleton.elim 0 i)
        right_inv := fun _ ↦ rfl }
    rw [← Equiv.sum_comp eπ.symm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    let π := eπ.symm x
    have hπ0 : π 0 = x := rfl
    rw [← Equiv.sum_comp (Equiv.permCongr eN).symm]
    let polyTerm : ℝ :=
      if x.val < K then
        if 1 ≤ s then heightInvPoly q N (K - 1) L (s - 1) else 0
      else heightInvPoly q N K L s
    change _ = q ^ x.val * polyTerm
    have hinv_congr : ∀ σ : Equiv.Perm (Fin N),
        invCount ((Equiv.permCongr eN).symm σ) = invCount σ := fun σ ↦ by
      let τ := (Equiv.permCongr eN).symm σ
      have hσ : Equiv.permCongr eN τ = σ := (Equiv.permCongr eN).apply_symm_apply σ
      rw [← hσ, invCount_def, invCount_def]
      refine Finset.card_bij (fun p _ ↦ (eN p.1, eN p.2))
        (fun p hp ↦ by
          simp only [Finset.mem_inversions, Finset.mem_univ, true_and] at hp ⊢
          exact ⟨hp.1, hp.2⟩)
        (fun _ _ _ _ h ↦ Prod.ext (eN.injective (congrArg Prod.fst h))
          (eN.injective (congrArg Prod.snd h)))
        (fun q hq ↦ by
          simp only [Finset.mem_inversions, Finset.mem_univ, true_and] at hq
          refine ⟨(eN.symm q.1, eN.symm q.2), ?_, by ext <;> simp⟩
          simp only [Finset.mem_inversions, Finset.mem_univ, true_and]
          have h1 : eN.symm q.1 < eN.symm q.2 := q.1.lt_def.mp hq.1
          have h2 : τ (eN.symm q.2) < τ (eN.symm q.1) := by
            have hq2 := hq.2
            simp only [Equiv.permCongr_apply] at hq2
            exact Fin.lt_def.mpr (Fin.lt_def.mp hq2)
          exact ⟨h1, h2⟩)
    by_cases hx : x.val < K
    · by_cases hs1 : 1 ≤ s
      · dsimp only [polyTerm]
        rw [ite_eq_left_iff.mpr fun h ↦ (h hx).elim,
          ite_eq_left_iff.mpr fun h ↦ (h hs1).elim,
          heightInvPoly_def, Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        let τ := (Equiv.permCongr eN).symm σ
        have hσ : Equiv.permCongr eN τ = σ := (Equiv.permCongr eN).apply_symm_apply σ
        rw [hcast π τ, hσ, hπ0, partialInversionCount_finOne π, hπ0, hinv_congr σ, pow_add]
        simp only [hx, ↓reduceIte]
        have hiff : 1 + heightFun L (K - 1) σ = s ↔ heightFun L (K - 1) σ = s - 1 := by omega
        simp [hiff]
      · dsimp only [polyTerm]
        rw [ite_eq_left_iff.mpr fun h ↦ (h hx).elim,
          ite_eq_right_iff.mpr fun h ↦ (hs1 h).elim, mul_zero]
        refine Finset.sum_eq_zero fun σ _ ↦ ?_
        let τ := (Equiv.permCongr eN).symm σ
        have hσ : Equiv.permCongr eN τ = σ := (Equiv.permCongr eN).apply_symm_apply σ
        rw [hcast π τ, hσ, hπ0]
        simp only [hx, ↓reduceIte]
        have hne : ¬ (1 + heightFun L (K - 1) σ = s) := by omega
        simp [hne]
    · dsimp only [polyTerm]
      rw [ite_eq_right_iff.mpr fun h ↦ (hx h).elim,
        heightInvPoly_def, Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      let τ := (Equiv.permCongr eN).symm σ
      have hσ : Equiv.permCongr eN τ = σ := (Equiv.permCongr eN).apply_symm_apply σ
      rw [hcast π τ, hσ, hπ0, partialInversionCount_finOne π, hπ0, hinv_congr σ, pow_add]
      simp [hx]
  rw [hreidx]
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (N + 1)))
    (fun x : Fin (N + 1) ↦ x.val < K) term
  rw [← hsplit]
  congr 1
  · by_cases h0 : 1 ≤ s ∧ 1 ≤ K
    · rw [ite_eq_left_iff.mpr fun h ↦ (h h0).elim]
      have hterm :
          (∑ x ∈ Finset.univ.filter (fun x : Fin (N + 1) ↦ x.val < K), term x) =
          (∑ x ∈ Finset.univ.filter (fun x : Fin (N + 1) ↦ x.val < K), q ^ x.val) *
            heightInvPoly q N (K - 1) L (s - 1) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hx' : x.val < K := (Finset.mem_filter.mp hx).2
        simp [term, hx', h0.1]
      rw [hterm]
      congr 1
      have hrange :
          (∑ x ∈ Finset.univ.filter (fun x : Fin (N + 1) ↦ x.val < K), q ^ x.val) =
          ∑ k ∈ Finset.range K, q ^ k := by
        refine Finset.sum_bij (fun x _ ↦ x.val)
          (fun x hx ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hx).2)
          (fun _ _ _ _ h ↦ Fin.ext h)
          (fun k hk ↦ ⟨⟨k, by have := Finset.mem_range.mp hk; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)
          (fun _ _ ↦ rfl)
      rw [hrange, QAnalogue.qInt_def]
    · rw [ite_eq_right_iff.mpr fun h ↦ (h0 h).elim]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hx' : x.val < K := (Finset.mem_filter.mp hx).2
      have hns : ¬ 1 ≤ s := fun hs1 ↦ h0 ⟨hs1, by omega⟩
      simp [term, hx', hns]
  · have hterm :
        (∑ x ∈ Finset.univ.filter (fun x : Fin (N + 1) ↦ ¬ x.val < K), term x) =
        (∑ x ∈ Finset.univ.filter (fun x : Fin (N + 1) ↦ ¬ x.val < K), q ^ x.val) *
          heightInvPoly q N K L s := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hx' : ¬ x.val < K := (Finset.mem_filter.mp hx).2
      simp [term, hx']
    rw [hterm]
    congr 1
    have hrange :
        (∑ x ∈ Finset.univ.filter (fun x : Fin (N + 1) ↦ ¬ x.val < K), q ^ x.val) =
        ∑ k ∈ Finset.range (N + 1 - K), q ^ K * q ^ k := by
      refine Finset.sum_bij (fun x _ ↦ x.val - K)
        (fun x hx ↦ Finset.mem_range.mpr (by
          have := (Finset.mem_filter.mp hx).2; omega))
        (fun x₁ hx₁ x₂ hx₂ h ↦ Fin.ext (by
          have := (Finset.mem_filter.mp hx₁).2
          have := (Finset.mem_filter.mp hx₂).2
          omega))
        (fun k hk ↦ ⟨⟨K + k, by have := Finset.mem_range.mp hk; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, by dsimp; omega⟩)
        (fun x hx ↦ by
          have := (Finset.mem_filter.mp hx).2
          rw [← pow_add]; congr 1; omega)
    rw [hrange, ← Finset.mul_sum, QAnalogue.qInt_def]

/-- Exact closed-form polynomial formula for `heightInvPoly q N K L s`:
$$\sum_{w \in S_N : H^{(N)}_{L, K}(w) = s} q^{\mathrm{inv}(w)} =
q^{(K - s)(L - s)} \begin{bmatrix} K \\ s \end{bmatrix}_q
\begin{bmatrix} N - K \\ L - s \end{bmatrix}_q [L]_q!\,[N - L]_q!.$$ -/
theorem heightInvPoly_eq (q : ℝ) {N L K s : ℕ} (hL : L ≤ N) (hK : K ≤ N)
    (hsL : s ≤ L) (hsK : s ≤ K) (hLK : L + K ≤ N + s) :
    heightInvPoly q N K L s =
      q ^ ((K - s) * (L - s)) * QAnalogue.qBinom q K s *
        QAnalogue.qBinom q (N - K) (L - s) * QAnalogue.qFactorial q L *
        QAnalogue.qFactorial q (N - L) := by
  induction N generalizing L K s with
  | zero =>
    obtain rfl : L = 0 := Nat.eq_zero_of_le_zero hL
    obtain rfl : K = 0 := Nat.eq_zero_of_le_zero hK
    obtain rfl : s = 0 := Nat.eq_zero_of_le_zero hsL
    simp [heightInvPoly_zero_left, QAnalogue.qFactorial_zero]
  | succ N ih =>
    cases L with
    | zero =>
      obtain rfl : s = 0 := Nat.eq_zero_of_le_zero hsL
      simp [heightInvPoly_zero_left, QAnalogue.qFactorial_zero]
    | succ L' =>
      rw [heightInvPoly_succ_succ q hK]
      cases s with
      | zero =>
        have hnot0 : ¬ (1 ≤ 0 ∧ 1 ≤ K) := by omega
        rw [ite_eq_right_iff.mpr fun h ↦ (hnot0 h).elim, zero_add]
        simp only [Nat.sub_zero, QAnalogue.qBinom_zero_right, mul_one]
        by_cases hLs : L' + 1 ≤ N + 1 - K
        · rw [ih (Nat.le_of_succ_le_succ hL) (by omega) (Nat.zero_le L') (Nat.zero_le K) (by omega)]
          simp only [Nat.sub_zero, QAnalogue.qBinom_zero_right, mul_one]
          have hbin := QAnalogue.qBinom_succ_mul_qInt q (N - K) L'
          rw [show N - K + 1 = N + 1 - K by omega] at hbin
          rw [QAnalogue.qFactorial_succ q L',
            show N + 1 - (L' + 1) = N - L' by omega]
          calc
            q ^ K * QAnalogue.qInt q (N + 1 - K) *
                (q ^ (K * L') * QAnalogue.qBinom q (N - K) L' * QAnalogue.qFactorial q L' *
                  QAnalogue.qFactorial q (N - L'))
                = q ^ (K + K * L') *
                    (QAnalogue.qInt q (N + 1 - K) * QAnalogue.qBinom q (N - K) L') *
                    QAnalogue.qFactorial q L' * QAnalogue.qFactorial q (N - L') := by
                  rw [pow_add]; ring
            _ = q ^ (K * (L' + 1)) *
                  (QAnalogue.qBinom q (N + 1 - K) (L' + 1) * QAnalogue.qInt q (L' + 1)) *
                  QAnalogue.qFactorial q L' * QAnalogue.qFactorial q (N - L') := by
                rw [← hbin, show K + K * L' = K * (L' + 1) by ring]
            _ = q ^ (K * (L' + 1)) * QAnalogue.qBinom q (N + 1 - K) (L' + 1) *
                  (QAnalogue.qFactorial q L' * QAnalogue.qInt q (L' + 1)) *
                  QAnalogue.qFactorial q (N - L') := by ring
        · have hlt : N + 1 - K < L' + 1 := Nat.lt_of_not_ge hLs
          rw [QAnalogue.qBinom_eq_zero_of_lt q hlt, mul_zero, zero_mul, zero_mul]
          have hzero : heightInvPoly q N K L' 0 = 0 := by
            rw [heightInvPoly_def]
            have hemp : (Finset.univ.filter fun w : Equiv.Perm (Fin N) ↦
                heightFun L' K w = 0) = ∅ := by
              ext w
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
                iff_false]
              intro hw
              by_cases hKN : K ≤ N
              · have hle := le_heightFun (Nat.le_of_succ_le_succ hL) hKN w
                omega
              · have hle := le_heightFun (Nat.le_of_succ_le_succ hL) (le_rfl : N ≤ N) w
                have hsub : heightFun L' N w ≤ heightFun L' K w := by
                  rw [heightFun_def, heightFun_def]
                  refine Finset.card_le_card fun i hi ↦ ?_
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
                  exact ⟨hi.1, by omega⟩
                omega
            rw [hemp, Finset.sum_empty]
          rw [hzero, mul_zero]
      | succ s' =>
        have hK1 : 1 ≤ K := by omega
        obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
        rw [ite_eq_left_iff.mpr fun h ↦ (h ⟨Nat.succ_pos s', hK1⟩).elim]
        simp only [Nat.add_sub_cancel]
        rw [ih (Nat.le_of_succ_le_succ hL) (Nat.le_of_succ_le_succ hK)
          (Nat.le_of_succ_le_succ hsL) (Nat.le_of_succ_le_succ hsK) (by omega)]
        have hbin1 := QAnalogue.qBinom_succ_mul_qInt q K' s'
        have hL_sub : L' + 1 - (s' + 1) = L' - s' := by omega
        have hK_sub : K' + 1 - (s' + 1) = K' - s' := by omega
        have hN_sub : N + 1 - (L' + 1) = N - L' := by omega
        rw [hL_sub, hK_sub, hN_sub, QAnalogue.qFactorial_succ q L']
        by_cases hsL' : s' + 1 ≤ L'
        · have hCase2 : K' + 1 ≤ N := by omega
          rw [ih (Nat.le_of_succ_le_succ hL) hCase2 hsL' hsK (by omega)]
          have hbin2 := QAnalogue.qBinom_succ_mul_qInt q (N - (K' + 1)) (L' - (s' + 1))
          rw [show N - (K' + 1) + 1 = N + 1 - (K' + 1) by omega,
            show L' - (s' + 1) + 1 = L' - s' by omega] at hbin2
          have hint_add := QAnalogue.qInt_add q (s' + 1) (L' - s')
          rw [show s' + 1 + (L' - s') = L' + 1 by omega] at hint_add
          have hexp2 : K' + 1 + (K' + 1 - (s' + 1)) * (L' - (s' + 1)) =
              (K' - s') * (L' - s') + (s' + 1) := by
            have h1 : K' + 1 - (s' + 1) = K' - s' := by omega
            have h2 : L' - s' = (L' - (s' + 1)) + 1 := by omega
            rw [h1, h2, mul_add_one]
            omega
          have hterm2 :
              q ^ (K' + 1) * QAnalogue.qInt q (N + 1 - (K' + 1)) *
                (q ^ ((K' + 1 - (s' + 1)) * (L' - (s' + 1))) *
                  QAnalogue.qBinom q (K' + 1) (s' + 1) *
                  QAnalogue.qBinom q (N - (K' + 1)) (L' - (s' + 1)) *
                  QAnalogue.qFactorial q L' * QAnalogue.qFactorial q (N - L')) =
              q ^ ((K' - s') * (L' - s')) * q ^ (s' + 1) *
                QAnalogue.qBinom q (K' + 1) (s' + 1) *
                (QAnalogue.qInt q (N + 1 - (K' + 1)) *
                  QAnalogue.qBinom q (N - (K' + 1)) (L' - (s' + 1))) *
                QAnalogue.qFactorial q L' * QAnalogue.qFactorial q (N - L') := by
            calc _ = (q ^ (K' + 1) * q ^ ((K' + 1 - (s' + 1)) * (L' - (s' + 1)))) *
                (QAnalogue.qBinom q (K' + 1) (s' + 1) *
                  (QAnalogue.qInt q (N + 1 - (K' + 1)) *
                    QAnalogue.qBinom q (N - (K' + 1)) (L' - (s' + 1))) *
                  QAnalogue.qFactorial q L' * QAnalogue.qFactorial q (N - L')) := by ring
              _ = _ := by rw [← pow_add, hexp2, pow_add]; ring
          calc
            QAnalogue.qInt q (K' + 1) *
                (q ^ ((K' - s') * (L' - s')) * QAnalogue.qBinom q K' s' *
                  QAnalogue.qBinom q (N - K') (L' - s') * QAnalogue.qFactorial q L' *
                  QAnalogue.qFactorial q (N - L')) +
              q ^ (K' + 1) * QAnalogue.qInt q (N + 1 - (K' + 1)) *
                (q ^ ((K' + 1 - (s' + 1)) * (L' - (s' + 1))) *
                  QAnalogue.qBinom q (K' + 1) (s' + 1) *
                  QAnalogue.qBinom q (N - (K' + 1)) (L' - (s' + 1)) *
                  QAnalogue.qFactorial q L' * QAnalogue.qFactorial q (N - L'))
                = q ^ ((K' - s') * (L' - s')) *
                    (QAnalogue.qInt q (K' + 1) * QAnalogue.qBinom q K' s') *
                    QAnalogue.qBinom q (N + 1 - (K' + 1)) (L' - s') *
                    QAnalogue.qFactorial q L' * QAnalogue.qFactorial q (N - L') +
                  q ^ ((K' - s') * (L' - s')) * q ^ (s' + 1) *
                    QAnalogue.qBinom q (K' + 1) (s' + 1) *
                    (QAnalogue.qInt q (N + 1 - (K' + 1)) *
                      QAnalogue.qBinom q (N - (K' + 1)) (L' - (s' + 1))) *
                    QAnalogue.qFactorial q L' * QAnalogue.qFactorial q (N - L') := by
                  rw [hterm2, show N - K' = N + 1 - (K' + 1) by omega]
                  ring
            _ = q ^ ((K' - s') * (L' - s')) *
                  QAnalogue.qBinom q (K' + 1) (s' + 1) *
                  QAnalogue.qBinom q (N + 1 - (K' + 1)) (L' - s') *
                  (QAnalogue.qFactorial q L' *
                    (QAnalogue.qInt q (s' + 1) + q ^ (s' + 1) * QAnalogue.qInt q (L' - s'))) *
                  QAnalogue.qFactorial q (N - L') := by
                rw [← hbin1, ← hbin2]
                ring
            _ = _ := by rw [← hint_add]
        · obtain rfl : s' = L' := by omega
          have hpoly_zero : heightInvPoly q N (K' + 1) s' (s' + 1) = 0 := by
            rw [heightInvPoly_def]
            have hemp : (Finset.univ.filter fun w : Equiv.Perm (Fin N) ↦
                heightFun s' (K' + 1) w = s' + 1) = ∅ := by
              ext w
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
                iff_false]
              intro hw
              have hle := heightFun_le_left s' (K' + 1) w
              omega
            rw [hemp, Finset.sum_empty]
          rw [hpoly_zero]
          simp only [Nat.sub_self, mul_zero, pow_zero, one_mul, mul_one,
            QAnalogue.qBinom_zero_right, add_zero]
          calc
            QAnalogue.qInt q (K' + 1) *
                (QAnalogue.qBinom q K' s' * QAnalogue.qFactorial q s' *
                  QAnalogue.qFactorial q (N - s'))
                = (QAnalogue.qInt q (K' + 1) * QAnalogue.qBinom q K' s') *
                    QAnalogue.qFactorial q s' * QAnalogue.qFactorial q (N - s') := by ring
            _ = QAnalogue.qBinom q (K' + 1) (s' + 1) *
                  (QAnalogue.qFactorial q s' * QAnalogue.qInt q (s' + 1)) *
                  QAnalogue.qFactorial q (N - s') := by
                rw [← hbin1]; ring

/-- Exact $q$-factorial formula for the single-point height distribution under the Mallows
measure:
$$\mathcal{M}_N^q(H^{(N)}_{L, K}(w) = s) =
q^{(K - s)(L - s)} \frac{[K]_q!\,[L]_q!\,[N - K]_q!\,[N - L]_q!}
{[s]_q!\,[K - s]_q!\,[L - s]_q!\,[N + s - K - L]_q!\,[N]_q!}.$$ -/
theorem mallowsMeasure_real_heightFun_eq_qFactorial {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    {N L K s : ℕ} (hL : L ≤ N) (hK : K ≤ N) (hsL : s ≤ L) (hsK : s ≤ K)
    (hLK : L + K ≤ N + s) :
    (mallowsMeasure q N).real {w | heightFun L K w = s} =
      q ^ ((K - s) * (L - s)) *
        (QAnalogue.qFactorial q K * QAnalogue.qFactorial q L *
          QAnalogue.qFactorial q (N - K) * QAnalogue.qFactorial q (N - L)) /
        (QAnalogue.qFactorial q s * QAnalogue.qFactorial q (K - s) *
          QAnalogue.qFactorial q (L - s) * QAnalogue.qFactorial q (N + s - K - L) *
          QAnalogue.qFactorial q N) := by
  have hfac_ne : ∀ m : ℕ, QAnalogue.qFactorial q m ≠ 0 := by
    intro m h0
    have hpos : 0 < TauCeti.qPochhammer q q m := qPochhammer_pos hq1 hq0 hq1.le m
    have hp : TauCeti.qPochhammer q q m = (1 - q) ^ m * QAnalogue.qFactorial q m :=
      QAnalogue.qPochhammer_self_eq_one_sub_pow_mul_qFactorial q m
    rw [hp, h0, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  rw [mallowsMeasure_real_set hq0 N]
  simp_rw [mallowsWeight_def]
  rw [← Finset.sum_mul]
  change heightInvPoly q N K L s * mallowsNorm q N = _
  rw [heightInvPoly_eq q hL hK hsL hsK hLK, mallowsNorm_eq_inv_qFactorial hq0 hq1 N]
  have hbin1 := QAnalogue.qBinom_mul_qFactorial_mul_qFactorial q hsK
  have hbin2 := QAnalogue.qBinom_mul_qFactorial_mul_qFactorial q (show L - s ≤ N - K by omega)
  rw [show N - K - (L - s) = N + s - K - L by omega] at hbin2
  have hne_s : QAnalogue.qFactorial q s ≠ 0 := hfac_ne s
  have hne_Ks : QAnalogue.qFactorial q (K - s) ≠ 0 := hfac_ne (K - s)
  have hne_Ls : QAnalogue.qFactorial q (L - s) ≠ 0 := hfac_ne (L - s)
  have hne_rem : QAnalogue.qFactorial q (N + s - K - L) ≠ 0 := hfac_ne (N + s - K - L)
  have hne_N : QAnalogue.qFactorial q N ≠ 0 := hfac_ne N
  have hqbin1 : QAnalogue.qBinom q K s =
      QAnalogue.qFactorial q K / (QAnalogue.qFactorial q s * QAnalogue.qFactorial q (K - s)) := by
    rw [eq_div_iff (mul_ne_zero hne_s hne_Ks), ← mul_assoc]; exact hbin1
  have hqbin2 : QAnalogue.qBinom q (N - K) (L - s) =
      QAnalogue.qFactorial q (N - K) /
        (QAnalogue.qFactorial q (L - s) * QAnalogue.qFactorial q (N + s - K - L)) := by
    rw [eq_div_iff (mul_ne_zero hne_Ls hne_rem), ← mul_assoc]; exact hbin2
  rw [hqbin1, hqbin2]
  field_simp [hne_s, hne_Ks, hne_Ls, hne_rem, hne_N]

/-- Exact finite $q$-Pochhammer formula for the single-point height distribution under the
Mallows measure:
$$\mathcal{M}_N^q(H^{(N)}_{L, K}(w) = s) =
q^{(K - s)(L - s)} \frac{(q; q)_K (q; q)_L (q; q)_{N - K} (q; q)_{N - L}}
{(q; q)_s (q; q)_{K - s} (q; q)_{L - s} (q; q)_{N + s - K - L} (q; q)_N}.$$ -/
theorem mallowsMeasure_real_heightFun_eq_qPochhammer {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    {N L K s : ℕ} (hL : L ≤ N) (hK : K ≤ N) (hsL : s ≤ L) (hsK : s ≤ K)
    (hLK : L + K ≤ N + s) :
    (mallowsMeasure q N).real {w | heightFun L K w = s} =
      q ^ ((K - s) * (L - s)) *
        (QAnalogue.qPochhammer q q K * QAnalogue.qPochhammer q q L *
          QAnalogue.qPochhammer q q (N - K) * QAnalogue.qPochhammer q q (N - L)) /
        (QAnalogue.qPochhammer q q s * QAnalogue.qPochhammer q q (K - s) *
          QAnalogue.qPochhammer q q (L - s) * QAnalogue.qPochhammer q q (N + s - K - L) *
          QAnalogue.qPochhammer q q N) := by
  rw [mallowsMeasure_real_heightFun_eq_qFactorial hq0 hq1 hL hK hsL hsK hLK]
  simp_rw [QAnalogue.qPochhammer_self_eq_one_sub_pow_mul_qFactorial]
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.ne'
  have hpow : (1 - q) ^ K * (1 - q) ^ L * (1 - q) ^ (N - K) * (1 - q) ^ (N - L) =
      (1 - q) ^ s * (1 - q) ^ (K - s) * (1 - q) ^ (L - s) *
        (1 - q) ^ (N + s - K - L) * (1 - q) ^ N := by
    rw [← pow_add, ← pow_add, ← pow_add, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
    congr 1; omega
  have hfac_ne : ∀ m : ℕ, QAnalogue.qFactorial q m ≠ 0 := by
    intro m h0
    have hpos : 0 < TauCeti.qPochhammer q q m := qPochhammer_pos hq1 hq0 hq1.le m
    have hp : TauCeti.qPochhammer q q m = (1 - q) ^ m * QAnalogue.qFactorial q m :=
      QAnalogue.qPochhammer_self_eq_one_sub_pow_mul_qFactorial q m
    rw [hp, h0, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  have hne1 := hfac_ne s
  have hne2 := hfac_ne (K - s)
  have hne3 := hfac_ne (L - s)
  have hne4 := hfac_ne (N + s - K - L)
  have hne5 := hfac_ne N
  calc
    q ^ ((K - s) * (L - s)) *
        (QAnalogue.qFactorial q K * QAnalogue.qFactorial q L *
          QAnalogue.qFactorial q (N - K) * QAnalogue.qFactorial q (N - L)) /
        (QAnalogue.qFactorial q s * QAnalogue.qFactorial q (K - s) *
          QAnalogue.qFactorial q (L - s) * QAnalogue.qFactorial q (N + s - K - L) *
          QAnalogue.qFactorial q N)
        = q ^ ((K - s) * (L - s)) *
            ((1 - q) ^ K * (1 - q) ^ L * (1 - q) ^ (N - K) * (1 - q) ^ (N - L)) *
            (QAnalogue.qFactorial q K * QAnalogue.qFactorial q L *
              QAnalogue.qFactorial q (N - K) * QAnalogue.qFactorial q (N - L)) /
            (((1 - q) ^ s * (1 - q) ^ (K - s) * (1 - q) ^ (L - s) *
              (1 - q) ^ (N + s - K - L) * (1 - q) ^ N) *
              (QAnalogue.qFactorial q s * QAnalogue.qFactorial q (K - s) *
                QAnalogue.qFactorial q (L - s) * QAnalogue.qFactorial q (N + s - K - L) *
                QAnalogue.qFactorial q N)) := by
          rw [hpow]
          have hpow_ne : (1 - q) ^ s * (1 - q) ^ (K - s) * (1 - q) ^ (L - s) *
              (1 - q) ^ (N + s - K - L) * (1 - q) ^ N ≠ 0 := by positivity
          field_simp [hne1, hne2, hne3, hne4, hne5, hpow_ne]
    _ = _ := by ring

/-- Exact infinite $q$-Pochhammer formula for the single-point height distribution under the
Mallows measure:
$$\mathcal{M}_N^q(H^{(N)}_{L, K}(w) = s) =
q^{(K - s)(L - s)} \frac{(q^{s + 1}; q)_\infty (q^{N + 1}; q)_\infty
(q^{K - s + 1}; q)_\infty (q^{L - s + 1}; q)_\infty (q^{N + s + 1 - K - L}; q)_\infty}
{(q^{K + 1}; q)_\infty (q^{L + 1}; q)_\infty (q^{N - K + 1}; q)_\infty
(q^{N - L + 1}; q)_\infty (q; q)_\infty}.$$ -/
theorem mallowsMeasure_real_heightFun_eq_qPochhammerInf {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    {N L K s : ℕ} (hL : L ≤ N) (hK : K ≤ N) (hsL : s ≤ L) (hsK : s ≤ K)
    (hLK : L + K ≤ N + s) :
    (mallowsMeasure q N).real {w | heightFun L K w = s} =
      q ^ ((K - s) * (L - s)) *
        (TauCeti.qPochhammerInf (q ^ (s + 1)) q *
          TauCeti.qPochhammerInf (q ^ (N + 1)) q *
          TauCeti.qPochhammerInf (q ^ (K - s + 1)) q *
          TauCeti.qPochhammerInf (q ^ (L - s + 1)) q *
          TauCeti.qPochhammerInf (q ^ (N + s + 1 - K - L)) q) /
        (TauCeti.qPochhammerInf (q ^ (K + 1)) q *
          TauCeti.qPochhammerInf (q ^ (L + 1)) q *
          TauCeti.qPochhammerInf (q ^ (N - K + 1)) q *
          TauCeti.qPochhammerInf (q ^ (N - L + 1)) q *
          TauCeti.qPochhammerInf q q) := by
  rw [mallowsMeasure_real_heightFun_eq_qPochhammer hq0 hq1 hL hK hsL hsK hLK]
  simp_rw [qPochhammer_self_eq_div_qPochhammerInf hq0 hq1]
  have hinf_pos : ∀ m : ℕ, 0 < TauCeti.qPochhammerInf (q ^ (m + 1)) q := fun m ↦
    qPochhammerInf_pos_of_Ico
      ⟨pow_nonneg hq0 _, pow_lt_one₀ hq0 hq1 (Nat.succ_ne_zero m)⟩ ⟨hq0, hq1⟩
  have hinf_q_pos : 0 < TauCeti.qPochhammerInf q q :=
    qPochhammerInf_pos_of_Ico ⟨hq0, hq1⟩ ⟨hq0, hq1⟩
  have hrem_exp : N + s - K - L + 1 = N + s + 1 - K - L := by omega
  rw [hrem_exp]
  have h8 : TauCeti.qPochhammerInf (q ^ (N + s + 1 - K - L)) q ≠ 0 := by
    rw [← hrem_exp]
    exact (hinf_pos _).ne'
  field_simp [(hinf_pos K).ne', (hinf_pos L).ne', (hinf_pos (N - K)).ne',
    (hinf_pos (N - L)).ne', (hinf_pos s).ne', (hinf_pos (K - s)).ne',
    (hinf_pos (L - s)).ne', h8, (hinf_pos N).ne', hinf_q_pos.ne']

end SinglePointFormula

/-! ### Remark 4.10: Exact $q$-Factorial / Factorial Identity and Walters' $q$-Stirling Formula -/

section QStirlingExpNeg

open Filter
open scoped Topology

/-- Exact logarithmic identity expressing $\ln([N]!_q / N!)$ in terms of infinite $q$-Pochhammer
symbols and `Stirling.stirlingSeq` for $0 < q < 1$ and $N \ge 1$. -/
theorem log_qFactorial_div_factorial_eq {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {N : ℕ}
    (hN : 1 ≤ N) :
    Real.log (QAnalogue.qFactorial q N / (N.factorial : ℝ)) =
      -(N : ℝ) * Real.log (1 - q) + Real.log (TauCeti.qPochhammerInf q q) -
        Real.log (TauCeti.qPochhammerInf (q ^ (N + 1)) q) -
        Real.log (Stirling.stirlingSeq N) - (1 / 2) * Real.log (2 * N) -
        (N : ℝ) * Real.log N + (N : ℝ) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hpoch_pos : 0 < QAnalogue.qPochhammer q q N :=
    TauCeti.qPochhammer_pos hq1 hq0.le hq1.le N
  have hfac_eq := QAnalogue.qPochhammer_self_eq_one_sub_pow_mul_qFactorial q N
  have hqfac_pos : 0 < QAnalogue.qFactorial q N :=
    pos_of_mul_pos_right (hfac_eq ▸ hpoch_pos) (pow_pos h1q N).le
  have hinf1 : 0 < TauCeti.qPochhammerInf q q :=
    qPochhammerInf_pos_of_Ico ⟨hq0.le, hq1⟩ ⟨hq0.le, hq1⟩
  have hinf2 : 0 < TauCeti.qPochhammerInf (q ^ (N + 1)) q :=
    qPochhammerInf_pos_of_Ico ⟨pow_nonneg hq0.le _, pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero N)⟩
      ⟨hq0.le, hq1⟩
  have hlog_qfac : Real.log (QAnalogue.qFactorial q N) =
      -(N : ℝ) * Real.log (1 - q) + Real.log (TauCeti.qPochhammerInf q q) -
        Real.log (TauCeti.qPochhammerInf (q ^ (N + 1)) q) := by
    have hlog1 := congrArg Real.log hfac_eq
    rw [qPochhammer_self_eq_div_qPochhammerInf hq0.le hq1 N,
      Real.log_div hinf1.ne' hinf2.ne',
      Real.log_mul (pow_pos h1q N).ne' hqfac_pos.ne', Real.log_pow] at hlog1
    linarith
  have hlog_nfac : Real.log (N.factorial : ℝ) =
      Real.log (Stirling.stirlingSeq N) + (1 / 2) * Real.log (2 * N) +
        (N : ℝ) * Real.log N - (N : ℝ) := by
    have hst := Stirling.log_stirlingSeq_formula N
    rw [Real.log_div hNpos.ne' (Real.exp_pos 1).ne', Real.log_exp] at hst
    linarith
  have hnfac_pos : (0 : ℝ) < N.factorial := Nat.cast_pos.mpr (Nat.factorial_pos N)
  rw [Real.log_div hqfac_pos.ne' hnfac_pos.ne', hlog_qfac, hlog_nfac]
  ring

/-- Logarithmic limit of `Stirling.stirlingSeq` to $\frac{1}{2}\ln\pi$. -/
theorem tendsto_log_stirlingSeq :
    Tendsto (fun N : ℕ ↦ Real.log (Stirling.stirlingSeq N)) atTop
      (𝓝 ((1 / 2 : ℝ) * Real.log Real.pi)) := by
  have hlim := (Real.continuousAt_log (Real.sqrt_pos.mpr Real.pi_pos).ne').tendsto.comp
    Stirling.tendsto_stirlingSeq_sqrt_pi
  rwa [Real.log_sqrt Real.pi_pos.le, div_eq_inv_mul, ← one_div] at hlim

/-- Walters' $q$-Stirling formula under exponential scaling $q_N = e^{-\beta / N}$ (`[Wal15]`,
cf. Remark 4.10 in `main.tex`, lines 608–610): for every $\beta > 0$,
$$\ln\!\left(\frac{[N]!_{e^{-\beta / N}}}{N!}\right) -
\left(N \int_0^1 \ln\!\left(\frac{1 - e^{-\beta x}}{\beta x}\right) dx +
\frac{\beta}{2} + \frac{1}{2}\ln\!\left(\frac{1 - e^{-\beta}}{\beta}\right)\right)
\longrightarrow 0.$$ -/
theorem tendsto_log_qFactorial_div_factorial_exp_neg {β : ℝ} (hβ : 0 < β) :
    let q : ℕ → ℝ := fun N ↦ Real.exp (-β / N)
    let I : ℝ := ∫ x in (0 : ℝ)..1, Real.log ((1 - Real.exp (-β * x)) / (β * x))
    Tendsto
      (fun N : ℕ ↦ Real.log (QAnalogue.qFactorial (q N) N / (N.factorial : ℝ)) -
        ((N : ℝ) * I + β / 2 + (1 / 2) * Real.log ((1 - Real.exp (-β)) / β)))
      atTop (𝓝 0) := by
  intro q I
  have h1e : 0 < 1 - Real.exp (-β) := by
    rw [sub_pos, Real.exp_lt_one_iff]
    linarith
  have hinv_nat : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hterm1 : Tendsto (fun N : ℕ ↦
      -(N : ℝ) * Real.log ((1 - Real.exp (-β / N)) / (β / N))) atTop (𝓝 (β / 2)) := by
    rw [← tendsto_sub_nhds_zero_iff]
    refine squeeze_zero_norm' ?_ (by simpa using hinv_nat.const_mul (β ^ 2 / 3))
    filter_upwards [eventually_ge_atTop (max 1 (Nat.ceil (2 * β)))] with N hN
    have hN1 : 1 ≤ N := (le_max_left _ _).trans hN
    have hβN : 2 * β ≤ (N : ℝ) :=
      (Nat.le_ceil (2 * β)).trans (by exact_mod_cast (le_max_right 1 _).trans hN)
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
    set u : ℝ := β / N
    have hu_pos : 0 < u := div_pos hβ hNpos
    have hu_le1 : u ≤ 1 / 2 := by
      dsimp only [u]
      rw [div_le_div_iff₀ hNpos two_pos]
      linarith
    have hb_exp := exp_neg_sub_bounds hu_pos.le
    set w : ℝ := 1 - (1 - Real.exp (-u)) / u
    have hw_eq : (1 - Real.exp (-β / N)) / (β / N) = 1 - w := by
      dsimp only [w, u]
      rw [show -β / (N : ℝ) = -(β / N) by ring]
      ring
    have hw_lo : u / 2 - u ^ 2 / 6 ≤ w := by
      dsimp only [w]
      have hdiv : (1 - Real.exp (-u)) / u ≤ 1 - u / 2 + u ^ 2 / 6 := by
        rw [div_le_iff₀ hu_pos]
        nlinarith [hb_exp.1]
      linarith
    have hw_hi : w ≤ u / 2 := by
      dsimp only [w]
      have hdiv : 1 - u / 2 ≤ (1 - Real.exp (-u)) / u := by
        rw [le_div_iff₀ hu_pos]
        nlinarith [hb_exp.2]
      linarith
    have hw_nn : 0 ≤ w := by nlinarith [hu_pos, hu_le1, hw_lo]
    have hlog_bnd := neg_log_one_sub_bounds hw_nn (hw_hi.trans (by linarith))
    have hlog_lo : u / 2 - u ^ 2 / 6 ≤ -Real.log (1 - w) := by
      nlinarith [sq_nonneg w, hlog_bnd.1, hw_lo]
    have hlog_hi : -Real.log (1 - w) ≤ u / 2 + u ^ 2 / 3 := by
      have hw2 : w ^ 2 / 2 ≤ u ^ 2 / 8 := by nlinarith [hw_nn, hw_hi]
      have hw3 : 2 / 3 * w ^ 3 ≤ u ^ 2 / 12 := by nlinarith [hw_nn, hw_hi, hu_le1]
      linarith [hlog_bnd.2]
    rw [hw_eq, Real.norm_eq_abs]
    have hprod_eq : -(N : ℝ) * Real.log (1 - w) - β / 2 =
        (N : ℝ) * (-Real.log (1 - w) - u / 2) := by
      dsimp only [u]
      field_simp [hNpos.ne']
    rw [hprod_eq, abs_mul, abs_of_pos hNpos]
    have habs_le : |-Real.log (1 - w) - u / 2| ≤ u ^ 2 / 3 :=
      abs_le.mpr ⟨by linarith [hu_pos], by linarith⟩
    calc
      (N : ℝ) * |-Real.log (1 - w) - u / 2| ≤ (N : ℝ) * (u ^ 2 / 3) :=
        mul_le_mul_of_nonneg_left habs_le hNpos.le
      _ = β ^ 2 / 3 * (N : ℝ)⁻¹ := by
        dsimp only [u]
        field_simp [hNpos.ne']
  have hterm2 : Tendsto (fun N : ℕ ↦
      Real.log (TauCeti.qPochhammerInf (q N) (q N)) -
        (-(Real.pi ^ 2 / (6 * β)) * N - (1 / 2) * Real.log (β / (2 * Real.pi * N))))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      (by simpa using hinv_nat.const_mul (β / Real.pi ^ 2 + β / 24))
    filter_upwards [eventually_ge_atTop (max 1 (Nat.ceil β))] with N hN
    have hN1 : 1 ≤ N := (le_max_left _ _).trans hN
    have hβN : β ≤ (N : ℝ) :=
      (Nat.le_ceil β).trans (by exact_mod_cast (le_max_right 1 _).trans hN)
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
    set y : ℝ := β / N
    have hy0 : 0 < y := div_pos hβ hNpos
    have hb := abs_log_qPochhammerInf_exp_neg_self_sub_le hy0 ((div_le_one hNpos).mpr hβN)
    have hqy : q N = Real.exp (-y) := by
      dsimp only [q, y]
      ring_nf
    rw [hqy, Real.norm_eq_abs]
    have hsplit : Real.log (TauCeti.qPochhammerInf (Real.exp (-y)) (Real.exp (-y))) -
        (-(Real.pi ^ 2 / (6 * β)) * N - (1 / 2) * Real.log (β / (2 * Real.pi * N))) =
      (Real.log (TauCeti.qPochhammerInf (Real.exp (-y)) (Real.exp (-y))) -
        (-(Real.pi ^ 2 / (6 * y)) + y / 24 - (1 / 2) * Real.log (y / (2 * Real.pi)))) +
        y / 24 := by
      dsimp only [y]
      field_simp [hβ.ne', hNpos.ne', Real.pi_ne_zero]
      ring
    rw [hsplit]
    exact (abs_add_le _ _).trans (by
      rw [abs_of_pos (by positivity : 0 < y / 24)]
      dsimp only [y]
      linarith [show β / (N : ℝ) / Real.pi ^ 2 + β / (N : ℝ) / 24 =
        (β / Real.pi ^ 2 + β / 24) * (N : ℝ)⁻¹ by ring])
  have hterm3 : Tendsto (fun N : ℕ ↦
      -Real.log (TauCeti.qPochhammerInf (q N ^ (N + 1)) (q N)) -
        ((MultipleZeta.polylog 2 (Real.exp (-β)) / β) * N +
          (1 / 2) * Real.log (1 - Real.exp (-β))))
      atTop (𝓝 0) := by
    have hslope : Tendsto (fun N : ℕ ↦
        (MultipleZeta.polylog 2 (Real.exp (-(β + β / N))) -
          MultipleZeta.polylog 2 (Real.exp (-β))) / (β / N))
        atTop (𝓝 (Real.log (1 - Real.exp (-β)))) := by
      have hu_nhds : Tendsto (fun N : ℕ ↦ β + β / (N : ℝ)) atTop (𝓝[≠] β) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨by simpa [div_eq_mul_inv] using tendsto_const_nhds.add (hinv_nat.const_mul β), ?_⟩
        filter_upwards [eventually_ge_atTop 1] with N hN1
        exact (lt_add_of_pos_right β (div_pos hβ (Nat.cast_pos.mpr hN1))).ne'
      exact ((hasDerivAt_polylog_two_exp_neg hβ).tendsto_slope.comp hu_nhds).congr fun _ ↦ by
        simp [slope_def_field]
    have hcont_log : Tendsto (fun N : ℕ ↦
        (1 / 2 : ℝ) * Real.log (1 - Real.exp (-(β + β / N)))) atTop
        (𝓝 ((1 / 2 : ℝ) * Real.log (1 - Real.exp (-β)))) := by
      have h1 : Tendsto (fun N : ℕ ↦ -(β + β / (N : ℝ))) atTop (𝓝 (-β)) := by
        simpa [div_eq_mul_inv] using (tendsto_const_nhds.add (hinv_nat.const_mul β)).neg
      have hexp_lim : Tendsto (fun N : ℕ ↦ 1 - Real.exp (-(β + β / (N : ℝ)))) atTop
          (𝓝 (1 - Real.exp (-β))) :=
        tendsto_const_nhds.sub (Real.continuous_exp.continuousAt.tendsto.comp h1)
      exact ((Real.continuousAt_log h1e.ne').tendsto.comp hexp_lim).const_mul (1 / 2)
    have hEM_zero : Tendsto (fun N : ℕ ↦
        -Real.log (TauCeti.qPochhammerInf (q N ^ (N + 1)) (q N)) -
          (MultipleZeta.polylog 2 (Real.exp (-(β + β / N))) / (β / N) -
            (1 / 2) * Real.log (1 - Real.exp (-(β + β / N)))))
        atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_
        (by simpa using hinv_nat.const_mul (β / (2 * (1 - Real.exp (-β)))))
      filter_upwards [eventually_ge_atTop 1] with N hN1
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
      set κ : ℝ := β / N
      set A : ℝ := β + β / N
      have hκ : 0 < κ := div_pos hβ hNpos
      have hA : 0 < A := add_pos hβ hκ
      have hpow_eq : q N ^ (N + 1) = Real.exp (-A) := by
        dsimp only [q, A]
        rw [← Real.exp_nat_mul]
        congr 1
        push_cast
        field_simp [hNpos.ne']
      have hq_eq : q N = Real.exp (-κ) := by
        dsimp only [q, κ]
        ring_nf
      rw [hpow_eq, hq_eq, Real.norm_eq_abs]
      have hb := abs_log_qPochhammerInf_exp_neg_sub_le hA hκ
      have heq_abs : |-Real.log (TauCeti.qPochhammerInf (Real.exp (-A)) (Real.exp (-κ))) -
          (MultipleZeta.polylog 2 (Real.exp (-A)) / κ - (1 / 2) * Real.log (1 - Real.exp (-A)))| =
        |Real.log (TauCeti.qPochhammerInf (Real.exp (-A)) (Real.exp (-κ))) -
          (-(MultipleZeta.polylog 2 (Real.exp (-A))) / κ +
            (1 / 2) * Real.log (1 - Real.exp (-A)))| := by
        rw [← abs_neg]
        congr 1
        ring
      rw [heq_abs]
      have hexpA_le : Real.exp (-A) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hden_ge : 1 - Real.exp (-β) ≤ 1 - Real.exp (-A) := by
        have hlt_exp : Real.exp (-A) ≤ Real.exp (-β) :=
          Real.exp_le_exp.mpr (neg_le_neg (le_add_of_nonneg_right hκ.le))
        linarith
      calc
        |Real.log (TauCeti.qPochhammerInf (Real.exp (-A)) (Real.exp (-κ))) -
            (-(MultipleZeta.polylog 2 (Real.exp (-A))) / κ +
              (1 / 2) * Real.log (1 - Real.exp (-A)))|
            ≤ κ * Real.exp (-A) / (2 * (1 - Real.exp (-A))) := hb
        _ ≤ κ / (2 * (1 - Real.exp (-β))) :=
            div_le_div₀ hκ.le (mul_le_of_le_one_right hκ.le hexpA_le)
              (by positivity) (by linarith)
        _ = (β / (2 * (1 - Real.exp (-β)))) * (N : ℝ)⁻¹ := by
            dsimp only [κ]
            ring
    have hmain3 := (hEM_zero.add (hslope.sub hcont_log)).sub_const
      ((1 / 2 : ℝ) * Real.log (1 - Real.exp (-β)))
    have hlim3 : (0 + (Real.log (1 - Real.exp (-β)) -
        (1 / 2 : ℝ) * Real.log (1 - Real.exp (-β)))) -
        (1 / 2 : ℝ) * Real.log (1 - Real.exp (-β)) = 0 := by ring
    rw [hlim3] at hmain3
    refine hmain3.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN1
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
    field_simp [hβ.ne', hNpos.ne']
    ring
  have htotal := (((hterm1.add hterm2).add hterm3).sub tendsto_log_stirlingSeq).add_const
    ((1 / 2 : ℝ) * Real.log Real.pi - β / 2)
  have hlim_tot : (((β / 2 + 0) + 0) - (1 / 2 : ℝ) * Real.log Real.pi) +
      ((1 / 2 : ℝ) * Real.log Real.pi - β / 2) = 0 := by ring
  rw [hlim_tot] at htotal
  refine htotal.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN1
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hq0 : 0 < q N := Real.exp_pos _
  have hq1 : q N < 1 := Real.exp_lt_one_iff.mpr (by
    rw [neg_div]
    exact neg_lt_zero.mpr (div_pos hβ hNpos))
  have hI : I = -Real.pi ^ 2 / (6 * β) + MultipleZeta.polylog 2 (Real.exp (-β)) / β -
      Real.log β + 1 := integral_log_one_sub_exp_div hβ
  have hlog_1q : Real.log (1 - q N) =
      Real.log ((1 - Real.exp (-β / N)) / (β / N)) + Real.log β - Real.log N := by
    have h1q : 0 < 1 - q N := sub_pos.mpr hq1
    dsimp only [q] at h1q ⊢
    rw [Real.log_div h1q.ne' (div_pos hβ hNpos).ne', Real.log_div hβ.ne' hNpos.ne']
    ring
  have hlog_2pi : Real.log (β / (2 * Real.pi * N)) =
      Real.log β - Real.log (2 * N) - Real.log Real.pi := by
    rw [show β / (2 * Real.pi * N) = β / ((2 * N) * Real.pi) by ring,
      Real.log_div hβ.ne' (by positivity), Real.log_mul (by positivity) Real.pi_pos.ne']
    ring
  rw [log_qFactorial_div_factorial_eq hq0 hq1 hN1, hI, hlog_1q, hlog_2pi,
    Real.log_div h1e.ne' hβ.ne']
  ring

end QStirlingExpNeg

end Papers.arxiv_2409_10415
