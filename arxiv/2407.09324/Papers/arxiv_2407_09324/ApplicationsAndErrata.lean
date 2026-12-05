module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenrui Yu, Qiongxiu Li, Milan
   Lopuhaä-Zwakenberg, Mads Græsbøll Christensen, Richard Heusdens, "Provable Privacy Advantages
   of Decentralized Federated Learning via Distributed Optimization", arXiv:2407.09324 (v1),
   https://arxiv.org/abs/2407.09324v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Papers.arxiv_2407_09324.LinearNoiseLemma
public import Papers.arxiv_2407_09324.Protocol

/-!
# Label Recovery, Logistic Regression Privacy Gap, and Source Discrepancy Witnesses

Formalizes Section 3.2.1 (`eq:ce`, `eq.label`), Remark 4 (`rm.graDif`), Section 6.1 and
Appendix E.1 (`eq:costlr`, `equ:bound1_lr`, `equ:bound2_lr`, `app.conv`), and standard-Lean-axioms
counterexamples for the literal formula typos in `main.tex`.

## Source correspondence

* `\label{subsec.labelRecov}`, `\label{eq.label}` (`main.tex`, Section 3.2.1):
  `crossEntropyLoss`, `crossEntropyLoss_eq_neg_log_softmax`, `logitGrad`,
  `hasGradientAt_crossEntropyLoss`, `logitGrad_self_neg`, `logitGrad_ne_pos`,
  `hasGradientAt_crossEntropy_outputWeight`, `inner_outputGrad_eq`, `inner_outputGrad_pos_iff`,
  `inner_outputGrad_neg_of_ne`, `analytical_label_recovery_unique` (built on `Finset.softmax` and
  `Finset.logSumExp`).
* `\label{rm.graDif}` (`main.tex`, Section 7.2):
  `gradDiff_label_sign_ambiguity`, `gradDiff_label_same_sign_fin3`,
  `rm_graDif_literal_counterexample`.
* `\label{sec:experimentI}`, `\label{app.conv}` (`main.tex`, Section 6.1 and Appendix E.1):
  `logisticLoss`, `logisticWeightGrad`, `logisticBiasGrad`,
  `hasGradientAt_logisticLoss_weights`, `hasDerivAt_logisticLoss_bias`,
  `logistic_weight_gradDiff_eq`, `logistic_bias_gradDiff_eq`, `logistic_weight_gradDiff_gd_eq`,
  `logistic_recover_sample_of_ne`, `logistic_recover_sample_dfl_of_ne`,
  `logistic_sample_mutualInfo_eq_self`, `logistic_privacyGap_eq_zero`,
  `logistic_privacyGap_eq_zero_of_ne` (built on `Real.sigmoid`).

## Formalization Notes

* Remark 4 (`main.tex:527-535`): literally writes `$c \neq \ell_i$` when
  claiming `$g_c^{(t)} < 0$` and `$g_c^{(t+1)} < 0$`, whereas `$g_c > 0$` for `$c \neq \ell_i$`
  (`rm_graDif_literal_counterexample`); the intended sign-ambiguity failure of gradient differences
  is formalized in `gradDiff_label_sign_ambiguity` and `gradDiff_label_same_sign_fin3`.
* Equations `\label{equ:bound1_lr}` (`main.tex:477`), `\label{equ:bound2_lr}` (`main.tex:482`),
  and the display in `\label{app.conv}` (`main.tex:824-826`): literally write `\Delta z^{(t)}`
  (`deltaZ z 0` at `t = 1`) instead of `\Delta z^{(t+1)}` (`deltaZ z t`), and `app.conv` shifts
  the gradient-descent difference indices `(w^{(t)} - w^{(t+1)})` and `(w^{(t-1)} - w^{(t)})`
  relative to `w_{s+1} - w_s`; repaired in `logistic_weight_gradDiff_eq`,
  `logistic_bias_gradDiff_eq`, and `logistic_weight_gradDiff_gd_eq`, and refuted as literally
  written at `t = 1` in `equ_bound1_lr_literal_counterexample`.
* Equation `\label{eq:zdif}` (`main.tex:710-712`): omits the `2 \rho B_{i|j} w_i^{(t)}` term in
  the cumulative sum formula; repaired in `repaired_eq_zdif` and refuted at `t = 0` in
  `eq_zdif_literal_counterexample`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace Papers.arxiv_2407_09324

section AnalyticalLabelRecovery

/-- Cross-entropy loss with one-hot target label `lbl` and logit vector `y`. -/
def crossEntropyLoss {C : Type*} [Fintype C] (y : C → ℝ) (lbl : C) : ℝ :=
  Finset.univ.logSumExp y - y lbl

/-- Definition of `crossEntropyLoss`. -/
theorem crossEntropyLoss_def {C : Type*} [Fintype C] (y : C → ℝ) (lbl : C) :
    crossEntropyLoss y lbl = Finset.univ.logSumExp y - y lbl := by rfl

/-- Evaluation of `crossEntropyLoss`. -/
@[simp] theorem crossEntropyLoss_apply {C : Type*} [Fintype C] (y : C → ℝ) (lbl : C) :
    crossEntropyLoss y lbl = Finset.univ.logSumExp y - y lbl := by rfl

/-- Cross-entropy loss equals the negative logarithm of the target softmax probability. -/
theorem crossEntropyLoss_eq_neg_log_softmax {C : Type*} [Fintype C] (y : C → ℝ) (lbl : C) :
    crossEntropyLoss y lbl = -Real.log (Finset.univ.softmax y lbl) := by
  have hs : (Finset.univ : Finset C).Nonempty := ⟨lbl, Finset.mem_univ lbl⟩
  rw [crossEntropyLoss_apply, Finset.log_softmax hs y lbl]; ring

/-- Gradient entry of the cross-entropy loss with respect to logit `c`. -/
def logitGrad {C : Type*} [Fintype C] [DecidableEq C] (y : C → ℝ) (lbl c : C) : ℝ :=
  Finset.univ.softmax y c - if c = lbl then 1 else 0

/-- Definition of `logitGrad`. -/
theorem logitGrad_def {C : Type*} [Fintype C] [DecidableEq C] (y : C → ℝ) (lbl : C) :
    logitGrad y lbl = fun c ↦ Finset.univ.softmax y c - if c = lbl then 1 else 0 := by rfl

/-- Coordinatewise evaluation of `logitGrad`. -/
@[simp] theorem logitGrad_apply {C : Type*} [Fintype C] [DecidableEq C] (y : C → ℝ)
    (lbl c : C) :
    logitGrad y lbl c = Finset.univ.softmax y c - if c = lbl then 1 else 0 := by rfl

/-- At the true label, `logitGrad` equals `Finset.univ.softmax y lbl - 1`. -/
theorem logitGrad_self {C : Type*} [Fintype C] [DecidableEq C] (y : C → ℝ) (lbl : C) :
    logitGrad y lbl lbl = Finset.univ.softmax y lbl - 1 := by
  simp only [logitGrad_apply, ↓reduceIte]

/-- At any off-target class `c ≠ lbl`, `logitGrad` equals `Finset.univ.softmax y c`. -/
theorem logitGrad_of_ne {C : Type*} [Fintype C] [DecidableEq C] (y : C → ℝ) {lbl c : C}
    (hc : c ≠ lbl) : logitGrad y lbl c = Finset.univ.softmax y c := by
  simp only [logitGrad_apply, hc, ↓reduceIte, sub_zero]

/-- Exact gradient of the cross-entropy loss with respect to the logit vector `y`. -/
theorem hasGradientAt_crossEntropyLoss {C : Type*} [Fintype C] [DecidableEq C]
    (y : EuclideanSpace ℝ C) (lbl : C) :
    HasGradientAt (fun z : EuclideanSpace ℝ C ↦ crossEntropyLoss z lbl)
      (WithLp.toLp 2 fun c ↦ logitGrad y lbl c) y := by
  have hs : (Finset.univ : Finset C).Nonempty := ⟨lbl, Finset.mem_univ lbl⟩
  let pr : C → StrongDual ℝ (EuclideanSpace ℝ C) := fun j ↦ EuclideanSpace.proj (𝕜 := ℝ) j
  have hsum : HasFDerivAt (fun z : EuclideanSpace ℝ C ↦ ∑ j : C, Real.exp (z j))
      (∑ j : C, Real.exp (y j) • pr j) y :=
    HasFDerivAt.fun_sum fun j _ ↦ (Real.hasDerivAt_exp (pr j y)).comp_hasFDerivAt y
      (pr j).hasFDerivAt
  have hderiv : HasFDerivAt (fun z : EuclideanSpace ℝ C ↦ crossEntropyLoss z lbl)
      ((∑ j : C, Real.exp (y j))⁻¹ • ∑ j : C, Real.exp (y j) • pr j - pr lbl) y := by
    simp_rw [crossEntropyLoss_def, Finset.logSumExp_def]
    exact (hsum.log (Finset.sum_exp_pos hs (fun j ↦ y j)).ne').sub (pr lbl).hasFDerivAt
  refine hasGradientAt_iff_hasFDerivAt.mpr ?_
  convert hderiv using 1; ext h
  simp only [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, sub_apply, smul_apply, FunLike.coe_sum, Finset.sum_apply, pr,
    EuclideanSpace.coe_proj, smul_eq_mul, logitGrad_apply, Finset.softmax_apply, mul_sub,
    Finset.sum_sub_distrib, div_eq_inv_mul, Finset.mul_sum, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring

/-- With at least two classes, the true-label logit gradient is strictly negative. -/
theorem logitGrad_self_neg {C : Type*} [Fintype C] [DecidableEq C] (hC : 2 ≤ Fintype.card C)
    (y : C → ℝ) (lbl : C) : logitGrad y lbl lbl < 0 := by
  classical
  have hs : (Finset.univ : Finset C).Nonempty := ⟨lbl, Finset.mem_univ lbl⟩
  have hnt : Nontrivial C := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨j, hj⟩ := exists_ne lbl
  have hsub : Real.exp (y lbl) < ∑ i : C, Real.exp (y i) := by
    rw [← Finset.add_sum_erase Finset.univ (fun i ↦ Real.exp (y i)) (Finset.mem_univ lbl)]
    have hj_le : Real.exp (y j) ≤ ∑ i ∈ Finset.univ.erase lbl, Real.exp (y i) :=
      Finset.single_le_sum (fun i _ ↦ (Real.exp_pos (y i)).le)
        (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
    linarith [Real.exp_pos (y j)]
  have hlt1 : Finset.univ.softmax y lbl < 1 := by
    rw [Finset.softmax_apply]
    exact (div_lt_one (Finset.sum_exp_pos hs y)).mpr hsub
  rw [logitGrad_self]; linarith

/-- For every off-target class `c ≠ lbl`, the logit gradient is strictly positive. -/
theorem logitGrad_ne_pos {C : Type*} [Fintype C] [DecidableEq C] (y : C → ℝ) {lbl c : C}
    (hc : c ≠ lbl) : 0 < logitGrad y lbl c := by
  rw [logitGrad_of_ne y hc]; exact Finset.softmax_pos ⟨c, Finset.mem_univ c⟩ y c

/-- Exact gradient of the cross-entropy loss with respect to the output-layer weight vector for
class `c` when logits have the linear form `y j = ⟪w j, a⟫`. -/
theorem hasGradientAt_crossEntropy_outputWeight {C E : Type*} [Fintype C] [DecidableEq C]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (a : E) (w : C → E) (lbl c : C) :
    HasGradientAt
      (fun u ↦ crossEntropyLoss (fun j ↦ inner ℝ (if j = c then u else w j) a) lbl)
      (logitGrad (fun j ↦ inner ℝ (w j) a) lbl c • a) (w c) := by
  have : Nonempty C := ⟨lbl⟩
  let S₀ : ℝ := ∑ j ∈ Finset.univ.erase c, Real.exp (inner ℝ (w j) a)
  let ψ : ℝ → ℝ := fun t ↦ Real.log (Real.exp t + S₀) - if c = lbl then t else inner ℝ (w lbl) a
  have hfun : (fun u ↦ crossEntropyLoss (fun j ↦ inner ℝ (if j = c then u else w j) a) lbl) =
      fun u ↦ ψ (inner ℝ u a) := by
    ext u; simp only [crossEntropyLoss_apply, Finset.logSumExp_def, ψ]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c)]; simp only [↓reduceIte]
    have herase : ∑ j ∈ Finset.univ.erase c, Real.exp (inner ℝ (if j = c then u else w j) a) =
        S₀ := Finset.sum_congr rfl fun j hj ↦ by
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_erase.mp hj).1]
    rw [herase]; by_cases hcl : c = lbl
    · subst hcl; simp only [↓reduceIte]
    · have hlc : lbl ≠ c := fun h ↦ hcl h.symm; simp only [hcl, hlc, ↓reduceIte]
  have hS₀ : 0 ≤ S₀ := Finset.sum_nonneg fun j _ ↦ (Real.exp_pos _).le
  have hsum_pos : 0 < Real.exp (inner ℝ (w c) a) + S₀ := by
    linarith [Real.exp_pos (inner ℝ (w c) a)]
  have hS_eq : Real.exp (inner ℝ (w c) a) + S₀ = ∑ j : C, Real.exp (inner ℝ (w j) a) :=
    Finset.add_sum_erase Finset.univ (fun j ↦ Real.exp (inner ℝ (w j) a)) (Finset.mem_univ c)
  have hψ : HasDerivAt ψ (logitGrad (fun j ↦ inner ℝ (w j) a) lbl c) (inner ℝ (w c) a) := by
    have h1 := ((Real.hasDerivAt_exp (inner ℝ (w c) a)).add_const S₀).log hsum_pos.ne'
    have h2 : HasDerivAt (fun t ↦ if c = lbl then t else inner ℝ (w lbl) a)
        (if c = lbl then (1 : ℝ) else 0) (inner ℝ (w c) a) := by
      by_cases hcl : c = lbl
      · simp only [hcl, ↓reduceIte]; exact hasDerivAt_id _
      · simp only [hcl, ↓reduceIte]; exact hasDerivAt_const _ _
    convert h1.sub h2 using 1; rw [logitGrad_apply, Finset.softmax_apply, hS_eq]
  have hφ : HasFDerivAt (fun u ↦ inner ℝ u a) (InnerProductSpace.toDual ℝ E a) (w c) := by
    have hfeq : (fun u ↦ inner ℝ u a) = ⇑(InnerProductSpace.toDual ℝ E a) := by
      ext u; simp only [InnerProductSpace.toDual_apply_apply, real_inner_comm]
    rw [hfeq]; exact (InnerProductSpace.toDual ℝ E a).hasFDerivAt
  rw [hfun]; have hcomp := hψ.comp_hasFDerivAt (w c) hφ
  refine hasGradientAt_iff_hasFDerivAt.mpr ?_; rwa [map_smul]

/-- Inner product between the output-layer weight gradients at classes `lbl` and `c`. -/
theorem inner_outputGrad_eq {C E : Type*} [Fintype C] [DecidableEq C]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a : E) (y : C → ℝ) (lbl c : C) :
    inner ℝ (logitGrad y lbl lbl • a) (logitGrad y lbl c • a) =
      logitGrad y lbl lbl * logitGrad y lbl c * ‖a‖ ^ 2 := by
  rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]; ring

/-- Analytical label recovery criterion: for a nonzero activation `a` and at least two classes,
the inner product with the target-class gradient is strictly positive iff `c = lbl`. -/
theorem inner_outputGrad_pos_iff {C E : Type*} [Fintype C] [DecidableEq C]
    (hC : 2 ≤ Fintype.card C) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a : E} (ha : a ≠ 0) (y : C → ℝ) (lbl c : C) :
    0 < inner ℝ (logitGrad y lbl lbl • a) (logitGrad y lbl c • a) ↔ c = lbl := by
  rw [inner_outputGrad_eq]
  have ha2 : 0 < ‖a‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr ha)
  have hneg : logitGrad y lbl lbl < 0 := logitGrad_self_neg hC y lbl
  refine ⟨fun hpos ↦ ?_, fun heq ↦ ?_⟩
  · by_contra hc
    linarith [mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hneg (logitGrad_ne_pos y hc)) ha2]
  · subst heq; exact mul_pos (mul_pos_of_neg_of_neg hneg hneg) ha2

/-- For any off-target class `c ≠ lbl`, the inner product between the target-class and `c`-class
output weight gradients is strictly negative whenever `a ≠ 0` and at least two classes exist. -/
theorem inner_outputGrad_neg_of_ne {C E : Type*} [Fintype C] [DecidableEq C]
    (hC : 2 ≤ Fintype.card C) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a : E} (ha : a ≠ 0) (y : C → ℝ) {lbl c : C} (hc : c ≠ lbl) :
    inner ℝ (logitGrad y lbl lbl • a) (logitGrad y lbl c • a) < 0 := by
  rw [inner_outputGrad_eq]
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (logitGrad_self_neg hC y lbl)
    (logitGrad_ne_pos y hc)) (sq_pos_of_pos (norm_pos_iff.mpr ha))

/-- When there are at least three classes and `a ≠ 0`, `lbl` is uniquely identified as the sole
class whose output-weight gradient has strictly negative inner product with every other class. -/
theorem analytical_label_recovery_unique {C E : Type*} [Fintype C] [DecidableEq C]
    (hC : 3 ≤ Fintype.card C) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a : E} (ha : a ≠ 0) (y : C → ℝ) (lbl c : C) :
    (∀ c' : C, c' ≠ c → inner ℝ (logitGrad y lbl c • a) (logitGrad y lbl c' • a) < 0) ↔
      c = lbl := by
  refine ⟨fun hall ↦ ?_, fun hcl c' hc' ↦ ?_⟩
  · by_contra hc
    have hcard : 1 ≤ ((Finset.univ.erase c).erase lbl).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hc, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ]; omega
    obtain ⟨c', hc'mem⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hcard)
    have hlt := hall c' (Finset.mem_erase.mp (Finset.mem_erase.mp hc'mem).2).1
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq] at hlt
    linarith [mul_pos (logitGrad_ne_pos y hc) (mul_pos
      (logitGrad_ne_pos y (Finset.mem_erase.mp hc'mem).1) (sq_pos_of_pos (norm_pos_iff.mpr ha)))]
  · subst hcl; exact inner_outputGrad_neg_of_ne (by omega) ha y hc'

/-- Concrete `Fin 2`, `E = ℝ` witness showing output-layer gradient differences fail the CFL
label-recovery sign test: the gradient difference swaps sign against the true gradient (`< 0` at
the true label, `> 0` off-label, and same-sign against each step's gradient for both classes), and
the exact same gradient difference arises from the opposite label. -/
theorem gradDiff_label_sign_ambiguity :
    ∃ (y₀ y₁ : Fin 2 → ℝ) (a₀ a₁ : ℝ) (lbl : Fin 2),
      let v₀ : Fin 2 → ℝ := fun c ↦ logitGrad y₀ lbl c • a₀
      let d : Fin 2 → ℝ := fun c ↦ logitGrad y₀ lbl c • a₀ - logitGrad y₁ lbl c • a₁
      inner ℝ (v₀ lbl) (d lbl) < 0 ∧ 0 < inner ℝ (v₀ lbl) (d 1) ∧
      inner ℝ (v₀ 0) (d 0) < 0 ∧ inner ℝ (v₀ 1) (d 1) < 0 ∧
      ∃ (y₀' y₁' : Fin 2 → ℝ) (a₀' a₁' : ℝ),
        ∀ c : Fin 2, logitGrad y₀' 1 c • a₀' - logitGrad y₁' 1 c • a₁' = d c := by
  let y₀ : Fin 2 → ℝ := fun _ ↦ 0
  have hs : ∀ c : Fin 2, Finset.univ.softmax y₀ c = 1 / 2 := fun c ↦ by
    rw [Finset.softmax_apply, Fin.sum_univ_two]; dsimp only [y₀]; norm_num
  have hg00 : logitGrad y₀ 0 0 = -1 / 2 := by rw [logitGrad_self, hs 0]; norm_num
  have hg01 : logitGrad y₀ 0 1 = 1 / 2 := by rw [logitGrad_of_ne _ (by decide), hs 1]
  have hg10 : logitGrad y₀ 1 0 = 1 / 2 := by rw [logitGrad_of_ne _ (by decide), hs 0]
  have hg11 : logitGrad y₀ 1 1 = -1 / 2 := by rw [logitGrad_self, hs 1]; norm_num
  refine ⟨y₀, y₀, 1, 2, 0, ?_, ?_, ?_, ?_, y₀, y₀, 2, 1, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
  · dsimp only; simp only [smul_eq_mul, hg00, RCLike.inner_apply, conj_trivial]; norm_num
  · dsimp only; simp only [smul_eq_mul, hg00, hg01, RCLike.inner_apply, conj_trivial]; norm_num
  · dsimp only; simp only [smul_eq_mul, hg00, RCLike.inner_apply, conj_trivial]; norm_num
  · dsimp only; simp only [smul_eq_mul, hg01, RCLike.inner_apply, conj_trivial]; norm_num
  · dsimp only; simp only [smul_eq_mul, hg00, hg10]; norm_num
  · dsimp only; simp only [smul_eq_mul, hg01, hg11]; norm_num

/-- Concrete `Fin 3`, `E = ℝ` witness showing gradient differences can share the exact same
strictly positive sign at both the true label `0` and an off-target class `1`, giving a positive
off-label inner product `0 < ⟪d 0, d 1⟫`. -/
theorem gradDiff_label_same_sign_fin3 :
    ∃ (y₀ y₁ : Fin 3 → ℝ) (a₀ a₁ : ℝ) (lbl : Fin 3),
      let d : Fin 3 → ℝ := fun c ↦ logitGrad y₀ lbl c • a₀ - logitGrad y₁ lbl c • a₁
      0 < d lbl ∧ 0 < d 1 ∧ 0 < inner ℝ (d lbl) (d 1) := by
  let y₀ : Fin 3 → ℝ := ![0, 0, 0]
  let y₁ : Fin 3 → ℝ := ![0, 0, Real.log 4]
  have hs0 : Finset.univ.softmax y₀ 0 = 1 / 3 ∧ Finset.univ.softmax y₀ 1 = 1 / 3 := by
    constructor <;> (rw [Finset.softmax_apply, Fin.sum_univ_three]; simp [y₀]; norm_num)
  have hs1 : Finset.univ.softmax y₁ 0 = 1 / 6 ∧ Finset.univ.softmax y₁ 1 = 1 / 6 := by
    have h4 : Real.exp (Real.log 4) = 4 := Real.exp_log (by norm_num)
    constructor <;> (rw [Finset.softmax_apply, Fin.sum_univ_three]; simp [y₁, h4]; norm_num)
  have hd0 : logitGrad y₀ 0 0 • (1 : ℝ) - logitGrad y₁ 0 0 • (1 : ℝ) = 1 / 6 := by
    rw [logitGrad_self, logitGrad_self, hs0.1, hs1.1]; norm_num
  have hd1 : logitGrad y₀ 0 1 • (1 : ℝ) - logitGrad y₁ 0 1 • (1 : ℝ) = 1 / 6 := by
    rw [logitGrad_of_ne _ (by decide), logitGrad_of_ne _ (by decide), hs0.2, hs1.2]; norm_num
  refine ⟨y₀, y₁, 1, 1, 0, ?_, ?_, ?_⟩ <;> dsimp only <;> simp only [hd0, hd1] <;> norm_num

/-- Counterexample refuting the literal off-target inequality claim in Remark 4, since
off-target logit gradients are strictly positive rather than
negative. -/
theorem rm_graDif_literal_counterexample :
    ¬ (∀ (y₀ y₁ : Fin 2 → ℝ) (lbl c : Fin 2),
        c ≠ lbl → logitGrad y₀ lbl c < 0 ∧ logitGrad y₁ lbl c < 0) := fun h ↦ by
  linarith [h (fun _ ↦ 0) (fun _ ↦ 0) 0 1 (by decide),
    logitGrad_ne_pos (fun _ : Fin 2 ↦ (0 : ℝ)) (lbl := (0 : Fin 2)) (c := (1 : Fin 2)) (by decide)]

end AnalyticalLabelRecovery

section LogisticRegression

/-- Binary cross-entropy logistic regression loss for sample vectors `x` and labels `lbl`. -/
def logisticLoss {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    (x : Fin n → E) (lbl : Fin n → ℝ) (w : E) (b : ℝ) : ℝ :=
  - ∑ k : Fin n, (lbl k * Real.log (Real.sigmoid (inner ℝ w (x k) + b)) +
    (1 - lbl k) * Real.log (1 - Real.sigmoid (inner ℝ w (x k) + b)))

/-- Definition of `logisticLoss`. -/
theorem logisticLoss_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    (x : Fin n → E) (lbl : Fin n → ℝ) :
    logisticLoss x lbl = fun w b ↦
      - ∑ k : Fin n, (lbl k * Real.log (Real.sigmoid (inner ℝ w (x k) + b)) +
        (1 - lbl k) * Real.log (1 - Real.sigmoid (inner ℝ w (x k) + b))) := by rfl

/-- Evaluation of `logisticLoss`. -/
@[simp] theorem logisticLoss_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (x : Fin n → E) (lbl : Fin n → ℝ) (w : E) (b : ℝ) :
    logisticLoss x lbl w b =
      - ∑ k : Fin n, (lbl k * Real.log (Real.sigmoid (inner ℝ w (x k) + b)) +
        (1 - lbl k) * Real.log (1 - Real.sigmoid (inner ℝ w (x k) + b))) := by rfl

/-- Equivalence between `logisticLoss` and the explicit exponential log-likelihood formula. -/
theorem logisticLoss_eq_exp_form {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (x : Fin n → E) (lbl : Fin n → ℝ) (w : E) (b : ℝ) :
    logisticLoss x lbl w b = - ∑ k : Fin n,
      (lbl k * Real.log (1 / (1 + Real.exp (-(inner ℝ w (x k) + b)))) +
        (1 - lbl k) * Real.log
          (Real.exp (-(inner ℝ w (x k) + b)) / (1 + Real.exp (-(inner ℝ w (x k) + b))))) := by
  rw [logisticLoss_apply]; congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Real.sigmoid_neg, ← Real.sigmoid_mul_rexp_neg, Real.sigmoid_def, one_div, div_eq_mul_inv,
    mul_comm (Real.exp _)]

/-- Weight gradient vector of the logistic regression loss. -/
def logisticWeightGrad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    (x : Fin n → E) (lbl : Fin n → ℝ) (w : E) (b : ℝ) : E :=
  ∑ k : Fin n, (Real.sigmoid (inner ℝ w (x k) + b) - lbl k) • x k

/-- Definition of `logisticWeightGrad`. -/
theorem logisticWeightGrad_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    (x : Fin n → E) (lbl : Fin n → ℝ) :
    logisticWeightGrad x lbl = fun w b ↦
      ∑ k : Fin n, (Real.sigmoid (inner ℝ w (x k) + b) - lbl k) • x k := by rfl

/-- Evaluation of `logisticWeightGrad`. -/
@[simp] theorem logisticWeightGrad_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} (x : Fin n → E) (lbl : Fin n → ℝ) (w : E) (b : ℝ) :
    logisticWeightGrad x lbl w b =
      ∑ k : Fin n, (Real.sigmoid (inner ℝ w (x k) + b) - lbl k) • x k := by rfl

/-- Bias derivative of the logistic regression loss. -/
def logisticBiasGrad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    (x : Fin n → E) (lbl : Fin n → ℝ) (w : E) (b : ℝ) : ℝ :=
  ∑ k : Fin n, (Real.sigmoid (inner ℝ w (x k) + b) - lbl k)

/-- Definition of `logisticBiasGrad`. -/
theorem logisticBiasGrad_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    (x : Fin n → E) (lbl : Fin n → ℝ) :
    logisticBiasGrad x lbl = fun w b ↦
      ∑ k : Fin n, (Real.sigmoid (inner ℝ w (x k) + b) - lbl k) := by rfl

/-- Evaluation of `logisticBiasGrad`. -/
@[simp] theorem logisticBiasGrad_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (x : Fin n → E) (lbl : Fin n → ℝ) (w : E) (b : ℝ) :
    logisticBiasGrad x lbl w b = ∑ k : Fin n, (Real.sigmoid (inner ℝ w (x k) + b) - lbl k) := by
  rfl

private lemma hasDerivAt_neg_bce (l t : ℝ) :
    HasDerivAt
      (fun u ↦ -(l * Real.log (Real.sigmoid u) + (1 - l) * Real.log (1 - Real.sigmoid u)))
      (Real.sigmoid t - l) t := by
  have hσ := Real.hasDerivAt_sigmoid t
  have h1 : HasDerivAt (fun u ↦ Real.log (Real.sigmoid u)) (1 - Real.sigmoid t) t := by
    convert hσ.log (Real.sigmoid_pos t).ne' using 1
    have hne : Real.sigmoid t ≠ 0 := (Real.sigmoid_pos t).ne'; field_simp
  have hsub : HasDerivAt (fun u ↦ 1 - Real.sigmoid u)
      (-(Real.sigmoid t * (1 - Real.sigmoid t))) t := by
    convert (hasDerivAt_const t (1 : ℝ)).sub hσ using 1; ring
  have h1pos : 0 < 1 - Real.sigmoid t := sub_pos.mpr (Real.sigmoid_lt_one t)
  have h2 : HasDerivAt (fun u ↦ Real.log (1 - Real.sigmoid u)) (-Real.sigmoid t) t := by
    convert hsub.log h1pos.ne' using 1
    have hne : 1 - Real.sigmoid t ≠ 0 := h1pos.ne'; field_simp
  convert ((h1.const_mul l).add (h2.const_mul (1 - l))).neg using 1; ring

/-- Exact gradient of `logisticLoss` with respect to the weight vector `w`. -/
theorem hasGradientAt_logisticLoss_weights {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {n : ℕ} (x : Fin n → E) (lbl : Fin n → ℝ)
    (w : E) (b : ℝ) :
    HasGradientAt (fun w' ↦ logisticLoss x lbl w' b)
      (∑ k : Fin n, (Real.sigmoid (inner ℝ w (x k) + b) - lbl k) • x k) w := by
  have hterm : ∀ k : Fin n, HasFDerivAt
      (fun w' : E ↦ -(lbl k * Real.log (Real.sigmoid (inner ℝ w' (x k) + b)) +
        (1 - lbl k) * Real.log (1 - Real.sigmoid (inner ℝ w' (x k) + b))))
      ((Real.sigmoid (inner ℝ w (x k) + b) - lbl k) •
        InnerProductSpace.toDual ℝ E (x k)) w := by
    intro k
    have hbce := hasDerivAt_neg_bce (lbl k) (inner ℝ w (x k) + b)
    have hfeq : (fun w' : E ↦ inner ℝ w' (x k) + b) =
        fun w' ↦ (InnerProductSpace.toDual ℝ E (x k)) w' + b := by
      ext w'; rw [InnerProductSpace.toDual_apply_apply]
      exact congrArg (· + b) (real_inner_comm _ _)
    have hlin : HasFDerivAt (fun w' : E ↦ inner ℝ w' (x k) + b)
        (InnerProductSpace.toDual ℝ E (x k)) w := by
      rw [hfeq]; exact (InnerProductSpace.toDual ℝ E (x k)).hasFDerivAt.add_const b
    change HasFDerivAt
      ((fun u ↦ -(lbl k * Real.log (Real.sigmoid u) +
        (1 - lbl k) * Real.log (1 - Real.sigmoid u))) ∘
        fun w' : E ↦ inner ℝ w' (x k) + b) _ w
    exact hbce.comp_hasFDerivAt w hlin
  have hsum : HasFDerivAt
      (fun w' : E ↦ ∑ k : Fin n, -(lbl k * Real.log (Real.sigmoid (inner ℝ w' (x k) + b)) +
        (1 - lbl k) * Real.log (1 - Real.sigmoid (inner ℝ w' (x k) + b))))
      (∑ k : Fin n,
        (Real.sigmoid (inner ℝ w (x k) + b) - lbl k) • InnerProductSpace.toDual ℝ E (x k)) w :=
    HasFDerivAt.fun_sum fun k _ ↦ hterm k
  refine hasGradientAt_iff_hasFDerivAt.mpr ?_
  convert hsum using 1
  · ext w'; rw [logisticLoss_apply, Finset.sum_neg_distrib]
  · simp only [map_sum, map_smul]

/-- Exact derivative of `logisticLoss` with respect to the scalar bias `b`. -/
theorem hasDerivAt_logisticLoss_bias {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (x : Fin n → E) (lbl : Fin n → ℝ) (w : E) (b : ℝ) :
    HasDerivAt (fun b' ↦ logisticLoss x lbl w b')
      (∑ k : Fin n, (Real.sigmoid (inner ℝ w (x k) + b) - lbl k)) b := by
  have hterm : ∀ k : Fin n, HasDerivAt
      (fun b' : ℝ ↦ -(lbl k * Real.log (Real.sigmoid (inner ℝ w (x k) + b')) +
        (1 - lbl k) * Real.log (1 - Real.sigmoid (inner ℝ w (x k) + b'))))
      (Real.sigmoid (inner ℝ w (x k) + b) - lbl k) b := by
    intro k
    have hbce := hasDerivAt_neg_bce (lbl k) (inner ℝ w (x k) + b)
    have hlin : HasDerivAt (fun b' : ℝ ↦ inner ℝ w (x k) + b') 1 b :=
      (hasDerivAt_id b).const_add (inner ℝ w (x k))
    have hcomp : HasDerivAt
        (fun b' : ℝ ↦ -(lbl k * Real.log (Real.sigmoid (inner ℝ w (x k) + b')) +
          (1 - lbl k) * Real.log (1 - Real.sigmoid (inner ℝ w (x k) + b'))))
        ((Real.sigmoid (inner ℝ w (x k) + b) - lbl k) * 1) b := hbce.comp b hlin
    rwa [mul_one] at hcomp
  have hsum : HasDerivAt
      (fun b' : ℝ ↦ ∑ k : Fin n, -(lbl k * Real.log (Real.sigmoid (inner ℝ w (x k) + b')) +
        (1 - lbl k) * Real.log (1 - Real.sigmoid (inner ℝ w (x k) + b'))))
      (∑ k : Fin n, (Real.sigmoid (inner ℝ w (x k) + b) - lbl k)) b :=
    HasDerivAt.fun_sum fun k _ ↦ hterm k
  convert hsum using 1
  ext b'; rw [logisticLoss_apply, Finset.sum_neg_distrib]

/-- Weight-gradient difference telescopes to the sum of sigmoid differences scaled by samples. -/
theorem logisticWeightGrad_diff_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (x : Fin n → E) (lbl : Fin n → ℝ) (w₀ w₁ : E) (b₀ b₁ : ℝ) :
    logisticWeightGrad x lbl w₁ b₁ - logisticWeightGrad x lbl w₀ b₀ =
      ∑ k : Fin n,
        (Real.sigmoid (inner ℝ w₁ (x k) + b₁) - Real.sigmoid (inner ℝ w₀ (x k) + b₀)) •
          x k := by
  simp only [logisticWeightGrad_apply, ← Finset.sum_sub_distrib, ← sub_smul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; ring_nf

/-- Bias-derivative difference telescopes to the sum of sigmoid differences. -/
theorem logisticBiasGrad_diff_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (x : Fin n → E) (lbl : Fin n → ℝ) (w₀ w₁ : E) (b₀ b₁ : ℝ) :
    logisticBiasGrad x lbl w₁ b₁ - logisticBiasGrad x lbl w₀ b₀ =
      ∑ k : Fin n,
        (Real.sigmoid (inner ℝ w₁ (x k) + b₁) - Real.sigmoid (inner ℝ w₀ (x k) + b₀)) := by
  simp only [logisticBiasGrad_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- Repaired weight gradient-difference identity under DFL stationarity, using `deltaZ zw t i j`
for the transmitted dual difference. -/
theorem logistic_weight_gradDiff_eq {V E : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : V → ℕ} (x : ∀ i : V, Fin (n i) → E) (lbl : ∀ i : V, Fin (n i) → ℝ)
    {ρ : ℝ} {w : ℕ → V → E} {b : ℕ → V → ℝ} {zw : ℕ → V → V → E} {zb : ℕ → V → V → ℝ}
    (hstat : IsDflStationary G ρ
      (fun i p ↦ (logisticWeightGrad (x i) (lbl i) p.1 p.2,
        logisticBiasGrad (x i) (lbl i) p.1 p.2))
      (fun t i ↦ (w t i, b t i)) (fun t i j ↦ (zw t i j, zb t i j)))
    (t : ℕ) (i : V) :
    logisticWeightGrad (x i) (lbl i) (w (t + 1) i) (b (t + 1) i) -
        logisticWeightGrad (x i) (lbl i) (w t i) (b t i) =
      - ∑ j ∈ G.neighborFinset i, edgeSign i j • deltaZ zw t i j +
        (ρ * (G.degree i : ℝ)) • (w t i - w (t + 1) i) := by
  rw [isDflStationary_def] at hstat
  have hg : ∀ s, logisticWeightGrad (x i) (lbl i) (w s i) (b s i) =
      -∑ j ∈ G.neighborFinset i, edgeSign i j • zw s i j -
        (ρ * (G.degree i : ℝ)) • w s i := fun s ↦ by
    have hs := congrArg Prod.fst (hstat s i)
    simp only [Prod.fst_add, Prod.fst_sum, Prod.fst_zero] at hs
    dsimp only [Prod.smul_fst] at hs
    rw [← sub_zero (logisticWeightGrad _ _ _ _), ← hs]; abel
  rw [hg (t + 1), hg t]; simp only [deltaZ_apply, smul_sub, Finset.sum_sub_distrib]; abel

/-- Repaired bias gradient-difference identity under DFL stationarity, using `deltaZ zb t i j`
for the transmitted dual difference. -/
theorem logistic_bias_gradDiff_eq {V E : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : V → ℕ} (x : ∀ i : V, Fin (n i) → E) (lbl : ∀ i : V, Fin (n i) → ℝ)
    {ρ : ℝ} {w : ℕ → V → E} {b : ℕ → V → ℝ} {zw : ℕ → V → V → E} {zb : ℕ → V → V → ℝ}
    (hstat : IsDflStationary G ρ
      (fun i p ↦ (logisticWeightGrad (x i) (lbl i) p.1 p.2,
        logisticBiasGrad (x i) (lbl i) p.1 p.2))
      (fun t i ↦ (w t i, b t i)) (fun t i j ↦ (zw t i j, zb t i j)))
    (t : ℕ) (i : V) :
    logisticBiasGrad (x i) (lbl i) (w (t + 1) i) (b (t + 1) i) -
        logisticBiasGrad (x i) (lbl i) (w t i) (b t i) =
      - ∑ j ∈ G.neighborFinset i, edgeSign i j • deltaZ zb t i j +
        (ρ * (G.degree i : ℝ)) • (b t i - b (t + 1) i) := by
  rw [isDflStationary_def] at hstat
  have hg : ∀ s, logisticBiasGrad (x i) (lbl i) (w s i) (b s i) =
      -∑ j ∈ G.neighborFinset i, edgeSign i j • zb s i j -
        (ρ * (G.degree i : ℝ)) • b s i := fun s ↦ by
    have hs := congrArg Prod.snd (hstat s i)
    simp only [Prod.snd_add, Prod.snd_sum, Prod.snd_zero] at hs
    dsimp only [Prod.smul_snd] at hs
    rw [← sub_zero (logisticBiasGrad _ _ _ _), ← hs]; abel
  rw [hg (t + 1), hg t]; simp only [deltaZ_apply, smul_sub, Finset.sum_sub_distrib]; abel

/-- Repaired single-step gradient-descent variant of the weight gradient-difference identity:
when `w (s + 1) i - w s i = -μ • (∇_w f_i(w_s, b_s) + ∑ B_{i|j} z_{s,i|j} + ρ d_i w_s)`,
`∇_w f_i(w_{t+1}, b_{t+1}) - ∇_w f_i(w_t, b_t)` equals the repaired `deltaZ` and weight-difference
combination with time indices aligned consistently. -/
theorem logistic_weight_gradDiff_gd_eq {V E : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (x : Fin n → E) (lbl : Fin n → ℝ) {μ ρ : ℝ} (hμ : μ ≠ 0)
    {w : ℕ → V → E} {b : ℕ → V → ℝ} {zw : ℕ → V → V → E} (i : V)
    (hgd : ∀ s, w (s + 1) i - w s i = -μ • (logisticWeightGrad x lbl (w s i) (b s i) +
      ∑ j ∈ G.neighborFinset i, edgeSign i j • zw s i j + (ρ * (G.degree i : ℝ)) • w s i))
    (t : ℕ) :
    logisticWeightGrad x lbl (w (t + 1) i) (b (t + 1) i) -
        logisticWeightGrad x lbl (w t i) (b t i) =
      - ∑ j ∈ G.neighborFinset i, edgeSign i j • deltaZ zw t i j +
        (1 / μ) • (w (t + 1) i - w (t + 2) i) +
        (ρ * (G.degree i : ℝ) - 1 / μ) • (w t i - w (t + 1) i) := by
  have hsolve : ∀ s, logisticWeightGrad x lbl (w s i) (b s i) =
      (1 / μ) • (w s i - w (s + 1) i) -
        ∑ j ∈ G.neighborFinset i, edgeSign i j • zw s i j - (ρ * (G.degree i : ℝ)) • w s i := by
    intro s
    have hneg : w s i - w (s + 1) i = -(w (s + 1) i - w s i) := by abel
    have hinv : (1 / μ) • (w s i - w (s + 1) i) =
        logisticWeightGrad x lbl (w s i) (b s i) +
          ∑ j ∈ G.neighborFinset i, edgeSign i j • zw s i j + (ρ * (G.degree i : ℝ)) • w s i := by
      rw [hneg, hgd s, ← neg_smul, neg_neg, smul_smul, one_div, inv_mul_cancel₀ hμ, one_smul]
    rw [hinv]; abel
  rw [hsolve (t + 1), hsolve t]
  simp only [deltaZ_apply, smul_sub, sub_smul, Finset.sum_sub_distrib]; abel

/-- Exact single-sample (`n = 1`) algebraic reconstruction from logistic gradient differences:
whenever the logit changes between iterations `t` and `t + 1`, the scalar bias gradient difference
is nonzero and dividing the weight gradient difference by it recovers `x 0` exactly. -/
theorem logistic_recover_sample_of_ne {V E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : Fin 1 → E) (lbl : Fin 1 → ℝ) (w : ℕ → V → E) (b : ℕ → V → ℝ) (t : ℕ) (i : V)
    (hne : inner ℝ (w (t + 1) i) (x 0) + b (t + 1) i ≠ inner ℝ (w t i) (x 0) + b t i) :
    let weightDiff := logisticWeightGrad x lbl (w (t + 1) i) (b (t + 1) i) -
      logisticWeightGrad x lbl (w t i) (b t i)
    let biasDiff := logisticBiasGrad x lbl (w (t + 1) i) (b (t + 1) i) -
      logisticBiasGrad x lbl (w t i) (b t i)
    biasDiff ≠ 0 ∧ biasDiff⁻¹ • weightDiff = x 0 := by
  intro weightDiff biasDiff
  have hw : weightDiff = (Real.sigmoid (inner ℝ (w (t + 1) i) (x 0) + b (t + 1) i) -
      Real.sigmoid (inner ℝ (w t i) (x 0) + b t i)) • x 0 := by
    dsimp [weightDiff]; rw [logisticWeightGrad_diff_eq, Fin.sum_univ_one]
  have hb : biasDiff = Real.sigmoid (inner ℝ (w (t + 1) i) (x 0) + b (t + 1) i) -
      Real.sigmoid (inner ℝ (w t i) (x 0) + b t i) := by
    dsimp [biasDiff]; rw [logisticBiasGrad_diff_eq, Fin.sum_univ_one]
  have hb_ne : biasDiff ≠ 0 := hb ▸ sub_ne_zero.mpr (Real.sigmoid_injective.ne hne)
  refine ⟨hb_ne, ?_⟩
  rw [hw, ← hb, smul_smul, inv_mul_cancel₀ hb_ne, one_smul]

/-- Exact single-sample (`n_i = 1`) reconstruction directly from the DFL dual differences and
weight/bias differences under `IsDflStationary`. -/
theorem logistic_recover_sample_dfl_of_ne {V E : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : V → ℕ} (x : ∀ j : V, Fin (n j) → E) (lbl : ∀ j : V, Fin (n j) → ℝ)
    {ρ : ℝ} {w : ℕ → V → E} {b : ℕ → V → ℝ} {zw : ℕ → V → V → E} {zb : ℕ → V → V → ℝ}
    (hstat : IsDflStationary G ρ
      (fun j p ↦ (logisticWeightGrad (x j) (lbl j) p.1 p.2,
        logisticBiasGrad (x j) (lbl j) p.1 p.2))
      (fun t j ↦ (w t j, b t j)) (fun t j k ↦ (zw t j k, zb t j k)))
    (t : ℕ) (i : V) (hn : n i = 1)
    (hne : inner ℝ (w (t + 1) i) (x i ⟨0, by omega⟩) + b (t + 1) i ≠
      inner ℝ (w t i) (x i ⟨0, by omega⟩) + b t i) :
    (- ∑ j ∈ G.neighborFinset i, edgeSign i j • deltaZ zb t i j +
        (ρ * (G.degree i : ℝ)) • (b t i - b (t + 1) i))⁻¹ •
      (- ∑ j ∈ G.neighborFinset i, edgeSign i j • deltaZ zw t i j +
        (ρ * (G.degree i : ℝ)) • (w t i - w (t + 1) i)) = x i ⟨0, by omega⟩ := by
  let e : Fin 1 ≃ Fin (n i) := finCongr hn.symm
  let x' : Fin 1 → E := fun k ↦ x i (e k)
  let lbl' : Fin 1 → ℝ := fun k ↦ lbl i (e k)
  have hw_eq : logisticWeightGrad x' lbl' (w (t + 1) i) (b (t + 1) i) -
      logisticWeightGrad x' lbl' (w t i) (b t i) =
      - ∑ j ∈ G.neighborFinset i, edgeSign i j • deltaZ zw t i j +
        (ρ * (G.degree i : ℝ)) • (w t i - w (t + 1) i) := by
    rw [← logistic_weight_gradDiff_eq G x lbl hstat t i]
    congr 1 <;> simp only [logisticWeightGrad_apply] <;>
      exact e.sum_comp fun k ↦ (Real.sigmoid (inner ℝ _ (x i k) + _) - lbl i k) • x i k
  have hb_eq : logisticBiasGrad x' lbl' (w (t + 1) i) (b (t + 1) i) -
      logisticBiasGrad x' lbl' (w t i) (b t i) =
      - ∑ j ∈ G.neighborFinset i, edgeSign i j • deltaZ zb t i j +
        (ρ * (G.degree i : ℝ)) • (b t i - b (t + 1) i) := by
    rw [← logistic_bias_gradDiff_eq G x lbl hstat t i]
    congr 1 <;> simp only [logisticBiasGrad_apply] <;>
      exact e.sum_comp fun k ↦ Real.sigmoid (inner ℝ _ (x i k) + _) - lbl i k
  have hrec := (logistic_recover_sample_of_ne x' lbl' w b t i hne).2
  dsimp only [x'] at hrec; rw [← hw_eq, ← hb_eq]; exact hrec

private lemma mutualInfoRV_le_self {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → α} {Y : Ω → β}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    mutualInfoRV X Y P ≤ mutualInfoRV X X P := by
  have hzero_YX : condMutualInfoRV Y X X P = 0 := by
    simpa using condMutualInfoRV_eq_zero_of_indepFun_of_comp hY hX aemeasurable_const
      (g := fun p : α × Unit ↦ p.1) measurable_fst (indepFun_const_left (μ := P) () _)
  have hprod : mutualInfoRV X (fun ω ↦ (Y ω, X ω)) P = mutualInfoRV X X P := by
    rw [mutualInfoRV_prod_right_eq_add hX hY hX,
      (condMutualInfoRV_comm hX hY hX).trans hzero_YX, add_zero]
  calc mutualInfoRV X Y P = mutualInfoRV X (Prod.fst ∘ fun ω ↦ (Y ω, X ω)) P := rfl
    _ ≤ mutualInfoRV X (fun ω ↦ (Y ω, X ω)) P :=
        mutualInfoRV_comp_le hX (hY.prodMk hX) measurable_id measurable_fst
    _ = mutualInfoRV X X P := hprod

/-- Information-theoretic equivalence for `n_i = 1` logistic regression: whenever the logit changes
between iterations `t` and `t + 1` pointwise, observing the single gradient difference
`(weightGradDiff, biasGradDiff)` reveals the same mutual information about `Xsample` as observing
`Xsample` itself. -/
theorem logistic_sample_mutualInfo_eq_self {V E Ω : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (W : ℕ → V → Ω → E) (B : ℕ → V → Ω → ℝ) (Xsample : Ω → E) (lbl : Ω → ℝ)
    (t : ℕ) (i : V)
    (hW1 : Measurable (W (t + 1) i)) (hW0 : Measurable (W t i))
    (hB1 : Measurable (B (t + 1) i)) (hB0 : Measurable (B t i)) (hX : Measurable Xsample)
    (hne : ∀ ω, inner ℝ (W (t + 1) i ω) (Xsample ω) + B (t + 1) i ω ≠
      inner ℝ (W t i ω) (Xsample ω) + B t i ω) :
    let weightGradDiff : Ω → E := fun ω ↦
      logisticWeightGrad (fun _ : Fin 1 ↦ Xsample ω) (fun _ ↦ lbl ω) (W (t + 1) i ω)
        (B (t + 1) i ω) -
      logisticWeightGrad (fun _ : Fin 1 ↦ Xsample ω) (fun _ ↦ lbl ω) (W t i ω) (B t i ω)
    let biasGradDiff : Ω → ℝ := fun ω ↦
      logisticBiasGrad (fun _ : Fin 1 ↦ Xsample ω) (fun _ ↦ lbl ω) (W (t + 1) i ω)
        (B (t + 1) i ω) -
      logisticBiasGrad (fun _ : Fin 1 ↦ Xsample ω) (fun _ ↦ lbl ω) (W t i ω) (B t i ω)
    mutualInfoRV Xsample (fun ω ↦ (weightGradDiff ω, biasGradDiff ω)) P =
      mutualInfoRV Xsample Xsample P := by
  intro weightGradDiff biasGradDiff
  have : MeasurableSMul₂ ℝ E := ContinuousSMul.measurableSMul₂
  have hb_eq : biasGradDiff = fun ω ↦
      Real.sigmoid (inner ℝ (W (t + 1) i ω) (Xsample ω) + B (t + 1) i ω) -
        Real.sigmoid (inner ℝ (W t i ω) (Xsample ω) + B t i ω) := by
    ext ω; dsimp [biasGradDiff]; rw [logisticBiasGrad_diff_eq, Fin.sum_univ_one]
  have hw_eq : weightGradDiff = fun ω ↦ biasGradDiff ω • Xsample ω := by
    ext ω; dsimp [weightGradDiff]; rw [hb_eq, logisticWeightGrad_diff_eq, Fin.sum_univ_one]
  have hb_meas : Measurable biasGradDiff := by
    rw [hb_eq]; exact (continuous_sigmoid.measurable.comp ((continuous_inner.measurable.comp
        (hW1.prodMk hX)).add hB1)).sub (continuous_sigmoid.measurable.comp
      ((continuous_inner.measurable.comp (hW0.prodMk hX)).add hB0))
  have hw_meas : Measurable weightGradDiff := by rw [hw_eq]; exact hb_meas.smul hX
  let dec : E × ℝ → E := fun p ↦ p.2⁻¹ • p.1
  have hdec_meas : Measurable dec := (measurable_inv.comp measurable_snd).smul measurable_fst
  have hcomp : dec ∘ (fun ω ↦ (weightGradDiff ω, biasGradDiff ω)) = Xsample := by
    ext ω; exact (logistic_recover_sample_of_ne (fun _ : Fin 1 ↦ Xsample ω) (fun _ ↦ lbl ω)
      (fun s _ ↦ W s i ω) (fun s _ ↦ B s i ω) t i (hne ω)).2
  refine le_antisymm
    (mutualInfoRV_le_self hX.aemeasurable (hw_meas.prodMk hb_meas).aemeasurable) ?_
  nth_rw 2 [← hcomp]
  exact mutualInfoRV_comp_le hX.aemeasurable (hw_meas.prodMk hb_meas).aemeasurable
    measurable_id hdec_meas

/-- Zero privacy gap corollary: whenever `t < tMax`, `i ∈ honest`, and `Xsample` is recovered
from the observed gradient difference `gradVal (t + 1) i - gradVal t i` inside `dflLowerObs`,
the conditional mutual information `I_P(Xsample; honestGrads | dflLowerObs)` vanishes. -/
theorem logistic_privacyGap_eq_zero {V D E β Ω : Type*} [DecidableEq V]
    (G : SimpleGraph V) (honest : Finset V) (tMax t : ℕ) (ht : t < tMax)
    (i : V) (hi : i ∈ honest)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace D] [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : Ω → V → D) (W gradVal : Ω → ℕ → V → (E × ℝ))
    (Xsample : Ω → E) (honestGrads : Ω → β)
    (hX : Measurable X) (hW : Measurable W) (hg : Measurable gradVal)
    (hXsample : Measurable Xsample) (hhonest : Measurable honestGrads)
    (hrec : ∀ ω, (gradVal ω (t + 1) i - gradVal ω t i).2⁻¹ •
      (gradVal ω (t + 1) i - gradVal ω t i).1 = Xsample ω) :
    condMutualInfoRV Xsample honestGrads
      (fun ω ↦ dflLowerObs G honest tMax (X ω) (W ω) (gradVal ω)) P = 0 := by
  have : MeasurableSMul₂ ℝ E := ContinuousSMul.measurableSMul₂
  let Z := fun ω ↦ dflLowerObs G honest tMax (X ω) (W ω) (gradVal ω)
  have hZ : Measurable Z := Measurable.dflLowerObs hX hW hg
  let Obs := ({j : V // j ∉ honest} → D) × (Fin (tMax + 1) → V → E × ℝ) ×
    (Fin (tMax + 1) → {j : V // j ∉ honest} → E × ℝ) ×
    (Fin tMax → {j : V // j ∈ honest} → E × ℝ) ×
    (Fin (tMax + 1) → HonestComponent G honest → E × ℝ)
  let dec : Obs × Unit → E := fun p ↦
    (p.1.2.2.2.1 ⟨t, ht⟩ ⟨i, hi⟩).2⁻¹ • (p.1.2.2.2.1 ⟨t, ht⟩ ⟨i, hi⟩).1
  have hdec_meas : Measurable dec := by
    have hd : Measurable fun p : Obs × Unit ↦ p.1.2.2.2.1 ⟨t, ht⟩ ⟨i, hi⟩ :=
      (measurable_pi_apply (⟨i, hi⟩ : {j : V // j ∈ honest})).comp ((measurable_pi_apply
        (⟨t, ht⟩ : Fin tMax)).comp (measurable_fst.comp (measurable_snd.comp
          (measurable_snd.comp (measurable_snd.comp measurable_fst)))))
    exact (measurable_inv.comp (measurable_snd.comp hd)).smul (measurable_fst.comp hd)
  have hX_eq : (fun ω ↦ dec (Z ω, ())) = Xsample := by
    ext ω; dsimp [dec, Z]; rw [dflLowerObs_def]; exact hrec ω
  have hzero := condMutualInfoRV_eq_zero_of_indepFun_of_comp hhonest.aemeasurable hZ.aemeasurable
    aemeasurable_const hdec_meas (indepFun_const_left (μ := P) () _)
  rw [hX_eq] at hzero
  exact (condMutualInfoRV_comm hXsample.aemeasurable hhonest.aemeasurable hZ.aemeasurable).trans
    hzero

/-- Specialization of `logistic_privacyGap_eq_zero` to `n_i = 1` logistic regression gradients when
node `i ∈ honest` experiences a logit change at iteration `t < tMax`. -/
theorem logistic_privacyGap_eq_zero_of_ne {V D E β Ω : Type*} [DecidableEq V]
    (G : SimpleGraph V) (honest : Finset V) (tMax t : ℕ) (ht : t < tMax)
    (i : V) (hi : i ∈ honest)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace D] [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : Ω → V → D) (W gradVal : Ω → ℕ → V → (E × ℝ))
    (Xsample : Ω → E) (lbl : Ω → ℝ) (honestGrads : Ω → β)
    (hX : Measurable X) (hW : Measurable W) (hg : Measurable gradVal)
    (hXsample : Measurable Xsample) (hhonest : Measurable honestGrads)
    (hgrad_eq : ∀ ω s, gradVal ω s i =
      (logisticWeightGrad (fun _ : Fin 1 ↦ Xsample ω) (fun _ ↦ lbl ω) (W ω s i).1 (W ω s i).2,
        logisticBiasGrad (fun _ : Fin 1 ↦ Xsample ω) (fun _ ↦ lbl ω) (W ω s i).1 (W ω s i).2))
    (hne : ∀ ω, inner ℝ (W ω (t + 1) i).1 (Xsample ω) + (W ω (t + 1) i).2 ≠
      inner ℝ (W ω t i).1 (Xsample ω) + (W ω t i).2) :
    condMutualInfoRV Xsample honestGrads
      (fun ω ↦ dflLowerObs G honest tMax (X ω) (W ω) (gradVal ω)) P = 0 := by
  refine logistic_privacyGap_eq_zero G honest tMax t ht i hi X W gradVal Xsample honestGrads
    hX hW hg hXsample hhonest fun ω ↦ ?_
  rw [hgrad_eq ω (t + 1), hgrad_eq ω t, Prod.fst_sub, Prod.snd_sub]
  exact (logistic_recover_sample_of_ne (fun _ : Fin 1 ↦ Xsample ω) (fun _ ↦ lbl ω)
    (fun s _ ↦ (W ω s i).1) (fun s _ ↦ (W ω s i).2) t i (hne ω)).2

end LogisticRegression

section LiteralCounterexamples

/-- Repaired cumulative-difference identity for PDMM (`θ = 1`): `deltaZ z t j i` includes the
additional `(2 * ρ * edgeSign i j) • w t i` term omitted from the cumulative sum display. -/
theorem repaired_eq_zdif {V E : Type*} [LinearOrder V] [AddCommGroup E] [Module ℝ E]
    {G : SimpleGraph V} {ρ : ℝ} {w : ℕ → V → E} {z : ℕ → V → V → E}
    (haux : IsDflAuxUpdate G 1 ρ w z) {t : ℕ} {i j : V} (hadj : G.Adj i j) :
    deltaZ z t j i =
      ∑ τ ∈ Finset.range t, (deltaZ z τ i j - deltaZ z τ j i) +
        (z 0 i j - z 0 j i) + (2 * ρ * edgeSign i j) • w t i := by
  rw [isDflAuxUpdate_def] at haux; have hstep := haux t i j hadj
  simp only [sub_self, zero_smul, zero_add, one_smul] at hstep
  rw [deltaZ_apply, hstep, z_eq_z_zero_add_sum_delta z t i j, z_eq_z_zero_add_sum_delta z t j i,
    Finset.sum_sub_distrib]; abel

private def altWeight (t : ℕ) (i : Fin 2) : ℝ := if (t + i.1) % 2 = 0 then 0 else 1

private def altBias (t : ℕ) (i : Fin 2) : ℝ := -altWeight t i

private def altZw (t : ℕ) (i j : Fin 2) : ℝ :=
  if i = 0 ∧ j = 1 then 1 / 2 - altWeight t 0
  else if i = 1 ∧ j = 0 then 1 / 2 + altWeight t 1 else 0

private def altZb (t : ℕ) (i j : Fin 2) : ℝ :=
  if i = 0 ∧ j = 1 then 1 / 2 + altWeight t 0
  else if i = 1 ∧ j = 0 then 1 / 2 - altWeight t 1 else 0

private lemma altWeight_succ_zero (t : ℕ) : altWeight (t + 1) 0 = altWeight t 1 := by
  simp only [altWeight, Fin.val_zero, Fin.val_one, add_zero]

private lemma altWeight_succ_one (t : ℕ) : altWeight (t + 1) 1 = altWeight t 0 := by
  simp only [altWeight, Fin.val_zero, Fin.val_one, add_zero, show (t + 1 + 1) % 2 = t % 2 by omega]

private lemma top2_nb : ∀ i : Fin 2,
    (⊤ : SimpleGraph (Fin 2)).neighborFinset i = {1 - i} ∧
      (⊤ : SimpleGraph (Fin 2)).degree i = 1 := Fin.forall_fin_two.mpr
  ⟨have h : (⊤ : SimpleGraph (Fin 2)).neighborFinset 0 = {1} := by ext x; fin_cases x <;> simp
   ⟨h, by rw [← SimpleGraph.card_neighborFinset_eq_degree, h, Finset.card_singleton]⟩,
   have h : (⊤ : SimpleGraph (Fin 2)).neighborFinset 1 = {0} := by ext x; fin_cases x <;> simp
   ⟨h, by rw [← SimpleGraph.card_neighborFinset_eq_degree, h, Finset.card_singleton]⟩⟩

/-- Concrete 2-node logistic regression counterexample (`n = 1`, `ρ = 1`, `θ = 1`, binary labels
`0` and `1`) satisfying both `IsDflStationary` and `IsDflAuxUpdate` at every iteration, where at
`t = 1` the literal `Δz^(t)` (`deltaZ z 0`) formula fails while the repaired `deltaZ z 1` identity
holds for both weights and biases. -/
theorem equ_bound1_lr_literal_counterexample :
    ∃ (x : Fin 2 → Fin 1 → ℝ) (lbl : Fin 2 → Fin 1 → ℝ)
      (w : ℕ → Fin 2 → ℝ) (b : ℕ → Fin 2 → ℝ) (zw zb : ℕ → Fin 2 → Fin 2 → ℝ),
      let G : SimpleGraph (Fin 2) := ⊤
      (∀ i k, lbl i k = 0 ∨ lbl i k = 1) ∧
      IsDflStationary G 1
        (fun i p ↦ (logisticWeightGrad (x i) (lbl i) p.1 p.2,
          logisticBiasGrad (x i) (lbl i) p.1 p.2))
        (fun t i ↦ (w t i, b t i)) (fun t i j ↦ (zw t i j, zb t i j)) ∧
      IsDflAuxUpdate G 1 1 (fun t i ↦ (w t i, b t i)) (fun t i j ↦ (zw t i j, zb t i j)) ∧
      logisticWeightGrad (x 0) (lbl 0) (w 2 0) (b 2 0) -
          logisticWeightGrad (x 0) (lbl 0) (w 1 0) (b 1 0) =
        - ∑ j ∈ G.neighborFinset 0, edgeSign 0 j • deltaZ zw 1 0 j +
          (1 * (G.degree 0 : ℝ)) • (w 1 0 - w 2 0) ∧
      logisticWeightGrad (x 0) (lbl 0) (w 2 0) (b 2 0) -
          logisticWeightGrad (x 0) (lbl 0) (w 1 0) (b 1 0) ≠
        - ∑ j ∈ G.neighborFinset 0, edgeSign 0 j • deltaZ zw 0 0 j +
          (1 * (G.degree 0 : ℝ)) • (w 1 0 - w 2 0) ∧
      logisticBiasGrad (x 0) (lbl 0) (w 2 0) (b 2 0) -
          logisticBiasGrad (x 0) (lbl 0) (w 1 0) (b 1 0) =
        - ∑ j ∈ G.neighborFinset 0, edgeSign 0 j • deltaZ zb 1 0 j +
          (1 * (G.degree 0 : ℝ)) • (b 1 0 - b 2 0) ∧
      logisticBiasGrad (x 0) (lbl 0) (w 2 0) (b 2 0) -
          logisticBiasGrad (x 0) (lbl 0) (w 1 0) (b 1 0) ≠
        - ∑ j ∈ G.neighborFinset 0, edgeSign 0 j • deltaZ zb 0 0 j +
          (1 * (G.degree 0 : ℝ)) • (b 1 0 - b 2 0) := by
  let x : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ 1
  let lbl : Fin 2 → Fin 1 → ℝ := fun i _ ↦ if i = 0 then 1 else 0
  have hstat : IsDflStationary (⊤ : SimpleGraph (Fin 2)) 1
      (fun i p ↦ (logisticWeightGrad (x i) (lbl i) p.1 p.2,
        logisticBiasGrad (x i) (lbl i) p.1 p.2))
      (fun t i ↦ (altWeight t i, altBias t i)) (fun t i j ↦ (altZw t i j, altZb t i j)) := by
    rw [isDflStationary_def]; intro t; rw [Fin.forall_fin_two]; constructor
    · rw [(top2_nb 0).1, (top2_nb 0).2]; ext <;>
        simp [logisticWeightGrad_apply, logisticBiasGrad_apply, x, lbl, altBias, altZw, altZb,
          edgeSign_def] <;> ring
    · rw [(top2_nb 1).1, (top2_nb 1).2]; ext <;>
        simp [logisticWeightGrad_apply, logisticBiasGrad_apply, x, lbl, altBias, altZw, altZb,
          edgeSign_def]
  have haux : IsDflAuxUpdate (⊤ : SimpleGraph (Fin 2)) 1 1
      (fun t i ↦ (altWeight t i, altBias t i)) (fun t i j ↦ (altZw t i j, altZb t i j)) := by
    rw [isDflAuxUpdate_def]; intro t i j hadj; fin_cases i <;> fin_cases j
    · exact absurd rfl hadj
    · ext <;> simp [altZw, altZb, altBias, altWeight_succ_one, edgeSign_def] <;> ring
    · ext <;> simp [altZw, altZb, altBias, altWeight_succ_zero, edgeSign_def] <;> ring
    · exact absurd rfl hadj
  refine ⟨x, lbl, altWeight, altBias, altZw, altZb, fun i k ↦ ?_, hstat, haux, ?_, ?_, ?_, ?_⟩
  · fin_cases i <;> simp [lbl]
  · exact logistic_weight_gradDiff_eq (⊤ : SimpleGraph (Fin 2)) x lbl hstat 1 0
  · rw [(top2_nb 0).1, (top2_nb 0).2, Finset.sum_singleton]
    simp [logisticWeightGrad_apply, x, lbl, altWeight, altBias, altZw, deltaZ_apply, edgeSign_def]
    norm_num
  · exact logistic_bias_gradDiff_eq (⊤ : SimpleGraph (Fin 2)) x lbl hstat 1 0
  · rw [(top2_nb 0).1, (top2_nb 0).2, Finset.sum_singleton]
    simp [logisticBiasGrad_apply, x, lbl, altWeight, altBias, altZb, deltaZ_apply, edgeSign_def]
    norm_num

private def pdmmTwoNodeZ : ℕ → Fin 2 → Fin 2 → ℝ
  | 0, _, _ => 0
  | t + 1, j, i => pdmmTwoNodeZ t i j + (2 * 1 * edgeSign i j)

/-- Concrete 2-node PDMM (`θ = 1`, `ρ = 1`) counterexample showing the literal cumulative-sum
equation at `t = 0` (`z 0 i j - z 0 j i = deltaZ z 0 j i`, omitting
`(2 * ρ * edgeSign i j) • w 0 i`) is false (`0 ≠ 2`), while the repaired cumulative-sum identity
holds at every iteration. -/
theorem eq_zdif_literal_counterexample :
    ∃ (w : ℕ → Fin 2 → ℝ) (z : ℕ → Fin 2 → Fin 2 → ℝ),
      let G : SimpleGraph (Fin 2) := ⊤
      (∀ t i, w t i ≠ 0) ∧
      IsDflAuxUpdate G 1 1 w z ∧
      (∀ t i j, G.Adj i j → deltaZ z t j i =
        ∑ τ ∈ Finset.range t, (deltaZ z τ i j - deltaZ z τ j i) +
          (z 0 i j - z 0 j i) + (2 * 1 * edgeSign i j) • w t i) ∧
      z 0 0 1 - z 0 1 0 ≠ deltaZ z 0 1 0 := by
  let w : ℕ → Fin 2 → ℝ := fun _ _ ↦ 1
  have haux : IsDflAuxUpdate (⊤ : SimpleGraph (Fin 2)) 1 1 w pdmmTwoNodeZ := by
    rw [isDflAuxUpdate_def]; intro t i j _; simp [pdmmTwoNodeZ, w]
  refine ⟨w, pdmmTwoNodeZ, fun _ _ ↦ one_ne_zero, haux,
    fun t i j hadj ↦ repaired_eq_zdif haux hadj, ?_⟩
  simp [deltaZ_apply, pdmmTwoNodeZ, edgeSign_def]

end LiteralCounterexamples

end Papers.arxiv_2407_09324
