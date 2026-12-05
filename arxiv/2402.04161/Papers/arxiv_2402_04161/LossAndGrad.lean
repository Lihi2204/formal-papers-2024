module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashok Vardhan Makkuva, Marco Bondaschi,
   Adway Girish, Alliot Nagle, Martin Jaggi, Hyeji Kim, Michael Gastpar, "Attention with Markov:
   A Framework for Principled Analysis of Transformers via Markov Chains", arXiv:2402.04161
   (v1), https://arxiv.org/abs/2402.04161. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2402_04161.Transformer
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic

/-!
# Population Loss KL Decomposition and Gradient Computation

This module formalizes Lemma 1 (`lmm:loss_kl`), Remark 3, layer differentiability away from
ReLU kinks and at $\mathbf{W}_2 = 0$ / $\mathbf{a} = 0$, Lemma 2 (`lmm:grad_comp`) in both
Fréchet-derivative (`HasFDerivAt`) and Euclidean-gradient (`∇` / `HasGradientAt`) form, Remark 4,
and explicit ReLU-kink non-differentiability counterexamples to the unguarded statement of
Lemma 2.

## Main declarations

* `Papers.arxiv_2402_04161.differentiableAt_euclidean_iff`,
  `Papers.arxiv_2402_04161.continuousAt_euclidean_iff`: Coordinatewise calculus criteria on
  `EuclideanSpace ℝ (Fin k)`.
* `Papers.arxiv_2402_04161.untiedLoss_eq_kl_add_entropyRate`,
  `Papers.arxiv_2402_04161.tiedLoss_eq_kl_add_entropyRate`,
  `Papers.arxiv_2402_04161.entropyRate_le_untiedLoss`,
  `Papers.arxiv_2402_04161.untiedLoss_eq_entropyRate_iff`,
  `Papers.arxiv_2402_04161.isGlobalMin_untiedLoss_of_predProb_eq`: Lemma 1 (`lmm:loss_kl`) and
  Remark 3 characterizing global minima of the population cross-entropy loss.
* `Papers.arxiv_2402_04161.differentiable_attnOut`, `Papers.arxiv_2402_04161.continuous_ffOut`,
  `Papers.arxiv_2402_04161.differentiableAt_logit_of_ne_zero`,
  `Papers.arxiv_2402_04161.differentiableAt_logit_of_W_2_zero`,
  `Papers.arxiv_2402_04161.hasFDerivAt_logit_of_a_zero`: Continuity and differentiability of
  attention, feed-forward, and logit layers off ReLU kinks and at $\mathbf{W}_2 = 0$ or
  $\mathbf{a} = 0$.
* `Papers.arxiv_2402_04161.hasFDerivAt_untiedLoss`,
  `Papers.arxiv_2402_04161.hasFDerivAt_untiedLoss_cond`,
  `Papers.arxiv_2402_04161.gradient_untiedLoss_eq`,
  `Papers.arxiv_2402_04161.gradient_untiedLoss_eq_cond`,
  `Papers.arxiv_2402_04161.gradient_tiedLoss_eq_cond`: Lemma 2 (`lmm:grad_comp`) and Remark 4.
* `Papers.arxiv_2402_04161.not_differentiableAt_tiedLoss_at_relu_kink`,
  `Papers.arxiv_2402_04161.not_differentiableAt_untiedLoss_at_relu_kink`: Counterexamples
  showing that `untiedLoss` and `tiedLoss` can fail to be differentiable at ReLU kinks.

## Source correspondence

* Appendix B (`proofs.tex:8-26, 434-458`): Lemma 1 (`lmm:loss_kl`) and Remark 3.
* Appendix B (`proofs.tex:29-46, 460-493`): Lemma 2 (`lmm:grad_comp`) and Remark 4.

## Formalization Notes

Lemma 2 (`proofs.tex:29-39, 460-493`) states the gradient formula $\nabla_{\mathbf{w}}
L(\bar{\boldsymbol{\theta}})$ unconditionally for all $\bar{\boldsymbol{\theta}} \in
\mathbb{R}^D$, omitting the regularity condition that $\mathrm{logit}_n$ be differentiable (for
instance when no ReLU pre-activation $(\mathbf{W}_1 \mathbf{y}_n)_j$ vanishes, or when
$\mathbf{W}_2 = 0$ or $\mathbf{a} = 0$). See `not_differentiableAt_tiedLoss_at_relu_kink` and
`not_differentiableAt_untiedLoss_at_relu_kink`.
-/

public section

namespace Papers.arxiv_2402_04161

open Real BigOperators InnerProductSpace InformationTheory
open scoped Gradient Topology

/-! ### 1. Coordinatewise Calculus Helpers on `EuclideanSpace` -/

theorem differentiableAt_euclidean_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {f : E → EuclideanSpace ℝ (Fin k)} {x : E} :
    DifferentiableAt ℝ f x ↔ ∀ i : Fin k, DifferentiableAt ℝ (fun y ↦ f y i) x := by
  let e := EuclideanSpace.equiv (Fin k) ℝ
  constructor
  · intro hf i
    exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k ↦ ℝ) i).comp
      e.toContinuousLinearMap).differentiableAt.comp x hf
  · intro hf
    exact e.symm.toContinuousLinearEquiv.toContinuousLinearMap.differentiableAt.comp x
      (differentiableAt_pi.mpr hf)

theorem differentiable_euclidean_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {f : E → EuclideanSpace ℝ (Fin k)} :
    Differentiable ℝ f ↔ ∀ i : Fin k, Differentiable ℝ (fun y ↦ f y i) :=
  ⟨fun h i x ↦ (differentiableAt_euclidean_iff.mp (h x)) i,
    fun h x ↦ differentiableAt_euclidean_iff.mpr (fun i ↦ h i x)⟩

theorem continuousAt_euclidean_iff {E : Type*} [TopologicalSpace E]
    {k : ℕ} {f : E → EuclideanSpace ℝ (Fin k)} {x : E} :
    ContinuousAt f x ↔ ∀ i : Fin k, ContinuousAt (fun y ↦ f y i) x := by
  let e := EuclideanSpace.equiv (Fin k) ℝ
  constructor
  · intro hf i
    exact ((continuous_apply i).continuousAt.comp (e.continuousAt.comp hf))
  · intro hf
    exact e.symm.continuous.continuousAt.comp (continuousAt_pi.mpr hf)

theorem continuous_euclidean_iff {E : Type*} [TopologicalSpace E]
    {k : ℕ} {f : E → EuclideanSpace ℝ (Fin k)} :
    Continuous f ↔ ∀ i : Fin k, Continuous (fun y ↦ f y i) :=
  ⟨fun h i ↦ (continuous_apply i).comp ((EuclideanSpace.equiv (Fin k) ℝ).continuous.comp h),
    fun h ↦ (EuclideanSpace.equiv (Fin k) ℝ).symm.continuous.comp (continuous_pi h)⟩

/-! ### 2. Lemma 1 (`lmm:loss_kl`) and Remark 3 -/

/-- Lemma 1 (`lmm:loss_kl`): Population cross-entropy loss `untiedLoss` decomposes as the
expected conditional KL divergence between the true Markov kernel and the transformer prediction
plus the entropy rate $H(x_{n+1} \mid x_n)$ (for $p + q \ne 0$, in particular $(p, q) \in
(0, 1)^2$). -/
theorem untiedLoss_eq_kl_add_entropyRate {p q : ℝ} (hpq : p + q ≠ 0)
    {N d m r : ℕ} (hN : 0 < N) (θ : UntiedWeights N d m r) :
    untiedLoss p q θ =
      (1 / (N : ℝ)) * ∑ n : Fin N, ∑ x : Fin (N + 1) → Fin 2,
        seqProb p q x *
          binaryKLDiv (markovKernel p q (x n.castSucc) 1) (predProb θ (initSeq x) n) +
      entropyRate p q := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hterm : ∀ n : Fin N,
      -(∑ x : Fin (N + 1) → Fin 2, seqProb p q x *
          (bitVal (x n.succ) * Real.log (predProb θ (initSeq x) n) +
            (1 - bitVal (x n.succ)) * Real.log (1 - predProb θ (initSeq x) n))) =
        ∑ x : Fin (N + 1) → Fin 2, seqProb p q x *
          binaryKLDiv (markovKernel p q (x n.castSucc) 1) (predProb θ (initSeq x) n) +
        entropyRate p q := by
    intro n
    have hsplit :
        (∑ x : Fin (N + 1) → Fin 2, seqProb p q x *
          (bitVal (x n.succ) * Real.log (predProb θ (initSeq x) n) +
            (1 - bitVal (x n.succ)) * Real.log (1 - predProb θ (initSeq x) n))) =
        (∑ x : Fin (N + 1) → Fin 2, seqProb p q x *
          (Real.log (predProb θ (initSeq x) n) * bitVal (x n.succ))) +
        (∑ x : Fin (N + 1) → Fin 2, seqProb p q x *
          (Real.log (1 - predProb θ (initSeq x) n) * (1 - bitVal (x n.succ)))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      ring
    have hG1 : ∀ y₁ y₂ : Fin N → Fin 2, (∀ i ≤ n, y₁ i = y₂ i) →
        Real.log (predProb θ y₁ n) = Real.log (predProb θ y₂ n) := fun y₁ y₂ hxy ↦ by
      rw [predProb_congr_of_le θ hxy]
    have hG2 : ∀ y₁ y₂ : Fin N → Fin 2, (∀ i ≤ n, y₁ i = y₂ i) →
        Real.log (1 - predProb θ y₁ n) = Real.log (1 - predProb θ y₂ n) := fun y₁ y₂ hxy ↦ by
      rw [predProb_congr_of_le θ hxy]
    have he1 := expect_prefix_mul_next p q n (fun y ↦ Real.log (predProb θ y n)) hG1 bitVal
    have he2 := expect_prefix_mul_next p q n (fun y ↦ Real.log (1 - predProb θ y n)) hG2
      (fun s ↦ 1 - bitVal s)
    have hsum1 : ∀ r : Fin 2, ∑ s : Fin 2, markovKernel p q r s * bitVal s =
        markovKernel p q r 1 := fun r ↦ by
      rw [Fin.sum_univ_two]; simp
    have hsum2 : ∀ r : Fin 2, ∑ s : Fin 2, markovKernel p q r s * (1 - bitVal s) =
        1 - markovKernel p q r 1 := fun r ↦ by
      rw [Fin.sum_univ_two, markovKernel_apply_zero p q r]
      simp [bitVal_zero, bitVal_one]
    simp_rw [hsum1] at he1
    simp_rw [hsum2] at he2
    have hkl :
        -(∑ x : Fin (N + 1) → Fin 2, seqProb p q x *
          (bitVal (x n.succ) * Real.log (predProb θ (initSeq x) n) +
            (1 - bitVal (x n.succ)) * Real.log (1 - predProb θ (initSeq x) n))) =
        ∑ x : Fin (N + 1) → Fin 2, seqProb p q x *
          (binaryKLDiv (markovKernel p q (x n.castSucc) 1) (predProb θ (initSeq x) n) +
            Real.binEntropy (markovKernel p q (x n.castSucc) 1)) := by
      rw [hsplit, he1, he2, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← mul_add, ← mul_neg]
      congr 1
      have hce := bernoulliCrossEntropy_eq_binaryKLDiv_add_binEntropy
        (r := markovKernel p q (x n.castSucc) 1)
        (predProb_pos θ (initSeq x) n) (predProb_lt_one θ (initSeq x) n)
      calc -(Real.log (predProb θ (initSeq x) n) * markovKernel p q (x n.castSucc) 1 +
              Real.log (1 - predProb θ (initSeq x) n) * (1 - markovKernel p q (x n.castSucc) 1))
          = -(markovKernel p q (x n.castSucc) 1 * Real.log (predProb θ (initSeq x) n) +
              (1 - markovKernel p q (x n.castSucc) 1) *
                Real.log (1 - predProb θ (initSeq x) n)) := by ring
        _ = binaryKLDiv (markovKernel p q (x n.castSucc) 1) (predProb θ (initSeq x) n) +
              Real.binEntropy (markovKernel p q (x n.castSucc) 1) := hce
    have hent : ∑ x : Fin (N + 1) → Fin 2, seqProb p q x *
          Real.binEntropy (markovKernel p q (x n.castSucc) 1) = entropyRate p q := by
      rw [expect_single_time hpq n.castSucc (fun r ↦ Real.binEntropy (markovKernel p q r 1)),
        ← entropyRate_eq_sum_stationaryDist]
    rw [hkl]
    simp_rw [mul_add, Finset.sum_add_distrib, hent]
  rw [untiedLoss_def, neg_mul, ← mul_neg, ← Finset.sum_neg_distrib]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    mul_add]
  have havg : (1 / (N : ℝ)) * ((N : ℝ) * entropyRate p q) = entropyRate p q := by
    field_simp [hN_ne]
  rw [havg]

/-- Lemma 1 (`lmm:loss_kl`) for weight-tied parameters. -/
theorem tiedLoss_eq_kl_add_entropyRate {p q : ℝ} (hpq : p + q ≠ 0)
    {N d m r : ℕ} (hN : 0 < N) (θ : TiedWeights N d m r) :
    tiedLoss p q θ =
      (1 / (N : ℝ)) * ∑ n : Fin N, ∑ x : Fin (N + 1) → Fin 2,
        seqProb p q x *
          binaryKLDiv (markovKernel p q (x n.castSucc) 1) (tiedPredProb θ (initSeq x) n) +
      entropyRate p q := by
  rw [tiedLoss_def]
  simpa [tiedPredProb_eq] using untiedLoss_eq_kl_add_entropyRate hpq hN θ.toUntied

/-- Universal lower bound $L(\bar{\boldsymbol{\theta}}) \ge H(x_{n+1} \mid x_n)$ via
nonnegativity of `binaryKLDiv`. -/
theorem entropyRate_le_untiedLoss {p q : ℝ}
    (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q) (hq₁ : q < 1)
    {N d m r : ℕ} (hN : 0 < N) (θ : UntiedWeights N d m r) :
    entropyRate p q ≤ untiedLoss p q θ := by
  rw [untiedLoss_eq_kl_add_entropyRate (ne_of_gt (add_pos hp₀ hq₀)) hN θ]
  have hkl : 0 ≤ (1 / (N : ℝ)) * ∑ n : Fin N, ∑ x : Fin (N + 1) → Fin 2,
      seqProb p q x *
        binaryKLDiv (markovKernel p q (x n.castSucc) 1) (predProb θ (initSeq x) n) := by
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun n _ ↦ Finset.sum_nonneg fun x _ ↦ ?_)
    refine mul_nonneg (le_of_lt (seqProb_pos hp₀ hp₁ hq₀ hq₁ x)) ?_
    exact binaryKLDiv_nonneg
      ⟨le_of_lt (markovKernel_pos hp₀ hp₁ hq₀ hq₁ _ 1),
        le_of_lt (markovKernel_lt_one hp₀ hp₁ hq₀ hq₁ _ 1)⟩
      ⟨predProb_pos θ (initSeq x) n, predProb_lt_one θ (initSeq x) n⟩
  linarith

/-- Universal lower bound $L(\boldsymbol{\theta}) \ge H(x_{n+1} \mid x_n)$ for weight-tied
parameters. -/
theorem entropyRate_le_tiedLoss {p q : ℝ}
    (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q) (hq₁ : q < 1)
    {N d m r : ℕ} (hN : 0 < N) (θ : TiedWeights N d m r) :
    entropyRate p q ≤ tiedLoss p q θ := by
  rw [tiedLoss_def]
  exact entropyRate_le_untiedLoss hp₀ hp₁ hq₀ hq₁ hN θ.toUntied

/-- Equality characterization in Lemma 1 (`lmm:loss_kl`): `untiedLoss p q θ = entropyRate p q`
iff the predicted probabilities match the Markov kernel on all sequences and positions. -/
theorem untiedLoss_eq_entropyRate_iff {p q : ℝ}
    (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q) (hq₁ : q < 1)
    {N d m r : ℕ} (hN : 0 < N) (θ : UntiedWeights N d m r) :
    untiedLoss p q θ = entropyRate p q ↔
      ∀ (x : Fin N → Fin 2) (n : Fin N),
        predProb θ x n = markovKernel p q (x n) 1 := by
  have hN_pos : (0 : ℝ) < 1 / (N : ℝ) := by positivity
  rw [untiedLoss_eq_kl_add_entropyRate (ne_of_gt (add_pos hp₀ hq₀)) hN θ]
  have hnonneg : ∀ (n : Fin N) (x : Fin (N + 1) → Fin 2),
      0 ≤ seqProb p q x *
        binaryKLDiv (markovKernel p q (x n.castSucc) 1) (predProb θ (initSeq x) n) :=
    fun n x ↦ mul_nonneg (le_of_lt (seqProb_pos hp₀ hp₁ hq₀ hq₁ x))
      (binaryKLDiv_nonneg
        ⟨le_of_lt (markovKernel_pos hp₀ hp₁ hq₀ hq₁ _ 1),
          le_of_lt (markovKernel_lt_one hp₀ hp₁ hq₀ hq₁ _ 1)⟩
        ⟨predProb_pos θ (initSeq x) n, predProb_lt_one θ (initSeq x) n⟩)
  constructor
  · intro heq y n
    have hsum0 : ∑ m : Fin N, ∑ x : Fin (N + 1) → Fin 2,
        seqProb p q x *
          binaryKLDiv (markovKernel p q (x m.castSucc) 1) (predProb θ (initSeq x) m) = 0 := by
      have hmul : (1 / (N : ℝ)) * ∑ m : Fin N, ∑ x : Fin (N + 1) → Fin 2,
          seqProb p q x *
            binaryKLDiv (markovKernel p q (x m.castSucc) 1) (predProb θ (initSeq x) m) = 0 := by
        linarith
      exact (mul_eq_zero.mp hmul).resolve_left (ne_of_gt hN_pos)
    have hn0 : ∑ x : Fin (N + 1) → Fin 2,
        seqProb p q x *
          binaryKLDiv (markovKernel p q (x n.castSucc) 1) (predProb θ (initSeq x) n) = 0 :=
      Finset.sum_eq_zero_iff_of_nonneg (fun m _ ↦ Finset.sum_nonneg fun x _ ↦ hnonneg m x) |>.mp
        hsum0 n (Finset.mem_univ n)
    let x' : Fin (N + 1) → Fin 2 := Fin.snoc y 0
    have hx0 : seqProb p q x' *
        binaryKLDiv (markovKernel p q (x' n.castSucc) 1) (predProb θ (initSeq x') n) = 0 :=
      Finset.sum_eq_zero_iff_of_nonneg (fun x _ ↦ hnonneg n x) |>.mp hn0 x'
        (Finset.mem_univ x')
    have hkl0 : binaryKLDiv (markovKernel p q (x' n.castSucc) 1)
        (predProb θ (initSeq x') n) = 0 :=
      (mul_eq_zero.mp hx0).resolve_left (ne_of_gt (seqProb_pos hp₀ hp₁ hq₀ hq₁ x'))
    have hinit : initSeq x' = y := by ext i; simp [x', initSeq_apply, Fin.snoc_castSucc]
    have hcast : x' n.castSucc = y n := by simp [x', Fin.snoc_castSucc]
    have hmatch := (binaryKLDiv_eq_zero_iff
      ⟨le_of_lt (markovKernel_pos hp₀ hp₁ hq₀ hq₁ _ 1),
        le_of_lt (markovKernel_lt_one hp₀ hp₁ hq₀ hq₁ _ 1)⟩
      ⟨predProb_pos θ (initSeq x') n, predProb_lt_one θ (initSeq x') n⟩).mp hkl0
    rw [hinit, hcast] at hmatch
    exact hmatch.symm
  · intro hpred
    have hzero : ∑ n : Fin N, ∑ x : Fin (N + 1) → Fin 2,
        seqProb p q x *
          binaryKLDiv (markovKernel p q (x n.castSucc) 1) (predProb θ (initSeq x) n) = 0 := by
      refine Finset.sum_eq_zero fun n _ ↦ Finset.sum_eq_zero fun x _ ↦ ?_
      rw [hpred (initSeq x) n]
      simp [initSeq_apply, binaryKLDiv_self]
    rw [hzero, mul_zero, zero_add]

/-- Equality characterization in Lemma 1 (`lmm:loss_kl`) for weight-tied parameters. -/
theorem tiedLoss_eq_entropyRate_iff {p q : ℝ}
    (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q) (hq₁ : q < 1)
    {N d m r : ℕ} (hN : 0 < N) (θ : TiedWeights N d m r) :
    tiedLoss p q θ = entropyRate p q ↔
      ∀ (x : Fin N → Fin 2) (n : Fin N),
        tiedPredProb θ x n = markovKernel p q (x n) 1 := by
  rw [tiedLoss_def]
  simpa [tiedPredProb_eq] using untiedLoss_eq_entropyRate_iff hp₀ hp₁ hq₀ hq₁ hN θ.toUntied

/-- Remark 3 (`proofs.tex:20-23`): any untied parameter matching the Markov kernel is a global
minimum of `untiedLoss` with loss equal to `entropyRate p q`. -/
theorem isGlobalMin_untiedLoss_of_predProb_eq {p q : ℝ}
    (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q) (hq₁ : q < 1)
    {N d m r : ℕ} (hN : 0 < N) {θ : UntiedWeights N d m r}
    (hpred : ∀ (x : Fin N → Fin 2) (n : Fin N), predProb θ x n = markovKernel p q (x n) 1) :
    untiedLoss p q θ = entropyRate p q ∧
      ∀ θ' : UntiedWeights N d m r, untiedLoss p q θ ≤ untiedLoss p q θ' := by
  have heq := (untiedLoss_eq_entropyRate_iff hp₀ hp₁ hq₀ hq₁ hN θ).mpr hpred
  exact ⟨heq, fun θ' ↦ heq ▸ entropyRate_le_untiedLoss hp₀ hp₁ hq₀ hq₁ hN θ'⟩

/-- Remark 3 (`proofs.tex:20-23`) for weight-tied parameters. -/
theorem isGlobalMin_tiedLoss_of_predProb_eq {p q : ℝ}
    (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q) (hq₁ : q < 1)
    {N d m r : ℕ} (hN : 0 < N) {θ : TiedWeights N d m r}
    (hpred : ∀ (x : Fin N → Fin 2) (n : Fin N), tiedPredProb θ x n = markovKernel p q (x n) 1) :
    tiedLoss p q θ = entropyRate p q ∧
      ∀ θ' : TiedWeights N d m r, tiedLoss p q θ ≤ tiedLoss p q θ' := by
  have heq := (tiedLoss_eq_entropyRate_iff hp₀ hp₁ hq₀ hq₁ hN θ).mpr hpred
  exact ⟨heq, fun θ' ↦ heq ▸ entropyRate_le_tiedLoss hp₀ hp₁ hq₀ hq₁ hN θ'⟩

/-! ### 3. Layer Smoothness, Continuity, and Differentiability Conditions -/

private lemma differentiable_matrix_mul {N d m r m₁ m₂ : ℕ}
    {M : UntiedWeights N d m r → Matrix (Fin m₁) (Fin m₂) ℝ}
    (hM : ∀ i j, Differentiable ℝ (fun θ ↦ M θ i j))
    {v : UntiedWeights N d m r → EuclideanSpace ℝ (Fin m₂)}
    (hv : Differentiable ℝ v) :
    Differentiable ℝ (fun θ ↦ (M θ).toEuclideanLin (v θ)) := by
  rw [differentiable_euclidean_iff]
  intro i
  simp only [toEuclideanLin_apply]
  refine Differentiable.fun_sum fun j _ ↦ ?_
  exact (hM i j).mul (((differentiable_euclidean_iff.mp hv) j))

private lemma continuous_matrix_mul {N d m r m₁ m₂ : ℕ}
    {M : UntiedWeights N d m r → Matrix (Fin m₁) (Fin m₂) ℝ}
    (hM : ∀ i j, Continuous (fun θ ↦ M θ i j))
    {v : UntiedWeights N d m r → EuclideanSpace ℝ (Fin m₂)}
    (hv : Continuous v) :
    Continuous (fun θ ↦ (M θ).toEuclideanLin (v θ)) := by
  rw [continuous_euclidean_iff]
  intro i
  simp only [toEuclideanLin_apply]
  have hsum : ∀ s : Finset (Fin m₂),
      Continuous (fun θ ↦ ∑ j ∈ s, M θ i j * v θ j) := by
    intro s
    induction s using Finset.induction with
    | empty => simp [continuous_const]
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact ((hM i a).mul ((continuous_euclidean_iff.mp hv) a)).add ih
  exact hsum Finset.univ

theorem differentiable_embedVec {N d m r : ℕ} (x : Fin N → Fin 2) (n : Fin N) :
    Differentiable ℝ (fun θ : UntiedWeights N d m r ↦ embedVec θ x n) := by
  have hfun : (fun θ : UntiedWeights N d m r ↦ embedVec θ x n) =
      fun θ ↦ bitVal (x n) • UntiedWeights.eCLM θ + UntiedWeights.pAtCLM n θ := by
    ext θ; simp [embedVec_def]
  rw [hfun]
  have he : Differentiable ℝ
      (fun θ : UntiedWeights N d m r ↦ bitVal (x n) • UntiedWeights.eCLM θ) :=
    (UntiedWeights.eCLM (N := N) (d := d) (m := m) (r := r)).differentiable.const_smul
      (bitVal (x n))
  have hp : Differentiable ℝ (UntiedWeights.pAtCLM (N := N) (d := d) (m := m) (r := r) n) :=
    (UntiedWeights.pAtCLM n).differentiable
  exact he.fun_add hp

theorem differentiable_queryVec {N d m r : ℕ} (x : Fin N → Fin 2) (n : Fin N) :
    Differentiable ℝ (fun θ : UntiedWeights N d m r ↦ queryVec θ x n) := by
  have hfun : (fun θ : UntiedWeights N d m r ↦ queryVec θ x n) =
      fun θ ↦ θ.W_Q.toEuclideanLin (embedVec θ x n) := by
    ext θ; simp [queryVec_def]
  rw [hfun]
  refine differentiable_matrix_mul (M := fun θ : UntiedWeights N d m r ↦ θ.W_Q) (fun i j ↦ ?_)
    (differentiable_embedVec x n)
  have he : (fun θ : UntiedWeights N d m r ↦ θ.W_Q i j) = UntiedWeights.W_QEntryCLM i j := by
    ext θ; simp
  rw [he]
  exact (UntiedWeights.W_QEntryCLM i j).differentiable

theorem differentiable_keyVec {N d m r : ℕ} (x : Fin N → Fin 2) (i : Fin N) :
    Differentiable ℝ (fun θ : UntiedWeights N d m r ↦ keyVec θ x i) := by
  have hfun : (fun θ : UntiedWeights N d m r ↦ keyVec θ x i) =
      fun θ ↦ θ.W_K.toEuclideanLin (embedVec θ x i) := by
    ext θ; simp [keyVec_def]
  rw [hfun]
  refine differentiable_matrix_mul (M := fun θ : UntiedWeights N d m r ↦ θ.W_K) (fun a b ↦ ?_)
    (differentiable_embedVec x i)
  have he : (fun θ : UntiedWeights N d m r ↦ θ.W_K a b) = UntiedWeights.W_KEntryCLM a b := by
    ext θ; simp
  rw [he]
  exact (UntiedWeights.W_KEntryCLM a b).differentiable

theorem differentiable_valueVec {N d m r : ℕ} (x : Fin N → Fin 2) (i : Fin N) :
    Differentiable ℝ (fun θ : UntiedWeights N d m r ↦ valueVec θ x i) := by
  have hfun : (fun θ : UntiedWeights N d m r ↦ valueVec θ x i) =
      fun θ ↦ θ.W_V.toEuclideanLin (embedVec θ x i) := by
    ext θ; simp [valueVec_def]
  rw [hfun]
  refine differentiable_matrix_mul (M := fun θ : UntiedWeights N d m r ↦ θ.W_V) (fun a b ↦ ?_)
    (differentiable_embedVec x i)
  have he : (fun θ : UntiedWeights N d m r ↦ θ.W_V a b) = UntiedWeights.W_VEntryCLM a b := by
    ext θ; simp
  rw [he]
  exact (UntiedWeights.W_VEntryCLM a b).differentiable

theorem differentiable_attScore {N d m r : ℕ} (x : Fin N → Fin 2) (n i : Fin N) :
    Differentiable ℝ (fun θ : UntiedWeights N d m r ↦ attScore θ x n i) := by
  have hfun : (fun θ : UntiedWeights N d m r ↦ attScore θ x n i) =
      fun θ ↦ ⟪queryVec θ x n, keyVec θ x i⟫_ℝ * (Real.sqrt (d : ℝ))⁻¹ := by
    ext θ; simp [attScore_def, div_eq_mul_inv]
  rw [hfun]
  exact ((differentiable_queryVec x n).inner ℝ (differentiable_keyVec x i)).mul_const
    (Real.sqrt (d : ℝ))⁻¹

theorem differentiable_attWeight {N d m r : ℕ} (x : Fin N → Fin 2) (n i : Fin N) :
    Differentiable ℝ (fun θ : UntiedWeights N d m r ↦ attWeight θ x n i) := by
  by_cases h : i ≤ n
  · have hfun : (fun θ : UntiedWeights N d m r ↦ attWeight θ x n i) =
        fun θ ↦ Real.exp (attScore θ x n i) / ∑ j ∈ Finset.Iic n, Real.exp (attScore θ x n j) := by
      ext θ
      simp [attWeight_def, h, Finset.softmax_apply]
    simp_rw [div_eq_mul_inv] at hfun
    rw [hfun]
    have hnum : Differentiable ℝ (fun θ : UntiedWeights N d m r ↦ Real.exp (attScore θ x n i)) :=
      (differentiable_attScore x n i).exp
    have hden : Differentiable ℝ
        (fun θ : UntiedWeights N d m r ↦ ∑ j ∈ Finset.Iic n, Real.exp (attScore θ x n j)) :=
      Differentiable.fun_sum fun j _ ↦ (differentiable_attScore x n j).exp
    exact fun θ ↦ (hnum θ).fun_mul ((hden θ).fun_inv
      (ne_of_gt (Finset.sum_exp_pos ⟨n, Finset.mem_Iic.mpr le_rfl⟩ _)))
  · have hfun : (fun θ : UntiedWeights N d m r ↦ attWeight θ x n i) = fun _ ↦ 0 := by
      ext θ
      simp [attWeight_def, h]
    rw [hfun]
    exact differentiable_const 0

theorem differentiable_attnOut {N d m r : ℕ} (x : Fin N → Fin 2) (n : Fin N) :
    Differentiable ℝ (fun θ : UntiedWeights N d m r ↦ attnOut θ x n) := by
  have hsum : Differentiable ℝ (fun θ : UntiedWeights N d m r ↦
      ∑ i ∈ Finset.Iic n, attWeight θ x n i • valueVec θ x i) :=
    Differentiable.fun_sum fun i _ ↦
      (differentiable_attWeight x n i).smul (differentiable_valueVec x i)
  have hwo : Differentiable ℝ (fun θ : UntiedWeights N d m r ↦
      θ.W_O.toEuclideanLin (∑ i ∈ Finset.Iic n, attWeight θ x n i • valueVec θ x i)) := by
    refine differentiable_matrix_mul (M := fun θ : UntiedWeights N d m r ↦ θ.W_O) (fun i j ↦ ?_)
      hsum
    have he : (fun θ : UntiedWeights N d m r ↦ θ.W_O i j) = UntiedWeights.W_OEntryCLM i j := by
      ext θ; simp
    rw [he]
    exact (UntiedWeights.W_OEntryCLM i j).differentiable
  have hfun : (fun θ : UntiedWeights N d m r ↦ attnOut θ x n) =
      fun θ ↦ embedVec θ x n +
        θ.W_O.toEuclideanLin (∑ i ∈ Finset.Iic n, attWeight θ x n i • valueVec θ x i) := by
    ext θ; simp [attnOut_def]
  rw [hfun]
  exact (differentiable_embedVec x n).add hwo

theorem continuous_reluVec {r : ℕ} :
    Continuous (reluVec : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin r)) := by
  rw [continuous_euclidean_iff]
  intro i
  have hfun : (fun v : EuclideanSpace ℝ (Fin r) ↦ reluVec v i) = fun v ↦ relu (v i) := by
    ext v; exact reluVec_apply v i
  rw [hfun]
  exact Real.continuous_relu.comp
    ((continuous_apply i).comp (EuclideanSpace.equiv (Fin r) ℝ).continuous)

theorem continuous_ffOut {N d m r : ℕ} (x : Fin N → Fin 2) (n : Fin N) :
    Continuous (fun θ : UntiedWeights N d m r ↦ ffOut θ x n) := by
  have hattn : Continuous (fun θ : UntiedWeights N d m r ↦ attnOut θ x n) :=
    (differentiable_attnOut x n).continuous
  have hw1 : Continuous (fun θ : UntiedWeights N d m r ↦
      θ.W_1.toEuclideanLin (attnOut θ x n)) := by
    refine continuous_matrix_mul (M := fun θ : UntiedWeights N d m r ↦ θ.W_1) (fun i j ↦ ?_)
      hattn
    have he : (fun θ : UntiedWeights N d m r ↦ θ.W_1 i j) = UntiedWeights.W_1EntryCLM i j := by
      ext θ; simp
    rw [he]
    exact (UntiedWeights.W_1EntryCLM i j).continuous
  have hw2 : Continuous (fun θ : UntiedWeights N d m r ↦
      θ.W_2.toEuclideanLin (reluVec (θ.W_1.toEuclideanLin (attnOut θ x n)))) := by
    refine continuous_matrix_mul (M := fun θ : UntiedWeights N d m r ↦ θ.W_2) (fun i j ↦ ?_)
      ((continuous_reluVec (r := r)).comp hw1)
    have he : (fun θ : UntiedWeights N d m r ↦ θ.W_2 i j) = UntiedWeights.W_2EntryCLM i j := by
      ext θ; simp
    rw [he]
    exact (UntiedWeights.W_2EntryCLM i j).continuous
  have hfun : (fun θ : UntiedWeights N d m r ↦ ffOut θ x n) =
      fun θ ↦ attnOut θ x n +
        θ.W_2.toEuclideanLin (reluVec (θ.W_1.toEuclideanLin (attnOut θ x n))) := by
    ext θ; simp [ffOut_def]
  rw [hfun]
  exact hattn.add hw2

/-- Away from ReLU kinks (no pre-activation vanishes), `ffOut` is differentiable. -/
theorem differentiableAt_ffOut_of_ne_zero {N d m r : ℕ}
    {θ₀ : UntiedWeights N d m r} (x : Fin N → Fin 2) (n : Fin N)
    (hne : ∀ j : Fin r, (θ₀.W_1.toEuclideanLin (attnOut θ₀ x n)) j ≠ 0) :
    DifferentiableAt ℝ (fun θ ↦ ffOut θ x n) θ₀ := by
  have hattn : DifferentiableAt ℝ (fun θ ↦ attnOut θ x n) θ₀ :=
    differentiable_attnOut x n θ₀
  have hw1 : DifferentiableAt ℝ (fun θ ↦ θ.W_1.toEuclideanLin (attnOut θ x n)) θ₀ := by
    refine differentiable_matrix_mul (M := fun θ : UntiedWeights N d m r ↦ θ.W_1)
      (fun i j ↦ ?_) (differentiable_attnOut x n) θ₀
    have he : (fun θ : UntiedWeights N d m r ↦ θ.W_1 i j) = UntiedWeights.W_1EntryCLM i j := by
      ext θ; simp
    rw [he]
    exact (UntiedWeights.W_1EntryCLM i j).differentiable
  have hrelu : DifferentiableAt ℝ
      (fun θ ↦ reluVec (θ.W_1.toEuclideanLin (attnOut θ x n))) θ₀ := by
    rw [differentiableAt_euclidean_iff]
    intro j
    have hw1j : DifferentiableAt ℝ (fun θ ↦ (θ.W_1.toEuclideanLin (attnOut θ x n)) j) θ₀ :=
      (differentiableAt_euclidean_iff.mp hw1) j
    have hfun : (fun θ : UntiedWeights N d m r ↦
        reluVec (θ.W_1.toEuclideanLin (attnOut θ x n)) j) =
        fun θ ↦ relu ((θ.W_1.toEuclideanLin (attnOut θ x n)) j) := by
      ext θ; exact reluVec_apply _ j
    rw [hfun]
    rcases lt_or_gt_of_ne (hne j) with hlt | hgt
    · exact (hasDerivAt_relu_of_neg hlt).differentiableAt.comp θ₀ hw1j
    · exact (hasDerivAt_relu_of_pos hgt).differentiableAt.comp θ₀ hw1j
  rw [differentiableAt_euclidean_iff]
  intro i
  have hfun : (fun θ : UntiedWeights N d m r ↦ ffOut θ x n i) = fun θ ↦ attnOut θ x n i +
      ∑ j : Fin r, UntiedWeights.W_2EntryCLM i j θ *
        reluVec (θ.W_1.toEuclideanLin (attnOut θ x n)) j := by
    ext θ; simp [ffOut_def, toEuclideanLin_apply]
  rw [hfun]
  refine ((differentiableAt_euclidean_iff.mp hattn) i).add ?_
  refine DifferentiableAt.fun_sum fun j _ ↦ ?_
  exact (UntiedWeights.W_2EntryCLM i j).differentiableAt.mul
    ((differentiableAt_euclidean_iff.mp hrelu) j)

/-- Away from ReLU kinks, `logit` is differentiable. -/
theorem differentiableAt_logit_of_ne_zero {N d m r : ℕ}
    {θ₀ : UntiedWeights N d m r} (x : Fin N → Fin 2) (n : Fin N)
    (hne : ∀ j : Fin r, (θ₀.W_1.toEuclideanLin (attnOut θ₀ x n)) j ≠ 0) :
    DifferentiableAt ℝ (fun θ ↦ logit θ x n) θ₀ := by
  have hfun : (fun θ : UntiedWeights N d m r ↦ logit θ x n) =
      fun θ ↦ ⟪UntiedWeights.aCLM θ, ffOut θ x n⟫_ℝ + UntiedWeights.bCLM θ := by
    ext θ; simp [logit_def]
  rw [hfun]
  exact ((UntiedWeights.aCLM (N := N) (d := d) (m := m) (r := r)).differentiableAt.inner ℝ
    (differentiableAt_ffOut_of_ne_zero x n hne)).add UntiedWeights.bCLM.differentiableAt

/-- At $\mathbf{W}_2 = 0$, `ffOut` is differentiable regardless of ReLU pre-activation signs. -/
theorem differentiableAt_ffOut_of_W_2_zero {N d m r : ℕ}
    {θ₀ : UntiedWeights N d m r} (hW2 : θ₀.W_2 = 0) (x : Fin N → Fin 2) (n : Fin N) :
    DifferentiableAt ℝ (fun θ ↦ ffOut θ x n) θ₀ := by
  let g : UntiedWeights N d m r → EuclideanSpace ℝ (Fin r) :=
    fun θ ↦ reluVec (θ.W_1.toEuclideanLin (attnOut θ x n))
  have hg_cont : ContinuousAt g θ₀ := by
    have hattn := (differentiable_attnOut (N := N) (d := d) (m := m) (r := r) x n).continuous
    have hw1 : Continuous (fun θ : UntiedWeights N d m r ↦
        θ.W_1.toEuclideanLin (attnOut θ x n)) := by
      refine continuous_matrix_mul (M := fun θ : UntiedWeights N d m r ↦ θ.W_1)
        (fun i j ↦ ?_) hattn
      have he : (fun θ : UntiedWeights N d m r ↦ θ.W_1 i j) = UntiedWeights.W_1EntryCLM i j := by
        ext θ; simp
      rw [he]
      exact (UntiedWeights.W_1EntryCLM i j).continuous
    exact ((continuous_reluVec (r := r)).comp hw1).continuousAt
  let L0 : UntiedWeights N d m r →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    LinearMap.mkContinuous
      ⟨⟨fun Δ ↦ Δ.W_2.toEuclideanLin (g θ₀),
        fun Δ₁ Δ₂ ↦ by
          ext i; simp only [PiLp.add_apply, toEuclideanLin_apply, UntiedWeights.add_W_2,
            Matrix.add_apply, add_mul, Finset.sum_add_distrib]⟩,
       fun c Δ ↦ by
          ext i; simp only [PiLp.smul_apply, smul_eq_mul, toEuclideanLin_apply,
            UntiedWeights.smul_W_2, Matrix.smul_apply, RingHom.id_apply, mul_assoc,
            ← Finset.mul_sum]⟩
      ‖g θ₀‖
      (fun Δ ↦ by
        rw [mul_comm]; exact Δ.norm_W_2_toEuclideanLin_le (g θ₀))
  have hf_w2 : HasFDerivAt (fun θ ↦ θ.W_2.toEuclideanLin (g θ)) L0 θ₀ := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hg_cont c hc
    filter_upwards [Metric.ball_mem_nhds (0 : UntiedWeights N d m r) hδ] with Δ hΔ
    have hsub : (θ₀ + Δ).W_2.toEuclideanLin (g (θ₀ + Δ)) - θ₀.W_2.toEuclideanLin (g θ₀) -
        L0 Δ = Δ.W_2.toEuclideanLin (g (θ₀ + Δ) - g θ₀) := by
      ext i
      simp only [L0, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
        PiLp.sub_apply, toEuclideanLin_apply, UntiedWeights.add_W_2, hW2, Matrix.zero_apply,
        zero_add]
      simp [mul_sub, Finset.sum_sub_distrib]
    have hdist : ‖g (θ₀ + Δ) - g θ₀‖ < c := by
      rw [← dist_eq_norm]
      apply hball
      simpa [dist_eq_norm] using hΔ
    rw [hsub]
    calc ‖Δ.W_2.toEuclideanLin (g (θ₀ + Δ) - g θ₀)‖
        ≤ ‖Δ‖ * ‖g (θ₀ + Δ) - g θ₀‖ := Δ.norm_W_2_toEuclideanLin_le _
      _ ≤ ‖Δ‖ * c := mul_le_mul_of_nonneg_left (le_of_lt hdist) (norm_nonneg Δ)
      _ = c * ‖Δ‖ := mul_comm _ _
  have hfun : (fun θ : UntiedWeights N d m r ↦ ffOut θ x n) =
      fun θ ↦ attnOut θ x n + θ.W_2.toEuclideanLin (g θ) := by
    ext θ; simp [ffOut_def, g]
  rw [hfun]
  exact ((differentiable_attnOut x n θ₀).hasFDerivAt.add hf_w2).differentiableAt

/-- At $\mathbf{W}_2 = 0$, `logit` is differentiable regardless of ReLU pre-activation signs. -/
theorem differentiableAt_logit_of_W_2_zero {N d m r : ℕ}
    {θ₀ : UntiedWeights N d m r} (hW2 : θ₀.W_2 = 0) (x : Fin N → Fin 2) (n : Fin N) :
    DifferentiableAt ℝ (fun θ ↦ logit θ x n) θ₀ := by
  have hfun : (fun θ : UntiedWeights N d m r ↦ logit θ x n) =
      fun θ ↦ ⟪UntiedWeights.aCLM θ, ffOut θ x n⟫_ℝ + UntiedWeights.bCLM θ := by
    ext θ; simp [logit_def]
  rw [hfun]
  exact ((UntiedWeights.aCLM (N := N) (d := d) (m := m) (r := r)).differentiableAt.inner ℝ
    (differentiableAt_ffOut_of_W_2_zero hW2 x n)).add UntiedWeights.bCLM.differentiableAt

/-- Explicit Fréchet derivative of `logit (·) x n` whenever $\mathbf{a} = 0$, regardless of
whether ReLU pre-activations vanish. -/
theorem hasFDerivAt_logit_of_a_zero {N d m r : ℕ}
    {θ₀ : UntiedWeights N d m r} (ha : θ₀.a = 0) (x : Fin N → Fin 2) (n : Fin N) :
    HasFDerivAt (fun θ ↦ logit θ x n)
      ((innerSL ℝ (ffOut θ₀ x n)).comp UntiedWeights.aCLM + UntiedWeights.bCLM) θ₀ := by
  let L : UntiedWeights N d m r →L[ℝ] ℝ :=
    (innerSL ℝ (ffOut θ₀ x n)).comp UntiedWeights.aCLM + UntiedWeights.bCLM
  change HasFDerivAt (fun θ ↦ logit θ x n) L θ₀
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp (continuous_ffOut x n).continuousAt c hc
  filter_upwards [Metric.ball_mem_nhds (0 : UntiedWeights N d m r) hδ] with Δ hΔ
  have hsub : logit (θ₀ + Δ) x n - logit θ₀ x n - L Δ =
      ⟪Δ.a, ffOut (θ₀ + Δ) x n - ffOut θ₀ x n⟫_ℝ := by
    have hL : L Δ = ⟪ffOut θ₀ x n, Δ.a⟫_ℝ + Δ.b := by
      simp [L]
    have hsym : ⟪ffOut θ₀ x n, Δ.a⟫_ℝ = ⟪Δ.a, ffOut θ₀ x n⟫_ℝ := real_inner_comm _ _
    rw [hL, hsym, logit_def, logit_def, UntiedWeights.add_a, UntiedWeights.add_b, ha, zero_add,
      inner_zero_left, zero_add, inner_sub_right]
    ring
  have hdist : ‖ffOut (θ₀ + Δ) x n - ffOut θ₀ x n‖ < c := by
    rw [← dist_eq_norm]
    apply hball
    simpa [dist_eq_norm] using hΔ
  rw [hsub, Real.norm_eq_abs]
  calc |⟪Δ.a, ffOut (θ₀ + Δ) x n - ffOut θ₀ x n⟫_ℝ|
      ≤ ‖Δ.a‖ * ‖ffOut (θ₀ + Δ) x n - ffOut θ₀ x n‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖Δ‖ * c := mul_le_mul (UntiedWeights.norm_a_le Δ)
        (le_of_lt hdist) (norm_nonneg _) (norm_nonneg Δ)
    _ = c * ‖Δ‖ := mul_comm _ _

/-! ### 4. Lemma 2 (`lmm:grad_comp`) and Remark 4 -/

private lemma hasFDerivAt_binaryCrossEntropyLogit_comp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {y : ℝ} {g : E → ℝ} {dg : E →L[ℝ] ℝ} {θ₀ : E}
    (hg : HasFDerivAt g dg θ₀) :
    HasFDerivAt (fun θ ↦ binaryCrossEntropyLogit y (g θ))
      (-(y - sigmoid (g θ₀)) • dg) θ₀ := by
  have hd : HasDerivAt (binaryCrossEntropyLogit y) (-(y - sigmoid (g θ₀))) (g θ₀) :=
    hasDerivAt_binaryCrossEntropyLogit y (g θ₀)
  exact hd.comp_hasFDerivAt θ₀ hg

/-- Lemma 2 (`lmm:grad_comp`), Fréchet derivative form (`HasFDerivAt`) for `untiedLoss`: first
equality in `proofs.tex:33`. -/
theorem hasFDerivAt_untiedLoss {p q : ℝ} {N d m r : ℕ} {θ₀ : UntiedWeights N d m r}
    {dLogit : Fin N → (Fin (N + 1) → Fin 2) → UntiedWeights N d m r →L[ℝ] ℝ}
    (hDiff : ∀ (n : Fin N) (x : Fin (N + 1) → Fin 2),
      HasFDerivAt (fun θ ↦ logit θ (initSeq x) n) (dLogit n x) θ₀) :
    HasFDerivAt (untiedLoss p q)
      (-(1 / (N : ℝ)) • ∑ n : Fin N, ∑ x : Fin (N + 1) → Fin 2,
        (seqProb p q x * (bitVal (x n.succ) - predProb θ₀ (initSeq x) n)) • dLogit n x) θ₀ := by
  have hfun : (untiedLoss p q : UntiedWeights N d m r → ℝ) =
      fun θ ↦ (1 / (N : ℝ)) * ∑ n : Fin N, ∑ x : Fin (N + 1) → Fin 2,
        seqProb p q x * binaryCrossEntropyLogit (bitVal (x n.succ)) (logit θ (initSeq x) n) := by
    funext θ; exact untiedLoss_eq_binaryCrossEntropyLogit p q θ
  rw [hfun]
  have hsum : HasFDerivAt
      (fun θ ↦ ∑ n : Fin N, ∑ x : Fin (N + 1) → Fin 2,
        seqProb p q x * binaryCrossEntropyLogit (bitVal (x n.succ)) (logit θ (initSeq x) n))
      (∑ n : Fin N, ∑ x : Fin (N + 1) → Fin 2,
        (-(seqProb p q x * (bitVal (x n.succ) - predProb θ₀ (initSeq x) n))) • dLogit n x) θ₀ := by
    refine HasFDerivAt.fun_sum fun n _ ↦ HasFDerivAt.fun_sum fun x _ ↦ ?_
    have hce := (hasFDerivAt_binaryCrossEntropyLogit_comp (y := bitVal (x n.succ))
      (hDiff n x)).const_mul (seqProb p q x)
    convert hce using 1
    ext Δ
    simp [predProb_def]
    ring
  have hscaled := hsum.const_mul (1 / (N : ℝ))
  convert hscaled using 1
  ext Δ
  simp [Finset.sum_neg_distrib]

/-- Lemma 2 (`lmm:grad_comp`), Fréchet derivative form (`HasFDerivAt`) for `untiedLoss`: second
(conditional expectation) equality in `proofs.tex:34`. -/
theorem hasFDerivAt_untiedLoss_cond {p q : ℝ} {N d m r : ℕ} {θ₀ : UntiedWeights N d m r}
    {dLogit : Fin N → (Fin N → Fin 2) → UntiedWeights N d m r →L[ℝ] ℝ}
    (hDiff : ∀ (n : Fin N) (y : Fin N → Fin 2),
      HasFDerivAt (fun θ ↦ logit θ y n) (dLogit n y) θ₀) :
    HasFDerivAt (untiedLoss p q)
      (-(1 / (N : ℝ)) • ∑ n : Fin N, ∑ x : Fin (N + 1) → Fin 2,
        (seqProb p q x * (markovKernel p q (x n.castSucc) 1 - predProb θ₀ (initSeq x) n)) •
          dLogit n (initSeq x)) θ₀ := by
  have h1 := hasFDerivAt_untiedLoss (p := p) (q := q) (dLogit := fun n x ↦ dLogit n (initSeq x))
    (fun n x ↦ hDiff n (initSeq x))
  convert h1 using 1
  ext Δ
  simp only [FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  congr 1; congr 1
  funext n
  have hdLogit : ∀ y₁ y₂ : Fin N → Fin 2, (∀ i ≤ n, y₁ i = y₂ i) →
      dLogit n y₁ Δ = dLogit n y₂ Δ := fun y₁ y₂ hxy ↦ by
    have heq : (fun θ : UntiedWeights N d m r ↦ logit θ y₁ n) =
        (fun θ : UntiedWeights N d m r ↦ logit θ y₂ n) :=
      funext fun θ ↦ logit_congr_of_le θ hxy
    have h2 : HasFDerivAt (fun θ ↦ logit θ y₁ n) (dLogit n y₂) θ₀ := heq ▸ hDiff n y₂
    exact congr_arg (· Δ) ((hDiff n y₁).unique h2)
  have hlhs : (∑ x : Fin (N + 1) → Fin 2,
      seqProb p q x * (markovKernel p q (x n.castSucc) 1 - predProb θ₀ (initSeq x) n) *
        dLogit n (initSeq x) Δ) =
      (∑ x : Fin (N + 1) → Fin 2,
        seqProb p q x * (dLogit n (initSeq x) Δ * markovKernel p q (x n.castSucc) 1)) -
      (∑ x : Fin (N + 1) → Fin 2,
        seqProb p q x * (predProb θ₀ (initSeq x) n * dLogit n (initSeq x) Δ)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    ring
  have hrhs : (∑ x : Fin (N + 1) → Fin 2,
      seqProb p q x * (bitVal (x n.succ) - predProb θ₀ (initSeq x) n) *
        dLogit n (initSeq x) Δ) =
      (∑ x : Fin (N + 1) → Fin 2,
        seqProb p q x * (dLogit n (initSeq x) Δ * bitVal (x n.succ))) -
      (∑ x : Fin (N + 1) → Fin 2,
        seqProb p q x * (predProb θ₀ (initSeq x) n * dLogit n (initSeq x) Δ)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    ring
  have htower := expect_prefix_mul_next p q n (fun y ↦ dLogit n y Δ) hdLogit bitVal
  have hsum_bit : ∀ r : Fin 2, ∑ s : Fin 2, markovKernel p q r s * bitVal s =
      markovKernel p q r 1 := fun r ↦ by
    rw [Fin.sum_univ_two]; simp
  simp_rw [hsum_bit] at htower
  rw [hlhs, hrhs, htower]

/-- Lemma 2 (`lmm:grad_comp`) in Euclidean gradient (`∇`) form for `untiedLoss`: first equality
in `proofs.tex:33`. -/
theorem gradient_untiedLoss_eq {p q : ℝ} {N d m r : ℕ} {θ₀ : UntiedWeights N d m r}
    (hDiff : ∀ (n : Fin N) (y : Fin N → Fin 2),
      DifferentiableAt ℝ (fun θ ↦ logit θ y n) θ₀) :
    ∇ (untiedLoss p q) θ₀ =
      -(1 / (N : ℝ)) • ∑ n : Fin N, ∑ x : Fin (N + 1) → Fin 2,
        (seqProb p q x * (bitVal (x n.succ) - predProb θ₀ (initSeq x) n)) •
          ∇ (fun θ ↦ logit θ (initSeq x) n) θ₀ := by
  have hfd := hasFDerivAt_untiedLoss (p := p) (q := q)
    (dLogit := fun n x ↦ fderiv ℝ (fun θ ↦ logit θ (initSeq x) n) θ₀)
    (fun n x ↦ (hDiff n (initSeq x)).hasFDerivAt)
  have hgrad := hfd.hasGradientAt.gradient
  rw [hgrad]
  simp only [map_smul, map_sum, gradient]

/-- Lemma 2 (`lmm:grad_comp`) in Euclidean gradient (`∇`) form for `untiedLoss`: second
(conditional expectation) equality in `proofs.tex:34`. -/
theorem gradient_untiedLoss_eq_cond {p q : ℝ} {N d m r : ℕ} {θ₀ : UntiedWeights N d m r}
    (hDiff : ∀ (n : Fin N) (y : Fin N → Fin 2),
      DifferentiableAt ℝ (fun θ ↦ logit θ y n) θ₀) :
    ∇ (untiedLoss p q) θ₀ =
      -(1 / (N : ℝ)) • ∑ n : Fin N, ∑ x : Fin (N + 1) → Fin 2,
        (seqProb p q x * (markovKernel p q (x n.castSucc) 1 - predProb θ₀ (initSeq x) n)) •
          ∇ (fun θ ↦ logit θ (initSeq x) n) θ₀ := by
  have hfd := hasFDerivAt_untiedLoss_cond (p := p) (q := q)
    (dLogit := fun n y ↦ fderiv ℝ (fun θ ↦ logit θ y n) θ₀)
    (fun n y ↦ (hDiff n y).hasFDerivAt)
  have hgrad := hfd.hasGradientAt.gradient
  rw [hgrad]
  simp only [map_smul, map_sum, gradient]

/-- Lemma 2 (`lmm:grad_comp`), Fréchet derivative form (`HasFDerivAt`) for `tiedLoss`. -/
theorem hasFDerivAt_tiedLoss_cond {p q : ℝ} {N d m r : ℕ} {θ₀ : TiedWeights N d m r}
    {dLogit : Fin N → (Fin N → Fin 2) → TiedWeights N d m r →L[ℝ] ℝ}
    (hDiff : ∀ (n : Fin N) (y : Fin N → Fin 2),
      HasFDerivAt (fun θ ↦ tiedLogit θ y n) (dLogit n y) θ₀) :
    HasFDerivAt (tiedLoss p q)
      (-(1 / (N : ℝ)) • ∑ n : Fin N, ∑ x : Fin (N + 1) → Fin 2,
        (seqProb p q x *
          (markovKernel p q (x n.castSucc) 1 - tiedPredProb θ₀ (initSeq x) n)) •
          dLogit n (initSeq x)) θ₀ := by
  have hfun : (tiedLoss p q : TiedWeights N d m r → ℝ) =
      fun θ ↦ (1 / (N : ℝ)) * ∑ n : Fin N, ∑ x : Fin (N + 1) → Fin 2,
        seqProb p q x *
          binaryCrossEntropyLogit (bitVal (x n.succ)) (tiedLogit θ (initSeq x) n) := by
    funext θ; exact tiedLoss_eq_binaryCrossEntropyLogit p q θ
  have h1 : HasFDerivAt (tiedLoss p q)
      (-(1 / (N : ℝ)) • ∑ n : Fin N, ∑ x : Fin (N + 1) → Fin 2,
        (seqProb p q x * (bitVal (x n.succ) - tiedPredProb θ₀ (initSeq x) n)) •
          dLogit n (initSeq x)) θ₀ := by
    rw [hfun]
    have hsum : HasFDerivAt
        (fun θ ↦ ∑ n : Fin N, ∑ x : Fin (N + 1) → Fin 2,
          seqProb p q x * binaryCrossEntropyLogit (bitVal (x n.succ)) (tiedLogit θ (initSeq x) n))
        (∑ n : Fin N, ∑ x : Fin (N + 1) → Fin 2,
          (-(seqProb p q x * (bitVal (x n.succ) - tiedPredProb θ₀ (initSeq x) n))) •
            dLogit n (initSeq x)) θ₀ := by
      refine HasFDerivAt.fun_sum fun n _ ↦ HasFDerivAt.fun_sum fun x _ ↦ ?_
      have hce := (hasFDerivAt_binaryCrossEntropyLogit_comp (y := bitVal (x n.succ))
        (hDiff n (initSeq x))).const_mul (seqProb p q x)
      convert hce using 1
      ext Δ
      simp [tiedPredProb_eq, predProb_def, tiedLogit_eq]
      ring
    have hscaled := hsum.const_mul (1 / (N : ℝ))
    convert hscaled using 1
    ext Δ
    simp [Finset.sum_neg_distrib]
  convert h1 using 1
  ext Δ
  simp only [FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  congr 1; congr 1
  funext n
  have hdLogit : ∀ y₁ y₂ : Fin N → Fin 2, (∀ i ≤ n, y₁ i = y₂ i) →
      dLogit n y₁ Δ = dLogit n y₂ Δ := fun y₁ y₂ hxy ↦ by
    have heq : (fun θ : TiedWeights N d m r ↦ tiedLogit θ y₁ n) =
        (fun θ : TiedWeights N d m r ↦ tiedLogit θ y₂ n) :=
      funext fun θ ↦ tiedLogit_congr_of_le θ hxy
    have h2 : HasFDerivAt (fun θ ↦ tiedLogit θ y₁ n) (dLogit n y₂) θ₀ := heq ▸ hDiff n y₂
    exact congr_arg (· Δ) ((hDiff n y₁).unique h2)
  have hlhs : (∑ x : Fin (N + 1) → Fin 2,
      seqProb p q x * (markovKernel p q (x n.castSucc) 1 - tiedPredProb θ₀ (initSeq x) n) *
        dLogit n (initSeq x) Δ) =
      (∑ x : Fin (N + 1) → Fin 2,
        seqProb p q x * (dLogit n (initSeq x) Δ * markovKernel p q (x n.castSucc) 1)) -
      (∑ x : Fin (N + 1) → Fin 2,
        seqProb p q x * (tiedPredProb θ₀ (initSeq x) n * dLogit n (initSeq x) Δ)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    ring
  have hrhs : (∑ x : Fin (N + 1) → Fin 2,
      seqProb p q x * (bitVal (x n.succ) - tiedPredProb θ₀ (initSeq x) n) *
        dLogit n (initSeq x) Δ) =
      (∑ x : Fin (N + 1) → Fin 2,
        seqProb p q x * (dLogit n (initSeq x) Δ * bitVal (x n.succ))) -
      (∑ x : Fin (N + 1) → Fin 2,
        seqProb p q x * (tiedPredProb θ₀ (initSeq x) n * dLogit n (initSeq x) Δ)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    ring
  have htower := expect_prefix_mul_next p q n (fun y ↦ dLogit n y Δ) hdLogit bitVal
  have hsum_bit : ∀ r : Fin 2, ∑ s : Fin 2, markovKernel p q r s * bitVal s =
      markovKernel p q r 1 := fun r ↦ by
    rw [Fin.sum_univ_two]; simp
  simp_rw [hsum_bit] at htower
  rw [hlhs, hrhs, htower]

/-- Lemma 2 (`lmm:grad_comp`) in Euclidean gradient (`∇`) form for `tiedLoss`. -/
theorem gradient_tiedLoss_eq_cond {p q : ℝ} {N d m r : ℕ} {θ₀ : TiedWeights N d m r}
    (hDiff : ∀ (n : Fin N) (y : Fin N → Fin 2),
      DifferentiableAt ℝ (fun θ ↦ tiedLogit θ y n) θ₀) :
    ∇ (tiedLoss p q) θ₀ =
      -(1 / (N : ℝ)) • ∑ n : Fin N, ∑ x : Fin (N + 1) → Fin 2,
        (seqProb p q x *
          (markovKernel p q (x n.castSucc) 1 - tiedPredProb θ₀ (initSeq x) n)) •
          ∇ (fun θ ↦ tiedLogit θ (initSeq x) n) θ₀ := by
  have hfd := hasFDerivAt_tiedLoss_cond (p := p) (q := q)
    (dLogit := fun n y ↦ fderiv ℝ (fun θ ↦ tiedLogit θ y n) θ₀)
    (fun n y ↦ (hDiff n y).hasFDerivAt)
  have hgrad := hfd.hasGradientAt.gradient
  rw [hgrad]
  simp only [map_smul, map_sum, gradient]

/-- Remark 4 (`proofs.tex:40-43`): any untied parameter where `predProb` matches the Markov
kernel and `logit` is differentiable has zero gradient `HasGradientAt (untiedLoss p q) 0 θ₀`. -/
theorem hasGradientAt_untiedLoss_zero_of_predProb_eq {p q : ℝ} {N d m r : ℕ}
    {θ₀ : UntiedWeights N d m r}
    (hDiff : ∀ (n : Fin N) (y : Fin N → Fin 2),
      DifferentiableAt ℝ (fun θ ↦ logit θ y n) θ₀)
    (hpred : ∀ (x : Fin N → Fin 2) (n : Fin N),
      predProb θ₀ x n = markovKernel p q (x n) 1) :
    HasGradientAt (untiedLoss p q) 0 θ₀ := by
  have hfd := hasFDerivAt_untiedLoss_cond (p := p) (q := q)
    (dLogit := fun n y ↦ fderiv ℝ (fun θ ↦ logit θ y n) θ₀)
    (fun n y ↦ (hDiff n y).hasFDerivAt)
  have hzero : (-(1 / (N : ℝ)) • ∑ n : Fin N, ∑ x : Fin (N + 1) → Fin 2,
      (seqProb p q x * (markovKernel p q (x n.castSucc) 1 - predProb θ₀ (initSeq x) n)) •
        fderiv ℝ (fun θ ↦ logit θ (initSeq x) n) θ₀) = 0 := by
    have heach : ∀ (n : Fin N) (x : Fin (N + 1) → Fin 2),
        markovKernel p q (x n.castSucc) 1 - predProb θ₀ (initSeq x) n = 0 := fun n x ↦ by
      rw [hpred (initSeq x) n]; simp [initSeq_apply]
    simp only [heach, mul_zero, zero_smul, Finset.sum_const_zero, smul_zero]
  rw [hzero] at hfd
  simpa using hfd.hasGradientAt

/-- Remark 4 (`proofs.tex:40-43`) for weight-tied parameters. -/
theorem hasGradientAt_tiedLoss_zero_of_predProb_eq {p q : ℝ} {N d m r : ℕ}
    {θ₀ : TiedWeights N d m r}
    (hDiff : ∀ (n : Fin N) (y : Fin N → Fin 2),
      DifferentiableAt ℝ (fun θ ↦ tiedLogit θ y n) θ₀)
    (hpred : ∀ (x : Fin N → Fin 2) (n : Fin N),
      tiedPredProb θ₀ x n = markovKernel p q (x n) 1) :
    HasGradientAt (tiedLoss p q) 0 θ₀ := by
  have hfd := hasFDerivAt_tiedLoss_cond (p := p) (q := q)
    (dLogit := fun n y ↦ fderiv ℝ (fun θ ↦ tiedLogit θ y n) θ₀)
    (fun n y ↦ (hDiff n y).hasFDerivAt)
  have hzero : (-(1 / (N : ℝ)) • ∑ n : Fin N, ∑ x : Fin (N + 1) → Fin 2,
      (seqProb p q x * (markovKernel p q (x n.castSucc) 1 - tiedPredProb θ₀ (initSeq x) n)) •
        fderiv ℝ (fun θ ↦ tiedLogit θ (initSeq x) n) θ₀) = 0 := by
    have heach : ∀ (n : Fin N) (x : Fin (N + 1) → Fin 2),
        markovKernel p q (x n.castSucc) 1 - tiedPredProb θ₀ (initSeq x) n = 0 := fun n x ↦ by
      rw [hpred (initSeq x) n]; simp [initSeq_apply]
    simp only [heach, mul_zero, zero_smul, Finset.sum_const_zero, smul_zero]
  rw [hzero] at hfd
  simpa using hfd.hasGradientAt

/-- At any untied parameter with $\mathbf{a} = 0$, $\mathbf{e} = 0$, and
$\sigma(b) = \pi_1$, the loss gradient vanishes (`HasGradientAt (untiedLoss p q) 0 θ₀`). -/
theorem hasGradientAt_untiedLoss_zero_of_a_e_zero {p q : ℝ} (hpq : p + q ≠ 0)
    {N d m r : ℕ} {θ₀ : UntiedWeights N d m r}
    (ha : θ₀.a = 0) (he : θ₀.e = 0) (hb : sigmoid θ₀.b = stationaryDist p q 1) :
    HasGradientAt (untiedLoss p q) 0 θ₀ := by
  let dLogit : Fin N → (Fin N → Fin 2) → UntiedWeights N d m r →L[ℝ] ℝ :=
    fun n y ↦ (innerSL ℝ (ffOut θ₀ y n)).comp UntiedWeights.aCLM + UntiedWeights.bCLM
  have hDiff : ∀ n y, HasFDerivAt (fun θ ↦ logit θ y n) (dLogit n y) θ₀ :=
    fun n y ↦ hasFDerivAt_logit_of_a_zero ha y n
  have hfd := hasFDerivAt_untiedLoss (p := p) (q := q)
    (dLogit := fun n x ↦ dLogit n (initSeq x))
    (fun n x ↦ hDiff n (initSeq x))
  have hzero : (-(1 / (N : ℝ)) • ∑ n : Fin N, ∑ x : Fin (N + 1) → Fin 2,
      (seqProb p q x * (bitVal (x n.succ) - predProb θ₀ (initSeq x) n)) •
        dLogit n (initSeq x)) = 0 := by
    ext Δ
    simp only [FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply, Finset.sum_apply,
      zero_apply, smul_eq_mul]
    have hconst : ∀ n : Fin N, ∑ x : Fin (N + 1) → Fin 2,
        seqProb p q x * (bitVal (x n.succ) - predProb θ₀ (initSeq x) n) *
          dLogit n (initSeq x) Δ = 0 := by
      intro n
      let c_n : ℝ := dLogit n (fun _ ↦ 0) Δ
      have hd_eq : ∀ x : Fin (N + 1) → Fin 2, dLogit n (initSeq x) Δ = c_n := fun x ↦ by
        simp only [c_n, dLogit, add_apply, ContinuousLinearMap.comp_apply,
          ffOut_congr_of_e_zero he (initSeq x) (fun _ ↦ 0) n]
      have hpred_eq : ∀ x : Fin (N + 1) → Fin 2,
          predProb θ₀ (initSeq x) n = stationaryDist p q 1 := fun x ↦ by
        rw [predProb_of_a_zero ha, hb]
      simp_rw [hd_eq, hpred_eq, ← Finset.sum_mul, expect_next_sub_stationary_eq_zero hpq n,
        zero_mul]
    simp [hconst]
  rw [hzero] at hfd
  simpa using hfd.hasGradientAt

/-- At any weight-tied parameter with $\mathbf{a} = 0$ and $\sigma(b) = \pi_1$, the loss
gradient vanishes (`HasGradientAt (tiedLoss p q) 0 θ₀`). -/
theorem hasGradientAt_tiedLoss_zero_of_a_zero {p q : ℝ} (hpq : p + q ≠ 0)
    {N d m r : ℕ} {θ₀ : TiedWeights N d m r}
    (ha : θ₀.a = 0) (hb : sigmoid θ₀.b = stationaryDist p q 1) :
    HasGradientAt (tiedLoss p q) 0 θ₀ := by
  have hu := hasGradientAt_untiedLoss_zero_of_a_e_zero hpq (θ₀ := θ₀.toUntied)
    (by simpa using ha) (by simpa using ha) (by simpa using hb)
  rw [← TiedWeights.toUntiedCLM_apply θ₀] at hu
  have hcomp := hu.hasFDerivAt.comp θ₀ TiedWeights.toUntiedCLM.hasFDerivAt
  have hfun : (untiedLoss p q ∘ ⇑(TiedWeights.toUntiedCLM :
      TiedWeights N d m r →L[ℝ] UntiedWeights N d m r)) = tiedLoss p q := by
    ext θ; rw [Function.comp_apply, TiedWeights.toUntiedCLM_apply, tiedLoss_def]
  rw [hfun, map_zero, ContinuousLinearMap.zero_comp] at hcomp
  simpa using hcomp.hasGradientAt

/-! ### 5. ReLU-Kink Non-Differentiability Counterexamples (Erratum for Lemma 2) -/

private lemma not_differentiableAt_relu_kink_1d :
    ¬ DifferentiableAt ℝ (fun t : ℝ ↦
      (1 / 2 : ℝ) * (binaryCrossEntropyLogit 1 (t + relu t) * (1 / 4 : ℝ) +
        binaryCrossEntropyLogit 0 (t + relu t) * (3 / 4 : ℝ)) +
      (1 / 2 : ℝ) * (binaryCrossEntropyLogit 1 (2 + 2 * t) * (3 / 4 : ℝ) +
        binaryCrossEntropyLogit 0 (2 + 2 * t) * (1 / 4 : ℝ))) 0 := by
  intro hdiff
  let g_smooth : ℝ → ℝ := fun t ↦
    (1 / 2 : ℝ) * (binaryCrossEntropyLogit 1 (2 + 2 * t) * (3 / 4 : ℝ) +
      binaryCrossEntropyLogit 0 (2 + 2 * t) * (1 / 4 : ℝ))
  have hg_smooth : DifferentiableAt ℝ g_smooth 0 := by
    refine (((differentiable_binaryCrossEntropyLogit 1 _).comp 0
      ((differentiable_const 2).add ((differentiable_const 2).mul differentiable_id) 0)).mul_const
      _).add
      (((differentiable_binaryCrossEntropyLogit 0 _).comp 0
        ((differentiable_const 2).add ((differentiable_const 2).mul differentiable_id)
          0)).mul_const _) |>.const_mul _
  let f : ℝ → ℝ := fun t ↦
    (1 / 2 : ℝ) * (binaryCrossEntropyLogit 1 (t + relu t) * (1 / 4 : ℝ) +
      binaryCrossEntropyLogit 0 (t + relu t) * (3 / 4 : ℝ))
  have hfirst : DifferentiableAt ℝ f 0 := by
    convert hdiff.sub hg_smooth using 1
    ext t; simp [f, g_smooth]
  have hd_at : HasDerivAt f (deriv f 0) 0 := hfirst.hasDerivAt
  have hev_nonneg : f =ᶠ[𝓝[Set.Ici 0] 0] fun t : ℝ ↦
      (1 / 2 : ℝ) * (binaryCrossEntropyLogit 1 (2 * t) * (1 / 4 : ℝ) +
        binaryCrossEntropyLogit 0 (2 * t) * (3 / 4 : ℝ)) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : 0 ≤ t := ht
    have htr : t + relu t = 2 * t := by rw [relu_of_nonneg ht0]; ring
    simp [f, htr]
  have hev_nonpos : f =ᶠ[𝓝[Set.Iic 0] 0] fun t : ℝ ↦
      (1 / 2 : ℝ) * (binaryCrossEntropyLogit 1 t * (1 / 4 : ℝ) +
        binaryCrossEntropyLogit 0 t * (3 / 4 : ℝ)) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : t ≤ 0 := ht
    have htr : t + relu t = t := by rw [relu_of_nonpos ht0, add_zero]
    simp [f, htr]
  have hd_right_fn : HasDerivAt (fun t : ℝ ↦
      (1 / 2 : ℝ) * (binaryCrossEntropyLogit 1 (2 * t) * (1 / 4 : ℝ) +
        binaryCrossEntropyLogit 0 (2 * t) * (3 / 4 : ℝ))) (1 / 4 : ℝ) 0 := by
    have h2 : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul 2
    have h1 : HasDerivAt (fun t : ℝ ↦ binaryCrossEntropyLogit 1 (2 * t) * (1 / 4 : ℝ))
        (-(1 - sigmoid (2 * 0)) * 2 * (1 / 4 : ℝ)) 0 :=
      ((hasDerivAt_binaryCrossEntropyLogit 1 (2 * 0)).comp 0 h2).mul_const (1 / 4 : ℝ)
    have h0 : HasDerivAt (fun t : ℝ ↦ binaryCrossEntropyLogit 0 (2 * t) * (3 / 4 : ℝ))
        (-(0 - sigmoid (2 * 0)) * 2 * (3 / 4 : ℝ)) 0 :=
      ((hasDerivAt_binaryCrossEntropyLogit 0 (2 * 0)).comp 0 h2).mul_const (3 / 4 : ℝ)
    convert (h1.fun_add h0).const_mul (1 / 2 : ℝ) using 1
    simp only [mul_zero, Real.sigmoid_zero]
    norm_num
  have hd_left_fn : HasDerivAt (fun t : ℝ ↦
      (1 / 2 : ℝ) * (binaryCrossEntropyLogit 1 t * (1 / 4 : ℝ) +
        binaryCrossEntropyLogit 0 t * (3 / 4 : ℝ))) (1 / 8 : ℝ) 0 := by
    have h1 := (hasDerivAt_binaryCrossEntropyLogit 1 0).mul_const (1 / 4 : ℝ)
    have h0 := (hasDerivAt_binaryCrossEntropyLogit 0 0).mul_const (3 / 4 : ℝ)
    convert (h1.fun_add h0).const_mul (1 / 2 : ℝ) using 1
    simp only [Real.sigmoid_zero]
    norm_num
  have hr : HasDerivWithinAt (fun t : ℝ ↦
      (1 / 2 : ℝ) * (binaryCrossEntropyLogit 1 (2 * t) * (1 / 4 : ℝ) +
        binaryCrossEntropyLogit 0 (2 * t) * (3 / 4 : ℝ))) (deriv f 0) (Set.Ici 0) 0 :=
    (hd_at.hasDerivWithinAt (s := Set.Ici 0)).congr_of_eventuallyEq hev_nonneg.symm
      (by simp [f])
  have hl : HasDerivWithinAt (fun t : ℝ ↦
      (1 / 2 : ℝ) * (binaryCrossEntropyLogit 1 t * (1 / 4 : ℝ) +
        binaryCrossEntropyLogit 0 t * (3 / 4 : ℝ))) (deriv f 0) (Set.Iic 0) 0 :=
    (hd_at.hasDerivWithinAt (s := Set.Iic 0)).congr_of_eventuallyEq hev_nonpos.symm
      (by simp [f])
  have h1 : deriv f 0 = (1 / 4 : ℝ) :=
    (uniqueDiffWithinAt_Ici 0).eq_deriv (Set.Ici 0) hr hd_right_fn.hasDerivWithinAt
  have h2 : deriv f 0 = (1 / 8 : ℝ) :=
    (uniqueDiffWithinAt_Iic 0).eq_deriv (Set.Iic 0) hl hd_left_fn.hasDerivWithinAt
  linarith

/-- Explicit counterexample showing that `tiedLoss` can fail to be differentiable at a ReLU kink
$(\mathbf{W}_1 \mathbf{y}_n)_j = 0$ (Lemma 2 erratum). Here $N = d = m = r = 1$,
$p = q = 1/4$, $\mathbf{a} = \mathbf{e} = \mathbf{1}$, $\mathbf{p}_0 = 0$, $\mathbf{W}_O = 0$,
$\mathbf{W}_1 = \mathbf{W}_2 = [1]$, $b = 0$. -/
theorem not_differentiableAt_tiedLoss_at_relu_kink :
    ∃ (θ₀ : TiedWeights 1 1 1 1),
      ¬ DifferentiableAt ℝ (tiedLoss (1 / 4) (1 / 4)) θ₀ := by
  let v1 : EuclideanSpace ℝ (Fin 1) := onesVec 1
  let M1 : Matrix (Fin 1) (Fin 1) ℝ := onesMat 1 1
  let θ₀ : TiedWeights 1 1 1 1 := ⟨v1, fun _ ↦ 0, 0, 0, 0, 0, M1, M1, 0⟩
  let δ : TiedWeights 1 1 1 1 := ⟨0, fun _ ↦ v1, 0, 0, 0, 0, 0, 0, 0⟩
  refine ⟨θ₀, fun hdiff ↦ not_differentiableAt_relu_kink_1d ?_⟩
  have hline : DifferentiableAt ℝ (fun t : ℝ ↦ tiedLoss (1 / 4) (1 / 4) (θ₀ + t • δ)) 0 := by
    have hpath : HasDerivAt (fun t : ℝ ↦ θ₀ + t • δ) δ 0 := by
      have h := ((hasDerivAt_id (0 : ℝ)).smul_const δ).const_add θ₀
      simpa using h
    obtain ⟨f', hf'⟩ := hdiff
    have hf0 : HasFDerivAt (tiedLoss (1 / 4) (1 / 4)) f' (θ₀ + (0 : ℝ) • δ) := by
      simpa only [zero_smul, add_zero] using hf'
    exact (hf0.comp_hasDerivAt 0 hpath).differentiableAt
  have hev : (fun t : ℝ ↦ tiedLoss (1 / 4) (1 / 4) (θ₀ + t • δ)) =ᶠ[𝓝 0]
      (fun t : ℝ ↦
        (1 / 2 : ℝ) * (binaryCrossEntropyLogit 1 (t + relu t) * (1 / 4 : ℝ) +
          binaryCrossEntropyLogit 0 (t + relu t) * (3 / 4 : ℝ)) +
        (1 / 2 : ℝ) * (binaryCrossEntropyLogit 1 (2 + 2 * t) * (3 / 4 : ℝ) +
          binaryCrossEntropyLogit 0 (2 + 2 * t) * (1 / 4 : ℝ))) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
    have ht_abs : |t| < 1 / 2 := by simpa [Real.dist_eq] using ht
    have h12t : 0 ≤ 1 + t := by linarith [(abs_lt.mp ht_abs).1]
    have hlogit0 : ∀ x : Fin 1 → Fin 2, x 0 = 0 →
        tiedLogit (θ₀ + t • δ) x 0 = t + relu t := fun x hx ↦ by
      have ha_eq : (θ₀ + t • δ).a = v1 := by ext j; simp [θ₀, δ, v1]
      have hp_eq : (θ₀ + t • δ).p 0 = t • v1 := by ext j; simp [θ₀, δ, v1]
      have hWO : (θ₀ + t • δ).W_O = 0 := by ext i j; simp [θ₀, δ]
      have hW1 : (θ₀ + t • δ).W_1 = M1 := by ext i j; simp [θ₀, δ, M1]
      have hW2 : (θ₀ + t • δ).W_2 = M1 := by ext i j; simp [θ₀, δ, M1]
      have hb : (θ₀ + t • δ).b = 0 := by simp [θ₀, δ]
      rw [tiedLogit_eq, logit_def, TiedWeights.toUntied_a, TiedWeights.toUntied_b, ha_eq, hb,
        add_zero, ffOut_def, attnOut_of_W_O_zero (by simpa using hWO), embedVec_def,
        TiedWeights.toUntied_e, TiedWeights.toUntied_p, ha_eq, hp_eq, hx, bitVal_zero, zero_smul,
        zero_add, TiedWeights.toUntied_W_1, TiedWeights.toUntied_W_2, hW1, hW2]
      have hw1 : M1.toEuclideanLin (t • v1) = t • v1 := by
        ext i; simp [M1, v1]
      have hr : reluVec (t • v1) = (relu t) • v1 := by
        ext i; simp [v1, reluVec_apply]
      have hw2 : M1.toEuclideanLin ((relu t) • v1) = (relu t) • v1 := by
        ext i; simp [M1, v1]
      rw [hw1, hr, hw2, inner_add_right, inner_smul_right, inner_smul_right]
      have hv1 : ⟪v1, v1⟫_ℝ = 1 := by simp [v1]
      rw [hv1]
      ring
    have hlogit1 : ∀ x : Fin 1 → Fin 2, x 0 = 1 →
        tiedLogit (θ₀ + t • δ) x 0 = 2 + 2 * t := fun x hx ↦ by
      have ha_eq : (θ₀ + t • δ).a = v1 := by ext j; simp [θ₀, δ, v1]
      have hp_eq : (θ₀ + t • δ).p 0 = t • v1 := by ext j; simp [θ₀, δ, v1]
      have hWO : (θ₀ + t • δ).W_O = 0 := by ext i j; simp [θ₀, δ]
      have hW1 : (θ₀ + t • δ).W_1 = M1 := by ext i j; simp [θ₀, δ, M1]
      have hW2 : (θ₀ + t • δ).W_2 = M1 := by ext i j; simp [θ₀, δ, M1]
      have hb : (θ₀ + t • δ).b = 0 := by simp [θ₀, δ]
      have hvec : v1 + t • v1 = (1 + t) • v1 := by rw [add_smul, one_smul]
      rw [tiedLogit_eq, logit_def, TiedWeights.toUntied_a, TiedWeights.toUntied_b, ha_eq, hb,
        add_zero, ffOut_def, attnOut_of_W_O_zero (by simpa using hWO), embedVec_def,
        TiedWeights.toUntied_e, TiedWeights.toUntied_p, ha_eq, hp_eq, hx, bitVal_one, one_smul,
        TiedWeights.toUntied_W_1, TiedWeights.toUntied_W_2, hW1, hW2, hvec]
      have hw1 : M1.toEuclideanLin ((1 + t) • v1) = (1 + t) • v1 := by
        ext i; simp [M1, v1]
      have hr : reluVec ((1 + t) • v1) = (1 + t) • v1 := by
        ext i; simp [v1, reluVec_apply, relu_of_nonneg h12t]
      have hw2 : M1.toEuclideanLin ((1 + t) • v1) = (1 + t) • v1 := by
        ext i; simp [M1, v1]
      rw [hw1, hr, hw2, inner_add_right, inner_smul_right]
      have hv1 : ⟪v1, v1⟫_ℝ = 1 := by simp [v1]
      rw [hv1]
      ring
    rw [tiedLoss_eq_binaryCrossEntropyLogit]
    simp only [Nat.cast_one, div_one, one_mul, Fin.sum_univ_one]
    have hseq : ∀ x : Fin 2 → Fin 2,
        seqProb (1 / 4) (1 / 4) x =
          stationaryDist (1 / 4) (1 / 4) (x 0) * markovKernel (1 / 4) (1 / 4) (x 0) (x 1) := by
      intro x
      rw [seqProb_def, Fin.prod_univ_one]
      rfl
    let hequiv : (Fin 2 → Fin 2) ≃ Fin 2 × Fin 2 :=
      { toFun := fun x ↦ (x 0, x 1)
        invFun := fun p i ↦ if i = 0 then p.1 else p.2
        left_inv := fun x ↦ by ext i; fin_cases i <;> rfl
        right_inv := fun ⟨a, b⟩ ↦ rfl }
    rw [← hequiv.symm.sum_comp, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, Fin.isValue]
    have hs00 : seqProb (1 / 4) (1 / 4) (hequiv.symm (0, 0)) = (1 / 2 : ℝ) * (3 / 4 : ℝ) := by
      rw [hseq]; simp [hequiv]; norm_num
    have hs01 : seqProb (1 / 4) (1 / 4) (hequiv.symm (0, 1)) = (1 / 2 : ℝ) * (1 / 4 : ℝ) := by
      rw [hseq]; simp [hequiv]; norm_num
    have hs10 : seqProb (1 / 4) (1 / 4) (hequiv.symm (1, 0)) = (1 / 2 : ℝ) * (1 / 4 : ℝ) := by
      rw [hseq]; simp [hequiv]; norm_num
    have hs11 : seqProb (1 / 4) (1 / 4) (hequiv.symm (1, 1)) = (1 / 2 : ℝ) * (3 / 4 : ℝ) := by
      rw [hseq]; simp [hequiv]; norm_num
    have hl00 : tiedLogit (θ₀ + t • δ) (initSeq (hequiv.symm (0, 0))) 0 = t + relu t :=
      hlogit0 _ (by simp [initSeq_apply, hequiv])
    have hl01 : tiedLogit (θ₀ + t • δ) (initSeq (hequiv.symm (0, 1))) 0 = t + relu t :=
      hlogit0 _ (by simp [initSeq_apply, hequiv])
    have hl10 : tiedLogit (θ₀ + t • δ) (initSeq (hequiv.symm (1, 0))) 0 = 2 + 2 * t :=
      hlogit1 _ (by simp [initSeq_apply, hequiv])
    have hl11 : tiedLogit (θ₀ + t • δ) (initSeq (hequiv.symm (1, 1))) 0 = 2 + 2 * t :=
      hlogit1 _ (by simp [initSeq_apply, hequiv])
    have hb00 : bitVal ((hequiv.symm (0, 0)) (0 : Fin 1).succ) = 0 := by simp [hequiv]
    have hb01 : bitVal ((hequiv.symm (0, 1)) (0 : Fin 1).succ) = 1 := by simp [hequiv]
    have hb10 : bitVal ((hequiv.symm (1, 0)) (0 : Fin 1).succ) = 0 := by simp [hequiv]
    have hb11 : bitVal ((hequiv.symm (1, 1)) (0 : Fin 1).succ) = 1 := by simp [hequiv]
    rw [hs00, hs01, hs10, hs11, hl00, hl01, hl10, hl11, hb00, hb01, hb10, hb11]
    ring
  exact hline.congr_of_eventuallyEq hev.symm

/-- Explicit counterexample showing that `untiedLoss` can fail to be differentiable at a ReLU
kink (Lemma 2 erratum). -/
theorem not_differentiableAt_untiedLoss_at_relu_kink :
    ∃ (θ₀ : UntiedWeights 1 1 1 1),
      ¬ DifferentiableAt ℝ (untiedLoss (1 / 4) (1 / 4)) θ₀ := by
  obtain ⟨θ₀, hnot⟩ := not_differentiableAt_tiedLoss_at_relu_kink
  refine ⟨θ₀.toUntied, fun hdiff ↦ hnot ?_⟩
  have hfun : tiedLoss (1 / 4) (1 / 4) =
      (untiedLoss (1 / 4) (1 / 4) ∘
        (TiedWeights.toUntiedCLM : TiedWeights 1 1 1 1 →L[ℝ] UntiedWeights 1 1 1 1)) := by
    ext θ; rw [Function.comp_apply, TiedWeights.toUntiedCLM_apply, tiedLoss_def]
  rw [← TiedWeights.toUntiedCLM_apply θ₀] at hdiff
  have hcomp := hdiff.comp θ₀ TiedWeights.toUntiedCLM.differentiableAt
  rw [← hfun] at hcomp
  exact hcomp

end Papers.arxiv_2402_04161
