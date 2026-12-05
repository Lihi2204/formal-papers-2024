module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenrui Yu, Richard Heusdens, Jun Pang,
   Qiongxiu Li, "Privacy-Preserving Distributed Maximum Consensus Without Accuracy Loss",
   arXiv:2409.10226 (v1), https://arxiv.org/abs/2409.10226. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Papers.arxiv_2409_10226.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Algebraic Recurrences and Trajectory Factorization

This module formalizes the dynamical recurrences in Appendix A (`\label{pf.thm1}`) of Yu, Heusdens,
Pang, and Li, *Privacy-Preserving Distributed Maximum Consensus Without Accuracy Loss*
(`arXiv:2409.10226v1`), and constructs a deterministic measurable decoder reconstructing the entire
adversary view $\mathcal{O}$ (`\eqref{eq.ind}`) from the reduced sufficient statistic $\mathcal{W}$
whenever the privacy no-exchange condition (`\eqref{eq:cond}`) holds at all honest nodes.

## Main declarations

* `Papers.«arxiv-2409.10226».zReg_diff_eq`: regular dual difference identity (`\eqref{eq:zdif}`):
  $z_{j|i}^{(t+2)} - z_{j|i}^{(t+1)} = c A_{ij} x_i^{(t+2)} - \frac{1}{2} c A_{ij} x_i^{(t+1)} +
  \frac{1}{2} c A_{ji} x_j^{(t+1)}$.
* `Papers.«arxiv-2409.10226».x_diff_eq`, `Papers.«arxiv-2409.10226».primalIter_add_two_eq`: primal
  increment recurrence (`\eqref{eq:zxSuf}`) expressing $x_j^{(t+3)}$ directly from $x^{(t+2)}$,
  $x^{(t+1)}$, and $z_{j|j'}^{(t+2)} - z_{j|j'}^{(t+1)}$.
* `Papers.«arxiv-2409.10226».AdversaryObs`, `Papers.«arxiv-2409.10226».adversaryObs`: the complete
  joint observation $\mathcal{O}$ of eavesdropping and passive adversaries (`\eqref{eq.ind}`).
* `Papers.«arxiv-2409.10226».SufficientStatistic`, `Papers.«arxiv-2409.10226».sufficientStatistic`:
  the reduced statistic $\mathcal{W}$ (`pf.thm1` step `(d)`).
* `Papers.«arxiv-2409.10226».reconstructObs`, `Papers.«arxiv-2409.10226».measurable_reconstructObs`,
  `Papers.«arxiv-2409.10226».reconstructObs_eq_adversaryObs`: deterministic measurable
  reconstruction of $\mathcal{O}$ from $\mathcal{W}$ under honest-node no-exchange conditions.
* `Papers.«arxiv-2409.10226».extractMaskedSecret`,
  `Papers.«arxiv-2409.10226».measurable_extractMaskedSecret`,
  `Papers.«arxiv-2409.10226».extractMaskedSecret_eq`: deterministic measurable recovery of
  $z_{i|i'}^{(0)} + \frac{1}{2} c s_i$ from $\mathcal{O}$ for any honest node $i$.

## Source correspondence

* Appendix A (Eqs. (13)–(14)): `zReg_diff_eq`, `x_diff_eq`, `primalIter_add_two_eq`.
* Section III.B & Appendix A (Eq. (10), steps `(a)`–`(d)`): `AdversaryObs`,
  `adversaryObs`, `SufficientStatistic`, `sufficientStatistic`, `reconstructObs`,
  `reconstructObs_eq_adversaryObs`, `extractMaskedSecret_eq`. Note that
  `reconstructObs_eq_adversaryObs` assumes `noExchangeCond` (Eq. (11)) for all honest nodes `j`
  (`isCorrupt j = false`) and all `t ≤ tMax`, as required by step `(c)` in Appendix A.
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2409_10226

/-! ### Algebraic Difference Identities (`\eqref{eq:zdif}` and `\eqref{eq:zxSuf}`) -/

section AlgebraicRecurrences

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Regular dual variable difference identity (`\eqref{eq:zdif}`): for every edge `(i, j)` of `G`
and iteration `t ≥ 0`,
$$z_{j|i}^{(t+2)} - z_{j|i}^{(t+1)} = c A_{ij} x_i^{(t+2)} - \frac{1}{2} c A_{ij} x_i^{(t+1)} +
  \frac{1}{2} c A_{ji} x_j^{(t+1)}.$$ -/
theorem zReg_diff_eq (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℝ) (s : V → ℝ)
    (st₀ : DualState V) (t : ℕ) {i j : V} :
    (dualIter G c s st₀ (t + 2)).zReg j i - (dualIter G c s st₀ (t + 1)).zReg j i =
      c * edgeSign i j * primalIter G c s st₀ (t + 1) i -
        (1 / 2 : ℝ) * c * edgeSign i j * primalIter G c s st₀ t i +
        (1 / 2 : ℝ) * c * edgeSign j i * primalIter G c s st₀ t j := by
  have h1 : (dualIter G c s st₀ (t + 1)).zReg j i =
      (1 / 2 : ℝ) * (dualIter G c s st₀ t).zReg j i +
        (1 / 2 : ℝ) * ((dualIter G c s st₀ t).zReg i j +
          2 * c * edgeSign i j * primalIter G c s st₀ t i) := by
    rw [dualIter_succ, stepDual_zReg, primalIter_def]
  have h2 : (dualIter G c s st₀ (t + 1)).zReg i j =
      (1 / 2 : ℝ) * (dualIter G c s st₀ t).zReg i j +
        (1 / 2 : ℝ) * ((dualIter G c s st₀ t).zReg j i +
          2 * c * edgeSign j i * primalIter G c s st₀ t j) := by
    rw [dualIter_succ, stepDual_zReg, primalIter_def]
  have h3 : (dualIter G c s st₀ (t + 2)).zReg j i =
      (1 / 2 : ℝ) * (dualIter G c s st₀ (t + 1)).zReg j i +
        (1 / 2 : ℝ) * ((dualIter G c s st₀ (t + 1)).zReg i j +
          2 * c * edgeSign i j * primalIter G c s st₀ (t + 1) i) := by
    rw [dualIter_succ, stepDual_zReg, primalIter_def]
  linarith

/-- Primal increment identity (`\eqref{eq:zxSuf}`): for `c ≠ 0` and any node `j`,
$$x_j^{(t+3)} - x_j^{(t+2)} = \frac{c \sum_{k \in \mathcal{N}_j} \left(x_k^{(t+2)} -
  \frac{1}{2} x_k^{(t+1)} - \frac{1}{2} x_j^{(t+1)}\right) + (z_{j|j'}^{(t+2)} -
  z_{j|j'}^{(t+1)})}{c (d_j + 1)}.$$ -/
theorem x_diff_eq (G : SimpleGraph V) [DecidableRel G.Adj] {c : ℝ} (hc : c ≠ 0) (s : V → ℝ)
    (st₀ : DualState V) (t : ℕ) (j : V) :
    primalIter G c s st₀ (t + 2) j - primalIter G c s st₀ (t + 1) j =
      (c * ∑ k ∈ G.neighborFinset j,
          (primalIter G c s st₀ (t + 1) k -
            (1 / 2 : ℝ) * primalIter G c s st₀ t k -
            (1 / 2 : ℝ) * primalIter G c s st₀ t j) +
        ((dualIter G c s st₀ (t + 2)).zRegDum j - (dualIter G c s st₀ (t + 1)).zRegDum j)) /
        (c * ((G.degree j : ℝ) + 1)) := by
  have hdeg : (G.degree j : ℝ) + 1 ≠ 0 := by positivity
  have hden : c * ((G.degree j : ℝ) + 1) ≠ 0 := mul_ne_zero hc hdeg
  rw [primalIter_def G c s st₀ (t + 2), primalIter_def G c s st₀ (t + 1),
    xNext_def, xNext_def, ← sub_div]
  congr 1
  have hsum :
      -(∑ k ∈ G.neighborFinset j, edgeSign j k * (dualIter G c s st₀ (t + 2)).zReg j k -
          ∑ k ∈ G.neighborFinset j, edgeSign j k * (dualIter G c s st₀ (t + 1)).zReg j k) =
        c * ∑ k ∈ G.neighborFinset j,
          (primalIter G c s st₀ (t + 1) k -
            (1 / 2 : ℝ) * primalIter G c s st₀ t k -
            (1 / 2 : ℝ) * primalIter G c s st₀ t j) := by
    rw [← sum_sub_distrib, mul_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun k hk ↦ ?_
    have hadj : G.Adj j k := (G.mem_neighborFinset j k).mp hk
    have hzdif := zReg_diff_eq G c s st₀ t (i := k) (j := j)
    have hmul : edgeSign j k * edgeSign k j = -1 := edgeSign_mul_symm_of_adj hadj
    have hsq : edgeSign j k ^ 2 = 1 := edgeSign_sq_of_adj hadj
    calc
      -(edgeSign j k * (dualIter G c s st₀ (t + 2)).zReg j k -
          edgeSign j k * (dualIter G c s st₀ (t + 1)).zReg j k)
        = -edgeSign j k *
            ((dualIter G c s st₀ (t + 2)).zReg j k - (dualIter G c s st₀ (t + 1)).zReg j k) := by
          ring
      _ = -edgeSign j k *
            (c * edgeSign k j * primalIter G c s st₀ (t + 1) k -
              (1 / 2 : ℝ) * c * edgeSign k j * primalIter G c s st₀ t k +
              (1 / 2 : ℝ) * c * edgeSign j k * primalIter G c s st₀ t j) := by rw [hzdif]
      _ = -c * (edgeSign j k * edgeSign k j) * primalIter G c s st₀ (t + 1) k +
            (1 / 2 : ℝ) * c * (edgeSign j k * edgeSign k j) * primalIter G c s st₀ t k -
            (1 / 2 : ℝ) * c * (edgeSign j k ^ 2) * primalIter G c s st₀ t j := by ring
      _ = c * (primalIter G c s st₀ (t + 1) k -
            (1 / 2 : ℝ) * primalIter G c s st₀ t k -
            (1 / 2 : ℝ) * primalIter G c s st₀ t j) := by
          rw [hmul, hsq]
          ring
  rw [primalIter_def] at hsum
  linarith

/-- Closed-form primal update at step $t + 2$:
$$x_j^{(t+3)} = x_j^{(t+2)} + \frac{c \sum_{k \in \mathcal{N}_j} \left(x_k^{(t+2)} -
  \frac{1}{2} x_k^{(t+1)} - \frac{1}{2} x_j^{(t+1)}\right) + (z_{j|j'}^{(t+2)} -
  z_{j|j'}^{(t+1)})}{c (d_j + 1)}.$$ -/
theorem primalIter_add_two_eq (G : SimpleGraph V) [DecidableRel G.Adj] {c : ℝ} (hc : c ≠ 0)
    (s : V → ℝ) (st₀ : DualState V) (t : ℕ) (j : V) :
    primalIter G c s st₀ (t + 2) j =
      primalIter G c s st₀ (t + 1) j +
        (c * ∑ k ∈ G.neighborFinset j,
            (primalIter G c s st₀ (t + 1) k -
              (1 / 2 : ℝ) * primalIter G c s st₀ t k -
              (1 / 2 : ℝ) * primalIter G c s st₀ t j) +
          ((dualIter G c s st₀ (t + 2)).zRegDum j - (dualIter G c s st₀ (t + 1)).zRegDum j)) /
          (c * ((G.degree j : ℝ) + 1)) :=
  (sub_eq_iff_eq_add.mp (x_diff_eq G hc s st₀ t j)).trans (add_comm _ _)

end AlgebraicRecurrences

/-! ### Adversary View $\mathcal{O}$, Sufficient Statistic $\mathcal{W}$, and Measurable Decoder -/

section ObservationFactorization

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Carrier type of the adversary observation $\mathcal{O}$ (`\eqref{eq.ind}`) over horizon
$\mathcal{T} = \{0, \ldots, t_{\max}\}$:
1. corrupt node private values $\{s_j\}_{j \in \mathcal{V}_c}$,
2. all broadcast primal iterates $\{x_j^{(t+1)}\}_{j \in \mathcal{V}, t \in \mathcal{T}}$,
3. all initial regular edge duals $\{z_{j|k}^{(0)}\}_{(j,k) \in \mathcal{E}}$,
4. all corrupt incident regular duals $\{(z_{j|k}^{(t)}, z_{k|j}^{(t)})\}_{j \in \mathcal{V}_c,
   (j,k) \in \mathcal{E}, t \in \mathcal{T}}$,
5. all corrupt dummy edge duals $\{(z_{j|j'}^{(t)}, z_{j'|j}^{(t)})\}_{j \in \mathcal{V}_c,
   t \in \mathcal{T}}$. -/
abbrev AdversaryObs (V : Type*) (G : SimpleGraph V) (isCorrupt : V → Bool) (tMax : ℕ) : Type _ :=
  ({j : V // isCorrupt j = true} → ℝ) ×
    (Fin (tMax + 1) × V → ℝ) ×
    ({e : V × V // G.Adj e.1 e.2} → ℝ) ×
    (Fin (tMax + 1) × (Σ j : {j : V // isCorrupt j = true}, {k : V // G.Adj j.1 k}) → ℝ × ℝ) ×
    (Fin (tMax + 1) × {j : V // isCorrupt j = true} → ℝ × ℝ)

/-- Evaluate the adversary observation $\mathcal{O}$ (`\eqref{eq.ind}`) on private data `s` and
initial dual state `st₀`. -/
@[expose] noncomputable def adversaryObs (G : SimpleGraph V) [DecidableRel G.Adj]
    (isCorrupt : V → Bool) (c : ℝ) (tMax : ℕ) (s : V → ℝ) (st₀ : DualState V) :
    AdversaryObs V G isCorrupt tMax :=
  (fun j ↦ s j.1,
    fun p ↦ primalIter G c s st₀ p.1.1 p.2,
    fun e ↦ st₀.zReg e.1.1 e.1.2,
    fun p ↦
      ((dualIter G c s st₀ p.1.1).zReg p.2.1.1 p.2.2.1,
       (dualIter G c s st₀ p.1.1).zReg p.2.2.1 p.2.1.1),
    fun p ↦
      ((dualIter G c s st₀ p.1.1).zRegDum p.2.1,
       (dualIter G c s st₀ p.1.1).zDumReg p.2.1))

/-- Definitional unfolding of `adversaryObs`. -/
theorem adversaryObs_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (isCorrupt : V → Bool) (c : ℝ) (tMax : ℕ) (s : V → ℝ) (st₀ : DualState V) :
    adversaryObs G isCorrupt c tMax s st₀ =
      (fun j ↦ s j.1,
        fun p ↦ primalIter G c s st₀ p.1.1 p.2,
        fun e ↦ st₀.zReg e.1.1 e.1.2,
        fun p ↦
          ((dualIter G c s st₀ p.1.1).zReg p.2.1.1 p.2.2.1,
           (dualIter G c s st₀ p.1.1).zReg p.2.2.1 p.2.1.1),
        fun p ↦
          ((dualIter G c s st₀ p.1.1).zRegDum p.2.1,
           (dualIter G c s st₀ p.1.1).zDumReg p.2.1)) :=
  rfl

/-- Carrier type of the reduced sufficient statistic $\mathcal{W}$ (`pf.thm1` step `(d)`):
1. corrupt node private values $\{s_j\}_{j \in \mathcal{V}_c}$,
2. corrupt initial dummy edge duals $\{(z_{j|j'}^{(0)}, z_{j'|j}^{(0)})\}_{j \in \mathcal{V}_c}$,
3. all initial regular edge duals $\{z_{j|k}^{(0)}\}_{(j,k) \in \mathcal{E}}$,
4. honest initial masked secrets $\{z_{j|j'}^{(0)} + \frac{1}{2} c s_j\}_{j \in \mathcal{V}_h}$. -/
abbrev SufficientStatistic (V : Type*) (G : SimpleGraph V) (isCorrupt : V → Bool) : Type _ :=
  ({j : V // isCorrupt j = true} → ℝ) ×
    ({j : V // isCorrupt j = true} → ℝ × ℝ) ×
    ({e : V × V // G.Adj e.1 e.2} → ℝ) ×
    ({j : V // isCorrupt j = false} → ℝ)

/-- Evaluate the reduced sufficient statistic $\mathcal{W}$ on private data `s` and initial dual
state `st₀`. -/
@[expose] noncomputable def sufficientStatistic (G : SimpleGraph V) (isCorrupt : V → Bool)
    (c : ℝ) (s : V → ℝ) (st₀ : DualState V) : SufficientStatistic V G isCorrupt :=
  (fun j ↦ s j.1,
    fun j ↦ (st₀.zRegDum j.1, st₀.zDumReg j.1),
    fun e ↦ st₀.zReg e.1.1 e.1.2,
    fun j ↦ st₀.zRegDum j.1 + (1 / 2 : ℝ) * c * s j.1)

omit [Fintype V] [LinearOrder V] in
/-- Definitional unfolding of `sufficientStatistic`. -/
theorem sufficientStatistic_def (G : SimpleGraph V) (isCorrupt : V → Bool)
    (c : ℝ) (s : V → ℝ) (st₀ : DualState V) :
    sufficientStatistic G isCorrupt c s st₀ =
      (fun j ↦ s j.1,
        fun j ↦ (st₀.zRegDum j.1, st₀.zDumReg j.1),
        fun e ↦ st₀.zReg e.1.1 e.1.2,
        fun j ↦ st₀.zRegDum j.1 + (1 / 2 : ℝ) * c * s j.1) :=
  rfl

/-- Single-step dummy dual transition `(z_{j|j'}^{(t)}, z_{j'|j}^{(t)}) ↦
(z_{j|j'}^{(t+1)}, z_{j'|j}^{(t+1)})` given `s_j` and `x_j^{(t+1)}`. -/
noncomputable def stepDummyPair (c s_j zRD zDR x_j : ℝ) : ℝ × ℝ :=
  let yRD := zRD - 2 * c * x_j + c * s_j
  let yDR := zDR + c * s_j
  if 0 < yRD + yDR then
    ((1 / 2 : ℝ) * zRD + (1 / 2 : ℝ) * yDR, (1 / 2 : ℝ) * zDR + (1 / 2 : ℝ) * yRD)
  else
    ((1 / 2 : ℝ) * zRD - (1 / 2 : ℝ) * yRD, (1 / 2 : ℝ) * zDR - (1 / 2 : ℝ) * yDR)

private lemma Measurable.stepDummyPair {α : Type*} [MeasurableSpace α] (c : ℝ)
    {f₁ f₂ f₃ f₄ : α → ℝ} (h₁ : Measurable f₁) (h₂ : Measurable f₂)
    (h₃ : Measurable f₃) (h₄ : Measurable f₄) :
    Measurable fun a ↦ Papers.arxiv_2409_10226.stepDummyPair c (f₁ a) (f₂ a) (f₃ a) (f₄ a) := by
  unfold Papers.arxiv_2409_10226.stepDummyPair
  have hyRD : Measurable fun a ↦ f₂ a - 2 * c * f₄ a + c * f₁ a := by fun_prop
  have hyDR : Measurable fun a ↦ f₃ a + c * f₁ a := by fun_prop
  have hcond : MeasurableSet {a | 0 < (f₂ a - 2 * c * f₄ a + c * f₁ a) + (f₃ a + c * f₁ a)} :=
    (hyRD.add hyDR) isOpen_Ioi.measurableSet
  refine Measurable.ite hcond ?_ ?_ <;> fun_prop

private lemma stepDummyPair_eq_stepDual (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℝ)
    (s : V → ℝ) (st : DualState V) (j : V) :
    stepDummyPair c (s j) (st.zRegDum j) (st.zDumReg j) (xNext G c s st j) =
      ((stepDual G c s st).zRegDum j, (stepDual G c s st).zDumReg j) := by
  unfold stepDummyPair
  by_cases h : noExchangeCond G c s st j
  · have hle := (noExchangeCond_iff G c s st j).mp h
    rw [yRegDum_def, yDumReg_def] at hle
    have hnot : ¬(0 < (st.zRegDum j - 2 * c * xNext G c s st j + c * s j) +
        (st.zDumReg j + c * s j)) := not_lt.mpr hle
    simp only [hnot, ↓reduceIte, stepDual_zRegDum_of_noExchange G c s st h,
      stepDual_zDumReg_of_noExchange G c s st h]
    ext <;> dsimp only <;> ring
  · have hlt : 0 < (st.zRegDum j - 2 * c * xNext G c s st j + c * s j) +
        (st.zDumReg j + c * s j) := by
      have hnotle := mt (noExchangeCond_iff G c s st j).mpr h
      rw [yRegDum_def, yDumReg_def] at hnotle
      linarith
    simp only [hlt, ↓reduceIte, stepDual_zRegDum_of_not_noExchange G c s st h,
      stepDual_zDumReg_of_not_noExchange G c s st h]

/-- Extend edge-indexed initial dual variables `{e : V × V // G.Adj e.1 e.2} → ℝ` by `0` on
non-edges to obtain a full matrix `V → V → ℝ`. -/
def extendRegInit (G : SimpleGraph V) [DecidableRel G.Adj]
    (wReg₀ : {e : V × V // G.Adj e.1 e.2} → ℝ) (u v : V) : ℝ :=
  if h : G.Adj u v then wReg₀ ⟨(u, v), h⟩ else 0

end ObservationFactorization

section SelectCorrupt

variable {V : Type*}

/-- Select between corrupt-indexed and general node values via `isCorrupt j`. -/
def selectCorrupt (isCorrupt : V → Bool) (fCor : {j : V // isCorrupt j = true} → ℝ)
    (fHon : V → ℝ) (j : V) : ℝ :=
  if hj : isCorrupt j = true then fCor ⟨j, hj⟩ else fHon j

@[simp]
theorem selectCorrupt_of_true (isCorrupt : V → Bool) (fCor : {j : V // isCorrupt j = true} → ℝ)
    (fHon : V → ℝ) {j : V} (hj : isCorrupt j = true) :
    selectCorrupt isCorrupt fCor fHon j = fCor ⟨j, hj⟩ := by
  simp [selectCorrupt, hj]

@[simp]
theorem selectCorrupt_of_false (isCorrupt : V → Bool) (fCor : {j : V // isCorrupt j = true} → ℝ)
    (fHon : V → ℝ) {j : V} (hj : isCorrupt j = false) :
    selectCorrupt isCorrupt fCor fHon j = fHon j := by
  have hne : ¬ isCorrupt j = true := by simp [hj]
  simp [selectCorrupt, hne]

end SelectCorrupt

section DecoderDefinitions

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Step-0 decoder `(x^{(1)}, z_{\mathrm{dum,cor}}^{(0)})` from `w : SufficientStatistic`. -/
noncomputable def reconstructStep0 (G : SimpleGraph V) [DecidableRel G.Adj]
    (isCorrupt : V → Bool) (c : ℝ) (w : SufficientStatistic V G isCorrupt) :
    (V → ℝ) × ({j : V // isCorrupt j = true} → ℝ × ℝ) :=
  let z0 := extendRegInit G w.2.2.1
  let masked := selectCorrupt isCorrupt
    (fun j ↦ (w.2.1 j).1 + (1 / 2 : ℝ) * c * w.1 j)
    (fun j ↦ if hj : isCorrupt j = false then w.2.2.2 ⟨j, hj⟩ else 0)
  let x0 : V → ℝ := fun j ↦
    (-1 - ∑ k ∈ G.neighborFinset j, edgeSign j k * z0 j k + masked j) /
      (c * ((G.degree j : ℝ) + 1))
  (x0, w.2.1)

/-- Step-1 decoder `(x^{(2)}, z_{\mathrm{dum,cor}}^{(1)})` from `w`, `x^{(1)}`, and
`z_{\mathrm{dum,cor}}^{(0)}`. -/
noncomputable def reconstructStep1 (G : SimpleGraph V) [DecidableRel G.Adj]
    (isCorrupt : V → Bool) (c : ℝ) (w : SufficientStatistic V G isCorrupt)
    (x0 : V → ℝ) (corDum0 : {j : V // isCorrupt j = true} → ℝ × ℝ) :
    (V → ℝ) × ({j : V // isCorrupt j = true} → ℝ × ℝ) :=
  let z0 := extendRegInit G w.2.2.1
  let corDum1 : {j : V // isCorrupt j = true} → ℝ × ℝ := fun j ↦
    stepDummyPair c (w.1 j) (corDum0 j).1 (corDum0 j).2 (x0 j.1)
  let masked := selectCorrupt isCorrupt
    (fun j ↦ (corDum1 j).1 + (1 / 2 : ℝ) * c * w.1 j)
    (fun j ↦ c * x0 j)
  let x1 : V → ℝ := fun j ↦
    let zSum := ∑ k ∈ G.neighborFinset j,
      edgeSign j k *
        ((1 / 2 : ℝ) * z0 j k + (1 / 2 : ℝ) * (z0 k j + 2 * c * edgeSign k j * x0 k))
    (-1 - zSum + masked j) / (c * ((G.degree j : ℝ) + 1))
  (x1, corDum1)

/-- Inductive step decoder `(x^{(t+3)}, z_{\mathrm{dum,cor}}^{(t+2)})` from `w`, `x^{(t+1)}`,
`x^{(t+2)}`, and `z_{\mathrm{dum,cor}}^{(t+1)}`. -/
noncomputable def reconstructStepNext (G : SimpleGraph V) [DecidableRel G.Adj]
    (isCorrupt : V → Bool) (c : ℝ) (w : SufficientStatistic V G isCorrupt)
    (x_t x_t1 : V → ℝ) (corDum1 : {j : V // isCorrupt j = true} → ℝ × ℝ) :
    (V → ℝ) × ({j : V // isCorrupt j = true} → ℝ × ℝ) :=
  let corDum2 : {j : V // isCorrupt j = true} → ℝ × ℝ := fun j ↦
    stepDummyPair c (w.1 j) (corDum1 j).1 (corDum1 j).2 (x_t1 j.1)
  let dzDum := selectCorrupt isCorrupt
    (fun j ↦ (corDum2 j).1 - (corDum1 j).1)
    (fun j ↦ c * (x_t1 j - x_t j))
  let x2 : V → ℝ := fun j ↦
    x_t1 j +
      (c * ∑ k ∈ G.neighborFinset j,
          (x_t1 k - (1 / 2 : ℝ) * x_t k - (1 / 2 : ℝ) * x_t j) +
        dzDum j) / (c * ((G.degree j : ℝ) + 1))
  (x2, corDum2)

/-- Recursive decoder reconstructing `(x^{(1..t+1)}, {(z_{j|j'}^{(r)}, z_{j'|j}^{(r)})}_{r≤t})`
from `w : SufficientStatistic V G isCorrupt`. -/
noncomputable def reconstructTrajectory (G : SimpleGraph V) [DecidableRel G.Adj]
    (isCorrupt : V → Bool) (c : ℝ) (w : SufficientStatistic V G isCorrupt) :
    (t : ℕ) → (Fin (t + 1) → V → ℝ) × (Fin (t + 1) → {j : V // isCorrupt j = true} → ℝ × ℝ)
  | 0 =>
    let s0 := reconstructStep0 G isCorrupt c w
    (fun _ ↦ s0.1, fun _ ↦ s0.2)
  | t + 1 =>
    let prev := reconstructTrajectory G isCorrupt c w t
    let step :=
      match t, prev with
      | 0, prev => reconstructStep1 G isCorrupt c w (prev.1 0) (prev.2 0)
      | t' + 1, prev =>
        reconstructStepNext G isCorrupt c w
          (prev.1 (Fin.castSucc (Fin.last t'))) (prev.1 (Fin.last (t' + 1)))
          (prev.2 (Fin.last (t' + 1)))
    (Fin.snoc prev.1 step.1, Fin.snoc prev.2 step.2)

private lemma reconstructTrajectory_zero (G : SimpleGraph V) [DecidableRel G.Adj]
    (isCorrupt : V → Bool) (c : ℝ) (w : SufficientStatistic V G isCorrupt) :
    reconstructTrajectory G isCorrupt c w 0 =
      (fun _ ↦ (reconstructStep0 G isCorrupt c w).1,
       fun _ ↦ (reconstructStep0 G isCorrupt c w).2) := by
  rfl

private lemma reconstructTrajectory_one (G : SimpleGraph V) [DecidableRel G.Adj]
    (isCorrupt : V → Bool) (c : ℝ) (w : SufficientStatistic V G isCorrupt) :
    reconstructTrajectory G isCorrupt c w 1 =
      let prev := reconstructTrajectory G isCorrupt c w 0
      let step := reconstructStep1 G isCorrupt c w (prev.1 0) (prev.2 0)
      (Fin.snoc prev.1 step.1, Fin.snoc prev.2 step.2) := by
  rfl

private lemma reconstructTrajectory_add_two (G : SimpleGraph V) [DecidableRel G.Adj]
    (isCorrupt : V → Bool) (c : ℝ) (w : SufficientStatistic V G isCorrupt) (t' : ℕ) :
    reconstructTrajectory G isCorrupt c w (t' + 2) =
      let prev := reconstructTrajectory G isCorrupt c w (t' + 1)
      let step := reconstructStepNext G isCorrupt c w
        (prev.1 (Fin.castSucc (Fin.last t'))) (prev.1 (Fin.last (t' + 1)))
        (prev.2 (Fin.last (t' + 1)))
      (Fin.snoc prev.1 step.1, Fin.snoc prev.2 step.2) := by
  rfl

attribute [irreducible] reconstructTrajectory

/-- Recursive decoder reconstructing matrix-valued regular dual variables `z_{u|v}^{(r)}` for
`r ≤ t` from `z0 : V → V → ℝ` and the primal trajectory `xHist`. -/
noncomputable def reconstructRegDual (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℝ)
    (z0 : V → V → ℝ) :
    (t : ℕ) → (Fin (t + 1) → V → ℝ) → (Fin (t + 1) → V → V → ℝ)
  | 0, _ => fun _ ↦ z0
  | t + 1, xHist =>
    let prev := reconstructRegDual G c z0 t (fun r ↦ xHist (Fin.castSucc r))
    let next : V → V → ℝ := fun u v ↦
      if G.Adj u v then
        (1 / 2 : ℝ) * prev (Fin.last t) u v +
          (1 / 2 : ℝ) * (prev (Fin.last t) v u +
            2 * c * edgeSign v u * xHist ⟨t, Nat.lt_succ_of_lt (Nat.lt_succ_self t)⟩ v)
      else
        0
    Fin.snoc prev next

/-- Complete deterministic decoder mapping the sufficient statistic $\mathcal{W}$ to the adversary
observation $\mathcal{O}$. -/
noncomputable def reconstructObs (G : SimpleGraph V) [DecidableRel G.Adj]
    (isCorrupt : V → Bool) (c : ℝ) (tMax : ℕ) (w : SufficientStatistic V G isCorrupt) :
    AdversaryObs V G isCorrupt tMax :=
  let traj := reconstructTrajectory G isCorrupt c w tMax
  let regDual := reconstructRegDual G c (extendRegInit G w.2.2.1) tMax traj.1
  (w.1,
    fun p ↦ traj.1 p.1 p.2,
    w.2.2.1,
    fun p ↦
      (regDual p.1 p.2.1.1 p.2.2.1,
       regDual p.1 p.2.2.1 p.2.1.1),
    fun p ↦ traj.2 p.1 p.2)

private lemma Measurable.selectCorrupt {α W : Type*} [MeasurableSpace α]
    (isCorrupt : W → Bool) {fCor : α → {j : W // isCorrupt j = true} → ℝ}
    {fHon : α → W → ℝ} (hCor : Measurable fCor) (hHon : Measurable fHon) (j : W) :
    Measurable fun a ↦ Papers.arxiv_2409_10226.selectCorrupt isCorrupt (fCor a) (fHon a) j := by
  unfold Papers.arxiv_2409_10226.selectCorrupt
  by_cases hj : isCorrupt j = true
  · simp only [hj, ↓reduceDIte]
    exact (measurable_pi_apply ⟨j, hj⟩).comp hCor
  · simp only [hj]
    exact (measurable_pi_apply j).comp hHon

private lemma measurable_extendRegInit_aux {W : Type*} (G : SimpleGraph W) [DecidableRel G.Adj] :
    Measurable (extendRegInit G) := by
  refine measurable_pi_iff.mpr fun u ↦ measurable_pi_iff.mpr fun v ↦ ?_
  unfold extendRegInit
  by_cases h : G.Adj u v <;> simp only [h, ↓reduceDIte] <;> fun_prop

private lemma measurable_reconstructStep0_aux {W : Type*} [Fintype W] [LinearOrder W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (isCorrupt : W → Bool) (c : ℝ) :
    Measurable (reconstructStep0 G isCorrupt c) := by
  unfold reconstructStep0
  have hz0 : Measurable (fun w : SufficientStatistic W G isCorrupt ↦
      extendRegInit G w.2.2.1) :=
    (measurable_extendRegInit_aux G).comp (by fun_prop)
  have hCor : Measurable (fun w : SufficientStatistic W G isCorrupt ↦
      fun j : {j : W // isCorrupt j = true} ↦ (w.2.1 j).1 + (1 / 2 : ℝ) * c * w.1 j) := by
    refine measurable_pi_iff.mpr fun j ↦ ?_
    fun_prop
  have hHon : Measurable (fun w : SufficientStatistic W G isCorrupt ↦
      fun j : W ↦ if hj : isCorrupt j = false then w.2.2.2 ⟨j, hj⟩ else 0) := by
    refine measurable_pi_iff.mpr fun j ↦ ?_
    by_cases hj : isCorrupt j = false <;> simp only [hj, ↓reduceDIte] <;> fun_prop
  refine Measurable.prodMk (measurable_pi_iff.mpr fun j ↦ ?_) (by fun_prop)
  have hm := Measurable.selectCorrupt isCorrupt hCor hHon j
  fun_prop

private lemma measurable_reconstructStep1_aux {W : Type*} [Fintype W] [LinearOrder W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (isCorrupt : W → Bool) (c : ℝ) :
    Measurable (fun q : SufficientStatistic W G isCorrupt × (W → ℝ) ×
        ({j : W // isCorrupt j = true} → ℝ × ℝ) ↦
      reconstructStep1 G isCorrupt c q.1 q.2.1 q.2.2) := by
  dsimp only [reconstructStep1]
  have hz0 : Measurable (fun q : SufficientStatistic W G isCorrupt × (W → ℝ) ×
      ({j : W // isCorrupt j = true} → ℝ × ℝ) ↦ extendRegInit G q.1.2.2.1) :=
    (measurable_extendRegInit_aux G).comp (by fun_prop)
  have hcor1 : Measurable (fun q : SufficientStatistic W G isCorrupt × (W → ℝ) ×
      ({j : W // isCorrupt j = true} → ℝ × ℝ) ↦
      fun j : {j : W // isCorrupt j = true} ↦
        stepDummyPair c (q.1.1 j) (q.2.2 j).1 (q.2.2 j).2 (q.2.1 j.1)) :=
    measurable_pi_iff.mpr fun j ↦
      Measurable.stepDummyPair c (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  have hCor : Measurable (fun q : SufficientStatistic W G isCorrupt × (W → ℝ) ×
      ({j : W // isCorrupt j = true} → ℝ × ℝ) ↦
      fun j : {j : W // isCorrupt j = true} ↦
        (stepDummyPair c (q.1.1 j) (q.2.2 j).1 (q.2.2 j).2 (q.2.1 j.1)).1 +
          (1 / 2 : ℝ) * c * q.1.1 j) := by
    refine measurable_pi_iff.mpr fun j ↦ ?_
    have hd := ((measurable_pi_apply j).comp hcor1).fst
    fun_prop
  have hHon : Measurable (fun q : SufficientStatistic W G isCorrupt × (W → ℝ) ×
      ({j : W // isCorrupt j = true} → ℝ × ℝ) ↦ fun j : W ↦ c * q.2.1 j) := by
    refine measurable_pi_iff.mpr fun j ↦ ?_
    fun_prop
  refine Measurable.prodMk (measurable_pi_iff.mpr fun j ↦ ?_) hcor1
  have hm := Measurable.selectCorrupt isCorrupt hCor hHon j
  fun_prop

private lemma measurable_reconstructStepNext_aux {W : Type*} [Fintype W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (isCorrupt : W → Bool) (c : ℝ) :
    Measurable (fun q : SufficientStatistic W G isCorrupt × (W → ℝ) × (W → ℝ) ×
        ({j : W // isCorrupt j = true} → ℝ × ℝ) ↦
      reconstructStepNext G isCorrupt c q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  dsimp only [reconstructStepNext]
  have hcor2 : Measurable (fun q : SufficientStatistic W G isCorrupt × (W → ℝ) × (W → ℝ) ×
      ({j : W // isCorrupt j = true} → ℝ × ℝ) ↦
      fun j : {j : W // isCorrupt j = true} ↦
        stepDummyPair c (q.1.1 j) (q.2.2.2 j).1 (q.2.2.2 j).2 (q.2.2.1 j.1)) :=
    measurable_pi_iff.mpr fun j ↦
      Measurable.stepDummyPair c (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  have hCor : Measurable (fun q : SufficientStatistic W G isCorrupt × (W → ℝ) × (W → ℝ) ×
      ({j : W // isCorrupt j = true} → ℝ × ℝ) ↦
      fun j : {j : W // isCorrupt j = true} ↦
        (stepDummyPair c (q.1.1 j) (q.2.2.2 j).1 (q.2.2.2 j).2 (q.2.2.1 j.1)).1 -
          (q.2.2.2 j).1) := by
    refine measurable_pi_iff.mpr fun j ↦ ?_
    have hd := ((measurable_pi_apply j).comp hcor2).fst
    fun_prop
  have hHon : Measurable (fun q : SufficientStatistic W G isCorrupt × (W → ℝ) × (W → ℝ) ×
      ({j : W // isCorrupt j = true} → ℝ × ℝ) ↦
      fun j : W ↦ c * (q.2.2.1 j - q.2.1 j)) := by
    refine measurable_pi_iff.mpr fun j ↦ ?_
    fun_prop
  refine Measurable.prodMk (measurable_pi_iff.mpr fun j ↦ ?_) hcor2
  have hm := Measurable.selectCorrupt isCorrupt hCor hHon j
  fun_prop

attribute [irreducible] reconstructStep0 reconstructStep1 reconstructStepNext

private lemma Measurable.finSnoc {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {n : ℕ} {f : α → Fin n → β} {g : α → β} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun a ↦ @Fin.snoc n (fun _ ↦ β) (f a) (g a)) := by
  refine measurable_pi_iff.mpr fun r ↦ ?_
  refine Fin.lastCases ?_ ?_ r
  · simp only [Fin.snoc_last]
    exact hg
  · intro i
    simp only [Fin.snoc_castSucc]
    exact (measurable_pi_apply i).comp hf

private lemma measurable_reconstructTrajectory (G : SimpleGraph V) [DecidableRel G.Adj]
    (isCorrupt : V → Bool) (c : ℝ) (t : ℕ) :
    Measurable (fun w : SufficientStatistic V G isCorrupt ↦
      reconstructTrajectory G isCorrupt c w t) := by
  induction t with
  | zero =>
    simp_rw [reconstructTrajectory_zero]
    have hs0 := measurable_reconstructStep0_aux G isCorrupt c
    exact Measurable.prodMk (measurable_pi_iff.mpr fun _ ↦ hs0.fst)
      (measurable_pi_iff.mpr fun _ ↦ hs0.snd)
  | succ t ih =>
    cases t with
    | zero =>
      rw [zero_add]
      simp_rw [reconstructTrajectory_one]
      have hx0 : Measurable (fun w : SufficientStatistic V G isCorrupt ↦
          (reconstructTrajectory G isCorrupt c w 0).1 0) :=
        (measurable_pi_apply 0).comp ih.fst
      have hd0 : Measurable (fun w : SufficientStatistic V G isCorrupt ↦
          (reconstructTrajectory G isCorrupt c w 0).2 0) :=
        (measurable_pi_apply 0).comp ih.snd
      let fStep : SufficientStatistic V G isCorrupt →
          (V → ℝ) × ({j : V // isCorrupt j = true} → ℝ × ℝ) := fun w ↦
        reconstructStep1 G isCorrupt c w
          ((reconstructTrajectory G isCorrupt c w 0).1 0)
          ((reconstructTrajectory G isCorrupt c w 0).2 0)
      have hstep : Measurable fStep :=
        (measurable_reconstructStep1_aux G isCorrupt c).comp
          (measurable_id.prodMk (hx0.prodMk hd0))
      exact (Measurable.finSnoc ih.fst hstep.fst).prodMk (Measurable.finSnoc ih.snd hstep.snd)
    | succ t' =>
      simp_rw [reconstructTrajectory_add_two]
      have hstepAux :=
        (measurable_reconstructStepNext_aux G isCorrupt c).comp
          ((measurable_fst
              (α := SufficientStatistic V G isCorrupt)
              (β := (Fin (t' + 2) → V → ℝ) ×
                (Fin (t' + 2) → {j : V // isCorrupt j = true} → ℝ × ℝ))).prodMk
            (((measurable_pi_apply (Fin.castSucc (Fin.last t'))).comp measurable_snd.fst).prodMk
              (((measurable_pi_apply (Fin.last (t' + 1))).comp measurable_snd.fst).prodMk
                ((measurable_pi_apply (Fin.last (t' + 1))).comp measurable_snd.snd))))
      have hstep := hstepAux.comp (measurable_id.prodMk ih)
      exact (Measurable.finSnoc ih.fst hstep.fst).prodMk (Measurable.finSnoc ih.snd hstep.snd)

private lemma measurable_reconstructRegDual_aux {W : Type*} [LinearOrder W] (G : SimpleGraph W)
    [DecidableRel G.Adj] (c : ℝ) (t : ℕ) :
    Measurable (fun q : (W → W → ℝ) × (Fin (t + 1) → W → ℝ) ↦
      reconstructRegDual G c q.1 t q.2) := by
  induction t with
  | zero =>
    simp only [reconstructRegDual]
    fun_prop
  | succ t ih =>
    simp only [reconstructRegDual]
    have hih : Measurable fun q : (W → W → ℝ) × (Fin (t + 2) → W → ℝ) ↦
        reconstructRegDual G c q.1 t (fun r ↦ q.2 (Fin.castSucc r)) :=
      ih.comp (measurable_fst.prodMk
        (measurable_pi_iff.mpr fun r ↦ (measurable_pi_apply (Fin.castSucc r)).comp measurable_snd))
    refine measurable_pi_iff.mpr fun r ↦ ?_
    refine Fin.lastCases ?_ ?_ r
    · simp only [Fin.snoc_last]
      refine measurable_pi_iff.mpr fun u ↦ measurable_pi_iff.mpr fun v ↦ ?_
      have h1 : Measurable fun q : (W → W → ℝ) × (Fin (t + 2) → W → ℝ) ↦
          reconstructRegDual G c q.1 t (fun r ↦ q.2 (Fin.castSucc r)) (Fin.last t) u v :=
        (measurable_pi_apply v).comp ((measurable_pi_apply u).comp
          ((measurable_pi_apply (Fin.last t)).comp hih))
      have h2 : Measurable fun q : (W → W → ℝ) × (Fin (t + 2) → W → ℝ) ↦
          reconstructRegDual G c q.1 t (fun r ↦ q.2 (Fin.castSucc r)) (Fin.last t) v u :=
        (measurable_pi_apply u).comp ((measurable_pi_apply v).comp
          ((measurable_pi_apply (Fin.last t)).comp hih))
      by_cases hadj : G.Adj u v <;> simp only [hadj, ↓reduceIte] <;> fun_prop
    · intro i
      simp only [Fin.snoc_castSucc]
      exact (measurable_pi_apply i).comp hih

/-- Measurability of the deterministic decoder `reconstructObs`. -/
theorem measurable_reconstructObs (G : SimpleGraph V) [DecidableRel G.Adj]
    (isCorrupt : V → Bool) (c : ℝ) (tMax : ℕ) :
    Measurable (reconstructObs G isCorrupt c tMax) := by
  unfold reconstructObs
  have htraj := measurable_reconstructTrajectory G isCorrupt c tMax
  have hz0 : Measurable (fun w : SufficientStatistic V G isCorrupt ↦
      extendRegInit G w.2.2.1) :=
    (measurable_extendRegInit_aux G).comp (by fun_prop)
  have hreg : Measurable (fun w : SufficientStatistic V G isCorrupt ↦
      reconstructRegDual G c (extendRegInit G w.2.2.1) tMax
        (reconstructTrajectory G isCorrupt c w tMax).1) :=
    (measurable_reconstructRegDual_aux G c tMax).comp (hz0.prodMk htraj.fst)
  refine Measurable.prodMk (by fun_prop)
    (Measurable.prodMk (measurable_pi_iff.mpr fun p ↦
        (measurable_pi_apply p.2).comp ((measurable_pi_apply p.1).comp htraj.fst))
      (Measurable.prodMk (by fun_prop)
        (Measurable.prodMk
          (measurable_pi_iff.mpr fun p ↦
            ((measurable_pi_apply p.2.2.1).comp
              ((measurable_pi_apply p.2.1.1).comp ((measurable_pi_apply p.1).comp hreg))).prodMk
            ((measurable_pi_apply p.2.1.1).comp
              ((measurable_pi_apply p.2.2.1).comp ((measurable_pi_apply p.1).comp hreg))))
          (measurable_pi_iff.mpr fun p ↦
            (measurable_pi_apply p.2).comp ((measurable_pi_apply p.1).comp htraj.snd)))))

attribute [local semireducible] reconstructStep0 reconstructStep1 reconstructStepNext

private lemma primalIter_one (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℝ) (s : V → ℝ)
    (st₀ : DualState V) :
    primalIter G c s st₀ 1 = xNext G c s (stepDual G c s st₀) := by
  rw [← zero_add 1, primalIter_def, dualIter_succ, dualIter_zero]

private lemma reconstructTrajectory_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (isCorrupt : V → Bool) {c : ℝ} (hc : c ≠ 0) (s : V → ℝ) (st₀ : DualState V)
    (t : ℕ) (hhonest : ∀ j : V, isCorrupt j = false → ∀ r ≤ t,
      noExchangeCond G c s (dualIter G c s st₀ r) j) :
    reconstructTrajectory G isCorrupt c (sufficientStatistic G isCorrupt c s st₀) t =
      (fun r : Fin (t + 1) ↦ primalIter G c s st₀ r.1,
       fun (r : Fin (t + 1)) (j : {j : V // isCorrupt j = true}) ↦
         ((dualIter G c s st₀ r.1).zRegDum j.1, (dualIter G c s st₀ r.1).zDumReg j.1)) := by
  induction t with
  | zero =>
    rw [reconstructTrajectory_zero]
    dsimp only [reconstructStep0, sufficientStatistic]
    refine Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ funext fun j ↦ ?_)
    · fin_cases r
      ext j
      dsimp only
      rw [primalIter_def, dualIter_zero, xNext_def]
      have hzsum :
          ∑ k ∈ G.neighborFinset j,
            edgeSign j k * extendRegInit G (fun e ↦ st₀.zReg e.1.1 e.1.2) j k =
            ∑ k ∈ G.neighborFinset j, edgeSign j k * st₀.zReg j k := by
        refine sum_congr rfl fun k hk ↦ ?_
        have hadj : G.Adj j k := (G.mem_neighborFinset j k).mp hk
        simp [extendRegInit, hadj]
      rw [hzsum]
      by_cases hj : isCorrupt j = true
      · simp [hj]
      · have hfalse : isCorrupt j = false := Bool.eq_false_iff.mpr hj
        simp [hfalse]
    · fin_cases r
      dsimp only
      rw [dualIter_zero]
  | succ t ih =>
    have ih' := ih (fun j hj r hr ↦ hhonest j hj r (hr.trans (Nat.le_succ t)))
    cases t with
    | zero =>
      rw [zero_add, reconstructTrajectory_one]
      dsimp only
      rw [ih']
      have hd1 : dualIter G c s st₀ 1 = stepDual G c s st₀ := by
        rw [← zero_add 1, dualIter_succ, dualIter_zero]
      have hcor1 :
          (reconstructStep1 G isCorrupt c (sufficientStatistic G isCorrupt c s st₀)
            (primalIter G c s st₀ 0)
            (fun j : {j : V // isCorrupt j = true} ↦
              ((dualIter G c s st₀ 0).zRegDum j.1, (dualIter G c s st₀ 0).zDumReg j.1))).2 =
          fun j : {j : V // isCorrupt j = true} ↦
            ((dualIter G c s st₀ 1).zRegDum j.1, (dualIter G c s st₀ 1).zDumReg j.1) := by
        ext j <;>
          simp only [reconstructStep1, sufficientStatistic, primalIter_def,
            hd1, dualIter_zero, stepDummyPair_eq_stepDual]
      refine Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ funext fun j ↦ ?_)
      · refine Fin.lastCases ?_ ?_ r
        · simp only [Fin.snoc_last, Fin.val_last]
          ext j
          dsimp only [reconstructStep1]
          rw [primalIter_one, primalIter_def, Fin.val_zero, dualIter_zero,
            xNext_def]
          have hzsum :
              (∑ k ∈ G.neighborFinset j, edgeSign j k *
                ((1 / 2 : ℝ) * extendRegInit G (sufficientStatistic G isCorrupt c s st₀).2.2.1 j k +
                  (1 / 2 : ℝ) *
                    (extendRegInit G (sufficientStatistic G isCorrupt c s st₀).2.2.1 k j +
                      2 * c * edgeSign k j * xNext G c s st₀ k))) =
              ∑ k ∈ G.neighborFinset j,
                edgeSign j k * (stepDual G c s st₀).zReg j k := by
            refine sum_congr rfl fun k hk ↦ ?_
            have hadj : G.Adj j k := (G.mem_neighborFinset j k).mp hk
            simp [extendRegInit, hadj, hadj.symm, sufficientStatistic, stepDual_zReg]
          rw [hzsum]
          by_cases hj : isCorrupt j = true
          · simp only [selectCorrupt_of_true isCorrupt _ _ hj, stepDummyPair_eq_stepDual,
              sufficientStatistic]
          · have hfalse : isCorrupt j = false := Bool.eq_false_iff.mpr hj
            have hnex : noExchangeCond G c s st₀ j := by
              simpa [dualIter_zero] using hhonest j hfalse 0 (Nat.zero_le 1)
            simp only [selectCorrupt_of_false isCorrupt _ _ hfalse,
              stepDual_zRegDum_of_noExchange G c s _ hnex]
            congr 1
            ring
        · intro i
          fin_cases i
          simp
      · refine Fin.lastCases ?_ ?_ r
        · simp only [Fin.snoc_last, Fin.val_last]
          exact congr_fun hcor1 j
        · intro i
          fin_cases i
          simp
    | succ t' =>
      rw [reconstructTrajectory_add_two]
      dsimp only
      rw [ih']
      have hcor2 :
          (reconstructStepNext G isCorrupt c (sufficientStatistic G isCorrupt c s st₀)
            (primalIter G c s st₀ t') (primalIter G c s st₀ (t' + 1))
            (fun j : {j : V // isCorrupt j = true} ↦
              ((dualIter G c s st₀ (t' + 1)).zRegDum j.1,
               (dualIter G c s st₀ (t' + 1)).zDumReg j.1))).2 =
          fun j : {j : V // isCorrupt j = true} ↦
            ((dualIter G c s st₀ (t' + 2)).zRegDum j.1,
             (dualIter G c s st₀ (t' + 2)).zDumReg j.1) := by
        ext j <;>
          simp only [reconstructStepNext, sufficientStatistic, primalIter_def, dualIter_succ,
            stepDummyPair_eq_stepDual]
      refine Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ funext fun j ↦ ?_)
      · refine Fin.lastCases ?_ ?_ r
        · simp only [Fin.snoc_last, Fin.val_last, Fin.val_castSucc]
          dsimp only [reconstructStepNext]
          ext j
          rw [primalIter_add_two_eq G hc s st₀ t']
          congr 2
          by_cases hj : isCorrupt j = true
          · simp only [selectCorrupt_of_true isCorrupt _ _ hj, stepDummyPair_eq_stepDual,
              primalIter_def, dualIter_succ, sufficientStatistic]
          · have hfalse : isCorrupt j = false := Bool.eq_false_iff.mpr hj
            have hnex0 := hhonest j hfalse t' (by omega)
            have hnex1 := hhonest j hfalse (t' + 1) (by omega)
            have hzd1 : (dualIter G c s st₀ (t' + 1)).zRegDum j =
                c * primalIter G c s st₀ t' j - (1 / 2 : ℝ) * c * s j := by
              rw [dualIter_succ, stepDual_zRegDum_of_noExchange G c s _ hnex0, primalIter_def]
            have hzd2 : (dualIter G c s st₀ (t' + 2)).zRegDum j =
                c * primalIter G c s st₀ (t' + 1) j - (1 / 2 : ℝ) * c * s j := by
              rw [dualIter_succ, stepDual_zRegDum_of_noExchange G c s _ hnex1, primalIter_def]
            simp only [selectCorrupt_of_false isCorrupt _ _ hfalse, hzd1, hzd2]
            ring
        · intro i
          simp
      · refine Fin.lastCases ?_ ?_ r
        · simp only [Fin.snoc_last, Fin.val_last]
          exact congr_fun hcor2 j
        · intro i
          simp

private lemma reconstructRegDual_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (isCorrupt : V → Bool) (c : ℝ) (s : V → ℝ) (st₀ : DualState V) (t : ℕ) :
    reconstructRegDual G c (extendRegInit G (sufficientStatistic G isCorrupt c s st₀).2.2.1) t
      (fun r : Fin (t + 1) ↦ primalIter G c s st₀ r.1) =
      fun (r : Fin (t + 1)) (u v : V) ↦
        if G.Adj u v then (dualIter G c s st₀ r.1).zReg u v else 0 := by
  induction t with
  | zero =>
    ext r u v
    fin_cases r
    simp [reconstructRegDual, extendRegInit, sufficientStatistic]
  | succ t ih =>
    simp only [reconstructRegDual, Fin.val_castSucc, ih]
    ext r u v
    refine Fin.lastCases ?_ ?_ r
    · simp only [Fin.snoc_last, Fin.val_last]
      by_cases hadj : G.Adj u v
      · simp [hadj, hadj.symm, dualIter_succ, stepDual_zReg, primalIter_def]
      · simp [hadj]
    · intro i
      simp

/-- **Trajectory factorization theorem (`pf.thm1` steps `(a)`–`(d)`)**: if `c ≠ 0` and the
privacy no-exchange condition (`\eqref{eq:cond}`) holds at every honest node (`isCorrupt j = false`)
for all iterations `t ≤ tMax`, then the entire adversary observation $\mathcal{O}$ equals
`reconstructObs G isCorrupt c tMax (sufficientStatistic G isCorrupt c s st₀)`. -/
theorem reconstructObs_eq_adversaryObs (G : SimpleGraph V) [DecidableRel G.Adj]
    (isCorrupt : V → Bool) {c : ℝ} (hc : c ≠ 0) (tMax : ℕ) (s : V → ℝ) (st₀ : DualState V)
    (hhonest : ∀ j : V, isCorrupt j = false → ∀ t ≤ tMax,
      noExchangeCond G c s (dualIter G c s st₀ t) j) :
    reconstructObs G isCorrupt c tMax (sufficientStatistic G isCorrupt c s st₀) =
      adversaryObs G isCorrupt c tMax s st₀ := by
  have htraj := reconstructTrajectory_eq G isCorrupt hc s st₀ tMax hhonest
  have hreg := reconstructRegDual_eq G isCorrupt c s st₀ tMax
  dsimp only [reconstructObs, adversaryObs]
  rw [htraj, hreg]
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl)))
  ext p <;> [simp [p.2.2.2]; simp [p.2.2.2.symm]]

/-- Deterministic decoder extracting an honest node's initial masked secret
$z_{i|i'}^{(0)} + \frac{1}{2} c s_i$ from the adversary observation $\mathcal{O}$ using $x_i^{(1)}$
and $\{z_{i|k}^{(0)}\}_{k \in \mathcal{N}_i}$ (`\eqref{eq:x_up}` at $t = 0$). -/
noncomputable def extractMaskedSecret (G : SimpleGraph V) [DecidableRel G.Adj]
    (isCorrupt : V → Bool) (c : ℝ) (tMax : ℕ) (i : V)
    (obs : AdversaryObs V G isCorrupt tMax) : ℝ :=
  c * ((G.degree i : ℝ) + 1) * obs.2.1 (0, i) + 1 +
    ∑ k ∈ G.neighborFinset i, edgeSign i k * extendRegInit G obs.2.2.1 i k

/-- Measurability of `extractMaskedSecret`. -/
theorem measurable_extractMaskedSecret (G : SimpleGraph V) [DecidableRel G.Adj]
    (isCorrupt : V → Bool) (c : ℝ) (tMax : ℕ) (i : V) :
    Measurable (extractMaskedSecret G isCorrupt c tMax i) := by
  unfold extractMaskedSecret
  have hz0 : Measurable (fun obs : AdversaryObs V G isCorrupt tMax ↦
      extendRegInit G obs.2.2.1) :=
    (measurable_extendRegInit_aux G).comp (by fun_prop)
  fun_prop

/-- Exact recovery of $z_{i|i'}^{(0)} + \frac{1}{2} c s_i$ from `adversaryObs` when `c ≠ 0`. -/
theorem extractMaskedSecret_eq (G : SimpleGraph V) [DecidableRel G.Adj] (isCorrupt : V → Bool)
    {c : ℝ} (hc : c ≠ 0) (tMax : ℕ) (i : V) (s : V → ℝ) (st₀ : DualState V) :
    extractMaskedSecret G isCorrupt c tMax i (adversaryObs G isCorrupt c tMax s st₀) =
      st₀.zRegDum i + (1 / 2 : ℝ) * c * s i := by
  have hdeg : (G.degree i : ℝ) + 1 ≠ 0 := by positivity
  have hden : c * ((G.degree i : ℝ) + 1) ≠ 0 := mul_ne_zero hc hdeg
  dsimp only [extractMaskedSecret, adversaryObs]
  rw [Fin.val_zero, primalIter_def, dualIter_zero, xNext_def, mul_div_cancel₀ _ hden]
  have hzsum :
      ∑ k ∈ G.neighborFinset i, edgeSign i k * extendRegInit G (fun e ↦ st₀.zReg e.1.1 e.1.2) i k =
        ∑ k ∈ G.neighborFinset i, edgeSign i k * st₀.zReg i k := by
    refine sum_congr rfl fun k hk ↦ ?_
    have hadj : G.Adj i k := (G.mem_neighborFinset i k).mp hk
    simp [extendRegInit, hadj]
  rw [hzsum]
  ring

end DecoderDefinitions

end Papers.arxiv_2409_10226
