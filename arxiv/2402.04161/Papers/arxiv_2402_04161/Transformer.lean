module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashok Vardhan Makkuva, Marco Bondaschi,
   Adway Girish, Alliot Nagle, Martin Jaggi, Hyeji Kim, Michael Gastpar, "Attention with Markov:
   A Framework for Principled Analysis of Transformers via Markov Chains", arXiv:2402.04161
   (v2), https://arxiv.org/abs/2402.04161. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import Papers.arxiv_2402_04161.MarkovChain
public import Papers.arxiv_2402_04161.Weights
import Mathlib.Tactic

/-!
# Single-Layer Transformer Architecture and Population Cross-Entropy Loss

This module formalizes the single-layer transformer forward operations (uni-embedding, single-head
causal softmax attention via `Finset.softmax`, coordinatewise ReLU feed-forward block, linear
readout, and sigmoid prediction), zero-weight and causal-masking invariance lemmas, the population
cross-entropy loss (`untiedLoss`, `tiedLoss`), and the explicit low-rank logit formula of
Appendix C.

## Main declarations

* `Papers.arxiv_2402_04161.fullEmbed`, `Papers.arxiv_2402_04161.uniEmbed`,
  `Papers.arxiv_2402_04161.embedVec`, `Papers.arxiv_2402_04161.queryVec`,
  `Papers.arxiv_2402_04161.keyVec`, `Papers.arxiv_2402_04161.valueVec`,
  `Papers.arxiv_2402_04161.attScore`, `Papers.arxiv_2402_04161.attWeight`,
  `Papers.arxiv_2402_04161.attnOut`, `Papers.arxiv_2402_04161.reluVec`,
  `Papers.arxiv_2402_04161.ffOut`, `Papers.arxiv_2402_04161.logit`,
  `Papers.arxiv_2402_04161.predProb`: Single-layer transformer operations, causal attention
  weights, zero-weight simplifications, and causal masking invariance.
* `Papers.arxiv_2402_04161.tiedEmbedVec`, `Papers.arxiv_2402_04161.tiedAttnOut`,
  `Papers.arxiv_2402_04161.tiedFfOut`, `Papers.arxiv_2402_04161.tiedLogit`,
  `Papers.arxiv_2402_04161.tiedPredProb`: Weight-tied forward operations via
  `TiedWeights.toUntied`.
* `Papers.arxiv_2402_04161.untiedLoss`, `Papers.arxiv_2402_04161.tiedLoss`: Population
  next-token prediction cross-entropy loss under `seqProb`.
* `Papers.arxiv_2402_04161.tiedLogit_eq_lowRank_of_W_O_zero`: Low-rank logit formula of
  Appendix C (`appendix.tex:121-238`).

## Source correspondence

* Section 2.1 (`background.tex:6-26`, `figures/transformer_model.tex`): Single-layer transformer
  architecture and population cross-entropy loss.
* Section 3 (`framework.tex:18-41`): Uni-embedding simplification, weight-tied and untied spaces.
* Appendix A (`appendix.tex:17-44`): Attention, feed-forward, linear, and prediction layers.
* Appendix C (`appendix.tex:121-238`): Low-rank formula for $p + q < 1$.

## Formalization Notes

In Appendix C (`appendix.tex:172-185`), the intermediate hidden activations $\mathbf{r}$ omit the
factor $w_1 d$ when writing $e + p$ and $-p$, although the subsequent lines
(`appendix.tex:187-208`) and `\label{eq:logit3}` include it correctly as $w_1^2 d$ (and require
$w_1 \ge 0$, satisfied by the empirical value $w_1 = 0.3264$); see `appendixC_relu_exact` and
`appendixC_relu_missing_factor_counterexample`.
-/

public section

namespace Papers.arxiv_2402_04161

open Real BigOperators InnerProductSpace
open scoped Matrix

/-! ### 1. Single-Layer Transformer Operations -/

variable {N d m r : ℕ}

/-- Full binary token and positional embedding
$\mathbf{x}_n = x_n \mathbf{e}_1 + (1 - x_n)\mathbf{e}_0 + \tilde{\mathbf{p}}_n \in \mathbb{R}^d$.
-/
noncomputable def fullEmbed
    (e₁ e₀ : EuclideanSpace ℝ (Fin d)) (pTilde : Fin N → EuclideanSpace ℝ (Fin d))
    (x : Fin N → Fin 2) (n : Fin N) : EuclideanSpace ℝ (Fin d) :=
  bitVal (x n) • e₁ + (1 - bitVal (x n)) • e₀ + pTilde n

/-- Unfolding lemma for `fullEmbed`. -/
theorem fullEmbed_def
    (e₁ e₀ : EuclideanSpace ℝ (Fin d)) (pTilde : Fin N → EuclideanSpace ℝ (Fin d))
    (x : Fin N → Fin 2) (n : Fin N) :
    fullEmbed e₁ e₀ pTilde x n = bitVal (x n) • e₁ + (1 - bitVal (x n)) • e₀ + pTilde n := by
  rfl

/-- Simplified uni-embedding $\mathbf{x}_n = x_n \mathbf{e} + \mathbf{p}_n \in \mathbb{R}^d$. -/
noncomputable def uniEmbed
    (e : EuclideanSpace ℝ (Fin d)) (p : Fin N → EuclideanSpace ℝ (Fin d))
    (x : Fin N → Fin 2) (n : Fin N) : EuclideanSpace ℝ (Fin d) :=
  bitVal (x n) • e + p n

/-- Unfolding lemma for `uniEmbed`. -/
theorem uniEmbed_def
    (e : EuclideanSpace ℝ (Fin d)) (p : Fin N → EuclideanSpace ℝ (Fin d))
    (x : Fin N → Fin 2) (n : Fin N) :
    uniEmbed e p x n = bitVal (x n) • e + p n := by
  rfl

/-- Equivalence between `fullEmbed` and `uniEmbed` under
$\mathbf{e} = \mathbf{e}_1 - \mathbf{e}_0$ and
$\mathbf{p}_n = \mathbf{e}_0 + \tilde{\mathbf{p}}_n$. -/
theorem fullEmbed_eq_uniEmbed
    (e₁ e₀ e : EuclideanSpace ℝ (Fin d)) (pTilde p : Fin N → EuclideanSpace ℝ (Fin d))
    (he : e = e₁ - e₀) (hp : ∀ n, p n = e₀ + pTilde n) (x : Fin N → Fin 2) (n : Fin N) :
    fullEmbed e₁ e₀ pTilde x n = uniEmbed e p x n := by
  rw [fullEmbed_def, uniEmbed_def, he, hp n, smul_sub, sub_smul, one_smul]
  abel

/-- Embedding layer output $\mathbf{x}_n = x_n \mathbf{e} + \mathbf{p}_n \in \mathbb{R}^d$. -/
noncomputable def embedVec (θ : UntiedWeights N d m r) (x : Fin N → Fin 2) (n : Fin N) :
    EuclideanSpace ℝ (Fin d) :=
  uniEmbed θ.e θ.p x n

/-- Query vector $\mathbf{q}_n = \mathbf{W}_Q \mathbf{x}_n \in \mathbb{R}^m$. -/
noncomputable def queryVec (θ : UntiedWeights N d m r) (x : Fin N → Fin 2) (n : Fin N) :
    EuclideanSpace ℝ (Fin m) :=
  θ.W_Q.toEuclideanLin (embedVec θ x n)

/-- Key vector $\mathbf{k}_i = \mathbf{W}_K \mathbf{x}_i \in \mathbb{R}^m$. -/
noncomputable def keyVec (θ : UntiedWeights N d m r) (x : Fin N → Fin 2) (i : Fin N) :
    EuclideanSpace ℝ (Fin m) :=
  θ.W_K.toEuclideanLin (embedVec θ x i)

/-- Value vector $\mathbf{v}_i = \mathbf{W}_V \mathbf{x}_i \in \mathbb{R}^m$. -/
noncomputable def valueVec (θ : UntiedWeights N d m r) (x : Fin N → Fin 2) (i : Fin N) :
    EuclideanSpace ℝ (Fin m) :=
  θ.W_V.toEuclideanLin (embedVec θ x i)

/-- Scaled dot-product attention score $\langle \mathbf{q}_n, \mathbf{k}_i \rangle / \sqrt{d}$. -/
noncomputable def attScore (θ : UntiedWeights N d m r) (x : Fin N → Fin 2) (n i : Fin N) : ℝ :=
  ⟪queryVec θ x n, keyVec θ x i⟫_ℝ / Real.sqrt (d : ℝ)

/-- Causal softmax attention weight $\mathrm{att}_{n, i}$ using canonical `Finset.softmax` over
$\{i : \mathrm{Fin}\, N \mid i \le n\}$. -/
noncomputable def attWeight (θ : UntiedWeights N d m r) (x : Fin N → Fin 2) (n i : Fin N) : ℝ :=
  if i ≤ n then (Finset.Iic n).softmax (attScore θ x n) i else 0

/-- Single-head causal self-attention layer output
$\mathbf{y}_n = \mathbf{x}_n + \mathbf{W}_O \sum_{i \le n} \mathrm{att}_{n, i} \mathbf{W}_V
\mathbf{x}_i \in \mathbb{R}^d$. -/
noncomputable def attnOut (θ : UntiedWeights N d m r) (x : Fin N → Fin 2) (n : Fin N) :
    EuclideanSpace ℝ (Fin d) :=
  embedVec θ x n +
    θ.W_O.toEuclideanLin (∑ i ∈ Finset.Iic n, attWeight θ x n i • valueVec θ x i)

/-- Coordinatewise ReLU activation on `EuclideanSpace ℝ (Fin r)`. -/
noncomputable def reluVec (v : EuclideanSpace ℝ (Fin r)) : EuclideanSpace ℝ (Fin r) :=
  WithLp.toLp 2 (fun j ↦ relu (v j))

@[simp] theorem reluVec_apply (v : EuclideanSpace ℝ (Fin r)) (j : Fin r) :
    reluVec v j = relu (v j) := by rfl

/-- Token-wise feed-forward layer output
$\mathbf{z}_n = \mathbf{y}_n + \mathbf{W}_2 \mathrm{ReLU}(\mathbf{W}_1 \mathbf{y}_n)
\in \mathbb{R}^d$. -/
noncomputable def ffOut (θ : UntiedWeights N d m r) (x : Fin N → Fin 2) (n : Fin N) :
    EuclideanSpace ℝ (Fin d) :=
  attnOut θ x n + θ.W_2.toEuclideanLin (reluVec (θ.W_1.toEuclideanLin (attnOut θ x n)))

/-- Linear readout logit $\mathrm{logit}_n = \langle \mathbf{a}, \mathbf{z}_n \rangle + b$. -/
noncomputable def logit (θ : UntiedWeights N d m r) (x : Fin N → Fin 2) (n : Fin N) : ℝ :=
  ⟪θ.a, ffOut θ x n⟫_ℝ + θ.b

/-- Next-token prediction probability
$f_{\bar{\boldsymbol{\theta}}}(x_1^n) = \sigma(\mathrm{logit}_n) \in (0, 1)$. -/
noncomputable def predProb (θ : UntiedWeights N d m r) (x : Fin N → Fin 2) (n : Fin N) : ℝ :=
  sigmoid (logit θ x n)

/-- Weight-tied embedding layer output $\mathbf{x}_n$. -/
noncomputable def tiedEmbedVec (θ : TiedWeights N d m r) (x : Fin N → Fin 2) (n : Fin N) :
    EuclideanSpace ℝ (Fin d) :=
  embedVec θ.toUntied x n

/-- Weight-tied attention layer output $\mathbf{y}_n$. -/
noncomputable def tiedAttnOut (θ : TiedWeights N d m r) (x : Fin N → Fin 2) (n : Fin N) :
    EuclideanSpace ℝ (Fin d) :=
  attnOut θ.toUntied x n

/-- Weight-tied feed-forward layer output $\mathbf{z}_n$. -/
noncomputable def tiedFfOut (θ : TiedWeights N d m r) (x : Fin N → Fin 2) (n : Fin N) :
    EuclideanSpace ℝ (Fin d) :=
  ffOut θ.toUntied x n

/-- Weight-tied linear readout logit $\mathrm{logit}_n$. -/
noncomputable def tiedLogit (θ : TiedWeights N d m r) (x : Fin N → Fin 2) (n : Fin N) : ℝ :=
  logit θ.toUntied x n

/-- Weight-tied next-token prediction probability $f_{\boldsymbol{\theta}}(x_1^n)$. -/
noncomputable def tiedPredProb (θ : TiedWeights N d m r) (x : Fin N → Fin 2) (n : Fin N) : ℝ :=
  predProb θ.toUntied x n

theorem embedVec_def (θ : UntiedWeights N d m r) (x : Fin N → Fin 2) (n : Fin N) :
    embedVec θ x n = bitVal (x n) • θ.e + θ.p n := by rfl
theorem queryVec_def (θ : UntiedWeights N d m r) (x : Fin N → Fin 2) (n : Fin N) :
    queryVec θ x n = θ.W_Q.toEuclideanLin (embedVec θ x n) := by rfl
theorem keyVec_def (θ : UntiedWeights N d m r) (x : Fin N → Fin 2) (i : Fin N) :
    keyVec θ x i = θ.W_K.toEuclideanLin (embedVec θ x i) := by rfl
theorem valueVec_def (θ : UntiedWeights N d m r) (x : Fin N → Fin 2) (i : Fin N) :
    valueVec θ x i = θ.W_V.toEuclideanLin (embedVec θ x i) := by rfl
theorem attScore_def (θ : UntiedWeights N d m r) (x : Fin N → Fin 2) (n i : Fin N) :
    attScore θ x n i = ⟪queryVec θ x n, keyVec θ x i⟫_ℝ / Real.sqrt (d : ℝ) := by rfl
theorem attWeight_def (θ : UntiedWeights N d m r) (x : Fin N → Fin 2) (n i : Fin N) :
    attWeight θ x n i = if i ≤ n then (Finset.Iic n).softmax (attScore θ x n) i else 0 := by rfl
theorem attnOut_def (θ : UntiedWeights N d m r) (x : Fin N → Fin 2) (n : Fin N) :
    attnOut θ x n = embedVec θ x n +
      θ.W_O.toEuclideanLin (∑ i ∈ Finset.Iic n, attWeight θ x n i • valueVec θ x i) := by rfl
theorem ffOut_def (θ : UntiedWeights N d m r) (x : Fin N → Fin 2) (n : Fin N) :
    ffOut θ x n =
      attnOut θ x n + θ.W_2.toEuclideanLin (reluVec (θ.W_1.toEuclideanLin (attnOut θ x n))) := by
  rfl
theorem logit_def (θ : UntiedWeights N d m r) (x : Fin N → Fin 2) (n : Fin N) :
    logit θ x n = ⟪θ.a, ffOut θ x n⟫_ℝ + θ.b := by rfl
theorem predProb_def (θ : UntiedWeights N d m r) (x : Fin N → Fin 2) (n : Fin N) :
    predProb θ x n = sigmoid (logit θ x n) := by rfl

@[simp] theorem tiedEmbedVec_eq (θ : TiedWeights N d m r) (x : Fin N → Fin 2) (n : Fin N) :
    tiedEmbedVec θ x n = embedVec θ.toUntied x n := by rfl
@[simp] theorem tiedAttnOut_eq (θ : TiedWeights N d m r) (x : Fin N → Fin 2) (n : Fin N) :
    tiedAttnOut θ x n = attnOut θ.toUntied x n := by rfl
@[simp] theorem tiedFfOut_eq (θ : TiedWeights N d m r) (x : Fin N → Fin 2) (n : Fin N) :
    tiedFfOut θ x n = ffOut θ.toUntied x n := by rfl
@[simp] theorem tiedLogit_eq (θ : TiedWeights N d m r) (x : Fin N → Fin 2) (n : Fin N) :
    tiedLogit θ x n = logit θ.toUntied x n := by rfl
@[simp] theorem tiedPredProb_eq (θ : TiedWeights N d m r) (x : Fin N → Fin 2) (n : Fin N) :
    tiedPredProb θ x n = predProb θ.toUntied x n := by rfl

theorem attWeight_pos_of_le (θ : UntiedWeights N d m r) (x : Fin N → Fin 2) {n i : Fin N}
    (h : i ≤ n) : 0 < attWeight θ x n i := by
  simp only [attWeight_def, h, ↓reduceIte]
  exact Finset.softmax_pos ⟨n, Finset.mem_Iic.mpr le_rfl⟩ _ _

theorem attWeight_nonneg (θ : UntiedWeights N d m r) (x : Fin N → Fin 2) (n i : Fin N) :
    0 ≤ attWeight θ x n i := by
  rw [attWeight_def]; split_ifs
  · exact Finset.softmax_nonneg _ _ _
  · exact le_rfl

theorem attWeight_le_one (θ : UntiedWeights N d m r) (x : Fin N → Fin 2) (n i : Fin N) :
    attWeight θ x n i ≤ 1 := by
  rw [attWeight_def]; split_ifs with h
  · exact Finset.softmax_le_one _ (Finset.mem_Iic.mpr h)
  · exact zero_le_one

/-- Causal attention weights sum to $1$ over $i \in \{0, \dots, n\}$. -/
theorem sum_attWeight_Iic (θ : UntiedWeights N d m r) (x : Fin N → Fin 2) (n : Fin N) :
    ∑ i ∈ Finset.Iic n, attWeight θ x n i = 1 := by
  have hcongr : ∑ i ∈ Finset.Iic n, attWeight θ x n i =
      ∑ i ∈ Finset.Iic n, (Finset.Iic n).softmax (attScore θ x n) i :=
    Finset.sum_congr rfl fun i hi ↦ by
      simp only [attWeight_def, Finset.mem_Iic.mp hi, ↓reduceIte]
  rw [hcongr]
  exact Finset.sum_softmax ⟨n, Finset.mem_Iic.mpr le_rfl⟩ _

theorem predProb_pos (θ : UntiedWeights N d m r) (x : Fin N → Fin 2) (n : Fin N) :
    0 < predProb θ x n :=
  sigmoid_pos (logit θ x n)

theorem predProb_lt_one (θ : UntiedWeights N d m r) (x : Fin N → Fin 2) (n : Fin N) :
    predProb θ x n < 1 :=
  sigmoid_lt_one (logit θ x n)

theorem tiedPredProb_pos (θ : TiedWeights N d m r) (x : Fin N → Fin 2) (n : Fin N) :
    0 < tiedPredProb θ x n :=
  predProb_pos θ.toUntied x n

theorem tiedPredProb_lt_one (θ : TiedWeights N d m r) (x : Fin N → Fin 2) (n : Fin N) :
    tiedPredProb θ x n < 1 :=
  predProb_lt_one θ.toUntied x n

/-! ### 2. Zero-Weight Simplifications and Causal Masking Invariance -/

theorem attnOut_of_W_O_zero {θ : UntiedWeights N d m r} (h : θ.W_O = 0)
    (x : Fin N → Fin 2) (n : Fin N) : attnOut θ x n = embedVec θ x n := by
  simp [attnOut_def, h]

theorem ffOut_of_W_2_zero {θ : UntiedWeights N d m r} (h : θ.W_2 = 0)
    (x : Fin N → Fin 2) (n : Fin N) : ffOut θ x n = attnOut θ x n := by
  simp [ffOut_def, h]

theorem logit_of_a_zero {θ : UntiedWeights N d m r} (h : θ.a = 0)
    (x : Fin N → Fin 2) (n : Fin N) : logit θ x n = θ.b := by
  simp [logit_def, h]

theorem predProb_of_a_zero {θ : UntiedWeights N d m r} (h : θ.a = 0)
    (x : Fin N → Fin 2) (n : Fin N) : predProb θ x n = sigmoid θ.b := by
  rw [predProb_def, logit_of_a_zero h]

theorem tiedAttnOut_of_W_O_zero {θ : TiedWeights N d m r} (h : θ.W_O = 0)
    (x : Fin N → Fin 2) (n : Fin N) : tiedAttnOut θ x n = tiedEmbedVec θ x n :=
  attnOut_of_W_O_zero (by simpa using h) x n

theorem tiedFfOut_of_W_2_zero {θ : TiedWeights N d m r} (h : θ.W_2 = 0)
    (x : Fin N → Fin 2) (n : Fin N) : tiedFfOut θ x n = tiedAttnOut θ x n :=
  ffOut_of_W_2_zero (by simpa using h) x n

theorem tiedLogit_of_a_zero {θ : TiedWeights N d m r} (h : θ.a = 0)
    (x : Fin N → Fin 2) (n : Fin N) : tiedLogit θ x n = θ.b := by
  rw [tiedLogit_eq, logit_of_a_zero (by simpa using h), TiedWeights.toUntied_b]

theorem tiedPredProb_of_a_zero {θ : TiedWeights N d m r} (h : θ.a = 0)
    (x : Fin N → Fin 2) (n : Fin N) : tiedPredProb θ x n = sigmoid θ.b := by
  rw [tiedPredProb_eq, predProb_of_a_zero (by simpa using h), TiedWeights.toUntied_b]

theorem embedVec_of_e_zero {θ : UntiedWeights N d m r} (h : θ.e = 0)
    (x : Fin N → Fin 2) (n : Fin N) : embedVec θ x n = θ.p n := by
  simp [embedVec_def, h]

theorem embedVec_congr_of_e_zero {θ : UntiedWeights N d m r} (h : θ.e = 0)
    (x y : Fin N → Fin 2) (n : Fin N) : embedVec θ x n = embedVec θ y n := by
  rw [embedVec_of_e_zero h x n, embedVec_of_e_zero h y n]

theorem attnOut_congr_of_e_zero {θ : UntiedWeights N d m r} (h : θ.e = 0)
    (x y : Fin N → Fin 2) (n : Fin N) : attnOut θ x n = attnOut θ y n := by
  have hembed : ∀ i, embedVec θ x i = embedVec θ y i := embedVec_congr_of_e_zero h x y
  have hscore : ∀ i, attScore θ x i = attScore θ y i := fun i ↦ funext fun j ↦ by
    simp [attScore_def, queryVec_def, keyVec_def, hembed]
  have hw : ∀ i j, attWeight θ x i j = attWeight θ y i j := fun i j ↦ by
    simp [attWeight_def, hscore]
  simp [attnOut_def, valueVec_def, hembed, hw]

/-- Zero-embedding determinism: when $\mathbf{e} = 0$, $\mathbf{z}_n = \mathrm{ffOut}$ is
independent of $x$. -/
theorem ffOut_congr_of_e_zero {θ : UntiedWeights N d m r} (h : θ.e = 0)
    (x y : Fin N → Fin 2) (n : Fin N) : ffOut θ x n = ffOut θ y n := by
  simp [ffOut_def, attnOut_congr_of_e_zero h x y n]

theorem tiedFfOut_congr_of_a_zero {θ : TiedWeights N d m r} (h : θ.a = 0)
    (x y : Fin N → Fin 2) (n : Fin N) : tiedFfOut θ x n = tiedFfOut θ y n :=
  ffOut_congr_of_e_zero (by simpa using h) x y n

theorem embedVec_congr_of_le (θ : UntiedWeights N d m r) {x y : Fin N → Fin 2} {n : Fin N}
    (hxy : ∀ i ≤ n, x i = y i) {i : Fin N} (hi : i ≤ n) :
    embedVec θ x i = embedVec θ y i := by
  simp [embedVec_def, hxy i hi]

theorem attWeight_congr_of_le (θ : UntiedWeights N d m r) {x y : Fin N → Fin 2} {n : Fin N}
    (hxy : ∀ i ≤ n, x i = y i) {i : Fin N} (hi : i ≤ n) :
    attWeight θ x n i = attWeight θ y n i := by
  have hscore : ∀ j ≤ n, attScore θ x n j = attScore θ y n j := fun j hj ↦ by
    simp [attScore_def, queryVec_def, keyVec_def, embedVec_congr_of_le θ hxy le_rfl,
      embedVec_congr_of_le θ hxy hj]
  have hsum : ∑ j ∈ Finset.Iic n, Real.exp (attScore θ x n j) =
      ∑ j ∈ Finset.Iic n, Real.exp (attScore θ y n j) :=
    Finset.sum_congr rfl fun j hj ↦ by rw [hscore j (Finset.mem_Iic.mp hj)]
  simp [attWeight_def, hi, Finset.softmax_apply, hscore i hi, hsum]

theorem attnOut_congr_of_le (θ : UntiedWeights N d m r) {x y : Fin N → Fin 2} {n : Fin N}
    (hxy : ∀ i ≤ n, x i = y i) : attnOut θ x n = attnOut θ y n := by
  have hsum : ∑ i ∈ Finset.Iic n, attWeight θ x n i • valueVec θ x i =
      ∑ i ∈ Finset.Iic n, attWeight θ y n i • valueVec θ y i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hle := Finset.mem_Iic.mp hi
    simp [attWeight_congr_of_le θ hxy hle, valueVec_def, embedVec_congr_of_le θ hxy hle]
  simp [attnOut_def, embedVec_congr_of_le θ hxy le_rfl, hsum]

theorem ffOut_congr_of_le (θ : UntiedWeights N d m r) {x y : Fin N → Fin 2} {n : Fin N}
    (hxy : ∀ i ≤ n, x i = y i) : ffOut θ x n = ffOut θ y n := by
  simp [ffOut_def, attnOut_congr_of_le θ hxy]

theorem logit_congr_of_le (θ : UntiedWeights N d m r) {x y : Fin N → Fin 2} {n : Fin N}
    (hxy : ∀ i ≤ n, x i = y i) : logit θ x n = logit θ y n := by
  simp [logit_def, ffOut_congr_of_le θ hxy]

theorem predProb_congr_of_le (θ : UntiedWeights N d m r) {x y : Fin N → Fin 2} {n : Fin N}
    (hxy : ∀ i ≤ n, x i = y i) : predProb θ x n = predProb θ y n := by
  simp [predProb_def, logit_congr_of_le θ hxy]

theorem tiedLogit_congr_of_le (θ : TiedWeights N d m r) {x y : Fin N → Fin 2} {n : Fin N}
    (hxy : ∀ i ≤ n, x i = y i) : tiedLogit θ x n = tiedLogit θ y n :=
  logit_congr_of_le θ.toUntied hxy

theorem tiedPredProb_congr_of_le (θ : TiedWeights N d m r) {x y : Fin N → Fin 2} {n : Fin N}
    (hxy : ∀ i ≤ n, x i = y i) : tiedPredProb θ x n = tiedPredProb θ y n :=
  predProb_congr_of_le θ.toUntied hxy

/-! ### 3. Population Cross-Entropy Loss -/

/-- Population next-token prediction cross-entropy loss $L(\bar{\boldsymbol{\theta}})$ for the
general untied single-layer transformer under `seqProb p q`. -/
noncomputable def untiedLoss (p q : ℝ) (θ : UntiedWeights N d m r) : ℝ :=
  -(1 / (N : ℝ)) * ∑ n : Fin N, ∑ x : Fin (N + 1) → Fin 2,
    seqProb p q x *
      (bitVal (x n.succ) * Real.log (predProb θ (initSeq x) n) +
        (1 - bitVal (x n.succ)) * Real.log (1 - predProb θ (initSeq x) n))

/-- Unfolding lemma for `untiedLoss`. -/
theorem untiedLoss_def (p q : ℝ) (θ : UntiedWeights N d m r) :
    untiedLoss p q θ =
      -(1 / (N : ℝ)) * ∑ n : Fin N, ∑ x : Fin (N + 1) → Fin 2,
        seqProb p q x *
          (bitVal (x n.succ) * Real.log (predProb θ (initSeq x) n) +
            (1 - bitVal (x n.succ)) * Real.log (1 - predProb θ (initSeq x) n)) := by
  rfl

/-- Population next-token prediction cross-entropy loss $L(\boldsymbol{\theta})$ for the
weight-tied single-layer transformer. -/
noncomputable def tiedLoss (p q : ℝ) (θ : TiedWeights N d m r) : ℝ :=
  untiedLoss p q θ.toUntied

/-- Unfolding lemma for `tiedLoss`. -/
theorem tiedLoss_def (p q : ℝ) (θ : TiedWeights N d m r) :
    tiedLoss p q θ = untiedLoss p q θ.toUntied := by
  rfl

/-- Logit cross-entropy representation of `untiedLoss`. -/
theorem untiedLoss_eq_binaryCrossEntropyLogit (p q : ℝ) (θ : UntiedWeights N d m r) :
    untiedLoss p q θ =
      (1 / (N : ℝ)) * ∑ n : Fin N, ∑ x : Fin (N + 1) → Fin 2,
        seqProb p q x * binaryCrossEntropyLogit (bitVal (x n.succ)) (logit θ (initSeq x) n) := by
  rw [untiedLoss_def, neg_mul, ← mul_neg, ← Finset.sum_neg_distrib]
  congr 1; refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [binaryCrossEntropyLogit_def, predProb_def]; ring

/-- Logit cross-entropy representation of `tiedLoss`. -/
theorem tiedLoss_eq_binaryCrossEntropyLogit (p q : ℝ) (θ : TiedWeights N d m r) :
    tiedLoss p q θ =
      (1 / (N : ℝ)) * ∑ n : Fin N, ∑ x : Fin (N + 1) → Fin 2,
        seqProb p q x *
          binaryCrossEntropyLogit (bitVal (x n.succ)) (tiedLogit θ (initSeq x) n) :=
  untiedLoss_eq_binaryCrossEntropyLogit p q θ.toUntied

/-! ### 4. Appendix C Low-Rank Empirical Logit Formula -/

/-- Exact hidden activation $\mathbf{r} = \mathrm{ReLU}(\mathbf{W}_1 \mathbf{y}_n)$ under the
Appendix C low-rank ansatz (`appendix.tex:167-185`): each coordinate includes the scaling factor
$w_1 d$. -/
theorem appendixC_relu_exact {θ : TiedWeights N d m r}
    (v : Fin d → ℝ) (w : Fin r → ℝ) (eScalar pPos w₁ : ℝ)
    (hv : ∀ j, v j = 1 ∨ v j = -1) (hw : ∀ i, w i = 1 ∨ w i = -1)
    (hw₁ : 0 ≤ w₁) (hp : pPos < 0) (hep : 0 < eScalar + pPos)
    (ha : θ.a = WithLp.toLp 2 (fun j ↦ eScalar * v j))
    (hpVec : ∀ k, θ.p k = WithLp.toLp 2 (fun j ↦ pPos * v j))
    (hWO : θ.W_O = 0)
    (hW1 : θ.W_1 = Matrix.of (fun i j ↦ w₁ * w i * v j))
    (x : Fin N → Fin 2) (n : Fin N) (i : Fin r) :
    reluVec (θ.W_1.toEuclideanLin (tiedAttnOut θ x n)) i =
      if x n = 1 then
        (if w i = 1 then w₁ * (d : ℝ) * (eScalar + pPos) else 0)
      else
        (if w i = -1 then w₁ * (d : ℝ) * (-pPos) else 0) := by
  have hv_sq : ∀ j, v j * v j = 1 := fun j ↦ by rcases hv j with h | h <;> rw [h] <;> norm_num
  have hy : tiedAttnOut θ x n =
      WithLp.toLp 2 (fun j ↦ (eScalar * bitVal (x n) + pPos) * v j) := by
    rw [tiedAttnOut_eq, attnOut_of_W_O_zero (by simpa using hWO), embedVec_def]
    ext j
    simp only [TiedWeights.toUntied_e, TiedWeights.toUntied_p, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, ha, hpVec n]
    ring
  have hw1y : (θ.W_1.toEuclideanLin (tiedAttnOut θ x n)) i =
      w₁ * (d : ℝ) * (eScalar * bitVal (x n) + pPos) * w i := by
    rw [toEuclideanLin_apply, hy]
    have hsum : ∑ j : Fin d, (θ.W_1 i j * ((eScalar * bitVal (x n) + pPos) * v j)) =
        ∑ _j : Fin d, (w₁ * (eScalar * bitVal (x n) + pPos) * w i) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hW1]; simp only [Matrix.of_apply]
      calc (w₁ * w i * v j) * ((eScalar * bitVal (x n) + pPos) * v j)
          = w₁ * (eScalar * bitVal (x n) + pPos) * w i * (v j * v j) := by ring
        _ = w₁ * (eScalar * bitVal (x n) + pPos) * w i := by rw [hv_sq j, mul_one]
    rw [hsum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    ring
  rw [reluVec_apply, hw1y]
  have hfin : x n = 0 ∨ x n = 1 := by generalize x n = b; fin_cases b <;> simp
  rcases hfin with hx | hx
  · simp only [hx, show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte, bitVal_zero, mul_zero, zero_add]
    rcases hw i with hwi | hwi
    · simp only [hwi, mul_one]; split_ifs with h
      · linarith
      · exact relu_of_nonpos (mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg hw₁ (Nat.cast_nonneg d)) (le_of_lt hp))
    · simp only [hwi, ↓reduceIte]
      have harg : w₁ * (d : ℝ) * pPos * (-1) = w₁ * (d : ℝ) * (-pPos) := by ring
      rw [harg]
      exact relu_of_nonneg (mul_nonneg (mul_nonneg hw₁ (Nat.cast_nonneg d)) (by linarith))
  · simp only [hx, ↓reduceIte, bitVal_one, mul_one]
    rcases hw i with hwi | hwi
    · simp only [hwi, ↓reduceIte, mul_one]
      exact relu_of_nonneg (mul_nonneg (mul_nonneg hw₁ (Nat.cast_nonneg d)) (le_of_lt hep))
    · simp only [hwi]; split_ifs with h
      · linarith
      · exact relu_of_nonpos (mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg (mul_nonneg hw₁ (Nat.cast_nonneg d)) (le_of_lt hep)) (by norm_num))

/-- Counterexample showing that the literal intermediate formulas $r_i = e + p$ and $r_i = -p$
stated in Appendix C (`appendix.tex:172-185`) omit the scaling factor $w_1 d$. -/
theorem appendixC_relu_missing_factor_counterexample :
    ∃ (θ : TiedWeights 1 1 1 1) (v : Fin 1 → ℝ) (w : Fin 1 → ℝ) (eScalar pPos w₁ : ℝ)
      (x : Fin 1 → Fin 2),
      (∀ j, v j = 1 ∨ v j = -1) ∧ (∀ i, w i = 1 ∨ w i = -1) ∧
      0 ≤ w₁ ∧ pPos < 0 ∧ 0 < eScalar + pPos ∧
      θ.a = WithLp.toLp 2 (fun j ↦ eScalar * v j) ∧
      (∀ k, θ.p k = WithLp.toLp 2 (fun j ↦ pPos * v j)) ∧
      θ.W_O = 0 ∧ θ.W_1 = Matrix.of (fun i j ↦ w₁ * w i * v j) ∧
      x 0 = 1 ∧ w 0 = 1 ∧
      reluVec (θ.W_1.toEuclideanLin (tiedAttnOut θ x 0)) 0 ≠ eScalar + pPos := by
  let v : Fin 1 → ℝ := fun _ ↦ 1
  let w : Fin 1 → ℝ := fun _ ↦ 1
  let eScalar : ℝ := 2
  let pPos : ℝ := -1
  let w₁ : ℝ := 1 / 2
  let θ : TiedWeights 1 1 1 1 :=
    ⟨WithLp.toLp 2 (fun j ↦ eScalar * v j),
     fun _ ↦ WithLp.toLp 2 (fun j ↦ pPos * v j),
     0, 0, 0, 0, 0, Matrix.of (fun i j ↦ w₁ * w i * v j), 0⟩
  let x : Fin 1 → Fin 2 := fun _ ↦ 1
  refine ⟨θ, v, w, eScalar, pPos, w₁, x, fun _ ↦ Or.inl rfl, fun _ ↦ Or.inl rfl,
    by norm_num, by norm_num, by norm_num, rfl, fun _ ↦ rfl, rfl, rfl, rfl, rfl, ?_⟩
  have hex := appendixC_relu_exact (θ := θ) v w eScalar pPos w₁
    (fun _ ↦ Or.inl rfl) (fun _ ↦ Or.inl rfl) (by norm_num) (by norm_num) (by norm_num)
    rfl (fun _ ↦ rfl) rfl rfl x 0 0
  rw [hex]
  norm_num [x, w, w₁, eScalar, pPos]

/-- Appendix C (`appendix.tex:121-238`): when attention vanishes
($\mathbf{W}_O = 0$), $\mathbf{e} = e_{\mathrm{sc}} \mathbf{v}$ and $\mathbf{p}_n =
p_{\mathrm{sc}} \mathbf{v}$ with $\mathbf{v} \in \{-1, 1\}^d$, $\mathbf{W}_1 = w_1 \mathbf{w}
\mathbf{v}^\top$ with $w_1 \ge 0$ and $\mathbf{w} \in \{-1, 1\}^r$, $\mathbf{W}_2 =
\mathbf{W}_1^\top$, $p_{\mathrm{sc}} < 0$, and $e_{\mathrm{sc}} + p_{\mathrm{sc}} > 0$, letting
$\beta = \#\{i \mid w_i = 1\}$, the weight-tied logit equals
$e_{\mathrm{sc}} d (e_{\mathrm{sc}} x_n + p_{\mathrm{sc}})
(1 + w_1^2 d ((2\beta - r) x_n + r - \beta)) + b$. -/
theorem tiedLogit_eq_lowRank_of_W_O_zero {θ : TiedWeights N d m r}
    (v : Fin d → ℝ) (w : Fin r → ℝ) (eScalar pPos w₁ : ℝ)
    (hv : ∀ j, v j = 1 ∨ v j = -1) (hw : ∀ i, w i = 1 ∨ w i = -1)
    (hw₁ : 0 ≤ w₁) (hp : pPos < 0) (hep : 0 < eScalar + pPos)
    (ha : θ.a = WithLp.toLp 2 (fun j ↦ eScalar * v j))
    (hpVec : ∀ k, θ.p k = WithLp.toLp 2 (fun j ↦ pPos * v j))
    (hWO : θ.W_O = 0)
    (hW1 : θ.W_1 = Matrix.of (fun i j ↦ w₁ * w i * v j))
    (hW2 : θ.W_2 = θ.W_1.transpose)
    (x : Fin N → Fin 2) (n : Fin N) :
    let β : ℝ := ((Finset.univ.filter (fun i : Fin r ↦ w i = 1)).card : ℝ)
    tiedLogit θ x n =
      eScalar * (d : ℝ) * (eScalar * bitVal (x n) + pPos) *
        (1 + w₁ ^ 2 * (d : ℝ) * ((2 * β - (r : ℝ)) * bitVal (x n) + ((r : ℝ) - β))) +
      θ.b := by
  intro β
  have hv_sq : ∀ j, v j * v j = 1 := fun j ↦ by rcases hv j with h | h <;> rw [h] <;> norm_num
  have hy : tiedAttnOut θ x n =
      WithLp.toLp 2 (fun j ↦ (eScalar * bitVal (x n) + pPos) * v j) := by
    rw [tiedAttnOut_eq, attnOut_of_W_O_zero (by simpa using hWO), embedVec_def]
    ext j
    simp only [TiedWeights.toUntied_e, TiedWeights.toUntied_p, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, ha, hpVec n]
    ring
  have hw1y : ∀ i, (θ.W_1.toEuclideanLin (tiedAttnOut θ x n)) i =
      w₁ * (d : ℝ) * (eScalar * bitVal (x n) + pPos) * w i := by
    intro i
    rw [toEuclideanLin_apply, hy]
    have hsum : ∑ j : Fin d, (θ.W_1 i j * ((eScalar * bitVal (x n) + pPos) * v j)) =
        ∑ _j : Fin d, (w₁ * (eScalar * bitVal (x n) + pPos) * w i) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hW1]; simp only [Matrix.of_apply]
      calc (w₁ * w i * v j) * ((eScalar * bitVal (x n) + pPos) * v j)
          = w₁ * (eScalar * bitVal (x n) + pPos) * w i * (v j * v j) := by ring
        _ = w₁ * (eScalar * bitVal (x n) + pPos) * w i := by rw [hv_sq j, mul_one]
    rw [hsum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    ring
  have hsum_w_r : ∑ i : Fin r, w i * relu ((θ.W_1.toEuclideanLin (tiedAttnOut θ x n)) i) =
      w₁ * (d : ℝ) * (eScalar * bitVal (x n) + pPos) *
        ((2 * β - (r : ℝ)) * bitVal (x n) + ((r : ℝ) - β)) := by
    set S₁ := Finset.univ.filter (fun i : Fin r ↦ w i = 1)
    set S₂ := Finset.univ.filter (fun i : Fin r ↦ w i = -1)
    have hdisj : Disjoint S₁ S₂ := Finset.disjoint_filter.mpr fun i _ h1 h2 ↦ by linarith
    have hunion : S₁ ∪ S₂ = Finset.univ := by ext i; simp [S₁, S₂, hw i]
    have hcard : (S₁.card : ℝ) + (S₂.card : ℝ) = (r : ℝ) := by
      exact_mod_cast (Finset.card_union_of_disjoint hdisj).symm.trans
        (by rw [hunion, Finset.card_univ, Fintype.card_fin])
    have hS2 : (S₂.card : ℝ) = (r : ℝ) - β := by dsimp [β, S₁]; linarith
    rcases bitVal_eq_zero_or_one (x n) with hx | hx
    · have ht1 : ∀ i ∈ S₁, w i * relu ((θ.W_1.toEuclideanLin (tiedAttnOut θ x n)) i) = 0 := by
        intro i hi
        have hwi : w i = 1 := (Finset.mem_filter.mp hi).2
        rw [hw1y i, hwi, hx, mul_zero, zero_add, mul_one, one_mul,
          relu_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hw₁ (Nat.cast_nonneg d))
            (le_of_lt hp))]
      have ht2 : ∀ i ∈ S₂, w i * relu ((θ.W_1.toEuclideanLin (tiedAttnOut θ x n)) i) =
          w₁ * (d : ℝ) * pPos := by
        intro i hi
        have hwi : w i = -1 := (Finset.mem_filter.mp hi).2
        rw [hw1y i, hwi, hx]
        have harg : w₁ * (d : ℝ) * (eScalar * 0 + pPos) * (-1) = w₁ * (d : ℝ) * (-pPos) := by
          ring
        rw [harg, relu_of_nonneg (mul_nonneg (mul_nonneg hw₁ (Nat.cast_nonneg d)) (by linarith))]
        ring
      rw [← hunion, Finset.sum_union hdisj, Finset.sum_congr rfl ht1, Finset.sum_congr rfl ht2]
      simp only [Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul, hS2, hx]
      ring
    · have ht1 : ∀ i ∈ S₁, w i * relu ((θ.W_1.toEuclideanLin (tiedAttnOut θ x n)) i) =
          w₁ * (d : ℝ) * (eScalar + pPos) := by
        intro i hi
        have hwi : w i = 1 := (Finset.mem_filter.mp hi).2
        rw [hw1y i, hwi, hx, mul_one, mul_one, one_mul,
          relu_of_nonneg (mul_nonneg (mul_nonneg hw₁ (Nat.cast_nonneg d)) (le_of_lt hep))]
      have ht2 : ∀ i ∈ S₂, w i * relu ((θ.W_1.toEuclideanLin (tiedAttnOut θ x n)) i) = 0 := by
        intro i hi
        have hwi : w i = -1 := (Finset.mem_filter.mp hi).2
        rw [hw1y i, hwi, hx, mul_one]
        have hnonpos : w₁ * (d : ℝ) * (eScalar + pPos) * (-1) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (mul_nonneg hw₁ (Nat.cast_nonneg d))
            (le_of_lt hep)) (by norm_num)
        rw [relu_of_nonpos hnonpos, mul_zero]
      rw [← hunion, Finset.sum_union hdisj, Finset.sum_congr rfl ht1, Finset.sum_congr rfl ht2]
      simp only [Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, hx]
      have hS1 : (S₁.card : ℝ) = β := rfl
      rw [hS1]; ring
  have hz : ∀ j : Fin d, tiedFfOut θ x n j =
      (eScalar * bitVal (x n) + pPos) *
        (1 + w₁ ^ 2 * (d : ℝ) * ((2 * β - (r : ℝ)) * bitVal (x n) + ((r : ℝ) - β))) * v j := by
    intro j
    rw [tiedFfOut_eq, ffOut_def]
    have hyj : attnOut θ.toUntied x n j = (eScalar * bitVal (x n) + pPos) * v j := by
      simpa [tiedAttnOut_eq] using congr_arg (fun vec : EuclideanSpace ℝ (Fin d) ↦ vec j) hy
    have hff : (θ.toUntied.W_2.toEuclideanLin
          (reluVec (θ.toUntied.W_1.toEuclideanLin (attnOut θ.toUntied x n)))) j =
        w₁ * v j * ∑ i : Fin r, w i * relu ((θ.W_1.toEuclideanLin (tiedAttnOut θ x n)) i) := by
      rw [toEuclideanLin_apply]
      calc ∑ i : Fin r, θ.toUntied.W_2 j i *
              reluVec (θ.toUntied.W_1.toEuclideanLin (attnOut θ.toUntied x n)) i
          = ∑ i : Fin r, (w₁ * w i * v j) *
              relu ((θ.W_1.toEuclideanLin (tiedAttnOut θ x n)) i) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hw_entry : θ.W_1 i j = w₁ * w i * v j := by rw [hW1]; rfl
            rw [TiedWeights.toUntied_W_2, hW2, Matrix.transpose_apply, hw_entry,
              reluVec_apply, TiedWeights.toUntied_W_1, tiedAttnOut_eq]
        _ = w₁ * v j *
              ∑ i : Fin r, w i * relu ((θ.W_1.toEuclideanLin (tiedAttnOut θ x n)) i) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    change attnOut θ.toUntied x n j +
        (θ.toUntied.W_2.toEuclideanLin
          (reluVec (θ.toUntied.W_1.toEuclideanLin (attnOut θ.toUntied x n)))) j = _
    rw [hyj, hff, hsum_w_r]
    ring
  rw [tiedLogit_eq, logit_def, TiedWeights.toUntied_a, TiedWeights.toUntied_b,
    EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, ha, WithLp.ofLp_toLp]
  have hsum_d : ∑ j : Fin d,
      ((eScalar * bitVal (x n) + pPos) *
        (1 + w₁ ^ 2 * (d : ℝ) * ((2 * β - (r : ℝ)) * bitVal (x n) + ((r : ℝ) - β))) * v j) *
        (eScalar * v j) =
      ∑ _j : Fin d, (eScalar * (eScalar * bitVal (x n) + pPos) *
        (1 + w₁ ^ 2 * (d : ℝ) * ((2 * β - (r : ℝ)) * bitVal (x n) + ((r : ℝ) - β)))) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    calc ((eScalar * bitVal (x n) + pPos) * _ * v j) * (eScalar * v j)
        = eScalar * (eScalar * bitVal (x n) + pPos) *
            (1 + w₁ ^ 2 * (d : ℝ) * ((2 * β - (r : ℝ)) * bitVal (x n) + ((r : ℝ) - β))) *
            (v j * v j) := by ring
      _ = _ := by rw [hv_sq j, mul_one]
  calc ∑ j : Fin d, (ffOut θ.toUntied x n j) * (eScalar * v j) + θ.b
      = ∑ j : Fin d, ((eScalar * bitVal (x n) + pPos) *
          (1 + w₁ ^ 2 * (d : ℝ) * ((2 * β - (r : ℝ)) * bitVal (x n) + ((r : ℝ) - β))) *
          v j) * (eScalar * v j) + θ.b := by
        congr 1; exact Finset.sum_congr rfl fun j _ ↦ by
          simpa [tiedFfOut_eq] using congr_arg (· * (eScalar * v j)) (hz j)
    _ = _ := by rw [hsum_d, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring

end Papers.arxiv_2402_04161
