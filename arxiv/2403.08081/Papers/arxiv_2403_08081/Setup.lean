module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingcong Li, Yixiao Huang, M. Emrullah
   Ildiz, Ankit Singh Rawat, Samet Oymak, "Mechanics of Next Token Prediction with
   Self-Attention", arXiv:2403.08081 (v1), https://arxiv.org/abs/2403.08081. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import PaperLib.Combinatorics.Digraph.Components
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Problem Setup, Token-Priority Graphs, Graph-SVM, and Structural Assumptions
Next-token prediction setup for single-layer self-attention (`arXiv:2403.08081v1`), proved under
standard Lean axioms.
## Main declarations
- `instFrobeniusInnerProductSpace`, `frobenius_norm_vecMulVec`,
  `Sample`, `Dataset`, `bilinearScore`, `tokenPairMat`, `attnLogits`, `attnProb`, `attnOut`,
  `sampleScore`, `ermRisk`, `logLoss`, `logErmRisk`, `gdIter`, `IsRegPathSol`, `regPathSol`,
  `maxEmbedNorm`, `maxSeqLen`, `tpg`, `SameSCC`, `StrictPriority`, `cyclicSubspace`,
  `activeSubspace`, `svmSubspace`, `IsGraphSVMFeasible`, `IsGraphSVMSol`, `graphSVMSol`,
  `IsAcyclicDataset`, `IsAcycSVMFeasible`, `IsAcycSVMSol`, `acycSVMSol`, `IsAlignedHead`,
  `IsRealizable`, `IsStrictMaxHead`, `pseudoTPGFromSelector`, `pseudoTPG`
## Source correspondence
- `arXiv:2403.08081v1`, Sec. 2: `Sample` through `regPathSol`.
- `arXiv:2403.08081v1`, Sec. 2.1, 2.2 & App. B: `tpg` through
  `graphSVMSol`.
- `arXiv:2403.08081v1`, Sec. 2.3, 4.1 & 5:
  `IsAcyclicDataset`, `acycSVMSol`, `IsAlignedHead`, `IsRealizable`, `IsStrictMaxHead`, `pseudoTPG`.
## Formalization Notes
None.
-/
@[expose] public section
namespace Papers.arxiv_2403_08081
open Finset Function Matrix Metric Relation Set Topology WithLp
open scoped BigOperators Gradient InnerProductSpace Matrix.Norms.Frobenius NNReal
/- Note: `TauCeti.Analysis.Matrix.Frobenius` declares `Matrix.frobeniusInnerProductSpace` in a
   non-`@[expose]` `public section`, leaving `toNormedSpace.toModule` opaque across `.olean`
   boundaries and non-defeq with `Matrix.module` on `Submodule ℝ (Matrix m n ℝ)`, `ᗮ`, and
   `Submodule.starProjection`. Exposing this scoped instance over Mathlib's `@[expose]`
   `Matrix.frobeniusNormedSpace` with the identical entrywise inner product preserves definitional
   equality with `Matrix.module`. -/
/-- Scoped Frobenius real inner product `⟪A, B⟫_ℝ = ∑ i, ∑ j, ⟪A i j, B i j⟫_ℝ` on
`Matrix m n ℝ`, exposed over `Matrix.frobeniusNormedSpace` so `toModule` is definitionally
`Matrix.module`. -/
@[instance_reducible] noncomputable scoped instance instFrobeniusInnerProductSpace {m n : Type*}
    [Fintype m] [Fintype n] : InnerProductSpace ℝ (Matrix m n ℝ) where
  __ := Matrix.frobeniusNormedSpace; inner A B := ∑ i, ∑ j, ⟪A i j, B i j⟫_ℝ
  norm_sq_eq_re_inner A := by
    rw [Matrix.frobenius_norm_def, ← Real.rpow_natCast, ← Real.rpow_mul
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]; simp [sq]
  conj_inner_symm _ _ := by simp [mul_comm]
  add_left _ _ _ := by simp [mul_add, Finset.sum_add_distrib]
  smul_left _ _ _ := by simp [mul_left_comm, Finset.mul_sum]
private lemma frobenius_real_inner_eq_sum {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℝ) : ⟪A, B⟫_ℝ = ∑ i, ∑ j, A i j * B i j := by
  change (∑ i, ∑ j, ⟪A i j, B i j⟫_ℝ) = _; simp [mul_comm]
private lemma continuous_sum {α ι : Type*} [TopologicalSpace α] (s : Finset ι) (f : ι → α → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical induction s using Finset.induction with
  | empty => simpa using continuous_const
  | insert a u ha ih => simp_rw [Finset.sum_insert ha]; exact
    (hf a (mem_insert_self a u)).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))
/-! ### 1. Samples, datasets, self-attention, ERM, gradient descent, and regularization path -/
/-- A next-token prediction sample over vocabulary size `K`. -/
@[ext] structure Sample (K : ℕ) where
  /-- Length $T > 0$ of the input token sequence. -/
  len : ℕ
  /-- Positivity of the input sequence length. -/
  len_pos : 0 < len
  /-- Scalar token indices $x_1, \dots, x_T \in [K]$ of the input sequence. -/
  tokens : Fin len → Fin K
  /-- Target next-token index $y \in [K]$. -/
  label : Fin K
section SampleOps
variable {K : ℕ} (s : Sample K)
/-- Index `len - 1` of the final token of a sample `s`. -/
def Sample.lastIdx : Fin s.len := ⟨s.len - 1, Nat.sub_lt s.len_pos zero_lt_one⟩
lemma Sample.lastIdx_def : s.lastIdx = ⟨s.len - 1, Nat.sub_lt s.len_pos zero_lt_one⟩ := rfl
@[simp] lemma Sample.val_lastIdx : (s.lastIdx : ℕ) = s.len - 1 := rfl
/-- Vocabulary index $x_T$ of the final token in the input sequence of `s`. -/
def Sample.lastToken : Fin K := s.tokens s.lastIdx
lemma Sample.lastToken_def : s.lastToken = s.tokens s.lastIdx := rfl
@[simp, grind =] lemma Sample.tokens_lastIdx : s.tokens s.lastIdx = s.lastToken := rfl
lemma Sample.univ_nonempty : (Finset.univ : Finset (Fin s.len)).Nonempty := ⟨s.lastIdx, mem_univ _⟩
end SampleOps
/-- A next-token prediction dataset of `n` variable-length samples over vocabulary size `K`. -/
abbrev Dataset (n K : ℕ) : Type := Fin n → Sample K

section AttentionAndERM
variable {n K d : ℕ}
/-- Bilinear form $u^\top W v$ on $\mathbb{R}^d$. -/
def bilinearScore (u : Fin d → ℝ) (W : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) : ℝ :=
  dotProduct u (W.mulVec v)
lemma bilinearScore_def (u : Fin d → ℝ) (W : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) :
    bilinearScore u W v = dotProduct u (W.mulVec v) := rfl
/-- Frobenius inner product of `u vᵀ` with `W` equals $u^\top W v$. -/
@[scoped simp] theorem inner_vecMulVec_left (u v : Fin d → ℝ) (W : Matrix (Fin d) (Fin d) ℝ) :
    ⟪Matrix.vecMulVec u v, W⟫_ℝ = dotProduct u (W.mulVec v) := by
  rw [frobenius_real_inner_eq_sum]; simp only [Matrix.vecMulVec_apply, dotProduct, Matrix.mulVec,
    mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
@[scoped simp] lemma inner_vecMulVec_right (W : Matrix (Fin d) (Fin d) ℝ) (u v : Fin d → ℝ) :
    ⟪W, Matrix.vecMulVec u v⟫_ℝ = dotProduct u (W.mulVec v) := by
  rw [real_inner_comm, inner_vecMulVec_left]
/-- Frobenius norm of a rank-one outer product `u vᵀ` equals `‖u‖₂ * ‖v‖₂`. -/
theorem frobenius_norm_vecMulVec (u v : Fin d → ℝ) :
    ‖Matrix.vecMulVec u v‖ = ‖toLp 2 u‖ * ‖toLp 2 v‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  simp only [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum, mul_pow, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial, Matrix.vecMulVec_apply]
  rw [Finset.sum_mul_sum]; exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
/-- Logarithmic loss $\ell(u) = -\log(u)$. -/
noncomputable def logLoss (u : ℝ) : ℝ := -Real.log u
lemma logLoss_def (u : ℝ) : logLoss u = -Real.log u := rfl
@[simp] lemma logLoss_one : logLoss 1 = 0 := by simp [logLoss_def]
/-- Maximum input sequence length $T_{\max} = \max_{i \in [n]} T_i$ across a dataset `D`. -/
def maxSeqLen (D : Dataset n K) : ℕ := (Finset.univ : Finset (Fin n)).sup fun i ↦ (D i).len
lemma maxSeqLen_def (D : Dataset n K) :
    maxSeqLen D = (Finset.univ : Finset (Fin n)).sup fun i ↦ (D i).len := rfl
lemma len_le_maxSeqLen (D : Dataset n K) (i : Fin n) : (D i).len ≤ maxSeqLen D :=
  Finset.le_sup (f := fun i : Fin n ↦ (D i).len) (Finset.mem_univ i)
lemma maxSeqLen_pos (hn : 0 < n) (D : Dataset n K) : 0 < maxSeqLen D :=
  (D ⟨0, hn⟩).len_pos.trans_le (len_le_maxSeqLen D ⟨0, hn⟩)
variable (E : Matrix (Fin K) (Fin d) ℝ)
/-- Rank-one token-difference matrix $(e_i - e_j) e_k^\top \in \mathbb{R}^{d \times d}$. -/
def tokenPairMat (i j k : Fin K) : Matrix (Fin d) (Fin d) ℝ := Matrix.vecMulVec (E i - E j) (E k)
lemma tokenPairMat_def (i j k : Fin K) :
    tokenPairMat E i j k = Matrix.vecMulVec (E i - E j) (E k) := rfl
@[simp] lemma tokenPairMat_self (i k : Fin K) : tokenPairMat E i i k = 0 := by
  ext a b; simp [tokenPairMat_def, Matrix.vecMulVec_apply]
lemma tokenPairMat_swap (i j k : Fin K) : tokenPairMat E j i k = -tokenPairMat E i j k := by
  ext a b; simp [tokenPairMat_def, Matrix.vecMulVec_apply]; ring
lemma tokenPairMat_add_tokenPairMat (i j m k : Fin K) :
    tokenPairMat E i j k + tokenPairMat E j m k = tokenPairMat E i m k := by
  ext a b; simp [tokenPairMat_def, Matrix.vecMulVec_apply]; ring
@[simp] lemma inner_tokenPairMat_left (i j k : Fin K) (W : Matrix (Fin d) (Fin d) ℝ) :
    ⟪tokenPairMat E i j k, W⟫_ℝ = dotProduct (E i - E j) (W.mulVec (E k)) :=
  inner_vecMulVec_left (E i - E j) (E k) W
@[simp] lemma inner_tokenPairMat_right (W : Matrix (Fin d) (Fin d) ℝ) (i j k : Fin K) :
    ⟪W, tokenPairMat E i j k⟫_ℝ = dotProduct (E i - E j) (W.mulVec (E k)) :=
  inner_vecMulVec_right W (E i - E j) (E k)
lemma dotProduct_sub_mulVec (W : Matrix (Fin d) (Fin d) ℝ) (i j k : Fin K) :
    dotProduct (E i - E j) (W.mulVec (E k)) =
      dotProduct (E i) (W.mulVec (E k)) - dotProduct (E j) (W.mulVec (E k)) :=
  sub_dotProduct (E i) (E j) (W.mulVec (E k))
/-- Maximum Euclidean ($\ell_2$) norm $\max_{k \in [K]} \|e_k\|_2$ of the vocabulary embeddings. -/
noncomputable def maxEmbedNorm : ℝ := (((univ : Finset (Fin K)).sup fun k ↦ ‖toLp 2 (E k)‖₊ : ℝ≥0))
lemma maxEmbedNorm_def :
    maxEmbedNorm E = (((univ : Finset (Fin K)).sup fun k ↦ ‖toLp 2 (E k)‖₊ : ℝ≥0) : ℝ) := rfl
lemma maxEmbedNorm_nonneg : 0 ≤ maxEmbedNorm E := NNReal.coe_nonneg _
lemma norm_toLp_le_maxEmbedNorm (k : Fin K) : ‖toLp 2 (E k)‖ ≤ maxEmbedNorm E :=
  NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun k ↦ ‖toLp 2 (E k)‖₊) (Finset.mem_univ k))
/-- Cauchy–Schwarz bound $|e_i^\top W e_k| \le (\mathrm{maxEmbedNorm}\,E)^2 \|W\|_F$. -/
theorem abs_dotProduct_mulVec_le (W : Matrix (Fin d) (Fin d) ℝ) (i k : Fin K) :
    |dotProduct (E i) (W.mulVec (E k))| ≤ maxEmbedNorm E ^ 2 * ‖W‖ := by
  rw [← inner_vecMulVec_left]; refine (abs_real_inner_le_norm _ _).trans ?_
  rw [frobenius_norm_vecMulVec, sq, mul_assoc, mul_assoc]
  gcongr; exacts [maxEmbedNorm_nonneg E, norm_toLp_le_maxEmbedNorm E i,
    norm_toLp_le_maxEmbedNorm E k]
lemma norm_tokenPairMat_le (i j k : Fin K) : ‖tokenPairMat E i j k‖ ≤ 2 * maxEmbedNorm E ^ 2 := by
  rw [tokenPairMat_def, frobenius_norm_vecMulVec]
  have h1 : ‖toLp 2 (E i - E j)‖ ≤ ‖toLp 2 (E i)‖ + ‖toLp 2 (E j)‖ := norm_sub_le _ _
  have hsub : ‖toLp 2 (E i - E j)‖ ≤ 2 * maxEmbedNorm E := by
    linarith [norm_toLp_le_maxEmbedNorm E i, norm_toLp_le_maxEmbedNorm E j]
  nlinarith [mul_le_mul hsub (norm_toLp_le_maxEmbedNorm E k) (norm_nonneg _)
    (by linarith [maxEmbedNorm_nonneg E])]
variable (c : Fin K → Fin d → ℝ)
section PerSample
variable (W : Matrix (Fin d) (Fin d) ℝ) (s : Sample K)
/-- Pre-softmax attention logits $(X W \bar{x})_t = e_{x_t}^\top W e_{\bar{x}}$ for sample `s`. -/
def attnLogits (t : Fin s.len) : ℝ := dotProduct (E (s.tokens t)) (W.mulVec (E s.lastToken))
lemma attnLogits_def (t : Fin s.len) :
    attnLogits E W s t = dotProduct (E (s.tokens t)) (W.mulVec (E s.lastToken)) := rfl
lemma attnLogits_sub (t₁ t₂ : Fin s.len) : attnLogits E W s t₁ - attnLogits E W s t₂ =
    dotProduct (E (s.tokens t₁) - E (s.tokens t₂)) (W.mulVec (E s.lastToken)) :=
  (sub_dotProduct _ _ _).symm
/-- Softmax attention probability vector $\mathbb{S}(X W \bar{x}) \in \Delta^{T-1}$ on `s`. -/
noncomputable def attnProb : Fin s.len → ℝ := (univ : Finset (Fin s.len)).softmax (attnLogits E W s)
lemma attnProb_def : attnProb E W s = (univ : Finset (Fin s.len)).softmax (attnLogits E W s) := rfl
lemma attnProb_apply (t : Fin s.len) : attnProb E W s t =
    Real.exp (attnLogits E W s t) / ∑ t' : Fin s.len, Real.exp (attnLogits E W s t') := rfl
/-- Every attention weight `attnProb E W s t` is strictly positive. -/
theorem attnProb_pos (t : Fin s.len) : 0 < attnProb E W s t :=
  Finset.softmax_pos s.univ_nonempty (attnLogits E W s) t
lemma attnProb_nonneg (t : Fin s.len) : 0 ≤ attnProb E W s t := (attnProb_pos E W s t).le
lemma attnProb_le_one (t : Fin s.len) : attnProb E W s t ≤ 1 :=
  Finset.softmax_le_one (attnLogits E W s) (Finset.mem_univ t)
@[simp, grind =] lemma sum_attnProb : ∑ t : Fin s.len, attnProb E W s t = 1 :=
  Finset.sum_softmax s.univ_nonempty (attnLogits E W s)
lemma continuous_attnProb : Continuous (fun W : Matrix (Fin d) (Fin d) ℝ ↦ attnProb E W s) := by
  have hlog (t' : Fin s.len) : Continuous (fun W : Matrix (Fin d) (Fin d) ℝ ↦
      attnLogits E W s t') := by
    simp_rw [attnLogits_def, ← inner_vecMulVec_left]; exact continuous_const.inner continuous_id
  exact continuous_pi fun t ↦ Continuous.div (Real.continuous_exp.comp (hlog t))
    (continuous_sum Finset.univ _ fun t' _ ↦ Real.continuous_exp.comp (hlog t'))
    (fun _ ↦ (Finset.sum_exp_pos s.univ_nonempty _).ne')
/-- Single-layer self-attention output $f_W(X) = X^\top \mathbb{S}(X W \bar{x})$. -/
noncomputable def attnOut : Fin d → ℝ := ∑ t : Fin s.len, attnProb E W s t • E (s.tokens t)
lemma attnOut_def : attnOut E W s = ∑ t : Fin s.len, attnProb E W s t • E (s.tokens t) := rfl
/-- Linear-head prediction score $c_y^\top f_W(X)$ for the ground-truth label `y = s.label`. -/
noncomputable def sampleScore : ℝ := dotProduct (c s.label) (attnOut E W s)
lemma sampleScore_def : sampleScore E c W s = dotProduct (c s.label) (attnOut E W s) := rfl
/-- Expansion of `sampleScore` as an attention-weighted sum of head-token inner products. -/
theorem sampleScore_eq_sum : sampleScore E c W s =
    ∑ t : Fin s.len, attnProb E W s t * dotProduct (c s.label) (E (s.tokens t)) := by
  simp only [sampleScore_def, attnOut_def, dotProduct_sum, dotProduct_smul, smul_eq_mul]
lemma continuous_sampleScore :
    Continuous (fun W : Matrix (Fin d) (Fin d) ℝ ↦ sampleScore E c W s) := by
  simp_rw [sampleScore_eq_sum]; exact continuous_sum Finset.univ _ fun t _ ↦
    ((continuous_apply t).comp (continuous_attnProb E s)).mul continuous_const
end PerSample
section DatasetLossOps
variable (ℓ : ℝ → ℝ) (D : Dataset n K)
/-- Empirical risk $\mathcal{L}(W) = \frac{1}{n} \sum_{i=1}^n \ell(c_{y_i}^\top f_W(X_i))$. -/
noncomputable def ermRisk (W : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, ℓ (sampleScore E c W (D i))
lemma ermRisk_def (W : Matrix (Fin d) (Fin d) ℝ) :
    ermRisk E c ℓ D W = (n : ℝ)⁻¹ * ∑ i : Fin n, ℓ (sampleScore E c W (D i)) := rfl
/-- Gradient descent iterates $W(\tau + 1) = W(\tau) - \eta \nabla \mathcal{L}(W(\tau))$. -/
noncomputable def gdIter (W₀ : Matrix (Fin d) (Fin d) ℝ) (η : ℝ) : ℕ → Matrix (Fin d) (Fin d) ℝ
  | 0 => W₀
  | τ + 1 => gdIter W₀ η τ - η • gradient (ermRisk E c ℓ D) (gdIter W₀ η τ)
@[simp] lemma gdIter_zero (W₀ : Matrix (Fin d) (Fin d) ℝ) (η : ℝ) :
    gdIter E c ℓ D W₀ η 0 = W₀ := rfl
@[simp] lemma gdIter_succ (W₀ : Matrix (Fin d) (Fin d) ℝ) (η : ℝ) (τ : ℕ) :
    gdIter E c ℓ D W₀ η (τ + 1) =
      gdIter E c ℓ D W₀ η τ - η • gradient (ermRisk E c ℓ D) (gdIter E c ℓ D W₀ η τ) := rfl
/-- Regularization-path optimality on `Metric.closedBall 0 R = {W | ‖W‖ ≤ R}`. -/
def IsRegPathSol (R : ℝ) (W : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  W ∈ Metric.closedBall 0 R ∧ ∀ W' ∈ Metric.closedBall 0 R, ermRisk E c ℓ D W ≤ ermRisk E c ℓ D W'
/-- Selected regularization-path solution $\bar{W}_R$ on `{W | ‖W‖ ≤ R}`. -/
noncomputable def regPathSol (R : ℝ) : Matrix (Fin d) (Fin d) ℝ := by
  classical exact if h : ∃ W, IsRegPathSol E c ℓ D R W then h.choose else 0
end DatasetLossOps
/-- Empirical risk objective specialized to `logLoss`. -/
noncomputable abbrev logErmRisk (D : Dataset n K) : Matrix (Fin d) (Fin d) ℝ → ℝ :=
  ermRisk E c logLoss D
lemma continuous_ermRisk {ℓ : ℝ → ℝ} (hℓ : Continuous ℓ) (D : Dataset n K) :
    Continuous (ermRisk E c ℓ D) := continuous_const.mul <| continuous_sum Finset.univ _ fun i _ ↦
  hℓ.comp (continuous_sampleScore E c (D i))
/-- Existence of a regularization-path minimizer on `Metric.closedBall 0 R` for `0 ≤ R`. -/
theorem exists_isRegPathSol {ℓ : ℝ → ℝ} (hℓ : Continuous ℓ) (D : Dataset n K) {R : ℝ} (hR : 0 ≤ R) :
    ∃ W, IsRegPathSol E c ℓ D R W :=
  let ⟨W, hW, hmin⟩ := (isCompact_closedBall (0 : Matrix (Fin d) (Fin d) ℝ) R).exists_isMinOn
    ⟨0, Metric.mem_closedBall_self hR⟩ (continuous_ermRisk E c hℓ D).continuousOn; ⟨W, hW, hmin⟩
/-- `regPathSol` minimizes `ermRisk` on `Metric.closedBall 0 R` whenever `0 ≤ R`. -/
theorem regPathSol_isRegPathSol {ℓ : ℝ → ℝ} (hℓ : Continuous ℓ) (D : Dataset n K) {R : ℝ}
    (hR : 0 ≤ R) : IsRegPathSol E c ℓ D R (regPathSol E c ℓ D R) := by
  classical have h := exists_isRegPathSol E c hℓ D hR; simp only [regPathSol]; split_ifs
  exact h.choose_spec
variable {E c}
@[simp, grind =] lemma isRegPathSol_iff {ℓ : ℝ → ℝ} {D : Dataset n K} {R : ℝ}
    {W : Matrix (Fin d) (Fin d) ℝ} : IsRegPathSol E c ℓ D R W ↔ W ∈ Metric.closedBall 0 R ∧
      ∀ W' ∈ Metric.closedBall 0 R, ermRisk E c ℓ D W ≤ ermRisk E c ℓ D W' := Iff.rfl
lemma regPathSol_spec {ℓ : ℝ → ℝ} {D : Dataset n K} {R : ℝ} (h : ∃ W, IsRegPathSol E c ℓ D R W) :
    IsRegPathSol E c ℓ D R (regPathSol E c ℓ D R) := by
  classical simp only [regPathSol]; split_ifs; exact h.choose_spec
end AttentionAndERM
/-! ### 2. Token-priority graphs, strongly connected components, and subspaces -/
section TPGAndSubspaces
variable {n K d : ℕ} (E : Matrix (Fin K) (Fin d) ℝ) (D : Dataset n K)
/-- Token-priority graph $\mathcal{G}^{(k)}$ conditioned on last token `k : Fin K`. -/
def tpg (k : Fin K) : Digraph (Fin K) where
  Adj y x := y ≠ x ∧ ∃ i : Fin n, (D i).lastToken = k ∧ (D i).label = y ∧ ∃ t, (D i).tokens t = x
@[simp, grind =] lemma tpg_adj (k y x : Fin K) : (tpg D k).Adj y x ↔ y ≠ x ∧
    ∃ i : Fin n, (D i).lastToken = k ∧ (D i).label = y ∧ ∃ t, (D i).tokens t = x := Iff.rfl
lemma isLoopless_tpg (k : Fin K) : (tpg D k).IsLoopless := fun _ h ↦ h.1 rfl
/-- Distinct-node same-SCC relation $(i \asymp j) \in \mathcal{G}^{(k)}$. -/
def SameSCC (k i j : Fin K) : Prop := i ≠ j ∧ (tpg D k).toSCC i = (tpg D k).toSCC j
/-- Strict priority relation $(i \Rightarrow j) \in \mathcal{G}^{(k)}$. -/
def StrictPriority (k i j : Fin K) : Prop := (tpg D k).Adj i j ∧ ¬ ReflTransGen (tpg D k).Adj j i
lemma not_sameSCC_and_strictPriority (k i j : Fin K) :
    ¬ (SameSCC D k i j ∧ StrictPriority D k i j) :=
  fun ⟨hscc, hsp⟩ ↦ hsp.2 (Digraph.toSCC_eq_iff.mp hscc.2).2
/-- Cyclic subspace $\mathcal{S}_{\mathrm{fin}}$ spanned by `tokenPairMat E i j k` on `SameSCC`. -/
def cyclicSubspace : Submodule ℝ (Matrix (Fin d) (Fin d) ℝ) :=
  Submodule.span ℝ {M | ∃ k i j : Fin K, SameSCC D k i j ∧ M = tokenPairMat E i j k}
lemma cyclicSubspace_def : cyclicSubspace E D =
    Submodule.span ℝ {M | ∃ k i j : Fin K, SameSCC D k i j ∧ M = tokenPairMat E i j k} := rfl
/-- Active edge subspace $\mathcal{S}_{\mathrm{all}}$ spanned by `tokenPairMat` on TPG edges. -/
def activeSubspace : Submodule ℝ (Matrix (Fin d) (Fin d) ℝ) :=
  Submodule.span ℝ {M | ∃ k i j : Fin K, (tpg D k).Adj i j ∧ M = tokenPairMat E i j k}
lemma activeSubspace_def : activeSubspace E D =
    Submodule.span ℝ {M | ∃ k i j : Fin K, (tpg D k).Adj i j ∧ M = tokenPairMat E i j k} := rfl
/-- SVM subspace $\mathcal{S}_{\mathrm{all}} \cap \mathcal{S}_{\mathrm{fin}}^\perp$. -/
noncomputable def svmSubspace : Submodule ℝ (Matrix (Fin d) (Fin d) ℝ) :=
  activeSubspace E D ⊓ (cyclicSubspace E D)ᗮ
lemma svmSubspace_def : svmSubspace E D = activeSubspace E D ⊓ (cyclicSubspace E D)ᗮ := rfl
/-- The cyclic subspace `cyclicSubspace E D` is contained in `activeSubspace E D`. -/
theorem cyclicSubspace_le_activeSubspace : cyclicSubspace E D ≤ activeSubspace E D := by
  have hwalk {k i j : Fin K} (hij : ReflTransGen (tpg D k).Adj i j) :
      tokenPairMat E i j k ∈ activeSubspace E D := by
    induction hij with
    | refl => simp
    | @tail x y _ hxy ih =>
      rw [← tokenPairMat_add_tokenPairMat E i x y k]
      exact (activeSubspace E D).add_mem ih (Submodule.subset_span ⟨k, x, y, hxy, rfl⟩)
  rw [cyclicSubspace_def, Submodule.span_le]
  rintro _ ⟨k, i, j, hscc, rfl⟩; exact hwalk (Digraph.toSCC_eq_iff.mp hscc.2).1
variable {D}
lemma tokenPairMat_mem_cyclicSubspace {k i j : Fin K} (h : SameSCC D k i j) :
    tokenPairMat E i j k ∈ cyclicSubspace E D := Submodule.subset_span ⟨k, i, j, h, rfl⟩
lemma tokenPairMat_mem_activeSubspace {k i j : Fin K} (h : (tpg D k).Adj i j) :
    tokenPairMat E i j k ∈ activeSubspace E D := Submodule.subset_span ⟨k, i, j, h, rfl⟩
lemma tokenPairMat_mem_cyclicSubspace_of_toSCC_eq {k i j : Fin K}
    (h : (tpg D k).toSCC i = (tpg D k).toSCC j) : tokenPairMat E i j k ∈ cyclicSubspace E D := by
  rcases (by by_cases hij : i = j <;> simp [SameSCC, hij] :
      (tpg D k).toSCC i = (tpg D k).toSCC j ↔ i = j ∨ SameSCC D k i j).mp h with rfl | hscc
  exacts [by simp, tokenPairMat_mem_cyclicSubspace E hscc]
variable {E} {W : Matrix (Fin d) (Fin d) ℝ}
@[simp, grind =] lemma sameSCC_iff {k i j : Fin K} :
    SameSCC D k i j ↔ i ≠ j ∧ (tpg D k).toSCC i = (tpg D k).toSCC j := Iff.rfl
lemma SameSCC.symm {k i j : Fin K} (h : SameSCC D k i j) : SameSCC D k j i := ⟨h.1.symm, h.2.symm⟩
lemma toSCC_tpg_eq_iff {k i j : Fin K} :
    (tpg D k).toSCC i = (tpg D k).toSCC j ↔ i = j ∨ SameSCC D k i j := by
  by_cases hij : i = j <;> simp [SameSCC, hij]
@[simp, grind =] lemma strictPriority_iff {k i j : Fin K} :
    StrictPriority D k i j ↔ (tpg D k).Adj i j ∧ ¬ ReflTransGen (tpg D k).Adj j i := Iff.rfl
lemma sameSCC_or_strictPriority_of_adj {k i j : Fin K} (hadj : (tpg D k).Adj i j) :
    SameSCC D k i j ∨ StrictPriority D k i j := by
  by_cases hji : ReflTransGen (tpg D k).Adj j i
  exacts [.inl ⟨hadj.1, Digraph.toSCC_eq_iff.mpr ⟨.single hadj, hji⟩⟩, .inr ⟨hadj, hji⟩]
lemma StrictPriority.toSCC_lt {k i j : Fin K} (h : StrictPriority D k i j) :
    (tpg D k).toSCC i < (tpg D k).toSCC j :=
  lt_of_le_of_ne (Digraph.toSCC_le_of_adj h.1) fun heq ↦ h.2 (Digraph.toSCC_eq_iff.mp heq).2
/-- Characterization of `(cyclicSubspace E D)ᗮ` by vanishing on all `SameSCC` pairs. -/
theorem mem_orthogonal_cyclicSubspace_iff : W ∈ (cyclicSubspace E D)ᗮ ↔
    ∀ k i j : Fin K, SameSCC D k i j → dotProduct (E i - E j) (W.mulVec (E k)) = 0 := by
  refine ⟨fun hW k i j hscc ↦ ?_, fun h M hM ↦ ?_⟩
  · simpa using (Submodule.mem_orthogonal _ _).mp hW _ (tokenPairMat_mem_cyclicSubspace E hscc)
  · have hle : cyclicSubspace E D ≤ (ℝ ∙ W)ᗮ := by
      rw [cyclicSubspace_def, Submodule.span_le]; rintro _ ⟨k, i, j, hscc, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left]
      simpa using h k i j hscc
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (hle hM)
lemma mem_orthogonal_cyclicSubspace_iff_toSCC_eq : W ∈ (cyclicSubspace E D)ᗮ ↔
    ∀ k i j : Fin K, (tpg D k).toSCC i = (tpg D k).toSCC j →
      dotProduct (E i) (W.mulVec (E k)) = dotProduct (E j) (W.mulVec (E k)) := by
  rw [mem_orthogonal_cyclicSubspace_iff]; refine ⟨fun h k i j heq ↦ ?_, fun h k i j hscc ↦ ?_⟩
  · rcases toSCC_tpg_eq_iff.mp heq with rfl | hscc
    exacts [rfl, sub_eq_zero.mp (by rw [← sub_dotProduct]; exact h k i j hscc)]
  · rw [sub_dotProduct, sub_eq_zero]; exact h k i j hscc.2
end TPGAndSubspaces

/-! ### 3. Graph-SVM, full-row-rank feasibility, unique minimizer, and acyclic specialization -/
section GraphSVM
variable {n K d : ℕ}
private lemma min_norm_iff_forall_norm_sq_le_inner {S : Set (Matrix (Fin d) (Fin d) ℝ)}
    {W : Matrix (Fin d) (Fin d) ℝ} (hconv : Convex ℝ S) (hW : W ∈ S) :
    (∀ W' ∈ S, ‖W‖ ≤ ‖W'‖) ↔ ∀ W' ∈ S, ‖W‖ ^ 2 ≤ ⟪W, W'⟫_ℝ := by
  refine ⟨fun hmin W' hW' ↦ ?_, fun hvi W' hW' ↦ ?_⟩
  · by_contra hlt; push Not at hlt; set q : ℝ := ‖W‖ ^ 2 - ⟪W, W'⟫_ℝ; set D2 : ℝ := ‖W' - W‖ ^ 2 + 1
    have hD2 : 0 < D2 := by positivity
    set t : ℝ := min 1 (q / D2); have ht0 : 0 < t := lt_min zero_lt_one (div_pos (by linarith) hD2)
    have hle : ‖W‖ ^ 2 ≤ ‖W + t • (W' - W)‖ ^ 2 := by
      rw [show W + t • (W' - W) = (1 - t) • W + t • W' by rw [sub_smul, one_smul, smul_sub]; abel]
      exact pow_le_pow_left₀ (norm_nonneg _)
        (hmin _ (hconv hW hW' (sub_nonneg.mpr (min_le_left _ _)) ht0.le (sub_add_cancel 1 t))) 2
    rw [norm_add_sq_real, inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq,
      norm_smul, Real.norm_eq_abs, abs_of_pos ht0, mul_pow] at hle
    have htD : t * ‖W' - W‖ ^ 2 ≤ q := (mul_le_mul_of_nonneg_left (by simp [D2]) ht0.le).trans
      ((le_div_iff₀ hD2).mp (min_le_right 1 (q / D2)))
    nlinarith [mul_le_mul_of_nonneg_left htD ht0.le]
  · by_cases h0 : ‖W‖ = 0
    · rw [h0]; exact norm_nonneg W'
    · nlinarith [lt_of_le_of_ne (norm_nonneg W) (Ne.symm h0), hvi W' hW', real_inner_le_norm W W']
private lemma existsUnique_min_norm_of_isClosed_convex {S : Set (Matrix (Fin d) (Fin d) ℝ)}
    (hclosed : IsClosed S) (hconv : Convex ℝ S) (hne : S.Nonempty) :
    ∃! W : Matrix (Fin d) (Fin d) ℝ, W ∈ S ∧ ∀ W' ∈ S, ‖W‖ ≤ ‖W'‖ := by
  obtain ⟨W₀, hW₀⟩ := hne; obtain ⟨W, ⟨hWS, _⟩, hminB⟩ :=
    ((isCompact_closedBall (0 : Matrix (Fin d) (Fin d) ℝ) ‖W₀‖).inter_left hclosed).exists_isMinOn
      ⟨W₀, hW₀, by simp⟩ continuous_norm.continuousOn
  have hmin : ∀ W' ∈ S, ‖W‖ ≤ ‖W'‖ := fun W' hW' ↦ by
    by_cases hle : ‖W'‖ ≤ ‖W₀‖
    exacts [hminB ⟨hW', by simpa using hle⟩, (hminB ⟨hW₀, by simp⟩).trans (le_of_not_ge hle)]
  have hvi := (min_norm_iff_forall_norm_sq_le_inner hconv hWS).mp hmin
  refine ⟨W, ⟨hWS, hmin⟩, fun W₂ ⟨hW₂, hmin₂⟩ ↦ sub_eq_zero.mp <| norm_eq_zero.mp <|
    le_antisymm ?_ (norm_nonneg _)⟩
  have hvi₂ := (min_norm_iff_forall_norm_sq_le_inner hconv hW₂).mp hmin₂
  have hsub : ‖W₂ - W‖ ^ 2 ≤ 0 := by
    rw [norm_sub_sq_real]; have hA := hvi W₂ hW₂; rw [real_inner_comm] at hA; linarith [hvi₂ W hWS]
  nlinarith [norm_nonneg (W₂ - W)]
variable (E : Matrix (Fin K) (Fin d) ℝ) (D : Dataset n K)
/-- Feasibility predicate for Graph-SVM across all $k \in [K]$. -/
def IsGraphSVMFeasible (W : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  (∀ k i j : Fin K, SameSCC D k i j → dotProduct (E i - E j) (W.mulVec (E k)) = 0) ∧
    (∀ k i j : Fin K, StrictPriority D k i j → 1 ≤ dotProduct (E i - E j) (W.mulVec (E k)))
/-- `IsGraphSVMSol E D W` states that `W` minimizes `‖W‖` over `IsGraphSVMFeasible E D`. -/
def IsGraphSVMSol (W : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  IsGraphSVMFeasible E D W ∧ ∀ W', IsGraphSVMFeasible E D W' → ‖W‖ ≤ ‖W'‖
/-- Feasibility predicate for Acyc-SVM. -/
def IsAcycSVMFeasible (W : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∀ k i j : Fin K, StrictPriority D k i j → 1 ≤ dotProduct (E i - E j) (W.mulVec (E k))
/-- Optimality predicate for Acyc-SVM. -/
def IsAcycSVMSol (W : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  IsAcycSVMFeasible E D W ∧ ∀ W', IsAcycSVMFeasible E D W' → ‖W‖ ≤ ‖W'‖
private lemma isClosed_setOf_isAcycSVMFeasible :
    IsClosed {W : Matrix (Fin d) (Fin d) ℝ | IsAcycSVMFeasible E D W} := by
  simp only [IsAcycSVMFeasible, Set.ofPred_forall, ← inner_tokenPairMat_left]
  exact isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
    isClosed_iInter fun _ ↦ isClosed_le continuous_const (continuous_const.inner continuous_id)
private lemma convex_setOf_isAcycSVMFeasible :
    Convex ℝ {W : Matrix (Fin d) (Fin d) ℝ | IsAcycSVMFeasible E D W} := by
  intro W₁ h₁ W₂ h₂ a b ha hb hab k i j hsp
  rw [← inner_tokenPairMat_left, inner_add_right, inner_smul_right, inner_smul_right,
    inner_tokenPairMat_left, inner_tokenPairMat_left]; nlinarith [h₁ k i j hsp, h₂ k i j hsp]
lemma isClosed_setOf_isGraphSVMFeasible :
    IsClosed {W : Matrix (Fin d) (Fin d) ℝ | IsGraphSVMFeasible E D W} := by
  simp only [IsGraphSVMFeasible, Set.ofPred_and, ← mem_orthogonal_cyclicSubspace_iff]
  exact (cyclicSubspace E D)ᗮ.isClosed_of_finiteDimensional.inter
    (isClosed_setOf_isAcycSVMFeasible E D)
lemma convex_setOf_isGraphSVMFeasible :
    Convex ℝ {W : Matrix (Fin d) (Fin d) ℝ | IsGraphSVMFeasible E D W} := by
  simp only [IsGraphSVMFeasible, Set.ofPred_and, ← mem_orthogonal_cyclicSubspace_iff]
  exact (cyclicSubspace E D)ᗮ.convex.inter (convex_setOf_isAcycSVMFeasible E D)
variable {E D} {W W' : Matrix (Fin d) (Fin d) ℝ}
@[simp, grind =] lemma isGraphSVMFeasible_iff : IsGraphSVMFeasible E D W ↔
    (∀ k i j : Fin K, SameSCC D k i j → dotProduct (E i - E j) (W.mulVec (E k)) = 0) ∧
      (∀ k i j : Fin K, StrictPriority D k i j →
        1 ≤ dotProduct (E i - E j) (W.mulVec (E k))) := Iff.rfl
lemma IsGraphSVMFeasible.mem_orthogonal_cyclicSubspace (hW : IsGraphSVMFeasible E D W) :
    W ∈ (cyclicSubspace E D)ᗮ := mem_orthogonal_cyclicSubspace_iff.mpr hW.1
@[simp, grind =] lemma isGraphSVMSol_iff : IsGraphSVMSol E D W ↔
    IsGraphSVMFeasible E D W ∧ ∀ W', IsGraphSVMFeasible E D W' → ‖W‖ ≤ ‖W'‖ := Iff.rfl
lemma exists_matrix_dotProduct_mulVec_eq (hE : LinearIndependent ℝ E) (M : Fin K → Fin K → ℝ) :
    ∃ W : Matrix (Fin d) (Fin d) ℝ, ∀ i k : Fin K, dotProduct (E i) (W.mulVec (E k)) = M i k := by
  let f : (Fin K → ℝ) →ₗ[ℝ] (Fin d → ℝ) := Fintype.linearCombination ℝ fun i ↦ E i
  obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective ((Submodule.eq_bot_iff _).mpr fun v hv ↦
    funext (Fintype.linearIndependent_iff.mp (show LinearIndependent ℝ fun i ↦ E i from hE) v hv))
  let C : Matrix (Fin K) (Fin d) ℝ := Matrix.of fun p a ↦ g (Pi.single a 1) p
  have hC (i : Fin K) : C.mulVec (E i) = Pi.single i 1 := by
    have hfi : f (Pi.single i 1) = E i := by simp [f]
    have hgi : g (E i) = Pi.single i 1 := by
      simpa [hfi] using LinearMap.congr_fun hg (Pi.single i 1)
    ext p; rw [← hgi]; conv_rhs => rw [show E i = ∑ a : Fin d, E i a • Pi.single a (1 : ℝ) by
      ext a; simp [Pi.single_apply]]
    simp [C, Matrix.mulVec, dotProduct, map_sum, map_smul, Finset.sum_apply, mul_comm]
  refine ⟨Cᵀ * Matrix.of M * C, fun i k ↦ ?_⟩
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
    ← Matrix.mulVec_mulVec, hC i, hC k]; simp
/-- Full-row-rank feasibility of Graph-SVM. -/
theorem isGraphSVMFeasible_of_linearIndependent (hE : LinearIndependent ℝ E) (D : Dataset n K) :
    ∃ W : Matrix (Fin d) (Fin d) ℝ, IsGraphSVMFeasible E D W := by
  choose e he using fun k : Fin K ↦ (tpg D k).exists_scc_equiv_fin_anti
  obtain ⟨W, hW⟩ := exists_matrix_dotProduct_mulVec_eq hE
    (fun i k ↦ ((e k ((tpg D k).toSCC i) : ℕ) : ℝ))
  refine ⟨W, fun k i j hscc ↦ by rw [sub_dotProduct, hW i k, hW j k, hscc.2, sub_self],
    fun k i j hsp ↦ ?_⟩
  have hreal : ((e k ((tpg D k).toSCC j) : ℕ) : ℝ) + 1 ≤ ((e k ((tpg D k).toSCC i) : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt ((he k).2.1 hsp.toSCC_lt)
  rw [sub_dotProduct, hW i k, hW j k]; linarith
lemma isGraphSVMSol_iff_forall_norm_sq_le_inner : IsGraphSVMSol E D W ↔
    IsGraphSVMFeasible E D W ∧ ∀ W', IsGraphSVMFeasible E D W' → ‖W‖ ^ 2 ≤ ⟪W, W'⟫_ℝ :=
  and_congr_right fun hW ↦
    min_norm_iff_forall_norm_sq_le_inner (convex_setOf_isGraphSVMFeasible E D) hW
/-- Whenever Graph-SVM is feasible, it admits a unique minimum-Frobenius-norm solution. -/
theorem existsUnique_isGraphSVMSol (h : ∃ W, IsGraphSVMFeasible E D W) :
    ∃! W : Matrix (Fin d) (Fin d) ℝ, IsGraphSVMSol E D W := existsUnique_min_norm_of_isClosed_convex
  (isClosed_setOf_isGraphSVMFeasible E D) (convex_setOf_isGraphSVMFeasible E D) h
lemma existsUnique_isAcycSVMSol (h : ∃ W, IsAcycSVMFeasible E D W) :
    ∃! W : Matrix (Fin d) (Fin d) ℝ, IsAcycSVMSol E D W := existsUnique_min_norm_of_isClosed_convex
  (isClosed_setOf_isAcycSVMFeasible E D) (convex_setOf_isAcycSVMFeasible E D) h
variable (E D) in
/-- Canonical Graph-SVM solution $W^{\mathrm{mm}}$, returning `0` when infeasible. -/
noncomputable def graphSVMSol : Matrix (Fin d) (Fin d) ℝ := by
  classical exact if h : ∃ W, IsGraphSVMFeasible E D W then (existsUnique_isGraphSVMSol h).choose
    else 0
variable (E D) in
/-- Canonical Acyc-SVM solution, returning `0` when infeasible. -/
noncomputable def acycSVMSol : Matrix (Fin d) (Fin d) ℝ := by
  classical exact if h : ∃ W, IsAcycSVMFeasible E D W then (existsUnique_isAcycSVMSol h).choose
    else 0
lemma isGraphSVMSol_graphSVMSol (h : ∃ W, IsGraphSVMFeasible E D W) :
    IsGraphSVMSol E D (graphSVMSol E D) := by
  classical simp only [graphSVMSol]; split_ifs; exact (existsUnique_isGraphSVMSol h).choose_spec.1
lemma isGraphSVMFeasible_graphSVMSol (h : ∃ W, IsGraphSVMFeasible E D W) :
    IsGraphSVMFeasible E D (graphSVMSol E D) := (isGraphSVMSol_graphSVMSol h).1
lemma eq_graphSVMSol_of_isGraphSVMSol (hW : IsGraphSVMSol E D W) : W = graphSVMSol E D := by
  classical
  have h : ∃ W', IsGraphSVMFeasible E D W' := ⟨W, hW.1⟩
  simp only [graphSVMSol]; split_ifs; exact (existsUnique_isGraphSVMSol h).choose_spec.2 W hW
/-- Variational inequality `‖graphSVMSol E D‖ ^ 2 ≤ ⟪graphSVMSol E D, W'⟫_ℝ` on feasible `W'`. -/
theorem real_inner_graphSVMSol_le (hW' : IsGraphSVMFeasible E D W') :
    ‖graphSVMSol E D‖ ^ 2 ≤ ⟪graphSVMSol E D, W'⟫_ℝ :=
  (isGraphSVMSol_iff_forall_norm_sq_le_inner.mp (isGraphSVMSol_graphSVMSol ⟨W', hW'⟩)).2 W' hW'
lemma norm_graphSVMSol_le (hW' : IsGraphSVMFeasible E D W') : ‖graphSVMSol E D‖ ≤ ‖W'‖ :=
  (isGraphSVMSol_graphSVMSol ⟨W', hW'⟩).2 W' hW'
private lemma graphSVMSol_of_not_exists (h : ¬ ∃ W, IsGraphSVMFeasible E D W) :
    graphSVMSol E D = 0 := by classical simp only [graphSVMSol]; split_ifs; rfl
lemma graphSVMSol_eq_zero_iff (h : ∃ W, IsGraphSVMFeasible E D W) :
    graphSVMSol E D = 0 ↔ ∀ k i j : Fin K, ¬ StrictPriority D k i j := by
  refine ⟨fun h0 k i j hsp ↦ ?_, fun hno ↦ ?_⟩
  · have h1 := (isGraphSVMFeasible_graphSVMSol h).2 k i j hsp; simp [h0] at h1; linarith
  · symm; exact eq_graphSVMSol_of_isGraphSVMSol
      ⟨⟨fun _ _ _ _ ↦ by simp, fun k i j hsp ↦ (hno k i j hsp).elim⟩, fun _ _ ↦ by simp⟩
/-- Any distinct `W' ∈ (cyclicSubspace E D)ᗮ` with `‖W'‖ ≤ ‖graphSVMSol E D‖` violates a margin. -/
theorem exists_strictPriority_lt_one_of_norm_le (hW' : W' ∈ (cyclicSubspace E D)ᗮ)
    (hnorm : ‖W'‖ ≤ ‖graphSVMSol E D‖) (hne : W' ≠ graphSVMSol E D) :
    ∃ k i j : Fin K, StrictPriority D k i j ∧ dotProduct (E i - E j) (W'.mulVec (E k)) < 1 := by
  by_contra hall; push Not at hall
  exact hne <| eq_graphSVMSol_of_isGraphSVMSol ⟨⟨mem_orthogonal_cyclicSubspace_iff.mp hW', hall⟩,
    fun _ hW'' ↦ hnorm.trans (norm_graphSVMSol_le hW'')⟩
/-- A dataset `D` is acyclic if every token-priority graph `tpg D k` is acyclic. -/
def IsAcyclicDataset (D : Dataset n K) : Prop := ∀ k : Fin K, (tpg D k).IsAcyclic
@[simp, grind =] lemma isAcyclicDataset_iff :
    IsAcyclicDataset D ↔ ∀ k : Fin K, (tpg D k).IsAcyclic := Iff.rfl
lemma isAcyclicDataset_iff_forall_not_sameSCC :
    IsAcyclicDataset D ↔ ∀ k i j : Fin K, ¬ SameSCC D k i j := by
  refine ⟨fun hD k i j hscc ↦ hscc.1 ?_, fun hno k v hv ↦ ?_⟩
  · obtain ⟨hij, hji⟩ := Digraph.toSCC_eq_iff.mp hscc.2; exact (hD k).eq_of_reflTransGen hij hji
  · obtain ⟨w, hadj, hwv⟩ := TransGen.head'_iff.mp hv
    exact hno k v w ⟨hadj.1, Digraph.toSCC_eq_iff.mpr ⟨.single hadj, hwv⟩⟩
lemma strictPriority_iff_adj_of_isAcyclicDataset (hD : IsAcyclicDataset D) (k i j : Fin K) :
    StrictPriority D k i j ↔ (tpg D k).Adj i j :=
  ⟨fun h ↦ h.1, fun hadj ↦ ⟨hadj, fun hji ↦ isAcyclicDataset_iff_forall_not_sameSCC.mp hD k i j
    ⟨hadj.1, Digraph.toSCC_eq_iff.mpr ⟨.single hadj, hji⟩⟩⟩⟩
@[simp, grind =] lemma isAcycSVMFeasible_iff : IsAcycSVMFeasible E D W ↔
    ∀ k i j : Fin K, StrictPriority D k i j → 1 ≤ dotProduct (E i - E j) (W.mulVec (E k)) := Iff.rfl
@[simp, grind =] lemma isAcycSVMSol_iff : IsAcycSVMSol E D W ↔
    IsAcycSVMFeasible E D W ∧ ∀ W', IsAcycSVMFeasible E D W' → ‖W‖ ≤ ‖W'‖ := Iff.rfl
lemma isAcycSVMSol_acycSVMSol (h : ∃ W, IsAcycSVMFeasible E D W) :
    IsAcycSVMSol E D (acycSVMSol E D) := by
  classical simp only [acycSVMSol]; split_ifs; exact (existsUnique_isAcycSVMSol h).choose_spec.1
lemma eq_acycSVMSol_of_isAcycSVMSol (hW : IsAcycSVMSol E D W) : W = acycSVMSol E D := by
  classical
  have h : ∃ W', IsAcycSVMFeasible E D W' := ⟨W, hW.1⟩
  simp only [acycSVMSol]; split_ifs; exact (existsUnique_isAcycSVMSol h).choose_spec.2 W hW
variable (E)
lemma cyclicSubspace_eq_bot_of_isAcyclicDataset (hD : IsAcyclicDataset D) :
    cyclicSubspace E D = ⊥ := by
  rw [cyclicSubspace_def, Submodule.span_eq_bot]; rintro _ ⟨k, i, j, hscc, rfl⟩
  exact (isAcyclicDataset_iff_forall_not_sameSCC.mp hD k i j hscc).elim
lemma isAcycSVMFeasible_iff_isGraphSVMFeasible (hD : IsAcyclicDataset D)
    (W : Matrix (Fin d) (Fin d) ℝ) : IsAcycSVMFeasible E D W ↔ IsGraphSVMFeasible E D W :=
  ⟨fun h ↦ ⟨fun k i j hscc ↦ (isAcyclicDataset_iff_forall_not_sameSCC.mp hD k i j hscc).elim, h⟩,
    fun h ↦ h.2⟩
lemma isAcycSVMSol_iff_isGraphSVMSol (hD : IsAcyclicDataset D) (W : Matrix (Fin d) (Fin d) ℝ) :
    IsAcycSVMSol E D W ↔ IsGraphSVMSol E D W := by
  simp only [IsAcycSVMSol, IsGraphSVMSol, isAcycSVMFeasible_iff_isGraphSVMFeasible E hD]
/-- For an acyclic dataset, `acycSVMSol E D` coincides with `graphSVMSol E D`. -/
theorem acycSVMSol_eq_graphSVMSol (hD : IsAcyclicDataset D) : acycSVMSol E D = graphSVMSol E D := by
  classical
  by_cases h : ∃ W, IsGraphSVMFeasible E D W
  · obtain ⟨W, hW⟩ := h; exact eq_graphSVMSol_of_isGraphSVMSol
      ((isAcycSVMSol_iff_isGraphSVMSol E hD _).mp
        (isAcycSVMSol_acycSVMSol ⟨W, (isAcycSVMFeasible_iff_isGraphSVMFeasible E hD W).mpr hW⟩))
  · have h' : ¬ ∃ W, IsAcycSVMFeasible E D W := fun ⟨W, hW⟩ ↦
      h ⟨W, (isAcycSVMFeasible_iff_isGraphSVMFeasible E hD W).mp hW⟩
    rw [graphSVMSol_of_not_exists h]; simp only [acycSVMSol]; split_ifs; rfl
variable (D)
lemma graphSVMSol_mem_orthogonal_cyclicSubspace : graphSVMSol E D ∈ (cyclicSubspace E D)ᗮ := by
  by_cases h : ∃ W, IsGraphSVMFeasible E D W
  · exact (isGraphSVMFeasible_graphSVMSol h).mem_orthogonal_cyclicSubspace
  · rw [graphSVMSol_of_not_exists h]; exact Submodule.zero_mem _
/-- `graphSVMSol E D` always lies in `svmSubspace E D`. -/
theorem graphSVMSol_mem_svmSubspace : graphSVMSol E D ∈ svmSubspace E D := by
  refine Submodule.mem_inf.mpr ⟨?_, graphSVMSol_mem_orthogonal_cyclicSubspace E D⟩
  by_cases h : ∃ W, IsGraphSVMFeasible E D W
  · set W := graphSVMSol E D; let P := (activeSubspace E D).starProjection W
    have hPW_orth : W - P ∈ (activeSubspace E D)ᗮ := Submodule.sub_starProjection_mem_orthogonal W
    have heq (i j k : Fin K) (hM : tokenPairMat E i j k ∈ activeSubspace E D) :
        dotProduct (E i - E j) (P.mulVec (E k)) = dotProduct (E i - E j) (W.mulVec (E k)) := by
      have h0 := (Submodule.mem_orthogonal _ _).mp hPW_orth _ hM
      rw [inner_sub_right, inner_tokenPairMat_left, inner_tokenPairMat_left, sub_eq_zero] at h0
      exact h0.symm
    have hfeasW := isGraphSVMFeasible_graphSVMSol h
    have hfeasP : IsGraphSVMFeasible E D P := ⟨fun k i j hscc ↦ by
        rw [heq _ _ _ (cyclicSubspace_le_activeSubspace E D
          (tokenPairMat_mem_cyclicSubspace E hscc))]; exact hfeasW.1 k i j hscc, fun k i j hsp ↦ by
        rw [heq _ _ _ (tokenPairMat_mem_activeSubspace E hsp.1)]; exact hfeasW.2 k i j hsp⟩
    have horth := (Submodule.mem_orthogonal _ _).mp hPW_orth P
      (Submodule.starProjection_apply_mem _ W); have hpyth : ‖W‖ ^ 2 = ‖P‖ ^ 2 + ‖W - P‖ ^ 2 := by
      conv_lhs => rw [show W = P + (W - P) from (add_sub_cancel P W).symm]
      rw [norm_add_sq_real, horth]; ring
    have hWP : W = P := sub_eq_zero.mp <| norm_eq_zero.mp <| le_antisymm
      (by nlinarith [pow_le_pow_left₀ (norm_nonneg _) (norm_graphSVMSol_le hfeasP) 2,
        norm_nonneg (W - P)]) (norm_nonneg _)
    rw [hWP]; exact Submodule.starProjection_apply_mem _ W
  · rw [graphSVMSol_of_not_exists h]; exact Submodule.zero_mem _
end GraphSVM
/-! ### 4. Head/realizability assumptions and attention-positivity pseudo-TPGs -/
section AssumptionsAndPseudoTPG
variable {n K d : ℕ} (E : Matrix (Fin K) (Fin d) ℝ) (c : Fin K → Fin d → ℝ)
  {W : Matrix (Fin d) (Fin d) ℝ} {D : Dataset n K}
/-- Aligned prediction head condition ($c_y^\top e_y = 1$ and $c_y^\top e_k = 0$ for $k \ne y$). -/
def IsAlignedHead : Prop := ∀ y k : Fin K, dotProduct (c y) (E k) = if k = y then 1 else 0
/-- Relaxed strict-argmax prediction head ($\arg\max_{k \in [K]} c_y^\top e_k = y$ uniquely). -/
def IsStrictMaxHead : Prop := ∀ y k : Fin K, k ≠ y → dotProduct (c y) (E k) < dotProduct (c y) (E y)
variable {E c}
@[simp, grind =] lemma isAlignedHead_iff :
    IsAlignedHead E c ↔ ∀ y k : Fin K, dotProduct (c y) (E k) = if k = y then 1 else 0 := Iff.rfl
/-- Under `IsAlignedHead E c`, the vocabulary embeddings `E` are linearly independent. -/
theorem IsAlignedHead.linearIndependent (h : IsAlignedHead E c) : LinearIndependent ℝ E := by
  change LinearIndependent ℝ (fun i ↦ E i); refine Fintype.linearIndependent_iff.mpr fun g hg k ↦ ?_
  have hdot : dotProduct (c k) (∑ i : Fin K, g i • E i) = 0 := by rw [hg, dotProduct_zero]
  simpa [dotProduct_sum, dotProduct_smul, smul_eq_mul, h k] using hdot
lemma IsAlignedHead.card_le (h : IsAlignedHead E c) : K ≤ d := by
  simpa [Module.finrank_fin_fun] using h.linearIndependent.fintype_card_le_finrank
lemma IsAlignedHead.exists_isGraphSVMFeasible (h : IsAlignedHead E c) (D : Dataset n K) :
    ∃ W, IsGraphSVMFeasible E D W := isGraphSVMFeasible_of_linearIndependent h.linearIndependent D
lemma IsAlignedHead.sampleScore_eq_sum_filter (h : IsAlignedHead E c)
    (W : Matrix (Fin d) (Fin d) ℝ) (s : Sample K) : sampleScore E c W s =
      ∑ t ∈ Finset.univ.filter (fun t : Fin s.len ↦ s.tokens t = s.label), attnProb E W s t := by
  rw [sampleScore_eq_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun t _ ↦ ?_; rw [h s.label (s.tokens t)]; split_ifs <;> ring
/-- Label realizability: every sample in `D` contains its target label token in `tokens`. -/
def IsRealizable (D : Dataset n K) : Prop := ∀ i : Fin n, ∃ t, (D i).tokens t = (D i).label
@[simp, grind =] lemma isRealizable_iff :
    IsRealizable D ↔ ∀ i : Fin n, ∃ t, (D i).tokens t = (D i).label := Iff.rfl
/-- Under `IsAlignedHead`, any sample missing its label token has `sampleScore = 0`. -/
theorem sampleScore_eq_zero_of_forall_tokens_ne (hc : IsAlignedHead E c)
    (W : Matrix (Fin d) (Fin d) ℝ) {s : Sample K} (hs : ∀ t, s.tokens t ≠ s.label) :
    sampleScore E c W s = 0 := by
  rw [hc.sampleScore_eq_sum_filter]
  exact Finset.sum_eq_zero fun t ht ↦ (hs t (Finset.mem_filter.mp ht).2).elim
/-- Under `IsAlignedHead`, any sample missing its label token contributes zero loss gradient. -/
theorem gradient_comp_sampleScore_eq_zero_of_forall_tokens_ne (hc : IsAlignedHead E c) (ℓ : ℝ → ℝ)
    {s : Sample K} (hs : ∀ t, s.tokens t ≠ s.label) (W : Matrix (Fin d) (Fin d) ℝ) :
    gradient (fun W' : Matrix (Fin d) (Fin d) ℝ ↦ ℓ (sampleScore E c W' s)) W = 0 := by
  have hc0 : (fun W' ↦ ℓ (sampleScore E c W' s)) = Function.const _ (ℓ 0) :=
    funext fun _ ↦ by rw [sampleScore_eq_zero_of_forall_tokens_ne hc _ hs]; rfl
  rw [hc0, gradient_const]
@[simp, grind =] lemma isStrictMaxHead_iff : IsStrictMaxHead E c ↔
    ∀ y k : Fin K, k ≠ y → dotProduct (c y) (E k) < dotProduct (c y) (E y) := Iff.rfl
lemma IsAlignedHead.isStrictMaxHead (h : IsAlignedHead E c) : IsStrictMaxHead E c :=
  fun y k hky ↦ by simp [h y k, h y y, hky]
variable (E W D)
/-- Pseudo-TPG family induced by a per-sample token-selection predicate `sel`. -/
def pseudoTPGFromSelector (sel : ∀ i : Fin n, Fin (D i).len → Prop) (k : Fin K) :
    Digraph (Fin K) where
  Adj a b := a ≠ b ∧ ∃ i : Fin n, (D i).lastToken = k ∧
    ∃ t₁ t₂, sel i t₁ ∧ (D i).tokens t₁ = a ∧ (D i).tokens t₂ = b
@[simp, grind =] lemma pseudoTPGFromSelector_adj (sel : ∀ i : Fin n, Fin (D i).len → Prop)
    (k a b : Fin K) : (pseudoTPGFromSelector D sel k).Adj a b ↔ a ≠ b ∧ ∃ i : Fin n,
      (D i).lastToken = k ∧ ∃ t₁ t₂, sel i t₁ ∧ (D i).tokens t₁ = a ∧ (D i).tokens t₂ = b := Iff.rfl
/-- Attention-positivity pseudo-TPGs associated with weight matrix `W`. -/
def pseudoTPG : Fin K → Digraph (Fin K) :=
  pseudoTPGFromSelector D (fun i t ↦ 0 < attnProb E W (D i) t)
lemma pseudoTPG_def : pseudoTPG E W D =
    pseudoTPGFromSelector D (fun i t ↦ 0 < attnProb E W (D i) t) := rfl
variable {E W D}
/-- Under `IsRealizable D`, selecting ground-truth label positions recovers `tpg D`. -/
theorem pseudoTPGFromSelector_tokens_eq_label (hD : IsRealizable D) :
    pseudoTPGFromSelector D (fun i t ↦ (D i).tokens t = (D i).label) = tpg D := by
  ext k a b; simp only [pseudoTPGFromSelector_adj, tpg_adj]
  refine and_congr_right fun _ ↦ exists_congr fun i ↦ and_congr_right fun _ ↦ ?_
  exact ⟨by rintro ⟨_, t₂, hlbl, rfl, rfl⟩; exact ⟨hlbl.symm, t₂, rfl⟩,
    by rintro ⟨rfl, t₂, rfl⟩; obtain ⟨t₁, ht₁⟩ := hD i; exact ⟨t₁, t₂, ht₁, ht₁, rfl⟩⟩
end AssumptionsAndPseudoTPG
end Papers.arxiv_2403_08081
