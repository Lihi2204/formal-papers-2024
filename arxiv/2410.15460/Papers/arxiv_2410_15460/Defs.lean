module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shahrad Mohammadzadeh, Juan David Guerra,
   Marco Bonizzato, Reihaneh Rabbany, Golnoosh Farnadi, "Hallucination Detox: Sensitivity
   Dropout (SenD) for Large Language Model Training", arXiv:2410.15460 (v5),
   https://arxiv.org/abs/2410.15460, DOI: https://doi.org/10.18653/v1/2025.acl-long.276.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.Analysis.Matrix.SpectralMeasure.Basic
public import TauCeti.Data.Fin.Tuple.OrderStatistic

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Core Definitions, Trace-Log Lemma, and Spectral Density Proposition

Core definitions from Section 3 of Mohammadzadeh et al. (`arXiv:2410.15460v5`): sentence
embedding vectors, inter-checkpoint net change, Sensitive Embedding Indices (SEIs), and
EigenScore, together with the matrix trace-logarithm identity and repaired spectral-density
integration identities.

## Main declarations

- `Papers.arxiv_2410_15460.sentenceEmbeddingVector`: Sentence embedding vector.
- `Papers.arxiv_2410_15460.netChange`: Inter-checkpoint net change.
- `Papers.arxiv_2410_15460.variabilityScore`, `sensitiveIndices`: Total variability and
  Sensitive Embedding Indices.
- `Papers.arxiv_2410_15460.regularizedCovariance`, `eigenScore`: Regularized covariance matrix
  and EigenScore.
- `Papers.arxiv_2410_15460.trace_cfc_log_eq_sum_eigenvalues`: Matrix trace-log identity.
- `Papers.arxiv_2410_15460.integral_spectralMeasure_log_eq_eigenScore`: Repaired normalized
  DOS integral identity.
- `Papers.arxiv_2410_15460.f_integral_normalized_dos_counterexample`,
  `proposition_eigenscore_normalized_dos_counterexample`: Explicit counterexamples showing
  the missing `1 / N` factor under the normalized spectral measure.

## Source correspondence

Formalizes Section 3.1 (`definition:sentence_embedding_vector`, `definition:net_change_formula`,
`definition:sensitive_neurons`, `defintion:EigenScore`) and Section 3.2 (`lemma:mu_trace`,
`proposition:eigenscore`) of `main.tex` (`arXiv:2410.15460v5`).

## Formalization notes

Under the normalized spectral measure `\mu = N⁻¹ \sum \delta_{\lambda_i}` defined in
`main.tex:685`, `equation:f_integral` (`main.tex:692`) and `proposition:eigenscore`
(`main.tex:331`) omit the `1 / N` normalization factor (or equivalently use the unnormalized
counting spectral measure `N \cdot \mu`). Also `equation:4` (`main.tex:188`) writes `\arg\max`
on the top-`k%` thresholded set rather than the full top-`k%` subset. Counterexamples and sharp
repairs for both conventions are proved below.
-/

public section

namespace Papers.arxiv_2410_15460

open scoped Matrix BigOperators ENNReal
open Matrix MeasureTheory

section EmbeddingsAndSEI

/-- Sentence embedding vector `e_k = (1 / 2) * ((1 / m) * ∑ i, H_i + H_m)` obtained from a
penultimate-layer token activation matrix `H ∈ ℝ^{n × m}` with `m ≥ 1` tokens. -/
noncomputable def sentenceEmbeddingVector {n m : ℕ} [NeZero m]
    (H : Matrix (Fin n) (Fin m) ℝ) : Fin n → ℝ :=
  fun r ↦ (1 / 2 : ℝ) * (((m : ℝ)⁻¹ * ∑ i : Fin m, H r i) +
    H r ⟨m - 1, Nat.sub_lt (NeZero.pos m) Nat.one_pos⟩)

lemma sentenceEmbeddingVector_def {n m : ℕ} [NeZero m] (H : Matrix (Fin n) (Fin m) ℝ) :
    sentenceEmbeddingVector H = fun r ↦ (1 / 2 : ℝ) * (((m : ℝ)⁻¹ * ∑ i : Fin m, H r i) +
      H r ⟨m - 1, Nat.sub_lt (NeZero.pos m) Nat.one_pos⟩) := by
  rfl

@[simp]
lemma sentenceEmbeddingVector_apply {n m : ℕ} [NeZero m] (H : Matrix (Fin n) (Fin m) ℝ)
    (r : Fin n) :
    sentenceEmbeddingVector H r = (1 / 2 : ℝ) * (((m : ℝ)⁻¹ * ∑ i : Fin m, H r i) +
      H r ⟨m - 1, Nat.sub_lt (NeZero.pos m) Nat.one_pos⟩) := by
  rfl

/-- Sentence embedding vector extracted from the penultimate layer `L` of an `(L + 2)`-layer
token activation tensor (indexed `0, ..., L + 1`). -/
noncomputable def penultimateSentenceEmbedding {L n m : ℕ} [NeZero m]
    (layers : Fin (L + 2) → Matrix (Fin n) (Fin m) ℝ) : Fin n → ℝ :=
  sentenceEmbeddingVector (layers ⟨L, Nat.lt_succ_of_lt (Nat.lt_succ_self L)⟩)

lemma penultimateSentenceEmbedding_def {L n m : ℕ} [NeZero m]
    (layers : Fin (L + 2) → Matrix (Fin n) (Fin m) ℝ) :
    penultimateSentenceEmbedding layers =
      sentenceEmbeddingVector (layers ⟨L, Nat.lt_succ_of_lt (Nat.lt_succ_self L)⟩) := by
  rfl

/-- When every token in a sequence has identical activation `v`, the sentence embedding vector
equals `v`. -/
theorem sentenceEmbeddingVector_const {n m : ℕ} [NeZero m] (v : Fin n → ℝ) :
    sentenceEmbeddingVector (Matrix.of fun r (_ : Fin m) ↦ v r) = v := by
  ext r
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  simp [sentenceEmbeddingVector_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    hm]
  ring

/-- Inter-checkpoint net change `Δe_i^t = |e_i^t - e_i^{t-1}|` at checkpoint `t ≥ 1` and
embedding index `i`. -/
def netChange {ι : Type*} (e : ℕ → ι → ℝ) (t : ℕ) (i : ι) : ℝ :=
  |e t i - e (t - 1) i|

lemma netChange_def {ι : Type*} (e : ℕ → ι → ℝ) (t : ℕ) (i : ι) :
    netChange e t i = |e t i - e (t - 1) i| := by
  rfl

@[simp]
lemma netChange_apply {ι : Type*} (e : ℕ → ι → ℝ) (t : ℕ) (i : ι) :
    netChange e t i = |e t i - e (t - 1) i| := by
  rfl

theorem netChange_nonneg {ι : Type*} (e : ℕ → ι → ℝ) (t : ℕ) (i : ι) :
    0 ≤ netChange e t i :=
  abs_nonneg _

theorem netChange_eq_zero_of_eq {ι : Type*} {e : ℕ → ι → ℝ} {t : ℕ} (_ht : 1 ≤ t) {i : ι}
    (h : e t i = e (t - 1) i) : netChange e t i = 0 := by
  simp [netChange_apply, h]

/-- Empirical mean `(C : ℝ)⁻¹ * ∑ k, x k` of a length-`C` vector. -/
noncomputable def empiricalMean {C : ℕ} (x : Fin C → ℝ) : ℝ :=
  (C : ℝ)⁻¹ * ∑ k : Fin C, x k

lemma empiricalMean_def {C : ℕ} (x : Fin C → ℝ) :
    empiricalMean x = (C : ℝ)⁻¹ * ∑ k : Fin C, x k := by
  rfl

/-- Empirical variance `(C : ℝ)⁻¹ * ∑ k, (x k - empiricalMean x) ^ 2` of a length-`C` vector. -/
noncomputable def empiricalVariance {C : ℕ} (x : Fin C → ℝ) : ℝ :=
  (C : ℝ)⁻¹ * ∑ k : Fin C, (x k - empiricalMean x) ^ 2

lemma empiricalVariance_def {C : ℕ} (x : Fin C → ℝ) :
    empiricalVariance x = (C : ℝ)⁻¹ * ∑ k : Fin C, (x k - empiricalMean x) ^ 2 := by
  rfl

theorem empiricalVariance_nonneg {C : ℕ} (x : Fin C → ℝ) :
    0 ≤ empiricalVariance x := by
  rw [empiricalVariance_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg C))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Total variability `V_i = Var(e_i) * ∑_{t = T - C + 1}^T Δe_i^t` of embedding coordinate `i`
over the last `C` checkpoints (`C ≤ T`) ending at `T`. -/
noncomputable def variabilityScore {ι : Type*} (e : ℕ → ι → ℝ) (T C : ℕ)
    (_hCT : C ≤ T) (i : ι) : ℝ :=
  empiricalVariance (fun k : Fin C ↦ e (T - C + 1 + k.1) i) *
    ∑ k : Fin C, netChange e (T - C + 1 + k.1) i

lemma variabilityScore_def {ι : Type*} (e : ℕ → ι → ℝ) (T C : ℕ)
    (hCT : C ≤ T) (i : ι) :
    variabilityScore e T C hCT i =
      empiricalVariance (fun k : Fin C ↦ e (T - C + 1 + k.1) i) *
        ∑ k : Fin C, netChange e (T - C + 1 + k.1) i := by
  rfl

theorem variabilityScore_nonneg {ι : Type*} (e : ℕ → ι → ℝ) (T C : ℕ)
    (hCT : C ≤ T) (i : ι) :
    0 ≤ variabilityScore e T C hCT i := by
  rw [variabilityScore_def]
  exact mul_nonneg (empiricalVariance_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ netChange_nonneg _ _ _)

/-- Discrete order-statistic index in `Fin N` corresponding to percentile `p ∈ [0, 100]`. -/
noncomputable def percentileIndex (N : ℕ) [NeZero N] (p : ℝ) : Fin N :=
  ⟨min (N - 1) ⌊(p / 100) * ((N - 1 : ℕ) : ℝ)⌋₊,
    Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (Nat.sub_lt (NeZero.pos N) Nat.one_pos)⟩

lemma percentileIndex_def (N : ℕ) [NeZero N] (p : ℝ) :
    (percentileIndex N p : ℕ) = min (N - 1) ⌊(p / 100) * ((N - 1 : ℕ) : ℝ)⌋₊ := by
  rfl

/-- Empirical `p`-th percentile of `V : Fin N → ℝ` via the canonical order statistic. -/
noncomputable def empiricalPercentile {N : ℕ} [NeZero N] (V : Fin N → ℝ) (p : ℝ) : ℝ :=
  TauCeti.orderStatistic (percentileIndex N p) V

lemma empiricalPercentile_def {N : ℕ} [NeZero N] (V : Fin N → ℝ) (p : ℝ) :
    empiricalPercentile V p = TauCeti.orderStatistic (percentileIndex N p) V := by
  rfl

/-- Sensitive Embedding Indices (SEIs): top-`k%` coordinates `{i | percentile(V, 100 - k) ≤ V i}`
matching Section 3.1 prose and Algorithm 2. -/
noncomputable def sensitiveIndices {N : ℕ} [NeZero N] (V : Fin N → ℝ) (k : ℝ) :
    Finset (Fin N) :=
  Finset.univ.filter fun i ↦ empiricalPercentile V (100 - k) ≤ V i

lemma mem_sensitiveIndices_iff {N : ℕ} [NeZero N] (V : Fin N → ℝ) (k : ℝ) (i : Fin N) :
    i ∈ sensitiveIndices V k ↔ empiricalPercentile V (100 - k) ≤ V i := by
  simp [sensitiveIndices]

/-- Literal `\arg\max` reading of Equation (4) on the thresholded set `sensitiveIndices V k`. -/
noncomputable def argmaxSensitiveIndices {N : ℕ} [NeZero N] (V : Fin N → ℝ) (k : ℝ) :
    Finset (Fin N) :=
  (sensitiveIndices V k).filter fun i ↦ ∀ j ∈ sensitiveIndices V k, V j ≤ V i

lemma argmaxSensitiveIndices_subset_sensitiveIndices {N : ℕ} [NeZero N] (V : Fin N → ℝ) (k : ℝ) :
    argmaxSensitiveIndices V k ⊆ sensitiveIndices V k :=
  Finset.filter_subset _ _

/-- There is always at least one Sensitive Embedding Index (the order statistic itself realizes the
threshold). -/
theorem sensitiveIndices_nonempty {N : ℕ} [NeZero N] (V : Fin N → ℝ) (k : ℝ) :
    (sensitiveIndices V k).Nonempty := by
  refine ⟨Tuple.sort V (percentileIndex N (100 - k)), ?_⟩
  rw [mem_sensitiveIndices_iff, empiricalPercentile_def, TauCeti.orderStatistic_def]

theorem argmaxSensitiveIndices_nonempty {N : ℕ} [NeZero N] (V : Fin N → ℝ) (k : ℝ) :
    (argmaxSensitiveIndices V k).Nonempty := by
  obtain ⟨i, hi, hmax⟩ :=
    (sensitiveIndices V k).exists_max_image V (sensitiveIndices_nonempty V k)
  exact ⟨i, Finset.mem_filter.mpr ⟨hi, hmax⟩⟩

/-- Discrepancy note on Equation (4): `sensitiveIndices` (top-`k%`, e.g., top 50% of
`![1, 2, 3, 4]`) strictly contains multiple indices, whereas literal `\arg\max` picks only the
single maximum. -/
theorem eq4_argmax_strict_subset_topK :
    let V : Fin 4 → ℝ := ![1, 2, 3, 4]
    (sensitiveIndices V 50).card ≥ 2 ∧ (argmaxSensitiveIndices V 50).card = 1 := by
  intro V
  have hmono : Monotone V := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [V] <;> norm_num
  have hsort : Tuple.sort V = Equiv.refl _ := Tuple.sort_eq_refl_iff_monotone.mpr hmono
  have hmem3 : (3 : Fin 4) ∈ sensitiveIndices V 50 := by
    rw [mem_sensitiveIndices_iff, empiricalPercentile_def, TauCeti.orderStatistic_def, hsort]
    have hidx : (percentileIndex 4 (100 - 50) : ℕ) ≤ 3 := by
      rw [percentileIndex_def]
      exact min_le_left _ _
    exact hmono (Fin.le_def.mpr hidx)
  have hmem2 : (2 : Fin 4) ∈ sensitiveIndices V 50 := by
    rw [mem_sensitiveIndices_iff, empiricalPercentile_def, TauCeti.orderStatistic_def, hsort]
    have hfloor : ⌊((100 - 50 : ℝ) / 100) * ((4 - 1 : ℕ) : ℝ)⌋₊ = 1 := by
      rw [Nat.floor_eq_iff (by norm_num)]
      norm_num
    have hidx : (percentileIndex 4 (100 - 50) : ℕ) = 1 := by
      rw [percentileIndex_def, hfloor]
      decide
    have hle : percentileIndex 4 (100 - 50) ≤ (2 : Fin 4) := Fin.le_def.mpr (by rw [hidx]; decide)
    exact hmono hle
  have hne : (2 : Fin 4) ≠ (3 : Fin 4) := by decide
  have hsub : ({2, 3} : Finset (Fin 4)) ⊆ sensitiveIndices V 50 := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hcard_ge : 2 ≤ (sensitiveIndices V 50).card := by
    calc
      2 = ({2, 3} : Finset (Fin 4)).card := by simp [Finset.card_pair hne]
      _ ≤ (sensitiveIndices V 50).card := Finset.card_le_card hsub
  have harg : argmaxSensitiveIndices V 50 = {(3 : Fin 4)} := by
    ext x
    simp only [argmaxSensitiveIndices, Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨_, hx⟩
      have hx3 : V 3 ≤ V x := hx 3 hmem3
      fin_cases x <;> simp_all [V] <;> linarith
    · rintro rfl
      refine ⟨hmem3, fun j _ ↦ ?_⟩
      fin_cases j <;> simp [V] <;> norm_num
  exact ⟨hcard_ge, by rw [harg, Finset.card_singleton]⟩

end EmbeddingsAndSEI

section CovarianceAndEigenScore

/-- Centering matrix `J_d = I - d⁻¹ 1 1ᵀ` on `ℝ^d`. -/
noncomputable def centeringMatrix (d : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  1 - (d : ℝ)⁻¹ • Matrix.of (fun _ _ ↦ (1 : ℝ))

lemma centeringMatrix_def (d : ℕ) :
    centeringMatrix d = 1 - (d : ℝ)⁻¹ • Matrix.of (fun _ _ ↦ (1 : ℝ)) := by
  rfl

theorem isSymm_centeringMatrix (d : ℕ) : (centeringMatrix d).IsSymm := by
  ext i j
  simp [centeringMatrix_def, Matrix.one_apply, eq_comm]

theorem isHermitian_centeringMatrix (d : ℕ) : (centeringMatrix d).IsHermitian :=
  isSymm_centeringMatrix d

theorem centeringMatrix_mul_self (d : ℕ) [NeZero d] :
    centeringMatrix d * centeringMatrix d = centeringMatrix d := by
  ext i j
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have h1 : (Matrix.of (fun _ _ : Fin d ↦ (1 : ℝ))) *
      Matrix.of (fun _ _ : Fin d ↦ (1 : ℝ)) =
      (d : ℝ) • Matrix.of (fun _ _ : Fin d ↦ (1 : ℝ)) := by
    ext a b
    simp [Matrix.mul_apply]
  rw [centeringMatrix_def]
  simp only [sub_mul, mul_sub, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, h1,
    smul_smul, inv_mul_cancel₀ hd, one_smul]
  simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
    mul_one]
  ring

theorem posSemidef_centeringMatrix (d : ℕ) [NeZero d] : (centeringMatrix d).PosSemidef := by
  have hsymm : (centeringMatrix d)ᴴ = centeringMatrix d := isHermitian_centeringMatrix d
  have hmul : (centeringMatrix d)ᴴ * centeringMatrix d = centeringMatrix d := by
    rw [hsymm, centeringMatrix_mul_self]
  rw [← hmul]
  exact Matrix.posSemidef_conjTranspose_mul_self (centeringMatrix d)

/-- Covariance matrix `Eᵀ J_d E` associated to an embedding matrix `E ∈ ℝ^{d × K}`. -/
noncomputable def empiricalCovariance {d K : ℕ} (E : Matrix (Fin d) (Fin K) ℝ) :
    Matrix (Fin K) (Fin K) ℝ :=
  Eᵀ * centeringMatrix d * E

lemma empiricalCovariance_def {d K : ℕ} (E : Matrix (Fin d) (Fin K) ℝ) :
    empiricalCovariance E = Eᵀ * centeringMatrix d * E := by
  rfl

theorem posSemidef_empiricalCovariance {d K : ℕ} [NeZero d] (E : Matrix (Fin d) (Fin K) ℝ) :
    (empiricalCovariance E).PosSemidef := by
  rw [empiricalCovariance_def]
  have hJ : (centeringMatrix d) * (centeringMatrix d) = centeringMatrix d :=
    centeringMatrix_mul_self d
  have hsym : (centeringMatrix d)ᴴ = centeringMatrix d := isHermitian_centeringMatrix d
  have hE : Eᴴ = Eᵀ := Matrix.conjTranspose_eq_transpose_of_trivial E
  have hfac : (centeringMatrix d * E)ᴴ * (centeringMatrix d * E) =
      Eᵀ * centeringMatrix d * E := by
    rw [Matrix.conjTranspose_mul, hsym, hE, Matrix.mul_assoc,
      ← Matrix.mul_assoc (centeringMatrix d), hJ, ← Matrix.mul_assoc]
  rw [← hfac]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- Regularized covariance matrix `S + α • I`. -/
noncomputable def regularizedCovariance {n : Type*} [DecidableEq n]
    (S : Matrix n n ℝ) (α : ℝ) : Matrix n n ℝ :=
  S + α • (1 : Matrix n n ℝ)

lemma regularizedCovariance_def {n : Type*} [DecidableEq n]
    (S : Matrix n n ℝ) (α : ℝ) :
    regularizedCovariance S α = S + α • (1 : Matrix n n ℝ) := by
  rfl

theorem regularizedCovariance_posDef {n : Type*} [DecidableEq n]
    {S : Matrix n n ℝ} (hS : S.PosSemidef) {α : ℝ} (hα : 0 < α) :
    (regularizedCovariance S α).PosDef := by
  rw [regularizedCovariance_def]
  have h1 : (α • (1 : Matrix n n ℝ)).PosDef := Matrix.PosDef.one.smul hα
  refine ⟨hS.1.add h1.1, fun x hx ↦ ?_⟩
  simpa [Matrix.add_apply, Finsupp.sum_add_index, mul_add, add_mul] using
    add_pos_of_nonneg_of_pos (hS.2 x) (h1.2 hx)

/-- EigenScore `ES = (|n|)⁻¹ * ∑ i, log (λ_i)` of a positive definite real matrix `H`. -/
noncomputable def eigenScore {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℝ} (hH : H.PosDef) : ℝ :=
  ((Fintype.card n : ℕ) : ℝ)⁻¹ * ∑ i : n, Real.log (hH.isHermitian.eigenvalues i)

lemma eigenScore_def {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℝ} (hH : H.PosDef) :
    eigenScore hH =
      ((Fintype.card n : ℕ) : ℝ)⁻¹ * ∑ i : n, Real.log (hH.isHermitian.eigenvalues i) := by
  rfl

lemma eigenScore_fin {K : ℕ} {H : Matrix (Fin K) (Fin K) ℝ} (hH : H.PosDef) :
    eigenScore hH = (K : ℝ)⁻¹ * ∑ i : Fin K, Real.log (hH.isHermitian.eigenvalues i) := by
  simp [eigenScore_def]

/-- **Lemma 1**: for a positive definite covariance matrix `H`,
`trace(log H) = ∑ i, log(λ_i)`. -/
theorem trace_cfc_log_eq_sum_eigenvalues {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℝ} (hH : H.PosDef) :
    (cfc Real.log H).trace = ∑ i : n, Real.log (hH.isHermitian.eigenvalues i) := by
  simpa using Matrix.IsHermitian.trace_cfc hH.isHermitian Real.log

/-- For a positive definite matrix `H`, `trace(log H) = log(det H)`. -/
theorem trace_cfc_log_eq_log_det {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℝ} (hH : H.PosDef) :
    (cfc Real.log H).trace = Real.log H.det := by
  rw [trace_cfc_log_eq_sum_eigenvalues hH, hH.isHermitian.det_eq_prod_eigenvalues]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  rw [Real.log_prod fun i _ ↦ (hH.eigenvalues_pos i).ne']

theorem eigenScore_eq_inv_card_mul_trace_cfc_log {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℝ} (hH : H.PosDef) :
    eigenScore hH = ((Fintype.card n : ℕ) : ℝ)⁻¹ * (cfc Real.log H).trace := by
  rw [eigenScore_def, trace_cfc_log_eq_sum_eigenvalues hH]

theorem eigenScore_eq_inv_card_mul_log_det {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℝ} (hH : H.PosDef) :
    eigenScore hH = ((Fintype.card n : ℕ) : ℝ)⁻¹ * Real.log H.det := by
  rw [eigenScore_eq_inv_card_mul_trace_cfc_log, trace_cfc_log_eq_log_det hH]

theorem eigenScore_eq_inv_card_mul_log_prod {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℝ} (hH : H.PosDef) :
    eigenScore hH =
      ((Fintype.card n : ℕ) : ℝ)⁻¹ * Real.log (∏ i : n, hH.isHermitian.eigenvalues i) := by
  rw [eigenScore_eq_inv_card_mul_log_det hH, hH.isHermitian.det_eq_prod_eigenvalues]
  simp

end CovarianceAndEigenScore

section SpectralDensityAndCounterexamples

/-- Unnormalized counting spectral measure `N • H.spectralMeasure hH = ∑ i, δ_{λ_i}` on `ℝ`. -/
noncomputable def unnormalizedSpectralMeasure {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] (H : Matrix n n ℝ) (hH : H.IsHermitian) : Measure ℝ :=
  ((Fintype.card n : ℕ) : ℝ≥0∞) • (H.spectralMeasure hH : Measure ℝ)

lemma unnormalizedSpectralMeasure_def {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (H : Matrix n n ℝ) (hH : H.IsHermitian) :
    unnormalizedSpectralMeasure H hH =
      ((Fintype.card n : ℕ) : ℝ≥0∞) • (H.spectralMeasure hH : Measure ℝ) := by
  rfl

/-- Repaired Equation (`equation:f_integral`, `main.tex:692`) for the normalized DOS
`\mu = N⁻¹ \sum \delta_{\lambda_i}` (`main.tex:685`): `∫ f(λ) dμ(λ) = N⁻¹ * trace(f(H))`. -/
theorem integral_spectralMeasure_eq_inv_card_mul_trace_cfc {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] (H : Matrix n n ℝ) (hH : H.IsHermitian) (f : ℝ → ℝ) :
    ∫ x, f x ∂(H.spectralMeasure hH : Measure ℝ) =
      ((Fintype.card n : ℕ) : ℝ)⁻¹ * (cfc f H).trace := by
  rw [Matrix.integral_spectralMeasure H hH f, Matrix.IsHermitian.trace_cfc hH f]
  simp [smul_eq_mul]

/-- Repaired **Proposition 1** (\label{proposition:eigenscore}, `main.tex:331`) under the
normalized DOS `μ = H.spectralMeasure`:
`∫ log(λ) dμ(λ) = N⁻¹ * log(∏ i, λ_i) = eigenScore hH`. -/
theorem integral_spectralMeasure_log_eq_eigenScore {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {H : Matrix n n ℝ} (hH : H.PosDef) :
    ∫ x, Real.log x ∂(H.spectralMeasure hH.isHermitian : Measure ℝ) =
      eigenScore hH := by
  rw [integral_spectralMeasure_eq_inv_card_mul_trace_cfc H hH.isHermitian Real.log,
    eigenScore_eq_inv_card_mul_trace_cfc_log hH]

theorem integral_spectralMeasure_log_eq_inv_card_mul_log_prod {n : Type*} [Fintype n]
    [DecidableEq n] [Nonempty n] {H : Matrix n n ℝ} (hH : H.PosDef) :
    ∫ x, Real.log x ∂(H.spectralMeasure hH.isHermitian : Measure ℝ) =
      ((Fintype.card n : ℕ) : ℝ)⁻¹ * Real.log (∏ i : n, hH.isHermitian.eigenvalues i) := by
  rw [integral_spectralMeasure_log_eq_eigenScore hH, eigenScore_eq_inv_card_mul_log_prod hH]

/-- Unnormalized-DOS version of `equation:f_integral`: under `μ̃ = ∑ i, δ_{λ_i}`,
`∫ f(λ) dμ̃(λ) = trace(f(H))`. -/
theorem integral_unnormalizedSpectralMeasure_eq_trace_cfc {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] (H : Matrix n n ℝ) (hH : H.IsHermitian) (f : ℝ → ℝ) :
    ∫ x, f x ∂(unnormalizedSpectralMeasure H hH) = (cfc f H).trace := by
  rw [unnormalizedSpectralMeasure_def, MeasureTheory.integral_smul_measure,
    integral_spectralMeasure_eq_inv_card_mul_trace_cfc]
  have hcard : ((Fintype.card n : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [smul_eq_mul]

/-- Unnormalized-DOS version of **Proposition 1**: under
`μ̃ = ∑ i, δ_{λ_i}`, `∫ log(λ) dμ̃(λ) = log(∏ i, λ_i) = N * eigenScore hH`. -/
theorem integral_unnormalizedSpectralMeasure_log_eq_log_prod {n : Type*} [Fintype n]
    [DecidableEq n] [Nonempty n] {H : Matrix n n ℝ} (hH : H.PosDef) :
    ∫ x, Real.log x ∂(unnormalizedSpectralMeasure H hH.isHermitian) =
      Real.log (∏ i : n, hH.isHermitian.eigenvalues i) := by
  rw [integral_unnormalizedSpectralMeasure_eq_trace_cfc H hH.isHermitian Real.log,
    trace_cfc_log_eq_log_det hH, hH.isHermitian.det_eq_prod_eigenvalues]
  simp

theorem integral_unnormalizedSpectralMeasure_log_eq_card_mul_eigenScore {n : Type*} [Fintype n]
    [DecidableEq n] [Nonempty n] {H : Matrix n n ℝ} (hH : H.PosDef) :
    ∫ x, Real.log x ∂(unnormalizedSpectralMeasure H hH.isHermitian) =
      ((Fintype.card n : ℕ) : ℝ) * eigenScore hH := by
  rw [integral_unnormalizedSpectralMeasure_eq_trace_cfc H hH.isHermitian Real.log,
    eigenScore_eq_inv_card_mul_trace_cfc_log hH]
  have hcard : ((Fintype.card n : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp [hcard]

/-- **Counterexample (`equation:f_integral`, `main.tex:692`)**: under the normalized
spectral measure `μ = N⁻¹ ∑ δ_{λ_i}` (`main.tex:685`), `∫ log(λ) dμ(λ) ≠ trace(log H)` for
`H = 2 • I_2` (`log 2 ≠ 2 * log 2`). -/
theorem f_integral_normalized_dos_counterexample :
    let H : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    ∃ hH : H.PosDef,
      ∫ x, Real.log x ∂(H.spectralMeasure hH.isHermitian : Measure ℝ) ≠
        (cfc Real.log H).trace := by
  intro H
  have hH : H.PosDef := Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 2)
  refine ⟨hH, ?_⟩
  rw [integral_spectralMeasure_eq_inv_card_mul_trace_cfc H hH.isHermitian Real.log]
  have hdet : H.det = 4 := by
    simp [H, Matrix.det_one]
    norm_num
  have htr : (cfc Real.log H).trace = Real.log 4 := by
    rw [trace_cfc_log_eq_log_det hH, hdet]
  rw [htr]
  have hpos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  simp only [Fintype.card_fin]
  linarith

/-- **Counterexample (`proposition:eigenscore`, `main.tex:331`)**: under the normalized
spectral measure `μ = N⁻¹ ∑ δ_{λ_i}` (`main.tex:685`), `∫ log(λ) dμ(λ) ≠ log(∏ i, λ_i)` for
`H = 2 • I_2`. -/
theorem proposition_eigenscore_normalized_dos_counterexample :
    let H : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    ∃ hH : H.PosDef,
      ∫ x, Real.log x ∂(H.spectralMeasure hH.isHermitian : Measure ℝ) ≠
        Real.log (∏ i : Fin 2, hH.isHermitian.eigenvalues i) := by
  intro H
  have hH : H.PosDef := Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 2)
  refine ⟨hH, ?_⟩
  rw [integral_spectralMeasure_log_eq_inv_card_mul_log_prod hH]
  have hprod : (∏ i : Fin 2, hH.isHermitian.eigenvalues i) = 4 := by
    have hdet : H.det = ∏ i : Fin 2, hH.isHermitian.eigenvalues i := by
      simpa using hH.isHermitian.det_eq_prod_eigenvalues
    rw [← hdet]
    simp [H, Matrix.det_one]
    norm_num
  rw [hprod]
  have hpos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  simp only [Fintype.card_fin]
  linarith

end SpectralDensityAndCounterexamples

end Papers.arxiv_2410_15460
