module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nived Rajaraman, Marco Bondaschi, Kannan
   Ramchandran, Michael Gastpar, Ashok Vardhan Makkuva, "Transformers on Markov Data: Constant
   Depth Suffices", arXiv:2407.17686 (v1), https://arxiv.org/abs/2407.17686. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import PaperLib.NumericalAnalysis.Transformer.Architecture
public import PaperLib.NumericalAnalysis.Transformer.Attention

/-!
# Conditional $k$-Gram Models and Attention-Only Transformer Definitions

This module establishes the shared conditional $k$-gram definitions, causal attention-only
transformer semantics, and induction-head predicates for `arXiv:2407.17686v1`:

1. **Conditional $k$-gram model (`HistoryMatches`, `matchIndices`, `condKGram`)**: in-context
   empirical conditional distribution over the next symbol given the trailing $k$ symbols of a
   finite sequence `seq : Fin T → Fin S`.
2. **Attention-only causal transformer (`RelPosHead`, `AttnOnlyLayer`,
   `AttentionOnlyTransformer`, `AttnOnlyRepresentsCondKGram`)**: causal multi-head self-attention
   with additive relative position encodings on keys and values, residual connections, linear
   readout, and coordinatewise ReLU output (`Architecture 1`).
3. **Higher-order induction heads and position-only attention (`SatisfiesPosOnlyAttn`,
   `RealizesInductionHeadGlobal`, `RealizesInductionHeadQuery`)**: formal predicates for the
   conditional lower bounds on attention-only transformers.

## Main declarations

- `Papers.arxiv_2407_17686.oneHotVec`: standard basis vector `e_s ∈ ℝ^S`.
- `Papers.arxiv_2407_17686.HistoryMatches`, `Papers.arxiv_2407_17686.matchIndices`,
  `Papers.arxiv_2407_17686.condKGram`: conditional $k$-gram matching set $\mathcal{I}_n$ and
  empirical conditional probability $\widehat{\mathrm{Pr}}_k(x \mid x_1, \dots, x_T)$.
- `Papers.arxiv_2407_17686.RelPosHead`, `Papers.arxiv_2407_17686.AttnOnlyLayer`,
  `Papers.arxiv_2407_17686.AttentionOnlyTransformer`,
  `Papers.arxiv_2407_17686.AttnOnlyRepresentsCondKGram`: attention-only transformer architecture
  and uniform representation predicate.
- `Papers.arxiv_2407_17686.SatisfiesPosOnlyAttn`,
  `Papers.arxiv_2407_17686.RealizesInductionHeadGlobal`,
  `Papers.arxiv_2407_17686.RealizesInductionHeadQuery`: position-only attention assumption and
  $k$-th order induction-head predicates.

## Source correspondence

From `arXiv:2407.17686v1`:

- `main.tex:405-412` and `appendix.tex:438`:
  `HistoryMatches`, `matchIndices`, `condKGram`, `condKGram_nonneg`, `sum_condKGram_eq_one`.
- `main.tex:425-447, 537-541`: `RelPosHead`, `AttnOnlyLayer`,
  `AttentionOnlyTransformer`, `AttnOnlyRepresentsCondKGram`.
- `main.tex:608-610` and `appendix.tex:735-737, 802-808`:
  `RealizesInductionHeadGlobal`, `RealizesInductionHeadQuery`,
  `RealizesInductionHeadGlobal.toQuery`.
- `constant-depth.tex:245-247`: `SatisfiesPosOnlyAttn`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2407_17686

/-! ### Standard Basis Vectors (`oneHotVec`) -/

/-- One-hot standard basis vector $e_s \in \mathbb{R}^S$ taking value $1$ at coordinate $s$ and $0$
elsewhere (`appendix.tex:11`). -/
def oneHotVec {S : ℕ} (s : Fin S) : Fin S → ℝ :=
  fun t ↦ if t = s then 1 else 0

lemma oneHotVec_def {S : ℕ} (s : Fin S) :
    oneHotVec s = fun t ↦ if t = s then 1 else 0 := by rfl

@[simp, grind =]
lemma oneHotVec_apply {S : ℕ} (s t : Fin S) :
    oneHotVec s t = if t = s then 1 else 0 := by rfl

lemma oneHotVec_nonneg {S : ℕ} (s t : Fin S) : 0 ≤ oneHotVec s t := by
  by_cases h : t = s <;> simp [h]

lemma sum_oneHotVec {S : ℕ} (s : Fin S) : ∑ t : Fin S, oneHotVec s t = 1 := by
  simp [oneHotVec_apply]

@[simp]
lemma dotProduct_oneHotVec_left {S : ℕ} (s : Fin S) (v : Fin S → ℝ) :
    dotProduct (oneHotVec s) v = v s := by
  simp [dotProduct, oneHotVec_apply]

@[simp]
lemma dotProduct_oneHotVec_right {S : ℕ} (v : Fin S → ℝ) (s : Fin S) :
    dotProduct v (oneHotVec s) = v s := by
  simp [dotProduct, oneHotVec_apply]

lemma dotProduct_oneHotVec_oneHotVec {S : ℕ} (s t : Fin S) :
    dotProduct (oneHotVec s) (oneHotVec t) = if s = t then 1 else 0 := by
  simp [eq_comm]

@[simp]
lemma norm_toLp_oneHotVec {S : ℕ} (s : Fin S) :
    ‖WithLp.toLp 2 (oneHotVec s)‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ t : Fin S, ‖oneHotVec s t‖ ^ 2 = 1 := by
    have hcongr : ∀ t : Fin S, ‖oneHotVec s t‖ ^ 2 = if t = s then (1 : ℝ) else 0 := fun t ↦ by
      by_cases ht : t = s <;> simp [ht]
    simp_rw [hcongr]
    simp
  rw [hsum, Real.sqrt_one]

/-! ### Conditional $k$-Gram Model (`def:condK`, `eq:kgram`) -/

/-- `HistoryMatches k seq i n` holds when `k ≤ i.val`, `k ≤ n.val + 1`, and the `k` symbols
immediately preceding `i` equal the `k` symbols ending at `n`: for every `j : Fin k`,
`seq (i - (j + 1)) = seq (n - j)` (`main.tex:409`, `appendix.tex:438`). -/
def HistoryMatches (k : ℕ) {T S : ℕ} (seq : Fin T → Fin S) (i n : Fin T) : Prop :=
  ∃ (_ : k ≤ i.val) (_ : k ≤ n.val + 1),
    ∀ j : Fin k,
      seq ⟨i.val - (j.val + 1), by omega⟩ = seq ⟨n.val - j.val, by omega⟩

lemma historyMatches_def (k : ℕ) {T S : ℕ} (seq : Fin T → Fin S) (i n : Fin T) :
    HistoryMatches k seq i n =
      ∃ (_ : k ≤ i.val) (_ : k ≤ n.val + 1),
        ∀ j : Fin k,
          seq ⟨i.val - (j.val + 1), by omega⟩ = seq ⟨n.val - j.val, by omega⟩ := by rfl

@[simp, grind =]
lemma historyMatches_iff {k T S : ℕ} {seq : Fin T → Fin S} {i n : Fin T} :
    HistoryMatches k seq i n ↔
      ∃ (_ : k ≤ i.val) (_ : k ≤ n.val + 1),
        ∀ j : Fin k,
          seq ⟨i.val - (j.val + 1), by omega⟩ = seq ⟨n.val - j.val, by omega⟩ := by rfl

/-- Decidability of `HistoryMatches k seq i n` on finite alphabets `Fin S`. -/
instance instDecidableHistoryMatches (k : ℕ) {T S : ℕ} (seq : Fin T → Fin S) (i n : Fin T) :
    Decidable (HistoryMatches k seq i n) := by
  rw [historyMatches_def]
  infer_instance

/-- Set $\mathcal{I}_n$ of causal indices `i ≤ n` with `k ≤ i.val` whose length-`k` preceding
history matches the length-`k` suffix ending at `n` (`appendix.tex:438`). -/
def matchIndices (k : ℕ) {T S : ℕ} (seq : Fin T → Fin S) (n : Fin T) : Finset (Fin T) :=
  (NeuralNetwork.causalMask T n).filter (fun i ↦ HistoryMatches k seq i n)

lemma matchIndices_def (k : ℕ) {T S : ℕ} (seq : Fin T → Fin S) (n : Fin T) :
    matchIndices k seq n =
      (NeuralNetwork.causalMask T n).filter (fun i ↦ HistoryMatches k seq i n) := by rfl

@[simp, grind =]
lemma mem_matchIndices_iff {k T S : ℕ} {seq : Fin T → Fin S} {n i : Fin T} :
    i ∈ matchIndices k seq n ↔ i.val ≤ n.val ∧ HistoryMatches k seq i n := by
  rw [matchIndices_def, Finset.mem_filter, NeuralNetwork.mem_causalMask_iff]

lemma le_val_of_mem_matchIndices {k T S : ℕ} {seq : Fin T → Fin S} {n i : Fin T}
    (hi : i ∈ matchIndices k seq n) : k ≤ i.val :=
  (mem_matchIndices_iff.mp hi).2.1

/-- Conditional $k$-gram model $\widehat{\mathrm{Pr}}_k(x \mid x_1, \dots, x_T)$ (`def:condK`,
`main.tex:405-412`), returning the empirical fraction of positions in $\mathcal{I}_T$ whose symbol
equals `x` (evaluating to `0` when $T = 0$ or $\mathcal{I}_T = \emptyset$; theorems guard with
`(matchIndices k seq last).Nonempty`). -/
noncomputable def condKGram (k : ℕ) {T S : ℕ} (seq : Fin T → Fin S) (x : Fin S) : ℝ :=
  if hT : 0 < T then
    let last : Fin T := ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩
    let M := matchIndices k seq last
    (((M.filter (fun i ↦ seq i = x)).card : ℕ) : ℝ) / (M.card : ℝ)
  else 0

lemma condKGram_def (k : ℕ) {T S : ℕ} (seq : Fin T → Fin S) (x : Fin S) :
    condKGram k seq x =
      if hT : 0 < T then
        let last : Fin T := ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩
        let M := matchIndices k seq last
        (((M.filter (fun i ↦ seq i = x)).card : ℕ) : ℝ) / (M.card : ℝ)
      else 0 := by rfl

@[simp]
lemma condKGram_of_pos (k : ℕ) {T S : ℕ} (hT : 0 < T) (seq : Fin T → Fin S) (x : Fin S) :
    condKGram k seq x =
      (((matchIndices k seq ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩).filter
        (fun i ↦ seq i = x)).card : ℝ) /
        ((matchIndices k seq ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩).card : ℝ) := by
  simp [condKGram_def, hT]

/-- `condKGram k seq x` equals the uniform average of `oneHotVec (seq i) x` over `matchIndices`. -/
theorem condKGram_eq_sum_oneHotVec (k : ℕ) {T S : ℕ} (hT : 0 < T) (seq : Fin T → Fin S)
    (x : Fin S) :
    condKGram k seq x =
      (∑ i ∈ matchIndices k seq ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩, oneHotVec (seq i) x) /
        ((matchIndices k seq ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩).card : ℝ) := by
  rw [condKGram_of_pos k hT]
  congr 1
  simp [oneHotVec_apply, eq_comm]

/-- Conditional $k$-gram values lie in `[0, 1]`. -/
theorem condKGram_nonneg (k : ℕ) {T S : ℕ} (seq : Fin T → Fin S) (x : Fin S) :
    0 ≤ condKGram k seq x := by
  rw [condKGram_def]
  split_ifs with hT
  · positivity
  · exact le_rfl

/-- Conditional $k$-gram probabilities are at most `1`. -/
theorem condKGram_le_one (k : ℕ) {T S : ℕ} (seq : Fin T → Fin S) (x : Fin S) :
    condKGram k seq x ≤ 1 := by
  rw [condKGram_def]
  split_ifs with hT
  · dsimp only
    refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
    exact Nat.cast_le.mpr (Finset.card_filter_le _ _)
  · exact zero_le_one

/-- Whenever `matchIndices` at the final token is nonempty, `condKGram k seq` sums to `1` over
`Fin S`. -/
theorem sum_condKGram_eq_one {k T S : ℕ} (hT : 0 < T) {seq : Fin T → Fin S}
    (hne : (matchIndices k seq ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩).Nonempty) :
    ∑ x : Fin S, condKGram k seq x = 1 := by
  simp_rw [condKGram_eq_sum_oneHotVec k hT, ← Finset.sum_div]
  rw [Finset.sum_comm]
  simp only [sum_oneHotVec, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact div_self (Nat.cast_ne_zero.mpr hne.card_pos.ne')

/-! ### Architecture 1: Attention-Only Transformer (`arch:1`) -/

/-- A single attention head with additive relative position encodings on keys and values
(`main.tex:435, 537`). -/
@[ext]
structure RelPosHead (d : ℕ) where
  /-- Query projection matrix $\bm{W}_Q \in \mathbb{R}^{d \times d}$. -/
  wQ : Matrix (Fin d) (Fin d) ℝ
  /-- Key projection matrix $\bm{W}_K \in \mathbb{R}^{d \times d}$. -/
  wK : Matrix (Fin d) (Fin d) ℝ
  /-- Value projection matrix $\bm{W}_V \in \mathbb{R}^{d \times d}$. -/
  wV : Matrix (Fin d) (Fin d) ℝ
  /-- Relative position encoding $\bm{p}_r^K \in \mathbb{R}^d$ for keys at lag $r = n - i$. -/
  posK : ℕ → Fin d → ℝ
  /-- Relative position encoding $\bm{p}_r^V \in \mathbb{R}^d$ for values at lag $r = n - i$. -/
  posV : ℕ → Fin d → ℝ

namespace RelPosHead

/-- Pre-softmax attention score $\langle \bm{W}_K(\bm{x}_i + \bm{p}_{n-i}^K), \bm{W}_Q \bm{x}_n
\rangle$ (`appendix.tex:22, 180, 503, 735`). -/
def score {d T : ℕ} (hd : RelPosHead d) (X : Fin T → Fin d → ℝ) (n i : Fin T) : ℝ :=
  dotProduct (hd.wK.mulVec (X i + hd.posK (n.val - i.val))) (hd.wQ.mulVec (X n))

lemma score_def {d T : ℕ} (hd : RelPosHead d) (X : Fin T → Fin d → ℝ) (n i : Fin T) :
    hd.score X n i =
      dotProduct (hd.wK.mulVec (X i + hd.posK (n.val - i.val))) (hd.wQ.mulVec (X n)) := by rfl

@[simp, grind =]
lemma score_apply {d T : ℕ} (hd : RelPosHead d) (X : Fin T → Fin d → ℝ) (n i : Fin T) :
    hd.score X n i =
      dotProduct (hd.wK.mulVec (X i + hd.posK (n.val - i.val))) (hd.wQ.mulVec (X n)) := by rfl

/-- Causal softmax attention weight $\mathrm{att}_{n, i}$ (`main.tex:537`). -/
noncomputable def attnWeights {d T : ℕ} (hd : RelPosHead d) (X : Fin T → Fin d → ℝ)
    (n i : Fin T) : ℝ :=
  if i ∈ NeuralNetwork.causalMask T n then
    (NeuralNetwork.causalMask T n).softmax (fun j ↦ hd.score X n j) i
  else 0

lemma attnWeights_def {d T : ℕ} (hd : RelPosHead d) (X : Fin T → Fin d → ℝ) (n i : Fin T) :
    hd.attnWeights X n i =
      if i ∈ NeuralNetwork.causalMask T n then
        (NeuralNetwork.causalMask T n).softmax (fun j ↦ hd.score X n j) i
      else 0 := by rfl

@[simp, grind =]
lemma attnWeights_of_mem {d T : ℕ} (hd : RelPosHead d) (X : Fin T → Fin d → ℝ) (n : Fin T)
    {i : Fin T} (hi : i ∈ NeuralNetwork.causalMask T n) :
    hd.attnWeights X n i =
      (NeuralNetwork.causalMask T n).softmax (fun j ↦ hd.score X n j) i := by
  rw [hd.attnWeights_def]
  simp [hi]

@[simp, grind =]
lemma attnWeights_of_notMem {d T : ℕ} (hd : RelPosHead d) (X : Fin T → Fin d → ℝ) (n : Fin T)
    {i : Fin T} (hi : i ∉ NeuralNetwork.causalMask T n) :
    hd.attnWeights X n i = 0 := by
  rw [hd.attnWeights_def]
  simp [hi]

lemma attnWeights_nonneg {d T : ℕ} (hd : RelPosHead d) (X : Fin T → Fin d → ℝ) (n i : Fin T) :
    0 ≤ hd.attnWeights X n i := by
  by_cases hi : i ∈ NeuralNetwork.causalMask T n
  · rw [attnWeights_of_mem hd X n hi]
    exact Finset.softmax_nonneg _ _ _
  · simp [hi]

@[simp]
lemma sum_attnWeights_causalMask {d T : ℕ} (hd : RelPosHead d) (X : Fin T → Fin d → ℝ)
    (n : Fin T) :
    ∑ i ∈ NeuralNetwork.causalMask T n, hd.attnWeights X n i = 1 := by
  have hcongr : ∀ i ∈ NeuralNetwork.causalMask T n,
      hd.attnWeights X n i =
        (NeuralNetwork.causalMask T n).softmax (fun j ↦ hd.score X n j) i :=
    fun i hi ↦ hd.attnWeights_of_mem X n hi
  rw [Finset.sum_congr rfl hcongr]
  exact Finset.sum_softmax (NeuralNetwork.causalMask_nonempty n) _

/-- Single-head causal attention output $\sum_{i \le n} \mathrm{att}_{n, i} \bm{W}_V(\bm{x}_i +
\bm{p}_{n-i}^V)$ (`main.tex:435`). -/
noncomputable def eval {d T : ℕ} (hd : RelPosHead d) (X : Fin T → Fin d → ℝ) (n : Fin T) :
    Fin d → ℝ :=
  ∑ i ∈ NeuralNetwork.causalMask T n,
    hd.attnWeights X n i • hd.wV.mulVec (X i + hd.posV (n.val - i.val))

lemma eval_def {d T : ℕ} (hd : RelPosHead d) (X : Fin T → Fin d → ℝ) (n : Fin T) :
    hd.eval X n =
      ∑ i ∈ NeuralNetwork.causalMask T n,
        hd.attnWeights X n i • hd.wV.mulVec (X i + hd.posV (n.val - i.val)) := by rfl

@[simp, grind =]
lemma eval_apply {d T : ℕ} (hd : RelPosHead d) (X : Fin T → Fin d → ℝ) (n : Fin T)
    (a : Fin d) :
    hd.eval X n a =
      ∑ i ∈ NeuralNetwork.causalMask T n,
        hd.attnWeights X n i * (hd.wV.mulVec (X i + hd.posV (n.val - i.val))) a := by
  rw [hd.eval_def]
  simp

/-- Causal invariance of `RelPosHead.score` for `i ≤ n`. -/
theorem score_causal_congr {d T : ℕ} (hd : RelPosHead d) {X Y : Fin T → Fin d → ℝ}
    {n i : Fin T} (hi : i.val ≤ n.val) (hXY : ∀ j : Fin T, j.val ≤ n.val → X j = Y j) :
    hd.score X n i = hd.score Y n i := by
  rw [hd.score_def, hd.score_def, hXY i hi, hXY n le_rfl]

/-- Causal invariance of `RelPosHead.attnWeights`. -/
theorem attnWeights_causal_congr {d T : ℕ} (hd : RelPosHead d) {X Y : Fin T → Fin d → ℝ}
    {n : Fin T} (hXY : ∀ j : Fin T, j.val ≤ n.val → X j = Y j) (i : Fin T) :
    hd.attnWeights X n i = hd.attnWeights Y n i := by
  by_cases hi : i ∈ NeuralNetwork.causalMask T n
  · rw [attnWeights_of_mem hd X n hi, attnWeights_of_mem hd Y n hi]
    simp only [Finset.softmax_apply]
    have hsc : ∀ j ∈ NeuralNetwork.causalMask T n, hd.score X n j = hd.score Y n j :=
      fun j hj ↦ hd.score_causal_congr (NeuralNetwork.mem_causalMask_iff.mp hj) hXY
    rw [hsc i hi, Finset.sum_congr rfl fun j hj ↦ by rw [hsc j hj]]
  · simp [hi]

/-- Causal invariance of `RelPosHead.eval`. -/
theorem eval_causal_congr {d T : ℕ} (hd : RelPosHead d) {X Y : Fin T → Fin d → ℝ}
    {n : Fin T} (hXY : ∀ j : Fin T, j.val ≤ n.val → X j = Y j) :
    hd.eval X n = hd.eval Y n := by
  rw [eval_def, eval_def]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [hd.attnWeights_causal_congr hXY i, hXY i (NeuralNetwork.mem_causalMask_iff.mp hi)]

end RelPosHead

/-- Concatenate `H` vectors in `ℝ^d` into a single vector in `ℝ^(H * d)` via `finProdFinEquiv`. -/
def concatHeadVecs {H d : ℕ} (Y : Fin H → Fin d → ℝ) : Fin (H * d) → ℝ :=
  fun r ↦ Y (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2

@[simp, grind =]
lemma concatHeadVecs_apply {H d : ℕ} (Y : Fin H → Fin d → ℝ) (r : Fin (H * d)) :
    concatHeadVecs Y r = Y (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2 := by rfl

@[grind =]
lemma concatHeadVecs_finProdFinEquiv {H d : ℕ} (Y : Fin H → Fin d → ℝ) (h : Fin H) (a : Fin d) :
    concatHeadVecs Y (finProdFinEquiv (h, a)) = Y h a := by
  simp [concatHeadVecs]

/-- Multi-head attention-only layer with `H` parallel `RelPosHead` heads, output projection
$\bm{W}_O \in \mathbb{R}^{d \times (H d)}$, and residual connection (`main.tex:435-436, 540`). -/
@[ext]
structure AttnOnlyLayer (d H : ℕ) where
  /-- Parallel causal relative-position attention heads. -/
  heads : Fin H → RelPosHead d
  /-- Output projection matrix $\bm{W}_O : \mathbb{R}^{H d} \to \mathbb{R}^d$. -/
  wO : Matrix (Fin d) (Fin (H * d)) ℝ

namespace AttnOnlyLayer

/-- Extract the $h$-th $d \times d$ column block of $\bm{W}_O$. -/
def wOBlock {d H : ℕ} (L : AttnOnlyLayer d H) (h : Fin H) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun a b ↦ L.wO a (finProdFinEquiv (h, b))

@[simp, grind =]
lemma wOBlock_apply {d H : ℕ} (L : AttnOnlyLayer d H) (h : Fin H) (a b : Fin d) :
    L.wOBlock h a b = L.wO a (finProdFinEquiv (h, b)) := by rfl

/-- Construct an `AttnOnlyLayer d H` from per-head output projection blocks `Fin H → ℝ^{d × d}`. -/
def ofBlocks {d H : ℕ} (heads : Fin H → RelPosHead d)
    (blocks : Fin H → Matrix (Fin d) (Fin d) ℝ) : AttnOnlyLayer d H where
  heads := heads
  wO := Matrix.of fun a r ↦ blocks (finProdFinEquiv.symm r).1 a (finProdFinEquiv.symm r).2

@[simp]
lemma heads_ofBlocks {d H : ℕ} (heads : Fin H → RelPosHead d)
    (blocks : Fin H → Matrix (Fin d) (Fin d) ℝ) :
    (ofBlocks heads blocks).heads = heads := by rfl

@[simp]
lemma wOBlock_ofBlocks {d H : ℕ} (heads : Fin H → RelPosHead d)
    (blocks : Fin H → Matrix (Fin d) (Fin d) ℝ) (h : Fin H) :
    (ofBlocks heads blocks).wOBlock h = blocks h := by
  ext a b
  rw [wOBlock_apply]
  dsimp only [ofBlocks]
  rw [Matrix.of_apply, Equiv.symm_apply_apply]

/-- Canonical 1-head attention-only layer (`Architecture 1`, `main.tex:435-436`) with identity
output projection $\bm{W}_O = I_d$. -/
def singleHead {d : ℕ} (hd : RelPosHead d) : AttnOnlyLayer d 1 :=
  ofBlocks (fun _ ↦ hd) (fun _ ↦ 1)

@[simp]
lemma heads_singleHead {d : ℕ} (hd : RelPosHead d) (h : Fin 1) :
    (singleHead hd).heads h = hd := by rfl

@[simp]
lemma wOBlock_singleHead {d : ℕ} (hd : RelPosHead d) (h : Fin 1) :
    (singleHead hd).wOBlock h = 1 := by
  rw [show singleHead hd = ofBlocks (fun _ ↦ hd) (fun _ ↦ 1) from rfl, wOBlock_ofBlocks]

/-- Attention sublayer output $\bm{W}_O \mathrm{concat}_h \bm{y}_n^{(h)}$ before the residual
addition (`main.tex:540`). -/
noncomputable def attnOut {d H T : ℕ} (L : AttnOnlyLayer d H) (X : Fin T → Fin d → ℝ)
    (n : Fin T) : Fin d → ℝ :=
  L.wO.mulVec (concatHeadVecs (fun h ↦ (L.heads h).eval X n))

lemma attnOut_def {d H T : ℕ} (L : AttnOnlyLayer d H) (X : Fin T → Fin d → ℝ) (n : Fin T) :
    L.attnOut X n = L.wO.mulVec (concatHeadVecs (fun h ↦ (L.heads h).eval X n)) := by rfl

/-- Block-sum decomposition of `attnOut`: multiplying $\bm{W}_O$ by concatenated head outputs equals
summing `(L.wOBlock h) *ᵥ ((L.heads h).eval X n)` over `h : Fin H`. -/
theorem attnOut_eq_sum_wOBlock {d H T : ℕ} (L : AttnOnlyLayer d H) (X : Fin T → Fin d → ℝ)
    (n : Fin T) :
    L.attnOut X n = ∑ h : Fin H, (L.wOBlock h).mulVec ((L.heads h).eval X n) := by
  ext a
  simp only [attnOut_def, Matrix.mulVec, dotProduct, Finset.sum_apply, wOBlock_apply]
  rw [← finProdFinEquiv.sum_comp]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  simp

/-- Full residual attention-only layer map $\bm{x}_n \mapsto \bm{x}_n + \widetilde{\bm{x}}_n$
(`main.tex:436`). -/
noncomputable def eval {d H T : ℕ} (L : AttnOnlyLayer d H) (X : Fin T → Fin d → ℝ) :
    Fin T → Fin d → ℝ :=
  fun n ↦ X n + L.attnOut X n

lemma eval_def {d H T : ℕ} (L : AttnOnlyLayer d H) (X : Fin T → Fin d → ℝ) :
    L.eval X = fun n ↦ X n + L.attnOut X n := by rfl

@[simp, grind =]
lemma eval_apply {d H T : ℕ} (L : AttnOnlyLayer d H) (X : Fin T → Fin d → ℝ) (n : Fin T) :
    L.eval X n = X n + L.attnOut X n := by rfl

@[simp]
lemma attnOut_singleHead {d T : ℕ} (hd : RelPosHead d) (X : Fin T → Fin d → ℝ) (n : Fin T) :
    (singleHead hd).attnOut X n = hd.eval X n := by
  rw [attnOut_eq_sum_wOBlock, Fin.sum_univ_one, wOBlock_singleHead hd, heads_singleHead hd,
    Matrix.one_mulVec]

lemma eval_singleHead {d T : ℕ} (hd : RelPosHead d) (X : Fin T → Fin d → ℝ) (n : Fin T) :
    (singleHead hd).eval X n = X n + hd.eval X n := by
  rw [eval_apply, attnOut_singleHead hd]

/-- Causal invariance of `AttnOnlyLayer.eval`. -/
theorem eval_causal_congr {d H T : ℕ} (L : AttnOnlyLayer d H) {X Y : Fin T → Fin d → ℝ}
    {n : Fin T} (hXY : ∀ j : Fin T, j.val ≤ n.val → X j = Y j) :
    L.eval X n = L.eval Y n := by
  rw [eval_apply, eval_apply, hXY n le_rfl, attnOut_eq_sum_wOBlock, attnOut_eq_sum_wOBlock]
  congr 1
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [(L.heads h).eval_causal_congr hXY]

end AttnOnlyLayer

/-- An $L$-layer causal attention-only transformer (`Architecture 1`, `main.tex:425-447, 540-541`)
over alphabet `Fin S` with embedding dimension `d` and head schedule `H : Fin L → ℕ`. -/
@[ext]
structure AttentionOnlyTransformer (S L d : ℕ) (H : Fin L → ℕ) where
  /-- Input symbol embedding $\mathrm{Emb} : [S] \to \mathbb{R}^d$. -/
  emb : Fin S → Fin d → ℝ
  /-- Stack of $L$ causal attention-only layers. -/
  layers : ∀ ℓ : Fin L, AttnOnlyLayer d (H ℓ)
  /-- Final affine readout $\bm{x} \mapsto \bm{A} \bm{x} + \bm{b} \in \mathbb{R}^S$. -/
  outLinear : NeuralNetwork.AffineLayer d S

namespace AttentionOnlyTransformer

/-- Hidden state sequence $\bm{x}^{(m + 1)} : \mathrm{Fin}\,T \to \mathbb{R}^d$ after $m \le L$
layers (`m = 0` is the input embedding $\bm{x}^{(1)}$). -/
noncomputable def hiddenAt {S L d T : ℕ} {H : Fin L → ℕ}
    (M : AttentionOnlyTransformer S L d H) (seq : Fin T → Fin S) :
    ∀ (m : ℕ), m ≤ L → (Fin T → Fin d → ℝ)
  | 0, _ => fun n ↦ M.emb (seq n)
  | m + 1, hm => (M.layers ⟨m, hm⟩).eval (M.hiddenAt seq m (Nat.le_of_succ_le hm))

@[simp]
lemma hiddenAt_zero {S L d T : ℕ} {H : Fin L → ℕ}
    (M : AttentionOnlyTransformer S L d H) (seq : Fin T → Fin S) (h0 : 0 ≤ L) (n : Fin T) :
    M.hiddenAt seq 0 h0 n = M.emb (seq n) := by rfl

@[simp]
lemma hiddenAt_succ {S L d T : ℕ} {H : Fin L → ℕ}
    (M : AttentionOnlyTransformer S L d H) (seq : Fin T → Fin S) (m : ℕ) (hm : m + 1 ≤ L) :
    M.hiddenAt seq (m + 1) hm =
      (M.layers ⟨m, hm⟩).eval (M.hiddenAt seq m (Nat.le_of_succ_le hm)) := by rfl

/-- Causal invariance of `hiddenAt`: position `n` depends only on `seq j` for `j ≤ n`. -/
theorem hiddenAt_causal_congr {S L d T : ℕ} {H : Fin L → ℕ}
    (M : AttentionOnlyTransformer S L d H) {seq₁ seq₂ : Fin T → Fin S} (m : ℕ) (hm : m ≤ L)
    {n : Fin T} (hseq : ∀ j : Fin T, j.val ≤ n.val → seq₁ j = seq₂ j) :
    M.hiddenAt seq₁ m hm n = M.hiddenAt seq₂ m hm n := by
  induction m generalizing n with
  | zero => simp [hseq n le_rfl]
  | succ r ih =>
    rw [hiddenAt_succ, hiddenAt_succ]
    exact (M.layers ⟨r, hm⟩).eval_causal_congr fun j hj ↦
      ih (Nat.le_of_succ_le hm) fun u hu ↦ hseq u (hu.trans hj)

/-- Final hidden representations $\bm{x}^{(L + 1)}$ after all $L$ layers. -/
noncomputable def finalHidden {S L d T : ℕ} {H : Fin L → ℕ}
    (M : AttentionOnlyTransformer S L d H) (seq : Fin T → Fin S) : Fin T → Fin d → ℝ :=
  M.hiddenAt seq L le_rfl

lemma finalHidden_def {S L d T : ℕ} {H : Fin L → ℕ}
    (M : AttentionOnlyTransformer S L d H) (seq : Fin T → Fin S) :
    M.finalHidden seq = M.hiddenAt seq L le_rfl := by rfl

/-- Output logits $\mathrm{logit}_n = \bm{A} \bm{x}_n^{(L + 1)} + \bm{b} \in \mathbb{R}^S$ at
position `n` (`main.tex:441`). -/
noncomputable def logits {S L d T : ℕ} {H : Fin L → ℕ}
    (M : AttentionOnlyTransformer S L d H) (seq : Fin T → Fin S) (n : Fin T) : Fin S → ℝ :=
  M.outLinear.eval (M.finalHidden seq n)

lemma logits_def {S L d T : ℕ} {H : Fin L → ℕ}
    (M : AttentionOnlyTransformer S L d H) (seq : Fin T → Fin S) (n : Fin T) :
    M.logits seq n = M.outLinear.eval (M.finalHidden seq n) := by rfl

@[simp, grind =]
lemma logits_apply {S L d T : ℕ} {H : Fin L → ℕ}
    (M : AttentionOnlyTransformer S L d H) (seq : Fin T → Fin S) (n : Fin T) (x : Fin S) :
    M.logits seq n x = M.outLinear.eval (M.finalHidden seq n) x := by rfl

/-- Predicted next-symbol distribution $\mathrm{Pr}_{\bm{\theta}}(\cdot \mid x_1, \dots, x_T) =
\mathrm{ReLU}(\mathrm{logit}_T)$ (`main.tex:442, 541`; `0` when `T = 0`). -/
noncomputable def predict {S L d T : ℕ} {H : Fin L → ℕ}
    (M : AttentionOnlyTransformer S L d H) (seq : Fin T → Fin S) (x : Fin S) : ℝ :=
  if hT : 0 < T then
    NeuralNetwork.relu (M.logits seq ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩ x)
  else 0

lemma predict_def {S L d T : ℕ} {H : Fin L → ℕ}
    (M : AttentionOnlyTransformer S L d H) (seq : Fin T → Fin S) (x : Fin S) :
    M.predict seq x =
      if hT : 0 < T then
        NeuralNetwork.relu (M.logits seq ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩ x)
      else 0 := by rfl

@[simp]
lemma predict_of_pos {S L d T : ℕ} {H : Fin L → ℕ} (hT : 0 < T)
    (M : AttentionOnlyTransformer S L d H) (seq : Fin T → Fin S) (x : Fin S) :
    M.predict seq x = NeuralNetwork.relu (M.logits seq ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩ x) := by
  rw [M.predict_def]
  simp [hT]

end AttentionOnlyTransformer

/-- Uniform representation of the conditional $k$-gram model by an attention-only transformer
architecture `(S, L, d, H)` (`main.tex:596-604, 666-674`): for every sequence length `T ≥ k + 1`
and tolerance `ε > 0`, there exist parameters achieving additive error `< ε` uniformly over all
sequences with non-zero conditional $k$-gram denominator. -/
def AttnOnlyRepresentsCondKGram (k S L d : ℕ) (H : Fin L → ℕ) : Prop :=
  ∀ (T : ℕ) (hT : k + 1 ≤ T) (ε : ℝ), 0 < ε →
    ∃ M : AttentionOnlyTransformer S L d H,
      ∀ (seq : Fin T → Fin S),
        (matchIndices k seq ⟨T - 1, by omega⟩).Nonempty →
        ∀ x : Fin S, |M.predict seq x - condKGram k seq x| < ε

lemma attnOnlyRepresentsCondKGram_def (k S L d : ℕ) (H : Fin L → ℕ) :
    AttnOnlyRepresentsCondKGram k S L d H =
      ∀ (T : ℕ) (hT : k + 1 ≤ T) (ε : ℝ), 0 < ε →
        ∃ M : AttentionOnlyTransformer S L d H,
          ∀ (seq : Fin T → Fin S),
            (matchIndices k seq ⟨T - 1, by omega⟩).Nonempty →
            ∀ x : Fin S, |M.predict seq x - condKGram k seq x| < ε := by rfl

@[simp, grind =]
lemma attnOnlyRepresentsCondKGram_iff {k S L d : ℕ} {H : Fin L → ℕ} :
    AttnOnlyRepresentsCondKGram k S L d H ↔
      ∀ (T : ℕ) (hT : k + 1 ≤ T) (ε : ℝ), 0 < ε →
        ∃ M : AttentionOnlyTransformer S L d H,
          ∀ (seq : Fin T → Fin S),
            (matchIndices k seq ⟨T - 1, by omega⟩).Nonempty →
            ∀ x : Fin S, |M.predict seq x - condKGram k seq x| < ε := by rfl

/-! ### Position-Only Attention (`ass:1`) and $k$-th Order Induction Heads (`def:k-order_IH`) -/

/-- Assumption 6.2 (`constant-depth.tex:245-247`): in an $L$-layer attention-only
transformer on sequences of length `T`, every head in layers `ℓ = 0, ..., L - 2` realizes an
attention pattern depending only on `(ℓ, h, n, i)` and not on the input sequence `seq`. -/
def SatisfiesPosOnlyAttn {S L d : ℕ} {H : Fin L → ℕ}
    (M : AttentionOnlyTransformer S L d H) (T : ℕ) : Prop :=
  ∀ (ℓ : Fin L), ℓ.val + 1 < L → ∀ (h : Fin (H ℓ)) (seq₁ seq₂ : Fin T → Fin S) (n i : Fin T),
    ((M.layers ℓ).heads h).attnWeights (M.hiddenAt seq₁ ℓ.val ℓ.isLt.le) n i =
      ((M.layers ℓ).heads h).attnWeights (M.hiddenAt seq₂ ℓ.val ℓ.isLt.le) n i

lemma satisfiesPosOnlyAttn_def {S L d : ℕ} {H : Fin L → ℕ}
    (M : AttentionOnlyTransformer S L d H) (T : ℕ) :
    SatisfiesPosOnlyAttn M T =
      ∀ (ℓ : Fin L), ℓ.val + 1 < L → ∀ (h : Fin (H ℓ)) (seq₁ seq₂ : Fin T → Fin S) (n i : Fin T),
        ((M.layers ℓ).heads h).attnWeights (M.hiddenAt seq₁ ℓ.val ℓ.isLt.le) n i =
          ((M.layers ℓ).heads h).attnWeights (M.hiddenAt seq₂ ℓ.val ℓ.isLt.le) n i := by rfl

@[simp, grind =]
lemma satisfiesPosOnlyAttn_iff {S L d : ℕ} {H : Fin L → ℕ}
    {M : AttentionOnlyTransformer S L d H} {T : ℕ} :
    SatisfiesPosOnlyAttn M T ↔
      ∀ (ℓ : Fin L), ℓ.val + 1 < L → ∀ (h : Fin (H ℓ)) (seq₁ seq₂ : Fin T → Fin S) (n i : Fin T),
        ((M.layers ℓ).heads h).attnWeights (M.hiddenAt seq₁ ℓ.val ℓ.isLt.le) n i =
          ((M.layers ℓ).heads h).attnWeights (M.hiddenAt seq₂ ℓ.val ℓ.isLt.le) n i := by rfl

/-- Pre-softmax attention score of head `hLast` in the final layer `L - 1` at `(n, i)`
(`appendix.tex:735, 922`). -/
noncomputable def finalHeadScore {S L d T : ℕ} {H : Fin L → ℕ} (hL : 0 < L)
    (M : AttentionOnlyTransformer S L d H) (hLast : Fin (H ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩))
    (seq : Fin T → Fin S) (n i : Fin T) : ℝ :=
  (((M.layers ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩).heads hLast).score
    (M.hiddenAt seq (L - 1) (Nat.sub_le L 1)) n i)

lemma finalHeadScore_def {S L d T : ℕ} {H : Fin L → ℕ} (hL : 0 < L)
    (M : AttentionOnlyTransformer S L d H) (hLast : Fin (H ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩))
    (seq : Fin T → Fin S) (n i : Fin T) :
    finalHeadScore hL M hLast seq n i =
      (((M.layers ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩).heads hLast).score
        (M.hiddenAt seq (L - 1) (Nat.sub_le L 1)) n i) := by rfl

/-- Query-suffix $k$-th order induction-head condition (`appendix.tex:735-737, 802-808`): for every
non-overlapping causal pair `(i, n)` (`k ≤ i.val` and `i.val + k ≤ n.val`), whenever `seq` matches
`HistoryMatches k seq i n` and `seq'` agrees with `seq` outside the query window
`{n - k + 1, ..., n}` while failing `HistoryMatches k seq' i n`, the final-layer attention score
at `(n, i)` is strictly larger on `seq` than on `seq'`. -/
def RealizesInductionHeadQuery {S L d : ℕ} {H : Fin L → ℕ} (hL : 0 < L)
    (M : AttentionOnlyTransformer S L d H) (hLast : Fin (H ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩))
    (k T : ℕ) : Prop :=
  ∀ (i n : Fin T), k ≤ i.val → i.val + k ≤ n.val →
    ∀ (seq seq' : Fin T → Fin S),
      (∀ t : Fin T, (t.val + k ≤ n.val ∨ n.val < t.val) → seq' t = seq t) →
      HistoryMatches k seq i n →
      ¬ HistoryMatches k seq' i n →
      finalHeadScore hL M hLast seq' n i < finalHeadScore hL M hLast seq n i

lemma realizesInductionHeadQuery_def {S L d : ℕ} {H : Fin L → ℕ} (hL : 0 < L)
    (M : AttentionOnlyTransformer S L d H) (hLast : Fin (H ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩))
    (k T : ℕ) :
    RealizesInductionHeadQuery hL M hLast k T =
      ∀ (i n : Fin T), k ≤ i.val → i.val + k ≤ n.val →
        ∀ (seq seq' : Fin T → Fin S),
          (∀ t : Fin T, (t.val + k ≤ n.val ∨ n.val < t.val) → seq' t = seq t) →
          HistoryMatches k seq i n →
          ¬ HistoryMatches k seq' i n →
          finalHeadScore hL M hLast seq' n i < finalHeadScore hL M hLast seq n i := by rfl

/-- Global sequence-maximization $k$-th order induction-head condition (`def:k-order_IH`,
`main.tex:608-610`, `appendix.tex:735-737`): for every causal pair `(i, n)` with `k ≤ i.val ≤
n.val`, as a function of `seq : Fin T → Fin S`, the final-layer attention score at `(n, i)` attains
its maximum value if and only if `HistoryMatches k seq i n`. -/
def RealizesInductionHeadGlobal {S L d : ℕ} {H : Fin L → ℕ} (hL : 0 < L)
    (M : AttentionOnlyTransformer S L d H) (hLast : Fin (H ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩))
    (k T : ℕ) : Prop :=
  ∀ (i n : Fin T), k ≤ i.val → i.val ≤ n.val →
    ∃ μ : ℝ, (∀ seq : Fin T → Fin S, finalHeadScore hL M hLast seq n i ≤ μ) ∧
      (∀ seq : Fin T → Fin S, finalHeadScore hL M hLast seq n i = μ ↔ HistoryMatches k seq i n)

lemma realizesInductionHeadGlobal_def {S L d : ℕ} {H : Fin L → ℕ} (hL : 0 < L)
    (M : AttentionOnlyTransformer S L d H) (hLast : Fin (H ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩))
    (k T : ℕ) :
    RealizesInductionHeadGlobal hL M hLast k T =
      ∀ (i n : Fin T), k ≤ i.val → i.val ≤ n.val →
        ∃ μ : ℝ, (∀ seq : Fin T → Fin S, finalHeadScore hL M hLast seq n i ≤ μ) ∧
          (∀ seq : Fin T → Fin S,
            finalHeadScore hL M hLast seq n i = μ ↔ HistoryMatches k seq i n) := by rfl

/-- Global sequence maximization implies query-suffix unique maximization, so any impossibility
result for `RealizesInductionHeadQuery` immediately rules out `RealizesInductionHeadGlobal` as
well. -/
theorem RealizesInductionHeadGlobal.toQuery {S L d : ℕ} {H : Fin L → ℕ} {hL : 0 < L}
    {M : AttentionOnlyTransformer S L d H} {hLast : Fin (H ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩)}
    {k T : ℕ} (hG : RealizesInductionHeadGlobal hL M hLast k T) :
    RealizesInductionHeadQuery hL M hLast k T := by
  intro i n hi hin seq seq' _ hmatch hnot
  rcases hG i n hi (by omega) with ⟨μ, hle, heq⟩
  have h1 : finalHeadScore hL M hLast seq n i = μ := (heq seq).mpr hmatch
  have h2 : finalHeadScore hL M hLast seq' n i ≤ μ := hle seq'
  have hne : finalHeadScore hL M hLast seq' n i ≠ μ := fun h ↦ hnot ((heq seq').mp h)
  linarith [lt_of_le_of_ne h2 hne]

end Papers.arxiv_2407_17686
