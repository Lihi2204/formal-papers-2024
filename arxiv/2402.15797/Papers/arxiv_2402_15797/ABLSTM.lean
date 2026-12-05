module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Su, Yongjiao Li, Zhu Cao, "Gait-Based
   Privacy Protection for Smart Wearable Devices", arXiv:2402.15797v1,
   https://arxiv.org/abs/2402.15797v1, DOI: https://doi.org/10.1109/JIOT.2023.3296650. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The ABLSTM Gait Feature Extraction Network

This module formalizes the mathematical architecture equations of the Attention-based
Bi-directional Long Short-Term Memory (ABLSTM) network from Section III.B (`main.tex:128-262`,
Eqs. (1), (5), (8), (14), (16), (17), (18), and (23)) of `arXiv:2402.15797`:

- 6-channel IMU gait signal representation and fixed-window segmentation into `l = ⌊L / T⌋`
  segments (`GaitSignal`, `segmentChannel`, `segmentGaitSignal`).
- LSTM cell updates (`LSTMParams`, `LSTMState`, `lstmStep`) using `Real.sigmoid` and `Real.tanh`.
- Bidirectional LSTM concatenation (`blstmStepOutput`, `blstmChannelOutput`, `blstmFeature`).
- Scaled dot-product attention (`softmax`, `scaledDotProductAttention`), fully connected
  classifier (`fcClassifier`), and cross-entropy loss (`crossEntropyLoss`).
- Basic analytic well-posedness properties (gate range `(0, 1)`, hidden state bound `|h_t| < 1`,
  softmax normalization, and cross-entropy nonnegativity on one-hot labels) proved under standard
  Lean axioms.

Empirical training and accuracy evaluations (Section V.A) are outside theorem-proving scope.
-/

public section

namespace Papers.arxiv_2402_15797

/-! ### 6-Channel Gait Signal & Window Segmentation (Eqs. (1) & (5)) -/

/-- A 6-channel IMU gait signal of sample length `L` (Eq. (1), `main.tex:137`): channels `0, 1, 2`
encode three-axis acceleration and channels `3, 4, 5` encode three-axis gyroscope readings. -/
abbrev GaitSignal (L : ℕ) : Type := Fin 6 → EuclideanSpace ℝ (Fin L)

/-- Index bound ensuring `j * T + k < L` for segment `j : Fin (L / T)` and offset `k : Fin T`. -/
theorem segment_index_lt {L T : ℕ} (j : Fin (L / T)) (k : Fin T) :
    j.val * T + k.val < L := by
  have h1 : j.val * T + k.val < (j.val + 1) * T := by
    rw [add_mul, one_mul]
    exact Nat.add_lt_add_left k.isLt _
  have h2 : (j.val + 1) * T ≤ (L / T) * T :=
    Nat.mul_le_mul_right T (Nat.succ_le_of_lt j.isLt)
  have h3 : (L / T) * T ≤ L := Nat.div_mul_le_self L T
  omega

/-- Segment a single channel `s ∈ ℝ^L` into `l = ⌊L / T⌋` consecutive windows of length `T`
(Eq. (5), `main.tex:167-170`). -/
def segmentChannel {L T : ℕ} (s : EuclideanSpace ℝ (Fin L)) :
    Fin (L / T) → EuclideanSpace ℝ (Fin T) :=
  fun j => WithLp.toLp 2 (fun k => s ⟨j.val * T + k.val, segment_index_lt j k⟩)

/-- Segment all 6 channels of a gait signal `S` into `⌊L / T⌋` windows of length `T`
(Eq. (5), `main.tex:167-170`). -/
def segmentGaitSignal {L T : ℕ} (S : GaitSignal L) :
    Fin 6 → Fin (L / T) → EuclideanSpace ℝ (Fin T) :=
  fun i => segmentChannel (S i)

/-- Coordinate formula for `segmentChannel`. -/
@[simp] theorem segmentChannel_apply {L T : ℕ} (s : EuclideanSpace ℝ (Fin L))
    (j : Fin (L / T)) (k : Fin T) :
    segmentChannel s j k = s ⟨j.val * T + k.val, segment_index_lt j k⟩ := by
  rfl

/-! ### LSTM Cell & BLSTM Layer (Eqs. (8), (14), & (16)) -/

/-- Parameter matrices and bias vectors of an LSTM cell with input dimension `d` and hidden
dimension `h` (Eq. (8), `main.tex:194-205`). -/
@[ext] structure LSTMParams (d h : ℕ) where
  /-- Input weight matrix `W_ic` for the candidate cell activation. -/
  W_ic : Matrix (Fin h) (Fin d) ℝ
  /-- Input weight matrix `W_if` for the forget gate. -/
  W_if : Matrix (Fin h) (Fin d) ℝ
  /-- Input weight matrix `W_ii` for the input gate. -/
  W_ii : Matrix (Fin h) (Fin d) ℝ
  /-- Input weight matrix `W_io` for the output gate. -/
  W_io : Matrix (Fin h) (Fin d) ℝ
  /-- Recurrent weight matrix `U_hc` for the candidate cell activation. -/
  U_hc : Matrix (Fin h) (Fin h) ℝ
  /-- Recurrent weight matrix `U_hf` for the forget gate. -/
  U_hf : Matrix (Fin h) (Fin h) ℝ
  /-- Recurrent weight matrix `U_hi` for the input gate. -/
  U_hi : Matrix (Fin h) (Fin h) ℝ
  /-- Recurrent weight matrix `U_ho` for the output gate. -/
  U_ho : Matrix (Fin h) (Fin h) ℝ
  /-- Bias vector `b_ic` for the candidate cell activation. -/
  b_ic : Fin h → ℝ
  /-- Bias vector `b_if` for the forget gate. -/
  b_if : Fin h → ℝ
  /-- Bias vector `b_ii` for the input gate. -/
  b_ii : Fin h → ℝ
  /-- Bias vector `b_io` for the output gate. -/
  b_io : Fin h → ℝ

/-- Cell state `c_t ∈ ℝ^h` and hidden state `h_t ∈ ℝ^h` of an LSTM cell. -/
@[ext] structure LSTMState (h : ℕ) where
  /-- Cell state vector `c_t`. -/
  cell : Fin h → ℝ
  /-- Hidden state vector `h_t`. -/
  hidden : Fin h → ℝ

/-- Forget gate vector `f_t = σ(W_if x + U_hf h_{t-1} + b_if)` (Eq. (8)). -/
noncomputable def lstmForgetGate {d h : ℕ} (P : LSTMParams d h) (x : Fin d → ℝ)
    (st : LSTMState h) : Fin h → ℝ :=
  fun k => Real.sigmoid ((P.W_if.mulVec x + P.U_hf.mulVec st.hidden + P.b_if) k)

/-- Input gate vector `i_t = σ(W_ii x + U_hi h_{t-1} + b_ii)` (Eq. (8)). -/
noncomputable def lstmInputGate {d h : ℕ} (P : LSTMParams d h) (x : Fin d → ℝ)
    (st : LSTMState h) : Fin h → ℝ :=
  fun k => Real.sigmoid ((P.W_ii.mulVec x + P.U_hi.mulVec st.hidden + P.b_ii) k)

/-- Output gate vector `o_t = σ(W_io x + U_ho h_{t-1} + b_io)` (Eq. (8)). -/
noncomputable def lstmOutputGate {d h : ℕ} (P : LSTMParams d h) (x : Fin d → ℝ)
    (st : LSTMState h) : Fin h → ℝ :=
  fun k => Real.sigmoid ((P.W_io.mulVec x + P.U_ho.mulVec st.hidden + P.b_io) k)

/-- Candidate cell activation `c̃_t = tanh(W_ic x + U_hc h_{t-1} + b_ic)` (Eq. (8)). -/
noncomputable def lstmCandidate {d h : ℕ} (P : LSTMParams d h) (x : Fin d → ℝ)
    (st : LSTMState h) : Fin h → ℝ :=
  fun k => Real.tanh ((P.W_ic.mulVec x + P.U_hc.mulVec st.hidden + P.b_ic) k)

/-- Single time-step update `(c_t, h_t)` of an LSTM cell (Eq. (8), `main.tex:194-205`). -/
noncomputable def lstmStep {d h : ℕ} (P : LSTMParams d h) (x : Fin d → ℝ)
    (st : LSTMState h) : LSTMState h :=
  let cNew : Fin h → ℝ := fun k =>
    lstmForgetGate P x st k * st.cell k + lstmInputGate P x st k * lstmCandidate P x st k
  { cell := cNew
    hidden := fun k => lstmOutputGate P x st k * Real.tanh (cNew k) }

/-- All three LSTM gates lie strictly in `(0, 1)` at every coordinate. -/
theorem lstm_gates_mem_Ioo {d h : ℕ} (P : LSTMParams d h) (x : Fin d → ℝ)
    (st : LSTMState h) (k : Fin h) :
    lstmForgetGate P x st k ∈ Set.Ioo 0 1 ∧
      lstmInputGate P x st k ∈ Set.Ioo 0 1 ∧
      lstmOutputGate P x st k ∈ Set.Ioo 0 1 := by
  exact ⟨⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩,
    ⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩,
    ⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩⟩

private lemma abs_tanh_lt_one (x : ℝ) : |Real.tanh x| < 1 := by
  rw [abs_lt]
  refine ⟨?_, Real.tanh_lt_one x⟩
  have h := Real.tanh_lt_one (-x)
  rw [Real.tanh_neg] at h
  linarith

/-- Every coordinate of the updated LSTM hidden state satisfies `|h_t(k)| < 1`. -/
theorem lstmStep_hidden_abs_lt_one {d h : ℕ} (P : LSTMParams d h) (x : Fin d → ℝ)
    (st : LSTMState h) (k : Fin h) :
    |(lstmStep P x st).hidden k| < 1 := by
  dsimp only [lstmStep]
  have hgate := (lstm_gates_mem_Ioo P x st k).2.2
  rw [abs_mul, abs_of_pos hgate.1]
  have ho : lstmOutputGate P x st k < 1 := hgate.2
  set cVal : ℝ :=
    lstmForgetGate P x st k * st.cell k + lstmInputGate P x st k * lstmCandidate P x st k
  have ht : |Real.tanh cVal| < 1 := abs_tanh_lt_one cVal
  have h0 : 0 ≤ |Real.tanh cVal| := abs_nonneg _
  nlinarith

/-- BLSTM output `f_blstm^i(t) = σ([h→_t; h←_t]) ∈ ℝ^{2h}` at time step `t`
(Eq. (14), `main.tex:208-215`). -/
noncomputable def blstmStepOutput {h : ℕ} (hFwd hBwd : Fin h → ℝ) : Fin (h + h) → ℝ :=
  fun k => Real.sigmoid (Fin.append hFwd hBwd k)

/-- Concatenation of `n` BLSTM time steps into `f_blstm^i ∈ ℝ^{2nh}` (Eq. (14)). -/
noncomputable def blstmChannelOutput {n h : ℕ} (hFwd hBwd : Fin n → Fin h → ℝ) :
    Fin n × Fin (h + h) → ℝ :=
  fun p => blstmStepOutput (hFwd p.1) (hBwd p.1) p.2

/-- 6-channel BLSTM feature vector `f_blstm ∈ ℝ^{12nh}` (Eq. (16), `main.tex:219-223`). -/
noncomputable def blstmFeature {n h : ℕ} (hFwd hBwd : Fin 6 → Fin n → Fin h → ℝ) :
    Fin 6 × Fin n × Fin (h + h) → ℝ :=
  fun p => blstmChannelOutput (hFwd p.1) (hBwd p.1) p.2

/-- Every coordinate of the 6-channel BLSTM feature vector lies in `(0, 1)`. -/
theorem blstmFeature_mem_Ioo {n h : ℕ} (hFwd hBwd : Fin 6 → Fin n → Fin h → ℝ)
    (p : Fin 6 × Fin n × Fin (h + h)) :
    blstmFeature hFwd hBwd p ∈ Set.Ioo 0 1 :=
  ⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩

/-! ### Scaled Dot-Product Attention & Cross-Entropy Classifier (Eqs. (17), (18), & (23)) -/

/-- Softmax probability distribution over `Fin m`. -/
noncomputable def softmax {m : ℕ} (v : Fin m → ℝ) (i : Fin m) : ℝ :=
  Real.exp (v i) / ∑ j : Fin m, Real.exp (v j)

/-- The denominator `∑ j, exp (v j)` of `softmax` is strictly positive whenever `m > 0`. -/
private lemma sum_exp_pos {m : ℕ} [NeZero m] (v : Fin m → ℝ) :
    0 < ∑ j : Fin m, Real.exp (v j) :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

/-- Every `softmax` entry is strictly positive whenever `m > 0`. -/
theorem softmax_pos {m : ℕ} [NeZero m] (v : Fin m → ℝ) (i : Fin m) :
    0 < softmax v i :=
  div_pos (Real.exp_pos _) (sum_exp_pos v)

/-- The `softmax` entries sum to `1` whenever `m > 0`. -/
theorem sum_softmax_eq_one {m : ℕ} [NeZero m] (v : Fin m → ℝ) :
    ∑ i : Fin m, softmax v i = 1 := by
  simp only [softmax, ← Finset.sum_div]
  exact div_self (ne_of_gt (sum_exp_pos v))

/-- Every `softmax` entry is at most `1`. -/
theorem softmax_le_one {m : ℕ} [NeZero m] (v : Fin m → ℝ) (i : Fin m) :
    softmax v i ≤ 1 := by
  rw [softmax, div_le_one (sum_exp_pos v)]
  exact Finset.single_le_sum (fun j _ => (Real.exp_pos (v j)).le) (Finset.mem_univ i)

/-- Every `softmax` entry is strictly less than `1` when `1 < m`. -/
theorem softmax_lt_one {m : ℕ} (hm : 1 < m) (v : Fin m → ℝ) (i : Fin m) :
    softmax v i < 1 := by
  have : NeZero m := ⟨by omega⟩
  rw [softmax, div_lt_one (sum_exp_pos v)]
  have hex : ∃ j : Fin m, j ≠ i := by
    by_cases hi : i.val = 0
    · exact ⟨⟨1, hm⟩, fun h => by have hv : (1 : ℕ) = i.val := congrArg Fin.val h; omega⟩
    · exact ⟨⟨0, by omega⟩, fun h => by have hv : (0 : ℕ) = i.val := congrArg Fin.val h; omega⟩
  obtain ⟨j, hj⟩ := hex
  have hpair : Real.exp (v i) + Real.exp (v j) ≤ ∑ k : Fin m, Real.exp (v k) := by
    have hsub : ({i, j} : Finset (Fin m)) ⊆ Finset.univ := Finset.subset_univ _
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun k _ _ => (Real.exp_pos (v k)).le)
    rwa [Finset.sum_pair (Ne.symm hj)] at hsum
  linarith [Real.exp_pos (v j)]

/-- Scaled dot-product attention `f_att = softmax((q kᵀ) / √d_k) v`
(Eqs. (17)–(18), `main.tex:234-248`), with row-wise softmax on the outer product `q kᵀ`. -/
noncomputable def scaledDotProductAttention {m : ℕ} (q k v : Fin m → ℝ) (d_k : ℝ) :
    Fin m → ℝ :=
  fun i => ∑ j : Fin m, softmax (fun j' => (q i * k j') / Real.sqrt d_k) j * v j

/-- Fully connected classifier layer `ŷ = σ(W_fc f_att' + b_fc)` (Eq. (23), `main.tex:255-256`). -/
noncomputable def fcClassifier {d nc : ℕ} (W : Matrix (Fin nc) (Fin d) ℝ) (b : Fin nc → ℝ)
    (fAtt : Fin d → ℝ) : Fin nc → ℝ :=
  fun i => Real.sigmoid ((W.mulVec fAtt + b) i)

/-- Cross-entropy loss `-∑_i y_i log(exp(ŷ_i) / ∑_j exp(ŷ_j))` (Eq. (23), `main.tex:257`). -/
noncomputable def crossEntropyLoss {nc : ℕ} (y yHat : Fin nc → ℝ) : ℝ :=
  -∑ i : Fin nc, y i * Real.log (softmax yHat i)

/-- On a one-hot target label `y = Pi.single c 1`, the cross-entropy loss equals
`-log (softmax ŷ c)` and is nonnegative. -/
theorem crossEntropyLoss_oneHot_eq {nc : ℕ} (c : Fin nc) (yHat : Fin nc → ℝ) :
    crossEntropyLoss (Pi.single c 1) yHat = -Real.log (softmax yHat c) := by
  classical
  simp only [crossEntropyLoss]
  have hsum :
      ∑ i : Fin nc, (Pi.single c (1 : ℝ) : Fin nc → ℝ) i * Real.log (softmax yHat i) =
        Real.log (softmax yHat c) := by
    rw [Finset.sum_eq_single c]
    · simp
    · intro b _ hb
      simp [Pi.single_eq_of_ne hb]
    · intro hc
      exact absurd (Finset.mem_univ c) hc
  rw [hsum]

/-- On any one-hot label, the cross-entropy loss is nonnegative (and strictly positive when
`1 < nc`). -/
theorem crossEntropyLoss_oneHot_nonneg {nc : ℕ} [NeZero nc] (c : Fin nc) (yHat : Fin nc → ℝ) :
    0 ≤ crossEntropyLoss (Pi.single c 1) yHat := by
  rw [crossEntropyLoss_oneHot_eq, neg_nonneg]
  exact Real.log_nonpos (softmax_pos yHat c).le (softmax_le_one yHat c)

/-- On any one-hot label with `1 < nc` candidate subjects, the cross-entropy loss is strictly
positive. -/
theorem crossEntropyLoss_oneHot_pos {nc : ℕ} (hnc : 1 < nc) (c : Fin nc) (yHat : Fin nc → ℝ) :
    0 < crossEntropyLoss (Pi.single c 1) yHat := by
  have : NeZero nc := ⟨by omega⟩
  rw [crossEntropyLoss_oneHot_eq, neg_pos]
  exact Real.log_neg (softmax_pos yHat c) (softmax_lt_one hnc yHat c)

end Papers.arxiv_2402_15797
