module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddhant Dutta, Nouhaila Innan, Sadok Ben
   Yahia, Muhammad Shafique, David Esteban Bernal Neira, "MQFL-FHE: Multimodal Quantum Federated
   Learning Framework with Fully Homomorphic Encryption", arXiv:2412.01858,
   https://arxiv.org/abs/2412.01858, DOI: https://doi.org/10.1109/IJCNN64981.2025.11228914.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.GameTheory.PredictionMarket.LMSR
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2412_01858.CKKSFedAvg
public import Papers.arxiv_2412_01858.NoiseStabilization
public import Papers.arxiv_2412_01858.QuantumCircuits

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scaled Dot-Product Attention, MQMoE Gating, and End-to-End Witnesses

Formalizes the attention fusion and Multimodal Quantum Mixture of Experts (MQMoE) architecture of
`arXiv:2412.01858` (Section 4.2 Eq. (8) `main.tex:228`; Section 4.3 Eqs. (10)–(11)
`main.tex:250–257`; Fig. 2 `main.tex:245`), reusing `Cslib.GameTheory.PredictionMarket.lmsrPrice`
and `Cslib.Quantum` under standard Lean axioms.

## Main definitions

* `softmax`: standard softmax probability vector via `Cslib.GameTheory.PredictionMarket.lmsrPrice`.
* `attentionWeights`, `scaledDotProductAttention`: Eq. (8) scaled dot-product attention
  `softmax(Q Kᵀ / √d_k) V` (`main.tex:228`).
* `mqmoeGate`, `quantumExpertOutput`, `mqmoeOutput`: Eq. (10)–(11) MQMoE gating network
  `g_k(x) = softmax(W_g φ(x))`, quantum expert output `e_{k,j}(x) = U_j(θ_j) |x⟩`, and gated
  mixture `y_k = ∑_j g_{k,j} e_{k,j}(x)` (`main.tex:250–257`).

## Main results

* `softmax_pos`, `sum_softmax`, `softmax_le_one`, `softmax_add_const`, `softmax_le_softmax_iff`:
  strict positivity, probability-simplex normalization, shift invariance, and order preservation.
* `scaledDotProductAttention_eq_mul`, `scaledDotProductAttention_row_norm_le`,
  `scaledDotProductAttention_add_const_row`: matrix form, row-wise norm contraction, and
  translation equivariance of Eq. (8).
* `norm_quantumExpertOutput`, `norm_mqmoeOutput_le`, `norm_mqmoeOutput_angleEncoded_le_one`:
  exact expert unitarity and convex-hull norm confinement `‖y_k‖ ≤ ‖|x⟩‖` of Eqs. (10)–(11).
* `mqmoeOutput_pqc_joint_perturbation_bound`: joint perturbation stability of MQMoE under
  simultaneous gating, input-state, and FHE expert-parameter perturbations.
* `nonvacuity_biological_mqmoe_6qubit`: concrete non-degenerate intended-domain witness
  (2-expert 6-qubit MQMoE, 10-client non-uniform FedAvg, cyclotomic ciphertext ring, and
  non-degenerate `SO(3)` rotation period `2π / 5`).
-/

public section

namespace Papers.arxiv_2412_01858

open Matrix
open scoped Real

/-! ### 1. Softmax via `Cslib.GameTheory.PredictionMarket.lmsrPrice` -/

/-- Standard softmax probability vector `softmax(z)_j = exp(z_j) / ∑_l exp(z_l)`, realized directly
as `Cslib.GameTheory.PredictionMarket.lmsrPrice 1`. -/
noncomputable def softmax {m : ℕ} (z : Fin m → ℝ) : Fin m → ℝ :=
  Cslib.GameTheory.PredictionMarket.lmsrPrice 1 z

/-- Component formula for `softmax`. -/
theorem softmax_apply {m : ℕ} (z : Fin m → ℝ) (j : Fin m) :
    softmax z j = Real.exp (z j) / ∑ l : Fin m, Real.exp (z l) := by
  simp [softmax, Cslib.GameTheory.PredictionMarket.lmsrPrice_apply]

/-- Every softmax weight is strictly positive when `m > 0`. -/
theorem softmax_pos {m : ℕ} [NeZero m] (z : Fin m → ℝ) (j : Fin m) :
    0 < softmax z j :=
  Cslib.GameTheory.PredictionMarket.lmsrPrice_pos 1 z j

/-- Softmax weights sum to `1` when `m > 0`. -/
theorem sum_softmax {m : ℕ} [NeZero m] (z : Fin m → ℝ) :
    ∑ j : Fin m, softmax z j = 1 :=
  Cslib.GameTheory.PredictionMarket.sum_lmsrPrice 1 z

/-- Every softmax weight is at most `1` when `m > 0`. -/
theorem softmax_le_one {m : ℕ} [NeZero m] (z : Fin m → ℝ) (j : Fin m) :
    softmax z j ≤ 1 := by
  rw [← sum_softmax z]
  exact Finset.single_le_sum (fun l _ => (softmax_pos z l).le) (Finset.mem_univ j)

/-- Shift invariance of softmax: adding a constant `c` to every logit leaves `softmax` unchanged. -/
theorem softmax_add_const {m : ℕ} (z : Fin m → ℝ) (c : ℝ) :
    softmax (fun j => z j + c) = softmax z :=
  Cslib.GameTheory.PredictionMarket.lmsrPrice_add_const z c

/-- Order preservation of softmax: `softmax z i ≤ softmax z j ↔ z i ≤ z j`. -/
theorem softmax_le_softmax_iff {m : ℕ} [NeZero m] (z : Fin m → ℝ) (i j : Fin m) :
    softmax z i ≤ softmax z j ↔ z i ≤ z j := by
  have hden : 0 < ∑ l : Fin m, Real.exp (z l) :=
    Finset.sum_pos (fun l _ => Real.exp_pos (z l)) Finset.univ_nonempty
  simp only [softmax_apply, div_le_div_iff_of_pos_right hden, Real.exp_le_exp]

/-! ### 2. Scaled Dot-Product Attention (Section 4.2 Eq. (8), `main.tex:228`) -/

/-- Row-wise scaled dot-product attention weights `softmax((Q Kᵀ)_i / √d_k)` (`main.tex:228`). -/
noncomputable def attentionWeights {n_q n_k d_k : ℕ}
    (Q : Matrix (Fin n_q) (Fin d_k) ℝ) (K : Matrix (Fin n_k) (Fin d_k) ℝ)
    (i : Fin n_q) : Fin n_k → ℝ :=
  Cslib.GameTheory.PredictionMarket.lmsrPrice (Real.sqrt (d_k : ℝ)) (fun j => (Q * Kᵀ) i j)

/-- Scaled dot-product attention `Attention(Q, K, V) = softmax(Q Kᵀ / √d_k) V` (Eq. (8),
`main.tex:228`). -/
noncomputable def scaledDotProductAttention {n_q n_k d_k d_v : ℕ}
    (Q : Matrix (Fin n_q) (Fin d_k) ℝ) (K : Matrix (Fin n_k) (Fin d_k) ℝ)
    (V : Matrix (Fin n_k) (Fin d_v) ℝ) : Matrix (Fin n_q) (Fin d_v) ℝ :=
  Matrix.of fun i r => ∑ j : Fin n_k, attentionWeights Q K i j * V j r

/-- Matrix-product form of Eq. (8):
`scaledDotProductAttention Q K V = Matrix.of (attentionWeights Q K) * V`. -/
theorem scaledDotProductAttention_eq_mul {n_q n_k d_k d_v : ℕ}
    (Q : Matrix (Fin n_q) (Fin d_k) ℝ) (K : Matrix (Fin n_k) (Fin d_k) ℝ)
    (V : Matrix (Fin n_k) (Fin d_v) ℝ) :
    scaledDotProductAttention Q K V = Matrix.of (attentionWeights Q K) * V := by
  ext i r
  simp [scaledDotProductAttention, Matrix.mul_apply]

/-- Every attention weight is strictly positive when `n_k > 0`. -/
theorem attentionWeights_pos {n_q n_k d_k : ℕ} [NeZero n_k]
    (Q : Matrix (Fin n_q) (Fin d_k) ℝ) (K : Matrix (Fin n_k) (Fin d_k) ℝ)
    (i : Fin n_q) (j : Fin n_k) :
    0 < attentionWeights Q K i j :=
  Cslib.GameTheory.PredictionMarket.lmsrPrice_pos _ _ j

/-- Attention weights in each query row sum to `1` when `n_k > 0`. -/
theorem sum_attentionWeights_eq_one {n_q n_k d_k : ℕ} [NeZero n_k]
    (Q : Matrix (Fin n_q) (Fin d_k) ℝ) (K : Matrix (Fin n_k) (Fin d_k) ℝ)
    (i : Fin n_q) :
    ∑ j : Fin n_k, attentionWeights Q K i j = 1 :=
  Cslib.GameTheory.PredictionMarket.sum_lmsrPrice _ _

/-- Row-wise Euclidean norm stability of Eq. (8) scaled dot-product attention:
if every row of `V` has Euclidean norm at most `M`, then every output row of `Attention(Q, K, V)`
also has Euclidean norm at most `M`. -/
theorem scaledDotProductAttention_row_norm_le {n_q n_k d_k d_v : ℕ} [NeZero n_k]
    (Q : Matrix (Fin n_q) (Fin d_k) ℝ) (K : Matrix (Fin n_k) (Fin d_k) ℝ)
    (V : Matrix (Fin n_k) (Fin d_v) ℝ) {M : ℝ}
    (hV : ∀ j : Fin n_k, ‖WithLp.toLp 2 (V j)‖ ≤ M) (i : Fin n_q) :
    ‖WithLp.toLp 2 (scaledDotProductAttention Q K V i)‖ ≤ M := by
  have hrow : WithLp.toLp 2 (scaledDotProductAttention Q K V i) =
      ∑ j : Fin n_k, attentionWeights Q K i j • WithLp.toLp 2 (V j) := by
    ext r
    simp [scaledDotProductAttention, Finset.sum_apply]
  rw [hrow]
  calc ‖∑ j : Fin n_k, attentionWeights Q K i j • WithLp.toLp 2 (V j)‖
      ≤ ∑ j : Fin n_k, ‖attentionWeights Q K i j • WithLp.toLp 2 (V j)‖ := norm_sum_le _ _
    _ = ∑ j : Fin n_k, attentionWeights Q K i j * ‖WithLp.toLp 2 (V j)‖ := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (attentionWeights_pos Q K i j)]
    _ ≤ ∑ j : Fin n_k, attentionWeights Q K i j * M := by
        refine Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (hV j) (attentionWeights_pos Q K i j).le
    _ = (∑ j : Fin n_k, attentionWeights Q K i j) * M := (Finset.sum_mul _ _ _).symm
    _ = M := by rw [sum_attentionWeights_eq_one Q K i, one_mul]

/-- Value-shift equivariance of Eq. (8): adding a constant row vector `v₀` to every row of `V`
shifts every output row of `Attention(Q, K, V)` by `v₀`. -/
theorem scaledDotProductAttention_add_const_row {n_q n_k d_k d_v : ℕ} [NeZero n_k]
    (Q : Matrix (Fin n_q) (Fin d_k) ℝ) (K : Matrix (Fin n_k) (Fin d_k) ℝ)
    (V : Matrix (Fin n_k) (Fin d_v) ℝ) (v₀ : Fin d_v → ℝ) (i : Fin n_q) (r : Fin d_v) :
    scaledDotProductAttention Q K (Matrix.of fun j c => V j c + v₀ c) i r =
      scaledDotProductAttention Q K V i r + v₀ r := by
  simp only [scaledDotProductAttention, Matrix.of_apply, mul_add, Finset.sum_add_distrib,
    ← Finset.sum_mul, sum_attentionWeights_eq_one, one_mul]

/-! ### 3. MQMoE Gating and Quantum Experts (Section 4.3 Eqs. (10)–(11), `main.tex:250–257`) -/

/-- MQMoE gating weights `g_k(x) = softmax(W_g · φ(x))` (Eq. (10), `main.tex:251`). -/
noncomputable def mqmoeGate {m d : ℕ} (W_g : Matrix (Fin m) (Fin d) ℝ) (φx : Fin d → ℝ) :
    Fin m → ℝ :=
  softmax (W_g *ᵥ φx)

/-- Single quantum expert output `e_{k,j}(x) = U_j(θ_j) |x⟩` (Eq. (11), `main.tex:256`). -/
noncomputable def quantumExpertOutput {n : ℕ} (C : Cslib.Quantum.Circuit n)
    (x : Cslib.Quantum.Qubits n) : Cslib.Quantum.Qubits n :=
  Cslib.Quantum.Circuit.eval C x

/-- Gated MQMoE output `y_k = ∑_{j=1}^m g_{k,j}(x) · e_{k,j}(x)` (Eq. (10), `main.tex:252`). -/
noncomputable def mqmoeOutput {m d n : ℕ} (W_g : Matrix (Fin m) (Fin d) ℝ) (φx : Fin d → ℝ)
    (experts : Fin m → Cslib.Quantum.Circuit n) (x : Cslib.Quantum.Qubits n) :
    Cslib.Quantum.Qubits n :=
  ∑ j : Fin m, (mqmoeGate W_g φx j : ℂ) • quantumExpertOutput (experts j) x

/-- Every MQMoE gating weight is strictly positive (`m > 0`). -/
theorem mqmoeGate_pos {m d : ℕ} [NeZero m] (W_g : Matrix (Fin m) (Fin d) ℝ) (φx : Fin d → ℝ)
    (j : Fin m) :
    0 < mqmoeGate W_g φx j :=
  softmax_pos _ j

/-- MQMoE gating weights form a probability simplex (`∑_j g_{k,j}(x) = 1`, `m > 0`). -/
theorem sum_mqmoeGate_eq_one {m d : ℕ} [NeZero m] (W_g : Matrix (Fin m) (Fin d) ℝ)
    (φx : Fin d → ℝ) :
    ∑ j : Fin m, mqmoeGate W_g φx j = 1 :=
  sum_softmax _

/-- Every quantum expert preserves the Euclidean state norm (Eq. (11) & Eq. (12)):
`‖e_{k,j}(x)‖ = ‖|x⟩‖`. -/
theorem norm_quantumExpertOutput {n : ℕ} (C : Cslib.Quantum.Circuit n)
    (x : Cslib.Quantum.Qubits n) :
    ‖quantumExpertOutput C x‖ = ‖x‖ :=
  Cslib.Quantum.Circuit.norm_eval C x

/-- Norm confinement of the MQMoE gated mixture (Eqs. (10)–(11)):
for any `m > 0` unitary quantum experts, `‖y_k‖ ≤ ‖|x⟩‖`. -/
theorem norm_mqmoeOutput_le {m d n : ℕ} [NeZero m] (W_g : Matrix (Fin m) (Fin d) ℝ)
    (φx : Fin d → ℝ) (experts : Fin m → Cslib.Quantum.Circuit n)
    (x : Cslib.Quantum.Qubits n) :
    ‖mqmoeOutput W_g φx experts x‖ ≤ ‖x‖ := by
  calc ‖mqmoeOutput W_g φx experts x‖
      ≤ ∑ j : Fin m, ‖(mqmoeGate W_g φx j : ℂ) • quantumExpertOutput (experts j) x‖ :=
          norm_sum_le _ _
    _ = ∑ j : Fin m, mqmoeGate W_g φx j * ‖x‖ := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (mqmoeGate_pos W_g φx j),
          norm_quantumExpertOutput]
    _ = (∑ j : Fin m, mqmoeGate W_g φx j) * ‖x‖ := (Finset.sum_mul _ _ _).symm
    _ = ‖x‖ := by rw [sum_mqmoeGate_eq_one W_g φx, one_mul]

/-- For an Eq. (3) angle-encoded multimodal input `|x⟩ = angleEncodedState feat`, the MQMoE output
lies in the closed unit ball `‖y_k‖ ≤ 1`. -/
theorem norm_mqmoeOutput_angleEncoded_le_one {m d n : ℕ} [NeZero m]
    (W_g : Matrix (Fin m) (Fin d) ℝ) (φx : Fin d → ℝ)
    (experts : Fin m → Cslib.Quantum.Circuit n) (feat : Fin n → ℝ) :
    ‖mqmoeOutput W_g φx experts (angleEncodedState feat)‖ ≤ 1 := by
  simpa [norm_angleEncodedState] using
    norm_mqmoeOutput_le W_g φx experts (angleEncodedState feat)

/-- **Joint perturbation stability of MQMoE with PQC experts**:
under simultaneous perturbation of gating matrices/features `(W_g, φx) ↦ (W'_g, φx')`, input
quantum state `x ↦ x'`, and each expert's Eq. (6) PQC parameters `θ j ↦ θ' j` (e.g. from FHE
noise), the MQMoE output deviation decomposes cleanly into gating error, input-state error, and
gated average of expert PQC parameter errors:
`‖y' - y‖ ≤ (∑_j |g'_j - g_j|) ‖x'‖ + ‖x' - x‖`
`  + (∑_j g_j ∑_{l,i} 2 |sin((θ'_{j,l,i} - θ_{j,l,i})/4)|) ‖x‖`. -/
theorem mqmoeOutput_pqc_joint_perturbation_bound {m d L n : ℕ} [NeZero m]
    (W_g W'_g : Matrix (Fin m) (Fin d) ℝ) (φx φx' : Fin d → ℝ)
    (θ θ' : Fin m → Fin L → Fin n → ℝ) (x x' : Cslib.Quantum.Qubits n) :
    ‖mqmoeOutput W'_g φx' (fun j => pqcCircuit (θ' j)) x' -
        mqmoeOutput W_g φx (fun j => pqcCircuit (θ j)) x‖ ≤
      (∑ j : Fin m, |mqmoeGate W'_g φx' j - mqmoeGate W_g φx j|) * ‖x'‖ +
        ‖x' - x‖ +
        (∑ j : Fin m, mqmoeGate W_g φx j *
          ∑ l : Fin L, ∑ i : Fin n, 2 * |Real.sin ((θ' j l i - θ j l i) / 4)|) * ‖x‖ := by
  set g := mqmoeGate W_g φx
  set g' := mqmoeGate W'_g φx'
  set e := fun j => quantumExpertOutput (pqcCircuit (θ j)) x
  set e' := fun j => quantumExpertOutput (pqcCircuit (θ' j)) x'
  set emid := fun j => quantumExpertOutput (pqcCircuit (θ' j)) x
  have hsum_sub :
      mqmoeOutput W'_g φx' (fun j => pqcCircuit (θ' j)) x' -
          mqmoeOutput W_g φx (fun j => pqcCircuit (θ j)) x =
        ∑ j : Fin m,
          (((g' j - g j : ℝ) : ℂ) • e' j +
            (g j : ℂ) • (e' j - emid j) +
            (g j : ℂ) • (emid j - e j)) := by
    simp only [mqmoeOutput, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [g, g', e, e', emid, Complex.ofReal_sub, sub_smul, smul_sub]
    abel
  rw [hsum_sub]
  have hterm (j : Fin m) :
      ‖((g' j - g j : ℝ) : ℂ) • e' j +
          (g j : ℂ) • (e' j - emid j) +
          (g j : ℂ) • (emid j - e j)‖ ≤
        |g' j - g j| * ‖x'‖ + g j * ‖x' - x‖ +
          (g j * ∑ l : Fin L, ∑ i : Fin n, 2 * |Real.sin ((θ' j l i - θ j l i) / 4)|) * ‖x‖ := by
    have h1 : ‖((g' j - g j : ℝ) : ℂ) • e' j‖ = |g' j - g j| * ‖x'‖ := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, norm_quantumExpertOutput]
    have h2 : ‖(g j : ℂ) • (e' j - emid j)‖ = g j * ‖x' - x‖ := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (mqmoeGate_pos W_g φx j)]
      congr 1
      exact pqcCircuit_state_error_invariant (θ' j) x x'
    have h3 : ‖(g j : ℂ) • (emid j - e j)‖ ≤
        (g j * ∑ l : Fin L, ∑ i : Fin n, 2 * |Real.sin ((θ' j l i - θ j l i) / 4)|) * ‖x‖ := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (mqmoeGate_pos W_g φx j),
        mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (pqcCircuit_param_perturbation_bound (θ j) (θ' j) x) (mqmoeGate_pos W_g φx j).le
    calc ‖((g' j - g j : ℝ) : ℂ) • e' j + (g j : ℂ) • (e' j - emid j) +
            (g j : ℂ) • (emid j - e j)‖
        ≤ ‖((g' j - g j : ℝ) : ℂ) • e' j + (g j : ℂ) • (e' j - emid j)‖ +
            ‖(g j : ℂ) • (emid j - e j)‖ := norm_add_le _ _
      _ ≤ ‖((g' j - g j : ℝ) : ℂ) • e' j‖ + ‖(g j : ℂ) • (e' j - emid j)‖ +
            ‖(g j : ℂ) • (emid j - e j)‖ := add_le_add (norm_add_le _ _) le_rfl
      _ ≤ |g' j - g j| * ‖x'‖ + g j * ‖x' - x‖ +
            (g j * ∑ l : Fin L, ∑ i : Fin n, 2 * |Real.sin ((θ' j l i - θ j l i) / 4)|) * ‖x‖ := by
          linarith
  calc ‖∑ j : Fin m,
          (((g' j - g j : ℝ) : ℂ) • e' j +
            (g j : ℂ) • (e' j - emid j) +
            (g j : ℂ) • (emid j - e j))‖
      ≤ ∑ j : Fin m,
          ‖((g' j - g j : ℝ) : ℂ) • e' j +
            (g j : ℂ) • (e' j - emid j) +
            (g j : ℂ) • (emid j - e j)‖ := norm_sum_le _ _
    _ ≤ ∑ j : Fin m,
          (|g' j - g j| * ‖x'‖ + g j * ‖x' - x‖ +
            (g j * ∑ l : Fin L, ∑ i : Fin n, 2 * |Real.sin ((θ' j l i - θ j l i) / 4)|) * ‖x‖) :=
        Finset.sum_le_sum fun j _ => hterm j
    _ = (∑ j : Fin m, |g' j - g j|) * ‖x'‖ +
          (∑ j : Fin m, g j) * ‖x' - x‖ +
          (∑ j : Fin m, g j *
            ∑ l : Fin L, ∑ i : Fin n, 2 * |Real.sin ((θ' j l i - θ j l i) / 4)|) * ‖x‖ := by
        simp only [Finset.sum_add_distrib, ← Finset.sum_mul]
    _ = (∑ j : Fin m, |g' j - g j|) * ‖x'‖ + ‖x' - x‖ +
          (∑ j : Fin m, g j *
            ∑ l : Fin L, ∑ i : Fin n, 2 * |Real.sin ((θ' j l i - θ j l i) / 4)|) * ‖x‖ := by
        rw [sum_mqmoeGate_eq_one W_g φx, one_mul]

/-! ### 4. Intended-domain joint non-vacuity witness (`main.tex:245, 308, 466–489`) -/

/-- **Non-degenerate intended-domain witness** simultaneously inhabiting the paper's 6-qubit
biological 2-expert MQMoE (Fig. 2, `main.tex:245`), 10-client non-uniform Algorithm 1 sample
aggregation (Table 2, `main.tex:308`), exact cyclotomic ciphertext ring `ℤ[X]/(X^8 + 1)`, and
Appendix A periodic `SO(3)` rotation `(φ, θ, ψ) = (1, 3, 3)` with period `2π / 5`. -/
theorem nonvacuity_biological_mqmoe_6qubit :
    ∃ (feat : Fin 6 → ℝ) (W_g : Matrix (Fin 2) (Fin 2) ℝ) (φx : Fin 2 → ℝ)
      (θ : Fin 2 → Fin 2 → Fin 6 → ℝ) (samples : Fin 10 → ℕ)
      (s ct₁ ct₂ rk : CKKSCiphertext 16),
      -- 6-qubit angle encoding is normalized
      ‖angleEncodedState feat‖ = 1 ∧
      -- 2-expert MQMoE has strictly distinct positive gating weights summing to 1 and norm ≤ 1
      0 < mqmoeGate W_g φx 0 ∧ 0 < mqmoeGate W_g φx 1 ∧
      mqmoeGate W_g φx 0 ≠ mqmoeGate W_g φx 1 ∧
      ‖mqmoeOutput W_g φx (fun j => pqcCircuit (θ j)) (angleEncodedState feat)‖ ≤ 1 ∧
      -- 10-client non-uniform Algorithm 1 weights sum to 1
      0 < totalSamples samples ∧ ∑ k : Fin 10, clientWeight samples k = 1 ∧
      -- Nontrivial cyclotomic RLWE ciphertext arithmetic in ℤ[X]/(X^8 + 1) = ℤ[X]/(Φ_{16})
      Polynomial.cyclotomic 16 ℤ = Polynomial.X ^ 8 + 1 ∧
      ct₁.decryptRing s.c0 ≠ 0 ∧
      ((ct₁.mulRaw ct₂).relinearize rk).decryptRing s.c0 =
        ct₁.decryptRing s.c0 * ct₂.decryptRing s.c0 ∧
      -- Non-degenerate Appendix A periodic SO(3) oscillation with period T = 2π / 5
      0 < (3 : ℝ) ^ 2 + (1 + 3) ^ 2 ∧
      rotationSP 1 3 3 (oscillationPeriod 1 3 3) = 1 ∧
      rotationSP 1 3 3 (oscillationPeriod 1 3 3 / 2) ≠ 1 := by
  let feat : Fin 6 → ℝ := fun i => ((i : ℕ) + 1 : ℝ) / 6
  let W_g : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 2]]
  let φx : Fin 2 → ℝ := ![1, 1]
  let θ : Fin 2 → Fin 2 → Fin 6 → ℝ := fun j l i => ((j : ℕ) + (l : ℕ) + (i : ℕ) + 1 : ℝ) / 10
  let samples : Fin 10 → ℕ := fun k => (k : ℕ) + 1
  let sk : TauCeti.Cyclotomic 16 := TauCeti.Cyclotomic.zeta 16
  let s : CKKSCiphertext 16 := ⟨sk, 0⟩
  let ct₁ : CKKSCiphertext 16 := ⟨1, sk⟩
  let ct₂ : CKKSCiphertext 16 := ⟨1, 1⟩
  let rk : CKKSCiphertext 16 := ⟨sk ^ 2, 0⟩
  refine ⟨feat, W_g, φx, θ, samples, s, ct₁, ct₂, rk,
    norm_angleEncodedState feat, mqmoeGate_pos W_g φx 0, mqmoeGate_pos W_g φx 1, ?_,
    norm_mqmoeOutput_angleEncoded_le_one W_g φx (fun j => pqcCircuit (θ j)) feat,
    ?_, ?_, ?_, ?_, ?_, by norm_num, rotationSP_period (by norm_num), ?_⟩
  · -- Distinct gating weights: `(W_g *ᵥ φx) 0 = 1 < 2 = (W_g *ᵥ φx) 1`
    intro heq
    have hle : mqmoeGate W_g φx 1 ≤ mqmoeGate W_g φx 0 := le_of_eq heq.symm
    have h21 : (W_g *ᵥ φx) 1 ≤ (W_g *ᵥ φx) 0 := (softmax_le_softmax_iff (W_g *ᵥ φx) 1 0).mp hle
    have hvals : (W_g *ᵥ φx) 0 = 1 ∧ (W_g *ᵥ φx) 1 = 2 := by
      constructor <;>
        simp [W_g, φx, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    linarith
  · -- `totalSamples samples > 0`
    exact totalSamples_pos (k := (0 : Fin 10)) (by simp [samples])
  · -- `∑ k, clientWeight samples k = 1`
    exact sum_clientWeight_eq_one (totalSamples_pos (k := (0 : Fin 10)) (by simp [samples]))
  · -- `Polynomial.cyclotomic 16 ℤ = X^8 + 1`
    simpa using cyclotomic_two_pow_succ 3
  · -- `ct₁.decryptRing sk = 1 + sk^2 ≠ 0`
    have hdec : ct₁.decryptRing s.c0 = 1 + sk ^ 2 := by
      simp [ct₁, s, CKKSCiphertext.decryptRing_mk, sq]
    rw [hdec]
    intro h0
    have hcoeff := congrArg (fun x : TauCeti.Cyclotomic 16 => x.coeffs) h0
    revert hcoeff
    decide
  · -- Relinearized multiplication exact with zero relinearization error
    have hrk : rk.decryptRing s.c0 = s.c0 ^ 2 + 0 := by
      simp [rk, s, CKKSCiphertext.decryptRing_mk]
    simpa [add_zero, mul_zero] using
      CKKSCiphertext.decryptRing_relinearize_mulRaw s.c0 ct₁ ct₂ rk
        (ct₁.decryptRing s.c0) (ct₂.decryptRing s.c0) 0 0 0 (by ring) (by ring) hrk
  · -- Half-period rotation is not the identity (`trace = 1 + 2 cos π = -1 ≠ 3`)
    intro h1
    have htr := congrArg Matrix.trace h1
    rw [trace_rotationSP] at htr
    have harg : oscillationPeriod 1 3 3 / 2 * angularFreq 1 3 3 = Real.pi := by
      have hmul : oscillationPeriod 1 3 3 * angularFreq 1 3 3 = 2 * Real.pi :=
        oscillationPeriod_mul_angularFreq (by norm_num)
      linarith
    rw [harg, Real.cos_pi] at htr
    have htr1 : (1 : Matrix (Fin 3) (Fin 3) ℝ).trace = 3 := by simp
    linarith

end Papers.arxiv_2412_01858
