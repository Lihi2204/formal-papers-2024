module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Katende, "Decentralized Neural
   Networks for Robust and Scalable Eigenvalue Computation", arXiv:2409.06746 (v2),
   https://arxiv.org/abs/2409.06746. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_06746.NeuralNetTraining
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-!
# Computational Complexity and Centralized Comparison (`arXiv:2409.06746v2`, §4.3 & §4.5)

This module formalizes Theorem 3 (Per-Iteration Complexity) from Section 4.3 and the comparison
with centralized eigenvalue computation from Section 4.5 of Ronald Katende,
*"Decentralized Neural Networks for Robust and Scalable Eigenvalue Computation"*
(`arXiv:2409.06746v2`).

All complexity metrics are grounded directly in `NeuralNetwork.ANN` arithmetic operations (`FLOPs`
across layers of `NeuralNetwork.ANNChain`) and formalized using `Mathlib` `Asymptotics.IsBigO` and
`Asymptotics.IsLittleO`.

## Main declarations

- **True `NeuralNetwork.ANN` arithmetic operation counts (§4.3 Theorem 3, lines 299–314)**:
  - `affineLayerFlops`, `annChainFlops`, `annFlops`: exact arithmetic FLOPs
    (multiply-accumulate, bias additions, and hidden activations) to evaluate any
    `NeuralNetwork.ANN` forward pass.
  - `annFlops_twoLayerEigenANN`: exact closed-form operation count of `twoLayerEigenANN` on a
    flattened $b \times b$ principal submatrix input of dimension $b^2$.
  - `neighborBroadcastScalars`, `neighborExchangeOps`: per-iteration scalar communication volume
    per agent ($1$ scalar value per tracked eigenvalue).
  - `thm3_per_iteration_complexity`, `thm3_per_iteration_complexity_general_ann`:
    `Asymptotics.IsBigO` verification that
    (1) each agent's local `twoLayerEigenANN` evaluation cost (and more generally any
    fixed-architecture `NeuralNetwork.ANN` of arbitrary depth) on an $n_i \times n_i$ submatrix is
    $O(n_i^2)$ (`=O[atTop] (fun b : ℕ ↦ (b : ℝ) ^ 2)`), both for fixed output count and for full
    $n_i$-eigenvalue output; and
    (2) each agent exchanges $O(1)$ (`=O[atTop] (fun _ : ℕ ↦ (1 : ℝ))`) scalar values per
    iteration (and $O(1)$ total neighbor messages under bounded graph degree).
- **Comparison with centralized eigensolvers (§4.5, lines 375–382)**:
  - `centralizedEigenFlops`: dense centralized eigensolver workload $c_{\mathrm{cent}} n^3$.
  - `comparison_distributed_vs_centralized`: `Asymptotics.IsLittleO` strict dominance
    $o(n^3)$ both as block size $b \to \infty$ (`m` fixed) and under horizontal agent scaling
    $m \to \infty$ (per-agent cost $O(1)$ vs. centralized $\Theta(m^3)$), plus exact finite-size
    and parallel concurrency speedup inequalities for $n = m b$.

## Source correspondence

Corresponds to `Distributed_NN_Eigen_Paper.tex`
(`arXiv:2409.06746v2`):
- §4.3 (`lines 297–315`, Theorem 3): `annFlops`, `neighborBroadcastScalars`,
  `thm3_per_iteration_complexity`.
- §4.5 (`lines 375–382`, Comparison with Centralized Methods): `centralizedEigenFlops`,
  `comparison_distributed_vs_centralized`.
-/

public section

namespace Papers.arxiv_2409_06746

open Asymptotics Filter
open scoped BigOperators

/-! ### 1. Arithmetic FLOPs of `NeuralNetwork.ANN` and Theorem 3 (`§4.3 lines 299–314`) -/

section Theorem3Complexity

/-- Exact arithmetic FLOP count for one `NeuralNetwork.AffineLayer` evaluation
$\mathbf{W}\mathbf{x} + \mathbf{b}$ with input dimension `inDim` and output dimension `outDim`:
`outDim * inDim` multiplications, `outDim * inDim` accumulation/bias additions, and `outDim` bias
terms (`outDim * (2 * inDim + 1)`). -/
def affineLayerFlops {inDim outDim : ℕ} (_L : NeuralNetwork.AffineLayer inDim outDim) : ℕ :=
  outDim * (2 * inDim + 1)

/-- Definitional expansion of `affineLayerFlops`. -/
@[simp, grind =]
theorem affineLayerFlops_eq {inDim outDim : ℕ} (L : NeuralNetwork.AffineLayer inDim outDim) :
    affineLayerFlops L = outDim * (2 * inDim + 1) := by
  rfl

/-- Exact arithmetic FLOP count of a multi-layer `NeuralNetwork.ANNChain` forward pass, counting
`affineLayerFlops L + k` (hidden activation evaluations on each intermediate layer of width `k`). -/
def annChainFlops : {m n : ℕ} → NeuralNetwork.ANNChain m n → ℕ
  | _, _, .single L => affineLayerFlops L
  | _, _, .cons (k := k) L tail => affineLayerFlops L + k + annChainFlops tail

/-- `annChainFlops` for a single-layer chain. -/
@[simp, grind =]
theorem annChainFlops_single {m n : ℕ} (L : NeuralNetwork.AffineLayer m n) :
    annChainFlops (.single L) = n * (2 * m + 1) := by
  rfl

/-- `annChainFlops` for a `cons` chain. -/
@[simp, grind =]
theorem annChainFlops_cons {m k n : ℕ} (head : NeuralNetwork.AffineLayer m k)
    (tail : NeuralNetwork.ANNChain k n) :
    annChainFlops (.cons head tail) = k * (2 * m + 2) + annChainFlops tail := by
  simp only [annChainFlops, affineLayerFlops_eq]
  ring

/-- Total arithmetic FLOP count of evaluating a `NeuralNetwork.ANN` forward pass. -/
def annFlops (Φ : NeuralNetwork.ANN) : ℕ :=
  annChainFlops Φ.chain

/-- Definitional expansion of `annFlops`. -/
theorem annFlops_def (Φ : NeuralNetwork.ANN) :
    annFlops Φ = annChainFlops Φ.chain := by
  rfl

/-- `annFlops` of an explicitly constructed `NeuralNetwork.ANN.mk m n c`. -/
@[simp, grind =]
theorem annFlops_mk (m n : ℕ) (c : NeuralNetwork.ANNChain m n) :
    annFlops (NeuralNetwork.ANN.mk m n c) = annChainFlops c := by
  rfl

/-- Exact FLOP count of `twoLayerEigenANN (b * b) d_hid d_out θ` on a flattened $b \times b$
principal submatrix input of dimension $b^2$:
$$2 d_{\mathrm{hid}}\, b^2 + (2 d_{\mathrm{hid}} + d_{\mathrm{out}}(2 d_{\mathrm{hid}} + 1)).$$ -/
theorem annFlops_twoLayerEigenANN (b d_hid d_out : ℕ)
    (θ : Fin (twoLayerParamDim (b * b) d_hid d_out) → ℝ) :
    annFlops (twoLayerEigenANN (b * b) d_hid d_out θ) =
      2 * d_hid * b ^ 2 + (2 * d_hid + d_out * (2 * d_hid + 1)) := by
  rw [twoLayerEigenANN_eq, annFlops_mk, annChainFlops_cons, annChainFlops_single]
  ring

/-- Scalar values transmitted by one agent to neighbors per iteration (`numEig = 1` when tracking
the smallest eigenvalue, §4.3 line 311). -/
def neighborBroadcastScalars (numEig : ℕ) : ℕ :=
  numEig

/-- Definitional expansion of `neighborBroadcastScalars`. -/
@[simp, grind =]
theorem neighborBroadcastScalars_eq (numEig : ℕ) :
    neighborBroadcastScalars numEig = numEig := by
  rfl

/-- Total per-iteration neighbor-exchange messages sent by agent `i` across `G.neighborFinset i`. -/
def neighborExchangeOps {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (numEig : ℕ) (i : V) : ℕ :=
  G.degree i * neighborBroadcastScalars numEig

/-- Evaluation of `neighborExchangeOps`. -/
theorem neighborExchangeOps_eq {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (numEig : ℕ) (i : V) :
    neighborExchangeOps G numEig i = G.degree i * numEig := by
  rfl

/-- Helper: any quadratic upper bound `(f b : ℝ) ≤ C * (b : ℝ)^2` for `b ≥ 1` implies
`IsBigO atTop (fun b ↦ (f b : ℝ)) (fun b ↦ (b : ℝ) ^ 2)`. -/
private lemma isBigO_nat_sq_of_le {f : ℕ → ℕ} (C : ℝ)
    (hle : ∀ b : ℕ, 1 ≤ b → (f b : ℝ) ≤ C * (b : ℝ) ^ 2) :
    (fun b : ℕ ↦ (f b : ℝ)) =O[atTop] fun b : ℕ ↦ (b : ℝ) ^ 2 := by
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop 1] with b hb
  rw [Real.norm_natCast, Real.norm_of_nonneg (sq_nonneg _)]
  exact hle b hb

/-- Fixed-output $O(b^2)$ arithmetic FLOP bound for `twoLayerEigenANN`. -/
private lemma thm3_comp_fixed_isBigO (d_hid d_out : ℕ)
    (θ_fixed : ∀ b : ℕ, Fin (twoLayerParamDim (b * b) d_hid d_out) → ℝ) :
    (fun b : ℕ ↦ (annFlops (twoLayerEigenANN (b * b) d_hid d_out (θ_fixed b)) : ℝ))
      =O[atTop] fun b : ℕ ↦ (b : ℝ) ^ 2 := by
  refine isBigO_nat_sq_of_le ((4 : ℝ) * d_hid + d_out * (2 * d_hid + 1)) fun b hb ↦ ?_
  rw [annFlops_twoLayerEigenANN]
  have hb_ge : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hsq : (1 : ℝ) ≤ (b : ℝ) ^ 2 := by nlinarith
  have hconst : (0 : ℝ) ≤ 2 * (d_hid : ℝ) + (d_out : ℝ) * (2 * (d_hid : ℝ) + 1) := by
    positivity
  have hmul : 2 * (d_hid : ℝ) + (d_out : ℝ) * (2 * (d_hid : ℝ) + 1) ≤
      (2 * (d_hid : ℝ) + (d_out : ℝ) * (2 * (d_hid : ℝ) + 1)) * (b : ℝ) ^ 2 := by
    simpa using mul_le_mul_of_nonneg_left hsq hconst
  push_cast
  linarith

/-- Full-spectrum $O(b^2)$ arithmetic FLOP bound for `twoLayerEigenANN` with `d_out = b`. -/
private lemma thm3_comp_full_isBigO (d_hid : ℕ)
    (θ_full : ∀ b : ℕ, Fin (twoLayerParamDim (b * b) d_hid b) → ℝ) :
    (fun b : ℕ ↦ (annFlops (twoLayerEigenANN (b * b) d_hid b (θ_full b)) : ℝ))
      =O[atTop] fun b : ℕ ↦ (b : ℝ) ^ 2 := by
  refine isBigO_nat_sq_of_le ((4 : ℝ) * d_hid + (2 * d_hid + 1)) fun b hb ↦ ?_
  rw [annFlops_twoLayerEigenANN]
  have hb_ge : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hle_sq : (b : ℝ) ≤ (b : ℝ) ^ 2 := by nlinarith
  have h1_sq : (1 : ℝ) ≤ (b : ℝ) ^ 2 := by nlinarith
  have hc1 : (0 : ℝ) ≤ 2 * (d_hid : ℝ) := by positivity
  have hc2 : (0 : ℝ) ≤ 2 * (d_hid : ℝ) + 1 := by positivity
  have hm1 : 2 * (d_hid : ℝ) ≤ 2 * (d_hid : ℝ) * (b : ℝ) ^ 2 := by
    simpa using mul_le_mul_of_nonneg_left h1_sq hc1
  have hm2 : (b : ℝ) * (2 * (d_hid : ℝ) + 1) ≤ (2 * (d_hid : ℝ) + 1) * (b : ℝ) ^ 2 := by
    simpa [mul_comm] using mul_le_mul_of_nonneg_left hle_sq hc2
  push_cast
  linarith

/-- **Theorem 3 (Per-Iteration Complexity, §4.3 lines 299–314)**:
1. **Computational Complexity ($O(n_i^2)$)**: For any fixed hidden width `d_hid` and any parameter
   family `θ`, the exact `NeuralNetwork.ANN` arithmetic FLOP count to evaluate
   `twoLayerEigenANN (b * b) d_hid d_out (θ b)` on a flattened $b \times b$ local submatrix is
   $O(b^2)$ (`=O[atTop] (fun b ↦ (b : ℝ) ^ 2)`), both for fixed output width `d_out` and for full
   $b$-eigenvalue output `d_out = b`. Moreover, for any `RowPartition V n` with
   `P.blockSize i ≤ B`, agent `i`'s FLOPs satisfy the explicit quadratic bound in `B`.
2. **Communication Complexity ($O(1)$)**: When tracking a single target eigenvalue (`numEig = 1`),
   each agent broadcasts `neighborBroadcastScalars 1 = 1` scalar value per iteration (`O(1)`
   asymptotically in both `b` and agent count `m`), and in any graph of degree at most `degBound`
   exchanges at most `degBound` scalars per iteration. -/
theorem thm3_per_iteration_complexity (d_hid d_out degBound : ℕ)
    (θ_fixed : ∀ b : ℕ, Fin (twoLayerParamDim (b * b) d_hid d_out) → ℝ)
    (θ_full : ∀ b : ℕ, Fin (twoLayerParamDim (b * b) d_hid b) → ℝ) :
    ((fun b : ℕ ↦ (annFlops (twoLayerEigenANN (b * b) d_hid d_out (θ_fixed b)) : ℝ))
      =O[atTop] fun b : ℕ ↦ (b : ℝ) ^ 2) ∧
    ((fun b : ℕ ↦ (annFlops (twoLayerEigenANN (b * b) d_hid b (θ_full b)) : ℝ))
      =O[atTop] fun b : ℕ ↦ (b : ℝ) ^ 2) ∧
    (∀ {V n : Type*} [Fintype V] [Fintype n] (P : RowPartition V n) (i : V) (B : ℕ),
      P.blockSize i ≤ B →
      ∀ θ : Fin (twoLayerParamDim (P.blockSize i * P.blockSize i) d_hid d_out) → ℝ,
      annFlops (twoLayerEigenANN (P.blockSize i * P.blockSize i) d_hid d_out θ) ≤
        2 * d_hid * B ^ 2 + (2 * d_hid + d_out * (2 * d_hid + 1))) ∧
    ((fun _ : ℕ ↦ (neighborBroadcastScalars 1 : ℝ)) =O[atTop] fun _ : ℕ ↦ (1 : ℝ)) ∧
    (∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ i : V, G.degree i ≤ degBound) → ∀ i : V, neighborExchangeOps G 1 i ≤ degBound) := by
  refine ⟨thm3_comp_fixed_isBigO d_hid d_out θ_fixed,
    thm3_comp_full_isBigO d_hid θ_full, ?_, ?_, ?_⟩
  · intro V n _ _ P i B hn θ
    rw [annFlops_twoLayerEigenANN]
    have hsq : P.blockSize i ^ 2 ≤ B ^ 2 := Nat.pow_le_pow_left hn 2
    nlinarith
  · refine IsBigO.of_bound 1 ?_
    filter_upwards with _
    simp
  · intro V _ G _ hdeg i
    rw [neighborExchangeOps_eq, mul_one]
    exact hdeg i

/-- Exact FLOP count of a single-layer `NeuralNetwork.ANN` with input dimension `b * b` and output
dimension `d_out`. -/
theorem annFlops_single_sq (b d_out : ℕ) (L : NeuralNetwork.AffineLayer (b * b) d_out) :
    annFlops (NeuralNetwork.ANN.mk (b * b) d_out (.single L)) =
      d_out * (2 * b ^ 2 + 1) := by
  simp [sq]

/-- Exact FLOP count of any multi-layer `NeuralNetwork.ANN` with input dimension `b * b`, first
hidden width `d₁`, and arbitrary fixed tail chain `tail : NeuralNetwork.ANNChain d₁ d_out`. -/
theorem annFlops_cons_sq (b d₁ d_out : ℕ) (L : NeuralNetwork.AffineLayer (b * b) d₁)
    (tail : NeuralNetwork.ANNChain d₁ d_out) :
    annFlops (NeuralNetwork.ANN.mk (b * b) d_out (.cons L tail)) =
      d₁ * (2 * b ^ 2 + 2) + annChainFlops tail := by
  simp [sq]

/-- **Theorem 3 (General Fixed-Architecture `NeuralNetwork.ANN` Per-Iteration Complexity,
§4.3 lines 299–314)**:
For ANY fixed feedforward neural-network architecture `NeuralNetwork.ANN` acting on flattened
$b \times b$ local submatrices (either a single affine layer `.single (L₀ b)` or an arbitrary-depth
chain `.cons (L₁ b) tail` with fixed hidden layers and tail `tail`), the exact arithmetic FLOP
count `annFlops` scales as $O(b^2)$ (`=O[atTop] fun b ↦ (b : ℝ) ^ 2`). -/
theorem thm3_per_iteration_complexity_general_ann (d₁ d_out : ℕ)
    (L₀ : ∀ b : ℕ, NeuralNetwork.AffineLayer (b * b) d_out)
    (L₁ : ∀ b : ℕ, NeuralNetwork.AffineLayer (b * b) d₁)
    (tail : NeuralNetwork.ANNChain d₁ d_out) :
    ((fun b : ℕ ↦ (annFlops (NeuralNetwork.ANN.mk (b * b) d_out (.single (L₀ b))) : ℝ))
      =O[atTop] fun b : ℕ ↦ (b : ℝ) ^ 2) ∧
    ((fun b : ℕ ↦ (annFlops (NeuralNetwork.ANN.mk (b * b) d_out (.cons (L₁ b) tail)) : ℝ))
      =O[atTop] fun b : ℕ ↦ (b : ℝ) ^ 2) := by
  refine ⟨?_, ?_⟩
  · refine isBigO_nat_sq_of_le (3 * (d_out : ℝ)) fun b hb ↦ ?_
    rw [annFlops_single_sq]
    have hb_ge : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    have hsq : (1 : ℝ) ≤ (b : ℝ) ^ 2 := by nlinarith
    have hm : (d_out : ℝ) ≤ (d_out : ℝ) * (b : ℝ) ^ 2 := by
      simpa using mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg d_out)
    push_cast
    linarith
  · refine isBigO_nat_sq_of_le (2 * (d₁ : ℝ) + (2 * (d₁ : ℝ) + (annChainFlops tail : ℝ)))
      fun b hb ↦ ?_
    rw [annFlops_cons_sq]
    have hb_ge : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    have hsq : (1 : ℝ) ≤ (b : ℝ) ^ 2 := by nlinarith
    have hc : (0 : ℝ) ≤ 2 * (d₁ : ℝ) + (annChainFlops tail : ℝ) := by positivity
    have hm : 2 * (d₁ : ℝ) + (annChainFlops tail : ℝ) ≤
        (2 * (d₁ : ℝ) + (annChainFlops tail : ℝ)) * (b : ℝ) ^ 2 := by
      simpa using mul_le_mul_of_nonneg_left hsq hc
    push_cast
    linarith

end Theorem3Complexity

/-! ### 2. Comparison with Centralized Methods (`§4.5 lines 375–382`) -/

section CentralizedComparison

/-- Traditional centralized dense eigenvalue computation arithmetic cost $c_{\mathrm{cent}} n^3$
(`§4.5 item (i), line 378`). -/
def centralizedEigenFlops (c_cent n : ℕ) : ℕ :=
  c_cent * n ^ 3

/-- Definitional expansion of `centralizedEigenFlops`. -/
@[simp, grind =]
theorem centralizedEigenFlops_eq (c_cent n : ℕ) :
    centralizedEigenFlops c_cent n = c_cent * n ^ 3 := by
  rfl

/-- **Section 4.5 Comparison with Centralized Methods (`lines 375–382`)**:
For a global matrix of dimension $n = m \cdot b$ partitioned across $m$ agents with local
$b \times b$ submatrix neural networks (`twoLayerEigenANN`):
1. **Asymptotic Lower Load (item (i), `line 378`)**: For fixed $m \ge 1$ and
   $c_{\mathrm{cent}} \ge 1$, each agent's per-iteration ANN evaluation cost is strictly $o((mb)^3)$
   as block size $b \to \infty$ (`Asymptotics.IsLittleO`).
2. **Horizontal Scalability (item (ii), `line 379`)**: As the matrix dimension $n(m) = m \cdot b_0$
   grows proportionally with agent count $m$ at fixed local block size $b_0$, per-agent ANN cost
   remains constant $O(1)$ while centralized cost scales as $\Theta(m^3)$, hence distributed
   per-agent cost is $o(n(m)^3)$ as $m \to \infty$.
3. **Finite-Size Strict Dominance & Concurrency Speedup (items (i) & (iii), `lines 378, 380`)**:
   Whenever $b \ge 1$, $m \ge 2$, $c_{\mathrm{cent}} \ge 1$, both single-agent cost $c b^2$ and
   aggregate $m$-agent cost $m(c b^2)$ are strictly smaller than $c (mb)^3$, and concurrent
   speedup satisfies $m^2 (c b^2) = c (mb)^2$. -/
theorem comparison_distributed_vs_centralized (d_hid d_out c_cent m b₀ : ℕ)
    (hc : 1 ≤ c_cent) (hm : 1 ≤ m) (hb₀ : 1 ≤ b₀)
    (θ_b : ∀ b : ℕ, Fin (twoLayerParamDim (b * b) d_hid b) → ℝ)
    (θ_const : Fin (twoLayerParamDim (b₀ * b₀) d_hid d_out) → ℝ) :
    ((fun b : ℕ ↦ (annFlops (twoLayerEigenANN (b * b) d_hid b (θ_b b)) : ℝ))
      =o[atTop] fun b : ℕ ↦ (centralizedEigenFlops c_cent (m * b) : ℝ)) ∧
    ((fun _ : ℕ ↦ (annFlops (twoLayerEigenANN (b₀ * b₀) d_hid d_out θ_const) : ℝ))
      =o[atTop] fun k : ℕ ↦ (centralizedEigenFlops c_cent (k * b₀) : ℝ)) ∧
    (∀ c k b : ℕ, 1 ≤ c → 2 ≤ k → 1 ≤ b →
      c * b ^ 2 < centralizedEigenFlops c (k * b) ∧
      k * (c * b ^ 2) < centralizedEigenFlops c (k * b) ∧
      k ^ 2 * (c * b ^ 2) = c * (k * b) ^ 2) := by
  have hbig :
      (fun b : ℕ ↦ (annFlops (twoLayerEigenANN (b * b) d_hid b (θ_b b)) : ℝ))
        =O[atTop] fun b : ℕ ↦ (b : ℝ) ^ 2 :=
    thm3_comp_full_isBigO d_hid θ_b
  have hc_pos : (0 : ℝ) < (c_cent : ℝ) := by exact_mod_cast (by omega : 0 < c_cent)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hb₀_pos : (0 : ℝ) < (b₀ : ℝ) := by exact_mod_cast (by omega : 0 < b₀)
  refine ⟨?_, ?_, ?_⟩
  · have hpow : (fun b : ℕ ↦ (b : ℝ) ^ 2) =o[atTop] fun b : ℕ ↦ (b : ℝ) ^ 3 := by
      rw [Asymptotics.isLittleO_iff]
      intro c hc_eps
      filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (Nat.ceil c⁻¹)] with b hb0 hbc
      have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb0
      have hcinv : c⁻¹ ≤ (b : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hbc)
      rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (pow_nonneg hb_pos.le 3)]
      have hcb : 1 ≤ c * (b : ℝ) := (inv_le_iff_one_le_mul₀' hc_eps).mp hcinv
      nlinarith
    have hcomp := hbig.trans_isLittleO hpow
    have hscale : (fun b : ℕ ↦ (b : ℝ) ^ 3) =O[atTop]
        fun b : ℕ ↦ (centralizedEigenFlops c_cent (m * b) : ℝ) := by
      refine IsBigO.of_bound ((c_cent : ℝ) * (m : ℝ) ^ 3)⁻¹ ?_
      filter_upwards with b
      rw [centralizedEigenFlops_eq, Real.norm_of_nonneg (by positivity), Real.norm_natCast]
      have hpos_cm : (0 : ℝ) < (c_cent : ℝ) * (m : ℝ) ^ 3 := by positivity
      have heq : (↑(c_cent * (m * b) ^ 3) : ℝ) = ((c_cent : ℝ) * (m : ℝ) ^ 3) * (b : ℝ) ^ 3 := by
        push_cast; ring
      rw [heq, ← mul_assoc, inv_mul_cancel₀ hpos_cm.ne', one_mul]
    exact hcomp.trans_isBigO hscale
  · have hconst :
        (fun _ : ℕ ↦ (annFlops (twoLayerEigenANN (b₀ * b₀) d_hid d_out θ_const) : ℝ))
          =O[atTop] fun _ : ℕ ↦ (1 : ℝ) := by
      refine IsBigO.of_bound (annFlops (twoLayerEigenANN (b₀ * b₀) d_hid d_out θ_const) : ℝ) ?_
      filter_upwards with _
      simp
    have hpow : (fun _ : ℕ ↦ (1 : ℝ)) =o[atTop] fun k : ℕ ↦ (k : ℝ) ^ 3 := by
      rw [Asymptotics.isLittleO_iff]
      intro c hc_eps
      filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (Nat.ceil c⁻¹)] with k hk1 hkc
      have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      have hcinv : c⁻¹ ≤ (k : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hkc)
      rw [norm_one, Real.norm_of_nonneg (pow_nonneg (by linarith) 3)]
      have hck : 1 ≤ c * (k : ℝ) := (inv_le_iff_one_le_mul₀' hc_eps).mp hcinv
      have hk_sq : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
      have hk_le : (k : ℝ) ≤ (k : ℝ) ^ 3 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hk_le hc_eps.le]
    have hscale : (fun k : ℕ ↦ (k : ℝ) ^ 3) =O[atTop]
        fun k : ℕ ↦ (centralizedEigenFlops c_cent (k * b₀) : ℝ) := by
      refine IsBigO.of_bound ((c_cent : ℝ) * (b₀ : ℝ) ^ 3)⁻¹ ?_
      filter_upwards with k
      rw [centralizedEigenFlops_eq, Real.norm_of_nonneg (by positivity), Real.norm_natCast]
      have hpos_cb : (0 : ℝ) < (c_cent : ℝ) * (b₀ : ℝ) ^ 3 := by positivity
      have heq : (↑(c_cent * (k * b₀) ^ 3) : ℝ) = ((c_cent : ℝ) * (b₀ : ℝ) ^ 3) * (k : ℝ) ^ 3 := by
        push_cast; ring
      rw [heq, ← mul_assoc, inv_mul_cancel₀ hpos_cb.ne', one_mul]
    exact (hconst.trans_isLittleO hpow).trans_isBigO hscale
  · intro c k b hc' hk hb
    rw [centralizedEigenFlops_eq]
    have hb_lt : b < k * b := by
      calc b = 1 * b := (one_mul b).symm
        _ < k * b := Nat.mul_lt_mul_of_pos_right (by omega) hb
    have h1 : b ^ 2 < (k * b) ^ 3 := by
      calc b ^ 2 ≤ (k * b) ^ 2 := Nat.pow_le_pow_left hb_lt.le 2
        _ = (k * b) ^ 2 * 1 := (mul_one _).symm
        _ < (k * b) ^ 2 * (k * b) := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
        _ = (k * b) ^ 3 := by ring
    have h2 : k * b ^ 2 < (k * b) ^ 3 := by
      have hk_lt : k < k ^ 3 * b := by
        calc k = k * 1 := (mul_one k).symm
          _ < k * (k ^ 2 * b) := by
              refine Nat.mul_lt_mul_of_pos_left ?_ (by omega)
              calc 1 < 4 * 1 := by norm_num
                _ = 2 ^ 2 * 1 := by norm_num
                _ ≤ k ^ 2 * b := Nat.mul_le_mul (Nat.pow_le_pow_left hk 2) hb
          _ = k ^ 3 * b := by ring
      calc k * b ^ 2 < (k ^ 3 * b) * b ^ 2 := Nat.mul_lt_mul_of_pos_right hk_lt (by positivity)
        _ = (k * b) ^ 3 := by ring
    refine ⟨Nat.mul_lt_mul_of_pos_left h1 hc', ?_, by ring⟩
    calc k * (c * b ^ 2) = c * (k * b ^ 2) := by ring
      _ < c * (k * b) ^ 3 := Nat.mul_lt_mul_of_pos_left h2 hc'

end CentralizedComparison

end Papers.arxiv_2409_06746
