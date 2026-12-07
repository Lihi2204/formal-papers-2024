module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasios Papazafeiropoulos, Jiancheng An,
   Pandelis Kourtessis, Tharmalingam Ratnarajah, Symeon Chatzinotas, "Achievable Rate
   Optimization for Stacked Intelligent Metasurface-Assisted Holographic MIMO Communications",
   arXiv:2402.16415 (v2), https://arxiv.org/abs/2402.16415. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_16415.Projections

import PaperLib.Analysis.Matrix.ComplexLogDetExt

/-!
# Uniform Norm and Lipschitz Bounds for SIM Cascades, Channels, and Covariance Gradients

This module establishes the uniform Frobenius norm bounds and Lipschitz constants over the compact
feasible set `simFeasibleSet cfg` for the transmit and receive SIM transfer matrices, the
noise-normalized effective channel `normalizedChannel`, the resolvent `gramKernel`, and the
covariance gradient `covGrad` (Proposition 1, first component, in Papazafeiropoulos et al.,
arXiv:2402.16415v2).

## Main declarations

- **SIM cascade bounds and Lipschitz constants**: `txSimBound`, `rxSimBound`, `txSimLipschitz`,
  `rxSimLipschitz`, `norm_txSimMat_le`, `norm_rxSimMat_le`, `norm_txSimMat_sub_le`,
  `norm_rxSimMat_sub_le`.
- **Effective channel and Gram kernel bounds**: `normalizedChannelBound`,
  `norm_normalizedChannel_le`, `norm_normalizedChannel_sub_le`, `norm_gramKernel_mul_le`,
  `norm_mul_gramKernel_le`, `norm_gramKernel_sub_le`.
- **Repaired Proposition 1 (covariance gradient)**: `covGradLipQ`, `covGradLipTx`, `covGradLipRx`,
  `norm_covGrad_sub_le`.
-/

public section

noncomputable section

open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix Matrix.Norms.Frobenius
  MatrixOrder

namespace Papers.arxiv_2402_16415

/-! ### 1. Frobenius Norm Bounds and Lipschitz Continuity of SIM Cascades -/

section CascadeBounds

/-- Frobenius norm of a diagonal matrix equals the `ℓ²` norm of its diagonal vector. -/
theorem frobenius_norm_diagonal_eq {n : Type*} [Fintype n] [DecidableEq n]
    (u : EuclideanSpace ℂ n) : ‖Matrix.diagonal u.ofLp‖ = ‖u‖ := by
  refine le_antisymm (frobenius_norm_diagonal_ofLp_le u) ?_
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [EuclideanSpace.norm_sq_eq, Matrix.frobenius_norm_sq_eq_sum_normSq]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji.symm])
    (fun hi ↦ absurd (Finset.mem_univ i) hi), Matrix.diagonal_apply_eq, Complex.normSq_eq_norm_sq]

/-- Left multiplication by a unit-modulus diagonal matrix preserves the Frobenius norm. -/
theorem frobenius_norm_diagonal_mul_of_unit {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] {d : m → ℂ} (hd : ∀ i, ‖d i‖ = 1) (B : Matrix m n ℂ) :
    ‖Matrix.diagonal d * B‖ = ‖B‖ := by
  have hsq : ‖Matrix.diagonal d * B‖ ^ 2 = ‖B‖ ^ 2 := by
    rw [Matrix.frobenius_norm_sq_eq_sum_normSq, Matrix.frobenius_norm_sq_eq_sum_normSq]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Matrix.diagonal_mul, Complex.normSq_eq_norm_sq, hd i]
  nlinarith [norm_nonneg (Matrix.diagonal d * B), norm_nonneg B]

/-- Left multiplication by a diagonal matrix with `‖d i‖ ≤ 1` does not increase Frobenius norm. -/
theorem frobenius_norm_diagonal_mul_le_of_le_one {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] {d : m → ℂ} (hd : ∀ i, ‖d i‖ ≤ 1) (B : Matrix m n ℂ) :
    ‖Matrix.diagonal d * B‖ ≤ ‖B‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg B)
  rw [Matrix.frobenius_norm_sq_eq_sum_normSq, Matrix.frobenius_norm_sq_eq_sum_normSq]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  simp only [Matrix.diagonal_mul, Complex.normSq_eq_norm_sq, norm_mul]
  exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) (hd i)) 2

/-- Right multiplication by a unit-modulus diagonal matrix preserves the Frobenius norm. -/
theorem frobenius_norm_mul_diagonal_of_unit {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℂ) {d : n → ℂ} (hd : ∀ j, ‖d j‖ = 1) :
    ‖A * Matrix.diagonal d‖ = ‖A‖ := by
  have hsq : ‖A * Matrix.diagonal d‖ ^ 2 = ‖A‖ ^ 2 := by
    rw [Matrix.frobenius_norm_sq_eq_sum_normSq, Matrix.frobenius_norm_sq_eq_sum_normSq]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Matrix.mul_diagonal, Complex.normSq_eq_norm_sq, hd j]
  nlinarith [norm_nonneg (A * Matrix.diagonal d), norm_nonneg A]

/-- Right multiplication by a diagonal matrix with `‖d j‖ ≤ 1` does not increase Frobenius norm. -/
theorem frobenius_norm_mul_diagonal_le_of_le_one {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℂ) {d : n → ℂ} (hd : ∀ j, ‖d j‖ ≤ 1) :
    ‖A * Matrix.diagonal d‖ ≤ ‖A‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg A)
  rw [Matrix.frobenius_norm_sq_eq_sum_normSq, Matrix.frobenius_norm_sq_eq_sum_normSq]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  simp only [Matrix.mul_diagonal, Complex.normSq_eq_norm_sq, norm_mul]
  exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_right (norm_nonneg _) (hd j)) 2

/-- Closed unit polydisk `{φ : TxPhaseSpace cfg | ∀ l m, ‖φ l m‖ ≤ 1}` (convex hull of
`txPhaseSet cfg`). -/
def txPolydiskSet (cfg : SimConfig) : Set (TxPhaseSpace cfg) :=
  {φ | ∀ l m, ‖φ l m‖ ≤ 1}

/-- Membership characterization for `txPolydiskSet`. -/
@[simp] theorem mem_txPolydiskSet_iff {cfg : SimConfig} {φ : TxPhaseSpace cfg} :
    φ ∈ txPolydiskSet cfg ↔ ∀ l m, ‖φ l m‖ ≤ 1 := Iff.rfl

/-- Closed unit polydisk `{ψ : RxPhaseSpace cfg | ∀ k n, ‖ψ k n‖ ≤ 1}` (convex hull of
`rxPhaseSet cfg`). -/
def rxPolydiskSet (cfg : SimConfig) : Set (RxPhaseSpace cfg) :=
  {ψ | ∀ k n, ‖ψ k n‖ ≤ 1}

/-- Membership characterization for `rxPolydiskSet`. -/
@[simp] theorem mem_rxPolydiskSet_iff {cfg : SimConfig} {ψ : RxPhaseSpace cfg} :
    ψ ∈ rxPolydiskSet cfg ↔ ∀ k n, ‖ψ k n‖ ≤ 1 := Iff.rfl

/-- Convex polydisk relaxation `𝒬 × D_Φ × D_Ψ` of `simFeasibleSet cfg`. -/
def polydiskFeasibleSet (cfg : SimConfig) : Set (SimState cfg) :=
  Optimization.blockProdSet (covFeasibleSet cfg) (txPolydiskSet cfg) (rxPolydiskSet cfg)

/-- Membership characterization for `polydiskFeasibleSet`. -/
@[simp] theorem mem_polydiskFeasibleSet_iff {cfg : SimConfig} {x : SimState cfg} :
    x ∈ polydiskFeasibleSet cfg ↔
      Optimization.block₁ x ∈ covFeasibleSet cfg ∧
      Optimization.block₂ x ∈ txPolydiskSet cfg ∧
      Optimization.block₃ x ∈ rxPolydiskSet cfg := Iff.rfl

/-- Inclusion `simFeasibleSet cfg ⊆ polydiskFeasibleSet cfg`. -/
theorem simFeasibleSet_subset_polydiskFeasibleSet (cfg : SimConfig) :
    simFeasibleSet cfg ⊆ polydiskFeasibleSet cfg := fun _ hx ↦
  ⟨hx.1, fun l m ↦ (hx.2.1 l m).le, fun k n ↦ (hx.2.2 k n).le⟩

/-- Convexity of `polydiskFeasibleSet cfg`. -/
theorem convex_polydiskFeasibleSet (cfg : SimConfig) : Convex ℝ (polydiskFeasibleSet cfg) := by
  intro x hx y hy a b ha hb hab
  refine ⟨convex_covFeasibleSet cfg hx.1 hy.1 ha hb hab, fun l m ↦ ?_, fun k n ↦ ?_⟩
  · calc ‖Optimization.block₂ (a • x + b • y) l m‖
        = ‖(a : ℂ) * Optimization.block₂ x l m + (b : ℂ) * Optimization.block₂ y l m‖ := by
          simp [Complex.real_smul]
      _ ≤ ‖(a : ℂ) * Optimization.block₂ x l m‖ + ‖(b : ℂ) * Optimization.block₂ y l m‖ :=
          norm_add_le _ _
      _ = a * ‖Optimization.block₂ x l m‖ + b * ‖Optimization.block₂ y l m‖ := by
          simp [Complex.norm_real, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * 1 + b * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left (hx.2.1 l m) ha)
            (mul_le_mul_of_nonneg_left (hy.2.1 l m) hb)
      _ = 1 := by linarith
  · calc ‖Optimization.block₃ (a • x + b • y) k n‖
        = ‖(a : ℂ) * Optimization.block₃ x k n + (b : ℂ) * Optimization.block₃ y k n‖ := by
          simp [Complex.real_smul]
      _ ≤ ‖(a : ℂ) * Optimization.block₃ x k n‖ + ‖(b : ℂ) * Optimization.block₃ y k n‖ :=
          norm_add_le _ _
      _ = a * ‖Optimization.block₃ x k n‖ + b * ‖Optimization.block₃ y k n‖ := by
          simp [Complex.norm_real, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * 1 + b * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left (hx.2.2 k n) ha)
            (mul_le_mul_of_nonneg_left (hy.2.2 k n) hb)
      _ = 1 := by linarith

/-- Frobenius norm of the `n × n` complex identity matrix equals `√(card n)`. -/
theorem frobenius_norm_one_eq_sqrt (n : Type*) [Fintype n] [DecidableEq n] :
    ‖(1 : Matrix n n ℂ)‖ = Real.sqrt (Fintype.card n) := by
  have hsq : ‖(1 : Matrix n n ℂ)‖ ^ 2 = (Fintype.card n : ℝ) := by
    rw [Matrix.frobenius_norm_sq_eq_sum_normSq]
    simp [Matrix.one_apply, apply_ite Complex.normSq]
  calc ‖(1 : Matrix n n ℂ)‖ = Real.sqrt (‖(1 : Matrix n n ℂ)‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ = Real.sqrt (Fintype.card n) := by rw [hsq]

/-- Uniform Frobenius norm bound on transmit prefix products `txPrefixAux`. -/
theorem norm_txPrefixAux_le (cfg : SimConfig) {φ : TxPhaseSpace cfg}
    (hφ : φ ∈ txPolydiskSet cfg) {k : ℕ} (hk : k < cfg.txLayers) :
    ‖txPrefixAux cfg φ k‖ ≤ ‖txInputDiffMat cfg‖ * ‖txInterDiffMat cfg‖ ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk' : k < cfg.txLayers := Nat.lt_of_succ_lt hk
    rw [txPrefixAux_succ_of_lt cfg φ hk', pow_succ']
    calc ‖txInterDiffMat cfg * Matrix.diagonal (φ ⟨k, hk'⟩).ofLp * txPrefixAux cfg φ k‖
        ≤ ‖txInterDiffMat cfg * Matrix.diagonal (φ ⟨k, hk'⟩).ofLp‖ *
            ‖txPrefixAux cfg φ k‖ := Matrix.frobenius_norm_mul _ _
      _ ≤ ‖txInterDiffMat cfg‖ * ‖txPrefixAux cfg φ k‖ :=
          mul_le_mul_of_nonneg_right
            (frobenius_norm_mul_diagonal_le_of_le_one _ (fun m ↦ hφ ⟨k, hk'⟩ m)) (norm_nonneg _)
      _ ≤ ‖txInterDiffMat cfg‖ * (‖txInputDiffMat cfg‖ * ‖txInterDiffMat cfg‖ ^ k) :=
          mul_le_mul_of_nonneg_left (ih hk') (norm_nonneg _)
      _ = ‖txInputDiffMat cfg‖ * (‖txInterDiffMat cfg‖ * ‖txInterDiffMat cfg‖ ^ k) := by ring

/-- Uniform Frobenius norm bound on transmit suffix products `txSuffixAbove`. -/
theorem norm_txSuffixAbove_le (cfg : SimConfig) {φ : TxPhaseSpace cfg}
    (hφ : φ ∈ txPolydiskSet cfg) {m : ℕ} (hm : m ≤ cfg.txLayers) :
    ‖txSuffixAbove cfg φ m‖ ≤
      Real.sqrt cfg.txAtoms * ‖txInterDiffMat cfg‖ ^ (cfg.txLayers - m) := by
  induction hd : cfg.txLayers - m generalizing m with
  | zero =>
    have hle : cfg.txLayers ≤ m := by omega
    rw [txSuffixAbove_eq_one_of_le cfg φ hle, frobenius_norm_one_eq_sqrt, Fintype.card_fin]
    simp
  | succ d ih =>
    have hm_lt : m < cfg.txLayers := by omega
    have hm1 : m + 1 ≤ cfg.txLayers := by omega
    have hd1 : cfg.txLayers - (m + 1) = d := by omega
    rw [txSuffixAbove_of_lt cfg φ hm_lt, pow_succ]
    calc ‖txSuffixAbove cfg φ (m + 1) * Matrix.diagonal (φ ⟨m, hm_lt⟩).ofLp *
            txInterDiffMat cfg‖
        ≤ ‖txSuffixAbove cfg φ (m + 1) * Matrix.diagonal (φ ⟨m, hm_lt⟩).ofLp‖ *
            ‖txInterDiffMat cfg‖ := Matrix.frobenius_norm_mul _ _
      _ ≤ ‖txSuffixAbove cfg φ (m + 1)‖ * ‖txInterDiffMat cfg‖ :=
          mul_le_mul_of_nonneg_right
            (frobenius_norm_mul_diagonal_le_of_le_one _ (fun i ↦ hφ ⟨m, hm_lt⟩ i)) (norm_nonneg _)
      _ ≤ (Real.sqrt cfg.txAtoms * ‖txInterDiffMat cfg‖ ^ d) * ‖txInterDiffMat cfg‖ :=
          mul_le_mul_of_nonneg_right (ih hm1 hd1) (norm_nonneg _)
      _ = Real.sqrt cfg.txAtoms * (‖txInterDiffMat cfg‖ ^ d * ‖txInterDiffMat cfg‖) := by ring

/-- Uniform Frobenius norm bound on receive prefix products `rxPrefixAux`. -/
theorem norm_rxPrefixAux_le (cfg : SimConfig) {ψ : RxPhaseSpace cfg}
    (hψ : ψ ∈ rxPolydiskSet cfg) {k : ℕ} (hk : k < cfg.rxLayers) :
    ‖rxPrefixAux cfg ψ k‖ ≤ ‖rxOutputDiffMat cfg‖ * ‖rxInterDiffMat cfg‖ ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk' : k < cfg.rxLayers := Nat.lt_of_succ_lt hk
    rw [rxPrefixAux_succ_of_lt cfg ψ hk', pow_succ']
    calc ‖rxPrefixAux cfg ψ k * Matrix.diagonal (ψ ⟨k, hk'⟩).ofLp * rxInterDiffMat cfg‖
        ≤ ‖rxPrefixAux cfg ψ k * Matrix.diagonal (ψ ⟨k, hk'⟩).ofLp‖ *
            ‖rxInterDiffMat cfg‖ := Matrix.frobenius_norm_mul _ _
      _ ≤ ‖rxPrefixAux cfg ψ k‖ * ‖rxInterDiffMat cfg‖ :=
          mul_le_mul_of_nonneg_right
            (frobenius_norm_mul_diagonal_le_of_le_one _ (fun n ↦ hψ ⟨k, hk'⟩ n)) (norm_nonneg _)
      _ ≤ (‖rxOutputDiffMat cfg‖ * ‖rxInterDiffMat cfg‖ ^ k) * ‖rxInterDiffMat cfg‖ :=
          mul_le_mul_of_nonneg_right (ih hk') (norm_nonneg _)
      _ = ‖rxOutputDiffMat cfg‖ * (‖rxInterDiffMat cfg‖ * ‖rxInterDiffMat cfg‖ ^ k) := by ring

/-- Uniform Frobenius norm bound on receive suffix products `rxSuffixAbove`. -/
theorem norm_rxSuffixAbove_le (cfg : SimConfig) {ψ : RxPhaseSpace cfg}
    (hψ : ψ ∈ rxPolydiskSet cfg) {m : ℕ} (hm : m ≤ cfg.rxLayers) :
    ‖rxSuffixAbove cfg ψ m‖ ≤
      Real.sqrt cfg.rxAtoms * ‖rxInterDiffMat cfg‖ ^ (cfg.rxLayers - m) := by
  induction hd : cfg.rxLayers - m generalizing m with
  | zero =>
    have hle : cfg.rxLayers ≤ m := by omega
    rw [rxSuffixAbove_eq_one_of_le cfg ψ hle, frobenius_norm_one_eq_sqrt, Fintype.card_fin]
    simp
  | succ d ih =>
    have hm_lt : m < cfg.rxLayers := by omega
    have hm1 : m + 1 ≤ cfg.rxLayers := by omega
    have hd1 : cfg.rxLayers - (m + 1) = d := by omega
    rw [rxSuffixAbove_of_lt cfg ψ hm_lt, Matrix.mul_assoc, pow_succ]
    calc ‖rxInterDiffMat cfg * (Matrix.diagonal (ψ ⟨m, hm_lt⟩).ofLp *
            rxSuffixAbove cfg ψ (m + 1))‖
        ≤ ‖rxInterDiffMat cfg‖ *
            ‖Matrix.diagonal (ψ ⟨m, hm_lt⟩).ofLp * rxSuffixAbove cfg ψ (m + 1)‖ :=
          Matrix.frobenius_norm_mul _ _
      _ ≤ ‖rxInterDiffMat cfg‖ * ‖rxSuffixAbove cfg ψ (m + 1)‖ :=
          mul_le_mul_of_nonneg_left
            (frobenius_norm_diagonal_mul_le_of_le_one (fun i ↦ hψ ⟨m, hm_lt⟩ i) _) (norm_nonneg _)
      _ ≤ ‖rxInterDiffMat cfg‖ * (Real.sqrt cfg.rxAtoms * ‖rxInterDiffMat cfg‖ ^ d) :=
          mul_le_mul_of_nonneg_left (ih hm1 hd1) (norm_nonneg _)
      _ = Real.sqrt cfg.rxAtoms * (‖rxInterDiffMat cfg‖ ^ d * ‖rxInterDiffMat cfg‖) := by ring

/-- Uniform Frobenius norm bound on `txSimMat cfg φ` for `φ ∈ txPolydiskSet cfg`. -/
def txSimBound (cfg : SimConfig) : ℝ :=
  ‖txInputDiffMat cfg‖ * ‖txInterDiffMat cfg‖ ^ (cfg.txLayers - 1)

/-- Definitional unfolding of `txSimBound`. -/
theorem txSimBound_def (cfg : SimConfig) :
    txSimBound cfg = ‖txInputDiffMat cfg‖ * ‖txInterDiffMat cfg‖ ^ (cfg.txLayers - 1) := by
  rw [txSimBound]

/-- Nonnegativity of `txSimBound`. -/
theorem txSimBound_nonneg (cfg : SimConfig) : 0 ≤ txSimBound cfg := by
  rw [txSimBound_def]; positivity

/-- Uniform Frobenius norm bound on `txSimMat cfg φ` over `txPolydiskSet cfg`. -/
theorem norm_txSimMat_le (cfg : SimConfig) {φ : TxPhaseSpace cfg}
    (hφ : φ ∈ txPolydiskSet cfg) :
    ‖txSimMat cfg φ‖ ≤ txSimBound cfg := by
  by_cases hL : 0 < cfg.txLayers
  · rw [txSimMat_of_pos cfg φ hL]
    exact (frobenius_norm_diagonal_mul_le_of_le_one
      (fun m ↦ hφ ⟨cfg.txLayers - 1, Nat.sub_lt hL Nat.zero_lt_one⟩ m) _).trans
      (norm_txPrefixAux_le cfg hφ (Nat.sub_lt hL Nat.zero_lt_one))
  · rw [txSimMat_eq_zero_of_txLayers_eq_zero cfg φ (by omega), norm_zero]
    exact txSimBound_nonneg cfg

/-- Uniform Frobenius norm bound on `rxSimMat cfg ψ` for `ψ ∈ rxPolydiskSet cfg`. -/
def rxSimBound (cfg : SimConfig) : ℝ :=
  ‖rxOutputDiffMat cfg‖ * ‖rxInterDiffMat cfg‖ ^ (cfg.rxLayers - 1)

/-- Definitional unfolding of `rxSimBound`. -/
theorem rxSimBound_def (cfg : SimConfig) :
    rxSimBound cfg = ‖rxOutputDiffMat cfg‖ * ‖rxInterDiffMat cfg‖ ^ (cfg.rxLayers - 1) := by
  rw [rxSimBound]

/-- Nonnegativity of `rxSimBound`. -/
theorem rxSimBound_nonneg (cfg : SimConfig) : 0 ≤ rxSimBound cfg := by
  rw [rxSimBound_def]; positivity

/-- Uniform Frobenius norm bound on `rxSimMat cfg ψ` over `rxPolydiskSet cfg`. -/
theorem norm_rxSimMat_le (cfg : SimConfig) {ψ : RxPhaseSpace cfg}
    (hψ : ψ ∈ rxPolydiskSet cfg) :
    ‖rxSimMat cfg ψ‖ ≤ rxSimBound cfg := by
  by_cases hK : 0 < cfg.rxLayers
  · rw [rxSimMat_of_pos cfg ψ hK]
    exact (frobenius_norm_mul_diagonal_le_of_le_one _
      (fun n ↦ hψ ⟨cfg.rxLayers - 1, Nat.sub_lt hK Nat.zero_lt_one⟩ n)).trans
      (norm_rxPrefixAux_le cfg hψ (Nat.sub_lt hK Nat.zero_lt_one))
  · rw [rxSimMat_eq_zero_of_rxLayers_eq_zero cfg ψ (by omega), norm_zero]
    exact rxSimBound_nonneg cfg

/-- Cauchy-Schwarz inequality `∑ i : κ, ‖u i‖ ≤ √(card κ) * ‖u‖` on `PiLp 2`. -/
theorem sum_fin_norm_le_sqrt_mul_norm {κ E : Type*} [Fintype κ] [NormedAddCommGroup E]
    (u : PiLp 2 (fun _ : κ ↦ E)) :
    ∑ i : κ, ‖u i‖ ≤ Real.sqrt (Fintype.card κ) * ‖u‖ := by
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset κ)
    (fun _ ↦ (1 : ℝ)) (fun i ↦ ‖u i‖)
  have h1 : Real.sqrt (∑ _ : κ, (1 : ℝ) ^ 2) = Real.sqrt (Fintype.card κ) := by simp
  have h2 : Real.sqrt (∑ i : κ, ‖u i‖ ^ 2) = ‖u‖ := (PiLp.norm_eq_of_L2 u).symm
  simpa [h1, h2] using hcs

private def txHybrid (cfg : SimConfig) (φ₁ φ₂ : TxPhaseSpace cfg) (k : ℕ) :
    Matrix (Fin cfg.txAtoms) (Fin cfg.txAntennas) ℂ :=
  if h0 : k = 0 then txSimMat cfg φ₁
  else if hk : k < cfg.txLayers then
    txSuffixAbove cfg φ₁ k * Matrix.diagonal (φ₂ ⟨k - 1, by omega⟩).ofLp *
      txPrefixAux cfg φ₂ (k - 1)
  else txSimMat cfg φ₂

private lemma txHybrid_step (cfg : SimConfig) (φ₁ φ₂ : TxPhaseSpace cfg) {k : ℕ}
    (hk : k < cfg.txLayers) :
    txHybrid cfg φ₁ φ₂ k - txHybrid cfg φ₁ φ₂ (k + 1) =
      txSuffixAbove cfg φ₁ (k + 1) *
        Matrix.diagonal ((φ₁ ⟨k, hk⟩ - φ₂ ⟨k, hk⟩).ofLp) * txPrefixAux cfg φ₂ k := by
  have hleft : txHybrid cfg φ₁ φ₂ k =
      txSuffixAbove cfg φ₁ (k + 1) * Matrix.diagonal (φ₁ ⟨k, hk⟩).ofLp * txPrefixAux cfg φ₂ k := by
    by_cases hk0 : k = 0
    · subst hk0
      simp only [txHybrid, ↓reduceDIte, txPrefixAux_zero]
      simpa [txSuffix_def, txPrefix_def] using
        txSimMat_eq_suffix_mul_diagonal_mul_prefix cfg φ₁ ⟨0, hk⟩
    · simp only [txHybrid, hk0, ↓reduceDIte, hk]
      have hk1 : k - 1 < cfg.txLayers := by omega
      have hpre : txPrefixAux cfg φ₂ k =
          txInterDiffMat cfg * Matrix.diagonal (φ₂ ⟨k - 1, hk1⟩).ofLp *
            txPrefixAux cfg φ₂ (k - 1) := by
        have hk_eq : k = k - 1 + 1 := by omega
        conv_lhs => rw [hk_eq]
        exact txPrefixAux_succ_of_lt cfg φ₂ hk1
      rw [hpre, txSuffixAbove_of_lt cfg φ₁ hk]
      simp only [Matrix.mul_assoc]
  have hright : txHybrid cfg φ₁ φ₂ (k + 1) =
      txSuffixAbove cfg φ₁ (k + 1) * Matrix.diagonal (φ₂ ⟨k, hk⟩).ofLp * txPrefixAux cfg φ₂ k := by
    have hk1_ne : k + 1 ≠ 0 := Nat.succ_ne_zero k
    by_cases hk1 : k + 1 < cfg.txLayers
    · simp [txHybrid, hk1]
    · have htop : k = cfg.txLayers - 1 := by omega
      subst htop
      simp only [txHybrid, hk1_ne, hk1, ↓reduceDIte]
      rw [txSuffixAbove_eq_one_of_le cfg φ₁ (by omega), Matrix.one_mul,
        txSimMat_of_pos cfg φ₂ (by omega)]
  rw [hleft, hright, ← Matrix.sub_mul, ← Matrix.mul_sub]
  congr 1; congr 1; ext i j
  by_cases hij : i = j <;> simp [hij]

private def rxHybrid (cfg : SimConfig) (ψ₁ ψ₂ : RxPhaseSpace cfg) (k : ℕ) :
    Matrix (Fin cfg.rxAntennas) (Fin cfg.rxAtoms) ℂ :=
  if h0 : k = 0 then rxSimMat cfg ψ₁
  else if hk : k < cfg.rxLayers then
    rxPrefixAux cfg ψ₂ (k - 1) * Matrix.diagonal (ψ₂ ⟨k - 1, by omega⟩).ofLp *
      rxSuffixAbove cfg ψ₁ k
  else rxSimMat cfg ψ₂

private lemma rxHybrid_step (cfg : SimConfig) (ψ₁ ψ₂ : RxPhaseSpace cfg) {k : ℕ}
    (hk : k < cfg.rxLayers) :
    rxHybrid cfg ψ₁ ψ₂ k - rxHybrid cfg ψ₁ ψ₂ (k + 1) =
      rxPrefixAux cfg ψ₂ k *
        Matrix.diagonal ((ψ₁ ⟨k, hk⟩ - ψ₂ ⟨k, hk⟩).ofLp) * rxSuffixAbove cfg ψ₁ (k + 1) := by
  have hleft : rxHybrid cfg ψ₁ ψ₂ k =
      rxPrefixAux cfg ψ₂ k * Matrix.diagonal (ψ₁ ⟨k, hk⟩).ofLp * rxSuffixAbove cfg ψ₁ (k + 1) := by
    by_cases hk0 : k = 0
    · subst hk0
      simp only [rxHybrid, ↓reduceDIte, rxPrefixAux_zero]
      simpa [rxPrefix_def, rxSuffix_def] using
        rxSimMat_eq_prefix_mul_diagonal_mul_suffix cfg ψ₁ ⟨0, hk⟩
    · simp only [rxHybrid, hk0, ↓reduceDIte, hk]
      have hk1 : k - 1 < cfg.rxLayers := by omega
      have hpre : rxPrefixAux cfg ψ₂ k =
          rxPrefixAux cfg ψ₂ (k - 1) * Matrix.diagonal (ψ₂ ⟨k - 1, hk1⟩).ofLp *
            rxInterDiffMat cfg := by
        have hk_eq : k = k - 1 + 1 := by omega
        conv_lhs => rw [hk_eq]
        exact rxPrefixAux_succ_of_lt cfg ψ₂ hk1
      rw [hpre, rxSuffixAbove_of_lt cfg ψ₁ hk]
      simp only [Matrix.mul_assoc]
  have hright : rxHybrid cfg ψ₁ ψ₂ (k + 1) =
      rxPrefixAux cfg ψ₂ k * Matrix.diagonal (ψ₂ ⟨k, hk⟩).ofLp * rxSuffixAbove cfg ψ₁ (k + 1) := by
    have hk1_ne : k + 1 ≠ 0 := Nat.succ_ne_zero k
    by_cases hk1 : k + 1 < cfg.rxLayers
    · simp [rxHybrid, hk1]
    · have htop : k = cfg.rxLayers - 1 := by omega
      subst htop
      simp only [rxHybrid, hk1_ne, hk1, ↓reduceDIte]
      rw [rxSuffixAbove_eq_one_of_le cfg ψ₁ (by omega), Matrix.mul_one,
        rxSimMat_of_pos cfg ψ₂ (by omega)]
  rw [hleft, hright, ← Matrix.sub_mul, ← Matrix.mul_sub]
  congr 1; congr 1; ext i j
  by_cases hij : i = j <;> simp [hij]

/-- Lipschitz constant of `txSimMat cfg` on `txPolydiskSet cfg`. -/
def txSimLipschitz (cfg : SimConfig) : ℝ :=
  Real.sqrt cfg.txLayers * Real.sqrt cfg.txAtoms * txSimBound cfg

/-- Definitional unfolding of `txSimLipschitz`. -/
theorem txSimLipschitz_def (cfg : SimConfig) :
    txSimLipschitz cfg = Real.sqrt cfg.txLayers * Real.sqrt cfg.txAtoms * txSimBound cfg := by
  rw [txSimLipschitz]

/-- Nonnegativity of `txSimLipschitz`. -/
theorem txSimLipschitz_nonneg (cfg : SimConfig) : 0 ≤ txSimLipschitz cfg := by
  rw [txSimLipschitz_def]; have := txSimBound_nonneg cfg; positivity

/-- Lipschitz continuity of `txSimMat cfg` on `txPolydiskSet cfg`. -/
theorem norm_txSimMat_sub_le (cfg : SimConfig) {φ₁ φ₂ : TxPhaseSpace cfg}
    (hφ₁ : φ₁ ∈ txPolydiskSet cfg) (hφ₂ : φ₂ ∈ txPolydiskSet cfg) :
    ‖txSimMat cfg φ₁ - txSimMat cfg φ₂‖ ≤ txSimLipschitz cfg * ‖φ₁ - φ₂‖ := by
  by_cases hL : 0 < cfg.txLayers
  · have htel : txSimMat cfg φ₁ - txSimMat cfg φ₂ =
        ∑ k ∈ Finset.range cfg.txLayers, (txHybrid cfg φ₁ φ₂ k - txHybrid cfg φ₁ φ₂ (k + 1)) := by
      have hsub := Finset.sum_range_sub' (txHybrid cfg φ₁ φ₂) cfg.txLayers
      have h0 : txHybrid cfg φ₁ φ₂ 0 = txSimMat cfg φ₁ := by simp [txHybrid]
      have hN : txHybrid cfg φ₁ φ₂ cfg.txLayers = txSimMat cfg φ₂ := by
        simp [txHybrid, Nat.ne_of_gt hL]
      rw [hsub, h0, hN]
    rw [htel]
    calc ‖∑ k ∈ Finset.range cfg.txLayers, (txHybrid cfg φ₁ φ₂ k - txHybrid cfg φ₁ φ₂ (k + 1))‖
        ≤ ∑ k ∈ Finset.range cfg.txLayers, ‖txHybrid cfg φ₁ φ₂ k - txHybrid cfg φ₁ φ₂ (k + 1)‖ :=
          norm_sum_le _ _
      _ = ∑ l : Fin cfg.txLayers,
            ‖txSuffixAbove cfg φ₁ (l.val + 1) *
              Matrix.diagonal ((φ₁ l - φ₂ l).ofLp) * txPrefixAux cfg φ₂ l.val‖ := by
          rw [Finset.sum_range]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [txHybrid_step cfg φ₁ φ₂ l.isLt]
      _ ≤ ∑ l : Fin cfg.txLayers,
            (Real.sqrt cfg.txAtoms * txSimBound cfg) * ‖(φ₁ - φ₂) l‖ := by
          refine Finset.sum_le_sum fun l _ ↦ ?_
          let S := txSuffixAbove cfg φ₁ (l.val + 1)
          let D := Matrix.diagonal ((φ₁ l - φ₂ l).ofLp)
          let P := txPrefixAux cfg φ₂ l.val
          have hm1 : ‖S * D * P‖ ≤ ‖S‖ * ‖(φ₁ - φ₂) l‖ * ‖P‖ := by
            calc ‖S * D * P‖ ≤ ‖S * D‖ * ‖P‖ := Matrix.frobenius_norm_mul (S * D) P
              _ ≤ (‖S‖ * ‖D‖) * ‖P‖ :=
                  mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul S D) (norm_nonneg P)
              _ = ‖S‖ * ‖(φ₁ - φ₂) l‖ * ‖P‖ := by
                  rw [show ‖D‖ = ‖(φ₁ - φ₂) l‖ from frobenius_norm_diagonal_eq ((φ₁ - φ₂) l)]
          have hs := norm_txSuffixAbove_le cfg hφ₁ (Nat.succ_le_of_lt l.isLt)
          have hp := norm_txPrefixAux_le cfg hφ₂ l.isLt
          have hsp : ‖S‖ * ‖P‖ ≤ Real.sqrt cfg.txAtoms * txSimBound cfg := by
            have h1 := mul_le_mul hs hp (norm_nonneg P) (by positivity)
            have hexp : cfg.txLayers - (l.val + 1) + l.val = cfg.txLayers - 1 := by omega
            calc ‖S‖ * ‖P‖
                ≤ (Real.sqrt cfg.txAtoms * ‖txInterDiffMat cfg‖ ^ (cfg.txLayers - (l.val + 1))) *
                    (‖txInputDiffMat cfg‖ * ‖txInterDiffMat cfg‖ ^ l.val) := h1
              _ = Real.sqrt cfg.txAtoms * ‖txInputDiffMat cfg‖ *
                    (‖txInterDiffMat cfg‖ ^ (cfg.txLayers - (l.val + 1)) *
                      ‖txInterDiffMat cfg‖ ^ l.val) := by ring
              _ = Real.sqrt cfg.txAtoms * txSimBound cfg := by
                  rw [← pow_add, hexp, txSimBound_def]; ring
          calc ‖S * D * P‖ ≤ ‖S‖ * ‖(φ₁ - φ₂) l‖ * ‖P‖ := hm1
            _ = (‖S‖ * ‖P‖) * ‖(φ₁ - φ₂) l‖ := by ring
            _ ≤ (Real.sqrt cfg.txAtoms * txSimBound cfg) * ‖(φ₁ - φ₂) l‖ :=
                mul_le_mul_of_nonneg_right hsp (norm_nonneg _)
      _ = (Real.sqrt cfg.txAtoms * txSimBound cfg) * ∑ l : Fin cfg.txLayers, ‖(φ₁ - φ₂) l‖ := by
          rw [Finset.mul_sum]
      _ ≤ (Real.sqrt cfg.txAtoms * txSimBound cfg) *
            (Real.sqrt cfg.txLayers * ‖φ₁ - φ₂‖) := by
          refine mul_le_mul_of_nonneg_left ?_ (by have := txSimBound_nonneg cfg; positivity)
          simpa using sum_fin_norm_le_sqrt_mul_norm (φ₁ - φ₂)
      _ = txSimLipschitz cfg * ‖φ₁ - φ₂‖ := by rw [txSimLipschitz_def]; ring
  · rw [txSimMat_eq_zero_of_txLayers_eq_zero cfg φ₁ (by omega),
      txSimMat_eq_zero_of_txLayers_eq_zero cfg φ₂ (by omega), sub_self, norm_zero]
    exact mul_nonneg (txSimLipschitz_nonneg cfg) (norm_nonneg _)

/-- Lipschitz constant of `rxSimMat cfg` on `rxPolydiskSet cfg`. -/
def rxSimLipschitz (cfg : SimConfig) : ℝ :=
  Real.sqrt cfg.rxLayers * Real.sqrt cfg.rxAtoms * rxSimBound cfg

/-- Definitional unfolding of `rxSimLipschitz`. -/
theorem rxSimLipschitz_def (cfg : SimConfig) :
    rxSimLipschitz cfg = Real.sqrt cfg.rxLayers * Real.sqrt cfg.rxAtoms * rxSimBound cfg := by
  rw [rxSimLipschitz]

/-- Nonnegativity of `rxSimLipschitz`. -/
theorem rxSimLipschitz_nonneg (cfg : SimConfig) : 0 ≤ rxSimLipschitz cfg := by
  rw [rxSimLipschitz_def]; have := rxSimBound_nonneg cfg; positivity

/-- Lipschitz continuity of `rxSimMat cfg` on `rxPolydiskSet cfg`. -/
theorem norm_rxSimMat_sub_le (cfg : SimConfig) {ψ₁ ψ₂ : RxPhaseSpace cfg}
    (hψ₁ : ψ₁ ∈ rxPolydiskSet cfg) (hψ₂ : ψ₂ ∈ rxPolydiskSet cfg) :
    ‖rxSimMat cfg ψ₁ - rxSimMat cfg ψ₂‖ ≤ rxSimLipschitz cfg * ‖ψ₁ - ψ₂‖ := by
  by_cases hK : 0 < cfg.rxLayers
  · have htel : rxSimMat cfg ψ₁ - rxSimMat cfg ψ₂ =
        ∑ k ∈ Finset.range cfg.rxLayers, (rxHybrid cfg ψ₁ ψ₂ k - rxHybrid cfg ψ₁ ψ₂ (k + 1)) := by
      have hsub := Finset.sum_range_sub' (rxHybrid cfg ψ₁ ψ₂) cfg.rxLayers
      have h0 : rxHybrid cfg ψ₁ ψ₂ 0 = rxSimMat cfg ψ₁ := by simp [rxHybrid]
      have hN : rxHybrid cfg ψ₁ ψ₂ cfg.rxLayers = rxSimMat cfg ψ₂ := by
        simp [rxHybrid, Nat.ne_of_gt hK]
      rw [hsub, h0, hN]
    rw [htel]
    calc ‖∑ k ∈ Finset.range cfg.rxLayers, (rxHybrid cfg ψ₁ ψ₂ k - rxHybrid cfg ψ₁ ψ₂ (k + 1))‖
        ≤ ∑ k ∈ Finset.range cfg.rxLayers, ‖rxHybrid cfg ψ₁ ψ₂ k - rxHybrid cfg ψ₁ ψ₂ (k + 1)‖ :=
          norm_sum_le _ _
      _ = ∑ k : Fin cfg.rxLayers,
            ‖rxPrefixAux cfg ψ₂ k.val *
              Matrix.diagonal ((ψ₁ k - ψ₂ k).ofLp) * rxSuffixAbove cfg ψ₁ (k.val + 1)‖ := by
          rw [Finset.sum_range]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [rxHybrid_step cfg ψ₁ ψ₂ k.isLt]
      _ ≤ ∑ k : Fin cfg.rxLayers,
            (Real.sqrt cfg.rxAtoms * rxSimBound cfg) * ‖(ψ₁ - ψ₂) k‖ := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          let P := rxPrefixAux cfg ψ₂ k.val
          let D := Matrix.diagonal ((ψ₁ k - ψ₂ k).ofLp)
          let S := rxSuffixAbove cfg ψ₁ (k.val + 1)
          have hm1 : ‖P * D * S‖ ≤ ‖P‖ * ‖(ψ₁ - ψ₂) k‖ * ‖S‖ := by
            calc ‖P * D * S‖ ≤ ‖P * D‖ * ‖S‖ := Matrix.frobenius_norm_mul (P * D) S
              _ ≤ (‖P‖ * ‖D‖) * ‖S‖ :=
                  mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul P D) (norm_nonneg S)
              _ = ‖P‖ * ‖(ψ₁ - ψ₂) k‖ * ‖S‖ := by
                  rw [show ‖D‖ = ‖(ψ₁ - ψ₂) k‖ from frobenius_norm_diagonal_eq ((ψ₁ - ψ₂) k)]
          have hp := norm_rxPrefixAux_le cfg hψ₂ k.isLt
          have hs := norm_rxSuffixAbove_le cfg hψ₁ (Nat.succ_le_of_lt k.isLt)
          have hps : ‖P‖ * ‖S‖ ≤ Real.sqrt cfg.rxAtoms * rxSimBound cfg := by
            have h1 := mul_le_mul hp hs (norm_nonneg S) (by positivity)
            have hexp : k.val + (cfg.rxLayers - (k.val + 1)) = cfg.rxLayers - 1 := by omega
            calc ‖P‖ * ‖S‖
                ≤ (‖rxOutputDiffMat cfg‖ * ‖rxInterDiffMat cfg‖ ^ k.val) *
                    (Real.sqrt cfg.rxAtoms *
                      ‖rxInterDiffMat cfg‖ ^ (cfg.rxLayers - (k.val + 1))) := h1
              _ = Real.sqrt cfg.rxAtoms * ‖rxOutputDiffMat cfg‖ *
                    (‖rxInterDiffMat cfg‖ ^ k.val *
                      ‖rxInterDiffMat cfg‖ ^ (cfg.rxLayers - (k.val + 1))) := by ring
              _ = Real.sqrt cfg.rxAtoms * rxSimBound cfg := by
                  rw [← pow_add, hexp, rxSimBound_def]; ring
          calc ‖P * D * S‖ ≤ ‖P‖ * ‖(ψ₁ - ψ₂) k‖ * ‖S‖ := hm1
            _ = (‖P‖ * ‖S‖) * ‖(ψ₁ - ψ₂) k‖ := by ring
            _ ≤ (Real.sqrt cfg.rxAtoms * rxSimBound cfg) * ‖(ψ₁ - ψ₂) k‖ :=
                mul_le_mul_of_nonneg_right hps (norm_nonneg _)
      _ = (Real.sqrt cfg.rxAtoms * rxSimBound cfg) * ∑ k : Fin cfg.rxLayers, ‖(ψ₁ - ψ₂) k‖ := by
          rw [Finset.mul_sum]
      _ ≤ (Real.sqrt cfg.rxAtoms * rxSimBound cfg) *
            (Real.sqrt cfg.rxLayers * ‖ψ₁ - ψ₂‖) := by
          refine mul_le_mul_of_nonneg_left ?_ (by have := rxSimBound_nonneg cfg; positivity)
          simpa using sum_fin_norm_le_sqrt_mul_norm (ψ₁ - ψ₂)
      _ = rxSimLipschitz cfg * ‖ψ₁ - ψ₂‖ := by rw [rxSimLipschitz_def]; ring
  · rw [rxSimMat_eq_zero_of_rxLayers_eq_zero cfg ψ₁ (by omega),
      rxSimMat_eq_zero_of_rxLayers_eq_zero cfg ψ₂ (by omega), sub_self, norm_zero]
    exact mul_nonneg (rxSimLipschitz_nonneg cfg) (norm_nonneg _)

end CascadeBounds

/-! ### 2. Effective Channel, Gram Kernel, and Covariance Gradient Lipschitz Bounds -/

section ChannelAndCovBounds

/-- Frobenius norm of `X.toMatrix` equals the Hilbert norm of `X : Matrix.HermFrobenius n`. -/
theorem hermFrobenius_norm_toMatrix {n : Type*} [Fintype n] (X : Matrix.HermFrobenius n) :
    ‖X.toMatrix‖ = ‖X‖ := by
  refine le_antisymm ?_ ?_ <;> refine le_of_sq_le_sq ?_ (norm_nonneg _)
  · rw [Matrix.frobenius_norm_sq_eq_sum_normSq, Matrix.HermFrobenius.norm_sq_eq_sum_normSq]
  · rw [Matrix.HermFrobenius.norm_sq_eq_sum_normSq, Matrix.frobenius_norm_sq_eq_sum_normSq]

/-- Frobenius norm bound on a feasible transmit covariance matrix. -/
theorem norm_cov_toMatrix_le {cfg : SimConfig} {Q : CovSpace cfg}
    (hQ : Q ∈ covFeasibleSet cfg) : ‖Q.toMatrix‖ ≤ max cfg.maxPower 0 := by
  have h1 : ‖Q‖ ≤ (Q.toMatrix.trace).re :=
    Optimization.norm_hermFrobenius_le_trace_re_of_posSemidef hQ.1
  rw [← hermFrobenius_norm_toMatrix Q] at h1
  exact (h1.trans hQ.2).trans (le_max_left _ _)

/-- Left multiplication by `gramKernel` does not increase Frobenius norm when `Q ≽ 0`. -/
theorem norm_gramKernel_mul_le (cfg : SimConfig)
    (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ) {Q : CovSpace cfg}
    (hQ : Q.toMatrix.PosSemidef) (φ : TxPhaseSpace cfg) (ψ : RxPhaseSpace cfg)
    {p : Type*} [Fintype p] (B : Matrix (Fin cfg.rxAntennas) p ℂ) :
    ‖gramKernel cfg G Q φ ψ * B‖ ≤ ‖B‖ := by
  have hpsd := Matrix.posSemidef_mul_mul_conjTranspose (normalizedChannel cfg G φ ψ) hQ
  have hop := Matrix.PosSemidef.l2_opNorm_inv_one_add_le_one hpsd
  rw [← gramKernel_def] at hop
  calc ‖gramKernel cfg G Q φ ψ * B‖
      ≤ (@Norm.norm (Matrix (Fin cfg.rxAntennas) (Fin cfg.rxAntennas) ℂ)
            Matrix.instL2OpNormedAddCommGroup.toNorm (gramKernel cfg G Q φ ψ)) * ‖B‖ :=
        Matrix.l2_opNorm_mul_frobenius_norm_le _ _
    _ ≤ 1 * ‖B‖ := mul_le_mul_of_nonneg_right hop (norm_nonneg B)
    _ = ‖B‖ := one_mul _

/-- Right multiplication by `gramKernel` does not increase Frobenius norm when `Q ≽ 0`. -/
theorem norm_mul_gramKernel_le (cfg : SimConfig)
    (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ) {Q : CovSpace cfg}
    (hQ : Q.toMatrix.PosSemidef) (φ : TxPhaseSpace cfg) (ψ : RxPhaseSpace cfg)
    {p : Type*} [Fintype p] (A : Matrix p (Fin cfg.rxAntennas) ℂ) :
    ‖A * gramKernel cfg G Q φ ψ‖ ≤ ‖A‖ := by
  have hKh : (gramKernel cfg G Q φ ψ)ᴴ = gramKernel cfg G Q φ ψ :=
    (isHermitian_gramKernel cfg G Q φ ψ).eq
  calc ‖A * gramKernel cfg G Q φ ψ‖
      = ‖(A * gramKernel cfg G Q φ ψ)ᴴ‖ := (Matrix.frobenius_norm_conjTranspose _).symm
    _ = ‖gramKernel cfg G Q φ ψ * Aᴴ‖ := by rw [Matrix.conjTranspose_mul, hKh]
    _ ≤ ‖Aᴴ‖ := norm_gramKernel_mul_le cfg G hQ φ ψ Aᴴ
    _ = ‖A‖ := Matrix.frobenius_norm_conjTranspose A

/-- Uniform Frobenius norm bound `B_H` on `normalizedChannel cfg G φ ψ` over `txPolydiskSet` and
`rxPolydiskSet`. -/
def normalizedChannelBound (cfg : SimConfig)
    (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ) : ℝ :=
  rxSimBound cfg * ‖normalizedHMIMO cfg G‖ * txSimBound cfg

/-- Definitional unfolding of `normalizedChannelBound`. -/
theorem normalizedChannelBound_def (cfg : SimConfig)
    (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ) :
    normalizedChannelBound cfg G = rxSimBound cfg * ‖normalizedHMIMO cfg G‖ * txSimBound cfg := by
  rw [normalizedChannelBound]

/-- Nonnegativity of `normalizedChannelBound`. -/
theorem normalizedChannelBound_nonneg (cfg : SimConfig)
    (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ) : 0 ≤ normalizedChannelBound cfg G := by
  rw [normalizedChannelBound_def]
  have := rxSimBound_nonneg cfg; have := txSimBound_nonneg cfg; positivity

/-- Uniform Frobenius norm bound on `normalizedChannel cfg G φ ψ` over feasible phases. -/
theorem norm_normalizedChannel_le (cfg : SimConfig)
    (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ) {φ : TxPhaseSpace cfg}
    (hφ : φ ∈ txPolydiskSet cfg) {ψ : RxPhaseSpace cfg} (hψ : ψ ∈ rxPolydiskSet cfg) :
    ‖normalizedChannel cfg G φ ψ‖ ≤ normalizedChannelBound cfg G := by
  rw [normalizedChannel_eq_rxSimMat_mul_normalizedHMIMO_mul_txSimMat, normalizedChannelBound_def]
  calc ‖rxSimMat cfg ψ * normalizedHMIMO cfg G * txSimMat cfg φ‖
      ≤ ‖rxSimMat cfg ψ * normalizedHMIMO cfg G‖ * ‖txSimMat cfg φ‖ :=
        Matrix.frobenius_norm_mul _ _
    _ ≤ (‖rxSimMat cfg ψ‖ * ‖normalizedHMIMO cfg G‖) * ‖txSimMat cfg φ‖ :=
        mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _)
    _ ≤ (rxSimBound cfg * ‖normalizedHMIMO cfg G‖) * txSimBound cfg :=
        mul_le_mul (mul_le_mul_of_nonneg_right (norm_rxSimMat_le cfg hψ) (norm_nonneg _))
          (norm_txSimMat_le cfg hφ) (norm_nonneg _)
          (by have := rxSimBound_nonneg cfg; positivity)

/-- Lipschitz bound on `normalizedChannel cfg G` over feasible transmit and receive phases. -/
theorem norm_normalizedChannel_sub_le (cfg : SimConfig)
    (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ) {φ₁ φ₂ : TxPhaseSpace cfg}
    (hφ₁ : φ₁ ∈ txPolydiskSet cfg) (hφ₂ : φ₂ ∈ txPolydiskSet cfg) {ψ₁ ψ₂ : RxPhaseSpace cfg}
    (hψ₁ : ψ₁ ∈ rxPolydiskSet cfg) (hψ₂ : ψ₂ ∈ rxPolydiskSet cfg) :
    ‖normalizedChannel cfg G φ₁ ψ₁ - normalizedChannel cfg G φ₂ ψ₂‖ ≤
      (rxSimBound cfg * ‖normalizedHMIMO cfg G‖ * txSimLipschitz cfg) * ‖φ₁ - φ₂‖ +
        (rxSimLipschitz cfg * ‖normalizedHMIMO cfg G‖ * txSimBound cfg) * ‖ψ₁ - ψ₂‖ := by
  let Gbar := normalizedHMIMO cfg G
  have hsplit : normalizedChannel cfg G φ₁ ψ₁ - normalizedChannel cfg G φ₂ ψ₂ =
      rxSimMat cfg ψ₁ * Gbar * (txSimMat cfg φ₁ - txSimMat cfg φ₂) +
        (rxSimMat cfg ψ₁ - rxSimMat cfg ψ₂) * Gbar * txSimMat cfg φ₂ := by
    rw [normalizedChannel_eq_rxSimMat_mul_normalizedHMIMO_mul_txSimMat,
      normalizedChannel_eq_rxSimMat_mul_normalizedHMIMO_mul_txSimMat]
    simp only [Gbar, Matrix.mul_sub, Matrix.sub_mul]
    abel
  have ht1 : ‖rxSimMat cfg ψ₁ * Gbar * (txSimMat cfg φ₁ - txSimMat cfg φ₂)‖ ≤
      (rxSimBound cfg * ‖Gbar‖ * txSimLipschitz cfg) * ‖φ₁ - φ₂‖ := by
    calc ‖rxSimMat cfg ψ₁ * Gbar * (txSimMat cfg φ₁ - txSimMat cfg φ₂)‖
        ≤ ‖rxSimMat cfg ψ₁ * Gbar‖ * ‖txSimMat cfg φ₁ - txSimMat cfg φ₂‖ :=
          Matrix.frobenius_norm_mul _ _
      _ ≤ (‖rxSimMat cfg ψ₁‖ * ‖Gbar‖) * ‖txSimMat cfg φ₁ - txSimMat cfg φ₂‖ :=
          mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _)
      _ ≤ (rxSimBound cfg * ‖Gbar‖) * (txSimLipschitz cfg * ‖φ₁ - φ₂‖) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (norm_rxSimMat_le cfg hψ₁) (norm_nonneg _))
            (norm_txSimMat_sub_le cfg hφ₁ hφ₂) (norm_nonneg _)
            (by have := rxSimBound_nonneg cfg; positivity)
      _ = (rxSimBound cfg * ‖Gbar‖ * txSimLipschitz cfg) * ‖φ₁ - φ₂‖ := by ring
  have ht2 : ‖(rxSimMat cfg ψ₁ - rxSimMat cfg ψ₂) * Gbar * txSimMat cfg φ₂‖ ≤
      (rxSimLipschitz cfg * ‖Gbar‖ * txSimBound cfg) * ‖ψ₁ - ψ₂‖ := by
    calc ‖(rxSimMat cfg ψ₁ - rxSimMat cfg ψ₂) * Gbar * txSimMat cfg φ₂‖
        ≤ ‖(rxSimMat cfg ψ₁ - rxSimMat cfg ψ₂) * Gbar‖ * ‖txSimMat cfg φ₂‖ :=
          Matrix.frobenius_norm_mul _ _
      _ ≤ (‖rxSimMat cfg ψ₁ - rxSimMat cfg ψ₂‖ * ‖Gbar‖) * ‖txSimMat cfg φ₂‖ :=
          mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _)
      _ ≤ ((rxSimLipschitz cfg * ‖ψ₁ - ψ₂‖) * ‖Gbar‖) * txSimBound cfg :=
          mul_le_mul (mul_le_mul_of_nonneg_right (norm_rxSimMat_sub_le cfg hψ₁ hψ₂) (norm_nonneg _))
            (norm_txSimMat_le cfg hφ₂) (norm_nonneg _)
            (by have := rxSimLipschitz_nonneg cfg; positivity)
      _ = (rxSimLipschitz cfg * ‖Gbar‖ * txSimBound cfg) * ‖ψ₁ - ψ₂‖ := by ring
  rw [hsplit]
  exact (norm_add_le _ _).trans (add_le_add ht1 ht2)

/-- Lipschitz bound on `gramKernel cfg G` over `simFeasibleSet cfg`. -/
theorem norm_gramKernel_sub_le (cfg : SimConfig)
    (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ) {Q₁ Q₂ : CovSpace cfg}
    (hQ₁ : Q₁ ∈ covFeasibleSet cfg) (hQ₂ : Q₂ ∈ covFeasibleSet cfg) {φ₁ φ₂ : TxPhaseSpace cfg}
    (hφ₁ : φ₁ ∈ txPolydiskSet cfg) (hφ₂ : φ₂ ∈ txPolydiskSet cfg) {ψ₁ ψ₂ : RxPhaseSpace cfg}
    (hψ₁ : ψ₁ ∈ rxPolydiskSet cfg) (hψ₂ : ψ₂ ∈ rxPolydiskSet cfg) :
    ‖gramKernel cfg G Q₁ φ₁ ψ₁ - gramKernel cfg G Q₂ φ₂ ψ₂‖ ≤
      normalizedChannelBound cfg G ^ 2 * ‖Q₁ - Q₂‖ +
        2 * normalizedChannelBound cfg G * max cfg.maxPower 0 *
          ‖normalizedChannel cfg G φ₁ ψ₁ - normalizedChannel cfg G φ₂ ψ₂‖ := by
  let H₁ := normalizedChannel cfg G φ₁ ψ₁
  let H₂ := normalizedChannel cfg G φ₂ ψ₂
  let B := normalizedChannelBound cfg G
  let P := max cfg.maxPower 0
  have hB : 0 ≤ B := normalizedChannelBound_nonneg cfg G
  have hP : 0 ≤ P := le_max_right _ _
  have hH₁ : ‖H₁‖ ≤ B := norm_normalizedChannel_le cfg G hφ₁ hψ₁
  have hH₂ : ‖H₂‖ ≤ B := norm_normalizedChannel_le cfg G hφ₂ hψ₂
  have hQ₂_le : ‖Q₂.toMatrix‖ ≤ P := norm_cov_toMatrix_le hQ₂
  have hinv := Matrix.PosSemidef.frobenius_norm_inv_one_add_sub_le
    (Matrix.posSemidef_mul_mul_conjTranspose H₁ hQ₁.1)
    (Matrix.posSemidef_mul_mul_conjTranspose H₂ hQ₂.1)
  have hgram_split : H₁ * Q₁.toMatrix * H₁ᴴ - H₂ * Q₂.toMatrix * H₂ᴴ =
      H₁ * (Q₁.toMatrix - Q₂.toMatrix) * H₁ᴴ +
        (H₁ - H₂) * Q₂.toMatrix * H₁ᴴ + H₂ * Q₂.toMatrix * (H₁ - H₂)ᴴ := by
    simp only [Matrix.conjTranspose_sub, Matrix.mul_sub, Matrix.sub_mul]
    abel
  have ht1 : ‖H₁ * (Q₁.toMatrix - Q₂.toMatrix) * H₁ᴴ‖ ≤ B ^ 2 * ‖Q₁ - Q₂‖ := by
    have hq_norm : ‖Q₁.toMatrix - Q₂.toMatrix‖ = ‖Q₁ - Q₂‖ := by
      rw [← map_sub Matrix.HermFrobenius.toMatrix, hermFrobenius_norm_toMatrix]
    calc ‖H₁ * (Q₁.toMatrix - Q₂.toMatrix) * H₁ᴴ‖
        ≤ ‖H₁ * (Q₁.toMatrix - Q₂.toMatrix)‖ * ‖H₁ᴴ‖ := Matrix.frobenius_norm_mul _ _
      _ ≤ (‖H₁‖ * ‖Q₁.toMatrix - Q₂.toMatrix‖) * ‖H₁‖ := by
          rw [Matrix.frobenius_norm_conjTranspose]
          exact mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg H₁)
      _ ≤ (B * ‖Q₁ - Q₂‖) * B := by
          rw [hq_norm]
          exact mul_le_mul (mul_le_mul_of_nonneg_right hH₁ (norm_nonneg _)) hH₁ (norm_nonneg _)
            (by positivity)
      _ = B ^ 2 * ‖Q₁ - Q₂‖ := by ring
  have ht2 : ‖(H₁ - H₂) * Q₂.toMatrix * H₁ᴴ‖ ≤ B * P * ‖H₁ - H₂‖ := by
    calc ‖(H₁ - H₂) * Q₂.toMatrix * H₁ᴴ‖
        ≤ ‖(H₁ - H₂) * Q₂.toMatrix‖ * ‖H₁ᴴ‖ := Matrix.frobenius_norm_mul _ _
      _ ≤ (‖H₁ - H₂‖ * ‖Q₂.toMatrix‖) * ‖H₁‖ := by
          rw [Matrix.frobenius_norm_conjTranspose]
          exact mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg H₁)
      _ ≤ (‖H₁ - H₂‖ * P) * B :=
          mul_le_mul (mul_le_mul_of_nonneg_left hQ₂_le (norm_nonneg _)) hH₁ (norm_nonneg _)
            (by positivity)
      _ = B * P * ‖H₁ - H₂‖ := by ring
  have ht3 : ‖H₂ * Q₂.toMatrix * (H₁ - H₂)ᴴ‖ ≤ B * P * ‖H₁ - H₂‖ := by
    calc ‖H₂ * Q₂.toMatrix * (H₁ - H₂)ᴴ‖
        ≤ ‖H₂ * Q₂.toMatrix‖ * ‖(H₁ - H₂)ᴴ‖ := Matrix.frobenius_norm_mul _ _
      _ ≤ (‖H₂‖ * ‖Q₂.toMatrix‖) * ‖H₁ - H₂‖ := by
          rw [Matrix.frobenius_norm_conjTranspose]
          exact mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _)
      _ ≤ (B * P) * ‖H₁ - H₂‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul hH₂ hQ₂_le (norm_nonneg _) hB) (norm_nonneg _)
      _ = B * P * ‖H₁ - H₂‖ := by ring
  rw [gramKernel_def, gramKernel_def]
  calc ‖(1 + H₁ * Q₁.toMatrix * H₁ᴴ)⁻¹ - (1 + H₂ * Q₂.toMatrix * H₂ᴴ)⁻¹‖
      ≤ ‖H₁ * Q₁.toMatrix * H₁ᴴ - H₂ * Q₂.toMatrix * H₂ᴴ‖ := hinv
    _ ≤ ‖H₁ * (Q₁.toMatrix - Q₂.toMatrix) * H₁ᴴ‖ +
          ‖(H₁ - H₂) * Q₂.toMatrix * H₁ᴴ‖ + ‖H₂ * Q₂.toMatrix * (H₁ - H₂)ᴴ‖ := by
        rw [hgram_split]
        linarith [norm_add_le (H₁ * (Q₁.toMatrix - Q₂.toMatrix) * H₁ᴴ +
          (H₁ - H₂) * Q₂.toMatrix * H₁ᴴ) (H₂ * Q₂.toMatrix * (H₁ - H₂)ᴴ),
          norm_add_le (H₁ * (Q₁.toMatrix - Q₂.toMatrix) * H₁ᴴ)
            ((H₁ - H₂) * Q₂.toMatrix * H₁ᴴ)]
    _ ≤ B ^ 2 * ‖Q₁ - Q₂‖ + 2 * B * P * ‖H₁ - H₂‖ := by linarith

/-- Lipschitz constant of `covGrad` with respect to `Q` on `simFeasibleSet cfg`. -/
def covGradLipQ (cfg : SimConfig) (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ) : ℝ :=
  normalizedChannelBound cfg G ^ 4

/-- Lipschitz constant of `covGrad` with respect to `φ` on `simFeasibleSet cfg`. -/
def covGradLipTx (cfg : SimConfig) (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ) : ℝ :=
  (2 * normalizedChannelBound cfg G +
      2 * normalizedChannelBound cfg G ^ 3 * max cfg.maxPower 0) *
    (rxSimBound cfg * ‖normalizedHMIMO cfg G‖ * txSimLipschitz cfg)

/-- Lipschitz constant of `covGrad` with respect to `ψ` on `simFeasibleSet cfg`. -/
def covGradLipRx (cfg : SimConfig) (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ) : ℝ :=
  (2 * normalizedChannelBound cfg G +
      2 * normalizedChannelBound cfg G ^ 3 * max cfg.maxPower 0) *
    (rxSimLipschitz cfg * ‖normalizedHMIMO cfg G‖ * txSimBound cfg)

/-- Nonnegativity of `covGradLipQ`. -/
theorem covGradLipQ_nonneg (cfg : SimConfig)
    (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ) : 0 ≤ covGradLipQ cfg G := by
  rw [covGradLipQ]; positivity

/-- Nonnegativity of `covGradLipTx`. -/
theorem covGradLipTx_nonneg (cfg : SimConfig)
    (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ) : 0 ≤ covGradLipTx cfg G := by
  rw [covGradLipTx]
  have := normalizedChannelBound_nonneg cfg G
  have := rxSimBound_nonneg cfg
  have := txSimLipschitz_nonneg cfg
  positivity

/-- Nonnegativity of `covGradLipRx`. -/
theorem covGradLipRx_nonneg (cfg : SimConfig)
    (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ) : 0 ≤ covGradLipRx cfg G := by
  rw [covGradLipRx]
  have := normalizedChannelBound_nonneg cfg G
  have := rxSimLipschitz_nonneg cfg
  have := txSimBound_nonneg cfg
  positivity

/-- **Repaired Proposition 1 (covariance gradient)**: uniform Lipschitz bound for `covGrad`
across `(Q, φ, ψ) ∈ simFeasibleSet cfg`. -/
theorem norm_covGrad_sub_le (cfg : SimConfig) (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ)
    {Q₁ Q₂ : CovSpace cfg} (hQ₁ : Q₁ ∈ covFeasibleSet cfg) (hQ₂ : Q₂ ∈ covFeasibleSet cfg)
    {φ₁ φ₂ : TxPhaseSpace cfg} (hφ₁ : φ₁ ∈ txPolydiskSet cfg) (hφ₂ : φ₂ ∈ txPolydiskSet cfg)
    {ψ₁ ψ₂ : RxPhaseSpace cfg} (hψ₁ : ψ₁ ∈ rxPolydiskSet cfg) (hψ₂ : ψ₂ ∈ rxPolydiskSet cfg) :
    ‖covGrad cfg G Q₁ φ₁ ψ₁ - covGrad cfg G Q₂ φ₂ ψ₂‖ ≤
      covGradLipQ cfg G * ‖Q₁ - Q₂‖ + covGradLipTx cfg G * ‖φ₁ - φ₂‖ +
        covGradLipRx cfg G * ‖ψ₁ - ψ₂‖ := by
  let H₁ := normalizedChannel cfg G φ₁ ψ₁
  let H₂ := normalizedChannel cfg G φ₂ ψ₂
  let K₁ := gramKernel cfg G Q₁ φ₁ ψ₁
  let K₂ := gramKernel cfg G Q₂ φ₂ ψ₂
  let B := normalizedChannelBound cfg G
  have hB : 0 ≤ B := normalizedChannelBound_nonneg cfg G
  have hH₁ : ‖H₁‖ ≤ B := norm_normalizedChannel_le cfg G hφ₁ hψ₁
  have hH₂ : ‖H₂‖ ≤ B := norm_normalizedChannel_le cfg G hφ₂ hψ₂
  have hsplit : (covGrad cfg G Q₁ φ₁ ψ₁ - covGrad cfg G Q₂ φ₂ ψ₂).toMatrix =
      (H₁ - H₂)ᴴ * (K₁ * H₁) + H₂ᴴ * (K₁ - K₂) * H₁ + (H₂ᴴ * K₂) * (H₁ - H₂) := by
    rw [map_sub Matrix.HermFrobenius.toMatrix, toMatrix_covGrad, toMatrix_covGrad]
    simp only [H₁, H₂, K₁, K₂, Matrix.conjTranspose_sub, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_assoc]
    abel
  have ht1 : ‖(H₁ - H₂)ᴴ * (K₁ * H₁)‖ ≤ B * ‖H₁ - H₂‖ := by
    calc ‖(H₁ - H₂)ᴴ * (K₁ * H₁)‖
        ≤ ‖(H₁ - H₂)ᴴ‖ * ‖K₁ * H₁‖ := Matrix.frobenius_norm_mul _ _
      _ ≤ ‖H₁ - H₂‖ * ‖H₁‖ := by
          rw [Matrix.frobenius_norm_conjTranspose]
          exact mul_le_mul_of_nonneg_left
            (norm_gramKernel_mul_le cfg G hQ₁.1 φ₁ ψ₁ H₁) (norm_nonneg _)
      _ ≤ ‖H₁ - H₂‖ * B := mul_le_mul_of_nonneg_left hH₁ (norm_nonneg _)
      _ = B * ‖H₁ - H₂‖ := by ring
  have ht2 : ‖H₂ᴴ * (K₁ - K₂) * H₁‖ ≤ B ^ 2 * ‖K₁ - K₂‖ := by
    calc ‖H₂ᴴ * (K₁ - K₂) * H₁‖
        ≤ ‖H₂ᴴ * (K₁ - K₂)‖ * ‖H₁‖ := Matrix.frobenius_norm_mul _ _
      _ ≤ (‖H₂‖ * ‖K₁ - K₂‖) * ‖H₁‖ := by
          have hc : ‖H₂ᴴ‖ = ‖H₂‖ := Matrix.frobenius_norm_conjTranspose H₂
          rw [← hc]
          exact mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg H₁)
      _ ≤ (B * ‖K₁ - K₂‖) * B :=
          mul_le_mul (mul_le_mul_of_nonneg_right hH₂ (norm_nonneg _)) hH₁ (norm_nonneg _)
            (by positivity)
      _ = B ^ 2 * ‖K₁ - K₂‖ := by ring
  have ht3 : ‖(H₂ᴴ * K₂) * (H₁ - H₂)‖ ≤ B * ‖H₁ - H₂‖ := by
    calc ‖(H₂ᴴ * K₂) * (H₁ - H₂)‖
        ≤ ‖H₂ᴴ * K₂‖ * ‖H₁ - H₂‖ := Matrix.frobenius_norm_mul _ _
      _ ≤ ‖H₂‖ * ‖H₁ - H₂‖ := by
          have hc : ‖H₂ᴴ‖ = ‖H₂‖ := Matrix.frobenius_norm_conjTranspose H₂
          rw [← hc]
          exact mul_le_mul_of_nonneg_right
            (norm_mul_gramKernel_le cfg G hQ₂.1 φ₂ ψ₂ H₂ᴴ) (norm_nonneg _)
      _ ≤ B * ‖H₁ - H₂‖ := mul_le_mul_of_nonneg_right hH₂ (norm_nonneg _)
  have hK := norm_gramKernel_sub_le cfg G hQ₁ hQ₂ hφ₁ hφ₂ hψ₁ hψ₂
  have hH := norm_normalizedChannel_sub_le cfg G hφ₁ hφ₂ hψ₁ hψ₂
  have hnorm : ‖covGrad cfg G Q₁ φ₁ ψ₁ - covGrad cfg G Q₂ φ₂ ψ₂‖ ≤
      2 * B * ‖H₁ - H₂‖ + B ^ 2 * ‖K₁ - K₂‖ := by
    rw [← hermFrobenius_norm_toMatrix, hsplit]
    calc ‖(H₁ - H₂)ᴴ * (K₁ * H₁) + H₂ᴴ * (K₁ - K₂) * H₁ + (H₂ᴴ * K₂) * (H₁ - H₂)‖
        ≤ ‖(H₁ - H₂)ᴴ * (K₁ * H₁)‖ + ‖H₂ᴴ * (K₁ - K₂) * H₁‖ + ‖(H₂ᴴ * K₂) * (H₁ - H₂)‖ :=
          by linarith [norm_add_le ((H₁ - H₂)ᴴ * (K₁ * H₁) + H₂ᴴ * (K₁ - K₂) * H₁)
              ((H₂ᴴ * K₂) * (H₁ - H₂)),
            norm_add_le ((H₁ - H₂)ᴴ * (K₁ * H₁)) (H₂ᴴ * (K₁ - K₂) * H₁)]
      _ ≤ 2 * B * ‖H₁ - H₂‖ + B ^ 2 * ‖K₁ - K₂‖ := by linarith
  have hstep1 : 2 * B * ‖H₁ - H₂‖ + B ^ 2 * ‖K₁ - K₂‖ ≤
      B ^ 4 * ‖Q₁ - Q₂‖ +
        (2 * B + 2 * B ^ 3 * max cfg.maxPower 0) * ‖H₁ - H₂‖ := by
    have hKmul := mul_le_mul_of_nonneg_left hK (sq_nonneg B)
    linarith [show B ^ 2 * (B ^ 2 * ‖Q₁ - Q₂‖ + 2 * B * max cfg.maxPower 0 * ‖H₁ - H₂‖) =
      B ^ 4 * ‖Q₁ - Q₂‖ + 2 * B ^ 3 * max cfg.maxPower 0 * ‖H₁ - H₂‖ by ring]
  have hstep2 := mul_le_mul_of_nonneg_left hH
    (show 0 ≤ 2 * B + 2 * B ^ 3 * max cfg.maxPower 0 by
      have := le_max_right cfg.maxPower 0; positivity)
  rw [covGradLipQ, covGradLipTx, covGradLipRx]
  linarith

end ChannelAndCovBounds

end Papers.arxiv_2402_16415
