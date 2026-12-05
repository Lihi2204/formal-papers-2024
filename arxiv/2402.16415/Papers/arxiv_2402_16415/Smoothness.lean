module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasios Papazafeiropoulos, Jiancheng An,
   Pandelis Kourtessis, Tharmalingam Ratnarajah, Symeon Chatzinotas, "Achievable Rate
   Optimization for Stacked Intelligent Metasurface-Assisted Holographic MIMO Communications",
   arXiv:2402.16415 (v1), https://arxiv.org/abs/2402.16415. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_16415.ChannelBounds

/-!
# Phase-Gradient Lipschitz Bounds, Uniform Smoothness Parameter, and Errata 2–3

This module completes Proposition 1 and Theorem 1 from Section IV.A and Appendices B–C of
Papazafeiropoulos et al., *"Achievable Rate Optimization for Stacked Intelligent
Metasurface-Assisted Holographic MIMO Communications"*, arXiv:2402.16415v1, and provides
compiling counterexamples to the flawed formulas in Proposition 1 and Theorem 1.

## Main declarations

- **Repaired Proposition 1 (transmit and receive phase gradients)**: `txMidBound`, `rxMidBound`,
  `gradTxLipQ`, `gradTxLipTx`, `gradTxLipRx`, `gradRxLipQ`, `gradRxLipTx`, `gradRxLipRx`,
  `norm_gradTx_sub_le`, `norm_gradRx_sub_le`.
- **Repaired Theorem 1 (uniform smoothness constant)**: `smoothnessConst`,
  `smoothnessConst_def`, `smoothnessConst_nonneg`, `isSmoothOn_objFnState`,
  `isSmoothOn_achievableRateState`.
- **Errata 2 and 3 counterexamples**: `paperProp1CovGradRhs`, `paperThm1Lambda`,
  `erratum_prop1_covGrad_rhs_counterexample`, `erratum_thm1_paperLambda_counterexample`.

## Source correspondence & errata

Corresponds to Section IV.A (Definition 1 of `Λ`-smoothness, Proposition 1, Theorem 1) and
Appendices B–C of `StackedMIMOCapacity.tex`. In `arXiv:2402.16415v1`, Proposition 1 omits
`‖Q¹ - Q²‖`, drops `1/N_0` factors, and omits `‖K₁ - K₂‖` and off-layer phase differences;
Theorem 1 builds a point-dependent `Λ` that fails on `unitSimConfig` at `N_0 = 0.01`.
-/

public section
noncomputable section

open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix Matrix.Norms.Frobenius
  MatrixOrder

namespace Papers.arxiv_2402_16415

/-! ### 1. Prefix/Suffix Sensitivity and Repaired Proposition 1 for Phase Gradients -/
section PhaseGradientLipschitz

private lemma norm_txPrefixAux_sub_le (cfg : SimConfig) {φ₁ φ₂ : TxPhaseSpace cfg}
    (hφ₁ : φ₁ ∈ txPolydiskSet cfg) (hφ₂ : φ₂ ∈ txPolydiskSet cfg) {k : ℕ} (hk : k < cfg.txLayers) :
    ‖txPrefixAux cfg φ₁ k - txPrefixAux cfg φ₂ k‖ ≤
      (∑ j : Fin cfg.txLayers with j.val < k, ‖(φ₁ - φ₂) j‖) *
        (‖txInputDiffMat cfg‖ * ‖txInterDiffMat cfg‖ ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk' : k < cfg.txLayers := Nat.lt_of_succ_lt hk
    let W := txInterDiffMat cfg
    let D₁ := Matrix.diagonal (φ₁ ⟨k, hk'⟩).ofLp
    let D₂ := Matrix.diagonal (φ₂ ⟨k, hk'⟩).ofLp
    let P₁ := txPrefixAux cfg φ₁ k
    let P₂ := txPrefixAux cfg φ₂ k
    have hsplit : txPrefixAux cfg φ₁ (k + 1) - txPrefixAux cfg φ₂ (k + 1) =
        (W * D₁) * (P₁ - P₂) + W * (D₁ - D₂) * P₂ := by
      rw [txPrefixAux_succ_of_lt cfg φ₁ hk', txPrefixAux_succ_of_lt cfg φ₂ hk']
      simp only [W, D₁, D₂, P₁, P₂, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      abel
    have ht1 : ‖(W * D₁) * (P₁ - P₂)‖ ≤
        (∑ j : Fin cfg.txLayers with j.val < k, ‖(φ₁ - φ₂) j‖) *
          (‖txInputDiffMat cfg‖ * ‖W‖ ^ (k + 1)) := by
      calc ‖(W * D₁) * (P₁ - P₂)‖ ≤ ‖W * D₁‖ * ‖P₁ - P₂‖ := Matrix.frobenius_norm_mul _ _
        _ ≤ ‖W‖ * ‖P₁ - P₂‖ :=
            mul_le_mul_of_nonneg_right
              (frobenius_norm_mul_diagonal_le_of_le_one _
                (fun m ↦ (mem_txPolydiskSet_iff.mp hφ₁) ⟨k, hk'⟩ m)) (norm_nonneg _)
        _ ≤ ‖W‖ * ((∑ j : Fin cfg.txLayers with j.val < k, ‖(φ₁ - φ₂) j‖) *
              (‖txInputDiffMat cfg‖ * ‖W‖ ^ k)) :=
            mul_le_mul_of_nonneg_left (ih hk') (norm_nonneg W)
        _ = (∑ j : Fin cfg.txLayers with j.val < k, ‖(φ₁ - φ₂) j‖) *
              (‖txInputDiffMat cfg‖ * ‖W‖ ^ (k + 1)) := by rw [pow_succ']; ring
    have hd_eq : D₁ - D₂ = Matrix.diagonal ((φ₁ ⟨k, hk'⟩ - φ₂ ⟨k, hk'⟩).ofLp) := by
      ext i j; by_cases hij : i = j <;> simp [D₁, D₂, hij]
    have ht2 : ‖W * (D₁ - D₂) * P₂‖ ≤
        ‖(φ₁ - φ₂) ⟨k, hk'⟩‖ * (‖txInputDiffMat cfg‖ * ‖W‖ ^ (k + 1)) := by
      calc ‖W * (D₁ - D₂) * P₂‖ ≤ ‖W * (D₁ - D₂)‖ * ‖P₂‖ := Matrix.frobenius_norm_mul _ _
        _ ≤ (‖W‖ * ‖D₁ - D₂‖) * ‖P₂‖ :=
            mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg P₂)
        _ ≤ (‖W‖ * ‖(φ₁ - φ₂) ⟨k, hk'⟩‖) * (‖txInputDiffMat cfg‖ * ‖W‖ ^ k) := by
            rw [hd_eq, frobenius_norm_diagonal_eq]
            exact mul_le_mul_of_nonneg_left (norm_txPrefixAux_le cfg hφ₂ hk') (by positivity)
        _ = ‖(φ₁ - φ₂) ⟨k, hk'⟩‖ * (‖txInputDiffMat cfg‖ * ‖W‖ ^ (k + 1)) := by
            rw [pow_succ']; ring
    have hfilter : (Finset.univ.filter fun j : Fin cfg.txLayers ↦ j.val < k + 1) =
        insert ⟨k, hk'⟩ (Finset.univ.filter fun j : Fin cfg.txLayers ↦ j.val < k) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega
    have hnotmem : ⟨k, hk'⟩ ∉ (Finset.univ.filter fun j : Fin cfg.txLayers ↦ j.val < k) := by
      simp
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    rw [hfilter, Finset.sum_insert hnotmem, add_mul, add_comm]
    linarith

private lemma norm_txSuffixAbove_sub_le (cfg : SimConfig) {φ₁ φ₂ : TxPhaseSpace cfg}
    (hφ₁ : φ₁ ∈ txPolydiskSet cfg) (hφ₂ : φ₂ ∈ txPolydiskSet cfg) {m : ℕ} (hm : m ≤ cfg.txLayers) :
    ‖txSuffixAbove cfg φ₁ m - txSuffixAbove cfg φ₂ m‖ ≤
      (∑ j : Fin cfg.txLayers with m ≤ j.val, ‖(φ₁ - φ₂) j‖) *
        (Real.sqrt cfg.txAtoms * ‖txInterDiffMat cfg‖ ^ (cfg.txLayers - m)) := by
  induction hd : cfg.txLayers - m generalizing m with
  | zero =>
    have hle : cfg.txLayers ≤ m := by omega
    rw [txSuffixAbove_eq_one_of_le cfg φ₁ hle, txSuffixAbove_eq_one_of_le cfg φ₂ hle, sub_self,
      norm_zero]
    exact mul_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)
  | succ d ih =>
    have hm_lt : m < cfg.txLayers := by omega
    have hm1 : m + 1 ≤ cfg.txLayers := by omega
    have hd1 : cfg.txLayers - (m + 1) = d := by omega
    let S₁ := txSuffixAbove cfg φ₁ (m + 1)
    let S₂ := txSuffixAbove cfg φ₂ (m + 1)
    let D₁ := Matrix.diagonal (φ₁ ⟨m, hm_lt⟩).ofLp
    let D₂ := Matrix.diagonal (φ₂ ⟨m, hm_lt⟩).ofLp
    let W := txInterDiffMat cfg
    have hsplit : txSuffixAbove cfg φ₁ m - txSuffixAbove cfg φ₂ m =
        (S₁ - S₂) * D₁ * W + S₂ * (D₁ - D₂) * W := by
      rw [txSuffixAbove_of_lt cfg φ₁ hm_lt, txSuffixAbove_of_lt cfg φ₂ hm_lt]
      simp only [S₁, S₂, D₁, D₂, W, Matrix.sub_mul, Matrix.mul_sub]
      abel
    have ht1 : ‖(S₁ - S₂) * D₁ * W‖ ≤
        (∑ j : Fin cfg.txLayers with m + 1 ≤ j.val, ‖(φ₁ - φ₂) j‖) *
          (Real.sqrt cfg.txAtoms * ‖W‖ ^ (d + 1)) := by
      calc ‖(S₁ - S₂) * D₁ * W‖ ≤ ‖(S₁ - S₂) * D₁‖ * ‖W‖ := Matrix.frobenius_norm_mul _ _
        _ ≤ ‖S₁ - S₂‖ * ‖W‖ :=
            mul_le_mul_of_nonneg_right
              (frobenius_norm_mul_diagonal_le_of_le_one _
                (fun i ↦ (mem_txPolydiskSet_iff.mp hφ₁) ⟨m, hm_lt⟩ i)) (norm_nonneg _)
        _ ≤ ((∑ j : Fin cfg.txLayers with m + 1 ≤ j.val, ‖(φ₁ - φ₂) j‖) *
              (Real.sqrt cfg.txAtoms * ‖W‖ ^ d)) * ‖W‖ :=
            mul_le_mul_of_nonneg_right (ih hm1 hd1) (norm_nonneg W)
        _ = (∑ j : Fin cfg.txLayers with m + 1 ≤ j.val, ‖(φ₁ - φ₂) j‖) *
              (Real.sqrt cfg.txAtoms * ‖W‖ ^ (d + 1)) := by rw [pow_succ]; ring
    have hd_eq : D₁ - D₂ = Matrix.diagonal ((φ₁ ⟨m, hm_lt⟩ - φ₂ ⟨m, hm_lt⟩).ofLp) := by
      ext i j; by_cases hij : i = j <;> simp [D₁, D₂, hij]
    have ht2 : ‖S₂ * (D₁ - D₂) * W‖ ≤
        ‖(φ₁ - φ₂) ⟨m, hm_lt⟩‖ * (Real.sqrt cfg.txAtoms * ‖W‖ ^ (d + 1)) := by
      calc ‖S₂ * (D₁ - D₂) * W‖ ≤ ‖S₂ * (D₁ - D₂)‖ * ‖W‖ := Matrix.frobenius_norm_mul _ _
        _ ≤ (‖S₂‖ * ‖D₁ - D₂‖) * ‖W‖ :=
            mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg W)
        _ ≤ ((Real.sqrt cfg.txAtoms * ‖W‖ ^ d) * ‖(φ₁ - φ₂) ⟨m, hm_lt⟩‖) * ‖W‖ := by
            rw [hd_eq, frobenius_norm_diagonal_eq]
            have hs2 := hd1 ▸ norm_txSuffixAbove_le cfg hφ₂ hm1
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hs2 (norm_nonneg _)) (norm_nonneg W)
        _ = ‖(φ₁ - φ₂) ⟨m, hm_lt⟩‖ * (Real.sqrt cfg.txAtoms * ‖W‖ ^ (d + 1)) := by
            rw [pow_succ]; ring
    have hfilter : (Finset.univ.filter fun j : Fin cfg.txLayers ↦ m ≤ j.val) =
        insert ⟨m, hm_lt⟩ (Finset.univ.filter fun j : Fin cfg.txLayers ↦ m + 1 ≤ j.val) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega
    have hnotmem : ⟨m, hm_lt⟩ ∉
        (Finset.univ.filter fun j : Fin cfg.txLayers ↦ m + 1 ≤ j.val) := by
      simp
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    rw [hfilter, Finset.sum_insert hnotmem, add_mul, add_comm]
    linarith

private lemma norm_rxPrefixAux_sub_le (cfg : SimConfig) {ψ₁ ψ₂ : RxPhaseSpace cfg}
    (hψ₁ : ψ₁ ∈ rxPolydiskSet cfg) (hψ₂ : ψ₂ ∈ rxPolydiskSet cfg) {k : ℕ} (hk : k < cfg.rxLayers) :
    ‖rxPrefixAux cfg ψ₁ k - rxPrefixAux cfg ψ₂ k‖ ≤
      (∑ j : Fin cfg.rxLayers with j.val < k, ‖(ψ₁ - ψ₂) j‖) *
        (‖rxOutputDiffMat cfg‖ * ‖rxInterDiffMat cfg‖ ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk' : k < cfg.rxLayers := Nat.lt_of_succ_lt hk
    let P₁ := rxPrefixAux cfg ψ₁ k
    let P₂ := rxPrefixAux cfg ψ₂ k
    let D₁ := Matrix.diagonal (ψ₁ ⟨k, hk'⟩).ofLp
    let D₂ := Matrix.diagonal (ψ₂ ⟨k, hk'⟩).ofLp
    let U := rxInterDiffMat cfg
    have hsplit : rxPrefixAux cfg ψ₁ (k + 1) - rxPrefixAux cfg ψ₂ (k + 1) =
        (P₁ - P₂) * D₁ * U + P₂ * (D₁ - D₂) * U := by
      rw [rxPrefixAux_succ_of_lt cfg ψ₁ hk', rxPrefixAux_succ_of_lt cfg ψ₂ hk']
      simp only [P₁, P₂, D₁, D₂, U, Matrix.sub_mul, Matrix.mul_sub]
      abel
    have ht1 : ‖(P₁ - P₂) * D₁ * U‖ ≤
        (∑ j : Fin cfg.rxLayers with j.val < k, ‖(ψ₁ - ψ₂) j‖) *
          (‖rxOutputDiffMat cfg‖ * ‖U‖ ^ (k + 1)) := by
      calc ‖(P₁ - P₂) * D₁ * U‖ ≤ ‖(P₁ - P₂) * D₁‖ * ‖U‖ := Matrix.frobenius_norm_mul _ _
        _ ≤ ‖P₁ - P₂‖ * ‖U‖ :=
            mul_le_mul_of_nonneg_right
              (frobenius_norm_mul_diagonal_le_of_le_one _
                (fun n ↦ (mem_rxPolydiskSet_iff.mp hψ₁) ⟨k, hk'⟩ n)) (norm_nonneg _)
        _ ≤ ((∑ j : Fin cfg.rxLayers with j.val < k, ‖(ψ₁ - ψ₂) j‖) *
              (‖rxOutputDiffMat cfg‖ * ‖U‖ ^ k)) * ‖U‖ :=
            mul_le_mul_of_nonneg_right (ih hk') (norm_nonneg U)
        _ = (∑ j : Fin cfg.rxLayers with j.val < k, ‖(ψ₁ - ψ₂) j‖) *
              (‖rxOutputDiffMat cfg‖ * ‖U‖ ^ (k + 1)) := by rw [pow_succ']; ring
    have hd_eq : D₁ - D₂ = Matrix.diagonal ((ψ₁ ⟨k, hk'⟩ - ψ₂ ⟨k, hk'⟩).ofLp) := by
      ext i j; by_cases hij : i = j <;> simp [D₁, D₂, hij]
    have ht2 : ‖P₂ * (D₁ - D₂) * U‖ ≤
        ‖(ψ₁ - ψ₂) ⟨k, hk'⟩‖ * (‖rxOutputDiffMat cfg‖ * ‖U‖ ^ (k + 1)) := by
      calc ‖P₂ * (D₁ - D₂) * U‖ ≤ ‖P₂ * (D₁ - D₂)‖ * ‖U‖ := Matrix.frobenius_norm_mul _ _
        _ ≤ (‖P₂‖ * ‖D₁ - D₂‖) * ‖U‖ :=
            mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg U)
        _ ≤ ((‖rxOutputDiffMat cfg‖ * ‖U‖ ^ k) * ‖(ψ₁ - ψ₂) ⟨k, hk'⟩‖) * ‖U‖ := by
            rw [hd_eq, frobenius_norm_diagonal_eq]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (norm_rxPrefixAux_le cfg hψ₂ hk') (norm_nonneg _))
              (norm_nonneg U)
        _ = ‖(ψ₁ - ψ₂) ⟨k, hk'⟩‖ * (‖rxOutputDiffMat cfg‖ * ‖U‖ ^ (k + 1)) := by
            rw [pow_succ']; ring
    have hfilter : (Finset.univ.filter fun j : Fin cfg.rxLayers ↦ j.val < k + 1) =
        insert ⟨k, hk'⟩ (Finset.univ.filter fun j : Fin cfg.rxLayers ↦ j.val < k) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega
    have hnotmem : ⟨k, hk'⟩ ∉ (Finset.univ.filter fun j : Fin cfg.rxLayers ↦ j.val < k) := by
      simp
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    rw [hfilter, Finset.sum_insert hnotmem, add_mul, add_comm]
    linarith

private lemma norm_rxSuffixAbove_sub_le (cfg : SimConfig) {ψ₁ ψ₂ : RxPhaseSpace cfg}
    (hψ₁ : ψ₁ ∈ rxPolydiskSet cfg) (hψ₂ : ψ₂ ∈ rxPolydiskSet cfg) {m : ℕ} (hm : m ≤ cfg.rxLayers) :
    ‖rxSuffixAbove cfg ψ₁ m - rxSuffixAbove cfg ψ₂ m‖ ≤
      (∑ j : Fin cfg.rxLayers with m ≤ j.val, ‖(ψ₁ - ψ₂) j‖) *
        (Real.sqrt cfg.rxAtoms * ‖rxInterDiffMat cfg‖ ^ (cfg.rxLayers - m)) := by
  induction hd : cfg.rxLayers - m generalizing m with
  | zero =>
    have hle : cfg.rxLayers ≤ m := by omega
    rw [rxSuffixAbove_eq_one_of_le cfg ψ₁ hle, rxSuffixAbove_eq_one_of_le cfg ψ₂ hle, sub_self,
      norm_zero]
    exact mul_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)
  | succ d ih =>
    have hm_lt : m < cfg.rxLayers := by omega
    have hm1 : m + 1 ≤ cfg.rxLayers := by omega
    have hd1 : cfg.rxLayers - (m + 1) = d := by omega
    let U := rxInterDiffMat cfg
    let D₁ := Matrix.diagonal (ψ₁ ⟨m, hm_lt⟩).ofLp
    let D₂ := Matrix.diagonal (ψ₂ ⟨m, hm_lt⟩).ofLp
    let S₁ := rxSuffixAbove cfg ψ₁ (m + 1)
    let S₂ := rxSuffixAbove cfg ψ₂ (m + 1)
    have hsplit : rxSuffixAbove cfg ψ₁ m - rxSuffixAbove cfg ψ₂ m =
        U * (D₁ * (S₁ - S₂)) + U * (D₁ - D₂) * S₂ := by
      rw [rxSuffixAbove_of_lt cfg ψ₁ hm_lt, rxSuffixAbove_of_lt cfg ψ₂ hm_lt]
      simp only [U, D₁, D₂, S₁, S₂, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      abel
    have ht1 : ‖U * (D₁ * (S₁ - S₂))‖ ≤
        (∑ j : Fin cfg.rxLayers with m + 1 ≤ j.val, ‖(ψ₁ - ψ₂) j‖) *
          (Real.sqrt cfg.rxAtoms * ‖U‖ ^ (d + 1)) := by
      calc ‖U * (D₁ * (S₁ - S₂))‖ ≤ ‖U‖ * ‖D₁ * (S₁ - S₂)‖ := Matrix.frobenius_norm_mul _ _
        _ ≤ ‖U‖ * ‖S₁ - S₂‖ :=
            mul_le_mul_of_nonneg_left
              (frobenius_norm_diagonal_mul_le_of_le_one
                (fun i ↦ (mem_rxPolydiskSet_iff.mp hψ₁) ⟨m, hm_lt⟩ i) _) (norm_nonneg _)
        _ ≤ ‖U‖ * ((∑ j : Fin cfg.rxLayers with m + 1 ≤ j.val, ‖(ψ₁ - ψ₂) j‖) *
              (Real.sqrt cfg.rxAtoms * ‖U‖ ^ d)) :=
            mul_le_mul_of_nonneg_left (ih hm1 hd1) (norm_nonneg U)
        _ = (∑ j : Fin cfg.rxLayers with m + 1 ≤ j.val, ‖(ψ₁ - ψ₂) j‖) *
              (Real.sqrt cfg.rxAtoms * ‖U‖ ^ (d + 1)) := by rw [pow_succ]; ring
    have hd_eq : D₁ - D₂ = Matrix.diagonal ((ψ₁ ⟨m, hm_lt⟩ - ψ₂ ⟨m, hm_lt⟩).ofLp) := by
      ext i j; by_cases hij : i = j <;> simp [D₁, D₂, hij]
    have ht2 : ‖U * (D₁ - D₂) * S₂‖ ≤
        ‖(ψ₁ - ψ₂) ⟨m, hm_lt⟩‖ * (Real.sqrt cfg.rxAtoms * ‖U‖ ^ (d + 1)) := by
      calc ‖U * (D₁ - D₂) * S₂‖ ≤ ‖U * (D₁ - D₂)‖ * ‖S₂‖ := Matrix.frobenius_norm_mul _ _
        _ ≤ (‖U‖ * ‖D₁ - D₂‖) * ‖S₂‖ :=
            mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg S₂)
        _ ≤ (‖U‖ * ‖(ψ₁ - ψ₂) ⟨m, hm_lt⟩‖) * (Real.sqrt cfg.rxAtoms * ‖U‖ ^ d) := by
            rw [hd_eq, frobenius_norm_diagonal_eq]
            have hs2 := hd1 ▸ norm_rxSuffixAbove_le cfg hψ₂ hm1
            exact mul_le_mul_of_nonneg_left hs2 (by positivity)
        _ = ‖(ψ₁ - ψ₂) ⟨m, hm_lt⟩‖ * (Real.sqrt cfg.rxAtoms * ‖U‖ ^ (d + 1)) := by
            rw [pow_succ]; ring
    have hfilter : (Finset.univ.filter fun j : Fin cfg.rxLayers ↦ m ≤ j.val) =
        insert ⟨m, hm_lt⟩ (Finset.univ.filter fun j : Fin cfg.rxLayers ↦ m + 1 ≤ j.val) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega
    have hnotmem : ⟨m, hm_lt⟩ ∉
        (Finset.univ.filter fun j : Fin cfg.rxLayers ↦ m + 1 ≤ j.val) := by
      simp
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    rw [hfilter, Finset.sum_insert hnotmem, add_mul, add_comm]
    linarith

private lemma norm_txSuffix_mul_norm_txPrefix_sub_le (cfg : SimConfig) {φ₁ φ₂ : TxPhaseSpace cfg}
    (hφ₁ : φ₁ ∈ txPolydiskSet cfg) (hφ₂ : φ₂ ∈ txPolydiskSet cfg) (l : Fin cfg.txLayers) :
    ‖txSuffix cfg φ₁ l‖ * ‖txPrefix cfg φ₁ l - txPrefix cfg φ₂ l‖ ≤
      txSimLipschitz cfg * ‖φ₁ - φ₂‖ := by
  have hs := norm_txSuffixAbove_le cfg hφ₁ (Nat.succ_le_of_lt l.isLt)
  have hp := norm_txPrefixAux_sub_le cfg hφ₁ hφ₂ l.isLt
  have hsum : (∑ j : Fin cfg.txLayers with j.val < l.val, ‖(φ₁ - φ₂) j‖) ≤
      Real.sqrt cfg.txLayers * ‖φ₁ - φ₂‖ :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun _ _ _ ↦ norm_nonneg _).trans (by simpa using sum_fin_norm_le_sqrt_mul_norm (φ₁ - φ₂))
  have hexp : cfg.txLayers - (l.val + 1) + l.val = cfg.txLayers - 1 := by omega
  calc ‖txSuffix cfg φ₁ l‖ * ‖txPrefix cfg φ₁ l - txPrefix cfg φ₂ l‖
      ≤ (Real.sqrt cfg.txAtoms * ‖txInterDiffMat cfg‖ ^ (cfg.txLayers - (l.val + 1))) *
          ((∑ j : Fin cfg.txLayers with j.val < l.val, ‖(φ₁ - φ₂) j‖) *
            (‖txInputDiffMat cfg‖ * ‖txInterDiffMat cfg‖ ^ l.val)) :=
        mul_le_mul hs hp (norm_nonneg _) (by positivity)
    _ = (∑ j : Fin cfg.txLayers with j.val < l.val, ‖(φ₁ - φ₂) j‖) *
          (Real.sqrt cfg.txAtoms * ‖txInputDiffMat cfg‖ *
            (‖txInterDiffMat cfg‖ ^ (cfg.txLayers - (l.val + 1)) *
              ‖txInterDiffMat cfg‖ ^ l.val)) := by ring
    _ = (∑ j : Fin cfg.txLayers with j.val < l.val, ‖(φ₁ - φ₂) j‖) *
          (Real.sqrt cfg.txAtoms * txSimBound cfg) := by
        rw [← pow_add, hexp, txSimBound_def]; ring
    _ ≤ (Real.sqrt cfg.txLayers * ‖φ₁ - φ₂‖) * (Real.sqrt cfg.txAtoms * txSimBound cfg) :=
        mul_le_mul_of_nonneg_right hsum (by have := txSimBound_nonneg cfg; positivity)
    _ = txSimLipschitz cfg * ‖φ₁ - φ₂‖ := by rw [txSimLipschitz_def]; ring

private lemma norm_txSuffix_sub_mul_norm_txPrefix_le (cfg : SimConfig) {φ₁ φ₂ : TxPhaseSpace cfg}
    (hφ₁ : φ₁ ∈ txPolydiskSet cfg) (hφ₂ : φ₂ ∈ txPolydiskSet cfg) (l : Fin cfg.txLayers) :
    ‖txSuffix cfg φ₁ l - txSuffix cfg φ₂ l‖ * ‖txPrefix cfg φ₂ l‖ ≤
      txSimLipschitz cfg * ‖φ₁ - φ₂‖ := by
  have hs := norm_txSuffixAbove_sub_le cfg hφ₁ hφ₂ (Nat.succ_le_of_lt l.isLt)
  have hp := norm_txPrefixAux_le cfg hφ₂ l.isLt
  have hsum : (∑ j : Fin cfg.txLayers with l.val + 1 ≤ j.val, ‖(φ₁ - φ₂) j‖) ≤
      Real.sqrt cfg.txLayers * ‖φ₁ - φ₂‖ :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun _ _ _ ↦ norm_nonneg _).trans (by simpa using sum_fin_norm_le_sqrt_mul_norm (φ₁ - φ₂))
  have hexp : cfg.txLayers - (l.val + 1) + l.val = cfg.txLayers - 1 := by omega
  calc ‖txSuffix cfg φ₁ l - txSuffix cfg φ₂ l‖ * ‖txPrefix cfg φ₂ l‖
      ≤ ((∑ j : Fin cfg.txLayers with l.val + 1 ≤ j.val, ‖(φ₁ - φ₂) j‖) *
            (Real.sqrt cfg.txAtoms * ‖txInterDiffMat cfg‖ ^ (cfg.txLayers - (l.val + 1)))) *
          (‖txInputDiffMat cfg‖ * ‖txInterDiffMat cfg‖ ^ l.val) :=
        mul_le_mul hs hp (norm_nonneg _) (by positivity)
    _ = (∑ j : Fin cfg.txLayers with l.val + 1 ≤ j.val, ‖(φ₁ - φ₂) j‖) *
          (Real.sqrt cfg.txAtoms * ‖txInputDiffMat cfg‖ *
            (‖txInterDiffMat cfg‖ ^ (cfg.txLayers - (l.val + 1)) *
              ‖txInterDiffMat cfg‖ ^ l.val)) := by ring
    _ = (∑ j : Fin cfg.txLayers with l.val + 1 ≤ j.val, ‖(φ₁ - φ₂) j‖) *
          (Real.sqrt cfg.txAtoms * txSimBound cfg) := by
        rw [← pow_add, hexp, txSimBound_def]; ring
    _ ≤ (Real.sqrt cfg.txLayers * ‖φ₁ - φ₂‖) * (Real.sqrt cfg.txAtoms * txSimBound cfg) :=
        mul_le_mul_of_nonneg_right hsum (by have := txSimBound_nonneg cfg; positivity)
    _ = txSimLipschitz cfg * ‖φ₁ - φ₂‖ := by rw [txSimLipschitz_def]; ring

private lemma norm_rxPrefix_mul_norm_rxSuffix_sub_le (cfg : SimConfig) {ψ₁ ψ₂ : RxPhaseSpace cfg}
    (hψ₁ : ψ₁ ∈ rxPolydiskSet cfg) (hψ₂ : ψ₂ ∈ rxPolydiskSet cfg) (k : Fin cfg.rxLayers) :
    ‖rxPrefix cfg ψ₁ k‖ * ‖rxSuffix cfg ψ₁ k - rxSuffix cfg ψ₂ k‖ ≤
      rxSimLipschitz cfg * ‖ψ₁ - ψ₂‖ := by
  have hp := norm_rxPrefixAux_le cfg hψ₁ k.isLt
  have hs := norm_rxSuffixAbove_sub_le cfg hψ₁ hψ₂ (Nat.succ_le_of_lt k.isLt)
  have hsum : (∑ j : Fin cfg.rxLayers with k.val + 1 ≤ j.val, ‖(ψ₁ - ψ₂) j‖) ≤
      Real.sqrt cfg.rxLayers * ‖ψ₁ - ψ₂‖ :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun _ _ _ ↦ norm_nonneg _).trans (by simpa using sum_fin_norm_le_sqrt_mul_norm (ψ₁ - ψ₂))
  have hexp : k.val + (cfg.rxLayers - (k.val + 1)) = cfg.rxLayers - 1 := by omega
  calc ‖rxPrefix cfg ψ₁ k‖ * ‖rxSuffix cfg ψ₁ k - rxSuffix cfg ψ₂ k‖
      ≤ (‖rxOutputDiffMat cfg‖ * ‖rxInterDiffMat cfg‖ ^ k.val) *
          ((∑ j : Fin cfg.rxLayers with k.val + 1 ≤ j.val, ‖(ψ₁ - ψ₂) j‖) *
            (Real.sqrt cfg.rxAtoms * ‖rxInterDiffMat cfg‖ ^ (cfg.rxLayers - (k.val + 1)))) :=
        mul_le_mul hp hs (norm_nonneg _) (by positivity)
    _ = (∑ j : Fin cfg.rxLayers with k.val + 1 ≤ j.val, ‖(ψ₁ - ψ₂) j‖) *
          (Real.sqrt cfg.rxAtoms * ‖rxOutputDiffMat cfg‖ *
            (‖rxInterDiffMat cfg‖ ^ k.val *
              ‖rxInterDiffMat cfg‖ ^ (cfg.rxLayers - (k.val + 1)))) := by ring
    _ = (∑ j : Fin cfg.rxLayers with k.val + 1 ≤ j.val, ‖(ψ₁ - ψ₂) j‖) *
          (Real.sqrt cfg.rxAtoms * rxSimBound cfg) := by
        rw [← pow_add, hexp, rxSimBound_def]; ring
    _ ≤ (Real.sqrt cfg.rxLayers * ‖ψ₁ - ψ₂‖) * (Real.sqrt cfg.rxAtoms * rxSimBound cfg) :=
        mul_le_mul_of_nonneg_right hsum (by have := rxSimBound_nonneg cfg; positivity)
    _ = rxSimLipschitz cfg * ‖ψ₁ - ψ₂‖ := by rw [rxSimLipschitz_def]; ring

private lemma norm_rxPrefix_sub_mul_norm_rxSuffix_le (cfg : SimConfig) {ψ₁ ψ₂ : RxPhaseSpace cfg}
    (hψ₁ : ψ₁ ∈ rxPolydiskSet cfg) (hψ₂ : ψ₂ ∈ rxPolydiskSet cfg) (k : Fin cfg.rxLayers) :
    ‖rxPrefix cfg ψ₁ k - rxPrefix cfg ψ₂ k‖ * ‖rxSuffix cfg ψ₂ k‖ ≤
      rxSimLipschitz cfg * ‖ψ₁ - ψ₂‖ := by
  have hp := norm_rxPrefixAux_sub_le cfg hψ₁ hψ₂ k.isLt
  have hs := norm_rxSuffixAbove_le cfg hψ₂ (Nat.succ_le_of_lt k.isLt)
  have hsum : (∑ j : Fin cfg.rxLayers with j.val < k.val, ‖(ψ₁ - ψ₂) j‖) ≤
      Real.sqrt cfg.rxLayers * ‖ψ₁ - ψ₂‖ :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun _ _ _ ↦ norm_nonneg _).trans (by simpa using sum_fin_norm_le_sqrt_mul_norm (ψ₁ - ψ₂))
  have hexp : k.val + (cfg.rxLayers - (k.val + 1)) = cfg.rxLayers - 1 := by omega
  calc ‖rxPrefix cfg ψ₁ k - rxPrefix cfg ψ₂ k‖ * ‖rxSuffix cfg ψ₂ k‖
      ≤ ((∑ j : Fin cfg.rxLayers with j.val < k.val, ‖(ψ₁ - ψ₂) j‖) *
            (‖rxOutputDiffMat cfg‖ * ‖rxInterDiffMat cfg‖ ^ k.val)) *
          (Real.sqrt cfg.rxAtoms * ‖rxInterDiffMat cfg‖ ^ (cfg.rxLayers - (k.val + 1))) :=
        mul_le_mul hp hs (norm_nonneg _) (by positivity)
    _ = (∑ j : Fin cfg.rxLayers with j.val < k.val, ‖(ψ₁ - ψ₂) j‖) *
          (Real.sqrt cfg.rxAtoms * ‖rxOutputDiffMat cfg‖ *
            (‖rxInterDiffMat cfg‖ ^ k.val *
              ‖rxInterDiffMat cfg‖ ^ (cfg.rxLayers - (k.val + 1)))) := by ring
    _ = (∑ j : Fin cfg.rxLayers with j.val < k.val, ‖(ψ₁ - ψ₂) j‖) *
          (Real.sqrt cfg.rxAtoms * rxSimBound cfg) := by
        rw [← pow_add, hexp, rxSimBound_def]; ring
    _ ≤ (Real.sqrt cfg.rxLayers * ‖ψ₁ - ψ₂‖) * (Real.sqrt cfg.rxAtoms * rxSimBound cfg) :=
        mul_le_mul_of_nonneg_right hsum (by have := rxSimBound_nonneg cfg; positivity)
    _ = rxSimLipschitz cfg * ‖ψ₁ - ψ₂‖ := by rw [rxSimLipschitz_def]; ring

private def txMidFactor (cfg : SimConfig) (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ)
    (Q : CovSpace cfg) (φ : TxPhaseSpace cfg) (ψ : RxPhaseSpace cfg) :
    Matrix (Fin cfg.txAntennas) (Fin cfg.txAtoms) ℂ :=
  Q.toMatrix * (normalizedChannel cfg G φ ψ)ᴴ * gramKernel cfg G Q φ ψ *
    rxSimMat cfg ψ * normalizedHMIMO cfg G

/-- Uniform Frobenius norm bound on the interior factor `Q Hᴴ K Z Gbar` of `txGradMat`. -/
def txMidBound (cfg : SimConfig) (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ) : ℝ :=
  max cfg.maxPower 0 * normalizedChannelBound cfg G * rxSimBound cfg * ‖normalizedHMIMO cfg G‖

private lemma txMidBound_nonneg (cfg : SimConfig)
    (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ) : 0 ≤ txMidBound cfg G := by
  rw [txMidBound]
  have := le_max_right cfg.maxPower 0; have := normalizedChannelBound_nonneg cfg G
  have := rxSimBound_nonneg cfg; positivity

private lemma norm_txMidFactor_le (cfg : SimConfig)
    (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ) {Q : CovSpace cfg}
    (hQ : Q ∈ covFeasibleSet cfg) {φ : TxPhaseSpace cfg} (hφ : φ ∈ txPolydiskSet cfg)
    {ψ : RxPhaseSpace cfg} (hψ : ψ ∈ rxPolydiskSet cfg) :
    ‖txMidFactor cfg G Q φ ψ‖ ≤ txMidBound cfg G := by
  rw [txMidFactor, txMidBound]
  have hP := le_max_right cfg.maxPower 0
  have hB := normalizedChannelBound_nonneg cfg G
  have hZ := rxSimBound_nonneg cfg
  have h1 : ‖Q.toMatrix * (normalizedChannel cfg G φ ψ)ᴴ‖ ≤
      max cfg.maxPower 0 * normalizedChannelBound cfg G := by
    calc ‖Q.toMatrix * (normalizedChannel cfg G φ ψ)ᴴ‖
        ≤ ‖Q.toMatrix‖ * ‖(normalizedChannel cfg G φ ψ)ᴴ‖ := Matrix.frobenius_norm_mul _ _
      _ ≤ max cfg.maxPower 0 * normalizedChannelBound cfg G := by
          rw [Matrix.frobenius_norm_conjTranspose]
          exact mul_le_mul (norm_cov_toMatrix_le hQ) (norm_normalizedChannel_le cfg G hφ hψ)
            (norm_nonneg _) hP
  have h2 : ‖Q.toMatrix * (normalizedChannel cfg G φ ψ)ᴴ * gramKernel cfg G Q φ ψ‖ ≤
      max cfg.maxPower 0 * normalizedChannelBound cfg G :=
    (norm_mul_gramKernel_le cfg G hQ.1 φ ψ _).trans h1
  calc ‖Q.toMatrix * (normalizedChannel cfg G φ ψ)ᴴ * gramKernel cfg G Q φ ψ *
          rxSimMat cfg ψ * normalizedHMIMO cfg G‖
      ≤ ‖Q.toMatrix * (normalizedChannel cfg G φ ψ)ᴴ * gramKernel cfg G Q φ ψ *
          rxSimMat cfg ψ‖ * ‖normalizedHMIMO cfg G‖ := Matrix.frobenius_norm_mul _ _
    _ ≤ (‖Q.toMatrix * (normalizedChannel cfg G φ ψ)ᴴ * gramKernel cfg G Q φ ψ‖ *
          ‖rxSimMat cfg ψ‖) * ‖normalizedHMIMO cfg G‖ :=
        mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _)
    _ ≤ ((max cfg.maxPower 0 * normalizedChannelBound cfg G) * rxSimBound cfg) *
          ‖normalizedHMIMO cfg G‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul h2 (norm_rxSimMat_le cfg hψ) (norm_nonneg _) (mul_nonneg hP hB))
          (norm_nonneg _)

private lemma norm_txMidFactor_sub_le (cfg : SimConfig)
    (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ) {Q₁ Q₂ : CovSpace cfg}
    (hQ₁ : Q₁ ∈ covFeasibleSet cfg) (hQ₂ : Q₂ ∈ covFeasibleSet cfg) {φ₁ φ₂ : TxPhaseSpace cfg}
    (hφ₁ : φ₁ ∈ txPolydiskSet cfg) (hφ₂ : φ₂ ∈ txPolydiskSet cfg) {ψ₁ ψ₂ : RxPhaseSpace cfg}
    (hψ₁ : ψ₁ ∈ rxPolydiskSet cfg) (hψ₂ : ψ₂ ∈ rxPolydiskSet cfg) :
    ‖txMidFactor cfg G Q₁ φ₁ ψ₁ - txMidFactor cfg G Q₂ φ₂ ψ₂‖ ≤
      (normalizedChannelBound cfg G * rxSimBound cfg * ‖normalizedHMIMO cfg G‖) * ‖Q₁ - Q₂‖ +
        (max cfg.maxPower 0 * rxSimBound cfg * ‖normalizedHMIMO cfg G‖) *
          ‖normalizedChannel cfg G φ₁ ψ₁ - normalizedChannel cfg G φ₂ ψ₂‖ +
        txMidBound cfg G *
          ‖gramKernel cfg G Q₁ φ₁ ψ₁ - gramKernel cfg G Q₂ φ₂ ψ₂‖ +
        (max cfg.maxPower 0 * normalizedChannelBound cfg G * ‖normalizedHMIMO cfg G‖) *
          ‖rxSimMat cfg ψ₁ - rxSimMat cfg ψ₂‖ := by
  let H₁ := normalizedChannel cfg G φ₁ ψ₁
  let H₂ := normalizedChannel cfg G φ₂ ψ₂
  let K₁ := gramKernel cfg G Q₁ φ₁ ψ₁
  let K₂ := gramKernel cfg G Q₂ φ₂ ψ₂
  let Z₁ := rxSimMat cfg ψ₁
  let Z₂ := rxSimMat cfg ψ₂
  let Gbar := normalizedHMIMO cfg G
  let P := max cfg.maxPower 0
  let B := normalizedChannelBound cfg G
  let bZ := rxSimBound cfg
  have hP : 0 ≤ P := le_max_right _ _
  have hB : 0 ≤ B := normalizedChannelBound_nonneg cfg G
  have hbZ : 0 ≤ bZ := rxSimBound_nonneg cfg
  have hsplit : txMidFactor cfg G Q₁ φ₁ ψ₁ - txMidFactor cfg G Q₂ φ₂ ψ₂ =
      (Q₁.toMatrix - Q₂.toMatrix) * H₁ᴴ * K₁ * Z₁ * Gbar +
        Q₂.toMatrix * (H₁ - H₂)ᴴ * K₁ * Z₁ * Gbar +
        Q₂.toMatrix * H₂ᴴ * (K₁ - K₂) * Z₁ * Gbar +
        Q₂.toMatrix * H₂ᴴ * K₂ * (Z₁ - Z₂) * Gbar := by
    rw [txMidFactor, txMidFactor]
    simp only [H₁, H₂, K₁, K₂, Z₁, Z₂, Gbar, Matrix.conjTranspose_sub, Matrix.sub_mul,
      Matrix.mul_sub]
    abel
  have ht1 : ‖(Q₁.toMatrix - Q₂.toMatrix) * H₁ᴴ * K₁ * Z₁ * Gbar‖ ≤
      (B * bZ * ‖Gbar‖) * ‖Q₁ - Q₂‖ := by
    have hq : ‖Q₁.toMatrix - Q₂.toMatrix‖ = ‖Q₁ - Q₂‖ := rfl
    have h1 : ‖(Q₁.toMatrix - Q₂.toMatrix) * H₁ᴴ * K₁‖ ≤ ‖Q₁ - Q₂‖ * B := by
      refine (norm_mul_gramKernel_le cfg G hQ₁.1 φ₁ ψ₁ _).trans ?_
      calc ‖(Q₁.toMatrix - Q₂.toMatrix) * H₁ᴴ‖
          ≤ ‖Q₁.toMatrix - Q₂.toMatrix‖ * ‖H₁ᴴ‖ := Matrix.frobenius_norm_mul _ _
        _ ≤ ‖Q₁ - Q₂‖ * B := by
            rw [hq, Matrix.frobenius_norm_conjTranspose]
            exact mul_le_mul_of_nonneg_left (norm_normalizedChannel_le cfg G hφ₁ hψ₁)
              (norm_nonneg _)
    calc ‖(Q₁.toMatrix - Q₂.toMatrix) * H₁ᴴ * K₁ * Z₁ * Gbar‖
        ≤ ‖(Q₁.toMatrix - Q₂.toMatrix) * H₁ᴴ * K₁ * Z₁‖ * ‖Gbar‖ := Matrix.frobenius_norm_mul _ _
      _ ≤ (‖(Q₁.toMatrix - Q₂.toMatrix) * H₁ᴴ * K₁‖ * ‖Z₁‖) * ‖Gbar‖ :=
          mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg Gbar)
      _ ≤ ((‖Q₁ - Q₂‖ * B) * bZ) * ‖Gbar‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul h1 (norm_rxSimMat_le cfg hψ₁) (norm_nonneg _) (by positivity))
            (norm_nonneg Gbar)
      _ = (B * bZ * ‖Gbar‖) * ‖Q₁ - Q₂‖ := by ring
  have ht2 : ‖Q₂.toMatrix * (H₁ - H₂)ᴴ * K₁ * Z₁ * Gbar‖ ≤
      (P * bZ * ‖Gbar‖) * ‖H₁ - H₂‖ := by
    have h1 : ‖Q₂.toMatrix * (H₁ - H₂)ᴴ * K₁‖ ≤ P * ‖H₁ - H₂‖ := by
      refine (norm_mul_gramKernel_le cfg G hQ₁.1 φ₁ ψ₁ _).trans ?_
      calc ‖Q₂.toMatrix * (H₁ - H₂)ᴴ‖
          ≤ ‖Q₂.toMatrix‖ * ‖(H₁ - H₂)ᴴ‖ := Matrix.frobenius_norm_mul _ _
        _ ≤ P * ‖H₁ - H₂‖ := by
            rw [Matrix.frobenius_norm_conjTranspose]
            exact mul_le_mul_of_nonneg_right (norm_cov_toMatrix_le hQ₂) (norm_nonneg _)
    calc ‖Q₂.toMatrix * (H₁ - H₂)ᴴ * K₁ * Z₁ * Gbar‖
        ≤ ‖Q₂.toMatrix * (H₁ - H₂)ᴴ * K₁ * Z₁‖ * ‖Gbar‖ := Matrix.frobenius_norm_mul _ _
      _ ≤ (‖Q₂.toMatrix * (H₁ - H₂)ᴴ * K₁‖ * ‖Z₁‖) * ‖Gbar‖ :=
          mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg Gbar)
      _ ≤ ((P * ‖H₁ - H₂‖) * bZ) * ‖Gbar‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul h1 (norm_rxSimMat_le cfg hψ₁) (norm_nonneg _) (by positivity))
            (norm_nonneg Gbar)
      _ = (P * bZ * ‖Gbar‖) * ‖H₁ - H₂‖ := by ring
  have ht3 : ‖Q₂.toMatrix * H₂ᴴ * (K₁ - K₂) * Z₁ * Gbar‖ ≤
      txMidBound cfg G * ‖K₁ - K₂‖ := by
    have h1 : ‖Q₂.toMatrix * H₂ᴴ‖ ≤ P * B := by
      calc ‖Q₂.toMatrix * H₂ᴴ‖ ≤ ‖Q₂.toMatrix‖ * ‖H₂ᴴ‖ := Matrix.frobenius_norm_mul _ _
        _ ≤ P * B := by
            rw [Matrix.frobenius_norm_conjTranspose]
            exact mul_le_mul (norm_cov_toMatrix_le hQ₂) (norm_normalizedChannel_le cfg G hφ₂ hψ₂)
              (norm_nonneg _) hP
    calc ‖Q₂.toMatrix * H₂ᴴ * (K₁ - K₂) * Z₁ * Gbar‖
        ≤ ‖Q₂.toMatrix * H₂ᴴ * (K₁ - K₂) * Z₁‖ * ‖Gbar‖ := Matrix.frobenius_norm_mul _ _
      _ ≤ (‖Q₂.toMatrix * H₂ᴴ * (K₁ - K₂)‖ * ‖Z₁‖) * ‖Gbar‖ :=
          mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg Gbar)
      _ ≤ ((‖Q₂.toMatrix * H₂ᴴ‖ * ‖K₁ - K₂‖) * ‖Z₁‖) * ‖Gbar‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _))
            (norm_nonneg Gbar)
      _ ≤ (((P * B) * ‖K₁ - K₂‖) * bZ) * ‖Gbar‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)) (norm_rxSimMat_le cfg hψ₁)
              (norm_nonneg _) (by positivity))
            (norm_nonneg Gbar)
      _ = txMidBound cfg G * ‖K₁ - K₂‖ := by rw [txMidBound]; ring
  have ht4 : ‖Q₂.toMatrix * H₂ᴴ * K₂ * (Z₁ - Z₂) * Gbar‖ ≤
      (P * B * ‖Gbar‖) * ‖Z₁ - Z₂‖ := by
    have h1 : ‖Q₂.toMatrix * H₂ᴴ * K₂‖ ≤ P * B := by
      refine (norm_mul_gramKernel_le cfg G hQ₂.1 φ₂ ψ₂ _).trans ?_
      calc ‖Q₂.toMatrix * H₂ᴴ‖ ≤ ‖Q₂.toMatrix‖ * ‖H₂ᴴ‖ := Matrix.frobenius_norm_mul _ _
        _ ≤ P * B := by
            rw [Matrix.frobenius_norm_conjTranspose]
            exact mul_le_mul (norm_cov_toMatrix_le hQ₂) (norm_normalizedChannel_le cfg G hφ₂ hψ₂)
              (norm_nonneg _) hP
    calc ‖Q₂.toMatrix * H₂ᴴ * K₂ * (Z₁ - Z₂) * Gbar‖
        ≤ ‖Q₂.toMatrix * H₂ᴴ * K₂ * (Z₁ - Z₂)‖ * ‖Gbar‖ := Matrix.frobenius_norm_mul _ _
      _ ≤ (‖Q₂.toMatrix * H₂ᴴ * K₂‖ * ‖Z₁ - Z₂‖) * ‖Gbar‖ :=
          mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg Gbar)
      _ ≤ ((P * B) * ‖Z₁ - Z₂‖) * ‖Gbar‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
            (norm_nonneg Gbar)
      _ = (P * B * ‖Gbar‖) * ‖Z₁ - Z₂‖ := by ring
  rw [hsplit]
  calc ‖_ + _‖ ≤ _ + _ := norm_add_le _ _
    _ ≤ _ + _ + _ := add_le_add_left (norm_add_le _ _) _
    _ ≤ _ + _ + _ + _ := add_le_add_left (add_le_add_left (norm_add_le _ _) _) _
    _ ≤ _ := by linarith

/-- Lipschitz constant of `gradTx` with respect to `Q` on `simFeasibleSet cfg`. -/
def gradTxLipQ (cfg : SimConfig) (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ) : ℝ :=
  2 * Real.sqrt cfg.txLayers * (Real.sqrt cfg.txAtoms * txSimBound cfg) *
    (normalizedChannelBound cfg G * rxSimBound cfg * ‖normalizedHMIMO cfg G‖ +
      txMidBound cfg G * normalizedChannelBound cfg G ^ 2)

/-- Lipschitz constant of `gradTx` with respect to `φ` on `simFeasibleSet cfg`. -/
def gradTxLipTx (cfg : SimConfig) (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ) : ℝ :=
  2 * Real.sqrt cfg.txLayers *
    (2 * txSimLipschitz cfg * txMidBound cfg G +
      (Real.sqrt cfg.txAtoms * txSimBound cfg) *
        (max cfg.maxPower 0 * rxSimBound cfg * ‖normalizedHMIMO cfg G‖ +
          txMidBound cfg G * 2 * normalizedChannelBound cfg G * max cfg.maxPower 0) *
        (rxSimBound cfg * ‖normalizedHMIMO cfg G‖ * txSimLipschitz cfg))

/-- Lipschitz constant of `gradTx` with respect to `ψ` on `simFeasibleSet cfg`. -/
def gradTxLipRx (cfg : SimConfig) (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ) : ℝ :=
  2 * Real.sqrt cfg.txLayers * (Real.sqrt cfg.txAtoms * txSimBound cfg) *
    ((max cfg.maxPower 0 * rxSimBound cfg * ‖normalizedHMIMO cfg G‖ +
        txMidBound cfg G * 2 * normalizedChannelBound cfg G * max cfg.maxPower 0) *
      (rxSimLipschitz cfg * ‖normalizedHMIMO cfg G‖ * txSimBound cfg) +
      max cfg.maxPower 0 * normalizedChannelBound cfg G * ‖normalizedHMIMO cfg G‖ *
        rxSimLipschitz cfg)

private lemma gradTxLipQ_nonneg (cfg : SimConfig)
    (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ) : 0 ≤ gradTxLipQ cfg G := by
  rw [gradTxLipQ]
  have := txSimBound_nonneg cfg; have := normalizedChannelBound_nonneg cfg G
  have := rxSimBound_nonneg cfg; have := txMidBound_nonneg cfg G; positivity

private lemma gradTxLipTx_nonneg (cfg : SimConfig)
    (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ) : 0 ≤ gradTxLipTx cfg G := by
  rw [gradTxLipTx]
  have := txSimLipschitz_nonneg cfg; have := txMidBound_nonneg cfg G
  have := txSimBound_nonneg cfg; have := rxSimBound_nonneg cfg
  have := normalizedChannelBound_nonneg cfg G; have := le_max_right cfg.maxPower 0; positivity

private lemma gradTxLipRx_nonneg (cfg : SimConfig)
    (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ) : 0 ≤ gradTxLipRx cfg G := by
  rw [gradTxLipRx]
  have := txSimBound_nonneg cfg; have := rxSimBound_nonneg cfg
  have := normalizedChannelBound_nonneg cfg G; have := txMidBound_nonneg cfg G
  have := rxSimLipschitz_nonneg cfg; have := le_max_right cfg.maxPower 0; positivity

private lemma frobenius_norm_diag_le {n : Type*} [Fintype n] (M : Matrix n n ℂ) :
    ‖WithLp.toLp 2 (Matrix.diag M)‖ ≤ ‖M‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg M)
  simp only [EuclideanSpace.norm_sq_eq, Matrix.frobenius_norm_sq_eq_sum_normSq,
    Matrix.diag_apply, Complex.normSq_eq_norm_sq]
  exact Finset.sum_le_sum fun i _ ↦
    Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖M i j‖) (Finset.mem_univ i)

/-- **Repaired Proposition 1 (transmit phase gradient)**: uniform Lipschitz bound for `gradTx`
across `(Q, φ, ψ) ∈ simFeasibleSet cfg`. -/
theorem norm_gradTx_sub_le (cfg : SimConfig) (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ)
    {Q₁ Q₂ : CovSpace cfg} (hQ₁ : Q₁ ∈ covFeasibleSet cfg) (hQ₂ : Q₂ ∈ covFeasibleSet cfg)
    {φ₁ φ₂ : TxPhaseSpace cfg} (hφ₁ : φ₁ ∈ txPolydiskSet cfg) (hφ₂ : φ₂ ∈ txPolydiskSet cfg)
    {ψ₁ ψ₂ : RxPhaseSpace cfg} (hψ₁ : ψ₁ ∈ rxPolydiskSet cfg) (hψ₂ : ψ₂ ∈ rxPolydiskSet cfg) :
    ‖gradTx cfg G Q₁ φ₁ ψ₁ - gradTx cfg G Q₂ φ₂ ψ₂‖ ≤
      gradTxLipQ cfg G * ‖Q₁ - Q₂‖ + gradTxLipTx cfg G * ‖φ₁ - φ₂‖ +
        gradTxLipRx cfg G * ‖ψ₁ - ψ₂‖ := by
  let M₁ := txMidFactor cfg G Q₁ φ₁ ψ₁
  let M₂ := txMidFactor cfg G Q₂ φ₂ ψ₂
  have hM := norm_txMidFactor_sub_le cfg G hQ₁ hQ₂ hφ₁ hφ₂ hψ₁ hψ₂
  have hK := norm_gramKernel_sub_le cfg G hQ₁ hQ₂ hφ₁ hφ₂ hψ₁ hψ₂
  have hH := norm_normalizedChannel_sub_le cfg G hφ₁ hφ₂ hψ₁ hψ₂
  have hZ := norm_rxSimMat_sub_le cfg hψ₁ hψ₂
  let R :=
    (normalizedChannelBound cfg G * rxSimBound cfg * ‖normalizedHMIMO cfg G‖ +
        txMidBound cfg G * normalizedChannelBound cfg G ^ 2) * ‖Q₁ - Q₂‖ +
      ((max cfg.maxPower 0 * rxSimBound cfg * ‖normalizedHMIMO cfg G‖ +
          txMidBound cfg G * 2 * normalizedChannelBound cfg G * max cfg.maxPower 0) *
        (rxSimBound cfg * ‖normalizedHMIMO cfg G‖ * txSimLipschitz cfg)) * ‖φ₁ - φ₂‖ +
      ((max cfg.maxPower 0 * rxSimBound cfg * ‖normalizedHMIMO cfg G‖ +
          txMidBound cfg G * 2 * normalizedChannelBound cfg G * max cfg.maxPower 0) *
        (rxSimLipschitz cfg * ‖normalizedHMIMO cfg G‖ * txSimBound cfg) +
        max cfg.maxPower 0 * normalizedChannelBound cfg G * ‖normalizedHMIMO cfg G‖ *
          rxSimLipschitz cfg) * ‖ψ₁ - ψ₂‖
  have hM_le : ‖M₁ - M₂‖ ≤ R := by
    have h1 := mul_le_mul_of_nonneg_left hK (txMidBound_nonneg cfg G)
    have h2 := mul_le_mul_of_nonneg_left hH
      (show 0 ≤ max cfg.maxPower 0 * rxSimBound cfg * ‖normalizedHMIMO cfg G‖ +
        txMidBound cfg G * 2 * normalizedChannelBound cfg G * max cfg.maxPower 0 by
        have := le_max_right cfg.maxPower 0; have := rxSimBound_nonneg cfg
        have := txMidBound_nonneg cfg G; have := normalizedChannelBound_nonneg cfg G; positivity)
    have h3 := mul_le_mul_of_nonneg_left hZ
      (show 0 ≤ max cfg.maxPower 0 * normalizedChannelBound cfg G * ‖normalizedHMIMO cfg G‖ by
        have := le_max_right cfg.maxPower 0; have := normalizedChannelBound_nonneg cfg G
        positivity)
    dsimp only [M₁, M₂, R]; linarith
  let C := 2 * txSimLipschitz cfg * txMidBound cfg G * ‖φ₁ - φ₂‖ +
    (Real.sqrt cfg.txAtoms * txSimBound cfg) * R
  have hC : 0 ≤ C := by
    have := txSimLipschitz_nonneg cfg; have := txMidBound_nonneg cfg G
    have := txSimBound_nonneg cfg; have hR0 : 0 ≤ R := (norm_nonneg _).trans hM_le; positivity
  have hlayer : ∀ l : Fin cfg.txLayers,
      ‖(gradTx cfg G Q₁ φ₁ ψ₁ - gradTx cfg G Q₂ φ₂ ψ₂) l‖ ≤ 2 * C := fun l ↦ by
    have heq : (gradTx cfg G Q₁ φ₁ ψ₁ - gradTx cfg G Q₂ φ₂ ψ₂) l =
        (2 : ℝ) • WithLp.toLp 2
          (Matrix.diag (txGradMat cfg G Q₁ φ₁ ψ₁ l - txGradMat cfg G Q₂ φ₂ ψ₂ l)ᴴ) := by
      ext m; simp [gradTx_apply, Complex.real_smul]; ring
    rw [heq, norm_smul, Real.norm_ofNat]
    refine mul_le_mul_of_nonneg_left ?_ zero_le_two
    calc ‖WithLp.toLp 2 (Matrix.diag (txGradMat cfg G Q₁ φ₁ ψ₁ l - txGradMat cfg G Q₂ φ₂ ψ₂ l)ᴴ)‖
        ≤ ‖(txGradMat cfg G Q₁ φ₁ ψ₁ l - txGradMat cfg G Q₂ φ₂ ψ₂ l)ᴴ‖ :=
          frobenius_norm_diag_le _
      _ = ‖txGradMat cfg G Q₁ φ₁ ψ₁ l - txGradMat cfg G Q₂ φ₂ ψ₂ l‖ :=
          Matrix.frobenius_norm_conjTranspose _
      _ ≤ C := by
          let P₁ := txPrefix cfg φ₁ l
          let P₂ := txPrefix cfg φ₂ l
          let S₁ := txSuffix cfg φ₁ l
          let S₂ := txSuffix cfg φ₂ l
          have hsplit : txGradMat cfg G Q₁ φ₁ ψ₁ l - txGradMat cfg G Q₂ φ₂ ψ₂ l =
              (P₁ - P₂) * M₁ * S₁ + P₂ * (M₁ - M₂) * S₁ + P₂ * M₂ * (S₁ - S₂) := by
            rw [txGradMat_def, txGradMat_def]
            simp only [M₁, M₂, txMidFactor, Matrix.mul_assoc, Matrix.sub_mul, Matrix.mul_sub]
            abel
          have ht1 : ‖(P₁ - P₂) * M₁ * S₁‖ ≤ txSimLipschitz cfg * txMidBound cfg G * ‖φ₁ - φ₂‖ := by
            calc ‖(P₁ - P₂) * M₁ * S₁‖
                ≤ ‖(P₁ - P₂) * M₁‖ * ‖S₁‖ := Matrix.frobenius_norm_mul _ _
              _ ≤ (‖P₁ - P₂‖ * ‖M₁‖) * ‖S₁‖ :=
                  mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg S₁)
              _ = (‖S₁‖ * ‖P₁ - P₂‖) * ‖M₁‖ := by ring
              _ ≤ (txSimLipschitz cfg * ‖φ₁ - φ₂‖) * txMidBound cfg G :=
                  mul_le_mul (norm_txSuffix_mul_norm_txPrefix_sub_le cfg hφ₁ hφ₂ l)
                    (norm_txMidFactor_le cfg G hQ₁ hφ₁ hψ₁) (norm_nonneg _)
                    (mul_nonneg (txSimLipschitz_nonneg cfg) (norm_nonneg _))
              _ = txSimLipschitz cfg * txMidBound cfg G * ‖φ₁ - φ₂‖ := by ring
          have ht2 : ‖P₂ * (M₁ - M₂) * S₁‖ ≤ (Real.sqrt cfg.txAtoms * txSimBound cfg) * R := by
            have hps : ‖S₁‖ * ‖P₂‖ ≤ Real.sqrt cfg.txAtoms * txSimBound cfg := by
              have hs := norm_txSuffixAbove_le cfg hφ₁ (Nat.succ_le_of_lt l.isLt)
              have hp := norm_txPrefixAux_le cfg hφ₂ l.isLt
              have h1 := mul_le_mul hs hp (norm_nonneg _) (by positivity)
              have hexp : cfg.txLayers - (l.val + 1) + l.val = cfg.txLayers - 1 := by omega
              calc ‖S₁‖ * ‖P₂‖
                  ≤ (Real.sqrt cfg.txAtoms *
                        ‖txInterDiffMat cfg‖ ^ (cfg.txLayers - (l.val + 1))) *
                      (‖txInputDiffMat cfg‖ * ‖txInterDiffMat cfg‖ ^ l.val) := h1
                _ = Real.sqrt cfg.txAtoms * ‖txInputDiffMat cfg‖ *
                      (‖txInterDiffMat cfg‖ ^ (cfg.txLayers - (l.val + 1)) *
                        ‖txInterDiffMat cfg‖ ^ l.val) := by ring
                _ = Real.sqrt cfg.txAtoms * txSimBound cfg := by
                    rw [← pow_add, hexp, txSimBound_def]; ring
            calc ‖P₂ * (M₁ - M₂) * S₁‖
                ≤ ‖P₂ * (M₁ - M₂)‖ * ‖S₁‖ := Matrix.frobenius_norm_mul _ _
              _ ≤ (‖P₂‖ * ‖M₁ - M₂‖) * ‖S₁‖ :=
                  mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg S₁)
              _ = (‖S₁‖ * ‖P₂‖) * ‖M₁ - M₂‖ := by ring
              _ ≤ (Real.sqrt cfg.txAtoms * txSimBound cfg) * R :=
                  mul_le_mul hps hM_le (norm_nonneg _)
                    (by have := txSimBound_nonneg cfg; positivity)
          have ht3 : ‖P₂ * M₂ * (S₁ - S₂)‖ ≤ txSimLipschitz cfg * txMidBound cfg G * ‖φ₁ - φ₂‖ := by
            calc ‖P₂ * M₂ * (S₁ - S₂)‖
                ≤ ‖P₂ * M₂‖ * ‖S₁ - S₂‖ := Matrix.frobenius_norm_mul _ _
              _ ≤ (‖P₂‖ * ‖M₂‖) * ‖S₁ - S₂‖ :=
                  mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _)
              _ = (‖S₁ - S₂‖ * ‖P₂‖) * ‖M₂‖ := by ring
              _ ≤ (txSimLipschitz cfg * ‖φ₁ - φ₂‖) * txMidBound cfg G :=
                  mul_le_mul (norm_txSuffix_sub_mul_norm_txPrefix_le cfg hφ₁ hφ₂ l)
                    (norm_txMidFactor_le cfg G hQ₂ hφ₂ hψ₂) (norm_nonneg _)
                    (mul_nonneg (txSimLipschitz_nonneg cfg) (norm_nonneg _))
              _ = txSimLipschitz cfg * txMidBound cfg G * ‖φ₁ - φ₂‖ := by ring
          rw [hsplit]
          calc ‖_ + _‖ ≤ _ + _ := norm_add_le _ _
            _ ≤ _ + _ + _ := add_le_add_left (norm_add_le _ _) _
            _ ≤ _ := by dsimp only [C]; linarith
  have hsum_sq : ‖gradTx cfg G Q₁ φ₁ ψ₁ - gradTx cfg G Q₂ φ₂ ψ₂‖ ≤
      Real.sqrt cfg.txLayers * (2 * C) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    calc ∑ l : Fin cfg.txLayers, ‖(gradTx cfg G Q₁ φ₁ ψ₁ - gradTx cfg G Q₂ φ₂ ψ₂) l‖ ^ 2
        ≤ ∑ _ : Fin cfg.txLayers, (2 * C) ^ 2 :=
          Finset.sum_le_sum fun l _ ↦ sq_le_sq.mpr
            (by rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)]; exact hlayer l)
      _ = cfg.txLayers * (2 * C) ^ 2 := by simp
  calc ‖gradTx cfg G Q₁ φ₁ ψ₁ - gradTx cfg G Q₂ φ₂ ψ₂‖
      ≤ Real.sqrt cfg.txLayers * (2 * C) := hsum_sq
    _ = gradTxLipQ cfg G * ‖Q₁ - Q₂‖ + gradTxLipTx cfg G * ‖φ₁ - φ₂‖ +
          gradTxLipRx cfg G * ‖ψ₁ - ψ₂‖ := by
        rw [gradTxLipQ, gradTxLipTx, gradTxLipRx]; dsimp only [C, R]; ring

private def rxMidFactor (cfg : SimConfig) (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ)
    (Q : CovSpace cfg) (φ : TxPhaseSpace cfg) (ψ : RxPhaseSpace cfg) :
    Matrix (Fin cfg.rxAtoms) (Fin cfg.rxAntennas) ℂ :=
  normalizedHMIMO cfg G * txSimMat cfg φ * Q.toMatrix * (normalizedChannel cfg G φ ψ)ᴴ *
    gramKernel cfg G Q φ ψ

/-- Uniform Frobenius norm bound on the interior factor `Gbar P Q Hᴴ K` of `rxGradMat`. -/
def rxMidBound (cfg : SimConfig) (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ) : ℝ :=
  ‖normalizedHMIMO cfg G‖ * txSimBound cfg * max cfg.maxPower 0 * normalizedChannelBound cfg G

private lemma rxMidBound_nonneg (cfg : SimConfig)
    (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ) : 0 ≤ rxMidBound cfg G := by
  rw [rxMidBound]
  have := txSimBound_nonneg cfg; have := le_max_right cfg.maxPower 0
  have := normalizedChannelBound_nonneg cfg G; positivity

private lemma norm_rxMidFactor_le (cfg : SimConfig)
    (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ) {Q : CovSpace cfg}
    (hQ : Q ∈ covFeasibleSet cfg) {φ : TxPhaseSpace cfg} (hφ : φ ∈ txPolydiskSet cfg)
    {ψ : RxPhaseSpace cfg} (hψ : ψ ∈ rxPolydiskSet cfg) :
    ‖rxMidFactor cfg G Q φ ψ‖ ≤ rxMidBound cfg G := by
  rw [rxMidFactor, rxMidBound]
  refine (norm_mul_gramKernel_le cfg G hQ.1 φ ψ _).trans ?_
  have hP := le_max_right cfg.maxPower 0
  have hT := txSimBound_nonneg cfg
  calc ‖normalizedHMIMO cfg G * txSimMat cfg φ * Q.toMatrix * (normalizedChannel cfg G φ ψ)ᴴ‖
      ≤ ‖normalizedHMIMO cfg G * txSimMat cfg φ * Q.toMatrix‖ *
          ‖(normalizedChannel cfg G φ ψ)ᴴ‖ := Matrix.frobenius_norm_mul _ _
    _ ≤ (‖normalizedHMIMO cfg G * txSimMat cfg φ‖ * ‖Q.toMatrix‖) *
          ‖normalizedChannel cfg G φ ψ‖ := by
        rw [Matrix.frobenius_norm_conjTranspose]
        exact mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _)
    _ ≤ ((‖normalizedHMIMO cfg G‖ * ‖txSimMat cfg φ‖) * ‖Q.toMatrix‖) *
          ‖normalizedChannel cfg G φ ψ‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _))
          (norm_nonneg _)
    _ ≤ ((‖normalizedHMIMO cfg G‖ * txSimBound cfg) * max cfg.maxPower 0) *
          normalizedChannelBound cfg G :=
        mul_le_mul
          (mul_le_mul (mul_le_mul_of_nonneg_left (norm_txSimMat_le cfg hφ) (norm_nonneg _))
            (norm_cov_toMatrix_le hQ) (norm_nonneg _) (by positivity))
          (norm_normalizedChannel_le cfg G hφ hψ) (norm_nonneg _)
          (mul_nonneg (mul_nonneg (norm_nonneg _) hT) hP)

private lemma norm_rxMidFactor_sub_le (cfg : SimConfig)
    (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ) {Q₁ Q₂ : CovSpace cfg}
    (hQ₁ : Q₁ ∈ covFeasibleSet cfg) (hQ₂ : Q₂ ∈ covFeasibleSet cfg) {φ₁ φ₂ : TxPhaseSpace cfg}
    (hφ₁ : φ₁ ∈ txPolydiskSet cfg) (hφ₂ : φ₂ ∈ txPolydiskSet cfg) {ψ₁ ψ₂ : RxPhaseSpace cfg}
    (hψ₁ : ψ₁ ∈ rxPolydiskSet cfg) (hψ₂ : ψ₂ ∈ rxPolydiskSet cfg) :
    ‖rxMidFactor cfg G Q₁ φ₁ ψ₁ - rxMidFactor cfg G Q₂ φ₂ ψ₂‖ ≤
      (‖normalizedHMIMO cfg G‖ * txSimBound cfg * normalizedChannelBound cfg G) * ‖Q₁ - Q₂‖ +
        (‖normalizedHMIMO cfg G‖ * max cfg.maxPower 0 * normalizedChannelBound cfg G) *
          ‖txSimMat cfg φ₁ - txSimMat cfg φ₂‖ +
        (‖normalizedHMIMO cfg G‖ * txSimBound cfg * max cfg.maxPower 0) *
          ‖normalizedChannel cfg G φ₁ ψ₁ - normalizedChannel cfg G φ₂ ψ₂‖ +
        rxMidBound cfg G *
          ‖gramKernel cfg G Q₁ φ₁ ψ₁ - gramKernel cfg G Q₂ φ₂ ψ₂‖ := by
  let Gbar := normalizedHMIMO cfg G
  let P₁ := txSimMat cfg φ₁
  let P₂ := txSimMat cfg φ₂
  let H₁ := normalizedChannel cfg G φ₁ ψ₁
  let H₂ := normalizedChannel cfg G φ₂ ψ₂
  let K₁ := gramKernel cfg G Q₁ φ₁ ψ₁
  let K₂ := gramKernel cfg G Q₂ φ₂ ψ₂
  let bP := txSimBound cfg
  let bQ := max cfg.maxPower 0
  let bH := normalizedChannelBound cfg G
  have hbP : 0 ≤ bP := txSimBound_nonneg cfg
  have hbQ : 0 ≤ bQ := le_max_right _ _
  have hbH : 0 ≤ bH := normalizedChannelBound_nonneg cfg G
  have hsplit : rxMidFactor cfg G Q₁ φ₁ ψ₁ - rxMidFactor cfg G Q₂ φ₂ ψ₂ =
      Gbar * (P₁ - P₂) * Q₁.toMatrix * H₁ᴴ * K₁ +
        Gbar * P₂ * (Q₁.toMatrix - Q₂.toMatrix) * H₁ᴴ * K₁ +
        Gbar * P₂ * Q₂.toMatrix * (H₁ - H₂)ᴴ * K₁ +
        Gbar * P₂ * Q₂.toMatrix * H₂ᴴ * (K₁ - K₂) := by
    rw [rxMidFactor, rxMidFactor]
    simp only [Gbar, P₁, P₂, H₁, H₂, K₁, K₂, Matrix.conjTranspose_sub, Matrix.sub_mul,
      Matrix.mul_sub]
    abel
  have ht1 : ‖Gbar * (P₁ - P₂) * Q₁.toMatrix * H₁ᴴ * K₁‖ ≤
      (‖Gbar‖ * bQ * bH) * ‖P₁ - P₂‖ := by
    refine (norm_mul_gramKernel_le cfg G hQ₁.1 φ₁ ψ₁ _).trans ?_
    calc ‖Gbar * (P₁ - P₂) * Q₁.toMatrix * H₁ᴴ‖
        ≤ ‖Gbar * (P₁ - P₂) * Q₁.toMatrix‖ * ‖H₁ᴴ‖ := Matrix.frobenius_norm_mul _ _
      _ ≤ (‖Gbar * (P₁ - P₂)‖ * ‖Q₁.toMatrix‖) * ‖H₁‖ := by
          rw [Matrix.frobenius_norm_conjTranspose]
          exact mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _)
      _ ≤ ((‖Gbar‖ * ‖P₁ - P₂‖) * ‖Q₁.toMatrix‖) * ‖H₁‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _))
            (norm_nonneg _)
      _ ≤ ((‖Gbar‖ * ‖P₁ - P₂‖) * bQ) * bH :=
          mul_le_mul (mul_le_mul_of_nonneg_left (norm_cov_toMatrix_le hQ₁) (by positivity))
            (norm_normalizedChannel_le cfg G hφ₁ hψ₁) (norm_nonneg _) (by positivity)
      _ = (‖Gbar‖ * bQ * bH) * ‖P₁ - P₂‖ := by ring
  have ht2 : ‖Gbar * P₂ * (Q₁.toMatrix - Q₂.toMatrix) * H₁ᴴ * K₁‖ ≤
      (‖Gbar‖ * bP * bH) * ‖Q₁ - Q₂‖ := by
    refine (norm_mul_gramKernel_le cfg G hQ₁.1 φ₁ ψ₁ _).trans ?_
    have hq : ‖Q₁.toMatrix - Q₂.toMatrix‖ = ‖Q₁ - Q₂‖ := rfl
    calc ‖Gbar * P₂ * (Q₁.toMatrix - Q₂.toMatrix) * H₁ᴴ‖
        ≤ ‖Gbar * P₂ * (Q₁.toMatrix - Q₂.toMatrix)‖ * ‖H₁ᴴ‖ := Matrix.frobenius_norm_mul _ _
      _ ≤ (‖Gbar * P₂‖ * ‖Q₁.toMatrix - Q₂.toMatrix‖) * ‖H₁‖ := by
          rw [Matrix.frobenius_norm_conjTranspose]
          exact mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _)
      _ ≤ ((‖Gbar‖ * ‖P₂‖) * ‖Q₁.toMatrix - Q₂.toMatrix‖) * ‖H₁‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _))
            (norm_nonneg _)
      _ ≤ ((‖Gbar‖ * bP) * ‖Q₁ - Q₂‖) * bH := by
          rw [hq]
          exact mul_le_mul
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (norm_txSimMat_le cfg hφ₂)
              (norm_nonneg _)) (norm_nonneg _))
            (norm_normalizedChannel_le cfg G hφ₁ hψ₁) (norm_nonneg _) (by positivity)
      _ = (‖Gbar‖ * bP * bH) * ‖Q₁ - Q₂‖ := by ring
  have ht3 : ‖Gbar * P₂ * Q₂.toMatrix * (H₁ - H₂)ᴴ * K₁‖ ≤
      (‖Gbar‖ * bP * bQ) * ‖H₁ - H₂‖ := by
    refine (norm_mul_gramKernel_le cfg G hQ₁.1 φ₁ ψ₁ _).trans ?_
    calc ‖Gbar * P₂ * Q₂.toMatrix * (H₁ - H₂)ᴴ‖
        ≤ ‖Gbar * P₂ * Q₂.toMatrix‖ * ‖(H₁ - H₂)ᴴ‖ := Matrix.frobenius_norm_mul _ _
      _ ≤ (‖Gbar * P₂‖ * ‖Q₂.toMatrix‖) * ‖H₁ - H₂‖ := by
          rw [Matrix.frobenius_norm_conjTranspose]
          exact mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _)
      _ ≤ ((‖Gbar‖ * ‖P₂‖) * ‖Q₂.toMatrix‖) * ‖H₁ - H₂‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _))
            (norm_nonneg _)
      _ ≤ ((‖Gbar‖ * bP) * bQ) * ‖H₁ - H₂‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (mul_le_mul_of_nonneg_left (norm_txSimMat_le cfg hφ₂) (norm_nonneg _))
              (norm_cov_toMatrix_le hQ₂) (norm_nonneg _) (by positivity))
            (norm_nonneg _)
      _ = (‖Gbar‖ * bP * bQ) * ‖H₁ - H₂‖ := by ring
  have ht4 : ‖Gbar * P₂ * Q₂.toMatrix * H₂ᴴ * (K₁ - K₂)‖ ≤
      rxMidBound cfg G * ‖K₁ - K₂‖ := by
    calc ‖Gbar * P₂ * Q₂.toMatrix * H₂ᴴ * (K₁ - K₂)‖
        ≤ ‖Gbar * P₂ * Q₂.toMatrix * H₂ᴴ‖ * ‖K₁ - K₂‖ := Matrix.frobenius_norm_mul _ _
      _ ≤ (‖Gbar * P₂ * Q₂.toMatrix‖ * ‖H₂‖) * ‖K₁ - K₂‖ := by
          rw [← Matrix.frobenius_norm_conjTranspose H₂]
          exact mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _)
      _ ≤ ((‖Gbar * P₂‖ * ‖Q₂.toMatrix‖) * ‖H₂‖) * ‖K₁ - K₂‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _))
            (norm_nonneg _)
      _ ≤ (((‖Gbar‖ * ‖P₂‖) * ‖Q₂.toMatrix‖) * ‖H₂‖) * ‖K₁ - K₂‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _))
              (norm_nonneg _))
            (norm_nonneg _)
      _ ≤ (((‖Gbar‖ * bP) * bQ) * bH) * ‖K₁ - K₂‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul
              (mul_le_mul (mul_le_mul_of_nonneg_left (norm_txSimMat_le cfg hφ₂) (norm_nonneg _))
                (norm_cov_toMatrix_le hQ₂) (norm_nonneg _) (by positivity))
              (norm_normalizedChannel_le cfg G hφ₂ hψ₂) (norm_nonneg _) (by positivity))
            (norm_nonneg _)
      _ = rxMidBound cfg G * ‖K₁ - K₂‖ := by rw [rxMidBound]
  rw [hsplit]
  calc ‖_ + _‖ ≤ _ + _ := norm_add_le _ _
    _ ≤ _ + _ + _ := add_le_add_left (norm_add_le _ _) _
    _ ≤ _ + _ + _ + _ := add_le_add_left (add_le_add_left (norm_add_le _ _) _) _
    _ ≤ _ := by linarith

/-- Lipschitz constant of `gradRx` with respect to `Q` on `simFeasibleSet cfg`. -/
def gradRxLipQ (cfg : SimConfig) (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ) : ℝ :=
  2 * Real.sqrt cfg.rxLayers * (Real.sqrt cfg.rxAtoms * rxSimBound cfg) *
    (‖normalizedHMIMO cfg G‖ * txSimBound cfg * normalizedChannelBound cfg G +
      rxMidBound cfg G * normalizedChannelBound cfg G ^ 2)

/-- Lipschitz constant of `gradRx` with respect to `φ` on `simFeasibleSet cfg`. -/
def gradRxLipTx (cfg : SimConfig) (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ) : ℝ :=
  2 * Real.sqrt cfg.rxLayers * (Real.sqrt cfg.rxAtoms * rxSimBound cfg) *
    (‖normalizedHMIMO cfg G‖ * max cfg.maxPower 0 * normalizedChannelBound cfg G *
        txSimLipschitz cfg +
      (‖normalizedHMIMO cfg G‖ * txSimBound cfg * max cfg.maxPower 0 +
          rxMidBound cfg G * 2 * normalizedChannelBound cfg G * max cfg.maxPower 0) *
        (rxSimBound cfg * ‖normalizedHMIMO cfg G‖ * txSimLipschitz cfg))

/-- Lipschitz constant of `gradRx` with respect to `ψ` on `simFeasibleSet cfg`. -/
def gradRxLipRx (cfg : SimConfig) (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ) : ℝ :=
  2 * Real.sqrt cfg.rxLayers *
    (2 * rxSimLipschitz cfg * rxMidBound cfg G +
      (Real.sqrt cfg.rxAtoms * rxSimBound cfg) *
        (‖normalizedHMIMO cfg G‖ * txSimBound cfg * max cfg.maxPower 0 +
          rxMidBound cfg G * 2 * normalizedChannelBound cfg G * max cfg.maxPower 0) *
        (rxSimLipschitz cfg * ‖normalizedHMIMO cfg G‖ * txSimBound cfg))

private lemma gradRxLipQ_nonneg (cfg : SimConfig)
    (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ) : 0 ≤ gradRxLipQ cfg G := by
  rw [gradRxLipQ]
  have := rxSimBound_nonneg cfg; have := txSimBound_nonneg cfg
  have := normalizedChannelBound_nonneg cfg G; have := rxMidBound_nonneg cfg G; positivity

private lemma gradRxLipTx_nonneg (cfg : SimConfig)
    (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ) : 0 ≤ gradRxLipTx cfg G := by
  rw [gradRxLipTx]
  have := rxSimBound_nonneg cfg; have := txSimBound_nonneg cfg
  have := normalizedChannelBound_nonneg cfg G; have := txSimLipschitz_nonneg cfg
  have := rxMidBound_nonneg cfg G; have := le_max_right cfg.maxPower 0; positivity

private lemma gradRxLipRx_nonneg (cfg : SimConfig)
    (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ) : 0 ≤ gradRxLipRx cfg G := by
  rw [gradRxLipRx]
  have := rxSimLipschitz_nonneg cfg; have := rxMidBound_nonneg cfg G
  have := rxSimBound_nonneg cfg; have := txSimBound_nonneg cfg
  have := normalizedChannelBound_nonneg cfg G; have := le_max_right cfg.maxPower 0; positivity

/-- **Repaired Proposition 1 (receive phase gradient)**: uniform Lipschitz bound for `gradRx`
across `(Q, φ, ψ) ∈ simFeasibleSet cfg`. -/
theorem norm_gradRx_sub_le (cfg : SimConfig) (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ)
    {Q₁ Q₂ : CovSpace cfg} (hQ₁ : Q₁ ∈ covFeasibleSet cfg) (hQ₂ : Q₂ ∈ covFeasibleSet cfg)
    {φ₁ φ₂ : TxPhaseSpace cfg} (hφ₁ : φ₁ ∈ txPolydiskSet cfg) (hφ₂ : φ₂ ∈ txPolydiskSet cfg)
    {ψ₁ ψ₂ : RxPhaseSpace cfg} (hψ₁ : ψ₁ ∈ rxPolydiskSet cfg) (hψ₂ : ψ₂ ∈ rxPolydiskSet cfg) :
    ‖gradRx cfg G Q₁ φ₁ ψ₁ - gradRx cfg G Q₂ φ₂ ψ₂‖ ≤
      gradRxLipQ cfg G * ‖Q₁ - Q₂‖ + gradRxLipTx cfg G * ‖φ₁ - φ₂‖ +
        gradRxLipRx cfg G * ‖ψ₁ - ψ₂‖ := by
  let M₁ := rxMidFactor cfg G Q₁ φ₁ ψ₁
  let M₂ := rxMidFactor cfg G Q₂ φ₂ ψ₂
  have hM := norm_rxMidFactor_sub_le cfg G hQ₁ hQ₂ hφ₁ hφ₂ hψ₁ hψ₂
  have hP := norm_txSimMat_sub_le cfg hφ₁ hφ₂
  have hH := norm_normalizedChannel_sub_le cfg G hφ₁ hφ₂ hψ₁ hψ₂
  have hK := norm_gramKernel_sub_le cfg G hQ₁ hQ₂ hφ₁ hφ₂ hψ₁ hψ₂
  let R :=
    (‖normalizedHMIMO cfg G‖ * txSimBound cfg * normalizedChannelBound cfg G +
        rxMidBound cfg G * normalizedChannelBound cfg G ^ 2) * ‖Q₁ - Q₂‖ +
      (‖normalizedHMIMO cfg G‖ * max cfg.maxPower 0 * normalizedChannelBound cfg G *
          txSimLipschitz cfg +
        (‖normalizedHMIMO cfg G‖ * txSimBound cfg * max cfg.maxPower 0 +
            rxMidBound cfg G * 2 * normalizedChannelBound cfg G * max cfg.maxPower 0) *
          (rxSimBound cfg * ‖normalizedHMIMO cfg G‖ * txSimLipschitz cfg)) * ‖φ₁ - φ₂‖ +
      ((‖normalizedHMIMO cfg G‖ * txSimBound cfg * max cfg.maxPower 0 +
          rxMidBound cfg G * 2 * normalizedChannelBound cfg G * max cfg.maxPower 0) *
        (rxSimLipschitz cfg * ‖normalizedHMIMO cfg G‖ * txSimBound cfg)) * ‖ψ₁ - ψ₂‖
  have hM_le : ‖M₁ - M₂‖ ≤ R := by
    have h1 := mul_le_mul_of_nonneg_left hP
      (show 0 ≤ ‖normalizedHMIMO cfg G‖ * max cfg.maxPower 0 * normalizedChannelBound cfg G by
        have := le_max_right cfg.maxPower 0; have := normalizedChannelBound_nonneg cfg G
        positivity)
    have h2 := mul_le_mul_of_nonneg_left hH
      (show 0 ≤ ‖normalizedHMIMO cfg G‖ * txSimBound cfg * max cfg.maxPower 0 +
        rxMidBound cfg G * 2 * normalizedChannelBound cfg G * max cfg.maxPower 0 by
        have := txSimBound_nonneg cfg; have := le_max_right cfg.maxPower 0
        have := rxMidBound_nonneg cfg G; have := normalizedChannelBound_nonneg cfg G; positivity)
    have h3 := mul_le_mul_of_nonneg_left hK (rxMidBound_nonneg cfg G)
    dsimp only [M₁, M₂, R]; linarith
  let C := 2 * rxSimLipschitz cfg * rxMidBound cfg G * ‖ψ₁ - ψ₂‖ +
    (Real.sqrt cfg.rxAtoms * rxSimBound cfg) * R
  have hC : 0 ≤ C := by
    have := rxSimLipschitz_nonneg cfg; have := rxMidBound_nonneg cfg G
    have := rxSimBound_nonneg cfg; have hR0 : 0 ≤ R := (norm_nonneg _).trans hM_le; positivity
  have hlayer : ∀ k : Fin cfg.rxLayers,
      ‖(gradRx cfg G Q₁ φ₁ ψ₁ - gradRx cfg G Q₂ φ₂ ψ₂) k‖ ≤ 2 * C := fun k ↦ by
    have heq : (gradRx cfg G Q₁ φ₁ ψ₁ - gradRx cfg G Q₂ φ₂ ψ₂) k =
        (2 : ℝ) • WithLp.toLp 2
          (Matrix.diag (rxGradMat cfg G Q₁ φ₁ ψ₁ k - rxGradMat cfg G Q₂ φ₂ ψ₂ k)ᴴ) := by
      ext n; simp [gradRx_apply, Complex.real_smul]; ring
    rw [heq, norm_smul, Real.norm_ofNat]
    refine mul_le_mul_of_nonneg_left ?_ zero_le_two
    calc ‖WithLp.toLp 2 (Matrix.diag (rxGradMat cfg G Q₁ φ₁ ψ₁ k - rxGradMat cfg G Q₂ φ₂ ψ₂ k)ᴴ)‖
        ≤ ‖(rxGradMat cfg G Q₁ φ₁ ψ₁ k - rxGradMat cfg G Q₂ φ₂ ψ₂ k)ᴴ‖ :=
          frobenius_norm_diag_le _
      _ = ‖rxGradMat cfg G Q₁ φ₁ ψ₁ k - rxGradMat cfg G Q₂ φ₂ ψ₂ k‖ :=
          Matrix.frobenius_norm_conjTranspose _
      _ ≤ C := by
          let S₁ := rxSuffix cfg ψ₁ k
          let S₂ := rxSuffix cfg ψ₂ k
          let P₁ := rxPrefix cfg ψ₁ k
          let P₂ := rxPrefix cfg ψ₂ k
          have hsplit : rxGradMat cfg G Q₁ φ₁ ψ₁ k - rxGradMat cfg G Q₂ φ₂ ψ₂ k =
              (S₁ - S₂) * M₁ * P₁ + S₂ * (M₁ - M₂) * P₁ + S₂ * M₂ * (P₁ - P₂) := by
            rw [rxGradMat_def, rxGradMat_def]
            simp only [M₁, M₂, rxMidFactor, Matrix.mul_assoc, Matrix.sub_mul, Matrix.mul_sub]
            abel
          have ht1 : ‖(S₁ - S₂) * M₁ * P₁‖ ≤ rxSimLipschitz cfg * rxMidBound cfg G * ‖ψ₁ - ψ₂‖ := by
            calc ‖(S₁ - S₂) * M₁ * P₁‖
                ≤ ‖(S₁ - S₂) * M₁‖ * ‖P₁‖ := Matrix.frobenius_norm_mul _ _
              _ ≤ (‖S₁ - S₂‖ * ‖M₁‖) * ‖P₁‖ :=
                  mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg P₁)
              _ = (‖P₁‖ * ‖S₁ - S₂‖) * ‖M₁‖ := by ring
              _ ≤ (rxSimLipschitz cfg * ‖ψ₁ - ψ₂‖) * rxMidBound cfg G :=
                  mul_le_mul (norm_rxPrefix_mul_norm_rxSuffix_sub_le cfg hψ₁ hψ₂ k)
                    (norm_rxMidFactor_le cfg G hQ₁ hφ₁ hψ₁) (norm_nonneg _)
                    (mul_nonneg (rxSimLipschitz_nonneg cfg) (norm_nonneg _))
              _ = rxSimLipschitz cfg * rxMidBound cfg G * ‖ψ₁ - ψ₂‖ := by ring
          have ht2 : ‖S₂ * (M₁ - M₂) * P₁‖ ≤ (Real.sqrt cfg.rxAtoms * rxSimBound cfg) * R := by
            have hps : ‖P₁‖ * ‖S₂‖ ≤ Real.sqrt cfg.rxAtoms * rxSimBound cfg := by
              have hp := norm_rxPrefixAux_le cfg hψ₁ k.isLt
              have hs := norm_rxSuffixAbove_le cfg hψ₂ (Nat.succ_le_of_lt k.isLt)
              have h1 := mul_le_mul hp hs (norm_nonneg _) (by positivity)
              have hexp : k.val + (cfg.rxLayers - (k.val + 1)) = cfg.rxLayers - 1 := by omega
              calc ‖P₁‖ * ‖S₂‖
                  ≤ (‖rxOutputDiffMat cfg‖ * ‖rxInterDiffMat cfg‖ ^ k.val) *
                      (Real.sqrt cfg.rxAtoms *
                        ‖rxInterDiffMat cfg‖ ^ (cfg.rxLayers - (k.val + 1))) := h1
                _ = Real.sqrt cfg.rxAtoms * ‖rxOutputDiffMat cfg‖ *
                      (‖rxInterDiffMat cfg‖ ^ k.val *
                        ‖rxInterDiffMat cfg‖ ^ (cfg.rxLayers - (k.val + 1))) := by ring
                _ = Real.sqrt cfg.rxAtoms * rxSimBound cfg := by
                    rw [← pow_add, hexp, rxSimBound_def]; ring
            calc ‖S₂ * (M₁ - M₂) * P₁‖
                ≤ ‖S₂ * (M₁ - M₂)‖ * ‖P₁‖ := Matrix.frobenius_norm_mul _ _
              _ ≤ (‖S₂‖ * ‖M₁ - M₂‖) * ‖P₁‖ :=
                  mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg P₁)
              _ = (‖P₁‖ * ‖S₂‖) * ‖M₁ - M₂‖ := by ring
              _ ≤ (Real.sqrt cfg.rxAtoms * rxSimBound cfg) * R :=
                  mul_le_mul hps hM_le (norm_nonneg _)
                    (by have := rxSimBound_nonneg cfg; positivity)
          have ht3 : ‖S₂ * M₂ * (P₁ - P₂)‖ ≤ rxSimLipschitz cfg * rxMidBound cfg G * ‖ψ₁ - ψ₂‖ := by
            calc ‖S₂ * M₂ * (P₁ - P₂)‖
                ≤ ‖S₂ * M₂‖ * ‖P₁ - P₂‖ := Matrix.frobenius_norm_mul _ _
              _ ≤ (‖S₂‖ * ‖M₂‖) * ‖P₁ - P₂‖ :=
                  mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _)
              _ = (‖P₁ - P₂‖ * ‖S₂‖) * ‖M₂‖ := by ring
              _ ≤ (rxSimLipschitz cfg * ‖ψ₁ - ψ₂‖) * rxMidBound cfg G :=
                  mul_le_mul (norm_rxPrefix_sub_mul_norm_rxSuffix_le cfg hψ₁ hψ₂ k)
                    (norm_rxMidFactor_le cfg G hQ₂ hφ₂ hψ₂) (norm_nonneg _)
                    (mul_nonneg (rxSimLipschitz_nonneg cfg) (norm_nonneg _))
              _ = rxSimLipschitz cfg * rxMidBound cfg G * ‖ψ₁ - ψ₂‖ := by ring
          rw [hsplit]
          calc ‖_ + _‖ ≤ _ + _ := norm_add_le _ _
            _ ≤ _ + _ + _ := add_le_add_left (norm_add_le _ _) _
            _ ≤ _ := by dsimp only [C]; linarith
  have hsum_sq : ‖gradRx cfg G Q₁ φ₁ ψ₁ - gradRx cfg G Q₂ φ₂ ψ₂‖ ≤
      Real.sqrt cfg.rxLayers * (2 * C) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    calc ∑ k : Fin cfg.rxLayers, ‖(gradRx cfg G Q₁ φ₁ ψ₁ - gradRx cfg G Q₂ φ₂ ψ₂) k‖ ^ 2
        ≤ ∑ _ : Fin cfg.rxLayers, (2 * C) ^ 2 :=
          Finset.sum_le_sum fun k _ ↦ sq_le_sq.mpr
            (by rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)]; exact hlayer k)
      _ = cfg.rxLayers * (2 * C) ^ 2 := by simp
  calc ‖gradRx cfg G Q₁ φ₁ ψ₁ - gradRx cfg G Q₂ φ₂ ψ₂‖
      ≤ Real.sqrt cfg.rxLayers * (2 * C) := hsum_sq
    _ = gradRxLipQ cfg G * ‖Q₁ - Q₂‖ + gradRxLipTx cfg G * ‖φ₁ - φ₂‖ +
          gradRxLipRx cfg G * ‖ψ₁ - ψ₂‖ := by
        rw [gradRxLipQ, gradRxLipTx, gradRxLipRx]; dsimp only [C, R]; ring

end PhaseGradientLipschitz

/-! ### 2. Repaired Theorem 1: Global Uniform Smoothness Parameter -/
section GlobalSmoothness

private lemma three_term_cs_sq {a b c u v w : ℝ} :
    (a * u + b * v + c * w) ^ 2 ≤ (a ^ 2 + b ^ 2 + c ^ 2) * (u ^ 2 + v ^ 2 + w ^ 2) := by
  have h1 : 0 ≤ (a * v - b * u) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ (a * w - c * u) ^ 2 := sq_nonneg _
  have h3 : 0 ≤ (b * w - c * v) ^ 2 := sq_nonneg _
  nlinarith

/-- Uniform global smoothness constant `Λ` of `objFnState cfg G` over `simFeasibleSet cfg`,
depending only on the fixed system parameters `cfg` and channel matrix `G`. -/
def smoothnessConst (cfg : SimConfig) (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ) : ℝ :=
  Real.sqrt
    ((covGradLipQ cfg G ^ 2 + covGradLipTx cfg G ^ 2 + covGradLipRx cfg G ^ 2) +
      (gradTxLipQ cfg G ^ 2 + gradTxLipTx cfg G ^ 2 + gradTxLipRx cfg G ^ 2) +
      (gradRxLipQ cfg G ^ 2 + gradRxLipTx cfg G ^ 2 + gradRxLipRx cfg G ^ 2))

/-- Definitional unfolding of `smoothnessConst`. -/
theorem smoothnessConst_def (cfg : SimConfig)
    (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ) :
    smoothnessConst cfg G =
      Real.sqrt
        ((covGradLipQ cfg G ^ 2 + covGradLipTx cfg G ^ 2 + covGradLipRx cfg G ^ 2) +
          (gradTxLipQ cfg G ^ 2 + gradTxLipTx cfg G ^ 2 + gradTxLipRx cfg G ^ 2) +
          (gradRxLipQ cfg G ^ 2 + gradRxLipTx cfg G ^ 2 + gradRxLipRx cfg G ^ 2)) := by
  rw [smoothnessConst]

/-- Nonnegativity of `smoothnessConst`. -/
theorem smoothnessConst_nonneg (cfg : SimConfig)
    (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ) : 0 ≤ smoothnessConst cfg G :=
  Real.sqrt_nonneg _

/-- **Repaired Theorem 1 (polydisk domain)**: `objFnState cfg G` has
`smoothnessConst cfg G`-Lipschitz continuous gradient `gradState cfg G` over the convex polydisk
relaxation `polydiskFeasibleSet cfg`. -/
theorem isSmoothOn_objFnState_polydisk (cfg : SimConfig)
    (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ) :
    Optimization.IsSmoothOn (polydiskFeasibleSet cfg) (smoothnessConst cfg G)
      (objFnState cfg G) (gradState cfg G) := by
  refine ⟨smoothnessConst_nonneg cfg G,
    fun x hx ↦ hasFDerivAt_objFnState cfg G (mem_polydiskFeasibleSet_iff.mp hx).1.1,
    fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩
  obtain ⟨hQ₁, hφ₁, hψ₁⟩ := mem_polydiskFeasibleSet_iff.mp hx₁
  obtain ⟨hQ₂, hφ₂, hψ₂⟩ := mem_polydiskFeasibleSet_iff.mp hx₂
  refine le_of_sq_le_sq ?_ (mul_nonneg (smoothnessConst_nonneg cfg G) (norm_nonneg _))
  rw [Optimization.blockState_norm_sq_eq, mul_pow, smoothnessConst_def,
    Real.sq_sqrt (by positivity), Optimization.blockState_norm_sq_eq]
  simp only [Optimization.block₁_sub, Optimization.block₂_sub, Optimization.block₃_sub,
    block₁_gradState, block₂_gradState, block₃_gradState]
  have h1 := norm_covGrad_sub_le cfg G hQ₁ hQ₂ hφ₁ hφ₂ hψ₁ hψ₂
  have h2 := norm_gradTx_sub_le cfg G hQ₁ hQ₂ hφ₁ hφ₂ hψ₁ hψ₂
  have h3 := norm_gradRx_sub_le cfg G hQ₁ hQ₂ hφ₁ hφ₂ hψ₁ hψ₂
  linarith [(pow_le_pow_left₀ (norm_nonneg _) h1 2).trans three_term_cs_sq,
    (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans three_term_cs_sq,
    (pow_le_pow_left₀ (norm_nonneg _) h3 2).trans three_term_cs_sq]

/-- **Repaired Theorem 1**: `objFnState cfg G` has `smoothnessConst cfg G`-Lipschitz continuous
gradient `gradState cfg G` over `simFeasibleSet cfg`. -/
theorem isSmoothOn_objFnState (cfg : SimConfig)
    (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ) :
    Optimization.IsSmoothOn (simFeasibleSet cfg) (smoothnessConst cfg G)
      (objFnState cfg G) (gradState cfg G) :=
  (isSmoothOn_objFnState_polydisk cfg G).subset
    (simFeasibleSet_subset_polydiskFeasibleSet cfg)

/-- Base-2 achievable rate `achievableRateState cfg G` has
`(Real.log 2)⁻¹ * smoothnessConst cfg G`-Lipschitz gradient over `simFeasibleSet cfg`. -/
theorem isSmoothOn_achievableRateState (cfg : SimConfig)
    (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ) :
    Optimization.IsSmoothOn (simFeasibleSet cfg)
      ((Real.log 2)⁻¹ * smoothnessConst cfg G)
      (achievableRateState cfg G) ((Real.log 2)⁻¹ • gradState cfg G) := by
  have hlog : 0 ≤ (Real.log 2)⁻¹ := inv_nonneg.mpr (Real.log_pos one_lt_two).le
  have hbase := isSmoothOn_objFnState cfg G
  refine ⟨mul_nonneg hlog (smoothnessConst_nonneg cfg G),
    fun x hx ↦ hasFDerivAt_achievableRateState cfg G hx.1.1,
    fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩
  rw [Pi.smul_apply, Pi.smul_apply, ← smul_sub, norm_smul, Real.norm_of_nonneg hlog, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hbase.lipschitz hx₁ hx₂) hlog

end GlobalSmoothness

/-! ### 3. Errata 2 and 3 Disproofs for Proposition 1 and Theorem 1 -/
section SmoothnessErrata

/-- Literal right-hand side of Proposition 1 in `arXiv:2402.16415v1`, which omits
`‖Q¹ - Q²‖` and depends only on `‖P¹ - P²‖` and `‖Z¹ - Z²‖`. -/
def paperProp1CovGradRhs (cfg : SimConfig) (b c d f : ℝ)
    (φ₁ φ₂ : TxPhaseSpace cfg) (ψ₁ ψ₂ : RxPhaseSpace cfg) : ℝ :=
  b * f * ((2 * b * d ^ 2 / c ^ 2) * ‖txSimMat cfg φ₁ - txSimMat cfg φ₂‖ +
    (2 * b * f * d / c) * ‖rxSimMat cfg ψ₁ - rxSimMat cfg ψ₂‖)

/-- **Erratum 2 counterexample**: on `unitSimConfig`, when `φ₁ = φ₂` and `ψ₁ = ψ₂` while `Q₁ = 0`
and `Q₂ = I`, the right-hand side of Proposition 1 vanishes identically (`0`), whereas
`‖covGrad unitSimConfig G₁ Q₁ φ₁ ψ₁ - covGrad unitSimConfig G₁ Q₂ φ₂ ψ₂‖ > 0`. -/
theorem erratum_prop1_covGrad_rhs_counterexample (b c d f : ℝ) :
    let G₁ : Matrix (Fin unitSimConfig.rxAtoms) (Fin unitSimConfig.txAtoms) ℂ :=
      Matrix.of fun _ _ ↦ 1
    let Q₁ : CovSpace unitSimConfig := 0
    let Q₂ : CovSpace unitSimConfig := Matrix.HermFrobenius.ofIsHermitian 1 Matrix.isHermitian_one
    let φ₁ : TxPhaseSpace unitSimConfig := WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 fun _ ↦ (1 : ℂ)
    let ψ₁ : RxPhaseSpace unitSimConfig := WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 fun _ ↦ (1 : ℂ)
    Q₁ ∈ covFeasibleSet unitSimConfig ∧ Q₂ ∈ covFeasibleSet unitSimConfig ∧
    φ₁ ∈ txPhaseSet unitSimConfig ∧ ψ₁ ∈ rxPhaseSet unitSimConfig ∧
    paperProp1CovGradRhs unitSimConfig b c d f φ₁ φ₁ ψ₁ ψ₁ = 0 ∧
    0 < ‖covGrad unitSimConfig G₁ Q₁ φ₁ ψ₁ - covGrad unitSimConfig G₁ Q₂ φ₁ ψ₁‖ := by
  intro G₁ Q₁ Q₂ φ₁ ψ₁
  have hrx1 : unitSimConfig.rxAntennas = 1 := rfl
  have htx1 : unitSimConfig.txAntennas = 1 := rfl
  have hQ₁ : Q₁ ∈ covFeasibleSet unitSimConfig :=
    Optimization.zero_mem_hermTraceBallCone (by change (0 : ℝ) ≤ 1; norm_num)
  have hQ₂ : Q₂ ∈ covFeasibleSet unitSimConfig := by
    rw [mem_covFeasibleSet_iff, Matrix.HermFrobenius.toMatrix_ofIsHermitian]
    exact ⟨Matrix.PosSemidef.one, by
      have hP : unitSimConfig.maxPower = 1 := rfl
      simp [Matrix.trace_one, htx1, hP]⟩
  have hφ₁ : φ₁ ∈ txPhaseSet unitSimConfig := by rw [mem_txPhaseSet_iff]; intro _ _; simp [φ₁]
  have hψ₁ : ψ₁ ∈ rxPhaseSet unitSimConfig := by rw [mem_rxPhaseSet_iff]; intro _ _; simp [ψ₁]
  have hrhs : paperProp1CovGradRhs unitSimConfig b c d f φ₁ φ₁ ψ₁ ψ₁ = 0 := by
    simp [paperProp1CovGradRhs]
  have hpos : 0 < ‖covGrad unitSimConfig G₁ Q₁ φ₁ ψ₁ - covGrad unitSimConfig G₁ Q₂ φ₁ ψ₁‖ := by
    rw [norm_pos_iff]
    intro heq
    have h00 := congrArg (fun M : CovSpace unitSimConfig ↦ M.toMatrix ⟨0, by decide⟩ ⟨0, by decide⟩)
      (sub_eq_zero.mp heq)
    rw [toMatrix_covGrad, toMatrix_covGrad, gramKernel_def, gramKernel_def, show Q₁ = 0 from rfl,
      map_zero Matrix.HermFrobenius.toMatrix, Matrix.mul_zero, Matrix.zero_mul, add_zero, inv_one,
      Matrix.mul_one, Matrix.HermFrobenius.toMatrix_ofIsHermitian, Matrix.mul_one] at h00
    let w : ℂ := ((1 / (2 * Real.pi) : ℝ) : ℂ) - Complex.I
    have hH : normalizedChannel unitSimConfig G₁ φ₁ ψ₁ = Matrix.of fun _ _ ↦ w ^ 2 := by
      rw [normalizedChannel_def, show unitSimConfig.noiseVar = 1 from rfl, Real.sqrt_one,
        Complex.ofReal_one, inv_one, one_smul]
      ext r c; rw [Matrix.of_apply]
      simpa only [hmimoChannel_unitSimConfig] using endToEndChannel_unitSimConfig_ones r c
    have hw_ne : w ≠ 0 := fun h ↦ by have him := congrArg Complex.im h; simp [w] at him
    have hns_pos : 0 < Complex.normSq w := Complex.normSq_pos.mpr hw_ne
    have hA_eq : ((1 : Matrix (Fin unitSimConfig.rxAntennas) (Fin unitSimConfig.rxAntennas) ℂ) +
        normalizedChannel unitSimConfig G₁ φ₁ ψ₁ *
        (normalizedChannel unitSimConfig G₁ φ₁ ψ₁)ᴴ) =
        Matrix.of fun _ _ ↦ ((1 + Complex.normSq w ^ 2 : ℝ) : ℂ) := by
      ext i j
      have hi : i.val = 0 := by have := i.isLt; omega
      have hj : j.val = 0 := by have := j.isLt; omega
      have hij : i = j := Fin.ext (hi.trans hj.symm)
      subst hij
      have huniv : (Finset.univ : Finset (Fin unitSimConfig.txAntennas)) = {⟨0, by decide⟩} := by
        ext x; have hx := x.isLt; simp [Fin.ext_iff]; omega
      simp only [Matrix.add_apply, Matrix.one_apply_eq, hH, Matrix.mul_apply, huniv,
        Finset.sum_singleton, Matrix.of_apply, Matrix.conjTranspose_apply, RCLike.star_def, map_pow]
      have hns : w * star w = (Complex.normSq w : ℂ) := by rw [Complex.star_def, Complex.mul_conj]
      calc (1 : ℂ) + w ^ 2 * (star w) ^ 2 = 1 + (w * star w) ^ 2 := by ring
        _ = 1 + (Complex.normSq w : ℂ) ^ 2 := by rw [hns]
        _ = ((1 + Complex.normSq w ^ 2 : ℝ) : ℂ) := by push_cast; ring
    have hden_pos : 0 < 1 + Complex.normSq w ^ 2 := by positivity
    have hinv : ((1 : Matrix (Fin unitSimConfig.rxAntennas) (Fin unitSimConfig.rxAntennas) ℂ) +
        normalizedChannel unitSimConfig G₁ φ₁ ψ₁ *
        (normalizedChannel unitSimConfig G₁ φ₁ ψ₁)ᴴ)⁻¹ =
        Matrix.of fun _ _ ↦ ((1 + Complex.normSq w ^ 2 : ℝ)⁻¹ : ℂ) := by
      apply Matrix.inv_eq_right_inv; rw [hA_eq]; ext i j
      have hi : i.val = 0 := by have := i.isLt; omega
      have hj : j.val = 0 := by have := j.isLt; omega
      have hij : i = j := Fin.ext (hi.trans hj.symm)
      subst hij
      have huniv : (Finset.univ : Finset (Fin unitSimConfig.rxAntennas)) = {⟨0, by decide⟩} := by
        ext x; have hx := x.isLt; simp [Fin.ext_iff]; omega
      rw [Matrix.mul_apply, huniv, Finset.sum_singleton, Matrix.of_apply, Matrix.of_apply,
        Matrix.one_apply_eq]
      exact_mod_cast mul_inv_cancel₀ hden_pos.ne'
    have huniv_r : (Finset.univ : Finset (Fin unitSimConfig.rxAntennas)) = {⟨0, by decide⟩} := by
      ext x; have hx := x.isLt; simp [Fin.ext_iff]; omega
    rw [hinv, hH] at h00
    simp only [Matrix.mul_apply, huniv_r, Finset.sum_singleton, Matrix.conjTranspose_apply,
      Matrix.of_apply, RCLike.star_def, map_pow] at h00
    have hns : (starRingEnd ℂ) w * w = (Complex.normSq w : ℂ) := by
      rw [mul_comm, Complex.mul_conj]
    have hlhs : (starRingEnd ℂ) w ^ 2 * w ^ 2 = ((Complex.normSq w ^ 2 : ℝ) : ℂ) := by
      calc (starRingEnd ℂ) w ^ 2 * w ^ 2 = ((starRingEnd ℂ) w * w) ^ 2 := by ring
        _ = (Complex.normSq w : ℂ) ^ 2 := by rw [hns]
        _ = ((Complex.normSq w ^ 2 : ℝ) : ℂ) := by push_cast; ring
    have hrhs_eq : (starRingEnd ℂ) w ^ 2 * ((1 + Complex.normSq w ^ 2 : ℝ)⁻¹ : ℂ) * w ^ 2 =
        ((Complex.normSq w ^ 2 * (1 + Complex.normSq w ^ 2)⁻¹ : ℝ) : ℂ) := by
      calc (starRingEnd ℂ) w ^ 2 * ((1 + Complex.normSq w ^ 2 : ℝ)⁻¹ : ℂ) * w ^ 2
          = ((1 + Complex.normSq w ^ 2 : ℝ)⁻¹ : ℂ) * ((starRingEnd ℂ) w ^ 2 * w ^ 2) := by ring
        _ = ((1 + Complex.normSq w ^ 2 : ℝ)⁻¹ : ℂ) * ((Complex.normSq w ^ 2 : ℝ) : ℂ) := by
            rw [hlhs]
        _ = ((Complex.normSq w ^ 2 * (1 + Complex.normSq w ^ 2)⁻¹ : ℝ) : ℂ) := by
            push_cast; ring
    rw [hlhs, hrhs_eq] at h00
    have hreal := congrArg Complex.re h00
    simp only [Complex.ofReal_re] at hreal
    have hnum_pos : 0 < Complex.normSq w ^ 2 := sq_pos_of_pos hns_pos
    have hlt : Complex.normSq w ^ 2 * (1 + Complex.normSq w ^ 2)⁻¹ < Complex.normSq w ^ 2 := by
      rw [← div_eq_mul_inv]
      exact div_lt_self hnum_pos (by linarith)
    linarith
  exact ⟨hQ₁, hQ₂, hφ₁, hψ₁, hrhs, hpos⟩

/-- Formula from Theorem 1 of `arXiv:2402.16415v1` for the proposed smoothness
parameter `Λ` in terms of `a_l, b_k, b, c, d, f, P, N_0`. -/
def paperThm1Lambda (a_l b_k b c d f P N₀ : ℝ) : ℝ :=
  Real.sqrt (max
    ((a_l * b * c + b_k * (b * d / c)) ^ 2)
    (max
      ((2 * b ^ 2 * f * d ^ 2 / c ^ 2 + (a_l + b_k) * P * (b ^ 2 * d ^ 2 / (c ^ 2 * N₀))) ^ 2)
      ((2 * b ^ 2 * f ^ 2 * d / c + (a_l + b_k) * P * (b ^ 2 * d ^ 2 / (c ^ 2 * N₀))) ^ 2)))

/-- **Erratum 3 counterexample**: on the `1×1` system with `noiseVar = 0.01`, `maxPower = 1`,
`a_1 = b_1 = b = f = 1`, and `c = d = λ_max(Hbar) = 10 * (1 / (2 * π)^2 + 1)`, Theorem 1's formula
gives `paperThm1Lambda = 202`, whereas
`‖gradState cfg G₁ x₁ - gradState cfg G₁ x₂‖ > 202 * ‖x₁ - x₂‖` for `Q₁ = 0` and
`Q₂ = (0.01 : ℝ) • I`. -/
theorem erratum_thm1_paperLambda_counterexample :
    let cfg : SimConfig := { unitSimConfig with noiseVar := 1 / 100 }
    let G₁ : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ := Matrix.of fun _ _ ↦ 1
    let Q₁ : CovSpace cfg := 0
    let Q₂ : CovSpace cfg :=
      Matrix.HermFrobenius.ofIsHermitian ((1 / 100 : ℝ) • (1 : Matrix (Fin cfg.txAntennas) _ ℂ))
        (by simp [Matrix.IsHermitian])
    let φ₁ : TxPhaseSpace cfg := WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 fun _ ↦ (1 : ℂ)
    let ψ₁ : RxPhaseSpace cfg := WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 fun _ ↦ (1 : ℂ)
    let x₁ : SimState cfg := Optimization.mkBlock Q₁ φ₁ ψ₁
    let x₂ : SimState cfg := Optimization.mkBlock Q₂ φ₁ ψ₁
    let c : ℝ := 10 * Complex.normSq (((1 / (2 * Real.pi) : ℝ) : ℂ) - Complex.I)
    cfg.WellPosed ∧ x₁ ∈ simFeasibleSet cfg ∧ x₂ ∈ simFeasibleSet cfg ∧
    paperThm1Lambda 1 1 1 c c 1 cfg.maxPower cfg.noiseVar = 202 ∧
    paperThm1Lambda 1 1 1 c c 1 cfg.maxPower cfg.noiseVar * ‖x₁ - x₂‖ <
      ‖gradState cfg G₁ x₁ - gradState cfg G₁ x₂‖ := by
  intro cfg G₁ Q₁ Q₂ φ₁ ψ₁ x₁ x₂ c
  have hrx1 : cfg.rxAntennas = 1 := rfl
  have htx1 : cfg.txAntennas = 1 := rfl
  let w : ℂ := ((1 / (2 * Real.pi) : ℝ) : ℂ) - Complex.I
  have hw_ns : Complex.normSq w = (1 / (2 * Real.pi)) ^ 2 + 1 := by
    simp [w, Complex.normSq_apply]; ring
  have hpi_gt : 1 < 2 * Real.pi := by linarith [Real.two_le_pi]
  have hpi_inv_pos : 0 < 1 / (2 * Real.pi) := one_div_pos.mpr (by linarith)
  have hpi_inv_lt : 1 / (2 * Real.pi) < 1 := (div_lt_one (by linarith)).mpr hpi_gt
  have hns_gt1 : 1 < Complex.normSq w := by nlinarith [sq_pos_of_pos hpi_inv_pos]
  have hns_lt2 : Complex.normSq w < 2 := by nlinarith
  have hc_pos : 0 < c := by dsimp [c]; linarith
  have hc_lt20 : c < 20 := by dsimp [c]; linarith
  have hW : cfg.WellPosed := by
    rw [SimConfig.wellPosed_iff]
    refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
      by change (0 : ℝ) < 1; norm_num, by change (0 : ℝ) < 1; norm_num,
      by change (0 : ℝ) < 1; norm_num, by change (0 : ℝ) < 1; norm_num,
      by change (0 : ℝ) < 1; norm_num, by change (0 : ℝ) < 1; norm_num,
      by change (0 : ℝ) < 1; norm_num, by change (0 : ℝ) ≤ 1; norm_num, by norm_num [cfg]⟩
  have hQ₁ : Q₁ ∈ covFeasibleSet cfg :=
    Optimization.zero_mem_hermTraceBallCone (by change (0 : ℝ) ≤ 1; norm_num)
  have hQ₂ : Q₂ ∈ covFeasibleSet cfg := by
    rw [mem_covFeasibleSet_iff, Matrix.HermFrobenius.toMatrix_ofIsHermitian]
    refine ⟨Matrix.PosSemidef.one.smul (by norm_num), ?_⟩
    have hP : cfg.maxPower = 1 := rfl
    simp [Matrix.trace_smul, Matrix.trace_one, htx1, hP]
    norm_num
  have hφ₁ : φ₁ ∈ txPhaseSet cfg := by rw [mem_txPhaseSet_iff]; intro _ _; simp [φ₁]
  have hψ₁ : ψ₁ ∈ rxPhaseSet cfg := by rw [mem_rxPhaseSet_iff]; intro _ _; simp [ψ₁]
  have hlam : paperThm1Lambda 1 1 1 c c 1 cfg.maxPower cfg.noiseVar = 202 := by
    have hP : cfg.maxPower = 1 := rfl; have hN : cfg.noiseVar = 1 / 100 := rfl
    rw [paperThm1Lambda, hP, hN]
    have h1 : (1 * 1 * c + 1 * (1 * c / c)) ^ 2 = (c + 1) ^ 2 := by field_simp [hc_pos.ne']
    have h2 : (2 * 1 ^ 2 * 1 * c ^ 2 / c ^ 2 +
        (1 + 1) * 1 * (1 ^ 2 * c ^ 2 / (c ^ 2 * (1 / 100)))) ^ 2 = 202 ^ 2 := by
      field_simp [hc_pos.ne']; norm_num
    have h3 : (2 * 1 ^ 2 * 1 ^ 2 * c / c +
        (1 + 1) * 1 * (1 ^ 2 * c ^ 2 / (c ^ 2 * (1 / 100)))) ^ 2 = 202 ^ 2 := by
      field_simp [hc_pos.ne']; norm_num
    have hle : (c + 1) ^ 2 ≤ 202 ^ 2 := by nlinarith
    rw [h1, h2, h3, max_self, max_eq_right hle, Real.sqrt_sq (by norm_num)]
  have hH : normalizedChannel cfg G₁ φ₁ ψ₁ = Matrix.of fun _ _ ↦ (10 : ℂ) * w ^ 2 := by
    have hsqrt : Real.sqrt cfg.noiseVar = 1 / 10 := by
      rw [show cfg.noiseVar = (1 / 10 : ℝ) ^ 2 by norm_num [cfg], Real.sqrt_sq (by norm_num)]
    rw [normalizedChannel_def, hsqrt]
    have hE : endToEndChannel cfg G₁ φ₁ ψ₁ = endToEndChannel unitSimConfig G₁ φ₁ ψ₁ := rfl
    rw [hE]
    ext r c'
    simp only [Matrix.smul_apply, Matrix.of_apply]
    have h1 := endToEndChannel_unitSimConfig_ones ⟨r.val, r.isLt⟩ ⟨c'.val, c'.isLt⟩
    simp only [hmimoChannel_unitSimConfig] at h1
    rw [h1]
    norm_num [w]
  have hA2_eq : ((1 : Matrix (Fin cfg.rxAntennas) (Fin cfg.rxAntennas) ℂ) +
      normalizedChannel cfg G₁ φ₁ ψ₁ * Q₂.toMatrix * (normalizedChannel cfg G₁ φ₁ ψ₁)ᴴ) =
      Matrix.of fun _ _ ↦ ((1 + Complex.normSq w ^ 2 : ℝ) : ℂ) := by
    ext i j
    have hi : i.val = 0 := by have := i.isLt; omega
    have hj : j.val = 0 := by have := j.isLt; omega
    have hij : i = j := Fin.ext (hi.trans hj.symm)
    subst hij
    have huniv : (Finset.univ : Finset (Fin cfg.txAntennas)) = {⟨0, by decide⟩} := by
      ext x; have hx := x.isLt; simp [Fin.ext_iff]; omega
    rw [Matrix.HermFrobenius.toMatrix_ofIsHermitian]
    simp only [Matrix.add_apply, Matrix.one_apply_eq, hH, Matrix.mul_apply, Matrix.smul_apply,
      huniv, Finset.sum_singleton, Matrix.of_apply, Matrix.conjTranspose_apply,
      RCLike.star_def, map_mul, map_pow, Complex.real_smul]
    have hns : w * star w = (Complex.normSq w : ℂ) := by rw [Complex.star_def, Complex.mul_conj]
    have h10 : (starRingEnd ℂ) (10 : ℂ) = 10 := map_natCast (starRingEnd ℂ) 10
    rw [h10]
    calc (1 : ℂ) + 10 * w ^ 2 * (((1 / 100 : ℝ) : ℂ) * 1) * (10 * (star w) ^ 2)
        = 1 + (w * star w) ^ 2 := by push_cast; ring
      _ = 1 + (Complex.normSq w : ℂ) ^ 2 := by rw [hns]
      _ = ((1 + Complex.normSq w ^ 2 : ℝ) : ℂ) := by push_cast; ring
  have hden_pos : 0 < 1 + Complex.normSq w ^ 2 := by positivity
  have hinv2 : ((1 : Matrix (Fin cfg.rxAntennas) (Fin cfg.rxAntennas) ℂ) +
      normalizedChannel cfg G₁ φ₁ ψ₁ * Q₂.toMatrix * (normalizedChannel cfg G₁ φ₁ ψ₁)ᴴ)⁻¹ =
      Matrix.of fun _ _ ↦ ((1 + Complex.normSq w ^ 2 : ℝ)⁻¹ : ℂ) := by
    apply Matrix.inv_eq_right_inv; rw [hA2_eq]; ext i j
    have hi : i.val = 0 := by have := i.isLt; omega
    have hj : j.val = 0 := by have := j.isLt; omega
    have hij : i = j := Fin.ext (hi.trans hj.symm)
    subst hij
    have huniv : (Finset.univ : Finset (Fin cfg.rxAntennas)) = {⟨0, by decide⟩} := by
      ext x; have hx := x.isLt; simp [Fin.ext_iff]; omega
    rw [Matrix.mul_apply, huniv, Finset.sum_singleton, Matrix.of_apply, Matrix.of_apply,
      Matrix.one_apply_eq]
    exact_mod_cast mul_inv_cancel₀ hden_pos.ne'
  have hdx : ‖x₁ - x₂‖ = 1 / 100 := by
    have hq_sq : ‖Q₁ - Q₂‖ ^ 2 = 1 / 10000 := by
      rw [← hermFrobenius_norm_toMatrix, Matrix.frobenius_norm_sq_eq_sum_normSq,
        map_sub Matrix.HermFrobenius.toMatrix, show Q₁ = 0 from rfl,
        map_zero Matrix.HermFrobenius.toMatrix, Matrix.HermFrobenius.toMatrix_ofIsHermitian]
      have huniv : (Finset.univ : Finset (Fin cfg.txAntennas)) = {⟨0, by decide⟩} := by
        ext x; have hx := x.isLt; simp [Fin.ext_iff]; omega
      simp [huniv, Complex.normSq_apply]; norm_num
    refine le_antisymm ?_ ?_ <;> refine le_of_sq_le_sq ?_ (by norm_num)
    · rw [Optimization.blockState_norm_sq_eq, Optimization.block₁_sub, Optimization.block₂_sub,
        Optimization.block₃_sub]
      simp only [x₁, x₂, Optimization.block₁_mkBlock, Optimization.block₂_mkBlock,
        Optimization.block₃_mkBlock, sub_self, norm_zero, zero_pow two_ne_zero, add_zero, hq_sq]
      norm_num
    · rw [Optimization.blockState_norm_sq_eq, Optimization.block₁_sub, Optimization.block₂_sub,
        Optimization.block₃_sub]
      simp only [x₁, x₂, Optimization.block₁_mkBlock, Optimization.block₂_mkBlock,
        Optimization.block₃_mkBlock, sub_self, norm_zero, zero_pow two_ne_zero, add_zero, hq_sq]
      norm_num
  have hdg : 100 * Complex.normSq w ^ 4 / (1 + Complex.normSq w ^ 2) ≤
      ‖gradState cfg G₁ x₁ - gradState cfg G₁ x₂‖ := by
    have hb1 : ‖covGrad cfg G₁ Q₁ φ₁ ψ₁ - covGrad cfg G₁ Q₂ φ₁ ψ₁‖ ≤
        ‖gradState cfg G₁ x₁ - gradState cfg G₁ x₂‖ := by
      refine le_of_sq_le_sq ?_ (norm_nonneg _)
      rw [Optimization.blockState_norm_sq_eq, Optimization.block₁_sub, block₁_gradState,
        block₁_gradState]
      simp only [x₁, x₂, Optimization.block₁_mkBlock, Optimization.block₂_mkBlock,
        Optimization.block₃_mkBlock]
      linarith [sq_nonneg ‖Optimization.block₂ (gradState cfg G₁ x₁ - gradState cfg G₁ x₂)‖,
        sq_nonneg ‖Optimization.block₃ (gradState cfg G₁ x₁ - gradState cfg G₁ x₂)‖]
    refine le_trans ?_ hb1
    rw [← hermFrobenius_norm_toMatrix]
    generalize hdQ : (covGrad cfg G₁ Q₁ φ₁ ψ₁ - covGrad cfg G₁ Q₂ φ₁ ψ₁).toMatrix = dQ
    have h00 : ‖dQ ⟨0, by decide⟩ ⟨0, by decide⟩‖ ≤ ‖dQ‖ := by
      refine le_of_sq_le_sq ?_ (norm_nonneg dQ)
      rw [Matrix.frobenius_norm_sq_eq_sum_normSq, ← Complex.normSq_eq_norm_sq (dQ ⟨0, by decide⟩ _)]
      have h1 : Complex.normSq (dQ ⟨0, by decide⟩ ⟨0, by decide⟩) ≤
          ∑ j : Fin cfg.txAntennas, Complex.normSq (dQ ⟨0, by decide⟩ j) :=
        Finset.single_le_sum (fun j _ ↦ Complex.normSq_nonneg _) (Finset.mem_univ _)
      have h2 : ∑ j : Fin cfg.txAntennas, Complex.normSq (dQ ⟨0, by decide⟩ j) ≤
          ∑ i : Fin cfg.txAntennas, ∑ j : Fin cfg.txAntennas, Complex.normSq (dQ i j) :=
        Finset.single_le_sum
          (f := fun i : Fin cfg.txAntennas ↦ ∑ j : Fin cfg.txAntennas, Complex.normSq (dQ i j))
          (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ Complex.normSq_nonneg (dQ i j))
          (Finset.mem_univ (⟨0, by decide⟩ : Fin cfg.txAntennas))
      exact h1.trans h2
    refine le_trans ?_ h00
    rw [← hdQ, map_sub Matrix.HermFrobenius.toMatrix, toMatrix_covGrad, toMatrix_covGrad,
      gramKernel_def, gramKernel_def, show Q₁ = 0 from rfl,
      map_zero Matrix.HermFrobenius.toMatrix, Matrix.mul_zero,
      Matrix.zero_mul, add_zero, inv_one, Matrix.mul_one, hinv2, hH]
    have huniv_r : (Finset.univ : Finset (Fin cfg.rxAntennas)) = {⟨0, by decide⟩} := by
      ext x; have hx := x.isLt; simp [Fin.ext_iff]; omega
    simp only [Matrix.sub_apply, Matrix.mul_apply, huniv_r, Finset.sum_singleton,
      Matrix.conjTranspose_apply, Matrix.of_apply, RCLike.star_def, map_mul, map_pow]
    have h10 : (starRingEnd ℂ) (10 : ℂ) = 10 := map_natCast (starRingEnd ℂ) 10
    have hns : (starRingEnd ℂ) w * w = (Complex.normSq w : ℂ) := by
      rw [mul_comm, Complex.mul_conj]
    rw [h10]
    have hval : 10 * (starRingEnd ℂ w) ^ 2 * (10 * w ^ 2) -
        10 * (starRingEnd ℂ w) ^ 2 * ((1 + Complex.normSq w ^ 2 : ℝ)⁻¹ : ℂ) * (10 * w ^ 2) =
        ((100 * Complex.normSq w ^ 4 / (1 + Complex.normSq w ^ 2) : ℝ) : ℂ) := by
      have hw4 : (starRingEnd ℂ w) ^ 2 * w ^ 2 = ((Complex.normSq w ^ 2 : ℝ) : ℂ) := by
        calc (starRingEnd ℂ w) ^ 2 * w ^ 2 = ((starRingEnd ℂ w) * w) ^ 2 := by ring
          _ = (Complex.normSq w : ℂ) ^ 2 := by rw [hns]
          _ = ((Complex.normSq w ^ 2 : ℝ) : ℂ) := by push_cast; ring
      calc 10 * (starRingEnd ℂ w) ^ 2 * (10 * w ^ 2) -
              10 * (starRingEnd ℂ w) ^ 2 * ((1 + Complex.normSq w ^ 2 : ℝ)⁻¹ : ℂ) * (10 * w ^ 2)
          = 100 * (1 - ((1 + Complex.normSq w ^ 2 : ℝ)⁻¹ : ℂ)) *
              ((starRingEnd ℂ w) ^ 2 * w ^ 2) := by ring
        _ = 100 * (1 - ((1 + Complex.normSq w ^ 2 : ℝ)⁻¹ : ℂ)) *
              ((Complex.normSq w ^ 2 : ℝ) : ℂ) := by rw [hw4]
        _ = ((100 * (1 - (1 + Complex.normSq w ^ 2)⁻¹) * Complex.normSq w ^ 2 : ℝ) : ℂ) := by
            push_cast; ring
        _ = ((100 * Complex.normSq w ^ 4 / (1 + Complex.normSq w ^ 2) : ℝ) : ℂ) := by
            congr 1; field_simp [hden_pos.ne']; ring
    rw [hval, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hgt : (202 : ℝ) * (1 / 100) < 100 * Complex.normSq w ^ 4 / (1 + Complex.normSq w ^ 2) := by
    rw [lt_div_iff₀ hden_pos]
    have hw2_gt : 1 < Complex.normSq w ^ 2 := by nlinarith
    have hw4_gt : 1 < Complex.normSq w ^ 4 := by nlinarith
    nlinarith
  exact ⟨hW, ⟨hQ₁, hφ₁, hψ₁⟩, ⟨hQ₂, hφ₁, hψ₁⟩, hlam, by rw [hlam, hdx]; linarith⟩
end SmoothnessErrata
end Papers.arxiv_2402_16415
