module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Vidal Alegría, Ove Edfors, "Channel
   Orthogonalization in Panel-Based LIS", arXiv:2405.01919 (v2),
   https://arxiv.org/abs/2405.01919v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Rearrangement
public import Papers.arxiv_2405_01919.Orthogonalization
public import Papers.arxiv_2405_01919.RiemannianStationarity

/-!
# Closed-Form RRTx Power Minimization and Global Optimality on the Stiefel Manifold

This module formalizes the stationary-point objective evaluation and phase invariance (Eq. (25)),
the optimal eigenvalue-pairing rearrangement lemma (Lemma 2, , Eq. (26)),
unconditional global optimality of the closed-form solution over the entire complex Stiefel
manifold `Matrix.semiUnitarySet (Fin (M - K)) (Fin K)` ($\mathcal{S}(M - K, K)$), the end-to-end
joint channel orthogonalization and power minimization theorem on raw channel matrices
$(\boldsymbol{H}_0, \boldsymbol{H}_1, \boldsymbol{H}_2)$ using the canonical Moore-Penrose
pseudoinverse (`Matrix.pinv`), and concrete non-degenerate intended-domain benchmarks from
Section IV of Juan Vidal Alegría and Ove Edfors, *"Channel Orthogonalization in Panel-Based LIS"*,
`arXiv:2405.01919v2`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2405_01919.trace_stationarySolution`,
  `Papers.arxiv_2405_01919.trace_stationarySolution_phase_invariant`, and
  `Papers.arxiv_2405_01919.frobenius_norm_sq_thetaSU_stationarySolution`: Objective evaluation at
  stationary points (Eq. (25)) and invariance under unit-modulus diagonal phases.
- `Papers.arxiv_2405_01919.optPerm`, `Papers.arxiv_2405_01919.sum_mul_optPerm_le`, and
  `Papers.arxiv_2405_01919.sum_mul_eq_sum_mul_optPerm_iff`: Optimal order-reversing eigenvalue
  pairing permutation and strict uniqueness (Lemma 2, , Eq. (26)).
- `Papers.arxiv_2405_01919.optimalStiefelSolution`,
  `Papers.arxiv_2405_01919.optimalStiefelSolution_mem_semiUnitarySet`,
  `Papers.arxiv_2405_01919.trace_optimalStiefelSolution_le_stationarySolution`, and
  `Papers.arxiv_2405_01919.trace_optimalStiefelSolution_le_of_mem_semiUnitarySet`: Closed-form
  global minimum over all stationary points and unconditionally over `Matrix.semiUnitarySet`.
- `Papers.arxiv_2405_01919.frobenius_norm_sq_thetaSU_optimalStiefelSolution_le`,
  `Papers.arxiv_2405_01919.isiChannelMatrix_orth_and_frobenius_norm_sq_optimalStiefelSolution`,
  and `Papers.arxiv_2405_01919.plis_orthogonalization_and_power_minimization`: Joint space-time
  ISI channel orthogonalization and global RRTx power minimization over `Matrix.semiUnitarySet`
  and all left inverses of $\boldsymbol{H}_2$ (attained by `Matrix.pinv`).
- `Papers.arxiv_2405_01919.benchmark_isiChannelMatrix_orth` and
  `Papers.arxiv_2405_01919.benchmark_power_minimization`: Non-degenerate intended-domain P-LIS
  witnesses jointly satisfying all hypotheses of Sections III–IV (including $M - K = 3 > K = 2$
  with strictly distinct positive eigenvalues of $\widecheck{\boldsymbol{G}}_1$ and
  $\widecheck{\boldsymbol{G}}_2$).

## Source correspondence

- Section IV, Eq. (25):
  `trace_stationarySolution_complex`, `trace_stationarySolution`,
  `trace_stationarySolution_phase_invariant`, `frobenius_norm_sq_thetaSU_stationarySolution`.
- Section IV, Lemma 2, Eq. (26): `optPerm`, `antitone_comp_optPerm`,
  `sum_mul_le_of_monotone_of_antitone_comp`, `sum_mul_optPerm_le`,
  `sum_mul_eq_sum_mul_optPerm_iff`.
- Section IV, global optimum conclusion: `optPermG1`, `optPermG2`,
  `optimalStiefelSolution`, `optimalStiefelSolution_mem_semiUnitarySet`,
  `trace_optimalStiefelSolution`, `trace_optimalStiefelSolution_le_stationarySolution`,
  `trace_optimalStiefelSolution_le_of_mem_semiUnitarySet`, `sum_eigenvalues_optimal_le`,
  `frobenius_norm_sq_thetaSU_optimalStiefelSolution_le`,
  `isiChannelMatrix_orth_and_frobenius_norm_sq_optimalStiefelSolution`,
  `plis_orthogonalization_and_power_minimization`.
-/

public section

open scoped Matrix BigOperators ComplexConjugate Matrix.Norms.Frobenius ComplexOrder

namespace Papers.arxiv_2405_01919

/-! ### Part 1: Objective Evaluation at Stationary Solutions & Phase Invariance (Eq. (25)) -/

/-- Complex trace of the objective $\mathrm{tr}(\widecheck{\boldsymbol{G}}_1
\widetilde{\boldsymbol{U}} \widecheck{\boldsymbol{G}}_2 \widetilde{\boldsymbol{U}}^{\mathrm{H}})$
evaluated at `stationarySolution U1 U2 π1 π2 φ`. -/
theorem trace_stationarySolution_complex {n K : ℕ} (hKn : K ≤ n)
    {U1 : Matrix (Fin n) (Fin n) ℂ} {U2 : Matrix (Fin K) (Fin K) ℂ}
    (hU1 : U1 ∈ Matrix.unitaryGroup (Fin n) ℂ) (hU2 : U2 ∈ Matrix.unitaryGroup (Fin K) ℂ)
    {G1 : Matrix (Fin n) (Fin n) ℂ} {G2 : Matrix (Fin K) (Fin K) ℂ}
    {lambda1 : Fin n → ℝ} {lambda2 : Fin K → ℝ}
    (hG1 : G1 = U1 * realDiag lambda1 * U1ᴴ) (hG2 : G2 = U2 * realDiag lambda2 * U2ᴴ)
    (π1 : Equiv.Perm (Fin n)) (π2 : Equiv.Perm (Fin K))
    {φ : Fin K → ℂ} (hφ : IsUnitPhaseVec φ) :
    Matrix.trace (G1 * stationarySolution U1 U2 π1 π2 φ * G2 *
        (stationarySolution U1 U2 π1 π2 φ)ᴴ) =
      ∑ i : Fin K, (lambda1 (π1 (Fin.castLE hKn i)) * lambda2 (π2 i) : ℂ) := by
  let P : Matrix (Fin n) (Fin K) ℂ :=
    stackVert (1 : Matrix (Fin K) (Fin K) ℂ) (0 : Matrix (Fin (n - K)) (Fin K) ℂ)
  let D1 : Matrix (Fin K) (Fin K) ℂ :=
    realDiag (fun i : Fin K ↦ lambda1 (π1 (Fin.castLE hKn i)))
  let D2 : Matrix (Fin K) (Fin K) ℂ := realDiag (lambda2 ∘ π2)
  have hP : Pᴴ * P = 1 :=
    Matrix.mem_semiUnitarySet_iff.mp (stackVert_one_zero_mem_semiUnitarySet hKn)
  have hProd :
      G1 * stationarySolution U1 U2 π1 π2 φ * G2 * (stationarySolution U1 U2 π1 π2 φ)ᴴ =
        (U1 * (π1⁻¹).permMatrix ℂ * P) * (D1 * D2 * Pᴴ * ((π1⁻¹).permMatrix ℂ)ᴴ * U1ᴴ) := by
    rw [G1_mul_stationarySolution_mul_G2_mul_conjTranspose hKn hU1 hU2 hG1 hG2 π1 π2 hφ]
    dsimp [P, D1, D2]; simp only [Matrix.mul_assoc]
  rw [hProd, Matrix.trace_mul_comm]
  have hCancel :
      (D1 * D2 * Pᴴ * ((π1⁻¹).permMatrix ℂ)ᴴ * U1ᴴ) * (U1 * (π1⁻¹).permMatrix ℂ * P) = D1 * D2 := by
    calc (D1 * D2 * Pᴴ * ((π1⁻¹).permMatrix ℂ)ᴴ * U1ᴴ) * (U1 * (π1⁻¹).permMatrix ℂ * P)
      _ = D1 * D2 * Pᴴ * ((π1⁻¹).permMatrix ℂ)ᴴ * (U1ᴴ * U1) * (π1⁻¹).permMatrix ℂ * P := by
        simp only [Matrix.mul_assoc]
      _ = D1 * D2 * Pᴴ * (((π1⁻¹).permMatrix ℂ)ᴴ * (π1⁻¹).permMatrix ℂ) * P := by
        rw [unitaryGroup_conjTranspose_mul_self hU1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = D1 * D2 * (Pᴴ * P) := by
        rw [unitaryGroup_conjTranspose_mul_self (permMatrix_mem_unitary π1⁻¹), Matrix.mul_one]
        simp only [Matrix.mul_assoc]
      _ = D1 * D2 := by rw [hP, Matrix.mul_one]
  rw [hCancel]; dsimp [D1, D2]
  rw [realDiag_def, realDiag_def, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]; rfl

/-- Real trace objective $\mathrm{Re}(\mathrm{tr}(\widecheck{\boldsymbol{G}}_1
\widetilde{\boldsymbol{U}} \widecheck{\boldsymbol{G}}_2 \widetilde{\boldsymbol{U}}^{\mathrm{H}}))$
evaluated at `stationarySolution U1 U2 π1 π2 φ`. -/
theorem trace_stationarySolution {n K : ℕ} (hKn : K ≤ n)
    {U1 : Matrix (Fin n) (Fin n) ℂ} {U2 : Matrix (Fin K) (Fin K) ℂ}
    (hU1 : U1 ∈ Matrix.unitaryGroup (Fin n) ℂ) (hU2 : U2 ∈ Matrix.unitaryGroup (Fin K) ℂ)
    {G1 : Matrix (Fin n) (Fin n) ℂ} {G2 : Matrix (Fin K) (Fin K) ℂ}
    {lambda1 : Fin n → ℝ} {lambda2 : Fin K → ℝ}
    (hG1 : G1 = U1 * realDiag lambda1 * U1ᴴ) (hG2 : G2 = U2 * realDiag lambda2 * U2ᴴ)
    (π1 : Equiv.Perm (Fin n)) (π2 : Equiv.Perm (Fin K))
    {φ : Fin K → ℂ} (hφ : IsUnitPhaseVec φ) :
    (Matrix.trace (G1 * stationarySolution U1 U2 π1 π2 φ * G2 *
        (stationarySolution U1 U2 π1 π2 φ)ᴴ)).re =
      ∑ i : Fin K, lambda1 (π1 (Fin.castLE hKn i)) * lambda2 (π2 i) := by
  rw [trace_stationarySolution_complex hKn hU1 hU2 hG1 hG2 π1 π2 hφ]; simp

/-- The trace objective at `stationarySolution U1 U2 π1 π2 φ` is invariant under unit-modulus phase
selections $\boldsymbol{\varphi}$. -/
theorem trace_stationarySolution_phase_invariant {n K : ℕ} (hKn : K ≤ n)
    {U1 : Matrix (Fin n) (Fin n) ℂ} {U2 : Matrix (Fin K) (Fin K) ℂ}
    (hU1 : U1 ∈ Matrix.unitaryGroup (Fin n) ℂ) (hU2 : U2 ∈ Matrix.unitaryGroup (Fin K) ℂ)
    {G1 : Matrix (Fin n) (Fin n) ℂ} {G2 : Matrix (Fin K) (Fin K) ℂ}
    {lambda1 : Fin n → ℝ} {lambda2 : Fin K → ℝ}
    (hG1 : G1 = U1 * realDiag lambda1 * U1ᴴ) (hG2 : G2 = U2 * realDiag lambda2 * U2ᴴ)
    (π1 : Equiv.Perm (Fin n)) (π2 : Equiv.Perm (Fin K))
    {φ₁ φ₂ : Fin K → ℂ} (hφ₁ : IsUnitPhaseVec φ₁) (hφ₂ : IsUnitPhaseVec φ₂) :
    (Matrix.trace (G1 * stationarySolution U1 U2 π1 π2 φ₁ * G2 *
        (stationarySolution U1 U2 π1 π2 φ₁)ᴴ)).re =
      (Matrix.trace (G1 * stationarySolution U1 U2 π1 π2 φ₂ * G2 *
        (stationarySolution U1 U2 π1 π2 φ₂)ᴴ)).re := by
  rw [trace_stationarySolution hKn hU1 hU2 hG1 hG2 π1 π2 hφ₁,
    trace_stationarySolution hKn hU1 hU2 hG1 hG2 π1 π2 hφ₂]

/-- Squared Frobenius norm
$\|\boldsymbol{\Theta}_{\mathrm{s}}(\widetilde{\boldsymbol{U}})\|_{\mathrm{F}}^2$ evaluated at
`stationarySolution U1 U2 π1 π2 φ` (Eq. (25)). -/
theorem frobenius_norm_sq_thetaSU_stationarySolution {M K : ℕ} (hKM : K ≤ M - K)
    (H1 U0 : Matrix (Fin M) (Fin M) ℂ) (H2_pinv : Matrix (Fin K) (Fin M) ℂ) (beta : ℝ)
    (lambda0 : Fin K → ℝ) (V0 : Matrix (Fin K) (Fin K) ℂ)
    {U1 : Matrix (Fin (M - K)) (Fin (M - K)) ℂ} {U2 : Matrix (Fin K) (Fin K) ℂ}
    (hU1 : U1 ∈ Matrix.unitaryGroup (Fin (M - K)) ℂ) (hU2 : U2 ∈ Matrix.unitaryGroup (Fin K) ℂ)
    {lambda1 : Fin (M - K) → ℝ} {lambda2 : Fin K → ℝ}
    (hG1 : checkG1 (checkH1 (K := K) H1 U0) = U1 * realDiag lambda1 * U1ᴴ)
    (hG2 : checkG2 (checkH2 beta lambda0 V0 H2_pinv) = U2 * realDiag lambda2 * U2ᴴ)
    (π1 : Equiv.Perm (Fin (M - K))) (π2 : Equiv.Perm (Fin K))
    {φ : Fin K → ℂ} (hφ : IsUnitPhaseVec φ) :
    ‖thetaSU H1 U0 H2_pinv beta lambda0 V0 (stationarySolution U1 U2 π1 π2 φ)‖ ^ 2 =
      ∑ i : Fin K, lambda1 (π1 (Fin.castLE hKM i)) * lambda2 (π2 i) := by
  rw [frobenius_norm_sq_thetaSU_eq_re_trace_checkG,
    trace_stationarySolution hKM hU1 hU2 hG1 hG2 π1 π2 hφ]

/-! ### Part 2: Optimal Eigenvalue Pairing Permutation (Lemma 2, Eq. (26)) -/

/-- Order-reversing permutation $\pi_2^{\mathrm{opt}}(i) = K - 1 - i$ on $\mathrm{Fin}\,K$. -/
def optPerm (K : ℕ) : Equiv.Perm (Fin K) := ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩

/-- Definitional unfolding lemma for `optPerm`. -/
theorem optPerm_def (K : ℕ) : optPerm K = ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩ := by rfl

/-- Evaluation of `optPerm` at `i : Fin K` equals `Fin.rev i`. -/
@[simp, grind =]
theorem optPerm_apply {K : ℕ} (i : Fin K) : optPerm K i = Fin.rev i := by rfl

/-- `optPerm K` is an involution (`(optPerm K).symm = optPerm K`). -/
@[simp]
theorem optPerm_symm (K : ℕ) : (optPerm K).symm = optPerm K := by rfl

/-- The group inverse of `optPerm K` is `optPerm K`. -/
@[simp]
theorem optPerm_inv (K : ℕ) : (optPerm K)⁻¹ = optPerm K := by rfl

/-- Applying `optPerm K` twice is the identity. -/
theorem optPerm_self {K : ℕ} (i : Fin K) : optPerm K (optPerm K i) = i := Fin.rev_rev i

/-- Precomposing a monotone sequence on $\mathrm{Fin}\,K$ with `optPerm K` produces an antitone
sequence. -/
theorem antitone_comp_optPerm {K : ℕ} {f : Fin K → ℝ} (hf : Monotone f) :
    Antitone (f ∘ optPerm K) := fun _ _ hij ↦ hf (Fin.rev_le_rev.mpr hij)

/-- Precomposing an antitone sequence on $\mathrm{Fin}\,K$ with `optPerm K` produces a monotone
sequence. -/
theorem monotone_comp_optPerm {K : ℕ} {f : Fin K → ℝ} (hf : Antitone f) :
    Monotone (f ∘ optPerm K) := fun _ _ hij ↦ hf (Fin.rev_le_rev.mpr hij)

/-- Precomposing a strictly increasing sequence on $\mathrm{Fin}\,K$ with `optPerm K` produces a
strictly decreasing sequence. -/
theorem strictAnti_comp_optPerm {K : ℕ} {f : Fin K → ℝ} (hf : StrictMono f) :
    StrictAnti (f ∘ optPerm K) := fun _ _ hij ↦ hf (Fin.rev_lt_rev.mpr hij)

/-- Precomposing a strictly decreasing sequence on $\mathrm{Fin}\,K$ with `optPerm K` produces a
strictly increasing sequence. -/
theorem strictMono_comp_optPerm {K : ℕ} {f : Fin K → ℝ} (hf : StrictAnti f) :
    StrictMono (f ∘ optPerm K) := fun _ _ hij ↦ hf (Fin.rev_lt_rev.mpr hij)

/-- Lemma 2: for an increasing sequence
$\{\check{\lambda}_{1,i}\}_{i=1}^K$ and any permutation $\pi_2^{\mathrm{opt}}$ such that
$\{\check{\lambda}_{2,\pi_2^{\mathrm{opt}}(i)}\}_{i=1}^K$ is decreasing, $\pi_2^{\mathrm{opt}}$
minimizes $\sum_{i=1}^K \check{\lambda}_{1,i} \check{\lambda}_{2,\pi_2(i)}$ over all
$\pi_2 \in S_K$. -/
theorem sum_mul_le_of_monotone_of_antitone_comp {K : ℕ}
    {lambda1 lambda2 : Fin K → ℝ} (h1 : Monotone lambda1)
    {π2_opt : Equiv.Perm (Fin K)} (h2_opt : Antitone (lambda2 ∘ π2_opt))
    (π2 : Equiv.Perm (Fin K)) :
    ∑ i : Fin K, lambda1 i * lambda2 (π2_opt i) ≤ ∑ i : Fin K, lambda1 i * lambda2 (π2 i) := by
  have hAnti : Antivary lambda1 (lambda2 ∘ π2_opt) := h1.antivary h2_opt
  let σ : Equiv.Perm (Fin K) := π2_opt⁻¹ * π2
  simpa [σ] using hAnti.sum_mul_le_sum_mul_comp_perm (σ := σ)

/-- Explicit realization of Lemma 2: given two increasing sequences
$\{\check{\lambda}_{1,i}\}_{i=1}^K$ and $\{\check{\lambda}_{2,i}\}_{i=1}^K$, the order-reversing
permutation `optPerm K` minimizes $\sum_{i=1}^K \check{\lambda}_{1,i} \check{\lambda}_{2,\pi_2(i)}$
over all $\pi_2 \in S_K$. -/
theorem sum_mul_optPerm_le {K : ℕ}
    {lambda1 lambda2 : Fin K → ℝ} (h1 : Monotone lambda1) (h2 : Monotone lambda2)
    (π2 : Equiv.Perm (Fin K)) :
    ∑ i : Fin K, lambda1 i * lambda2 (optPerm K i) ≤ ∑ i : Fin K, lambda1 i * lambda2 (π2 i) :=
  sum_mul_le_of_monotone_of_antitone_comp h1 (antitone_comp_optPerm h2) π2

private theorem strictMono_fin_id_le {K : ℕ} {f : Fin K → Fin K} (hf : StrictMono f) :
    ∀ i : Fin K, i ≤ f i := by
  intro ⟨n, hn⟩
  induction n with
  | zero => exact Fin.le_def.mpr (Nat.zero_le _)
  | succ m ih =>
    have hm : m < K := Nat.lt_of_succ_lt hn
    have hle : (⟨m, hm⟩ : Fin K) ≤ f ⟨m, hm⟩ := ih hm
    have hlt : f ⟨m, hm⟩ < f ⟨m + 1, hn⟩ := hf (Fin.lt_def.mpr (Nat.lt_succ_self m))
    exact Fin.le_def.mpr (Nat.succ_le_of_lt (lt_of_le_of_lt (Fin.le_def.mp hle) hlt))

private theorem monotone_perm_fin_eq_one {K : ℕ} {τ : Equiv.Perm (Fin K)}
    (hτ : Monotone τ) : τ = 1 := by
  have hStrict : StrictMono τ := hτ.strictMono_of_injective τ.injective
  have hSymmMono : Monotone τ.symm := fun x y hxy ↦ by
    by_contra! hlt
    have h1 : τ (τ.symm y) < τ (τ.symm x) := hStrict hlt
    simp only [Equiv.apply_symm_apply] at h1
    exact not_le_of_gt h1 hxy
  have hSymmStrict : StrictMono τ.symm := hSymmMono.strictMono_of_injective τ.symm.injective
  ext i
  have h1 : i ≤ τ i := strictMono_fin_id_le hStrict i
  have h2 : τ i ≤ i := by
    have h := hτ (strictMono_fin_id_le hSymmStrict i)
    rwa [Equiv.apply_symm_apply] at h
  exact congrArg Fin.val (Fin.le_antisymm h2 h1)

/-- Strict uniqueness for Lemma 2: when both sequences $\{\check{\lambda}_{1,i}\}_{i=1}^K$ and
$\{\check{\lambda}_{2,i}\}_{i=1}^K$ are strictly increasing, `optPerm K` is the unique permutation
attaining the minimum value. -/
theorem sum_mul_eq_sum_mul_optPerm_iff {K : ℕ}
    {lambda1 lambda2 : Fin K → ℝ} (h1 : StrictMono lambda1) (h2 : StrictMono lambda2)
    (π2 : Equiv.Perm (Fin K)) :
    ∑ i : Fin K, lambda1 i * lambda2 (π2 i) =
      ∑ i : Fin K, lambda1 i * lambda2 (optPerm K i) ↔ π2 = optPerm K := by
  constructor
  · intro hEq
    have hAnti : Antivary lambda1 (lambda2 ∘ optPerm K) :=
      h1.monotone.antivary (antitone_comp_optPerm h2.monotone)
    let σ : Equiv.Perm (Fin K) := (optPerm K)⁻¹ * π2
    have hComp : (lambda2 ∘ optPerm K) ∘ σ = lambda2 ∘ π2 := by ext i; simp [σ]
    have hEq' : ∑ i : Fin K, lambda1 i * (lambda2 ∘ optPerm K) (σ i) =
        ∑ i : Fin K, lambda1 i * (lambda2 ∘ optPerm K) i := by simpa [σ] using hEq
    have hAntiσ : Antivary lambda1 ((lambda2 ∘ optPerm K) ∘ σ) :=
      (hAnti.sum_mul_eq_sum_mul_comp_perm_iff (σ := σ)).mp hEq'
    rw [hComp] at hAntiσ
    have hAnti_π2 : Antitone (lambda2 ∘ π2) := h1.trans_antivary hAntiσ.symm
    have hσ_mono : Monotone σ := fun i j hij ↦
      Fin.rev_le_rev.mpr (h2.le_iff_le.mp (hAnti_π2 hij))
    have hσ_one : σ = 1 := monotone_perm_fin_eq_one hσ_mono
    have hπ2_eq : π2 = optPerm K * σ := by ext i; simp [σ]
    rw [hπ2_eq, hσ_one, mul_one]
  · rintro rfl; rfl

/-! ### Part 3: Closed-Form Global Minimum on the Stiefel Manifold -/

/-- Optimal left permutation $\pi_1^{\mathrm{opt}} = \mathrm{optPerm}(n)$ on $\mathrm{Fin}\,n$,
selecting the $K$ smallest eigenvalues of a decreasing sequence in increasing order. -/
def optPermG1 {n K : ℕ} (_hKn : K ≤ n) : Equiv.Perm (Fin n) := optPerm n

/-- Definitional unfolding lemma for `optPermG1`. -/
theorem optPermG1_def {n K : ℕ} (hKn : K ≤ n) : optPermG1 hKn = optPerm n := by rfl

/-- Evaluation of `optPermG1`. -/
@[simp, grind =]
theorem optPermG1_apply {n K : ℕ} (hKn : K ≤ n) (i : Fin n) :
    optPermG1 hKn i = Fin.rev i := by rfl

/-- Optimal right permutation $\pi_2^{\mathrm{opt}} = \mathrm{id}$ on $\mathrm{Fin}\,K$ when the
eigenvalues $\{\check{\lambda}_{2,i}\}_{i=1}^K$ are ordered in decreasing order. -/
def optPermG2 (K : ℕ) : Equiv.Perm (Fin K) := 1

/-- Definitional unfolding lemma for `optPermG2`. -/
theorem optPermG2_def (K : ℕ) : optPermG2 K = 1 := by rfl

/-- Closed-form globally optimal semi-unitary matrix $\widetilde{\boldsymbol{U}}^{\mathrm{opt}} \in
\mathcal{S}(n, K)$ with $\boldsymbol{P}_1 = (\mathrm{optPerm}(n))^{-1}$,
$\boldsymbol{P}_2 = \mathbf{I}_K$, and $\boldsymbol{\Lambda}_{\boldsymbol{\varphi}} =
\mathbf{I}_K$ for decreasing-eigenvalue decompositions. -/
def optimalStiefelSolution {n K : ℕ}
    (U1 : Matrix (Fin n) (Fin n) ℂ) (U2 : Matrix (Fin K) (Fin K) ℂ) (hKn : K ≤ n) :
    Matrix (Fin n) (Fin K) ℂ :=
  stationarySolution U1 U2 (optPermG1 hKn) (optPermG2 K) (fun _ ↦ 1)

/-- Definitional unfolding lemma for `optimalStiefelSolution`. -/
theorem optimalStiefelSolution_def {n K : ℕ}
    (U1 : Matrix (Fin n) (Fin n) ℂ) (U2 : Matrix (Fin K) (Fin K) ℂ) (hKn : K ≤ n) :
    optimalStiefelSolution U1 U2 hKn =
      stationarySolution U1 U2 (optPermG1 hKn) (optPermG2 K) (fun _ ↦ 1) := by rfl

/-- The closed-form optimal solution `optimalStiefelSolution U1 U2 hKn` belongs to
`Matrix.semiUnitarySet (Fin n) (Fin K)`. -/
theorem optimalStiefelSolution_mem_semiUnitarySet {n K : ℕ} (hKn : K ≤ n)
    {U1 : Matrix (Fin n) (Fin n) ℂ} {U2 : Matrix (Fin K) (Fin K) ℂ}
    (hU1 : U1 ∈ Matrix.unitaryGroup (Fin n) ℂ) (hU2 : U2 ∈ Matrix.unitaryGroup (Fin K) ℂ) :
    optimalStiefelSolution U1 U2 hKn ∈ Matrix.semiUnitarySet (Fin n) (Fin K) :=
  stationarySolution_mem_semiUnitarySet hKn hU1 hU2 (optPermG1 hKn) (optPermG2 K)
    (isUnitPhaseVec_one K)

/-- The closed-form optimal solution `optimalStiefelSolution U1 U2 hKn` satisfies the Stiefel
stationarity equation `IsStationaryStiefel G1 G2`. -/
theorem optimalStiefelSolution_isStationaryStiefel {n K : ℕ} (hKn : K ≤ n)
    {U1 : Matrix (Fin n) (Fin n) ℂ} {U2 : Matrix (Fin K) (Fin K) ℂ}
    (hU1 : U1 ∈ Matrix.unitaryGroup (Fin n) ℂ) (hU2 : U2 ∈ Matrix.unitaryGroup (Fin K) ℂ)
    {G1 : Matrix (Fin n) (Fin n) ℂ} {G2 : Matrix (Fin K) (Fin K) ℂ}
    {lambda1 : Fin n → ℝ} {lambda2 : Fin K → ℝ}
    (hG1 : G1 = U1 * realDiag lambda1 * U1ᴴ) (hG2 : G2 = U2 * realDiag lambda2 * U2ᴴ) :
    IsStationaryStiefel G1 G2 (optimalStiefelSolution U1 U2 hKn) :=
  stationarySolution_isStationaryStiefel hKn hU1 hU2 hG1 hG2 (optPermG1 hKn) (optPermG2 K)
    (isUnitPhaseVec_one K)

/-- Objective value attained by `optimalStiefelSolution U1 U2 hKn`:
$\mathrm{Re}(\mathrm{tr}(\widecheck{\boldsymbol{G}}_1 \widetilde{\boldsymbol{U}}^{\mathrm{opt}}
\widecheck{\boldsymbol{G}}_2 (\widetilde{\boldsymbol{U}}^{\mathrm{opt}})^{\mathrm{H}})) =
\sum_{i=1}^K \check{\lambda}_{1, n - i} \check{\lambda}_{2, i}$. -/
theorem trace_optimalStiefelSolution {n K : ℕ} (hKn : K ≤ n)
    {U1 : Matrix (Fin n) (Fin n) ℂ} {U2 : Matrix (Fin K) (Fin K) ℂ}
    (hU1 : U1 ∈ Matrix.unitaryGroup (Fin n) ℂ) (hU2 : U2 ∈ Matrix.unitaryGroup (Fin K) ℂ)
    {G1 : Matrix (Fin n) (Fin n) ℂ} {G2 : Matrix (Fin K) (Fin K) ℂ}
    {lambda1 : Fin n → ℝ} {lambda2 : Fin K → ℝ}
    (hG1 : G1 = U1 * realDiag lambda1 * U1ᴴ) (hG2 : G2 = U2 * realDiag lambda2 * U2ᴴ) :
    (Matrix.trace (G1 * optimalStiefelSolution U1 U2 hKn * G2 *
        (optimalStiefelSolution U1 U2 hKn)ᴴ)).re =
      ∑ i : Fin K, lambda1 (Fin.rev (Fin.castLE hKn i)) * lambda2 i := by
  rw [optimalStiefelSolution_def,
    trace_stationarySolution hKn hU1 hU2 hG1 hG2 (optPermG1 hKn) (optPermG2 K)
      (isUnitPhaseVec_one K)]
  rfl

private theorem sum_ite_lt_eq_of_le {n r : ℕ} (hrn : r ≤ n) :
    ∑ i : Fin n, (if i.val < r then (1 : ℝ) else 0) = (r : ℝ) := by
  have hEq : r + (n - r) = n := Nat.add_sub_of_le hrn
  rw [← Equiv.sum_comp (finCongr hEq), Fin.sum_univ_add]
  have h1 : ∑ i : Fin r,
      (if ((finCongr hEq) (Fin.castAdd (n - r) i)).val < r then (1 : ℝ) else 0) = (r : ℝ) := by
    simp
  have h2 : ∑ i : Fin (n - r),
      (if ((finCongr hEq) (Fin.natAdd r i)).val < r then (1 : ℝ) else 0) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by simp
  rw [h1, h2, add_zero]

private theorem sum_fin_ite_lt_eq_sum_castLE {n K r : ℕ} (hKn : K ≤ n) (hrK : r ≤ K)
    (a : Fin n → ℝ) :
    ∑ i : Fin n, (if i.val < r then a i else 0) =
      ∑ j : Fin K, (if j.val < r then a (Fin.castLE hKn j) else 0) := by
  have hEq : K + (n - K) = n := Nat.add_sub_of_le hKn
  rw [← Equiv.sum_comp (finCongr hEq), Fin.sum_univ_add]
  have h2 : ∑ i : Fin (n - K), (if ((finCongr hEq) (Fin.natAdd K i)).val < r then
      a ((finCongr hEq) (Fin.natAdd K i)) else 0) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hnot : ¬ K + i.val < r := by omega
    simp [hnot]
  rw [h2, add_zero]; rfl

private theorem prefix_sum_le_weighted_sum {n K r : ℕ} (hKn : K ≤ n) (hrK : r ≤ K)
    {a : Fin n → ℝ} (ha_mono : Monotone a)
    {u : Fin n → ℝ} (hu_nonneg : ∀ i : Fin n, 0 ≤ u i) (hu_le_one : ∀ i : Fin n, u i ≤ 1)
    (hu_sum : ∑ i : Fin n, u i = (r : ℝ)) :
    ∑ j : Fin K, (if j.val < r then a (Fin.castLE hKn j) else 0) ≤ ∑ i : Fin n, a i * u i := by
  rw [← sum_fin_ite_lt_eq_sum_castLE hKn hrK a]
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · simp only [Nat.not_lt_zero, ↓reduceIte, Finset.sum_const_zero]
    have hu_zero : ∀ i ∈ Finset.univ, u i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hu_nonneg i).mp (by simpa using hu_sum)
    have hRHS : ∑ i : Fin n, a i * u i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by rw [hu_zero i hi, mul_zero]
    linarith
  · have hrn : r ≤ n := le_trans hrK hKn
    let p : Fin n := ⟨r - 1, by omega⟩
    let ind : Fin n → ℝ := fun i ↦ if i.val < r then 1 else 0
    have hind_sum : ∑ i : Fin n, ind i = (r : ℝ) := sum_ite_lt_eq_of_le hrn
    have hterm_nonneg : ∀ i : Fin n, 0 ≤ (a i - a p) * (u i - ind i) := fun i ↦ by
      by_cases hi : i.val < r
      · have hip : i ≤ p := Fin.le_def.mpr (by dsimp [p]; omega)
        have ha_le : a i - a p ≤ 0 := sub_nonpos.mpr (ha_mono hip)
        have hu_le : u i - ind i ≤ 0 := by
          dsimp [ind]; simp only [hi, ↓reduceIte]; linarith [hu_le_one i]
        exact mul_nonneg_of_nonpos_of_nonpos ha_le hu_le
      · have hpi : p ≤ i := Fin.le_def.mpr (by dsimp [p]; omega)
        have ha_ge : 0 ≤ a i - a p := sub_nonneg.mpr (ha_mono hpi)
        have hu_ge : 0 ≤ u i - ind i := by
          dsimp [ind]; simp only [hi, ↓reduceIte, sub_zero]; exact hu_nonneg i
        exact mul_nonneg ha_ge hu_ge
    have hsum_nonneg : 0 ≤ ∑ i : Fin n, (a i - a p) * (u i - ind i) :=
      Finset.sum_nonneg fun i _ ↦ hterm_nonneg i
    have hExpand : ∑ i : Fin n, (a i - a p) * (u i - ind i) =
        ∑ i : Fin n, a i * u i - ∑ i : Fin n, (if i.val < r then a i else 0) := by
      have h1 : ∀ i : Fin n, (a i - a p) * (u i - ind i) =
          a i * u i - a i * ind i - (a p * u i - a p * ind i) := fun _ ↦ by ring
      simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, hu_sum, hind_sum, sub_self, sub_zero]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp [ind]; by_cases hi : i.val < r <;> simp [hi]
    linarith

private theorem sum_mul_le_of_prefix_sum_le :
    ∀ (K : ℕ) (x y b : Fin K → ℝ),
      (∀ r : ℕ, r ≤ K → (∑ j : Fin K, if j.val < r then x j else 0) ≤
        ∑ j : Fin K, if j.val < r then y j else 0) →
      Antitone b → (∀ j : Fin K, 0 ≤ b j) → ∑ j : Fin K, x j * b j ≤ ∑ j : Fin K, y j * b j
  | 0, _, _, _, _, _, _ => by simp
  | K + 1, x, y, b, hPref, hb_anti, hb_nonneg => by
    let c : ℝ := b (Fin.last K)
    have hc_nonneg : 0 ≤ c := hb_nonneg (Fin.last K)
    let x' : Fin K → ℝ := fun j ↦ x (Fin.castSucc j)
    let y' : Fin K → ℝ := fun j ↦ y (Fin.castSucc j)
    let b' : Fin K → ℝ := fun j ↦ b (Fin.castSucc j) - c
    have hPref' : ∀ r : ℕ, r ≤ K → (∑ j : Fin K, if j.val < r then x' j else 0) ≤
        ∑ j : Fin K, if j.val < r then y' j else 0 := by
      intro r hrK
      have hnot : ¬ K < r := Nat.not_lt.mpr hrK
      have hL : (∑ j : Fin K, if j.val < r then x' j else 0) =
          ∑ j : Fin (K + 1), if j.val < r then x j else 0 := by
        rw [Fin.sum_univ_castSucc]; simp [x', hnot]
      have hR : (∑ j : Fin K, if j.val < r then y' j else 0) =
          ∑ j : Fin (K + 1), if j.val < r then y j else 0 := by
        rw [Fin.sum_univ_castSucc]; simp [y', hnot]
      rw [hL, hR]; exact hPref r (Nat.le_succ_of_le hrK)
    have hb'_anti : Antitone b' := fun i j hij ↦
      sub_le_sub_right (hb_anti (Fin.castSucc_le_castSucc_iff.mpr hij)) c
    have hb'_nonneg : ∀ j : Fin K, 0 ≤ b' j := fun j ↦
      sub_nonneg.mpr (hb_anti (Fin.le_last (Fin.castSucc j)))
    have hIH := sum_mul_le_of_prefix_sum_le K x' y' b' hPref' hb'_anti hb'_nonneg
    have hFull : ∑ j : Fin (K + 1), x j ≤ ∑ j : Fin (K + 1), y j := by
      have h := hPref (K + 1) le_rfl
      have hlt : ∀ j : Fin (K + 1), j.val < K + 1 := fun j ↦ j.isLt
      simpa only [hlt, ↓reduceIte] using h
    have hFull_c : (∑ j : Fin (K + 1), x j) * c ≤ (∑ j : Fin (K + 1), y j) * c :=
      mul_le_mul_of_nonneg_right hFull hc_nonneg
    have hDecomp : ∀ d : Fin (K + 1) → ℝ, ∑ j : Fin (K + 1), d j * b j =
        (∑ j : Fin K, d (Fin.castSucc j) * b' j) + (∑ j : Fin (K + 1), d j) * c := by
      intro d
      have hSplit : ∀ j : Fin (K + 1), d j * b j = d j * (b j - c) + d j * c := fun _ ↦ by ring
      simp_rw [hSplit]; rw [Finset.sum_add_distrib, ← Finset.sum_mul]; congr 1
      rw [Fin.sum_univ_castSucc]
      have hLast : d (Fin.last K) * (b (Fin.last K) - c) = 0 := by dsimp [c]; ring
      rw [hLast, add_zero]
    rw [hDecomp x, hDecomp y]; exact add_le_add hIH hFull_c

/-- Unconditional global optimality of `optimalStiefelSolution U1 U2 hKn` over the entire complex
Stiefel manifold `Matrix.semiUnitarySet (Fin n) (Fin K)` for positive semi-definite Hermitian
matrices $\widecheck{\boldsymbol{G}}_1 = \widecheck{\boldsymbol{U}}_1
\widecheck{\boldsymbol{\Lambda}}_1 \widecheck{\boldsymbol{U}}_1^{\mathrm{H}}$ and
$\widecheck{\boldsymbol{G}}_2 = \widecheck{\boldsymbol{U}}_2 \widecheck{\boldsymbol{\Lambda}}_2
\widecheck{\boldsymbol{U}}_2^{\mathrm{H}}$ with decreasing nonnegative eigenvalues. -/
theorem trace_optimalStiefelSolution_le_of_mem_semiUnitarySet {n K : ℕ} (hKn : K ≤ n)
    {U1 : Matrix (Fin n) (Fin n) ℂ} {U2 : Matrix (Fin K) (Fin K) ℂ}
    (hU1 : U1 ∈ Matrix.unitaryGroup (Fin n) ℂ) (hU2 : U2 ∈ Matrix.unitaryGroup (Fin K) ℂ)
    {G1 : Matrix (Fin n) (Fin n) ℂ} {G2 : Matrix (Fin K) (Fin K) ℂ}
    {lambda1 : Fin n → ℝ} {lambda2 : Fin K → ℝ}
    (hG1 : G1 = U1 * realDiag lambda1 * U1ᴴ) (hG2 : G2 = U2 * realDiag lambda2 * U2ᴴ)
    (h1_anti : Antitone lambda1) (h2_anti : Antitone lambda2)
    (h2_nonneg : ∀ j : Fin K, 0 ≤ lambda2 j)
    {U_tilde : Matrix (Fin n) (Fin K) ℂ}
    (hU_tilde : U_tilde ∈ Matrix.semiUnitarySet (Fin n) (Fin K)) :
    (Matrix.trace (G1 * optimalStiefelSolution U1 U2 hKn * G2 *
        (optimalStiefelSolution U1 U2 hKn)ᴴ)).re ≤
      (Matrix.trace (G1 * U_tilde * G2 * U_tildeᴴ)).re := by
  rw [trace_optimalStiefelSolution hKn hU1 hU2 hG1 hG2]
  let W : Matrix (Fin n) (Fin K) ℂ := U1ᴴ * U_tilde * U2
  have hW : W ∈ Matrix.semiUnitarySet (Fin n) (Fin K) :=
    mul_mem_semiUnitarySet_right_of_mem_unitaryGroup
      (mul_mem_semiUnitarySet_left_of_mem_unitaryGroup (conjTranspose_mem_unitaryGroup hU1)
        hU_tilde) hU2
  have hTrace_eq : (Matrix.trace (G1 * U_tilde * G2 * U_tildeᴴ)).re =
      ∑ i : Fin n, ∑ j : Fin K, lambda1 i * Complex.normSq (W i j) * lambda2 j := by
    have hCycle : Matrix.trace (G1 * U_tilde * G2 * U_tildeᴴ) =
        Matrix.trace (realDiag lambda1 * W * realDiag lambda2 * Wᴴ) := by
      have hU_tilde_eq : U_tilde = U1 * W * U2ᴴ := by
        dsimp [W]
        calc U_tilde = (U1 * U1ᴴ) * U_tilde * (U2 * U2ᴴ) := by
              rw [unitaryGroup_mul_conjTranspose_self hU1, unitaryGroup_mul_conjTranspose_self hU2,
                Matrix.one_mul, Matrix.mul_one]
          _ = U1 * (U1ᴴ * U_tilde * U2) * U2ᴴ := by simp only [Matrix.mul_assoc]
      calc Matrix.trace (G1 * U_tilde * G2 * U_tildeᴴ)
        _ = Matrix.trace (U1 * (realDiag lambda1 * (U1ᴴ * U1) * W * (U2ᴴ * U2) *
              realDiag lambda2 * (U2ᴴ * U2) * Wᴴ * U1ᴴ)) := by
          rw [hG1, hG2, hU_tilde_eq]
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
            Matrix.mul_assoc]
        _ = Matrix.trace (U1 * (realDiag lambda1 * W * realDiag lambda2 * Wᴴ * U1ᴴ)) := by
          rw [unitaryGroup_conjTranspose_mul_self hU1, unitaryGroup_conjTranspose_mul_self hU2]
          simp only [Matrix.mul_one, Matrix.mul_assoc]
        _ = Matrix.trace ((realDiag lambda1 * W * realDiag lambda2 * Wᴴ * U1ᴴ) * U1) :=
          Matrix.trace_mul_comm _ _
        _ = Matrix.trace (realDiag lambda1 * W * realDiag lambda2 * Wᴴ * (U1ᴴ * U1)) := by
          simp only [Matrix.mul_assoc]
        _ = Matrix.trace (realDiag lambda1 * W * realDiag lambda2 * Wᴴ) := by
          rw [unitaryGroup_conjTranspose_mul_self hU1, Matrix.mul_one]
    rw [hCycle, Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hEntry : (realDiag lambda1 * W * realDiag lambda2) i j =
        (lambda1 i : ℂ) * W i j * (lambda2 j : ℂ) := by
      rw [realDiag_def, realDiag_def, Matrix.mul_diagonal, Matrix.diagonal_mul]
    rw [hEntry, Matrix.conjTranspose_apply]
    have hTerm : ((lambda1 i : ℂ) * W i j * (lambda2 j : ℂ)) * star (W i j) =
        ((lambda1 i * Complex.normSq (W i j) * lambda2 j : ℝ) : ℂ) := by
      calc ((lambda1 i : ℂ) * W i j * (lambda2 j : ℂ)) * star (W i j)
        _ = (lambda1 i : ℂ) * (star (W i j) * W i j) * (lambda2 j : ℂ) := by ring
        _ = ((lambda1 i * Complex.normSq (W i j) * lambda2 j : ℝ) : ℂ) := by
          rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self]; push_cast; rfl
    rw [hTerm, Complex.ofReal_re]
  rw [hTrace_eq]
  let a : Fin n → ℝ := lambda1 ∘ optPerm n
  have ha_mono : Monotone a := monotone_comp_optPerm h1_anti
  let S : Fin n → Fin K → ℝ := fun i j ↦ Complex.normSq (W (optPerm n i) j)
  have hReindex : (∑ i : Fin n, ∑ j : Fin K, lambda1 i * Complex.normSq (W i j) * lambda2 j) =
      ∑ j : Fin K, (∑ i : Fin n, a i * S i j) * lambda2 j := by
    rw [← Equiv.sum_comp (optPerm n), Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ by rw [Finset.sum_mul]; rfl
  rw [hReindex]
  let x : Fin K → ℝ := fun j ↦ a (Fin.castLE hKn j)
  let y : Fin K → ℝ := fun j ↦ ∑ i : Fin n, a i * S i j
  refine sum_mul_le_of_prefix_sum_le K x y lambda2 ?_ h2_anti h2_nonneg
  intro r hrK
  let u : Fin n → ℝ := fun i ↦ ∑ j : Fin K, if j.val < r then S i j else 0
  have hu_nonneg : ∀ i : Fin n, 0 ≤ u i := fun i ↦
    Finset.sum_nonneg fun j _ ↦ by split_ifs <;> simp [S, Complex.normSq_nonneg]
  have hu_le_one : ∀ i : Fin n, u i ≤ 1 := fun i ↦
    (Finset.sum_le_sum fun j _ ↦ by split_ifs <;> simp [S, Complex.normSq_nonneg]).trans
      (sum_normSq_row_le_one_of_mem_semiUnitarySet hW (optPerm n i))
  have hu_sum : ∑ i : Fin n, u i = (r : ℝ) := by
    dsimp [u]; rw [Finset.sum_comm]
    have hCol : ∀ j : Fin K, ∑ i : Fin n, S i j = 1 := fun j ↦
      (Equiv.sum_comp (optPerm n) (fun i ↦ Complex.normSq (W i j))).trans
        (sum_normSq_col_of_mem_semiUnitarySet hW j)
    have h1 : (∑ j : Fin K, ∑ i : Fin n, if j.val < r then S i j else 0) =
        ∑ j : Fin K, if j.val < r then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun j _ ↦ by by_cases hj : j.val < r <;> simp [hj, hCol j]
    rw [h1]; exact sum_ite_lt_eq_of_le hrK
  have hRHS_eq : (∑ j : Fin K, if j.val < r then y j else 0) = ∑ i : Fin n, a i * u i := by
    dsimp [y, u]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ by by_cases hj : j.val < r <;> simp [hj]
  rw [hRHS_eq]
  exact prefix_sum_le_weighted_sum hKn hrK ha_mono hu_nonneg hu_le_one hu_sum

/-- Global optimality of `optimalStiefelSolution U1 U2 hKn` over all stationary solutions
`stationarySolution U1 U2 π1 π2 φ`. -/
theorem trace_optimalStiefelSolution_le_stationarySolution {n K : ℕ} (hKn : K ≤ n)
    {U1 : Matrix (Fin n) (Fin n) ℂ} {U2 : Matrix (Fin K) (Fin K) ℂ}
    (hU1 : U1 ∈ Matrix.unitaryGroup (Fin n) ℂ) (hU2 : U2 ∈ Matrix.unitaryGroup (Fin K) ℂ)
    {G1 : Matrix (Fin n) (Fin n) ℂ} {G2 : Matrix (Fin K) (Fin K) ℂ}
    {lambda1 : Fin n → ℝ} {lambda2 : Fin K → ℝ}
    (hG1 : G1 = U1 * realDiag lambda1 * U1ᴴ) (hG2 : G2 = U2 * realDiag lambda2 * U2ᴴ)
    (h1_anti : Antitone lambda1) (h2_anti : Antitone lambda2)
    (h2_nonneg : ∀ j : Fin K, 0 ≤ lambda2 j)
    (π1 : Equiv.Perm (Fin n)) (π2 : Equiv.Perm (Fin K))
    {φ : Fin K → ℂ} (hφ : IsUnitPhaseVec φ) :
    (Matrix.trace (G1 * optimalStiefelSolution U1 U2 hKn * G2 *
        (optimalStiefelSolution U1 U2 hKn)ᴴ)).re ≤
      (Matrix.trace (G1 * stationarySolution U1 U2 π1 π2 φ * G2 *
        (stationarySolution U1 U2 π1 π2 φ)ᴴ)).re :=
  trace_optimalStiefelSolution_le_of_mem_semiUnitarySet hKn hU1 hU2 hG1 hG2 h1_anti h2_anti
    h2_nonneg (stationarySolution_mem_semiUnitarySet hKn hU1 hU2 π1 π2 hφ)

/-- Direct eigenvalue sum inequality showing that `optimalStiefelSolution` minimizes
$\sum_{i=1}^K \check{\lambda}_{1,\pi_1(i)} \check{\lambda}_{2,\pi_2(i)}$ over all permutations
$\pi_1 \in S_n$ and $\pi_2 \in S_K$. -/
theorem sum_eigenvalues_optimal_le {n K : ℕ} (hKn : K ≤ n)
    {lambda1 : Fin n → ℝ} {lambda2 : Fin K → ℝ}
    (h1_anti : Antitone lambda1) (h2_anti : Antitone lambda2)
    (h2_nonneg : ∀ j : Fin K, 0 ≤ lambda2 j)
    (π1 : Equiv.Perm (Fin n)) (π2 : Equiv.Perm (Fin K)) :
    ∑ i : Fin K, lambda1 (Fin.rev (Fin.castLE hKn i)) * lambda2 i ≤
      ∑ i : Fin K, lambda1 (π1 (Fin.castLE hKn i)) * lambda2 (π2 i) := by
  have h1 : realDiag lambda1 = (1 : Matrix (Fin n) (Fin n) ℂ) * realDiag lambda1 * 1ᴴ := by simp
  have h2 : realDiag lambda2 = (1 : Matrix (Fin K) (Fin K) ℂ) * realDiag lambda2 * 1ᴴ := by simp
  have h := trace_optimalStiefelSolution_le_stationarySolution hKn
    (Submonoid.one_mem (Matrix.unitaryGroup (Fin n) ℂ))
    (Submonoid.one_mem (Matrix.unitaryGroup (Fin K) ℂ))
    h1 h2 h1_anti h2_anti h2_nonneg π1 π2 (isUnitPhaseVec_one K)
  rwa [trace_optimalStiefelSolution hKn (Submonoid.one_mem _) (Submonoid.one_mem _) h1 h2,
    trace_stationarySolution hKn (Submonoid.one_mem _) (Submonoid.one_mem _) h1 h2 π1 π2
      (isUnitPhaseVec_one K)] at h

/-- Complete global optimality theorem for the RRTx processing power minimization problem
(Eq. (17)): `optimalStiefelSolution U1 U2 hKM` belongs to `Matrix.semiUnitarySet`, satisfies the
Stiefel stationarity equation, attains squared Frobenius norm
$\sum_{i=1}^K \check{\lambda}_{1, M - K - i} \check{\lambda}_{2, i}$, and minimizes
$\|\boldsymbol{\Theta}_{\mathrm{s}}(\widetilde{\boldsymbol{U}})\|_{\mathrm{F}}^2$ over all
$\widetilde{\boldsymbol{U}} \in \mathcal{S}(M - K, K)$. -/
theorem frobenius_norm_sq_thetaSU_optimalStiefelSolution_le {M K : ℕ} (hKM : K ≤ M - K)
    (H1 U0 : Matrix (Fin M) (Fin M) ℂ) (H2_pinv : Matrix (Fin K) (Fin M) ℂ) (beta : ℝ)
    (lambda0 : Fin K → ℝ) (V0 : Matrix (Fin K) (Fin K) ℂ)
    {U1 : Matrix (Fin (M - K)) (Fin (M - K)) ℂ} {U2 : Matrix (Fin K) (Fin K) ℂ}
    (hU1 : U1 ∈ Matrix.unitaryGroup (Fin (M - K)) ℂ) (hU2 : U2 ∈ Matrix.unitaryGroup (Fin K) ℂ)
    {lambda1 : Fin (M - K) → ℝ} {lambda2 : Fin K → ℝ}
    (hG1 : checkG1 (checkH1 (K := K) H1 U0) = U1 * realDiag lambda1 * U1ᴴ)
    (hG2 : checkG2 (checkH2 beta lambda0 V0 H2_pinv) = U2 * realDiag lambda2 * U2ᴴ)
    (h1_anti : Antitone lambda1) (h2_anti : Antitone lambda2)
    (h2_nonneg : ∀ j : Fin K, 0 ≤ lambda2 j)
    {U_tilde : Matrix (Fin (M - K)) (Fin K) ℂ}
    (hU_tilde : U_tilde ∈ Matrix.semiUnitarySet (Fin (M - K)) (Fin K)) :
    optimalStiefelSolution U1 U2 hKM ∈ Matrix.semiUnitarySet (Fin (M - K)) (Fin K) ∧
      IsStationaryStiefel (checkG1 (checkH1 (K := K) H1 U0))
        (checkG2 (checkH2 beta lambda0 V0 H2_pinv)) (optimalStiefelSolution U1 U2 hKM) ∧
      ‖thetaSU H1 U0 H2_pinv beta lambda0 V0 (optimalStiefelSolution U1 U2 hKM)‖ ^ 2 =
        ∑ i : Fin K, lambda1 (Fin.rev (Fin.castLE hKM i)) * lambda2 i ∧
      ‖thetaSU H1 U0 H2_pinv beta lambda0 V0 (optimalStiefelSolution U1 U2 hKM)‖ ^ 2 ≤
        ‖thetaSU H1 U0 H2_pinv beta lambda0 V0 U_tilde‖ ^ 2 := by
  refine ⟨optimalStiefelSolution_mem_semiUnitarySet hKM hU1 hU2,
    optimalStiefelSolution_isStationaryStiefel hKM hU1 hU2 hG1 hG2, ?_, ?_⟩
  · rw [frobenius_norm_sq_thetaSU_eq_re_trace_checkG,
      trace_optimalStiefelSolution hKM hU1 hU2 hG1 hG2]
  · rw [frobenius_norm_sq_thetaSU_eq_re_trace_checkG,
      frobenius_norm_sq_thetaSU_eq_re_trace_checkG]
    exact trace_optimalStiefelSolution_le_of_mem_semiUnitarySet hKM hU1 hU2 hG1 hG2
      h1_anti h2_anti h2_nonneg hU_tilde

/-- Joint space-time ISI channel orthogonalization and global RRTx processing power minimization
theorem for an explicit SVD of $\boldsymbol{H}_0$ and eigendecompositions of
$\widecheck{\boldsymbol{G}}_1, \widecheck{\boldsymbol{G}}_2$. -/
theorem isiChannelMatrix_orth_and_frobenius_norm_sq_optimalStiefelSolution {T M K : ℕ}
    (hKM : K ≤ M - K) (H1 U0 : Matrix (Fin M) (Fin M) ℂ)
    (H2 : Matrix (Fin M) (Fin K) ℂ) (H2_pinv : Matrix (Fin K) (Fin M) ℂ)
    (beta : ℝ) (lambda0 : Fin K → ℝ) (V0 : Matrix (Fin K) (Fin K) ℂ)
    (hU0 : U0 ∈ Matrix.unitaryGroup (Fin M) ℂ) (hV0 : V0 ∈ Matrix.unitaryGroup (Fin K) ℂ)
    (hH1 : IsUnit H1.det) (hH2 : H2_pinv * H2 = 1)
    (h_nonneg : ∀ i : Fin K, 0 ≤ lambda0 i) (h_beta : ∀ i : Fin K, lambda0 i ≤ beta)
    {U1 : Matrix (Fin (M - K)) (Fin (M - K)) ℂ} {U2 : Matrix (Fin K) (Fin K) ℂ}
    (hU1 : U1 ∈ Matrix.unitaryGroup (Fin (M - K)) ℂ) (hU2 : U2 ∈ Matrix.unitaryGroup (Fin K) ℂ)
    {lambda1 : Fin (M - K) → ℝ} {lambda2 : Fin K → ℝ}
    (hG1 : checkG1 (checkH1 (K := K) H1 U0) = U1 * realDiag lambda1 * U1ᴴ)
    (hG2 : checkG2 (checkH2 beta lambda0 V0 H2_pinv) = U2 * realDiag lambda2 * U2ᴴ)
    (h1_anti : Antitone lambda1) (h2_anti : Antitone lambda2)
    (h2_nonneg : ∀ j : Fin K, 0 ≤ lambda2 j) :
    let U_opt := optimalStiefelSolution U1 U2 hKM
    let H0 := directChannelFromSVD U0 lambda0 V0
    let Theta_opt := thetaSU H1 U0 H2_pinv beta lambda0 V0 U_opt
    let H_tilde_opt := rrtxAggregateChannel H1 Theta_opt H2
    U_opt ∈ Matrix.semiUnitarySet (Fin (M - K)) (Fin K) ∧
      IsStationaryStiefel (checkG1 (checkH1 (K := K) H1 U0))
        (checkG2 (checkH2 beta lambda0 V0 H2_pinv)) U_opt ∧
      (isiChannelMatrix (T := T) H0 H_tilde_opt)ᴴ * isiChannelMatrix (T := T) H0 H_tilde_opt =
        (beta : ℂ) • 1 ∧
      ‖Theta_opt‖ ^ 2 = ∑ i : Fin K, lambda1 (Fin.rev (Fin.castLE hKM i)) * lambda2 i ∧
      ∀ U_tilde : Matrix (Fin (M - K)) (Fin K) ℂ,
        U_tilde ∈ Matrix.semiUnitarySet (Fin (M - K)) (Fin K) →
        ‖Theta_opt‖ ^ 2 ≤ ‖thetaSU H1 U0 H2_pinv beta lambda0 V0 U_tilde‖ ^ 2 := by
  intro U_opt H0 Theta_opt H_tilde_opt
  have hK_le_M : K ≤ M := by omega
  have hU_opt : U_opt ∈ Matrix.semiUnitarySet (Fin (M - K)) (Fin K) :=
    optimalStiefelSolution_mem_semiUnitarySet hKM hU1 hU2
  have hOrth := isiChannelMatrix_orth_thetaSU (T := T) hK_le_M H1 U0 H2 H2_pinv
    beta lambda0 V0 U_opt hU0 hV0 hH1 hH2 h_nonneg h_beta hU_opt
  refine ⟨hU_opt, optimalStiefelSolution_isStationaryStiefel hKM hU1 hU2 hG1 hG2, hOrth.2.2, ?_,
    fun U_tilde hU_tilde ↦ (frobenius_norm_sq_thetaSU_optimalStiefelSolution_le hKM H1 U0 H2_pinv
      beta lambda0 V0 hU1 hU2 hG1 hG2 h1_anti h2_anti h2_nonneg hU_tilde).2.2.2⟩
  rw [frobenius_norm_sq_thetaSU_eq_re_trace_checkG,
    trace_optimalStiefelSolution hKM hU1 hU2 hG1 hG2]

/-- End-to-end P-LIS channel orthogonalization and global RRTx power minimization theorem on raw
channel matrices $(\boldsymbol{H}_0, \boldsymbol{H}_1, \boldsymbol{H}_2)$: under $2K \le M$,
full-rank $\boldsymbol{H}_1$ (`IsUnit H1.det`), full-column-rank $\boldsymbol{H}_2$
(`Function.Injective H2.mulVec`), and $\lambda_{0,\max} \le \beta$, there exist an SVD
$(\boldsymbol{U}_0, \boldsymbol{V}_0)$ of $\boldsymbol{H}_0$ and a closed-form optimal
$\widetilde{\boldsymbol{U}}^{\mathrm{opt}} \in \mathcal{S}(M - K, K)$ (`Matrix.semiUnitarySet`)
such that the resulting canonical Moore-Penrose (`Matrix.pinv`) RRTx processing matrix
$\boldsymbol{\Theta}^{\mathrm{opt}} = \boldsymbol{\Theta}_{\mathrm{s}}
(\widetilde{\boldsymbol{U}}^{\mathrm{opt}})$ simultaneously satisfies exact space-time ISI
orthogonality $\boldsymbol{\mathcal{H}}^{\mathrm{H}} \boldsymbol{\mathcal{H}} = \beta
\mathbf{I}_{TK}$, Stiefel stationarity, and global optimality over all
$\widetilde{\boldsymbol{U}} \in \mathcal{S}(M - K, K)$ and all left inverses $\boldsymbol{L}$ of
$\boldsymbol{H}_2$. -/
theorem plis_orthogonalization_and_power_minimization {T M K : ℕ}
    (h2KM : 2 * K ≤ M) (H0 : Matrix (Fin M) (Fin K) ℂ)
    (H1 : Matrix (Fin M) (Fin M) ℂ) (H2 : Matrix (Fin M) (Fin K) ℂ) (beta : ℝ)
    (hH1 : IsUnit H1.det) (hH2 : Function.Injective H2.mulVec)
    (h_beta : ∀ i : Fin K, orderedEigenvalues (Matrix.isHermitian_conjTranspose_mul_self H0) i ≤
      beta) :
    let lambda0 := orderedEigenvalues (Matrix.isHermitian_conjTranspose_mul_self H0)
    ∃ (U0 : Matrix (Fin M) (Fin M) ℂ) (V0 : Matrix (Fin K) (Fin K) ℂ)
      (U_opt : Matrix (Fin (M - K)) (Fin K) ℂ),
      U0 ∈ Matrix.unitaryGroup (Fin M) ℂ ∧
      V0 ∈ Matrix.unitaryGroup (Fin K) ℂ ∧
      H0 = directChannelFromSVD U0 lambda0 V0 ∧
      U_opt ∈ Matrix.semiUnitarySet (Fin (M - K)) (Fin K) ∧
      IsStationaryStiefel (checkG1 (checkH1 (K := K) H1 U0))
        (checkG2 (checkH2 beta lambda0 V0 H2.pinv)) U_opt ∧
      (isiChannelMatrix (T := T) H0
        (rrtxAggregateChannel H1
          (thetaSU H1 U0 H2.pinv beta lambda0 V0 U_opt) H2))ᴴ *
        isiChannelMatrix (T := T) H0
          (rrtxAggregateChannel H1
            (thetaSU H1 U0 H2.pinv beta lambda0 V0 U_opt) H2) =
        (beta : ℂ) • 1 ∧
      ∀ (L : Matrix (Fin K) (Fin M) ℂ) (U_tilde : Matrix (Fin (M - K)) (Fin K) ℂ),
        L * H2 = 1 → U_tilde ∈ Matrix.semiUnitarySet (Fin (M - K)) (Fin K) →
        ‖thetaSU H1 U0 H2.pinv beta lambda0 V0 U_opt‖ ^ 2 ≤
          ‖thetaSU H1 U0 L beta lambda0 V0 U_tilde‖ ^ 2 := by
  intro lambda0
  have hK_le_M : K ≤ M := by omega
  have hK_le_MK : K ≤ M - K := by omega
  obtain ⟨U0, V0, hU0, hV0, hNonneg, _, hH0_svd⟩ := exists_complex_svd hK_le_M H0
  have hH0_eq : H0 = directChannelFromSVD U0 lambda0 V0 := by
    rw [directChannelFromSVD_def]
    exact hH0_svd
  let G1 := checkG1 (checkH1 (K := K) H1 U0)
  let G2 := checkG2 (checkH2 beta lambda0 V0 H2.pinv)
  have hG1_pd : G1.PosDef := checkG1_posDef hK_le_M H1 U0 hH1 hU0
  have hG2_psd : G2.PosSemidef := checkG2_posSemidef beta lambda0 V0 H2.pinv
  let U1 := orderedEigenvectorUnitary hG1_pd.isHermitian
  let U2 := orderedEigenvectorUnitary hG2_psd.isHermitian
  let lambda1 := orderedEigenvalues hG1_pd.isHermitian
  let lambda2 := orderedEigenvalues hG2_psd.isHermitian
  have hU1 : U1 ∈ Matrix.unitaryGroup (Fin (M - K)) ℂ :=
    orderedEigenvectorUnitary_mem_unitaryGroup hG1_pd.isHermitian
  have hU2 : U2 ∈ Matrix.unitaryGroup (Fin K) ℂ :=
    orderedEigenvectorUnitary_mem_unitaryGroup hG2_psd.isHermitian
  have hG1_spec : G1 = U1 * realDiag lambda1 * U1ᴴ := spectral_theorem_antitone hG1_pd.isHermitian
  have hG2_spec : G2 = U2 * realDiag lambda2 * U2ᴴ := spectral_theorem_antitone hG2_psd.isHermitian
  have h1_anti : Antitone lambda1 := orderedEigenvalues_antitone hG1_pd.isHermitian
  have h2_anti : Antitone lambda2 := orderedEigenvalues_antitone hG2_psd.isHermitian
  have h2_nonneg : ∀ j : Fin K, 0 ≤ lambda2 j := orderedEigenvalues_nonneg_of_posSemidef hG2_psd
  have hMP : H2.pinv * H2 = 1 := pinv_mul_self_of_injective H2 hH2
  let U_opt := optimalStiefelSolution U1 U2 hK_le_MK
  have hMain := isiChannelMatrix_orth_and_frobenius_norm_sq_optimalStiefelSolution (T := T) hK_le_MK
    H1 U0 H2 H2.pinv beta lambda0 V0 hU0 hV0 hH1 hMP hNonneg h_beta
    hU1 hU2 hG1_spec hG2_spec h1_anti h2_anti h2_nonneg
  refine ⟨U0, V0, U_opt, hU0, hV0, hH0_eq, hMain.1, hMain.2.1, ?_, ?_⟩
  · rw [hH0_eq]
    exact hMain.2.2.1
  · intro L U_tilde hL hUt
    calc ‖thetaSU H1 U0 H2.pinv beta lambda0 V0 U_opt‖ ^ 2
      _ ≤ ‖thetaSU H1 U0 H2.pinv beta lambda0 V0 U_tilde‖ ^ 2 :=
        hMain.2.2.2.2 U_tilde hUt
      _ ≤ ‖thetaSU H1 U0 L beta lambda0 V0 U_tilde‖ ^ 2 :=
        frobenius_norm_sq_thetaSU_pinv_le H1 U0 H2 L beta lambda0 V0 U_tilde hH2 hL

/-! ### Part 4: Concrete Non-Degenerate Intended-Domain P-LIS Benchmarks -/

/-- Direct-channel eigenvalue profile $\lambda_0 = (1, 2)$ for $K = 2$ UEs. -/
def benchmarkLambda0 : Fin 2 → ℝ := ![1, 2]

/-- Direct-channel eigenvalues in `benchmarkLambda0` are strictly positive. -/
theorem benchmarkLambda0_pos (i : Fin 2) : 0 < benchmarkLambda0 i := by
  fin_cases i <;> norm_num [benchmarkLambda0]

/-- Direct-channel eigenvalues in `benchmarkLambda0` are strictly below $3$. -/
theorem benchmarkLambda0_lt_three (i : Fin 2) : benchmarkLambda0 i < 3 := by
  fin_cases i <;> norm_num [benchmarkLambda0]

/-- Full-column-rank $4 \times 2$ LP-Rx channel matrix for the $M = 4$, $K = 2$ benchmark. -/
def benchmarkH2 : Matrix (Fin 4) (Fin 2) ℂ :=
  stackVert (1 : Matrix (Fin 2) (Fin 2) ℂ) (0 : Matrix (Fin (4 - 2)) (Fin 2) ℂ)

/-- Non-degenerate $M = 4$, $K = 2$, $T = 2$ P-LIS orthogonalization benchmark witness. -/
theorem benchmark_isiChannelMatrix_orth :
    let U0 : Matrix (Fin 4) (Fin 4) ℂ := 1
    let V0 : Matrix (Fin 2) (Fin 2) ℂ := 1
    let H1 : Matrix (Fin 4) (Fin 4) ℂ := 1
    let H2_pinv : Matrix (Fin 2) (Fin 4) ℂ := benchmarkH2.pinv
    let U_tilde : Matrix (Fin (4 - 2)) (Fin 2) ℂ := 1
    let H0 := directChannelFromSVD U0 benchmarkLambda0 V0
    let Theta := thetaSU H1 U0 H2_pinv 3 benchmarkLambda0 V0 U_tilde
    let H_tilde := rrtxAggregateChannel H1 Theta benchmarkH2
    H0 ≠ 0 ∧ H_tilde ≠ 0 ∧
      isiCrossZ H0 H_tilde = 0 ∧
      spatialGramG H0 H_tilde = (3 : ℂ) • 1 ∧
      (isiChannelMatrix (T := 2) H0 H_tilde)ᴴ * isiChannelMatrix (T := 2) H0 H_tilde =
        (3 : ℂ) • 1 := by
  intro U0 V0 H1 H2_pinv U_tilde H0 Theta H_tilde
  have hH2_semi : benchmarkH2 ∈ Matrix.semiUnitarySet (Fin 4) (Fin 2) :=
    stackVert_one_zero_mem_semiUnitarySet (by decide : 2 ≤ 4)
  have hH2_inj : Function.Injective benchmarkH2.mulVec :=
    mulVecLin_injective_of_mem_semiUnitarySet hH2_semi
  have hMP : H2_pinv * benchmarkH2 = 1 := pinv_mul_self_of_injective benchmarkH2 hH2_inj
  have hH1 : IsUnit H1.det := by simp [H1]
  have hOrth :=
    isiChannelMatrix_orth_thetaSU (T := 2) (by decide : 2 ≤ 4)
      H1 U0 benchmarkH2 H2_pinv 3 benchmarkLambda0 V0 U_tilde
      (Submonoid.one_mem _) (Submonoid.one_mem _) hH1 hMP
      (fun i ↦ le_of_lt (benchmarkLambda0_pos i)) (fun i ↦ le_of_lt (benchmarkLambda0_lt_three i))
      (one_mem_semiUnitarySet (Fin (4 - 2)))
  have hH0_ne : H0 ≠ 0 := by
    intro hZero
    have hGram := directChannelFromSVD_conjTranspose_mul_self (by decide : 2 ≤ 4) U0
      benchmarkLambda0 V0 (Submonoid.one_mem _) (fun i ↦ le_of_lt (benchmarkLambda0_pos i))
    rw [show directChannelFromSVD U0 benchmarkLambda0 V0 = H0 from rfl, hZero,
      Matrix.mul_zero] at hGram
    have h00 := congrFun (congrFun hGram 0) 0
    simp [V0, realDiag_def, benchmarkLambda0] at h00
  have hHt_ne : H_tilde ≠ 0 := by
    intro hZero
    have hHt_eq := rrtxAggregateChannel_thetaSU H1 U0 benchmarkH2 H2_pinv 3 benchmarkLambda0 V0
      U_tilde hH1 hMP
    have hGram : H_tildeᴴ * H_tilde =
        (matrixB 3 benchmarkLambda0 V0 U_tilde)ᴴ * matrixB 3 benchmarkLambda0 V0 U_tilde := by
      rw [show H_tilde = tildeHNull U0 (matrixB 3 benchmarkLambda0 V0 U_tilde) from hHt_eq,
        tildeHNull_conjTranspose_mul_self (by decide : 2 ≤ 4) U0 _ (Submonoid.one_mem _)]
    rw [matrixB_conjTranspose_mul_self_eq_V0 3 benchmarkLambda0 V0 U_tilde
      (fun i ↦ le_of_lt (benchmarkLambda0_lt_three i)) (one_mem_semiUnitarySet (Fin (4 - 2))),
      hZero, Matrix.mul_zero] at hGram
    have h00 := congrFun (congrFun hGram 0) 0
    simp [V0, realDiag_def, benchmarkLambda0] at h00
    norm_num at h00
  exact ⟨hH0_ne, hHt_ne, hOrth.1, hOrth.2.1, hOrth.2.2⟩

/-- Non-degenerate Section IV P-LIS benchmark ($M = 5$, $K = 2$, $T = 2$, so $M - K = 3 > K = 2$)
with non-identity $\boldsymbol{H}_1 = \mathrm{diag}(1, 1, 1, 2, 3)$, distinct positive
direct-channel eigenvalues $\lambda_0 = (1, 2)$, target gain $\beta = 4$, and distinct positive
eigenvalues $(1, 1/4, 1/9)$ of $\widecheck{\boldsymbol{G}}_1$ and $(3, 2)$ of
$\widecheck{\boldsymbol{G}}_2$: jointly verifies all hypotheses of Section III, Lemma 1, Lemma 2,
and global power minimization, showing that `optimalStiefelSolution` attains squared Frobenius norm
$5/6$ and strictly beats the naive identity pairing ($7/2$). -/
theorem benchmark_power_minimization :
    let H1 : Matrix (Fin 5) (Fin 5) ℂ := realDiag ![1, 1, 1, 2, 3]
    let H2 : Matrix (Fin 5) (Fin 2) ℂ :=
      stackVert (1 : Matrix (Fin 2) (Fin 2) ℂ) (0 : Matrix (Fin (5 - 2)) (Fin 2) ℂ)
    let U0 : Matrix (Fin 5) (Fin 5) ℂ := 1
    let V0 : Matrix (Fin 2) (Fin 2) ℂ := 1
    let lambda1 : Fin (5 - 2) → ℝ := ![1, (1 : ℝ) / 4, (1 : ℝ) / 9]
    let lambda2 : Fin 2 → ℝ := ![3, 2]
    let G1 := checkG1 (checkH1 (K := 2) H1 U0)
    let G2 := checkG2 (checkH2 4 benchmarkLambda0 V0 H2.pinv)
    let U_opt := optimalStiefelSolution (1 : Matrix (Fin (5 - 2)) (Fin (5 - 2)) ℂ)
      (1 : Matrix (Fin 2) (Fin 2) ℂ) (by decide : 2 ≤ 5 - 2)
    let U_naive : Matrix (Fin (5 - 2)) (Fin 2) ℂ :=
      stackVert (1 : Matrix (Fin 2) (Fin 2) ℂ) (0 : Matrix (Fin ((5 - 2) - 2)) (Fin 2) ℂ)
    G1.PosDef ∧ G2.PosDef ∧
      Function.Injective lambda1 ∧ Function.Injective lambda2 ∧
      Antitone lambda1 ∧ Antitone lambda2 ∧
      U_opt ∈ Matrix.semiUnitarySet (Fin (5 - 2)) (Fin 2) ∧ IsStationaryStiefel G1 G2 U_opt ∧
      (isiChannelMatrix (T := 2) (directChannelFromSVD U0 benchmarkLambda0 V0)
        (rrtxAggregateChannel H1
          (thetaSU H1 U0 H2.pinv 4 benchmarkLambda0 V0 U_opt) H2))ᴴ *
        isiChannelMatrix (T := 2) (directChannelFromSVD U0 benchmarkLambda0 V0)
          (rrtxAggregateChannel H1
            (thetaSU H1 U0 H2.pinv 4 benchmarkLambda0 V0 U_opt) H2) =
        (4 : ℂ) • 1 ∧
      ‖thetaSU H1 U0 H2.pinv 4 benchmarkLambda0 V0 U_opt‖ ^ 2 = (5 : ℝ) / 6 ∧
      ‖thetaSU H1 U0 H2.pinv 4 benchmarkLambda0 V0 U_opt‖ ^ 2 <
        ‖thetaSU H1 U0 H2.pinv 4 benchmarkLambda0 V0 U_naive‖ ^ 2 := by
  intro H1 H2 U0 V0 lambda1 lambda2 G1 G2 U_opt U_naive
  have hH1_det : IsUnit H1.det := by
    rw [isUnit_iff_ne_zero]
    simp [H1, realDiag_def, Matrix.det_diagonal, Fin.prod_univ_five]
  have hH1_inv : H1⁻¹ = realDiag ![1, 1, 1, (1 : ℝ) / 2, (1 : ℝ) / 3] := by
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;> simp [H1, realDiag_def]
  have hH2_semi : H2 ∈ Matrix.semiUnitarySet (Fin 5) (Fin 2) :=
    stackVert_one_zero_mem_semiUnitarySet (by decide : 2 ≤ 5)
  have hH2_inj : Function.Injective H2.mulVec :=
    mulVecLin_injective_of_mem_semiUnitarySet hH2_semi
  have hH2_gram : H2ᴴ * H2 = 1 := Matrix.mem_semiUnitarySet_iff.mp hH2_semi
  have hMP_eq : H2.pinv = H2ᴴ := by
    have h1inv : (1 : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ = 1 := Matrix.inv_eq_right_inv (Matrix.one_mul 1)
    rw [Matrix.pinv_eq_of_mulVec_injective hH2_inj, hH2_gram, h1inv, Matrix.one_mul]
  have hMP : H2.pinv * H2 = 1 := pinv_mul_self_of_injective H2 hH2_inj
  have hLt4 : ∀ i : Fin 2, benchmarkLambda0 i < 4 := by
    intro i; fin_cases i <;> norm_num [benchmarkLambda0]
  have hG1_pd : G1.PosDef := checkG1_posDef (by decide : 2 ≤ 5) H1 U0 hH1_det (Submonoid.one_mem _)
  have hG2_pd : G2.PosDef :=
    checkG2_posDef 4 benchmarkLambda0 V0 H2 hH2_inj (Submonoid.one_mem _) hLt4
  have hG1_spec : G1 = (1 : Matrix (Fin (5 - 2)) (Fin (5 - 2)) ℂ) * realDiag lambda1 * 1ᴴ := by
    simp only [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    ext i j
    simp only [G1, checkG1_def, checkH1_def, hH1_inv, U0, Matrix.mul_one]
    fin_cases i <;> fin_cases j <;>
      simp [realDiag_def, stackVert_apply, Matrix.mul_apply, Fin.sum_univ_five, lambda1,
        Matrix.one_apply] <;>
      norm_num
  have hG2_spec : G2 = (1 : Matrix (Fin 2) (Fin 2) ℂ) * realDiag lambda2 * 1ᴴ := by
    simp only [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    have hH2_pinv_mul : H2.pinv * H2.pinvᴴ = 1 := by
      rw [hMP_eq, Matrix.conjTranspose_conjTranspose, hH2_gram]
    have hG2_eq : G2 = (4 : ℂ) • 1 - realDiag benchmarkLambda0 := by
      calc G2
        _ = sqrtBetaSubLambda0 4 benchmarkLambda0 * V0ᴴ *
              (H2.pinv * H2.pinvᴴ) * V0 *
              (sqrtBetaSubLambda0 4 benchmarkLambda0)ᴴ := by
            simp only [G2, checkG2_def, checkH2_def, Matrix.conjTranspose_mul,
              Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        _ = sqrtBetaSubLambda0 4 benchmarkLambda0 * sqrtBetaSubLambda0 4 benchmarkLambda0 := by
            rw [hH2_pinv_mul, Matrix.mul_one]
            simp [V0]
        _ = (4 : ℂ) • 1 - realDiag benchmarkLambda0 :=
            sqrtBetaSubLambda0_mul_self 4 benchmarkLambda0 (fun i ↦ le_of_lt (hLt4 i))
    rw [hG2_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [realDiag_def, benchmarkLambda0, lambda2] <;> norm_num
  have hinj1 : Function.Injective lambda1 := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [lambda1]
  have hinj2 : Function.Injective lambda2 := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [lambda2]
  have h1_anti : Antitone lambda1 := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [lambda1] <;> norm_num
  have h2_anti : Antitone lambda2 := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [lambda2]; norm_num
  have h2_nonneg : ∀ j : Fin 2, 0 ≤ lambda2 j := by
    intro j; fin_cases j <;> norm_num [lambda2]
  have hMain := isiChannelMatrix_orth_and_frobenius_norm_sq_optimalStiefelSolution (T := 2)
    (by decide : 2 ≤ 5 - 2) H1 U0 H2 H2.pinv 4 benchmarkLambda0 V0
    (Submonoid.one_mem _) (Submonoid.one_mem _) hH1_det hMP
    (fun i ↦ le_of_lt (benchmarkLambda0_pos i)) (fun i ↦ le_of_lt (hLt4 i))
    (Submonoid.one_mem _) (Submonoid.one_mem _) hG1_spec hG2_spec h1_anti h2_anti h2_nonneg
  have hOptVal : ‖thetaSU H1 U0 H2.pinv 4 benchmarkLambda0 V0 U_opt‖ ^ 2 =
      (5 : ℝ) / 6 := by
    rw [hMain.2.2.2.1]
    simp [Fin.sum_univ_two, lambda1, lambda2]
    norm_num
  have hNaiveEq : U_naive = stationarySolution (1 : Matrix (Fin (5 - 2)) (Fin (5 - 2)) ℂ)
      (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 1 (fun _ ↦ 1) := by
    rw [stationarySolution_def]
    simp [U_naive]
  have hNaiveVal : ‖thetaSU H1 U0 H2.pinv 4 benchmarkLambda0 V0 U_naive‖ ^ 2 =
      (7 : ℝ) / 2 := by
    rw [hNaiveEq, frobenius_norm_sq_thetaSU_stationarySolution (by decide : 2 ≤ 5 - 2) H1 U0
      H2.pinv 4 benchmarkLambda0 V0 (Submonoid.one_mem _) (Submonoid.one_mem _)
      hG1_spec hG2_spec 1 1 (isUnitPhaseVec_one 2)]
    simp [Fin.sum_univ_two, lambda1, lambda2]
    norm_num
  refine ⟨hG1_pd, hG2_pd, hinj1, hinj2, h1_anti, h2_anti, hMain.1, hMain.2.1, hMain.2.2.1,
    hOptVal, ?_⟩
  rw [hOptVal, hNaiveVal]
  norm_num

end Papers.arxiv_2405_01919
