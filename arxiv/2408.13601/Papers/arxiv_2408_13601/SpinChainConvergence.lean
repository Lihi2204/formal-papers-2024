module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Chen, Alfio Borzì, Denis Janković,
   Jean-Gabriel Hartmann, Paul-Antoine Hervieux, "Full- and Low-Rank Exponential Euler
   Integrators for the Lindblad Equation", arXiv:2408.13601, https://arxiv.org/abs/2408.13601,
   DOI: https://doi.org/10.1137/24m1690795. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_13601.LowRankIntegrator

import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# Multi-Qudit Ising-Chain Convergence Instantiations and Initial-Error Sharpness

Formalization in Lean 4 under standard Lean axioms of the concrete open-quantum-system convergence
benchmarks and initial-error sharpness results of Section 6 of Chen, Borzì, Janković, Hartmann,
and Hervieux, *Full- and Low-Rank Exponential Euler Integrators for the Lindblad Equation*
(`arXiv:2408.13601`).

We instantiate both the Full-Rank Exponential Euler (FREE) integrator and the dynamic Low-Rank
Exponential Euler (LREE) integrator (with both exact matrix exponentials and truncated Taylor
matrix-exponential approximants) on the $256 \times 256$ four-qudit ($d = 4$, $K = 4$) X-X Ising
chain with Greenberger–Horne–Zeilinger initial state, verifying simultaneous positivity of all
structural constants $C_1, C_2, c_1, c_2, \tilde{c}_1$, unconditional positive-semidefiniteness,
and sharp first-order global Schatten-$1$ convergence. We further prove exact stationarity of
diagonal density operators and exact rank-$1$ invariance of LREE iterates on the $K$-qudit
dephasing Ising chain ($g = 0$, $L_k = J_z^{(k)}$) for arbitrary $d \ge 2$ and $K \ge 1$,
establishing that the additive initial low-rank approximation error $\delta$ in the global LREE
error bound is attained with exact equality $\|\rho(t_n) - \varrho_n\|_1 = \delta$ and cannot be
improved.

All matrix operator norms, derivatives, exponentials, and Bochner interval integrals on
`Matrix n n ℂ` use `Matrix.Norms.L2Operator` uniformly.

## Main declarations

- `isingFourQudit_free_and_lree_convergence`: joint intended-domain convergence theorem on the
  $256 \times 256$ four-qudit ($d = 4$, $K = 4$) X-X Ising chain with $a = 3 / 2$, $b = 1 / 2$,
  $g \equiv 1$, $\gamma_k = 1 / 100$, $L_k = J_z^{(k)}$, and GHZ initial state ($\delta = 0$) for
  both FREE and LREE (with exact exponential and with order-$(p + 1)$ Taylor exponential).
- `lindbladExactSol_ising_zero_coupling_diagonal`: exact stationarity of any diagonal density
  matrix under the $K$-qudit dephasing Ising-chain Lindblad master equation ($g = 0$).
- `lreeDensityIter_ising_zero_coupling_eq_rankOneProj`: exact rank-$1$ ground-state projector
  invariance of LREE density iterates across all time steps on the $K$-qudit dephasing Ising
  chain.
- `quditGroundVec`, `quditTopVec`, `quditGroundFactor`, `quditDephasingInitState`,
  `traceNorm_ising_dephasing_lree_error_eq_delta`,
  `traceNorm_ising_zero_gamma_lree_error_eq_delta`, `sharpness_initial_error_delta_lree`: exact
  identity $\|\rho(n\tau) - \varrho_n\|_1 = \delta$ and asymptotic sharpness of the additive
  initial low-rank error $\delta$ in the global LREE convergence estimate.

## Source correspondence

Corresponds to `EE_Lindbladv08.tex`, Section 6 (lines 674–753):
- `\label{equ6.1}`, `\label{fig6.5}`
  (lines 674–753): `isingFourQudit_free_and_lree_convergence`.
- Section 6.2 initial low-rank error plateau and sharpness of $\delta$ in `\label{thm5.1}`
  (lines 715–736): `lindbladExactSol_ising_zero_coupling_diagonal`,
  `lreeDensityIter_ising_zero_coupling_eq_rankOneProj`,
  `traceNorm_ising_dephasing_lree_error_eq_delta`,
  `traceNorm_ising_zero_gamma_lree_error_eq_delta`, `sharpness_initial_error_delta_lree`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ComplexOrder Matrix Matrix.Norms.L2Operator MatrixOrder

namespace Papers.arxiv_2408_13601

/-! ### 1. Four-Qudit ($d = 4$, $K = 4$, $m = 256$) X-X Ising Chain Convergence Benchmark -/

section FourQuditIsingBenchmark

attribute [local instance] Matrix.l2OpNormedAlgebraReal

private lemma jumpTraceNormConst_isingJumpJz_pos {K d : ℕ} (hd : 2 ≤ d) (hK : 1 ≤ K)
    {γ : Fin K → ℝ} (hγ_pos : ∀ k, 0 < γ k) :
    0 < jumpTraceNormConst γ (isingJumpJz K d) := by
  let k₀ : Fin K := ⟨0, hK⟩
  have htn_pos : 0 < (isingJumpJz K d k₀).traceNorm := by
    rw [isingJumpJz_apply]
    exact traceNorm_localQuditOp_pos (by omega) (quditJz_ne_zero hd) k₀
  have hterm_pos : 0 < γ k₀ * (isingJumpJz K d k₀).traceNorm ^ 2 :=
    mul_pos (hγ_pos k₀) (sq_pos_of_pos htn_pos)
  rw [jumpTraceNormConst_def]
  exact hterm_pos.trans_le (Finset.single_le_sum
    (f := fun k : Fin K ↦ γ k * (isingJumpJz K d k).traceNorm ^ 2)
    (fun k _ ↦ mul_nonneg (hγ_pos k).le (sq_nonneg _)) (Finset.mem_univ k₀))

/-- **Joint intended-domain convergence theorem on the $256 \times 256$ four-qudit ($d = 4$,
$K = 4$) X-X Ising chain** with $a = 3 / 2$, $b = 1 / 2$, uniform all-to-all coupling $g \equiv 1$,
dephasing jump operators $L_k = J_z^{(k)}$ at rate $\gamma_k = 1 / 100$, and Greenberger–Horne–
Zeilinger initial factor $Z_0 = \mathrm{ghzLowRankFactor}(4, 4)$ ($\rho_0 = \mathrm{ghzState}(4,
4)$, $\delta = 0$):
all structural constants $C_1, C_2, c_1, c_2, \tilde{c}_1$ are strictly positive, and both the
full-rank FREE integrator and the low-rank LREE integrator (both with exact $\mathrm{e}^{\tau A}$
and with order-$(p + 1)$ truncated Taylor exponential `taylorExpApprox (p + 1) (τ • A)`) preserve
positive semidefiniteness and achieve sharp first-order global Schatten-$1$ convergence on $[0, T]$.
-/
theorem isingFourQudit_free_and_lree_convergence
    {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 0 < N) {ε₂ : ℝ} (hε₂ : 0 < ε₂) (p : ℕ) :
    let H := isingChainHamiltonian 4 4 (3 / 2) (1 / 2) (fun _ _ ↦ 1)
    let γ : Fin 4 → ℝ := fun _ ↦ 1 / 100
    let L := isingJumpJz 4 4
    let Z₀ := ghzLowRankFactor 4 4
    let ρ₀ := ghzState 4 4
    let τ := T / (N : ℝ)
    let A := effGen H γ L
    let C₃ := taylorExpConst (p + 1) A T
    let approxTay := taylorExpApprox (p + 1) (τ • A)
    H.IsHermitian ∧ ρ₀.PosSemidef ∧ ρ₀.trace = 1 ∧ Z₀.toDensity = ρ₀ ∧
      0 < jumpTraceNormConst γ L ∧
      0 < effGenTraceNormConst H γ L ∧
      0 < freeErrorConst H γ L T ∧
      0 < lreeExpConst γ L T C₃ ∧
      0 < lreeTotalConst H γ L T ∧
      (∀ n ≤ N,
        (freeIter H γ L τ ρ₀ n).PosSemidef ∧
        (freeIter H γ L τ ρ₀ n).trace = 1 ∧
        (lindbladExactSol H γ L ρ₀ ((n : ℝ) * τ) - freeIter H γ L τ ρ₀ n).traceNorm ≤
          freeErrorConst H γ L T * ((n : ℝ) * τ) * τ) ∧
      (∀ n ≤ N,
        (lreeDensityIter γ L τ (NormedSpace.exp (τ • A)) (τ * ε₂) Z₀ n).PosSemidef ∧
        (lindbladExactSol H γ L ρ₀ ((n : ℝ) * τ) -
          lreeDensityIter γ L τ (NormedSpace.exp (τ • A)) (τ * ε₂) Z₀ n).traceNorm ≤
          lreeTotalConst H γ L T * ((n : ℝ) * τ) * τ + 2 * ((n : ℝ) * τ) * ε₂) ∧
      (∀ n : ℕ,
        (lreePerturbation H γ L τ approxTay (τ * ε₂) Z₀ n).traceNorm ≤
          jumpTraceNormConst γ L * effGenTraceNormConst H γ L * τ ^ 2 +
            lreeExpConst γ L T C₃ * τ ^ (p + 2) + τ * ε₂) ∧
      (∀ n ≤ N,
        (lreeDensityIter γ L τ approxTay (τ * ε₂) Z₀ n).PosSemidef ∧
        (lindbladExactSol H γ L ρ₀ ((n : ℝ) * τ) -
          lreeDensityIter γ L τ approxTay (τ * ε₂) Z₀ n).traceNorm ≤
          lreeTotalConst H γ L T * ((n : ℝ) * τ) * τ +
            2 * lreeExpConst γ L T C₃ * ((n : ℝ) * τ) * τ ^ (p + 1) +
            2 * ((n : ℝ) * τ) * ε₂) := by
  intro H γ L Z₀ ρ₀ τ A C₃ approxTay
  have hH : H.IsHermitian := isHermitian_isingChainHamiltonian 4 4 (3 / 2) (1 / 2) _
  have hγ : ∀ k, 0 ≤ γ k := fun _ ↦ by norm_num [γ]
  have hγ_pos : ∀ k, 0 < γ k := fun _ ↦ by norm_num [γ]
  have hρ₀ : ρ₀.PosSemidef := posSemidef_ghzState 4 4
  have htr : ρ₀.trace = 1 := trace_ghzState_eq_one (by decide) (by decide)
  have hZ₀_eq : Z₀.toDensity = ρ₀ := toDensity_ghzLowRankFactor 4 4
  have htrZ₀ : Z₀.toDensity.trace = 1 := trace_toDensity_ghzLowRankFactor (by decide) (by decide)
  have hδ0 : (ρ₀ - Z₀.toDensity).traceNorm ≤ 0 := by rw [hZ₀_eq, sub_self, Matrix.traceNorm_zero]
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hτ_pos : 0 < τ := div_pos hT hN_pos
  have hτ_le_T : τ ≤ T := div_le_self hT.le (by exact_mod_cast Nat.succ_le_of_lt hN)
  have hC₁ : 0 < jumpTraceNormConst γ L :=
    jumpTraceNormConst_isingJumpJz_pos (by decide) (by decide) hγ_pos
  have hC₂ : 0 < effGenTraceNormConst H γ L :=
    effGenTraceNormConst_pos_of_jumpTraceNormConst_pos hH hγ L hC₁
  have hc₁ : 0 < freeErrorConst H γ L T := freeErrorConst_pos H L hC₁ hT.le
  have hC₃ : 0 < C₃ := taylorExpConst_pos (p + 1) A T
  have hc₂ : 0 < lreeExpConst γ L T C₃ := lreeExpConst_pos hγ L hT.le hC₃
  have hct₁ : 0 < lreeTotalConst H γ L T := lreeTotalConst_pos H hγ L hC₁ hT.le
  have hApprox_tay : ∀ σ : Matrix (Fin (4 ^ 4)) (Fin (4 ^ 4)) ℂ,
      (NormedSpace.exp (τ • effGen H γ L) * σ * (NormedSpace.exp (τ • effGen H γ L))ᴴ -
        approxTay * σ * approxTayᴴ).traceNorm ≤ C₃ * (τ ^ (p + 2)) * σ.traceNorm :=
    fun σ ↦ traceNorm_exp_conj_sub_taylorExpApprox_conj_le (p + 1) A hτ_pos.le hτ_le_T σ
  have hApprox_ex : ∀ σ : Matrix (Fin (4 ^ 4)) (Fin (4 ^ 4)) ℂ,
      (NormedSpace.exp (τ • effGen H γ L) * σ * (NormedSpace.exp (τ • effGen H γ L))ᴴ -
        NormedSpace.exp (τ • A) * σ * (NormedSpace.exp (τ • A))ᴴ).traceNorm ≤
        0 * 0 * σ.traceNorm := by
    intro σ
    dsimp only [A]
    rw [sub_self, Matrix.traceNorm_zero]
    simp
  refine ⟨hH, hρ₀, htr, hZ₀_eq, hC₁, hC₂, hc₁, hc₂, hct₁, ?_, ?_, ?_, ?_⟩
  · intro n hn
    exact ⟨(posSemidef_freeIter H hγ L hτ_pos hρ₀ n).2,
      trace_freeIter_eq_one hH γ L htr hτ_pos n,
      traceNorm_lindbladExactSol_sub_freeIter_le hH hγ L hρ₀ htr hT hN hn⟩
  · intro n hn
    refine ⟨posSemidef_lreeDensityIter γ L τ _ _ Z₀ n, ?_⟩
    have hexact := traceNorm_lindbladExactSol_sub_lreeDensityIter_of_nonneg_le hH hγ L hρ₀ htr
      htrZ₀ hδ0 hT hN rfl (approxExp := NormedSpace.exp (τ • A))
      (C₃ := 0) (ε₁ := 0) (ε₂ := ε₂) (tol₁ := 0) (tol₂ := τ * ε₂)
      le_rfl le_rfl hε₂.le (by ring) rfl hApprox_ex hn
    linarith
  · intro n
    exact traceNorm_lreePerturbation_le hH hγ L htrZ₀ hT hN rfl hC₃
      (pow_pos hτ_pos (p + 2)) (mul_pos hτ_pos hε₂) hApprox_tay n
  · intro n hn
    refine ⟨posSemidef_lreeDensityIter γ L τ approxTay (τ * ε₂) Z₀ n, ?_⟩
    have htay := traceNorm_lindbladExactSol_sub_lreeDensityIter_le hH hγ L hρ₀ htr htrZ₀ hδ0
      hT hN rfl hC₃ (pow_pos hτ_pos (p + 1)) hε₂
      (by rw [pow_succ']) rfl hApprox_tay hn
    linarith

end FourQuditIsingBenchmark

/-! ### 2. Sharpness of the Initial Low-Rank Error $\delta$ on $K$-Qudit Dephasing Chains -/

section DephasingSharpness

attribute [local instance] Matrix.l2OpNormedAlgebraReal

private lemma conjTranspose_diagonal {n : Type*} [DecidableEq n] (f : n → ℂ) :
    (Matrix.diagonal f)ᴴ = Matrix.diagonal (fun i ↦ star (f i)) := by
  ext i j
  rw [Matrix.conjTranspose_apply, Matrix.diagonal_apply, Matrix.diagonal_apply]
  by_cases hij : j = i
  · subst hij; simp
  · have hne : i ≠ j := fun h ↦ hij h.symm
    simp [hij, hne]

private lemma lindbladRhs_diagonal_eq_zero {n κ : Type*} [Fintype n] [DecidableEq n] [Fintype κ]
    (dH : n → ℂ) (γ : κ → ℝ) (dL : κ → n → ℂ) (w : n → ℂ) :
    lindbladRhs (Matrix.diagonal dH) γ (fun k ↦ Matrix.diagonal (dL k))
      (Matrix.diagonal w) = 0 := by
  rw [lindbladRhs_def]
  have hcomm : Matrix.diagonal dH * Matrix.diagonal w -
      Matrix.diagonal w * Matrix.diagonal dH = 0 := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, sub_eq_zero]
    congr 1; funext i; ring
  rw [hcomm, smul_zero, zero_add]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hconj := conjTranspose_diagonal (dL k)
  have hdiss :
      Matrix.diagonal (dL k) * Matrix.diagonal w * (Matrix.diagonal (dL k))ᴴ -
        (1 / 2 : ℂ) •
          ((Matrix.diagonal (dL k))ᴴ * Matrix.diagonal (dL k) * Matrix.diagonal w +
            Matrix.diagonal w * ((Matrix.diagonal (dL k))ᴴ * Matrix.diagonal (dL k))) = 0 := by
    rw [hconj, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.diagonal_apply,
      Matrix.zero_apply, smul_eq_mul]
    split_ifs <;> ring
  rw [Matrix.mul_assoc (Matrix.diagonal w), hdiss, smul_zero]

/-- On the $K$-qudit dephasing Ising chain ($g = 0$, $H = \mathrm{isingChainHamiltonian}(K, d, a, b,
0)$, $L = \mathrm{isingJumpJz}(K, d)$), any diagonal initial matrix $\rho_0 =
\mathrm{diagonal}(w)$ is an exact stationary solution of the Lindblad equation:
$\mathrm{lindbladExactSol}(H, \gamma, L, \rho_0, t) = \rho_0$ for all $t \in \mathbb{R}$. -/
theorem lindbladExactSol_ising_zero_coupling_diagonal (K d : ℕ) (a b : ℝ) (γ : Fin K → ℝ)
    (w : Fin (d ^ K) → ℂ) (t : ℝ) :
    lindbladExactSol (isingChainHamiltonian K d a b 0) γ (isingJumpJz K d)
      (Matrix.diagonal w) t = Matrix.diagonal w := by
  have hH_diag := isingChainHamiltonian_zero_coupling_eq_diagonal K d a b
  have hL_diag : isingJumpJz K d = fun k : Fin K ↦ Matrix.diagonal fun p : Fin (d ^ K) ↦
      (((d : ℂ) - 1 - 2 * (((quditIndexEquiv K d).symm p k : ℕ) : ℂ)) / 2) := by
    funext k
    rw [isingJumpJz_apply, quditJz_eq_diagonal, localQuditOp_diagonal]
  have hrhs0 : lindbladRhs (isingChainHamiltonian K d a b 0) γ (isingJumpJz K d)
      (Matrix.diagonal w) = 0 := by
    rw [hH_diag, hL_diag]
    exact lindbladRhs_diagonal_eq_zero _ γ _ w
  symm
  exact eq_lindbladExactSol_of_hasDerivAt _ γ _ (Matrix.diagonal w) rfl
    (fun s ↦ by rw [hrhs0]; exact hasDerivAt_const s (Matrix.diagonal w)) t

private lemma rankOneProj_single_eq_diagonal {n : Type*} [DecidableEq n] (i₀ : n) :
    rankOneProj (Pi.single i₀ (1 : ℂ)) = Matrix.diagonal (Pi.single i₀ (1 : ℂ)) := by
  ext i j
  rw [rankOneProj_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij
    by_cases hi : i = i₀
    · subst hi; simp
    · simp [Pi.single_eq_of_ne hi]
  · simp only [hij, ↓reduceIte]
    by_cases hi : i = i₀
    · subst hi
      have hj : j ≠ i := fun h ↦ hij h.symm
      simp [Pi.single_eq_of_ne hj]
    · simp [Pi.single_eq_of_ne hi]

private lemma diagonal_conj_rankOneProj_single {n : Type*} [Fintype n] [DecidableEq n]
    (f : n → ℂ) (i₀ : n) :
    Matrix.diagonal f * rankOneProj (Pi.single i₀ (1 : ℂ)) * (Matrix.diagonal f)ᴴ =
      (f i₀ * star (f i₀)) • rankOneProj (Pi.single i₀ (1 : ℂ)) := by
  rw [rankOneProj_single_eq_diagonal i₀, conjTranspose_diagonal f, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_smul]
  congr 1
  funext i
  by_cases hi : i = i₀
  · subst hi; simp [smul_eq_mul]
  · simp [Pi.single_eq_of_ne hi]

private lemma effGen_diagonal {n κ : Type*} [Fintype n] [DecidableEq n] [Fintype κ]
    (dH : n → ℂ) (γ : κ → ℝ) (dL : κ → n → ℂ) :
    effGen (Matrix.diagonal dH) γ (fun k ↦ Matrix.diagonal (dL k)) =
      Matrix.diagonal fun p ↦
        (-Complex.I) * dH p -
          (1 / 2 : ℂ) * ∑ k : κ, (γ k : ℂ) * (star (dL k p) * dL k p) := by
  rw [effGen_def]
  have hsum_diag :
      (∑ k : κ, (γ k : ℂ) • ((Matrix.diagonal (dL k))ᴴ * Matrix.diagonal (dL k))) =
        Matrix.diagonal fun p ↦ ∑ k : κ, (γ k : ℂ) * (star (dL k p) * dL k p) := by
    ext i j
    rw [Matrix.sum_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [conjTranspose_diagonal (dL k), Matrix.diagonal_mul_diagonal, Matrix.smul_apply,
        Matrix.diagonal_apply_eq, smul_eq_mul]
    · simp only [hij, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [conjTranspose_diagonal (dL k), Matrix.diagonal_mul_diagonal, Matrix.smul_apply,
        Matrix.diagonal_apply_ne _ hij, smul_zero]
  rw [hsum_diag]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
  split_ifs <;> ring

private lemma colCompressSVD_gram_eq_of_smul_rankOneProj_single {m q : ℕ}
    {Z : Matrix (Fin m) (Fin q) ℂ} {i₀ : Fin m} {α tol₂ : ℝ}
    (hgram : Z * Zᴴ = (α : ℂ) • rankOneProj (Pi.single i₀ (1 : ℂ)))
    (htol_nn : 0 ≤ tol₂) (htol_lt : tol₂ < α) :
    truncSvdRank Z tol₂ = 1 ∧
      colCompressSVD Z tol₂ * (colCompressSVD Z tol₂)ᴴ =
        (α : ℂ) • rankOneProj (Pi.single i₀ (1 : ℂ)) := by
  have hrow_zero : ∀ i : Fin m, i ≠ i₀ → ∀ c : Fin q, Z i c = 0 := by
    intro i hi c
    have hdiag : (Z * Zᴴ) i i = 0 := by
      rw [hgram, Matrix.smul_apply, rankOneProj_single_eq_diagonal, Matrix.diagonal_apply_eq,
        Pi.single_eq_of_ne hi, smul_zero]
    have hsum_re : ∑ j : Fin q, ‖Z i j‖ ^ 2 = 0 := by
      have hre := congrArg Complex.re hdiag
      rw [Matrix.mul_apply, Complex.re_sum, Complex.zero_re] at hre
      rw [← hre]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.conjTranspose_apply, RCLike.star_def, Complex.mul_conj', ← Complex.ofReal_pow,
        Complex.ofReal_re]
    have hle : ‖Z i c‖ ^ 2 ≤ ∑ j : Fin q, ‖Z i j‖ ^ 2 :=
      Finset.single_le_sum (f := fun j : Fin q ↦ ‖Z i j‖ ^ 2)
        (fun j _ ↦ sq_nonneg _) (Finset.mem_univ c)
    rw [hsum_re] at hle
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))
  have hrank_le : Z.rank ≤ 1 := by
    let u : Matrix (Fin m) (Fin 1) ℂ := Matrix.of fun i _ ↦ if i = i₀ then 1 else 0
    let v : Matrix (Fin 1) (Fin q) ℂ := Matrix.of fun _ c ↦ Z i₀ c
    have hfact : Z = u * v := by
      ext i c
      rw [Matrix.mul_apply, Fin.sum_univ_one]
      by_cases hi : i = i₀
      · subst hi; simp [u, v]
      · simp [u, v, hi, hrow_zero i hi c]
    calc Z.rank = (u * v).rank := by rw [hfact]
      _ ≤ u.rank := Matrix.rank_mul_le_left u v
      _ ≤ Fintype.card (Fin 1) := u.rank_le_card_width
      _ = 1 := Fintype.card_fin 1
  have htail1 : svdTailEnergy Z 1 = 0 := by
    have hle_zero : frobeniusNorm (Z - bestRankApprox Z 1) ≤ 0 := by
      simpa only [sub_self, frobeniusNorm_zero] using
        frobeniusNorm_sub_bestRankApprox_le Z 1 Z hrank_le
    have heq_zero : frobeniusNorm (Z - bestRankApprox Z 1) = 0 :=
      le_antisymm hle_zero (frobeniusNorm_nonneg _)
    rw [← frobeniusNorm_sub_bestRankApprox_sq Z 1, heq_zero, sq, mul_zero]
  have htail0 : svdTailEnergy Z 0 = α := by
    have htr_one : (rankOneProj (Pi.single i₀ (1 : ℂ))).trace = 1 := by
      rw [trace_rankOneProj, dotProduct, Finset.sum_eq_single i₀]
      · simp
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · intro hmem; exact absurd (Finset.mem_univ i₀) hmem
    rw [svdTailEnergy_zero_right, frobeniusNorm_sq_eq_re_trace_mul_conjTranspose, hgram,
      Matrix.trace_smul, htr_one, smul_eq_mul, mul_one, Complex.ofReal_re]
  have hrk : truncSvdRank Z tol₂ = 1 := by
    refine le_antisymm ((truncSvdRank_le_iff Z htol_nn).mpr (htail1 ▸ htol_nn)) ?_
    by_contra hlt
    have hr0 : truncSvdRank Z tol₂ ≤ 0 := by omega
    have hle := (truncSvdRank_le_iff Z htol_nn).mp hr0
    rw [htail0] at hle
    linarith
  refine ⟨hrk, ?_⟩
  have htn0 : (Z * Zᴴ - colCompressSVD Z tol₂ * (colCompressSVD Z tol₂)ᴴ).traceNorm = 0 := by
    rw [traceNorm_sub_colCompressSVD_gram, hrk, htail1]
  rw [← sub_eq_zero.mp (Matrix.traceNorm_eq_zero_iff.mp htn0), hgram]

/-- Ground-state computational basis vector $|0\rangle^{\otimes K} \in \mathbb{C}^{d^K}$ at index
$0$. -/
def quditGroundVec {K d : ℕ} (hd : 2 ≤ d) (hK : 1 ≤ K) : Fin (d ^ K) → ℂ :=
  Pi.single ⟨0, Nat.lt_of_lt_of_le (by decide) (two_le_pow_of_two_le hd hK)⟩ (1 : ℂ)

/-- Definitional expansion of `quditGroundVec`. -/
theorem quditGroundVec_def {K d : ℕ} (hd : 2 ≤ d) (hK : 1 ≤ K) :
    quditGroundVec hd hK =
      Pi.single ⟨0, Nat.lt_of_lt_of_le (by decide) (two_le_pow_of_two_le hd hK)⟩ (1 : ℂ) := by
  rfl

/-- Highest-weight computational basis vector $|d - 1\rangle^{\otimes K} \in \mathbb{C}^{d^K}$ at
index $d^K - 1$. -/
def quditTopVec {K d : ℕ} (hd : 2 ≤ d) (hK : 1 ≤ K) : Fin (d ^ K) → ℂ :=
  Pi.single ⟨d ^ K - 1,
    Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) (two_le_pow_of_two_le hd hK)) zero_lt_one⟩ (1 : ℂ)

/-- Definitional expansion of `quditTopVec`. -/
theorem quditTopVec_def {K d : ℕ} (hd : 2 ≤ d) (hK : 1 ≤ K) :
    quditTopVec hd hK =
      Pi.single ⟨d ^ K - 1,
        Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) (two_le_pow_of_two_le hd hK)) zero_lt_one⟩
        (1 : ℂ) := by rfl

/-- Rank-$1$ initial low-rank factor $Z_0 = |0\rangle^{\otimes K} \in \mathbb{C}^{d^K \times 1}$. -/
def quditGroundFactor {K d : ℕ} (hd : 2 ≤ d) (hK : 1 ≤ K) : LowRankMatrix (d ^ K) :=
  ⟨1, Matrix.of fun i _ ↦ quditGroundVec hd hK i⟩

/-- Definitional expansion of `quditGroundFactor`. -/
theorem quditGroundFactor_def {K d : ℕ} (hd : 2 ≤ d) (hK : 1 ≤ K) :
    quditGroundFactor hd hK = ⟨1, Matrix.of fun i _ ↦ quditGroundVec hd hK i⟩ := by rfl

/-- Rank-$2$ mixed initial density state
$\rho_0 = (1 - \delta / 2)\,|0\rangle^{\otimes K}\langle 0|^{\otimes K} +
(\delta / 2)\,|d - 1\rangle^{\otimes K}\langle d - 1|^{\otimes K}$ with initial rank-$1$
Schatten-$1$ error $\delta$. -/
def quditDephasingInitState {K d : ℕ} (hd : 2 ≤ d) (hK : 1 ≤ K) (δ : ℝ) :
    Matrix (Fin (d ^ K)) (Fin (d ^ K)) ℂ :=
  mixedTwoRankState (quditGroundVec hd hK) (quditTopVec hd hK) δ

/-- Definitional expansion of `quditDephasingInitState`. -/
theorem quditDephasingInitState_def {K d : ℕ} (hd : 2 ≤ d) (hK : 1 ≤ K) (δ : ℝ) :
    quditDephasingInitState hd hK δ =
      mixedTwoRankState (quditGroundVec hd hK) (quditTopVec hd hK) δ := by rfl

/-- Exact LREE invariant on the $K$-qudit dephasing Ising chain ($g = 0$): starting from the
ground-state computational basis factor `quditGroundFactor hd hK` with exact exponential
$\mathfrak{e}^{\tau A} = \mathrm{e}^{\tau A}$, whenever $0 \le \mathrm{tol}_2 < (1 + \lambda\tau)
\mathrm{e}^{-\lambda\tau}$ with $\lambda = \sum_k \gamma_k ((d - 1)/2)^2$, every LREE density
iterate $\varrho_n$ equals $|0\rangle^{\otimes K}\langle 0|^{\otimes K}$ identically. -/
theorem lreeDensityIter_ising_zero_coupling_eq_rankOneProj {K d : ℕ} (hd : 2 ≤ d) (hK : 1 ≤ K)
    (a b : ℝ) {γ : Fin K → ℝ} (hγ : ∀ k, 0 ≤ γ k) {τ tol₂ : ℝ} (hτ : 0 ≤ τ) (htol₂ : 0 ≤ tol₂)
    (htol_lt : tol₂ <
      (1 + (∑ k : Fin K, γ k * (((d : ℝ) - 1) / 2) ^ 2) * τ) *
        Real.exp (-((∑ k : Fin K, γ k * (((d : ℝ) - 1) / 2) ^ 2) * τ)))
    (n : ℕ) :
    lreeDensityIter γ (isingJumpJz K d) τ
      (NormedSpace.exp (τ • effGen (isingChainHamiltonian K d a b 0) γ (isingJumpJz K d))) tol₂
      (quditGroundFactor hd hK) n = rankOneProj (quditGroundVec hd hK) := by
  let i₀ : Fin (d ^ K) := ⟨0, Nat.lt_of_lt_of_le (by decide) (two_le_pow_of_two_le hd hK)⟩
  let q₁ := quditGroundVec hd hK
  let Z₀ := quditGroundFactor hd hK
  let H := isingChainHamiltonian K d a b 0
  let L := isingJumpJz K d
  have hq₁_eq : q₁ = Pi.single i₀ (1 : ℂ) := rfl
  have hd1 : 1 ≤ d := by omega
  set lam : ℝ := ∑ k : Fin K, γ k * (((d : ℝ) - 1) / 2) ^ 2
  set α : ℝ := (1 + lam * τ) * Real.exp (-(lam * τ))
  have hα_pos : 0 < α := lt_of_le_of_lt htol₂ htol_lt
  let dH : Fin (d ^ K) → ℂ := fun p ↦
    ∑ k : Fin K,
      ((a : ℂ) * (((d : ℂ) - 1 - 2 * (((quditIndexEquiv K d).symm p k : ℕ) : ℂ)) / 2) +
        (b : ℂ) * (((d : ℂ) - 1 - 2 * (((quditIndexEquiv K d).symm p k : ℕ) : ℂ)) / 2) ^ 2)
  let dL : Fin K → Fin (d ^ K) → ℂ := fun k p ↦
    (((d : ℂ) - 1 - 2 * (((quditIndexEquiv K d).symm p k : ℕ) : ℂ)) / 2)
  have hH_eq : H = Matrix.diagonal dH := isingChainHamiltonian_zero_coupling_eq_diagonal K d a b
  have hL_eq : L = fun k ↦ Matrix.diagonal (dL k) := by
    funext k
    dsimp only [L]
    rw [isingJumpJz_apply, quditJz_eq_diagonal, localQuditOp_diagonal]
  have hL_apply : ∀ k : Fin K, L k = Matrix.diagonal (dL k) := congrFun hL_eq
  have hdL_i₀ : ∀ k : Fin K, dL k i₀ = ((((d : ℝ) - 1) / 2 : ℝ) : ℂ) := fun k ↦ by
    have hsym := quditIndexEquiv_symm_zero K hd1
    have hi₀_eq : i₀ = ⟨0, Nat.pow_pos hd1⟩ := rfl
    dsimp only [dL]
    rw [hi₀_eq, hsym]
    push_cast; ring
  let r₀ : ℝ := ∑ k : Fin K, (a * (((d : ℝ) - 1) / 2) + b * (((d : ℝ) - 1) / 2) ^ 2)
  have hdH_i₀ : dH i₀ = (r₀ : ℂ) := by
    dsimp only [dH, r₀]
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change (a : ℂ) * dL k i₀ + (b : ℂ) * (dL k i₀) ^ 2 = _
    rw [hdL_i₀ k]
    push_cast; ring
  let dA : Fin (d ^ K) → ℂ := fun p ↦
    (-Complex.I) * dH p - (1 / 2 : ℂ) * ∑ k : Fin K, (γ k : ℂ) * (star (dL k p) * dL k p)
  have hA_diag : effGen H γ L = Matrix.diagonal dA := by
    rw [hH_eq, hL_eq]
    exact effGen_diagonal dH γ dL
  let approxExp := NormedSpace.exp (τ • effGen H γ L)
  have hexp_diag : approxExp = Matrix.diagonal (fun p ↦ Complex.exp ((τ : ℂ) * dA p)) := by
    dsimp only [approxExp]
    have hsmul : τ • effGen H γ L = Matrix.diagonal (fun p ↦ (τ : ℂ) * dA p) := by
      rw [hA_diag]; ext p q
      by_cases hpq : p = q
      · subst hpq; simp [Complex.real_smul]
      · simp [Matrix.diagonal_apply_ne _ hpq]
    rw [hsmul, Matrix.exp_diagonal, Pi.exp_def]
    congr 1; funext p
    rw [Complex.exp_eq_exp_ℂ]
  have hexp_mod_i₀ :
      Complex.exp ((τ : ℂ) * dA i₀) * star (Complex.exp ((τ : ℂ) * dA i₀)) =
        (Real.exp (-(lam * τ)) : ℂ) := by
    rw [RCLike.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    symm
    rw [Complex.ofReal_exp]
    congr 1
    have hdA_i₀ : dA i₀ = (-Complex.I) * (r₀ : ℂ) - ((lam / 2 : ℝ) : ℂ) := by
      dsimp only [dA, lam]
      rw [hdH_i₀]
      congr 1
      have hsum_eq : (∑ k : Fin K, (γ k : ℂ) * (star (dL k i₀) * dL k i₀)) =
          ((∑ k : Fin K, γ k * (((d : ℝ) - 1) / 2) ^ 2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hdL_i₀ k, RCLike.star_def, Complex.conj_ofReal]
        push_cast; ring
      rw [hsum_eq]; push_cast; ring
    rw [hdA_i₀]
    simp only [map_mul, map_sub, map_neg, Complex.conj_I, Complex.conj_ofReal]
    push_cast
    ring
  induction n with
  | zero =>
    rw [lreeDensityIter_zero, LowRankMatrix.toDensity_def]
    exact (rankOneProj_eq_col_mul_conjTranspose q₁).symm
  | succ k ih =>
    let Z_k := lreeIter γ L τ approxExp tol₂ Z₀ k
    have hZk_dens : Z_k.toDensity = rankOneProj q₁ :=
      (lreeDensityIter_def γ L τ approxExp tol₂ Z₀ k).symm.trans ih
    let V_k := lreeExpFactor approxExp Z_k
    have hVV : V_k * V_kᴴ = (Real.exp (-(lam * τ)) : ℂ) • rankOneProj q₁ := by
      have hassoc : V_k * V_kᴴ = approxExp * Z_k.toDensity * approxExpᴴ := by
        dsimp only [V_k]
        rw [lreeExpFactor_def, LowRankMatrix.toDensity_def]
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [hassoc, hZk_dens, hexp_diag, hq₁_eq, diagonal_conj_rankOneProj_single _ i₀, hexp_mod_i₀]
    have hZtilde_gram :
        lreeTildeFactor γ L τ approxExp Z_k * (lreeTildeFactor γ L τ approxExp Z_k)ᴴ =
          (α : ℂ) • rankOneProj (Pi.single i₀ (1 : ℂ)) := by
      rw [lreeTildeFactor_def, lreeConcatFactor_mul_conjTranspose γ L τ V_k hγ hτ, hVV, hq₁_eq]
      have hjump_sum :
          (∑ j : Fin K, (γ j : ℂ) •
            (L j * ((Real.exp (-(lam * τ)) : ℂ) • rankOneProj (Pi.single i₀ (1 : ℂ))) *
              (L j)ᴴ)) =
          ((lam * Real.exp (-(lam * τ)) : ℝ) : ℂ) • rankOneProj (Pi.single i₀ (1 : ℂ)) := by
        have hterm : ∀ j : Fin K,
            (γ j : ℂ) •
              (L j * ((Real.exp (-(lam * τ)) : ℂ) • rankOneProj (Pi.single i₀ (1 : ℂ))) *
                (L j)ᴴ) =
              ((γ j * (((d : ℝ) - 1) / 2) ^ 2 * Real.exp (-(lam * τ)) : ℝ) : ℂ) •
                rankOneProj (Pi.single i₀ (1 : ℂ)) := fun j ↦ by
          rw [Matrix.mul_smul, Matrix.smul_mul, hL_apply j,
            diagonal_conj_rankOneProj_single (dL j) i₀, hdL_i₀ j, RCLike.star_def,
            Complex.conj_ofReal, smul_smul, smul_smul]
          congr 1; push_cast; ring
        simp_rw [hterm, ← Finset.sum_smul]
        congr 1
        dsimp only [lam]
        rw [← Complex.ofReal_sum, ← Finset.sum_mul]
      rw [hjump_sum, smul_smul, ← add_smul]
      congr 1
      dsimp only [α]
      push_cast; ring
    have hcomp := (colCompressSVD_gram_eq_of_smul_rankOneProj_single hZtilde_gram htol₂ htol_lt).2
    have hhat_eq : lreeHatDensity γ L τ approxExp tol₂ Z₀ k = (α : ℂ) • rankOneProj q₁ := by
      rw [lreeHatDensity_def]
      dsimp only
      rw [lreeHatFactor_def, hq₁_eq]
      exact hcomp
    have htr_q₁ : (rankOneProj q₁).trace = 1 := by
      rw [hq₁_eq, trace_rankOneProj, dotProduct, Finset.sum_eq_single i₀]
      · simp
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · intro hmem; exact absurd (Finset.mem_univ i₀) hmem
    have hα_ne : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα_pos.ne'
    change lreeDensityIter γ L τ approxExp tol₂ Z₀ (k + 1) = rankOneProj q₁
    rw [lreeDensityIter_succ_eq_inv_trace_smul, hhat_eq, Matrix.trace_smul, htr_q₁, smul_eq_mul,
      mul_one, smul_smul, inv_mul_cancel₀ hα_ne, one_smul]

/-- **Exact initial-error identity on the $K$-qudit dephasing Ising chain**: for any $d \ge 2$,
$K \ge 1$, drift parameters $a, b \in \mathbb{R}$, decay rates $\gamma_k \ge 0$, initial low-rank
error $\delta \in (0, 2]$, horizon $T > 0$, step count $N > 0$ ($\tau = T / N$), and compression
parameter $\varepsilon_2 > 0$ satisfying $\tau \varepsilon_2 < (1 + \lambda\tau)\mathrm{e}^{-\lambda
\tau}$, the exact Lindblad trajectory starting from `quditDephasingInitState hd hK δ` and the LREE
iterates starting from `quditGroundFactor hd hK` satisfy $\|\rho(n\tau) - \varrho_n\|_1 = \delta$
identically for every $n \in \mathbb{N}$. -/
theorem traceNorm_ising_dephasing_lree_error_eq_delta {K d : ℕ} (hd : 2 ≤ d) (hK : 1 ≤ K)
    (a b : ℝ) {γ : Fin K → ℝ} (hγ : ∀ k, 0 ≤ γ k)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 2)
    {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 0 < N) {τ : ℝ} (hτ : τ = T / (N : ℝ))
    {ε₂ : ℝ} (hε₂ : 0 < ε₂)
    (hε₂_lt : τ * ε₂ <
      (1 + (∑ k : Fin K, γ k * (((d : ℝ) - 1) / 2) ^ 2) * τ) *
        Real.exp (-((∑ k : Fin K, γ k * (((d : ℝ) - 1) / 2) ^ 2) * τ))) :
    (quditDephasingInitState hd hK δ).PosSemidef ∧
      (quditDephasingInitState hd hK δ).trace = 1 ∧
      (quditGroundFactor hd hK).toDensity.trace = 1 ∧
      (quditDephasingInitState hd hK δ - (quditGroundFactor hd hK).toDensity).traceNorm = δ ∧
      ∀ n : ℕ,
        lindbladExactSol (isingChainHamiltonian K d a b 0) γ (isingJumpJz K d)
          (quditDephasingInitState hd hK δ) ((n : ℝ) * τ) = quditDephasingInitState hd hK δ ∧
        lreeDensityIter γ (isingJumpJz K d) τ
          (NormedSpace.exp (τ • effGen (isingChainHamiltonian K d a b 0) γ (isingJumpJz K d)))
          (τ * ε₂) (quditGroundFactor hd hK) n = rankOneProj (quditGroundVec hd hK) ∧
        (lindbladExactSol (isingChainHamiltonian K d a b 0) γ (isingJumpJz K d)
            (quditDephasingInitState hd hK δ) ((n : ℝ) * τ) -
          lreeDensityIter γ (isingJumpJz K d) τ
            (NormedSpace.exp (τ • effGen (isingChainHamiltonian K d a b 0) γ (isingJumpJz K d)))
            (τ * ε₂) (quditGroundFactor hd hK) n).traceNorm = δ := by
  let hpow := two_le_pow_of_two_le hd hK
  let i₀ : Fin (d ^ K) := ⟨0, Nat.lt_of_lt_of_le (by decide) hpow⟩
  let i₁ : Fin (d ^ K) :=
    ⟨d ^ K - 1, Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) hpow) zero_lt_one⟩
  have hne : i₀ ≠ i₁ := fun heq ↦ by
    have hval := congrArg Fin.val heq; dsimp [i₀, i₁] at hval; omega
  have hi₀_eq : quditGroundVec hd hK = Pi.single i₀ (1 : ℂ) := rfl
  have hi₁_eq : quditTopVec hd hK = Pi.single i₁ (1 : ℂ) := rfl
  have hq₁_norm : star (quditGroundVec hd hK) ⬝ᵥ quditGroundVec hd hK = 1 := by
    rw [hi₀_eq, dotProduct, Finset.sum_eq_single i₀]
    · simp
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · intro hmem; exact absurd (Finset.mem_univ i₀) hmem
  have hq₂_norm : star (quditTopVec hd hK) ⬝ᵥ quditTopVec hd hK = 1 := by
    rw [hi₁_eq, dotProduct, Finset.sum_eq_single i₁]
    · simp
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · intro hmem; exact absurd (Finset.mem_univ i₁) hmem
  have horth : star (quditGroundVec hd hK) ⬝ᵥ quditTopVec hd hK = 0 := by
    rw [hi₀_eq, hi₁_eq, dotProduct]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hj : j = i₀
    · subst hj; simp [Pi.single_eq_of_ne hne]
    · simp [Pi.single_eq_of_ne hj]
  have hZ₀_dens : (quditGroundFactor hd hK).toDensity = rankOneProj (quditGroundVec hd hK) := by
    rw [quditGroundFactor_def, LowRankMatrix.toDensity_def, rankOneProj_eq_col_mul_conjTranspose]
  have htrZ₀ : (quditGroundFactor hd hK).toDensity.trace = 1 := by
    rw [hZ₀_dens, trace_rankOneProj, hq₁_norm]
  have hρ₀_diag : quditDephasingInitState hd hK δ = Matrix.diagonal
      (fun j : Fin (d ^ K) ↦ ((1 - δ / 2 : ℝ) : ℂ) * quditGroundVec hd hK j +
        ((δ / 2 : ℝ) : ℂ) * quditTopVec hd hK j) := by
    rw [quditDephasingInitState_def, mixedTwoRankState_def, quditGroundVec_def, quditTopVec_def,
      rankOneProj_single_eq_diagonal i₀, rankOneProj_single_eq_diagonal i₁,
      ← Matrix.diagonal_smul, ← Matrix.diagonal_smul, ← Matrix.diagonal_add]
    rfl
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hτ_nn : 0 ≤ τ := hτ ▸ div_nonneg hT.le hN_pos.le
  have htol₂_nn : 0 ≤ τ * ε₂ := mul_nonneg hτ_nn hε₂.le
  have hinit_err :
      (quditDephasingInitState hd hK δ - rankOneProj (quditGroundVec hd hK)).traceNorm = δ := by
    rw [quditDephasingInitState_def]
    exact traceNorm_mixedTwoRankState_sub_rankOneProj hq₁_norm hq₂_norm horth hδ_pos.le
  refine ⟨posSemidef_mixedTwoRankState _ _ hδ_pos.le hδ_le,
    trace_mixedTwoRankState_eq_one hq₁_norm hq₂_norm δ, htrZ₀, hZ₀_dens ▸ hinit_err,
    fun n ↦ ?_⟩
  have hexact : lindbladExactSol (isingChainHamiltonian K d a b 0) γ (isingJumpJz K d)
      (quditDephasingInitState hd hK δ) ((n : ℝ) * τ) = quditDephasingInitState hd hK δ := by
    rw [hρ₀_diag]
    exact lindbladExactSol_ising_zero_coupling_diagonal K d a b γ _ ((n : ℝ) * τ)
  have hlree :=
    lreeDensityIter_ising_zero_coupling_eq_rankOneProj hd hK a b hγ hτ_nn htol₂_nn hε₂_lt n
  refine ⟨hexact, hlree, ?_⟩
  rw [hexact, hlree, hinit_err]

/-- Zero-dissipation ($\gamma = 0$) specialization on the $K$-qudit drift Ising chain: for ANY
$d \ge 2$, $K \ge 1$, $\delta \in (0, 2]$, $T > 0$, $N > 0$ ($\tau = T / N$), and ANY
$\varepsilon_2 > 0$ satisfying $\tau \varepsilon_2 < 1$, both $\rho(n\tau) = \rho_0$ and
$\varrho_n = q_1 q_1^\dagger$ hold for all $n \in \mathbb{N}$, so $\|\rho(n\tau) - \varrho_n\|_1 =
\delta$ identically. -/
theorem traceNorm_ising_zero_gamma_lree_error_eq_delta {K d : ℕ} (hd : 2 ≤ d) (hK : 1 ≤ K)
    (a b : ℝ) {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 2)
    {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 0 < N) {τ : ℝ} (hτ : τ = T / (N : ℝ))
    {ε₂ : ℝ} (hε₂ : 0 < ε₂) (hε₂_lt : τ * ε₂ < 1) (n : ℕ) :
    lindbladExactSol (isingChainHamiltonian K d a b 0) (fun _ ↦ 0) (isingJumpJz K d)
      (quditDephasingInitState hd hK δ) ((n : ℝ) * τ) = quditDephasingInitState hd hK δ ∧
    lreeDensityIter (fun _ ↦ 0) (isingJumpJz K d) τ
      (NormedSpace.exp (τ • effGen (isingChainHamiltonian K d a b 0) (fun _ ↦ 0)
        (isingJumpJz K d))) (τ * ε₂) (quditGroundFactor hd hK) n =
      rankOneProj (quditGroundVec hd hK) ∧
    (lindbladExactSol (isingChainHamiltonian K d a b 0) (fun _ ↦ 0) (isingJumpJz K d)
        (quditDephasingInitState hd hK δ) ((n : ℝ) * τ) -
      lreeDensityIter (fun _ ↦ 0) (isingJumpJz K d) τ
        (NormedSpace.exp (τ • effGen (isingChainHamiltonian K d a b 0) (fun _ ↦ 0)
          (isingJumpJz K d))) (τ * ε₂) (quditGroundFactor hd hK) n).traceNorm = δ := by
  have hlt : τ * ε₂ <
      (1 + (∑ _k : Fin K, (0 : ℝ) * (((d : ℝ) - 1) / 2) ^ 2) * τ) *
        Real.exp (-((∑ _k : Fin K, (0 : ℝ) * (((d : ℝ) - 1) / 2) ^ 2) * τ)) := by
    simpa using hε₂_lt
  exact (traceNorm_ising_dephasing_lree_error_eq_delta hd hK a b (fun _ ↦ le_rfl)
    hδ_pos hδ_le hT hN hτ hε₂ hlt).2.2.2.2 n

/-- **Sharpness of the additive initial low-rank error $\delta$ in the global LREE convergence
estimate across all nonnegative decay rates $\gamma_k \ge 0$**: for any $d \ge 2$, $K \ge 1$,
$a, b \in \mathbb{R}$, $\gamma : \mathrm{Fin}\,K \to \mathbb{R}_{\ge 0}$, $\delta \in (0, 2]$,
$T > 0$, and arbitrarily small slack $\eta > 0$, there exist $N > 0$ ($\tau = T / N$),
$\varepsilon_1 > 0$, and $\varepsilon_2 > 0$ satisfying every hypothesis of the global LREE
convergence theorem such that the theoretical error bound at $t_N = T$ is at most $\delta + \eta$
while the actual Schatten-$1$ error $\|\rho(T) - \varrho_N\|_1$ equals $\delta$ identically. -/
theorem sharpness_initial_error_delta_lree {K d : ℕ} (hd : 2 ≤ d) (hK : 1 ≤ K)
    (a b : ℝ) {γ : Fin K → ℝ} (hγ : ∀ k, 0 ≤ γ k)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 2) {T η : ℝ} (hT : 0 < T) (hη : 0 < η) :
    ∃ (N : ℕ) (ε₁ ε₂ : ℝ), 0 < N ∧ 0 < ε₁ ∧ 0 < ε₂ ∧
      let τ := T / (N : ℝ)
      let H := isingChainHamiltonian K d a b 0
      let L := isingJumpJz K d
      let approxExp := NormedSpace.exp (τ • effGen H γ L)
      (lindbladExactSol H γ L (quditDephasingInitState hd hK δ) ((N : ℝ) * τ) -
        lreeDensityIter γ L τ approxExp (τ * ε₂) (quditGroundFactor hd hK) N).traceNorm = δ ∧
      lreeTotalConst H γ L T * ((N : ℝ) * τ) * τ + δ +
        2 * lreeExpConst γ L T 1 * ((N : ℝ) * τ) * ε₁ +
        2 * ((N : ℝ) * τ) * ε₂ ≤ δ + η := by
  let H := isingChainHamiltonian K d a b 0
  let L := isingJumpJz K d
  let C_t := lreeTotalConst H γ L T * T
  let C_e1 := 2 * lreeExpConst γ L T 1 * T
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (max ((3 * C_t * T) / η) 1)
  have hN_pos : 0 < N := by
    have h1 : (1 : ℝ) < (N : ℝ) := (le_max_right _ _).trans_lt hN_gt
    exact_mod_cast (zero_lt_one.trans h1)
  have hN_real_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  let τ := T / (N : ℝ)
  have hτ_pos : 0 < τ := div_pos hT hN_real_pos
  have hterm1 : lreeTotalConst H γ L T * T * τ ≤ η / 3 := by
    have hdiv_eq : lreeTotalConst H γ L T * T * τ = (C_t * T) / (N : ℝ) := by
      dsimp only [τ, C_t]; ring
    have hlt : (3 * C_t * T) / η < (N : ℝ) := (le_max_left _ _).trans_lt hN_gt
    have hdiv : (C_t * T) / (N : ℝ) < η / 3 := by
      rw [div_lt_iff₀ hN_real_pos]
      rw [div_lt_iff₀ hη] at hlt
      linarith
    exact hdiv_eq.trans_le hdiv.le
  have hc₂_pos : 0 < lreeExpConst γ L T 1 := lreeExpConst_pos hγ L hT.le zero_lt_one
  have hCe1_pos : 0 < C_e1 := mul_pos (mul_pos zero_lt_two hc₂_pos) hT
  let ε₁ := η / (3 * C_e1)
  have hε₁_pos : 0 < ε₁ := div_pos hη (mul_pos (by norm_num) hCe1_pos)
  let lam := ∑ k : Fin K, γ k * (((d : ℝ) - 1) / 2) ^ 2
  have hlam_nn : 0 ≤ lam := Finset.sum_nonneg fun k _ ↦ mul_nonneg (hγ k) (sq_nonneg _)
  let α := (1 + lam * τ) * Real.exp (-(lam * τ))
  have hα_pos : 0 < α := mul_pos (by positivity) (Real.exp_pos _)
  let ε₂ := min (η / (6 * T)) (α / (2 * τ))
  have hε₂_pos : 0 < ε₂ := lt_min (div_pos hη (by positivity)) (div_pos hα_pos (by positivity))
  have hε₂_lt : τ * ε₂ < α := by
    calc τ * ε₂ ≤ τ * (α / (2 * τ)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hτ_pos.le
      _ = α / 2 := by field_simp [hτ_pos.ne']
      _ < α := half_lt_self hα_pos
  have hNT : (N : ℝ) * τ = T := mul_div_cancel₀ T hN_real_pos.ne'
  have hterm2 : 2 * lreeExpConst γ L T 1 * T * ε₁ = η / 3 := by
    dsimp only [ε₁, C_e1]
    field_simp [hCe1_pos.ne']
  have hterm3 : 2 * T * ε₂ ≤ η / 3 := by
    calc 2 * T * ε₂ ≤ 2 * T * (η / (6 * T)) :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
      _ = η / 3 := by field_simp [hT.ne']; ring
  have herr := (traceNorm_ising_dephasing_lree_error_eq_delta hd hK a b hγ hδ_pos hδ_le
    hT hN_pos rfl hε₂_pos hε₂_lt).2.2.2.2 N
  refine ⟨N, ε₁, ε₂, hN_pos, hε₁_pos, hε₂_pos, herr.2.2, ?_⟩
  change lreeTotalConst H γ L T * ((N : ℝ) * τ) * τ + δ +
    2 * lreeExpConst γ L T 1 * ((N : ℝ) * τ) * ε₁ + 2 * ((N : ℝ) * τ) * ε₂ ≤ δ + η
  rw [hNT]
  linarith

end DephasingSharpness

end Papers.arxiv_2408_13601
