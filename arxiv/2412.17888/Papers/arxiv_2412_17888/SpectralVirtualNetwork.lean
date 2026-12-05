module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emilie Chouzenoux, Cecile Della Valle,
   Jean-Christophe Pesquet, "Stability Bounds for the Unfolded Forward-Backward Algorithm",
   arXiv:2412.17888, https://arxiv.org/abs/2412.17888, DOI:
   https://doi.org/10.1007/s10851-025-01258-6. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_17888.ModelAndNotation

import TauCeti.Analysis.InnerProductSpace.Parseval

/-!
# Spectral Norm Formulas and Stability Bounds for the Virtual Network (`arXiv:2412.17888`)

Formalization of Sections 4.1–4.3 and Appendix A of E. Chouzenoux, C. Della Valle, and
J.-C. Pesquet, *Stability Bounds for the Unfolded Forward-Backward Algorithm* (`arXiv:2412.17888`):

- **Joint eigenbasis diagonalization (Section 4.1)**: spectral multipliers `eigBeta`,
  `eigBetaProd`, `eigTildeBeta`, reconstruction of $T^*T$, $D_n^* D_n$, $W_n$, $W_{i,n}$, and
  $\widetilde{W}_{i,n}$ as `HilbertBasis.diagonalCLM` operators from eigenvector equations.
- **General cascade criteria (Proposition `prop:oldres`)**: Lipschitz bound and relaxed
  $\alpha$-averagedness criterion for arbitrary Hilbert-space cascades.
- **Exact virtual network slice norms (Lemma `e:normUni-bias`, Remark `re:weightednorm`,
  Appendix A `secA0`)**: firm nonexpansiveness of product activations on `WithLp 2 (X × E)` and
  exact block operator norms $\sqrt{a_{i,n}}$ on both unweighted and $\varpi$-weighted spaces.
- **Virtual network Lipschitz and averagedness bounds (Propositions `p:LipVNN-bias`,
  `prop:ab-bias`, `prop:leakage`, Corollary `\eqref{e:looserLipb}`)**: quadratic dynamic
  programming constant $\theta_m / 2^{m-1}$, two-sided bounds, relaxed $\alpha$-averagedness
  via $b_\alpha$, and impossibility of nonexpansiveness without leakage ($\eta_n \equiv 1$).
- **Direct output Lipschitz bounds (Section 4.3)**: squared-norm separation and fixed vs.
  bias-coupled initialization bounds (`(2 : ℝ) ^ (2 * (m : ℤ) - 3)` for all $m \ge 1$).
-/

@[expose] public section

open Filter Topology
open scoped InnerProductSpace NNReal RealInnerProductSpace

namespace UnfoldedFB

/-! ### Section 4.1: Joint Spectral Multipliers and Diagonalization -/

section SpectralMultipliers

variable {ι : Type*}

/-- Spectral multiplier of $W_n$ at eigenmode $p$:
$\beta_p^{(n)} = \frac{1}{1 + \lambda_n \chi_n}\bigl(1 - \lambda_n(\beta_{T,p} +
\beta_{D_n,p})\bigr)$. -/
noncomputable def eigBeta (βT : ι → ℝ) (βD : ℕ → ι → ℝ) (lam μ : ℕ → ℝ) (chiBar : ℝ)
    (n : ℕ) (p : ι) : ℝ :=
  (1 + lam n * rescaledChi μ chiBar n)⁻¹ * (1 - lam n * (βT p + βD n p))

/-- Definitional unfolding of `eigBeta`. -/
theorem eigBeta_def (βT : ι → ℝ) (βD : ℕ → ι → ℝ) (lam μ : ℕ → ℝ) (chiBar : ℝ)
    (n : ℕ) (p : ι) :
    eigBeta βT βD lam μ chiBar n p =
      (1 + lam n * rescaledChi μ chiBar n)⁻¹ * (1 - lam n * (βT p + βD n p)) := rfl

/-- Spectral product multiplier $\beta_{i,n,p} = \prod_{j=i}^n \beta_p^{(j)}$ ($1$ if $n < i$).
-/
noncomputable def eigBetaProd (βT : ι → ℝ) (βD : ℕ → ι → ℝ) (lam μ : ℕ → ℝ) (chiBar : ℝ)
    (i n : ℕ) (p : ι) : ℝ :=
  ∏ j ∈ Finset.Icc i n, eigBeta βT βD lam μ chiBar j p

/-- Definitional unfolding of `eigBetaProd`. -/
theorem eigBetaProd_def (βT : ι → ℝ) (βD : ℕ → ι → ℝ) (lam μ : ℕ → ℝ) (chiBar : ℝ)
    (i n : ℕ) (p : ι) :
    eigBetaProd βT βD lam μ chiBar i n p =
      ∏ j ∈ Finset.Icc i n, eigBeta βT βD lam μ chiBar j p := rfl

/-- For $n < i$, `eigBetaProd ... i n p = 1`. -/
theorem eigBetaProd_of_lt (βT : ι → ℝ) (βD : ℕ → ι → ℝ) (lam μ : ℕ → ℝ) (chiBar : ℝ)
    {i n : ℕ} (hni : n < i) (p : ι) : eigBetaProd βT βD lam μ chiBar i n p = 1 := by
  simp [eigBetaProd, Finset.Icc_eq_empty (Nat.not_le.mpr hni)]

/-- For $i \ge 1$, `eigBetaProd ... i i p = eigBeta ... i p`. -/
@[simp, grind =]
theorem eigBetaProd_self (βT : ι → ℝ) (βD : ℕ → ι → ℝ) (lam μ : ℕ → ℝ) (chiBar : ℝ)
    (i : ℕ) (p : ι) :
    eigBetaProd βT βD lam μ chiBar i i p = eigBeta βT βD lam μ chiBar i p := by
  simp [eigBetaProd]

/-- Recurrence step for `eigBetaProd`: for $i \le n + 1$,
$\beta_{i, n+1, p} = \beta_p^{(n+1)} \beta_{i, n, p}$. -/
theorem eigBetaProd_succ_of_le (βT : ι → ℝ) (βD : ℕ → ι → ℝ) (lam μ : ℕ → ℝ) (chiBar : ℝ)
    {i n : ℕ} (hin : i ≤ n + 1) (p : ι) :
    eigBetaProd βT βD lam μ chiBar i (n + 1) p =
      eigBeta βT βD lam μ chiBar (n + 1) p * eigBetaProd βT βD lam μ chiBar i n p := by
  rw [eigBetaProd, eigBetaProd]
  have hIcc : Finset.Icc i (n + 1) = insert (n + 1) (Finset.Icc i n) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot : n + 1 ∉ Finset.Icc i n := by simp
  rw [hIcc, Finset.prod_insert hnot]

/-- Accumulated spectral bias multiplier
$\widetilde{\beta}_{i,n,p} = \sum_{j=i}^n \beta_{j+1, n, p}
\frac{\lambda_j \eta_{i, j-1}}{1 + \lambda_j \chi_j}$. -/
noncomputable def eigTildeBeta (βT : ι → ℝ) (βD : ℕ → ι → ℝ) (lam μ η : ℕ → ℝ)
    (chiBar : ℝ) (i n : ℕ) (p : ι) : ℝ :=
  ∑ j ∈ Finset.Icc i n,
    eigBetaProd βT βD lam μ chiBar (j + 1) n p *
      (lam j * etaProd η i (j - 1) / (1 + lam j * rescaledChi μ chiBar j))

/-- Definitional unfolding of `eigTildeBeta`. -/
theorem eigTildeBeta_def (βT : ι → ℝ) (βD : ℕ → ι → ℝ) (lam μ η : ℕ → ℝ)
    (chiBar : ℝ) (i n : ℕ) (p : ι) :
    eigTildeBeta βT βD lam μ η chiBar i n p =
      ∑ j ∈ Finset.Icc i n,
        eigBetaProd βT βD lam μ chiBar (j + 1) n p *
          (lam j * etaProd η i (j - 1) / (1 + lam j * rescaledChi μ chiBar j)) := rfl

/-- For $n < i$, `eigTildeBeta ... i n p = 0`. -/
theorem eigTildeBeta_of_lt (βT : ι → ℝ) (βD : ℕ → ι → ℝ) (lam μ η : ℕ → ℝ) (chiBar : ℝ)
    {i n : ℕ} (hni : n < i) (p : ι) : eigTildeBeta βT βD lam μ η chiBar i n p = 0 := by
  simp [eigTildeBeta, Finset.Icc_eq_empty (Nat.not_le.mpr hni)]

/-- For $i \ge 1$, $\widetilde{\beta}_{i,i,p} = \frac{\lambda_i}{1 + \lambda_i \chi_i}$. -/
@[simp, grind =]
theorem eigTildeBeta_self (βT : ι → ℝ) (βD : ℕ → ι → ℝ) (lam μ η : ℕ → ℝ) (chiBar : ℝ)
    {i : ℕ} (hi : 1 ≤ i) (p : ι) :
    eigTildeBeta βT βD lam μ η chiBar i i p =
      lam i / (1 + lam i * rescaledChi μ chiBar i) := by
  have hi_lt : i - 1 < i := Nat.sub_lt hi zero_lt_one
  simp [eigTildeBeta, eigBetaProd_of_lt βT βD lam μ chiBar (Nat.lt_succ_self i),
    etaProd_of_lt η hi_lt]

/-- Explicit split form of `eigTildeBeta` separating the terminal $j = n$ term ($i \le n$). -/
theorem eigTildeBeta_eq_sum_Ico_add (βT : ι → ℝ) (βD : ℕ → ι → ℝ) (lam μ η : ℕ → ℝ)
    (chiBar : ℝ) {i n : ℕ} (hin : i ≤ n) (p : ι) :
    eigTildeBeta βT βD lam μ η chiBar i n p =
      (∑ j ∈ Finset.Ico i n, eigBetaProd βT βD lam μ chiBar (j + 1) n p *
          (lam j * etaProd η i (j - 1) / (1 + lam j * rescaledChi μ chiBar j))) +
        lam n * etaProd η i (n - 1) / (1 + lam n * rescaledChi μ chiBar n) := by
  rw [eigTildeBeta]
  have hIcc : Finset.Icc i n = insert n (Finset.Ico i n) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]
    omega
  have hnot : n ∉ Finset.Ico i n := by simp
  rw [hIcc, Finset.sum_insert hnot, eigBetaProd_of_lt _ _ _ _ _ (Nat.lt_succ_self n), one_mul,
    add_comm]

/-- Step recurrence for `eigTildeBeta`: for $1 \le i \le n + 1$,
$\widetilde{\beta}_{i, n+1, p} = \beta_p^{(n+1)} \widetilde{\beta}_{i, n, p} +
\eta_{i, n} \frac{\lambda_{n+1}}{1 + \lambda_{n+1}\chi_{n+1}}$. -/
theorem eigTildeBeta_succ (βT : ι → ℝ) (βD : ℕ → ι → ℝ) (lam μ η : ℕ → ℝ) (chiBar : ℝ)
    {i n : ℕ} (hin : i ≤ n + 1) (p : ι) :
    eigTildeBeta βT βD lam μ η chiBar i (n + 1) p =
      eigBeta βT βD lam μ chiBar (n + 1) p * eigTildeBeta βT βD lam μ η chiBar i n p +
        etaProd η i n * (lam (n + 1) / (1 + lam (n + 1) * rescaledChi μ chiBar (n + 1))) := by
  have hIcc : Finset.Icc i (n + 1) = insert (n + 1) (Finset.Icc i n) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot : n + 1 ∉ Finset.Icc i n := by simp
  rw [eigTildeBeta, hIcc, Finset.sum_insert hnot, Nat.add_sub_cancel,
    eigBetaProd_of_lt _ _ _ _ _ (Nat.lt_succ_self (n + 1)), one_mul, add_comm]
  congr 1
  · rw [eigTildeBeta, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j + 1 ≤ n + 1 := Nat.succ_le_succ (Finset.mem_Icc.mp hj).2
    rw [eigBetaProd_succ_of_le _ _ _ _ _ hj_le, mul_assoc]
  · ring

end SpectralMultipliers

section JointDiagonalization

variable {ι X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Every real eigenvalue $\beta$ of $A^* A$ at a unit vector $u$ is nonnegative
($\beta = \|A u\|^2 \ge 0$). -/
theorem eigval_nonneg_of_adjoint_comp_self [CompleteSpace X]
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (A : X →L[ℝ] Y) {u : X} (hu : ‖u‖ = 1) {β : ℝ}
    (heig : (A.adjoint.comp A) u = β • u) : 0 ≤ β := by
  have h1 : ⟪u, (A.adjoint.comp A) u⟫ = β := by
    rw [heig, real_inner_smul_right, real_inner_self_eq_norm_sq, hu, one_pow, mul_one]
  have h2 : ⟪u, (A.adjoint.comp A) u⟫ = ‖A u‖ ^ 2 := by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
      real_inner_self_eq_norm_sq]
  linarith [sq_nonneg ‖A u‖, h1, h2]

/-- Any sequence of eigenvalues of a bounded operator $L : X \to X$ on an orthonormal basis
$(v_p)_{p \in \iota}$ satisfies $|\beta_p| \le \|L\|$ and hence is uniformly bounded. -/
theorem bddAbove_abs_of_eigenvector (v : HilbertBasis ι ℝ X) (L : X →L[ℝ] X) (β : ι → ℝ)
    (heig : ∀ p, L (v p) = β p • v p) :
    BddAbove (Set.range fun p ↦ |β p|) := by
  refine ⟨‖L‖, ?_⟩
  rintro _ ⟨p, rfl⟩
  have hle := L.le_opNorm (v p)
  rw [heig p, norm_smul, Real.norm_eq_abs, v.orthonormal.1 p, mul_one, mul_one] at hle
  exact hle

/-- Every bounded operator diagonalized on a Hilbert basis $v$ coincides with
`v.diagonalCLM`. -/
theorem clm_eq_diagonalCLM_of_eigenvector (v : HilbertBasis ι ℝ X) (L : X →L[ℝ] X) (β : ι → ℝ)
    (heig : ∀ p, L (v p) = β p • v p)
    (hβ : BddAbove (Set.range fun p ↦ |β p|) := bddAbove_abs_of_eigenvector v L β heig) :
    L = v.diagonalCLM β hβ := by
  classical
  ext u
  apply v.repr.injective
  ext p
  have hsum : HasSum (fun q ↦ ⟪v p, L (v.repr u q • v q)⟫) ⟪v p, L u⟫ :=
    (v.hasSum_repr u).mapL ((innerSL ℝ (v p)).comp L)
  have hterm : (fun q ↦ ⟪v p, L (v.repr u q • v q)⟫) =
      fun q ↦ if q = p then β p * v.repr u p else 0 := by
    ext q
    rw [map_smul, heig q, smul_smul, real_inner_smul_right]
    split_ifs with hqp
    · subst hqp
      rw [real_inner_self_eq_norm_sq, v.orthonormal.1 q, one_pow, mul_one, mul_comm]
    · rw [v.orthonormal.2 (Ne.symm hqp), mul_zero]
  rw [hterm] at hsum
  have hrepr : v.repr (L u) p = β p * v.repr u p := by
    rw [v.repr_apply_apply]
    exact hsum.unique (hasSum_ite_eq p (β p * v.repr u p))
  rw [hrepr, v.repr_diagonalCLM_apply]

/-- Spectral eigenvector equation for `rescaledStateOp`. -/
theorem rescaledStateOp_eig [CompleteSpace X]
    {Y Z : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    (v : HilbertBasis ι ℝ X) (T : X →L[ℝ] Y) (D : ℕ → X →L[ℝ] Z)
    (βT : ι → ℝ) (βD : ℕ → ι → ℝ)
    (hT : ∀ p, (T.adjoint.comp T) (v p) = βT p • v p)
    (hD : ∀ n p, ((D n).adjoint.comp (D n)) (v p) = βD n p • v p)
    (lam μ : ℕ → ℝ) (chiBar : ℝ) (n : ℕ) (p : ι) :
    rescaledStateOp T D lam μ chiBar n (v p) = eigBeta βT βD lam μ chiBar n p • v p := by
  have hTp : T.adjoint (T (v p)) = βT p • v p := hT p
  have hDp : (D n).adjoint (D n (v p)) = βD n p • v p := hD n p
  rw [rescaledStateOp_apply, eigBeta_def, hTp, hDp]
  module

/-- Spectral diagonalization of $W_n = \mathrm{diag}(\beta^{(n)})$ under the joint eigenbasis
assumption for $T^* T$ and $D_n^* D_n$. -/
theorem rescaledStateOp_eq_diagonalCLM [CompleteSpace X]
    {Y Z : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    (v : HilbertBasis ι ℝ X) (T : X →L[ℝ] Y) (D : ℕ → X →L[ℝ] Z)
    (βT : ι → ℝ) (βD : ℕ → ι → ℝ)
    (hT : ∀ p, (T.adjoint.comp T) (v p) = βT p • v p)
    (hD : ∀ n p, ((D n).adjoint.comp (D n)) (v p) = βD n p • v p)
    (lam μ : ℕ → ℝ) (chiBar : ℝ) (n : ℕ)
    (hβ : BddAbove (Set.range fun p ↦ |eigBeta βT βD lam μ chiBar n p|) :=
      bddAbove_abs_of_eigenvector v (rescaledStateOp T D lam μ chiBar n) _
        (rescaledStateOp_eig v T D βT βD hT hD lam μ chiBar n)) :
    rescaledStateOp T D lam μ chiBar n =
      v.diagonalCLM (eigBeta βT βD lam μ chiBar n) hβ :=
  clm_eq_diagonalCLM_of_eigenvector v _ _
    (rescaledStateOp_eig v T D βT βD hT hD lam μ chiBar n) hβ

/-- Spectral eigenvector equation for `rangeProdW (rescaledStateOp ...)`. -/
theorem rangeProdW_rescaled_eig [CompleteSpace X]
    {Y Z : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    (v : HilbertBasis ι ℝ X) (T : X →L[ℝ] Y) (D : ℕ → X →L[ℝ] Z)
    (βT : ι → ℝ) (βD : ℕ → ι → ℝ)
    (hT : ∀ p, (T.adjoint.comp T) (v p) = βT p • v p)
    (hD : ∀ n p, ((D n).adjoint.comp (D n)) (v p) = βD n p • v p)
    (lam μ : ℕ → ℝ) (chiBar : ℝ) (i n : ℕ) (p : ι) :
    rangeProdW (rescaledStateOp T D lam μ chiBar) i n (v p) =
      eigBetaProd βT βD lam μ chiBar i n p • v p := by
  induction n with
  | zero =>
    by_cases hi : i = 0
    · subst hi
      simp only [rangeProdW_zero, ↓reduceIte, eigBetaProd, Finset.Icc_self, Finset.prod_singleton]
      exact rescaledStateOp_eig v T D βT βD hT hD lam μ chiBar 0 p
    · simp [rangeProdW_zero, hi, eigBetaProd_of_lt _ _ _ _ _ (Nat.pos_of_ne_zero hi)]
  | succ k ih =>
    by_cases hk : k + 1 < i
    · simp [rangeProdW_of_lt _ hk, eigBetaProd_of_lt _ _ _ _ _ hk]
    · have hle : i ≤ k + 1 := Nat.not_lt.mp hk
      rw [rangeProdW_succ_of_le _ hle, eigBetaProd_succ_of_le _ _ _ _ _ hle,
        ContinuousLinearMap.comp_apply, ih, map_smul,
        rescaledStateOp_eig v T D βT βD hT hD lam μ chiBar (k + 1) p, smul_smul, mul_comm]

/-- Spectral diagonalization of $W_{i,n} = \mathrm{diag}(\beta_{i,n,\cdot})$. -/
theorem rangeProdW_rescaled_eq_diagonalCLM [CompleteSpace X]
    {Y Z : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    (v : HilbertBasis ι ℝ X) (T : X →L[ℝ] Y) (D : ℕ → X →L[ℝ] Z)
    (βT : ι → ℝ) (βD : ℕ → ι → ℝ)
    (hT : ∀ p, (T.adjoint.comp T) (v p) = βT p • v p)
    (hD : ∀ n p, ((D n).adjoint.comp (D n)) (v p) = βD n p • v p)
    (lam μ : ℕ → ℝ) (chiBar : ℝ) (i n : ℕ)
    (hβ : BddAbove (Set.range fun p ↦ |eigBetaProd βT βD lam μ chiBar i n p|) :=
      bddAbove_abs_of_eigenvector v (rangeProdW (rescaledStateOp T D lam μ chiBar) i n) _
        (rangeProdW_rescaled_eig v T D βT βD hT hD lam μ chiBar i n)) :
    rangeProdW (rescaledStateOp T D lam μ chiBar) i n =
      v.diagonalCLM (eigBetaProd βT βD lam μ chiBar i n) hβ :=
  clm_eq_diagonalCLM_of_eigenvector v _ _
    (rangeProdW_rescaled_eig v T D βT βD hT hD lam μ chiBar i n) hβ

/-- Spectral eigenvector equation for `leakageBiasOp (rescaledBiasOp ...) (rescaledStateOp ...)`.
-/
theorem leakageBiasOp_rescaled_eig [CompleteSpace X]
    {Y Z : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    (v : HilbertBasis ι ℝ X) (T : X →L[ℝ] Y) (D : ℕ → X →L[ℝ] Z)
    (βT : ι → ℝ) (βD : ℕ → ι → ℝ)
    (hT : ∀ p, (T.adjoint.comp T) (v p) = βT p • v p)
    (hD : ∀ n p, ((D n).adjoint.comp (D n)) (v p) = βD n p • v p)
    (lam μ η : ℕ → ℝ) (chiBar : ℝ) (i n : ℕ) (p : ι) :
    leakageBiasOp (rescaledBiasOp lam μ chiBar) (rescaledStateOp T D lam μ chiBar) η i n (v p) =
      eigTildeBeta βT βD lam μ η chiBar i n p • v p := by
  rw [leakageBiasOp_rescaled, eigTildeBeta]
  simp only [sum_apply, smul_apply, Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [rangeProdW_rescaled_eig v T D βT βD hT hD lam μ chiBar (j + 1) n p, smul_smul]
  congr 1
  ring

/-- Spectral diagonalization of
$\widetilde{W}_{i,n} = \mathrm{diag}(\widetilde{\beta}_{i,n,\cdot})$. -/
theorem leakageBiasOp_rescaled_eq_diagonalCLM [CompleteSpace X]
    {Y Z : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    (v : HilbertBasis ι ℝ X) (T : X →L[ℝ] Y) (D : ℕ → X →L[ℝ] Z)
    (βT : ι → ℝ) (βD : ℕ → ι → ℝ)
    (hT : ∀ p, (T.adjoint.comp T) (v p) = βT p • v p)
    (hD : ∀ n p, ((D n).adjoint.comp (D n)) (v p) = βD n p • v p)
    (lam μ η : ℕ → ℝ) (chiBar : ℝ) (i n : ℕ)
    (hβ : BddAbove (Set.range fun p ↦ |eigTildeBeta βT βD lam μ η chiBar i n p|) :=
      bddAbove_abs_of_eigenvector v
        (leakageBiasOp (rescaledBiasOp lam μ chiBar) (rescaledStateOp T D lam μ chiBar) η i n) _
        (leakageBiasOp_rescaled_eig v T D βT βD hT hD lam μ η chiBar i n)) :
    leakageBiasOp (rescaledBiasOp lam μ chiBar) (rescaledStateOp T D lam μ chiBar) η i n =
      v.diagonalCLM (eigTildeBeta βT βD lam μ η chiBar i n) hβ :=
  clm_eq_diagonalCLM_of_eigenvector v _ _
    (leakageBiasOp_rescaled_eig v T D βT βD hT hD lam μ η chiBar i n) hβ

end JointDiagonalization

/-! ### Section 4.2: General Cascade Proposition, Virtual Block Norms, and Stability Bounds -/

section PropOldRes

/-- **Proposition `prop:oldres` (general heterogeneous cascade stability and averagedness)**:
for $m \ge 1$ (covering $m > 1$), bounded linear operators $U_n : \mathcal{H}_n \to
\mathcal{H}_{n+1}$ (`0 ≤ n < m`), and firmly nonexpansive maps $Q_n : \mathcal{H}_{n+1} \to
\mathcal{H}_{n+1}$ (`0 ≤ n < m`):
1. $\theta_m / 2^{m-1}$ is a Lipschitz constant of $S_m = Q_m \circ U_m \circ \cdots \circ
   Q_1 \circ U_1$;
2. when $\mathcal{H}_m$ is identified with $\mathcal{H}_0$ via an isometry $e$ and
   $\alpha \in [1/2, 1)$ satisfies $\|e \circ U_{0,m} - 2^m(1-\alpha)\mathrm{id}\| - \|U_{0,m}\|
   + 2\theta_m \le 2^m \alpha$, $e \circ S_m$ is $\alpha$-averaged (and $1$-Lipschitz at
   $\alpha = 1$). -/
theorem prop_oldres_lipschitz {H : ℕ → Type*} [∀ n, NormedAddCommGroup (H n)]
    [∀ n, InnerProductSpace ℝ (H n)] (U : ∀ n, H n →L[ℝ] H (n + 1))
    (Q : ∀ n, H (n + 1) → H (n + 1)) {m : ℕ} (hm : 1 ≤ m)
    (hQ : ∀ k < m, IsFirmlyNonexpansive (Q k)) :
    LipschitzWith (Real.toNNReal (cascadeTheta U m / (2 : ℝ) ^ (m - 1)))
      (cascadedLayer U Q m) :=
  lipschitzWith_cascadedLayer U Q hm hQ

/-- Part (2) of **Proposition `prop:oldres`** (relaxed form for $\alpha \in [1/2, 1]$, including
$1$-Lipschitzness at $\alpha = 1$). -/
theorem prop_oldres_relaxed {H : ℕ → Type*} [∀ n, NormedAddCommGroup (H n)]
    [∀ n, InnerProductSpace ℝ (H n)] (U : ∀ n, H n →L[ℝ] H (n + 1))
    (Q : ∀ n, H (n + 1) → H (n + 1)) {m : ℕ} (hm : 1 ≤ m)
    (hQ : ∀ k < m, IsFirmlyNonexpansive (Q k)) (e : H m ≃ₗᵢ[ℝ] H 0) {α : ℝ}
    (hα : α ∈ Set.Icc (1 / 2 : ℝ) 1)
    (hcond : ‖e.toContinuousLinearEquiv.toContinuousLinearMap.comp (linSlice U 0 m) -
        ((2 : ℝ) ^ m * (1 - α)) • ContinuousLinearMap.id ℝ (H 0)‖ -
        ‖linSlice U 0 m‖ + 2 * cascadeTheta U m ≤ (2 : ℝ) ^ m * α) :
    CascadedRelaxedAveraged α (fun x ↦ e (cascadedLayer U Q m x)) :=
  cascadedRelaxedAveraged_of_norm_le U Q hm hQ e hα hcond

/-- Part (2) of **Proposition `prop:oldres`**: strict $\alpha$-averagedness criterion for
$\alpha \in [1/2, 1)$. -/
theorem prop_oldres_averaged {H : ℕ → Type*} [∀ n, NormedAddCommGroup (H n)]
    [∀ n, InnerProductSpace ℝ (H n)] (U : ∀ n, H n →L[ℝ] H (n + 1))
    (Q : ∀ n, H (n + 1) → H (n + 1)) {m : ℕ} (hm : 1 ≤ m)
    (hQ : ∀ k < m, IsFirmlyNonexpansive (Q k)) (e : H m ≃ₗᵢ[ℝ] H 0) {α : ℝ}
    (hα : α ∈ Set.Ico (1 / 2 : ℝ) 1)
    (hcond : ‖e.toContinuousLinearEquiv.toContinuousLinearMap.comp (linSlice U 0 m) -
        ((2 : ℝ) ^ m * (1 - α)) • ContinuousLinearMap.id ℝ (H 0)‖ -
        ‖linSlice U 0 m‖ + 2 * cascadeTheta U m ≤ (2 : ℝ) ^ m * α) :
    IsAveraged α (fun x ↦ e (cascadedLayer U Q m x)) :=
  isAveraged_cascadedLayer_of_norm_le U Q hm hQ e hα hcond

end PropOldRes

section VirtualNetworkStability

/-- Firm nonexpansiveness of the virtual product activation $Q_n(x, b) = (R_n x, b)$ on
`WithLp 2 (X × E)` (and in particular on the weighted space $X \times_\varpi X$, Appendix A). -/
theorem isFirmlyNonexpansive_vnnNonlinOp {X E : Type*} [NormedAddCommGroup X]
    [NormedAddCommGroup E] {R : X → X} (hR : IsFirmlyNonexpansive R) :
    IsFirmlyNonexpansive (vnnNonlinOp R : WithLp 2 (X × E) → WithLp 2 (X × E)) :=
  IsFirmlyNonexpansive.prodSndId hR

/-- Spectral squared norm quantity $a_{i,n}$ (`\eqref{e:defain-bias-weighted}`):
$$a_{i,n} = \frac{1}{2} \sup_p \Bigl(\beta_{i,n,p}^2 + \varpi_p \widetilde{\beta}_{i,n,p}^2 +
\eta_{i,n}^2 + \sqrt{(\beta_{i,n,p}^2 + \varpi_p \widetilde{\beta}_{i,n,p}^2 + \eta_{i,n}^2)^2
- 4 \beta_{i,n,p}^2 \eta_{i,n}^2}\Bigr).$$ -/
noncomputable def vnnSpectralA {ι : Type*} (ϖ βT : ι → ℝ) (βD : ℕ → ι → ℝ) (lam μ η : ℕ → ℝ)
    (chiBar : ℝ) (i n : ℕ) : ℝ :=
  ⨆ p : ι, Real.diagQuadMaxEig
    (eigBetaProd βT βD lam μ chiBar i n p ^ 2)
    (ϖ p * eigTildeBeta βT βD lam μ η chiBar i n p ^ 2)
    (etaProd η i n ^ 2)

/-- Definitional unfolding of `vnnSpectralA`. -/
theorem vnnSpectralA_def {ι : Type*} (ϖ βT : ι → ℝ) (βD : ℕ → ι → ℝ) (lam μ η : ℕ → ℝ)
    (chiBar : ℝ) (i n : ℕ) :
    vnnSpectralA ϖ βT βD lam μ η chiBar i n =
      ⨆ p : ι, Real.diagQuadMaxEig
        (eigBetaProd βT βD lam μ chiBar i n p ^ 2)
        (ϖ p * eigTildeBeta βT βD lam μ η chiBar i n p ^ 2)
        (etaProd η i n ^ 2) := rfl

/-- Expanded half-supremum formula matching `\eqref{e:defain-bias-weighted}`. -/
theorem vnnSpectralA_def_eq {ι : Type*} (ϖ βT : ι → ℝ) (βD : ℕ → ι → ℝ) (lam μ η : ℕ → ℝ)
    (chiBar : ℝ) (i n : ℕ) :
    vnnSpectralA ϖ βT βD lam μ η chiBar i n =
      (1 / 2 : ℝ) * ⨆ p : ι,
        (eigBetaProd βT βD lam μ chiBar i n p ^ 2 +
            ϖ p * eigTildeBeta βT βD lam μ η chiBar i n p ^ 2 + etaProd η i n ^ 2 +
          Real.sqrt ((eigBetaProd βT βD lam μ chiBar i n p ^ 2 +
              ϖ p * eigTildeBeta βT βD lam μ η chiBar i n p ^ 2 + etaProd η i n ^ 2) ^ 2 -
            4 * eigBetaProd βT βD lam μ chiBar i n p ^ 2 * etaProd η i n ^ 2)) := by
  rw [vnnSpectralA_def]
  simp_rw [Real.diagQuadMaxEig_def]
  rw [Real.mul_iSup_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]

/-- Dynamic programming Lipschitz complexity parameter $\theta_n$ defined from
`vnnSpectralA`. -/
noncomputable def vnnSpectralTheta {ι : Type*} (ϖ βT : ι → ℝ) (βD : ℕ → ι → ℝ)
    (lam μ η : ℕ → ℝ) (chiBar : ℝ) : ℕ → ℝ :=
  cascadeRecTheta (fun i j ↦ Real.sqrt (vnnSpectralA ϖ βT βD lam μ η chiBar (i + 1) j))

/-- Definitional unfolding of `vnnSpectralTheta`. -/
theorem vnnSpectralTheta_def {ι : Type*} (ϖ βT : ι → ℝ) (βD : ℕ → ι → ℝ)
    (lam μ η : ℕ → ℝ) (chiBar : ℝ) (n : ℕ) :
    vnnSpectralTheta ϖ βT βD lam μ η chiBar n =
      cascadeRecTheta (fun i j ↦ Real.sqrt (vnnSpectralA ϖ βT βD lam μ η chiBar (i + 1) j)) n :=
  rfl

/-- Zero-layer value `vnnSpectralTheta ... 0 = 1`. -/
@[simp, grind =]
theorem vnnSpectralTheta_zero {ι : Type*} (ϖ βT : ι → ℝ) (βD : ℕ → ι → ℝ) (lam μ η : ℕ → ℝ)
    (chiBar : ℝ) : vnnSpectralTheta ϖ βT βD lam μ η chiBar 0 = 1 :=
  cascadeRecTheta_zero _

/-- Recursive step $\theta_n = \sum_{i=1}^n \theta_{i-1} \sqrt{a_{i,n}}$. -/
theorem vnnSpectralTheta_succ {ι : Type*} (ϖ βT : ι → ℝ) (βD : ℕ → ι → ℝ) (lam μ η : ℕ → ℝ)
    (chiBar : ℝ) (n : ℕ) :
    vnnSpectralTheta ϖ βT βD lam μ η chiBar (n + 1) =
      ∑ i ∈ Finset.Icc 1 (n + 1),
        vnnSpectralTheta ϖ βT βD lam μ η chiBar (i - 1) *
          Real.sqrt (vnnSpectralA ϖ βT βD lam μ η chiBar i (n + 1)) := by
  rw [vnnSpectralTheta, cascadeRecTheta_succ]
  refine Finset.sum_bij (fun i _ ↦ i + 1) (fun i hi ↦ ?_) (fun i₁ _ i₂ _ h ↦ by omega)
    (fun j hj ↦ ⟨j - 1, ?_, by have := (Finset.mem_Icc.mp hj).1; omega⟩) (fun i _ ↦ ?_)
  · have := Finset.mem_range.mp hi
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · have := Finset.mem_Icc.mp hj
    exact Finset.mem_range.mpr (by omega)
  · simp only [Nat.add_sub_cancel]

/-- Nonnegativity of `vnnSpectralTheta`. -/
theorem vnnSpectralTheta_nonneg {ι : Type*} (ϖ βT : ι → ℝ) (βD : ℕ → ι → ℝ) (lam μ η : ℕ → ℝ)
    (chiBar : ℝ) (n : ℕ) : 0 ≤ vnnSpectralTheta ϖ βT βD lam μ η chiBar n :=
  cascadeRecTheta_nonneg (m := n) (fun _ _ _ _ ↦ Real.sqrt_nonneg _) n (le_refl n)

/-- Spectral averagedness quantity $b_\alpha$ in Proposition `prop:ab-bias`
($\gamma_\alpha = 2^m(1 - \alpha)$). -/
noncomputable def vnnSpectralB {ι : Type*} (ϖ βT : ι → ℝ) (βD : ℕ → ι → ℝ) (lam μ η : ℕ → ℝ)
    (chiBar : ℝ) (m : ℕ) (α : ℝ) : ℝ :=
  let γ_α : ℝ := (2 : ℝ) ^ m * (1 - α)
  ⨆ p : ι, Real.diagQuadMaxEig
    ((eigBetaProd βT βD lam μ chiBar 1 m p - γ_α) ^ 2)
    (ϖ p * eigTildeBeta βT βD lam μ η chiBar 1 m p ^ 2)
    ((etaProd η 1 m - γ_α) ^ 2)

/-- Definitional unfolding of `vnnSpectralB`. -/
theorem vnnSpectralB_def {ι : Type*} (ϖ βT : ι → ℝ) (βD : ℕ → ι → ℝ) (lam μ η : ℕ → ℝ)
    (chiBar : ℝ) (m : ℕ) (α : ℝ) :
    vnnSpectralB ϖ βT βD lam μ η chiBar m α =
      ⨆ p : ι, Real.diagQuadMaxEig
        ((eigBetaProd βT βD lam μ chiBar 1 m p - (2 : ℝ) ^ m * (1 - α)) ^ 2)
        (ϖ p * eigTildeBeta βT βD lam μ η chiBar 1 m p ^ 2)
        ((etaProd η 1 m - (2 : ℝ) ^ m * (1 - α)) ^ 2) := rfl

/-- Rescaled proximal activation `rescaledProxOp g₀ lam μ chiBar n` is firmly nonexpansive
whenever $g_0 \in \Gamma_0(X)$, $\lambda_n > 0$, $\mu_n > 0$, and $\overline{\chi} \ge 0$. -/
theorem isFirmlyNonexpansive_rescaledProxOp
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    {g₀ : X → EReal} (hg₀ : VariationalAnalysis.InGamma0 g₀)
    {lam μ : ℕ → ℝ} (hlam : ∀ n, 0 < lam n) (hμ : ∀ n, 0 < μ n)
    {chiBar : ℝ} (hχ : 0 ≤ chiBar) (n : ℕ) :
    IsFirmlyNonexpansive (rescaledProxOp g₀ lam μ chiBar n) := by
  have hstep : rescaledProxStep lam μ chiBar n =
      Real.toNNReal ((Real.toNNReal (lam n) : ℝ) * μ n /
        (1 + (Real.toNNReal (lam n) : ℝ) * (μ n * chiBar))) := by
    rw [rescaledProxStep_def, rescaledChi_def, Real.coe_toNNReal _ (hlam n).le]
  rw [rescaledProxOp_def, hstep]
  exact VariationalAnalysis.isFirmlyNonexpansive_proximalOp_rescaled hg₀ (hμ n) hχ
    (Real.toNNReal_pos.2 (hlam n))

/-- Distributivity of real powers over finite products of nonnegative reals. -/
theorem real_finset_prod_rpow {α : Type*} (s : Finset α) (f : α → ℝ)
    (hf : ∀ x ∈ s, 0 ≤ f x) (r : ℝ) :
    (∏ x ∈ s, f x) ^ r = ∏ x ∈ s, f x ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)),
      ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)]

private lemma diagQuadMaxEig_le_add {a c d : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    Real.diagQuadMaxEig a c d ≤ a + c + d := by
  have hdiscr : (a + c + d) ^ 2 - 4 * a * d ≤ (a + c + d) ^ 2 := sub_le_self _ (by positivity)
  have hsqrt := (Real.sqrt_le_sqrt hdiscr).trans_eq (Real.sqrt_sq (by positivity))
  rw [Real.diagQuadMaxEig_def]
  linarith

/-- Nonnegativity of `vnnSpectralA` whenever the weights $\varpi$ are positive. -/
theorem vnnSpectralA_nonneg {ι : Type*} (ϖ βT : ι → ℝ) (βD : ℕ → ι → ℝ)
    (lam μ η : ℕ → ℝ) (chiBar : ℝ) (i n : ℕ) (hpos : ∀ p, 0 < ϖ p) :
    0 ≤ vnnSpectralA ϖ βT βD lam μ η chiBar i n := by
  by_cases hne : Nonempty ι
  · exact Real.iSup_nonneg fun p ↦ by
      have := hpos p
      exact Real.diagQuadMaxEig_nonneg (sq_nonneg _) (by positivity) (sq_nonneg _)
  · have : IsEmpty ι := not_nonempty_iff.mp hne
    simp [vnnSpectralA]

/-- Boundedness above of the `Real.diagQuadMaxEig` family defining `vnnSpectralA`. -/
theorem bddAbove_vnnSpectralA_range {ι : Type*} (ϖ βT : ι → ℝ) (βD : ℕ → ι → ℝ)
    (lam μ η : ℕ → ℝ) (chiBar : ℝ) (i n : ℕ) (hpos : ∀ p, 0 < ϖ p)
    (h1 : BddAbove (Set.range fun p ↦ |eigBetaProd βT βD lam μ chiBar i n p|))
    (h2 : BddAbove (Set.range fun p ↦ |eigTildeBeta βT βD lam μ η chiBar i n p|))
    {wMax : ℝ} (hwMax : 0 < wMax) (hup : ∀ p, ϖ p ≤ wMax) :
    BddAbove (Set.range fun p : ι ↦
      Real.diagQuadMaxEig (eigBetaProd βT βD lam μ chiBar i n p ^ 2)
        (ϖ p * eigTildeBeta βT βD lam μ η chiBar i n p ^ 2) (etaProd η i n ^ 2)) := by
  obtain ⟨C₁, hC₁⟩ := h1
  obtain ⟨C₂, hC₂⟩ := h2
  refine ⟨max C₁ 0 ^ 2 + wMax * max C₂ 0 ^ 2 + etaProd η i n ^ 2, ?_⟩
  rintro _ ⟨p, rfl⟩
  have hβ₁ : eigBetaProd βT βD lam μ chiBar i n p ^ 2 ≤ max C₁ 0 ^ 2 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
      ((hC₁ ⟨p, rfl⟩).trans (le_max_left _ _)) 2
  have hβ₂ : ϖ p * eigTildeBeta βT βD lam μ η chiBar i n p ^ 2 ≤ wMax * max C₂ 0 ^ 2 := by
    have hs : eigTildeBeta βT βD lam μ η chiBar i n p ^ 2 ≤ max C₂ 0 ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
        ((hC₂ ⟨p, rfl⟩).trans (le_max_left _ _)) 2
    exact mul_le_mul (hup p) hs (sq_nonneg _) hwMax.le
  have := hpos p
  exact (diagQuadMaxEig_le_add (sq_nonneg _) (by positivity) (sq_nonneg _)).trans (by linarith)

private lemma lipVNN_theta_bounds_of_normSlice_eq {X E : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (e : E ≃L[ℝ] X) (W V : ℕ → X →L[ℝ] X) (η : ℕ → ℝ) {m : ℕ}
    (hm : 1 ≤ m) (A : ℕ → ℕ → ℝ) (hA_nonneg : ∀ i n, 0 ≤ A i n)
    (hslice : ∀ {i n : ℕ}, 1 ≤ i → i ≤ n + 1 →
      ‖linSlice (fun k ↦ vnnBlockOp e (W (k + 1)) (V (k + 1)) (η (k + 1))) (i - 1) n‖ =
        Real.sqrt (A i n)) :
    let USeq : ℕ → WithLp 2 (X × E) →L[ℝ] WithLp 2 (X × E) :=
      fun k ↦ vnnBlockOp e (W (k + 1)) (V (k + 1)) (η (k + 1))
    let θ := cascadeRecTheta (fun i j ↦ Real.sqrt (A (i + 1) j)) m
    (∀ n ≤ m, cascadeTheta USeq n = cascadeRecTheta (fun i j ↦ Real.sqrt (A (i + 1) j)) n) ∧
      Real.sqrt (A 1 m) ≤ θ / (2 : ℝ) ^ (m - 1) ∧
      θ / (2 : ℝ) ^ (m - 1) ≤ (∏ n ∈ Finset.Icc 1 m, A n n) ^ (1 / 2 : ℝ) := by
  intro USeq θ
  have hθ : ∀ n ≤ m, cascadeTheta USeq n =
      cascadeRecTheta (fun i j ↦ Real.sqrt (A (i + 1) j)) n := by
    intro n hn
    rw [cascadeTheta_def]
    exact cascadeRecTheta_congr
      (fun i j hij _ ↦ hslice (Nat.succ_pos i) (Nat.succ_le_succ hij.le)) n hn
  have hθ_m : cascadeTheta USeq m = θ := hθ m (le_refl m)
  have hlow_bd := norm_linSlice_le_cascadeTheta_div USeq hm
  rw [hθ_m] at hlow_bd
  have h0m : ‖linSlice USeq 0 m‖ = Real.sqrt (A 1 m) := by
    simpa only [Nat.sub_self] using hslice (le_refl 1) (Nat.le_add_left 1 m)
  rw [h0m] at hlow_bd
  have hupp_bd := cascadeTheta_div_le_prod_norm USeq hm
  rw [hθ_m] at hupp_bd
  have hprod_eq : ∏ k ∈ Finset.range m, ‖USeq k‖ =
      (∏ n ∈ Finset.Icc 1 m, A n n) ^ (1 / 2 : ℝ) := by
    have hshift : ∏ k ∈ Finset.range m, ‖USeq k‖ =
        ∏ n ∈ Finset.Icc 1 m, Real.sqrt (A n n) := by
      refine Finset.prod_bij (fun k _ ↦ k + 1) (fun k hk ↦ ?_) (fun k₁ _ k₂ _ h ↦ by omega)
        (fun n hn ↦ ⟨n - 1, ?_, by have := (Finset.mem_Icc.mp hn).1; omega⟩) (fun k _ ↦ ?_)
      · have := Finset.mem_range.mp hk
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · have := Finset.mem_Icc.mp hn
        exact Finset.mem_range.mpr (by omega)
      · have hk_slice := hslice (Nat.succ_pos k) (Nat.le_succ (k + 1))
        change ‖linSlice USeq k (k + 1)‖ = Real.sqrt (A (k + 1) (k + 1)) at hk_slice
        rwa [linSlice_step USeq k] at hk_slice
    rw [hshift]
    simp_rw [Real.sqrt_eq_rpow]
    exact (real_finset_prod_rpow (Finset.Icc 1 m) _
      (fun n _ ↦ hA_nonneg n n) (1 / 2 : ℝ)).symm
  exact ⟨hθ, hlow_bd, hupp_bd.trans_eq hprod_eq⟩

private lemma lipVNN_of_normSlice_eq {X E : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (e : E ≃L[ℝ] X) (W V : ℕ → X →L[ℝ] X) (η : ℕ → ℝ) (R : ℕ → X → X) {m : ℕ}
    (hm : 1 ≤ m) (hR : ∀ k < m, IsFirmlyNonexpansive (R (k + 1))) (A : ℕ → ℕ → ℝ)
    (hA_nonneg : ∀ i n, 0 ≤ A i n)
    (hslice : ∀ {i n : ℕ}, 1 ≤ i → i ≤ n + 1 →
      ‖linSlice (fun k ↦ vnnBlockOp e (W (k + 1)) (V (k + 1)) (η (k + 1))) (i - 1) n‖ =
        Real.sqrt (A i n)) :
    let USeq : ℕ → WithLp 2 (X × E) →L[ℝ] WithLp 2 (X × E) :=
      fun k ↦ vnnBlockOp e (W (k + 1)) (V (k + 1)) (η (k + 1))
    let θ := cascadeRecTheta (fun i j ↦ Real.sqrt (A (i + 1) j)) m
    (∀ n ≤ m, cascadeTheta USeq n = cascadeRecTheta (fun i j ↦ Real.sqrt (A (i + 1) j)) n) ∧
      LipschitzWith (Real.toNNReal (θ / (2 : ℝ) ^ (m - 1))) (vnnLayer e W V η R m) ∧
      Real.sqrt (A 1 m) ≤ θ / (2 : ℝ) ^ (m - 1) ∧
      θ / (2 : ℝ) ^ (m - 1) ≤ (∏ n ∈ Finset.Icc 1 m, A n n) ^ (1 / 2 : ℝ) := by
  intro USeq θ
  obtain ⟨hθ, hlow_bd, hupp_bd⟩ := lipVNN_theta_bounds_of_normSlice_eq e W V η hm A hA_nonneg hslice
  let QSeq : ℕ → WithLp 2 (X × E) → WithLp 2 (X × E) := fun k ↦ vnnNonlinOp (R (k + 1))
  have hQ : ∀ k < m, IsFirmlyNonexpansive (QSeq k) := fun k hk ↦
    isFirmlyNonexpansive_vnnNonlinOp (hR k hk)
  have hLip := lipschitzWith_cascadedLayer USeq QSeq hm hQ
  change LipschitzWith (Real.toNNReal (cascadeTheta USeq m / (2 : ℝ) ^ (m - 1)))
    (vnnLayer e W V η R m) at hLip
  rw [hθ m (le_refl m)] at hLip
  exact ⟨hθ, hLip, hlow_bd, hupp_bd⟩

private lemma ab_bias_of_normSlice_eq {X E : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (e : E ≃L[ℝ] X) (W V : ℕ → X →L[ℝ] X) (η : ℕ → ℝ) (R : ℕ → X → X) {m : ℕ}
    (hm : 1 ≤ m) (hR : ∀ k < m, IsFirmlyNonexpansive (R (k + 1))) (A : ℕ → ℕ → ℝ)
    (hslice : ∀ {i n : ℕ}, 1 ≤ i → i ≤ n + 1 →
      ‖linSlice (fun k ↦ vnnBlockOp e (W (k + 1)) (V (k + 1)) (η (k + 1))) (i - 1) n‖ =
        Real.sqrt (A i n))
    {α bVal : ℝ} (hα : α ∈ Set.Icc (1 / 2 : ℝ) 1)
    (hB : ‖linSlice (fun k ↦ vnnBlockOp e (W (k + 1)) (V (k + 1)) (η (k + 1))) 0 m -
        ((2 : ℝ) ^ m * (1 - α)) • ContinuousLinearMap.id ℝ (WithLp 2 (X × E))‖ =
      Real.sqrt bVal)
    (hcond : Real.sqrt bVal - Real.sqrt (A 1 m) ≤
      (2 : ℝ) ^ m * α - 2 * cascadeRecTheta (fun i j ↦ Real.sqrt (A (i + 1) j)) m) :
    CascadedRelaxedAveraged α (vnnLayer e W V η R m) := by
  let USeq : ℕ → WithLp 2 (X × E) →L[ℝ] WithLp 2 (X × E) :=
    fun k ↦ vnnBlockOp e (W (k + 1)) (V (k + 1)) (η (k + 1))
  let QSeq : ℕ → WithLp 2 (X × E) → WithLp 2 (X × E) := fun k ↦ vnnNonlinOp (R (k + 1))
  have hQ : ∀ k < m, IsFirmlyNonexpansive (QSeq k) := fun k hk ↦
    isFirmlyNonexpansive_vnnNonlinOp (hR k hk)
  have hθ : cascadeTheta USeq m = cascadeRecTheta (fun i j ↦ Real.sqrt (A (i + 1) j)) m := by
    rw [cascadeTheta_def]
    exact cascadeRecTheta_congr
      (fun i j hij _ ↦ hslice (Nat.succ_pos i) (Nat.succ_le_succ hij.le)) m (le_refl m)
  have h0m : ‖linSlice USeq 0 m‖ = Real.sqrt (A 1 m) := by
    simpa only [Nat.sub_self] using hslice (le_refl 1) (Nat.le_add_left 1 m)
  have hrefl : (LinearIsometryEquiv.refl ℝ
      (WithLp 2 (X × E))).toContinuousLinearEquiv.toContinuousLinearMap =
      ContinuousLinearMap.id ℝ _ := by
    ext; rfl
  have hcond' : ‖(LinearIsometryEquiv.refl ℝ _).toContinuousLinearEquiv.toContinuousLinearMap.comp
      (linSlice USeq 0 m) - ((2 : ℝ) ^ m * (1 - α)) • ContinuousLinearMap.id ℝ _‖ -
      ‖linSlice USeq 0 m‖ + 2 * cascadeTheta USeq m ≤ (2 : ℝ) ^ m * α := by
    rw [hrefl, ContinuousLinearMap.id_comp, hB, h0m, hθ]
    linarith
  exact cascadedRelaxedAveraged_of_norm_le USeq QSeq hm hQ
    (LinearIsometryEquiv.refl ℝ _) hα hcond'

section WeightedNormTheorems

variable {ι X Y Z : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]

/-- **Lemma `e:normUni-bias` and Remark `re:weightednorm` / Appendix A**:
on the weighted product space $X \times_\varpi X$ ($0 < w_{\min} \le \varpi_p \le w_{\max}$),
for every $1 \le i \le n$, $\|U_n \circ \cdots \circ U_i\| = \sqrt{a_{i,n}}$. -/
theorem norm_linSlice_vnnWeighted_eq (v : HilbertBasis ι ℝ X) (T : X →L[ℝ] Y) (D : ℕ → X →L[ℝ] Z)
    (βT : ι → ℝ) (βD : ℕ → ι → ℝ)
    (hT : ∀ p, (T.adjoint.comp T) (v p) = βT p • v p)
    (hD : ∀ n p, ((D n).adjoint.comp (D n)) (v p) = βD n p • v p)
    {ϖ : ι → ℝ} (hpos : ∀ p, 0 < ϖ p) {wMin wMax : ℝ} (hwMin : 0 < wMin)
    (hlow : ∀ p, wMin ≤ ϖ p) (hwMax : 0 < wMax) (hup : ∀ p, ϖ p ≤ wMax)
    (lam μ η : ℕ → ℝ) (chiBar : ℝ) {i n : ℕ} (hi : 1 ≤ i) (hin : i ≤ n + 1) :
    let e := v.weightedEquiv hpos hwMin hlow hwMax hup
    let USeq := fun k ↦ vnnBlockOp e (rescaledStateOp T D lam μ chiBar (k + 1))
      (rescaledBiasOp lam μ chiBar (k + 1)) (η (k + 1))
    ‖linSlice USeq (i - 1) n‖ = Real.sqrt (vnnSpectralA ϖ βT βD lam μ η chiBar i n) := by
  intro e USeq
  have hslice := linSlice_vnnBlockOp_eq e (rescaledBiasOp lam μ chiBar)
    (rescaledStateOp T D lam μ chiBar) η hi hin
  change ‖linSlice USeq (i - 1) n‖ = _
  rw [hslice, vnnBlockOp_def]
  have hbdd1 : BddAbove (Set.range fun p ↦ |eigBetaProd βT βD lam μ chiBar i n p|) :=
    bddAbove_abs_of_eigenvector v (rangeProdW (rescaledStateOp T D lam μ chiBar) i n) _
      (rangeProdW_rescaled_eig v T D βT βD hT hD lam μ chiBar i n)
  have hbdd2 : BddAbove (Set.range fun p ↦ |eigTildeBeta βT βD lam μ η chiBar i n p|) :=
    bddAbove_abs_of_eigenvector v
      (leakageBiasOp (rescaledBiasOp lam μ chiBar) (rescaledStateOp T D lam μ chiBar) η i n) _
      (leakageBiasOp_rescaled_eig v T D βT βD hT hD lam μ η chiBar i n)
  have h1 := rangeProdW_rescaled_eq_diagonalCLM v T D βT βD hT hD lam μ chiBar i n hbdd1
  have h2 := leakageBiasOp_rescaled_eq_diagonalCLM v T D βT βD hT hD lam μ η chiBar i n hbdd2
  rw [h1, h2]
  have hsq := v.opNorm_sq_blockOp_weighted_eq hbdd1 hbdd2 hpos hwMin hlow hwMax hup (etaProd η i n)
  dsimp only at hsq
  have hnorm_sq : ‖ContinuousLinearMap.blockOp
      (v.diagonalCLM (eigBetaProd βT βD lam μ chiBar i n) hbdd1)
      ((v.diagonalCLM (eigTildeBeta βT βD lam μ η chiBar i n) hbdd2).comp
        e.toContinuousLinearMap)
      0 (etaProd η i n • ContinuousLinearMap.id ℝ (v.WeightedScale ϖ hpos))‖ ^ 2 =
      vnnSpectralA ϖ βT βD lam μ η chiBar i n := hsq
  rw [← hnorm_sq, Real.sqrt_sq (norm_nonneg _)]

/-- Exact identification of the recursive cascade parameter `cascadeTheta` of the weighted VNN
with `vnnSpectralTheta` (`\theta_n = \sum_{i=1}^n \theta_{i-1} \sqrt{a_{i,n}}`). -/
theorem cascadeTheta_vnnWeighted_eq (v : HilbertBasis ι ℝ X) (T : X →L[ℝ] Y) (D : ℕ → X →L[ℝ] Z)
    (βT : ι → ℝ) (βD : ℕ → ι → ℝ)
    (hT : ∀ p, (T.adjoint.comp T) (v p) = βT p • v p)
    (hD : ∀ n p, ((D n).adjoint.comp (D n)) (v p) = βD n p • v p)
    {ϖ : ι → ℝ} (hpos : ∀ p, 0 < ϖ p) {wMin wMax : ℝ} (hwMin : 0 < wMin)
    (hlow : ∀ p, wMin ≤ ϖ p) (hwMax : 0 < wMax) (hup : ∀ p, ϖ p ≤ wMax)
    (lam μ η : ℕ → ℝ) (chiBar : ℝ) (m : ℕ) :
    let e := v.weightedEquiv hpos hwMin hlow hwMax hup
    let USeq := fun k ↦ vnnBlockOp e (rescaledStateOp T D lam μ chiBar (k + 1))
      (rescaledBiasOp lam μ chiBar (k + 1)) (η (k + 1))
    ∀ n ≤ m, cascadeTheta USeq n = vnnSpectralTheta ϖ βT βD lam μ η chiBar n := by
  intro e USeq n hnm
  rw [cascadeTheta_def, vnnSpectralTheta_def]
  exact cascadeRecTheta_congr (fun i j hij _ ↦
    norm_linSlice_vnnWeighted_eq v T D βT βD hT hD hpos hwMin hlow hwMax hup lam μ η
      chiBar (Nat.succ_pos i) (Nat.succ_le_succ hij.le)) n hnm

/-- **Proposition `p:LipVNN-bias` (weighted product norm)**:
for any $m \ge 1$, the $m$-layer virtual neural network with $g = g_0 + \overline{\chi}\,
\frac{1}{2}\|\cdot\|^2$ ($g_0 \in \Gamma_0(X)$, $\lambda_n, \mu_n > 0$) is
$(\theta_m / 2^{m-1})$-Lipschitz on `WithLp 2 (X × v.WeightedScale ϖ hpos)` and satisfies
$$\sqrt{a_{1,m}} \le \frac{\theta_m}{2^{m-1}} \le \Bigl(\prod_{n=1}^m a_{n,n}\Bigr)^{1/2}.$$ -/
theorem prop_lipVNN_bias_weighted (v : HilbertBasis ι ℝ X) (T : X →L[ℝ] Y) (D : ℕ → X →L[ℝ] Z)
    (βT : ι → ℝ) (βD : ℕ → ι → ℝ)
    (hT : ∀ p, (T.adjoint.comp T) (v p) = βT p • v p)
    (hD : ∀ n p, ((D n).adjoint.comp (D n)) (v p) = βD n p • v p)
    {ϖ : ι → ℝ} (hpos : ∀ p, 0 < ϖ p) {wMin wMax : ℝ} (hwMin : 0 < wMin)
    (hlow : ∀ p, wMin ≤ ϖ p) (hwMax : 0 < wMax) (hup : ∀ p, ϖ p ≤ wMax)
    {g₀ : X → EReal} (hg₀ : VariationalAnalysis.InGamma0 g₀)
    {lam μ : ℕ → ℝ} (hlam : ∀ n, 0 < lam n) (hμ : ∀ n, 0 < μ n) (chiBar : ℝ) (hχ : 0 ≤ chiBar)
    (η : ℕ → ℝ) {m : ℕ} (hm : 1 ≤ m) :
    let e := v.weightedEquiv hpos hwMin hlow hwMax hup
    let S := vnnLayer e (rescaledStateOp T D lam μ chiBar) (rescaledBiasOp lam μ chiBar) η
      (rescaledProxOp g₀ lam μ chiBar) m
    let θ := vnnSpectralTheta ϖ βT βD lam μ η chiBar m
    LipschitzWith (Real.toNNReal (θ / (2 : ℝ) ^ (m - 1))) S ∧
      Real.sqrt (vnnSpectralA ϖ βT βD lam μ η chiBar 1 m) ≤ θ / (2 : ℝ) ^ (m - 1) ∧
      θ / (2 : ℝ) ^ (m - 1) ≤
        (∏ n ∈ Finset.Icc 1 m, vnnSpectralA ϖ βT βD lam μ η chiBar n n) ^ (1 / 2 : ℝ) := by
  intro e S θ
  have hmain := lipVNN_of_normSlice_eq e (rescaledStateOp T D lam μ chiBar)
    (rescaledBiasOp lam μ chiBar) η (rescaledProxOp g₀ lam μ chiBar) hm
    (fun k _ ↦ isFirmlyNonexpansive_rescaledProxOp hg₀ hlam hμ hχ (k + 1))
    (vnnSpectralA ϖ βT βD lam μ η chiBar)
    (fun i n ↦ vnnSpectralA_nonneg ϖ βT βD lam μ η chiBar i n hpos)
    (fun hi hin ↦ norm_linSlice_vnnWeighted_eq v T D βT βD hT hD hpos hwMin hlow hwMax hup
      lam μ η chiBar hi hin)
  exact hmain.2

/-- **Corollary `\eqref{e:looserLipb}`**: simplified spectral lower and upper bounds on
$\theta_m / 2^{m-1}$:
$$\sup_p \max\Bigl\{\Bigl|\prod_{n=1}^m \beta_p^{(n)}\Bigr|,
\sqrt{\varpi_p \widetilde{\beta}_{1,m,p}^2 + \eta_{1,m}^2}\Bigr\}
\le \frac{\theta_m}{2^{m-1}}
\le \prod_{n=1}^m \Bigl(\sup_p \Bigl((\beta_p^{(n)})^2 +
\varpi_p\Bigl(\frac{\lambda_n}{1 + \lambda_n \chi_n}\Bigr)^2 + \eta_n^2\Bigr)\Bigr)^{1/2}.$$
-/
theorem cor_looserLipb (v : HilbertBasis ι ℝ X) (T : X →L[ℝ] Y) (D : ℕ → X →L[ℝ] Z)
    (βT : ι → ℝ) (βD : ℕ → ι → ℝ)
    (hT : ∀ p, (T.adjoint.comp T) (v p) = βT p • v p)
    (hD : ∀ n p, ((D n).adjoint.comp (D n)) (v p) = βD n p • v p)
    {ϖ : ι → ℝ} (hpos : ∀ p, 0 < ϖ p) {wMin wMax : ℝ} (hwMin : 0 < wMin)
    (hlow : ∀ p, wMin ≤ ϖ p) (hwMax : 0 < wMax) (hup : ∀ p, ϖ p ≤ wMax)
    (lam μ : ℕ → ℝ) (chiBar : ℝ) (η : ℕ → ℝ) {m : ℕ} (hm : 1 ≤ m) :
    let θ := vnnSpectralTheta ϖ βT βD lam μ η chiBar m
    (⨆ p : ι, max |eigBetaProd βT βD lam μ chiBar 1 m p|
        (Real.sqrt (ϖ p * eigTildeBeta βT βD lam μ η chiBar 1 m p ^ 2 + etaProd η 1 m ^ 2))) ≤
      θ / (2 : ℝ) ^ (m - 1) ∧
    θ / (2 : ℝ) ^ (m - 1) ≤
      ∏ n ∈ Finset.Icc 1 m,
        (⨆ p : ι, (eigBeta βT βD lam μ chiBar n p ^ 2 +
          ϖ p * (lam n / (1 + lam n * rescaledChi μ chiBar n)) ^ 2 + η n ^ 2)) ^ (1 / 2 : ℝ) := by
  intro θ
  let e := v.weightedEquiv hpos hwMin hlow hwMax hup
  obtain ⟨_, hlow_bd, hupp_bd⟩ := lipVNN_theta_bounds_of_normSlice_eq e
    (rescaledStateOp T D lam μ chiBar) (rescaledBiasOp lam μ chiBar) η hm
    (vnnSpectralA ϖ βT βD lam μ η chiBar)
    (fun i n ↦ vnnSpectralA_nonneg ϖ βT βD lam μ η chiBar i n hpos)
    (fun hi hin ↦ norm_linSlice_vnnWeighted_eq v T D βT βD hT hD hpos hwMin hlow hwMax hup
      lam μ η chiBar hi hin)
  have h1 : BddAbove (Set.range fun p ↦ |eigBetaProd βT βD lam μ chiBar 1 m p|) :=
    bddAbove_abs_of_eigenvector v _ _ (rangeProdW_rescaled_eig v T D βT βD hT hD lam μ chiBar 1 m)
  have h2 : BddAbove (Set.range fun p ↦ |eigTildeBeta βT βD lam μ η chiBar 1 m p|) :=
    bddAbove_abs_of_eigenvector v _ _
      (leakageBiasOp_rescaled_eig v T D βT βD hT hD lam μ η chiBar 1 m)
  have hbddA := bddAbove_vnnSpectralA_range ϖ βT βD lam μ η chiBar 1 m hpos h1 h2 hwMax hup
  refine ⟨?_, ?_⟩
  · by_cases hne : Nonempty ι
    · refine (ciSup_le fun p ↦ ?_).trans hlow_bd
      have hAp := le_ciSup hbddA p
      have hp_pos := hpos p
      have hleft : |eigBetaProd βT βD lam μ chiBar 1 m p| ≤
          Real.sqrt (vnnSpectralA ϖ βT βD lam μ η chiBar 1 m) := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt
          ((Real.left_le_diagQuadMaxEig (sq_nonneg _) (by positivity)).trans hAp)
      have hright : Real.sqrt (ϖ p * eigTildeBeta βT βD lam μ η chiBar 1 m p ^ 2 +
            etaProd η 1 m ^ 2) ≤
          Real.sqrt (vnnSpectralA ϖ βT βD lam μ η chiBar 1 m) :=
        Real.sqrt_le_sqrt ((Real.add_le_diagQuadMaxEig (sq_nonneg _) (by positivity)).trans hAp)
      exact max_le hleft hright
    · have : IsEmpty ι := not_nonempty_iff.mp hne
      simpa using div_nonneg (vnnSpectralTheta_nonneg ϖ βT βD lam μ η chiBar m) (by positivity)
  · refine hupp_bd.trans ?_
    have hterm : ∀ n ∈ Finset.Icc 1 m,
        vnnSpectralA ϖ βT βD lam μ η chiBar n n ≤
          ⨆ p : ι, (eigBeta βT βD lam μ chiBar n p ^ 2 +
            ϖ p * (lam n / (1 + lam n * rescaledChi μ chiBar n)) ^ 2 + η n ^ 2) := by
      intro n hn
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have h1n : BddAbove (Set.range fun p ↦ |eigBeta βT βD lam μ chiBar n p|) :=
        bddAbove_abs_of_eigenvector v _ _ (rescaledStateOp_eig v T D βT βD hT hD lam μ chiBar n)
      obtain ⟨C, hC⟩ := h1n
      have hbdd_sum : BddAbove (Set.range fun p : ι ↦ eigBeta βT βD lam μ chiBar n p ^ 2 +
          ϖ p * (lam n / (1 + lam n * rescaledChi μ chiBar n)) ^ 2 + η n ^ 2) := by
        refine ⟨max C 0 ^ 2 + wMax * (lam n / (1 + lam n * rescaledChi μ chiBar n)) ^ 2 +
          η n ^ 2, ?_⟩
        rintro _ ⟨p, rfl⟩
        have hβsq : eigBeta βT βD lam μ chiBar n p ^ 2 ≤ max C 0 ^ 2 := by
          simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
            ((hC ⟨p, rfl⟩).trans (le_max_left _ _)) 2
        have hϖsq : ϖ p * (lam n / (1 + lam n * rescaledChi μ chiBar n)) ^ 2 ≤
            wMax * (lam n / (1 + lam n * rescaledChi μ chiBar n)) ^ 2 :=
          mul_le_mul_of_nonneg_right (hup p) (sq_nonneg _)
        linarith
      by_cases hne : Nonempty ι
      · refine ciSup_le fun p ↦ ?_
        have := hpos p
        have hle := diagQuadMaxEig_le_add (sq_nonneg (eigBetaProd βT βD lam μ chiBar n n p))
          (mul_nonneg (hpos p).le (sq_nonneg (eigTildeBeta βT βD lam μ η chiBar n n p)))
          (sq_nonneg (etaProd η n n))
        conv_rhs at hle =>
          rw [eigBetaProd_self, eigTildeBeta_self _ _ _ _ _ _ hn1, etaProd_self η n]
        exact hle.trans (le_ciSup hbdd_sum p)
      · have : IsEmpty ι := not_nonempty_iff.mp hne
        simp [vnnSpectralA_def]
    have hprod_le : ∏ n ∈ Finset.Icc 1 m, vnnSpectralA ϖ βT βD lam μ η chiBar n n ≤
        ∏ n ∈ Finset.Icc 1 m, ⨆ p : ι, (eigBeta βT βD lam μ chiBar n p ^ 2 +
          ϖ p * (lam n / (1 + lam n * rescaledChi μ chiBar n)) ^ 2 + η n ^ 2) := by
      gcongr with n hn
      · exact fun n _ ↦ vnnSpectralA_nonneg ϖ βT βD lam μ η chiBar n n hpos
      · exact hterm n hn
    have hrpow : (∏ n ∈ Finset.Icc 1 m, vnnSpectralA ϖ βT βD lam μ η chiBar n n) ^ (1 / 2 : ℝ) ≤
        (∏ n ∈ Finset.Icc 1 m, ⨆ p : ι, (eigBeta βT βD lam μ chiBar n p ^ 2 +
          ϖ p * (lam n / (1 + lam n * rescaledChi μ chiBar n)) ^ 2 + η n ^ 2)) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow
        (Finset.prod_nonneg fun n _ ↦ vnnSpectralA_nonneg ϖ βT βD lam μ η chiBar n n hpos)
        hprod_le (by norm_num)
    refine hrpow.trans_eq ?_
    exact real_finset_prod_rpow (Finset.Icc 1 m) _ (fun n _ ↦ by
      by_cases hne : Nonempty ι
      · exact Real.iSup_nonneg fun p ↦ by have := hpos p; positivity
      · have : IsEmpty ι := not_nonempty_iff.mp hne; simp) (1 / 2 : ℝ)

/-- Exact norm formula $\|U_m \circ \cdots \circ U_1 - 2^m(1-\alpha)\mathrm{id}\| =
\sqrt{b_\alpha}$ needed in Proposition `prop:ab-bias`. -/
theorem norm_linSlice_vnnWeighted_sub_eq (v : HilbertBasis ι ℝ X) (T : X →L[ℝ] Y)
    (D : ℕ → X →L[ℝ] Z) (βT : ι → ℝ) (βD : ℕ → ι → ℝ)
    (hT : ∀ p, (T.adjoint.comp T) (v p) = βT p • v p)
    (hD : ∀ n p, ((D n).adjoint.comp (D n)) (v p) = βD n p • v p)
    {ϖ : ι → ℝ} (hpos : ∀ p, 0 < ϖ p) {wMin wMax : ℝ} (hwMin : 0 < wMin)
    (hlow : ∀ p, wMin ≤ ϖ p) (hwMax : 0 < wMax) (hup : ∀ p, ϖ p ≤ wMax)
    (lam μ η : ℕ → ℝ) (chiBar : ℝ) (m : ℕ) (α : ℝ) :
    let e := v.weightedEquiv hpos hwMin hlow hwMax hup
    let USeq := fun k ↦ vnnBlockOp e (rescaledStateOp T D lam μ chiBar (k + 1))
      (rescaledBiasOp lam μ chiBar (k + 1)) (η (k + 1))
    let γ_α : ℝ := (2 : ℝ) ^ m * (1 - α)
    ‖linSlice USeq 0 m - γ_α • ContinuousLinearMap.id ℝ _‖ =
      Real.sqrt (vnnSpectralB ϖ βT βD lam μ η chiBar m α) := by
  intro e USeq γ_α
  have hm1 : 1 ≤ m + 1 := Nat.le_add_left 1 m
  have hslice := linSlice_vnnBlockOp_eq e (rescaledBiasOp lam μ chiBar)
    (rescaledStateOp T D lam μ chiBar) η (le_refl 1) hm1
  change ‖linSlice USeq 0 m - γ_α • ContinuousLinearMap.id ℝ _‖ = _
  rw [Nat.sub_self] at hslice
  rw [hslice]
  have hsub_block :
      vnnBlockOp e (rangeProdW (rescaledStateOp T D lam μ chiBar) 1 m)
          (leakageBiasOp (rescaledBiasOp lam μ chiBar) (rescaledStateOp T D lam μ chiBar) η 1 m)
          (etaProd η 1 m) -
        γ_α • ContinuousLinearMap.id ℝ (WithLp 2 (X × v.WeightedScale ϖ hpos)) =
      ContinuousLinearMap.blockOp
        (rangeProdW (rescaledStateOp T D lam μ chiBar) 1 m - γ_α • ContinuousLinearMap.id ℝ X)
        ((leakageBiasOp (rescaledBiasOp lam μ chiBar) (rescaledStateOp T D lam μ chiBar) η 1 m).comp
          e.toContinuousLinearMap)
        0 ((etaProd η 1 m - γ_α) • ContinuousLinearMap.id ℝ (v.WeightedScale ϖ hpos)) := by
    apply ContinuousLinearMap.ext
    intro z
    apply WithLp.ofLp_injective 2
    rw [sub_apply, smul_apply, ContinuousLinearMap.coe_id', id_eq, vnnBlockOp_apply,
      ContinuousLinearMap.blockOp_apply]
    refine Prod.ext ?_ ?_
    · change (rangeProdW (rescaledStateOp T D lam μ chiBar) 1 m z.fst +
          leakageBiasOp (rescaledBiasOp lam μ chiBar) (rescaledStateOp T D lam μ chiBar) η 1 m
            (e z.snd)) - γ_α • z.fst =
        (rangeProdW (rescaledStateOp T D lam μ chiBar) 1 m -
          γ_α • ContinuousLinearMap.id ℝ X) z.fst +
          leakageBiasOp (rescaledBiasOp lam μ chiBar) (rescaledStateOp T D lam μ chiBar) η 1 m
            (e z.snd)
      simp only [sub_apply, smul_apply, ContinuousLinearMap.coe_id', id_eq]
      module
    · change etaProd η 1 m • z.snd - γ_α • z.snd =
        (0 : X →L[ℝ] v.WeightedScale ϖ hpos) z.fst + (etaProd η 1 m - γ_α) • z.snd
      simp only [zero_apply, zero_add]
      module
  rw [hsub_block]
  have hWsub_eig : ∀ p, (rangeProdW (rescaledStateOp T D lam μ chiBar) 1 m -
      γ_α • ContinuousLinearMap.id ℝ X) (v p) =
      (eigBetaProd βT βD lam μ chiBar 1 m p - γ_α) • v p := fun p ↦ by
    simp only [sub_apply, smul_apply, ContinuousLinearMap.coe_id', id_eq,
      rangeProdW_rescaled_eig v T D βT βD hT hD lam μ chiBar 1 m p, sub_smul]
  have hbdd1 : BddAbove (Set.range fun p ↦ |eigBetaProd βT βD lam μ chiBar 1 m p - γ_α|) :=
    bddAbove_abs_of_eigenvector v _ _ hWsub_eig
  have hbdd2 : BddAbove (Set.range fun p ↦ |eigTildeBeta βT βD lam μ η chiBar 1 m p|) :=
    bddAbove_abs_of_eigenvector v _ _
      (leakageBiasOp_rescaled_eig v T D βT βD hT hD lam μ η chiBar 1 m)
  have h1 := clm_eq_diagonalCLM_of_eigenvector v _ _ hWsub_eig hbdd1
  have h2 := leakageBiasOp_rescaled_eq_diagonalCLM v T D βT βD hT hD lam μ η chiBar 1 m hbdd2
  rw [h1, h2]
  have hsq := v.opNorm_sq_blockOp_weighted_eq hbdd1 hbdd2 hpos hwMin hlow hwMax hup
    (etaProd η 1 m - γ_α)
  dsimp only at hsq
  have hnorm_sq : ‖ContinuousLinearMap.blockOp
      (v.diagonalCLM (fun p ↦ eigBetaProd βT βD lam μ chiBar 1 m p - γ_α) hbdd1)
      ((v.diagonalCLM (eigTildeBeta βT βD lam μ η chiBar 1 m) hbdd2).comp
        e.toContinuousLinearMap)
      0 ((etaProd η 1 m - γ_α) • ContinuousLinearMap.id ℝ (v.WeightedScale ϖ hpos))‖ ^ 2 =
      vnnSpectralB ϖ βT βD lam μ η chiBar m α := hsq
  rw [← hnorm_sq, Real.sqrt_sq (norm_nonneg _)]

/-- **Proposition `prop:ab-bias`** (relaxed form for $\alpha \in [1/2, 1]$ and strict
$\alpha$-averagedness for $\alpha \in [1/2, 1)$):
under the weighted product norm on $X \times_\varpi X$, if
$\sqrt{b_\alpha} - \sqrt{a_{1,m}} \le 2^m \alpha - 2\theta_m$, then the virtual network
satisfies `CascadedRelaxedAveraged α` (so it is `IsAveraged α` when $\alpha < 1$, and
$1$-Lipschitz when $\alpha = 1$). -/
theorem prop_ab_bias_relaxed (v : HilbertBasis ι ℝ X) (T : X →L[ℝ] Y) (D : ℕ → X →L[ℝ] Z)
    (βT : ι → ℝ) (βD : ℕ → ι → ℝ)
    (hT : ∀ p, (T.adjoint.comp T) (v p) = βT p • v p)
    (hD : ∀ n p, ((D n).adjoint.comp (D n)) (v p) = βD n p • v p)
    {ϖ : ι → ℝ} (hpos : ∀ p, 0 < ϖ p) {wMin wMax : ℝ} (hwMin : 0 < wMin)
    (hlow : ∀ p, wMin ≤ ϖ p) (hwMax : 0 < wMax) (hup : ∀ p, ϖ p ≤ wMax)
    {g₀ : X → EReal} (hg₀ : VariationalAnalysis.InGamma0 g₀)
    {lam μ : ℕ → ℝ} (hlam : ∀ n, 0 < lam n) (hμ : ∀ n, 0 < μ n) (chiBar : ℝ) (hχ : 0 ≤ chiBar)
    (η : ℕ → ℝ) {m : ℕ} (hm : 1 ≤ m) {α : ℝ} (hα : α ∈ Set.Icc (1 / 2 : ℝ) 1)
    (hcond : Real.sqrt (vnnSpectralB ϖ βT βD lam μ η chiBar m α) -
        Real.sqrt (vnnSpectralA ϖ βT βD lam μ η chiBar 1 m) ≤
      (2 : ℝ) ^ m * α - 2 * vnnSpectralTheta ϖ βT βD lam μ η chiBar m) :
    let e := v.weightedEquiv hpos hwMin hlow hwMax hup
    CascadedRelaxedAveraged α (vnnLayer e (rescaledStateOp T D lam μ chiBar)
      (rescaledBiasOp lam μ chiBar) η (rescaledProxOp g₀ lam μ chiBar) m) := by
  intro e
  exact ab_bias_of_normSlice_eq e (rescaledStateOp T D lam μ chiBar) (rescaledBiasOp lam μ chiBar)
    η (rescaledProxOp g₀ lam μ chiBar) hm
    (fun k _ ↦ isFirmlyNonexpansive_rescaledProxOp hg₀ hlam hμ hχ (k + 1))
    (vnnSpectralA ϖ βT βD lam μ η chiBar)
    (fun hi hin ↦ norm_linSlice_vnnWeighted_eq v T D βT βD hT hD hpos hwMin hlow hwMax hup
      lam μ η chiBar hi hin)
    hα
    (norm_linSlice_vnnWeighted_sub_eq v T D βT βD hT hD hpos hwMin hlow hwMax hup lam μ η
      chiBar m α)
    hcond

/-- Strict $\alpha$-averagedness ($\alpha \in [1/2, 1)$) version of **Proposition `prop:ab-bias`**.
-/
theorem prop_ab_bias (v : HilbertBasis ι ℝ X) (T : X →L[ℝ] Y) (D : ℕ → X →L[ℝ] Z)
    (βT : ι → ℝ) (βD : ℕ → ι → ℝ)
    (hT : ∀ p, (T.adjoint.comp T) (v p) = βT p • v p)
    (hD : ∀ n p, ((D n).adjoint.comp (D n)) (v p) = βD n p • v p)
    {ϖ : ι → ℝ} (hpos : ∀ p, 0 < ϖ p) {wMin wMax : ℝ} (hwMin : 0 < wMin)
    (hlow : ∀ p, wMin ≤ ϖ p) (hwMax : 0 < wMax) (hup : ∀ p, ϖ p ≤ wMax)
    {g₀ : X → EReal} (hg₀ : VariationalAnalysis.InGamma0 g₀)
    {lam μ : ℕ → ℝ} (hlam : ∀ n, 0 < lam n) (hμ : ∀ n, 0 < μ n) (chiBar : ℝ) (hχ : 0 ≤ chiBar)
    (η : ℕ → ℝ) {m : ℕ} (hm : 1 ≤ m) {α : ℝ} (hα : α ∈ Set.Ico (1 / 2 : ℝ) 1)
    (hcond : Real.sqrt (vnnSpectralB ϖ βT βD lam μ η chiBar m α) -
        Real.sqrt (vnnSpectralA ϖ βT βD lam μ η chiBar 1 m) ≤
      (2 : ℝ) ^ m * α - 2 * vnnSpectralTheta ϖ βT βD lam μ η chiBar m) :
    let e := v.weightedEquiv hpos hwMin hlow hwMax hup
    IsAveraged α (vnnLayer e (rescaledStateOp T D lam μ chiBar)
      (rescaledBiasOp lam μ chiBar) η (rescaledProxOp g₀ lam μ chiBar) m) :=
  (prop_ab_bias_relaxed v T D βT βD hT hD hpos hwMin hlow hwMax hup hg₀ hlam hμ chiBar hχ η hm
    ⟨hα.1, hα.2.le⟩ hcond).isAveraged hα.2

end WeightedNormTheorems

section UnweightedReduction

section UnweightedIsometry

variable {ι X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Canonical linear isometric equivalence identifying the unit-weight scale `v.WeightedScale 1`
with the ambient Hilbert space $X$. -/
noncomputable def weightedOneIsometry (v : HilbertBasis ι ℝ X) :
    v.WeightedScale (fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) ≃ₗᵢ[ℝ] X where
  toFun u := u.val
  invFun x := ⟨x, v.memWeightedScale_of_bdd zero_lt_one (fun _ ↦ le_rfl) x⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
  norm_map' u := by
    change ‖u.val‖ = ‖u‖
    have hsq : ‖u‖ ^ 2 = ‖u.val‖ ^ 2 := by
      rw [v.norm_sq_weightedScale_eq (fun _ ↦ zero_lt_one) u, ← v.tsum_norm_sq_inner u.val]
      exact tsum_congr fun i ↦ by
        rw [inv_one, one_mul, ← v.repr_apply_apply, Real.norm_eq_abs, sq_abs]
    exact le_antisymm
      (le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg u) hsq.symm.le)
      (le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg u.val) hsq.le)

@[simp, grind =]
theorem weightedOneIsometry_apply (v : HilbertBasis ι ℝ X)
    (u : v.WeightedScale (fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one)) :
    weightedOneIsometry v u = u.val := rfl

@[simp, grind =]
theorem weightedOneIsometry_symm_val (v : HilbertBasis ι ℝ X) (x : X) :
    ((weightedOneIsometry v).symm x).val = x := rfl

/-- Lifting `(id, weightedOneIsometry v)` to a linear isometric equivalence
`WithLp 2 (X × E₁) ≃ₗᵢ[ℝ] WithLp 2 (X × X)`. -/
noncomputable def prodWeightedOneIsometry (v : HilbertBasis ι ℝ X) :
    WithLp 2 (X × v.WeightedScale (fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one)) ≃ₗᵢ[ℝ]
      WithLp 2 (X × X) where
  toFun z := WithLp.toLp 2 (z.fst, (weightedOneIsometry v) z.snd)
  invFun z := WithLp.toLp 2 (z.fst, (weightedOneIsometry v).symm z.snd)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
  norm_map' z := by
    change ‖WithLp.toLp 2 (z.fst, (weightedOneIsometry v) z.snd)‖ = ‖z‖
    have hsq : ‖WithLp.toLp 2 (z.fst, (weightedOneIsometry v) z.snd)‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
      simp only [WithLp.toLp_fst, WithLp.toLp_snd, (weightedOneIsometry v).norm_map]
    exact le_antisymm
      (le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg z) hsq.le)
      (le_of_pow_le_pow_left₀ two_ne_zero
        (norm_nonneg (WithLp.toLp 2 (z.fst, (weightedOneIsometry v) z.snd))) hsq.symm.le)

@[simp, grind =]
theorem prodWeightedOneIsometry_apply (v : HilbertBasis ι ℝ X)
    (z : WithLp 2 (X × v.WeightedScale (fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one))) :
    prodWeightedOneIsometry v z = WithLp.toLp 2 (z.fst, weightedOneIsometry v z.snd) := rfl

@[simp, grind =]
theorem prodWeightedOneIsometry_symm_apply (v : HilbertBasis ι ℝ X) (z : WithLp 2 (X × X)) :
    (prodWeightedOneIsometry v).symm z =
      WithLp.toLp 2 (z.fst, (weightedOneIsometry v).symm z.snd) := rfl

private lemma opNorm_vnnBlockOp_unweighted_eq_weightedOne (v : HilbertBasis ι ℝ X)
    (W V : X →L[ℝ] X) (η : ℝ) :
    ‖vnnBlockOp (ContinuousLinearEquiv.refl ℝ X) W V η‖ =
      ‖vnnBlockOp (v.weightedEquiv (ϖ := fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) zero_lt_one
        (fun _ ↦ le_rfl) zero_lt_one (fun _ ↦ le_rfl)) W V η‖ := by
  let Φ := prodWeightedOneIsometry v
  let M₀ := vnnBlockOp (ContinuousLinearEquiv.refl ℝ X) W V η
  let M₁ := vnnBlockOp (v.weightedEquiv (ϖ := fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one)
    zero_lt_one (fun _ ↦ le_rfl) zero_lt_one (fun _ ↦ le_rfl)) W V η
  have hconj : ∀ z, Φ (M₁ z) = M₀ (Φ z) := fun z ↦ by
    apply WithLp.ofLp_injective 2
    refine Prod.ext ?_ ?_
    · rfl
    · rfl
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M₁) fun w ↦ ?_
    have hw : w = Φ (Φ.symm w) := (Φ.apply_symm_apply w).symm
    calc ‖M₀ w‖ = ‖M₀ (Φ (Φ.symm w))‖ := by rw [← hw]
      _ = ‖Φ (M₁ (Φ.symm w))‖ := by rw [← hconj]
      _ = ‖M₁ (Φ.symm w)‖ := Φ.norm_map _
      _ ≤ ‖M₁‖ * ‖Φ.symm w‖ := M₁.le_opNorm _
      _ = ‖M₁‖ * ‖w‖ := by rw [Φ.symm.norm_map]
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M₀) fun z ↦ ?_
    calc ‖M₁ z‖ = ‖Φ (M₁ z)‖ := (Φ.norm_map _).symm
      _ = ‖M₀ (Φ z)‖ := by rw [hconj]
      _ ≤ ‖M₀‖ * ‖Φ z‖ := M₀.le_opNorm _
      _ = ‖M₀‖ * ‖z‖ := by rw [Φ.norm_map]

end UnweightedIsometry

variable {ι X Y Z : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]

/-- **Lemma `e:normUni-bias` (unweighted standard product norm on $X \times X$)**:
for every $1 \le i \le n$, $\|U_n \circ \cdots \circ U_i\| = \sqrt{a_{i,n}}$ where $a_{i,n}$
is evaluated at unit weights $\varpi \equiv 1$. -/
theorem norm_linSlice_vnnUnweighted_eq (v : HilbertBasis ι ℝ X) (T : X →L[ℝ] Y)
    (D : ℕ → X →L[ℝ] Z) (βT : ι → ℝ) (βD : ℕ → ι → ℝ)
    (hT : ∀ p, (T.adjoint.comp T) (v p) = βT p • v p)
    (hD : ∀ n p, ((D n).adjoint.comp (D n)) (v p) = βD n p • v p)
    (lam μ η : ℕ → ℝ) (chiBar : ℝ) {i n : ℕ} (hi : 1 ≤ i) (hin : i ≤ n + 1) :
    let e₀ := ContinuousLinearEquiv.refl ℝ X
    let USeq := fun k ↦ vnnBlockOp e₀ (rescaledStateOp T D lam μ chiBar (k + 1))
      (rescaledBiasOp lam μ chiBar (k + 1)) (η (k + 1))
    ‖linSlice USeq (i - 1) n‖ =
      Real.sqrt (vnnSpectralA (fun _ ↦ (1 : ℝ)) βT βD lam μ η chiBar i n) := by
  intro e₀ USeq
  rw [linSlice_vnnBlockOp_eq e₀ (rescaledBiasOp lam μ chiBar)
    (rescaledStateOp T D lam μ chiBar) η hi hin]
  rw [opNorm_vnnBlockOp_unweighted_eq_weightedOne v]
  let e₁ := v.weightedEquiv (ϖ := fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) zero_lt_one
    (fun _ ↦ le_rfl) zero_lt_one (fun _ ↦ le_rfl)
  rw [← linSlice_vnnBlockOp_eq e₁ (rescaledBiasOp lam μ chiBar)
    (rescaledStateOp T D lam μ chiBar) η hi hin]
  exact norm_linSlice_vnnWeighted_eq v T D βT βD hT hD (fun _ ↦ zero_lt_one) zero_lt_one
    (fun _ ↦ le_rfl) zero_lt_one (fun _ ↦ le_rfl) lam μ η chiBar hi hin

/-- **Proposition `p:LipVNN-bias` (unweighted standard norm on $X \times X$)**:
the virtual network on `WithLp 2 (X × X)` is $(\theta_m / 2^{m-1})$-Lipschitz with $\varpi \equiv 1$
and satisfies $\sqrt{a_{1,m}} \le \theta_m / 2^{m-1} \le (\prod_{n=1}^m a_{n,n})^{1/2}$. -/
theorem prop_lipVNN_bias_unweighted (v : HilbertBasis ι ℝ X) (T : X →L[ℝ] Y)
    (D : ℕ → X →L[ℝ] Z) (βT : ι → ℝ) (βD : ℕ → ι → ℝ)
    (hT : ∀ p, (T.adjoint.comp T) (v p) = βT p • v p)
    (hD : ∀ n p, ((D n).adjoint.comp (D n)) (v p) = βD n p • v p)
    {g₀ : X → EReal} (hg₀ : VariationalAnalysis.InGamma0 g₀)
    {lam μ : ℕ → ℝ} (hlam : ∀ n, 0 < lam n) (hμ : ∀ n, 0 < μ n) (chiBar : ℝ) (hχ : 0 ≤ chiBar)
    (η : ℕ → ℝ) {m : ℕ} (hm : 1 ≤ m) :
    let e₀ := ContinuousLinearEquiv.refl ℝ X
    let S := vnnLayer e₀ (rescaledStateOp T D lam μ chiBar) (rescaledBiasOp lam μ chiBar) η
      (rescaledProxOp g₀ lam μ chiBar) m
    let θ := vnnSpectralTheta (fun _ ↦ (1 : ℝ)) βT βD lam μ η chiBar m
    LipschitzWith (Real.toNNReal (θ / (2 : ℝ) ^ (m - 1))) S ∧
      Real.sqrt (vnnSpectralA (fun _ ↦ (1 : ℝ)) βT βD lam μ η chiBar 1 m) ≤
        θ / (2 : ℝ) ^ (m - 1) ∧
      θ / (2 : ℝ) ^ (m - 1) ≤
        (∏ n ∈ Finset.Icc 1 m,
          vnnSpectralA (fun _ ↦ (1 : ℝ)) βT βD lam μ η chiBar n n) ^ (1 / 2 : ℝ) := by
  intro e₀ S θ
  let e₁ := v.weightedEquiv (ϖ := fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) zero_lt_one
    (fun _ ↦ le_rfl) zero_lt_one (fun _ ↦ le_rfl)
  let Φ := prodWeightedOneIsometry v
  have hmain := prop_lipVNN_bias_weighted v T D βT βD hT hD (ϖ := fun _ ↦ (1 : ℝ))
    (fun _ ↦ zero_lt_one) zero_lt_one (fun _ ↦ le_rfl) zero_lt_one (fun _ ↦ le_rfl) hg₀
    hlam hμ chiBar hχ η hm
  have hS_conj : ∀ z : WithLp 2 (X × X),
      S z = Φ (vnnLayer e₁ (rescaledStateOp T D lam μ chiBar) (rescaledBiasOp lam μ chiBar) η
        (rescaledProxOp g₀ lam μ chiBar) m (Φ.symm z)) := fun z ↦ by
    have hz : z = WithLp.toLp 2 (z.fst, z.snd) := rfl
    have hΦz : Φ.symm z = WithLp.toLp 2 (z.fst, (weightedOneIsometry v).symm z.snd) := rfl
    dsimp only [S]
    conv_lhs => rw [hz, vnnLayer_eq_unfoldedLeakageNet]
    conv_rhs => rw [hΦz, vnnLayer_eq_unfoldedLeakageNet]
    rfl
  refine ⟨LipschitzWith.of_dist_le_mul fun z z' ↦ ?_, hmain.2.1, hmain.2.2⟩
  rw [dist_eq_norm, dist_eq_norm, hS_conj z, hS_conj z', ← map_sub, Φ.norm_map]
  have hdist := hmain.1.dist_le_mul (Φ.symm z) (Φ.symm z')
  rw [dist_eq_norm, dist_eq_norm, ← map_sub, Φ.symm.norm_map] at hdist
  exact hdist

end UnweightedReduction

section LeakageAndDirectBounds

/-- **Proposition `prop:leakage` (impossibility of nonexpansiveness without leakage)**:
for any $m \ge 1$ and virtual network $S$ on `WithLp 2 (X × E)` without leakage factor
($\eta_n = 1$ for all $1 \le n \le m$), if there exist $x \in X$ and $b, b' \in E$ producing
distinct first outputs $x_m(x, b) \ne x'_m(x, b')$, then any Lipschitz constant $L$ of $S$
satisfies $L > 1$ (so $S$ is neither $1$-Lipschitz nor $\alpha$-averaged for any
$\alpha \in (0, 1)$). -/
theorem prop_leakage_not_nonexpansive {X E : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (e : E ≃L[ℝ] X) (W V : ℕ → X →L[ℝ] X) {η : ℕ → ℝ} (R : ℕ → X → X) {m : ℕ}
    (hη : ∀ n ∈ Finset.Icc 1 m, η n = 1)
    (hsens : ∃ (x : X) (b b' : E),
      (vnnLayer e W V η R m (WithLp.toLp 2 (x, b))).fst ≠
        (vnnLayer e W V η R m (WithLp.toLp 2 (x, b'))).fst) :
    let S := vnnLayer e W V η R m
    (∀ L : ℝ, (∀ z z', ‖S z - S z'‖ ≤ L * ‖z - z'‖) → 1 < L) ∧
      ¬ LipschitzWith 1 S ∧
      ∀ α : ℝ, ¬ IsAveraged α S := by
  intro S
  obtain ⟨x, b, b', hne⟩ := hsens
  have hprod1 : etaProd η 1 m = 1 := by
    rw [etaProd_eq_prod_Icc]
    exact Finset.prod_eq_one hη
  set z : WithLp 2 (X × E) := WithLp.toLp 2 (x, b)
  set z' : WithLp 2 (X × E) := WithLp.toLp 2 (x, b')
  have hsnd : (S z).snd = b ∧ (S z').snd = b' := by
    simp [S, z, z', vnnLayer_snd_eq_etaProd_smul, hprod1]
  have hbb' : b ≠ b' := by
    intro h
    subst h
    exact hne rfl
  have hzz'_pos : 0 < ‖z - z'‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    have h1 : (z - z').fst = 0 := sub_self x
    have h2 : (z - z').snd = b - b' := rfl
    rw [h1, h2, norm_zero, zero_pow two_ne_zero, zero_add]
    exact sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hbb'))
  have hSz_gt : ‖z - z'‖ ^ 2 < ‖S z - S z'‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    have h1 : (z - z').fst = 0 := sub_self x
    have h2 : (z - z').snd = b - b' := rfl
    have hS2 : (S z - S z').snd = b - b' := by
      change (S z).snd - (S z').snd = b - b'
      rw [hsnd.1, hsnd.2]
    rw [h1, h2, hS2, norm_zero, zero_pow two_ne_zero, zero_add]
    have hS1_pos : 0 < ‖(S z).fst - (S z').fst‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
    change ‖b - b'‖ ^ 2 < ‖(S z).fst - (S z').fst‖ ^ 2 + ‖b - b'‖ ^ 2
    linarith
  have hL : ∀ L : ℝ, (∀ u v, ‖S u - S v‖ ≤ L * ‖u - v‖) → 1 < L := by
    intro L hLip
    have hzz' : 0 < ‖z - z'‖ := by
      by_contra h0
      have hz0 : ‖z - z'‖ = 0 := le_antisymm (not_lt.mp h0) (norm_nonneg _)
      rw [hz0, zero_pow two_ne_zero] at hzz'_pos
      exact lt_irrefl 0 hzz'_pos
    have hLnonneg : 0 ≤ L := by
      have := hLip z z'
      nlinarith [norm_nonneg (S z - S z')]
    have hsq : ‖S z - S z'‖ ^ 2 ≤ (L * ‖z - z'‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hLip z z') 2
    rw [mul_pow] at hsq
    have h1_lt_sq : 1 < L ^ 2 := by nlinarith
    by_contra hle1
    have hL1 : L ≤ 1 := not_lt.mp hle1
    have hsq1 : L ^ 2 ≤ 1 := by nlinarith
    linarith
  refine ⟨hL, fun h1 ↦ ?_, fun α hα ↦ ?_⟩
  · have hlt := hL 1 fun u v ↦ by
      simpa only [dist_eq_norm, NNReal.coe_one, one_mul] using h1.dist_le_mul u v
    exact lt_irrefl 1 hlt
  · have hlt := hL 1 fun u v ↦ by
      simpa only [dist_eq_norm, NNReal.coe_one, one_mul] using hα.lipschitzWith_one.dist_le_mul u v
    exact lt_irrefl 1 hlt

/-- **Section 4.3 Direct Output Bound (unweighted $\varpi \equiv 1$)**:
for any two input pairs $(x, b)$ and $(x', b')$,
$$\|x'_m - x_m\|^2 \le \frac{\theta_m^2}{2^{2(m-1)}}\|x' - x\|^2 +
\left(\frac{\theta_m^2}{2^{2(m-1)}} - \eta_{1,m}^2\right)\|b' - b\|^2.$$ -/
theorem direct_fst_norm_sub_sq_le {ι X Y Z : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [CompleteSpace Y] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    (v : HilbertBasis ι ℝ X) (T : X →L[ℝ] Y) (D : ℕ → X →L[ℝ] Z)
    (βT : ι → ℝ) (βD : ℕ → ι → ℝ)
    (hT : ∀ p, (T.adjoint.comp T) (v p) = βT p • v p)
    (hD : ∀ n p, ((D n).adjoint.comp (D n)) (v p) = βD n p • v p)
    {g₀ : X → EReal} (hg₀ : VariationalAnalysis.InGamma0 g₀)
    {lam μ : ℕ → ℝ} (hlam : ∀ n, 0 < lam n) (hμ : ∀ n, 0 < μ n) (chiBar : ℝ) (hχ : 0 ≤ chiBar)
    (η : ℕ → ℝ) {m : ℕ} (hm : 1 ≤ m) (x x' b b' : X) :
    let W := rescaledStateOp T D lam μ chiBar
    let V := rescaledBiasOp lam μ chiBar
    let R := rescaledProxOp g₀ lam μ chiBar
    let θ := vnnSpectralTheta (fun _ ↦ (1 : ℝ)) βT βD lam μ η chiBar m
    ‖unfoldedLeakageNet W V η R b' x' m - unfoldedLeakageNet W V η R b x m‖ ^ 2 ≤
      (θ ^ 2 / (2 : ℝ) ^ (2 * (m - 1))) * ‖x' - x‖ ^ 2 +
        (θ ^ 2 / (2 : ℝ) ^ (2 * (m - 1)) - etaProd η 1 m ^ 2) * ‖b' - b‖ ^ 2 := by
  intro W V R θ
  have hmain := prop_lipVNN_bias_unweighted v T D βT βD hT hD hg₀ hlam hμ chiBar hχ η hm
  have hθ_nonneg : 0 ≤ θ / (2 : ℝ) ^ (m - 1) :=
    div_nonneg (vnnSpectralTheta_nonneg _ _ _ _ _ _ _ m) (by positivity)
  set z : WithLp 2 (X × X) := WithLp.toLp 2 (x, b)
  set z' : WithLp 2 (X × X) := WithLp.toLp 2 (x', b')
  have hdist := hmain.1.dist_le_mul z' z
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hθ_nonneg] at hdist
  have hsq : ‖vnnLayer (ContinuousLinearEquiv.refl ℝ X) W V η R m z' -
        vnnLayer (ContinuousLinearEquiv.refl ℝ X) W V η R m z‖ ^ 2 ≤
      (θ / (2 : ℝ) ^ (m - 1) * ‖z' - z‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hdist 2
  rw [WithLp.prod_norm_sq_eq_of_L2, mul_pow, WithLp.prod_norm_sq_eq_of_L2, div_pow,
    ← pow_mul, mul_comm (m - 1) 2] at hsq
  have hfst_eq : (vnnLayer (ContinuousLinearEquiv.refl ℝ X) W V η R m z' -
      vnnLayer (ContinuousLinearEquiv.refl ℝ X) W V η R m z).fst =
      unfoldedLeakageNet W V η R b' x' m - unfoldedLeakageNet W V η R b x m := by
    change (vnnLayer _ W V η R m z').fst - (vnnLayer _ W V η R m z).fst = _
    rw [vnnLayer_fst_eq_unfoldedLeakageNet, vnnLayer_fst_eq_unfoldedLeakageNet]
    rfl
  have hsnd_eq : (vnnLayer (ContinuousLinearEquiv.refl ℝ X) W V η R m z' -
      vnnLayer (ContinuousLinearEquiv.refl ℝ X) W V η R m z).snd =
      etaProd η 1 m • (b' - b) := by
    change (vnnLayer _ W V η R m z').snd - (vnnLayer _ W V η R m z).snd = _
    rw [vnnLayer_snd_eq_etaProd_smul, vnnLayer_snd_eq_etaProd_smul, ← smul_sub]
  rw [hfst_eq, hsnd_eq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hsq
  have hzz'_fst : (z' - z).fst = x' - x := rfl
  have hzz'_snd : (z' - z).snd = b' - b := rfl
  rw [hzz'_fst, hzz'_snd] at hsq
  linarith

/-- **Section 4.3 Fixed-Initialization Bound**:
when $x'_0 = x_0$ (in particular $x_0 = x'_0 = 0$),
$\|x'_m - x_m\|^2 \le \bigl(\theta_m^2 / 2^{2(m-1)} - \eta_{1,m}^2\bigr) \|b' - b\|^2$,
and under `[Nonempty ι]` we have $|\eta_{1,m}| \le \theta_m / 2^{m-1}$. -/
theorem direct_fst_fixed_init_le {ι X Y Z : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [CompleteSpace Y] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    (v : HilbertBasis ι ℝ X) (T : X →L[ℝ] Y) (D : ℕ → X →L[ℝ] Z)
    (βT : ι → ℝ) (βD : ℕ → ι → ℝ)
    (hT : ∀ p, (T.adjoint.comp T) (v p) = βT p • v p)
    (hD : ∀ n p, ((D n).adjoint.comp (D n)) (v p) = βD n p • v p)
    {g₀ : X → EReal} (hg₀ : VariationalAnalysis.InGamma0 g₀)
    {lam μ : ℕ → ℝ} (hlam : ∀ n, 0 < lam n) (hμ : ∀ n, 0 < μ n) (chiBar : ℝ) (hχ : 0 ≤ chiBar)
    (η : ℕ → ℝ) {m : ℕ} (hm : 1 ≤ m) (x₀ b b' : X) :
    let W := rescaledStateOp T D lam μ chiBar
    let V := rescaledBiasOp lam μ chiBar
    let R := rescaledProxOp g₀ lam μ chiBar
    let θ := vnnSpectralTheta (fun _ ↦ (1 : ℝ)) βT βD lam μ η chiBar m
    ‖unfoldedLeakageNet W V η R b' x₀ m - unfoldedLeakageNet W V η R b x₀ m‖ ^ 2 ≤
      (θ ^ 2 / (2 : ℝ) ^ (2 * (m - 1)) - etaProd η 1 m ^ 2) * ‖b' - b‖ ^ 2 := by
  have h := direct_fst_norm_sub_sq_le v T D βT βD hT hD hg₀ hlam hμ chiBar hχ η hm x₀ x₀ b b'
  simpa only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, zero_add] using h

/-- In Section 4.3, $\eta_{1,m}^2 \le \theta_m^2 / 2^{2(m-1)}$ whenever $\iota$ is nonempty. -/
theorem abs_etaProd_le_theta_div {ι X Y Z : Type*} [Nonempty ι] [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [CompleteSpace Y] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    (v : HilbertBasis ι ℝ X) (T : X →L[ℝ] Y) (D : ℕ → X →L[ℝ] Z)
    (βT : ι → ℝ) (βD : ℕ → ι → ℝ)
    (hT : ∀ p, (T.adjoint.comp T) (v p) = βT p • v p)
    (hD : ∀ n p, ((D n).adjoint.comp (D n)) (v p) = βD n p • v p)
    (lam μ : ℕ → ℝ) (chiBar : ℝ) (η : ℕ → ℝ) {m : ℕ} (hm : 1 ≤ m) :
    |etaProd η 1 m| ≤ vnnSpectralTheta (fun _ ↦ (1 : ℝ)) βT βD lam μ η chiBar m /
      (2 : ℝ) ^ (m - 1) := by
  obtain ⟨p₀⟩ := ‹Nonempty ι›
  have hcor := (cor_looserLipb v T D βT βD hT hD (ϖ := fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one)
    zero_lt_one (fun _ ↦ le_rfl) zero_lt_one (fun _ ↦ le_rfl) lam μ chiBar η hm).1
  have h1 : BddAbove (Set.range fun p ↦ |eigBetaProd βT βD lam μ chiBar 1 m p|) :=
    bddAbove_abs_of_eigenvector v _ _ (rangeProdW_rescaled_eig v T D βT βD hT hD lam μ chiBar 1 m)
  have h2 : BddAbove (Set.range fun p ↦ |eigTildeBeta βT βD lam μ η chiBar 1 m p|) :=
    bddAbove_abs_of_eigenvector v _ _
      (leakageBiasOp_rescaled_eig v T D βT βD hT hD lam μ η chiBar 1 m)
  obtain ⟨C₁, hC₁⟩ := h1
  obtain ⟨C₂, hC₂⟩ := h2
  have hbdd : BddAbove (Set.range fun p : ι ↦
      max |eigBetaProd βT βD lam μ chiBar 1 m p|
        (Real.sqrt (1 * eigTildeBeta βT βD lam μ η chiBar 1 m p ^ 2 + etaProd η 1 m ^ 2))) := by
    refine ⟨max (max C₁ 0) (Real.sqrt (max C₂ 0 ^ 2 + etaProd η 1 m ^ 2)), ?_⟩
    rintro _ ⟨p, rfl⟩
    refine max_le ((hC₁ ⟨p, rfl⟩).trans (le_max_left _ _) |>.trans (le_max_left _ _)) ?_
    refine (Real.sqrt_le_sqrt ?_).trans (le_max_right _ _)
    have hs : eigTildeBeta βT βD lam μ η chiBar 1 m p ^ 2 ≤ max C₂ 0 ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
        ((hC₂ ⟨p, rfl⟩).trans (le_max_left _ _)) 2
    linarith
  have hp0 := le_ciSup hbdd p₀
  have heta_le : |etaProd η 1 m| ≤ Real.sqrt (1 * eigTildeBeta βT βD lam μ η chiBar 1 m p₀ ^ 2 +
      etaProd η 1 m ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (eigTildeBeta βT βD lam μ η chiBar 1 m p₀)])
  exact heta_le.trans (le_max_right _ _) |>.trans hp0 |>.trans hcor

/-- **Section 4.3 Bias-Coupled Initialization Bound**:
when $x_0 = b$ and $x'_0 = b'$ (using the exact integer exponent `(2 : ℝ) ^ (2 * (m : ℤ) - 3)` valid
for all $m \ge 1$ including $m = 1$),
$$\|x'_m - x_m\|^2 \le \left(\frac{\theta_m^2}{2^{2m - 3}} - \eta_{1,m}^2\right) \|b' - b\|^2.$$
-/
theorem direct_fst_bias_init_le {ι X Y Z : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [CompleteSpace Y] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    (v : HilbertBasis ι ℝ X) (T : X →L[ℝ] Y) (D : ℕ → X →L[ℝ] Z)
    (βT : ι → ℝ) (βD : ℕ → ι → ℝ)
    (hT : ∀ p, (T.adjoint.comp T) (v p) = βT p • v p)
    (hD : ∀ n p, ((D n).adjoint.comp (D n)) (v p) = βD n p • v p)
    {g₀ : X → EReal} (hg₀ : VariationalAnalysis.InGamma0 g₀)
    {lam μ : ℕ → ℝ} (hlam : ∀ n, 0 < lam n) (hμ : ∀ n, 0 < μ n) (chiBar : ℝ) (hχ : 0 ≤ chiBar)
    (η : ℕ → ℝ) {m : ℕ} (hm : 1 ≤ m) (b b' : X) :
    let W := rescaledStateOp T D lam μ chiBar
    let V := rescaledBiasOp lam μ chiBar
    let R := rescaledProxOp g₀ lam μ chiBar
    let θ := vnnSpectralTheta (fun _ ↦ (1 : ℝ)) βT βD lam μ η chiBar m
    ‖unfoldedLeakageNet W V η R b' b' m - unfoldedLeakageNet W V η R b b m‖ ^ 2 ≤
      (θ ^ 2 / (2 : ℝ) ^ (2 * (m : ℤ) - 3) - etaProd η 1 m ^ 2) * ‖b' - b‖ ^ 2 := by
  intro W V R θ
  have h := direct_fst_norm_sub_sq_le v T D βT βD hT hD hg₀ hlam hμ chiBar hχ η hm b b' b b'
  have hpow : (2 : ℝ) ^ (2 * (m : ℤ) - 3) = (2 : ℝ) ^ (2 * (m - 1)) / 2 := by
    have hm_int : (2 * (m : ℤ) - 3) + 1 = ↑(2 * (m - 1)) := by omega
    rw [← zpow_natCast (2 : ℝ) (2 * (m - 1)), ← hm_int, zpow_add₀ two_ne_zero, zpow_one]
    ring
  have h2pow : θ ^ 2 / ((2 : ℝ) ^ (2 * (m - 1)) / 2) = 2 * (θ ^ 2 / (2 : ℝ) ^ (2 * (m - 1))) := by
    ring
  rw [hpow, h2pow]
  linarith

end LeakageAndDirectBounds

end VirtualNetworkStability

end UnfoldedFB

end
