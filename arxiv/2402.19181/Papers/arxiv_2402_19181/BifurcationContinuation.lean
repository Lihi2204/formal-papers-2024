module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gavin M. Brown, Luke T. Peterson, Damennick
   B. Henry, Daniel J. Scheeres, "Structure of Periodic Orbit Families in the Hill Restricted
   4-Body Problem", arXiv:2402.19181, https://arxiv.org/abs/2402.19181, DOI:
   https://doi.org/10.1137/24m1637301. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.SmallestSingularValue
public import Papers.arxiv_2402_19181.FloquetCorrections

/-!
# Singular-Value Bifurcation Indicators and Branch-Switching Symmetry Covariance

This module formalizes singular-value bifurcation detection on the `6 × 7` HR4BP corrections
Jacobian `[DB]`, bridges `σ_α` to `ContinuousLinearMap.smallestNonzeroSingularValue`, defines the
pseudo-arclength branch-switching initial guess, proves `S₁` and `z`-reflection branch pairing, and
constructs symplectic full-rank and rank-drop bifurcation witnesses (`arXiv:2402.19181`,
Section 3.3).

## Main declarations

- **Singular values, continuation nullspace, and `σ_α, σ_β`**: `correctionsJacobianLin`,
  `singularValues_correctionsJacobianLin_six`, `one_le_finrank_ker_correctionsJacobianLin`,
  `exists_unit_mem_ker_correctionsJacobianLin`, `sigmaAlpha`, `sigmaBeta`, `sigmaAlphaVec`,
  `sigmaBetaVec`, `sigmaAlpha_le_sigmaBeta`, `sigmaAlpha_pos_iff`, `sigmaAlpha_eq_zero_iff`,
  `sigmaBeta_eq_zero_iff`, `sigmaAlpha_eq_smallestNonzeroSingularValue`,
  `norm_apply_rightSingularBasis_five_eq_sigmaAlpha`,
  `norm_apply_rightSingularBasis_four_eq_sigmaBeta`.
- **Branch-switching initial guess and reflection covariance**: `bifurcationBranchGuess`,
  `planarReflectState6`, `planarReflectAug7`, `planarReflectAug7_bifurcationBranchGuess`,
  `planarReflectAug7_bifurcationBranchGuess_aligned`,
  `periodic_planarReflectState6_neg_of_bifurcationBranchGuess`, `zReflectState6`, `zReflectAug7`,
  `zReflectAug7_bifurcationBranchGuess_aligned`,
  `periodic_zReflectState6_of_bifurcationBranchGuess`.
- **Full-rank and rank-drop witnesses**: `exists_correctionsJacobianDB_witness`,
  `exists_correctionsJacobianDB_rank_five_witness`.

## Source correspondence

- `3_3_GHPO.tex`: SVD indicators `σ_α, σ_β` (lines 10-11),
  branch-switching initial guess `\label{eqn:POBPIG}` and `S₁`/`z`-symmetries (lines 12-18).

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2402_19181

/-! ### 3. Singular Values of $[DB]$, Continuation Nullspace, and $\sigma_\alpha, \sigma_\beta$ -/

/-- Euclidean linear operator $\mathbb{R}^7 \to \mathbb{R}^6$ induced by $[DB]$. -/
def correctionsJacobianLin (ΦT : Matrix (Fin 6) (Fin 6) ℝ) (nB : ℕ) (Ψm : Fin 6 → ℝ) :
    EuclideanSpace ℝ (Fin 7) →ₗ[ℝ] EuclideanSpace ℝ (Fin 6) :=
  Matrix.toEuclideanLin (correctionsJacobianDB ΦT nB Ψm)
lemma correctionsJacobianLin_def (ΦT : Matrix (Fin 6) (Fin 6) ℝ) (nB : ℕ) (Ψm : Fin 6 → ℝ) :
    correctionsJacobianLin ΦT nB Ψm = Matrix.toEuclideanLin (correctionsJacobianDB ΦT nB Ψm) := by
  rfl
@[simp] lemma correctionsJacobianLin_augStateEquiv7 (ΦT : Matrix (Fin 6) (Fin 6) ℝ) (nB : ℕ)
    (Ψm : Fin 6 → ℝ) (δX : EuclideanSpace ℝ (Fin 6)) (δm : ℝ) :
    correctionsJacobianLin ΦT nB Ψm (augStateEquiv7 (δX, δm)) =
      Matrix.toEuclideanLin (ΦT ^ nB - 1) δX + δm • WithLp.toLp 2 Ψm :=
  toEuclideanLin_correctionsJacobianDB_augStateEquiv7 ΦT nB Ψm δX δm

/-- Because $[DB]$ maps $\mathbb{R}^7$ into $\mathbb{R}^6$, its seventh singular value vanishes. -/
@[simp] theorem singularValues_correctionsJacobianLin_six
    (ΦT : Matrix (Fin 6) (Fin 6) ℝ) (nB : ℕ) (Ψm : Fin 6 → ℝ) :
    (correctionsJacobianLin ΦT nB Ψm).singularValues 6 = 0 := by
  apply LinearMap.singularValues_of_finrank_le_right; simp

/-- Every singular value of `correctionsJacobianLin` from index $6$ onward vanishes. -/
theorem singularValues_correctionsJacobianLin_of_six_le
    (ΦT : Matrix (Fin 6) (Fin 6) ℝ) (nB : ℕ) (Ψm : Fin 6 → ℝ) {i : ℕ} (hi : 6 ≤ i) :
    (correctionsJacobianLin ΦT nB Ψm).singularValues i = 0 := by
  apply LinearMap.singularValues_of_finrank_le_right; simpa using hi

/-- Rank-nullity lower bound: $\dim \ker [DB] \ge 1$. -/
theorem one_le_finrank_ker_correctionsJacobianLin
    (ΦT : Matrix (Fin 6) (Fin 6) ℝ) (nB : ℕ) (Ψm : Fin 6 → ℝ) :
    1 ≤ Module.finrank ℝ (LinearMap.ker (correctionsJacobianLin ΦT nB Ψm)) := by
  have h1 := (correctionsJacobianLin ΦT nB Ψm).finrank_range_add_finrank_ker
  have h2 := Submodule.finrank_le (LinearMap.range (correctionsJacobianLin ΦT nB Ψm))
  rw [finrank_euclideanSpace_fin] at h1 h2; omega

/-- Existence of a unit pseudo-arclength continuation vector $\delta\bm{V} \in \ker [DB]$. -/
theorem exists_unit_mem_ker_correctionsJacobianLin
    (ΦT : Matrix (Fin 6) (Fin 6) ℝ) (nB : ℕ) (Ψm : Fin 6 → ℝ) :
    ∃ δV : EuclideanSpace ℝ (Fin 7), ‖δV‖ = 1 ∧ correctionsJacobianLin ΦT nB Ψm δV = 0 := by
  let A := correctionsJacobianLin ΦT nB Ψm
  let i₆ : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 7))) := ⟨6, by simp⟩
  exact ⟨A.rightSingularBasis i₆, A.rightSingularBasis.norm_eq_one i₆,
    A.apply_rightSingularBasis_eq_zero_iff.mpr (singularValues_correctionsJacobianLin_six ΦT nB Ψm)⟩

/-- Smallest generic singular value $\sigma_\alpha = \sigma_5([DB])$ of $[DB]$. -/
def sigmaAlpha (ΦT : Matrix (Fin 6) (Fin 6) ℝ) (nB : ℕ) (Ψm : Fin 6 → ℝ) : ℝ :=
  (correctionsJacobianLin ΦT nB Ψm).singularValues 5
lemma sigmaAlpha_def (ΦT : Matrix (Fin 6) (Fin 6) ℝ) (nB : ℕ) (Ψm : Fin 6 → ℝ) :
    sigmaAlpha ΦT nB Ψm = (correctionsJacobianLin ΦT nB Ψm).singularValues 5 := by rfl
/-- Second-smallest generic singular value $\sigma_\beta = \sigma_4([DB])$ of $[DB]$. -/
def sigmaBeta (ΦT : Matrix (Fin 6) (Fin 6) ℝ) (nB : ℕ) (Ψm : Fin 6 → ℝ) : ℝ :=
  (correctionsJacobianLin ΦT nB Ψm).singularValues 4
lemma sigmaBeta_def (ΦT : Matrix (Fin 6) (Fin 6) ℝ) (nB : ℕ) (Ψm : Fin 6 → ℝ) :
    sigmaBeta ΦT nB Ψm = (correctionsJacobianLin ΦT nB Ψm).singularValues 4 := by rfl
/-- Unit right singular vector $\delta\bm{V}_{\sigma_\alpha} \in \mathbb{R}^7$ (index $5$). -/
def sigmaAlphaVec (ΦT : Matrix (Fin 6) (Fin 6) ℝ) (nB : ℕ) (Ψm : Fin 6 → ℝ) :
    EuclideanSpace ℝ (Fin 7) := (correctionsJacobianLin ΦT nB Ψm).rightSingularBasis ⟨5, by simp⟩
lemma sigmaAlphaVec_def (ΦT : Matrix (Fin 6) (Fin 6) ℝ) (nB : ℕ) (Ψm : Fin 6 → ℝ) :
    sigmaAlphaVec ΦT nB Ψm =
      (correctionsJacobianLin ΦT nB Ψm).rightSingularBasis ⟨5, by simp⟩ := by rfl
/-- Unit right singular vector $\delta\bm{V}_{\sigma_\beta} \in \mathbb{R}^7$ (index $4$). -/
def sigmaBetaVec (ΦT : Matrix (Fin 6) (Fin 6) ℝ) (nB : ℕ) (Ψm : Fin 6 → ℝ) :
    EuclideanSpace ℝ (Fin 7) := (correctionsJacobianLin ΦT nB Ψm).rightSingularBasis ⟨4, by simp⟩
lemma sigmaBetaVec_def (ΦT : Matrix (Fin 6) (Fin 6) ℝ) (nB : ℕ) (Ψm : Fin 6 → ℝ) :
    sigmaBetaVec ΦT nB Ψm =
      (correctionsJacobianLin ΦT nB Ψm).rightSingularBasis ⟨4, by simp⟩ := by rfl

/-- Nonnegativity of $\sigma_\alpha$. -/
theorem sigmaAlpha_nonneg (ΦT : Matrix (Fin 6) (Fin 6) ℝ) (nB : ℕ) (Ψm : Fin 6 → ℝ) :
    0 ≤ sigmaAlpha ΦT nB Ψm := (correctionsJacobianLin ΦT nB Ψm).singularValues_nonneg 5
/-- Nonnegativity of $\sigma_\beta$. -/
theorem sigmaBeta_nonneg (ΦT : Matrix (Fin 6) (Fin 6) ℝ) (nB : ℕ) (Ψm : Fin 6 → ℝ) :
    0 ≤ sigmaBeta ΦT nB Ψm := (correctionsJacobianLin ΦT nB Ψm).singularValues_nonneg 4
/-- Monotonicity $\sigma_\alpha \le \sigma_\beta$ of the two smallest generic singular values. -/
theorem sigmaAlpha_le_sigmaBeta (ΦT : Matrix (Fin 6) (Fin 6) ℝ) (nB : ℕ) (Ψm : Fin 6 → ℝ) :
    sigmaAlpha ΦT nB Ψm ≤ sigmaBeta ΦT nB Ψm :=
  (correctionsJacobianLin ΦT nB Ψm).singularValues_antitone (by omega)

/-- Rank-deficiency bifurcation criterion: $\sigma_\alpha = 0 \iff \mathrm{rank}([DB]) \le 5$. -/
theorem sigmaAlpha_eq_zero_iff (ΦT : Matrix (Fin 6) (Fin 6) ℝ) (nB : ℕ) (Ψm : Fin 6 → ℝ) :
    sigmaAlpha ΦT nB Ψm = 0 ↔
      Module.finrank ℝ (LinearMap.range (correctionsJacobianLin ΦT nB Ψm)) ≤ 5 := by
  rw [sigmaAlpha_def, LinearMap.singularValues_eq_zero_iff_le_finrank_range]
/-- Corank-two bifurcation criterion: $\sigma_\beta = 0 \iff \mathrm{rank}([DB]) \le 4$. -/
theorem sigmaBeta_eq_zero_iff (ΦT : Matrix (Fin 6) (Fin 6) ℝ) (nB : ℕ) (Ψm : Fin 6 → ℝ) :
    sigmaBeta ΦT nB Ψm = 0 ↔
      Module.finrank ℝ (LinearMap.range (correctionsJacobianLin ΦT nB Ψm)) ≤ 4 := by
  rw [sigmaBeta_def, LinearMap.singularValues_eq_zero_iff_le_finrank_range]

/-- Full-row-rank criterion: $\sigma_\alpha > 0 \iff \mathrm{rank}([DB]) = 6$. -/
theorem sigmaAlpha_pos_iff (ΦT : Matrix (Fin 6) (Fin 6) ℝ) (nB : ℕ) (Ψm : Fin 6 → ℝ) :
    0 < sigmaAlpha ΦT nB Ψm ↔
      Module.finrank ℝ (LinearMap.range (correctionsJacobianLin ΦT nB Ψm)) = 6 := by
  rw [sigmaAlpha_def, LinearMap.singularValues_pos_iff_lt_finrank_range]
  have hle := Submodule.finrank_le (LinearMap.range (correctionsJacobianLin ΦT nB Ψm))
  rw [finrank_euclideanSpace_fin] at hle; omega

/-- At any regular continuation point of full row rank $6$, $\sigma_\alpha > 0$. -/
theorem sigmaAlpha_pos_of_finrank_range_eq_six {ΦT : Matrix (Fin 6) (Fin 6) ℝ} {nB : ℕ}
    {Ψm : Fin 6 → ℝ}
    (hrank : Module.finrank ℝ (LinearMap.range (correctionsJacobianLin ΦT nB Ψm)) = 6) :
    0 < sigmaAlpha ΦT nB Ψm := (sigmaAlpha_pos_iff ΦT nB Ψm).mpr hrank
/-- At any regular continuation point of full row rank $6$, $\sigma_\beta > 0$. -/
theorem sigmaBeta_pos_of_finrank_range_eq_six {ΦT : Matrix (Fin 6) (Fin 6) ℝ} {nB : ℕ}
    {Ψm : Fin 6 → ℝ}
    (hrank : Module.finrank ℝ (LinearMap.range (correctionsJacobianLin ΦT nB Ψm)) = 6) :
    0 < sigmaBeta ΦT nB Ψm :=
  (sigmaAlpha_pos_of_finrank_range_eq_six hrank).trans_le (sigmaAlpha_le_sigmaBeta ΦT nB Ψm)
/-- At full row rank $6$, $\sigma_\alpha$ equals `smallestNonzeroSingularValue` of $[DB]$. -/
theorem sigmaAlpha_eq_smallestNonzeroSingularValue {ΦT : Matrix (Fin 6) (Fin 6) ℝ} {nB : ℕ}
    {Ψm : Fin 6 → ℝ}
    (hrank : Module.finrank ℝ (LinearMap.range (correctionsJacobianLin ΦT nB Ψm)) = 6) :
    sigmaAlpha ΦT nB Ψm = ContinuousLinearMap.smallestNonzeroSingularValue
      (correctionsJacobianLin ΦT nB Ψm).toContinuousLinearMap := by
  rw [ContinuousLinearMap.smallestNonzeroSingularValue_def]
  change sigmaAlpha ΦT nB Ψm =
    if Module.finrank ℝ (LinearMap.range (correctionsJacobianLin ΦT nB Ψm)) = 0 then 0
    else (correctionsJacobianLin ΦT nB Ψm).singularValues
      (Module.finrank ℝ (LinearMap.range (correctionsJacobianLin ΦT nB Ψm)) - 1)
  rw [hrank, sigmaAlpha_def]; simp

/-- Right-singular-vector norm identity for $\sigma_\alpha$ (index $5$ of `rightSingularBasis`). -/
theorem norm_apply_rightSingularBasis_five_eq_sigmaAlpha
    (ΦT : Matrix (Fin 6) (Fin 6) ℝ) (nB : ℕ) (Ψm : Fin 6 → ℝ) :
    ‖correctionsJacobianLin ΦT nB Ψm
        ((correctionsJacobianLin ΦT nB Ψm).rightSingularBasis ⟨5, by simp⟩)‖ =
      sigmaAlpha ΦT nB Ψm := by simp [sigmaAlpha_def]

/-- Right-singular-vector norm identity for $\sigma_\beta$ (index $4$ of `rightSingularBasis`). -/
theorem norm_apply_rightSingularBasis_four_eq_sigmaBeta
    (ΦT : Matrix (Fin 6) (Fin 6) ℝ) (nB : ℕ) (Ψm : Fin 6 → ℝ) :
    ‖correctionsJacobianLin ΦT nB Ψm
        ((correctionsJacobianLin ΦT nB Ψm).rightSingularBasis ⟨4, by simp⟩)‖ =
      sigmaBeta ΦT nB Ψm := by simp [sigmaBeta_def]

@[simp] lemma norm_sigmaAlphaVec (ΦT : Matrix (Fin 6) (Fin 6) ℝ) (nB : ℕ) (Ψm : Fin 6 → ℝ) :
    ‖sigmaAlphaVec ΦT nB Ψm‖ = 1 :=
  (correctionsJacobianLin ΦT nB Ψm).rightSingularBasis.norm_eq_one _
@[simp] lemma norm_sigmaBetaVec (ΦT : Matrix (Fin 6) (Fin 6) ℝ) (nB : ℕ) (Ψm : Fin 6 → ℝ) :
    ‖sigmaBetaVec ΦT nB Ψm‖ = 1 :=
  (correctionsJacobianLin ΦT nB Ψm).rightSingularBasis.norm_eq_one _
@[simp] lemma norm_correctionsJacobianLin_sigmaAlphaVec
    (ΦT : Matrix (Fin 6) (Fin 6) ℝ) (nB : ℕ) (Ψm : Fin 6 → ℝ) :
    ‖correctionsJacobianLin ΦT nB Ψm (sigmaAlphaVec ΦT nB Ψm)‖ = sigmaAlpha ΦT nB Ψm :=
  norm_apply_rightSingularBasis_five_eq_sigmaAlpha ΦT nB Ψm
@[simp] lemma norm_correctionsJacobianLin_sigmaBetaVec
    (ΦT : Matrix (Fin 6) (Fin 6) ℝ) (nB : ℕ) (Ψm : Fin 6 → ℝ) :
    ‖correctionsJacobianLin ΦT nB Ψm (sigmaBetaVec ΦT nB Ψm)‖ = sigmaBeta ΦT nB Ψm :=
  norm_apply_rightSingularBasis_four_eq_sigmaBeta ΦT nB Ψm
@[simp] lemma inner_sigmaAlphaVec_sigmaBetaVec
    (ΦT : Matrix (Fin 6) (Fin 6) ℝ) (nB : ℕ) (Ψm : Fin 6 → ℝ) :
    inner ℝ (sigmaAlphaVec ΦT nB Ψm) (sigmaBetaVec ΦT nB Ψm) = 0 := by
  rw [sigmaAlphaVec_def, sigmaBetaVec_def]
  exact (correctionsJacobianLin ΦT nB Ψm).rightSingularBasis.inner_eq_zero (by decide)

/-! ### 4. Bifurcation Branch Initial Guess and Reflection Symmetry Covariance -/

/-- Branch-switching initial guess
$\bm{V}_0^B = [\bm{X}_0^A; m^A] + \Delta s_0\,\delta\bm{V}_\sigma$ in $\mathbb{R}^7$. -/
def bifurcationBranchGuess (X0A : EuclideanSpace ℝ (Fin 6)) (mA Δs0 : ℝ)
    (δVσ : EuclideanSpace ℝ (Fin 7)) : EuclideanSpace ℝ (Fin 7) :=
  augStateEquiv7 (X0A, mA) + Δs0 • δVσ
lemma bifurcationBranchGuess_def (X0A : EuclideanSpace ℝ (Fin 6)) (mA Δs0 : ℝ)
    (δVσ : EuclideanSpace ℝ (Fin 7)) :
    bifurcationBranchGuess X0A mA Δs0 δVσ = augStateEquiv7 (X0A, mA) + Δs0 • δVσ := by rfl
@[simp] lemma bifurcationBranchGuess_zero_step (X0A : EuclideanSpace ℝ (Fin 6)) (mA : ℝ)
    (δVσ : EuclideanSpace ℝ (Fin 7)) :
    bifurcationBranchGuess X0A mA 0 δVσ = augStateEquiv7 (X0A, mA) := by
  simp [bifurcationBranchGuess_def]
@[simp] lemma bifurcationBranchGuess_apply_castSucc (X0A : EuclideanSpace ℝ (Fin 6)) (mA Δs0 : ℝ)
    (δVσ : EuclideanSpace ℝ (Fin 7)) (i : Fin 6) :
    bifurcationBranchGuess X0A mA Δs0 δVσ (Fin.castSucc i) =
      X0A i + Δs0 * δVσ (Fin.castSucc i) := by simp [bifurcationBranchGuess_def]
@[simp] lemma bifurcationBranchGuess_apply_six (X0A : EuclideanSpace ℝ (Fin 6)) (mA Δs0 : ℝ)
    (δVσ : EuclideanSpace ℝ (Fin 7)) :
    bifurcationBranchGuess X0A mA Δs0 δVσ 6 = mA + Δs0 * δVσ 6 := by
  simp [bifurcationBranchGuess_def]
lemma bifurcationBranchGuess_apply_last (X0A : EuclideanSpace ℝ (Fin 6)) (mA Δs0 : ℝ)
    (δVσ : EuclideanSpace ℝ (Fin 7)) :
    bifurcationBranchGuess X0A mA Δs0 δVσ (Fin.last 6) = mA + Δs0 * δVσ (Fin.last 6) := by
  simp [bifurcationBranchGuess_def]
@[simp] lemma augStateEquiv7_symm_fst_bifurcationBranchGuess (X0A : EuclideanSpace ℝ (Fin 6))
    (mA Δs0 : ℝ) (δVσ : EuclideanSpace ℝ (Fin 7)) :
    (augStateEquiv7.symm (bifurcationBranchGuess X0A mA Δs0 δVσ)).1 =
      X0A + Δs0 • (augStateEquiv7.symm δVσ).1 := by ext i; simp
lemma augStateEquiv7_symm_snd_bifurcationBranchGuess (X0A : EuclideanSpace ℝ (Fin 6))
    (mA Δs0 : ℝ) (δVσ : EuclideanSpace ℝ (Fin 7)) :
    (augStateEquiv7.symm (bifurcationBranchGuess X0A mA Δs0 δVσ)).2 =
      mA + Δs0 * (augStateEquiv7.symm δVσ).2 := by simp

/-- Six-dimensional $S_1$ reflection $[x, y, z, x', y', z']^T \mapsto [x, -y, z, -x', y', -z']^T$
at $\tau = 0$ on `EuclideanSpace ℝ (Fin 6)`. -/
def planarReflectState6 (X : EuclideanSpace ℝ (Fin 6)) : EuclideanSpace ℝ (Fin 6) :=
  stateEquiv6 (planarReflectPos (stateEquiv6.symm X).1, planarReflectVel (stateEquiv6.symm X).2)
lemma planarReflectState6_def (X : EuclideanSpace ℝ (Fin 6)) :
    planarReflectState6 X = stateEquiv6
      (planarReflectPos (stateEquiv6.symm X).1, planarReflectVel (stateEquiv6.symm X).2) := by rfl
@[simp] lemma planarReflectState6_stateEquiv6 (r v : EuclideanSpace ℝ (Fin 3)) :
    planarReflectState6 (stateEquiv6 (r, v)) =
      stateEquiv6 (planarReflectPos r, planarReflectVel v) := by simp [planarReflectState6_def]
@[simp] lemma stateEquiv6_symm_planarReflectState6 (X : EuclideanSpace ℝ (Fin 6)) :
    stateEquiv6.symm (planarReflectState6 X) =
      (planarReflectPos (stateEquiv6.symm X).1, planarReflectVel (stateEquiv6.symm X).2) := by
  simp [planarReflectState6_def]
@[simp] lemma planarReflectState6_apply_zero (X : EuclideanSpace ℝ (Fin 6)) :
    planarReflectState6 X 0 = X 0 := by simp [planarReflectState6_def]
@[simp] lemma planarReflectState6_apply_one (X : EuclideanSpace ℝ (Fin 6)) :
    planarReflectState6 X 1 = -X 1 := by simp [planarReflectState6_def]
@[simp] lemma planarReflectState6_apply_two (X : EuclideanSpace ℝ (Fin 6)) :
    planarReflectState6 X 2 = X 2 := by simp [planarReflectState6_def]
@[simp] lemma planarReflectState6_apply_three (X : EuclideanSpace ℝ (Fin 6)) :
    planarReflectState6 X 3 = -X 3 := by simp [planarReflectState6_def]
@[simp] lemma planarReflectState6_apply_four (X : EuclideanSpace ℝ (Fin 6)) :
    planarReflectState6 X 4 = X 4 := by simp [planarReflectState6_def]
@[simp] lemma planarReflectState6_apply_five (X : EuclideanSpace ℝ (Fin 6)) :
    planarReflectState6 X 5 = -X 5 := by simp [planarReflectState6_def]
@[simp] lemma planarReflectState6_planarReflectState6 (X : EuclideanSpace ℝ (Fin 6)) :
    planarReflectState6 (planarReflectState6 X) = X := by ext i; fin_cases i <;> simp
@[simp] lemma planarReflectState6_add (X Y : EuclideanSpace ℝ (Fin 6)) :
    planarReflectState6 (X + Y) = planarReflectState6 X + planarReflectState6 Y := by
  ext i; fin_cases i <;> simp <;> abel
@[simp] lemma planarReflectState6_smul (c : ℝ) (X : EuclideanSpace ℝ (Fin 6)) :
    planarReflectState6 (c • X) = c • planarReflectState6 X := by ext i; fin_cases i <;> simp
@[simp] lemma norm_planarReflectState6 (X : EuclideanSpace ℝ (Fin 6)) :
    ‖planarReflectState6 X‖ = ‖X‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), planarReflectState6_def, norm_sq_stateEquiv6,
    norm_planarReflectPos, norm_planarReflectVel, ← norm_sq_stateEquiv6,
    Prod.mk.eta, ContinuousLinearEquiv.apply_symm_apply]

/-- Lift of `planarReflectState6` to `EuclideanSpace ℝ (Fin 7)` fixing the solar parameter $m$. -/
def planarReflectAug7 (V : EuclideanSpace ℝ (Fin 7)) : EuclideanSpace ℝ (Fin 7) :=
  augStateEquiv7 (planarReflectState6 (augStateEquiv7.symm V).1, (augStateEquiv7.symm V).2)
lemma planarReflectAug7_def (V : EuclideanSpace ℝ (Fin 7)) :
    planarReflectAug7 V = augStateEquiv7
      (planarReflectState6 (augStateEquiv7.symm V).1, (augStateEquiv7.symm V).2) := by rfl
@[simp] lemma planarReflectAug7_augStateEquiv7 (X : EuclideanSpace ℝ (Fin 6)) (m : ℝ) :
    planarReflectAug7 (augStateEquiv7 (X, m)) = augStateEquiv7 (planarReflectState6 X, m) := by
  rw [planarReflectAug7_def, ContinuousLinearEquiv.symm_apply_apply]
@[simp] lemma augStateEquiv7_symm_planarReflectAug7 (V : EuclideanSpace ℝ (Fin 7)) :
    augStateEquiv7.symm (planarReflectAug7 V) =
      (planarReflectState6 (augStateEquiv7.symm V).1, (augStateEquiv7.symm V).2) := by
  rw [planarReflectAug7_def, ContinuousLinearEquiv.symm_apply_apply]
@[simp] lemma planarReflectAug7_planarReflectAug7 (V : EuclideanSpace ℝ (Fin 7)) :
    planarReflectAug7 (planarReflectAug7 V) = V := by
  rw [planarReflectAug7_def, augStateEquiv7_symm_planarReflectAug7,
    planarReflectState6_planarReflectState6, Prod.mk.eta, ContinuousLinearEquiv.apply_symm_apply]
@[simp] lemma norm_planarReflectAug7 (V : EuclideanSpace ℝ (Fin 7)) :
    ‖planarReflectAug7 V‖ = ‖V‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), planarReflectAug7_def, norm_sq_augStateEquiv7,
    norm_planarReflectState6, ← norm_sq_augStateEquiv7, Prod.mk.eta,
    ContinuousLinearEquiv.apply_symm_apply]

/-- General $S_1$-symmetry branch-reversal identity: if $\bm{X}_0^A$ is $S_1$-symmetric at
$\tau = 0$ and $\delta\bm{V}_\sigma$ has $S_1$-anti-symmetric state components with zero
$m$-component, then `planarReflectAug7` maps the $+\Delta s_0$ guess to the $-\Delta s_0$ guess. -/
theorem planarReflectAug7_bifurcationBranchGuess
    {X0A : EuclideanSpace ℝ (Fin 6)} {δVσ : EuclideanSpace ℝ (Fin 7)} (mA Δs0 : ℝ)
    (hX : planarReflectState6 X0A = X0A)
    (hδX : planarReflectState6 (augStateEquiv7.symm δVσ).1 = -(augStateEquiv7.symm δVσ).1)
    (hδm : (augStateEquiv7.symm δVσ).2 = 0) :
    planarReflectAug7 (bifurcationBranchGuess X0A mA Δs0 δVσ) =
      bifurcationBranchGuess X0A mA (-Δs0) δVσ := by
  have hδ6 : δVσ 6 = 0 := by simpa using hδm
  apply augStateEquiv7.symm.injective; ext i
  · simp [planarReflectState6_add, planarReflectState6_smul, hX, hδX, neg_smul]
  · simp [hδ6]

/-- Exact $S_1$-symmetry alignment formula for $\bm{X}_0^A = [x_0, 0, 0, 0, y'_0, 0]^T$ at
$\tau = 0$ and $\delta\bm{V}_\sigma = [0, \delta y_0, 0, \delta x'_0, 0, 0, 0]^T$. -/
theorem planarReflectAug7_bifurcationBranchGuess_aligned (x0 dy0Vel δy0 δvx0 mA Δs0 : ℝ) :
    let X0A := stateEquiv6 (!₂[x0, 0, 0], !₂[0, dy0Vel, 0])
    let δVσ := augStateEquiv7 (stateEquiv6 (!₂[0, δy0, 0], !₂[δvx0, 0, 0]), 0)
    planarReflectAug7 (bifurcationBranchGuess X0A mA Δs0 δVσ) =
      bifurcationBranchGuess X0A mA (-Δs0) δVσ := by
  refine planarReflectAug7_bifurcationBranchGuess mA Δs0 ?_ ?_ ?_
  · ext i; fin_cases i <;> simp
  · rw [ContinuousLinearEquiv.symm_apply_apply]; ext i; fin_cases i <;> simp
  · simp

/-- Periodic-orbit branch pairing under $S_1$ between $+\Delta s_0$ and $-\Delta s_0$ states. -/
theorem periodic_planarReflectState6_neg_of_bifurcationBranchGuess
    {μ mA T Δs0 : ℝ} {X0A : EuclideanSpace ℝ (Fin 6)} {δVσ : EuclideanSpace ℝ (Fin 7)}
    {X : ℝ → EuclideanSpace ℝ (Fin 6)} (hX : planarReflectState6 X0A = X0A)
    (hδX : planarReflectState6 (augStateEquiv7.symm δVσ).1 = -(augStateEquiv7.symm δVσ).1)
    (hδm : (augStateEquiv7.symm δVσ).2 = 0)
    (hsol : IsHr4bpSolution μ mA
      (fun t ↦ (stateEquiv6.symm (X t)).1) (fun t ↦ (stateEquiv6.symm (X t)).2))
    (hper : Function.Periodic X T)
    (hinit : X 0 = (augStateEquiv7.symm (bifurcationBranchGuess X0A mA Δs0 δVσ)).1) :
    let X' := fun t ↦ planarReflectState6 (X (-t))
    IsHr4bpSolution μ mA
        (fun t ↦ (stateEquiv6.symm (X' t)).1) (fun t ↦ (stateEquiv6.symm (X' t)).2) ∧
      Function.Periodic X' T ∧
      X' 0 = (augStateEquiv7.symm (bifurcationBranchGuess X0A mA (-Δs0) δVσ)).1 := by
  have hr : Function.Periodic (fun t ↦ (stateEquiv6.symm (X t)).1) T :=
    fun t ↦ congr_arg (fun Z ↦ (stateEquiv6.symm Z).1) (hper t)
  obtain ⟨hsol', _, _, _⟩ := hsol.periodic_planarReflect_neg hr 0
  refine ⟨by simpa using hsol', fun t ↦ ?_, ?_⟩
  · dsimp; rw [show -(t + T) = -t - T by ring, hper.sub_eq]
  · dsimp; rw [neg_zero, hinit]
    simpa using congr_arg (fun V ↦ (augStateEquiv7.symm V).1)
      (planarReflectAug7_bifurcationBranchGuess mA Δs0 hX hδX hδm)

/-- Six-dimensional northern/southern out-of-plane reflection on `EuclideanSpace ℝ (Fin 6)`. -/
def zReflectState6 (X : EuclideanSpace ℝ (Fin 6)) : EuclideanSpace ℝ (Fin 6) :=
  stateEquiv6 (zReflectVec (stateEquiv6.symm X).1, zReflectVec (stateEquiv6.symm X).2)
lemma zReflectState6_def (X : EuclideanSpace ℝ (Fin 6)) :
    zReflectState6 X =
      stateEquiv6 (zReflectVec (stateEquiv6.symm X).1, zReflectVec (stateEquiv6.symm X).2) := by
  rfl
@[simp] lemma stateEquiv6_symm_zReflectState6 (X : EuclideanSpace ℝ (Fin 6)) :
    stateEquiv6.symm (zReflectState6 X) =
      (zReflectVec (stateEquiv6.symm X).1, zReflectVec (stateEquiv6.symm X).2) := by
  simp [zReflectState6_def]
@[simp] lemma zReflectState6_zReflectState6 (X : EuclideanSpace ℝ (Fin 6)) :
    zReflectState6 (zReflectState6 X) = X := by ext i; fin_cases i <;> simp [zReflectState6_def]

/-- Lift of `zReflectState6` to `EuclideanSpace ℝ (Fin 7)` fixing the solar parameter $m$. -/
def zReflectAug7 (V : EuclideanSpace ℝ (Fin 7)) : EuclideanSpace ℝ (Fin 7) :=
  augStateEquiv7 (zReflectState6 (augStateEquiv7.symm V).1, (augStateEquiv7.symm V).2)
lemma zReflectAug7_def (V : EuclideanSpace ℝ (Fin 7)) :
    zReflectAug7 V =
      augStateEquiv7 (zReflectState6 (augStateEquiv7.symm V).1, (augStateEquiv7.symm V).2) := by
  rfl
@[simp] lemma augStateEquiv7_symm_zReflectAug7 (V : EuclideanSpace ℝ (Fin 7)) :
    augStateEquiv7.symm (zReflectAug7 V) =
      (zReflectState6 (augStateEquiv7.symm V).1, (augStateEquiv7.symm V).2) := by
  rw [zReflectAug7_def, ContinuousLinearEquiv.symm_apply_apply]

/-- Northern/southern branch-reversal identity for planar $\bm{X}_0^A$ and out-of-plane
$\delta\bm{V}_\sigma$. -/
theorem zReflectAug7_bifurcationBranchGuess_aligned (x0 y0 vx0 vy0 δz0 δvz0 mA Δs0 : ℝ) :
    let X0A := stateEquiv6 (!₂[x0, y0, 0], !₂[vx0, vy0, 0])
    let δVσ := augStateEquiv7 (stateEquiv6 (!₂[0, 0, δz0], !₂[0, 0, δvz0]), 0)
    zReflectAug7 (bifurcationBranchGuess X0A mA Δs0 δVσ) =
      bifurcationBranchGuess X0A mA (-Δs0) δVσ := by
  apply augStateEquiv7.symm.injective; ext i
  · fin_cases i <;> simp [zReflectState6_def]
  · simp

/-- Northern/southern periodic-orbit pairing via `zReflectState6`. -/
theorem periodic_zReflectState6_of_bifurcationBranchGuess
    {μ m T : ℝ} {X : ℝ → EuclideanSpace ℝ (Fin 6)}
    (hsol : IsHr4bpSolution μ m
      (fun t ↦ (stateEquiv6.symm (X t)).1) (fun t ↦ (stateEquiv6.symm (X t)).2))
    (hper : Function.Periodic X T) :
    let X' := fun t ↦ zReflectState6 (X t)
    IsHr4bpSolution μ m
        (fun t ↦ (stateEquiv6.symm (X' t)).1) (fun t ↦ (stateEquiv6.symm (X' t)).2) ∧
      Function.Periodic X' T ∧ X' 0 = zReflectState6 (X 0) := by
  have hr : Function.Periodic (fun t ↦ (stateEquiv6.symm (X t)).1) T :=
    fun t ↦ congr_arg (fun Z ↦ (stateEquiv6.symm Z).1) (hper t)
  obtain ⟨hsol', _, _⟩ := hsol.periodic_zReflect hr
  exact ⟨by simpa using hsol', fun t ↦ congr_arg zReflectState6 (hper t), rfl⟩

/-! ### 5. Concrete Non-Degenerate Intended-Domain Witnesses -/

private lemma sq_singularValues_correctionsJacobianLin_of_diagonal
    (d μ : Fin 6 → ℝ) (i₀ : Fin 6) (c : ℝ) (hμ : Antitone μ)
    (hdiag : ∀ i : Fin 6, (d i - 1) ^ 2 + (if i = i₀ then c else 0) ^ 2 = μ i) (k : Fin 6) :
    (correctionsJacobianLin (Matrix.diagonal d) 1
      (fun i ↦ if i = i₀ then c else 0)).singularValues k ^ 2 = μ k := by
  let Ψm : Fin 6 → ℝ := fun i ↦ if i = i₀ then c else 0
  let M : Matrix (Fin 6) (Fin 7) ℝ := correctionsJacobianDB (Matrix.diagonal d) 1 Ψm
  let B := LinearMap.adjoint (correctionsJacobianLin (Matrix.diagonal d) 1 Ψm)
  let e : OrthonormalBasis (Fin 6) ℝ (EuclideanSpace ℝ (Fin 6)) :=
    EuclideanSpace.basisFun (Fin 6) ℝ
  have hsub : Matrix.diagonal d - (1 : Matrix (Fin 6) (Fin 6) ℝ) =
      Matrix.diagonal (fun j ↦ d j - 1) := by rw [← Matrix.diagonal_one, ← Matrix.diagonal_sub]
  have hMMt : M * M.transpose = Matrix.diagonal μ := by
    ext i r
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    simp only [Matrix.transpose_apply, M, correctionsJacobianDB_apply_castSucc,
      correctionsJacobianDB_apply_last, pow_one, hsub]
    have hsum : ∑ j : Fin 6, Matrix.diagonal (fun k ↦ d k - 1) i j *
          Matrix.diagonal (fun k ↦ d k - 1) r j =
        (Matrix.diagonal (fun k ↦ d k - 1) *
          (Matrix.diagonal (fun k ↦ d k - 1)).transpose) i r := by
      rw [Matrix.mul_apply]; exact Finset.sum_congr rfl fun _ _ ↦ rfl
    rw [hsum, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    rcases eq_or_ne i r with rfl | hir
    · simp only [Matrix.diagonal_apply_eq, ← sq]; exact hdiag i
    · have hΨ : Ψm i * Ψm r = 0 := by
        dsimp only [Ψm]; split_ifs with hi hr
        · exact absurd (hi.trans hr.symm) hir
        all_goals ring
      simp [Matrix.diagonal_apply_ne _ hir, hΨ]
  have hgram : ∀ i : Fin 6, (LinearMap.adjoint B ∘ₗ B) (e i) = μ i • e i := fun i ↦ by
    rw [LinearMap.adjoint_adjoint]
    change correctionsJacobianLin (Matrix.diagonal d) 1 Ψm
      (LinearMap.adjoint (correctionsJacobianLin (Matrix.diagonal d) 1 Ψm) (e i)) = μ i • e i
    rw [correctionsJacobianLin_def, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial]
    change (M.toEuclideanLin ∘ₗ M.transpose.toEuclideanLin) (e i) = μ i • e i
    rw [(Matrix.toLpLin_mul_same 2 M M.transpose).symm, hMMt]
    exact Matrix.toLin_diagonal_apply_self e μ i
  rw [← LinearMap.singularValues_adjoint]
  exact B.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis e hμ hgram k

/-- Non-degenerate intended-domain witness for $[DB]$ at $n_B = 1$ with $\det \Phi_T = 1$,
$\Psi_m \neq 0$, full row rank $6$, $0 < \sigma_\alpha = 1 / 2 < \sigma_\beta = 3 / 4$, and
$\sigma_6([DB]) = 0$. -/
theorem exists_correctionsJacobianDB_witness :
    ∃ (ΦT : Matrix (Fin 6) (Fin 6) ℝ) (Ψm : Fin 6 → ℝ),
      ΦT.det = 1 ∧ Ψm ≠ 0 ∧
      Module.finrank ℝ (LinearMap.range (correctionsJacobianLin ΦT 1 Ψm)) = 6 ∧
      sigmaAlpha ΦT 1 Ψm = 1 / 2 ∧ sigmaBeta ΦT 1 Ψm = 3 / 4 ∧
      0 < sigmaAlpha ΦT 1 Ψm ∧ sigmaAlpha ΦT 1 Ψm < sigmaBeta ΦT 1 Ψm ∧
      (correctionsJacobianLin ΦT 1 Ψm).singularValues 6 = 0 := by
  let d : Fin 6 → ℝ := ![4, 5 / 2, 2, 2 / 5, 1 / 4, 1 / 2]
  let ΦT : Matrix (Fin 6) (Fin 6) ℝ := Matrix.diagonal d
  let Ψm : Fin 6 → ℝ := fun i ↦ if i = 3 then 4 / 5 else 0
  have hdet : ΦT.det = 1 := by rw [Matrix.det_diagonal, Fin.prod_univ_six]; simp [d]; norm_num
  have hΨ_ne : Ψm ≠ 0 := fun h0 ↦ by have h3 := congr_fun h0 3; norm_num [Ψm] at h3
  let μ : Fin 6 → ℝ := ![9, 9 / 4, 1, 1, 9 / 16, 1 / 4]
  have hμ_anti : Antitone μ := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [μ] at hij ⊢ <;> norm_num
  have hsq : ∀ k : Fin 6, (correctionsJacobianLin ΦT 1 Ψm).singularValues k ^ 2 = μ k :=
    sq_singularValues_correctionsJacobianLin_of_diagonal d μ 3 (4 / 5) hμ_anti fun i ↦ by
      fin_cases i <;> simp [d, μ] <;> norm_num
  have h5 : (correctionsJacobianLin ΦT 1 Ψm).singularValues 5 ^ 2 = μ 5 := by simpa using hsq 5
  have h4 : (correctionsJacobianLin ΦT 1 Ψm).singularValues 4 ^ 2 = μ 4 := by simpa using hsq 4
  have hα : sigmaAlpha ΦT 1 Ψm = 1 / 2 := (sq_eq_sq₀ (sigmaAlpha_nonneg ΦT 1 Ψm) (by norm_num)).mp
    (by rw [sigmaAlpha_def, h5]; simp [μ]; norm_num)
  have hβ : sigmaBeta ΦT 1 Ψm = 3 / 4 := (sq_eq_sq₀ (sigmaBeta_nonneg ΦT 1 Ψm) (by norm_num)).mp
    (by rw [sigmaBeta_def, h4]; simp [μ]; norm_num)
  have hα_pos : 0 < sigmaAlpha ΦT 1 Ψm := by linarith
  exact ⟨ΦT, Ψm, hdet, hΨ_ne, (sigmaAlpha_pos_iff ΦT 1 Ψm).mp hα_pos, hα, hβ, hα_pos, by linarith,
    singularValues_correctionsJacobianLin_six ΦT 1 Ψm⟩

/-- Rank-deficient tangent-bifurcation witness at $n_B = 1$ with $\det \Phi_T = 1$, rank $5$,
$\sigma_\alpha = 0$, and $\sigma_\beta = 3 / 4 > 0$. -/
theorem exists_correctionsJacobianDB_rank_five_witness :
    ∃ (ΦT : Matrix (Fin 6) (Fin 6) ℝ) (Ψm : Fin 6 → ℝ),
      ΦT.det = 1 ∧ Module.finrank ℝ (LinearMap.range (correctionsJacobianLin ΦT 1 Ψm)) = 5 ∧
      sigmaAlpha ΦT 1 Ψm = 0 ∧ sigmaBeta ΦT 1 Ψm = 3 / 4 ∧ 0 < sigmaBeta ΦT 1 Ψm := by
  let d : Fin 6 → ℝ := ![5 / 2, 2, 2, 2 / 5, 1 / 4, 1]
  let ΦT : Matrix (Fin 6) (Fin 6) ℝ := Matrix.diagonal d
  let Ψm : Fin 6 → ℝ := fun i ↦ if i = 3 then 4 / 5 else 0
  have hdet : ΦT.det = 1 := by rw [Matrix.det_diagonal, Fin.prod_univ_six]; simp [d]; norm_num
  let μ : Fin 6 → ℝ := ![9 / 4, 1, 1, 1, 9 / 16, 0]
  have hμ_anti : Antitone μ := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [μ] at hij ⊢ <;> norm_num
  have hsq : ∀ k : Fin 6, (correctionsJacobianLin ΦT 1 Ψm).singularValues k ^ 2 = μ k :=
    sq_singularValues_correctionsJacobianLin_of_diagonal d μ 3 (4 / 5) hμ_anti fun i ↦ by
      fin_cases i <;> simp [d, μ] <;> norm_num
  have h5 : (correctionsJacobianLin ΦT 1 Ψm).singularValues 5 ^ 2 = μ 5 := by simpa using hsq 5
  have h4 : (correctionsJacobianLin ΦT 1 Ψm).singularValues 4 ^ 2 = μ 4 := by simpa using hsq 4
  have hα : sigmaAlpha ΦT 1 Ψm = 0 := sq_eq_zero_iff.mp (by rw [sigmaAlpha_def, h5]; simp [μ])
  have hβ : sigmaBeta ΦT 1 Ψm = 3 / 4 := (sq_eq_sq₀ (sigmaBeta_nonneg ΦT 1 Ψm) (by norm_num)).mp
    (by rw [sigmaBeta_def, h4]; simp [μ]; norm_num)
  have hle5 : Module.finrank ℝ (LinearMap.range (correctionsJacobianLin ΦT 1 Ψm)) ≤ 5 :=
    (sigmaAlpha_eq_zero_iff ΦT 1 Ψm).mp hα
  have hgt4 : 4 < Module.finrank ℝ (LinearMap.range (correctionsJacobianLin ΦT 1 Ψm)) := by
    rw [← (correctionsJacobianLin ΦT 1 Ψm).singularValues_pos_iff_lt_finrank_range,
      ← sigmaBeta_def, hβ]; norm_num
  exact ⟨ΦT, Ψm, hdet, by omega, hα, hβ, by linarith⟩

end Papers.arxiv_2402_19181

end

end
