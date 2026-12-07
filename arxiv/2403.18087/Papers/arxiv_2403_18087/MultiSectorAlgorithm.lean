module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongyu Li, Shanpu Shen, Yumeng Zhang, Bruno
   Clerckx, "Channel Estimation and Beamforming for Beyond Diagonal Reconfigurable Intelligent
   Surfaces", arXiv:2403.18087 (v2), https://arxiv.org/abs/2403.18087v2. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_18087.MultiSectorBeamforming

/-!
# Multi-Sector BD-RIS Precoder Subproblem and Algorithm Convergence

Formalizes the Step-S4 convex precoder subproblem and the Steps S1–S6 four-block alternating
optimization convergence guarantees from Section IV-B of Li, Shen, Zhang, and Clerckx
(`arXiv:2403.18087v2`):
* Step-S4 precoder quadratic subproblem (`userEffChannelVec`, `precoderLinearVec`,
  `precoderTotalLinearVec`, `precoderQuadMatrix`, `multiSectorPrecoderObj`), Hermitian symmetry and
  positive semidefiniteness (`precoderQuadMatrix_isHermitian`, `precoderQuadMatrix_posSemidef`),
  KKT conditions and global optimality (`IsPrecoderKktOptimal`,
  `precoderClosedForm_isPrecoderKktOptimal`, `multiSectorPrecoderObj_le_of_kkt`,
  `fpSurrogate_le_of_precoderKkt`).
* Four-block alternating optimization ascent for sum rate, surrogate, and spectral efficiency
  (`fpAlgorithm_step_monotone`, `fpAlgorithm_priorSurrogate_le_step`,
  `fpAlgorithm_spectralEfficiency_monotone`, `fpAlgorithm_kkt_singleTile_step_monotone`), plus a
  concrete non-vacuity witness (`precoderClosedForm_and_fpAlgorithm_nonvacuity`).

## Source correspondence
* `V10.tex` (`sec:beamforming`, Section IV-B, Steps S1–S6).

## Formalization Notes
None in these declarations; the base-2 surrogate scaling discrepancy at `V10.tex:665` is handled
in `MultiSectorBeamforming`.
-/

public section

noncomputable section

namespace Papers.arxiv_2403_18087

open scoped Matrix ComplexOrder

section MultiSectorPrecoderSubproblem

variable {L K N Mbar G₂ : Type*}

/-- Effective user channel vector
$\tilde{\mathbf{h}}_{l,k}^{\mathrm{eff}} = \tilde{\mathbf{Q}}_k \tilde{\bm{\theta}}_l \in
\mathbb{C}^N$ for user $k$ and sector $l$ (Step S4, `V10.tex:667`). -/
def userEffChannelVec [Fintype Mbar] [Fintype G₂]
    (Θ : L → G₂ → Matrix Mbar Mbar ℂ) (Qhat : K → G₂ → Matrix N (Mbar × Mbar) ℂ)
    (l : L) (k : K) : N → ℂ :=
  userStackedChannel Qhat k *ᵥ sectorThetaVec Θ l

theorem userEffChannelVec_def [Fintype Mbar] [Fintype G₂]
    (Θ : L → G₂ → Matrix Mbar Mbar ℂ) (Qhat : K → G₂ → Matrix N (Mbar × Mbar) ℂ)
    (l : L) (k : K) :
    userEffChannelVec Θ Qhat l k = userStackedChannel Qhat k *ᵥ sectorThetaVec Θ l := by
  rfl

theorem effectiveUserChannel_eq_effVec_dot [Fintype N] [Fintype Mbar] [Fintype G₂]
    (Θ : L → G₂ → Matrix Mbar Mbar ℂ) (Qhat : K → G₂ → Matrix N (Mbar × Mbar) ℂ)
    (l : L) (k : K) (p_k' : N → ℂ) :
    effectiveUserChannel Θ Qhat l k p_k' = userEffChannelVec Θ Qhat l k ⬝ᵥ p_k' := by
  rw [effectiveUserChannel_def, userEffChannelVec_def, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]

/-- Per-sector-user precoder linear coefficient vector
$\sqrt{1 + \iota_k} \tau_k^* \tilde{\mathbf{Q}}_k \tilde{\bm{\theta}}_l \in \mathbb{C}^N$
for $k \in \mathcal{K}_l$. -/
def precoderLinearVec [Fintype Mbar] [Fintype G₂]
    (Θ : L → G₂ → Matrix Mbar Mbar ℂ) (Qhat : K → G₂ → Matrix N (Mbar × Mbar) ℂ)
    (ι : K → ℝ) (τ : K → ℂ) (l : L) (k : K) : N → ℂ :=
  ((Real.sqrt (1 + ι k) : ℂ) * star (τ k)) • userEffChannelVec Θ Qhat l k

theorem precoderLinearVec_def [Fintype Mbar] [Fintype G₂]
    (Θ : L → G₂ → Matrix Mbar Mbar ℂ) (Qhat : K → G₂ → Matrix N (Mbar × Mbar) ℂ)
    (ι : K → ℝ) (τ : K → ℂ) (l : L) (k : K) :
    precoderLinearVec Θ Qhat ι τ l k =
      ((Real.sqrt (1 + ι k) : ℂ) * star (τ k)) • userEffChannelVec Θ Qhat l k := by
  rfl

/-- Aggregated user precoder linear vector summed over all sectors containing user $k$
(reducing to `precoderLinearVec Θ Qhat ι τ (userSector k) k` on a sector partition). -/
def precoderTotalLinearVec [Fintype L] [Fintype Mbar] [Fintype G₂] [DecidableEq K]
    (sectorUsers : L → Finset K) (Θ : L → G₂ → Matrix Mbar Mbar ℂ)
    (Qhat : K → G₂ → Matrix N (Mbar × Mbar) ℂ) (ι : K → ℝ) (τ : K → ℂ) (k : K) : N → ℂ :=
  ∑ l : L, if k ∈ sectorUsers l then precoderLinearVec Θ Qhat ι τ l k else 0

theorem precoderTotalLinearVec_def [Fintype L] [Fintype Mbar] [Fintype G₂] [DecidableEq K]
    (sectorUsers : L → Finset K) (Θ : L → G₂ → Matrix Mbar Mbar ℂ)
    (Qhat : K → G₂ → Matrix N (Mbar × Mbar) ℂ) (ι : K → ℝ) (τ : K → ℂ) (k : K) :
    precoderTotalLinearVec sectorUsers Θ Qhat ι τ k =
      ∑ l : L, if k ∈ sectorUsers l then precoderLinearVec Θ Qhat ι τ l k else 0 := by
  rfl

theorem precoderTotalLinearVec_eq_sector [Fintype L] [Fintype Mbar] [Fintype G₂] [DecidableEq K]
    (sectorUsers : L → Finset K) (userSector : K → L)
    (hpart : ∀ l k, k ∈ sectorUsers l → userSector k = l)
    (Θ : L → G₂ → Matrix Mbar Mbar ℂ) (Qhat : K → G₂ → Matrix N (Mbar × Mbar) ℂ)
    (ι : K → ℝ) (τ : K → ℂ) {k : K} (hk : k ∈ sectorUsers (userSector k)) :
    precoderTotalLinearVec sectorUsers Θ Qhat ι τ k =
      precoderLinearVec Θ Qhat ι τ (userSector k) k := by
  rw [precoderTotalLinearVec_def]
  refine (Finset.sum_eq_single (userSector k) ?_ ?_).trans (by simp [hk])
  · intro l _ hl
    have hnotin : k ∉ sectorUsers l := fun hm ↦ hl (hpart l k hm).symm
    simp [hnotin]
  · intro hmem
    exact (hmem (Finset.mem_univ _)).elim

/-- Shared precoder quadratic matrix
$\mathbf{A} = \sum_{l \in \mathcal{L}} \sum_{k_0 \in \mathcal{K}_l} |\tau_{k_0}|^2
(\tilde{\mathbf{Q}}_{k_0} \tilde{\bm{\theta}}_l)^*
(\tilde{\mathbf{Q}}_{k_0} \tilde{\bm{\theta}}_l)^T \in \mathbb{C}^{N \times N}$
(Step S4, `V10.tex:667, 698`). -/
def precoderQuadMatrix [Fintype L] [Fintype Mbar] [Fintype G₂]
    (sectorUsers : L → Finset K) (Θ : L → G₂ → Matrix Mbar Mbar ℂ)
    (Qhat : K → G₂ → Matrix N (Mbar × Mbar) ℂ) (τ : K → ℂ) : Matrix N N ℂ :=
  ∑ l : L, ∑ k₀ ∈ sectorUsers l, ((Complex.normSq (τ k₀) : ℝ) : ℂ) •
    Matrix.vecMulVec (star (userEffChannelVec Θ Qhat l k₀)) (userEffChannelVec Θ Qhat l k₀)

theorem precoderQuadMatrix_def [Fintype L] [Fintype Mbar] [Fintype G₂]
    (sectorUsers : L → Finset K) (Θ : L → G₂ → Matrix Mbar Mbar ℂ)
    (Qhat : K → G₂ → Matrix N (Mbar × Mbar) ℂ) (τ : K → ℂ) :
    precoderQuadMatrix sectorUsers Θ Qhat τ =
      ∑ l : L, ∑ k₀ ∈ sectorUsers l, ((Complex.normSq (τ k₀) : ℝ) : ℂ) •
        Matrix.vecMulVec (star (userEffChannelVec Θ Qhat l k₀))
          (userEffChannelVec Θ Qhat l k₀) := by
  rfl

/-- Hermitian symmetry of the Step-S4 precoder quadratic matrix $\mathbf{A}^H = \mathbf{A}$. -/
theorem precoderQuadMatrix_isHermitian [Fintype L] [Fintype Mbar] [Fintype G₂]
    (sectorUsers : L → Finset K) (Θ : L → G₂ → Matrix Mbar Mbar ℂ)
    (Qhat : K → G₂ → Matrix N (Mbar × Mbar) ℂ) (τ : K → ℂ) :
    (precoderQuadMatrix sectorUsers Θ Qhat τ).IsHermitian := by
  ext i j
  simp only [precoderQuadMatrix_def, Matrix.conjTranspose_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, Pi.star_apply, star_sum,
    star_mul', star_star]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k₀ _ ↦ ?_
  rw [Complex.star_def, Complex.conj_ofReal]
  ring

/-- Positive semidefiniteness $\mathbf{A} \succeq \mathbf{0}$ of the Step-S4 precoder quadratic
matrix. -/
theorem precoderQuadMatrix_posSemidef [Fintype L] [Fintype Mbar] [Fintype G₂]
    (sectorUsers : L → Finset K) (Θ : L → G₂ → Matrix Mbar Mbar ℂ)
    (Qhat : K → G₂ → Matrix N (Mbar × Mbar) ℂ) (τ : K → ℂ) :
    (precoderQuadMatrix sectorUsers Θ Qhat τ).PosSemidef := by
  rw [precoderQuadMatrix_def]
  refine Finset.sum_induction _ (fun M : Matrix N N ℂ ↦ M.PosSemidef)
    (fun _ _ ha hb ↦ ha.add hb) Matrix.PosSemidef.zero fun l _ ↦ ?_
  refine Finset.sum_induction _ (fun M : Matrix N N ℂ ↦ M.PosSemidef)
    (fun _ _ ha hb ↦ ha.add hb) Matrix.PosSemidef.zero fun k₀ _ ↦ ?_
  have hrank1 : (Matrix.vecMulVec (star (userEffChannelVec Θ Qhat l k₀))
      (userEffChannelVec Θ Qhat l k₀)).PosSemidef := by
    simpa using Matrix.posSemidef_vecMulVec_self_star (star (userEffChannelVec Θ Qhat l k₀))
  exact hrank1.smul (Complex.zero_le_real.mpr (Complex.normSq_nonneg (τ k₀)))

/-- Multi-sector precoder subproblem objective (Step S4, `V10.tex:667`):
$\sum_{k \in \mathcal{K}} \bigl(2 \Re\{\mathbf{b}_k^T \mathbf{p}_k\} -
\Re(\mathbf{p}_k^H \mathbf{A} \mathbf{p}_k)\bigr)$. -/
def multiSectorPrecoderObj [Fintype L] [Fintype K] [Fintype N] [Fintype Mbar] [Fintype G₂]
    [DecidableEq K] (sectorUsers : L → Finset K) (Θ : L → G₂ → Matrix Mbar Mbar ℂ)
    (Qhat : K → G₂ → Matrix N (Mbar × Mbar) ℂ) (p : K → N → ℂ) (ι : K → ℝ)
    (τ : K → ℂ) : ℝ :=
  ∑ k : K, (2 * (precoderTotalLinearVec sectorUsers Θ Qhat ι τ k ⬝ᵥ p k).re -
    (star (p k) ⬝ᵥ (precoderQuadMatrix sectorUsers Θ Qhat τ *ᵥ p k)).re)

theorem multiSectorPrecoderObj_def [Fintype L] [Fintype K] [Fintype N] [Fintype Mbar] [Fintype G₂]
    [DecidableEq K] (sectorUsers : L → Finset K) (Θ : L → G₂ → Matrix Mbar Mbar ℂ)
    (Qhat : K → G₂ → Matrix N (Mbar × Mbar) ℂ) (p : K → N → ℂ) (ι : K → ℝ)
    (τ : K → ℂ) :
    multiSectorPrecoderObj sectorUsers Θ Qhat p ι τ =
      ∑ k : K, (2 * (precoderTotalLinearVec sectorUsers Θ Qhat ι τ k ⬝ᵥ p k).re -
        (star (p k) ⬝ᵥ (precoderQuadMatrix sectorUsers Θ Qhat τ *ᵥ p k)).re) := by
  rfl

private theorem star_dot_vecMulVec_mulVec [Fintype N] (v x : N → ℂ) :
    star x ⬝ᵥ (Matrix.vecMulVec (star v) v *ᵥ x) = (Complex.normSq (v ⬝ᵥ x) : ℂ) := by
  rw [Complex.normSq_eq_conj_mul_self, ← Complex.star_def]
  simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Pi.star_apply,
    star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Isolates the precoder-dependent objective `multiSectorPrecoderObj` inside `fpSurrogate`. -/
theorem fpSurrogate_eq_add_inv_log_mul_precoderObj [Fintype L] [Fintype K] [Fintype N]
    [Fintype Mbar] [Fintype G₂] [DecidableEq K] (σ'sq : ℝ) (sectorUsers : L → Finset K)
    (Θ : L → G₂ → Matrix Mbar Mbar ℂ) (Qhat : K → G₂ → Matrix N (Mbar × Mbar) ℂ)
    (p : K → N → ℂ) (ι : K → ℝ) (τ : K → ℂ) :
    fpSurrogate σ'sq sectorUsers Θ Qhat p ι τ =
      (∑ l : L, ∑ k ∈ sectorUsers l,
        (Real.logb 2 (1 + ι k) + (Real.log 2)⁻¹ * (-ι k - Complex.normSq (τ k) * σ'sq))) +
      (Real.log 2)⁻¹ * multiSectorPrecoderObj sectorUsers Θ Qhat p ι τ := by
  have hlin :
      ∑ l : L, ∑ k ∈ sectorUsers l,
          2 * Real.sqrt (1 + ι k) * (star (τ k) * effectiveUserChannel Θ Qhat l k (p k)).re =
        ∑ k : K, 2 * (precoderTotalLinearVec sectorUsers Θ Qhat ι τ k ⬝ᵥ p k).re := by
    have hterm : ∀ l k,
        2 * Real.sqrt (1 + ι k) * (star (τ k) * effectiveUserChannel Θ Qhat l k (p k)).re =
          2 * (precoderLinearVec Θ Qhat ι τ l k ⬝ᵥ p k).re := by
      intro l k
      rw [precoderLinearVec_def, smul_dotProduct, smul_eq_mul, ← effectiveUserChannel_eq_effVec_dot,
        mul_assoc (Real.sqrt (1 + ι k) : ℂ), Complex.re_ofReal_mul, mul_assoc]
    simp_rw [hterm]
    have hite : ∀ l : L,
        ∑ k ∈ sectorUsers l, 2 * (precoderLinearVec Θ Qhat ι τ l k ⬝ᵥ p k).re =
          ∑ k : K, if k ∈ sectorUsers l
            then 2 * (precoderLinearVec Θ Qhat ι τ l k ⬝ᵥ p k).re else 0 := by
      intro l
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    simp_rw [hite]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [precoderTotalLinearVec_def, sum_dotProduct, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    split_ifs <;> simp
  have hquad :
      ∑ l : L, ∑ k₀ ∈ sectorUsers l, Complex.normSq (τ k₀) *
          ∑ k' : K, Complex.normSq (effectiveUserChannel Θ Qhat l k₀ (p k')) =
        ∑ k' : K, (star (p k') ⬝ᵥ (precoderQuadMatrix sectorUsers Θ Qhat τ *ᵥ p k')).re := by
    have hswap :
        ∑ l : L, ∑ k₀ ∈ sectorUsers l, Complex.normSq (τ k₀) *
            ∑ k' : K, Complex.normSq (effectiveUserChannel Θ Qhat l k₀ (p k')) =
          ∑ k' : K, ∑ l : L, ∑ k₀ ∈ sectorUsers l,
            Complex.normSq (τ k₀) * Complex.normSq (effectiveUserChannel Θ Qhat l k₀ (p k')) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_congr rfl fun l _ ↦ Finset.sum_comm, Finset.sum_comm]
    rw [hswap]
    refine Finset.sum_congr rfl fun k' _ ↦ ?_
    rw [precoderQuadMatrix_def, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun k₀ _ ↦ ?_
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, star_dot_vecMulVec_mulVec,
      ← Complex.ofReal_mul, Complex.ofReal_re, effectiveUserChannel_eq_effVec_dot]
  have hobj :
      ∑ l : L, ∑ k ∈ sectorUsers l, (2 * Real.sqrt (1 + ι k) *
          (star (τ k) * effectiveUserChannel Θ Qhat l k (p k)).re - Complex.normSq (τ k) *
          ∑ k' : K, Complex.normSq (effectiveUserChannel Θ Qhat l k (p k'))) =
        multiSectorPrecoderObj sectorUsers Θ Qhat p ι τ := by
    simp_rw [Finset.sum_sub_distrib]
    rw [hlin, hquad, multiSectorPrecoderObj_def, Finset.sum_sub_distrib]
  rw [fpSurrogate_def]
  have hsplit : ∀ l : L,
      ∑ k ∈ sectorUsers l, (Real.logb 2 (1 + ι k) + (Real.log 2)⁻¹ * (-ι k +
        2 * Real.sqrt (1 + ι k) * (star (τ k) * effectiveUserChannel Θ Qhat l k (p k)).re -
        Complex.normSq (τ k) * userTotalSignalPlusNoise σ'sq Θ Qhat p l k)) =
      (∑ k ∈ sectorUsers l,
        (Real.logb 2 (1 + ι k) + (Real.log 2)⁻¹ * (-ι k - Complex.normSq (τ k) * σ'sq))) +
      (Real.log 2)⁻¹ * ∑ k ∈ sectorUsers l, (2 * Real.sqrt (1 + ι k) *
        (star (τ k) * effectiveUserChannel Θ Qhat l k (p k)).re -
        Complex.normSq (τ k) *
          ∑ k' : K, Complex.normSq (effectiveUserChannel Θ Qhat l k (p k'))) := by
    intro l
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [userTotalSignalPlusNoise_def]
    ring
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, hobj]

/-- First-order KKT optimality condition for the convex precoder subproblem (Step S4,
`V10.tex:667, 698`): primal feasibility $\sum_k \|\mathbf{p}_k^\star\|_2^2 \le P_\mathrm{d}$,
dual feasibility $\mu \ge 0$, complementary slackness
$\mu (P_\mathrm{d} - \sum_k \|\mathbf{p}_k^\star\|_2^2) = 0$, and stationarity
$(\mathbf{A} + \mu \mathbf{I}_N)\mathbf{p}_k^\star = \mathbf{b}_k^*$. -/
def IsPrecoderKktOptimal [Fintype L] [Fintype K] [Fintype N] [Fintype Mbar] [Fintype G₂]
    [DecidableEq K] [DecidableEq N] (Pd : ℝ) (sectorUsers : L → Finset K)
    (Θ : L → G₂ → Matrix Mbar Mbar ℂ) (Qhat : K → G₂ → Matrix N (Mbar × Mbar) ℂ)
    (ι : K → ℝ) (τ : K → ℂ) (μ : ℝ) (pStar : K → N → ℂ) : Prop :=
  SatisfiesSumPowerConstraint Pd pStar ∧
    0 ≤ μ ∧
    μ * (Pd - ∑ k : K, ∑ n : N, Complex.normSq (pStar k n)) = 0 ∧
    ∀ k : K,
      (precoderQuadMatrix sectorUsers Θ Qhat τ + (μ : ℂ) • (1 : Matrix N N ℂ)) *ᵥ pStar k =
        star (precoderTotalLinearVec sectorUsers Θ Qhat ι τ k)

theorem isPrecoderKktOptimal_iff [Fintype L] [Fintype K] [Fintype N] [Fintype Mbar] [Fintype G₂]
    [DecidableEq K] [DecidableEq N] (Pd : ℝ) (sectorUsers : L → Finset K)
    (Θ : L → G₂ → Matrix Mbar Mbar ℂ) (Qhat : K → G₂ → Matrix N (Mbar × Mbar) ℂ)
    (ι : K → ℝ) (τ : K → ℂ) (μ : ℝ) (pStar : K → N → ℂ) :
    IsPrecoderKktOptimal Pd sectorUsers Θ Qhat ι τ μ pStar ↔
      SatisfiesSumPowerConstraint Pd pStar ∧
        0 ≤ μ ∧
        μ * (Pd - ∑ k : K, ∑ n : N, Complex.normSq (pStar k n)) = 0 ∧
        ∀ k : K,
          (precoderQuadMatrix sectorUsers Θ Qhat τ + (μ : ℂ) • (1 : Matrix N N ℂ)) *ᵥ pStar k =
            star (precoderTotalLinearVec sectorUsers Θ Qhat ι τ k) :=
  Iff.rfl

/-- For any positive Lagrange multiplier $\mu > 0$, the closed-form precoder
$\mathbf{p}_k^\star(\mu) = (\mathbf{A} + \mu \mathbf{I}_N)^{-1} \mathbf{b}_k^*$ satisfies the
stationarity equation; whenever $\mu$ satisfies the sum-power equation
$\sum_k \|\mathbf{p}_k^\star(\mu)\|_2^2 = P_\mathrm{d}$, it satisfies `IsPrecoderKktOptimal`. -/
theorem precoderClosedForm_isPrecoderKktOptimal [Fintype L] [Fintype K] [Fintype N]
    [Fintype Mbar] [Fintype G₂] [DecidableEq K] [DecidableEq N] {Pd μ : ℝ} (hμ : 0 < μ)
    (sectorUsers : L → Finset K) (Θ : L → G₂ → Matrix Mbar Mbar ℂ)
    (Qhat : K → G₂ → Matrix N (Mbar × Mbar) ℂ) (ι : K → ℝ) (τ : K → ℂ)
    (hpower : ∑ k : K, ∑ n : N, Complex.normSq
      (((precoderQuadMatrix sectorUsers Θ Qhat τ + (μ : ℂ) • (1 : Matrix N N ℂ))⁻¹ *ᵥ
        star (precoderTotalLinearVec sectorUsers Θ Qhat ι τ k)) n) = Pd) :
    IsPrecoderKktOptimal Pd sectorUsers Θ Qhat ι τ μ fun k ↦
      (precoderQuadMatrix sectorUsers Θ Qhat τ + (μ : ℂ) • (1 : Matrix N N ℂ))⁻¹ *ᵥ
        star (precoderTotalLinearVec sectorUsers Θ Qhat ι τ k) := by
  let M : Matrix N N ℂ := precoderQuadMatrix sectorUsers Θ Qhat τ + (μ : ℂ) • (1 : Matrix N N ℂ)
  have hM_pd : M.PosDef := by
    have hμI : ((μ : ℂ) • (1 : Matrix N N ℂ)).PosDef :=
      Matrix.PosDef.one.smul (Complex.pos_iff.mpr ⟨hμ, rfl⟩)
    rw [show M = (μ : ℂ) • (1 : Matrix N N ℂ) + precoderQuadMatrix sectorUsers Θ Qhat τ by
      dsimp [M]; exact add_comm _ _]
    exact hμI.add_posSemidef (precoderQuadMatrix_posSemidef sectorUsers Θ Qhat τ)
  let _ : Invertible M := hM_pd.isUnit.invertible
  refine ⟨(satisfiesSumPowerConstraint_iff _ _).mpr (le_of_eq hpower),
    hμ.le, by rw [hpower, sub_self, mul_zero], fun k ↦ ?_⟩
  rw [Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible, Matrix.one_mulVec]

private theorem isHermitian_re_dot_symm [Fintype N] {M : Matrix N N ℂ} (hM : M.IsHermitian)
    (x y : N → ℂ) : (star y ⬝ᵥ (M *ᵥ x)).re = (star x ⬝ᵥ (M *ᵥ y)).re := by
  have hstar : star (star x ⬝ᵥ (M *ᵥ y)) = star y ⬝ᵥ (M *ᵥ x) := by
    simp only [dotProduct, Matrix.mulVec, star_sum, star_mul', star_star, Pi.star_apply,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    have hij : star (M i j) = M j i := by
      simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hM.eq j) i
    rw [hij]
    ring
  rw [← hstar, Complex.star_def, Complex.conj_re]

private theorem re_dot_eq_re_star_dot_star [Fintype N] (b x : N → ℂ) :
    (b ⬝ᵥ x).re = (star x ⬝ᵥ star b).re := by
  have hstar : star (b ⬝ᵥ x) = star x ⬝ᵥ star b := by
    simp [dotProduct, star_sum, star_mul', mul_comm]
  rw [← hstar, Complex.star_def, Complex.conj_re]

private theorem star_dot_smul_one_mulVec [Fintype N] [DecidableEq N] (μ : ℝ) (x : N → ℂ) :
    (star x ⬝ᵥ (((μ : ℂ) • (1 : Matrix N N ℂ)) *ᵥ x)).re = μ * ∑ n : N, Complex.normSq (x n) := by
  rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
  congr 1
  rw [dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp [Complex.normSq_apply]

/-- Global optimality of KKT solutions for the convex precoder subproblem (Step S4): any `pStar`
satisfying `IsPrecoderKktOptimal` globally maximizes `multiSectorPrecoderObj` over all
power-feasible precoders `SatisfiesSumPowerConstraint Pd p`. -/
theorem multiSectorPrecoderObj_le_of_kkt [Fintype L] [Fintype K] [Fintype N] [Fintype Mbar]
    [Fintype G₂] [DecidableEq K] [DecidableEq N] {Pd μ : ℝ}
    (sectorUsers : L → Finset K) (Θ : L → G₂ → Matrix Mbar Mbar ℂ)
    (Qhat : K → G₂ → Matrix N (Mbar × Mbar) ℂ) (ι : K → ℝ) (τ : K → ℂ)
    {pStar : K → N → ℂ} (hkkt : IsPrecoderKktOptimal Pd sectorUsers Θ Qhat ι τ μ pStar)
    {p : K → N → ℂ} (hp : SatisfiesSumPowerConstraint Pd p) :
    multiSectorPrecoderObj sectorUsers Θ Qhat p ι τ ≤
      multiSectorPrecoderObj sectorUsers Θ Qhat pStar ι τ := by
  obtain ⟨_, hμ, hcomp, hstat⟩ := hkkt
  let A := precoderQuadMatrix sectorUsers Θ Qhat τ
  let M : Matrix N N ℂ := A + (μ : ℂ) • (1 : Matrix N N ℂ)
  have hM_herm : M.IsHermitian :=
    (precoderQuadMatrix_isHermitian sectorUsers Θ Qhat τ).add
      ((Matrix.isHermitian_one).smul (by simp : star (μ : ℂ) = (μ : ℂ)))
  have hM_psd : M.PosSemidef :=
    (precoderQuadMatrix_posSemidef sectorUsers Θ Qhat τ).add
      (Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr hμ))
  have hterm : ∀ k : K,
      2 * (precoderTotalLinearVec sectorUsers Θ Qhat ι τ k ⬝ᵥ p k).re -
        (star (p k) ⬝ᵥ (M *ᵥ p k)).re ≤
      2 * (precoderTotalLinearVec sectorUsers Θ Qhat ι τ k ⬝ᵥ pStar k).re -
        (star (pStar k) ⬝ᵥ (M *ᵥ pStar k)).re := by
    intro k
    have hdiff_nn : 0 ≤ (star (pStar k - p k) ⬝ᵥ (M *ᵥ (pStar k - p k))).re :=
      (Complex.nonneg_iff.mp (hM_psd.dotProduct_mulVec_nonneg (pStar k - p k))).1
    have hexp :
        (star (pStar k - p k) ⬝ᵥ (M *ᵥ (pStar k - p k))).re =
          (star (pStar k) ⬝ᵥ (M *ᵥ pStar k)).re - 2 * (star (p k) ⬝ᵥ (M *ᵥ pStar k)).re +
            (star (p k) ⬝ᵥ (M *ᵥ p k)).re := by
      rw [star_sub, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub,
        Complex.sub_re, Complex.sub_re, Complex.sub_re,
        isHermitian_re_dot_symm hM_herm (pStar k) (p k)]
      ring
    have hb1 : (star (p k) ⬝ᵥ (M *ᵥ pStar k)).re =
        (precoderTotalLinearVec sectorUsers Θ Qhat ι τ k ⬝ᵥ p k).re := by
      rw [hstat k, ← re_dot_eq_re_star_dot_star]
    have hb2 : (star (pStar k) ⬝ᵥ (M *ᵥ pStar k)).re =
        (precoderTotalLinearVec sectorUsers Θ Qhat ι τ k ⬝ᵥ pStar k).re := by
      rw [hstat k, ← re_dot_eq_re_star_dot_star]
    linarith [hdiff_nn, hexp, hb1, hb2]
  have hsum :
      ∑ k : K, (2 * (precoderTotalLinearVec sectorUsers Θ Qhat ι τ k ⬝ᵥ p k).re -
          (star (p k) ⬝ᵥ (M *ᵥ p k)).re) ≤
        ∑ k : K, (2 * (precoderTotalLinearVec sectorUsers Θ Qhat ι τ k ⬝ᵥ pStar k).re -
          (star (pStar k) ⬝ᵥ (M *ᵥ pStar k)).re) :=
    Finset.sum_le_sum fun k _ ↦ hterm k
  have hM_split : ∀ x : K → N → ℂ,
      ∑ k : K, (2 * (precoderTotalLinearVec sectorUsers Θ Qhat ι τ k ⬝ᵥ x k).re -
          (star (x k) ⬝ᵥ (M *ᵥ x k)).re) =
        multiSectorPrecoderObj sectorUsers Θ Qhat x ι τ -
          μ * ∑ k : K, ∑ n : N, Complex.normSq (x k n) := by
    intro x
    have hMx : ∀ k : K, (star (x k) ⬝ᵥ (M *ᵥ x k)).re =
        (star (x k) ⬝ᵥ (A *ᵥ x k)).re + μ * ∑ n : N, Complex.normSq (x k n) := by
      intro k
      dsimp only [M]
      rw [Matrix.add_mulVec, dotProduct_add, Complex.add_re, star_dot_smul_one_mulVec]
    simp_rw [hMx, sub_add_eq_sub_sub]
    dsimp only [A]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← multiSectorPrecoderObj_def]
  rw [hM_split p, hM_split pStar] at hsum
  have hp_pow : 0 ≤ μ * (Pd - ∑ k : K, ∑ n : N, Complex.normSq (p k n)) :=
    mul_nonneg hμ (sub_nonneg.mpr ((satisfiesSumPowerConstraint_iff Pd p).mp hp))
  linarith

/-- Any KKT-optimal precoder `pStar` globally maximizes `fpSurrogate` over all power-feasible
precoders `SatisfiesSumPowerConstraint Pd p`. -/
theorem fpSurrogate_le_of_precoderKkt [Fintype L] [Fintype K] [Fintype N] [Fintype Mbar]
    [Fintype G₂] [DecidableEq K] [DecidableEq N] {Pd μ : ℝ} (σ'sq : ℝ)
    (sectorUsers : L → Finset K) (Θ : L → G₂ → Matrix Mbar Mbar ℂ)
    (Qhat : K → G₂ → Matrix N (Mbar × Mbar) ℂ) (ι : K → ℝ) (τ : K → ℂ)
    {pStar : K → N → ℂ} (hkkt : IsPrecoderKktOptimal Pd sectorUsers Θ Qhat ι τ μ pStar)
    {p : K → N → ℂ} (hp : SatisfiesSumPowerConstraint Pd p) :
    fpSurrogate σ'sq sectorUsers Θ Qhat p ι τ ≤
      fpSurrogate σ'sq sectorUsers Θ Qhat pStar ι τ := by
  rw [fpSurrogate_eq_add_inv_log_mul_precoderObj, fpSurrogate_eq_add_inv_log_mul_precoderObj]
  have hlog2 : 0 ≤ (Real.log 2)⁻¹ := inv_nonneg.mpr (Real.log_pos (by norm_num)).le
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (multiSectorPrecoderObj_le_of_kkt sectorUsers Θ Qhat ι τ hkkt hp) hlog2)

end MultiSectorPrecoderSubproblem

section MultiSectorAlgorithmConvergence

variable {L K N Mbar G₂ : Type*}

/-- Monotonic ascent of the four-block iterative algorithm (Steps S1–S6): starting from
$(\mathbf{\Theta}, \mathbf{p})$, updating $(\iota^\star, \tau^\star)$ to the closed-form optimal
values at $(\mathbf{\Theta}, \mathbf{p})$ and then updating $\mathbf{p} \mapsto \mathbf{p}'$ and
$\mathbf{\Theta} \mapsto \mathbf{\Theta}'$ to non-decreasing subproblem iterates guarantees
monotonic ascent of `multiSectorSumRate`. -/
theorem fpAlgorithm_step_monotone [Fintype L] [Fintype K] [Fintype N] [Fintype Mbar]
    [Fintype G₂] [DecidableEq K] {σ'sq : ℝ} (hσ : 0 < σ'sq)
    (sectorUsers : L → Finset K) (userSector : K → L)
    (hpart : ∀ l k, k ∈ sectorUsers l → userSector k = l)
    (Qhat : K → G₂ → Matrix N (Mbar × Mbar) ℂ) (Θ Θ' : L → G₂ → Matrix Mbar Mbar ℂ)
    (p p' : K → N → ℂ)
    (hp_step :
      let ιStar : K → ℝ := fun k ↦ userSinr σ'sq Θ Qhat p (userSector k) k
      let τStar : K → ℂ := fun k ↦ optimalTau σ'sq Θ Qhat p ιStar (userSector k) k
      multiSectorPrecoderObj sectorUsers Θ Qhat p ιStar τStar ≤
        multiSectorPrecoderObj sectorUsers Θ Qhat p' ιStar τStar)
    (hΘ_step :
      let ιStar : K → ℝ := fun k ↦ userSinr σ'sq Θ Qhat p (userSector k) k
      let τStar : K → ℂ := fun k ↦ optimalTau σ'sq Θ Qhat p ιStar (userSector k) k
      multiSectorRisObj sectorUsers Θ Qhat p' ιStar τStar ≤
        multiSectorRisObj sectorUsers Θ' Qhat p' ιStar τStar) :
    multiSectorSumRate σ'sq sectorUsers Θ Qhat p ≤
      multiSectorSumRate σ'sq sectorUsers Θ' Qhat p' := by
  let ιStar : K → ℝ := fun k ↦ userSinr σ'sq Θ Qhat p (userSector k) k
  let τStar : K → ℂ := fun k ↦ optimalTau σ'sq Θ Qhat p ιStar (userSector k) k
  have hlog2 : 0 ≤ (Real.log 2)⁻¹ := inv_nonneg.mpr (Real.log_pos (by norm_num)).le
  have hstart : multiSectorSumRate σ'sq sectorUsers Θ Qhat p =
      fpSurrogate σ'sq sectorUsers Θ Qhat p ιStar τStar :=
    (fpSurrogate_at_optimal_eq_sumRate hσ sectorUsers userSector hpart Θ Qhat p).symm
  have hp_surr : fpSurrogate σ'sq sectorUsers Θ Qhat p ιStar τStar ≤
      fpSurrogate σ'sq sectorUsers Θ Qhat p' ιStar τStar := by
    rw [fpSurrogate_eq_add_inv_log_mul_precoderObj, fpSurrogate_eq_add_inv_log_mul_precoderObj]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hp_step hlog2)
  have hΘ_surr : fpSurrogate σ'sq sectorUsers Θ Qhat p' ιStar τStar ≤
      fpSurrogate σ'sq sectorUsers Θ' Qhat p' ιStar τStar := by
    rw [fpSurrogate_eq_add_inv_log_mul_risObj, fpSurrogate_eq_add_inv_log_mul_risObj]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hΘ_step hlog2)
  have hιStar : ∀ l, ∀ k ∈ sectorUsers l, -1 < ιStar k := by
    intro l k hk
    have hl := hpart l k hk
    have hγ := userSinr_nonneg hσ Θ Qhat p l k
    dsimp [ιStar]
    rw [hl]
    linarith
  have hend := fpSurrogate_le_sumRate hσ sectorUsers Θ' Qhat p' hιStar τStar
  linarith

/-- Surrogate monotonicity from any prior auxiliary variables `(ιPrev, τPrev)` through the full
four-block outer iteration `(ιPrev, τPrev) → (ιStar, τStar) → (p', Θ')`. -/
theorem fpAlgorithm_priorSurrogate_le_step [Fintype L] [Fintype K] [Fintype N] [Fintype Mbar]
    [Fintype G₂] [DecidableEq K] {σ'sq : ℝ} (hσ : 0 < σ'sq)
    (sectorUsers : L → Finset K) (userSector : K → L)
    (hpart : ∀ l k, k ∈ sectorUsers l → userSector k = l)
    (Qhat : K → G₂ → Matrix N (Mbar × Mbar) ℂ) (Θ Θ' : L → G₂ → Matrix Mbar Mbar ℂ)
    (p p' : K → N → ℂ)
    {ιPrev : K → ℝ} (hιPrev : ∀ l, ∀ k ∈ sectorUsers l, -1 < ιPrev k) (τPrev : K → ℂ)
    (hp_step :
      let ιStar : K → ℝ := fun k ↦ userSinr σ'sq Θ Qhat p (userSector k) k
      let τStar : K → ℂ := fun k ↦ optimalTau σ'sq Θ Qhat p ιStar (userSector k) k
      multiSectorPrecoderObj sectorUsers Θ Qhat p ιStar τStar ≤
        multiSectorPrecoderObj sectorUsers Θ Qhat p' ιStar τStar)
    (hΘ_step :
      let ιStar : K → ℝ := fun k ↦ userSinr σ'sq Θ Qhat p (userSector k) k
      let τStar : K → ℂ := fun k ↦ optimalTau σ'sq Θ Qhat p ιStar (userSector k) k
      multiSectorRisObj sectorUsers Θ Qhat p' ιStar τStar ≤
        multiSectorRisObj sectorUsers Θ' Qhat p' ιStar τStar) :
    let ιStar : K → ℝ := fun k ↦ userSinr σ'sq Θ Qhat p (userSector k) k
    let τStar : K → ℂ := fun k ↦ optimalTau σ'sq Θ Qhat p ιStar (userSector k) k
    fpSurrogate σ'sq sectorUsers Θ Qhat p ιPrev τPrev ≤
        fpSurrogate σ'sq sectorUsers Θ' Qhat p' ιStar τStar ∧
      fpSurrogate σ'sq sectorUsers Θ' Qhat p' ιStar τStar ≤
        multiSectorSumRate σ'sq sectorUsers Θ' Qhat p' := by
  intro ιStar τStar
  have hlog2 : 0 ≤ (Real.log 2)⁻¹ := inv_nonneg.mpr (Real.log_pos (by norm_num)).le
  have hprior : fpSurrogate σ'sq sectorUsers Θ Qhat p ιPrev τPrev ≤
      fpSurrogate σ'sq sectorUsers Θ Qhat p ιStar τStar :=
    fpSurrogate_le_optimal_iota_tau hσ sectorUsers userSector hpart Θ Qhat p hιPrev τPrev
  have hp_surr : fpSurrogate σ'sq sectorUsers Θ Qhat p ιStar τStar ≤
      fpSurrogate σ'sq sectorUsers Θ Qhat p' ιStar τStar := by
    rw [fpSurrogate_eq_add_inv_log_mul_precoderObj, fpSurrogate_eq_add_inv_log_mul_precoderObj]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hp_step hlog2)
  have hΘ_surr : fpSurrogate σ'sq sectorUsers Θ Qhat p' ιStar τStar ≤
      fpSurrogate σ'sq sectorUsers Θ' Qhat p' ιStar τStar := by
    rw [fpSurrogate_eq_add_inv_log_mul_risObj, fpSurrogate_eq_add_inv_log_mul_risObj]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hΘ_step hlog2)
  have hιStar : ∀ l, ∀ k ∈ sectorUsers l, -1 < ιStar k := by
    intro l k hk
    have hl := hpart l k hk
    have hγ := userSinr_nonneg hσ Θ Qhat p l k
    dsimp [ιStar]
    rw [hl]
    linarith
  have hend := fpSurrogate_le_sumRate hσ sectorUsers Θ' Qhat p' hιStar τStar
  exact ⟨le_trans hprior (le_trans hp_surr hΘ_surr), hend⟩

/-- Spectral-efficiency monotonicity of the four-block iterative algorithm (Steps S1–S6) when
$T_1 + T_2 \le T$ and $T > 0$. -/
theorem fpAlgorithm_spectralEfficiency_monotone [Fintype L] [Fintype K] [Fintype N] [Fintype Mbar]
    [Fintype G₂] [DecidableEq K] {T₁ T₂ T σ'sq : ℝ}
    (hT : 0 < T) (hT₁₂ : T₁ + T₂ ≤ T) (hσ : 0 < σ'sq) (sectorUsers : L → Finset K)
    (userSector : K → L) (hpart : ∀ l k, k ∈ sectorUsers l → userSector k = l)
    (Qhat : K → G₂ → Matrix N (Mbar × Mbar) ℂ) (Θ Θ' : L → G₂ → Matrix Mbar Mbar ℂ)
    (p p' : K → N → ℂ)
    (hp_step :
      let ιStar : K → ℝ := fun k ↦ userSinr σ'sq Θ Qhat p (userSector k) k
      let τStar : K → ℂ := fun k ↦ optimalTau σ'sq Θ Qhat p ιStar (userSector k) k
      multiSectorPrecoderObj sectorUsers Θ Qhat p ιStar τStar ≤
        multiSectorPrecoderObj sectorUsers Θ Qhat p' ιStar τStar)
    (hΘ_step :
      let ιStar : K → ℝ := fun k ↦ userSinr σ'sq Θ Qhat p (userSector k) k
      let τStar : K → ℂ := fun k ↦ optimalTau σ'sq Θ Qhat p ιStar (userSector k) k
      multiSectorRisObj sectorUsers Θ Qhat p' ιStar τStar ≤
        multiSectorRisObj sectorUsers Θ' Qhat p' ιStar τStar) :
    multiSectorSpectralEfficiency T₁ T₂ T σ'sq sectorUsers Θ Qhat p ≤
      multiSectorSpectralEfficiency T₁ T₂ T σ'sq sectorUsers Θ' Qhat p' := by
  have hpref : 0 ≤ spectralEfficiencyPrefactor T₁ T₂ T := by
    rw [spectralEfficiencyPrefactor_def]
    exact sub_nonneg.mpr ((div_le_one hT).mpr hT₁₂)
  have hrate := fpAlgorithm_step_monotone hσ sectorUsers userSector hpart Qhat Θ Θ' p p'
    hp_step hΘ_step
  rw [multiSectorSpectralEfficiency_def, multiSectorSpectralEfficiency_def]
  exact mul_le_mul_of_nonneg_left hrate hpref

/-- End-to-end KKT precoder + single-tile BD-RIS outer-step synthesis (Steps S1–S6): starting from
any feasible $(\mathbf{\Theta}, \mathbf{p})$, updating $(\iota^\star, \tau^\star)$ to closed-form
optimal values, choosing any KKT-optimal precoder $\mathbf{p}'$ (`IsPrecoderKktOptimal`), and
updating tile $i$ across all $L$ sectors to any Stiefel-unitary $\mathbf{\Theta}_{i,\mathrm{new}}$
non-decreasing `multiSectorSingleTileObjective` preserves feasibility (`IsMultiSectorUnitary Θ'`
and `SatisfiesSumPowerConstraint Pd p'`) and guarantees monotonic ascent of both sum rate and
spectral efficiency. -/
theorem fpAlgorithm_kkt_singleTile_step_monotone [Fintype L] [Fintype K] [Fintype N] [Fintype Mbar]
    [Fintype G₂] [DecidableEq L] [DecidableEq K] [DecidableEq N] [DecidableEq Mbar] [DecidableEq G₂]
    {σ'sq Pd μ : ℝ} (hσ : 0 < σ'sq) (sectorUsers : L → Finset K) (userSector : K → L)
    (hpart : ∀ l k, k ∈ sectorUsers l → userSector k = l)
    (Qhat : K → G₂ → Matrix N (Mbar × Mbar) ℂ) (Θ : L → G₂ → Matrix Mbar Mbar ℂ)
    (p p' : K → N → ℂ) (hΘ : IsMultiSectorUnitary Θ) (hp : SatisfiesSumPowerConstraint Pd p)
    (hkkt :
      let ιStar : K → ℝ := fun k ↦ userSinr σ'sq Θ Qhat p (userSector k) k
      let τStar : K → ℂ := fun k ↦ optimalTau σ'sq Θ Qhat p ιStar (userSector k) k
      IsPrecoderKktOptimal Pd sectorUsers Θ Qhat ιStar τStar μ p')
    (i : G₂) (Θ_i_new : L → Matrix Mbar Mbar ℂ)
    (hnew : ∑ l : L, (Θ_i_new l)ᴴ * Θ_i_new l = 1)
    (hsingle :
      let ιStar : K → ℝ := fun k ↦ userSinr σ'sq Θ Qhat p (userSector k) k
      let τStar : K → ℂ := fun k ↦ optimalTau σ'sq Θ Qhat p ιStar (userSector k) k
      multiSectorSingleTileObjective sectorUsers Θ Qhat p' ιStar τStar i
          (stackedTilePatternVec Θ i) ≤
        multiSectorSingleTileObjective sectorUsers Θ Qhat p' ιStar τStar i
          (stackedTilePatternVec (fun l j ↦ if j = i then Θ_i_new l else Θ l j) i)) :
    let Θ' : L → G₂ → Matrix Mbar Mbar ℂ := fun l j ↦ if j = i then Θ_i_new l else Θ l j
    IsMultiSectorUnitary Θ' ∧
      SatisfiesSumPowerConstraint Pd p' ∧
      multiSectorSumRate σ'sq sectorUsers Θ Qhat p ≤
        multiSectorSumRate σ'sq sectorUsers Θ' Qhat p' ∧
      ∀ {T₁ T₂ T : ℝ}, 0 < T → T₁ + T₂ ≤ T →
        multiSectorSpectralEfficiency T₁ T₂ T σ'sq sectorUsers Θ Qhat p ≤
          multiSectorSpectralEfficiency T₁ T₂ T σ'sq sectorUsers Θ' Qhat p' := by
  intro Θ'
  let ιStar : K → ℝ := fun k ↦ userSinr σ'sq Θ Qhat p (userSector k) k
  let τStar : K → ℂ := fun k ↦ optimalTau σ'sq Θ Qhat p ιStar (userSector k) k
  have hΘ' : IsMultiSectorUnitary Θ' := isMultiSectorUnitary_update hΘ i hnew
  have hp' : SatisfiesSumPowerConstraint Pd p' := hkkt.1
  have hp_step : multiSectorPrecoderObj sectorUsers Θ Qhat p ιStar τStar ≤
      multiSectorPrecoderObj sectorUsers Θ Qhat p' ιStar τStar :=
    multiSectorPrecoderObj_le_of_kkt sectorUsers Θ Qhat ιStar τStar hkkt hp
  have hΘ_step : multiSectorRisObj sectorUsers Θ Qhat p' ιStar τStar ≤
      multiSectorRisObj sectorUsers Θ' Qhat p' ιStar τStar :=
    (multiSectorSingleTileUpdate_monotone (σ'sq := σ'sq) sectorUsers Θ Qhat p' ιStar τStar i
      Θ_i_new hsingle).1
  have hrate := fpAlgorithm_step_monotone hσ sectorUsers userSector hpart Qhat Θ Θ' p p'
    hp_step hΘ_step
  refine ⟨hΘ', hp', hrate, fun {T₁ T₂ T} hT hT₁₂ ↦ ?_⟩
  exact fpAlgorithm_spectralEfficiency_monotone hT hT₁₂ hσ sectorUsers userSector hpart Qhat Θ Θ'
    p p' hp_step hΘ_step

/-- Concrete non-vacuity witness for `precoderClosedForm_isPrecoderKktOptimal` and
`fpAlgorithm_kkt_singleTile_step_monotone`: on a non-degenerate 2-sector, 2-user, 2-BS-antenna
BD-RIS system with strictly positive noise power, transmit power budget, and Lagrange multiplier
$\mu > 0$, the closed-form KKT precoder and single-tile update satisfy all feasibility and
optimality hypotheses and achieve strict sum-rate improvement. -/
theorem precoderClosedForm_and_fpAlgorithm_nonvacuity :
    ∃ (σ'sq Pd μ : ℝ) (sectorUsers : Fin 2 → Finset (Fin 2)) (userSector : Fin 2 → Fin 2)
      (Θ : Fin 2 → Fin 1 → Matrix (Fin 1) (Fin 1) ℂ)
      (Qhat : Fin 2 → Fin 1 → Matrix (Fin 2) (Fin 1 × Fin 1) ℂ)
      (p p' : Fin 2 → Fin 2 → ℂ) (Θ_new : Fin 2 → Matrix (Fin 1) (Fin 1) ℂ),
      0 < σ'sq ∧ 0 < Pd ∧ 0 < μ ∧
      (∀ l k, k ∈ sectorUsers l → userSector k = l) ∧
      (∀ l, (sectorUsers l).Nonempty) ∧
      IsMultiSectorUnitary Θ ∧
      SatisfiesSumPowerConstraint Pd p ∧
      (let ιStar : Fin 2 → ℝ := fun k ↦ userSinr σ'sq Θ Qhat p (userSector k) k
       let τStar : Fin 2 → ℂ := fun k ↦ optimalTau σ'sq Θ Qhat p ιStar (userSector k) k
       IsPrecoderKktOptimal Pd sectorUsers Θ Qhat ιStar τStar μ p' ∧
       ∑ l : Fin 2, (Θ_new l)ᴴ * Θ_new l = 1 ∧
       multiSectorSingleTileObjective sectorUsers Θ Qhat p' ιStar τStar 0
           (stackedTilePatternVec Θ 0) ≤
         multiSectorSingleTileObjective sectorUsers Θ Qhat p' ιStar τStar 0
           (stackedTilePatternVec (fun l j ↦ if j = 0 then Θ_new l else Θ l j) 0) ∧
       multiSectorSumRate σ'sq sectorUsers Θ Qhat p <
         multiSectorSumRate σ'sq sectorUsers
           (fun l j ↦ if j = 0 then Θ_new l else Θ l j) Qhat p') := by
  let σ'sq : ℝ := 1 / 100
  let Pd : ℝ := 1
  let μ : ℝ := 1
  let sectorUsers : Fin 2 → Finset (Fin 2) := fun l ↦ {l}
  let userSector : Fin 2 → Fin 2 := id
  let Θ : Fin 2 → Fin 1 → Matrix (Fin 1) (Fin 1) ℂ :=
    fun l _ ↦ if l = 0 then ((3 / 5 : ℝ) : ℂ) • 1 else ((4 / 5 : ℝ) : ℂ) • 1
  let Qhat : Fin 2 → Fin 1 → Matrix (Fin 2) (Fin 1 × Fin 1) ℂ :=
    fun k _ ↦ Matrix.of fun n _ ↦ if n = k then 1 else 0
  let p : Fin 2 → Fin 2 → ℂ := fun k n ↦ if n = k then ((1 / 10 : ℝ) : ℂ) else 0
  let ιStar : Fin 2 → ℝ := fun k ↦ userSinr σ'sq Θ Qhat p (userSector k) k
  let τStar : Fin 2 → ℂ := fun k ↦ optimalTau σ'sq Θ Qhat p ιStar (userSector k) k
  let A : Matrix (Fin 2) (Fin 2) ℂ := precoderQuadMatrix sectorUsers Θ Qhat τStar
  let p' : Fin 2 → Fin 2 → ℂ := fun k ↦
    (A + (μ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))⁻¹ *ᵥ
      star (precoderTotalLinearVec sectorUsers Θ Qhat ιStar τStar k)
  let Pd' : ℝ := ∑ k : Fin 2, ∑ n : Fin 2, Complex.normSq (p' k n)
  let Θ_new : Fin 2 → Matrix (Fin 1) (Fin 1) ℂ := fun l ↦ Θ l 0
  have hpart : ∀ l k, k ∈ sectorUsers l → userSector k = l := by
    intro l k hk
    simpa [sectorUsers, userSector] using hk
  have hne : ∀ l : Fin 2, (sectorUsers l).Nonempty := fun l ↦ ⟨l, Finset.mem_singleton_self l⟩
  have hΘ : IsMultiSectorUnitary Θ := by
    rw [isMultiSectorUnitary_iff]
    intro _
    ext a b
    fin_cases a; fin_cases b
    simp [Θ, Fin.sum_univ_two]
    norm_num
  have hnew : ∑ l : Fin 2, (Θ_new l)ᴴ * Θ_new l = 1 := by
    simpa [Θ_new] using (isMultiSectorUnitary_iff Θ).mp hΘ 0
  have heff_diag : ∀ l k n : Fin 2,
      userEffChannelVec Θ Qhat l k n =
        if n = k then (if l = 0 then ((3 / 5 : ℝ) : ℂ) else ((4 / 5 : ℝ) : ℂ)) else 0 := by
    intro l k n
    rw [userEffChannelVec_def]
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, userStackedChannel_apply,
      sectorThetaVec_apply, Fintype.sum_unique, Fin.default_eq_zero, Qhat, Θ]
    by_cases hnk : n = k <;> by_cases hl : l = 0 <;> simp [hnk, hl]
  have heff_ch : ∀ l k k' : Fin 2,
      effectiveUserChannel Θ Qhat l k (p k') =
        if k' = k then (if l = 0 then ((3 / 50 : ℝ) : ℂ) else ((2 / 25 : ℝ) : ℂ)) else 0 := by
    intro l k k'
    rw [effectiveUserChannel_eq_effVec_dot, dotProduct]
    simp_rw [heff_diag]
    by_cases hkk' : k' = k
    · subst hkk'
      fin_cases k' <;> fin_cases l <;>
        simp [p] <;> norm_num
    · fin_cases k <;> fin_cases k' <;> simp_all [p, Fin.sum_univ_two]
  have hι0 : ιStar 0 = 9 / 25 := by
    simp only [ιStar, userSector, id_eq, userSinr_def, userInterferencePlusNoise_def, σ'sq]
    have h00 : effectiveUserChannel Θ Qhat 0 0 (p 0) = ((3 / 50 : ℝ) : ℂ) := by
      simpa using heff_ch 0 0 0
    have h01 : effectiveUserChannel Θ Qhat 0 0 (p 1) = 0 := by
      simpa using heff_ch 0 0 1
    have herase : Finset.univ.erase (0 : Fin 2) = {1} := by decide
    rw [herase, Finset.sum_singleton, h00, h01]
    norm_num [Complex.normSq_ofReal]
  have hι1 : ιStar 1 = 16 / 25 := by
    simp only [ιStar, userSector, id_eq, userSinr_def, userInterferencePlusNoise_def, σ'sq]
    have h11 : effectiveUserChannel Θ Qhat 1 1 (p 1) = ((2 / 25 : ℝ) : ℂ) := by
      simpa using heff_ch 1 1 1
    have h10 : effectiveUserChannel Θ Qhat 1 1 (p 0) = 0 := by
      simpa using heff_ch 1 1 0
    have herase : Finset.univ.erase (1 : Fin 2) = {0} := by decide
    rw [herase, Finset.sum_singleton, h11, h10]
    norm_num [Complex.normSq_ofReal]
  have hD0 : userTotalSignalPlusNoise σ'sq Θ Qhat p 0 0 = 17 / 1250 := by
    rw [userTotalSignalPlusNoise_def, Fin.sum_univ_two, heff_ch 0 0 0, heff_ch 0 0 1]
    norm_num [σ'sq, Complex.normSq_ofReal]
  have hD1 : userTotalSignalPlusNoise σ'sq Θ Qhat p 1 1 = 41 / 2500 := by
    rw [userTotalSignalPlusNoise_def, Fin.sum_univ_two, heff_ch 1 1 0, heff_ch 1 1 1]
    norm_num [σ'sq, Complex.normSq_ofReal]
  have hτ0 : τStar 0 = ((Real.sqrt (34 / 25) * (75 / 17) : ℝ) : ℂ) := by
    dsimp [τStar, userSector]
    rw [optimalTau_def, hι0, hD0, heff_ch 0 0 0]
    norm_num
    ring
  have hτ1 : τStar 1 = ((Real.sqrt (41 / 25) * (200 / 41) : ℝ) : ℂ) := by
    dsimp [τStar, userSector]
    rw [optimalTau_def, hι1, hD1, heff_ch 1 1 1]
    norm_num
    ring
  have hnsq0 : Complex.normSq (τStar 0) = 450 / 17 := by
    rw [hτ0, Complex.normSq_ofReal, ← sq, mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hnsq1 : Complex.normSq (τStar 1) = 1600 / 41 := by
    rw [hτ1, Complex.normSq_ofReal, ← sq, mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hA_eq : A + (μ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.diagonal (fun n : Fin 2 ↦
        if n = 0 then ((179 / 17 : ℝ) : ℂ) else ((1065 / 41 : ℝ) : ℂ)) := by
    ext i j
    simp only [A, precoderQuadMatrix_def, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.one_apply, Matrix.diagonal_apply,
      μ]
    rw [Fin.sum_univ_two]
    simp only [sectorUsers, Finset.sum_singleton, heff_diag, hnsq0, hnsq1]
    fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have hAinv : (A + (μ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))⁻¹ =
      Matrix.diagonal (fun n : Fin 2 ↦
        if n = 0 then ((17 / 179 : ℝ) : ℂ) else ((41 / 1065 : ℝ) : ℂ)) := by
    apply Matrix.inv_eq_right_inv
    rw [hA_eq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hb0 : star (precoderTotalLinearVec sectorUsers Θ Qhat ιStar τStar 0) =
      fun n : Fin 2 ↦ if n = 0 then ((18 / 5 : ℝ) : ℂ) else 0 := by
    rw [precoderTotalLinearVec_eq_sector sectorUsers userSector hpart Θ Qhat ιStar τStar
      (by simp [sectorUsers, userSector])]
    ext n
    dsimp [userSector]
    rw [precoderLinearVec_def]
    simp only [Pi.smul_apply, smul_eq_mul, heff_diag, hι0, hτ0]
    by_cases hn : n = 0
    · subst hn
      simp only [ite_true, map_mul, Complex.star_def, Complex.conj_ofReal]
      have hsq : Real.sqrt (1 + 9 / 25) * Real.sqrt (34 / 25) = 34 / 25 := by
        rw [show (1 : ℝ) + 9 / 25 = 34 / 25 by norm_num, Real.mul_self_sqrt (by norm_num)]
      norm_cast
      nlinarith [hsq]
    · simp [hn]
  have hb1 : star (precoderTotalLinearVec sectorUsers Θ Qhat ιStar τStar 1) =
      fun n : Fin 2 ↦ if n = 1 then ((32 / 5 : ℝ) : ℂ) else 0 := by
    rw [precoderTotalLinearVec_eq_sector sectorUsers userSector hpart Θ Qhat ιStar τStar
      (by simp [sectorUsers, userSector])]
    ext n
    dsimp [userSector]
    rw [precoderLinearVec_def]
    simp only [Pi.smul_apply, smul_eq_mul, heff_diag, hι1, hτ1]
    by_cases hn : n = 1
    · subst hn
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [ite_true, h10, ite_false, map_mul, Complex.star_def, Complex.conj_ofReal]
      have hsq : Real.sqrt (1 + 16 / 25) * Real.sqrt (41 / 25) = 41 / 25 := by
        rw [show (1 : ℝ) + 16 / 25 = 41 / 25 by norm_num, Real.mul_self_sqrt (by norm_num)]
      norm_cast
      nlinarith [hsq]
    · simp [hn]
  have hp'0 : p' 0 = fun n : Fin 2 ↦ if n = 0 then ((306 / 895 : ℝ) : ℂ) else 0 := by
    ext n
    simp only [p', A, hb0, hAinv, Matrix.mulVec_diagonal]
    fin_cases n <;> simp; norm_num
  have hp'1 : p' 1 = fun n : Fin 2 ↦ if n = 1 then ((1312 / 5325 : ℝ) : ℂ) else 0 := by
    ext n
    simp only [p', A, hb1, hAinv, Matrix.mulVec_diagonal]
    fin_cases n <;> simp; norm_num
  have hPd'_pos : 0 < Pd' := by
    have h0 : 0 < Complex.normSq (p' 0 0) := by
      rw [hp'0]; simp
    have hnn : ∀ k n : Fin 2, 0 ≤ Complex.normSq (p' k n) := fun _ _ ↦ Complex.normSq_nonneg _
    dsimp [Pd']
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    linarith [hnn 0 1, hnn 1 0, hnn 1 1]
  have hp_pow : SatisfiesSumPowerConstraint Pd' p := by
    rw [satisfiesSumPowerConstraint_iff]
    have hp_val : ∑ k : Fin 2, ∑ n : Fin 2, Complex.normSq (p k n) = 1 / 50 := by
      simp [p, Fin.sum_univ_two]
      norm_num
    have hPd'_ge : (1 / 50 : ℝ) ≤ Pd' := by
      have h0 : (1 / 10 : ℝ) < Complex.normSq (p' 0 0) := by
        rw [hp'0]; simp; norm_num
      have hnn : ∀ k n : Fin 2, 0 ≤ Complex.normSq (p' k n) := fun _ _ ↦ Complex.normSq_nonneg _
      dsimp [Pd']
      rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      linarith [hnn 0 1, hnn 1 0, hnn 1 1]
    linarith
  have hkkt : IsPrecoderKktOptimal Pd' sectorUsers Θ Qhat ιStar τStar μ p' :=
    precoderClosedForm_isPrecoderKktOptimal (one_pos : 0 < μ) sectorUsers Θ Qhat ιStar τStar rfl
  have hΘ_eq : (fun l j ↦ if j = (0 : Fin 1) then Θ_new l else Θ l j) = Θ := by
    ext l j a b
    fin_cases j
    rfl
  have hsingle :
      multiSectorSingleTileObjective sectorUsers Θ Qhat p' ιStar τStar 0
          (stackedTilePatternVec Θ 0) ≤
        multiSectorSingleTileObjective sectorUsers Θ Qhat p' ιStar τStar 0
          (stackedTilePatternVec (fun l j ↦ if j = 0 then Θ_new l else Θ l j) 0) := by
    rw [hΘ_eq]
  have hrate_lt :
      multiSectorSumRate σ'sq sectorUsers Θ Qhat p <
        multiSectorSumRate σ'sq sectorUsers
          (fun l j ↦ if j = 0 then Θ_new l else Θ l j) Qhat p' := by
    rw [hΘ_eq]
    have heff' : ∀ l k k' : Fin 2,
        effectiveUserChannel Θ Qhat l k (p' k') =
          if k' = k then
            if l = 0 then
              if k' = 0 then
                ((3 / 5 : ℝ) : ℂ) * p' 0 0
              else ((3 / 5 : ℝ) : ℂ) * p' 1 1
            else if k' = 0 then ((4 / 5 : ℝ) : ℂ) * p' 0 0 else ((4 / 5 : ℝ) : ℂ) * p' 1 1
          else 0 := by
      intro l k k'
      rw [effectiveUserChannel_eq_effVec_dot, dotProduct, Fin.sum_univ_two]
      simp_rw [heff_diag]
      fin_cases l <;> fin_cases k <;> fin_cases k' <;> simp [hp'0, hp'1]
    have hsinr0' : ιStar 0 < userSinr σ'sq Θ Qhat p' 0 0 := by
      rw [hι0, userSinr_def, userInterferencePlusNoise_def]
      have h00 : effectiveUserChannel Θ Qhat 0 0 (p' 0) = ((3 / 5 : ℝ) : ℂ) * p' 0 0 := by
        simpa using heff' 0 0 0
      have h01 : effectiveUserChannel Θ Qhat 0 0 (p' 1) = 0 := by
        simpa using heff' 0 0 1
      have herase : Finset.univ.erase (0 : Fin 2) = {1} := by decide
      rw [herase, Finset.sum_singleton, h00, h01, hp'0]
      norm_num [σ'sq, Complex.normSq_ofReal]
    have hsinr1' : ιStar 1 < userSinr σ'sq Θ Qhat p' 1 1 := by
      rw [hι1, userSinr_def, userInterferencePlusNoise_def]
      have h11 : effectiveUserChannel Θ Qhat 1 1 (p' 1) = ((4 / 5 : ℝ) : ℂ) * p' 1 1 := by
        simpa using heff' 1 1 1
      have h10 : effectiveUserChannel Θ Qhat 1 1 (p' 0) = 0 := by
        simpa using heff' 1 1 0
      have herase : Finset.univ.erase (1 : Fin 2) = {0} := by decide
      rw [herase, Finset.sum_singleton, h11, h10, hp'1]
      norm_num [σ'sq, Complex.normSq_ofReal]
    rw [multiSectorSumRate_def, multiSectorSumRate_def, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [sectorUsers, Finset.sum_singleton]
    have hlog0 :
        Real.logb 2 (1 + userSinr σ'sq Θ Qhat p 0 0) <
          Real.logb 2 (1 + userSinr σ'sq Θ Qhat p' 0 0) := by
      have h1 : 0 < 1 + userSinr σ'sq Θ Qhat p 0 0 := by
        linarith [userSinr_nonneg (by norm_num : (0 : ℝ) < σ'sq) Θ Qhat p 0 0]
      exact Real.logb_lt_logb (by norm_num) h1 (by simpa [ιStar, userSector, id_eq] using hsinr0')
    have hlog1 :
        Real.logb 2 (1 + userSinr σ'sq Θ Qhat p 1 1) <
          Real.logb 2 (1 + userSinr σ'sq Θ Qhat p' 1 1) := by
      have h1 : 0 < 1 + userSinr σ'sq Θ Qhat p 1 1 := by
        linarith [userSinr_nonneg (by norm_num : (0 : ℝ) < σ'sq) Θ Qhat p 1 1]
      exact Real.logb_lt_logb (by norm_num) h1 (by simpa [ιStar, userSector, id_eq] using hsinr1')
    linarith
  exact ⟨σ'sq, Pd', μ, sectorUsers, userSector, Θ, Qhat, p, p', Θ_new,
    by norm_num [σ'sq], hPd'_pos, one_pos, hpart, hne, hΘ, hp_pow, hkkt, hnew, hsingle, hrate_lt⟩

end MultiSectorAlgorithmConvergence

end Papers.arxiv_2403_18087
