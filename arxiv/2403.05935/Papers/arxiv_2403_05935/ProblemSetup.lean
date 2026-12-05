module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruhui Jin, Qin Li, Anjali Nair, Samuel
   Stechmann, "Unique reconstruction for discretized inverse problems: a random sketching
   approach via subsampling", arXiv:2403.05935 (v1), https://arxiv.org/abs/2403.05935, DOI:
   https://doi.org/10.1088/1361-6420/adc14e. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianTracePowers
public import PaperLib.Analysis.Matrix.InducedColumnNorm
public import PaperLib.Probability.RandomMatrix.HollowMatrixDecoupling
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Problem Formulation, Continuous & Discrete Hessians, and Subsampling Setup

Formalizes Section 1, Section 2.1, and Appendix A of Jin, Li, Nair, and Stechmann
(`arXiv:2403.05935v1`):
- Continuous PDE-constrained optimization mismatch functional `continuousMismatchLoss`,
  second-order polarization limit
  `tendsto_continuousMismatchLoss_second_diff`, and Appendix A positive-definiteness together
  with the infinite-dimensional coercivity refinement and
  counterexample without uniform coercivity.
- Discrete finite-to-finite mismatch function `discreteMismatchLoss`,
  sensitivity matrix `discreteSensitivityMatrix` (`\Phi^N`), Gauss-Newton Hessian
  `discreteGaussNewtonHessian` (`\mathbf{H}^N = \Phi^N \Phi^{N\top}`), and rank deficiency when
  `r < N`.
- Subsampled Hessian `subsampledHessian` (`\mathbf{H}^N_s = S^N \mathbf{H}^N S^{N\top}`),
  off-diagonal Gram matrices
  `offDiagGramMatrix` (`\mathbf{M}^N`) and `subsampledOffDiagGram` (`\mathbf{M}^N_s`), and the
  spectral condition number formula.
-/

public section

open scoped InnerProductSpace Matrix ComplexOrder Matrix.Norms.L2Operator Topology
open Filter MeasureTheory

namespace Papers.arxiv_2403_05935

section ContinuousProblem

variable {HΩ HD : Type*} [NormedAddCommGroup HΩ] [InnerProductSpace ℝ HΩ]
  [NormedAddCommGroup HD] [InnerProductSpace ℝ HD]

/-- Continuous mismatch functional `\mathrm{Loss}[\sigma] = \frac{1}{2} \|\mathcal{M}[\sigma] -
\mathcal{M}[\sigma_*]\|^2` from Equation `(1)` with noise-free data
`d = \mathcal{M}[\sigma_*]`. -/
noncomputable def continuousMismatchLoss (M : HΩ → HD) (σ_star σ : HΩ) : ℝ :=
  (1 / 2 : ℝ) * ‖M σ - M σ_star‖ ^ 2

omit [NormedAddCommGroup HΩ] [InnerProductSpace ℝ HΩ] [InnerProductSpace ℝ HD] in
theorem continuousMismatchLoss_nonneg (M : HΩ → HD) (σ_star σ : HΩ) :
    0 ≤ continuousMismatchLoss M σ_star σ := by
  unfold continuousMismatchLoss
  positivity

omit [NormedAddCommGroup HΩ] [InnerProductSpace ℝ HΩ] [InnerProductSpace ℝ HD] in
@[simp]
theorem continuousMismatchLoss_self (M : HΩ → HD) (σ_star : HΩ) :
    continuousMismatchLoss M σ_star σ_star = 0 := by
  simp [continuousMismatchLoss]

/-- Bilinear Gauss-Newton / Fréchet Hessian `\mathcal{H}\mathrm{Loss}[\sigma_*](\tilde{\sigma}_1,
\tilde{\sigma}_2) = \langle D\mathcal{M}[\sigma_*](\tilde{\sigma}_1),
D\mathcal{M}[\sigma_*](\tilde{\sigma}_2)\rangle` at the ground-truth parameter `\sigma_*`. -/
noncomputable def continuousHessianBilinear (DM : HΩ →L[ℝ] HD) (v₁ v₂ : HΩ) : ℝ :=
  inner ℝ (DM v₁) (DM v₂)

/-- Polarization remainder bound for `f(v) = \frac{1}{2} \|M(\sigma_* + v) - M(\sigma_*)\|^2`
when `M` has Fréchet derivative `DM` at `\sigma_*`. -/
private lemma hasLittleO_continuousMismatchLoss_quad (M : HΩ → HD) (DM : HΩ →L[ℝ] HD)
    (σ_star : HΩ) (hM : HasFDerivAt M DM σ_star) :
    (fun v : HΩ ↦ continuousMismatchLoss M σ_star (σ_star + v) - (1 / 2 : ℝ) * ‖DM v‖ ^ 2) =o[𝓝 0]
      fun v : HΩ ↦ ‖v‖ ^ 2 := by
  have hshift : Tendsto (fun v : HΩ ↦ σ_star + v) (𝓝 0) (𝓝 σ_star) := by
    simpa using
      (tendsto_const_nhds.add tendsto_id : Tendsto (fun v : HΩ ↦ σ_star + v) (𝓝 0) (𝓝 (σ_star + 0)))
  have hrem : (fun v : HΩ ↦ M (σ_star + v) - M σ_star - DM v) =o[𝓝 0] fun v : HΩ ↦ v := by
    refine (hM.isLittleO.comp_tendsto hshift).congr'
      (Eventually.of_forall fun v ↦ by simp [sub_sub])
      (Eventually.of_forall fun v ↦ by simp)
  have hrem_norm : (fun v : HΩ ↦ ‖M (σ_star + v) - M σ_star - DM v‖) =o[𝓝 0] fun v : HΩ ↦ ‖v‖ :=
    hrem.norm_norm
  have hlin : (fun v : HΩ ↦ ‖DM v‖) =O[𝓝 0] fun v : HΩ ↦ ‖v‖ := by
    refine Asymptotics.IsBigO.of_bound ‖DM‖ (Eventually.of_forall fun v ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
      abs_of_nonneg (norm_nonneg _)]
    exact DM.le_opNorm v
  have hcross : (fun v : HΩ ↦ inner ℝ (DM v) (M (σ_star + v) - M σ_star - DM v)) =o[𝓝 0]
      fun v : HΩ ↦ ‖v‖ ^ 2 := by
    have hprod : (fun v : HΩ ↦ ‖DM v‖ * ‖M (σ_star + v) - M σ_star - DM v‖) =o[𝓝 0]
        fun v : HΩ ↦ ‖v‖ ^ 2 := by
      simpa [sq] using hlin.mul_isLittleO hrem_norm
    refine (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun v ↦ ?_)).trans_isLittleO hprod
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact abs_real_inner_le_norm _ _
  have hsq : (fun v : HΩ ↦ (1 / 2 : ℝ) * ‖M (σ_star + v) - M σ_star - DM v‖ ^ 2) =o[𝓝 0]
      fun v : HΩ ↦ ‖v‖ ^ 2 := by
    have hmul : (fun v : HΩ ↦ ‖M (σ_star + v) - M σ_star - DM v‖ ^ 2) =o[𝓝 0]
        fun v : HΩ ↦ ‖v‖ ^ 2 := by
      simpa [sq] using hrem_norm.mul hrem_norm
    have hconst : (fun v : HΩ ↦ (1 / 2 : ℝ) * ‖M (σ_star + v) - M σ_star - DM v‖ ^ 2) =O[𝓝 0]
        fun v : HΩ ↦ ‖M (σ_star + v) - M σ_star - DM v‖ ^ 2 := by
      refine Asymptotics.IsBigO.of_bound (1 / 2) (Eventually.of_forall fun v ↦ ?_)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity),
        abs_of_nonneg (sq_nonneg _)]
    exact hconst.trans_isLittleO hmul
  have hid :
      (fun v : HΩ ↦ continuousMismatchLoss M σ_star (σ_star + v) - (1 / 2 : ℝ) * ‖DM v‖ ^ 2) =
        fun v : HΩ ↦ inner ℝ (DM v) (M (σ_star + v) - M σ_star - DM v) +
          (1 / 2 : ℝ) * ‖M (σ_star + v) - M σ_star - DM v‖ ^ 2 := by
    ext v
    unfold continuousMismatchLoss
    set r : HD := M (σ_star + v) - M σ_star - DM v
    have hdecomp : M (σ_star + v) - M σ_star = DM v + r := by dsimp [r]; abel
    rw [hdecomp, norm_add_sq_real]
    ring
  rw [hid]
  exact hcross.add hsq

/-- Second-order finite-difference limit defining
`\mathcal{H}\mathrm{Loss}[\sigma_*](\tilde{\sigma}_1, \tilde{\sigma}_2)` in Section 1.1:
`\lim_{\delta \to 0} (\mathrm{Loss}[\sigma_* + \delta \tilde{\sigma}_1 + \delta \tilde{\sigma}_2]
+ \mathrm{Loss}[\sigma_*] - \mathrm{Loss}[\sigma_* + \delta \tilde{\sigma}_1]
- \mathrm{Loss}[\sigma_* + \delta \tilde{\sigma}_2]) / \delta^2
= \langle D\mathcal{M}[\sigma_*](\tilde{\sigma}_1),
D\mathcal{M}[\sigma_*](\tilde{\sigma}_2)\rangle`. -/
theorem tendsto_continuousMismatchLoss_second_diff (M : HΩ → HD) (DM : HΩ →L[ℝ] HD)
    (σ_star v₁ v₂ : HΩ) (hM : HasFDerivAt M DM σ_star) :
    Tendsto (fun δ : ℝ ↦
      (continuousMismatchLoss M σ_star (σ_star + δ • v₁ + δ • v₂) +
        continuousMismatchLoss M σ_star σ_star -
        continuousMismatchLoss M σ_star (σ_star + δ • v₁) -
        continuousMismatchLoss M σ_star (σ_star + δ • v₂)) / δ ^ 2)
      (𝓝[≠] 0) (𝓝 (continuousHessianBilinear DM v₁ v₂)) := by
  have hlo := hasLittleO_continuousMismatchLoss_quad M DM σ_star hM
  have hdir : ∀ u : HΩ,
      Tendsto (fun δ : ℝ ↦
        (continuousMismatchLoss M σ_star (σ_star + δ • u) -
          (1 / 2 : ℝ) * ‖DM (δ • u)‖ ^ 2) / δ ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    intro u
    have hcont : ContinuousAt (fun δ : ℝ ↦ δ • u) 0 :=
      (continuous_id.smul continuous_const).continuousAt
    have hcomp := hlo.comp_tendsto
      (tendsto_nhdsWithin_of_tendsto_nhds (by simpa using hcont.tendsto) :
        Tendsto (fun δ : ℝ ↦ δ • u) (𝓝[≠] 0) (𝓝 0))
    have hbig : (fun δ : ℝ ↦ ‖δ • u‖ ^ 2) =O[𝓝[≠] 0] fun δ : ℝ ↦ δ ^ 2 := by
      refine Asymptotics.IsBigO.of_bound (‖u‖ ^ 2) (Eventually.of_forall fun δ ↦ ?_)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
        abs_of_nonneg (sq_nonneg _), norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_comm]
    exact (hcomp.trans_isBigO hbig).tendsto_div_nhds_zero
  have hcomb := ((hdir (v₁ + v₂)).sub (hdir v₁)).sub (hdir v₂)
  have hcomb' := hcomb.add (tendsto_const_nhds (x := continuousHessianBilinear DM v₁ v₂))
  simp only [sub_self, zero_add] at hcomb'
  refine hcomb'.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ (hδ : δ ≠ 0)
  have hδ2 : δ ^ 2 ≠ 0 := pow_ne_zero 2 hδ
  have hvec : σ_star + δ • v₁ + δ • v₂ = σ_star + δ • (v₁ + v₂) := by
    rw [smul_add, add_assoc]
  have hpol :
      ((1 / 2 : ℝ) * ‖DM (δ • (v₁ + v₂))‖ ^ 2 - (1 / 2 : ℝ) * ‖DM (δ • v₁)‖ ^ 2 -
        (1 / 2 : ℝ) * ‖DM (δ • v₂)‖ ^ 2) / δ ^ 2 = continuousHessianBilinear DM v₁ v₂ := by
    rw [map_smul, map_smul, map_smul, map_add, norm_smul, norm_smul, norm_smul,
      Real.norm_eq_abs, mul_pow, mul_pow, mul_pow, sq_abs, norm_add_sq_real]
    unfold continuousHessianBilinear
    field_simp [hδ2]
    ring
  rw [continuousMismatchLoss_self, add_zero, hvec]
  calc ((continuousMismatchLoss M σ_star (σ_star + δ • (v₁ + v₂)) -
            (1 / 2 : ℝ) * ‖DM (δ • (v₁ + v₂))‖ ^ 2) / δ ^ 2 -
          (continuousMismatchLoss M σ_star (σ_star + δ • v₁) -
            (1 / 2 : ℝ) * ‖DM (δ • v₁)‖ ^ 2) / δ ^ 2 -
          (continuousMismatchLoss M σ_star (σ_star + δ • v₂) -
            (1 / 2 : ℝ) * ‖DM (δ • v₂)‖ ^ 2) / δ ^ 2) +
        continuousHessianBilinear DM v₁ v₂
      = ((continuousMismatchLoss M σ_star (σ_star + δ • (v₁ + v₂)) -
            (1 / 2 : ℝ) * ‖DM (δ • (v₁ + v₂))‖ ^ 2) / δ ^ 2 -
          (continuousMismatchLoss M σ_star (σ_star + δ • v₁) -
            (1 / 2 : ℝ) * ‖DM (δ • v₁)‖ ^ 2) / δ ^ 2 -
          (continuousMismatchLoss M σ_star (σ_star + δ • v₂) -
            (1 / 2 : ℝ) * ‖DM (δ • v₂)‖ ^ 2) / δ ^ 2) +
        ((1 / 2 : ℝ) * ‖DM (δ • (v₁ + v₂))‖ ^ 2 - (1 / 2 : ℝ) * ‖DM (δ • v₁)‖ ^ 2 -
          (1 / 2 : ℝ) * ‖DM (δ • v₂)‖ ^ 2) / δ ^ 2 := by rw [hpol]
    _ = (continuousMismatchLoss M σ_star (σ_star + δ • (v₁ + v₂)) -
          continuousMismatchLoss M σ_star (σ_star + δ • v₁) -
          continuousMismatchLoss M σ_star (σ_star + δ • v₂)) / δ ^ 2 := by ring

/-- **Appendix A Proposition (`\label{hess positivity}`, Part 1 — positivity at `\sigma_*`)**:
on `L^2(\Omega) \to L^2(\mathcal{D})`, if the sensitivity operator `DM` is injective (equivalently,
its adjoint / Fréchet sensitivity family separates nonzero perturbations `\tilde{\sigma} \neq 0`),
then `\mathcal{H}\mathrm{Loss}[\sigma_*](\tilde{\sigma}, \tilde{\sigma}) > 0` for all
`\tilde{\sigma} \neq 0` (Equation `(3)`). -/
theorem continuousHessianBilinear_pos_of_injective
    {Ω D : Type*} [MeasurableSpace Ω] [MeasurableSpace D]
    {μΩ : Measure Ω} {μD : Measure D}
    (DM : MeasureTheory.Lp ℝ 2 μΩ →L[ℝ] MeasureTheory.Lp ℝ 2 μD)
    (hinj : Function.Injective DM)
    {v : MeasureTheory.Lp ℝ 2 μΩ} (hv : v ≠ 0) :
    0 < continuousHessianBilinear DM v v := by
  unfold continuousHessianBilinear
  rw [real_inner_self_eq_norm_sq]
  have hDMv : DM v ≠ 0 := fun h ↦ hv (hinj (h.trans (map_zero DM).symm))
  exact sq_pos_of_pos (norm_pos_iff.mpr hDMv)

/-- **Appendix A Proposition (`\label{hess positivity}`, Part 2 — neighborhood positivity under
uniform coercivity)**: if `\mathcal{H}\mathrm{Loss}[\sigma_*]` is uniformly coercive
(`c \|\tilde{\sigma}\|^2 \le \mathcal{H}\mathrm{Loss}[\sigma_*](\tilde{\sigma}, \tilde{\sigma})`)
and `\sigma \mapsto \mathcal{H}\mathrm{Loss}[\sigma]` is continuous at `\sigma_*` in bilinear
operator norm, then `\mathcal{H}\mathrm{Loss}[\sigma]` remains strictly positive definite on a
neighborhood of `\sigma_*`. -/
theorem continuousHessian_posDef_nhds_of_coercive
    (H : HΩ → HΩ →L[ℝ] HΩ →L[ℝ] ℝ) (σ_star : HΩ)
    (hcont : ContinuousAt H σ_star)
    {c : ℝ} (hc : 0 < c)
    (hcoerc : ∀ v : HΩ, c * ‖v‖ ^ 2 ≤ H σ_star v v) :
    ∃ ρ > 0, ∀ σ : HΩ, ‖σ - σ_star‖ < ρ → ∀ v : HΩ, v ≠ 0 → 0 < H σ v v := by
  obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.continuousAt_iff.mp hcont (c / 2) (half_pos hc)
  refine ⟨ρ, hρ_pos, fun σ hσ v hv ↦ ?_⟩
  have hdist : ‖H σ - H σ_star‖ < c / 2 := by
    simpa [dist_eq_norm] using hρ (by simpa [dist_eq_norm] using hσ)
  have hdiff : |(H σ - H σ_star) v v| ≤ ‖H σ - H σ_star‖ * ‖v‖ * ‖v‖ := by
    calc |(H σ - H σ_star) v v|
        = ‖(H σ - H σ_star) v v‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖(H σ - H σ_star) v‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖H σ - H σ_star‖ * ‖v‖) * ‖v‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
  have hlower : -(‖H σ - H σ_star‖ * ‖v‖ ^ 2) ≤ H σ v v - H σ_star v v := by
    have h1 : -|(H σ - H σ_star) v v| ≤ (H σ - H σ_star) v v := neg_abs_le _
    have h2 : (H σ - H σ_star) v v = H σ v v - H σ_star v v := rfl
    rw [h2] at h1 hdiff
    nlinarith [sq_nonneg ‖v‖]
  have hv_sq : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  have hstrict : ‖H σ - H σ_star‖ * ‖v‖ ^ 2 < (c / 2) * ‖v‖ ^ 2 :=
    mul_lt_mul_of_pos_right hdist hv_sq
  have hhalf_lt : (c / 2) * ‖v‖ ^ 2 < H σ v v := by
    linarith [hcoerc v, hlower, hstrict]
  exact lt_trans (mul_pos (half_pos hc) hv_sq) hhalf_lt

/-- **Appendix A Proposition (`\label{hess positivity}`, dense-span sensitivity family)**:
if the Fréchet sensitivity family `\{S_i\}_{i \in \iota}` has dense linear span in `H_\Omega` and
`D\mathcal{M}[\sigma_*](v) = 0` implies `\langle S_i, v \rangle = 0` for all `i \in \iota`, then
`\mathcal{H}\mathrm{Loss}[\sigma_*](v, v) > 0` for every nonzero `v \neq 0`. -/
theorem continuousHessianBilinear_pos_of_dense_span {ι : Type*}
    (DM : HΩ →L[ℝ] HD) (S : ι → HΩ)
    (hdense : (Submodule.span ℝ (Set.range S)).topologicalClosure = ⊤)
    (hsep : ∀ v : HΩ, DM v = 0 → ∀ i : ι, inner ℝ (S i) v = 0)
    {v : HΩ} (hv : v ≠ 0) :
    0 < continuousHessianBilinear DM v v := by
  unfold continuousHessianBilinear
  rw [real_inner_self_eq_norm_sq]
  have hDMv : DM v ≠ 0 := by
    intro h0
    have horth : ∀ i : ι, inner ℝ (S i) v = 0 := hsep v h0
    let K : Submodule ℝ HΩ := (innerSL ℝ v).ker
    have hker_le : Submodule.span ℝ (Set.range S) ≤ K := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      change inner ℝ v (S i) = 0
      rw [real_inner_comm]
      exact horth i
    have hK_closed : IsClosed (K : Set HΩ) := (innerSL ℝ v).isClosed_ker
    have htop_le : (⊤ : Submodule ℝ HΩ) ≤ K := by
      rw [← hdense]
      exact (Submodule.span ℝ (Set.range S)).topologicalClosure_minimal hker_le hK_closed
    have hv_ker : inner ℝ v v = 0 := htop_le Submodule.mem_top
    rw [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at hv_ker
    exact hv hv_ker
  exact sq_pos_of_pos (norm_pos_iff.mpr hDMv)

end ContinuousProblem

section AppendixCounterexample

private lemma half_pow_norm_rpow_le_one (n : ℕ) :
    ‖(1 / 2 : ℝ) ^ (n + 1)‖ ^ (2 : ENNReal).toReal ≤ 1 := by
  have h2 : (2 : ENNReal).toReal = (2 : ℝ) := by norm_num
  rw [h2, Real.norm_of_nonneg (by positivity)]
  exact Real.rpow_le_one (by positivity) (pow_le_one₀ (by positivity) (by norm_num))
    (by norm_num)

/-- Auxiliary diagonal contraction `(D v)_n = 2^{-(n+1)} v_n` on `\ell^2(\mathbb{N})`. -/
private noncomputable def halfShiftDiagOp :
    lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun v ↦
        ⟨fun n ↦ (1 / 2 : ℝ) ^ (n + 1) * v n, by
          have hp : 0 < (2 : ENNReal).toReal := by norm_num
          have hv2 : Summable fun n : ℕ ↦ ‖v n‖ ^ (2 : ENNReal).toReal := (lp.memℓp v).summable hp
          change Memℓp (fun n ↦ (1 / 2 : ℝ) ^ (n + 1) * v n) 2
          rw [memℓp_gen_iff hp]
          refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hv2
          rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
          exact mul_le_of_le_one_left (Real.rpow_nonneg (norm_nonneg _) _)
            (half_pow_norm_rpow_le_one n)⟩
      map_add' := fun u v ↦ by ext n; exact mul_add _ _ _
      map_smul' := fun c v ↦ by ext n; exact mul_left_comm _ _ _ }
    1
    (fun v ↦ by
      have hp : 0 < (2 : ENNReal).toReal := by norm_num
      rw [one_mul, lp.norm_eq_tsum_rpow hp, lp.norm_eq_tsum_rpow hp]
      refine Real.rpow_le_rpow (tsum_nonneg fun _ ↦ by positivity) ?_ (by positivity)
      have hv2 : Summable fun n : ℕ ↦ ‖v n‖ ^ (2 : ENNReal).toReal := (lp.memℓp v).summable hp
      have hw2 :
          Summable fun n : ℕ ↦ ‖(1 / 2 : ℝ) ^ (n + 1) * v n‖ ^ (2 : ENNReal).toReal := by
        refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hv2
        rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
        exact mul_le_of_le_one_left (Real.rpow_nonneg (norm_nonneg _) _)
          (half_pow_norm_rpow_le_one n)
      refine hw2.tsum_le_tsum (fun n ↦ ?_) hv2
      change ‖(1 / 2 : ℝ) ^ (n + 1) * v n‖ ^ (2 : ENNReal).toReal ≤ ‖v n‖ ^ (2 : ENNReal).toReal
      rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
      exact mul_le_of_le_one_left (Real.rpow_nonneg (norm_nonneg _) _)
        (half_pow_norm_rpow_le_one n))

/-- Counterexample showing why uniform coercivity is necessary in Appendix A Proposition
`\label{hess positivity}` on infinite-dimensional `L^2` (`\ell^2(\mathbb{N})`): the diagonal
operator `H(\sigma)(u, v) = \sum_{n=0}^\infty (2^{-(n+1)} - \|\sigma\|) u_n v_n` is continuous
in bilinear operator norm at `\sigma_* = 0` and satisfies `H(0)(v, v) > 0` for all `v \neq 0`,
yet in every ball `\|\sigma - 0\| < \rho` there exist `\sigma` and `v \neq 0` with
`H(\sigma)(v, v) < 0`. -/
theorem appendix_A_counterexample_without_coercivity :
    ∃ (H : lp (fun _ : ℕ ↦ ℝ) 2 → lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] ℝ),
      ContinuousAt H 0 ∧
      (∀ v : lp (fun _ : ℕ ↦ ℝ) 2, v ≠ 0 → 0 < H 0 v v) ∧
      (∀ ρ > 0, ∃ σ : lp (fun _ : ℕ ↦ ℝ) 2, ‖σ - 0‖ < ρ ∧
        ∃ v : lp (fun _ : ℕ ↦ ℝ) 2, v ≠ 0 ∧ H σ v v < 0) := by
  let B₀ : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] ℝ :=
    (innerSL ℝ).comp halfShiftDiagOp
  let I₂ : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] ℝ :=
    innerSL ℝ
  let H : lp (fun _ : ℕ ↦ ℝ) 2 → lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] ℝ :=
    fun σ ↦ B₀ - ‖σ‖ • I₂
  refine ⟨H, ?_, ?_, ?_⟩
  · have hcont : Continuous H :=
      continuous_const.sub (continuous_norm.smul continuous_const)
    exact hcont.continuousAt
  · intro v hv
    let a : ℕ → ℝ := fun k ↦ v k
    have happ : ∀ k : ℕ, (halfShiftDiagOp v) k = (1 / 2 : ℝ) ^ (k + 1) * a k := fun _ ↦ rfl
    have hinner_eq : ∀ k : ℕ,
        inner ℝ ((halfShiftDiagOp v) k) (v k) = (1 / 2 : ℝ) ^ (k + 1) * a k ^ 2 := fun k ↦ by
      rw [happ k]
      change a k * ((1 / 2 : ℝ) ^ (k + 1) * a k) = (1 / 2 : ℝ) ^ (k + 1) * a k ^ 2
      ring
    have hval : H 0 v v = ∑' k : ℕ, inner ℝ ((halfShiftDiagOp v) k) (v k) := by
      simp only [H, B₀, I₂, ContinuousLinearMap.comp_apply, innerSL_apply_apply, norm_zero,
        zero_smul, sub_zero, lp.inner_eq_tsum]
    have hsum : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1) * a k ^ 2) :=
      (lp.summable_inner (halfShiftDiagOp v) v).congr hinner_eq
    rw [hval, tsum_congr hinner_eq]
    have hterm_nn : ∀ k : ℕ, 0 ≤ (1 / 2 : ℝ) ^ (k + 1) * a k ^ 2 := fun _ ↦ by positivity
    have hv_ne : ∃ k : ℕ, a k ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hv (lp.ext (funext hall))
    obtain ⟨n, hn⟩ := hv_ne
    have hpos_n : 0 < (1 / 2 : ℝ) ^ (n + 1) * a n ^ 2 := by positivity
    exact hsum.tsum_pos hterm_nn n hpos_n
  · intro ρ hρ
    obtain ⟨n, hn⟩ :=
      exists_pow_lt_of_lt_one (div_pos (lt_min hρ zero_lt_one) (by norm_num : (0 : ℝ) < 2))
        (by norm_num : (1 / 2 : ℝ) < 1)
    let δ : ℝ := (3 / 4 : ℝ) * min ρ 1
    have hδ_pos : 0 < δ := mul_pos (by norm_num) (lt_min hρ zero_lt_one)
    have hδ_lt_ρ : δ < ρ := by
      calc δ = (3 / 4 : ℝ) * min ρ 1 := rfl
        _ ≤ (3 / 4 : ℝ) * ρ := mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
        _ < ρ := by linarith
    let e₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 δ
    let eₙ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 (n + 1) 1
    have he₀_norm : ‖e₀‖ = δ := by
      rw [lp.norm_single (by norm_num), Real.norm_of_nonneg hδ_pos.le]
    have heₙ_norm : ‖eₙ‖ = 1 := by
      rw [lp.norm_single (by norm_num), norm_one]
    have heₙ_ne : eₙ ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at heₙ_norm
      norm_num at heₙ_norm
    refine ⟨e₀, by simpa [he₀_norm] using hδ_lt_ρ, eₙ, heₙ_ne, ?_⟩
    have hDe : halfShiftDiagOp eₙ = (1 / 2 : ℝ) ^ (n + 2) • eₙ := by
      ext k
      simp only [halfShiftDiagOp, eₙ, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
        AddHom.coe_mk, lp.single_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
      by_cases hk : k = n + 1
      · subst hk; simp [pow_succ']
      · simp [hk]
    have hval : H e₀ eₙ eₙ = ((1 / 2 : ℝ) ^ (n + 2) - δ) * ‖eₙ‖ ^ 2 := by
      simp only [H, B₀, I₂, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
        innerSL_apply_apply, smul_eq_mul, hDe, inner_smul_left, starRingEnd_apply,
        star_trivial, real_inner_self_eq_norm_sq, he₀_norm]
      rw [innerSL_apply_apply, real_inner_self_eq_norm_sq]
      ring
    rw [hval, heₙ_norm, one_pow, mul_one, sub_neg]
    calc (1 / 2 : ℝ) ^ (n + 2) = (1 / 2 : ℝ) ^ n * (1 / 4 : ℝ) := by ring
      _ < (min ρ 1 / 2) * (1 / 4 : ℝ) := mul_lt_mul_of_pos_right hn (by norm_num)
      _ = (1 / 8 : ℝ) * min ρ 1 := by ring
      _ < (3 / 4 : ℝ) * min ρ 1 := mul_lt_mul_of_pos_right (by norm_num) (lt_min hρ zero_lt_one)

end AppendixCounterexample

section DiscreteProblem

/-- Discrete finite-to-finite mismatch function
`\mathrm{loss}(\boldsymbol{\sigma}) = \sum_{j=1}^r \frac{1}{2}
(\langle \mathcal{M}(\boldsymbol{\sigma}), \psi_j \rangle -
\langle \mathcal{M}(\boldsymbol{\sigma}_*), \psi_j \rangle)^2`
from Equation `(2)`. -/
noncomputable def discreteMismatchLoss {N r : ℕ} {HD : Type*}
    [NormedAddCommGroup HD] [InnerProductSpace ℝ HD]
    (M : EuclideanSpace ℝ (Fin N) → HD) (ψ : Fin r → HD)
    (σ_star σ : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ∑ j : Fin r, (1 / 2 : ℝ) * (inner ℝ (M σ) (ψ j) - inner ℝ (M σ_star) (ψ j)) ^ 2

theorem discreteMismatchLoss_nonneg {N r : ℕ} {HD : Type*}
    [NormedAddCommGroup HD] [InnerProductSpace ℝ HD]
    (M : EuclideanSpace ℝ (Fin N) → HD) (ψ : Fin r → HD)
    (σ_star σ : EuclideanSpace ℝ (Fin N)) :
    0 ≤ discreteMismatchLoss M ψ σ_star σ := by
  unfold discreteMismatchLoss
  exact Finset.sum_nonneg fun j _ ↦ by positivity

@[simp]
theorem discreteMismatchLoss_self {N r : ℕ} {HD : Type*}
    [NormedAddCommGroup HD] [InnerProductSpace ℝ HD]
    (M : EuclideanSpace ℝ (Fin N) → HD) (ψ : Fin r → HD)
    (σ_star : EuclideanSpace ℝ (Fin N)) :
    discreteMismatchLoss M ψ σ_star σ_star = 0 := by
  simp [discreteMismatchLoss]

/-- Sensitivity Jacobian matrix `\Phi^N \in \mathbb{R}^{N \times r}` with entries
`\Phi^N_{i, j} = \langle \partial_i \mathcal{M}(\boldsymbol{\sigma}_*), \psi_j \rangle`
from Equation `(9)`. -/
noncomputable def discreteSensitivityMatrix {N r : ℕ} {HD : Type*}
    [NormedAddCommGroup HD] [InnerProductSpace ℝ HD]
    (M : EuclideanSpace ℝ (Fin N) → HD) (ψ : Fin r → HD)
    (σ_star : EuclideanSpace ℝ (Fin N)) : Matrix (Fin N) (Fin r) ℝ :=
  fun i j ↦ inner ℝ (fderiv ℝ M σ_star (WithLp.toLp 2 (Pi.single i (1 : ℝ)))) (ψ j)

/-- Discrete Gauss-Newton Hessian matrix `\mathbf{H}^N = \Phi^N \Phi^{N\top} \in
\mathbb{R}^{N \times N}` from Equation `(9)`. -/
noncomputable def discreteGaussNewtonHessian {N r : ℕ} (Φ : Matrix (Fin N) (Fin r) ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Φ * Φᵀ

theorem discreteGaussNewtonHessian_apply {N r : ℕ} (Φ : Matrix (Fin N) (Fin r) ℝ)
    (i₁ i₂ : Fin N) :
    discreteGaussNewtonHessian Φ i₁ i₂ = ∑ j : Fin r, Φ i₁ j * Φ i₂ j := by
  simp [discreteGaussNewtonHessian, Matrix.mul_apply]

/-- **Equation `(8)`**: for `C^2` forward map `\mathcal{M}`,
the second partial derivative `\partial_{i_1} \partial_{i_2} \mathrm{loss}(\boldsymbol{\sigma}_*)`
at the zero-residual ground truth `\boldsymbol{\sigma}_*` equals the `(i_1, i_2)` entry of the
Gauss-Newton Hessian `\mathbf{H}^N = \Phi^N \Phi^{N\top}`. -/
theorem discreteMismatchLoss_second_partial_eq_gaussNewtonHessian {N r : ℕ} {HD : Type*}
    [NormedAddCommGroup HD] [InnerProductSpace ℝ HD]
    {M : EuclideanSpace ℝ (Fin N) → HD} (hM : ContDiff ℝ 2 M)
    (ψ : Fin r → HD) (σ_star : EuclideanSpace ℝ (Fin N)) (i₁ i₂ : Fin N) :
    fderiv ℝ (fun σ ↦ fderiv ℝ (discreteMismatchLoss M ψ σ_star) σ
      (WithLp.toLp 2 (Pi.single i₂ (1 : ℝ)))) σ_star (WithLp.toLp 2 (Pi.single i₁ (1 : ℝ))) =
      discreteGaussNewtonHessian (discreteSensitivityMatrix M ψ σ_star) i₁ i₂ := by
  let e₁ : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (Pi.single i₁ (1 : ℝ))
  let e₂ : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (Pi.single i₂ (1 : ℝ))
  let g : Fin r → EuclideanSpace ℝ (Fin N) → ℝ := fun j σ ↦
    inner ℝ (M σ) (ψ j) - inner ℝ (M σ_star) (ψ j)
  have hg_c2 : ∀ j : Fin r, ContDiff ℝ 2 (g j) := fun j ↦ by
    have h1 : ContDiff ℝ 2 (fun σ ↦ inner ℝ (ψ j) (M σ)) :=
      (innerSL ℝ (ψ j)).contDiff.comp hM
    have h2 : (fun σ ↦ inner ℝ (ψ j) (M σ)) = fun σ ↦ inner ℝ (M σ) (ψ j) :=
      funext fun σ ↦ real_inner_comm _ _
    rw [h2] at h1
    exact h1.sub contDiff_const
  have hg_zero : ∀ j : Fin r, g j σ_star = 0 := fun j ↦ sub_self _
  have hloss_eq : discreteMismatchLoss M ψ σ_star =
      ∑ j : Fin r, fun σ ↦ (1 / 2 : ℝ) * (g j σ) ^ 2 := by
    ext σ
    simp [discreteMismatchLoss, g]
  have hterm_fderiv : ∀ (j : Fin r) (σ : EuclideanSpace ℝ (Fin N)),
      HasFDerivAt (fun x ↦ (1 / 2 : ℝ) * (g j x) ^ 2) ((g j σ) • fderiv ℝ (g j) σ) σ := by
    intro j σ
    have hgj : HasFDerivAt (g j) (fderiv ℝ (g j) σ) σ :=
      (hg_c2 j).differentiable (by decide) σ |>.hasFDerivAt
    have hsq := hgj.pow 2
    have hsmul := hsq.const_mul (1 / 2 : ℝ)
    convert hsmul using 1
    ext v
    simp only [smul_apply, smul_eq_mul]
    ring
  have hfderiv_loss : ∀ σ : EuclideanSpace ℝ (Fin N),
      fderiv ℝ (discreteMismatchLoss M ψ σ_star) σ e₂ =
        ∑ j : Fin r, g j σ * (fderiv ℝ (g j) σ e₂) := by
    intro σ
    rw [hloss_eq]
    have hsum := HasFDerivAt.sum fun j (_ : j ∈ Finset.univ) ↦ hterm_fderiv j σ
    rw [hsum.fderiv, sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [smul_eq_mul]
  have hprod_deriv : ∀ j : Fin r,
      HasFDerivAt (fun σ ↦ g j σ * (fderiv ℝ (g j) σ e₂))
        ((fderiv ℝ (g j) σ_star e₂) • fderiv ℝ (g j) σ_star +
          (g j σ_star) • fderiv ℝ (fun σ ↦ fderiv ℝ (g j) σ e₂) σ_star) σ_star := by
    intro j
    have h1 : HasFDerivAt (g j) (fderiv ℝ (g j) σ_star) σ_star :=
      (hg_c2 j).differentiable (by decide) σ_star |>.hasFDerivAt
    have h2_c1 : ContDiff ℝ 1 (fun σ ↦ fderiv ℝ (g j) σ e₂) :=
      ((hg_c2 j).fderiv_right (by decide)).clm_apply contDiff_const
    have h2 : HasFDerivAt (fun σ ↦ fderiv ℝ (g j) σ e₂)
        (fderiv ℝ (fun σ ↦ fderiv ℝ (g j) σ e₂) σ_star) σ_star :=
      h2_c1.differentiable (by decide) σ_star |>.hasFDerivAt
    have hm := h1.mul h2
    exact hm.congr_fderiv (by ext w; simp [mul_comm, add_comm])
  have hsum2 := HasFDerivAt.sum fun j (_ : j ∈ Finset.univ) ↦ hprod_deriv j
  have hfn_eq : (fun σ ↦ fderiv ℝ (discreteMismatchLoss M ψ σ_star) σ e₂) =
      ∑ j : Fin r, fun σ ↦ g j σ * (fderiv ℝ (g j) σ e₂) := by
    ext σ
    simp [hfderiv_loss]
  change fderiv ℝ (fun σ ↦ fderiv ℝ (discreteMismatchLoss M ψ σ_star) σ e₂) σ_star e₁ = _
  rw [hfn_eq, hsum2.fderiv, sum_apply, discreteGaussNewtonHessian_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [add_apply, smul_apply, smul_eq_mul, hg_zero j, zero_mul, add_zero]
  have hgj_deriv : ∀ v : EuclideanSpace ℝ (Fin N),
      fderiv ℝ (g j) σ_star v = inner ℝ (fderiv ℝ M σ_star v) (ψ j) := by
    intro v
    have hM1 : HasFDerivAt M (fderiv ℝ M σ_star) σ_star :=
      hM.differentiable (by decide) σ_star |>.hasFDerivAt
    have hinner : HasFDerivAt (fun σ ↦ inner ℝ (M σ) (ψ j))
        ((innerSL ℝ (ψ j)).comp (fderiv ℝ M σ_star)) σ_star := by
      have h0 : HasFDerivAt (fun σ ↦ inner ℝ (ψ j) (M σ))
          ((innerSL ℝ (ψ j)).comp (fderiv ℝ M σ_star)) σ_star :=
        (innerSL ℝ (ψ j)).hasFDerivAt.comp σ_star hM1
      simpa [real_inner_comm] using h0
    have hsub : HasFDerivAt (g j) ((innerSL ℝ (ψ j)).comp (fderiv ℝ M σ_star)) σ_star :=
      hinner.sub_const _
    rw [hsub.fderiv]
    simp [real_inner_comm]
  rw [hgj_deriv e₂, hgj_deriv e₁, mul_comm]
  rfl

theorem discreteGaussNewtonHessian_isHermitian {N r : ℕ} (Φ : Matrix (Fin N) (Fin r) ℝ) :
    (discreteGaussNewtonHessian Φ).IsHermitian :=
  Matrix.isHermitian_mul_conjTranspose_self Φ

theorem discreteGaussNewtonHessian_posSemidef {N r : ℕ} (Φ : Matrix (Fin N) (Fin r) ℝ) :
    (discreteGaussNewtonHessian Φ).PosSemidef := by
  simpa [discreteGaussNewtonHessian] using Matrix.posSemidef_conjTranspose_mul_self Φᵀ

theorem discreteGaussNewtonHessian_rank_le {N r : ℕ} (Φ : Matrix (Fin N) (Fin r) ℝ) :
    (discreteGaussNewtonHessian Φ).rank ≤ r :=
  (Matrix.rank_mul_le_left Φ Φᵀ).trans (Matrix.rank_le_width Φ)

/-- When `r < N` (underdetermined inverse problem), the `N × N` Gauss-Newton Hessian
`\mathbf{H}^N = \Phi^N \Phi^{N\top}` is rank-deficient and hence non-invertible. -/
theorem discreteGaussNewtonHessian_not_isUnit_of_lt {N r : ℕ} (Φ : Matrix (Fin N) (Fin r) ℝ)
    (hrN : r < N) : ¬ IsUnit (discreteGaussNewtonHessian Φ) := by
  intro hunit
  have hrank : (discreteGaussNewtonHessian Φ).rank = N := by
    simpa using Matrix.rank_of_isUnit (discreteGaussNewtonHessian Φ) hunit
  have hle := discreteGaussNewtonHessian_rank_le Φ
  omega

/-- Subsampled Hessian matrix `\mathbf{H}^N_s(\omega) = \mathbf{S}^N(\omega) \mathbf{H}^N
\mathbf{S}^N(\omega)^\top \in \mathbb{R}^{m \times m}` from Equations `(5)` and `(10)`–`(11)`. -/
def subsampledHessian {N m : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (ω : Fin m → Fin N) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.coordSelector ω * H * (Matrix.coordSelector ω)ᵀ

@[simp]
theorem subsampledHessian_apply {N m : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (ω : Fin m → Fin N)
    (i j : Fin m) :
    subsampledHessian H ω i j = H (ω i) (ω j) :=
  Matrix.coordSelector_mul_mul_transpose_apply ω H i j

theorem subsampledHessian_eq_submatrix_mul_transpose {N r m : ℕ}
    (Φ : Matrix (Fin N) (Fin r) ℝ) (ω : Fin m → Fin N) :
    subsampledHessian (discreteGaussNewtonHessian Φ) ω =
      (Matrix.coordSelector ω * Φ) * (Matrix.coordSelector ω * Φ)ᵀ := by
  simp only [subsampledHessian, discreteGaussNewtonHessian, Matrix.transpose_mul,
    Matrix.mul_assoc]

theorem subsampledHessian_isHermitian {N m : ℕ} {H : Matrix (Fin N) (Fin N) ℝ}
    (hH : H.IsHermitian) (ω : Fin m → Fin N) :
    (subsampledHessian H ω).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, subsampledHessian_apply]
  have hij := congr_fun (congr_fun hH (ω i)) (ω j)
  simpa using hij

theorem subsampledHessian_posSemidef {N m : ℕ} {H : Matrix (Fin N) (Fin N) ℝ}
    (hH : H.PosSemidef) (ω : Fin m → Fin N) :
    (subsampledHessian H ω).PosSemidef := by
  simpa [subsampledHessian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using
    hH.mul_mul_conjTranspose_same (Matrix.coordSelector ω)

/-- Off-diagonal Gram matrix `\mathbf{M}^N = \mathbf{H}^N - \mathrm{diag}(\mathbf{H}^N)
\in \mathbb{R}^{N \times N}` from Section 2.3. -/
def offDiagGramMatrix {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  H - Matrix.diagonal (Matrix.diag H)

theorem offDiagGramMatrix_def {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) :
    offDiagGramMatrix H = H - Matrix.diagonal (Matrix.diag H) := by
  rfl

theorem offDiagGramMatrix_diag {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) :
    offDiagGramMatrix H i i = 0 := by
  simp [offDiagGramMatrix]

theorem offDiagGramMatrix_of_ne {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) {i j : Fin N}
    (hij : i ≠ j) :
    offDiagGramMatrix H i j = H i j := by
  simp [offDiagGramMatrix, Matrix.diagonal_apply_ne _ hij]

/-- Subsampled off-diagonal Gram matrix `\mathbf{M}^N_s(\omega) = \mathbf{H}^N_s(\omega) -
\mathrm{diag}(\mathbf{H}^N_s(\omega)) \in \mathbb{R}^{m \times m}` from Equation `(18)`. -/
def subsampledOffDiagGram {N m : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (ω : Fin m → Fin N) :
    Matrix (Fin m) (Fin m) ℝ :=
  subsampledHessian H ω - Matrix.diagonal (Matrix.diag (subsampledHessian H ω))

theorem subsampledOffDiagGram_def {N m : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (ω : Fin m → Fin N) :
    subsampledOffDiagGram H ω =
      subsampledHessian H ω - Matrix.diagonal (Matrix.diag (subsampledHessian H ω)) := by
  rfl

/-- **Equation `(18)`**: for injective index selection `\omega` (sampling
without replacement), subsampling commutes with extracting the hollow off-diagonal part:
`\mathbf{M}^N_s(\omega) = \mathbf{S}^N(\omega) \mathbf{M}^N \mathbf{S}^N(\omega)^\top`. -/
theorem subsampledOffDiagGram_eq_subsampled_of_injective {N m : ℕ}
    (H : Matrix (Fin N) (Fin N) ℝ) {ω : Fin m → Fin N} (hω : Function.Injective ω) :
    subsampledOffDiagGram H ω =
      Matrix.coordSelector ω * offDiagGramMatrix H * (Matrix.coordSelector ω)ᵀ := by
  ext i j
  rw [Matrix.coordSelector_mul_mul_transpose_apply]
  by_cases hij : i = j
  · subst hij
    simp [subsampledOffDiagGram, offDiagGramMatrix]
  · have hωij : ω i ≠ ω j := fun h ↦ hij (hω h)
    simp [subsampledOffDiagGram, offDiagGramMatrix, Matrix.diagonal_apply_ne _ hij,
      Matrix.diagonal_apply_ne _ hωij, subsampledHessian_apply]

theorem subsampledOffDiagGram_isHermitian {N m : ℕ} {H : Matrix (Fin N) (Fin N) ℝ}
    (hH : H.IsHermitian) (ω : Fin m → Fin N) :
    (subsampledOffDiagGram H ω).IsHermitian := by
  refine (subsampledHessian_isHermitian hH ω).sub ?_
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ (Ne.symm hij)]

/-- **Equation `(6)`**: when the subsampled Hessian `\mathbf{H}^N_s(\omega)`
is invertible (`IsUnit`), its Euclidean spectral condition number equals `\lambda_{\max} /
\lambda_{\min}`. -/
theorem subsampledHessian_conditionNumber_eq {N m : ℕ} [NeZero m]
    {H : Matrix (Fin N) (Fin N) ℝ} (hH : H.PosSemidef) (ω : Fin m → Fin N)
    (hunit : IsUnit (subsampledHessian H ω)) :
    TauCeti.conditionNumber (subsampledHessian H ω).toEuclideanLin.toContinuousLinearMap =
      (subsampledHessian_isHermitian hH.1 ω).maxEigenvalue /
        (subsampledHessian_isHermitian hH.1 ω).minEigenvalue :=
  (subsampledHessian_posSemidef hH ω).conditionNumber_eq_maxEigenvalue_div_minEigenvalue hunit

theorem offDiagGramMatrix_isHermitian {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ}
    (hH : H.IsHermitian) :
    (offDiagGramMatrix H).IsHermitian :=
  hH.sub (Matrix.isHermitian_diagonal _)

private lemma card_fin_fun_eq_at {m N : ℕ} {p₁ p₂ : Fin m} (hp : p₁ < p₂) :
    (Finset.univ.filter fun ω : Fin m → Fin N ↦ ω p₁ = ω p₂).card = N ^ (m - 1) := by
  classical
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq (ne_of_lt hp)
  have hcard_rhs : N ^ m' = Fintype.card (Fin m' → Fin N) := by simp
  rw [Nat.succ_sub_one, hcard_rhs, ← Fintype.card_subtype]
  refine Fintype.card_congr
    { toFun := fun ω k ↦ ω.1 (p₂.succAbove k)
      invFun := fun ψ ↦ ⟨p₂.insertNth (ψ a) ψ, by
        rw [Fin.insertNth_apply_same, ← ha, Fin.insertNth_apply_succAbove]⟩
      left_inv := fun ω ↦ Subtype.ext (funext fun i ↦ by
        refine p₂.succAboveCases ?_ ?_ i
        · simp only [Fin.insertNth_apply_same]
          rw [ha]
          exact ω.2
        · intro k
          simp only [Fin.insertNth_apply_succAbove])
      right_inv := fun ψ ↦ funext fun k ↦ by
        simp only [Fin.insertNth_apply_succAbove] }

private lemma card_fin_lt_pairs (m : ℕ) :
    2 * ((Finset.univ : Finset (Fin m × Fin m)).filter fun p ↦ p.1 < p.2).card =
      m * (m - 1) := by
  classical
  let sLt := (Finset.univ : Finset (Fin m × Fin m)).filter fun p ↦ p.1 < p.2
  let sGt := (Finset.univ : Finset (Fin m × Fin m)).filter fun p ↦ p.2 < p.1
  have hGt_card : sGt.card = sLt.card := by
    refine Finset.card_bij (fun p _ ↦ (p.2, p.1))
      (fun p hp ↦ by
        simp only [sGt, sLt, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact hp)
      (fun p₁ _ p₂ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
      (fun p hp ↦ ⟨(p.2, p.1), by
        simp only [sGt, sLt, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact hp, rfl⟩)
  have hdisj : Disjoint sLt sGt := by
    rw [Finset.disjoint_filter]
    intro p _ h1 h2
    exact lt_asymm h1 h2
  have hunion : sLt ∪ sGt = (Finset.univ : Finset (Fin m)).offDiag := by
    ext p
    simp only [sLt, sGt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_offDiag]
    exact ⟨fun h ↦ h.elim ne_of_lt (fun h' ↦ (ne_of_lt h').symm), fun h ↦ lt_or_gt_of_ne h⟩
  have hoff : (Finset.univ : Finset (Fin m)).offDiag.card = m * (m - 1) := by
    rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin, Nat.mul_sub_one]
  rw [← hoff, ← hunion, Finset.card_union_of_disjoint hdisj, hGt_card]
  dsimp only [sLt]
  omega

/-- Upper bound on the collision probability under uniform sampling with replacement:
`\mathbb{P}_{\mathrm{rep}}(\omega \text{ not injective}) \le \frac{m(m - 1)}{2N}`. -/
theorem measureReal_not_injective_uniformCoordSample_le (m N : ℕ) [NeZero N] :
    (ProbabilityTheory.uniformCoordSampleMeasure m N).real
        {ω : Fin m → Fin N | ¬ Function.Injective ω} ≤
      ((m : ℝ) * ((m : ℝ) - 1)) / (2 * (N : ℝ)) := by
  classical
  by_cases hm2 : m < 2
  · have hempty : {ω : Fin m → Fin N | ¬ Function.Injective ω} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, Classical.not_not]
      intro i j _
      have hi := i.2
      have hj := j.2
      ext
      omega
    rw [hempty, measureReal_empty]
    by_cases hm0 : m = 0
    · subst hm0; norm_num
    · have hm1 : m = 1 := by omega
      subst hm1; norm_num
  have hm_ge2 : 2 ≤ m := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  let pairs := (Finset.univ : Finset (Fin m × Fin m)).filter fun p ↦ p.1 < p.2
  have hsub : {ω : Fin m → Fin N | ¬ Function.Injective ω} ⊆
      ⋃ p ∈ pairs, {ω : Fin m → Fin N | ω p.1 = ω p.2} := by
    intro ω hω
    simp only [Function.Injective, not_forall] at hω
    obtain ⟨i, j, hij_eq, hij_ne⟩ := hω
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, hij_eq⟩
    · exact absurd rfl hij_ne
    · exact ⟨(j, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, hij_eq.symm⟩
  have hpair_meas : ∀ p ∈ pairs,
      (ProbabilityTheory.uniformCoordSampleMeasure m N).real
        {ω : Fin m → Fin N | ω p.1 = ω p.2} = (N : ℝ)⁻¹ := by
    intro p hp
    have hp_lt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    have hind : (ProbabilityTheory.uniformCoordSampleMeasure m N).real
        {ω : Fin m → Fin N | ω p.1 = ω p.2} =
        ∫ ω, Set.indicator {ω : Fin m → Fin N | ω p.1 = ω p.2} (fun _ ↦ (1 : ℝ)) ω
          ∂ProbabilityTheory.uniformCoordSampleMeasure m N := by
      rw [MeasureTheory.integral_indicator_const (1 : ℝ) (MeasurableSet.of_discrete), smul_eq_mul,
        mul_one]
    rw [hind, ProbabilityTheory.integral_uniformCoordSampleMeasure]
    have hsum_eq : (∑ ω : Fin m → Fin N,
        Set.indicator {ω : Fin m → Fin N | ω p.1 = ω p.2} (fun _ ↦ (1 : ℝ)) ω) =
        ((Finset.univ.filter fun ω : Fin m → Fin N ↦ ω p.1 = ω p.2).card : ℝ) := by
      rw [← Finset.sum_boole]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      simp [Set.indicator_apply]
    rw [hsum_eq, card_fin_fun_eq_at hp_lt, Nat.cast_pow]
    have hm_eq : m = (m - 1) + 1 := by omega
    conv_lhs => rw [hm_eq, pow_succ]
    simp only [Nat.add_sub_cancel]
    field_simp [hN_pos.ne']
  have hcards : (pairs.card : ℝ) = ((m : ℝ) * ((m : ℝ) - 1)) / 2 := by
    have h2 := card_fin_lt_pairs m
    have h2r : 2 * (pairs.card : ℝ) = ((m * (m - 1) : ℕ) : ℝ) := by exact_mod_cast h2
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one] at h2r
    linarith
  calc (ProbabilityTheory.uniformCoordSampleMeasure m N).real
        {ω : Fin m → Fin N | ¬ Function.Injective ω}
      ≤ (ProbabilityTheory.uniformCoordSampleMeasure m N).real
          (⋃ p ∈ pairs, {ω : Fin m → Fin N | ω p.1 = ω p.2}) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ p ∈ pairs, (ProbabilityTheory.uniformCoordSampleMeasure m N).real
          {ω : Fin m → Fin N | ω p.1 = ω p.2} :=
        measureReal_biUnion_finset_le pairs _
    _ = ∑ _p ∈ pairs, (N : ℝ)⁻¹ := Finset.sum_congr rfl hpair_meas
    _ = (pairs.card : ℝ) * (N : ℝ)⁻¹ := by simp
    _ = ((m : ℝ) * ((m : ℝ) - 1)) / (2 * (N : ℝ)) := by
        rw [hcards]
        ring

end DiscreteProblem

end Papers.arxiv_2403_05935
