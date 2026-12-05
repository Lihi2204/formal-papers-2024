module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Syamantak Kumar, Purnamrita Sarkar, Peter
   Bickel, Derek Bean, "Nonparametric Evaluation of Noisy ICA Solutions", arXiv:2401.08468,
   https://arxiv.org/abs/2401.08468, DOI: https://doi.org/10.52202/079017-4217. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_08468.ContrastFunctions
public import Papers.arxiv_2401_08468.LocalBounds

import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Local Convergence of Pseudo-Euclidean Power Iteration for Noisy ICA

Observation-space and latent-space local convergence for the pseudo-Euclidean contrast power
iteration (`arXiv:2401.08468`, Section 4.2 and Appendix A.1.2), proved under standard Lean axioms.

## Main declarations
- `Papers.arxiv_2401_08468.icaObsStep`, `Papers.arxiv_2401_08468.icaObsIter`,
  `Papers.arxiv_2401_08468.IsNoisyICAModel.icaObsIter_eq_mulVec_icaLatentIter`,
  `Papers.arxiv_2401_08468.icaDeflatedObsStep`,
  `Papers.arxiv_2401_08468.icaDeflatedObsStep_zero_init`,
  `Papers.arxiv_2401_08468.IsNoisyICAModel.icaDeflatedObsStep_eq`.
- `Papers.arxiv_2401_08468.icaLatentStep_sub_icaCornerTarget_le`,
  `Papers.arxiv_2401_08468.icaLatentIter_local_convergence_pos`,
  `Papers.arxiv_2401_08468.icaLatentIter_local_convergence_up_to_sign`,
  `Papers.arxiv_2401_08468.IsNoisyICAModel.local_convergence_pos`,
  `Papers.arxiv_2401_08468.IsNoisyICAModel.local_convergence_of_unit_col`,
  `Papers.arxiv_2401_08468.IsNoisyICAModel.local_convergence_up_to_sign`.
- `Papers.arxiv_2401_08468.HasContrastProperties.icaLatentGrad_gaussianReal_eq_zero`,
  `Papers.arxiv_2401_08468.min_div_icaLocalConvEps_pos`,
  `Papers.arxiv_2401_08468.icaLocalConvEps_le_of_le_abs`,
  `Papers.arxiv_2401_08468.local_convergence_max_radius_counterexample`,
  `Papers.arxiv_2401_08468.rademacher_local_convergence_witness`.

## Source correspondence
- `contrast_background.tex` `\eqref{eq:power}` and Algorithm 2 (`\label{alg:belkin_algo}`,
  lines 14–29); `main_neurips.tex` (`arXiv:2401.08468`): line 2337,
  `\label{theorem:local_convergence}` (Theorem 4, lines 788–801; Appendix A.1.2, lines 1922–2104),
  and Remark 3 (lines 804–806).

## Source correspondence notes
- `main_neurips.tex` (`arXiv:2401.08468`, Theorem 4, lines 790 and 800) states
  `R ≤ max{c₂ / c₃, 1 / (5 ε)}`, whereas Appendix A.1.2 requires `R ≤ min{c₂ / c₃, 1 / (5 ε)}`
  (`local_convergence_max_radius_counterexample`); `α* := e₁` omits `‖B e₁‖₂⁻¹` (present at line
  1751) and sign alternation when `q₁(α*₁) < 0`.
- `contrast_background.tex` (`arXiv:2401.08468`, Algorithm 2, line 22)
  writes `\mathbf{u} \leftarrow \tilde{B}\tilde{A}\mathbf{u}` rather than the complementary
  deflation projector `(I - \tilde{B}\tilde{A})\mathbf{u}` (`main_neurips.tex`, line 2337; see
  `icaDeflatedObsStep`, `icaDeflatedObsStep_zero_init`, and
  `IsNoisyICAModel.icaDeflatedObsStep_eq`).
-/

@[expose] public section
namespace Papers.arxiv_2401_08468
open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal Matrix RealInnerProductSpace Topology

section ObservationPowerOperators
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {k : ℕ}
/-- Single observation-space pseudo-Euclidean power step `u ↦ ‖∇F(C⁻¹ u)‖₂⁻¹ • ∇F(C⁻¹ u)`. -/
noncomputable def icaObsStep (F : (Fin k → ℝ) → ℝ) (C : Matrix (Fin k) (Fin k) ℝ)
    (u : Fin k → ℝ) : Fin k → ℝ := (‖WithLp.toLp 2 (gradVec F (C⁻¹ *ᵥ u))‖)⁻¹ • gradVec F (C⁻¹ *ᵥ u)
theorem icaObsStep_def (F : (Fin k → ℝ) → ℝ) (C : Matrix (Fin k) (Fin k) ℝ) (u : Fin k → ℝ) :
    icaObsStep F C u = (‖WithLp.toLp 2 (gradVec F (C⁻¹ *ᵥ u))‖)⁻¹ • gradVec F (C⁻¹ *ᵥ u) := rfl
@[simp, grind =] theorem icaObsStep_apply (F : (Fin k → ℝ) → ℝ) (C : Matrix (Fin k) (Fin k) ℝ)
    (u : Fin k → ℝ) (i : Fin k) :
    icaObsStep F C u i = (‖WithLp.toLp 2 (gradVec F (C⁻¹ *ᵥ u))‖)⁻¹ * gradVec F (C⁻¹ *ᵥ u) i := rfl
/-- When `gradVec F (C⁻¹ *ᵥ u) ≠ 0`, `icaObsStep F C u` has unit Euclidean norm. -/
theorem norm_icaObsStep (F : (Fin k → ℝ) → ℝ) (C : Matrix (Fin k) (Fin k) ℝ) {u : Fin k → ℝ}
    (hne : gradVec F (C⁻¹ *ᵥ u) ≠ 0) : ‖WithLp.toLp 2 (icaObsStep F C u)‖ = 1 := by
  rw [icaObsStep_def, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr fun h0 ↦ hne (congr_arg WithLp.ofLp h0))]
/-- `t`-step observation-space pseudo-Euclidean power trajectory starting at `u₀`. -/
noncomputable def icaObsIter (F : (Fin k → ℝ) → ℝ) (C : Matrix (Fin k) (Fin k) ℝ)
    (u₀ : Fin k → ℝ) : ℕ → Fin k → ℝ | 0 => u₀ | t + 1 => icaObsStep F C (icaObsIter F C u₀ t)
@[simp, grind =] theorem icaObsIter_zero (F : (Fin k → ℝ) → ℝ) (C : Matrix (Fin k) (Fin k) ℝ)
    (u₀ : Fin k → ℝ) : icaObsIter F C u₀ 0 = u₀ := rfl
@[simp, grind =] theorem icaObsIter_succ (F : (Fin k → ℝ) → ℝ) (C : Matrix (Fin k) (Fin k) ℝ)
    (u₀ : Fin k → ℝ) (t : ℕ) :
    icaObsIter F C u₀ (t + 1) = icaObsStep F C (icaObsIter F C u₀ t) := rfl
/-- `icaObsIter F C u₀ t` equals the `t`-fold function iterate `(icaObsStep F C)^[t] u₀`. -/
theorem icaObsIter_eq_iterate (F : (Fin k → ℝ) → ℝ) (C : Matrix (Fin k) (Fin k) ℝ)
    (u₀ : Fin k → ℝ) (t : ℕ) : icaObsIter F C u₀ t = (icaObsStep F C)^[t] u₀ := by
  induction t with | zero => rfl | succ t ih =>
    rw [icaObsIter_succ, ih, Function.iterate_succ_apply']
private lemma mulVec_inv_mulVec {B : Matrix (Fin k) (Fin k) ℝ} (hB : IsUnit B) (v : Fin k → ℝ) :
    B *ᵥ (B⁻¹ *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B ((Matrix.isUnit_iff_isUnit_det B).mp hB),
    Matrix.one_mulVec]
private lemma inv_mulVec_mulVec {B : Matrix (Fin k) (Fin k) ℝ} (hB : IsUnit B) (v : Fin k → ℝ) :
    B⁻¹ *ᵥ (B *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul B ((Matrix.isUnit_iff_isUnit_det B).mp hB),
    Matrix.one_mulVec]
/-- Single-step conjugacy between `icaObsStep` for `C = B * diagonal d * Bᵀ` and `icaLatentStep`. -/
theorem IsNoisyICAModel.icaObsStep_eq_mulVec_icaLatentStep {B : Matrix (Fin k) (Fin k) ℝ}
    {z g x : Ω → Fin k → ℝ} {V : Matrix (Fin k) (Fin k) ℝ} {Φ : Measure ℝ → ℝ} {𝓜 : Set (Measure ℝ)}
    (hM : IsNoisyICAModel P B z g x V) (hΦ : HasContrastProperties Φ 𝓜)
    (hz𝓜 : ∀ i, P.map (fun ω ↦ z ω i) ∈ 𝓜) {d : Fin k → ℝ} (hd : ∀ i, d i ≠ 0) (u : Fin k → ℝ)
    (hdiff : ∀ i, DifferentiableAt ℝ (scalarContrast Φ (P.map (fun ω ↦ z ω i)))
      ((B⁻¹ *ᵥ u) i / d i)) : icaObsStep (vecContrast Φ P x) (B * Matrix.diagonal d * Bᵀ) u =
      B *ᵥ icaLatentStep B d (fun i ↦ scalarContrast Φ (P.map (fun ω ↦ z ω i))) (B⁻¹ *ᵥ u) := by
  rw [icaObsStep_def, hM.gradVec_vecContrast_quasiOrth_inv_eq hΦ hz𝓜 hd hdiff,
    show (fun l ↦ deriv (scalarContrast Φ (P.map (fun ω ↦ z ω l))) ((B⁻¹ *ᵥ u) l / d l)) =
      icaLatentVec d (fun i ↦ scalarContrast Φ (P.map (fun ω ↦ z ω i))) (B⁻¹ *ᵥ u) from
      funext fun l ↦ by rw [icaLatentVec_apply, icaLatentGrad_def], icaLatentStep_def,
    Matrix.mulVec_smul]
/-- Multi-step conjugacy `u_t = B *ᵥ α_t` along differentiable scalar-contrast trajectories. -/
theorem IsNoisyICAModel.icaObsIter_eq_mulVec_icaLatentIter {B : Matrix (Fin k) (Fin k) ℝ}
    {z g x : Ω → Fin k → ℝ} {V : Matrix (Fin k) (Fin k) ℝ} {Φ : Measure ℝ → ℝ} {𝓜 : Set (Measure ℝ)}
    (hM : IsNoisyICAModel P B z g x V) (hΦ : HasContrastProperties Φ 𝓜)
    (hz𝓜 : ∀ i, P.map (fun ω ↦ z ω i) ∈ 𝓜) {d : Fin k → ℝ} (hd : ∀ i, d i ≠ 0) (u₀ : Fin k → ℝ)
    (t : ℕ) (hdiff : ∀ n < t, ∀ i, DifferentiableAt ℝ (scalarContrast Φ (P.map (fun ω ↦ z ω i)))
      (icaLatentIter B d (fun j ↦ scalarContrast Φ (P.map (fun ω ↦ z ω j)))
        (B⁻¹ *ᵥ u₀) n i / d i)) :
    icaObsIter (vecContrast Φ P x) (B * Matrix.diagonal d * Bᵀ) u₀ t =
      B *ᵥ icaLatentIter B d (fun i ↦ scalarContrast Φ (P.map (fun ω ↦ z ω i))) (B⁻¹ *ᵥ u₀) t := by
  induction t with | zero => simp [mulVec_inv_mulVec hM.2.1] | succ t ih =>
    rw [icaObsIter_succ, ih fun n hn i ↦ hdiff n (Nat.lt_succ_of_lt hn) i,
      hM.icaObsStep_eq_mulVec_icaLatentStep hΦ hz𝓜 hd _
        fun i ↦ by rw [inv_mulVec_mulVec hM.2.1]; exact hdiff t (Nat.lt_succ_self t) i,
      inv_mulVec_mulVec hM.2.1, icaLatentIter_succ]
end ObservationPowerOperators

section DeflatedPowerOperators
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Deflated observation-space pseudo-Euclidean power step
`u ↦ icaObsStep F C ((1 - U * Vrows) *ᵥ u)` (`arXiv:2401.08468`, Algorithm 2). -/
noncomputable def icaDeflatedObsStep {k ℓ : ℕ} (F : (Fin k → ℝ) → ℝ)
    (C : Matrix (Fin k) (Fin k) ℝ) (U : Matrix (Fin k) (Fin ℓ) ℝ)
    (Vrows : Matrix (Fin ℓ) (Fin k) ℝ) (u : Fin k → ℝ) : Fin k → ℝ :=
  icaObsStep F C ((1 - U * Vrows) *ᵥ u)

theorem icaDeflatedObsStep_def {k ℓ : ℕ} (F : (Fin k → ℝ) → ℝ)
    (C : Matrix (Fin k) (Fin k) ℝ) (U : Matrix (Fin k) (Fin ℓ) ℝ)
    (Vrows : Matrix (Fin ℓ) (Fin k) ℝ) (u : Fin k → ℝ) :
    icaDeflatedObsStep F C U Vrows u = icaObsStep F C ((1 - U * Vrows) *ᵥ u) := rfl

@[simp, grind =] theorem icaDeflatedObsStep_apply {k ℓ : ℕ} (F : (Fin k → ℝ) → ℝ)
    (C : Matrix (Fin k) (Fin k) ℝ) (U : Matrix (Fin k) (Fin ℓ) ℝ)
    (Vrows : Matrix (Fin ℓ) (Fin k) ℝ) (u : Fin k → ℝ) (i : Fin k) :
    icaDeflatedObsStep F C U Vrows u i =
      (‖WithLp.toLp 2 (gradVec F (C⁻¹ *ᵥ ((1 - U * Vrows) *ᵥ u)))‖)⁻¹ *
        gradVec F (C⁻¹ *ᵥ ((1 - U * Vrows) *ᵥ u)) i := rfl

/-- At initial stage `j = 1` of Algorithm 2 (`U = 0`, `Vrows = 0`), the deflated power step
reduces to `icaObsStep F C u` while `(U * Vrows) *ᵥ u = 0`. -/
theorem icaDeflatedObsStep_zero_init {k ℓ : ℕ} (F : (Fin k → ℝ) → ℝ)
    (C : Matrix (Fin k) (Fin k) ℝ) (u : Fin k → ℝ) :
    icaDeflatedObsStep F C (0 : Matrix (Fin k) (Fin ℓ) ℝ) (0 : Matrix (Fin ℓ) (Fin k) ℝ) u =
        icaObsStep F C u ∧
      ((0 : Matrix (Fin k) (Fin ℓ) ℝ) * (0 : Matrix (Fin ℓ) (Fin k) ℝ)) *ᵥ u = 0 := by
  simp [icaDeflatedObsStep_def]

/-- Exact latent-residual conjugacy for the deflated pseudo-Euclidean power step after extracting
the first `ℓ` normalized columns of `B` (`ℓ ≤ k`). -/
theorem IsNoisyICAModel.icaDeflatedObsStep_eq {k ℓ : ℕ} {B : Matrix (Fin k) (Fin k) ℝ}
    {z g x : Ω → Fin k → ℝ} {V : Matrix (Fin k) (Fin k) ℝ} {Φ : Measure ℝ → ℝ}
    {𝓜 : Set (Measure ℝ)} (hM : IsNoisyICAModel P B z g x V)
    (hΦ : HasContrastProperties Φ 𝓜) (hz𝓜 : ∀ i, P.map (fun ω ↦ z ω i) ∈ 𝓜)
    (hℓ : ℓ ≤ k) {d : Fin k → ℝ} (hd : ∀ i, d i ≠ 0) (u : Fin k → ℝ) :
    let C := B * Matrix.diagonal d * Bᵀ
    let U : Matrix (Fin k) (Fin ℓ) ℝ :=
      Matrix.of fun i (a : Fin ℓ) ↦ colNormalizeVec B (Fin.castLE hℓ a) i
    let Vrows : Matrix (Fin ℓ) (Fin k) ℝ :=
      Matrix.of fun (a : Fin ℓ) m ↦ seqDualVec C (colNormalizeVec B (Fin.castLE hℓ a)) m
    (1 - U * Vrows) *ᵥ u =
        B *ᵥ (fun i : Fin k ↦ if ℓ ≤ i.val then (B⁻¹ *ᵥ u) i else 0) ∧
      ((∀ i, DifferentiableAt ℝ (scalarContrast Φ (P.map (fun ω ↦ z ω i)))
        ((if ℓ ≤ i.val then (B⁻¹ *ᵥ u) i else 0) / d i)) →
        icaDeflatedObsStep (vecContrast Φ P x) C U Vrows u =
          B *ᵥ icaLatentStep B d (fun i ↦ scalarContrast Φ (P.map (fun ω ↦ z ω i)))
            (fun i : Fin k ↦ if ℓ ≤ i.val then (B⁻¹ *ᵥ u) i else 0)) := by
  intro C U Vrows
  let αRes : Fin k → ℝ := fun i : Fin k ↦ if ℓ ≤ i.val then (B⁻¹ *ᵥ u) i else 0
  have hproj : (1 - U * Vrows) *ᵥ u = B *ᵥ αRes := by
    have hseq := seqProjResidual_castLE_mulVec hℓ hM.2.1 hd (B⁻¹ *ᵥ u) 0
    dsimp only at hseq
    rw [mulVec_inv_mulVec hM.2.1, add_zero, Matrix.mulVec_zero, add_zero] at hseq
    rw [hseq]
    ext m
    rw [Finset.sum_apply, Finset.sum_filter, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : ℓ ≤ i.val
    · simp [αRes, hi, mul_comm]
    · simp [αRes, hi]
  refine ⟨hproj, fun hdiff ↦ ?_⟩
  rw [icaDeflatedObsStep_def, hproj]
  simpa only [inv_mulVec_mulVec hM.2.1] using
    hM.icaObsStep_eq_mulVec_icaLatentStep hΦ hz𝓜 hd (B *ᵥ αRes)
      fun i ↦ by rw [inv_mulVec_mulVec hM.2.1]; exact hdiff i

end DeflatedPowerOperators

section RepairedLocalConvergence
private lemma abs_coord_le_norm_toLp {k : ℕ} (v : Fin k → ℝ) (i : Fin k) :
    |v i| ≤ ‖WithLp.toLp 2 v‖ := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp 2 v) i
private lemma mem_Icc_of_norm_mulVec_eq_one {k : ℕ} {B : Matrix (Fin k) (Fin k) ℝ} (hB : IsUnit B)
    {v : Fin k → ℝ} (hu : ‖WithLp.toLp 2 (B *ᵥ v)‖ = 1) (i : Fin k) :
    v i ∈ Set.Icc (-B⁻¹.l2OpNorm) B⁻¹.l2OpNorm :=
  abs_le.mp ((abs_coord_le_norm_toLp v i).trans (norm_le_l2OpNorm_inv_of_norm_mulVec_eq_one hB hu))
private lemma iteratedDeriv_two_eq (f : ℝ → ℝ) : iteratedDeriv 2 f = deriv (deriv f) :=
  funext fun _ ↦ by rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
private lemma contDiffAt_icaLatentGrad_of_contDiffAt_three {k : ℕ} (d : Fin k → ℝ)
    (h : Fin k → ℝ → ℝ) (i : Fin k) {t : ℝ} (hf : ContDiffAt ℝ 3 (h i) (t / d i)) :
    ContDiffAt ℝ 2 (icaLatentGrad d h i) t := by
  obtain ⟨f', ⟨u, hu, hf'⟩, hc⟩ :=
    contDiffAt_succ_iff_hasFDerivAt.mp (show ContDiffAt ℝ (2 + 1 : ℕ) (h i) (t / d i) from hf)
  have hev : (fun y ↦ f' y 1) =ᶠ[𝓝 (t / d i)] deriv (h i) := by
    filter_upwards [hu] with y hy using (hf' y hy).hasDerivAt.deriv.symm
  rw [show icaLatentGrad d h i = deriv (h i) ∘ fun s : ℝ ↦ s / d i from
    funext fun s ↦ icaLatentGrad_def d h i s]
  exact ((((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt).comp (t / d i)
    hc).congr_of_eventuallyEq hev.symm).comp t (by fun_prop)
private lemma frobenius_c3_le_icaLocalConvEps {k : ℕ} {B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ}
    (hB : IsUnit B) (d : Fin (k + 1) → ℝ) (h : Fin (k + 1) → ℝ → ℝ) (c₂ c₃ : ℝ)
    (hq'_ne : deriv (icaLatentGrad d h 0) (icaCornerTarget B 0) ≠ 0) :
    frobeniusNorm B * c₃ ≤ icaLocalConvEps B d h c₂ c₃ *
      |deriv (icaLatentGrad d h 0) (icaCornerTarget B 0)| *
      ‖WithLp.toLp 2 (B *ᵥ Pi.single 0 1)‖ := by
  let n₀ := ‖WithLp.toLp 2 (B *ᵥ Pi.single 0 1)‖; have hn₀ := col_norm_pos_of_isUnit hB 0
  let q₀' := |deriv (icaLatentGrad d h 0) (icaCornerTarget B 0)|
  have hq₀' : q₀' ≠ 0 := abs_ne_zero.mpr hq'_ne; have hn₀_ne : n₀ ≠ 0 := hn₀.ne'
  have h1 : (frobeniusNorm B / n₀ ^ 2) * (c₃ * n₀ / q₀') * q₀' * n₀ ≤
      icaLocalConvEps B d h c₂ c₃ * q₀' * n₀ := by
    rw [icaLocalConvEps_def]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_right _ _)
        (div_nonneg (frobeniusNorm_nonneg B) (sq_nonneg _))) (abs_nonneg _)) hn₀.le
  linarith [show (frobeniusNorm B / n₀ ^ 2) * (c₃ * n₀ / q₀') * q₀' * n₀ = frobeniusNorm B * c₃ by
    field_simp]
section LatentConvergence
variable {k : ℕ} {B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ} (hB : IsUnit B)
  (d : Fin (k + 1) → ℝ) (h : Fin (k + 1) → ℝ → ℝ) (c₂ c₃ R : ℝ) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃)
  (hq0 : ∀ i : Fin (k + 1), i ≠ 0 → icaLatentGrad d h i 0 = 0)
  (hq'0 : ∀ i : Fin (k + 1), i ≠ 0 → deriv (icaLatentGrad d h i) 0 = 0)
  (hq_reg : ∀ i, ∀ x ∈ Set.Icc (-B⁻¹.l2OpNorm) B⁻¹.l2OpNorm, ContDiffAt ℝ 2 (icaLatentGrad d h i) x)
  (hq2 : ∀ x ∈ Set.Icc (-B⁻¹.l2OpNorm) B⁻¹.l2OpNorm, |deriv (icaLatentGrad d h 0) x| ≤ c₂)
  (hq3 : ∀ i, ∀ x ∈ Set.Icc (-B⁻¹.l2OpNorm) B⁻¹.l2OpNorm,
    |iteratedDeriv 2 (icaLatentGrad d h i) x| ≤ c₃)
include hB hc₂ hc₃ hq0 hq'0 hq_reg hq2 hq3
/-- Single-step quadratic and linear contraction of `icaLatentStep` around `icaCornerTarget B`. -/
theorem icaLatentStep_sub_icaCornerTarget_le
    (hq_pos : 0 < icaLatentGrad d h 0 (icaCornerTarget B 0)) {y : Fin (k + 1) → ℝ}
    (hy_box : ∀ i, y i ∈ Set.Icc (-B⁻¹.l2OpNorm) B⁻¹.l2OpNorm)
    (hyR : ‖WithLp.toLp 2 (y - icaCornerTarget B)‖ ≤ R)
    (hR : R ≤ min (c₂ / c₃) (1 / (5 * icaLocalConvEps B d h c₂ c₃))) :
    B *ᵥ icaLatentVec d h y ≠ 0 ∧
      ‖WithLp.toLp 2 (icaLatentStep B d h y - icaCornerTarget B)‖ ≤
        icaLocalConvEps B d h c₂ c₃ * ‖WithLp.toLp 2 (y - icaCornerTarget B)‖ ^ 2 ∧
      ‖WithLp.toLp 2 (icaLatentStep B d h y - icaCornerTarget B)‖ ≤
        (1 / 2) * ‖WithLp.toLp 2 (y - icaCornerTarget B)‖ := by
  let s₁ := icaLatentStep B d h y; let α₀ := icaCornerTarget B
  let ε := icaLocalConvEps B d h c₂ c₃; have hε_pos := icaLocalConvEps_pos hB d h hc₂ hc₃ hq_pos.ne'
  have hR_eps : ε * R ≤ 1 / 5 := by
    linarith [(le_div_iff₀ (by positivity)).mp (hR.trans (min_le_right _ _))]
  let dist_y := ‖WithLp.toLp 2 (y - α₀)‖
  have hθ_le : ε * dist_y ≤ 1 / 5 := (mul_le_mul_of_nonneg_left hyR hε_pos.le).trans hR_eps
  let n₀ := ‖WithLp.toLp 2 (B *ᵥ Pi.single 0 1)‖; have hn₀ : 0 < n₀ := col_norm_pos_of_isUnit hB 0
  let q₀ := icaLatentGrad d h 0 (α₀ 0); have hq₀_pos : 0 < q₀ := hq_pos
  have hBq := norm_mulVec_icaLatentVec_bounds hB d h hc₂ hc₃ hq_pos.ne' hq0 hq'0 hq_reg hq2 hq3
    hy_box hyR (hR.trans (min_le_left _ _))
  let N := ‖WithLp.toLp 2 (B *ᵥ icaLatentVec d h y)‖
  have hN_lo : (4 / 5) * (q₀ * n₀) ≤ N := by
    have h1 := hBq.1; rw [abs_of_pos hq_pos] at h1; nlinarith [mul_pos hq₀_pos hn₀]
  have hN_pos : 0 < N := lt_of_lt_of_le (by positivity) hN_lo
  have hBq_ne : B *ᵥ icaLatentVec d h y ≠ 0 := fun h0 ↦ hN_pos.ne' (by simp [N, h0])
  have hq_y0_pos : 0 < icaLatentGrad d h 0 (y 0) := by
    have hsub := (icaLatentGrad_sub_corner_bounds hB d h (hq_reg 0) hq2 (hq3 0) (hy_box 0)).1
    have hfrob := frobenius_c2_le_icaLocalConvEps (c₂ := c₂) hB d h hc₃.le hq_pos.ne'
    rw [abs_of_pos hq_pos] at hfrob; have hmul := (mul_le_mul_of_nonneg_right
      (norm_mulVec_single_le_frobeniusNorm B 0) hc₂.le).trans hfrob
    have hc2_le : c₂ ≤ ε * q₀ := le_of_mul_le_mul_right (by linarith) hn₀
    have hdiff_le : |icaLatentGrad d h 0 (y 0) - q₀| ≤ (1 / 5) * q₀ := hsub.trans ((mul_le_mul
      hc2_le (abs_coord_le_norm_toLp (y - α₀) 0) (abs_nonneg _) (by positivity)).trans
      (by nlinarith))
    linarith [(abs_le.mp hdiff_le).1]
  let r : Fin (k + 1) → ℝ := fun i ↦ if i = 0 then 0 else icaLatentGrad d h i (y i)
  have hq_decomp : icaLatentVec d h y = icaLatentGrad d h 0 (y 0) • Pi.single 0 1 + r := by
    ext i; by_cases hi : i = 0 <;> simp [r, hi]
  have hr_norm : ‖WithLp.toLp 2 r‖ ≤ (c₃ / 2) * dist_y ^ 2 := by
    let K := (c₃ / 2) * dist_y; have hK : 0 ≤ K := mul_nonneg (by positivity) (norm_nonneg _)
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [show (c₃ / 2 * dist_y ^ 2) ^ 2 = K ^ 2 * dist_y ^ 2 by ring, EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
    have hri : |r i| ≤ K * |y i - α₀ i| := by
      by_cases hi : i = 0
      · rw [show r i = 0 by simp [r, hi], abs_zero]; positivity
      · have htay := (icaLatentGrad_origin_taylor_bounds B d h i (hq0 i hi) (hq'0 i hi) (hq_reg i)
          (hq3 i) (hy_box i)).1
        have hαi : α₀ i = 0 := by simp [α₀, Pi.single_eq_of_ne hi]
        have hc := abs_coord_le_norm_toLp (y - α₀) i; rw [Pi.sub_apply, hαi, sub_zero] at hc
        simp only [r, hi, ↓reduceIte, hαi, sub_zero]
        exact (htay.trans_eq (by rw [← sq_abs (y i)]; ring)).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hc (by positivity)) (abs_nonneg _))
    simpa only [Real.norm_eq_abs, Pi.sub_apply, mul_pow] using
      (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hK (abs_nonneg _))).mpr hri
  have hg0_err : |s₁ 0 - α₀ 0| ≤ frobeniusNorm B * ‖WithLp.toLp 2 r‖ / (N * n₀) := by
    have heq : s₁ 0 - α₀ 0 = (icaLatentGrad d h 0 (y 0) * n₀ - N) / (N * n₀) := by
      simp only [s₁, α₀, icaLatentStep_apply, icaCornerTarget_apply, Pi.single_eq_same, mul_one]
      change N⁻¹ * icaLatentGrad d h 0 (y 0) - n₀⁻¹ = _
      have hN_ne : N ≠ 0 := hN_pos.ne'; have hn₀_ne : n₀ ≠ 0 := hn₀.ne'; field_simp
    let v₀ := WithLp.toLp 2 (B *ᵥ (icaLatentGrad d h 0 (y 0) • Pi.single 0 1))
    let w := WithLp.toLp 2 (B *ᵥ r); have hv₀ : ‖v₀‖ = icaLatentGrad d h 0 (y 0) * n₀ := by
      simp [v₀, Matrix.mulVec_smul, norm_smul, abs_of_pos hq_y0_pos, n₀]
    have hN_eq : N = ‖v₀ + w‖ := by
      dsimp only [N, v₀, w]; rw [hq_decomp, Matrix.mulVec_add, WithLp.toLp_add]
    rw [heq, abs_div, abs_of_pos (mul_pos hN_pos hn₀), ← hv₀]
    exact div_le_div_of_nonneg_right ((by simpa [hN_eq] using abs_norm_sub_norm_le v₀ (v₀ + w) :
      |‖v₀‖ - N| ≤ ‖w‖).trans (norm_mulVec_le_frobeniusNorm B r)) (mul_pos hN_pos hn₀).le
  have hstep_sq : ‖WithLp.toLp 2 (s₁ - α₀)‖ ^ 2 ≤
      (2 * frobeniusNorm B ^ 2 / (N ^ 2 * n₀ ^ 2)) * ‖WithLp.toLp 2 r‖ ^ 2 := by
    let A := (frobeniusNorm B * ‖WithLp.toLp 2 r‖ / (N * n₀)) ^ 2
    have hcoord (i : Fin (k + 1)) : ‖(WithLp.toLp 2 (s₁ - α₀)).ofLp i‖ ^ 2 ≤
        (if i = 0 then A else 0) + (r i / N) ^ 2 := by
      by_cases hi : i = 0
      · subst hi; simp only [↓reduceIte, r, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, add_zero, Real.norm_eq_abs]
        exact sq_le_sq₀ (abs_nonneg _) (div_nonneg (mul_nonneg (frobeniusNorm_nonneg B)
          (norm_nonneg _)) (mul_pos hN_pos hn₀).le) |>.mpr hg0_err
      · have hval : (s₁ - α₀) i = r i / N := by
          simp only [s₁, α₀, Pi.sub_apply, icaLatentStep_apply, icaCornerTarget_apply,
            Pi.single_eq_of_ne hi, mul_zero, sub_zero, r, hi, ↓reduceIte, inv_mul_eq_div]; rfl
        simp only [hi, ↓reduceIte, zero_add, Real.norm_eq_abs, sq_abs]
        exact le_of_eq (congrArg (· ^ 2) hval)
    have hr_sum : ∑ i : Fin (k + 1), (r i / N) ^ 2 = ‖WithLp.toLp 2 r‖ ^ 2 / N ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Finset.sum_div]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [Real.norm_eq_abs, sq_abs, div_pow]
    have hn_le := sq_le_sq₀ hn₀.le (frobeniusNorm_nonneg B) |>.mpr
      (norm_mulVec_single_le_frobeniusNorm B 0)
    have hN_ne : N ≠ 0 := hN_pos.ne'; have hn₀_ne : n₀ ≠ 0 := hn₀.ne'
    have h1 : ‖WithLp.toLp 2 (s₁ - α₀)‖ ^ 2 ≤ A + ‖WithLp.toLp 2 r‖ ^ 2 / N ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; refine (Finset.sum_le_sum fun i _ ↦ hcoord i).trans_eq ?_
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hr_sum]
    exact h1.trans ((show A + ‖WithLp.toLp 2 r‖ ^ 2 / N ^ 2 = ((frobeniusNorm B ^ 2 + n₀ ^ 2) /
      (N ^ 2 * n₀ ^ 2)) * ‖WithLp.toLp 2 r‖ ^ 2 by dsimp only [A]; field_simp).trans_le
        (by gcongr; linarith))
  have hquad : ‖WithLp.toLp 2 (s₁ - α₀)‖ ≤ ε * dist_y ^ 2 := by
    have h2_le : (2 : ℝ) ≤ (8 / 5) ^ 2 := by norm_num
    have hF_nn := frobeniusNorm_nonneg B
    have hstep_norm : ‖WithLp.toLp 2 (s₁ - α₀)‖ ≤
        (8 / 5) * (frobeniusNorm B / (N * n₀)) * ‖WithLp.toLp 2 r‖ :=
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (hstep_sq.trans ((show _ ≤
        ((8 / 5) ^ 2 * frobeniusNorm B ^ 2 / (N ^ 2 * n₀ ^ 2)) * ‖WithLp.toLp 2 r‖ ^ 2 by
          gcongr).trans_eq (by ring)))
    have hc3_le_eps : (frobeniusNorm B / n₀ ^ 2) * (c₃ / q₀) ≤ ε := by
      dsimp only [ε]; rw [icaLocalConvEps_def]; change (frobeniusNorm B / n₀ ^ 2) * (c₃ / q₀) ≤
        (frobeniusNorm B / n₀ ^ 2) * max (max ((c₃ + c₂ * n₀) / |q₀|) (c₂ ^ 2 / |q₀| ^ 2)) _
      rw [abs_of_pos hq₀_pos]; exact mul_le_mul_of_nonneg_left ((show c₃ / q₀ ≤ (c₃ + c₂ * n₀) / q₀
        by gcongr; linarith [mul_pos hc₂ hn₀]).trans ((le_max_left _ _).trans (le_max_left _ _)))
        (by positivity)
    have hq₀_ne : q₀ ≠ 0 := hq₀_pos.ne'; have hn₀_ne : n₀ ≠ 0 := hn₀.ne'
    calc ‖WithLp.toLp 2 (s₁ - α₀)‖ ≤ (4 / 5) * (frobeniusNorm B * c₃ / n₀) / N * dist_y ^ 2 :=
          (hstep_norm.trans (mul_le_mul_of_nonneg_left hr_norm (by positivity))).trans_eq (by ring)
      _ ≤ (4 / 5) * (frobeniusNorm B * c₃ / n₀) / ((4 / 5) * (q₀ * n₀)) * dist_y ^ 2 := by gcongr
      _ = ((frobeniusNorm B / n₀ ^ 2) * (c₃ / q₀)) * dist_y ^ 2 := by congr 1; field_simp
      _ ≤ ε * dist_y ^ 2 := mul_le_mul_of_nonneg_right hc3_le_eps (sq_nonneg _)
  exact ⟨hBq_ne, hquad, hquad.trans (by nlinarith [norm_nonneg (WithLp.toLp 2 (y - α₀))])⟩
/-- Latent-coordinate local convergence when `0 < icaLatentGrad d h 0 (icaCornerTarget B 0)`. -/
theorem icaLatentIter_local_convergence_pos
    (hq_pos : 0 < icaLatentGrad d h 0 (icaCornerTarget B 0)) {u₀ : Fin (k + 1) → ℝ}
    (hu₀ : ‖WithLp.toLp 2 u₀‖ = 1) (hinit : ‖WithLp.toLp 2 (B⁻¹ *ᵥ u₀ - icaCornerTarget B)‖ ≤ R)
    (hR : R ≤ min (c₂ / c₃) (1 / (5 * icaLocalConvEps B d h c₂ c₃))) (t : ℕ) :
    let α := icaLatentIter B d h (B⁻¹ *ᵥ u₀)
    ‖WithLp.toLp 2 (α (t + 1) - icaCornerTarget B)‖ ≤
        (1 / 2) * ‖WithLp.toLp 2 (α t - icaCornerTarget B)‖ ∧
      ‖WithLp.toLp 2 (α (t + 1) - icaCornerTarget B)‖ ≤
        icaLocalConvEps B d h c₂ c₃ * ‖WithLp.toLp 2 (α t - icaCornerTarget B)‖ ^ 2 ∧
      ‖WithLp.toLp 2 (α t - icaCornerTarget B)‖ ≤
        (1 / 2 : ℝ) ^ t * ‖WithLp.toLp 2 (B⁻¹ *ᵥ u₀ - icaCornerTarget B)‖ ∧
      ‖WithLp.toLp 2 (B *ᵥ α t)‖ = 1 := by
  intro α; let α₀ := icaCornerTarget B
  have hstep_at {y : Fin (k + 1) → ℝ} (hu : ‖WithLp.toLp 2 (B *ᵥ y)‖ = 1)
      (hy : ‖WithLp.toLp 2 (y - α₀)‖ ≤ R) := icaLatentStep_sub_icaCornerTarget_le hB d h c₂ c₃ R
    hc₂ hc₃ hq0 hq'0 hq_reg hq2 hq3 hq_pos (mem_Icc_of_norm_mulVec_eq_one hB hu) hy hR
  have hinv (n : ℕ) : ‖WithLp.toLp 2 (B *ᵥ α n)‖ = 1 ∧ ‖WithLp.toLp 2 (α n - α₀)‖ ≤
      (1 / 2 : ℝ) ^ n * ‖WithLp.toLp 2 (B⁻¹ *ᵥ u₀ - α₀)‖ := by
    induction n with
    | zero => exact ⟨by simp [α, mulVec_inv_mulVec hB, hu₀], by simp [α]⟩
    | succ n ih =>
      have hs := hstep_at ih.1 (ih.2.trans ((mul_le_of_le_one_left (norm_nonneg _)
        (pow_le_one₀ (by norm_num) (by norm_num))).trans hinit))
      rw [show α (n + 1) = icaLatentStep B d h (α n) from icaLatentIter_succ B d h _ n]
      exact ⟨norm_mulVec_icaLatentStep B d h hs.1,
        hs.2.2.trans ((mul_le_mul_of_nonneg_left ih.2 (by norm_num)).trans_eq (by ring))⟩
  obtain ⟨hunit_t, hgeom_t⟩ := hinv t; have hs := hstep_at hunit_t (hgeom_t.trans
    ((mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (by norm_num) (by norm_num))).trans hinit))
  rw [show α (t + 1) = icaLatentStep B d h (α t) from icaLatentIter_succ B d h _ t]
  exact ⟨hs.2.2, hs.2.1, hgeom_t, hunit_t⟩
/-- Latent local convergence up to sign for even scalar contrasts when `q_0(α*_0) ≠ 0`. -/
theorem icaLatentIter_local_convergence_up_to_sign (heven : ∀ i u, h i (-u) = h i u)
    (hq_ne : icaLatentGrad d h 0 (icaCornerTarget B 0) ≠ 0) {u₀ : Fin (k + 1) → ℝ}
    (hu₀ : ‖WithLp.toLp 2 u₀‖ = 1) (hinit : ‖WithLp.toLp 2 (B⁻¹ *ᵥ u₀ - icaCornerTarget B)‖ ≤ R)
    (hR : R ≤ min (c₂ / c₃) (1 / (5 * icaLocalConvEps B d h c₂ c₃))) (t : ℕ) :
    let α := icaLatentIter B d h (B⁻¹ *ᵥ u₀)
    let s : ℝ := if 0 < icaLatentGrad d h 0 (icaCornerTarget B 0) then 1 else -1
    ‖WithLp.toLp 2 (s ^ (t + 1) • α (t + 1) - icaCornerTarget B)‖ ≤
        (1 / 2) * ‖WithLp.toLp 2 (s ^ t • α t - icaCornerTarget B)‖ ∧
      ‖WithLp.toLp 2 (s ^ (t + 1) • α (t + 1) - icaCornerTarget B)‖ ≤
        icaLocalConvEps B d h c₂ c₃ * ‖WithLp.toLp 2 (s ^ t • α t - icaCornerTarget B)‖ ^ 2 ∧
      ‖WithLp.toLp 2 (s ^ t • α t - icaCornerTarget B)‖ ≤
        (1 / 2 : ℝ) ^ t * ‖WithLp.toLp 2 (B⁻¹ *ᵥ u₀ - icaCornerTarget B)‖ ∧
      ‖WithLp.toLp 2 (B *ᵥ α t)‖ = 1 := by
  intro α s; have hs_cases : s = 1 ∨ s = -1 := by dsimp only [s]; split_ifs <;> simp
  have hs_abs : |s| = 1 := by rcases hs_cases with hs | hs <;> simp [hs]
  let h' : Fin (k + 1) → ℝ → ℝ := fun i u ↦ s * h i u
  have hgrad' (i) : icaLatentGrad d h' i = fun x ↦ s * icaLatentGrad d h i x :=
    funext fun _ ↦ by simp [icaLatentGrad_def, h', deriv_const_mul_field]
  have hderiv1' (i x) : deriv (icaLatentGrad d h' i) x = s * deriv (icaLatentGrad d h i) x := by
    rw [hgrad' i, deriv_const_mul_field]
  have hderiv2' (i x) : iteratedDeriv 2 (icaLatentGrad d h' i) x =
      s * iteratedDeriv 2 (icaLatentGrad d h i) x := by rw [hgrad' i, iteratedDeriv_const_mul_field]
  have hq'_pos : 0 < icaLatentGrad d h' 0 (icaCornerTarget B 0) := by
    rw [hgrad' 0]; dsimp only [s]; split_ifs with hp; · linarith
    · linarith [lt_of_le_of_ne (not_lt.mp hp) hq_ne]
  have heps_eq : icaLocalConvEps B d h' c₂ c₃ = icaLocalConvEps B d h c₂ c₃ := by
    rw [icaLocalConvEps_def, icaLocalConvEps_def, hderiv1' 0, hgrad' 0]
    simp only [abs_mul, hs_abs, one_mul]
  have hstep_eq (y) : icaLatentStep B d h' y = s • icaLatentStep B d h y := by
    rw [icaLatentStep_def, icaLatentStep_def, show icaLatentVec d h' y = s • icaLatentVec d h y from
      funext fun i ↦ by simp [icaLatentVec_apply, hgrad' i], Matrix.mulVec_smul, WithLp.toLp_smul,
      norm_smul, Real.norm_eq_abs, hs_abs, one_mul, smul_comm]
  have hiter_eq (n : ℕ) : icaLatentIter B d h' (B⁻¹ *ᵥ u₀) n = s ^ n • α n := by
    induction n with
    | zero => simp [α]
    | succ n ih =>
      have hpow : s ^ n = 1 ∨ s ^ n = -1 := by
        rcases hs_cases with hs | hs; · simp [hs]
        · rw [hs]; exact neg_one_pow_eq_or ℝ n
      rw [icaLatentIter_succ, ih, hstep_eq, icaLatentStep_smul_sign_of_even B d heven hpow,
        smul_smul, mul_comm s (s ^ n), ← pow_succ]; rfl
  have hpos_thm := icaLatentIter_local_convergence_pos hB d h' c₂ c₃ R hc₂ hc₃
    (fun i hi ↦ by rw [hgrad' i]; simp [hq0 i hi]) (fun i hi ↦ by
      rw [hderiv1' i, hq'0 i hi, mul_zero]) (fun i x hx ↦ by
      rw [hgrad' i]; exact (hq_reg i x hx).const_smul s) (fun x hx ↦ by
      rw [hderiv1' 0, abs_mul, hs_abs, one_mul]; exact hq2 x hx) (fun i x hx ↦ by
      rw [hderiv2' i, abs_mul, hs_abs, one_mul]; exact hq3 i x hx)
    hq'_pos hu₀ hinit (heps_eq ▸ hR) t
  have hu' := hpos_thm.2.2.2; rw [hiter_eq t, Matrix.mulVec_smul, WithLp.toLp_smul, norm_smul,
    Real.norm_eq_abs, abs_pow, hs_abs, one_pow, one_mul] at hu'
  rw [← heps_eq, ← hiter_eq t, ← hiter_eq (t + 1)]
  exact ⟨hpos_thm.1, hpos_thm.2.1, hpos_thm.2.2.1, hu'⟩
end LatentConvergence
private lemma deriv_icaLatentGrad_zero_of_hasContrastProperties {k : ℕ} {Φ : Measure ℝ → ℝ}
    {𝓜 : Set (Measure ℝ)} (hΦ : HasContrastProperties Φ 𝓜) {μ : Measure ℝ} (hμ : μ ∈ 𝓜)
    (d : Fin k → ℝ) (i : Fin k) : icaLatentGrad d (fun _ ↦ scalarContrast Φ μ) i 0 = 0 ∧
      deriv (icaLatentGrad d (fun _ ↦ scalarContrast Φ μ) i) 0 = 0 := by
  refine ⟨by rw [icaLatentGrad_def, zero_div]; exact (hΦ.2.2.1 μ hμ).2.1, ?_⟩
  have hd2 : deriv (deriv (scalarContrast Φ μ)) 0 = 0 := by
    rw [← congr_fun (iteratedDeriv_two_eq _) 0]; exact (hΦ.2.2.1 μ hμ).2.2
  rw [show icaLatentGrad d (fun _ ↦ scalarContrast Φ μ) i =
    (deriv (scalarContrast Φ μ) <| (d i)⁻¹ * ·) from funext fun _ ↦ by
      rw [icaLatentGrad_def, div_eq_inv_mul], deriv_comp_mul_left, mul_zero, smul_eq_mul, hd2,
    mul_zero]
section ModelConvergence
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {k : ℕ}
  {B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ} {z g x : Ω → Fin (k + 1) → ℝ}
  {V : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ} {Φ : Measure ℝ → ℝ} {𝓜 : Set (Measure ℝ)}
  (hM : IsNoisyICAModel P B z g x V) (hΦ : HasContrastProperties Φ 𝓜)
  (hz𝓜 : ∀ i, P.map (fun ω ↦ z ω i) ∈ 𝓜) {d : Fin (k + 1) → ℝ} (hd : ∀ i, d i ≠ 0)
  (c₂ c₃ R : ℝ) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃)
  (hq'_ne : deriv (icaLatentGrad d (fun i ↦ scalarContrast Φ (P.map (fun ω ↦ z ω i))) 0)
    (icaCornerTarget B 0) ≠ 0)
  (hreg : ∀ i, ∀ t ∈ Set.Icc (-B⁻¹.l2OpNorm) B⁻¹.l2OpNorm,
    ContDiffAt ℝ 3 (scalarContrast Φ (P.map (fun ω ↦ z ω i))) (t / d i))
  (hq2 : ∀ t ∈ Set.Icc (-B⁻¹.l2OpNorm) B⁻¹.l2OpNorm,
    |deriv (icaLatentGrad d (fun j ↦ scalarContrast Φ (P.map (fun ω ↦ z ω j))) 0) t| ≤ c₂)
  (hq3 : ∀ i, ∀ t ∈ Set.Icc (-B⁻¹.l2OpNorm) B⁻¹.l2OpNorm,
    |iteratedDeriv 2 (icaLatentGrad d (fun j ↦ scalarContrast Φ (P.map (fun ω ↦ z ω j))) i) t| ≤ c₃)
  {u₀ : Fin (k + 1) → ℝ} (hu₀ : ‖WithLp.toLp 2 u₀‖ = 1)
  (hinit : ‖WithLp.toLp 2 (B⁻¹ *ᵥ u₀ - icaCornerTarget B)‖ ≤ R)
  (hR : R ≤ min (c₂ / c₃) (1 / (5 * icaLocalConvEps B d
    (fun i ↦ scalarContrast Φ (P.map (fun ω ↦ z ω i))) c₂ c₃)))
include hM hΦ hz𝓜 hd hc₂ hc₃ hq'_ne hreg hq2 hq3 hu₀ hinit hR
/-- Population noisy-ICA local convergence up to sign when `q_0(α*_0) ≠ 0` and `q_0'(α*_0) ≠ 0`. -/
theorem IsNoisyICAModel.local_convergence_up_to_sign
    (hq_ne : icaLatentGrad d (fun i ↦ scalarContrast Φ (P.map (fun ω ↦ z ω i))) 0
      (icaCornerTarget B 0) ≠ 0) (t : ℕ) :
    let h := fun i ↦ scalarContrast Φ (P.map (fun ω ↦ z ω i))
    let α := icaLatentIter B d h (B⁻¹ *ᵥ u₀)
    let u := icaObsIter (vecContrast Φ P x) (B * Matrix.diagonal d * Bᵀ) u₀
    let s : ℝ := if 0 < icaLatentGrad d h 0 (icaCornerTarget B 0) then 1 else -1
    ‖WithLp.toLp 2 (s ^ (t + 1) • α (t + 1) - icaCornerTarget B)‖ ≤
        (1 / 2) * ‖WithLp.toLp 2 (s ^ t • α t - icaCornerTarget B)‖ ∧
      ‖WithLp.toLp 2 (s ^ t • α t - icaCornerTarget B)‖ ≤
        (1 / 2 : ℝ) ^ t * ‖WithLp.toLp 2 (B⁻¹ *ᵥ u₀ - icaCornerTarget B)‖ ∧
      ‖WithLp.toLp 2 (s ^ t • u t - colNormalizeVec B 0)‖ ≤
        (1 / 2 : ℝ) ^ t * B.l2OpNorm * ‖WithLp.toLp 2 (B⁻¹ *ᵥ u₀ - icaCornerTarget B)‖ ∧
      (4 / 5) * |deriv (icaLatentGrad d h 0) (icaCornerTarget B 0)| ≤
        |deriv (icaLatentGrad d h 0) ((s ^ t • α t) 0)| := by
  intro h α u s; let α₀ := icaCornerTarget B
  have hzero i := deriv_icaLatentGrad_zero_of_hasContrastProperties hΦ (hz𝓜 i) d i
  have hq_reg i x (hx : x ∈ Set.Icc (-B⁻¹.l2OpNorm) B⁻¹.l2OpNorm) :=
    contDiffAt_icaLatentGrad_of_contDiffAt_three d h i (hreg i x hx)
  have hall (n) := icaLatentIter_local_convergence_up_to_sign hM.2.1 d h c₂ c₃ R hc₂ hc₃
    (fun i _ ↦ (hzero i).1) (fun i _ ↦ (hzero i).2) hq_reg hq2 hq3
    (fun i r ↦ hΦ.2.2.2.2 _ (hz𝓜 i) r) hq_ne hu₀ hinit hR n
  have hbox (n i) := mem_Icc_of_norm_mulVec_eq_one hM.2.1 (hall n).2.2.2 i
  have hu_eq : u t = B *ᵥ α t := hM.icaObsIter_eq_mulVec_icaLatentIter hΦ hz𝓜 hd u₀ t
    fun n _ i ↦ (hreg i (α n i) (hbox n i)).differentiableAt (by simp)
  have hs_abs : |s| = 1 := by
    have hs_c : s = 1 ∨ s = -1 := by dsimp only [s]; split_ifs <;> simp
    rcases hs_c with hs | hs <;> simp [hs]
  have hs_box0 : (s ^ t • α t) 0 ∈ Set.Icc (-B⁻¹.l2OpNorm) B⁻¹.l2OpNorm := by
    rw [Set.mem_Icc, ← abs_le, Pi.smul_apply, smul_eq_mul, abs_mul, abs_pow, hs_abs, one_pow,
      one_mul]; exact abs_le.mpr (hbox t 0)
  let ε := icaLocalConvEps B d h c₂ c₃; have hε_pos := icaLocalConvEps_pos hM.2.1 d h hc₂ hc₃ hq_ne
  have hR_eps : ε * R ≤ 1 / 5 := by
    linarith [(le_div_iff₀ (by positivity)).mp (hR.trans (min_le_right _ _))]
  have ht_R : ‖WithLp.toLp 2 (s ^ t • α t - α₀)‖ ≤ R := (hall t).2.2.1.trans
    ((mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (by norm_num) (by norm_num))).trans hinit)
  let q₀' := deriv (icaLatentGrad d h 0) (α₀ 0)
  have hmul := (mul_le_mul_of_nonneg_right (norm_mulVec_single_le_frobeniusNorm B 0) hc₃.le).trans
    (frobenius_c3_le_icaLocalConvEps hM.2.1 d h c₂ c₃ hq'_ne)
  have hc3_le : c₃ ≤ ε * |q₀'| :=
    le_of_mul_le_mul_right (by linarith) (col_norm_pos_of_isUnit hM.2.1 0)
  have hdiff : |deriv (icaLatentGrad d h 0) ((s ^ t • α t) 0) - q₀'| ≤ (1 / 5) * |q₀'| :=
    ((icaLatentGrad_sub_corner_bounds hM.2.1 d h (hq_reg 0) hq2 (hq3 0) hs_box0).2).trans
      ((mul_le_mul hc3_le ((abs_coord_le_norm_toLp (s ^ t • α t - α₀) 0).trans ht_R) (abs_nonneg _)
        (by positivity)).trans (by nlinarith [abs_nonneg q₀']))
  have htri := abs_add_le (deriv (icaLatentGrad d h 0) ((s ^ t • α t) 0))
    (q₀' - deriv (icaLatentGrad d h 0) ((s ^ t • α t) 0))
  rw [add_sub_cancel, abs_sub_comm] at htri; refine ⟨(hall t).1, (hall t).2.2.1, ?_, by linarith⟩
  rw [hu_eq, ← Matrix.mulVec_smul, ← mulVec_icaCornerTarget B, ← Matrix.mulVec_sub]
  exact (norm_mulVec_le_l2OpNorm B _).trans ((mul_le_mul_of_nonneg_left (hall t).2.2.1
    (Matrix.l2OpNorm_nonneg B)).trans_eq (by ring))
/-- Population noisy-ICA local convergence without sign alternation when `0 < q_0(α*_0)`. -/
theorem IsNoisyICAModel.local_convergence_pos
    (hq_pos : 0 < icaLatentGrad d (fun i ↦ scalarContrast Φ (P.map (fun ω ↦ z ω i))) 0
      (icaCornerTarget B 0)) (t : ℕ) :
    let h := fun i ↦ scalarContrast Φ (P.map (fun ω ↦ z ω i))
    let α := icaLatentIter B d h (B⁻¹ *ᵥ u₀)
    let u := icaObsIter (vecContrast Φ P x) (B * Matrix.diagonal d * Bᵀ) u₀
    ‖WithLp.toLp 2 (α (t + 1) - icaCornerTarget B)‖ ≤
        (1 / 2) * ‖WithLp.toLp 2 (α t - icaCornerTarget B)‖ ∧
      ‖WithLp.toLp 2 (α t - icaCornerTarget B)‖ ≤
        (1 / 2 : ℝ) ^ t * ‖WithLp.toLp 2 (B⁻¹ *ᵥ u₀ - icaCornerTarget B)‖ ∧
      ‖WithLp.toLp 2 (u t - colNormalizeVec B 0)‖ ≤
        (1 / 2 : ℝ) ^ t * B.l2OpNorm * ‖WithLp.toLp 2 (B⁻¹ *ᵥ u₀ - icaCornerTarget B)‖ ∧
      (4 / 5) * |deriv (icaLatentGrad d h 0) (icaCornerTarget B 0)| ≤
        |deriv (icaLatentGrad d h 0) (α t 0)| := by
  simpa only [ite_eq_left_iff.mpr fun h ↦ (h hq_pos).elim, one_pow, one_smul] using
    hM.local_convergence_up_to_sign hΦ hz𝓜 hd c₂ c₃ R hc₂ hc₃ hq'_ne hreg hq2 hq3 hu₀ hinit hR
      hq_pos.ne' t
/-- Population noisy-ICA local convergence under unit first-column normalization
`‖B *ᵥ e_0‖₂ = 1`, where `icaCornerTarget B = e_0` and `colNormalizeVec B 0 = fun i ↦ B i 0`
(`main_neurips.tex`, Theorem 4). -/
theorem IsNoisyICAModel.local_convergence_of_unit_col
    (hcol0 : ‖WithLp.toLp 2 (B *ᵥ Pi.single 0 1)‖ = 1)
    (hq_ne : icaLatentGrad d (fun i ↦ scalarContrast Φ (P.map (fun ω ↦ z ω i))) 0
      (icaCornerTarget B 0) ≠ 0) (t : ℕ) :
    let h := fun i ↦ scalarContrast Φ (P.map (fun ω ↦ z ω i))
    let α := icaLatentIter B d h (B⁻¹ *ᵥ u₀)
    let u := icaObsIter (vecContrast Φ P x) (B * Matrix.diagonal d * Bᵀ) u₀
    let s : ℝ := if 0 < icaLatentGrad d h 0 (icaCornerTarget B 0) then 1 else -1
    ‖WithLp.toLp 2 (s ^ (t + 1) • α (t + 1) - Pi.single 0 1)‖ ≤
        (1 / 2) * ‖WithLp.toLp 2 (s ^ t • α t - Pi.single 0 1)‖ ∧
      ‖WithLp.toLp 2 (s ^ t • α t - Pi.single 0 1)‖ ≤
        (1 / 2 : ℝ) ^ t * ‖WithLp.toLp 2 (B⁻¹ *ᵥ u₀ - Pi.single 0 1)‖ ∧
      ‖WithLp.toLp 2 (s ^ t • u t - fun i ↦ B i 0)‖ ≤
        (1 / 2 : ℝ) ^ t * B.l2OpNorm * ‖WithLp.toLp 2 (B⁻¹ *ᵥ u₀ - Pi.single 0 1)‖ := by
  have htarget : icaCornerTarget B = Pi.single 0 1 :=
    icaCornerTarget_eq_single_of_norm_eq_one hcol0
  have hcol_eq : colNormalizeVec B 0 = fun i ↦ B i 0 := by
    have hcol : B *ᵥ (Pi.single 0 (1 : ℝ) : Fin (k + 1) → ℝ) = fun i ↦ B i 0 := by
      ext i; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [colNormalizeVec_def, ← hcol, hcol0, inv_one, one_smul]
  obtain ⟨h1, h2, h3, _⟩ := hM.local_convergence_up_to_sign hΦ hz𝓜 hd c₂ c₃ R hc₂ hc₃ hq'_ne
    hreg hq2 hq3 hu₀ hinit hR hq_ne t
  rw [htarget] at h1 h2 h3 ⊢
  rw [hcol_eq] at h3
  exact ⟨h1, h2, h3⟩
end ModelConvergence
end RepairedLocalConvergence
section NonGaussianityRadiusRemark
/-- On any centered Gaussian `gaussianReal 0 v`, `icaLatentGrad` and its derivative vanish. -/
theorem HasContrastProperties.icaLatentGrad_gaussianReal_eq_zero {Φ : Measure ℝ → ℝ}
    {𝓜 : Set (Measure ℝ)} (hΦ : HasContrastProperties Φ 𝓜) {k : ℕ} (d : Fin k → ℝ) (v : ℝ≥0)
    (i : Fin k) (t : ℝ) : icaLatentGrad d (fun _ ↦ scalarContrast Φ (gaussianReal 0 v)) i t = 0 ∧
      deriv (icaLatentGrad d (fun _ ↦ scalarContrast Φ (gaussianReal 0 v)) i) t = 0 := by
  rw [show icaLatentGrad d (fun _ ↦ scalarContrast Φ (gaussianReal 0 v)) i = 0 from
    funext fun _ ↦ by rw [icaLatentGrad_def, funext (hΦ.scalarContrast_gaussianReal v)]; simp]; simp
/-- When `B` is invertible, `c₂, c₃ > 0`, and `q_0(α*_0), q_0'(α*_0) ≠ 0`, the radius is `> 0`. -/
theorem min_div_icaLocalConvEps_pos {k : ℕ} {B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ}
    (hB : IsUnit B) (d : Fin (k + 1) → ℝ) (h : Fin (k + 1) → ℝ → ℝ) {c₂ c₃ : ℝ}
    (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) (hq_ne : icaLatentGrad d h 0 (icaCornerTarget B 0) ≠ 0)
    (hq'_ne : deriv (icaLatentGrad d h 0) (icaCornerTarget B 0) ≠ 0) :
    0 < c₃ * ‖WithLp.toLp 2 (B *ᵥ Pi.single 0 1)‖ /
        |deriv (icaLatentGrad d h 0) (icaCornerTarget B 0)| ∧
      0 < min (c₂ / c₃) (1 / (5 * icaLocalConvEps B d h c₂ c₃)) := by
  have hn₀ := col_norm_pos_of_isUnit hB 0; have hq'_pos := abs_pos.mpr hq'_ne
  have hε_pos := icaLocalConvEps_pos hB d h hc₂ hc₃ hq_ne
  exact ⟨by positivity, lt_min (div_pos hc₂ hc₃) (by positivity)⟩
/-- Larger corner non-Gaussianity magnitudes `m₀, m₁` yield smaller `icaLocalConvEps`. -/
theorem icaLocalConvEps_le_of_le_abs {k : ℕ} (B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)
    (d : Fin (k + 1) → ℝ) (h : Fin (k + 1) → ℝ → ℝ) {c₂ c₃ m₀ m₁ : ℝ}
    (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃) (hm₀ : 0 < m₀) (hm₁ : 0 < m₁)
    (hq_ge : m₀ ≤ |icaLatentGrad d h 0 (icaCornerTarget B 0)|)
    (hq'_ge : m₁ ≤ |deriv (icaLatentGrad d h 0) (icaCornerTarget B 0)|) :
    icaLocalConvEps B d h c₂ c₃ ≤ (frobeniusNorm B / ‖WithLp.toLp 2 (B *ᵥ Pi.single 0 1)‖ ^ 2) *
      max (max ((c₃ + c₂ * ‖WithLp.toLp 2 (B *ᵥ Pi.single 0 1)‖) / m₀) (c₂ ^ 2 / m₀ ^ 2))
        (c₃ * ‖WithLp.toLp 2 (B *ᵥ Pi.single 0 1)‖ / m₁) := by
  rw [icaLocalConvEps_def]; have hn₀_nn : 0 ≤ ‖WithLp.toLp 2 (B *ᵥ Pi.single 0 1)‖ := norm_nonneg _
  exact mul_le_mul_of_nonneg_left (max_le_max (max_le_max
    (div_le_div_of_nonneg_left (by positivity) hm₀ hq_ge) (div_le_div_of_nonneg_left (sq_nonneg _)
      (sq_pos_of_pos hm₀) (sq_le_sq₀ hm₀.le (abs_nonneg _) |>.mpr hq_ge)))
    (div_le_div_of_nonneg_left (by positivity) hm₁ hq'_ge))
    (div_nonneg (frobeniusNorm_nonneg B) (sq_nonneg _))
end NonGaussianityRadiusRemark
section MaxRadiusCounterexampleAndWitness
private lemma norm_toLp_fin_two_sq (v : Fin 2 → ℝ) :
    ‖WithLp.toLp 2 v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
private lemma norm_toLp_fin_two_eq {v : Fin 2 → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : (v 0) ^ 2 + (v 1) ^ 2 = c ^ 2) : ‖WithLp.toLp 2 v‖ = c :=
  (sq_eq_sq₀ (norm_nonneg _) hc).mp (by rw [norm_toLp_fin_two_sq, h])
private lemma norm_toLp_fin_two_le {v : Fin 2 → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : (v 0) ^ 2 + (v 1) ^ 2 ≤ c ^ 2) : ‖WithLp.toLp 2 v‖ ≤ c :=
  (sq_le_sq₀ (norm_nonneg _) hc).mp (by rw [norm_toLp_fin_two_sq]; exact h)
private lemma norm_toLp_fin_two_ge {v : Fin 2 → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : c ^ 2 ≤ (v 0) ^ 2 + (v 1) ^ 2) : c ≤ ‖WithLp.toLp 2 v‖ :=
  (sq_le_sq₀ hc (norm_nonneg _)).mp (by rw [norm_toLp_fin_two_sq]; exact h)
private lemma frobeniusNorm_fin_two_le {A : Matrix (Fin 2) (Fin 2) ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : (A 0 0) ^ 2 + (A 0 1) ^ 2 + ((A 1 0) ^ 2 + (A 1 1) ^ 2) ≤ c ^ 2) : frobeniusNorm A ≤ c :=
  (sq_le_sq₀ (frobeniusNorm_nonneg _) hc).mp (by
    rw [frobeniusNorm_sq, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]; exact h)
private lemma diagonal_fin_two_mulVec (a b x y : ℝ) :
    Matrix.diagonal ![a, b] *ᵥ ![x, y] = ![a * x, b * y] := by
  ext i; fin_cases i <;> simp [Matrix.mulVec_diagonal]
private lemma isUnit_and_inv_eq {n : Type*} [Fintype n] [DecidableEq n] {B Binv : Matrix n n ℝ}
    (h1 : B * Binv = 1) (h2 : Binv * B = 1) : IsUnit B ∧ B⁻¹ = Binv :=
  ⟨⟨⟨B, Binv, h1, h2⟩, rfl⟩, Matrix.inv_eq_right_inv h1⟩
private lemma quartic_icaLatentGrad_spec {k : ℕ} (d : Fin k → ℝ) (h : Fin k → ℝ → ℝ) {a s L : ℝ}
    (hs : s ≠ 0) (hL : 0 ≤ L) (hd : ∀ i, d i = s) (hh : ∀ i, h i = fun u : ℝ ↦ a * u ^ 4)
    (i : Fin k) : (icaLatentGrad d h i = fun t : ℝ ↦ (4 * a / s ^ 3) * t ^ 3) ∧
      (deriv (icaLatentGrad d h i) = fun t : ℝ ↦ (12 * a / s ^ 3) * t ^ 2) ∧
      (iteratedDeriv 2 (icaLatentGrad d h i) = fun t : ℝ ↦ (24 * a / s ^ 3) * t) ∧
      (∀ t ∈ Set.Icc (-L) L, |icaLatentGrad d h i t| ≤ |4 * a / s ^ 3| * L ^ 3 ∧
        |deriv (icaLatentGrad d h i) t| ≤ |12 * a / s ^ 3| * L ^ 2 ∧
        |iteratedDeriv 2 (icaLatentGrad d h i) t| ≤ |24 * a / s ^ 3| * L) := by
  have hd0 : deriv (fun u : ℝ ↦ a * u ^ 4) = fun u ↦ (4 * a) * u ^ 3 :=
    funext fun u ↦ by rw [((hasDerivAt_pow 4 u).const_mul a).deriv]; ring
  have hq : icaLatentGrad d h i = fun t : ℝ ↦ (4 * a / s ^ 3) * t ^ 3 :=
    funext fun t ↦ by rw [icaLatentGrad_def, hh i, hd i, hd0]; field_simp
  have hd1 : deriv (icaLatentGrad d h i) = fun t : ℝ ↦ (12 * a / s ^ 3) * t ^ 2 :=
    funext fun t ↦ by rw [hq, ((hasDerivAt_pow 3 t).const_mul (4 * a / s ^ 3)).deriv]; ring
  have hd2 : iteratedDeriv 2 (icaLatentGrad d h i) = fun t : ℝ ↦ (24 * a / s ^ 3) * t := funext
    fun t ↦ by
      rw [iteratedDeriv_two_eq, hd1, ((hasDerivAt_pow 2 t).const_mul (12 * a / s ^ 3)).deriv]; ring
  refine ⟨hq, hd1, hd2, fun t ht ↦ ?_⟩; have ht1 : |t| ≤ L := abs_le.mpr ht
  have ht2 : |t| ^ 2 ≤ L ^ 2 := sq_le_sq₀ (abs_nonneg t) hL |>.mpr ht1
  have ht3 : |t| ^ 3 ≤ L ^ 3 := by
    simpa [pow_succ] using mul_le_mul ht2 ht1 (abs_nonneg t) (sq_nonneg L)
  rw [hd2, hd1, hq]; simp only [abs_mul, abs_pow]; exact ⟨mul_le_mul_of_nonneg_left ht3
    (abs_nonneg _), mul_le_mul_of_nonneg_left ht2 (abs_nonneg _), mul_le_mul_of_nonneg_left ht1
      (abs_nonneg _)⟩
private lemma twoSource_kurtosis_setup {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {B V : Matrix (Fin 2) (Fin 2) ℝ} (hB : IsUnit B) (hV : V.PosSemidef)
    (h0 : 0 ∈ interior (integrableExpSet id μ)) (hmean : ∫ s, s ∂μ = 0)
    (hκ : cumulant id 4 μ ≠ 0) : let P := noisyICAMeasure (fun _ : Fin 2 ↦ μ) V
    IsNoisyICAModel P B noisyICASource noisyICANoise (noisyICAObs B) V ∧
      HasContrastProperties (evenCumulantFunctional 2) (evenCumulantDomain 2) ∧
      (∀ i, P.map (fun ω ↦ noisyICASource ω i) ∈ evenCumulantDomain 2) ∧
      (∀ i, scalarContrast (evenCumulantFunctional 2) (P.map (fun ω ↦ noisyICASource ω i)) =
        fun u : ℝ ↦ cumulant id 4 μ * u ^ 4) := by
  refine ⟨isNoisyICAModel_noisyICAMeasure _ hB hV
    (fun _ ↦ by simpa using memLp_of_mem_interior_integrableExpSet h0 (2 : ℝ≥0)) (fun _ ↦ hmean)
    (fun _ m v heq ↦ hκ (by rw [heq, cumulant_id_gaussianReal_of_three_le m v (by omega)])),
    hasContrastProperties_evenCumulantFunctional (by omega), fun i ↦ by
      rw [map_noisyICASource_eval _ V i]
      exact mem_evenCumulantDomain_of_zero_mem_interior h0 hmean, fun i ↦ funext fun u ↦ by
      rw [map_noisyICASource_eval _ V i, scalarContrast_evenCumulantFunctional 2 h0 u]; ring⟩
private noncomputable def threePointKurtosisMeasure : Measure ℝ :=
  ENNReal.ofReal (1 / 12 : ℝ) • Measure.dirac (-2 : ℝ) + ENNReal.ofReal (5 / 6 : ℝ) •
    Measure.dirac (0 : ℝ) + ENNReal.ofReal (1 / 12 : ℝ) • Measure.dirac (2 : ℝ)
private lemma isProbabilityMeasure_threePointKurtosisMeasure :
    IsProbabilityMeasure threePointKurtosisMeasure := ⟨by
  simp only [threePointKurtosisMeasure, add_apply, FunLike.coe_smul, Pi.smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
    mul_one]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]; norm_num⟩
private lemma integrable_threePointKurtosisMeasure {E : Type*} [NormedAddCommGroup E] (f : ℝ → E) :
    Integrable f threePointKurtosisMeasure :=
  (((integrable_dirac (a := (-2 : ℝ)) (f := f) (by simp)).smul_measure
    ENNReal.ofReal_ne_top).add_measure ((integrable_dirac (a := (0 : ℝ)) (f := f)
      (by simp)).smul_measure ENNReal.ofReal_ne_top)).add_measure
    ((integrable_dirac (a := (2 : ℝ)) (f := f) (by simp)).smul_measure ENNReal.ofReal_ne_top)
private lemma integral_threePointKurtosisMeasure (f : ℝ → ℝ) : ∫ s, f s ∂threePointKurtosisMeasure =
      (1 / 12 : ℝ) * f (-2) + (5 / 6 : ℝ) * f 0 + (1 / 12 : ℝ) * f 2 := by
  let m (c a : ℝ) := (integrable_dirac (a := a) (f := f) (by simp)).smul_measure
    (c := ENNReal.ofReal c) ENNReal.ofReal_ne_top
  rw [threePointKurtosisMeasure, integral_add_measure ((m (1 / 12) (-2)).add_measure (m (5 / 6) 0))
    (m (1 / 12) 2), integral_add_measure (m (1 / 12) (-2)) (m (5 / 6) 0), integral_smul_measure,
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]
  simp only [smul_eq_mul]
private lemma zero_mem_interior_threePointKurtosisMeasure :
    (0 : ℝ) ∈ interior (integrableExpSet id threePointKurtosisMeasure) := by
  have huniv : integrableExpSet id threePointKurtosisMeasure = Set.univ :=
    Set.eq_univ_of_forall fun _ ↦ integrable_threePointKurtosisMeasure _
  rw [huniv, interior_univ]; trivial
private lemma cumulant_four_threePointKurtosisMeasure :
    cumulant id 4 threePointKurtosisMeasure = 4 / 3 := by
  have := isProbabilityMeasure_threePointKurtosisMeasure
  have hmean : ∫ s : ℝ, s ∂threePointKurtosisMeasure = 0 := by
    rw [integral_threePointKurtosisMeasure]; norm_num
  rw [cumulant_four_eq_centralMoment zero_mem_interior_threePointKurtosisMeasure]
  simp only [centralMoment, id_eq, hmean, Pi.pow_apply, Pi.sub_apply, sub_zero,
    integral_threePointKurtosisMeasure]; norm_num
/-- Two-source noisy-ICA counterexample refuting the literal `max` radius condition
`R ≤ max (c₂ / c₃) (1 / (5 * icaLocalConvEps B d h c₂ c₃))` with unit first-column target,
positive corner derivative, exact Hessian factorization, and attained suprema `c₁, c₂, c₃`. -/
theorem local_convergence_max_radius_counterexample :
    ∃ (P : Measure ((Fin 2 → ℝ) × EuclideanSpace ℝ (Fin 2))) (B V : Matrix (Fin 2) (Fin 2) ℝ)
      (z g x : ((Fin 2 → ℝ) × EuclideanSpace ℝ (Fin 2)) → Fin 2 → ℝ) (Φ : Measure ℝ → ℝ)
      (𝓜 : Set (Measure ℝ)) (d w₀ u₀ : Fin 2 → ℝ) (c₁ c₂ c₃ R : ℝ),
      let h := fun i ↦ scalarContrast Φ (P.map (fun ω ↦ z ω i))
      let α := icaLatentIter B d h (B⁻¹ *ᵥ u₀)
      IsNoisyICAModel P B z g x V ∧ HasContrastProperties Φ 𝓜 ∧ (∀ i, P.map (fun ω ↦ z ω i) ∈ 𝓜) ∧
      (∀ i, d i ≠ 0) ∧ hessianMat (vecContrast Φ P x) w₀ = B * Matrix.diagonal d * Bᵀ ∧
      icaCornerTarget B = Pi.single 0 1 ∧ 0 < icaLatentGrad d h 0 (icaCornerTarget B 0) ∧
      deriv (icaLatentGrad d h 0) (icaCornerTarget B 0) ≠ 0 ∧ 0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧
      (∀ i, ∀ t ∈ Set.Icc (-B⁻¹.l2OpNorm) B⁻¹.l2OpNorm, |icaLatentGrad d h i t| ≤ c₁ ∧
        |deriv (icaLatentGrad d h i) t| ≤ c₂ ∧ |iteratedDeriv 2 (icaLatentGrad d h i) t| ≤ c₃) ∧
      |icaLatentGrad d h 0 B⁻¹.l2OpNorm| = c₁ ∧ |deriv (icaLatentGrad d h 0) B⁻¹.l2OpNorm| = c₂ ∧
      |iteratedDeriv 2 (icaLatentGrad d h 0) B⁻¹.l2OpNorm| = c₃ ∧ ‖WithLp.toLp 2 u₀‖ = 1 ∧
      ‖WithLp.toLp 2 (B⁻¹ *ᵥ u₀ - Pi.single 0 1)‖ ≤ R ∧
      R ≤ max (c₂ / c₃) (1 / (5 * icaLocalConvEps B d h c₂ c₃)) ∧
      (1 / 2) * ‖WithLp.toLp 2 (α 1 - Pi.single 0 1)‖ < ‖WithLp.toLp 2 (α 2 - Pi.single 0 1)‖ := by
  have := isProbabilityMeasure_threePointKurtosisMeasure; let e₀ : Fin 2 → ℝ := Pi.single 0 1
  let B := Matrix.diagonal ![(1 : ℝ), 1 / 10]; let Binv := Matrix.diagonal ![(1 : ℝ), 10]
  let V : Matrix (Fin 2) (Fin 2) ℝ := 0; let d : Fin 2 → ℝ := ![(1 : ℝ), 1]
  let P := noisyICAMeasure (fun _ : Fin 2 ↦ threePointKurtosisMeasure) V
  let w₀ : Fin 2 → ℝ := ![(1 / 4 : ℝ), 5 / 2]; let u₀ : Fin 2 → ℝ := ![(24 / 25 : ℝ), 7 / 25]
  obtain ⟨hB, hB_inv_eq⟩ := isUnit_and_inv_eq (B := B) (Binv := Binv) (by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B, Binv]) (by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B, Binv])
  obtain ⟨hM, hΦ, hz𝓜, hh_raw⟩ := twoSource_kurtosis_setup hB Matrix.PosSemidef.zero
    zero_mem_interior_threePointKurtosisMeasure (by
      rw [integral_threePointKurtosisMeasure]; norm_num) (by
      rw [cumulant_four_threePointKurtosisMeasure]; norm_num)
  let h := fun i : Fin 2 ↦ scalarContrast (evenCumulantFunctional 2)
    (P.map (fun ω ↦ noisyICASource ω i))
  have hh_eq (i : Fin 2) : h i = fun u : ℝ ↦ (4 / 3 : ℝ) * u ^ 4 := by
    simpa only [h, cumulant_four_threePointKurtosisMeasure] using hh_raw i
  have hd_one (i : Fin 2) : d i = 1 := by fin_cases i <;> rfl
  have hq_spec := quartic_icaLatentGrad_spec d h (L := 10) one_ne_zero (by positivity) hd_one hh_eq
  have hhess : hessianMat (vecContrast (evenCumulantFunctional 2) P (noisyICAObs B)) w₀ =
      B * Matrix.diagonal d * Bᵀ := by
    rw [hM.hessianMat_vecContrast_eq hΦ hz𝓜 fun l ↦ by
      change ContDiffAt ℝ 2 (h l) _; rw [hh_eq l]; fun_prop]
    congr 1; congr 1; apply congrArg Matrix.diagonal; ext l
    have hBw : (Bᵀ *ᵥ w₀) l = 1 / 4 := by
      fin_cases l <;> norm_num [B, w₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have h1eq : deriv (h l) = icaLatentGrad d h l :=
      funext fun _ ↦ by rw [icaLatentGrad_def, hd_one l, div_one]
    change iteratedDeriv 2 (h l) ((Bᵀ *ᵥ w₀) l) = d l
    rw [hBw, iteratedDeriv_two_eq, h1eq, (hq_spec l).2.1, hd_one l]; norm_num
  have hn₀ := norm_toLp_fin_two_eq (v := B *ᵥ e₀) zero_le_one
    (by simp [B, e₀, Matrix.mulVec_diagonal])
  have hcorner : icaCornerTarget B = e₀ := by rw [icaCornerTarget_def, hn₀, inv_one, one_smul]
  have hopnorm : B⁻¹.l2OpNorm = 10 := by
    rw [hB_inv_eq]; refine le_antisymm (ContinuousLinearMap.opNorm_le_bound Binv.toEuclideanRectCLM
      (by positivity) fun x ↦ (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_) ?_
    · change ‖WithLp.toLp 2 (Binv *ᵥ x.ofLp)‖ ^ 2 ≤ (10 * ‖x‖) ^ 2
      rw [norm_toLp_fin_two_sq, mul_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Binv, Matrix.mulVec_diagonal, Matrix.cons_val_zero, Matrix.cons_val_one,
        Real.norm_eq_abs, sq_abs]; nlinarith [sq_nonneg (x.ofLp 0), sq_nonneg (x.ofLp 1)]
    · have hle := Binv.toEuclideanRectCLM.le_opNorm (WithLp.toLp 2 ![(0 : ℝ), 1])
      have hBe1 : ‖Binv.toEuclideanRectCLM (WithLp.toLp 2 ![(0 : ℝ), 1])‖ = 10 :=
        norm_toLp_fin_two_eq (v := Binv *ᵥ ![(0 : ℝ), 1]) (by positivity)
          (by rw [diagonal_fin_two_mulVec]; norm_num)
      rwa [hBe1, norm_toLp_fin_two_eq zero_le_one (by simp), mul_one] at hle
  have hu₀_norm := norm_toLp_fin_two_eq (v := u₀) zero_le_one (by simp [u₀]; norm_num)
  have hinit : ‖WithLp.toLp 2 (B⁻¹ *ᵥ u₀ - e₀)‖ ≤ 3 := norm_toLp_fin_two_le
    (by positivity) (by rw [hB_inv_eq]; simp [Binv, u₀, e₀, Matrix.mulVec_diagonal]; norm_num)
  have hstep_homog {c : ℝ} (hc : 0 < c) (v : Fin 2 → ℝ) : icaLatentStep B d h (c • v) =
      (‖WithLp.toLp 2 (B *ᵥ fun i ↦ (v i) ^ 3)‖)⁻¹ • (fun i ↦ (v i) ^ 3) := by
    have hs : 0 < (16 / 3 : ℝ) * c ^ 3 := by positivity
    rw [icaLatentStep_def, show icaLatentVec d h (c • v) = ((16 / 3 : ℝ) * c ^ 3) •
      (fun i ↦ (v i) ^ 3) from funext fun i ↦ by
        simp only [icaLatentVec_apply, (hq_spec i).1, Pi.smul_apply, smul_eq_mul]; ring,
      Matrix.mulVec_smul, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hs, mul_inv,
      smul_smul, mul_right_comm, inv_mul_cancel₀ hs.ne', one_mul]
  let α := icaLatentIter B d h (B⁻¹ *ᵥ u₀); let v₁ : Fin 2 → ℝ := ![(12 : ℝ) ^ 3, 35 ^ 3]
  let v₂ : Fin 2 → ℝ := ![(12 : ℝ) ^ 9, 35 ^ 9]; let N₁ := ‖WithLp.toLp 2 (B *ᵥ v₁)‖
  let N₂ := ‖WithLp.toLp 2 (B *ᵥ v₂)‖; have hα0 : α 0 = (2 / 25 : ℝ) • ![(12 : ℝ), 35] := by
    change B⁻¹ *ᵥ u₀ = _; rw [hB_inv_eq]; ext i
    fin_cases i <;> (simp [Binv, u₀, Matrix.mulVec_diagonal]; norm_num)
  have hα1 : α 1 = N₁⁻¹ • v₁ := by
    rw [show α 1 = icaLatentStep B d h (α 0) from rfl, hα0, hstep_homog (by positivity)]
    have hv03 : (fun i : Fin 2 ↦ (![(12 : ℝ), 35] i) ^ 3) = v₁ := by
      ext i; fin_cases i <;> simp [v₁]
    simp only [hv03, N₁]
  have hN₁_gt : 4600 ≤ N₁ := norm_toLp_fin_two_ge (by positivity) (by
    rw [show B *ᵥ v₁ = ![1 * (12 : ℝ) ^ 3, (1 / 10) * 35 ^ 3] from
      diagonal_fin_two_mulVec _ _ _ _]; norm_num)
  have hN₁_pos : 0 < N₁ := by linarith
  have hα2 : α 2 = N₂⁻¹ • v₂ := by
    rw [show α 2 = icaLatentStep B d h (α 1) from rfl, hα1, hstep_homog (inv_pos.mpr hN₁_pos)]
    have hv13 : (fun i : Fin 2 ↦ (v₁ i) ^ 3) = v₂ := by
      ext i; fin_cases i <;> simp [v₁, v₂] <;> ring
    simp only [hv13, N₂]
  have hp1 : e₀ 1 = 0 := Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0) (1 : ℝ)
  have hα1_le : ‖WithLp.toLp 2 (α 1 - e₀)‖ ≤ 11 := by
    refine norm_toLp_fin_two_le (by positivity) ?_; rw [hα1]
    simp only [e₀, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, hp1, sub_zero, v₁,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have h0_lo : 0 ≤ N₁⁻¹ * 12 ^ 3 := by positivity
    have h0_hi : N₁⁻¹ * 12 ^ 3 ≤ 1 := (inv_mul_le_iff₀ hN₁_pos).mpr (by linarith)
    have h1_hi : N₁⁻¹ * 35 ^ 3 ≤ 10 := (inv_mul_le_iff₀ hN₁_pos).mpr (by linarith)
    nlinarith [(sq_le_sq₀ (by positivity) (by positivity)).mpr h1_hi]
  have hBv₂ : B *ᵥ v₂ = ![1 * (12 : ℝ) ^ 9, (1 / 10) * 35 ^ 9] := diagonal_fin_two_mulVec _ _ _ _
  have hN₂_le : N₂ ≤ (35 : ℝ) ^ 9 / 9 :=
    norm_toLp_fin_two_le (by positivity) (by rw [hBv₂]; norm_num)
  have hN₂_pos : 0 < N₂ :=
    lt_of_lt_of_le zero_lt_one (norm_toLp_fin_two_ge zero_le_one (by rw [hBv₂]; norm_num))
  have hα2_ge : 9 ≤ ‖WithLp.toLp 2 (α 2 - e₀)‖ := by
    refine (?_ : (9 : ℝ) ≤ |α 2 1 - e₀ 1|).trans (abs_coord_le_norm_toLp (α 2 - e₀) 1)
    rw [hp1, sub_zero, hα2, show (N₂⁻¹ • v₂) 1 = (35 : ℝ) ^ 9 / N₂ by simp [v₂, div_eq_inv_mul],
      abs_of_pos (div_pos (by positivity) hN₂_pos), le_div_iff₀ hN₂_pos]; linarith
  refine ⟨P, B, V, noisyICASource, noisyICANoise, noisyICAObs B, evenCumulantFunctional 2,
    evenCumulantDomain 2, d, w₀, u₀, 16000 / 3, 1600, 320, 3, hM, hΦ, hz𝓜,
    fun i ↦ by rw [hd_one i]; exact one_ne_zero, hhess, hcorner,
    by rw [(hq_spec 0).1, hcorner]; simp [e₀], by rw [(hq_spec 0).2.1, hcorner]; simp [e₀],
    by norm_num, by norm_num, by norm_num, fun i t ht ↦ ?_,
    by rw [hopnorm, (hq_spec 0).1]; norm_num, by rw [hopnorm, (hq_spec 0).2.1]; norm_num,
    by rw [hopnorm, (hq_spec 0).2.2.1]; norm_num, hu₀_norm, hinit,
    le_trans (by norm_num : (3 : ℝ) ≤ 1600 / 320) (le_max_left _ _), by linarith⟩
  rw [hopnorm] at ht; obtain ⟨hb0, hb1, hb2⟩ := (hq_spec i).2.2.2 t ht
  exact ⟨hb0.trans_eq (by norm_num), hb1.trans_eq (by norm_num), hb2.trans_eq (by norm_num)⟩
/-- Concrete non-diagonal two-source noisy Rademacher ICA witness with positive-definite Gaussian
noise `V = 1` and `‖B *ᵥ Pi.single 0 1‖₂ = 2 ≠ 1`, satisfying `local_convergence_up_to_sign`. -/
theorem rademacher_local_convergence_witness :
    ∃ (P : Measure ((Fin 2 → ℝ) × EuclideanSpace ℝ (Fin 2))) (B V : Matrix (Fin 2) (Fin 2) ℝ)
      (z g x : ((Fin 2 → ℝ) × EuclideanSpace ℝ (Fin 2)) → Fin 2 → ℝ) (Φ : Measure ℝ → ℝ)
      (𝓜 : Set (Measure ℝ)) (d u₀ : Fin 2 → ℝ) (c₂ c₃ R : ℝ),
      let h := fun i ↦ scalarContrast Φ (P.map (fun ω ↦ z ω i))
      IsNoisyICAModel P B z g x V ∧ V.PosDef ∧ B 0 1 ≠ 0 ∧ HasContrastProperties Φ 𝓜 ∧
      (∀ i, P.map (fun ω ↦ z ω i) ∈ 𝓜) ∧ (∀ i, d i ≠ 0) ∧ 0 < c₂ ∧ 0 < c₃ ∧ 0 < R ∧
      icaLatentGrad d h 0 (icaCornerTarget B 0) ≠ 0 ∧
      deriv (icaLatentGrad d h 0) (icaCornerTarget B 0) ≠ 0 ∧ ‖WithLp.toLp 2 u₀‖ = 1 ∧
      B⁻¹ *ᵥ u₀ ≠ icaCornerTarget B ∧ ‖WithLp.toLp 2 (B⁻¹ *ᵥ u₀ - icaCornerTarget B)‖ ≤ R ∧
      R ≤ min (c₂ / c₃) (1 / (5 * icaLocalConvEps B d h c₂ c₃)) ∧ ∀ t : ℕ,
        let u := icaObsIter (vecContrast Φ P x) (B * Matrix.diagonal d * Bᵀ) u₀
        let s : ℝ := if 0 < icaLatentGrad d h 0 (icaCornerTarget B 0) then 1 else -1
        ‖WithLp.toLp 2 (s ^ t • u t - colNormalizeVec B 0)‖ ≤
          (1 / 2 : ℝ) ^ t * B.l2OpNorm * ‖WithLp.toLp 2 (B⁻¹ *ᵥ u₀ - icaCornerTarget B)‖ := by
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(2 : ℝ), 1], ![0, 1]]; let M : ℝ := 10 ^ 10
  let Binv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 / 2 : ℝ), -1 / 2], ![0, 1]]
  let V : Matrix (Fin 2) (Fin 2) ℝ := 1; let d : Fin 2 → ℝ := ![(-24 : ℝ), -24]
  let P := noisyICAMeasure (fun _ : Fin 2 ↦ TauCeti.Probability.rademacherMeasure) V
  let u₀ : Fin 2 → ℝ := ![(M ^ 2 - 1) / (M ^ 2 + 1), (2 * M) / (M ^ 2 + 1)]
  obtain ⟨hB, hB_inv_eq⟩ := isUnit_and_inv_eq (B := B) (Binv := Binv) (by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [B, Binv, Matrix.mul_apply, Fin.sum_univ_two])
    (by ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [B, Binv, Matrix.mul_apply, Fin.sum_univ_two])
  obtain ⟨hM, hΦ, hz𝓜, hh_raw⟩ := twoSource_kurtosis_setup hB Matrix.PosDef.one.posSemidef
    zero_mem_interior_integrableExpSet_rademacherMeasure
    TauCeti.Probability.integral_id_rademacherMeasure
    (by rw [cumulant_id_rademacherMeasure_four]; norm_num)
  let h := fun i : Fin 2 ↦ scalarContrast (evenCumulantFunctional 2)
    (P.map (fun ω ↦ noisyICASource ω i))
  have hh_eq (i : Fin 2) : h i = fun u : ℝ ↦ (-2 : ℝ) * u ^ 4 := by
    simpa only [h, cumulant_id_rademacherMeasure_four] using hh_raw i
  have hq_spec := quartic_icaLatentGrad_spec d h (L := 2) (by norm_num : (-24 : ℝ) ≠ 0)
    (by positivity) (fun i ↦ by fin_cases i <;> rfl) hh_eq
  have hn₀ := norm_toLp_fin_two_eq (v := B *ᵥ (Pi.single 0 1 : Fin 2 → ℝ)) (c := 2) (by positivity)
    (by simp [B, Matrix.mulVec, dotProduct, Fin.sum_univ_two])
  have hcorner0 : icaCornerTarget B 0 = 1 / 2 := by rw [icaCornerTarget_apply, hn₀]; norm_num
  have hcorner1 : icaCornerTarget B 1 = 0 := by
    rw [icaCornerTarget_apply, Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), mul_zero]
  have hopnorm_le : B⁻¹.l2OpNorm ≤ 2 := (l2OpNorm_le_frobeniusNorm B⁻¹).trans
    (hB_inv_eq ▸ frobeniusNorm_fin_two_le (by positivity) (by norm_num [Binv]))
  have hfrob_B_le := frobeniusNorm_fin_two_le (A := B) (c := 3) (by positivity) (by norm_num [B])
  have hq_ne : icaLatentGrad d h 0 (icaCornerTarget B 0) ≠ 0 := by
    rw [(hq_spec 0).1, hcorner0]; norm_num
  have hq'_ne : deriv (icaLatentGrad d h 0) (icaCornerTarget B 0) ≠ 0 := by
    rw [(hq_spec 0).2.1, hcorner0]; norm_num
  have heps_le : icaLocalConvEps B d h 1 1 ≤ 2 * 10 ^ 8 := by
    rw [icaLocalConvEps_def, hn₀, (hq_spec 0).2.1, (hq_spec 0).1, hcorner0,
      show max (max (((1 : ℝ) + 1 * 2) / |(4 * (-2 : ℝ) / (-24) ^ 3) * (1 / 2) ^ 3|)
        (1 ^ 2 / |(4 * (-2 : ℝ) / (-24) ^ 3) * (1 / 2) ^ 3| ^ 2))
        (1 * 2 / |(12 * (-2 : ℝ) / (-24) ^ 3) * (1 / 2) ^ 2|) = 191102976 by norm_num]
    linarith [hfrob_B_le]
  have hR_bound : (1 / 10 ^ 9 : ℝ) ≤ min (1 / 1) (1 / (5 * icaLocalConvEps B d h 1 1)) := by
    have hε_pos := icaLocalConvEps_pos hB d h zero_lt_one zero_lt_one hq_ne
    exact le_min (by norm_num) ((le_div_iff₀ (by positivity)).mpr (by linarith))
  have hu₀_norm := norm_toLp_fin_two_eq (v := u₀) zero_le_one (by simp [u₀, M]; norm_num)
  have hu₀_ne : B⁻¹ *ᵥ u₀ ≠ icaCornerTarget B := fun heq ↦ by
    have h1 := congr_fun heq 1; rw [hB_inv_eq, hcorner1] at h1
    simp [Binv, u₀, M, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h1; norm_num at h1
  have hinit : ‖WithLp.toLp 2 (B⁻¹ *ᵥ u₀ - icaCornerTarget B)‖ ≤ 1 / 10 ^ 9 := norm_toLp_fin_two_le
    (by positivity) (by rw [hB_inv_eq, Pi.sub_apply, Pi.sub_apply, hcorner0, hcorner1]; simp [Binv,
      u₀, M, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num)
  have hd_ne (i : Fin 2) : d i ≠ 0 := by fin_cases i <;> norm_num [d]
  refine ⟨P, B, V, noisyICASource, noisyICANoise, noisyICAObs B, evenCumulantFunctional 2,
    evenCumulantDomain 2, d, u₀, 1, 1, 1 / 10 ^ 9, hM, Matrix.PosDef.one, by simp [B], hΦ, hz𝓜,
    hd_ne, zero_lt_one, zero_lt_one, by positivity, hq_ne, hq'_ne, hu₀_norm, hu₀_ne, hinit,
    hR_bound, fun t ↦ (hM.local_convergence_up_to_sign hΦ hz𝓜 hd_ne 1 1 (1 / 10 ^ 9) zero_lt_one
      zero_lt_one hq'_ne (fun i s _ ↦ by change ContDiffAt ℝ 3 (h i) _; rw [hh_eq i]; fun_prop)
      (fun s hs ↦ ((hq_spec 0).2.2.2 s ⟨by linarith [hs.1], hs.2.trans hopnorm_le⟩).2.1.trans
        (by norm_num)) (fun i s hs ↦ ((hq_spec i).2.2.2 s ⟨by linarith [hs.1],
          hs.2.trans hopnorm_le⟩).2.2.trans (by norm_num)) hu₀_norm hinit hR_bound hq_ne t).2.2.1⟩
end MaxRadiusCounterexampleAndWitness
end Papers.arxiv_2401_08468
