module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathias Oster, Luca Saluzzi, and Tizian
   Wenzel, "A comparison study of supervised learning techniques for the approximation of high
   dimensional functions and feedback control", arXiv:2402.01402 (v1, 2024-02-02),
   https://arxiv.org/abs/2402.01402. Original paper copyright (c) 2024 Mathias Oster, Luca Saluzzi,
   and Tizian Wenzel, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (Section 5 of CC BY 4.0; see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Analysis.PositiveDefinite.HilbertKernelRidge
public import Papers.arxiv_2402_01402.KernelRKHS

/-!
# Empirical MSE and Tikhonov-Regularized Kernel Representer Theorems

Lean 4 formalization of empirical mean-squared error, unregularized
orthogonal projection representer optimality, unique minimum-norm kernel interpolation, and the
Tikhonov-regularized kernel ridge regression representer theorem from
Subsections 3.1 and 3.3 of Mathias Oster, Luca Saluzzi, and Tizian Wenzel, *A comparison study of
supervised learning techniques for the approximation of high dimensional functions and feedback
control* (`arXiv:2402.01402v1`).

## Main declarations

* `Papers.arxiv_2402_01402.RKHS.empiricalMSELoss`,
  `Papers.arxiv_2402_01402.RKHS.kernelMatrix`,
  `Papers.arxiv_2402_01402.RKHS.sampleProj_representer_mse`,
  `Papers.arxiv_2402_01402.RKHS.minNormInterpolant`,
  `Papers.arxiv_2402_01402.RKHS.minNormInterpolant_apply_sample`,
  `Papers.arxiv_2402_01402.RKHS.empiricalMSELoss_minNormInterpolant`,
  `Papers.arxiv_2402_01402.RKHS.norm_minNormInterpolant_le`,
  `Papers.arxiv_2402_01402.RKHS.norm_minNormInterpolant_lt_of_ne`,
  `Papers.arxiv_2402_01402.RKHS.existsUnique_minNorm_interpolant`,
  `Papers.arxiv_2402_01402.RKHS.tikhonovMSEObjective`,
  `Papers.arxiv_2402_01402.RKHS.tikhonov_mse_representer`.

## Source correspondence

* `main.tex` (`arXiv:2402.01402v1`):
  - Subsection 3.1 (`\label{eq:mse_loss}`, line 286) and Subsection 3.3
    (`\label{eq:kernel_model}`, lines 510–515): `empiricalMSELoss` through
    `tikhonov_mse_representer`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2402_01402.RKHS

open Filter MeasureTheory _root_.RKHS Set
open scoped BigOperators ComplexOrder InnerProductSpace Matrix NNReal Real Topology

section RepresenterMSE

/-- Empirical mean-squared error (`(1 / M) * ∑_{j=1}^M (y_j - g(pts_j)) ^ 2`) of a real-valued
candidate function `g : Ω → ℝ` against sample data `(pts, y)`. -/
noncomputable def empiricalMSELoss {Ω : Type*} {M : ℕ} (pts : Fin M → Ω) (y : Fin M → ℝ)
    (g : Ω → ℝ) : ℝ :=
  (1 / (M : ℝ)) * ∑ j : Fin M, (y j - g (pts j)) ^ 2

/-- Definitional formula for `RKHS.empiricalMSELoss`. -/
theorem empiricalMSELoss_def {Ω : Type*} {M : ℕ} (pts : Fin M → Ω) (y : Fin M → ℝ) (g : Ω → ℝ) :
    empiricalMSELoss pts y g = (1 / (M : ℝ)) * ∑ j : Fin M, (y j - g (pts j)) ^ 2 := rfl

@[simp, grind =]
theorem empiricalMSELoss_apply {Ω : Type*} {M : ℕ} (pts : Fin M → Ω) (y : Fin M → ℝ) (g : Ω → ℝ) :
    empiricalMSELoss pts y g = (1 / (M : ℝ)) * ∑ j : Fin M, (y j - g (pts j)) ^ 2 := rfl

/-- Empirical MSE loss is always nonnegative. -/
theorem empiricalMSELoss_nonneg {Ω : Type*} {M : ℕ} (pts : Fin M → Ω) (y : Fin M → ℝ) (g : Ω → ℝ) :
    0 ≤ empiricalMSELoss pts y g :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- For `0 < M`, empirical MSE loss vanishes if and only if `g` interpolates every sample target
`g (pts j) = y j`. -/
theorem empiricalMSELoss_eq_zero_iff {Ω : Type*} {M : ℕ} (hM : 0 < M) (pts : Fin M → Ω)
    (y : Fin M → ℝ) (g : Ω → ℝ) :
    empiricalMSELoss pts y g = 0 ↔ ∀ j : Fin M, g (pts j) = y j := by
  rw [empiricalMSELoss_def, mul_eq_zero,
    or_iff_right (one_div_ne_zero (Nat.cast_ne_zero.mpr hM.ne')),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  refine forall_congr' fun j ↦ ?_
  simp only [Finset.mem_univ, true_implies, sq_eq_zero_iff, sub_eq_zero, eq_comm]

/-- Finite-sample `M × M` kernel Gram matrix `K_{i, j} = k (pts i) (pts j)`. -/
def kernelMatrix {Ω : Type*} (k : Ω → Ω → ℝ) {M : ℕ} (pts : Fin M → Ω) :
    Matrix (Fin M) (Fin M) ℝ :=
  Matrix.of fun i j ↦ k (pts i) (pts j)

/-- Definitional formula for `RKHS.kernelMatrix`. -/
theorem kernelMatrix_def {Ω : Type*} (k : Ω → Ω → ℝ) {M : ℕ} (pts : Fin M → Ω) :
    kernelMatrix k pts = Matrix.of fun i j ↦ k (pts i) (pts j) := rfl

@[simp, grind =]
theorem kernelMatrix_apply {Ω : Type*} (k : Ω → Ω → ℝ) {M : ℕ} (pts : Fin M → Ω) (i j : Fin M) :
    kernelMatrix k pts i j = k (pts i) (pts j) := rfl

section ScalarRKHSRepresenter

variable {Ω : Type*} (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H Ω ℝ]

private lemma sum_smul_kerFun_one_apply {k : Ω → Ω → ℝ}
    (hk_eq : ∀ x z : Ω, RKHS.kernel H x z 1 = k x z) {M : ℕ} (pts : Fin M → Ω)
    (α : Fin M → ℝ) (x : Ω) :
    (∑ j : Fin M, α j • RKHS.kerFun H (pts j) 1) x = ∑ j : Fin M, α j * k x (pts j) := by
  rw [← RKHS.eval_apply (H := H) x, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, RKHS.eval_apply, RKHS.kerFun_apply, hk_eq x (pts j), smul_eq_mul]

private lemma eq_of_mem_sampleSubspace_of_sample_eq {M : ℕ} {pts : Fin M → Ω} {u v : H}
    (hu : u ∈ sampleSubspace H pts) (hv : v ∈ sampleSubspace H pts)
    (heq : ∀ j : Fin M, u (pts j) = v (pts j)) : u = v := by
  have hdiff_mem : u - v ∈ sampleSubspace H pts := Submodule.sub_mem _ hu hv
  have horth_gen : ∀ j : Fin M, ⟪RKHS.kerFun H (pts j) 1, u - v⟫_ℝ = 0 := fun j ↦ by
    rw [RKHS.kerFun_inner, RCLike.inner_apply, conj_trivial, mul_one, RKHS.coe_sub, Pi.sub_apply,
      heq j, sub_self]
  have hself : ⟪u - v, u - v⟫_ℝ = 0 := by
    rw [sampleSubspace_def] at hdiff_mem
    refine Submodule.span_induction (p := fun w _ ↦ ⟪w, u - v⟫_ℝ = 0) ?_ ?_ ?_ ?_ hdiff_mem
    · rintro _ ⟨j, rfl⟩
      exact horth_gen j
    · simp
    · intro a b _ _ ha hb
      rw [inner_add_left, ha, hb, add_zero]
    · intro c a _ ha
      rw [real_inner_smul_left, ha, mul_zero]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hself)

/-- **Unregularized empirical MSE representer theorem**: for every `g : H`, its orthogonal
projection `s := RKHS.sampleProj H pts g` onto `RKHS.sampleSubspace H pts` has the finite kernel
expansion `s = ∑ j, α j • kerFun H (pts j) 1` (`s x = ∑ j, α j * k x (pts j)`), achieves the exact
same empirical MSE loss as `g`, and satisfies `‖s‖ ≤ ‖g‖` with strict inequality `‖s‖ < ‖g‖`
whenever `g ∉ RKHS.sampleSubspace H pts`. -/
theorem sampleProj_representer_mse {k : Ω → Ω → ℝ}
    (hk_eq : ∀ x z : Ω, RKHS.kernel H x z 1 = k x z) {M : ℕ} (pts : Fin M → Ω)
    (y : Fin M → ℝ) (g : H) :
    let s := sampleProj H pts g
    (∃ α : Fin M → ℝ, s = ∑ j : Fin M, α j • RKHS.kerFun H (pts j) 1 ∧
      ∀ x : Ω, s x = ∑ j : Fin M, α j * k x (pts j)) ∧
    empiricalMSELoss pts y s = empiricalMSELoss pts y g ∧
    ‖s‖ ≤ ‖g‖ ∧
    (g ∉ sampleSubspace H pts → ‖s‖ < ‖g‖) := by
  intro s
  have hs_mem : s ∈ sampleSubspace H pts := sampleProj_mem pts g
  rw [sampleSubspace_def, Submodule.mem_span_range_iff_exists_fun] at hs_mem
  obtain ⟨α, hα⟩ := hs_mem
  refine ⟨⟨α, hα.symm, fun x ↦ ?_⟩, ?_, norm_sampleProj_le pts g,
    fun hg ↦ norm_sampleProj_lt_of_notMem hg⟩
  · rw [← hα, sum_smul_kerFun_one_apply H hk_eq pts α x]
  · simp only [empiricalMSELoss_def, s, sampleProj_apply_sample]

/-- Explicit **minimum-norm RKHS kernel interpolant**
`s_X = ∑ j, ((K⁻¹ *ᵥ y) j) • kerFun H (pts j) 1` associated with centers `pts : Fin M → Ω` and
targets `y : Fin M → ℝ`, where `K` is the empirical kernel matrix of `H` on `pts`. -/
noncomputable def minNormInterpolant {M : ℕ} (pts : Fin M → Ω) (y : Fin M → ℝ) : H :=
  ∑ j : Fin M,
    ((kernelMatrix (fun x z ↦ RKHS.kernel H x z 1) pts)⁻¹ *ᵥ y) j • RKHS.kerFun H (pts j) 1

/-- Definitional formula for `RKHS.minNormInterpolant`. -/
theorem minNormInterpolant_def {M : ℕ} (pts : Fin M → Ω) (y : Fin M → ℝ) :
    minNormInterpolant H pts y =
      ∑ j : Fin M,
        ((kernelMatrix (fun x z ↦ RKHS.kernel H x z 1) pts)⁻¹ *ᵥ y) j •
          RKHS.kerFun H (pts j) 1 := rfl

variable {H}

/-- `RKHS.minNormInterpolant H pts y` lies in `RKHS.sampleSubspace H pts`. -/
theorem minNormInterpolant_mem_sampleSubspace {M : ℕ} (pts : Fin M → Ω) (y : Fin M → ℝ) :
    minNormInterpolant H pts y ∈ sampleSubspace H pts := by
  rw [minNormInterpolant_def]
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (kerFun_one_mem_sampleSubspace pts j)

/-- Pointwise kernel-model expansion of `RKHS.minNormInterpolant H pts y` with `α = K⁻¹ *ᵥ y`. -/
theorem minNormInterpolant_apply {k : Ω → Ω → ℝ}
    (hk_eq : ∀ x z : Ω, RKHS.kernel H x z 1 = k x z) {M : ℕ} (pts : Fin M → Ω)
    (y : Fin M → ℝ) (x : Ω) :
    minNormInterpolant H pts y x =
      ∑ j : Fin M, ((kernelMatrix k pts)⁻¹ *ᵥ y) j * k x (pts j) := by
  have hk_fun : (fun x z : Ω ↦ RKHS.kernel H x z 1) = k := funext fun a ↦ funext fun b ↦ hk_eq a b
  rw [minNormInterpolant_def, hk_fun, sum_smul_kerFun_one_apply H hk_eq pts _ x]

/-- When `IsStrictlyPosDefKernel k` and `pts : Fin M → Ω` is injective, `minNormInterpolant H pts y`
interpolates all sample targets: `∀ i, minNormInterpolant H pts y (pts i) = y i`. -/
theorem minNormInterpolant_apply_sample {k : Ω → Ω → ℝ} (hk : IsStrictlyPosDefKernel k)
    (hk_eq : ∀ x z : Ω, RKHS.kernel H x z 1 = k x z) {M : ℕ} {pts : Fin M → Ω}
    (hpts : Function.Injective pts) (y : Fin M → ℝ) (i : Fin M) :
    minNormInterpolant H pts y (pts i) = y i := by
  rw [minNormInterpolant_apply hk_eq pts y (pts i)]
  let K : Matrix (Fin M) (Fin M) ℝ := kernelMatrix k pts
  have hK_unit : IsUnit K := hk.isUnit hpts
  have hK_det : IsUnit K.det := (Matrix.isUnit_iff_isUnit_det K).mp hK_unit
  have hmul : K *ᵥ (K⁻¹ *ᵥ y) = y := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv K hK_det, Matrix.one_mulVec]
  have hsum : (∑ j : Fin M, (K⁻¹ *ᵥ y) j * k (pts i) (pts j)) = (K *ᵥ (K⁻¹ *ᵥ y)) i := by
    simp [K, kernelMatrix_def, Matrix.mulVec, dotProduct, mul_comm]
  rw [hsum, hmul]

/-- Under `IsStrictlyPosDefKernel k` and `Function.Injective pts`, `minNormInterpolant H pts y`
achieves global minimum empirical MSE loss `0`. -/
theorem empiricalMSELoss_minNormInterpolant {k : Ω → Ω → ℝ} (hk : IsStrictlyPosDefKernel k)
    (hk_eq : ∀ x z : Ω, RKHS.kernel H x z 1 = k x z) {M : ℕ} {pts : Fin M → Ω}
    (hpts : Function.Injective pts) (y : Fin M → ℝ) :
    empiricalMSELoss pts y (minNormInterpolant H pts y) = 0 ∧
      IsLeast (Set.range fun g : H ↦ empiricalMSELoss pts y g) 0 := by
  have hinterp := minNormInterpolant_apply_sample hk hk_eq hpts y
  have h0 : empiricalMSELoss pts y (minNormInterpolant H pts y) = 0 := by
    simp [hinterp]
  refine ⟨h0, ⟨minNormInterpolant H pts y, h0⟩, ?_⟩
  rintro _ ⟨g, rfl⟩
  exact empiricalMSELoss_nonneg pts y g

/-- Among all `g : H` interpolating `∀ i, g (pts i) = y i`, `minNormInterpolant H pts y` has
minimal `H`-norm: `‖minNormInterpolant H pts y‖ ≤ ‖g‖`. -/
theorem norm_minNormInterpolant_le {k : Ω → Ω → ℝ} (hk : IsStrictlyPosDefKernel k)
    (hk_eq : ∀ x z : Ω, RKHS.kernel H x z 1 = k x z) {M : ℕ} {pts : Fin M → Ω}
    (hpts : Function.Injective pts) {y : Fin M → ℝ} {g : H}
    (hg : ∀ i : Fin M, g (pts i) = y i) :
    ‖minNormInterpolant H pts y‖ ≤ ‖g‖ := by
  have hproj_eq : minNormInterpolant H pts y = sampleProj H pts g :=
    eq_of_mem_sampleSubspace_of_sample_eq H (minNormInterpolant_mem_sampleSubspace pts y)
      (sampleProj_mem pts g) fun i ↦ by
        rw [minNormInterpolant_apply_sample hk hk_eq hpts y i, sampleProj_apply_sample, hg i]
  rw [hproj_eq]
  exact norm_sampleProj_le pts g

/-- Strict minimum-norm optimality: any interpolant `g : H` (`∀ i, g (pts i) = y i`) distinct from
`minNormInterpolant H pts y` satisfies `‖minNormInterpolant H pts y‖ < ‖g‖`. -/
theorem norm_minNormInterpolant_lt_of_ne {k : Ω → Ω → ℝ} (hk : IsStrictlyPosDefKernel k)
    (hk_eq : ∀ x z : Ω, RKHS.kernel H x z 1 = k x z) {M : ℕ} {pts : Fin M → Ω}
    (hpts : Function.Injective pts) {y : Fin M → ℝ} {g : H}
    (hg : ∀ i : Fin M, g (pts i) = y i) (hne : g ≠ minNormInterpolant H pts y) :
    ‖minNormInterpolant H pts y‖ < ‖g‖ := by
  have hproj_eq : minNormInterpolant H pts y = sampleProj H pts g :=
    eq_of_mem_sampleSubspace_of_sample_eq H (minNormInterpolant_mem_sampleSubspace pts y)
      (sampleProj_mem pts g) fun i ↦ by
        rw [minNormInterpolant_apply_sample hk hk_eq hpts y i, sampleProj_apply_sample, hg i]
  have hnotMem : g ∉ sampleSubspace H pts := fun hg_mem ↦
    hne <| eq_of_mem_sampleSubspace_of_sample_eq H hg_mem
      (minNormInterpolant_mem_sampleSubspace pts y) fun i ↦ by
        rw [hg i, minNormInterpolant_apply_sample hk hk_eq hpts y i]
  rw [hproj_eq]
  exact norm_sampleProj_lt_of_notMem hnotMem

/-- **Unique minimum-norm RKHS interpolation theorem**: when `IsStrictlyPosDefKernel k` and
`pts : Fin M → Ω` is injective, `minNormInterpolant H pts y` (with coefficients `α = K⁻¹ *ᵥ y`) is
the unique minimum-`H`-norm interpolant of `(pts, y)` in `H`. -/
theorem existsUnique_minNorm_interpolant {k : Ω → Ω → ℝ} (hk : IsStrictlyPosDefKernel k)
    (hk_eq : ∀ x z : Ω, RKHS.kernel H x z 1 = k x z) {M : ℕ} {pts : Fin M → Ω}
    (hpts : Function.Injective pts) (y : Fin M → ℝ) :
    ∃! s : H, (∀ i : Fin M, s (pts i) = y i) ∧
      ∀ g : H, (∀ i : Fin M, g (pts i) = y i) → ‖s‖ ≤ ‖g‖ := by
  refine ⟨minNormInterpolant H pts y,
    ⟨minNormInterpolant_apply_sample hk hk_eq hpts y,
      fun g hg ↦ norm_minNormInterpolant_le hk hk_eq hpts hg⟩,
    fun s ⟨hs_interp, hs_min⟩ ↦ ?_⟩
  by_contra hne
  exact (norm_minNormInterpolant_lt_of_ne hk hk_eq hpts hs_interp hne).not_ge
    (hs_min _ (minNormInterpolant_apply_sample hk hk_eq hpts y))

end ScalarRKHSRepresenter

section TikhonovObjective

variable {Ω : Type*} (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [RKHS ℝ H Ω ℝ]

/-- Tikhonov-regularized empirical MSE objective
`J(g) = (1 / M) * ∑_{j=1}^M (y_j - g(pts_j)) ^ 2 + lam * ‖g‖ ^ 2` on a real scalar RKHS `H`. -/
noncomputable def tikhonovMSEObjective {M : ℕ} (pts : Fin M → Ω) (y : Fin M → ℝ) (lam : ℝ)
    (g : H) : ℝ :=
  (1 / (M : ℝ)) * (∑ j : Fin M, (y j - g (pts j)) ^ 2) + lam * ‖g‖ ^ 2

/-- Definitional formula for `RKHS.tikhonovMSEObjective`. -/
theorem tikhonovMSEObjective_def {M : ℕ} (pts : Fin M → Ω) (y : Fin M → ℝ) (lam : ℝ) (g : H) :
    tikhonovMSEObjective H pts y lam g =
      (1 / (M : ℝ)) * (∑ j : Fin M, (y j - g (pts j)) ^ 2) + lam * ‖g‖ ^ 2 := rfl

variable {H}

@[simp, grind =]
theorem tikhonovMSEObjective_apply {M : ℕ} (pts : Fin M → Ω) (y : Fin M → ℝ) (lam : ℝ) (g : H) :
    tikhonovMSEObjective H pts y lam g =
      (1 / (M : ℝ)) * (∑ j : Fin M, (y j - g (pts j)) ^ 2) + lam * ‖g‖ ^ 2 := rfl

/-- `RKHS.tikhonovMSEObjective H pts y lam` coincides with `RKHS.krrObjective H pts y lam`. -/
theorem tikhonovMSEObjective_eq_krrObjective {M : ℕ} (pts : Fin M → Ω) (y : Fin M → ℝ)
    (lam : ℝ) (g : H) :
    tikhonovMSEObjective H pts y lam g = krrObjective H pts y lam g := by
  rw [tikhonovMSEObjective_def, krrObjective_def, one_div]
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]
  ring

end TikhonovObjective

section TikhonovRepresenter

variable {Ω H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H Ω ℝ]

/-- **Tikhonov-regularized MSE representer theorem**: for `0 < M` and `0 < lam`, the regularized
empirical MSE objective `(1 / M) * ∑ j, (y j - g (pts j)) ^ 2 + lam * ‖g‖ ^ 2` over `H` has a
unique global minimizer (`RKHS.krrEstimator H pts y hlam`), and this minimizer admits a finite
kernel expansion `∑ j, α j • kerFun H (pts j) 1` whose coefficient vector `α : Fin M → ℝ` solves
`(K + ((M : ℝ) * lam) • 1) *ᵥ α = y` for `K = kernelMatrix k pts`. -/
theorem tikhonov_mse_representer {k : Ω → Ω → ℝ}
    (hk_eq : ∀ x z : Ω, RKHS.kernel H x z 1 = k x z) {M : ℕ} (hM : 0 < M)
    (pts : Fin M → Ω) (y : Fin M → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    let K := kernelMatrix k pts
    let f_hat := krrEstimator H pts y hlam
    IsLeast (Set.range (tikhonovMSEObjective H pts y lam))
        (tikhonovMSEObjective H pts y lam f_hat) ∧
      (∀ g : H, IsMinOn (tikhonovMSEObjective H pts y lam) Set.univ g ↔ g = f_hat) ∧
      ∃ α : Fin M → ℝ,
        f_hat = ∑ j : Fin M, α j • RKHS.kerFun H (pts j) 1 ∧
        (∀ x : Ω, f_hat x = ∑ j : Fin M, α j * k x (pts j)) ∧
        (K + ((M : ℝ) * lam) • (1 : Matrix (Fin M) (Fin M) ℝ)) *ᵥ α = y := by
  intro K f_hat
  have hobj_fun : tikhonovMSEObjective H pts y lam = krrObjective H pts y lam :=
    funext (tikhonovMSEObjective_eq_krrObjective pts y lam)
  have hleast : IsLeast (Set.range (tikhonovMSEObjective H pts y lam))
      (tikhonovMSEObjective H pts y lam f_hat) := by
    rw [hobj_fun]
    exact isLeast_krrObjective H pts y hlam
  have huniq : ∀ g : H, IsMinOn (tikhonovMSEObjective H pts y lam) Set.univ g ↔ g = f_hat := by
    intro g
    rw [hobj_fun]
    refine ⟨eq_krrEstimator_of_isMinOn H pts y hlam, ?_⟩
    rintro rfl
    intro u _
    exact (isLeast_krrObjective H pts y hlam).2 ⟨u, rfl⟩
  have hk_scalar : IsScalarIdKernel H k := by
    rw [isScalarIdKernel_iff]
    intro x z
    refine ContinuousLinearMap.ext fun c ↦ ?_
    have hc : RKHS.kernel H x z c = c * RKHS.kernel H x z 1 := by
      simpa using (RKHS.kernel H x z).map_smul c (1 : ℝ)
    rw [hc, hk_eq x z]
    simp [mul_comm]
  obtain ⟨α, hα_rep, hα_gram⟩ := krrEstimator_scalarId_gram_representer H hk_scalar pts y hlam
  have hα_rep' : f_hat = ∑ j : Fin M, α j • RKHS.kerFun H (pts j) 1 := by
    rw [show f_hat = ∑ j : Fin M, RKHS.kerFun H (pts j) (α j) from hα_rep]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simpa using (RKHS.kerFun H (pts j)).map_smul (α j) (1 : ℝ)
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  refine ⟨hleast, huniq, α, hα_rep', fun x ↦ ?_, ?_⟩
  · rw [hα_rep', sum_smul_kerFun_one_apply H hk_eq pts α x]
  · rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    ext i
    have hi := congrArg ((M : ℝ) * ·) (hα_gram i)
    simp only [smul_eq_mul, mul_add, ← mul_assoc, mul_inv_cancel₀ hM_ne, one_mul] at hi
    simpa [K, kernelMatrix_def, Matrix.mulVec, dotProduct, Pi.add_apply, Pi.smul_apply] using hi

end TikhonovRepresenter

end RepresenterMSE

end Papers.arxiv_2402_01402.RKHS
