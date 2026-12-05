module

/- Source paper attribution (adapted work):
Title: A novel splitting strategy to accelerate solving generalized eigenvalue problem from
  Kohn--Sham density functional theory
Authors: Yang Kuang, Guanghui Hu
Source: arXiv:2411.04661 (2024-11-07), https://arxiv.org/abs/2411.04661v1
Copyright: Copyright (c) 2024 Yang Kuang, Guanghui Hu
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Papers.arxiv_2411_04661.Defs
public import PaperLib.Analysis.Matrix.Interlacing
public import Mathlib.Algebra.Order.Star.Real

/-!
# Soft-Locking LOBPCG, HOMO--LUMO Band Gap, and Two-Stage SCF Mixing

This module formalizes the iterative eigensolver, HOMO--LUMO splitting, and two-stage
multi-mesh self-consistent field (SCF) density mixing components of Yang Kuang and Guanghui Hu
(`arXiv:2411.04661v1`, Sections 3.3, 3.4, and 4.4):

1. **LOBPCG preconditioner, soft-locking deflation & Rayleigh--Ritz bounds** (`subsec:soft-locking`,
   `eq:mul-ksevp1`, `eq:mul-ksevp2`, `eq:precon`, `eq:rrevp`):
   - Shift-and-invert kinetic preconditioner `lobpcgPreconditioner` ($T = \frac{1}{2}L - \lambda B$
     for $\lambda < 0$ and $T = I$ otherwise), proving symmetry and positive definiteness.
   - Rayleigh--Ritz projection `rayleighRitzProj` ($S^\top A S$), soft-locked trial basis
     `lobpcgTrialMatrix` ($[X, W_{\mathrm{active}}, P_{\mathrm{active}}]$), subspace inclusion
     $\mathrm{range}(X) \le \mathrm{range}([X, W_{\mathrm{active}}, P_{\mathrm{active}}])$,
     Ritz-value upper bounds and subspace monotonicity via
     `Matrix.Interlaces.conjTranspose_mul_mul`.
   - Unified-space Rayleigh--Ritz post-processing `mergedSpacePostprocess` (`split method(+)`),
     proving $M_{\mathrm{merged}}$-orthonormalization, diagonalization, Galerkin residual
     orthogonality, and exact generalized eigenvectors on invariant subspaces.
2. **HOMO--LUMO band gap & three-group splitting** (`eq:band-gap`, `tab:be-homo-lumo`):
   - `homoLumoGap`, `homoIndex`, `lumoIndex`, nonnegativity/positivity under monotone/strictly
     monotone Kohn--Sham eigenvalues, three-group core-valence-LUMO splitting
     `CoreValenceLumoSplit` for $\mathrm{Be}$ and $\mathrm{LiH}$, and exact gap identities for
     the Be benchmark table.
3. **Two-stage multi-mesh SCF density mixing** (`eq:mix`, `eq:rho-new-ks-1`--`eq:mix-ks-2`):
   - `simpleDensityMix` with default golden-ratio parameter `defaultScfMixAlpha = 0.618`,
     half-step density `splitHalfStepDensity`, first mixing `splitFirstMixDensity`, full-step
     density `splitFullStepDensity`, second mixing `splitSecondMixDensity`, nonnegativity and
     charge conservation across all three meshes $(\mathcal{T}_1, \mathcal{T}_2, \mathcal{T}_H)$,
     and fixed-point vanishing of the two-stage $L^2(\Omega)$ stopping residual `splitScfResidual`.

## Main declarations

* `lobpcgPreconditioner`, `isSymm_lobpcgPreconditioner`, `posDef_lobpcgPreconditioner`,
  `lobpcgPrecondResidual`, `lobpcgPrecondResidual_eq_zero_of_eigenpair`.
* `rayleighRitzProj`, `isSymm_rayleighRitzProj`, `posDef_rayleighRitzProj`,
  `lobpcgTrialMatrix`, `lobpcgLeadingEmbed`, `lobpcgTrialMatrix_mul_leadingEmbed`,
  `range_mulVec_le_lobpcgTrialMatrix`, `rayleighRitz_eigenvaluesInc_ge`,
  `rayleighRitz_eigenvaluesInc_mono_subspace`.
* `mergedSpacePostprocess`, `mergedSpacePostprocess_orthonormal`,
  `mergedSpacePostprocess_diagonalizes`, `mergedSpacePostprocess_galerkin_residual`,
  `mergedSpacePostprocess_eigenvectors_of_invariant`.
* `homoLumoGap`, `homoIndex`, `lumoIndex`, `homoLumoGap_nonneg_of_monotone`,
  `homoLumoGap_pos_of_strictMono`, `CoreValenceLumoSplit`, `coreValenceLumoSplit_be`,
  `coreValenceLumoSplit_lih`, `be_homoLumoGap_reference`, `be_homoLumoGap_split`,
  `be_homoLumoGap_split_plus`.
* `simpleDensityMix`, `defaultScfMixAlpha`, `simpleDensityMix_nonneg`,
  `integral_simpleDensityMix`, `splitHalfStepDensity`, `splitFirstMixDensity`,
  `splitFullStepDensity`, `splitSecondMixDensity`, `threeMeshScf_nonneg`,
  `threeMeshScf_charge_conserved`, `l2NormOn`, `splitScfResidual`,
  `splitScfResidual_eq_zero_iff`, `splitScfResidual_eq_zero_of_fixed_point`.

## Source correspondence

* Section 3.3 (`subsec:soft-locking`, `eq:mul-ksevp1`, `eq:mul-ksevp2`, `eq:precon`, `eq:rrevp`):
  `lobpcgPreconditioner`, `lobpcgPrecondResidual`, `rayleighRitzProj`, `lobpcgTrialMatrix`,
  `lobpcgLeadingEmbed`, `rayleighRitz_eigenvaluesInc_ge`,
  `rayleighRitz_eigenvaluesInc_mono_subspace`, `mergedSpacePostprocess`.
* Section 3.4 (`eq:mix`, `eq:rho-new-ks-1`, `eq:mix-ks-1`, `eq:rho-new-ks-2`, `eq:mix-ks-2`):
  `simpleDensityMix`, `defaultScfMixAlpha`, `splitHalfStepDensity`, `splitFirstMixDensity`,
  `splitFullStepDensity`, `splitSecondMixDensity`, `threeMeshScf_nonneg`,
  `threeMeshScf_charge_conserved`, `splitScfResidual`.
* Section 4.4 (`eq:band-gap`, `tab:be-homo-lumo`): `homoLumoGap`, `homoIndex`, `lumoIndex`,
  `CoreValenceLumoSplit`, `coreValenceLumoSplit_be`, `coreValenceLumoSplit_lih`,
  `be_homoLumoGap_reference`, `be_homoLumoGap_split`, `be_homoLumoGap_split_plus`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2411_04661

open MeasureTheory Matrix Set

/-! ### 1. LOBPCG Preconditioner, Soft-Locking Deflation, and Rayleigh--Ritz Bounds -/

/-- Shift-and-invert kinetic preconditioner
$T = \frac{1}{2}L - \lambda B$ for $\lambda < 0$ and $T = I$ otherwise. -/
@[expose] def lobpcgPreconditioner {n : ℕ} (L B : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  if lam < 0 then (1 / 2 : ℝ) • L - lam • B else 1

/-- Function-level unfolding equation for `lobpcgPreconditioner`. -/
theorem lobpcgPreconditioner_def {n : ℕ} (L B : Matrix (Fin n) (Fin n) ℝ) :
    lobpcgPreconditioner L B = fun lam ↦ if lam < 0 then (1 / 2 : ℝ) • L - lam • B else 1 :=
  rfl

@[simp, grind =]
theorem lobpcgPreconditioner_apply {n : ℕ} (L B : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ) :
    lobpcgPreconditioner L B lam = if lam < 0 then (1 / 2 : ℝ) • L - lam • B else 1 :=
  rfl

/-- Evaluation of `lobpcgPreconditioner` for a negative Ritz value $\lambda < 0$. -/
theorem lobpcgPreconditioner_of_neg {n : ℕ} (L B : Matrix (Fin n) (Fin n) ℝ) {lam : ℝ}
    (hlam : lam < 0) :
    lobpcgPreconditioner L B lam = (1 / 2 : ℝ) • L - lam • B :=
  ite_eq_left_iff.mpr fun h ↦ absurd hlam h

/-- Evaluation of `lobpcgPreconditioner` for a nonnegative Ritz value $0 \le \lambda$. -/
theorem lobpcgPreconditioner_of_nonneg {n : ℕ} (L B : Matrix (Fin n) (Fin n) ℝ) {lam : ℝ}
    (hlam : 0 ≤ lam) :
    lobpcgPreconditioner L B lam = 1 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hlam)

/-- Whenever `L` and `B` are symmetric, `lobpcgPreconditioner L B lam` is symmetric for every
scalar shift `lam`. -/
theorem isSymm_lobpcgPreconditioner {n : ℕ} {L B : Matrix (Fin n) (Fin n) ℝ}
    (hL : L.IsSymm) (hB : B.IsSymm) (lam : ℝ) :
    (lobpcgPreconditioner L B lam).IsSymm := by
  rw [lobpcgPreconditioner_apply]
  split_ifs
  · exact (hL.smul (1 / 2 : ℝ)).sub (hB.smul lam)
  · exact Matrix.isSymm_one

/-- Whenever `L` and `B` are symmetric positive definite, `lobpcgPreconditioner L B lam` is
symmetric positive definite for every scalar shift `lam`. -/
theorem posDef_lobpcgPreconditioner {n : ℕ} {L B : Matrix (Fin n) (Fin n) ℝ}
    (hL : L.PosDef) (hB : B.PosDef) (lam : ℝ) :
    (lobpcgPreconditioner L B lam).PosDef := by
  rw [lobpcgPreconditioner_apply]
  split_ifs with hlam
  · have hrew : (1 / 2 : ℝ) • L - lam • B = (1 / 2 : ℝ) • L + (-lam) • B := by
      rw [sub_eq_add_neg, neg_smul]
    rw [hrew]
    exact (hL.smul (by norm_num : (0 : ℝ) < 1 / 2)).add (hB.smul (neg_pos.mpr hlam))
  · exact Matrix.PosDef.one

/-- Preconditioned residual matrix $W = T^{-1}(A X - B X \mathrm{diag}(\lambda))$ in
LOBPCG, where `T_inv` applies the approximate inverse preconditioner. -/
@[expose] def lobpcgPrecondResidual {n k : ℕ} (T_inv A B : Matrix (Fin n) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin k) ℝ) (lam : Fin k → ℝ) :
    Matrix (Fin n) (Fin k) ℝ :=
  T_inv * (A * X - B * X * diagonal lam)

/-- Unfolding equation for `lobpcgPrecondResidual`. -/
theorem lobpcgPrecondResidual_def {n k : ℕ} (T_inv A B : Matrix (Fin n) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin k) ℝ) (lam : Fin k → ℝ) :
    lobpcgPrecondResidual T_inv A B X lam = T_inv * (A * X - B * X * diagonal lam) :=
  rfl

@[simp, grind =]
theorem lobpcgPrecondResidual_apply {n k : ℕ} (T_inv A B : Matrix (Fin n) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin k) ℝ) (lam : Fin k → ℝ) :
    lobpcgPrecondResidual T_inv A B X lam = T_inv * (A * X - B * X * diagonal lam) :=
  rfl

/-- At an exact generalized eigenpair block $A X = B X \mathrm{diag}(\lambda)$, the
preconditioned residual `lobpcgPrecondResidual` vanishes identically. -/
theorem lobpcgPrecondResidual_eq_zero_of_eigenpair {n k : ℕ}
    (T_inv A B : Matrix (Fin n) (Fin n) ℝ) (X : Matrix (Fin n) (Fin k) ℝ) (lam : Fin k → ℝ)
    (heig : A * X = B * X * diagonal lam) :
    lobpcgPrecondResidual T_inv A B X lam = 0 := by
  rw [lobpcgPrecondResidual_apply, heig, sub_self, Matrix.mul_zero]

/-- Rayleigh--Ritz subspace projection $S^\top A S$ of a matrix `A` onto the column space of `S`. -/
@[expose] def rayleighRitzProj {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (S : Matrix (Fin n) (Fin m) ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  Sᵀ * A * S

/-- Function-level unfolding equation for `rayleighRitzProj`. -/
theorem rayleighRitzProj_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    rayleighRitzProj A = fun S : Matrix (Fin n) (Fin m) ℝ ↦ Sᵀ * A * S :=
  rfl

@[simp, grind =]
theorem rayleighRitzProj_apply {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (S : Matrix (Fin n) (Fin m) ℝ) :
    rayleighRitzProj A S = Sᵀ * A * S :=
  rfl

/-- The Rayleigh--Ritz projection $S^\top A S$ of a symmetric matrix `A` is symmetric. -/
theorem isSymm_rayleighRitzProj {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (S : Matrix (Fin n) (Fin m) ℝ) :
    (rayleighRitzProj A S).IsSymm := by
  rw [rayleighRitzProj_apply]
  simpa using Matrix.isHermitian_conjTranspose_mul_mul S hA

/-- If `B` is symmetric positive definite and `S` has full column rank (`Function.Injective
S.mulVec`), then the projected Gram matrix $S^\top B S$ is symmetric positive definite. -/
theorem posDef_rayleighRitzProj {n m : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.PosDef)
    {S : Matrix (Fin n) (Fin m) ℝ} (hS : Function.Injective S.mulVec) :
    (rayleighRitzProj B S).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (by simpa using Matrix.isHermitian_conjTranspose_mul_mul S hB.isHermitian) fun x hx ↦ ?_
  have hSx : S *ᵥ x ≠ 0 := fun h ↦ hx (hS (h.trans (mulVec_zero S).symm))
  have hquad : star x ⬝ᵥ rayleighRitzProj B S *ᵥ x = star (S *ᵥ x) ⬝ᵥ B *ᵥ (S *ᵥ x) := by
    rw [star_trivial, star_trivial, rayleighRitzProj_apply, Matrix.mul_assoc,
      ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  rw [hquad]
  exact hB.dotProduct_mulVec_pos hSx

/-- Soft-locking LOBPCG trial matrix $[X, W_{\mathrm{active}}, P_{\mathrm{active}}]$ keeping all `k`
current Ritz vectors `X` (including soft-locked columns) while retaining only the `m` active
preconditioned residual columns `W_active` and conjugate search directions `P_active`. -/
@[expose] def lobpcgTrialMatrix {n k m : ℕ} (X : Matrix (Fin n) (Fin k) ℝ)
    (W_active P_active : Matrix (Fin n) (Fin m) ℝ) :
    Matrix (Fin n) (Fin (k + m + m)) ℝ :=
  fun i j ↦
    if hk : j.1 < k then
      X i ⟨j.1, hk⟩
    else if hm : j.1 < k + m then
      W_active i ⟨j.1 - k, by omega⟩
    else
      P_active i ⟨j.1 - (k + m), by omega⟩

/-- Unfolding equation for `lobpcgTrialMatrix`. -/
theorem lobpcgTrialMatrix_def {n k m : ℕ} (X : Matrix (Fin n) (Fin k) ℝ)
    (W_active P_active : Matrix (Fin n) (Fin m) ℝ) :
    lobpcgTrialMatrix X W_active P_active = fun i j ↦
      if hk : j.1 < k then
        X i ⟨j.1, hk⟩
      else if hm : j.1 < k + m then
        W_active i ⟨j.1 - k, by omega⟩
      else
        P_active i ⟨j.1 - (k + m), by omega⟩ :=
  rfl

@[simp, grind =]
theorem lobpcgTrialMatrix_apply {n k m : ℕ} (X : Matrix (Fin n) (Fin k) ℝ)
    (W_active P_active : Matrix (Fin n) (Fin m) ℝ) (i : Fin n) (j : Fin (k + m + m)) :
    lobpcgTrialMatrix X W_active P_active i j =
      if hk : j.1 < k then
        X i ⟨j.1, hk⟩
      else if hm : j.1 < k + m then
        W_active i ⟨j.1 - k, by omega⟩
      else
        P_active i ⟨j.1 - (k + m), by omega⟩ :=
  rfl

/-- The leading `k` columns of `lobpcgTrialMatrix X W_active P_active` reproduce `X`. -/
theorem lobpcgTrialMatrix_apply_left {n k m : ℕ} (X : Matrix (Fin n) (Fin k) ℝ)
    (W_active P_active : Matrix (Fin n) (Fin m) ℝ) (i : Fin n) (j : Fin k) :
    lobpcgTrialMatrix X W_active P_active i ⟨j.1, by omega⟩ = X i j := by
  rw [lobpcgTrialMatrix_apply]
  split_ifs with hk hm
  · rfl
  · exact absurd j.2 hk
  · exact absurd j.2 hk

/-- Canonical isometric column-selection matrix embedding `Fin k` into `Fin (k + m + m)`. -/
@[expose] def lobpcgLeadingEmbed (k m : ℕ) : Matrix (Fin (k + m + m)) (Fin k) ℝ :=
  fun i j ↦ if i.1 = j.1 then 1 else 0

/-- Unfolding equation for `lobpcgLeadingEmbed`. -/
theorem lobpcgLeadingEmbed_def (k m : ℕ) :
    lobpcgLeadingEmbed k m = fun i j ↦ if i.1 = j.1 then 1 else 0 :=
  rfl

@[simp, grind =]
theorem lobpcgLeadingEmbed_apply (k m : ℕ) (i : Fin (k + m + m)) (j : Fin k) :
    lobpcgLeadingEmbed k m i j = if i.1 = j.1 then 1 else 0 :=
  rfl

/-- `lobpcgLeadingEmbed k m` has orthonormal columns: $V^\top V = I_k$. -/
theorem lobpcgLeadingEmbed_transpose_mul_self (k m : ℕ) :
    (lobpcgLeadingEmbed k m)ᵀ * lobpcgLeadingEmbed k m = 1 := by
  ext j₁ j₂
  rw [Matrix.mul_apply, Matrix.one_apply]
  let i₀ : Fin (k + m + m) := ⟨j₁.1, by omega⟩
  rw [Finset.sum_eq_single i₀]
  · simp only [Matrix.transpose_apply, lobpcgLeadingEmbed_apply, i₀, ↓reduceIte, one_mul]
    by_cases h : j₁ = j₂
    · subst h; simp
    · have hv : j₁.1 ≠ j₂.1 := fun heq ↦ h (Fin.ext heq)
      simp [h, hv]
  · intro i _ hi
    have hv : i.1 ≠ j₁.1 := fun heq ↦ hi (Fin.ext heq)
    simp [Matrix.transpose_apply, lobpcgLeadingEmbed_apply, hv]
  · intro hi₀
    exact (hi₀ (Finset.mem_univ i₀)).elim

/-- Right-multiplying `lobpcgTrialMatrix X W_active P_active` by `lobpcgLeadingEmbed k m` recovers
the iterate block `X`. -/
theorem lobpcgTrialMatrix_mul_leadingEmbed {n k m : ℕ} (X : Matrix (Fin n) (Fin k) ℝ)
    (W_active P_active : Matrix (Fin n) (Fin m) ℝ) :
    lobpcgTrialMatrix X W_active P_active * lobpcgLeadingEmbed k m = X := by
  ext r j
  rw [Matrix.mul_apply]
  let i₀ : Fin (k + m + m) := ⟨j.1, by omega⟩
  rw [Finset.sum_eq_single i₀]
  · simp only [lobpcgLeadingEmbed_apply, i₀, ↓reduceIte, mul_one]
    exact lobpcgTrialMatrix_apply_left X W_active P_active r j
  · intro i _ hi
    have hv : i.1 ≠ j.1 := fun heq ↦ hi (Fin.ext heq)
    simp [lobpcgLeadingEmbed_apply, hv]
  · intro hi₀
    exact (hi₀ (Finset.mem_univ i₀)).elim

/-- The column space of `X` is contained in the column space of the soft-locking trial matrix
`lobpcgTrialMatrix X W_active P_active`. -/
theorem range_mulVec_le_lobpcgTrialMatrix {n k m : ℕ} (X : Matrix (Fin n) (Fin k) ℝ)
    (W_active P_active : Matrix (Fin n) (Fin m) ℝ) :
    LinearMap.range (Matrix.mulVecLin X) ≤
      LinearMap.range (Matrix.mulVecLin (lobpcgTrialMatrix X W_active P_active)) := by
  rintro _ ⟨v, rfl⟩
  refine ⟨lobpcgLeadingEmbed k m *ᵥ v, ?_⟩
  simp only [Matrix.mulVecLin_apply, mulVec_mulVec, lobpcgTrialMatrix_mul_leadingEmbed]

/-- **Rayleigh--Ritz upper bound**: for any real symmetric matrix `A` and matrix `U` with
orthonormal columns ($U^\top U = I_m$), every ascending Ritz eigenvalue of `rayleighRitzProj A U`
bounds the corresponding ascending eigenvalue of `A` from above. -/
theorem rayleighRitz_eigenvaluesInc_ge {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) {U : Matrix (Fin n) (Fin m) ℝ} (hU : Uᵀ * U = 1) :
    ∃ hmn : m ≤ n, ∀ i : Fin m,
      hA.eigenvaluesInc
          (Fin.castLE (by simpa using hmn) (Fin.cast (Fintype.card_fin m).symm i)) ≤
        (Matrix.isHermitian_conjTranspose_mul_mul U hA).eigenvaluesInc
          (Fin.cast (Fintype.card_fin m).symm i) := by
  have hinter := Matrix.Interlaces.conjTranspose_mul_mul hA
    (by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hU)
  exact ⟨by simpa using hinter.card_le, fun i ↦
    hinter.le_eigenvaluesInc (Fin.cast (Fintype.card_fin m).symm i)⟩

/-- **Rayleigh--Ritz subspace monotonicity**: if an orthonormal basis `S` of an enlarged trial
space embeds an orthonormal basis `X` of a subspace via `S * V = X` with $V^\top V = I_k$, then
$X$ has orthonormal columns and every ascending Ritz value in $\mathrm{span}(S)$ is at most
the corresponding ascending Ritz value in $\mathrm{span}(X)$. -/
theorem rayleighRitz_eigenvaluesInc_mono_subspace {n r k : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    {S : Matrix (Fin n) (Fin r) ℝ} (hS : Sᵀ * S = 1)
    {V : Matrix (Fin r) (Fin k) ℝ} (hV : Vᵀ * V = 1)
    {X : Matrix (Fin n) (Fin k) ℝ} (hSV : S * V = X) :
    Xᵀ * X = 1 ∧ ∃ hkr : k ≤ r, ∀ i : Fin k,
      (Matrix.isHermitian_conjTranspose_mul_mul S hA).eigenvaluesInc
          (Fin.castLE (by simpa using hkr) (Fin.cast (Fintype.card_fin k).symm i)) ≤
        (Matrix.isHermitian_conjTranspose_mul_mul X hA).eigenvaluesInc
          (Fin.cast (Fintype.card_fin k).symm i) := by
  have hX : Xᵀ * X = 1 := by
    calc Xᵀ * X = Vᵀ * (Sᵀ * S) * V := by
          subst hSV
          simp only [transpose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hS, Matrix.mul_one, hV]
  have hS_herm : (Sᴴ * A * S).IsHermitian := Matrix.isHermitian_conjTranspose_mul_mul S hA
  have hX_herm : (Xᴴ * A * X).IsHermitian := Matrix.isHermitian_conjTranspose_mul_mul X hA
  have hinter := Matrix.Interlaces.conjTranspose_mul_mul hS_herm
    (by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hV)
  have hkr : k ≤ r := by simpa using hinter.card_le
  refine ⟨hX, hkr, fun i ↦ ?_⟩
  have hle := hinter.le_eigenvaluesInc (Fin.cast (Fintype.card_fin k).symm i)
  have hmat : Vᴴ * (Sᴴ * A * S) * V = Xᴴ * A * X := by
    subst hSV
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  rw [Matrix.IsHermitian.eigenvaluesInc_congr hmat
    (Matrix.isHermitian_conjTranspose_mul_mul V hS_herm) hX_herm] at hle
  exact hle

/-- Unified-space Rayleigh--Ritz post-processed orbital coefficient matrix $X_{\mathrm{orth}} = Z Q$
on the merged finite element space (`split method(+)`). -/
@[expose] def mergedSpacePostprocess {n p : ℕ} (Z : Matrix (Fin n) (Fin p) ℝ)
    (Q : Matrix (Fin p) (Fin p) ℝ) :
    Matrix (Fin n) (Fin p) ℝ :=
  Z * Q

/-- Unfolding equation for `mergedSpacePostprocess`. -/
theorem mergedSpacePostprocess_def {n p : ℕ} (Z : Matrix (Fin n) (Fin p) ℝ)
    (Q : Matrix (Fin p) (Fin p) ℝ) :
    mergedSpacePostprocess Z Q = Z * Q :=
  rfl

@[simp, grind =]
theorem mergedSpacePostprocess_apply {n p : ℕ} (Z : Matrix (Fin n) (Fin p) ℝ)
    (Q : Matrix (Fin p) (Fin p) ℝ) :
    mergedSpacePostprocess Z Q = Z * Q :=
  rfl

/-- If `Q` diagonalizes the projected mass matrix $Z^\top M_m Z$ to the identity, then the
post-processed orbitals $X_{\mathrm{orth}} = Z Q$ are $M_m$-orthonormal in the merged space. -/
theorem mergedSpacePostprocess_orthonormal {n p : ℕ} (M_m : Matrix (Fin n) (Fin n) ℝ)
    (Z : Matrix (Fin n) (Fin p) ℝ) (Q : Matrix (Fin p) (Fin p) ℝ)
    (hQ : Qᵀ * rayleighRitzProj M_m Z * Q = 1) :
    rayleighRitzProj M_m (mergedSpacePostprocess Z Q) = 1 := by
  calc rayleighRitzProj M_m (mergedSpacePostprocess Z Q)
      = Qᵀ * rayleighRitzProj M_m Z * Q := by
        simp only [rayleighRitzProj_apply, mergedSpacePostprocess_apply, transpose_mul,
          Matrix.mul_assoc]
    _ = 1 := hQ

/-- If `Q` diagonalizes the projected Hamiltonian $Z^\top A_m Z$ to `diagonal lam`, then
$X_{\mathrm{orth}}^\top A_m X_{\mathrm{orth}} = \mathrm{diag}(\lambda)$. -/
theorem mergedSpacePostprocess_diagonalizes {n p : ℕ} (A_m : Matrix (Fin n) (Fin n) ℝ)
    (Z : Matrix (Fin n) (Fin p) ℝ) (Q : Matrix (Fin p) (Fin p) ℝ) (lam : Fin p → ℝ)
    (hQ : Qᵀ * rayleighRitzProj A_m Z * Q = diagonal lam) :
    rayleighRitzProj A_m (mergedSpacePostprocess Z Q) = diagonal lam := by
  calc rayleighRitzProj A_m (mergedSpacePostprocess Z Q)
      = Qᵀ * rayleighRitzProj A_m Z * Q := by
        simp only [rayleighRitzProj_apply, mergedSpacePostprocess_apply, transpose_mul,
          Matrix.mul_assoc]
    _ = diagonal lam := hQ

/-- If `Q` solves the projected generalized eigenvalue problem
$(Z^\top A_m Z) Q = (Z^\top M_m Z) Q \mathrm{diag}(\lambda)$, then the post-processed
orbitals $X_{\mathrm{orth}} = Z Q$ satisfy Galerkin residual orthogonality against $Z$. -/
theorem mergedSpacePostprocess_galerkin_residual {n p : ℕ}
    (A_m M_m : Matrix (Fin n) (Fin n) ℝ) (Z : Matrix (Fin n) (Fin p) ℝ)
    (Q : Matrix (Fin p) (Fin p) ℝ) (lam : Fin p → ℝ)
    (hgep : rayleighRitzProj A_m Z * Q = rayleighRitzProj M_m Z * Q * diagonal lam) :
    Zᵀ * (A_m * mergedSpacePostprocess Z Q -
      M_m * mergedSpacePostprocess Z Q * diagonal lam) = 0 := by
  rw [mergedSpacePostprocess_apply, Matrix.mul_sub, sub_eq_zero]
  simpa only [rayleighRitzProj_apply, Matrix.mul_assoc] using hgep

/-- When $\mathrm{span}(Z)$ is $(M_m^{-1} A_m)$-invariant ($A_m Z = M_m Z B$), the
post-processed orbitals $X_{\mathrm{orth}} = Z Q$ are exact generalized eigenvectors
$A_m X_{\mathrm{orth}} = M_m X_{\mathrm{orth}} \mathrm{diag}(\lambda)$ in the merged space. -/
theorem mergedSpacePostprocess_eigenvectors_of_invariant {n p : ℕ}
    {A_m M_m : Matrix (Fin n) (Fin n) ℝ} (hM : M_m.PosDef)
    {Z : Matrix (Fin n) (Fin p) ℝ} (hZ : Function.Injective Z.mulVec)
    (B Q : Matrix (Fin p) (Fin p) ℝ) (lam : Fin p → ℝ)
    (hinv : A_m * Z = M_m * Z * B)
    (hgep : rayleighRitzProj A_m Z * Q = rayleighRitzProj M_m Z * Q * diagonal lam) :
    A_m * mergedSpacePostprocess Z Q = M_m * mergedSpacePostprocess Z Q * diagonal lam := by
  have hG : (rayleighRitzProj M_m Z).PosDef := posDef_rayleighRitzProj hM hZ
  have hprojA : rayleighRitzProj A_m Z = rayleighRitzProj M_m Z * B := by
    calc rayleighRitzProj A_m Z
        = Zᵀ * (A_m * Z) := by simp [rayleighRitzProj_apply, Matrix.mul_assoc]
      _ = Zᵀ * (M_m * Z * B) := by rw [hinv]
      _ = rayleighRitzProj M_m Z * B := by simp [rayleighRitzProj_apply, Matrix.mul_assoc]
  have hBQ : B * Q = Q * diagonal lam := by
    ext i j
    let ej : Fin p → ℝ := Pi.single j 1
    let diff : Fin p → ℝ := (B * Q) *ᵥ ej - (Q * diagonal lam) *ᵥ ej
    have hmul : (rayleighRitzProj M_m Z) *ᵥ diff = 0 := by
      have hmat : rayleighRitzProj M_m Z * (B * Q) =
          rayleighRitzProj M_m Z * (Q * diagonal lam) := by
        calc rayleighRitzProj M_m Z * (B * Q)
            = rayleighRitzProj A_m Z * Q := by rw [← Matrix.mul_assoc, hprojA]
          _ = rayleighRitzProj M_m Z * (Q * diagonal lam) := by rw [hgep, Matrix.mul_assoc]
      dsimp only [diff]
      rw [mulVec_sub, mulVec_mulVec, mulVec_mulVec, hmat, sub_self]
    have hv0 : diff = 0 := by
      by_contra hne
      have hpos := hG.dotProduct_mulVec_pos hne
      rw [hmul, dotProduct_zero] at hpos
      exact lt_irrefl 0 hpos
    have hcomp := congrFun hv0 i
    simpa only [diff, ej, Pi.sub_apply, Pi.zero_apply, mulVec_single, op_smul_eq_smul,
      one_smul, col_apply, sub_eq_zero] using hcomp
  calc A_m * mergedSpacePostprocess Z Q
      = (A_m * Z) * Q := by rw [mergedSpacePostprocess_apply, Matrix.mul_assoc]
    _ = M_m * Z * (B * Q) := by rw [hinv, Matrix.mul_assoc]
    _ = M_m * mergedSpacePostprocess Z Q * diagonal lam := by
      rw [hBQ, mergedSpacePostprocess_apply, ← Matrix.mul_assoc, ← Matrix.mul_assoc]

/-! ### 2. HOMO--LUMO Band Gap and Three-Group Orbital Splitting -/

/-- HOMO--LUMO band gap
$E_{\mathrm{gap}} = \varepsilon_{\mathrm{LUMO}} - \varepsilon_{\mathrm{HOMO}}$
between the lowest unoccupied and highest occupied Kohn--Sham eigenvalues. -/
@[expose] def homoLumoGap (ε_homo ε_lumo : ℝ) : ℝ :=
  ε_lumo - ε_homo

/-- Function-level unfolding equation for `homoLumoGap`. -/
theorem homoLumoGap_def (ε_homo : ℝ) :
    homoLumoGap ε_homo = fun ε_lumo ↦ ε_lumo - ε_homo :=
  rfl

@[simp, grind =]
theorem homoLumoGap_apply (ε_homo ε_lumo : ℝ) :
    homoLumoGap ε_homo ε_lumo = ε_lumo - ε_homo :=
  rfl

/-- Zero-based index $N_{\mathrm{occ}} - 1$ of the highest occupied spatial orbital (HOMO) for a
system of `nEle` electrons. -/
@[expose] def homoIndex (nEle : ℕ) : ℕ :=
  occOrbitalCount nEle - 1

/-- Unfolding equation for `homoIndex`. -/
theorem homoIndex_def (nEle : ℕ) :
    homoIndex nEle = occOrbitalCount nEle - 1 :=
  rfl

@[simp, grind =]
theorem homoIndex_apply (nEle : ℕ) :
    homoIndex nEle = occOrbitalCount nEle - 1 :=
  rfl

/-- Zero-based index $N_{\mathrm{occ}}$ of the lowest unoccupied spatial orbital (LUMO) for a
system of `nEle` electrons. -/
@[expose] def lumoIndex (nEle : ℕ) : ℕ :=
  occOrbitalCount nEle

/-- Unfolding equation for `lumoIndex`. -/
theorem lumoIndex_def (nEle : ℕ) :
    lumoIndex nEle = occOrbitalCount nEle :=
  rfl

@[simp, grind =]
theorem lumoIndex_apply (nEle : ℕ) :
    lumoIndex nEle = occOrbitalCount nEle :=
  rfl

/-- For `0 < nEle`, the HOMO index is strictly smaller than the LUMO index. -/
theorem homoIndex_lt_lumoIndex {nEle : ℕ} (h : 0 < nEle) :
    homoIndex nEle < lumoIndex nEle := by
  have hpos := occOrbitalCount_pos h
  rw [homoIndex_apply, lumoIndex_apply]
  omega

/-- For nondecreasing Kohn--Sham eigenvalues `ε` and `0 < nEle`, the HOMO--LUMO gap is
nonnegative. -/
theorem homoLumoGap_nonneg_of_monotone {nEle : ℕ} (h : 0 < nEle) {ε : ℕ → ℝ} (hε : Monotone ε) :
    0 ≤ homoLumoGap (ε (homoIndex nEle)) (ε (lumoIndex nEle)) := by
  rw [homoLumoGap_apply, sub_nonneg]
  exact hε (Nat.le_of_lt (homoIndex_lt_lumoIndex h))

/-- For strictly increasing Kohn--Sham eigenvalues `ε` and `0 < nEle`, the HOMO--LUMO gap is
strictly positive. -/
theorem homoLumoGap_pos_of_strictMono {nEle : ℕ} (h : 0 < nEle) {ε : ℕ → ℝ}
    (hε : StrictMono ε) :
    0 < homoLumoGap (ε (homoIndex nEle)) (ε (lumoIndex nEle)) := by
  rw [homoLumoGap_apply, sub_pos]
  exact hε (homoIndex_lt_lumoIndex h)

/-- Three-group core-valence-LUMO orbital partition: `p₁` core orbitals, `p₂` valence orbitals
(including the HOMO), and `1` LUMO orbital account for the lowest `occOrbitalCount nEle + 1`
Kohn--Sham orbitals. -/
@[expose] def CoreValenceLumoSplit (nEle p₁ p₂ : ℕ) : Prop :=
  p₁ + p₂ + 1 = occOrbitalCount nEle + 1

@[simp, grind =]
theorem coreValenceLumoSplit_iff (nEle p₁ p₂ : ℕ) :
    CoreValenceLumoSplit nEle p₁ p₂ ↔ p₁ + p₂ + 1 = occOrbitalCount nEle + 1 :=
  Iff.rfl

/-- `CoreValenceLumoSplit nEle p₁ p₂` is equivalent to `p₁ + p₂ = occOrbitalCount nEle`. -/
theorem coreValenceLumoSplit_iff_add_eq (nEle p₁ p₂ : ℕ) :
    CoreValenceLumoSplit nEle p₁ p₂ ↔ p₁ + p₂ = occOrbitalCount nEle := by
  rw [coreValenceLumoSplit_iff]
  omega

/-- Beryllium atom ($\mathrm{Be}$, $N_{\mathrm{ele}} = 4$) admits the three-group split
`p₁ = 1` ($1s$ core), `p₂ = 1` ($2s$ HOMO valence), and `1` ($2p$ LUMO), totaling 3 orbitals. -/
theorem coreValenceLumoSplit_be : CoreValenceLumoSplit 4 1 1 := by
  rw [coreValenceLumoSplit_iff, occOrbitalCount_eq_div]

/-- Lithium hydride molecule ($\mathrm{LiH}$, $N_{\mathrm{ele}} = 4$) admits the three-group split
`p₁ = 1` (core), `p₂ = 1` (HOMO valence), and `1` (LUMO), totaling 3 orbitals. -/
theorem coreValenceLumoSplit_lih : CoreValenceLumoSplit 4 1 1 := by
  rw [coreValenceLumoSplit_iff, occOrbitalCount_eq_div]

/-- Reference NIST HOMO--LUMO gap calculation for $\mathrm{Be}$:
$-0.077178 - (-0.205744) = 0.128566$. -/
theorem be_homoLumoGap_reference :
    homoLumoGap (-0.205744) (-0.077178) = 0.128566 := by
  rw [homoLumoGap_apply]
  norm_num

/-- HOMO--LUMO gap calculation for $\mathrm{Be}$ with `split method`:
$-0.077866 - (-0.205662) = 0.127796$. -/
theorem be_homoLumoGap_split :
    homoLumoGap (-0.205662) (-0.077866) = 0.127796 := by
  rw [homoLumoGap_apply]
  norm_num

/-- HOMO--LUMO gap calculation for $\mathrm{Be}$ with `split method (+)`:
$-0.077331 - (-0.206129) = 0.128798$. -/
theorem be_homoLumoGap_split_plus :
    homoLumoGap (-0.206129) (-0.077331) = 0.128798 := by
  rw [homoLumoGap_apply]
  norm_num

/-! ### 3. Two-Stage Multi-Mesh SCF Density Mixing -/

/-- Simple linear density mixing $\rho^{(i+1)}(\mathbf{r}) = \alpha \rho^{(i)}(\mathbf{r}) +
(1 - \alpha)\rho^{\mathrm{new}}(\mathbf{r})$ with mixing parameter $\alpha$. -/
@[expose] def simpleDensityMix (α : ℝ) (ρOld ρNew : EuclideanSpace ℝ (Fin 3) → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  α * ρOld r + (1 - α) * ρNew r

/-- Function-level unfolding equation for `simpleDensityMix`. -/
theorem simpleDensityMix_def (α : ℝ) (ρOld ρNew : EuclideanSpace ℝ (Fin 3) → ℝ) :
    simpleDensityMix α ρOld ρNew = fun r ↦ α * ρOld r + (1 - α) * ρNew r :=
  rfl

@[simp, grind =]
theorem simpleDensityMix_apply (α : ℝ) (ρOld ρNew : EuclideanSpace ℝ (Fin 3) → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) :
    simpleDensityMix α ρOld ρNew r = α * ρOld r + (1 - α) * ρNew r :=
  rfl

/-- Default golden-ratio mixing parameter $\alpha = 0.618$ used in the SCF iterations. -/
@[expose] def defaultScfMixAlpha : ℝ :=
  0.618

/-- Unfolding equation for `defaultScfMixAlpha`. -/
theorem defaultScfMixAlpha_def : defaultScfMixAlpha = 0.618 :=
  rfl

/-- `defaultScfMixAlpha` is strictly positive. -/
theorem zero_lt_defaultScfMixAlpha : 0 < defaultScfMixAlpha := by
  rw [defaultScfMixAlpha_def]
  norm_num

/-- `defaultScfMixAlpha` is strictly less than `1`. -/
theorem defaultScfMixAlpha_lt_one : defaultScfMixAlpha < 1 := by
  rw [defaultScfMixAlpha_def]
  norm_num

/-- Mixing a density with itself leaves it unchanged for any mixing parameter $\alpha$. -/
@[simp, grind =]
theorem simpleDensityMix_self (α : ℝ) (ρ : EuclideanSpace ℝ (Fin 3) → ℝ) :
    simpleDensityMix α ρ ρ = ρ := by
  ext r
  rw [simpleDensityMix_apply]
  ring

/-- Simple density mixing preserves pointwise nonnegativity whenever $0 \le \alpha \le 1$. -/
theorem simpleDensityMix_nonneg {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    {ρOld ρNew : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hOld : ∀ r, 0 ≤ ρOld r) (hNew : ∀ r, 0 ≤ ρNew r)
    (r : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ simpleDensityMix α ρOld ρNew r := by
  rw [simpleDensityMix_apply]
  exact add_nonneg (mul_nonneg hα₀ (hOld r)) (mul_nonneg (sub_nonneg.mpr hα₁) (hNew r))

/-- Linear combination identity for the integral of `simpleDensityMix` over $\Omega \subseteq
\mathbb{R}^3$. -/
theorem integral_simpleDensityMix (α : ℝ) {ρOld ρNew : EuclideanSpace ℝ (Fin 3) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hOld : IntegrableOn ρOld Ω volume) (hNew : IntegrableOn ρNew Ω volume) :
    ∫ r in Ω, simpleDensityMix α ρOld ρNew r =
      α * (∫ r in Ω, ρOld r) + (1 - α) * (∫ r in Ω, ρNew r) := by
  simp only [simpleDensityMix_def]
  rw [integral_add (hOld.const_mul α) (hNew.const_mul (1 - α)),
    integral_const_mul, integral_const_mul]

/-- Simple density mixing preserves total electron charge $\int_\Omega \rho = Q$ when both the
previous and new densities integrate to $Q$ on $\Omega$. -/
theorem integral_simpleDensityMix_eq_of_eq (α : ℝ) {ρOld ρNew : EuclideanSpace ℝ (Fin 3) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {Q : ℝ}
    (hOld : IntegrableOn ρOld Ω volume) (hNew : IntegrableOn ρNew Ω volume)
    (hQOld : ∫ r in Ω, ρOld r = Q) (hQNew : ∫ r in Ω, ρNew r = Q) :
    ∫ r in Ω, simpleDensityMix α ρOld ρNew r = Q := by
  rw [integral_simpleDensityMix α hOld hNew, hQOld, hQNew]
  ring

/-- Half-step assembled electron density $\rho^{\mathrm{new},1} = \sum_{l=1}^{p_1} f_{1,l}
|\psi^{(i+1)}_{1,l}|^2 + \sum_{l=1}^{p_2} f_{2,l} |\psi^{(i)}_{2,l}|^2$ on a mesh after solving
the first Kohn--Sham subproblem. -/
@[expose] def splitHalfStepDensity (p₁ p₂ : ℕ) (f₁ : Fin p₁ → ℝ) (f₂ : Fin p₂ → ℝ)
    (ψ₁New : Fin p₁ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (ψ₂Old : Fin p₂ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  electronDensity p₁ f₁ ψ₁New r + electronDensity p₂ f₂ ψ₂Old r

/-- Function-level unfolding equation for `splitHalfStepDensity`. -/
theorem splitHalfStepDensity_def (p₁ p₂ : ℕ) (f₁ : Fin p₁ → ℝ) (f₂ : Fin p₂ → ℝ)
    (ψ₁New : Fin p₁ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (ψ₂Old : Fin p₂ → EuclideanSpace ℝ (Fin 3) → ℝ) :
    splitHalfStepDensity p₁ p₂ f₁ f₂ ψ₁New ψ₂Old =
      fun r ↦ electronDensity p₁ f₁ ψ₁New r + electronDensity p₂ f₂ ψ₂Old r :=
  rfl

@[simp, grind =]
theorem splitHalfStepDensity_apply (p₁ p₂ : ℕ) (f₁ : Fin p₁ → ℝ) (f₂ : Fin p₂ → ℝ)
    (ψ₁New : Fin p₁ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (ψ₂Old : Fin p₂ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) :
    splitHalfStepDensity p₁ p₂ f₁ f₂ ψ₁New ψ₂Old r =
      electronDensity p₁ f₁ ψ₁New r + electronDensity p₂ f₂ ψ₂Old r :=
  rfl

/-- First-stage mixed electron density $\tilde{\rho}^{(i+1)} = \alpha \rho^{(i)} +
(1 - \alpha)\rho^{\mathrm{new},1}$ on a mesh after the first Kohn--Sham solve. -/
@[expose] def splitFirstMixDensity (α : ℝ) (ρOld : EuclideanSpace ℝ (Fin 3) → ℝ)
    (p₁ p₂ : ℕ) (f₁ : Fin p₁ → ℝ) (f₂ : Fin p₂ → ℝ)
    (ψ₁New : Fin p₁ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (ψ₂Old : Fin p₂ → EuclideanSpace ℝ (Fin 3) → ℝ) :
    EuclideanSpace ℝ (Fin 3) → ℝ :=
  simpleDensityMix α ρOld (splitHalfStepDensity p₁ p₂ f₁ f₂ ψ₁New ψ₂Old)

/-- Unfolding equation for `splitFirstMixDensity`. -/
theorem splitFirstMixDensity_def (α : ℝ) (ρOld : EuclideanSpace ℝ (Fin 3) → ℝ)
    (p₁ p₂ : ℕ) (f₁ : Fin p₁ → ℝ) (f₂ : Fin p₂ → ℝ)
    (ψ₁New : Fin p₁ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (ψ₂Old : Fin p₂ → EuclideanSpace ℝ (Fin 3) → ℝ) :
    splitFirstMixDensity α ρOld p₁ p₂ f₁ f₂ ψ₁New ψ₂Old =
      simpleDensityMix α ρOld (splitHalfStepDensity p₁ p₂ f₁ f₂ ψ₁New ψ₂Old) :=
  rfl

/-- Full-step assembled electron density $\rho^{\mathrm{new},2} = \sum_{l=1}^{p_1} f_{1,l}
|\psi^{(i+1)}_{1,l}|^2 + \sum_{l=1}^{p_2} f_{2,l} |\psi^{(i+1)}_{2,l}|^2$ on a mesh after solving
both Kohn--Sham subproblems. -/
@[expose] def splitFullStepDensity (p₁ p₂ : ℕ) (f₁ : Fin p₁ → ℝ) (f₂ : Fin p₂ → ℝ)
    (ψ₁New : Fin p₁ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (ψ₂New : Fin p₂ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  electronDensity p₁ f₁ ψ₁New r + electronDensity p₂ f₂ ψ₂New r

/-- Function-level unfolding equation for `splitFullStepDensity`. -/
theorem splitFullStepDensity_def (p₁ p₂ : ℕ) (f₁ : Fin p₁ → ℝ) (f₂ : Fin p₂ → ℝ)
    (ψ₁New : Fin p₁ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (ψ₂New : Fin p₂ → EuclideanSpace ℝ (Fin 3) → ℝ) :
    splitFullStepDensity p₁ p₂ f₁ f₂ ψ₁New ψ₂New =
      fun r ↦ electronDensity p₁ f₁ ψ₁New r + electronDensity p₂ f₂ ψ₂New r :=
  rfl

@[simp, grind =]
theorem splitFullStepDensity_apply (p₁ p₂ : ℕ) (f₁ : Fin p₁ → ℝ) (f₂ : Fin p₂ → ℝ)
    (ψ₁New : Fin p₁ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (ψ₂New : Fin p₂ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) :
    splitFullStepDensity p₁ p₂ f₁ f₂ ψ₁New ψ₂New r =
      electronDensity p₁ f₁ ψ₁New r + electronDensity p₂ f₂ ψ₂New r :=
  rfl

/-- Second-stage mixed electron density $\rho^{(i+1)} = \alpha \tilde{\rho}^{(i+1)} +
(1 - \alpha)\rho^{\mathrm{new},2}$ on a mesh after both Kohn--Sham solves. -/
@[expose] def splitSecondMixDensity (α : ℝ) (ρOld : EuclideanSpace ℝ (Fin 3) → ℝ)
    (p₁ p₂ : ℕ) (f₁ : Fin p₁ → ℝ) (f₂ : Fin p₂ → ℝ)
    (ψ₁New : Fin p₁ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (ψ₂Old ψ₂New : Fin p₂ → EuclideanSpace ℝ (Fin 3) → ℝ) :
    EuclideanSpace ℝ (Fin 3) → ℝ :=
  simpleDensityMix α
    (splitFirstMixDensity α ρOld p₁ p₂ f₁ f₂ ψ₁New ψ₂Old)
    (splitFullStepDensity p₁ p₂ f₁ f₂ ψ₁New ψ₂New)

/-- Unfolding equation for `splitSecondMixDensity`. -/
theorem splitSecondMixDensity_def (α : ℝ) (ρOld : EuclideanSpace ℝ (Fin 3) → ℝ)
    (p₁ p₂ : ℕ) (f₁ : Fin p₁ → ℝ) (f₂ : Fin p₂ → ℝ)
    (ψ₁New : Fin p₁ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (ψ₂Old ψ₂New : Fin p₂ → EuclideanSpace ℝ (Fin 3) → ℝ) :
    splitSecondMixDensity α ρOld p₁ p₂ f₁ f₂ ψ₁New ψ₂Old ψ₂New =
      simpleDensityMix α
        (splitFirstMixDensity α ρOld p₁ p₂ f₁ f₂ ψ₁New ψ₂Old)
        (splitFullStepDensity p₁ p₂ f₁ f₂ ψ₁New ψ₂New) :=
  rfl

/-- Pointwise nonnegativity of `splitHalfStepDensity` for nonnegative occupation numbers. -/
theorem splitHalfStepDensity_nonneg {p₁ p₂ : ℕ} {f₁ : Fin p₁ → ℝ} {f₂ : Fin p₂ → ℝ}
    (hf₁ : ∀ l, 0 ≤ f₁ l) (hf₂ : ∀ l, 0 ≤ f₂ l)
    (ψ₁New : Fin p₁ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (ψ₂Old : Fin p₂ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ splitHalfStepDensity p₁ p₂ f₁ f₂ ψ₁New ψ₂Old r :=
  add_nonneg (electronDensity_nonneg hf₁ ψ₁New r) (electronDensity_nonneg hf₂ ψ₂Old r)

/-- Pointwise nonnegativity of `splitFullStepDensity` for nonnegative occupation numbers. -/
theorem splitFullStepDensity_nonneg {p₁ p₂ : ℕ} {f₁ : Fin p₁ → ℝ} {f₂ : Fin p₂ → ℝ}
    (hf₁ : ∀ l, 0 ≤ f₁ l) (hf₂ : ∀ l, 0 ≤ f₂ l)
    (ψ₁New : Fin p₁ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (ψ₂New : Fin p₂ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ splitFullStepDensity p₁ p₂ f₁ f₂ ψ₁New ψ₂New r :=
  add_nonneg (electronDensity_nonneg hf₁ ψ₁New r) (electronDensity_nonneg hf₂ ψ₂New r)

/-- First-stage density mixing preserves pointwise nonnegativity for $0 \le \alpha \le 1$. -/
theorem splitFirstMixDensity_nonneg {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    {ρOld : EuclideanSpace ℝ (Fin 3) → ℝ} (hOld : ∀ r, 0 ≤ ρOld r)
    {p₁ p₂ : ℕ} {f₁ : Fin p₁ → ℝ} {f₂ : Fin p₂ → ℝ}
    (hf₁ : ∀ l, 0 ≤ f₁ l) (hf₂ : ∀ l, 0 ≤ f₂ l)
    (ψ₁New : Fin p₁ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (ψ₂Old : Fin p₂ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ splitFirstMixDensity α ρOld p₁ p₂ f₁ f₂ ψ₁New ψ₂Old r :=
  simpleDensityMix_nonneg hα₀ hα₁ hOld
    (splitHalfStepDensity_nonneg hf₁ hf₂ ψ₁New ψ₂Old) r

/-- Second-stage density mixing preserves pointwise nonnegativity for $0 \le \alpha \le 1$. -/
theorem splitSecondMixDensity_nonneg {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    {ρOld : EuclideanSpace ℝ (Fin 3) → ℝ} (hOld : ∀ r, 0 ≤ ρOld r)
    {p₁ p₂ : ℕ} {f₁ : Fin p₁ → ℝ} {f₂ : Fin p₂ → ℝ}
    (hf₁ : ∀ l, 0 ≤ f₁ l) (hf₂ : ∀ l, 0 ≤ f₂ l)
    (ψ₁New : Fin p₁ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (ψ₂Old ψ₂New : Fin p₂ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ splitSecondMixDensity α ρOld p₁ p₂ f₁ f₂ ψ₁New ψ₂Old ψ₂New r :=
  simpleDensityMix_nonneg hα₀ hα₁
    (splitFirstMixDensity_nonneg hα₀ hα₁ hOld hf₁ hf₂ ψ₁New ψ₂Old)
    (splitFullStepDensity_nonneg hf₁ hf₂ ψ₁New ψ₂New) r

/-- Pointwise nonnegativity propagates through both SCF mixing stages across all three meshes
$(\mathcal{T}_1, \mathcal{T}_2, \mathcal{T}_H)$. -/
theorem threeMeshScf_nonneg {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    {ρ₁Old ρ₂Old ρHOld : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hρ₁ : ∀ r, 0 ≤ ρ₁Old r) (hρ₂ : ∀ r, 0 ≤ ρ₂Old r) (hρH : ∀ r, 0 ≤ ρHOld r)
    {p₁ p₂ : ℕ} {f₁ : Fin p₁ → ℝ} {f₂ : Fin p₂ → ℝ}
    (hf₁ : ∀ l, 0 ≤ f₁ l) (hf₂ : ∀ l, 0 ≤ f₂ l)
    (ψ₁New ψ₁NewOn2 ψ₁NewOnH : Fin p₁ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (ψ₂OldOn1 ψ₂Old ψ₂OldOnH ψ₂NewOn1 ψ₂New ψ₂NewOnH : Fin p₂ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ splitFirstMixDensity α ρ₁Old p₁ p₂ f₁ f₂ ψ₁New ψ₂OldOn1 r ∧
      0 ≤ splitFirstMixDensity α ρ₂Old p₁ p₂ f₁ f₂ ψ₁NewOn2 ψ₂Old r ∧
      0 ≤ splitFirstMixDensity α ρHOld p₁ p₂ f₁ f₂ ψ₁NewOnH ψ₂OldOnH r ∧
      0 ≤ splitSecondMixDensity α ρ₁Old p₁ p₂ f₁ f₂ ψ₁New ψ₂OldOn1 ψ₂NewOn1 r ∧
      0 ≤ splitSecondMixDensity α ρ₂Old p₁ p₂ f₁ f₂ ψ₁NewOn2 ψ₂Old ψ₂New r ∧
      0 ≤ splitSecondMixDensity α ρHOld p₁ p₂ f₁ f₂ ψ₁NewOnH ψ₂OldOnH ψ₂NewOnH r :=
  ⟨splitFirstMixDensity_nonneg hα₀ hα₁ hρ₁ hf₁ hf₂ ψ₁New ψ₂OldOn1 r,
   splitFirstMixDensity_nonneg hα₀ hα₁ hρ₂ hf₁ hf₂ ψ₁NewOn2 ψ₂Old r,
   splitFirstMixDensity_nonneg hα₀ hα₁ hρH hf₁ hf₂ ψ₁NewOnH ψ₂OldOnH r,
   splitSecondMixDensity_nonneg hα₀ hα₁ hρ₁ hf₁ hf₂ ψ₁New ψ₂OldOn1 ψ₂NewOn1 r,
   splitSecondMixDensity_nonneg hα₀ hα₁ hρ₂ hf₁ hf₂ ψ₁NewOn2 ψ₂Old ψ₂New r,
   splitSecondMixDensity_nonneg hα₀ hα₁ hρH hf₁ hf₂ ψ₁NewOnH ψ₂OldOnH ψ₂NewOnH r⟩

/-- Charge conservation in the first SCF mixing stage: if $\rho^{(i)}$ and the assembled
half-step density $\rho^{\mathrm{new},1}$ both integrate to $Q$ on $\Omega$, then
$\int_\Omega \tilde{\rho}^{(i+1)} = Q$. -/
theorem integral_splitFirstMixDensity_eq (α : ℝ)
    {ρOld : EuclideanSpace ℝ (Fin 3) → ℝ}
    {p₁ p₂ : ℕ} {f₁ : Fin p₁ → ℝ} {f₂ : Fin p₂ → ℝ}
    {ψ₁New : Fin p₁ → EuclideanSpace ℝ (Fin 3) → ℝ}
    {ψ₂Old : Fin p₂ → EuclideanSpace ℝ (Fin 3) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {Q : ℝ}
    (hOld : IntegrableOn ρOld Ω volume)
    (hHalf : IntegrableOn (splitHalfStepDensity p₁ p₂ f₁ f₂ ψ₁New ψ₂Old) Ω volume)
    (hQOld : ∫ r in Ω, ρOld r = Q)
    (hQHalf : ∫ r in Ω, splitHalfStepDensity p₁ p₂ f₁ f₂ ψ₁New ψ₂Old r = Q) :
    ∫ r in Ω, splitFirstMixDensity α ρOld p₁ p₂ f₁ f₂ ψ₁New ψ₂Old r = Q :=
  integral_simpleDensityMix_eq_of_eq α hOld hHalf hQOld hQHalf

/-- Charge conservation through both SCF mixing stages: if $\rho^{(i)}$,
$\rho^{\mathrm{new},1}$, and $\rho^{\mathrm{new},2}$ all integrate to $Q$ on $\Omega$, then
$\int_\Omega \rho^{(i+1)} = Q$. -/
theorem integral_splitSecondMixDensity_eq (α : ℝ)
    {ρOld : EuclideanSpace ℝ (Fin 3) → ℝ}
    {p₁ p₂ : ℕ} {f₁ : Fin p₁ → ℝ} {f₂ : Fin p₂ → ℝ}
    {ψ₁New : Fin p₁ → EuclideanSpace ℝ (Fin 3) → ℝ}
    {ψ₂Old ψ₂New : Fin p₂ → EuclideanSpace ℝ (Fin 3) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {Q : ℝ}
    (hOld : IntegrableOn ρOld Ω volume)
    (hHalf : IntegrableOn (splitHalfStepDensity p₁ p₂ f₁ f₂ ψ₁New ψ₂Old) Ω volume)
    (hFull : IntegrableOn (splitFullStepDensity p₁ p₂ f₁ f₂ ψ₁New ψ₂New) Ω volume)
    (hQOld : ∫ r in Ω, ρOld r = Q)
    (hQHalf : ∫ r in Ω, splitHalfStepDensity p₁ p₂ f₁ f₂ ψ₁New ψ₂Old r = Q)
    (hQFull : ∫ r in Ω, splitFullStepDensity p₁ p₂ f₁ f₂ ψ₁New ψ₂New r = Q) :
    ∫ r in Ω, splitSecondMixDensity α ρOld p₁ p₂ f₁ f₂ ψ₁New ψ₂Old ψ₂New r = Q := by
  have hFirstInt : IntegrableOn (splitFirstMixDensity α ρOld p₁ p₂ f₁ f₂ ψ₁New ψ₂Old) Ω volume :=
    (hOld.const_mul α).add (hHalf.const_mul (1 - α))
  exact integral_simpleDensityMix_eq_of_eq α hFirstInt hFull
    (integral_splitFirstMixDensity_eq α hOld hHalf hQOld hQHalf) hQFull

/-- Total electron charge $Q$ on $\Omega$ is conserved across both SCF mixing stages on all
three meshes $(\mathcal{T}_1, \mathcal{T}_2, \mathcal{T}_H)$. -/
theorem threeMeshScf_charge_conserved (α : ℝ)
    {ρ₁Old ρ₂Old ρHOld : EuclideanSpace ℝ (Fin 3) → ℝ}
    {p₁ p₂ : ℕ} {f₁ : Fin p₁ → ℝ} {f₂ : Fin p₂ → ℝ}
    {ψ₁New ψ₁NewOn2 ψ₁NewOnH : Fin p₁ → EuclideanSpace ℝ (Fin 3) → ℝ}
    {ψ₂OldOn1 ψ₂Old ψ₂OldOnH ψ₂NewOn1 ψ₂New ψ₂NewOnH : Fin p₂ → EuclideanSpace ℝ (Fin 3) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {Q : ℝ}
    (hρ₁Int : IntegrableOn ρ₁Old Ω volume)
    (hρ₂Int : IntegrableOn ρ₂Old Ω volume)
    (hρHInt : IntegrableOn ρHOld Ω volume)
    (hHalf₁Int : IntegrableOn (splitHalfStepDensity p₁ p₂ f₁ f₂ ψ₁New ψ₂OldOn1) Ω volume)
    (hHalf₂Int : IntegrableOn (splitHalfStepDensity p₁ p₂ f₁ f₂ ψ₁NewOn2 ψ₂Old) Ω volume)
    (hHalfHInt : IntegrableOn (splitHalfStepDensity p₁ p₂ f₁ f₂ ψ₁NewOnH ψ₂OldOnH) Ω volume)
    (hFull₁Int : IntegrableOn (splitFullStepDensity p₁ p₂ f₁ f₂ ψ₁New ψ₂NewOn1) Ω volume)
    (hFull₂Int : IntegrableOn (splitFullStepDensity p₁ p₂ f₁ f₂ ψ₁NewOn2 ψ₂New) Ω volume)
    (hFullHInt : IntegrableOn (splitFullStepDensity p₁ p₂ f₁ f₂ ψ₁NewOnH ψ₂NewOnH) Ω volume)
    (hQρ₁ : ∫ r in Ω, ρ₁Old r = Q)
    (hQρ₂ : ∫ r in Ω, ρ₂Old r = Q)
    (hQρH : ∫ r in Ω, ρHOld r = Q)
    (hQHalf₁ : ∫ r in Ω, splitHalfStepDensity p₁ p₂ f₁ f₂ ψ₁New ψ₂OldOn1 r = Q)
    (hQHalf₂ : ∫ r in Ω, splitHalfStepDensity p₁ p₂ f₁ f₂ ψ₁NewOn2 ψ₂Old r = Q)
    (hQHalfH : ∫ r in Ω, splitHalfStepDensity p₁ p₂ f₁ f₂ ψ₁NewOnH ψ₂OldOnH r = Q)
    (hQFull₁ : ∫ r in Ω, splitFullStepDensity p₁ p₂ f₁ f₂ ψ₁New ψ₂NewOn1 r = Q)
    (hQFull₂ : ∫ r in Ω, splitFullStepDensity p₁ p₂ f₁ f₂ ψ₁NewOn2 ψ₂New r = Q)
    (hQFullH : ∫ r in Ω, splitFullStepDensity p₁ p₂ f₁ f₂ ψ₁NewOnH ψ₂NewOnH r = Q) :
    (∫ r in Ω, splitSecondMixDensity α ρ₁Old p₁ p₂ f₁ f₂ ψ₁New ψ₂OldOn1 ψ₂NewOn1 r = Q) ∧
      (∫ r in Ω, splitSecondMixDensity α ρ₂Old p₁ p₂ f₁ f₂ ψ₁NewOn2 ψ₂Old ψ₂New r = Q) ∧
      (∫ r in Ω, splitSecondMixDensity α ρHOld p₁ p₂ f₁ f₂ ψ₁NewOnH ψ₂OldOnH ψ₂NewOnH r = Q) :=
  ⟨integral_splitSecondMixDensity_eq α hρ₁Int hHalf₁Int hFull₁Int hQρ₁ hQHalf₁ hQFull₁,
   integral_splitSecondMixDensity_eq α hρ₂Int hHalf₂Int hFull₂Int hQρ₂ hQHalf₂ hQFull₂,
   integral_splitSecondMixDensity_eq α hρHInt hHalfHInt hFullHInt hQρH hQHalfH hQFullH⟩

/-- $L^2(\Omega)$ norm
$\|f\|_{L^2(\Omega)} = \sqrt{\int_\Omega f(\mathbf{r})^2\,\mathrm{d}\mathbf{r}}$
on $\Omega \subseteq \mathbb{R}^3$. -/
@[expose] def l2NormOn (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (f : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  Real.sqrt (∫ r in Ω, (f r) ^ 2)

/-- Unfolding equation for `l2NormOn`. -/
theorem l2NormOn_def (Ω : Set (EuclideanSpace ℝ (Fin 3))) (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    l2NormOn Ω f = Real.sqrt (∫ r in Ω, (f r) ^ 2) :=
  rfl

/-- `l2NormOn Ω f` is always nonnegative. -/
theorem l2NormOn_nonneg (Ω : Set (EuclideanSpace ℝ (Fin 3))) (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    0 ≤ l2NormOn Ω f :=
  Real.sqrt_nonneg _

/-- `l2NormOn Ω` vanishes on the zero function. -/
@[simp, grind =]
theorem l2NormOn_zero (Ω : Set (EuclideanSpace ℝ (Fin 3))) :
    l2NormOn Ω 0 = 0 := by
  simp [l2NormOn_def]

/-- Two-stage multi-mesh SCF stopping residual
$\Delta\rho = \|\tilde{\rho}_1^{(i+1)} - \rho_1^{(i)}\|_{L^2(\Omega)} +
\|\rho_2^{(i+1)} - \tilde{\rho}_2^{(i+1)}\|_{L^2(\Omega)}$. -/
@[expose] def splitScfResidual (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (ρ₁Old ρ₁Half ρ₂Half ρ₂NewMix : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  l2NormOn Ω (fun r ↦ ρ₁Half r - ρ₁Old r) + l2NormOn Ω (fun r ↦ ρ₂NewMix r - ρ₂Half r)

/-- Unfolding equation for `splitScfResidual`. -/
theorem splitScfResidual_def (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (ρ₁Old ρ₁Half ρ₂Half ρ₂NewMix : EuclideanSpace ℝ (Fin 3) → ℝ) :
    splitScfResidual Ω ρ₁Old ρ₁Half ρ₂Half ρ₂NewMix =
      l2NormOn Ω (fun r ↦ ρ₁Half r - ρ₁Old r) + l2NormOn Ω (fun r ↦ ρ₂NewMix r - ρ₂Half r) :=
  rfl

/-- The two-stage SCF stopping residual is always nonnegative. -/
theorem splitScfResidual_nonneg (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (ρ₁Old ρ₁Half ρ₂Half ρ₂NewMix : EuclideanSpace ℝ (Fin 3) → ℝ) :
    0 ≤ splitScfResidual Ω ρ₁Old ρ₁Half ρ₂Half ρ₂NewMix :=
  add_nonneg (l2NormOn_nonneg Ω _) (l2NormOn_nonneg Ω _)

/-- When both squared density differences are integrable on $\Omega$, the stopping residual
$\Delta\rho$ vanishes if and only if $\tilde{\rho}_1^{(i+1)} = \rho_1^{(i)}$ and
$\rho_2^{(i+1)} = \tilde{\rho}_2^{(i+1)}$ almost everywhere on $\Omega$. -/
theorem splitScfResidual_eq_zero_iff {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {ρ₁Old ρ₁Half ρ₂Half ρ₂NewMix : EuclideanSpace ℝ (Fin 3) → ℝ}
    (h₁ : IntegrableOn (fun r ↦ (ρ₁Half r - ρ₁Old r) ^ 2) Ω volume)
    (h₂ : IntegrableOn (fun r ↦ (ρ₂NewMix r - ρ₂Half r) ^ 2) Ω volume) :
    splitScfResidual Ω ρ₁Old ρ₁Half ρ₂Half ρ₂NewMix = 0 ↔
      (∀ᵐ r ∂volume.restrict Ω, ρ₁Half r = ρ₁Old r) ∧
        (∀ᵐ r ∂volume.restrict Ω, ρ₂NewMix r = ρ₂Half r) := by
  have h1nonneg : 0 ≤ ∫ r in Ω, (ρ₁Half r - ρ₁Old r) ^ 2 :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have h2nonneg : 0 ≤ ∫ r in Ω, (ρ₂NewMix r - ρ₂Half r) ^ 2 :=
    integral_nonneg fun _ ↦ sq_nonneg _
  rw [splitScfResidual_def,
    add_eq_zero_iff_of_nonneg (l2NormOn_nonneg Ω _) (l2NormOn_nonneg Ω _),
    l2NormOn_def, l2NormOn_def, Real.sqrt_eq_zero h1nonneg, Real.sqrt_eq_zero h2nonneg,
    integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) h₁,
    integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) h₂]
  refine and_congr ?_ ?_ <;>
    exact ⟨fun hae ↦ hae.mono fun r hr ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp hr),
      fun hae ↦ hae.mono fun r hr ↦ by simp [hr]⟩

/-- Fixed-point invariance of the first mixing stage: when the half-step assembled density
equals $\rho^{(i)}$, $\tilde{\rho}^{(i+1)} = \rho^{(i)}$. -/
theorem splitFirstMixDensity_eq_of_fixed_point (α : ℝ)
    {ρOld : EuclideanSpace ℝ (Fin 3) → ℝ}
    {p₁ p₂ : ℕ} {f₁ : Fin p₁ → ℝ} {f₂ : Fin p₂ → ℝ}
    {ψ₁New : Fin p₁ → EuclideanSpace ℝ (Fin 3) → ℝ}
    {ψ₂Old : Fin p₂ → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hHalf : splitHalfStepDensity p₁ p₂ f₁ f₂ ψ₁New ψ₂Old = ρOld) :
    splitFirstMixDensity α ρOld p₁ p₂ f₁ f₂ ψ₁New ψ₂Old = ρOld := by
  rw [splitFirstMixDensity_def, hHalf, simpleDensityMix_self]

/-- Fixed-point invariance of both mixing stages: when both $\rho^{\mathrm{new},1}$ and
$\rho^{\mathrm{new},2}$ equal $\rho^{(i)}$, $\rho^{(i+1)} = \rho^{(i)}$. -/
theorem splitSecondMixDensity_eq_of_fixed_point (α : ℝ)
    {ρOld : EuclideanSpace ℝ (Fin 3) → ℝ}
    {p₁ p₂ : ℕ} {f₁ : Fin p₁ → ℝ} {f₂ : Fin p₂ → ℝ}
    {ψ₁New : Fin p₁ → EuclideanSpace ℝ (Fin 3) → ℝ}
    {ψ₂Old ψ₂New : Fin p₂ → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hHalf : splitHalfStepDensity p₁ p₂ f₁ f₂ ψ₁New ψ₂Old = ρOld)
    (hFull : splitFullStepDensity p₁ p₂ f₁ f₂ ψ₁New ψ₂New = ρOld) :
    splitSecondMixDensity α ρOld p₁ p₂ f₁ f₂ ψ₁New ψ₂Old ψ₂New = ρOld := by
  rw [splitSecondMixDensity_def, splitFirstMixDensity_eq_of_fixed_point α hHalf, hFull,
    simpleDensityMix_self]

/-- At a self-consistent fixed point on meshes $\mathcal{T}_1$ and $\mathcal{T}_2$, the
two-stage SCF stopping residual `splitScfResidual` vanishes identically. -/
theorem splitScfResidual_eq_zero_of_fixed_point (Ω : Set (EuclideanSpace ℝ (Fin 3))) (α : ℝ)
    {ρ₁Old ρ₂Old : EuclideanSpace ℝ (Fin 3) → ℝ}
    {p₁ p₂ : ℕ} {f₁ : Fin p₁ → ℝ} {f₂ : Fin p₂ → ℝ}
    {ψ₁New ψ₁NewOn2 : Fin p₁ → EuclideanSpace ℝ (Fin 3) → ℝ}
    {ψ₂OldOn1 ψ₂Old ψ₂New : Fin p₂ → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hHalf₁ : splitHalfStepDensity p₁ p₂ f₁ f₂ ψ₁New ψ₂OldOn1 = ρ₁Old)
    (hHalf₂ : splitHalfStepDensity p₁ p₂ f₁ f₂ ψ₁NewOn2 ψ₂Old = ρ₂Old)
    (hFull₂ : splitFullStepDensity p₁ p₂ f₁ f₂ ψ₁NewOn2 ψ₂New = ρ₂Old) :
    splitScfResidual Ω ρ₁Old
      (splitFirstMixDensity α ρ₁Old p₁ p₂ f₁ f₂ ψ₁New ψ₂OldOn1)
      (splitFirstMixDensity α ρ₂Old p₁ p₂ f₁ f₂ ψ₁NewOn2 ψ₂Old)
      (splitSecondMixDensity α ρ₂Old p₁ p₂ f₁ f₂ ψ₁NewOn2 ψ₂Old ψ₂New) = 0 := by
  rw [splitFirstMixDensity_eq_of_fixed_point α hHalf₁,
    splitFirstMixDensity_eq_of_fixed_point α hHalf₂,
    splitSecondMixDensity_eq_of_fixed_point α hHalf₂ hFull₂]
  simp only [splitScfResidual_def, sub_self]
  change l2NormOn Ω 0 + l2NormOn Ω 0 = 0
  simp

end Papers.arxiv_2411_04661
