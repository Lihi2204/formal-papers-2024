module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinbo Li and Christopher Phillips, "Detailed
   Error Analysis of the HHL Algorithm", arXiv:2401.17182 (v1),
   https://arxiv.org/abs/2401.17182. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_17182.AmplitudeBounds
public import Papers.arxiv_2401_17182.Circuit
public import Papers.arxiv_2401_17182.FilterLipschitz

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Error Analysis Under Flag Post-Selection onto `span{|well⟩, |ill⟩}`

Formalizes Section 4.2 and the
second claim of Theorem 1 of *Detailed Error Analysis of the HHL
Algorithm* (`arXiv:2401.17182v1` by Xinbo Li and Christopher Phillips) under standard Lean axioms:

- The orthogonal projection `projWellIll` onto the three-register subspace where the qutrit flag
  register lies in `span{|well⟩, |ill⟩}`, its idempotence, self-adjointness, commutation with
  lifted input-clock unitaries `liftICOp U` and inverse QPE, and the projected flag ket
  `flagWellIll`;
- Eigenbasis and QPE expectation operators `HHLCircuit.expectEig` and `HHLCircuit.expectQPE`,
  ideal and practical post-selection probabilities `HHLCircuit.idealProbWellIll` (`p̄`) and
  `HHLCircuit.practicalProbWellIll` (`p`), normalized post-selected states
  `HHLCircuit.idealPostSelectWellIll` and `HHLCircuit.practicalPostSelectWellIll`, and their exact
  inner-product identity;
- The algebraic fidelity lower bound in terms of the squared filter-difference expectation and
  cross-difference expectation, together with the phase-error relative filter-difference bound;
- Unwrapped and wrapped QPE phase-error moment bounds for `t₀ ≤ π T` and eigenvalues in
  `[1 / κ, 1]`, yielding `O(κ / t₀)` bounds on the cross-term ratio, relative post-selection
  probability error, and Euclidean state error `‖|x⟩ - |x̄⟩‖`.

## Main declarations

- `Papers.arxiv_2401_17182.flagProjWellIll`, `Papers.arxiv_2401_17182.projWellIll`,
  `Papers.arxiv_2401_17182.flagWellIll`: orthogonal projection onto `span{|well⟩, |ill⟩}` on the
  flag register and composite three-register space, and projected flag ket.
- `Papers.arxiv_2401_17182.HHLCircuit.expectEig`,
  `Papers.arxiv_2401_17182.HHLCircuit.expectQPE`: expectation functionals with respect to
  `‖β_j‖^2` and `‖β_j‖^2 ‖α_{k|j}‖^2`.
- `Papers.arxiv_2401_17182.HHLCircuit.idealProbWellIll`,
  `Papers.arxiv_2401_17182.HHLCircuit.practicalProbWellIll`,
  `Papers.arxiv_2401_17182.HHLCircuit.idealPostSelectWellIll`,
  `Papers.arxiv_2401_17182.HHLCircuit.practicalPostSelectWellIll`: post-selection success
  probabilities and normalized post-selected states.
- `Papers.arxiv_2401_17182.HHLCircuit.re_inner_postSelectWellIll_ge_one_sub_terms`: algebraic
  fidelity lower bound prior to asymptotic estimation.
- `Papers.arxiv_2401_17182.postSelectDiffConst`,
  `Papers.arxiv_2401_17182.postSelectErrorConst`: universal constants in the post-selected error
  bounds.
- `HHLCircuit.re_inner_practicalPostSelectWellIll_idealPostSelectWellIll_ge`,
  `HHLCircuit.norm_practicalPostSelectWellIll_sub_idealPostSelectWellIll_le`: quadratic fidelity
  lower bound and `O(κ / t₀)` Euclidean distance bound under post-selection onto
  `span{|well⟩, |ill⟩}`.

## Source correspondence

- `manuscript.tex` (`arXiv:2401.17182v1`), and
  `\label{eq: ratio 2 in Term 2}`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators ComplexInnerProductSpace

namespace Papers.arxiv_2401_17182

private lemma inner_single_eq_ite {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ι) :
    ⟪(EuclideanSpace.single a (1 : ℂ) : EuclideanSpace ℂ ι),
      EuclideanSpace.single b (1 : ℂ)⟫ = if a = b then (1 : ℂ) else 0 := by
  simp [EuclideanSpace.inner_single_left, PiLp.single_apply]

/-! ### Orthogonal Flag Projection onto `span{|well⟩, |ill⟩}` -/

private noncomputable def flagProjWellIllLinear :
    EuclideanSpace ℂ FlagQutrit →ₗ[ℂ] EuclideanSpace ℂ FlagQutrit where
  toFun χ := WithLp.toLp 2 fun s : FlagQutrit ↦
    if s = FlagQutrit.nothing then 0 else χ s
  map_add' χ₁ χ₂ := by
    apply PiLp.ext; intro s
    change (if s = FlagQutrit.nothing then 0 else (χ₁ + χ₂) s) =
      (if s = FlagQutrit.nothing then 0 else χ₁ s) +
        (if s = FlagQutrit.nothing then 0 else χ₂ s)
    split_ifs <;> simp
  map_smul' c χ := by
    apply PiLp.ext; intro s
    change (if s = FlagQutrit.nothing then 0 else (c • χ) s) =
      c * (if s = FlagQutrit.nothing then 0 else χ s)
    split_ifs <;> simp

/-- Orthogonal projection on the qutrit flag register `EuclideanSpace ℂ FlagQutrit` zeroing the
`FlagQutrit.nothing` component and preserving `FlagQutrit.well` and `FlagQutrit.ill`. -/
noncomputable def flagProjWellIll :
    EuclideanSpace ℂ FlagQutrit →L[ℂ] EuclideanSpace ℂ FlagQutrit :=
  flagProjWellIllLinear.toContinuousLinearMap

@[simp]
theorem flagProjWellIll_apply (χ : EuclideanSpace ℂ FlagQutrit) (s : FlagQutrit) :
    flagProjWellIll χ s = if s = FlagQutrit.nothing then 0 else χ s := by rfl

/-- Idempotence of the qutrit projection `flagProjWellIll`. -/
@[simp]
theorem flagProjWellIll_idem (χ : EuclideanSpace ℂ FlagQutrit) :
    flagProjWellIll (flagProjWellIll χ) = flagProjWellIll χ := by
  apply PiLp.ext; intro s; simp only [flagProjWellIll_apply]; split_ifs <;> rfl

private noncomputable def projWellIllLinear {N T : ℕ} :
    HHLState N T →ₗ[ℂ] HHLState N T where
  toFun Ψ := WithLp.toLp 2 fun idx : Fin N × Fin T × FlagQutrit ↦
    if idx.2.2 = FlagQutrit.nothing then 0 else Ψ idx
  map_add' Ψ₁ Ψ₂ := by
    apply PiLp.ext; rintro ⟨i, k, s⟩
    change (if s = FlagQutrit.nothing then 0 else (Ψ₁ + Ψ₂) (i, k, s)) =
      (if s = FlagQutrit.nothing then 0 else Ψ₁ (i, k, s)) +
        (if s = FlagQutrit.nothing then 0 else Ψ₂ (i, k, s))
    split_ifs <;> simp
  map_smul' c Ψ := by
    apply PiLp.ext; rintro ⟨i, k, s⟩
    change (if s = FlagQutrit.nothing then 0 else (c • Ψ) (i, k, s)) =
      c * (if s = FlagQutrit.nothing then 0 else Ψ (i, k, s))
    split_ifs <;> simp

/-- Orthogonal projection on the three-register space `HHLState N T` onto the subspace where the
flag qutrit lies in `span{|well⟩, |ill⟩}`. -/
noncomputable def projWellIll {N T : ℕ} : HHLState N T →L[ℂ] HHLState N T :=
  projWellIllLinear.toContinuousLinearMap

@[simp]
theorem projWellIll_apply {N T : ℕ} (Ψ : HHLState N T)
    (i : Fin N) (k : Fin T) (s : FlagQutrit) :
    projWellIll Ψ (i, k, s) = if s = FlagQutrit.nothing then 0 else Ψ (i, k, s) := by rfl

/-- Idempotence `projWellIll (projWellIll Ψ) = projWellIll Ψ` of the subspace projection. -/
@[simp]
theorem projWellIll_idem {N T : ℕ} (Ψ : HHLState N T) :
    projWellIll (projWellIll Ψ) = projWellIll Ψ := by
  apply PiLp.ext; rintro ⟨i, k, s⟩; simp only [projWellIll_apply]; split_ifs <;> rfl

/-- Self-adjointness `⟪projWellIll Ψ₁, Ψ₂⟫ = ⟪Ψ₁, projWellIll Ψ₂⟫` of `projWellIll`. -/
theorem inner_projWellIll_eq {N T : ℕ} (Ψ₁ Ψ₂ : HHLState N T) :
    ⟪projWellIll Ψ₁, Ψ₂⟫ = ⟪Ψ₁, projWellIll Ψ₂⟫ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦
    Finset.sum_congr rfl fun s _ ↦ ?_
  change Ψ₂ (i, k, s) * (starRingEnd ℂ) (projWellIll Ψ₁ (i, k, s)) =
    projWellIll Ψ₂ (i, k, s) * (starRingEnd ℂ) (Ψ₁ (i, k, s))
  rw [projWellIll_apply, projWellIll_apply]; split_ifs <;> simp

/-- Projection inner-product identity
`⟪projWellIll Ψ₁, projWellIll Ψ₂⟫ = ⟪projWellIll Ψ₁, Ψ₂⟫`. -/
theorem inner_projWellIll_projWellIll {N T : ℕ} (Ψ₁ Ψ₂ : HHLState N T) :
    ⟪projWellIll Ψ₁, projWellIll Ψ₂⟫ = ⟪projWellIll Ψ₁, Ψ₂⟫ := by
  rw [← inner_projWellIll_eq, projWellIll_idem]

/-- Squared-norm identity `‖projWellIll Ψ‖^2 = Re ⟪projWellIll Ψ, Ψ⟫` for `projWellIll`. -/
theorem norm_sq_projWellIll {N T : ℕ} (Ψ : HHLState N T) :
    ‖projWellIll Ψ‖ ^ 2 = (⟪projWellIll Ψ, Ψ⟫).re := by
  have h : ((‖projWellIll Ψ‖ ^ 2 : ℝ) : ℂ) = ⟪projWellIll Ψ, Ψ⟫ := by
    rw [Complex.ofReal_pow, ← inner_projWellIll_projWellIll]
    exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (projWellIll Ψ)).symm
  have hre := congrArg Complex.re h
  rwa [Complex.ofReal_re] at hre

/-- Action of `projWellIll` on a tensor-product ket `ketProd ψ φ χ`. -/
@[simp]
theorem projWellIll_ketProd {N T : ℕ} (ψ : EuclideanSpace ℂ (Fin N))
    (φ : EuclideanSpace ℂ (Fin T)) (χ : EuclideanSpace ℂ FlagQutrit) :
    projWellIll (ketProd ψ φ χ) = ketProd ψ φ (flagProjWellIll χ) := by
  apply PiLp.ext; rintro ⟨i, k, s⟩
  rw [projWellIll_apply, ketProd_apply, ketProd_apply, flagProjWellIll_apply]
  split_ifs <;> simp

/-- Commutation of `projWellIll` with lifted input-clock unitaries `liftICOp U`. -/
theorem projWellIll_liftICOp {N T : ℕ}
    (U : EuclideanSpace ℂ (Fin N × Fin T) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin N × Fin T))
    (Ψ : HHLState N T) :
    projWellIll (liftICOp U Ψ) = liftICOp U (projWellIll Ψ) := by
  apply PiLp.ext; rintro ⟨i, k, s⟩
  rw [projWellIll_apply, liftICOp_apply, liftICOp_apply]
  split_ifs with hs
  · have hzero : (WithLp.toLp 2 fun p : Fin N × Fin T ↦ projWellIll Ψ (p.1, p.2, s)) = 0 := by
      apply PiLp.ext; rintro ⟨a, b⟩; simp [projWellIll_apply, hs]
    rw [hzero, map_zero]; rfl
  · have hslice : (WithLp.toLp 2 fun p : Fin N × Fin T ↦ projWellIll Ψ (p.1, p.2, s)) =
        WithLp.toLp 2 fun p : Fin N × Fin T ↦ Ψ (p.1, p.2, s) := by
      apply PiLp.ext; rintro ⟨a, b⟩; simp [projWellIll_apply, hs]
    rw [hslice]

/-- Projected flag ket `f(λ)|well⟩ + g(λ)|ill⟩` in `span{|well⟩, |ill⟩}`. -/
noncomputable def flagWellIll (κTilde lam : ℝ) : EuclideanSpace ℂ FlagQutrit :=
  (filterF κTilde lam : ℂ) • flagBasis FlagQutrit.well +
    (filterG κTilde lam : ℂ) • flagBasis FlagQutrit.ill

theorem flagWellIll_def (κTilde lam : ℝ) :
    flagWellIll κTilde lam =
      (filterF κTilde lam : ℂ) • flagBasis FlagQutrit.well +
        (filterG κTilde lam : ℂ) • flagBasis FlagQutrit.ill := by rfl

@[simp]
theorem flagWellIll_apply_nothing (κTilde lam : ℝ) :
    flagWellIll κTilde lam FlagQutrit.nothing = 0 := by simp [flagWellIll]

@[simp]
theorem flagWellIll_apply_well (κTilde lam : ℝ) :
    flagWellIll κTilde lam FlagQutrit.well = (filterF κTilde lam : ℂ) := by simp [flagWellIll]

@[simp]
theorem flagWellIll_apply_ill (κTilde lam : ℝ) :
    flagWellIll κTilde lam FlagQutrit.ill = (filterG κTilde lam : ℂ) := by simp [flagWellIll]

/-- Projecting `flagState κTilde lam` onto `span{|well⟩, |ill⟩}` yields `flagWellIll κTilde lam`.
-/
@[simp]
theorem flagProjWellIll_flagState (κTilde lam : ℝ) :
    flagProjWellIll (flagState κTilde lam) = flagWellIll κTilde lam := by
  apply PiLp.ext; intro s; cases s <;> simp

/-- Action of `projWellIll` on a product ket carrying `flagState κTilde lam` on the flag register.
-/
theorem projWellIll_ketProd_flagState {N T : ℕ} (ψ : EuclideanSpace ℂ (Fin N))
    (φ : EuclideanSpace ℂ (Fin T)) (κTilde lam : ℝ) :
    projWellIll (ketProd ψ φ (flagState κTilde lam)) = ketProd ψ φ (flagWellIll κTilde lam) := by
  rw [projWellIll_ketProd, flagProjWellIll_flagState]

/-- Inner product between two projected flag kets `flagWellIll`. -/
theorem inner_flagWellIll (κTilde lam₁ lam₂ : ℝ) :
    ⟪flagWellIll κTilde lam₁, flagWellIll κTilde lam₂⟫ =
      ((filterF κTilde lam₁ * filterF κTilde lam₂ +
        filterG κTilde lam₁ * filterG κTilde lam₂ : ℝ) : ℂ) := by
  simp only [flagWellIll, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    inner_flagBasis, Complex.conj_ofReal]
  push_cast; ring

/-- Inner product between `flagWellIll κTilde lam₁` and the full flag ket `flagState κTilde lam₂`.
-/
theorem inner_flagWellIll_flagState (κTilde lam₁ lam₂ : ℝ) :
    ⟪flagWellIll κTilde lam₁, flagState κTilde lam₂⟫ =
      ((filterF κTilde lam₁ * filterF κTilde lam₂ +
        filterG κTilde lam₁ * filterG κTilde lam₂ : ℝ) : ℂ) := by
  rw [flagState_def, flagWellIll_def]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    inner_flagBasis, Complex.conj_ofReal]
  push_cast; ring

/-- Squared norm `‖flagWellIll κTilde lam‖^2 = filterF κTilde lam ^ 2 + filterG κTilde lam ^ 2`.
-/
theorem norm_sq_flagWellIll (κTilde lam : ℝ) :
    ‖flagWellIll κTilde lam‖ ^ 2 = filterF κTilde lam ^ 2 + filterG κTilde lam ^ 2 := by
  have h : ((‖flagWellIll κTilde lam‖ ^ 2 : ℝ) : ℂ) =
      ⟪flagWellIll κTilde lam, flagWellIll κTilde lam⟫ := by
    rw [Complex.ofReal_pow]
    exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (flagWellIll κTilde lam)).symm
  rw [inner_flagWellIll] at h
  have hre := Complex.ofReal_injective h
  linarith [show filterF κTilde lam * filterF κTilde lam +
    filterG κTilde lam * filterG κTilde lam =
    filterF κTilde lam ^ 2 + filterG κTilde lam ^ 2 by ring]

private lemma filterG_nonneg_all {κTilde : ℝ} (hκ : 0 < κTilde) (lam : ℝ) :
    0 ≤ filterG κTilde lam := by
  rcases le_or_gt 0 lam with hlam | hlam
  · exact filterG_nonneg hκ hlam
  · rw [filterG_def]
    split_ifs with h1
    · norm_num
    · exfalso; exact h1 (hlam.le.trans (by positivity))
    · exact le_rfl

/-! ### Expectations, Post-Selection Probabilities, and Post-Selected States -/

private lemma sum_weights_mul_pos {ι : Type*} [Fintype ι] {w f : ι → ℝ}
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (hf : ∀ i, 0 < f i) :
    0 < ∑ i, w i * f i := by
  have hex : ∃ i : ι, 0 < w i := by
    by_contra h; push Not at h
    have hzero : ∀ i : ι, w i = 0 := fun i ↦ le_antisymm (h i) (hw0 i)
    simp [hzero] at hw1
  obtain ⟨i₀, hi₀⟩ := hex
  exact lt_of_lt_of_le (mul_pos hi₀ (hf i₀))
    (Finset.single_le_sum (fun i _ ↦ mul_nonneg (hw0 i) (hf i).le) (Finset.mem_univ i₀))

namespace HHLCircuit

/-- Commutation of `projWellIll` with lifted QPE `cfg.qpeFullOp`. -/
theorem projWellIll_qpeFullOp (cfg : HHLCircuit) (Ψ : HHLState cfg.dimI cfg.dimC) :
    projWellIll (cfg.qpeFullOp Ψ) = cfg.qpeFullOp (projWellIll Ψ) := by
  rw [cfg.qpeFullOp_def]; exact projWellIll_liftICOp cfg.qpeOp Ψ

/-- Commutation of `projWellIll` with inverse QPE `cfg.qpeFullOp.symm`. -/
theorem projWellIll_qpeFullOp_symm (cfg : HHLCircuit) (Ψ : HHLState cfg.dimI cfg.dimC) :
    projWellIll (cfg.qpeFullOp.symm Ψ) = cfg.qpeFullOp.symm (projWellIll Ψ) := by
  rw [cfg.qpeFullOp_def, liftICOp_symm]; exact projWellIll_liftICOp cfg.qpeOp.symm Ψ

/-- Eigenbasis expectation functional `∑_j ‖β_j‖^2 X_j` induced by the input state `|b⟩`. -/
noncomputable def expectEig (cfg : HHLCircuit) (X : Fin cfg.dimI → ℝ) : ℝ :=
  ∑ j : Fin cfg.dimI, ‖cfg.beta j‖ ^ 2 * X j

theorem expectEig_def (cfg : HHLCircuit) (X : Fin cfg.dimI → ℝ) :
    cfg.expectEig X = ∑ j : Fin cfg.dimI, ‖cfg.beta j‖ ^ 2 * X j := by rfl

@[simp]
theorem expectEig_const (cfg : HHLCircuit) (c : ℝ) : cfg.expectEig (fun _ ↦ c) = c := by
  rw [expectEig_def, ← Finset.sum_mul, cfg.sum_norm_sq_beta, one_mul]

/-- Additivity of `expectEig`. -/
theorem expectEig_add (cfg : HHLCircuit) (X Y : Fin cfg.dimI → ℝ) :
    cfg.expectEig (fun j ↦ X j + Y j) = cfg.expectEig X + cfg.expectEig Y := by
  simp only [expectEig_def, mul_add, Finset.sum_add_distrib]

/-- Linearity of `expectEig` under constant multiplication. -/
theorem expectEig_const_mul (cfg : HHLCircuit) (c : ℝ) (X : Fin cfg.dimI → ℝ) :
    cfg.expectEig (fun j ↦ c * X j) = c * cfg.expectEig X := by
  rw [expectEig_def, expectEig_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Monotonicity of `expectEig`. -/
theorem expectEig_mono (cfg : HHLCircuit) {X Y : Fin cfg.dimI → ℝ} (h : ∀ j, X j ≤ Y j) :
    cfg.expectEig X ≤ cfg.expectEig Y :=
  Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (h j) (sq_nonneg _)

/-- Nonnegativity of `expectEig` on nonnegative functions. -/
theorem expectEig_nonneg (cfg : HHLCircuit) {X : Fin cfg.dimI → ℝ} (h : ∀ j, 0 ≤ X j) :
    0 ≤ cfg.expectEig X :=
  Finset.sum_nonneg fun j _ ↦ mul_nonneg (sq_nonneg _) (h j)

/-- Joint eigenbasis-and-QPE expectation functional `∑_j ‖β_j‖^2 ∑_k ‖α_{k|j}‖^2 X_{k,j}`. -/
noncomputable def expectQPE (cfg : HHLCircuit) (X : Fin cfg.dimC → Fin cfg.dimI → ℝ) : ℝ :=
  ∑ j : Fin cfg.dimI, ‖cfg.beta j‖ ^ 2 * ∑ k : Fin cfg.dimC, ‖cfg.qpeAmp k j‖ ^ 2 * X k j

theorem expectQPE_def (cfg : HHLCircuit) (X : Fin cfg.dimC → Fin cfg.dimI → ℝ) :
    cfg.expectQPE X =
      ∑ j : Fin cfg.dimI, ‖cfg.beta j‖ ^ 2 *
        ∑ k : Fin cfg.dimC, ‖cfg.qpeAmp k j‖ ^ 2 * X k j := by rfl

/-- Marginalization identity reducing `expectQPE` to `expectEig` when `X` does not depend on `k`.
-/
@[simp]
theorem expectQPE_const_left (cfg : HHLCircuit) (X : Fin cfg.dimI → ℝ) :
    cfg.expectQPE (fun _ j ↦ X j) = cfg.expectEig X := by
  rw [expectQPE_def, expectEig_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_mul, cfg.sum_norm_sq_qpeAmp j, one_mul]

/-- Constant expectation identity `cfg.expectQPE (fun _ _ ↦ c) = c`. -/
theorem expectQPE_const (cfg : HHLCircuit) (c : ℝ) : cfg.expectQPE (fun _ _ ↦ c) = c := by
  rw [cfg.expectQPE_const_left, cfg.expectEig_const]

/-- Additivity of `expectQPE`. -/
theorem expectQPE_add (cfg : HHLCircuit) (X Y : Fin cfg.dimC → Fin cfg.dimI → ℝ) :
    cfg.expectQPE (fun k j ↦ X k j + Y k j) = cfg.expectQPE X + cfg.expectQPE Y := by
  simp only [expectQPE_def, mul_add, Finset.sum_add_distrib]

/-- Subtraction linearity of `expectQPE`. -/
theorem expectQPE_sub (cfg : HHLCircuit) (X Y : Fin cfg.dimC → Fin cfg.dimI → ℝ) :
    cfg.expectQPE (fun k j ↦ X k j - Y k j) = cfg.expectQPE X - cfg.expectQPE Y := by
  simp only [expectQPE_def, mul_sub, Finset.sum_sub_distrib]

/-- Linearity of `expectQPE` under constant multiplication. -/
theorem expectQPE_const_mul (cfg : HHLCircuit) (c : ℝ) (X : Fin cfg.dimC → Fin cfg.dimI → ℝ) :
    cfg.expectQPE (fun k j ↦ c * X k j) = c * cfg.expectQPE X := by
  rw [expectQPE_def, expectQPE_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Monotonicity of `expectQPE`. -/
theorem expectQPE_mono (cfg : HHLCircuit) {X Y : Fin cfg.dimC → Fin cfg.dimI → ℝ}
    (h : ∀ k j, X k j ≤ Y k j) :
    cfg.expectQPE X ≤ cfg.expectQPE Y :=
  Finset.sum_le_sum fun j _ ↦
    mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (h k j) (sq_nonneg _))
      (sq_nonneg _)

/-- Nonnegativity of `expectQPE` on nonnegative functions. -/
theorem expectQPE_nonneg (cfg : HHLCircuit) {X : Fin cfg.dimC → Fin cfg.dimI → ℝ}
    (h : ∀ k j, 0 ≤ X k j) :
    0 ≤ cfg.expectQPE X :=
  Finset.sum_nonneg fun j _ ↦
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun k _ ↦ mul_nonneg (sq_nonneg _) (h k j))

/-- Triangle inequality `|cfg.expectQPE X| ≤ cfg.expectQPE (fun k j ↦ |X k j|)`. -/
theorem abs_expectQPE_le (cfg : HHLCircuit) (X : Fin cfg.dimC → Fin cfg.dimI → ℝ) :
    |cfg.expectQPE X| ≤ cfg.expectQPE (fun k j ↦ |X k j|) := by
  rw [abs_le]
  refine ⟨?_, cfg.expectQPE_mono fun k j ↦ le_abs_self (X k j)⟩
  have hneg := cfg.expectQPE_mono (X := fun k j ↦ -|X k j|) (Y := X) fun k j ↦ neg_abs_le (X k j)
  have hlin : cfg.expectQPE (fun k j ↦ -|X k j|) = -cfg.expectQPE (fun k j ↦ |X k j|) := by
    simpa using cfg.expectQPE_const_mul (-1) (fun k j ↦ |X k j|)
  linarith

/-- Cauchy–Schwarz inequality for `expectQPE` in square-root form. -/
theorem abs_expectQPE_mul_le_sqrt_mul_sqrt (cfg : HHLCircuit)
    (A B : Fin cfg.dimC → Fin cfg.dimI → ℝ) :
    |cfg.expectQPE (fun k j ↦ A k j * B k j)| ≤
      Real.sqrt (cfg.expectQPE (fun k j ↦ A k j ^ 2)) *
        Real.sqrt (cfg.expectQPE (fun k j ↦ B k j ^ 2)) := by
  let w : Fin cfg.dimI × Fin cfg.dimC → ℝ := fun p ↦ ‖cfg.beta p.1‖ * ‖cfg.qpeAmp p.2 p.1‖
  have hflat : ∀ X : Fin cfg.dimC → Fin cfg.dimI → ℝ,
      cfg.expectQPE X = ∑ p : Fin cfg.dimI × Fin cfg.dimC, w p ^ 2 * X p.2 p.1 := fun X ↦ by
    rw [expectQPE_def, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by dsimp [w]; ring
  have h1 : |cfg.expectQPE (fun k j ↦ A k j * B k j)| ≤
      cfg.expectQPE (fun k j ↦ |A k j| * |B k j|) := by
    simpa only [abs_mul] using cfg.abs_expectQPE_le (fun k j ↦ A k j * B k j)
  have h2 : cfg.expectQPE (fun k j ↦ |A k j| * |B k j|) =
      ∑ p : Fin cfg.dimI × Fin cfg.dimC, (w p * |A p.2 p.1|) * (w p * |B p.2 p.1|) := by
    rw [hflat]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
    (fun p : Fin cfg.dimI × Fin cfg.dimC ↦ w p * |A p.2 p.1|)
    (fun p : Fin cfg.dimI × Fin cfg.dimC ↦ w p * |B p.2 p.1|)
  have hsqA : (∑ p : Fin cfg.dimI × Fin cfg.dimC, (w p * |A p.2 p.1|) ^ 2) =
      cfg.expectQPE (fun k j ↦ A k j ^ 2) := by
    rw [hflat]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_pow, sq_abs]
  have hsqB : (∑ p : Fin cfg.dimI × Fin cfg.dimC, (w p * |B p.2 p.1|) ^ 2) =
      cfg.expectQPE (fun k j ↦ B k j ^ 2) := by
    rw [hflat]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_pow, sq_abs]
  rw [hsqA, hsqB] at hcs; linarith

/-- Squared Cauchy–Schwarz inequality for `expectQPE`. -/
theorem expectQPE_mul_sq_le (cfg : HHLCircuit) (A B : Fin cfg.dimC → Fin cfg.dimI → ℝ) :
    cfg.expectQPE (fun k j ↦ A k j * B k j) ^ 2 ≤
      cfg.expectQPE (fun k j ↦ A k j ^ 2) * cfg.expectQPE (fun k j ↦ B k j ^ 2) := by
  have hsq := pow_le_pow_left₀ (abs_nonneg _) (cfg.abs_expectQPE_mul_le_sqrt_mul_sqrt A B) 2
  rwa [sq_abs, mul_pow,
    Real.sq_sqrt (cfg.expectQPE_nonneg fun _ _ ↦ sq_nonneg _),
    Real.sq_sqrt (cfg.expectQPE_nonneg fun _ _ ↦ sq_nonneg _)] at hsq

private lemma inner_sum_ketProd_u_single (cfg : HHLCircuit)
    (χ₁ χ₂ : Fin cfg.dimC → Fin cfg.dimI → EuclideanSpace ℂ FlagQutrit) :
    ⟪∑ j : Fin cfg.dimI, cfg.beta j • ∑ k : Fin cfg.dimC, cfg.qpeAmp k j •
        ketProd (cfg.u j) (EuclideanSpace.single k 1) (χ₁ k j),
      ∑ j : Fin cfg.dimI, cfg.beta j • ∑ k : Fin cfg.dimC, cfg.qpeAmp k j •
        ketProd (cfg.u j) (EuclideanSpace.single k 1) (χ₂ k j)⟫ =
      ∑ j : Fin cfg.dimI, ∑ k : Fin cfg.dimC,
        ((‖cfg.beta j‖ ^ 2 : ℝ) : ℂ) * ((‖cfg.qpeAmp k j‖ ^ 2 : ℝ) : ℂ) *
          ⟪χ₁ k j, χ₂ k j⟫ := by
  simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, inner_ketProd,
    cfg.inner_u_eq_ite, inner_single_eq_ite, mul_assoc]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j' _ ↦ Finset.sum_congr rfl fun k' _ ↦ ?_
  rw [Finset.sum_eq_single j' (fun j _ hj ↦ ?_) (fun h ↦ absurd (Finset.mem_univ j') h)]
  · rw [Finset.sum_eq_single k' (fun k _ hk ↦ ?_) (fun h ↦ absurd (Finset.mem_univ k') h)]
    · have hb : cfg.beta j' * (starRingEnd ℂ) (cfg.beta j') =
          ((‖cfg.beta j'‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have ha : cfg.qpeAmp k' j' * (starRingEnd ℂ) (cfg.qpeAmp k' j') =
          ((‖cfg.qpeAmp k' j'‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simp only [↓reduceIte]
      rw [← hb, ← ha]; ring
    · simp [hk]
  · simp [hj]

/-- Ideal post-selection probability `p̄ = ∑_j ‖β_j‖^2 (f(λ_j)^2 + g(λ_j)^2)` onto
`span{|well⟩, |ill⟩}`. -/
noncomputable def idealProbWellIll (cfg : HHLCircuit) : ℝ :=
  cfg.expectEig (fun j ↦
    filterF cfg.κTilde (cfg.eig j) ^ 2 + filterG cfg.κTilde (cfg.eig j) ^ 2)

theorem idealProbWellIll_def (cfg : HHLCircuit) :
    cfg.idealProbWellIll =
      cfg.expectEig (fun j ↦
        filterF cfg.κTilde (cfg.eig j) ^ 2 + filterG cfg.κTilde (cfg.eig j) ^ 2) := by rfl

/-- Expansion of `projWellIll cfg.idealFinalState` in the eigenbasis of `A`. -/
theorem projWellIll_idealFinalState (cfg : HHLCircuit) :
    projWellIll cfg.idealFinalState =
      ∑ j : Fin cfg.dimI, cfg.beta j •
        ketProd (cfg.u j) (EuclideanSpace.single ⟨0, cfg.dimC_pos⟩ 1)
          (flagWellIll cfg.κTilde (cfg.eig j)) := by
  rw [cfg.idealFinalState_def, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, projWellIll_ketProd_flagState]

/-- Identification `cfg.idealProbWellIll = ‖projWellIll cfg.idealFinalState‖^2`. -/
theorem idealProbWellIll_eq_norm_sq (cfg : HHLCircuit) :
    cfg.idealProbWellIll = ‖projWellIll cfg.idealFinalState‖ ^ 2 := by
  rw [cfg.projWellIll_idealFinalState]
  let S := ∑ j : Fin cfg.dimI, cfg.beta j •
    ketProd (cfg.u j) (EuclideanSpace.single ⟨0, cfg.dimC_pos⟩ 1)
      (flagWellIll cfg.κTilde (cfg.eig j))
  have h : ((‖S‖ ^ 2 : ℝ) : ℂ) = ⟪S, S⟫ := by
    rw [Complex.ofReal_pow]; exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) S).symm
  dsimp only [S] at h
  simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, inner_ketProd,
    cfg.inner_u_eq_ite, inner_single_eq_ite, ↓reduceIte, one_mul, mul_assoc] at h
  have hrhs : (∑ j' : Fin cfg.dimI, cfg.beta j' * ∑ j : Fin cfg.dimI,
      (starRingEnd ℂ) (cfg.beta j) * ((if j = j' then (1 : ℂ) else 0) *
        ⟪flagWellIll cfg.κTilde (cfg.eig j), flagWellIll cfg.κTilde (cfg.eig j')⟫)) =
      ((cfg.idealProbWellIll : ℝ) : ℂ) := by
    rw [idealProbWellIll_def, expectEig_def, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j' _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_eq_single j' (fun j _ hj ↦ by simp [hj])
      (fun hmem ↦ absurd (Finset.mem_univ j') hmem)]
    have hb : cfg.beta j' * (starRingEnd ℂ) (cfg.beta j') = ((‖cfg.beta j'‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp only [↓reduceIte, one_mul, inner_flagWellIll]
    rw [← mul_assoc, hb]; push_cast; ring
  rw [hrhs] at h
  exact (Complex.ofReal_injective h).symm

/-- Strict positivity `0 < cfg.idealProbWellIll` for every HHL circuit `cfg`. -/
theorem idealProbWellIll_pos (cfg : HHLCircuit) : 0 < cfg.idealProbWellIll :=
  sum_weights_mul_pos (fun _ ↦ sq_nonneg _) cfg.sum_norm_sq_beta
    fun j ↦ filterF_sq_add_filterG_sq_pos cfg.κTilde_pos (cfg.eig j)

/-- Lower bound `1 / (4 * cfg.κTilde ^ 2) ≤ cfg.idealProbWellIll` when `∀ j, cfg.eig j ≤ 1`. -/
theorem idealProbWellIll_ge (cfg : HHLCircuit) (heig : ∀ j, cfg.eig j ≤ 1) :
    1 / (4 * cfg.κTilde ^ 2) ≤ cfg.idealProbWellIll := by
  rw [← cfg.expectEig_const (1 / (4 * cfg.κTilde ^ 2)), idealProbWellIll_def]
  exact cfg.expectEig_mono fun j ↦ filterF_sq_add_filterG_sq_ge cfg.hκTilde (heig j)

/-- Practical post-selection probability `p = ∑_j ‖β_j‖^2 ∑_k ‖α_{k|j}‖^2 (f(λ̃_k)^2 + g(λ̃_k)^2)`
onto `span{|well⟩, |ill⟩}`. -/
noncomputable def practicalProbWellIll (cfg : HHLCircuit) : ℝ :=
  cfg.expectQPE (fun k _ ↦
    filterF cfg.κTilde (cfg.approxEig k) ^ 2 + filterG cfg.κTilde (cfg.approxEig k) ^ 2)

theorem practicalProbWellIll_def (cfg : HHLCircuit) :
    cfg.practicalProbWellIll =
      cfg.expectQPE (fun k _ ↦
        filterF cfg.κTilde (cfg.approxEig k) ^ 2 + filterG cfg.κTilde (cfg.approxEig k) ^ 2) := by
  rfl

/-- Expansion of `projWellIll cfg.preInvQPEState` prior to inverse QPE. -/
theorem projWellIll_preInvQPEState (cfg : HHLCircuit) :
    projWellIll cfg.preInvQPEState =
      ∑ j : Fin cfg.dimI, cfg.beta j •
        ∑ k : Fin cfg.dimC, cfg.qpeAmp k j •
          ketProd (cfg.u j) (EuclideanSpace.single k 1)
            (flagWellIll cfg.κTilde (cfg.approxEig k)) := by
  rw [cfg.preInvQPEState_def, cfg.preInvQPEStateWith_def, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, map_sum]; congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, projWellIll_ketProd_flagState]

/-- Expansion of `projWellIll cfg.practicalFinalState` under inverse QPE. -/
theorem projWellIll_practicalFinalState (cfg : HHLCircuit) :
    projWellIll cfg.practicalFinalState =
      cfg.qpeFullOp.symm (∑ j : Fin cfg.dimI, cfg.beta j •
        ∑ k : Fin cfg.dimC, cfg.qpeAmp k j •
          ketProd (cfg.u j) (EuclideanSpace.single k 1)
            (flagWellIll cfg.κTilde (cfg.approxEig k))) := by
  rw [cfg.practicalFinalState_def, cfg.projWellIll_qpeFullOp_symm, cfg.projWellIll_preInvQPEState]

/-- Identification `cfg.practicalProbWellIll = ‖projWellIll cfg.practicalFinalState‖^2`. -/
theorem practicalProbWellIll_eq_norm_sq (cfg : HHLCircuit) :
    cfg.practicalProbWellIll = ‖projWellIll cfg.practicalFinalState‖ ^ 2 := by
  rw [cfg.practicalFinalState_def, cfg.projWellIll_qpeFullOp_symm, cfg.qpeFullOp.symm.norm_map,
    cfg.projWellIll_preInvQPEState]
  let S := ∑ j : Fin cfg.dimI, cfg.beta j • ∑ k : Fin cfg.dimC, cfg.qpeAmp k j •
    ketProd (cfg.u j) (EuclideanSpace.single k 1) (flagWellIll cfg.κTilde (cfg.approxEig k))
  have h : ((‖S‖ ^ 2 : ℝ) : ℂ) = ⟪S, S⟫ := by
    rw [Complex.ofReal_pow]; exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) S).symm
  dsimp only [S] at h
  rw [cfg.inner_sum_ketProd_u_single] at h
  have hrhs : (∑ j : Fin cfg.dimI, ∑ k : Fin cfg.dimC,
      ((‖cfg.beta j‖ ^ 2 : ℝ) : ℂ) * ((‖cfg.qpeAmp k j‖ ^ 2 : ℝ) : ℂ) *
        ⟪flagWellIll cfg.κTilde (cfg.approxEig k),
          flagWellIll cfg.κTilde (cfg.approxEig k)⟫) =
      ((cfg.practicalProbWellIll : ℝ) : ℂ) := by
    rw [practicalProbWellIll_def, expectQPE_def, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [inner_flagWellIll]; push_cast; ring
  rw [hrhs] at h
  exact (Complex.ofReal_injective h).symm

/-- Strict positivity `0 < cfg.practicalProbWellIll` for every HHL circuit `cfg`. -/
theorem practicalProbWellIll_pos (cfg : HHLCircuit) : 0 < cfg.practicalProbWellIll :=
  sum_weights_mul_pos (fun _ ↦ sq_nonneg _) cfg.sum_norm_sq_beta fun j ↦
    sum_weights_mul_pos (fun _ ↦ sq_nonneg _) (cfg.sum_norm_sq_qpeAmp j) fun k ↦
      filterF_sq_add_filterG_sq_pos cfg.κTilde_pos (cfg.approxEig k)

/-- Normalized ideal state `|x̄⟩ = p̄^{-1/2} projWellIll |Φ̄_f⟩` post-selected onto
`span{|well⟩, |ill⟩}`. -/
noncomputable def idealPostSelectWellIll (cfg : HHLCircuit) : HHLState cfg.dimI cfg.dimC :=
  ((Real.sqrt cfg.idealProbWellIll)⁻¹ : ℂ) • projWellIll cfg.idealFinalState

theorem idealPostSelectWellIll_def (cfg : HHLCircuit) :
    cfg.idealPostSelectWellIll =
      ((Real.sqrt cfg.idealProbWellIll)⁻¹ : ℂ) • projWellIll cfg.idealFinalState := by rfl

/-- Normalized practical state `|x⟩ = p^{-1/2} projWellIll |Φ_f⟩` post-selected onto
`span{|well⟩, |ill⟩}`. -/
noncomputable def practicalPostSelectWellIll (cfg : HHLCircuit) : HHLState cfg.dimI cfg.dimC :=
  ((Real.sqrt cfg.practicalProbWellIll)⁻¹ : ℂ) • projWellIll cfg.practicalFinalState

theorem practicalPostSelectWellIll_def (cfg : HHLCircuit) :
    cfg.practicalPostSelectWellIll =
      ((Real.sqrt cfg.practicalProbWellIll)⁻¹ : ℂ) • projWellIll cfg.practicalFinalState := by rfl

/-- Explicit eigenbasis expansion of the ideal post-selected state `|x̄⟩`. -/
theorem idealPostSelectWellIll_eq (cfg : HHLCircuit) :
    cfg.idealPostSelectWellIll =
      ((Real.sqrt cfg.idealProbWellIll)⁻¹ : ℂ) •
        ∑ j : Fin cfg.dimI, cfg.beta j •
          ketProd (cfg.u j) (EuclideanSpace.single ⟨0, cfg.dimC_pos⟩ 1)
            (flagWellIll cfg.κTilde (cfg.eig j)) := by
  rw [idealPostSelectWellIll_def, cfg.projWellIll_idealFinalState]

/-- Explicit expansion of the practical post-selected state `|x⟩` under inverse QPE. -/
theorem practicalPostSelectWellIll_eq (cfg : HHLCircuit) :
    cfg.practicalPostSelectWellIll =
      ((Real.sqrt cfg.practicalProbWellIll)⁻¹ : ℂ) •
        cfg.qpeFullOp.symm (∑ j : Fin cfg.dimI, cfg.beta j •
          ∑ k : Fin cfg.dimC, cfg.qpeAmp k j •
            ketProd (cfg.u j) (EuclideanSpace.single k 1)
              (flagWellIll cfg.κTilde (cfg.approxEig k))) := by
  rw [practicalPostSelectWellIll_def, cfg.projWellIll_practicalFinalState]

/-- Unit Euclidean norm `‖cfg.idealPostSelectWellIll‖ = 1`. -/
@[simp]
theorem norm_idealPostSelectWellIll (cfg : HHLCircuit) : ‖cfg.idealPostSelectWellIll‖ = 1 := by
  have hp : 0 < Real.sqrt cfg.idealProbWellIll := Real.sqrt_pos.mpr cfg.idealProbWellIll_pos
  have hnorm : ‖projWellIll cfg.idealFinalState‖ = Real.sqrt cfg.idealProbWellIll := by
    rw [cfg.idealProbWellIll_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  rw [idealPostSelectWellIll_def, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hp, hnorm, inv_mul_cancel₀ hp.ne']

/-- Unit Euclidean norm `‖cfg.practicalPostSelectWellIll‖ = 1`. -/
@[simp]
theorem norm_practicalPostSelectWellIll (cfg : HHLCircuit) :
    ‖cfg.practicalPostSelectWellIll‖ = 1 := by
  have hp : 0 < Real.sqrt cfg.practicalProbWellIll :=
    Real.sqrt_pos.mpr cfg.practicalProbWellIll_pos
  have hnorm : ‖projWellIll cfg.practicalFinalState‖ = Real.sqrt cfg.practicalProbWellIll := by
    rw [cfg.practicalProbWellIll_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  rw [practicalPostSelectWellIll_def, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hp, hnorm, inv_mul_cancel₀ hp.ne']

private lemma inner_projWellIll_practical_ideal (cfg : HHLCircuit) :
    ⟪projWellIll cfg.practicalFinalState, projWellIll cfg.idealFinalState⟫ =
      ((cfg.expectQPE (fun k j ↦
        filterF cfg.κTilde (cfg.approxEig k) * filterF cfg.κTilde (cfg.eig j) +
          filterG cfg.κTilde (cfg.approxEig k) * filterG cfg.κTilde (cfg.eig j)) : ℝ) : ℂ) := by
  rw [inner_projWellIll_projWellIll, cfg.practicalFinalState_def, cfg.projWellIll_qpeFullOp_symm]
  have hadj : ⟪cfg.qpeFullOp.symm (projWellIll cfg.preInvQPEState), cfg.idealFinalState⟫ =
      ⟪projWellIll cfg.preInvQPEState, cfg.qpeFullOp cfg.idealFinalState⟫ := by
    simpa using cfg.qpeFullOp.symm.inner_map_eq_flip
      (projWellIll cfg.preInvQPEState) cfg.idealFinalState
  rw [hadj, cfg.projWellIll_preInvQPEState, cfg.qpeFullOp_idealFinalState,
    cfg.inner_sum_ketProd_u_single, expectQPE_def, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [inner_flagWellIll_flagState]; push_cast; ring

/-- Exact complex inner product `⟪cfg.practicalPostSelectWellIll, cfg.idealPostSelectWellIll⟫`
expressed as a normalized `expectQPE` ratio. -/
theorem inner_practicalPostSelectWellIll_idealPostSelectWellIll (cfg : HHLCircuit) :
    ⟪cfg.practicalPostSelectWellIll, cfg.idealPostSelectWellIll⟫ =
      ((cfg.expectQPE (fun k j ↦
          filterF cfg.κTilde (cfg.approxEig k) * filterF cfg.κTilde (cfg.eig j) +
            filterG cfg.κTilde (cfg.approxEig k) * filterG cfg.κTilde (cfg.eig j)) /
        Real.sqrt (cfg.practicalProbWellIll * cfg.idealProbWellIll) : ℝ) : ℂ) := by
  rw [practicalPostSelectWellIll_def, idealPostSelectWellIll_def, inner_smul_left,
    inner_smul_right, cfg.inner_projWellIll_practical_ideal, map_inv₀, Complex.conj_ofReal,
    Real.sqrt_mul cfg.practicalProbWellIll_pos.le]
  push_cast; ring

/-- Real part of `⟪cfg.practicalPostSelectWellIll, cfg.idealPostSelectWellIll⟫`. -/
theorem re_inner_practicalPostSelectWellIll_idealPostSelectWellIll (cfg : HHLCircuit) :
    Complex.re ⟪cfg.practicalPostSelectWellIll, cfg.idealPostSelectWellIll⟫ =
      cfg.expectQPE (fun k j ↦
          filterF cfg.κTilde (cfg.approxEig k) * filterF cfg.κTilde (cfg.eig j) +
            filterG cfg.κTilde (cfg.approxEig k) * filterG cfg.κTilde (cfg.eig j)) /
        Real.sqrt (cfg.practicalProbWellIll * cfg.idealProbWellIll) := by
  rw [cfg.inner_practicalPostSelectWellIll_idealPostSelectWellIll, Complex.ofReal_re]

/-- Nonnegativity `0 ≤ Re ⟪cfg.practicalPostSelectWellIll, cfg.idealPostSelectWellIll⟫`. -/
theorem re_inner_practicalPostSelectWellIll_idealPostSelectWellIll_nonneg (cfg : HHLCircuit) :
    0 ≤ Complex.re ⟪cfg.practicalPostSelectWellIll, cfg.idealPostSelectWellIll⟫ := by
  rw [cfg.re_inner_practicalPostSelectWellIll_idealPostSelectWellIll]
  refine div_nonneg (cfg.expectQPE_nonneg fun k j ↦ ?_) (Real.sqrt_nonneg _)
  exact add_nonneg
    (mul_nonneg (filterF_nonneg cfg.κTilde_pos) (filterF_nonneg cfg.κTilde_pos))
    (mul_nonneg (filterG_nonneg_all cfg.κTilde_pos _) (filterG_nonneg_all cfg.κTilde_pos _))

end HHLCircuit

/-! ### Algebraic Fidelity Lower Bound and Phase-Error Filter Difference -/

/-- Elementary lower bound `1 - Δ / 2 ≤ 1 / √(1 + Δ)` for all `-1 < Δ`. -/
theorem one_sub_half_le_inv_sqrt_one_add {Δ : ℝ} (hΔ : -1 < Δ) :
    1 - Δ / 2 ≤ 1 / Real.sqrt (1 + Δ) := by
  have h1 : 0 < 1 + Δ := by linarith
  have hsqrt : 0 < Real.sqrt (1 + Δ) := Real.sqrt_pos.mpr h1
  rcases le_or_gt (1 - Δ / 2) 0 with hnonpos | hpos
  · exact hnonpos.trans (by positivity)
  · rw [le_div_iff₀ hsqrt]
    have hprod_nonneg : 0 ≤ (1 - Δ / 2) * Real.sqrt (1 + Δ) := mul_nonneg hpos.le hsqrt.le
    have hsq : ((1 - Δ / 2) * Real.sqrt (1 + Δ)) ^ 2 ≤ 1 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt h1.le]
      have h3 : 0 < 3 - Δ := by linarith
      have hrem : 0 ≤ Δ ^ 2 * (3 - Δ) / 4 := by positivity
      linarith [show (1 - Δ / 2) ^ 2 * (1 + Δ) = 1 - Δ ^ 2 * (3 - Δ) / 4 by ring]
    nlinarith

namespace HHLCircuit

/-- Pointwise squared filter-amplitude difference
`(f(λ̃_k) - f(λ_j))^2 + (g(λ̃_k) - g(λ_j))^2`. -/
noncomputable def diffSq (cfg : HHLCircuit) (k : Fin cfg.dimC) (j : Fin cfg.dimI) : ℝ :=
  (filterF cfg.κTilde (cfg.approxEig k) - filterF cfg.κTilde (cfg.eig j)) ^ 2 +
    (filterG cfg.κTilde (cfg.approxEig k) - filterG cfg.κTilde (cfg.eig j)) ^ 2

theorem diffSq_def (cfg : HHLCircuit) :
    cfg.diffSq = fun k j ↦
      (filterF cfg.κTilde (cfg.approxEig k) - filterF cfg.κTilde (cfg.eig j)) ^ 2 +
        (filterG cfg.κTilde (cfg.approxEig k) - filterG cfg.κTilde (cfg.eig j)) ^ 2 := by rfl

@[simp]
theorem diffSq_apply (cfg : HHLCircuit) (k : Fin cfg.dimC) (j : Fin cfg.dimI) :
    cfg.diffSq k j =
      (filterF cfg.κTilde (cfg.approxEig k) - filterF cfg.κTilde (cfg.eig j)) ^ 2 +
        (filterG cfg.κTilde (cfg.approxEig k) - filterG cfg.κTilde (cfg.eig j)) ^ 2 := by rfl

/-- Pointwise filter cross-difference
`(f(λ̃_k) - f(λ_j)) * f(λ_j) + (g(λ̃_k) - g(λ_j)) * g(λ_j)`. -/
noncomputable def crossDiff (cfg : HHLCircuit) (k : Fin cfg.dimC) (j : Fin cfg.dimI) : ℝ :=
  (filterF cfg.κTilde (cfg.approxEig k) - filterF cfg.κTilde (cfg.eig j)) *
      filterF cfg.κTilde (cfg.eig j) +
    (filterG cfg.κTilde (cfg.approxEig k) - filterG cfg.κTilde (cfg.eig j)) *
      filterG cfg.κTilde (cfg.eig j)

theorem crossDiff_def (cfg : HHLCircuit) :
    cfg.crossDiff = fun k j ↦
      (filterF cfg.κTilde (cfg.approxEig k) - filterF cfg.κTilde (cfg.eig j)) *
          filterF cfg.κTilde (cfg.eig j) +
        (filterG cfg.κTilde (cfg.approxEig k) - filterG cfg.κTilde (cfg.eig j)) *
          filterG cfg.κTilde (cfg.eig j) := by rfl

@[simp]
theorem crossDiff_apply (cfg : HHLCircuit) (k : Fin cfg.dimC) (j : Fin cfg.dimI) :
    cfg.crossDiff k j =
      (filterF cfg.κTilde (cfg.approxEig k) - filterF cfg.κTilde (cfg.eig j)) *
          filterF cfg.κTilde (cfg.eig j) +
        (filterG cfg.κTilde (cfg.approxEig k) - filterG cfg.κTilde (cfg.eig j)) *
          filterG cfg.κTilde (cfg.eig j) := by rfl

/-- Decomposition `p - p̄ = E[diffSq] + 2 E[crossDiff]` of the post-selection probability error.
-/
theorem practicalProbWellIll_sub_idealProbWellIll (cfg : HHLCircuit) :
    cfg.practicalProbWellIll - cfg.idealProbWellIll =
      cfg.expectQPE cfg.diffSq + 2 * cfg.expectQPE cfg.crossDiff := by
  rw [practicalProbWellIll_def, idealProbWellIll_def, ← cfg.expectQPE_const_left,
    ← cfg.expectQPE_sub, ← cfg.expectQPE_const_mul, ← cfg.expectQPE_add]
  refine congrArg cfg.expectQPE (funext fun k ↦ funext fun j ↦ ?_)
  rw [diffSq_apply, crossDiff_apply]; ring

/-- Algebraic lower bound on `Re ⟪cfg.practicalPostSelectWellIll, cfg.idealPostSelectWellIll⟫`
in terms of `expectQPE cfg.diffSq` and `expectQPE cfg.crossDiff`. -/
theorem re_inner_postSelectWellIll_ge_one_sub_terms (cfg : HHLCircuit) :
    1 - cfg.expectQPE cfg.diffSq / (2 * cfg.idealProbWellIll) -
        (cfg.practicalProbWellIll - cfg.idealProbWellIll) / (2 * cfg.idealProbWellIll ^ 2) *
          cfg.expectQPE cfg.crossDiff ≤
      Complex.re ⟪cfg.practicalPostSelectWellIll, cfg.idealPostSelectWellIll⟫ := by
  have hpbar : 0 < cfg.idealProbWellIll := cfg.idealProbWellIll_pos
  have hp : 0 < cfg.practicalProbWellIll := cfg.practicalProbWellIll_pos
  let Δ : ℝ := (cfg.practicalProbWellIll - cfg.idealProbWellIll) / cfg.idealProbWellIll
  have h1Δ : 1 + Δ = cfg.practicalProbWellIll / cfg.idealProbWellIll := by
    dsimp [Δ]; field_simp [hpbar.ne']; ring
  have hΔ_gt : -1 < Δ := by linarith [h1Δ ▸ div_pos hp hpbar]
  have hnum : cfg.expectQPE (fun k j ↦
      filterF cfg.κTilde (cfg.approxEig k) * filterF cfg.κTilde (cfg.eig j) +
        filterG cfg.κTilde (cfg.approxEig k) * filterG cfg.κTilde (cfg.eig j)) =
      cfg.idealProbWellIll + cfg.expectQPE cfg.crossDiff := by
    rw [idealProbWellIll_def, ← cfg.expectQPE_const_left, ← cfg.expectQPE_add]
    refine congrArg cfg.expectQPE (funext fun k ↦ funext fun j ↦ ?_)
    rw [crossDiff_apply]; ring
  have hnum_nonneg : 0 ≤ 1 + cfg.expectQPE cfg.crossDiff / cfg.idealProbWellIll := by
    have h0 : 0 ≤ cfg.idealProbWellIll + cfg.expectQPE cfg.crossDiff := by
      rw [← hnum]
      exact cfg.expectQPE_nonneg fun k j ↦ add_nonneg
        (mul_nonneg (filterF_nonneg cfg.κTilde_pos) (filterF_nonneg cfg.κTilde_pos))
        (mul_nonneg (filterG_nonneg_all cfg.κTilde_pos _) (filterG_nonneg_all cfg.κTilde_pos _))
    have hdiv : (cfg.idealProbWellIll + cfg.expectQPE cfg.crossDiff) / cfg.idealProbWellIll =
        1 + cfg.expectQPE cfg.crossDiff / cfg.idealProbWellIll := by field_simp [hpbar.ne']
    exact hdiv ▸ div_nonneg h0 hpbar.le
  have hfid : Complex.re ⟪cfg.practicalPostSelectWellIll, cfg.idealPostSelectWellIll⟫ =
      (1 + cfg.expectQPE cfg.crossDiff / cfg.idealProbWellIll) *
        (1 / Real.sqrt (1 + Δ)) := by
    rw [cfg.re_inner_practicalPostSelectWellIll_idealPostSelectWellIll, hnum, h1Δ,
      Real.sqrt_div hp.le, Real.sqrt_mul hp.le]
    have hsp : Real.sqrt cfg.practicalProbWellIll ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
    have hspbar : Real.sqrt cfg.idealProbWellIll ≠ 0 := (Real.sqrt_pos.mpr hpbar).ne'
    field_simp [hpbar.ne', hsp, hspbar]
    rw [Real.sq_sqrt hpbar.le]; ring
  have hstep1 : (1 + cfg.expectQPE cfg.crossDiff / cfg.idealProbWellIll) * (1 - Δ / 2) ≤
      Complex.re ⟪cfg.practicalPostSelectWellIll, cfg.idealPostSelectWellIll⟫ := by
    rw [hfid]
    exact mul_le_mul_of_nonneg_left (one_sub_half_le_inv_sqrt_one_add hΔ_gt) hnum_nonneg
  have halg : (1 + cfg.expectQPE cfg.crossDiff / cfg.idealProbWellIll) * (1 - Δ / 2) =
      1 - cfg.expectQPE cfg.diffSq / (2 * cfg.idealProbWellIll) -
        (cfg.practicalProbWellIll - cfg.idealProbWellIll) / (2 * cfg.idealProbWellIll ^ 2) *
          cfg.expectQPE cfg.crossDiff := by
    dsimp [Δ]
    have hsub := cfg.practicalProbWellIll_sub_idealProbWellIll
    field_simp [hpbar.ne']
    linear_combination -cfg.idealProbWellIll * hsub
  rwa [halg] at hstep1

/-- Relative squared filter-difference upper bound in terms of the QPE phase residual
`cfg.phaseError k j`. -/
theorem filter_diff_sq_le (cfg : HHLCircuit) (k : Fin cfg.dimC) (j : Fin cfg.dimI) :
    cfg.diffSq k j ≤
      16 * Real.pi ^ 2 * (cfg.κTilde / cfg.t₀) ^ 2 * cfg.phaseError k j ^ 2 *
        (filterF cfg.κTilde (cfg.eig j) ^ 2 + filterG cfg.κTilde (cfg.eig j) ^ 2) := by
  rw [diffSq_apply]
  have h := filterF_sub_sq_add_filterG_sub_sq_le cfg.κTilde_pos (cfg.approxEig k) (cfg.eig j)
  rw [cfg.approxEig_sub_eig] at h
  exact h.trans_eq (by ring)

end HHLCircuit

/-! ### Phase-Error Moment Bounds and Post-Selected State Error Bound -/

/-- Universal constant `448 * π^4 / 3 * Cκ^2 + 32 * π^2 / 3` governing the post-selected squared
filter-difference ratio when `κ̃ ≤ Cκ * κ`. -/
noncomputable def postSelectDiffConst (Cκ : ℝ) : ℝ :=
  448 * Real.pi ^ 4 / 3 * Cκ ^ 2 + 32 * Real.pi ^ 2 / 3

theorem postSelectDiffConst_def (Cκ : ℝ) :
    postSelectDiffConst Cκ = 448 * Real.pi ^ 4 / 3 * Cκ ^ 2 + 32 * Real.pi ^ 2 / 3 := by rfl

/-- Strict positivity of `postSelectDiffConst Cκ` for all `Cκ : ℝ`. -/
theorem postSelectDiffConst_pos (Cκ : ℝ) : 0 < postSelectDiffConst Cκ := by
  rw [postSelectDiffConst_def]
  have h1 : 0 ≤ 448 * Real.pi ^ 4 / 3 * Cκ ^ 2 := by positivity
  have h2 : 0 < 32 * Real.pi ^ 2 / 3 := by positivity
  linarith

/-- Universal constant `2 * postSelectDiffConst Cκ` governing the post-selected fidelity deficit.
-/
noncomputable def postSelectErrorConst (Cκ : ℝ) : ℝ := 2 * postSelectDiffConst Cκ

theorem postSelectErrorConst_def (Cκ : ℝ) :
    postSelectErrorConst Cκ = 2 * postSelectDiffConst Cκ := by rfl

/-- Strict positivity of `postSelectErrorConst Cκ` for all `Cκ : ℝ`. -/
theorem postSelectErrorConst_pos (Cκ : ℝ) : 0 < postSelectErrorConst Cκ := by
  rw [postSelectErrorConst_def]; exact mul_pos zero_lt_two (postSelectDiffConst_pos Cκ)

namespace HHLCircuit

private lemma sum_unwrapped_qpeAmp_mul_phaseError_sq_le (cfg : HHLCircuit)
    (ht₀ : cfg.t₀ ≤ Real.pi * cfg.dimC) (j : Fin cfg.dimI) (hlam1 : cfg.eig j ≤ 1) :
    (∑ k ∈ Finset.univ.filter (fun k : Fin cfg.dimC ↦ -Real.pi * cfg.dimC ≤ cfg.phaseError k j),
      ‖cfg.qpeAmp k j‖ ^ 2 * cfg.phaseError k j ^ 2) ≤ 28 * Real.pi ^ 2 / 3 := by
  let S : Finset (Fin cfg.dimC) :=
    Finset.univ.filter (fun k : Fin cfg.dimC ↦ -Real.pi * cfg.dimC ≤ cfg.phaseError k j)
  rw [show (∑ k ∈ S, ‖cfg.qpeAmp k j‖ ^ 2 * cfg.phaseError k j ^ 2) =
      (∑ k ∈ S.filter (fun k ↦ |cfg.phaseError k j| ≤ 2 * Real.pi),
        ‖cfg.qpeAmp k j‖ ^ 2 * cfg.phaseError k j ^ 2) +
      (∑ k ∈ S.filter (fun k ↦ ¬ |cfg.phaseError k j| ≤ 2 * Real.pi),
        ‖cfg.qpeAmp k j‖ ^ 2 * cfg.phaseError k j ^ 2) from
    (Finset.sum_filter_add_sum_filter_not S _ _).symm]
  have hgood : (∑ k ∈ S.filter (fun k ↦ |cfg.phaseError k j| ≤ 2 * Real.pi),
      ‖cfg.qpeAmp k j‖ ^ 2 * cfg.phaseError k j ^ 2) ≤ 4 * Real.pi ^ 2 := by
    calc (∑ k ∈ S.filter (fun k ↦ |cfg.phaseError k j| ≤ 2 * Real.pi),
            ‖cfg.qpeAmp k j‖ ^ 2 * cfg.phaseError k j ^ 2)
        ≤ ∑ k ∈ S.filter (fun k ↦ |cfg.phaseError k j| ≤ 2 * Real.pi),
            ‖cfg.qpeAmp k j‖ ^ 2 * (4 * Real.pi ^ 2) := by
          refine Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          have hsq := pow_le_pow_left₀ (abs_nonneg _) (Finset.mem_filter.mp hk).2 2
          linarith [sq_abs (cfg.phaseError k j),
            show (2 * Real.pi) ^ 2 = 4 * Real.pi ^ 2 by ring]
      _ ≤ ∑ k : Fin cfg.dimC, ‖cfg.qpeAmp k j‖ ^ 2 * (4 * Real.pi ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ by positivity
      _ = 4 * Real.pi ^ 2 := by rw [← Finset.sum_mul, cfg.sum_norm_sq_qpeAmp j, one_mul]
  have hbad : (∑ k ∈ S.filter (fun k ↦ ¬ |cfg.phaseError k j| ≤ 2 * Real.pi),
      ‖cfg.qpeAmp k j‖ ^ 2 * cfg.phaseError k j ^ 2) ≤ 16 * Real.pi ^ 2 / 3 := by
    let Tbad : Finset (Fin cfg.dimC) :=
      Finset.univ.filter (fun k : Fin cfg.dimC ↦ 2 * Real.pi < |cfg.phaseError k j|)
    have hsub : S.filter (fun k ↦ ¬ |cfg.phaseError k j| ≤ 2 * Real.pi) ⊆ Tbad := fun k hk ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ k, lt_of_not_ge (Finset.mem_filter.mp hk).2⟩
    have hterm : ∀ k ∈ S.filter (fun k ↦ ¬ |cfg.phaseError k j| ≤ 2 * Real.pi),
        ‖cfg.qpeAmp k j‖ ^ 2 * cfg.phaseError k j ^ 2 ≤
          64 * Real.pi ^ 2 * (1 / cfg.phaseError k j ^ 2) := by
      intro k hk
      obtain ⟨hkS, hk_gt⟩ := Finset.mem_filter.mp hk
      have hgt : 2 * Real.pi < |cfg.phaseError k j| := lt_of_not_ge hk_gt
      have habs_le : |cfg.phaseError k j| ≤ Real.pi * cfg.dimC :=
        abs_phaseError_le_pi_mul_of_neg_pi_mul_le cfg ht₀ j hlam1 k (Finset.mem_filter.mp hkS).2
      have hT3 : 3 ≤ cfg.dimC := by
        have h2 : (2 : ℝ) < cfg.dimC :=
          lt_of_mul_lt_mul_left (by linarith : Real.pi * 2 < Real.pi * cfg.dimC) Real.pi_pos.le
        have h2nat : 2 < cfg.dimC := by exact_mod_cast h2
        omega
      have hamp : ‖cfg.qpeAmp k j‖ ≤ 8 * Real.pi / cfg.phaseError k j ^ 2 := by
        rw [qpeAmp_eq_qpeAmpOfPhase]; exact (norm_qpeAmpOfPhase_lt hT3 hgt habs_le).le
      have hδ_ne : cfg.phaseError k j ≠ 0 := abs_pos.mp (lt_trans (by positivity) hgt)
      have hmul := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) hamp 2) (sq_nonneg (cfg.phaseError k j))
      exact hmul.trans_eq (by field_simp [hδ_ne]; ring)
    calc (∑ k ∈ S.filter (fun k ↦ ¬ |cfg.phaseError k j| ≤ 2 * Real.pi),
            ‖cfg.qpeAmp k j‖ ^ 2 * cfg.phaseError k j ^ 2)
        ≤ ∑ k ∈ S.filter (fun k ↦ ¬ |cfg.phaseError k j| ≤ 2 * Real.pi),
            64 * Real.pi ^ 2 * (1 / cfg.phaseError k j ^ 2) := Finset.sum_le_sum hterm
      _ ≤ ∑ k ∈ Tbad, 64 * Real.pi ^ 2 * (1 / cfg.phaseError k j ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      _ = 64 * Real.pi ^ 2 * ∑ k ∈ Tbad, 1 / cfg.phaseError k j ^ 2 :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ 64 * Real.pi ^ 2 * (1 / 12) :=
          mul_le_mul_of_nonneg_left (cfg.sum_inv_sq_phaseError_filter_lt j).le (by positivity)
      _ = 16 * Real.pi ^ 2 / 3 := by ring
  linarith

private lemma sum_wrapped_qpeAmp_mul_diffSq_le (cfg : HHLCircuit)
    (ht₀ : cfg.t₀ ≤ Real.pi * cfg.dimC) (j : Fin cfg.dimI)
    (hlam0 : 1 / cfg.κ ≤ cfg.eig j) (hlam1 : cfg.eig j ≤ 1) :
    (∑ k ∈ Finset.univ.filter
        (fun k : Fin cfg.dimC ↦ ¬ -Real.pi * cfg.dimC ≤ cfg.phaseError k j),
      ‖cfg.qpeAmp k j‖ ^ 2 * cfg.diffSq k j) ≤
      (32 * Real.pi ^ 2 / 3) * (cfg.κ / cfg.t₀) ^ 2 *
        (filterF cfg.κTilde (cfg.eig j) ^ 2 + filterG cfg.κTilde (cfg.eig j) ^ 2) := by
  have hj_pos : 0 < cfg.eig j := lt_of_lt_of_le (one_div_pos.mpr cfg.κ_pos) hlam0
  have hκ0 : 0 < cfg.κTilde := cfg.κTilde_pos
  let Swrap : Finset (Fin cfg.dimC) :=
    Finset.univ.filter (fun k : Fin cfg.dimC ↦ cfg.phaseError k j < -Real.pi * cfg.dimC)
  have hset : Finset.univ.filter
      (fun k : Fin cfg.dimC ↦ ¬ -Real.pi * cfg.dimC ≤ cfg.phaseError k j) = Swrap := by
    ext k; simp [Swrap, not_le]
  rw [hset]
  let FGj : ℝ := filterF cfg.κTilde (cfg.eig j) ^ 2 + filterG cfg.κTilde (cfg.eig j) ^ 2
  have hFGj_ge : 1 / (4 * cfg.κTilde ^ 2) ≤ FGj :=
    filterF_sq_add_filterG_sq_ge cfg.hκTilde hlam1
  have hFGj_pos : 0 < FGj := filterF_sq_add_filterG_sq_pos hκ0 (cfg.eig j)
  have hterm : ∀ k ∈ Swrap,
      ‖cfg.qpeAmp k j‖ ^ 2 * cfg.diffSq k j ≤
        (256 * Real.pi ^ 2 * (cfg.κ / cfg.t₀) ^ 2 * FGj) *
          (1 / (cfg.eig j * cfg.t₀ + 2 * Real.pi * ((cfg.dimC - (k : ℕ) : ℕ) : ℝ)) ^ 2) := by
    intro k hk
    have hwrap : cfg.phaseError k j < -Real.pi * cfg.dimC := (Finset.mem_filter.mp hk).2
    have hk_approx : 1 < cfg.approxEig k := by
      have hwrap' := hwrap
      rw [cfg.phaseError_def] at hwrap'
      have h1 : Real.pi * cfg.dimC < 2 * Real.pi * (k : ℝ) := by
        linarith [mul_pos hj_pos cfg.ht₀]
      rw [cfg.approxEig_def, div_mul_eq_mul_div, one_lt_div cfg.ht₀]
      exact lt_of_le_of_lt ht₀ h1
    have hFGk_le : filterF cfg.κTilde (cfg.approxEig k) ^ 2 +
        filterG cfg.κTilde (cfg.approxEig k) ^ 2 ≤ FGj := by
      have h1_ge : 1 / cfg.κTilde ≤ 1 := div_le_one_of_le₀ cfg.hκTilde hκ0.le
      have hhalf : 1 / (2 * cfg.κTilde) ≤ 1 / cfg.κTilde :=
        one_div_le_one_div_of_le hκ0 (by linarith)
      rw [filterF_def, filterG_def]
      split_ifs with h1 h2
      · linarith
      · linarith
      · have hden : 4 * cfg.κTilde ^ 2 ≤ 4 * cfg.κTilde ^ 2 * cfg.approxEig k ^ 2 :=
          le_mul_of_one_le_right (by positivity) (one_le_pow₀ hk_approx.le)
        have hle_inv : (1 / (2 * cfg.κTilde * cfg.approxEig k)) ^ 2 + 0 ^ 2 ≤
            1 / (4 * cfg.κTilde ^ 2) := by
          rw [show (1 / (2 * cfg.κTilde * cfg.approxEig k)) ^ 2 + 0 ^ 2 =
              1 / (4 * cfg.κTilde ^ 2 * cfg.approxEig k ^ 2) by ring]
          exact one_div_le_one_div_of_le (by positivity) hden
        exact hle_inv.trans hFGj_ge
    have hdiff_le : cfg.diffSq k j ≤ 4 * FGj := by
      rw [diffSq_apply]
      have hquad : ∀ a b c d : ℝ,
          (a - b) ^ 2 + (c - d) ^ 2 ≤ 2 * (a ^ 2 + c ^ 2) + 2 * (b ^ 2 + d ^ 2) :=
        fun a b c d ↦ by nlinarith [sq_nonneg (a + b), sq_nonneg (c + d)]
      linarith [hquad (filterF cfg.κTilde (cfg.approxEig k)) (filterF cfg.κTilde (cfg.eig j))
        (filterG cfg.κTilde (cfg.approxEig k)) (filterG cfg.κTilde (cfg.eig j))]
    let δ' : ℝ := cfg.eig j * cfg.t₀ + 2 * Real.pi * ((cfg.dimC - (k : ℕ) : ℕ) : ℝ)
    obtain ⟨hδ'_gt, _, _, hamp_lt⟩ := norm_qpeAmp_wrapped_lt cfg ht₀ j hj_pos hlam1 k hwrap
    have hδ'_pos : 0 < δ' := lt_trans (by positivity) hδ'_gt
    have hδ'_ge : cfg.t₀ / cfg.κ ≤ δ' := by
      have h1 : cfg.t₀ / cfg.κ ≤ cfg.eig j * cfg.t₀ := by
        rw [div_eq_inv_mul, ← one_div]; exact mul_le_mul_of_nonneg_right hlam0 cfg.ht₀.le
      have h2 : 0 ≤ 2 * Real.pi * ((cfg.dimC - (k : ℕ) : ℕ) : ℝ) := by positivity
      dsimp [δ']; linarith
    have hinv_sq_le : 1 / δ' ^ 2 ≤ (cfg.κ / cfg.t₀) ^ 2 := by
      have h1 := one_div_le_one_div_of_le (div_pos cfg.ht₀ cfg.κ_pos) hδ'_ge
      rw [one_div_div] at h1
      simpa [one_div, inv_pow] using pow_le_pow_left₀ (by positivity) h1 2
    have hamp_sq : ‖cfg.qpeAmp k j‖ ^ 2 ≤
        64 * Real.pi ^ 2 * (cfg.κ / cfg.t₀) ^ 2 * (1 / δ' ^ 2) := by
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hamp_lt.le 2
      rw [show (8 * Real.pi / δ' ^ 2) ^ 2 =
          64 * Real.pi ^ 2 * (1 / δ' ^ 2) * (1 / δ' ^ 2) by ring] at hsq
      exact hsq.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hinv_sq_le (by positivity)) (by positivity))
    calc ‖cfg.qpeAmp k j‖ ^ 2 * cfg.diffSq k j
        ≤ (64 * Real.pi ^ 2 * (cfg.κ / cfg.t₀) ^ 2 * (1 / δ' ^ 2)) * (4 * FGj) :=
          mul_le_mul hamp_sq hdiff_le (by rw [diffSq_apply]; positivity) (by positivity)
      _ = (256 * Real.pi ^ 2 * (cfg.κ / cfg.t₀) ^ 2 * FGj) * (1 / δ' ^ 2) := by ring
  calc (∑ k ∈ Swrap, ‖cfg.qpeAmp k j‖ ^ 2 * cfg.diffSq k j)
      ≤ ∑ k ∈ Swrap, (256 * Real.pi ^ 2 * (cfg.κ / cfg.t₀) ^ 2 * FGj) *
          (1 / (cfg.eig j * cfg.t₀ + 2 * Real.pi * ((cfg.dimC - (k : ℕ) : ℕ) : ℝ)) ^ 2) :=
        Finset.sum_le_sum hterm
    _ = (256 * Real.pi ^ 2 * (cfg.κ / cfg.t₀) ^ 2 * FGj) *
          ∑ k ∈ Swrap,
            1 / (cfg.eig j * cfg.t₀ + 2 * Real.pi * ((cfg.dimC - (k : ℕ) : ℕ) : ℝ)) ^ 2 :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (256 * Real.pi ^ 2 * (cfg.κ / cfg.t₀) ^ 2 * FGj) * (1 / 24) :=
        mul_le_mul_of_nonneg_left (cfg.sum_inv_sq_wrappedPhaseError_filter_lt j hj_pos).le
          (by positivity)
    _ = (32 * Real.pi ^ 2 / 3) * (cfg.κ / cfg.t₀) ^ 2 * FGj := by ring

/-- Upper bound on the ratio `cfg.expectQPE cfg.diffSq / cfg.idealProbWellIll` for `t₀ ≤ π T`,
`κ̃ ≤ Cκ * κ`, and eigenvalues in `[1 / κ, 1]`. -/
theorem expectQPE_diffSq_div_idealProbWellIll_le (cfg : HHLCircuit) {Cκ : ℝ}
    (hκTilde : cfg.κTilde ≤ Cκ * cfg.κ) (ht₀ : cfg.t₀ ≤ Real.pi * cfg.dimC)
    (heig : ∀ j, 1 / cfg.κ ≤ cfg.eig j ∧ cfg.eig j ≤ 1) :
    cfg.expectQPE cfg.diffSq / cfg.idealProbWellIll ≤
      postSelectDiffConst Cκ * (cfg.κ / cfg.t₀) ^ 2 := by
  have hpbar : 0 < cfg.idealProbWellIll := cfg.idealProbWellIll_pos
  have hκ0 : 0 < cfg.κTilde := cfg.κTilde_pos
  have ht₀_pos : 0 < cfg.t₀ := cfg.ht₀
  rw [div_le_iff₀ hpbar, expectQPE_def, idealProbWellIll_def, expectEig_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [show postSelectDiffConst Cκ * (cfg.κ / cfg.t₀) ^ 2 *
        (‖cfg.beta j‖ ^ 2 * (filterF cfg.κTilde (cfg.eig j) ^ 2 +
          filterG cfg.κTilde (cfg.eig j) ^ 2)) =
      ‖cfg.beta j‖ ^ 2 * (postSelectDiffConst Cκ * (cfg.κ / cfg.t₀) ^ 2 *
        (filterF cfg.κTilde (cfg.eig j) ^ 2 + filterG cfg.κTilde (cfg.eig j) ^ 2)) by ring]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  let FGj : ℝ := filterF cfg.κTilde (cfg.eig j) ^ 2 + filterG cfg.κTilde (cfg.eig j) ^ 2
  have hFGj_pos : 0 < FGj := filterF_sq_add_filterG_sq_pos hκ0 (cfg.eig j)
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun k : Fin cfg.dimC ↦ -Real.pi * cfg.dimC ≤ cfg.phaseError k j)]
  have hunw : (∑ k ∈ Finset.univ.filter
        (fun k : Fin cfg.dimC ↦ -Real.pi * cfg.dimC ≤ cfg.phaseError k j),
      ‖cfg.qpeAmp k j‖ ^ 2 * cfg.diffSq k j) ≤
      (448 * Real.pi ^ 4 / 3 * Cκ ^ 2) * (cfg.κ / cfg.t₀) ^ 2 * FGj := by
    have hratio : (cfg.κTilde / cfg.t₀) ^ 2 ≤ Cκ ^ 2 * (cfg.κ / cfg.t₀) ^ 2 := by
      have hdiv : cfg.κTilde / cfg.t₀ ≤ Cκ * cfg.κ / cfg.t₀ :=
        div_le_div_of_nonneg_right hκTilde ht₀_pos.le
      exact (pow_le_pow_left₀ (by positivity) hdiv 2).trans_eq (by ring)
    calc (∑ k ∈ Finset.univ.filter
            (fun k : Fin cfg.dimC ↦ -Real.pi * cfg.dimC ≤ cfg.phaseError k j),
            ‖cfg.qpeAmp k j‖ ^ 2 * cfg.diffSq k j)
        ≤ ∑ k ∈ Finset.univ.filter
            (fun k : Fin cfg.dimC ↦ -Real.pi * cfg.dimC ≤ cfg.phaseError k j),
            (16 * Real.pi ^ 2 * (cfg.κTilde / cfg.t₀) ^ 2 * FGj) *
              (‖cfg.qpeAmp k j‖ ^ 2 * cfg.phaseError k j ^ 2) :=
          Finset.sum_le_sum fun k _ ↦
            (mul_le_mul_of_nonneg_left (cfg.filter_diff_sq_le k j) (sq_nonneg _)).trans_eq
              (by dsimp [FGj]; ring)
      _ = (16 * Real.pi ^ 2 * (cfg.κTilde / cfg.t₀) ^ 2 * FGj) *
            ∑ k ∈ Finset.univ.filter
              (fun k : Fin cfg.dimC ↦ -Real.pi * cfg.dimC ≤ cfg.phaseError k j),
              ‖cfg.qpeAmp k j‖ ^ 2 * cfg.phaseError k j ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ (16 * Real.pi ^ 2 * (cfg.κTilde / cfg.t₀) ^ 2 * FGj) * (28 * Real.pi ^ 2 / 3) :=
          mul_le_mul_of_nonneg_left
            (cfg.sum_unwrapped_qpeAmp_mul_phaseError_sq_le ht₀ j (heig j).2) (by positivity)
      _ = (448 * Real.pi ^ 4 / 3 * FGj) * (cfg.κTilde / cfg.t₀) ^ 2 := by ring
      _ ≤ (448 * Real.pi ^ 4 / 3 * FGj) * (Cκ ^ 2 * (cfg.κ / cfg.t₀) ^ 2) :=
          mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = (448 * Real.pi ^ 4 / 3 * Cκ ^ 2) * (cfg.κ / cfg.t₀) ^ 2 * FGj := by ring
  have hwrap := cfg.sum_wrapped_qpeAmp_mul_diffSq_le ht₀ j (heig j).1 (heig j).2
  rw [postSelectDiffConst_def]
  linarith [show (448 * Real.pi ^ 4 / 3 * Cκ ^ 2 + 32 * Real.pi ^ 2 / 3) *
      (cfg.κ / cfg.t₀) ^ 2 * FGj =
      (448 * Real.pi ^ 4 / 3 * Cκ ^ 2) * (cfg.κ / cfg.t₀) ^ 2 * FGj +
        (32 * Real.pi ^ 2 / 3) * (cfg.κ / cfg.t₀) ^ 2 * FGj by ring]

/-- Upper bound `O(κ / t₀)` on the cross-difference expectation ratio
`|cfg.expectQPE cfg.crossDiff| / cfg.idealProbWellIll`. -/
theorem abs_expectQPE_crossDiff_div_idealProbWellIll_le (cfg : HHLCircuit) {Cκ : ℝ}
    (hκTilde : cfg.κTilde ≤ Cκ * cfg.κ) (ht₀ : cfg.t₀ ≤ Real.pi * cfg.dimC)
    (heig : ∀ j, 1 / cfg.κ ≤ cfg.eig j ∧ cfg.eig j ≤ 1) :
    |cfg.expectQPE cfg.crossDiff| / cfg.idealProbWellIll ≤
      Real.sqrt (postSelectDiffConst Cκ) * (cfg.κ / cfg.t₀) := by
  have hpbar : 0 < cfg.idealProbWellIll := cfg.idealProbWellIll_pos
  have hpt : ∀ (k : Fin cfg.dimC) (j : Fin cfg.dimI),
      |cfg.crossDiff k j| ≤
        Real.sqrt (cfg.diffSq k j) *
          Real.sqrt (filterF cfg.κTilde (cfg.eig j) ^ 2 +
            filterG cfg.κTilde (cfg.eig j) ^ 2) := fun k j ↦ by
    let a := filterF cfg.κTilde (cfg.approxEig k) - filterF cfg.κTilde (cfg.eig j)
    let b := filterG cfg.κTilde (cfg.approxEig k) - filterG cfg.κTilde (cfg.eig j)
    let c := filterF cfg.κTilde (cfg.eig j)
    let d := filterG cfg.κTilde (cfg.eig j)
    rw [crossDiff_apply, diffSq_apply, ← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (a * d - b * c)])
  have hexp_le : |cfg.expectQPE cfg.crossDiff| ≤
      Real.sqrt (cfg.expectQPE cfg.diffSq) * Real.sqrt cfg.idealProbWellIll := by
    have h1 := (cfg.abs_expectQPE_le cfg.crossDiff).trans (cfg.expectQPE_mono hpt)
    have h2 := (le_abs_self _).trans (cfg.abs_expectQPE_mul_le_sqrt_mul_sqrt
      (fun k j ↦ Real.sqrt (cfg.diffSq k j))
      (fun _ j ↦ Real.sqrt (filterF cfg.κTilde (cfg.eig j) ^ 2 +
        filterG cfg.κTilde (cfg.eig j) ^ 2)))
    have hsq1 : (fun k j ↦ Real.sqrt (cfg.diffSq k j) ^ 2) = cfg.diffSq := by
      ext k j; rw [Real.sq_sqrt (by rw [diffSq_apply]; positivity)]
    have hsq2 : cfg.expectQPE (fun _ j ↦
        Real.sqrt (filterF cfg.κTilde (cfg.eig j) ^ 2 +
          filterG cfg.κTilde (cfg.eig j) ^ 2) ^ 2) = cfg.idealProbWellIll := by
      rw [cfg.expectQPE_const_left, idealProbWellIll_def]
      exact congrArg cfg.expectEig (funext fun j ↦ Real.sq_sqrt (by positivity))
    rw [hsq1, hsq2] at h2; exact h1.trans h2
  have hdiv : |cfg.expectQPE cfg.crossDiff| / cfg.idealProbWellIll ≤
      Real.sqrt (cfg.expectQPE cfg.diffSq / cfg.idealProbWellIll) := by
    refine (div_le_div_of_nonneg_right hexp_le hpbar.le).trans_eq ?_
    rw [Real.sqrt_div (cfg.expectQPE_nonneg fun _ _ ↦ by rw [diffSq_apply]; positivity)]
    have hspbar : Real.sqrt cfg.idealProbWellIll ≠ 0 := (Real.sqrt_pos.mpr hpbar).ne'
    field_simp [hpbar.ne', hspbar]
    rw [Real.sq_sqrt hpbar.le]
  calc |cfg.expectQPE cfg.crossDiff| / cfg.idealProbWellIll
      ≤ Real.sqrt (cfg.expectQPE cfg.diffSq / cfg.idealProbWellIll) := hdiv
    _ ≤ Real.sqrt (postSelectDiffConst Cκ * (cfg.κ / cfg.t₀) ^ 2) :=
        Real.sqrt_le_sqrt (cfg.expectQPE_diffSq_div_idealProbWellIll_le hκTilde ht₀ heig)
    _ = Real.sqrt (postSelectDiffConst Cκ) * (cfg.κ / cfg.t₀) := by
        rw [Real.sqrt_mul (postSelectDiffConst_pos Cκ).le,
          Real.sqrt_sq (div_nonneg cfg.κ_pos.le cfg.ht₀.le)]

/-- Relative error bound between the practical and ideal post-selection probabilities `p` and
`p̄`. -/
theorem abs_practicalProbWellIll_sub_div_le (cfg : HHLCircuit) {Cκ : ℝ}
    (hκTilde : cfg.κTilde ≤ Cκ * cfg.κ) (ht₀ : cfg.t₀ ≤ Real.pi * cfg.dimC)
    (heig : ∀ j, 1 / cfg.κ ≤ cfg.eig j ∧ cfg.eig j ≤ 1) :
    |cfg.practicalProbWellIll - cfg.idealProbWellIll| / cfg.idealProbWellIll ≤
      postSelectDiffConst Cκ * (cfg.κ / cfg.t₀) ^ 2 +
        2 * Real.sqrt (postSelectDiffConst Cκ) * (cfg.κ / cfg.t₀) := by
  have hpbar : 0 < cfg.idealProbWellIll := cfg.idealProbWellIll_pos
  have hD_nonneg : 0 ≤ cfg.expectQPE cfg.diffSq :=
    cfg.expectQPE_nonneg fun _ _ ↦ by rw [diffSq_apply]; positivity
  have htri : |cfg.practicalProbWellIll - cfg.idealProbWellIll| ≤
      cfg.expectQPE cfg.diffSq + 2 * |cfg.expectQPE cfg.crossDiff| := by
    rw [cfg.practicalProbWellIll_sub_idealProbWellIll]
    calc |cfg.expectQPE cfg.diffSq + 2 * cfg.expectQPE cfg.crossDiff|
        ≤ |cfg.expectQPE cfg.diffSq| + |2 * cfg.expectQPE cfg.crossDiff| := abs_add_le _ _
      _ = cfg.expectQPE cfg.diffSq + 2 * |cfg.expectQPE cfg.crossDiff| := by
          rw [abs_of_nonneg hD_nonneg, abs_mul, abs_of_pos zero_lt_two]
  have hdiv : |cfg.practicalProbWellIll - cfg.idealProbWellIll| / cfg.idealProbWellIll ≤
      cfg.expectQPE cfg.diffSq / cfg.idealProbWellIll +
        2 * (|cfg.expectQPE cfg.crossDiff| / cfg.idealProbWellIll) :=
    (div_le_div_of_nonneg_right htri hpbar.le).trans_eq (by ring)
  linarith [cfg.expectQPE_diffSq_div_idealProbWellIll_le hκTilde ht₀ heig,
    cfg.abs_expectQPE_crossDiff_div_idealProbWellIll_le hκTilde ht₀ heig]

/-- Linear `O(κ / t₀)` relative post-selection probability error bound in the regime `cfg.κ ≤ t₀`.
-/
theorem abs_practicalProbWellIll_sub_div_le_of_le (cfg : HHLCircuit) {Cκ : ℝ}
    (hκTilde : cfg.κTilde ≤ Cκ * cfg.κ) (ht₀ : cfg.t₀ ≤ Real.pi * cfg.dimC)
    (heig : ∀ j, 1 / cfg.κ ≤ cfg.eig j ∧ cfg.eig j ≤ 1) (hκt₀ : cfg.κ ≤ cfg.t₀) :
    |cfg.practicalProbWellIll - cfg.idealProbWellIll| / cfg.idealProbWellIll ≤
      (postSelectDiffConst Cκ + 2 * Real.sqrt (postSelectDiffConst Cκ)) *
        (cfg.κ / cfg.t₀) := by
  have h := cfg.abs_practicalProbWellIll_sub_div_le hκTilde ht₀ heig
  have hr_nonneg : 0 ≤ cfg.κ / cfg.t₀ := div_nonneg cfg.κ_pos.le cfg.ht₀.le
  have hr_le_one : cfg.κ / cfg.t₀ ≤ 1 := (div_le_one cfg.ht₀).mpr hκt₀
  have hsq_le : (cfg.κ / cfg.t₀) ^ 2 ≤ cfg.κ / cfg.t₀ := by nlinarith
  have hc_pos : 0 < postSelectDiffConst Cκ := postSelectDiffConst_pos Cκ
  nlinarith

/-- Quadratic fidelity lower bound
`1 - postSelectErrorConst Cκ * (κ / t₀)^2 ≤ Re ⟪|x⟩, |x̄⟩⟫` under post-selection onto
`span{|well⟩, |ill⟩}`. -/
theorem re_inner_practicalPostSelectWellIll_idealPostSelectWellIll_ge (cfg : HHLCircuit) {Cκ : ℝ}
    (hκTilde : cfg.κTilde ≤ Cκ * cfg.κ) (ht₀ : cfg.t₀ ≤ Real.pi * cfg.dimC)
    (heig : ∀ j, 1 / cfg.κ ≤ cfg.eig j ∧ cfg.eig j ≤ 1) :
    1 - postSelectErrorConst Cκ * (cfg.κ / cfg.t₀) ^ 2 ≤
      Complex.re ⟪cfg.practicalPostSelectWellIll, cfg.idealPostSelectWellIll⟫ := by
  let M : ℝ := Real.sqrt (postSelectDiffConst Cκ) * (cfg.κ / cfg.t₀)
  have hM_nonneg : 0 ≤ M :=
    mul_nonneg (Real.sqrt_nonneg _) (div_nonneg cfg.κ_pos.le cfg.ht₀.le)
  have hM_sq : M ^ 2 = postSelectDiffConst Cκ * (cfg.κ / cfg.t₀) ^ 2 := by
    dsimp [M]; rw [mul_pow, Real.sq_sqrt (postSelectDiffConst_pos Cκ).le]
  rw [show postSelectErrorConst Cκ * (cfg.κ / cfg.t₀) ^ 2 = 2 * M ^ 2 by
    rw [postSelectErrorConst_def, hM_sq]; ring]
  rcases le_or_gt M 1 with hM_le | hM_gt
  · have hpbar : 0 < cfg.idealProbWellIll := cfg.idealProbWellIll_pos
    have hM2_le_M : M ^ 2 ≤ M := by nlinarith
    have h1 := cfg.expectQPE_diffSq_div_idealProbWellIll_le hκTilde ht₀ heig
    have h2 := cfg.abs_expectQPE_crossDiff_div_idealProbWellIll_le hκTilde ht₀ heig
    have h3 := cfg.abs_practicalProbWellIll_sub_div_le hκTilde ht₀ heig
    rw [← hM_sq] at h1 h3
    change |cfg.expectQPE cfg.crossDiff| / cfg.idealProbWellIll ≤ M at h2
    have hterm1 : cfg.expectQPE cfg.diffSq / (2 * cfg.idealProbWellIll) ≤ M ^ 2 / 2 := by
      rw [show cfg.expectQPE cfg.diffSq / (2 * cfg.idealProbWellIll) =
          (cfg.expectQPE cfg.diffSq / cfg.idealProbWellIll) / 2 by ring]; linarith
    have hprob_le : |cfg.practicalProbWellIll - cfg.idealProbWellIll| /
        cfg.idealProbWellIll ≤ 3 * M := by linarith
    have hterm2 : (cfg.practicalProbWellIll - cfg.idealProbWellIll) /
        (2 * cfg.idealProbWellIll ^ 2) * cfg.expectQPE cfg.crossDiff ≤ 3 * M ^ 2 / 2 := by
      have habs : (cfg.practicalProbWellIll - cfg.idealProbWellIll) /
          (2 * cfg.idealProbWellIll ^ 2) * cfg.expectQPE cfg.crossDiff ≤
          (|cfg.practicalProbWellIll - cfg.idealProbWellIll| / cfg.idealProbWellIll) *
            (|cfg.expectQPE cfg.crossDiff| / cfg.idealProbWellIll) / 2 := by
        refine (le_abs_self _).trans_eq ?_
        have hden : |2 * cfg.idealProbWellIll ^ 2| = 2 * cfg.idealProbWellIll ^ 2 :=
          abs_of_pos (by positivity)
        rw [abs_mul, abs_div, hden]; ring
      have hprod := mul_le_mul hprob_le h2 (by positivity) (by positivity)
      linarith
    linarith [cfg.re_inner_postSelectWellIll_ge_one_sub_terms]
  · have hM2_gt : 1 < M ^ 2 := by nlinarith
    linarith [cfg.re_inner_practicalPostSelectWellIll_idealPostSelectWellIll_nonneg]

/-- Euclidean error bound `‖|x⟩ - |x̄⟩‖ ≤ √(2 * postSelectErrorConst Cκ) * (κ / t₀)` between the
practical and ideal post-selected states in `span{|well⟩, |ill⟩}`. -/
theorem norm_practicalPostSelectWellIll_sub_idealPostSelectWellIll_le (cfg : HHLCircuit) {Cκ : ℝ}
    (hκTilde : cfg.κTilde ≤ Cκ * cfg.κ) (ht₀ : cfg.t₀ ≤ Real.pi * cfg.dimC)
    (heig : ∀ j, 1 / cfg.κ ≤ cfg.eig j ∧ cfg.eig j ≤ 1) :
    ‖cfg.practicalPostSelectWellIll - cfg.idealPostSelectWellIll‖ ≤
      Real.sqrt (2 * postSelectErrorConst Cκ) * (cfg.κ / cfg.t₀) := by
  rw [norm_sub_eq_of_norm_eq_one cfg.norm_practicalPostSelectWellIll
    cfg.norm_idealPostSelectWellIll]
  have hfid := cfg.re_inner_practicalPostSelectWellIll_idealPostSelectWellIll_ge hκTilde ht₀ heig
  have hle : 2 * (1 - Complex.re ⟪cfg.practicalPostSelectWellIll, cfg.idealPostSelectWellIll⟫) ≤
      (2 * postSelectErrorConst Cκ) * (cfg.κ / cfg.t₀) ^ 2 := by linarith
  calc Real.sqrt
        (2 * (1 - Complex.re ⟪cfg.practicalPostSelectWellIll, cfg.idealPostSelectWellIll⟫))
      ≤ Real.sqrt ((2 * postSelectErrorConst Cκ) * (cfg.κ / cfg.t₀) ^ 2) :=
        Real.sqrt_le_sqrt hle
    _ = Real.sqrt (2 * postSelectErrorConst Cκ) * (cfg.κ / cfg.t₀) := by
        rw [Real.sqrt_mul (mul_pos zero_lt_two (postSelectErrorConst_pos Cκ)).le,
          Real.sqrt_sq (div_nonneg cfg.κ_pos.le cfg.ht₀.le)]

end HHLCircuit

end Papers.arxiv_2401_17182
