module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hristo Papazov, Scott Pesme, Nicolas
   Flammarion, "Leveraging Continuous Time to Understand Momentum When Training Diagonal Linear
   Networks", arXiv:2403.05293 (v1), https://arxiv.org/abs/2403.05293v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.HeavyBall
public import PaperLib.Optimization.FirstOrder.HeavyBallFlow
public import PaperLib.Optimization.FirstOrder.HyperbolicEntropy
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Orthogonal
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# Diagonal Linear Networks: Core Definitions, Reparametrisation, and Tilted Mirror Potentials

Shared definitions and foundational calculus API for Papazov, Pesme, and Flammarion,
*Leveraging Continuous Time to Understand Momentum When Training Diagonal Linear Networks*
(`arXiv:2403.05293v1`), Sections 3–4, Appendix B, and Appendix C.2, formulated on canonical
`EuclideanSpace ℝ (Fin d)` and `EuclideanSpace ℝ (Fin d ⊕ Fin d)` carriers under standard Lean
axioms.

## Main declarations

- **Hadamard product, $\ell_\infty$ bounds, and product-space bridges**: `hadamardMul`, `vecSq`,
  `abs_ofLp_le_infNorm`, `infNorm_le_iff`, `dlnPair`, `dlnU`, `dlnV`, `inner_dlnPair`,
  `norm_sq_dlnPair`, `norm_dlnU_le`, `norm_dlnV_le`, `norm_dlnPair_le`.
- **Overparametrised linear regression (Section 3)**: `interpolatorSet`, `featureSpan`,
  `interpolatorSet_eq_vadd`, `leastSquaresLoss`, `gradLeastSquaresLoss`,
  `hasGradientAt_leastSquaresLoss`, `gradient_leastSquaresLoss`, `analyticOnNhd_leastSquaresLoss`,
  `batchLoss`, `gradBatchLoss`, `hasGradientAt_batchLoss`, `gradient_batchLoss`.
- **2-layer diagonal linear network & Appendix B reparametrisation**: `predictor`, `dlnLoss`,
  `hasGradientAt_dlnLoss`, `gradient_dlnLoss`, `analyticOnNhd_dlnLoss`, `balancedness`,
  `initScale`, `wPlus`, `wMinus`, `IsDLNMGFSolution`, `isDLNMGFSolution_iff_coord`,
  `IsDLNGFSolution`, `IsSMGDTrajectory`, `isSMGDTrajectory_iff_wPlus_wMinus`,
  `isSMGDTrajectory_iff_heavyBallStep`, `isMGDTrajectory_eq_heavyBallIter`.
- **Tilted mirror potential (Appendix C.2)**: `mirrorPotential`, `gradMirrorPotential`,
  `hasGradientAt_mirrorPotential`, `gradient_mirrorPotential`,
  `hyperbolicBregmanDiv_eq_mirrorPotential_sub`.

## Source correspondence

- Section 3 (`\label{mgf_dln}`, lines 3–51), Eq. `\label{eq:least_squares_loss}`, Eq.
  `\label{MGF:diag}`, Def. (`Balancedness`): `interpolatorSet`, `featureSpan`, `leastSquaresLoss`,
  `gradLeastSquaresLoss`, `predictor`, `dlnLoss`, `balancedness`, `initScale`, `IsDLNMGFSolution`,
  `IsDLNGFSolution`.
- Section 4, Eq. `\label{SMGD:diag}`: `batchLoss`, `gradBatchLoss`,
  `IsSMGDTrajectory`.
- Appendix B (`\label{reparametrisation}`, Eqs. `\label{w_mgf}` and `\label{w_mgd}`): `wPlus`,
  `wMinus`, `predictor_ofLp_eq_wPlus_sq_sub_wMinus_sq`,
  `balancedness_ofLp_eq_abs_wPlus_mul_wMinus`, `IsDLNMGFSolution.wPlus_ode`,
  `IsDLNMGFSolution.wMinus_ode`, `IsSMGDTrajectory.wPlus_rec`, `IsSMGDTrajectory.wMinus_rec`,
  `isSMGDTrajectory_iff_wPlus_wMinus`.
- Appendix C.2 (`\label{mirror_flow_proof}`, Eq. `\label{potential}`): `mirrorPotential`,
  `gradMirrorPotential`, `hyperbolicBregmanDiv_eq_mirrorPotential_sub`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_05293

open Filter Set
open scoped ContDiff InnerProductSpace Pointwise RealInnerProductSpace Topology

/-! ### 1. Hadamard Product, $\ell_\infty$ Bounds, and Product-Space Bridges -/

section HadamardAndPair

/-- Coordinatewise Hadamard product $u \odot v$ on `EuclideanSpace ℝ (Fin d)`. -/
def hadamardMul {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ u.ofLp i * v.ofLp i

theorem hadamardMul_def {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    hadamardMul u v = WithLp.toLp 2 fun i ↦ u.ofLp i * v.ofLp i := by rfl

@[simp, grind =]
theorem hadamardMul_ofLp {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (hadamardMul u v).ofLp i = u.ofLp i * v.ofLp i := by rfl

theorem hadamardMul_comm {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    hadamardMul u v = hadamardMul v u := by ext i; simp [mul_comm]

theorem hadamardMul_assoc {d : ℕ} (u v w : EuclideanSpace ℝ (Fin d)) :
    hadamardMul (hadamardMul u v) w = hadamardMul u (hadamardMul v w) := by ext i; simp [mul_assoc]

@[simp] theorem zero_hadamardMul {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    hadamardMul 0 v = 0 := by ext i; simp

@[simp] theorem hadamardMul_zero {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    hadamardMul u 0 = 0 := by ext i; simp

@[simp] theorem neg_hadamardMul {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    hadamardMul (-u) v = -hadamardMul u v := by ext i; simp

@[simp] theorem hadamardMul_neg {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    hadamardMul u (-v) = -hadamardMul u v := by ext i; simp

theorem add_hadamardMul {d : ℕ} (u v w : EuclideanSpace ℝ (Fin d)) :
    hadamardMul (u + v) w = hadamardMul u w + hadamardMul v w := by ext i; simp [add_mul]

theorem hadamardMul_add {d : ℕ} (u v w : EuclideanSpace ℝ (Fin d)) :
    hadamardMul u (v + w) = hadamardMul u v + hadamardMul u w := by ext i; simp [mul_add]

theorem sub_hadamardMul {d : ℕ} (u v w : EuclideanSpace ℝ (Fin d)) :
    hadamardMul (u - v) w = hadamardMul u w - hadamardMul v w := by ext i; simp [sub_mul]

theorem hadamardMul_sub {d : ℕ} (u v w : EuclideanSpace ℝ (Fin d)) :
    hadamardMul u (v - w) = hadamardMul u v - hadamardMul u w := by ext i; simp [mul_sub]

@[simp] theorem smul_hadamardMul {d : ℕ} (c : ℝ) (u v : EuclideanSpace ℝ (Fin d)) :
    hadamardMul (c • u) v = c • hadamardMul u v := by ext i; simp [mul_assoc]

@[simp] theorem hadamardMul_smul {d : ℕ} (c : ℝ) (u v : EuclideanSpace ℝ (Fin d)) :
    hadamardMul u (c • v) = c • hadamardMul u v := by ext i; simp [mul_left_comm]

theorem inner_hadamardMul_right {d : ℕ} (x u v : EuclideanSpace ℝ (Fin d)) :
    ⟪x, hadamardMul u v⟫_ℝ = ⟪hadamardMul x v, u⟫_ℝ := by
  simp only [PiLp.inner_apply, Real.inner_apply, hadamardMul_ofLp]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem inner_hadamardMul_left {d : ℕ} (u v x : EuclideanSpace ℝ (Fin d)) :
    ⟪hadamardMul u v, x⟫_ℝ = ⟪u, hadamardMul v x⟫_ℝ := by
  simp only [PiLp.inner_apply, Real.inner_apply, hadamardMul_ofLp]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Coordinatewise square $u^2 = u \odot u$ on `EuclideanSpace ℝ (Fin d)`. -/
def vecSq {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  hadamardMul u u

theorem vecSq_def {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) : vecSq u = hadamardMul u u := by rfl

@[simp, grind =]
theorem vecSq_ofLp {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (vecSq u).ofLp i = u.ofLp i ^ 2 := by simp [vecSq_def, sq]

/-- Coordinatewise absolute bound by the $\ell_\infty$ norm `‖u.ofLp‖`. -/
theorem abs_ofLp_le_infNorm {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    |u.ofLp i| ≤ ‖u.ofLp‖ := by
  simpa [Real.norm_eq_abs] using norm_le_pi_norm u.ofLp i

/-- Characterization of the $\ell_\infty$ norm bound `‖u.ofLp‖ ≤ c` for `0 ≤ c`. -/
theorem infNorm_le_iff {d : ℕ} {u : EuclideanSpace ℝ (Fin d)} {c : ℝ} (hc : 0 ≤ c) :
    ‖u.ofLp‖ ≤ c ↔ ∀ i, |u.ofLp i| ≤ c := by
  have h := pi_norm_le_iff_of_nonneg (x := u.ofLp) hc
  simp only [Real.norm_eq_abs] at h
  exact h

/-- Canonical embedding of `(u, v) : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)` into
`EuclideanSpace ℝ (Fin d ⊕ Fin d)` via `EuclideanSpace.sumEquivProd`. -/
noncomputable def dlnPair {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d ⊕ Fin d) :=
  (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := Fin d) (κ := Fin d)).symm (u, v)

theorem dlnPair_def {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    dlnPair u v =
      (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := Fin d) (κ := Fin d)).symm (u, v) := by rfl

/-- First block projection `u` of `w : EuclideanSpace ℝ (Fin d ⊕ Fin d)`. -/
noncomputable def dlnU {d : ℕ} (w : EuclideanSpace ℝ (Fin d ⊕ Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := Fin d) (κ := Fin d) w).1

theorem dlnU_def {d : ℕ} (w : EuclideanSpace ℝ (Fin d ⊕ Fin d)) :
    dlnU w = (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := Fin d) (κ := Fin d) w).1 := by rfl

/-- Second block projection `v` of `w : EuclideanSpace ℝ (Fin d ⊕ Fin d)`. -/
noncomputable def dlnV {d : ℕ} (w : EuclideanSpace ℝ (Fin d ⊕ Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := Fin d) (κ := Fin d) w).2

theorem dlnV_def {d : ℕ} (w : EuclideanSpace ℝ (Fin d ⊕ Fin d)) :
    dlnV w = (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := Fin d) (κ := Fin d) w).2 := by rfl

@[simp, grind =]
theorem dlnU_dlnPair {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) : dlnU (dlnPair u v) = u := by
  rw [dlnU_def, dlnPair_def, ContinuousLinearEquiv.apply_symm_apply]

@[simp, grind =]
theorem dlnV_dlnPair {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) : dlnV (dlnPair u v) = v := by
  rw [dlnV_def, dlnPair_def, ContinuousLinearEquiv.apply_symm_apply]

@[simp, grind =]
theorem dlnPair_dlnU_dlnV {d : ℕ} (w : EuclideanSpace ℝ (Fin d ⊕ Fin d)) :
    dlnPair (dlnU w) (dlnV w) = w := by
  rw [dlnPair_def, dlnU_def, dlnV_def, Prod.mk.eta, ContinuousLinearEquiv.symm_apply_apply]

@[simp, grind =]
theorem dlnU_ofLp {d : ℕ} (w : EuclideanSpace ℝ (Fin d ⊕ Fin d)) (i : Fin d) :
    (dlnU w).ofLp i = w.ofLp (Sum.inl i) := by rfl

@[simp, grind =]
theorem dlnV_ofLp {d : ℕ} (w : EuclideanSpace ℝ (Fin d ⊕ Fin d)) (i : Fin d) :
    (dlnV w).ofLp i = w.ofLp (Sum.inr i) := by rfl

@[simp, grind =]
theorem dlnPair_ofLp_inl {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (dlnPair u v).ofLp (Sum.inl i) = u.ofLp i := by rw [← dlnU_ofLp, dlnU_dlnPair]

@[simp, grind =]
theorem dlnPair_ofLp_inr {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (dlnPair u v).ofLp (Sum.inr i) = v.ofLp i := by rw [← dlnV_ofLp, dlnV_dlnPair]

theorem dlnPair_inj {d : ℕ} {u₁ v₁ u₂ v₂ : EuclideanSpace ℝ (Fin d)} :
    dlnPair u₁ v₁ = dlnPair u₂ v₂ ↔ u₁ = u₂ ∧ v₁ = v₂ :=
  ⟨fun h ↦ ⟨by simpa using congrArg dlnU h, by simpa using congrArg dlnV h⟩,
   fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ rfl⟩

@[simp] theorem dlnPair_zero {d : ℕ} :
    dlnPair (0 : EuclideanSpace ℝ (Fin d)) 0 = 0 := by simp [dlnPair_def]

theorem dlnPair_add {d : ℕ} (u₁ v₁ u₂ v₂ : EuclideanSpace ℝ (Fin d)) :
    dlnPair (u₁ + u₂) (v₁ + v₂) = dlnPair u₁ v₁ + dlnPair u₂ v₂ := by
  rw [dlnPair_def, dlnPair_def, dlnPair_def, ← map_add]; rfl

theorem dlnPair_sub {d : ℕ} (u₁ v₁ u₂ v₂ : EuclideanSpace ℝ (Fin d)) :
    dlnPair (u₁ - u₂) (v₁ - v₂) = dlnPair u₁ v₁ - dlnPair u₂ v₂ := by
  rw [dlnPair_def, dlnPair_def, dlnPair_def, ← map_sub]; rfl

theorem dlnPair_neg {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    dlnPair (-u) (-v) = -dlnPair u v := by
  rw [dlnPair_def, dlnPair_def, ← map_neg]; rfl

theorem dlnPair_smul {d : ℕ} (c : ℝ) (u v : EuclideanSpace ℝ (Fin d)) :
    dlnPair (c • u) (c • v) = c • dlnPair u v := by
  rw [dlnPair_def, dlnPair_def, ← map_smul]; rfl

@[simp]
theorem inner_dlnPair {d : ℕ} (u₁ v₁ u₂ v₂ : EuclideanSpace ℝ (Fin d)) :
    ⟪dlnPair u₁ v₁, dlnPair u₂ v₂⟫_ℝ = ⟪u₁, u₂⟫_ℝ + ⟪v₁, v₂⟫_ℝ := by
  simp [PiLp.inner_apply, Fintype.sum_sum_type]

@[simp]
theorem norm_sq_dlnPair {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    ‖dlnPair u v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_dlnPair, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]

theorem norm_dlnU_le {d : ℕ} (w : EuclideanSpace ℝ (Fin d ⊕ Fin d)) : ‖dlnU w‖ ≤ ‖w‖ := by
  have hsq : ‖dlnU w‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    calc ‖dlnU w‖ ^ 2 ≤ ‖dlnU w‖ ^ 2 + ‖dlnV w‖ ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
      _ = ‖w‖ ^ 2 := by rw [← norm_sq_dlnPair, dlnPair_dlnU_dlnV]
  exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
    ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (norm_nonneg _)))

theorem norm_dlnV_le {d : ℕ} (w : EuclideanSpace ℝ (Fin d ⊕ Fin d)) : ‖dlnV w‖ ≤ ‖w‖ := by
  have hsq : ‖dlnV w‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    calc ‖dlnV w‖ ^ 2 ≤ ‖dlnU w‖ ^ 2 + ‖dlnV w‖ ^ 2 := le_add_of_nonneg_left (sq_nonneg _)
      _ = ‖w‖ ^ 2 := by rw [← norm_sq_dlnPair, dlnPair_dlnU_dlnV]
  exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
    ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (norm_nonneg _)))

theorem norm_dlnPair_le {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    ‖dlnPair u v‖ ≤ ‖u‖ + ‖v‖ := by
  have hsq : ‖dlnPair u v‖ ^ 2 ≤ (‖u‖ + ‖v‖) ^ 2 := by
    rw [norm_sq_dlnPair]; nlinarith [norm_nonneg u, norm_nonneg v]
  exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
    ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (add_nonneg (norm_nonneg u) (norm_nonneg v))))

end HadamardAndPair

/-! ### 2. Overparametrised Linear Regression (Section 3) -/

section LinearRegression

/-- The set of dataset interpolators $\mathcal{S} = \{\theta \in \mathbb{R}^d :
\langle x_i, \theta \rangle = y_i \ \forall i \in [n]\}$. -/
def interpolatorSet {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {θ | ∀ i, ⟪X i, θ⟫_ℝ = y i}

theorem interpolatorSet_def {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) :
    interpolatorSet X y = {θ | ∀ i, ⟪X i, θ⟫_ℝ = y i} := by rfl

@[simp, grind =]
theorem mem_interpolatorSet_iff {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    θ ∈ interpolatorSet X y ↔ ∀ i, ⟪X i, θ⟫_ℝ = y i := by rfl

/-- Feature span $\mathrm{span}(x_1, \dots, x_n) \subseteq \mathbb{R}^d$. -/
def featureSpan {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
  Submodule.span ℝ (Set.range X)

theorem featureSpan_def {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    featureSpan X = Submodule.span ℝ (Set.range X) := by rfl

theorem row_mem_featureSpan {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    X i ∈ featureSpan X := Submodule.subset_span ⟨i, rfl⟩

theorem mem_orthogonal_featureSpan_iff {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) :
    v ∈ (featureSpan X)ᗮ ↔ ∀ i, ⟪X i, v⟫_ℝ = 0 := by
  rw [featureSpan_def, Submodule.mem_orthogonal]
  refine ⟨fun hv i ↦ hv (X i) (Submodule.subset_span ⟨i, rfl⟩), fun hv u hu ↦ ?_⟩
  induction hu using Submodule.span_induction with
  | mem x hx => rcases hx with ⟨i, rfl⟩; exact hv i
  | zero => simp
  | add _ _ _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
  | smul c _ _ ha => rw [real_inner_smul_left, ha, mul_zero]

theorem sub_mem_orthogonal_featureSpan_of_mem_interpolatorSet {n d : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ}
    {θ₁ θ₂ : EuclideanSpace ℝ (Fin d)}
    (h₁ : θ₁ ∈ interpolatorSet X y) (h₂ : θ₂ ∈ interpolatorSet X y) :
    θ₁ - θ₂ ∈ (featureSpan X)ᗮ := by
  rw [mem_orthogonal_featureSpan_iff]
  intro i; rw [inner_sub_right, h₁ i, h₂ i, sub_self]

theorem interpolatorSet_eq_vadd {n d : ℕ} {X : Fin n → EuclideanSpace ℝ (Fin d)}
    {y : Fin n → ℝ} {θStar : EuclideanSpace ℝ (Fin d)} (hStar : θStar ∈ interpolatorSet X y) :
    interpolatorSet X y =
      θStar +ᵥ ((featureSpan X)ᗮ : Set (EuclideanSpace ℝ (Fin d))) := by
  ext θ
  simp only [mem_interpolatorSet_iff, Set.mem_vadd_set, SetLike.mem_coe,
    mem_orthogonal_featureSpan_iff, vadd_eq_add]
  refine ⟨fun hθ ↦ ⟨θ - θStar, fun i ↦ by rw [inner_sub_right, hθ i, hStar i, sub_self],
    add_sub_cancel θStar θ⟩, fun ⟨v, hv, h⟩ i ↦ ?_⟩
  rw [← h, inner_add_right, hStar i, hv i, add_zero]

/-- Empirical least-squares loss
$\mathcal{L}(\theta) = \frac{1}{2n} \sum_{i=1}^n (y_i - \langle x_i, \theta \rangle)^2$. -/
noncomputable def leastSquaresLoss {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (y : Fin n → ℝ) (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / (2 * (n : ℝ))) * ∑ i, (y i - ⟪X i, θ⟫_ℝ) ^ 2

theorem leastSquaresLoss_def {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    leastSquaresLoss X y θ = (1 / (2 * (n : ℝ))) * ∑ i, (y i - ⟪X i, θ⟫_ℝ) ^ 2 := by rfl

theorem leastSquaresLoss_nonneg {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) : 0 ≤ leastSquaresLoss X y θ :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Euclidean gradient of the least-squares loss:
$\nabla \mathcal{L}(\theta) = \frac{1}{n} \sum_{i=1}^n (\langle x_i, \theta \rangle - y_i) x_i$.
-/
noncomputable def gradLeastSquaresLoss {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (y : Fin n → ℝ) (θ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (1 / (n : ℝ)) • ∑ i, (⟪X i, θ⟫_ℝ - y i) • X i

theorem gradLeastSquaresLoss_def {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    gradLeastSquaresLoss X y θ = (1 / (n : ℝ)) • ∑ i, (⟪X i, θ⟫_ℝ - y i) • X i := by rfl

@[simp, grind =]
theorem gradLeastSquaresLoss_ofLp {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (y : Fin n → ℝ) (θ : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    (gradLeastSquaresLoss X y θ).ofLp j =
      (1 / (n : ℝ)) * ∑ i, (⟪X i, θ⟫_ℝ - y i) * (X i).ofLp j := by
  simp [gradLeastSquaresLoss_def, Finset.sum_apply]

/-- Mini-batch least-squares loss
$\mathcal{L}_B(\theta) = \frac{1}{2|B|} \sum_{i \in B} (y_i - \langle x_i, \theta \rangle)^2$. -/
noncomputable def batchLoss {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (B : Finset (Fin n)) (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / (2 * (B.card : ℝ))) * ∑ i ∈ B, (y i - ⟪X i, θ⟫_ℝ) ^ 2

theorem batchLoss_def {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (B : Finset (Fin n)) (θ : EuclideanSpace ℝ (Fin d)) :
    batchLoss X y B θ = (1 / (2 * (B.card : ℝ))) * ∑ i ∈ B, (y i - ⟪X i, θ⟫_ℝ) ^ 2 := by rfl

theorem batchLoss_nonneg {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (B : Finset (Fin n)) (θ : EuclideanSpace ℝ (Fin d)) : 0 ≤ batchLoss X y B θ :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

@[simp]
theorem batchLoss_univ {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    batchLoss X y Finset.univ θ = leastSquaresLoss X y θ := by
  simp [batchLoss_def, leastSquaresLoss_def]

/-- Euclidean gradient of the mini-batch least-squares loss:
$\nabla \mathcal{L}_B(\theta) = \frac{1}{|B|} \sum_{i \in B}
(\langle x_i, \theta \rangle - y_i) x_i$. -/
noncomputable def gradBatchLoss {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (B : Finset (Fin n)) (θ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (1 / (B.card : ℝ)) • ∑ i ∈ B, (⟪X i, θ⟫_ℝ - y i) • X i

theorem gradBatchLoss_def {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (B : Finset (Fin n)) (θ : EuclideanSpace ℝ (Fin d)) :
    gradBatchLoss X y B θ = (1 / (B.card : ℝ)) • ∑ i ∈ B, (⟪X i, θ⟫_ℝ - y i) • X i := by rfl

@[simp, grind =]
theorem gradBatchLoss_ofLp {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (B : Finset (Fin n)) (θ : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    (gradBatchLoss X y B θ).ofLp j =
      (1 / (B.card : ℝ)) * ∑ i ∈ B, (⟪X i, θ⟫_ℝ - y i) * (X i).ofLp j := by
  simp [gradBatchLoss_def, Finset.sum_apply]

@[simp]
theorem gradBatchLoss_univ {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    gradBatchLoss X y Finset.univ θ = gradLeastSquaresLoss X y θ := by
  simp [gradBatchLoss_def, gradLeastSquaresLoss_def]

theorem gradBatchLoss_mem_featureSpan {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (y : Fin n → ℝ) (B : Finset (Fin n)) (θ : EuclideanSpace ℝ (Fin d)) :
    gradBatchLoss X y B θ ∈ featureSpan X :=
  Submodule.smul_mem _ _ <| Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ _ (row_mem_featureSpan X i)

theorem gradLeastSquaresLoss_mem_featureSpan {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (y : Fin n → ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    gradLeastSquaresLoss X y θ ∈ featureSpan X := by
  rw [← gradBatchLoss_univ]; exact gradBatchLoss_mem_featureSpan X y Finset.univ θ

private lemma hasFDerivAt_sq_sub_inner {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (r : ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun z ↦ (r - ⟪x, z⟫_ℝ) ^ 2)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) ((2 * (⟪x, θ⟫_ℝ - r)) • x)) θ := by
  have hlin : HasFDerivAt (fun z ↦ r - ⟪x, z⟫_ℝ) (-(innerSL ℝ x)) θ := by
    simpa [innerSL_apply_apply] using (hasFDerivAt_const r θ).fun_sub (innerSL ℝ x).hasFDerivAt
  refine (hlin.pow 2).congr_fderiv ?_
  ext h
  simp only [smul_apply, neg_apply, innerSL_apply_apply, InnerProductSpace.toDual_apply_apply,
    real_inner_smul_left, smul_eq_mul]
  ring

theorem hasGradientAt_batchLoss {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (B : Finset (Fin n)) (θ : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (batchLoss X y B) (gradBatchLoss X y B θ) θ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hsum : HasFDerivAt (fun z ↦ ∑ i ∈ B, (y i - ⟪X i, z⟫_ℝ) ^ 2)
      (∑ i ∈ B, InnerProductSpace.toDual ℝ _ ((2 * (⟪X i, θ⟫_ℝ - y i)) • X i)) θ := by
    simpa only [Finset.sum_apply] using
      HasFDerivAt.fun_sum fun i _ ↦ hasFDerivAt_sq_sub_inner (X i) (y i) θ
  refine (hsum.const_smul (1 / (2 * (B.card : ℝ)))).congr_fderiv ?_
  rw [gradBatchLoss_def, ← map_sum (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))),
    ← map_smul (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))),
    Finset.smul_sum, Finset.smul_sum]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [smul_smul, smul_smul]; congr 1; ring

theorem gradient_batchLoss {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (B : Finset (Fin n)) (θ : EuclideanSpace ℝ (Fin d)) :
    gradient (batchLoss X y B) θ = gradBatchLoss X y B θ :=
  (hasGradientAt_batchLoss X y B θ).gradient

theorem hasGradientAt_leastSquaresLoss {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (y : Fin n → ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (leastSquaresLoss X y) (gradLeastSquaresLoss X y θ) θ := by
  have hb := hasGradientAt_batchLoss X y Finset.univ θ
  rwa [show batchLoss X y Finset.univ = leastSquaresLoss X y from
    funext fun z ↦ batchLoss_univ X y z, gradBatchLoss_univ] at hb

theorem gradient_leastSquaresLoss {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (y : Fin n → ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    gradient (leastSquaresLoss X y) θ = gradLeastSquaresLoss X y θ :=
  (hasGradientAt_leastSquaresLoss X y θ).gradient

private lemma contDiff_leastSquaresLoss {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (y : Fin n → ℝ) : ContDiff ℝ ω (leastSquaresLoss X y) := by
  rw [show leastSquaresLoss X y =
      fun θ ↦ (1 / (2 * (n : ℝ))) * ∑ i, (y i - ⟪X i, θ⟫_ℝ) ^ 2 from
    funext fun θ ↦ leastSquaresLoss_def X y θ]
  exact contDiff_const.mul <| ContDiff.sum fun i _ ↦
    (contDiff_const.sub (innerSL ℝ (X i)).contDiff).pow 2

theorem analyticOnNhd_leastSquaresLoss {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (y : Fin n → ℝ) : AnalyticOnNhd ℝ (leastSquaresLoss X y) Set.univ :=
  (contDiff_leastSquaresLoss X y).analyticOnNhd

theorem inner_gradBatchLoss_sub_of_mem_interpolatorSet {n d : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ} (B : Finset (Fin n))
    {θStar : EuclideanSpace ℝ (Fin d)} (hStar : θStar ∈ interpolatorSet X y)
    (θ : EuclideanSpace ℝ (Fin d)) :
    ⟪gradBatchLoss X y B θ, θ - θStar⟫_ℝ = 2 * batchLoss X y B θ := by
  rw [gradBatchLoss_def, batchLoss_def, real_inner_smul_left, sum_inner]
  have hcongr : ∑ i ∈ B, ⟪(⟪X i, θ⟫_ℝ - y i) • X i, θ - θStar⟫_ℝ =
      ∑ i ∈ B, (y i - ⟪X i, θ⟫_ℝ) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_smul_left, inner_sub_right, hStar i]; ring
  rw [hcongr]; ring

theorem inner_gradLeastSquaresLoss_sub_of_mem_interpolatorSet {n d : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ}
    {θStar : EuclideanSpace ℝ (Fin d)} (hStar : θStar ∈ interpolatorSet X y)
    (θ : EuclideanSpace ℝ (Fin d)) :
    ⟪gradLeastSquaresLoss X y θ, θ - θStar⟫_ℝ = 2 * leastSquaresLoss X y θ := by
  simpa using inner_gradBatchLoss_sub_of_mem_interpolatorSet Finset.univ hStar θ

theorem batchLoss_eq_zero_iff {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    {B : Finset (Fin n)} (hB : B.Nonempty) (θ : EuclideanSpace ℝ (Fin d)) :
    batchLoss X y B θ = 0 ↔ ∀ i ∈ B, ⟪X i, θ⟫_ℝ = y i := by
  have hcard : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hB.card_pos
  have hcoeff : (1 / (2 * (B.card : ℝ))) ≠ 0 := by positivity
  rw [batchLoss_def, mul_eq_zero, or_iff_right hcoeff,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp only [sq_eq_zero_iff, sub_eq_zero]
  exact forall₂_congr fun _ _ ↦ eq_comm

theorem leastSquaresLoss_eq_zero_iff_mem_interpolatorSet {n d : ℕ} (hn : 0 < n)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    leastSquaresLoss X y θ = 0 ↔ θ ∈ interpolatorSet X y := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  simpa using batchLoss_eq_zero_iff X y hne θ

theorem gradBatchLoss_eq_zero_iff {n d : ℕ} {X : Fin n → EuclideanSpace ℝ (Fin d)}
    {y : Fin n → ℝ} {B : Finset (Fin n)} (hB : B.Nonempty)
    {θStar : EuclideanSpace ℝ (Fin d)} (hStar : θStar ∈ interpolatorSet X y)
    (θ : EuclideanSpace ℝ (Fin d)) :
    gradBatchLoss X y B θ = 0 ↔ ∀ i ∈ B, ⟪X i, θ⟫_ℝ = y i := by
  refine ⟨fun hgrad ↦ ?_, fun hθ ↦ ?_⟩
  · have hinner := inner_gradBatchLoss_sub_of_mem_interpolatorSet B hStar θ
    rw [hgrad, inner_zero_left] at hinner
    exact (batchLoss_eq_zero_iff X y hB θ).mp (by linarith)
  · rw [gradBatchLoss_def, Finset.sum_eq_zero (fun i hi ↦ by rw [hθ i hi, sub_self, zero_smul]),
      smul_zero]

theorem gradLeastSquaresLoss_eq_zero_iff_mem_interpolatorSet {n d : ℕ} (hn : 0 < n)
    {X : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ}
    {θStar : EuclideanSpace ℝ (Fin d)} (hStar : θStar ∈ interpolatorSet X y)
    (θ : EuclideanSpace ℝ (Fin d)) :
    gradLeastSquaresLoss X y θ = 0 ↔ θ ∈ interpolatorSet X y := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  simpa using gradBatchLoss_eq_zero_iff hne hStar θ

end LinearRegression

/-! ### 3. 2-Layer Diagonal Linear Network and Appendix B Reparametrisation -/

section DLNSetup

/-- 2-layer diagonal linear network predictor $\theta = u \odot v \in \mathbb{R}^d$. -/
def predictor {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  hadamardMul u v

theorem predictor_def {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    predictor u v = hadamardMul u v := by rfl

@[simp, grind =]
theorem predictor_ofLp {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (predictor u v).ofLp i = u.ofLp i * v.ofLp i := by rfl

/-- 2-layer diagonal linear network loss $F(w) = \mathcal{L}(u \odot v)$ over
$w = (u, v) \in \mathbb{R}^{d \oplus d}$. -/
noncomputable def dlnLoss {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (w : EuclideanSpace ℝ (Fin d ⊕ Fin d)) : ℝ :=
  leastSquaresLoss X y (predictor (dlnU w) (dlnV w))

theorem dlnLoss_def {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (w : EuclideanSpace ℝ (Fin d ⊕ Fin d)) :
    dlnLoss X y w = leastSquaresLoss X y (predictor (dlnU w) (dlnV w)) := by rfl

@[simp, grind =]
theorem dlnLoss_dlnPair {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (u v : EuclideanSpace ℝ (Fin d)) :
    dlnLoss X y (dlnPair u v) = leastSquaresLoss X y (predictor u v) := by simp [dlnLoss_def]

theorem dlnLoss_nonneg {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (w : EuclideanSpace ℝ (Fin d ⊕ Fin d)) : 0 ≤ dlnLoss X y w :=
  leastSquaresLoss_nonneg X y _

private noncomputable def dlnUCLM (d : ℕ) :
    EuclideanSpace ℝ (Fin d ⊕ Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))).comp
    (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := Fin d) (κ := Fin d)).toContinuousLinearMap

private noncomputable def dlnVCLM (d : ℕ) :
    EuclideanSpace ℝ (Fin d ⊕ Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))).comp
    (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := Fin d) (κ := Fin d)).toContinuousLinearMap

private lemma hasGradientAt_comp_predictor_pair {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {g : EuclideanSpace ℝ (Fin d)}
    (w : EuclideanSpace ℝ (Fin d ⊕ Fin d))
    (hf : HasGradientAt f g (predictor (dlnU w) (dlnV w))) :
    HasGradientAt (fun z ↦ f (predictor (dlnU z) (dlnV z)))
      (dlnPair (hadamardMul g (dlnV w)) (hadamardMul g (dlnU w))) w := by
  let D : EuclideanSpace ℝ (Fin d ⊕ Fin d) →L[ℝ] (Fin d → ℝ) :=
    ContinuousLinearMap.pi fun i ↦
      ((dlnV w).ofLp i) • ((EuclideanSpace.proj i).comp (dlnUCLM d)) +
        ((dlnU w).ofLp i) • ((EuclideanSpace.proj i).comp (dlnVCLM d))
  have hcoord : ∀ i : Fin d, HasFDerivAt (fun z ↦ (dlnU z).ofLp i * (dlnV z).ofLp i)
      (((dlnV w).ofLp i) • ((EuclideanSpace.proj i).comp (dlnUCLM d)) +
        ((dlnU w).ofLp i) • ((EuclideanSpace.proj i).comp (dlnVCLM d))) w := fun i ↦ by
    have hu : HasFDerivAt (fun z ↦ (dlnU z).ofLp i) ((EuclideanSpace.proj i).comp (dlnUCLM d)) w :=
      ((EuclideanSpace.proj i).comp (dlnUCLM d)).hasFDerivAt
    have hv : HasFDerivAt (fun z ↦ (dlnV z).ofLp i) ((EuclideanSpace.proj i).comp (dlnVCLM d)) w :=
      ((EuclideanSpace.proj i).comp (dlnVCLM d)).hasFDerivAt
    refine (hu.mul hv).congr_fderiv ?_
    ext h; simp [dlnUCLM, dlnVCLM, dlnU_def, dlnV_def]; ring
  have hp : HasFDerivAt (fun z ↦ predictor (dlnU z) (dlnV z))
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.toContinuousLinearMap.comp D)
      w :=
    (PiLp.hasFDerivAt_toLp (𝕜 := ℝ) 2 _).comp w (hasFDerivAt_pi.mpr hcoord)
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hf.hasFDerivAt.comp w hp).congr_fderiv ?_
  ext h
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    PiLp.continuousLinearEquiv_symm_apply, InnerProductSpace.toDual_apply_apply]
  rw [← dlnPair_dlnU_dlnV h, inner_dlnPair, dlnPair_dlnU_dlnV]
  simp only [PiLp.inner_apply, Real.inner_apply, hadamardMul_ofLp, D,
    ContinuousLinearMap.pi_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    smul_eq_mul, EuclideanSpace.coe_proj, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change g.ofLp i * ((dlnV w).ofLp i * (dlnU h).ofLp i + (dlnU w).ofLp i * (dlnV h).ofLp i) =
    g.ofLp i * (dlnV w).ofLp i * (dlnU h).ofLp i + g.ofLp i * (dlnU w).ofLp i * (dlnV h).ofLp i
  ring

theorem hasGradientAt_dlnLoss {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (w : EuclideanSpace ℝ (Fin d ⊕ Fin d)) :
    HasGradientAt (dlnLoss X y)
      (dlnPair
        (hadamardMul (gradLeastSquaresLoss X y (predictor (dlnU w) (dlnV w))) (dlnV w))
        (hadamardMul (gradLeastSquaresLoss X y (predictor (dlnU w) (dlnV w))) (dlnU w))) w :=
  hasGradientAt_comp_predictor_pair w
    (hasGradientAt_leastSquaresLoss X y (predictor (dlnU w) (dlnV w)))

theorem gradient_dlnLoss {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (w : EuclideanSpace ℝ (Fin d ⊕ Fin d)) :
    gradient (dlnLoss X y) w =
      dlnPair
        (hadamardMul (gradLeastSquaresLoss X y (predictor (dlnU w) (dlnV w))) (dlnV w))
        (hadamardMul (gradLeastSquaresLoss X y (predictor (dlnU w) (dlnV w))) (dlnU w)) :=
  (hasGradientAt_dlnLoss X y w).gradient

theorem analyticOnNhd_dlnLoss {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) :
    AnalyticOnNhd ℝ (dlnLoss X y) Set.univ := by
  have hp_c : ContDiff ℝ ω (fun w : EuclideanSpace ℝ (Fin d ⊕ Fin d) ↦
      predictor (dlnU w) (dlnV w)) := by
    rw [contDiff_euclidean]
    intro i
    exact ((EuclideanSpace.proj i).comp (dlnUCLM d)).contDiff.mul
      ((EuclideanSpace.proj i).comp (dlnVCLM d)).contDiff
  exact ((contDiff_leastSquaresLoss X y).comp hp_c).analyticOnNhd

/-- Weight balancedness $\Delta = |u^2 - v^2| \in \mathbb{R}_{\ge 0}^d$. -/
def balancedness {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ |u.ofLp i ^ 2 - v.ofLp i ^ 2|

theorem balancedness_def {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    balancedness u v = WithLp.toLp 2 fun i ↦ |u.ofLp i ^ 2 - v.ofLp i ^ 2| := by rfl

@[simp, grind =]
theorem balancedness_ofLp {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (balancedness u v).ofLp i = |u.ofLp i ^ 2 - v.ofLp i ^ 2| := by rfl

theorem balancedness_nonneg {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    0 ≤ (balancedness u v).ofLp i := abs_nonneg _

/-- Initialisation scale $\alpha = \max(\|u_0\|_\infty, \|v_0\|_\infty)$. -/
def initScale {d : ℕ} (u₀ v₀ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  max ‖u₀.ofLp‖ ‖v₀.ofLp‖

theorem initScale_def {d : ℕ} (u₀ v₀ : EuclideanSpace ℝ (Fin d)) :
    initScale u₀ v₀ = max ‖u₀.ofLp‖ ‖v₀.ofLp‖ := by rfl

theorem initScale_nonneg {d : ℕ} (u₀ v₀ : EuclideanSpace ℝ (Fin d)) :
    0 ≤ initScale u₀ v₀ := le_max_of_le_left (norm_nonneg _)

theorem abs_u_le_initScale {d : ℕ} (u₀ v₀ : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    |u₀.ofLp i| ≤ initScale u₀ v₀ :=
  (abs_ofLp_le_infNorm u₀ i).trans (le_max_left _ _)

theorem abs_v_le_initScale {d : ℕ} (u₀ v₀ : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    |v₀.ofLp i| ≤ initScale u₀ v₀ :=
  (abs_ofLp_le_infNorm v₀ i).trans (le_max_right _ _)

/-- Positive reparametrised weight $w_+ = u + v$. -/
def wPlus {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) := u + v

theorem wPlus_def {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) : wPlus u v = u + v := by rfl

@[simp, grind =]
theorem wPlus_ofLp {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (wPlus u v).ofLp i = u.ofLp i + v.ofLp i := by rfl

/-- Negative reparametrised weight $w_- = u - v$. -/
def wMinus {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) := u - v

theorem wMinus_def {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) : wMinus u v = u - v := by rfl

@[simp, grind =]
theorem wMinus_ofLp {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (wMinus u v).ofLp i = u.ofLp i - v.ofLp i := by rfl

theorem predictor_ofLp_eq_wPlus_sq_sub_wMinus_sq {d : ℕ} (u v : EuclideanSpace ℝ (Fin d))
    (i : Fin d) :
    (predictor u v).ofLp i = ((wPlus u v).ofLp i ^ 2 - (wMinus u v).ofLp i ^ 2) / 4 := by
  simp only [predictor_ofLp, wPlus_ofLp, wMinus_ofLp]; ring

theorem balancedness_ofLp_eq_abs_wPlus_mul_wMinus {d : ℕ} (u v : EuclideanSpace ℝ (Fin d))
    (i : Fin d) :
    (balancedness u v).ofLp i = |(wPlus u v).ofLp i * (wMinus u v).ofLp i| := by
  simp only [balancedness_ofLp, wPlus_ofLp, wMinus_ofLp]; congr 1; ring

theorem u_ofLp_eq_half_wPlus_add_wMinus {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    u.ofLp i = ((wPlus u v).ofLp i + (wMinus u v).ofLp i) / 2 := by
  simp only [wPlus_ofLp, wMinus_ofLp]; ring

theorem v_ofLp_eq_half_wPlus_sub_wMinus {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    v.ofLp i = ((wPlus u v).ofLp i - (wMinus u v).ofLp i) / 2 := by
  simp only [wPlus_ofLp, wMinus_ofLp]; ring

theorem abs_wPlus_ofLp_le_two_mul_initScale {d : ℕ} (u₀ v₀ : EuclideanSpace ℝ (Fin d))
    (i : Fin d) : |(wPlus u₀ v₀).ofLp i| ≤ 2 * initScale u₀ v₀ := by
  rw [wPlus_ofLp]
  calc |u₀.ofLp i + v₀.ofLp i| ≤ |u₀.ofLp i| + |v₀.ofLp i| := abs_add_le _ _
    _ ≤ initScale u₀ v₀ + initScale u₀ v₀ :=
        add_le_add (abs_u_le_initScale u₀ v₀ i) (abs_v_le_initScale u₀ v₀ i)
    _ = 2 * initScale u₀ v₀ := by ring

theorem abs_wMinus_ofLp_le_two_mul_initScale {d : ℕ} (u₀ v₀ : EuclideanSpace ℝ (Fin d))
    (i : Fin d) : |(wMinus u₀ v₀).ofLp i| ≤ 2 * initScale u₀ v₀ := by
  rw [wMinus_ofLp]
  calc |u₀.ofLp i - v₀.ofLp i| ≤ |u₀.ofLp i| + |v₀.ofLp i| := abs_sub _ _
    _ ≤ initScale u₀ v₀ + initScale u₀ v₀ :=
        add_le_add (abs_u_le_initScale u₀ v₀ i) (abs_v_le_initScale u₀ v₀ i)
    _ = 2 * initScale u₀ v₀ := by ring

private lemma differentiable_of_contDiff_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ContDiff ℝ 2 f) : Differentiable ℝ f ∧ Differentiable ℝ (deriv f) := by
  have h2 : ContDiff ℝ ((1 : ℕ∞ω) + 1) f := hf
  have hsucc := (contDiff_succ_iff_deriv (n := (1 : ℕ∞ω))).mp h2
  exact ⟨hsucc.1, (contDiff_one_iff_deriv.mp hsucc.2.2).1⟩

private lemma deriv_ofLp_eq {d : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin d)}
    (hf : Differentiable ℝ f) (i : Fin d) (t : ℝ) :
    deriv (fun s ↦ (f s).ofLp i) t = (deriv f t).ofLp i :=
  (((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t (hf t).hasDerivAt) :
    HasDerivAt (fun s ↦ (f s).ofLp i) ((deriv f t).ofLp i) t).deriv

private lemma deriv_deriv_ofLp_eq {d : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin d)}
    (hf : ContDiff ℝ 2 f) (i : Fin d) (t : ℝ) :
    deriv (deriv (fun s ↦ (f s).ofLp i)) t = (deriv (deriv f) t).ofLp i := by
  rcases differentiable_of_contDiff_two hf with ⟨hf1, hf2⟩
  rw [show deriv (fun s ↦ (f s).ofLp i) = fun s ↦ (deriv f s).ofLp i from
    funext fun s ↦ deriv_ofLp_eq hf1 i s]
  exact deriv_ofLp_eq hf2 i t

private lemma deriv_dlnPair_eq {d : ℕ} {u v : ℝ → EuclideanSpace ℝ (Fin d)}
    (hu : Differentiable ℝ u) (hv : Differentiable ℝ v) (t : ℝ) :
    deriv (fun s ↦ dlnPair (u s) (v s)) t = dlnPair (deriv u t) (deriv v t) := by
  let S :=
    (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := Fin d) (κ := Fin d)).symm.toContinuousLinearMap
  exact (S.hasFDerivAt.comp_hasDerivAt t ((hu t).hasDerivAt.prodMk (hv t).hasDerivAt)).deriv

private lemma deriv_deriv_dlnPair_eq {d : ℕ} {u v : ℝ → EuclideanSpace ℝ (Fin d)}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (t : ℝ) :
    deriv (deriv (fun s ↦ dlnPair (u s) (v s))) t =
      dlnPair (deriv (deriv u) t) (deriv (deriv v) t) := by
  rcases differentiable_of_contDiff_two hu with ⟨hu1, hu2⟩
  rcases differentiable_of_contDiff_two hv with ⟨hv1, hv2⟩
  rw [show deriv (fun s ↦ dlnPair (u s) (v s)) = fun s ↦ dlnPair (deriv u s) (deriv v s) from
    funext fun s ↦ deriv_dlnPair_eq hu1 hv1 s]
  exact deriv_dlnPair_eq hu2 hv2 t

/-- Momentum gradient flow over the 2-layer diagonal linear network with zero initial velocity
$\dot{u}_0 = \dot{v}_0 = 0$: `Optimization.IsHeavyBallFlow (gradient (dlnLoss X y)) lam` along
$w_t = (u_t, v_t)$. -/
def IsDLNMGFSolution {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (lam : ℝ) (u v : ℝ → EuclideanSpace ℝ (Fin d)) : Prop :=
  Optimization.IsHeavyBallFlow (gradient (dlnLoss X y)) lam (fun t ↦ dlnPair (u t) (v t)) ∧
    deriv u 0 = 0 ∧ deriv v 0 = 0

theorem isDLNMGFSolution_def {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (lam : ℝ) (u v : ℝ → EuclideanSpace ℝ (Fin d)) :
    IsDLNMGFSolution X y lam u v ↔
      Optimization.IsHeavyBallFlow (gradient (dlnLoss X y)) lam (fun t ↦ dlnPair (u t) (v t)) ∧
        deriv u 0 = 0 ∧ deriv v 0 = 0 := by rfl

theorem IsDLNMGFSolution.contDiff_u {n d : ℕ} {X : Fin n → EuclideanSpace ℝ (Fin d)}
    {y : Fin n → ℝ} {lam : ℝ} {u v : ℝ → EuclideanSpace ℝ (Fin d)}
    (h : IsDLNMGFSolution X y lam u v) : ContDiff ℝ 2 u := by
  have hw : ContDiff ℝ 2 (fun t ↦ dlnPair (u t) (v t)) :=
    (Optimization.isHeavyBallFlow_iff _ _ _).mp h.1 |>.1
  exact (show (fun t ↦ (dlnUCLM d) (dlnPair (u t) (v t))) = u from
    funext fun _ ↦ dlnU_dlnPair _ _) ▸ (dlnUCLM d).contDiff.comp hw

theorem IsDLNMGFSolution.contDiff_v {n d : ℕ} {X : Fin n → EuclideanSpace ℝ (Fin d)}
    {y : Fin n → ℝ} {lam : ℝ} {u v : ℝ → EuclideanSpace ℝ (Fin d)}
    (h : IsDLNMGFSolution X y lam u v) : ContDiff ℝ 2 v := by
  have hw : ContDiff ℝ 2 (fun t ↦ dlnPair (u t) (v t)) :=
    (Optimization.isHeavyBallFlow_iff _ _ _).mp h.1 |>.1
  exact (show (fun t ↦ (dlnVCLM d) (dlnPair (u t) (v t))) = v from
    funext fun _ ↦ dlnV_dlnPair _ _) ▸ (dlnVCLM d).contDiff.comp hw

theorem IsDLNMGFSolution.contDiff_wPlus {n d : ℕ} {X : Fin n → EuclideanSpace ℝ (Fin d)}
    {y : Fin n → ℝ} {lam : ℝ} {u v : ℝ → EuclideanSpace ℝ (Fin d)}
    (h : IsDLNMGFSolution X y lam u v) : ContDiff ℝ 2 (fun t ↦ wPlus (u t) (v t)) :=
  h.contDiff_u.add h.contDiff_v

theorem IsDLNMGFSolution.contDiff_wMinus {n d : ℕ} {X : Fin n → EuclideanSpace ℝ (Fin d)}
    {y : Fin n → ℝ} {lam : ℝ} {u v : ℝ → EuclideanSpace ℝ (Fin d)}
    (h : IsDLNMGFSolution X y lam u v) : ContDiff ℝ 2 (fun t ↦ wMinus (u t) (v t)) :=
  h.contDiff_u.sub h.contDiff_v

theorem IsDLNMGFSolution.deriv_wPlus_zero {n d : ℕ} {X : Fin n → EuclideanSpace ℝ (Fin d)}
    {y : Fin n → ℝ} {lam : ℝ} {u v : ℝ → EuclideanSpace ℝ (Fin d)}
    (h : IsDLNMGFSolution X y lam u v) : deriv (fun t ↦ wPlus (u t) (v t)) 0 = 0 := by
  rcases differentiable_of_contDiff_two h.contDiff_u with ⟨hu1, _⟩
  rcases differentiable_of_contDiff_two h.contDiff_v with ⟨hv1, _⟩
  have hd : deriv (fun t ↦ u t + v t) 0 = deriv u 0 + deriv v 0 :=
    ((hu1 0).hasDerivAt.add (hv1 0).hasDerivAt).deriv
  rw [show (fun t ↦ wPlus (u t) (v t)) = fun t ↦ u t + v t from rfl, hd, h.2.1, h.2.2, add_zero]

theorem IsDLNMGFSolution.deriv_wMinus_zero {n d : ℕ} {X : Fin n → EuclideanSpace ℝ (Fin d)}
    {y : Fin n → ℝ} {lam : ℝ} {u v : ℝ → EuclideanSpace ℝ (Fin d)}
    (h : IsDLNMGFSolution X y lam u v) : deriv (fun t ↦ wMinus (u t) (v t)) 0 = 0 := by
  rcases differentiable_of_contDiff_two h.contDiff_u with ⟨hu1, _⟩
  rcases differentiable_of_contDiff_two h.contDiff_v with ⟨hv1, _⟩
  have hd : deriv (fun t ↦ u t - v t) 0 = deriv u 0 - deriv v 0 :=
    ((hu1 0).hasDerivAt.sub (hv1 0).hasDerivAt).deriv
  rw [show (fun t ↦ wMinus (u t) (v t)) = fun t ↦ u t - v t from rfl, hd, h.2.1, h.2.2, sub_zero]

theorem isDLNMGFSolution_iff_coord {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (y : Fin n → ℝ) (lam : ℝ) (u v : ℝ → EuclideanSpace ℝ (Fin d)) :
    IsDLNMGFSolution X y lam u v ↔
      (∀ i, ContDiff ℝ 2 (fun t ↦ (u t).ofLp i)) ∧
      (∀ i, ContDiff ℝ 2 (fun t ↦ (v t).ofLp i)) ∧
      (∀ i, deriv (fun t ↦ (u t).ofLp i) 0 = 0) ∧
      (∀ i, deriv (fun t ↦ (v t).ofLp i) 0 = 0) ∧
      ∀ t ≥ 0, ∀ i,
        lam * deriv (deriv (fun s ↦ (u s).ofLp i)) t +
          deriv (fun s ↦ (u s).ofLp i) t +
          (gradLeastSquaresLoss X y (predictor (u t) (v t))).ofLp i * (v t).ofLp i = 0 ∧
        lam * deriv (deriv (fun s ↦ (v s).ofLp i)) t +
          deriv (fun s ↦ (v s).ofLp i) t +
          (gradLeastSquaresLoss X y (predictor (u t) (v t))).ofLp i * (u t).ofLp i = 0 := by
  constructor
  · intro h
    have hu := h.contDiff_u; have hv := h.contDiff_v
    rcases differentiable_of_contDiff_two hu with ⟨hu1, _⟩
    rcases differentiable_of_contDiff_two hv with ⟨hv1, _⟩
    have hode := ((Optimization.isHeavyBallFlow_iff _ _ _).mp h.1).2
    refine ⟨contDiff_euclidean.mp hu, contDiff_euclidean.mp hv,
      fun i ↦ by rw [deriv_ofLp_eq hu1 i 0, h.2.1]; simp,
      fun i ↦ by rw [deriv_ofLp_eq hv1 i 0, h.2.2]; simp, fun t ht i ↦ ?_⟩
    have h0 := hode t ht
    rw [deriv_dlnPair_eq hu1 hv1 t, deriv_deriv_dlnPair_eq hu hv t, gradient_dlnLoss,
      dlnU_dlnPair, dlnV_dlnPair, ← dlnPair_smul, ← dlnPair_add, ← dlnPair_add, ← dlnPair_zero,
      dlnPair_inj] at h0
    rw [deriv_ofLp_eq hu1 i t, deriv_deriv_ofLp_eq hu i t,
      deriv_ofLp_eq hv1 i t, deriv_deriv_ofLp_eq hv i t]
    exact ⟨by simpa using congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z.ofLp i) h0.1,
      by simpa using congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z.ofLp i) h0.2⟩
  · rintro ⟨huc, hvc, hdu0, hdv0, hode⟩
    have hu := contDiff_euclidean.mpr huc; have hv := contDiff_euclidean.mpr hvc
    rcases differentiable_of_contDiff_two hu with ⟨hu1, _⟩
    rcases differentiable_of_contDiff_two hv with ⟨hv1, _⟩
    let S := (EuclideanSpace.sumEquivProd
      (𝕜 := ℝ) (ι := Fin d) (κ := Fin d)).symm.toContinuousLinearMap
    refine ⟨(Optimization.isHeavyBallFlow_iff _ _ _).mpr ⟨S.contDiff.comp (hu.prodMk hv), ?_⟩,
      ?_, ?_⟩
    · intro t ht
      rw [deriv_dlnPair_eq hu1 hv1 t, deriv_deriv_dlnPair_eq hu hv t, gradient_dlnLoss,
        dlnU_dlnPair, dlnV_dlnPair, ← dlnPair_smul, ← dlnPair_add, ← dlnPair_add,
        ← dlnPair_zero, dlnPair_inj]
      constructor <;> ext i
      · have hi := (hode t ht i).1
        rw [deriv_ofLp_eq hu1 i t, deriv_deriv_ofLp_eq hu i t] at hi
        simpa using hi
      · have hi := (hode t ht i).2
        rw [deriv_ofLp_eq hv1 i t, deriv_deriv_ofLp_eq hv i t] at hi
        simpa using hi
    · ext i; simpa [← deriv_ofLp_eq hu1 i 0] using hdu0 i
    · ext i; simpa [← deriv_ofLp_eq hv1 i 0] using hdv0 i

theorem IsDLNMGFSolution.wPlus_ode {n d : ℕ} {X : Fin n → EuclideanSpace ℝ (Fin d)}
    {y : Fin n → ℝ} {lam : ℝ} {u v : ℝ → EuclideanSpace ℝ (Fin d)}
    (h : IsDLNMGFSolution X y lam u v) {t : ℝ} (ht : 0 ≤ t) :
    lam • deriv (deriv (fun s ↦ wPlus (u s) (v s))) t +
      deriv (fun s ↦ wPlus (u s) (v s)) t +
      hadamardMul (gradLeastSquaresLoss X y (predictor (u t) (v t))) (wPlus (u t) (v t)) = 0 := by
  have hu := h.contDiff_u; have hv := h.contDiff_v
  rcases differentiable_of_contDiff_two hu with ⟨hu1, hu2⟩
  rcases differentiable_of_contDiff_two hv with ⟨hv1, hv2⟩
  have hd1 : deriv (fun s ↦ wPlus (u s) (v s)) = fun s ↦ deriv u s + deriv v s :=
    funext fun s ↦ ((hu1 s).hasDerivAt.add (hv1 s).hasDerivAt).deriv
  have hd2 : deriv (deriv (fun s ↦ wPlus (u s) (v s))) t =
      deriv (deriv u) t + deriv (deriv v) t := by
    rw [hd1]; exact ((hu2 t).hasDerivAt.add (hv2 t).hasDerivAt).deriv
  have hode := ((Optimization.isHeavyBallFlow_iff _ _ _).mp h.1).2 t ht
  rw [deriv_dlnPair_eq hu1 hv1 t, deriv_deriv_dlnPair_eq hu hv t, gradient_dlnLoss,
    dlnU_dlnPair, dlnV_dlnPair, ← dlnPair_smul, ← dlnPair_add, ← dlnPair_add,
    ← dlnPair_zero, dlnPair_inj] at hode
  rw [hd2, hd1, wPlus_def, hadamardMul_add, smul_add]
  have hadd := congrArg₂ (· + ·) hode.1 hode.2
  rw [add_zero] at hadd; rw [← hadd]; module

theorem IsDLNMGFSolution.wMinus_ode {n d : ℕ} {X : Fin n → EuclideanSpace ℝ (Fin d)}
    {y : Fin n → ℝ} {lam : ℝ} {u v : ℝ → EuclideanSpace ℝ (Fin d)}
    (h : IsDLNMGFSolution X y lam u v) {t : ℝ} (ht : 0 ≤ t) :
    lam • deriv (deriv (fun s ↦ wMinus (u s) (v s))) t +
      deriv (fun s ↦ wMinus (u s) (v s)) t -
      hadamardMul (gradLeastSquaresLoss X y (predictor (u t) (v t))) (wMinus (u t) (v t)) = 0 := by
  have hu := h.contDiff_u; have hv := h.contDiff_v
  rcases differentiable_of_contDiff_two hu with ⟨hu1, hu2⟩
  rcases differentiable_of_contDiff_two hv with ⟨hv1, hv2⟩
  have hd1 : deriv (fun s ↦ wMinus (u s) (v s)) = fun s ↦ deriv u s - deriv v s :=
    funext fun s ↦ ((hu1 s).hasDerivAt.sub (hv1 s).hasDerivAt).deriv
  have hd2 : deriv (deriv (fun s ↦ wMinus (u s) (v s))) t =
      deriv (deriv u) t - deriv (deriv v) t := by
    rw [hd1]; exact ((hu2 t).hasDerivAt.sub (hv2 t).hasDerivAt).deriv
  have hode := ((Optimization.isHeavyBallFlow_iff _ _ _).mp h.1).2 t ht
  rw [deriv_dlnPair_eq hu1 hv1 t, deriv_deriv_dlnPair_eq hu hv t, gradient_dlnLoss,
    dlnU_dlnPair, dlnV_dlnPair, ← dlnPair_smul, ← dlnPair_add, ← dlnPair_add,
    ← dlnPair_zero, dlnPair_inj] at hode
  rw [hd2, hd1, wMinus_def, hadamardMul_sub, smul_sub]
  have hsub := congrArg₂ (· - ·) hode.1 hode.2
  rw [sub_zero] at hsub; rw [← hsub]; module

theorem IsDLNMGFSolution.wPlus_coord_ode {n d : ℕ} {X : Fin n → EuclideanSpace ℝ (Fin d)}
    {y : Fin n → ℝ} {lam : ℝ} {u v : ℝ → EuclideanSpace ℝ (Fin d)}
    (h : IsDLNMGFSolution X y lam u v) {t : ℝ} (ht : 0 ≤ t) (i : Fin d) :
    lam * deriv (deriv (fun s ↦ (wPlus (u s) (v s)).ofLp i)) t +
      deriv (fun s ↦ (wPlus (u s) (v s)).ofLp i) t +
      (gradLeastSquaresLoss X y (predictor (u t) (v t))).ofLp i *
        (wPlus (u t) (v t)).ofLp i = 0 := by
  have hw1 := (differentiable_of_contDiff_two h.contDiff_wPlus).1
  rw [deriv_ofLp_eq hw1 i t, deriv_deriv_ofLp_eq h.contDiff_wPlus i t]
  simpa using congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z.ofLp i) (h.wPlus_ode ht)

theorem IsDLNMGFSolution.wMinus_coord_ode {n d : ℕ} {X : Fin n → EuclideanSpace ℝ (Fin d)}
    {y : Fin n → ℝ} {lam : ℝ} {u v : ℝ → EuclideanSpace ℝ (Fin d)}
    (h : IsDLNMGFSolution X y lam u v) {t : ℝ} (ht : 0 ≤ t) (i : Fin d) :
    lam * deriv (deriv (fun s ↦ (wMinus (u s) (v s)).ofLp i)) t +
      deriv (fun s ↦ (wMinus (u s) (v s)).ofLp i) t -
      (gradLeastSquaresLoss X y (predictor (u t) (v t))).ofLp i *
        (wMinus (u t) (v t)).ofLp i = 0 := by
  have hw1 := (differentiable_of_contDiff_two h.contDiff_wMinus).1
  rw [deriv_ofLp_eq hw1 i t, deriv_deriv_ofLp_eq h.contDiff_wMinus i t]
  simpa using congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z.ofLp i) (h.wMinus_ode ht)

/-- Gradient flow ($\lambda = 0$) over the 2-layer diagonal linear network:
$\dot{w}_t + \nabla F(w_t) = 0$ for all $t \ge 0$ along a $C^1$ trajectory $w_t = (u_t, v_t)$. -/
def IsDLNGFSolution {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (u v : ℝ → EuclideanSpace ℝ (Fin d)) : Prop :=
  ContDiff ℝ 1 (fun t ↦ dlnPair (u t) (v t)) ∧
    ∀ t ≥ 0, deriv (fun s ↦ dlnPair (u s) (v s)) t +
      gradient (dlnLoss X y) (dlnPair (u t) (v t)) = 0

theorem isDLNGFSolution_def {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (u v : ℝ → EuclideanSpace ℝ (Fin d)) :
    IsDLNGFSolution X y u v ↔
      ContDiff ℝ 1 (fun t ↦ dlnPair (u t) (v t)) ∧
        ∀ t ≥ 0, deriv (fun s ↦ dlnPair (u s) (v s)) t +
          gradient (dlnLoss X y) (dlnPair (u t) (v t)) = 0 := by rfl

theorem IsDLNGFSolution.contDiff_u {n d : ℕ} {X : Fin n → EuclideanSpace ℝ (Fin d)}
    {y : Fin n → ℝ} {u v : ℝ → EuclideanSpace ℝ (Fin d)} (h : IsDLNGFSolution X y u v) :
    ContDiff ℝ 1 u :=
  (show (fun t ↦ (dlnUCLM d) (dlnPair (u t) (v t))) = u from funext fun _ ↦ dlnU_dlnPair _ _) ▸
    (dlnUCLM d).contDiff.comp h.1

theorem IsDLNGFSolution.contDiff_v {n d : ℕ} {X : Fin n → EuclideanSpace ℝ (Fin d)}
    {y : Fin n → ℝ} {u v : ℝ → EuclideanSpace ℝ (Fin d)} (h : IsDLNGFSolution X y u v) :
    ContDiff ℝ 1 v :=
  (show (fun t ↦ (dlnVCLM d) (dlnPair (u t) (v t))) = v from funext fun _ ↦ dlnV_dlnPair _ _) ▸
    (dlnVCLM d).contDiff.comp h.1

theorem IsDLNGFSolution.of_isDLNMGFSolution_zero {n d : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ}
    {u v : ℝ → EuclideanSpace ℝ (Fin d)} (h : IsDLNMGFSolution X y 0 u v) :
    IsDLNGFSolution X y u v := by
  rcases (Optimization.isHeavyBallFlow_iff _ _ _).mp h.1 with ⟨hsmooth, hode⟩
  exact ⟨hsmooth.of_le (by norm_num), fun t ht ↦ by simpa using hode t ht⟩

theorem isDLNGFSolution_iff_coord {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (y : Fin n → ℝ) (u v : ℝ → EuclideanSpace ℝ (Fin d)) :
    IsDLNGFSolution X y u v ↔
      (∀ i, ContDiff ℝ 1 (fun t ↦ (u t).ofLp i)) ∧
      (∀ i, ContDiff ℝ 1 (fun t ↦ (v t).ofLp i)) ∧
      ∀ t ≥ 0, ∀ i,
        deriv (fun s ↦ (u s).ofLp i) t +
          (gradLeastSquaresLoss X y (predictor (u t) (v t))).ofLp i * (v t).ofLp i = 0 ∧
        deriv (fun s ↦ (v s).ofLp i) t +
          (gradLeastSquaresLoss X y (predictor (u t) (v t))).ofLp i * (u t).ofLp i = 0 := by
  constructor
  · intro h
    have hu := h.contDiff_u; have hv := h.contDiff_v
    have hu1 : Differentiable ℝ u := hu.differentiable one_ne_zero
    have hv1 : Differentiable ℝ v := hv.differentiable one_ne_zero
    refine ⟨contDiff_euclidean.mp hu, contDiff_euclidean.mp hv, fun t ht i ↦ ?_⟩
    have h0 := h.2 t ht
    rw [deriv_dlnPair_eq hu1 hv1 t, gradient_dlnLoss, dlnU_dlnPair, dlnV_dlnPair,
      ← dlnPair_add, ← dlnPair_zero, dlnPair_inj] at h0
    rw [deriv_ofLp_eq hu1 i t, deriv_ofLp_eq hv1 i t]
    exact ⟨by simpa using congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z.ofLp i) h0.1,
      by simpa using congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z.ofLp i) h0.2⟩
  · rintro ⟨huc, hvc, hode⟩
    have hu := contDiff_euclidean.mpr huc; have hv := contDiff_euclidean.mpr hvc
    have hu1 : Differentiable ℝ u := hu.differentiable one_ne_zero
    have hv1 : Differentiable ℝ v := hv.differentiable one_ne_zero
    let S := (EuclideanSpace.sumEquivProd
      (𝕜 := ℝ) (ι := Fin d) (κ := Fin d)).symm.toContinuousLinearMap
    refine ⟨S.contDiff.comp (hu.prodMk hv), fun t ht ↦ ?_⟩
    rw [deriv_dlnPair_eq hu1 hv1 t, gradient_dlnLoss, dlnU_dlnPair, dlnV_dlnPair,
      ← dlnPair_add, ← dlnPair_zero, dlnPair_inj]
    constructor <;> ext i
    · have hi := (hode t ht i).1; rw [deriv_ofLp_eq hu1 i t] at hi; simpa using hi
    · have hi := (hode t ht i).2; rw [deriv_ofLp_eq hv1 i t] at hi; simpa using hi

/-- Stochastic momentum gradient descent (SMGD) over the 2-layer diagonal linear network:
$u_{k+1} = u_k - \gamma \nabla \mathcal{L}_{B_k}(\theta_k) \odot v_k + \beta (u_k - u_{k-1})$
and $v_{k+1} = v_k - \gamma \nabla \mathcal{L}_{B_k}(\theta_k) \odot u_k + \beta (v_k - v_{k-1})$
for $k \ge 1$, initialised at $u_1 = u_0$, $v_1 = v_0$. -/
def IsSMGDTrajectory {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (B : ℕ → Finset (Fin n)) (γ β : ℝ) (u v : ℕ → EuclideanSpace ℝ (Fin d)) : Prop :=
  u 1 = u 0 ∧ v 1 = v 0 ∧
    ∀ k ≥ 1,
      u (k + 1) =
        u k - γ • hadamardMul (gradBatchLoss X y (B k) (predictor (u k) (v k))) (v k) +
          β • (u k - u (k - 1)) ∧
      v (k + 1) =
        v k - γ • hadamardMul (gradBatchLoss X y (B k) (predictor (u k) (v k))) (u k) +
          β • (v k - v (k - 1))

theorem isSMGDTrajectory_def {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (B : ℕ → Finset (Fin n)) (γ β : ℝ) (u v : ℕ → EuclideanSpace ℝ (Fin d)) :
    IsSMGDTrajectory X y B γ β u v ↔
      u 1 = u 0 ∧ v 1 = v 0 ∧
        ∀ k ≥ 1,
          u (k + 1) =
            u k - γ • hadamardMul (gradBatchLoss X y (B k) (predictor (u k) (v k))) (v k) +
              β • (u k - u (k - 1)) ∧
          v (k + 1) =
            v k - γ • hadamardMul (gradBatchLoss X y (B k) (predictor (u k) (v k))) (u k) +
              β • (v k - v (k - 1)) := by rfl

theorem IsSMGDTrajectory.wPlus_one {n d : ℕ} {X : Fin n → EuclideanSpace ℝ (Fin d)}
    {y : Fin n → ℝ} {B : ℕ → Finset (Fin n)} {γ β : ℝ}
    {u v : ℕ → EuclideanSpace ℝ (Fin d)} (h : IsSMGDTrajectory X y B γ β u v) :
    wPlus (u 1) (v 1) = wPlus (u 0) (v 0) := by rw [wPlus_def, wPlus_def, h.1, h.2.1]

theorem IsSMGDTrajectory.wMinus_one {n d : ℕ} {X : Fin n → EuclideanSpace ℝ (Fin d)}
    {y : Fin n → ℝ} {B : ℕ → Finset (Fin n)} {γ β : ℝ}
    {u v : ℕ → EuclideanSpace ℝ (Fin d)} (h : IsSMGDTrajectory X y B γ β u v) :
    wMinus (u 1) (v 1) = wMinus (u 0) (v 0) := by rw [wMinus_def, wMinus_def, h.1, h.2.1]

theorem IsSMGDTrajectory.wPlus_rec {n d : ℕ} {X : Fin n → EuclideanSpace ℝ (Fin d)}
    {y : Fin n → ℝ} {B : ℕ → Finset (Fin n)} {γ β : ℝ}
    {u v : ℕ → EuclideanSpace ℝ (Fin d)} (h : IsSMGDTrajectory X y B γ β u v)
    {k : ℕ} (hk : k ≥ 1) :
    wPlus (u (k + 1)) (v (k + 1)) =
      wPlus (u k) (v k) -
        γ • hadamardMul (gradBatchLoss X y (B k) (predictor (u k) (v k))) (wPlus (u k) (v k)) +
        β • (wPlus (u k) (v k) - wPlus (u (k - 1)) (v (k - 1))) := by
  rcases h.2.2 k hk with ⟨hu, hv⟩
  rw [wPlus_def, hu, hv, wPlus_def, wPlus_def, hadamardMul_add]; module

theorem IsSMGDTrajectory.wMinus_rec {n d : ℕ} {X : Fin n → EuclideanSpace ℝ (Fin d)}
    {y : Fin n → ℝ} {B : ℕ → Finset (Fin n)} {γ β : ℝ}
    {u v : ℕ → EuclideanSpace ℝ (Fin d)} (h : IsSMGDTrajectory X y B γ β u v)
    {k : ℕ} (hk : k ≥ 1) :
    wMinus (u (k + 1)) (v (k + 1)) =
      wMinus (u k) (v k) +
        γ • hadamardMul (gradBatchLoss X y (B k) (predictor (u k) (v k))) (wMinus (u k) (v k)) +
        β • (wMinus (u k) (v k) - wMinus (u (k - 1)) (v (k - 1))) := by
  rcases h.2.2 k hk with ⟨hu, hv⟩
  rw [wMinus_def, hu, hv, wMinus_def, wMinus_def, hadamardMul_sub]; module

theorem IsSMGDTrajectory.wPlus_coord_rec {n d : ℕ} {X : Fin n → EuclideanSpace ℝ (Fin d)}
    {y : Fin n → ℝ} {B : ℕ → Finset (Fin n)} {γ β : ℝ}
    {u v : ℕ → EuclideanSpace ℝ (Fin d)} (h : IsSMGDTrajectory X y B γ β u v)
    {k : ℕ} (hk : k ≥ 1) (i : Fin d) :
    (wPlus (u (k + 1)) (v (k + 1))).ofLp i =
      (wPlus (u k) (v k)).ofLp i -
        γ * ((gradBatchLoss X y (B k) (predictor (u k) (v k))).ofLp i *
          (wPlus (u k) (v k)).ofLp i) +
        β * ((wPlus (u k) (v k)).ofLp i - (wPlus (u (k - 1)) (v (k - 1))).ofLp i) := by
  simpa using congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z.ofLp i) (h.wPlus_rec hk)

theorem IsSMGDTrajectory.wMinus_coord_rec {n d : ℕ} {X : Fin n → EuclideanSpace ℝ (Fin d)}
    {y : Fin n → ℝ} {B : ℕ → Finset (Fin n)} {γ β : ℝ}
    {u v : ℕ → EuclideanSpace ℝ (Fin d)} (h : IsSMGDTrajectory X y B γ β u v)
    {k : ℕ} (hk : k ≥ 1) (i : Fin d) :
    (wMinus (u (k + 1)) (v (k + 1))).ofLp i =
      (wMinus (u k) (v k)).ofLp i +
        γ * ((gradBatchLoss X y (B k) (predictor (u k) (v k))).ofLp i *
          (wMinus (u k) (v k)).ofLp i) +
        β * ((wMinus (u k) (v k)).ofLp i - (wMinus (u (k - 1)) (v (k - 1))).ofLp i) := by
  simpa using congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z.ofLp i) (h.wMinus_rec hk)

theorem isSMGDTrajectory_iff_wPlus_wMinus {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (y : Fin n → ℝ) (B : ℕ → Finset (Fin n)) (γ β : ℝ)
    (u v : ℕ → EuclideanSpace ℝ (Fin d)) :
    IsSMGDTrajectory X y B γ β u v ↔
      wPlus (u 1) (v 1) = wPlus (u 0) (v 0) ∧
        wMinus (u 1) (v 1) = wMinus (u 0) (v 0) ∧
        ∀ k ≥ 1,
          wPlus (u (k + 1)) (v (k + 1)) =
            wPlus (u k) (v k) -
              γ • hadamardMul (gradBatchLoss X y (B k) (predictor (u k) (v k)))
                (wPlus (u k) (v k)) +
              β • (wPlus (u k) (v k) - wPlus (u (k - 1)) (v (k - 1))) ∧
          wMinus (u (k + 1)) (v (k + 1)) =
            wMinus (u k) (v k) +
              γ • hadamardMul (gradBatchLoss X y (B k) (predictor (u k) (v k)))
                (wMinus (u k) (v k)) +
              β • (wMinus (u k) (v k) - wMinus (u (k - 1)) (v (k - 1))) := by
  refine ⟨fun h ↦ ⟨h.wPlus_one, h.wMinus_one, fun k hk ↦ ⟨h.wPlus_rec hk, h.wMinus_rec hk⟩⟩,
    fun ⟨hp1, hm1, hrec⟩ ↦ ⟨?_, ?_, fun k hk ↦ ?_⟩⟩
  · ext i
    have hp := congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z.ofLp i) hp1
    have hm := congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z.ofLp i) hm1
    simp only [wPlus_ofLp, wMinus_ofLp] at hp hm; linarith
  · ext i
    have hp := congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z.ofLp i) hp1
    have hm := congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z.ofLp i) hm1
    simp only [wPlus_ofLp, wMinus_ofLp] at hp hm; linarith
  · rcases hrec k hk with ⟨hp, hm⟩
    constructor <;> ext i
    · have hp_i := congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z.ofLp i) hp
      have hm_i := congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z.ofLp i) hm
      simp only [wPlus_ofLp, wMinus_ofLp, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
        smul_eq_mul, hadamardMul_ofLp] at hp_i hm_i ⊢; linarith
    · have hp_i := congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z.ofLp i) hp
      have hm_i := congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z.ofLp i) hm
      simp only [wPlus_ofLp, wMinus_ofLp, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
        smul_eq_mul, hadamardMul_ofLp] at hp_i hm_i ⊢; linarith

theorem isSMGDTrajectory_iff_heavyBallStep {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (y : Fin n → ℝ) (B : ℕ → Finset (Fin n)) (γ β : ℝ)
    (u v : ℕ → EuclideanSpace ℝ (Fin d)) :
    IsSMGDTrajectory X y B γ β u v ↔
      u 1 = u 0 ∧ v 1 = v 0 ∧
        ∀ k ≥ 1,
          (dlnPair (u (k + 1)) (v (k + 1)), dlnPair (u k) (v k)) =
            Optimization.heavyBallStep
              (gradient (fun z ↦ batchLoss X y (B k) (predictor (dlnU z) (dlnV z))))
              γ β (dlnPair (u k) (v k), dlnPair (u (k - 1)) (v (k - 1))) := by
  have hgrad (k : ℕ) :
      gradient (fun z ↦ batchLoss X y (B k) (predictor (dlnU z) (dlnV z)))
          (dlnPair (u k) (v k)) =
        dlnPair
          (hadamardMul (gradBatchLoss X y (B k) (predictor (u k) (v k))) (v k))
          (hadamardMul (gradBatchLoss X y (B k) (predictor (u k) (v k))) (u k)) := by
    simpa using (hasGradientAt_comp_predictor_pair (dlnPair (u k) (v k))
      (hasGradientAt_batchLoss X y (B k) (predictor (u k) (v k)))).gradient
  simp only [IsSMGDTrajectory, Optimization.heavyBallStep_def, Prod.mk.injEq, and_true, hgrad,
    ← dlnPair_smul, ← dlnPair_sub, ← dlnPair_add, dlnPair_inj]

theorem isMGDTrajectory_eq_heavyBallIter {n d : ℕ} {X : Fin n → EuclideanSpace ℝ (Fin d)}
    {y : Fin n → ℝ} {γ β : ℝ} {u v : ℕ → EuclideanSpace ℝ (Fin d)}
    (h : IsSMGDTrajectory X y (fun _ ↦ Finset.univ) γ β u v) (k : ℕ) :
    dlnPair (u (k + 1)) (v (k + 1)) =
      Optimization.heavyBallIter (gradient (dlnLoss X y)) γ β
        (dlnPair (u 0) (v 0)) (dlnPair (u 0) (v 0)) k := by
  have hstep := (isSMGDTrajectory_iff_heavyBallStep X y (fun _ ↦ Finset.univ) γ β u v).mp h
  have hL : (fun z ↦ batchLoss X y Finset.univ (predictor (dlnU z) (dlnV z))) = dlnLoss X y := by
    ext z; rw [batchLoss_univ, dlnLoss_def]
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | m
    · simp [h.1, h.2.1]
    · have hk1 := congrArg Prod.fst (hstep.2.2 1 le_rfl)
      rw [Optimization.heavyBallStep_fst, hL] at hk1
      simpa [h.1, h.2.1] using hk1
    · have hk1 := congrArg Prod.fst (hstep.2.2 (m + 2) (by omega))
      rw [Optimization.heavyBallStep_fst, hL] at hk1
      rw [Optimization.heavyBallIter_succ_succ,
        ← ih (m + 1) (by omega), ← ih m (by omega)]
      exact hk1

end DLNSetup

/-! ### 4. Tilted Mirror Potential (Appendix C.2) -/

section TiltedMirrorPotential

/-- Time-varying tilted hyperbolic entropy potential
$\Phi(\theta) = \psi_\Delta(\theta) - \langle \phi, \theta \rangle$. -/
noncomputable def mirrorPotential {ι : Type*} [Fintype ι] (Δ φ θ : EuclideanSpace ℝ ι) : ℝ :=
  Optimization.hyperbolicEntropy Δ θ - ⟪φ, θ⟫_ℝ

theorem mirrorPotential_def {ι : Type*} [Fintype ι] (Δ φ θ : EuclideanSpace ℝ ι) :
    mirrorPotential Δ φ θ = Optimization.hyperbolicEntropy Δ θ - ⟪φ, θ⟫_ℝ := by rfl

/-- Gradient mirror map $\nabla \Phi(\theta) = \nabla \psi_\Delta(\theta) - \phi$ of
`mirrorPotential Δ φ`. -/
noncomputable def gradMirrorPotential {ι : Type*} (Δ φ θ : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  Optimization.gradHyperbolicEntropy Δ θ - φ

theorem gradMirrorPotential_def {ι : Type*} (Δ φ θ : EuclideanSpace ℝ ι) :
    gradMirrorPotential Δ φ θ = Optimization.gradHyperbolicEntropy Δ θ - φ := by rfl

@[simp, grind =]
theorem gradMirrorPotential_ofLp {ι : Type*} (Δ φ θ : EuclideanSpace ℝ ι) (i : ι) :
    (gradMirrorPotential Δ φ θ).ofLp i =
      Optimization.gradHyperbolicEntropyCoord (Δ.ofLp i) (θ.ofLp i) - φ.ofLp i := by
  simp [gradMirrorPotential_def]

theorem hasGradientAt_mirrorPotential {ι : Type*} [Fintype ι] {Δ : EuclideanSpace ℝ ι}
    (hΔ : ∀ i, 0 < Δ.ofLp i) (φ θ : EuclideanSpace ℝ ι) :
    HasGradientAt (mirrorPotential Δ φ) (gradMirrorPotential Δ φ θ) θ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h1 := (Optimization.hasGradientAt_hyperbolicEntropy hΔ θ).hasFDerivAt
  have h2 : HasFDerivAt (fun z : EuclideanSpace ℝ ι ↦ ⟪φ, z⟫_ℝ)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) φ) θ :=
    (innerSL ℝ φ).hasFDerivAt.congr_fderiv (by ext h; simp [InnerProductSpace.toDual_apply_apply])
  rw [show mirrorPotential Δ φ = fun z ↦ Optimization.hyperbolicEntropy Δ z - ⟪φ, z⟫_ℝ from
    funext fun _ ↦ mirrorPotential_def _ _ _]
  exact (h1.fun_sub h2).congr_fderiv (by rw [gradMirrorPotential_def, map_sub])

theorem gradient_mirrorPotential {ι : Type*} [Fintype ι] {Δ : EuclideanSpace ℝ ι}
    (hΔ : ∀ i, 0 < Δ.ofLp i) (φ θ : EuclideanSpace ℝ ι) :
    gradient (mirrorPotential Δ φ) θ = gradMirrorPotential Δ φ θ :=
  (hasGradientAt_mirrorPotential hΔ φ θ).gradient

theorem subgradBregmanDiv_mirrorPotential_eq_hyperbolicBregmanDiv {ι : Type*} [Fintype ι]
    (Δ φ θ₁ θ₂ : EuclideanSpace ℝ ι) :
    Optimization.subgradBregmanDiv (mirrorPotential Δ φ) (gradMirrorPotential Δ φ θ₂) θ₁ θ₂ =
      Optimization.hyperbolicBregmanDiv Δ θ₁ θ₂ := by
  rw [Optimization.subgradBregmanDiv_def, Optimization.hyperbolicBregmanDiv_def,
    Optimization.subgradBregmanDiv_def, mirrorPotential_def, mirrorPotential_def,
    gradMirrorPotential_def, inner_sub_left, inner_sub_right, inner_sub_right]
  ring

theorem hyperbolicBregmanDiv_eq_mirrorPotential_sub {ι : Type*} [Fintype ι]
    {Δ φ θ θTilde : EuclideanSpace ℝ ι}
    (hφ : Optimization.gradHyperbolicEntropy Δ θTilde = φ) :
    Optimization.hyperbolicBregmanDiv Δ θ θTilde =
      mirrorPotential Δ φ θ - mirrorPotential Δ φ θTilde := by
  rw [Optimization.hyperbolicBregmanDiv_def, Optimization.subgradBregmanDiv_def, hφ,
    mirrorPotential_def, mirrorPotential_def, inner_sub_right]
  ring

end TiltedMirrorPotential

end Papers.arxiv_2403_05293
