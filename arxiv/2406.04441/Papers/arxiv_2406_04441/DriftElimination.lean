module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicola Garofalo, Alessandra Lunardi,
   "Schrödinger semigroups and the Hörmander hypoellipticity condition", arXiv:2406.04441v1,
   https://arxiv.org/abs/2406.04441. Copyright © 2024 Nicola Garofalo, Alessandra Lunardi,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_04441.Defs
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp

/-!
# Drift Elimination for Degenerate Schrödinger Equations

This module formalizes Lemma 2.1 (`\label{L:drift}`, elimination of linear drift via the flow
`x ↦ e^{-tB} x`) from Nicola Garofalo and Alessandra Lunardi, *"Schrödinger semigroups and the
Hörmander hypoellipticity condition"*, `arXiv:2406.04441v1` (2024), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions and results

* `Papers.«arxiv-2406.04441».driftTransform`, `driftTransform_apply`, `driftTransform_zero`,
  `driftTransform_zero_eq_iff`: the coordinate transformation `v(x, t) = f(e^{-tB} x, t)`
  (`\eqref{drift}`) and its initial-time reduction at `t = 0`.
* `Papers.«arxiv-2406.04441».drift_transform_pde_iff`: Lemma 2.1 (`\label{L:drift}`) on
  `ℝ^m × ℝ`, showing that `f ∈ C²(ℝ^m × ℝ, ℂ)` solves `\eqref{A}` if and only if
  `v = driftTransform B f` solves the drift-free equation `\eqref{Abis}` with time-dependent
  diffusion matrix `Q'(t) = e^{tB} Q e^{tBᵀ}`.
* `Papers.«arxiv-2406.04441».drift_transform_pde_Ioi_iff` and
  `Papers.«arxiv-2406.04441».drift_transform_cauchy_Ioi_iff`: Lemma 2.1 on the positive-time
  Cauchy domain `ℝ^m × (0, ∞)` with `f(·, 0) = φ` for `f ∈ C²(ℝ^m × (0, ∞), ℂ)`.
* `Papers.«arxiv-2406.04441».drift_transform_cauchy_nonvacuous_witness`: joint non-vacuity
  witness on `(Q, B) = (I_m, -I_m)` with stationary `f(x, t) = 1` and `φ(x) = 1`.

## Source correspondence

* `main.tex` (`arXiv:2406.04441v1`):
  * `\eqref{A}`, `\eqref{drift}`, `\eqref{Abis}`, and Lemma 2.1 (`\label{L:drift}`, Section 2):
    `driftTransform`, `drift_transform_pde_iff`, `drift_transform_pde_Ioi_iff`,
    `drift_transform_cauchy_Ioi_iff`.

## Formalization notes

No source divergences in this module (see `Papers/arxiv-2406.04441/README.md`).
-/

public section

namespace Papers.arxiv_2406_04441

open scoped Matrix Matrix.Norms.Operator

section ExponentialHelpers

private theorem exp_smul_transpose_raw {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) (s : ℝ) :
    (NormedSpace.exp (s • B))ᵀ = NormedSpace.exp (s • Bᵀ) := by
  rw [← Matrix.exp_transpose]
  simp

end ExponentialHelpers

attribute [local instance] Matrix.linftyOpTopologicalSpace

section Helpers

private theorem exp_smul_transpose {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) (s : ℝ) :
    (NormedSpace.exp (s • B))ᵀ = NormedSpace.exp (s • Bᵀ) :=
  exp_smul_transpose_raw B s

private theorem hasDerivAt_exp_smul {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • B)) (B * NormedSpace.exp (t • B)) t := by
  have hcomm : Commute (NormedSpace.exp (t • B)) B :=
    ((Commute.refl B).smul_left t).exp_left
  exact hcomm.eq ▸ hasDerivAt_exp_smul_const B t

private theorem hasDerivAt_exp_neg_smul {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((-s) • B))
      (-B * NormedSpace.exp ((-t) • B)) t := by
  have hf : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • B))
      (B * NormedSpace.exp ((-t) • B)) (-t) := hasDerivAt_exp_smul B (-t)
  have hg : HasDerivAt (fun s : ℝ ↦ -s) (-1 : ℝ) t := hasDerivAt_neg t
  convert hf.scomp t hg using 1
  · ext s; simp [neg_smul]
  · simp [neg_smul]

private noncomputable def matActionCLM {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 (A.mulVec x.ofLp)
      map_add' := fun x y ↦ by ext i; simp [Matrix.mulVec_add]
      map_smul' := fun r x ↦ by ext i; simp [Matrix.mulVec_smul] }

private noncomputable def matVecRightCLM {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) :
    Matrix (Fin m) (Fin m) ℝ →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ WithLp.toLp 2 (M.mulVec x.ofLp)
      map_add' := fun M N ↦ by ext i; simp [Matrix.add_mulVec]
      map_smul' := fun r M ↦ by ext i; simp [Matrix.smul_mulVec] }

private theorem matActionCLM_mul {m : ℕ} (A₁ A₂ : Matrix (Fin m) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    matActionCLM A₁ (matActionCLM A₂ x) = matActionCLM (A₁ * A₂) x := by
  ext i
  simp [matActionCLM, Matrix.mulVec_mulVec]

private theorem matActionCLM_one {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) :
    matActionCLM (1 : Matrix (Fin m) (Fin m) ℝ) x = x := by
  ext i
  simp [matActionCLM]

private theorem matActionCLM_single {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (j : Fin m) :
    matActionCLM A (EuclideanSpace.single j 1) =
      ∑ k : Fin m, A k j • EuclideanSpace.single k 1 := by
  ext i
  simp [matActionCLM, Pi.single_apply, Finset.sum_apply]

private theorem matActionCLM_eq_sum_single {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    matActionCLM A x = ∑ i : Fin m, A.mulVec x.ofLp i • EuclideanSpace.single i 1 := by
  ext k
  simp [matActionCLM, Pi.single_apply, Finset.sum_apply]

end Helpers

section DriftElimination

/-- The drift-eliminating coordinate change `v(x, t) = f(e^{-tB} x, t)` of `\eqref{drift}`. -/
@[expose]
noncomputable def driftTransform {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ)
    (f : EuclideanSpace ℝ (Fin m) → ℝ → ℂ) (x : EuclideanSpace ℝ (Fin m)) (t : ℝ) : ℂ :=
  f (WithLp.toLp 2 ((NormedSpace.exp ((-t) • B)).mulVec x.ofLp)) t

@[simp]
theorem driftTransform_apply {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ)
    (f : EuclideanSpace ℝ (Fin m) → ℝ → ℂ) (x : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    driftTransform B f x t = f (WithLp.toLp 2 ((NormedSpace.exp ((-t) • B)).mulVec x.ofLp)) t :=
  rfl

/-- Evaluation of `driftTransform` at `t = 0`: `v(x, 0) = f(x, 0)`. -/
theorem driftTransform_zero {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ)
    (f : EuclideanSpace ℝ (Fin m) → ℝ → ℂ) (x : EuclideanSpace ℝ (Fin m)) :
    driftTransform B f x 0 = f x 0 := by
  simp [driftTransform]

/-- Initial condition equivalence in Lemma 2.1: `v(x, 0) = φ(x)` if and only if
`f(x, 0) = φ(x)`. -/
theorem driftTransform_zero_eq_iff {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ)
    (f : EuclideanSpace ℝ (Fin m) → ℝ → ℂ) (φ : EuclideanSpace ℝ (Fin m) → ℂ)
    (x : EuclideanSpace ℝ (Fin m)) :
    driftTransform B f x 0 = φ x ↔ f x 0 = φ x := by
  rw [driftTransform_zero]

private theorem deriv_driftTransform_time_at {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ)
    {f : EuclideanSpace ℝ (Fin m) → ℝ → ℂ} (x : EuclideanSpace ℝ (Fin m)) (t : ℝ)
    (hf_at : DifferentiableAt ℝ (Function.uncurry f)
      (WithLp.toLp 2 ((NormedSpace.exp ((-t) • B)).mulVec x.ofLp), t)) :
    let y := WithLp.toLp 2 ((NormedSpace.exp ((-t) • B)).mulVec x.ofLp)
    deriv (fun s ↦ driftTransform B f x s) t =
      deriv (fun s ↦ f y s) t -
        ∑ i : Fin m, ((B.mulVec y.ofLp i : ℝ) : ℂ) *
          fderiv ℝ (fun z ↦ f z t) y (EuclideanSpace.single i 1) := by
  intro y
  let γ : ℝ → EuclideanSpace ℝ (Fin m) := fun s ↦ matActionCLM (NormedSpace.exp ((-s) • B)) x
  have hγ : HasDerivAt γ (matActionCLM (-B) y) t := by
    have h0 := (matVecRightCLM x).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_neg_smul B t)
    have heq : (⇑(matVecRightCLM x) ∘ fun s : ℝ ↦ NormedSpace.exp ((-s) • B)) = γ := rfl
    rw [heq] at h0
    convert h0 using 1
    calc matActionCLM (-B) y
        = matActionCLM (-B) (matActionCLM (NormedSpace.exp ((-t) • B)) x) := rfl
      _ = matActionCLM (-B * NormedSpace.exp ((-t) • B)) x :=
          matActionCLM_mul (-B) (NormedSpace.exp ((-t) • B)) x
      _ = matVecRightCLM x (-B * NormedSpace.exp ((-t) • B)) := rfl
  have hp : HasDerivAt (fun s ↦ (γ s, s)) (matActionCLM (-B) y, (1 : ℝ)) t :=
    hγ.prodMk (hasDerivAt_id t)
  have hcomp : HasDerivAt (fun s ↦ driftTransform B f x s)
      (fderiv ℝ (Function.uncurry f) (y, t) (matActionCLM (-B) y, (1 : ℝ))) t := by
    have hf_at' : DifferentiableAt ℝ (Function.uncurry f) (γ t, t) := hf_at
    change HasDerivAt (Function.uncurry f ∘ fun s ↦ (γ s, s)) _ t
    exact hf_at'.hasFDerivAt.comp_hasDerivAt (f := fun s ↦ (γ s, s)) t hp
  rw [hcomp.deriv]
  have hsplit : (matActionCLM (-B) y, (1 : ℝ)) =
      (matActionCLM (-B) y, (0 : ℝ)) + ((0 : EuclideanSpace ℝ (Fin m)), (1 : ℝ)) := by
    ext <;> simp
  rw [hsplit, map_add]
  have hspace : fderiv ℝ (Function.uncurry f) (y, t) (matActionCLM (-B) y, (0 : ℝ)) =
      fderiv ℝ (fun z ↦ f z t) y (matActionCLM (-B) y) := by
    have hinl : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin m) ↦ (z, t))
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin m)) ℝ) y :=
      (hasFDerivAt_id y).prodMk (hasFDerivAt_const t y)
    have hc := hf_at.hasFDerivAt.comp y hinl
    have hfeq : fderiv ℝ (fun z ↦ f z t) y =
        fderiv ℝ (Function.uncurry f) (y, t) ∘SL
          ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin m)) ℝ := hc.fderiv
    rw [hfeq]
    rfl
  have htime : fderiv ℝ (Function.uncurry f) (y, t) ((0 : EuclideanSpace ℝ (Fin m)), (1 : ℝ)) =
      deriv (fun s ↦ f y s) t := by
    have hinr : HasDerivAt (fun s : ℝ ↦ (y, s)) ((0 : EuclideanSpace ℝ (Fin m)), (1 : ℝ)) t :=
      (hasDerivAt_const t y).prodMk (hasDerivAt_id t)
    have hc := hf_at.hasFDerivAt.comp_hasDerivAt t hinr
    exact hc.deriv.symm
  rw [hspace, htime, matActionCLM_eq_sum_single, map_sum]
  simp only [map_smul, Complex.real_smul, Matrix.neg_mulVec, Pi.neg_apply, Complex.ofReal_neg,
    neg_mul, Finset.sum_neg_distrib]
  ring

private theorem second_deriv_driftTransform_slice {m : ℕ} (Q B : Matrix (Fin m) (Fin m) ℝ)
    {f : EuclideanSpace ℝ (Fin m) → ℝ → ℂ} (x : EuclideanSpace ℝ (Fin m)) (t : ℝ)
    (hft_c2 : ContDiff ℝ 2 (fun z ↦ f z t)) :
    let y := WithLp.toLp 2 ((NormedSpace.exp ((-t) • B)).mulVec x.ofLp)
    ∑ i : Fin m, ∑ j : Fin m,
      (Q i j : ℂ) * fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ f w t) z (EuclideanSpace.single j 1)) y
        (EuclideanSpace.single i 1) =
    ∑ h : Fin m, ∑ k : Fin m,
      (((NormedSpace.exp (t • B) * Q * NormedSpace.exp (t • Bᵀ)) h k : ℝ) : ℂ) *
        fderiv ℝ (fun u ↦ fderiv ℝ (fun w ↦ driftTransform B f w t) u (EuclideanSpace.single k 1))
          x (EuclideanSpace.single h 1) := by
  intro y
  let T : Matrix (Fin m) (Fin m) ℝ := NormedSpace.exp (t • B)
  let L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) := matActionCLM T
  let v : EuclideanSpace ℝ (Fin m) → ℂ := fun u ↦ driftTransform B f u t
  have hcancel_t : NormedSpace.exp (t • B) * NormedSpace.exp ((-t) • B) = 1 := by
    rw [neg_smul]
    exact Matrix.exp_mul_exp_neg (t • B)
  have hLy : L y = x := by
    calc L y = matActionCLM (NormedSpace.exp (t • B) * NormedSpace.exp ((-t) • B)) x :=
          matActionCLM_mul _ _ x
      _ = matActionCLM 1 x := by rw [hcancel_t]
      _ = x := matActionCLM_one x
  have hcancel_neg : NormedSpace.exp ((-t) • B) * NormedSpace.exp (t • B) = 1 := by
    rw [neg_smul]
    exact Matrix.exp_neg_mul_exp (t • B)
  have hfv : (fun z ↦ f z t) = v ∘ L := by
    ext z
    dsimp only [Function.comp_apply, v, driftTransform, L]
    congr 1
    calc z = matActionCLM 1 z := (matActionCLM_one z).symm
      _ = matActionCLM (NormedSpace.exp ((-t) • B) * NormedSpace.exp (t • B)) z := by
          rw [hcancel_neg]
      _ = matActionCLM (NormedSpace.exp ((-t) • B)) (matActionCLM (NormedSpace.exp (t • B)) z) :=
          (matActionCLM_mul _ _ z).symm
  let hLinv : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    matActionCLM (NormedSpace.exp ((-t) • B))
  have hv_eq : v = (fun z ↦ f z t) ∘ ⇑hLinv := rfl
  have hv_c2 : ContDiff ℝ 2 v := by
    rw [hv_eq]
    exact hft_c2.comp (hLinv.contDiff (n := 2))
  have hv_diff : Differentiable ℝ v := hv_c2.differentiable (by decide)
  have hv_fd_diff : Differentiable ℝ (fderiv ℝ v) :=
    (hv_c2.fderiv_right (m := 1) (by decide)).differentiable (by decide)
  have hterm (i j : Fin m) :
      fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ f w t) z (EuclideanSpace.single j 1)) y
        (EuclideanSpace.single i 1) =
      ∑ k : Fin m, ∑ h : Fin m,
        (T h i : ℂ) * (T k j : ℂ) *
          fderiv ℝ (fun u ↦ fderiv ℝ v u (EuclideanSpace.single k 1)) x
            (EuclideanSpace.single h 1) := by
    have h1 : (fun z ↦ fderiv ℝ (fun w ↦ f w t) z (EuclideanSpace.single j 1)) =
        (fun u ↦ fderiv ℝ v u (L (EuclideanSpace.single j 1))) ∘ L := by
      ext z
      rw [hfv, fderiv_comp z hv_diff.differentiableAt L.differentiableAt, L.fderiv]
      rfl
    rw [h1]
    have hg_diff : Differentiable ℝ (fun u ↦ fderiv ℝ v u (L (EuclideanSpace.single j 1))) :=
      hv_fd_diff.clm_apply (differentiable_const _)
    rw [fderiv_comp y hg_diff.differentiableAt L.differentiableAt, L.fderiv,
      ContinuousLinearMap.comp_apply, hLy]
    have hg_sum : (fun u ↦ fderiv ℝ v u (L (EuclideanSpace.single j 1))) =
        fun u ↦ ∑ k : Fin m, (T k j : ℂ) *
          fderiv ℝ v u (EuclideanSpace.single k 1) := by
      ext u
      dsimp only [L]
      rw [matActionCLM_single, map_sum]
      simp [map_smul, Complex.real_smul]
    rw [hg_sum]
    have hfd_sum :
        fderiv ℝ (fun u ↦ ∑ k : Fin m, (T k j : ℂ) * fderiv ℝ v u (EuclideanSpace.single k 1)) x =
        ∑ k : Fin m, (T k j : ℂ) •
          fderiv ℝ (fun u ↦ fderiv ℝ v u (EuclideanSpace.single k 1)) x := by
      rw [fderiv_fun_sum]
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        exact fderiv_const_mul ((hv_fd_diff.clm_apply (differentiable_const _)).differentiableAt)
          (T k j : ℂ)
      · intro k _
        exact ((hv_fd_diff.clm_apply (differentiable_const _)).differentiableAt).const_mul _
    rw [hfd_sum, sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_apply, smul_eq_mul]
    dsimp only [L]
    rw [matActionCLM_single, map_sum]
    simp only [map_smul, Complex.real_smul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    ring
  simp_rw [hterm]
  have hswap :
      (∑ i : Fin m, ∑ j : Fin m, (Q i j : ℂ) *
        ∑ k : Fin m, ∑ h : Fin m, (T h i : ℂ) * (T k j : ℂ) *
          fderiv ℝ (fun u ↦ fderiv ℝ v u (EuclideanSpace.single k 1)) x
            (EuclideanSpace.single h 1)) =
      ∑ h : Fin m, ∑ k : Fin m,
        (∑ i : Fin m, ∑ j : Fin m, (T h i : ℂ) * (Q i j : ℂ) * (T k j : ℂ)) *
          fderiv ℝ (fun u ↦ fderiv ℝ v u (EuclideanSpace.single k 1)) x
            (EuclideanSpace.single h 1) := by
    simp_rw [Finset.mul_sum]
    conv_lhs => enter [2, i, 2, j]; rw [Finset.sum_comm]
    conv_lhs => enter [2, i]; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    conv_lhs => enter [2, i]; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hswap]
  refine Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  have hmat : (NormedSpace.exp (t • B) * Q * NormedSpace.exp (t • Bᵀ)) h k =
      ∑ i : Fin m, ∑ j : Fin m, T h i * Q i j * T k j := by
    rw [← exp_smul_transpose B t]
    simp only [T, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [hmat]
  push_cast
  rfl

private theorem driftTransform_pde_pointwise_at {m : ℕ} (Q B : Matrix (Fin m) (Fin m) ℝ)
    {f : EuclideanSpace ℝ (Fin m) → ℝ → ℂ} (x : EuclideanSpace ℝ (Fin m)) (t : ℝ)
    (hf_at : DifferentiableAt ℝ (Function.uncurry f)
      (WithLp.toLp 2 ((NormedSpace.exp ((-t) • B)).mulVec x.ofLp), t))
    (hft_c2 : ContDiff ℝ 2 (fun z ↦ f z t)) :
    let y := WithLp.toLp 2 ((NormedSpace.exp ((-t) • B)).mulVec x.ofLp)
    deriv (fun s ↦ f y s) t - schrodingerDriftOp Q B (fun z ↦ f z t) y =
      deriv (fun s ↦ driftTransform B f x s) t -
        Complex.I * ∑ i : Fin m, ∑ j : Fin m,
          (((NormedSpace.exp (t • B) * Q * NormedSpace.exp (t • Bᵀ)) i j : ℝ) : ℂ) *
            fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ driftTransform B f z t) y
              (EuclideanSpace.single j 1)) x (EuclideanSpace.single i 1) := by
  intro y
  have ht := deriv_driftTransform_time_at B x t hf_at
  have hs := second_deriv_driftTransform_slice Q B x t hft_c2
  dsimp only at ht hs
  rw [schrodingerDriftOp_apply, ht, hs]
  ring

/-- **Lemma 2.1 (`\label{L:drift}`)**: Drift elimination via the change of variables
`v(x, t) = f(e^{-tB} x, t)`. For `f ∈ C²(ℝ^m × ℝ, ℂ)`, `f` solves the Schrödinger equation with
drift `\eqref{A}` on `ℝ^m × ℝ` if and only if `v = driftTransform B f` solves the drift-free
time-dependent Schrödinger equation `\eqref{Abis}` with diffusion matrix
`Q'(t) = e^{tB} Q e^{tBᵀ}`. -/
theorem drift_transform_pde_iff {m : ℕ} (Q B : Matrix (Fin m) (Fin m) ℝ)
    {f : EuclideanSpace ℝ (Fin m) → ℝ → ℂ} (hf : ContDiff ℝ 2 (Function.uncurry f)) :
    (∀ (x : EuclideanSpace ℝ (Fin m)) (t : ℝ),
      deriv (fun s ↦ f x s) t - schrodingerDriftOp Q B (fun y ↦ f y t) x = 0) ↔
    (∀ (x : EuclideanSpace ℝ (Fin m)) (t : ℝ),
      deriv (fun s ↦ driftTransform B f x s) t -
        Complex.I * ∑ i : Fin m, ∑ j : Fin m,
          (((NormedSpace.exp (t • B) * Q * NormedSpace.exp (t • Bᵀ)) i j : ℝ) : ℂ) *
            fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ driftTransform B f z t) y
              (EuclideanSpace.single j 1)) x (EuclideanSpace.single i 1) = 0) := by
  have hf_diff : Differentiable ℝ (Function.uncurry f) := hf.differentiable (by decide)
  have hft_c2 : ∀ t : ℝ, ContDiff ℝ 2 (fun z ↦ f z t) := fun t ↦
    hf.comp (contDiff_id.prodMk contDiff_const)
  constructor
  · intro h x t
    rw [← driftTransform_pde_pointwise_at Q B x t hf_diff.differentiableAt (hft_c2 t)]
    exact h _ t
  · intro h y t
    let x := matActionCLM (NormedSpace.exp (t • B)) y
    have hcancel : NormedSpace.exp ((-t) • B) * NormedSpace.exp (t • B) = 1 := by
      rw [neg_smul]
      exact Matrix.exp_neg_mul_exp (t • B)
    have hy : WithLp.toLp 2 ((NormedSpace.exp ((-t) • B)).mulVec x.ofLp) = y := by
      calc matActionCLM (NormedSpace.exp ((-t) • B)) (matActionCLM (NormedSpace.exp (t • B)) y)
          = matActionCLM (NormedSpace.exp ((-t) • B) * NormedSpace.exp (t • B)) y :=
            matActionCLM_mul _ _ y
        _ = matActionCLM 1 y := by rw [hcancel]
        _ = y := matActionCLM_one y
    have hpt := driftTransform_pde_pointwise_at Q B x t hf_diff.differentiableAt (hft_c2 t)
    dsimp only at hpt
    rw [hy] at hpt
    rw [hpt]
    exact h x t

/-- Positive-time PDE equivalence for Lemma 2.1 (`\label{L:drift}`) on `ℝ^m × (0, ∞)`:
for `f ∈ C²(ℝ^m × (0, ∞), ℂ)`, `f` solves `\eqref{A}` for `t > 0` if and only if
`v = driftTransform B f` solves `\eqref{Abis}` for `t > 0`. -/
theorem drift_transform_pde_Ioi_iff {m : ℕ} (Q B : Matrix (Fin m) (Fin m) ℝ)
    {f : EuclideanSpace ℝ (Fin m) → ℝ → ℂ}
    (hf : ContDiffOn ℝ 2 (Function.uncurry f) (Set.univ ×ˢ Set.Ioi (0 : ℝ))) :
    (∀ (x : EuclideanSpace ℝ (Fin m)) (t : ℝ), 0 < t →
      deriv (fun s ↦ f x s) t - schrodingerDriftOp Q B (fun y ↦ f y t) x = 0) ↔
    (∀ (x : EuclideanSpace ℝ (Fin m)) (t : ℝ), 0 < t →
      deriv (fun s ↦ driftTransform B f x s) t -
        Complex.I * ∑ i : Fin m, ∑ j : Fin m,
          (((NormedSpace.exp (t • B) * Q * NormedSpace.exp (t • Bᵀ)) i j : ℝ) : ℂ) *
            fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ driftTransform B f z t) y
              (EuclideanSpace.single j 1)) x (EuclideanSpace.single i 1) = 0) := by
  have hU_open : IsOpen ((Set.univ : Set (EuclideanSpace ℝ (Fin m))) ×ˢ Set.Ioi (0 : ℝ)) :=
    isOpen_univ.prod isOpen_Ioi
  have hf_at (y : EuclideanSpace ℝ (Fin m)) {t : ℝ} (ht : 0 < t) :
      DifferentiableAt ℝ (Function.uncurry f) (y, t) := by
    have hmem : (y, t) ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin m))) ×ˢ Set.Ioi (0 : ℝ) :=
      ⟨Set.mem_univ y, ht⟩
    exact (hf.contDiffAt (hU_open.mem_nhds hmem)).differentiableAt (by decide)
  have hft_c2 {t : ℝ} (ht : 0 < t) : ContDiff ℝ 2 (fun z ↦ f z t) :=
    contDiffOn_univ.mp
      (hf.comp ((contDiff_id (E := EuclideanSpace ℝ (Fin m))).prodMk contDiff_const).contDiffOn
        fun z _ ↦ ⟨Set.mem_univ z, ht⟩)
  constructor
  · intro h x t ht
    rw [← driftTransform_pde_pointwise_at Q B x t (hf_at _ ht) (hft_c2 ht)]
    exact h _ t ht
  · intro h y t ht
    let x := matActionCLM (NormedSpace.exp (t • B)) y
    have hcancel : NormedSpace.exp ((-t) • B) * NormedSpace.exp (t • B) = 1 := by
      rw [neg_smul]
      exact Matrix.exp_neg_mul_exp (t • B)
    have hy : WithLp.toLp 2 ((NormedSpace.exp ((-t) • B)).mulVec x.ofLp) = y := by
      calc matActionCLM (NormedSpace.exp ((-t) • B)) (matActionCLM (NormedSpace.exp (t • B)) y)
          = matActionCLM (NormedSpace.exp ((-t) • B) * NormedSpace.exp (t • B)) y :=
            matActionCLM_mul _ _ y
        _ = matActionCLM 1 y := by rw [hcancel]
        _ = y := matActionCLM_one y
    have hpt := driftTransform_pde_pointwise_at Q B x t (hf_at _ ht) (hft_c2 ht)
    dsimp only at hpt
    rw [hy] at hpt
    rw [hpt]
    exact h x t ht

/-- Full Cauchy problem equivalence for Lemma 2.1 (`\label{L:drift}`) on `ℝ^m × (0, ∞)` with
initial condition at `t = 0`: `f` solves `\eqref{A}` if and only if `v = driftTransform B f`
solves `\eqref{Abis}`. -/
theorem drift_transform_cauchy_Ioi_iff {m : ℕ} (Q B : Matrix (Fin m) (Fin m) ℝ)
    {f : EuclideanSpace ℝ (Fin m) → ℝ → ℂ}
    (hf : ContDiffOn ℝ 2 (Function.uncurry f) (Set.univ ×ˢ Set.Ioi (0 : ℝ)))
    (φ : EuclideanSpace ℝ (Fin m) → ℂ) :
    ((∀ (x : EuclideanSpace ℝ (Fin m)) (t : ℝ), 0 < t →
      deriv (fun s ↦ f x s) t - schrodingerDriftOp Q B (fun y ↦ f y t) x = 0) ∧
      (∀ x : EuclideanSpace ℝ (Fin m), f x 0 = φ x)) ↔
    ((∀ (x : EuclideanSpace ℝ (Fin m)) (t : ℝ), 0 < t →
      deriv (fun s ↦ driftTransform B f x s) t -
        Complex.I * ∑ i : Fin m, ∑ j : Fin m,
          (((NormedSpace.exp (t • B) * Q * NormedSpace.exp (t • Bᵀ)) i j : ℝ) : ℂ) *
            fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ driftTransform B f z t) y
              (EuclideanSpace.single j 1)) x (EuclideanSpace.single i 1) = 0) ∧
      (∀ x : EuclideanSpace ℝ (Fin m), driftTransform B f x 0 = φ x)) :=
  and_congr (drift_transform_pde_Ioi_iff Q B hf)
    (forall_congr' fun x ↦ (driftTransform_zero_eq_iff B f φ x).symm)

/-- Joint non-vacuity witness for the Cauchy problem `\eqref{A}` and Lemma 2.1 `\eqref{Abis}`
on the Ornstein–Uhlenbeck matrices `(Q, B) = (I_m, -I_m)`: the non-zero stationary solution
`f(x, t) = 1` with initial datum `φ(x) = 1` satisfies all regularity, PDE, and initial
hypotheses simultaneously. -/
theorem drift_transform_cauchy_nonvacuous_witness (m : ℕ) :
    let Q : Matrix (Fin m) (Fin m) ℝ := 1
    let B : Matrix (Fin m) (Fin m) ℝ := -1
    let f : EuclideanSpace ℝ (Fin m) → ℝ → ℂ := fun _ _ ↦ 1
    let φ : EuclideanSpace ℝ (Fin m) → ℂ := fun _ ↦ 1
    Q.PosSemidef ∧
      ContDiffOn ℝ 2 (Function.uncurry f) (Set.univ ×ˢ Set.Ioi (0 : ℝ)) ∧
      (∀ (x : EuclideanSpace ℝ (Fin m)) (t : ℝ), 0 < t →
        deriv (fun s ↦ f x s) t - schrodingerDriftOp Q B (fun y ↦ f y t) x = 0) ∧
      (∀ x : EuclideanSpace ℝ (Fin m), f x 0 = φ x) ∧
      (∀ (x : EuclideanSpace ℝ (Fin m)) (t : ℝ), 0 < t →
        deriv (fun s ↦ driftTransform B f x s) t -
          Complex.I * ∑ i : Fin m, ∑ j : Fin m,
            (((NormedSpace.exp (t • B) * Q * NormedSpace.exp (t • Bᵀ)) i j : ℝ) : ℂ) *
              fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ driftTransform B f z t) y
                (EuclideanSpace.single j 1)) x (EuclideanSpace.single i 1) = 0) ∧
      (∀ x : EuclideanSpace ℝ (Fin m), driftTransform B f x 0 = φ x) ∧
      f 0 0 ≠ 0 := by
  intro Q B f φ
  have hQ : Q.PosSemidef := Matrix.PosSemidef.one
  have hf_c2 : ContDiffOn ℝ 2 (Function.uncurry f) (Set.univ ×ˢ Set.Ioi (0 : ℝ)) :=
    contDiff_const.contDiffOn
  have hpde : ∀ (x : EuclideanSpace ℝ (Fin m)) (t : ℝ), 0 < t →
      deriv (fun s ↦ f x s) t - schrodingerDriftOp Q B (fun y ↦ f y t) x = 0 := by
    intro x t _
    rw [schrodingerDriftOp_apply]
    simp [f, deriv_const]
  have hinit : ∀ x : EuclideanSpace ℝ (Fin m), f x 0 = φ x := fun _ ↦ rfl
  have hcauchy := (drift_transform_cauchy_Ioi_iff Q B hf_c2 φ).mp ⟨hpde, hinit⟩
  exact ⟨hQ, hf_c2, hpde, hinit, hcauchy.1, hcauchy.2, one_ne_zero⟩

end DriftElimination

end Papers.arxiv_2406_04441
