module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jochem Hoogendijk, Ivan Kryven, Camillo
   Schenone, "Gelation and localization in multicomponent coagulation with multiplicative kernel
   through branching processes", arXiv:2401.12844 (v1), https://arxiv.org/abs/2401.12844.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_12844.Defs
public import Papers.arxiv_2401_12844.LagrangeFormula
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import PaperLib.LinearAlgebra.Matrix.PerronSpectralBounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Implicit Differentiation and Multi-Type Branching Solution to the Coagulation PDE

Formalization of Lemma 3.1 and Theorem 2.3 (`thm:multitype_branching_process`) from
`multicomponent_smoluchowski_through_pde.tex` (`arXiv:2401.12844v1`),
proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2401.12844».implicit_deriv_time_and_jac`: Lemma 3.1, expressing the time
  derivative and spatial Jacobian of an implicitly defined vector map $\mathbf{g}(t, \mathbf{x})$
  satisfying $\mathbf{F}((t, \mathbf{x}), \mathbf{g}(t, \mathbf{x})) = 0$ via
  $-[\partial_{\mathbf{y}} \mathbf{F}]^{-1} \partial_t \mathbf{F}$ and
  $-[\partial_{\mathbf{y}} \mathbf{F}]^{-1} \partial_{\mathbf{x}} \mathbf{F}$.
* `Papers.«arxiv-2401.12844».coagImplicitMap`, `Papers.«arxiv-2401.12844».coagImplicitMap_def`:
  the smooth implicit system map
  $F_k((t, \mathbf{x}), \mathbf{y}) = y_k - e^{-x_k} \prod_{l=1}^m \exp(t A_{kl} p_l (y_l - 1))$.
* `Papers.«arxiv-2401.12844».contDiffOn_coagBranchingGF`: smoothness of
  $\mathbf{u}(t, \mathbf{x}) = P \mathbf{G}(t, \mathbf{x})$ on $(0, T_c) \times [0, \infty)^m$.
* `Papers.«arxiv-2401.12844».solvesCoagulationPDE_coagBranchingGF`: Theorem 2.3, showing that
  $\mathbf{u}(t, \mathbf{x})$ solves the multidimensional inviscid Burgers PDE
  $\partial_t \mathbf{u} = -(\nabla \mathbf{u}) A (\mathbf{u} - \mathbf{p})$ on
  $(0, T_c) \times [0, \infty)^m$.
* `Papers.«arxiv-2401.12844».hasDerivAt_coagBranchingGF_symm`: spatial symmetry (curl-freeness)
  $\partial_{x_j} u_i = \partial_{x_i} u_j$ of `coagBranchingGF` on $(0, T_c) \times [0, \infty)^m$
  for symmetric nonnegative kernel matrices $A$.

## Source correspondence

Corresponds to `multicomponent_smoluchowski_through_pde.tex`
(`arXiv:2401.12844v1`), Section 2 (`\label{thm:multitype_branching_process}`) and Section 3.3
(`\label{sec:proof_thm_multitype_branching_process}`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Topology
open scoped Matrix

namespace Papers.arxiv_2401_12844

/-! ### 1. Lemma 3.1: Implicit Differentiation Formulas -/

section ImplicitDiff

private lemma hasDerivAt_update {m : ℕ} [DecidableEq (Fin m)] (x : Fin m → ℝ) (j : Fin m) :
    HasDerivAt (fun r : ℝ ↦ Function.update x j r) (Pi.single j 1) (x j) := by
  rw [hasDerivAt_pi]
  intro j'
  by_cases hjj : j' = j
  · subst hjj
    simp only [Function.update_self, Pi.single_eq_same]
    exact hasDerivAt_id' (x j')
  · simp only [Function.update_of_ne hjj, Pi.single_eq_of_ne hjj]
    exact hasDerivAt_const (x j) (x j')

/-- Implicit differentiation formulas: if $\mathbf{F}((s, \mathbf{y}), \mathbf{g}(s, \mathbf{y}))
= 0$ on a neighborhood of $(t, \mathbf{x})$ with $\partial_{\mathbf{y}} \mathbf{F}$ invertible,
then $\partial_t \mathbf{g}(t, \mathbf{x}) = -[\partial_{\mathbf{y}} \mathbf{F}]^{-1}
\partial_t \mathbf{F}$ and $J_{\mathbf{g}}(t, \mathbf{x}) =
-[\partial_{\mathbf{y}} \mathbf{F}]^{-1} \partial_{\mathbf{x}} \mathbf{F}$. -/
theorem implicit_deriv_time_and_jac {m : ℕ}
    {F : (ℝ × (Fin m → ℝ)) × (Fin m → ℝ) → Fin m → ℝ}
    {g : ℝ × (Fin m → ℝ) → Fin m → ℝ}
    {t : ℝ} {x : Fin m → ℝ}
    {DtF : Fin m → ℝ} {DxF DyF : Matrix (Fin m) (Fin m) ℝ}
    (hF : DifferentiableAt ℝ F ((t, x), g (t, x)))
    (hg : DifferentiableAt ℝ g (t, x))
    (heq : ∀ᶠ q in 𝓝 (t, x), F (q, g q) = 0)
    (hDt : ∀ k : Fin m, HasDerivAt (fun s : ℝ ↦ F ((s, x), g (t, x)) k) (DtF k) t)
    (hDx : ∀ k j : Fin m,
      HasDerivAt (fun r : ℝ ↦ F ((t, Function.update x j r), g (t, x)) k) (DxF k j) (x j))
    (hDy : ∀ k l : Fin m,
      HasDerivAt (fun r : ℝ ↦ F ((t, x), Function.update (g (t, x)) l r) k)
        (DyF k l) (g (t, x) l))
    (hdet : DyF.det ≠ 0) :
    (∀ i : Fin m, HasDerivAt (fun s : ℝ ↦ g (s, x) i) (-(DyF⁻¹ *ᵥ DtF) i) t) ∧
    (∀ i j : Fin m,
      HasDerivAt (fun r : ℝ ↦ g (t, Function.update x j r) i) (-(DyF⁻¹ * DxF) i j) (x j)) := by
  classical
  have hunit : IsUnit DyF.det := isUnit_iff_ne_zero.mpr hdet
  have hL_decomp : ∀ (k : Fin m) (dt : ℝ) (dx dy : Fin m → ℝ),
      fderiv ℝ (fun p ↦ F p k) ((t, x), g (t, x)) ((dt, dx), dy) =
        dt * DtF k + ∑ j : Fin m, dx j * DxF k j + ∑ l : Fin m, dy l * DyF k l := by
    intro k dt dx dy
    let L := fderiv ℝ (fun p ↦ F p k) ((t, x), g (t, x))
    have hFk : DifferentiableAt ℝ (fun p ↦ F p k) ((t, x), g (t, x)) :=
      (differentiableAt_pi.mp hF) k
    have hL_t : L ((1, 0), 0) = DtF k := by
      have hc : HasDerivAt (fun s : ℝ ↦ ((s, x), g (t, x))) ((1, 0), 0) t :=
        ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x)).prodMk (hasDerivAt_const t (g (t, x)))
      have hcomp := hFk.hasFDerivAt.comp_hasDerivAt t hc
      exact hcomp.unique (hDt k)
    have hL_x : ∀ j : Fin m, L ((0, Pi.single j 1), 0) = DxF k j := by
      intro j
      have hc : HasDerivAt (fun r : ℝ ↦ ((t, Function.update x j r), g (t, x)))
          ((0, Pi.single j 1), 0) (x j) :=
        ((hasDerivAt_const (x j) t).prodMk (hasDerivAt_update x j)).prodMk
          (hasDerivAt_const (x j) (g (t, x)))
      have hcomp := hFk.hasFDerivAt.comp_hasDerivAt_of_eq (x j) hc
        (by simp [Function.update_eq_self])
      exact hcomp.unique (hDx k j)
    have hL_y : ∀ l : Fin m, L ((0, 0), Pi.single l 1) = DyF k l := by
      intro l
      have hc : HasDerivAt (fun r : ℝ ↦ ((t, x), Function.update (g (t, x)) l r))
          ((0, 0), Pi.single l 1) (g (t, x) l) :=
        (hasDerivAt_const (g (t, x) l) (t, x)).prodMk (hasDerivAt_update (g (t, x)) l)
      have hcomp := hFk.hasFDerivAt.comp_hasDerivAt_of_eq (g (t, x) l) hc
        (by simp [Function.update_eq_self])
      exact hcomp.unique (hDy k l)
    let ix : (Fin m → ℝ) →L[ℝ] (ℝ × (Fin m → ℝ)) × (Fin m → ℝ) :=
      (ContinuousLinearMap.inl ℝ (ℝ × (Fin m → ℝ)) (Fin m → ℝ)).comp
        (ContinuousLinearMap.inr ℝ ℝ (Fin m → ℝ))
    let iy : (Fin m → ℝ) →L[ℝ] (ℝ × (Fin m → ℝ)) × (Fin m → ℝ) :=
      ContinuousLinearMap.inr ℝ (ℝ × (Fin m → ℝ)) (Fin m → ℝ)
    have hdx : dx = ∑ j : Fin m, dx j • Pi.single j 1 := by
      ext j'; simp [Pi.single_apply]
    have hdy : dy = ∑ l : Fin m, dy l • Pi.single l 1 := by
      ext l'; simp [Pi.single_apply]
    have hvec : ((dt, dx), dy) = dt • ((1, 0), 0) + ix dx + iy dy := by
      ext <;> simp [ix, iy]
    calc
      L ((dt, dx), dy)
        = dt * L ((1, 0), 0) + L (ix dx) + L (iy dy) := by
            rw [hvec]; simp only [map_add, map_smul, smul_eq_mul]
      _ = dt * L ((1, 0), 0) +
            ∑ j : Fin m, dx j * L ((0, Pi.single j 1), 0) +
            ∑ l : Fin m, dy l * L ((0, 0), Pi.single l 1) := by
            conv_lhs => rw [hdx, hdy]
            simp only [map_sum, map_smul, smul_eq_mul, ix, iy,
              ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
              ContinuousLinearMap.inr_apply, Prod.mk_zero_zero]
      _ = dt * DtF k + ∑ j : Fin m, dx j * DxF k j + ∑ l : Fin m, dy l * DyF k l := by
            simp_rw [hL_t, hL_x, hL_y]
  have hgt_diff : DifferentiableAt ℝ (fun s : ℝ ↦ g (s, x)) t :=
    hg.comp t (differentiableAt_id.prodMk (differentiableAt_const x))
  let vt : Fin m → ℝ := deriv (fun s : ℝ ↦ g (s, x)) t
  have hvt_eq : vt = -(DyF⁻¹ *ᵥ DtF) := by
    have hsys : DyF *ᵥ vt = -DtF := by
      ext k
      have hFk : DifferentiableAt ℝ (fun p ↦ F p k) ((t, x), g (t, x)) :=
        (differentiableAt_pi.mp hF) k
      have hc : HasDerivAt (fun s : ℝ ↦ ((s, x), g (s, x))) ((1, 0), vt) t :=
        ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x)).prodMk hgt_diff.hasDerivAt
      have hcomp := hFk.hasFDerivAt.comp_hasDerivAt t hc
      have hev_t : (fun s : ℝ ↦ F ((s, x), g (s, x)) k) =ᶠ[𝓝 t] fun _ ↦ 0 := by
        have htend : Tendsto (fun s : ℝ ↦ (s, x)) (𝓝 t) (𝓝 (t, x)) :=
          tendsto_id.prodMk_nhds tendsto_const_nhds
        filter_upwards [htend heq] with s hs
        exact congrFun hs k
      have hd0 : HasDerivAt (fun s : ℝ ↦ F ((s, x), g (s, x)) k) 0 t :=
        (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev_t
      have h0 := hcomp.unique hd0
      rw [hL_decomp] at h0
      simp only [one_mul, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero] at h0
      have hmul : (DyF *ᵥ vt) k = ∑ l : Fin m, vt l * DyF k l := by
        simp [Matrix.mulVec, dotProduct, mul_comm]
      simp only [Pi.neg_apply]
      linarith
    calc
      vt = (1 : Matrix (Fin m) (Fin m) ℝ) *ᵥ vt := by simp
      _ = (DyF⁻¹ * DyF) *ᵥ vt := by rw [Matrix.nonsing_inv_mul _ hunit]
      _ = DyF⁻¹ *ᵥ (DyF *ᵥ vt) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = DyF⁻¹ *ᵥ (-DtF) := by rw [hsys]
      _ = -(DyF⁻¹ *ᵥ DtF) := Matrix.mulVec_neg _ _
  refine ⟨fun i ↦ ?_, fun i j ↦ ?_⟩
  · have hdi := (differentiableAt_pi.mp hgt_diff i).hasDerivAt
    have hvi : deriv (fun s : ℝ ↦ g (s, x) i) t = vt i := by
      dsimp only [vt]
      rw [deriv_pi fun k ↦ differentiableAt_pi.mp hgt_diff k]
    rw [hvi, hvt_eq] at hdi
    exact hdi
  · have hupd_deriv := hasDerivAt_update x j
    have hx_self : Function.update x j (x j) = x := Function.update_eq_self j x
    have hg_at : DifferentiableAt ℝ g (t, Function.update x j (x j)) := by
      rwa [hx_self]
    have hgx_diff : DifferentiableAt ℝ (fun r : ℝ ↦ g (t, Function.update x j r)) (x j) :=
      hg_at.comp (x j) ((differentiableAt_const t).prodMk hupd_deriv.differentiableAt)
    let vx : Fin m → ℝ := deriv (fun r : ℝ ↦ g (t, Function.update x j r)) (x j)
    have hvx_eq : ∀ i' : Fin m, vx i' = -(DyF⁻¹ * DxF) i' j := by
      have hsys : DyF *ᵥ vx = -(fun k ↦ DxF k j) := by
        ext k
        have hFk : DifferentiableAt ℝ (fun p ↦ F p k) ((t, x), g (t, x)) :=
          (differentiableAt_pi.mp hF) k
        have hc : HasDerivAt
            (fun r : ℝ ↦ ((t, Function.update x j r), g (t, Function.update x j r)))
            ((0, Pi.single j 1), vx) (x j) :=
          ((hasDerivAt_const (x j) t).prodMk hupd_deriv).prodMk hgx_diff.hasDerivAt
        have hcomp := hFk.hasFDerivAt.comp_hasDerivAt_of_eq (x j) hc (by simp)
        have hev_r :
            (fun r : ℝ ↦ F ((t, Function.update x j r), g (t, Function.update x j r)) k) =ᶠ[𝓝 (x j)]
              fun _ ↦ 0 := by
          have htend : Tendsto (fun r : ℝ ↦ (t, Function.update x j r)) (𝓝 (x j)) (𝓝 (t, x)) := by
            have := (continuousAt_const (y := t)).prodMk hupd_deriv.continuousAt
            simpa using this.tendsto
          filter_upwards [htend heq] with r hr
          exact congrFun hr k
        have hd0 : HasDerivAt
            (fun r : ℝ ↦ F ((t, Function.update x j r), g (t, Function.update x j r)) k)
            0 (x j) :=
          (hasDerivAt_const (x j) (0 : ℝ)).congr_of_eventuallyEq hev_r
        have h0 := hcomp.unique hd0
        rw [hL_decomp] at h0
        simp only [zero_mul, zero_add, Pi.single_apply, ite_mul, one_mul, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte] at h0
        have hmul : (DyF *ᵥ vx) k = ∑ l : Fin m, vx l * DyF k l := by
          simp [Matrix.mulVec, dotProduct, mul_comm]
        simp only [Pi.neg_apply]
        linarith
      have hvx_vec : vx = -(DyF⁻¹ *ᵥ fun k ↦ DxF k j) := by
        calc
          vx = (1 : Matrix (Fin m) (Fin m) ℝ) *ᵥ vx := by simp
          _ = (DyF⁻¹ * DyF) *ᵥ vx := by rw [Matrix.nonsing_inv_mul _ hunit]
          _ = DyF⁻¹ *ᵥ (DyF *ᵥ vx) := (Matrix.mulVec_mulVec _ _ _).symm
          _ = DyF⁻¹ *ᵥ (-(fun k ↦ DxF k j)) := by rw [hsys]
          _ = -(DyF⁻¹ *ᵥ fun k ↦ DxF k j) := Matrix.mulVec_neg _ _
      intro i'
      rw [congrFun hvx_vec i']
      simp [Matrix.mulVec, dotProduct, Matrix.mul_apply]
    have hdi := (differentiableAt_pi.mp hgx_diff i).hasDerivAt
    have hvi : deriv (fun r : ℝ ↦ g (t, Function.update x j r) i) (x j) = vx i := by
      dsimp only [vx]
      rw [deriv_pi fun k ↦ differentiableAt_pi.mp hgx_diff k]
    rw [hvi, hvx_eq i] at hdi
    exact hdi

end ImplicitDiff

/-! ### 2. Theorem 2.3: Smoothness and PDE Solution via the Multi-Type Branching Process -/

section BranchingPDE

/-- Implicit system map $F_k((t, \mathbf{x}), \mathbf{y}) = y_k - e^{-x_k}
\prod_{l=1}^m \exp(t A_{kl} p_l (y_l - 1))$. -/
def coagImplicitMap {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (p : Fin m → ℝ)
    (q : (ℝ × (Fin m → ℝ)) × (Fin m → ℝ)) (k : Fin m) : ℝ :=
  q.2 k - Real.exp (-q.1.2 k) *
    ∏ l : Fin m, Real.exp (q.1.1 * A k l * p l * (q.2 l - 1))

theorem coagImplicitMap_def {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (p : Fin m → ℝ)
    (q : (ℝ × (Fin m → ℝ)) × (Fin m → ℝ)) (k : Fin m) :
    coagImplicitMap A p q k =
      q.2 k - Real.exp (-q.1.2 k) *
        ∏ l : Fin m, Real.exp (q.1.1 * A k l * p l * (q.2 l - 1)) := (rfl)

/-- Smoothness ($C^\infty$) of `coagImplicitMap` on
$(\mathbb{R} \times \mathbb{R}^m) \times \mathbb{R}^m$. -/
theorem contDiff_coagImplicitMap {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (p : Fin m → ℝ) :
    ContDiff ℝ ⊤ (coagImplicitMap A p) := by
  rw [contDiff_pi]
  intro k
  dsimp only [coagImplicitMap]
  refine (contDiff_pi.mp contDiff_snd k).sub ?_
  refine (Real.contDiff_exp.comp (contDiff_pi.mp (contDiff_snd.comp contDiff_fst) k).neg).mul ?_
  refine contDiff_prod fun l _ ↦ Real.contDiff_exp.comp ?_
  have ht : ContDiff ℝ ⊤ (fun q : (ℝ × (Fin m → ℝ)) × (Fin m → ℝ) ↦ q.1.1) :=
    contDiff_fst.comp contDiff_fst
  have hy : ContDiff ℝ ⊤ (fun q : (ℝ × (Fin m → ℝ)) × (Fin m → ℝ) ↦ q.2 l) :=
    contDiff_pi.mp contDiff_snd l
  exact ((ht.mul contDiff_const).mul contDiff_const).mul (hy.sub contDiff_const)

private lemma coagImplicitMap_partials {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (p : Fin m → ℝ)
    (t : ℝ) (x y : Fin m → ℝ) (hzero : coagImplicitMap A p ((t, x), y) = 0) :
    (∀ k : Fin m,
      HasDerivAt (fun s : ℝ ↦ coagImplicitMap A p ((s, x), y) k)
        (-y k * ∑ l : Fin m, A k l * p l * (y l - 1)) t) ∧
    (∀ k j : Fin m,
      HasDerivAt (fun r : ℝ ↦ coagImplicitMap A p ((t, Function.update x j r), y) k)
        (if k = j then y k else 0) (x j)) ∧
    (∀ k l : Fin m,
      HasDerivAt (fun r : ℝ ↦ coagImplicitMap A p ((t, x), Function.update y l r) k)
        ((1 - Matrix.diagonal y * (t • (A * Matrix.diagonal p))) k l) (y l)) := by
  classical
  have hyk : ∀ k : Fin m,
      Real.exp (-x k) * ∏ l : Fin m, Real.exp (t * A k l * p l * (y l - 1)) = y k := by
    intro k
    have hk := congrFun hzero k
    simp only [coagImplicitMap, Pi.zero_apply] at hk
    linarith
  refine ⟨fun k ↦ ?_, fun k j ↦ ?_, fun k l ↦ ?_⟩
  · have hprod : HasDerivAt
        (fun s : ℝ ↦ ∏ l : Fin m, Real.exp (s * A k l * p l * (y l - 1)))
        ((∏ l : Fin m, Real.exp (t * A k l * p l * (y l - 1))) *
          ∑ l : Fin m, A k l * p l * (y l - 1)) t := by
      have hd1 := HasDerivAt.fun_finsetProd (u := (Finset.univ : Finset (Fin m)))
        (f := fun l (s : ℝ) ↦ Real.exp (s * A k l * p l * (y l - 1)))
        (f' := fun l ↦ Real.exp (t * A k l * p l * (y l - 1)) * (A k l * p l * (y l - 1)))
        fun l _ ↦ by
          have hlin : HasDerivAt (fun s : ℝ ↦ s * A k l * p l * (y l - 1))
              (1 * A k l * p l * (y l - 1)) t :=
            (((hasDerivAt_id' t).mul_const _).mul_const _).mul_const _
          simpa using hlin.exp
      refine hd1.congr_deriv ?_
      have hterm : ∀ l : Fin m,
          (∏ r ∈ Finset.univ.erase l, Real.exp (t * A k r * p r * (y r - 1))) •
            (Real.exp (t * A k l * p l * (y l - 1)) * (A k l * p l * (y l - 1))) =
          (∏ r : Fin m, Real.exp (t * A k r * p r * (y r - 1))) *
            (A k l * p l * (y l - 1)) := by
        intro l
        rw [smul_eq_mul, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l)]
        ring
      simp_rw [hterm, ← Finset.mul_sum]
    have hd : HasDerivAt (fun s : ℝ ↦ coagImplicitMap A p ((s, x), y) k) _ t :=
      (hasDerivAt_const t (y k)).sub (hprod.const_mul (Real.exp (-x k)))
    refine hd.congr_deriv ?_
    calc
      0 - Real.exp (-x k) *
          ((∏ l : Fin m, Real.exp (t * A k l * p l * (y l - 1))) *
            ∑ l : Fin m, A k l * p l * (y l - 1))
        = -(Real.exp (-x k) * ∏ l : Fin m, Real.exp (t * A k l * p l * (y l - 1))) *
            ∑ l : Fin m, A k l * p l * (y l - 1) := by ring
      _ = -y k * ∑ l : Fin m, A k l * p l * (y l - 1) := by rw [hyk k]
  · by_cases hkj : k = j
    · subst hkj
      have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (-r)) (Real.exp (-x k) * (-1)) (x k) := by
        simpa using (hasDerivAt_id' (x k)).neg.exp
      have hfn : (fun r : ℝ ↦ coagImplicitMap A p ((t, Function.update x k r), y) k) =
          fun r : ℝ ↦
            y k - Real.exp (-r) * ∏ l : Fin m, Real.exp (t * A k l * p l * (y l - 1)) := by
        ext r; simp [coagImplicitMap]
      rw [hfn]
      have hd : HasDerivAt
          (fun r : ℝ ↦
            y k - Real.exp (-r) * ∏ l : Fin m, Real.exp (t * A k l * p l * (y l - 1)))
          _ (x k) :=
        (hasDerivAt_const (x k) (y k)).sub
          (hexp.mul_const (∏ l : Fin m, Real.exp (t * A k l * p l * (y l - 1))))
      refine hd.congr_deriv ?_
      simp only [↓reduceIte]
      linarith [hyk k]
    · have hfn : (fun r : ℝ ↦ coagImplicitMap A p ((t, Function.update x j r), y) k) =
          fun _ ↦ coagImplicitMap A p ((t, x), y) k := by
        ext r; simp [coagImplicitMap, Function.update_of_ne hkj]
      rw [hfn]
      simp only [hkj, ↓reduceIte]
      exact hasDerivAt_const (x j) _
  · have hfn : (fun r : ℝ ↦ coagImplicitMap A p ((t, x), Function.update y l r) k) =
        fun r : ℝ ↦ Function.update y l r k -
          (Real.exp (-x k) *
            ∏ r' ∈ Finset.univ.erase l, Real.exp (t * A k r' * p r' * (y r' - 1))) *
            Real.exp (t * A k l * p l * (r - 1)) := by
      ext r
      dsimp only [coagImplicitMap]
      congr 1
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l), Function.update_self]
      have herase : ∏ r' ∈ Finset.univ.erase l,
          Real.exp (t * A k r' * p r' * (Function.update y l r r' - 1)) =
          ∏ r' ∈ Finset.univ.erase l, Real.exp (t * A k r' * p r' * (y r' - 1)) := by
        refine Finset.prod_congr rfl fun r' hr' ↦ ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hr')]
      rw [herase]
      ring
    rw [hfn]
    have hupd_d : HasDerivAt (fun r : ℝ ↦ Function.update y l r k)
        (if k = l then (1 : ℝ) else 0) (y l) := by
      simpa [Pi.single_apply, eq_comm] using (hasDerivAt_pi.mp (hasDerivAt_update y l)) k
    have hexp_d : HasDerivAt (fun r : ℝ ↦ Real.exp (t * A k l * p l * (r - 1)))
        (Real.exp (t * A k l * p l * (y l - 1)) * (t * A k l * p l)) (y l) := by
      have hlin : HasDerivAt (fun r : ℝ ↦ t * A k l * p l * (r - 1))
          (t * A k l * p l * (1 - 0)) (y l) :=
        ((hasDerivAt_id' (y l)).sub (hasDerivAt_const (y l) 1)).const_mul _
      simpa using hlin.exp
    have hd : HasDerivAt
        (fun r : ℝ ↦ Function.update y l r k -
          (Real.exp (-x k) *
            ∏ r' ∈ Finset.univ.erase l, Real.exp (t * A k r' * p r' * (y r' - 1))) *
            Real.exp (t * A k l * p l * (r - 1)))
        _ (y l) :=
      hupd_d.sub (hexp_d.const_mul
        (Real.exp (-x k) *
          ∏ r' ∈ Finset.univ.erase l, Real.exp (t * A k r' * p r' * (y r' - 1))))
    refine hd.congr_deriv ?_
    have hprod_full : Real.exp (-x k) *
        (∏ r' ∈ Finset.univ.erase l, Real.exp (t * A k r' * p r' * (y r' - 1))) *
        Real.exp (t * A k l * p l * (y l - 1)) = y k := by
      calc
        Real.exp (-x k) *
            (∏ r' ∈ Finset.univ.erase l, Real.exp (t * A k r' * p r' * (y r' - 1))) *
            Real.exp (t * A k l * p l * (y l - 1))
          = Real.exp (-x k) * (Real.exp (t * A k l * p l * (y l - 1)) *
              ∏ r' ∈ Finset.univ.erase l, Real.exp (t * A k r' * p r' * (y r' - 1))) := by ring
        _ = Real.exp (-x k) * ∏ r' : Fin m, Real.exp (t * A k r' * p r' * (y r' - 1)) := by
              rw [Finset.mul_prod_erase Finset.univ
                (fun r' ↦ Real.exp (t * A k r' * p r' * (y r' - 1))) (Finset.mem_univ l)]
        _ = y k := hyk k
    simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.diagonal_mul, Matrix.smul_apply,
      Matrix.mul_diagonal, smul_eq_mul]
    calc
      (if k = l then (1 : ℝ) else 0) -
          Real.exp (-x k) *
            (∏ r' ∈ Finset.univ.erase l, Real.exp (t * A k r' * p r' * (y r' - 1))) *
            (Real.exp (t * A k l * p l * (y l - 1)) * (t * A k l * p l))
        = (if k = l then (1 : ℝ) else 0) -
            (Real.exp (-x k) *
              (∏ r' ∈ Finset.univ.erase l, Real.exp (t * A k r' * p r' * (y r' - 1))) *
              Real.exp (t * A k l * p l * (y l - 1))) * (t * A k l * p l) := by ring
      _ = (if k = l then (1 : ℝ) else 0) - y k * (t * (A k l * p l)) := by
            rw [hprod_full]; ring

private lemma coagProgenyPGF_mem_Icc {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} {p : Fin m → ℝ}
    {t : ℝ} (k : Fin m) {s : Fin m → ℝ} (hs : ∀ j : Fin m, s j ∈ Set.Icc (0 : ℝ) 1) :
    coagProgenyPGF A p t k s ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨?_, ?_⟩
  · rw [coagProgenyPGF_def, multitypeProgenyPGF_def]
    exact tsum_nonneg fun n ↦ mul_nonneg measureReal_nonneg
      (Finset.prod_nonneg fun l _ ↦ pow_nonneg (hs l).1 _)
  · calc
      coagProgenyPGF A p t k s
        ≤ ∑' n : Fin m → ℕ, multitypeProgenyProb (coagOffspringPMF A p t) k n := by
            rw [coagProgenyPGF_def, multitypeProgenyPGF_def]
            refine (summable_multitypeProgenyPGF (coagOffspringPMF A p t) k (fun l ↦ by
              rw [abs_of_nonneg (hs l).1]; exact (hs l).2)).tsum_le_tsum
              (fun n ↦ mul_le_of_le_one_right measureReal_nonneg
                (Finset.prod_le_one₀ (fun l _ ↦ pow_nonneg (hs l).1 _)
                  fun l _ ↦ pow_le_one₀ (hs l).1 (hs l).2)) ?_
            exact (summable_multitypeProgenyPGF (coagOffspringPMF A p t) k
              (s := fun _ ↦ (1 : ℝ)) (fun _ ↦ by norm_num)).congr fun n ↦ by simp
      _ = multitypeExtinctionProb (coagOffspringPMF A p t) k :=
            tsum_multitypeProgenyProb_eq_extinctionProb _ k
      _ ≤ 1 := measureReal_le_one

private lemma det_one_sub_diag_smul_ne_zero {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} {p : Fin m → ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hp : ∀ i, 0 ≤ p i) {t : ℝ} (ht0 : 0 ≤ t)
    (htc : t < criticalGelationTime A p) {w : Fin m → ℝ} (hw0 : ∀ i, 0 ≤ w i)
    (hw1 : ∀ i, w i ≤ 1) :
    (1 - Matrix.diagonal w * (t • (A * Matrix.diagonal p))).det ≠ 0 := by
  classical
  let AP : Matrix (Fin m) (Fin m) ℝ := A * Matrix.diagonal p
  have hAP_nn : ∀ i j, 0 ≤ AP i j := fun i j ↦ by
    simp only [AP, Matrix.mul_diagonal]
    exact mul_nonneg (hA i j) (hp j)
  let M : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal w * (t • AP)
  have hM_nn : ∀ i j, 0 ≤ M i j := fun i j ↦ by
    simp only [M, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul]
    exact mul_nonneg (hw0 i) (mul_nonneg ht0 (hAP_nn i j))
  have hM_le : ∀ i j, M i j ≤ (t • AP) i j := fun i j ↦ by
    simp only [M, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul]
    exact mul_le_of_le_one_left (mul_nonneg ht0 (hAP_nn i j)) (hw1 i)
  have hperron_lt : Matrix.perronRoot M < 1 := by
    calc
      Matrix.perronRoot M ≤ Matrix.perronRoot (t • AP) :=
        Matrix.perronRoot_mono_of_nonneg hM_nn hM_le
      _ = t * Matrix.perronRoot AP := Matrix.perronRoot_smul_of_nonneg ht0 AP
      _ < 1 := by
        by_cases hρ0 : Matrix.perronRoot AP = 0
        · simp [hρ0]
        · have hρ_pos : 0 < Matrix.perronRoot AP :=
            lt_of_le_of_ne (Matrix.perronRoot_nonneg AP) (Ne.symm hρ0)
          rw [criticalGelationTime_def] at htc
          calc
            t * Matrix.perronRoot AP
              < (Matrix.perronRoot AP)⁻¹ * Matrix.perronRoot AP :=
                mul_lt_mul_of_pos_right htc hρ_pos
            _ = 1 := inv_mul_cancel₀ hρ_pos.ne'
  exact Matrix.det_one_sub_ne_zero_of_perronRoot_lt_one hperron_lt

private lemma exp_le_one_add_add_two_sq {z : ℝ} (hz1 : z ≤ 1 / 2) :
    Real.exp z ≤ 1 + z + 2 * z ^ 2 := by
  have hneg : 1 - z ≤ Real.exp (-z) := by linarith [Real.add_one_le_exp (-z)]
  have hmul : Real.exp z * (1 - z) ≤ 1 := by
    calc
      Real.exp z * (1 - z) ≤ Real.exp z * Real.exp (-z) :=
        mul_le_mul_of_nonneg_left hneg (Real.exp_pos z).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h1z : 0 < 1 - z := by linarith
  have hpoly : 1 ≤ (1 + z + 2 * z ^ 2) * (1 - z) := by
    nlinarith [mul_nonneg (sq_nonneg z) (by linarith : 0 ≤ 1 - 2 * z)]
  exact le_of_mul_le_mul_right (hmul.trans hpoly) h1z

private lemma exists_neumann_majorant {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM_nn : ∀ i j, 0 ≤ M i j) (hM_lt : Matrix.perronRoot M < 1) :
    ∃ v : Fin m → ℝ, (∀ i : Fin m, 1 ≤ v i) ∧
      ∀ i : Fin m, ∑ l : Fin m, M i l * v l = v i - 1 := by
  obtain ⟨C, _, ρ, hρ_mem, hpow_le⟩ := Matrix.exists_norm_pow_le_of_perronRoot_lt hM_lt
  have hpow_nn : ∀ (k : ℕ) (i j : Fin m), 0 ≤ (M ^ k) i j := by
    intro k
    induction k with
    | zero =>
      intro i j
      simp only [pow_zero, Matrix.one_apply]
      split_ifs <;> norm_num
    | succ k ih =>
      intro i j
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun l _ ↦ mul_nonneg (ih i l) (hM_nn l j)
  have hsum_row : ∀ i : Fin m, Summable (fun k : ℕ ↦ ∑ j : Fin m, (M ^ k) i j) := by
    intro i
    refine ((summable_geometric_of_lt_one hρ_mem.1.le hρ_mem.2).mul_left
      ((m : ℝ) * C)).of_nonneg_of_le
      (fun k ↦ Finset.sum_nonneg fun j _ ↦ hpow_nn k i j) fun k ↦ ?_
    calc
      ∑ j : Fin m, (M ^ k) i j ≤ ∑ _j : Fin m, C * ρ ^ k :=
        Finset.sum_le_sum fun j _ ↦ (le_abs_self _).trans (hpow_le k i j)
      _ = (m : ℝ) * C * ρ ^ k := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
  let v : Fin m → ℝ := fun i ↦ ∑' k : ℕ, ∑ j : Fin m, (M ^ k) i j
  refine ⟨v, fun i ↦ ?_, fun i ↦ ?_⟩
  · have h0 : (1 : ℝ) = ∑ j : Fin m, (M ^ 0) i j := by
      simp [pow_zero, Matrix.one_apply]
    rw [h0]
    exact (hsum_row i).le_tsum 0 fun k _ ↦ Finset.sum_nonneg fun j _ ↦ hpow_nn k i j
  · have hsplit := (hsum_row i).tsum_eq_zero_add
    have h0 : (∑ j : Fin m, (M ^ 0) i j) = 1 := by simp [pow_zero, Matrix.one_apply]
    have htail : (∑' k : ℕ, ∑ j : Fin m, (M ^ (k + 1)) i j) = ∑ l : Fin m, M i l * v l := by
      have hterm : ∀ k : ℕ, (∑ j : Fin m, (M ^ (k + 1)) i j) =
          ∑ l : Fin m, M i l * ∑ j : Fin m, (M ^ k) l j := by
        intro k
        simp_rw [pow_succ', Matrix.mul_apply]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [← Finset.mul_sum]
      simp_rw [hterm]
      rw [Summable.tsum_finsetSum fun l _ ↦ (hsum_row l).mul_left (M i l)]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      exact (hsum_row l).tsum_mul_left (M i l)
    dsimp only [v]
    linarith

private lemma eventually_coagImplicitMap_eq_zero {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    {p : Fin m → ℝ} (hA : ∀ i j, 0 ≤ A i j) (hp : ∀ i, 0 ≤ p i)
    {t₀ t₁ : ℝ} (ht₀ : 0 < t₀) (ht₀_lt : t₀ < t₁) (ht₁_lt : t₁ < criticalGelationTime A p)
    {x₀ : Fin m → ℝ} (hx₀ : ∀ j : Fin m, 0 ≤ x₀ j) {r₁ δ : ℝ}
    (hr₁ : 1 < r₁) (hδ : 0 < δ) :
    ∀ᶠ q : ℝ × (Fin m → ℝ) in 𝓝 (t₀, x₀),
      0 < q.1 ∧ q.1 ≤ (t₀ + t₁) / 2 ∧ (∀ k : Fin m, Real.exp (-q.2 k) ≤ r₁) ∧
      coagImplicitMap A p
        (q, fun k ↦ coagProgenyPGF A p q.1 k (fun j ↦ Real.exp (-q.2 j))) = 0 ∧
      (∀ k : Fin m, coagProgenyPGF A p q.1 k (fun j ↦ Real.exp (-q.2 j)) ≤ 1 + δ) := by
  have ht₁_pos : 0 < t₁ := lt_trans ht₀ ht₀_lt
  let M₁ : Matrix (Fin m) (Fin m) ℝ := t₁ • (A * Matrix.diagonal p)
  have hM₁_nn : ∀ i l, 0 ≤ M₁ i l := fun i l ↦ by
    simp only [M₁, Matrix.smul_apply, Matrix.mul_diagonal, smul_eq_mul]
    exact mul_nonneg ht₁_pos.le (mul_nonneg (hA i l) (hp l))
  have hM₁_lt : Matrix.perronRoot M₁ < 1 := by
    rw [Matrix.perronRoot_smul_of_nonneg ht₁_pos.le]
    by_cases hρ0 : Matrix.perronRoot (A * Matrix.diagonal p) = 0
    · simp [hρ0]
    · have hρ_pos : 0 < Matrix.perronRoot (A * Matrix.diagonal p) :=
        lt_of_le_of_ne (Matrix.perronRoot_nonneg _) (Ne.symm hρ0)
      rw [criticalGelationTime_def] at ht₁_lt
      calc
        t₁ * Matrix.perronRoot (A * Matrix.diagonal p)
          < (Matrix.perronRoot (A * Matrix.diagonal p))⁻¹ *
              Matrix.perronRoot (A * Matrix.diagonal p) :=
            mul_lt_mul_of_pos_right ht₁_lt hρ_pos
        _ = 1 := inv_mul_cancel₀ hρ_pos.ne'
  obtain ⟨v, hv_ge1, hv_eq⟩ := exists_neumann_majorant hM₁_nn hM₁_lt
  let V : ℝ := (∑ i : Fin m, v i) + 1
  have hv_nn : ∀ i : Fin m, 0 ≤ v i := fun i ↦ by linarith [hv_ge1 i]
  have hV_ge1 : 1 ≤ V := by
    have hsum_nn : 0 ≤ ∑ i : Fin m, v i := Finset.sum_nonneg fun i _ ↦ hv_nn i
    dsimp only [V]
    linarith
  have hv_le_V : ∀ i : Fin m, v i ≤ V := fun i ↦ by
    have hi : v i ≤ ∑ j : Fin m, v j :=
      Finset.single_le_sum (fun j _ ↦ hv_nn j) (Finset.mem_univ i)
    dsimp only [V]
    linarith
  let η : ℝ := min (1 / (8 * V ^ 2)) (δ / V)
  have hη_pos : 0 < η := lt_min (by positivity) (div_pos hδ (by linarith))
  have hη_sq : η ≤ 1 / (8 * V ^ 2) := min_le_left _ _
  have hη_δ : η ≤ δ / V := min_le_right _ _
  have hη_le_one : η ≤ 1 / 8 := by
    have hVsq : 1 ≤ V ^ 2 := by nlinarith
    have h1 : 1 / (8 * V ^ 2) ≤ 1 / 8 :=
      div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
    exact hη_sq.trans h1
  have hηV_le : η * V ≤ 1 / 8 := by
    have h1 : η * V ≤ (1 / (8 * V ^ 2)) * V := mul_le_mul_of_nonneg_right hη_sq (by linarith)
    have h2 : (1 / (8 * V ^ 2)) * V = 1 / (8 * V) := by
      have hV0 : V ≠ 0 := by linarith
      field_simp [hV0]
    have h3 : 1 / (8 * V) ≤ 1 / 8 :=
      div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
    linarith
  let yMaj : Fin m → ℝ := fun k ↦ 1 + η * v k
  have hyMaj_nn : ∀ k : Fin m, 0 ≤ yMaj k := fun k ↦ by
    have := mul_nonneg hη_pos.le (hv_nn k)
    dsimp only [yMaj]; linarith
  have hyMaj_ub : ∀ k : Fin m, yMaj k ≤ 1 + δ := fun k ↦ by
    have h1 : η * v k ≤ η * V := mul_le_mul_of_nonneg_left (hv_le_V k) hη_pos.le
    have h2 : η * V ≤ δ := (le_div_iff₀ (by linarith : 0 < V)).mp hη_δ
    dsimp only [yMaj]; linarith
  let r₀ : ℝ := min r₁ (1 + η / 8)
  have hr₀_gt1 : 1 < r₀ := lt_min hr₁ (by linarith)
  have hr₀_le_r₁ : r₀ ≤ r₁ := min_le_left _ _
  have hr₀_le_eta : r₀ ≤ 1 + η / 8 := min_le_right _ _
  have hev_t_pos : ∀ᶠ q : ℝ × (Fin m → ℝ) in 𝓝 (t₀, x₀), 0 < q.1 :=
    continuous_fst.continuousAt.tendsto.eventually (Ioi_mem_nhds ht₀)
  have hev_t_ub : ∀ᶠ q : ℝ × (Fin m → ℝ) in 𝓝 (t₀, x₀), q.1 ≤ (t₀ + t₁) / 2 :=
    continuous_fst.continuousAt.tendsto.eventually (Iic_mem_nhds (by linarith))
  have hev_exp_ub : ∀ᶠ q : ℝ × (Fin m → ℝ) in 𝓝 (t₀, x₀),
      ∀ j : Fin m, Real.exp (-q.2 j) ≤ r₀ := by
    rw [eventually_all]
    intro j
    have hlim : Tendsto (fun q : ℝ × (Fin m → ℝ) ↦ Real.exp (-q.2 j))
        (𝓝 (t₀, x₀)) (𝓝 (Real.exp (-x₀ j))) :=
      (Real.continuous_exp.comp
        ((continuous_apply j).comp continuous_snd).neg).continuousAt.tendsto
    have hx0_lt : Real.exp (-x₀ j) < r₀ :=
      lt_of_le_of_lt (Real.exp_le_one_iff.mpr (by linarith [hx₀ j])) hr₀_gt1
    exact hlim.eventually (Iic_mem_nhds hx0_lt)
  filter_upwards [hev_t_pos, hev_t_ub, hev_exp_ub] with q hqt0 hqtu hqexp
  have hqt₁ : q.1 ≤ t₁ := hqtu.trans (by linarith)
  let s : Fin m → ℝ := fun j ↦ Real.exp (-q.2 j)
  have hmaj : ∀ i : Fin m,
      s i * ∏ l : Fin m, Real.exp (q.1 * A i l * p l * (yMaj l - 1)) ≤ yMaj i := by
    intro i
    let z : ℝ := ∑ l : Fin m, q.1 * A i l * p l * (yMaj l - 1)
    have hz_nn : 0 ≤ z := Finset.sum_nonneg fun l _ ↦ by
      have hyl : 0 ≤ yMaj l - 1 := by
        dsimp only [yMaj]; linarith [mul_nonneg hη_pos.le (hv_nn l)]
      exact mul_nonneg (mul_nonneg (mul_nonneg hqt0.le (hA i l)) (hp l)) hyl
    have hz_le : z ≤ η * (v i - 1) := by
      calc
        z ≤ ∑ l : Fin m, t₁ * A i l * p l * (yMaj l - 1) := by
            refine Finset.sum_le_sum fun l _ ↦ ?_
            have hyl : 0 ≤ yMaj l - 1 := by
              dsimp only [yMaj]; linarith [mul_nonneg hη_pos.le (hv_nn l)]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hqt₁ (hA i l)) (hp l)) hyl
        _ = η * ∑ l : Fin m, M₁ i l * v l := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            simp only [yMaj, M₁, Matrix.smul_apply, Matrix.mul_diagonal, smul_eq_mul]
            ring
        _ = η * (v i - 1) := by rw [hv_eq i]
    have hηu_le : η * (v i - 1) ≤ η * V :=
      mul_le_mul_of_nonneg_left (by linarith [hv_le_V i]) hη_pos.le
    have hz_half : z ≤ 1 / 2 := by linarith
    have hexp_z : Real.exp z ≤ 1 + η * (v i - 1) + η / 4 := by
      have h1 := exp_le_one_add_add_two_sq hz_half
      have hsq : z ^ 2 ≤ (η * V) ^ 2 :=
        sq_le_sq' (by linarith) (hz_le.trans hηu_le)
      have hVsq : η * V ^ 2 ≤ 1 / 8 := by
        have hVne : V ≠ 0 := by linarith
        calc
          η * V ^ 2 ≤ (1 / (8 * V ^ 2)) * V ^ 2 := mul_le_mul_of_nonneg_right hη_sq (sq_nonneg V)
          _ = 1 / 8 := by field_simp [hVne]
      have h2 : 2 * z ^ 2 ≤ η / 4 := by
        calc
          2 * z ^ 2 ≤ 2 * (η * V) ^ 2 := by linarith
          _ = 2 * η * (η * V ^ 2) := by ring
          _ ≤ 2 * η * (1 / 8) := mul_le_mul_of_nonneg_left hVsq (by linarith)
          _ = η / 4 := by ring
      linarith
    have hprod_eq :
        (∏ l : Fin m, Real.exp (q.1 * A i l * p l * (yMaj l - 1))) = Real.exp z := by
      rw [← Real.exp_sum]
    rw [hprod_eq]
    have hsi_le : s i ≤ 1 + η / 8 := (hqexp i).trans hr₀_le_eta
    have hexp_pos : 0 ≤ Real.exp z := (Real.exp_pos z).le
    have hηu_nn : 0 ≤ η * (v i - 1) := mul_nonneg hη_pos.le (by linarith [hv_ge1 i])
    have hηu_eig : η * (v i - 1) ≤ 1 / 8 := by linarith
    have hrhs_le : (1 + η / 8) * (1 + η * (v i - 1) + η / 4) ≤ yMaj i := by
      have hcross : η * (η * (v i - 1)) ≤ η * (1 / 8) :=
        mul_le_mul_of_nonneg_left hηu_eig hη_pos.le
      have hsq_eta : η ^ 2 ≤ η * (1 / 8) := by nlinarith
      dsimp only [yMaj]
      linarith
    calc
      s i * Real.exp z ≤ (1 + η / 8) * (1 + η * (v i - 1) + η / 4) :=
        mul_le_mul hsi_le hexp_z hexp_pos (by linarith)
      _ ≤ yMaj i := hrhs_le
  have hsum_all : ∀ j : Fin m,
      Summable (fun n : Fin m → ℕ ↦ coagProgenyProb A p q.1 j n * ∏ l : Fin m, s l ^ n l) ∧
        coagProgenyPGF A p q.1 j s ≤ yMaj j :=
    fun j ↦ summable_coagProgenyProb_of_majorant hqt0.le hA hp
      (fun l ↦ (Real.exp_pos _).le) hyMaj_nn hmaj j
  refine ⟨hqt0, hqtu, fun k ↦ (hqexp k).trans hr₀_le_r₁, ?_,
    fun k ↦ (hsum_all k).2.trans (hyMaj_ub k)⟩
  ext k
  simp only [coagImplicitMap, Pi.zero_apply]
  rw [coagProgenyPGF_eq_mul_prod_of_summable hqt0.le hA hp k
    (fun l ↦ (Real.exp_pos _).le) (fun j ↦ (hsum_all j).1)]
  ring

/-- Local equality between $\mathbf{g}(t, \mathbf{x}) = (G_{\mathbf{T}^{(1)}}(e^{-\mathbf{x}}),
\ldots, G_{\mathbf{T}^{(m)}}(e^{-\mathbf{x}}))$ and a $C^\infty$ implicit-function branch near any
$(t_0, \mathbf{x}_0) \in (0, T_c) \times [0, \infty)^m$. -/
theorem eventually_eq_contDiffAt_coagProgenyVec {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    {p : Fin m → ℝ} (hA : ∀ i j, 0 ≤ A i j) (hp : ∀ i, 0 ≤ p i)
    {t₀ : ℝ} {x₀ : Fin m → ℝ}
    (ht₀ : t₀ ∈ Set.Ioo 0 (criticalGelationTime A p))
    (hx₀ : ∀ j : Fin m, 0 ≤ x₀ j) :
    ∃ gTil : ℝ × (Fin m → ℝ) → Fin m → ℝ,
      ContDiffAt ℝ ⊤ gTil (t₀, x₀) ∧
      (∀ᶠ q in 𝓝 (t₀, x₀),
        (fun k ↦ coagProgenyPGF A p q.1 k (fun j ↦ Real.exp (-q.2 j))) = gTil q) := by
  classical
  let g : ℝ × (Fin m → ℝ) → Fin m → ℝ := fun q k ↦
    coagProgenyPGF A p q.1 k (fun j ↦ Real.exp (-q.2 j))
  have hs_mem : ∀ x : Fin m → ℝ, (∀ j, 0 ≤ x j) →
      ∀ j : Fin m, Real.exp (-x j) ∈ Set.Icc (0 : ℝ) 1 := fun x hx j ↦
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith [hx j])⟩
  have hg_zero : ∀ q : ℝ × (Fin m → ℝ), 0 ≤ q.1 → (∀ j, 0 ≤ q.2 j) →
      coagImplicitMap A p (q, g q) = 0 := by
    intro q hq1 hq2
    ext k
    simp only [coagImplicitMap, g, Pi.zero_apply]
    rw [coagProgenyPGF_eq_mul_prod hq1 hA hp k (hs_mem q.2 hq2)]
    ring
  have hg_Icc : ∀ q : ℝ × (Fin m → ℝ), (∀ j, 0 ≤ q.2 j) →
      ∀ k : Fin m, g q k ∈ Set.Icc (0 : ℝ) 1 := fun q hq2 k ↦
    coagProgenyPGF_mem_Icc k (hs_mem q.2 hq2)
  let Dy₀ : Matrix (Fin m) (Fin m) ℝ :=
    1 - Matrix.diagonal (g (t₀, x₀)) * (t₀ • (A * Matrix.diagonal p))
  have hdet₀ : Dy₀.det ≠ 0 :=
    det_one_sub_diag_smul_ne_zero hA hp ht₀.1.le ht₀.2
      (fun k ↦ (hg_Icc (t₀, x₀) hx₀ k).1)
      (fun k ↦ (hg_Icc (t₀, x₀) hx₀ k).2)
  have hF_diff : Differentiable ℝ (coagImplicitMap A p) :=
    (contDiff_coagImplicitMap A p).differentiable (by simp)
  let Ly := (fderiv ℝ (coagImplicitMap A p) ((t₀, x₀), g (t₀, x₀))).comp
    (ContinuousLinearMap.inr ℝ (ℝ × (Fin m → ℝ)) (Fin m → ℝ))
  have hLy_apply : ∀ v : Fin m → ℝ, Ly v = Dy₀ *ᵥ v := by
    intro v
    ext k
    have hFy : HasFDerivAt (fun y : Fin m → ℝ ↦ coagImplicitMap A p ((t₀, x₀), y))
        Ly (g (t₀, x₀)) :=
      (hF_diff ((t₀, x₀), g (t₀, x₀))).hasFDerivAt.comp (g (t₀, x₀))
        ((hasFDerivAt_const (t₀, x₀) (g (t₀, x₀))).prodMk (hasFDerivAt_id _))
    have hL_y : ∀ l : Fin m, Ly (Pi.single l 1) k = Dy₀ k l := by
      intro l
      have hc := hFy.comp_hasDerivAt_of_eq (g (t₀, x₀) l)
        (hasDerivAt_update (g (t₀, x₀)) l) (by simp)
      have hck : HasDerivAt
          (fun r : ℝ ↦ coagImplicitMap A p ((t₀, x₀), Function.update (g (t₀, x₀)) l r) k)
          (Ly (Pi.single l 1) k) (g (t₀, x₀) l) :=
        (hasDerivAt_pi.mp hc) k
      exact hck.unique ((coagImplicitMap_partials A p t₀ x₀ (g (t₀, x₀))
        (hg_zero (t₀, x₀) ht₀.1.le hx₀)).2.2 k l)
    have hv_sum : v = ∑ l : Fin m, v l • Pi.single l 1 := by
      ext l'; simp [Pi.single_apply]
    calc
      Ly v k = Ly (∑ l : Fin m, v l • Pi.single l 1) k := by rw [← hv_sum]
      _ = ∑ l : Fin m, v l * Ly (Pi.single l 1) k := by
          simp [map_sum, map_smul, Finset.sum_apply, smul_eq_mul]
      _ = (Dy₀ *ᵥ v) k := by
          simp_rw [hL_y]
          simp [Matrix.mulVec, dotProduct, mul_comm]
  let LyInv : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) :=
    (Matrix.toLin' Dy₀⁻¹).toContinuousLinearMap
  have hunit₀ : IsUnit Dy₀.det := isUnit_iff_ne_zero.mpr hdet₀
  have hLy_inv : Ly.IsInvertible := by
    refine ContinuousLinearMap.IsInvertible.of_inverse (g := LyInv) ?_ ?_
    · ext v k
      have hv : (Ly ∘L LyInv) v = v := by
        simp only [ContinuousLinearMap.comp_apply, hLy_apply, LyInv,
          LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, Matrix.mulVec_mulVec,
          Matrix.mul_nonsing_inv _ hunit₀, Matrix.one_mulVec]
      exact congrFun hv k
    · ext v k
      have hv : (LyInv ∘L Ly) v = v := by
        simp only [ContinuousLinearMap.comp_apply, hLy_apply, LyInv,
          LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, Matrix.mulVec_mulVec,
          Matrix.nonsing_inv_mul _ hunit₀, Matrix.one_mulVec]
      exact congrFun hv k
  have hcdf : ContDiffAt ℝ ⊤ (coagImplicitMap A p) ((t₀, x₀), g (t₀, x₀)) :=
    (contDiff_coagImplicitMap A p).contDiffAt
  let gTil : ℝ × (Fin m → ℝ) → Fin m → ℝ := hcdf.implicitFunction (by simp) hLy_inv
  have hgTil_self : gTil (t₀, x₀) = g (t₀, x₀) :=
    hcdf.implicitFunction_apply_self (by simp) hLy_inv
  have hgTil_eq0 : ∀ᶠ q in 𝓝 (t₀, x₀), coagImplicitMap A p (q, gTil q) = 0 := by
    filter_upwards [hcdf.eventually_apply_implicitFunction (by simp) hLy_inv] with q hq
    rw [hq, hg_zero (t₀, x₀) ht₀.1.le hx₀]
  have hgTil_smooth : ContDiffAt ℝ ⊤ gTil (t₀, x₀) :=
    hcdf.contDiffAt_implicitFunction (by simp) hLy_inv
  refine ⟨gTil, hgTil_smooth, ?_⟩
  let t₁ : ℝ := (t₀ + criticalGelationTime A p) / 2
  have ht₁_gt : t₀ < t₁ := by dsimp only [t₁]; linarith [ht₀.2]
  have ht₁_lt : t₁ < criticalGelationTime A p := by dsimp only [t₁]; linarith [ht₀.2]
  have ht₁_pos : 0 < t₁ := lt_trans ht₀.1 ht₁_gt
  let B : ℝ := (∑ k : Fin m, ∑ r : Fin m, A k r * p r) + 1
  have hB_pos : 0 < B := by
    have hnn : 0 ≤ ∑ k : Fin m, ∑ r : Fin m, A k r * p r :=
      Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun r _ ↦ mul_nonneg (hA k r) (hp r)
    dsimp only [B]; linarith
  have hratio_gt1 : 1 < t₁ / ((t₀ + t₁) / 2) := by
    rw [one_lt_div (by linarith [ht₀.1, ht₁_pos])]
    linarith
  let r₁ : ℝ := Real.sqrt (t₁ / ((t₀ + t₁) / 2))
  have hr₁_gt1 : 1 < r₁ := Real.lt_sqrt_of_sq_lt (by simpa using hratio_gt1)
  have hr₁_pos : 0 < r₁ := zero_lt_one.trans hr₁_gt1
  let δ : ℝ := Real.log r₁ / (t₁ * B)
  have hδ_pos : 0 < δ := div_pos (Real.log_pos hr₁_gt1) (mul_pos ht₁_pos hB_pos)
  have hev_maj := eventually_coagImplicitMap_eq_zero hA hp ht₀.1 ht₁_gt ht₁_lt hx₀ hr₁_gt1 hδ_pos
  have hev_gTil_ub :
      ∀ᶠ q : ℝ × (Fin m → ℝ) in 𝓝 (t₀, x₀), ∀ r : Fin m, gTil q r ≤ 1 + δ := by
    rw [eventually_all]
    intro r
    have hlim : Tendsto (fun q ↦ gTil q r) (𝓝 (t₀, x₀)) (𝓝 (g (t₀, x₀) r)) := by
      rw [← hgTil_self]
      exact ((continuous_apply r).continuousAt.comp hgTil_smooth.continuousAt).tendsto
    exact hlim.eventually (Iic_mem_nhds (lt_of_le_of_lt
      (hg_Icc (t₀, x₀) hx₀ r).2 (lt_add_of_pos_right 1 hδ_pos)))
  filter_upwards [hgTil_eq0, hev_maj, hev_gTil_ub] with q hq0 hqmaj hqgTil
  rcases hqmaj with ⟨hqt0, hqtu, hqexp, hy0, hqy_ub⟩
  ext k
  let y := g q
  let z := gTil q
  have hFTC : ∀ k' : Fin m,
      ∑ l : Fin m,
        ((if k' = l then (1 : ℝ) else 0) -
          (∫ θ in (0 : ℝ)..1, Real.exp (-q.2 k') *
            ∏ r : Fin m, Real.exp (q.1 * A k' r * p r *
              (y r + θ * (z r - y r) - 1))) *
          (q.1 * A k' l * p l)) * (z l - y l) = 0 := by
    intro k'
    let η : ℝ → ℝ := fun θ ↦ Real.exp (-q.2 k') *
      ∏ r : Fin m, Real.exp (q.1 * A k' r * p r * (y r + θ * (z r - y r) - 1))
    let φ : ℝ → ℝ := fun θ ↦ coagImplicitMap A p (q, fun r ↦ y r + θ * (z r - y r)) k'
    have hφ_deriv : ∀ θ : ℝ,
        HasDerivAt φ (∑ l : Fin m,
          ((if k' = l then (1 : ℝ) else 0) - η θ * (q.1 * A k' l * p l)) * (z l - y l)) θ := by
      intro θ
      have hprod : HasDerivAt
          (fun θ : ℝ ↦ ∏ r : Fin m, Real.exp (q.1 * A k' r * p r * (y r + θ * (z r - y r) - 1)))
          ((∏ r : Fin m, Real.exp (q.1 * A k' r * p r * (y r + θ * (z r - y r) - 1))) *
            ∑ l : Fin m, q.1 * A k' l * p l * (z l - y l)) θ := by
        have hd1 := HasDerivAt.fun_finsetProd (u := (Finset.univ : Finset (Fin m)))
          (f := fun r (θ : ℝ) ↦ Real.exp (q.1 * A k' r * p r * (y r + θ * (z r - y r) - 1)))
          (f' := fun r ↦ Real.exp (q.1 * A k' r * p r * (y r + θ * (z r - y r) - 1)) *
            (q.1 * A k' r * p r * (z r - y r)))
          fun r _ ↦ by
            have hlin : HasDerivAt (fun θ : ℝ ↦ q.1 * A k' r * p r * (y r + θ * (z r - y r) - 1))
                (q.1 * A k' r * p r * (0 + 1 * (z r - y r) - 0)) θ :=
              (((hasDerivAt_const θ (y r)).add ((hasDerivAt_id' θ).mul_const _)).sub
                (hasDerivAt_const θ 1)).const_mul _
            simpa using hlin.exp
        refine hd1.congr_deriv ?_
        have hterm : ∀ l : Fin m,
            (∏ r ∈ Finset.univ.erase l,
              Real.exp (q.1 * A k' r * p r * (y r + θ * (z r - y r) - 1))) •
              (Real.exp (q.1 * A k' l * p l * (y l + θ * (z l - y l) - 1)) *
                (q.1 * A k' l * p l * (z l - y l))) =
            (∏ r : Fin m, Real.exp (q.1 * A k' r * p r * (y r + θ * (z r - y r) - 1))) *
              (q.1 * A k' l * p l * (z l - y l)) := by
          intro l
          rw [smul_eq_mul, ← Finset.mul_prod_erase Finset.univ
            (fun r ↦ Real.exp (q.1 * A k' r * p r * (y r + θ * (z r - y r) - 1)))
            (Finset.mem_univ l)]
          ring
        simp_rw [hterm, ← Finset.mul_sum]
      have hd : HasDerivAt φ _ θ :=
        ((hasDerivAt_const θ (y k')).add ((hasDerivAt_id' θ).mul_const (z k' - y k'))).sub
          (hprod.const_mul (Real.exp (-q.2 k')))
      refine hd.congr_deriv ?_
      have hη_sum : Real.exp (-q.2 k') *
          ((∏ r : Fin m, Real.exp (q.1 * A k' r * p r * (y r + θ * (z r - y r) - 1))) *
            ∑ l : Fin m, q.1 * A k' l * p l * (z l - y l)) =
          ∑ l : Fin m, η θ * (q.1 * A k' l * p l) * (z l - y l) := by
        dsimp only [η]
        rw [← mul_assoc, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ by ring
      rw [hη_sum]
      simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      linarith
    have hη_cont : Continuous η := by
      dsimp only [η]
      fun_prop
    have hφ_int : IntervalIntegrable
        (fun θ ↦ ∑ l : Fin m,
          ((if k' = l then (1 : ℝ) else 0) - η θ * (q.1 * A k' l * p l)) * (z l - y l))
        volume 0 1 :=
      (by fun_prop : Continuous _).intervalIntegrable 0 1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hφ_deriv θ) hφ_int
    have hφ0 : φ 0 = 0 := by
      have := congrFun hy0 k'
      simpa [φ, coagImplicitMap, y] using this
    have hφ1 : φ 1 = 0 := by
      have := congrFun hq0 k'
      simpa [φ, coagImplicitMap, z] using this
    rw [hφ1, hφ0, sub_zero] at hftc
    have hint_lin : (∫ θ in (0 : ℝ)..1, ∑ l : Fin m,
        ((if k' = l then (1 : ℝ) else 0) - η θ * (q.1 * A k' l * p l)) * (z l - y l)) =
        ∑ l : Fin m,
          ((if k' = l then (1 : ℝ) else 0) -
            (∫ θ in (0 : ℝ)..1, η θ) * (q.1 * A k' l * p l)) * (z l - y l) := by
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [intervalIntegral.integral_mul_const]
        congr 1
        exact (intervalIntegral.integral_sub intervalIntegrable_const
          ((by fun_prop : Continuous _).intervalIntegrable 0 1)).trans (by simp)
      · intro l _
        exact (by fun_prop : Continuous _).intervalIntegrable 0 1
    rw [hint_lin] at hftc
    exact hftc
  let c : Fin m → ℝ := fun k' ↦
    ∫ θ in (0 : ℝ)..1, Real.exp (-q.2 k') *
      ∏ r : Fin m, Real.exp (q.1 * A k' r * p r * (y r + θ * (z r - y r) - 1))
  have hc_nn : ∀ k' : Fin m, 0 ≤ c k' := fun k' ↦
    intervalIntegral.integral_nonneg zero_le_one fun θ _ ↦ by positivity
  have hc_mul_le : ∀ k' : Fin m, c k' * q.1 ≤ t₁ := by
    intro k'
    have hη_le : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
        Real.exp (-q.2 k') *
          ∏ r : Fin m, Real.exp (q.1 * A k' r * p r * (y r + θ * (z r - y r) - 1)) ≤
        t₁ / ((t₀ + t₁) / 2) := by
      intro θ hθ
      have hexp_x : Real.exp (-q.2 k') ≤ r₁ := hqexp k'
      have hprod_le : (∏ r : Fin m, Real.exp (q.1 * A k' r * p r * (y r + θ * (z r - y r) - 1))) ≤
          Real.exp (t₁ * B * δ) := by
        rw [← Real.exp_sum]
        refine Real.exp_le_exp.mpr ?_
        have hsum_r : (∑ r : Fin m, q.1 * A k' r * p r * (y r + θ * (z r - y r) - 1)) ≤
            ∑ r : Fin m, q.1 * A k' r * p r * δ := by
          refine Finset.sum_le_sum fun r _ ↦ ?_
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (mul_nonneg hqt0.le (hA k' r)) (hp r))
          have hyr : y r ≤ 1 + δ := hqy_ub r
          have hzr : z r ≤ 1 + δ := hqgTil r
          nlinarith [hθ.1, hθ.2]
        have hB_ge : ∑ r : Fin m, A k' r * p r ≤ B := by
          have hle : ∑ r : Fin m, A k' r * p r ≤ ∑ k'' : Fin m, ∑ r : Fin m, A k'' r * p r :=
            Finset.single_le_sum
              (fun k'' _ ↦ Finset.sum_nonneg fun r _ ↦ mul_nonneg (hA k'' r) (hp r))
              (Finset.mem_univ k')
          dsimp only [B]; linarith
        calc
          ∑ r : Fin m, q.1 * A k' r * p r * (y r + θ * (z r - y r) - 1)
            ≤ ∑ r : Fin m, q.1 * A k' r * p r * δ := hsum_r
          _ = q.1 * (∑ r : Fin m, A k' r * p r) * δ := by
                symm
                rw [Finset.mul_sum, Finset.sum_mul]
                refine Finset.sum_congr rfl fun r _ ↦ by ring
          _ ≤ t₁ * B * δ := by
                have hqt1 : q.1 ≤ t₁ := le_trans hqtu (by linarith)
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul hqt1 hB_ge
                    (Finset.sum_nonneg fun r _ ↦ mul_nonneg (hA k' r) (hp r)) ht₁_pos.le)
                  hδ_pos.le
      calc
        Real.exp (-q.2 k') *
            ∏ r : Fin m, Real.exp (q.1 * A k' r * p r * (y r + θ * (z r - y r) - 1))
          ≤ r₁ * Real.exp (t₁ * B * δ) :=
              mul_le_mul hexp_x hprod_le (by positivity) hr₁_pos.le
        _ = r₁ * r₁ := by
              dsimp only [δ]
              rw [mul_div_cancel₀ _ (mul_ne_zero ht₁_pos.ne' hB_pos.ne'), Real.exp_log hr₁_pos]
        _ = t₁ / ((t₀ + t₁) / 2) := by
              dsimp only [r₁]
              exact Real.mul_self_sqrt (by linarith [ht₀.1, ht₁_pos])
    have hint_le : c k' ≤ t₁ / ((t₀ + t₁) / 2) := by
      have hconst : ∫ _ in (0 : ℝ)..1, (t₁ / ((t₀ + t₁) / 2)) = t₁ / ((t₀ + t₁) / 2) := by simp
      rw [← hconst]
      refine intervalIntegral.integral_mono_on zero_le_one ?_ intervalIntegrable_const
        fun θ hθ ↦ hη_le θ hθ
      exact (by fun_prop : Continuous _).intervalIntegrable 0 1
    calc
      c k' * q.1 ≤ (t₁ / ((t₀ + t₁) / 2)) * ((t₀ + t₁) / 2) :=
        mul_le_mul hint_le hqtu hqt0.le (div_nonneg ht₁_pos.le (by linarith [ht₀.1, ht₁_pos]))
      _ = t₁ := div_mul_cancel₀ _ (by linarith [ht₀.1, ht₁_pos])
  let M : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun k' l ↦ c k' * q.1 * A k' l * p l
  have hM_nn : ∀ k' l, 0 ≤ M k' l := fun k' l ↦
    mul_nonneg (mul_nonneg (mul_nonneg (hc_nn k') hqt0.le) (hA k' l)) (hp l)
  have hM_le : ∀ k' l, M k' l ≤ (t₁ • (A * Matrix.diagonal p)) k' l := by
    intro k' l
    simp only [M, Matrix.of_apply, Matrix.smul_apply, Matrix.mul_diagonal, smul_eq_mul]
    have hAp_nn : 0 ≤ A k' l * p l := mul_nonneg (hA k' l) (hp l)
    calc
      c k' * q.1 * A k' l * p l = (c k' * q.1) * (A k' l * p l) := by ring
      _ ≤ t₁ * (A k' l * p l) := mul_le_mul_of_nonneg_right (hc_mul_le k') hAp_nn
  have hperron_lt : Matrix.perronRoot M < 1 := by
    calc
      Matrix.perronRoot M ≤ Matrix.perronRoot (t₁ • (A * Matrix.diagonal p)) :=
        Matrix.perronRoot_mono_of_nonneg hM_nn hM_le
      _ = t₁ * Matrix.perronRoot (A * Matrix.diagonal p) :=
        Matrix.perronRoot_smul_of_nonneg ht₁_pos.le (A * Matrix.diagonal p)
      _ < 1 := by
        by_cases hρ0 : Matrix.perronRoot (A * Matrix.diagonal p) = 0
        · simp [hρ0]
        · have hρ_pos : 0 < Matrix.perronRoot (A * Matrix.diagonal p) :=
            lt_of_le_of_ne (Matrix.perronRoot_nonneg (A * Matrix.diagonal p)) (Ne.symm hρ0)
          rw [criticalGelationTime_def] at ht₁_lt
          calc
            t₁ * Matrix.perronRoot (A * Matrix.diagonal p)
              < (Matrix.perronRoot (A * Matrix.diagonal p))⁻¹ *
                  Matrix.perronRoot (A * Matrix.diagonal p) :=
                mul_lt_mul_of_pos_right ht₁_lt hρ_pos
            _ = 1 := inv_mul_cancel₀ hρ_pos.ne'
  have hdet_M : (1 - M).det ≠ 0 :=
    Matrix.det_one_sub_ne_zero_of_perronRoot_lt_one hperron_lt
  have hmul_zero : (1 - M) *ᵥ (z - y) = 0 := by
    ext k'
    rw [Pi.zero_apply, ← hFTC k']
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [M, Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply, Pi.sub_apply, c]
    ring
  have hzy : z - y = 0 := by
    calc
      z - y = (1 : Matrix (Fin m) (Fin m) ℝ) *ᵥ (z - y) := by simp
      _ = ((1 - M)⁻¹ * (1 - M)) *ᵥ (z - y) := by
            rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet_M)]
      _ = (1 - M)⁻¹ *ᵥ ((1 - M) *ᵥ (z - y)) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hmul_zero, Matrix.mulVec_zero]
  exact congrFun (sub_eq_zero.mp hzy).symm k

/-- For nonnegative kernel matrix $A$ and nonnegative monodisperse masses $\mathbf{p}$, the
candidate generating-function vector $\mathbf{u}(t, \mathbf{x}) = P \mathbf{G}(t, \mathbf{x})$ is
smooth on $(0, T_c) \times [0, \infty)^m$. -/
theorem contDiffOn_coagBranchingGF {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} {p : Fin m → ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hp : ∀ i, 0 ≤ p i) :
    ContDiffOn ℝ ⊤
      (fun q : ℝ × (Fin m → ℝ) ↦ coagBranchingGF A p q.1 q.2)
      (Set.Ioo 0 (criticalGelationTime A p) ×ˢ Set.pi Set.univ fun _ ↦ Set.Ici 0) := by
  intro ⟨t₀, x₀⟩ ⟨ht₀, hx₀⟩
  obtain ⟨gTil, hgTil_smooth, hev⟩ :=
    eventually_eq_contDiffAt_coagProgenyVec hA hp ht₀ fun j ↦ hx₀ j (Set.mem_univ j)
  have hbranch_eq : (fun q : ℝ × (Fin m → ℝ) ↦ coagBranchingGF A p q.1 q.2) =ᶠ[𝓝 (t₀, x₀)]
      fun q k ↦ p k * gTil q k := by
    filter_upwards [hev] with q hq
    ext k
    rw [coagBranchingGF_apply]
    exact congrArg (p k * ·) (congrFun hq k)
  have hu_at :
      ContDiffAt ℝ ⊤ (fun q : ℝ × (Fin m → ℝ) ↦ coagBranchingGF A p q.1 q.2) (t₀, x₀) := by
    refine ContDiffAt.congr_of_eventuallyEq ?_ hbranch_eq
    rw [contDiffAt_pi]
    intro k
    exact contDiffAt_const.mul (contDiffAt_pi.mp hgTil_smooth k)
  exact hu_at.contDiffWithinAt

private def coagProgenyVec {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (p : Fin m → ℝ)
    (q : ℝ × (Fin m → ℝ)) (k : Fin m) : ℝ :=
  coagProgenyPGF A p q.1 k (fun j ↦ Real.exp (-q.2 j))

private lemma hasDerivAt_coagProgenyVec {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    {p : Fin m → ℝ} (hA : ∀ i j, 0 ≤ A i j) (hp : ∀ i, 0 ≤ p i)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo 0 (criticalGelationTime A p))
    {x₀ : Fin m → ℝ} (hx₀ : ∀ j : Fin m, 0 ≤ x₀ j) :
    DifferentiableAt ℝ (coagProgenyVec A p) (t₀, x₀) ∧
    (1 - Matrix.diagonal (coagProgenyVec A p (t₀, x₀)) *
      (t₀ • (A * Matrix.diagonal p))).det ≠ 0 ∧
    (∀ i : Fin m,
      HasDerivAt (fun s : ℝ ↦ coagProgenyVec A p (s, x₀) i)
        (-((1 - Matrix.diagonal (coagProgenyVec A p (t₀, x₀)) *
            (t₀ • (A * Matrix.diagonal p)))⁻¹ *ᵥ
          fun k ↦ -coagProgenyVec A p (t₀, x₀) k *
            ∑ l : Fin m, A k l * p l * (coagProgenyVec A p (t₀, x₀) l - 1)) i) t₀) ∧
    (∀ i j : Fin m,
      HasDerivAt (fun r : ℝ ↦ coagProgenyVec A p (t₀, Function.update x₀ j r) i)
        (-((1 - Matrix.diagonal (coagProgenyVec A p (t₀, x₀)) *
            (t₀ • (A * Matrix.diagonal p)))⁻¹ *
          Matrix.diagonal (coagProgenyVec A p (t₀, x₀))) i j) (x₀ j)) := by
  classical
  obtain ⟨gTil, hgTil_smooth, hev⟩ := eventually_eq_contDiffAt_coagProgenyVec hA hp ht₀ hx₀
  have hg_diff : DifferentiableAt ℝ (coagProgenyVec A p) (t₀, x₀) :=
    (hgTil_smooth.differentiableAt (by simp)).congr_of_eventuallyEq (hev.mono fun _ h ↦ h)
  have hs_mem : ∀ j : Fin m, Real.exp (-x₀ j) ∈ Set.Icc (0 : ℝ) 1 := fun j ↦
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith [hx₀ j])⟩
  have hzero_at : coagImplicitMap A p ((t₀, x₀), coagProgenyVec A p (t₀, x₀)) = 0 := by
    ext k
    simp only [coagImplicitMap, coagProgenyVec, Pi.zero_apply]
    rw [coagProgenyPGF_eq_mul_prod ht₀.1.le hA hp k hs_mem]
    ring
  have hzero_ev : ∀ᶠ q in 𝓝 (t₀, x₀), coagImplicitMap A p (q, coagProgenyVec A p q) = 0 := by
    let t₁ : ℝ := (t₀ + criticalGelationTime A p) / 2
    have ht₁_gt : t₀ < t₁ := by dsimp only [t₁]; linarith [ht₀.2]
    have ht₁_lt : t₁ < criticalGelationTime A p := by dsimp only [t₁]; linarith [ht₀.2]
    have hev_eq := eventually_coagImplicitMap_eq_zero hA hp ht₀.1 ht₁_gt ht₁_lt
      hx₀ (r₁ := 2) (δ := 1) one_lt_two zero_lt_one
    exact hev_eq.mono fun _ h ↦ h.2.2.2.1
  let DxF : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal (coagProgenyVec A p (t₀, x₀))
  let DyF : Matrix (Fin m) (Fin m) ℝ :=
    1 - Matrix.diagonal (coagProgenyVec A p (t₀, x₀)) * (t₀ • (A * Matrix.diagonal p))
  have hpart := coagImplicitMap_partials A p t₀ x₀ (coagProgenyVec A p (t₀, x₀)) hzero_at
  have hdet : DyF.det ≠ 0 :=
    det_one_sub_diag_smul_ne_zero hA hp ht₀.1.le ht₀.2
      (fun k ↦ (coagProgenyPGF_mem_Icc k hs_mem).1)
      (fun k ↦ (coagProgenyPGF_mem_Icc k hs_mem).2)
  have himp := implicit_deriv_time_and_jac (DxF := DxF) (DyF := DyF)
    ((contDiff_coagImplicitMap A p).differentiable (by simp)
      ((t₀, x₀), coagProgenyVec A p (t₀, x₀)))
    hg_diff hzero_ev hpart.1
    (fun k j ↦ (hpart.2.1 k j).congr_deriv (by simp [DxF, Matrix.diagonal_apply]))
    hpart.2.2 hdet
  exact ⟨hg_diff, hdet, himp.1, himp.2⟩

/-- For nonnegative kernel matrix $A$ and nonnegative monodisperse masses $\mathbf{p}$, the
candidate generating-function vector
$u_i(t, \mathbf{x}) = p_i G_{\mathbf{T}^{(i)}}(e^{-x_1}, \ldots, e^{-x_m})$ solves the
multidimensional inviscid Burgers PDE
$\partial_t \mathbf{u}(t, \mathbf{x}) = -(\nabla \mathbf{u}(t, \mathbf{x})) A
(\mathbf{u}(t, \mathbf{x}) - \mathbf{p})$ on $(0, T_c) \times [0, \infty)^m$. -/
theorem solvesCoagulationPDE_coagBranchingGF {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    {p : Fin m → ℝ} (hA : ∀ i j, 0 ≤ A i j) (hp : ∀ i, 0 ≤ p i) :
    SolvesCoagulationPDE A (fun _ ↦ p) (coagBranchingGF A p)
      (Set.Ioo 0 (criticalGelationTime A p) ×ˢ Set.pi Set.univ fun _ ↦ Set.Ici 0) := by
  classical
  rw [solvesCoagulationPDE_def]
  rintro ⟨t₀, x₀⟩ ⟨ht₀, hx₀⟩
  have hx₀' : ∀ j : Fin m, 0 ≤ x₀ j := fun j ↦ hx₀ j (Set.mem_univ j)
  let g := coagProgenyVec A p
  let DtF : Fin m → ℝ := fun k ↦
    -g (t₀, x₀) k * ∑ l : Fin m, A k l * p l * (g (t₀, x₀) l - 1)
  let DxF : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal (g (t₀, x₀))
  let DyF : Matrix (Fin m) (Fin m) ℝ :=
    1 - Matrix.diagonal (g (t₀, x₀)) * (t₀ • (A * Matrix.diagonal p))
  obtain ⟨hg_diff, _, himp_t, himp_x⟩ := hasDerivAt_coagProgenyVec hA hp ht₀ hx₀'
  have hg_sp_diff : DifferentiableAt ℝ (fun y : Fin m → ℝ ↦ g (t₀, y)) x₀ :=
    hg_diff.comp x₀ ((differentiableAt_const t₀).prodMk differentiableAt_id)
  refine ⟨fun i ↦ p i * (-(DyF⁻¹ *ᵥ DtF) i),
    fun i ↦ p i • fderiv ℝ (fun y : Fin m → ℝ ↦ g (t₀, y) i) x₀, ?_, ?_, ?_⟩
  · intro i
    simp_rw [coagBranchingGF_apply]
    exact (himp_t i).const_mul (p i)
  · intro i
    simp_rw [coagBranchingGF_apply]
    exact ((differentiableAt_pi.mp hg_sp_diff i).hasFDerivAt).const_smul (p i)
  · intro i
    have hjac_col : ∀ j : Fin m,
        fderiv ℝ (fun y : Fin m → ℝ ↦ g (t₀, y) i) x₀ (Pi.single j 1) =
          -(DyF⁻¹ * DxF) i j := by
      intro j
      have hc := ((differentiableAt_pi.mp hg_sp_diff i).hasFDerivAt).comp_hasDerivAt_of_eq
        (x₀ j) (hasDerivAt_update x₀ j) (Function.update_eq_self j x₀).symm
      exact hc.unique (himp_x i j)
    have hDt_factor : DtF = -((DxF * (A * Matrix.diagonal p)) *ᵥ (g (t₀, x₀) - 1)) := by
      ext k
      simp [DtF, DxF, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.diagonal_apply,
        Finset.mul_sum, mul_assoc]
    have hsum_j : -(∑ j : Fin m, ∑ l : Fin m,
        (p i • fderiv ℝ (fun y : Fin m → ℝ ↦ g (t₀, y) i) x₀) (Pi.single j 1) *
          A j l * (coagBranchingGF A p t₀ x₀ l - p l)) =
        p i * ∑ j : Fin m, (DyF⁻¹ * DxF) i j *
          ∑ l : Fin m, A j l * (p l * (g (t₀, x₀) l - 1)) := by
      simp_rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hjac_col, coagBranchingGF_apply]
      have hgle : ∀ l : Fin m,
          coagProgenyPGF A p t₀ l (fun j ↦ Real.exp (-x₀ j)) = g (t₀, x₀) l :=
        fun _ ↦ rfl
      simp_rw [hgle]
      simp only [← Finset.sum_neg_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
    have hvec : -(DyF⁻¹ *ᵥ DtF) =
        (DyF⁻¹ * DxF) *ᵥ ((A * Matrix.diagonal p) *ᵥ (g (t₀, x₀) - 1)) := by
      rw [hDt_factor, Matrix.mulVec_neg, neg_neg, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    have hvec_eq : (-(DyF⁻¹ *ᵥ DtF)) i =
        ∑ j : Fin m, (DyF⁻¹ * DxF) i j * ∑ l : Fin m, A j l * (p l * (g (t₀, x₀) l - 1)) := by
      rw [congrFun hvec i]
      simp [Matrix.mulVec, dotProduct, Matrix.mul_diagonal, mul_assoc]
    exact (congrArg (p i * ·) hvec_eq).trans hsum_j.symm

/-- When the nonnegative kernel matrix $A$ is symmetric, the branching generating-function vector
$u_i(t, \mathbf{x}) = p_i G_{\mathbf{T}^{(i)}}(e^{-x_1}, \ldots, e^{-x_m})$ has symmetric spatial
partial derivatives $\partial_{x_j} u_i(t, \mathbf{x}) = \partial_{x_i} u_j(t, \mathbf{x})$ on
$(0, T_c) \times [0, \infty)^m$. -/
theorem hasDerivAt_coagBranchingGF_symm {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    {p : Fin m → ℝ} (hA_symm : A.IsSymm) (hA : ∀ i j, 0 ≤ A i j) (hp : ∀ i, 0 ≤ p i)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 (criticalGelationTime A p))
    {x : Fin m → ℝ} (hx : ∀ j : Fin m, 0 ≤ x j) (i j : Fin m) :
    ∃ d : ℝ,
      HasDerivAt (fun r : ℝ ↦ coagBranchingGF A p t (Function.update x j r) i) d (x j) ∧
      HasDerivAt (fun r : ℝ ↦ coagBranchingGF A p t (Function.update x i r) j) d (x i) := by
  classical
  let g := coagProgenyVec A p
  let P : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal p
  let D : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal (g (t, x))
  let DyF : Matrix (Fin m) (Fin m) ℝ := 1 - D * (t • (A * P))
  obtain ⟨_, hdet, _, himp_x⟩ := hasDerivAt_coagProgenyVec hA hp ht hx
  have hpart : ∀ a b : Fin m,
      HasDerivAt (fun r : ℝ ↦ coagBranchingGF A p t (Function.update x b r) a)
        (-(P * DyF⁻¹ * D) a b) (x b) := by
    intro a b
    simp_rw [coagBranchingGF_apply]
    refine ((himp_x a b).const_mul (p a)).congr_deriv ?_
    simp only [g, P, D, DyF, Matrix.mul_assoc, Matrix.diagonal_mul, mul_neg]
  let Q : Matrix (Fin m) (Fin m) ℝ := 1 - (P * D) * (t • A)
  have hPD : P * D = D * P := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    ext a b
    simp [mul_comm]
  have hQP : Q * P = P * DyF := by
    simp only [Q, DyF, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  have hDyFT : DyFᵀ = 1 - (t • (P * A)) * D := by
    simp only [DyF, P, D, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
      Matrix.transpose_smul, Matrix.diagonal_transpose, hA_symm.eq]
  have hQD : Q * D = D * DyFᵀ := by
    rw [hDyFT]
    simp only [Q, hPD, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  have hunit_DyF : IsUnit DyF.det := isUnit_iff_ne_zero.mpr hdet
  have hdetQ : Q.det ≠ 0 := by
    have hdet_eq : Q.det = DyF.det := by
      calc
        Q.det = (1 - P * (D * (t • A))).det := by simp only [Q, Matrix.mul_assoc]
        _ = (1 - (D * (t • A)) * P).det := Matrix.det_one_sub_mul_comm _ _
        _ = DyF.det := by simp only [DyF, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    rwa [hdet_eq]
  have hunit_Q : IsUnit Q.det := isUnit_iff_ne_zero.mpr hdetQ
  let S : Matrix (Fin m) (Fin m) ℝ := P * DyF⁻¹ * D
  have hQS : Q * S = P * D := by
    calc
      Q * S = (Q * P) * DyF⁻¹ * D := by simp only [S, Matrix.mul_assoc]
      _ = P * (DyF * DyF⁻¹) * D := by rw [hQP]; simp only [Matrix.mul_assoc]
      _ = P * D := by rw [Matrix.mul_nonsing_inv _ hunit_DyF, Matrix.mul_one]
  have hQST : Q * Sᵀ = P * D := by
    have hST : Sᵀ = D * (DyF⁻¹)ᵀ * P := by
      simp only [S, P, D, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
    calc
      Q * Sᵀ = (Q * D) * (DyF⁻¹)ᵀ * P := by rw [hST]; simp only [Matrix.mul_assoc]
      _ = D * (DyFᵀ * (DyF⁻¹)ᵀ) * P := by rw [hQD]; simp only [Matrix.mul_assoc]
      _ = D * (DyF⁻¹ * DyF)ᵀ * P := by rw [← Matrix.transpose_mul]
      _ = D * P := by rw [Matrix.nonsing_inv_mul _ hunit_DyF, Matrix.transpose_one, Matrix.mul_one]
      _ = P * D := hPD.symm
  have hS_symm : S = Sᵀ := by
    calc
      S = 1 * S := by simp
      _ = (Q⁻¹ * Q) * S := by rw [Matrix.nonsing_inv_mul _ hunit_Q]
      _ = Q⁻¹ * (Q * S) := by rw [Matrix.mul_assoc]
      _ = Q⁻¹ * (Q * Sᵀ) := by rw [hQS, hQST]
      _ = (Q⁻¹ * Q) * Sᵀ := by rw [Matrix.mul_assoc]
      _ = 1 * Sᵀ := by rw [Matrix.nonsing_inv_mul _ hunit_Q]
      _ = Sᵀ := by simp
  have hji : S j i = S i j := by
    calc
      S j i = Sᵀ i j := rfl
      _ = S i j := by rw [← hS_symm]
  refine ⟨-S i j, hpart i j, ?_⟩
  rw [← hji]
  exact hpart j i

end BranchingPDE

end Papers.arxiv_2401_12844
