module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gobinda Rakshit, Shashank K. Shukla, Akshay
   S. Rane, "A note on improvement by iteration for the approximate solutions of second kind
   Fredholm integral equations with Green's kernels", arXiv:2406.12343v1,
   https://arxiv.org/abs/2406.12343, DOI: https://doi.org/10.1007/s41478-025-00882-0. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_12343.GreenFredholm
public import Papers.arxiv_2406_12343.PiecewiseInterpolation

import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Non-Gauss Piecewise-Constant Counterexample and Dirichlet Green's Kernel Witness

This module formalizes two concrete benchmarks for collocation methods on second-kind Fredholm
integral equations on $C([0, 1], \mathbb{R})$ (`arXiv:2406.12343v1`):

1. **Non-Gauss piecewise-constant collocation example**: for the uniform partition of $[0, 1]$ with
   off-midpoint collocation nodes $\tau_j = \frac{3j - 2}{3n}$ ($j = 1, \ldots, n$), the
   Hahn–Banach piecewise-constant interpolatory projection $P_n$ onto $X_n = \mathcal{P}_0(\Delta)$,
   the rank-one smooth kernel $\kappa(s, t) = s$ with $(K x)(s) = \int_0^1 s x(t)\,dt$,
   invertibility of $I - K$, the unique solution $\phi(s) = 4s$ of $x - K x = 2s$, the cellwise
   residual formula, the exact residual integral $\int_0^1 (I - P_n)\phi(t)\,dt = \frac{2}{3n}$,
   the exact norms $\lVert K(I - P_n)\phi \rVert_\infty = \frac{2}{3n}$ and
   $\lVert (I - P_n)\phi \rVert_\infty = \frac{8}{3n}$, and failure of the iterated-collocation
   superconvergence ratio condition
   $\frac{\lVert K(I - P_n)\phi \rVert_\infty}{\lVert (I - P_n)\phi \rVert_\infty} = \frac{1}{4}
   \not\to 0$.
2. **Non-smooth Dirichlet Sturm–Liouville Green's kernel witness**: the canonical piecewise smooth
   Green's kernel $\kappa_1(s, t) = t(1 - s)$ ($0 \le t \le s \le 1$) and
   $\kappa_2(s, t) = s(1 - t)$ ($0 \le s \le t \le 1$) for $-u'' = g$ with $u(0) = u(1) = 0$,
   establishing `IsGreenKernel α` for every $\alpha \in \mathbb{N}$, the derivative jump $-1$ across
   the diagonal, failure of $C^1([0, 1]^2)$ regularity of the glued kernel, the sharp operator norm
   $\lVert K \rVert = \frac{1}{8}$ (hence $1$ is not an eigenvalue of $K$), and the non-zero smooth
   witness solution $\phi(s) = s(1 - s) \in C^m([0, 1])$ for all $m \in \mathbb{N}$.

## Main declarations

* `Papers.arxiv_2406_12343.nonGaussNode`, `Papers.arxiv_2406_12343.nonGaussFunctional`,
  `Papers.arxiv_2406_12343.nonGaussPiecewiseConstProj`: off-midpoint nodes $\tau_j =
  \frac{3j-2}{3n}$ and
  Hahn–Banach piecewise-constant projection $P_n$ onto `piecewisePolySubspace n 0`.
* `Papers.arxiv_2406_12343.sec4Kernel`, `Papers.arxiv_2406_12343.sec4Rhs`,
  `Papers.arxiv_2406_12343.sec4ExactSol`,
  `Papers.arxiv_2406_12343.not_hasEigenvalue_one_sec4Kernel`,
  `Papers.arxiv_2406_12343.sec4ExactSol_sub_greenFredholmCLM`,
  `Papers.arxiv_2406_12343.setIntegral_sub_nonGaussPiecewiseConstProj_sec4ExactSol`,
  `Papers.arxiv_2406_12343.norm_greenFredholmFromLpCLM_sub_nonGauss_sec4ExactSol`,
  `Papers.arxiv_2406_12343.norm_sub_nonGaussPiecewiseConstProj_sec4ExactSol`,
  `Papers.arxiv_2406_12343.div_norm_greenFredholmFromLpCLM_sub_nonGauss_sec4ExactSol`,
  `Papers.arxiv_2406_12343.not_tendsto_div_norm_sub_nonGauss_sec4ExactSol`.
* `Papers.arxiv_2406_12343.dirichletGreenLower`, `Papers.arxiv_2406_12343.dirichletGreenUpper`,
  `Papers.arxiv_2406_12343.isGreenKernel_dirichletGreen`,
  `Papers.arxiv_2406_12343.partialDeriv2D_one_zero_dirichletGreen_jump`,
  `Papers.arxiv_2406_12343.not_contDiffOn_one_dirichletGreenGlue`,
  `Papers.arxiv_2406_12343.norm_greenFredholmCLM_dirichletGreen_le`,
  `Papers.arxiv_2406_12343.not_hasEigenvalue_one_dirichletGreen`,
  `Papers.arxiv_2406_12343.dirichletWitnessSol`, `Papers.arxiv_2406_12343.dirichletWitnessRhs`,
  `Papers.arxiv_2406_12343.contDiffOn_iccExtend_dirichletWitnessSol`.

## Source correspondence

* `GR-AR-SS_F.tex` (`arXiv:2406.12343v1`), Section 4 (`Conclusion`,
  lines 854–885): explicit non-Gauss piecewise-constant collocation example failing iterated
  superconvergence.
* Intended-domain witness for Sections 1–3: genuine non-$C^1$ Green's kernel satisfying all
  standing hypotheses
  for every collocation order $r \in \mathbb{N}$.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter MeasureTheory Polynomial Set Topology
open scoped Polynomial ENNReal

namespace Papers.arxiv_2406_12343


/-! ### 1. Off-midpoint collocation nodes and piecewise-constant projection -/

/-- Off-midpoint collocation node `τ_j = (3 * (j + 1) - 2) / (3 * n)` (`j : Fin n`, corresponding
to `1`-based index `j + 1 ∈ {1, ..., n}`) in `uniformSubinterval n j`. -/
def nonGaussNode (n : ℕ) (j : Fin n) : ℝ :=
  (3 * ((j.val : ℝ) + 1) - 2) / (3 * (n : ℝ))
/-- Definitional formula for `Papers.arxiv_2406_12343.nonGaussNode`. -/
theorem nonGaussNode_def (n : ℕ) (j : Fin n) :
    nonGaussNode n j = (3 * ((j.val : ℝ) + 1) - 2) / (3 * (n : ℝ)) := by rfl

/-- Decomposition `nonGaussNode n j = uniformGridNode n j.val + 1 / (3 * n)`. -/
theorem nonGaussNode_eq_add_div (n : ℕ) (j : Fin n) :
    nonGaussNode n j = uniformGridNode n j.val + 1 / (3 * (n : ℝ)) := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr j.pos.ne'
  rw [nonGaussNode_def, uniformGridNode_def]; field_simp [hn]; ring

/-- Every `nonGaussNode n j` lies strictly inside the open subinterval `(t_j, t_{j+1})`. -/
theorem nonGaussNode_mem_Ioo (n : ℕ) (j : Fin n) :
    nonGaussNode n j ∈ Ioo (uniformGridNode n j.val) (uniformGridNode n (j.val + 1)) := by
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr j.pos
  have h3n : (0 : ℝ) < 3 * (n : ℝ) := by positivity
  rw [nonGaussNode_def, uniformGridNode_def, uniformGridNode_def, mem_Ioo,
    div_lt_div_iff₀ hn h3n, div_lt_div_iff₀ h3n hn]
  push_cast; constructor <;> nlinarith

/-- Every `nonGaussNode n j` belongs to `uniformSubinterval n j`. -/
theorem nonGaussNode_mem_uniformSubinterval (n : ℕ) (j : Fin n) :
    nonGaussNode n j ∈ uniformSubinterval n j := by
  rw [uniformSubinterval_def]; exact Ioo_subset_Icc_self (nonGaussNode_mem_Ioo n j)

/-- Every `nonGaussNode n j` belongs to `[0, 1]`. -/
theorem nonGaussNode_mem_Icc (n : ℕ) (j : Fin n) :
    nonGaussNode n j ∈ Icc (0 : ℝ) 1 :=
  uniformSubinterval_subset_Icc n j (nonGaussNode_mem_uniformSubinterval n j)

/-- Exact signed offset `nonGaussNode n j - uniformMidpoint n j = -1 / (6 * n)`. -/
theorem nonGaussNode_sub_uniformMidpoint (n : ℕ) (j : Fin n) :
    nonGaussNode n j - uniformMidpoint n j = -1 / (6 * (n : ℝ)) := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr j.pos.ne'
  rw [nonGaussNode_def, uniformMidpoint_def, uniformGridNode_def, uniformGridNode_def]
  push_cast; field_simp [hn]; ring

/-- The node `nonGaussNode n j` is distinct from the Gauss midpoint `uniformMidpoint n j`. -/
theorem nonGaussNode_ne_uniformMidpoint (n : ℕ) (j : Fin n) :
    nonGaussNode n j ≠ uniformMidpoint n j := by
  intro heq
  have hsub := nonGaussNode_sub_uniformMidpoint n j
  rw [heq, sub_self] at hsub
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr j.pos
  have hneg : -1 / (6 * (n : ℝ)) < 0 := div_neg_of_neg_of_pos (by norm_num) (by positivity)
  linarith

private lemma exists_nonGaussCellFunctional (n : ℕ) (j : Fin n) :
    ∃ φ : Lp ℝ ⊤ (volume.restrict
        (Icc (uniformGridNode n j.val) (uniformGridNode n (j.val + 1)))) →L[ℝ] ℝ,
      ‖φ‖ ≤ 1 ∧ ∀ g : C(Icc (uniformGridNode n j.val) (uniformGridNode n (j.val + 1)), ℝ),
        φ (continuousIccToLp (uniformGridNode_lt_succ j.pos j.val) g) =
          g ⟨nonGaussNode n j,
            by simpa [uniformSubinterval_def] using nonGaussNode_mem_uniformSubinterval n j⟩ := by
  let ι := continuousIccToLp (uniformGridNode_lt_succ j.pos j.val)
  let S := LinearMap.range ι.toLinearMap
  let e := ι.equivRange
  let ev : C(Icc (uniformGridNode n j.val) (uniformGridNode n (j.val + 1)), ℝ) →L[ℝ] ℝ :=
    ContinuousMap.evalCLM ℝ ⟨nonGaussNode n j,
      by simpa [uniformSubinterval_def] using nonGaussNode_mem_uniformSubinterval n j⟩
  let f₀ : S →L[ℝ] ℝ := ev.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hf₀_norm : ‖f₀‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ by
      rw [one_mul]; exact (ContinuousMap.norm_coe_le_norm (e.symm y) _).trans_eq (e.symm.norm_map y)
  obtain ⟨φ, hφ_ext, hφ_norm⟩ := exists_extension_norm_eq S f₀
  refine ⟨φ, hφ_norm.le.trans hf₀_norm, fun g ↦ ?_⟩
  have hmem : ι g ∈ S := ⟨g, rfl⟩
  calc φ (ι g) = f₀ ⟨ι g, hmem⟩ := hφ_ext ⟨ι g, hmem⟩
    _ = ev (e.symm ⟨ι g, hmem⟩) := rfl
    _ = ev g := congrArg ev (e.symm_apply_apply g)

/-- Hahn–Banach continuous linear functional on `L^∞([0, 1])` of norm at most `1` extending
cellwise point evaluation at `nonGaussNode n j`. -/
def nonGaussFunctional (n : ℕ) (j : Fin n) :
    Lp ℝ ⊤ (volume.restrict (Icc (0 : ℝ) 1)) →L[ℝ] ℝ :=
  (Classical.choose (exists_nonGaussCellFunctional n j)).comp (cellRestrictCLM n j)

/-- Every `nonGaussFunctional n j` has operator norm at most `1`. -/
theorem norm_nonGaussFunctional_le (n : ℕ) (j : Fin n) :
    ‖nonGaussFunctional n j‖ ≤ 1 := by
  have hφ := (Classical.choose_spec (exists_nonGaussCellFunctional n j)).1
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul hφ (norm_cellRestrictCLM_le n j) (norm_nonneg _) zero_le_one).trans_eq
      (one_mul 1))

/-- If `u` agrees almost everywhere on `uniformSubinterval n j` with `g : ℝ → ℝ` continuous on
`uniformSubinterval n j`, then `nonGaussFunctional n j u = g (nonGaussNode n j)`. -/
theorem nonGaussFunctional_of_continuousOn {n : ℕ} (j : Fin n)
    {u : Lp ℝ ⊤ (volume.restrict (Icc (0 : ℝ) 1))} {g : ℝ → ℝ}
    (hg : ContinuousOn g (uniformSubinterval n j))
    (hu : ∀ᵐ t ∂(volume.restrict (uniformSubinterval n j)), u t = g t) :
    nonGaussFunctional n j u = g (nonGaussNode n j) := by
  have hres_eq := cellRestrictCLM_eq_continuousIccToLp_of_ae_eq j hg hu
  change Classical.choose (exists_nonGaussCellFunctional n j) (cellRestrictCLM n j u) = _
  rw [hres_eq, (Classical.choose_spec (exists_nonGaussCellFunctional n j)).2 _]; rfl

private def constDegreeLEMap : ℝ →ₗ[ℝ] degreeLE ℝ (2 * (0 : ℕ)) where
  toFun c := ⟨Polynomial.C c, mem_degreeLE.mpr (degree_C_le.trans (by simp))⟩
  map_add' c₁ c₂ := Subtype.ext (by simp)
  map_smul' a c := Subtype.ext (by simp [Algebra.smul_def])

private def nonGaussLinearMap (n : ℕ) :
    Lp ℝ ⊤ (volume.restrict (Icc (0 : ℝ) 1)) →ₗ[ℝ]
      Lp ℝ ⊤ (volume.restrict (Icc (0 : ℝ) 1)) :=
  (piecewisePolySubspace n 0).subtype.comp
    ((piecewisePolyEquiv n 0).toLinearMap.comp
      (LinearMap.pi fun j ↦ constDegreeLEMap.comp (nonGaussFunctional n j).toLinearMap))

private lemma ae_eq_nonGaussLinearMap (n : ℕ) (j : Fin n)
    (u : Lp ℝ ⊤ (volume.restrict (Icc (0 : ℝ) 1))) :
    ∀ᵐ t ∂(volume.restrict (uniformSubinterval n j)),
      nonGaussLinearMap n u t = nonGaussFunctional n j u := by
  let tup : Fin n → degreeLE ℝ (2 * 0) :=
    (LinearMap.pi fun i ↦ constDegreeLEMap.comp (nonGaussFunctional n i).toLinearMap) u
  have hae := ae_eq_piecewisePolyEquiv n 0 tup j
  have hj : (tup j).1 = Polynomial.C (nonGaussFunctional n j u) := rfl
  filter_upwards [hae] with t ht
  change (piecewisePolyEquiv n 0 tup : Lp ℝ ⊤ (volume.restrict (Icc (0 : ℝ) 1))) t = _
  rw [ht, hj, Polynomial.eval_C]

private lemma norm_nonGaussLinearMap_le (n : ℕ)
    (u : Lp ℝ ⊤ (volume.restrict (Icc (0 : ℝ) 1))) :
    ‖nonGaussLinearMap n u‖ ≤ 1 * ‖u‖ := by
  rw [one_mul]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hmem : nonGaussLinearMap 0 u ∈ piecewisePolySubspace 0 0 :=
      (piecewisePolyEquiv 0 0 _).2
    rw [piecewisePolySubspace_zero_left, Submodule.mem_bot] at hmem
    rw [hmem, norm_zero]; exact norm_nonneg u
  · refine Lp.norm_top_le_of_ae_bound (norm_nonneg u)
      (ae_restrict_Icc_of_forall_subinterval hn fun j ↦ ?_)
    filter_upwards [ae_eq_nonGaussLinearMap n j u] with t ht
    rw [ht]
    exact ((nonGaussFunctional n j).le_opNorm u).trans
      ((mul_le_mul_of_nonneg_right (norm_nonGaussFunctional_le n j)
        (norm_nonneg u)).trans_eq (one_mul ‖u‖))

/-- Hahn–Banach piecewise-constant interpolatory projection `P_n` on `L^∞([0, 1])` onto
`piecewisePolySubspace n 0` interpolating at the off-midpoint nodes `nonGaussNode n j` (`0` when
`n = 0`). -/
def nonGaussPiecewiseConstProj (n : ℕ) :
    Lp ℝ ⊤ (volume.restrict (Icc (0 : ℝ) 1)) →L[ℝ]
      Lp ℝ ⊤ (volume.restrict (Icc (0 : ℝ) 1)) :=
  (nonGaussLinearMap n).mkContinuous 1 (norm_nonGaussLinearMap_le n)

/-- Every image `nonGaussPiecewiseConstProj n u` belongs to `piecewisePolySubspace n 0`. -/
theorem nonGaussPiecewiseConstProj_mem_piecewisePolySubspace (n : ℕ)
    (u : Lp ℝ ⊤ (volume.restrict (Icc (0 : ℝ) 1))) :
    nonGaussPiecewiseConstProj n u ∈ piecewisePolySubspace n 0 :=
  (piecewisePolyEquiv n 0 _).2

@[simp, grind =]
theorem nonGaussPiecewiseConstProj_zero : nonGaussPiecewiseConstProj 0 = 0 := by
  ext1 u
  have hmem := nonGaussPiecewiseConstProj_mem_piecewisePolySubspace 0 u
  rwa [piecewisePolySubspace_zero_left, Submodule.mem_bot] at hmem
/-- Almost-everywhere cellwise evaluation of `nonGaussPiecewiseConstProj n u` on
`uniformSubinterval n j`. -/
theorem ae_eq_nonGaussPiecewiseConstProj (n : ℕ) (j : Fin n)
    (u : Lp ℝ ⊤ (volume.restrict (Icc (0 : ℝ) 1))) :
    ∀ᵐ t ∂(volume.restrict (uniformSubinterval n j)),
      nonGaussPiecewiseConstProj n u t = nonGaussFunctional n j u :=
  ae_eq_nonGaussLinearMap n j u
/-- Operator-norm bound `‖nonGaussPiecewiseConstProj n‖ ≤ 1`. -/
theorem norm_nonGaussPiecewiseConstProj_le (n : ℕ) : ‖nonGaussPiecewiseConstProj n‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one (norm_nonGaussLinearMap_le n)
/-- If `u` agrees almost everywhere on `uniformSubinterval n j` with `g : ℝ → ℝ` continuous on
`uniformSubinterval n j`, then `nonGaussPiecewiseConstProj n u` equals `g (nonGaussNode n j)`
almost everywhere on `uniformSubinterval n j`. -/
theorem ae_eq_nonGaussPiecewiseConstProj_of_continuousOn {n : ℕ} (j : Fin n)
    {u : Lp ℝ ⊤ (volume.restrict (Icc (0 : ℝ) 1))} {g : ℝ → ℝ}
    (hg : ContinuousOn g (uniformSubinterval n j))
    (hu : ∀ᵐ t ∂(volume.restrict (uniformSubinterval n j)), u t = g t) :
    ∀ᵐ t ∂(volume.restrict (uniformSubinterval n j)),
      nonGaussPiecewiseConstProj n u t = g (nonGaussNode n j) := by
  filter_upwards [ae_eq_nonGaussPiecewiseConstProj n j u] with t ht
  rw [ht, nonGaussFunctional_of_continuousOn j hg hu]
/-- Action of `nonGaussPiecewiseConstProj n` on a continuous function `x ∈ C([0, 1], ℝ)`: on each
cell `uniformSubinterval n j`, `P_n x` equals the constant `x(τ_j)` almost everywhere. -/
theorem ae_eq_nonGaussPiecewiseConstProj_continuousToLpInftyIcc (n : ℕ) (j : Fin n)
    (x : C(Icc (0 : ℝ) 1, ℝ)) :
    ∀ᵐ t ∂(volume.restrict (uniformSubinterval n j)),
      nonGaussPiecewiseConstProj n (continuousToLpInftyIcc x) t =
        x ⟨nonGaussNode n j, nonGaussNode_mem_Icc n j⟩ := by
  have hx_ae := ae_restrict_of_subset (uniformSubinterval_subset_Icc n j)
    (coeFn_continuousToLpInftyIcc x)
  have hcont : ContinuousOn (IccExtend zero_le_one x) (uniformSubinterval n j) :=
    x.continuous.Icc_extend'.continuousOn
  filter_upwards [ae_eq_nonGaussPiecewiseConstProj_of_continuousOn j hcont hx_ae] with t ht
  rwa [IccExtend_of_mem zero_le_one x (nonGaussNode_mem_Icc n j)] at ht
/-- `nonGaussPiecewiseConstProj n` acts as the identity on `piecewisePolySubspace n 0`. -/
theorem nonGaussPiecewiseConstProj_eq_self_of_mem {n : ℕ}
    {u : Lp ℝ ⊤ (volume.restrict (Icc (0 : ℝ) 1))} (hu : u ∈ piecewisePolySubspace n 0) :
    nonGaussPiecewiseConstProj n u = u := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [piecewisePolySubspace_zero_left, Submodule.mem_bot] at hu; simp [hu]
  · refine Lp.ext (ae_restrict_Icc_of_forall_subinterval hn fun j ↦ ?_)
    rw [mem_piecewisePolySubspace_iff hn] at hu
    obtain ⟨p, hp_deg, hp_ae⟩ := hu j
    have hp_const : p = Polynomial.C (p.eval (nonGaussNode n j)) := by
      have hdeg0 : p.degree ≤ 0 := by simpa using mem_degreeLE.mp hp_deg
      rw [Polynomial.eq_C_of_degree_le_zero hdeg0]; simp
    have hproj := ae_eq_nonGaussPiecewiseConstProj_of_continuousOn j
      p.continuous.continuousOn hp_ae
    filter_upwards [hproj, hp_ae] with t ht₁ ht₂
    rw [ht₁, ht₂]; conv_rhs => rw [hp_const, Polynomial.eval_C]
/-- Idempotence `P_n ∘L P_n = P_n` of `nonGaussPiecewiseConstProj n`. -/
@[simp, grind =] theorem nonGaussPiecewiseConstProj_comp_self (n : ℕ) :
    (nonGaussPiecewiseConstProj n).comp (nonGaussPiecewiseConstProj n) =
      nonGaussPiecewiseConstProj n :=
  ContinuousLinearMap.ext fun u ↦ nonGaussPiecewiseConstProj_eq_self_of_mem
    (nonGaussPiecewiseConstProj_mem_piecewisePolySubspace n u)
/-- Pointwise idempotence `P_n (P_n u) = P_n u` of `nonGaussPiecewiseConstProj n`. -/
@[simp, grind =] theorem nonGaussPiecewiseConstProj_apply_self (n : ℕ)
    (u : Lp ℝ ⊤ (volume.restrict (Icc (0 : ℝ) 1))) :
    nonGaussPiecewiseConstProj n (nonGaussPiecewiseConstProj n u) =
      nonGaussPiecewiseConstProj n u :=
  nonGaussPiecewiseConstProj_eq_self_of_mem
    (nonGaussPiecewiseConstProj_mem_piecewisePolySubspace n u)
/-- The range of `nonGaussPiecewiseConstProj n` is `piecewisePolySubspace n 0`. -/
@[simp, grind =] theorem range_nonGaussPiecewiseConstProj (n : ℕ) :
    LinearMap.range (nonGaussPiecewiseConstProj n).toLinearMap = piecewisePolySubspace n 0 :=
  Submodule.ext fun u ↦
    ⟨by rintro ⟨v, rfl⟩; exact nonGaussPiecewiseConstProj_mem_piecewisePolySubspace n v,
      fun hu ↦ ⟨u, nonGaussPiecewiseConstProj_eq_self_of_mem hu⟩⟩

/-! ### 2. Rank-one kernel `(K x)(s) = ∫_0^1 s x(t) dt` and non-Gauss superconvergence failure -/

/-- Smooth rank-one kernel `κ(s, t) = s` for the explicit non-Gauss collocation example. -/
def sec4Kernel (p : ℝ × ℝ) : ℝ := p.1
/-- Definitional formula for `Papers.arxiv_2406_12343.sec4Kernel`. -/
theorem sec4Kernel_def (p : ℝ × ℝ) : sec4Kernel p = p.1 := by rfl
@[simp, grind =] theorem sec4Kernel_apply (p : ℝ × ℝ) : sec4Kernel p = p.1 := by rfl

@[simp, grind =]
theorem greenGlue_sec4Kernel (p : ℝ × ℝ) : greenGlue sec4Kernel sec4Kernel p = p.1 := by
  rw [greenGlue_def]; split_ifs <;> rfl

/-- `(sec4Kernel, sec4Kernel)` is a `C^α` Green's function type kernel for every `α : ℕ`. -/
theorem isGreenKernel_sec4Kernel (α : ℕ) : IsGreenKernel α sec4Kernel sec4Kernel := by
  rw [isGreenKernel_iff]
  exact ⟨contDiff_fst.contDiffOn, contDiff_fst.contDiffOn, fun _ _ ↦ rfl⟩

/-- Compactness of the Fredholm integral operator induced by `sec4Kernel`. -/
theorem isCompactOperator_sec4Kernel :
    IsCompactOperator (greenFredholmCLM sec4Kernel sec4Kernel (isGreenKernel_sec4Kernel 0)) :=
  isCompactOperator_greenFredholmCLM sec4Kernel sec4Kernel (isGreenKernel_sec4Kernel 0)

/-- Evaluation formula `(K y)(s) = s * ∫_0^1 y(t) dt` for `sec4Kernel` on `L^∞([0, 1])`. -/
theorem greenFredholmFromLpCLM_sec4Kernel_apply
    (y : Lp ℝ ⊤ (volume.restrict (Icc (0 : ℝ) 1))) (s : Icc (0 : ℝ) 1) :
    greenFredholmFromLpCLM sec4Kernel sec4Kernel (isGreenKernel_sec4Kernel 0) y s =
      s.1 * ∫ t in Icc (0 : ℝ) 1, y t := by
  rw [greenFredholmFromLpCLM_apply]; simp_rw [greenGlue_sec4Kernel]; exact integral_const_mul s.1 _

/-- Evaluation formula `(K x)(s) = ∫_0^1 s x(t) dt` for `sec4Kernel` on `C([0, 1], ℝ)`. -/
theorem greenFredholmCLM_sec4Kernel_apply
    (x : C(Icc (0 : ℝ) 1, ℝ)) (s : Icc (0 : ℝ) 1) :
    greenFredholmCLM sec4Kernel sec4Kernel (isGreenKernel_sec4Kernel 0) x s =
      ∫ t in (0 : ℝ)..1, s.1 * IccExtend zero_le_one x t := by
  rw [greenFredholmCLM_apply]; simp_rw [greenGlue_sec4Kernel]

private lemma intervalIntegral_linear (a b : ℝ) :
    ∫ t in a..b, t = (b ^ 2 - a ^ 2) / 2 := by
  have hderiv : ∀ t ∈ uIcc a b, HasDerivAt (fun u : ℝ ↦ u * u / 2) t t := fun t _ ↦ by
    convert ((hasDerivAt_id' t).fun_mul (hasDerivAt_id' t)).div_const (2 : ℝ) using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (continuous_id.intervalIntegrable a b)]
  ring

/-- `1` is not an eigenvalue of the Fredholm operator `K` induced by `sec4Kernel`. -/
theorem not_hasEigenvalue_one_sec4Kernel :
    ¬ Module.End.HasEigenvalue
      (greenFredholmCLM sec4Kernel sec4Kernel (isGreenKernel_sec4Kernel 0) :
        Module.End ℝ C(Icc (0 : ℝ) 1, ℝ)) 1 := by
  intro heig
  obtain ⟨x, hx_mem, hx_ne⟩ := heig.exists_hasEigenvector
  rw [Module.End.mem_eigenspace_iff, one_smul] at hx_mem
  let c : ℝ := ∫ t in (0 : ℝ)..1, IccExtend zero_le_one x t
  have hxs : ∀ s : Icc (0 : ℝ) 1, x s = c * s.1 := fun s ↦ by
    have hval := congrArg (fun f : C(Icc (0 : ℝ) 1, ℝ) ↦ f s) hx_mem.symm
    rw [hval, ContinuousLinearMap.coe_coe, greenFredholmCLM_sec4Kernel_apply,
      intervalIntegral.integral_const_mul]; ring
  have hcongr : EqOn (IccExtend zero_le_one x) (fun t : ℝ ↦ c * t) (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]; intro t ht
    rw [IccExtend_of_mem zero_le_one x ht]; exact hxs ⟨t, ht⟩
  have hc_eq : c = c / 2 := by
    calc c = ∫ t in (0 : ℝ)..1, IccExtend zero_le_one x t := rfl
      _ = ∫ t in (0 : ℝ)..1, c * t := intervalIntegral.integral_congr hcongr
      _ = c * ∫ t in (0 : ℝ)..1, t := intervalIntegral.integral_const_mul c _
      _ = c / 2 := by rw [intervalIntegral_linear]; ring
  have hc0 : c = 0 := by linarith
  apply hx_ne; ext s; rw [hxs s, hc0, zero_mul, ContinuousMap.zero_apply]

/-- Right-hand side `f(s) = 2s` for the non-Gauss piecewise-constant example. -/
def sec4Rhs : C(Icc (0 : ℝ) 1, ℝ) := ⟨fun s ↦ 2 * s.1, by fun_prop⟩
/-- Definitional formula for `Papers.arxiv_2406_12343.sec4Rhs`. -/
theorem sec4Rhs_def : (sec4Rhs : Icc (0 : ℝ) 1 → ℝ) = fun s ↦ 2 * s.1 := by rfl
@[simp, grind =] theorem sec4Rhs_apply (s : Icc (0 : ℝ) 1) : sec4Rhs s = 2 * s.1 := by rfl

/-- Exact continuous solution `φ(s) = 4s` of `x - K x = 2s` for `sec4Kernel`. -/
def sec4ExactSol : C(Icc (0 : ℝ) 1, ℝ) := ⟨fun s ↦ 4 * s.1, by fun_prop⟩
/-- Definitional formula for `Papers.arxiv_2406_12343.sec4ExactSol`. -/
theorem sec4ExactSol_def : (sec4ExactSol : Icc (0 : ℝ) 1 → ℝ) = fun s ↦ 4 * s.1 := by rfl
@[simp, grind =] theorem sec4ExactSol_apply (s : Icc (0 : ℝ) 1) : sec4ExactSol s = 4 * s.1 := by rfl

/-- Verification that `sec4ExactSol` satisfies `φ - K φ = sec4Rhs`. -/
theorem sec4ExactSol_sub_greenFredholmCLM :
    sec4ExactSol -
      greenFredholmCLM sec4Kernel sec4Kernel (isGreenKernel_sec4Kernel 0) sec4ExactSol =
      sec4Rhs := by
  ext s
  rw [ContinuousMap.sub_apply, sec4ExactSol_apply, sec4Rhs_apply,
    greenFredholmCLM_sec4Kernel_apply]
  have hcongr : EqOn (fun t : ℝ ↦ s.1 * IccExtend zero_le_one sec4ExactSol t)
      (fun t : ℝ ↦ (4 * s.1) * t) (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]; intro t ht; dsimp only
    rw [IccExtend_of_mem zero_le_one sec4ExactSol ht, sec4ExactSol_apply]; dsimp only; ring
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
    intervalIntegral_linear]; ring

/-- Uniqueness of `sec4ExactSol`: any `ψ ∈ C([0, 1], ℝ)` solving `ψ - K ψ = sec4Rhs` equals
`sec4ExactSol`. -/
theorem eq_sec4ExactSol_of_sub_greenFredholmCLM_eq (ψ : C(Icc (0 : ℝ) 1, ℝ))
    (hψ : ψ - greenFredholmCLM sec4Kernel sec4Kernel (isGreenKernel_sec4Kernel 0) ψ = sec4Rhs) :
    ψ = sec4ExactSol := by
  obtain ⟨φ, _, huniq⟩ := existsUnique_greenFredholm_eq sec4Kernel sec4Kernel
    (isGreenKernel_sec4Kernel 0) not_hasEigenvalue_one_sec4Kernel sec4Rhs
  exact (huniq ψ hψ).trans (huniq sec4ExactSol sec4ExactSol_sub_greenFredholmCLM).symm

/-- Existence and uniqueness of the solution to `ψ - K ψ = sec4Rhs`, witnessed by `sec4ExactSol`. -/
theorem existsUnique_sec4ExactSol :
    ∃! ψ : C(Icc (0 : ℝ) 1, ℝ),
      ψ - greenFredholmCLM sec4Kernel sec4Kernel (isGreenKernel_sec4Kernel 0) ψ = sec4Rhs :=
  ⟨sec4ExactSol, sec4ExactSol_sub_greenFredholmCLM, eq_sec4ExactSol_of_sub_greenFredholmCLM_eq⟩

/-- Cellwise residual formula: on `uniformSubinterval n j`, `(I - P_n) φ` agrees almost everywhere
with `s ↦ 4s - 4(3(j + 1) - 2) / (3n)`. -/
theorem ae_eq_sub_nonGaussPiecewiseConstProj_sec4ExactSol (n : ℕ) (j : Fin n) :
    ∀ᵐ s ∂(volume.restrict (uniformSubinterval n j)),
      (continuousToLpInftyIcc sec4ExactSol -
        nonGaussPiecewiseConstProj n (continuousToLpInftyIcc sec4ExactSol)) s =
        4 * s - 4 * (3 * ((j.val : ℝ) + 1) - 2) / (3 * (n : ℝ)) := by
  have hsub_Icc := uniformSubinterval_subset_Icc n j
  have hdiff := ae_restrict_of_subset hsub_Icc
    (Lp.coeFn_sub (continuousToLpInftyIcc sec4ExactSol)
      (nonGaussPiecewiseConstProj n (continuousToLpInftyIcc sec4ExactSol)))
  have hphi := ae_restrict_of_subset hsub_Icc (coeFn_continuousToLpInftyIcc sec4ExactSol)
  have hproj := ae_eq_nonGaussPiecewiseConstProj_continuousToLpInftyIcc n j sec4ExactSol
  have hmem : ∀ᵐ s ∂(volume.restrict (uniformSubinterval n j)), s ∈ uniformSubinterval n j :=
    ae_restrict_mem (by rw [uniformSubinterval_def]; exact measurableSet_Icc)
  filter_upwards [hdiff, hphi, hproj, hmem] with s hs_sub hs_phi hs_proj hs_mem
  rw [hs_sub, Pi.sub_apply, hs_phi, hs_proj,
    IccExtend_of_mem zero_le_one sec4ExactSol (hsub_Icc hs_mem),
    sec4ExactSol_apply, sec4ExactSol_apply]
  dsimp only; rw [nonGaussNode_def]; ring

/-- Exact integral of the residual: for `1 ≤ n`,
`∫_0^1 ((I - P_n) φ)(t) dt = 2 / (3 * n)`. -/
theorem setIntegral_sub_nonGaussPiecewiseConstProj_sec4ExactSol {n : ℕ} (hn : 1 ≤ n) :
    (∫ t in Icc (0 : ℝ) 1,
      (continuousToLpInftyIcc sec4ExactSol -
        nonGaussPiecewiseConstProj n (continuousToLpInftyIcc sec4ExactSol)) t) =
      2 / (3 * (n : ℝ)) := by
  have hn_pos : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one hn
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  let rLp := continuousToLpInftyIcc sec4ExactSol -
    nonGaussPiecewiseConstProj n (continuousToLpInftyIcc sec4ExactSol)
  have hint : IntervalIntegrable (rLp : ℝ → ℝ) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
      (integrableOn_icc_of_memLp rLp)
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral_eq_sum_uniformGridNode hn_pos hint]
  have hcell : ∀ j : Fin n,
      (∫ t in (uniformGridNode n j.val)..(uniformGridNode n (j.val + 1)), rLp t) =
        2 / (3 * (n : ℝ) ^ 2) := fun j ↦ by
    have hle : uniformGridNode n j.val ≤ uniformGridNode n (j.val + 1) :=
      (uniformGridNode_lt_succ hn_pos j.val).le
    rw [intervalIntegral.integral_of_le hle, ← integral_Icc_eq_integral_Ioc,
      ← uniformSubinterval_def,
      integral_congr_ae (ae_eq_sub_nonGaussPiecewiseConstProj_sec4ExactSol n j),
      uniformSubinterval_def, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle]
    let c : ℝ := 4 * (3 * ((j.val : ℝ) + 1) - 2) / (3 * (n : ℝ))
    have h1_int : IntervalIntegrable (fun t : ℝ ↦ 4 * t) volume
        (uniformGridNode n j.val) (uniformGridNode n (j.val + 1)) :=
      (by fun_prop : Continuous fun t : ℝ ↦ 4 * t).intervalIntegrable _ _
    have h2_int : IntervalIntegrable (fun _t : ℝ ↦ c) volume
        (uniformGridNode n j.val) (uniformGridNode n (j.val + 1)) :=
      continuous_const.intervalIntegrable _ _
    have hsub_int : (∫ t in (uniformGridNode n j.val)..(uniformGridNode n (j.val + 1)),
        (4 * t - c)) =
        4 * (∫ t in (uniformGridNode n j.val)..(uniformGridNode n (j.val + 1)), t) -
          (∫ _t in (uniformGridNode n j.val)..(uniformGridNode n (j.val + 1)), c) := by
      rw [intervalIntegral.integral_sub h1_int h2_int, intervalIntegral.integral_const_mul]
    rw [hsub_int, intervalIntegral_linear, intervalIntegral.integral_const, smul_eq_mul,
      uniformGridNode_def, uniformGridNode_def]
    dsimp only [c]; push_cast; field_simp [hn_ne]; ring
  simp_rw [hcell, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hn_ne]

/-- Exact supremum norm `‖K (I - P_n) φ‖_∞ = 2 / (3 * n)` for `1 ≤ n`. -/
theorem norm_greenFredholmFromLpCLM_sub_nonGauss_sec4ExactSol {n : ℕ} (hn : 1 ≤ n) :
    ‖greenFredholmFromLpCLM sec4Kernel sec4Kernel (isGreenKernel_sec4Kernel 0)
      (continuousToLpInftyIcc sec4ExactSol -
        nonGaussPiecewiseConstProj n (continuousToLpInftyIcc sec4ExactSol))‖ =
      2 / (3 * (n : ℝ)) := by
  let rLp := continuousToLpInftyIcc sec4ExactSol -
    nonGaussPiecewiseConstProj n (continuousToLpInftyIcc sec4ExactSol)
  let Kf := greenFredholmFromLpCLM sec4Kernel sec4Kernel (isGreenKernel_sec4Kernel 0) rLp
  have hpos : 0 ≤ 2 / (3 * (n : ℝ)) := by positivity
  refine le_antisymm ?_ ?_
  · refine (ContinuousMap.norm_le Kf hpos).mpr fun s ↦ ?_
    rw [greenFredholmFromLpCLM_sec4Kernel_apply,
      setIntegral_sub_nonGaussPiecewiseConstProj_sec4ExactSol hn, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg s.2.1 hpos)]
    exact (mul_le_mul_of_nonneg_right s.2.2 hpos).trans_eq (one_mul _)
  · have h1 := ContinuousMap.norm_coe_le_norm Kf ⟨1, zero_le_one, le_rfl⟩
    rw [greenFredholmFromLpCLM_sec4Kernel_apply,
      setIntegral_sub_nonGaussPiecewiseConstProj_sec4ExactSol hn, one_mul, Real.norm_eq_abs,
      abs_of_nonneg hpos] at h1
    exact h1

/-- Exact `L^∞` residual norm `‖(I - P_n) φ‖_∞ = 8 / (3 * n)` for `1 ≤ n`. -/
theorem norm_sub_nonGaussPiecewiseConstProj_sec4ExactSol {n : ℕ} (hn : 1 ≤ n) :
    ‖continuousToLpInftyIcc sec4ExactSol -
      nonGaussPiecewiseConstProj n (continuousToLpInftyIcc sec4ExactSol)‖ =
      8 / (3 * (n : ℝ)) := by
  have hn_pos : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one hn
  have hn_rpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hn_ne : (n : ℝ) ≠ 0 := hn_rpos.ne'
  let rLp := continuousToLpInftyIcc sec4ExactSol -
    nonGaussPiecewiseConstProj n (continuousToLpInftyIcc sec4ExactSol)
  have hbd_nonneg : 0 ≤ 8 / (3 * (n : ℝ)) := by positivity
  refine le_antisymm ?_ ?_
  · refine Lp.norm_top_le_of_ae_bound hbd_nonneg
      (ae_restrict_Icc_of_forall_subinterval hn_pos fun j ↦ ?_)
    have hmem : ∀ᵐ s ∂(volume.restrict (uniformSubinterval n j)), s ∈ uniformSubinterval n j :=
      ae_restrict_mem (by rw [uniformSubinterval_def]; exact measurableSet_Icc)
    filter_upwards [ae_eq_sub_nonGaussPiecewiseConstProj_sec4ExactSol n j, hmem] with s hs hs_mem
    rw [hs, Real.norm_eq_abs, mem_uniformSubinterval_iff, uniformGridNode_def,
      uniformGridNode_def] at *
    rcases hs_mem with ⟨hs_lo, hs_hi⟩
    rw [div_le_iff₀ hn_rpos] at hs_lo; rw [le_div_iff₀ hn_rpos] at hs_hi; push_cast at hs_hi
    have hlin : (4 * s - 4 * (3 * ((j.val : ℝ) + 1) - 2) / (3 * (n : ℝ))) * (3 * (n : ℝ)) =
        12 * (s * (n : ℝ)) - (12 * (j.val : ℝ) + 4) := by field_simp [hn_ne]; ring
    rw [abs_le]; constructor
    · rw [← neg_div, div_le_iff₀ (by positivity : (0 : ℝ) < 3 * (n : ℝ))]; linarith
    · rw [le_div_iff₀ (by positivity : (0 : ℝ) < 3 * (n : ℝ))]; linarith
  · by_contra! hlt
    let j0 : Fin n := ⟨0, hn_pos⟩
    have hae_norm : ∀ᵐ s ∂(volume.restrict (uniformSubinterval n j0)), ‖rLp s‖ ≤ ‖rLp‖ :=
      ae_restrict_of_subset (uniformSubinterval_subset_Icc n j0)
        (Lp.ae_norm_le_norm_top rLp)
    have hae_lin : ∀ᵐ s ∂(volume.restrict (uniformSubinterval n j0)),
        |4 * s - 4 / (3 * (n : ℝ))| ≤ ‖rLp‖ := by
      filter_upwards [hae_norm, ae_eq_sub_nonGaussPiecewiseConstProj_sec4ExactSol n j0] with s h1 h2
      rw [h2, Real.norm_eq_abs] at h1
      have hsimp : 4 * (3 * (((j0.val : ℝ)) + 1) - 2) / (3 * (n : ℝ)) = 4 / (3 * (n : ℝ)) := by
        norm_num [j0]
      rwa [hsimp] at h1
    rw [uniformSubinterval_def] at hae_lin
    have hpt := continuous_le_of_ae_restrict_Icc (uniformGridNode_lt_succ hn_pos 0)
      (by fun_prop) hae_lin (uniformGridNode n 1)
      ⟨(uniformGridNode_lt_succ hn_pos 0).le, le_rfl⟩
    rw [uniformGridNode_def] at hpt
    have hval : 4 * ((1 : ℕ) / (n : ℝ)) - 4 / (3 * (n : ℝ)) = 8 / (3 * (n : ℝ)) := by
      push_cast; field_simp [hn_ne]; ring
    rw [hval, abs_of_nonneg hbd_nonneg] at hpt; linarith

/-- Upper bound `‖(I - P_n) φ‖_∞ ≤ 8 / (3 * n)` for `1 ≤ n`. -/
theorem norm_sub_nonGaussPiecewiseConstProj_sec4ExactSol_le {n : ℕ} (hn : 1 ≤ n) :
    ‖continuousToLpInftyIcc sec4ExactSol -
      nonGaussPiecewiseConstProj n (continuousToLpInftyIcc sec4ExactSol)‖ ≤
      8 / (3 * (n : ℝ)) :=
  (norm_sub_nonGaussPiecewiseConstProj_sec4ExactSol hn).le

/-- Exact ratio `‖K (I - P_n) φ‖_∞ / ‖(I - P_n) φ‖_∞ = 1 / 4` for all `1 ≤ n`. -/
theorem div_norm_greenFredholmFromLpCLM_sub_nonGauss_sec4ExactSol {n : ℕ} (hn : 1 ≤ n) :
    ‖greenFredholmFromLpCLM sec4Kernel sec4Kernel (isGreenKernel_sec4Kernel 0)
        (continuousToLpInftyIcc sec4ExactSol -
          nonGaussPiecewiseConstProj n (continuousToLpInftyIcc sec4ExactSol))‖ /
      ‖continuousToLpInftyIcc sec4ExactSol -
        nonGaussPiecewiseConstProj n (continuousToLpInftyIcc sec4ExactSol)‖ = 1 / 4 := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [norm_greenFredholmFromLpCLM_sub_nonGauss_sec4ExactSol hn,
    norm_sub_nonGaussPiecewiseConstProj_sec4ExactSol hn]
  field_simp [hn_ne]; norm_num

/-- Lower bound `1 / 4 ≤ ‖K (I - P_n) φ‖_∞ / ‖(I - P_n) φ‖_∞` for all `1 ≤ n`. -/
theorem le_div_norm_greenFredholmFromLpCLM_sub_nonGauss_sec4ExactSol {n : ℕ} (hn : 1 ≤ n) :
    1 / 4 ≤
      ‖greenFredholmFromLpCLM sec4Kernel sec4Kernel (isGreenKernel_sec4Kernel 0)
          (continuousToLpInftyIcc sec4ExactSol -
            nonGaussPiecewiseConstProj n (continuousToLpInftyIcc sec4ExactSol))‖ /
        ‖continuousToLpInftyIcc sec4ExactSol -
          nonGaussPiecewiseConstProj n (continuousToLpInftyIcc sec4ExactSol)‖ :=
  (div_norm_greenFredholmFromLpCLM_sub_nonGauss_sec4ExactSol hn).ge

/-- Failure of the iterated-collocation superconvergence ratio condition: the sequence
`n ↦ ‖K (I - P_n) φ‖_∞ / ‖(I - P_n) φ‖_∞` does not converge to `0` as `n → ∞`. -/
theorem not_tendsto_div_norm_sub_nonGauss_sec4ExactSol :
    ¬ Tendsto
      (fun n : ℕ ↦
        ‖greenFredholmFromLpCLM sec4Kernel sec4Kernel (isGreenKernel_sec4Kernel 0)
            (continuousToLpInftyIcc sec4ExactSol -
              nonGaussPiecewiseConstProj n (continuousToLpInftyIcc sec4ExactSol))‖ /
          ‖continuousToLpInftyIcc sec4ExactSol -
            nonGaussPiecewiseConstProj n (continuousToLpInftyIcc sec4ExactSol)‖)
      atTop (𝓝 0) := by
  intro htend
  have hev : (fun n : ℕ ↦
        ‖greenFredholmFromLpCLM sec4Kernel sec4Kernel (isGreenKernel_sec4Kernel 0)
            (continuousToLpInftyIcc sec4ExactSol -
              nonGaussPiecewiseConstProj n (continuousToLpInftyIcc sec4ExactSol))‖ /
          ‖continuousToLpInftyIcc sec4ExactSol -
            nonGaussPiecewiseConstProj n (continuousToLpInftyIcc sec4ExactSol)‖) =ᶠ[atTop]
      fun _ : ℕ ↦ (1 / 4 : ℝ) :=
    eventually_atTop.mpr ⟨1, fun _ hn ↦
      div_norm_greenFredholmFromLpCLM_sub_nonGauss_sec4ExactSol hn⟩
  have hconst : Tendsto (fun _ : ℕ ↦ (1 / 4 : ℝ)) atTop (𝓝 0) := htend.congr' hev
  have heq : (0 : ℝ) = 1 / 4 := tendsto_nhds_unique hconst tendsto_const_nhds
  norm_num at heq

/-! ### 3. Non-smooth Dirichlet Sturm–Liouville Green's kernel witness -/

/-- Lower-triangle branch `κ₁(s, t) = t * (1 - s)` (`0 ≤ t ≤ s ≤ 1`) of the 1D Dirichlet
Sturm–Liouville Green's kernel for `-u'' = g`, `u(0) = u(1) = 0`. -/
def dirichletGreenLower (p : ℝ × ℝ) : ℝ := p.2 * (1 - p.1)
/-- Definitional formula for `Papers.arxiv_2406_12343.dirichletGreenLower`. -/
theorem dirichletGreenLower_def (p : ℝ × ℝ) : dirichletGreenLower p = p.2 * (1 - p.1) := by rfl
@[simp, grind =]
theorem dirichletGreenLower_apply (p : ℝ × ℝ) : dirichletGreenLower p = p.2 * (1 - p.1) := by rfl

/-- Upper-triangle branch `κ₂(s, t) = s * (1 - t)` (`0 ≤ s ≤ t ≤ 1`) of the 1D Dirichlet
Sturm–Liouville Green's kernel for `-u'' = g`, `u(0) = u(1) = 0`. -/
def dirichletGreenUpper (p : ℝ × ℝ) : ℝ := p.1 * (1 - p.2)
/-- Definitional formula for `Papers.arxiv_2406_12343.dirichletGreenUpper`. -/
theorem dirichletGreenUpper_def (p : ℝ × ℝ) : dirichletGreenUpper p = p.1 * (1 - p.2) := by rfl
@[simp, grind =]
theorem dirichletGreenUpper_apply (p : ℝ × ℝ) : dirichletGreenUpper p = p.1 * (1 - p.2) := by rfl

/-- `(dirichletGreenLower, dirichletGreenUpper)` is a `C^α` Green's function type kernel for every
smoothness order `α : ℕ`. -/
theorem isGreenKernel_dirichletGreen (α : ℕ) :
    IsGreenKernel α dirichletGreenLower dirichletGreenUpper := by
  rw [isGreenKernel_iff]
  have h1 : ContDiff ℝ α (fun p : ℝ × ℝ ↦ p.2 * (1 - p.1)) := by fun_prop
  have h2 : ContDiff ℝ α (fun p : ℝ × ℝ ↦ p.1 * (1 - p.2)) := by fun_prop
  exact ⟨h1.contDiffOn, h2.contDiffOn, fun _ _ ↦ rfl⟩

/-- First-variable partial derivative `D^{(1, 0)} κ₁(s, t) = -t` on `lowerTriangle`. -/
theorem partialDeriv2D_one_zero_dirichletGreenLower {p : ℝ × ℝ} (hp : p ∈ lowerTriangle) :
    partialDeriv2D 1 0 dirichletGreenLower lowerTriangle p = -p.2 := by
  rw [partialDeriv2D_def]
  change iteratedFDerivWithin ℝ 1 dirichletGreenLower lowerTriangle p
    (fun i : Fin 1 ↦ if i.val < 1 then (1, 0) else (0, 1)) = -p.2
  rw [iteratedFDerivWithin_one_apply (uniqueDiffOn_lowerTriangle p hp)]
  simp only [Fin.val_zero, zero_lt_one, ↓reduceIte]
  have h1 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  have h2 : HasFDerivAt (fun q : ℝ × ℝ ↦ 1 - q.1) (0 - ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    (hasFDerivAt_const (1 : ℝ) p).fun_sub (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  have hf : HasFDerivAt dirichletGreenLower _ p := h1.fun_mul h2
  rw [hf.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_lowerTriangle p hp)]; simp

/-- First-variable partial derivative `D^{(1, 0)} κ₂(s, t) = 1 - t` on `upperTriangle`. -/
theorem partialDeriv2D_one_zero_dirichletGreenUpper {p : ℝ × ℝ} (hp : p ∈ upperTriangle) :
    partialDeriv2D 1 0 dirichletGreenUpper upperTriangle p = 1 - p.2 := by
  rw [partialDeriv2D_def]
  change iteratedFDerivWithin ℝ 1 dirichletGreenUpper upperTriangle p
    (fun i : Fin 1 ↦ if i.val < 1 then (1, 0) else (0, 1)) = 1 - p.2
  rw [iteratedFDerivWithin_one_apply (uniqueDiffOn_upperTriangle p hp)]
  simp only [Fin.val_zero, zero_lt_one, ↓reduceIte]
  have h1 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  have h2 : HasFDerivAt (fun q : ℝ × ℝ ↦ 1 - q.2) (0 - ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    (hasFDerivAt_const (1 : ℝ) p).fun_sub (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  have hf : HasFDerivAt dirichletGreenUpper _ p := h1.fun_mul h2
  rw [hf.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_upperTriangle p hp)]; simp

/-- Constant non-zero derivative jump across the diagonal: for every `s ∈ [0, 1]`,
`D^{(1, 0)} κ₁(s, s) - D^{(1, 0)} κ₂(s, s) = -1`. -/
theorem partialDeriv2D_one_zero_dirichletGreen_jump {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    partialDeriv2D 1 0 dirichletGreenLower lowerTriangle (s, s) -
      partialDeriv2D 1 0 dirichletGreenUpper upperTriangle (s, s) = -1 := by
  have hlow : (s, s) ∈ lowerTriangle := by rw [mem_lowerTriangle_iff]; exact ⟨hs.1, le_rfl, hs.2⟩
  have hupp : (s, s) ∈ upperTriangle := by rw [mem_upperTriangle_iff]; exact ⟨hs.1, le_rfl, hs.2⟩
  rw [partialDeriv2D_one_zero_dirichletGreenLower hlow,
    partialDeriv2D_one_zero_dirichletGreenUpper hupp]; ring

/-- Genuine non-smoothness across the diagonal: the glued Dirichlet Green's kernel is not of class
`C^1` on the unit square `[0, 1] × [0, 1]`. -/
theorem not_contDiffOn_one_dirichletGreenGlue :
    ¬ ContDiffOn ℝ 1 (greenGlue dirichletGreenLower dirichletGreenUpper)
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
  intro hcd
  let γ : ℝ → ℝ × ℝ := fun s ↦ (s, 1 / 2)
  let φ : ℝ → ℝ := fun s ↦ greenGlue dirichletGreenLower dirichletGreenUpper (γ s)
  have hγ : ContDiffOn ℝ 1 γ (Icc (0 : ℝ) 1) := (by fun_prop : ContDiff ℝ 1 γ).contDiffOn
  have hmaps : MapsTo γ (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    fun s hs ↦ ⟨hs, by norm_num, by norm_num⟩
  have hφ_cd : ContDiffOn ℝ 1 φ (Icc (0 : ℝ) 1) := hcd.comp hγ hmaps
  have hnhds : Icc (0 : ℝ) 1 ∈ 𝓝 (1 / 2 : ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
  have hdiff : DifferentiableAt ℝ φ (1 / 2) :=
    (hφ_cd.differentiableOn one_ne_zero (1 / 2) ⟨by norm_num, by norm_num⟩).differentiableAt hnhds
  have hd_at : HasDerivAt φ (deriv φ (1 / 2)) (1 / 2) := hdiff.hasDerivAt
  have hleft_eq : EqOn φ (fun s : ℝ ↦ (1 / 2 : ℝ) * s) (Icc (0 : ℝ) (1 / 2)) := fun s hs ↦ by
    have hmem : (s, (1 / 2 : ℝ)) ∈ upperTriangle := by
      rw [mem_upperTriangle_iff]; exact ⟨hs.1, hs.2, by norm_num⟩
    change greenGlue dirichletGreenLower dirichletGreenUpper (s, 1 / 2) = (1 / 2 : ℝ) * s
    rw [(isGreenKernel_dirichletGreen 0).greenGlue_of_mem_upperTriangle hmem,
      dirichletGreenUpper_apply]; ring
  have hright_eq : EqOn φ (fun s : ℝ ↦ (1 / 2 : ℝ) * (1 - s)) (Icc (1 / 2 : ℝ) 1) := fun s hs ↦ by
    change greenGlue dirichletGreenLower dirichletGreenUpper (s, 1 / 2) = (1 / 2 : ℝ) * (1 - s)
    rw [greenGlue_of_snd_le_fst hs.1, dirichletGreenLower_apply]
  have hd_left : HasDerivWithinAt φ ((1 / 2 : ℝ) * 1) (Icc (0 : ℝ) (1 / 2)) (1 / 2) :=
    ((hasDerivWithinAt_id (1 / 2 : ℝ) (Icc (0 : ℝ) (1 / 2))).const_mul (1 / 2 : ℝ)).congr
      hleft_eq (hleft_eq ⟨by norm_num, le_rfl⟩)
  have hd_right : HasDerivWithinAt φ ((1 / 2 : ℝ) * (0 - 1)) (Icc (1 / 2 : ℝ) 1) (1 / 2) := by
    have hsub := (hasDerivWithinAt_const (1 / 2 : ℝ) (Icc (1 / 2 : ℝ) 1) (1 : ℝ)).fun_sub
      (hasDerivWithinAt_id (1 / 2 : ℝ) (Icc (1 / 2 : ℝ) 1))
    exact (hsub.const_mul (1 / 2 : ℝ)).congr hright_eq (hright_eq ⟨le_rfl, by norm_num⟩)
  have hu1 := uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1 / 2) (1 / 2) ⟨by norm_num, le_rfl⟩
  have hu2 := uniqueDiffOn_Icc (by norm_num : (1 / 2 : ℝ) < 1) (1 / 2) ⟨le_rfl, by norm_num⟩
  have heq1 : deriv φ (1 / 2) = (1 / 2 : ℝ) * 1 := by
    rw [← hd_at.hasDerivWithinAt.derivWithin hu1, hd_left.derivWithin hu1]
  have heq2 : deriv φ (1 / 2) = (1 / 2 : ℝ) * (0 - 1) := by
    rw [← hd_at.hasDerivWithinAt.derivWithin hu2, hd_right.derivWithin hu2]
  linarith

/-- Pointwise nonnegativity of the glued Dirichlet Green's kernel on `[0, 1] × [0, 1]`. -/
theorem greenGlue_dirichletGreen_nonneg {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    0 ≤ greenGlue dirichletGreenLower dirichletGreenUpper (s, t) := by
  rw [greenGlue_def]; split_ifs with hts
  · exact mul_nonneg ht.1 (sub_nonneg.mpr hs.2)
  · exact mul_nonneg hs.1 (sub_nonneg.mpr ht.2)

/-- Exact integral `∫_0^1 κ(s, t) dt = s * (1 - s) / 2` of the Dirichlet Green's kernel for
`s ∈ [0, 1]`. -/
theorem intervalIntegral_greenGlue_dirichletGreen {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (∫ t in (0 : ℝ)..1, greenGlue dirichletGreenLower dirichletGreenUpper (s, t)) =
      s * (1 - s) / 2 := by
  have h1 := greenFredholmCLM_apply dirichletGreenLower dirichletGreenUpper
    (isGreenKernel_dirichletGreen 0) (ContinuousMap.const _ 1) ⟨s, hs⟩
  have hsplit := greenFredholmCLM_apply_eq_split (isGreenKernel_dirichletGreen 0)
    (ContinuousMap.const _ 1) hs
  have hconst_ext : ∀ t : ℝ,
      IccExtend zero_le_one (ContinuousMap.const (Icc (0 : ℝ) 1) (1 : ℝ)) t = 1 := fun _ ↦ rfl
  simp_rw [hconst_ext, mul_one] at h1 hsplit; rw [← h1, hsplit]
  have hint1 : (∫ t in (0 : ℝ)..s, dirichletGreenLower (s, t)) = (1 - s) * (s ^ 2 / 2) := by
    simp_rw [dirichletGreenLower_apply, mul_comm _ (1 - s)]
    rw [intervalIntegral.integral_const_mul, intervalIntegral_linear]; ring
  have hint2 : (∫ t in s..1, dirichletGreenUpper (s, t)) = s * ((1 - s) ^ 2 / 2) := by
    simp_rw [dirichletGreenUpper_apply]; rw [intervalIntegral.integral_const_mul]
    have hsub : (∫ t in s..1, (1 - t)) = (∫ _t in s..1, (1 : ℝ)) - ∫ t in s..1, t :=
      intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
        (continuous_id.intervalIntegrable _ _)
    rw [hsub, intervalIntegral.integral_const, smul_eq_mul, mul_one, intervalIntegral_linear]; ring
  rw [hint1, hint2]; ring

/-- Operator-norm bound `‖greenFredholmCLM dirichletGreenLower dirichletGreenUpper ...‖ ≤ 1 / 8`. -/
theorem norm_greenFredholmCLM_dirichletGreen_le :
    ‖greenFredholmCLM dirichletGreenLower dirichletGreenUpper (isGreenKernel_dirichletGreen 0)‖ ≤
      1 / 8 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ ?_
  refine (ContinuousMap.norm_le _ (mul_nonneg (by norm_num) (norm_nonneg x))).mpr fun s ↦ ?_
  rw [greenFredholmCLM_apply]
  have hcont_κ : ContinuousOn
      (fun t : ℝ ↦ greenGlue dirichletGreenLower dirichletGreenUpper (s.1, t)) (Icc (0 : ℝ) 1) :=
    (isGreenKernel_dirichletGreen 0).continuousOn_greenGlue.comp
      (continuous_const.prodMk continuous_id).continuousOn fun t ht ↦ ⟨s.2, ht⟩
  have hint_maj : IntervalIntegrable
      (fun t : ℝ ↦ greenGlue dirichletGreenLower dirichletGreenUpper (s.1, t) * ‖x‖) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
      ((hcont_κ.mul continuousOn_const).integrableOn_Icc)
  have hpt : ∀ t ∈ Ioc (0 : ℝ) 1,
      ‖greenGlue dirichletGreenLower dirichletGreenUpper (s.1, t) *
          IccExtend zero_le_one x t‖ ≤
        greenGlue dirichletGreenLower dirichletGreenUpper (s.1, t) * ‖x‖ := fun t ht ↦ by
    have ht_icc : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
    have hκ_nn := greenGlue_dirichletGreen_nonneg s.2 ht_icc
    rw [norm_mul, Real.norm_eq_abs (greenGlue _ _ _), abs_of_nonneg hκ_nn,
      IccExtend_of_mem zero_le_one x ht_icc]
    exact mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm x ⟨t, ht_icc⟩) hκ_nn
  have hint_le := intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (ae_of_all _ hpt) hint_maj
  have hpull : (∫ t in (0 : ℝ)..1,
      greenGlue dirichletGreenLower dirichletGreenUpper (s.1, t) * ‖x‖) =
      (s.1 * (1 - s.1) / 2) * ‖x‖ := by
    simp_rw [mul_comm _ ‖x‖]
    rw [intervalIntegral.integral_const_mul, intervalIntegral_greenGlue_dirichletGreen s.2,
      mul_comm]
  have hquad : s.1 * (1 - s.1) / 2 ≤ 1 / 8 := by nlinarith [sq_nonneg (2 * s.1 - 1)]
  exact hint_le.trans (hpull.le.trans (mul_le_mul_of_nonneg_right hquad (norm_nonneg x)))

/-- Exact operator norm `‖greenFredholmCLM dirichletGreenLower dirichletGreenUpper ...‖ = 1 / 8`. -/
theorem norm_greenFredholmCLM_dirichletGreen :
    ‖greenFredholmCLM dirichletGreenLower dirichletGreenUpper (isGreenKernel_dirichletGreen 0)‖ =
      1 / 8 := by
  let K := greenFredholmCLM dirichletGreenLower dirichletGreenUpper (isGreenKernel_dirichletGreen 0)
  refine le_antisymm norm_greenFredholmCLM_dirichletGreen_le ?_
  let oneC : C(Icc (0 : ℝ) 1, ℝ) := ContinuousMap.const _ 1
  have hone_norm : ‖oneC‖ ≤ 1 :=
    (ContinuousMap.norm_le _ zero_le_one).mpr fun _ ↦ by simp [oneC]
  have hs_mem : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have heval : K oneC ⟨1 / 2, hs_mem⟩ = 1 / 8 := by
    rw [greenFredholmCLM_apply]
    have h1 : ∀ t : ℝ, IccExtend zero_le_one oneC t = 1 := fun _ ↦ rfl
    simp_rw [h1, mul_one]; rw [intervalIntegral_greenGlue_dirichletGreen hs_mem]; norm_num
  have hle1 : (1 / 8 : ℝ) ≤ ‖K oneC‖ := by
    have hc := ContinuousMap.norm_coe_le_norm (K oneC) ⟨1 / 2, hs_mem⟩
    rwa [heval, Real.norm_eq_abs, abs_of_nonneg (by norm_num)] at hc
  calc (1 / 8 : ℝ) ≤ ‖K oneC‖ := hle1
    _ ≤ ‖K‖ * ‖oneC‖ := K.le_opNorm oneC
    _ ≤ ‖K‖ * 1 := mul_le_mul_of_nonneg_left hone_norm (norm_nonneg K)
    _ = ‖K‖ := mul_one _

/-- `1` is not an eigenvalue of the Dirichlet Sturm–Liouville Fredholm operator `K`. -/
theorem not_hasEigenvalue_one_dirichletGreen :
    ¬ Module.End.HasEigenvalue
      (greenFredholmCLM dirichletGreenLower dirichletGreenUpper (isGreenKernel_dirichletGreen 0) :
        Module.End ℝ C(Icc (0 : ℝ) 1, ℝ)) 1 := by
  let K := greenFredholmCLM dirichletGreenLower dirichletGreenUpper (isGreenKernel_dirichletGreen 0)
  intro heig
  obtain ⟨x, hx_mem, hx_ne⟩ := heig.exists_hasEigenvector
  rw [Module.End.mem_eigenspace_iff, one_smul] at hx_mem
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
  have hle : ‖x‖ ≤ (1 / 8 : ℝ) * ‖x‖ := by
    calc ‖x‖ = ‖K x‖ := congrArg norm hx_mem.symm
      _ ≤ ‖K‖ * ‖x‖ := K.le_opNorm x
      _ ≤ (1 / 8 : ℝ) * ‖x‖ :=
        mul_le_mul_of_nonneg_right norm_greenFredholmCLM_dirichletGreen_le (norm_nonneg x)
  linarith

/-- Invertibility of `I - K` for the Dirichlet Sturm–Liouville Green's kernel. -/
theorem isUnit_one_sub_dirichletGreen :
    IsUnit (ContinuousLinearMap.id ℝ C(Icc (0 : ℝ) 1, ℝ) -
      greenFredholmCLM dirichletGreenLower dirichletGreenUpper (isGreenKernel_dirichletGreen 0)) :=
  isUnit_one_sub_greenFredholmCLM dirichletGreenLower dirichletGreenUpper
    (isGreenKernel_dirichletGreen 0) not_hasEigenvalue_one_dirichletGreen

/-- Smooth non-zero witness solution `φ(s) = s * (1 - s)` on `[0, 1]` satisfying homogeneous
Dirichlet boundary conditions `φ(0) = φ(1) = 0`. -/
def dirichletWitnessSol : C(Icc (0 : ℝ) 1, ℝ) := ⟨fun s ↦ s.1 * (1 - s.1), by fun_prop⟩
/-- Definitional formula for `Papers.arxiv_2406_12343.dirichletWitnessSol`. -/
theorem dirichletWitnessSol_def :
    (dirichletWitnessSol : Icc (0 : ℝ) 1 → ℝ) = fun s ↦ s.1 * (1 - s.1) := by rfl
@[simp, grind =]
theorem dirichletWitnessSol_apply (s : Icc (0 : ℝ) 1) :
    dirichletWitnessSol s = s.1 * (1 - s.1) := by rfl

/-- Right-hand side `f = φ - K φ` corresponding to `dirichletWitnessSol` under the Dirichlet
Sturm–Liouville Green's operator. -/
def dirichletWitnessRhs : C(Icc (0 : ℝ) 1, ℝ) :=
  dirichletWitnessSol -
    greenFredholmCLM dirichletGreenLower dirichletGreenUpper (isGreenKernel_dirichletGreen 0)
      dirichletWitnessSol
/-- Definitional formula for `Papers.arxiv_2406_12343.dirichletWitnessRhs`. -/
theorem dirichletWitnessRhs_def :
    dirichletWitnessRhs =
      dirichletWitnessSol -
        greenFredholmCLM dirichletGreenLower dirichletGreenUpper (isGreenKernel_dirichletGreen 0)
          dirichletWitnessSol := by rfl

/-- `dirichletWitnessSol` solves `φ - K φ = dirichletWitnessRhs`. -/
theorem dirichletWitnessSol_sub_greenFredholmCLM :
    dirichletWitnessSol -
      greenFredholmCLM dirichletGreenLower dirichletGreenUpper (isGreenKernel_dirichletGreen 0)
        dirichletWitnessSol =
      dirichletWitnessRhs := by rfl

/-- Uniqueness of `dirichletWitnessSol` as the solution of `ψ - K ψ = dirichletWitnessRhs`. -/
theorem eq_dirichletWitnessSol_of_sub_greenFredholmCLM_eq (ψ : C(Icc (0 : ℝ) 1, ℝ))
    (hψ : ψ -
      greenFredholmCLM dirichletGreenLower dirichletGreenUpper (isGreenKernel_dirichletGreen 0) ψ =
      dirichletWitnessRhs) :
    ψ = dirichletWitnessSol := by
  obtain ⟨φ, _, huniq⟩ := existsUnique_greenFredholm_eq dirichletGreenLower dirichletGreenUpper
    (isGreenKernel_dirichletGreen 0) not_hasEigenvalue_one_dirichletGreen dirichletWitnessRhs
  exact (huniq ψ hψ).trans
    (huniq dirichletWitnessSol dirichletWitnessSol_sub_greenFredholmCLM).symm

/-- Existence and uniqueness of the solution to `ψ - K ψ = dirichletWitnessRhs`, witnessed by
`dirichletWitnessSol`. -/
theorem existsUnique_dirichletWitnessSol :
    ∃! ψ : C(Icc (0 : ℝ) 1, ℝ),
      ψ -
        greenFredholmCLM dirichletGreenLower dirichletGreenUpper (isGreenKernel_dirichletGreen 0)
          ψ =
        dirichletWitnessRhs :=
  ⟨dirichletWitnessSol, dirichletWitnessSol_sub_greenFredholmCLM,
    eq_dirichletWitnessSol_of_sub_greenFredholmCLM_eq⟩

/-- The witness exact solution `dirichletWitnessSol` is non-zero. -/
theorem dirichletWitnessSol_ne_zero : dirichletWitnessSol ≠ 0 := by
  intro h0
  have hval := congrArg (fun f : C(Icc (0 : ℝ) 1, ℝ) ↦ f ⟨1 / 2, by norm_num, by norm_num⟩) h0
  rw [dirichletWitnessSol_apply, ContinuousMap.zero_apply] at hval
  norm_num at hval

/-- The witness right-hand side `dirichletWitnessRhs` is non-zero. -/
theorem dirichletWitnessRhs_ne_zero : dirichletWitnessRhs ≠ 0 := by
  intro h0
  have hsol : (0 : C(Icc (0 : ℝ) 1, ℝ)) = dirichletWitnessSol :=
    eq_dirichletWitnessSol_of_sub_greenFredholmCLM_eq 0 (by simp [h0])
  exact dirichletWitnessSol_ne_zero hsol.symm

/-- For every `m : ℕ`, `Set.IccExtend zero_le_one dirichletWitnessSol` is of class `C^m` on
`[0, 1]`. -/
theorem contDiffOn_iccExtend_dirichletWitnessSol (m : ℕ) :
    ContDiffOn ℝ m (IccExtend zero_le_one dirichletWitnessSol) (Icc (0 : ℝ) 1) := by
  have hsmooth : ContDiff ℝ m (fun t : ℝ ↦ t * (1 - t)) := by fun_prop
  exact hsmooth.contDiffOn.congr fun t ht ↦ by
    rw [IccExtend_of_mem zero_le_one dirichletWitnessSol ht, dirichletWitnessSol_apply]

end Papers.arxiv_2406_12343
