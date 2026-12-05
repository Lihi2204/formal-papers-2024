module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fatih Selim Aktas, Mustafa Celebi Pinar,
   "Separable Bregman Framework for Sparsity Constrained Nonlinear Optimization",
   arXiv:2409.12343, https://arxiv.org/abs/2409.12343. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2409_12343.BregmanPrelims
public import Papers.arxiv_2409_12343.SparseProjection
public import TauCeti.Analysis.Convex.Conjugate

import PaperLib.Optimization.FirstOrder.BregmanProximal
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Convex.Differentiability
import TauCeti.Analysis.Convex.Strong

/-!
# Bregman Proximal Gradient Algorithm and Stationarity Characterization

This module formalizes the first half of Appendix A of Fatih Selim Aktaş and Mustafa Çelebi Pınar,
"Separable Bregman Framework for Sparsity Constrained Nonlinear Optimization" (`arXiv:2409.12343`),
including the Bregman Proximal Gradient (BPG) algorithm, supercoercivity and well-posedness of the
BPG subproblem, and the sharp Fenchel-conjugate characterization of $L$-Bregman stationarity
together with two counterexamples to the unadjusted characterization.

## Main declarations

- **Algorithm A.1, supercoercivity, and step existence**:
  `Papers.arxiv_2409_12343.IsBpgStep`,
  `Papers.arxiv_2409_12343.IsBpgSeq`,
  `Papers.arxiv_2409_12343.IsSupercoercive`,
  `Papers.arxiv_2409_12343.isSupercoercive_iff`,
  `Papers.arxiv_2409_12343.isSupercoercive_of_strongConvexOn`,
  `Papers.arxiv_2409_12343.exists_bpgStep_of_isSupercoercive`.
- **Fenchel-conjugate characterization of Bregman stationarity and counterexamples**:
  `Papers.arxiv_2409_12343.isBregmanStationary_iff_fenchelConjugate`,
  `Papers.arxiv_2409_12343.isBregmanStationary_iff_fenchelConjugate_of_zero_eq`,
  `Papers.arxiv_2409_12343.erratum_bpg_stationary_lt_sparsity_counterexample`,
  `Papers.arxiv_2409_12343.erratum_bpg_stationary_nonzero_origin_counterexample`.

## Source correspondence

Corresponds to Appendix A of `main.tex`:
- `\label{alg:bpg}`: `IsBpgStep`, `IsBpgSeq`.
- `\label{as:supercoercive_bregman}`, `\label{eq:super_coercive}`: `IsSupercoercive`,
  `isSupercoercive_iff`, `isSupercoercive_of_strongConvexOn`, `exists_bpgStep_of_isSupercoercive`.
- `\label{lemma:BPG_stationary_characterization}`, `\label{eq:BPG_stationary_characterization}`:
  `isBregmanStationary_iff_fenchelConjugate`, `isBregmanStationary_iff_fenchelConjugate_of_zero_eq`.

## Formalization Notes

In `main.tex` (`\label{lemma:BPG_stationary_characterization}` and
`\label{eq:BPG_stationary_characterization}`), two boundary conditions are omitted from the stated
equivalence:
1. When $\|x\|_0 < s$, $L$-Bregman stationarity requires $\nabla_j f(x) = 0$ for all
   $j \in I_0(x)$ rather than the conjugate inequality between $I_1(x)$ and $I_0(x)$
   (counterexample in `erratum_bpg_stationary_lt_sparsity_counterexample`).
2. When $\|x\|_0 = s$ and the separable components $h_i$ have unequal values at $0$, the constants
   $h_j(0)$ and $h_i(0)$ do not cancel in `(\ref{eq:BPG_stationary_characterization4})`, so the
   exact inequality compares $h_j^*(h_j'(0) - \nabla_j f(x)/L) + h_j(0)$ against
   $h_i^*(h_i'(x_i)) + h_i(0)$ (counterexample in
   `erratum_bpg_stationary_nonzero_origin_counterexample`).
-/

@[expose] public section

open Bornology Filter Set Topology PaperLib.Optimization.FirstOrder
open scoped InnerProductSpace

namespace Papers.arxiv_2409_12343

/-! ### Private Helpers -/
private noncomputable def coordCLM {ι : Type*} [Fintype ι] (i : ι) :
    EuclideanSpace ℝ ι →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun z : EuclideanSpace ℝ ι ↦ z i, map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl }
    1 (fun z ↦ by change |z i| ≤ 1 * ‖z‖; rw [one_mul]; exact PiLp.norm_apply_le z i)

@[simp]
private lemma coordCLM_apply {ι : Type*} [Fintype ι] (i : ι) (z : EuclideanSpace ℝ ι) :
    coordCLM i z = z i := rfl


private lemma tendsto_cobounded_atTop_iff {E : Type*} [SeminormedAddCommGroup E] (g : E → ℝ) :
    Tendsto g (cobounded E) atTop ↔ ∀ M : ℝ, ∃ R : ℝ, ∀ x : E, R < ‖x‖ → M < g x := by
  constructor
  · intro hg M; have hmem : g ⁻¹' Ioi M ∈ cobounded E := hg (Ioi_mem_atTop M)
    rw [← compl_compl (g ⁻¹' Ioi M), ← Bornology.isBounded_def] at hmem
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hmem
    exact ⟨R, fun x hx ↦ by by_contra hle; exact hx.not_ge (hR x hle)⟩
  · intro hM; rw [Filter.tendsto_atTop]; intro M; obtain ⟨R, hR⟩ := hM M
    rw [Filter.eventually_iff, ← compl_compl {x | M ≤ g x}, ← Bornology.isBounded_def]
    refine (Metric.isBounded_closedBall (x := (0 : E)) (r := R)).subset fun x hx ↦ ?_
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hx
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hlt; exact hx.not_gt (hR x (not_le.mp hlt))


private lemma bregmanDivergence_real_eq {g : ℝ → ℝ} {x₀ : ℝ}
    (hg : DifferentiableAt ℝ g x₀) (z : ℝ) :
    bregmanDivergence g z x₀ = g z - g x₀ - deriv g x₀ * (z - x₀) := by
  rw [hg.hasDerivAt.hasFDerivAt.bregmanDivergence_eq z]; simp [smul_eq_mul, mul_comm]

private lemma hasDerivAt_bregmanDivergence_real {g : ℝ → ℝ} (hg : Differentiable ℝ g) (x₀ z : ℝ) :
    HasDerivAt (fun y : ℝ ↦ bregmanDivergence g y x₀) (deriv g z - deriv g x₀) z := by
  rw [show (fun y : ℝ ↦ bregmanDivergence g y x₀) =
      fun y : ℝ ↦ g y - g x₀ - deriv g x₀ * (y - x₀) from
    funext (bregmanDivergence_real_eq (hg x₀))]
  have hlin : HasDerivAt (fun y : ℝ ↦ y - x₀) 1 z := by simpa using (hasDerivAt_id z).sub_const x₀
  convert ((hg z).hasDerivAt.sub_const (g x₀)).sub (hlin.const_mul (deriv g x₀)) using 1; ring

private lemma bregmanDivergence_quad_add_const (a b y x : ℝ) :
    bregmanDivergence (fun t : ℝ ↦ a * t ^ 2 + b) y x = a * (y - x) ^ 2 := by
  have hd : HasDerivAt (fun t : ℝ ↦ a * t ^ 2 + b) (2 * a * x) x := by
    convert ((hasDerivAt_pow 2 x).const_mul a).add_const b using 1; ring
  rw [bregmanDivergence_real_eq hd.differentiableAt y, hd.deriv]; ring

/-! ### 1. BPG Algorithm, Supercoercivity, and Step Well-Posedness -/

section AlgorithmAndSupercoercivity

variable {ι : Type*} [Fintype ι]

/-- Single Bregman Proximal Gradient (BPG) update step from `x` to `xNext` for objective `f`,
reference potential `h`, step-size parameter `L`, and sparsity level `s`: `xNext ∈ C_s` minimizes
`y ↦ ⟪∇f(x), y - x⟫_ℝ + L * D_h(y, x)` over `C_s`. -/
def IsBpgStep (f h : EuclideanSpace ℝ ι → ℝ) (L : ℝ) (s : ℕ)
    (x xNext : EuclideanSpace ℝ ι) : Prop := xNext ∈ sparseSet ι s ∧
  IsMinOn (fun y ↦ ⟪gradient f x, y - x⟫_ℝ + L * bregmanDivergence h y x) (sparseSet ι s) xNext

/-- Definitional unfolding of `IsBpgStep`. -/
theorem isBpgStep_def (f h : EuclideanSpace ℝ ι → ℝ) (L : ℝ) (s : ℕ)
    (x xNext : EuclideanSpace ℝ ι) : IsBpgStep f h L s x xNext = (xNext ∈ sparseSet ι s ∧
      IsMinOn (fun y ↦ ⟪gradient f x, y - x⟫_ℝ + L * bregmanDivergence h y x)
        (sparseSet ι s) xNext) := rfl

/-- Characterization of `IsBpgStep`. -/
@[simp, grind =]
theorem isBpgStep_iff {f h : EuclideanSpace ℝ ι → ℝ} {L : ℝ} {s : ℕ}
    {x xNext : EuclideanSpace ℝ ι} : IsBpgStep f h L s x xNext ↔ xNext ∈ sparseSet ι s ∧
      IsMinOn (fun y ↦ ⟪gradient f x, y - x⟫_ℝ + L * bregmanDivergence h y x)
        (sparseSet ι s) xNext := Iff.rfl

/-- The output of a BPG step belongs to `sparseSet ι s`. -/
theorem IsBpgStep.mem_sparseSet {f h : EuclideanSpace ℝ ι → ℝ} {L : ℝ} {s : ℕ}
    {x xNext : EuclideanSpace ℝ ι} (hstep : IsBpgStep f h L s x xNext) :
    xNext ∈ sparseSet ι s := hstep.1

/-- The output of a BPG step minimizes the surrogate objective over `sparseSet ι s`. -/
theorem IsBpgStep.isMinOn {f h : EuclideanSpace ℝ ι → ℝ} {L : ℝ} {s : ℕ}
    {x xNext : EuclideanSpace ℝ ι} (hstep : IsBpgStep f h L s x xNext) : IsMinOn
      (fun y ↦ ⟪gradient f x, y - x⟫_ℝ + L * bregmanDivergence h y x) (sparseSet ι s) xNext :=
  hstep.2

/-- A point `x` is `L`-Bregman stationary if and only if `(x, x)` is a valid BPG step. -/
theorem isBregmanStationary_iff_isBpgStep {f h : EuclideanSpace ℝ ι → ℝ} {L : ℝ} {s : ℕ}
    {x : EuclideanSpace ℝ ι} : IsBregmanStationary f h L s x ↔ IsBpgStep f h L s x x := by
  rw [isBregmanStationary_iff, isBpgStep_iff, mem_sparseSet_iff]; rfl

/-- A sequence `x : ℕ → EuclideanSpace ℝ ι` generated by the Bregman Proximal Gradient (BPG)
algorithm starting from `x 0 ∈ C_s`. -/
def IsBpgSeq (f h : EuclideanSpace ℝ ι → ℝ) (L : ℝ) (s : ℕ) (x : ℕ → EuclideanSpace ℝ ι) : Prop :=
  x 0 ∈ sparseSet ι s ∧ ∀ k : ℕ, IsBpgStep f h L s (x k) (x (k + 1))

/-- Definitional unfolding of `IsBpgSeq`. -/
theorem isBpgSeq_def (f h : EuclideanSpace ℝ ι → ℝ) (L : ℝ) (s : ℕ) (x : ℕ → EuclideanSpace ℝ ι) :
    IsBpgSeq f h L s x = (x 0 ∈ sparseSet ι s ∧ ∀ k : ℕ, IsBpgStep f h L s (x k) (x (k + 1))) :=
  rfl

/-- Characterization of `IsBpgSeq`. -/
@[simp, grind =]
theorem isBpgSeq_iff {f h : EuclideanSpace ℝ ι → ℝ} {L : ℝ} {s : ℕ} {x : ℕ → EuclideanSpace ℝ ι} :
    IsBpgSeq f h L s x ↔ x 0 ∈ sparseSet ι s ∧ ∀ k : ℕ, IsBpgStep f h L s (x k) (x (k + 1)) :=
  Iff.rfl

/-- Every iterate of a BPG sequence lies in `sparseSet ι s`. -/
theorem IsBpgSeq.mem_sparseSet {f h : EuclideanSpace ℝ ι → ℝ} {L : ℝ} {s : ℕ}
    {x : ℕ → EuclideanSpace ℝ ι} (hx : IsBpgSeq f h L s x) (k : ℕ) : x k ∈ sparseSet ι s := by
  cases k with | zero => exact hx.1 | succ k => exact (hx.2 k).1

/-- Every consecutive pair `(x k, x (k + 1))` of a BPG sequence satisfies `IsBpgStep`. -/
theorem IsBpgSeq.step {f h : EuclideanSpace ℝ ι → ℝ} {L : ℝ} {s : ℕ}
    {x : ℕ → EuclideanSpace ℝ ι} (hx : IsBpgSeq f h L s x) (k : ℕ) :
    IsBpgStep f h L s (x k) (x (k + 1)) := hx.2 k

/-- Supercoercivity of a potential `h : EuclideanSpace ℝ ι → ℝ`:
`h x / ‖x‖ → +∞` along the `cobounded` filter as `‖x‖ → ∞`. -/
def IsSupercoercive (h : EuclideanSpace ℝ ι → ℝ) : Prop :=
  Tendsto (fun x : EuclideanSpace ℝ ι ↦ h x / ‖x‖) (cobounded (EuclideanSpace ℝ ι)) atTop

/-- Definitional unfolding of `IsSupercoercive`. -/
theorem isSupercoercive_def (h : EuclideanSpace ℝ ι → ℝ) : IsSupercoercive h =
    Tendsto (fun x : EuclideanSpace ℝ ι ↦ h x / ‖x‖) (cobounded (EuclideanSpace ℝ ι)) atTop := rfl

/-- Metric characterization of supercoercivity: `IsSupercoercive h` if and only if for every
`M : ℝ`, there exists `R : ℝ` such that `M < h x / ‖x‖` whenever `R < ‖x‖`. -/
theorem isSupercoercive_iff (h : EuclideanSpace ℝ ι → ℝ) : IsSupercoercive h ↔
    ∀ M : ℝ, ∃ R : ℝ, ∀ x : EuclideanSpace ℝ ι, R < ‖x‖ → M < h x / ‖x‖ :=
  tendsto_cobounded_atTop_iff (fun x : EuclideanSpace ℝ ι ↦ h x / ‖x‖)

/-- Any `m`-strongly convex `C^1` function with `0 < m` is supercoercive. -/
theorem isSupercoercive_of_strongConvexOn {h : EuclideanSpace ℝ ι → ℝ} {m : ℝ} (hm : 0 < m)
    (hh_sc : StrongConvexOn Set.univ m h) (hh_c1 : ContDiff ℝ 1 h) : IsSupercoercive h := by
  rw [isSupercoercive_iff]; intro M
  refine ⟨max 1 ((M + |h 0| + ‖fderiv ℝ h 0‖) / (m / 2)), fun x hx ↦ ?_⟩
  have hx1 : 1 < ‖x‖ := lt_of_le_of_lt (le_max_left _ _) hx
  have hxpos : 0 < ‖x‖ := zero_lt_one.trans hx1
  have hbreg := Optimization.bregmanDivergence_ge_half_mul_norm_sq hh_sc
    (mem_univ x) (mem_univ 0) ((hh_c1.differentiable one_ne_zero) 0)
  rw [bregmanDivergence_def, sub_zero] at hbreg
  have hfderiv_le := (neg_le_abs (fderiv ℝ h 0 x)).trans ((fderiv ℝ h 0).le_opNorm x)
  have hh0_div : -|h 0| ≤ h 0 / ‖x‖ := (le_div_iff₀ hxpos).mpr
    (by linarith [mul_le_mul_of_nonneg_left hx1.le (abs_nonneg (h 0)), neg_abs_le (h 0)])
  have hquad_gt := (div_lt_iff₀' (half_pos hm)).mp (lt_of_le_of_lt (le_max_right _ _) hx)
  have hdiv_ge : h 0 / ‖x‖ - ‖fderiv ℝ h 0‖ + (m / 2) * ‖x‖ ≤ h x / ‖x‖ := by
    rw [le_div_iff₀ hxpos]
    have hmul : (h 0 / ‖x‖ - ‖fderiv ℝ h 0‖ + (m / 2) * ‖x‖) * ‖x‖ =
        h 0 - ‖fderiv ℝ h 0‖ * ‖x‖ + (m / 2) * ‖x‖ ^ 2 := by field_simp [hxpos.ne']
    rw [hmul]; linarith
  linarith

/-- **Existence of a BPG step**: if `h` is continuous and supercoercive, `0 < L`, and `x ∈ C_s`,
then the BPG subproblem attains a minimizer `xNext ∈ C_s`. -/
theorem exists_bpgStep_of_isSupercoercive (f : EuclideanSpace ℝ ι → ℝ)
    {h : EuclideanSpace ℝ ι → ℝ} (hh_cont : Continuous h) (hh_coerc : IsSupercoercive h)
    {L : ℝ} (hL : 0 < L) {s : ℕ} {x : EuclideanSpace ℝ ι} (hx : x ∈ sparseSet ι s) :
    ∃ xNext, IsBpgStep f h L s x xNext := by
  let obj : EuclideanSpace ℝ ι → ℝ := fun y ↦ ⟪gradient f x, y - x⟫_ℝ + L * bregmanDivergence h y x
  have hobj_x : obj x = 0 := by simp [obj]
  have hbreg_cont : Continuous (fun y ↦ bregmanDivergence h y x) := by
    rw [show (fun y ↦ bregmanDivergence h y x) = fun y ↦ h y - h x - fderiv ℝ h x (y - x)
      from funext fun y ↦ bregmanDivergence_def h y x]
    exact (hh_cont.sub continuous_const).sub
      ((fderiv ℝ h x).continuous.comp (continuous_id.sub continuous_const))
  have hobj_cont : Continuous obj := (continuous_const.inner
    (continuous_id.sub continuous_const)).add (continuous_const.mul hbreg_cont)
  let ℓ : EuclideanSpace ℝ ι →L[ℝ] ℝ := innerSL ℝ (gradient f x) - L • fderiv ℝ h x
  let c₀ : ℝ := -⟪gradient f x, x⟫_ℝ - L * h x + L * fderiv ℝ h x x
  have hobj_eq : ∀ y : EuclideanSpace ℝ ι, obj y = L * h y + ℓ y + c₀ := fun y ↦ by
    simp only [obj, bregmanDivergence_def, ℓ, c₀, sub_apply, smul_apply,
      innerSL_apply_apply, smul_eq_mul, inner_sub_right, map_sub]; ring
  obtain ⟨R₀, hR₀⟩ := (isSupercoercive_iff h).mp hh_coerc ((‖ℓ‖ + 1) / L)
  let R : ℝ := max (max R₀ 1) (-c₀)
  have hnorm_bound : ∀ y : EuclideanSpace ℝ ι, obj y ≤ obj x → ‖y‖ ≤ R := fun y hy ↦ by
    rw [hobj_x] at hy; by_contra hlt; push Not at hlt
    have hypos : 0 < ‖y‖ :=
      zero_lt_one.trans (lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hlt)
    have hLh : (‖ℓ‖ + 1) * ‖y‖ < L * h y := by
      have h1 := mul_lt_mul_of_pos_left ((lt_div_iff₀ hypos).mp
        (hR₀ y (lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hlt))) hL
      have h2 : L * ((‖ℓ‖ + 1) / L * ‖y‖) = (‖ℓ‖ + 1) * ‖y‖ := by field_simp [hL.ne']
      linarith
    have hℓ_le : -‖ℓ‖ * ‖y‖ ≤ ℓ y := by
      linarith [(abs_le.mp ((Real.norm_eq_abs _).symm ▸ ℓ.le_opNorm y)).1]
    have hgt_zero : 0 < obj y := by rw [hobj_eq]; linarith [lt_of_le_of_lt (le_max_right _ _) hlt]
    exact hgt_zero.not_ge hy
  let K : Set (EuclideanSpace ℝ ι) := sparseSet ι s ∩ {y | obj y ≤ obj x}
  have hxK : x ∈ K := ⟨hx, show obj x ≤ obj x from le_rfl⟩
  obtain ⟨xNext, hxNext_K, hxNext_min⟩ := (Metric.isCompact_of_isClosed_isBounded
    ((isClosed_sparseSet ι s).inter (isClosed_le hobj_cont continuous_const))
    (isBounded_iff_forall_norm_le.mpr ⟨R, fun y hy ↦ hnorm_bound y hy.2⟩)).exists_isMinOn
    ⟨x, hxK⟩ hobj_cont.continuousOn
  refine ⟨xNext, hxNext_K.1, fun y hy ↦ ?_⟩; change obj xNext ≤ obj y
  by_cases hy_le : obj y ≤ obj x
  · exact hxNext_min ⟨hy, hy_le⟩
  · exact (hxNext_min hxK).trans (not_le.mp hy_le).le

end AlgorithmAndSupercoercivity

/-! ### 2. Fenchel-Conjugate Characterization of Bregman Stationarity & Counterexamples -/

section StationaryCharacterization

private lemma exists_isMinOn_real_subproblem {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_coerc : Tendsto (fun t : ℝ ↦ g t / |t|) (cobounded ℝ) atTop)
    {L : ℝ} (hL : 0 < L) (a x₀ : ℝ) (hg_diff : DifferentiableAt ℝ g x₀) :
    ∃ u : ℝ, IsMinOn (fun z : ℝ ↦ a * (z - x₀) + L * bregmanDivergence g z x₀) Set.univ u := by
  let φ : ℝ → ℝ := fun z ↦ a * (z - x₀) + L * bregmanDivergence g z x₀
  let c₁ : ℝ := a - L * deriv g x₀; let c₀ : ℝ := -a * x₀ - L * g x₀ + L * deriv g x₀ * x₀
  have hφ_eq : ∀ z : ℝ, φ z = L * g z + c₁ * z + c₀ := fun z ↦ by
    dsimp only [φ, c₁, c₀]; rw [bregmanDivergence_real_eq hg_diff z]; ring
  have hφ_cont : Continuous φ := by
    rw [show φ = fun z ↦ L * g z + c₁ * z + c₀ from funext hφ_eq]; fun_prop
  obtain ⟨R₀, hR₀⟩ :=
    (tendsto_cobounded_atTop_iff (fun t : ℝ ↦ g t / |t|)).mp hg_coerc ((|c₁| + 1) / L)
  let R : ℝ := max (max R₀ 1) (φ 0 - c₀)
  have hR0 : 0 ≤ R := zero_le_one.trans ((le_max_right _ _).trans (le_max_left _ _))
  have h0_mem : (0 : ℝ) ∈ Icc (-R) R := ⟨neg_nonpos.mpr hR0, hR0⟩
  obtain ⟨u, _, hu_min⟩ := isCompact_Icc.exists_isMinOn ⟨0, h0_mem⟩ hφ_cont.continuousOn
  refine ⟨u, fun z _ ↦ ?_⟩; change φ u ≤ φ z
  by_cases hz : z ∈ Icc (-R) R
  · exact hu_min hz
  · rw [mem_Icc, not_and_or, not_le, not_le] at hz
    have hRz : R < |z| := by
      rcases hz with hlt | hgt
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; exact hgt
    have hzR₀ : R₀ < ‖z‖ := by
      rw [Real.norm_eq_abs]; exact lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hRz
    have hLg : (|c₁| + 1) * |z| < L * g z := by
      have h1 := mul_lt_mul_of_pos_left ((lt_div_iff₀ (lt_of_le_of_lt hR0 hRz)).mp (hR₀ z hzR₀)) hL
      have h2 : L * ((|c₁| + 1) / L * |z|) = (|c₁| + 1) * |z| := by field_simp [hL.ne']
      linarith
    have hc₁z : -|c₁| * |z| ≤ c₁ * z := by
      have h1 : -(c₁ * z) ≤ |c₁ * z| := neg_le_abs (c₁ * z); rw [abs_mul] at h1; linarith
    have hφ0 : φ u ≤ φ 0 := hu_min h0_mem
    have hRc : φ 0 - c₀ < |z| := lt_of_le_of_lt (le_max_right _ _) hRz
    rw [hφ_eq z]; linarith

private lemma deriv_eq_of_isMinOn_real_subproblem {g : ℝ → ℝ} (hg_diff : Differentiable ℝ g)
    {L : ℝ} (hL : 0 < L) (a x₀ u : ℝ)
    (hu : IsMinOn (fun z : ℝ ↦ a * (z - x₀) + L * bregmanDivergence g z x₀) Set.univ u) :
    deriv g u = deriv g x₀ - a / L := by
  have hlin : HasDerivAt (fun z : ℝ ↦ z - x₀) 1 u := by simpa using (hasDerivAt_id u).sub_const x₀
  have hderiv : HasDerivAt (fun z : ℝ ↦ a * (z - x₀) + L * bregmanDivergence g z x₀)
      (a + L * (deriv g u - deriv g x₀)) u := by
    convert (hlin.const_mul a).add ((hasDerivAt_bregmanDivergence_real hg_diff x₀ u).const_mul L)
      using 1; ring
  have hloc : IsLocalMin (fun z : ℝ ↦ a * (z - x₀) + L * bregmanDivergence g z x₀) u :=
    Eventually.of_forall fun z ↦ hu (mem_univ z)
  have hzero : a + L * (deriv g u - deriv g x₀) = 0 := hloc.hasDerivAt_eq_zero hderiv
  have hL0 : L ≠ 0 := hL.ne'; field_simp; linarith

private lemma fenchelConjugate_real_eq_of_deriv_eq {g : ℝ → ℝ} (hg_conv : ConvexOn ℝ Set.univ g)
    {u q : ℝ} (hg_diff : DifferentiableAt ℝ g u) (hq : deriv g u = q) :
    TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) (fun t : ℝ ↦ (g t : EReal)) q =
      ((u * q - g u : ℝ) : EReal) := by
  have hmem : q ∈ TauCeti.subdifferential (LinearMap.mul ℝ ℝ) (fun t : ℝ ↦ (g t : EReal)) u := by
    rw [TauCeti.mem_subdifferential_coe_iff]; intro z
    have htan := ConvexOn.inner_gradient_sub_le hg_conv hg_diff z
    have hgrad : gradient g u = q := by
      rw [gradient_eq_deriv]
      simpa using hq
    rw [hgrad, Real.inner_apply] at htan
    simp only [LinearMap.mul_apply']; linarith
  simpa [LinearMap.mul_apply', EReal.coe_sub] using
    TauCeti.fenchelConjugate_eq_of_mem_subdifferential (LinearMap.mul ℝ ℝ) hmem

private lemma subproblem_gain_eq_fenchelConjugate {g : ℝ → ℝ}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_diff : Differentiable ℝ g)
    {L : ℝ} (hL : 0 < L) (a x₀ u : ℝ)
    (hu : IsMinOn (fun z : ℝ ↦ a * (z - x₀) + L * bregmanDivergence g z x₀) Set.univ u) :
    (((a * (0 - x₀) + L * bregmanDivergence g 0 x₀ -
        (a * (u - x₀) + L * bregmanDivergence g u x₀)) / L : ℝ) : EReal) =
      TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) (fun t : ℝ ↦ (g t : EReal))
        (deriv g x₀ - a / L) + (g 0 : EReal) := by
  rw [fenchelConjugate_real_eq_of_deriv_eq hg_conv (hg_diff u)
    (deriv_eq_of_isMinOn_real_subproblem hg_diff hL a x₀ u hu), ← EReal.coe_add]
  congr 1; rw [bregmanDivergence_real_eq (hg_diff x₀) 0, bregmanDivergence_real_eq (hg_diff x₀) u]
  have hL0 : L ≠ 0 := hL.ne'; field_simp; ring

private lemma subproblem_gain_le_iff_fenchelConjugate {gi gj : ℝ → ℝ}
    (hgi_conv : ConvexOn ℝ Set.univ gi) (hgj_conv : ConvexOn ℝ Set.univ gj)
    (hgi_diff : Differentiable ℝ gi) (hgj_diff : Differentiable ℝ gj)
    {L : ℝ} (hL : 0 < L) {aj xi ui uj : ℝ}
    (hui : IsMinOn (fun z : ℝ ↦ 0 * (z - xi) + L * bregmanDivergence gi z xi) Set.univ ui)
    (huj : IsMinOn (fun z : ℝ ↦ aj * (z - 0) + L * bregmanDivergence gj z 0) Set.univ uj) :
    ((aj * (0 - 0) + L * bregmanDivergence gj 0 0) -
        (aj * (uj - 0) + L * bregmanDivergence gj uj 0)) ≤
      ((0 * (0 - xi) + L * bregmanDivergence gi 0 xi) -
        (0 * (ui - xi) + L * bregmanDivergence gi ui xi)) ↔
      TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) (fun t ↦ (gj t : EReal))
          (deriv gj 0 - aj / L) + (gj 0 : EReal) ≤
        TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) (fun t ↦ (gi t : EReal))
          (deriv gi xi) + (gi 0 : EReal) := by
  have hcj := subproblem_gain_eq_fenchelConjugate hgj_conv hgj_diff hL aj 0 uj huj
  have hci := subproblem_gain_eq_fenchelConjugate hgi_conv hgi_diff hL 0 xi ui hui
  rw [zero_div, sub_zero] at hci
  rw [← hcj, ← hci, EReal.coe_le_coe_iff, div_le_div_iff_of_pos_right hL]

private lemma gradient_eq_zero_of_isMinOn_sparse {ι : Type*} [Fintype ι]
    {f : EuclideanSpace ℝ ι → ℝ} {h_i : ι → ℝ → ℝ}
    (hh_diff : ∀ i : ι, Differentiable ℝ (h_i i))
    {L : ℝ} {s : ℕ} {x : EuclideanSpace ℝ ι} (hx : x ∈ sparseSet ι s)
    (hmin : IsMinOn (fun y : EuclideanSpace ℝ ι ↦ ⟪gradient f x, y - x⟫_ℝ +
      L * bregmanDivergence (fun z : EuclideanSpace ℝ ι ↦ ∑ i : ι, h_i i (z i)) y x)
      (sparseSet ι s) x)
    {k : ι} (hk : k ∈ activeSupport x ∨ EuclideanSpace.l0Norm x < s) : gradient f x k = 0 := by
  classical
  let φ : ι → ℝ → ℝ :=
    fun i z ↦ gradient f x i * (z - x i) + L * bregmanDivergence (h_i i) z (x i)
  have hloc : IsLocalMin (fun t : ℝ ↦ φ k (x k + t)) 0 := by
    refine Eventually.of_forall fun t ↦ ?_; change φ k (x k + 0) ≤ φ k (x k + t); rw [add_zero]
    set y : EuclideanSpace ℝ ι := x + t • EuclideanSpace.single k (1 : ℝ)
    have hy_mem : y ∈ sparseSet ι s := by
      rw [mem_sparseSet_iff, ← card_activeSupport_eq_l0Norm]
      rcases hk with hk_act | hlt
      · refine (Finset.card_le_card fun i hi ↦ ?_).trans
          (by rw [card_activeSupport_eq_l0Norm]; exact mem_sparseSet_iff.mp hx)
        rw [mem_activeSupport_iff] at hi ⊢
        by_cases hik : i = k
        · exact hik ▸ (mem_activeSupport_iff.mp hk_act)
        · simpa [y, PiLp.single_apply, hik] using hi
      · refine (Finset.card_le_card (s := activeSupport y) (t := insert k (activeSupport x))
          fun i hi ↦ ?_).trans ((Finset.card_insert_le _ _).trans
          (by rw [card_activeSupport_eq_l0Norm]; omega))
        rw [mem_activeSupport_iff] at hi; rw [Finset.mem_insert, mem_activeSupport_iff]
        by_cases hik : i = k
        · exact Or.inl hik
        · exact Or.inr (by simpa [y, PiLp.single_apply, hik] using hi)
    have hle := hmin hy_mem; dsimp only [Set.mem_ofPred_eq] at hle
    simp only [sub_self, inner_zero_right, bregmanDivergence_self, mul_zero, add_zero] at hle
    rw [separable_bregman_subproblem_eq f h_i hh_diff L x y] at hle
    have hsum : ∑ i : ι, φ i (y i) = φ k (x k + t) := by
      rw [← Finset.add_sum_erase Finset.univ (fun i ↦ φ i (y i)) (Finset.mem_univ k)]
      have hyk : y k = x k + t := by simp [y]
      have hrest : ∑ i ∈ Finset.univ.erase k, φ i (y i) = 0 := Finset.sum_eq_zero fun i hi ↦ by
        have hyi : y i = x i := by simp [y, (Finset.mem_erase.mp hi).1]
        rw [hyi]; simp [φ]
      rw [hyk, hrest, add_zero]
    have hφx : φ k (x k) = 0 := by simp [φ]
    linarith
  have hderiv : HasDerivAt (fun t : ℝ ↦ φ k (x k + t)) (gradient f x k) 0 := by
    have hshift : HasDerivAt (fun t : ℝ ↦ x k + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add (x k)
    have hbreg : HasDerivAt (fun t : ℝ ↦ bregmanDivergence (h_i k) (x k + t) (x k))
        ((deriv (h_i k) (x k + 0) - deriv (h_i k) (x k)) * 1) 0 :=
      (hasDerivAt_bregmanDivergence_real (hh_diff k) (x k) (x k + 0)).comp_of_eq 0 hshift rfl
    have hlin : HasDerivAt (fun t : ℝ ↦ gradient f x k * (x k + t - x k))
        (gradient f x k * 1) 0 := by
      rw [show (fun t : ℝ ↦ gradient f x k * (x k + t - x k)) = fun t : ℝ ↦ gradient f x k * t
        from funext fun t ↦ by ring]
      exact (hasDerivAt_id (0 : ℝ)).const_mul (gradient f x k)
    convert hlin.add (hbreg.const_mul L) using 1; simp only [add_zero, sub_self, mul_zero, mul_one]
  exact hloc.hasDerivAt_eq_zero hderiv

/-- **Sharp Fenchel-conjugate characterization of Bregman stationarity**: for `0 < L`, a separable
potential `h(z) = ∑ i, h_i i (z i)` with `C^1`, convex, 1D-supercoercive components `h_i i`, and
`x ∈ C_s`, `x` is `L`-Bregman stationary if and only if `∇_i f(x) = 0` on `I_1(x)` and either:
- `‖x‖_0 < s` and `∇_j f(x) = 0` on `I_0(x)`, or
- `‖x‖_0 = s` and `h_j^*(h_j'(0) - ∇_j f(x) / L) + h_j(0) ≤ h_i^*(h_i'(x_i)) + h_i(0)` for all
  `i ∈ I_1(x)` and `j ∈ I_0(x)`. -/
theorem isBregmanStationary_iff_fenchelConjugate {ι : Type*} [Fintype ι]
    (f : EuclideanSpace ℝ ι → ℝ) {h_i : ι → ℝ → ℝ} {L : ℝ} {s : ℕ}
    {x : EuclideanSpace ℝ ι} (hL : 0 < L)
    (hh_c1 : ∀ i : ι, ContDiff ℝ 1 (h_i i))
    (hh_conv : ∀ i : ι, ConvexOn ℝ Set.univ (h_i i))
    (hh_coerc : ∀ i : ι, Tendsto (fun t : ℝ ↦ h_i i t / |t|) (cobounded ℝ) atTop)
    (hx : x ∈ sparseSet ι s) :
    IsBregmanStationary f (fun z : EuclideanSpace ℝ ι ↦ ∑ i : ι, h_i i (z i)) L s x ↔
      (∀ i ∈ activeSupport x, gradient f x i = 0) ∧
      ((EuclideanSpace.l0Norm x < s ∧ ∀ j ∈ zeroSupport x, gradient f x j = 0) ∨
       (EuclideanSpace.l0Norm x = s ∧ ∀ i ∈ activeSupport x, ∀ j ∈ zeroSupport x,
         TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) (fun t ↦ (h_i j t : EReal))
           (deriv (h_i j) 0 - gradient f x j / L) + (h_i j 0 : EReal) ≤
         TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) (fun t ↦ (h_i i t : EReal))
           (deriv (h_i i) (x i)) + (h_i i 0 : EReal))) := by
  classical
  have hh_diff : ∀ i : ι, Differentiable ℝ (h_i i) := fun i ↦ (hh_c1 i).differentiable one_ne_zero
  have hh_cont : ∀ i : ι, Continuous (h_i i) := fun i ↦ (hh_c1 i).continuous
  have hbreg_nn : ∀ (i : ι) (a b : ℝ), 0 ≤ bregmanDivergence (h_i i) a b := fun i ↦
    (convexOn_univ_iff_bregmanDivergence_nonneg (hh_diff i)).mp (hh_conv i)
  let φ : ι → ℝ → ℝ :=
    fun i z ↦ gradient f x i * (z - x i) + L * bregmanDivergence (h_i i) z (x i)
  have hφ_self : ∀ i : ι, φ i (x i) = 0 := fun i ↦ by simp [φ]
  constructor
  · rintro ⟨hx_le, hmin⟩
    have hact : ∀ i ∈ activeSupport x, gradient f x i = 0 :=
      fun i hi ↦ gradient_eq_zero_of_isMinOn_sparse hh_diff hx hmin (Or.inl hi)
    refine ⟨hact, ?_⟩
    rcases lt_or_eq_of_le (mem_sparseSet_iff.mp hx_le) with hl0 | hl0
    · exact Or.inl ⟨hl0, fun j _ ↦ gradient_eq_zero_of_isMinOn_sparse hh_diff hx hmin (Or.inr hl0)⟩
    · refine Or.inr ⟨hl0, fun i hi j hj ↦ ?_⟩
      obtain ⟨uj, huj⟩ := exists_isMinOn_real_subproblem (hh_cont j) (hh_coerc j) hL
        (gradient f x j) (x j) (hh_diff j (x j))
      have hxj : x j = 0 := mem_zeroSupport_iff.mp hj
      have hij : i ≠ j := fun h ↦ (mem_activeSupport_iff.mp hi) (h ▸ hxj)
      set y : EuclideanSpace ℝ ι := x - EuclideanSpace.single i (x i) + EuclideanSpace.single j uj
      have hy_mem : y ∈ sparseSet ι s := by
        rw [mem_sparseSet_iff, ← card_activeSupport_eq_l0Norm]
        have hsub : activeSupport y ⊆ insert j ((activeSupport x).erase i) := fun k hk ↦ by
          rw [mem_activeSupport_iff] at hk
          rw [Finset.mem_insert, Finset.mem_erase, mem_activeSupport_iff]
          by_cases hkj : k = j
          · exact Or.inl hkj
          · right; by_cases hki : k = i
            · exact False.elim (hk (by simp [y, hki, hij]))
            · exact ⟨hki, by simpa [y, PiLp.single_apply, hki, hkj] using hk⟩
        have hs1 : 1 ≤ s := by
          rw [← hl0, ← card_activeSupport_eq_l0Norm]; exact Finset.one_le_card.mpr ⟨i, hi⟩
        have herase : ((activeSupport x).erase i).card = s - 1 := by
          rw [Finset.card_erase_of_mem hi, card_activeSupport_eq_l0Norm, hl0]
        exact (Finset.card_le_card hsub).trans
          ((Finset.card_insert_le _ _).trans (by rw [herase]; omega))
      have hle := hmin hy_mem; dsimp only [Set.mem_ofPred_eq] at hle
      simp only [sub_self, inner_zero_right, bregmanDivergence_self, mul_zero, add_zero] at hle
      rw [separable_bregman_subproblem_eq f h_i hh_diff L x y] at hle
      have hsum : ∑ k : ι, φ k (y k) = φ i 0 + φ j uj := by
        rw [← Finset.add_sum_erase Finset.univ (fun k ↦ φ k (y k)) (Finset.mem_univ i),
          ← Finset.add_sum_erase (Finset.univ.erase i) (fun k ↦ φ k (y k))
            (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
        have hrest : ∑ k ∈ (Finset.univ.erase i).erase j, φ k (y k) = 0 :=
          Finset.sum_eq_zero fun k hk ↦ by
            rw [Finset.mem_erase, Finset.mem_erase] at hk
            have hyk : y k = x k := by simp [y, hk.2.1, hk.1]
            rw [hyk, hφ_self k]
        have hyi : y i = 0 := by simp [y, hij.symm]
        have hyj : y j = uj := by simp [y, hij, hxj]
        rw [hrest, hyi, hyj, add_zero]
      have hui : IsMinOn (fun z : ℝ ↦ 0 * (z - x i) + L * bregmanDivergence (h_i i) z (x i))
          Set.univ (x i) := fun z _ ↦ by
        change 0 * (x i - x i) + L * bregmanDivergence (h_i i) (x i) (x i) ≤
          0 * (z - x i) + L * bregmanDivergence (h_i i) z (x i)
        simp only [sub_self, zero_mul, bregmanDivergence_self, mul_zero, add_zero, zero_add]
        exact mul_nonneg hL.le (hbreg_nn i z (x i))
      have huj' : IsMinOn
          (fun z : ℝ ↦ gradient f x j * (z - 0) + L * bregmanDivergence (h_i j) z 0)
          Set.univ uj := by simpa only [hxj] using huj
      refine (subproblem_gain_le_iff_fenchelConjugate (hh_conv i) (hh_conv j) (hh_diff i)
        (hh_diff j) hL hui huj').mp ?_
      rw [hsum] at hle; dsimp only [φ] at hle; rw [hxj, hact i hi] at hle
      simp only [sub_self, bregmanDivergence_self, mul_zero, add_zero, zero_mul, zero_add,
        sub_zero] at hle ⊢; linarith
  · rintro ⟨hact, ⟨_, hzero⟩ | ⟨hl0, hswap⟩⟩
    · refine ⟨hx, fun y _ ↦ ?_⟩; dsimp only [Set.mem_ofPred_eq]
      simp only [sub_self, inner_zero_right, bregmanDivergence_self, mul_zero, add_zero]
      rw [separable_bregman_subproblem_eq f h_i hh_diff L x y]
      refine Finset.sum_nonneg fun k _ ↦ ?_
      have hgk : gradient f x k = 0 :=
        if hk : k ∈ activeSupport x then hact k hk else hzero k (notMem_activeSupport_iff.mp hk)
      simp only [hgk, zero_mul, zero_add]; exact mul_nonneg hL.le (hbreg_nn k (y k) (x k))
    · choose u hu using fun k : ι ↦ exists_isMinOn_real_subproblem (hh_cont k) (hh_coerc k) hL
        (gradient f x k) (x k) (hh_diff k (x k))
      let u' : ι → ℝ := fun k ↦ if k ∈ activeSupport x then x k else u k
      have hu' : ∀ k : ι, IsMinOn (fun z : ℝ ↦ φ k z) Set.univ (u' k) := fun k ↦ by
        by_cases hk : k ∈ activeSupport x
        · simp only [u', hk, ite_true]; intro z _; change φ k (x k) ≤ φ k z
          rw [hφ_self k]; simp only [φ, hact k hk, zero_mul, zero_add]
          exact mul_nonneg hL.le (hbreg_nn k z (x k))
        · simp only [u', hk, ite_false]; exact hu k
      have hS_card : (activeSupport x).card = min s (Fintype.card ι) := by
        rw [card_activeSupport_eq_l0Norm, hl0, min_eq_left (hl0 ▸ EuclideanSpace.l0Norm_le_card x)]
      have hS_top : ∀ i ∈ activeSupport x, ∀ j ∉ activeSupport x,
          φ j 0 - φ j (u' j) ≤ φ i 0 - φ i (u' i) := fun i hi j hj_not ↦ by
        have hj := notMem_activeSupport_iff.mp hj_not; have hxj := mem_zeroSupport_iff.mp hj
        have hui : IsMinOn (fun z : ℝ ↦ 0 * (z - x i) + L * bregmanDivergence (h_i i) z (x i))
            Set.univ (u' i) := by have h := hu' i; simpa only [φ, hact i hi] using h
        have huj : IsMinOn
            (fun z : ℝ ↦ gradient f x j * (z - 0) + L * bregmanDivergence (h_i j) z 0)
            Set.univ (u' j) := by have h := hu' j; simpa only [φ, hxj] using h
        have hle := (subproblem_gain_le_iff_fenchelConjugate (hh_conv i) (hh_conv j) (hh_diff i)
          (hh_diff j) hL hui huj).mpr (hswap i hi j hj)
        dsimp only [φ]; rw [hxj, hact i hi]; exact hle
      have htop := isMinOn_separable_bregman_of_top_s f h_i hh_diff L s x u' hu'
        (activeSupport x) hS_card hS_top
      dsimp only at htop
      have hyStar_eq : WithLp.toLp 2 (fun i ↦ if i ∈ activeSupport x then u' i else 0) = x := by
        ext k; rw [PiLp.toLp_apply]
        by_cases hk : k ∈ activeSupport x
        · simp only [u', hk, ↓reduceIte]
        · have hxk := (mem_zeroSupport_iff.mp (notMem_activeSupport_iff.mp hk)).symm
          simp only [hk, ↓reduceIte, hxk]
      rw [hyStar_eq] at htop; exact ⟨hx, htop.2⟩

/-- Specialization of the Fenchel-conjugate Bregman stationarity characterization when `‖x‖_0 = s`
and `h_i i 0 = 0` for all `i`. -/
theorem isBregmanStationary_iff_fenchelConjugate_of_zero_eq {ι : Type*} [Fintype ι]
    (f : EuclideanSpace ℝ ι → ℝ) {h_i : ι → ℝ → ℝ} {L : ℝ} {s : ℕ}
    {x : EuclideanSpace ℝ ι} (hL : 0 < L)
    (hh_c1 : ∀ i : ι, ContDiff ℝ 1 (h_i i))
    (hh_conv : ∀ i : ι, ConvexOn ℝ Set.univ (h_i i))
    (hh_coerc : ∀ i : ι, Tendsto (fun t : ℝ ↦ h_i i t / |t|) (cobounded ℝ) atTop)
    (hh_zero : ∀ i : ι, h_i i 0 = 0)
    (hx_eq : EuclideanSpace.l0Norm x = s) :
    IsBregmanStationary f (fun z : EuclideanSpace ℝ ι ↦ ∑ i : ι, h_i i (z i)) L s x ↔
      (∀ i ∈ activeSupport x, gradient f x i = 0) ∧
      (∀ i ∈ activeSupport x, ∀ j ∈ zeroSupport x,
        TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) (fun t ↦ (h_i j t : EReal))
          (deriv (h_i j) 0 - gradient f x j / L) ≤
        TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) (fun t ↦ (h_i i t : EReal))
          (deriv (h_i i) (x i))) := by
  rw [isBregmanStationary_iff_fenchelConjugate f hL hh_c1 hh_conv hh_coerc
    (mem_sparseSet_iff.mpr hx_eq.le)]
  simp only [hx_eq, lt_self_iff_false, false_and, true_and, false_or, hh_zero, EReal.coe_zero,
    add_zero]

private lemma hasGradientAt_sum_weighted_sq {ι : Type*} [Fintype ι]
    (w c : ι → ℝ) (z : EuclideanSpace ℝ ι) :
    HasGradientAt (fun y : EuclideanSpace ℝ ι ↦ ∑ i : ι, w i * (y i - c i) ^ 2)
      (WithLp.toLp 2 (fun i ↦ 2 * w i * (z i - c i))) z := by
  rw [hasGradientAt_iff_hasFDerivAt_innerSL]
  have hterm : ∀ i ∈ (Finset.univ : Finset ι),
      HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ w i * (y i - c i) ^ 2)
        (w i • (2 • (z i - c i) ^ (2 - 1)) • coordCLM i) z := fun i _ ↦
    (((coordCLM i).hasFDerivAt.sub_const (c i)).pow 2).const_mul (w i)
  refine ((HasFDerivAt.sum hterm).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ by simp)).congr_fderiv ?_
  ext v; simp only [innerSL_apply_apply, PiLp.inner_apply, sum_apply, smul_apply, coordCLM_apply,
    smul_eq_mul, RCLike.inner_apply, conj_trivial]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; ring

private lemma contDiff_sum_weighted_sq {ι : Type*} [Fintype ι] (w c : ι → ℝ) :
    ContDiff ℝ 1 (fun y : EuclideanSpace ℝ ι ↦ ∑ i : ι, w i * (y i - c i) ^ 2) :=
  ContDiff.sum fun i _ ↦ contDiff_const.mul (((coordCLM i).contDiff.sub contDiff_const).pow 2)

private lemma strongConvexOn_sum_weighted_sq {ι : Type*} [Fintype ι]
    {w : ι → ℝ} (c : ι → ℝ) {m : ℝ} (hm : ∀ i : ι, m / 2 ≤ w i) :
    StrongConvexOn Set.univ m (fun y : EuclideanSpace ℝ ι ↦ ∑ i : ι, w i * (y i - c i) ^ 2) := by
  rw [strongConvexOn_iff_inner_sub_le_of_hasGradientAt convex_univ
    (fun z _ ↦ hasGradientAt_sum_weighted_sq w c z)]
  intro x _ y _; rw [EuclideanSpace.real_norm_sq_eq, PiLp.inner_apply, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
  linarith [mul_le_mul_of_nonneg_right (by linarith [hm i] : m ≤ 2 * w i) (sq_nonneg (y i - x i))]

private lemma strictConvexOn_sum_weighted_sq {ι : Type*} [Fintype ι]
    {w : ι → ℝ} (c : ι → ℝ) (hw : ∀ i : ι, 0 < w i) :
    StrictConvexOn ℝ Set.univ (fun y : EuclideanSpace ℝ ι ↦ ∑ i : ι, w i * (y i - c i) ^ 2) := by
  rw [strictConvexOn_iff_inner_sub_pos_of_hasGradientAt convex_univ
    (fun z _ ↦ hasGradientAt_sum_weighted_sq w c z)]
  intro x _ y _ hxy
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : ι, x i₀ ≠ y i₀ := by
    by_contra hall; push Not at hall; exact hxy (PiLp.ext hall)
  rw [PiLp.inner_apply]
  refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · simp only [PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
    linarith [mul_nonneg (by linarith [hw i] : 0 ≤ 2 * w i) (sq_nonneg (y i - x i))]
  · simp only [PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
    linarith [mul_pos (by linarith [hw i₀] : 0 < 2 * w i₀)
      (sq_pos_of_ne_zero (sub_ne_zero.mpr hi₀.symm))]

private lemma fenchelConjugate_quad_add_const {a : ℝ} (ha : 0 < a) (b q : ℝ) :
    TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) (fun t : ℝ ↦ ((a * t ^ 2 + b : ℝ) : EReal)) q =
      ((q ^ 2 / (4 * a) - b : ℝ) : EReal) := by
  let g : ℝ → ℝ := fun t ↦ a * t ^ 2 + b
  have hg_conv : ConvexOn ℝ Set.univ g :=
    ((Even.convexOn_pow (by decide : Even 2)).smul ha.le).add (convexOn_const b convex_univ)
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (2 * a * t) t := fun t ↦ by
    convert ((hasDerivAt_pow 2 t).const_mul a).add_const b using 1; ring
  have hdu : deriv g (q / (2 * a)) = q := by
    rw [(hg_deriv (q / (2 * a))).deriv]; field_simp [ha.ne']
  rw [fenchelConjugate_real_eq_of_deriv_eq hg_conv (hg_deriv _).differentiableAt hdu]
  congr 1; dsimp only [g]; field_simp [ha.ne']; ring

private lemma deriv_quad_add_const (a b t : ℝ) :
    deriv (fun u : ℝ ↦ a * u ^ 2 + b) t = 2 * a * t := by
  have hd : HasDerivAt (fun u : ℝ ↦ a * u ^ 2 + b) (2 * a * t) t := by
    convert ((hasDerivAt_pow 2 t).const_mul a).add_const b using 1; ring
  exact hd.deriv

private lemma fin2_half_sq_add_const_props (b : Fin 2 → ℝ) :
    let h_i : Fin 2 → ℝ → ℝ := fun i t ↦ (1 / 2 : ℝ) * t ^ 2 + b i
    let h : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ ∑ i : Fin 2, h_i i (z i)
    (∀ i, ContDiff ℝ 1 (h_i i)) ∧ (∀ i, StrictConvexOn ℝ Set.univ (h_i i)) ∧
      StrictConvexOn ℝ Set.univ h ∧ IsSupercoercive h := by
  intro h_i h; let w : Fin 2 → ℝ := fun _ ↦ 1 / 2
  have hh_eq : h = fun z : EuclideanSpace ℝ (Fin 2) ↦
      (∑ i : Fin 2, w i * (z i - 0) ^ 2) + (b 0 + b 1) := by
    ext z; simp [h, h_i, w, Fin.sum_univ_two]; ring
  have hh_sc : StrictConvexOn ℝ Set.univ h := hh_eq ▸
    (strictConvexOn_sum_weighted_sq (fun _ ↦ 0) (fun _ ↦ by norm_num [w])).add_const (b 0 + b 1)
  have hh_strong : StrongConvexOn Set.univ 1 h := by
    rw [hh_eq, strongConvexOn_iff_convex]
    have hq := strongConvexOn_iff_convex.mp (strongConvexOn_sum_weighted_sq (fun _ ↦ 0)
      (fun _ ↦ by norm_num [w]) : StrongConvexOn Set.univ 1
        (fun z : EuclideanSpace ℝ (Fin 2) ↦ ∑ i : Fin 2, w i * (z i - 0) ^ 2))
    convert hq.add (convexOn_const (b 0 + b 1) convex_univ) using 1; ext z; simp; ring
  have hsc_i : ∀ i, StrictConvexOn ℝ Set.univ (h_i i) := fun i ↦ by
    rw [strictConvexOn_iff_strictMono_deriv (g := fun t : ℝ ↦ t) fun t ↦ by
      convert ((hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ)).add_const (b i) using 1; ring]
    exact fun x y hxy ↦ hxy
  exact ⟨fun _ ↦ (contDiff_const.mul (contDiff_id.pow 2)).add contDiff_const, hsc_i, hh_sc,
    isSupercoercive_of_strongConvexOn zero_lt_one hh_strong
      (hh_eq ▸ (contDiff_sum_weighted_sq w (fun _ ↦ 0)).add contDiff_const)⟩

private lemma not_isBregmanStationary_fin2_quad (c b : Fin 2 → ℝ) (s : ℕ)
    (y : EuclideanSpace ℝ (Fin 2)) (hy : y ∈ sparseSet (Fin 2) s)
    (hlt : (1 - c 0) * (y 0 - 1) + (1 / 2) * (y 0 - 1) ^ 2 +
      (0 - c 1) * y 1 + (1 / 2) * (y 1) ^ 2 < 0) :
    let w : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ ∑ i : Fin 2, w i * (z i - c i) ^ 2
    let h_i : Fin 2 → ℝ → ℝ := fun i t ↦ (1 / 2 : ℝ) * t ^ 2 + b i
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    ¬ IsBregmanStationary f (fun z ↦ ∑ i : Fin 2, h_i i (z i)) 1 s x := by
  intro w f h_i x ⟨_, hmin⟩
  have hle := hmin hy; dsimp only [Set.mem_ofPred_eq] at hle
  simp only [sub_self, inner_zero_right, bregmanDivergence_self, mul_zero, add_zero] at hle
  rw [separable_bregman_subproblem_eq f h_i (fun _ ↦ by fun_prop) 1 x y,
    (hasGradientAt_sum_weighted_sq w c x).gradient] at hle
  simp only [Fin.sum_univ_two, h_i, bregmanDivergence_quad_add_const] at hle
  change 0 ≤ 2 * (1 / 2) * (1 - c 0) * (y 0 - 1) + 1 * (1 / 2 * (y 0 - 1) ^ 2) +
    (2 * (1 / 2) * (0 - c 1) * (y 1 - 0) + 1 * (1 / 2 * (y 1 - 0) ^ 2)) at hle; linarith

private lemma fin2_quad_counterexample_checks (c b : Fin 2 → ℝ)
    (hc0 : c 0 = 1) (hconj : (c 1) ^ 2 / 2 - b 1 ≤ 1 / 2 - b 0) :
    let w : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ ∑ i : Fin 2, w i * (z i - c i) ^ 2
    let h_i : Fin 2 → ℝ → ℝ := fun i t ↦ (1 / 2 : ℝ) * t ^ 2 + b i
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    (∀ i ∈ activeSupport x, gradient f x i = 0) ∧
    (∀ i ∈ activeSupport x, ∀ j ∈ zeroSupport x,
      TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) (fun t ↦ (h_i j t : EReal))
        (deriv (h_i j) 0 - gradient f x j / 1) ≤
      TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) (fun t ↦ (h_i i t : EReal))
        (deriv (h_i i) (x i))) := by
  intro w f h_i x; have hgrad_x := (hasGradientAt_sum_weighted_sq w c x).gradient
  refine ⟨fun i hi ↦ ?_, fun i hi j hj ↦ ?_⟩
  · rcases i with ⟨_ | _ | _, _⟩
    · change (gradient f x) 0 = 0; rw [hgrad_x]; simp [w, x, hc0]
    · exact False.elim (mem_activeSupport_iff.mp hi rfl)
    · omega
  · rcases i with ⟨_ | _ | _, _⟩
    · rcases j with ⟨_ | _ | _, _⟩
      · exact absurd (mem_zeroSupport_iff.mp hj) (by norm_num [x])
      · change TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) (fun t ↦ (h_i 1 t : EReal))
            (deriv (h_i 1) 0 - gradient f x 1 / 1) ≤
          TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) (fun t ↦ (h_i 0 t : EReal))
            (deriv (h_i 0) (x 0))
        have hgj : gradient f x 1 = -c 1 := by
          rw [hgrad_x]; change 2 * w 1 * (x 1 - c 1) = -c 1; norm_num [w, x]
        have hx0 : x 0 = 1 := rfl; dsimp only [h_i]
        rw [deriv_quad_add_const, deriv_quad_add_const, hgj, hx0,
          fenchelConjugate_quad_add_const (by norm_num) (b 1),
          fenchelConjugate_quad_add_const (by norm_num) (b 0), EReal.coe_le_coe_iff]
        linarith [show (0 - -c 1 / 1) ^ 2 / (4 * (1 / 2 : ℝ)) = (c 1) ^ 2 / 2 by ring,
          show (2 * (1 / 2 : ℝ) * 1) ^ 2 / (4 * (1 / 2 : ℝ)) = 1 / 2 by ring]
      · omega
    · exact False.elim (mem_activeSupport_iff.mp hi rfl)
    · omega

private lemma fin2_quad_convex_and_relSmooth (c b : Fin 2 → ℝ) :
    let w : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ ∑ i : Fin 2, w i * (z i - c i) ^ 2
    let h_i : Fin 2 → ℝ → ℝ := fun i t ↦ (1 / 2 : ℝ) * t ^ 2 + b i
    let h : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ ∑ i : Fin 2, h_i i (z i)
    ConvexOn ℝ Set.univ f ∧ IsRelativelySmooth 1 h f := by
  intro w f h_i h
  have hf_conv : ConvexOn ℝ Set.univ f :=
    (strictConvexOn_sum_weighted_sq c (fun _ ↦ by norm_num [w])).convexOn
  refine ⟨hf_conv, zero_lt_one, ?_⟩
  let ℓ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
    c 0 • (coordCLM (0 : Fin 2)).toLinearMap + c 1 • (coordCLM (1 : Fin 2)).toLinearMap
  let cst : ℝ := b 0 + b 1 - (1 / 2) * (c 0 ^ 2 + c 1 ^ 2)
  rw [show (fun z : EuclideanSpace ℝ (Fin 2) ↦ 1 * h z - f z) = fun z ↦ ℓ z + cst from
    funext fun z ↦ by
      simp only [h, h_i, f, w, ℓ, cst, Fin.sum_univ_two, LinearMap.add_apply,
        LinearMap.smul_apply, ContinuousLinearMap.coe_coe, coordCLM_apply, smul_eq_mul]
      ring]
  exact (ℓ.convexOn convex_univ).add (convexOn_const cst convex_univ)

/-- **Counterexample 1 to the unadjusted Bregman stationarity characterization**: on `Fin 2` with
sparsity `s = 2` and `L = 1`, for the identical separable potential `h_i(t) = (1 / 2) t²` (so
`h_i(0) = 0`), `f(x) = (1 / 2)(x₀ - 1)² + (1 / 2)(x₁ - 1 / 2)²`, and `x = (1, 0)` (which has
`‖x‖_0 = 1 < 2`), both `∇_i f(x) = 0` on `I_1(x)` and the conjugate comparison between `I_1(x)` and
`I_0(x)` hold, yet `x` is not `1`-Bregman stationary. -/
theorem erratum_bpg_stationary_lt_sparsity_counterexample :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (h_i : Fin 2 → ℝ → ℝ)
      (x : EuclideanSpace ℝ (Fin 2)),
      let h : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ ∑ i : Fin 2, h_i i (z i)
      (∀ i j, h_i i = h_i j) ∧ (∀ i, h_i i 0 = 0) ∧
      (∀ i, ContDiff ℝ 1 (h_i i)) ∧ (∀ i, StrictConvexOn ℝ Set.univ (h_i i)) ∧
      StrictConvexOn ℝ Set.univ h ∧ IsSupercoercive h ∧ ContDiff ℝ 1 f ∧
      ConvexOn ℝ Set.univ f ∧ IsRelativelySmooth 1 h f ∧
      x ∈ sparseSet (Fin 2) 2 ∧ (∀ i ∈ activeSupport x, gradient f x i = 0) ∧
      (∀ i ∈ activeSupport x, ∀ j ∈ zeroSupport x,
        TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) (fun t ↦ (h_i j t : EReal))
          (deriv (h_i j) 0 - gradient f x j / 1) ≤
        TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) (fun t ↦ (h_i i t : EReal))
          (deriv (h_i i) (x i))) ∧ ¬ IsBregmanStationary f h 1 2 x := by
  let w : Fin 2 → ℝ := fun _ ↦ 1 / 2; let c : Fin 2 → ℝ := ![1, 1 / 2]
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ ∑ i : Fin 2, w i * (z i - c i) ^ 2
  let b : Fin 2 → ℝ := fun _ ↦ 0; let h_i : Fin 2 → ℝ → ℝ := fun i t ↦ (1 / 2 : ℝ) * t ^ 2 + b i
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  obtain ⟨hc1_i, hsc_i, hsc, hcoerc⟩ := fin2_half_sq_add_const_props b
  obtain ⟨hf_conv, hrel⟩ := fin2_quad_convex_and_relSmooth c b
  obtain ⟨hact, hconj⟩ := fin2_quad_counterexample_checks c b (by simp [c]) (by norm_num [c, b])
  let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1 / 2]
  exact ⟨f, h_i, x, fun _ _ ↦ rfl, fun _ ↦ by simp [h_i, b], hc1_i, hsc_i, hsc, hcoerc,
    contDiff_sum_weighted_sq w c, hf_conv, hrel,
    mem_sparseSet_iff.mpr ((EuclideanSpace.l0Norm_le_card x).trans (by simp)), hact, hconj,
    not_isBregmanStationary_fin2_quad c b 2 y
      (mem_sparseSet_iff.mpr ((EuclideanSpace.l0Norm_le_card y).trans (by simp)))
      (by norm_num [c, y])⟩

/-- **Counterexample 2 to the unadjusted Bregman stationarity characterization**: on `Fin 2` with
sparsity `s = 1` and `L = 1`, for `h₀(t) = (1 / 2) t²` and `h₁(t) = (1 / 2) t² + 10`,
`f(x) = (1 / 2)(x₀ - 1)² + (1 / 2)(x₁ - 2)²`, and `x = (1, 0)` (which satisfies `‖x‖_0 = 1 = s`),
both `∇_i f(x) = 0` on `I_1(x)` and the unshifted conjugate comparison
`h_j^*(h_j'(0) - ∇_j f(x) / L) ≤ h_i^*(h_i'(x_i))` hold, yet `x` is not `1`-Bregman stationary. -/
theorem erratum_bpg_stationary_nonzero_origin_counterexample :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (h_i : Fin 2 → ℝ → ℝ)
      (x : EuclideanSpace ℝ (Fin 2)),
      let h : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ ∑ i : Fin 2, h_i i (z i)
      (∀ i, ContDiff ℝ 1 (h_i i)) ∧ (∀ i, StrictConvexOn ℝ Set.univ (h_i i)) ∧
      StrictConvexOn ℝ Set.univ h ∧ IsSupercoercive h ∧ ContDiff ℝ 1 f ∧
      ConvexOn ℝ Set.univ f ∧ IsRelativelySmooth 1 h f ∧
      EuclideanSpace.l0Norm x = 1 ∧ (∀ i ∈ activeSupport x, gradient f x i = 0) ∧
      (∀ i ∈ activeSupport x, ∀ j ∈ zeroSupport x,
        TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) (fun t ↦ (h_i j t : EReal))
          (deriv (h_i j) 0 - gradient f x j / 1) ≤
        TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) (fun t ↦ (h_i i t : EReal))
          (deriv (h_i i) (x i))) ∧ ¬ IsBregmanStationary f h 1 1 x := by
  let w : Fin 2 → ℝ := fun _ ↦ 1 / 2; let c : Fin 2 → ℝ := ![1, 2]
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ ∑ i : Fin 2, w i * (z i - c i) ^ 2
  let b : Fin 2 → ℝ := ![0, 10]; let h_i : Fin 2 → ℝ → ℝ := fun i t ↦ (1 / 2 : ℝ) * t ^ 2 + b i
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  obtain ⟨hc1_i, hsc_i, hsc, hcoerc⟩ := fin2_half_sq_add_const_props b
  obtain ⟨hf_conv, hrel⟩ := fin2_quad_convex_and_relSmooth c b
  obtain ⟨hact, hconj⟩ := fin2_quad_counterexample_checks c b (by simp [c]) (by norm_num [c, b])
  let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 2]
  have hy : y ∈ sparseSet (Fin 2) 1 := by
    have hact_y : activeSupport y = {1} := by ext i; fin_cases i <;> simp [y]
    rw [mem_sparseSet_iff, ← card_activeSupport_eq_l0Norm, hact_y, Finset.card_singleton]
  exact ⟨f, h_i, x, hc1_i, hsc_i, hsc, hcoerc, contDiff_sum_weighted_sq w c, hf_conv, hrel, by
      have hact_x : activeSupport x = {0} := by ext i; fin_cases i <;> simp [x]
      rw [← card_activeSupport_eq_l0Norm, hact_x, Finset.card_singleton],
    hact, hconj, not_isBregmanStationary_fin2_quad c b 1 y hy (by norm_num [c, y])⟩

end StationaryCharacterization

end Papers.arxiv_2409_12343
