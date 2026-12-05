module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fenghua Tong, Yongyong Cai, "Positivity
   preserving and mass conservative projection method for the Poisson-Nernst-Planck equation",
   arXiv:2403.04291, https://arxiv.org/abs/2403.04291. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_04291.Grid
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Order.Filter.Extr
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Discrete $L^2$ and $H^1$ Positivity-Preserving Mass-Conservative Projections

Positivity-preserving, mass-conservative projection operators onto the discrete admissible cone
$\{u \in X \mid u \ge 0,\; \langle u, 1 \rangle = M_0\}$ in both the discrete $L^2$ norm (CNFDP)
and the discrete $H^1$ norm (CNFDP2), together with their KKT characterizations, stability and
error-contraction inequalities, and Appendix semi-smooth Newton reformulations from Tong and Cai
(arXiv:2403.04291).

## Main declarations

* `AdmissibleMass`, `admissibleMass_nonempty`, `admissibleMass_convex`, `admissibleMass_isCompact`:
  nonnegative mass-conserving feasible set.
* `waterFillMass`, `existsUnique_waterFillMass_eq_zero`, `l2ProjMultiplier`, `l2Proj`, `l2ProjDual`,
  `IsL2KKT`, `isL2KKT_l2Proj`, `l2Proj_variational`, `l2Proj_isMinOn`, `l2Proj_unique_min`,
  `isL2KKT_unique`, `isL2KKT_iff_l2Min`, `l2Proj_coupled_isMinOn`,
  `l2ProjMultiplier_nonneg_of_mass`, `l2Proj_norm_sq_add_sub_sq_le`, `l2Proj_error_contraction`,
  `l2Proj_eq_piecewise`, `l2WaterFillDeriv`, `l2SemiSmoothNewtonStep`,
  `l2SemiSmoothNewtonStep_eq_root_of_active_eq`.
* `existsUnique_h1Min`, `h1Proj`, `h1Proj_isMinOn`, `h1Proj_unique_min`, `h1Proj_variational`,
  `h1Proj_coupled_isMinOn`, `IsH1KKT`, `h1ProjMultiplier`, `h1ProjDual`, `isH1KKT_h1Proj`,
  `isH1KKT_unique`, `isH1KKT_iff_h1Min`, `h1ProjMultiplier_nonneg_of_mass`,
  `h1Proj_norm_sq_add_sub_sq_le`, `h1Proj_error_contraction`, `h1SystemF1`, `h1SystemF2`,
  `isH1KKT_iff_h1System`, `h1GenJacobian`, `h1GenJacobian_injective`.

## Source correspondence

* `PNP_mp_arxiv.tex` (arXiv:2403.04291):
  * Section 2.2 (`\eqref{ps2}`–`\eqref{projmass}`): $L^2$ projection minimization, KKT system,
    multiplier sign, stability.
  * Section 3.1: $L^2$ projection error contraction.
  * Section 4 (`\eqref{h1min}`–`\eqref{hpproj}`, Lemmas 4.1–4.3, `\eqref{hep}`): $H^1$ projection
    minimization, KKT system, multiplier sign, stability, and $H^1$ error contraction.
  * Appendix (`\eqref{psolu}`–`\eqref{semismoothNewton}`, `\eqref{F1F2}`–`\eqref{F1F2D}`):
    water-filling piecewise formula, semi-smooth Newton step, and $H^1$ semi-smooth system.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2403_04291

/-! ### 1. Feasible Set: Nonnegative Mass-Conserving Grid Functions -/

section Helpers

private lemma max_pos_sub_neg (x : ℝ) : max x 0 - max (-x) 0 = x := by
  rcases le_total 0 x with h | h
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring

private lemma max_neg_mul_pos (x : ℝ) : max (-x) 0 * max x 0 = 0 := by
  rcases le_total 0 x with h | h
  · rw [max_eq_right (by linarith), zero_mul]
  · rw [max_eq_right h, mul_zero]

private lemma l2Inner_constOne_eq_sum (L : ℝ) (N : ℕ) [NeZero N] (u : GridFun N) :
    l2Inner L N u (constOne N) = (meshSize L N) ^ 2 * ∑ p : ZMod N × ZMod N, u p := by
  rw [l2Inner_def, dotProduct]; simp only [constOne_apply, mul_one]

private lemma l2Inner_nonneg_of_nonneg (L : ℝ) (N : ℕ) [NeZero N] {u v : GridFun N}
    (hu : ∀ p, 0 ≤ u p) (hv : ∀ p, 0 ≤ v p) : 0 ≤ l2Inner L N u v :=
  mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun p _ ↦ mul_nonneg (hu p) (hv p))

private lemma l2Inner_eq_zero_of_mul_eq_zero (L : ℝ) (N : ℕ) [NeZero N] {u v : GridFun N}
    (h : ∀ p, u p * v p = 0) : l2Inner L N u v = 0 := by
  rw [l2Inner_def, dotProduct]; simp only [h, Finset.sum_const_zero, mul_zero]

private lemma exists_pos_of_admissibleMass {L : ℝ} {N : ℕ} [NeZero N] {M₀ : ℝ} (hM : 0 < M₀)
    {u : GridFun N} (hu : (∀ p, 0 ≤ u p) ∧ l2Inner L N u (constOne N) = M₀) :
    ∃ p : ZMod N × ZMod N, 0 < u p := by
  by_contra hall; push Not at hall
  have hzero : u = 0 := funext fun p ↦ le_antisymm (hall p) (hu.1 p)
  have hm := hu.2; rw [hzero, l2Inner_zero_left] at hm; linarith

private lemma continuous_l2Inner_constOne (L : ℝ) (N : ℕ) [NeZero N] :
    Continuous (fun u : GridFun N ↦ l2Inner L N u (constOne N)) := by
  have h : (fun u : GridFun N ↦ l2Inner L N u (constOne N)) =
      fun u ↦ (meshSize L N) ^ 2 * ∑ p : ZMod N × ZMod N, u p :=
    funext fun u ↦ l2Inner_constOne_eq_sum L N u
  rw [h]; exact continuous_const.mul (continuous_finsetSum _ fun p _ ↦ continuous_apply p)

end Helpers

section AdmissibleSet

/-- Constrained feasible cone of nonnegative grid functions with prescribed discrete mass $M_0$:
$\{u \in X \mid u \ge 0,\; \langle u, 1 \rangle = M_0\}$. -/
def AdmissibleMass (L : ℝ) (N : ℕ) [NeZero N] (M₀ : ℝ) : Set (GridFun N) :=
  { u | (∀ p, 0 ≤ u p) ∧ l2Inner L N u (constOne N) = M₀ }

@[simp] theorem mem_admissibleMass_iff (L : ℝ) (N : ℕ) [NeZero N] (M₀ : ℝ) (u : GridFun N) :
    u ∈ AdmissibleMass L N M₀ ↔ (∀ p, 0 ≤ u p) ∧ l2Inner L N u (constOne N) = M₀ := Iff.rfl

/-- For `0 < L` and `0 ≤ M₀`, `AdmissibleMass L N M₀` is nonempty (witnessed by `M₀ / L²`). -/
theorem admissibleMass_nonempty {L : ℝ} {N : ℕ} [NeZero N] {M₀ : ℝ}
    (hL : 0 < L) (hM : 0 ≤ M₀) : (AdmissibleMass L N M₀).Nonempty := by
  refine ⟨fun _ ↦ M₀ / L ^ 2, fun _ ↦ div_nonneg hM (sq_nonneg L), ?_⟩
  have heq : (fun _ : ZMod N × ZMod N ↦ M₀ / L ^ 2) = (M₀ / L ^ 2) • constOne N := by
    ext p; simp [constOne_apply]
  rw [heq, l2Inner_smul_left, l2Inner_constOne_constOne, div_mul_cancel₀ _ (pow_ne_zero 2 hL.ne')]

/-- The feasible set `AdmissibleMass L N M₀` is convex. -/
theorem admissibleMass_convex (L : ℝ) (N : ℕ) [NeZero N] (M₀ : ℝ) :
    Convex ℝ (AdmissibleMass L N M₀) := by
  intro u hu v hv a b ha hb hab
  refine ⟨fun p ↦ add_nonneg (mul_nonneg ha (hu.1 p)) (mul_nonneg hb (hv.1 p)), ?_⟩
  rw [l2Inner_add_left, l2Inner_smul_left, l2Inner_smul_left, hu.2, hv.2, ← add_mul, hab, one_mul]

/-- For `0 < L`, `AdmissibleMass L N M₀` is compact in the product topology on `GridFun N`. -/
theorem admissibleMass_isCompact {L : ℝ} {N : ℕ} [NeZero N] (hL : 0 < L) (M₀ : ℝ) :
    IsCompact (AdmissibleMass L N M₀) := by
  let B : Set (GridFun N) :=
    Set.univ.pi fun _ : ZMod N × ZMod N ↦ Set.Icc (0 : ℝ) (M₀ / (meshSize L N) ^ 2)
  have hsub : AdmissibleMass L N M₀ ⊆ B := fun u hu p _ ↦ ⟨hu.1 p, by
    have hh : 0 < (meshSize L N) ^ 2 := sq_pos_of_pos (meshSize_pos hL)
    have hle : u p ≤ ∑ q : ZMod N × ZMod N, u q :=
      Finset.single_le_sum (fun q _ ↦ hu.1 q) (Finset.mem_univ p)
    have hm := hu.2; rw [l2Inner_constOne_eq_sum] at hm
    exact (le_div_iff₀ hh).mpr (by nlinarith)⟩
  have hclosed : IsClosed (AdmissibleMass L N M₀) := by
    have heq : AdmissibleMass L N M₀ =
        (⋂ p : ZMod N × ZMod N, { u : GridFun N | 0 ≤ u p }) ∩
          { u : GridFun N | l2Inner L N u (constOne N) = M₀ } := by
      ext u; simp [mem_admissibleMass_iff]
    rw [heq]
    exact (isClosed_iInter fun p ↦ isClosed_le continuous_const (continuous_apply p)).inter
      (isClosed_eq (continuous_l2Inner_constOne L N) continuous_const)
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hclosed hsub

end AdmissibleSet

/-! ### 2. Discrete $L^2$ Projection, KKT System, and Appendix Water-Filling -/

section L2Defs

variable (L : ℝ) (N : ℕ) [NeZero N] (M₀ : ℝ)

/-- Water-filling mass residual $F(\xi) = \langle (v - \xi)^+, 1 \rangle - M_0$
(`\eqref{ksii}`). -/
noncomputable def waterFillMass (v : GridFun N) (ξ : ℝ) : ℝ :=
  l2Inner L N (fun p ↦ max (v p - ξ) 0) (constOne N) - M₀

theorem waterFillMass_def (v : GridFun N) (ξ : ℝ) :
    waterFillMass L N M₀ v ξ = l2Inner L N (fun p ↦ max (v p - ξ) 0) (constOne N) - M₀ := rfl

private lemma waterFillMass_continuous (v : GridFun N) : Continuous (waterFillMass L N M₀ v) := by
  have h : waterFillMass L N M₀ v = fun ξ ↦
      (meshSize L N) ^ 2 * (∑ p : ZMod N × ZMod N, max (v p - ξ) 0) - M₀ :=
    funext fun ξ ↦ by rw [waterFillMass_def, l2Inner_constOne_eq_sum]
  rw [h]
  exact (continuous_const.mul (continuous_finsetSum _ fun p _ ↦
    (continuous_const.sub continuous_id).max continuous_const)).sub continuous_const

end L2Defs

section L2Root

variable {L : ℝ} {N : ℕ} [NeZero N] {M₀ : ℝ}

private lemma waterFillMass_strictAnti_of_exists_lt (hL : 0 < L) (M₀ : ℝ) (v : GridFun N)
    {ξ₁ ξ₂ : ℝ} (hξ : ξ₁ < ξ₂) (hact : ∃ p, ξ₁ < v p) :
    waterFillMass L N M₀ v ξ₂ < waterFillMass L N M₀ v ξ₁ := by
  rw [waterFillMass_def, waterFillMass_def, l2Inner_constOne_eq_sum, l2Inner_constOne_eq_sum]
  rcases hact with ⟨p₀, hp₀⟩
  have hsum : ∑ p : ZMod N × ZMod N, max (v p - ξ₂) 0 <
      ∑ p : ZMod N × ZMod N, max (v p - ξ₁) 0 := by
    refine Finset.sum_lt_sum (fun p _ ↦ max_le_max_right 0 (by linarith))
      ⟨p₀, Finset.mem_univ p₀, ?_⟩
    rw [max_eq_left (by linarith : 0 ≤ v p₀ - ξ₁)]
    exact max_lt (by linarith) (by linarith)
  linarith [mul_lt_mul_of_pos_left hsum (sq_pos_of_pos (meshSize_pos (N := N) hL))]

/-- Existence and uniqueness of the water-filling root $F(\xi) = 0$ for `0 < L` and `0 < M₀`. -/
theorem existsUnique_waterFillMass_eq_zero (hL : 0 < L) (hM : 0 < M₀) (v : GridFun N) :
    ∃! ξ : ℝ, waterFillMass L N M₀ v ξ = 0 := by
  let m : ℝ := Finset.univ.inf' Finset.univ_nonempty v
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty v
  let a : ℝ := m - M₀ / L ^ 2
  have hmM : m ≤ M :=
    (Finset.inf'_le v (Finset.mem_univ (0, 0))).trans (Finset.le_sup' v (Finset.mem_univ (0, 0)))
  have hab : a ≤ M := by have : 0 < M₀ / L ^ 2 := div_pos hM (sq_pos_of_pos hL); linarith
  have hFb : waterFillMass L N M₀ v M ≤ 0 := by
    rw [waterFillMass_def, l2Inner_constOne_eq_sum]
    have hz : ∑ p : ZMod N × ZMod N, max (v p - M) 0 = 0 := Finset.sum_eq_zero fun p _ ↦
      max_eq_right (sub_nonpos.mpr (Finset.le_sup' v (Finset.mem_univ p)))
    rw [hz, mul_zero, zero_sub]; linarith
  have hFa : 0 ≤ waterFillMass L N M₀ v a := by
    rw [waterFillMass_def]
    have hconst : l2Inner L N ((M₀ / L ^ 2) • constOne N) (constOne N) = M₀ := by
      rw [l2Inner_smul_left, l2Inner_constOne_constOne, div_mul_cancel₀ _ (pow_ne_zero 2 hL.ne')]
    have hle : l2Inner L N ((M₀ / L ^ 2) • constOne N) (constOne N) ≤
        l2Inner L N (fun p ↦ max (v p - a) 0) (constOne N) := by
      rw [l2Inner_constOne_eq_sum, l2Inner_constOne_eq_sum]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦ ?_) (sq_nonneg _)
      have hmp : m ≤ v p := Finset.inf'_le v (Finset.mem_univ p)
      simp only [Pi.smul_apply, constOne_apply, smul_eq_mul, mul_one]
      exact le_trans (by dsimp only [a]; linarith) (le_max_left (v p - a) 0)
    linarith
  rcases intermediate_value_Icc' hab (waterFillMass_continuous L N M₀ v).continuousOn ⟨hFb, hFa⟩
    with ⟨ξ₀, _, hξ₀⟩
  refine ⟨ξ₀, hξ₀, fun ξ hξ ↦ ?_⟩
  have hact : ∀ η, waterFillMass L N M₀ v η = 0 → ∃ p, η < v p := fun η hη ↦ by
    by_contra hall; push Not at hall
    rw [waterFillMass_def, l2Inner_constOne_eq_sum] at hη
    have hz : ∑ p : ZMod N × ZMod N, max (v p - η) 0 = 0 :=
      Finset.sum_eq_zero fun p _ ↦ max_eq_right (sub_nonpos.mpr (hall p))
    rw [hz, mul_zero, zero_sub] at hη; linarith
  rcases lt_trichotomy ξ ξ₀ with hlt | heq | hgt
  · linarith [waterFillMass_strictAnti_of_exists_lt hL M₀ v hlt (hact ξ hξ)]
  · exact heq
  · linarith [waterFillMass_strictAnti_of_exists_lt hL M₀ v hgt (hact ξ₀ hξ₀)]

end L2Root

section L2ProjDefs

variable (L : ℝ) (N : ℕ) [NeZero N] (M₀ : ℝ)

/-- Mass Lagrange multiplier $\xi \in \mathbb{R}$ for the discrete $L^2$ projection. -/
noncomputable def l2ProjMultiplier (v : GridFun N) : ℝ :=
  @dite _ (0 < L ∧ 0 < M₀) (Classical.propDecidable _)
    (fun h ↦ (existsUnique_waterFillMass_eq_zero h.1 h.2 v).choose) (fun _ ↦ 0)

/-- Discrete $L^2$ projection $u = (v - \xi)^+$ onto `AdmissibleMass L N M₀`. -/
noncomputable def l2Proj (v : GridFun N) : GridFun N :=
  fun p ↦ max (v p - l2ProjMultiplier L N M₀ v) 0

/-- Positivity Lagrange multiplier $\lambda = (-(v - \xi))^+$ for the discrete $L^2$ projection. -/
noncomputable def l2ProjDual (v : GridFun N) : GridFun N :=
  fun p ↦ max (-(v p - l2ProjMultiplier L N M₀ v)) 0

/-- KKT optimality conditions `\eqref{pproj}`–`\eqref{projmass}` for the discrete $L^2$
projection. -/
def IsL2KKT (v u lam : GridFun N) (ξ : ℝ) : Prop :=
  u = v + lam - ξ • constOne N ∧ (∀ p, lam p * u p = 0) ∧ (∀ p, 0 ≤ lam p) ∧
    (∀ p, 0 ≤ u p) ∧ l2Inner L N u (constOne N) = M₀

theorem l2Proj_def (v : GridFun N) :
    l2Proj L N M₀ v = fun p ↦ max (v p - l2ProjMultiplier L N M₀ v) 0 := rfl
@[simp] theorem l2Proj_apply (v : GridFun N) (p : ZMod N × ZMod N) :
    l2Proj L N M₀ v p = max (v p - l2ProjMultiplier L N M₀ v) 0 := rfl
theorem l2ProjDual_def (v : GridFun N) :
    l2ProjDual L N M₀ v = fun p ↦ max (-(v p - l2ProjMultiplier L N M₀ v)) 0 := rfl
@[simp] theorem l2ProjDual_apply (v : GridFun N) (p : ZMod N × ZMod N) :
    l2ProjDual L N M₀ v p = max (-(v p - l2ProjMultiplier L N M₀ v)) 0 := rfl
theorem l2Proj_nonneg (v : GridFun N) (p : ZMod N × ZMod N) :
    0 ≤ l2Proj L N M₀ v p := le_max_right _ 0
theorem l2ProjDual_nonneg (v : GridFun N) (p : ZMod N × ZMod N) :
    0 ≤ l2ProjDual L N M₀ v p := le_max_right _ 0
theorem l2Proj_complementarity (v : GridFun N) (p : ZMod N × ZMod N) :
    l2ProjDual L N M₀ v p * l2Proj L N M₀ v p = 0 := max_neg_mul_pos _

theorem l2Proj_eq_add_dual_sub_mult (v : GridFun N) :
    l2Proj L N M₀ v = v + l2ProjDual L N M₀ v - l2ProjMultiplier L N M₀ v • constOne N := by
  ext p
  simp only [l2Proj_apply, l2ProjDual_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
    constOne_apply, smul_eq_mul, mul_one]
  linarith [max_pos_sub_neg (v p - l2ProjMultiplier L N M₀ v)]

/-- Exact piecewise formula `\eqref{psolu}` for `(l2Proj, l2ProjDual)` from the Appendix. -/
theorem l2Proj_eq_piecewise (v : GridFun N) (p : ZMod N × ZMod N) :
    (l2Proj L N M₀ v p, l2ProjDual L N M₀ v p) =
      @ite _ (0 < v p - l2ProjMultiplier L N M₀ v) (Classical.propDecidable _)
        (v p - l2ProjMultiplier L N M₀ v, 0)
        (0, -(v p - l2ProjMultiplier L N M₀ v)) := by
  classical
  simp only [l2Proj_apply, l2ProjDual_apply]
  split_ifs with h
  · exact Prod.ext (max_eq_left h.le) (max_eq_right (by linarith))
  · push Not at h; exact Prod.ext (max_eq_right h) (max_eq_left (by linarith))

/-- Generalized derivative $V(\xi) = -h^2 \sum_p \mathrm{sgn}((v_p - \xi)^+)$ for the Appendix
semi-smooth Newton solver `\eqref{semismoothNewton}`. -/
noncomputable def l2WaterFillDeriv (v : GridFun N) (ξ : ℝ) : ℝ :=
  -(meshSize L N) ^ 2 *
    ∑ p : ZMod N × ZMod N, @ite ℝ (0 < v p - ξ) (Classical.propDecidable _) 1 0

theorem l2WaterFillDeriv_def (v : GridFun N) (ξ : ℝ) :
    l2WaterFillDeriv L N v ξ = -(meshSize L N) ^ 2 *
      ∑ p : ZMod N × ZMod N, @ite ℝ (0 < v p - ξ) (Classical.propDecidable _) 1 0 := rfl

/-- Single semi-smooth Newton update `\eqref{semismoothNewton}`:
$\xi_{s+1} = \xi_s - V(\xi_s)^{-1} F(\xi_s)$. -/
noncomputable def l2SemiSmoothNewtonStep (v : GridFun N) (ξ : ℝ) : ℝ :=
  ξ - waterFillMass L N M₀ v ξ / l2WaterFillDeriv L N v ξ

theorem l2SemiSmoothNewtonStep_def (v : GridFun N) (ξ : ℝ) :
    l2SemiSmoothNewtonStep L N M₀ v ξ =
      ξ - waterFillMass L N M₀ v ξ / l2WaterFillDeriv L N v ξ := rfl

end L2ProjDefs

section L2ProjTheory

variable {L : ℝ} {N : ℕ} [NeZero N] {M₀ : ℝ}

theorem l2ProjMultiplier_spec (hL : 0 < L) (hM : 0 < M₀) (v : GridFun N) :
    waterFillMass L N M₀ v (l2ProjMultiplier L N M₀ v) = 0 := by
  unfold l2ProjMultiplier; simp only [hL, hM, and_self, ↓reduceDIte]
  exact (existsUnique_waterFillMass_eq_zero hL hM v).choose_spec.1

theorem l2Proj_mass (hL : 0 < L) (hM : 0 < M₀) (v : GridFun N) :
    l2Inner L N (l2Proj L N M₀ v) (constOne N) = M₀ :=
  sub_eq_zero.mp (l2ProjMultiplier_spec hL hM v)

theorem l2Proj_mem_admissibleMass (hL : 0 < L) (hM : 0 < M₀) (v : GridFun N) :
    l2Proj L N M₀ v ∈ AdmissibleMass L N M₀ :=
  ⟨l2Proj_nonneg L N M₀ v, l2Proj_mass hL hM v⟩

/-- The water-filling triple `(l2Proj, l2ProjDual, l2ProjMultiplier)` satisfies `IsL2KKT`. -/
theorem isL2KKT_l2Proj (hL : 0 < L) (hM : 0 < M₀) (v : GridFun N) :
    IsL2KKT L N M₀ v (l2Proj L N M₀ v) (l2ProjDual L N M₀ v) (l2ProjMultiplier L N M₀ v) :=
  ⟨l2Proj_eq_add_dual_sub_mult L N M₀ v, l2Proj_complementarity L N M₀ v,
    l2ProjDual_nonneg L N M₀ v, l2Proj_nonneg L N M₀ v, l2Proj_mass hL hM v⟩

private lemma l2Variational_of_isL2KKT {v u lam : GridFun N} {ξ : ℝ}
    (h : IsL2KKT L N M₀ v u lam ξ) {w : GridFun N} (hw : w ∈ AdmissibleMass L N M₀) :
    0 ≤ l2Inner L N (u - v) (w - u) := by
  rcases h with ⟨heq, hcomp, hlam, _, hmass⟩
  have huv : u - v = lam - ξ • constOne N := by
    rw [heq]; ext p; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply]; ring
  rw [huv, l2Inner_sub_left, l2Inner_sub_right, l2Inner_smul_left, l2Inner_sub_right,
    l2Inner_comm L N (constOne N) w, l2Inner_comm L N (constOne N) u, hw.2, hmass, sub_self,
    mul_zero, sub_zero, l2Inner_eq_zero_of_mul_eq_zero L N hcomp, sub_zero]
  exact l2Inner_nonneg_of_nonneg L N hlam hw.1

private lemma l2Sq_add_sq_le_of_variational {v u w : GridFun N}
    (hvar : 0 ≤ l2Inner L N (u - v) (w - u)) :
    l2Norm L N (u - v) ^ 2 + l2Norm L N (w - u) ^ 2 ≤ l2Norm L N (w - v) ^ 2 := by
  have hdecomp : w - v = (w - u) + (u - v) := by
    ext p; simp only [Pi.sub_apply, Pi.add_apply]; ring
  rw [l2Norm_sq, l2Norm_sq, hdecomp, l2Norm_sq, l2Inner_add_left, l2Inner_add_right,
    l2Inner_add_right, l2Inner_comm L N (w - u) (u - v)]; linarith

/-- Variational inequality for the discrete $L^2$ projection:
$\langle u - v, w - u \rangle \ge 0$ for every $w \in \mathrm{AdmissibleMass}(M_0)$. -/
theorem l2Proj_variational (hL : 0 < L) (hM : 0 < M₀) (v : GridFun N) {w : GridFun N}
    (hw : w ∈ AdmissibleMass L N M₀) :
    0 ≤ l2Inner L N (l2Proj L N M₀ v - v) (w - l2Proj L N M₀ v) :=
  l2Variational_of_isL2KKT (isL2KKT_l2Proj hL hM v) hw

/-- Global optimality of `l2Proj` for the single-species $L^2$ projection problem. -/
theorem l2Proj_isMinOn (hL : 0 < L) (hM : 0 < M₀) (v : GridFun N) :
    IsMinOn (fun w ↦ (1 / 2 : ℝ) * l2Norm L N (w - v) ^ 2)
      (AdmissibleMass L N M₀) (l2Proj L N M₀ v) :=
  isMinOn_iff.mpr fun w hw ↦ by
    have h := l2Sq_add_sq_le_of_variational (l2Proj_variational hL hM v hw)
    nlinarith [sq_nonneg (l2Norm L N (w - l2Proj L N M₀ v))]

/-- Uniqueness of the global minimizer for the discrete $L^2$ projection problem. -/
theorem l2Proj_unique_min (hL : 0 < L) (hM : 0 < M₀) (v : GridFun N) {w : GridFun N}
    (hw : w ∈ AdmissibleMass L N M₀)
    (hmin : IsMinOn (fun u ↦ (1 / 2 : ℝ) * l2Norm L N (u - v) ^ 2) (AdmissibleMass L N M₀) w) :
    w = l2Proj L N M₀ v := by
  have h1 := isMinOn_iff.mp hmin _ (l2Proj_mem_admissibleMass hL hM v)
  have h2 := l2Sq_add_sq_le_of_variational (l2Proj_variational hL hM v hw)
  exact sub_eq_zero.mp ((l2Norm_eq_zero_iff hL _).mp (sq_eq_zero_iff.mp
    (le_antisymm (by linarith) (sq_nonneg _))))

/-- Uniqueness of the $L^2$ KKT triple `(u, lam, ξ)` for `0 < L` and `0 < M₀`. -/
theorem isL2KKT_unique (hL : 0 < L) (hM : 0 < M₀) {v u₁ lam₁ u₂ lam₂ : GridFun N} {ξ₁ ξ₂ : ℝ}
    (h₁ : IsL2KKT L N M₀ v u₁ lam₁ ξ₁) (h₂ : IsL2KKT L N M₀ v u₂ lam₂ ξ₂) :
    u₁ = u₂ ∧ lam₁ = lam₂ ∧ ξ₁ = ξ₂ := by
  have hchar : ∀ {u lam : GridFun N} {ξ : ℝ}, IsL2KKT L N M₀ v u lam ξ →
      u = (fun p ↦ max (v p - ξ) 0) ∧ lam = (fun p ↦ max (-(v p - ξ)) 0) ∧
        waterFillMass L N M₀ v ξ = 0 := by
    intro u lam ξ ⟨heq, hcomp, hlam, hu, hmass⟩
    have hu_eq : u = fun p ↦ max (v p - ξ) 0 := by
      ext p; have hp := congrFun heq p
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, constOne_apply, smul_eq_mul,
        mul_one] at hp
      rcases lt_or_eq_of_le (hu p) with hpos | hzero
      · rw [(mul_eq_zero.mp (hcomp p)).resolve_right hpos.ne', add_zero] at hp
        rw [hp, max_eq_left (by linarith)]
      · rw [← hzero] at hp; rw [← hzero, max_eq_right (by linarith [hlam p])]
    have hlam_eq : lam = fun p ↦ max (-(v p - ξ)) 0 := by
      ext p; have hp := congrFun heq p; have hup := congrFun hu_eq p
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, constOne_apply, smul_eq_mul,
        mul_one] at hp
      linarith [max_pos_sub_neg (v p - ξ)]
    exact ⟨hu_eq, hlam_eq, by rw [waterFillMass_def, ← hu_eq, hmass, sub_self]⟩
  rcases hchar h₁ with ⟨hu₁, hlam₁, hF₁⟩
  rcases hchar h₂ with ⟨hu₂, hlam₂, hF₂⟩
  have hξ : ξ₁ = ξ₂ := (existsUnique_waterFillMass_eq_zero hL hM v).unique hF₁ hF₂
  exact ⟨by rw [hu₁, hu₂, hξ], by rw [hlam₁, hlam₂, hξ], hξ⟩

/-- Equivalence between the $L^2$ KKT conditions `\eqref{pproj}`–`\eqref{projmass}` and global
minimization on `AdmissibleMass L N M₀`. -/
theorem isL2KKT_iff_l2Min (hL : 0 < L) (hM : 0 < M₀) (v u : GridFun N) :
    (∃ lam ξ, IsL2KKT L N M₀ v u lam ξ) ↔
      u ∈ AdmissibleMass L N M₀ ∧
        IsMinOn (fun w ↦ (1 / 2 : ℝ) * l2Norm L N (w - v) ^ 2) (AdmissibleMass L N M₀) u := by
  constructor
  · rintro ⟨lam, ξ, hkkt⟩
    refine ⟨⟨hkkt.2.2.2.1, hkkt.2.2.2.2⟩, isMinOn_iff.mpr fun w hw ↦ ?_⟩
    have h := l2Sq_add_sq_le_of_variational (l2Variational_of_isL2KKT hkkt hw)
    nlinarith [sq_nonneg (l2Norm L N (w - u))]
  · rintro ⟨hu, hmin⟩
    have heq : u = l2Proj L N M₀ v := l2Proj_unique_min hL hM v hu hmin
    exact ⟨l2ProjDual L N M₀ v, l2ProjMultiplier L N M₀ v, heq ▸ isL2KKT_l2Proj hL hM v⟩

/-- Coupled two-species $L^2$ projection minimization `\eqref{ps2}`. -/
theorem l2Proj_coupled_isMinOn {M_p M_n : ℝ} (hL : 0 < L) (hMp : 0 < M_p) (hMn : 0 < M_n)
    (v_p v_n : GridFun N) :
    IsMinOn (fun q : GridFun N × GridFun N ↦
        (1 / 2 : ℝ) * (l2Norm L N (q.1 - v_p) ^ 2 + l2Norm L N (q.2 - v_n) ^ 2))
      (AdmissibleMass L N M_p ×ˢ AdmissibleMass L N M_n)
      (l2Proj L N M_p v_p, l2Proj L N M_n v_n) :=
  isMinOn_iff.mpr fun ⟨w_p, w_n⟩ ⟨hwp, hwn⟩ ↦ by
    linarith [isMinOn_iff.mp (l2Proj_isMinOn hL hMp v_p) w_p hwp,
      isMinOn_iff.mp (l2Proj_isMinOn hL hMn v_n) w_n hwn]

/-- Uniqueness of the minimizer for the coupled two-species $L^2$ projection `\eqref{ps2}`. -/
theorem l2Proj_coupled_unique_min {M_p M_n : ℝ} (hL : 0 < L) (hMp : 0 < M_p) (hMn : 0 < M_n)
    (v_p v_n : GridFun N) {q : GridFun N × GridFun N}
    (hq : q ∈ AdmissibleMass L N M_p ×ˢ AdmissibleMass L N M_n)
    (hmin : IsMinOn (fun r : GridFun N × GridFun N ↦
        (1 / 2 : ℝ) * (l2Norm L N (r.1 - v_p) ^ 2 + l2Norm L N (r.2 - v_n) ^ 2))
      (AdmissibleMass L N M_p ×ˢ AdmissibleMass L N M_n) q) :
    q = (l2Proj L N M_p v_p, l2Proj L N M_n v_n) := by
  have hle := isMinOn_iff.mp hmin (l2Proj L N M_p v_p, l2Proj L N M_n v_n)
    ⟨l2Proj_mem_admissibleMass hL hMp v_p, l2Proj_mem_admissibleMass hL hMn v_n⟩
  have hp := l2Sq_add_sq_le_of_variational (l2Proj_variational hL hMp v_p hq.1)
  have hn := l2Sq_add_sq_le_of_variational (l2Proj_variational hL hMn v_n hq.2)
  exact Prod.ext
    (sub_eq_zero.mp ((l2Norm_eq_zero_iff hL _).mp (sq_eq_zero_iff.mp (le_antisymm
      (by nlinarith [sq_nonneg (l2Norm L N (q.2 - l2Proj L N M_n v_n))]) (sq_nonneg _)))))
    (sub_eq_zero.mp ((l2Norm_eq_zero_iff hL _).mp (sq_eq_zero_iff.mp (le_antisymm
      (by nlinarith [sq_nonneg (l2Norm L N (q.1 - l2Proj L N M_p v_p))]) (sq_nonneg _)))))

/-- Multiplier identity $\xi = \langle \lambda, 1 \rangle / L^2$ when $\langle v, 1 \rangle = M_0$
(proof of Lemma 2.4 / `\label{lem:lampoistive}`). -/
theorem l2ProjMultiplier_eq_of_mass (hL : 0 < L) (hM : 0 < M₀) {v : GridFun N}
    (hv : l2Inner L N v (constOne N) = M₀) :
    l2ProjMultiplier L N M₀ v = l2Inner L N (l2ProjDual L N M₀ v) (constOne N) / L ^ 2 := by
  have hmass := l2Proj_mass hL hM v
  rw [l2Proj_eq_add_dual_sub_mult, l2Inner_sub_left, l2Inner_add_left, l2Inner_smul_left,
    l2Inner_constOne_constOne, hv] at hmass
  exact (eq_div_iff (pow_ne_zero 2 hL.ne')).mpr (by linarith)

/-- Nonnegativity of the $L^2$ mass multiplier $\xi \ge 0$ when $\langle v, 1 \rangle = M_0$
(Lemma 2.4 / `\label{lem:lampoistive}`). -/
theorem l2ProjMultiplier_nonneg_of_mass (hL : 0 < L) (hM : 0 < M₀) {v : GridFun N}
    (hv : l2Inner L N v (constOne N) = M₀) : 0 ≤ l2ProjMultiplier L N M₀ v := by
  rw [l2ProjMultiplier_eq_of_mass hL hM hv]
  exact div_nonneg (l2Inner_nonneg_of_nonneg L N (l2ProjDual_nonneg L N M₀ v)
    (fun _ ↦ zero_le_one)) (sq_nonneg L)

/-- Discrete $L^2$ projection energy dissipation (Lemma 2.5 / `\label{lem:solucomp}`):
$\|u\|^2 + \|u - v\|^2 \le \|v\|^2$ when $\langle v, 1 \rangle = M_0$. -/
theorem l2Proj_norm_sq_add_sub_sq_le (hL : 0 < L) (hM : 0 < M₀) {v : GridFun N}
    (hv : l2Inner L N v (constOne N) = M₀) :
    l2Norm L N (l2Proj L N M₀ v) ^ 2 + l2Norm L N (l2Proj L N M₀ v - v) ^ 2 ≤
      l2Norm L N v ^ 2 := by
  set u := l2Proj L N M₀ v
  have huv : u - v = l2ProjDual L N M₀ v - l2ProjMultiplier L N M₀ v • constOne N := by
    rw [show u = v + l2ProjDual L N M₀ v - l2ProjMultiplier L N M₀ v • constOne N from
      l2Proj_eq_add_dual_sub_mult L N M₀ v]
    ext p; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply]; ring
  have hinner : l2Inner L N (u - v) u = -l2ProjMultiplier L N M₀ v * M₀ := by
    rw [huv, l2Inner_sub_left, l2Inner_smul_left,
      l2Inner_eq_zero_of_mul_eq_zero L N (l2Proj_complementarity L N M₀ v),
      l2Inner_comm L N (constOne N) u, l2Proj_mass hL hM v]; ring
  nlinarith [l2Inner_sub_self_eq L N u v, l2ProjMultiplier_nonneg_of_mass hL hM hv]

/-- Discrete $L^2$ projection error contraction (Lemma 3.3 / `\label{errlo}`):
$\|w - u\|^2 + \|(w - u) - (w - v)\|^2 \le \|w - v\|^2$ for $w \in \mathrm{AdmissibleMass}(M_0)$. -/
theorem l2Proj_error_contraction (hL : 0 < L) (hM : 0 < M₀) (v : GridFun N) {w : GridFun N}
    (hw : w ∈ AdmissibleMass L N M₀) :
    l2Norm L N (w - l2Proj L N M₀ v) ^ 2 +
      l2Norm L N ((w - l2Proj L N M₀ v) - (w - v)) ^ 2 ≤ l2Norm L N (w - v) ^ 2 := by
  have hdiff : (w - l2Proj L N M₀ v) - (w - v) = -(l2Proj L N M₀ v - v) := by
    ext p; simp only [Pi.sub_apply, Pi.neg_apply]; ring
  rw [hdiff, l2Norm_neg]
  linarith [l2Sq_add_sq_le_of_variational (l2Proj_variational hL hM v hw)]

/-- Exact one-step convergence of `\eqref{semismoothNewton}`: whenever the active set at $\xi_0$
matches the active set at the exact root $\xi^*$, one semi-smooth Newton step lands on $\xi^*$. -/
theorem l2SemiSmoothNewtonStep_eq_root_of_active_eq (hL : 0 < L) (hM : 0 < M₀) (v : GridFun N)
    (ξ₀ : ℝ) (hact : { p : ZMod N × ZMod N | 0 < v p - ξ₀ } =
      { p : ZMod N × ZMod N | 0 < v p - l2ProjMultiplier L N M₀ v }) :
    l2SemiSmoothNewtonStep L N M₀ v ξ₀ = l2ProjMultiplier L N M₀ v := by
  classical
  set ξs := l2ProjMultiplier L N M₀ v
  have hiff : ∀ p : ZMod N × ZMod N, 0 < v p - ξ₀ ↔ 0 < v p - ξs := fun p ↦ by
    simpa [Set.ext_iff] using congrFun (congrArg Membership.mem hact) p
  have hex : ∃ p₀ : ZMod N × ZMod N, 0 < v p₀ - ξs := by
    by_contra hall; push Not at hall
    have hspec := l2ProjMultiplier_spec hL hM v
    rw [waterFillMass_def, l2Inner_constOne_eq_sum] at hspec
    have hz : ∑ p : ZMod N × ZMod N, max (v p - ξs) 0 = 0 :=
      Finset.sum_eq_zero fun p _ ↦ max_eq_right (hall p)
    rw [hz, mul_zero, zero_sub] at hspec; linarith
  rcases hex with ⟨p₀, hp₀⟩
  have hsum_pos : (0 : ℝ) <
      ∑ p : ZMod N × ZMod N, @ite ℝ (0 < v p - ξ₀) (Classical.propDecidable _) 1 0 := by
    have hle := Finset.single_le_sum
      (f := fun p : ZMod N × ZMod N ↦ @ite ℝ (0 < v p - ξ₀) (Classical.propDecidable _) 1 0)
      (fun p _ ↦ by split_ifs <;> norm_num) (Finset.mem_univ p₀)
    have h1 : (1 : ℝ) ≤ ∑ p : ZMod N × ZMod N,
        @ite ℝ (0 < v p - ξ₀) (Classical.propDecidable _) 1 0 := by
      simpa [(hiff p₀).mpr hp₀] using hle
    linarith
  have hV_ne : l2WaterFillDeriv L N v ξ₀ ≠ 0 := by
    rw [l2WaterFillDeriv_def]; nlinarith [sq_pos_of_pos (meshSize_pos (N := N) hL)]
  have hF_eq : waterFillMass L N M₀ v ξ₀ = l2WaterFillDeriv L N v ξ₀ * (ξ₀ - ξs) := by
    have hsub : waterFillMass L N M₀ v ξ₀ - waterFillMass L N M₀ v ξs =
        (meshSize L N) ^ 2 * ∑ p : ZMod N × ZMod N, (max (v p - ξ₀) 0 - max (v p - ξs) 0) := by
      rw [waterFillMass_def, waterFillMass_def, l2Inner_constOne_eq_sum, l2Inner_constOne_eq_sum,
        Finset.sum_sub_distrib]; ring
    have hterm : ∀ p : ZMod N × ZMod N, max (v p - ξ₀) 0 - max (v p - ξs) 0 =
        -(ξ₀ - ξs) * @ite ℝ (0 < v p - ξ₀) (Classical.propDecidable _) 1 0 := fun p ↦ by
      split_ifs with hp
      · rw [max_eq_left hp.le, max_eq_left ((hiff p).mp hp).le]; ring
      · have hps : ¬ (0 < v p - ξs) := mt (hiff p).mpr hp
        push Not at hp hps; rw [max_eq_right hp, max_eq_right hps]; ring
    rw [l2ProjMultiplier_spec hL hM v, sub_zero] at hsub
    rw [hsub, l2WaterFillDeriv_def]; simp_rw [hterm, ← Finset.mul_sum]; ring
  rw [l2SemiSmoothNewtonStep_def, hF_eq, mul_div_cancel_left₀ _ hV_ne]; ring

end L2ProjTheory

/-! ### 3. Discrete $H^1$ Projection, KKT System, and Appendix Semi-Smooth System -/

section H1Min

private lemma continuous_h1Norm_sq_sub (L : ℝ) (N : ℕ) [NeZero N] (v : GridFun N) :
    Continuous (fun w : GridFun N ↦ (1 / 2 : ℝ) * h1Norm L N (w - v) ^ 2) := by
  have h : (fun w : GridFun N ↦ (1 / 2 : ℝ) * h1Norm L N (w - v) ^ 2) = fun w ↦
      (1 / 2 : ℝ) * ((meshSize L N) ^ 2 * ∑ p : ZMod N × ZMod N, (w p - v p) ^ 2 +
        ((meshSize L N) ^ 2 * ∑ p : ZMod N × ZMod N,
            ((meshSize L N)⁻¹ * ((w p - v p) - (w (p.1, p.2 - 1) - v (p.1, p.2 - 1)))) ^ 2 +
         (meshSize L N) ^ 2 * ∑ p : ZMod N × ZMod N,
            ((meshSize L N)⁻¹ * ((w p - v p) - (w (p.1 - 1, p.2) - v (p.1 - 1, p.2)))) ^ 2)) := by
    funext w
    rw [h1Norm_sq, h1Inner_def, gradL2Inner_def, l2Inner_def, l2Inner_def, l2Inner_def]
    simp only [dotProduct, diffBwdX_apply, diffBwdY_apply, Pi.sub_apply, sq]
  rw [h]
  refine continuous_const.mul ((continuous_const.mul (continuous_finsetSum _ fun p _ ↦
    ((continuous_apply p).sub continuous_const).pow 2)).add
    ((continuous_const.mul (continuous_finsetSum _ fun p _ ↦
      (continuous_const.mul (((continuous_apply p).sub continuous_const).sub
        ((continuous_apply (p.1, p.2 - 1)).sub continuous_const))).pow 2)).add
     (continuous_const.mul (continuous_finsetSum _ fun p _ ↦
      (continuous_const.mul (((continuous_apply p).sub continuous_const).sub
        ((continuous_apply (p.1 - 1, p.2)).sub continuous_const))).pow 2))))

variable {L : ℝ} {N : ℕ} [NeZero N] {M₀ : ℝ}

private lemma h1Variational_of_isMinOn {v u : GridFun N} (hu : u ∈ AdmissibleMass L N M₀)
    (hmin : IsMinOn (fun w ↦ (1 / 2 : ℝ) * h1Norm L N (w - v) ^ 2) (AdmissibleMass L N M₀) u)
    {w : GridFun N} (hw : w ∈ AdmissibleMass L N M₀) :
    0 ≤ h1Inner L N (u - v) (w - u) := by
  by_contra hlt; push Not at hlt
  set a : ℝ := -h1Inner L N (u - v) (w - u); set b : ℝ := h1Norm L N (w - u) ^ 2
  have ha : 0 < a := by dsimp only [a]; linarith
  have hb : 0 ≤ b := sq_nonneg _
  set t : ℝ := min 1 (a / (b + 1))
  have ht0 : 0 < t := lt_min zero_lt_one (div_pos ha (by linarith))
  have ht1 : t ≤ 1 := min_le_left _ _
  have hmem : (1 - t) • u + t • w ∈ AdmissibleMass L N M₀ :=
    admissibleMass_convex L N M₀ hu hw (by linarith) ht0.le (by ring)
  have hcomb : (1 - t) • u + t • w - v = (u - v) + t • (w - u) := by
    ext p; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hle := isMinOn_iff.mp hmin _ hmem
  rw [hcomb, h1Norm_sq, h1Norm_sq, h1Inner_add_left, h1Inner_add_right, h1Inner_add_right,
    h1Inner_smul_left, h1Inner_smul_right, h1Inner_smul_right, h1Inner_smul_left,
    h1Inner_comm L N (w - u) (u - v), ← h1Norm_sq, ← h1Norm_sq] at hle
  have hdiv : 0 ≤ 2 * h1Inner L N (u - v) (w - u) + t * b := by
    have : 0 ≤ 2 * t * h1Inner L N (u - v) (w - u) + t ^ 2 * b := by dsimp only [b]; nlinarith
    nlinarith
  have htb : t * b ≤ a * b / (b + 1) := by
    have := mul_le_mul_of_nonneg_right (min_le_right 1 (a / (b + 1))) hb
    rwa [div_mul_eq_mul_div] at this
  have hlt_a : a * b / (b + 1) < a := (div_lt_iff₀ (by linarith)).mpr (by nlinarith)
  linarith

private lemma h1Sq_add_sq_le_of_variational {v u w : GridFun N}
    (hvar : 0 ≤ h1Inner L N (u - v) (w - u)) :
    h1Norm L N (u - v) ^ 2 + h1Norm L N (w - u) ^ 2 ≤ h1Norm L N (w - v) ^ 2 := by
  have hdecomp : w - v = (w - u) + (u - v) := by
    ext p; simp only [Pi.sub_apply, Pi.add_apply]; ring
  rw [h1Norm_sq, h1Norm_sq, hdecomp, h1Norm_sq, h1Inner_add_left, h1Inner_add_right,
    h1Inner_add_right, h1Inner_comm L N (w - u) (u - v)]; linarith

/-- Existence and uniqueness of the discrete $H^1$ projection minimizer on `AdmissibleMass L N M₀`
for `0 < L` and `0 < M₀`. -/
theorem existsUnique_h1Min (hL : 0 < L) (hM : 0 < M₀) (v : GridFun N) :
    ∃! u : GridFun N, u ∈ AdmissibleMass L N M₀ ∧
      IsMinOn (fun w ↦ (1 / 2 : ℝ) * h1Norm L N (w - v) ^ 2) (AdmissibleMass L N M₀) u := by
  rcases (admissibleMass_isCompact hL M₀).exists_isMinOn
    (admissibleMass_nonempty hL hM.le) (continuous_h1Norm_sq_sub L N v).continuousOn with
    ⟨u, hu, hmin⟩
  refine ⟨u, ⟨hu, hmin⟩, fun w ⟨hw, hwmin⟩ ↦ ?_⟩
  have h1 := isMinOn_iff.mp hwmin u hu
  have h2 := h1Sq_add_sq_le_of_variational (h1Variational_of_isMinOn hu hmin hw)
  exact sub_eq_zero.mp ((h1Norm_eq_zero_iff hL _).mp (sq_eq_zero_iff.mp
    (le_antisymm (by linarith) (sq_nonneg _))))

end H1Min

section H1ProjDefs

variable (L : ℝ) (N : ℕ) [NeZero N] (M₀ : ℝ)

/-- Canonical discrete $H^1$ projection onto `AdmissibleMass L N M₀`. -/
noncomputable def h1Proj (v : GridFun N) : GridFun N :=
  @dite _ (0 < L ∧ 0 < M₀) (Classical.propDecidable _)
    (fun h ↦ (existsUnique_h1Min h.1 h.2 v).choose) (fun _ ↦ 0)

/-- KKT optimality conditions `\eqref{hproj}`–`\eqref{hpproj}` for the discrete $H^1$
projection. -/
def IsH1KKT (v u lam : GridFun N) (ξ : ℝ) : Prop :=
  u - laplacianH L N u = (v - laplacianH L N v) + lam - ξ • constOne N ∧
    (∀ p, lam p * u p = 0) ∧ (∀ p, 0 ≤ lam p) ∧ (∀ p, 0 ≤ u p) ∧
    l2Inner L N u (constOne N) = M₀

end H1ProjDefs

section H1ProjTheory

variable {L : ℝ} {N : ℕ} [NeZero N] {M₀ : ℝ}

theorem h1Proj_mem_admissibleMass (hL : 0 < L) (hM : 0 < M₀) (v : GridFun N) :
    h1Proj L N M₀ v ∈ AdmissibleMass L N M₀ := by
  unfold h1Proj; simp only [hL, hM, and_self, ↓reduceDIte]
  exact (existsUnique_h1Min hL hM v).choose_spec.1.1

theorem h1Proj_nonneg (hL : 0 < L) (hM : 0 < M₀) (v : GridFun N) (p : ZMod N × ZMod N) :
    0 ≤ h1Proj L N M₀ v p := (h1Proj_mem_admissibleMass hL hM v).1 p

theorem h1Proj_mass (hL : 0 < L) (hM : 0 < M₀) (v : GridFun N) :
    l2Inner L N (h1Proj L N M₀ v) (constOne N) = M₀ := (h1Proj_mem_admissibleMass hL hM v).2

theorem h1Proj_isMinOn (hL : 0 < L) (hM : 0 < M₀) (v : GridFun N) :
    IsMinOn (fun w ↦ (1 / 2 : ℝ) * h1Norm L N (w - v) ^ 2)
      (AdmissibleMass L N M₀) (h1Proj L N M₀ v) := by
  unfold h1Proj; simp only [hL, hM, and_self, ↓reduceDIte]
  exact (existsUnique_h1Min hL hM v).choose_spec.1.2

theorem h1Proj_unique_min (hL : 0 < L) (hM : 0 < M₀) (v : GridFun N) {w : GridFun N}
    (hw : w ∈ AdmissibleMass L N M₀)
    (hmin : IsMinOn (fun u ↦ (1 / 2 : ℝ) * h1Norm L N (u - v) ^ 2) (AdmissibleMass L N M₀) w) :
    w = h1Proj L N M₀ v :=
  (existsUnique_h1Min hL hM v).unique ⟨hw, hmin⟩
    ⟨h1Proj_mem_admissibleMass hL hM v, h1Proj_isMinOn hL hM v⟩

/-- Variational inequality for the discrete $H^1$ projection:
$\langle u - v, w - u \rangle_{H^1} \ge 0$ for every $w \in \mathrm{AdmissibleMass}(M_0)$. -/
theorem h1Proj_variational (hL : 0 < L) (hM : 0 < M₀) (v : GridFun N) {w : GridFun N}
    (hw : w ∈ AdmissibleMass L N M₀) :
    0 ≤ h1Inner L N (h1Proj L N M₀ v - v) (w - h1Proj L N M₀ v) :=
  h1Variational_of_isMinOn (h1Proj_mem_admissibleMass hL hM v) (h1Proj_isMinOn hL hM v) hw

/-- Coupled two-species $H^1$ projection minimization `\eqref{h1min}`. -/
theorem h1Proj_coupled_isMinOn {M_p M_n : ℝ} (hL : 0 < L) (hMp : 0 < M_p) (hMn : 0 < M_n)
    (v_p v_n : GridFun N) :
    IsMinOn (fun q : GridFun N × GridFun N ↦
        (1 / 2 : ℝ) * (h1Norm L N (q.1 - v_p) ^ 2 + h1Norm L N (q.2 - v_n) ^ 2))
      (AdmissibleMass L N M_p ×ˢ AdmissibleMass L N M_n)
      (h1Proj L N M_p v_p, h1Proj L N M_n v_n) :=
  isMinOn_iff.mpr fun ⟨w_p, w_n⟩ ⟨hwp, hwn⟩ ↦ by
    linarith [isMinOn_iff.mp (h1Proj_isMinOn hL hMp v_p) w_p hwp,
      isMinOn_iff.mp (h1Proj_isMinOn hL hMn v_n) w_n hwn]

/-- Uniqueness of the minimizer for the coupled two-species $H^1$ projection `\eqref{h1min}`. -/
theorem h1Proj_coupled_unique_min {M_p M_n : ℝ} (hL : 0 < L) (hMp : 0 < M_p) (hMn : 0 < M_n)
    (v_p v_n : GridFun N) {q : GridFun N × GridFun N}
    (hq : q ∈ AdmissibleMass L N M_p ×ˢ AdmissibleMass L N M_n)
    (hmin : IsMinOn (fun r : GridFun N × GridFun N ↦
        (1 / 2 : ℝ) * (h1Norm L N (r.1 - v_p) ^ 2 + h1Norm L N (r.2 - v_n) ^ 2))
      (AdmissibleMass L N M_p ×ˢ AdmissibleMass L N M_n) q) :
    q = (h1Proj L N M_p v_p, h1Proj L N M_n v_n) := by
  have hle := isMinOn_iff.mp hmin (h1Proj L N M_p v_p, h1Proj L N M_n v_n)
    ⟨h1Proj_mem_admissibleMass hL hMp v_p, h1Proj_mem_admissibleMass hL hMn v_n⟩
  have hp := h1Sq_add_sq_le_of_variational (h1Proj_variational hL hMp v_p hq.1)
  have hn := h1Sq_add_sq_le_of_variational (h1Proj_variational hL hMn v_n hq.2)
  exact Prod.ext
    (sub_eq_zero.mp ((h1Norm_eq_zero_iff hL _).mp (sq_eq_zero_iff.mp (le_antisymm
      (by nlinarith [sq_nonneg (h1Norm L N (q.2 - h1Proj L N M_n v_n))]) (sq_nonneg _)))))
    (sub_eq_zero.mp ((h1Norm_eq_zero_iff hL _).mp (sq_eq_zero_iff.mp (le_antisymm
      (by nlinarith [sq_nonneg (h1Norm L N (q.1 - h1Proj L N M_p v_p))]) (sq_nonneg _)))))

private lemma h1Inner_sub_eq_l2Inner_grad (v u z : GridFun N) :
    h1Inner L N (u - v) z =
      l2Inner L N ((u - laplacianH L N u) - (v - laplacianH L N v)) z := by
  rw [h1Inner_eq_l2Inner_sub_laplacianH]
  have h : u - v - laplacianH L N (u - v) = (u - laplacianH L N u) - (v - laplacianH L N v) := by
    rw [laplacianH_sub]; ext p; simp only [Pi.sub_apply]; ring
  rw [h]

private lemma h1Variational_of_isH1KKT {v u lam : GridFun N} {ξ : ℝ}
    (h : IsH1KKT L N M₀ v u lam ξ) {w : GridFun N} (hw : w ∈ AdmissibleMass L N M₀) :
    0 ≤ h1Inner L N (u - v) (w - u) := by
  rcases h with ⟨heq, hcomp, hlam, _, hmass⟩
  have hsub : (u - laplacianH L N u) - (v - laplacianH L N v) = lam - ξ • constOne N := by
    rw [heq]; ext p; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply]; ring
  rw [h1Inner_sub_eq_l2Inner_grad, hsub, l2Inner_sub_left, l2Inner_sub_right, l2Inner_smul_left,
    l2Inner_sub_right, l2Inner_comm L N (constOne N) w, l2Inner_comm L N (constOne N) u, hw.2,
    hmass, sub_self, mul_zero, sub_zero, l2Inner_eq_zero_of_mul_eq_zero L N hcomp, sub_zero]
  exact l2Inner_nonneg_of_nonneg L N hlam hw.1

private lemma grad_le_of_pos_of_h1Variational (hL : 0 < L) {v u : GridFun N}
    (hu : u ∈ AdmissibleMass L N M₀)
    (hvar : ∀ w ∈ AdmissibleMass L N M₀, 0 ≤ h1Inner L N (u - v) (w - u))
    {q : ZMod N × ZMod N} (hq : 0 < u q) (r : ZMod N × ZMod N) :
    ((u - laplacianH L N u) - (v - laplacianH L N v)) q ≤
      ((u - laplacianH L N u) - (v - laplacianH L N v)) r := by
  set g : GridFun N := (u - laplacianH L N u) - (v - laplacianH L N v)
  let d : GridFun N := fun p ↦ (if p = r then (1 : ℝ) else 0) - (if p = q then (1 : ℝ) else 0)
  let w : GridFun N := u + u q • d
  have hd_mass : l2Inner L N d (constOne N) = 0 := by
    rw [l2Inner_constOne_eq_sum]; simp [d, Finset.sum_sub_distrib]
  have hw_mem : w ∈ AdmissibleMass L N M₀ := by
    refine ⟨fun p ↦ ?_, ?_⟩
    · dsimp only [w, d]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      split_ifs with hpr hpq hpq
      · linarith [hu.1 p]
      · linarith [hu.1 p, hq]
      · subst hpq; linarith
      · linarith [hu.1 p]
    · rw [show w = u + u q • d from rfl, l2Inner_add_left, l2Inner_smul_left, hu.2, hd_mass,
        mul_zero, add_zero]
  have hinner : l2Inner L N g d = (meshSize L N) ^ 2 * (g r - g q) := by
    rw [l2Inner_def, dotProduct]
    have hsum : ∑ p : ZMod N × ZMod N, g p * d p = g r - g q := by
      simp only [d, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hsum]
  have hv := hvar w hw_mem
  rw [h1Inner_sub_eq_l2Inner_grad, show w - u = u q • d by
    ext p; simp only [w, Pi.sub_apply, Pi.add_apply, Pi.smul_apply]; ring,
    l2Inner_smul_right, hinner] at hv
  have hprod : 0 < u q * (meshSize L N) ^ 2 := mul_pos hq (sq_pos_of_pos (meshSize_pos hL))
  linarith [nonneg_of_mul_nonneg_right (show 0 ≤ u q * (meshSize L N) ^ 2 * (g r - g q) by
    linarith) hprod]

/-- Existence and uniqueness of the $H^1$ KKT multipliers `(lam, ξ)` at `u = h1Proj L N M₀ v`. -/
theorem existsUnique_h1KKT (hL : 0 < L) (hM : 0 < M₀) (v : GridFun N) :
    ∃! t : GridFun N × ℝ, IsH1KKT L N M₀ v (h1Proj L N M₀ v) t.1 t.2 := by
  set u := h1Proj L N M₀ v
  have hu : u ∈ AdmissibleMass L N M₀ := h1Proj_mem_admissibleMass hL hM v
  have hvar : ∀ w ∈ AdmissibleMass L N M₀, 0 ≤ h1Inner L N (u - v) (w - u) := fun w hw ↦
    h1Proj_variational hL hM v hw
  set g : GridFun N := (u - laplacianH L N u) - (v - laplacianH L N v)
  rcases exists_pos_of_admissibleMass hM hu with ⟨p₀, hp₀⟩
  let ξ : ℝ := -g p₀; let lam : GridFun N := g + ξ • constOne N
  have hkkt : IsH1KKT L N M₀ v u lam ξ := by
    refine ⟨?_, fun p ↦ ?_, fun p ↦ ?_, hu.1, hu.2⟩
    · ext p; simp only [lam, g, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, constOne_apply,
        smul_eq_mul, mul_one]; ring
    · rcases lt_or_eq_of_le (hu.1 p) with hpos | hzero
      · have h1 := grad_le_of_pos_of_h1Variational hL hu hvar hp₀ p
        have h2 := grad_le_of_pos_of_h1Variational hL hu hvar hpos p₀
        have hlamp : lam p = 0 := by
          simp only [lam, ξ, Pi.add_apply, Pi.smul_apply, constOne_apply, smul_eq_mul, mul_one]
          linarith
        rw [hlamp, zero_mul]
      · rw [← hzero, mul_zero]
    · have h1 := grad_le_of_pos_of_h1Variational hL hu hvar hp₀ p
      simp only [lam, ξ, Pi.add_apply, Pi.smul_apply, constOne_apply, smul_eq_mul, mul_one]
      linarith
  refine ⟨(lam, ξ), hkkt, fun ⟨lam', ξ'⟩ ⟨heq', hcomp', _, _, _⟩ ↦ ?_⟩
  have hlam'_p0 : lam' p₀ = 0 := (mul_eq_zero.mp (hcomp' p₀)).resolve_right hp₀.ne'
  have hp0_eq := congrFun heq' p₀
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, constOne_apply, smul_eq_mul, mul_one,
    hlam'_p0, add_zero] at hp0_eq
  have hξ_eq : ξ' = ξ := by dsimp only [ξ, g]; simp only [Pi.sub_apply]; linarith
  refine Prod.ext (funext fun p ↦ ?_) hξ_eq
  have hp := congrFun heq' p
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, constOne_apply, smul_eq_mul, mul_one,
    hξ_eq] at hp
  simp only [lam, g, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, constOne_apply, smul_eq_mul,
    mul_one]
  linarith

end H1ProjTheory

section H1KKTDefs

variable (L : ℝ) (N : ℕ) [NeZero N] (M₀ : ℝ)

/-- Mass Lagrange multiplier $\xi \in \mathbb{R}$ for the discrete $H^1$ projection. -/
noncomputable def h1ProjMultiplier (v : GridFun N) : ℝ :=
  @dite _ (0 < L ∧ 0 < M₀) (Classical.propDecidable _)
    (fun h ↦ (existsUnique_h1KKT h.1 h.2 v).choose.2) (fun _ ↦ 0)

/-- Positivity Lagrange multiplier $\lambda \in X$ for the discrete $H^1$ projection. -/
noncomputable def h1ProjDual (v : GridFun N) : GridFun N :=
  @dite _ (0 < L ∧ 0 < M₀) (Classical.propDecidable _)
    (fun h ↦ (existsUnique_h1KKT h.1 h.2 v).choose.1) (fun _ ↦ 0)

/-- First residual component $F_1(U, \xi) = -\Delta_h U^+ + U + \xi - (I - \Delta_h) v$ of the
Appendix $H^1$ semi-smooth system `\eqref{F1F2}`. -/
noncomputable def h1SystemF1 (v U : GridFun N) (ξ : ℝ) : GridFun N :=
  -laplacianH L N (fun p ↦ max (U p) 0) + U + ξ • constOne N - (v - laplacianH L N v)

theorem h1SystemF1_def (v U : GridFun N) (ξ : ℝ) : h1SystemF1 L N v U ξ =
    -laplacianH L N (fun p ↦ max (U p) 0) + U + ξ • constOne N - (v - laplacianH L N v) := rfl

/-- Second residual component $F_2(U) = \langle U^+, 1 \rangle - M_0$ of `\eqref{F1F2}`. -/
noncomputable def h1SystemF2 (U : GridFun N) : ℝ :=
  l2Inner L N (fun p ↦ max (U p) 0) (constOne N) - M₀

theorem h1SystemF2_def (U : GridFun N) :
    h1SystemF2 L N M₀ U = l2Inner L N (fun p ↦ max (U p) 0) (constOne N) - M₀ := rfl

/-- Generalized Jacobian operator $J(V, \zeta)$ from `\eqref{F1F2D}` for the $H^1$ semi-smooth
Newton method. -/
noncomputable def h1GenJacobian (U V : GridFun N) (ζ : ℝ) : GridFun N × ℝ :=
  (V - laplacianH L N (fun p ↦ @ite ℝ (0 < U p) (Classical.propDecidable _) (V p) 0) +
      ζ • constOne N,
    l2Inner L N (fun p ↦ @ite ℝ (0 < U p) (Classical.propDecidable _) (V p) 0) (constOne N))

theorem h1GenJacobian_def (U V : GridFun N) (ζ : ℝ) :
    h1GenJacobian L N U V ζ =
      (V - laplacianH L N (fun p ↦ @ite ℝ (0 < U p) (Classical.propDecidable _) (V p) 0) +
          ζ • constOne N,
        l2Inner L N (fun p ↦ @ite ℝ (0 < U p) (Classical.propDecidable _) (V p) 0) (constOne N)) :=
  rfl

/-- Exact equivalence `\eqref{F1F2}` between the $H^1$ KKT system on `(U⁺, U⁻, ξ)` and
`(F_1(U, ξ), F_2(U)) = (0, 0)`. -/
theorem isH1KKT_iff_h1System (v U : GridFun N) (ξ : ℝ) :
    IsH1KKT L N M₀ v (fun p ↦ max (U p) 0) (fun p ↦ max (-U p) 0) ξ ↔
      h1SystemF1 L N v U ξ = 0 ∧ h1SystemF2 L N M₀ U = 0 := by
  constructor
  · rintro ⟨heq, _, _, _, hmass⟩
    refine ⟨?_, by rw [h1SystemF2_def, hmass, sub_self]⟩
    rw [h1SystemF1_def]; ext p; have hp := congrFun heq p
    simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, Pi.zero_apply] at hp ⊢
    linarith [max_pos_sub_neg (U p)]
  · rintro ⟨hF1, hF2⟩
    refine ⟨?_, fun p ↦ max_neg_mul_pos (U p), fun _ ↦ le_max_right _ 0, fun _ ↦ le_max_right _ 0,
      sub_eq_zero.mp hF2⟩
    ext p; have hp := congrFun hF1 p; rw [h1SystemF1_def] at hp
    simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, Pi.zero_apply] at hp ⊢
    linarith [max_pos_sub_neg (U p)]

/-- Substitution equivalence for arbitrary `(u, lam, ξ)` via $U = u - \lambda$ (`\eqref{F1F2}`). -/
theorem isH1KKT_iff_h1System_sub (v u lam : GridFun N) (ξ : ℝ) :
    IsH1KKT L N M₀ v u lam ξ ↔
      u = (fun p ↦ max ((u - lam) p) 0) ∧
      lam = (fun p ↦ max (-(u - lam) p) 0) ∧
      h1SystemF1 L N v (u - lam) ξ = 0 ∧
      h1SystemF2 L N M₀ (u - lam) = 0 := by
  constructor
  · intro hkkt
    have hcomp := hkkt.2.1; have hlam := hkkt.2.2.1; have hu := hkkt.2.2.2.1
    have hu_eq : u = fun p ↦ max ((u - lam) p) 0 := by
      ext p; simp only [Pi.sub_apply]
      rcases lt_or_eq_of_le (hu p) with hpos | hzero
      · rw [(mul_eq_zero.mp (hcomp p)).resolve_right hpos.ne', sub_zero, max_eq_left hpos.le]
      · rw [← hzero, zero_sub, max_eq_right (by linarith [hlam p])]
    have hlam_eq : lam = fun p ↦ max (-(u - lam) p) 0 := by
      ext p; have hup := congrFun hu_eq p; simp only [Pi.sub_apply] at hup ⊢
      linarith [max_pos_sub_neg (u p - lam p)]
    have hkkt' : IsH1KKT L N M₀ v (fun p ↦ max ((u - lam) p) 0)
        (fun p ↦ max (-(u - lam) p) 0) ξ := by rwa [← hu_eq, ← hlam_eq]
    rcases (isH1KKT_iff_h1System L N M₀ v (u - lam) ξ).mp hkkt' with ⟨hF1, hF2⟩
    exact ⟨hu_eq, hlam_eq, hF1, hF2⟩
  · rintro ⟨hu_eq, hlam_eq, hF1, hF2⟩
    have h := (isH1KKT_iff_h1System L N M₀ v (u - lam) ξ).mpr ⟨hF1, hF2⟩
    rwa [← hu_eq, ← hlam_eq] at h

/-- Exact piecewise-linear identity for `h1GenJacobian`: when `U₁` and `U₂` share the same active
set `{p | 0 < U p}`, the residual difference equals `h1GenJacobian L N U₁ (U₁ - U₂) (ξ₁ - ξ₂)`. -/
theorem h1System_sub_eq_h1GenJacobian_of_active_eq (v U₁ U₂ : GridFun N) (ξ₁ ξ₂ : ℝ)
    (hact : { p : ZMod N × ZMod N | 0 < U₁ p } = { p : ZMod N × ZMod N | 0 < U₂ p }) :
    (h1SystemF1 L N v U₁ ξ₁ - h1SystemF1 L N v U₂ ξ₂,
      h1SystemF2 L N M₀ U₁ - h1SystemF2 L N M₀ U₂) =
      h1GenJacobian L N U₁ (U₁ - U₂) (ξ₁ - ξ₂) := by
  classical
  have hiff : ∀ p : ZMod N × ZMod N, 0 < U₁ p ↔ 0 < U₂ p := fun p ↦ by
    simpa [Set.ext_iff] using congrFun (congrArg Membership.mem hact) p
  have hpos_sub : (fun p ↦ max (U₁ p) 0) - (fun p ↦ max (U₂ p) 0) =
      fun p ↦ @ite ℝ (0 < U₁ p) (Classical.propDecidable _) ((U₁ - U₂) p) 0 := by
    ext p; simp only [Pi.sub_apply]
    split_ifs with hp
    · rw [max_eq_left hp.le, max_eq_left ((hiff p).mp hp).le]
    · have hp2 : ¬ (0 < U₂ p) := mt (hiff p).mpr hp
      push Not at hp hp2; rw [max_eq_right hp, max_eq_right hp2, sub_self]
  refine Prod.ext ?_ ?_
  · rw [h1GenJacobian_def, h1SystemF1_def, h1SystemF1_def, ← hpos_sub, laplacianH_sub]
    ext p; simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring
  · rw [h1GenJacobian_def, h1SystemF2_def, h1SystemF2_def, ← hpos_sub, l2Inner_sub_left]; ring

end H1KKTDefs

section H1KKTTheory

variable {L : ℝ} {N : ℕ} [NeZero N] {M₀ : ℝ}

/-- The triple `(h1Proj, h1ProjDual, h1ProjMultiplier)` satisfies `IsH1KKT`. -/
theorem isH1KKT_h1Proj (hL : 0 < L) (hM : 0 < M₀) (v : GridFun N) :
    IsH1KKT L N M₀ v (h1Proj L N M₀ v) (h1ProjDual L N M₀ v) (h1ProjMultiplier L N M₀ v) := by
  unfold h1ProjDual h1ProjMultiplier; simp only [hL, hM, and_self, ↓reduceDIte]
  exact (existsUnique_h1KKT hL hM v).choose_spec.1

theorem h1ProjDual_nonneg (hL : 0 < L) (hM : 0 < M₀) (v : GridFun N) (p : ZMod N × ZMod N) :
    0 ≤ h1ProjDual L N M₀ v p := (isH1KKT_h1Proj hL hM v).2.2.1 p

theorem h1Proj_complementarity (hL : 0 < L) (hM : 0 < M₀) (v : GridFun N) (p : ZMod N × ZMod N) :
    h1ProjDual L N M₀ v p * h1Proj L N M₀ v p = 0 := (isH1KKT_h1Proj hL hM v).2.1 p

theorem h1Proj_kkt_eq (hL : 0 < L) (hM : 0 < M₀) (v : GridFun N) :
    h1Proj L N M₀ v - laplacianH L N (h1Proj L N M₀ v) =
      (v - laplacianH L N v) + h1ProjDual L N M₀ v - h1ProjMultiplier L N M₀ v • constOne N :=
  (isH1KKT_h1Proj hL hM v).1

/-- Uniqueness of the $H^1$ KKT triple `(u, lam, ξ)` for `0 < L` and `0 < M₀`. -/
theorem isH1KKT_unique (hL : 0 < L) (hM : 0 < M₀) {v u₁ lam₁ u₂ lam₂ : GridFun N} {ξ₁ ξ₂ : ℝ}
    (h₁ : IsH1KKT L N M₀ v u₁ lam₁ ξ₁) (h₂ : IsH1KKT L N M₀ v u₂ lam₂ ξ₂) :
    u₁ = u₂ ∧ lam₁ = lam₂ ∧ ξ₁ = ξ₂ := by
  have hmin : ∀ {u lam : GridFun N} {ξ : ℝ}, IsH1KKT L N M₀ v u lam ξ → u = h1Proj L N M₀ v := by
    intro u lam ξ hkkt
    refine h1Proj_unique_min hL hM v ⟨hkkt.2.2.2.1, hkkt.2.2.2.2⟩ (isMinOn_iff.mpr fun w hw ↦ ?_)
    have h := h1Sq_add_sq_le_of_variational (h1Variational_of_isH1KKT hkkt hw)
    nlinarith [sq_nonneg (h1Norm L N (w - u))]
  have hu₁ := hmin h₁; have hu₂ := hmin h₂
  subst hu₁; have hu : h1Proj L N M₀ v = u₂ := hu₂.symm; subst hu
  have hpair : (lam₁, ξ₁) = (lam₂, ξ₂) := (existsUnique_h1KKT hL hM v).unique h₁ h₂
  exact ⟨rfl, congrArg Prod.fst hpair, congrArg Prod.snd hpair⟩

/-- Equivalence between the $H^1$ KKT conditions `\eqref{hproj}`–`\eqref{hpproj}` and global
minimization on `AdmissibleMass L N M₀`. -/
theorem isH1KKT_iff_h1Min (hL : 0 < L) (hM : 0 < M₀) (v u : GridFun N) :
    (∃ lam ξ, IsH1KKT L N M₀ v u lam ξ) ↔
      u ∈ AdmissibleMass L N M₀ ∧
        IsMinOn (fun w ↦ (1 / 2 : ℝ) * h1Norm L N (w - v) ^ 2) (AdmissibleMass L N M₀) u := by
  constructor
  · rintro ⟨lam, ξ, hkkt⟩
    refine ⟨⟨hkkt.2.2.2.1, hkkt.2.2.2.2⟩, isMinOn_iff.mpr fun w hw ↦ ?_⟩
    have h := h1Sq_add_sq_le_of_variational (h1Variational_of_isH1KKT hkkt hw)
    nlinarith [sq_nonneg (h1Norm L N (w - u))]
  · rintro ⟨hu, hmin⟩
    have heq : u = h1Proj L N M₀ v := h1Proj_unique_min hL hM v hu hmin
    exact ⟨h1ProjDual L N M₀ v, h1ProjMultiplier L N M₀ v, heq ▸ isH1KKT_h1Proj hL hM v⟩

/-- Multiplier identity $\xi = \langle \lambda, 1 \rangle / L^2$ for the $H^1$ projection when
$\langle v, 1 \rangle = M_0$ (using $\langle \Delta_h u, 1 \rangle = 0$). -/
theorem h1ProjMultiplier_eq_of_mass (hL : 0 < L) (hM : 0 < M₀) {v : GridFun N}
    (hv : l2Inner L N v (constOne N) = M₀) :
    h1ProjMultiplier L N M₀ v = l2Inner L N (h1ProjDual L N M₀ v) (constOne N) / L ^ 2 := by
  have h1 := congrArg (fun f ↦ l2Inner L N f (constOne N)) (h1Proj_kkt_eq hL hM v)
  simp only [l2Inner_sub_left, l2Inner_add_left, l2Inner_smul_left, l2Inner_laplacianH_constOne,
    l2Inner_constOne_constOne, h1Proj_mass hL hM v, hv, sub_zero] at h1
  exact (eq_div_iff (pow_ne_zero 2 hL.ne')).mpr (by linarith)

/-- Nonnegativity of the $H^1$ mass multiplier $\xi \ge 0$ when $\langle v, 1 \rangle = M_0$
(Lemma 4.1 of Section 4). -/
theorem h1ProjMultiplier_nonneg_of_mass (hL : 0 < L) (hM : 0 < M₀) {v : GridFun N}
    (hv : l2Inner L N v (constOne N) = M₀) : 0 ≤ h1ProjMultiplier L N M₀ v := by
  rw [h1ProjMultiplier_eq_of_mass hL hM hv]
  exact div_nonneg (l2Inner_nonneg_of_nonneg L N (h1ProjDual_nonneg hL hM v)
    (fun _ ↦ zero_le_one)) (sq_nonneg L)

/-- Discrete $H^1$ projection energy dissipation (Lemma 4.2 of Section 4):
$\|u\|_{H^1}^2 + \|u - v\|_{H^1}^2 \le \|v\|_{H^1}^2$ when $\langle v, 1 \rangle = M_0$. -/
theorem h1Proj_norm_sq_add_sub_sq_le (hL : 0 < L) (hM : 0 < M₀) {v : GridFun N}
    (hv : l2Inner L N v (constOne N) = M₀) :
    h1Norm L N (h1Proj L N M₀ v) ^ 2 + h1Norm L N (h1Proj L N M₀ v - v) ^ 2 ≤
      h1Norm L N v ^ 2 := by
  set u := h1Proj L N M₀ v
  have hsub : (u - laplacianH L N u) - (v - laplacianH L N v) =
      h1ProjDual L N M₀ v - h1ProjMultiplier L N M₀ v • constOne N := by
    rw [show u - laplacianH L N u = (v - laplacianH L N v) + h1ProjDual L N M₀ v -
      h1ProjMultiplier L N M₀ v • constOne N from h1Proj_kkt_eq hL hM v]
    ext p; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply]; ring
  have hinner : h1Inner L N (u - v) u = -h1ProjMultiplier L N M₀ v * M₀ := by
    rw [h1Inner_sub_eq_l2Inner_grad, hsub, l2Inner_sub_left, l2Inner_smul_left,
      l2Inner_eq_zero_of_mul_eq_zero L N (h1Proj_complementarity hL hM v),
      l2Inner_comm L N (constOne N) u, h1Proj_mass hL hM v]; ring
  nlinarith [h1Inner_sub_self_eq L N u v, h1ProjMultiplier_nonneg_of_mass hL hM hv]

/-- Discrete $H^1$ projection error contraction (Lemma 4.3 / `\eqref{hep}`):
$\|w - u\|_{H^1}^2 + \|(w - u) - (w - v)\|_{H^1}^2 \le \|w - v\|_{H^1}^2$ for
$w \in \mathrm{AdmissibleMass}(M_0)$. -/
theorem h1Proj_error_contraction (hL : 0 < L) (hM : 0 < M₀) (v : GridFun N) {w : GridFun N}
    (hw : w ∈ AdmissibleMass L N M₀) :
    h1Norm L N (w - h1Proj L N M₀ v) ^ 2 +
      h1Norm L N ((w - h1Proj L N M₀ v) - (w - v)) ^ 2 ≤ h1Norm L N (w - v) ^ 2 := by
  have hdiff : (w - h1Proj L N M₀ v) - (w - v) = -(h1Proj L N M₀ v - v) := by
    ext p; simp only [Pi.sub_apply, Pi.neg_apply]; ring
  rw [hdiff, h1Norm_neg]
  linarith [h1Sq_add_sq_le_of_variational (h1Proj_variational hL hM v hw)]

/-- Nonsingularity of the generalized Jacobian `\eqref{F1F2D}`: whenever the active set
`{p | 0 < U p}` is nonempty and `0 < L`, `h1GenJacobian L N U` has trivial kernel. -/
theorem h1GenJacobian_injective (hL : 0 < L) {U : GridFun N} (hact : ∃ p₀, 0 < U p₀)
    {V : GridFun N} {ζ : ℝ} (hker : h1GenJacobian L N U V ζ = (0, 0)) : V = 0 ∧ ζ = 0 := by
  classical
  set W : GridFun N := fun p ↦ @ite ℝ (0 < U p) (Classical.propDecidable _) (V p) 0
  have h1 : V - laplacianH L N W + ζ • constOne N = 0 := congrArg Prod.fst hker
  have h2 : l2Inner L N W (constOne N) = 0 := congrArg Prod.snd hker
  have hVW : l2Inner L N V W = l2Inner L N W W := by
    rw [l2Inner_def, l2Inner_def, dotProduct, dotProduct]; congr 1
    refine Finset.sum_congr rfl fun p _ ↦ by dsimp only [W]; split_ifs <;> ring
  have hnorm0 : h1Norm L N W ^ 2 = 0 := by
    have h0 := congrArg (fun f ↦ l2Inner L N f W) h1
    simp only [l2Inner_zero_left, l2Inner_add_left, l2Inner_sub_left, l2Inner_smul_left,
      l2Inner_comm L N (constOne N) W, h2, mul_zero, add_zero] at h0
    rw [h1Norm_sq, h1Inner_def, summation_by_parts_laplacian, ← hVW]; linarith
  have hW0 : W = 0 := (h1Norm_eq_zero_iff hL W).mp (sq_eq_zero_iff.mp hnorm0)
  rw [hW0, laplacianH_zero, sub_zero] at h1
  rcases hact with ⟨p₀, hp₀⟩
  have hVp0 : V p₀ = 0 := by simpa [W, hp₀] using congrFun hW0 p₀
  have hζ : ζ = 0 := by
    simpa [Pi.add_apply, Pi.smul_apply, constOne_apply, smul_eq_mul, hVp0] using congrFun h1 p₀
  rw [hζ, zero_smul, add_zero] at h1
  exact ⟨h1, hζ⟩

end H1KKTTheory

end Papers.arxiv_2403_04291
