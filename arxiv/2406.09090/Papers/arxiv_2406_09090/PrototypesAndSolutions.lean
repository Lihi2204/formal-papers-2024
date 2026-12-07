module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petru Jebelean, "Potential systems with
   singular $\Phi$-Laplacian", arXiv:2406.09090, https://arxiv.org/abs/2406.09090, DOI:
   https://doi.org/10.1142/s0219199725500415. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_09090.Defs

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.FDeriv.Norm

/-!
# Relativistic Prototype, Classical Boundary Subdifferentials, and Solution Notions

Relativistic singular $\phi$-Laplacian prototype $\mathcal{R}$, normal-cone
boundary subdifferential specializations (1.3)–(1.7), boundary-value solution notions for the
main system, forced system, and auxiliary monotone problems $[\mathcal{P}_\gamma(h)]$,
$(\mathcal{D}_{x, y})$, and $(\mathcal{N}_{x, y})$, and the a priori strip bound
$(u(0), u(T)) \in D_{Ta} \cap D(\partial j)$ for Petru Jebelean, *Potential systems with singular
$\phi$-Laplacian*, `arXiv:2406.09090v2` (`main.tex`, Sections 1
and 2). All declarations are proved under standard Lean axioms.

## Main declarations

- **Relativistic prototype**: `relativisticPotential`, `relativisticPhi`,
  `isSingularPhiPotential_relativistic`.
- **Boundary subdifferentials**: `mem_subdifferential_add_indicatorEReal_iff`,
  `isBoundaryPotential_add_indicatorEReal`, `isBoundaryPotential_indicatorEReal`,
  `mem_subdifferential_indicator_zero_iff`, `mem_subdifferential_indicator_univ_iff`,
  `mem_subdifferential_indicator_diagSubspace_iff`,
  `mem_subdifferential_indicator_antidiagSubspace_iff`.
- **Solution notions and strip bound**: `IsProblemSolution`, `forcedPotential`,
  `IsForcedProblemSolution`, `IsAuxSolution`, `IsDirichletAuxSolution`, `IsNeumannAuxSolution`,
  `dirichletBC`, `neumannBC`, `norm_endRight_sub_endLeft_lt`, `endpointTrace_mem_openStrip`,
  `IsProblemSolution.endpointTrace_mem_openStrip_inter_effectiveDomain`.

## Source correspondence

- Relativistic prototype (`main.tex` lines 100–106): `relativisticPotential`, `relativisticPhi`,
  `isSingularPhiPotential_relativistic`.
- Classical boundary conditions `\label{dirh}`, `\label{neuh}`, `\label{peri}`, `\label{aperi}`,
  `\label{ncon}` (`main.tex` lines 133–158): `isBoundaryPotential_add_indicatorEReal`,
  `mem_subdifferential_add_indicatorEReal_iff`, `mem_subdifferential_indicator_zero_iff`,
  `mem_subdifferential_indicator_univ_iff`, `mem_subdifferential_indicator_diagSubspace_iff`,
  `mem_subdifferential_indicator_antidiagSubspace_iff`.
- Solution notions `\label{sysp}`, `\label{bcsysp}`, `\label{dirstrip}`, `\label{stripsol}`,
  `\label{sysper1}` (`main.tex` lines 68–93, 115–128, 741): `IsProblemSolution`,
  `forcedPotential`, `IsForcedProblemSolution`, `isForcedProblemSolution_iff_isProblemSolution`,
  `norm_endRight_sub_endLeft_lt`, `endpointTrace_mem_openStrip`,
  `IsProblemSolution.endpointTrace_mem_openStrip_inter_effectiveDomain`.
- Auxiliary problems `[P_γ(h)]`, `(D_{x,y})`, `(N_{x,y})` (`main.tex` lines 179–185, 213–230):
  `IsAuxSolution`, `IsDirichletAuxSolution`, `IsNeumannAuxSolution`, `dirichletBC`, `neumannBC`,
  `isDirichletAuxSolution_iff_isAuxSolution`, `isNeumannAuxSolution_iff_isAuxSolution`.
-/

public section

namespace Papers.arxiv_2406_09090

open Filter MeasureTheory Set Topology
open scoped ENNReal Gradient InnerProductSpace NNReal RealInnerProductSpace

/-! ### 1. Relativistic Prototype and Classical Boundary Subdifferentials -/

/-- Relativistic singular potential $\Phi(y) = -\sqrt{1 - \|y\|^2}$. -/
noncomputable def relativisticPotential (N : ℕ) (y : VecN N) : ℝ := -Real.sqrt (1 - ‖y‖ ^ 2)

theorem relativisticPotential_def (N : ℕ) (y : VecN N) :
    relativisticPotential N y = -Real.sqrt (1 - ‖y‖ ^ 2) := by
  unfold relativisticPotential; rfl

@[simp, grind =] theorem relativisticPotential_apply (N : ℕ) (y : VecN N) :
    relativisticPotential N y = -Real.sqrt (1 - ‖y‖ ^ 2) := by
  unfold relativisticPotential; rfl

/-- Relativistic homeomorphism $\phi(y) = (1 - \|y\|^2)^{-1/2} y$. -/
noncomputable def relativisticPhi (N : ℕ) (y : VecN N) : VecN N :=
  (Real.sqrt (1 - ‖y‖ ^ 2))⁻¹ • y

theorem relativisticPhi_def (N : ℕ) (y : VecN N) :
    relativisticPhi N y = (Real.sqrt (1 - ‖y‖ ^ 2))⁻¹ • y := by
  unfold relativisticPhi; rfl

@[simp, grind =] theorem relativisticPhi_apply (N : ℕ) (y : VecN N) :
    relativisticPhi N y = (Real.sqrt (1 - ‖y‖ ^ 2))⁻¹ • y := by
  unfold relativisticPhi; rfl

/-- The relativistic pair $(\Phi, \phi)$ satisfies $(H_\Phi)$ with singularity radius $a = 1$
in every dimension $N \in \mathbb{N}$. -/
theorem isSingularPhiPotential_relativistic (N : ℕ) :
    IsSingularPhiPotential 1 (relativisticPotential N) (relativisticPhi N) := by
  have hball_pos : ∀ {y : VecN N}, y ∈ Metric.ball 0 1 → 0 < 1 - ‖y‖ ^ 2 := fun {y} hy ↦ by
    have hlt : ‖y‖ < 1 := by simpa using hy
    have hsq : ‖y‖ ^ 2 < 1 := by nlinarith [norm_nonneg y]
    linarith
  refine ⟨zero_lt_one, ?_, by simp, fun y _ ↦ by simp [Real.sqrt_nonneg],
    (Real.continuous_sqrt.comp (continuous_const.sub (continuous_norm.pow 2))).neg.continuousOn,
    ?_, ?_, ?_⟩
  · refine ⟨{
      toFun := fun y ↦ relativisticPhi N y
      invFun := fun z ↦ ⟨(Real.sqrt (1 + ‖z‖ ^ 2))⁻¹ • z, ?_⟩
      left_inv := fun ⟨y, hy⟩ ↦ ?_
      right_inv := fun z ↦ ?_
      continuous_toFun := ?_
      continuous_invFun := ?_ }, fun _ ↦ rfl⟩
    · have hr_pos : 0 < Real.sqrt (1 + ‖z‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)
      have hlt : ‖z‖ < Real.sqrt (1 + ‖z‖ ^ 2) := by
        calc ‖z‖ = Real.sqrt (‖z‖ ^ 2) := (Real.sqrt_sq (norm_nonneg z)).symm
          _ < Real.sqrt (1 + ‖z‖ ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg _) (lt_one_add _)
      simp only [Metric.mem_ball, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le)]
      exact (inv_mul_lt_iff₀ hr_pos).mpr (by simpa using hlt)
    · ext1; simp only [relativisticPhi_apply]
      set s := Real.sqrt (1 - ‖y‖ ^ 2)
      have hs_pos : 0 < s := Real.sqrt_pos.mpr (hball_pos hy)
      have hs_sq : s ^ 2 = 1 - ‖y‖ ^ 2 := Real.sq_sqrt (hball_pos hy).le
      have hnorm : 1 + ‖s⁻¹ • y‖ ^ 2 = (s⁻¹) ^ 2 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le), mul_pow]
        field_simp [hs_pos.ne']; linarith
      rw [hnorm, Real.sqrt_sq (inv_nonneg.mpr hs_pos.le), inv_inv, smul_inv_smul₀ hs_pos.ne']
    · simp only [relativisticPhi_apply]
      set r := Real.sqrt (1 + ‖z‖ ^ 2)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
      have hr_sq : r ^ 2 = 1 + ‖z‖ ^ 2 := Real.sq_sqrt (by positivity)
      have hnorm : 1 - ‖r⁻¹ • z‖ ^ 2 = (r⁻¹) ^ 2 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), mul_pow]
        field_simp [hr_pos.ne']; linarith
      rw [hnorm, Real.sqrt_sq (inv_nonneg.mpr hr_pos.le), inv_inv, smul_inv_smul₀ hr_pos.ne']
    · refine Continuous.smul (Continuous.inv₀ ?_ fun y ↦ (Real.sqrt_pos.mpr (hball_pos y.2)).ne')
        continuous_subtype_val
      fun_prop
    · refine Continuous.subtype_mk ?_ _
      have hne : ∀ z : VecN N, Real.sqrt (1 + ‖z‖ ^ 2) ≠ 0 :=
        fun z ↦ (Real.sqrt_pos.mpr (by positivity)).ne'
      fun_prop (disch := exact hne)
  · refine ⟨convex_closedBall 0 1, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
    simp only [relativisticPotential_apply, smul_eq_mul]
    have hx1 : 0 ≤ 1 - ‖x‖ ^ 2 := by
      have h : ‖x‖ ≤ 1 := by simpa using hx
      nlinarith [norm_nonneg x]
    have hy1 : 0 ≤ 1 - ‖y‖ ^ 2 := by
      have h : ‖y‖ ≤ 1 := by simpa using hy
      nlinarith [norm_nonneg y]
    set ux := Real.sqrt (1 - ‖x‖ ^ 2)
    set uy := Real.sqrt (1 - ‖y‖ ^ 2)
    have hux_sq : ux ^ 2 = 1 - ‖x‖ ^ 2 := Real.sq_sqrt hx1
    have huy_sq : uy ^ 2 = 1 - ‖y‖ ^ 2 := Real.sq_sqrt hy1
    have hb_eq : b = 1 - a := by linarith
    have hcomb_norm : ‖a • x + b • y‖ ^ 2 = a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - a * b * ‖x - y‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha.le,
        Real.norm_of_nonneg hb.le, real_inner_smul_left, real_inner_smul_right, norm_sub_sq_real,
        hb_eq]
      ring
    have hdiff : (1 - ‖a • x + b • y‖ ^ 2) - (a * ux + b * uy) ^ 2 =
        a * b * (‖x - y‖ ^ 2 + (ux - uy) ^ 2) := by
      rw [hcomb_norm, hb_eq]
      linear_combination -(a * (1 - a) + a ^ 2) * hux_sq -
        (a * (1 - a) + (1 - a) ^ 2) * huy_sq
    have hpos : 0 < a * b * (‖x - y‖ ^ 2 + (ux - uy) ^ 2) :=
      mul_pos (mul_pos ha hb)
        (add_pos_of_pos_of_nonneg (sq_pos_of_pos (norm_sub_pos_iff.mpr hxy)) (sq_nonneg _))
    have hlt_sq : (a * ux + b * uy) ^ 2 < 1 - ‖a • x + b • y‖ ^ 2 := by linarith
    have hB_nonneg : 0 ≤ a * ux + b * uy :=
      add_nonneg (mul_nonneg ha.le (Real.sqrt_nonneg _)) (mul_nonneg hb.le (Real.sqrt_nonneg _))
    have hlt_sqrt : a * ux + b * uy < Real.sqrt (1 - ‖a • x + b • y‖ ^ 2) := by
      rw [← Real.sqrt_sq hB_nonneg]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hlt_sq
    linarith
  · intro y hy
    refine ContDiffAt.contDiffWithinAt ?_
    have hinner : ContDiffAt ℝ 1 (fun z : VecN N ↦ 1 - ‖z‖ ^ 2) y :=
      contDiffAt_const.sub (contDiff_norm_sq ℝ).contDiffAt
    exact ((Real.contDiffAt_sqrt (hball_pos hy).ne').comp y hinner).neg
  · intro y hy
    rw [hasGradientAt_iff_hasFDerivAt]
    have hsq : HasFDerivAt (fun z : VecN N ↦ 1 - ‖z‖ ^ 2) (-((2 : ℕ) • innerSL ℝ y)) y :=
      ((hasFDerivAt_id y).norm_sq).const_sub (1 : ℝ)
    have hcomp := ((Real.hasDerivAt_sqrt (hball_pos hy).ne').comp_hasFDerivAt y hsq).neg
    refine hcomp.congr_fderiv ?_
    ext v
    simp only [neg_apply, smul_apply, innerSL_apply_apply,
      InnerProductSpace.toDual_apply_apply, relativisticPhi_apply, real_inner_smul_left,
      nsmul_eq_mul, Nat.cast_ofNat]
    ring

/-- Subdifferential formula for $j = g + \iota_K$ with convex differentiable $g$ and convex $K$:
$\xi \in \partial(g + \iota_K)(z) \iff z \in K \land \xi - \nabla g(z) \in N_K(z)$. -/
theorem mem_subdifferential_add_indicatorEReal_iff {N : ℕ} {g : EndpointSpace N → ℝ}
    {K : Set (EndpointSpace N)} (hg_conv : ConvexOn ℝ Set.univ g) (hg_diff : Differentiable ℝ g)
    (hK_conv : Convex ℝ K) {z ξ : EndpointSpace N} :
    ξ ∈ TauCeti.subdifferential (innerₗ (EndpointSpace N))
      (fun w ↦ (g w : EReal) + MonotoneOperator.indicatorEReal K w) z ↔
      z ∈ K ∧ ξ - gradient g z ∈ VariationalAnalysis.convexNormalCone K z := by
  classical
  have hfun : (fun w ↦ (g w : EReal) + MonotoneOperator.indicatorEReal K w) =
      fun w ↦ if w ∈ K then (g w : EReal) else ⊤ := by
    funext w; by_cases hw : w ∈ K <;> simp [hw]
  by_cases hz : z ∈ K
  · rw [hfun, TauCeti.mem_subdifferential_ite_iff (innerₗ (EndpointSpace N)) hz,
      VariationalAnalysis.mem_convexNormalCone_iff]
    simp only [innerₗ_apply_apply, hz, true_and]
    refine ⟨fun h y hy ↦ ?_, fun h y hy ↦ ?_⟩
    · have hdir :
          HasDerivAt (fun t : ℝ ↦ g (z + t • (y - z))) ⟪gradient g z, y - z⟫_ℝ (0 : ℝ) := by
        have hline : HasDerivAt (fun t : ℝ ↦ z + t • (y - z)) (y - z) (0 : ℝ) := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - z)).const_add z
        have hgf : HasFDerivAt g ((InnerProductSpace.toDual ℝ (EndpointSpace N)) (gradient g z))
            (z + (0 : ℝ) • (y - z)) := by
          simpa using hasGradientAt_iff_hasFDerivAt.mp (hg_diff z).hasGradientAt
        simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
          hgf.comp_hasDerivAt (0 : ℝ) hline
      let seq : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
      have hseq : Tendsto seq atTop (𝓝[≠] 0) :=
        tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
          Filter.Eventually.of_forall fun n ↦ one_div_ne_zero (by positivity)⟩
      have hlim := (hasDerivAt_iff_tendsto_slope.mp hdir).comp hseq
      have hle : ⟪ξ, y - z⟫_ℝ ≤ ⟪gradient g z, y - z⟫_ℝ := by
        refine ge_of_tendsto hlim (Filter.Eventually.of_forall fun n ↦ ?_)
        have ht_pos : 0 < seq n := one_div_pos.mpr (by positivity)
        have ht1 : 0 ≤ 1 - seq n := sub_nonneg.mpr
          ((div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n]))
        have hmem : z + seq n • (y - z) ∈ K := by
          rw [show z + seq n • (y - z) = (1 - seq n) • z + seq n • y by
            rw [sub_smul, one_smul, smul_sub]; abel]
          exact hK_conv hz hy ht1 ht_pos.le (sub_add_cancel 1 (seq n))
        have hineq := h (z + seq n • (y - z)) hmem
        rw [add_sub_cancel_left, real_inner_smul_left, real_inner_comm ξ (y - z)] at hineq
        dsimp only [Function.comp_def]
        rw [slope_def_module, sub_zero, smul_eq_mul, zero_smul, add_zero]
        exact (le_inv_mul_iff₀ ht_pos).mpr (by linarith)
      rw [inner_sub_left]
      linarith
    · have hg_sub : g z + ⟪gradient g z, y - z⟫_ℝ ≤ g y := by
        have hdir :
            HasDerivAt (fun t : ℝ ↦ g (z + t • (y - z))) ⟪gradient g z, y - z⟫_ℝ (0 : ℝ) := by
          have hline : HasDerivAt (fun t : ℝ ↦ z + t • (y - z)) (y - z) (0 : ℝ) := by
            simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - z)).const_add z
          have hgf : HasFDerivAt g ((InnerProductSpace.toDual ℝ (EndpointSpace N)) (gradient g z))
              (z + (0 : ℝ) • (y - z)) := by
            simpa using hasGradientAt_iff_hasFDerivAt.mp (hg_diff z).hasGradientAt
          simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
            hgf.comp_hasDerivAt (0 : ℝ) hline
        let seq : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
        have hseq : Tendsto seq atTop (𝓝[≠] 0) :=
          tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
            Filter.Eventually.of_forall fun n ↦ one_div_ne_zero (by positivity)⟩
        have hlim := (hasDerivAt_iff_tendsto_slope.mp hdir).comp hseq
        have hle : ⟪gradient g z, y - z⟫_ℝ ≤ g y - g z := by
          refine le_of_tendsto hlim (Filter.Eventually.of_forall fun n ↦ ?_)
          have ht_pos : 0 < seq n := one_div_pos.mpr (by positivity)
          have ht1 : 0 ≤ 1 - seq n := sub_nonneg.mpr
            ((div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n]))
          have hcomb : z + seq n • (y - z) = (1 - seq n) • z + seq n • y := by
            rw [sub_smul, one_smul, smul_sub]; abel
          have hineq :=
            hg_conv.2 (Set.mem_univ z) (Set.mem_univ y) ht1 ht_pos.le (sub_add_cancel 1 (seq n))
          rw [← hcomb, smul_eq_mul, smul_eq_mul] at hineq
          dsimp only [Function.comp_def]
          rw [slope_def_module, sub_zero, smul_eq_mul, zero_smul, add_zero]
          exact (inv_mul_le_iff₀ ht_pos).mpr (by linarith)
        linarith
      have hxy := h y hy
      rw [inner_sub_left, real_inner_comm (y - z) ξ] at hxy
      linarith
  · refine ⟨fun h ↦ False.elim ?_, fun h ↦ False.elim (hz h.1)⟩
    exact TauCeti.ne_top_of_mem_subdifferential (innerₗ (EndpointSpace N)) h (by simp [hz])

/-- For convex differentiable $g$ with $g(0) = 0$, $\nabla g(0) = 0$, and closed convex $K \ni 0$,
the potential $j = g + \iota_K$ satisfies $(H_j)$. -/
theorem isBoundaryPotential_add_indicatorEReal {N : ℕ} {g : EndpointSpace N → ℝ}
    {K : Set (EndpointSpace N)} (hg_conv : ConvexOn ℝ Set.univ g) (hg_diff : Differentiable ℝ g)
    (hg_zero : g 0 = 0) (hgrad_zero : gradient g 0 = 0) (hK_closed : IsClosed K)
    (hK_conv : Convex ℝ K) (h0K : (0 : EndpointSpace N) ∈ K) :
    IsBoundaryPotential (fun z ↦ (g z : EReal) + MonotoneOperator.indicatorEReal K z) := by
  classical
  have hfun : (fun z ↦ (g z : EReal) + MonotoneOperator.indicatorEReal K z) =
      fun z ↦ if z ∈ K then (g z : EReal) else ⊤ := by
    funext z; by_cases hz : z ∈ K <;> simp [hz]
  refine ⟨TauCeti.isProper_iff.mpr
    ⟨fun z ↦ by rw [congr_fun hfun z]; by_cases hz : z ∈ K <;> simp [hz],
      0, by simp [h0K, hg_zero]⟩,
    ?_, ?_, by simp [h0K, hg_zero], ?_⟩
  · rw [hfun]
    rintro ⟨x₁, r₁⟩ hx₁ ⟨x₂, r₂⟩ hx₂ a b ha hb hab
    by_cases h₁ : x₁ ∈ K <;> simp only [Set.mem_ofPred_eq, h₁, ↓reduceIte, top_le_iff,
      EReal.coe_ne_top] at hx₁
    by_cases h₂ : x₂ ∈ K <;> simp only [Set.mem_ofPred_eq, h₂, ↓reduceIte, top_le_iff,
      EReal.coe_ne_top] at hx₂
    have hmem : a • x₁ + b • x₂ ∈ K := hK_conv h₁ h₂ ha hb hab
    simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
      smul_eq_mul, hmem, ↓reduceIte, EReal.coe_le_coe_iff] at hx₁ hx₂ ⊢
    have hg_le := hg_conv.2 (Set.mem_univ x₁) (Set.mem_univ x₂) ha hb hab
    simp only [smul_eq_mul] at hg_le
    nlinarith
  · rw [hfun, lowerSemicontinuous_iff_isClosed_preimage]
    intro a
    induction a using EReal.rec with
    | bot =>
      have hempty : (fun z ↦ if z ∈ K then (g z : EReal) else ⊤) ⁻¹' Set.Iic ⊥ = ∅ := by
        ext z; by_cases hz : z ∈ K <;> simp [hz]
      rw [hempty]; exact isClosed_empty
    | coe r =>
      have hpre : (fun z ↦ if z ∈ K then (g z : EReal) else ⊤) ⁻¹' Set.Iic (r : EReal) =
          K ∩ {z | g z ≤ r} := by
        ext z; by_cases hz : z ∈ K <;> simp [hz]
      rw [hpre]
      exact hK_closed.inter (isClosed_le hg_diff.continuous continuous_const)
    | top =>
      have huniv : (fun z ↦ if z ∈ K then (g z : EReal) else ⊤) ⁻¹' Set.Iic ⊤ = Set.univ := by
        ext z; simp
      rw [huniv]; exact isClosed_univ
  · rw [mem_subdifferential_add_indicatorEReal_iff hg_conv hg_diff hK_conv]
    exact ⟨h0K, by simpa [hgrad_zero] using VariationalAnalysis.zero_mem_convexNormalCone h0K⟩

/-- Indicator of a closed convex set $K \ni 0$ satisfies $(H_j)$. -/
theorem isBoundaryPotential_indicatorEReal {N : ℕ} {K : Set (EndpointSpace N)}
    (hK_closed : IsClosed K) (hK_conv : Convex ℝ K) (h0K : (0 : EndpointSpace N) ∈ K) :
    IsBoundaryPotential (MonotoneOperator.indicatorEReal K) := by
  have hg0 : ConvexOn ℝ Set.univ (fun _ : EndpointSpace N ↦ (0 : ℝ)) := convexOn_const 0 convex_univ
  have hgd0 : Differentiable ℝ (fun _ : EndpointSpace N ↦ (0 : ℝ)) := differentiable_const 0
  have hgr0 : gradient (fun _ : EndpointSpace N ↦ (0 : ℝ)) 0 = 0 := by simp [gradient]
  simpa using isBoundaryPotential_add_indicatorEReal hg0 hgd0 rfl hgr0 hK_closed hK_conv h0K

/-- Homogeneous Dirichlet boundary subdifferential ($K = \{0\}$). -/
theorem mem_subdifferential_indicator_zero_iff {N : ℕ} (u₀ uT ξ₀ ξT : VecN N) :
    endpointPair ξ₀ (-ξT) ∈ TauCeti.subdifferential (innerₗ (EndpointSpace N))
      (MonotoneOperator.indicatorEReal {(0 : EndpointSpace N)}) (endpointPair u₀ uT) ↔
      u₀ = 0 ∧ uT = 0 := by
  rw [MonotoneOperator.subdifferential_indicatorEReal_eq_convexNormalCone,
    VariationalAnalysis.mem_convexNormalCone_iff]
  simp only [Set.mem_singleton_iff, ← endpointPair_zero, endpointPair_inj, forall_eq]
  exact ⟨fun h ↦ h.1, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2⟩, by simp [h1, h2]⟩⟩

/-- Homogeneous Neumann boundary subdifferential ($K = \mathbb{R}^N \times \mathbb{R}^N$). -/
theorem mem_subdifferential_indicator_univ_iff {N : ℕ} (u₀ uT ξ₀ ξT : VecN N) :
    endpointPair ξ₀ (-ξT) ∈ TauCeti.subdifferential (innerₗ (EndpointSpace N))
      (MonotoneOperator.indicatorEReal (Set.univ : Set (EndpointSpace N))) (endpointPair u₀ uT) ↔
      ξ₀ = 0 ∧ ξT = 0 := by
  rw [MonotoneOperator.subdifferential_indicatorEReal_eq_convexNormalCone,
    VariationalAnalysis.convexNormalCone_univ, Set.mem_singleton_iff, ← endpointPair_zero,
    endpointPair_inj, neg_eq_zero]

/-- Periodic boundary subdifferential ($K = d_N^1$). -/
theorem mem_subdifferential_indicator_diagSubspace_iff {N : ℕ} (u₀ uT ξ₀ ξT : VecN N) :
    endpointPair ξ₀ (-ξT) ∈ TauCeti.subdifferential (innerₗ (EndpointSpace N))
      (MonotoneOperator.indicatorEReal (diagSubspace N)) (endpointPair u₀ uT) ↔
      u₀ = uT ∧ ξ₀ = ξT := by
  rw [MonotoneOperator.subdifferential_indicatorEReal_eq_convexNormalCone,
    VariationalAnalysis.mem_convexNormalCone_iff, mem_diagSubspace_iff]
  simp only [fst_ofLp_endpointPair, snd_ofLp_endpointPair]
  refine ⟨fun ⟨hu, h⟩ ↦ ⟨hu, ?_⟩, fun ⟨hu, hξ⟩ ↦ ⟨hu, fun y hy ↦ ?_⟩⟩
  · subst hu
    have htest := h (endpointPair (u₀ + (ξ₀ - ξT)) (u₀ + (ξ₀ - ξT))) rfl
    rw [← endpointPair_sub, inner_endpointPair, add_sub_cancel_left, inner_neg_left,
      ← sub_eq_add_neg, ← inner_sub_left, real_inner_self_nonpos, sub_eq_zero] at htest
    exact htest
  · subst hu; subst hξ
    rw [← endpointPair_eta y, ← endpointPair_sub, inner_endpointPair, hy, inner_neg_left]
    linarith

/-- Antiperiodic boundary subdifferential ($K = d_N^2$). -/
theorem mem_subdifferential_indicator_antidiagSubspace_iff {N : ℕ} (u₀ uT ξ₀ ξT : VecN N) :
    endpointPair ξ₀ (-ξT) ∈ TauCeti.subdifferential (innerₗ (EndpointSpace N))
      (MonotoneOperator.indicatorEReal (antidiagSubspace N)) (endpointPair u₀ uT) ↔
      u₀ + uT = 0 ∧ ξ₀ + ξT = 0 := by
  rw [MonotoneOperator.subdifferential_indicatorEReal_eq_convexNormalCone,
    VariationalAnalysis.mem_convexNormalCone_iff, mem_antidiagSubspace_iff]
  simp only [fst_ofLp_endpointPair, snd_ofLp_endpointPair]
  refine ⟨fun ⟨hu, h⟩ ↦ ⟨by rw [hu, add_neg_cancel], ?_⟩,
    fun ⟨hu, hξ⟩ ↦ ⟨eq_neg_of_add_eq_zero_right hu, fun y hy ↦ ?_⟩⟩
  · subst hu
    have htest := h (endpointPair (u₀ + (ξ₀ + ξT)) (-(u₀ + (ξ₀ + ξT)))) (by simp)
    rw [← endpointPair_sub, inner_endpointPair, add_sub_cancel_left,
      show -(u₀ + (ξ₀ + ξT)) - -u₀ = -(ξ₀ + ξT) by abel, inner_neg_left, inner_neg_right,
      neg_neg, ← inner_add_left, real_inner_self_nonpos] at htest
    exact htest
  · have hu' : uT = -u₀ := eq_neg_of_add_eq_zero_right hu
    have hξ' : ξT = -ξ₀ := eq_neg_of_add_eq_zero_right hξ
    subst hu'; subst hξ'
    rw [← endpointPair_eta y, ← endpointPair_sub, inner_endpointPair, hy, neg_neg,
      show -y.ofLp.1 - -u₀ = -(y.ofLp.1 - u₀) by abel, inner_neg_right]
    linarith

/-! ### 2. Solution Notions and A Priori Strip Bound -/

/-- Classical solution of $-\left[\phi(u')\right]' = \nabla_u F(t, u)$ on $[0, T]$ with
$(\phi(u'(0)), -\phi(u'(T))) \in \partial j(u(0), u(T))$. -/
def IsProblemSolution {N : ℕ} (T a : ℝ) (ϕ : VecN N → VecN N) (F : ℝ → VecN N → ℝ)
    (j : EndpointSpace N → EReal) (u : PathSpace T N) : Prop :=
  ∃ hT : 0 < T, IsC1Path T u ∧
    (∀ t ∈ Set.Icc 0 T, ‖pathDeriv T u t‖ < a) ∧
    DifferentiableOn ℝ (ϕ ∘ pathDeriv T u) (Set.Icc 0 T) ∧
    ContinuousOn (derivWithin (ϕ ∘ pathDeriv T u) (Set.Icc 0 T)) (Set.Icc 0 T) ∧
    (∀ t ∈ Set.Icc 0 T,
      -derivWithin (ϕ ∘ pathDeriv T u) (Set.Icc 0 T) t = gradient (F t) (extIcc T u t)) ∧
    endpointPair (ϕ (pathDeriv T u 0)) (-ϕ (pathDeriv T u T)) ∈
      TauCeti.subdifferential (innerₗ (EndpointSpace N)) j (endpointTrace hT.le u)

theorem isProblemSolution_def {N : ℕ} (T a : ℝ) (ϕ : VecN N → VecN N) (F : ℝ → VecN N → ℝ)
    (j : EndpointSpace N → EReal) (u : PathSpace T N) :
    IsProblemSolution T a ϕ F j u =
      (∃ hT : 0 < T, IsC1Path T u ∧
        (∀ t ∈ Set.Icc 0 T, ‖pathDeriv T u t‖ < a) ∧
        DifferentiableOn ℝ (ϕ ∘ pathDeriv T u) (Set.Icc 0 T) ∧
        ContinuousOn (derivWithin (ϕ ∘ pathDeriv T u) (Set.Icc 0 T)) (Set.Icc 0 T) ∧
        (∀ t ∈ Set.Icc 0 T,
          -derivWithin (ϕ ∘ pathDeriv T u) (Set.Icc 0 T) t = gradient (F t) (extIcc T u t)) ∧
        endpointPair (ϕ (pathDeriv T u 0)) (-ϕ (pathDeriv T u T)) ∈
          TauCeti.subdifferential (innerₗ (EndpointSpace N)) j (endpointTrace hT.le u)) := by
  unfold IsProblemSolution; rfl

@[simp, grind =] theorem isProblemSolution_iff_of_pos {N : ℕ} {T a : ℝ} (hT : 0 < T)
    {ϕ : VecN N → VecN N} {F : ℝ → VecN N → ℝ} {j : EndpointSpace N → EReal}
    {u : PathSpace T N} :
    IsProblemSolution T a ϕ F j u ↔
      IsC1Path T u ∧
        (∀ t ∈ Set.Icc 0 T, ‖pathDeriv T u t‖ < a) ∧
        DifferentiableOn ℝ (ϕ ∘ pathDeriv T u) (Set.Icc 0 T) ∧
        ContinuousOn (derivWithin (ϕ ∘ pathDeriv T u) (Set.Icc 0 T)) (Set.Icc 0 T) ∧
        (∀ t ∈ Set.Icc 0 T,
          -derivWithin (ϕ ∘ pathDeriv T u) (Set.Icc 0 T) t = gradient (F t) (extIcc T u t)) ∧
        endpointPair (ϕ (pathDeriv T u 0)) (-ϕ (pathDeriv T u T)) ∈
          TauCeti.subdifferential (innerₗ (EndpointSpace N)) j (endpointTrace hT.le u) :=
  ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hT, h⟩⟩

/-- Forced potential $F_h(t, x) = F(t, x) + \langle h(t), x \rangle$. -/
noncomputable def forcedPotential {N : ℕ} (T : ℝ) (F : ℝ → VecN N → ℝ) (h : PathSpace T N)
    (t : ℝ) (x : VecN N) : ℝ :=
  F t x + ⟪extIcc T h t, x⟫_ℝ

theorem forcedPotential_def {N : ℕ} (T : ℝ) (F : ℝ → VecN N → ℝ) (h : PathSpace T N)
    (t : ℝ) (x : VecN N) : forcedPotential T F h t x = F t x + ⟪extIcc T h t, x⟫_ℝ := by
  unfold forcedPotential; rfl

@[simp, grind =] theorem forcedPotential_apply {N : ℕ} (T : ℝ) (F : ℝ → VecN N → ℝ)
    (h : PathSpace T N) (t : ℝ) (x : VecN N) :
    forcedPotential T F h t x = F t x + ⟪extIcc T h t, x⟫_ℝ := by
  unfold forcedPotential; rfl

private lemma hasGradientAt_inner_const {N : ℕ} (w x : VecN N) :
    HasGradientAt (fun y : VecN N ↦ ⟪w, y⟫_ℝ) w x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h : HasFDerivAt (innerSL ℝ w) (innerSL ℝ w) x := (innerSL ℝ w).hasFDerivAt
  refine h.congr_fderiv ?_
  ext y; simp [InnerProductSpace.toDual_apply_apply]

/-- Classical solution of the forced system
$-\left[\phi(u')\right]' = \nabla_u F(t, u) + h(t)$. -/
def IsForcedProblemSolution {N : ℕ} (T a : ℝ) (ϕ : VecN N → VecN N) (F : ℝ → VecN N → ℝ)
    (h : PathSpace T N) (j : EndpointSpace N → EReal) (u : PathSpace T N) : Prop :=
  ∃ hT : 0 < T, IsC1Path T u ∧
    (∀ t ∈ Set.Icc 0 T, ‖pathDeriv T u t‖ < a) ∧
    DifferentiableOn ℝ (ϕ ∘ pathDeriv T u) (Set.Icc 0 T) ∧
    ContinuousOn (derivWithin (ϕ ∘ pathDeriv T u) (Set.Icc 0 T)) (Set.Icc 0 T) ∧
    (∀ t ∈ Set.Icc 0 T, -derivWithin (ϕ ∘ pathDeriv T u) (Set.Icc 0 T) t =
      gradient (F t) (extIcc T u t) + extIcc T h t) ∧
    endpointPair (ϕ (pathDeriv T u 0)) (-ϕ (pathDeriv T u T)) ∈
      TauCeti.subdifferential (innerₗ (EndpointSpace N)) j (endpointTrace hT.le u)

theorem isForcedProblemSolution_def {N : ℕ} (T a : ℝ) (ϕ : VecN N → VecN N) (F : ℝ → VecN N → ℝ)
    (h : PathSpace T N) (j : EndpointSpace N → EReal) (u : PathSpace T N) :
    IsForcedProblemSolution T a ϕ F h j u =
      (∃ hT : 0 < T, IsC1Path T u ∧
        (∀ t ∈ Set.Icc 0 T, ‖pathDeriv T u t‖ < a) ∧
        DifferentiableOn ℝ (ϕ ∘ pathDeriv T u) (Set.Icc 0 T) ∧
        ContinuousOn (derivWithin (ϕ ∘ pathDeriv T u) (Set.Icc 0 T)) (Set.Icc 0 T) ∧
        (∀ t ∈ Set.Icc 0 T, -derivWithin (ϕ ∘ pathDeriv T u) (Set.Icc 0 T) t =
          gradient (F t) (extIcc T u t) + extIcc T h t) ∧
        endpointPair (ϕ (pathDeriv T u 0)) (-ϕ (pathDeriv T u T)) ∈
          TauCeti.subdifferential (innerₗ (EndpointSpace N)) j (endpointTrace hT.le u)) := by
  unfold IsForcedProblemSolution; rfl

/-- If $F$ satisfies $(H_F)$, then $F_h(t, x) = F(t, x) + \langle h(t), x \rangle$ satisfies
$(H_F)$ for every $h \in C([0, T]; \mathbb{R}^N)$ ($T \ge 0$). -/
theorem IsPotentialNonlinearity.forcedPotential {N : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {F : ℝ → VecN N → ℝ} (hF : IsPotentialNonlinearity T F) (h : PathSpace T N) :
    IsPotentialNonlinearity T (Papers.arxiv_2406_09090.forcedPotential T F h) := by
  have hgrad_eq : ∀ t ∈ Set.Icc 0 T, ∀ x : VecN N,
      gradient (Papers.arxiv_2406_09090.forcedPotential T F h t) x =
        gradient (F t) x + extIcc T h t := fun t ht x ↦ by
    refine HasGradientAt.gradient ?_
    have h1 := ((hF.2.1 t ht) x).hasGradientAt
    have h2 := hasGradientAt_inner_const (extIcc T h t) x
    have hsum := (hasGradientAt_iff_hasFDerivAt.mp h1).add (hasGradientAt_iff_hasFDerivAt.mp h2)
    rw [hasGradientAt_iff_hasFDerivAt, map_add]
    convert hsum using 1
    ext y; simp
  refine ⟨hF.1.add
    (((continuous_extIcc hT h).comp continuous_fst).inner continuous_snd).continuousOn,
    fun t ht ↦ (hF.2.1 t ht).add ((innerSL ℝ (extIcc T h t)).differentiable), ?_,
    fun t ht ↦ by simp [hF.2.2.2 t ht]⟩
  refine (hF.2.2.1.add ((continuous_extIcc hT h).comp continuous_fst).continuousOn).congr ?_
  rintro ⟨t, x⟩ ⟨ht, -⟩; exact hgrad_eq t ht x

/-- Equivalence between `IsForcedProblemSolution` and `IsProblemSolution` for `forcedPotential`. -/
theorem isForcedProblemSolution_iff_isProblemSolution {N : ℕ} {T a : ℝ} {ϕ : VecN N → VecN N}
    {F : ℝ → VecN N → ℝ} (hF_diff : ∀ t ∈ Set.Icc 0 T, Differentiable ℝ (F t))
    (h : PathSpace T N) (j : EndpointSpace N → EReal) (u : PathSpace T N) :
    IsForcedProblemSolution T a ϕ F h j u ↔
      IsProblemSolution T a ϕ (forcedPotential T F h) j u := by
  have hgrad_eq : ∀ t ∈ Set.Icc 0 T, ∀ x : VecN N,
      gradient (forcedPotential T F h t) x = gradient (F t) x + extIcc T h t := fun t ht x ↦ by
    refine HasGradientAt.gradient ?_
    have h1 := ((hF_diff t ht) x).hasGradientAt
    have h2 := hasGradientAt_inner_const (extIcc T h t) x
    have hsum := (hasGradientAt_iff_hasFDerivAt.mp h1).add (hasGradientAt_iff_hasFDerivAt.mp h2)
    rw [hasGradientAt_iff_hasFDerivAt, map_add]
    convert hsum using 1
    ext y; simp
  rw [isForcedProblemSolution_def, isProblemSolution_def]
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_left fun _ ↦
      forall₂_congr fun t ht ↦ by rw [hgrad_eq t ht]

/-- Solution of the auxiliary monotone boundary-value problem $[\mathcal{P}_\gamma(h)]$:
$-\left[\phi(u')\right]' + u = h(t)$ on $[0, T]$ with
$(\phi(u'(0)), -\phi(u'(T))) \in \gamma(u(0), u(T))$. -/
def IsAuxSolution {N : ℕ} (T a : ℝ) (ϕ : VecN N → VecN N) (h : PathSpace T N)
    (γ : EndpointSpace N → Set (EndpointSpace N)) (u : PathSpace T N) : Prop :=
  ∃ hT : 0 < T, IsC1Path T u ∧
    (∀ t ∈ Set.Icc 0 T, ‖pathDeriv T u t‖ < a) ∧
    DifferentiableOn ℝ (ϕ ∘ pathDeriv T u) (Set.Icc 0 T) ∧
    ContinuousOn (derivWithin (ϕ ∘ pathDeriv T u) (Set.Icc 0 T)) (Set.Icc 0 T) ∧
    (∀ t ∈ Set.Icc 0 T,
      -derivWithin (ϕ ∘ pathDeriv T u) (Set.Icc 0 T) t + extIcc T u t = extIcc T h t) ∧
    endpointPair (ϕ (pathDeriv T u 0)) (-ϕ (pathDeriv T u T)) ∈ γ (endpointTrace hT.le u)

theorem isAuxSolution_def {N : ℕ} (T a : ℝ) (ϕ : VecN N → VecN N) (h : PathSpace T N)
    (γ : EndpointSpace N → Set (EndpointSpace N)) (u : PathSpace T N) :
    IsAuxSolution T a ϕ h γ u =
      (∃ hT : 0 < T, IsC1Path T u ∧
        (∀ t ∈ Set.Icc 0 T, ‖pathDeriv T u t‖ < a) ∧
        DifferentiableOn ℝ (ϕ ∘ pathDeriv T u) (Set.Icc 0 T) ∧
        ContinuousOn (derivWithin (ϕ ∘ pathDeriv T u) (Set.Icc 0 T)) (Set.Icc 0 T) ∧
        (∀ t ∈ Set.Icc 0 T,
          -derivWithin (ϕ ∘ pathDeriv T u) (Set.Icc 0 T) t + extIcc T u t = extIcc T h t) ∧
        endpointPair (ϕ (pathDeriv T u 0)) (-ϕ (pathDeriv T u T)) ∈
          γ (endpointTrace hT.le u)) := by
  unfold IsAuxSolution; rfl

@[simp, grind =] theorem isAuxSolution_iff_of_pos {N : ℕ} {T a : ℝ} (hT : 0 < T)
    {ϕ : VecN N → VecN N} {h : PathSpace T N} {γ : EndpointSpace N → Set (EndpointSpace N)}
    {u : PathSpace T N} :
    IsAuxSolution T a ϕ h γ u ↔
      IsC1Path T u ∧
        (∀ t ∈ Set.Icc 0 T, ‖pathDeriv T u t‖ < a) ∧
        DifferentiableOn ℝ (ϕ ∘ pathDeriv T u) (Set.Icc 0 T) ∧
        ContinuousOn (derivWithin (ϕ ∘ pathDeriv T u) (Set.Icc 0 T)) (Set.Icc 0 T) ∧
        (∀ t ∈ Set.Icc 0 T,
          -derivWithin (ϕ ∘ pathDeriv T u) (Set.Icc 0 T) t + extIcc T u t = extIcc T h t) ∧
        endpointPair (ϕ (pathDeriv T u 0)) (-ϕ (pathDeriv T u T)) ∈
          γ (endpointTrace hT.le u) :=
  ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hT, h⟩⟩

/-- Solution of the auxiliary Dirichlet problem $(\mathcal{D}_{x, y})$: $u(0) = x$, $u(T) = y$. -/
def IsDirichletAuxSolution {N : ℕ} (T a : ℝ) (ϕ : VecN N → VecN N) (h : PathSpace T N)
    (x y : VecN N) (u : PathSpace T N) : Prop :=
  ∃ hT : 0 < T, IsC1Path T u ∧
    (∀ t ∈ Set.Icc 0 T, ‖pathDeriv T u t‖ < a) ∧
    DifferentiableOn ℝ (ϕ ∘ pathDeriv T u) (Set.Icc 0 T) ∧
    ContinuousOn (derivWithin (ϕ ∘ pathDeriv T u) (Set.Icc 0 T)) (Set.Icc 0 T) ∧
    (∀ t ∈ Set.Icc 0 T,
      -derivWithin (ϕ ∘ pathDeriv T u) (Set.Icc 0 T) t + extIcc T u t = extIcc T h t) ∧
    endLeft hT.le u = x ∧ endRight hT.le u = y

theorem isDirichletAuxSolution_def {N : ℕ} (T a : ℝ) (ϕ : VecN N → VecN N) (h : PathSpace T N)
    (x y : VecN N) (u : PathSpace T N) :
    IsDirichletAuxSolution T a ϕ h x y u =
      (∃ hT : 0 < T, IsC1Path T u ∧
        (∀ t ∈ Set.Icc 0 T, ‖pathDeriv T u t‖ < a) ∧
        DifferentiableOn ℝ (ϕ ∘ pathDeriv T u) (Set.Icc 0 T) ∧
        ContinuousOn (derivWithin (ϕ ∘ pathDeriv T u) (Set.Icc 0 T)) (Set.Icc 0 T) ∧
        (∀ t ∈ Set.Icc 0 T,
          -derivWithin (ϕ ∘ pathDeriv T u) (Set.Icc 0 T) t + extIcc T u t = extIcc T h t) ∧
        endLeft hT.le u = x ∧ endRight hT.le u = y) := by
  unfold IsDirichletAuxSolution; rfl

/-- Solution of the auxiliary Neumann problem $(\mathcal{N}_{x, y})$:
$\phi(u'(0)) = x$, $\phi(u'(T)) = y$. -/
def IsNeumannAuxSolution {N : ℕ} (T a : ℝ) (ϕ : VecN N → VecN N) (h : PathSpace T N)
    (x y : VecN N) (u : PathSpace T N) : Prop :=
  ∃ _hT : 0 < T, IsC1Path T u ∧
    (∀ t ∈ Set.Icc 0 T, ‖pathDeriv T u t‖ < a) ∧
    DifferentiableOn ℝ (ϕ ∘ pathDeriv T u) (Set.Icc 0 T) ∧
    ContinuousOn (derivWithin (ϕ ∘ pathDeriv T u) (Set.Icc 0 T)) (Set.Icc 0 T) ∧
    (∀ t ∈ Set.Icc 0 T,
      -derivWithin (ϕ ∘ pathDeriv T u) (Set.Icc 0 T) t + extIcc T u t = extIcc T h t) ∧
    ϕ (pathDeriv T u 0) = x ∧ ϕ (pathDeriv T u T) = y

theorem isNeumannAuxSolution_def {N : ℕ} (T a : ℝ) (ϕ : VecN N → VecN N) (h : PathSpace T N)
    (x y : VecN N) (u : PathSpace T N) :
    IsNeumannAuxSolution T a ϕ h x y u =
      (∃ _hT : 0 < T, IsC1Path T u ∧
        (∀ t ∈ Set.Icc 0 T, ‖pathDeriv T u t‖ < a) ∧
        DifferentiableOn ℝ (ϕ ∘ pathDeriv T u) (Set.Icc 0 T) ∧
        ContinuousOn (derivWithin (ϕ ∘ pathDeriv T u) (Set.Icc 0 T)) (Set.Icc 0 T) ∧
        (∀ t ∈ Set.Icc 0 T,
          -derivWithin (ϕ ∘ pathDeriv T u) (Set.Icc 0 T) t + extIcc T u t = extIcc T h t) ∧
        ϕ (pathDeriv T u 0) = x ∧ ϕ (pathDeriv T u T) = y) := by
  unfold IsNeumannAuxSolution; rfl

/-- Monotone operator $\gamma_{x, y}^{\mathcal{D}}$ with domain $\{(x, y)\}$ and value
`Set.univ`. -/
def dirichletBC {N : ℕ} (x y : VecN N) (z : EndpointSpace N) : Set (EndpointSpace N) :=
  {w | z = endpointPair x y ∧ w = w}

theorem dirichletBC_def {N : ℕ} (x y : VecN N) (z : EndpointSpace N) :
    dirichletBC x y z = {w | z = endpointPair x y ∧ w = w} := by
  unfold dirichletBC; rfl

@[simp, grind =] theorem mem_dirichletBC_iff {N : ℕ} {x y : VecN N} {z w : EndpointSpace N} :
    w ∈ dirichletBC x y z ↔ z = endpointPair x y := by
  simp [dirichletBC_def]

theorem isSetMonotone_dirichletBC {N : ℕ} (x y : VecN N) :
    MonotoneOperator.IsSetMonotone (dirichletBC x y) := by
  intro z₁ z₂ _ _ hz₁ hz₂
  rw [mem_dirichletBC_iff] at hz₁ hz₂; simp [hz₁, hz₂]

/-- Realization of $(\mathcal{D}_{x, y})$ as $[\mathcal{P}_\gamma(h)]$ with
$\gamma = \gamma_{x, y}^{\mathcal{D}}$. -/
theorem isDirichletAuxSolution_iff_isAuxSolution {N : ℕ} (T a : ℝ) (ϕ : VecN N → VecN N)
    (h : PathSpace T N) (x y : VecN N) (u : PathSpace T N) :
    IsDirichletAuxSolution T a ϕ h x y u ↔ IsAuxSolution T a ϕ h (dirichletBC x y) u := by
  rw [isDirichletAuxSolution_def, isAuxSolution_def]
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ by
      simp [endpointTrace_def]

/-- Monotone operator $\gamma_{x, y}^{\mathcal{N}}$ sending every $(\xi, \eta)$ to
$\{(x, -y)\}$. -/
def neumannBC {N : ℕ} (x y : VecN N) (_ : EndpointSpace N) : Set (EndpointSpace N) :=
  {endpointPair x (-y)}

theorem neumannBC_def {N : ℕ} (x y : VecN N) (z : EndpointSpace N) :
    neumannBC x y z = {endpointPair x (-y)} := by
  unfold neumannBC; rfl

@[simp, grind =] theorem mem_neumannBC_iff {N : ℕ} {x y : VecN N} {z w : EndpointSpace N} :
    w ∈ neumannBC x y z ↔ w = endpointPair x (-y) := Iff.rfl

theorem isSetMonotone_neumannBC {N : ℕ} (x y : VecN N) :
    MonotoneOperator.IsSetMonotone (neumannBC x y) := by
  intro _ _ u v hu hv
  rw [mem_neumannBC_iff] at hu hv; simp [hu, hv]

/-- Realization of $(\mathcal{N}_{x, y})$ as $[\mathcal{P}_\gamma(h)]$ with
$\gamma = \gamma_{x, y}^{\mathcal{N}}$. -/
theorem isNeumannAuxSolution_iff_isAuxSolution {N : ℕ} (T a : ℝ) (ϕ : VecN N → VecN N)
    (h : PathSpace T N) (x y : VecN N) (u : PathSpace T N) :
    IsNeumannAuxSolution T a ϕ h x y u ↔ IsAuxSolution T a ϕ h (neumannBC x y) u := by
  rw [isNeumannAuxSolution_def, isAuxSolution_def]
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ by simp

/-- Strict endpoint displacement estimate $\|u(T) - u(0)\| < T a$ for any $C^1$ path $u$ on
$[0, T]$ ($T > 0$) satisfying $\|u'(t)\| < a$ for all $t \in [0, T]$. -/
theorem norm_endRight_sub_endLeft_lt {N : ℕ} {T a : ℝ} (hT : 0 < T) {u : PathSpace T N}
    (hu : IsC1Path T u) (hderiv : ∀ t ∈ Set.Icc 0 T, ‖pathDeriv T u t‖ < a) :
    ‖endRight hT.le u - endLeft hT.le u‖ < T * a := by
  obtain ⟨t₀, ht₀_mem, ht₀_max⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hT.le)
    hu.2.norm
  have hint_le : (∫ t in (0 : ℝ)..T, ‖pathDeriv T u t‖) ≤ T * ‖pathDeriv T u t₀‖ := by
    simpa [smul_eq_mul] using intervalIntegral.integral_mono_on hT.le
      (hu.2.norm.intervalIntegrable_of_Icc hT.le) (intervalIntegrable_const (μ := volume)) ht₀_max
  calc ‖endRight hT.le u - endLeft hT.le u‖
      ≤ ∫ t in (0 : ℝ)..T, ‖pathDeriv T u t‖ := norm_endRight_sub_endLeft_le_integral hT.le hu
    _ ≤ T * ‖pathDeriv T u t₀‖ := hint_le
    _ < T * a := mul_lt_mul_of_pos_left (hderiv t₀ ht₀_mem) hT

/-- Every $C^1$ path $u$ on $[0, T]$ ($T > 0$) with $\|u'(t)\| < a$ has endpoint trace in the open
strip $D_{T a}$, i.e., $(u(0), u(T)) \in D_{T a}$. -/
theorem endpointTrace_mem_openStrip {N : ℕ} {T a : ℝ} (hT : 0 < T) {u : PathSpace T N}
    (hu : IsC1Path T u) (hderiv : ∀ t ∈ Set.Icc 0 T, ‖pathDeriv T u t‖ < a) :
    endpointTrace hT.le u ∈ openStrip N (T * a) := by
  rw [mem_openStrip_iff, fst_ofLp_endpointTrace, snd_ofLp_endpointTrace, norm_sub_rev]
  exact norm_endRight_sub_endLeft_lt hT hu hderiv

/-- Relation (1.4) (`\label{stripsol}`, `main.tex` line 125): every solution $u$ of problem
(1.1)–(1.2) on $[0, T]$ ($T > 0$) satisfies $(u(0), u(T)) \in D_{T a} \cap D(\partial j)$. -/
theorem IsProblemSolution.endpointTrace_mem_openStrip_inter_effectiveDomain {N : ℕ} {T a : ℝ}
    (hT : 0 < T) {ϕ : VecN N → VecN N} {F : ℝ → VecN N → ℝ} {j : EndpointSpace N → EReal}
    {u : PathSpace T N} (hu : IsProblemSolution T a ϕ F j u) :
    endpointTrace hT.le u ∈ openStrip N (T * a) ∩
      MonotoneOperator.effectiveDomain
        (TauCeti.subdifferential (innerₗ (EndpointSpace N)) j) := by
  obtain ⟨hc1, hderiv, _, _, _, hbc⟩ := (isProblemSolution_iff_of_pos hT).mp hu
  exact ⟨endpointTrace_mem_openStrip hT hc1 hderiv,
    MonotoneOperator.mem_effectiveDomain_iff.mpr ⟨_, hbc⟩⟩

end Papers.arxiv_2406_09090
