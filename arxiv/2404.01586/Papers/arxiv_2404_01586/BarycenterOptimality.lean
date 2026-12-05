module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Arjun Vijaywargiya, Guosheng Fu,
Stanley Osher, and Wuchen Li, "Efficient Computation of Mean field Control based
Barycenters from Reaction-Diffusion Systems", arXiv:2404.01586 (v1),
https://arxiv.org/abs/2404.01586v1. Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2404_01586.BarycenterCriticalNecessity

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Convex Saddle-Point Optimality and 3D Onsager–Boltzmann Instantiation

Formalizes convex saddle-point sufficiency and global primal action optimality for positive `C¹`
solutions of the Onsager–Boltzmann mean-field control (MFC) barycenter system, together with the
concrete non-vacuity instantiation on the 3D unit cube `[0, 1]^3` (`arXiv:2404.01586v1`, Section
2.4). All declarations depend only on standard Lean axioms.

## Main declarations

* `isSaddlePointOn_of_isMFCBarycenterSolutionBox`: any `C¹` positive solution of
  `IsMFCBarycenterSolutionBox` for the Onsager–Boltzmann action (`0 < α`, `0 ≤ β_i`) is a global
  saddle point of `mfcLagrangianBox`.
* `isMinOn_mfcActionBox_of_isMFCBarycenterSolutionBox`: any `C¹` positive solution of
  `IsMFCBarycenterSolutionBox` globally minimizes `mfcActionBox` over all `C¹` positive-density
  admissible `IsMFCBarycenterCurveBox` trajectories.
* `unitCube3D_onsagerBoltzmann_stationary_solution`: non-vacuity 3D unit-cube instantiation
  simultaneously establishing PDE solution, variational criticality, saddle-point optimality, and
  global action minimization.

## Source correspondence

* `arXiv:2404.01586v1`, Section 2.4 (`\label{uncon}`–`\label{prop21}`, convex saddle-point
  optimality): `isSaddlePointOn_of_isMFCBarycenterSolutionBox`,
  `isMinOn_mfcActionBox_of_isMFCBarycenterSolutionBox`,
  `unitCube3D_onsagerBoltzmann_stationary_solution`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2404_01586

open MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

private theorem cont_uncurry_dt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ℝ → F → ℝ} (hg : ContDiff ℝ 1 (Function.uncurry g)) :
    Continuous (Function.uncurry fun t x ↦ deriv (fun s ↦ g s x) t) := by
  have heq : (Function.uncurry fun t x ↦ deriv (fun s ↦ g s x) t) =
      fun p : ℝ × F ↦ fderiv ℝ (Function.uncurry g) p (1, 0) := by
    ext ⟨t, x⟩
    exact (((hg.differentiable one_ne_zero (t, x)).hasFDerivAt).comp_hasDerivAt t
      (HasDerivAt.prodMk (hasDerivAt_id t) (hasDerivAt_const t x))).deriv
  exact heq ▸ (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const

private lemma onsagerDriftMobility_contDiffOn :
    ContDiffOn ℝ 1 onsagerDriftMobility (Set.Ioi 0) := by
  rw [show onsagerDriftMobility = id from funext onsagerDriftMobility_apply]
  exact contDiff_id.contDiffOn

private lemma onsagerReactionMobility_contDiffOn (α : ℝ) :
    ContDiffOn ℝ 1 (Function.uncurry (onsagerReactionMobility α)) (Set.Ioi 0 ×ˢ Set.Ioi 0) := by
  have heq : Function.uncurry (onsagerReactionMobility α) =
      fun p : ℝ × ℝ ↦ α * Real.logMean p.1 p.2 := by
    ext ⟨r₁, r₂⟩
    exact onsagerReactionMobility_apply α r₁ r₂
  rw [heq]
  exact contDiffOn_const.mul (Real.contDiffOn_logMean.of_le (by norm_num))

private lemma boltzmannPotentialDensity_contDiffOn (β : ℝ) :
    ContDiffOn ℝ 1 (boltzmannPotentialDensity β) (Set.Ioi 0) := by
  have heq : boltzmannPotentialDensity β = fun y ↦ -β * (y * Real.log y) := by
    ext y; exact boltzmannPotentialDensity_apply β y
  rw [heq]
  intro r hr
  have hcd_log : ContDiffAt ℝ 1 Real.log r :=
    Real.contDiffAt_log.mpr (Set.mem_Ioi.mp hr).ne'
  exact (contDiffAt_const.neg.mul (contDiffAt_id.mul hcd_log)).contDiffWithinAt

/-- **Convex Saddle-Point Sufficiency**: for the Onsager–Boltzmann action (`0 < α`, `0 ≤ β_i`),
any `C¹` positive solution `(ρ, m, s, ϱ, φ)` of `IsMFCBarycenterSolutionBox` is a global saddle
point of `mfcLagrangianBox` on the cone of continuous positive-density primal tuples and `C¹`
Lagrange multipliers. -/
theorem isSaddlePointOn_of_isMFCBarycenterSolutionBox {d N : ℕ} {T : ℝ} {a b : Fin d → ℝ}
    (hT : 0 ≤ T) (hab : ∀ j, a j ≤ b j) {α : ℝ} (hα : 0 < α) {β : Fin N → ℝ}
    (hβ : ∀ i, 0 ≤ β i) {ρ₀ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ₀ : ∀ i, ContinuousOn (ρ₀ i) (boxDomain a b))
    {ρ m s ϱ φ}
    (hρ : ∀ i, ContDiff ℝ 1 (Function.uncurry (ρ i)))
    (hm : ∀ i, ContDiff ℝ 1 (Function.uncurry (m i)))
    (hs : ∀ i, Continuous (Function.uncurry (s i)))
    (hϱ : ContinuousOn ϱ (boxDomain a b)) (hφ : ∀ i, ContDiff ℝ 1 (Function.uncurry (φ i)))
    (hρ_pos : ∀ i, ∀ t ∈ Set.Icc 0 T, ∀ x ∈ boxDomain a b, 0 < ρ i t x)
    (hsol : IsMFCBarycenterSolutionBox T a b (fun _ ↦ onsagerDriftMobility)
      (fun _ ↦ onsagerReactionMobility α) (fun i ↦ boltzmannPotentialDensity (β i))
      ρ₀ ρ m s ϱ φ) :
    IsSaddlePointOn
      {q : (Fin N → ℝ → EuclideanSpace ℝ (Fin d) → ℝ) ×
          (Fin N → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) ×
          (Fin N → ℝ → EuclideanSpace ℝ (Fin d) → ℝ) × (EuclideanSpace ℝ (Fin d) → ℝ) |
        (∀ i, Continuous (Function.uncurry (q.1 i))) ∧
        (∀ i, Continuous (Function.uncurry (q.2.1 i))) ∧
        (∀ i, Continuous (Function.uncurry (q.2.2.1 i))) ∧
        ContinuousOn q.2.2.2 (boxDomain a b) ∧
        (∀ i, ∀ t ∈ Set.Icc 0 T, ∀ x ∈ boxDomain a b, 0 < q.1 i t x)}
      {ψ : Fin N → ℝ → EuclideanSpace ℝ (Fin d) → ℝ | ∀ i, ContDiff ℝ 1 (Function.uncurry (ψ i))}
      (fun q ψ ↦ mfcLagrangianBox (d := d) (N := N) T a b (fun _ ↦ onsagerDriftMobility)
        (fun _ ↦ onsagerReactionMobility α) (fun i ↦ boltzmannPotentialDensity (β i)) ρ₀
        q.1 q.2.1 q.2.2.1 q.2.2.2 ψ)
      (ρ, m, s, ϱ) φ := by
  let V₁ : Fin N → ℝ → ℝ := fun _ ↦ onsagerDriftMobility
  let V₂ : Fin N → ℝ → ℝ → ℝ := fun _ ↦ onsagerReactionMobility α
  let F : Fin N → ℝ → ℝ := fun i ↦ boltzmannPotentialDensity (β i)
  have hV₁ : ∀ i, ContDiffOn ℝ 1 (V₁ i) (Set.Ioi 0) := fun _ ↦ onsagerDriftMobility_contDiffOn
  have hV₂ : ∀ i, ContDiffOn ℝ 1 (Function.uncurry (V₂ i)) (Set.Ioi 0 ×ˢ Set.Ioi 0) :=
    fun _ ↦ onsagerReactionMobility_contDiffOn α
  have hF : ∀ i, ContDiffOn ℝ 1 (F i) (Set.Ioi 0) :=
    fun i ↦ boltzmannPotentialDensity_contDiffOn (β i)
  have hV₁p : ∀ i, ∀ r > 0, 0 < V₁ i r := fun _ _ hr ↦ by simpa [V₁] using hr
  have hV₂p : ∀ i, ∀ r₁ > 0, ∀ r₂ > 0, 0 < V₂ i r₁ r₂ :=
    fun _ _ hr₁ _ hr₂ ↦ onsagerReactionMobility_pos hα hr₁ hr₂
  have hL_const (ψ : Fin N → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
      (hψ : ∀ i, ContDiff ℝ 1 (Function.uncurry (ψ i))) :
      mfcLagrangianBox T a b V₁ V₂ F ρ₀ ρ m s ϱ ψ = mfcActionBox T a b V₁ V₂ F ρ m s := by
    rcases isMFCBarycenterSolutionBox_iff.mp hsol with ⟨hconst, hpde_hjb, hterm, hbc⟩
    rw [← mfcPrimalMultiplierBox_eq_mfcLagrangianBox hT hab V₁ V₂ F ρ₀ ρ m s ϱ ψ
      hρ hm hs hϱ hψ hbc fun i x hx ↦ (hterm x hx).1 i, mfcPrimalMultiplierBox_def]
    have hzero : (∑ i : Fin N, spacetimeBoxIntegral T a b fun t x ↦
        (deriv (fun τ ↦ ρ i τ x) t + euclidDiv (m i t) x +
          s (cycPrev i) t x - s i t x) * ψ i t x) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [spacetimeBoxIntegral_def]
      refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
      rw [← restrict_openBoxDomain_eq_restrict_boxDomain]
      refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
      have hx_box := openBoxDomain_subset_boxDomain a b hx
      have hm_eq (y : EuclideanSpace ℝ (Fin d)) (hy : y ∈ boxDomain a b) :
          m i t y = V₁ i (ρ i t y) • euclidGrad (φ i t) y := by
        have hv : ρ i t y ≠ 0 := (hρ_pos i t ht y hy).ne'
        simpa [V₁, smul_smul, mul_inv_cancel₀ hv] using
          congrArg (fun v ↦ V₁ i (ρ i t y) • v) (hconst i t ht y hy).1
      have hdiv_eq : euclidDiv (m i t) x =
          euclidDiv (fun y ↦ V₁ i (ρ i t y) • euclidGrad (φ i t) y) x := by
        have hev : (m i t) =ᶠ[𝓝 x] fun y ↦ V₁ i (ρ i t y) • euclidGrad (φ i t) y :=
          Filter.eventually_of_mem ((isOpen_openBoxDomain a b).mem_nhds hx) fun y hy ↦
            hm_eq y (openBoxDomain_subset_boxDomain a b hy)
        rw [euclidDiv_def, euclidDiv_def]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        exact congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦
            L (EuclideanSpace.single j 1))
          (Filter.EventuallyEq.fderiv_eq (hev.mono fun y hy ↦ by simp [hy]))
      have hs1 := (div_eq_iff (hV₂p i _ (hρ_pos i t ht x hx_box) _
        (hρ_pos (cycNext i) t ht x hx_box)).ne').mp (hconst i t ht x hx_box).2
      have hs2_raw := (hconst (cycPrev i) t ht x hx_box).2
      rw [cycNext_cycPrev] at hs2_raw
      have hs2 := (div_eq_iff (hV₂p (cycPrev i) _ (hρ_pos (cycPrev i) t ht x hx_box) _
        (hρ_pos i t ht x hx_box)).ne').mp hs2_raw
      have hpde := (hpde_hjb i t ht x hx_box).1
      dsimp only [V₁, V₂] at hdiv_eq hs1 hs2 ⊢
      rw [hdiv_eq, hs1, hs2]
      have hfac : deriv (fun τ ↦ ρ i τ x) t +
          euclidDiv (fun y ↦ onsagerDriftMobility (ρ i t y) • euclidGrad (φ i t) y) x +
          cycDiff (fun j ↦ φ j t x) (cycPrev i) *
            onsagerReactionMobility α (ρ (cycPrev i) t x) (ρ i t x) -
          cycDiff (fun j ↦ φ j t x) i *
            onsagerReactionMobility α (ρ i t x) (ρ (cycNext i) t x) = 0 := by linarith
      rw [hfac, zero_mul]
    rw [hzero, add_zero]
  intro q hq ψ hψ
  rcases hq with ⟨hρ', hm', hs', hϱ', hρ'_pos⟩
  have hdual : mfcLagrangianBox T a b V₁ V₂ F ρ₀ ρ m s ϱ ψ =
      mfcLagrangianBox T a b V₁ V₂ F ρ₀ ρ m s ϱ φ := by
    rw [hL_const ψ hψ, hL_const φ hφ]
  change mfcLagrangianBox T a b V₁ V₂ F ρ₀ ρ m s ϱ ψ ≤
    mfcLagrangianBox T a b V₁ V₂ F ρ₀ q.1 q.2.1 q.2.2.1 q.2.2.2 φ
  rw [hdual]
  let δρ := q.1 - ρ; let δm := q.2.1 - m; let δs := q.2.2.1 - s; let δϱ := q.2.2.2 - ϱ
  let Φ (ε : ℝ) : ℝ := mfcLagrangianBox T a b V₁ V₂ F ρ₀
    (ρ + ε • δρ) (m + ε • δm) (s + ε • δs) (ϱ + ε • δϱ) φ
  have hΦ0 : Φ 0 = mfcLagrangianBox T a b V₁ V₂ F ρ₀ ρ m s ϱ φ := by simp [Φ]
  have hΦ1 : Φ 1 = mfcLagrangianBox T a b V₁ V₂ F ρ₀ q.1 q.2.1 q.2.2.1 q.2.2.2 φ := by
    simp [Φ, δρ, δm, δs, δϱ]
  have hΦ_deriv : HasDerivAt Φ 0 0 :=
    deriv_mfcLagrangianBox_eq_zero_of_solution hT hab hV₁ hV₂ hF hρ₀ hρ hm hs hϱ hφ hρ_pos
      hV₁p hV₂p hsol (δρ := δρ) (δm := δm) (δs := δs) (δϱ := δϱ) (δφ := 0)
      (fun i ↦ (hρ' i).sub (hρ i).continuous) (fun i ↦ (hm' i).sub (hm i).continuous)
      (fun i ↦ (hs' i).sub (hs i)) (hϱ'.sub hϱ) (fun _ ↦ contDiff_const)
      |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ε ↦ by simp [Φ])
  have hΦ_conv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) Φ := by
    refine ⟨convex_Icc 0 1, fun ε₁ hε₁ ε₂ hε₂ w₁ w₂ hw₁ hw₂ hw ↦ ?_⟩
    have hmem_dom (ε : ℝ) (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
        (ρ + ε • δρ, m + ε • δm, s + ε • δs) ∈
          {u : (Fin N → ℝ → EuclideanSpace ℝ (Fin d) → ℝ) ×
              (Fin N → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) ×
              (Fin N → ℝ → EuclideanSpace ℝ (Fin d) → ℝ) |
            (∀ i, Continuous (Function.uncurry (u.1 i))) ∧
            (∀ i, Continuous (Function.uncurry (u.2.1 i))) ∧
            (∀ i, Continuous (Function.uncurry (u.2.2 i))) ∧
            (∀ i, ∀ t ∈ Set.Icc 0 T, ∀ x ∈ boxDomain a b, 0 < u.1 i t x)} := by
      refine ⟨fun i ↦ (hρ i).continuous.add (((hρ' i).sub (hρ i).continuous).const_smul ε),
        fun i ↦ (hm i).continuous.add (((hm' i).sub (hm i).continuous).const_smul ε),
        fun i ↦ (hs i).add (((hs' i).sub (hs i)).const_smul ε), fun i t ht x hx ↦ ?_⟩
      dsimp only
      have hlin : (ρ + ε • δρ) i t x = (1 - ε) * ρ i t x + ε * q.1 i t x := by
        simp [δρ]; ring
      rw [hlin]
      rcases hε.1.eq_or_lt with h0 | hpos
      · rw [← h0]; simpa using hρ_pos i t ht x hx
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hε.2)
          (hρ_pos i t ht x hx).le) (mul_pos hpos (hρ'_pos i t ht x hx))
    have hact := (convexOn_onsagerBoltzmannActionBox T a b hα hβ).2
      (hmem_dom ε₁ hε₁) (hmem_dom ε₂ hε₂) hw₁ hw₂ hw
    have hu_eq : w₁ • (ρ + ε₁ • δρ, m + ε₁ • δm, s + ε₁ • δs) +
        w₂ • (ρ + ε₂ • δρ, m + ε₂ • δm, s + ε₂ • δs) =
        (ρ + (w₁ * ε₁ + w₂ * ε₂) • δρ, m + (w₁ * ε₁ + w₂ * ε₂) • δm,
          s + (w₁ * ε₁ + w₂ * ε₂) • δs) := by
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · funext i t x
        simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linear_combination (ρ i t x) * hw
      · funext i t x
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
          Pi.add_apply, Pi.smul_apply, smul_add, smul_smul]
        rw [add_add_add_comm, ← add_smul, ← add_smul, hw, one_smul]
      · funext i t x
        simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linear_combination (s i t x) * hw
    rw [hu_eq] at hact
    have haff (ε : ℝ) :
        -(∑ i : Fin N, spacetimeBoxIntegral T a b fun t x ↦
            (ρ + ε • δρ) i t x * (mfcDualOp φ i t x).1 +
              ⟪(m + ε • δm) i t x, (mfcDualOp φ i t x).2.1⟫_ℝ +
              (s + ε • δs) i t x * (mfcDualOp φ i t x).2.2) +
          sliceBoxPairing a b (ϱ + ε • δϱ) (fun x ↦ ∑ i : Fin N, φ i T x) -
          ∑ i : Fin N, sliceBoxPairing a b (ρ₀ i) (φ i 0) =
        (-(∑ i : Fin N, spacetimeBoxIntegral T a b fun t x ↦
            ρ i t x * (mfcDualOp φ i t x).1 + ⟪m i t x, (mfcDualOp φ i t x).2.1⟫_ℝ +
              s i t x * (mfcDualOp φ i t x).2.2) +
          sliceBoxPairing a b ϱ (fun x ↦ ∑ i : Fin N, φ i T x) -
          ∑ i : Fin N, sliceBoxPairing a b (ρ₀ i) (φ i 0)) +
        ε * (-(∑ i : Fin N, spacetimeBoxIntegral T a b fun t x ↦
            δρ i t x * (mfcDualOp φ i t x).1 + ⟪δm i t x, (mfcDualOp φ i t x).2.1⟫_ℝ +
              δs i t x * (mfcDualOp φ i t x).2.2) +
          sliceBoxPairing a b δϱ (fun x ↦ ∑ i : Fin N, φ i T x)) := by
      have hcd_fn (i : Fin N) : Continuous (Function.uncurry fun t x ↦
          cycDiff (fun j ↦ φ j t x) i) :=
        (show (Function.uncurry fun t x ↦ cycDiff (fun j ↦ φ j t x) i) =
          fun p ↦ φ i p.1 p.2 - φ (cycNext i) p.1 p.2 from by ext ⟨t, x⟩; simp) ▸
            (hφ i).continuous.sub (hφ (cycNext i)).continuous
      have hpair_ε (i : Fin N) :
          spacetimeBoxIntegral T a b (fun t x ↦
            (ρ + ε • δρ) i t x * (mfcDualOp φ i t x).1 +
              ⟪(m + ε • δm) i t x, (mfcDualOp φ i t x).2.1⟫_ℝ +
              (s + ε • δs) i t x * (mfcDualOp φ i t x).2.2) =
          spacetimeBoxIntegral T a b (fun t x ↦
            ρ i t x * (mfcDualOp φ i t x).1 + ⟪m i t x, (mfcDualOp φ i t x).2.1⟫_ℝ +
              s i t x * (mfcDualOp φ i t x).2.2) +
          ε * spacetimeBoxIntegral T a b (fun t x ↦
            δρ i t x * (mfcDualOp φ i t x).1 + ⟪δm i t x, (mfcDualOp φ i t x).2.1⟫_ℝ +
              δs i t x * (mfcDualOp φ i t x).2.2) := by
        simp_rw [mfcDualOp_apply]
        have hcA : Continuous (Function.uncurry fun t x ↦
            ρ i t x * deriv (fun τ ↦ φ i τ x) t + ⟪m i t x, euclidGrad (φ i t) x⟫_ℝ +
              s i t x * cycDiff (fun j ↦ φ j t x) i) :=
          (((hρ i).continuous.mul (cont_uncurry_dt (hφ i))).add
            (Continuous.inner (𝕜 := ℝ) (hm i).continuous (cont_uncurry_grad (hφ i)))).add
            ((hs i).mul (hcd_fn i))
        have hcB : Continuous (Function.uncurry fun t x ↦
            δρ i t x * deriv (fun τ ↦ φ i τ x) t + ⟪δm i t x, euclidGrad (φ i t) x⟫_ℝ +
              δs i t x * cycDiff (fun j ↦ φ j t x) i) :=
          ((((hρ' i).sub (hρ i).continuous).mul (cont_uncurry_dt (hφ i))).add
            (Continuous.inner (𝕜 := ℝ) ((hm' i).sub (hm i).continuous)
              (cont_uncurry_grad (hφ i)))).add (((hs' i).sub (hs i)).mul (hcd_fn i))
        have hpt : (fun t x ↦ (ρ + ε • δρ) i t x * deriv (fun τ ↦ φ i τ x) t +
            ⟪(m + ε • δm) i t x, euclidGrad (φ i t) x⟫_ℝ +
            (s + ε • δs) i t x * cycDiff (fun j ↦ φ j t x) i) =
            fun t x ↦ (ρ i t x * deriv (fun τ ↦ φ i τ x) t + ⟪m i t x, euclidGrad (φ i t) x⟫_ℝ +
              s i t x * cycDiff (fun j ↦ φ j t x) i) +
              ε * (δρ i t x * deriv (fun τ ↦ φ i τ x) t + ⟪δm i t x, euclidGrad (φ i t) x⟫_ℝ +
                δs i t x * cycDiff (fun j ↦ φ j t x) i) := by
          ext t x
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, inner_add_left,
            real_inner_smul_left]
          ring
        rw [hpt, spacetimeBoxIntegral_add (intOn_stBox (T := T) (a := a) (b := b) hcA.continuousOn)
          (intOn_stBox (T := T) (a := a) (b := b)
            (f := Function.uncurry fun t x ↦ ε * (δρ i t x * deriv (fun τ ↦ φ i τ x) t +
              ⟪δm i t x, euclidGrad (φ i t) x⟫_ℝ + δs i t x * cycDiff (fun j ↦ φ j t x) i))
            (continuous_const.mul hcB).continuousOn),
          spacetimeBoxIntegral_const_mul]
      have hφT : ContinuousOn (fun x ↦ ∑ i : Fin N, φ i T x) (boxDomain a b) :=
        continuousOn_finsetSum Finset.univ fun i _ ↦
          ((hφ i).continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
      have hsl : sliceBoxPairing a b (ϱ + ε • δϱ) (fun x ↦ ∑ i : Fin N, φ i T x) =
          sliceBoxPairing a b ϱ (fun x ↦ ∑ i : Fin N, φ i T x) +
            ε * sliceBoxPairing a b δϱ (fun x ↦ ∑ i : Fin N, φ i T x) := by
        change sliceBoxPairing a b (fun x ↦ ϱ x + ε * δϱ x) (fun x ↦ ∑ i : Fin N, φ i T x) = _
        have hi₁ : IntegrableOn (fun x ↦ ϱ x * ∑ i : Fin N, φ i T x) (boxDomain a b) :=
          (hϱ.mul hφT).integrableOn_compact (isCompact_boxDomain a b)
        have hi₂ : IntegrableOn (fun x ↦ ε * δϱ x * ∑ i : Fin N, φ i T x) (boxDomain a b) :=
          ((continuousOn_const.mul (hϱ'.sub hϱ)).mul hφT).integrableOn_compact
            (isCompact_boxDomain a b)
        rw [sliceBoxPairing_add_left hi₁ hi₂, sliceBoxPairing_const_mul_left]
      simp_rw [hpair_ε, hsl, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
    simp only [Φ, mfcLagrangianBox_def, smul_eq_mul] at hact ⊢
    dsimp only [V₁, V₂, F] at hact ⊢
    have hassoc (M S P R : ℝ) : ((M - S) + P) - R = M + ((-S + P) - R) := by ring
    rw [hassoc, hassoc, hassoc, haff (w₁ * ε₁ + w₂ * ε₂), haff ε₁, haff ε₂]
    let A₀ := -(∑ i : Fin N, spacetimeBoxIntegral T a b fun t x ↦
      ρ i t x * (mfcDualOp φ i t x).1 + ⟪m i t x, (mfcDualOp φ i t x).2.1⟫_ℝ +
        s i t x * (mfcDualOp φ i t x).2.2) +
      sliceBoxPairing a b ϱ (fun x ↦ ∑ i : Fin N, φ i T x) -
      ∑ i : Fin N, sliceBoxPairing a b (ρ₀ i) (φ i 0)
    let B₀ := -(∑ i : Fin N, spacetimeBoxIntegral T a b fun t x ↦
      δρ i t x * (mfcDualOp φ i t x).1 + ⟪δm i t x, (mfcDualOp φ i t x).2.1⟫_ℝ +
        δs i t x * (mfcDualOp φ i t x).2.2) +
      sliceBoxPairing a b δϱ (fun x ↦ ∑ i : Fin N, φ i T x)
    have hlin : w₁ * (A₀ + ε₁ * B₀) + w₂ * (A₀ + ε₂ * B₀) =
        A₀ + (w₁ * ε₁ + w₂ * ε₂) * B₀ := by
      calc w₁ * (A₀ + ε₁ * B₀) + w₂ * (A₀ + ε₂ * B₀)
          = (w₁ + w₂) * A₀ + (w₁ * ε₁ + w₂ * ε₂) * B₀ := by ring
        _ = A₀ + (w₁ * ε₁ + w₂ * ε₂) * B₀ := by rw [hw, one_mul]
    change _ ≤ _ at hact
    change _ + (A₀ + (w₁ * ε₁ + w₂ * ε₂) * B₀) ≤
      w₁ * (_ + (A₀ + ε₁ * B₀)) + w₂ * (_ + (A₀ + ε₂ * B₀))
    linarith [hact, hlin]
  have hslope_le : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, slope Φ 0 ε ≤ Φ 1 - Φ 0 := by
    intro ε hε
    have hconv := hΦ_conv.2 (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
      (sub_nonneg.mpr hε.2.le) hε.1.le (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, mul_one] at hconv
    rw [slope_def_field, sub_zero, div_le_iff₀ hε.1]
    linarith
  have htend : Filter.Tendsto (slope Φ 0) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    (hasDerivAt_iff_tendsto_slope.mp hΦ_deriv).mono_left
      (nhdsWithin_mono 0 fun _ hx ↦ (Set.mem_Ioi.mp hx).ne')
  have hev_le : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), slope Φ 0 ε ≤ Φ 1 - Φ 0 :=
    Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun ε hε ↦ hslope_le ε hε
  have h0_le : (0 : ℝ) ≤ Φ 1 - Φ 0 := le_of_tendsto htend hev_le
  rw [← hΦ0, ← hΦ1]; linarith

/-- **Primal Global Optimality of Barycenter Solutions**: for the Onsager–Boltzmann action (`0 < α`,
`0 ≤ β_i`), any `C¹` positive solution `(ρ, m, s, ϱ, φ)` of `IsMFCBarycenterSolutionBox` globally
minimizes `mfcActionBox` over all `C¹` positive-density admissible `IsMFCBarycenterCurveBox`
trajectories. -/
theorem isMinOn_mfcActionBox_of_isMFCBarycenterSolutionBox {d N : ℕ} {T : ℝ} {a b : Fin d → ℝ}
    (hT : 0 ≤ T) (hab : ∀ j, a j ≤ b j) {α : ℝ} (hα : 0 < α) {β : Fin N → ℝ}
    (hβ : ∀ i, 0 ≤ β i) {ρ₀ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ₀ : ∀ i, ContinuousOn (ρ₀ i) (boxDomain a b))
    {ρ m s ϱ φ}
    (hρ : ∀ i, ContDiff ℝ 1 (Function.uncurry (ρ i)))
    (hm : ∀ i, ContDiff ℝ 1 (Function.uncurry (m i)))
    (hs : ∀ i, Continuous (Function.uncurry (s i)))
    (hϱ : ContinuousOn ϱ (boxDomain a b)) (hφ : ∀ i, ContDiff ℝ 1 (Function.uncurry (φ i)))
    (hρ_pos : ∀ i, ∀ t ∈ Set.Icc 0 T, ∀ x ∈ boxDomain a b, 0 < ρ i t x)
    (hsol : IsMFCBarycenterSolutionBox T a b (fun _ ↦ onsagerDriftMobility)
      (fun _ ↦ onsagerReactionMobility α) (fun i ↦ boltzmannPotentialDensity (β i))
      ρ₀ ρ m s ϱ φ) :
    IsMinOn (fun q : (Fin N → ℝ → EuclideanSpace ℝ (Fin d) → ℝ) ×
        (Fin N → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) ×
        (Fin N → ℝ → EuclideanSpace ℝ (Fin d) → ℝ) × (EuclideanSpace ℝ (Fin d) → ℝ) ↦
        mfcActionBox T a b (fun _ ↦ onsagerDriftMobility) (fun _ ↦ onsagerReactionMobility α)
          (fun i ↦ boltzmannPotentialDensity (β i)) q.1 q.2.1 q.2.2.1)
      {q | IsMFCBarycenterCurveBox T a b ρ₀ q.1 q.2.1 q.2.2.1 q.2.2.2 ∧
        ∀ i, ∀ t ∈ Set.Icc 0 T, ∀ x ∈ boxDomain a b, 0 < q.1 i t x}
      (ρ, m, s, ϱ) := by
  let V₁ : Fin N → ℝ → ℝ := fun _ ↦ onsagerDriftMobility
  let V₂ : Fin N → ℝ → ℝ → ℝ := fun _ ↦ onsagerReactionMobility α
  let F : Fin N → ℝ → ℝ := fun i ↦ boltzmannPotentialDensity (β i)
  have hsad := isSaddlePointOn_of_isMFCBarycenterSolutionBox hT hab hα hβ hρ₀ hρ hm hs hϱ hφ
    hρ_pos hsol
  intro q ⟨hcurve, hq_pos⟩
  rcases isMFCBarycenterCurveBox_iff.mp hcurve with ⟨hρ', hm', hs', hϱ', _, hbc', hpde', hend'⟩
  have hϱ'_c : ContinuousOn q.2.2.2 (boxDomain a b) := (mem_densityCone_iff.mp hϱ').1
  have hle := hsad q ⟨fun i ↦ (hρ' i).continuous, fun i ↦ (hm' i).continuous, hs', hϱ'_c, hq_pos⟩
    φ hφ
  have heq_sol :
      mfcLagrangianBox T a b V₁ V₂ F ρ₀ ρ m s ϱ φ = mfcActionBox T a b V₁ V₂ F ρ m s := by
    rcases isMFCBarycenterSolutionBox_iff.mp hsol with ⟨hconst, hpde_hjb, hterm, hbc⟩
    rw [← mfcPrimalMultiplierBox_eq_mfcLagrangianBox hT hab V₁ V₂ F ρ₀ ρ m s ϱ φ
      hρ hm hs hϱ hφ hbc fun i x hx ↦ (hterm x hx).1 i, mfcPrimalMultiplierBox_def]
    have hzero : (∑ i : Fin N, spacetimeBoxIntegral T a b fun t x ↦
        (deriv (fun τ ↦ ρ i τ x) t + euclidDiv (m i t) x +
          s (cycPrev i) t x - s i t x) * φ i t x) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [spacetimeBoxIntegral_def]
      refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
      rw [← restrict_openBoxDomain_eq_restrict_boxDomain]
      refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
      have hx_box := openBoxDomain_subset_boxDomain a b hx
      have hm_eq (y : EuclideanSpace ℝ (Fin d)) (hy : y ∈ boxDomain a b) :
          m i t y = V₁ i (ρ i t y) • euclidGrad (φ i t) y := by
        have hv : ρ i t y ≠ 0 := (hρ_pos i t ht y hy).ne'
        simpa [V₁, smul_smul, mul_inv_cancel₀ hv] using
          congrArg (fun v ↦ V₁ i (ρ i t y) • v) (hconst i t ht y hy).1
      have hdiv_eq : euclidDiv (m i t) x =
          euclidDiv (fun y ↦ V₁ i (ρ i t y) • euclidGrad (φ i t) y) x := by
        have hev : (m i t) =ᶠ[𝓝 x] fun y ↦ V₁ i (ρ i t y) • euclidGrad (φ i t) y :=
          Filter.eventually_of_mem ((isOpen_openBoxDomain a b).mem_nhds hx) fun y hy ↦
            hm_eq y (openBoxDomain_subset_boxDomain a b hy)
        rw [euclidDiv_def, euclidDiv_def]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        exact congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦
            L (EuclideanSpace.single j 1))
          (Filter.EventuallyEq.fderiv_eq (hev.mono fun y hy ↦ by simp [hy]))
      have hs1 := (div_eq_iff (onsagerReactionMobility_pos hα (hρ_pos i t ht x hx_box)
        (hρ_pos (cycNext i) t ht x hx_box)).ne').mp (hconst i t ht x hx_box).2
      have hs2_raw := (hconst (cycPrev i) t ht x hx_box).2
      rw [cycNext_cycPrev] at hs2_raw
      have hs2 := (div_eq_iff (onsagerReactionMobility_pos hα
        (hρ_pos (cycPrev i) t ht x hx_box) (hρ_pos i t ht x hx_box)).ne').mp hs2_raw
      have hpde := (hpde_hjb i t ht x hx_box).1
      dsimp only [V₁, V₂] at hdiv_eq hs1 hs2 ⊢
      rw [hdiv_eq, hs1, hs2]
      have hfac : deriv (fun τ ↦ ρ i τ x) t +
          euclidDiv (fun y ↦ onsagerDriftMobility (ρ i t y) • euclidGrad (φ i t) y) x +
          cycDiff (fun j ↦ φ j t x) (cycPrev i) *
            onsagerReactionMobility α (ρ (cycPrev i) t x) (ρ i t x) -
          cycDiff (fun j ↦ φ j t x) i *
            onsagerReactionMobility α (ρ i t x) (ρ (cycNext i) t x) = 0 := by linarith
      rw [hfac, zero_mul]
    rw [hzero, add_zero]
  have heq_q : mfcLagrangianBox T a b V₁ V₂ F ρ₀ q.1 q.2.1 q.2.2.1 q.2.2.2 φ =
      mfcActionBox T a b V₁ V₂ F q.1 q.2.1 q.2.2.1 := by
    rw [← mfcPrimalMultiplierBox_eq_mfcLagrangianBox hT hab V₁ V₂ F ρ₀ q.1 q.2.1 q.2.2.1 q.2.2.2 φ
      hρ' hm' hs' hϱ'_c hφ hbc' hend', mfcPrimalMultiplierBox_def]
    have hzero : (∑ i : Fin N, spacetimeBoxIntegral T a b fun t x ↦
        (deriv (fun τ ↦ q.1 i τ x) t + euclidDiv (q.2.1 i t) x +
          q.2.2.1 (cycPrev i) t x - q.2.2.1 i t x) * φ i t x) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [spacetimeBoxIntegral_def]
      refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦
        setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
      have hp := hpde' i t ht x hx
      rw [show deriv (fun τ ↦ q.1 i τ x) t + euclidDiv (q.2.1 i t) x +
          q.2.2.1 (cycPrev i) t x - q.2.2.1 i t x = 0 by linarith, zero_mul]
    rw [hzero, add_zero]
  dsimp only at hle ⊢
  dsimp only [V₁, V₂, F] at heq_sol heq_q
  rw [heq_sol, heq_q] at hle
  exact hle

/-- **Non-Vacuity 3D Instantiation**: on the 3D unit cube `unitCube3D = [0, 1]^3` with `N = 3`
species, `T = 1`, `α = 1`, `β = 1`, and constant unit densities `ρ₀ ≡ 1`, the stationary tuple
`(ρ ≡ 1, m ≡ 0, s ≡ 0, ϱ ≡ 1, φ_i(t, x) = t - 1)` is a solution of
`IsMFCBarycenterSolutionBox`, hence a critical point, saddle point, and global action minimizer. -/
theorem unitCube3D_onsagerBoltzmann_stationary_solution :
    IsMFCBarycenterSolutionBox (d := 3) (N := 3) 1 0 1
      (fun _ ↦ onsagerDriftMobility) (fun _ ↦ onsagerReactionMobility 1)
      (fun _ ↦ boltzmannPotentialDensity 1)
      (fun _ _ ↦ 1) (fun _ _ _ ↦ 1) (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (fun _ ↦ 1)
      (fun _ t _ ↦ t - 1) ∧
    IsLagrangianCriticalPointBox (d := 3) (N := 3) 1 0 1
      (fun _ ↦ onsagerDriftMobility) (fun _ ↦ onsagerReactionMobility 1)
      (fun _ ↦ boltzmannPotentialDensity 1)
      (fun _ _ ↦ 1) (fun _ _ _ ↦ 1) (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (fun _ ↦ 1)
      (fun _ t _ ↦ t - 1) ∧
    IsSaddlePointOn
      {q : (Fin 3 → ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) ×
          (Fin 3 → ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) ×
          (Fin 3 → ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) × (EuclideanSpace ℝ (Fin 3) → ℝ) |
        (∀ i, Continuous (Function.uncurry (q.1 i))) ∧
        (∀ i, Continuous (Function.uncurry (q.2.1 i))) ∧
        (∀ i, Continuous (Function.uncurry (q.2.2.1 i))) ∧
        ContinuousOn q.2.2.2 (boxDomain (0 : Fin 3 → ℝ) 1) ∧
        (∀ i, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ boxDomain (0 : Fin 3 → ℝ) 1, 0 < q.1 i t x)}
      {ψ : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 3) → ℝ |
        ∀ i, ContDiff ℝ 1 (Function.uncurry (ψ i))}
      (fun q ψ ↦ mfcLagrangianBox (d := 3) (N := 3) 1 0 1
        (fun _ ↦ onsagerDriftMobility) (fun _ ↦ onsagerReactionMobility 1)
        (fun _ ↦ boltzmannPotentialDensity 1) (fun _ _ ↦ 1)
        q.1 q.2.1 q.2.2.1 q.2.2.2 ψ)
      ((fun _ _ _ ↦ 1), (fun _ _ _ ↦ 0), (fun _ _ _ ↦ 0), (fun _ ↦ 1))
      (fun _ t _ ↦ t - 1) ∧
    IsMinOn (fun q : (Fin 3 → ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) ×
        (Fin 3 → ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) ×
        (Fin 3 → ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) × (EuclideanSpace ℝ (Fin 3) → ℝ) ↦
        mfcActionBox (d := 3) (N := 3) 1 (0 : Fin 3 → ℝ) 1
          (fun _ ↦ onsagerDriftMobility) (fun _ ↦ onsagerReactionMobility 1)
          (fun _ ↦ boltzmannPotentialDensity 1) q.1 q.2.1 q.2.2.1)
      {q | IsMFCBarycenterCurveBox (d := 3) (N := 3) 1 (0 : Fin 3 → ℝ) 1
        (fun _ _ ↦ 1) q.1 q.2.1 q.2.2.1 q.2.2.2 ∧
        ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ boxDomain (0 : Fin 3 → ℝ) 1, 0 < q.1 i t x}
      ((fun _ _ _ ↦ 1), (fun _ _ _ ↦ 0), (fun _ _ _ ↦ 0), (fun _ ↦ 1)) := by
  have hsol : IsMFCBarycenterSolutionBox (d := 3) (N := 3) 1 0 1
      (fun _ ↦ onsagerDriftMobility) (fun _ ↦ onsagerReactionMobility 1)
      (fun _ ↦ boltzmannPotentialDensity 1)
      (fun _ _ ↦ 1) (fun _ _ _ ↦ 1) (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (fun _ ↦ 1)
      (fun _ t _ ↦ t - 1) := by
    have hgrad : ∀ t (x : EuclideanSpace ℝ (Fin 3)),
        euclidGrad (fun _ : EuclideanSpace ℝ (Fin 3) ↦ t - 1) x = 0 := fun _ _ ↦ by
      rw [euclidGrad_const]
    have hdt : ∀ t : ℝ, deriv (fun τ : ℝ ↦ τ - 1) t = 1 := fun t ↦ by simp
    have hdF : deriv (boltzmannPotentialDensity 1) 1 = -1 := by
      have hd := hasDerivAt_boltzmannPotentialDensity 1 one_ne_zero
      simpa using hd.deriv
    refine isMFCBarycenterSolutionBox_iff.mpr
      ⟨fun i t _ x _ ↦ ⟨?_, ?_⟩, fun i t _ x _ ↦ ⟨?_, ?_⟩,
        fun x _ ↦ ⟨fun _ ↦ ⟨rfl, rfl⟩, by simp⟩, fun _ _ _ ↦ isHomogeneousNeumannBox_zero 0 1⟩
    · simp [hgrad]
    · simp [cycDiff_apply]
    · simp [hgrad, cycDiff_apply]
    · simp [hgrad, cycDiff_apply, hdt, hdF]
  refine ⟨hsol,
    isLagrangianCriticalPointBox_of_isMFCBarycenterSolutionBox zero_le_one
      (fun _ ↦ zero_le_one) (fun _ ↦ onsagerDriftMobility_contDiffOn)
      (fun _ ↦ onsagerReactionMobility_contDiffOn 1)
      (fun _ ↦ boltzmannPotentialDensity_contDiffOn 1)
      (fun _ ↦ continuousOn_const) (fun _ ↦ contDiff_const) (fun _ ↦ contDiff_const)
      (fun _ ↦ continuous_const) continuousOn_const
      (fun _ ↦ (contDiff_fst.sub contDiff_const)) (fun _ _ _ _ _ ↦ zero_lt_one)
      (fun _ _ hr ↦ by simpa using hr)
      (fun _ _ hr₁ _ hr₂ ↦ onsagerReactionMobility_pos zero_lt_one hr₁ hr₂)
      hsol,
    isSaddlePointOn_of_isMFCBarycenterSolutionBox zero_le_one (fun _ ↦ zero_le_one) zero_lt_one
      (fun _ ↦ zero_le_one) (fun _ ↦ continuousOn_const) (fun _ ↦ contDiff_const)
      (fun _ ↦ contDiff_const) (fun _ ↦ continuous_const) continuousOn_const
      (fun _ ↦ (contDiff_fst.sub contDiff_const)) (fun _ _ _ _ _ ↦ zero_lt_one) hsol,
    isMinOn_mfcActionBox_of_isMFCBarycenterSolutionBox zero_le_one (fun _ ↦ zero_le_one) zero_lt_one
      (fun _ ↦ zero_le_one) (fun _ ↦ continuousOn_const) (fun _ ↦ contDiff_const)
      (fun _ ↦ contDiff_const) (fun _ ↦ continuous_const) continuousOn_const
      (fun _ ↦ (contDiff_fst.sub contDiff_const)) (fun _ _ _ _ _ ↦ zero_lt_one) hsol⟩

end Papers.arxiv_2404_01586
end
end
