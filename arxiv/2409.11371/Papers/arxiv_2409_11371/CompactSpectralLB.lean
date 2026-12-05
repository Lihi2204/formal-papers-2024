module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Bonet, "Ces\`aro operators on the
   space of analytic functions with logarithmic growth", arXiv:2409.11371,
   https://arxiv.org/abs/2409.11371v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LocallyConvex.Completion
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2409_11371.InductiveLimits

import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Analysis.LocallyConvex.StrongTopology
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import TauCeti.Analysis.LocallyConvex.Bipolar
import TauCeti.Analysis.LocallyConvex.CompactInductiveLimit
import TauCeti.Analysis.LocallyConvex.DualProjectiveLimit
import TauCeti.Analysis.Normed.Operator.Compact.Decomposition
import TauCeti.Analysis.Normed.Operator.Compact.Estimate
import TauCeti.Analysis.Normed.Operator.Compact.RieszTheory
import TauCeti.Analysis.Normed.Operator.Compact.Spectrum

/-!
# Compact Operator Spectral Theory and Completeness on `(LB)`-Spaces

This module establishes the step-monotone Grothendieck continuity criterion, completeness of
countable `(DFS)`-spaces, local Banach compact factorization, Edwards's spectral and Fredholm
theory for compact operators on complete locally convex Hausdorff spaces, and the
Albanese–Bonet–Ricker power-boundedness and uniform mean ergodicity criterion (`arXiv:2409.11371`)
under standard Lean axioms.

## Main declarations

- **Countable `(LB)`- and `(DFS)`-space properties**:
  `IsLBSystem.continuous_linearMap_iff_forall_exists_step_ge` (monotone-index Grothendieck
  continuity), `IsLBSystem.completeSpace_of_compact` (completeness of `(DFS)`-spaces as strong
  duals of Fréchet dual projective limits).
- **Local Banach factorization and Edwards Theorems 9.10.2 & 9.10.1**:
  `exists_seminorm_banach_compact_factorization`,
  `IsCompactLCHSOp.mem_lchsSpectrum_iff_mem_pointSpectrum`,
  `IsCompactLCHSOp.finiteDimensional_ker_sub`, `IsCompactLCHSOp.finite_lchsSpectrum_norm_ge`,
  `IsCompactLCHSOp.countable_lchsSpectrum`, `IsCompactLCHSOp.eq_zero_of_accPt_lchsSpectrum`,
  `IsCompactLCHSOp.isClosed_range_sub_smul`, `IsCompactLCHSOp.isClosed_range_one_sub`,
  `IsCompactLCHSOp.finrank_quotient_range_sub_smul_eq_ker`,
  `IsCompactLCHSOp.finrank_quotient_range_one_sub_eq_ker`.
- **Ergodic criterion for compact operators**:
  `IsCompactLCHSOp.isPowerBounded_and_isUniformlyMeanErgodic`,
  `IsLBSystem.compact_isPowerBounded_and_isUniformlyMeanErgodic`.

## Source correspondence

- `main.tex` (`arXiv:2409.11371`):
  - Section 1 (lines 227–230): completeness of `(DFS)`-spaces
    (`IsLBSystem.completeSpace_of_compact`).
  - Section 2: Lemma `continuityLB` (`IsLBSystem.continuous_linearMap_iff_forall_exists_step_ge`),
    Edwards Theorem 9.10.2 (`IsCompactLCHSOp.mem_lchsSpectrum_iff_mem_pointSpectrum`,
    `IsCompactLCHSOp.finiteDimensional_ker_sub`, `IsCompactLCHSOp.countable_lchsSpectrum`,
    `IsCompactLCHSOp.eq_zero_of_accPt_lchsSpectrum`).
  - Section 3: Edwards Theorem 9.10.1 (`IsCompactLCHSOp.isClosed_range_one_sub`,
    `IsCompactLCHSOp.finrank_quotient_range_one_sub_eq_ker`), Lemma `powerbddLB`
    (`IsCompactLCHSOp.isPowerBounded_and_isUniformlyMeanErgodic`,
    `IsLBSystem.compact_isPowerBounded_and_isUniformlyMeanErgodic`).

## Formalization Notes

None.
-/

@[expose] public section

open Bornology Filter Function Set Topology
open scoped BigOperators ComplexOrder NNReal Pointwise

namespace Papers.arxiv_2409_11371

/-! ## `(LB)`-space endomorphism continuity and `(DFS)` completeness -/

section LBContinuityAndCompleteness

private lemma exists_bond_le {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)]
    [∀ n, NormedSpace ℂ (E n)] [∀ n, CompleteSpace (E n)] {X : Type*} [AddCommGroup X]
    [Module ℂ X] [Module ℝ X] [IsScalarTower ℝ ℂ X] [TopologicalSpace X] {ι : ∀ n, E n →L[ℂ] X}
    {bond : ∀ n, E n →L[ℂ] E (n + 1)} (hX : IsLBSystem E ι bond) {k m : ℕ} (hkm : k ≤ m) :
    ∃ B : E k →L[ℂ] E m, (ι m).comp B = ι k := by
  induction m, hkm using Nat.le_induction with
  | base => exact ⟨ContinuousLinearMap.id ℂ (E k), ContinuousLinearMap.comp_id (ι k)⟩
  | succ m _ ih =>
    obtain ⟨B, hB⟩ := ih
    refine ⟨(bond m).comp B, ?_⟩
    rw [← ContinuousLinearMap.comp_assoc, hX.step_comp m, hB]

/-- **Grothendieck factorization criterion for endomorphisms of `(LB)`-spaces**: a complex linear
operator $T \colon X \to X$ on a countable `(LB)`-space $X = \mathrm{ind}_k E_k$ is continuous
iff for every $k \in \mathbb{N}$ there exists $m \ge k$ and a continuous linear map
$T_{k,m} \colon E_k \to E_m$ satisfying $\iota_m \circ T_{k,m} = T \circ \iota_k$. -/
theorem IsLBSystem.continuous_linearMap_iff_forall_exists_step_ge {E : ℕ → Type*}
    [∀ n, NormedAddCommGroup (E n)] [∀ n, NormedSpace ℂ (E n)] [∀ n, CompleteSpace (E n)]
    {X : Type*} [AddCommGroup X] [Module ℂ X] [Module ℝ X] [IsScalarTower ℝ ℂ X]
    [TopologicalSpace X] {ι : ∀ n, E n →L[ℂ] X} {bond : ∀ n, E n →L[ℂ] E (n + 1)}
    (hX : IsLBSystem E ι bond) (T : X →ₗ[ℂ] X) :
    Continuous T ↔ ∀ k : ℕ, ∃ (m : ℕ) (_ : k ≤ m) (T_km : E k →L[ℂ] E m),
      (ι m).toLinearMap.comp T_km.toLinearMap = T.comp (ι k).toLinearMap := by
  rw [hX.continuous_linearMap_iff_forall_exists_step hX T]
  constructor
  · intro h k
    obtain ⟨m₀, T₀, hT₀⟩ := h k
    let m := max k m₀
    obtain ⟨B, hB⟩ := exists_bond_le hX (le_max_right k m₀)
    refine ⟨m, le_max_left k m₀, B.comp T₀, ?_⟩
    rw [ContinuousLinearMap.toLinearMap_comp, ← LinearMap.comp_assoc,
      ← ContinuousLinearMap.toLinearMap_comp, hB, hT₀]
  · intro h k
    obtain ⟨m, _, T_km, hT_km⟩ := h k
    exact ⟨m, T_km, hT_km⟩

section
universe uD

private lemma completeSpace_of_strongDual_equiv_aux {E : ℕ → Type*}
    [∀ n, NormedAddCommGroup (E n)] [∀ n, NormedSpace ℂ (E n)]
    {X : Type*} {D : Type uD} [AddCommGroup X] [Module ℂ X] [Module ℝ X] [IsScalarTower ℝ ℂ X]
    [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul ℂ X] [LocallyConvexSpace ℝ X]
    [SeparatingDual ℂ X]
    [AddCommGroup D] [Module ℂ D] [TopologicalSpace D] [IsTopologicalAddGroup D]
    [ContinuousSMul ℂ D] [SequentialSpace D]
    {ι : ∀ n, E n →L[ℂ] X}
    (hcover : ∀ x : X, ∃ k, ∃ y : E k, ι k y = x)
    (hfinal : ∀ {G : Type uD} [AddCommGroup G] [Module ℂ G] [Module ℝ G] [IsScalarTower ℝ ℂ G]
      [TopologicalSpace G] [IsTopologicalAddGroup G] [ContinuousSMul ℝ G]
      [LocallyConvexSpace ℝ G] (φ : X →ₗ[ℂ] G), (∀ k, Continuous (φ ∘ ι k)) → Continuous φ)
    (eDual : StrongDual ℂ X ≃L[ℂ] D)
    (coord : ∀ k, D →L[ℂ] StrongDual ℂ (E k))
    (eval : ∀ k, E k →ₗ[ℂ] StrongDual ℂ D)
    (heDual_eval : ∀ (k : ℕ) (y : E k) (f : D), (eDual.symm f) (ι k y) = eval k y f)
    (heval_coord : ∀ (k : ℕ) (y : E k) (f : D), eval k y f = coord k f y)
    (hexists_eval : ∀ Φ : StrongDual ℂ D, ∃ k, ∃ y : E k, eval k y = Φ) :
    CompleteSpace X := by
  have _ : ContinuousSMul ℝ X := IsScalarTower.continuousSMul ℂ
  have _ : LocallyConvexSpace ℂ X := LocallyConvexSpace.of_real
  have _ : ContinuousSMul ℝ (StrongDual ℂ D) := IsScalarTower.continuousSMul ℂ
  have heval_cont : ∀ x : X, Continuous fun f : D ↦ (eDual.symm f) x := fun x ↦ by
    obtain ⟨k, y, rfl⟩ := hcover x
    have heq : (fun f : D ↦ (eDual.symm f) (ι k y)) = ⇑(eval k y) := by
      ext f
      exact heDual_eval k y f
    rw [heq]
    exact (eval k y).continuous
  let evalXLin : X →ₗ[ℂ] StrongDual ℂ D :=
    { toFun := fun x ↦
        { toFun := fun f ↦ (eDual.symm f) x
          map_add' := fun f₁ f₂ ↦ by simp
          map_smul' := fun c f ↦ by simp
          cont := heval_cont x }
      map_add' := fun x₁ x₂ ↦ by ext f; simp
      map_smul' := fun c x ↦ by ext f; simp }
  have hevalX_comp_cont : ∀ k : ℕ, Continuous (evalXLin ∘ ι k) := fun k ↦ by
    have hcomp_lin : evalXLin.comp (ι k).toLinearMap = eval k := by
      ext y f
      exact heDual_eval k y f
    change Continuous (evalXLin.comp (ι k).toLinearMap)
    refine continuous_of_continuousAt_zero (evalXLin.comp (ι k).toLinearMap) ?_
    rw [ContinuousAt, map_zero, hcomp_lin]
    refine ((ContinuousLinearMap.hasBasis_nhds_zero_of_basis (E := D)
      (σ := RingHom.id ℂ) Metric.nhds_basis_ball).tendsto_right_iff).2 ?_
    rintro ⟨S, ε⟩ ⟨hS, hε⟩
    have hS_coord : IsBounded ((coord k) '' S) :=
      (NormedSpace.isVonNBounded_iff ℂ).1 (hS.image (coord k))
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hS_coord
    let R' : ℝ := max R 0 + 1
    have hR'_pos : 0 < R' := by positivity
    filter_upwards [Metric.ball_mem_nhds (0 : E k) (div_pos hε hR'_pos)] with y hy f hfS
    rw [Metric.mem_ball, dist_zero_right] at hy ⊢
    have hfk : ‖coord k f‖ ≤ R' :=
      (hR _ (Set.mem_image_of_mem _ hfS)).trans
        (by change R ≤ max R 0 + 1; linarith [le_max_left R 0])
    calc ‖eval k y f‖ = ‖coord k f y‖ := by rw [heval_coord k y f]
      _ ≤ ‖coord k f‖ * ‖y‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ R' * ‖y‖ := mul_le_mul_of_nonneg_right hfk (norm_nonneg y)
      _ < R' * (ε / R') := mul_lt_mul_of_pos_left hy hR'_pos
      _ = ε := mul_div_cancel₀ ε hR'_pos.ne'
  have hevalX_cont : Continuous evalXLin :=
    hfinal (G := StrongDual ℂ D) evalXLin hevalX_comp_cont
  let evalX : X →L[ℂ] StrongDual ℂ D := ⟨evalXLin, hevalX_cont⟩
  have hevalX_inj : Injective evalX := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    refine SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℂ) fun φ ↦ ?_
    have h0 := congrArg (fun Φ : StrongDual ℂ D ↦ Φ (eDual φ)) hx
    simpa [evalX, evalXLin] using h0
  have hevalX_surj : Surjective evalX := by
    intro Φ
    obtain ⟨k, y, hy⟩ := hexists_eval Φ
    refine ⟨ι k y, ContinuousLinearMap.ext fun f ↦ ?_⟩
    change (eDual.symm f) (ι k y) = Φ f
    rw [heDual_eval k y f, hy]
  let eLin : X ≃ₗ[ℂ] StrongDual ℂ D := LinearEquiv.ofBijective evalX.toLinearMap
    ⟨hevalX_inj, hevalX_surj⟩
  have heLin_symm_cont : Continuous eLin.symm := by
    refine continuous_of_continuousAt_zero eLin.symm.toAddMonoidHom ?_
    rw [ContinuousAt, map_zero]
    intro U hU
    change eLin.symm ⁻¹' U ∈ 𝓝 (0 : StrongDual ℂ D)
    obtain ⟨W, ⟨hW_nhds, hW_closed, hW_abs⟩, hWU⟩ :=
      (nhds_hasBasis_absConvex_closed ℂ X).mem_iff.mp hU
    have hW_ne : W.Nonempty := ⟨0, mem_of_mem_nhds hW_nhds⟩
    have hbipolar : (topDualPairing ℂ X).polar (StrongDual.polar ℂ W) = W := by
      simpa only [hW_closed.closure_eq] using hW_abs.bipolar_eq_closure hW_ne
    have hpolar_bdd : IsVonNBounded ℂ (StrongDual.polar ℂ W) := by
      intro V hV
      obtain ⟨⟨B, ε⟩, ⟨hB, hε⟩, hBV⟩ :=
        (ContinuousLinearMap.hasBasis_nhds_zero_of_basis (E := X) (σ := RingHom.id ℂ)
          Metric.nhds_basis_ball).mem_iff.mp hV
      have hε_pos : 0 < ε := hε
      obtain ⟨r, hr_pos, hrW⟩ := (hB hW_nhds).exists_pos
      have hr1_pos : 0 < r + 1 := add_pos hr_pos one_pos
      have hBr : B ⊆ (r : ℂ) • W := hrW (r : ℂ) (by simp [abs_of_pos hr_pos])
      have hbound : ∀ φ ∈ StrongDual.polar ℂ W, ∀ x ∈ B, ‖φ x‖ ≤ r := fun φ hφ x hx ↦ by
        obtain ⟨w, hw, rfl⟩ := hBr hx
        rw [map_smul, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
        exact mul_le_of_le_one_right hr_pos.le (hφ w hw)
      refine Absorbs.of_norm ⟨(r + 1) / ε, fun a ha φ hφ ↦ ?_⟩
      have hdiv_pos : 0 < (r + 1) / ε := div_pos hr1_pos hε_pos
      have ha_pos : 0 < ‖a‖ := lt_of_lt_of_le hdiv_pos ha
      refine ⟨a⁻¹ • φ, hBV fun x hx ↦ ?_, by simp [norm_pos_iff.mp ha_pos]⟩
      rw [Metric.mem_ball, dist_zero_right, smul_apply, smul_eq_mul, norm_mul, norm_inv]
      calc ‖a‖⁻¹ * ‖φ x‖ ≤ (ε / (r + 1)) * r := by
            refine mul_le_mul (inv_le_of_inv_le₀ (div_pos hε_pos hr1_pos) ?_)
              (hbound φ hφ x hx) (norm_nonneg _) (by positivity)
            simpa [inv_div] using ha
        _ < (ε / (r + 1)) * (r + 1) := by gcongr; linarith
        _ = ε := div_mul_cancel₀ ε hr1_pos.ne'
    let S : Set D := (eDual : StrongDual ℂ X →L[ℂ] D) '' StrongDual.polar ℂ W
    have hS_bdd : IsVonNBounded ℂ S := hpolar_bdd.image (eDual : StrongDual ℂ X →L[ℂ] D)
    have hV_nhds : {Φ : StrongDual ℂ D | ∀ f ∈ S, Φ f ∈ Metric.closedBall (0 : ℂ) 1} ∈
        𝓝 (0 : StrongDual ℂ D) :=
      ContinuousLinearMap.hasBasis_nhds_zero.mem_iff.mpr
        ⟨(S, Metric.closedBall 0 1), ⟨hS_bdd, Metric.closedBall_mem_nhds 0 one_pos⟩,
          Subset.rfl⟩
    refine Filter.mem_of_superset hV_nhds fun Φ hΦ ↦ hWU ?_
    change eLin.symm Φ ∈ W
    rw [← hbipolar, LinearMap.polar_mem_iff]
    intro φ hφ
    have heΦ : evalX (eLin.symm Φ) = Φ := eLin.apply_symm_apply Φ
    have hmem := hΦ (eDual φ) ⟨φ, hφ, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    have hval : (topDualPairing ℂ X) φ (eLin.symm Φ) = Φ (eDual φ) := by
      have h1 := congrArg (fun Ψ : StrongDual ℂ D ↦ Ψ (eDual φ)) heΦ
      simpa [evalX, evalXLin] using h1
    simpa only [hval] using hmem
  let eCont : X ≃L[ℂ] StrongDual ℂ D :=
    { toLinearEquiv := eLin
      continuous_toFun := evalX.continuous
      continuous_invFun := heLin_symm_cont }
  let eUnif : X ≃ᵤ StrongDual ℂ D :=
    { toEquiv := eCont.toLinearEquiv.toEquiv
      uniformContinuous_toFun := uniformContinuous_of_continuousAt_zero
        eCont.toLinearMap.toAddMonoidHom eCont.continuous.continuousAt
      uniformContinuous_invFun := uniformContinuous_of_continuousAt_zero
        eCont.symm.toLinearMap.toAddMonoidHom eCont.symm.continuous.continuousAt }
  exact eUnif.completeSpace_iff.2 inferInstance

end

/-- Every countable `(DFS)`-space (Hausdorff countable `(LB)`-space with compact bonding maps) is
complete. -/
theorem IsLBSystem.completeSpace_of_compact {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)]
    [∀ n, NormedSpace ℂ (E n)] [∀ n, CompleteSpace (E n)] {X : Type*} [AddCommGroup X]
    [Module ℂ X] [Module ℝ X] [IsScalarTower ℝ ℂ X] [UniformSpace X] [IsUniformAddGroup X]
    {ι : ∀ n, E n →L[ℂ] X} {bond : ∀ n, E n →L[ℂ] E (n + 1)} (hX : IsLBSystem E ι bond)
    (hbond : ∀ n, IsCompactOperator (bond n)) : CompleteSpace X := by
  have _ : ContinuousSMul ℂ X := hX.continuousSMul_complex
  have _ : LocallyConvexSpace ℝ X := hX.locallyConvexSpace_real
  have _ : T2Space X := hX.t2Space
  have _ : SeparatingDual ℂ X := hX.separatingDual_complex
  let eDual : StrongDual ℂ X ≃L[ℂ] TauCeti.dualProjectiveLimit bond :=
    TauCeti.dualProjectiveLimit.strongDualEquiv (fun n ↦ (hbond n).isWeaklyCompact)
      hX.step_comp hX.injective hX.exists_mem_range
      fun ψ hψ ↦ (hX.continuous_iff_continuous_comp ψ).2 hψ
  exact completeSpace_of_strongDual_equiv_aux hX.exists_mem_range
    (fun φ hφ ↦ (hX.continuous_iff_continuous_comp φ).2 hφ) eDual
    (TauCeti.dualProjectiveLimit.coord bond) (TauCeti.dualProjectiveLimit.eval bond)
    (fun k y f ↦ by
      dsimp only [eDual]
      rw [TauCeti.dualProjectiveLimit.eval_apply]
      exact TauCeti.dualProjectiveLimit.strongDualEquiv_symm_apply_apply _ _ _ _ _ f y)
    (fun k y f ↦ by
      rw [TauCeti.dualProjectiveLimit.eval_apply, TauCeti.dualProjectiveLimit.coord_apply])
    (TauCeti.dualProjectiveLimit.exists_eval_eq (fun n ↦ (hbond n).isWeaklyCompact))

end LBContinuityAndCompleteness

/-! ## Local Banach compact factorization on complete locally convex spaces -/

section LocalBanachFactorization

/-- **Local Banach compact factorization**: every compact operator $T \in \mathcal{L}(X)$ on a
complete complex locally convex Hausdorff space $X$ factors through the local Banach completion
$X_{(p)}$ of a continuous seminorm $p$ as $T = T_1 \circ \pi$ such that
$K_B := \pi \circ T_1 \in \mathcal{L}(X_{(p)})$ is a compact operator on the Banach space
$X_{(p)}$. -/
theorem exists_seminorm_banach_compact_factorization {X : Type*} [AddCommGroup X] [Module ℂ X]
    [Module ℝ X] [IsScalarTower ℝ ℂ X] [UniformSpace X] [IsUniformAddGroup X]
    [ContinuousSMul ℂ X] [LocallyConvexSpace ℝ X] [T2Space X] [CompleteSpace X]
    {T : X →L[ℂ] X} (hT : IsCompactLCHSOp T) :
    ∃ (p : Seminorm ℂ X) (_ : Continuous p) (π : X →L[ℂ] p.LocalCompletion)
      (T₁ : p.LocalCompletion →L[ℂ] X),
      (∀ x, π x = p.toLocalCompletion x) ∧ T₁.comp π = T ∧ IsCompactOperator (π.comp T₁) := by
  have _ : ContinuousSMul ℝ X := IsScalarTower.continuousSMul ℂ
  have _ : LocallyConvexSpace ℂ X := LocallyConvexSpace.of_real
  have _ : UniformContinuousConstSMul ℂ X :=
    ⟨fun c ↦ uniformContinuous_of_continuousAt_zero (DistribSMul.toAddMonoidHom X c)
      (continuous_const_smul c).continuousAt⟩
  obtain ⟨U, hU, hK⟩ := hT
  obtain ⟨W₀, ⟨hW₀_zero, hW₀_open, hW₀_abs⟩, hW₀U⟩ :=
    (nhds_hasBasis_absConvex_open ℂ X).mem_iff.mp hU
  let W : AbsConvexOpenSets ℂ X := ⟨W₀, hW₀_zero, hW₀_open, hW₀_abs⟩
  let p : Seminorm ℂ X := gaugeSeminormFamily ℂ X W
  have hp_cont : Continuous p := (with_gaugeSeminormFamily (𝕜 := ℂ) (E := X)).continuous_seminorm W
  have hp_ball : p.ball 0 1 = W₀ := gaugeSeminormFamily_ball W
  let π : X →L[ℂ] p.LocalCompletion := ⟨p.toLocalCompletion, p.continuous_toLocalCompletion hp_cont⟩
  have hK_bdd : IsVonNBounded ℂ (closure (T '' U)) := hK.isVonNBounded ℂ
  let Tpre_lin : p.Pre →ₗ[ℂ] X := T.toLinearMap.comp p.ofPre.toLinearMap
  have hTpre_cont : Continuous Tpre_lin := by
    refine continuous_of_continuousAt_zero Tpre_lin ?_
    rw [ContinuousAt, map_zero]
    intro V hV
    change Tpre_lin ⁻¹' V ∈ 𝓝 (0 : p.Pre)
    obtain ⟨r, hr_pos, hrV⟩ := (hK_bdd hV).exists_pos
    let c : ℂ := ((r + 1 : ℝ) : ℂ)
    have hc_pos : 0 < r + 1 := by positivity
    have hc_norm : ‖c‖ = r + 1 := by
      dsimp only [c]; rw [Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
    have hKcV : closure (T '' U) ⊆ c • V := hrV c (hc_norm ▸ by linarith)
    refine Filter.mem_of_superset (Metric.ball_mem_nhds (0 : p.Pre) (inv_pos.mpr hc_pos))
      fun y hy ↦ ?_
    rw [Metric.mem_ball, dist_zero_right] at hy
    have hcy_mem : c • p.ofPre y ∈ p.ball 0 1 := by
      rw [Seminorm.mem_ball_zero, map_smul_eq_mul, hc_norm]
      change (r + 1) * ‖y‖ < 1
      exact (mul_lt_mul_of_pos_left hy hc_pos).trans_eq (mul_inv_cancel₀ hc_pos.ne')
    have hTcy : T (c • p.ofPre y) ∈ closure (T '' U) :=
      subset_closure ⟨c • p.ofPre y, hW₀U (hp_ball ▸ hcy_mem), rfl⟩
    obtain ⟨v, hv, hvc⟩ := hKcV hTcy
    have hTeq : Tpre_lin y = v := by
      change T (p.ofPre y) = v
      have hc0 : c ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
      calc T (p.ofPre y) = c⁻¹ • (c • T (p.ofPre y)) := (inv_smul_smul₀ hc0 _).symm
        _ = c⁻¹ • T (c • p.ofPre y) := by rw [T.map_smul]
        _ = c⁻¹ • (c • v) := by rw [← hvc]
        _ = v := inv_smul_smul₀ hc0 v
    rw [Set.mem_preimage, hTeq]
    exact hv
  let Tpre : p.Pre →L[ℂ] X := ⟨Tpre_lin, hTpre_cont⟩
  let T₁ : p.LocalCompletion →L[ℂ] X := Tpre.fromCompletion
  have hfac : T₁.comp π = T := by
    ext x
    change Tpre.fromCompletion (p.toLocalCompletion x) = T x
    rw [p.toLocalCompletion_def, ContinuousLinearMap.fromCompletion_apply_coe]
    rfl
  have hcomp_KB : IsCompactOperator (π.comp T₁) := by
    refine (isCompactOperator_iff_image_closedBall_subset_compact (π.comp T₁).toLinearMap
      (by positivity : (0 : ℝ) < 1 / 2)).mpr ?_
    refine ⟨π '' closure (T '' U), hK.image π.continuous, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨T₁ z, ?_, rfl⟩
    have hz_ball : z ∈ Metric.ball (0 : p.LocalCompletion) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right] at hz
      rw [Metric.mem_ball, dist_zero_right]
      linarith
    have hz_cl : z ∈ closure (p.toLocalCompletion '' p.ball 0 1) := by
      rw [mem_closure_iff_nhds]
      intro O hO
      obtain ⟨x, hxO, hx_ball⟩ :=
        p.denseRange_toLocalCompletion.mem_nhds (inter_mem hO (Metric.isOpen_ball.mem_nhds hz_ball))
      rw [Metric.mem_ball, dist_zero_right, p.norm_toLocalCompletion] at hx_ball
      exact ⟨p.toLocalCompletion x, hxO, x, by simpa [Seminorm.mem_ball_zero] using hx_ball, rfl⟩
    have hT₁_im : T₁ '' (p.toLocalCompletion '' p.ball 0 1) ⊆ T '' U := by
      rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      have hTx : T₁ (p.toLocalCompletion x) = T x := DFunLike.congr_fun hfac x
      exact hTx ▸ ⟨x, hW₀U (hp_ball ▸ hx), rfl⟩
    exact closure_mono hT₁_im (image_closure_subset_closure_image T₁.continuous ⟨z, hz_cl, rfl⟩)
  exact ⟨p, hp_cont, π, T₁, fun _ ↦ rfl, hfac, hcomp_KB⟩

end LocalBanachFactorization

/-! ## Compact operator spectral theory and Fredholm cokernel on complete LCHS -/

section CompactLCHSOpSpectralTheory

section FactorizationBridge

variable {X B : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [ContinuousSMul ℂ X] [NormedAddCommGroup B] [NormedSpace ℂ B]

private lemma resolventSet_iff_of_factorization {T : X →L[ℂ] X} {π : X →L[ℂ] B}
    {T₁ : B →L[ℂ] X} (hfac : T₁.comp π = T) {μ : ℂ} (hμ : μ ≠ 0) :
    μ ∈ lchsResolventSet T ↔ μ ∈ resolventSet ℂ (π.comp T₁) := by
  let K_B : B →L[ℂ] B := π.comp T₁
  rw [mem_lchsResolventSet_iff_exists_inv, spectrum.mem_resolventSet_iff]
  constructor
  · rintro ⟨R_X, hR1, hR2⟩
    let R_B : B →L[ℂ] B := μ⁻¹ • (ContinuousLinearMap.id ℂ B + π.comp (R_X.comp T₁))
    have hleft : (algebraMap ℂ (B →L[ℂ] B) μ - K_B) * R_B = 1 := by
      ext y
      have h1 := DFunLike.congr_fun hR1 (T₁ y)
      simp only [ContinuousLinearMap.comp_apply, sub_apply, smul_apply,
        ContinuousLinearMap.id_apply, ← hfac] at h1
      change μ • R_B y - π (T₁ (R_B y)) = y
      have hπ1 : μ • π (R_X (T₁ y)) - π (T₁ (π (R_X (T₁ y)))) = π (T₁ y) := by
        rw [← map_smul, ← map_sub, h1]
      have hcalc : μ • (y + π (R_X (T₁ y))) - π (T₁ (y + π (R_X (T₁ y)))) = μ • y := by
        rw [map_add, map_add, smul_add]
        calc μ • y + μ • π (R_X (T₁ y)) - (π (T₁ y) + π (T₁ (π (R_X (T₁ y)))))
            = μ • y - π (T₁ y) + (μ • π (R_X (T₁ y)) - π (T₁ (π (R_X (T₁ y))))) := by abel
          _ = μ • y - π (T₁ y) + π (T₁ y) := by rw [hπ1]
          _ = μ • y := by abel
      calc μ • (μ⁻¹ • (y + π (R_X (T₁ y)))) - π (T₁ (μ⁻¹ • (y + π (R_X (T₁ y)))))
          = μ⁻¹ • (μ • (y + π (R_X (T₁ y))) - π (T₁ (y + π (R_X (T₁ y))))) := by
            simp [map_smul, smul_sub, smul_smul, mul_comm]
        _ = μ⁻¹ • (μ • y) := by rw [hcalc]
        _ = y := inv_smul_smul₀ hμ y
    have hright : R_B * (algebraMap ℂ (B →L[ℂ] B) μ - K_B) = 1 := by
      ext y
      have h2 := DFunLike.congr_fun hR2 (T₁ y)
      simp only [ContinuousLinearMap.comp_apply, sub_apply, smul_apply,
        ContinuousLinearMap.id_apply, ← hfac] at h2
      change R_B (μ • y - π (T₁ y)) = y
      calc R_B (μ • y - π (T₁ y))
          = μ⁻¹ • ((μ • y - π (T₁ y)) + π (R_X (T₁ (μ • y - π (T₁ y))))) := rfl
        _ = μ⁻¹ • ((μ • y - π (T₁ y)) + π (R_X (μ • T₁ y - T₁ (π (T₁ y))))) := by
            simp [map_sub, map_smul]
        _ = μ⁻¹ • ((μ • y - π (T₁ y)) + π (T₁ y)) := by rw [h2]
        _ = μ⁻¹ • (μ • y) := by abel_nf
        _ = y := inv_smul_smul₀ hμ y
    exact ⟨⟨algebraMap ℂ (B →L[ℂ] B) μ - K_B, R_B, hleft, hright⟩, rfl⟩
  · intro hunit
    obtain ⟨u, hu⟩ := hunit
    let R_B : B →L[ℂ] B := (u⁻¹ : (B →L[ℂ] B)ˣ)
    have hu' : (u : B →L[ℂ] B) = μ • ContinuousLinearMap.id ℂ B - K_B := by
      rw [hu]; ext y; simp [K_B]
    have hB1 : (μ • ContinuousLinearMap.id ℂ B - K_B).comp R_B = ContinuousLinearMap.id ℂ B := by
      rw [← ContinuousLinearMap.mul_def, ← hu']
      exact Units.mul_inv u
    have hB2 : R_B.comp (μ • ContinuousLinearMap.id ℂ B - K_B) = ContinuousLinearMap.id ℂ B := by
      rw [← ContinuousLinearMap.mul_def, ← hu']
      exact Units.inv_mul u
    let R_X : X →L[ℂ] X := μ⁻¹ • (ContinuousLinearMap.id ℂ X + T₁.comp (R_B.comp π))
    refine ⟨R_X, ?_, ?_⟩
    · ext x
      have h1 := DFunLike.congr_fun hB1 (π x)
      simp only [ContinuousLinearMap.comp_apply, sub_apply, smul_apply,
        ContinuousLinearMap.id_apply] at h1
      change μ • R_X x - T (R_X x) = x
      have hcalc : μ • (x + T₁ (R_B (π x))) - T (x + T₁ (R_B (π x))) = μ • x := by
        rw [map_add, smul_add, ← hfac]
        simp only [ContinuousLinearMap.comp_apply]
        have hstep : μ • T₁ (R_B (π x)) - T₁ (π (T₁ (R_B (π x)))) =
            T₁ (μ • R_B (π x) - K_B (R_B (π x))) := by
          simp [K_B, map_sub, map_smul]
        calc μ • x + μ • T₁ (R_B (π x)) - (T₁ (π x) + T₁ (π (T₁ (R_B (π x)))))
            = μ • x - T₁ (π x) + (μ • T₁ (R_B (π x)) - T₁ (π (T₁ (R_B (π x))))) := by abel
          _ = μ • x - T₁ (π x) + T₁ (μ • R_B (π x) - K_B (R_B (π x))) := by rw [hstep]
          _ = μ • x - T₁ (π x) + T₁ (π x) := by rw [h1]
          _ = μ • x := by abel
      calc μ • (μ⁻¹ • (x + T₁ (R_B (π x)))) - T (μ⁻¹ • (x + T₁ (R_B (π x))))
          = μ⁻¹ • (μ • (x + T₁ (R_B (π x))) - T (x + T₁ (R_B (π x)))) := by
            simp [map_smul, smul_sub, smul_smul, mul_comm]
        _ = μ⁻¹ • (μ • x) := by rw [hcalc]
        _ = x := inv_smul_smul₀ hμ x
    · ext x
      have h2 := DFunLike.congr_fun hB2 (π x)
      simp only [ContinuousLinearMap.comp_apply, sub_apply, smul_apply,
        ContinuousLinearMap.id_apply] at h2
      change R_X (μ • x - T x) = x
      calc R_X (μ • x - T x)
          = μ⁻¹ • ((μ • x - T x) + T₁ (R_B (π (μ • x - T x)))) := rfl
        _ = μ⁻¹ • ((μ • x - T₁ (π x)) + T₁ (R_B (μ • π x - K_B (π x)))) := by
            simp [← hfac, K_B, map_sub, map_smul]
        _ = μ⁻¹ • ((μ • x - T₁ (π x)) + T₁ (π x)) := by rw [h2]
        _ = μ⁻¹ • (μ • x) := by abel_nf
        _ = x := inv_smul_smul₀ hμ x

private lemma mem_lchsSpectrum_iff_of_factorization {T : X →L[ℂ] X} {π : X →L[ℂ] B}
    {T₁ : B →L[ℂ] X} (hfac : T₁.comp π = T) {μ : ℂ} (hμ : μ ≠ 0) :
    μ ∈ lchsSpectrum T ↔ μ ∈ spectrum ℂ (π.comp T₁) := by
  rw [mem_lchsSpectrum_iff, resolventSet_iff_of_factorization hfac hμ,
    spectrum.mem_resolventSet_iff]
  rfl

private noncomputable def kerSubSmulEquivOfFactorization {T : X →L[ℂ] X} {π : X →L[ℂ] B}
    {T₁ : B →L[ℂ] X} (hfac : T₁.comp π = T) {μ : ℂ} (hμ : μ ≠ 0) :
    LinearMap.ker ((μ • ContinuousLinearMap.id ℂ X - T : X →L[ℂ] X) : X →ₗ[ℂ] X) ≃ₗ[ℂ]
      LinearMap.ker
        ((μ • ContinuousLinearMap.id ℂ B - π.comp T₁ : B →L[ℂ] B) : B →ₗ[ℂ] B) where
  toFun x := ⟨π x.1, by
    have hx : T x.1 = μ • x.1 := (sub_eq_zero.mp x.2).symm
    change μ • π x.1 - π (T₁ (π x.1)) = 0
    have hT : T₁ (π x.1) = T x.1 := DFunLike.congr_fun hfac x.1
    rw [hT, hx, map_smul, sub_self]⟩
  invFun y := ⟨μ⁻¹ • T₁ y.1, by
    have hy : π (T₁ y.1) = μ • y.1 := (sub_eq_zero.mp y.2).symm
    change μ • (μ⁻¹ • T₁ y.1) - T (μ⁻¹ • T₁ y.1) = 0
    have hT : T (μ⁻¹ • T₁ y.1) = T₁ y.1 := by
      rw [← hfac, ContinuousLinearMap.comp_apply, map_smul, hy, smul_smul, inv_mul_cancel₀ hμ,
        one_smul]
    rw [hT, smul_smul, mul_inv_cancel₀ hμ, one_smul, sub_self]⟩
  left_inv x := Subtype.ext <| by
    have hx : T x.1 = μ • x.1 := (sub_eq_zero.mp x.2).symm
    change μ⁻¹ • T₁ (π x.1) = x.1
    rw [← ContinuousLinearMap.comp_apply, hfac, hx, smul_smul, inv_mul_cancel₀ hμ, one_smul]
  right_inv y := Subtype.ext <| by
    have hy : π (T₁ y.1) = μ • y.1 := (sub_eq_zero.mp y.2).symm
    change π (μ⁻¹ • T₁ y.1) = y.1
    rw [map_smul, hy, smul_smul, inv_mul_cancel₀ hμ, one_smul]
  map_add' x₁ x₂ := Subtype.ext (π.map_add x₁.1 x₂.1)
  map_smul' c x := Subtype.ext (π.map_smul c x.1)

private lemma range_sub_smul_eq_preimage_of_factorization {T : X →L[ℂ] X} {π : X →L[ℂ] B}
    {T₁ : B →L[ℂ] X} (hfac : T₁.comp π = T) {μ : ℂ} (hμ : μ ≠ 0) :
    (LinearMap.range ((μ • ContinuousLinearMap.id ℂ X - T : X →L[ℂ] X) : X →ₗ[ℂ] X) : Set X) =
      π ⁻¹' (LinearMap.range
        ((μ • ContinuousLinearMap.id ℂ B - π.comp T₁ : B →L[ℂ] B) : B →ₗ[ℂ] B) : Set B) := by
  ext x
  simp only [SetLike.mem_coe, LinearMap.mem_range, ContinuousLinearMap.coe_coe,
    sub_apply, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.comp_apply, Set.mem_preimage]
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨π z, ?_⟩
    simp only [ContinuousLinearMap.comp_apply, map_sub, map_smul, ← hfac]
  · rintro ⟨y, hy⟩
    refine ⟨μ⁻¹ • (x + T₁ y), ?_⟩
    have hπ_sum : π (x + T₁ y) = μ • y := by
      rw [map_add, ← hy]; abel
    have hT_z : T (μ⁻¹ • (x + T₁ y)) = T₁ y := by
      rw [← hfac, ContinuousLinearMap.comp_apply, map_smul, hπ_sum, smul_smul,
        inv_mul_cancel₀ hμ, one_smul]
    rw [hT_z, smul_smul, mul_inv_cancel₀ hμ, one_smul]
    abel

private noncomputable def quotientRangeSubSmulEquivOfFactorization {T : X →L[ℂ] X}
    {π : X →L[ℂ] B} {T₁ : B →L[ℂ] X} (hfac : T₁.comp π = T) {μ : ℂ} (hμ : μ ≠ 0) :
    (X ⧸ LinearMap.range ((μ • ContinuousLinearMap.id ℂ X - T : X →L[ℂ] X) : X →ₗ[ℂ] X)) ≃ₗ[ℂ]
      (B ⧸ LinearMap.range
        ((μ • ContinuousLinearMap.id ℂ B - π.comp T₁ : B →L[ℂ] B) : B →ₗ[ℂ] B)) := by
  let A_X : X →ₗ[ℂ] X := (μ • ContinuousLinearMap.id ℂ X - T : X →L[ℂ] X)
  let A_B : B →ₗ[ℂ] B := (μ • ContinuousLinearMap.id ℂ B - π.comp T₁ : B →L[ℂ] B)
  let ψ : X →ₗ[ℂ] (B ⧸ LinearMap.range A_B) := (LinearMap.range A_B).mkQ.comp π.toLinearMap
  have hker : LinearMap.ker ψ = LinearMap.range A_X := by
    ext x
    rw [LinearMap.mem_ker, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact (Set.ext_iff.mp (range_sub_smul_eq_preimage_of_factorization hfac hμ) x).symm
  have hsurj : Surjective ψ := by
    intro q
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    refine ⟨μ⁻¹ • T₁ y, ?_⟩
    change (LinearMap.range A_B).mkQ (π (μ⁻¹ • T₁ y)) = (LinearMap.range A_B).mkQ y
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    refine ⟨-(μ⁻¹ • y), ?_⟩
    simp only [A_B, ContinuousLinearMap.coe_coe, sub_apply, smul_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply, map_neg, map_smul]
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hμ, one_smul, neg_sub]
  exact (Submodule.quotEquivOfEq _ _ hker.symm).trans
    (LinearMap.quotKerEquivOfSurjective ψ hsurj)

private lemma finrank_quotient_range_one_sub_eq_ker_banach {K : B →L[ℂ] B}
    (hK : IsCompactOperator K) :
    Module.finrank ℂ (B ⧸ LinearMap.range ((1 - K : B →L[ℂ] B) : B →ₗ[ℂ] B)) =
      Module.finrank ℂ (LinearMap.ker ((1 - K : B →L[ℂ] B) : B →ₗ[ℂ] B)) := by
  let A : B →L[ℂ] B := 1 - K
  let f : B →ₗ[ℂ] B := A
  obtain ⟨p, hp, hc⟩ := hK.exists_stable_ker_range_pow_one_sub
  let M : Submodule ℂ B := LinearMap.ker (f ^ p)
  let N : Submodule ℂ B := LinearMap.range (f ^ p)
  have hMN : IsCompl M N := hc.isCompl
  have hM_fin : FiniteDimensional ℂ M := by
    have hKp : IsCompactOperator (1 - A ^ p : B →L[ℂ] B) := hK.isCompactOperator_one_sub_pow p
    have h := (A ^ p).finiteDimensional_ker_of_compact_estimate hKp (C := 1)
      (fun x ↦ by simpa using norm_le_norm_add_norm_sub' x ((A ^ p) x))
    have hM_eq : LinearMap.ker ((A ^ p : B →L[ℂ] B) : B →ₗ[ℂ] B) = M := by
      dsimp only [M, f]
      rw [ContinuousLinearMap.toLinearMap_pow]
    have _ : FiniteDimensional ℂ ↥(LinearMap.ker ((A ^ p : B →L[ℂ] B) : B →ₗ[ℂ] B)) := h
    exact (LinearEquiv.ofEq _ _ hM_eq).finiteDimensional
  have hM_inv : ∀ x ∈ M, f x ∈ M := fun x hx ↦ by
    change (f ^ p) (f x) = 0
    rw [← mul_apply_eq_comp, ← pow_succ, pow_succ', mul_apply_eq_comp,
      LinearMap.mem_ker.mp hx, map_zero]
  have hN_inv : ∀ x ∈ N, f x ∈ N := by
    rintro _ ⟨y, rfl⟩
    exact ⟨f y, by
      rw [← mul_apply_eq_comp, ← pow_succ, pow_succ', mul_apply_eq_comp]⟩
  have hfN_surj : ∀ z ∈ N, ∃ w ∈ N, f w = z := fun z hz ↦ by
    have hz' : z ∈ LinearMap.range (f ^ (p + 1)) := (hp (p + 1) (Nat.le_succ p)).2.symm ▸ hz
    obtain ⟨u, rfl⟩ := hz'
    exact ⟨(f ^ p) u, ⟨u, rfl⟩, by rw [pow_succ', mul_apply_eq_comp]⟩
  have hf_ker_le : LinearMap.ker f ≤ M := fun x hx ↦ by
    have hx1 : (f ^ (p + 1)) x = 0 := by
      rw [pow_succ, mul_apply_eq_comp, LinearMap.mem_ker.mp hx, map_zero]
    change x ∈ LinearMap.ker (f ^ p)
    rw [← (hp (p + 1) (Nat.le_succ p)).1]
    exact hx1
  let fM : M →ₗ[ℂ] M := f.restrict hM_inv
  have hker_eq : LinearMap.ker f ≃ₗ[ℂ] LinearMap.ker fM :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨⟨x, hf_ker_le hx⟩, Subtype.ext hx⟩
      invFun := fun ⟨⟨x, _⟩, hx⟩ ↦ ⟨x, congrArg Subtype.val hx⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let ψ : M →ₗ[ℂ] (B ⧸ LinearMap.range f) := (LinearMap.range f).mkQ.comp M.subtype
  have hψ_surj : Surjective ψ := fun q ↦ by
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨m, hm, n, hn, rfl⟩ :=
      Submodule.mem_sup.mp (hMN.sup_eq_top ▸ Submodule.mem_top (x := b))
    obtain ⟨w, _, hw⟩ := hfN_surj n hn
    refine ⟨⟨m, hm⟩, ?_⟩
    change (LinearMap.range f).mkQ m = (LinearMap.range f).mkQ (m + n)
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    exact ⟨-w, by rw [map_neg, hw]; abel⟩
  have hψ_ker : LinearMap.ker ψ = LinearMap.range fM := by
    ext ⟨m, hm⟩
    simp only [ψ, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, LinearMap.mem_range, fM]
    constructor
    · rintro ⟨x, hx⟩
      obtain ⟨m', hm', n', hn', rfl⟩ :=
        Submodule.mem_sup.mp (hMN.sup_eq_top ▸ Submodule.mem_top (x := x))
      have hdiff : m - f m' ∈ M ⊓ N := by
        refine ⟨M.sub_mem hm (hM_inv m' hm'), ?_⟩
        rw [map_add] at hx
        have h_eq : m - f m' = f n' := by rw [← hx]; abel
        exact h_eq ▸ hN_inv n' hn'
      rw [hMN.disjoint.eq_bot, Submodule.mem_bot, sub_eq_zero] at hdiff
      exact ⟨⟨m', hm'⟩, Subtype.ext hdiff.symm⟩
    · rintro ⟨⟨m', hm'⟩, hm_eq⟩
      exact ⟨m', congrArg Subtype.val hm_eq⟩
  have hquot_equiv : (M ⧸ LinearMap.range fM) ≃ₗ[ℂ] (B ⧸ LinearMap.range f) :=
    (Submodule.quotEquivOfEq _ _ hψ_ker.symm).trans
      (LinearMap.quotKerEquivOfSurjective ψ hψ_surj)
  have hrank := LinearMap.finrank_range_add_finrank_ker fM
  have hquot_rank := Submodule.finrank_quotient_add_finrank (LinearMap.range fM)
  change Module.finrank ℂ (B ⧸ LinearMap.range f) = Module.finrank ℂ (LinearMap.ker f)
  rw [← hquot_equiv.finrank_eq, hker_eq.finrank_eq]
  omega

private lemma isClosed_range_sub_smul_banach {K : B →L[ℂ] B} (hK : IsCompactOperator K)
    {μ : ℂ} (hμ : μ ≠ 0) :
    IsClosed (LinearMap.range ((μ • ContinuousLinearMap.id ℂ B - K : B →L[ℂ] B) : B →ₗ[ℂ] B) :
      Set B) := by
  have hscale : (μ • ContinuousLinearMap.id ℂ B - K : B →L[ℂ] B) =
      μ • (1 - μ⁻¹ • K : B →L[ℂ] B) := by
    ext y; simp [smul_sub, smul_smul, mul_inv_cancel₀ hμ]
  rw [hscale, ContinuousLinearMap.toLinearMap_smul, LinearMap.range_smul _ _ hμ]
  simpa only [pow_one] using (hK.smul μ⁻¹).isClosed_range_pow_one_sub 1

private lemma finrank_quotient_range_sub_smul_eq_ker_banach {K : B →L[ℂ] B}
    (hK : IsCompactOperator K) {μ : ℂ} (hμ : μ ≠ 0) :
    Module.finrank ℂ (B ⧸ LinearMap.range
        ((μ • ContinuousLinearMap.id ℂ B - K : B →L[ℂ] B) : B →ₗ[ℂ] B)) =
      Module.finrank ℂ (LinearMap.ker
        ((μ • ContinuousLinearMap.id ℂ B - K : B →L[ℂ] B) : B →ₗ[ℂ] B)) := by
  have hscale : (μ • ContinuousLinearMap.id ℂ B - K : B →L[ℂ] B) =
      μ • (1 - μ⁻¹ • K : B →L[ℂ] B) := by
    ext y; simp [smul_sub, smul_smul, mul_inv_cancel₀ hμ]
  rw [hscale, ContinuousLinearMap.toLinearMap_smul, LinearMap.range_smul _ _ hμ,
    LinearMap.ker_smul _ _ hμ]
  exact finrank_quotient_range_one_sub_eq_ker_banach (hK.smul μ⁻¹)

end FactorizationBridge

section LCHSSpectral

variable {X : Type*} [AddCommGroup X] [Module ℂ X] [Module ℝ X] [IsScalarTower ℝ ℂ X]
  [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul ℂ X] [LocallyConvexSpace ℝ X]
  [T2Space X] [CompleteSpace X]

/-- Every nonzero spectral value of a compact operator on a complete complex locally convex
Hausdorff space is an eigenvalue. -/
theorem IsCompactLCHSOp.mem_lchsSpectrum_iff_mem_pointSpectrum {T : X →L[ℂ] X}
    (hT : IsCompactLCHSOp T) {μ : ℂ} (hμ : μ ≠ 0) :
    μ ∈ lchsSpectrum T ↔ μ ∈ pointSpectrum T := by
  obtain ⟨p, _, π, T₁, _, hfac, hK⟩ := exists_seminorm_banach_compact_factorization hT
  let K_B : p.LocalCompletion →L[ℂ] p.LocalCompletion := π.comp T₁
  rw [mem_lchsSpectrum_iff_of_factorization hfac hμ, ← hK.hasEigenvalue_iff_mem_spectrum hμ,
    mem_pointSpectrum_iff, Module.End.hasEigenvalue_iff]
  have hinj_eq : (¬ Injective (μ • ContinuousLinearMap.id ℂ X - T)) ↔
      LinearMap.ker ((μ • ContinuousLinearMap.id ℂ X - T : X →L[ℂ] X) : X →ₗ[ℂ] X) ≠ ⊥ := by
    rw [not_iff_not]
    exact LinearMap.ker_eq_bot.symm
  rw [hinj_eq, ← Submodule.nontrivial_iff_ne_bot, ← Submodule.nontrivial_iff_ne_bot]
  have heq : Module.End.eigenspace (K_B : Module.End ℂ p.LocalCompletion) μ =
      LinearMap.ker ((μ • ContinuousLinearMap.id ℂ p.LocalCompletion - K_B :
        p.LocalCompletion →L[ℂ] p.LocalCompletion) :
        p.LocalCompletion →ₗ[ℂ] p.LocalCompletion) := by
    ext y
    rw [Module.End.mem_eigenspace_iff, LinearMap.mem_ker]
    change K_B y = μ • y ↔ μ • y - K_B y = 0
    rw [sub_eq_zero, eq_comm]
  change Nontrivial ↥(Module.End.eigenspace (K_B : Module.End ℂ p.LocalCompletion) μ) ↔ _
  rw [heq]
  exact (kerSubSmulEquivOfFactorization hfac hμ).toEquiv.nontrivial_congr.symm

/-- For every nonzero scalar $\mu \neq 0$, the eigenspace $\ker(\mu I - T)$ of a compact operator
$T$ on a complete complex locally convex Hausdorff space is finite-dimensional. -/
theorem IsCompactLCHSOp.finiteDimensional_ker_sub {T : X →L[ℂ] X} (hT : IsCompactLCHSOp T)
    {μ : ℂ} (hμ : μ ≠ 0) :
    FiniteDimensional ℂ
      (LinearMap.ker ((μ • ContinuousLinearMap.id ℂ X - T : X →L[ℂ] X) : X →ₗ[ℂ] X)) := by
  obtain ⟨p, _, π, T₁, _, hfac, hK⟩ := exists_seminorm_banach_compact_factorization hT
  let K_B : p.LocalCompletion →L[ℂ] p.LocalCompletion := π.comp T₁
  let A₁ : p.LocalCompletion →L[ℂ] p.LocalCompletion := 1 - μ⁻¹ • K_B
  have hA₁_fin : FiniteDimensional ℂ A₁.ker :=
    A₁.finiteDimensional_ker_of_compact_estimate (hK.smul μ⁻¹) (C := 1) fun x ↦ by
      have hsub : x - A₁ x = (μ⁻¹ • K_B) x := by simp [A₁]
      rw [← hsub]
      simpa only [one_mul] using norm_le_norm_add_norm_sub' x (A₁ x)
  have hker_eq : A₁.ker = LinearMap.ker ((μ • ContinuousLinearMap.id ℂ p.LocalCompletion - K_B :
      p.LocalCompletion →L[ℂ] p.LocalCompletion) :
      p.LocalCompletion →ₗ[ℂ] p.LocalCompletion) := by
    have hscale : (μ • ContinuousLinearMap.id ℂ p.LocalCompletion - K_B :
        p.LocalCompletion →L[ℂ] p.LocalCompletion) = μ • A₁ := by
      ext y; simp [A₁, smul_sub, smul_smul, mul_inv_cancel₀ hμ]
    rw [hscale, ContinuousLinearMap.toLinearMap_smul, LinearMap.ker_smul _ _ hμ]
  have _ : FiniteDimensional ℂ ↥(LinearMap.ker
      ((μ • ContinuousLinearMap.id ℂ p.LocalCompletion - K_B :
        p.LocalCompletion →L[ℂ] p.LocalCompletion) :
        p.LocalCompletion →ₗ[ℂ] p.LocalCompletion)) :=
    (LinearEquiv.ofEq _ _ hker_eq).finiteDimensional
  exact (kerSubSmulEquivOfFactorization hfac hμ).symm.finiteDimensional

/-- A compact operator on a complete complex locally convex Hausdorff space has only finitely many
spectral values outside any ball of positive radius about $0$. -/
theorem IsCompactLCHSOp.finite_lchsSpectrum_norm_ge {T : X →L[ℂ] X} (hT : IsCompactLCHSOp T)
    {ε : ℝ} (hε : 0 < ε) : {μ : ℂ | μ ∈ lchsSpectrum T ∧ ε ≤ ‖μ‖}.Finite := by
  obtain ⟨_, _, π, T₁, _, hfac, hK⟩ := exists_seminorm_banach_compact_factorization hT
  refine (hK.finite_spectrum_norm_ge hε).subset fun μ ⟨hμ, hnorm⟩ ↦ ?_
  have hμ0 : μ ≠ 0 := norm_pos_iff.mp (hε.trans_le hnorm)
  exact ⟨(mem_lchsSpectrum_iff_of_factorization hfac hμ0).mp hμ, hnorm⟩

/-- The spectrum of a compact operator on a complete complex locally convex Hausdorff space is
countable. -/
theorem IsCompactLCHSOp.countable_lchsSpectrum {T : X →L[ℂ] X} (hT : IsCompactLCHSOp T) :
    (lchsSpectrum T).Countable := by
  obtain ⟨_, _, π, T₁, _, hfac, hK⟩ := exists_seminorm_banach_compact_factorization hT
  refine ((Set.countable_singleton (0 : ℂ)).union hK.countable_spectrum).mono fun μ hμ ↦ ?_
  by_cases hμ0 : μ = 0
  · exact Or.inl hμ0
  · exact Or.inr ((mem_lchsSpectrum_iff_of_factorization hfac hμ0).mp hμ)

/-- Zero is the only possible accumulation point of the spectrum of a compact operator on a
complete complex locally convex Hausdorff space. -/
theorem IsCompactLCHSOp.eq_zero_of_accPt_lchsSpectrum {T : X →L[ℂ] X} (hT : IsCompactLCHSOp T)
    {μ : ℂ} (hμ : AccPt μ (𝓟 (lchsSpectrum T))) : μ = 0 := by
  obtain ⟨_, _, π, T₁, _, hfac, hK⟩ := exists_seminorm_banach_compact_factorization hT
  by_contra hμ0
  have hacc : AccPt μ (𝓟 (spectrum ℂ (π.comp T₁))) := by
    rw [accPt_iff_frequently] at hμ ⊢
    refine (hμ.and_eventually (isOpen_ne.mem_nhds hμ0)).mono fun ν ⟨⟨hne, hν⟩, hν0⟩ ↦ ?_
    exact ⟨hne, (mem_lchsSpectrum_iff_of_factorization hfac hν0).mp hν⟩
  exact hμ0 (hK.eq_zero_of_accPt_spectrum hacc)

/-- For $\mu \neq 0$, the range of $\mu I - T$ for a compact operator $T$ on a complete complex
locally convex Hausdorff space is closed. -/
theorem IsCompactLCHSOp.isClosed_range_sub_smul {T : X →L[ℂ] X} (hT : IsCompactLCHSOp T)
    {μ : ℂ} (hμ : μ ≠ 0) :
    IsClosed (LinearMap.range ((μ • ContinuousLinearMap.id ℂ X - T : X →L[ℂ] X) : X →ₗ[ℂ] X) :
      Set X) := by
  obtain ⟨_, _, π, T₁, _, hfac, hK⟩ := exists_seminorm_banach_compact_factorization hT
  rw [range_sub_smul_eq_preimage_of_factorization hfac hμ]
  exact (isClosed_range_sub_smul_banach hK hμ).preimage π.continuous

/-- The range of $I - T$ for a compact operator $T$ on a complete complex locally convex Hausdorff
space is closed. -/
theorem IsCompactLCHSOp.isClosed_range_one_sub {T : X →L[ℂ] X} (hT : IsCompactLCHSOp T) :
    IsClosed
      (LinearMap.range ((ContinuousLinearMap.id ℂ X - T : X →L[ℂ] X) : X →ₗ[ℂ] X) : Set X) := by
  simpa only [one_smul] using hT.isClosed_range_sub_smul one_ne_zero

/-- For $\mu \neq 0$, the cokernel $X / \mathrm{Im}(\mu I - T)$ of a compact operator $T$ on a
complete complex locally convex Hausdorff space is finite-dimensional. -/
theorem IsCompactLCHSOp.finiteDimensional_quotient_range_sub_smul {T : X →L[ℂ] X}
    (hT : IsCompactLCHSOp T) {μ : ℂ} (hμ : μ ≠ 0) :
    FiniteDimensional ℂ
      (X ⧸ LinearMap.range ((μ • ContinuousLinearMap.id ℂ X - T : X →L[ℂ] X) : X →ₗ[ℂ] X)) := by
  obtain ⟨p, _, π, T₁, _, hfac, hK⟩ := exists_seminorm_banach_compact_factorization hT
  let K_B : p.LocalCompletion →L[ℂ] p.LocalCompletion := π.comp T₁
  have hK_smul : IsCompactOperator (μ⁻¹ • K_B) := by
    simpa only [FunLike.coe_smul] using hK.smul μ⁻¹
  have hfin_B : FiniteDimensional ℂ (p.LocalCompletion ⧸ LinearMap.range
      ((1 - μ⁻¹ • K_B : p.LocalCompletion →L[ℂ] p.LocalCompletion) :
        p.LocalCompletion →ₗ[ℂ] p.LocalCompletion)) :=
    hK_smul.finiteDimensional_quotient_range_one_sub
  have hrange_eq : LinearMap.range ((1 - μ⁻¹ • K_B : p.LocalCompletion →L[ℂ] p.LocalCompletion) :
      p.LocalCompletion →ₗ[ℂ] p.LocalCompletion) =
      LinearMap.range ((μ • ContinuousLinearMap.id ℂ p.LocalCompletion - K_B :
        p.LocalCompletion →L[ℂ] p.LocalCompletion) :
        p.LocalCompletion →ₗ[ℂ] p.LocalCompletion) := by
    have hscale : (μ • ContinuousLinearMap.id ℂ p.LocalCompletion - K_B :
        p.LocalCompletion →L[ℂ] p.LocalCompletion) = μ • (1 - μ⁻¹ • K_B) := by
      ext y; simp [smul_sub, smul_smul, mul_inv_cancel₀ hμ]
    rw [hscale, ContinuousLinearMap.toLinearMap_smul, LinearMap.range_smul _ _ hμ]
  have _ : FiniteDimensional ℂ (p.LocalCompletion ⧸ LinearMap.range
      ((μ • ContinuousLinearMap.id ℂ p.LocalCompletion - K_B :
        p.LocalCompletion →L[ℂ] p.LocalCompletion) : p.LocalCompletion →ₗ[ℂ] p.LocalCompletion)) :=
    (Submodule.quotEquivOfEq _ _ hrange_eq).finiteDimensional
  exact (quotientRangeSubSmulEquivOfFactorization hfac hμ).symm.finiteDimensional

/-- The cokernel $X / \mathrm{Im}(I - T)$ of a compact operator $T$ on a complete complex locally
convex Hausdorff space is finite-dimensional. -/
theorem IsCompactLCHSOp.finiteDimensional_quotient_range_one_sub {T : X →L[ℂ] X}
    (hT : IsCompactLCHSOp T) :
    FiniteDimensional ℂ
      (X ⧸ LinearMap.range ((ContinuousLinearMap.id ℂ X - T : X →L[ℂ] X) : X →ₗ[ℂ] X)) := by
  have h1 : (1 : ℂ) • ContinuousLinearMap.id ℂ X - T = ContinuousLinearMap.id ℂ X - T := by
    rw [one_smul]
  have hrange : LinearMap.range (((1 : ℂ) • ContinuousLinearMap.id ℂ X - T : X →L[ℂ] X) :
      X →ₗ[ℂ] X) =
      LinearMap.range ((ContinuousLinearMap.id ℂ X - T : X →L[ℂ] X) : X →ₗ[ℂ] X) := by
    rw [h1]
  have _ := hT.finiteDimensional_quotient_range_sub_smul one_ne_zero
  exact (Submodule.quotEquivOfEq _ _ hrange).finiteDimensional

/-- For $\mu \neq 0$, $\mathrm{codim}\,\mathrm{Im}(\mu I - T) = \dim \ker(\mu I - T)$ for a
compact operator $T$ on a complete complex locally convex Hausdorff space. -/
theorem IsCompactLCHSOp.finrank_quotient_range_sub_smul_eq_ker {T : X →L[ℂ] X}
    (hT : IsCompactLCHSOp T) {μ : ℂ} (hμ : μ ≠ 0) :
    Module.finrank ℂ
        (X ⧸ LinearMap.range ((μ • ContinuousLinearMap.id ℂ X - T : X →L[ℂ] X) : X →ₗ[ℂ] X)) =
      Module.finrank ℂ
        (LinearMap.ker ((μ • ContinuousLinearMap.id ℂ X - T : X →L[ℂ] X) : X →ₗ[ℂ] X)) := by
  obtain ⟨_, _, π, T₁, _, hfac, hK⟩ := exists_seminorm_banach_compact_factorization hT
  rw [(quotientRangeSubSmulEquivOfFactorization hfac hμ).finrank_eq,
    (kerSubSmulEquivOfFactorization hfac hμ).finrank_eq]
  exact finrank_quotient_range_sub_smul_eq_ker_banach hK hμ

/-- Fredholm index zero at $1$: $\mathrm{codim}\,\mathrm{Im}(I - T) = \dim \ker(I - T)$ for a
compact operator $T$ on a complete complex locally convex Hausdorff space. -/
theorem IsCompactLCHSOp.finrank_quotient_range_one_sub_eq_ker {T : X →L[ℂ] X}
    (hT : IsCompactLCHSOp T) :
    Module.finrank ℂ
        (X ⧸ LinearMap.range ((ContinuousLinearMap.id ℂ X - T : X →L[ℂ] X) : X →ₗ[ℂ] X)) =
      Module.finrank ℂ
        (LinearMap.ker ((ContinuousLinearMap.id ℂ X - T : X →L[ℂ] X) : X →ₗ[ℂ] X)) := by
  have h1 : (1 : ℂ) • ContinuousLinearMap.id ℂ X - T = ContinuousLinearMap.id ℂ X - T := by
    rw [one_smul]
  have hrange : LinearMap.range ((ContinuousLinearMap.id ℂ X - T : X →L[ℂ] X) : X →ₗ[ℂ] X) =
      LinearMap.range (((1 : ℂ) • ContinuousLinearMap.id ℂ X - T : X →L[ℂ] X) :
        X →ₗ[ℂ] X) := by
    rw [h1]
  have hker : LinearMap.ker ((ContinuousLinearMap.id ℂ X - T : X →L[ℂ] X) : X →ₗ[ℂ] X) =
      LinearMap.ker (((1 : ℂ) • ContinuousLinearMap.id ℂ X - T : X →L[ℂ] X) : X →ₗ[ℂ] X) := by
    rw [h1]
  rw [(Submodule.quotEquivOfEq _ _ hrange).finrank_eq,
    (LinearEquiv.ofEq _ _ hker).finrank_eq]
  exact hT.finrank_quotient_range_sub_smul_eq_ker one_ne_zero

end LCHSSpectral

end CompactLCHSOpSpectralTheory

/-! ## Albanese–Bonet–Ricker power-boundedness and uniform mean ergodicity criterion -/

section PowerBoundedCriterion

private lemma pow_succ_eq_comp_of_factorization {X B : Type*} [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [NormedAddCommGroup B] [NormedSpace ℂ B]
    {T : X →L[ℂ] X} {π : X →L[ℂ] B} {T₁ : B →L[ℂ] X} (hfac : T₁.comp π = T) (m : ℕ) :
    T ^ (m + 1) = T₁.comp (((π.comp T₁) ^ m).comp π) := by
  induction m with
  | zero =>
    rw [pow_zero, pow_one]
    ext x
    simp [← hfac]
  | succ k ih =>
    rw [pow_succ', ih, ContinuousLinearMap.mul_def]
    nth_rw 1 [← hfac]
    rw [pow_succ']
    ext x
    simp [ContinuousLinearMap.mul_def]

private lemma sum_Icc_pow_sub_nsmul_eq_of_factorization {X B : Type*} [AddCommGroup X]
    [Module ℂ X] [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul ℂ X]
    [NormedAddCommGroup B] [NormedSpace ℂ B] {T : X →L[ℂ] X} {π : X →L[ℂ] B}
    {T₁ : B →L[ℂ] X} (hfac : T₁.comp π = T) {P_B : B →L[ℂ] B}
    (hP_idem : IsIdempotentElem P_B) (hP_comm : Commute P_B (π.comp T₁))
    (hKP : (π.comp T₁) * P_B = P_B) {n : ℕ} (hn : 1 ≤ n) :
    ∑ m ∈ Finset.Icc 1 n, T ^ m - (n : ℂ) • (T₁.comp (P_B.comp π)) =
      T₁.comp (((1 - P_B) +
        ∑ j ∈ Finset.Icc 1 (n - 1), ((π.comp T₁) * (1 - P_B)) ^ j).comp π) := by
  let K_B : B →L[ℂ] B := π.comp T₁
  let S : B →L[ℂ] B := K_B * (1 - P_B)
  have hPK : P_B * K_B = P_B := by rw [Commute.eq hP_comm]; exact hKP
  have hPS : P_B * S = 0 := by
    calc P_B * (K_B * (1 - P_B)) = (P_B * K_B) * (1 - P_B) := by rw [mul_assoc]
      _ = P_B * (1 - P_B) := by rw [hPK]
      _ = P_B - P_B * P_B := by rw [mul_sub, mul_one]
      _ = 0 := by rw [hP_idem.eq, sub_self]
  have hSP : S * P_B = 0 := by
    calc K_B * (1 - P_B) * P_B = K_B * ((1 - P_B) * P_B) := by rw [mul_assoc]
      _ = K_B * (P_B - P_B * P_B) := by rw [sub_mul, one_mul]
      _ = 0 := by rw [hP_idem.eq, sub_self, mul_zero]
  have hK_eq : K_B = P_B + S := by
    calc K_B = K_B * P_B + K_B * (1 - P_B) := by rw [← mul_add, add_sub_cancel, mul_one]
      _ = P_B + S := by rw [hKP]
  have hK_pow : ∀ j : ℕ, 1 ≤ j → K_B ^ j = P_B + S ^ j := fun j hj ↦ by
    induction j, hj using Nat.le_induction with
    | base => simpa using hK_eq
    | succ k hk ih =>
      have hSkP : S ^ k * P_B = 0 := by
        obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
        rw [pow_add, pow_one, mul_assoc, hSP, mul_zero]
      calc K_B ^ (k + 1) = K_B ^ k * K_B := pow_succ K_B k
        _ = (P_B + S ^ k) * (P_B + S) := by rw [ih, ← hK_eq]
        _ = P_B * P_B + P_B * S + S ^ k * P_B + S ^ k * S := by
            rw [add_mul, mul_add, mul_add]; abel
        _ = P_B + S ^ (k + 1) := by rw [hP_idem.eq, hPS, hSkP, ← pow_succ, add_zero, add_zero]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hsum_split : ∑ m ∈ Finset.Icc 1 (k + 1), T ^ m =
      T ^ 1 + ∑ j ∈ Finset.Icc 1 k, T ^ (j + 1) := by
    have hsplit : Finset.Icc 1 (k + 1) = insert 1 (Finset.Icc 2 (k + 1)) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp), pow_one]
    congr 1
    refine Finset.sum_bij (fun j _ ↦ j - 1) (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ h ↦ ?_)
      (fun j hj ↦ ?_) (fun j hj ↦ ?_)
    · simp only [Finset.mem_Icc] at hj ⊢; omega
    · simp only [Finset.mem_Icc] at hj₁ hj₂; omega
    · simp only [Finset.mem_Icc] at hj
      exact ⟨j + 1, by simp only [Finset.mem_Icc]; omega, by omega⟩
    · simp only [Finset.mem_Icc] at hj
      rw [Nat.sub_add_cancel (by omega)]
  have hsum_rhs : T ^ 1 + ∑ j ∈ Finset.Icc 1 k, T ^ (j + 1) =
      T₁.comp ((P_B + (1 - P_B) +
        ∑ j ∈ Finset.Icc 1 k, (P_B + S ^ j)).comp π) := by
    nth_rw 1 [pow_one, ← hfac]
    have hterms : ∑ j ∈ Finset.Icc 1 k, T ^ (j + 1) =
        ∑ j ∈ Finset.Icc 1 k, T₁.comp ((P_B + S ^ j).comp π) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [pow_succ_eq_comp_of_factorization hfac, hK_pow j (Finset.mem_Icc.mp hj).1]
    rw [hterms, add_sub_cancel]
    ext x
    simp only [add_apply, sum_apply, ContinuousLinearMap.comp_apply,
      one_apply_eq_self, map_add, map_sum]
  rw [hsum_split, hsum_rhs]
  have hk_sub : k + 1 - 1 = k := Nat.add_sub_cancel k 1
  rw [hk_sub]
  have hsum_P : ∑ _j ∈ Finset.Icc 1 k, P_B = (k : ℂ) • P_B := by
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, Nat.cast_smul_eq_nsmul]
  have hsum_split2 : P_B + (1 - P_B) + ∑ j ∈ Finset.Icc 1 k, (P_B + S ^ j) =
      ((k + 1 : ℕ) : ℂ) • P_B + ((1 - P_B) + ∑ j ∈ Finset.Icc 1 k, S ^ j) := by
    rw [Finset.sum_add_distrib, hsum_P, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
    abel
  rw [hsum_split2]
  ext x
  simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply, add_apply,
    map_add, map_smul]
  abel

/-- **Albanese–Bonet–Ricker criterion** on complete complex locally convex Hausdorff spaces:
if $T \in \mathcal{L}(X)$ is compact, $1 \in \sigma(T; X)$, $\sigma(T; X) \setminus \{1\} \subseteq
\overline{B(0, \delta)}$ for some $\delta \in (0, 1)$, and
$\ker(I - T) \cap \mathrm{Im}(I - T) = \{0\}$, then $T$ is power bounded and uniformly mean
ergodic. -/
theorem IsCompactLCHSOp.isPowerBounded_and_isUniformlyMeanErgodic
    {X : Type*} [AddCommGroup X] [Module ℂ X] [Module ℝ X] [IsScalarTower ℝ ℂ X]
    [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul ℂ X] [LocallyConvexSpace ℝ X]
    [T2Space X] [CompleteSpace X] {T : X →L[ℂ] X} (hT : IsCompactLCHSOp T)
    (h1 : (1 : ℂ) ∈ lchsSpectrum T)
    (hspec : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ lchsSpectrum T \ {1} ⊆ Metric.closedBall 0 δ)
    (hdisj : Disjoint
      (LinearMap.ker ((ContinuousLinearMap.id ℂ X - T : X →L[ℂ] X) : X →ₗ[ℂ] X))
      (LinearMap.range ((ContinuousLinearMap.id ℂ X - T : X →L[ℂ] X) : X →ₗ[ℂ] X))) :
    IsPowerBounded T ∧ IsUniformlyMeanErgodic T := by
  obtain ⟨δ, hδ0, hδ1, hspec_sub⟩ := hspec
  obtain ⟨p, hp_cont, π, T₁, hπ, hfac, hK⟩ := exists_seminorm_banach_compact_factorization hT
  let B := p.LocalCompletion
  let K_B : B →L[ℂ] B := π.comp T₁
  have h1_B : (1 : ℂ) ∈ spectrum ℂ K_B :=
    (mem_lchsSpectrum_iff_of_factorization hfac one_ne_zero).mp h1
  have hnt : Nontrivial (B →L[ℂ] B) := by
    rw [← not_subsingleton_iff_nontrivial]
    intro hsub
    exact h1_B (isUnit_of_subsingleton _)
  have hdisj_B : Disjoint
      (LinearMap.ker ((1 - K_B : B →L[ℂ] B) : B →ₗ[ℂ] B))
      (LinearMap.range ((1 - K_B : B →L[ℂ] B) : B →ₗ[ℂ] B)) := by
    rw [Submodule.disjoint_def]
    rintro y hy_ker ⟨u, hu⟩
    have hy_fix : π (T₁ y) = y := by
      have h0 : (1 - K_B) y = 0 := hy_ker
      rw [sub_apply, one_apply_eq_self, sub_eq_zero] at h0
      exact h0.symm
    have hT1_ker : T₁ y ∈
        LinearMap.ker ((ContinuousLinearMap.id ℂ X - T : X →L[ℂ] X) : X →ₗ[ℂ] X) := by
      change T₁ y - T (T₁ y) = 0
      rw [← hfac, ContinuousLinearMap.comp_apply, hy_fix, sub_self]
    have hT1_range : T₁ y ∈
        LinearMap.range ((ContinuousLinearMap.id ℂ X - T : X →L[ℂ] X) : X →ₗ[ℂ] X) := by
      refine ⟨T₁ u, ?_⟩
      change T₁ u - T (T₁ u) = T₁ y
      rw [← hfac, ContinuousLinearMap.comp_apply, ← map_sub]
      exact congrArg T₁ hu
    have hT1_zero : T₁ y = 0 := by simpa using hdisj.le_bot ⟨hT1_ker, hT1_range⟩
    rw [← hy_fix, hT1_zero, map_zero]
  obtain ⟨pIdx, P_B, hP_idem, hP_comm, hP_eq⟩ :=
    hK.exists_projection_ker_range_pow_sub_smul (μ := (1 : ℂ)) one_ne_zero
  let f_B : B →ₗ[ℂ] B := (K_B - 1 : B →L[ℂ] B)
  have hf_ker : LinearMap.ker f_B = LinearMap.ker ((1 - K_B : B →L[ℂ] B) : B →ₗ[ℂ] B) := by
    have hneg : f_B = -((1 - K_B : B →L[ℂ] B) : B →ₗ[ℂ] B) := by ext y; simp [f_B]
    rw [hneg, LinearMap.ker_neg]
  have hf_range : LinearMap.range f_B = LinearMap.range ((1 - K_B : B →L[ℂ] B) : B →ₗ[ℂ] B) := by
    have hneg : f_B = -((1 - K_B : B →L[ℂ] B) : B →ₗ[ℂ] B) := by ext y; simp [f_B]
    rw [hneg, LinearMap.range_neg]
  have hdisj_f : Disjoint (LinearMap.ker f_B) (LinearMap.range f_B) := by
    rw [hf_ker, hf_range]; exact hdisj_B
  have hker_pow : ∀ n : ℕ, 1 ≤ n → LinearMap.ker (f_B ^ n) = LinearMap.ker f_B := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      refine le_antisymm ?_ ?_
      · intro x hx
        have hfx : (f_B ^ k) x ∈ LinearMap.ker f_B ⊓ LinearMap.range f_B := by
          refine ⟨?_, ?_⟩
          · change f_B ((f_B ^ k) x) = 0
            rw [← mul_apply_eq_comp, ← pow_succ']
            exact hx
          · obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le hk
            refine ⟨(f_B ^ k') x, ?_⟩
            rw [pow_add, pow_one, mul_apply_eq_comp]
        rw [hdisj_f.eq_bot, Submodule.mem_bot] at hfx
        exact ih ▸ hfx
      · intro x hx
        rw [LinearMap.mem_ker, pow_succ, mul_apply_eq_comp, LinearMap.mem_ker.mp hx, map_zero]
  let mIdx : ℕ := max pIdx 1
  have hm_eq := hP_eq mIdx (le_max_left pIdx 1)
  have hm1_eq := hP_eq (mIdx + 1) (Nat.le_succ_of_le (le_max_left pIdx 1))
  simp only [one_smul] at hm_eq hm1_eq
  have hP_range : P_B.range = LinearMap.ker ((1 - K_B : B →L[ℂ] B) : B →ₗ[ℂ] B) := by
    rw [hm_eq.1, ← hf_ker]
    exact hker_pow mIdx (le_max_right pIdx 1)
  have hP_ker : P_B.ker = LinearMap.range ((1 - K_B : B →L[ℂ] B) : B →ₗ[ℂ] B) := by
    rw [← hf_range, hm_eq.2]
    refine le_antisymm ?_ ?_
    · obtain ⟨k', hk'⟩ := Nat.exists_eq_add_of_le (le_max_right pIdx 1)
      have hm_eq' : mIdx = 1 + k' := hk'
      change LinearMap.range (f_B ^ mIdx) ≤ LinearMap.range f_B
      rw [hm_eq', pow_add, pow_one]
      exact LinearMap.range_comp_le_range _ _
    · rintro _ ⟨x, rfl⟩
      have hx_split : x = P_B x + (x - P_B x) := (add_sub_cancel _ _).symm
      have hP_in_ker : P_B x ∈ LinearMap.ker f_B := by
        rw [hf_ker, ← hP_range]
        exact LinearMap.mem_range_self (P_B : B →ₗ[ℂ] B) x
      have hsub_in_range : x - P_B x ∈ LinearMap.range (f_B ^ mIdx) := by
        rw [← hm_eq.2]
        change (P_B : B →ₗ[ℂ] B) (x - P_B x) = 0
        rw [map_sub]
        change P_B x - (P_B * P_B) x = 0
        rw [hP_idem.eq, sub_self]
      rw [hx_split, map_add, LinearMap.mem_ker.mp hP_in_ker, zero_add]
      obtain ⟨u, hu⟩ := hsub_in_range
      have hmem1 : f_B (x - P_B x) ∈ LinearMap.range (f_B ^ (mIdx + 1)) :=
        ⟨u, by rw [← hu, pow_succ', mul_apply_eq_comp]⟩
      change f_B (x - P_B x) ∈ LinearMap.range (((K_B - 1 : B →L[ℂ] B) : B →ₗ[ℂ] B) ^ mIdx)
      rw [← hm_eq.2, hm1_eq.2]
      exact hmem1
  have hKP : K_B * P_B = P_B := by
    ext y
    have hy : P_B y ∈ LinearMap.ker ((1 - K_B : B →L[ℂ] B) : B →ₗ[ℂ] B) :=
      hP_range ▸ LinearMap.mem_range_self (P_B : B →ₗ[ℂ] B) y
    rw [LinearMap.mem_ker] at hy
    change K_B (P_B y) = P_B y
    exact (sub_eq_zero.mp hy).symm
  have hPK : P_B * K_B = P_B := by rw [Commute.eq hP_comm]; exact hKP
  let S : B →L[ℂ] B := K_B * (1 - P_B)
  have hPS : P_B * S = 0 := by
    calc P_B * (K_B * (1 - P_B)) = (P_B * K_B) * (1 - P_B) := by rw [mul_assoc]
      _ = P_B * (1 - P_B) := by rw [hPK]
      _ = P_B - P_B * P_B := by rw [mul_sub, mul_one]
      _ = 0 := by rw [hP_idem.eq, sub_self]
  have hS_spec : spectrum ℂ S ⊆ Metric.closedBall 0 δ := by
    intro μ hμ
    by_cases hμ0 : μ = 0
    · simpa [hμ0] using hδ0.le
    · have hS_comp : IsCompactOperator S := hK.mul_right (1 - P_B)
      have heig : Module.End.HasEigenvalue (S : Module.End ℂ B) μ :=
        (hS_comp.hasEigenvalue_iff_mem_spectrum hμ0).mpr hμ
      obtain ⟨y, hy⟩ := heig.exists_hasEigenvector
      have hy0 : y ≠ 0 := hy.2
      have hSy : S y = μ • y := hy.apply_eq_smul
      have hPy : P_B y = 0 := by
        have h0 : P_B (S y) = 0 := by
          rw [← mul_apply_eq_comp, hPS, zero_apply]
        rw [hSy, map_smul] at h0
        exact (smul_eq_zero.mp h0).resolve_left hμ0
      have hKy : K_B y = μ • y := by
        calc K_B y = K_B (y - P_B y) := by rw [hPy, sub_zero]
          _ = S y := rfl
          _ = μ • y := hSy
      have hμ_K : μ ∈ spectrum ℂ K_B := by
        rw [ContinuousLinearMap.spectrum_eq]
        exact (Module.End.hasEigenvalue_of_hasEigenvector ⟨by
          rw [Module.End.mem_eigenspace_iff]; exact hKy, hy0⟩).mem_spectrum
      have hμ_ne1 : μ ≠ 1 := by
        rintro rfl
        have hy_range : y ∈ P_B.range := hP_range ▸ (by
          change (1 - K_B) y = 0; rw [sub_apply, one_apply_eq_self, hKy, one_smul, sub_self])
        obtain ⟨u, hu⟩ := hy_range
        have hPy_eq : P_B y = y := by
          rw [← hu]
          exact DFunLike.congr_fun hP_idem.eq u
        exact hy0 (hPy_eq.symm.trans hPy)
      exact hspec_sub ⟨(mem_lchsSpectrum_iff_of_factorization hfac hμ0).mpr hμ_K, hμ_ne1⟩
  let r : ℝ := (δ + 1) / 2
  have hr_pos : 0 < r := by positivity
  have hr_lt1 : r < 1 := by dsimp only [r]; linarith
  have hδ_lt_r : δ < r := by dsimp only [r]; linarith
  let r_nn : ℝ≥0 := ⟨r, hr_pos.le⟩
  have hrad_lt : spectralRadius ℂ S < r_nn :=
    spectrum.spectralRadius_lt_of_forall_lt S fun z hz ↦ by
      have hz_le : ‖z‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_zero_right] using hS_spec hz
      exact NNReal.coe_lt_coe.mp (hz_le.trans_lt hδ_lt_r)
  have hgelf_lt : gelfandRadius S < r := by
    have hr_eq : (r_nn : ENNReal) = ENNReal.ofReal r := ENNReal.ofReal_coe_nnreal.symm
    rw [spectrum.spectralRadius_eq_gelfandRadius, hr_eq] at hrad_lt
    exact (ENNReal.ofReal_lt_ofReal_iff hr_pos).mp hrad_lt
  obtain ⟨C, hC_pos, hS_pow⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt S hgelf_lt
  have hK_pow : ∀ j : ℕ, 1 ≤ j → K_B ^ j = P_B + S ^ j := fun j hj ↦ by
    have hSP : S * P_B = 0 := by
      calc K_B * (1 - P_B) * P_B = K_B * ((1 - P_B) * P_B) := by rw [mul_assoc]
        _ = K_B * (P_B - P_B * P_B) := by rw [sub_mul, one_mul]
        _ = 0 := by rw [hP_idem.eq, sub_self, mul_zero]
    have hK_eq : K_B = P_B + S := by
      calc K_B = K_B * P_B + K_B * (1 - P_B) := by rw [← mul_add, add_sub_cancel, mul_one]
        _ = P_B + S := by rw [hKP]
    induction j, hj using Nat.le_induction with
    | base => simpa using hK_eq
    | succ k hk ih =>
      have hSkP : S ^ k * P_B = 0 := by
        obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
        rw [pow_add, pow_one, mul_assoc, hSP, mul_zero]
      calc K_B ^ (k + 1) = K_B ^ k * K_B := pow_succ K_B k
        _ = (P_B + S ^ k) * (P_B + S) := by rw [ih, ← hK_eq]
        _ = P_B * P_B + P_B * S + S ^ k * P_B + S ^ k * S := by
            rw [add_mul, mul_add, mul_add]; abel
        _ = P_B + S ^ (k + 1) := by rw [hP_idem.eq, hPS, hSkP, ← pow_succ, add_zero, add_zero]
  let M : ℝ := max 1 (‖P_B‖ + C)
  have hM_pos : 0 < M := by positivity
  have hK_bound : ∀ m : ℕ, ‖K_B ^ m‖ ≤ M := fun m ↦ by
    rcases m with _ | k
    · rw [pow_zero]
      exact ContinuousLinearMap.norm_id_le.trans (le_max_left 1 _)
    · rw [hK_pow (k + 1) (Nat.succ_pos k)]
      have hSn : ‖S ^ (k + 1)‖ ≤ C :=
        (hS_pow (k + 1)).trans (mul_le_of_le_one_right hC_pos.le
          (pow_le_one₀ hr_pos.le hr_lt1.le))
      exact ((norm_add_le _ _).trans (add_le_add_right hSn ‖P_B‖)).trans
        (le_max_right 1 _)
  have hPB_bound : IsPowerBounded T := by
    rw [isPowerBounded_iff_nhds_zero]
    intro U hU
    have hT₁_pre : T₁ ⁻¹' U ∈ 𝓝 (0 : B) :=
      T₁.continuous.continuousAt.preimage_mem_nhds (by simpa using hU)
    obtain ⟨ε, hε_pos, hεU⟩ := Metric.mem_nhds_iff.mp hT₁_pre
    refine ⟨U ∩ p.ball 0 (ε / M), inter_mem hU (p.ball_mem_nhds hp_cont (div_pos hε_pos hM_pos)),
      fun n _ ⟨x, hx, hx_eq⟩ ↦ hx_eq ▸ ?_⟩
    rcases n with _ | m
    · simpa using hx.1
    · rw [pow_succ_eq_comp_of_factorization hfac m, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply]
      refine hεU ?_
      rw [Metric.mem_ball, dist_zero_right]
      have hpx : ‖π x‖ < ε / M := by
        rw [hπ x, p.norm_toLocalCompletion]
        simpa [Seminorm.mem_ball_zero] using hx.2
      calc ‖(K_B ^ m) (π x)‖ ≤ ‖K_B ^ m‖ * ‖π x‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ M * ‖π x‖ := mul_le_mul_of_nonneg_right (hK_bound m) (norm_nonneg _)
        _ < M * (ε / M) := mul_lt_mul_of_pos_left hpx hM_pos
        _ = ε := mul_div_cancel₀ ε hM_pos.ne'
  have hUME : IsUniformlyMeanErgodic T := by
    let P_X : X →L[ℂ] X := T₁.comp (P_B.comp π)
    refine ⟨P_X, ?_⟩
    rw [← tendsto_sub_nhds_zero_iff, ContinuousLinearMap.hasBasis_nhds_zero.tendsto_right_iff]
    rintro ⟨A, U⟩ ⟨hA, hU⟩
    have hT₁_pre : T₁ ⁻¹' U ∈ 𝓝 (0 : B) :=
      T₁.continuous.continuousAt.preimage_mem_nhds (by simpa using hU)
    obtain ⟨ε, hε_pos, hεU⟩ := Metric.mem_nhds_iff.mp hT₁_pre
    obtain ⟨R, hR⟩ :=
      isBounded_iff_forall_norm_le.1 ((NormedSpace.isVonNBounded_iff ℂ).1 (hA.image π))
    let R₀ : ℝ := max R 0
    have hR₀ : 0 ≤ R₀ := le_max_right R 0
    let K₀ : ℝ := ‖1 - P_B‖ + C * (1 - r)⁻¹
    have hK₀ : 0 ≤ K₀ := by
      have h1r : 0 < 1 - r := sub_pos.mpr hr_lt1
      positivity
    obtain ⟨N, hN⟩ := exists_nat_gt ((K₀ * R₀ + 1) / ε)
    refine eventually_atTop.mpr ⟨max N 1, fun n hn x hxA ↦ ?_⟩
    have hn1 : 1 ≤ n := (le_max_right N 1).trans hn
    have hnN : N ≤ n := (le_max_left N 1).trans hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    let Q : B →L[ℂ] B := (1 - P_B) + ∑ j ∈ Finset.Icc 1 (n - 1), S ^ j
    have hQ_norm : ‖Q‖ ≤ K₀ := by
      have hgeom : ∑ j ∈ Finset.Icc 1 (n - 1), r ^ j ≤ (1 - r)⁻¹ := by
        calc ∑ j ∈ Finset.Icc 1 (n - 1), r ^ j
            ≤ ∑ j ∈ Finset.range n, r ^ j := by
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ pow_nonneg hr_pos.le _)
              intro j hj
              rw [Finset.mem_Icc] at hj
              rw [Finset.mem_range]
              omega
          _ = (1 - r ^ n) / (1 - r) := by
              rw [geom_sum_eq hr_lt1.ne n, ← neg_div_neg_eq, neg_sub, neg_sub]
          _ ≤ 1 / (1 - r) := by
              refine div_le_div_of_nonneg_right ?_ (sub_pos.mpr hr_lt1).le
              linarith [pow_nonneg hr_pos.le n]
          _ = (1 - r)⁻¹ := one_div (1 - r)
      calc ‖Q‖ ≤ ‖1 - P_B‖ + ‖∑ j ∈ Finset.Icc 1 (n - 1), S ^ j‖ := norm_add_le _ _
        _ ≤ ‖1 - P_B‖ + ∑ j ∈ Finset.Icc 1 (n - 1), ‖S ^ j‖ := by gcongr; exact norm_sum_le _ _
        _ ≤ ‖1 - P_B‖ + ∑ j ∈ Finset.Icc 1 (n - 1), C * r ^ j := by
            gcongr with j; exact hS_pow j
        _ = ‖1 - P_B‖ + C * ∑ j ∈ Finset.Icc 1 (n - 1), r ^ j := by rw [← Finset.mul_sum]
        _ ≤ ‖1 - P_B‖ + C * (1 - r)⁻¹ := by gcongr
    have hdiff_eq : cesaroMeanOp T n - P_X = (n : ℂ)⁻¹ • T₁.comp (Q.comp π) := by
      have hsum_id := sum_Icc_pow_sub_nsmul_eq_of_factorization hfac hP_idem hP_comm hKP hn1
      rw [cesaroMeanOp_def]
      calc (n : ℂ)⁻¹ • ∑ m ∈ Finset.Icc 1 n, T ^ m - P_X
          = (n : ℂ)⁻¹ • (∑ m ∈ Finset.Icc 1 n, T ^ m - (n : ℂ) • P_X) := by
            rw [smul_sub, smul_smul, inv_mul_cancel₀ hn_ne, one_smul]
        _ = (n : ℂ)⁻¹ • T₁.comp (Q.comp π) := by rw [hsum_id]
    rw [hdiff_eq, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ← map_smul]
    refine hεU ?_
    rw [Metric.mem_ball, dist_zero_right, norm_smul, norm_inv, Complex.norm_natCast]
    have hπx : ‖π x‖ ≤ R₀ := (hR _ (Set.mem_image_of_mem _ hxA)).trans (le_max_left R 0)
    have hQx : ‖Q (π x)‖ ≤ K₀ * R₀ :=
      (ContinuousLinearMap.le_opNorm Q (π x)).trans
        (mul_le_mul hQ_norm hπx (norm_nonneg _) hK₀)
    have hlt : K₀ * R₀ < (n : ℝ) * ε := by
      have h1 : (K₀ * R₀ + 1) / ε < (n : ℝ) := hN.trans_le (Nat.cast_le.mpr hnN)
      linarith [(div_lt_iff₀ hε_pos).mp h1]
    calc (n : ℝ)⁻¹ * ‖Q (π x)‖ ≤ (n : ℝ)⁻¹ * (K₀ * R₀) :=
          mul_le_mul_of_nonneg_left hQx (inv_nonneg.mpr hn_pos.le)
      _ < (n : ℝ)⁻¹ * ((n : ℝ) * ε) := mul_lt_mul_of_pos_left hlt (inv_pos.mpr hn_pos)
      _ = ε := by field_simp [hn_pos.ne']
  exact ⟨hPB_bound, hUME⟩

/-- **Albanese–Bonet–Ricker criterion on complete `(LB)`-spaces**: if $X = \mathrm{ind}_k E_k$ is a
complete countable `(LB)`-space and $T \in \mathcal{L}(X)$ is compact with $1 \in \sigma(T; X)$,
$\sigma(T; X) \setminus \{1\} \subseteq \overline{B(0, \delta)}$ for some $\delta \in (0, 1)$, and
$\ker(I - T) \cap \mathrm{Im}(I - T) = \{0\}$, then $T$ is power bounded and uniformly mean
ergodic. -/
theorem IsLBSystem.compact_isPowerBounded_and_isUniformlyMeanErgodic
    {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, NormedSpace ℂ (E n)]
    [∀ n, CompleteSpace (E n)] {X : Type*} [AddCommGroup X] [Module ℂ X] [Module ℝ X]
    [IsScalarTower ℝ ℂ X] [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul ℂ X]
    [CompleteSpace X] {ι : ∀ n, E n →L[ℂ] X} {bond : ∀ n, E n →L[ℂ] E (n + 1)}
    (hX : IsLBSystem E ι bond) {T : X →L[ℂ] X} (hT : IsCompactLCHSOp T)
    (h1 : (1 : ℂ) ∈ lchsSpectrum T)
    (hspec : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ lchsSpectrum T \ {1} ⊆ Metric.closedBall 0 δ)
    (hdisj : Disjoint
      (LinearMap.ker ((ContinuousLinearMap.id ℂ X - T : X →L[ℂ] X) : X →ₗ[ℂ] X))
      (LinearMap.range ((ContinuousLinearMap.id ℂ X - T : X →L[ℂ] X) : X →ₗ[ℂ] X))) :
    IsPowerBounded T ∧ IsUniformlyMeanErgodic T := by
  have _ : LocallyConvexSpace ℝ X := hX.locallyConvexSpace_real
  have _ : T2Space X := hX.t2Space
  exact hT.isPowerBounded_and_isUniformlyMeanErgodic h1 hspec hdisj

end PowerBoundedCriterion

end Papers.arxiv_2409_11371
