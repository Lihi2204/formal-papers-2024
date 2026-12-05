module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Basquens, Antonio Lasanta, Emanuel
   Mompó, Valle Varo, Eduardo J. S. Villaseñor, "Spacetime symmetries and geometric diffusion",
   arXiv:2403.12270 (v1), https://arxiv.org/abs/2403.12270, DOI:
   https://doi.org/10.1088/1751-8121/ad5a57. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_12270.FrameBundleDiffusion
public import Papers.arxiv_2403_12270.FrameBundleChartCalculus
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Pullback

import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Christoffel

/-!
# Commutation of Complete Lifts and Symmetric Fokker–Planck Solutions on `SO⁺(M)`

This module formalizes Proposition 3, Corollary 4, and Proposition 5 of Section 2.3
(`\label{lemma:commutation}` through `\label{fp_om_symmetry}`) of Basquens, Lasanta, Mompó,
Varo, and Villaseñor (`arXiv:2403.12270v1`, *Spacetime symmetries and geometric diffusion*):

1. **Proposition 3 (`\label{lemma:commutation}`)**:
   Commutation `[V_i, ξ^c] = 0` (`commutator_boostVec_killingCompleteLift`),
   `[V_{ij}, ξ^c] = 0` (`commutator_rotationVec_killingCompleteLift`), and `[H_I, ξ^c] = 0`
   (`commutator_frameBasicBasisVec_killingCompleteLift`) for every Killing vector field `ξ`,
   proved from `𝓛_ξ g = 0 ⇒ 𝓛_ξ Γ = 0`.
2. **Corollary 4 (`\label{corollary}`)**:
   Commutation of `ξ^c` with second-order operators `λ(X_{IJ})²`, `V_i²`, `V_{ij}²`
   (`commutator_killingCompleteLift_fundamentalSq`), and the quadratic Casimir operator `𝒞`
   (`commutator_killingCompleteLift_casimir`).
3. **Proposition 5 (`\label{fpsymm}`, `\label{fp_om_symmetry}`)**:
   Characterization of symmetric Fokker–Planck solutions (`IsSymmetricFrameFPSolution`) and
   proof that `𝓛_{ξ^c}` preserves both the frame Fokker–Planck equation
   (`preserves_frameFokkerPlanck_of_symmetric`) and the Casimir equation
   (`preserves_frameCasimirEq_of_symmetric`).

## Main declarations

* `Papers.«arxiv-2403.12270».chartFrameBracket_basic_killingCompleteLift`,
  `Papers.«arxiv-2403.12270».commutator_boostVec_killingCompleteLift`,
  `Papers.«arxiv-2403.12270».commutator_rotationVec_killingCompleteLift`,
  `Papers.«arxiv-2403.12270».commutator_frameBasicBasisVec_killingCompleteLift`
* `Papers.«arxiv-2403.12270».commutator_killingCompleteLift_fundamentalSq`,
  `Papers.«arxiv-2403.12270».commutator_killingCompleteLift_casimir`
* `Papers.«arxiv-2403.12270».IsSymmetricFrameFPSolution`,
  `Papers.«arxiv-2403.12270».preserves_frameFokkerPlanck_of_symmetric`,
  `Papers.«arxiv-2403.12270».preserves_frameCasimirEq_of_symmetric`

## Source correspondence

* `main.tex` (`arXiv:2403.12270v1`, Section 2.3):
  - Proposition 3 (`\label{lemma:commutation}`): `commutator_boostVec_killingCompleteLift`,
    `commutator_rotationVec_killingCompleteLift`,
    `commutator_frameBasicBasisVec_killingCompleteLift`.
  - Corollary 4 (`\label{corollary}`): `commutator_killingCompleteLift_fundamentalSq`,
    `commutator_killingCompleteLift_casimir`.
  - Proposition 5 (`\label{fpsymm}`, `\label{fp_om_symmetry}`): `IsSymmetricFrameFPSolution`,
    `preserves_frameFokkerPlanck_of_symmetric`, `preserves_frameCasimirEq_of_symmetric`.
-/

public section

noncomputable section

open Bundle CovariantDerivative Filter Function Manifold Metric MulOpposite Set Topology
open TauCeti TauCeti.Manifold
open scoped BigOperators ContDiff Manifold Matrix

namespace Papers.arxiv_2403_12270

section FrameBundleSymmetries

variable {n : ℕ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
  {hg : IsLorentzianMetric n g} {τ_or : TimeOrientation g}
  {o : TauCeti.Manifold.Orientation I M (Fin (1 + n))}

/-- **Horizontal Lie bracket vanishing (`[H_v, ξ^c] = 0`, Proposition 3
`\label{lemma:commutation}`)**:
In local frame coordinates around `x₀`, the Lie bracket of the basic horizontal vector field `H_v`
and the complete lift `ξ^c` of a smooth Killing vector field `ξ` vanishes identically at every
interior chart point. -/
theorem chartFrameBracket_basic_killingCompleteLift
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {ξ : ∀ x : M, TangentSpace I x}
    (hξ_kill : g.IsKillingField g.leviCivitaConnection ξ)
    (hξ_smooth : CMDiff ∞ (T% ξ))
    (x₀ : M) (v : Fin (1 + n) → ℝ)
    {q : FrameChartSpace n E}
    (hz : q.1 ∈ (extChartAt I x₀).target)
    (hint : q.1 ∈ interior (Set.range I)) :
    chartFrameBracket (chartBasicVec g x₀ v) (chartKillingCompleteLiftVec g x₀ ξ) q = 0 := by
  have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  set ψ₀ := extChartAt I x₀
  set e₀ := trivializationAt E (TangentSpace I) x₀
  set z₀ := q.1
  set Φ₀ := q.2
  have htarget_nhds : ψ₀.target ∈ 𝓝 z₀ := by
    rw [← nhdsWithin_eq_nhds.2 (mem_interior_iff_mem_nhds.1 hint)]
    exact extChartAt_target_mem_nhdsWithin_of_mem hz
  have hU_nhds : ψ₀.target ∩ interior (Set.range I) ∈ 𝓝 z₀ :=
    Filter.inter_mem htarget_nhds (isOpen_interior.mem_nhds hint)
  have hX_cd := contDiffAt_chartKillingCoord hξ_smooth x₀ hz hint
  have hL_cd := contDiffAt_chartKillingEndo g hξ_smooth x₀ hz hint
  have hΓ_cd := contDiffAt_chartChristoffelMap g x₀ hz hint
  have hL_z₀ : chartKillingEndo g x₀ ξ z₀ = fderiv ℝ (chartKillingCoord x₀ ξ) z₀ :=
    chartKillingEndo_eq_fderiv_chartKillingCoord g x₀ ξ hz hint
      ((hξ_smooth (ψ₀.symm z₀)).mdifferentiableAt (by simp))
  have hG_cd : ContDiffAt ℝ ∞ (g.chartMetric x₀) z₀ :=
    (g.contDiffOn_chartMetric x₀ z₀ hz).contDiffAt htarget_nhds
  have hX_diff : DifferentiableAt ℝ (chartKillingCoord x₀ ξ) z₀ := hX_cd.differentiableAt (by simp)
  have hL_diff : DifferentiableAt ℝ (chartKillingEndo g x₀ ξ) z₀ := hL_cd.differentiableAt (by simp)
  have hΓ_diff : DifferentiableAt ℝ (chartChristoffelMap g x₀) z₀ :=
    hΓ_cd.differentiableAt (by simp)
  let Bq := chartBasicVec g x₀ v q
  let Kq := chartKillingCompleteLiftVec g x₀ ξ q
  have hK_fst := hX_diff.hasFDerivAt.comp q (hasFDerivAt_fst (𝕜 := ℝ) (p := q))
  have hK_snd := (hL_diff.hasFDerivAt.comp q (hasFDerivAt_fst (𝕜 := ℝ) (p := q))).clm_comp
    (hasFDerivAt_snd (𝕜 := ℝ) (p := q))
  have hK_fderiv := (hK_fst.prodMk hK_snd).fderiv
  let eval_v : ((Fin (1 + n) → ℝ) →L[ℝ] E) →L[ℝ] E :=
    ContinuousLinearMap.apply ℝ E v
  have hB_fst := eval_v.hasFDerivAt.comp q (hasFDerivAt_snd (𝕜 := ℝ) (p := q))
  have hΓ_fst := (hΓ_diff.hasFDerivAt.comp q (hasFDerivAt_fst (𝕜 := ℝ) (p := q))).clm_apply hB_fst
  have hB_snd_pos := hΓ_fst.clm_comp (hasFDerivAt_snd (𝕜 := ℝ) (p := q))
  have hB_fderiv := (hB_fst.prodMk hB_snd_pos.neg).fderiv
  rw [chartFrameBracket_def, chartKillingCompleteLiftVec_def, chartBasicVec_def]
  dsimp only [Function.comp_apply, Pi.neg_apply] at hK_fderiv hB_fderiv
  change (fderiv ℝ (fun x ↦ (chartKillingCoord x₀ ξ x.1, (chartKillingEndo g x₀ ξ x.1).comp x.2)) q)
      Bq -
    (fderiv ℝ (fun x ↦ (eval_v x.2, -((chartChristoffelMap g x₀ x.1 (eval_v x.2)).comp x.2))) q)
      Kq = 0
  rw [hK_fderiv, hB_fderiv]
  refine Prod.ext ?_ (ContinuousLinearMap.ext fun w ↦ ?_)
  · simp [Bq, Kq, chartBasicVec_def, chartKillingCompleteLiftVec_def, eval_v, ← hL_z₀, z₀]
  · let X₀ := chartKillingCoord x₀ ξ z₀
    let L₀ := chartKillingEndo g x₀ ξ z₀
    let Γ₀ := chartChristoffelMap g x₀ z₀
    let y_E := Φ₀ v
    let u_E := Φ₀ w
    have hcoeff_eq :
        (fderiv ℝ (chartKillingEndo g x₀ ξ) z₀ y_E) u_E +
          (fderiv ℝ (chartChristoffelMap g x₀) z₀ X₀) y_E u_E +
          Γ₀ (L₀ y_E) u_E + Γ₀ y_E (L₀ u_E) - L₀ (Γ₀ y_E u_E) = 0 := by
      have hkill_id : ∀ (a b : E), ∀ᶠ z in 𝓝 z₀,
          fderiv ℝ (g.chartMetric x₀) z (chartKillingCoord x₀ ξ z) a b +
            g.chartMetric x₀ z (chartKillingEndo g x₀ ξ z a) b +
            g.chartMetric x₀ z a (chartKillingEndo g x₀ ξ z b) = 0 := by
        intro a b
        filter_upwards [hU_nhds] with z ⟨hz', hint'⟩
        exact chartKilling_lieDeriv_chartMetric g hξ_kill x₀ hz' hint' a b
      have hdG_cd : ContDiffAt ℝ ∞ (fderiv ℝ (g.chartMetric x₀)) z₀ :=
        hG_cd.fderiv_right (m := ∞) le_rfl
      have hderiv_kill : ∀ (d a b : E),
          fderiv ℝ (fderiv ℝ (g.chartMetric x₀)) z₀ d X₀ a b +
            fderiv ℝ (g.chartMetric x₀) z₀ (L₀ d) a b +
            fderiv ℝ (g.chartMetric x₀) z₀ d (L₀ a) b +
            g.chartMetric x₀ z₀ (fderiv ℝ (chartKillingEndo g x₀ ξ) z₀ d a) b +
            fderiv ℝ (g.chartMetric x₀) z₀ d a (L₀ b) +
            g.chartMetric x₀ z₀ a (fderiv ℝ (chartKillingEndo g x₀ ξ) z₀ d b) = 0 := by
        intro d a b
        have h1 := (((hdG_cd.differentiableAt (by simp)).hasFDerivAt.clm_apply
          hX_diff.hasFDerivAt).clm_apply (hasFDerivAt_const a z₀)).clm_apply
          (hasFDerivAt_const b z₀)
        have h2 := (((hG_cd.differentiableAt (by simp)).hasFDerivAt.clm_apply
          (hL_diff.hasFDerivAt.clm_apply (hasFDerivAt_const a z₀))).clm_apply
          (hasFDerivAt_const b z₀))
        have h3 := (((hG_cd.differentiableAt (by simp)).hasFDerivAt.clm_apply
          (hasFDerivAt_const a z₀)).clm_apply
          (hL_diff.hasFDerivAt.clm_apply (hasFDerivAt_const b z₀)))
        have hsum0 : fderiv ℝ (fun z ↦
            fderiv ℝ (g.chartMetric x₀) z (chartKillingCoord x₀ ξ z) a b +
              g.chartMetric x₀ z (chartKillingEndo g x₀ ξ z a) b +
              g.chartMetric x₀ z a (chartKillingEndo g x₀ ξ z b)) z₀ d = 0 := by
          rw [Filter.EventuallyEq.fderiv_eq (hkill_id a b)]
          simp
        have hsum_deriv :
            fderiv ℝ (fun z ↦
              fderiv ℝ (g.chartMetric x₀) z (chartKillingCoord x₀ ξ z) a b +
                g.chartMetric x₀ z (chartKillingEndo g x₀ ξ z a) b +
                g.chartMetric x₀ z a (chartKillingEndo g x₀ ξ z b)) z₀ = _ :=
          ((h1.add h2).add h3).fderiv
        rw [hsum_deriv] at hsum0
        simp [X₀, L₀, hL_z₀] at hsum0 ⊢
        linarith
      have hmc_ev : ∀ (a b c : E), ∀ᶠ z in 𝓝 z₀,
          fderiv ℝ (g.chartMetric x₀) z a b c =
            g.chartMetric x₀ z (chartChristoffelMap g x₀ z b a) c +
              g.chartMetric x₀ z b (chartChristoffelMap g x₀ z c a) := by
        intro a b c
        filter_upwards [hU_nhds] with z ⟨hz', hint'⟩
        have hy' := ψ₀.map_target hz'
        have hint_y' : ψ₀ (ψ₀.symm z) ∈ interior (Set.range I) := by rwa [ψ₀.right_inv hz']
        have hmc' := g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible
          |>.fderiv_chartMetric_apply (Module.finBasis ℝ E) hy' hint_y' a b c
        rwa [ψ₀.right_inv hz'] at hmc'
      have hmc_z₀ : ∀ (a b c : E),
          fderiv ℝ (g.chartMetric x₀) z₀ a b c =
            g.chartMetric x₀ z₀ (Γ₀ b a) c + g.chartMetric x₀ z₀ b (Γ₀ c a) :=
        fun a b c ↦ (hmc_ev a b c).self_of_nhds
      have htf : g.leviCivitaConnection.IsTorsionFree :=
        (CovariantDerivative.isTorsionFree_iff_torsion_eq_zero _).2
          g.isLeviCivitaConnection_leviCivitaConnection.torsion
      have hΓ_symm : ∀ (a b : E), Γ₀ a b = Γ₀ b a := by
        intro a b
        exact christoffelMap_comm htf (Module.finBasis ℝ E) x₀ (ψ₀.map_target hz) a b
      have hG_symm : ∀ (z : E) (hz' : z ∈ ψ₀.target) (a b : E),
          g.chartMetric x₀ z a b = g.chartMetric x₀ z b a :=
        fun z hz' a b ↦ (g.isSymm_chartMetric hz').eq a b
      have hkoszul_ev : ∀ (w' : E), ∀ᶠ z in 𝓝 z₀,
          2 * g.chartMetric x₀ z (chartChristoffelMap g x₀ z y_E u_E) w' =
            fderiv ℝ (g.chartMetric x₀) z y_E u_E w' +
              fderiv ℝ (g.chartMetric x₀) z u_E y_E w' -
              fderiv ℝ (g.chartMetric x₀) z w' y_E u_E := by
        intro w'
        filter_upwards [htarget_nhds, hmc_ev y_E u_E w', hmc_ev u_E y_E w', hmc_ev w' y_E u_E] with
          z hz' h1 h2 h3
        have hy' := ψ₀.map_target hz'
        have hΓs : ∀ a b : E, chartChristoffelMap g x₀ z a b = chartChristoffelMap g x₀ z b a :=
          fun a b ↦ christoffelMap_comm htf (Module.finBasis ℝ E) x₀ hy' a b
        have hGs : ∀ a b : E, g.chartMetric x₀ z a b = g.chartMetric x₀ z b a :=
          fun a b ↦ (g.isSymm_chartMetric hz').eq a b
        rw [h1, h2, h3, hΓs u_E y_E, hΓs w' y_E, hΓs w' u_E]
        rw [hGs u_E (chartChristoffelMap g x₀ z y_E w'),
          hGs y_E (chartChristoffelMap g x₀ z u_E w')]
        ring
      have hkoszul_deriv : ∀ (w' : E),
          2 * (fderiv ℝ (g.chartMetric x₀) z₀ X₀ (Γ₀ y_E u_E) w' +
            g.chartMetric x₀ z₀ ((fderiv ℝ (chartChristoffelMap g x₀) z₀ X₀) y_E u_E) w') =
            fderiv ℝ (fderiv ℝ (g.chartMetric x₀)) z₀ X₀ y_E u_E w' +
              fderiv ℝ (fderiv ℝ (g.chartMetric x₀)) z₀ X₀ u_E y_E w' -
              fderiv ℝ (fderiv ℝ (g.chartMetric x₀)) z₀ X₀ w' y_E u_E := by
        intro w'
        have h_lhs := (((hG_cd.differentiableAt (by simp)).hasFDerivAt.clm_apply
          ((hΓ_diff.hasFDerivAt.clm_apply (hasFDerivAt_const y_E z₀)).clm_apply
            (hasFDerivAt_const u_E z₀))).clm_apply
          (hasFDerivAt_const w' z₀)).const_mul 2
        have h_rhs1 := (((hdG_cd.differentiableAt (by simp)).hasFDerivAt.clm_apply
          (hasFDerivAt_const y_E z₀)).clm_apply
          (hasFDerivAt_const u_E z₀)).clm_apply
          (hasFDerivAt_const w' z₀)
        have h_rhs2 := (((hdG_cd.differentiableAt (by simp)).hasFDerivAt.clm_apply
          (hasFDerivAt_const u_E z₀)).clm_apply
          (hasFDerivAt_const y_E z₀)).clm_apply
          (hasFDerivAt_const w' z₀)
        have h_rhs3 := (((hdG_cd.differentiableAt (by simp)).hasFDerivAt.clm_apply
          (hasFDerivAt_const w' z₀)).clm_apply
          (hasFDerivAt_const y_E z₀)).clm_apply
          (hasFDerivAt_const u_E z₀)
        have h_rhs :
            HasFDerivAt
              (fun x ↦
                fderiv ℝ (g.chartMetric x₀) x y_E u_E w' +
                  fderiv ℝ (g.chartMetric x₀) x u_E y_E w' -
                  fderiv ℝ (g.chartMetric x₀) x w' y_E u_E)
              ((fderiv ℝ (g.chartMetric x₀) z₀ y_E u_E ∘SL 0 +
                  (fderiv ℝ (g.chartMetric x₀) z₀ y_E ∘SL 0 +
                        (fderiv ℝ (g.chartMetric x₀) z₀ ∘SL 0 +
                              (fderiv ℝ (fderiv ℝ (g.chartMetric x₀)) z₀).flip y_E).flip
                          u_E).flip
                    w') +
                (fderiv ℝ (g.chartMetric x₀) z₀ u_E y_E ∘SL 0 +
                  (fderiv ℝ (g.chartMetric x₀) z₀ u_E ∘SL 0 +
                        (fderiv ℝ (g.chartMetric x₀) z₀ ∘SL 0 +
                              (fderiv ℝ (fderiv ℝ (g.chartMetric x₀)) z₀).flip u_E).flip
                          y_E).flip
                    w') -
                (fderiv ℝ (g.chartMetric x₀) z₀ w' y_E ∘SL 0 +
                  (fderiv ℝ (g.chartMetric x₀) z₀ w' ∘SL 0 +
                        (fderiv ℝ (g.chartMetric x₀) z₀ ∘SL 0 +
                              (fderiv ℝ (fderiv ℝ (g.chartMetric x₀)) z₀).flip w').flip
                          y_E).flip
                    u_E))
              z₀ :=
          (h_rhs1.add h_rhs2).sub h_rhs3
        have heq := congrArg (fun f : E →L[ℝ] ℝ ↦ f X₀)
          (Filter.EventuallyEq.fderiv_eq (hkoszul_ev w'))
        rw [h_lhs.fderiv, h_rhs.fderiv] at heq
        have heq' :
            2 * ((g.chartMetric x₀ z₀)
                ((((fderiv ℝ (chartChristoffelMap g x₀) z₀) X₀) y_E) u_E)) w' +
              2 * (((fderiv ℝ (g.chartMetric x₀) z₀) X₀) ((Γ₀ y_E) u_E)) w' =
              ((((fderiv ℝ (fderiv ℝ (g.chartMetric x₀)) z₀) X₀) y_E) u_E) w' +
                ((((fderiv ℝ (fderiv ℝ (g.chartMetric x₀)) z₀) X₀) u_E) y_E) w' -
                ((((fderiv ℝ (fderiv ℝ (g.chartMetric x₀)) z₀) X₀) w') y_E) u_E := by
          simpa [X₀, Γ₀] using heq
        linarith
      have hnd : ∀ v : E, (∀ w' : E, g.chartMetric x₀ z₀ v w' = 0) → v = 0 :=
        fun v hv ↦ (g.nondegenerate_chartMetric hz).1 v hv
      refine hnd _ fun w' ↦ ?_
      have hsym_G2 : ∀ a b c d : E,
          fderiv ℝ (fderiv ℝ (g.chartMetric x₀)) z₀ a b c d =
            fderiv ℝ (fderiv ℝ (g.chartMetric x₀)) z₀ b a c d := fun a b c d ↦ by
        have hs := (hG_cd.isSymmSndFDerivAt (by simp)) a b
        exact congrArg (fun M ↦ M c d) hs
      have hsym_L1 : ∀ a b : E,
          fderiv ℝ (chartKillingEndo g x₀ ξ) z₀ a b =
            fderiv ℝ (chartKillingEndo g x₀ ξ) z₀ b a := fun a b ↦ by
        have hL_ev : chartKillingEndo g x₀ ξ =ᶠ[𝓝 z₀] fderiv ℝ (chartKillingCoord x₀ ξ) := by
          filter_upwards [hU_nhds] with z ⟨hz', hint'⟩
          exact chartKillingEndo_eq_fderiv_chartKillingCoord g x₀ ξ hz' hint'
            ((hξ_smooth (ψ₀.symm z)).mdifferentiableAt (by simp))
        have hL2 : fderiv ℝ (chartKillingEndo g x₀ ξ) z₀ =
            fderiv ℝ (fderiv ℝ (chartKillingCoord x₀ ξ)) z₀ := hL_ev.fderiv_eq
        rw [hL2]
        exact (hX_cd.isSymmSndFDerivAt (by simp)) a b
      have hd1 := hderiv_kill y_E u_E w'
      have hd2 := hderiv_kill u_E y_E w'
      have hd3 := hderiv_kill w' y_E u_E
      have hk := hkoszul_deriv w'
      have hk_L0 := chartKilling_lieDeriv_chartMetric g hξ_kill x₀ hz hint (Γ₀ y_E u_E) w'
      rw [show chartKillingCoord x₀ ξ z₀ = X₀ from rfl,
        show chartKillingEndo g x₀ ξ z₀ = L₀ from rfl] at hk_L0
      have hmc_Ly : fderiv ℝ (g.chartMetric x₀) z₀ (L₀ y_E) u_E w' +
          fderiv ℝ (g.chartMetric x₀) z₀ u_E (L₀ y_E) w' -
          fderiv ℝ (g.chartMetric x₀) z₀ w' (L₀ y_E) u_E =
          2 * g.chartMetric x₀ z₀ (Γ₀ (L₀ y_E) u_E) w' := by
        rw [hmc_z₀ (L₀ y_E) u_E w', hmc_z₀ u_E (L₀ y_E) w', hmc_z₀ w' (L₀ y_E) u_E,
          hΓ_symm u_E (L₀ y_E), hΓ_symm w' (L₀ y_E), hΓ_symm w' u_E,
          hG_symm z₀ hz u_E (Γ₀ (L₀ y_E) w'), hG_symm z₀ hz (L₀ y_E) (Γ₀ u_E w')]
        ring
      have hmc_Lu : fderiv ℝ (g.chartMetric x₀) z₀ y_E (L₀ u_E) w' +
          fderiv ℝ (g.chartMetric x₀) z₀ (L₀ u_E) y_E w' -
          fderiv ℝ (g.chartMetric x₀) z₀ w' y_E (L₀ u_E) =
          2 * g.chartMetric x₀ z₀ (Γ₀ y_E (L₀ u_E)) w' := by
        rw [hmc_z₀ y_E (L₀ u_E) w', hmc_z₀ (L₀ u_E) y_E w', hmc_z₀ w' y_E (L₀ u_E),
          hΓ_symm (L₀ u_E) y_E, hΓ_symm w' y_E, hΓ_symm w' (L₀ u_E),
          hG_symm z₀ hz (L₀ u_E) (Γ₀ y_E w'), hG_symm z₀ hz y_E (Γ₀ (L₀ u_E) w')]
        ring
      have hmc_Lw : fderiv ℝ (g.chartMetric x₀) z₀ y_E u_E (L₀ w') +
          fderiv ℝ (g.chartMetric x₀) z₀ u_E y_E (L₀ w') -
          fderiv ℝ (g.chartMetric x₀) z₀ (L₀ w') y_E u_E =
          2 * g.chartMetric x₀ z₀ (Γ₀ y_E u_E) (L₀ w') := by
        rw [hmc_z₀ y_E u_E (L₀ w'), hmc_z₀ u_E y_E (L₀ w'), hmc_z₀ (L₀ w') y_E u_E,
          hΓ_symm u_E y_E, hΓ_symm (L₀ w') y_E, hΓ_symm (L₀ w') u_E,
          hG_symm z₀ hz u_E (Γ₀ y_E (L₀ w')), hG_symm z₀ hz y_E (Γ₀ u_E (L₀ w'))]
        ring
      have hG2_1 := hsym_G2 y_E X₀ u_E w'
      have hG2_2 := hsym_G2 u_E X₀ y_E w'
      have hG2_3 := hsym_G2 w' X₀ y_E u_E
      have hGs1 := hG_symm z₀ hz u_E (fderiv ℝ (chartKillingEndo g x₀ ξ) z₀ w' y_E)
      have hGL_yu :
          g.chartMetric x₀ z₀ (fderiv ℝ (chartKillingEndo g x₀ ξ) z₀ u_E y_E) w' =
            g.chartMetric x₀ z₀ (fderiv ℝ (chartKillingEndo g x₀ ξ) z₀ y_E u_E) w' := by
        rw [hsym_L1 u_E y_E]
      have hGL_yw :
          g.chartMetric x₀ z₀ u_E (fderiv ℝ (chartKillingEndo g x₀ ξ) z₀ y_E w') =
            g.chartMetric x₀ z₀ (fderiv ℝ (chartKillingEndo g x₀ ξ) z₀ w' y_E) u_E := by
        rw [hsym_L1 y_E w', hGs1]
      have hGL_uw :
          g.chartMetric x₀ z₀ y_E (fderiv ℝ (chartKillingEndo g x₀ ξ) z₀ u_E w') =
            g.chartMetric x₀ z₀ y_E (fderiv ℝ (chartKillingEndo g x₀ ξ) z₀ w' u_E) := by
        rw [hsym_L1 u_E w']
      have hG_add1 := map_add (g.chartMetric x₀ z₀)
        (fderiv ℝ (chartKillingEndo g x₀ ξ) z₀ y_E u_E)
        ((fderiv ℝ (chartChristoffelMap g x₀) z₀ X₀) y_E u_E)
      have hG_add2 := map_add (g.chartMetric x₀ z₀)
        (fderiv ℝ (chartKillingEndo g x₀ ξ) z₀ y_E u_E +
          (fderiv ℝ (chartChristoffelMap g x₀) z₀ X₀) y_E u_E)
        (Γ₀ (L₀ y_E) u_E)
      have hG_add3 := map_add (g.chartMetric x₀ z₀)
        (fderiv ℝ (chartKillingEndo g x₀ ξ) z₀ y_E u_E +
          (fderiv ℝ (chartChristoffelMap g x₀) z₀ X₀) y_E u_E +
          Γ₀ (L₀ y_E) u_E)
        (Γ₀ y_E (L₀ u_E))
      have hG_sub := map_sub (g.chartMetric x₀ z₀)
        (fderiv ℝ (chartKillingEndo g x₀ ξ) z₀ y_E u_E +
          (fderiv ℝ (chartChristoffelMap g x₀) z₀ X₀) y_E u_E +
          Γ₀ (L₀ y_E) u_E + Γ₀ y_E (L₀ u_E))
        (L₀ (Γ₀ y_E u_E))
      have hlin :
          2 * g.chartMetric x₀ z₀
            (fderiv ℝ (chartKillingEndo g x₀ ξ) z₀ y_E u_E +
              (fderiv ℝ (chartChristoffelMap g x₀) z₀ X₀) y_E u_E +
              Γ₀ (L₀ y_E) u_E + Γ₀ y_E (L₀ u_E) - L₀ (Γ₀ y_E u_E)) w' = 0 := by
        rw [hG_sub, hG_add3, hG_add2, hG_add1]
        simp only [add_apply, sub_apply]
        linarith
      exact (mul_eq_zero.mp hlin).resolve_left two_ne_zero
    simp only [Prod.snd_sub, sub_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.comp_apply, add_apply,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', neg_apply,
      Bq, Kq, chartBasicVec_def, chartKillingCompleteLiftVec_def, eval_v]
    change L₀ (-(Γ₀ y_E u_E)) + (fderiv ℝ (chartKillingEndo g x₀ ξ) z₀ y_E) u_E -
      (-(Γ₀ y_E (L₀ u_E) +
        (Γ₀ (L₀ y_E) u_E + (fderiv ℝ (chartChristoffelMap g x₀) z₀ X₀) y_E u_E))) = 0
    have hrearr :
        -L₀ (Γ₀ y_E u_E) + (fderiv ℝ (chartKillingEndo g x₀ ξ) z₀ y_E) u_E -
          (-(Γ₀ y_E (L₀ u_E) +
            (Γ₀ (L₀ y_E) u_E + (fderiv ℝ (chartChristoffelMap g x₀) z₀ X₀) y_E u_E))) =
          (fderiv ℝ (chartKillingEndo g x₀ ξ) z₀ y_E) u_E +
            (fderiv ℝ (chartChristoffelMap g x₀) z₀ X₀) y_E u_E +
            Γ₀ (L₀ y_E) u_E + Γ₀ y_E (L₀ u_E) - L₀ (Γ₀ y_E u_E) := by abel
    rw [map_neg, hrearr, hcoeff_eq]

omit [FiniteDimensional ℝ E] in
private lemma contDiffAt_chartFundamentalVec
    (Y : lorentzLieSubalgebra n) (q : FrameChartSpace n E) :
    ContDiffAt ℝ ∞ (chartFundamentalVec (E := E) Y) q :=
  contDiffAt_const.prodMk (contDiffAt_snd.clm_comp contDiffAt_const)

/-- **Proposition 3 (`\label{lemma:commutation}`, Commutation with fundamental vector fields
`λ(Y)`)**:
For any vector field `ξ` whose chart representation is differentiable at `u` and any `C²` function
`F`, `[λ(Y), ξ^c](F)(u) = 0` on `SO⁺(M)` (in particular for `V_i` and `V_{ij}`). -/
theorem commutator_fundamentalVec_killingCompleteLift
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (ξ : ∀ x : M, TangentSpace I x)
    (Y : lorentzLieSubalgebra n)
    (F : (Σ x : M, AmbientFrameMap n I M x) → ℝ)
    (u : RestrictedFrameBundle hg τ_or o)
    (hF : ContDiffAt ℝ 2 (chartFramePullback u.1 F) (frameChartPoint u))
    (hX : DifferentiableAt ℝ (chartKillingCoord u.1 ξ) (frameChartPoint u).1)
    (hL : DifferentiableAt ℝ (chartKillingEndo g u.1 ξ) (frameChartPoint u).1) :
    chartFrameDeriv (chartFundamentalVec Y)
        (chartFrameDeriv (chartKillingCompleteLiftVec g u.1 ξ) (chartFramePullback u.1 F))
        (frameChartPoint u) -
      chartFrameDeriv (chartKillingCompleteLiftVec g u.1 ξ)
        (chartFrameDeriv (chartFundamentalVec Y) (chartFramePullback u.1 F))
        (frameChartPoint u) = 0 := by
  have hW1 : DifferentiableAt ℝ (chartFundamentalVec Y) (frameChartPoint u) :=
    (contDiffAt_chartFundamentalVec Y (frameChartPoint u)).differentiableAt (by simp)
  have hW2 : DifferentiableAt ℝ (chartKillingCompleteLiftVec g u.1 ξ) (frameChartPoint u) := by
    have h1 := hX.comp (frameChartPoint u) hasFDerivAt_fst.differentiableAt
    have h2 := (hL.comp (frameChartPoint u) hasFDerivAt_fst.differentiableAt).clm_comp
      hasFDerivAt_snd.differentiableAt
    exact h1.prodMk h2
  rw [chartFrameDeriv_comm_sub hF hW1 hW2,
    chartFrameBracket_fundamental_killingCompleteLift g u.1 Y ξ hX hL, map_zero]

/-- **Proposition 3 (`\label{lemma:commutation}`, Commutation with boost fields `V_i`)**:
For every Killing vector field `ξ`, `[V_i, ξ^c] = 0` on `SO⁺(M)`. -/
theorem commutator_boostVec_killingCompleteLift
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (ξ : ∀ x : M, TangentSpace I x)
    (i : Fin n)
    (F : (Σ x : M, AmbientFrameMap n I M x) → ℝ)
    (u : RestrictedFrameBundle hg τ_or o)
    (hF : ContDiffAt ℝ 2 (chartFramePullback u.1 F) (frameChartPoint u))
    (hX : DifferentiableAt ℝ (chartKillingCoord u.1 ξ) (frameChartPoint u).1)
    (hL : DifferentiableAt ℝ (chartKillingEndo g u.1 ξ) (frameChartPoint u).1) :
    chartFrameDeriv (chartFundamentalVec (lorentzGenerator n 0 (Fin.natAdd 1 i)))
        (chartFrameDeriv (chartKillingCompleteLiftVec g u.1 ξ) (chartFramePullback u.1 F))
        (frameChartPoint u) -
      chartFrameDeriv (chartKillingCompleteLiftVec g u.1 ξ)
        (chartFrameDeriv (chartFundamentalVec (lorentzGenerator n 0 (Fin.natAdd 1 i)))
          (chartFramePullback u.1 F))
        (frameChartPoint u) = 0 :=
  commutator_fundamentalVec_killingCompleteLift g ξ
    (lorentzGenerator n 0 (Fin.natAdd 1 i)) F u hF hX hL

/-- **Proposition 3 (`\label{lemma:commutation}`, Commutation with rotation fields `V_{ij}`)**:
For every Killing vector field `ξ`, `[V_{ij}, ξ^c] = 0` on `SO⁺(M)`. -/
theorem commutator_rotationVec_killingCompleteLift
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (ξ : ∀ x : M, TangentSpace I x)
    (i j : Fin n)
    (F : (Σ x : M, AmbientFrameMap n I M x) → ℝ)
    (u : RestrictedFrameBundle hg τ_or o)
    (hF : ContDiffAt ℝ 2 (chartFramePullback u.1 F) (frameChartPoint u))
    (hX : DifferentiableAt ℝ (chartKillingCoord u.1 ξ) (frameChartPoint u).1)
    (hL : DifferentiableAt ℝ (chartKillingEndo g u.1 ξ) (frameChartPoint u).1) :
    chartFrameDeriv
        (chartFundamentalVec (lorentzGenerator n (Fin.natAdd 1 i) (Fin.natAdd 1 j)))
        (chartFrameDeriv (chartKillingCompleteLiftVec g u.1 ξ) (chartFramePullback u.1 F))
        (frameChartPoint u) -
      chartFrameDeriv (chartKillingCompleteLiftVec g u.1 ξ)
        (chartFrameDeriv
          (chartFundamentalVec (lorentzGenerator n (Fin.natAdd 1 i) (Fin.natAdd 1 j)))
          (chartFramePullback u.1 F))
        (frameChartPoint u) = 0 :=
  commutator_fundamentalVec_killingCompleteLift g ξ
    (lorentzGenerator n (Fin.natAdd 1 i) (Fin.natAdd 1 j)) F u hF hX hL

/-- **Proposition 3 (`\label{lemma:commutation}`, Commutation with basic horizontal fields
`H_I`)**:
For every smooth Killing vector field `ξ` (`𝓛_ξ g = 0`, hence `𝓛_ξ Γ = 0`), `[H_I, ξ^c] = 0` on
`SO⁺(M)`. -/
theorem commutator_frameBasicBasisVec_killingCompleteLift
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {ξ : ∀ x : M, TangentSpace I x}
    (hξ_kill : g.IsKillingField g.leviCivitaConnection ξ)
    (hξ_smooth : CMDiff ∞ (T% ξ))
    (I₀ : Fin (1 + n))
    (F : (Σ x : M, AmbientFrameMap n I M x) → ℝ)
    (u : RestrictedFrameBundle hg τ_or o)
    (hint : (frameChartPoint u).1 ∈ interior (Set.range I))
    (hF : ContDiffAt ℝ 2 (chartFramePullback u.1 F) (frameChartPoint u)) :
    chartFrameDeriv (chartBasicVec g u.1 (Pi.single I₀ 1))
        (chartFrameDeriv (chartKillingCompleteLiftVec g u.1 ξ) (chartFramePullback u.1 F))
        (frameChartPoint u) -
      chartFrameDeriv (chartKillingCompleteLiftVec g u.1 ξ)
        (chartFrameDeriv (chartBasicVec g u.1 (Pi.single I₀ 1)) (chartFramePullback u.1 F))
        (frameChartPoint u) = 0 := by
  have hz₀ : (frameChartPoint u).1 ∈ (extChartAt I u.1).target := mem_extChartAt_target u.1
  have hX_cd := contDiffAt_chartKillingCoord hξ_smooth u.1 hz₀ hint
  have hL_cd := contDiffAt_chartKillingEndo g hξ_smooth u.1 hz₀ hint
  have hΓ_cd := contDiffAt_chartChristoffelMap g u.1 hz₀ hint
  have hW1 : DifferentiableAt ℝ (chartBasicVec g u.1 (Pi.single I₀ 1)) (frameChartPoint u) := by
    let eval_v : ((Fin (1 + n) → ℝ) →L[ℝ] E) →L[ℝ] E :=
      ContinuousLinearMap.apply ℝ E (Pi.single I₀ 1)
    have h1 := eval_v.hasFDerivAt.comp (frameChartPoint u) hasFDerivAt_snd
    have h2 := (((hΓ_cd.differentiableAt (by simp)).hasFDerivAt.comp
      (frameChartPoint u) hasFDerivAt_fst).clm_apply h1).clm_comp hasFDerivAt_snd
    exact (h1.prodMk h2.neg).differentiableAt
  have hW2 : DifferentiableAt ℝ (chartKillingCompleteLiftVec g u.1 ξ) (frameChartPoint u) := by
    have h1 := (hX_cd.differentiableAt (by simp)).comp (frameChartPoint u)
      hasFDerivAt_fst.differentiableAt
    have h2 := ((hL_cd.differentiableAt (by simp)).comp (frameChartPoint u)
      hasFDerivAt_fst.differentiableAt).clm_comp hasFDerivAt_snd.differentiableAt
    exact h1.prodMk h2
  rw [chartFrameDeriv_comm_sub hF hW1 hW2,
    chartFrameBracket_basic_killingCompleteLift g hξ_kill hξ_smooth u.1 (Pi.single I₀ 1) hz₀ hint,
    map_zero]

/-- **Corollary 4 (`\label{corollary}`, Commutation with `λ(X_{IJ})²`)**:
Because `ξ^c` commutes with `λ(Y)`, `ξ^c` commutes with `λ(Y)²` (and in particular with `V_i²`
and `V_{ij}²`). -/
theorem commutator_killingCompleteLift_fundamentalSq
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (ξ : ∀ x : M, TangentSpace I x)
    (Y : lorentzLieSubalgebra n)
    (F : (Σ x : M, AmbientFrameMap n I M x) → ℝ)
    (u : RestrictedFrameBundle hg τ_or o)
    (hF : ContDiffAt ℝ 3 (chartFramePullback u.1 F) (frameChartPoint u))
    (hX : ContDiffAt ℝ 2 (chartKillingCoord u.1 ξ) (frameChartPoint u).1)
    (hL : ContDiffAt ℝ 2 (chartKillingEndo g u.1 ξ) (frameChartPoint u).1) :
    chartFrameDeriv (chartKillingCompleteLiftVec g u.1 ξ)
        (chartFrameDeriv (chartFundamentalVec Y)
          (chartFrameDeriv (chartFundamentalVec Y) (chartFramePullback u.1 F)))
        (frameChartPoint u) =
      chartFrameDeriv (chartFundamentalVec Y)
        (chartFrameDeriv (chartFundamentalVec Y)
          (chartFrameDeriv (chartKillingCompleteLiftVec g u.1 ξ) (chartFramePullback u.1 F)))
        (frameChartPoint u) := by
  have hW1_cd : ContDiffAt ℝ ∞ (chartFundamentalVec Y) (frameChartPoint u) :=
    contDiffAt_chartFundamentalVec Y (frameChartPoint u)
  have hW2_cd : ContDiffAt ℝ 2 (chartKillingCompleteLiftVec g u.1 ξ) (frameChartPoint u) :=
    (hX.comp (frameChartPoint u) contDiffAt_fst).prodMk
      ((hL.comp (frameChartPoint u) contDiffAt_fst).clm_comp contDiffAt_snd)
  have hV_F_cd : ContDiffAt ℝ 2
      (chartFrameDeriv (chartFundamentalVec Y) (chartFramePullback u.1 F))
      (frameChartPoint u) :=
    (hF.fderiv_right (m := 2) (by norm_num)).clm_apply (hW1_cd.of_le (by simp))
  have hcomm_ev : chartFrameDeriv (chartFundamentalVec Y)
        (chartFrameDeriv (chartKillingCompleteLiftVec g u.1 ξ) (chartFramePullback u.1 F)) =ᶠ[
        𝓝 (frameChartPoint u)]
      chartFrameDeriv (chartKillingCompleteLiftVec g u.1 ξ)
        (chartFrameDeriv (chartFundamentalVec Y) (chartFramePullback u.1 F)) := by
    have hF_ev := hF.eventually (by norm_num)
    have hX_ev := hX.eventually (by norm_num)
    have hL_ev := hL.eventually (by norm_num)
    filter_upwards [hF_ev, hX_ev.filter_mono continuousAt_fst.tendsto,
      hL_ev.filter_mono continuousAt_fst.tendsto] with q hFq hXq hLq
    have hXq' : ContDiffAt ℝ 2 (chartKillingCoord u.1 ξ) q.1 := hXq
    have hLq' : ContDiffAt ℝ 2 (chartKillingEndo g u.1 ξ) q.1 := hLq
    have hW1q : DifferentiableAt ℝ (chartFundamentalVec Y) q :=
      (contDiffAt_chartFundamentalVec Y q).differentiableAt (by simp)
    have hW2q : DifferentiableAt ℝ (chartKillingCompleteLiftVec g u.1 ξ) q :=
      ((hXq'.differentiableAt (by simp)).comp q hasFDerivAt_fst.differentiableAt).prodMk
        (((hLq'.differentiableAt (by simp)).comp q hasFDerivAt_fst.differentiableAt).clm_comp
          hasFDerivAt_snd.differentiableAt)
    have hbr := chartFrameBracket_fundamental_killingCompleteLift g u.1 Y ξ
      (hXq'.differentiableAt (by simp)) (hLq'.differentiableAt (by simp))
    have hsub := chartFrameDeriv_comm_sub (hFq.of_le (by norm_num)) hW1q hW2q
    rw [hbr, map_zero] at hsub
    exact sub_eq_zero.mp hsub
  have step1 : chartFrameDeriv (chartKillingCompleteLiftVec g u.1 ξ)
      (chartFrameDeriv (chartFundamentalVec Y)
        (chartFrameDeriv (chartFundamentalVec Y) (chartFramePullback u.1 F)))
      (frameChartPoint u) =
      chartFrameDeriv (chartFundamentalVec Y)
        (chartFrameDeriv (chartKillingCompleteLiftVec g u.1 ξ)
          (chartFrameDeriv (chartFundamentalVec Y) (chartFramePullback u.1 F)))
        (frameChartPoint u) := by
    have hsub := chartFrameDeriv_comm_sub hV_F_cd
      ((contDiffAt_chartFundamentalVec Y (frameChartPoint u)).differentiableAt (by simp))
      (hW2_cd.differentiableAt (by simp))
    rw [chartFrameBracket_fundamental_killingCompleteLift g u.1 Y ξ
      (hX.differentiableAt (by simp)) (hL.differentiableAt (by simp)), map_zero] at hsub
    exact (sub_eq_zero.mp hsub).symm
  have step2 : chartFrameDeriv (chartFundamentalVec Y)
      (chartFrameDeriv (chartKillingCompleteLiftVec g u.1 ξ)
        (chartFrameDeriv (chartFundamentalVec Y) (chartFramePullback u.1 F)))
      (frameChartPoint u) =
      chartFrameDeriv (chartFundamentalVec Y)
        (chartFrameDeriv (chartFundamentalVec Y)
          (chartFrameDeriv (chartKillingCompleteLiftVec g u.1 ξ) (chartFramePullback u.1 F)))
        (frameChartPoint u) := by
    rw [chartFrameDeriv_def, chartFrameDeriv_def, hcomm_ev.fderiv_eq]
  exact step1.trans step2

omit [FiniteDimensional ℝ E] in
private lemma differentiableAt_chartFundamentalSq
    (Y : lorentzLieSubalgebra n)
    {f : FrameChartSpace n E → ℝ} {q : FrameChartSpace n E}
    (hf : ContDiffAt ℝ 3 f q) :
    DifferentiableAt ℝ
      (chartFrameDeriv (chartFundamentalVec Y) (chartFrameDeriv (chartFundamentalVec Y) f)) q := by
  have hW1_cd : ContDiffAt ℝ ∞ (chartFundamentalVec Y) q :=
    contDiffAt_chartFundamentalVec Y q
  have h1 : ContDiffAt ℝ 2 (chartFrameDeriv (chartFundamentalVec Y) f) q :=
    (hf.fderiv_right (m := 2) (by norm_num)).clm_apply (hW1_cd.of_le (by simp))
  exact ((h1.fderiv_right (m := 1) le_rfl).clm_apply
    (hW1_cd.of_le (by simp))).differentiableAt one_ne_zero

/-- **Corollary 4 (`\label{corollary}`, Commutation with the quadratic Casimir `𝒞`)**:
Because `ξ^c` commutes with every `λ(X_{IJ})²` (`0 ≤ I < J ≤ n`), `ξ^c` commutes with the
quadratic Casimir operator `𝒞` in local frame coordinates. -/
theorem commutator_killingCompleteLift_casimir
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (ξ : ∀ x : M, TangentSpace I x)
    (F : (Σ x : M, AmbientFrameMap n I M x) → ℝ)
    (u : RestrictedFrameBundle hg τ_or o)
    (hF : ContDiffAt ℝ 3 (chartFramePullback u.1 F) (frameChartPoint u))
    (hX : ContDiffAt ℝ 2 (chartKillingCoord u.1 ξ) (frameChartPoint u).1)
    (hL : ContDiffAt ℝ 2 (chartKillingEndo g u.1 ξ) (frameChartPoint u).1) :
    chartFrameDeriv (chartKillingCompleteLiftVec g u.1 ξ)
        (fun q ↦ ∑ idx ∈ Finset.univ.filter (fun idx : Fin (1 + n) × Fin (1 + n) ↦ idx.1 < idx.2),
          minkowskiSign n idx.1 * minkowskiSign n idx.2 *
            chartFrameDeriv (chartFundamentalVec (lorentzGenerator n idx.1 idx.2))
              (chartFrameDeriv (chartFundamentalVec (lorentzGenerator n idx.1 idx.2))
                (chartFramePullback u.1 F)) q)
        (frameChartPoint u) =
      ∑ idx ∈ Finset.univ.filter (fun idx : Fin (1 + n) × Fin (1 + n) ↦ idx.1 < idx.2),
        minkowskiSign n idx.1 * minkowskiSign n idx.2 *
          chartFrameDeriv (chartFundamentalVec (lorentzGenerator n idx.1 idx.2))
            (chartFrameDeriv (chartFundamentalVec (lorentzGenerator n idx.1 idx.2))
              (chartFrameDeriv (chartKillingCompleteLiftVec g u.1 ξ) (chartFramePullback u.1 F)))
            (frameChartPoint u) := by
  let S := Finset.univ.filter (fun idx : Fin (1 + n) × Fin (1 + n) ↦ idx.1 < idx.2)
  rw [chartFrameDeriv_finset_sum S _
    (fun idx _ ↦ (differentiableAt_chartFundamentalSq _ hF).const_mul _)]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  rw [chartFrameDeriv_const_smul _ _ (differentiableAt_chartFundamentalSq _ hF),
    commutator_killingCompleteLift_fundamentalSq g ξ _ F u hF hX hL]

/-- **Proposition 5 (`\label{fpsymm}` & `\label{fp_om_symmetry}`)**:
A smooth function `F` on `SO⁺(M)` is a symmetric solution to the Fokker–Planck equation
with respect to a family `𝒦` of Killing vector fields if it satisfies both
`(H_0 - (σ² / 2) ∑_{i=1}^n V_i²) F = 0` and `𝓛_{ξ^c} F = 0` for all `ξ ∈ 𝒦`. -/
def IsSymmetricFrameFPSolution
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (σ : ℝ) (𝒦 : Set (∀ x : M, TangentSpace I x))
    (F : (Σ x : M, AmbientFrameMap n I M x) → ℝ) : Prop :=
  SatisfiesFrameFokkerPlanck (hg := hg) (τ_or := τ_or) (o := o) σ F ∧
    ∀ ξ ∈ 𝒦, ∀ u : RestrictedFrameBundle hg τ_or o,
      killingCompleteLiftAmbientDeriv g ξ F (toAmbientFrame u) = 0

/-- **Remark after Proposition 5**: when `ξ` is a smooth Killing field and `𝓛_{ξ^c} F = 0` in a
neighborhood of `u`, commutativity `[H_0, ξ^c] = 0` and `[V_i², ξ^c] = 0` implies
`𝓛_{ξ^c} ((H_0 - (σ² / 2) ∑_{i=1}^n V_i²) F)(u) = 0`. -/
theorem preserves_frameFokkerPlanck_of_symmetric
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (σ : ℝ) {ξ : ∀ x : M, TangentSpace I x}
    (hξ_kill : g.IsKillingField g.leviCivitaConnection ξ)
    (hξ_smooth : CMDiff ∞ (T% ξ))
    (F : (Σ x : M, AmbientFrameMap n I M x) → ℝ)
    (u : RestrictedFrameBundle hg τ_or o)
    (hint : (frameChartPoint u).1 ∈ interior (Set.range I))
    (hF : ContDiffAt ℝ 3 (chartFramePullback u.1 F) (frameChartPoint u))
    (hsymm : chartFrameDeriv (chartKillingCompleteLiftVec g u.1 ξ)
      (chartFramePullback u.1 F) =ᶠ[𝓝 (frameChartPoint u)] 0) :
    chartFrameDeriv (chartKillingCompleteLiftVec g u.1 ξ)
      (fun q ↦ chartFrameDeriv (chartBasicVec g u.1 (Pi.single 0 1))
          (chartFramePullback u.1 F) q -
        (σ ^ 2 / 2) * ∑ i : Fin n,
          chartFrameDeriv (chartFundamentalVec (lorentzGenerator n 0 (Fin.natAdd 1 i)))
            (chartFrameDeriv (chartFundamentalVec (lorentzGenerator n 0 (Fin.natAdd 1 i)))
              (chartFramePullback u.1 F)) q)
      (frameChartPoint u) = 0 := by
  have hz₀ : (frameChartPoint u).1 ∈ (extChartAt I u.1).target := mem_extChartAt_target u.1
  have hX_cd := contDiffAt_chartKillingCoord hξ_smooth u.1 hz₀ hint
  have hL_cd := contDiffAt_chartKillingEndo g hξ_smooth u.1 hz₀ hint
  have hΓ_cd := contDiffAt_chartChristoffelMap g u.1 hz₀ hint
  have hH0_diff : DifferentiableAt ℝ
      (chartFrameDeriv (chartBasicVec g u.1 (Pi.single 0 1)) (chartFramePullback u.1 F))
      (frameChartPoint u) := by
    let eval_v : ((Fin (1 + n) → ℝ) →L[ℝ] E) →L[ℝ] E :=
      ContinuousLinearMap.apply ℝ E (Pi.single 0 1)
    have h1 : ContDiffAt ℝ 2 (⇑eval_v ∘ Prod.snd) (frameChartPoint u) :=
      ((eval_v.contDiff (n := ∞)).contDiffAt.comp (frameChartPoint u)
        contDiffAt_snd).of_le (WithTop.coe_le_coe.2 le_top)
    have h2 := (hΓ_cd.comp (frameChartPoint u) contDiffAt_fst).clm_apply h1
    have hB_cd : ContDiffAt ℝ 2 (chartBasicVec g u.1 (Pi.single 0 1)) (frameChartPoint u) :=
      h1.prodMk (h2.clm_comp contDiffAt_snd).neg
    exact ((hF.fderiv_right (m := 2) (by norm_num)).clm_apply hB_cd).differentiableAt (by simp)
  have hVi_diff : ∀ i ∈ (Finset.univ : Finset (Fin n)), DifferentiableAt ℝ
      (chartFrameDeriv (chartFundamentalVec (lorentzGenerator n 0 (Fin.natAdd 1 i)))
        (chartFrameDeriv (chartFundamentalVec (lorentzGenerator n 0 (Fin.natAdd 1 i)))
          (chartFramePullback u.1 F)))
      (frameChartPoint u) :=
    fun i _ ↦ differentiableAt_chartFundamentalSq _ hF
  have hsum_diff : DifferentiableAt ℝ
      (fun q ↦ (σ ^ 2 / 2) * ∑ i : Fin n,
        chartFrameDeriv (chartFundamentalVec (lorentzGenerator n 0 (Fin.natAdd 1 i)))
          (chartFrameDeriv (chartFundamentalVec (lorentzGenerator n 0 (Fin.natAdd 1 i)))
            (chartFramePullback u.1 F)) q)
      (frameChartPoint u) :=
    (DifferentiableAt.fun_sum hVi_diff).const_mul _
  rw [chartFrameDeriv_sub _ hH0_diff hsum_diff,
    chartFrameDeriv_const_smul _ _ (DifferentiableAt.fun_sum hVi_diff),
    chartFrameDeriv_finset_sum Finset.univ _ hVi_diff]
  have hH0_comm := commutator_frameBasicBasisVec_killingCompleteLift g hξ_kill hξ_smooth 0 F u
    hint (hF.of_le (by norm_num))
  have hH0_zero : chartFrameDeriv (chartKillingCompleteLiftVec g u.1 ξ)
      (chartFrameDeriv (chartBasicVec g u.1 (Pi.single 0 1)) (chartFramePullback u.1 F))
      (frameChartPoint u) = 0 := by
    have h0 : chartFrameDeriv (chartBasicVec g u.1 (Pi.single 0 1))
        (chartFrameDeriv (chartKillingCompleteLiftVec g u.1 ξ) (chartFramePullback u.1 F))
        (frameChartPoint u) = 0 := by
      rw [chartFrameDeriv_def, hsymm.fderiv_eq, fderiv_zero]
      simp
    linarith
  have hsum_zero : ∑ i : Fin n,
      chartFrameDeriv (chartKillingCompleteLiftVec g u.1 ξ)
        (chartFrameDeriv (chartFundamentalVec (lorentzGenerator n 0 (Fin.natAdd 1 i)))
          (chartFrameDeriv (chartFundamentalVec (lorentzGenerator n 0 (Fin.natAdd 1 i)))
            (chartFramePullback u.1 F)))
        (frameChartPoint u) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [commutator_killingCompleteLift_fundamentalSq g ξ _ F u hF
      (hX_cd.of_le (by simp)) (hL_cd.of_le (by simp))]
    have h_ev1 : chartFrameDeriv
        (chartFundamentalVec (lorentzGenerator n 0 (Fin.natAdd 1 i)))
        (chartFrameDeriv (chartKillingCompleteLiftVec g u.1 ξ) (chartFramePullback u.1 F)) =ᶠ[
        𝓝 (frameChartPoint u)] 0 := by
      filter_upwards [hsymm.eventually_nhds] with q hq
      rw [chartFrameDeriv_def, Filter.EventuallyEq.fderiv_eq hq, fderiv_zero]
      simp
    rw [chartFrameDeriv_def, h_ev1.fderiv_eq, fderiv_zero]
    simp
  rw [hH0_zero, hsum_zero, mul_zero, sub_zero]

/-- **Second Remark after Proposition 5**: when `ξ` is a smooth Killing field and `𝓛_{ξ^c} F = 0`
in a neighborhood of `u`, commutativity `[H_0, ξ^c] = 0` and `[𝒞, ξ^c] = 0` implies
`𝓛_{ξ^c} ((H_0 + (σ² / 2) 𝒞) F)(u) = 0`. -/
theorem preserves_frameCasimirEq_of_symmetric
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (σ : ℝ) {ξ : ∀ x : M, TangentSpace I x}
    (hξ_kill : g.IsKillingField g.leviCivitaConnection ξ)
    (hξ_smooth : CMDiff ∞ (T% ξ))
    (F : (Σ x : M, AmbientFrameMap n I M x) → ℝ)
    (u : RestrictedFrameBundle hg τ_or o)
    (hint : (frameChartPoint u).1 ∈ interior (Set.range I))
    (hF : ContDiffAt ℝ 3 (chartFramePullback u.1 F) (frameChartPoint u))
    (hsymm : chartFrameDeriv (chartKillingCompleteLiftVec g u.1 ξ)
      (chartFramePullback u.1 F) =ᶠ[𝓝 (frameChartPoint u)] 0) :
    chartFrameDeriv (chartKillingCompleteLiftVec g u.1 ξ)
      (fun q ↦ chartFrameDeriv (chartBasicVec g u.1 (Pi.single 0 1))
          (chartFramePullback u.1 F) q +
        (σ ^ 2 / 2) * ∑ idx ∈ Finset.univ.filter
          (fun idx : Fin (1 + n) × Fin (1 + n) ↦ idx.1 < idx.2),
          minkowskiSign n idx.1 * minkowskiSign n idx.2 *
            chartFrameDeriv (chartFundamentalVec (lorentzGenerator n idx.1 idx.2))
              (chartFrameDeriv (chartFundamentalVec (lorentzGenerator n idx.1 idx.2))
                (chartFramePullback u.1 F)) q)
      (frameChartPoint u) = 0 := by
  have hz₀ : (frameChartPoint u).1 ∈ (extChartAt I u.1).target := mem_extChartAt_target u.1
  have hX_cd := contDiffAt_chartKillingCoord hξ_smooth u.1 hz₀ hint
  have hL_cd := contDiffAt_chartKillingEndo g hξ_smooth u.1 hz₀ hint
  have hΓ_cd := contDiffAt_chartChristoffelMap g u.1 hz₀ hint
  have hH0_diff : DifferentiableAt ℝ
      (chartFrameDeriv (chartBasicVec g u.1 (Pi.single 0 1)) (chartFramePullback u.1 F))
      (frameChartPoint u) := by
    let eval_v : ((Fin (1 + n) → ℝ) →L[ℝ] E) →L[ℝ] E :=
      ContinuousLinearMap.apply ℝ E (Pi.single 0 1)
    have h1 : ContDiffAt ℝ 2 (⇑eval_v ∘ Prod.snd) (frameChartPoint u) :=
      ((eval_v.contDiff (n := ∞)).contDiffAt.comp (frameChartPoint u)
        contDiffAt_snd).of_le (WithTop.coe_le_coe.2 le_top)
    have h2 := (hΓ_cd.comp (frameChartPoint u) contDiffAt_fst).clm_apply h1
    have hB_cd : ContDiffAt ℝ 2 (chartBasicVec g u.1 (Pi.single 0 1)) (frameChartPoint u) :=
      h1.prodMk (h2.clm_comp contDiffAt_snd).neg
    exact ((hF.fderiv_right (m := 2) (by norm_num)).clm_apply hB_cd).differentiableAt (by simp)
  let S := Finset.univ.filter (fun idx : Fin (1 + n) × Fin (1 + n) ↦ idx.1 < idx.2)
  have hC_diff : DifferentiableAt ℝ
      (fun q ↦ ∑ idx ∈ S, minkowskiSign n idx.1 * minkowskiSign n idx.2 *
        chartFrameDeriv (chartFundamentalVec (lorentzGenerator n idx.1 idx.2))
          (chartFrameDeriv (chartFundamentalVec (lorentzGenerator n idx.1 idx.2))
            (chartFramePullback u.1 F)) q)
      (frameChartPoint u) :=
    DifferentiableAt.fun_sum fun idx _ ↦ (differentiableAt_chartFundamentalSq _ hF).const_mul _
  rw [chartFrameDeriv_add _ hH0_diff (hC_diff.const_mul _),
    chartFrameDeriv_const_smul _ _ hC_diff,
    commutator_killingCompleteLift_casimir g ξ F u hF
      (hX_cd.of_le (by simp)) (hL_cd.of_le (by simp))]
  have hH0_comm := commutator_frameBasicBasisVec_killingCompleteLift g hξ_kill hξ_smooth 0 F u
    hint (hF.of_le (by norm_num))
  have hH0_zero : chartFrameDeriv (chartKillingCompleteLiftVec g u.1 ξ)
      (chartFrameDeriv (chartBasicVec g u.1 (Pi.single 0 1)) (chartFramePullback u.1 F))
      (frameChartPoint u) = 0 := by
    have h0 : chartFrameDeriv (chartBasicVec g u.1 (Pi.single 0 1))
        (chartFrameDeriv (chartKillingCompleteLiftVec g u.1 ξ) (chartFramePullback u.1 F))
        (frameChartPoint u) = 0 := by
      rw [chartFrameDeriv_def, hsymm.fderiv_eq, fderiv_zero]
      simp
    linarith
  have hC_zero : ∑ idx ∈ S, minkowskiSign n idx.1 * minkowskiSign n idx.2 *
      chartFrameDeriv (chartFundamentalVec (lorentzGenerator n idx.1 idx.2))
        (chartFrameDeriv (chartFundamentalVec (lorentzGenerator n idx.1 idx.2))
          (chartFrameDeriv (chartKillingCompleteLiftVec g u.1 ξ) (chartFramePullback u.1 F)))
        (frameChartPoint u) = 0 := by
    refine Finset.sum_eq_zero fun idx _ ↦ ?_
    have h_ev1 : chartFrameDeriv
        (chartFundamentalVec (lorentzGenerator n idx.1 idx.2))
        (chartFrameDeriv (chartKillingCompleteLiftVec g u.1 ξ) (chartFramePullback u.1 F)) =ᶠ[
        𝓝 (frameChartPoint u)] 0 := by
      filter_upwards [hsymm.eventually_nhds] with q hq
      rw [chartFrameDeriv_def, Filter.EventuallyEq.fderiv_eq hq, fderiv_zero]
      simp
    rw [chartFrameDeriv_def, h_ev1.fderiv_eq, fderiv_zero]
    simp [mul_zero]
  rw [hH0_zero, hC_zero, mul_zero, add_zero]

end FrameBundleSymmetries

end Papers.arxiv_2403_12270
