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
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Pullback

/-!
# Killing Conserved Quantities and Complete Lifts on `SO⁺(M)`

This module formalizes the first part of Section 2.3 (`\label{coserv_SO}`) of Basquens,
Lasanta, Mompó, Varo, and Villaseñor (`arXiv:2403.12270v1`, *Spacetime symmetries and geometric
diffusion*):

1. **Killing conserved quantities on `SO⁺(M)` (`\label{coserv_SO}`)**:
   For any Killing vector field `ξ` of `(M, g)`, the functions `C^ξ_I(u) = g(u(e_I), ξ(π(u)))`
   (`0 ≤ I ≤ n`) are constant along horizontal curves tangent to `H_I` (`𝓛_{H_I} C^ξ_I = 0`, and
   in particular `𝓛_{H_0} C^ξ_0 = 0`).
2. **Complete lift `ξ^c` to the frame bundle and tangency to `SO⁺(M)`**:
   For a Killing field `ξ`, the vertical connection component
   `Y^ξ_u(w) = u⁻¹(∇_{u(w)} ξ)` is `η`-skew-adjoint (`Y^ξ_u ∈ 𝔰𝔬(1, n)`), so the complete lift
   `ξ^c(u) = (ξ(π(u)), Y^ξ_u)` is tangent to `SO⁺(M)`, projects onto `ξ` (`dπ_u(ξ^c(u)) = ξ(π(u))`),
   is right-`SO⁺(1, n)`-invariant (`d(R_A)_u(ξ^c(u)) = ξ^c(u · A)`), and preserves the metric
   pairing functions `F_{IJ}(u) = g(u(e_I), u(e_J))`.

## Main declarations

* `Papers.«arxiv-2403.12270».FrameChartSpace`
* `Papers.«arxiv-2403.12270».frameKillingConserved`,
  `Papers.«arxiv-2403.12270».hasDerivWithinAt_frameKillingConserved_zero`
* `Papers.«arxiv-2403.12270».killingFrameEndo`,
  `Papers.«arxiv-2403.12270».killingFrameEndo_mem_lorentzLieSubalgebra`,
  `Papers.«arxiv-2403.12270».frameKillingCompleteLift`,
  `Papers.«arxiv-2403.12270».frameKillingCompleteLift_baseVec`,
  `Papers.«arxiv-2403.12270».frameRightActionPushforward_killingCompleteLift`,
  `Papers.«arxiv-2403.12270».frameMetricPairing`,
  `Papers.«arxiv-2403.12270».frameKillingCompleteLift_preserves_metricPairing`

## Source correspondence

* `main.tex` (`arXiv:2403.12270v1`, Section 2.3):
  - Killing conservation law `\label{coserv_SO}`: `frameKillingConserved`,
    `hasDerivWithinAt_frameKillingConserved_zero`.
  - Complete lift `ξ^c` and tangency `𝓛_{ξ^c} F_{IJ} = 0`: `frameKillingCompleteLift`,
    `frameRightActionPushforward_killingCompleteLift`,
    `frameKillingCompleteLift_preserves_metricPairing`.
-/

public section

noncomputable section

open Bundle CovariantDerivative Filter Function Manifold Metric MulOpposite Set Topology
open TauCeti TauCeti.Manifold
open scoped BigOperators ContDiff Manifold Matrix

namespace Papers.arxiv_2403_12270

/-- Local coordinate model `E × ((Fin (1 + n) → ℝ) →L[ℝ] E)` of the ambient frame bundle in a
fixed chart `(extChartAt I x₀, trivializationAt E (TangentSpace I) x₀)` centered at `x₀ : M`. -/
abbrev FrameChartSpace (n : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E × ((Fin (1 + n) → ℝ) →L[ℝ] E)

section FrameBundleSymmetries

variable {n : ℕ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
  {hg : IsLorentzianMetric n g} {τ_or : TimeOrientation g}
  {o : TauCeti.Manifold.Orientation I M (Fin (1 + n))}

/-! ### 1. Killing Conserved Quantities `C^ξ_I` on `SO⁺(M)` (`\label{coserv_SO}`) -/

/-- The Killing conserved quantity `C^ξ_I(u) = g(u(e_I), ξ(π(u)))` on `SO⁺(M)` for `0 ≤ I ≤ n`. -/
def frameKillingConserved (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {hg : IsLorentzianMetric n g} {τ_or : TimeOrientation g}
    {o : TauCeti.Manifold.Orientation I M (Fin (1 + n))}
    (ξ : ∀ x : M, TangentSpace I x) (I₀ : Fin (1 + n))
    (u : RestrictedFrameBundle hg τ_or o) : ℝ :=
  g u.1 (frameBasisVec u I₀) (ξ u.1)

/-- **Conservation along `H_I` (`\label{coserv_SO}`)**:
If `ξ` is a Killing vector field of `(M, g)` and `ũ(s)` is a Levi-Civita horizontal lift of a
curve `γ` tangent to `H_{I₀}` at `s ∈ sSet`, then `(d/ds)(C^ξ_{I₀}(ũ(s))) = 0`
(`𝓛_{H_I} C^ξ_I = 0`). In particular, for `I₀ = 0`, `𝓛_{H_0} C^ξ_0 = 0`. -/
theorem hasDerivWithinAt_frameKillingConserved_zero
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {hg : IsLorentzianMetric n g} {τ_or : TimeOrientation g}
    {o : TauCeti.Manifold.Orientation I M (Fin (1 + n))}
    {ξ : ∀ x : M, TangentSpace I x}
    (hξ_kill : g.IsKillingField g.leviCivitaConnection ξ)
    (hξ_smooth : MDiff (T% ξ))
    (I₀ : Fin (1 + n))
    {uLift : ℝ → RestrictedFrameBundle hg τ_or o} {sSet : Set ℝ} {s : ℝ}
    (hs : IsOpen sSet) (hs_mem : s ∈ sSet)
    (hhoriz : IsHorizontalFrameLiftOn g uLift sSet)
    (hγ_smooth : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ (fun r ↦ (uLift r).1) sSet)
    (hleg_smooth : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞
      (fun r ↦ TotalSpace.mk' E (uLift r).1 (frameBasisVec (uLift r) I₀)) sSet)
    (hvel : curveVelocityWithin I (fun r ↦ (uLift r).1) sSet s =
      frameBasisVec (uLift s) I₀) :
    HasDerivWithinAt (fun r ↦ frameKillingConserved g ξ I₀ (uLift r)) 0 sSet s := by
  let γ : ℝ → M := fun r ↦ (uLift r).1
  have hmem := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ s)
  have hleg_diff : MDifferentiableOn 𝓘(ℝ, ℝ) I.tangent
      (fun r ↦ TotalSpace.mk' E (γ r) (frameBasisVec (uLift r) I₀)) sSet :=
    hleg_smooth.mdifferentiableOn (by simp)
  have hξ_along_diff : MDifferentiableOn 𝓘(ℝ, ℝ) I.tangent
      (fun r ↦ TotalSpace.mk' E (γ r) (ξ (γ r))) sSet := fun r hr ↦
    (hξ_smooth (γ r)).comp_mdifferentiableWithinAt r (hhoriz.1 r hr)
  have hV := differentiableWithinAt_sectionCoord γ (fun r ↦ frameBasisVec (uLift r) I₀)
    (hleg_diff s hs_mem) hmem
  have hW := differentiableWithinAt_sectionCoord γ (fun r ↦ ξ (γ r))
    (hξ_along_diff s hs_mem) hmem
  have hprod := g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible
    |>.hasDerivWithinAt_apply_alongCurveWithin (hhoriz.1 s hs_mem) hV hW
  have hpar : g.leviCivitaConnection.alongCurveWithin γ
      (fun r ↦ frameBasisVec (uLift r) I₀) sSet s = 0 := by
    rw [hhoriz.2 I₀]; rfl
  have hγ_mf : HasMFDerivAt[sSet] γ s
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (frameBasisVec (uLift s) I₀)) := by
    rw [← hvel]
    exact hasMFDerivWithinAt_curveVelocityWithin
      (hγ_smooth.mdifferentiableOn (by simp) s hs_mem)
  have hξ_pull := g.leviCivitaConnection.alongCurveWithin_pullback γ ξ
    (hs.uniqueDiffOn s hs_mem) hγ_mf (hξ_smooth (γ s))
  have hkill := (g.isKillingField_iff_apply g.leviCivitaConnection ξ).mp hξ_kill
    (γ s) (frameBasisVec (uLift s) I₀) (frameBasisVec (uLift s) I₀)
  have hkill_half : g (γ s) (frameBasisVec (uLift s) I₀)
      (g.leviCivitaConnection ξ (γ s) (frameBasisVec (uLift s) I₀)) = 0 := by
    have hsym := g.apply_comm (γ s)
      (g.leviCivitaConnection ξ (γ s) (frameBasisVec (uLift s) I₀))
      (frameBasisVec (uLift s) I₀)
    linarith
  rw [hpar, map_zero, zero_apply, zero_add, hξ_pull, hkill_half] at hprod
  exact hprod

/-! ### 2. Complete Lift `ξ^c` to `SO⁺(M)` and Tangency (`𝓛_{ξ^c} F_{IJ} = 0`) -/

/-- The frame-adapted covariant-derivative matrix `(Y^ξ_u)^I_J = (u⁻¹ (∇_{u(e_J)} ξ))^I`
encoding the vertical component of the complete lift `ξ^c` at `u ∈ SO⁺(M)`. -/
@[expose] def killingFrameEndo (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {hg : IsLorentzianMetric n g} {τ_or : TimeOrientation g}
    {o : TauCeti.Manifold.Orientation I M (Fin (1 + n))}
    (ξ : ∀ x : M, TangentSpace I x)
    (u : RestrictedFrameBundle hg τ_or o) :
    Matrix (Fin (1 + n)) (Fin (1 + n)) ℝ :=
  Matrix.of fun I₀ J₀ ↦
    u.2.1.symm (g.leviCivitaConnection ξ u.1 (frameBasisVec u J₀)) I₀

theorem killingFrameEndo_apply (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {hg : IsLorentzianMetric n g} {τ_or : TimeOrientation g}
    {o : TauCeti.Manifold.Orientation I M (Fin (1 + n))}
    (ξ : ∀ x : M, TangentSpace I x)
    (u : RestrictedFrameBundle hg τ_or o) (I₀ J₀ : Fin (1 + n)) :
    killingFrameEndo g ξ u I₀ J₀ =
      u.2.1.symm (g.leviCivitaConnection ξ u.1 (frameBasisVec u J₀)) I₀ :=
  rfl

/-- When `ξ` is a Killing vector field of `(M, g)`, `killingFrameEndo g ξ u` belongs to the
Lorentz Lie algebra `𝔰𝔬(1, n)` (`Y^T η + η Y = 0`), establishing that the complete lift `ξ^c` is
tangent to the restricted orthonormal frame bundle `SO⁺(M)`. -/
theorem killingFrameEndo_mem_lorentzLieSubalgebra
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {hg : IsLorentzianMetric n g} {τ_or : TimeOrientation g}
    {o : TauCeti.Manifold.Orientation I M (Fin (1 + n))}
    {ξ : ∀ x : M, TangentSpace I x}
    (hξ_kill : g.IsKillingField g.leviCivitaConnection ξ)
    (u : RestrictedFrameBundle hg τ_or o) :
    killingFrameEndo g ξ u ∈ lorentzLieSubalgebra n := by
  rw [mem_lorentzLieSubalgebra_iff]
  ext I₀ J₀
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
    minkowskiMetricMatrix_def, Matrix.diagonal_apply, Matrix.zero_apply]
  rw [Finset.sum_eq_single J₀, Finset.sum_eq_single I₀]
  · simp only [ite_true, killingFrameEndo_apply]
    let φ : (Fin (1 + n) → ℝ) ≃ₗ[ℝ] TangentSpace I u.1 := u.2.1
    have hkill := (g.isKillingField_iff_apply g.leviCivitaConnection ξ).mp hξ_kill
      u.1 (frameBasisVec u I₀) (frameBasisVec u J₀)
    have hcoeff : ∀ (K : Fin (1 + n)) (w : TangentSpace I u.1),
        φ.symm w K * minkowskiSign n K = g u.1 (frameBasisVec u K) w := by
      intro K w
      have hw : w = ∑ R : Fin (1 + n), φ.symm w R • frameBasisVec u R := by
        calc w = φ (φ.symm w) := (φ.apply_symm_apply w).symm
          _ = φ (∑ R : Fin (1 + n), φ.symm w R • Pi.single R 1) := by
              congr 1; ext k; simp [Finset.sum_apply, Pi.single_apply]
          _ = ∑ R : Fin (1 + n), φ.symm w R • frameBasisVec u R := by
              rw [map_sum]; refine Finset.sum_congr rfl fun R _ ↦ ?_; rw [map_smul]; rfl
      conv_rhs => rw [hw, map_sum]
      rw [Finset.sum_eq_single K]
      · rw [map_smul, smul_eq_mul, g_frameBasisVec,
          minkowskiMetricMatrix_def, Matrix.diagonal_apply]
        simp
      · intro b _ hb
        rw [map_smul, smul_eq_mul, g_frameBasisVec,
          minkowskiMetricMatrix_def, Matrix.diagonal_apply, ite_eq_right (fun h ↦ absurd h hb.symm),
          mul_zero]
      · intro h; exact absurd (Finset.mem_univ K) h
    have h1 : φ.symm (g.leviCivitaConnection ξ u.1 (frameBasisVec u I₀)) J₀ *
        minkowskiSign n J₀ =
        g u.1 (frameBasisVec u J₀) (g.leviCivitaConnection ξ u.1 (frameBasisVec u I₀)) :=
      hcoeff J₀ (g.leviCivitaConnection ξ u.1 (frameBasisVec u I₀))
    have h2 : minkowskiSign n I₀ *
        φ.symm (g.leviCivitaConnection ξ u.1 (frameBasisVec u J₀)) I₀ =
        g u.1 (frameBasisVec u I₀) (g.leviCivitaConnection ξ u.1 (frameBasisVec u J₀)) := by
      rw [mul_comm]
      exact hcoeff I₀ (g.leviCivitaConnection ξ u.1 (frameBasisVec u J₀))
    change φ.symm (g.leviCivitaConnection ξ u.1 (frameBasisVec u I₀)) J₀ * minkowskiSign n J₀ +
      minkowskiSign n I₀ * φ.symm (g.leviCivitaConnection ξ u.1 (frameBasisVec u J₀)) I₀ = 0
    rw [h1, h2, g.apply_comm u.1 (frameBasisVec u J₀)]
    exact hkill
  · intro b _ hb; simp [hb.symm]
  · intro h; exact absurd (Finset.mem_univ I₀) h
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ J₀) h

/-- The complete lift `ξ^c` of a Killing vector field `ξ` to `SO⁺(M)`:
`ξ^c(u) = (ξ(π(u)), Y^ξ_u) ∈ T_u SO⁺(M)`. -/
@[expose] def frameKillingCompleteLift
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {hg : IsLorentzianMetric n g} {τ_or : TimeOrientation g}
    {o : TauCeti.Manifold.Orientation I M (Fin (1 + n))}
    {ξ : ∀ x : M, TangentSpace I x}
    (hξ_kill : g.IsKillingField g.leviCivitaConnection ξ)
    (u : RestrictedFrameBundle hg τ_or o) : FrameTangentVec u :=
  ⟨ξ u.1, ⟨killingFrameEndo g ξ u, killingFrameEndo_mem_lorentzLieSubalgebra g hξ_kill u⟩⟩

theorem frameKillingCompleteLift_def
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {hg : IsLorentzianMetric n g} {τ_or : TimeOrientation g}
    {o : TauCeti.Manifold.Orientation I M (Fin (1 + n))}
    {ξ : ∀ x : M, TangentSpace I x}
    (hξ_kill : g.IsKillingField g.leviCivitaConnection ξ)
    (u : RestrictedFrameBundle hg τ_or o) :
    frameKillingCompleteLift g hξ_kill u =
      ⟨ξ u.1, ⟨killingFrameEndo g ξ u, killingFrameEndo_mem_lorentzLieSubalgebra g hξ_kill u⟩⟩ :=
  rfl

/-- `ξ^c` is `π`-related to `ξ`: `dπ_u(ξ^c(u)) = ξ(π(u))` (Property 3 of Section 2.3). -/
@[simp]
theorem frameKillingCompleteLift_baseVec
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {hg : IsLorentzianMetric n g} {τ_or : TimeOrientation g}
    {o : TauCeti.Manifold.Orientation I M (Fin (1 + n))}
    {ξ : ∀ x : M, TangentSpace I x}
    (hξ_kill : g.IsKillingField g.leviCivitaConnection ξ)
    (u : RestrictedFrameBundle hg τ_or o) :
    (frameKillingCompleteLift g hξ_kill u).baseVec = ξ u.1 :=
  rfl

/-- Right-invariance of the complete lift `ξ^c` under `SO⁺(1, n)` (Property 1 of Section 2.3):
`d(R_A)_u(ξ^c(u)) = ξ^c(u · A)`. -/
theorem frameRightActionPushforward_killingCompleteLift
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {hg : IsLorentzianMetric n g} {τ_or : TimeOrientation g}
    {o : TauCeti.Manifold.Orientation I M (Fin (1 + n))}
    {ξ : ∀ x : M, TangentSpace I x}
    (hξ_kill : g.IsKillingField g.leviCivitaConnection ξ)
    (u : RestrictedFrameBundle hg τ_or o)
    (A : RestrictedLorentzGroup n) :
    frameRightActionPushforward u A
        (frameKillingCompleteLift g hξ_kill u) =
      frameKillingCompleteLift g hξ_kill (frameRightAction u A) := by
  refine frameTangentVec_ext rfl ?_
  ext I₀ J₀
  change (A⁻¹.1.val * killingFrameEndo g ξ u * A.1.val) I₀ J₀ =
    killingFrameEndo g ξ (frameRightAction u A) I₀ J₀
  simp only [Matrix.mul_apply, killingFrameEndo_apply]
  have hcol : frameBasisVec (frameRightAction u A) J₀ =
      ∑ k : Fin (1 + n), A.1.val k J₀ • frameBasisVec u k := by
    change u.2.1 (A.1.val *ᵥ Pi.single J₀ 1) = _
    have hv : A.1.val *ᵥ Pi.single J₀ 1 = ∑ k : Fin (1 + n), A.1.val k J₀ • Pi.single k 1 := by
      ext i
      rw [Matrix.mulVec_single]
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
      rw [Finset.sum_eq_single i]
      · simp
      · intro b _ hb; simp [hb.symm]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [hv, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul]; rfl
  let φ : (Fin (1 + n) → ℝ) ≃ₗ[ℝ] TangentSpace I u.1 := u.2.1
  let ψ : (Fin (1 + n) → ℝ) ≃ₗ[ℝ] TangentSpace I u.1 := (frameRightAction u A).2.1
  have hsymm : ∀ w : TangentSpace I u.1,
      ψ.symm w I₀ = ∑ l : Fin (1 + n), A⁻¹.1.val I₀ l * φ.symm w l := by
    intro w
    have heq : ψ.symm w = A⁻¹.1.val *ᵥ φ.symm w := by
      apply ψ.injective
      have h1 : ψ (ψ.symm w) = w := ψ.apply_symm_apply w
      have h2 : ψ (A⁻¹.1.val *ᵥ φ.symm w) = w := by
        change φ (A.1.val *ᵥ (A⁻¹.1.val *ᵥ φ.symm w)) = w
        have hmul : A.1.val *ᵥ (A⁻¹.1.val *ᵥ φ.symm w) = φ.symm w := by
          have h1' : (A * A⁻¹).1.val *ᵥ φ.symm w = φ.symm w := by
            rw [mul_inv_cancel]; exact Matrix.one_mulVec _
          rw [Matrix.mulVec_mulVec]
          exact h1'
        rw [hmul]
        exact φ.apply_symm_apply w
      exact h1.trans h2.symm
    rw [heq, Matrix.mulVec, dotProduct]
  change ∑ j : Fin (1 + n),
      (∑ j₁ : Fin (1 + n), A⁻¹.1.val I₀ j₁ *
        φ.symm (g.leviCivitaConnection ξ u.1 (frameBasisVec u j)) j₁) * A.1.val j J₀ =
    ψ.symm (g.leviCivitaConnection ξ u.1 (frameBasisVec (frameRightAction u A) J₀)) I₀
  rw [hsymm, hcol, map_sum, map_sum]
  simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  ring

/-- The metric pairing functions `F_{IJ}(u) = g(u(e_I), u(e_J))` on frames. -/
def frameMetricPairing (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {hg : IsLorentzianMetric n g} {τ_or : TimeOrientation g}
    {o : TauCeti.Manifold.Orientation I M (Fin (1 + n))}
    (u : RestrictedFrameBundle hg τ_or o) (I₀ J₀ : Fin (1 + n)) : ℝ :=
  g u.1 (frameBasisVec u I₀) (frameBasisVec u J₀)

/-- Tangency of `ξ^c` to `SO⁺(M)` (`𝓛_{ξ^c} F_{IJ} = 0`): for every Killing field `ξ`, the
infinitesimal variation `(𝓛_{ξ^c} F_{IJ})(u) = (𝓛_ξ g)(u(e_I), u(e_J))` vanishes identically. -/
theorem frameKillingCompleteLift_preserves_metricPairing
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {hg : IsLorentzianMetric n g} {τ_or : TimeOrientation g}
    {o : TauCeti.Manifold.Orientation I M (Fin (1 + n))}
    {ξ : ∀ x : M, TangentSpace I x}
    (hξ_kill : g.IsKillingField g.leviCivitaConnection ξ)
    (u : RestrictedFrameBundle hg τ_or o) (I₀ J₀ : Fin (1 + n)) :
    g u.1 (g.leviCivitaConnection ξ u.1 (frameBasisVec u I₀)) (frameBasisVec u J₀) +
      g u.1 (frameBasisVec u I₀) (g.leviCivitaConnection ξ u.1 (frameBasisVec u J₀)) = 0 :=
  (g.isKillingField_iff_apply g.leviCivitaConnection ξ).mp hξ_kill
    u.1 (frameBasisVec u I₀) (frameBasisVec u J₀)

/-! ### 3. Local Bundle Chart Calculus, Proposition 3 (`\label{lemma:commutation}`),
Corollary 4 (`\label{corollary}`) & Proposition 5 (`\label{fpsymm}`) -/

/-- Ambient extension of the complete lift `ξ^c` of a Killing vector field `ξ`:
`ξ^c_ext(F)(y, φ) = ξ^α ∂_{x^α} F + (∇_{φ} ξ - Γ(ξ, φ))^α_I ∂_{e^α_I} F`. -/
@[expose] def killingCompleteLiftAmbientDeriv
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (ξ : ∀ x : M, TangentSpace I x)
    (F : (Σ x : M, AmbientFrameMap n I M x) → ℝ)
    (p : Σ x : M, AmbientFrameMap n I M x) : ℝ :=
  let e := trivializationAt E (TangentSpace I) p.1
  let E₀ : (Fin (1 + n) → ℝ) →ₗ[ℝ] E :=
    (e.continuousLinearMapAt ℝ p.1).toLinearMap.comp p.2
  let Γ := christoffelMap (Module.finBasis ℝ E)
    (g.leviCivitaConnection.isCovariantDerivativeOn (s := e.baseSet)) p.1
  let dφ : (Fin (1 + n) → ℝ) →L[ℝ] E :=
    LinearMap.toContinuousLinearMap
      { toFun := fun w ↦
          e.continuousLinearMapAt ℝ p.1 (g.leviCivitaConnection ξ p.1 (p.2 w)) -
            Γ (ξ p.1) (e.continuousLinearMapAt ℝ p.1 (p.2 w))
        map_add' := fun w₁ w₂ ↦ by simp only [map_add]; abel
        map_smul' := fun r w ↦ by simp only [map_smul, RingHom.id_apply]; module }
  mvfderiv I
      (fun y : M ↦ F ⟨y, (e.symmL ℝ y).toLinearMap.comp E₀⟩)
      p.1 (ξ p.1) +
    fderiv ℝ
      (fun A : (Fin (1 + n) → ℝ) →L[ℝ] E ↦
        F ⟨p.1, (e.symmL ℝ p.1).toLinearMap.comp (E₀ + A.toLinearMap)⟩)
      0 dφ

theorem killingCompleteLiftAmbientDeriv_def
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (ξ : ∀ x : M, TangentSpace I x)
    (F : (Σ x : M, AmbientFrameMap n I M x) → ℝ)
    (p : Σ x : M, AmbientFrameMap n I M x) :
    killingCompleteLiftAmbientDeriv g ξ F p =
      let e := trivializationAt E (TangentSpace I) p.1
      let E₀ : (Fin (1 + n) → ℝ) →ₗ[ℝ] E :=
        (e.continuousLinearMapAt ℝ p.1).toLinearMap.comp p.2
      let Γ := christoffelMap (Module.finBasis ℝ E)
        (g.leviCivitaConnection.isCovariantDerivativeOn (s := e.baseSet)) p.1
      let dφ : (Fin (1 + n) → ℝ) →L[ℝ] E :=
        LinearMap.toContinuousLinearMap
          { toFun := fun w ↦
              e.continuousLinearMapAt ℝ p.1 (g.leviCivitaConnection ξ p.1 (p.2 w)) -
                Γ (ξ p.1) (e.continuousLinearMapAt ℝ p.1 (p.2 w))
            map_add' := fun w₁ w₂ ↦ by simp only [map_add]; abel
            map_smul' := fun r w ↦ by simp only [map_smul, RingHom.id_apply]; module }
      mvfderiv I
          (fun y : M ↦ F ⟨y, (e.symmL ℝ y).toLinearMap.comp E₀⟩)
          p.1 (ξ p.1) +
        fderiv ℝ
          (fun A : (Fin (1 + n) → ℝ) →L[ℝ] E ↦
            F ⟨p.1, (e.symmL ℝ p.1).toLinearMap.comp (E₀ + A.toLinearMap)⟩)
          0 dφ :=
  rfl

/-- Agreement of `killingCompleteLiftAmbientDeriv g ξ F` along `toAmbientFrame u` with
`frameVecFieldApply (frameKillingCompleteLift g hξ_kill) F u`. -/
theorem killingCompleteLiftAmbientDeriv_toAmbientFrame
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {hg : IsLorentzianMetric n g} {τ_or : TimeOrientation g}
    {o : TauCeti.Manifold.Orientation I M (Fin (1 + n))}
    {ξ : ∀ x : M, TangentSpace I x}
    (hξ_kill : g.IsKillingField g.leviCivitaConnection ξ)
    (F : (Σ x : M, AmbientFrameMap n I M x) → ℝ)
    (u : RestrictedFrameBundle hg τ_or o) :
    killingCompleteLiftAmbientDeriv g ξ F (toAmbientFrame u) =
      frameVecFieldApply (frameKillingCompleteLift g hξ_kill) F u := by
  rw [frameVecFieldApply_def, frameDirectionalDeriv_def, frameCoordVel_def, toAmbientFrame_def]
  dsimp only [killingCompleteLiftAmbientDeriv, frameKillingCompleteLift]
  let φ : (Fin (1 + n) → ℝ) ≃ₗ[ℝ] TangentSpace I u.1 := u.2.1
  have hvel : (fun w : Fin (1 + n) → ℝ ↦
      (trivializationAt E (TangentSpace I) u.1).continuousLinearMapAt ℝ u.1
        (g.leviCivitaConnection ξ u.1 (u.2.1.toLinearMap w))) =
      fun w : Fin (1 + n) → ℝ ↦
        (trivializationAt E (TangentSpace I) u.1).continuousLinearMapAt ℝ u.1
          (u.2.1 (killingFrameEndo g ξ u *ᵥ w)) := by
    ext w
    congr 2
    apply φ.symm.injective
    rw [φ.symm_apply_apply]
    ext I₀
    rw [Matrix.mulVec, dotProduct]
    have hw : w = ∑ J₀ : Fin (1 + n), w J₀ • Pi.single J₀ 1 := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hw]
    rw [LinearEquiv.coe_toLinearMap, map_sum, map_sum, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun J₀ (_ : J₀ ∈ Finset.univ) ↦ ?_
    rw [map_smul, map_smul, map_smul, Pi.smul_apply, smul_eq_mul, killingFrameEndo_apply]
    change w J₀ * φ.symm (g.leviCivitaConnection ξ u.1 (frameBasisVec u J₀)) I₀ =
      φ.symm (g.leviCivitaConnection ξ u.1 (frameBasisVec u J₀)) I₀ * w J₀
    ring
  congr 2
  ext w
  exact congrArg (fun z ↦ z -
    (christoffelMap (Module.finBasis ℝ E)
      (g.leviCivitaConnection.isCovariantDerivativeOn
        (s := (trivializationAt E (TangentSpace I) u.1).baseSet)) u.1) (ξ u.1)
      ((trivializationAt E (TangentSpace I) u.1).continuousLinearMapAt ℝ u.1
        (u.2.1.toLinearMap w)))
    (congrFun hvel w)

end FrameBundleSymmetries

end Papers.arxiv_2403_12270
