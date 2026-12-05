module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Basquens, Antonio Lasanta, Emanuel
   Mompó, Valle Varo, Eduardo J. S. Villaseñor, "Spacetime symmetries and geometric diffusion",
   arXiv:2403.12270 (v1), https://arxiv.org/abs/2403.12270, DOI:
   https://doi.org/10.1088/1751-8121/ad5a57. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See Papers/arxiv-2403.12270/README.md and
   README.md#formalization-notes.
-/

public import Papers.arxiv_2403_12270.CurrentsAndConservation

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
import Mathlib.MeasureTheory.Group.Integral
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Coordinate.Frame

/-!
# Cauchy Hypersurface Flux Conservation & Hyperbolic Green-Flux Regularity on `DeSitterSpace n`

1. **Genuine Cauchy hypersurface particle-flux conservation (`\label{J_conserved}`)**:
   `spacetimeDivergence_deSitterMetric_eq`, `cauchy_particle_flux_conserved`, and
   `cauchy_particle_flux_conserved_comovingPatch` on `DeSitterSpace n`.
2. **Hyperbolic radial flux identity & `L¹` Green-flux bounds**:
   `massShellLaplacianFlux_comp_timeCoord`, `integrable_laplacianFlux_deSitterExponential`,
   `integrable_laplacianFlux_mul_log_deSitterExponential`, and
   `integrable_greenFlux_deSitterExponential`.
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold MeasureTheory Metric Set
open Topology TauCeti TauCeti.Manifold
open scoped BigOperators ContDiff ENNReal Manifold Matrix Papers.arxiv_2403_12270

namespace Papers.arxiv_2403_12270

/-! ### 1. Genuine Cauchy Hypersurface Flux Conservation (`\label{J_conserved}`) -/

section CauchyFluxConservation

/-- Induced Riemannian hypersurface measure `vol_{Σ_t} = e^{n H t} d^n y` on the cosmic time slice
`Σ_t = {x ∈ DeSitterSpace n | x_0 = t}` (`x = prependCoord t y`). -/
@[expose] def deSitterCauchyMeasure (n : ℕ) (H t : ℝ) : Measure (DeSitterSpace n) :=
  (ENNReal.ofReal (Real.exp ((n : ℝ) * H * t)) • (volume : Measure (Fin n → ℝ))).map
    (prependCoord t)

/-- Induced Riemannian hypersurface measure on a comoving patch `Q ⊆ ℝ^n` at cosmic time `t`. -/
@[expose] def deSitterPatchCauchyMeasure (n : ℕ) (H : ℝ) (Q : Set (Fin n → ℝ)) (t : ℝ) :
    Measure (DeSitterSpace n) :=
  (ENNReal.ofReal (Real.exp ((n : ℝ) * H * t)) • (volume.restrict Q)).map (prependCoord t)

theorem deSitterPatchCauchyMeasure_def (n : ℕ) (H : ℝ) (Q : Set (Fin n → ℝ)) (t : ℝ) :
    deSitterPatchCauchyMeasure n H Q t =
      (ENNReal.ofReal (Real.exp ((n : ℝ) * H * t)) • (volume.restrict Q)).map (prependCoord t) :=
  rfl

/-- Past-pointing unit normal `-∂_0` on `DeSitterSpace n`, satisfying
`g_x(X_x, deSitterCauchyNormal n x) = X^0(x)` (`g(-∂_0, v) = v^0 > 0` for future-pointing `v`). -/
@[expose] def deSitterCauchyNormal (n : ℕ) (x : DeSitterSpace n) :
    TangentSpace 𝓘(ℝ, DeSitterSpace n) x :=
  deSitterToTangent x (-deSitterStdVec n 0)

private lemma measurable_prependCoord_const {n : ℕ} (t : ℝ) :
    Measurable (prependCoord t : (Fin n → ℝ) → DeSitterSpace n) := by
  refine measurable_pi_iff.mpr ?_
  rintro ⟨_ | i, hi⟩
  · have h0 : (⟨0, hi⟩ : Fin (1 + n)) = 0 := rfl
    rw [h0]
    exact measurable_const
  · let j : Fin n := ⟨i, by omega⟩
    have hK : (⟨i + 1, hi⟩ : Fin (1 + n)) = Fin.natAdd 1 j := Fin.ext (Nat.add_comm i 1)
    simp_rw [hK, prependCoord_natAdd]
    exact measurable_pi_apply (X := fun _ : Fin n ↦ ℝ) j

private lemma trivializationAt_deSitter_symm_local (n : ℕ) (x y u : DeSitterSpace n) :
    (trivializationAt (DeSitterSpace n) (TangentSpace 𝓘(ℝ, DeSitterSpace n)) x).symm y u =
      deSitterToTangent y u := by
  let e := trivializationAt (DeSitterSpace n) (TangentSpace 𝓘(ℝ, DeSitterSpace n)) x
  have hy : y ∈ e.baseSet := by simp [e]
  have h := e.symm_apply_apply_mk hy (deSitterToTangent y u)
  rwa [trivializationAt_model_space_apply] at h

/-- **Coordinate formula for `spacetimeDivergence` on `DeSitterSpace n`**:
`(div_g X)(x) = ∂_0 X^0(x) + n H X^0(x) + ∑_{i=1}^n ∂_{1+i} X^{1+i}(x)`. -/
theorem spacetimeDivergence_deSitterMetric_eq (n : ℕ) (H : ℝ)
    {X : (y : DeSitterSpace n) → TangentSpace 𝓘(ℝ, DeSitterSpace n) y}
    {x : DeSitterSpace n}
    (hX : MDifferentiableAt 𝓘(ℝ, DeSitterSpace n) (𝓘(ℝ, DeSitterSpace n)).tangent (T% X) x) :
    spacetimeDivergence (deSitterMetric n H) X x =
      fderiv ℝ (fun y : DeSitterSpace n ↦ tangentToModel (X y) 0) x (deSitterStdVec n 0) +
        (n : ℝ) * H * tangentToModel (X x) 0 +
        ∑ i : Fin n,
          fderiv ℝ (fun y : DeSitterSpace n ↦ tangentToModel (X y) (Fin.natAdd 1 i)) x
            (deSitterStdVec n (Fin.natAdd 1 i)) := by
  have : IsManifold 𝓘(ℝ, DeSitterSpace n) (minSmoothness ℝ 2) (DeSitterSpace n) :=
    IsManifold.of_le (n := ∞) (by simp)
  let e₀ := trivializationAt (DeSitterSpace n) (TangentSpace 𝓘(ℝ, DeSitterSpace n)) x
  have hx_base : x ∈ e₀.baseSet := by simp [e₀]
  let X_raw : DeSitterSpace n → DeSitterSpace n := fun y ↦ tangentToModel (X y)
  have hX_raw_eq : (fun y ↦ (e₀ ⟨y, X y⟩).2) = X_raw := by
    ext y K; simp [e₀, X_raw, tangentToModel_def]
  have hX_md : MDifferentiableAt 𝓘(ℝ, DeSitterSpace n) 𝓘(ℝ, DeSitterSpace n) X_raw x := by
    rw [← hX_raw_eq]
    exact (e₀.mdifferentiableAt_section_iff 𝓘(ℝ, DeSitterSpace n) _ hx_base).mp hX
  have hX_diff : DifferentiableAt ℝ X_raw x := mdifferentiableAt_iff_differentiableAt.mp hX_md
  have hsymm_eq : (fun y ↦ e₀.symm y (X_raw y)) = X :=
    funext fun y ↦ trivializationAt_deSitter_symm_local n x y (X_raw y)
  have hconn_at : ∀ u : DeSitterSpace n,
      tangentToModel ((deSitterMetric n H).leviCivitaConnection X x (deSitterToTangent x u)) =
        fderiv ℝ X_raw x u + deSitterChristoffel n H x u (X_raw x) := by
    intro u
    have hcov := covariantDerivative_symm_comp_apply_symm (Module.finBasis ℝ (DeSitterSpace n))
      ((deSitterMetric n H).leviCivitaConnection.isCovariantDerivativeOn (s := e₀.baseSet))
      hx_base hX_md u
    rw [hsymm_eq, trivializationAt_deSitter_symm_local n x x u,
      christoffelMap_deSitterMetric n H x (X_raw x) u,
      trivializationAt_deSitter_symm_local n x x _] at hcov
    rw [hcov]
    have hmvf : mvfderiv 𝓘(ℝ, DeSitterSpace n) X_raw x (deSitterToTangent x u) =
        fderiv ℝ X_raw x u := by
      rw [mvfderiv_eq_fderiv]; rfl
    rw [hmvf]; rfl
  have hproj_fd : ∀ (K : Fin (1 + n)) (u : DeSitterSpace n),
      (fderiv ℝ X_raw x u) K = fderiv ℝ (fun y ↦ X_raw y K) x u := by
    intro K u
    have hc := ((deSitterProj n K).hasFDerivAt.comp x hX_diff.hasFDerivAt).fderiv
    have hfun : (deSitterProj n K ∘ X_raw) = fun y ↦ X_raw y K := rfl
    rw [← hfun, hc]
    rfl
  let b_x : Module.Basis (Fin (1 + n)) ℝ (TangentSpace 𝓘(ℝ, DeSitterSpace n) x) :=
    (Pi.basisFun ℝ (Fin (1 + n))).map (deSitterFrameEquiv n H x)
  have hb_orth : ∀ I₁ J₁ : Fin (1 + n),
      deSitterMetric n H x (b_x I₁) (b_x J₁) = if I₁ = J₁ then minkowskiSign n I₁ else 0 := by
    intro I₁ J₁
    dsimp only [b_x]
    rw [Module.Basis.map_apply, Module.Basis.map_apply, Pi.basisFun_apply, Pi.basisFun_apply,
      (isOrthochronousFrame_deSitterFrameEquiv n H x).1 I₁ J₁,
      minkowskiMetricMatrix_def, Matrix.diagonal_apply]
  have hε_sq : ∀ K : Fin (1 + n), (minkowskiSign n K) ^ 2 = 1 := fun K ↦ by
    rw [sq]; exact minkowskiSign_mul_self n K
  rw [spacetimeDivergence_eq_divVec,
    divVec_eq_sum_pseudoOrthonormal _ _ X x b_x (minkowskiSign n) hε_sq hb_orth,
    sum_fin_one_add]
  have hterm0 :
      minkowskiSign n 0 *
          deSitterMetric n H x ((deSitterMetric n H).leviCivitaConnection X x (b_x 0)) (b_x 0) =
        fderiv ℝ (fun y ↦ X_raw y 0) x (deSitterStdVec n 0) := by
    have hb0 : b_x 0 = deSitterToTangent x (deSitterStdVec n 0) := by
      dsimp only [b_x]
      rw [Module.Basis.map_apply, Pi.basisFun_apply]
      refine congrArg (deSitterToTangent x) ?_
      change deSitterFrameRaw n H x (Pi.single 0 1) = deSitterStdVec n 0
      ext ⟨_ | j, hj⟩
      · have h0 : (⟨0, hj⟩ : Fin (1 + n)) = 0 := rfl
        rw [h0, deSitterFrameRaw_zero, deSitterStdVec_apply]
      · let j' : Fin n := ⟨j, by omega⟩
        have hK : (⟨j + 1, hj⟩ : Fin (1 + n)) = Fin.natAdd 1 j' := Fin.ext (Nat.add_comm j 1)
        have hne : Fin.natAdd 1 j' ≠ (0 : Fin (1 + n)) := by
          intro h; have hv := congrArg Fin.val h; dsimp [Fin.natAdd] at hv; omega
        rw [hK, deSitterFrameRaw_natAdd, deSitterStdVec_apply, Pi.single_eq_of_ne hne, mul_zero]
    rw [hb0, minkowskiSign_zero, deSitterMetric_apply, hconn_at (deSitterStdVec n 0)]
    have hsp : (∑ i : Fin n,
        (fderiv ℝ X_raw x (deSitterStdVec n 0) +
          deSitterChristoffel n H x (deSitterStdVec n 0) (X_raw x)) (Fin.natAdd 1 i) *
          (tangentToModel (deSitterToTangent x (deSitterStdVec n 0))) (Fin.natAdd 1 i)) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hne : Fin.natAdd 1 i ≠ (0 : Fin (1 + n)) := by
        intro h; have hv := congrArg Fin.val h; dsimp [Fin.natAdd] at hv; omega
      change _ * deSitterStdVec n 0 (Fin.natAdd 1 i) = 0
      rw [deSitterStdVec_apply, Pi.single_eq_of_ne hne, mul_zero]
    rw [hsp, mul_zero, add_zero]
    change (-1 : ℝ) * (-((fderiv ℝ X_raw x (deSitterStdVec n 0) 0 +
      deSitterChristoffel n H x (deSitterStdVec n 0) (X_raw x) 0)) *
      deSitterStdVec n 0 0) = _
    rw [deSitterStdVec_apply, Pi.single_eq_same, deSitterChristoffel_zero]
    have hchr0 : (∑ i : Fin n, deSitterStdVec n 0 (Fin.natAdd 1 i) * X_raw x (Fin.natAdd 1 i)) =
        0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hne : Fin.natAdd 1 i ≠ (0 : Fin (1 + n)) := by
        intro h; have hv := congrArg Fin.val h; dsimp [Fin.natAdd] at hv; omega
      rw [deSitterStdVec_apply, Pi.single_eq_of_ne hne, zero_mul]
    rw [hchr0, mul_zero, add_zero, hproj_fd 0]
    ring
  have htermi : ∀ i : Fin n,
      minkowskiSign n (Fin.natAdd 1 i) *
          deSitterMetric n H x
            ((deSitterMetric n H).leviCivitaConnection X x (b_x (Fin.natAdd 1 i)))
            (b_x (Fin.natAdd 1 i)) =
        H * X_raw x 0 +
          fderiv ℝ (fun y ↦ X_raw y (Fin.natAdd 1 i)) x (deSitterStdVec n (Fin.natAdd 1 i)) := by
    intro i
    let s : ℝ := Real.exp (-H * x 0)
    have hbi : b_x (Fin.natAdd 1 i) =
        deSitterToTangent x (s • deSitterStdVec n (Fin.natAdd 1 i)) := by
      dsimp only [b_x, s]
      rw [Module.Basis.map_apply, Pi.basisFun_apply]
      refine congrArg (deSitterToTangent x) ?_
      change deSitterFrameRaw n H x (Pi.single (Fin.natAdd 1 i) 1) =
        Real.exp (-H * x 0) • deSitterStdVec n (Fin.natAdd 1 i)
      ext ⟨_ | j, hj⟩
      · have h0 : (⟨0, hj⟩ : Fin (1 + n)) = 0 := rfl
        have hne : (0 : Fin (1 + n)) ≠ Fin.natAdd 1 i := by
          intro h; have hv := congrArg Fin.val h; dsimp [Fin.natAdd] at hv; omega
        rw [h0, deSitterFrameRaw_zero, Pi.smul_apply, deSitterStdVec_apply,
          Pi.single_eq_of_ne hne, smul_zero]
      · let j' : Fin n := ⟨j, by omega⟩
        have hK : (⟨j + 1, hj⟩ : Fin (1 + n)) = Fin.natAdd 1 j' := Fin.ext (Nat.add_comm j 1)
        rw [hK, deSitterFrameRaw_natAdd, Pi.smul_apply, deSitterStdVec_apply, smul_eq_mul]
    rw [hbi, minkowskiSign_natAdd, one_mul, deSitterMetric_apply,
      hconn_at (s • deSitterStdVec n (Fin.natAdd 1 i))]
    have h0_van :
        (tangentToModel (deSitterToTangent x (s • deSitterStdVec n (Fin.natAdd 1 i)))) 0 = 0 := by
      have hne : (0 : Fin (1 + n)) ≠ Fin.natAdd 1 i := by
        intro h; have hv := congrArg Fin.val h; dsimp [Fin.natAdd] at hv; omega
      change s * deSitterStdVec n (Fin.natAdd 1 i) 0 = 0
      rw [deSitterStdVec_apply, Pi.single_eq_of_ne hne, mul_zero]
    rw [h0_van, mul_zero, zero_add]
    have hsp :
        (∑ j : Fin n,
          (fderiv ℝ X_raw x (s • deSitterStdVec n (Fin.natAdd 1 i)) +
            deSitterChristoffel n H x (s • deSitterStdVec n (Fin.natAdd 1 i)) (X_raw x))
            (Fin.natAdd 1 j) *
            (tangentToModel (deSitterToTangent x (s • deSitterStdVec n (Fin.natAdd 1 i))))
              (Fin.natAdd 1 j)) =
        s ^ 2 *
          (fderiv ℝ (fun y ↦ X_raw y (Fin.natAdd 1 i)) x (deSitterStdVec n (Fin.natAdd 1 i)) +
            H * X_raw x 0) := by
      rw [Finset.sum_eq_single i]
      · have hf_s : (fderiv ℝ X_raw x (s • deSitterStdVec n (Fin.natAdd 1 i))) (Fin.natAdd 1 i) =
            s * fderiv ℝ (fun y ↦ X_raw y (Fin.natAdd 1 i)) x
              (deSitterStdVec n (Fin.natAdd 1 i)) := by
          rw [map_smul, Pi.smul_apply, smul_eq_mul, hproj_fd (Fin.natAdd 1 i)]
        have hc_s : deSitterChristoffel n H x (s • deSitterStdVec n (Fin.natAdd 1 i)) (X_raw x)
            (Fin.natAdd 1 i) = s * (H * X_raw x 0) := by
          have hne0 : (0 : Fin (1 + n)) ≠ Fin.natAdd 1 i := by
            intro h; have hv := congrArg Fin.val h; dsimp [Fin.natAdd] at hv; omega
          rw [deSitterChristoffel_natAdd, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
            deSitterStdVec_apply, Pi.single_eq_of_ne hne0, deSitterStdVec_apply, Pi.single_eq_same]
          ring
        change ((fderiv ℝ X_raw x (s • deSitterStdVec n (Fin.natAdd 1 i))) (Fin.natAdd 1 i) +
            deSitterChristoffel n H x (s • deSitterStdVec n (Fin.natAdd 1 i)) (X_raw x)
              (Fin.natAdd 1 i)) *
            (s * deSitterStdVec n (Fin.natAdd 1 i) (Fin.natAdd 1 i)) = _
        rw [hf_s, hc_s, deSitterStdVec_apply, Pi.single_eq_same]
        ring
      · intro j _ hji
        have hnej : Fin.natAdd 1 j ≠ Fin.natAdd 1 i :=
          fun h ↦ hji ((Fin.natAdd_injective n 1) h)
        change _ * (s * deSitterStdVec n (Fin.natAdd 1 i) (Fin.natAdd 1 j)) = 0
        rw [deSitterStdVec_apply, Pi.single_eq_of_ne hnej, mul_zero, mul_zero]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [hsp]
    have hexp_cancel : Real.exp (2 * H * x 0) * s ^ 2 = 1 := by
      dsimp only [s]
      rw [sq, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
      have hz : 2 * H * x 0 + -H * x 0 + -H * x 0 = 0 := by ring
      rw [hz, Real.exp_zero]
    rw [← mul_assoc, hexp_cancel, one_mul]
    ring
  rw [hterm0, Finset.sum_congr rfl fun i _ ↦ htermi i, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_fin, nsmul_eq_mul]
  dsimp only [X_raw]
  ring

/-- **Genuine Cauchy Hypersurface Particle-Flux Conservation (`\label{J_conserved}`,
`main.tex:767, 796`) on `DeSitterSpace n` (Minkowski / flat-FLRW / de Sitter)**:
For any Fokker–Planck solution `f` whose particle current `𝒥` is `C¹` with `L¹(ℝ^n)` spatial
components and spatial derivatives on each slice `Σ_t`, `div_particleCurrent_eq_zero`
(`div_g 𝒥 = 0`), `spacetimeDivergence_deSitterMetric_eq`, spatial `ℝ^n` divergence integration, and
parametric differentiation under `∫_{ℝ^n}` prove equality of `cauchyParticleFlux` at `t₁` and `t₂`
with ZERO `hstokes`, `hehlers`, or `hibp` equality binders. -/
theorem cauchy_particle_flux_conserved
    {n : ℕ} {H m σ : ℝ} (hm : 0 < m)
    (f : TotalSpace (DeSitterSpace n)
      (TangentSpace 𝓘(ℝ, DeSitterSpace n) (M := DeSitterSpace n)) → ℝ)
    (hf_int : ∀ (x : DeSitterSpace n)
        (α : TangentSpace 𝓘(ℝ, DeSitterSpace n) x →ₗ[ℝ] ℝ),
      Integrable (fun w : MassShellFiber (deSitterTimeOrientation n H) m x ↦
        α w.1 * f ⟨x, w.1⟩)
        (massShellHyperbolicMeasure (deSitterIsLorentzianMetric n H)
          (deSitterTimeOrientation n H) hm x))
    (hfp : SatisfiesMassShellFokkerPlanck
      (hg := deSitterIsLorentzianMetric n H) (τ_or := deSitterTimeOrientation n H)
      (o := deSitterOrientation n) (deSitterMetric n H) m σ f)
    {C_dom : DeSitterSpace n → ℝ} {c_exp : DeSitterSpace n → ℝ}
    {k_deg : DeSitterSpace n → ℕ} {U_dom : DeSitterSpace n → Set (DeSitterSpace n)}
    (hU_dom : ∀ x, U_dom x ∈ 𝓝 x) (hc_exp : ∀ x, 0 < c_exp x)
    (hΦ_c1 : ∀ x, ∀ y ∈ U_dom x, ∀ v : MassShellFiber (deSitterTimeOrientation n H) m y,
      ContDiffAt ℝ 1 (chartTrivializedScalar (I := 𝓘(ℝ, DeSitterSpace n)) x f)
        (extChartAt 𝓘(ℝ, DeSitterSpace n) x y,
          (trivializationAt (DeSitterSpace n)
            (TangentSpace 𝓘(ℝ, DeSitterSpace n)) x ⟨y, v.1⟩).2))
    (hΦ_dom : ∀ x, ∀ y ∈ U_dom x, ∀ v : MassShellFiber (deSitterTimeOrientation n H) m y,
      ‖fderiv ℝ (chartTrivializedScalar (I := 𝓘(ℝ, DeSitterSpace n)) x f)
          (extChartAt 𝓘(ℝ, DeSitterSpace n) x y,
            (trivializationAt (DeSitterSpace n)
              (TangentSpace 𝓘(ℝ, DeSitterSpace n)) x ⟨y, v.1⟩).2)‖ ≤
        C_dom x * (-deSitterMetric n H y (deSitterTimeOrientation n H y) v.1) ^ (k_deg x) *
          Real.exp (-(c_exp x) * (-deSitterMetric n H y (deSitterTimeOrientation n H y) v.1)))
    (hf_c2 : ∀ x, ContDiff ℝ 2 (fun z : DeSitterSpace n ↦ f ⟨x, z⟩))
    (hW_int : ∀ x (i : Fin n), Integrable (massShellLaplacianFlux m
      (fun w' ↦ f ⟨x, (massShellCoordHomeomorph (deSitterIsLorentzianMetric n H)
        (isOrthochronousFrame_deSitterFrameEquiv n H x) hm w').1⟩) i) volume)
    (hdW_int : ∀ x (i : Fin n), Integrable (fun w : Fin n → ℝ ↦
      fderiv ℝ (massShellLaplacianFlux m
        (fun w' ↦ f ⟨x, (massShellCoordHomeomorph (deSitterIsLorentzianMetric n H)
          (isOrthochronousFrame_deSitterFrameEquiv n H x) hm w').1⟩) i) w (Pi.single i 1)) volume)
    (hJ_c1 : ContDiff ℝ 1 (fun x : DeSitterSpace n ↦
      tangentToModel (particleCurrentVec (deSitterMetric n H)
        (hg := deSitterIsLorentzianMetric n H) (τ_or := deSitterTimeOrientation n H)
        hm f hf_int x)))
    (hJ0_int : ∀ t : ℝ, Integrable (fun y : Fin n → ℝ ↦
      tangentToModel (particleCurrentVec (deSitterMetric n H)
        (hg := deSitterIsLorentzianMetric n H) (τ_or := deSitterTimeOrientation n H)
        hm f hf_int (prependCoord t y)) 0) volume)
    (hJi_int : ∀ (t : ℝ) (i : Fin n), Integrable (fun y : Fin n → ℝ ↦
      tangentToModel (particleCurrentVec (deSitterMetric n H)
        (hg := deSitterIsLorentzianMetric n H) (τ_or := deSitterTimeOrientation n H)
        hm f hf_int (prependCoord t y)) (Fin.natAdd 1 i)) volume)
    (hdJi_int : ∀ (t : ℝ) (i : Fin n), Integrable (fun y : Fin n → ℝ ↦
      fderiv ℝ (fun z : Fin n → ℝ ↦
        tangentToModel (particleCurrentVec (deSitterMetric n H)
          (hg := deSitterIsLorentzianMetric n H) (τ_or := deSitterTimeOrientation n H)
          hm f hf_int (prependCoord t z)) (Fin.natAdd 1 i)) y (Pi.single i 1)) volume)
    {B_dt : ℝ → (Fin n → ℝ) → ℝ} (hB_dt_int : ∀ t₀ : ℝ, Integrable (B_dt t₀) volume)
    (hdt_dom : ∀ t₀ : ℝ, ∀ᶠ s in 𝓝 t₀, ∀ y : Fin n → ℝ,
      |deriv (fun r ↦ Real.exp ((n : ℝ) * H * r) *
        tangentToModel (particleCurrentVec (deSitterMetric n H)
          (hg := deSitterIsLorentzianMetric n H) (τ_or := deSitterTimeOrientation n H)
          hm f hf_int (prependCoord r y)) 0) s| ≤ B_dt t₀ y)
    (t₁ t₂ : ℝ) :
    cauchyParticleFlux (deSitterMetric n H)
        (hg := deSitterIsLorentzianMetric n H) (τ_or := deSitterTimeOrientation n H)
        hm f hf_int (deSitterCauchyMeasure n H t₂) (deSitterCauchyNormal n) =
      cauchyParticleFlux (deSitterMetric n H)
        (hg := deSitterIsLorentzianMetric n H) (τ_or := deSitterTimeOrientation n H)
        hm f hf_int (deSitterCauchyMeasure n H t₁) (deSitterCauchyNormal n) := by
  let J := particleCurrentVec (deSitterMetric n H)
    (hg := deSitterIsLorentzianMetric n H) (τ_or := deSitterTimeOrientation n H) hm f hf_int
  have hdiv_zero : ∀ x : DeSitterSpace n,
      MDifferentiableAt 𝓘(ℝ, DeSitterSpace n) (𝓘(ℝ, DeSitterSpace n)).tangent (T% J) x ∧
        spacetimeDivergence (deSitterMetric n H) J x = 0 :=
    fun x ↦ div_particleCurrent_eq_zero hm ⟨deSitterRestrictedFrame n H x⟩
      (isOrthochronousFrame_deSitterFrameEquiv n H x) f hf_int hfp
      (hU_dom x) (hc_exp x) (hΦ_c1 x) (hΦ_dom x) (hf_c2 x) (hW_int x) (hdW_int x)
  have hpair_normal : ∀ x : DeSitterSpace n,
      deSitterMetric n H x (J x) (deSitterCauchyNormal n x) = tangentToModel (J x) 0 := by
    intro x
    rw [deSitterMetric_apply]
    have hsp : (∑ i : Fin n,
        (tangentToModel (J x)) (Fin.natAdd 1 i) *
          (tangentToModel (deSitterCauchyNormal n x)) (Fin.natAdd 1 i)) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hne : Fin.natAdd 1 i ≠ (0 : Fin (1 + n)) := by
        intro h; have hv := congrArg Fin.val h; dsimp [Fin.natAdd] at hv; omega
      change _ * (-deSitterStdVec n 0 (Fin.natAdd 1 i)) = 0
      rw [deSitterStdVec_apply, Pi.single_eq_of_ne hne, neg_zero, mul_zero]
    rw [hsp, mul_zero, add_zero]
    change -(tangentToModel (J x) 0) * (-deSitterStdVec n 0 0) = _
    rw [deSitterStdVec_apply, Pi.single_eq_same]; ring
  have hflux_eq : ∀ t : ℝ,
      cauchyParticleFlux (deSitterMetric n H)
          (hg := deSitterIsLorentzianMetric n H) (τ_or := deSitterTimeOrientation n H)
          hm f hf_int (deSitterCauchyMeasure n H t) (deSitterCauchyNormal n) =
        m⁻¹ * ∫ y : Fin n → ℝ,
          Real.exp ((n : ℝ) * H * t) * tangentToModel (J (prependCoord t y)) 0 ∂volume := by
    intro t
    have hmeas_g : AEStronglyMeasurable
        (fun x : DeSitterSpace n ↦ deSitterMetric n H x (J x) (deSitterCauchyNormal n x))
        (deSitterCauchyMeasure n H t) := by
      have hcont : Continuous (fun x : DeSitterSpace n ↦ tangentToModel (J x) 0) :=
        (deSitterProj n 0).continuous.comp hJ_c1.continuous
      rw [funext hpair_normal]
      exact hcont.aestronglyMeasurable
    rw [cauchyParticleFlux_def, deSitterCauchyMeasure,
      MeasureTheory.integral_map (measurable_prependCoord_const t).aemeasurable hmeas_g,
      MeasureTheory.integral_smul_measure, ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul,
      ← integral_const_mul]
    congr 1
    exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by dsimp only; rw [hpair_normal])
  rw [hflux_eq t₂, hflux_eq t₁]
  congr 1
  let F_t : ℝ → (Fin n → ℝ) → ℝ :=
    fun t y ↦ Real.exp ((n : ℝ) * H * t) * tangentToModel (J (prependCoord t y)) 0
  let F'_t : ℝ → (Fin n → ℝ) → ℝ := fun t y ↦ deriv (fun s ↦ F_t s y) t
  have hprep_t_hd : ∀ (y : Fin n → ℝ) (t : ℝ),
      HasDerivAt (fun s : ℝ ↦ prependCoord s y) (deSitterStdVec n 0) t := by
    intro y t
    rw [hasDerivAt_pi]
    rintro ⟨_ | i, hi⟩
    · have h0 : (⟨0, hi⟩ : Fin (1 + n)) = 0 := rfl
      simp_rw [h0, prependCoord_zero, deSitterStdVec_apply, Pi.single_eq_same]
      change HasDerivAt id 1 t
      exact hasDerivAt_id t
    · let j : Fin n := ⟨i, by omega⟩
      have hK : (⟨i + 1, hi⟩ : Fin (1 + n)) = Fin.natAdd 1 j := Fin.ext (Nat.add_comm i 1)
      have hne : Fin.natAdd 1 j ≠ (0 : Fin (1 + n)) := by
        intro h; have hv := congrArg Fin.val h; dsimp [Fin.natAdd] at hv; omega
      simpa [hK, prependCoord_natAdd, deSitterStdVec_apply, Pi.single_eq_of_ne hne] using
        hasDerivAt_const t (y j)
  have hprep_y_fd : ∀ (t : ℝ) (y : Fin n → ℝ) (i : Fin n),
      HasFDerivAt (prependCoord t : (Fin n → ℝ) → DeSitterSpace n)
        (∑ j : Fin n, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j).smulRight
          (deSitterStdVec n (Fin.natAdd 1 j))) y := by
    intro t y _
    have hsum_fn : (prependCoord t : (Fin n → ℝ) → DeSitterSpace n) =
        fun z ↦ prependCoord t 0 + ∑ j : Fin n, z j • deSitterStdVec n (Fin.natAdd 1 j) := by
      ext z ⟨_ | k, hk⟩
      · have h0 : (⟨0, hk⟩ : Fin (1 + n)) = 0 := rfl
        rw [h0, prependCoord_zero, Pi.add_apply, prependCoord_zero, Finset.sum_apply]
        have hs0 : (∑ j : Fin n, (z j • deSitterStdVec n (Fin.natAdd 1 j)) 0) = 0 := by
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          have hne : (0 : Fin (1 + n)) ≠ Fin.natAdd 1 j := by
            intro h; have hv := congrArg Fin.val h; dsimp [Fin.natAdd] at hv; omega
          rw [Pi.smul_apply, deSitterStdVec_apply, Pi.single_eq_of_ne hne, smul_zero]
        rw [hs0, add_zero]
      · let k' : Fin n := ⟨k, by omega⟩
        have hK : (⟨k + 1, hk⟩ : Fin (1 + n)) = Fin.natAdd 1 k' := Fin.ext (Nat.add_comm k 1)
        rw [hK, prependCoord_natAdd, Pi.add_apply, prependCoord_natAdd, Pi.zero_apply, zero_add,
          Finset.sum_apply, Finset.sum_eq_single k']
        · rw [Pi.smul_apply, deSitterStdVec_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
        · intro j _ hjk
          have hnej : Fin.natAdd 1 k' ≠ Fin.natAdd 1 j :=
            fun h ↦ hjk ((Fin.natAdd_injective n 1) h.symm)
          rw [Pi.smul_apply, deSitterStdVec_apply, Pi.single_eq_of_ne hnej, smul_zero]
        · intro h; exact absurd (Finset.mem_univ k') h
    rw [hsum_fn]
    have h0 := (hasFDerivAt_const (prependCoord t (0 : Fin n → ℝ)) y).add
      (HasFDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
        (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j).hasFDerivAt (x := y)
          ).smul_const (deSitterStdVec n (Fin.natAdd 1 j))).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ ↦ rfl))
    rw [zero_add] at h0
    exact h0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hF_hd : ∀ (t : ℝ) (y : Fin n → ℝ), HasDerivAt (fun s ↦ F_t s y) (F'_t t y) t := by
    intro t y
    have hJ0_c1 : ContDiff ℝ 1 (fun x : DeSitterSpace n ↦ tangentToModel (J x) 0) :=
      (deSitterProj n 0).contDiff.comp hJ_c1
    have h1 : DifferentiableAt ℝ
        ((fun x : DeSitterSpace n ↦ tangentToModel (J x) 0) ∘ fun s ↦ prependCoord s y) t :=
      ((hJ0_c1.differentiable one_ne_zero).differentiableAt (x := prependCoord t y)).comp t
        (hprep_t_hd y t).differentiableAt
    have hexp_d : DifferentiableAt ℝ (fun s : ℝ ↦ Real.exp ((n : ℝ) * H * s)) t :=
      Real.differentiable_exp.differentiableAt.comp t
        (differentiableAt_const _ |>.mul differentiableAt_id)
    exact (hexp_d.mul h1).hasDerivAt
  have hF'_point : ∀ (t : ℝ) (y : Fin n → ℝ),
      F'_t t y =
        -Real.exp ((n : ℝ) * H * t) *
          ∑ i : Fin n,
            fderiv ℝ (fun z : Fin n → ℝ ↦ tangentToModel (J (prependCoord t z)) (Fin.natAdd 1 i))
              y (Pi.single i 1) := by
    intro t y
    let x := prependCoord t y
    have hJ0_c1 : ContDiff ℝ 1 (fun q : DeSitterSpace n ↦ tangentToModel (J q) 0) :=
      (deSitterProj n 0).contDiff.comp hJ_c1
    have hJ0_hd : HasDerivAt (fun s ↦ tangentToModel (J (prependCoord s y)) 0)
        (fderiv ℝ (fun q : DeSitterSpace n ↦ tangentToModel (J q) 0) x (deSitterStdVec n 0)) t :=
      (((hJ0_c1.differentiable one_ne_zero).differentiableAt (x := x)).hasFDerivAt.comp_hasDerivAt
        t (hprep_t_hd y t)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
    have hexp_hd : HasDerivAt (fun s : ℝ ↦ Real.exp ((n : ℝ) * H * s))
        (((n : ℝ) * H) * Real.exp ((n : ℝ) * H * t)) t := by
      have hl : HasDerivAt (fun s : ℝ ↦ (n : ℝ) * H * s) ((n : ℝ) * H) t := by
        simpa using (hasDerivAt_id t).const_mul ((n : ℝ) * H)
      exact ((Real.hasDerivAt_exp ((n : ℝ) * H * t)).comp t hl).congr_deriv (mul_comm _ _)
    have hprod_hd : HasDerivAt (fun s ↦ F_t s y)
        (((n : ℝ) * H * Real.exp ((n : ℝ) * H * t)) * tangentToModel (J x) 0 +
          Real.exp ((n : ℝ) * H * t) *
            fderiv ℝ (fun q : DeSitterSpace n ↦ tangentToModel (J q) 0) x (deSitterStdVec n 0)) t :=
      hexp_hd.mul hJ0_hd
    have hdy_Ji : ∀ i : Fin n,
        fderiv ℝ (fun z : Fin n → ℝ ↦ tangentToModel (J (prependCoord t z)) (Fin.natAdd 1 i))
          y (Pi.single i 1) =
        fderiv ℝ (fun q : DeSitterSpace n ↦ tangentToModel (J q) (Fin.natAdd 1 i)) x
          (deSitterStdVec n (Fin.natAdd 1 i)) := by
      intro i
      have hJi_c1 :
          ContDiff ℝ 1 (fun q : DeSitterSpace n ↦ tangentToModel (J q) (Fin.natAdd 1 i)) :=
        (deSitterProj n (Fin.natAdd 1 i)).contDiff.comp hJ_c1
      have hc := ((hJi_c1.differentiable one_ne_zero).differentiableAt (x := x)).hasFDerivAt.comp
        y (hprep_y_fd t y i)
      change fderiv ℝ
        ((fun q : DeSitterSpace n ↦ tangentToModel (J q) (Fin.natAdd 1 i)) ∘ prependCoord t)
        y (Pi.single i 1) = _
      rw [hc.fderiv]
      simp only [ContinuousLinearMap.comp_apply, FunLike.coe_sum, Finset.sum_apply,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply]
      have hsi : (∑ j : Fin n, (Pi.single i (1 : ℝ) : Fin n → ℝ) j •
          deSitterStdVec n (Fin.natAdd 1 j)) = deSitterStdVec n (Fin.natAdd 1 i) := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [Pi.single_eq_of_ne hji]
        · intro h; exact absurd (Finset.mem_univ i) h
      rw [hsi]
    have hdiv_x := spacetimeDivergence_deSitterMetric_eq n H (hdiv_zero x).1
    rw [(hdiv_zero x).2] at hdiv_x
    dsimp only [F'_t]
    rw [hprod_hd.deriv]
    simp_rw [hdy_Ji]
    have hsum_zero :
        fderiv ℝ (fun q : DeSitterSpace n ↦ tangentToModel (J q) 0) x (deSitterStdVec n 0) +
          (n : ℝ) * H * tangentToModel (J x) 0 +
          ∑ i : Fin n,
            fderiv ℝ (fun q : DeSitterSpace n ↦ tangentToModel (J q) (Fin.natAdd 1 i)) x
              (deSitterStdVec n (Fin.natAdd 1 i)) = 0 := hdiv_x.symm
    linear_combination Real.exp ((n : ℝ) * H * t) * hsum_zero
  let I_fn : ℝ → ℝ := fun t ↦ ∫ y : Fin n → ℝ, F_t t y ∂volume
  have hI_deriv_zero : ∀ t₀ : ℝ, HasDerivAt I_fn 0 t₀ := by
    intro t₀
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff_ball.mp (hdt_dom t₀)
    have hFt_meas : ∀ᶠ s in 𝓝 t₀, AEStronglyMeasurable (F_t s) volume :=
      Filter.Eventually.of_forall fun s ↦ ((hJ0_int s).const_mul _).aestronglyMeasurable
    have hFt0_int : Integrable (F_t t₀) volume := (hJ0_int t₀).const_mul _
    have hF't0_cont : Continuous (F'_t t₀) := by
      rw [funext (hF'_point t₀)]
      refine continuous_const.mul ?_
      suffices ∀ s : Finset (Fin n),
          Continuous (fun y : Fin n → ℝ ↦ ∑ i ∈ s,
            fderiv ℝ (fun z : Fin n → ℝ ↦ tangentToModel (J (prependCoord t₀ z)) (Fin.natAdd 1 i))
              y (Pi.single i 1)) from this Finset.univ
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert i s his ih =>
        simp_rw [Finset.sum_insert his]
        have hc1_y : ContDiff ℝ 1
            (fun z : Fin n → ℝ ↦ tangentToModel (J (prependCoord t₀ z)) (Fin.natAdd 1 i)) := by
          have hp_sm : ContDiff ℝ ∞ (prependCoord t₀ : (Fin n → ℝ) → DeSitterSpace n) := by
            rw [contDiff_pi]
            rintro ⟨_ | k, hk⟩
            · have h0 : (⟨0, hk⟩ : Fin (1 + n)) = 0 := rfl
              simpa [h0, prependCoord_zero] using contDiff_const
            · let k' : Fin n := ⟨k, by omega⟩
              have hK : (⟨k + 1, hk⟩ : Fin (1 + n)) = Fin.natAdd 1 k' := Fin.ext (Nat.add_comm k 1)
              have hc : ContDiff ℝ ∞ (fun z : Fin n → ℝ ↦ z k') :=
                (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) k').contDiff
              simpa [hK, prependCoord_natAdd] using hc
          exact ((deSitterProj n (Fin.natAdd 1 i)).contDiff.comp hJ_c1).comp
            (hp_sm.of_le (by simp))
        exact (((hc1_y.fderiv_right (m := 0) (by simp)).clm_apply contDiff_const).continuous).add ih
    have hhd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (ball_mem_nhds t₀ hδ_pos) hFt_meas hFt0_int hF't0_cont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y s hs ↦ by rw [Real.norm_eq_abs]; exact hδ s hs y)
      (hB_dt_int t₀)
      (Filter.Eventually.of_forall fun y s _ ↦ hF_hd s y)).2
    have hint_F'0 : ∫ y : Fin n → ℝ, F'_t t₀ y ∂volume = 0 := by
      rw [funext (hF'_point t₀), integral_const_mul]
      have hsum_zero :
          (∫ y : Fin n → ℝ, ∑ i : Fin n,
            fderiv ℝ (fun z : Fin n → ℝ ↦ tangentToModel (J (prependCoord t₀ z)) (Fin.natAdd 1 i))
              y (Pi.single i 1) ∂volume) = 0 := by
        have hdiff_i : ∀ (i : Fin n) (y : Fin n → ℝ),
            DifferentiableAt ℝ
              (fun z : Fin n → ℝ ↦
                tangentToModel (J (prependCoord t₀ z)) (Fin.natAdd 1 i)) y := by
          intro i y
          have hJi_d : DifferentiableAt ℝ
              (fun q : DeSitterSpace n ↦ tangentToModel (J q) (Fin.natAdd 1 i))
              (prependCoord t₀ y) :=
            (((deSitterProj n (Fin.natAdd 1 i)).contDiff.comp hJ_c1).differentiable
              one_ne_zero).differentiableAt
          exact hJi_d.comp y (hprep_y_fd t₀ y i).differentiableAt
        exact integral_sum_fderiv_single_eq_zero hdiff_i (hJi_int t₀) (hdJi_int t₀)
      rw [hsum_zero, mul_zero]
    rw [hint_F'0] at hhd
    exact hhd
  exact is_const_of_deriv_eq_zero (fun t ↦ (hI_deriv_zero t).differentiableAt)
    (fun t ↦ (hI_deriv_zero t).deriv) t₂ t₁

/-- **Comoving-patch Cauchy particle-flux conservation (`\label{J_conserved}`, cf. `main.tex:946`)**
on any finite-measure spatial patch `Q ⊆ ℝ^n` for spatially homogeneous / spatially current-free
(`𝒥^{1+i} = 0`) Fokker–Planck solutions on `DeSitterSpace n`. -/
theorem cauchy_particle_flux_conserved_comovingPatch
    {n : ℕ} {H m σ : ℝ} (hm : 0 < m)
    (Q : Set (Fin n → ℝ)) (hQ_meas : MeasurableSet Q) (hQ_fin : volume Q < ⊤)
    (f : TotalSpace (DeSitterSpace n)
      (TangentSpace 𝓘(ℝ, DeSitterSpace n) (M := DeSitterSpace n)) → ℝ)
    (hf_int : ∀ (x : DeSitterSpace n)
        (α : TangentSpace 𝓘(ℝ, DeSitterSpace n) x →ₗ[ℝ] ℝ),
      Integrable (fun w : MassShellFiber (deSitterTimeOrientation n H) m x ↦
        α w.1 * f ⟨x, w.1⟩)
        (massShellHyperbolicMeasure (deSitterIsLorentzianMetric n H)
          (deSitterTimeOrientation n H) hm x))
    (hfp : SatisfiesMassShellFokkerPlanck
      (hg := deSitterIsLorentzianMetric n H) (τ_or := deSitterTimeOrientation n H)
      (o := deSitterOrientation n) (deSitterMetric n H) m σ f)
    {C_dom : DeSitterSpace n → ℝ} {c_exp : DeSitterSpace n → ℝ}
    {k_deg : DeSitterSpace n → ℕ} {U_dom : DeSitterSpace n → Set (DeSitterSpace n)}
    (hU_dom : ∀ x, U_dom x ∈ 𝓝 x) (hc_exp : ∀ x, 0 < c_exp x)
    (hΦ_c1 : ∀ x, ∀ y ∈ U_dom x, ∀ v : MassShellFiber (deSitterTimeOrientation n H) m y,
      ContDiffAt ℝ 1 (chartTrivializedScalar (I := 𝓘(ℝ, DeSitterSpace n)) x f)
        (extChartAt 𝓘(ℝ, DeSitterSpace n) x y,
          (trivializationAt (DeSitterSpace n)
            (TangentSpace 𝓘(ℝ, DeSitterSpace n)) x ⟨y, v.1⟩).2))
    (hΦ_dom : ∀ x, ∀ y ∈ U_dom x, ∀ v : MassShellFiber (deSitterTimeOrientation n H) m y,
      ‖fderiv ℝ (chartTrivializedScalar (I := 𝓘(ℝ, DeSitterSpace n)) x f)
          (extChartAt 𝓘(ℝ, DeSitterSpace n) x y,
            (trivializationAt (DeSitterSpace n)
              (TangentSpace 𝓘(ℝ, DeSitterSpace n)) x ⟨y, v.1⟩).2)‖ ≤
        C_dom x * (-deSitterMetric n H y (deSitterTimeOrientation n H y) v.1) ^ (k_deg x) *
          Real.exp (-(c_exp x) * (-deSitterMetric n H y (deSitterTimeOrientation n H y) v.1)))
    (hf_c2 : ∀ x, ContDiff ℝ 2 (fun z : DeSitterSpace n ↦ f ⟨x, z⟩))
    (hW_int : ∀ x (i : Fin n), Integrable (massShellLaplacianFlux m
      (fun w' ↦ f ⟨x, (massShellCoordHomeomorph (deSitterIsLorentzianMetric n H)
        (isOrthochronousFrame_deSitterFrameEquiv n H x) hm w').1⟩) i) volume)
    (hdW_int : ∀ x (i : Fin n), Integrable (fun w : Fin n → ℝ ↦
      fderiv ℝ (massShellLaplacianFlux m
        (fun w' ↦ f ⟨x, (massShellCoordHomeomorph (deSitterIsLorentzianMetric n H)
          (isOrthochronousFrame_deSitterFrameEquiv n H x) hm w').1⟩) i) w (Pi.single i 1)) volume)
    (hJ_c1 : ContDiff ℝ 1 (fun x : DeSitterSpace n ↦
      tangentToModel (particleCurrentVec (deSitterMetric n H)
        (hg := deSitterIsLorentzianMetric n H) (τ_or := deSitterTimeOrientation n H)
        hm f hf_int x)))
    (hJ_hom : ∀ (t : ℝ) (y : Fin n → ℝ),
      tangentToModel (particleCurrentVec (deSitterMetric n H)
        (hg := deSitterIsLorentzianMetric n H) (τ_or := deSitterTimeOrientation n H)
        hm f hf_int (prependCoord t y)) 0 =
      tangentToModel (particleCurrentVec (deSitterMetric n H)
        (hg := deSitterIsLorentzianMetric n H) (τ_or := deSitterTimeOrientation n H)
        hm f hf_int (prependCoord t 0)) 0)
    (hJi_zero : ∀ (x : DeSitterSpace n) (i : Fin n),
      tangentToModel (particleCurrentVec (deSitterMetric n H)
        (hg := deSitterIsLorentzianMetric n H) (τ_or := deSitterTimeOrientation n H)
        hm f hf_int x) (Fin.natAdd 1 i) = 0)
    (t₁ t₂ : ℝ) :
    cauchyParticleFlux (deSitterMetric n H)
        (hg := deSitterIsLorentzianMetric n H) (τ_or := deSitterTimeOrientation n H)
        hm f hf_int (deSitterPatchCauchyMeasure n H Q t₂) (deSitterCauchyNormal n) =
      cauchyParticleFlux (deSitterMetric n H)
        (hg := deSitterIsLorentzianMetric n H) (τ_or := deSitterTimeOrientation n H)
        hm f hf_int (deSitterPatchCauchyMeasure n H Q t₁) (deSitterCauchyNormal n) := by
  let J := particleCurrentVec (deSitterMetric n H)
    (hg := deSitterIsLorentzianMetric n H) (τ_or := deSitterTimeOrientation n H) hm f hf_int
  have hpair_normal : ∀ x : DeSitterSpace n,
      deSitterMetric n H x (J x) (deSitterCauchyNormal n x) = tangentToModel (J x) 0 := by
    intro x
    rw [deSitterMetric_apply]
    have hsp : (∑ i : Fin n,
        (tangentToModel (J x)) (Fin.natAdd 1 i) *
          (tangentToModel (deSitterCauchyNormal n x)) (Fin.natAdd 1 i)) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hne : Fin.natAdd 1 i ≠ (0 : Fin (1 + n)) := by
        intro h; have hv := congrArg Fin.val h; dsimp [Fin.natAdd] at hv; omega
      change _ * (-deSitterStdVec n 0 (Fin.natAdd 1 i)) = 0
      rw [deSitterStdVec_apply, Pi.single_eq_of_ne hne, neg_zero, mul_zero]
    rw [hsp, mul_zero, add_zero]
    change -(tangentToModel (J x) 0) * (-deSitterStdVec n 0 0) = _
    rw [deSitterStdVec_apply, Pi.single_eq_same]; ring
  have hflux_patch : ∀ t : ℝ,
      cauchyParticleFlux (deSitterMetric n H)
          (hg := deSitterIsLorentzianMetric n H) (τ_or := deSitterTimeOrientation n H)
          hm f hf_int (deSitterPatchCauchyMeasure n H Q t) (deSitterCauchyNormal n) =
        m⁻¹ * (volume.real Q *
          (Real.exp ((n : ℝ) * H * t) * tangentToModel (J (prependCoord t 0)) 0)) := by
    intro t
    have hmeas_g : AEStronglyMeasurable
        (fun x : DeSitterSpace n ↦ deSitterMetric n H x (J x) (deSitterCauchyNormal n x))
        (deSitterPatchCauchyMeasure n H Q t) := by
      have hcont : Continuous (fun x : DeSitterSpace n ↦ tangentToModel (J x) 0) :=
        (deSitterProj n 0).continuous.comp hJ_c1.continuous
      rw [funext hpair_normal]
      exact hcont.aestronglyMeasurable
    have _ : Fact (volume Q < ⊤) := ⟨hQ_fin⟩
    rw [cauchyParticleFlux_def, deSitterPatchCauchyMeasure,
      MeasureTheory.integral_map (measurable_prependCoord_const t).aemeasurable hmeas_g,
      MeasureTheory.integral_smul_measure, ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]
    have hconst_on :
        (∫ y in Q, deSitterMetric n H (prependCoord t y) (J (prependCoord t y))
          (deSitterCauchyNormal n (prependCoord t y)) ∂volume) =
        volume.real Q * tangentToModel (J (prependCoord t 0)) 0 := by
      have hcongr : ∀ y ∈ Q,
          deSitterMetric n H (prependCoord t y) (J (prependCoord t y))
            (deSitterCauchyNormal n (prependCoord t y)) =
          tangentToModel (J (prependCoord t 0)) 0 := fun y _ ↦ by
        rw [hpair_normal, hJ_hom t y]
      rw [setIntegral_congr_fun hQ_meas hcongr, setIntegral_const, smul_eq_mul]
    rw [hconst_on]
    ring
  rw [hflux_patch t₂, hflux_patch t₁]
  congr 2
  let φ : ℝ → ℝ := fun t ↦ Real.exp ((n : ℝ) * H * t) * tangentToModel (J (prependCoord t 0)) 0
  have hφ_hd : ∀ t : ℝ, HasDerivAt φ 0 t := by
    intro t
    let x := prependCoord t (0 : Fin n → ℝ)
    have hdiv := div_particleCurrent_eq_zero hm ⟨deSitterRestrictedFrame n H x⟩
      (isOrthochronousFrame_deSitterFrameEquiv n H x) f hf_int hfp
      (hU_dom x) (hc_exp x) (hΦ_c1 x) (hΦ_dom x) (hf_c2 x) (hW_int x) (hdW_int x)
    have hcoord := spacetimeDivergence_deSitterMetric_eq n H hdiv.1
    rw [hdiv.2] at hcoord
    have hsp0 : (∑ i : Fin n,
        fderiv ℝ (fun y : DeSitterSpace n ↦ tangentToModel (J y) (Fin.natAdd 1 i)) x
          (deSitterStdVec n (Fin.natAdd 1 i))) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hfn : (fun y : DeSitterSpace n ↦ tangentToModel (J y) (Fin.natAdd 1 i)) =
          Function.const (DeSitterSpace n) (0 : ℝ) := funext fun y ↦ hJi_zero y i
      rw [hfn, fderiv_const, Pi.zero_apply, zero_apply]
    rw [hsp0, add_zero] at hcoord
    have hprep_hd : HasDerivAt (fun s : ℝ ↦ prependCoord s (0 : Fin n → ℝ))
        (deSitterStdVec n 0) t := by
      rw [hasDerivAt_pi]
      rintro ⟨_ | i, hi⟩
      · have h0 : (⟨0, hi⟩ : Fin (1 + n)) = 0 := rfl
        simp_rw [h0, prependCoord_zero, deSitterStdVec_apply, Pi.single_eq_same]
        change HasDerivAt id 1 t
        exact hasDerivAt_id t
      · let j : Fin n := ⟨i, by omega⟩
        have hK : (⟨i + 1, hi⟩ : Fin (1 + n)) = Fin.natAdd 1 j := Fin.ext (Nat.add_comm i 1)
        have hne : Fin.natAdd 1 j ≠ (0 : Fin (1 + n)) := by
          intro h; have hv := congrArg Fin.val h; dsimp [Fin.natAdd] at hv; omega
        simpa [hK, prependCoord_natAdd, deSitterStdVec_apply, Pi.single_eq_of_ne hne] using
          hasDerivAt_const t (0 : ℝ)
    have hJ0_c1 : ContDiff ℝ 1 (fun q : DeSitterSpace n ↦ tangentToModel (J q) 0) :=
      (deSitterProj n 0).contDiff.comp hJ_c1
    have hJ0_hd : HasDerivAt (fun s ↦ tangentToModel (J (prependCoord s 0)) 0)
        (fderiv ℝ (fun q : DeSitterSpace n ↦ tangentToModel (J q) 0) x (deSitterStdVec n 0)) t :=
      (((hJ0_c1.differentiable one_ne_zero).differentiableAt (x := x)).hasFDerivAt.comp_hasDerivAt
        t hprep_hd).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
    have hexp_hd : HasDerivAt (fun s : ℝ ↦ Real.exp ((n : ℝ) * H * s))
        (((n : ℝ) * H) * Real.exp ((n : ℝ) * H * t)) t := by
      have hl : HasDerivAt (fun s : ℝ ↦ (n : ℝ) * H * s) ((n : ℝ) * H) t := by
        simpa using (hasDerivAt_id t).const_mul ((n : ℝ) * H)
      exact ((Real.hasDerivAt_exp ((n : ℝ) * H * t)).comp t hl).congr_deriv (mul_comm _ _)
    refine (hexp_hd.mul hJ0_hd).congr_deriv ?_
    linear_combination Real.exp ((n : ℝ) * H * t) * hcoord.symm
  exact is_const_of_deriv_eq_zero (fun t ↦ (hφ_hd t).differentiableAt)
    (fun t ↦ (hφ_hd t).deriv) t₂ t₁

end CauchyFluxConservation

/-! ### 2. Analytic Regularity & Closed-Form Particle Current for `deSitterExponentialDistribution`
-/

section DeSitterExponentialRegularity

private lemma sum_massShellInvMetric_mul_coord {n : ℕ} {m : ℝ} (hm : 0 < m)
    (w : Fin n → ℝ) (i : Fin n) :
    (∑ j : Fin n, massShellInvMetric m w i j * w j) =
      w i * (massShellTimeCoord m w) ^ 2 / m ^ 2 := by
  have hm_ne : m ≠ 0 := hm.ne'
  have hsq := massShellTimeCoord_sq (m := m) w
  have hsplit : ∀ j : Fin n,
      massShellInvMetric m w i j * w j =
        (if i = j then w j else 0) + (w i / m ^ 2) * (w j) ^ 2 := fun j ↦ by
    rw [massShellInvMetric_def]; split_ifs <;> ring
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ↓reduceIte]
  field_simp [hm_ne]
  linear_combination w i * hsq.symm

/-- Radial hyperbolic flux identity: for any differentiable `g : ℝ → ℝ`,
`W_i(g ∘ v⁰)(w) = (g'(v⁰(w)) / m) * w_i`. -/
theorem massShellLaplacianFlux_comp_timeCoord {n : ℕ} {m : ℝ} (hm : 0 < m)
    {g : ℝ → ℝ} (hg_diff : ∀ r : ℝ, DifferentiableAt ℝ g r) (i : Fin n) (w : Fin n → ℝ) :
    massShellLaplacianFlux m (fun w' : Fin n → ℝ ↦ g (massShellTimeCoord m w')) i w =
      (deriv g (massShellTimeCoord m w) / m) * w i := by
  set R := massShellTimeCoord m w with hR_def
  have hR_pos : 0 < R := massShellTimeCoord_pos hm w
  have hR_ne : R ≠ 0 := hR_pos.ne'
  have hm_ne : m ≠ 0 := hm.ne'
  have hfd_j : ∀ j : Fin n,
      fderiv ℝ (fun w' : Fin n → ℝ ↦ g (massShellTimeCoord m w')) w (Pi.single j 1) =
        deriv g R * (w j / R) := by
    intro j
    have hc : HasFDerivAt (fun w' : Fin n → ℝ ↦ g (massShellTimeCoord m w')) _ w :=
      (hg_diff R).hasDerivAt.comp_hasFDerivAt w
        (hasFDerivAt_massShellTimeCoord hm w).differentiableAt.hasFDerivAt
    rw [hc.fderiv, smul_apply, fderiv_massShellTimeCoord_single hm, ← hR_def, smul_eq_mul]
  rw [massShellLaplacianFlux_def]
  have hsum :
      (∑ j : Fin n, massShellInvMetric m w i j *
          fderiv ℝ (fun w' : Fin n → ℝ ↦ g (massShellTimeCoord m w')) w (Pi.single j 1)) =
        (deriv g R / R) * ∑ j : Fin n, massShellInvMetric m w i j * w j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hfd_j j]; ring
  rw [hsum, sum_massShellInvMetric_mul_coord hm, ← hR_def]
  field_simp [hR_ne, hm_ne]

/-- Master `L¹` integrability lemma for `G(w) = F(w) * exp(-β v⁰(w))` and its `i`-th partial
derivative when `F` is `C¹` with polynomial growth of `F` and `∂_{w_i} F`. -/
private theorem integrable_mul_exp_and_fderiv_single {n : ℕ} {m β : ℝ} (hm : 0 < m) (hβ : 0 < β)
    {F : (Fin n → ℝ) → ℝ} (hF_c1 : ContDiff ℝ 1 F) (i : Fin n)
    {A B : ℝ} {k : ℕ} (hA : 0 ≤ A) (_hB : 0 ≤ B)
    (hF_le : ∀ w : Fin n → ℝ, |F w| ≤ A * (massShellTimeCoord m w) ^ k)
    (hdF_le : ∀ w : Fin n → ℝ,
      |fderiv ℝ F w (Pi.single i 1)| ≤ B * (massShellTimeCoord m w) ^ k) :
    Integrable (fun w : Fin n → ℝ ↦ F w * Real.exp (-β * massShellTimeCoord m w)) volume ∧
      Integrable (fun w : Fin n → ℝ ↦
        fderiv ℝ (fun w' : Fin n → ℝ ↦ F w' * Real.exp (-β * massShellTimeCoord m w')) w
          (Pi.single i 1)) volume := by
  have hexp_sm : ContDiff ℝ ∞ (fun w : Fin n → ℝ ↦ Real.exp (-β * massShellTimeCoord m w)) :=
    Real.contDiff_exp.comp (contDiff_const.mul (contDiff_massShellTimeCoord hm))
  have hG_c1 : ContDiff ℝ 1 (fun w : Fin n → ℝ ↦ F w * Real.exp (-β * massShellTimeCoord m w)) :=
    hF_c1.mul (hexp_sm.of_le (by simp))
  have hG_int :
      Integrable (fun w : Fin n → ℝ ↦ F w * Real.exp (-β * massShellTimeCoord m w)) volume := by
    refine integrable_of_le_pow_massShellTimeCoord_mul_exp hm hβ A k hG_c1.continuous fun w ↦ ?_
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right (hF_le w) (Real.exp_pos _).le
  refine ⟨hG_int, ?_⟩
  have hdG_cont : Continuous (fun w : Fin n → ℝ ↦
      fderiv ℝ (fun w' : Fin n → ℝ ↦ F w' * Real.exp (-β * massShellTimeCoord m w')) w
        (Pi.single i 1)) :=
    ((hG_c1.fderiv_right (m := 0) (by simp)).clm_apply contDiff_const).continuous
  refine integrable_of_le_pow_massShellTimeCoord_mul_exp hm hβ (B + β * A) k hdG_cont fun w ↦ ?_
  set R := massShellTimeCoord m w with hR_def
  have hR_pos : 0 < R := massShellTimeCoord_pos hm w
  have hexp_fd : HasFDerivAt (fun w' : Fin n → ℝ ↦ Real.exp (-β * massShellTimeCoord m w'))
      ((Real.exp (-β * R) * (-β)) • fderiv ℝ (massShellTimeCoord m) w) w := by
    have hlin : HasFDerivAt (fun w' : Fin n → ℝ ↦ -β * massShellTimeCoord m w')
        ((-β) • fderiv ℝ (massShellTimeCoord m) w) w :=
      ((hasFDerivAt_massShellTimeCoord hm w).differentiableAt.hasFDerivAt.const_mul
        (-β)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
    refine ((Real.hasDerivAt_exp (-β * R)).comp_hasFDerivAt w hlin).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl) |>.congr_fderiv ?_
    ext u; simp only [smul_apply, smul_eq_mul]; ring
  have hF_fd := ((hF_c1.differentiable one_ne_zero).differentiableAt (x := w)).hasFDerivAt
  have hprod : HasFDerivAt
      (fun w' : Fin n → ℝ ↦ F w' * Real.exp (-β * massShellTimeCoord m w')) _ w :=
    hF_fd.mul hexp_fd
  rw [hprod.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, fderiv_massShellTimeCoord_single hm, ← hR_def]
  have hrew :
      F w * (Real.exp (-β * R) * -β * (w i / R)) +
          Real.exp (-β * R) * fderiv ℝ F w (Pi.single i 1) =
        (fderiv ℝ F w (Pi.single i 1) - β * F w * (w i / R)) * Real.exp (-β * R) := by ring
  rw [hrew, abs_mul, abs_of_pos (Real.exp_pos _)]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  have hwi_div : |w i / R| ≤ 1 := by
    rw [abs_div, abs_of_pos hR_pos, div_le_one hR_pos]
    exact abs_coord_le_massShellTimeCoord hm w i
  have hsub : |fderiv ℝ F w (Pi.single i 1) - β * F w * (w i / R)| ≤
      |fderiv ℝ F w (Pi.single i 1)| + β * |F w| * |w i / R| := by
    calc |fderiv ℝ F w (Pi.single i 1) - β * F w * (w i / R)|
        ≤ |fderiv ℝ F w (Pi.single i 1)| + |β * F w * (w i / R)| := abs_sub _ _
      _ = |fderiv ℝ F w (Pi.single i 1)| + β * |F w| * |w i / R| := by
          rw [abs_mul, abs_mul, abs_of_pos hβ]
  calc |fderiv ℝ F w (Pi.single i 1) - β * F w * (w i / R)|
      ≤ |fderiv ℝ F w (Pi.single i 1)| + β * |F w| * |w i / R| := hsub
    _ ≤ B * R ^ k + β * (A * R ^ k) * 1 := by
        gcongr
        · exact hdF_le w
        · exact hF_le w
    _ = (B + β * A) * R ^ k := by ring

/-- `L¹` integrability of `massShellLaplacianFlux` and its `i`-th partial derivative for
`deSitterExponentialDistribution` (`m > 0`, `β > 0`). -/
theorem integrable_laplacianFlux_deSitterExponential (n : ℕ) (H : ℝ) {m β : ℝ}
    (hm : 0 < m) (hβ : 0 < β) (σ : ℝ) (x : DeSitterSpace n) (i : Fin n) :
    let hb := isOrthochronousFrame_deSitterFrameEquiv n H x
    let f_coord := fun w' : Fin n → ℝ ↦
      deSitterExponentialDistribution n m σ β
        ⟨x, (massShellCoordHomeomorph (deSitterIsLorentzianMetric n H) hb hm w').1⟩
    Integrable (massShellLaplacianFlux m f_coord i) volume ∧
      Integrable (fun w : Fin n → ℝ ↦
        fderiv ℝ (massShellLaplacianFlux m f_coord i) w (Pi.single i 1)) volume := by
  intro hb f_coord
  let C_x : ℝ := Real.exp (-((σ ^ 2 * (n : ℝ) * β) / (2 * m ^ 2)) * x 0)
  let g : ℝ → ℝ := fun r ↦ C_x * Real.exp (-β * r)
  have hf_eq : f_coord = fun w' ↦ g (massShellTimeCoord m w') :=
    funext fun w' ↦ deSitterExponential_coord_eq n H hm σ β x w'
  have hg_hd : ∀ r : ℝ, HasDerivAt g (-(C_x * β) * Real.exp (-β * r)) r := fun r ↦ by
    have hl : HasDerivAt (fun s : ℝ ↦ -β * s) (-β) r := by
      simpa using (hasDerivAt_id r).const_mul (-β)
    refine (((Real.hasDerivAt_exp (-β * r)).comp r hl).const_mul C_x).congr_deriv ?_
    ring
  have hflux_eq : massShellLaplacianFlux m f_coord i =
      fun w ↦ (-(C_x * β / m) * w i) * Real.exp (-β * massShellTimeCoord m w) := by
    ext w
    rw [hf_eq, massShellLaplacianFlux_comp_timeCoord hm (fun r ↦ (hg_hd r).differentiableAt),
      (hg_hd (massShellTimeCoord m w)).deriv]
    ring
  rw [hflux_eq]
  let pi_clm := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i
  have hF_c1 : ContDiff ℝ 1 (fun w : Fin n → ℝ ↦ -(C_x * β / m) * w i) :=
    contDiff_const.mul pi_clm.contDiff
  refine integrable_mul_exp_and_fderiv_single hm hβ hF_c1 i (k := 1)
    (abs_nonneg (C_x * β / m)) (div_nonneg (abs_nonneg (C_x * β / m)) hm.le)
    (fun w ↦ ?_) (fun w ↦ ?_)
  · rw [pow_one, abs_mul, abs_neg]
    exact mul_le_mul_of_nonneg_left (abs_coord_le_massShellTimeCoord hm w i) (abs_nonneg _)
  · have hfd : fderiv ℝ (fun w' : Fin n → ℝ ↦ -(C_x * β / m) * w' i) w (Pi.single i 1) =
        -(C_x * β / m) := by
      have hd : HasFDerivAt (fun w' : Fin n → ℝ ↦ -(C_x * β / m) * w' i) _ w :=
        (pi_clm.hasFDerivAt (x := w)).const_mul (-(C_x * β / m))
      rw [hd.fderiv]
      simp [pi_clm]
    have hm_le_R : m ≤ massShellTimeCoord m w := by
      conv_lhs => rw [← Real.sqrt_sq hm.le]
      rw [massShellTimeCoord_def]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_right
        (Finset.sum_nonneg fun j _ ↦ sq_nonneg (w j)))
    rw [hfd, pow_one, abs_neg, div_mul_eq_mul_div, le_div_iff₀ hm]
    exact mul_le_mul_of_nonneg_left hm_le_R (abs_nonneg _)

/-- `L¹` integrability of `massShellLaplacianFlux` and its `i`-th partial derivative for
`f * log f` when `f = deSitterExponentialDistribution` (`m > 0`, `β > 0`). -/
theorem integrable_laplacianFlux_mul_log_deSitterExponential (n : ℕ) (H : ℝ) {m β : ℝ}
    (hm : 0 < m) (hβ : 0 < β) (σ : ℝ) (x : DeSitterSpace n) (i : Fin n) :
    let hb := isOrthochronousFrame_deSitterFrameEquiv n H x
    let flog_coord := fun w' : Fin n → ℝ ↦
      deSitterExponentialDistribution n m σ β
          ⟨x, (massShellCoordHomeomorph (deSitterIsLorentzianMetric n H) hb hm w').1⟩ *
        Real.log (deSitterExponentialDistribution n m σ β
          ⟨x, (massShellCoordHomeomorph (deSitterIsLorentzianMetric n H) hb hm w').1⟩)
    Integrable (massShellLaplacianFlux m flog_coord i) volume ∧
      Integrable (fun w : Fin n → ℝ ↦
        fderiv ℝ (massShellLaplacianFlux m flog_coord i) w (Pi.single i 1)) volume := by
  intro hb flog_coord
  let c₀ : ℝ := -((σ ^ 2 * (n : ℝ) * β) / (2 * m ^ 2)) * x 0
  let C_x : ℝ := Real.exp c₀
  let g : ℝ → ℝ := fun r ↦ C_x * (c₀ - β * r) * Real.exp (-β * r)
  have hflog_eq : flog_coord = fun w' ↦ g (massShellTimeCoord m w') := by
    ext w'
    have hval := deSitterExponential_coord_eq n H hm σ β x w'
    have hexp_sum : C_x * Real.exp (-β * massShellTimeCoord m w') =
        Real.exp (c₀ - β * massShellTimeCoord m w') := by
      dsimp only [C_x, c₀]; rw [← Real.exp_add]; ring_nf
    dsimp only [flog_coord, g]
    rw [hval]
    change (C_x * Real.exp (-β * massShellTimeCoord m w')) *
        Real.log (C_x * Real.exp (-β * massShellTimeCoord m w')) = _
    rw [hexp_sum, Real.log_exp, ← hexp_sum]
    ring
  have hg_hd : ∀ r : ℝ, HasDerivAt g (-(C_x * β) * (c₀ + 1 - β * r) * Real.exp (-β * r)) r := by
    intro r
    have hl1 : HasDerivAt (fun s : ℝ ↦ C_x * (c₀ - β * s)) (-(C_x * β)) r := by
      have hsub : HasDerivAt (fun s : ℝ ↦ c₀ - β * s) (0 - β) r :=
        (hasDerivAt_const r c₀).sub (by simpa using (hasDerivAt_id r).const_mul β)
      exact (hsub.const_mul C_x).congr_deriv (by ring)
    have hl2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-β * s)) (-β * Real.exp (-β * r)) r := by
      have hm_b : HasDerivAt (fun s : ℝ ↦ -β * s) (-β) r := by
        simpa using (hasDerivAt_id r).const_mul (-β)
      exact ((Real.hasDerivAt_exp (-β * r)).comp r hm_b).congr_deriv (mul_comm _ _)
    exact (hl1.mul hl2).congr_deriv (by ring)
  have hflux_eq : massShellLaplacianFlux m flog_coord i =
      fun w ↦ (-(C_x * β / m) * (c₀ + 1 - β * massShellTimeCoord m w) * w i) *
        Real.exp (-β * massShellTimeCoord m w) := by
    ext w
    rw [hflog_eq, massShellLaplacianFlux_comp_timeCoord hm (fun r ↦ (hg_hd r).differentiableAt),
      (hg_hd (massShellTimeCoord m w)).deriv]
    ring
  rw [hflux_eq]
  let pi_clm := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i
  let F : (Fin n → ℝ) → ℝ :=
    fun w ↦ -(C_x * β / m) * (c₀ + 1 - β * massShellTimeCoord m w) * w i
  have hF_c1 : ContDiff ℝ 1 F :=
    (contDiff_const.mul (contDiff_const.sub
      (contDiff_const.mul ((contDiff_massShellTimeCoord hm).of_le (by simp))))).mul pi_clm.contDiff
  let K₀ : ℝ := |C_x * β / m|
  have hK₀_nn : 0 ≤ K₀ := abs_nonneg _
  have hm_le_R : ∀ w : Fin n → ℝ, m ≤ massShellTimeCoord m w := fun w ↦ by
    conv_lhs => rw [← Real.sqrt_sq hm.le]
    rw [massShellTimeCoord_def]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦ sq_nonneg (w j)))
  refine integrable_mul_exp_and_fderiv_single hm hβ hF_c1 i (k := 2)
    (A := K₀ * ((|c₀ + 1| / m) + β))
    (B := K₀ * (((|c₀ + 1| / m) + 2 * β) / m))
    (by positivity) (by positivity) (fun w ↦ ?_) (fun w ↦ ?_)
  · set R := massShellTimeCoord m w
    have hR_pos : 0 < R := massShellTimeCoord_pos hm w
    have h1_le : 1 ≤ R / m := (one_le_div hm).mpr (hm_le_R w)
    have hlin_le : |c₀ + 1 - β * R| ≤ ((|c₀ + 1| / m) + β) * R := by
      calc |c₀ + 1 - β * R|
          ≤ |c₀ + 1| + |β * R| := abs_sub _ _
        _ = |c₀ + 1| * 1 + β * R := by
            rw [mul_one, abs_mul, abs_of_pos hβ, abs_of_pos hR_pos]
        _ ≤ |c₀ + 1| * (R / m) + β * R := by gcongr
        _ = ((|c₀ + 1| / m) + β) * R := by ring
    dsimp only [F]
    rw [abs_mul, abs_mul, abs_neg]
    calc K₀ * |c₀ + 1 - β * R| * |w i|
        ≤ K₀ * (((|c₀ + 1| / m) + β) * R) * R := by
          gcongr
          exact abs_coord_le_massShellTimeCoord hm w i
      _ = (K₀ * ((|c₀ + 1| / m) + β)) * R ^ 2 := by ring
  · set R := massShellTimeCoord m w with hR_def
    have hR_pos : 0 < R := massShellTimeCoord_pos hm w
    have h1_le : 1 ≤ R / m := (one_le_div hm).mpr (hm_le_R w)
    have hF_fd :
        HasFDerivAt F
          ((-(C_x * β / m) * (c₀ + 1 - β * R)) • pi_clm +
            (w i * (C_x * β ^ 2 / m)) • fderiv ℝ (massShellTimeCoord m) w) w := by
      have ha : HasFDerivAt (fun w' : Fin n → ℝ ↦ -(C_x * β / m) * (c₀ + 1 - β *
          massShellTimeCoord m w'))
          ((C_x * β ^ 2 / m) • fderiv ℝ (massShellTimeCoord m) w) w := by
        have hsub : HasFDerivAt (fun w' : Fin n → ℝ ↦ c₀ + 1 - β * massShellTimeCoord m w')
            (0 - β • fderiv ℝ (massShellTimeCoord m) w) w :=
          (hasFDerivAt_const (c₀ + 1) w).sub
            (((hasFDerivAt_massShellTimeCoord hm w).differentiableAt.hasFDerivAt.const_mul
              β).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl))
        refine ((hsub.const_mul (-(C_x * β / m))).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_fderiv ?_
        ext u; simp only [smul_apply, sub_apply, zero_apply, smul_eq_mul]; ring
      refine ((ha.mul (pi_clm.hasFDerivAt (x := w))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_fderiv ?_
      ext u; simp only [add_apply, smul_apply, pi_clm, ContinuousLinearMap.proj_apply,
        smul_eq_mul, ← hR_def]; ring
    rw [hF_fd.fderiv]
    simp only [add_apply, smul_apply, pi_clm, ContinuousLinearMap.proj_apply,
      Pi.single_eq_same, fderiv_massShellTimeCoord_single hm, ← hR_def, smul_eq_mul, mul_one]
    have hwi_sq : |w i * (w i / R)| ≤ R := by
      rw [abs_mul, abs_div, abs_of_pos hR_pos, mul_div_assoc', div_le_iff₀ hR_pos]
      exact mul_le_mul (abs_coord_le_massShellTimeCoord hm w i)
        (abs_coord_le_massShellTimeCoord hm w i) (abs_nonneg _) hR_pos.le
    have hrew : -(C_x * β / m) * (c₀ + 1 - β * R) + w i * (C_x * β ^ 2 / m) * (w i / R) =
        -(C_x * β / m) * (c₀ + 1 - β * R) + (C_x * β / m) * (β * (w i * (w i / R))) := by ring
    rw [hrew]
    have hK_eq : |C_x * β / m| = K₀ := rfl
    calc |-(C_x * β / m) * (c₀ + 1 - β * R) + (C_x * β / m) * (β * (w i * (w i / R)))|
        ≤ |-(C_x * β / m) * (c₀ + 1 - β * R)| + |(C_x * β / m) * (β * (w i * (w i / R)))| :=
          abs_add_le _ _
      _ = K₀ * |c₀ + 1 - β * R| + K₀ * (β * |w i * (w i / R)|) := by
          rw [abs_mul, abs_neg, hK_eq, abs_mul, hK_eq, abs_mul, abs_of_pos hβ]
      _ ≤ K₀ * (|c₀ + 1| * (R / m) + β * R) + K₀ * (β * R) := by
          gcongr
          calc |c₀ + 1 - β * R|
              ≤ |c₀ + 1| + |β * R| := abs_sub _ _
            _ = |c₀ + 1| * 1 + β * R := by
                rw [mul_one, abs_mul, abs_of_pos hβ, abs_of_pos hR_pos]
            _ ≤ |c₀ + 1| * (R / m) + β * R := by gcongr
      _ = K₀ * (((|c₀ + 1| / m) + 2 * β) * R) * 1 := by ring
      _ ≤ K₀ * (((|c₀ + 1| / m) + 2 * β) * R) * (R / m) := by gcongr
      _ = (K₀ * (((|c₀ + 1| / m) + 2 * β) / m)) * R ^ 2 := by ring

/-- `L¹` integrability of `massShellGreenFlux` and its `i`-th partial derivative for
`f = deSitterExponentialDistribution` paired with any continuous linear `β_E` (`m > 0`, `β > 0`). -/
theorem integrable_greenFlux_deSitterExponential (n : ℕ) (H : ℝ) {m β : ℝ}
    (hm : 0 < m) (hβ : 0 < β) (σ : ℝ) (x : DeSitterSpace n)
    (β_E : DeSitterSpace n →L[ℝ] ℝ) (i : Fin n) :
    let hb := isOrthochronousFrame_deSitterFrameEquiv n H x
    let f_coord := fun w' : Fin n → ℝ ↦
      deSitterExponentialDistribution n m σ β
        ⟨x, (massShellCoordHomeomorph (deSitterIsLorentzianMetric n H) hb hm w').1⟩
    let ψ_coord := fun w' : Fin n → ℝ ↦
      β_E (tangentToModel
        (massShellCoordHomeomorph (deSitterIsLorentzianMetric n H) hb hm w').1)
    Integrable (massShellGreenFlux m f_coord ψ_coord i) volume ∧
      Integrable (fun w : Fin n → ℝ ↦
        fderiv ℝ (massShellGreenFlux m f_coord ψ_coord i) w (Pi.single i 1)) volume := by
  intro hb f_coord ψ_coord
  let C_x : ℝ := Real.exp (-((σ ^ 2 * (n : ℝ) * β) / (2 * m ^ 2)) * x 0)
  let c0_b : ℝ := β_E (deSitterStdVec n 0)
  let ck_b : Fin n → ℝ :=
    fun k ↦ Real.exp (-H * x 0) * β_E (deSitterStdVec n (Fin.natAdd 1 k))
  have hψ_eq : ψ_coord = fun w ↦ c0_b * massShellTimeCoord m w + ∑ k : Fin n, ck_b k * w k := by
    ext w
    dsimp only [ψ_coord]
    rw [massShellCoordHomeomorph_apply_coe]
    have hdec : deSitterFrameRaw n H x (prependCoord (massShellTimeCoord m w) w) =
        massShellTimeCoord m w • deSitterStdVec n 0 +
          ∑ k : Fin n, (Real.exp (-H * x 0) * w k) • deSitterStdVec n (Fin.natAdd 1 k) := by
      ext ⟨_ | k, hk⟩
      · have h0 : (⟨0, hk⟩ : Fin (1 + n)) = 0 := rfl
        rw [h0, deSitterFrameRaw_zero, prependCoord_zero, Pi.add_apply, Pi.smul_apply,
          deSitterStdVec_apply, Pi.single_eq_same, smul_eq_mul, mul_one, Finset.sum_apply]
        have hs0 : (∑ j : Fin n,
            ((Real.exp (-H * x 0) * w j) • deSitterStdVec n (Fin.natAdd 1 j)) 0) = 0 := by
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          have hne : (0 : Fin (1 + n)) ≠ Fin.natAdd 1 j := by
            intro h; have hv := congrArg Fin.val h; dsimp [Fin.natAdd] at hv; omega
          rw [Pi.smul_apply, deSitterStdVec_apply, Pi.single_eq_of_ne hne, smul_zero]
        rw [hs0, add_zero]
      · let k' : Fin n := ⟨k, by omega⟩
        have hK : (⟨k + 1, hk⟩ : Fin (1 + n)) = Fin.natAdd 1 k' := Fin.ext (Nat.add_comm k 1)
        have hne0 : Fin.natAdd 1 k' ≠ (0 : Fin (1 + n)) := by
          intro h; have hv := congrArg Fin.val h; dsimp [Fin.natAdd] at hv; omega
        rw [hK, deSitterFrameRaw_natAdd, prependCoord_natAdd, Pi.add_apply, Pi.smul_apply,
          deSitterStdVec_apply, Pi.single_eq_of_ne hne0, smul_zero, zero_add, Finset.sum_apply,
          Finset.sum_eq_single k']
        · rw [Pi.smul_apply, deSitterStdVec_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
        · intro j _ hjk
          have hnej : Fin.natAdd 1 k' ≠ Fin.natAdd 1 j :=
            fun h ↦ hjk ((Fin.natAdd_injective n 1) h.symm)
          rw [Pi.smul_apply, deSitterStdVec_apply, Pi.single_eq_of_ne hnej, smul_zero]
        · intro h; exact absurd (Finset.mem_univ k') h
    change β_E (deSitterFrameRaw n H x (prependCoord (massShellTimeCoord m w) w)) = _
    rw [hdec, β_E.map_add, β_E.map_smul, map_sum β_E, smul_eq_mul,
      mul_comm (massShellTimeCoord m w)]
    refine congrArg (c0_b * massShellTimeCoord m w + ·) ?_
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [β_E.map_smul, smul_eq_mul]; dsimp only [ck_b]; ring
  have hWψ_eq : massShellLaplacianFlux m ψ_coord i =
      fun w ↦ c0_b * (w i / m) +
        ∑ k : Fin n, ck_b k * ((m / massShellTimeCoord m w) * massShellInvMetric m w i k) := by
    ext w
    let R := massShellTimeCoord m w
    have hm_ne : m ≠ 0 := hm.ne'
    have hR_ne : R ≠ 0 := (massShellTimeCoord_pos hm w).ne'
    have hfd_ψ : ∀ j : Fin n,
        fderiv ℝ ψ_coord w (Pi.single j 1) = c0_b * (w j / R) + ck_b j := by
      intro j
      rw [hψ_eq]
      have h1 := ((hasFDerivAt_massShellTimeCoord hm w).differentiableAt.hasFDerivAt.const_mul
        c0_b).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
      have h2 := HasFDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) ↦
        (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) k).hasFDerivAt
          (x := w)).const_mul (ck_b k)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ ↦ rfl)
      have h12 : HasFDerivAt
          (fun w' : Fin n → ℝ ↦ c0_b * massShellTimeCoord m w' + ∑ k : Fin n, ck_b k * w' k)
          _ w := h1.add h2
      rw [h12.fderiv]
      simp only [add_apply, smul_apply, smul_eq_mul, fderiv_massShellTimeCoord_single hm, R,
        FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.proj_apply]
      refine congrArg (c0_b * (w j / R) + ·) ?_
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; rw [Pi.single_eq_of_ne hkj, mul_zero]
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [massShellLaplacianFlux_def]
    simp_rw [hfd_ψ]
    have hlin_sum :
        (m / R) * (∑ j : Fin n, massShellInvMetric m w i j * (c0_b * (w j / R) + ck_b j)) =
          (m * c0_b / R ^ 2) * (∑ j : Fin n, massShellInvMetric m w i j * w j) +
            ∑ k : Fin n, ck_b k * ((m / R) * massShellInvMetric m w i k) := by
      have hterm : ∀ j : Fin n,
          (m / R) * (massShellInvMetric m w i j * (c0_b * (w j / R) + ck_b j)) =
            (m * c0_b / R ^ 2) * (massShellInvMetric m w i j * w j) +
              ck_b j * ((m / R) * massShellInvMetric m w i j) := fun j ↦ by ring
      rw [Finset.mul_sum, Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_add_distrib,
        ← Finset.mul_sum]
    change (m / R) * _ = _
    rw [hlin_sum, sum_massShellInvMetric_mul_coord hm]
    congr 1
    change (m * c0_b / R ^ 2) * (w i * R ^ 2 / m ^ 2) = c0_b * (w i / m)
    field_simp [hm_ne, hR_ne]
  have hWf_eq : massShellLaplacianFlux m f_coord i =
      fun w ↦ (-(C_x * β / m) * w i) * Real.exp (-β * massShellTimeCoord m w) := by
    let g : ℝ → ℝ := fun r ↦ C_x * Real.exp (-β * r)
    have hf_eq : f_coord = fun w' ↦ g (massShellTimeCoord m w') :=
      funext fun w' ↦ deSitterExponential_coord_eq n H hm σ β x w'
    have hg_hd : ∀ r : ℝ, HasDerivAt g (-(C_x * β) * Real.exp (-β * r)) r := fun r ↦ by
      have hl : HasDerivAt (fun s : ℝ ↦ -β * s) (-β) r := by
        simpa using (hasDerivAt_id r).const_mul (-β)
      exact (((Real.hasDerivAt_exp (-β * r)).comp r hl).const_mul C_x).congr_deriv (by ring)
    ext w
    rw [hf_eq, massShellLaplacianFlux_comp_timeCoord hm (fun r ↦ (hg_hd r).differentiableAt),
      (hg_hd (massShellTimeCoord m w)).deriv]
    ring
  let F : (Fin n → ℝ) → ℝ := fun w ↦
    -(C_x * β / m) * w i * (c0_b * massShellTimeCoord m w + ∑ k : Fin n, ck_b k * w k) -
      C_x * (c0_b * (w i / m) +
        ∑ k : Fin n, ck_b k * ((m / massShellTimeCoord m w) * massShellInvMetric m w i k))
  have hG_eq : massShellGreenFlux m f_coord ψ_coord i =
      fun w ↦ F w * Real.exp (-β * massShellTimeCoord m w) := by
    ext w
    rw [massShellGreenFlux_def, hWf_eq, hWψ_eq, hψ_eq,
      show f_coord w = C_x * Real.exp (-β * massShellTimeCoord m w) from
        deSitterExponential_coord_eq n H hm σ β x w]
    dsimp only [F]
    ring
  rw [hG_eq]
  have hF_sm : ContDiff ℝ ∞ F := by
    have hR_sm := contDiff_massShellTimeCoord (n := n) hm
    have hR_ne : ∀ w : Fin n → ℝ, massShellTimeCoord m w ≠ 0 :=
      fun w ↦ (massShellTimeCoord_pos hm w).ne'
    have hpi : ∀ k : Fin n, ContDiff ℝ ∞ (fun w : Fin n → ℝ ↦ w k) :=
      fun k ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) k).contDiff
    have hp1 : ContDiff ℝ ∞
        (fun w : Fin n → ℝ ↦ c0_b * massShellTimeCoord m w + ∑ k : Fin n, ck_b k * w k) :=
      (contDiff_const.mul hR_sm).add (ContDiff.sum fun k _ ↦ contDiff_const.mul (hpi k))
    have hp2 : ContDiff ℝ ∞ (fun w : Fin n → ℝ ↦
        c0_b * (w i / m) +
          ∑ k : Fin n, ck_b k * ((m / massShellTimeCoord m w) * massShellInvMetric m w i k)) :=
      (contDiff_const.mul ((hpi i).div_const m)).add
        (ContDiff.sum fun k _ ↦ contDiff_const.mul
          ((contDiff_const.div hR_sm hR_ne).mul (contDiff_massShellInvMetric m i k)))
    exact ((contDiff_const.mul (hpi i)).mul hp1).sub (contDiff_const.mul hp2)
  let S_b : ℝ := |c0_b| + ∑ k : Fin n, |ck_b k|
  have hm_le_R : ∀ w : Fin n → ℝ, m ≤ massShellTimeCoord m w := fun w ↦ by
    conv_lhs => rw [← Real.sqrt_sq hm.le]
    rw [massShellTimeCoord_def]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦ sq_nonneg (w j)))
  have h1_le : ∀ w : Fin n → ℝ, 1 ≤ massShellTimeCoord m w / m :=
    fun w ↦ (one_le_div hm).mpr (hm_le_R w)
  have hinvA_le : ∀ (w : Fin n → ℝ) (k : Fin n),
      |(m / massShellTimeCoord m w) * massShellInvMetric m w i k| ≤
        (2 / m) * massShellTimeCoord m w := by
    intro w k
    set R := massShellTimeCoord m w
    have hR_pos : 0 < R := massShellTimeCoord_pos hm w
    have h1 : 1 ≤ R / m := h1_le w
    have hA_le : |massShellInvMetric m w i k| ≤ 2 * (R / m) ^ 2 := by
      rw [massShellInvMetric_def]
      have hite : |if i = k then (1 : ℝ) else 0| ≤ 1 := by split_ifs <;> norm_num
      have hwk : |w i * w k / m ^ 2| ≤ (R / m) ^ 2 := by
        rw [abs_div, abs_mul, abs_sq, div_pow, div_le_div_iff_of_pos_right (sq_pos_of_pos hm), sq]
        exact mul_le_mul (abs_coord_le_massShellTimeCoord hm w i)
          (abs_coord_le_massShellTimeCoord hm w k) (abs_nonneg _) hR_pos.le
      have h1_sq : (1 : ℝ) ≤ (R / m) ^ 2 := by nlinarith
      calc |(if i = k then (1 : ℝ) else 0) + w i * w k / m ^ 2|
          ≤ |if i = k then (1 : ℝ) else 0| + |w i * w k / m ^ 2| := abs_add_le _ _
        _ ≤ 1 + (R / m) ^ 2 := add_le_add hite hwk
        _ ≤ 2 * (R / m) ^ 2 := by linarith
    rw [abs_mul, abs_of_pos (div_pos hm hR_pos)]
    calc (m / R) * |massShellInvMetric m w i k|
        ≤ (m / R) * (2 * (R / m) ^ 2) := mul_le_mul_of_nonneg_left hA_le (by positivity)
      _ = (2 / m) * R := by
          have hR_ne : R ≠ 0 := hR_pos.ne'
          have hm_ne : m ≠ 0 := hm.ne'
          field_simp [hR_ne, hm_ne]
  let A_bound : ℝ := C_x * (β / m) * S_b + C_x * (2 / m ^ 2) * S_b
  let B_bound : ℝ := C_x * (2 * β / m ^ 2 + 4 / m ^ 3) * S_b
  have hC_pos : 0 < C_x := Real.exp_pos _
  have hS_nn : 0 ≤ S_b := add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun k _ ↦ abs_nonneg _)
  refine integrable_mul_exp_and_fderiv_single hm hβ (hF_sm.of_le (by simp)) i (k := 2)
    (A := A_bound) (B := B_bound) (by positivity) (by positivity) (fun w ↦ ?_) (fun w ↦ ?_)
  · set R := massShellTimeCoord m w
    have hR_pos : 0 < R := massShellTimeCoord_pos hm w
    have h1 : 1 ≤ R / m := h1_le w
    have hp1_le : |c0_b * R + ∑ k : Fin n, ck_b k * w k| ≤ S_b * R := by
      have hs_le : |∑ k : Fin n, ck_b k * w k| ≤ (∑ k : Fin n, |ck_b k|) * R := by
        rw [Finset.sum_mul]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (abs_coord_le_massShellTimeCoord hm w k) (abs_nonneg _)
      calc |c0_b * R + ∑ k : Fin n, ck_b k * w k|
          ≤ |c0_b * R| + |∑ k : Fin n, ck_b k * w k| := abs_add_le _ _
        _ ≤ |c0_b| * R + (∑ k : Fin n, |ck_b k|) * R := by
            rw [abs_mul, abs_of_pos hR_pos]; exact add_le_add le_rfl hs_le
        _ = S_b * R := by dsimp only [S_b]; ring
    have hp2_le :
        |c0_b * (w i / m) +
          ∑ k : Fin n, ck_b k * ((m / R) * massShellInvMetric m w i k)| ≤
          (2 / m) * S_b * R := by
      have hc0_le : |c0_b * (w i / m)| ≤ (2 / m) * |c0_b| * R := by
        rw [abs_mul, abs_div, abs_of_pos hm]
        have hw_le : |w i| / m ≤ (2 / m) * R := by
          have h := div_le_div_of_nonneg_right (abs_coord_le_massShellTimeCoord hm w i) hm.le
          have hr : R / m ≤ (2 / m) * R := by
            rw [div_eq_mul_inv, div_eq_mul_inv]; nlinarith [inv_pos.mpr hm, hR_pos]
          exact h.trans hr
        nlinarith [abs_nonneg c0_b]
      have hs_le :
          |∑ k : Fin n, ck_b k * ((m / R) * massShellInvMetric m w i k)| ≤
            (2 / m) * (∑ k : Fin n, |ck_b k|) * R := by
        have hrew : (2 / m) * (∑ k : Fin n, |ck_b k|) * R =
            ∑ k : Fin n, |ck_b k| * ((2 / m) * R) := by
          rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
        rw [hrew]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hinvA_le w k) (abs_nonneg _)
      calc |c0_b * (w i / m) + ∑ k : Fin n, ck_b k * ((m / R) * massShellInvMetric m w i k)|
          ≤ |c0_b * (w i / m)| +
              |∑ k : Fin n, ck_b k * ((m / R) * massShellInvMetric m w i k)| := abs_add_le _ _
        _ ≤ (2 / m) * |c0_b| * R + (2 / m) * (∑ k : Fin n, |ck_b k|) * R := add_le_add hc0_le hs_le
        _ = (2 / m) * S_b * R := by dsimp only [S_b]; ring
    dsimp only [F]
    have ht1 : |-(C_x * β / m) * w i * (c0_b * R + ∑ k : Fin n, ck_b k * w k)| ≤
        (C_x * (β / m) * S_b) * R ^ 2 := by
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos (div_pos (mul_pos hC_pos hβ) hm)]
      calc (C_x * β / m) * |w i| * |c0_b * R + ∑ k : Fin n, ck_b k * w k|
          ≤ (C_x * β / m) * R * (S_b * R) := by
            gcongr
            exact abs_coord_le_massShellTimeCoord hm w i
        _ = (C_x * (β / m) * S_b) * R ^ 2 := by ring
    have ht2 : |C_x * (c0_b * (w i / m) +
        ∑ k : Fin n, ck_b k * ((m / R) * massShellInvMetric m w i k))| ≤
        (C_x * (2 / m ^ 2) * S_b) * R ^ 2 := by
      rw [abs_mul, abs_of_pos hC_pos]
      calc C_x * |c0_b * (w i / m) + ∑ k : Fin n, ck_b k * ((m / R) * massShellInvMetric m w i k)|
          ≤ C_x * ((2 / m) * S_b * R) * 1 := by rw [mul_one]; gcongr
        _ ≤ C_x * ((2 / m) * S_b * R) * (R / m) := by gcongr
        _ = (C_x * (2 / m ^ 2) * S_b) * R ^ 2 := by ring
    calc |-(C_x * β / m) * w i * (c0_b * R + ∑ k : Fin n, ck_b k * w k) -
            C_x * (c0_b * (w i / m) +
              ∑ k : Fin n, ck_b k * ((m / R) * massShellInvMetric m w i k))|
        ≤ |-(C_x * β / m) * w i * (c0_b * R + ∑ k : Fin n, ck_b k * w k)| +
            |C_x * (c0_b * (w i / m) +
              ∑ k : Fin n, ck_b k * ((m / R) * massShellInvMetric m w i k))| := abs_sub _ _
      _ ≤ (C_x * (β / m) * S_b) * R ^ 2 + (C_x * (2 / m ^ 2) * S_b) * R ^ 2 := add_le_add ht1 ht2
      _ = A_bound * R ^ 2 := by dsimp only [A_bound]; ring
  · set R := massShellTimeCoord m w with hR_def
    have hR_pos : 0 < R := massShellTimeCoord_pos hm w
    have hR_ne : R ≠ 0 := hR_pos.ne'
    have hm_ne : m ≠ 0 := hm.ne'
    have h1 : 1 ≤ R / m := h1_le w
    have h1_sq : 1 ≤ (R / m) ^ 2 := by nlinarith
    let pi_clm := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i
    let pk_clm : Fin n → (Fin n → ℝ) →L[ℝ] ℝ :=
      fun k ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) k
    have hψ_fd : HasFDerivAt
        (fun w' : Fin n → ℝ ↦ c0_b * massShellTimeCoord m w' + ∑ k : Fin n, ck_b k * w' k)
        (c0_b • fderiv ℝ (massShellTimeCoord m) w + ∑ k : Fin n, ck_b k • pk_clm k) w :=
      (((hasFDerivAt_massShellTimeCoord hm w).differentiableAt.hasFDerivAt.const_mul
        c0_b).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).add
        (HasFDerivAt.fun_sum fun k _ ↦ (((pk_clm k).hasFDerivAt (x := w)).const_mul
          (ck_b k)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl))
    have ht1_fd := (((pi_clm.hasFDerivAt (x := w)).const_mul (-(C_x * β / m))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)).mul hψ_fd
    have hρA_fd : ∀ k : Fin n,
        ∃ L_k : (Fin n → ℝ) →L[ℝ] ℝ,
          HasFDerivAt (fun w' : Fin n → ℝ ↦
            (m / massShellTimeCoord m w') * massShellInvMetric m w' i k) L_k w ∧
          |L_k (Pi.single i 1)| ≤ 4 / m := by
      intro k
      have hv0_fd := (hasFDerivAt_massShellTimeCoord hm w).differentiableAt.hasFDerivAt
      have hrho_fd : HasFDerivAt (fun w' : Fin n → ℝ ↦ m / massShellTimeCoord m w')
          ((-(m / R ^ 2)) • fderiv ℝ (massShellTimeCoord m) w) w := by
        refine (((hasDerivAt_inv hR_ne).comp_hasFDerivAt w hv0_fd).const_smul
          m).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun w' ↦ (div_eq_mul_inv m _).symm) |>.congr_fderiv ?_
        ext u; simp only [smul_apply, smul_eq_mul]; ring
      have hA_fd : HasFDerivAt (fun w' : Fin n → ℝ ↦ massShellInvMetric m w' i k)
          ((m ^ 2)⁻¹ • (w i • pk_clm k + w k • pi_clm)) w := by
        have hmul := (pi_clm.hasFDerivAt (x := w)).mul ((pk_clm k).hasFDerivAt (x := w))
        have hdiv : HasFDerivAt (fun w' : Fin n → ℝ ↦ (w' i * w' k) / m ^ 2)
            ((m ^ 2)⁻¹ • (w i • pk_clm k + w k • pi_clm)) w := by
          refine ((hmul.const_smul ((m ^ 2)⁻¹)).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun w' ↦ by
              change (w' i * w' k) / m ^ 2 = (m ^ 2)⁻¹ * (pi_clm w' * pk_clm k w')
              simp [pi_clm, pk_clm, div_eq_inv_mul])).congr_fderiv ?_
          ext u; simp [pi_clm, pk_clm]
        exact ((hasFDerivAt_const (if i = k then (1 : ℝ) else 0) w).add hdiv).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ ↦ rfl) |>.congr_fderiv (zero_add _)
      refine ⟨_, (hrho_fd.mul hA_fd).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl), ?_⟩
      simp only [add_apply, smul_apply, smul_eq_mul, pi_clm, pk_clm,
        ContinuousLinearMap.proj_apply, Pi.single_eq_same, fderiv_massShellTimeCoord_single hm,
        ← hR_def, mul_one]
      have hite_k : |(Pi.single i (1 : ℝ) : Fin n → ℝ) k| ≤ 1 := by
        by_cases hki : k = i
        · subst hki; simp
        · simp [Pi.single_eq_of_ne hki]
      have hp_a : |(m / R) * ((m ^ 2)⁻¹ *
          (w i * (Pi.single i (1 : ℝ) : Fin n → ℝ) k + w k))| ≤ 2 / m := by
        rw [abs_mul, abs_mul, abs_of_pos (div_pos hm hR_pos),
          abs_of_pos (inv_pos.mpr (sq_pos_of_pos hm))]
        have hsum_w : |w i * (Pi.single i (1 : ℝ) : Fin n → ℝ) k + w k| ≤ 2 * R := by
          calc |w i * (Pi.single i (1 : ℝ) : Fin n → ℝ) k + w k|
              ≤ |w i * (Pi.single i (1 : ℝ) : Fin n → ℝ) k| + |w k| := abs_add_le _ _
            _ ≤ |w i| * 1 + R := by
                rw [abs_mul]
                exact add_le_add (mul_le_mul_of_nonneg_left hite_k (abs_nonneg _))
                  (abs_coord_le_massShellTimeCoord hm w k)
            _ ≤ R + R := by linarith [abs_coord_le_massShellTimeCoord hm w i]
            _ = 2 * R := by ring
        calc (m / R) * ((m ^ 2)⁻¹ * |w i * (Pi.single i (1 : ℝ) : Fin n → ℝ) k + w k|)
            ≤ (m / R) * ((m ^ 2)⁻¹ * (2 * R)) := by gcongr
          _ = 2 / m := by field_simp [hR_ne, hm_ne]
      have hp_b : |massShellInvMetric m w i k * (-(m / R ^ 2) * (w i / R))| ≤ 2 / m := by
        have hA_le : |massShellInvMetric m w i k| ≤ 2 * (R / m) ^ 2 := by
          rw [massShellInvMetric_def]
          have hite : |if i = k then (1 : ℝ) else 0| ≤ 1 := by split_ifs <;> norm_num
          have hwk : |w i * w k / m ^ 2| ≤ (R / m) ^ 2 := by
            rw [abs_div, abs_mul, abs_sq, div_pow,
              div_le_div_iff_of_pos_right (sq_pos_of_pos hm), sq]
            exact mul_le_mul (abs_coord_le_massShellTimeCoord hm w i)
              (abs_coord_le_massShellTimeCoord hm w k) (abs_nonneg _) hR_pos.le
          calc |(if i = k then (1 : ℝ) else 0) + w i * w k / m ^ 2|
              ≤ |if i = k then (1 : ℝ) else 0| + |w i * w k / m ^ 2| := abs_add_le _ _
            _ ≤ 1 + (R / m) ^ 2 := add_le_add hite hwk
            _ ≤ 2 * (R / m) ^ 2 := by linarith
        have hwi_R : |w i / R| ≤ 1 := by
          rw [abs_div, abs_of_pos hR_pos, div_le_one hR_pos]
          exact abs_coord_le_massShellTimeCoord hm w i
        rw [abs_mul, abs_mul, abs_neg, abs_of_pos (div_pos hm (sq_pos_of_pos hR_pos))]
        calc |massShellInvMetric m w i k| * ((m / R ^ 2) * |w i / R|)
            ≤ (2 * (R / m) ^ 2) * ((m / R ^ 2) * 1) := by gcongr
          _ = 2 / m := by field_simp [hR_ne, hm_ne]
      calc |(m / R) * ((m ^ 2)⁻¹ * (w i * (Pi.single i (1 : ℝ) : Fin n → ℝ) k + w k)) +
              massShellInvMetric m w i k * (-(m / R ^ 2) * (w i / R))|
          ≤ |(m / R) * ((m ^ 2)⁻¹ * (w i * (Pi.single i (1 : ℝ) : Fin n → ℝ) k + w k))| +
              |massShellInvMetric m w i k * (-(m / R ^ 2) * (w i / R))| := abs_add_le _ _
        _ ≤ 2 / m + 2 / m := add_le_add hp_a hp_b
        _ = 4 / m := by ring
    choose L_k hLk_fd hLk_le using hρA_fd
    have hw_div_fd : HasFDerivAt (fun w' : Fin n → ℝ ↦ w' i / m) ((1 / m) • pi_clm) w :=
      ((pi_clm.hasFDerivAt (x := w)).const_mul (1 / m)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun w' ↦ by
          change w' i / m = (1 / m) * w' i; ring)
    have ht2_fd := (((hw_div_fd.const_mul
      c0_b).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).add
      (HasFDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) ↦
        (((hLk_fd k).const_mul (ck_b k)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ ↦ rfl)))).const_mul C_x
    have hF_fd : HasFDerivAt F _ w := ht1_fd.sub ht2_fd
    rw [hF_fd.fderiv]
    simp only [sub_apply, add_apply, smul_apply, FunLike.coe_sum, Finset.sum_apply,
      pi_clm, pk_clm, ContinuousLinearMap.proj_apply, Pi.single_eq_same,
      fderiv_massShellTimeCoord_single hm, ← hR_def, smul_eq_mul, mul_one]
    have hp1_le : |c0_b * R + ∑ k : Fin n, ck_b k * w k| ≤ S_b * R := by
      have hs_le : |∑ k : Fin n, ck_b k * w k| ≤ (∑ k : Fin n, |ck_b k|) * R := by
        rw [Finset.sum_mul]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (abs_coord_le_massShellTimeCoord hm w k) (abs_nonneg _)
      calc |c0_b * R + ∑ k : Fin n, ck_b k * w k|
          ≤ |c0_b * R| + |∑ k : Fin n, ck_b k * w k| := abs_add_le _ _
        _ ≤ |c0_b| * R + (∑ k : Fin n, |ck_b k|) * R := by
            rw [abs_mul, abs_of_pos hR_pos]; exact add_le_add le_rfl hs_le
        _ = S_b * R := by dsimp only [S_b]; ring
    have hdψ_le : |c0_b * (w i / R) + ∑ k : Fin n, ck_b k * (Pi.single i (1 : ℝ) : Fin n → ℝ) k| ≤
        S_b := by
      have hwi_R : |w i / R| ≤ 1 := by
        rw [abs_div, abs_of_pos hR_pos, div_le_one hR_pos]
        exact abs_coord_le_massShellTimeCoord hm w i
      have hs_le : |∑ k : Fin n, ck_b k * (Pi.single i (1 : ℝ) : Fin n → ℝ) k| ≤
          ∑ k : Fin n, |ck_b k| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
        rw [abs_mul]
        have hk1 : |(Pi.single i (1 : ℝ) : Fin n → ℝ) k| ≤ 1 := by
          by_cases hki : k = i
          · subst hki; simp
          · simp [Pi.single_eq_of_ne hki]
        exact mul_le_of_le_one_right (abs_nonneg _) hk1
      calc |c0_b * (w i / R) + ∑ k : Fin n, ck_b k * (Pi.single i (1 : ℝ) : Fin n → ℝ) k|
          ≤ |c0_b * (w i / R)| +
              |∑ k : Fin n, ck_b k * (Pi.single i (1 : ℝ) : Fin n → ℝ) k| := abs_add_le _ _
        _ ≤ |c0_b| * 1 + ∑ k : Fin n, |ck_b k| := by
            rw [abs_mul]
            exact add_le_add (mul_le_mul_of_nonneg_left hwi_R (abs_nonneg _)) hs_le
        _ = S_b := by dsimp only [S_b]; ring
    have hpart1 :
        |-(C_x * β / m) * w i *
            (c0_b * (w i / R) + ∑ k : Fin n, ck_b k * (Pi.single i (1 : ℝ) : Fin n → ℝ) k) +
          (c0_b * R + ∑ k : Fin n, ck_b k * w k) * -(C_x * β / m)| ≤
          (C_x * (2 * β / m ^ 2) * S_b) * R ^ 2 := by
      have ha : |-(C_x * β / m) * w i *
          (c0_b * (w i / R) + ∑ k : Fin n, ck_b k * (Pi.single i (1 : ℝ) : Fin n → ℝ) k)| ≤
          (C_x * β / m) * S_b * R := by
        rw [abs_mul, abs_mul, abs_neg, abs_of_pos (div_pos (mul_pos hC_pos hβ) hm)]
        calc (C_x * β / m) * |w i| *
              |c0_b * (w i / R) + ∑ k : Fin n, ck_b k * (Pi.single i (1 : ℝ) : Fin n → ℝ) k|
            ≤ (C_x * β / m) * R * S_b := by
              gcongr
              exact abs_coord_le_massShellTimeCoord hm w i
          _ = (C_x * β / m) * S_b * R := by ring
      have hb : |(c0_b * R + ∑ k : Fin n, ck_b k * w k) * -(C_x * β / m)| ≤
          (C_x * β / m) * S_b * R := by
        rw [abs_mul, abs_neg, abs_of_pos (div_pos (mul_pos hC_pos hβ) hm)]
        calc |c0_b * R + ∑ k : Fin n, ck_b k * w k| * (C_x * β / m)
            ≤ (S_b * R) * (C_x * β / m) :=
              mul_le_mul_of_nonneg_right hp1_le (by positivity)
          _ = (C_x * β / m) * S_b * R := by ring
      calc |-(C_x * β / m) * w i *
              (c0_b * (w i / R) + ∑ k : Fin n, ck_b k * (Pi.single i (1 : ℝ) : Fin n → ℝ) k) +
            (c0_b * R + ∑ k : Fin n, ck_b k * w k) * -(C_x * β / m)|
          ≤ (C_x * β / m) * S_b * R + (C_x * β / m) * S_b * R :=
            (abs_add_le _ _).trans (add_le_add ha hb)
        _ = (2 * C_x * β / m * S_b * R) * 1 := by ring
        _ ≤ (2 * C_x * β / m * S_b * R) * (R / m) := by gcongr
        _ = (C_x * (2 * β / m ^ 2) * S_b) * R ^ 2 := by ring
    have hpart2 :
        |C_x * (c0_b * (1 / m) + ∑ k : Fin n, ck_b k * L_k k (Pi.single i 1))| ≤
          (C_x * (4 / m ^ 3) * S_b) * R ^ 2 := by
      have hc0_m : |c0_b * (1 / m)| ≤ |c0_b| * (4 / m) := by
        rw [abs_mul, abs_of_pos (one_div_pos.mpr hm)]
        have h14 : 1 / m ≤ 4 / m := by
          rw [div_le_div_iff_of_pos_right hm]; norm_num
        exact mul_le_mul_of_nonneg_left h14 (abs_nonneg _)
      have hs_m : |∑ k : Fin n, ck_b k * L_k k (Pi.single i 1)| ≤
          (∑ k : Fin n, |ck_b k|) * (4 / m) := by
        rw [Finset.sum_mul]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hLk_le k) (abs_nonneg _)
      have htot_m : |c0_b * (1 / m) + ∑ k : Fin n, ck_b k * L_k k (Pi.single i 1)| ≤
          (4 / m) * S_b := by
        calc |c0_b * (1 / m) + ∑ k : Fin n, ck_b k * L_k k (Pi.single i 1)|
            ≤ |c0_b| * (4 / m) + (∑ k : Fin n, |ck_b k|) * (4 / m) :=
              (abs_add_le _ _).trans (add_le_add hc0_m hs_m)
          _ = (4 / m) * S_b := by dsimp only [S_b]; ring
      rw [abs_mul, abs_of_pos hC_pos]
      calc C_x * |c0_b * (1 / m) + ∑ k : Fin n, ck_b k * L_k k (Pi.single i 1)|
          ≤ (C_x * ((4 / m) * S_b)) * 1 := by rw [mul_one]; gcongr
        _ ≤ (C_x * ((4 / m) * S_b)) * (R / m) ^ 2 := by gcongr
        _ = (C_x * (4 / m ^ 3) * S_b) * R ^ 2 := by ring
    calc |(-(C_x * β / m) * w i *
              (c0_b * (w i / R) + ∑ k : Fin n, ck_b k * (Pi.single i (1 : ℝ) : Fin n → ℝ) k) +
            (c0_b * R + ∑ k : Fin n, ck_b k * w k) * -(C_x * β / m)) -
          C_x * (c0_b * (1 / m) + ∑ k : Fin n, ck_b k * L_k k (Pi.single i 1))|
        ≤ (C_x * (2 * β / m ^ 2) * S_b) * R ^ 2 + (C_x * (4 / m ^ 3) * S_b) * R ^ 2 :=
          (abs_sub _ _).trans (add_le_add hpart1 hpart2)
      _ = B_bound * R ^ 2 := by dsimp only [B_bound]; ring

end DeSitterExponentialRegularity

end Papers.arxiv_2403_12270
