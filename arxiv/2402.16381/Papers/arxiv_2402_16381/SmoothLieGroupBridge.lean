module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilyes Aberaouze, Mohamed Boucetta,
   "Left-invariant Codazzi tensors and harmonic curvature on Lie groups endowed with a left
   invariant Lorentzian metric", arXiv:2402.16381, https://arxiv.org/abs/2402.16381. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2402_16381.LorentzianAlgebra
public import PaperLib.Geometry.Lorentzian.Basic
public import PaperLib.Geometry.PseudoRiemannian.Curvature
public import PaperLib.Geometry.PseudoRiemannian.CurveBitension
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Existence

/-!
# Smooth Left-Invariant Lorentzian Lie Group Bridge

Connects algebraic Lorentzian metric Lie algebras (`Papers.arxiv_2402_16381.LorentzianAlgebra`)
with smooth left-invariant Lorentzian metrics, harmonic curvature, and Ricci parallelism on
finite-dimensional real Lie groups.
-/

@[expose] public section

open Bundle CovariantDerivative FiberBundle Manifold VectorField
open scoped ContDiff Manifold

noncomputable section

namespace Papers.arxiv_2402_16381

/-! ### 5. Smooth Left-Invariant Lorentzian Lie Group Bridge -/

section SmoothLieGroupBridge

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
private def leftTransEquiv (x : G) : GroupLieAlgebra I G ≃ₗ[ℝ] TangentSpace I x :=
  have : ContMDiffMul I 1 G := ContMDiffMul.of_le (n := ∞) (by simp)
  { toFun := fun a ↦ mulInvariantVectorField a x
    invFun := mfderiv I I (x⁻¹ * ·) x
    left_inv := fun a ↦ TauCeti.mfderiv_inv_mul_mulInvariantVectorField a x
    right_inv := fun v ↦ TauCeti.mulInvariantVectorField_mfderiv_inv_mul v
    map_add' := fun a a' ↦ by rw [mulInvariantVectorField_add, Pi.add_apply]
    map_smul' := fun r a ↦ by rw [mulInvariantVectorField_smul, Pi.smul_apply]; rfl }

section MetricDefs
variable (b : TangentSpace I (1 : G) →L[ℝ] TangentSpace I (1 : G) →L[ℝ] ℝ)
  (hb : IsLorentzianBilin b.toBilinForm)

/-- The **left-invariant smooth Lorentzian metric** on `G` induced by a Lorentzian continuous
bilinear form `b` on its Lie algebra `T₁G`. -/
def leftInvariantLorentzianMetric :
    TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := G) :=
  TauCeti.Manifold.leftInvariantNondegenerateMetric b hb.1 hb.2.1
theorem leftInvariantLorentzianMetric_def :
    leftInvariantLorentzianMetric b hb =
      TauCeti.Manifold.leftInvariantNondegenerateMetric b hb.1 hb.2.1 := rfl
@[simp] theorem leftInvariantLorentzianMetric_one :
    leftInvariantLorentzianMetric b hb 1 = b := by
  rw [leftInvariantLorentzianMetric_def]
  exact TauCeti.Manifold.leftInvariantNondegenerateMetric_one b hb.1 hb.2.1
@[simp] theorem leftInvariantLorentzianMetric_mulInvariantVectorField
    (x : G) (u v : TangentSpace I (1 : G)) : leftInvariantLorentzianMetric b hb x
      (mulInvariantVectorField u x) (mulInvariantVectorField v x) = b u v := by
  rw [leftInvariantLorentzianMetric_def]
  exact TauCeti.Manifold.leftInvariantNondegenerateMetric_mulInvariantVectorField
    b hb.1 hb.2.1 x u v
/-- The left-invariant smooth metric induced by a Lorentzian bilinear form on `T₁G` is Lorentzian
of spatial dimension `Module.finrank ℝ E - 1`. -/
theorem isLorentzianMetric_leftInvariantLorentzianMetric :
    TauCeti.Manifold.IsLorentzianMetric (Module.finrank ℝ E - 1)
      (leftInvariantLorentzianMetric b hb) := by
  rw [TauCeti.Manifold.isLorentzianMetric_iff]
  intro x; let e : TangentSpace I (1 : G) ≃ₗ[ℝ] TangentSpace I x := leftTransEquiv x
  have hlorx : IsLorentzianBilin (leftInvariantLorentzianMetric b hb x).toBilinForm :=
    (isLorentzianBilin_iff_of_isometry e fun u v ↦ by
      change leftInvariantLorentzianMetric b hb x
        (mulInvariantVectorField u x) (mulInvariantVectorField v x) = b u v
      exact leftInvariantLorentzianMetric_mulInvariantVectorField b hb x u v).2 hb
  refine Prod.ext ?_ ?_
  · rw [TauCeti.Manifold.ContMDiffNondegenerateMetric.signature_fst]
    exact IsLorentzianBilin.sigPos_eq hlorx
  · rw [TauCeti.Manifold.ContMDiffNondegenerateMetric.signature_snd]
    exact hlorx.2.2

/-- Dimension-indexed form of `isLorentzianMetric_leftInvariantLorentzianMetric` when
`Module.finrank ℝ E = n + 1`. -/
theorem isLorentzianMetric_leftInvariantLorentzianMetric_of_finrank
    {n : ℕ} (hn : Module.finrank ℝ E = n + 1) :
    TauCeti.Manifold.IsLorentzianMetric n (leftInvariantLorentzianMetric b hb) := by
  have h := isLorentzianMetric_leftInvariantLorentzianMetric b hb
  rwa [hn, Nat.add_sub_cancel] at h

end MetricDefs

section CodazziBilinDefs
variable [FiniteDimensional ℝ E] (cov : CovariantDerivative I E (fun x : G ↦ TangentSpace I x))
  (B : (x : G) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)

/-- A field of continuous bilinear forms `B` is **Codazzi** if `(∇_u B)(v, w) = (∇_v B)(u, w)`. -/
def IsCodazziBilin : Prop := ∀ (x : G) (u v w : TangentSpace I x),
    cov.derivBilinearTensor B x v w u = cov.derivBilinearTensor B x u w v
theorem isCodazziBilin_def : IsCodazziBilin cov B ↔ ∀ (x : G) (u v w : TangentSpace I x),
      cov.derivBilinearTensor B x v w u = cov.derivBilinearTensor B x u w v := Iff.rfl
@[simp, grind =] theorem isCodazziBilin_iff :
    IsCodazziBilin cov B ↔ ∀ (x : G) (u v w : TangentSpace I x),
      cov.derivBilinearTensor B x v w u = cov.derivBilinearTensor B x u w v := Iff.rfl
end CodazziBilinDefs

section ManifoldProps
variable [FiniteDimensional ℝ E] [T2Space G]
  (cov : CovariantDerivative I E (fun x : G ↦ TangentSpace I x))
  [ContMDiffCovariantDerivative cov ∞]

/-- Continuous bilinear form field induced by `cov.ricciTensor`. -/
def ricciBilinCLM (x : G) : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  (LinearMap.toContinuousLinearMap.toLinearMap.comp (cov.ricciTensor x)).toContinuousLinearMap
@[simp, grind =] theorem ricciBilinCLM_apply (x : G) (u v : TangentSpace I x) :
    ricciBilinCLM cov x u v = cov.ricciTensor x u v := rfl

/-- A smooth manifold with connection `cov` has **harmonic curvature** if its Ricci tensor field
is a Codazzi tensor. -/
def IsManifoldHarmonicCurvature : Prop := IsCodazziBilin cov (ricciBilinCLM cov)
theorem isManifoldHarmonicCurvature_def :
    IsManifoldHarmonicCurvature cov ↔ IsCodazziBilin cov (ricciBilinCLM cov) := Iff.rfl
@[simp, grind =] theorem isManifoldHarmonicCurvature_iff :
    IsManifoldHarmonicCurvature cov ↔ IsCodazziBilin cov (ricciBilinCLM cov) := Iff.rfl

/-- A smooth manifold with connection `cov` is **Ricci-parallel** if its Ricci tensor field is
parallel for `cov`. -/
def IsManifoldRicciParallel : Prop := TauCeti.Manifold.IsParallelBilin cov (ricciBilinCLM cov)
theorem isManifoldRicciParallel_def :
    IsManifoldRicciParallel cov ↔ TauCeti.Manifold.IsParallelBilin cov (ricciBilinCLM cov) :=
  Iff.rfl
@[simp, grind =] theorem isManifoldRicciParallel_iff :
    IsManifoldRicciParallel cov ↔ TauCeti.Manifold.IsParallelBilin cov (ricciBilinCLM cov) :=
  Iff.rfl
theorem IsManifoldRicciParallel.isManifoldHarmonicCurvature (hp : IsManifoldRicciParallel cov) :
    IsManifoldHarmonicCurvature cov := by
  rw [isManifoldRicciParallel_iff, TauCeti.Manifold.isParallelBilin_iff] at hp
  rw [isManifoldHarmonicCurvature_iff, isCodazziBilin_iff]
  intro x u v w; rw [hp x u v w, hp x v u w]

end ManifoldProps

theorem ricciBilin_eq_trace_algCurvEndo [FiniteDimensional ℝ E]
    (b : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)) (hnd : b.Nondegenerate)
    (u v : GroupLieAlgebra I G) :
    ricciBilin b hnd u v = LinearMap.trace ℝ (GroupLieAlgebra I G)
      (TauCeti.Manifold.algCurvEndo (leviCivita b hnd) u v) := by
  rw [ricciBilin_def]; congr 1; ext w
  simp only [LinearMap.flip_apply, curvOp_apply, TauCeti.Manifold.algCurvEndo_apply,
    ← lie_skew u w, map_neg, LinearMap.neg_apply]; abel
private theorem forall_mulInvariantVectorField_iff {P : ∀ x : G,
    TangentSpace I x → TangentSpace I x → TangentSpace I x → Prop}
    (hL : ∀ x u v w, P x (mulInvariantVectorField u x)
      (mulInvariantVectorField v x) (mulInvariantVectorField w x) ↔
      P 1 (mulInvariantVectorField u 1) (mulInvariantVectorField v 1)
        (mulInvariantVectorField w 1)) :
    (∀ x u' v' w', P x u' v' w') ↔ ∀ u v w, P 1 (mulInvariantVectorField u 1)
        (mulInvariantVectorField v 1) (mulInvariantVectorField w 1) := by
  have : ContMDiffMul I 1 G := ContMDiffMul.of_le (n := ∞) (by simp)
  refine ⟨fun h u v w ↦ h 1 _ _ _, fun h x u' v' w' ↦ ?_⟩
  obtain ⟨u, rfl⟩ := TauCeti.exists_mulInvariantVectorField_eq u'
  obtain ⟨v, rfl⟩ := TauCeti.exists_mulInvariantVectorField_eq v'
  obtain ⟨w, rfl⟩ := TauCeti.exists_mulInvariantVectorField_eq w'
  exact (hL x u v w).2 (h u v w)

section BridgeThms
variable [FiniteDimensional ℝ E]
  (b : TangentSpace I (1 : G) →L[ℝ] TangentSpace I (1 : G) →L[ℝ] ℝ)
  (hb : IsLorentzianBilin b.toBilinForm)
theorem leviCivitaConnection_leftInvariant_eq (u v : GroupLieAlgebra I G) (x : G) :
    (leftInvariantLorentzianMetric b hb).leviCivitaConnection
        (mulInvariantVectorField v) x (mulInvariantVectorField u x) =
      mulInvariantVectorField (leviCivita b.toBilinForm hb.2.1 u v) x := by
  refine (leftInvariantLorentzianMetric b hb).isLeviCivitaConnection_leviCivitaConnection
    |>.apply_mulInvariantVectorField_eq (fun y a c ↦ ?_) (fun z ↦ ?_) x
  · simp only [leftInvariantLorentzianMetric_mulInvariantVectorField,
      leftInvariantLorentzianMetric_one]
  · simp only [leftInvariantLorentzianMetric_one]
    exact two_mul_apply_leviCivita b.toBilinForm hb.2.1 u v z
theorem ricciTensor_leftInvariant_eq [T2Space G] (u v : GroupLieAlgebra I G) (x : G) :
    let g := leftInvariantLorentzianMetric b hb
    have : ContMDiffCovariantDerivative g.leviCivitaConnection ∞ :=
      g.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl
    g.leviCivitaConnection.ricciTensor x
        (mulInvariantVectorField u x) (mulInvariantVectorField v x) =
      ricciBilin b.toBilinForm hb.2.1 u v := by
  intro g hcov; rw [TauCeti.Manifold.ricciTensor_mulInvariantVectorField_eq_trace
    (leviCivita b.toBilinForm hb.2.1)
    (fun a c y ↦ leviCivitaConnection_leftInvariant_eq b hb a c y) u v x]
  exact (ricciBilin_eq_trace_algCurvEndo b.toBilinForm hb.2.1 u v).symm
theorem derivBilinearTensor_ricciBilinCLM_leftInvariant [T2Space G]
    (x : G) (u v w : GroupLieAlgebra I G) :
    let g := leftInvariantLorentzianMetric b hb
    have : ContMDiffCovariantDerivative g.leviCivitaConnection ∞ :=
      g.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl
    g.leviCivitaConnection.derivBilinearTensor (ricciBilinCLM g.leviCivitaConnection) x
        (mulInvariantVectorField v x) (mulInvariantVectorField w x)
        (mulInvariantVectorField u x) =
      -ricciBilin b.toBilinForm hb.2.1
          (leviCivita b.toBilinForm hb.2.1 u v) w -
        ricciBilin b.toBilinForm hb.2.1 v
          (leviCivita b.toBilinForm hb.2.1 u w) := by
  intro g hcov
  have h1 := ricciTensor_leftInvariant_eq b hb (leviCivita b.toBilinForm hb.2.1 u v) w 1
  have h2 := ricciTensor_leftInvariant_eq b hb v (leviCivita b.toBilinForm hb.2.1 u w) 1
  simp only [mulInvariantVectorField_one] at h1 h2
  rw [TauCeti.Manifold.derivBilinearTensor_mulInvariantVectorField
    (leviCivita b.toBilinForm hb.2.1) (ricciBilinCLM g.leviCivitaConnection) x
    (fun σ τ hσ hτ ↦ by
      simpa only [ricciBilinCLM_apply] using
        g.leviCivitaConnection.mdifferentiableAt_ricciTensor_apply hσ hτ)
    (fun y p q ↦ by
      have hpq := ricciTensor_leftInvariant_eq b hb p q 1
      simp only [mulInvariantVectorField_one] at hpq; simpa only [ricciBilinCLM_apply] using
        (ricciTensor_leftInvariant_eq b hb p q y).trans hpq.symm)
    (fun p q y ↦ leviCivitaConnection_leftInvariant_eq b hb p q y) u v w]
  simp only [g, ricciBilinCLM_apply, h1, h2]
theorem hasHarmonicCurvature_leftInvariant_iff [T2Space G] :
    let g := leftInvariantLorentzianMetric b hb
    have : ContMDiffCovariantDerivative g.leviCivitaConnection ∞ :=
      g.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl
    IsManifoldHarmonicCurvature g.leviCivitaConnection ↔
      HasHarmonicCurvature b.toBilinForm hb.2.1 := by
  intro g hcov; rw [isManifoldHarmonicCurvature_iff, isCodazziBilin_iff, hasHarmonicCurvature_iff,
    isCodazziOp_iff_eq, and_iff_right (isGSelfAdjoint_ricciOp hb.1 hb.2.1),
    forall_mulInvariantVectorField_iff (fun x u v w ↦ by
      simp only [g, derivBilinearTensor_ricciBilinCLM_leftInvariant b hb])]
  refine forall₃_congr fun u v w ↦ ?_
  simp only [g, derivBilinearTensor_ricciBilinCLM_leftInvariant b hb, ← apply_ricciOp,
    ricciBilin_comm hb.1 hb.2.1 _ (leviCivita b.toBilinForm hb.2.1 _ _),
    apply_ricciOp_comm hb.1 hb.2.1]
  constructor <;> intro h <;> linarith
theorem isRicciParallel_leftInvariant_iff [T2Space G] : let g := leftInvariantLorentzianMetric b hb
    have : ContMDiffCovariantDerivative g.leviCivitaConnection ∞ :=
      g.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl
    IsManifoldRicciParallel g.leviCivitaConnection ↔
      IsRicciParallel b.toBilinForm hb.2.1 := by
  intro g hcov; rw [isManifoldRicciParallel_iff, TauCeti.Manifold.isParallelBilin_iff,
    isRicciParallel_iff_bilin hb.1 hb.2.1,
    forall_mulInvariantVectorField_iff (fun x u v w ↦ by
      simp only [g, derivBilinearTensor_ricciBilinCLM_leftInvariant b hb])]
  refine forall₃_congr fun u v w ↦ ?_
  simp only [g, derivBilinearTensor_ricciBilinCLM_leftInvariant b hb]
  constructor <;> intro h <;> linarith

end BridgeThms

end SmoothLieGroupBridge

end Papers.arxiv_2402_16381
