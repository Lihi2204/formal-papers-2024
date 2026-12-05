module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nils Schild, Mario Räth, Klaus Hallatschek,
   Katharina Kormann, "Convergence of Splitting Methods on Rotating Grids for the Magnetized
   Vlasov Equation", arXiv:2406.09941, https://arxiv.org/abs/2406.09941, DOI:
   https://doi.org/10.1137/24m1659327. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_09941.CharacteristicFlows
public import Papers.arxiv_2406_09941.ExponentialSplitting

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Physical-Frame 3-D Spatial-Velocity Splitting and Density Invariance (`arXiv:2406.09941`)

Formalizes the physical-frame three-dimensional spatial and velocity transport vector fields and
flows (`physSpatialFlow`, `physVelocityProp`, `physVelocityFlow`), local $O(|h|^3)$ accuracy of the
3-D Strang pullback propagator, and exact invariance of `particleDensity` and
`quasiNeutralElectricField` under velocity advection.

## Main declarations

- `physSpatialAutoField`, `physVelocityAutoField`, `physSpatialFlow`, `physVelocityProp`,
  `physVelocityFlow`, `phys3DStrangPullback_local_error_le`,
  `phys3DStrangPullback_backtracing_local_error_le`.
- `physVelocityAdvectDist`, `measurePreserving_physVelocityProp_snd`,
  `particleDensity_physVelocityAdvectDist`, `quasiNeutralElectricField_physVelocityAdvectDist`.

## Source correspondence

- `Paper.tex` (`arXiv:2406.09941`): Section 3.2
  (`\label{subsec:IntegratorsForTheVlasovEquation}`, lines 576–624).

-/

@[expose] public section

open MeasureTheory Set
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2406_09941

private noncomputable def physEuclidCoord (i : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) i
private noncomputable def physBasisVec (i : Fin 3) : EuclideanSpace ℝ (Fin 3) :=
  PiLp.single 2 i (1 : ℝ)
private lemma physSingle_eq_smul_basis (i : Fin 3) (c : ℝ) :
    (PiLp.single 2 i c : EuclideanSpace ℝ (Fin 3)) = c • physBasisVec i := by
  ext k; by_cases hk : k = i <;> simp [physBasisVec, hk]
private lemma physEuclidVec3_eq_sum_basis (x y z : ℝ) :
    euclidVec3 x y z = x • physBasisVec 0 + y • physBasisVec 1 + z • physBasisVec 2 := by
  ext i; fin_cases i <;> simp [euclidVec3_def, physBasisVec]
private lemma continuous_euclidVec3_comp {α : Type*} [TopologicalSpace α] {f g h : α → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    Continuous (fun a ↦ euclidVec3 (f a) (g a) (h a)) := by
  have heq : (fun a ↦ euclidVec3 (f a) (g a) (h a)) =
      fun a ↦ f a • physBasisVec 0 + g a • physBasisVec 1 + h a • physBasisVec 2 := by
    funext a; exact physEuclidVec3_eq_sum_basis (f a) (g a) (h a)
  rw [heq]
  exact ((hf.smul continuous_const).add (hg.smul continuous_const)).add (hh.smul continuous_const)
private lemma continuous_cyclotronRot_uncurry (ω : ℝ) :
    Continuous (fun sv : ℝ × EuclideanSpace ℝ (Fin 3) ↦ cyclotronRotEquiv ω sv.1 sv.2) := by
  have heq : (fun sv : ℝ × EuclideanSpace ℝ (Fin 3) ↦ cyclotronRotEquiv ω sv.1 sv.2) = fun sv ↦
      euclidVec3 (Real.cos (ω * sv.1) * sv.2 0 - Real.sin (ω * sv.1) * sv.2 1)
        (Real.sin (ω * sv.1) * sv.2 0 + Real.cos (ω * sv.1) * sv.2 1) (sv.2 2) := by
    funext sv; exact cyclotronRotEquiv_apply ω sv.1 sv.2
  rw [heq]
  have hθ : Continuous (fun sv : ℝ × EuclideanSpace ℝ (Fin 3) ↦ ω * sv.1) :=
    continuous_const.mul continuous_fst
  have hc (i : Fin 3) : Continuous (fun sv : ℝ × EuclideanSpace ℝ (Fin 3) ↦ sv.2 i) :=
    Continuous.comp (g := physEuclidCoord i) (f := Prod.snd)
      (physEuclidCoord i).continuous continuous_snd
  have hcos : Continuous (fun sv : ℝ × EuclideanSpace ℝ (Fin 3) ↦ Real.cos (ω * sv.1)) :=
    Real.continuous_cos.comp hθ
  have hsin : Continuous (fun sv : ℝ × EuclideanSpace ℝ (Fin 3) ↦ Real.sin (ω * sv.1)) :=
    Real.continuous_sin.comp hθ
  exact continuous_euclidVec3_comp
    ((hcos.mul (hc 0)).sub (hsin.mul (hc 1)))
    ((hsin.mul (hc 0)).add (hcos.mul (hc 1)))
    (hc 2)
private lemma continuous_cyclotronRot_orbit (ω : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    Continuous (fun s : ℝ ↦ cyclotronRotEquiv ω s u) :=
  Continuous.comp
    (g := fun sv : ℝ × EuclideanSpace ℝ (Fin 3) ↦ cyclotronRotEquiv ω sv.1 sv.2)
    (f := fun s : ℝ ↦ (s, u))
    (continuous_cyclotronRot_uncurry ω) (continuous_id.prodMk continuous_const)

/-! ### 1. 3-D Spatial and Velocity Split Vector Fields, Exact Flows, and Strang Accuracy -/
/-- Autonomous spatial transport vector field `(x, v) ↦ (v, 0)` on 6-D phase space. -/
def physSpatialAutoField (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) := (z.2, 0)
theorem physSpatialAutoField_def (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    physSpatialAutoField z = (z.2, 0) := rfl
@[simp, grind =] theorem physSpatialAutoField_fst
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    (physSpatialAutoField z).1 = z.2 := rfl
@[simp, grind =] theorem physSpatialAutoField_snd
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    (physSpatialAutoField z).2 = 0 := rfl
/-- Autonomous velocity transport vector field `(x, v) ↦ (0, qm • E(x) + v × (ω e_z))` on 6-D phase
space for a time-frozen electric field `E` and axial cyclotron frequency `ω`. -/
noncomputable def physVelocityAutoField (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
  (0, qm • E z.1 + euclidCross z.2 (zAxisVec ω))
theorem physVelocityAutoField_def (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    physVelocityAutoField qm ω E z = (0, qm • E z.1 + euclidCross z.2 (zAxisVec ω)) := rfl
@[simp, grind =] theorem physVelocityAutoField_fst (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    (physVelocityAutoField qm ω E z).1 = 0 := rfl
@[simp, grind =] theorem physVelocityAutoField_snd (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    (physVelocityAutoField qm ω E z).2 = qm • E z.1 + euclidCross z.2 (zAxisVec ω) := rfl
/-- Exact additive splitting of `physVlasovAutoField` into spatial and velocity vector fields. -/
theorem physSpatialAutoField_add_physVelocityAutoField (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    physSpatialAutoField + physVelocityAutoField qm ω E = physVlasovAutoField qm ω E := by
  ext z : 1
  refine Prod.ext ?_ ?_ <;>
    simp [Pi.add_apply, physSpatialAutoField_def, physVelocityAutoField_def,
      physVlasovAutoField_def]
/-- Symmetric order of `physSpatialAutoField_add_physVelocityAutoField`. -/
theorem physVelocityAutoField_add_physSpatialAutoField (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    physVelocityAutoField qm ω E + physSpatialAutoField = physVlasovAutoField qm ω E := by
  rw [add_comm, physSpatialAutoField_add_physVelocityAutoField]
/-- Decomposition of the full Vlasov advection operator into spatial and velocity operators. -/
theorem advectionOp_physVlasovAutoField_eq_add (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (g : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    advectionOp (physVlasovAutoField qm ω E) g z =
      advectionOp physSpatialAutoField g z + advectionOp (physVelocityAutoField qm ω E) g z := by
  rw [← physSpatialAutoField_add_physVelocityAutoField, advectionOp_add_left]
/-- Identification of `advectionOp physSpatialAutoField g z` with `v · ∇_x g(x, v)`. -/
theorem advectionOp_physSpatialAutoField_eq
    {g : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ}
    {z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)} (hg : DifferentiableAt ℝ g z) :
    advectionOp physSpatialAutoField g z = fderiv ℝ (fun x ↦ g (x, z.2)) z.1 z.2 ∧
      advectionOp physSpatialAutoField g z = ⟪z.2, gradient (fun x ↦ g (x, z.2)) z.1⟫_ℝ := by
  have hx : HasFDerivAt (fun x ↦ g (x, z.2))
      ((fderiv ℝ g z).comp (ContinuousLinearMap.inl ℝ
        (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)))) z.1 :=
    hg.hasFDerivAt.comp z.1 (hasFDerivAt_prodMk_left (𝕜 := ℝ) z.1 z.2)
  have h1 : advectionOp physSpatialAutoField g z = fderiv ℝ (fun x ↦ g (x, z.2)) z.1 z.2 := by
    change fderiv ℝ g z (z.2, 0) = _
    rw [hx.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]
  exact ⟨h1, by rw [h1, hx.differentiableAt.hasGradientAt.fderiv_apply, real_inner_comm]⟩
/-- Identification of `advectionOp (physVelocityAutoField qm ω E) g z` with
`(qm • E(x) + v × (ω e_z)) · ∇_v g(x, v)`. -/
theorem advectionOp_physVelocityAutoField_eq (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    {g : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ}
    {z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)} (hg : DifferentiableAt ℝ g z) :
    advectionOp (physVelocityAutoField qm ω E) g z =
        fderiv ℝ (fun v ↦ g (z.1, v)) z.2 (qm • E z.1 + euclidCross z.2 (zAxisVec ω)) ∧
      advectionOp (physVelocityAutoField qm ω E) g z =
        ⟪qm • E z.1 + euclidCross z.2 (zAxisVec ω), gradient (fun v ↦ g (z.1, v)) z.2⟫_ℝ := by
  have hv : HasFDerivAt (fun v ↦ g (z.1, v))
      ((fderiv ℝ g z).comp (ContinuousLinearMap.inr ℝ
        (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)))) z.2 :=
    hg.hasFDerivAt.comp z.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) z.1 z.2)
  have h1 : advectionOp (physVelocityAutoField qm ω E) g z =
      fderiv ℝ (fun v ↦ g (z.1, v)) z.2 (qm • E z.1 + euclidCross z.2 (zAxisVec ω)) := by
    change fderiv ℝ g z (0, qm • E z.1 + euclidCross z.2 (zAxisVec ω)) = _
    rw [hv.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
  exact ⟨h1, by rw [h1, hv.differentiableAt.hasGradientAt.fderiv_apply, real_inner_comm]⟩
/-- Global `1`-Lipschitz continuity of `physSpatialAutoField`. -/
theorem lipschitzWith_physSpatialAutoField : LipschitzWith 1 physSpatialAutoField := by
  refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, Prod.norm_def, Prod.norm_def, NNReal.coe_one, one_mul]
  simp only [Prod.fst_sub, Prod.snd_sub, physSpatialAutoField_fst, physSpatialAutoField_snd,
    sub_self, norm_zero]
  exact max_le (le_max_right _ _) (le_max_of_le_left (norm_nonneg _))
/-- `C^n` smoothness of `physSpatialAutoField`. -/
theorem contDiff_physSpatialAutoField {n : WithTop ℕ∞} : ContDiff ℝ n physSpatialAutoField :=
  contDiff_snd.prodMk contDiff_const
/-- Global Lipschitz constant `|qm| * KE + |ω|` of `physVelocityAutoField`. -/
noncomputable def physVelocityLipConst (qm ω : ℝ) (KE : ℝ≥0) : ℝ≥0 := ‖qm‖₊ * KE + ‖ω‖₊
theorem physVelocityLipConst_def (qm ω : ℝ) (KE : ℝ≥0) :
    physVelocityLipConst qm ω KE = ‖qm‖₊ * KE + ‖ω‖₊ := rfl
/-- Global Lipschitz continuity of `physVelocityAutoField` when `E` is `KE`-Lipschitz. -/
theorem lipschitzWith_physVelocityAutoField (qm ω : ℝ)
    {E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {KE : ℝ≥0}
    (hE : LipschitzWith KE E) :
    LipschitzWith (physVelocityLipConst qm ω KE) (physVelocityAutoField qm ω E) := by
  refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, Prod.norm_def, Prod.norm_def, physVelocityLipConst_def]
  simp only [Prod.fst_sub, Prod.snd_sub, physVelocityAutoField_fst, physVelocityAutoField_snd,
    sub_self, norm_zero, NNReal.coe_add, NNReal.coe_mul, coe_nnNorm, Real.norm_eq_abs]
  refine max_le (by positivity) ?_
  have hsub : qm • E z₁.1 + euclidCross z₁.2 (zAxisVec ω) -
      (qm • E z₂.1 + euclidCross z₂.2 (zAxisVec ω)) =
      qm • (E z₁.1 - E z₂.1) + euclidCross (z₁.2 - z₂.2) (zAxisVec ω) := by
    rw [smul_sub, euclidCross_sub_left]; abel
  have hE_le : ‖E z₁.1 - E z₂.1‖ ≤ (KE : ℝ) * ‖z₁.1 - z₂.1‖ := by
    simpa only [dist_eq_norm] using hE.dist_le_mul z₁.1 z₂.1
  calc ‖qm • E z₁.1 + euclidCross z₁.2 (zAxisVec ω) -
        (qm • E z₂.1 + euclidCross z₂.2 (zAxisVec ω))‖
      ≤ ‖qm • (E z₁.1 - E z₂.1)‖ + ‖euclidCross (z₁.2 - z₂.2) (zAxisVec ω)‖ := by
        rw [hsub]; exact norm_add_le _ _
    _ ≤ |qm| * ((KE : ℝ) * ‖z₁.1 - z₂.1‖) + |ω| * ‖z₁.2 - z₂.2‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        exact add_le_add (mul_le_mul_of_nonneg_left hE_le (abs_nonneg qm))
          (norm_euclidCross_zAxisVec_le (z₁.2 - z₂.2) ω)
    _ ≤ (|qm| * (KE : ℝ) + |ω|) * max ‖z₁.1 - z₂.1‖ ‖z₁.2 - z₂.2‖ := by
        have hqmK : 0 ≤ |qm| * (KE : ℝ) := mul_nonneg (abs_nonneg qm) KE.coe_nonneg
        linarith [mul_le_mul_of_nonneg_left (le_max_left ‖z₁.1 - z₂.1‖ ‖z₁.2 - z₂.2‖) hqmK,
          mul_le_mul_of_nonneg_left (le_max_right ‖z₁.1 - z₂.1‖ ‖z₁.2 - z₂.2‖) (abs_nonneg ω)]
/-- `C^n` smoothness of `physVelocityAutoField` when `E` is `C^n`. -/
theorem contDiff_physVelocityAutoField {n : WithTop ℕ∞} (qm ω : ℝ)
    {E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hE : ContDiff ℝ n E) :
    ContDiff ℝ n (physVelocityAutoField qm ω E) := by
  have hE1 : ContDiff ℝ n (fun z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      qm • E z.1) := (hE.comp contDiff_fst).const_smul qm
  have hcr : ContDiff ℝ n (fun z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      euclidCross z.2 (zAxisVec ω)) :=
    contDiff_euclidCross.comp (contDiff_snd.prodMk contDiff_const)
  exact contDiff_const.prodMk (hE1.add hcr)
/-- Exact 3-D spatial free-streaming flow `(t, (x, v)) ↦ (x + t • v, v)`. -/
def physSpatialFlow : Flow ℝ (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) where
  toFun t z := (z.1 + t • z.2, z.2)
  cont' :=
    ((continuous_fst.comp continuous_snd).add
      (continuous_fst.smul (continuous_snd.comp continuous_snd))).prodMk
      (continuous_snd.comp continuous_snd)
  map_add' t₁ t₂ z := by
    refine Prod.ext ?_ rfl
    rw [add_smul, add_assoc]; simp only [add_right_inj]
    rw [add_comm (t₂ • z.2) (t₁ • z.2), ← add_smul, add_comm t₁ t₂]
  map_zero' z := by ext <;> simp
theorem physSpatialFlow_def (t : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    physSpatialFlow t z = (z.1 + t • z.2, z.2) := rfl
@[simp, grind =] theorem physSpatialFlow_apply (t : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    physSpatialFlow t z = (z.1 + t • z.2, z.2) := rfl
/-- Orbits of `physSpatialFlow` solve `z' = physSpatialAutoField z`. -/
theorem hasDerivAt_physSpatialFlow (t : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    HasDerivAt (fun s ↦ physSpatialFlow s z) (physSpatialAutoField (physSpatialFlow t z)) t := by
  have hx : HasDerivAt (fun s : ℝ ↦ z.1 + s • z.2) z.2 t := by
    simpa using ((hasDerivAt_id t).smul_const z.2).const_add z.1
  exact hx.prodMk (hasDerivAt_const t z.2)
/-- `physSpatialFlow` coincides identically with `TauCeti.flowOfLipschitz` of
`physSpatialAutoField`. -/
theorem physSpatialFlow_eq_flowOfLipschitz :
    physSpatialFlow =
      TauCeti.flowOfLipschitz physSpatialAutoField lipschitzWith_physSpatialAutoField := by
  ext t z : 2
  · have h := TauCeti.eq_flowOfLipschitz lipschitzWith_physSpatialAutoField
      (fun s ↦ hasDerivAt_physSpatialFlow s z) t
    simp only [Flow.map_zero_apply] at h; exact congrArg Prod.fst h
  · have h := TauCeti.eq_flowOfLipschitz lipschitzWith_physSpatialAutoField
      (fun s ↦ hasDerivAt_physSpatialFlow s z) t
    simp only [Flow.map_zero_apply] at h; exact congrArg Prod.snd h
/-- Closed-form 3-D velocity substep propagator advancing `(x, v)` along `physVelocityAutoField`
without regularity assumptions on `E`:
`V(t) = D_ω(t)⁻¹ v + ∫₀ᵗ D_ω(t - s)⁻¹ (qm • E(x)) ds`. -/
noncomputable def physVelocityProp (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (t : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
  (z.1, (cyclotronRotEquiv ω t).symm z.2 +
    ∫ s in (0 : ℝ)..t, (cyclotronRotEquiv ω (t - s)).symm (qm • E z.1))
theorem physVelocityProp_def (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (t : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    physVelocityProp qm ω E t z = (z.1, (cyclotronRotEquiv ω t).symm z.2 +
      ∫ s in (0 : ℝ)..t, (cyclotronRotEquiv ω (t - s)).symm (qm • E z.1)) := rfl
@[simp, grind =] theorem physVelocityProp_fst (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (t : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    (physVelocityProp qm ω E t z).1 = z.1 := rfl
/-- Factored rotating-frame representation of `(physVelocityProp qm ω E t z).2`:
`D_ω(t)⁻¹ (v + ∫₀ᵗ D_ω(s) (qm • E(x)) ds)`. -/
theorem physVelocityProp_snd_eq_symm_add_integral (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (t : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    (physVelocityProp qm ω E t z).2 = (cyclotronRotEquiv ω t).symm
      (z.2 + ∫ s in (0 : ℝ)..t, cyclotronRotEquiv ω s (qm • E z.1)) := by
  let u := qm • E z.1
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (cyclotronRotEquiv ω t).symm.toLinearIsometry.toContinuousLinearMap
  have hpull : (cyclotronRotEquiv ω t).symm (∫ s in (0 : ℝ)..t, cyclotronRotEquiv ω s u) =
      ∫ s in (0 : ℝ)..t, (cyclotronRotEquiv ω (t - s)).symm u := by
    have hcomm := (L.intervalIntegral_comp_comm
      (a := 0) (b := t) (μ := volume)
      ((continuous_cyclotronRot_orbit ω u).intervalIntegrable 0 t)).symm
    change L (∫ s in (0 : ℝ)..t, cyclotronRotEquiv ω s u) = _
    rw [hcomm]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    change (cyclotronRotEquiv ω t).symm (cyclotronRotEquiv ω s u) = _
    rw [cyclotronRotEquiv_symm, cyclotronRotEquiv_symm, ← cyclotronRotEquiv_add,
      show -t + s = -(t - s) by ring]
  rw [physVelocityProp_def, map_add, hpull]
@[simp, grind =] theorem physVelocityProp_zero (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    physVelocityProp qm ω E 0 z = z := by
  refine Prod.ext rfl ?_
  rw [physVelocityProp_snd_eq_symm_add_integral, intervalIntegral.integral_same, add_zero,
    cyclotronRotEquiv_symm, neg_zero, cyclotronRotEquiv_zero]; rfl
/-- Exact one-parameter additive flow law for `physVelocityProp` (for arbitrary `E`). -/
theorem physVelocityProp_add (qm ω : ℝ) (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (t₁ t₂ : ℝ) (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    physVelocityProp qm ω E (t₁ + t₂) z =
      physVelocityProp qm ω E t₁ (physVelocityProp qm ω E t₂ z) := by
  let u := qm • E z.1; have hcont := continuous_cyclotronRot_orbit ω u
  refine Prod.ext rfl ?_
  rw [physVelocityProp_snd_eq_symm_add_integral, physVelocityProp_snd_eq_symm_add_integral,
    physVelocityProp_fst, physVelocityProp_snd_eq_symm_add_integral]
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (cyclotronRotEquiv ω t₂).toLinearIsometry.toContinuousLinearMap
  have hshift : ∫ s in (0 : ℝ)..t₁, cyclotronRotEquiv ω s u =
      (cyclotronRotEquiv ω t₂).symm (∫ r in t₂..(t₁ + t₂), cyclotronRotEquiv ω r u) := by
    apply (cyclotronRotEquiv ω t₂).injective; rw [LinearIsometryEquiv.apply_symm_apply]
    have hcomm := (L.intervalIntegral_comp_comm
      (a := 0) (b := t₁) (μ := volume) (hcont.intervalIntegrable 0 t₁)).symm
    change L (∫ s in (0 : ℝ)..t₁, cyclotronRotEquiv ω s u) = _
    rw [hcomm]
    have hcomp : (fun s ↦ L (cyclotronRotEquiv ω s u)) =
        fun s ↦ cyclotronRotEquiv ω (s + t₂) u := by
      funext s; change cyclotronRotEquiv ω t₂ (cyclotronRotEquiv ω s u) = _
      rw [← cyclotronRotEquiv_add, add_comm]
    rw [hcomp]
    simpa [zero_add] using intervalIntegral.integral_comp_add_right
      (fun r ↦ cyclotronRotEquiv ω r u) t₂ (a := 0) (b := t₁)
  rw [hshift, ← map_add ((cyclotronRotEquiv ω t₂).symm), add_assoc,
    intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable 0 t₂)
      (hcont.intervalIntegrable t₂ (t₁ + t₂)),
    cyclotronRotEquiv_symm, cyclotronRotEquiv_symm]
  change cyclotronRotEquiv ω (-(t₁ + t₂)) _ =
    cyclotronRotEquiv ω (-t₁) (cyclotronRotEquiv ω (-t₂) _)
  rw [← cyclotronRotEquiv_add, show -t₁ + -t₂ = -(t₁ + t₂) by ring]
/-- For every electric field `E`, every trajectory of `physVelocityProp` solves
`z' = physVelocityAutoField qm ω E z` everywhere in time. -/
theorem hasDerivAt_physVelocityProp (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (t : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    HasDerivAt (fun s ↦ physVelocityProp qm ω E s z)
      (physVelocityAutoField qm ω E (physVelocityProp qm ω E t z)) t := by
  let u := qm • E z.1
  let W : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦ z.2 + ∫ r in (0 : ℝ)..s, cyclotronRotEquiv ω r u
  have hW : HasDerivAt W (cyclotronRotEquiv ω t u) t := by
    simpa [W] using
      (((continuous_cyclotronRot_orbit ω u).integral_hasStrictDerivAt 0 t).hasDerivAt).const_add z.2
  have hrot := hasDerivAt_cyclotronRotEquiv_comp (-ω) t hW
  have hV_eq : (fun s ↦ (physVelocityProp qm ω E s z).2) =
      fun s ↦ cyclotronRotEquiv (-ω) s (W s) := by
    funext s
    rw [physVelocityProp_snd_eq_symm_add_integral, cyclotronRotEquiv_symm,
      cyclotronRotEquiv_neg_freq]
  have hV : HasDerivAt (fun s ↦ (physVelocityProp qm ω E s z).2)
      (qm • E z.1 + euclidCross (physVelocityProp qm ω E t z).2 (zAxisVec ω)) t := by
    rw [hV_eq]; refine hrot.congr_deriv ?_
    rw [← euclidCross_cyclotronRotEquiv_zAxisVec, zAxisVec_neg, ← neg_one_smul ℝ (zAxisVec ω),
      euclidCross_smul_right, neg_one_smul, neg_neg, cyclotronRotEquiv_neg_freq,
      ← cyclotronRotEquiv_symm, LinearIsometryEquiv.symm_apply_apply,
      ← physVelocityProp_snd_eq_symm_add_integral, add_comm]
  exact (hasDerivAt_const t z.1).prodMk hV
private lemma integral_cyclotronRotEquiv_eq_euclidVec3 (ω t : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    ∫ s in (0 : ℝ)..t, cyclotronRotEquiv ω s u = euclidVec3
      ((∫ s in (0 : ℝ)..t, Real.cos (ω * s)) * u 0 - (∫ s in (0 : ℝ)..t, Real.sin (ω * s)) * u 1)
      ((∫ s in (0 : ℝ)..t, Real.sin (ω * s)) * u 0 + (∫ s in (0 : ℝ)..t, Real.cos (ω * s)) * u 1)
      (t * u 2) := by
  have hcont := continuous_cyclotronRot_orbit ω u
  have hcos : Continuous (fun s : ℝ ↦ Real.cos (ω * s)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hsin : Continuous (fun s : ℝ ↦ Real.sin (ω * s)) :=
    Real.continuous_sin.comp (continuous_const.mul continuous_id)
  have hc (i : Fin 3) : (∫ s in (0 : ℝ)..t, cyclotronRotEquiv ω s u) i =
      ∫ s in (0 : ℝ)..t, cyclotronRotEquiv ω s u i := by
    change physEuclidCoord i (∫ s in (0 : ℝ)..t, cyclotronRotEquiv ω s u) =
      ∫ s in (0 : ℝ)..t, physEuclidCoord i (cyclotronRotEquiv ω s u)
    exact ((physEuclidCoord i).intervalIntegral_comp_comm
      (a := 0) (b := t) (μ := volume) (hcont.intervalIntegrable 0 t)).symm
  rw [← euclidVec3_eta (∫ s in (0 : ℝ)..t, cyclotronRotEquiv ω s u), hc 0, hc 1, hc 2]
  congr 1
  · simp only [cyclotronRotEquiv_apply_zero]
    rw [intervalIntegral.integral_sub (f := fun s ↦ Real.cos (ω * s) * u 0)
        (g := fun s ↦ Real.sin (ω * s) * u 1)
        ((hcos.mul continuous_const).intervalIntegrable 0 t)
        ((hsin.mul continuous_const).intervalIntegrable 0 t),
      intervalIntegral.integral_mul_const (u 0) (fun s ↦ Real.cos (ω * s)),
      intervalIntegral.integral_mul_const (u 1) (fun s ↦ Real.sin (ω * s))]
  · simp only [cyclotronRotEquiv_apply_one]
    rw [intervalIntegral.integral_add (f := fun s ↦ Real.sin (ω * s) * u 0)
        (g := fun s ↦ Real.cos (ω * s) * u 1)
        ((hsin.mul continuous_const).intervalIntegrable 0 t)
        ((hcos.mul continuous_const).intervalIntegrable 0 t),
      intervalIntegral.integral_mul_const (u 0) (fun s ↦ Real.sin (ω * s)),
      intervalIntegral.integral_mul_const (u 1) (fun s ↦ Real.cos (ω * s))]
  · simp only [cyclotronRotEquiv_apply_two, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
/-- Exact 3-D velocity substep `Flow ℝ` for any continuous electric field `E` (requiring no
Lipschitz assumption on `E`). -/
noncomputable def physVelocityFlow (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (hE : Continuous E) : Flow ℝ (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) where
  toFun := physVelocityProp qm ω E
  cont' := by
    let P := ℝ × (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
    have hcos_prim : Continuous (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, Real.cos (ω * s)) :=
      continuous_iff_continuousAt.mpr fun t ↦
        (((Real.continuous_cos.comp (continuous_const.mul continuous_id)).integral_hasStrictDerivAt
          0 t).hasDerivAt).continuousAt
    have hsin_prim : Continuous (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, Real.sin (ω * s)) :=
      continuous_iff_continuousAt.mpr fun t ↦
        (((Real.continuous_sin.comp (continuous_const.mul continuous_id)).integral_hasStrictDerivAt
          0 t).hasDerivAt).continuousAt
    have hu (i : Fin 3) : Continuous (fun p : P ↦ (qm • E p.2.1) i) :=
      (physEuclidCoord i).continuous.comp
        ((hE.comp (continuous_fst.comp continuous_snd)).const_smul qm)
    have hFc : Continuous (fun p : P ↦ ∫ s in (0 : ℝ)..p.1, Real.cos (ω * s)) :=
      hcos_prim.comp continuous_fst
    have hFs : Continuous (fun p : P ↦ ∫ s in (0 : ℝ)..p.1, Real.sin (ω * s)) :=
      hsin_prim.comp continuous_fst
    have hint : Continuous (fun p : P ↦
        ∫ s in (0 : ℝ)..p.1, cyclotronRotEquiv ω s (qm • E p.2.1)) := by
      have hi_eq : (fun p : P ↦ ∫ s in (0 : ℝ)..p.1, cyclotronRotEquiv ω s (qm • E p.2.1)) =
          fun p ↦ euclidVec3
            ((∫ s in (0 : ℝ)..p.1, Real.cos (ω * s)) * (qm • E p.2.1) 0 -
              (∫ s in (0 : ℝ)..p.1, Real.sin (ω * s)) * (qm • E p.2.1) 1)
            ((∫ s in (0 : ℝ)..p.1, Real.sin (ω * s)) * (qm • E p.2.1) 0 +
              (∫ s in (0 : ℝ)..p.1, Real.cos (ω * s)) * (qm • E p.2.1) 1)
            (p.1 * (qm • E p.2.1) 2) := by
        funext p; exact integral_cyclotronRotEquiv_eq_euclidVec3 ω p.1 (qm • E p.2.1)
      rw [hi_eq]
      exact continuous_euclidVec3_comp
        ((hFc.mul (hu 0)).sub (hFs.mul (hu 1)))
        ((hFs.mul (hu 0)).add (hFc.mul (hu 1)))
        (continuous_fst.mul (hu 2))
    have hsnd : Continuous (fun p : P ↦ (physVelocityProp qm ω E p.1 p.2).2) := by
      have heq : (fun p : P ↦ (physVelocityProp qm ω E p.1 p.2).2) =
          fun p : P ↦ cyclotronRotEquiv (-ω) p.1
            (p.2.2 + ∫ s in (0 : ℝ)..p.1, cyclotronRotEquiv ω s (qm • E p.2.1)) := by
        funext p
        rw [physVelocityProp_snd_eq_symm_add_integral, cyclotronRotEquiv_symm,
          cyclotronRotEquiv_neg_freq]
      rw [heq]
      exact Continuous.comp
        (g := fun sv : ℝ × EuclideanSpace ℝ (Fin 3) ↦ cyclotronRotEquiv (-ω) sv.1 sv.2)
        (f := fun p : P ↦ (p.1, p.2.2 + ∫ s in (0 : ℝ)..p.1, cyclotronRotEquiv ω s (qm • E p.2.1)))
        (continuous_cyclotronRot_uncurry (-ω))
        (continuous_fst.prodMk ((continuous_snd.comp continuous_snd).add hint))
    exact (continuous_fst.comp continuous_snd).prodMk hsnd
  map_add' := physVelocityProp_add qm ω E
  map_zero' := physVelocityProp_zero qm ω E
theorem physVelocityFlow_def (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (hE : Continuous E) (t : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    physVelocityFlow qm ω E hE t z = physVelocityProp qm ω E t z := rfl
@[simp, grind =] theorem physVelocityFlow_apply (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (hE : Continuous E) (t : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    physVelocityFlow qm ω E hE t z = physVelocityProp qm ω E t z := rfl
/-- When `E` is `KE`-Lipschitz, `physVelocityFlow` equals `TauCeti.flowOfLipschitz` of
`physVelocityAutoField`. -/
theorem physVelocityFlow_eq_flowOfLipschitz (qm ω : ℝ)
    {E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {KE : ℝ≥0}
    (hE : LipschitzWith KE E) :
    physVelocityFlow qm ω E hE.continuous =
      TauCeti.flowOfLipschitz (physVelocityAutoField qm ω E)
        (lipschitzWith_physVelocityAutoField qm ω hE) := by
  ext t z : 2
  · have h := TauCeti.eq_flowOfLipschitz (lipschitzWith_physVelocityAutoField qm ω hE)
      (fun s ↦ hasDerivAt_physVelocityProp qm ω E s z) t
    simp only [physVelocityProp_zero] at h; exact congrArg Prod.fst h
  · have h := TauCeti.eq_flowOfLipschitz (lipschitzWith_physVelocityAutoField qm ω hE)
      (fun s ↦ hasDerivAt_physVelocityProp qm ω E s z) t
    simp only [physVelocityProp_zero] at h; exact congrArg Prod.snd h
/-- Pointwise agreement of `physVelocityProp` with `TauCeti.flowOfLipschitz` for Lipschitz `E`. -/
theorem physVelocityProp_eq_flowOfLipschitz (qm ω : ℝ)
    {E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {KE : ℝ≥0}
    (hE : LipschitzWith KE E) (t : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    physVelocityProp qm ω E t z =
      TauCeti.flowOfLipschitz (physVelocityAutoField qm ω E)
        (lipschitzWith_physVelocityAutoField qm ω hE) t z :=
  congrFun (congrArg (fun φ : Flow ℝ _ ↦ φ t) (physVelocityFlow_eq_flowOfLipschitz qm ω hE)) z
/-- Local $O(|h|^3)$ accuracy of the 3-D physical-frame Strang pullback propagator
`strangPullback (physVelocityFlow qm ω E hE.continuous) physSpatialFlow` against the exact Vlasov
characteristic pullback `flowPullback (physVlasovFlow qm ω E hE)` for `C^∞` `KE`-Lipschitz `E` and
`C^∞` observable `g`. -/
theorem phys3DStrangPullback_local_error_le (qm ω : ℝ)
    {E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {KE : ℝ≥0}
    (hE : LipschitzWith KE E) (hEs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) E)
    {g : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ}
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g)
    (y₀ : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) {H : ℝ} (hH : 0 ≤ H) :
    ∃ C ≥ 0, ∀ h : ℝ, |h| ≤ H →
      |strangPullback (physVelocityFlow qm ω E hE.continuous) physSpatialFlow h g y₀ -
        flowPullback (physVlasovFlow qm ω E hE) h g y₀| ≤ C * |h| ^ 3 := by
  have hA₁ := lipschitzWith_physVelocityAutoField qm ω hE
  have hA₁s := contDiff_physVelocityAutoField qm ω hEs
  have hA₂ := lipschitzWith_physSpatialAutoField
  have hA₂s : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) physSpatialAutoField :=
    contDiff_physSpatialAutoField
  have hsum := physVelocityAutoField_add_physSpatialAutoField qm ω E
  have hA₁₂ : LipschitzWith (physVlasovLipConst qm ω KE)
      (physVelocityAutoField qm ω E + physSpatialAutoField) := by
    rw [hsum]; exact lipschitzWith_physVlasovAutoField qm ω hE
  obtain ⟨C, hC0, hC⟩ := strangSplitting_local_error_le hA₁ hA₁s hA₂ hA₂s hA₁₂ hg y₀ hH
  have hflow_vel : (fun t z ↦ TauCeti.flowOfLipschitz (physVelocityAutoField qm ω E) hA₁ t z) =
      ⇑(physVelocityFlow qm ω E hE.continuous) := by
    funext t z; exact (physVelocityProp_eq_flowOfLipschitz qm ω hE t z).symm
  have hflow_sp : (fun t z ↦ TauCeti.flowOfLipschitz physSpatialAutoField hA₂ t z) =
      ⇑physSpatialFlow := by
    funext t z
    exact congrFun (congrArg (fun φ : Flow ℝ _ ↦ φ t) physSpatialFlow_eq_flowOfLipschitz.symm) z
  have hflow_tot : (fun t z ↦ TauCeti.flowOfLipschitz
        (physVelocityAutoField qm ω E + physSpatialAutoField) hA₁₂ t z) =
      ⇑(physVlasovFlow qm ω E hE) := by
    funext t z; rw [physVlasovFlow_def]
    have hcongr : TauCeti.flowOfLipschitz
          (physVelocityAutoField qm ω E + physSpatialAutoField) hA₁₂ =
        TauCeti.flowOfLipschitz (physVlasovAutoField qm ω E)
          (lipschitzWith_physVlasovAutoField qm ω hE) := by
      clear hC hC0 C; revert hA₁₂; rw [hsum]; intro hA₁₂'
      exact TauCeti.flowOfLipschitz_congr hA₁₂' (lipschitzWith_physVlasovAutoField qm ω hE)
    exact congrFun (congrArg (fun φ : Flow ℝ _ ↦ φ t) hcongr) z
  refine ⟨C, hC0, fun h hh ↦ ?_⟩
  simpa only [hflow_vel, hflow_sp, hflow_tot] using hC h hh
/-- Backward-tracing semi-Lagrangian (`-h`) local $O(|h|^3)$ accuracy of the 3-D physical-frame
Strang splitting propagator advancing `f₀` over a time step `h`. -/
theorem phys3DStrangPullback_backtracing_local_error_le (qm ω : ℝ)
    {E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {KE : ℝ≥0}
    (hE : LipschitzWith KE E) (hEs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) E)
    {g : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ}
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g)
    (y₀ : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) {H : ℝ} (hH : 0 ≤ H) :
    ∃ C ≥ 0, ∀ h : ℝ, |h| ≤ H →
      |strangPullback (physVelocityFlow qm ω E hE.continuous) physSpatialFlow (-h) g y₀ -
        flowPullback (physVlasovFlow qm ω E hE) (-h) g y₀| ≤ C * |h| ^ 3 := by
  obtain ⟨C, hC0, hC⟩ := phys3DStrangPullback_local_error_le qm ω hE hEs hg y₀ hH
  refine ⟨C, hC0, fun h hh ↦ ?_⟩
  simpa only [abs_neg] using hC (-h) (by rwa [abs_neg])

/-! ### 2. Exact Particle-Density and Electric-Field Invariance During Velocity Advection -/
/-- Phase-space distribution evolved under the exact 3-D velocity advection substep for time `t`,
tracing velocities backward by `-t` at fixed spatial position `x`. -/
noncomputable def physVelocityAdvectDist (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (f₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (x v : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℝ :=
  f₀ x (physVelocityProp qm ω E (-t) (x, v)).2
theorem physVelocityAdvectDist_def (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (f₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (x v : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    physVelocityAdvectDist qm ω E f₀ x v t = f₀ x (physVelocityProp qm ω E (-t) (x, v)).2 := rfl
@[simp, grind =] theorem physVelocityAdvectDist_zero_time (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (f₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (x v : EuclideanSpace ℝ (Fin 3)) :
    physVelocityAdvectDist qm ω E f₀ x v 0 = f₀ x v := by simp [physVelocityAdvectDist_def]
private noncomputable def physVelocityPropVelEquiv (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (τ : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) ≃ᵐ EuclideanSpace ℝ (Fin 3) :=
  (MeasurableEquiv.addRight (∫ s in (0 : ℝ)..τ, cyclotronRotEquiv ω s (qm • E x))).trans
    ((cyclotronRotEquiv ω τ).symm).toMeasurableEquiv
private lemma physVelocityPropVelEquiv_apply (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (τ : ℝ)
    (x v : EuclideanSpace ℝ (Fin 3)) :
    physVelocityPropVelEquiv qm ω E τ x v = (physVelocityProp qm ω E τ (x, v)).2 := by
  rw [physVelocityProp_snd_eq_symm_add_integral]; rfl
/-- At every fixed `x` and `τ`, `v ↦ (physVelocityProp qm ω E τ (x, v)).2` preserves `volume`. -/
theorem measurePreserving_physVelocityProp_snd (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (τ : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    MeasurePreserving (fun v ↦ (physVelocityProp qm ω E τ (x, v)).2) volume volume := by
  have heq : (fun v ↦ (physVelocityProp qm ω E τ (x, v)).2) =
      ⇑(physVelocityPropVelEquiv qm ω E τ x) := by
    funext v; exact (physVelocityPropVelEquiv_apply qm ω E τ x v).symm
  rw [heq]; exact (((cyclotronRotEquiv ω τ).symm).measurePreserving).comp
    (measurePreserving_add_right volume _)
/-- Velocity integrability of `physVelocityAdvectDist` is preserved identically for all `x, t`. -/
theorem integrable_physVelocityAdvectDist_iff (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (f₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    Integrable (fun v ↦ physVelocityAdvectDist qm ω E f₀ x v t) ↔ Integrable (f₀ x) := by
  have heq : (fun v ↦ physVelocityAdvectDist qm ω E f₀ x v t) =
      (f₀ x) ∘ ⇑(physVelocityPropVelEquiv qm ω E (-t) x) := by
    funext v; simp [physVelocityAdvectDist_def, physVelocityPropVelEquiv_apply]
  rw [heq]
  have hmp : MeasurePreserving (physVelocityPropVelEquiv qm ω E (-t) x) volume volume :=
    (measurePreserving_physVelocityProp_snd qm ω E (-t) x).congr
      (physVelocityPropVelEquiv qm ω E (-t) x).measurable
      (Filter.Eventually.of_forall fun v ↦ (physVelocityPropVelEquiv_apply qm ω E (-t) x v).symm)
  exact hmp.integrable_comp_emb (physVelocityPropVelEquiv qm ω E (-t) x).measurableEmbedding
/-- Exact time-invariance of `particleDensity` during 3-D velocity advection:
`∫ v, physVelocityAdvectDist qm ω E f₀ x v t = ∫ v, f₀ x v` for every `x` and `t`. -/
@[simp] theorem particleDensity_physVelocityAdvectDist (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (f₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    particleDensity (physVelocityAdvectDist qm ω E f₀) x t = ∫ v, f₀ x v := by
  rw [particleDensity_def]
  have heq : (fun v ↦ physVelocityAdvectDist qm ω E f₀ x v t) =
      fun v ↦ f₀ x (physVelocityPropVelEquiv qm ω E (-t) x v) := by
    funext v; simp [physVelocityAdvectDist_def, physVelocityPropVelEquiv_apply]
  rw [heq]
  have hmp : MeasurePreserving (physVelocityPropVelEquiv qm ω E (-t) x) volume volume :=
    (measurePreserving_physVelocityProp_snd qm ω E (-t) x).congr
      (physVelocityPropVelEquiv qm ω E (-t) x).measurable
      (Filter.Eventually.of_forall fun v ↦ (physVelocityPropVelEquiv_apply qm ω E (-t) x v).symm)
  exact hmp.integral_comp' (f₀ x)
/-- The quasineutral electric field `E = -∇_x n` is invariant under velocity-only advection
`physVelocityAdvectDist`. -/
@[simp] theorem quasiNeutralElectricField_physVelocityAdvectDist (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (f₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    quasiNeutralElectricField (particleDensity (physVelocityAdvectDist qm ω E f₀)) x t =
      -gradient (fun y ↦ ∫ v, f₀ y v) x := by simp [quasiNeutralElectricField_def]

end Papers.arxiv_2406_09941
