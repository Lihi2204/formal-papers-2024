module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kieran Ricardo, David Lee, Kenneth Duru,
   "Thermodynamic consistency and structure-preservation in summation by parts methods for the
   moist compressible Euler equations", arXiv:2411.07562 (v1), https://arxiv.org/abs/2411.07562v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_07562.DiscreteDG

/-!
# Semi-Discrete Conservation and Numerical Stability for Moist DG-SEM

Formalization of Section 5 of Ricardo, Lee, and Duru (`arXiv:2411.07562v1`), establishing the
semi-discrete conservation and nonlinear stability properties of the curvilinear Gauss–Lobatto–
Legendre (GLL) discontinuous Galerkin spectral element method (DG-SEM) discretization of the 2D
moist compressible Euler equations under standard Lean axioms:

1. **Invariant time-derivative rates** (Section 5.1–5.3, Eqs. 59–72): `cellMassRate`,
   `globalMassRate`, `cellEntropyRate`, `globalEntropyRate`, `cellWaterRate`, `globalWaterRate`,
   `cellEnergyRate`, `globalEnergyRate`, `cellTracerVarianceRate`, `globalTracerVarianceRate`,
   `cellEntropyVarianceRate`, `globalEntropyVarianceRate`, `cellWaterVarianceRate`, and
   `globalWaterVarianceRate`.
2. **Conservation of mass, entropy, and water** (Section 5.1, Theorem 5.1, Eqs. 59–63):
   element boundary identities (`cellMassRate_eq_boundary`, `cellEntropyRate_eq_boundary`,
   `cellWaterRate_eq_boundary`) and global conservation (`globalMassRate_eq_zero`,
   `globalEntropyRate_eq_zero`, `globalWaterRate_eq_zero`).
3. **Energy stability and conservation** (Section 5.2, Theorem 5.2, Eqs. 64–68): element boundary
   energy identity (`cellEnergyRate_eq_boundary`), exact global dissipation (`globalEnergyRate_eq`),
   non-positivity for $\alpha, \gamma \ge 0$ (`globalEnergyRate_nonpos`), and conservation for
   $\alpha = \gamma = 0$ (`globalEnergyRate_eq_zero`).
4. **Tracer variance stability and conservation** (Section 5.3, Theorem 5.3, Eqs. 69–72): general
   conservative tracer variance identities and stability (`cellTracerVarianceRate_eq_boundary`,
   `globalTracerVarianceRate_eq`, `globalTracerVarianceRate_nonpos`,
   `globalTracerVarianceRate_eq_zero`), specialized to specific entropy (`*EntropyVariance*`) and
   total water mass fraction (`*WaterVariance*`).
5. **Non-vacuity and strict dissipation witness**: concrete 2-element, degree-1 rectangular
   conforming mesh (`twoElemRectMesh1`) and jump state (`twoElemJumpState`) satisfying
   `IsSemiDiscreteDGSolution`, conserving all six global invariants for
   $\alpha = \beta = \gamma = 0$, and strictly dissipating energy, entropy variance, and water
   variance for $\alpha, \beta, \gamma > 0$.

## Main declarations

- Rates: `Papers.arxiv_2411_07562.cellMassRate`, `Papers.arxiv_2411_07562.globalMassRate`,
  `Papers.arxiv_2411_07562.cellEntropyRate`, `Papers.arxiv_2411_07562.globalEntropyRate`,
  `Papers.arxiv_2411_07562.cellWaterRate`, `Papers.arxiv_2411_07562.globalWaterRate`,
  `Papers.arxiv_2411_07562.cellEnergyRate`, `Papers.arxiv_2411_07562.globalEnergyRate`,
  `Papers.arxiv_2411_07562.cellTracerVarianceRate`,
  `Papers.arxiv_2411_07562.globalTracerVarianceRate`,
  `Papers.arxiv_2411_07562.cellEntropyVarianceRate`,
  `Papers.arxiv_2411_07562.globalEntropyVarianceRate`,
  `Papers.arxiv_2411_07562.cellWaterVarianceRate`,
  `Papers.arxiv_2411_07562.globalWaterVarianceRate`.
- Theorems 5.1–5.3: `Papers.arxiv_2411_07562.globalMassRate_eq_zero`,
  `Papers.arxiv_2411_07562.globalEntropyRate_eq_zero`,
  `Papers.arxiv_2411_07562.globalWaterRate_eq_zero`,
  `Papers.arxiv_2411_07562.globalEnergyRate_eq`,
  `Papers.arxiv_2411_07562.globalEnergyRate_nonpos`,
  `Papers.arxiv_2411_07562.globalEnergyRate_eq_zero`,
  `Papers.arxiv_2411_07562.globalTracerVarianceRate_eq`,
  `Papers.arxiv_2411_07562.globalTracerVarianceRate_nonpos`,
  `Papers.arxiv_2411_07562.globalTracerVarianceRate_eq_zero`,
  `Papers.arxiv_2411_07562.globalEntropyVarianceRate_eq`,
  `Papers.arxiv_2411_07562.globalEntropyVarianceRate_nonpos`,
  `Papers.arxiv_2411_07562.globalEntropyVarianceRate_eq_zero`,
  `Papers.arxiv_2411_07562.globalWaterVarianceRate_eq`,
  `Papers.arxiv_2411_07562.globalWaterVarianceRate_nonpos`,
  `Papers.arxiv_2411_07562.globalWaterVarianceRate_eq_zero`.
- Concrete witness: `Papers.arxiv_2411_07562.twoElemRectMesh1`,
  `Papers.arxiv_2411_07562.twoElemJumpState`,
  `Papers.arxiv_2411_07562.twoElemJumpState_isSolution`,
  `Papers.arxiv_2411_07562.twoElemJumpState_conservation`,
  `Papers.arxiv_2411_07562.twoElemJumpState_strict_dissipation`.

## Source correspondence

- `main.tex` Section 5 (lines 575–718):
  - Section 5.1 (Theorem 5.1, Eqs. 59–63): mass, entropy, and water rates and conservation.
  - Section 5.2 (Theorem 5.2, Eqs. 64–68): energy rate, boundary flux, dissipation, conservation.
  - Section 5.3 (Theorem 5.3, Eqs. 69–72): tracer, entropy, and water variance rates and stability.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_07562

open scoped Matrix
open NumericalAnalysis.SummationByParts NumericalAnalysis.DiscontinuousGalerkin

private theorem wallFluxF_def : wallFluxF = 0 := rfl
private theorem wallFluxG_def (γ G F n₁) : wallFluxG γ G F n₁ = G + γ * (F ⬝ᵥ n₁) := rfl
private theorem wallFluxV_def (v) : wallFluxV v = v := rfl
private theorem wallFluxT_def (T) : wallFluxT T = T := rfl
private theorem wallFluxMuw_def (μw) : wallFluxMuw μw = μw := rfl
private theorem numFluxG_def (α G₁ G₂ F₁ F₂ n₁) :
    numFluxG α G₁ G₂ F₁ F₂ n₁ = faceAvg G₁ G₂ + α * (faceJump F₁ F₂ ⬝ᵥ n₁) := rfl
private theorem numFluxF_def (F₁ F₂) : numFluxF F₁ F₂ = faceAvg F₁ F₂ := rfl
private theorem numFluxV_def (v₁ v₂) : numFluxV v₁ v₂ = faceAvg v₁ v₂ := rfl
private theorem numFluxT_def (T₁ T₂) : numFluxT T₁ T₂ = faceAvg T₁ T₂ := rfl
private theorem numFluxMuw_def (μw₁ μw₂) : numFluxMuw μw₁ μw₂ = faceAvg μw₁ μw₂ := rfl
private theorem numFluxQw_def (β qw₁ qw₂ F₁ F₂ n₁) : numFluxQw β qw₁ qw₂ F₁ F₂ n₁ =
    faceAvg qw₁ qw₂ + β * faceJump qw₁ qw₂ * Real.sign (numFluxF F₁ F₂ ⬝ᵥ n₁) := rfl
private theorem numFluxEta_def (β η₁ η₂ F₁ F₂ n₁) : numFluxEta β η₁ η₂ F₁ F₂ n₁ =
    faceAvg η₁ η₂ + β * faceJump η₁ η₂ * Real.sign (numFluxF F₁ F₂ ⬝ᵥ n₁) := rfl
private theorem facetFluxF_def {M P} (mesh : ConformingMesh2D M P) s f : facetFluxF mesh s f =
    if mesh.isWall f then wallFluxF else
      numFluxF (s.F f.elem f.nodeIdx) (s.F (mesh.partner f).elem (mesh.partner f).nodeIdx) := rfl
private theorem facetFluxG_def {M P} (mesh : ConformingMesh2D M P) α γ s f :
    facetFluxG mesh α γ s f = if mesh.isWall f then
      wallFluxG γ (s.G f.elem f.nodeIdx) (s.F f.elem f.nodeIdx) (mesh.facetNormal f)
    else numFluxG α (s.G f.elem f.nodeIdx) (s.G (mesh.partner f).elem (mesh.partner f).nodeIdx)
      (s.F f.elem f.nodeIdx) (s.F (mesh.partner f).elem (mesh.partner f).nodeIdx)
      (mesh.facetNormal f) := rfl
private theorem facetFluxV_def {M P} (mesh : ConformingMesh2D M P) s f : facetFluxV mesh s f =
    if mesh.isWall f then wallFluxV (s.v f.elem f.nodeIdx) else
      numFluxV (s.v f.elem f.nodeIdx) (s.v (mesh.partner f).elem (mesh.partner f).nodeIdx) := rfl
private theorem facetFluxT_def {M P} (mesh : ConformingMesh2D M P) s f : facetFluxT mesh s f =
    if mesh.isWall f then wallFluxT (s.T f.elem f.nodeIdx) else
      numFluxT (s.T f.elem f.nodeIdx) (s.T (mesh.partner f).elem (mesh.partner f).nodeIdx) := rfl
private theorem facetFluxMuw_def {M P} (mesh : ConformingMesh2D M P) s f : facetFluxMuw mesh s f =
    if mesh.isWall f then wallFluxMuw (s.μw f.elem f.nodeIdx) else
      numFluxMuw (s.μw f.elem f.nodeIdx)
        (s.μw (mesh.partner f).elem (mesh.partner f).nodeIdx) := rfl
private theorem facetFluxQw_def {M P} (mesh : ConformingMesh2D M P) β s f :
    facetFluxQw mesh β s f = if mesh.isWall f then s.qw f.elem f.nodeIdx else
      numFluxQw β (s.qw f.elem f.nodeIdx) (s.qw (mesh.partner f).elem (mesh.partner f).nodeIdx)
        (s.F f.elem f.nodeIdx) (s.F (mesh.partner f).elem (mesh.partner f).nodeIdx)
        (mesh.facetNormal f) := rfl
private theorem facetFluxEta_def {M P} (mesh : ConformingMesh2D M P) β s f :
    facetFluxEta mesh β s f = if mesh.isWall f then s.η f.elem f.nodeIdx else
      numFluxEta β (s.η f.elem f.nodeIdx) (s.η (mesh.partner f).elem (mesh.partner f).nodeIdx)
        (s.F f.elem f.nodeIdx) (s.F (mesh.partner f).elem (mesh.partner f).nodeIdx)
        (mesh.facetNormal f) := rfl
private theorem sideScale_def {P} (el : CurvilinearElement2D P) s k : el.sideScale s k =
    match s with
    | .left => el.edgeScaleLeft k | .right => el.edgeScaleRight k
    | .bottom => el.edgeScaleBottom k | .top => el.edgeScaleTop k := by cases s <;> rfl
private theorem sideNormal_def {P} (el : CurvilinearElement2D P) s k : el.sideNormal s k =
    match s with
    | .left => el.normalLeft k | .right => el.normalRight k
    | .bottom => el.normalBottom k | .top => el.normalTop k := by cases s <;> rfl
private theorem facetWeight_def {M P} (mesh : ConformingMesh2D M P) f : mesh.facetWeight f =
    gllRefWeights P f.node * (mesh.elements f.elem).sideScale f.side f.node := rfl
private theorem facetNormal_def {M P} (mesh : ConformingMesh2D M P) f :
    mesh.facetNormal f = (mesh.elements f.elem).sideNormal f.side f.node := rfl
private theorem equivProd_symm_apply {M P} p :
    (ElementFacet.equivProd M P).symm p = ⟨p.1, p.2.1, p.2.2⟩ := rfl
private theorem nodeIdx_def {M P} (f : ElementFacet M P) : f.nodeIdx =
    match f.side with
    | .left => (0, f.node) | .right => (Fin.last P, f.node)
    | .bottom => (f.node, 0) | .top => (f.node, Fin.last P) := by
  rcases f with ⟨e, s, k⟩; cases s <;> rfl

/-! ### 1. Semi-Discrete Invariant Time-Derivative Rates (Section 5.1–5.3) -/

section InvariantRates

/-- Element mass rate $\mathcal{M}^m_t = \langle 1, \rho_t \rangle_{\Omega^m}$ (Eq. 59). -/
noncomputable def cellMassRate {M P : ℕ} (mesh : ConformingMesh2D M P)
    (s : SemiDiscreteMoistDGState M P) (m : Fin M) : ℝ :=
  elemInner (mesh.elements m) (fun _ ↦ 1) (s.ρt m)
theorem cellMassRate_def {M P : ℕ} (mesh : ConformingMesh2D M P)
    (s : SemiDiscreteMoistDGState M P) (m : Fin M) :
    cellMassRate mesh s m = elemInner (mesh.elements m) (fun _ ↦ 1) (s.ρt m) := rfl

/-- Global mass rate $\mathcal{M}_t = \sum_m \mathcal{M}^m_t$ (Eq. 60). -/
noncomputable def globalMassRate {M P : ℕ} (mesh : ConformingMesh2D M P)
    (s : SemiDiscreteMoistDGState M P) : ℝ := ∑ m : Fin M, cellMassRate mesh s m
theorem globalMassRate_def {M P : ℕ} (mesh : ConformingMesh2D M P)
    (s : SemiDiscreteMoistDGState M P) :
    globalMassRate mesh s = ∑ m : Fin M, cellMassRate mesh s m := rfl

/-- Element entropy rate $\mathcal{S}^m_t = \langle 1, (\rho\eta)_t \rangle_{\Omega^m}$
(Eq. 61). -/
noncomputable def cellEntropyRate {M P : ℕ} (mesh : ConformingMesh2D M P)
    (s : SemiDiscreteMoistDGState M P) (m : Fin M) : ℝ :=
  elemInner (mesh.elements m) (fun _ ↦ 1) (s.ρηt m)
theorem cellEntropyRate_def {M P : ℕ} (mesh : ConformingMesh2D M P)
    (s : SemiDiscreteMoistDGState M P) (m : Fin M) :
    cellEntropyRate mesh s m = elemInner (mesh.elements m) (fun _ ↦ 1) (s.ρηt m) := rfl

/-- Global entropy rate $\mathcal{S}_t = \sum_m \mathcal{S}^m_t$ (Eq. 63). -/
noncomputable def globalEntropyRate {M P : ℕ} (mesh : ConformingMesh2D M P)
    (s : SemiDiscreteMoistDGState M P) : ℝ := ∑ m : Fin M, cellEntropyRate mesh s m
theorem globalEntropyRate_def {M P : ℕ} (mesh : ConformingMesh2D M P)
    (s : SemiDiscreteMoistDGState M P) :
    globalEntropyRate mesh s = ∑ m : Fin M, cellEntropyRate mesh s m := rfl

/-- Element water rate $\mathcal{W}^m_t = \langle 1, (\rho q_w)_t \rangle_{\Omega^m}$ (Sec. 5.1). -/
noncomputable def cellWaterRate {M P : ℕ} (mesh : ConformingMesh2D M P)
    (s : SemiDiscreteMoistDGState M P) (m : Fin M) : ℝ :=
  elemInner (mesh.elements m) (fun _ ↦ 1) (s.ρqwt m)
theorem cellWaterRate_def {M P : ℕ} (mesh : ConformingMesh2D M P)
    (s : SemiDiscreteMoistDGState M P) (m : Fin M) :
    cellWaterRate mesh s m = elemInner (mesh.elements m) (fun _ ↦ 1) (s.ρqwt m) := rfl

/-- Global water mass rate $\mathcal{W}_t = \sum_m \mathcal{W}^m_t$ (Section 5.1). -/
noncomputable def globalWaterRate {M P : ℕ} (mesh : ConformingMesh2D M P)
    (s : SemiDiscreteMoistDGState M P) : ℝ := ∑ m : Fin M, cellWaterRate mesh s m
theorem globalWaterRate_def {M P : ℕ} (mesh : ConformingMesh2D M P)
    (s : SemiDiscreteMoistDGState M P) :
    globalWaterRate mesh s = ∑ m : Fin M, cellWaterRate mesh s m := rfl

/-- Element total energy rate $\mathcal{E}^m_t = \langle \mathbf{F}, \mathbf{v}_t \rangle_{\Omega^m}
+ \langle G, \rho_t \rangle_{\Omega^m} + \langle T, (\rho\eta)_t \rangle_{\Omega^m} +
\langle \mu_w, (\rho q_w)_t \rangle_{\Omega^m}$ (Eq. 64). -/
noncomputable def cellEnergyRate {M P : ℕ} (mesh : ConformingMesh2D M P)
    (s : SemiDiscreteMoistDGState M P) (m : Fin M) : ℝ :=
  elemVecInner (mesh.elements m) (s.F m) (s.vt m) + elemInner (mesh.elements m) (s.G m) (s.ρt m) +
    elemInner (mesh.elements m) (s.T m) (s.ρηt m) + elemInner (mesh.elements m) (s.μw m) (s.ρqwt m)
theorem cellEnergyRate_def {M P : ℕ} (mesh : ConformingMesh2D M P)
    (s : SemiDiscreteMoistDGState M P) (m : Fin M) :
    cellEnergyRate mesh s m = elemVecInner (mesh.elements m) (s.F m) (s.vt m) +
      elemInner (mesh.elements m) (s.G m) (s.ρt m) +
      elemInner (mesh.elements m) (s.T m) (s.ρηt m) +
      elemInner (mesh.elements m) (s.μw m) (s.ρqwt m) := rfl

/-- Global total energy rate $\mathcal{E}_t = \sum_m \mathcal{E}^m_t$ (Section 5.2). -/
noncomputable def globalEnergyRate {M P : ℕ} (mesh : ConformingMesh2D M P)
    (s : SemiDiscreteMoistDGState M P) : ℝ := ∑ m : Fin M, cellEnergyRate mesh s m
theorem globalEnergyRate_def {M P : ℕ} (mesh : ConformingMesh2D M P)
    (s : SemiDiscreteMoistDGState M P) :
    globalEnergyRate mesh s = ∑ m : Fin M, cellEnergyRate mesh s m := rfl

/-- Element quadratic variance rate $\mathcal{V}^m_t = \langle \gamma, (\rho\gamma)_t
\rangle_{\Omega^m} - \langle \tfrac{1}{2}\gamma^2, \rho_t \rangle_{\Omega^m}$ (Eq. 70). -/
noncomputable def cellTracerVarianceRate {M P : ℕ} (mesh : ConformingMesh2D M P)
    (s : SemiDiscreteMoistDGState M P) (q ρqt : Fin M → ScalarField2D P) (m : Fin M) : ℝ :=
  elemInner (mesh.elements m) (q m) (ρqt m) -
    elemInner (mesh.elements m) (fun ij ↦ (1 / 2 : ℝ) * (q m ij) ^ 2) (s.ρt m)
theorem cellTracerVarianceRate_def {M P : ℕ} (mesh : ConformingMesh2D M P)
    (s : SemiDiscreteMoistDGState M P) (q ρqt : Fin M → ScalarField2D P) (m : Fin M) :
    cellTracerVarianceRate mesh s q ρqt m = elemInner (mesh.elements m) (q m) (ρqt m) -
      elemInner (mesh.elements m) (fun ij ↦ (1 / 2 : ℝ) * (q m ij) ^ 2) (s.ρt m) := rfl

/-- Global quadratic variance rate $\mathcal{V}_t = \sum_m \mathcal{V}^m_t$ (Section 5.3). -/
noncomputable def globalTracerVarianceRate {M P : ℕ} (mesh : ConformingMesh2D M P)
    (s : SemiDiscreteMoistDGState M P) (q ρqt : Fin M → ScalarField2D P) : ℝ :=
  ∑ m : Fin M, cellTracerVarianceRate mesh s q ρqt m
theorem globalTracerVarianceRate_def {M P : ℕ} (mesh : ConformingMesh2D M P)
    (s : SemiDiscreteMoistDGState M P) (q ρqt : Fin M → ScalarField2D P) :
    globalTracerVarianceRate mesh s q ρqt =
      ∑ m : Fin M, cellTracerVarianceRate mesh s q ρqt m := rfl

/-- Element entropy variance rate $\mathcal{Y}^m_t$ (Eq. 70). -/
noncomputable def cellEntropyVarianceRate {M P : ℕ} (mesh : ConformingMesh2D M P)
    (s : SemiDiscreteMoistDGState M P) (m : Fin M) : ℝ :=
  cellTracerVarianceRate mesh s s.η s.ρηt m
theorem cellEntropyVarianceRate_def {M P : ℕ} (mesh : ConformingMesh2D M P)
    (s : SemiDiscreteMoistDGState M P) (m : Fin M) :
    cellEntropyVarianceRate mesh s m = cellTracerVarianceRate mesh s s.η s.ρηt m := rfl

/-- Global entropy variance rate $\mathcal{Y}_t = \sum_m \mathcal{Y}^m_t$ (Section 5.3). -/
noncomputable def globalEntropyVarianceRate {M P : ℕ} (mesh : ConformingMesh2D M P)
    (s : SemiDiscreteMoistDGState M P) : ℝ := globalTracerVarianceRate mesh s s.η s.ρηt
theorem globalEntropyVarianceRate_def {M P : ℕ} (mesh : ConformingMesh2D M P)
    (s : SemiDiscreteMoistDGState M P) :
    globalEntropyVarianceRate mesh s = globalTracerVarianceRate mesh s s.η s.ρηt := rfl

/-- Element water variance rate $\mathcal{Z}^m_t$ (Section 5.3). -/
noncomputable def cellWaterVarianceRate {M P : ℕ} (mesh : ConformingMesh2D M P)
    (s : SemiDiscreteMoistDGState M P) (m : Fin M) : ℝ :=
  cellTracerVarianceRate mesh s s.qw s.ρqwt m
theorem cellWaterVarianceRate_def {M P : ℕ} (mesh : ConformingMesh2D M P)
    (s : SemiDiscreteMoistDGState M P) (m : Fin M) :
    cellWaterVarianceRate mesh s m = cellTracerVarianceRate mesh s s.qw s.ρqwt m := rfl

/-- Global water variance rate $\mathcal{Z}_t = \sum_m \mathcal{Z}^m_t$ (Section 5.3). -/
noncomputable def globalWaterVarianceRate {M P : ℕ} (mesh : ConformingMesh2D M P)
    (s : SemiDiscreteMoistDGState M P) : ℝ := globalTracerVarianceRate mesh s s.qw s.ρqwt
theorem globalWaterVarianceRate_def {M P : ℕ} (mesh : ConformingMesh2D M P)
    (s : SemiDiscreteMoistDGState M P) :
    globalWaterVarianceRate mesh s = globalTracerVarianceRate mesh s s.qw s.ρqwt := rfl

end InvariantRates

/-! ### 2. Element-to-Mesh Boundary Assembly Helpers -/

section AssemblyHelpers

private lemma sum_elemBoundaryFacetSum {M P : ℕ} (mesh : ConformingMesh2D M P)
    (g : ElementFacet M P → ℝ) :
    ∑ m : Fin M, elemBoundaryFacetSum mesh m (fun side node ↦ g ⟨m, side, node⟩) =
      ∑ f : ElementFacet M P, mesh.facetWeight f * g f := by
  rw [← (ElementFacet.equivProd M P).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [elemBoundaryFacetSum_def, Fintype.sum_prod_type]
  rfl

private lemma elemInner_one_discreteDiv {P : ℕ} (hP : 1 ≤ P) (el : CurvilinearElement2D P)
    (w : VectorField2D P) :
    elemInner el (fun _ ↦ 1) (discreteDiv el w) = elemBoundaryInner el w := by
  have hsbp := elem_sbp_property hP el (fun _ ↦ 1) w
  rw [discreteGrad_const_eq_zero, elemVecInner_zero_left, add_zero] at hsbp
  simpa only [one_smul] using hsbp

private lemma elemBoundaryFacetSum_add_eq {M P : ℕ} (mesh : ConformingMesh2D M P) (m : Fin M)
    (A B C : EdgeSide → Fin (P + 1) → ℝ)
    (h : ∀ side node, A side node + B side node = C side node) :
    elemBoundaryFacetSum mesh m A + elemBoundaryFacetSum mesh m B =
      elemBoundaryFacetSum mesh m C := by
  simp only [elemBoundaryFacetSum_def, ← Finset.sum_add_distrib, ← mul_add]
  refine Finset.sum_congr rfl fun side _ ↦ Finset.sum_congr rfl fun node _ ↦ ?_
  rw [h]

private lemma cellTracerRate_eq_boundary_aux {M P : ℕ} {mesh : ConformingMesh2D M P}
    {s : SemiDiscreteMoistDGState M P} (hP : 1 ≤ P) (m : Fin M)
    (q ρqt : ScalarField2D P) (qhat : ElementFacet M P → ℝ)
    (heq : ∀ ϕ : ScalarField2D P,
      let el := mesh.elements m
      elemInner el ϕ ρqt + elemInner el ϕ (fun ij ↦ (1 / 2 : ℝ) *
        (q ij * discreteDiv el (s.F m) ij + (s.F m ij ⬝ᵥ discreteGrad el q ij) +
         discreteDiv el (fun kl ↦ q kl • s.F m kl) ij)) +
        elemBoundaryFacetSum mesh m (fun side node ↦
          let f : ElementFacet M P := ⟨m, side, node⟩
          ϕ f.nodeIdx * ((qhat f • facetFluxF mesh s f - q f.nodeIdx • s.F m f.nodeIdx) ⬝ᵥ
            mesh.facetNormal f)) = 0) :
    elemInner (mesh.elements m) (fun _ ↦ 1) ρqt =
      -elemBoundaryFacetSum mesh m (fun side node ↦
        let f : ElementFacet M P := ⟨m, side, node⟩
        qhat f * (facetFluxF mesh s f ⬝ᵥ mesh.facetNormal f)) := by
  let el := mesh.elements m
  have h1 := heq (fun _ ↦ 1); dsimp only at h1
  have hvol :
      elemInner el (fun _ ↦ 1) (fun ij ↦ (1 / 2 : ℝ) *
        (q ij * discreteDiv el (s.F m) ij + (s.F m ij ⬝ᵥ discreteGrad el q ij) +
         discreteDiv el (fun kl ↦ q kl • s.F m kl) ij)) =
      elemBoundaryInner el (fun ij ↦ q ij • s.F m ij) := by
    have hsplit :
        elemInner el (fun _ ↦ 1) (fun ij ↦ (1 / 2 : ℝ) *
          (q ij * discreteDiv el (s.F m) ij + (s.F m ij ⬝ᵥ discreteGrad el q ij) +
           discreteDiv el (fun kl ↦ q kl • s.F m kl) ij)) =
        (1 / 2 : ℝ) * ((elemInner el q (discreteDiv el (s.F m)) +
          elemVecInner el (discreteGrad el q) (s.F m)) +
          elemInner el (fun _ ↦ 1) (discreteDiv el (fun kl ↦ q kl • s.F m kl))) := by
      simp only [elemInner_def, elemVecInner_def, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [dotProduct_comm (discreteGrad el q (i, j)) (s.F m (i, j))]; ring
    rw [hsplit, elem_sbp_property hP el q (s.F m), elemInner_one_discreteDiv hP el]; ring
  rw [hvol, elemBoundaryInner_eq_facetSum] at h1
  have hbnd := elemBoundaryFacetSum_add_eq mesh m
    (fun side node ↦ (q (ElementFacet.nodeIdx ⟨m, side, node⟩) •
      s.F m (ElementFacet.nodeIdx ⟨m, side, node⟩)) ⬝ᵥ mesh.facetNormal ⟨m, side, node⟩)
    (fun side node ↦ 1 * ((qhat ⟨m, side, node⟩ • facetFluxF mesh s ⟨m, side, node⟩ -
      q (ElementFacet.nodeIdx ⟨m, side, node⟩) •
        s.F m (ElementFacet.nodeIdx ⟨m, side, node⟩)) ⬝ᵥ mesh.facetNormal ⟨m, side, node⟩))
    (fun side node ↦ qhat ⟨m, side, node⟩ *
      (facetFluxF mesh s ⟨m, side, node⟩ ⬝ᵥ mesh.facetNormal ⟨m, side, node⟩))
    fun side node ↦ by
      simp only [one_mul, sub_dotProduct, smul_dotProduct, smul_eq_mul]; ring
  linarith

private lemma global_conservative_flux_sum_eq_zero {M P : ℕ} (mesh : ConformingMesh2D M P)
    (s : SemiDiscreteMoistDGState M P) (qhat : ElementFacet M P → ℝ)
    (hqhat : ∀ {f : ElementFacet M P}, ¬ mesh.isWall f → qhat (mesh.partner f) = qhat f) :
    (∑ m : Fin M, elemBoundaryFacetSum mesh m (fun side node ↦
      let f : ElementFacet M P := ⟨m, side, node⟩
      qhat f * (facetFluxF mesh s f ⬝ᵥ mesh.facetNormal f))) = 0 := by
  let Φ : ElementFacet M P → ℝ := fun f ↦
    mesh.facetWeight f * (qhat f * (facetFluxF mesh s f ⬝ᵥ mesh.facetNormal f))
  have hsum : (∑ m : Fin M, elemBoundaryFacetSum mesh m (fun side node ↦
      let f : ElementFacet M P := ⟨m, side, node⟩
      qhat f * (facetFluxF mesh s f ⬝ᵥ mesh.facetNormal f))) = ∑ f : ElementFacet M P, Φ f :=
    sum_elemBoundaryFacetSum mesh (fun f ↦ qhat f * (facetFluxF mesh s f ⬝ᵥ mesh.facetNormal f))
  rw [hsum, sum_facets_eq_wall_add_interior mesh Φ]
  have hwall : ∑ f ∈ Finset.univ.filter mesh.isWall, Φ f = 0 := by
    refine Finset.sum_eq_zero fun f hf ↦ ?_
    have hwf : mesh.isWall f := (Finset.mem_filter.mp hf).2
    simp [Φ, facetFluxF_def, hwf, wallFluxF_def]
  have hint :
      ∑ f ∈ Finset.univ.filter (fun f ↦ ¬ mesh.isWall f), (Φ f + Φ (mesh.partner f)) = 0 := by
    refine Finset.sum_eq_zero fun f hf ↦ ?_
    have hnf : ¬ mesh.isWall f := (Finset.mem_filter.mp hf).2
    simp only [Φ, mesh.facetWeight_partner hnf, hqhat hnf, facetFluxF_partner mesh s hnf,
      mesh.facetNormal_partner hnf, dotProduct_neg]; ring
  rw [hwall, hint]; ring

end AssemblyHelpers

/-! ### 3. Conservation of Mass, Entropy, and Water (Section 5.1, Theorem 5.1) -/

section ConservationTheorems

/-- **Element mass conservation identity (Eq. 59)**:
$$\mathcal{M}^m_t = -\langle 1, \hat{\mathbf{F}} \cdot \mathbf{n} \rangle_{\partial \Omega^m}.$$ -/
theorem cellMassRate_eq_boundary {M P : ℕ} {mesh : ConformingMesh2D M P} {α β γ : ℝ}
    {s : SemiDiscreteMoistDGState M P} (hP : 1 ≤ P)
    (hsol : IsSemiDiscreteDGSolution mesh α β γ s) (m : Fin M) :
    cellMassRate mesh s m =
      -elemBoundaryFacetSum mesh m (fun side node ↦
        let f : ElementFacet M P := ⟨m, side, node⟩
        facetFluxF mesh s f ⬝ᵥ mesh.facetNormal f) := by
  rw [cellMassRate_def]
  have h1 := eval_dgDensity hsol m (fun _ ↦ 1); dsimp only at h1
  rw [elemInner_one_discreteDiv hP (mesh.elements m), elemBoundaryInner_eq_facetSum] at h1
  have hbnd := elemBoundaryFacetSum_add_eq mesh m
    (fun side node ↦ s.F m (ElementFacet.nodeIdx ⟨m, side, node⟩) ⬝ᵥ
      mesh.facetNormal ⟨m, side, node⟩)
    (fun side node ↦ 1 * ((facetFluxF mesh s ⟨m, side, node⟩ -
      s.F m (ElementFacet.nodeIdx ⟨m, side, node⟩)) ⬝ᵥ mesh.facetNormal ⟨m, side, node⟩))
    (fun side node ↦ facetFluxF mesh s ⟨m, side, node⟩ ⬝ᵥ mesh.facetNormal ⟨m, side, node⟩)
    fun side node ↦ by
      simp only [one_mul, sub_dotProduct]; ring
  linarith

/-- **Element entropy conservation identity (Eq. 62)**:
$$\mathcal{S}^m_t = -\langle 1, \hat{\eta}\hat{\mathbf{F}} \cdot \mathbf{n}
  \rangle_{\partial \Omega^m}.$$ -/
theorem cellEntropyRate_eq_boundary {M P : ℕ} {mesh : ConformingMesh2D M P} {α β γ : ℝ}
    {s : SemiDiscreteMoistDGState M P} (hP : 1 ≤ P)
    (hsol : IsSemiDiscreteDGSolution mesh α β γ s) (m : Fin M) :
    cellEntropyRate mesh s m =
      -elemBoundaryFacetSum mesh m (fun side node ↦
        let f : ElementFacet M P := ⟨m, side, node⟩
        facetFluxEta mesh β s f * (facetFluxF mesh s f ⬝ᵥ mesh.facetNormal f)) :=
  cellTracerRate_eq_boundary_aux hP m (s.η m) (s.ρηt m) (facetFluxEta mesh β s)
    (eval_dgEntropy hsol m)
/-- **Element water conservation identity (Section 5.1)**:
$$\mathcal{W}^m_t = -\langle 1, \hat{q}_w\hat{\mathbf{F}} \cdot \mathbf{n}
  \rangle_{\partial \Omega^m}.$$ -/
theorem cellWaterRate_eq_boundary {M P : ℕ} {mesh : ConformingMesh2D M P} {α β γ : ℝ}
    {s : SemiDiscreteMoistDGState M P} (hP : 1 ≤ P)
    (hsol : IsSemiDiscreteDGSolution mesh α β γ s) (m : Fin M) :
    cellWaterRate mesh s m =
      -elemBoundaryFacetSum mesh m (fun side node ↦
        let f : ElementFacet M P := ⟨m, side, node⟩
        facetFluxQw mesh β s f * (facetFluxF mesh s f ⬝ᵥ mesh.facetNormal f)) :=
  cellTracerRate_eq_boundary_aux hP m (s.qw m) (s.ρqwt m) (facetFluxQw mesh β s)
    (eval_dgWater hsol m)
/-- **Theorem 5.1 (Mass Conservation, Eq. 60)**: $\mathcal{M}_t = 0$ for all $P \ge 1$. -/
theorem globalMassRate_eq_zero {M P : ℕ} {mesh : ConformingMesh2D M P} {α β γ : ℝ}
    {s : SemiDiscreteMoistDGState M P} (hP : 1 ≤ P)
    (hsol : IsSemiDiscreteDGSolution mesh α β γ s) :
    globalMassRate mesh s = 0 := by
  rw [globalMassRate_def]; simp_rw [cellMassRate_eq_boundary hP hsol, Finset.sum_neg_distrib]
  have h0 := global_conservative_flux_sum_eq_zero mesh s (fun _ ↦ 1) (fun _ ↦ rfl)
  simp only [one_mul] at h0; rw [h0, neg_zero]
/-- **Theorem 5.1 (Entropy Conservation, Eq. 63)**: $\mathcal{S}_t = 0$ for all $P \ge 1$. -/
theorem globalEntropyRate_eq_zero {M P : ℕ} {mesh : ConformingMesh2D M P} {α β γ : ℝ}
    {s : SemiDiscreteMoistDGState M P} (hP : 1 ≤ P)
    (hsol : IsSemiDiscreteDGSolution mesh α β γ s) :
    globalEntropyRate mesh s = 0 := by
  rw [globalEntropyRate_def]; simp_rw [cellEntropyRate_eq_boundary hP hsol, Finset.sum_neg_distrib]
  rw [global_conservative_flux_sum_eq_zero mesh s (facetFluxEta mesh β s)
    (facetFluxEta_partner mesh β s), neg_zero]
/-- **Theorem 5.1 (Water Mass Conservation, Section 5.1)**: $\mathcal{W}_t = 0$ for $P \ge 1$. -/
theorem globalWaterRate_eq_zero {M P : ℕ} {mesh : ConformingMesh2D M P} {α β γ : ℝ}
    {s : SemiDiscreteMoistDGState M P} (hP : 1 ≤ P)
    (hsol : IsSemiDiscreteDGSolution mesh α β γ s) :
    globalWaterRate mesh s = 0 := by
  rw [globalWaterRate_def]; simp_rw [cellWaterRate_eq_boundary hP hsol, Finset.sum_neg_distrib]
  rw [global_conservative_flux_sum_eq_zero mesh s (facetFluxQw mesh β s)
    (facetFluxQw_partner mesh β s), neg_zero]
end ConservationTheorems

/-! ### 4. Energy Stability and Conservation (Section 5.2, Theorem 5.2) -/

section EnergyStability

private lemma inner_tracer_rate_eq {M P : ℕ} {mesh : ConformingMesh2D M P}
    {s : SemiDiscreteMoistDGState M P} (hP : 1 ≤ P) (m : Fin M)
    (q ρqt : ScalarField2D P) (qhat : ElementFacet M P → ℝ)
    (heq : ∀ ϕ : ScalarField2D P,
      let el := mesh.elements m
      elemInner el ϕ ρqt + elemInner el ϕ (fun ij ↦ (1 / 2 : ℝ) *
        (q ij * discreteDiv el (s.F m) ij + (s.F m ij ⬝ᵥ discreteGrad el q ij) +
         discreteDiv el (fun kl ↦ q kl • s.F m kl) ij)) +
        elemBoundaryFacetSum mesh m (fun side node ↦
          let f : ElementFacet M P := ⟨m, side, node⟩
          ϕ f.nodeIdx * ((qhat f • facetFluxF mesh s f - q f.nodeIdx • s.F m f.nodeIdx) ⬝ᵥ
            mesh.facetNormal f)) = 0)
    (ψ : ScalarField2D P) :
    let el := mesh.elements m
    elemInner el ψ ρqt =
      elemVecInner el (s.F m) (fun ij ↦ (1 / 2 : ℝ) •
        (q ij • discreteGrad el ψ ij + discreteGrad el (fun kl ↦ ψ kl * q kl) ij -
         ψ ij • discreteGrad el q ij)) -
      elemBoundaryFacetSum mesh m (fun side node ↦
        let f : ElementFacet M P := ⟨m, side, node⟩
        qhat f * ((ψ f.nodeIdx • facetFluxF mesh s f) ⬝ᵥ mesh.facetNormal f)) := by
  let el := mesh.elements m
  have h1 := heq ψ; dsimp only at h1
  have hsbp1 := elem_sbp_property hP el (fun ij ↦ ψ ij * q ij) (s.F m)
  have hsbp2 := elem_sbp_property hP el ψ (fun kl ↦ q kl • s.F m kl)
  have hvol_decomp :
      elemInner el ψ (fun ij ↦ (1 / 2 : ℝ) *
        (q ij * discreteDiv el (s.F m) ij + (s.F m ij ⬝ᵥ discreteGrad el q ij) +
         discreteDiv el (fun kl ↦ q kl • s.F m kl) ij)) +
      elemVecInner el (s.F m) (fun ij ↦ (1 / 2 : ℝ) •
        (q ij • discreteGrad el ψ ij + discreteGrad el (fun kl ↦ ψ kl * q kl) ij -
         ψ ij • discreteGrad el q ij)) =
      (1 / 2 : ℝ) * ((elemInner el (fun ij ↦ ψ ij * q ij) (discreteDiv el (s.F m)) +
        elemVecInner el (discreteGrad el (fun ij ↦ ψ ij * q ij)) (s.F m)) +
        (elemInner el ψ (discreteDiv el (fun kl ↦ q kl • s.F m kl)) +
         elemVecInner el (discreteGrad el ψ) (fun kl ↦ q kl • s.F m kl))) := by
    simp only [elemInner_def, elemVecInner_def, Finset.mul_sum, ← Finset.sum_add_distrib,
      dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [dotProduct_comm (discreteGrad el (fun kl ↦ ψ kl * q kl) (i, j)) (s.F m (i, j)),
      dotProduct_comm (discreteGrad el ψ (i, j)) (s.F m (i, j))]; ring
  rw [hsbp1, hsbp2] at hvol_decomp
  have hbnd_sbp :
      (1 / 2 : ℝ) * (elemBoundaryInner el (fun ij ↦ (ψ ij * q ij) • s.F m ij) +
        elemBoundaryInner el (fun ij ↦ ψ ij • (q ij • s.F m ij))) =
      elemBoundaryInner el (fun ij ↦ (ψ ij * q ij) • s.F m ij) := by
    have hmul : (fun ij ↦ ψ ij • (q ij • s.F m ij)) = (fun ij ↦ (ψ ij * q ij) • s.F m ij) := by
      funext ij; rw [mul_smul]
    rw [hmul]; ring
  rw [hbnd_sbp, elemBoundaryInner_eq_facetSum] at hvol_decomp
  have hbnd_tot := elemBoundaryFacetSum_add_eq mesh m
    (fun side node ↦ ((ψ (ElementFacet.nodeIdx ⟨m, side, node⟩) *
      q (ElementFacet.nodeIdx ⟨m, side, node⟩)) •
        s.F m (ElementFacet.nodeIdx ⟨m, side, node⟩)) ⬝ᵥ mesh.facetNormal ⟨m, side, node⟩)
    (fun side node ↦ ψ (ElementFacet.nodeIdx ⟨m, side, node⟩) *
      ((qhat ⟨m, side, node⟩ • facetFluxF mesh s ⟨m, side, node⟩ -
        q (ElementFacet.nodeIdx ⟨m, side, node⟩) •
          s.F m (ElementFacet.nodeIdx ⟨m, side, node⟩)) ⬝ᵥ mesh.facetNormal ⟨m, side, node⟩))
    (fun side node ↦ qhat ⟨m, side, node⟩ *
      ((ψ (ElementFacet.nodeIdx ⟨m, side, node⟩) • facetFluxF mesh s ⟨m, side, node⟩) ⬝ᵥ
        mesh.facetNormal ⟨m, side, node⟩))
    fun side node ↦ by
      simp only [sub_dotProduct, smul_dotProduct, smul_eq_mul]; ring
  dsimp only; linarith

private lemma inner_density_grad_eq {M P : ℕ} {mesh : ConformingMesh2D M P}
    {α β γ : ℝ} {s : SemiDiscreteMoistDGState M P} (hP : 1 ≤ P)
    (hsol : IsSemiDiscreteDGSolution mesh α β γ s) (m : Fin M) :
    let el := mesh.elements m
    elemInner el (s.G m) (s.ρt m) =
      elemVecInner el (s.F m) (discreteGrad el (s.G m)) -
      elemBoundaryFacetSum mesh m (fun side node ↦
        let f : ElementFacet M P := ⟨m, side, node⟩
        (s.G m f.nodeIdx • facetFluxF mesh s f) ⬝ᵥ mesh.facetNormal f) := by
  let el := mesh.elements m
  have h1 := eval_dgDensity hsol m (s.G m); dsimp only at h1
  have hsbp := elem_sbp_property hP el (s.G m) (s.F m)
  rw [elemVecInner_symm el (discreteGrad el (s.G m)) (s.F m),
    elemBoundaryInner_eq_facetSum] at hsbp
  have hbnd := elemBoundaryFacetSum_add_eq mesh m
    (fun side node ↦ (s.G m (ElementFacet.nodeIdx ⟨m, side, node⟩) •
      s.F m (ElementFacet.nodeIdx ⟨m, side, node⟩)) ⬝ᵥ mesh.facetNormal ⟨m, side, node⟩)
    (fun side node ↦ s.G m (ElementFacet.nodeIdx ⟨m, side, node⟩) *
      ((facetFluxF mesh s ⟨m, side, node⟩ - s.F m (ElementFacet.nodeIdx ⟨m, side, node⟩)) ⬝ᵥ
        mesh.facetNormal ⟨m, side, node⟩))
    (fun side node ↦ (s.G m (ElementFacet.nodeIdx ⟨m, side, node⟩) •
      facetFluxF mesh s ⟨m, side, node⟩) ⬝ᵥ mesh.facetNormal ⟨m, side, node⟩)
    fun side node ↦ by
      simp only [sub_dotProduct, smul_dotProduct, smul_eq_mul]; ring
  dsimp only; linarith

/-- **Element energy boundary flux identity (Eq. 66, `eq:energy-dg-integral`)**:
All interior volume terms cancel via summation-by-parts and pointwise orthogonality
$\mathbf{F} \cdot (\omega \mathbf{k} \times \mathbf{v}) = 0$, leaving
$$\mathcal{E}^m_t = -\left\langle
  \big(G \hat{\mathbf{F}} + (\hat{G} - G)\mathbf{F}
  + \hat{\eta}(T \hat{\mathbf{F}} + (\hat{T} - T)\mathbf{F})
  + \hat{q}_w(\mu_w \hat{\mathbf{F}} + (\hat{\mu}_w - \mu_w)\mathbf{F})\big) \cdot \mathbf{n}
\right\rangle_{\partial\Omega^m}.$$ -/
theorem cellEnergyRate_eq_boundary {M P : ℕ} {mesh : ConformingMesh2D M P} {α β γ : ℝ}
    {s : SemiDiscreteMoistDGState M P} (hP : 1 ≤ P)
    (hsol : IsSemiDiscreteDGSolution mesh α β γ s) (m : Fin M) :
    cellEnergyRate mesh s m =
      -elemBoundaryFacetSum mesh m (fun side node ↦
        let f : ElementFacet M P := ⟨m, side, node⟩
        ((s.G m f.nodeIdx • facetFluxF mesh s f +
            (facetFluxG mesh α γ s f - s.G m f.nodeIdx) • s.F m f.nodeIdx) ⬝ᵥ
          mesh.facetNormal f) +
        facetFluxEta mesh β s f * ((s.T m f.nodeIdx • facetFluxF mesh s f +
            (facetFluxT mesh s f - s.T m f.nodeIdx) • s.F m f.nodeIdx) ⬝ᵥ
          mesh.facetNormal f) +
        facetFluxQw mesh β s f * ((s.μw m f.nodeIdx • facetFluxF mesh s f +
            (facetFluxMuw mesh s f - s.μw m f.nodeIdx) • s.F m f.nodeIdx) ⬝ᵥ
          mesh.facetNormal f)) := by
  rw [cellEnergyRate_def]
  let el := mesh.elements m
  have hv := eval_dgVelocity hsol m (s.F m); dsimp only at hv
  have hvort : elemVecInner el (s.F m)
      (fun ij ↦ s.ω m ij • perp2D (s.v m ij) + discreteGrad el (s.G m) ij) =
      elemVecInner el (s.F m) (discreteGrad el (s.G m)) := by
    simp only [elemVecInner_def]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [dotProduct_add, s.hF m (i, j), smul_dotProduct_perp2D_self, zero_add]
  rw [hvort] at hv
  have hρ := inner_density_grad_eq hP hsol m
  have hη := inner_tracer_rate_eq hP m (s.η m) (s.ρηt m) (facetFluxEta mesh β s)
    (eval_dgEntropy hsol m) (s.T m)
  have hqw := inner_tracer_rate_eq hP m (s.qw m) (s.ρqwt m) (facetFluxQw mesh β s)
    (eval_dgWater hsol m) (s.μw m)
  dsimp only [el] at hv hρ hη hqw
  have hbnd :
      elemBoundaryFacetSum mesh m (fun side node ↦
        let f : ElementFacet M P := ⟨m, side, node⟩
        (s.G m f.nodeIdx • facetFluxF mesh s f) ⬝ᵥ mesh.facetNormal f) +
      elemBoundaryFacetSum mesh m (fun side node ↦
        let f : ElementFacet M P := ⟨m, side, node⟩
        facetFluxEta mesh β s f * ((s.T m f.nodeIdx • facetFluxF mesh s f) ⬝ᵥ
          mesh.facetNormal f)) +
      elemBoundaryFacetSum mesh m (fun side node ↦
        let f : ElementFacet M P := ⟨m, side, node⟩
        facetFluxQw mesh β s f * ((s.μw m f.nodeIdx • facetFluxF mesh s f) ⬝ᵥ
          mesh.facetNormal f)) +
      (elemBoundaryFacetSum mesh m (fun side node ↦
        let f : ElementFacet M P := ⟨m, side, node⟩
        (s.F m f.nodeIdx ⬝ᵥ mesh.facetNormal f) * (facetFluxG mesh α γ s f - s.G m f.nodeIdx)) +
      elemBoundaryFacetSum mesh m (fun side node ↦
        let f : ElementFacet M P := ⟨m, side, node⟩
        (s.F m f.nodeIdx ⬝ᵥ mesh.facetNormal f) *
          (facetFluxQw mesh β s f * (facetFluxMuw mesh s f - s.μw m f.nodeIdx))) +
      elemBoundaryFacetSum mesh m (fun side node ↦
        let f : ElementFacet M P := ⟨m, side, node⟩
        (s.F m f.nodeIdx ⬝ᵥ mesh.facetNormal f) *
          (facetFluxEta mesh β s f * (facetFluxT mesh s f - s.T m f.nodeIdx)))) =
      elemBoundaryFacetSum mesh m (fun side node ↦
        let f : ElementFacet M P := ⟨m, side, node⟩
        ((s.G m f.nodeIdx • facetFluxF mesh s f +
            (facetFluxG mesh α γ s f - s.G m f.nodeIdx) • s.F m f.nodeIdx) ⬝ᵥ
          mesh.facetNormal f) +
        facetFluxEta mesh β s f * ((s.T m f.nodeIdx • facetFluxF mesh s f +
            (facetFluxT mesh s f - s.T m f.nodeIdx) • s.F m f.nodeIdx) ⬝ᵥ
          mesh.facetNormal f) +
        facetFluxQw mesh β s f * ((s.μw m f.nodeIdx • facetFluxF mesh s f +
            (facetFluxMuw mesh s f - s.μw m f.nodeIdx) • s.F m f.nodeIdx) ⬝ᵥ
          mesh.facetNormal f)) := by
    simp only [elemBoundaryFacetSum_def, ← Finset.sum_add_distrib, ← mul_add]
    refine Finset.sum_congr rfl fun side _ ↦ Finset.sum_congr rfl fun node _ ↦ ?_
    congr 1; simp only [add_dotProduct, smul_dotProduct, smul_eq_mul]; ring
  linarith

private lemma interior_central_flux_jump_zero (a₁ a₂ : ℝ) (F₁ F₂ n₁ : Fin 2 → ℝ) :
    ((a₁ • faceAvg F₁ F₂ + (faceAvg a₁ a₂ - a₁) • F₁) ⬝ᵥ n₁) +
      ((a₂ • faceAvg F₂ F₁ + (faceAvg a₂ a₁ - a₂) • F₂) ⬝ᵥ (-n₁)) = 0 := by
  simp only [faceAvg_def, add_dotProduct, smul_dotProduct, dotProduct_neg, smul_eq_mul]; ring

private lemma interior_bernoulli_flux_jump (α : ℝ) (G₁ G₂ : ℝ) (F₁ F₂ n₁ : Fin 2 → ℝ) :
    ((G₁ • faceAvg F₁ F₂ + (numFluxG α G₁ G₂ F₁ F₂ n₁ - G₁) • F₁) ⬝ᵥ n₁) +
      ((G₂ • faceAvg F₂ F₁ + (numFluxG α G₂ G₁ F₂ F₁ (-n₁) - G₂) • F₂) ⬝ᵥ (-n₁)) =
    α * (faceJump F₁ F₂ ⬝ᵥ n₁) ^ 2 := by
  rw [numFluxG_symm]
  simp only [numFluxG_def, faceAvg_def, faceJump_def, add_dotProduct, sub_dotProduct,
    smul_dotProduct, dotProduct_neg, smul_eq_mul]; ring

private lemma interior_central_facet_zero {M P : ℕ} (mesh : ConformingMesh2D M P)
    (s : SemiDiscreteMoistDGState M P) (a : Fin M → ScalarField2D P)
    (ahat : ElementFacet M P → ℝ)
    (hahat : ∀ f, ¬ mesh.isWall f →
      ahat f = faceAvg (a f.elem f.nodeIdx) (a (mesh.partner f).elem (mesh.partner f).nodeIdx))
    {f : ElementFacet M P} (hnf : ¬ mesh.isWall f) :
    ((a f.elem f.nodeIdx • facetFluxF mesh s f +
        (ahat f - a f.elem f.nodeIdx) • s.F f.elem f.nodeIdx) ⬝ᵥ mesh.facetNormal f) +
      ((a (mesh.partner f).elem (mesh.partner f).nodeIdx • facetFluxF mesh s (mesh.partner f) +
          (ahat (mesh.partner f) - a (mesh.partner f).elem (mesh.partner f).nodeIdx) •
            s.F (mesh.partner f).elem (mesh.partner f).nodeIdx) ⬝ᵥ
        mesh.facetNormal (mesh.partner f)) = 0 := by
  have hpnf := mesh.partner_not_wall f hnf
  simp only [facetFluxF_def, hnf, hpnf, ↓reduceIte, mesh.partner_involutive f hnf,
    mesh.facetNormal_partner hnf, numFluxF_def, hahat f hnf, hahat (mesh.partner f) hpnf]
  exact interior_central_flux_jump_zero _ _ _ _ _

/-- **Exact global semi-discrete energy dissipation rate identity (Section 5.2, Eqs. 67–68)**:
$$\mathcal{E}_t = -\gamma \sum_{f \in \Gamma_{\mathrm{wall}}}
  w_f (\mathbf{F}_f \cdot \mathbf{n}_f)^2 - \frac{\alpha}{2} \sum_{f \notin \Gamma_{\mathrm{wall}}}
  w_f ([\![\mathbf{F}]\!]_f \cdot \mathbf{n}_f)^2.$$ -/
theorem globalEnergyRate_eq {M P : ℕ} {mesh : ConformingMesh2D M P} {α β γ : ℝ}
    {s : SemiDiscreteMoistDGState M P} (hP : 1 ≤ P)
    (hsol : IsSemiDiscreteDGSolution mesh α β γ s) :
    globalEnergyRate mesh s =
      -γ * ∑ f ∈ Finset.univ.filter mesh.isWall,
        mesh.facetWeight f * (s.F f.elem f.nodeIdx ⬝ᵥ mesh.facetNormal f) ^ 2 -
      (α / 2 : ℝ) * ∑ f ∈ Finset.univ.filter (fun f ↦ ¬ mesh.isWall f),
        mesh.facetWeight f *
          (faceJump (s.F f.elem f.nodeIdx)
            (s.F (mesh.partner f).elem (mesh.partner f).nodeIdx) ⬝ᵥ
            mesh.facetNormal f) ^ 2 := by
  let g : ElementFacet M P → ℝ := fun f ↦
    ((s.G f.elem f.nodeIdx • facetFluxF mesh s f +
        (facetFluxG mesh α γ s f - s.G f.elem f.nodeIdx) • s.F f.elem f.nodeIdx) ⬝ᵥ
      mesh.facetNormal f) +
    facetFluxEta mesh β s f * ((s.T f.elem f.nodeIdx • facetFluxF mesh s f +
        (facetFluxT mesh s f - s.T f.elem f.nodeIdx) • s.F f.elem f.nodeIdx) ⬝ᵥ
      mesh.facetNormal f) +
    facetFluxQw mesh β s f * ((s.μw f.elem f.nodeIdx • facetFluxF mesh s f +
        (facetFluxMuw mesh s f - s.μw f.elem f.nodeIdx) • s.F f.elem f.nodeIdx) ⬝ᵥ
      mesh.facetNormal f)
  let Φ : ElementFacet M P → ℝ := fun f ↦ mesh.facetWeight f * g f
  rw [globalEnergyRate_def]
  simp_rw [cellEnergyRate_eq_boundary hP hsol, Finset.sum_neg_distrib]
  have hsum : (∑ m : Fin M, elemBoundaryFacetSum mesh m (fun side node ↦ g ⟨m, side, node⟩)) =
      ∑ f : ElementFacet M P, Φ f := sum_elemBoundaryFacetSum mesh g
  rw [hsum, sum_facets_eq_wall_add_interior mesh Φ]
  have hwall : ∑ f ∈ Finset.univ.filter mesh.isWall, Φ f =
      γ * ∑ f ∈ Finset.univ.filter mesh.isWall,
        mesh.facetWeight f * (s.F f.elem f.nodeIdx ⬝ᵥ mesh.facetNormal f) ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun f hf ↦ ?_
    have hwf : mesh.isWall f := (Finset.mem_filter.mp hf).2
    simp only [Φ, g, facetFluxF_def, facetFluxG_def, facetFluxT_def, facetFluxMuw_def, hwf,
      ↓reduceIte, wallFluxF_def, wallFluxG_def, wallFluxT_def, wallFluxMuw_def, smul_zero, zero_add,
      sub_self, zero_smul, zero_dotProduct, mul_zero, add_zero, add_sub_cancel_left,
      smul_dotProduct, smul_eq_mul]; ring
  have hint :
      ∑ f ∈ Finset.univ.filter (fun f ↦ ¬ mesh.isWall f), (Φ f + Φ (mesh.partner f)) =
        α * ∑ f ∈ Finset.univ.filter (fun f ↦ ¬ mesh.isWall f),
          mesh.facetWeight f *
            (faceJump (s.F f.elem f.nodeIdx)
              (s.F (mesh.partner f).elem (mesh.partner f).nodeIdx) ⬝ᵥ
              mesh.facetNormal f) ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun f hf ↦ ?_
    have hnf : ¬ mesh.isWall f := (Finset.mem_filter.mp hf).2
    have hpnf : ¬ mesh.isWall (mesh.partner f) := mesh.partner_not_wall f hnf
    have hT := interior_central_facet_zero mesh s s.T (facetFluxT mesh s)
      (fun g hg ↦ by simp [facetFluxT_def, numFluxT_def, hg]) hnf
    have hMuw := interior_central_facet_zero mesh s s.μw (facetFluxMuw mesh s)
      (fun g hg ↦ by simp [facetFluxMuw_def, numFluxMuw_def, hg]) hnf
    have hG : ((s.G f.elem f.nodeIdx • facetFluxF mesh s f +
          (facetFluxG mesh α γ s f - s.G f.elem f.nodeIdx) • s.F f.elem f.nodeIdx) ⬝ᵥ
        mesh.facetNormal f) +
      ((s.G (mesh.partner f).elem (mesh.partner f).nodeIdx • facetFluxF mesh s (mesh.partner f) +
          (facetFluxG mesh α γ s (mesh.partner f) -
            s.G (mesh.partner f).elem (mesh.partner f).nodeIdx) •
            s.F (mesh.partner f).elem (mesh.partner f).nodeIdx) ⬝ᵥ
        mesh.facetNormal (mesh.partner f)) =
      α * (faceJump (s.F f.elem f.nodeIdx)
        (s.F (mesh.partner f).elem (mesh.partner f).nodeIdx) ⬝ᵥ mesh.facetNormal f) ^ 2 := by
      simp only [facetFluxF_def, facetFluxG_def, hnf, hpnf, ↓reduceIte,
        mesh.partner_involutive f hnf, mesh.facetNormal_partner hnf, numFluxF_def]
      exact interior_bernoulli_flux_jump α _ _ _ _ _
    simp only [Φ, g, mesh.facetWeight_partner hnf, facetFluxEta_partner mesh β s hnf,
      facetFluxQw_partner mesh β s hnf]
    linear_combination mesh.facetWeight f *
      (hG + facetFluxEta mesh β s f * hT + facetFluxQw mesh β s f * hMuw)
  rw [hwall, hint]; ring

/-- **Theorem 5.2 (Semi-Discrete Energy Stability)**:
For $\alpha \ge 0$ and $\gamma \ge 0$, the semi-discrete DG-SEM discretization is nonlinearly
energy stable ($\mathcal{E}_t \le 0$). -/
theorem globalEnergyRate_nonpos {M P : ℕ} {mesh : ConformingMesh2D M P} {α β γ : ℝ}
    {s : SemiDiscreteMoistDGState M P} (hP : 1 ≤ P) (hα : 0 ≤ α) (hγ : 0 ≤ γ)
    (hsol : IsSemiDiscreteDGSolution mesh α β γ s) :
    globalEnergyRate mesh s ≤ 0 := by
  rw [globalEnergyRate_eq hP hsol]
  have hwall : 0 ≤ ∑ f ∈ Finset.univ.filter mesh.isWall,
      mesh.facetWeight f * (s.F f.elem f.nodeIdx ⬝ᵥ mesh.facetNormal f) ^ 2 :=
    Finset.sum_nonneg fun f _ ↦ mul_nonneg (mesh.facetWeight_nonneg hP f) (sq_nonneg _)
  have hint : 0 ≤ ∑ f ∈ Finset.univ.filter (fun f ↦ ¬ mesh.isWall f),
      mesh.facetWeight f * (faceJump (s.F f.elem f.nodeIdx)
        (s.F (mesh.partner f).elem (mesh.partner f).nodeIdx) ⬝ᵥ mesh.facetNormal f) ^ 2 :=
    Finset.sum_nonneg fun f _ ↦ mul_nonneg (mesh.facetWeight_nonneg hP f) (sq_nonneg _)
  have h1 := mul_nonneg hγ hwall
  have h2 := mul_nonneg (by linarith : 0 ≤ α / 2) hint
  linarith

/-- **Theorem 5.2 (Semi-Discrete Energy Conservation)**:
For $\alpha = 0$ and $\gamma = 0$, the semi-discrete DG-SEM discretization conserves total energy
exactly ($\mathcal{E}_t = 0$). -/
theorem globalEnergyRate_eq_zero {M P : ℕ} {mesh : ConformingMesh2D M P} {β : ℝ}
    {s : SemiDiscreteMoistDGState M P} (hP : 1 ≤ P)
    (hsol : IsSemiDiscreteDGSolution mesh 0 β 0 s) :
    globalEnergyRate mesh s = 0 := by
  rw [globalEnergyRate_eq hP hsol]
  ring

end EnergyStability

/-! ### 5. Tracer Variance Stability and Conservation (Section 5.3, Theorem 5.3) -/

section TracerVarianceStability

private lemma real_sign_mul_self (x : ℝ) : Real.sign x * x = |x| := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Real.sign_of_neg hx, abs_of_neg hx]; ring
  · simp
  · rw [Real.sign_of_pos hx, abs_of_pos hx]; ring

/-- Predicate asserting that a scalar field `q` with density-weighted rate `ρqt` and facet
numerical trace `qhat` satisfies the semi-discrete skew-symmetric DG-SEM conservation equation. -/
def IsConservativeScalarTracer {M P : ℕ} (mesh : ConformingMesh2D M P)
    (s : SemiDiscreteMoistDGState M P) (q ρqt : Fin M → ScalarField2D P)
    (qhat : ElementFacet M P → ℝ) : Prop :=
  ∀ (m : Fin M) (ϕ : ScalarField2D P),
    let el := mesh.elements m
    elemInner el ϕ (ρqt m) + elemInner el ϕ (fun ij ↦ (1 / 2 : ℝ) *
      (q m ij * discreteDiv el (s.F m) ij + (s.F m ij ⬝ᵥ discreteGrad el (q m) ij) +
       discreteDiv el (fun kl ↦ q m kl • s.F m kl) ij)) +
      elemBoundaryFacetSum mesh m (fun side node ↦
        let f : ElementFacet M P := ⟨m, side, node⟩
        ϕ f.nodeIdx * ((qhat f • facetFluxF mesh s f - q m f.nodeIdx • s.F m f.nodeIdx) ⬝ᵥ
          mesh.facetNormal f)) = 0

/-- **Element tracer variance boundary flux identity (Section 5.3, Eq. 71)**:
For any conservative scalar tracer $\gamma$ solved by the skew-symmetric DG-SEM operator,
$$\mathcal{V}^m_t = -\left\langle \gamma, \left(\hat{\gamma} - \tfrac{1}{2}\gamma\right)
  \hat{\mathbf{F}} \cdot \mathbf{n} \right\rangle_{\partial\Omega^m}.$$ -/
theorem cellTracerVarianceRate_eq_boundary {M P : ℕ} {mesh : ConformingMesh2D M P}
    {α β γ : ℝ} {s : SemiDiscreteMoistDGState M P} (hP : 1 ≤ P)
    (hsol : IsSemiDiscreteDGSolution mesh α β γ s)
    (q ρqt : Fin M → ScalarField2D P) (qhat : ElementFacet M P → ℝ)
    (heq : IsConservativeScalarTracer mesh s q ρqt qhat) (m : Fin M) :
    cellTracerVarianceRate mesh s q ρqt m =
      -elemBoundaryFacetSum mesh m (fun side node ↦
        let f : ElementFacet M P := ⟨m, side, node⟩
        q m f.nodeIdx * (qhat f - (1 / 2 : ℝ) * q m f.nodeIdx) *
          (facetFluxF mesh s f ⬝ᵥ mesh.facetNormal f)) := by
  rw [cellTracerVarianceRate_def]
  let el := mesh.elements m
  have hq := heq m (q m)
  have hρ := eval_dgDensity hsol m (fun ij ↦ (1 / 2 : ℝ) * (q m ij) ^ 2)
  dsimp only at hq hρ
  have hsbp := elem_sbp_property hP el (q m) (fun kl ↦ q m kl • s.F m kl)
  have hvol :
      elemInner el (q m) (fun ij ↦ (1 / 2 : ℝ) *
        (q m ij * discreteDiv el (s.F m) ij +
         (s.F m ij ⬝ᵥ discreteGrad el (q m) ij) +
         discreteDiv el (fun kl ↦ q m kl • s.F m kl) ij)) -
      elemInner el (fun ij ↦ (1 / 2 : ℝ) * (q m ij) ^ 2) (discreteDiv el (s.F m)) =
      (1 / 2 : ℝ) *
        (elemInner el (q m) (discreteDiv el (fun kl ↦ q m kl • s.F m kl)) +
         elemVecInner el (discreteGrad el (q m)) (fun kl ↦ q m kl • s.F m kl)) := by
    simp only [elemInner_def, elemVecInner_def, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [dotProduct_smul, smul_eq_mul]
    rw [dotProduct_comm (discreteGrad el (q m) (i, j)) (s.F m (i, j))]
    ring
  rw [hsbp, elemBoundaryInner_eq_facetSum] at hvol
  have hbnd :
      (1 / 2 : ℝ) *
        elemBoundaryFacetSum mesh m (fun side node ↦
          let fc : ElementFacet M P := ⟨m, side, node⟩
          (q m fc.nodeIdx • (q m fc.nodeIdx • s.F m fc.nodeIdx)) ⬝ᵥ mesh.facetNormal fc) +
      elemBoundaryFacetSum mesh m (fun side node ↦
        let f : ElementFacet M P := ⟨m, side, node⟩
        q m f.nodeIdx *
          ((qhat f • facetFluxF mesh s f - q m f.nodeIdx • s.F m f.nodeIdx) ⬝ᵥ
            mesh.facetNormal f)) -
      elemBoundaryFacetSum mesh m (fun side node ↦
        let f : ElementFacet M P := ⟨m, side, node⟩
        ((1 / 2 : ℝ) * (q m f.nodeIdx) ^ 2) *
          ((facetFluxF mesh s f - s.F m f.nodeIdx) ⬝ᵥ mesh.facetNormal f)) =
      elemBoundaryFacetSum mesh m (fun side node ↦
        let f : ElementFacet M P := ⟨m, side, node⟩
        q m f.nodeIdx * (qhat f - (1 / 2 : ℝ) * q m f.nodeIdx) *
          (facetFluxF mesh s f ⬝ᵥ mesh.facetNormal f)) := by
    simp only [elemBoundaryFacetSum_def, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun side _ ↦ Finset.sum_congr rfl fun node _ ↦ ?_
    simp only [sub_dotProduct, smul_dotProduct, smul_eq_mul]; ring
  dsimp only [el] at hq hρ hvol; linarith

/-- **Exact global tracer variance dissipation identity (Section 5.3, Eq. 72)**:
$$\mathcal{V}_t = -\frac{\beta}{2} \sum_{f \notin \Gamma_{\mathrm{wall}}}
  w_f [\![\gamma]\!]_f^2 \, |\hat{\mathbf{F}}_f \cdot \mathbf{n}_f|.$$ -/
theorem globalTracerVarianceRate_eq {M P : ℕ} {mesh : ConformingMesh2D M P} {α β γ : ℝ}
    {s : SemiDiscreteMoistDGState M P} (hP : 1 ≤ P)
    (hsol : IsSemiDiscreteDGSolution mesh α β γ s)
    (q ρqt : Fin M → ScalarField2D P) (qhat : ElementFacet M P → ℝ)
    (heq : IsConservativeScalarTracer mesh s q ρqt qhat)
    (hqhat_int : ∀ f : ElementFacet M P, ¬ mesh.isWall f →
      qhat f = faceAvg (q f.elem f.nodeIdx) (q (mesh.partner f).elem (mesh.partner f).nodeIdx) +
        β * faceJump (q f.elem f.nodeIdx) (q (mesh.partner f).elem (mesh.partner f).nodeIdx) *
          Real.sign (facetFluxF mesh s f ⬝ᵥ mesh.facetNormal f)) :
    globalTracerVarianceRate mesh s q ρqt =
      -(β / 2 : ℝ) * ∑ f ∈ Finset.univ.filter (fun f ↦ ¬ mesh.isWall f),
        mesh.facetWeight f *
          (faceJump (q f.elem f.nodeIdx)
            (q (mesh.partner f).elem (mesh.partner f).nodeIdx)) ^ 2 *
          |facetFluxF mesh s f ⬝ᵥ mesh.facetNormal f| := by
  let g : ElementFacet M P → ℝ := fun f ↦
    q f.elem f.nodeIdx * (qhat f - (1 / 2 : ℝ) * q f.elem f.nodeIdx) *
      (facetFluxF mesh s f ⬝ᵥ mesh.facetNormal f)
  let Φ : ElementFacet M P → ℝ := fun f ↦ mesh.facetWeight f * g f
  rw [globalTracerVarianceRate_def]
  simp_rw [cellTracerVarianceRate_eq_boundary hP hsol q ρqt qhat heq, Finset.sum_neg_distrib]
  have hsum : (∑ m : Fin M, elemBoundaryFacetSum mesh m (fun side node ↦ g ⟨m, side, node⟩)) =
      ∑ f : ElementFacet M P, Φ f := sum_elemBoundaryFacetSum mesh g
  rw [hsum, sum_facets_eq_wall_add_interior mesh Φ]
  have hwall : ∑ f ∈ Finset.univ.filter mesh.isWall, Φ f = 0 := by
    refine Finset.sum_eq_zero fun f hf ↦ ?_
    have hwf : mesh.isWall f := (Finset.mem_filter.mp hf).2
    simp [Φ, g, facetFluxF_def, hwf, wallFluxF_def]
  have hint :
      ∑ f ∈ Finset.univ.filter (fun f ↦ ¬ mesh.isWall f), (Φ f + Φ (mesh.partner f)) =
        β * ∑ f ∈ Finset.univ.filter (fun f ↦ ¬ mesh.isWall f),
          mesh.facetWeight f *
            (faceJump (q f.elem f.nodeIdx)
              (q (mesh.partner f).elem (mesh.partner f).nodeIdx)) ^ 2 *
            |facetFluxF mesh s f ⬝ᵥ mesh.facetNormal f| := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun f hf ↦ ?_
    have hnf : ¬ mesh.isWall f := (Finset.mem_filter.mp hf).2
    have hpnf : ¬ mesh.isWall (mesh.partner f) := mesh.partner_not_wall f hnf
    have hqhat_partner : qhat (mesh.partner f) = qhat f := by
      rw [hqhat_int (mesh.partner f) hpnf, hqhat_int f hnf, mesh.partner_involutive f hnf,
        faceAvg_comm, faceJump_antisymm, facetFluxF_partner mesh s hnf,
        mesh.facetNormal_partner hnf, dotProduct_neg, Real.sign_neg]; ring
    let q₁ := q f.elem f.nodeIdx
    let q₂ := q (mesh.partner f).elem (mesh.partner f).nodeIdx
    let x := facetFluxF mesh s f ⬝ᵥ mesh.facetNormal f
    have hdiff :
        q₁ * (qhat f - (1 / 2 : ℝ) * q₁) - q₂ * (qhat f - (1 / 2 : ℝ) * q₂) =
          β * (faceJump q₁ q₂) ^ 2 * Real.sign x := by
      have hsq := faceJump_sq q₁ q₂
      rw [hqhat_int f hnf]
      change q₁ * (faceAvg q₁ q₂ + β * faceJump q₁ q₂ * Real.sign x - (1 / 2 : ℝ) * q₁) -
        q₂ * (faceAvg q₁ q₂ + β * faceJump q₁ q₂ * Real.sign x - (1 / 2 : ℝ) * q₂) =
        β * (faceJump q₁ q₂) ^ 2 * Real.sign x
      simp only [faceAvg_def, faceJump_def, smul_eq_mul] at hsq ⊢; ring
    simp only [Φ, g, mesh.facetWeight_partner hnf, hqhat_partner, facetFluxF_partner mesh s hnf,
      mesh.facetNormal_partner hnf, dotProduct_neg]
    calc mesh.facetWeight f * (q₁ * (qhat f - (1 / 2 : ℝ) * q₁) * x) +
          mesh.facetWeight f * (q₂ * (qhat f - (1 / 2 : ℝ) * q₂) * -x)
        = mesh.facetWeight f *
            ((q₁ * (qhat f - (1 / 2 : ℝ) * q₁) - q₂ * (qhat f - (1 / 2 : ℝ) * q₂)) * x) := by ring
      _ = β * (mesh.facetWeight f * (faceJump q₁ q₂) ^ 2 * |x|) := by
          rw [hdiff, ← real_sign_mul_self x]; ring
  rw [hwall, hint]; ring

/-- **Theorem 5.3 (General Tracer Variance Stability)**:
For $\beta \ge 0$, every conservative scalar tracer variance is non-increasing
($\mathcal{V}_t \le 0$). -/
theorem globalTracerVarianceRate_nonpos {M P : ℕ} {mesh : ConformingMesh2D M P} {α β γ : ℝ}
    {s : SemiDiscreteMoistDGState M P} (hP : 1 ≤ P) (hβ : 0 ≤ β)
    (hsol : IsSemiDiscreteDGSolution mesh α β γ s)
    (q ρqt : Fin M → ScalarField2D P) (qhat : ElementFacet M P → ℝ)
    (heq : IsConservativeScalarTracer mesh s q ρqt qhat)
    (hqhat_int : ∀ f : ElementFacet M P, ¬ mesh.isWall f →
      qhat f = faceAvg (q f.elem f.nodeIdx) (q (mesh.partner f).elem (mesh.partner f).nodeIdx) +
        β * faceJump (q f.elem f.nodeIdx) (q (mesh.partner f).elem (mesh.partner f).nodeIdx) *
          Real.sign (facetFluxF mesh s f ⬝ᵥ mesh.facetNormal f)) :
    globalTracerVarianceRate mesh s q ρqt ≤ 0 := by
  rw [globalTracerVarianceRate_eq hP hsol q ρqt qhat heq hqhat_int]
  have hint : 0 ≤ ∑ f ∈ Finset.univ.filter (fun f ↦ ¬ mesh.isWall f),
      mesh.facetWeight f *
        (faceJump (q f.elem f.nodeIdx) (q (mesh.partner f).elem (mesh.partner f).nodeIdx)) ^ 2 *
        |facetFluxF mesh s f ⬝ᵥ mesh.facetNormal f| :=
    Finset.sum_nonneg fun f _ ↦
      mul_nonneg (mul_nonneg (mesh.facetWeight_nonneg hP f) (sq_nonneg _)) (abs_nonneg _)
  have hprod := mul_nonneg (by linarith : 0 ≤ β / 2) hint
  linarith

/-- **Theorem 5.3 (General Tracer Variance Conservation)**:
For $\beta = 0$, every conservative scalar tracer variance is conserved exactly
($\mathcal{V}_t = 0$). -/
theorem globalTracerVarianceRate_eq_zero {M P : ℕ} {mesh : ConformingMesh2D M P} {α γ : ℝ}
    {s : SemiDiscreteMoistDGState M P} (hP : 1 ≤ P)
    (hsol : IsSemiDiscreteDGSolution mesh α 0 γ s)
    (q ρqt : Fin M → ScalarField2D P) (qhat : ElementFacet M P → ℝ)
    (heq : IsConservativeScalarTracer mesh s q ρqt qhat)
    (hqhat_int : ∀ f : ElementFacet M P, ¬ mesh.isWall f →
      qhat f = faceAvg (q f.elem f.nodeIdx) (q (mesh.partner f).elem (mesh.partner f).nodeIdx) +
        (0 : ℝ) * faceJump (q f.elem f.nodeIdx) (q (mesh.partner f).elem (mesh.partner f).nodeIdx) *
          Real.sign (facetFluxF mesh s f ⬝ᵥ mesh.facetNormal f)) :
    globalTracerVarianceRate mesh s q ρqt = 0 := by
  rw [globalTracerVarianceRate_eq hP hsol q ρqt qhat heq hqhat_int]; ring

private lemma facetFluxEta_interior {M P : ℕ} (mesh : ConformingMesh2D M P) (β : ℝ)
    (s : SemiDiscreteMoistDGState M P) (f : ElementFacet M P) (hf : ¬ mesh.isWall f) :
    facetFluxEta mesh β s f =
      faceAvg (s.η f.elem f.nodeIdx) (s.η (mesh.partner f).elem (mesh.partner f).nodeIdx) +
        β * faceJump (s.η f.elem f.nodeIdx)
            (s.η (mesh.partner f).elem (mesh.partner f).nodeIdx) *
          Real.sign (facetFluxF mesh s f ⬝ᵥ mesh.facetNormal f) := by
  simp [facetFluxEta_def, facetFluxF_def, numFluxEta_def, hf]

private lemma facetFluxQw_interior {M P : ℕ} (mesh : ConformingMesh2D M P) (β : ℝ)
    (s : SemiDiscreteMoistDGState M P) (f : ElementFacet M P) (hf : ¬ mesh.isWall f) :
    facetFluxQw mesh β s f =
      faceAvg (s.qw f.elem f.nodeIdx) (s.qw (mesh.partner f).elem (mesh.partner f).nodeIdx) +
        β * faceJump (s.qw f.elem f.nodeIdx)
            (s.qw (mesh.partner f).elem (mesh.partner f).nodeIdx) *
          Real.sign (facetFluxF mesh s f ⬝ᵥ mesh.facetNormal f) := by
  simp [facetFluxQw_def, facetFluxF_def, numFluxQw_def, hf]

/-- **Element entropy variance boundary flux identity (Section 5.3, Eq. 71)**:
$$\mathcal{Y}^m_t = -\left\langle \eta, \left(\hat{\eta} - \tfrac{1}{2}\eta\right)
  \hat{\mathbf{F}} \cdot \mathbf{n} \right\rangle_{\partial\Omega^m}.$$ -/
theorem cellEntropyVarianceRate_eq_boundary {M P : ℕ} {mesh : ConformingMesh2D M P} {α β γ : ℝ}
    {s : SemiDiscreteMoistDGState M P} (hP : 1 ≤ P)
    (hsol : IsSemiDiscreteDGSolution mesh α β γ s) (m : Fin M) :
    cellEntropyVarianceRate mesh s m =
      -elemBoundaryFacetSum mesh m (fun side node ↦
        let f : ElementFacet M P := ⟨m, side, node⟩
        s.η m f.nodeIdx * (facetFluxEta mesh β s f - (1 / 2 : ℝ) * s.η m f.nodeIdx) *
          (facetFluxF mesh s f ⬝ᵥ mesh.facetNormal f)) :=
  cellTracerVarianceRate_eq_boundary hP hsol s.η s.ρηt (facetFluxEta mesh β s)
    (eval_dgEntropy hsol) m
/-- **Exact global entropy variance dissipation rate identity (Section 5.3, Eq. 72)**:
$$\mathcal{Y}_t = -\frac{\beta}{2} \sum_{f \notin \Gamma_{\mathrm{wall}}}
  w_f [\![\eta]\!]_f^2 \, |\hat{\mathbf{F}}_f \cdot \mathbf{n}_f|.$$ -/
theorem globalEntropyVarianceRate_eq {M P : ℕ} {mesh : ConformingMesh2D M P} {α β γ : ℝ}
    {s : SemiDiscreteMoistDGState M P} (hP : 1 ≤ P)
    (hsol : IsSemiDiscreteDGSolution mesh α β γ s) :
    globalEntropyVarianceRate mesh s =
      -(β / 2 : ℝ) * ∑ f ∈ Finset.univ.filter (fun f ↦ ¬ mesh.isWall f),
        mesh.facetWeight f *
          (faceJump (s.η f.elem f.nodeIdx)
            (s.η (mesh.partner f).elem (mesh.partner f).nodeIdx)) ^ 2 *
          |facetFluxF mesh s f ⬝ᵥ mesh.facetNormal f| :=
  globalTracerVarianceRate_eq hP hsol s.η s.ρηt (facetFluxEta mesh β s)
    (eval_dgEntropy hsol) (facetFluxEta_interior mesh β s)
/-- **Theorem 5.3 (Entropy Variance Stability)**:
For $\beta \ge 0$, total entropy variance is non-increasing ($\mathcal{Y}_t \le 0$). -/
theorem globalEntropyVarianceRate_nonpos {M P : ℕ} {mesh : ConformingMesh2D M P} {α β γ : ℝ}
    {s : SemiDiscreteMoistDGState M P} (hP : 1 ≤ P) (hβ : 0 ≤ β)
    (hsol : IsSemiDiscreteDGSolution mesh α β γ s) :
    globalEntropyVarianceRate mesh s ≤ 0 :=
  globalTracerVarianceRate_nonpos hP hβ hsol s.η s.ρηt (facetFluxEta mesh β s)
    (eval_dgEntropy hsol) (facetFluxEta_interior mesh β s)
/-- **Theorem 5.3 (Entropy Variance Conservation)**:
For $\beta = 0$, total entropy variance is conserved exactly ($\mathcal{Y}_t = 0$). -/
theorem globalEntropyVarianceRate_eq_zero {M P : ℕ} {mesh : ConformingMesh2D M P} {α γ : ℝ}
    {s : SemiDiscreteMoistDGState M P} (hP : 1 ≤ P)
    (hsol : IsSemiDiscreteDGSolution mesh α 0 γ s) :
    globalEntropyVarianceRate mesh s = 0 :=
  globalTracerVarianceRate_eq_zero hP hsol s.η s.ρηt (facetFluxEta mesh 0 s)
    (eval_dgEntropy hsol) (facetFluxEta_interior mesh 0 s)
/-- **Element water variance boundary flux identity (Section 5.3)**:
$$\mathcal{Z}^m_t = -\left\langle q_w, \left(\hat{q}_w - \tfrac{1}{2}q_w\right)
  \hat{\mathbf{F}} \cdot \mathbf{n} \right\rangle_{\partial\Omega^m}.$$ -/
theorem cellWaterVarianceRate_eq_boundary {M P : ℕ} {mesh : ConformingMesh2D M P} {α β γ : ℝ}
    {s : SemiDiscreteMoistDGState M P} (hP : 1 ≤ P)
    (hsol : IsSemiDiscreteDGSolution mesh α β γ s) (m : Fin M) :
    cellWaterVarianceRate mesh s m =
      -elemBoundaryFacetSum mesh m (fun side node ↦
        let f : ElementFacet M P := ⟨m, side, node⟩
        s.qw m f.nodeIdx * (facetFluxQw mesh β s f - (1 / 2 : ℝ) * s.qw m f.nodeIdx) *
          (facetFluxF mesh s f ⬝ᵥ mesh.facetNormal f)) :=
  cellTracerVarianceRate_eq_boundary hP hsol s.qw s.ρqwt (facetFluxQw mesh β s)
    (eval_dgWater hsol) m
/-- **Exact global water variance dissipation rate identity (Section 5.3)**:
$$\mathcal{Z}_t = -\frac{\beta}{2} \sum_{f \notin \Gamma_{\mathrm{wall}}}
  w_f [\![q_w]\!]_f^2 \, |\hat{\mathbf{F}}_f \cdot \mathbf{n}_f|.$$ -/
theorem globalWaterVarianceRate_eq {M P : ℕ} {mesh : ConformingMesh2D M P} {α β γ : ℝ}
    {s : SemiDiscreteMoistDGState M P} (hP : 1 ≤ P)
    (hsol : IsSemiDiscreteDGSolution mesh α β γ s) :
    globalWaterVarianceRate mesh s =
      -(β / 2 : ℝ) * ∑ f ∈ Finset.univ.filter (fun f ↦ ¬ mesh.isWall f),
        mesh.facetWeight f *
          (faceJump (s.qw f.elem f.nodeIdx)
            (s.qw (mesh.partner f).elem (mesh.partner f).nodeIdx)) ^ 2 *
          |facetFluxF mesh s f ⬝ᵥ mesh.facetNormal f| :=
  globalTracerVarianceRate_eq hP hsol s.qw s.ρqwt (facetFluxQw mesh β s)
    (eval_dgWater hsol) (facetFluxQw_interior mesh β s)
/-- **Theorem 5.3 (Water Variance Stability)**:
For $\beta \ge 0$, total water variance is non-increasing ($\mathcal{Z}_t \le 0$). -/
theorem globalWaterVarianceRate_nonpos {M P : ℕ} {mesh : ConformingMesh2D M P} {α β γ : ℝ}
    {s : SemiDiscreteMoistDGState M P} (hP : 1 ≤ P) (hβ : 0 ≤ β)
    (hsol : IsSemiDiscreteDGSolution mesh α β γ s) :
    globalWaterVarianceRate mesh s ≤ 0 :=
  globalTracerVarianceRate_nonpos hP hβ hsol s.qw s.ρqwt (facetFluxQw mesh β s)
    (eval_dgWater hsol) (facetFluxQw_interior mesh β s)
/-- **Theorem 5.3 (Water Variance Conservation)**:
For $\beta = 0$, total water variance is conserved exactly ($\mathcal{Z}_t = 0$). -/
theorem globalWaterVarianceRate_eq_zero {M P : ℕ} {mesh : ConformingMesh2D M P} {α γ : ℝ}
    {s : SemiDiscreteMoistDGState M P} (hP : 1 ≤ P)
    (hsol : IsSemiDiscreteDGSolution mesh α 0 γ s) :
    globalWaterVarianceRate mesh s = 0 :=
  globalTracerVarianceRate_eq_zero hP hsol s.qw s.ρqwt (facetFluxQw mesh 0 s)
    (eval_dgWater hsol) (facetFluxQw_interior mesh 0 s)
end TracerVarianceStability

/-! ### 6. Concrete Non-Vacuity & Strict Dissipation Witness (`M = 2, P = 1`) -/

/-- Unit square $[0, 1]^2$ represented as a degree-1 curvilinear GLL element with $J = 1/4$. -/
noncomputable def unitSquareElem1 : CurvilinearElement2D 1 := {
  g1 := fun _ ↦ ![1 / 2, 0], g2 := fun _ ↦ ![0, 1 / 2]
  gContra1 := fun _ ↦ ![2, 0], gContra2 := fun _ ↦ ![0, 2]
  jac := fun _ ↦ 1 / 4, hjac := fun _ ↦ by norm_num
  normalLeft := fun _ ↦ ![-1, 0], normalRight := fun _ ↦ ![1, 0]
  normalBottom := fun _ ↦ ![0, -1], normalTop := fun _ ↦ ![0, 1]
  edgeScaleLeft := fun _ ↦ 1 / 2, edgeScaleRight := fun _ ↦ 1 / 2
  edgeScaleBottom := fun _ ↦ 1 / 2, edgeScaleTop := fun _ ↦ 1 / 2
  hedgeScaleLeft := fun _ ↦ by norm_num, hedgeScaleRight := fun _ ↦ by norm_num
  hedgeScaleBottom := fun _ ↦ by norm_num, hedgeScaleTop := fun _ ↦ by norm_num
  metric_left := fun _ ↦ by ext i; fin_cases i <;> norm_num
  metric_right := fun _ ↦ by ext i; fin_cases i <;> norm_num
  metric_bottom := fun _ ↦ by ext i; fin_cases i <;> norm_num
  metric_top := fun _ ↦ by ext i; fin_cases i <;> norm_num }

/-- Concrete 2-element, degree-1 rectangular conforming mesh on $[0, 2] \times [0, 1]$ composed
of $[0, 1] \times [0, 1]$ (element `0`) and $[1, 2] \times [0, 1]$ (element `1`), with an interior
interface along $x = 1$ and no-flux walls along the outer rectangle boundary. -/
noncomputable def twoElemRectMesh1 : ConformingMesh2D 2 1 where
  elements _ := unitSquareElem1
  isWall f := ¬ ((f.elem = 0 ∧ f.side = .right) ∨ (f.elem = 1 ∧ f.side = .left))
  decidableIsWall f :=
    inferInstanceAs (Decidable (¬ ((f.elem = 0 ∧ f.side = .right) ∨ (f.elem = 1 ∧ f.side = .left))))
  partner f :=
    if f.elem = 0 ∧ f.side = .right then ⟨1, .left, f.node⟩
    else if f.elem = 1 ∧ f.side = .left then ⟨0, .right, f.node⟩
    else f
  partner_involutive := fun ⟨e, s, k⟩ hf ↦ by fin_cases e <;> cases s <;> simp_all
  partner_ne := fun ⟨e, s, k⟩ hf ↦ by fin_cases e <;> cases s <;> simp_all
  partner_not_wall := fun ⟨e, s, k⟩ hf ↦ by fin_cases e <;> cases s <;> simp_all
  partner_weight := fun ⟨e, s, k⟩ hf ↦ by
    fin_cases e <;> cases s <;> simp_all [sideScale_def, unitSquareElem1]
  partner_normal := fun ⟨e, s, k⟩ hf ↦ by
    fin_cases e <;> cases s <;> simp_all [sideNormal_def, unitSquareElem1]

/-- Diagonal GLL element mass-matrix entry $w_i w_j J_{i j}$ at node `(i, j)`. -/
noncomputable def elemMassWeight {P : ℕ} (el : CurvilinearElement2D P)
    (ij : Fin (P + 1) × Fin (P + 1)) : ℝ :=
  gllRefWeights P ij.1 * gllRefWeights P ij.2 * el.jac ij
private lemma elemMassWeight_ne_zero {P : ℕ} (hP : 1 ≤ P) (el : CurvilinearElement2D P)
    (ij : Fin (P + 1) × Fin (P + 1)) : elemMassWeight el ij ≠ 0 :=
  ne_of_gt (mul_pos (mul_pos (gllRefWeights_pos hP ij.1) (gllRefWeights_pos hP ij.2)) (el.hjac ij))

/-- Assembled nodal boundary-flux vector for scalar test functions on element `m`. -/
noncomputable def nodalBoundaryScalar {M P : ℕ} (mesh : ConformingMesh2D M P) (m : Fin M)
    (B : EdgeSide → Fin (P + 1) → ℝ) (ij : Fin (P + 1) × Fin (P + 1)) : ℝ :=
  ∑ side : EdgeSide, ∑ node : Fin (P + 1),
    if (ElementFacet.nodeIdx ⟨m, side, node⟩) = ij then
      mesh.facetWeight ⟨m, side, node⟩ * B side node else 0
private lemma elemBoundaryFacetSum_eq_nodalScalar {M P : ℕ} (mesh : ConformingMesh2D M P)
    (m : Fin M) (ϕ : ScalarField2D P) (B : EdgeSide → Fin (P + 1) → ℝ) :
    elemBoundaryFacetSum mesh m (fun side node ↦
      ϕ (ElementFacet.nodeIdx ⟨m, side, node⟩) * B side node) =
    ∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ϕ (i, j) * nodalBoundaryScalar mesh m B (i, j) := by
  symm
  rw [elemBoundaryFacetSum_def, ← Fintype.sum_prod_type (f := fun ij : Fin (P + 1) × Fin (P + 1) ↦
    ϕ ij * nodalBoundaryScalar mesh m B ij)]
  simp only [nodalBoundaryScalar, Finset.mul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun side _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun node _ ↦ ?_
  have hpair : (∑ ij : Fin (P + 1) × Fin (P + 1), ϕ ij *
      if (ElementFacet.nodeIdx ⟨m, side, node⟩) = ij then
        mesh.facetWeight ⟨m, side, node⟩ * B side node else 0) =
    ∑ ij : Fin (P + 1) × Fin (P + 1), if ij = ElementFacet.nodeIdx ⟨m, side, node⟩ then
      ϕ ij * (mesh.facetWeight ⟨m, side, node⟩ * B side node) else 0 :=
    Finset.sum_congr rfl fun ij _ ↦ by
      by_cases hij : ij = ElementFacet.nodeIdx ⟨m, side, node⟩
      · subst hij; simp
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hij),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hij), mul_zero]
  rw [hpair, Finset.sum_ite_eq' Finset.univ (ElementFacet.nodeIdx ⟨m, side, node⟩)]
  simp only [Finset.mem_univ, ↓reduceIte]; ring

/-- Assembled nodal boundary-flux vector for vector test functions on element `m`. -/
noncomputable def nodalBoundaryVec {M P : ℕ} (mesh : ConformingMesh2D M P) (m : Fin M)
    (B : EdgeSide → Fin (P + 1) → ℝ) (ij : Fin (P + 1) × Fin (P + 1)) : Fin 2 → ℝ :=
  ∑ side : EdgeSide, ∑ node : Fin (P + 1),
    if (ElementFacet.nodeIdx ⟨m, side, node⟩) = ij then
      (mesh.facetWeight ⟨m, side, node⟩ * B side node) • mesh.facetNormal ⟨m, side, node⟩ else 0
private lemma elemBoundaryFacetSum_eq_nodalVec {M P : ℕ} (mesh : ConformingMesh2D M P)
    (m : Fin M) (w : VectorField2D P) (B : EdgeSide → Fin (P + 1) → ℝ) :
    elemBoundaryFacetSum mesh m (fun side node ↦
      (w (ElementFacet.nodeIdx ⟨m, side, node⟩) ⬝ᵥ mesh.facetNormal ⟨m, side, node⟩) *
        B side node) =
    ∑ i : Fin (P + 1), ∑ j : Fin (P + 1), w (i, j) ⬝ᵥ nodalBoundaryVec mesh m B (i, j) := by
  symm
  rw [elemBoundaryFacetSum_def, ← Fintype.sum_prod_type (f := fun ij : Fin (P + 1) × Fin (P + 1) ↦
    w ij ⬝ᵥ nodalBoundaryVec mesh m B ij)]
  simp only [nodalBoundaryVec, dotProduct_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun side _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun node _ ↦ ?_
  have hpair : (∑ ij : Fin (P + 1) × Fin (P + 1), w ij ⬝ᵥ
      if (ElementFacet.nodeIdx ⟨m, side, node⟩) = ij then
        (mesh.facetWeight ⟨m, side, node⟩ * B side node) • mesh.facetNormal ⟨m, side, node⟩
      else 0) =
    ∑ ij : Fin (P + 1) × Fin (P + 1), if ij = ElementFacet.nodeIdx ⟨m, side, node⟩ then
      mesh.facetWeight ⟨m, side, node⟩ * ((w ij ⬝ᵥ mesh.facetNormal ⟨m, side, node⟩) * B side node)
    else 0 :=
    Finset.sum_congr rfl fun ij _ ↦ by
      by_cases hij : ij = ElementFacet.nodeIdx ⟨m, side, node⟩
      · subst hij; simp only [↓reduceIte, dotProduct_smul, smul_eq_mul]; ring
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hij),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hij), dotProduct_zero]
  rw [hpair, Finset.sum_ite_eq' Finset.univ (ElementFacet.nodeIdx ⟨m, side, node⟩)]; simp

private lemma solve_scalar_dg_eq {M P : ℕ} (hP : 1 ≤ P) (mesh : ConformingMesh2D M P) (m : Fin M)
    (R u : ScalarField2D P) (B : EdgeSide → Fin (P + 1) → ℝ)
    (hu : ∀ ij, u ij = -(R ij + (elemMassWeight (mesh.elements m) ij)⁻¹ *
      nodalBoundaryScalar mesh m B ij)) (ϕ : ScalarField2D P) :
    elemInner (mesh.elements m) ϕ u + elemInner (mesh.elements m) ϕ R +
      elemBoundaryFacetSum mesh m (fun side node ↦
        ϕ (ElementFacet.nodeIdx ⟨m, side, node⟩) * B side node) = 0 := by
  rw [elemBoundaryFacetSum_eq_nodalScalar]
  simp only [elemInner_def, hu, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  have hcancel := mul_inv_cancel₀ (elemMassWeight_ne_zero hP (mesh.elements m) (i, j))
  change elemMassWeight (mesh.elements m) (i, j) * ϕ (i, j) *
      -(R (i, j) + (elemMassWeight (mesh.elements m) (i, j))⁻¹ *
        nodalBoundaryScalar mesh m B (i, j)) +
    elemMassWeight (mesh.elements m) (i, j) * ϕ (i, j) * R (i, j) +
    ϕ (i, j) * nodalBoundaryScalar mesh m B (i, j) = 0
  linear_combination -ϕ (i, j) * nodalBoundaryScalar mesh m B (i, j) * hcancel

private lemma solve_vec_dg_eq {M P : ℕ} (hP : 1 ≤ P) (mesh : ConformingMesh2D M P) (m : Fin M)
    (R u : VectorField2D P) (B₁ B₂ B₃ : EdgeSide → Fin (P + 1) → ℝ)
    (hu : ∀ ij, u ij = -(R ij + (elemMassWeight (mesh.elements m) ij)⁻¹ •
      nodalBoundaryVec mesh m (fun side node ↦ B₁ side node + B₂ side node + B₃ side node) ij))
    (w : VectorField2D P) :
    elemVecInner (mesh.elements m) w u + elemVecInner (mesh.elements m) w R +
      elemBoundaryFacetSum mesh m (fun side node ↦
        (w (ElementFacet.nodeIdx ⟨m, side, node⟩) ⬝ᵥ mesh.facetNormal ⟨m, side, node⟩) *
          B₁ side node) +
      elemBoundaryFacetSum mesh m (fun side node ↦
        (w (ElementFacet.nodeIdx ⟨m, side, node⟩) ⬝ᵥ mesh.facetNormal ⟨m, side, node⟩) *
          B₂ side node) +
      elemBoundaryFacetSum mesh m (fun side node ↦
        (w (ElementFacet.nodeIdx ⟨m, side, node⟩) ⬝ᵥ mesh.facetNormal ⟨m, side, node⟩) *
          B₃ side node) = 0 := by
  rw [elemBoundaryFacetSum_eq_nodalVec, elemBoundaryFacetSum_eq_nodalVec,
    elemBoundaryFacetSum_eq_nodalVec]
  simp only [elemVecInner_def, hu, dotProduct_neg, dotProduct_add, dotProduct_smul, smul_eq_mul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  have hcancel := mul_inv_cancel₀ (elemMassWeight_ne_zero hP (mesh.elements m) (i, j))
  have hvec : nodalBoundaryVec mesh m (fun side node ↦ B₁ side node + B₂ side node + B₃ side node)
      (i, j) = nodalBoundaryVec mesh m B₁ (i, j) + nodalBoundaryVec mesh m B₂ (i, j) +
        nodalBoundaryVec mesh m B₃ (i, j) := by
    simp only [nodalBoundaryVec, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun side _ ↦ Finset.sum_congr rfl fun node _ ↦ ?_
    split_ifs with h
    · simp only [mul_add, add_smul]
    · ext d; simp
  rw [hvec, dotProduct_add, dotProduct_add]
  change elemMassWeight (mesh.elements m) (i, j) *
      -(w (i, j) ⬝ᵥ R (i, j) + (elemMassWeight (mesh.elements m) (i, j))⁻¹ *
        (w (i, j) ⬝ᵥ nodalBoundaryVec mesh m B₁ (i, j) +
          w (i, j) ⬝ᵥ nodalBoundaryVec mesh m B₂ (i, j) +
          w (i, j) ⬝ᵥ nodalBoundaryVec mesh m B₃ (i, j))) +
    elemMassWeight (mesh.elements m) (i, j) * (w (i, j) ⬝ᵥ R (i, j)) +
    w (i, j) ⬝ᵥ nodalBoundaryVec mesh m B₁ (i, j) +
    w (i, j) ⬝ᵥ nodalBoundaryVec mesh m B₂ (i, j) +
    w (i, j) ⬝ᵥ nodalBoundaryVec mesh m B₃ (i, j) = 0
  linear_combination -(w (i, j) ⬝ᵥ nodalBoundaryVec mesh m B₁ (i, j) +
    w (i, j) ⬝ᵥ nodalBoundaryVec mesh m B₂ (i, j) +
    w (i, j) ⬝ᵥ nodalBoundaryVec mesh m B₃ (i, j)) * hcancel

/-- Piecewise-constant prognostic base fields for the 2-element jump witness (`vt = ρt = 0`). -/
noncomputable def jumpBaseState : SemiDiscreteMoistDGState 2 1 := {
  v := fun m _ ↦ if m = 0 then ![2, 0] else ![0, 0]
  ρ := fun _ _ ↦ 1, η := fun m _ ↦ if m = 0 then 1 else 0
  qw := fun m _ ↦ if m = 0 then (1 / 2 : ℝ) else 0
  F := fun m _ ↦ (1 : ℝ) • (if m = 0 then ![2, 0] else ![0, 0])
  G := fun _ _ ↦ 0, T := fun _ _ ↦ 1, μw := fun _ _ ↦ 1, fCoriolis := fun _ _ ↦ 0
  ω := fun _ _ ↦ 0, vt := fun _ _ ↦ 0, ρt := fun _ _ ↦ 0, ρηt := fun _ _ ↦ 0
  ρqwt := fun _ _ ↦ 0, hF := fun _ _ ↦ rfl }
/-- Discrete vorticity field solved from Eq. (56) for `jumpBaseState`. -/
noncomputable def jumpVort (m : Fin 2) (ij : Fin 2 × Fin 2) : ℝ :=
  let el := twoElemRectMesh1.elements m
  discreteCurl el (jumpBaseState.v m) ij + jumpBaseState.fCoriolis m ij +
    (elemMassWeight el ij)⁻¹ * nodalBoundaryScalar twoElemRectMesh1 m (fun side node ↦
      let fc : ElementFacet 2 1 := ⟨m, side, node⟩
      (facetFluxV twoElemRectMesh1 jumpBaseState fc - jumpBaseState.v m fc.nodeIdx) ⬝ᵥ
        twoElemRectMesh1.facetTangent fc) ij
/-- Volume residual of the velocity equation (Eq. 52) for `jumpBaseState`. -/
noncomputable def jumpVelVol (m : Fin 2) (ij : Fin 2 × Fin 2) : Fin 2 → ℝ :=
  let el := twoElemRectMesh1.elements m
  jumpVort m ij • perp2D (jumpBaseState.v m ij) + discreteGrad el (jumpBaseState.G m) ij +
    (1 / 2 : ℝ) • (jumpBaseState.qw m ij • discreteGrad el (jumpBaseState.μw m) ij +
      discreteGrad el (fun kl ↦ jumpBaseState.μw m kl * jumpBaseState.qw m kl) ij -
      jumpBaseState.μw m ij • discreteGrad el (jumpBaseState.qw m) ij) +
    (1 / 2 : ℝ) • (jumpBaseState.η m ij • discreteGrad el (jumpBaseState.T m) ij +
      discreteGrad el (fun kl ↦ jumpBaseState.T m kl * jumpBaseState.η m kl) ij -
      jumpBaseState.T m ij • discreteGrad el (jumpBaseState.η m) ij)
/-- Volume residual of a scalar tracer equation (Eqs. 54–55) for `jumpBaseState`. -/
noncomputable def jumpTracerVol (q : Fin 2 → ScalarField2D 1) (m : Fin 2)
    (ij : Fin 2 × Fin 2) : ℝ :=
  let el := twoElemRectMesh1.elements m
  (1 / 2 : ℝ) * (q m ij * discreteDiv el (jumpBaseState.F m) ij +
    (jumpBaseState.F m ij ⬝ᵥ discreteGrad el (q m) ij) +
    discreteDiv el (fun kl ↦ q m kl • jumpBaseState.F m kl) ij)
/-- First boundary jump coefficient $\hat{G} - G$ in Eq. (52) for `jumpBaseState`. -/
noncomputable def jumpVelB1 (α γ : ℝ) (m : Fin 2) (side : EdgeSide) (node : Fin 2) : ℝ :=
  facetFluxG twoElemRectMesh1 α γ jumpBaseState ⟨m, side, node⟩ -
    jumpBaseState.G m (ElementFacet.nodeIdx ⟨m, side, node⟩)
/-- Second boundary jump coefficient $\hat{q}_w (\hat{\mu}_w - \mu_w)$ in Eq. (52). -/
noncomputable def jumpVelB2 (β : ℝ) (m : Fin 2) (side : EdgeSide) (node : Fin 2) : ℝ :=
  facetFluxQw twoElemRectMesh1 β jumpBaseState ⟨m, side, node⟩ *
    (facetFluxMuw twoElemRectMesh1 jumpBaseState ⟨m, side, node⟩ -
      jumpBaseState.μw m (ElementFacet.nodeIdx ⟨m, side, node⟩))
/-- Third boundary jump coefficient $\hat{\eta} (\hat{T} - T)$ in Eq. (52). -/
noncomputable def jumpVelB3 (β : ℝ) (m : Fin 2) (side : EdgeSide) (node : Fin 2) : ℝ :=
  facetFluxEta twoElemRectMesh1 β jumpBaseState ⟨m, side, node⟩ *
    (facetFluxT twoElemRectMesh1 jumpBaseState ⟨m, side, node⟩ -
      jumpBaseState.T m (ElementFacet.nodeIdx ⟨m, side, node⟩))
/-- Normal mass-flux jump $(\hat{\mathbf{F}} - \mathbf{F}) \cdot \mathbf{n}$ in Eq. (53). -/
noncomputable def jumpMassB (m : Fin 2) (side : EdgeSide) (node : Fin 2) : ℝ :=
  (facetFluxF twoElemRectMesh1 jumpBaseState ⟨m, side, node⟩ -
    jumpBaseState.F m (ElementFacet.nodeIdx ⟨m, side, node⟩)) ⬝ᵥ
    twoElemRectMesh1.facetNormal ⟨m, side, node⟩
/-- Normal tracer-flux jump $(\hat{q}\hat{\mathbf{F}} - q\mathbf{F}) \cdot \mathbf{n}$. -/
noncomputable def jumpTracerB (q : Fin 2 → ScalarField2D 1)
    (qhat : ElementFacet 2 1 → ℝ) (m : Fin 2) (side : EdgeSide) (node : Fin 2) : ℝ :=
  (qhat ⟨m, side, node⟩ • facetFluxF twoElemRectMesh1 jumpBaseState ⟨m, side, node⟩ -
    q m (ElementFacet.nodeIdx ⟨m, side, node⟩) •
      jumpBaseState.F m (ElementFacet.nodeIdx ⟨m, side, node⟩)) ⬝ᵥ
    twoElemRectMesh1.facetNormal ⟨m, side, node⟩

/-- Concrete semi-discrete state on `twoElemRectMesh1` with uniform density $\rho = 1$,
piecewise-constant jump in velocity ($(2, 0)$ vs $(0, 0)$), specific entropy ($1$ vs $0$), and
water mass fraction ($1/2$ vs $0$), and time derivatives / vorticity solved directly from the
semi-discrete DG-SEM residual equations. -/
noncomputable def twoElemJumpState (α β γ : ℝ) : SemiDiscreteMoistDGState 2 1 := {
  v := jumpBaseState.v, ρ := jumpBaseState.ρ, η := jumpBaseState.η, qw := jumpBaseState.qw
  F := jumpBaseState.F, G := jumpBaseState.G, T := jumpBaseState.T, μw := jumpBaseState.μw
  fCoriolis := jumpBaseState.fCoriolis, ω := jumpVort, hF := fun _ _ ↦ rfl
  vt := fun m ij ↦ -(jumpVelVol m ij + (elemMassWeight (twoElemRectMesh1.elements m) ij)⁻¹ •
    nodalBoundaryVec twoElemRectMesh1 m (fun s n ↦
      jumpVelB1 α γ m s n + jumpVelB2 β m s n + jumpVelB3 β m s n) ij)
  ρt := fun m ij ↦ -(discreteDiv (twoElemRectMesh1.elements m) (jumpBaseState.F m) ij +
    (elemMassWeight (twoElemRectMesh1.elements m) ij)⁻¹ *
      nodalBoundaryScalar twoElemRectMesh1 m (jumpMassB m) ij)
  ρηt := fun m ij ↦ -(jumpTracerVol jumpBaseState.η m ij +
    (elemMassWeight (twoElemRectMesh1.elements m) ij)⁻¹ *
      nodalBoundaryScalar twoElemRectMesh1 m
        (jumpTracerB jumpBaseState.η (facetFluxEta twoElemRectMesh1 β jumpBaseState) m) ij)
  ρqwt := fun m ij ↦ -(jumpTracerVol jumpBaseState.qw m ij +
    (elemMassWeight (twoElemRectMesh1.elements m) ij)⁻¹ *
      nodalBoundaryScalar twoElemRectMesh1 m
        (jumpTracerB jumpBaseState.qw (facetFluxQw twoElemRectMesh1 β jumpBaseState) m) ij) }

/-- `twoElemJumpState α β γ` is an exact semi-discrete DG-SEM solution on `twoElemRectMesh1`
for all stabilization parameters `(α, β, γ)`. -/
theorem twoElemJumpState_isSolution (α β γ : ℝ) :
    IsSemiDiscreteDGSolution twoElemRectMesh1 α β γ (twoElemJumpState α β γ) := by
  have hP : (1 : ℕ) ≤ 1 := le_rfl
  have hff : facetFluxF twoElemRectMesh1 (twoElemJumpState α β γ) =
      facetFluxF twoElemRectMesh1 jumpBaseState := rfl
  have hfg : facetFluxG twoElemRectMesh1 α γ (twoElemJumpState α β γ) =
      facetFluxG twoElemRectMesh1 α γ jumpBaseState := funext fun f ↦ by
    simp [facetFluxG_def, twoElemJumpState, wallFluxG_def, numFluxG_def, faceAvg_def, faceJump_def]
  have hfqw : facetFluxQw twoElemRectMesh1 β (twoElemJumpState α β γ) =
      facetFluxQw twoElemRectMesh1 β jumpBaseState := funext fun f ↦ by
    simp [facetFluxQw_def, twoElemJumpState, numFluxQw_def, faceAvg_def, faceJump_def, numFluxF_def]
  have hfeta : facetFluxEta twoElemRectMesh1 β (twoElemJumpState α β γ) =
      facetFluxEta twoElemRectMesh1 β jumpBaseState := funext fun f ↦ by
    simp [facetFluxEta_def, twoElemJumpState, numFluxEta_def, faceAvg_def, faceJump_def,
      numFluxF_def]
  have hft : facetFluxT twoElemRectMesh1 (twoElemJumpState α β γ) =
      facetFluxT twoElemRectMesh1 jumpBaseState := funext fun f ↦ by
    simp [facetFluxT_def, twoElemJumpState, wallFluxT_def, numFluxT_def]
  have hfmuw : facetFluxMuw twoElemRectMesh1 (twoElemJumpState α β γ) =
      facetFluxMuw twoElemRectMesh1 jumpBaseState := funext fun f ↦ by
    simp [facetFluxMuw_def, twoElemJumpState, wallFluxMuw_def, numFluxMuw_def]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro m w
    have h := solve_vec_dg_eq hP twoElemRectMesh1 m (jumpVelVol m) ((twoElemJumpState α β γ).vt m)
      (jumpVelB1 α γ m) (jumpVelB2 β m) (jumpVelB3 β m) (fun _ ↦ rfl) w
    rw [hfg, hfqw, hfeta, hft, hfmuw, ← h]
    simp only [twoElemJumpState, jumpVelVol, jumpVelB1, jumpVelB2, jumpVelB3,
      elemVecInner_def, dotProduct_add, mul_add, mul_sub, Finset.sum_add_distrib]; ring
  · exact fun m ↦ solve_scalar_dg_eq hP twoElemRectMesh1 m
      (discreteDiv (twoElemRectMesh1.elements m) (jumpBaseState.F m))
      ((twoElemJumpState α β γ).ρt m) (jumpMassB m) (fun _ ↦ rfl)
  · intro m ϕ; rw [hfeta, hff]
    have h := solve_scalar_dg_eq hP twoElemRectMesh1 m (fun ij ↦ jumpTracerVol jumpBaseState.η m ij)
      ((twoElemJumpState α β γ).ρηt m)
      (jumpTracerB jumpBaseState.η (facetFluxEta twoElemRectMesh1 β jumpBaseState) m)
      (fun _ ↦ rfl) ϕ
    simpa only [twoElemJumpState, jumpTracerB, jumpTracerVol] using h
  · intro m ϕ; rw [hfqw, hff]
    have h := solve_scalar_dg_eq hP twoElemRectMesh1 m
      (fun ij ↦ jumpTracerVol jumpBaseState.qw m ij)
      ((twoElemJumpState α β γ).ρqwt m)
      (jumpTracerB jumpBaseState.qw (facetFluxQw twoElemRectMesh1 β jumpBaseState) m)
      (fun _ ↦ rfl) ϕ
    simpa only [twoElemJumpState, jumpTracerB, jumpTracerVol] using h
  · intro m ϕ
    have h := solve_scalar_dg_eq hP twoElemRectMesh1 m
      (fun ij ↦ -(discreteCurl (twoElemRectMesh1.elements m) (jumpBaseState.v m) ij +
        jumpBaseState.fCoriolis m ij)) ((twoElemJumpState α β γ).ω m)
      (fun side node ↦ -((facetFluxV twoElemRectMesh1 jumpBaseState ⟨m, side, node⟩ -
        jumpBaseState.v m (ElementFacet.nodeIdx ⟨m, side, node⟩)) ⬝ᵥ
          twoElemRectMesh1.facetTangent ⟨m, side, node⟩))
      (fun ij ↦ by
        dsimp only [twoElemJumpState, jumpVort, nodalBoundaryScalar]
        have hneg : ∀ (P : Prop) [Decidable P] (a : ℝ), (if P then -a else 0) =
            -(if P then a else 0) := fun P _ a ↦ by split_ifs <;> ring
        simp only [mul_neg, hneg, Finset.sum_neg_distrib]; ring) ϕ
    have hfv : facetFluxV twoElemRectMesh1 (twoElemJumpState α β γ) =
        facetFluxV twoElemRectMesh1 jumpBaseState := by
      funext f; simp [facetFluxV_def, twoElemJumpState, wallFluxV_def, numFluxV_def]
    rw [hfv]; dsimp only [twoElemJumpState] at h ⊢
    simp only [elemInner_def, elemBoundaryFacetSum_def, mul_add, mul_neg,
      Finset.sum_add_distrib, Finset.sum_neg_distrib] at h ⊢; linarith

/-- When $\alpha = \beta = \gamma = 0$, `twoElemJumpState 0 0 0` simultaneously conserves all six
global semi-discrete invariants (mass, entropy, water, energy, entropy variance, water variance). -/
theorem twoElemJumpState_conservation :
    globalMassRate twoElemRectMesh1 (twoElemJumpState 0 0 0) = 0 ∧
      globalEntropyRate twoElemRectMesh1 (twoElemJumpState 0 0 0) = 0 ∧
      globalWaterRate twoElemRectMesh1 (twoElemJumpState 0 0 0) = 0 ∧
      globalEnergyRate twoElemRectMesh1 (twoElemJumpState 0 0 0) = 0 ∧
      globalEntropyVarianceRate twoElemRectMesh1 (twoElemJumpState 0 0 0) = 0 ∧
      globalWaterVarianceRate twoElemRectMesh1 (twoElemJumpState 0 0 0) = 0 := by
  have hP : (1 : ℕ) ≤ 1 := le_rfl; have hsol := twoElemJumpState_isSolution 0 0 0
  exact ⟨globalMassRate_eq_zero hP hsol, globalEntropyRate_eq_zero hP hsol,
    globalWaterRate_eq_zero hP hsol, globalEnergyRate_eq_zero hP hsol,
    globalEntropyVarianceRate_eq_zero hP hsol, globalWaterVarianceRate_eq_zero hP hsol⟩

private lemma twoElem_edgeWeight_sum :
    gllRefWeights 1 0 * (1 / 2 : ℝ) + gllRefWeights 1 1 * (1 / 2 : ℝ) = 1 := by
  have hw := sum_gllRefWeights (le_rfl : (1 : ℕ) ≤ 1); rw [Fin.sum_univ_two] at hw; linarith

private lemma twoElem_facetWeight (f : ElementFacet 2 1) :
    twoElemRectMesh1.facetWeight f = gllRefWeights 1 f.node * (1 / 2 : ℝ) := by
  rcases f with ⟨e, s, k⟩
  simp only [facetWeight_def, twoElemRectMesh1, sideScale_def, unitSquareElem1]; cases s <;> rfl

private lemma twoElem_sum_wall (g : ElementFacet 2 1 → ℝ) :
    ∑ f ∈ Finset.univ.filter twoElemRectMesh1.isWall, g f =
      ∑ k : Fin 2, (g ⟨0, .left, k⟩ + g ⟨0, .bottom, k⟩ + g ⟨0, .top, k⟩ +
        g ⟨1, .right, k⟩ + g ⟨1, .bottom, k⟩ + g ⟨1, .top, k⟩) := by
  rw [Finset.sum_filter, ← (ElementFacet.equivProd 2 1).symm.sum_comp,
    Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [Fintype.sum_prod_type, sum_edgeSide, equivProd_symm_apply, twoElemRectMesh1,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; simp; ring

private lemma twoElem_sum_interior (g : ElementFacet 2 1 → ℝ) :
    ∑ f ∈ Finset.univ.filter (fun f ↦ ¬ twoElemRectMesh1.isWall f), g f =
      ∑ k : Fin 2, (g ⟨0, .right, k⟩ + g ⟨1, .left, k⟩) := by
  rw [Finset.sum_filter, ← (ElementFacet.equivProd 2 1).symm.sum_comp,
    Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [Fintype.sum_prod_type, sum_edgeSide, equivProd_symm_apply, twoElemRectMesh1,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; simp

/-- When $\alpha > 0$, $\beta > 0$, and $\gamma > 0$, `twoElemJumpState α β γ` exhibits strict
dissipation of total energy, entropy variance, and water variance. -/
theorem twoElemJumpState_strict_dissipation {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) :
    globalEnergyRate twoElemRectMesh1 (twoElemJumpState α β γ) < 0 ∧
      globalEntropyVarianceRate twoElemRectMesh1 (twoElemJumpState α β γ) < 0 ∧
      globalWaterVarianceRate twoElemRectMesh1 (twoElemJumpState α β γ) < 0 := by
  have hP : (1 : ℕ) ≤ 1 := le_rfl; have hsol := twoElemJumpState_isSolution α β γ
  have hw := twoElem_edgeWeight_sum
  have hwall_sum : (∑ f ∈ Finset.univ.filter twoElemRectMesh1.isWall,
      twoElemRectMesh1.facetWeight f *
        ((twoElemJumpState α β γ).F f.elem f.nodeIdx ⬝ᵥ twoElemRectMesh1.facetNormal f) ^ 2) =
      4 := by
    rw [twoElem_sum_wall, Fin.sum_univ_two]; simp_rw [twoElem_facetWeight]
    simp only [twoElemRectMesh1, twoElemJumpState, facetNormal_def, sideNormal_def, nodeIdx_def,
      dotProduct, Fin.sum_univ_two, Fin.isValue]
    dsimp only [jumpBaseState, unitSquareElem1]
    generalize gllRefWeights 1 0 = w0, gllRefWeights 1 1 = w1 at hw ⊢; norm_num; linarith
  have hint_energy_sum : (∑ f ∈ Finset.univ.filter (fun f ↦ ¬ twoElemRectMesh1.isWall f),
      twoElemRectMesh1.facetWeight f * (faceJump ((twoElemJumpState α β γ).F f.elem f.nodeIdx)
        ((twoElemJumpState α β γ).F (twoElemRectMesh1.partner f).elem
          (twoElemRectMesh1.partner f).nodeIdx) ⬝ᵥ twoElemRectMesh1.facetNormal f) ^ 2) = 8 := by
    rw [twoElem_sum_interior, Fin.sum_univ_two]; simp_rw [twoElem_facetWeight]
    simp only [twoElemRectMesh1, twoElemJumpState, facetNormal_def, sideNormal_def, nodeIdx_def,
      faceJump_def, dotProduct, Fin.sum_univ_two, Fin.isValue]
    dsimp only [jumpBaseState, unitSquareElem1]
    generalize gllRefWeights 1 0 = w0, gllRefWeights 1 1 = w1 at hw ⊢; norm_num; linarith
  have hflux_int : ∀ (e : Fin 2) (s : EdgeSide) (k : Fin 2),
      ¬ twoElemRectMesh1.isWall ⟨e, s, k⟩ →
      |facetFluxF twoElemRectMesh1 (twoElemJumpState α β γ) ⟨e, s, k⟩ ⬝ᵥ
        twoElemRectMesh1.facetNormal ⟨e, s, k⟩| = 1 := fun e s k hf ↦ by
    fin_cases e <;> cases s <;> simp_all [twoElemRectMesh1, twoElemJumpState, jumpBaseState,
      unitSquareElem1, facetFluxF_def, numFluxF_def, faceAvg_def, facetNormal_def,
      sideNormal_def, nodeIdx_def, dotProduct, Fin.sum_univ_two, Fin.isValue]
  have hint_scalar : ∀ (q : Fin 2 → ScalarField2D 1) (c0 c1 : ℝ),
      (∀ m ij, q m ij = if m = 0 then c0 else c1) →
      (∑ f ∈ Finset.univ.filter (fun f ↦ ¬ twoElemRectMesh1.isWall f),
        twoElemRectMesh1.facetWeight f * (faceJump (q f.elem f.nodeIdx)
          (q (twoElemRectMesh1.partner f).elem (twoElemRectMesh1.partner f).nodeIdx)) ^ 2 *
          |facetFluxF twoElemRectMesh1 (twoElemJumpState α β γ) f ⬝ᵥ
            twoElemRectMesh1.facetNormal f|) = 2 * (c0 - c1) ^ 2 := fun q c0 c1 hq ↦ by
    rw [twoElem_sum_interior, Fin.sum_univ_two, hflux_int 0 .right 0 (by decide),
      hflux_int 0 .right 1 (by decide), hflux_int 1 .left 0 (by decide),
      hflux_int 1 .left 1 (by decide)]
    simp_rw [twoElem_facetWeight]
    simp only [mul_one, twoElemRectMesh1, nodeIdx_def, faceJump_def, hq]
    generalize gllRefWeights 1 0 = w0, gllRefWeights 1 1 = w1 at hw ⊢; norm_num
    linear_combination (2 * (c0 - c1) ^ 2) * hw
  have hint_eta_sum := hint_scalar (twoElemJumpState α β γ).η 1 0 (fun _ _ ↦ rfl)
  have hint_qw_sum := hint_scalar (twoElemJumpState α β γ).qw (1 / 2) 0 (fun _ _ ↦ rfl)
  refine ⟨?_, ?_, ?_⟩
  · rw [globalEnergyRate_eq hP hsol, hwall_sum, hint_energy_sum]; linarith
  · rw [globalEntropyVarianceRate_eq hP hsol, hint_eta_sum]; linarith
  · rw [globalWaterVarianceRate_eq hP hsol, hint_qw_sum]; linarith

end Papers.arxiv_2411_07562
