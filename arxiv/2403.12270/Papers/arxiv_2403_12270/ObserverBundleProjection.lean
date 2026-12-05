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

public import Papers.arxiv_2403_12270.FrameBundleSymmetries

/-!
# Double Tangent Bundle, Sasaki Metric, and Unit Future Observer Bundle `UM`

This module formalizes Section 2.4 (`\label{sec_22}`, Lemma 6 `\label{fpsymm_UM}`, Corollary 7
`\label{corolarioFP}`, and Killing conservation `\label{conservado}`) of Basquens, Lasanta,
Mompó, Varo, and Villaseñor (`arXiv:2403.12270v1`, *Spacetime symmetries and geometric diffusion*):

1. **Double tangent bundle `TTM = VTM ⊕ HTM`, geodesic spray `L`, Liouville field `A`, and Sasaki
   metric `g_Sasaki` (`\label{sasaki1}`)**:
   `DoubleTangentVec x` splitting `T_v TM` into horizontal (`d p_v(W)`) and vertical connection-map
   (`i_v K_v(W)`) components, horizontal and vertical lifts `horizontalTangentLift`,
   `verticalTangentLift`, connection map `connectionMap`, geodesic spray `geodesicSprayVec`,
   Liouville vector field `liouvilleVec`, and the Sasaki metric `sasakiMetric`.
2. **Unit future observer bundle `UM = U^1 M`, Minkowski spatial frame completeness, and
   vertical Laplacian `Δ^{ver}`**:
   `IsUnitFutureObserver`, `UnitObserverBundle`, tangency of `HTM` and `L` to `UM`, orthogonality
   of `A` to `UM`, spatial orthonormal frame completeness
   `∑_{i=1}^n α(u(e_i)) β(u(e_i)) = g♯(α, β) + α(v) β(v)`, and the vertical Laplacian
   `verticalLaplacianAtFrame` / `verticalLaplacianCoord`.
3. **Projection `π_0 : SO⁺(M) → UM` and Lemma 6 (`\label{fpsymm_UM}`)**:
   `frameObserverProj u = u(e_0)` and its differential `frameObserverProjPushforward u`, proving:
   - `(1)` `Tπ_0(V_{ij}) = 0` and `V_{ij}(π_0^* f) = 0`,
   - `(2)` `Tπ_0(H_0) = L` and `H_0(π_0^* f) = π_0^*(L f)`,
   - `(3)` `𝒞(π_0^* f) = -∑_{i=1}^n V_i^2(π_0^* f) = -π_0^*(Δ^{ver} f)`.
4. **Complete lift `ξ^{ct}`, Corollary 7 (`\label{corolarioFP}`), and Killing conservation
   (`\label{conservado}`)**:
   `tangentCompleteLift`, `frameObserverProjPushforward_killingCompleteLift` (`Tπ_0(ξ^c) = ξ^{ct}`),
   equivalence of the observer Fokker–Planck equation `(L - (σ² / 2) Δ^{ver}) f = 0` with the
   frame-bundle diffusion and Casimir equations on `π_0^* f`, and conservation `𝓛_L C^ξ = 0` along
   geodesics.

## Main declarations

* Double tangent splitting & Sasaki metric: `DoubleTangentVec`, `horizontalTangentLift`,
  `verticalTangentLift`, `connectionMap`, `doubleTangentVec_eq_hor_add_ver`, `geodesicSprayVec`,
  `liouvilleVec`, `sasakiMetric`.
* Unit future observer bundle & vertical Laplacian: `IsUnitFutureObserver`, `UnitObserverBundle`,
  `IsUnitObserverTangent`, `frame_spatial_sum_eq_metric_add_time`, `verticalLaplacianAtFrame`,
  `observerDirectionalDeriv`.
* Projection `π_0 : SO⁺(M) → UM` & Lemma 6 (`\label{fpsymm_UM}`): `frameObserverProj`,
  `frameObserverProjPushforward`, `observerPullback`, `frameDirectionalDeriv_observerPullback`,
  `frameObserverProjPushforward_rotationVec`, `rotationVec_pullback_eq_zero`,
  `rotationAmbientDeriv_observerPullback_eq_zero`, `rotationSqDeriv_observerPullback_eq_zero`,
  `frameObserverProjPushforward_basicZero`, `basicZero_pullback_eq`,
  `basicAmbientDeriv_observerPullback_eq`, `boostSqDeriv_observerPullback`,
  `boostSqDeriv_sum_observerPullback_eq`, `casimir_observerPullback_eq_neg_boostSq_sum`,
  `casimir_observerPullback_eq_neg_verticalLaplacian`.
* Complete lift, Corollary 7 (`\label{corolarioFP}`), & Killing conservation (`\label{conservado}`):
  `tangentCompleteLift`, `frameObserverProjPushforward_killingCompleteLift`,
  `SatisfiesObserverFokkerPlanck`, `observerFP_iff_frameFP_pullback`,
  `observerFP_iff_frameCasimir_pullback`, `killingCompleteLiftAmbientDeriv_observerPullback_eq`,
  `observerKillingSymmetric_iff_frameKillingSymmetric_pullback`, `observerKillingConserved`,
  `hasDerivWithinAt_observerKillingConserved_zero`.

## Source correspondence

* `main.tex` (`arXiv:2403.12270v1`, Section 2.4):
  - Double tangent bundle `TTM = VTM ⊕ HTM`, `L`, `A`, Sasaki metric (`\label{sasaki1}`), `UM`, and
    `Δ^{ver}`: `DoubleTangentVec`, `geodesicSprayVec`, `liouvilleVec`, `sasakiMetric`,
    `UnitObserverBundle`, `verticalLaplacianAtFrame`.
  - Lemma 6 (`\label{fpsymm_UM}`), Corollary 7 (`\label{corolarioFP}`), & Killing conservation
    (`\label{conservado}`): `observerPullback`, `frameDirectionalDeriv_observerPullback`,
    `rotationSqDeriv_observerPullback_eq_zero`, `basicAmbientDeriv_observerPullback_eq`,
    `boostSqDeriv_sum_observerPullback_eq`, `casimir_observerPullback_eq_neg_verticalLaplacian`,
    `observerFP_iff_frameFP_pullback`, `observerFP_iff_frameCasimir_pullback`,
    `observerKillingSymmetric_iff_frameKillingSymmetric_pullback`,
    `hasDerivWithinAt_observerKillingConserved_zero`.

-/

public section

noncomputable section

open Bundle CovariantDerivative Filter Function Manifold Metric MulOpposite Set Topology
open TauCeti TauCeti.Manifold
open scoped BigOperators ContDiff Manifold Matrix

namespace Papers.arxiv_2403_12270

section ObserverBundle

variable {n : ℕ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
  {hg : IsLorentzianMetric n g} {τ_or : TimeOrientation g}
  {o : TauCeti.Manifold.Orientation I M (Fin (1 + n))}

/-! ### 1. Double Tangent Bundle `TTM = VTM ⊕ HTM`, Spray `L`, Liouville `A` & Sasaki Metric -/

/-- A tangent vector `W ∈ T_v TM` decomposed via the Levi-Civita connection splitting
`TTM = VTM ⊕ HTM` into its horizontal projection `baseVec = d p_v(W) ∈ T_{p(v)} M` and its
connection-map vertical component `connVec = i_v K_v(W) ∈ T_{p(v)} M`. -/
@[ext]
structure DoubleTangentVec (x : M) where
  /-- Horizontal base component `d p_v(W) ∈ T_x M`. -/
  baseVec : TangentSpace I x
  /-- Vertical connection-map component `i_v K_v(W) ∈ T_x M`. -/
  connVec : TangentSpace I x

section DoubleTangentAlgebra

variable {x : M}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem doubleTangentVec_ext {W₁ W₂ : DoubleTangentVec (I := I) x}
    (hb : W₁.baseVec = W₂.baseVec) (hc : W₁.connVec = W₂.connVec) : W₁ = W₂ := by
  cases W₁; cases W₂; subst hb; subst hc; rfl

instance : Zero (DoubleTangentVec (I := I) x) := ⟨⟨0, 0⟩⟩
instance : Add (DoubleTangentVec (I := I) x) :=
  ⟨fun W₁ W₂ ↦ ⟨W₁.baseVec + W₂.baseVec, W₁.connVec + W₂.connVec⟩⟩
instance : Neg (DoubleTangentVec (I := I) x) := ⟨fun W ↦ ⟨-W.baseVec, -W.connVec⟩⟩
instance : Sub (DoubleTangentVec (I := I) x) :=
  ⟨fun W₁ W₂ ↦ ⟨W₁.baseVec - W₂.baseVec, W₁.connVec - W₂.connVec⟩⟩
instance : SMul ℕ (DoubleTangentVec (I := I) x) := ⟨fun k W ↦ ⟨k • W.baseVec, k • W.connVec⟩⟩
instance : SMul ℤ (DoubleTangentVec (I := I) x) := ⟨fun k W ↦ ⟨k • W.baseVec, k • W.connVec⟩⟩
instance : SMul ℝ (DoubleTangentVec (I := I) x) := ⟨fun r W ↦ ⟨r • W.baseVec, r • W.connVec⟩⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
instance : AddCommGroup (DoubleTangentVec (I := I) x) where
  add_assoc _ _ _ := doubleTangentVec_ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := doubleTangentVec_ext (zero_add _) (zero_add _)
  add_zero _ := doubleTangentVec_ext (add_zero _) (add_zero _)
  nsmul k a := k • a
  nsmul_zero _ := doubleTangentVec_ext (zero_smul ℕ _) (zero_smul ℕ _)
  nsmul_succ k a := doubleTangentVec_ext (succ_nsmul a.baseVec k) (succ_nsmul a.connVec k)
  zsmul z a := z • a
  zsmul_zero' _ := doubleTangentVec_ext (zero_smul ℤ _) (zero_smul ℤ _)
  zsmul_succ' k a := doubleTangentVec_ext
    (by change ((k.succ : ℕ) : ℤ) • a.baseVec = (k : ℤ) • a.baseVec + a.baseVec
        rw [Nat.cast_succ, add_smul, one_smul])
    (by change ((k.succ : ℕ) : ℤ) • a.connVec = (k : ℤ) • a.connVec + a.connVec
        rw [Nat.cast_succ, add_smul, one_smul])
  zsmul_neg' k a := doubleTangentVec_ext
    (by change (Int.negSucc k) • a.baseVec = -(((k.succ : ℕ) : ℤ) • a.baseVec)
        rw [Int.negSucc_eq, neg_smul, Nat.cast_succ])
    (by change (Int.negSucc k) • a.connVec = -(((k.succ : ℕ) : ℤ) • a.connVec)
        rw [Int.negSucc_eq, neg_smul, Nat.cast_succ])
  neg_add_cancel _ := doubleTangentVec_ext (neg_add_cancel _) (neg_add_cancel _)
  add_comm _ _ := doubleTangentVec_ext (add_comm _ _) (add_comm _ _)
  sub_eq_add_neg _ _ := doubleTangentVec_ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
instance : Module ℝ (DoubleTangentVec (I := I) x) where
  one_smul _ := doubleTangentVec_ext (one_smul ℝ _) (one_smul ℝ _)
  mul_smul _ _ _ := doubleTangentVec_ext (mul_smul _ _ _) (mul_smul _ _ _)
  smul_zero _ := doubleTangentVec_ext (smul_zero _) (smul_zero _)
  smul_add _ _ _ := doubleTangentVec_ext (smul_add _ _ _) (smul_add _ _ _)
  add_smul _ _ _ := doubleTangentVec_ext (add_smul _ _ _) (add_smul _ _ _)
  zero_smul _ := doubleTangentVec_ext (zero_smul ℝ _) (zero_smul ℝ _)

/-- Horizontal lift `X ↦ X^{\mathcal{H}} = (X, 0) ∈ \mathcal{H}_v TM`. -/
@[expose] def horizontalTangentLift (X : TangentSpace I x) : DoubleTangentVec (I := I) x := ⟨X, 0⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem horizontalTangentLift_def (X : TangentSpace I x) :
    horizontalTangentLift X = ⟨X, 0⟩ := rfl

/-- Vertical lift `X ↦ X^{\mathcal{V}} = (0, X) ∈ \mathcal{V}_v TM`. -/
@[expose] def verticalTangentLift (X : TangentSpace I x) : DoubleTangentVec (I := I) x := ⟨0, X⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem verticalTangentLift_def (X : TangentSpace I x) :
    verticalTangentLift X = ⟨0, X⟩ := rfl

/-- Connection map `K_v : T_v TM → \mathcal{V}_v TM`, `W ↦ W^{\mathrm{ver}} = (0, K_v(W))`. -/
@[expose] def connectionMap (W : DoubleTangentVec (I := I) x) : DoubleTangentVec (I := I) x :=
  ⟨0, W.connVec⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- Direct-sum decomposition `W = W^{\mathrm{hor}} + W^{\mathrm{ver}}` in `TTM = HTM ⊕ VTM`. -/
theorem doubleTangentVec_eq_hor_add_ver (W : DoubleTangentVec (I := I) x) :
    W = horizontalTangentLift W.baseVec + verticalTangentLift W.connVec :=
  doubleTangentVec_ext (add_zero W.baseVec).symm (zero_add W.connVec).symm

/-- The geodesic spray `L(v) = (v, 0) ∈ \mathcal{H}_v TM` (`Tp(L(v)) = v`, `K_v(L(v)) = 0`). -/
@[expose] def geodesicSprayVec (v : TotalSpace E (TangentSpace I (M := M))) :
    DoubleTangentVec (I := I) v.1 := ⟨v.2, 0⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem geodesicSprayVec_def (v : TotalSpace E (TangentSpace I (M := M))) :
    geodesicSprayVec v = ⟨v.2, 0⟩ := rfl

/-- The Liouville vector field `A(v) = (0, v) ∈ \mathcal{V}_v TM` generating fiber dilations. -/
@[expose] def liouvilleVec (v : TotalSpace E (TangentSpace I (M := M))) :
    DoubleTangentVec (I := I) v.1 := ⟨0, v.2⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem liouvilleVec_def (v : TotalSpace E (TangentSpace I (M := M))) :
    liouvilleVec v = ⟨0, v.2⟩ := rfl

/-- The Sasaki metric `\mathsf{g}(V, W) = g(Tp V, Tp W) + g(i_v K_v V, i_v K_v W)` on `TM`
(`\label{sasaki1}`). -/
@[expose] def sasakiMetric (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M)
    (V W : DoubleTangentVec (I := I) x) : ℝ :=
  g x V.baseVec W.baseVec + g x V.connVec W.connVec

omit [FiniteDimensional ℝ E] in
theorem sasakiMetric_def (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M)
    (V W : DoubleTangentVec (I := I) x) :
    sasakiMetric g x V W = g x V.baseVec W.baseVec + g x V.connVec W.connVec := rfl

omit [FiniteDimensional ℝ E] in
theorem sasakiMetric_symm (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M)
    (V W : DoubleTangentVec (I := I) x) :
    sasakiMetric g x V W = sasakiMetric g x W V := by
  simp only [sasakiMetric, g.apply_comm x V.baseVec, g.apply_comm x V.connVec]

omit [FiniteDimensional ℝ E] in
/-- Horizontal and vertical subspaces `\mathcal{H}_v TM` and `\mathcal{V}_v TM` are orthogonal
for the Sasaki metric. -/
theorem sasakiMetric_hor_ver_ortho (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M)
    (X Y : TangentSpace I x) :
    sasakiMetric g x (horizontalTangentLift X) (verticalTangentLift Y) = 0 := by
  simp [sasakiMetric, horizontalTangentLift, verticalTangentLift]

omit [FiniteDimensional ℝ E] in
theorem sasakiMetric_geodesicSpray_self (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (v : TotalSpace E (TangentSpace I (M := M))) :
    sasakiMetric g v.1 (geodesicSprayVec v) (geodesicSprayVec v) = g v.1 v.2 v.2 := by
  simp [sasakiMetric, geodesicSprayVec]

omit [FiniteDimensional ℝ E] in
theorem sasakiMetric_liouville_self (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (v : TotalSpace E (TangentSpace I (M := M))) :
    sasakiMetric g v.1 (liouvilleVec v) (liouvilleVec v) = g v.1 v.2 v.2 := by
  simp [sasakiMetric, liouvilleVec]

end DoubleTangentAlgebra

/-! ### 2. Unit Future Observer Bundle `UM`, Frame Completeness & Vertical Laplacian -/

/-- Predicate asserting that `v ∈ TM` lies in the unit future observer bundle `UM = U^1 M`:
`g(v, v) = -1` and `v` is future-directed timelike. -/
@[expose] def IsUnitFutureObserver {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (τ_or : TimeOrientation g) (v : TotalSpace E (TangentSpace I (M := M))) : Prop :=
  g v.1 v.2 v.2 = -1 ∧ IsFutureTimelikeVector τ_or v.1 v.2

omit [FiniteDimensional ℝ E] in
theorem isUnitFutureObserver_def {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (τ_or : TimeOrientation g) (v : TotalSpace E (TangentSpace I (M := M))) :
    IsUnitFutureObserver τ_or v ↔ g v.1 v.2 v.2 = -1 ∧ IsFutureTimelikeVector τ_or v.1 v.2 :=
  Iff.rfl

/-- The unit future observer bundle `UM = U^1 M = {v ∈ TM | g(v, v) = -1, v future-directed}`. -/
@[expose] def UnitObserverBundle {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (τ_or : TimeOrientation g) : Type _ :=
  Subtype (IsUnitFutureObserver τ_or)

/-- Tangency condition `W ∈ T_v UM`: since `E(v) = g(v, v) / 2` has differential `dE_v(W) =
g(v, i_v K_v(W))`, `W` is tangent to `UM` iff `g(v, W.connVec) = 0`. -/
def IsUnitObserverTangent (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (v : TotalSpace E (TangentSpace I (M := M))) (W : DoubleTangentVec (I := I) v.1) : Prop :=
  g v.1 v.2 W.connVec = 0

omit [FiniteDimensional ℝ E] in
/-- Every horizontal vector `X^{\mathcal{H}} ∈ \mathcal{H}_v TM` is tangent to `UM`. -/
theorem horizontalTangentLift_isUnitObserverTangent
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (v : TotalSpace E (TangentSpace I (M := M))) (X : TangentSpace I v.1) :
    IsUnitObserverTangent g v (horizontalTangentLift X) := by
  simp [IsUnitObserverTangent, horizontalTangentLift]

omit [FiniteDimensional ℝ E] in
/-- The geodesic spray `L(v)` is tangent to `UM`, and `\mathsf{g}(L(v), L(v)) = -1` on `UM`. -/
theorem geodesicSprayVec_isUnitObserverTangent
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (v : TotalSpace E (TangentSpace I (M := M))) :
    IsUnitObserverTangent g v (geodesicSprayVec v) := by
  simp [IsUnitObserverTangent, geodesicSprayVec]

omit [FiniteDimensional ℝ E] in
/-- The Liouville vector field `A(v)` is Sasaki-orthogonal to `T_v UM`, with
`\mathsf{g}(A(v), A(v)) = -1` on `UM`. -/
theorem liouvilleVec_sasaki_ortho_unitObserver
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (v : TotalSpace E (TangentSpace I (M := M))) (W : DoubleTangentVec (I := I) v.1)
    (hW : IsUnitObserverTangent g v W) :
    sasakiMetric g v.1 (liouvilleVec v) W = 0 := by
  rw [sasakiMetric_def, liouvilleVec_def]
  change g v.1 0 W.baseVec + g v.1 v.2 W.connVec = 0
  simp only [map_zero, zero_apply, zero_add]
  exact hW

/-- **Spatial orthonormal frame completeness**:
For any restricted Lorentzian frame `u ∈ SO⁺(M)` with `v = u(e_0)` and any covectors
`α, β ∈ T_{π(u)}^* M`,
`∑_{i=1}^n α(u(e_i)) β(u(e_i)) = g♯(α, β) + α(v) β(v)`. -/
theorem frame_spatial_sum_eq_metric_add_time
    (u : RestrictedFrameBundle hg τ_or o)
    (α β : TangentSpace I u.1 →ₗ[ℝ] ℝ) :
    (∑ i : Fin n, α (frameBasisVec u (Fin.natAdd 1 i)) *
        β (frameBasisVec u (Fin.natAdd 1 i))) =
      g u.1 ((g u.1).toBilinForm.metricSharp (g.nondegenerate u.1) α)
          ((g u.1).toBilinForm.metricSharp (g.nondegenerate u.1) β) +
        α (frameBasisVec u 0) * β (frameBasisVec u 0) := by
  let φ : (Fin (1 + n) → ℝ) ≃ₗ[ℝ] TangentSpace I u.1 := u.2.1
  let aSharp := (g u.1).toBilinForm.metricSharp (g.nondegenerate u.1) α
  let bSharp := (g u.1).toBilinForm.metricSharp (g.nondegenerate u.1) β
  have hbasis_exp : ∀ w : TangentSpace I u.1,
      w = ∑ K : Fin (1 + n), φ.symm w K • frameBasisVec u K := by
    intro w
    calc w = φ (φ.symm w) := (φ.apply_symm_apply w).symm
      _ = φ (∑ K : Fin (1 + n), φ.symm w K • Pi.single K 1) := by
          congr 1; ext k; simp [Finset.sum_apply, Pi.single_apply]
      _ = ∑ K : Fin (1 + n), φ.symm w K • frameBasisVec u K := by
          rw [map_sum]; refine Finset.sum_congr rfl fun K _ ↦ ?_; rw [map_smul]; rfl
  have hrepr : ∀ (γ : TangentSpace I u.1 →ₗ[ℝ] ℝ) (I₀ : Fin (1 + n)),
      φ.symm ((g u.1).toBilinForm.metricSharp (g.nondegenerate u.1) γ) I₀ =
        minkowskiSign n I₀ * γ (frameBasisVec u I₀) := by
    intro γ I₀
    let gSharp := (g u.1).toBilinForm.metricSharp (g.nondegenerate u.1) γ
    have hpair : g u.1 gSharp (frameBasisVec u I₀) = γ (frameBasisVec u I₀) :=
      LinearMap.BilinForm.apply_metricSharp_apply (g u.1).toBilinForm (g.nondegenerate u.1) γ _
    rw [← hpair]
    conv_rhs => rw [hbasis_exp gSharp, g.apply_comm]
    simp only [map_sum, map_smul, smul_eq_mul]
    rw [Finset.sum_eq_single I₀]
    · rw [g.apply_comm, g_frameBasisVec]
      simp only [minkowskiMetricMatrix_def, Matrix.diagonal_apply, ite_true]
      rw [mul_left_comm, minkowskiSign_mul_self, mul_one]
    · intro b _ hb
      rw [g.apply_comm, g_frameBasisVec, minkowskiMetricMatrix_def, Matrix.diagonal_apply,
        ite_eq_right (fun h ↦ absurd h hb), mul_zero]
    · intro h; exact absurd (Finset.mem_univ I₀) h
  have hmetric : g u.1 aSharp bSharp =
      ∑ I₀ : Fin (1 + n), minkowskiSign n I₀ * α (frameBasisVec u I₀) * β (frameBasisVec u I₀) := by
    conv_lhs => rw [hbasis_exp aSharp, hbasis_exp bSharp]
    rw [map_sum]
    refine Finset.sum_congr rfl fun I₀ _ ↦ ?_
    rw [g.apply_comm, map_sum, Finset.sum_eq_single I₀]
    · simp only [map_smul, smul_apply, smul_eq_mul, g_frameBasisVec,
        minkowskiMetricMatrix_def, Matrix.diagonal_apply, ite_true]
      rw [hrepr α I₀, hrepr β I₀]
      calc minkowskiSign n I₀ * α (frameBasisVec u I₀) *
              (minkowskiSign n I₀ * β (frameBasisVec u I₀) * minkowskiSign n I₀)
          = (minkowskiSign n I₀ * minkowskiSign n I₀) *
              (minkowskiSign n I₀ * α (frameBasisVec u I₀) * β (frameBasisVec u I₀)) := by ring
        _ = minkowskiSign n I₀ * α (frameBasisVec u I₀) * β (frameBasisVec u I₀) := by
            rw [minkowskiSign_mul_self, one_mul]
    · intro b _ hb
      simp only [map_smul, smul_apply, smul_eq_mul, g_frameBasisVec,
        minkowskiMetricMatrix_def, Matrix.diagonal_apply,
        ite_eq_right (fun h ↦ absurd h hb.symm), mul_zero]
    · intro h; exact absurd (Finset.mem_univ I₀) h
  rw [hmetric, Fin.sum_univ_add, Fin.sum_univ_one]
  simp only [minkowskiSign_natAdd, one_mul]
  change _ = minkowskiSign n 0 * α (frameBasisVec u 0) * β (frameBasisVec u 0) + _ + _
  rw [minkowskiSign_zero]
  ring

/-- The vertical Laplacian `Δ^{\mathrm{ver}} f` on `UM` (Section 2.4, line 458 of `main.tex`):
`(Δ^{\mathrm{ver}} f)(v) = n v^a ∂_{v^a} f + (v^a v^b + g^{ab}) ∂_{v^a} ∂_{v^b} f`,
written in an orthonormal frame `u` with `u(e_0) = v` as
`∑_{i=1}^n d^2_v f(u(e_i), u(e_i)) + n d_v f(v)`. -/
@[expose] def verticalLaplacianAtFrame
    (f : TotalSpace E (TangentSpace I (M := M)) → ℝ)
    (u : RestrictedFrameBundle hg τ_or o) : ℝ :=
  let v : TotalSpace E (TangentSpace I (M := M)) := ⟨u.1, frameBasisVec u 0⟩
  (∑ i : Fin n,
    fderiv ℝ (fun w : TangentSpace I u.1 ↦
      fderiv ℝ (fun z : TangentSpace I u.1 ↦ f ⟨u.1, z⟩) w (frameBasisVec u (Fin.natAdd 1 i)))
      v.2 (frameBasisVec u (Fin.natAdd 1 i))) +
    (n : ℝ) * fderiv ℝ (fun z : TangentSpace I u.1 ↦ f ⟨u.1, z⟩) v.2 v.2

theorem verticalLaplacianAtFrame_def
    (f : TotalSpace E (TangentSpace I (M := M)) → ℝ)
    (u : RestrictedFrameBundle hg τ_or o) :
    verticalLaplacianAtFrame f u =
      (∑ i : Fin n,
        fderiv ℝ (fun w : TangentSpace I u.1 ↦
          fderiv ℝ (fun z : TangentSpace I u.1 ↦ f ⟨u.1, z⟩) w (frameBasisVec u (Fin.natAdd 1 i)))
          (frameBasisVec u 0) (frameBasisVec u (Fin.natAdd 1 i))) +
        (n : ℝ) * fderiv ℝ (fun z : TangentSpace I u.1 ↦ f ⟨u.1, z⟩)
          (frameBasisVec u 0) (frameBasisVec u 0) := rfl

/-- Horizontal-plus-vertical directional derivative `W(f)(v)` of a smooth function `f : TM → ℝ`
along `W ∈ DoubleTangentVec v.1`, incorporating the Levi-Civita connection Christoffel map
`Γ_{v.1}(Tp W, v)`:
`W(f)(v) = (Tp W)^α ∂_{x^α} f + ((i_v K_v W)^α - Γ^α_{βγ} (Tp W)^β v^γ) ∂_{v^α} f`. -/
@[expose] def observerDirectionalDeriv
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (f : TotalSpace E (TangentSpace I (M := M)) → ℝ)
    (v : TotalSpace E (TangentSpace I (M := M)))
    (W : DoubleTangentVec (I := I) v.1) : ℝ :=
  let e := trivializationAt E (TangentSpace I) v.1
  let v₀ : E := e.continuousLinearMapAt ℝ v.1 v.2
  let Γ := christoffelMap (Module.finBasis ℝ E)
    (g.leviCivitaConnection.isCovariantDerivativeOn (s := e.baseSet)) v.1
  mvfderiv I (fun y : M ↦ f ⟨y, e.symmL ℝ y v₀⟩) v.1 W.baseVec +
    fderiv ℝ (fun z : TangentSpace I v.1 ↦ f ⟨v.1, z⟩) v.2
      (W.connVec - e.symmL ℝ v.1 (Γ W.baseVec v₀))

theorem observerDirectionalDeriv_def
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (f : TotalSpace E (TangentSpace I (M := M)) → ℝ)
    (v : TotalSpace E (TangentSpace I (M := M)))
    (W : DoubleTangentVec (I := I) v.1) :
    observerDirectionalDeriv g f v W =
      let e := trivializationAt E (TangentSpace I) v.1
      let v₀ : E := e.continuousLinearMapAt ℝ v.1 v.2
      let Γ := christoffelMap (Module.finBasis ℝ E)
        (g.leviCivitaConnection.isCovariantDerivativeOn (s := e.baseSet)) v.1
      mvfderiv I (fun y : M ↦ f ⟨y, e.symmL ℝ y v₀⟩) v.1 W.baseVec +
        fderiv ℝ (fun z : TangentSpace I v.1 ↦ f ⟨v.1, z⟩) v.2
          (W.connVec - e.symmL ℝ v.1 (Γ W.baseVec v₀)) := rfl

theorem observerDirectionalDeriv_zero
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (f : TotalSpace E (TangentSpace I (M := M)) → ℝ)
    (v : TotalSpace E (TangentSpace I (M := M))) :
    observerDirectionalDeriv g f v 0 = 0 := by
  rw [observerDirectionalDeriv_def]
  have hbase : (0 : DoubleTangentVec (I := I) v.1).baseVec = 0 := rfl
  have hconn : (0 : DoubleTangentVec (I := I) v.1).connVec = 0 := rfl
  rw [hbase, hconn]
  change mvfderiv I
      (fun y : M ↦ f ⟨y, (trivializationAt E (TangentSpace I) v.1).symmL ℝ y
        ((trivializationAt E (TangentSpace I) v.1).continuousLinearMapAt ℝ v.1 v.2)⟩)
      v.1 0 +
    fderiv ℝ (fun z : TangentSpace I v.1 ↦ f ⟨v.1, z⟩) v.2
      (0 - (trivializationAt E (TangentSpace I) v.1).symmL ℝ v.1
        (christoffelMap (Module.finBasis ℝ E)
          (g.leviCivitaConnection.isCovariantDerivativeOn
            (s := (trivializationAt E (TangentSpace I) v.1).baseSet)) v.1 (0 : E)
          ((trivializationAt E (TangentSpace I) v.1).continuousLinearMapAt ℝ v.1 v.2))) = 0
  rw [map_zero, map_zero, zero_apply, map_zero, sub_self, map_zero, add_zero]

/-! ### 3. Canonical Projection `π_0 : SO⁺(M) → UM` and Lemma 6 (`\label{fpsymm_UM}`) -/

/-- The canonical projection `π_0 : SO⁺(M) → UM`, `u ↦ u(e_0)`. -/
@[expose] def frameObserverProj (u : RestrictedFrameBundle hg τ_or o) :
    UnitObserverBundle τ_or :=
  ⟨⟨u.1, frameBasisVec u 0⟩,
    And.intro (by simpa [minkowskiMetricMatrix_def, minkowskiSign_zero] using g_frameBasisVec u 0 0)
      (futureTimelike_frameBasisVec_zero u)⟩

/-- Pullback `π_0^* f` of a function `f : TM → ℝ` to the ambient linear-frame bundle
`Σ x : M, AmbientFrameMap n I M x` along the timelike leg `p ↦ ⟨p.1, p.2 e_0⟩`. -/
@[expose] def observerPullback
    (f : TotalSpace E (TangentSpace I (M := M)) → ℝ)
    (p : Σ x : M, AmbientFrameMap n I M x) : ℝ :=
  f ⟨p.1, p.2 (Pi.single 0 1)⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem observerPullback_def
    (f : TotalSpace E (TangentSpace I (M := M)) → ℝ)
    (p : Σ x : M, AmbientFrameMap n I M x) :
    observerPullback f p = f ⟨p.1, p.2 (Pi.single 0 1)⟩ :=
  rfl

@[simp]
theorem observerPullback_toAmbientFrame
    (f : TotalSpace E (TangentSpace I (M := M)) → ℝ)
    (u : RestrictedFrameBundle hg τ_or o) :
    observerPullback f (toAmbientFrame u) = f (frameObserverProj u).1 :=
  rfl

/-- Differential `T_u π_0 : T_u SO⁺(M) →ₗ[ℝ] T_{u(e_0)} UM` mapping `W = (X, Y)` to
`(X, u(Y e_0))`. -/
@[expose] def frameObserverProjPushforward (u : RestrictedFrameBundle hg τ_or o) :
    FrameTangentVec u →ₗ[ℝ] DoubleTangentVec (I := I) u.1 where
  toFun W := ⟨W.baseVec, u.2.1 (W.vertGen.1 *ᵥ Pi.single 0 1)⟩
  map_add' W₁ W₂ := doubleTangentVec_ext rfl (by
    change u.2.1 ((W₁.vertGen.1 + W₂.vertGen.1) *ᵥ Pi.single 0 1) =
      u.2.1 (W₁.vertGen.1 *ᵥ Pi.single 0 1) + u.2.1 (W₂.vertGen.1 *ᵥ Pi.single 0 1)
    rw [Matrix.add_mulVec, map_add])
  map_smul' r W := doubleTangentVec_ext rfl (by
    change u.2.1 ((r • W.vertGen.1) *ᵥ Pi.single 0 1) = r • u.2.1 (W.vertGen.1 *ᵥ Pi.single 0 1)
    rw [Matrix.smul_mulVec, map_smul])

private lemma lorentzGenerator_spatial_mulVec_single_zero
    (n : ℕ) (i j : Fin n) :
    (lorentzGenerator n (Fin.natAdd 1 i) (Fin.natAdd 1 j)).1 *ᵥ Pi.single 0 1 = 0 := by
  ext K
  rw [Matrix.mulVec_single, Pi.zero_apply, lorentzGenerator_coe, Pi.smul_apply,
    Matrix.col_apply, op_smul_eq_smul, smul_eq_mul, one_mul, lorentzGeneratorMatrix_apply]
  have h1 : (Fin.natAdd 1 i : Fin (1 + n)) ≠ 0 := by intro h; simpa using congrArg Fin.val h
  have h2 : (Fin.natAdd 1 j : Fin (1 + n)) ≠ 0 := by intro h; simpa using congrArg Fin.val h
  simp [h1, h2]

private lemma lorentzGenerator_boost_mulVec_single_zero
    (n : ℕ) (i : Fin n) :
    (lorentzGenerator n 0 (Fin.natAdd 1 i)).1 *ᵥ Pi.single 0 1 =
      Pi.single (Fin.natAdd 1 i) 1 := by
  ext K
  rw [Matrix.mulVec_single, lorentzGenerator_coe, Pi.smul_apply, Matrix.col_apply,
    op_smul_eq_smul, smul_eq_mul, one_mul, lorentzGeneratorMatrix_apply,
    minkowskiSign_zero, minkowskiSign_natAdd]
  have hne : (Fin.natAdd 1 i : Fin (1 + n)) ≠ 0 := by intro h; simpa using congrArg Fin.val h
  simp [hne, Pi.single_apply]

private lemma lorentzGenerator_boost_mulVec_single_natAdd
    (n : ℕ) (i : Fin n) :
    (lorentzGenerator n 0 (Fin.natAdd 1 i)).1 *ᵥ Pi.single (Fin.natAdd 1 i) 1 =
      Pi.single 0 1 := by
  ext K
  rw [Matrix.mulVec_single, lorentzGenerator_coe, Pi.smul_apply, Matrix.col_apply,
    op_smul_eq_smul, smul_eq_mul, one_mul, lorentzGeneratorMatrix_apply,
    minkowskiSign_zero, minkowskiSign_natAdd]
  have hne : (Fin.natAdd 1 i : Fin (1 + n)) ≠ 0 := by intro h; simpa using congrArg Fin.val h
  simp [hne.symm, Pi.single_apply]

omit [FiniteDimensional ℝ E] in
private lemma fderiv_observerPullback_fiber_apply
    (f : TotalSpace E (TangentSpace I (M := M)) → ℝ)
    (x : M) (E₀ : (Fin (1 + n) → ℝ) →ₗ[ℝ] E)
    (dφ : (Fin (1 + n) → ℝ) →L[ℝ] E)
    (hf : DifferentiableAt ℝ
      (fun z : TangentSpace I x ↦ f ⟨x, z⟩)
      ((trivializationAt E (TangentSpace I) x).symmL ℝ x (E₀ (Pi.single 0 1)))) :
    fderiv ℝ
      (fun A : (Fin (1 + n) → ℝ) →L[ℝ] E ↦
        observerPullback f
          ⟨x, ((trivializationAt E (TangentSpace I) x).symmL ℝ x).toLinearMap.comp
            (E₀ + A.toLinearMap)⟩)
      0 dφ =
    fderiv ℝ (fun z : TangentSpace I x ↦ f ⟨x, z⟩)
      ((trivializationAt E (TangentSpace I) x).symmL ℝ x (E₀ (Pi.single 0 1)))
      ((trivializationAt E (TangentSpace I) x).symmL ℝ x (dφ (Pi.single 0 1))) := by
  let e := trivializationAt E (TangentSpace I) x
  let z₀ : E := e.symmL ℝ x (E₀ (Pi.single 0 1))
  let Φ₀ : ((Fin (1 + n) → ℝ) →L[ℝ] E) →L[ℝ] E :=
    (e.symmL ℝ x).comp (ContinuousLinearMap.apply ℝ E (Pi.single 0 1))
  have hfun : (fun A : (Fin (1 + n) → ℝ) →L[ℝ] E ↦
      observerPullback f ⟨x, (e.symmL ℝ x).toLinearMap.comp (E₀ + A.toLinearMap)⟩) =
      (fun z : E ↦ f ⟨x, z⟩) ∘ (fun A ↦ z₀ + Φ₀ A) := by
    ext A; dsimp only [observerPullback, Function.comp_apply, Φ₀, z₀]
    change f ⟨x, e.symmL ℝ x (E₀ (Pi.single 0 1) + A (Pi.single 0 1))⟩ =
      f ⟨x, (e.symmL ℝ x (E₀ (Pi.single 0 1)) : E) + e.symmL ℝ x (A (Pi.single 0 1))⟩
    rw [map_add]
  have hlin : HasFDerivAt (fun A : (Fin (1 + n) → ℝ) →L[ℝ] E ↦ z₀ + Φ₀ A) Φ₀ 0 := by
    have h1 := (hasFDerivAt_const z₀ (0 : (Fin (1 + n) → ℝ) →L[ℝ] E)).add Φ₀.hasFDerivAt
    rw [zero_add] at h1; exact h1
  have h0 : z₀ + Φ₀ 0 = z₀ := by rw [map_zero, add_zero]
  have hcomp : HasFDerivAt
      ((fun z : E ↦ f ⟨x, z⟩) ∘ (fun A ↦ z₀ + Φ₀ A))
      ((fderiv ℝ (fun z : E ↦ f ⟨x, z⟩) z₀).comp Φ₀) 0 := by
    refine HasFDerivAt.comp (0 : (Fin (1 + n) → ℝ) →L[ℝ] E) ?_ hlin
    rw [h0]; exact hf.hasFDerivAt
  rw [hfun, hcomp.fderiv]; rfl

omit [FiniteDimensional ℝ E] in
private lemma fderiv_observerPullback_fiber_apply_eq_zero
    (f : TotalSpace E (TangentSpace I (M := M)) → ℝ)
    (x : M) (E₀ : (Fin (1 + n) → ℝ) →ₗ[ℝ] E)
    (dφ : (Fin (1 + n) → ℝ) →L[ℝ] E)
    (hdφ : dφ (Pi.single 0 1) = 0) :
    fderiv ℝ
      (fun A : (Fin (1 + n) → ℝ) →L[ℝ] E ↦
        observerPullback f
          ⟨x, ((trivializationAt E (TangentSpace I) x).symmL ℝ x).toLinearMap.comp
            (E₀ + A.toLinearMap)⟩)
      0 dφ = 0 := by
  let e := trivializationAt E (TangentSpace I) x
  let H : ((Fin (1 + n) → ℝ) →L[ℝ] E) → ℝ := fun A ↦
    observerPullback f ⟨x, (e.symmL ℝ x).toLinearMap.comp (E₀ + A.toLinearMap)⟩
  by_cases hdiff : DifferentiableAt ℝ H 0
  · have hconst : (fun t : ℝ ↦ H (t • dφ)) = fun _ ↦ H 0 := by
      ext t; dsimp only [H, observerPullback]
      change f ⟨x, e.symmL ℝ x (E₀ (Pi.single 0 1) + (t • dφ) (Pi.single 0 1))⟩ =
        f ⟨x, e.symmL ℝ x (E₀ (Pi.single 0 1) + (0 : (Fin (1 + n) → ℝ) →L[ℝ] E) (Pi.single 0 1))⟩
      rw [smul_apply, hdφ, smul_zero, zero_apply]
    have hline : HasDerivAt (fun t : ℝ ↦ H (t • dφ)) (fderiv ℝ H 0 dφ) 0 := by
      have h2 : HasFDerivAt H (fderiv ℝ H 0) ((0 : ℝ) • dφ) := by
        rw [zero_smul]; exact hdiff.hasFDerivAt
      simpa [Function.comp_def] using
        (h2.comp (0 : ℝ) ((hasFDerivAt_id (0 : ℝ)).smul_const dφ)).hasDerivAt
    exact hline.unique (hconst ▸ hasDerivAt_const 0 (H 0))
  · rw [fderiv_zero_of_not_differentiableAt hdiff, zero_apply]

private lemma fundamentalAmbientDeriv_observerPullback_eq
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (f : TotalSpace E (TangentSpace I (M := M)) → ℝ)
    (Y : lorentzLieSubalgebra n)
    (x : M) (φ : AmbientFrameMap n I M x)
    (hf : DifferentiableAt ℝ
      (fun z : TangentSpace I x ↦ f ⟨x, z⟩)
      ((trivializationAt E (TangentSpace I) x).symmL ℝ x
        ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt ℝ x
          (φ (Pi.single 0 1))))) :
    fundamentalAmbientDeriv g Y (observerPullback f) ⟨x, φ⟩ =
      fderiv ℝ (fun z : TangentSpace I x ↦ f ⟨x, z⟩)
        ((trivializationAt E (TangentSpace I) x).symmL ℝ x
          ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt ℝ x
            (φ (Pi.single 0 1))))
        ((trivializationAt E (TangentSpace I) x).symmL ℝ x
          ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt ℝ x
            (φ (Y.1 *ᵥ Pi.single 0 1)))) := by
  rw [fundamentalAmbientDeriv_def, extendAmbientFrameDeriv_def]
  let e := trivializationAt E (TangentSpace I) x
  let E₀ : (Fin (1 + n) → ℝ) →ₗ[ℝ] E := (e.continuousLinearMapAt ℝ x).toLinearMap.comp φ
  change mvfderiv I (fun y : M ↦ observerPullback f ⟨y, (e.symmL ℝ y).toLinearMap.comp E₀⟩) x 0 +
    fderiv ℝ (fun A : (Fin (1 + n) → ℝ) →L[ℝ] E ↦
      observerPullback f ⟨x, (e.symmL ℝ x).toLinearMap.comp (E₀ + A.toLinearMap)⟩) 0 _ = _
  rw [map_zero, zero_add, fderiv_observerPullback_fiber_apply f x _ _ hf]
  congr 1
  change e.symmL ℝ x (e.continuousLinearMapAt ℝ x (φ (Y.1 *ᵥ Pi.single 0 1)) -
    christoffelMap (Module.finBasis ℝ E)
      (g.leviCivitaConnection.isCovariantDerivativeOn (s := e.baseSet)) x (0 : E)
      (e.continuousLinearMapAt ℝ x (φ (Pi.single 0 1)))) = _
  rw [map_zero, zero_apply, sub_zero]

/-- **First-order pullback chain rule along `π_0 : SO⁺(M) → UM`**:
For any `W ∈ T_u SO⁺(M)` and fiberwise-differentiable `f : TM → ℝ`,
`W(π_0^* f)(u) = (T_u π_0 W)(f)(π_0(u))`. -/
theorem frameDirectionalDeriv_observerPullback
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {hg : IsLorentzianMetric n g} {τ_or : TimeOrientation g}
    {o : TauCeti.Manifold.Orientation I M (Fin (1 + n))}
    (f : TotalSpace E (TangentSpace I (M := M)) → ℝ)
    (u : RestrictedFrameBundle hg τ_or o)
    (hf : DifferentiableAt ℝ
      (fun z : TangentSpace I (frameObserverProj u).1.1 ↦
        f ⟨(frameObserverProj u).1.1, z⟩)
      (frameObserverProj u).1.2)
    (W : FrameTangentVec u) :
    frameDirectionalDeriv (observerPullback f) u W =
      observerDirectionalDeriv g f (frameObserverProj u).1
        (frameObserverProjPushforward u W) := by
  rw [frameDirectionalDeriv_def]
  dsimp only [observerDirectionalDeriv]
  let e := trivializationAt E (TangentSpace I) u.1
  have hmem : u.1 ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) u.1
  let E₀ : (Fin (1 + n) → ℝ) →ₗ[ℝ] E :=
    (e.continuousLinearMapAt ℝ u.1).toLinearMap.comp u.2.1.toLinearMap
  have hE0_single : e.symmL ℝ u.1 (E₀ (Pi.single 0 1)) = (frameObserverProj u).1.2 :=
    e.symmL_continuousLinearMapAt hmem (frameBasisVec u 0)
  rw [fderiv_observerPullback_fiber_apply f u.1 E₀ (frameCoordVel u W) (hE0_single ▸ hf)]
  congr 1
  rw [hE0_single, frameCoordVel_def]
  refine congrArg (fderiv ℝ (fun z : TangentSpace I u.1 ↦ f ⟨u.1, z⟩) (frameObserverProj u).1.2) ?_
  change e.symmL ℝ u.1 (e.continuousLinearMapAt ℝ u.1 (u.2.1 (W.vertGen.1 *ᵥ Pi.single 0 1)) -
    christoffelMap (Module.finBasis ℝ E)
      (g.leviCivitaConnection.isCovariantDerivativeOn (s := e.baseSet)) u.1
      W.baseVec (e.continuousLinearMapAt ℝ u.1 (u.2.1 (Pi.single 0 1)))) =
    u.2.1 (W.vertGen.1 *ᵥ Pi.single 0 1) -
      e.symmL ℝ u.1 (christoffelMap (Module.finBasis ℝ E)
        (g.leviCivitaConnection.isCovariantDerivativeOn (s := e.baseSet)) u.1
        W.baseVec (e.continuousLinearMapAt ℝ u.1 (frameBasisVec u 0)))
  rw [map_sub, e.symmL_continuousLinearMapAt hmem]; rfl

/-- **Lemma 6(1) (`\label{fpsymm_UM}`)**: `Tπ_0(V_{ij}) = 0` for all spatial rotations
`V_{ij} = λ(X_{ij})` (`1 ≤ i, j ≤ n`). -/
theorem frameObserverProjPushforward_rotationVec
    (i j : Fin n) (u : RestrictedFrameBundle hg τ_or o) :
    frameObserverProjPushforward u (rotationVec i j u) = 0 := by
  refine doubleTangentVec_ext ?_ ?_
  · rw [rotationVec_def, frameFundamentalVec_def]; rfl
  · change u.2.1 (((rotationVec i j u).vertGen.1) *ᵥ Pi.single 0 1) = 0
    rw [rotationVec_def, frameFundamentalVec_def, lorentzGenerator_spatial_mulVec_single_zero,
      map_zero]

/-- **Lemma 6(1) (`\label{fpsymm_UM}`)**: `V_{ij}(π_0^* f) = 0` on `UM` for all spatial
rotations (`1 ≤ i, j ≤ n`). -/
theorem rotationVec_pullback_eq_zero
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {hg : IsLorentzianMetric n g} {τ_or : TimeOrientation g}
    {o : TauCeti.Manifold.Orientation I M (Fin (1 + n))}
    (f : TotalSpace E (TangentSpace I) → ℝ)
    (i j : Fin n) (u : RestrictedFrameBundle hg τ_or o) :
    observerDirectionalDeriv g f (frameObserverProj u).1
      (frameObserverProjPushforward u (rotationVec i j u)) = 0 := by
  rw [frameObserverProjPushforward_rotationVec]
  exact observerDirectionalDeriv_zero g f (frameObserverProj u).1

/-- **Lemma 6(1) (`\label{fpsymm_UM}`, first-order ambient form)**:
`V_{ij}(π_0^* f) = 0` everywhere on the ambient frame bundle for any `f : TM → ℝ`. -/
theorem rotationAmbientDeriv_observerPullback_eq_zero
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (f : TotalSpace E (TangentSpace I (M := M)) → ℝ)
    (i j : Fin n) (p : Σ x : M, AmbientFrameMap n I M x) :
    fundamentalAmbientDeriv g (lorentzGenerator n (Fin.natAdd 1 i) (Fin.natAdd 1 j))
      (observerPullback f) p = 0 := by
  rw [fundamentalAmbientDeriv_def, extendAmbientFrameDeriv_def]
  let e := trivializationAt E (TangentSpace I) p.1
  let E₀ : (Fin (1 + n) → ℝ) →ₗ[ℝ] E := (e.continuousLinearMapAt ℝ p.1).toLinearMap.comp p.2
  change mvfderiv I (fun y : M ↦ observerPullback f ⟨y, (e.symmL ℝ y).toLinearMap.comp E₀⟩) p.1 0 +
    fderiv ℝ (fun A : (Fin (1 + n) → ℝ) →L[ℝ] E ↦
      observerPullback f ⟨p.1, (e.symmL ℝ p.1).toLinearMap.comp (E₀ + A.toLinearMap)⟩) 0 _ = 0
  rw [map_zero, zero_add]
  refine fderiv_observerPullback_fiber_apply_eq_zero f p.1 _ _ ?_
  change e.continuousLinearMapAt ℝ p.1
      (p.2 ((lorentzGenerator n (Fin.natAdd 1 i) (Fin.natAdd 1 j)).1 *ᵥ Pi.single 0 1)) -
    christoffelMap (Module.finBasis ℝ E)
      (g.leviCivitaConnection.isCovariantDerivativeOn (s := e.baseSet)) p.1 (0 : E)
      (e.continuousLinearMapAt ℝ p.1 (p.2 (Pi.single 0 1))) = 0
  simp only [lorentzGenerator_spatial_mulVec_single_zero, map_zero, zero_apply, sub_zero]

/-- **Lemma 6(1) (`\label{fpsymm_UM}`, second-order ambient form)**:
`V_{ij}^2(π_0^* f) = 0` everywhere on the ambient frame bundle for any `f : TM → ℝ`. -/
theorem rotationSqDeriv_observerPullback_eq_zero
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (f : TotalSpace E (TangentSpace I (M := M)) → ℝ)
    (i j : Fin n) (p : Σ x : M, AmbientFrameMap n I M x) :
    rotationSqDeriv g i j (observerPullback f) p = 0 := by
  rw [rotationSqDeriv_def, fundamentalAmbientSq_def]
  have hinner :
      fundamentalAmbientDeriv g (lorentzGenerator n (Fin.natAdd 1 i) (Fin.natAdd 1 j))
        (observerPullback f) = fun _ ↦ (0 : ℝ) := by
    ext q; exact rotationAmbientDeriv_observerPullback_eq_zero g f i j q
  rw [hinner, fundamentalAmbientDeriv_def, extendAmbientFrameDeriv_def]
  change mvfderiv I (fun _ : M ↦ (0 : ℝ)) p.1 0 +
    fderiv ℝ (fun _ : (Fin (1 + n) → ℝ) →L[ℝ] E ↦ (0 : ℝ)) 0 _ = 0
  rw [map_zero, zero_add, fderiv_const_apply, zero_apply]

/-- **Lemma 6(2) (`\label{fpsymm_UM}`)**: `Tπ_0(H_0(u)) = L(π_0(u))` where `L` is the geodesic
spray on `UM`. -/
theorem frameObserverProjPushforward_basicZero
    (u : RestrictedFrameBundle hg τ_or o) :
    frameObserverProjPushforward u (frameBasicBasisVec 0 u) =
      geodesicSprayVec (frameObserverProj u).1 := by
  rw [frameBasicBasisVec_def, frameBasicVec_def]
  refine doubleTangentVec_ext ?_ ?_
  · dsimp only [frameObserverProjPushforward, geodesicSprayVec, frameObserverProj,
      LinearMap.coe_mk, AddHom.coe_mk]; rw [frameBasisVec_def]
  · dsimp only [frameObserverProjPushforward, geodesicSprayVec,
      LinearMap.coe_mk, AddHom.coe_mk]
    change u.2.1 ((0 : Matrix (Fin (1 + n)) (Fin (1 + n)) ℝ) *ᵥ Pi.single 0 1) = 0
    rw [Matrix.zero_mulVec, map_zero]

/-- **Lemma 6(2) (`\label{fpsymm_UM}`)**: `Tπ_0(H_0)(f)(π_0(u)) = (L f)(π_0(u))`. -/
theorem basicZero_pullback_eq
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {hg : IsLorentzianMetric n g} {τ_or : TimeOrientation g}
    {o : TauCeti.Manifold.Orientation I M (Fin (1 + n))}
    (f : TotalSpace E (TangentSpace I) → ℝ)
    (u : RestrictedFrameBundle hg τ_or o) :
    observerDirectionalDeriv g f (frameObserverProj u).1
      (frameObserverProjPushforward u (frameBasicBasisVec 0 u)) =
      observerDirectionalDeriv g f (frameObserverProj u).1
        (geodesicSprayVec (frameObserverProj u).1) := by
  rw [frameObserverProjPushforward_basicZero]

/-- **Lemma 6(2) (`\label{fpsymm_UM}`)**: `H_0(π_0^* f)(u) = (L f)(π_0(u))`. -/
theorem basicAmbientDeriv_observerPullback_eq
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {hg : IsLorentzianMetric n g} {τ_or : TimeOrientation g}
    {o : TauCeti.Manifold.Orientation I M (Fin (1 + n))}
    (f : TotalSpace E (TangentSpace I (M := M)) → ℝ)
    (u : RestrictedFrameBundle hg τ_or o)
    (hf : DifferentiableAt ℝ
      (fun z : TangentSpace I (frameObserverProj u).1.1 ↦
        f ⟨(frameObserverProj u).1.1, z⟩)
      (frameObserverProj u).1.2) :
    basicAmbientDeriv g (Pi.single 0 1) (observerPullback f) (toAmbientFrame u) =
      observerDirectionalDeriv g f (frameObserverProj u).1
        (geodesicSprayVec (frameObserverProj u).1) := by
  rw [basicAmbientDeriv_toAmbientFrame, frameVecFieldApply_def]
  change frameDirectionalDeriv (observerPullback f) u (frameBasicBasisVec 0 u) = _
  rw [frameDirectionalDeriv_observerPullback g f u hf, frameObserverProjPushforward_basicZero]

/-- **Lemma 6(3), boost square identity (`\label{fpsymm_UM}`)**:
For any `C²` function `f : TM → ℝ` and spatial index `i : Fin n`,
`V_i^2(π_0^* f)(u) = d^2_v f(u(e_i), u(e_i)) + d_v f(v)` at `v = u(e_0)`. -/
theorem boostSqDeriv_observerPullback
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {hg : IsLorentzianMetric n g} {τ_or : TimeOrientation g}
    {o : TauCeti.Manifold.Orientation I M (Fin (1 + n))}
    (f : TotalSpace E (TangentSpace I (M := M)) → ℝ)
    (u : RestrictedFrameBundle hg τ_or o)
    (hf : ContDiffAt ℝ 2 (fun z : E ↦ f ⟨u.1, z⟩) (frameBasisVec u 0))
    (i : Fin n) :
    boostSqDeriv g i (observerPullback f) (toAmbientFrame u) =
      fderiv ℝ (fun w : TangentSpace I u.1 ↦
        fderiv ℝ (fun z : TangentSpace I u.1 ↦ f ⟨u.1, z⟩) w (frameBasisVec u (Fin.natAdd 1 i)))
        (frameBasisVec u 0) (frameBasisVec u (Fin.natAdd 1 i)) +
      fderiv ℝ (fun z : TangentSpace I u.1 ↦ f ⟨u.1, z⟩)
        (frameBasisVec u 0) (frameBasisVec u 0) := by
  rw [boostSqDeriv_def, fundamentalAmbientSq_def]
  let Y := lorentzGenerator n 0 (Fin.natAdd 1 i)
  let e := trivializationAt E (TangentSpace I) u.1
  have hmem : u.1 ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) u.1
  let E₀ : (Fin (1 + n) → ℝ) →ₗ[ℝ] E :=
    (e.continuousLinearMapAt ℝ u.1).toLinearMap.comp u.2.1.toLinearMap
  let v₀ : E := frameBasisVec u 0
  let vᵢ : E := frameBasisVec u (Fin.natAdd 1 i)
  let g_f : E → ℝ := fun z ↦ f ⟨u.1, z⟩
  let Φ₀ : ((Fin (1 + n) → ℝ) →L[ℝ] E) →L[ℝ] E :=
    (e.symmL ℝ u.1).comp (ContinuousLinearMap.apply ℝ E (Pi.single 0 1))
  let Φᵢ : ((Fin (1 + n) → ℝ) →L[ℝ] E) →L[ℝ] E :=
    (e.symmL ℝ u.1).comp (ContinuousLinearMap.apply ℝ E (Pi.single (Fin.natAdd 1 i) 1))
  let α : ((Fin (1 + n) → ℝ) →L[ℝ] E) → E := fun A ↦ v₀ + Φ₀ A
  let β : ((Fin (1 + n) → ℝ) →L[ℝ] E) → E := fun A ↦ vᵢ + Φᵢ A
  have hdf_diff : DifferentiableAt ℝ (fderiv ℝ g_f) v₀ :=
    (hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hgf_ev : ∀ᶠ z in nhds v₀, DifferentiableAt ℝ g_f z :=
    ((hf.of_le (by norm_num)).eventually (by norm_num)).mono fun z hz ↦
      hz.differentiableAt one_ne_zero
  have hα : HasFDerivAt α Φ₀ 0 := by
    have h1 := (hasFDerivAt_const v₀ (0 : (Fin (1 + n) → ℝ) →L[ℝ] E)).add Φ₀.hasFDerivAt
    rw [zero_add] at h1; exact h1
  have hβ : HasFDerivAt β Φᵢ 0 := by
    have h1 := (hasFDerivAt_const vᵢ (0 : (Fin (1 + n) → ℝ) →L[ℝ] E)).add Φᵢ.hasFDerivAt
    rw [zero_add] at h1; exact h1
  have hα0 : α 0 = v₀ := by change v₀ + Φ₀ 0 = v₀; rw [map_zero, add_zero]
  have hβ0 : β 0 = vᵢ := by change vᵢ + Φᵢ 0 = vᵢ; rw [map_zero, add_zero]
  have hA_ev : ∀ᶠ A in nhds (0 : (Fin (1 + n) → ℝ) →L[ℝ] E),
      fundamentalAmbientDeriv g Y (observerPullback f)
        ⟨u.1, (e.symmL ℝ u.1).toLinearMap.comp (E₀ + A.toLinearMap)⟩ =
      fderiv ℝ g_f (α A) (β A) := by
    have hcont : ContinuousAt α 0 := hα.continuousAt
    rw [ContinuousAt, hα0] at hcont
    filter_upwards [hcont hgf_ev] with A hA
    let φ_A : AmbientFrameMap n I M u.1 := (e.symmL ℝ u.1).toLinearMap.comp (E₀ + A.toLinearMap)
    have hz_A : e.symmL ℝ u.1 (e.continuousLinearMapAt ℝ u.1 (φ_A (Pi.single 0 1))) = α A := by
      change e.symmL ℝ u.1 (e.continuousLinearMapAt ℝ u.1
        (e.symmL ℝ u.1 (E₀ (Pi.single 0 1) + A (Pi.single 0 1)))) = v₀ + Φ₀ A
      rw [e.continuousLinearMapAt_symmL hmem, map_add]
      exact congrArg (· + Φ₀ A) (e.symmL_continuousLinearMapAt hmem v₀)
    rw [fundamentalAmbientDeriv_observerPullback_eq g f Y u.1 φ_A (hz_A ▸ hA), hz_A]
    congr 1
    change e.symmL ℝ u.1 (e.continuousLinearMapAt ℝ u.1
      (e.symmL ℝ u.1 ((E₀ + A.toLinearMap) (Y.1 *ᵥ Pi.single 0 1)))) = β A
    rw [lorentzGenerator_boost_mulVec_single_zero, e.continuousLinearMapAt_symmL hmem]
    change e.symmL ℝ u.1
      (E₀ (Pi.single (Fin.natAdd 1 i) 1) + A (Pi.single (Fin.natAdd 1 i) 1)) = vᵢ + Φᵢ A
    rw [map_add]; exact congrArg (· + Φᵢ A) (e.symmL_continuousLinearMapAt hmem vᵢ)
  let dφ₀ : (Fin (1 + n) → ℝ) →L[ℝ] E := LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ e.continuousLinearMapAt ℝ u.1 (u.2.1 (Y.1 *ᵥ w)) -
        christoffelMap (Module.finBasis ℝ E)
          (g.leviCivitaConnection.isCovariantDerivativeOn (s := e.baseSet)) u.1 (0 : E)
          (e.continuousLinearMapAt ℝ u.1 (u.2.1 w))
      map_add' := fun _ _ ↦ by simp only [Matrix.mulVec_add, map_add]; abel
      map_smul' := fun _ _ ↦ by simp only [Matrix.mulVec_smul, map_smul, RingHom.id_apply]; module }
  rw [fundamentalAmbientDeriv_def, extendAmbientFrameDeriv_def]
  change mvfderiv I (fun y : M ↦ fundamentalAmbientDeriv g Y (observerPullback f)
      ⟨y, (e.symmL ℝ y).toLinearMap.comp E₀⟩) u.1 0 +
    fderiv ℝ (fun A : (Fin (1 + n) → ℝ) →L[ℝ] E ↦
      fundamentalAmbientDeriv g Y (observerPullback f)
        ⟨u.1, (e.symmL ℝ u.1).toLinearMap.comp (E₀ + A.toLinearMap)⟩) 0 dφ₀ = _
  rw [map_zero, zero_add, Filter.EventuallyEq.fderiv_eq hA_ev]
  have hcomp : HasFDerivAt (fun A ↦ fderiv ℝ g_f (α A) (β A))
      ((fderiv ℝ g_f (α 0)).comp Φᵢ + ((fderiv ℝ (fderiv ℝ g_f) v₀).comp Φ₀).flip (β 0)) 0 := by
    refine (HasFDerivAt.comp (0 : (Fin (1 + n) → ℝ) →L[ℝ] E) ?_ hα).clm_apply hβ
    rw [hα0]; exact hdf_diff.hasFDerivAt
  rw [hcomp.fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, hα0, hβ0]
  have hΦ0_dφ0 : Φ₀ dφ₀ = vᵢ := by
    change e.symmL ℝ u.1 (e.continuousLinearMapAt ℝ u.1 (u.2.1 (Y.1 *ᵥ Pi.single 0 1)) -
      christoffelMap (Module.finBasis ℝ E)
        (g.leviCivitaConnection.isCovariantDerivativeOn (s := e.baseSet)) u.1 (0 : E)
        (e.continuousLinearMapAt ℝ u.1 (u.2.1 (Pi.single 0 1)))) = vᵢ
    rw [map_zero, zero_apply, sub_zero, lorentzGenerator_boost_mulVec_single_zero,
      e.symmL_continuousLinearMapAt hmem]; rfl
  have hΦi_dφ0 : Φᵢ dφ₀ = v₀ := by
    change e.symmL ℝ u.1
      (e.continuousLinearMapAt ℝ u.1 (u.2.1 (Y.1 *ᵥ Pi.single (Fin.natAdd 1 i) 1)) -
        christoffelMap (Module.finBasis ℝ E)
          (g.leviCivitaConnection.isCovariantDerivativeOn (s := e.baseSet)) u.1 (0 : E)
          (e.continuousLinearMapAt ℝ u.1 (u.2.1 (Pi.single (Fin.natAdd 1 i) 1)))) = v₀
    rw [map_zero, zero_apply, sub_zero, lorentzGenerator_boost_mulVec_single_natAdd,
      e.symmL_continuousLinearMapAt hmem]; rfl
  change fderiv ℝ g_f v₀ (Φᵢ dφ₀) + fderiv ℝ (fderiv ℝ g_f) v₀ (Φ₀ dφ₀) vᵢ =
    fderiv ℝ (fun w : E ↦ fderiv ℝ g_f w vᵢ) v₀ vᵢ + fderiv ℝ g_f v₀ v₀
  rw [hΦ0_dφ0, hΦi_dφ0, add_comm]
  congr 1
  have h2nd : HasFDerivAt (fun w : E ↦ fderiv ℝ g_f w vᵢ)
      ((fderiv ℝ (fderiv ℝ g_f) v₀).flip vᵢ) v₀ := by
    simpa using hdf_diff.hasFDerivAt.clm_apply (hasFDerivAt_const vᵢ v₀)
  rw [h2nd.fderiv, ContinuousLinearMap.flip_apply]

/-- **Lemma 6(3), boost sum identity (`\label{fpsymm_UM}`)**:
`∑_{i=1}^n V_i^2(π_0^* f)(u) = (Δ^{\mathrm{ver}} f)(π_0(u))` for any `C²` function `f : TM → ℝ`. -/
theorem boostSqDeriv_sum_observerPullback_eq
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {hg : IsLorentzianMetric n g} {τ_or : TimeOrientation g}
    {o : TauCeti.Manifold.Orientation I M (Fin (1 + n))}
    (f : TotalSpace E (TangentSpace I (M := M)) → ℝ)
    (u : RestrictedFrameBundle hg τ_or o)
    (hf : ContDiffAt ℝ 2 (fun z : E ↦ f ⟨u.1, z⟩) (frameBasisVec u 0)) :
    ∑ i : Fin n, boostSqDeriv g i (observerPullback f) (toAmbientFrame u) =
      verticalLaplacianAtFrame f u := by
  rw [verticalLaplacianAtFrame_def,
    Finset.sum_congr rfl (fun i _ ↦ boostSqDeriv_observerPullback g f u hf i),
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Lemma 6(3), first equality (`\label{fpsymm_UM}`)**:
`𝒞(π_0^* f) = -∑_{i=1}^n V_i^2(π_0^* f)` unconditionally on the ambient frame bundle. -/
theorem casimir_observerPullback_eq_neg_boostSq_sum
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (f : TotalSpace E (TangentSpace I (M := M)) → ℝ)
    (p : Σ x : M, AmbientFrameMap n I M x) :
    frameCasimirOp g (observerPullback f) p =
      -∑ i : Fin n, boostSqDeriv g i (observerPullback f) p := by
  rw [frameCasimirOp_eq_rotation_sub_boost,
    Finset.sum_eq_zero (fun q _ ↦ rotationSqDeriv_observerPullback_eq_zero g f q.1 q.2 p),
    zero_sub]

/-- **Lemma 6(3), second equality (`\label{fpsymm_UM}`)**:
`𝒞(π_0^* f)(u) = -(Δ^{\mathrm{ver}} f)(π_0(u))` for any `C²` function `f : TM → ℝ`. -/
theorem casimir_observerPullback_eq_neg_verticalLaplacian
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {hg : IsLorentzianMetric n g} {τ_or : TimeOrientation g}
    {o : TauCeti.Manifold.Orientation I M (Fin (1 + n))}
    (f : TotalSpace E (TangentSpace I (M := M)) → ℝ)
    (u : RestrictedFrameBundle hg τ_or o)
    (hf : ContDiffAt ℝ 2 (fun z : E ↦ f ⟨u.1, z⟩) (frameBasisVec u 0)) :
    frameCasimirOp g (observerPullback f) (toAmbientFrame u) =
      -verticalLaplacianAtFrame f u := by
  rw [casimir_observerPullback_eq_neg_boostSq_sum g f (toAmbientFrame u),
    boostSqDeriv_sum_observerPullback_eq g f u hf]

/-! ### 4. Complete Lift `ξ^{ct}`, Corollary 7 (`\label{corolarioFP}`) & Killing Conservation
(`\label{conservado}`) -/

/-- The complete lift `ξ^{\mathrm{ct}} ∈ \mathfrak{X}(TM)` of a vector field `ξ ∈ \mathfrak{X}(M)`
expressed in the Levi-Civita splitting `TTM = HTM ⊕ VTM` as `(ξ(x), ∇_v ξ)` (whose local
coordinate form is `ξ^μ ∂_{x^μ} + v^ν (∂ξ^μ / ∂x^ν) ∂_{v^μ}`). -/
@[expose] def tangentCompleteLift
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (ξ : ∀ x : M, TangentSpace I x)
    (v : TotalSpace E (TangentSpace I (M := M))) : DoubleTangentVec (I := I) v.1 :=
  ⟨ξ v.1, g.leviCivitaConnection ξ v.1 v.2⟩

/-- When `ξ` is a Killing vector field, `ξ^{\mathrm{ct}}(v)` is tangent to `UM` for all
`v ∈ UM` (`g(v, ∇_v ξ) = 0`). -/
theorem tangentCompleteLift_isUnitObserverTangent
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {ξ : ∀ x : M, TangentSpace I x}
    (hξ_kill : g.IsKillingField g.leviCivitaConnection ξ)
    (v : TotalSpace E (TangentSpace I (M := M))) :
    IsUnitObserverTangent g v (tangentCompleteLift g ξ v) := by
  dsimp only [IsUnitObserverTangent, tangentCompleteLift]
  have hkill := (g.isKillingField_iff_apply g.leviCivitaConnection ξ).mp hξ_kill v.1 v.2 v.2
  have hsym := g.apply_comm v.1 (g.leviCivitaConnection ξ v.1 v.2) v.2
  linarith

/-- Compatibility of complete lifts under `π_0 : SO⁺(M) → UM` (Section 2.4, line 510):
`Tπ_0(ξ^c(u)) = ξ^{\mathrm{ct}}(π_0(u))`. -/
theorem frameObserverProjPushforward_killingCompleteLift
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {hg : IsLorentzianMetric n g} {τ_or : TimeOrientation g}
    {o : TauCeti.Manifold.Orientation I M (Fin (1 + n))}
    {ξ : ∀ x : M, TangentSpace I x}
    (hξ_kill : g.IsKillingField g.leviCivitaConnection ξ)
    (u : RestrictedFrameBundle hg τ_or o) :
    frameObserverProjPushforward u (frameKillingCompleteLift g hξ_kill u) =
      tangentCompleteLift g ξ (frameObserverProj u).1 := by
  rw [frameKillingCompleteLift_def]
  refine doubleTangentVec_ext ?_ ?_
  · dsimp only [frameObserverProjPushforward, tangentCompleteLift,
      frameObserverProj, LinearMap.coe_mk, AddHom.coe_mk]
  · dsimp only [frameObserverProjPushforward, tangentCompleteLift,
      frameObserverProj, LinearMap.coe_mk, AddHom.coe_mk]
    apply u.2.1.symm.injective
    rw [u.2.1.symm_apply_apply]
    ext I₀
    rw [Matrix.mulVec_single, Pi.smul_apply, Matrix.col_apply, op_smul_eq_smul, smul_eq_mul,
      one_mul, killingFrameEndo_apply]; rfl

/-- The Fokker–Planck equation `(L - (σ² / 2) Δ^{\mathrm{ver}}) f = 0` on the unit future
observer bundle `UM` (`Corollary 7`, `\label{corolarioFP}`). -/
def SatisfiesObserverFokkerPlanck
    (σ : ℝ) (f : TotalSpace E (TangentSpace I (M := M)) → ℝ) : Prop :=
  ∀ u : RestrictedFrameBundle hg τ_or o,
    observerDirectionalDeriv g f (frameObserverProj u).1
        (geodesicSprayVec (frameObserverProj u).1) -
      (σ ^ 2 / 2) * verticalLaplacianAtFrame f u = 0

/-- **Corollary 7 (`\label{corolarioFP}`, Fokker–Planck equivalence)**:
For any `C²` function `f : TM → ℝ`, the observer Fokker–Planck equation
`(L - (σ² / 2) Δ^{\mathrm{ver}}) f = 0` on `UM` is equivalent to the frame-bundle
Fokker–Planck equation `(H_0 - (σ² / 2) ∑_{i=1}^n V_i^2) (π_0^* f) = 0` on `SO⁺(M)`. -/
theorem observerFP_iff_frameFP_pullback
    (σ : ℝ)
    (f : TotalSpace E (TangentSpace I (M := M)) → ℝ)
    (hf : ∀ u : RestrictedFrameBundle hg τ_or o,
      ContDiffAt ℝ 2 (fun z : E ↦ f ⟨u.1, z⟩) (frameBasisVec u 0)) :
    SatisfiesObserverFokkerPlanck (hg := hg) (τ_or := τ_or) (o := o) σ f ↔
      SatisfiesFrameFokkerPlanck (hg := hg) (τ_or := τ_or) (o := o) σ
        (observerPullback f) := by
  dsimp only [SatisfiesObserverFokkerPlanck]
  rw [satisfiesFrameFokkerPlanck_def]
  refine forall_congr' fun u ↦ ?_
  rw [basicAmbientDeriv_observerPullback_eq g f u ((hf u).differentiableAt (by decide)),
    boostSqDeriv_sum_observerPullback_eq g f u (hf u)]

/-- **Corollary 7 (`\label{corolarioFP}`, Casimir equivalence)**:
For any `C²` function `f : TM → ℝ`, the observer Fokker–Planck equation
`(L - (σ² / 2) Δ^{\mathrm{ver}}) f = 0` on `UM` is equivalent to
`(H_0 + (σ² / 2) 𝒞) (π_0^* f) = 0` on `SO⁺(M)`. -/
theorem observerFP_iff_frameCasimir_pullback
    (σ : ℝ)
    (f : TotalSpace E (TangentSpace I (M := M)) → ℝ)
    (hf : ∀ u : RestrictedFrameBundle hg τ_or o,
      ContDiffAt ℝ 2 (fun z : E ↦ f ⟨u.1, z⟩) (frameBasisVec u 0)) :
    SatisfiesObserverFokkerPlanck (hg := hg) (τ_or := τ_or) (o := o) σ f ↔
      ∀ u : RestrictedFrameBundle hg τ_or o,
        basicAmbientDeriv g (Pi.single 0 1) (observerPullback f) (toAmbientFrame u) +
          (σ ^ 2 / 2) * frameCasimirOp g (observerPullback f) (toAmbientFrame u) = 0 := by
  dsimp only [SatisfiesObserverFokkerPlanck]
  refine forall_congr' fun u ↦ ?_
  rw [basicAmbientDeriv_observerPullback_eq g f u ((hf u).differentiableAt (by decide)),
    casimir_observerPullback_eq_neg_verticalLaplacian g f u (hf u), mul_neg, ← sub_eq_add_neg]

/-- **Corollary 7 (`\label{corolarioFP}`, complete-lift pullback)**:
For any Killing vector field `ξ` and fiberwise-differentiable `f : TM → ℝ`,
`𝓛_{ξ^c}(π_0^* f)(u) = (𝓛_{ξ^{\mathrm{ct}}} f)(π_0(u))`. -/
theorem killingCompleteLiftAmbientDeriv_observerPullback_eq
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {hg : IsLorentzianMetric n g} {τ_or : TimeOrientation g}
    {o : TauCeti.Manifold.Orientation I M (Fin (1 + n))}
    {ξ : ∀ x : M, TangentSpace I x}
    (hξ_kill : g.IsKillingField g.leviCivitaConnection ξ)
    (f : TotalSpace E (TangentSpace I (M := M)) → ℝ)
    (u : RestrictedFrameBundle hg τ_or o)
    (hf : DifferentiableAt ℝ
      (fun z : TangentSpace I u.1 ↦ f ⟨u.1, z⟩) (frameBasisVec u 0)) :
    killingCompleteLiftAmbientDeriv g ξ (observerPullback f) (toAmbientFrame u) =
      observerDirectionalDeriv g f (frameObserverProj u).1
        (tangentCompleteLift g ξ (frameObserverProj u).1) := by
  rw [killingCompleteLiftAmbientDeriv_toAmbientFrame g hξ_kill, frameVecFieldApply_def,
    frameDirectionalDeriv_observerPullback g f u hf,
    frameObserverProjPushforward_killingCompleteLift g hξ_kill u]

/-- **Corollary 7 (`\label{corolarioFP}`, Killing-symmetry equivalence)**:
For any Killing vector field `ξ` and fiberwise-differentiable `f : TM → ℝ`,
`𝓛_{ξ^{\mathrm{ct}}} f = 0` on `UM` is equivalent to `𝓛_{ξ^c}(π_0^* f) = 0` on `SO⁺(M)`. -/
theorem observerKillingSymmetric_iff_frameKillingSymmetric_pullback
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {hg : IsLorentzianMetric n g} {τ_or : TimeOrientation g}
    {o : TauCeti.Manifold.Orientation I M (Fin (1 + n))}
    {ξ : ∀ x : M, TangentSpace I x}
    (hξ_kill : g.IsKillingField g.leviCivitaConnection ξ)
    (f : TotalSpace E (TangentSpace I (M := M)) → ℝ)
    (hf : ∀ u : RestrictedFrameBundle hg τ_or o,
      DifferentiableAt ℝ
        (fun z : TangentSpace I u.1 ↦ f ⟨u.1, z⟩) (frameBasisVec u 0)) :
    (∀ u : RestrictedFrameBundle hg τ_or o,
      observerDirectionalDeriv g f (frameObserverProj u).1
        (tangentCompleteLift g ξ (frameObserverProj u).1) = 0) ↔
    (∀ u : RestrictedFrameBundle hg τ_or o,
      killingCompleteLiftAmbientDeriv g ξ (observerPullback f) (toAmbientFrame u) = 0) := by
  refine forall_congr' fun u ↦ ?_
  rw [killingCompleteLiftAmbientDeriv_observerPullback_eq g hξ_kill f u (hf u)]

/-- The Killing conserved quantity `C^ξ : TM → ℝ`, `v ↦ g(v, ξ(p(v)))` on the tangent bundle. -/
def observerKillingConserved
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (ξ : ∀ x : M, TangentSpace I x)
    (v : TotalSpace E (TangentSpace I (M := M))) : ℝ :=
  g v.1 v.2 (ξ v.1)

/-- **Killing conservation along geodesics (`\label{conservado}`, `𝓛_L C^ξ = 0`)**:
Along any geodesic `γ` of `(M, g)` on an open set `sSet`, the quantity
`C^ξ(γ(s), γ'(s)) = g(γ'(s), ξ(γ(s)))` has zero derivative (`𝓛_L C^ξ = 0`). -/
theorem hasDerivWithinAt_observerKillingConserved_zero
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {ξ : ∀ x : M, TangentSpace I x}
    (hξ_kill : g.IsKillingField g.leviCivitaConnection ξ)
    (hξ_smooth : MDiff (T% ξ))
    {γ : ℝ → M} {sSet : Set ℝ} {s : ℝ}
    (hs : IsOpen sSet) (hs_mem : s ∈ sSet)
    (hgeo : g.IsPseudoGeodesicCurveOn γ sSet)
    (hγ_smooth : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ sSet)
    (hvel_smooth : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞
      (fun r ↦ TotalSpace.mk' E (γ r) (curveVelocityWithin I γ sSet r)) sSet) :
    HasDerivWithinAt
      (fun r ↦ observerKillingConserved g ξ ⟨γ r, curveVelocityWithin I γ sSet r⟩)
      0 sSet s := by
  have hmem := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ s)
  have hγ_mdiff := hγ_smooth.mdifferentiableOn (by simp)
  have hvel_diff := hvel_smooth.mdifferentiableOn (by simp)
  have hξ_along : MDifferentiableOn 𝓘(ℝ, ℝ) I.tangent
      (fun r ↦ TotalSpace.mk' E (γ r) (ξ (γ r))) sSet := fun r hr ↦
    (hξ_smooth (γ r)).comp_mdifferentiableWithinAt r (hγ_mdiff r hr)
  have hprod := g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible
    |>.hasDerivWithinAt_apply_alongCurveWithin (hγ_mdiff s hs_mem)
      (differentiableWithinAt_sectionCoord γ _ (hvel_diff s hs_mem) hmem)
      (differentiableWithinAt_sectionCoord γ _ (hξ_along s hs_mem) hmem)
  have hξ_pull := g.leviCivitaConnection.alongCurveWithin_pullback γ ξ
    (hs.uniqueDiffOn s hs_mem) (hasMFDerivWithinAt_curveVelocityWithin (hγ_mdiff s hs_mem))
    (hξ_smooth (γ s))
  have hkill := (g.isKillingField_iff_apply g.leviCivitaConnection ξ).mp hξ_kill
    (γ s) (curveVelocityWithin I γ sSet s) (curveVelocityWithin I γ sSet s)
  have hsym := g.apply_comm (γ s)
    (g.leviCivitaConnection ξ (γ s) (curveVelocityWithin I γ sSet s))
    (curveVelocityWithin I γ sSet s)
  have hkill_half : g (γ s) (curveVelocityWithin I γ sSet s)
      (g.leviCivitaConnection ξ (γ s) (curveVelocityWithin I γ sSet s)) = 0 := by linarith
  rwa [← accelerationWithin_def, hgeo.accelerationWithin_eq_zero s hs_mem,
    map_zero, zero_apply, zero_add, hξ_pull, hkill_half] at hprod

end ObserverBundle

end Papers.arxiv_2403_12270
