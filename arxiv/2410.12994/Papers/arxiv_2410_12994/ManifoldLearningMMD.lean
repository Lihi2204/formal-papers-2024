module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachary Grey, Nicholas Fisher, Andrew
   Glaws, "Explainable Binary Classification of Separable Shape Ensembles", arXiv:2410.12994
   (v1), https://arxiv.org/abs/2410.12994v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2410_12994/README.md.
-/

public import Papers.arxiv_2410_12994.CyclicProcrustes
public import Mathlib.Analysis.InnerProductSpace.Reproducing
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Ensemble Manifold Learning, Product Maximum Mean Discrepancy, and Decision Landscapes

Formalization of Sections 3.4, 3.5, and 4.1 (lines 758–917) of Zachary Grey, Nicholas Fisher, and
Andrew Glaws, *"Explainable Binary Classification of Separable Shape Ensembles"*
(`arXiv:2410.12994v1`):

- **Section 3.4 (Ensemble Manifold Learning)**: `grassmannLocalSection`, `tangentPCACoords`,
  `tangentPCAProj`, SRQD Grassmannian equivalences
  `SRQDData.posGrassmannClass_V_tilde_eq_undulation` and
  `SRQDData.grassmannClass_V_tilde_eq_undulation`, `grassmannLocalSection_toFiniteGrassmannian`
  into `TauCeti.finiteGrassmannian ℝ d n`, 3-stage pipeline inverting `separableShapeTensor`
  (`ensembleSeparableShapeTensor_rightInverse`), `symmMatrixSubmodule`, `sym2LinearEquivFin3`,
  `sym2FrobeniusIsometry_norm_sq`, and `normalCoordEquivFinAdd3`.
- **Section 3.5 (MMD, Native `RKHS`, `pMMD` & Truth Table 1)**: `mmd`, `rkhsUnitBall`,
  `meanEmbedding`, `mmd_rkhsUnitBall_sq_eq_kernelExpect`, native `[RKHS ℝ H Ω ℝ]` unit ball
  `rkhsNativeUnitBall` and `mmd_rkhsNativeUnitBall_sq_eq_kernel`, `pMMD`,
  `separable_de_morgan_iff`, `IsCharacteristicClass`, `truthTable1_all_cases`,
  `truthTable1_realization_all_four_cases`, `isCharacteristicClass_rkhsUnitBall_single`, and
  `pMMD_characteristic_fin2_fin3_witness`.
- **Section 4.1 (Decision Landscapes)**: `decisionAmbiguity` and `empiricalAcceptProb`.
-/

public noncomputable section

open scoped Matrix InnerProductSpace ENNReal NNReal MeasureTheory

namespace Papers.arxiv_2410_12994

/-! ### 1. Ensemble Manifold Learning and Normal Coordinates (Section 3.4) -/

section EnsembleManifoldLearning

/-- Local Grassmannian section `G_r = {X ∈ Gr | ∃ t ∈ ℝ^r, X = Exp_{[V_0]}(E_r t)}`. -/
@[expose] def grassmannLocalSection {Gr : Type*} {m r : ℕ} (expMap : (Fin m → ℝ) → Gr)
    (E_r : Matrix (Fin m) (Fin r) ℝ) : Set Gr :=
  {X | ∃ t : Fin r → ℝ, X = expMap (E_r *ᵥ t)}
/-- Definitional expansion of `grassmannLocalSection`. -/
theorem grassmannLocalSection_def {Gr : Type*} {m r : ℕ} (expMap : (Fin m → ℝ) → Gr)
    (E_r : Matrix (Fin m) (Fin r) ℝ) :
    grassmannLocalSection expMap E_r = {X | ∃ t : Fin r → ℝ, X = expMap (E_r *ᵥ t)} := rfl
@[grind =] theorem mem_grassmannLocalSection_iff {Gr : Type*} {m r : ℕ}
    (expMap : (Fin m → ℝ) → Gr) (E_r : Matrix (Fin m) (Fin r) ℝ) (X : Gr) :
    X ∈ grassmannLocalSection expMap E_r ↔ ∃ t : Fin r → ℝ, X = expMap (E_r *ᵥ t) := Iff.rfl
/-- Tangent-PCA normal coordinate projection `t = E_rᵀ v ∈ ℝ^r` of `v ∈ ℝ^m`. -/
@[expose] def tangentPCACoords {m r : ℕ} (E_r : Matrix (Fin m) (Fin r) ℝ) (v : Fin m → ℝ) :
    Fin r → ℝ :=
  E_rᵀ *ᵥ v
/-- Definitional expansion of `tangentPCACoords`. -/
theorem tangentPCACoords_def {m r : ℕ} (E_r : Matrix (Fin m) (Fin r) ℝ) (v : Fin m → ℝ) :
    tangentPCACoords E_r v = E_rᵀ *ᵥ v := rfl
@[simp, grind =] theorem tangentPCACoords_apply {m r : ℕ} (E_r : Matrix (Fin m) (Fin r) ℝ)
    (v : Fin m → ℝ) (j : Fin r) : tangentPCACoords E_r v j = ∑ i : Fin m, E_r i j * v i := by
  simp [tangentPCACoords, Matrix.mulVec, dotProduct]
/-- When `E_rᵀ * E_r = I_r`, `tangentPCACoords E_r` is a left inverse of `t ↦ E_r *ᵥ t`. -/
theorem tangentPCACoords_mulVec {m r : ℕ} {E_r : Matrix (Fin m) (Fin r) ℝ}
    (hE : E_rᵀ * E_r = 1) (t : Fin r → ℝ) : tangentPCACoords E_r (E_r *ᵥ t) = t := by
  rw [tangentPCACoords, Matrix.mulVec_mulVec, hE, Matrix.one_mulVec]
/-- When `E_rᵀ * E_r = I_r`, the tangent embedding `t ↦ E_r *ᵥ t` preserves the `ℓ^2` norm. -/
theorem norm_toLp_mulVec_of_transpose_mul_self {m r : ℕ} {E_r : Matrix (Fin m) (Fin r) ℝ}
    (hE : E_rᵀ * E_r = 1) (t : Fin r → ℝ) :
    ‖WithLp.toLp 2 (E_r *ᵥ t)‖ = ‖WithLp.toLp 2 t‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, PiLp.inner_apply,
    PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial]
  change (E_r *ᵥ t) ⬝ᵥ (E_r *ᵥ t) = t ⬝ᵥ t
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, hE, Matrix.vecMul_one]
/-- Orthogonal tangent projection `v ↦ E_r E_rᵀ v` onto `range(E_r)`. -/
@[expose] def tangentPCAProj {m r : ℕ} (E_r : Matrix (Fin m) (Fin r) ℝ) (v : Fin m → ℝ) :
    Fin m → ℝ :=
  E_r *ᵥ tangentPCACoords E_r v
/-- Definitional expansion of `tangentPCAProj`. -/
theorem tangentPCAProj_def {m r : ℕ} (E_r : Matrix (Fin m) (Fin r) ℝ) (v : Fin m → ℝ) :
    tangentPCAProj E_r v = E_r *ᵥ tangentPCACoords E_r v := rfl
/-- When `E_rᵀ * E_r = I_r`, `tangentPCAProj E_r` is idempotent. -/
theorem tangentPCAProj_idem {m r : ℕ} {E_r : Matrix (Fin m) (Fin r) ℝ}
    (hE : E_rᵀ * E_r = 1) (v : Fin m → ℝ) :
    tangentPCAProj E_r (tangentPCAProj E_r v) = tangentPCAProj E_r v := by
  unfold tangentPCAProj; rw [tangentPCACoords_mulVec hE]
/-- Oriented Grassmannian quotient `ℝ^{n × d} / GL_+(d, ℝ)` via `posGlRightSetoid`. -/
@[expose] def PosGrassmannQuotient (n d : ℕ) : Type := Quotient (posGlRightSetoid n d)
/-- Oriented Grassmannian equivalence class `[X]_+ ∈ PosGrassmannQuotient n d`. -/
@[expose] def posGrassmannClass {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) :
    PosGrassmannQuotient n d :=
  Quotient.mk (posGlRightSetoid n d) X
/-- Two matrices define the same oriented Grassmannian class iff `posGlRightEquiv X Y`. -/
theorem posGrassmannClass_eq_iff {n d : ℕ} {X Y : Matrix (Fin n) (Fin d) ℝ} :
    posGrassmannClass X = posGrassmannClass Y ↔ posGlRightEquiv X Y := Quotient.eq
/-- When `0 < S.A.det` (`A ∈ SO(d)`), `[V_tilde]_+ = [X_tilde]_+` in `PosGrassmannQuotient n d`. -/
theorem SRQDData.posGrassmannClass_V_tilde_eq_undulation {n d : ℕ} (S : SRQDData n d)
    (hA : 0 < S.A.det) : posGrassmannClass S.V_tilde = posGrassmannClass S.undulation := by
  rw [posGrassmannClass_eq_iff, posGlRightEquiv_def]
  exact ⟨S.Aᵀ, by rwa [mem_posDetGLSet_iff, Matrix.det_transpose], S.undulation_def⟩
/-- For every SRQD `S : SRQDData n d`, `[V_tilde] = [X_tilde]` in `GrassmannQuotient n d`. -/
theorem SRQDData.grassmannClass_V_tilde_eq_undulation {n d : ℕ} (S : SRQDData n d) :
    grassmannClass S.V_tilde = grassmannClass S.undulation := by
  rw [grassmannClass_eq_iff, glRightEquiv_def]
  exact ⟨S.Aᵀ, transpose_mem_glMatrixSet (orthogonalGroup_subset_glMatrixSet d S.A_mem_orthogonal),
    S.undulation_def⟩

/-- `S.V_tilde` and `S.undulation` project to the same subspace in
`TauCeti.finiteGrassmannian ℝ d n`. -/
theorem SRQDData.noncompactStiefelToFiniteGrassmannian_V_tilde_eq_undulation {n d : ℕ}
    (S : SRQDData n d) :
    noncompactStiefelToFiniteGrassmannian ⟨S.V_tilde, S.V_tilde_mem_noncompactStiefel⟩ =
      noncompactStiefelToFiniteGrassmannian ⟨S.undulation, S.undulation_mem_noncompactStiefel⟩ := by
  rw [← noncompactStiefelQuotientEquivFiniteGrassmannian_mk,
    ← noncompactStiefelQuotientEquivFiniteGrassmannian_mk]
  exact congrArg _
    (Quotient.sound (grassmannClass_eq_iff.mp S.grassmannClass_V_tilde_eq_undulation))

/-- Canonical bridge mapping a full-column-rank tangent-PCA section into
`TauCeti.finiteGrassmannian ℝ d n` via `noncompactStiefelQuotientEquivFiniteGrassmannian`. -/
@[expose] def grassmannLocalSection_toFiniteGrassmannian {n d m r : ℕ}
    (expMap : (Fin m → ℝ) → {X : Matrix (Fin n) (Fin d) ℝ // X ∈ noncompactStiefel n d})
    (E_r : Matrix (Fin m) (Fin r) ℝ) : Set (TauCeti.finiteGrassmannian ℝ d n) :=
  noncompactStiefelQuotientEquivFiniteGrassmannian n d ''
    grassmannLocalSection (fun v ↦ (⟦expMap v⟧ : NoncompactStiefelQuotient n d)) E_r
/-- Definitional expansion of `grassmannLocalSection_toFiniteGrassmannian`. -/
theorem grassmannLocalSection_toFiniteGrassmannian_def {n d m r : ℕ}
    (expMap : (Fin m → ℝ) → {X : Matrix (Fin n) (Fin d) ℝ // X ∈ noncompactStiefel n d})
    (E_r : Matrix (Fin m) (Fin r) ℝ) :
    grassmannLocalSection_toFiniteGrassmannian expMap E_r =
      noncompactStiefelQuotientEquivFiniteGrassmannian n d ''
        grassmannLocalSection (fun v ↦ (⟦expMap v⟧ : NoncompactStiefelQuotient n d)) E_r := rfl

@[grind =]
theorem mem_grassmannLocalSection_toFiniteGrassmannian_iff {n d m r : ℕ}
    (expMap : (Fin m → ℝ) → {X : Matrix (Fin n) (Fin d) ℝ // X ∈ noncompactStiefel n d})
    (E_r : Matrix (Fin m) (Fin r) ℝ) (W : TauCeti.finiteGrassmannian ℝ d n) :
    W ∈ grassmannLocalSection_toFiniteGrassmannian expMap E_r ↔
      ∃ t : Fin r → ℝ, W = noncompactStiefelToFiniteGrassmannian (expMap (E_r *ᵥ t)) := by
  constructor
  · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
    exact ⟨t, (noncompactStiefelQuotientEquivFiniteGrassmannian_mk _).symm⟩
  · rintro ⟨t, rfl⟩
    exact ⟨⟦expMap (E_r *ᵥ t)⟧, ⟨t, rfl⟩,
      noncompactStiefelQuotientEquivFiniteGrassmannian_mk _⟩

/-- Stage 1 of the ensemble pipeline: maps SRQDs `{S_q}` to polar pairs `{(X_tilde_q, P_q)}`. -/
@[expose] def ensembleSRQDPolarStage {N n d : ℕ} (S : Fin N → SRQDData n d) (q : Fin N) :
    Matrix (Fin n) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ := ((S q).undulation, (S q).scale)

/-- Stage 2 of the ensemble pipeline: projects `(X_tilde_q, P_q)` to `([X_tilde_q], P_q)`. -/
@[expose] def ensembleQuotientScaleStage {N n d : ℕ} {Gr : Type*}
    (quotMap : Matrix (Fin n) (Fin d) ℝ → Gr)
    (polarPairs : Fin N → Matrix (Fin n) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ) (q : Fin N) :
    Gr × Matrix (Fin d) (Fin d) ℝ := (quotMap (polarPairs q).1, (polarPairs q).2)

/-- Stage 3 of the ensemble pipeline: maps `([X_tilde_q], P_q)` to `(t_q, l_q) ∈ ℝ^r × ℝ^k`. -/
@[expose] def ensembleNormalCoordsStage {N d m r k : ℕ} {Gr : Type*}
    (logUndulation : Gr → Fin m → ℝ) (E_r : Matrix (Fin m) (Fin r) ℝ)
    (logScale : Matrix (Fin d) (Fin d) ℝ → Fin k → ℝ)
    (manifoldPairs : Fin N → Gr × Matrix (Fin d) (Fin d) ℝ) (q : Fin N) :
    (Fin r → ℝ) × (Fin k → ℝ) :=
  (tangentPCACoords E_r (logUndulation (manifoldPairs q).1), logScale (manifoldPairs q).2)

/-- Stage 1 polar product recovers the weighted preshape `W^{1/2} T_{n, q} = X_tilde_q P_q`. -/
theorem ensembleSRQDPolarStage_mul_eq {N n d : ℕ} (S : Fin N → SRQDData n d) (q : Fin N) :
    (ensembleSRQDPolarStage S q).1 * (ensembleSRQDPolarStage S q).2 =
      sqrtWeightDiag (S q).w * (S q).T_n := ((S q).weighted_polar_decomp).symm

/-- Stage 3 right-inverse property on local sections `G_r × P`. -/
theorem ensembleNormalCoordsStage_rightInverse {N d m r k : ℕ} {Gr : Type*}
    (expMap : (Fin m → ℝ) → Gr) (logUndulation : Gr → Fin m → ℝ)
    (hlogU : ∀ v : Fin m → ℝ, logUndulation (expMap v) = v)
    {E_r : Matrix (Fin m) (Fin r) ℝ} (hE : E_rᵀ * E_r = 1)
    (P : (Fin k → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (logScale : Matrix (Fin d) (Fin d) ℝ → Fin k → ℝ)
    (hlogP : ∀ l : Fin k → ℝ, logScale (P l) = l)
    (t : Fin N → Fin r → ℝ) (l : Fin N → Fin k → ℝ) (q : Fin N) :
    ensembleNormalCoordsStage logUndulation E_r logScale
        (fun i ↦ (expMap (E_r *ᵥ t i), P (l i))) q = (t q, l q) := by
  dsimp [ensembleNormalCoordsStage]; rw [hlogU, tangentPCACoords_mulVec hE, hlogP]

/-- **Right-inverse recovery of `separableShapeTensor`**: projecting `separableShapeTensor`
(`P (l q) ∈ spdCone d`) through Stages 2 and 3 recovers `(t q, l q)`. -/
theorem ensembleSeparableShapeTensor_rightInverse {N n d m r k : ℕ}
    (X_lift : (Fin m → ℝ) → Matrix (Fin n) (Fin d) ℝ)
    (logUndulation : GrassmannQuotient n d → Fin m → ℝ)
    (hlogU : ∀ v : Fin m → ℝ, logUndulation (grassmannClass (X_lift v)) = v)
    {E_r : Matrix (Fin m) (Fin r) ℝ} (hE : E_rᵀ * E_r = 1)
    (P : (Fin k → ℝ) → Matrix (Fin d) (Fin d) ℝ) (hP : ∀ l : Fin k → ℝ, P l ∈ spdCone d)
    (logScale : Matrix (Fin d) (Fin d) ℝ → Fin k → ℝ)
    (hlogP : ∀ l : Fin k → ℝ, logScale (P l) = l)
    (t : Fin N → Fin r → ℝ) (l : Fin N → Fin k → ℝ) (q : Fin N) :
    let X_tilde := fun s : Fin r → ℝ ↦ X_lift (E_r *ᵥ s)
    ensembleNormalCoordsStage logUndulation E_r logScale
      (ensembleQuotientScaleStage grassmannClass
        (fun i ↦ (separableShapeTensor X_tilde P (t i) (l i), P (l i)))) q = (t q, l q) := by
  intro X_tilde; dsimp [ensembleNormalCoordsStage, ensembleQuotientScaleStage]
  rw [grassmannClass_separableShapeTensor X_tilde P (t q) (hP (l q)),
    hlogU, tangentPCACoords_mulVec hE, hlogP]

/-- Submodule `Sym(d, ℝ)` of symmetric `d × d` real matrices (`T_{P_0} S^d_{++}`). -/
@[expose] def symmMatrixSubmodule (d : ℕ) : Submodule ℝ (Matrix (Fin d) (Fin d) ℝ) where
  carrier := {S | S.IsSymm}
  zero_mem' := Matrix.isSymm_zero
  add_mem' hS hT := hS.add hT
  smul_mem' c _ hS := hS.smul c
@[simp, grind =]
theorem mem_symmMatrixSubmodule_iff {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) :
    S ∈ symmMatrixSubmodule d ↔ S.IsSymm := Iff.rfl

/-- Linear equivalence `symmMatrixSubmodule 2 ≃ₗ[ℝ] (Fin 3 → ℝ)` (`S ↦ ![S 0 0, S 1 1, S 0 1]`). -/
@[expose] def sym2LinearEquivFin3 : symmMatrixSubmodule 2 ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun S := ![S.1 0 0, S.1 1 1, S.1 0 1]
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl
  invFun v := ⟨Matrix.of ![![v 0, v 2], ![v 2, v 1]], by
    ext i j; fin_cases i <;> fin_cases j <;> rfl⟩
  left_inv S := by
    ext i j
    have hsymm : S.1 1 0 = S.1 0 1 := by
      simpa [Matrix.transpose_apply] using congrFun (congrFun S.2 0) 1
    fin_cases i <;> fin_cases j <;> simp [hsymm]
  right_inv _ := by ext i; fin_cases i <;> rfl

/-- Mandel-weighted coordinate vector `![S 0 0, S 1 1, √2 * S 0 1] ∈ ℝ^3` of `S ∈ Sym(2, ℝ)`. -/
@[expose] def sym2MandelVec (S : symmMatrixSubmodule 2) : Fin 3 → ℝ :=
  ![S.1 0 0, S.1 1 1, Real.sqrt 2 * S.1 0 1]

open scoped Matrix.Norms.Frobenius in
/-- Frobenius isometry `‖S.1‖_F^2 = ‖WithLp.toLp 2 (sym2MandelVec S)‖^2` on `Sym(2, ℝ)`. -/
theorem sym2FrobeniusIsometry_norm_sq (S : symmMatrixSubmodule 2) :
    ‖S.1‖ ^ 2 = ‖WithLp.toLp 2 (sym2MandelVec S)‖ ^ 2 := by
  have hsymm : S.1 1 0 = S.1 0 1 := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun S.2 0) 1
  rw [Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self, EuclideanSpace.norm_sq_eq]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Fin.sum_univ_two, Fin.sum_univ_three, sym2MandelVec, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Real.norm_eq_abs, sq_abs, hsymm]
  rw [mul_pow, Real.sq_sqrt (by norm_num)]; ring

/-- Linear equivalence `(Fin r → ℝ) × (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin (r + 3) → ℝ)` concatenating `(t, l)`.
-/
@[expose] def normalCoordEquivFinAdd3 (r : ℕ) :
    ((Fin r → ℝ) × (Fin 3 → ℝ)) ≃ₗ[ℝ] (Fin (r + 3) → ℝ) where
  toFun p := Fin.append p.1 p.2
  map_add' _ _ := by ext i; exact Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) i
  map_smul' _ _ := by ext i; exact Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) i
  invFun v := (fun i ↦ v (Fin.castAdd 3 i), fun j ↦ v (Fin.natAdd r j))
  left_inv _ := Prod.ext (funext fun _ ↦ by simp) (funext fun _ ↦ by simp)
  right_inv _ := by ext i; exact Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) i

end EnsembleManifoldLearning

/-! ### 2. Population MMD and Native Mathlib `RKHS` Squared Kernel Identity (Section 3.5) -/

section PopulationMMD

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Population Maximum Mean Discrepancy `mmd F ρ ρ_hat = sup_{ψ ∈ F} |∫ ψ dρ - ∫ ψ dρ_hat|`. -/
@[expose] def mmd (F : Set (Ω → ℝ)) (ρ ρ_hat : MeasureTheory.Measure Ω) : ℝ :=
  sSup ((fun ψ : Ω → ℝ ↦ |(∫ x, ψ x ∂ρ) - (∫ x, ψ x ∂ρ_hat)|) '' F)
/-- Definitional expansion of `mmd`. -/
theorem mmd_def (F : Set (Ω → ℝ)) (ρ ρ_hat : MeasureTheory.Measure Ω) :
    mmd F ρ ρ_hat = sSup ((fun ψ : Ω → ℝ ↦ |(∫ x, ψ x ∂ρ) - (∫ x, ψ x ∂ρ_hat)|) '' F) := rfl
/-- Pointwise bound `|∫ ψ dρ - ∫ ψ dρ_hat| ≤ mmd F ρ ρ_hat` when bounded above on `F`. -/
theorem le_mmd_of_mem {F : Set (Ω → ℝ)} {ρ ρ_hat : MeasureTheory.Measure Ω}
    {ψ : Ω → ℝ} (hψ : ψ ∈ F)
    (hbdd : BddAbove ((fun φ : Ω → ℝ ↦ |(∫ x, φ x ∂ρ) - (∫ x, φ x ∂ρ_hat)|) '' F)) :
    |(∫ x, ψ x ∂ρ) - (∫ x, ψ x ∂ρ_hat)| ≤ mmd F ρ ρ_hat := le_csSup hbdd ⟨ψ, hψ, rfl⟩
/-- `mmd F ρ ρ_hat` is nonnegative. -/
theorem mmd_nonneg (F : Set (Ω → ℝ)) (ρ ρ_hat : MeasureTheory.Measure Ω) :
    0 ≤ mmd F ρ ρ_hat := by refine Real.sSup_nonneg ?_; rintro _ ⟨_, -, rfl⟩; exact abs_nonneg _
/-- Self-discrepancy vanishes: `mmd F ρ ρ = 0`. -/
@[simp] theorem mmd_self (F : Set (Ω → ℝ)) (ρ : MeasureTheory.Measure Ω) : mmd F ρ ρ = 0 := by
  refine le_antisymm (Real.sSup_nonpos ?_) (mmd_nonneg F ρ ρ); rintro _ ⟨_, -, rfl⟩; simp
/-- Symmetry `mmd F ρ ρ_hat = mmd F ρ_hat ρ`. -/
theorem mmd_symm (F : Set (Ω → ℝ)) (ρ ρ_hat : MeasureTheory.Measure Ω) :
    mmd F ρ ρ_hat = mmd F ρ_hat ρ := by
  unfold mmd; congr 1; ext y; simp only [Set.mem_image, abs_sub_comm]
/-- Triangle inequality for `mmd F` on a nonempty test class with bounded discrepancy sets. -/
theorem mmd_triangle {F : Set (Ω → ℝ)} (hF : F.Nonempty)
    (ρ₁ ρ₂ ρ₃ : MeasureTheory.Measure Ω)
    (hbdd₁₂ : BddAbove ((fun ψ : Ω → ℝ ↦ |(∫ x, ψ x ∂ρ₁) - (∫ x, ψ x ∂ρ₂)|) '' F))
    (hbdd₂₃ : BddAbove ((fun ψ : Ω → ℝ ↦ |(∫ x, ψ x ∂ρ₂) - (∫ x, ψ x ∂ρ₃)|) '' F)) :
    mmd F ρ₁ ρ₃ ≤ mmd F ρ₁ ρ₂ + mmd F ρ₂ ρ₃ := by
  refine csSup_le (hF.image _) ?_; rintro _ ⟨ψ, hψ, rfl⟩
  calc |(∫ x, ψ x ∂ρ₁) - (∫ x, ψ x ∂ρ₃)|
      = |((∫ x, ψ x ∂ρ₁) - (∫ x, ψ x ∂ρ₂)) + ((∫ x, ψ x ∂ρ₂) - (∫ x, ψ x ∂ρ₃))| := by ring_nf
    _ ≤ |(∫ x, ψ x ∂ρ₁) - (∫ x, ψ x ∂ρ₂)| + |(∫ x, ψ x ∂ρ₂) - (∫ x, ψ x ∂ρ₃)| := abs_add_le _ _
    _ ≤ mmd F ρ₁ ρ₂ + mmd F ρ₂ ρ₃ :=
        add_le_add (le_mmd_of_mem hψ hbdd₁₂) (le_mmd_of_mem hψ hbdd₂₃)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- RKHS feature evaluation test function `ψ_v(x) = ⟪v, Φ(x)⟫_ℝ`. -/
@[expose] def evalFeature (Φ : Ω → H) (v : H) (x : Ω) : ℝ := ⟪v, Φ x⟫_ℝ
omit [MeasurableSpace Ω] in
/-- Definitional expansion of `evalFeature`. -/
theorem evalFeature_def (Φ : Ω → H) (v : H) (x : Ω) : evalFeature Φ v x = ⟪v, Φ x⟫_ℝ := rfl
omit [MeasurableSpace Ω] in
@[grind =] theorem evalFeature_apply (Φ : Ω → H) (v : H) (x : Ω) :
    evalFeature Φ v x = ⟪v, Φ x⟫_ℝ := rfl
/-- Feature-map unit-ball RKHS test class `F = {x ↦ ⟪v, Φ(x)⟫_ℝ | ‖v‖ ≤ 1}`. -/
@[expose] def rkhsUnitBall (Φ : Ω → H) : Set (Ω → ℝ) :=
  evalFeature Φ '' Metric.closedBall (0 : H) 1
omit [MeasurableSpace Ω] in
/-- Definitional expansion of `rkhsUnitBall`. -/
theorem rkhsUnitBall_def (Φ : Ω → H) :
    rkhsUnitBall Φ = evalFeature Φ '' Metric.closedBall (0 : H) 1 := rfl
omit [MeasurableSpace Ω] in
/-- `rkhsUnitBall Φ` is nonempty. -/
theorem rkhsUnitBall_nonempty (Φ : Ω → H) : (rkhsUnitBall Φ).Nonempty :=
  ⟨evalFeature Φ 0, ⟨0, by simp, rfl⟩⟩
/-- Bochner kernel mean embedding `μ_ρ = ∫ x, Φ(x) ∂ρ ∈ H`. -/
@[expose] def meanEmbedding (Φ : Ω → H) (ρ : MeasureTheory.Measure Ω) : H := ∫ x, Φ x ∂ρ
/-- Definitional expansion of `meanEmbedding`. -/
theorem meanEmbedding_def (Φ : Ω → H) (ρ : MeasureTheory.Measure Ω) :
    meanEmbedding Φ ρ = ∫ x, Φ x ∂ρ := rfl
/-- Double expectation `E_{ρ₁, ρ₂}[f] = ∫ x, (∫ y, f(x, y) ∂ρ₂) ∂ρ₁`. -/
@[expose] def doubleKernelExpect (f : Ω → Ω → ℝ) (ρ₁ ρ₂ : MeasureTheory.Measure Ω) : ℝ :=
  ∫ x, (∫ y, f x y ∂ρ₂) ∂ρ₁
/-- Definitional expansion of `doubleKernelExpect`. -/
theorem doubleKernelExpect_def (f : Ω → Ω → ℝ) (ρ₁ ρ₂ : MeasureTheory.Measure Ω) :
    doubleKernelExpect f ρ₁ ρ₂ = ∫ x, (∫ y, f x y ∂ρ₂) ∂ρ₁ := rfl
/-- Self double expectation `E_ρ[f] = E_{ρ, ρ}[f]`. -/
@[expose] def selfKernelExpect (f : Ω → Ω → ℝ) (ρ : MeasureTheory.Measure Ω) : ℝ :=
  doubleKernelExpect f ρ ρ
/-- Definitional expansion of `selfKernelExpect`. -/
theorem selfKernelExpect_def (f : Ω → Ω → ℝ) (ρ : MeasureTheory.Measure Ω) :
    selfKernelExpect f ρ = doubleKernelExpect f ρ ρ := rfl

variable [CompleteSpace H]

/-- Reproducing expectation property `∫ x, ⟪v, Φ(x)⟫_ℝ ∂ρ = ⟪v, meanEmbedding Φ ρ⟫_ℝ`. -/
theorem integral_evalFeature_eq_inner_meanEmbedding {Φ : Ω → H}
    {ρ : MeasureTheory.Measure Ω} (hΦ : MeasureTheory.Integrable Φ ρ) (v : H) :
    (∫ x, evalFeature Φ v x ∂ρ) = ⟪v, meanEmbedding Φ ρ⟫_ℝ :=
  (innerSL ℝ v).integral_comp_comm hΦ
/-- Difference of feature expectations equals `⟪v, meanEmbedding Φ ρ - meanEmbedding Φ ρ_hat⟫_ℝ`. -/
theorem integral_evalFeature_sub_eq_inner_sub {Φ : Ω → H} {ρ ρ_hat : MeasureTheory.Measure Ω}
    (hΦ : MeasureTheory.Integrable Φ ρ) (hΦ_hat : MeasureTheory.Integrable Φ ρ_hat) (v : H) :
    (∫ x, evalFeature Φ v x ∂ρ) - (∫ x, evalFeature Φ v x ∂ρ_hat) =
      ⟪v, meanEmbedding Φ ρ - meanEmbedding Φ ρ_hat⟫_ℝ := by
  rw [integral_evalFeature_eq_inner_meanEmbedding hΦ,
    integral_evalFeature_eq_inner_meanEmbedding hΦ_hat, ← inner_sub_right]

/-- **Dual norm representation of RKHS MMD**:
`mmd (rkhsUnitBall Φ) ρ ρ_hat = ‖meanEmbedding Φ ρ - meanEmbedding Φ ρ_hat‖`. -/
theorem mmd_rkhsUnitBall_eq_norm_sub {Φ : Ω → H} {ρ ρ_hat : MeasureTheory.Measure Ω}
    (hΦ : MeasureTheory.Integrable Φ ρ) (hΦ_hat : MeasureTheory.Integrable Φ ρ_hat) :
    mmd (rkhsUnitBall Φ) ρ ρ_hat = ‖meanEmbedding Φ ρ - meanEmbedding Φ ρ_hat‖ := by
  set Δ : H := meanEmbedding Φ ρ - meanEmbedding Φ ρ_hat
  have hgreatest : IsGreatest
      ((fun ψ : Ω → ℝ ↦ |(∫ x, ψ x ∂ρ) - (∫ x, ψ x ∂ρ_hat)|) '' rkhsUnitBall Φ) ‖Δ‖ := by
    refine ⟨?_, ?_⟩
    · rcases eq_or_ne Δ 0 with h0 | hne
      · refine ⟨evalFeature Φ 0, ⟨0, by simp, rfl⟩, ?_⟩; dsimp only
        rw [integral_evalFeature_sub_eq_inner_sub hΦ hΦ_hat 0, inner_zero_left, abs_zero, h0,
          norm_zero]
      · let v : H := (‖Δ‖⁻¹) • Δ
        have hv_norm : ‖v‖ = 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]
        refine ⟨evalFeature Φ v, ⟨v, by simp [Metric.mem_closedBall, hv_norm], rfl⟩, ?_⟩
        dsimp only; rw [integral_evalFeature_sub_eq_inner_sub hΦ hΦ_hat v]
        change |⟪(‖Δ‖⁻¹) • Δ, Δ⟫_ℝ| = ‖Δ‖
        rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne), one_mul, abs_norm]
    · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      have hv_le : ‖v‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hv
      dsimp only; rw [integral_evalFeature_sub_eq_inner_sub hΦ hΦ_hat v]
      calc |⟪v, Δ⟫_ℝ| ≤ ‖v‖ * ‖Δ‖ := abs_real_inner_le_norm v Δ
        _ ≤ 1 * ‖Δ‖ := mul_le_mul_of_nonneg_right hv_le (norm_nonneg Δ)
        _ = ‖Δ‖ := one_mul _
  exact hgreatest.csSup_eq
/-- Inner product of Bochner mean embeddings equals `doubleKernelExpect` of `⟪Φ x, Φ y⟫_ℝ`. -/
theorem inner_meanEmbedding_eq_doubleKernelExpect {Φ : Ω → H} {ρ₁ ρ₂ : MeasureTheory.Measure Ω}
    (hΦ₁ : MeasureTheory.Integrable Φ ρ₁) (hΦ₂ : MeasureTheory.Integrable Φ ρ₂) :
    ⟪meanEmbedding Φ ρ₁, meanEmbedding Φ ρ₂⟫_ℝ =
      doubleKernelExpect (fun x y ↦ ⟪Φ x, Φ y⟫_ℝ) ρ₁ ρ₂ := by
  unfold doubleKernelExpect
  have hinner (x : Ω) : (∫ y, ⟪Φ x, Φ y⟫_ℝ ∂ρ₂) = ⟪meanEmbedding Φ ρ₂, Φ x⟫_ℝ := by
    rw [real_inner_comm]; exact integral_evalFeature_eq_inner_meanEmbedding hΦ₂ (Φ x)
  simp_rw [hinner]; rw [real_inner_comm]
  exact (integral_evalFeature_eq_inner_meanEmbedding hΦ₁ (meanEmbedding Φ ρ₂)).symm
/-- **Squared Population MMD Identity** on feature maps `Φ : Ω → H`. -/
theorem mmd_rkhsUnitBall_sq_eq_kernelExpect {Φ : Ω → H} {ρ ρ_hat : MeasureTheory.Measure Ω}
    (hΦ : MeasureTheory.Integrable Φ ρ) (hΦ_hat : MeasureTheory.Integrable Φ ρ_hat) :
    mmd (rkhsUnitBall Φ) ρ ρ_hat ^ 2 =
      selfKernelExpect (fun x y ↦ ⟪Φ x, Φ y⟫_ℝ) ρ +
        selfKernelExpect (fun x y ↦ ⟪Φ x, Φ y⟫_ℝ) ρ_hat -
        2 * doubleKernelExpect (fun x y ↦ ⟪Φ x, Φ y⟫_ℝ) ρ ρ_hat := by
  rw [mmd_rkhsUnitBall_eq_norm_sub hΦ hΦ_hat, norm_sub_sq_real,
    ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    selfKernelExpect, selfKernelExpect,
    ← inner_meanEmbedding_eq_doubleKernelExpect hΦ hΦ,
    ← inner_meanEmbedding_eq_doubleKernelExpect hΦ_hat hΦ_hat,
    ← inner_meanEmbedding_eq_doubleKernelExpect hΦ hΦ_hat]; ring

end PopulationMMD

section NativeRKHS

/-- Unit ball of a native Mathlib reproducing kernel Hilbert space `[RKHS ℝ H Ω ℝ]`, realized via
the canonical Riesz feature map `x ↦ RKHS.kerFun H x 1`. -/
@[expose] def rkhsNativeUnitBall (H : Type*) {Ω : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Ω ℝ] : Set (Ω → ℝ) :=
  rkhsUnitBall (fun x ↦ RKHS.kerFun H x 1)
/-- Definitional expansion of `rkhsNativeUnitBall`. -/
theorem rkhsNativeUnitBall_def (H : Type*) {Ω : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Ω ℝ] :
    rkhsNativeUnitBall (Ω := Ω) H = rkhsUnitBall (fun x ↦ RKHS.kerFun H x 1) := rfl

/-- By the reproducing property (`RKHS.inner_kerFun`), `rkhsNativeUnitBall H` equals
`{ψ : Ω → ℝ | ∃ f : H, ‖f‖ ≤ 1 ∧ ∀ x, ψ x = RKHS.eval H x f}`. -/
theorem rkhsNativeUnitBall_eq (H : Type*) {Ω : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Ω ℝ] :
    rkhsNativeUnitBall (Ω := Ω) H =
      {ψ : Ω → ℝ | ∃ f : H, ‖f‖ ≤ 1 ∧ ∀ x, ψ x = RKHS.eval H x f} := by
  ext ψ
  simp only [rkhsNativeUnitBall, rkhsUnitBall, Set.mem_image, Metric.mem_closedBall,
    dist_zero_right, Set.mem_ofPred_eq, funext_iff]
  refine exists_congr fun f ↦ and_congr_right fun _ ↦ forall_congr' fun x ↦ ?_
  have hrep : evalFeature (fun y ↦ RKHS.kerFun H y 1) f x = RKHS.eval H x f := by
    rw [evalFeature_apply, RKHS.inner_kerFun, RKHS.eval_apply]; simp
  rw [hrep, eq_comm]

private lemma inner_kerFun_one_eq_kernel (H : Type*) {Ω : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Ω ℝ] (x y : Ω) :
    ⟪RKHS.kerFun H x 1, RKHS.kerFun H y 1⟫_ℝ = RKHS.kernel H x y 1 := by
  rw [real_inner_comm, RKHS.inner_kerFun, RKHS.kerFun_apply]; simp

/-- Squared population MMD on `rkhsNativeUnitBall H` equals
`(∫∫ k dρ dρ) + (∫∫ k dρ_hat dρ_hat) - 2 (∫∫ k dρ_hat dρ)` (`k(x, y) = kernel H x y 1`). -/
theorem mmd_rkhsNativeUnitBall_sq_eq_kernel (H : Type*) {Ω : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Ω ℝ]
    {ρ ρ_hat : MeasureTheory.Measure Ω}
    (hK : MeasureTheory.Integrable (fun x ↦ RKHS.kerFun H x 1) ρ)
    (hK_hat : MeasureTheory.Integrable (fun x ↦ RKHS.kerFun H x 1) ρ_hat) :
    mmd (rkhsNativeUnitBall H) ρ ρ_hat ^ 2 =
      (∫ x, (∫ y, RKHS.kernel H x y 1 ∂ρ) ∂ρ) + (∫ x, (∫ y, RKHS.kernel H x y 1 ∂ρ_hat) ∂ρ_hat) -
        2 * (∫ x, (∫ y, RKHS.kernel H x y 1 ∂ρ_hat) ∂ρ) := by
  rw [rkhsNativeUnitBall_def, mmd_rkhsUnitBall_sq_eq_kernelExpect hK hK_hat]
  simp only [selfKernelExpect_def, doubleKernelExpect_def, inner_kerFun_one_eq_kernel]

end NativeRKHS

/-! ### 3. Product Maximum Mean Discrepancy (pMMD) and Truth Table 1 (Section 3.5) -/

section ProductMMD

variable {Ω_t Ω_l : Type*} [MeasurableSpace Ω_t] [MeasurableSpace Ω_l]

/-- Product Maximum Mean Discrepancy `pMMD` via the `ℓ^p` norm on `(MMD_t, MMD_l)`. -/
@[expose] def pMMD (p : ℝ≥0∞) (F_H : Set (Ω_t → ℝ)) (F_Q : Set (Ω_l → ℝ))
    (ρ_t ρ_hat_t : MeasureTheory.Measure Ω_t) (ρ_l ρ_hat_l : MeasureTheory.Measure Ω_l) : ℝ :=
  ‖WithLp.toLp p ![mmd F_H ρ_t ρ_hat_t, mmd F_Q ρ_l ρ_hat_l]‖
/-- Definitional expansion of `pMMD`. -/
theorem pMMD_def (p : ℝ≥0∞) (F_H : Set (Ω_t → ℝ)) (F_Q : Set (Ω_l → ℝ))
    (ρ_t ρ_hat_t : MeasureTheory.Measure Ω_t) (ρ_l ρ_hat_l : MeasureTheory.Measure Ω_l) :
    pMMD p F_H F_Q ρ_t ρ_hat_t ρ_l ρ_hat_l =
      ‖WithLp.toLp p ![mmd F_H ρ_t ρ_hat_t, mmd F_Q ρ_l ρ_hat_l]‖ := rfl

/-- Explicit `ℓ^p` formula `(MMD_t^p + MMD_l^p)^{1/p}` when `0 < p`. -/
theorem pMMD_ofReal_eq {p : ℝ} (hp : 0 < p) (F_H : Set (Ω_t → ℝ)) (F_Q : Set (Ω_l → ℝ))
    (ρ_t ρ_hat_t : MeasureTheory.Measure Ω_t) (ρ_l ρ_hat_l : MeasureTheory.Measure Ω_l) :
    pMMD (ENNReal.ofReal p) F_H F_Q ρ_t ρ_hat_t ρ_l ρ_hat_l =
      (mmd F_H ρ_t ρ_hat_t ^ p + mmd F_Q ρ_l ρ_hat_l ^ p) ^ (1 / p) := by
  have hp' : 0 < (ENNReal.ofReal p).toReal := by rw [ENNReal.toReal_ofReal hp.le]; exact hp
  rw [pMMD, PiLp.norm_eq_sum hp', ENNReal.toReal_ofReal hp.le, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs,
    abs_of_nonneg (mmd_nonneg F_H ρ_t ρ_hat_t), abs_of_nonneg (mmd_nonneg F_Q ρ_l ρ_hat_l)]

/-- Explicit squared `ℓ^2` formula `(pMMD 2)^2 = MMD_t^2 + MMD_l^2`. -/
theorem pMMD_two_sq_eq (F_H : Set (Ω_t → ℝ)) (F_Q : Set (Ω_l → ℝ))
    (ρ_t ρ_hat_t : MeasureTheory.Measure Ω_t) (ρ_l ρ_hat_l : MeasureTheory.Measure Ω_l) :
    pMMD 2 F_H F_Q ρ_t ρ_hat_t ρ_l ρ_hat_l ^ 2 =
      mmd F_H ρ_t ρ_hat_t ^ 2 + mmd F_Q ρ_l ρ_hat_l ^ 2 := by
  rw [pMMD, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

/-- Monotonicity of `‖WithLp.toLp p v‖` on nonnegative vectors in `ℝ^2`. -/
theorem norm_toLp_fin2_mono (p : ℝ≥0∞) {a₁ a₂ b₁ b₂ : ℝ}
    (ha0 : 0 ≤ a₁) (hb0 : 0 ≤ b₁) (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    ‖WithLp.toLp p ![a₁, b₁]‖ ≤ ‖WithLp.toLp p ![a₂, b₂]‖ := by
  rcases eq_or_ne p 0 with rfl | hp0
  · rw [PiLp.norm_eq_card, PiLp.norm_eq_card]
    refine Nat.cast_le.mpr (Finset.card_le_card fun i hi ↦ ?_)
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hi ⊢
    fin_cases i
    · change ‖a₁‖ ≠ 0 at hi; change ‖a₂‖ ≠ 0
      rw [norm_ne_zero_iff] at hi ⊢; linarith [lt_of_le_of_ne ha0 (Ne.symm hi)]
    · change ‖b₁‖ ≠ 0 at hi; change ‖b₂‖ ≠ 0
      rw [norm_ne_zero_iff] at hi ⊢; linarith [lt_of_le_of_ne hb0 (Ne.symm hi)]
  · rcases eq_or_ne p ∞ with rfl | hptop
    · rw [PiLp.norm_eq_ciSup, PiLp.norm_eq_ciSup]
      refine ciSup_mono (Finite.bddAbove_range _) fun i ↦ ?_; fin_cases i
      · change |a₁| ≤ |a₂|; rwa [abs_of_nonneg ha0, abs_of_nonneg (ha0.trans ha)]
      · change |b₁| ≤ |b₂|; rwa [abs_of_nonneg hb0, abs_of_nonneg (hb0.trans hb)]
    · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
      rw [PiLp.norm_eq_sum hp_pos, PiLp.norm_eq_sum hp_pos, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, abs_of_nonneg ha0,
        abs_of_nonneg hb0, abs_of_nonneg (ha0.trans ha), abs_of_nonneg (hb0.trans hb)]
      exact Real.rpow_le_rpow (add_nonneg (Real.rpow_nonneg ha0 _) (Real.rpow_nonneg hb0 _))
        (add_le_add (Real.rpow_le_rpow ha0 ha hp_pos.le) (Real.rpow_le_rpow hb0 hb hp_pos.le))
        (div_nonneg zero_le_one hp_pos.le)

private lemma norm_toLp_zero_fin2 (p : ℝ≥0∞) :
    ‖WithLp.toLp p (![0, 0] : Fin 2 → ℝ)‖ = 0 := by
  rcases eq_or_ne p 0 with rfl | hp0
  · rw [PiLp.norm_eq_card, show {i : Fin 2 |
      ‖((WithLp.toLp 0 (![0, 0] : Fin 2 → ℝ)) i)‖ ≠ 0}.toFinite.toFinset = ∅ by
        ext i; fin_cases i <;> simp]; simp
  · rcases eq_or_ne p ∞ with rfl | hptop
    · rw [PiLp.norm_eq_ciSup, show (fun i : Fin 2 ↦ ‖(WithLp.toLp ∞ (![0, 0] : Fin 2 → ℝ)) i‖) =
        fun _ ↦ 0 by ext i; fin_cases i <;> simp, ciSup_const]
    · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
      rw [PiLp.norm_eq_sum hp_pos, Fin.sum_univ_two]
      simp [Real.zero_rpow hp_pos.ne', Real.zero_rpow (inv_ne_zero hp_pos.ne')]

/-- `pMMD` is nonnegative. -/
theorem pMMD_nonneg (p : ℝ≥0∞) (F_H : Set (Ω_t → ℝ)) (F_Q : Set (Ω_l → ℝ))
    (ρ_t ρ_hat_t : MeasureTheory.Measure Ω_t) (ρ_l ρ_hat_l : MeasureTheory.Measure Ω_l) :
    0 ≤ pMMD p F_H F_Q ρ_t ρ_hat_t ρ_l ρ_hat_l := by
  rw [← norm_toLp_zero_fin2 p, pMMD]
  exact norm_toLp_fin2_mono p le_rfl le_rfl (mmd_nonneg F_H ρ_t ρ_hat_t)
    (mmd_nonneg F_Q ρ_l ρ_hat_l)
/-- Self-discrepancy vanishes for `pMMD`. -/
@[simp] theorem pMMD_self (p : ℝ≥0∞) (F_H : Set (Ω_t → ℝ)) (F_Q : Set (Ω_l → ℝ))
    (ρ_t : MeasureTheory.Measure Ω_t) (ρ_l : MeasureTheory.Measure Ω_l) :
    pMMD p F_H F_Q ρ_t ρ_t ρ_l ρ_l = 0 := by
  rw [pMMD, mmd_self, mmd_self, norm_toLp_zero_fin2]
/-- Symmetry of `pMMD`. -/
theorem pMMD_symm (p : ℝ≥0∞) (F_H : Set (Ω_t → ℝ)) (F_Q : Set (Ω_l → ℝ))
    (ρ_t ρ_hat_t : MeasureTheory.Measure Ω_t) (ρ_l ρ_hat_l : MeasureTheory.Measure Ω_l) :
    pMMD p F_H F_Q ρ_t ρ_hat_t ρ_l ρ_hat_l = pMMD p F_H F_Q ρ_hat_t ρ_t ρ_hat_l ρ_l := by
  rw [pMMD, pMMD, mmd_symm F_H ρ_t ρ_hat_t, mmd_symm F_Q ρ_l ρ_hat_l]
/-- Threshold norm bound `pMMD ≤ ‖(τ_t, τ_l)‖_p` when `MMD_t ≤ τ_t` and `MMD_l ≤ τ_l`. -/
theorem pMMD_le_threshold_norm (p : ℝ≥0∞) (F_H : Set (Ω_t → ℝ)) (F_Q : Set (Ω_l → ℝ))
    (ρ_t ρ_hat_t : MeasureTheory.Measure Ω_t) (ρ_l ρ_hat_l : MeasureTheory.Measure Ω_l)
    {τ_t τ_l : ℝ} (hτ_t : mmd F_H ρ_t ρ_hat_t ≤ τ_t) (hτ_l : mmd F_Q ρ_l ρ_hat_l ≤ τ_l) :
    pMMD p F_H F_Q ρ_t ρ_hat_t ρ_l ρ_hat_l ≤ ‖WithLp.toLp p ![τ_t, τ_l]‖ :=
  norm_toLp_fin2_mono p (mmd_nonneg F_H ρ_t ρ_hat_t) (mmd_nonneg F_Q ρ_l ρ_hat_l) hτ_t hτ_l

/-- Triangle inequality for `pMMD p` (`1 ≤ p`) on nonempty test classes. -/
theorem pMMD_triangle (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {F_H : Set (Ω_t → ℝ)} {F_Q : Set (Ω_l → ℝ)} (hH : F_H.Nonempty) (hQ : F_Q.Nonempty)
    (ρ_t₁ ρ_t₂ ρ_t₃ : MeasureTheory.Measure Ω_t) (ρ_l₁ ρ_l₂ ρ_l₃ : MeasureTheory.Measure Ω_l)
    (hbdd_t₁₂ : BddAbove ((fun ψ : Ω_t → ℝ ↦ |(∫ x, ψ x ∂ρ_t₁) - (∫ x, ψ x ∂ρ_t₂)|) '' F_H))
    (hbdd_t₂₃ : BddAbove ((fun ψ : Ω_t → ℝ ↦ |(∫ x, ψ x ∂ρ_t₂) - (∫ x, ψ x ∂ρ_t₃)|) '' F_H))
    (hbdd_l₁₂ : BddAbove ((fun ψ : Ω_l → ℝ ↦ |(∫ x, ψ x ∂ρ_l₁) - (∫ x, ψ x ∂ρ_l₂)|) '' F_Q))
    (hbdd_l₂₃ : BddAbove ((fun ψ : Ω_l → ℝ ↦ |(∫ x, ψ x ∂ρ_l₂) - (∫ x, ψ x ∂ρ_l₃)|) '' F_Q)) :
    pMMD p F_H F_Q ρ_t₁ ρ_t₃ ρ_l₁ ρ_l₃ ≤
      pMMD p F_H F_Q ρ_t₁ ρ_t₂ ρ_l₁ ρ_l₂ + pMMD p F_H F_Q ρ_t₂ ρ_t₃ ρ_l₂ ρ_l₃ := by
  have hle := pMMD_le_threshold_norm p F_H F_Q ρ_t₁ ρ_t₃ ρ_l₁ ρ_l₃
    (mmd_triangle hH ρ_t₁ ρ_t₂ ρ_t₃ hbdd_t₁₂ hbdd_t₂₃)
    (mmd_triangle hQ ρ_l₁ ρ_l₂ ρ_l₃ hbdd_l₁₂ hbdd_l₂₃)
  rw [show WithLp.toLp p ![mmd F_H ρ_t₁ ρ_t₂ + mmd F_H ρ_t₂ ρ_t₃,
      mmd F_Q ρ_l₁ ρ_l₂ + mmd F_Q ρ_l₂ ρ_l₃] =
    WithLp.toLp p ![mmd F_H ρ_t₁ ρ_t₂, mmd F_Q ρ_l₁ ρ_l₂] +
      WithLp.toLp p ![mmd F_H ρ_t₂ ρ_t₃, mmd F_Q ρ_l₂ ρ_l₃] by ext i; fin_cases i <;> rfl] at hle
  exact hle.trans (norm_add_le _ _)

/-- Complementary De Morgan law for separable marginal hypothesis testing. -/
theorem separable_de_morgan_iff (ρ_t ρ_hat_t : MeasureTheory.Measure Ω_t)
    (ρ_l ρ_hat_l : MeasureTheory.Measure Ω_l) :
    (ρ_t = ρ_hat_t ∧ ρ_l = ρ_hat_l) ↔ ¬ (ρ_t ≠ ρ_hat_t ∨ ρ_l ≠ ρ_hat_l) := by tauto
/-- For `1 ≤ p`, `pMMD p = 0 ↔ mmd F_H ρ_t ρ_hat_t = 0 ∧ mmd F_Q ρ_l ρ_hat_l = 0`. -/
theorem pMMD_eq_zero_iff (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (F_H : Set (Ω_t → ℝ)) (F_Q : Set (Ω_l → ℝ))
    (ρ_t ρ_hat_t : MeasureTheory.Measure Ω_t) (ρ_l ρ_hat_l : MeasureTheory.Measure Ω_l) :
    pMMD p F_H F_Q ρ_t ρ_hat_t ρ_l ρ_hat_l = 0 ↔
      mmd F_H ρ_t ρ_hat_t = 0 ∧ mmd F_Q ρ_l ρ_hat_l = 0 := by
  rw [pMMD, norm_eq_zero]
  exact ⟨fun h ↦ ⟨congrFun (congrArg WithLp.ofLp h) 0, congrFun (congrArg WithLp.ofLp h) 1⟩,
    fun ⟨ht, hl⟩ ↦ by ext i; fin_cases i <;> simp [ht, hl]⟩

/-- A test class `F` is **characteristic** if `mmd F ρ₁ ρ₂ = 0 ↔ ρ₁ = ρ₂` on probability measures.
-/
@[expose] def IsCharacteristicClass {Ω : Type*} [MeasurableSpace Ω] (F : Set (Ω → ℝ)) : Prop :=
  ∀ ρ₁ ρ₂ : MeasureTheory.Measure Ω,
    MeasureTheory.IsProbabilityMeasure ρ₁ → MeasureTheory.IsProbabilityMeasure ρ₂ →
      (mmd F ρ₁ ρ₂ = 0 ↔ ρ₁ = ρ₂)
/-- Definitional expansion of `IsCharacteristicClass`. -/
theorem isCharacteristicClass_def {Ω : Type*} [MeasurableSpace Ω] (F : Set (Ω → ℝ)) :
    IsCharacteristicClass F = ∀ ρ₁ ρ₂ : MeasureTheory.Measure Ω,
      MeasureTheory.IsProbabilityMeasure ρ₁ → MeasureTheory.IsProbabilityMeasure ρ₂ →
        (mmd F ρ₁ ρ₂ = 0 ↔ ρ₁ = ρ₂) := rfl
/-- When `F_H` and `F_Q` are characteristic and `1 ≤ p`, `pMMD p` vanishes iff both marginals match.
-/
theorem pMMD_eq_zero_iff_eq_of_characteristic (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {F_H : Set (Ω_t → ℝ)} {F_Q : Set (Ω_l → ℝ)}
    (hH : IsCharacteristicClass F_H) (hQ : IsCharacteristicClass F_Q)
    (ρ_t ρ_hat_t : MeasureTheory.Measure Ω_t) (ρ_l ρ_hat_l : MeasureTheory.Measure Ω_l)
    [MeasureTheory.IsProbabilityMeasure ρ_t] [MeasureTheory.IsProbabilityMeasure ρ_hat_t]
    [MeasureTheory.IsProbabilityMeasure ρ_l] [MeasureTheory.IsProbabilityMeasure ρ_hat_l] :
    pMMD p F_H F_Q ρ_t ρ_hat_t ρ_l ρ_hat_l = 0 ↔ (ρ_t = ρ_hat_t ∧ ρ_l = ρ_hat_l) := by
  rw [pMMD_eq_zero_iff p, hH ρ_t ρ_hat_t inferInstance inferInstance,
    hQ ρ_l ρ_hat_l inferInstance inferInstance]

/-- The four separable hypothesis-test cases for marginal undulation and scale equality. -/
inductive SeparableCase : Type
  | case11 | case10 | case01 | case00
  deriving DecidableEq, Repr
/-- Undulation marginal decision (`ρ_t = ρ_hat_t`, `true` = Accept). -/
@[expose] def SeparableCase.undulationAccept : SeparableCase → Bool
  | .case11 | .case10 => true | .case01 | .case00 => false
/-- Scale marginal decision (`ρ_l = ρ_hat_l`, `true` = Accept). -/
@[expose] def SeparableCase.scaleAccept : SeparableCase → Bool
  | .case11 | .case01 => true | .case10 | .case00 => false
/-- Logical conjunction gate (`AND`) for the two separable hypothesis tests using `pMMD`. -/
@[expose] def pMMDConjunctionGate (undulationAccept scaleAccept : Bool) : Bool :=
  undulationAccept && scaleAccept
/-- Definitional expansion of `pMMDConjunctionGate`. -/
theorem pMMDConjunctionGate_def (undulationAccept scaleAccept : Bool) :
    pMMDConjunctionGate undulationAccept scaleAccept = (undulationAccept && scaleAccept) := rfl

/-- Complete verification of all four separable hypothesis-testing conjunction cases. -/
theorem truthTable1_all_cases :
    pMMDConjunctionGate SeparableCase.case11.undulationAccept
      SeparableCase.case11.scaleAccept = true ∧
    pMMDConjunctionGate SeparableCase.case10.undulationAccept
      SeparableCase.case10.scaleAccept = false ∧
    pMMDConjunctionGate SeparableCase.case01.undulationAccept
      SeparableCase.case01.scaleAccept = false ∧
    pMMDConjunctionGate SeparableCase.case00.undulationAccept
      SeparableCase.case00.scaleAccept = false ∧
    (∀ c : SeparableCase,
      pMMDConjunctionGate c.undulationAccept c.scaleAccept = true ↔ c = .case11) := by
  refine ⟨rfl, rfl, rfl, rfl, fun c ↦ ?_⟩; cases c <;> decide

/-- Marginal acceptance implies `pMMD` acceptance at the composed threshold `‖(τ_t, τ_l)‖_p`. -/
theorem pMMD_threshold_accept_of_marginal_accept (p : ℝ≥0∞)
    (F_H : Set (Ω_t → ℝ)) (F_Q : Set (Ω_l → ℝ))
    (ρ_t ρ_hat_t : MeasureTheory.Measure Ω_t) (ρ_l ρ_hat_l : MeasureTheory.Measure Ω_l)
    (τ_t τ_l : ℝ)
    [Decidable (mmd F_H ρ_t ρ_hat_t ≤ τ_t)] [Decidable (mmd F_Q ρ_l ρ_hat_l ≤ τ_l)]
    (hgate : pMMDConjunctionGate (decide (mmd F_H ρ_t ρ_hat_t ≤ τ_t))
      (decide (mmd F_Q ρ_l ρ_hat_l ≤ τ_l)) = true) :
    pMMD p F_H F_Q ρ_t ρ_hat_t ρ_l ρ_hat_l ≤ ‖WithLp.toLp p ![τ_t, τ_l]‖ := by
  simp only [pMMDConjunctionGate, Bool.and_eq_true, decide_eq_true_eq] at hgate
  exact pMMD_le_threshold_norm p F_H F_Q ρ_t ρ_hat_t ρ_l ρ_hat_l hgate.1 hgate.2

end ProductMMD

/-! ### 4. Decision Landscape Ambiguity (Section 4.1) -/

section DecisionLandscapeAmbiguity

/-- Decision ambiguity `4 p (1 - p)` of a Bernoulli acceptance probability `p = P_n(H = 1 | r)`. -/
@[expose] def decisionAmbiguity (p : ℝ) : ℝ := 4 * p * (1 - p)
/-- Definitional expansion of `decisionAmbiguity`. -/
theorem decisionAmbiguity_def (p : ℝ) : decisionAmbiguity p = 4 * p * (1 - p) := rfl
/-- Completing the square `1 - 4 p (1 - p) = (2 p - 1)^2`. -/
theorem one_sub_decisionAmbiguity (p : ℝ) : 1 - decisionAmbiguity p = (2 * p - 1) ^ 2 := by
  unfold decisionAmbiguity; ring
/-- Symmetry `decisionAmbiguity (1 - p) = decisionAmbiguity p`. -/
theorem decisionAmbiguity_one_sub (p : ℝ) : decisionAmbiguity (1 - p) = decisionAmbiguity p := by
  unfold decisionAmbiguity; ring
/-- Nonnegativity of `decisionAmbiguity` on `[0, 1]`. -/
theorem decisionAmbiguity_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ decisionAmbiguity p := by unfold decisionAmbiguity; nlinarith
/-- Upper bound `decisionAmbiguity p ≤ 1`. -/
theorem decisionAmbiguity_le_one (p : ℝ) : decisionAmbiguity p ≤ 1 := by
  linarith [sq_nonneg (2 * p - 1), one_sub_decisionAmbiguity p]
/-- `decisionAmbiguity p = 1 ↔ p = 1 / 2`. -/
theorem decisionAmbiguity_eq_one_iff (p : ℝ) : decisionAmbiguity p = 1 ↔ p = 1 / 2 := by
  have h := one_sub_decisionAmbiguity p
  refine ⟨fun heq ↦ by linarith [sq_eq_zero_iff.mp (by linarith : (2 * p - 1) ^ 2 = 0)], ?_⟩
  rintro rfl; unfold decisionAmbiguity; norm_num
/-- `decisionAmbiguity p = 0 ↔ p = 0 ∨ p = 1`. -/
theorem decisionAmbiguity_eq_zero_iff (p : ℝ) : decisionAmbiguity p = 0 ↔ p = 0 ∨ p = 1 := by
  unfold decisionAmbiguity; simp only [mul_eq_zero, sub_eq_zero, OfNat.ofNat_ne_zero, false_or]
  rw [eq_comm (a := (1 : ℝ))]

/-- Empirical acceptance probability `P_n(H = 1 | r)` across `m` quadrature levels. -/
@[expose] def empiricalAcceptProb {m : ℕ} (decisions : Fin m → Bool) : ℝ :=
  (∑ i : Fin m, if decisions i then (1 : ℝ) else 0) / (m : ℝ)
/-- Definitional expansion of `empiricalAcceptProb`. -/
theorem empiricalAcceptProb_def {m : ℕ} (decisions : Fin m → Bool) :
    empiricalAcceptProb decisions =
      (∑ i : Fin m, if decisions i then (1 : ℝ) else 0) / (m : ℝ) := rfl
/-- For `0 < m`, `empiricalAcceptProb decisions ∈ [0, 1]` and its ambiguity lies in `[0, 1]`. -/
theorem decisionAmbiguity_empiricalAcceptProb_bounds {m : ℕ} (hm : 0 < m)
    (decisions : Fin m → Bool) :
    0 ≤ empiricalAcceptProb decisions ∧ empiricalAcceptProb decisions ≤ 1 ∧
      0 ≤ decisionAmbiguity (empiricalAcceptProb decisions) ∧
      decisionAmbiguity (empiricalAcceptProb decisions) ≤ 1 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hsum_nn : 0 ≤ ∑ i : Fin m, if decisions i then (1 : ℝ) else 0 :=
    Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
  have hsum_le : (∑ i : Fin m, if decisions i then (1 : ℝ) else 0) ≤ (m : ℝ) := by
    calc (∑ i : Fin m, if decisions i then (1 : ℝ) else 0)
        ≤ ∑ _ : Fin m, (1 : ℝ) := Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> norm_num
      _ = (m : ℝ) := by simp
  have hp0 : 0 ≤ empiricalAcceptProb decisions := div_nonneg hsum_nn hm_pos.le
  have hp1 : empiricalAcceptProb decisions ≤ 1 := (div_le_one hm_pos).mpr hsum_le
  exact ⟨hp0, hp1, decisionAmbiguity_nonneg hp0 hp1, decisionAmbiguity_le_one _⟩

end DecisionLandscapeAmbiguity

/-! ### 5. Intended-Domain Non-Vacuity Witnesses (All 4 Cases of Truth Table 1) -/

section NonVacuityWitnesses

/-- On any real Hilbert space `H` with measurable singletons, `mmd (rkhsUnitBall id)` on Dirac
measures equals `‖a - b‖`. -/
theorem mmd_rkhsUnitBall_id_dirac {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [MeasurableSpace H] [MeasurableSingletonClass H] (a b : H) :
    meanEmbedding (id : H → H) (MeasureTheory.Measure.dirac a) = a ∧
    mmd (rkhsUnitBall (id : H → H))
        (MeasureTheory.Measure.dirac a) (MeasureTheory.Measure.dirac b) = ‖a - b‖ := by
  have hint (x : H) : MeasureTheory.Integrable (id : H → H) (MeasureTheory.Measure.dirac x) :=
    (MeasureTheory.integrable_congr (MeasureTheory.ae_eq_dirac (id : H → H))).mpr
      (MeasureTheory.integrable_const x)
  refine ⟨by simp [meanEmbedding], ?_⟩
  rw [mmd_rkhsUnitBall_eq_norm_sub (hint a) (hint b)]; simp [meanEmbedding]

/-- Intended-domain probability-measure realization of all four separable hypothesis-testing
conjunction cases over `(t, l) ∈ EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3)`. -/
theorem truthTable1_realization_all_four_cases :
    let Ω_t := EuclideanSpace ℝ (Fin 2); let Ω_l := EuclideanSpace ℝ (Fin 3)
    let F_H : Set (Ω_t → ℝ) := rkhsUnitBall (id : Ω_t → Ω_t)
    let F_Q : Set (Ω_l → ℝ) := rkhsUnitBall (id : Ω_l → Ω_l)
    let ρ_t₀ : MeasureTheory.Measure Ω_t := MeasureTheory.Measure.dirac 0
    let ρ_t₁ : MeasureTheory.Measure Ω_t :=
      MeasureTheory.Measure.dirac (EuclideanSpace.single 0 (1 : ℝ))
    let ρ_l₀ : MeasureTheory.Measure Ω_l := MeasureTheory.Measure.dirac 0
    let ρ_l₁ : MeasureTheory.Measure Ω_l :=
      MeasureTheory.Measure.dirac (EuclideanSpace.single 0 (1 : ℝ))
    (mmd F_H ρ_t₀ ρ_t₀ = 0 ∧ mmd F_Q ρ_l₀ ρ_l₀ = 0 ∧ pMMD 2 F_H F_Q ρ_t₀ ρ_t₀ ρ_l₀ ρ_l₀ = 0) ∧
    (mmd F_H ρ_t₀ ρ_t₀ = 0 ∧ mmd F_Q ρ_l₀ ρ_l₁ = 1 ∧ pMMD 2 F_H F_Q ρ_t₀ ρ_t₀ ρ_l₀ ρ_l₁ = 1) ∧
    (mmd F_H ρ_t₀ ρ_t₁ = 1 ∧ mmd F_Q ρ_l₀ ρ_l₀ = 0 ∧ pMMD 2 F_H F_Q ρ_t₀ ρ_t₁ ρ_l₀ ρ_l₀ = 1) ∧
    (mmd F_H ρ_t₀ ρ_t₁ = 1 ∧ mmd F_Q ρ_l₀ ρ_l₁ = 1 ∧
      pMMD 2 F_H F_Q ρ_t₀ ρ_t₁ ρ_l₀ ρ_l₁ ^ 2 = 2) := by
  intro Ω_t Ω_l F_H F_Q ρ_t₀ ρ_t₁ ρ_l₀ ρ_l₁
  have hmmd_t01 : mmd F_H ρ_t₀ ρ_t₁ = 1 := by
    rw [(mmd_rkhsUnitBall_id_dirac (0 : Ω_t) (EuclideanSpace.single 0 (1 : ℝ))).2,
      zero_sub, norm_neg, PiLp.norm_single, norm_one]
  have hmmd_l01 : mmd F_Q ρ_l₀ ρ_l₁ = 1 := by
    rw [(mmd_rkhsUnitBall_id_dirac (0 : Ω_l) (EuclideanSpace.single 0 (1 : ℝ))).2,
      zero_sub, norm_neg, PiLp.norm_single, norm_one]
  have hp10 : pMMD 2 F_H F_Q ρ_t₀ ρ_t₀ ρ_l₀ ρ_l₁ = 1 :=
    (sq_eq_sq₀ (pMMD_nonneg _ _ _ _ _ _ _) zero_le_one).mp
      (by rw [pMMD_two_sq_eq, mmd_self, hmmd_l01]; ring)
  have hp01 : pMMD 2 F_H F_Q ρ_t₀ ρ_t₁ ρ_l₀ ρ_l₀ = 1 :=
    (sq_eq_sq₀ (pMMD_nonneg _ _ _ _ _ _ _) zero_le_one).mp
      (by rw [pMMD_two_sq_eq, hmmd_t01, mmd_self]; ring)
  exact ⟨⟨mmd_self F_H ρ_t₀, mmd_self F_Q ρ_l₀, pMMD_self 2 F_H F_Q ρ_t₀ ρ_l₀⟩,
    ⟨mmd_self F_H ρ_t₀, hmmd_l01, hp10⟩, ⟨hmmd_t01, mmd_self F_Q ρ_l₀, hp01⟩,
    ⟨hmmd_t01, hmmd_l01, by rw [pMMD_two_sq_eq, hmmd_t01, hmmd_l01]; norm_num⟩⟩

/-- On any finite measurable space `Ω` with measurable singletons, the feature-map unit ball
`rkhsUnitBall (fun x : Ω ↦ EuclideanSpace.single x (1 : ℝ))` is characteristic. -/
theorem isCharacteristicClass_rkhsUnitBall_single (Ω : Type*) [Fintype Ω] [DecidableEq Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] :
    IsCharacteristicClass (rkhsUnitBall (fun x : Ω ↦ EuclideanSpace.single x (1 : ℝ))) := by
  intro ρ₁ ρ₂ hρ₁ hρ₂
  have : MeasureTheory.IsProbabilityMeasure ρ₁ := hρ₁
  have : MeasureTheory.IsProbabilityMeasure ρ₂ := hρ₂
  let Φ : Ω → EuclideanSpace ℝ Ω := fun x ↦ EuclideanSpace.single x (1 : ℝ)
  have hΦ₁ : MeasureTheory.Integrable Φ ρ₁ := MeasureTheory.Integrable.of_finite
  have hΦ₂ : MeasureTheory.Integrable Φ ρ₂ := MeasureTheory.Integrable.of_finite
  have hcoord (ρ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure ρ] (x : Ω) :
      ⟪EuclideanSpace.single x (1 : ℝ), meanEmbedding Φ ρ⟫_ℝ = ρ.real {x} := by
    have hΦ : MeasureTheory.Integrable Φ ρ := MeasureTheory.Integrable.of_finite
    rw [← integral_evalFeature_eq_inner_meanEmbedding hΦ (EuclideanSpace.single x (1 : ℝ)),
      MeasureTheory.integral_fintype MeasureTheory.Integrable.of_finite]
    simp [evalFeature_def, Φ, EuclideanSpace.inner_single_left, PiLp.single_apply]
  constructor
  · intro hmmd
    rw [mmd_rkhsUnitBall_eq_norm_sub hΦ₁ hΦ₂, norm_eq_zero, sub_eq_zero] at hmmd
    exact MeasureTheory.Measure.ext_of_measureReal_singleton fun x ↦ by
      rw [← hcoord ρ₁ x, ← hcoord ρ₂ x, hmmd]
  · rintro rfl
    exact mmd_self _ _

/-- Unconditional non-degenerate characteristic-class and `pMMD` separation witness on the
multi-point spaces `Fin 2` and `Fin 3`, instantiating `pMMD_eq_zero_iff_eq_of_characteristic`. -/
theorem pMMD_characteristic_fin2_fin3_witness :
    let F_H : Set (Fin 2 → ℝ) := rkhsUnitBall (fun x : Fin 2 ↦ EuclideanSpace.single x (1 : ℝ))
    let F_Q : Set (Fin 3 → ℝ) := rkhsUnitBall (fun x : Fin 3 ↦ EuclideanSpace.single x (1 : ℝ))
    let ρ_t₀ : MeasureTheory.Measure (Fin 2) := MeasureTheory.Measure.dirac 0
    let ρ_t₁ : MeasureTheory.Measure (Fin 2) := MeasureTheory.Measure.dirac 1
    let ρ_l₀ : MeasureTheory.Measure (Fin 3) := MeasureTheory.Measure.dirac 0
    let ρ_l₂ : MeasureTheory.Measure (Fin 3) := MeasureTheory.Measure.dirac 2
    IsCharacteristicClass F_H ∧ IsCharacteristicClass F_Q ∧
      ρ_t₀ ≠ ρ_t₁ ∧ ρ_l₀ ≠ ρ_l₂ ∧
      pMMD 2 F_H F_Q ρ_t₀ ρ_t₀ ρ_l₀ ρ_l₀ = 0 ∧
      pMMD 2 F_H F_Q ρ_t₀ ρ_t₁ ρ_l₀ ρ_l₀ ≠ 0 ∧
      pMMD 2 F_H F_Q ρ_t₀ ρ_t₀ ρ_l₀ ρ_l₂ ≠ 0 ∧
      pMMD 2 F_H F_Q ρ_t₀ ρ_t₁ ρ_l₀ ρ_l₂ ≠ 0 := by
  intro F_H F_Q ρ_t₀ ρ_t₁ ρ_l₀ ρ_l₂
  have hH : IsCharacteristicClass F_H := isCharacteristicClass_rkhsUnitBall_single (Fin 2)
  have hQ : IsCharacteristicClass F_Q := isCharacteristicClass_rkhsUnitBall_single (Fin 3)
  have ht_ne : ρ_t₀ ≠ ρ_t₁ := by
    intro h
    have h0 := congrArg (fun μ : MeasureTheory.Measure (Fin 2) ↦ μ {(0 : Fin 2)}) h
    simp [ρ_t₀, ρ_t₁] at h0
  have hl_ne : ρ_l₀ ≠ ρ_l₂ := by
    intro h
    have h0 := congrArg (fun μ : MeasureTheory.Measure (Fin 3) ↦ μ {(0 : Fin 3)}) h
    simp [ρ_l₀, ρ_l₂] at h0
  exact ⟨hH, hQ, ht_ne, hl_ne,
    (pMMD_eq_zero_iff_eq_of_characteristic 2 hH hQ ρ_t₀ ρ_t₀ ρ_l₀ ρ_l₀).mpr ⟨rfl, rfl⟩,
    mt (pMMD_eq_zero_iff_eq_of_characteristic 2 hH hQ ρ_t₀ ρ_t₁ ρ_l₀ ρ_l₀).mp (fun h ↦ ht_ne h.1),
    mt (pMMD_eq_zero_iff_eq_of_characteristic 2 hH hQ ρ_t₀ ρ_t₀ ρ_l₀ ρ_l₂).mp (fun h ↦ hl_ne h.2),
    mt (pMMD_eq_zero_iff_eq_of_characteristic 2 hH hQ ρ_t₀ ρ_t₁ ρ_l₀ ρ_l₂).mp (fun h ↦ ht_ne h.1)⟩

end NonVacuityWitnesses

end Papers.arxiv_2410_12994

end
