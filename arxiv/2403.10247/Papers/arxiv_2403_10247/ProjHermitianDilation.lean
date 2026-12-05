module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillermina Fongi, María Celeste Gonzalez,
   "Proper splittings of Hilbert space operators", arXiv:2403.10247 (v1),
   https://arxiv.org/abs/2403.10247, DOI: https://doi.org/10.1016/j.jmaa.2024.129093.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.BlockOperator
public import Papers.arxiv_2403_10247.PolarSplitting
public import Papers.arxiv_2403_10247.SplitAndInduced
import PaperLib.Analysis.InnerProductSpace.BlockPositivity
import TauCeti.Analysis.InnerProductSpace.BorelCalculus.Basic

/-!
# Self-Adjoint Dilations of `𝒫 · ℒ^h` Operators

Formalization of the lower dilation norm bound, forward polar convergence transfer, and the
minimum-norm self-adjoint dilation theorem for products of orthogonal projections with Hermitian
operators (`MemProjMulHermitian`) in *Proper splittings of Hilbert space operators* by Guillermina
Fongi and María Celeste Gonzalez (`arXiv:2403.10247v1`), together with orthogonal-decomposition and
Borel spectral-threshold building blocks used for closed-range dilations, proved under standard Lean
axioms:

1. **Lower norm bound and forward convergence transfer**: `‖S‖ ≤ ‖B‖` whenever
   `S = rangeProj S ∘L B`, symmetry `rangeProj S ∘L S.adjoint = S ∘L rangeProj S` for
   `MemProjMulHermitian S`, and transfer of polar proper splitting convergence from `T` to
   `S = rangeProj S ∘L T`.
2. **Orthogonal decompositions and spectral-threshold splitting**: isometric decomposition along a
   closed submodule `E × Eᗮ`, self-adjoint Borel-calculus spectral perturbations, and splitting of
   a self-adjoint operator into an invertible large-spectrum block and a bounded small-spectrum
   block.
3. **Minimum-norm self-adjoint dilation**: for every `S` in `MemProjMulHermitian`, existence of a
   self-adjoint operator `B` satisfying `S = rangeProj S ∘L B` and `‖B‖ = ‖S‖`, realizing `‖S‖` as
   the least element and infimum of `{‖B‖ | IsSelfAdjoint B ∧ S = rangeProj S ∘L B}`.
-/

public section

open scoped InnerProduct InnerProductSpace ENNReal NNReal Topology

namespace Papers.arxiv_2403_10247

/-! ### 1. Lower norm bound and forward polar convergence transfer -/

section BasicDilationBounds

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- If `S = rangeProj S ∘L B`, then the operator norm of `S` is at most the operator norm of `B`. -/
theorem opNorm_le_of_eq_rangeProj_comp {S B : H →L[ℂ] H} (hSB : S = rangeProj S ∘L B) :
    ‖S‖ ≤ ‖B‖ := by
  calc
    ‖S‖ = ‖rangeProj S ∘L B‖ := congrArg norm hSB
    _ ≤ ‖rangeProj S‖ * ‖B‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * ‖B‖ := mul_le_mul_of_nonneg_right (opNorm_rangeProj_le_one S) (norm_nonneg B)
    _ = ‖B‖ := one_mul ‖B‖

/-- For any operator `S` in `MemProjMulHermitian`, `rangeProj S ∘L S.adjoint = S ∘L rangeProj S`. -/
theorem MemProjMulHermitian.rangeProj_comp_adjoint_eq {S : H →L[ℂ] H}
    (h : MemProjMulHermitian S) :
    rangeProj S ∘L S.adjoint = S ∘L rangeProj S := by
  have hsa : IsSelfAdjoint (S ∘L rangeProj S) := h.isSelfAdjoint_comp_rangeProj
  calc
    rangeProj S ∘L S.adjoint = (S ∘L rangeProj S).adjoint := by
      rw [ContinuousLinearMap.adjoint_comp, adjoint_rangeProj]
    _ = S ∘L rangeProj S := by
      rw [← ContinuousLinearMap.star_eq_adjoint, hsa.star_eq]

/-- If `S = rangeProj S ∘L T` for closed-range operators `S` and `T` and the polar proper splitting
of `T` converges, then the polar proper splitting of `S` converges. -/
theorem polarSplittingConverges_of_eq_rangeProj_comp {S T : H →L[ℂ] H}
    (hS : IsClosed (S.range : Set H)) (hT : IsClosed (T.range : Set H))
    (hST : S = rangeProj S ∘L T) (hconv : PolarSplittingConverges T hT) :
    PolarSplittingConverges S hS := by
  rw [polarSplittingConverges_iff_opNorm_lt_two hS]
  exact (opNorm_le_of_eq_rangeProj_comp hST).trans_lt
    ((polarSplittingConverges_iff_opNorm_lt_two hT).mp hconv)

end BasicDilationBounds

/-! ### 2. Orthogonal decompositions and Borel-calculus helpers -/

section DilationHelpers

private lemma opNorm_selfAdjoint_le_of_re_inner_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {D : E →L[ℂ] E} (hD : IsSelfAdjoint D)
    {r : ℝ} (hr : 0 ≤ r) (hbound : ∀ u : E, |RCLike.re ⟪u, D u⟫_ℂ| ≤ r * ‖u‖ ^ 2) :
    ‖D‖ ≤ r := by
  rw [D.norm_eq_iSup_rayleighQuotient (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hD)]
  refine ciSup_le fun u ↦ ?_
  by_cases hu : u = 0
  · subst hu; simp [ContinuousLinearMap.rayleighQuotient, hr]
  · rw [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply,
      abs_div, abs_of_nonneg (sq_nonneg ‖u‖),
      div_le_iff₀ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hu))]
    simpa only [inner_re_symm] using hbound u

private lemma re_inner_self_le_opNorm_mul_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (D : E →L[ℂ] E) (u : E) :
    |RCLike.re ⟪u, D u⟫_ℂ| ≤ ‖D‖ * ‖u‖ ^ 2 := by
  calc
    |RCLike.re ⟪u, D u⟫_ℂ| ≤ ‖⟪u, D u⟫_ℂ‖ := RCLike.abs_re_le_norm _
    _ ≤ ‖u‖ * ‖D u‖ := norm_inner_le_norm u (D u)
    _ ≤ ‖u‖ * (‖D‖ * ‖u‖) :=
      mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm D u) (norm_nonneg u)
    _ = ‖D‖ * ‖u‖ ^ 2 := by ring

private lemma re_inner_smul_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (s : ℝ) (x : E) :
    RCLike.re ⟪x, ((s : ℂ) • (1 : E →L[ℂ] E)) x⟫_ℂ = s * ‖x‖ ^ 2 := by
  rw [smul_apply, one_apply_eq_self, inner_smul_right, inner_self_eq_norm_sq_to_K]
  change RCLike.re ((s : ℂ) * (‖x‖ : ℂ) ^ 2) = s * ‖x‖ ^ 2
  norm_cast

/-- Linear isometric equivalence between a Hilbert space `F` and the `ℓ²` orthogonal direct sum
`WithLp 2 (E × Eᗮ)` associated to a complete submodule `E`. -/
noncomputable def orthDecompEquiv {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] (E : Submodule ℂ F) [CompleteSpace E] :
    F ≃ₗᵢ[ℂ] WithLp 2 (E × Eᗮ) :=
  { toLinearEquiv :=
    { toFun := fun x ↦ WithLp.toLp 2 (E.orthogonalProjectionOnto x, Eᗮ.orthogonalProjectionOnto x)
      map_add' := fun x y ↦ by
        refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_ <;> simp
      map_smul' := fun c x ↦ by
        refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_ <;> simp
      invFun := fun z ↦ (z.fst : F) + (z.snd : F)
      left_inv := fun x ↦ by
        simp [Submodule.coe_orthogonalProjectionOnto_apply]
      right_inv := fun z ↦ by
        refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_
        · simp [map_add, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self z.fst,
            E.orthogonalProjectionOnto_eq_zero_iff.mpr z.snd.2]
        · simp [map_add,
            Eᗮ.orthogonalProjectionOnto_eq_zero_iff.mpr (E.le_orthogonal_orthogonal z.fst.2),
            Submodule.orthogonalProjectionOnto_mem_subspace_eq_self z.snd] }
    norm_map' := fun x ↦ by
      change ‖WithLp.toLp 2 (E.orthogonalProjectionOnto x, Eᗮ.orthogonalProjectionOnto x)‖ = ‖x‖
      have hsq :
          ‖WithLp.toLp 2 (E.orthogonalProjectionOnto x, Eᗮ.orthogonalProjectionOnto x)‖ ^ 2 =
            ‖x‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]
        change ‖E.orthogonalProjectionOnto x‖ ^ 2 + ‖Eᗮ.orthogonalProjectionOnto x‖ ^ 2 =
          ‖x‖ ^ 2
        rw [← Submodule.norm_coe (E.orthogonalProjectionOnto x),
          ← Submodule.norm_coe (Eᗮ.orthogonalProjectionOnto x),
          Submodule.coe_orthogonalProjectionOnto_apply,
          Submodule.coe_orthogonalProjectionOnto_apply]
        exact (E.norm_sq_eq_add_norm_sq_starProjection x).symm
      nlinarith [norm_nonneg
        (WithLp.toLp 2 (E.orthogonalProjectionOnto x, Eᗮ.orthogonalProjectionOnto x)),
        norm_nonneg x] }

/-- Explicit formula for `(orthDecompEquiv E).symm` as subspace vector addition. -/
@[simp] theorem orthDecompEquiv_symm_apply {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] (E : Submodule ℂ F) [CompleteSpace E]
    (z : WithLp 2 (E × Eᗮ)) :
    (orthDecompEquiv E).symm z = (z.fst : F) + (z.snd : F) := by rfl

/-- The first coordinate of `orthDecompEquiv E x` is the orthogonal projection onto `E`. -/
@[simp] theorem orthDecompEquiv_fst_apply {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] (E : Submodule ℂ F) [CompleteSpace E] (x : F) :
    (orthDecompEquiv E x).fst = E.orthogonalProjectionOnto x := by rfl

/-- The second coordinate of `orthDecompEquiv E x` is the orthogonal projection onto `Eᗮ`. -/
@[simp] theorem orthDecompEquiv_snd_apply {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] (E : Submodule ℂ F) [CompleteSpace E] (x : F) :
    (orthDecompEquiv E x).snd = Eᗮ.orthogonalProjectionOnto x := by rfl

/-- Under `orthDecompEquiv E`, the orthogonal projection `E.starProjection` conjugates to the
top-left identity block operator `blockOp 1 0 0 0`. -/
theorem conj_orthDecompEquiv_starProjection {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] (E : Submodule ℂ F) [CompleteSpace E] :
    (orthDecompEquiv E).conjStarAlgEquiv E.starProjection =
      ContinuousLinearMap.blockOp (1 : E →L[ℂ] E) 0 0 (0 : Eᗮ →L[ℂ] Eᗮ) := by
  ext z
  have h1 : E.starProjection (z.fst : F) = (z.fst : F) :=
    Submodule.starProjection_eq_self_iff.mpr z.fst.2
  have h2 : E.starProjection (z.snd : F) = 0 :=
    LinearMap.mem_ker.mp ((Submodule.ker_starProjection E).symm ▸ z.snd.2)
  have hsum : E.starProjection ((orthDecompEquiv E).symm z) = (z.fst : F) := by
    change E.starProjection ((z.fst : F) + (z.snd : F)) = (z.fst : F)
    rw [map_add, h1, h2, add_zero]
  refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_
  · change E.orthogonalProjectionOnto (E.starProjection ((orthDecompEquiv E).symm z)) =
      (ContinuousLinearMap.blockOp (1 : E →L[ℂ] E) 0 0 (0 : Eᗮ →L[ℂ] Eᗮ) z).fst
    rw [hsum, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
    simp
  · change Eᗮ.orthogonalProjectionOnto (E.starProjection ((orthDecompEquiv E).symm z)) =
      (ContinuousLinearMap.blockOp (1 : E →L[ℂ] E) 0 0 (0 : Eᗮ →L[ℂ] Eᗮ) z).snd
    rw [hsum, Eᗮ.orthogonalProjectionOnto_eq_zero_iff.mpr (E.le_orthogonal_orthogonal z.fst.2)]
    simp

/-- Conjugation by a linear isometric equivalence preserves operator norm. -/
theorem norm_conjStarAlgEquiv {F G : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    (e : F ≃ₗᵢ[ℂ] G) (T : F →L[ℂ] F) :
    ‖e.conjStarAlgEquiv T‖ = ‖T‖ := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun y ↦ ?_
    rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, e.norm_map]
    exact (ContinuousLinearMap.le_opNorm T (e.symm y)).trans_eq (by rw [e.symm.norm_map])
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (e.conjStarAlgEquiv T)) fun x ↦ ?_
    have h := ContinuousLinearMap.le_opNorm (e.conjStarAlgEquiv T) (e x)
    simpa [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, e.norm_map] using h

/-- Conjugation by a linear isometric equivalence preserves self-adjointness. -/
theorem isSelfAdjoint_conjStarAlgEquiv_iff {F G : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    (e : F ≃ₗᵢ[ℂ] G) {T : F →L[ℂ] F} :
    IsSelfAdjoint (e.conjStarAlgEquiv T) ↔ IsSelfAdjoint T := by
  rw [isSelfAdjoint_iff, isSelfAdjoint_iff, ← map_star e.conjStarAlgEquiv]
  exact e.conjStarAlgEquiv.injective.eq_iff

/-- An invertible self-adjoint operator admits a self-adjoint two-sided bounded inverse. -/
theorem exists_inv_of_isSelfAdjoint_isUnit {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {M : F →L[ℂ] F} (hsa : IsSelfAdjoint M) (hu : IsUnit M) :
    ∃ N : F →L[ℂ] F, IsSelfAdjoint N ∧ M ∘L N = 1 ∧ N ∘L M = 1 := by
  obtain ⟨u, rfl⟩ := hu
  refine ⟨↑u⁻¹, ?_, u.mul_inv, u.inv_mul⟩
  rw [IsSelfAdjoint]
  have h1 : star (↑u⁻¹ : F →L[ℂ] F) * (u : F →L[ℂ] F) = 1 := by
    calc
      star (↑u⁻¹ : F →L[ℂ] F) * (u : F →L[ℂ] F) =
          star (↑u⁻¹ : F →L[ℂ] F) * star (u : F →L[ℂ] F) := by rw [hsa.star_eq]
      _ = star ((u : F →L[ℂ] F) * ↑u⁻¹) := (star_mul _ _).symm
      _ = 1 := by rw [u.mul_inv, star_one]
  calc
    star (↑u⁻¹ : F →L[ℂ] F) = star (↑u⁻¹ : F →L[ℂ] F) * ((u : F →L[ℂ] F) * ↑u⁻¹) := by
      rw [u.mul_inv, mul_one]
    _ = (star (↑u⁻¹ : F →L[ℂ] F) * (u : F →L[ℂ] F)) * ↑u⁻¹ := (mul_assoc _ _ _).symm
    _ = ↑u⁻¹ := by rw [h1, one_mul]

/-- Any self-adjoint bounded operator `B` admits arbitrarily small self-adjoint perturbations `Z`
with `‖Z‖ ≤ η` such that `B + Z` is invertible. -/
theorem exists_selfAdjoint_perturbation_isUnit {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (B : F →L[ℂ] F) (hB : IsSelfAdjoint B) {η : ℝ} (hη : 0 < η) :
    ∃ Z : F →L[ℂ] F, IsSelfAdjoint Z ∧ ‖Z‖ ≤ η ∧ IsUnit (B + Z) := by
  have : IsStarNormal B := hB.isStarNormal
  let S : Set (spectrum ℂ B) := {z | ‖(z : ℂ)‖ ≤ η / 2}
  have hS : MeasurableSet S :=
    (isClosed_le (continuous_norm.comp continuous_subtype_val) continuous_const).measurableSet
  let P : F →L[ℂ] F := B.spectralPVM.proj S hS
  let Z : F →L[ℂ] F := (η : ℂ) • P
  have hZsa : IsSelfAdjoint Z := by
    rw [IsSelfAdjoint, star_smul, Complex.star_def, Complex.conj_ofReal,
      (B.spectralPVM.isSelfAdjoint_proj S hS).star_eq]
  have hPnorm : ‖P‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound P zero_le_one fun ξ ↦ by
      simpa only [one_mul] using B.spectralPVM.norm_proj_apply_le S hS ξ
  have hZnorm : ‖Z‖ ≤ η := by
    rw [norm_smul, Complex.norm_of_nonneg hη.le]
    exact mul_le_of_le_one_right hη.le hPnorm
  let idB : TauCeti.BoundedBorelFunction (spectrum ℂ B) :=
    TauCeti.BoundedBorelFunction.ofContinuousMap ((ContinuousMap.id ℂ).restrict (spectrum ℂ B))
  let indS : TauCeti.BoundedBorelFunction (spectrum ℂ B) :=
    TauCeti.BoundedBorelFunction.indicator S hS 1
  let u : TauCeti.BoundedBorelFunction (spectrum ℂ B) := idB + (η : ℂ) • indS
  have hu_lower : ∀ z : spectrum ℂ B, η / 2 ≤ ‖u z‖ := fun z ↦ by
    have hz : u z = (z : ℂ) + (η : ℂ) * Set.indicator S (1 : spectrum ℂ B → ℂ) z := by
      rw [TauCeti.BoundedBorelFunction.add_apply, TauCeti.BoundedBorelFunction.smul_apply,
        TauCeti.BoundedBorelFunction.ofContinuousMap_apply,
        TauCeti.BoundedBorelFunction.indicator_apply]
      rfl
    rw [hz]
    by_cases hzS : z ∈ S
    · simp only [Set.indicator_of_mem hzS, Pi.one_apply, mul_one]
      have htri : ‖(η : ℂ)‖ - ‖(z : ℂ)‖ ≤ ‖(z : ℂ) + (η : ℂ)‖ := by
        simpa [add_comm] using norm_sub_norm_le (η : ℂ) (-(z : ℂ))
      rw [Complex.norm_of_nonneg hη.le] at htri
      have hz_le : ‖(z : ℂ)‖ ≤ η / 2 := hzS
      linarith
    · simp only [Set.indicator_of_notMem hzS, mul_zero, add_zero]
      exact le_of_lt (not_le.mp hzS)
  let v : TauCeti.BoundedBorelFunction (spectrum ℂ B) :=
    TauCeti.BoundedBorelFunction.ofFunction (fun z ↦ (u z)⁻¹) u.measurable.inv
      ⟨2 / η, by positivity, fun z ↦ by
        rw [norm_inv]
        exact (inv_anti₀ (by positivity) (hu_lower z)).trans_eq (by ring)⟩
  have huv : u * v = 1 := by
    ext z
    have hne : u z ≠ 0 := fun h0 ↦ by
      have := hu_lower z; rw [h0, norm_zero] at this; linarith
    simp [v, mul_inv_cancel₀ hne]
  have hvu : v * u = 1 := by rw [mul_comm, huv]
  have hBZ : B + Z = B.borelCalculus u := by
    change B + (η : ℂ) • P = B.borelCalculus (idB + (η : ℂ) • indS)
    rw [map_add, map_smul]
    have h1 : B.borelCalculus idB = B := B.borelCalculus_restrict_id
    have h2 : B.borelCalculus indS = P := B.borelCalculus_indicator hS
    rw [h1, h2]
  refine ⟨Z, hZsa, hZnorm, ?_⟩
  rw [hBZ]
  exact isUnit_iff_exists.mpr ⟨B.borelCalculus v,
    by rw [← map_mul, huv, map_one], by rw [← map_mul, hvu, map_one]⟩

private lemma blockOp_eq_topLeft_of_proj_mul {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
    (N : WithLp 2 (E₁ × E₂) →L[ℂ] WithLp 2 (E₁ × E₂))
    (hL : ContinuousLinearMap.blockOp (1 : E₁ →L[ℂ] E₁) 0 0 (0 : E₂ →L[ℂ] E₂) * N = N)
    (hR : N * ContinuousLinearMap.blockOp (1 : E₁ →L[ℂ] E₁) 0 0 (0 : E₂ →L[ℂ] E₂) = N) :
    N = ContinuousLinearMap.blockOp N.blockEntry11 0 0 0 := by
  have hN0 : N = ContinuousLinearMap.blockOp N.blockEntry11 N.blockEntry12
      N.blockEntry21 N.blockEntry22 := (ContinuousLinearMap.blockOp_blockEntries N).symm
  have hL' := hL
  have hR' := hR
  conv_lhs at hL' => rw [hN0]
  conv_rhs at hL' => rw [hN0]
  conv_lhs at hR' => rw [hN0]
  conv_rhs at hR' => rw [hN0]
  rw [ContinuousLinearMap.blockOp_mul_blockOp, ContinuousLinearMap.blockOp_eq_iff] at hL' hR'
  simp only [ContinuousLinearMap.comp_zero, ContinuousLinearMap.zero_comp,
    ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp,
    ContinuousLinearMap.one_def, add_zero] at hL' hR'
  conv_lhs => rw [hN0]
  rw [← hR'.2.1, ← hL'.2.2.1, ← hL'.2.2.2]

private lemma starProjection_proj_range_eq {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {P₁ : F →L[ℂ] F} (hP₁_star : IsStarProjection P₁) [CompleteSpace P₁.range] :
    P₁.range.starProjection = P₁ := by
  have hP₁_idem : P₁ ∘L P₁ = P₁ := hP₁_star.isIdempotentElem
  ext x
  have hx1 : P₁ x ∈ P₁.range := LinearMap.mem_range_self (P₁ : F →ₗ[ℂ] F) x
  have hx2 : x - P₁ x ∈ P₁.rangeᗮ := by
    rw [Submodule.mem_orthogonal]
    rintro _ ⟨y, rfl⟩
    have hPadj : P₁.adjoint = P₁ := by
      rw [← ContinuousLinearMap.star_eq_adjoint, hP₁_star.isSelfAdjoint.star_eq]
    calc
      ⟪P₁ y, x - P₁ x⟫_ℂ = ⟪y, P₁.adjoint (x - P₁ x)⟫_ℂ :=
        (ContinuousLinearMap.adjoint_inner_right P₁ y (x - P₁ x)).symm
      _ = ⟪y, P₁ x - (P₁ ∘L P₁) x⟫_ℂ := by rw [hPadj, map_sub, ContinuousLinearMap.comp_apply]
      _ = 0 := by rw [hP₁_idem, sub_self, inner_zero_right]
  calc
    P₁.range.starProjection x = P₁.range.starProjection (P₁ x + (x - P₁ x)) := by abel_nf
    _ = P₁.range.starProjection (P₁ x) + P₁.range.starProjection (x - P₁ x) := map_add _ _ _
    _ = P₁ x + 0 := by
      rw [Submodule.starProjection_eq_self_iff.mpr hx1]
      congr 1
      exact LinearMap.mem_ker.mp ((Submodule.ker_starProjection P₁.range).symm ▸ hx2)
    _ = P₁ x := add_zero _

private lemma spectral_split_blocks_of_proj {F F₁ F₂ : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup F₁] [InnerProductSpace ℂ F₁] [CompleteSpace F₁]
    [NormedAddCommGroup F₂] [InnerProductSpace ℂ F₂] [CompleteSpace F₂]
    (e : F ≃ₗᵢ[ℂ] WithLp 2 (F₁ × F₂))
    {A P₁ Q₁ : F →L[ℂ] F} (hAsa : IsSelfAdjoint A)
    (heP₁ : e.conjStarAlgEquiv P₁ =
      ContinuousLinearMap.blockOp (1 : F₁ →L[ℂ] F₁) 0 0 (0 : F₂ →L[ℂ] F₂))
    (hcommP₁ : Commute A P₁)
    (hAQ₁ : A * Q₁ = P₁) (hQ₁A : Q₁ * A = P₁)
    (hP₁Q₁ : P₁ * Q₁ = Q₁) (hQ₁P₁ : Q₁ * P₁ = Q₁)
    {r : ℝ} (hAP₀_norm : ‖A * (1 - P₁)‖ ≤ r) :
    ∃ (A₁ B₁ : F₁ →L[ℂ] F₁) (A₀ : F₂ →L[ℂ] F₂),
      IsSelfAdjoint A₁ ∧ IsSelfAdjoint B₁ ∧ IsSelfAdjoint A₀ ∧
      A₁ ∘L B₁ = 1 ∧ B₁ ∘L A₁ = 1 ∧ ‖A₀‖ ≤ r ∧
      e.conjStarAlgEquiv A = ContinuousLinearMap.blockOp A₁ 0 0 A₀ := by
  set M : WithLp 2 (F₁ × F₂) →L[ℂ] WithLp 2 (F₁ × F₂) := e.conjStarAlgEquiv A
  have hMsa : IsSelfAdjoint M := (isSelfAdjoint_conjStarAlgEquiv_iff e).mpr hAsa
  let A₁ : F₁ →L[ℂ] F₁ := M.blockEntry11
  let A₀ : F₂ →L[ℂ] F₂ := M.blockEntry22
  have hMP₁ : M * ContinuousLinearMap.blockOp 1 0 0 0 =
      ContinuousLinearMap.blockOp 1 0 0 0 * M := by
    rw [← heP₁, ← map_mul, hcommP₁.eq, map_mul]
  have hM_diag : M = ContinuousLinearMap.blockOp A₁ 0 0 A₀ := by
    have hL : M = ContinuousLinearMap.blockOp M.blockEntry11 M.blockEntry12
        M.blockEntry21 M.blockEntry22 := (ContinuousLinearMap.blockOp_blockEntries M).symm
    conv_lhs at hMP₁ => rw [hL]
    conv_rhs at hMP₁ => rw [hL]
    rw [ContinuousLinearMap.blockOp_mul_blockOp,
      ContinuousLinearMap.blockOp_mul_blockOp] at hMP₁
    simp only [ContinuousLinearMap.comp_zero, ContinuousLinearMap.zero_comp,
      ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp,
      ContinuousLinearMap.one_def, add_zero,
      ContinuousLinearMap.blockOp_eq_iff] at hMP₁
    conv_lhs => rw [hL]
    rw [hMP₁.2.1, ← hMP₁.2.2.1]
  have hsa_blocks : IsSelfAdjoint A₁ ∧ IsSelfAdjoint A₀ := by
    have hMsa' := hMsa
    rw [hM_diag, ContinuousLinearMap.isSelfAdjoint_blockOp_iff] at hMsa'
    exact ⟨hMsa'.1, hMsa'.2.1⟩
  set N : WithLp 2 (F₁ × F₂) →L[ℂ] WithLp 2 (F₁ × F₂) := e.conjStarAlgEquiv Q₁
  let B₁ : F₁ →L[ℂ] F₁ := N.blockEntry11
  have hN_diag : N = ContinuousLinearMap.blockOp B₁ 0 0 0 :=
    blockOp_eq_topLeft_of_proj_mul N
      (by rw [← heP₁, ← map_mul, hP₁Q₁])
      (by rw [← heP₁, ← map_mul, hQ₁P₁])
  have hMN : M * N = ContinuousLinearMap.blockOp (1 : F₁ →L[ℂ] F₁) 0 0 (0 : F₂ →L[ℂ] F₂) := by
    rw [← heP₁, ← hAQ₁, map_mul]
  have hNM : N * M = ContinuousLinearMap.blockOp (1 : F₁ →L[ℂ] F₁) 0 0 (0 : F₂ →L[ℂ] F₂) := by
    rw [← heP₁, ← hQ₁A, map_mul]
  have hA₁B₁ : A₁ ∘L B₁ = 1 := by
    rw [hM_diag, hN_diag, ContinuousLinearMap.blockOp_mul_blockOp,
      ContinuousLinearMap.blockOp_eq_iff] at hMN
    simpa [ContinuousLinearMap.comp_zero, add_zero] using hMN.1
  have hB₁A₁ : B₁ ∘L A₁ = 1 := by
    rw [hM_diag, hN_diag, ContinuousLinearMap.blockOp_mul_blockOp,
      ContinuousLinearMap.blockOp_eq_iff] at hNM
    simpa [ContinuousLinearMap.zero_comp, add_zero] using hNM.1
  have hB₁sa : IsSelfAdjoint B₁ := by
    rw [isSelfAdjoint_iff]
    calc
      star B₁ = star B₁ * (A₁ * B₁) := by rw [ContinuousLinearMap.mul_def A₁ B₁, hA₁B₁, mul_one]
      _ = (star B₁ * star A₁) * B₁ := by rw [hsa_blocks.1.star_eq, mul_assoc]
      _ = star (A₁ * B₁) * B₁ := by rw [star_mul]
      _ = B₁ := by rw [ContinuousLinearMap.mul_def A₁ B₁, hA₁B₁, star_one, one_mul]
  have hA₀_norm : ‖A₀‖ ≤ r := by
    have hconj_small :
        e.conjStarAlgEquiv (A * (1 - P₁)) = ContinuousLinearMap.blockOp 0 0 0 A₀ := by
      rw [map_mul, map_sub, map_one, heP₁]
      change M * (1 - ContinuousLinearMap.blockOp 1 0 0 0) = ContinuousLinearMap.blockOp 0 0 0 A₀
      have h1 : (1 : WithLp 2 (F₁ × F₂) →L[ℂ] WithLp 2 (F₁ × F₂)) -
          ContinuousLinearMap.blockOp 1 0 0 0 = ContinuousLinearMap.blockOp 0 0 0 1 := by
        rw [← ContinuousLinearMap.blockOp_one, ← ContinuousLinearMap.blockOp_sub]
        simp
      rw [h1, hM_diag, ContinuousLinearMap.blockOp_mul_blockOp]
      simp [← ContinuousLinearMap.mul_def]
    calc
      ‖A₀‖ = ‖(ContinuousLinearMap.blockOp (0 : F₁ →L[ℂ] F₁) 0 0 A₀).blockEntry22‖ := by
        rw [ContinuousLinearMap.blockEntry22_blockOp]
      _ ≤ ‖ContinuousLinearMap.blockOp (0 : F₁ →L[ℂ] F₁) 0 0 A₀‖ :=
        ContinuousLinearMap.opNorm_blockEntry22_le _
      _ = ‖A * (1 - P₁)‖ := by rw [← hconj_small, norm_conjStarAlgEquiv]
      _ ≤ r := hAP₀_norm
  exact ⟨A₁, B₁, A₀, hsa_blocks.1, hB₁sa, hsa_blocks.2, hA₁B₁, hB₁A₁, hA₀_norm, hM_diag⟩

/-- Spectral threshold decomposition of a self-adjoint operator `A` at threshold `r > 0`:
splits the Hilbert space orthogonally into `F₁ × F₁ᗮ` so that `A` becomes `blockOp A₁ 0 0 A₀`
with self-adjoint invertible `A₁` (two-sided self-adjoint inverse `B₁`) and `‖A₀‖ ≤ r`. -/
theorem exists_spectral_threshold_split {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {A : F →L[ℂ] F} (hAsa : IsSelfAdjoint A) {r : ℝ} (hr : 0 < r) :
    ∃ (F₁ : Submodule ℂ F) (_ : CompleteSpace F₁)
      (e : F ≃ₗᵢ[ℂ] WithLp 2 (F₁ × F₁ᗮ))
      (A₁ B₁ : F₁ →L[ℂ] F₁) (A₀ : F₁ᗮ →L[ℂ] F₁ᗮ),
      IsSelfAdjoint A₁ ∧ IsSelfAdjoint B₁ ∧ IsSelfAdjoint A₀ ∧
      A₁ ∘L B₁ = 1 ∧ B₁ ∘L A₁ = 1 ∧ ‖A₀‖ ≤ r ∧
      e.conjStarAlgEquiv A = ContinuousLinearMap.blockOp A₁ 0 0 A₀ := by
  have : IsStarNormal A := hAsa.isStarNormal
  let S : Set (spectrum ℂ A) := {z | r < ‖(z : ℂ)‖}
  have hS : MeasurableSet S :=
    (isOpen_lt continuous_const (continuous_norm.comp continuous_subtype_val)).measurableSet
  let P₁ : F →L[ℂ] F := A.spectralPVM.proj S hS
  have hP₁_star : IsStarProjection P₁ := A.spectralPVM.isStarProjection_proj S hS
  have hP₁_idem : P₁ ∘L P₁ = P₁ := hP₁_star.isIdempotentElem
  let F₁ : Submodule ℂ F := P₁.range
  have hF₁_eq_ker : F₁ = (1 - P₁).ker := by
    ext x
    simp only [F₁, LinearMap.mem_range, ContinuousLinearMap.coe_coe, LinearMap.mem_ker,
      sub_apply, one_apply_eq_self, sub_eq_zero]
    refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun hx ↦ ⟨x, hx.symm⟩⟩
    rw [← hy]; exact (DFunLike.congr_fun hP₁_idem y).symm
  have hF₁_closed : IsClosed (F₁ : Set F) := by
    rw [hF₁_eq_ker]; exact ContinuousLinearMap.isClosed_ker (1 - P₁)
  have : CompleteSpace F₁ := hF₁_closed.completeSpace_coe
  let e : F ≃ₗᵢ[ℂ] WithLp 2 (F₁ × F₁ᗮ) := orthDecompEquiv F₁
  have heP₁ : e.conjStarAlgEquiv P₁ =
      ContinuousLinearMap.blockOp (1 : F₁ →L[ℂ] F₁) 0 0 (0 : F₁ᗮ →L[ℂ] F₁ᗮ) := by
    rw [← starProjection_proj_range_eq hP₁_star]
    exact conj_orthDecompEquiv_starProjection F₁
  let idA : TauCeti.BoundedBorelFunction (spectrum ℂ A) :=
    TauCeti.BoundedBorelFunction.ofContinuousMap ((ContinuousMap.id ℂ).restrict (spectrum ℂ A))
  let indS : TauCeti.BoundedBorelFunction (spectrum ℂ A) :=
    TauCeti.BoundedBorelFunction.indicator S hS 1
  have hA_bc : A.borelCalculus idA = A := A.borelCalculus_restrict_id
  have hP₁_bc : A.borelCalculus indS = P₁ := A.borelCalculus_indicator hS
  have hcommP₁ : Commute A P₁ := by
    rw [← hP₁_bc]; exact A.commute_borelCalculus indS
  let gInv : TauCeti.BoundedBorelFunction (spectrum ℂ A) :=
    TauCeti.BoundedBorelFunction.ofFunction
      (fun z ↦ Set.indicator S (fun w : spectrum ℂ A ↦ (w : ℂ)⁻¹) z)
      ((measurable_subtype_coe.inv).indicator hS)
      ⟨1 / r, by positivity, fun z ↦ by
        by_cases hz : z ∈ S
        · simp only [Set.indicator_of_mem hz, norm_inv]
          exact (inv_anti₀ hr (le_of_lt hz)).trans_eq (one_div r).symm
        · simp only [Set.indicator_of_notMem hz, norm_zero]; positivity⟩
  have hid_gInv : idA * gInv = indS := by
    ext z
    by_cases hz : z ∈ S
    · have hne : (z : ℂ) ≠ 0 := fun h0 ↦ by
        have : r < ‖(z : ℂ)‖ := hz; rw [h0, norm_zero] at this; linarith
      simp [idA, gInv, indS, TauCeti.BoundedBorelFunction.indicator_apply, hz, mul_inv_cancel₀ hne]
    · simp [idA, gInv, indS, TauCeti.BoundedBorelFunction.indicator_apply, hz]
  have hgInv_id : gInv * idA = indS := by rw [mul_comm gInv idA, hid_gInv]
  let Q₁ : F →L[ℂ] F := A.borelCalculus gInv
  have hAQ₁ : A * Q₁ = P₁ := by
    rw [← hA_bc, ← hP₁_bc, ← map_mul, hid_gInv]
  have hQ₁A : Q₁ * A = P₁ := by
    rw [← hA_bc, ← hP₁_bc, ← map_mul, hgInv_id]
  have hind_gInv : indS * gInv = gInv := by
    ext z
    by_cases hz : z ∈ S <;>
      simp [indS, gInv, TauCeti.BoundedBorelFunction.indicator_apply, hz]
  have hgInv_ind : gInv * indS = gInv := by rw [mul_comm gInv indS, hind_gInv]
  have hP₁Q₁ : P₁ * Q₁ = Q₁ := by
    rw [← hP₁_bc, ← map_mul, hind_gInv]
  have hQ₁P₁ : Q₁ * P₁ = Q₁ := by
    rw [← hP₁_bc, ← map_mul, hgInv_ind]
  let fSmall : TauCeti.BoundedBorelFunction (spectrum ℂ A) := idA * (1 - indS)
  have hfSmall : ∀ z : spectrum ℂ A, ‖fSmall z‖ ≤ r := fun z ↦ by
    by_cases hz : z ∈ S
    · simp [fSmall, idA, indS, TauCeti.BoundedBorelFunction.indicator_apply, hz, hr.le]
    · have hz' : ¬ r < ‖(z : ℂ)‖ := hz
      simp [fSmall, idA, indS, TauCeti.BoundedBorelFunction.indicator_apply, hz, not_lt.mp hz']
  have hAP₀_norm : ‖A * (1 - P₁)‖ ≤ r := by
    have hAP₀ : A * (1 - P₁) = A.borelCalculus fSmall := by
      change A * (1 - P₁) = A.borelCalculus (idA * (1 - indS))
      rw [map_mul, map_sub, map_one, hA_bc, hP₁_bc]
    rw [hAP₀]
    exact A.norm_borelCalculus_le hr.le hfSmall
  obtain ⟨A₁, B₁, A₀, hA₁sa, hB₁sa, hA₀sa, hA₁B₁, hB₁A₁, hA₀_norm, hM_diag⟩ :=
    spectral_split_blocks_of_proj e hAsa heP₁ hcommP₁ hAQ₁ hQ₁A hP₁Q₁ hQ₁P₁ hAP₀_norm
  exact ⟨F₁, inferInstance, e, A₁, B₁, A₀, hA₁sa, hB₁sa, hA₀sa, hA₁B₁, hB₁A₁, hA₀_norm, hM_diag⟩

private lemma dilation_re_inner_bounds {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [CompleteSpace E₂]
    (A Pminus Pplus : E₁ →L[ℂ] E₁) (C : E₂ →L[ℂ] E₁) (K : E₂ →L[ℂ] E₁) (s : ℝ)
    (hAsa : IsSelfAdjoint A) (hPminus_sa : IsSelfAdjoint Pminus) (hPplus_sa : IsSelfAdjoint Pplus)
    (hPminus_sq : Pminus * Pminus = (s : ℂ) • 1 - A)
    (hPplus_sq : Pplus * Pplus = (s : ℂ) • 1 + A)
    (hPcomm : Commute Pminus Pplus) (hCK : Pminus ∘L Pplus ∘L K = C) (hKnorm : ‖K‖ ≤ 1)
    (hs0 : 0 ≤ s) :
    ‖ContinuousLinearMap.blockOp A C C.adjoint (-(K.adjoint ∘L A ∘L K))‖ ≤ s := by
  let D₀ : E₂ →L[ℂ] E₂ := -(K.adjoint ∘L A ∘L K)
  have hD₀sa : IsSelfAdjoint D₀ := by
    rw [isSelfAdjoint_iff, ContinuousLinearMap.star_eq_adjoint]
    change (-(K.adjoint ∘L A ∘L K)).adjoint = -(K.adjoint ∘L A ∘L K)
    rw [map_neg, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint, ← ContinuousLinearMap.star_eq_adjoint A, hAsa.star_eq,
      ContinuousLinearMap.comp_assoc]
  let M₀ : WithLp 2 (E₁ × E₂) →L[ℂ] WithLp 2 (E₁ × E₂) :=
    ContinuousLinearMap.blockOp A C C.adjoint D₀
  have hM₀sa : IsSelfAdjoint M₀ :=
    ContinuousLinearMap.isSelfAdjoint_blockOp_iff.mpr
      ⟨hAsa, hD₀sa, (ContinuousLinearMap.adjoint_adjoint C).symm⟩
  have hPplus_quad : ∀ u : E₁, RCLike.re ⟪u, A u⟫_ℂ = ‖Pplus u‖ ^ 2 - s * ‖u‖ ^ 2 := fun u ↦ by
    have h1 : RCLike.re ⟪u, (Pplus * Pplus) u⟫_ℂ = ‖Pplus u‖ ^ 2 := by
      rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
        hPplus_sa.star_eq, inner_self_eq_norm_sq]
    have h2 := congrArg (fun T : E₁ →L[ℂ] E₁ ↦ RCLike.re ⟪u, T u⟫_ℂ) hPplus_sq
    rw [h1] at h2
    change ‖Pplus u‖ ^ 2 = RCLike.re ⟪u, ((s : ℂ) • (1 : E₁ →L[ℂ] E₁)) u + A u⟫_ℂ at h2
    rw [inner_add_right, map_add, re_inner_smul_one] at h2
    linarith
  have hPminus_quad : ∀ u : E₁, -RCLike.re ⟪u, A u⟫_ℂ = ‖Pminus u‖ ^ 2 - s * ‖u‖ ^ 2 := fun u ↦ by
    have h1 : RCLike.re ⟪u, (Pminus * Pminus) u⟫_ℂ = ‖Pminus u‖ ^ 2 := by
      rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
        hPminus_sa.star_eq, inner_self_eq_norm_sq]
    have h2 := congrArg (fun T : E₁ →L[ℂ] E₁ ↦ RCLike.re ⟪u, T u⟫_ℂ) hPminus_sq
    rw [h1] at h2
    change ‖Pminus u‖ ^ 2 = RCLike.re ⟪u, ((s : ℂ) • (1 : E₁ →L[ℂ] E₁)) u - A u⟫_ℂ at h2
    rw [inner_sub_right, map_sub, re_inner_smul_one] at h2
    linarith
  refine opNorm_selfAdjoint_le_of_re_inner_le hM₀sa hs0 fun z ↦ abs_le.mpr ⟨?_, ?_⟩
  · let x := z.fst
    let y := z.snd
    have hKy : ‖K y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
      have h1 : ‖K y‖ ≤ ‖y‖ :=
        (ContinuousLinearMap.le_opNorm K y).trans
          (mul_le_of_le_one_left (norm_nonneg y) hKnorm)
      nlinarith [norm_nonneg (K y), norm_nonneg y]
    have hD₀y : RCLike.re ⟪y, D₀ y⟫_ℂ = ‖Pminus (K y)‖ ^ 2 - s * ‖K y‖ ^ 2 := by
      have h0 : RCLike.re ⟪y, D₀ y⟫_ℂ = -RCLike.re ⟪K y, A (K y)⟫_ℂ := by
        change RCLike.re ⟪y, -(K.adjoint (A (K y)))⟫_ℂ = -RCLike.re ⟪K y, A (K y)⟫_ℂ
        rw [inner_neg_right, map_neg, ContinuousLinearMap.adjoint_inner_right]
      rw [h0, hPminus_quad (K y)]
    have hcross :
        RCLike.re ⟪x, C y⟫_ℂ + RCLike.re ⟪y, C.adjoint x⟫_ℂ =
          2 * RCLike.re ⟪Pplus x, Pminus (K y)⟫_ℂ := by
      have hsym : RCLike.re ⟪y, C.adjoint x⟫_ℂ = RCLike.re ⟪x, C y⟫_ℂ := by
        rw [ContinuousLinearMap.adjoint_inner_right, inner_re_symm]
      have hC : ⟪x, C y⟫_ℂ = ⟪Pplus x, Pminus (K y)⟫_ℂ := by
        have hCy : C y = Pplus (Pminus (K y)) := by
          have h1 := DFunLike.congr_fun hCK y
          have hpm : Pminus ∘L Pplus = Pplus ∘L Pminus := by
            rw [← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def, hPcomm.eq]
          rw [← ContinuousLinearMap.comp_assoc, hpm, ContinuousLinearMap.comp_assoc,
            ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply] at h1
          exact h1.symm
        rw [hCy, ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
          hPplus_sa.star_eq]
      rw [hsym, hC]; ring
    have hsum_sq : 0 ≤ ‖Pplus x + Pminus (K y)‖ ^ 2 := sq_nonneg _
    rw [norm_add_sq (𝕜 := ℂ)] at hsum_sq
    have hz_sq : ‖z‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 z
    have hinner :
        RCLike.re ⟪z, M₀ z⟫_ℂ =
          RCLike.re ⟪x, A x⟫_ℂ + (RCLike.re ⟪x, C y⟫_ℂ + RCLike.re ⟪y, C.adjoint x⟫_ℂ) +
            RCLike.re ⟪y, D₀ y⟫_ℂ := by
      simp only [M₀, ContinuousLinearMap.inner_blockOp_apply, x, y, map_add]; ring
    nlinarith [hPplus_quad x]
  · let x := z.fst
    let y := z.snd
    have hKy : ‖K y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
      have h1 : ‖K y‖ ≤ ‖y‖ :=
        (ContinuousLinearMap.le_opNorm K y).trans
          (mul_le_of_le_one_left (norm_nonneg y) hKnorm)
      nlinarith [norm_nonneg (K y), norm_nonneg y]
    have hD₀y : -RCLike.re ⟪y, D₀ y⟫_ℂ = ‖Pplus (K y)‖ ^ 2 - s * ‖K y‖ ^ 2 := by
      have h0 : -RCLike.re ⟪y, D₀ y⟫_ℂ = RCLike.re ⟪K y, A (K y)⟫_ℂ := by
        change -RCLike.re ⟪y, -(K.adjoint (A (K y)))⟫_ℂ = RCLike.re ⟪K y, A (K y)⟫_ℂ
        rw [inner_neg_right, map_neg, neg_neg, ContinuousLinearMap.adjoint_inner_right]
      rw [h0, hPplus_quad (K y)]
    have hcross :
        RCLike.re ⟪x, C y⟫_ℂ + RCLike.re ⟪y, C.adjoint x⟫_ℂ =
          2 * RCLike.re ⟪Pminus x, Pplus (K y)⟫_ℂ := by
      have hsym : RCLike.re ⟪y, C.adjoint x⟫_ℂ = RCLike.re ⟪x, C y⟫_ℂ := by
        rw [ContinuousLinearMap.adjoint_inner_right, inner_re_symm]
      have hC : ⟪x, C y⟫_ℂ = ⟪Pminus x, Pplus (K y)⟫_ℂ := by
        have hCy : C y = Pminus (Pplus (K y)) := by
          have h1 := DFunLike.congr_fun hCK y
          rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply] at h1
          exact h1.symm
        rw [hCy, ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
          hPminus_sa.star_eq]
      rw [hsym, hC]; ring
    have hsub_sq : 0 ≤ ‖Pminus x - Pplus (K y)‖ ^ 2 := sq_nonneg _
    rw [norm_sub_sq (𝕜 := ℂ)] at hsub_sq
    have hz_sq : ‖z‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 z
    have hinner :
        RCLike.re ⟪z, M₀ z⟫_ℂ =
          RCLike.re ⟪x, A x⟫_ℂ + (RCLike.re ⟪x, C y⟫_ℂ + RCLike.re ⟪y, C.adjoint x⟫_ℂ) +
            RCLike.re ⟪y, D₀ y⟫_ℂ := by
      simp only [M₀, ContinuousLinearMap.inner_blockOp_apply, x, y, map_add]; ring
    nlinarith [hPminus_quad x]

private lemma exists_dilation_blockOp {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [CompleteSpace E₂]
    (A : E₁ →L[ℂ] E₁) (hAsa : IsSelfAdjoint A) (C : E₂ →L[ℂ] E₁) {s : ℝ} (hs0 : 0 ≤ s)
    (hgram : ∀ x : E₁, ‖A x‖ ^ 2 + ‖C.adjoint x‖ ^ 2 ≤ s ^ 2 * ‖x‖ ^ 2) :
    ∃ D₀ : E₂ →L[ℂ] E₂, IsSelfAdjoint D₀ ∧
      ‖ContinuousLinearMap.blockOp A C C.adjoint D₀‖ ≤ s := by
  have hAnorm : ‖A‖ ≤ s := by
    refine ContinuousLinearMap.opNorm_le_bound A hs0 fun x ↦ ?_
    have hx := hgram x
    nlinarith [sq_nonneg ‖C.adjoint x‖, norm_nonneg (A x), mul_nonneg hs0 (norm_nonneg x)]
  let Qminus : E₁ →L[ℂ] E₁ := (s : ℂ) • (1 : E₁ →L[ℂ] E₁) - A
  let Qplus : E₁ →L[ℂ] E₁ := (s : ℂ) • (1 : E₁ →L[ℂ] E₁) + A
  have hQminus_pos : 0 ≤ Qminus := by
    rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def']
    refine ⟨?_, fun x ↦ ?_⟩
    · rw [isSelfAdjoint_iff]
      change star ((s : ℂ) • (1 : E₁ →L[ℂ] E₁) - A) = (s : ℂ) • 1 - A
      rw [star_sub, star_smul, Complex.star_def, Complex.conj_ofReal, star_one, hAsa.star_eq]
    · have habs := re_inner_self_le_opNorm_mul_sq A x
      have hA_le : RCLike.re ⟪x, A x⟫_ℂ ≤ s * ‖x‖ ^ 2 :=
        (le_abs_self _).trans (habs.trans (by gcongr))
      rw [ContinuousLinearMap.reApplyInnerSelf_apply, inner_re_symm]
      change 0 ≤ RCLike.re ⟪x, ((s : ℂ) • (1 : E₁ →L[ℂ] E₁)) x - A x⟫_ℂ
      rw [inner_sub_right, map_sub, re_inner_smul_one]
      linarith
  have hQplus_pos : 0 ≤ Qplus := by
    rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def']
    refine ⟨?_, fun x ↦ ?_⟩
    · rw [isSelfAdjoint_iff]
      change star ((s : ℂ) • (1 : E₁ →L[ℂ] E₁) + A) = (s : ℂ) • 1 + A
      rw [star_add, star_smul, Complex.star_def, Complex.conj_ofReal, star_one, hAsa.star_eq]
    · have habs := re_inner_self_le_opNorm_mul_sq A x
      have hA_ge : -(s * ‖x‖ ^ 2) ≤ RCLike.re ⟪x, A x⟫_ℂ :=
        (neg_le_neg (habs.trans (by gcongr))).trans (neg_abs_le _)
      rw [ContinuousLinearMap.reApplyInnerSelf_apply, inner_re_symm]
      change 0 ≤ RCLike.re ⟪x, ((s : ℂ) • (1 : E₁ →L[ℂ] E₁)) x + A x⟫_ℂ
      rw [inner_add_right, map_add, re_inner_smul_one]
      linarith
  set Pminus : E₁ →L[ℂ] E₁ := CFC.sqrt Qminus
  set Pplus : E₁ →L[ℂ] E₁ := CFC.sqrt Qplus
  have hPminus_sa : IsSelfAdjoint Pminus := IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg Qminus)
  have hPplus_sa : IsSelfAdjoint Pplus := IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg Qplus)
  have hPminus_sq : Pminus * Pminus = Qminus := CFC.sqrt_mul_sqrt_self Qminus hQminus_pos
  have hPplus_sq : Pplus * Pplus = Qplus := CFC.sqrt_mul_sqrt_self Qplus hQplus_pos
  have hsmul_one_comm : ∀ (T : E₁ →L[ℂ] E₁),
      ((s : ℂ) • (1 : E₁ →L[ℂ] E₁)) * T = T * ((s : ℂ) • (1 : E₁ →L[ℂ] E₁)) := fun T ↦ by
    change ((s : ℂ) • (1 : E₁ →L[ℂ] E₁)) ∘L T = T ∘L ((s : ℂ) • (1 : E₁ →L[ℂ] E₁))
    rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
      ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id]
  have hQcomm : Commute Qminus Qplus := by
    rw [Commute, SemiconjBy]
    simp only [Qminus, Qplus, sub_mul, add_mul, mul_add, mul_sub]
    rw [hsmul_one_comm A]
    abel
  have hPminus_Qplus : Commute Pminus Qplus := by
    have h1 : Pminus = cfc NNReal.sqrt Qminus := CFC.sqrt_eq_cfc (a := Qminus)
    rw [h1]; exact hQcomm.cfc_nnreal NNReal.sqrt
  have hPcomm : Commute Pminus Pplus := by
    have hsymm : Commute Qplus Pminus := hPminus_Qplus.symm
    have h2 : Pplus = cfc NNReal.sqrt Qplus := CFC.sqrt_eq_cfc (a := Qplus)
    rw [h2]; exact (hsymm.cfc_nnreal NNReal.sqrt).symm
  set R : E₁ →L[ℂ] E₁ := Pminus * Pplus with hR_def
  have hRsa : IsSelfAdjoint R := by
    rw [isSelfAdjoint_iff, hR_def, star_mul, hPplus_sa.star_eq, hPminus_sa.star_eq, hPcomm.symm.eq]
  have hRsq : R ∘L R.adjoint = ((s ^ 2 : ℝ) : ℂ) • (1 : E₁ →L[ℂ] E₁) - A * A := by
    have hRadj : R.adjoint = R := by rw [← ContinuousLinearMap.star_eq_adjoint, hRsa.star_eq]
    rw [hRadj, ← ContinuousLinearMap.mul_def, hR_def]
    have hQmul : Qminus * Qplus = ((s ^ 2 : ℝ) : ℂ) • (1 : E₁ →L[ℂ] E₁) - A * A := by
      have hss : ((s : ℂ) • (1 : E₁ →L[ℂ] E₁)) * ((s : ℂ) • (1 : E₁ →L[ℂ] E₁)) =
          ((s ^ 2 : ℝ) : ℂ) • (1 : E₁ →L[ℂ] E₁) := by
        change ((s : ℂ) • (1 : E₁ →L[ℂ] E₁)) ∘L ((s : ℂ) • (1 : E₁ →L[ℂ] E₁)) =
          ((s ^ 2 : ℝ) : ℂ) • (1 : E₁ →L[ℂ] E₁)
        rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
          ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp, smul_smul,
          Complex.ofReal_pow, sq]
      change (((s : ℂ) • (1 : E₁ →L[ℂ] E₁)) - A) * (((s : ℂ) • (1 : E₁ →L[ℂ] E₁)) + A) =
        ((s ^ 2 : ℝ) : ℂ) • (1 : E₁ →L[ℂ] E₁) - A * A
      rw [sub_mul, mul_add, mul_add, hss]
      have hcomm : ((s : ℂ) • (1 : E₁ →L[ℂ] E₁)) * A = A * ((s : ℂ) • (1 : E₁ →L[ℂ] E₁)) :=
        hsmul_one_comm A
      rw [← hcomm]
      abel
    calc
      (Pminus * Pplus) * (Pminus * Pplus) = Pminus * (Pplus * Pminus) * Pplus := by
        simp [mul_assoc]
      _ = (Pminus * Pminus) * (Pplus * Pplus) := by rw [hPcomm.symm.eq]; simp [mul_assoc]
      _ = Qminus * Qplus := by rw [hPminus_sq, hPplus_sq]
      _ = ((s ^ 2 : ℝ) : ℂ) • 1 - A * A := hQmul
  have hCR : ∀ x : E₁, ‖C.adjoint x‖ ≤ 1 * ‖R.adjoint x‖ := fun x ↦ by
    rw [one_mul]
    have hRx_sq : ‖R.adjoint x‖ ^ 2 = s ^ 2 * ‖x‖ ^ 2 - ‖A x‖ ^ 2 := by
      have hAadj : A.adjoint = A := by rw [← ContinuousLinearMap.star_eq_adjoint, hAsa.star_eq]
      have h1 : RCLike.re ⟪x, (R ∘L R.adjoint) x⟫_ℂ = ‖R.adjoint x‖ ^ 2 := by
        rw [ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left,
          inner_self_eq_norm_sq]
      have h2 : RCLike.re ⟪x, (A * A) x⟫_ℂ = ‖A x‖ ^ 2 := by
        rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
          ← ContinuousLinearMap.adjoint_inner_left, hAadj, inner_self_eq_norm_sq]
      have h3 := congrArg (fun T : E₁ →L[ℂ] E₁ ↦ RCLike.re ⟪x, T x⟫_ℂ) hRsq
      rw [h1] at h3
      change ‖R.adjoint x‖ ^ 2 =
        RCLike.re ⟪x, (((s ^ 2 : ℝ) : ℂ) • (1 : E₁ →L[ℂ] E₁)) x - (A * A) x⟫_ℂ at h3
      rw [inner_sub_right, map_sub, re_inner_smul_one, h2] at h3
      exact h3
    have hle : ‖C.adjoint x‖ ^ 2 ≤ ‖R.adjoint x‖ ^ 2 := by linarith [hgram x, hRx_sq]
    nlinarith [norm_nonneg (C.adjoint x), norm_nonneg (R.adjoint x)]
  obtain ⟨K, hRK, hKnorm⟩ :=
    ((ContinuousLinearMap.douglas_range_le_tfae C R zero_le_one).out 1 3).mp hCR
  have hCK : Pminus ∘L Pplus ∘L K = C := by
    rw [← ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.mul_def, ← hR_def]; exact hRK
  have hD₀sa : IsSelfAdjoint (-(K.adjoint ∘L A ∘L K)) := by
    rw [isSelfAdjoint_iff, ContinuousLinearMap.star_eq_adjoint]
    rw [map_neg, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint, ← ContinuousLinearMap.star_eq_adjoint A, hAsa.star_eq,
      ContinuousLinearMap.comp_assoc]
  exact ⟨-(K.adjoint ∘L A ∘L K), hD₀sa,
    dilation_re_inner_bounds A Pminus Pplus C K s hAsa hPminus_sa hPplus_sa
      hPminus_sq hPplus_sq hPcomm hCK hKnorm hs0⟩

end DilationHelpers

/-! ### 3. Minimum-norm self-adjoint dilation -/

section MinNormDilation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Every operator `S` in `MemProjMulHermitian` admits a self-adjoint dilation `B` satisfying
`S = rangeProj S ∘L B` and `‖B‖ = ‖S‖`. -/
theorem MemProjMulHermitian.exists_selfAdjoint_dilation_opNorm_eq {S : H →L[ℂ] H}
    (h : MemProjMulHermitian S) :
    ∃ B : H →L[ℂ] H, IsSelfAdjoint B ∧ S = rangeProj S ∘L B ∧ ‖B‖ = ‖S‖ := by
  obtain ⟨B₁, hB₁sa, hSB₁⟩ := h.exists_eq_rangeProj_comp
  let E₁ : Submodule ℂ H := S.range.topologicalClosure
  have : CompleteSpace E₁ := S.range.isClosed_topologicalClosure.completeSpace_coe
  let e : H ≃ₗᵢ[ℂ] WithLp 2 (E₁ × E₁ᗮ) := orthDecompEquiv E₁
  have heProj : e.conjStarAlgEquiv (rangeProj S) =
      ContinuousLinearMap.blockOp (1 : E₁ →L[ℂ] E₁) 0 0 (0 : E₁ᗮ →L[ℂ] E₁ᗮ) := by
    rw [rangeProj_def]; exact conj_orthDecompEquiv_starProjection E₁
  let M₁ := e.conjStarAlgEquiv B₁
  have hM₁sa : IsSelfAdjoint M₁ := (isSelfAdjoint_conjStarAlgEquiv_iff e).mpr hB₁sa
  let A : E₁ →L[ℂ] E₁ := M₁.blockEntry11
  let C : E₁ᗮ →L[ℂ] E₁ := M₁.blockEntry12
  have hM₁_eq : M₁ = ContinuousLinearMap.blockOp A C C.adjoint M₁.blockEntry22 := by
    have hfull := (ContinuousLinearMap.blockOp_blockEntries M₁).symm
    have hM₁sa' := hM₁sa
    rw [hfull, ContinuousLinearMap.isSelfAdjoint_blockOp_iff] at hM₁sa'
    have h21 : M₁.blockEntry21 = C.adjoint := by
      have := congrArg ContinuousLinearMap.adjoint hM₁sa'.2.2
      rw [ContinuousLinearMap.adjoint_adjoint] at this
      exact this.symm
    calc
      M₁ = ContinuousLinearMap.blockOp A C M₁.blockEntry21 M₁.blockEntry22 := hfull
      _ = ContinuousLinearMap.blockOp A C C.adjoint M₁.blockEntry22 := by rw [h21]
  have hAsa : IsSelfAdjoint A := by
    have hM₁sa' := hM₁sa
    rw [hM₁_eq, ContinuousLinearMap.isSelfAdjoint_blockOp_iff] at hM₁sa'
    exact hM₁sa'.1
  have heS : e.conjStarAlgEquiv S = ContinuousLinearMap.blockOp A C 0 0 := by
    have h1 := congrArg e.conjStarAlgEquiv hSB₁
    rw [← ContinuousLinearMap.mul_def, map_mul, heProj] at h1
    change e.conjStarAlgEquiv S =
      ContinuousLinearMap.blockOp 1 0 0 0 * M₁ at h1
    rw [hM₁_eq, ContinuousLinearMap.blockOp_mul_blockOp] at h1
    simpa [ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp,
      ContinuousLinearMap.zero_comp] using h1
  set s : ℝ := ‖S‖
  have hs0 : 0 ≤ s := norm_nonneg S
  have hgram : ∀ x : E₁, ‖A x‖ ^ 2 + ‖C.adjoint x‖ ^ 2 ≤ s ^ 2 * ‖x‖ ^ 2 := fun x ↦ by
    let z : WithLp 2 (E₁ × E₁ᗮ) := WithLp.toLp 2 (x, 0)
    have hz : ‖z‖ = ‖x‖ := by
      have : ‖z‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]; simp [z]
      nlinarith [norm_nonneg z, norm_nonneg x]
    have hadj : (e.conjStarAlgEquiv S).adjoint z = WithLp.toLp 2 (A x, C.adjoint x) := by
      rw [heS, ContinuousLinearMap.adjoint_blockOp]
      have hAadj : A.adjoint = A := by rw [← ContinuousLinearMap.star_eq_adjoint, hAsa.star_eq]
      simp [z, hAadj]
    have hnorm_adj : ‖(e.conjStarAlgEquiv S).adjoint‖ = s := by
      rw [LinearIsometryEquiv.norm_map, norm_conjStarAlgEquiv]
    calc
      ‖A x‖ ^ 2 + ‖C.adjoint x‖ ^ 2 = ‖(e.conjStarAlgEquiv S).adjoint z‖ ^ 2 := by
        rw [hadj, WithLp.prod_norm_sq_eq_of_L2]; simp
      _ ≤ (‖(e.conjStarAlgEquiv S).adjoint‖ * ‖z‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (ContinuousLinearMap.le_opNorm _ z) 2
      _ = s ^ 2 * ‖x‖ ^ 2 := by rw [hnorm_adj, hz]; ring
  obtain ⟨D₀, hD₀sa, hM₀_norm⟩ := exists_dilation_blockOp A hAsa C hs0 hgram
  let M₀ : WithLp 2 (E₁ × E₁ᗮ) →L[ℂ] WithLp 2 (E₁ × E₁ᗮ) :=
    ContinuousLinearMap.blockOp A C C.adjoint D₀
  let B₀ : H →L[ℂ] H := e.conjStarAlgEquiv.symm M₀
  have hB₀sa : IsSelfAdjoint B₀ := by
    rw [← isSelfAdjoint_conjStarAlgEquiv_iff e, StarAlgEquiv.apply_symm_apply]
    exact ContinuousLinearMap.isSelfAdjoint_blockOp_iff.mpr
      ⟨hAsa, hD₀sa, (ContinuousLinearMap.adjoint_adjoint C).symm⟩
  have hSB₀ : S = rangeProj S ∘L B₀ := by
    apply e.conjStarAlgEquiv.injective
    change e.conjStarAlgEquiv S = e.conjStarAlgEquiv (rangeProj S ∘L B₀)
    rw [heS, ← ContinuousLinearMap.mul_def, map_mul, heProj,
      StarAlgEquiv.apply_symm_apply, ContinuousLinearMap.blockOp_mul_blockOp]
    simp [ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp,
      ContinuousLinearMap.zero_comp, add_zero]
  have hB₀_norm : ‖B₀‖ = ‖S‖ := by
    refine le_antisymm ?_ (opNorm_le_of_eq_rangeProj_comp hSB₀)
    calc
      ‖B₀‖ = ‖e.conjStarAlgEquiv B₀‖ := (norm_conjStarAlgEquiv e B₀).symm
      _ = ‖M₀‖ := by rw [StarAlgEquiv.apply_symm_apply]
      _ ≤ ‖S‖ := hM₀_norm
  exact ⟨B₀, hB₀sa, hSB₀, hB₀_norm⟩

/-- For `MemProjMulHermitian S`, `‖S‖` is the least element of the set of operator norms of
self-adjoint dilations `B` satisfying `S = rangeProj S ∘L B`. -/
theorem MemProjMulHermitian.isLeast_opNorm_selfAdjoint_dilation {S : H →L[ℂ] H}
    (h : MemProjMulHermitian S) :
    IsLeast (norm '' {B : H →L[ℂ] H | IsSelfAdjoint B ∧ S = rangeProj S ∘L B}) ‖S‖ := by
  obtain ⟨B₀, hB₀sa, hSB₀, hB₀norm⟩ := h.exists_selfAdjoint_dilation_opNorm_eq
  refine ⟨⟨B₀, ⟨hB₀sa, hSB₀⟩, hB₀norm⟩, ?_⟩
  rintro _ ⟨B, ⟨_, hSB⟩, rfl⟩
  exact opNorm_le_of_eq_rangeProj_comp hSB

/-- For `MemProjMulHermitian S`, `‖S‖` equals the infimum of `‖B‖` over all self-adjoint operators
`B` satisfying `S = rangeProj S ∘L B`. -/
theorem MemProjMulHermitian.opNorm_eq_sInf_selfAdjoint_dilation {S : H →L[ℂ] H}
    (h : MemProjMulHermitian S) :
    ‖S‖ = sInf (norm '' {B : H →L[ℂ] H | IsSelfAdjoint B ∧ S = rangeProj S ∘L B}) :=
  (h.isLeast_opNorm_selfAdjoint_dilation.csInf_eq).symm

end MinNormDilation

end Papers.arxiv_2403_10247
