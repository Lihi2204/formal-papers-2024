module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Bahuaud, Sharmila Gunasekaran, Hari K
   Kunduri, Eric Woolgar, "Extreme 5-dimensional black holes with SU(2)-symmetric horizons",
   arXiv:2409.00910 (v2), https://arxiv.org/abs/2409.00910. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_00910.SU2Smooth

import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Normal-Form Reduction for Left-Invariant Metrics on $\mathrm{SU}(2)$

This module proves that every symmetric positive-definite bilinear form on $T_1\mathrm{SU}(2)$
(and every smooth left-invariant Riemannian metric on `TauCeti.SU2`) is brought by
$\mathrm{Ad}_{g_0}$ conjugation and homothety $c > 0$ into the normalized diagonal metric
`su2ParamMetric` with $0 < \varepsilon \le \beta \le 1$.

## Main declarations

* `Papers.arxiv_2409_00910.exists_normalForm_innerProduct_su2`: diagonalization and homothety
  normal-form reduction of any symmetric positive-definite bilinear form on $T_1\mathrm{SU}(2)$
  by $\mathrm{Ad}_{g_0}$.
* `Papers.arxiv_2409_00910.su2_leftInvariant_inner_mulInvariant_of_mul_left`: equivalence between
  left-translation invariance and constancy on left-invariant vector fields.
* `Papers.arxiv_2409_00910.exists_normalForm_metric_su2`: every smooth left-invariant
  Riemannian metric on `TauCeti.SU2` is homothetic via $c > 0$ and $\mathrm{conj}_{g_0^{-1}}$
  to `su2ParamMetric hε hβ` with $0 < \varepsilon \le \beta \le 1$.

## Source correspondence

In `main.tex` (`arXiv:2409.00910v2`):
* Section 2.1 (`\label{eq2.1}`, line 147): `exists_normalForm_innerProduct_su2`,
  `exists_normalForm_metric_su2`.

## Formalization Notes

None.
-/

public section

open Bundle Manifold Matrix VectorField
open scoped ContDiff InnerProductSpace Manifold Matrix.Norms.Operator RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2409_00910

section SO3Diagonalization

private def bilinSymOp (B : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) →ₗ[ℝ] ℝ) :
    EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun x :=
    let eLp := WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm
      (LinearMap.toContinuousLinearMap
        { toFun := fun y ↦ B (eLp x) (eLp y)
          map_add' := fun y₁ y₂ ↦ by simp only [map_add]
          map_smul' := fun r y ↦ by simp only [map_smul, smul_eq_mul, RingHom.id_apply] })
  map_add' x₁ x₂ := by
    apply ext_inner_right ℝ; intro y
    simp only [InnerProductSpace.toDual_symm_apply, LinearMap.coe_toContinuousLinearMap',
      LinearMap.coe_mk, AddHom.coe_mk, map_add, LinearMap.add_apply, inner_add_left]
  map_smul' r x := by
    apply ext_inner_right ℝ; intro y
    simp only [InnerProductSpace.toDual_symm_apply, LinearMap.coe_toContinuousLinearMap',
      LinearMap.coe_mk, AddHom.coe_mk, map_smul, LinearMap.smul_apply,
      smul_eq_mul, RingHom.id_apply, real_inner_smul_left]

private theorem bilinSymOp_inner (B : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) →ₗ[ℝ] ℝ)
    (x y : EuclideanSpace ℝ (Fin 3)) :
    ⟪bilinSymOp B x, y⟫ =
      B (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ) x) (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ) y) := by
  simp only [bilinSymOp, LinearMap.coe_mk, AddHom.coe_mk, InnerProductSpace.toDual_symm_apply,
    LinearMap.coe_toContinuousLinearMap']

private theorem exists_so3_diagonalize_of_eigenbasis
    (T : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
    (v : Fin 3 → EuclideanSpace ℝ (Fin 3)) (μ : Fin 3 → ℝ)
    (hv_eig : ∀ j : Fin 3, T (v j) = μ j • v j)
    (hv_orth : ∀ i j : Fin 3, ⟪v i, v j⟫ = if i = j then 1 else 0)
    (hv_pos : ∀ j : Fin 3, 0 < μ j)
    (hμ01 : μ 0 ≤ μ 1) (hμ12 : μ 1 ≤ μ 2) :
    ∃ (ε β c : ℝ) (Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ),
      0 < ε ∧ ε ≤ β ∧ β ≤ 1 ∧ 0 < c ∧
      ∀ x y : Fin 3 → ℝ,
        ⟪T ((WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm
              ((Q : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x)),
            (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm
              ((Q : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ y)⟫ =
          c * (ε ^ 2 * (x 0 * y 0) + β ^ 2 * (x 1 * y 1) + x 2 * y 2) := by
  let eLp : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] (Fin 3 → ℝ) := WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ (v j) i
  have hM_orth : Mᵀ * M = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hdot : ∑ k : Fin 3, Mᵀ i k * M k j = ⟪v i, v j⟫ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
      simp only [M, Matrix.transpose_apply, Matrix.of_apply, star_trivial, Fin.sum_univ_three]
      ring
    rw [hdot, hv_orth]
  have hM_sq : M.det ^ 2 = 1 := by
    have h := congrArg Matrix.det hM_orth
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
    linarith [sq M.det]
  let s : ℝ := if M.det = 1 then 1 else -1
  have hs_sq : s ^ 2 = 1 := by
    rcases sq_eq_one_iff.mp hM_sq with h | h <;> simp [s, h]
  let D : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![s, 1, 1]
  let Q : Matrix (Fin 3) (Fin 3) ℝ := M * D
  have hQ_mem : Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
    refine Matrix.mem_specialOrthogonalGroup_iff.mpr
      ⟨(Matrix.mem_orthogonalGroup_iff' _ _).mpr ?_, ?_⟩
    · have hD_sq : D * D = 1 := by
        dsimp only [D]
        rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
        congr 1; ext i; fin_cases i
        · simpa [sq] using hs_sq
        · simp
        · simp
      calc
        Qᵀ * Q = Dᵀ * (Mᵀ * M) * D := by
          simp only [Q, Matrix.transpose_mul, Matrix.mul_assoc]
        _ = Dᵀ * 1 * D := by rw [hM_orth]
        _ = D * D := by simp only [D, Matrix.diagonal_transpose, Matrix.mul_one]
        _ = 1 := hD_sq
    · dsimp only [Q]
      rw [Matrix.det_mul, show D.det = s by simp [D, Matrix.det_diagonal, Fin.prod_univ_three]]
      rcases sq_eq_one_iff.mp hM_sq with h | h <;> simp [s, h]
  let w : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun j ↦ (if j = 0 then s else 1) • v j
  have hw_eig (j : Fin 3) : T (w j) = μ j • w j := by
    dsimp only [w]
    rw [map_smul, hv_eig, smul_smul, mul_comm, ← smul_smul]
  have hw_orth (i j : Fin 3) : ⟪w i, w j⟫ = if i = j then 1 else 0 := by
    dsimp only [w]
    rw [real_inner_smul_left, real_inner_smul_right, hv_orth]
    by_cases hij : i = j
    · subst hij
      by_cases hi0 : i = 0
      · subst hi0; simp only [↓reduceIte]; nlinarith [hs_sq]
      · simp [hi0]
    · simp [hij]
  let c : ℝ := μ 2
  let ε : ℝ := Real.sqrt (μ 0 / c)
  let β : ℝ := Real.sqrt (μ 1 / c)
  have hc_pos : 0 < c := hv_pos 2
  have hε_pos : 0 < ε := Real.sqrt_pos.mpr (div_pos (hv_pos 0) hc_pos)
  have hβ_le : β ≤ 1 := Real.sqrt_le_one.mpr ((div_le_one hc_pos).mpr hμ12)
  have hε_le_β : ε ≤ β := Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hμ01 hc_pos.le)
  have hvec (z : Fin 3 → ℝ) : eLp.symm (Q *ᵥ z) = ∑ j : Fin 3, z j • w j := by
    ext i
    have hD_vec (j : Fin 3) : (D *ᵥ z) j = (if j = 0 then s else 1) * z j := by
      dsimp only [D]; rw [Matrix.mulVec_diagonal]; fin_cases j <;> simp
    have hQ_vec : (Q *ᵥ z) i = ∑ j : Fin 3, z j * ((if j = 0 then s else 1) * (v j) i) := by
      calc
        (Q *ᵥ z) i = (M *ᵥ (D *ᵥ z)) i := by dsimp only [Q]; rw [Matrix.mulVec_mulVec]
        _ = ∑ j : Fin 3, M i j * (D *ᵥ z) j := rfl
        _ = ∑ j : Fin 3, (v j) i * ((if j = 0 then s else 1) * z j) := by
              refine Finset.sum_congr rfl fun j _ ↦ by rw [hD_vec]; rfl
        _ = ∑ j : Fin 3, z j * ((if j = 0 then s else 1) * (v j) i) := by
              refine Finset.sum_congr rfl fun j _ ↦ by ring
    change (Q *ᵥ z) i = (∑ j : Fin 3, z j • w j) i
    rw [hQ_vec, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, w]
  refine ⟨ε, β, c, ⟨Q, hQ_mem⟩, hε_pos, hε_le_β, hβ_le, hc_pos, fun x y ↦ ?_⟩
  change ⟪T (eLp.symm (Q *ᵥ x)), eLp.symm (Q *ᵥ y)⟫ = _
  rw [hvec x, hvec y]
  have hTsum : T (∑ j : Fin 3, x j • w j) = ∑ j : Fin 3, (x j * μ j) • w j := by
    simp only [map_sum, map_smul, hw_eig, smul_smul]
  rw [hTsum, sum_inner]
  have hrow (j : Fin 3) :
      ⟪(x j * μ j) • w j, ∑ k : Fin 3, y k • w k⟫ = μ j * (x j * y j) := by
    rw [real_inner_smul_left, inner_sum]
    have hitem (k : Fin 3) : ⟪w j, y k • w k⟫ = if j = k then y j else 0 := by
      rw [real_inner_smul_right, hw_orth]
      split_ifs with hjk
      · subst hjk; simp
      · simp
    simp only [hitem, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    ring
  rw [Finset.sum_congr rfl fun j _ ↦ hrow j, Fin.sum_univ_three]
  have hε_sq : ε ^ 2 = μ 0 / μ 2 := Real.sq_sqrt (div_pos (hv_pos 0) hc_pos).le
  have hβ_sq : β ^ 2 = μ 1 / μ 2 := Real.sq_sqrt (div_pos (hv_pos 1) hc_pos).le
  change _ = μ 2 * (ε ^ 2 * (x 0 * y 0) + β ^ 2 * (x 1 * y 1) + x 2 * y 2)
  rw [hε_sq, hβ_sq]
  have hμ2 : μ 2 ≠ 0 := (hv_pos 2).ne'
  field_simp [hμ2]

private theorem exists_so3_diagonalize_bilin
    (B : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) →ₗ[ℝ] ℝ)
    (hBsymm : ∀ x y, B x y = B y x)
    (hBpos : ∀ x, x ≠ 0 → 0 < B x x) :
    ∃ (ε β c : ℝ) (Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ),
      0 < ε ∧ ε ≤ β ∧ β ≤ 1 ∧ 0 < c ∧
      ∀ x y : Fin 3 → ℝ,
        B ((Q : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x) ((Q : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ y) =
          c * (ε ^ 2 * (x 0 * y 0) + β ^ 2 * (x 1 * y 1) + x 2 * y 2) := by
  let eLp : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] (Fin 3 → ℝ) := WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)
  let T := bilinSymOp B
  have hTsymm : T.IsSymmetric := fun x y ↦ by
    rw [bilinSymOp_inner, real_inner_comm, bilinSymOp_inner, hBsymm]
  have hTpos (x : EuclideanSpace ℝ (Fin 3)) (hx : x ≠ 0) : 0 < ⟪T x, x⟫ := by
    rw [bilinSymOp_inner]
    exact hBpos (eLp x) ((map_ne_zero_iff eLp eLp.injective).mpr hx)
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 :=
    finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)
  let e₀ := hTsymm.eigenvectorBasis hdim
  let ν := hTsymm.eigenvalues hdim
  have hanti : Antitone ν := hTsymm.eigenvalues_antitone hdim
  let idx : Fin 3 → Fin 3 := ![2, 1, 0]
  have hidx_inj : Function.Injective idx := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp [idx] at h ⊢
  let v : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun j ↦ e₀ (idx j)
  let μ : Fin 3 → ℝ := fun j ↦ ν (idx j)
  have hv_eig (j : Fin 3) : T (v j) = μ j • v j :=
    hTsymm.apply_eigenvectorBasis hdim (idx j)
  have hv_orth (i j : Fin 3) : ⟪v i, v j⟫ = if i = j then 1 else 0 := by
    dsimp only [v]
    rw [e₀.inner_eq_ite]
    simp only [hidx_inj.eq_iff]
  have hv_pos (j : Fin 3) : 0 < μ j := by
    have hne : v j ≠ 0 := by
      intro h0
      have h1 := hv_orth j j
      rw [h0, inner_zero_left] at h1
      simp at h1
    have hbp := hTpos (v j) hne
    rw [hv_eig, real_inner_smul_left, hv_orth j j] at hbp
    simpa using hbp
  obtain ⟨ε, β, c, Q, hε_pos, hε_le_β, hβ_le, hc_pos, hQ⟩ :=
    exists_so3_diagonalize_of_eigenbasis T v μ hv_eig hv_orth hv_pos
      (hanti (by decide : (1 : Fin 3) ≤ 2)) (hanti (by decide : (0 : Fin 3) ≤ 1))
  refine ⟨ε, β, c, Q, hε_pos, hε_le_β, hβ_le, hc_pos, fun x y ↦ ?_⟩
  rw [← eLp.apply_symm_apply ((Q : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x),
    ← eLp.apply_symm_apply ((Q : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ y), ← bilinSymOp_inner B]
  exact hQ x y

end SO3Diagonalization

section NormalFormReduction

attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpContinuousStar
  ContMDiffMul.boundarylessManifold LieGroup.minSmoothness_of_isRCLikeNormedField
  su2ChartedSpace su2LieGroup

private def pauliPullbackBilin
    (b : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2) →ₗ[ℝ]
      TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2) →ₗ[ℝ] ℝ) :
    (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ
    (fun x y ↦ b (su2PauliTangentEquiv x) (su2PauliTangentEquiv y))
    (fun x₁ x₂ y ↦ by simp only [map_add, LinearMap.add_apply])
    (fun r x y ↦ by simp only [map_smul, LinearMap.smul_apply, smul_eq_mul])
    (fun x y₁ y₂ ↦ by simp only [map_add])
    (fun r x y ↦ by simp only [map_smul, smul_eq_mul])

private theorem pauliPullbackBilin_apply
    (b : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2) →ₗ[ℝ]
      TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2) →ₗ[ℝ] ℝ)
    (z₁ z₂ : Fin 3 → ℝ) :
    pauliPullbackBilin b z₁ z₂ = b (su2PauliTangentEquiv z₁) (su2PauliTangentEquiv z₂) :=
  rfl

/-- Normal-form reduction (`\label{eq2.1}`, line 147): every symmetric positive-definite bilinear
form $b$ on $T_1\mathrm{SU}(2)$ is brought by $\mathrm{Ad}_{g_0}$ and homothety $c > 0$ into the
normalized diagonal form $c\,\mathrm{su2ParamBilin}\;\varepsilon\;\beta$ with
$0 < \varepsilon \le \beta \le 1$. -/
theorem exists_normalForm_innerProduct_su2
    (b : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2) →ₗ[ℝ]
      TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2) →ₗ[ℝ] ℝ)
    (hsymm : ∀ u v, b u v = b v u)
    (hpos : ∀ u, u ≠ 0 → 0 < b u u) :
    ∃ (ε β c : ℝ) (g₀ : TauCeti.SU2),
      0 < ε ∧ ε ≤ β ∧ β ≤ 1 ∧ 0 < c ∧
      ∀ u v : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2),
        b (TauCeti.Lie.adjointContinuousLinearMap (I := 𝓘(ℝ, su2ModelSpace)) g₀ u)
          (TauCeti.Lie.adjointContinuousLinearMap (I := 𝓘(ℝ, su2ModelSpace)) g₀ v) =
          c * su2ParamBilin ε β u v := by
  let B := pauliPullbackBilin b
  have hBsymm : ∀ x y, B x y = B y x :=
    fun x y ↦ hsymm (su2PauliTangentEquiv x) (su2PauliTangentEquiv y)
  have hBpos : ∀ x, x ≠ 0 → 0 < B x x := fun x hx ↦
    hpos (su2PauliTangentEquiv x) fun h0 ↦
      hx (su2PauliTangentEquiv.injective (h0.trans su2PauliTangentEquiv.map_zero.symm))
  rcases exists_so3_diagonalize_bilin B hBsymm hBpos with
    ⟨ε, β, c, Q, hε_pos, hε_le_β, hβ_le, hc_pos, hQ⟩
  rcases TauCeti.SU2.toSO3_surjective Q with ⟨g₀, hg₀⟩
  have hg₀_coe : (TauCeti.SU2.toSO3 g₀ : Matrix (Fin 3) (Fin 3) ℝ) = Q :=
    congrArg Subtype.val hg₀
  refine ⟨ε, β, c, g₀, hε_pos, hε_le_β, hβ_le, hc_pos, fun u₁ u₂ ↦ ?_⟩
  let x := su2PauliTangentEquiv.symm u₁
  let y := su2PauliTangentEquiv.symm u₂
  have h1 : TauCeti.Lie.adjointContinuousLinearMap (I := 𝓘(ℝ, su2ModelSpace)) g₀ u₁ =
      su2PauliTangentEquiv ((Q : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x) := by
    have hu₁ : u₁ = su2PauliTangentEquiv x := (su2PauliTangentEquiv.apply_symm_apply u₁).symm
    calc
      TauCeti.Lie.adjointContinuousLinearMap (I := 𝓘(ℝ, su2ModelSpace)) g₀ u₁
        = TauCeti.Lie.adjointContinuousLinearMap (I := 𝓘(ℝ, su2ModelSpace)) g₀
            (su2PauliTangentEquiv x) := congrArg _ hu₁
      _ = su2PauliTangentEquiv ((TauCeti.SU2.toSO3 g₀ : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x) :=
            su2PauliTangentEquiv_adjoint g₀ x
      _ = su2PauliTangentEquiv ((Q : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x) :=
            congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ su2PauliTangentEquiv (M *ᵥ x)) hg₀_coe
  have h2 : TauCeti.Lie.adjointContinuousLinearMap (I := 𝓘(ℝ, su2ModelSpace)) g₀ u₂ =
      su2PauliTangentEquiv ((Q : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ y) := by
    have hu₂ : u₂ = su2PauliTangentEquiv y := (su2PauliTangentEquiv.apply_symm_apply u₂).symm
    calc
      TauCeti.Lie.adjointContinuousLinearMap (I := 𝓘(ℝ, su2ModelSpace)) g₀ u₂
        = TauCeti.Lie.adjointContinuousLinearMap (I := 𝓘(ℝ, su2ModelSpace)) g₀
            (su2PauliTangentEquiv y) := congrArg _ hu₂
      _ = su2PauliTangentEquiv ((TauCeti.SU2.toSO3 g₀ : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ y) :=
            su2PauliTangentEquiv_adjoint g₀ y
      _ = su2PauliTangentEquiv ((Q : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ y) :=
            congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ su2PauliTangentEquiv (M *ᵥ y)) hg₀_coe
  rw [h1, h2]
  exact (hQ x y).trans (congrArg (c * ·) (su2ParamBilin_apply ε β u₁ u₂).symm)

/-- Left-invariance of a Riemannian metric on `TauCeti.SU2` characterized by constancy on
left-invariant vector fields. -/
theorem su2_leftInvariant_inner_mulInvariant_of_mul_left
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, su2ModelSpace) ∞ su2ModelSpace
      (fun x : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) x))
    (hleft : ∀ (L x : TauCeti.SU2) (v w : TangentSpace 𝓘(ℝ, su2ModelSpace) x),
      g.inner (L * x) (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) (L * ·) x v)
        (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) (L * ·) x w) = g.inner x v w) :
    ∀ (x : TauCeti.SU2) (a c : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2)),
      g.inner x (mulInvariantVectorField a x) (mulInvariantVectorField c x) = g.inner 1 a c := by
  intro x a c
  have h1 := hleft x 1 a c
  have hcongr :
      ∀ (y : TauCeti.SU2) (hy : x * 1 = y)
        (u : TangentSpace 𝓘(ℝ, su2ModelSpace) y) (v : TangentSpace 𝓘(ℝ, su2ModelSpace) y),
        HEq (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) (x * ·) 1 a) u →
        HEq (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) (x * ·) 1 c) v →
        g.inner (x * 1) (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) (x * ·) 1 a)
          (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) (x * ·) 1 c) =
        g.inner y u v := by
    rintro y rfl u v hu hv
    rw [eq_of_heq hu, eq_of_heq hv]
  rw [hcongr x (mul_one x) (mulInvariantVectorField a x) (mulInvariantVectorField c x)
    (heq_of_eq (GroupLieAlgebra.mulInvariantVectorField_apply a x).symm)
    (heq_of_eq (GroupLieAlgebra.mulInvariantVectorField_apply c x).symm)] at h1
  exact h1

private def su2MetricBilinAtOne
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, su2ModelSpace) ∞ su2ModelSpace
      (fun x : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) x)) :
    TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2) →ₗ[ℝ]
      TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun u v ↦ g.inner 1 u v)
    (fun u₁ u₂ v ↦ by simp only [map_add, add_apply])
    (fun r u v ↦ by simp only [map_smul, smul_apply, smul_eq_mul])
    (fun u v₁ v₂ ↦ by simp only [map_add])
    (fun r u v ↦ by simp only [map_smul, smul_eq_mul])

private theorem su2MetricBilinAtOne_apply
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, su2ModelSpace) ∞ su2ModelSpace
      (fun x : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) x))
    (u v : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2)) :
    su2MetricBilinAtOne g u v = g.inner 1 u v :=
  rfl

/-- Conjugation diffeomorphism `TauCeti.Lie.conjDiffeomorph (n := ∞) g` pushes forward a
left-invariant vector field via `TauCeti.Lie.adjointContinuousLinearMap g`. -/
theorem su2_mfderiv_conjDiffeomorph_mulInvariant (g x : TauCeti.SU2)
    (z : GroupLieAlgebra 𝓘(ℝ, su2ModelSpace) TauCeti.SU2) :
    let Φ := TauCeti.Lie.conjDiffeomorph (I := 𝓘(ℝ, su2ModelSpace)) (n := ∞) g
    mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) Φ x (mulInvariantVectorField z x) =
      mulInvariantVectorField
        (TauCeti.Lie.adjointContinuousLinearMap (I := 𝓘(ℝ, su2ModelSpace)) g z) (Φ x) := by
  intro Φ
  let Φ₁ := TauCeti.Lie.conjDiffeomorph (I := 𝓘(ℝ, su2ModelSpace)) (n := 1) g
  have hΦ_eq : (Φ : TauCeti.SU2 → TauCeti.SU2) = Φ₁ := funext fun y ↦
    (TauCeti.Lie.conjDiffeomorph_apply (I := 𝓘(ℝ, su2ModelSpace)) (n := ∞) g y).trans
      (TauCeti.Lie.conjDiffeomorph_apply (I := 𝓘(ℝ, su2ModelSpace)) (n := 1) g y).symm
  have hmfeq :
      mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) (Φ : TauCeti.SU2 → TauCeti.SU2) x =
        mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) (Φ₁ : TauCeti.SU2 → TauCeti.SU2) x :=
    mfderiv_congr hΦ_eq
  have hmfeq_app := DFunLike.congr_fun hmfeq (mulInvariantVectorField z x)
  have hconj := TauCeti.Lie.mfderiv_conjugation_mulInvariantVectorField
    (I := 𝓘(ℝ, su2ModelSpace)) g x z
  have hpt : Φ₁ x = Φ x :=
    (TauCeti.Lie.conjDiffeomorph_apply (I := 𝓘(ℝ, su2ModelSpace)) (n := 1) g x).trans
      (TauCeti.Lie.conjDiffeomorph_apply (I := 𝓘(ℝ, su2ModelSpace)) (n := ∞) g x).symm
  have hmv :
      (mulInvariantVectorField
        (TauCeti.Lie.adjointContinuousLinearMap (I := 𝓘(ℝ, su2ModelSpace)) g z) (Φ₁ x) :
          su2ModelSpace) =
      (mulInvariantVectorField
        (TauCeti.Lie.adjointContinuousLinearMap (I := 𝓘(ℝ, su2ModelSpace)) g z) (Φ x) :
          su2ModelSpace) :=
    congrArg (fun y ↦ (mulInvariantVectorField
      (TauCeti.Lie.adjointContinuousLinearMap (I := 𝓘(ℝ, su2ModelSpace)) g z) y :
        su2ModelSpace)) hpt
  exact hmfeq_app.trans (hconj.trans hmv)

/-- Normal-form reduction for arbitrary smooth left-invariant Riemannian metrics on `TauCeti.SU2`
(`\label{eq2.1}`, line 147): every left-invariant metric $g$ is pulled back from
$c\,\mathrm{su2ParamMetric}\;\varepsilon\;\beta$ ($0 < \varepsilon \le \beta \le 1$, $c > 0$) by
conjugation $\Phi = \mathrm{conj}_{g_0^{-1}}$. -/
theorem exists_normalForm_metric_su2
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, su2ModelSpace) ∞ su2ModelSpace
      (fun x : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) x))
    (hleft : ∀ (L x : TauCeti.SU2) (v w : TangentSpace 𝓘(ℝ, su2ModelSpace) x),
      g.inner (L * x) (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) (L * ·) x v)
        (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) (L * ·) x w) = g.inner x v w) :
    ∃ (ε β c : ℝ) (g₀ : TauCeti.SU2) (hε : 0 < ε) (hβ : 0 < β),
      ε ≤ β ∧ β ≤ 1 ∧ 0 < c ∧
      let Φ := TauCeti.Lie.conjDiffeomorph (I := 𝓘(ℝ, su2ModelSpace)) (n := ∞) g₀⁻¹
      ∀ (x : TauCeti.SU2) (u v : TangentSpace 𝓘(ℝ, su2ModelSpace) x),
        g.inner x u v =
          c * (su2ParamMetric hε.ne' hβ.ne').inner (Φ x)
            (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) Φ x u)
            (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) Φ x v) := by
  have hb₀_symm : ∀ u v, su2MetricBilinAtOne g u v = su2MetricBilinAtOne g v u :=
    fun u v ↦ g.symm 1 u v
  have hb₀_pos : ∀ u, u ≠ 0 → 0 < su2MetricBilinAtOne g u u := fun u hu ↦ g.pos 1 u hu
  refine Exists.elim
    (exists_normalForm_innerProduct_su2 (su2MetricBilinAtOne g) hb₀_symm hb₀_pos)
    fun ε h1 ↦ Exists.elim h1 fun β h2 ↦ Exists.elim h2 fun c h3 ↦ Exists.elim h3 fun g₀ h4 ↦ ?_
  have hε : 0 < ε := h4.1
  have hεβ : ε ≤ β := h4.2.1
  have hβ1 : β ≤ 1 := h4.2.2.1
  have hc : 0 < c := h4.2.2.2.1
  have hb := h4.2.2.2.2
  have hβ : 0 < β := lt_of_lt_of_le hε hεβ
  refine ⟨ε, β, c, g₀, hε, hβ, hεβ, hβ1, hc, fun x u v ↦ ?_⟩
  let Φ := TauCeti.Lie.conjDiffeomorph (I := 𝓘(ℝ, su2ModelSpace)) (n := ∞) g₀⁻¹
  let a : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2) :=
    mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) (x⁻¹ * ·) x u
  let d : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2) :=
    mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) (x⁻¹ * ·) x v
  have ha : mulInvariantVectorField a x = u := TauCeti.mulInvariantVectorField_mfderiv_inv_mul u
  have hd : mulInvariantVectorField d x = v := TauCeti.mulInvariantVectorField_mfderiv_inv_mul v
  let ad : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2) →L[ℝ]
      TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2) :=
    TauCeti.Lie.adjointContinuousLinearMap (I := 𝓘(ℝ, su2ModelSpace)) g₀⁻¹
  have hid (z : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2)) :
      TauCeti.Lie.adjointContinuousLinearMap (I := 𝓘(ℝ, su2ModelSpace)) g₀ (ad z) = z := by
    dsimp only [ad]
    rw [← ContinuousLinearMap.comp_apply, ← TauCeti.Lie.adjointContinuousLinearMap_mul,
      mul_inv_cancel, TauCeti.Lie.adjointContinuousLinearMap_one, ContinuousLinearMap.id_apply]
  have h1 : g.inner x u v = g.inner 1 a d := by
    have heq := su2_leftInvariant_inner_mulInvariant_of_mul_left g hleft x a d
    exact ((congrArg₂ (fun y z ↦ g.inner x y z) ha hd).symm).trans heq
  have h2 : g.inner 1 a d = c * su2ParamBilin ε β (ad a) (ad d) := by
    have hres := hb (ad a) (ad d)
    have hlhs : su2MetricBilinAtOne g
        (TauCeti.Lie.adjointContinuousLinearMap (I := 𝓘(ℝ, su2ModelSpace)) g₀ (ad a))
        (TauCeti.Lie.adjointContinuousLinearMap (I := 𝓘(ℝ, su2ModelSpace)) g₀ (ad d)) =
        g.inner 1 a d :=
      congrArg₂ (fun y z ↦ g.inner 1 y z) (hid a) (hid d)
    exact hlhs.symm.trans hres
  have h3 : su2ParamBilin ε β (ad a) (ad d) =
      (su2ParamMetric hε.ne' hβ.ne').inner (Φ x)
        (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) Φ x u)
        (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) Φ x v) := by
    have hm1 : mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) Φ x (mulInvariantVectorField a x) =
        mulInvariantVectorField (ad a) (Φ x) :=
      su2_mfderiv_conjDiffeomorph_mulInvariant g₀⁻¹ x a
    have hm2 : mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) Φ x (mulInvariantVectorField d x) =
        mulInvariantVectorField (ad d) (Φ x) :=
      su2_mfderiv_conjDiffeomorph_mulInvariant g₀⁻¹ x d
    have hu_mf : mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) Φ x u =
        mulInvariantVectorField (ad a) (Φ x) :=
      (congrArg (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) Φ x) ha.symm).trans hm1
    have hv_mf : mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) Φ x v =
        mulInvariantVectorField (ad d) (Φ x) :=
      (congrArg (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) Φ x) hd.symm).trans hm2
    have hpar := su2ParamMetric_inner_mulInvariant hε.ne' hβ.ne' (Φ x) (ad a) (ad d)
    have hinner := congrArg₂
      (fun y z ↦ (su2ParamMetric hε.ne' hβ.ne').inner (Φ x) y z)
      hu_mf.symm hv_mf.symm
    exact hpar.symm.trans hinner
  exact h1.trans (h2.trans (congrArg (c * ·) h3))

end NormalFormReduction

end Papers.arxiv_2409_00910
