module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gelu Popescu, "Noncommutative domains,
   universal operator models, and operator algebras, II", arXiv:2404.09073,
   https://arxiv.org/abs/2404.09073. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.TFAE
public import PaperLib.Analysis.OperatorSpace.CompletelyBounded
public import Papers.arxiv_2404_09073.ModelCStar
public import Papers.arxiv_2404_09073.RegularPhi
public import Papers.arxiv_2404_09073.UniversalModel
public import TauCeti.Analysis.InnerProductSpace.PartialIsometry

import PaperLib.Analysis.OperatorSpace.CompletelyPositive
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import TauCeti.Analysis.InnerProductSpace.Gram.Factor
import TauCeti.Analysis.InnerProductSpace.WeakOperatorTopology
import TauCeti.Analysis.InnerProductSpace.WeakOperatorTopology.Compact

/-!
# Domain Inclusions and Beurling-Type Invariant Subspace Characterizations

Formalization of Section 2 (Theorems 2.2, 2.3, 2.4, and Corollary 2.5) of Gelu Popescu,
*Noncommutative domains, universal operator models, and operator algebras, II* (`arXiv:2404.09073`),
verified under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2404_09073

open Filter Topology
open scoped InnerProductSpace InnerProduct ComplexConjugate ComplexOrder ENNReal NNReal

universe u v

private theorem re_inner_self_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (x : H) : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := by
  rw [inner_self_eq_norm_sq_to_K]; norm_cast

private theorem re_inner_nonneg_of_nonneg {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →L[ℂ] H} (hA : 0 ≤ A) (x : H) :
    0 ≤ (⟪x, A x⟫_ℂ).re := by
  rw [← norm_sqrt_apply_sq hA x]; exact sq_nonneg _

/-! ### Section 2: Theorem 2.2 — Domain Inclusions -/

section DomainInclusion

variable {n : ℕ}

/-- Pure domain inclusion $\mathcal{D}_{f^{-1}}^{\mathrm{pure}} \subset
\mathcal{D}_{g^{-1}}^{\mathrm{pure}}$ across all complex Hilbert spaces in universe `u`. -/
def PureDomainSubset (bf bg : FreeMonoid (Fin n) → ℝ) : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : Fin n → (H →L[ℂ] H)), IsPureTuple bf T → IsPureTuple bg T

theorem pureDomainSubset_iff (bf bg : FreeMonoid (Fin n) → ℝ) :
    PureDomainSubset.{u} bf bg ↔
      ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (T : Fin n → (H →L[ℂ] H)), IsPureTuple bf T → IsPureTuple bg T := by rfl

/-- Word operators of the weighted left creation tuple lie in $\mathcal{A}(g)$. -/
theorem wordOp_mem_domainAlg (b : FreeMonoid (Fin n) → ℝ)
    (hb : HasPositiveBoundedWeights b) (α : FreeMonoid (Fin n)) :
    wordOp (weightedLeftCreation b hb) α ∈ domainAlg b hb := by
  induction α using FreeMonoid.mulRecOn with
  | one => rw [wordOp_one]; exact one_mem (domainAlg b hb)
  | of_mul i α ih =>
    rw [wordOp_mul, wordOp_of]; exact mul_mem (weightedLeftCreation_mem_domainAlg b hb i) ih


private theorem mapL_isometry_left {E₁ E₂ G : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    (V : E₁ →ₗᵢ[ℂ] E₂) :
    Isometry (HilbertTensor.mapL V.toContinuousLinearMap (.id ℂ G)) := by
  let L := HilbertTensor.mapL V.toContinuousLinearMap (.id ℂ G)
  have hspan : ∀ u ∈ Submodule.span ℂ {z | ∃ (x : E₁) (g : G), HilbertTensor.tmul ℂ x g = z},
      ∀ v ∈ Submodule.span ℂ {z | ∃ (x : E₁) (g : G), HilbertTensor.tmul ℂ x g = z},
      ⟪L u, L v⟫_ℂ = ⟪u, v⟫_ℂ := fun u hu v hv ↦ by
    refine Submodule.span_induction (fun _ ⟨x, g, hx⟩ ↦ ?_) (by simp)
      (fun a b _ _ ha hb ↦ by simp only [map_add, inner_add_left, ha, hb])
      (fun c a _ ha ↦ by simp only [map_smul, inner_smul_left, ha]) hu
    subst hx
    exact Submodule.span_induction
      (fun _ ⟨y, h, hy⟩ ↦ by subst hy; simp [L, HilbertTensor.inner_tmul, V.inner_map_map])
      (by simp) (fun a b _ _ ha hb ↦ by simp only [map_add, inner_add_right, ha, hb])
      (fun c a _ ha ↦ by simp only [map_smul, inner_smul_right, ha]) hv
  have hnorm_span : ∀ u ∈ Submodule.span ℂ {z | ∃ (x : E₁) (g : G), HilbertTensor.tmul ℂ x g = z},
      ‖L u‖ = ‖u‖ := fun u hu ↦ by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← re_inner_self_sq, ← re_inner_self_sq,
      hspan u hu u hu]
  refine AddMonoidHomClass.isometry_of_norm L fun u ↦ ?_
  have hcl : closure (Submodule.span ℂ {z | ∃ (x : E₁) (g : G), HilbertTensor.tmul ℂ x g = z} :
      Set (HilbertTensor ℂ E₁ G)) ⊆ {y | ‖L y‖ = ‖y‖} :=
    (isClosed_eq L.continuous.norm continuous_norm).closure_subset_iff.mpr hnorm_span
  rw [HilbertTensor.dense_span_tmul.closure_eq] at hcl; exact hcl (Set.mem_univ u)

/-- Tensor-product intertwining isometry helper (Eq. `(V)` of Popescu): if
$\mathcal{D}_{f^{-1}}^{\mathrm{pure}} \subset \mathcal{D}_{g^{-1}}^{\mathrm{pure}}$ and $E$ is
any Hilbert space, there exist $F$ and an isometry
$V : F^2(H_n) \widehat{\otimes} E \to F^2(H_n) \widehat{\otimes} F$ intertwining
$(W_i^{(f)*}\otimes I_E)$ with $(W_i^{(g)*}\otimes I_F)$. -/
theorem exists_tensor_intertwining_isometry {bf bg : FreeMonoid (Fin n) → ℝ}
    (hf : IsAdmissible bf) (hbf : HasPositiveBoundedWeights bf)
    (hbg : HasPositiveBoundedWeights bg) (hsub : PureDomainSubset.{0} bf bg)
    (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    ∃ (F : Type u) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℂ F) (_ : CompleteSpace F)
      (V : HilbertTensor ℂ (FullFockSpace n) E →ₗᵢ[ℂ] HilbertTensor ℂ (FullFockSpace n) F),
      ∀ i : Fin n,
        V.toContinuousLinearMap ∘L
            HilbertTensor.mapL (weightedLeftCreation bf hbf i).adjoint (.id ℂ E) =
          HilbertTensor.mapL (weightedLeftCreation bg hbg i).adjoint (.id ℂ F) ∘L
            V.toContinuousLinearMap := by
  have hpure := hsub (FullFockSpace n) (weightedLeftCreation bf hbf)
    (isPureTuple_weightedLeftCreation bf hbf hf)
  let G : Type := defectSpace bg (weightedLeftCreation bf hbf)
  have : CompleteSpace G :=
    (isClosed_defectSpace bg (weightedLeftCreation bf hbf)).completeSpace_coe
  let V₀ : FullFockSpace n →ₗᵢ[ℂ] HilbertTensor ℂ (FullFockSpace n) G :=
    berezinLinearIsometry bg hbg (weightedLeftCreation bf hbf) hpure
  have hV₀ : ∀ i : Fin n, V₀.toContinuousLinearMap ∘L (weightedLeftCreation bf hbf i)† =
      HilbertTensor.mapL (weightedLeftCreation bg hbg i).adjoint (.id ℂ G) ∘L
        V₀.toContinuousLinearMap :=
    berezinLinearIsometry_intertwines bg hbg (weightedLeftCreation bf hbf) hpure
  let L₁ := HilbertTensor.mapL V₀.toContinuousLinearMap (.id ℂ E)
  let V₁ : HilbertTensor ℂ (FullFockSpace n) E →ₗᵢ[ℂ]
      HilbertTensor ℂ (HilbertTensor ℂ (FullFockSpace n) G) E :=
    { toLinearMap := L₁.toLinearMap
      norm_map' := (mapL_isometry_left (G := E) V₀).norm_map_of_map_zero (map_zero _) }
  let A := HilbertTensor.assocIsometry ℂ (FullFockSpace n) G E
  let V := A.toLinearIsometry.comp V₁
  refine ⟨HilbertTensor ℂ G E, inferInstance, inferInstance, inferInstance, V, fun i ↦
    HilbertTensor.hom_ext fun x e ↦ ?_⟩
  have hstep1 : L₁ (HilbertTensor.mapL (weightedLeftCreation bf hbf i).adjoint (.id ℂ E)
        (HilbertTensor.tmul ℂ x e)) =
      HilbertTensor.tmul ℂ (HilbertTensor.mapL (weightedLeftCreation bg hbg i).adjoint (.id ℂ G)
        (V₀.toContinuousLinearMap x)) e := by
    simp only [L₁, HilbertTensor.mapL_tmul, ContinuousLinearMap.id_apply]
    exact congrArg (HilbertTensor.tmul ℂ · e) (ContinuousLinearMap.ext_iff.mp (hV₀ i) x)
  have hstep2 : L₁ (HilbertTensor.tmul ℂ x e) =
      HilbertTensor.tmul ℂ (V₀.toContinuousLinearMap x) e := by simp [L₁]
  have hV_apply : ∀ z, V.toContinuousLinearMap z = A (L₁ z) := fun _ ↦ rfl
  have hnat := ContinuousLinearMap.ext_iff.mp (HilbertTensor.assocIsometry_comp_mapL (𝕜 := ℂ)
    (weightedLeftCreation bg hbg i).adjoint (.id ℂ G) (.id ℂ E))
    (HilbertTensor.tmul ℂ (V₀.toContinuousLinearMap x) e)
  simp only [ContinuousLinearMap.comp_apply, HilbertTensor.mapL_tmul, ContinuousLinearMap.id_apply,
    HilbertTensor.mapL_id_id] at hnat
  simp only [ContinuousLinearMap.comp_apply, hV_apply, hstep1, hstep2]
  exact hnat

/-- **Theorem 2.2 (Part 1)** (`\label{inclusion}`, `main.tex:532-545`):
for admissible free holomorphic functions $f, g$, pure domain inclusion
$\mathcal{D}_{f^{-1}}^{\mathrm{pure}} \subset \mathcal{D}_{g^{-1}}^{\mathrm{pure}}$, purity of
$\mathbf{W}^{(f)}$ in $\mathcal{D}_{g^{-1}}(F^2(H_n))$, and existence of an intertwining isometry
$V : F^2(H_n) \to F^2(H_n) \widehat{\otimes} \mathcal{G}$ are equivalent (at any universe `u`). -/
theorem theorem_domain_inclusion_tfae {bf bg : FreeMonoid (Fin n) → ℝ}
    (hf : IsAdmissible bf) (hg : IsAdmissible bg)
    (hbf : HasPositiveBoundedWeights bf) (hbg : HasPositiveBoundedWeights bg) :
    List.TFAE
      [PureDomainSubset.{u} bf bg,
       IsPureTuple bg (weightedLeftCreation bf hbf),
       ∃ (G : Type) (_ : NormedAddCommGroup G) (_ : InnerProductSpace ℂ G) (_ : CompleteSpace G)
         (V : FullFockSpace n →ₗᵢ[ℂ] HilbertTensor ℂ (FullFockSpace n) G),
         ∀ i : Fin n,
           V.toContinuousLinearMap ∘L (weightedLeftCreation bf hbf i)† =
             HilbertTensor.mapL (weightedLeftCreation bg hbg i).adjoint (.id ℂ G) ∘L
               V.toContinuousLinearMap] := by
  tfae_have 1 → 2 := fun hsub ↦ by
    let E : Type u := lp (fun _ : PUnit.{u + 1} ↦ ℂ) 2
    let e₀ : E := lp.single 2 PUnit.unit (1 : ℂ)
    have he₀ : ‖e₀‖ = 1 := by rw [lp.norm_single (by norm_num), norm_one]
    let J : FullFockSpace n →ₗᵢ[ℂ] HilbertTensor ℂ (FullFockSpace n) E :=
      { toLinearMap := (HilbertTensor.tmulLeft ℂ e₀).toLinearMap
        norm_map' := fun x ↦ by
          change ‖HilbertTensor.tmulLeft ℂ e₀ x‖ = ‖x‖
          rw [HilbertTensor.tmulLeft_apply, HilbertTensor.norm_tmul, he₀, mul_one] }
    have hTpure : IsPureTuple bg (tensorModel bf hbf E) :=
      hsub (HilbertTensor ℂ (FullFockSpace n) E) (tensorModel bf hbf E)
        (isPureTuple_tensorModel bf hbf E hf)
    refine isPureTuple_of_isometry_intertwine_any hTpure J fun i ↦ ?_
    ext x
    simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap]
    change HilbertTensor.tmulLeft ℂ e₀ ((weightedLeftCreation bf hbf i).adjoint x) =
      (HilbertTensor.mapL (weightedLeftCreation bf hbf i) (.id ℂ E)).adjoint
        (HilbertTensor.tmulLeft ℂ e₀ x)
    rw [HilbertTensor.tmulLeft_apply, HilbertTensor.tmulLeft_apply,
      HilbertTensor.adjoint_mapL_id_right, HilbertTensor.mapL_tmul, ContinuousLinearMap.id_apply]
  tfae_have 2 → 3 := fun hpure ↦
    ⟨defectSpace bg (weightedLeftCreation bf hbf), inferInstance, inferInstance,
      (isClosed_defectSpace bg (weightedLeftCreation bf hbf)).completeSpace_coe,
      berezinLinearIsometry bg hbg (weightedLeftCreation bf hbf) hpure,
      berezinLinearIsometry_intertwines bg hbg (weightedLeftCreation bf hbf) hpure⟩
  tfae_have 3 → 1 := by
    rintro ⟨G, _, _, _, V, hV⟩ H _ _ _ T hT
    let D := defectSpace bf T
    have : CompleteSpace D := (isClosed_defectSpace bf T).completeSpace_coe
    let KT := berezinLinearIsometry bf hbf T hT
    have hKT := berezinLinearIsometry_intertwines bf hbf T hT
    let L₁ := HilbertTensor.mapL V.toContinuousLinearMap (.id ℂ D)
    let V₁ : HilbertTensor ℂ (FullFockSpace n) D →ₗᵢ[ℂ]
        HilbertTensor ℂ (HilbertTensor ℂ (FullFockSpace n) G) D :=
      { toLinearMap := L₁.toLinearMap
        norm_map' := (mapL_isometry_left (G := D) V).norm_map_of_map_zero (map_zero _) }
    let W := ((HilbertTensor.assocIsometry ℂ (FullFockSpace n) G D).toLinearIsometry.comp V₁).comp
      KT
    refine isPureTuple_of_isometry_intertwine bg hbg T W (fun i ↦ ?_) hg
    have hstep1 : L₁ ∘L HilbertTensor.mapL (weightedLeftCreation bf hbf i).adjoint (.id ℂ D) =
        HilbertTensor.mapL (HilbertTensor.mapL (weightedLeftCreation bg hbg i).adjoint (.id ℂ G))
          (.id ℂ D) ∘L L₁ := HilbertTensor.hom_ext fun x d ↦ by
      simp only [L₁, ContinuousLinearMap.comp_apply, HilbertTensor.mapL_tmul,
        ContinuousLinearMap.id_apply]; congr 1; exact ContinuousLinearMap.ext_iff.mp (hV i) x
    have hstep2 := HilbertTensor.assocIsometry_comp_mapL (𝕜 := ℂ)
      (weightedLeftCreation bg hbg i).adjoint (.id ℂ G) (.id ℂ D)
    rw [HilbertTensor.mapL_id_id] at hstep2
    ext h
    have h1 : KT ((T i).adjoint h) =
        HilbertTensor.mapL (weightedLeftCreation bf hbf i).adjoint (.id ℂ D) (KT h) :=
      ContinuousLinearMap.ext_iff.mp (hKT i) h
    have h2 := ContinuousLinearMap.ext_iff.mp hstep1 (KT h)
    have h3 := ContinuousLinearMap.ext_iff.mp hstep2 (L₁ (KT h))
    change HilbertTensor.assocIsometry ℂ (FullFockSpace n) G D (L₁ (KT ((T i).adjoint h))) =
      HilbertTensor.mapL (weightedLeftCreation bg hbg i).adjoint (.id ℂ (HilbertTensor ℂ G D))
        (HilbertTensor.assocIsometry ℂ (FullFockSpace n) G D (L₁ (KT h)))
    rw [h1]; exact (congrArg (HilbertTensor.assocIsometry ℂ (FullFockSpace n) G D) h2).trans h3
  tfae_finish

private noncomputable def compressionCLM {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (V : H₁ →ₗᵢ[ℂ] H₂) : (H₂ →L[ℂ] H₂) →L[ℂ] (H₁ →L[ℂ] H₁) :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ V.toContinuousLinearMap† ∘L A ∘L V.toContinuousLinearMap
      map_add' := fun _ _ ↦ by rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]
      map_smul' := fun _ _ ↦ by
        rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul]; rfl }
    1 (fun A ↦ by
      have hV : ‖V.toContinuousLinearMap‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ ↦ by simp
      have hVadj : ‖V.toContinuousLinearMap†‖ ≤ 1 := by
        rw [ContinuousLinearMap.adjoint.norm_map]; exact hV
      calc ‖V.toContinuousLinearMap† ∘L A ∘L V.toContinuousLinearMap‖
          ≤ ‖V.toContinuousLinearMap†‖ * (‖A‖ * ‖V.toContinuousLinearMap‖) :=
            (ContinuousLinearMap.opNorm_comp_le _ _).trans
              (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
        _ ≤ 1 * (‖A‖ * 1) := by gcongr
        _ = 1 * ‖A‖ := by ring)

private theorem isCompleteContraction_compressionCLM {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (V : H₁ →ₗᵢ[ℂ] H₂) : (compressionCLM V).IsCompleteContraction ℂ := by
  rw [ContinuousLinearMap.isCompleteContraction_iff_forall_matrixNorm_le]; intro m k X
  rw [ContinuousLinearMap.matrixNorm_apply, ContinuousLinearMap.matrixNorm_apply]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (ContinuousLinearMap.blockCLM X))
    fun ξ ↦ ?_
  let Vξ : PiLp 2 (fun _ : Fin k ↦ H₂) := WithLp.toLp 2 (fun j ↦ V (ξ j))
  have hVξ : ‖Vξ‖ = ‖ξ‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    simp [PiLp.norm_sq_eq_of_L2, Vξ]
  have hVadj : ‖V.toContinuousLinearMap†‖ ≤ 1 := by
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ ↦ by simp
  have hcomp : ‖ContinuousLinearMap.blockCLM (X.map (compressionCLM V)) ξ‖ ≤
      ‖ContinuousLinearMap.blockCLM X Vξ‖ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi : (ContinuousLinearMap.blockCLM (X.map (compressionCLM V)) ξ).ofLp i =
        V.toContinuousLinearMap.adjoint ((ContinuousLinearMap.blockCLM X Vξ).ofLp i) := by
      simp [ContinuousLinearMap.blockCLM_apply, compressionCLM, Vξ, map_sum]
    rw [hi]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr <|
      (V.toContinuousLinearMap.adjoint.le_opNorm _).trans
        (mul_le_of_le_one_left (norm_nonneg _) hVadj)
  exact hcomp.trans (((ContinuousLinearMap.blockCLM X).le_opNorm Vξ).trans_eq (by rw [hVξ]))

private theorem isCompleteContraction_restrictSubmodule {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [OperatorSpace ℂ E] {S T : Submodule ℂ E}
    {Φ : E →L[ℂ] E} (hΦ : Φ.IsCompleteContraction ℂ) (hmem : ∀ x ∈ S, Φ x ∈ T) :
    ContinuousLinearMap.IsCompleteContraction (E := S) (F := T) ℂ
      ((Φ.comp S.subtypeL).codRestrict T fun x ↦ hmem x.1 x.2) := by
  rw [ContinuousLinearMap.isCompleteContraction_iff_forall_matrixNorm_le]; intro m k X
  rw [Submodule.matrixNorm_apply, Submodule.matrixNorm_apply]
  have hmap : (X.map ((Φ.comp S.subtypeL).codRestrict T fun x ↦ hmem x.1 x.2)).map T.subtype =
      (X.map S.subtype).map Φ := by ext i j; rfl
  rw [hmap]
  exact (ContinuousLinearMap.isCompleteContraction_iff_forall_matrixNorm_le _).mp hΦ m k _

private theorem domain_inclusion_regular_mp {bf bg : FreeMonoid (Fin n) → ℝ}
    (hbf : HasPositiveBoundedWeights bf) (hbg : HasPositiveBoundedWeights bg)
    (hpure : IsPureTuple bg (weightedLeftCreation bf hbf)) :
    (∃ (Ψ : (domainAlg bg hbg).toSubmodule →L[ℂ] (domainAlg bf hbf).toSubmodule),
      ContinuousLinearMap.IsCompleteContraction (E := (domainAlg bg hbg).toSubmodule)
        (F := (domainAlg bf hbf).toSubmodule) ℂ Ψ ∧
      (∀ α : FreeMonoid (Fin n),
        (Ψ ⟨wordOp (weightedLeftCreation bg hbg) α, wordOp_mem_domainAlg bg hbg α⟩ :
          FullFockSpace n →L[ℂ] FullFockSpace n) =
          wordOp (weightedLeftCreation bf hbf) α)) ∧
    ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (π : modelCStarAlg bg hbg →⋆ₐ[ℂ] (K →L[ℂ] K))
      (G : Type) (_ : NormedAddCommGroup G) (_ : InnerProductSpace ℂ G) (_ : CompleteSpace G)
      (U : K ≃ₗᵢ[ℂ] HilbertTensor ℂ (FullFockSpace n) G)
      (J : FullFockSpace n →ₗᵢ[ℂ] K),
      (∀ X : modelCStarAlg bg hbg,
        U.toLinearIsometry.toContinuousLinearMap ∘L π X =
          HilbertTensor.mapL (X : FullFockSpace n →L[ℂ] FullFockSpace n) (.id ℂ G) ∘L
            U.toLinearIsometry.toContinuousLinearMap) ∧
      (∀ α : FreeMonoid (Fin n),
        J.toContinuousLinearMap ∘L (wordOp (weightedLeftCreation bf hbf) α)† =
          (π ⟨wordOp (weightedLeftCreation bg hbg) α, wordOp_mem_modelCStarAlg bg hbg α⟩)† ∘L
            J.toContinuousLinearMap) := by
  let G : Type := defectSpace bg (weightedLeftCreation bf hbf)
  have : CompleteSpace G :=
    (isClosed_defectSpace bg (weightedLeftCreation bf hbf)).completeSpace_coe
  let V : FullFockSpace n →ₗᵢ[ℂ] HilbertTensor ℂ (FullFockSpace n) G :=
    berezinLinearIsometry bg hbg (weightedLeftCreation bf hbf) hpure
  have hV : ∀ i : Fin n, V.toContinuousLinearMap ∘L (weightedLeftCreation bf hbf i)† =
      HilbertTensor.mapL (weightedLeftCreation bg hbg i).adjoint (.id ℂ G) ∘L
        V.toContinuousLinearMap :=
    berezinLinearIsometry_intertwines bg hbg (weightedLeftCreation bf hbf) hpure
  let ιG := HilbertTensor.includeLeftStarAlgHom ℂ (FullFockSpace n) G
  let Φ := (compressionCLM V).comp ιG.toNonUnitalStarAlgHom.toContinuousLinearMap
  have hΦ_eq : ∀ A, Φ A = V.toContinuousLinearMap† ∘L HilbertTensor.mapL A (.id ℂ G) ∘L
      V.toContinuousLinearMap := fun A ↦ by
    simp [Φ, compressionCLM, ιG, HilbertTensor.includeLeftStarAlgHom_apply]
  have hVword := wordOp_adjoint_intertwine_of_intertwine bg hbg (weightedLeftCreation bf hbf) V hV
  have hΦword : ∀ α, Φ (wordOp (weightedLeftCreation bg hbg) α) =
      wordOp (weightedLeftCreation bf hbf) α := fun α ↦ by
    have h1 := congrArg ContinuousLinearMap.adjoint (hVword α)
    simp only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
      HilbertTensor.adjoint_mapL_id_right] at h1
    rw [hΦ_eq, ← ContinuousLinearMap.comp_assoc, ← h1, ContinuousLinearMap.comp_assoc,
      V.adjoint_comp_self, ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id]
  have hΦ_left_mul : ∀ (i : Fin n) (B : FullFockSpace n →L[ℂ] FullFockSpace n),
      Φ (weightedLeftCreation bg hbg i * B) = weightedLeftCreation bf hbf i * Φ B := fun i B ↦ by
    have h1 := congrArg ContinuousLinearMap.adjoint (hV i)
    simp only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
      HilbertTensor.adjoint_mapL_id_right] at h1
    have hmap : HilbertTensor.mapL (weightedLeftCreation bg hbg i * B) (.id ℂ G) =
        HilbertTensor.mapL (weightedLeftCreation bg hbg i) (.id ℂ G) ∘L
          HilbertTensor.mapL B (.id ℂ G) := by
      simpa [ContinuousLinearMap.mul_def] using
        HilbertTensor.mapL_mul (weightedLeftCreation bg hbg i) B (.id ℂ G) (.id ℂ G)
    rw [hΦ_eq, hΦ_eq, hmap, ← ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc,
      ← h1]
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc]
  have hΦ_one : Φ 1 = 1 := by simpa only [wordOp_one] using hΦword 1
  have hΦ_adjoin_mul : ∀ A ∈ Algebra.adjoin ℂ (Set.range (weightedLeftCreation bg hbg)),
      ∀ B, Φ (A * B) = Φ A * Φ B := fun A hA ↦
    Algebra.adjoin_induction
      (fun _ ⟨i, hi⟩ B ↦ by
        subst hi
        rw [hΦ_left_mul, ← wordOp_of (weightedLeftCreation bg hbg) i, hΦword, wordOp_of])
      (fun c B ↦ by
        rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, map_smul, map_smul, hΦ_one,
          smul_mul_assoc, one_mul])
      (fun _ _ _ _ hx hy B ↦ by rw [add_mul, map_add, map_add, add_mul, hx B, hy B])
      (fun _ y _ _ hx hy B ↦ by rw [mul_assoc, hx (y * B), hy B, hx y, mul_assoc]) hA
  have hΦ_mem : ∀ X ∈ domainAlg bg hbg, Φ X ∈ domainAlg bf hbf := by
    have hsub : (domainAlg bg hbg : Set (FullFockSpace n →L[ℂ] FullFockSpace n)) ⊆
        Φ ⁻¹' (domainAlg bf hbf : Set (FullFockSpace n →L[ℂ] FullFockSpace n)) := by
      rw [domainAlg_def]; refine closure_minimal (fun X hX ↦ ?_)
        ((isClosed_domainAlg bf hbf).preimage Φ.continuous)
      refine Algebra.adjoin_induction (fun _ ⟨i, hi⟩ ↦ ?_) (fun c ↦ ?_)
        (fun _ _ _ _ hx hy ↦ ?_) (fun x y hxA _ hx hy ↦ ?_) hX
      · subst hi; change Φ (weightedLeftCreation bg hbg i) ∈ domainAlg bf hbf
        rw [← wordOp_of (weightedLeftCreation bg hbg) i, hΦword, wordOp_of]
        exact weightedLeftCreation_mem_domainAlg bf hbf i
      · change Φ (algebraMap ℂ _ c) ∈ domainAlg bf hbf
        rw [Algebra.algebraMap_eq_smul_one, map_smul, hΦ_one]
        exact Subalgebra.smul_mem _ (one_mem _) c
      · change Φ (_ + _) ∈ domainAlg bf hbf; rw [map_add]; exact add_mem hx hy
      · change Φ (x * y) ∈ domainAlg bf hbf; rw [hΦ_adjoin_mul x hxA y]; exact mul_mem hx hy
    exact fun X hX ↦ hsub hX
  let Ψ := (Φ.comp (domainAlg bg hbg).toSubmodule.subtypeL).codRestrict
    (domainAlg bf hbf).toSubmodule fun X ↦ hΦ_mem X.1 X.2
  have hΦcc : Φ.IsCompleteContraction ℂ := by
    rw [ContinuousLinearMap.isCompleteContraction_iff_forall_matrixNorm_le]; intro m k X
    have h1 := (ContinuousLinearMap.isCompleteContraction_iff_forall_matrixNorm_le _).mp
      (isCompleteContraction_compressionCLM V) m k
      (X.map ιG.toNonUnitalStarAlgHom.toContinuousLinearMap)
    have h2 := (ContinuousLinearMap.isCompleteContraction_iff_forall_matrixNorm_le _).mp
      (NonUnitalStarAlgHom.isCompleteContraction_toContinuousLinearMap ιG.toNonUnitalStarAlgHom)
      m k X
    have hmap : X.map Φ = (X.map ιG.toNonUnitalStarAlgHom.toContinuousLinearMap).map
        (compressionCLM V) := by ext i j; rfl
    rw [hmap]; exact h1.trans h2
  have hΨcc : ContinuousLinearMap.IsCompleteContraction (E := (domainAlg bg hbg).toSubmodule)
      (F := (domainAlg bf hbf).toSubmodule) ℂ Ψ :=
    isCompleteContraction_restrictSubmodule hΦcc hΦ_mem
  refine ⟨⟨Ψ, hΨcc, hΦword⟩,
    HilbertTensor ℂ (FullFockSpace n) G, inferInstance, inferInstance, inferInstance,
    ιG.comp (modelCStarAlg bg hbg).subtype, G, inferInstance, inferInstance, inferInstance,
    .refl ℂ (HilbertTensor ℂ (FullFockSpace n) G), V, fun X ↦ by
      ext u; simp [ιG, HilbertTensor.includeLeftStarAlgHom_apply], fun α ↦ ?_⟩
  simpa only [StarAlgHom.comp_apply, StarSubalgebra.coe_subtype, ιG,
    HilbertTensor.includeLeftStarAlgHom_apply, HilbertTensor.adjoint_mapL_id_right] using
    hVword α

/-- **Theorem 2.2 (Part 2)** (`\label{inclusion}`, `main.tex:546-558`):
when $\mathcal{D}_{g^{-1}}$ is regular, purity of $\mathbf{W}^{(f)}$ in
$\mathcal{D}_{g^{-1}}(F^2(H_n))$ is equivalent to the existence of a completely contractive map
$\Psi : \mathcal{A}(g) \to \mathcal{A}(f)$ sending $W_\alpha^{(g)} \mapsto W_\alpha^{(f)}$
with a pure $*$-representation coextension $\pi : C^*(\mathbf{W}^{(g)}) \to B(\mathcal{K})$. -/
theorem theorem_domain_inclusion_regular_iff {bf bg : FreeMonoid (Fin n) → ℝ}
    (hreg : IsRegular bg)
    (hbf : HasPositiveBoundedWeights bf) (hbg : HasPositiveBoundedWeights bg) :
    IsPureTuple bg (weightedLeftCreation bf hbf) ↔
      (∃ (Ψ : (domainAlg bg hbg).toSubmodule →L[ℂ] (domainAlg bf hbf).toSubmodule),
        ContinuousLinearMap.IsCompleteContraction (E := (domainAlg bg hbg).toSubmodule)
          (F := (domainAlg bf hbf).toSubmodule) ℂ Ψ ∧
        (∀ α : FreeMonoid (Fin n),
          (Ψ ⟨wordOp (weightedLeftCreation bg hbg) α, wordOp_mem_domainAlg bg hbg α⟩ :
            FullFockSpace n →L[ℂ] FullFockSpace n) =
            wordOp (weightedLeftCreation bf hbf) α)) ∧
      ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
        (π : modelCStarAlg bg hbg →⋆ₐ[ℂ] (K →L[ℂ] K))
        (G : Type) (_ : NormedAddCommGroup G) (_ : InnerProductSpace ℂ G) (_ : CompleteSpace G)
        (U : K ≃ₗᵢ[ℂ] HilbertTensor ℂ (FullFockSpace n) G)
        (J : FullFockSpace n →ₗᵢ[ℂ] K),
        (∀ X : modelCStarAlg bg hbg,
          U.toLinearIsometry.toContinuousLinearMap ∘L π X =
            HilbertTensor.mapL (X : FullFockSpace n →L[ℂ] FullFockSpace n) (.id ℂ G) ∘L
              U.toLinearIsometry.toContinuousLinearMap) ∧
        (∀ α : FreeMonoid (Fin n),
          J.toContinuousLinearMap ∘L (wordOp (weightedLeftCreation bf hbf) α)† =
            (π ⟨wordOp (weightedLeftCreation bg hbg) α, wordOp_mem_modelCStarAlg bg hbg α⟩)† ∘L
              J.toContinuousLinearMap) := by
  refine ⟨domain_inclusion_regular_mp hbf hbg, ?_⟩
  rintro ⟨-, K, _, _, _, π, G, _, _, _, U, J, hU, hJ⟩
  refine isPureTuple_of_isometry_intertwine bg hbg (weightedLeftCreation bf hbf)
    (U.toLinearIsometry.comp J) (fun i ↦ ?_) hreg.isAdmissible
  let Xi : modelCStarAlg bg hbg :=
    ⟨wordOp (weightedLeftCreation bg hbg) (FreeMonoid.of i),
      wordOp_mem_modelCStarAlg bg hbg (FreeMonoid.of i)⟩
  have hUi : (π Xi)† ∘L U.toLinearIsometry.toContinuousLinearMap† =
      U.toLinearIsometry.toContinuousLinearMap† ∘L
        HilbertTensor.mapL (weightedLeftCreation bg hbg i).adjoint (.id ℂ G) := by
    have h := congrArg ContinuousLinearMap.adjoint (hU Xi)
    simpa only [Xi, wordOp_of, ContinuousLinearMap.adjoint_comp,
      HilbertTensor.adjoint_mapL_id_right] using h
  have hUadj : U.toLinearIsometry.toContinuousLinearMap† =
      U.symm.toLinearIsometry.toContinuousLinearMap := LinearIsometryEquiv.adjoint_eq_symm U
  have hUi' : ∀ x : K, U ((π Xi).adjoint x) =
      HilbertTensor.mapL (weightedLeftCreation bg hbg i).adjoint (.id ℂ G) (U x) := fun x ↦ by
    have hx := ContinuousLinearMap.ext_iff.mp hUi (U x)
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hUadj] at hx
    change (π Xi).adjoint (U.symm (U x)) =
      U.symm (HilbertTensor.mapL (weightedLeftCreation bg hbg i).adjoint (.id ℂ G) (U x)) at hx
    rw [U.symm_apply_apply] at hx
    exact (congrArg U hx).trans (U.apply_symm_apply _)
  have hJi : ∀ x : FullFockSpace n, J ((weightedLeftCreation bf hbf i).adjoint x) =
      (π Xi).adjoint (J x) := fun x ↦ by
    have h := ContinuousLinearMap.ext_iff.mp (hJ (FreeMonoid.of i)) x
    simpa only [Xi, wordOp_of, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap] using h
  ext x
  change U (J ((weightedLeftCreation bf hbf i).adjoint x)) =
    HilbertTensor.mapL (weightedLeftCreation bg hbg i).adjoint (.id ℂ G) (U (J x))
  rw [hJi x, hUi' (J x)]

end DomainInclusion

/-! ### Sections 3 & 4: Theorems 2.3 and 2.4 — Beurling Factorization and Invariant Subspaces -/

section Beurling

variable {n : ℕ}

private theorem isPureTuple_tensorModel_of_subset {bf bg : FreeMonoid (Fin n) → ℝ}
    (hf : IsAdmissible bf) (hg : IsAdmissible bg) (hsub : PureDomainSubset.{0} bf bg)
    (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K] :
    IsPureTuple bg (tensorModel bf hf.hasPositiveBoundedWeights K) := by
  have hbg := hg.hasPositiveBoundedWeights
  have hbf := hf.hasPositiveBoundedWeights
  obtain ⟨F, _, _, _, V, hV⟩ := exists_tensor_intertwining_isometry hf hbf hbg hsub K
  exact isPureTuple_of_isometry_intertwine bg hbg (tensorModel bf hbf K) V (fun i ↦ by
    change V.toContinuousLinearMap ∘L
        (HilbertTensor.mapL (weightedLeftCreation bf hbf i) (.id ℂ K))† = _
    rw [HilbertTensor.adjoint_mapL_id_right]; exact hV i) hg

private theorem beurling_factorization_abstract {bg : FreeMonoid (Fin n) → ℝ} (hreg : IsRegular bg)
    {H E : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (Wf : Fin n → (H →L[ℂ] H)) (hWf_pure : IsPureTuple bg Wf)
    {Y S : H →L[ℂ] H} (hY : IsSelfAdjoint Y) (hY0 : 0 ≤ Y) (hS : S = CFC.sqrt Y)
    (hPhiY : regularPhi bg Wf Y ≤ Y)
    (ι : E →ₗᵢ[ℂ] H) (S₀ : H →L[ℂ] E) (hιS₀ : ι.toContinuousLinearMap ∘L S₀ = S)
    (hdenseS : Dense (Set.range S₀)) :
    ∃ (D : Type u) (_ : NormedAddCommGroup D) (_ : InnerProductSpace ℂ D) (_ : CompleteSpace D)
      (Ψ : HilbertTensor ℂ (FullFockSpace n) D →L[ℂ] H),
      Y = Ψ ∘L Ψ† ∧
      ∀ i : Fin n, Ψ ∘L tensorModel bg ((isRegular_iff bg).mp hreg).1 D i = Wf i ∘L Ψ := by
  have hreg' := (isRegular_iff bg).mp hreg
  have hWf_bound := regular_sum_le_of_inNoncommDomain hreg hWf_pure.inNoncommDomain
  have hSsa : IsSelfAdjoint S :=
    hS ▸ (ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.sqrt_nonneg Y)).isSelfAdjoint
  have hSadj : S† = S := ContinuousLinearMap.isSelfAdjoint_iff'.mp hSsa
  have hSsq : S ∘L S = Y := by
    rw [hS, ← ContinuousLinearMap.mul_def]; exact CFC.sqrt_mul_sqrt_self Y hY0
  have hS₀_norm : ∀ y, ‖S₀ y‖ = ‖S y‖ := fun y ↦ by
    rw [← ι.norm_map (S₀ y)]; exact congrArg norm (ContinuousLinearMap.ext_iff.mp hιS₀ y)
  have hE_bound : ∀ (y : H) (s : Finset (FreeMonoid (Fin n))),
      ∑ α ∈ s.filter (· ≠ 1), (-formalInv bg α) * ‖S ((wordOp Wf α).adjoint y)‖ ^ 2 ≤
        ‖S y‖ ^ 2 := fun y s ↦ by
    have hs := Complex.reCLM.hasSum (hasSum_inner_regularPhi hreg hWf_bound Y y y)
    have hs' : HasSum (fun α ↦ if α = 1 then (0 : ℝ)
        else (-formalInv bg α) * ‖S ((wordOp Wf α).adjoint y)‖ ^ 2)
        (⟪y, regularPhi bg Wf Y y⟫_ℂ).re := hs.congr_fun fun α ↦ by
      dsimp only [Complex.reCLM_apply]; split_ifs with h1
      · simp
      · rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hS,
          ← norm_sqrt_apply_sq hY0]
    have hle := hs'.tsum_eq ▸ hs'.summable.sum_le_tsum s fun α _ ↦ by
      split_ifs with h1
      · exact le_rfl
      · exact mul_nonneg (neg_nonneg.mpr (hreg'.2.2.1 α h1)) (sq_nonneg _)
    rw [Finset.sum_filter]
    have hcongr : ∑ α ∈ s, (if α ≠ 1 then (-formalInv bg α) * ‖S ((wordOp Wf α).adjoint y)‖ ^ 2
        else 0) = ∑ α ∈ s, (if α = 1 then (0 : ℝ) else (-formalInv bg α) *
        ‖S ((wordOp Wf α).adjoint y)‖ ^ 2) :=
      Finset.sum_congr rfl fun α _ ↦ by split_ifs <;> simp_all
    rw [hcongr]
    exact hle.trans ((re_inner_le_of_le hPhiY y).trans_eq (hS ▸ (norm_sqrt_apply_sq hY0 y).symm))
  have hEi_bdd : ∀ i : Fin n, ∃ C : ℝ, ∀ y, ‖S₀ ((Wf i).adjoint y)‖ ≤ C * ‖S y‖ := fun i ↦ by
    have hcpos : 0 < -formalInv bg (FreeMonoid.of i) := neg_pos.mpr (hreg'.2.2.2 i)
    refine ⟨Real.sqrt (-formalInv bg (FreeMonoid.of i))⁻¹, fun y ↦ ?_⟩
    have h1 := hE_bound y {FreeMonoid.of i}
    rw [Finset.filter_singleton, ite_eq_left_iff.mpr fun h ↦ absurd (FreeMonoid.of_ne_one i) h,
      Finset.sum_singleton, wordOp_of] at h1
    have hsq : ‖S ((Wf i).adjoint y)‖ ^ 2 ≤ (-formalInv bg (FreeMonoid.of i))⁻¹ * ‖S y‖ ^ 2 := by
      rw [inv_mul_eq_div, le_div_iff₀ hcpos]; linarith
    have hrhs : (Real.sqrt (-formalInv bg (FreeMonoid.of i))⁻¹ * ‖S y‖) ^ 2 =
        (-formalInv bg (FreeMonoid.of i))⁻¹ * ‖S y‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (inv_nonneg.mpr hcpos.le)]
    rw [hS₀_norm]; nlinarith [norm_nonneg (S ((Wf i).adjoint y)),
      mul_nonneg (Real.sqrt_nonneg (-formalInv bg (FreeMonoid.of i))⁻¹) (norm_nonneg (S y))]
  let Eop : Fin n → (E →L[ℂ] E) := fun i ↦
    ((S₀.comp ((Wf i)†)).factorThru S).comp ι.toContinuousLinearMap
  have hEop : ∀ i y, Eop i (S₀ y) = S₀ ((Wf i).adjoint y) := fun i y ↦ by
    change ((S₀.comp ((Wf i)†)).factorThru S) (ι.toContinuousLinearMap (S₀ y)) = _
    rw [show ι.toContinuousLinearMap (S₀ y) = S y from congrArg (· y) hιS₀]
    exact ContinuousLinearMap.factorThru_apply_apply (hEi_bdd i) y
  let F : Fin n → (E →L[ℂ] E) := fun i ↦ (Eop i)†
  have hFword : ∀ α y, (wordOp F α).adjoint (S₀ y) = S₀ ((wordOp Wf α).adjoint y) := fun α ↦ by
    induction α using FreeMonoid.mulRecOn with
    | one => intro y; simp [ContinuousLinearMap.one_def, ContinuousLinearMap.adjoint_id]
    | of_mul i α ih =>
      intro y
      rw [wordOp_adjoint_mul, wordOp_adjoint_mul, wordOp_of, wordOp_of, mul_apply_eq_comp,
        mul_apply_eq_comp, show (F i)† = Eop i from ContinuousLinearMap.adjoint_adjoint _,
        hEop i y, ih]
  have hFbound : ∀ (x : E) (s : Finset (FreeMonoid (Fin n))),
      ∑ α ∈ s.filter (· ≠ 1), (-formalInv bg α) * ‖(wordOp F α).adjoint x‖ ^ 2 ≤ ‖x‖ ^ 2 :=
    fun x s ↦ by
      have hcl : IsClosed {z : E | ∑ α ∈ s.filter (· ≠ 1),
          (-formalInv bg α) * ‖(wordOp F α).adjoint z‖ ^ 2 ≤ ‖z‖ ^ 2} :=
        isClosed_le (by fun_prop) (by fun_prop)
      have hsub : Set.range S₀ ⊆ {z : E | ∑ α ∈ s.filter (· ≠ 1),
          (-formalInv bg α) * ‖(wordOp F α).adjoint z‖ ^ 2 ≤ ‖z‖ ^ 2} := by
        rintro _ ⟨y, rfl⟩; simp only [Set.mem_ofPred_eq, hFword, hS₀_norm]; exact hE_bound y s
      have := hcl.closure_subset_iff.mpr hsub
      rw [hdenseS.closure_eq] at this; exact this (Set.mem_univ x)
  have hFdom : InNoncommDomain bg F := inNoncommDomain_of_regular_sum_le hreg hFbound
  have hFpure : IsPureTuple bg F := by
    rw [isPureTuple_iff_tendsto_regularPhi_pow_one hreg hFdom]
    refine fun x ↦ tendsto_apply_zero_of_dense_norm_le hdenseS
      (fun k ↦ (regularPhi_iterate_one_bounds hreg hFbound k).2.2) ?_ x
    rintro _ ⟨y, rfl⟩
    refine tendsto_zero_of_re_inner_le
      (fun k ↦ (regularPhi_iterate_one_bounds hreg hFbound k).1)
      (fun k ↦ (regularPhi_iterate_one_bounds hreg hFbound k).2.1) ?_
    have heq : ∀ k, (⟪S₀ y, (regularPhi bg F)^[k] 1 (S₀ y)⟫_ℂ).re =
        (⟪y, (regularPhi bg Wf)^[k] Y y⟫_ℂ).re := fun k ↦ by
      have h1 := hasSum_re_inner_regularPhi_iterate hreg hFbound
        (ContinuousLinearMap.nonneg_iff_isPositive.mpr ContinuousLinearMap.isPositive_one)
        k (S₀ y)
      have h2 := hasSum_re_inner_regularPhi_iterate hreg hWf_bound hY0 k y
      refine h1.unique (h2.congr_fun fun γ ↦ ?_)
      rw [hFword γ y, CFC.sqrt_one, one_apply_eq_self, hS₀_norm, hS]
    simp_rw [heq]
    have hup : ∀ k, (⟪y, (regularPhi bg Wf)^[k] Y y⟫_ℂ).re ≤
        ‖Y‖ * (⟪y, (regularPhi bg Wf)^[k] 1 y⟫_ℂ).re := fun k ↦ by
      simpa only [smul_apply, inner_smul_right, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero] using
        re_inner_le_of_le (regularPhi_iterate_le_norm_smul hreg hWf_bound hY k).2 y
    have hnn : ∀ k, 0 ≤ (⟪y, (regularPhi bg Wf)^[k] Y y⟫_ℂ).re := fun k ↦ by
      rw [← heq k]; exact re_inner_nonneg_of_nonneg
        (regularPhi_iterate_one_bounds hreg hFbound k).1 (S₀ y)
    have htend : Tendsto (fun k ↦ ‖Y‖ * (⟪y, (regularPhi bg Wf)^[k] 1 y⟫_ℂ).re) atTop (𝓝 0) := by
      have hi := (isPureTuple_iff_tendsto_inner_regularPhi_pow_one hreg
        hWf_pure.inNoncommDomain).mp hWf_pure y
      have hre := Complex.reCLM.continuous.continuousAt.tendsto.comp hi
      rw [Complex.reCLM_apply, Complex.zero_re] at hre
      simpa using hre.const_mul ‖Y‖
    exact squeeze_zero hnn hup htend
  let D := defectSpace bg F
  have : CompleteSpace D := (isClosed_defectSpace bg F).completeSpace_coe
  let KF := berezinLinearIsometry bg hreg'.1 F hFpure
  have hKF := berezinLinearIsometry_intertwines bg hreg'.1 F hFpure
  let Ψ : HilbertTensor ℂ (FullFockSpace n) D →L[ℂ] H :=
    S ∘L ι.toContinuousLinearMap ∘L KF.toContinuousLinearMap†
  have hS0adj : (S ∘L ι.toContinuousLinearMap)† = S₀ := by
    rw [ContinuousLinearMap.adjoint_comp, hSadj, ← hιS₀, ← ContinuousLinearMap.comp_assoc,
      ι.adjoint_comp_self, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp]
  have hΨadj : Ψ† = KF.toContinuousLinearMap ∘L S₀ := by
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.comp_assoc,
      ← ContinuousLinearMap.adjoint_comp, hS0adj]
  refine ⟨D, inferInstance, inferInstance, inferInstance, Ψ, ?_, fun i ↦ ?_⟩
  · rw [hΨadj]
    calc Y = S ∘L S := hSsq.symm
      _ = S ∘L ι.toContinuousLinearMap ∘L (KF.toContinuousLinearMap† ∘L KF.toContinuousLinearMap)
            ∘L S₀ := by
          rw [KF.adjoint_comp_self, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp, hιS₀]
      _ = Ψ ∘L KF.toContinuousLinearMap ∘L S₀ := by simp only [Ψ, ContinuousLinearMap.comp_assoc]
  · have hSF : S ∘L ι.toContinuousLinearMap ∘L F i = Wf i ∘L S ∘L ι.toContinuousLinearMap := by
      have h := congrArg ContinuousLinearMap.adjoint
        (show Eop i ∘L S₀ = S₀ ∘L (Wf i)† from ContinuousLinearMap.ext fun y ↦ hEop i y)
      rw [ContinuousLinearMap.adjoint_comp (Eop i) S₀,
        ContinuousLinearMap.adjoint_comp S₀ ((Wf i)†), ContinuousLinearMap.adjoint_adjoint,
        ← hS0adj, ContinuousLinearMap.adjoint_adjoint] at h
      simpa only [F, ContinuousLinearMap.comp_assoc] using h
    have hKFi := congrArg ContinuousLinearMap.adjoint (hKF i)
    simp only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
      HilbertTensor.adjoint_mapL_id_right] at hKFi
    calc Ψ ∘L tensorModel bg hreg'.1 D i
        = S ∘L ι.toContinuousLinearMap ∘L
            (KF.toContinuousLinearMap† ∘L tensorModel bg hreg'.1 D i) := by
          simp only [Ψ, ContinuousLinearMap.comp_assoc]
      _ = (S ∘L ι.toContinuousLinearMap ∘L F i) ∘L KF.toContinuousLinearMap† := by
          rw [← hKFi]; simp only [ContinuousLinearMap.comp_assoc]; rfl
      _ = Wf i ∘L Ψ := by rw [hSF]; simp only [Ψ, ContinuousLinearMap.comp_assoc]

private theorem beurling_factorization_of_regularPhi_le {bf bg : FreeMonoid (Fin n) → ℝ}
    (hf : IsAdmissible bf) (hreg : IsRegular bg) (hsub : PureDomainSubset.{0} bf bg)
    {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {Y : HilbertTensor ℂ (FullFockSpace n) K →L[ℂ] HilbertTensor ℂ (FullFockSpace n) K}
    (hY : IsSelfAdjoint Y)
    (hPhiY : regularPhi bg (tensorModel bf hf.hasPositiveBoundedWeights K) Y ≤ Y) :
    ∃ (D : Type u) (_ : NormedAddCommGroup D) (_ : InnerProductSpace ℂ D) (_ : CompleteSpace D)
      (Ψ : HilbertTensor ℂ (FullFockSpace n) D →L[ℂ] HilbertTensor ℂ (FullFockSpace n) K),
      Y = Ψ ∘L Ψ† ∧
      ∀ i : Fin n, Ψ ∘L tensorModel bg ((isRegular_iff bg).mp hreg).1 D i =
        tensorModel bf hf.hasPositiveBoundedWeights K i ∘L Ψ := by
  have hbf := hf.hasPositiveBoundedWeights
  let Wf := tensorModel bf hbf K
  have hWf_pure : IsPureTuple bg Wf := isPureTuple_tensorModel_of_subset hf hreg.isAdmissible hsub K
  have hWf_bound := regular_sum_le_of_inNoncommDomain hreg hWf_pure.inNoncommDomain
  have hY0 : 0 ≤ Y := by
    refine le_of_re_inner_le (IsSelfAdjoint.zero _) hY fun x ↦ ?_
    rw [zero_apply, inner_zero_right, Complex.zero_re]
    have hmono : ∀ k, (regularPhi bg Wf)^[k] Y ≤ Y := fun k ↦ by
      induction k with
      | zero => exact le_rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact (regularPhi_mono hreg hWf_bound ih).trans hPhiY
    have hlow : ∀ k, -(‖Y‖ * (⟪x, (regularPhi bg Wf)^[k] 1 x⟫_ℂ).re) ≤ (⟪x, Y x⟫_ℂ).re :=
      fun k ↦ by
        have h1 := re_inner_le_of_le
          ((regularPhi_iterate_le_norm_smul hreg hWf_bound hY k).1.trans (hmono k)) x
        simpa only [neg_apply, smul_apply, inner_neg_right, inner_smul_right, Complex.neg_re,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] using h1
    have htend : Tendsto (fun k ↦ -(‖Y‖ * (⟪x, (regularPhi bg Wf)^[k] 1 x⟫_ℂ).re))
        atTop (𝓝 0) := by
      have hi := (isPureTuple_iff_tendsto_inner_regularPhi_pow_one hreg
        hWf_pure.inNoncommDomain).mp hWf_pure x
      have hre := Complex.reCLM.continuous.continuousAt.tendsto.comp hi
      rw [Complex.reCLM_apply, Complex.zero_re] at hre
      simpa using (hre.const_mul ‖Y‖).neg
    exact le_of_tendsto htend (Eventually.of_forall hlow)
  let S := CFC.sqrt Y
  let E := (LinearMap.range S.toLinearMap).topologicalClosure
  have : CompleteSpace E := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let S₀ : HilbertTensor ℂ (FullFockSpace n) K →L[ℂ] E :=
    S.codRestrict E fun y ↦ Submodule.le_topologicalClosure _ ⟨y, rfl⟩
  have hdenseS : Dense (Set.range S₀) := by
    rw [Metric.dense_iff]; intro ⟨z, hz⟩ r hr
    obtain ⟨w, ⟨y, rfl⟩, hzw⟩ := Metric.mem_closure_iff.mp hz r hr
    exact ⟨S₀ y, by simpa [Metric.mem_ball, dist_comm, Subtype.dist_eq, S₀] using hzw, y, rfl⟩
  exact beurling_factorization_abstract hreg Wf hWf_pure hY hY0 rfl hPhiY
    E.subtypeₗᵢ S₀ rfl hdenseS

/-- **Theorem 2.3** (`\label{Beurling}`, `main.tex:638-719`):
for admissible $f$, regular $g$ with $\mathcal{D}_{f^{-1}}^{\mathrm{pure}} \subset
\mathcal{D}_{g^{-1}}^{\mathrm{pure}}$, and self-adjoint $Y \in B(F^2(H_n) \widehat{\otimes}
\mathcal{K})$, $Y = \Psi \Psi^*$ for an intertwining bounded operator
$\Psi : F^2(H_n) \widehat{\otimes} \mathcal{D} \to F^2(H_n) \widehat{\otimes} \mathcal{K}$
if and only if $\Phi_{g^{-1}, \mathbf{W}^{(f)}\otimes I_{\mathcal{K}}}(Y) \le Y$. -/
theorem theorem_beurling_factorization {bf bg : FreeMonoid (Fin n) → ℝ}
    (hf : IsAdmissible bf) (hreg : IsRegular bg) (hsub : PureDomainSubset.{0} bf bg)
    {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {Y : HilbertTensor ℂ (FullFockSpace n) K →L[ℂ] HilbertTensor ℂ (FullFockSpace n) K}
    (hY : IsSelfAdjoint Y) :
    (∃ (D : Type u) (_ : NormedAddCommGroup D) (_ : InnerProductSpace ℂ D) (_ : CompleteSpace D)
      (Ψ : HilbertTensor ℂ (FullFockSpace n) D →L[ℂ] HilbertTensor ℂ (FullFockSpace n) K),
      Y = Ψ ∘L Ψ† ∧
      ∀ i : Fin n, Ψ ∘L tensorModel bg ((isRegular_iff bg).mp hreg).1 D i =
        tensorModel bf hf.hasPositiveBoundedWeights K i ∘L Ψ) ↔
      regularPhi bg (tensorModel bf hf.hasPositiveBoundedWeights K) Y ≤ Y := by
  have hreg' := (isRegular_iff bg).mp hreg
  have hbf := hf.hasPositiveBoundedWeights
  let Wf := tensorModel bf hbf K
  refine ⟨?_, beurling_factorization_of_regularPhi_le hf hreg hsub hY⟩
  rintro ⟨D, _, _, _, Ψ, hYeq, hΨ⟩
  let Wg := tensorModel bg hreg'.1 D
  have hWg_pure := isPureTuple_tensorModel bg hreg'.1 D hreg.isAdmissible
  have hWg_bound := regular_sum_le_of_inNoncommDomain hreg hWg_pure.inNoncommDomain
  have hΨword : ∀ α, Ψ ∘L wordOp Wg α = wordOp Wf α ∘L Ψ := fun α ↦ by
    induction α using FreeMonoid.mulRecOn with
    | one => simp [ContinuousLinearMap.one_def]
    | of_mul i α ih =>
      rw [wordOp_mul, wordOp_mul, wordOp_of, wordOp_of, ContinuousLinearMap.mul_def,
        ContinuousLinearMap.mul_def, ← ContinuousLinearMap.comp_assoc, hΨ i,
        ContinuousLinearMap.comp_assoc, ih, ContinuousLinearMap.comp_assoc]
  have hPhi_eq : regularPhi bg Wf Y = Ψ ∘L regularPhi bg Wg 1 ∘L Ψ† := by
    have h1 := hasSum_wot_regularPhi hreg hWg_bound 1
    have h2 : HasSum (fun α ↦ ContinuousLinearMapWOT.ofCLM (if α = 1 then 0 else
        ((-formalInv bg α : ℝ) : ℂ) • (wordOp Wf α * Y * (wordOp Wf α)†)))
        (ContinuousLinearMapWOT.ofCLM (Ψ ∘L regularPhi bg Wg 1 ∘L Ψ†)) := by
      refine (ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.mpr
        fun x y ↦ ?_).congr fun s ↦ ofCLM_sum' s _
      have hi := (ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.mp h1)
        (Ψ.adjoint x) (Ψ.adjoint y)
      have hlimEq : ⟪Ψ.adjoint y, (ContinuousLinearMapWOT.ofCLM (regularPhi bg Wg 1))
          (Ψ.adjoint x)⟫_ℂ = ⟪y, (ContinuousLinearMapWOT.ofCLM
            (Ψ ∘L regularPhi bg Wg 1 ∘L Ψ†)) x⟫_ℂ := by
        simp only [ContinuousLinearMapWOT.ofCLM_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.adjoint_inner_left]
      rw [hlimEq] at hi
      refine hi.congr fun s ↦ ?_
      rw [← ofCLM_sum']; simp only [ContinuousLinearMapWOT.ofCLM_apply, sum_apply, inner_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_; split_ifs with hα
      · simp
      · rw [smul_apply, smul_apply, inner_smul_right, inner_smul_right]; congr 1
        have hadj := congrArg ContinuousLinearMap.adjoint (hΨword α)
        simp only [ContinuousLinearMap.adjoint_comp] at hadj
        have hL : (wordOp Wg α).adjoint (Ψ.adjoint y) = Ψ.adjoint ((wordOp Wf α).adjoint y) :=
          ContinuousLinearMap.ext_iff.mp hadj y
        have hR : (wordOp Wg α).adjoint (Ψ.adjoint x) = Ψ.adjoint ((wordOp Wf α).adjoint x) :=
          ContinuousLinearMap.ext_iff.mp hadj x
        rw [mul_one, mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp, hYeq,
          ContinuousLinearMap.comp_apply]
        conv_lhs => rw [← ContinuousLinearMap.adjoint_inner_left]
        conv_rhs =>
          rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.adjoint_inner_left]
        exact congrArg₂ (inner ℂ) hL hR
    exact regularPhi_eq_of_tendsto (regularPhi_tendsto_of_hasSum h2)
  rw [hPhi_eq, hYeq]
  have hpos := isPositive_conj_adjoint (sub_nonneg.mpr (regularPhi_one_le_one hreg hWg_bound)) Ψ
  rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub, ContinuousLinearMap.one_def,
    ContinuousLinearMap.id_comp] at hpos
  exact sub_nonneg.mp hpos

/-- **Theorem 2.4** (`\label{inv-subspace}`, `main.tex:726-758`):
under `hf : IsAdmissible bf`, `hreg : IsRegular bg`, and
$\mathcal{D}_{f^{-1}}^{\mathrm{pure}} \subset \mathcal{D}_{g^{-1}}^{\mathrm{pure}}$, a subspace
$\mathcal{M} \subseteq F^2(H_n) \widehat{\otimes} \mathcal{K}$ is jointly invariant under
$\mathbf{W}^{(f)} \otimes I_{\mathcal{K}}$ if and only if $\mathcal{M}$ is the range of a
partial isometry $\Psi : F^2(H_n) \widehat{\otimes} \mathcal{D} \to F^2(H_n) \widehat{\otimes}
\mathcal{K}$ intertwining $\mathbf{W}^{(g)} \otimes I_{\mathcal{D}}$ with
$\mathbf{W}^{(f)} \otimes I_{\mathcal{K}}$. -/
theorem theorem_inv_subspace_beurling {bf bg : FreeMonoid (Fin n) → ℝ}
    (hf : IsAdmissible bf) (hreg : IsRegular bg) (hsub : PureDomainSubset.{0} bf bg)
    {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (M : Submodule ℂ (HilbertTensor ℂ (FullFockSpace n) K)) :
    IsJointInvariant (tensorModel bf hf.hasPositiveBoundedWeights K) M ↔
      ∃ (D : Type u) (_ : NormedAddCommGroup D) (_ : InnerProductSpace ℂ D) (_ : CompleteSpace D)
        (Ψ : HilbertTensor ℂ (FullFockSpace n) D →L[ℂ] HilbertTensor ℂ (FullFockSpace n) K),
        Ψ.IsPartialIsometry ∧ LinearMap.range Ψ.toLinearMap = M ∧
        ∀ i : Fin n, Ψ ∘L tensorModel bg ((isRegular_iff bg).mp hreg).1 D i =
          tensorModel bf hf.hasPositiveBoundedWeights K i ∘L Ψ := by
  have hreg' := (isRegular_iff bg).mp hreg
  have hbf := hf.hasPositiveBoundedWeights
  let Wf := tensorModel bf hbf K
  constructor
  · intro hM
    have hMc : IsClosed (M : Set (HilbertTensor ℂ (FullFockSpace n) K)) :=
      ((isJointInvariant_iff Wf M).mp hM).1
    have : CompleteSpace M := hMc.completeSpace_coe
    let PM := M.starProjection
    have hPM_sa : IsSelfAdjoint PM := isSelfAdjoint_starProjection M
    have hPM_adj : PM† = PM := ContinuousLinearMap.isSelfAdjoint_iff'.mp hPM_sa
    have hPM_mul : PM ∘L PM = PM := by
      ext x; exact M.starProjection_eq_self_iff.mpr (M.starProjection_apply_mem x)
    have hinv_word : ∀ α, PM ∘L wordOp Wf α ∘L PM = wordOp Wf α ∘L PM := fun α ↦ by
      induction α using FreeMonoid.mulRecOn with
      | one =>
        ext x; simpa [ContinuousLinearMap.one_def] using ContinuousLinearMap.ext_iff.mp hPM_mul x
      | of_mul i α ih =>
        ext x
        have hmem : wordOp Wf α (PM x) ∈ M := by
          rw [← M.starProjection_eq_self_iff]; exact ContinuousLinearMap.ext_iff.mp ih x
        have hmem' : Wf i (wordOp Wf α (PM x)) ∈ M :=
          ((isJointInvariant_iff Wf M).mp hM).2 i _ hmem
        simpa [wordOp_mul, wordOp_of, mul_apply_eq_comp] using
          M.starProjection_eq_self_iff.mpr hmem'
    have hWf_pure := isPureTuple_tensorModel_of_subset hf hreg.isAdmissible hsub K
    have hWf_bound := regular_sum_le_of_inNoncommDomain hreg hWf_pure.inNoncommDomain
    have hPhi_le : regularPhi bg Wf PM ≤ PM := by
      have hPM_le1 : PM ≤ 1 := by
        refine le_of_re_inner_le hPM_sa (IsSelfAdjoint.one _) fun x ↦ ?_
        have h1 : ⟪x, PM x⟫_ℂ = ⟪PM x, PM x⟫_ℂ := by
          conv_lhs => rw [← hPM_mul]
          rw [ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left, hPM_adj]
        rw [h1, re_inner_self_sq, one_apply_eq_self, re_inner_self_sq]
        exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (M.norm_starProjection_apply_le x)
      have hPhi_eq : regularPhi bg Wf PM = PM ∘L regularPhi bg Wf PM ∘L PM := by
        have h1 := hasSum_wot_regularPhi hreg hWf_bound PM
        have h2 : HasSum (fun α ↦ ContinuousLinearMapWOT.ofCLM (if α = 1 then 0 else
            ((-formalInv bg α : ℝ) : ℂ) • (wordOp Wf α * PM * (wordOp Wf α)†)))
            (ContinuousLinearMapWOT.ofCLM (PM ∘L regularPhi bg Wf PM ∘L PM)) := by
          refine (ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.mpr
            fun x y ↦ ?_).congr fun s ↦ ofCLM_sum' s _
          have hi := (ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.mp h1)
            (PM x) (PM y)
          have hlimEq : ⟪PM y, (ContinuousLinearMapWOT.ofCLM (regularPhi bg Wf PM)) (PM x)⟫_ℂ =
              ⟪y, (ContinuousLinearMapWOT.ofCLM (PM ∘L regularPhi bg Wf PM ∘L PM)) x⟫_ℂ := by
            conv_rhs =>
              rw [ContinuousLinearMapWOT.ofCLM_apply, ContinuousLinearMap.comp_apply,
                ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left, hPM_adj]
            rfl
          rw [hlimEq] at hi
          refine hi.congr fun s ↦ ?_
          rw [← ofCLM_sum']; simp only [ContinuousLinearMapWOT.ofCLM_apply, sum_apply, inner_sum]
          refine Finset.sum_congr rfl fun α _ ↦ ?_; split_ifs with hα
          · simp
          · rw [smul_apply, smul_apply, inner_smul_right, inner_smul_right]; congr 1
            have hadj := congrArg ContinuousLinearMap.adjoint (hinv_word α)
            rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp, hPM_adj,
              ContinuousLinearMap.comp_assoc] at hadj
            have hterm : wordOp Wf α * PM * (wordOp Wf α)† =
                PM ∘L (wordOp Wf α * PM * (wordOp Wf α)†) ∘L PM := by
              calc wordOp Wf α * PM * (wordOp Wf α)†
                  = (wordOp Wf α ∘L PM) ∘L (PM ∘L (wordOp Wf α)†) := by
                    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc]
                    rw [← ContinuousLinearMap.comp_assoc PM PM, hPM_mul]
                _ = (PM ∘L wordOp Wf α ∘L PM) ∘L (PM ∘L (wordOp Wf α)† ∘L PM) := by
                    rw [hinv_word α, ← hadj]
                _ = PM ∘L (wordOp Wf α * PM * (wordOp Wf α)†) ∘L PM := by
                    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc]
                    rw [← ContinuousLinearMap.comp_assoc PM PM, hPM_mul]
            conv_rhs =>
              rw [hterm, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
                ← ContinuousLinearMap.adjoint_inner_left, hPM_adj]
        exact regularPhi_eq_of_tendsto (regularPhi_tendsto_of_hasSum h2)
      rw [hPhi_eq]
      have hpos := isPositive_conj_adjoint (sub_nonneg.mpr
        ((regularPhi_mono hreg hWf_bound hPM_le1).trans (regularPhi_one_le_one hreg hWf_bound))) PM
      rw [hPM_adj, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub,
        ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp, hPM_mul] at hpos
      exact sub_nonneg.mp hpos
    obtain ⟨D, _, _, _, Ψ, hPMeq, hΨ⟩ :=
      (theorem_beurling_factorization hf hreg hsub hPM_sa).mpr hPhi_le
    have hPI : Ψ.IsPartialIsometry := by
      rw [← ContinuousLinearMap.isPartialIsometry_adjoint_iff,
        ContinuousLinearMap.isPartialIsometry_iff_isStarProjection_adjoint_comp_self,
        ContinuousLinearMap.adjoint_adjoint, ← hPMeq]
      exact isStarProjection_starProjection
    have hrange : LinearMap.range Ψ.toLinearMap = M := by
      have h1 : Ψ.range.topologicalClosure.starProjection = M.starProjection := by
        rw [← hPI.comp_adjoint_eq_starProjection, ← hPMeq]
      have h2 := congrArg (fun T : _ →L[ℂ] _ ↦ LinearMap.range T.toLinearMap) h1
      rw [Submodule.range_starProjection, Submodule.range_starProjection,
        hPI.isClosed_range.submodule_topologicalClosure_eq] at h2
      exact h2
    exact ⟨D, inferInstance, inferInstance, inferInstance, Ψ, hPI, hrange, hΨ⟩
  · rintro ⟨D, _, _, _, Ψ, hPI, hrange, hΨ⟩
    refine (isJointInvariant_iff Wf M).mpr ⟨hrange ▸ hPI.isClosed_range, fun i _ hx ↦ ?_⟩
    rw [← hrange] at hx ⊢
    rcases hx with ⟨d, rfl⟩
    exact ⟨tensorModel bg hreg'.1 D i d, by
      simpa [Wf, ContinuousLinearMap.comp_apply] using ContinuousLinearMap.ext_iff.mp (hΨ i) d⟩

end Beurling


/-! ### Section 5: Corollary 2.5 — Row-Contractive Weighted Shifts -/

section Szego

variable {n : ℕ}

/-- Formal inverse of scaled geometric weights $b_\alpha = r^{|\alpha|}$. -/
theorem formalInv_scaled_szego (n : ℕ) (r : ℝ) (α : FreeMonoid (Fin n)) :
    formalInv (fun w : FreeMonoid (Fin n) ↦ r ^ w.toList.length) α =
      if α = 1 then 1 else if α.toList.length = 1 then -r else 0 := by
  let b : FreeMonoid (Fin n) → ℝ := fun w ↦ r ^ w.toList.length
  let a : FreeMonoid (Fin n) → ℝ :=
    fun w ↦ if w = 1 then 1 else if w.toList.length = 1 then -r else 0
  suffices h : ∀ γ, seriesMul a b γ = if γ = 1 then 1 else 0 from
    (formalInv_unique_left (by simp [b]) h α).symm
  intro γ; rw [seriesMul_def]
  cases hlen : γ.toList.length with
  | zero =>
    have h1 : γ = 1 := FreeMonoid.ext_iff.mpr (List.eq_nil_of_length_eq_zero hlen)
    subst h1; simp [a, b]
  | succ m =>
    have hne : γ ≠ 1 := fun h ↦ by simp [h] at hlen
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, Finset.sum_range_succ',
      Finset.sum_range_succ']
    have h0 : a (FreeMonoid.ofList (γ.toList.take 0)) *
        b (FreeMonoid.ofList (γ.toList.drop 0)) = r ^ (m + 1) := by simp [a, b, hlen]
    have h1 : a (FreeMonoid.ofList (γ.toList.take 1)) *
        b (FreeMonoid.ofList (γ.toList.drop 1)) = -r * r ^ m := by
      have ht : (FreeMonoid.ofList (γ.toList.take 1)).toList.length = 1 := by
        simp [List.length_take, hlen]
      have hne1 : FreeMonoid.ofList (γ.toList.take 1) ≠ 1 := fun h ↦ by rw [h] at ht; simp at ht
      dsimp [a, b]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne1,
        ite_eq_left_iff.mpr fun h ↦ absurd ht h]; simp [hlen]
    have hrest : ∑ x ∈ Finset.range m, a (FreeMonoid.ofList (γ.toList.take (x + 1 + 1))) *
        b (FreeMonoid.ofList (γ.toList.drop (x + 1 + 1))) = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by
        have hxlt : x + 2 ≤ γ.toList.length := by rw [Finset.mem_range] at hx; omega
        have ht : (FreeMonoid.ofList (γ.toList.take (x + 1 + 1))).toList.length = x + 2 := by
          simp [List.length_take_of_le hxlt]
        have hne1 : FreeMonoid.ofList (γ.toList.take (x + 1 + 1)) ≠ 1 := fun h ↦ by
          rw [h] at ht; simp at ht
        have hne2 : (FreeMonoid.ofList (γ.toList.take (x + 1 + 1))).toList.length ≠ 1 := by
          omega
        dsimp [a]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne1,
          ite_eq_right_iff.mpr fun h ↦ absurd h hne2, zero_mul]
    rw [h0, h1, hrest, pow_succ']; ring

/-- Scaled geometric weights $b_\alpha = d^{-|\alpha|}$ (`d > 0`) are regular. -/
theorem isRegular_scaled_szego (n : ℕ) {d : ℝ} (hd : 0 < d) :
    IsRegular (fun α : FreeMonoid (Fin n) ↦ d⁻¹ ^ α.toList.length) := by
  let bg : FreeMonoid (Fin n) → ℝ := fun α ↦ d⁻¹ ^ α.toList.length
  have hbg_inv : ∀ α, formalInv bg α =
      if α = 1 then 1 else if α.toList.length = 1 then -d⁻¹ else 0 :=
    formalInv_scaled_szego n d⁻¹
  refine (isRegular_iff bg).mpr ⟨(hasPositiveBoundedWeights_iff bg).mpr
    ⟨by simp [bg], fun α ↦ pow_pos (inv_pos.mpr hd) _, fun i ↦ ⟨d, by
      rintro _ ⟨α, rfl⟩
      dsimp only [bg]
      rw [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.length_append, List.length_singleton,
        add_comm, pow_succ, div_mul_eq_div_div, div_self (pow_pos (inv_pos.mpr hd) _).ne',
        one_div, inv_inv]⟩⟩,
    (isFreeHolomorphic_iff bg).mpr ⟨max (n : ℝ) 1 * d⁻¹, by positivity, fun k _ ↦ ?_⟩,
    fun α hα ↦ by
      rw [hbg_inv α, ite_eq_right_iff.mpr fun h ↦ absurd h hα]; split_ifs
      · exact neg_nonpos.mpr (inv_nonneg.mpr hd.le)
      · exact le_rfl,
    fun i ↦ by
      rw [hbg_inv _, ite_eq_right_iff.mpr fun h ↦ absurd h (FreeMonoid.of_ne_one i),
        ite_eq_left_iff.mpr fun h ↦ absurd (by simp) h]
      exact neg_lt_zero.mpr (inv_pos.mpr hd)⟩
  have hsum : ∑ α ∈ wordsOfLength n k, (bg α) ^ 2 = (n : ℝ) ^ k * (d⁻¹) ^ (2 * k) := by
    have hcongr : ∑ α ∈ wordsOfLength n k, (bg α) ^ 2 =
        ∑ _α ∈ wordsOfLength n k, (d⁻¹) ^ (2 * k) :=
      Finset.sum_congr rfl fun α hα ↦ by
        dsimp only [bg]; rw [mem_wordsOfLength_iff.mp hα, ← pow_mul, mul_comm]
    rw [hcongr, Finset.sum_const, card_wordsOfLength, nsmul_eq_mul]; norm_cast
  rw [hsum, mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (inv_nonneg.mpr hd.le) _)
  exact (pow_le_pow_left₀ (Nat.cast_nonneg n) (le_max_left _ _) k).trans
    (pow_le_pow_right₀ (le_max_right _ _) (by omega))

/-- Constant unit weights $b_\alpha = 1$, corresponding to the Szegő kernel
$g = (1 - \sum Z_i)^{-1}$. -/
def szegoWeights (n : ℕ) : FreeMonoid (Fin n) → ℝ := fun _ ↦ 1

theorem szegoWeights_apply (n : ℕ) (α : FreeMonoid (Fin n)) : szegoWeights n α = 1 := by rfl

theorem hasPositiveBoundedWeights_szegoWeights (n : ℕ) :
    HasPositiveBoundedWeights (szegoWeights n) :=
  (hasPositiveBoundedWeights_iff _).mpr ⟨rfl, fun _ ↦ zero_lt_one,
    fun _ ↦ ⟨1, by rintro _ ⟨_, rfl⟩; simp [szegoWeights]⟩⟩

theorem formalInv_szegoWeights (n : ℕ) (α : FreeMonoid (Fin n)) :
    formalInv (szegoWeights n) α =
      if α = 1 then 1 else if α.toList.length = 1 then -1 else 0 := by
  have h : szegoWeights n = fun w : FreeMonoid (Fin n) ↦ (1 : ℝ) ^ w.toList.length :=
    funext fun _ ↦ by simp [szegoWeights]
  rw [h]; exact formalInv_scaled_szego n 1 α

theorem isRegular_szegoWeights (n : ℕ) : IsRegular (szegoWeights n) := by
  have h : szegoWeights n = fun α : FreeMonoid (Fin n) ↦ (1 : ℝ)⁻¹ ^ α.toList.length :=
    funext fun _ ↦ by simp [szegoWeights]
  rw [h]; exact isRegular_scaled_szego n zero_lt_one

theorem weightedLeftCreation_szegoWeights (n : ℕ) (i : Fin n) :
    weightedLeftCreation (szegoWeights n) (hasPositiveBoundedWeights_szegoWeights n) i =
      leftCreation n i := by
  refine HilbertBasis.ext_inner_apply (fockHilbertBasis n) (fockHilbertBasis n) fun α β ↦ ?_
  simp [szegoWeights]

private theorem wordsOfLength_one (n : ℕ) :
    wordsOfLength n 1 = Finset.univ.image FreeMonoid.of := by
  ext α; simp only [mem_wordsOfLength_iff, Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨fun h ↦ ?_, by rintro ⟨i, rfl⟩; simp⟩
  cases hl : α.toList with
  | nil => simp [hl] at h
  | cons i rest =>
    rw [hl, List.length_cons] at h
    have hr : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
    exact ⟨i, FreeMonoid.ext_iff.mpr (by simp [hl, hr])⟩

private theorem regularPhi_scaled_szego {d : ℝ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : Fin n → (H →L[ℂ] H)) (Y : H →L[ℂ] H) :
    regularPhi (fun α : FreeMonoid (Fin n) ↦ d⁻¹ ^ α.toList.length) T Y =
      ∑ i : Fin n, ((d⁻¹ : ℝ) : ℂ) • (T i * Y * (T i)†) := by
  have hinv := formalInv_scaled_szego n d⁻¹
  refine regularPhi_eq_of_tendsto (tendsto_atTop_of_eventually_const (i₀ := 1) fun k hk ↦ ?_)
  congr 1; rw [regularPhiPartialSum_def]
  have h1mem : 1 ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨le_rfl, hk⟩
  rw [Finset.sum_eq_single 1]
  · rw [wordsOfLength_one, Finset.sum_image fun _ _ _ _ h ↦ FreeMonoid.of_injective h]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hinv (FreeMonoid.of i), ite_eq_right_iff.mpr fun h ↦ absurd h (FreeMonoid.of_ne_one i),
      ite_eq_left_iff.mpr fun h ↦ absurd (by simp) h, neg_neg, wordOp_of]
  · intro p hp hp1
    refine Finset.sum_eq_zero fun α hα ↦ ?_
    have hlen := mem_wordsOfLength_iff.mp hα
    have hpge : 1 ≤ p := (Finset.mem_Icc.mp hp).1
    have hne : α ≠ 1 := fun h ↦ by simp [h] at hlen; omega
    rw [hinv α, ite_eq_right_iff.mpr fun h ↦ absurd h hne,
      ite_eq_right_iff.mpr fun h ↦ absurd (hlen.symm.trans h) hp1, neg_zero, Complex.ofReal_zero,
      zero_smul]
  · exact fun h ↦ absurd h1mem h

theorem isPureTuple_weightedLeftCreation_of_scaled_szego {bf : FreeMonoid (Fin n) → ℝ}
    (hbf : HasPositiveBoundedWeights bf) {d : ℝ} (hd : 0 < d)
    (hstep : ∀ i α, bf α / bf (FreeMonoid.of i * α) ≤ d) :
    IsPureTuple (fun α : FreeMonoid (Fin n) ↦ d⁻¹ ^ α.toList.length)
      (weightedLeftCreation bf hbf) := by
  let bg : FreeMonoid (Fin n) → ℝ := fun α ↦ d⁻¹ ^ α.toList.length
  have hbg_inv : ∀ α, formalInv bg α =
      if α = 1 then 1 else if α.toList.length = 1 then -d⁻¹ else 0 :=
    formalInv_scaled_szego n d⁻¹
  have hbg_reg : IsRegular bg := isRegular_scaled_szego n hd
  let Wf := weightedLeftCreation bf hbf
  have hrow : ∀ x : FullFockSpace n, ∑ i : Fin n, d⁻¹ * ‖(Wf i).adjoint x‖ ^ 2 ≤ ‖x‖ ^ 2 :=
    fun x ↦ by
      have h1 : ∀ i : Fin n, d⁻¹ * ‖(Wf i).adjoint x‖ ^ 2 ≤ ‖(leftCreation n i).adjoint x‖ ^ 2 :=
        fun i ↦ by
          have hDi : ‖weightDiag bf hbf i‖ ≤ Real.sqrt d :=
            (weightDiag_norm_le bf hbf i).trans <| Real.sqrt_le_sqrt <|
              csSup_le ⟨bf 1 / bf (FreeMonoid.of i * 1), 1, rfl⟩ <| by
                rintro _ ⟨α, rfl⟩; exact hstep i α
          have hadj : (Wf i).adjoint x = weightDiag bf hbf i ((leftCreation n i).adjoint x) := by
            change (weightedLeftCreation bf hbf i).adjoint x = _
            rw [weightedLeftCreation_def, ContinuousLinearMap.adjoint_comp,
              ContinuousLinearMap.comp_apply,
              ContinuousLinearMap.isSelfAdjoint_iff'.mp (weightDiag_selfAdjoint bf hbf i)]
          rw [hadj]
          have hnorm := ((weightDiag bf hbf i).le_opNorm ((leftCreation n i).adjoint x)).trans
            (mul_le_mul_of_nonneg_right hDi (norm_nonneg _))
          have hsq := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg d)
            (norm_nonneg _))).mpr hnorm
          rw [mul_pow, Real.sq_sqrt hd.le] at hsq
          have := mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr hd.le)
          rwa [← mul_assoc, inv_mul_cancel₀ hd.ne', one_mul] at this
      refine (Finset.sum_le_sum fun i _ ↦ h1 i).trans ?_
      have horth : ∀ i j : Fin n, i ≠ j →
          ⟪leftCreation n i ((leftCreation n i).adjoint x),
            leftCreation n j ((leftCreation n j).adjoint x)⟫_ℂ = 0 := fun i j hij ↦ by
        rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.comp_apply,
          leftCreation_adjoint_comp_of_ne n hij.symm, zero_apply, inner_zero_left]
      have hsum_sq : ∑ i : Fin n, ‖(leftCreation n i).adjoint x‖ ^ 2 =
          ‖∑ i : Fin n, leftCreation n i ((leftCreation n i).adjoint x)‖ ^ 2 := by
        rw [← re_inner_self_sq, sum_inner, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [inner_sum, Finset.sum_eq_single i (fun j _ hji ↦ horth i j hji.symm)
          (fun hi ↦ absurd (Finset.mem_univ i) hi), re_inner_self_sq,
          (leftCreation_isometry n i).norm_map_of_map_zero (map_zero _)]
      have hproj : ⟪x, ∑ i : Fin n, leftCreation n i ((leftCreation n i).adjoint x)⟫_ℂ =
          (∑ i : Fin n, ‖(leftCreation n i).adjoint x‖ ^ 2 : ℝ) := by
        rw [inner_sum]; push_cast
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← ContinuousLinearMap.adjoint_inner_left, inner_self_eq_norm_sq_to_K]; norm_cast
      have hcs : ∑ i : Fin n, ‖(leftCreation n i).adjoint x‖ ^ 2 ≤
          ‖x‖ * ‖∑ i : Fin n, leftCreation n i ((leftCreation n i).adjoint x)‖ := by
        have := (Complex.re_le_norm _).trans (norm_inner_le_norm x
          (∑ i : Fin n, leftCreation n i ((leftCreation n i).adjoint x)))
        rwa [hproj, Complex.ofReal_re] at this
      rw [hsum_sq] at hcs ⊢
      nlinarith [norm_nonneg (∑ i : Fin n, leftCreation n i ((leftCreation n i).adjoint x)),
        norm_nonneg x]
  have hbound : ∀ (x : FullFockSpace n) (s : Finset (FreeMonoid (Fin n))),
      ∑ α ∈ s.filter (· ≠ 1), (-formalInv bg α) * ‖(wordOp Wf α).adjoint x‖ ^ 2 ≤ ‖x‖ ^ 2 :=
    fun x s ↦ by
      have hsub : ∑ α ∈ s.filter (· ≠ 1), (-formalInv bg α) * ‖(wordOp Wf α).adjoint x‖ ^ 2 ≤
          ∑ α ∈ wordsOfLength n 1, d⁻¹ * ‖(wordOp Wf α).adjoint x‖ ^ 2 := by
        have h1 : ∑ α ∈ s.filter (· ≠ 1), (-formalInv bg α) * ‖(wordOp Wf α).adjoint x‖ ^ 2 =
            ∑ α ∈ (s.filter (· ≠ 1)).filter (fun α ↦ α.toList.length = 1),
              d⁻¹ * ‖(wordOp Wf α).adjoint x‖ ^ 2 := by
          conv_rhs => rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun α hα ↦ ?_
          rw [hbg_inv α, ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_filter.mp hα).2]
          split_ifs <;> simp
        rw [h1]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun α hα ↦ mem_wordsOfLength_iff.mpr
          (Finset.mem_filter.mp hα).2) (fun _ _ _ ↦ mul_nonneg (inv_nonneg.mpr hd.le) (sq_nonneg _))
      refine hsub.trans ?_
      rw [wordsOfLength_one, Finset.sum_image fun _ _ _ _ h ↦ FreeMonoid.of_injective h]
      simpa only [wordOp_of] using hrow x
  have hdom : InNoncommDomain bg Wf := inNoncommDomain_of_regular_sum_le hbg_reg hbound
  rw [isPureTuple_iff_tendsto_regularPhi_pow_one hbg_reg hdom]
  have hdense : Dense (Submodule.span ℂ (Set.range (fockBasisVec n)) : Set (FullFockSpace n)) := by
    have hrange : Set.range (fockHilbertBasis n) = Set.range (fockBasisVec n) := by ext y; simp
    rw [← hrange]
    exact Submodule.dense_iff_topologicalClosure_eq_top.mpr (fockHilbertBasis n).dense_span
  have hbasis : ∀ (k : ℕ) (γ : FreeMonoid (Fin n)), γ.toList.length < k →
      (regularPhi bg Wf)^[k] 1 (fockBasisVec n γ) = 0 := fun k ↦ by
    induction k with
    | zero => intro γ h; exact absurd h (Nat.not_lt_zero _)
    | succ k ih =>
      intro γ hlt
      rw [Function.iterate_succ_apply', regularPhi_scaled_szego, sum_apply]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [smul_apply, mul_apply_eq_comp, mul_apply_eq_comp]
      cases hγ : γ.toList with
      | nil =>
        have h1 : γ = 1 := FreeMonoid.ext_iff.mpr hγ
        subst h1; rw [weightedLeftCreation_adjoint_apply_one, map_zero, map_zero, smul_zero]
      | cons j rest =>
        let β : FreeMonoid (Fin n) := FreeMonoid.ofList rest
        have hγeq : γ = FreeMonoid.of j * β := FreeMonoid.ext_iff.mpr (by simp [β, hγ])
        rw [hγeq]
        by_cases hij : i = j
        · subst hij
          rw [weightedLeftCreation_adjoint_apply_basis, map_smul,
            ih β (by simp [β, hγ] at hlt ⊢; omega), smul_zero, map_zero, smul_zero]
        · rw [weightedLeftCreation_adjoint_apply_basis_of_ne bf hbf hij, map_zero, map_zero,
            smul_zero]
  refine fun x ↦ tendsto_apply_zero_of_dense_norm_le hdense
    (fun k ↦ (regularPhi_iterate_one_bounds hbg_reg hbound k).2.2) (fun u hu ↦ ?_) x
  refine Submodule.span_induction (fun _ ⟨γ, hγ⟩ ↦ ?_) (by simp)
    (fun a b _ _ ha hb ↦ by simpa only [map_add, add_zero] using ha.add hb)
    (fun c a _ ha ↦ by simpa only [map_smul, smul_zero] using ha.const_smul c) hu
  subst hγ
  exact tendsto_atTop_of_eventually_const (i₀ := γ.toList.length + 1) fun k hk ↦
    hbasis k γ (by omega)

/-- **Corollary 2.5** (`\label{inv}`, `main.tex:765-794`):
if $f$ is admissible with $b_\alpha / b_{g_i \alpha} \le 1$ for all $i, \alpha$, then a subspace
$\mathcal{M} \subseteq F^2(H_n) \widehat{\otimes} \mathcal{K}$ is jointly invariant under
$\mathbf{W}^{(f)} \otimes I_{\mathcal{K}}$ if and only if $\mathcal{M}$ is the range of a
partial isometry $\Psi : F^2(H_n) \widehat{\otimes} \mathcal{D} \to F^2(H_n) \widehat{\otimes}
\mathcal{K}$ intertwining $\mathbf{S} \otimes I_{\mathcal{D}}$ with
$\mathbf{W}^{(f)} \otimes I_{\mathcal{K}}$. -/
theorem corollary_inv_subspace_row_contraction {bf : FreeMonoid (Fin n) → ℝ}
    (hf : IsAdmissible bf) (hstep : ∀ (i : Fin n) (α : FreeMonoid (Fin n)),
      bf α / bf (FreeMonoid.of i * α) ≤ 1)
    {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (M : Submodule ℂ (HilbertTensor ℂ (FullFockSpace n) K)) :
    IsJointInvariant (tensorModel bf hf.hasPositiveBoundedWeights K) M ↔
      ∃ (D : Type u) (_ : NormedAddCommGroup D) (_ : InnerProductSpace ℂ D) (_ : CompleteSpace D)
        (Ψ : HilbertTensor ℂ (FullFockSpace n) D →L[ℂ] HilbertTensor ℂ (FullFockSpace n) K),
        Ψ.IsPartialIsometry ∧ LinearMap.range Ψ.toLinearMap = M ∧
        ∀ i : Fin n, Ψ ∘L HilbertTensor.mapL (leftCreation n i) (.id ℂ D) =
          tensorModel bf hf.hasPositiveBoundedWeights K i ∘L Ψ := by
  have hreg := isRegular_szegoWeights n
  have hpure : IsPureTuple (szegoWeights n)
      (weightedLeftCreation bf hf.hasPositiveBoundedWeights) := by
    have h := isPureTuple_weightedLeftCreation_of_scaled_szego hf.hasPositiveBoundedWeights
      zero_lt_one hstep
    have heq : (fun α : FreeMonoid (Fin n) ↦ (1 : ℝ)⁻¹ ^ α.toList.length) = szegoWeights n :=
      funext fun _ ↦ by simp [szegoWeights]
    rwa [heq] at h
  have hsub : PureDomainSubset.{0} bf (szegoWeights n) :=
    ((theorem_domain_inclusion_tfae hf hreg.isAdmissible hf.hasPositiveBoundedWeights
      (hasPositiveBoundedWeights_szegoWeights n)).out 1 2).mpr hpure
  rw [theorem_inv_subspace_beurling hf hreg hsub M]
  refine exists_congr fun D ↦ exists_congr fun _ ↦ exists_congr fun _ ↦ exists_congr fun _ ↦
    exists_congr fun Ψ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
      forall_congr' fun i ↦ ?_
  change Ψ ∘L HilbertTensor.mapL (weightedLeftCreation (szegoWeights n)
      (hasPositiveBoundedWeights_szegoWeights n) i) (.id ℂ D) = _ ↔ _
  rw [weightedLeftCreation_szegoWeights]

end Szego

end Papers.arxiv_2404_09073
