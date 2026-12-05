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

public import Papers.arxiv_2404_09073.Uniqueness
public import Papers.arxiv_2404_09073.ModelCStar

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.SetTheory.Cardinal.Order
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Basic

/-!
# Minimal Dilations for Pure $n$-Tuples and Dilation Index

Minimal model dilations, dilation index $d_T$, equivalence criteria for minimality,
defect-dimension bounds and equality, reduction of non-minimal dilations, unitary equivalence via
canonical dilations, uniqueness of minimal dilations via Stinespring's uniqueness argument and
irreducibility of $C^*(\mathbf{W})$, and classification of pure $n$-tuples of dilation index $1$,
from Section 3 of Gelu Popescu,
*Noncommutative domains, universal operator models, and operator algebras, II*
(`arXiv:2404.09073v1`), verified under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2404_09073

open Filter Topology ContinuousLinearMap HilbertTensor
open scoped InnerProductSpace InnerProduct ComplexConjugate ComplexOrder

universe u v w

/-! ### Helper Lemmas -/

section Helpers

private theorem isPositive_adjoint_conj' {H : Type u} {K : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {Δ : K →L[ℂ] K} (hΔ : 0 ≤ Δ) (V : H →L[ℂ] K) : 0 ≤ V† ∘L Δ ∘L V := by
  rw [nonneg_iff_isPositive] at hΔ ⊢; rw [isPositive_def']
  refine ⟨by rw [isSelfAdjoint_iff', adjoint_comp, adjoint_comp, adjoint_adjoint,
      isSelfAdjoint_iff'.mp hΔ.isSelfAdjoint, comp_assoc], fun x ↦ ?_⟩
  change 0 ≤ RCLike.re ⟪(V† ∘L Δ ∘L V) x, x⟫_ℂ
  rw [comp_apply, comp_apply, adjoint_inner_left]; exact hΔ.re_inner_nonneg_left (V x)

private theorem orthogonal_topologicalClosure_eq {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (K : Submodule ℂ H) :
    K.topologicalClosureᗮ = Kᗮ :=
  le_antisymm (Submodule.orthogonal_le fun _ hx ↦ Submodule.le_topologicalClosure K hx)
    fun y hy _ hu ↦ Submodule.mem_orthogonal_singleton_iff_inner_left.mp <|
      (Submodule.topologicalClosure_minimal K
        (fun v hv ↦ Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (hy v hv))
        (Submodule.span ℂ {y}).isClosed_orthogonal) hu

private theorem closed_range_adjoint_comp_self {H : Type u} {G : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G] (A : H →L[ℂ] G) :
    (LinearMap.range (A.adjoint ∘L A).toLinearMap).topologicalClosure =
      (LinearMap.range A.adjoint.toLinearMap).topologicalClosure := by
  refine le_antisymm
    (Submodule.topologicalClosure_mono (by rintro _ ⟨x, rfl⟩; exact ⟨A x, rfl⟩)) ?_
  rw [← Submodule.orthogonal_orthogonal_eq_closure (LinearMap.range (A.adjoint ∘L A).toLinearMap),
    ← Submodule.orthogonal_orthogonal_eq_closure (LinearMap.range A.adjoint.toLinearMap)]
  refine Submodule.orthogonal_le fun w hw ↦ ?_
  rw [Submodule.mem_orthogonal] at hw ⊢
  have hAw : A w = 0 := inner_self_eq_zero.mp <| by
    have := hw ((A.adjoint ∘L A) w) ⟨w, rfl⟩; rwa [comp_apply, adjoint_inner_left] at this
  rintro _ ⟨g, rfl⟩; change ⟪A.adjoint g, w⟫_ℂ = 0
  rw [adjoint_inner_left, hAw, inner_zero_right]

private theorem hilbertDim_range_adjoint_eq_range {H : Type u} {G : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G] (A : H →L[ℂ] G) :
    have := (Submodule.isClosed_topologicalClosure
      (LinearMap.range A.adjoint.toLinearMap)).completeSpace_coe
    have := (Submodule.isClosed_topologicalClosure
      (LinearMap.range A.toLinearMap)).completeSpace_coe
    Cardinal.lift.{v} (hilbertDim (LinearMap.range A.adjoint.toLinearMap).topologicalClosure) =
      Cardinal.lift.{u} (hilbertDim (LinearMap.range A.toLinearMap).topologicalClosure) := by
  set D := (LinearMap.range A.adjoint.toLinearMap).topologicalClosure
  set R := (LinearMap.range A.toLinearMap).topologicalClosure
  have := (Submodule.isClosed_topologicalClosure
    (LinearMap.range A.adjoint.toLinearMap)).completeSpace_coe
  have := (Submodule.isClosed_topologicalClosure
    (LinearMap.range A.toLinearMap)).completeSpace_coe
  let f : D →L[ℂ] R := (A ∘L D.subtypeL).codRestrict R fun x ↦
    Submodule.le_topologicalClosure _ ⟨x.1, rfl⟩
  let g : R →L[ℂ] D := (A.adjoint ∘L R.subtypeL).codRestrict D fun y ↦
    Submodule.le_topologicalClosure _ ⟨y.1, rfl⟩
  have hf_inj : Function.Injective f := (injective_iff_map_eq_zero f).mpr fun x hx ↦ by
    have hAx : A x.1 = 0 := congrArg Subtype.val hx
    have horth : x.1 ∈ Dᗮ := by
      rw [orthogonal_topologicalClosure_eq]; rintro _ ⟨y, rfl⟩
      change ⟪A.adjoint y, x.1⟫_ℂ = 0; rw [adjoint_inner_left, hAx, inner_zero_right]
    exact Subtype.ext (inner_self_eq_zero.mp (horth x.1 x.2))
  have hg_inj : Function.Injective g := (injective_iff_map_eq_zero g).mpr fun y hy ↦ by
    have hAy : A.adjoint y.1 = 0 := congrArg Subtype.val hy
    have horth : y.1 ∈ Rᗮ := by
      rw [orthogonal_topologicalClosure_eq]; rintro _ ⟨x, rfl⟩
      change ⟪A x, y.1⟫_ℂ = 0; rw [← adjoint_inner_right, hAy, inner_zero_right]
    exact Subtype.ext (inner_self_eq_zero.mp (horth y.1 y.2))
  exact le_antisymm (hilbertDim_le_of_injective_clm f hf_inj)
    (hilbertDim_le_of_injective_clm g hg_inj)

private theorem hilbertDim_eq_finrank_of_finiteDimensional (G : Type u)
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G] [FiniteDimensional ℂ G] :
    hilbertDim G = (Module.finrank ℂ G : Cardinal.{u}) := by
  let b : HilbertBasis (ULift.{u} (Fin (Module.finrank ℂ G))) ℂ G :=
    ((stdOrthonormalBasis ℂ G).reindex Equiv.ulift.symm).toHilbertBasis
  rw [← cardinal_eq_hilbertDim b, Cardinal.mk_uLift, Cardinal.mk_fin]; simp

private theorem finiteDimensional_of_hilbertDim_lt_aleph0 {G : Type u}
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    (hG : hilbertDim G < Cardinal.aleph0) : FiniteDimensional ℂ G := by
  let ι := (exists_hilbertBasis ℂ G).choose
  let b : HilbertBasis ι ℂ G := (exists_hilbertBasis ℂ G).choose_spec.choose
  have hfin : Finite ι := Cardinal.lt_aleph0_iff_finite.mp (by rwa [← hilbertDim_def])
  have : Fintype ι := Fintype.ofFinite ι
  exact Module.Finite.of_basis b.toOrthonormalBasis.toBasis

private theorem hilbertDim_complex : hilbertDim ℂ = 1 := by
  rw [hilbertDim_eq_finrank_of_finiteDimensional ℂ, Module.finrank_self, Nat.cast_one]

private theorem hilbertDim_eq_zero_iff_subsingleton (G : Type u)
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G] :
    hilbertDim G = 0 ↔ Subsingleton G := by
  refine ⟨fun h0 ↦ ?_, fun _ ↦ ?_⟩
  · have : FiniteDimensional ℂ G :=
      finiteDimensional_of_hilbertDim_lt_aleph0 (h0 ▸ Cardinal.aleph0_pos)
    rw [hilbertDim_eq_finrank_of_finiteDimensional G] at h0
    exact Module.finrank_zero_iff.mp (by exact_mod_cast h0 : Module.finrank ℂ G = 0)
  · let ι := (exists_hilbertBasis ℂ G).choose
    let b : HilbertBasis ι ℂ G := (exists_hilbertBasis ℂ G).choose_spec.choose
    rw [hilbertDim_def, Cardinal.mk_eq_zero_iff]
    exact ⟨fun i ↦ by
      have h1 := b.orthonormal.1 i
      rw [Subsingleton.elim (b i) 0, norm_zero] at h1; exact zero_ne_one h1⟩

private theorem exists_linearIsometryEquiv_complex_of_hilbertDim_eq_one {D : Type u}
    [NormedAddCommGroup D] [InnerProductSpace ℂ D] [CompleteSpace D] (hD : hilbertDim D = 1) :
    Nonempty (D ≃ₗᵢ[ℂ] ℂ) := by
  have : FiniteDimensional ℂ D :=
    finiteDimensional_of_hilbertDim_lt_aleph0 (hD ▸ Cardinal.one_lt_aleph0)
  rw [hilbertDim_eq_finrank_of_finiteDimensional D] at hD
  let b : OrthonormalBasis (Fin 1) ℂ D :=
    (stdOrthonormalBasis ℂ D).reindex (finCongr (by exact_mod_cast hD : Module.finrank ℂ D = 1))
  let u : D := b 0
  have hu : ‖u‖ = 1 := b.orthonormal.1 0
  refine ⟨{ toFun := fun d ↦ ⟪u, d⟫_ℂ, invFun := fun c ↦ c • u
            map_add' := fun _ _ ↦ inner_add_right _ _ _
            map_smul' := fun _ _ ↦ inner_smul_right _ _ _
            left_inv := fun d ↦ by simpa [u, Fin.sum_univ_one] using b.sum_repr' d
            right_inv := fun c ↦ by
              dsimp only; rw [inner_smul_right, inner_self_eq_norm_sq_to_K, hu]; simp
            norm_map' := fun d ↦ by
              change ‖⟪u, d⟫_ℂ‖ = ‖d‖
              have hd : ⟪u, d⟫_ℂ • u = d := by simpa [u, Fin.sum_univ_one] using b.sum_repr' d
              conv_rhs => rw [← hd]
              rw [norm_smul, hu, mul_one] }⟩

private theorem ext_inner_fockBasisVec_tmul' {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {u v : HilbertTensor ℂ (FullFockSpace n) E}
    (h : ∀ (α : FreeMonoid (Fin n)) (d : E),
      ⟪tmul ℂ (fockBasisVec n α) d, u⟫_ℂ = ⟪tmul ℂ (fockBasisVec n α) d, v⟫_ℂ) : u = v := by
  refine ext_inner_tmul_right fun x d ↦ ?_
  let fu : FullFockSpace n →L[ℂ] ℂ := (innerSL ℂ u).comp (tmulLeft ℂ d)
  let fv : FullFockSpace n →L[ℂ] ℂ := (innerSL ℂ v).comp (tmulLeft ℂ d)
  have hEq : fu x = fv x :=
    (fu.hasSum ((fockHilbertBasis n).hasSum_repr x)).unique
      ((fv.hasSum ((fockHilbertBasis n).hasSum_repr x)).congr_fun fun α ↦ by
        simp only [fu, fv, map_smul, comp_apply, tmulLeft_apply, innerSL_apply_apply,
          fockHilbertBasis_apply]
        congr 1; rw [← inner_conj_symm u, ← inner_conj_symm v, h α d])
  simpa only [fu, fv, comp_apply, tmulLeft_apply, innerSL_apply_apply] using hEq

private theorem mapL_vacProj_eq_vacSlice_adjoint_comp {n : ℕ} (G : Type v)
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G] :
    mapL (vacProj n) (.id ℂ G) = (vacSlice n G).adjoint ∘L vacSlice n G := by
  ext z; rw [comp_apply, vacSlice_adjoint, tmulRight_apply, mapL_vacProj_id_apply]

end Helpers

/-! ### Definition 3.1: Model Dilations, Minimality, and Dilation Index -/

section DilationDefinitions

variable {n : ℕ} {H : Type u} {G : Type v}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [NormedAddCommGroup G] [InnerProductSpace ℂ G]

/-- An isometric embedding $V : \mathcal{H} \to F^2(H_n) \mathbin{\widehat{\otimes}} \mathcal{G}$
implements a model dilation (coextension) $(W_1 \otimes I_{\mathcal{G}}, \dots,
W_n \otimes I_{\mathcal{G}})$ of $T$ if $V T_i^* = (W_i^* \otimes I_{\mathcal{G}}) V$ for every
$i \in \mathrm{Fin}\, n$ (Definition 3.1). -/
def IsModelDilation (b : FreeMonoid (Fin n) → ℝ) (hb : HasPositiveBoundedWeights b)
    (T : Fin n → (H →L[ℂ] H)) (V : H →ₗᵢ[ℂ] HilbertTensor ℂ (FullFockSpace n) G) : Prop :=
  ∀ i : Fin n, V.toContinuousLinearMap ∘L (T i).adjoint =
    mapL (weightedLeftCreation b hb i).adjoint (.id ℂ G) ∘L V.toContinuousLinearMap

/-- Definitional unfolding of `IsModelDilation`. -/
@[simp] theorem isModelDilation_iff (b : FreeMonoid (Fin n) → ℝ) (hb : HasPositiveBoundedWeights b)
    (T : Fin n → (H →L[ℂ] H)) (V : H →ₗᵢ[ℂ] HilbertTensor ℂ (FullFockSpace n) G) :
    IsModelDilation b hb T V ↔ ∀ i : Fin n, V.toContinuousLinearMap ∘L (T i).adjoint =
      mapL (weightedLeftCreation b hb i).adjoint (.id ℂ G) ∘L V.toContinuousLinearMap := Iff.rfl

/-- A model dilation $V : \mathcal{H} \to F^2(H_n) \mathbin{\widehat{\otimes}} \mathcal{G}$ of
$T$ is minimal if $\overline{\mathrm{span}}\{(W_\alpha \otimes I_{\mathcal{G}}) V\mathcal{H} :
\alpha \in \mathbb{F}_n^+\} = F^2(H_n) \mathbin{\widehat{\otimes}} \mathcal{G}$
(Definition 3.1). -/
def IsMinimalDilation (b : FreeMonoid (Fin n) → ℝ) (hb : HasPositiveBoundedWeights b)
    (T : Fin n → (H →L[ℂ] H)) (V : H →ₗᵢ[ℂ] HilbertTensor ℂ (FullFockSpace n) G) : Prop :=
  IsModelDilation b hb T V ∧ cyclicSpan b hb G (LinearMap.range V.toLinearMap) = ⊤

/-- Definitional unfolding of `IsMinimalDilation`. -/
@[simp] theorem isMinimalDilation_iff (b : FreeMonoid (Fin n) → ℝ)
    (hb : HasPositiveBoundedWeights b) (T : Fin n → (H →L[ℂ] H))
    (V : H →ₗᵢ[ℂ] HilbertTensor ℂ (FullFockSpace n) G) :
    IsMinimalDilation b hb T V ↔
      IsModelDilation b hb T V ∧ cyclicSpan b hb G (LinearMap.range V.toLinearMap) = ⊤ := Iff.rfl

/-- The range of a model dilation is a closed jointly co-invariant subspace for
$\mathbf{W} \otimes I_{\mathcal{G}}$. -/
theorem IsModelDilation.isJointCoinvariant_range {b : FreeMonoid (Fin n) → ℝ}
    {hb : HasPositiveBoundedWeights b} {T : Fin n → (H →L[ℂ] H)}
    {V : H →ₗᵢ[ℂ] HilbertTensor ℂ (FullFockSpace n) G} (hV : IsModelDilation b hb T V) :
    IsJointCoinvariant (tensorModel b hb G) (LinearMap.range V.toLinearMap) :=
  isJointCoinvariant_range_of_isometry_intertwine V fun i ↦ by
    rw [adjoint_mapL_id_right]; exact hV i

/-- Any tuple admitting a model dilation for an admissible $g$ is pure. -/
theorem IsModelDilation.isPureTuple {b : FreeMonoid (Fin n) → ℝ}
    {hb : HasPositiveBoundedWeights b} (hadm : IsAdmissible b) {T : Fin n → (H →L[ℂ] H)}
    {V : H →ₗᵢ[ℂ] HilbertTensor ℂ (FullFockSpace n) G} (hV : IsModelDilation b hb T V) :
    IsPureTuple b T :=
  isPureTuple_of_isometry_intertwine b hb T V hV hadm

/-- Defect operator formula for a tuple with a model dilation. -/
theorem IsModelDilation.defectOp_eq {b : FreeMonoid (Fin n) → ℝ}
    {hb : HasPositiveBoundedWeights b} (hadm : IsAdmissible b) {T : Fin n → (H →L[ℂ] H)}
    {V : H →ₗᵢ[ℂ] HilbertTensor ℂ (FullFockSpace n) G} (hV : IsModelDilation b hb T V) :
    defectOp b T = V.toContinuousLinearMap.adjoint ∘L mapL (vacProj n) (.id ℂ G) ∘L
      V.toContinuousLinearMap :=
  defectOp_of_isometry_intertwine b hb T V hV hadm

/-- The canonical inclusion of a jointly co-invariant closed subspace $M \subseteq
F^2(H_n) \mathbin{\widehat{\otimes}} \mathcal{G}$ is a model dilation of its compression. -/
theorem isModelDilation_coinvCompression_subtype (b : FreeMonoid (Fin n) → ℝ)
    (hb : HasPositiveBoundedWeights b) {M : Submodule ℂ (HilbertTensor ℂ (FullFockSpace n) G)}
    [CompleteSpace M] (hM : IsJointCoinvariant (tensorModel b hb G) M) :
    IsModelDilation b hb (coinvCompression (tensorModel b hb G) M) M.subtypeₗᵢ := fun i ↦ by
  ext x
  have h := coinvCompression_adjoint_eq_restrict (tensorModel b hb G) hM i x
  change ((coinvCompression (tensorModel b hb G) M i).adjoint x : _) =
    mapL (weightedLeftCreation b hb i).adjoint (.id ℂ G) (x : _)
  rwa [← adjoint_mapL_id_right]

/-- The dilation index $d_T$ of an $n$-tuple $T$: the minimum Hilbert dimension of a Hilbert space
$\mathcal{G}$ (in the same universe as $\mathcal{H}$) admitting a model dilation
$\mathbf{W} \otimes I_{\mathcal{G}}$ of $T$ (Definition 3.1). -/
noncomputable def dilationIndex (b : FreeMonoid (Fin n) → ℝ) (hb : HasPositiveBoundedWeights b)
    (T : Fin n → (H →L[ℂ] H)) : Cardinal.{u} :=
  sInf {c : Cardinal.{u} |
    ∃ (G' : Type u) (_ : NormedAddCommGroup G') (_ : InnerProductSpace ℂ G') (_ : CompleteSpace G')
      (V : H →ₗᵢ[ℂ] HilbertTensor ℂ (FullFockSpace n) G'),
      IsModelDilation b hb T V ∧ hilbertDim G' = c}

/-- Definitional unfolding of `dilationIndex`. -/
theorem dilationIndex_def (b : FreeMonoid (Fin n) → ℝ) (hb : HasPositiveBoundedWeights b)
    (T : Fin n → (H →L[ℂ] H)) :
    dilationIndex b hb T = sInf {c : Cardinal.{u} |
      ∃ (G' : Type u) (_ : NormedAddCommGroup G') (_ : InnerProductSpace ℂ G')
        (_ : CompleteSpace G') (V : H →ₗᵢ[ℂ] HilbertTensor ℂ (FullFockSpace n) G'),
        IsModelDilation b hb T V ∧ hilbertDim G' = c} := by rfl

/-- The dilation index $d_T$ is bounded above by $\dim \mathcal{G}$ for every model dilation
on $\mathcal{G}$ in the same universe as $\mathcal{H}$. -/
theorem dilationIndex_le_hilbertDim {G' : Type u} [NormedAddCommGroup G'] [InnerProductSpace ℂ G']
    [CompleteSpace G'] {b : FreeMonoid (Fin n) → ℝ} {hb : HasPositiveBoundedWeights b}
    {T : Fin n → (H →L[ℂ] H)} {V : H →ₗᵢ[ℂ] HilbertTensor ℂ (FullFockSpace n) G'}
    (hV : IsModelDilation b hb T V) : dilationIndex b hb T ≤ hilbertDim G' :=
  csInf_le (OrderBot.bddBelow _) ⟨G', inferInstance, inferInstance, inferInstance, V, hV, rfl⟩

end DilationDefinitions

/-! ### Proposition 3.2: Equivalent Conditions for Minimality -/

section MinimalEquiv

variable {n : ℕ} {G : Type u} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

/-- A vector $x \in \mathcal{G}$ is orthogonal to the vacuum-slice range $\overline{(P_{\mathbb{C}
e_1} \otimes I_{\mathcal{G}}) M}$ if and only if $e_1 \otimes x \in M^\perp$. -/
theorem mem_orthogonal_vacSliceRange_iff (M : Submodule ℂ (HilbertTensor ℂ (FullFockSpace n) G))
    (x : G) : x ∈ (vacSliceRange n G M)ᗮ ↔ tmul ℂ (fockVac n) x ∈ Mᗮ := by
  rw [vacSliceRange_def, orthogonal_topologicalClosure_eq, Submodule.mem_orthogonal,
    Submodule.mem_orthogonal]
  constructor
  · intro hx m hm
    have h0 := hx (vacSlice n G m) ⟨m, hm, rfl⟩
    rwa [← adjoint_inner_right, vacSlice_adjoint, tmulRight_apply] at h0
  · rintro hx _ ⟨m, hm, rfl⟩; change ⟪vacSlice n G m, x⟫_ℂ = 0
    rw [← adjoint_inner_right, vacSlice_adjoint, tmulRight_apply]; exact hx m hm

/-- Proposition 3.2: Four-way equivalence of minimality criteria for a closed
jointly co-invariant subspace $M \subseteq F^2(H_n) \mathbin{\widehat{\otimes}} \mathcal{G}$
under $\mathbf{W} \otimes I_{\mathcal{G}}$. -/
theorem proposition_minimal_tfae {b : FreeMonoid (Fin n) → ℝ} {hb : HasPositiveBoundedWeights b}
    (hadm : IsAdmissible b) {M : Submodule ℂ (HilbertTensor ℂ (FullFockSpace n) G)}
    (hM : IsJointCoinvariant (tensorModel b hb G) M) :
    List.TFAE
      [ cyclicSpan b hb G M = ⊤,
        ∀ N : Submodule ℂ G, IsClosed (N : Set G) → N < ⊤ → ¬ M ≤ fockTensorSubspace n G N,
        vacSliceRange n G M = ⊤,
        ∀ x : G, tmul ℂ (fockVac n) x ∈ Mᗮ → x = 0 ] := by
  tfae_have 1 ↔ 3 := by
    rw [proposition_cyclic_span_eq b hb G hadm hM,
      fockTensorSubspace_eq_top_iff n G (isClosed_vacSliceRange n G M)]
  tfae_have 3 → 2 := fun htop N hN hNlt hle ↦ by
    have hsub : vacSliceRange n G M ≤ N := by
      rw [vacSliceRange_def]; refine Submodule.topologicalClosure_minimal _ ?_ hN
      rintro _ ⟨m, hm, rfl⟩; change vacSlice n G m ∈ N; rw [vacSlice_def]
      exact (mem_fockTensorSubspace_iff_forall_coord n G hN).mp (hle hm) 1
    exact hNlt.ne (eq_top_iff.mpr (htop ▸ hsub))
  tfae_have 2 → 3 := fun hno ↦ by
    by_contra hne
    exact hno (vacSliceRange n G M) (isClosed_vacSliceRange n G M) (lt_top_iff_ne_top.mpr hne)
      ((le_cyclicSpan b hb G M).trans (proposition_cyclic_span_eq b hb G hadm hM).le)
  tfae_have 3 ↔ 4 := by
    have hcl := isClosed_vacSliceRange n G M
    have htop_iff : vacSliceRange n G M = ⊤ ↔ (vacSliceRange n G M)ᗮ = ⊥ :=
      ⟨fun h ↦ h ▸ Submodule.top_orthogonal_eq_bot, fun h ↦ by
        rw [← hcl.submodule_topologicalClosure_eq, ← Submodule.orthogonal_orthogonal_eq_closure, h]
        exact Submodule.bot_orthogonal_eq_top⟩
    rw [htop_iff, Submodule.eq_bot_iff]
    exact forall_congr' fun x ↦ by rw [mem_orthogonal_vacSliceRange_iff]
  tfae_finish

/-- Equivalence (i) $\leftrightarrow$ (iii) of Proposition 3.2. -/
theorem cyclicSpan_eq_top_iff_vacSliceRange_eq_top {b : FreeMonoid (Fin n) → ℝ}
    {hb : HasPositiveBoundedWeights b} (hadm : IsAdmissible b)
    {M : Submodule ℂ (HilbertTensor ℂ (FullFockSpace n) G)}
    (hM : IsJointCoinvariant (tensorModel b hb G) M) :
    cyclicSpan b hb G M = ⊤ ↔ vacSliceRange n G M = ⊤ :=
  (proposition_minimal_tfae hadm hM).out 1 3

/-- Equivalence (i) $\leftrightarrow$ (iv) of Proposition 3.2. -/
theorem cyclicSpan_eq_top_iff_forall_tmul_vac_orthogonal {b : FreeMonoid (Fin n) → ℝ}
    {hb : HasPositiveBoundedWeights b} (hadm : IsAdmissible b)
    {M : Submodule ℂ (HilbertTensor ℂ (FullFockSpace n) G)}
    (hM : IsJointCoinvariant (tensorModel b hb G) M) :
    cyclicSpan b hb G M = ⊤ ↔ ∀ x : G, tmul ℂ (fockVac n) x ∈ Mᗮ → x = 0 :=
  (proposition_minimal_tfae hadm hM).out 1 4

end MinimalEquiv

/-! ### Minimality of the Canonical Dilation and Proposition 3.3 -/

section CanonicalMinimalityAndDim

variable {n : ℕ} {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Vacuum-slice evaluation of the noncommutative Berezin kernel:
$(P_{\mathbb{C} e_1} \otimes I_{\mathcal{D}}) K_{g,T} h =
e_1 \otimes \Delta_{g^{-1}}(T, T^*)^{1/2} h$. -/
theorem vacSlice_berezinKernel {b : FreeMonoid (Fin n) → ℝ} (hb : HasPositiveBoundedWeights b)
    {T : Fin n → (H →L[ℂ] H)} (hT : InNoncommDomain b T) (h : H) :
    have := (isClosed_defectSpace b T).completeSpace_coe
    vacSlice n (defectSpace b T) (berezinKernel b hb.nonneg T hT h) =
      ⟨CFC.sqrt (defectOp b T) h, mem_defectSpace_sqrt hT h⟩ := by
  have := (isClosed_defectSpace b T).completeSpace_coe
  dsimp only; refine ext_inner_left ℂ fun d ↦ ?_
  rw [vacSlice_def, fockCoord_def, adjoint_inner_right, tmulRight_apply, inner_berezinKernel_tmul,
    hb.one, Real.sqrt_one, Complex.ofReal_one, one_mul, wordOp_one, one_def, adjoint_id, id_apply]
  rfl

/-- The vacuum-slice range of the canonical Berezin dilation fills the defect space
$\overline{\Delta_{g^{-1}}(T, T^*) \mathcal{H}}$. -/
theorem vacSliceRange_berezinLinearIsometry {b : FreeMonoid (Fin n) → ℝ}
    (hb : HasPositiveBoundedWeights b) {T : Fin n → (H →L[ℂ] H)} (hT : IsPureTuple b T) :
    have := (isClosed_defectSpace b T).completeSpace_coe
    vacSliceRange n (defectSpace b T)
      (LinearMap.range (berezinLinearIsometry b hb T hT).toLinearMap) = ⊤ := by
  have := (isClosed_defectSpace b T).completeSpace_coe
  dsimp only
  have hcl := isClosed_vacSliceRange n (defectSpace b T)
    (LinearMap.range (berezinLinearIsometry b hb T hT).toLinearMap)
  have hbot : (vacSliceRange n (defectSpace b T)
      (LinearMap.range (berezinLinearIsometry b hb T hT).toLinearMap))ᗮ = ⊥ :=
    (Submodule.eq_bot_iff _).mpr fun d hd ↦ by
      rw [vacSliceRange_def, orthogonal_topologicalClosure_eq] at hd
      have hsqrt0 : ∀ h : H, ⟪CFC.sqrt (defectOp b T) h, (d : H)⟫_ℂ = 0 := fun h ↦ by
        have h0 := hd (vacSlice n (defectSpace b T) (berezinLinearIsometry b hb T hT h))
          ⟨berezinLinearIsometry b hb T hT h, ⟨h, rfl⟩, rfl⟩
        rwa [berezinLinearIsometry_apply, vacSlice_berezinKernel hb hT.inNoncommDomain h] at h0
      have hΔd : defectOp b T (d : H) = 0 := by
        have hsq := hsqrt0 (CFC.sqrt (defectOp b T) (d : H))
        rw [← comp_apply, ← mul_def,
          CFC.sqrt_mul_sqrt_self _ hT.inNoncommDomain.defectOp_nonneg] at hsq
        have hsym := (nonneg_iff_isPositive.mp (CFC.sqrt_nonneg (defectOp b T))).isSelfAdjoint
        have hsqrt_d : CFC.sqrt (defectOp b T) (d : H) = 0 := inner_self_eq_zero.mp <| by
          rwa [← adjoint_inner_left, isSelfAdjoint_iff'.mp hsym, ← comp_apply, ← mul_def,
            CFC.sqrt_mul_sqrt_self _ hT.inNoncommDomain.defectOp_nonneg]
        rw [← CFC.sqrt_mul_sqrt_self (defectOp b T) hT.inNoncommDomain.defectOp_nonneg,
          mul_apply_eq_comp, hsqrt_d, map_zero]
      have hd_orth : (d : H) ∈ (defectSpace b T)ᗮ := by
        have hEq : (defectSpace b T)ᗮ = (LinearMap.range (defectOp b T).toLinearMap)ᗮ := by
          rw [defectSpace_def, orthogonal_topologicalClosure_eq]
        rw [hEq]; rintro _ ⟨y, rfl⟩; change ⟪defectOp b T y, (d : H)⟫_ℂ = 0
        have hsym := hT.inNoncommDomain.hasDefectOp.isSelfAdjoint
        rw [← adjoint_inner_right, isSelfAdjoint_iff'.mp hsym, hΔd, inner_zero_right]
      exact Subtype.ext (inner_self_eq_zero.mp (hd_orth (d : H) d.2))
  rw [← hcl.submodule_topologicalClosure_eq, ← Submodule.orthogonal_orthogonal_eq_closure, hbot]
  exact Submodule.bot_orthogonal_eq_top

/-- The canonical dilation of a pure $n$-tuple implemented by the Berezin kernel is minimal. -/
theorem isMinimalDilation_berezinLinearIsometry {b : FreeMonoid (Fin n) → ℝ}
    {hb : HasPositiveBoundedWeights b} (hadm : IsAdmissible b) {T : Fin n → (H →L[ℂ] H)}
    (hT : IsPureTuple b T) :
    have := (isClosed_defectSpace b T).completeSpace_coe
    IsMinimalDilation b hb T (berezinLinearIsometry b hb T hT) := by
  have := (isClosed_defectSpace b T).completeSpace_coe; dsimp only
  have hmod : IsModelDilation b hb T (berezinLinearIsometry b hb T hT) :=
    berezinLinearIsometry_intertwines b hb T hT
  exact ⟨hmod, (cyclicSpan_eq_top_iff_vacSliceRange_eq_top hadm
    hmod.isJointCoinvariant_range).mpr (vacSliceRange_berezinLinearIsometry hb hT)⟩

/-- For any model dilation $V : \mathcal{H} \to F^2(H_n) \mathbin{\widehat{\otimes}} \mathcal{G}$
of $T$, the defect space $\overline{\Delta_{g^{-1}}(T, T^*) \mathcal{H}}$ and the vacuum-slice
range $\overline{(P_{\mathbb{C} e_1} \otimes I_{\mathcal{G}}) V\mathcal{H}}$ have the same
Hilbert dimension. -/
theorem hilbertDim_defectSpace_eq_vacSliceRange {G : Type v}
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    {b : FreeMonoid (Fin n) → ℝ} {hb : HasPositiveBoundedWeights b} (hadm : IsAdmissible b)
    {T : Fin n → (H →L[ℂ] H)} {V : H →ₗᵢ[ℂ] HilbertTensor ℂ (FullFockSpace n) G}
    (hV : IsModelDilation b hb T V) :
    have := (isClosed_defectSpace b T).completeSpace_coe
    have := (isClosed_vacSliceRange n G (LinearMap.range V.toLinearMap)).completeSpace_coe
    Cardinal.lift.{v} (hilbertDim (defectSpace b T)) =
      Cardinal.lift.{u} (hilbertDim (vacSliceRange n G (LinearMap.range V.toLinearMap))) := by
  have := (isClosed_defectSpace b T).completeSpace_coe
  have := (isClosed_vacSliceRange n G (LinearMap.range V.toLinearMap)).completeSpace_coe; dsimp only
  let A : H →L[ℂ] G := vacSlice n G ∘L V.toContinuousLinearMap
  have hdef : defectOp b T = A.adjoint ∘L A := by
    rw [hV.defectOp_eq hadm, mapL_vacProj_eq_vacSlice_adjoint_comp G]
    simp [A, adjoint_comp, comp_assoc]
  have hD : defectSpace b T = (LinearMap.range A.adjoint.toLinearMap).topologicalClosure := by
    rw [defectSpace_def, hdef, closed_range_adjoint_comp_self A]
  have hR : vacSliceRange n G (LinearMap.range V.toLinearMap) =
      (LinearMap.range A.toLinearMap).topologicalClosure := by
    rw [vacSliceRange_def]; congr 1; ext g; simp [A, Submodule.mem_map, LinearMap.mem_range]
  have := (Submodule.isClosed_topologicalClosure
    (LinearMap.range A.adjoint.toLinearMap)).completeSpace_coe
  have := (Submodule.isClosed_topologicalClosure (LinearMap.range A.toLinearMap)).completeSpace_coe
  have h1 := hilbertDim_eq_of_linearIsometryEquiv (LinearIsometryEquiv.ofEq _ _ hD)
  have h2 := hilbertDim_eq_of_linearIsometryEquiv (LinearIsometryEquiv.ofEq _ _ hR)
  simp only [Cardinal.lift_id] at h1 h2; rw [h1, h2]; exact hilbertDim_range_adjoint_eq_range A

/-- Proposition 3.3(a): For any model dilation $\mathbf{W} \otimes
I_{\mathcal{G}}$ of $T$, $\dim \overline{\Delta_{g^{-1}}(T, T^*) \mathcal{H}} \le
\dim \mathcal{G}$. -/
theorem proposition_minimal_dim_le {G : Type v}
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    {b : FreeMonoid (Fin n) → ℝ} {hb : HasPositiveBoundedWeights b} (hadm : IsAdmissible b)
    {T : Fin n → (H →L[ℂ] H)} {V : H →ₗᵢ[ℂ] HilbertTensor ℂ (FullFockSpace n) G}
    (hV : IsModelDilation b hb T V) :
    have := (isClosed_defectSpace b T).completeSpace_coe
    Cardinal.lift.{v} (hilbertDim (defectSpace b T)) ≤ Cardinal.lift.{u} (hilbertDim G) := by
  have := (isClosed_defectSpace b T).completeSpace_coe
  have := (isClosed_vacSliceRange n G (LinearMap.range V.toLinearMap)).completeSpace_coe; dsimp only
  rw [hilbertDim_defectSpace_eq_vacSliceRange hadm hV]
  have hle := hilbertDim_le_of_injective_clm
    (vacSliceRange n G (LinearMap.range V.toLinearMap)).subtypeL Subtype.val_injective
  simp only [Cardinal.lift_id] at hle; exact Cardinal.lift_le.mpr hle

/-- Same-universe specialization of Proposition 3.3(a). -/
theorem hilbertDim_defectSpace_le_of_isModelDilation {G : Type u}
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    {b : FreeMonoid (Fin n) → ℝ} {hb : HasPositiveBoundedWeights b} (hadm : IsAdmissible b)
    {T : Fin n → (H →L[ℂ] H)} {V : H →ₗᵢ[ℂ] HilbertTensor ℂ (FullFockSpace n) G}
    (hV : IsModelDilation b hb T V) :
    have := (isClosed_defectSpace b T).completeSpace_coe
    hilbertDim (defectSpace b T) ≤ hilbertDim G := by
  have := (isClosed_defectSpace b T).completeSpace_coe; dsimp only
  simpa only [Cardinal.lift_id] using proposition_minimal_dim_le hadm hV

/-- For every pure $n$-tuple $T$, the dilation index equals the Hilbert dimension of the defect
space: $d_T = \dim \overline{\Delta_{g^{-1}}(T, T^*) \mathcal{H}}$. -/
theorem dilationIndex_eq_hilbertDim_defectSpace {b : FreeMonoid (Fin n) → ℝ}
    {hb : HasPositiveBoundedWeights b} (hadm : IsAdmissible b) {T : Fin n → (H →L[ℂ] H)}
    (hT : IsPureTuple b T) :
    have := (isClosed_defectSpace b T).completeSpace_coe
    dilationIndex b hb T = hilbertDim (defectSpace b T) := by
  have := (isClosed_defectSpace b T).completeSpace_coe; dsimp only
  refine le_antisymm (dilationIndex_le_hilbertDim (berezinLinearIsometry_intertwines b hb T hT)) ?_
  rw [dilationIndex_def]
  refine le_csInf ⟨hilbertDim (defectSpace b T), defectSpace b T, inferInstance, inferInstance,
    inferInstance, berezinLinearIsometry b hb T hT,
    berezinLinearIsometry_intertwines b hb T hT, rfl⟩ ?_
  rintro c ⟨G, _, _, _, V, hV, rfl⟩; exact hilbertDim_defectSpace_le_of_isModelDilation hadm hV

/-- Proposition 3.3(b): For any minimal dilation $\mathbf{W} \otimes
I_{\mathcal{G}}$ of $T$, $\dim \overline{\Delta_{g^{-1}}(T, T^*) \mathcal{H}} = \dim \mathcal{G}$
and $\dim \overline{\Delta_{g^{-1}}(T, T^*) \mathcal{H}} = d_T$. -/
theorem proposition_minimal_dim_eq {G : Type v}
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    {b : FreeMonoid (Fin n) → ℝ} {hb : HasPositiveBoundedWeights b} (hadm : IsAdmissible b)
    {T : Fin n → (H →L[ℂ] H)} {V : H →ₗᵢ[ℂ] HilbertTensor ℂ (FullFockSpace n) G}
    (hmin : IsMinimalDilation b hb T V) :
    have := (isClosed_defectSpace b T).completeSpace_coe
    Cardinal.lift.{v} (hilbertDim (defectSpace b T)) = Cardinal.lift.{u} (hilbertDim G) ∧
      hilbertDim (defectSpace b T) = dilationIndex b hb T := by
  have := (isClosed_defectSpace b T).completeSpace_coe
  have := (isClosed_vacSliceRange n G (LinearMap.range V.toLinearMap)).completeSpace_coe; dsimp only
  have htop := (cyclicSpan_eq_top_iff_vacSliceRange_eq_top hadm
    hmin.1.isJointCoinvariant_range).mp hmin.2
  have hdim_e := hilbertDim_eq_of_linearIsometryEquiv ((LinearIsometryEquiv.ofEq _ _ htop).trans
    { Submodule.topEquiv with norm_map' := fun _ ↦ rfl })
  simp only [Cardinal.lift_id] at hdim_e
  refine ⟨?_, (dilationIndex_eq_hilbertDim_defectSpace hadm (hmin.1.isPureTuple hadm)).symm⟩
  rw [hilbertDim_defectSpace_eq_vacSliceRange hadm hmin.1, hdim_e]

/-- Same-universe specialization of Proposition 3.3(b): for a minimal dilation on $\mathcal{G}$,
$d_T = \dim \mathcal{G}$. -/
theorem dilationIndex_eq_hilbertDim_of_isMinimalDilation {G : Type u}
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    {b : FreeMonoid (Fin n) → ℝ} {hb : HasPositiveBoundedWeights b} (hadm : IsAdmissible b)
    {T : Fin n → (H →L[ℂ] H)} {V : H →ₗᵢ[ℂ] HilbertTensor ℂ (FullFockSpace n) G}
    (hmin : IsMinimalDilation b hb T V) : dilationIndex b hb T = hilbertDim G := by
  have := (isClosed_defectSpace b T).completeSpace_coe
  obtain ⟨h1, h2⟩ := proposition_minimal_dim_eq hadm hmin
  simp only [Cardinal.lift_id] at h1; exact h2.symm.trans h1

end CanonicalMinimalityAndDim

/-! ### Proposition 3.4: Reduction to Minimal Dilations -/

section ReduceDilation

variable {n : ℕ} {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Restriction of a model dilation $V : \mathcal{H} \to F^2(H_n) \mathbin{\widehat{\otimes}}
\mathcal{G}$ whose range lies in $F^2(H_n) \mathbin{\widehat{\otimes}} \mathcal{G}_0$ to an
isometric embedding $\mathcal{H} \to F^2(H_n) \mathbin{\widehat{\otimes}} \mathcal{G}_0$. -/
noncomputable def restrictDilation {G : Type v} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [CompleteSpace G] (V : H →ₗᵢ[ℂ] HilbertTensor ℂ (FullFockSpace n) G)
    {G₀ : Submodule ℂ G} (hG₀ : IsClosed (G₀ : Set G))
    (hM : LinearMap.range V.toLinearMap ≤ fockTensorSubspace n G G₀) :
    H →ₗᵢ[ℂ] HilbertTensor ℂ (FullFockSpace n) G₀ :=
  (fockTensorSubspaceEquiv n G hG₀).symm.toLinearIsometry.comp
    { toLinearMap := V.toLinearMap.codRestrict (fockTensorSubspace n G G₀) fun h ↦ hM ⟨h, rfl⟩
      norm_map' := fun h ↦ V.norm_map h }

/-- Pushing `restrictDilation` forward along $I_{F^2(H_n)} \otimes \iota_{\mathcal{G}_0}$ recovers
the original embedding $V$. -/
@[simp] theorem mapL_subtypeL_restrictDilation {G : Type v} [NormedAddCommGroup G]
    [InnerProductSpace ℂ G] [CompleteSpace G] (V : H →ₗᵢ[ℂ] HilbertTensor ℂ (FullFockSpace n) G)
    {G₀ : Submodule ℂ G} (hG₀ : IsClosed (G₀ : Set G))
    (hM : LinearMap.range V.toLinearMap ≤ fockTensorSubspace n G G₀) (h : H) :
    mapL (.id ℂ (FullFockSpace n)) G₀.subtypeL (restrictDilation V hG₀ hM h) = V h := by
  rw [← coe_fockTensorSubspaceEquiv n G hG₀ (restrictDilation V hG₀ hM h)]
  exact congrArg Subtype.val ((fockTensorSubspaceEquiv n G hG₀).apply_symm_apply ⟨V h, hM ⟨h, rfl⟩⟩)

/-- Restricting a model dilation to a closed subspace $\mathcal{G}_0 \subseteq \mathcal{G}$
with $V\mathcal{H} \subseteq F^2(H_n) \mathbin{\widehat{\otimes}} \mathcal{G}_0$ yields a model
dilation on $\mathcal{G}_0$. -/
theorem isModelDilation_restrictDilation [CompleteSpace H] {G : Type v}
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    {b : FreeMonoid (Fin n) → ℝ} {hb : HasPositiveBoundedWeights b}
    {T : Fin n → (H →L[ℂ] H)} {V : H →ₗᵢ[ℂ] HilbertTensor ℂ (FullFockSpace n) G}
    (hV : IsModelDilation b hb T V) {G₀ : Submodule ℂ G} (hG₀ : IsClosed (G₀ : Set G))
    (hM : LinearMap.range V.toLinearMap ≤ fockTensorSubspace n G G₀) :
    IsModelDilation b hb T (restrictDilation V hG₀ hM) := fun i ↦ by
  ext h; refine (fockTensorSubspaceEquiv n G hG₀).injective (Subtype.ext ?_)
  rw [coe_fockTensorSubspaceEquiv, coe_fockTensorSubspaceEquiv]
  change mapL (.id ℂ (FullFockSpace n)) G₀.subtypeL
      (restrictDilation V hG₀ hM ((T i).adjoint h)) =
    mapL (.id ℂ (FullFockSpace n)) G₀.subtypeL
      (mapL (weightedLeftCreation b hb i).adjoint (.id ℂ G₀) (restrictDilation V hG₀ hM h))
  rw [mapL_subtypeL_restrictDilation]
  have hcomm : mapL (.id ℂ (FullFockSpace n)) G₀.subtypeL ∘L
      mapL (weightedLeftCreation b hb i).adjoint (.id ℂ G₀) =
      mapL (weightedLeftCreation b hb i).adjoint (.id ℂ G) ∘L
        mapL (.id ℂ (FullFockSpace n)) G₀.subtypeL := by
    rw [← mapL_comp, ← mapL_comp, id_comp, comp_id, comp_id, id_comp]
  rw [← comp_apply, hcomm, comp_apply, mapL_subtypeL_restrictDilation]
  exact DFunLike.congr_fun (hV i) h

private theorem inner_restrictDilation_tmul_vac {G : Type v} [NormedAddCommGroup G]
    [InnerProductSpace ℂ G] [CompleteSpace G] (V : H →ₗᵢ[ℂ] HilbertTensor ℂ (FullFockSpace n) G)
    {G₀ : Submodule ℂ G} (hG₀ : IsClosed (G₀ : Set G))
    (hM : LinearMap.range V.toLinearMap ≤ fockTensorSubspace n G G₀) (h : H) (x : G₀) :
    ⟪restrictDilation V hG₀ hM h, tmul ℂ (fockVac n) x⟫_ℂ =
      ⟪V h, tmul ℂ (fockVac n) (x : G)⟫_ℂ := by
  rw [← (fockTensorSubspaceEquiv n G hG₀).inner_map_map, Submodule.coe_inner,
    coe_fockTensorSubspaceEquiv, coe_fockTensorSubspaceEquiv, mapL_subtypeL_restrictDilation,
    mapL_tmul, id_apply, Submodule.subtypeL_apply]

/-- General reduction of any model dilation to a minimal dilation on
$\mathcal{G}_0 = \overline{(P_{\mathbb{C} e_1} \otimes I_{\mathcal{G}}) V\mathcal{H}}$
(covers the infinite-index clause of Proposition 3.4 `\label{many}` and holds unconditionally for
every $d_T$). -/
theorem proposition_many_restrict [CompleteSpace H] {G : Type v}
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    {b : FreeMonoid (Fin n) → ℝ} {hb : HasPositiveBoundedWeights b} (hadm : IsAdmissible b)
    {T : Fin n → (H →L[ℂ] H)} {V : H →ₗᵢ[ℂ] HilbertTensor ℂ (FullFockSpace n) G}
    (hV : IsModelDilation b hb T V) :
    let M := LinearMap.range V.toLinearMap
    let G₀ := vacSliceRange n G M
    have := (isClosed_vacSliceRange n G M).completeSpace_coe
    Cardinal.lift.{v} (dilationIndex b hb T) = Cardinal.lift.{u} (hilbertDim G₀) ∧
      fockTensorSubspace n G G₀ᗮ ≤ Mᗮ ∧
      ∃ hle : M ≤ fockTensorSubspace n G G₀,
        IsMinimalDilation b hb T (restrictDilation V (isClosed_vacSliceRange n G M) hle) := by
  intro M G₀; have hG₀ := isClosed_vacSliceRange n G M; have := hG₀.completeSpace_coe; dsimp only
  have hle : M ≤ fockTensorSubspace n G G₀ := (le_cyclicSpan b hb G M).trans
    (proposition_cyclic_span_eq b hb G hadm hV.isJointCoinvariant_range).le
  have horth : fockTensorSubspace n G G₀ᗮ ≤ Mᗮ := by
    rw [← orthogonal_fockTensorSubspace]; exact Submodule.orthogonal_le hle
  let V₀ := restrictDilation V hG₀ hle
  have hV₀_mod := isModelDilation_restrictDilation hV hG₀ hle
  have hV₀_min : IsMinimalDilation b hb T V₀ :=
    ⟨hV₀_mod, (cyclicSpan_eq_top_iff_forall_tmul_vac_orthogonal hadm
      hV₀_mod.isJointCoinvariant_range).mpr fun x hx ↦ Subtype.ext <| inner_self_eq_zero.mp <|
        ((mem_orthogonal_vacSliceRange_iff M (x : G)).mpr (by
          rintro _ ⟨h, rfl⟩; change ⟪V h, tmul ℂ (fockVac n) (x : G)⟫_ℂ = 0
          rw [← inner_restrictDilation_tmul_vac V hG₀ hle h x]; exact hx (V₀ h) ⟨h, rfl⟩))
          (x : G) x.2⟩
  have hdim : Cardinal.lift.{v} (dilationIndex b hb T) = Cardinal.lift.{u} (hilbertDim G₀) := by
    have := (isClosed_defectSpace b T).completeSpace_coe
    rw [dilationIndex_eq_hilbertDim_defectSpace hadm (hV.isPureTuple hadm)]
    exact (proposition_minimal_dim_eq hadm hV₀_min).1
  exact ⟨hdim, horth, hle, hV₀_min⟩

/-- Proposition 3.4, finite dilation index: When $d_T < \aleph_0$,
(i) if $d_T < \dim \mathcal{G}$, there exists a nonzero closed subspace $\mathcal{E} \subseteq
\mathcal{G}$ with $\dim(\mathcal{G} \ominus \mathcal{E}) = d_T$,
$F^2(H_n) \mathbin{\widehat{\otimes}} \mathcal{E} \subseteq (V\mathcal{H})^\perp$, and
$T^*$ is modeled by $\mathbf{W}^* \otimes I_{\mathcal{G} \ominus \mathcal{E}}$;
(ii) $d_T = \dim \mathcal{G}$ if and only if the dilation is minimal. -/
theorem proposition_many_finite [CompleteSpace H] {G : Type u}
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    {b : FreeMonoid (Fin n) → ℝ} {hb : HasPositiveBoundedWeights b} (hadm : IsAdmissible b)
    {T : Fin n → (H →L[ℂ] H)} {V : H →ₗᵢ[ℂ] HilbertTensor ℂ (FullFockSpace n) G}
    (hV : IsModelDilation b hb T V) (hfin : dilationIndex b hb T < Cardinal.aleph0) :
    let M := LinearMap.range V.toLinearMap
    (dilationIndex b hb T < hilbertDim G →
      ∃ E : Submodule ℂ G, IsClosed (E : Set G) ∧ E ≠ ⊥ ∧
        have := E.isClosed_orthogonal.completeSpace_coe
        hilbertDim (Eᗮ : Submodule ℂ G) = dilationIndex b hb T ∧
        fockTensorSubspace n G E ≤ Mᗮ ∧
        ∃ hle : M ≤ fockTensorSubspace n G Eᗮ,
          IsMinimalDilation b hb T (restrictDilation V E.isClosed_orthogonal hle)) ∧
    (dilationIndex b hb T = hilbertDim G ↔ IsMinimalDilation b hb T V) := by
  intro M; set G₀ := vacSliceRange n G M
  have hG₀ := isClosed_vacSliceRange n G M; have := hG₀.completeSpace_coe
  obtain ⟨hdim_lift, horth, hle, -⟩ := proposition_many_restrict hadm hV
  have hdim : dilationIndex b hb T = hilbertDim G₀ := by
    simpa only [Cardinal.lift_id] using hdim_lift
  constructor
  · intro hlt
    let E := G₀ᗮ
    have hE_orth : Eᗮ = G₀ := by
      rw [Submodule.orthogonal_orthogonal_eq_closure, hG₀.submodule_topologicalClosure_eq]
    have hE_ne : E ≠ ⊥ := fun hbot ↦ by
      have htop : G₀ = ⊤ := hE_orth.symm.trans (hbot ▸ Submodule.bot_orthogonal_eq_top)
      have he := hilbertDim_eq_of_linearIsometryEquiv ((LinearIsometryEquiv.ofEq _ _ htop).trans
        { Submodule.topEquiv with norm_map' := fun _ ↦ rfl })
      simp only [Cardinal.lift_id] at he; exact hlt.ne (hdim.trans he)
    have := E.isClosed_orthogonal.completeSpace_coe
    have hE_le : M ≤ fockTensorSubspace n G Eᗮ := hE_orth ▸ hle
    have hmod := isModelDilation_restrictDilation hV E.isClosed_orthogonal hE_le
    refine ⟨E, G₀.isClosed_orthogonal, hE_ne, ?_, horth, hE_le,
      hmod, (cyclicSpan_eq_top_iff_forall_tmul_vac_orthogonal hadm
        hmod.isJointCoinvariant_range).mpr fun x hx ↦ Subtype.ext <| inner_self_eq_zero.mp <|
          x.2 (x : G) ((mem_orthogonal_vacSliceRange_iff M (x : G)).mpr (by
            rintro _ ⟨h, rfl⟩; change ⟪V h, tmul ℂ (fockVac n) (x : G)⟫_ℂ = 0
            rw [← inner_restrictDilation_tmul_vac V E.isClosed_orthogonal hE_le h x]
            exact hx _ ⟨h, rfl⟩))⟩
    have he := hilbertDim_eq_of_linearIsometryEquiv (LinearIsometryEquiv.ofEq _ _ hE_orth)
    simp only [Cardinal.lift_id] at he; exact he.trans hdim.symm
  · refine ⟨fun heq ↦ ?_, fun hmin ↦ dilationIndex_eq_hilbertDim_of_isMinimalDilation hadm hmin⟩
    have : FiniteDimensional ℂ G := finiteDimensional_of_hilbertDim_lt_aleph0 (heq ▸ hfin)
    have hG₀_eq_G : hilbertDim G₀ = hilbertDim G := hdim.symm.trans heq
    rw [hilbertDim_eq_finrank_of_finiteDimensional G₀,
      hilbertDim_eq_finrank_of_finiteDimensional G] at hG₀_eq_G
    exact ⟨hV, (cyclicSpan_eq_top_iff_vacSliceRange_eq_top hadm hV.isJointCoinvariant_range).mpr
      (Submodule.eq_top_of_finrank_eq (by exact_mod_cast hG₀_eq_G))⟩

end ReduceDilation

/-! ### Unitary Equivalence and Theorem 3.5 -/

section UnitaryEquivalence

variable {n : ℕ} {H : Type u} {H' : Type v}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable [NormedAddCommGroup H'] [InnerProductSpace ℂ H']

/-- Two $n$-tuples $T$ on $\mathcal{H}$ and $T'$ on $\mathcal{H}'$ are unitarily equivalent if
there exists a unitary $U : \mathcal{H} \simeq_{\ell^2} \mathcal{H}'$ such that
$U T_i = T'_i U$ for every $i \in \mathrm{Fin}\, n$. -/
def AreUnitarilyEquivalent (T : Fin n → (H →L[ℂ] H)) (T' : Fin n → (H' →L[ℂ] H')) : Prop :=
  ∃ U : H ≃ₗᵢ[ℂ] H', ∀ i : Fin n, (U : H →L[ℂ] H') ∘L T i = T' i ∘L (U : H →L[ℂ] H')

/-- Definitional unfolding of `AreUnitarilyEquivalent`. -/
@[simp] theorem areUnitarilyEquivalent_iff (T : Fin n → (H →L[ℂ] H))
    (T' : Fin n → (H' →L[ℂ] H')) :
    AreUnitarilyEquivalent T T' ↔
      ∃ U : H ≃ₗᵢ[ℂ] H', ∀ i : Fin n, (U : H →L[ℂ] H') ∘L T i = T' i ∘L (U : H →L[ℂ] H') := Iff.rfl

/-- Unitary equivalence expressed in the adjoint conjugation form $T_i = U^* T'_i U$. -/
theorem areUnitarilyEquivalent_iff_adjoint_conj [CompleteSpace H] [CompleteSpace H']
    (T : Fin n → (H →L[ℂ] H)) (T' : Fin n → (H' →L[ℂ] H')) :
    AreUnitarilyEquivalent T T' ↔
      ∃ U : H ≃ₗᵢ[ℂ] H', ∀ i : Fin n,
        T i = (U : H →L[ℂ] H').adjoint ∘L T' i ∘L (U : H →L[ℂ] H') :=
  exists_congr fun U ↦ forall_congr' fun i ↦ ⟨fun h ↦ by
    ext x
    have hx : U (T i x) = T' i (U x) := DFunLike.congr_fun h x
    change T i x = (U : H →L[ℂ] H').adjoint (T' i (U x))
    rw [LinearIsometryEquiv.adjoint_eq_symm]; change T i x = U.symm (T' i (U x))
    rw [← hx, U.symm_apply_apply], fun h ↦ by
    ext x
    have hx := DFunLike.congr_fun h x
    rw [comp_apply, comp_apply, LinearIsometryEquiv.adjoint_eq_symm] at hx
    change U (T i x) = T' i (U x); rw [hx]; exact U.apply_symm_apply _⟩

/-- Reflexivity of `AreUnitarilyEquivalent`. -/
theorem AreUnitarilyEquivalent.refl (T : Fin n → (H →L[ℂ] H)) : AreUnitarilyEquivalent T T :=
  ⟨.refl ℂ H, fun _ ↦ by ext _; rfl⟩

/-- Symmetry of `AreUnitarilyEquivalent`. -/
theorem AreUnitarilyEquivalent.symm {T : Fin n → (H →L[ℂ] H)} {T' : Fin n → (H' →L[ℂ] H')}
    (h : AreUnitarilyEquivalent T T') : AreUnitarilyEquivalent T' T := by
  obtain ⟨U, hU⟩ := h
  refine ⟨U.symm, fun i ↦ ?_⟩; ext y
  have hx : U (T i (U.symm y)) = T' i (U (U.symm y)) := DFunLike.congr_fun (hU i) (U.symm y)
  rw [U.apply_symm_apply] at hx
  exact U.symm_apply_eq.mpr hx.symm

/-- Transitivity of `AreUnitarilyEquivalent`. -/
theorem AreUnitarilyEquivalent.trans {H'' : Type w} [NormedAddCommGroup H'']
    [InnerProductSpace ℂ H''] {T : Fin n → (H →L[ℂ] H)} {T' : Fin n → (H' →L[ℂ] H')}
    {T'' : Fin n → (H'' →L[ℂ] H'')} (h₁ : AreUnitarilyEquivalent T T')
    (h₂ : AreUnitarilyEquivalent T' T'') : AreUnitarilyEquivalent T T'' := by
  obtain ⟨U₁, hU₁⟩ := h₁; obtain ⟨U₂, hU₂⟩ := h₂
  refine ⟨U₁.trans U₂, fun i ↦ ?_⟩; ext x
  change U₂ (U₁ (T i x)) = T'' i (U₂ (U₁ x))
  rw [show U₁ (T i x) = T' i (U₁ x) from DFunLike.congr_fun (hU₁ i) x]
  exact DFunLike.congr_fun (hU₂ i) (U₁ x)

private theorem unitary_intertwine_adjoint [CompleteSpace H] [CompleteSpace H']
    {A : H →L[ℂ] H} {A' : H' →L[ℂ] H'} (U : H ≃ₗᵢ[ℂ] H')
    (hU : (U : H →L[ℂ] H') ∘L A = A' ∘L (U : H →L[ℂ] H')) :
    (U : H →L[ℂ] H') ∘L A.adjoint = A'.adjoint ∘L (U : H →L[ℂ] H') := by
  have hadj := congrArg adjoint hU
  rw [adjoint_comp, adjoint_comp, LinearIsometryEquiv.adjoint_eq_symm] at hadj
  ext x
  have h1 : A.adjoint (U.symm (U x)) = U.symm (A'.adjoint (U x)) := DFunLike.congr_fun hadj (U x)
  rw [U.symm_apply_apply] at h1
  exact (U.symm_apply_eq.mp h1.symm).symm

private theorem unitary_intertwine_wordOp {T : Fin n → (H →L[ℂ] H)} {T' : Fin n → (H' →L[ℂ] H')}
    (U : H ≃ₗᵢ[ℂ] H') (hU : ∀ i : Fin n, (U : H →L[ℂ] H') ∘L T i = T' i ∘L (U : H →L[ℂ] H'))
    (α : FreeMonoid (Fin n)) :
    (U : H →L[ℂ] H') ∘L wordOp T α = wordOp T' α ∘L (U : H →L[ℂ] H') := by
  induction α using FreeMonoid.mulRecOn with
  | one => ext x; simp
  | of_mul i α ih =>
    rw [wordOp_mul, wordOp_of, wordOp_mul, wordOp_of, mul_def, mul_def,
      ← comp_assoc, hU i, comp_assoc, ih, ← comp_assoc]

private theorem unitary_intertwine_defectOp [CompleteSpace H] [CompleteSpace H']
    {b : FreeMonoid (Fin n) → ℝ} {T : Fin n → (H →L[ℂ] H)} {T' : Fin n → (H' →L[ℂ] H')}
    (hT : InNoncommDomain b T) (hT' : InNoncommDomain b T') (U : H ≃ₗᵢ[ℂ] H')
    (hU : ∀ i : Fin n, (U : H →L[ℂ] H') ∘L T i = T' i ∘L (U : H →L[ℂ] H')) :
    (U : H →L[ℂ] H') ∘L defectOp b T = defectOp b T' ∘L (U : H →L[ℂ] H') := by
  have hpart : ∀ k, (U : H →L[ℂ] H') ∘L defectPartialSum (formalInv b) T k =
      defectPartialSum (formalInv b) T' k ∘L (U : H →L[ℂ] H') := fun k ↦ by
    ext x; simp only [defectPartialSum_def, comp_apply, sum_apply, map_sum, smul_apply, map_smul]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun α _ ↦ congrArg _ ?_
    have hw := unitary_intertwine_wordOp U hU α
    change U (wordOp T α ((wordOp T α).adjoint x)) = wordOp T' α ((wordOp T' α).adjoint (U x))
    rw [show U (wordOp T α ((wordOp T α).adjoint x)) = wordOp T' α (U ((wordOp T α).adjoint x))
        from DFunLike.congr_fun hw _,
      show U ((wordOp T α).adjoint x) = (wordOp T' α).adjoint (U x)
        from DFunLike.congr_fun (unitary_intertwine_adjoint U hw) x]
  ext y; refine ext_inner_left ℂ fun x ↦ ?_
  have ht1 := ((hasDefectOp_iff_inner b T (defectOp b T)).mp hT.hasDefectOp) (U.symm x) y
  have ht2 := ((hasDefectOp_iff_inner b T' (defectOp b T')).mp hT'.hasDefectOp) x (U y)
  have heq : (fun k ↦ ⟪U.symm x, defectPartialSum (formalInv b) T k y⟫_ℂ) =
      fun k ↦ ⟪x, defectPartialSum (formalInv b) T' k (U y)⟫_ℂ := by
    ext k; rw [← U.inner_map_map (U.symm x), U.apply_symm_apply]
    exact congrArg (inner ℂ x) (DFunLike.congr_fun (hpart k) y)
  have hlim := tendsto_nhds_unique (heq ▸ ht1) ht2
  rwa [← U.inner_map_map (U.symm x), U.apply_symm_apply] at hlim

private theorem unitary_intertwine_sqrt_defectOp [CompleteSpace H] [CompleteSpace H']
    {b : FreeMonoid (Fin n) → ℝ} {T : Fin n → (H →L[ℂ] H)} {T' : Fin n → (H' →L[ℂ] H')}
    (hT : InNoncommDomain b T) (hT' : InNoncommDomain b T') (U : H ≃ₗᵢ[ℂ] H')
    (hU : ∀ i : Fin n, (U : H →L[ℂ] H') ∘L T i = T' i ∘L (U : H →L[ℂ] H')) :
    (U : H →L[ℂ] H') ∘L CFC.sqrt (defectOp b T) = CFC.sqrt (defectOp b T') ∘L (U : H →L[ℂ] H') := by
  let S : H' →L[ℂ] H' :=
    (U : H →L[ℂ] H') ∘L CFC.sqrt (defectOp b T) ∘L (U.symm : H' →L[ℂ] H)
  have hS_nonneg : 0 ≤ S := by
    have hUadj : (U.symm : H' →L[ℂ] H).adjoint = (U : H →L[ℂ] H') :=
      LinearIsometryEquiv.adjoint_eq_symm U.symm
    simpa only [S, hUadj] using isPositive_adjoint_conj' (CFC.sqrt_nonneg (defectOp b T))
      (U.symm : H' →L[ℂ] H)
  have hS_sq : S * S = defectOp b T' := by
    have hdef := unitary_intertwine_defectOp hT hT' U hU
    ext y
    have h1 : (S * S) y = U ((CFC.sqrt (defectOp b T) * CFC.sqrt (defectOp b T)) (U.symm y)) := by
      simp [S, mul_apply_eq_comp, U.symm_apply_apply]
    rw [h1, CFC.sqrt_mul_sqrt_self _ hT.defectOp_nonneg]
    have h2 : U (defectOp b T (U.symm y)) = defectOp b T' (U (U.symm y)) :=
      DFunLike.congr_fun hdef (U.symm y)
    rwa [U.apply_symm_apply] at h2
  rw [CFC.sqrt_unique hS_sq hS_nonneg]; ext x; simp [S, U.symm_apply_apply]

private theorem map_mem_defectSpace_of_intertwine [CompleteSpace H] [CompleteSpace H']
    {b : FreeMonoid (Fin n) → ℝ} {T : Fin n → (H →L[ℂ] H)} {T' : Fin n → (H' →L[ℂ] H')}
    (V : H ≃ₗᵢ[ℂ] H') (hdef : (V : H →L[ℂ] H') ∘L defectOp b T = defectOp b T' ∘L (V : H →L[ℂ] H'))
    {d : H} (hd : d ∈ defectSpace b T) : V d ∈ defectSpace b T' :=
  (show defectSpace b T ≤ (defectSpace b T').comap V.toLinearMap by
    rw [defectSpace_def]
    refine Submodule.topologicalClosure_minimal _ ?_
      ((isClosed_defectSpace b T').preimage V.continuous)
    rintro _ ⟨x, rfl⟩; change V (defectOp b T x) ∈ defectSpace b T'
    rw [show V (defectOp b T x) = defectOp b T' (V x) from DFunLike.congr_fun hdef x,
      defectSpace_def]
    exact Submodule.le_topologicalClosure _ ⟨V x, rfl⟩) hd

/-- Theorem 3.5: Pure $n$-tuples $T \in \mathcal{D}_{g^{-1}}(\mathcal{H})$ and
$T' \in \mathcal{D}_{g^{-1}}(\mathcal{H}')$ are unitarily equivalent if and only if there is a
unitary $U : \mathcal{D}_T \simeq_{\ell^2} \mathcal{D}_{T'}$ such that
$(I \otimes U)(K_{g,T}\mathcal{H}) = K_{g,T'}\mathcal{H}'$ and
$(I \otimes U)(W_i \otimes I_{\mathcal{D}_T}) =
(W_i \otimes I_{\mathcal{D}_{T'}})(I \otimes U)$ for every $i \in \mathrm{Fin}\, n$. -/
theorem theorem_unitarilyEquiv_iff_canonical_dilation [CompleteSpace H] [CompleteSpace H']
    {b : FreeMonoid (Fin n) → ℝ} (hb : HasPositiveBoundedWeights b)
    {T : Fin n → (H →L[ℂ] H)} {T' : Fin n → (H' →L[ℂ] H')}
    (hT : IsPureTuple b T) (hT' : IsPureTuple b T') :
    AreUnitarilyEquivalent T T' ↔
      ∃ U : defectSpace b T ≃ₗᵢ[ℂ] defectSpace b T',
        (LinearMap.range (berezinLinearIsometry b hb T hT).toLinearMap).map
          (congrIsometry (.refl ℂ (FullFockSpace n)) U).toLinearMap =
            LinearMap.range (berezinLinearIsometry b hb T' hT').toLinearMap ∧
        ∀ i : Fin n,
          (congrIsometry (.refl ℂ (FullFockSpace n)) U :
            HilbertTensor ℂ (FullFockSpace n) (defectSpace b T) →L[ℂ]
              HilbertTensor ℂ (FullFockSpace n) (defectSpace b T')) ∘L
              tensorModel b hb (defectSpace b T) i =
            tensorModel b hb (defectSpace b T') i ∘L
              (congrIsometry (.refl ℂ (FullFockSpace n)) U :
                HilbertTensor ℂ (FullFockSpace n) (defectSpace b T) →L[ℂ]
                  HilbertTensor ℂ (FullFockSpace n) (defectSpace b T')) := by
  constructor
  · rintro ⟨V, hV⟩
    have hV_def := unitary_intertwine_defectOp hT.inNoncommDomain hT'.inNoncommDomain V hV
    have hV_sqrt := unitary_intertwine_sqrt_defectOp hT.inNoncommDomain hT'.inNoncommDomain V hV
    have hV_symm : ∀ i, (V.symm : H' →L[ℂ] H) ∘L T' i = T i ∘L (V.symm : H' →L[ℂ] H) := fun i ↦ by
      ext y; have h1 : V (T i (V.symm y)) = T' i (V (V.symm y)) := DFunLike.congr_fun (hV i) _
      rw [V.apply_symm_apply] at h1; exact V.symm_apply_eq.mpr h1.symm
    have hdef_inv :=
      unitary_intertwine_defectOp hT'.inNoncommDomain hT.inNoncommDomain V.symm hV_symm
    let U : defectSpace b T ≃ₗᵢ[ℂ] defectSpace b T' :=
      { toFun := fun d ↦ ⟨V d.1, map_mem_defectSpace_of_intertwine V hV_def d.2⟩
        invFun := fun d' ↦ ⟨V.symm d'.1, map_mem_defectSpace_of_intertwine V.symm hdef_inv d'.2⟩
        map_add' := fun _ _ ↦ Subtype.ext (map_add V _ _)
        map_smul' := fun _ _ ↦ Subtype.ext (map_smul V _ _)
        left_inv := fun d ↦ Subtype.ext (V.symm_apply_apply d.1)
        right_inv := fun d' ↦ Subtype.ext (V.apply_symm_apply d'.1)
        norm_map' := fun d ↦ V.norm_map d.1 }
    have hK_eq : ∀ h : H, congrIsometry (.refl ℂ (FullFockSpace n)) U
        (berezinLinearIsometry b hb T hT h) = berezinLinearIsometry b hb T' hT' (V h) := fun h ↦ by
      refine ext_inner_fockBasisVec_tmul' fun α d' ↦ ?_
      rw [← (congrIsometry (.refl ℂ (FullFockSpace n)) U).symm.inner_map_map,
        LinearIsometryEquiv.symm_apply_apply]
      have hsym_eq : (congrIsometry (.refl ℂ (FullFockSpace n)) U).symm =
          congrIsometry (.refl ℂ (FullFockSpace n)) U.symm :=
        isometryEquiv_ext fun _ _ ↦ by
          apply (congrIsometry (.refl ℂ (FullFockSpace n)) U).injective; simp
      rw [hsym_eq, congrIsometry_tmul, LinearIsometryEquiv.coe_refl, id_eq,
        berezinLinearIsometry_apply, berezinLinearIsometry_apply,
        inner_berezinKernel_tmul, inner_berezinKernel_tmul]
      congr 1; rw [← V.inner_map_map]
      have hwadj := unitary_intertwine_adjoint V (unitary_intertwine_wordOp V hV α)
      rw [show V ((U.symm d' : defectSpace b T) : H) = (d' : H') from V.apply_symm_apply d'.1,
        show V (CFC.sqrt (defectOp b T) ((wordOp T α).adjoint h)) =
          CFC.sqrt (defectOp b T') (V ((wordOp T α).adjoint h)) from DFunLike.congr_fun hV_sqrt _,
        show V ((wordOp T α).adjoint h) = (wordOp T' α).adjoint (V h)
          from DFunLike.congr_fun hwadj h]
    refine ⟨U, ?_, fun i ↦ hom_ext fun _ _ ↦ by simp⟩
    ext z; simp only [Submodule.mem_map, LinearMap.mem_range, LinearIsometry.coe_toLinearMap]
    refine ⟨by rintro ⟨_, ⟨h, rfl⟩, rfl⟩; exact ⟨V h, (hK_eq h).symm⟩, fun ⟨h', hEq⟩ ↦ ?_⟩
    subst hEq; refine ⟨berezinLinearIsometry b hb T hT (V.symm h'), ⟨V.symm h', rfl⟩, ?_⟩
    change congrIsometry (.refl ℂ (FullFockSpace n)) U _ = _
    rw [hK_eq, V.apply_symm_apply]
  · rintro ⟨U, hrange, -⟩
    let K := berezinLinearIsometry b hb T hT
    let K' := berezinLinearIsometry b hb T' hT'
    let IU := congrIsometry (.refl ℂ (FullFockSpace n)) U
    let e : LinearMap.range K.toLinearMap ≃ₗᵢ[ℂ] LinearMap.range K'.toLinearMap :=
      { toFun := fun z ↦ ⟨IU z.1, hrange ▸ ⟨z.1, z.2, rfl⟩⟩
        invFun := fun z' ↦ ⟨IU.symm z'.1, by
          have hmem : z'.1 ∈ (LinearMap.range K.toLinearMap).map IU.toLinearMap :=
            hrange.symm ▸ z'.2
          obtain ⟨w, hw, hEq⟩ := Submodule.mem_map.mp hmem
          change IU w = z'.1 at hEq
          rwa [show IU.symm z'.1 = w by rw [← hEq]; exact IU.symm_apply_apply w]⟩
        map_add' := fun _ _ ↦ Subtype.ext (map_add IU _ _)
        map_smul' := fun _ _ ↦ Subtype.ext (map_smul IU _ _)
        left_inv := fun z ↦ Subtype.ext (IU.symm_apply_apply z.1)
        right_inv := fun z' ↦ Subtype.ext (IU.apply_symm_apply z'.1)
        norm_map' := fun z ↦ IU.norm_map z.1 }
    let V : H ≃ₗᵢ[ℂ] H' := K.equivRange.trans (e.trans K'.equivRange.symm)
    have hKV : ∀ h : H, K' (V h) = IU (K h) := fun h ↦
      congrArg Subtype.val (K'.equivRange.apply_symm_apply (e (K.equivRange h)))
    have hIU_adj : ∀ i : Fin n,
        (IU : _ →L[ℂ] _) ∘L mapL (weightedLeftCreation b hb i).adjoint (.id ℂ (defectSpace b T)) =
          mapL (weightedLeftCreation b hb i).adjoint (.id ℂ (defectSpace b T')) ∘L
            (IU : _ →L[ℂ] _) :=
      fun _ ↦ hom_ext fun _ _ ↦ by simp [IU]
    have hV_adj : ∀ i : Fin n,
        (V : H →L[ℂ] H') ∘L (T i).adjoint = (T' i).adjoint ∘L (V : H →L[ℂ] H') := fun i ↦ by
      ext h; refine K'.injective ?_
      change K' (V ((T i).adjoint h)) = K' ((T' i).adjoint (V h))
      rw [hKV ((T i).adjoint h),
        show K ((T i).adjoint h) =
            mapL (weightedLeftCreation b hb i).adjoint (.id ℂ (defectSpace b T)) (K h)
          from DFunLike.congr_fun (berezinLinearIsometry_intertwines b hb T hT i) h,
        show IU (mapL (weightedLeftCreation b hb i).adjoint (.id ℂ (defectSpace b T)) (K h)) =
            mapL (weightedLeftCreation b hb i).adjoint (.id ℂ (defectSpace b T')) (IU (K h))
          from DFunLike.congr_fun (hIU_adj i) (K h),
        ← hKV h,
        ← show K' ((T' i).adjoint (V h)) =
            mapL (weightedLeftCreation b hb i).adjoint (.id ℂ (defectSpace b T')) (K' (V h))
          from DFunLike.congr_fun (berezinLinearIsometry_intertwines b hb T' hT' i) (V h)]
    exact ⟨V, fun i ↦ by
      simpa only [adjoint_adjoint] using unitary_intertwine_adjoint V (hV_adj i)⟩

end UnitaryEquivalence

/-! ### Theorem 3.8: Uniqueness of Minimal Dilations -/

section UniqueMinimalDilation

variable {n : ℕ}

private noncomputable def modelCStarTensorRep (b : FreeMonoid (Fin n) → ℝ)
    (hb : HasPositiveBoundedWeights b) (E : Type v)
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    modelCStarAlg b hb →⋆ₐ[ℂ]
      (HilbertTensor ℂ (FullFockSpace n) E →L[ℂ] HilbertTensor ℂ (FullFockSpace n) E) :=
  (includeLeftStarAlgHom ℂ (FullFockSpace n) E).comp (modelCStarAlg b hb).subtype

private theorem modelCStarTensorRep_apply (b : FreeMonoid (Fin n) → ℝ)
    (hb : HasPositiveBoundedWeights b) (E : Type v)
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (a : modelCStarAlg b hb) :
    modelCStarTensorRep b hb E a = mapL (a : FullFockSpace n →L[ℂ] FullFockSpace n) (.id ℂ E) :=
  includeLeftStarAlgHom_apply (a : FullFockSpace n →L[ℂ] FullFockSpace n)

section CompressionHelpers
variable {H : Type u} {E : Type v}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private noncomputable def compressionOnFockCLM (V : H →ₗᵢ[ℂ] HilbertTensor ℂ (FullFockSpace n) E) :
    (FullFockSpace n →L[ℂ] FullFockSpace n) →L[ℂ] (H →L[ℂ] H) :=
  LinearMap.mkContinuous
    { toFun := fun X ↦
        V.toContinuousLinearMap.adjoint ∘L mapL X (.id ℂ E) ∘L V.toContinuousLinearMap
      map_add' := fun X Y ↦ by
        rw [← includeLeftStarAlgHom_apply, map_add, includeLeftStarAlgHom_apply,
          includeLeftStarAlgHom_apply, add_comp, comp_add]
      map_smul' := fun c X ↦ by
        rw [← includeLeftStarAlgHom_apply, map_smul, includeLeftStarAlgHom_apply,
          smul_comp, comp_smul]; rfl }
    (‖V.toContinuousLinearMap.adjoint‖ * ‖V.toContinuousLinearMap‖) fun X ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have h3 : ‖mapL X (.id ℂ E)‖ ≤ ‖X‖ :=
        (norm_mapL_le X (.id ℂ E)).trans (mul_le_of_le_one_right (norm_nonneg X) norm_id_le)
      calc ‖V.toContinuousLinearMap.adjoint ∘L mapL X (.id ℂ E) ∘L V.toContinuousLinearMap‖
          ≤ ‖V.toContinuousLinearMap.adjoint‖ * (‖X‖ * ‖V.toContinuousLinearMap‖) :=
            (opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left
              ((opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg _)))
              (norm_nonneg _))
        _ = ‖V.toContinuousLinearMap.adjoint‖ * ‖V.toContinuousLinearMap‖ * ‖X‖ := by ring

omit [CompleteSpace E] in
private theorem compressionOnFockCLM_apply (V : H →ₗᵢ[ℂ] HilbertTensor ℂ (FullFockSpace n) E)
    (X : FullFockSpace n →L[ℂ] FullFockSpace n) :
    compressionOnFockCLM V X =
      V.toContinuousLinearMap.adjoint ∘L mapL X (.id ℂ E) ∘L V.toContinuousLinearMap := rfl

omit [CompleteSpace E] in
private theorem compressionOnFockCLM_wordOp_mul_adjoint {b : FreeMonoid (Fin n) → ℝ}
    {hb : HasPositiveBoundedWeights b} {T : Fin n → (H →L[ℂ] H)}
    {V : H →ₗᵢ[ℂ] HilbertTensor ℂ (FullFockSpace n) E} (hV : IsModelDilation b hb T V)
    (α β : FreeMonoid (Fin n)) :
    compressionOnFockCLM V (wordOp (weightedLeftCreation b hb) α *
        (wordOp (weightedLeftCreation b hb) β).adjoint) =
      wordOp T α * (wordOp T β).adjoint := by
  rw [compressionOnFockCLM_apply]
  have hβ := wordOp_adjoint_intertwine_of_intertwine b hb T V hV β
  have hα : wordOp T α ∘L V.toContinuousLinearMap.adjoint =
      V.toContinuousLinearMap.adjoint ∘L mapL (wordOp (weightedLeftCreation b hb) α) (.id ℂ E) := by
    have hα' := congrArg adjoint (wordOp_adjoint_intertwine_of_intertwine b hb T V hV α)
    simpa only [adjoint_comp, adjoint_adjoint, adjoint_mapL_id_right] using hα'
  rw [mul_def, ← id_comp (.id ℂ E), mapL_comp, comp_assoc, ← hβ, ← comp_assoc, ← hα, comp_assoc,
    ← comp_assoc (V.toContinuousLinearMap.adjoint), V.adjoint_comp_self, one_def, id_comp, mul_def]

end CompressionHelpers

private theorem exists_fin_tmul {A H : Type*} [Ring A] [Algebra ℂ A]
    [AddCommGroup H] [Module ℂ H] (z : TensorProduct ℂ A H) :
    ∃ (m : ℕ) (a : Fin m → A) (ξ : Fin m → H),
      z = ∑ i : Fin m, TensorProduct.tmul ℂ (a i) (ξ i) := by
  obtain ⟨S, rfl⟩ := TensorProduct.exists_finset z
  exact ⟨S.card, fun i ↦ (S.equivFin.symm i).1.1, fun i ↦ (S.equivFin.symm i).1.2,
    (Finset.sum_coe_sort S _).symm.trans (Equiv.sum_comp S.equivFin.symm _).symm⟩

private noncomputable def evalRepTensor {A : Type*} {H : Type u} {K : Type v}
    [Ring A] [StarRing A] [Algebra ℂ A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (π : A →⋆ₐ[ℂ] (K →L[ℂ] K)) (V : H →L[ℂ] K) : TensorProduct ℂ A H →ₗ[ℂ] K :=
  TensorProduct.lift
    { toFun := fun a ↦ (π a ∘L V).toLinearMap
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp }

private theorem denseRange_evalRepTensor_of_isMinimalDilation {H : Type u} {E : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {b : FreeMonoid (Fin n) → ℝ} {hb : HasPositiveBoundedWeights b} {T : Fin n → (H →L[ℂ] H)}
    {V : H →ₗᵢ[ℂ] HilbertTensor ℂ (FullFockSpace n) E} (hmin : IsMinimalDilation b hb T V) :
    DenseRange (evalRepTensor (modelCStarTensorRep b hb E) V.toContinuousLinearMap) := by
  let ev := evalRepTensor (modelCStarTensorRep b hb E) V.toContinuousLinearMap
  have htop : (LinearMap.range ev).topologicalClosure = ⊤ := by
    rw [eq_top_iff, ← hmin.2, cyclicSpan_def]
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      (Submodule.isClosed_topologicalClosure _)
    rintro _ ⟨α, _, ⟨h, rfl⟩, rfl⟩
    refine Submodule.le_topologicalClosure _ ⟨TensorProduct.tmul ℂ
      (⟨wordOp (weightedLeftCreation b hb) α, wordOp_mem_modelCStarAlg b hb α⟩ :
        modelCStarAlg b hb) h, ?_⟩
    change modelCStarTensorRep b hb E ⟨_, _⟩ (V h) = _
    rw [modelCStarTensorRep_apply, wordOp_mapL_id]; rfl
  rw [DenseRange, dense_iff_closure_eq]
  change closure (LinearMap.range ev : Set (HilbertTensor ℂ (FullFockSpace n) E)) = Set.univ
  rw [← Submodule.topologicalClosure_coe, htop, Submodule.top_coe]

private theorem norm_evalRepTensor_eq {A : Type*} {H : Type u} {K₁ : Type v} {K₂ : Type w}
    [Ring A] [StarRing A] [Algebra ℂ A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁]
    [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]
    (π₁ : A →⋆ₐ[ℂ] (K₁ →L[ℂ] K₁)) (V₁ : H →L[ℂ] K₁)
    (π₂ : A →⋆ₐ[ℂ] (K₂ →L[ℂ] K₂)) (V₂ : H →L[ℂ] K₂)
    (hcomp : ∀ a : A, V₁.adjoint ∘L π₁ a ∘L V₁ = V₂.adjoint ∘L π₂ a ∘L V₂)
    (z : TensorProduct ℂ A H) : ‖evalRepTensor π₁ V₁ z‖ = ‖evalRepTensor π₂ V₂ z‖ := by
  obtain ⟨m, a, ξ, rfl⟩ := exists_fin_tmul z
  have hsq : ‖evalRepTensor π₁ V₁ (∑ i : Fin m, TensorProduct.tmul ℂ (a i) (ξ i))‖ ^ 2 =
      ‖evalRepTensor π₂ V₂ (∑ i : Fin m, TensorProduct.tmul ℂ (a i) (ξ i))‖ ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ), map_sum, map_sum,
      sum_inner, sum_inner]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum, inner_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    change ⟪π₁ (a i) (V₁ (ξ i)), π₁ (a j) (V₁ (ξ j))⟫_ℂ =
      ⟪π₂ (a i) (V₂ (ξ i)), π₂ (a j) (V₂ (ξ j))⟫_ℂ
    rw [← adjoint_inner_right, ← adjoint_inner_right, ← adjoint_inner_right, ← adjoint_inner_right,
      ← star_eq_adjoint, ← star_eq_adjoint, ← map_star, ← map_star, ← mul_apply_eq_comp,
      ← mul_apply_eq_comp, ← map_mul, ← map_mul]
    exact congrArg (inner ℂ (ξ i)) (DFunLike.congr_fun (hcomp (star (a i) * a j)) (ξ j))
  nlinarith [norm_nonneg (evalRepTensor π₁ V₁ (∑ i : Fin m, TensorProduct.tmul ℂ (a i) (ξ i))),
    norm_nonneg (evalRepTensor π₂ V₂ (∑ i : Fin m, TensorProduct.tmul ℂ (a i) (ξ i)))]

/-- Theorem 3.8: Under admissibility, vanishing step-ratio differences,
and operator-norm convergence of the defect series of $\mathbf{W}$, every minimal dilation
$(G, V)$ of a pure $n$-tuple $T$ is unitarily equivalent to the canonical Berezin dilation via
$I_{F^2(H_n)} \otimes A$ for a unitary $A : \mathcal{D}_T \simeq_{\ell^2} \mathcal{G}$. -/
theorem theorem_unique_minimal_dilation {H : Type u} {G : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    {b : FreeMonoid (Fin n) → ℝ} {hb : HasPositiveBoundedWeights b} (hadm : IsAdmissible b)
    (hratio : ∀ i : Fin n, RatioDiffTendstoZero b i) (hconv : DefectNormConverges b hb)
    {T : Fin n → (H →L[ℂ] H)} (hT : IsPureTuple b T)
    {V : H →ₗᵢ[ℂ] HilbertTensor ℂ (FullFockSpace n) G} (hmin : IsMinimalDilation b hb T V) :
    ∃ A : defectSpace b T ≃ₗᵢ[ℂ] G,
      (∀ h : H, congrIsometry (.refl ℂ (FullFockSpace n)) A
        (berezinLinearIsometry b hb T hT h) = V h) ∧
      ∀ i : Fin n,
        (congrIsometry (.refl ℂ (FullFockSpace n)) A :
          HilbertTensor ℂ (FullFockSpace n) (defectSpace b T) →L[ℂ]
            HilbertTensor ℂ (FullFockSpace n) G) ∘L tensorModel b hb (defectSpace b T) i =
          tensorModel b hb G i ∘L
            (congrIsometry (.refl ℂ (FullFockSpace n)) A :
              HilbertTensor ℂ (FullFockSpace n) (defectSpace b T) →L[ℂ]
                HilbertTensor ℂ (FullFockSpace n) G) := by
  have := (isClosed_defectSpace b T).completeSpace_coe
  let K := berezinLinearIsometry b hb T hT
  have hK_min : IsMinimalDilation b hb T K := isMinimalDilation_berezinLinearIsometry hadm hT
  let L₁ := compressionOnFockCLM K; let L₂ := compressionOnFockCLM V
  have hagree : ∀ X ∈ wordStarSpan b hb, L₁ X = L₂ X := fun X hX ↦ by
    have hker_cl : IsClosed (LinearMap.ker (L₁ - L₂).toLinearMap :
        Set (FullFockSpace n →L[ℂ] FullFockSpace n)) :=
      (show (LinearMap.ker (L₁ - L₂).toLinearMap : Set _) = {Y | L₁ Y = L₂ Y} by
        ext Y; simp [sub_eq_zero]) ▸ isClosed_eq L₁.continuous L₂.continuous
    have hker : wordStarSpan b hb ≤ LinearMap.ker (L₁ - L₂).toLinearMap := by
      rw [wordStarSpan_def]
      refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) hker_cl
      rintro _ ⟨α, β, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, coe_coe, sub_apply, sub_eq_zero,
        compressionOnFockCLM_wordOp_mul_adjoint hK_min.1,
        compressionOnFockCLM_wordOp_mul_adjoint hmin.1]
    exact sub_eq_zero.mp (hker hX)
  let π₁ := modelCStarTensorRep b hb (defectSpace b T); let π₂ := modelCStarTensorRep b hb G
  have hcomp : ∀ a : modelCStarAlg b hb,
      K.toContinuousLinearMap.adjoint ∘L π₁ a ∘L K.toContinuousLinearMap =
        V.toContinuousLinearMap.adjoint ∘L π₂ a ∘L V.toContinuousLinearMap := fun a ↦ by
    have hEq := hagree a.1 ((Set.ext_iff.mp
      (theorem_modelCStarAlg_eq_wordStarSpan b hb hconv hratio) a.1).mp a.2)
    rw [compressionOnFockCLM_apply, compressionOnFockCLM_apply] at hEq
    simpa only [π₁, π₂, modelCStarTensorRep_apply] using hEq
  let ev₁ := evalRepTensor π₁ K.toContinuousLinearMap
  let ev₂ := evalRepTensor π₂ V.toContinuousLinearMap
  have hd₁ := denseRange_evalRepTensor_of_isMinimalDilation hK_min
  have hd₂ := denseRange_evalRepTensor_of_isMinimalDilation hmin
  let U : HilbertTensor ℂ (FullFockSpace n) (defectSpace b T) ≃ₗᵢ[ℂ]
      HilbertTensor ℂ (FullFockSpace n) G :=
    (LinearEquiv.refl ℂ (TensorProduct ℂ (modelCStarAlg b hb) H)).extendOfIsometry ev₁ ev₂ hd₁ hd₂
      fun z ↦ (norm_evalRepTensor_eq π₁ K.toContinuousLinearMap π₂
        V.toContinuousLinearMap hcomp z).symm
  have hU_tmul : ∀ (a : modelCStarAlg b hb) (h : H), U (π₁ a (K h)) = π₂ a (V h) := fun a h ↦
    LinearEquiv.extendOfIsometry_eq _ _ _ _ _ _ (TensorProduct.tmul ℂ a h)
  have hU_inter : ∀ i : Fin n,
      (U : _ →L[ℂ] _) ∘L mapL (weightedLeftCreation b hb i) (.id ℂ (defectSpace b T)) =
        mapL (weightedLeftCreation b hb i) (.id ℂ G) ∘L (U : _ →L[ℂ] _) := fun i ↦ by
    let a : modelCStarAlg b hb :=
      ⟨weightedLeftCreation b hb i, weightedLeftCreation_mem_modelCStarAlg b hb i⟩
    ext η
    have hEq : U (π₁ a η) = π₂ a (U η) :=
      hd₁.induction_on η (isClosed_eq (U.continuous.comp (π₁ a).continuous)
        ((π₂ a).continuous.comp U.continuous)) fun z ↦ by
          induction z using TensorProduct.inductionOn with
          | tmul b₀ h =>
            change U (π₁ a (π₁ b₀ (K h))) = π₂ a (U (π₁ b₀ (K h)))
            rw [← mul_apply_eq_comp, ← map_mul, hU_tmul, hU_tmul, map_mul, mul_apply_eq_comp]
          | add _ _ hx hy => simp only [map_add, hx, hy]
    change U (mapL (weightedLeftCreation b hb i) (.id ℂ (defectSpace b T)) η) =
      mapL (weightedLeftCreation b hb i) (.id ℂ G) (U η)
    simpa only [a, π₁, π₂, modelCStarTensorRep_apply] using hEq
  obtain ⟨A, hA⟩ := exists_unitary_tensor_of_intertwine_model b hb U hU_inter
  refine ⟨A, fun h ↦ ?_, fun _ ↦ hom_ext fun _ _ ↦ by simp⟩
  have hop : U (K h) = V h := by simpa only [map_one, one_apply_eq_self] using hU_tmul 1 h
  rwa [hA] at hop

/-- Corollary of Theorem 3.8: any two minimal dilations $(G_1, V_1)$ and $(G_2, V_2)$ of a pure
$n$-tuple $T$ are unitarily equivalent via $I_{F^2(H_n)} \otimes A$. -/
theorem theorem_minimal_dilations_unitarilyEquiv {H : Type u} {G₁ : Type v} {G₂ : Type w}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup G₁] [InnerProductSpace ℂ G₁] [CompleteSpace G₁]
    [NormedAddCommGroup G₂] [InnerProductSpace ℂ G₂] [CompleteSpace G₂]
    {b : FreeMonoid (Fin n) → ℝ} {hb : HasPositiveBoundedWeights b} (hadm : IsAdmissible b)
    (hratio : ∀ i : Fin n, RatioDiffTendstoZero b i) (hconv : DefectNormConverges b hb)
    {T : Fin n → (H →L[ℂ] H)}
    {V₁ : H →ₗᵢ[ℂ] HilbertTensor ℂ (FullFockSpace n) G₁}
    {V₂ : H →ₗᵢ[ℂ] HilbertTensor ℂ (FullFockSpace n) G₂}
    (hmin₁ : IsMinimalDilation b hb T V₁) (hmin₂ : IsMinimalDilation b hb T V₂) :
    ∃ A : G₁ ≃ₗᵢ[ℂ] G₂,
      ∀ h : H, congrIsometry (.refl ℂ (FullFockSpace n)) A (V₁ h) = V₂ h := by
  have hT := hmin₁.1.isPureTuple hadm
  obtain ⟨A₁, hA₁, -⟩ := theorem_unique_minimal_dilation hadm hratio hconv hT hmin₁
  obtain ⟨A₂, hA₂, -⟩ := theorem_unique_minimal_dilation hadm hratio hconv hT hmin₂
  refine ⟨A₁.symm.trans A₂, fun h ↦ ?_⟩
  have hcomp : congrIsometry (.refl ℂ (FullFockSpace n)) (A₁.symm.trans A₂) =
      (congrIsometry (.refl ℂ (FullFockSpace n)) A₁).symm.trans
        (congrIsometry (.refl ℂ (FullFockSpace n)) A₂) :=
    isometryEquiv_ext fun x g ↦ by
      have h1 : (congrIsometry (.refl ℂ (FullFockSpace n)) A₁).symm (tmul ℂ x g) =
          tmul ℂ x (A₁.symm g) :=
        (congrIsometry (.refl ℂ (FullFockSpace n)) A₁).injective (by simp)
      rw [LinearIsometryEquiv.trans_apply, h1]; simp
  rw [hcomp, LinearIsometryEquiv.trans_apply, ← hA₁ h, LinearIsometryEquiv.symm_apply_apply, hA₂ h]

end UniqueMinimalDilation

/-! ### Corollary 3.9: Pure $n$-Tuples of Dilation Index $1$ -/

section RankOneDilations

variable {n : ℕ}

private noncomputable def fockCoinvDilation (M : Submodule ℂ (FullFockSpace n)) :
    M →ₗᵢ[ℂ] HilbertTensor ℂ (FullFockSpace n) ℂ :=
  (ridIsometry ℂ (FullFockSpace n)).symm.toLinearIsometry.comp M.subtypeₗᵢ

private theorem fockCoinvDilation_apply (M : Submodule ℂ (FullFockSpace n)) (x : M) :
    fockCoinvDilation M x = tmul ℂ (x : FullFockSpace n) (1 : ℂ) :=
  ridIsometry_symm_apply (x : FullFockSpace n)

private theorem isModelDilation_fockCoinvDilation {b : FreeMonoid (Fin n) → ℝ}
    (hb : HasPositiveBoundedWeights b) {M : Submodule ℂ (FullFockSpace n)} [CompleteSpace M]
    (hM : IsJointCoinvariant (weightedLeftCreation b hb) M) :
    IsModelDilation b hb (coinvCompression (weightedLeftCreation b hb) M)
      (fockCoinvDilation M) := fun i ↦ by
  ext1 x
  change fockCoinvDilation M ((coinvCompression (weightedLeftCreation b hb) M i).adjoint x) =
    mapL (weightedLeftCreation b hb i).adjoint (.id ℂ ℂ) (fockCoinvDilation M x)
  rw [fockCoinvDilation_apply, fockCoinvDilation_apply, mapL_tmul, id_apply,
    coinvCompression_adjoint_eq_restrict (weightedLeftCreation b hb) hM i x]

/-- Corollary 3.9(i), forward direction: For every nontrivial closed jointly
co-invariant subspace $M \subseteq F^2(H_n)$ under $\mathbf{W}$, the compression
$T = (P_M W_1|_M, \dots, P_M W_n|_M)$ is pure with dilation index $d_T = 1$. -/
theorem corollary_rank1_of_coinv {b : FreeMonoid (Fin n) → ℝ} {hb : HasPositiveBoundedWeights b}
    (hadm : IsAdmissible b) {M : Submodule ℂ (FullFockSpace n)}
    (hM : IsJointCoinvariant (weightedLeftCreation b hb) M) (hM_ne : M ≠ ⊥) :
    have hcl := ((isJointCoinvariant_iff _ _).mp hM).1
    have := hcl.completeSpace_coe
    have := Submodule.hasOrthogonalProjection_iff_isClosed.mpr hcl
    IsPureTuple b (coinvCompression (weightedLeftCreation b hb) M) ∧
      dilationIndex b hb (coinvCompression (weightedLeftCreation b hb) M) = 1 := by
  have hcl := ((isJointCoinvariant_iff _ _).mp hM).1
  have := hcl.completeSpace_coe; have := Submodule.hasOrthogonalProjection_iff_isClosed.mpr hcl
  dsimp only; let T := coinvCompression (weightedLeftCreation b hb) M
  have hT : IsPureTuple b T :=
    isPureTuple_coinvCompression (isPureTuple_weightedLeftCreation b hb hadm) hM
  have hle : dilationIndex b hb T ≤ 1 := by
    simpa only [hilbertDim_complex] using
      dilationIndex_le_hilbertDim (isModelDilation_fockCoinvDilation hb hM)
  have hne0 : dilationIndex b hb T ≠ 0 := fun h0 ↦ by
    have := (isClosed_defectSpace b T).completeSpace_coe
    rw [dilationIndex_eq_hilbertDim_defectSpace hadm hT,
      hilbertDim_eq_zero_iff_subsingleton] at h0
    have hdef0 : defectOp b T = 0 := by
      ext1 x
      have hmem : defectOp b T x ∈ defectSpace b T := by
        rw [defectSpace_def]; exact Submodule.le_topologicalClosure _ ⟨x, rfl⟩
      exact congrArg Subtype.val (Subsingleton.elim (⟨defectOp b T x, hmem⟩ : defectSpace b T) 0)
    have hM_sub : ∀ x : M, x = 0 := fun x ↦ by
      have hs := (isPureTuple_iff_tsum_norm_sq hT.inNoncommDomain).mp hT x
      rw [hdef0, CFC.sqrt_zero] at hs
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (hs.unique
        (by simpa only [zero_apply, norm_zero, zero_pow two_ne_zero, mul_zero] using hasSum_zero)))
    exact hM_ne ((Submodule.eq_bot_iff M).mpr fun x hx ↦ congrArg Subtype.val (hM_sub ⟨x, hx⟩))
  exact ⟨hT, le_antisymm hle (Cardinal.one_le_iff_ne_zero.mpr hne0)⟩

/-- Corollary 3.9(i), converse direction: Every pure $n$-tuple $T$ with
dilation index $d_T = 1$ is unitarily equivalent to the compression of $\mathbf{W}$ to a
nontrivial closed jointly co-invariant subspace $M \subseteq F^2(H_n)$. -/
theorem corollary_rank1_exists_coinv {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {b : FreeMonoid (Fin n) → ℝ} {hb : HasPositiveBoundedWeights b} (hadm : IsAdmissible b)
    {T : Fin n → (H →L[ℂ] H)} (hT : IsPureTuple b T) (hd : dilationIndex b hb T = 1) :
    ∃ (M : Submodule ℂ (FullFockSpace n)) (hM : IsJointCoinvariant (weightedLeftCreation b hb) M),
      M ≠ ⊥ ∧
      have hcl := ((isJointCoinvariant_iff _ _).mp hM).1
      have := hcl.completeSpace_coe
      have := Submodule.hasOrthogonalProjection_iff_isClosed.mpr hcl
      AreUnitarilyEquivalent T (coinvCompression (weightedLeftCreation b hb) M) := by
  have := (isClosed_defectSpace b T).completeSpace_coe
  rw [dilationIndex_eq_hilbertDim_defectSpace hadm hT] at hd
  obtain ⟨e⟩ := exists_linearIsometryEquiv_complex_of_hilbertDim_eq_one hd
  let R := ridIsometry ℂ (FullFockSpace n)
  let IU := congrIsometry (.refl ℂ (FullFockSpace n)) e
  let K := berezinLinearIsometry b hb T hT
  let W : H →ₗᵢ[ℂ] FullFockSpace n := (R.toLinearIsometry.comp IU.toLinearIsometry).comp K
  have hW_inter : ∀ i : Fin n,
      W.toContinuousLinearMap ∘L (T i).adjoint =
        (weightedLeftCreation b hb i).adjoint ∘L W.toContinuousLinearMap := fun i ↦ by
    have hrid : (R : _ →L[ℂ] _) ∘L mapL (weightedLeftCreation b hb i).adjoint (.id ℂ ℂ) =
        (weightedLeftCreation b hb i).adjoint ∘L (R : _ →L[ℂ] _) := hom_ext fun _ _ ↦ by simp [R]
    have he_comm : (IU : _ →L[ℂ] _) ∘L
        mapL (weightedLeftCreation b hb i).adjoint (.id ℂ (defectSpace b T)) =
        mapL (weightedLeftCreation b hb i).adjoint (.id ℂ ℂ) ∘L (IU : _ →L[ℂ] _) :=
      hom_ext fun _ _ ↦ by simp [IU]
    ext1 h
    change R (IU (K ((T i).adjoint h))) = (weightedLeftCreation b hb i).adjoint (R (IU (K h)))
    have h1 : K ((T i).adjoint h) =
        mapL (weightedLeftCreation b hb i).adjoint (.id ℂ (defectSpace b T)) (K h) :=
      DFunLike.congr_fun (berezinLinearIsometry_intertwines b hb T hT i) h
    have h2 : IU (mapL (weightedLeftCreation b hb i).adjoint (.id ℂ (defectSpace b T)) (K h)) =
        mapL (weightedLeftCreation b hb i).adjoint (.id ℂ ℂ) (IU (K h)) :=
      DFunLike.congr_fun he_comm (K h)
    have h3 : R (mapL (weightedLeftCreation b hb i).adjoint (.id ℂ ℂ) (IU (K h))) =
        (weightedLeftCreation b hb i).adjoint (R (IU (K h))) := DFunLike.congr_fun hrid (IU (K h))
    rw [h1, h2, h3]
  let M := LinearMap.range W.toLinearMap
  have hM := isJointCoinvariant_range_of_isometry_intertwine W hW_inter
  have hcl := ((isJointCoinvariant_iff _ _).mp hM).1
  have := hcl.completeSpace_coe; have := Submodule.hasOrthogonalProjection_iff_isClosed.mpr hcl
  have hM_ne : M ≠ ⊥ := fun hbot ↦ by
    have : Subsingleton H := ⟨fun x y ↦ W.injective <|
      ((Submodule.eq_bot_iff M).mp hbot (W x) ⟨x, rfl⟩).trans
        ((Submodule.eq_bot_iff M).mp hbot (W y) ⟨y, rfl⟩).symm⟩
    have hD_sub : Subsingleton (defectSpace b T) := inferInstance
    exact zero_ne_one
      (((hilbertDim_eq_zero_iff_subsingleton (defectSpace b T)).mpr hD_sub).symm.trans hd)
  refine ⟨M, hM, hM_ne, ?_⟩; dsimp only
  have hV_adj : ∀ i : Fin n, (W.equivRange : H →L[ℂ] M) ∘L (T i).adjoint =
      (coinvCompression (weightedLeftCreation b hb) M i).adjoint ∘L (W.equivRange : H →L[ℂ] M) :=
    fun i ↦ by
      ext1 h; apply Subtype.ext
      have h1 : W ((T i).adjoint h) = (weightedLeftCreation b hb i).adjoint (W h) :=
        DFunLike.congr_fun (hW_inter i) h
      exact h1.trans (coinvCompression_adjoint_eq_restrict (weightedLeftCreation b hb) hM i
        (W.equivRange h)).symm
  exact ⟨W.equivRange, fun i ↦ by
    simpa only [adjoint_adjoint] using unitary_intertwine_adjoint W.equivRange (hV_adj i)⟩

/-- Corollary 3.9(ii): Under the hypotheses of Theorem 3.8, compressions of
$\mathbf{W}$ to two closed jointly co-invariant subspaces $M, M' \subseteq F^2(H_n)$
are unitarily equivalent if and only if $M = M'$. -/
theorem corollary_rank1_unitarilyEquiv_iff {b : FreeMonoid (Fin n) → ℝ}
    {hb : HasPositiveBoundedWeights b} (hadm : IsAdmissible b)
    (hratio : ∀ i : Fin n, RatioDiffTendstoZero b i) (hconv : DefectNormConverges b hb)
    {M M' : Submodule ℂ (FullFockSpace n)}
    (hM : IsJointCoinvariant (weightedLeftCreation b hb) M)
    (hM' : IsJointCoinvariant (weightedLeftCreation b hb) M') :
    have hcl := ((isJointCoinvariant_iff _ _).mp hM).1
    have hcl' := ((isJointCoinvariant_iff _ _).mp hM').1
    have := hcl.completeSpace_coe; have := hcl'.completeSpace_coe
    have := Submodule.hasOrthogonalProjection_iff_isClosed.mpr hcl
    have := Submodule.hasOrthogonalProjection_iff_isClosed.mpr hcl'
    AreUnitarilyEquivalent
      (coinvCompression (weightedLeftCreation b hb) M)
      (coinvCompression (weightedLeftCreation b hb) M') ↔ M = M' := by
  have hcl := ((isJointCoinvariant_iff _ _).mp hM).1
  have hcl' := ((isJointCoinvariant_iff _ _).mp hM').1
  have := hcl.completeSpace_coe; have := hcl'.completeSpace_coe
  have := Submodule.hasOrthogonalProjection_iff_isClosed.mpr hcl
  have := Submodule.hasOrthogonalProjection_iff_isClosed.mpr hcl'; dsimp only
  refine ⟨fun ⟨Veq, hVeq⟩ ↦ ?_, fun hEq ↦ hEq ▸ AreUnitarilyEquivalent.refl _⟩
  by_cases hM_bot : M = ⊥
  · subst hM_bot
    refine ((Submodule.eq_bot_iff M').mpr fun y hy ↦ ?_).symm
    have h0 : Veq.symm ⟨y, hy⟩ = 0 := Subsingleton.elim _ _
    simpa [h0] using (Veq.apply_symm_apply ⟨y, hy⟩).symm
  · let T := coinvCompression (weightedLeftCreation b hb) M
    let T' := coinvCompression (weightedLeftCreation b hb) M'
    have hd : dilationIndex b hb T = 1 := (corollary_rank1_of_coinv hadm hM hM_bot).2
    let V₁ : M →ₗᵢ[ℂ] HilbertTensor ℂ (FullFockSpace n) ℂ := fockCoinvDilation M
    let V₂ : M →ₗᵢ[ℂ] HilbertTensor ℂ (FullFockSpace n) ℂ :=
      (fockCoinvDilation M').comp Veq.toLinearIsometry
    have hV₁_mod := isModelDilation_fockCoinvDilation hb hM
    have hV₂_mod : IsModelDilation b hb T V₂ := fun i ↦ by
      ext1 x
      change fockCoinvDilation M' (Veq ((T i).adjoint x)) =
        mapL (weightedLeftCreation b hb i).adjoint (.id ℂ ℂ) (fockCoinvDilation M' (Veq x))
      rw [show Veq ((T i).adjoint x) = (T' i).adjoint (Veq x)
          from DFunLike.congr_fun (unitary_intertwine_adjoint Veq (hVeq i)) x]
      exact DFunLike.congr_fun (isModelDilation_fockCoinvDilation hb hM' i) (Veq x)
    have hfin : dilationIndex b hb T < Cardinal.aleph0 := hd ▸ Cardinal.one_lt_aleph0
    have hdim_eq : dilationIndex b hb T = hilbertDim ℂ := hd.trans hilbertDim_complex.symm
    have hV₁_min := (proposition_many_finite hadm hV₁_mod hfin).2.mp hdim_eq
    have hV₂_min := (proposition_many_finite hadm hV₂_mod hfin).2.mp hdim_eq
    obtain ⟨A, hA⟩ := theorem_minimal_dilations_unitarilyEquiv hadm hratio hconv hV₁_min hV₂_min
    have hA1_ne : A (1 : ℂ) ≠ 0 := fun h0 ↦ by
      have hn := A.norm_map (1 : ℂ); rw [h0, norm_zero, norm_one] at hn; exact zero_ne_one hn
    have hscale : ∀ x : M, A (1 : ℂ) • (x : FullFockSpace n) = (Veq x : FullFockSpace n) :=
      fun x ↦ by
        have h1 := congrArg (ridIsometry ℂ (FullFockSpace n)) (hA x)
        change ridIsometry ℂ (FullFockSpace n) (congrIsometry (.refl ℂ (FullFockSpace n)) A
          (fockCoinvDilation M x)) = ridIsometry ℂ (FullFockSpace n) (fockCoinvDilation M' (Veq x))
          at h1
        simpa [fockCoinvDilation_apply] using h1
    refine le_antisymm (fun x hx ↦ ?_) (fun y hy ↦ ?_)
    · have hmem : A (1 : ℂ) • x ∈ M' := by rw [hscale ⟨x, hx⟩]; exact (Veq ⟨x, hx⟩).2
      have := M'.smul_mem (A (1 : ℂ))⁻¹ hmem
      rwa [smul_smul, inv_mul_cancel₀ hA1_ne, one_smul] at this
    · let x : M := Veq.symm ⟨y, hy⟩
      have hEq : A (1 : ℂ) • (x : FullFockSpace n) = y := by
        rw [hscale x]; exact congrArg Subtype.val (Veq.apply_symm_apply ⟨y, hy⟩)
      rw [← hEq]; exact M.smul_mem (A (1 : ℂ)) x.2

end RankOneDilations

end Papers.arxiv_2404_09073
