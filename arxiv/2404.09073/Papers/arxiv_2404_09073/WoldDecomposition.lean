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

public import Papers.arxiv_2404_09073.ModelCStar
public import Papers.arxiv_2404_09073.UniversalModel
public import PaperLib.Analysis.CStarAlgebra.Stinespring
public import PaperLib.Analysis.OperatorAlgebras.OperatorSpace.ArvesonExtension
public import Mathlib.Analysis.InnerProductSpace.ProdL2

import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.RingTheory.TwoSidedIdeal.Kernel
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Basic

/-!
# Completely Positive Maps on $\mathcal{S}$ and Wold Decomposition for $C^*(\mathbf{W})$

The unital completely contractive and completely positive map $\Psi_T$ on the operator system
$\mathcal{S} = \overline{\mathrm{span}}\{W_\alpha W_\beta^*\}$ for tuples in
$\overline{\mathcal{D}_{g^{-1}}^{\mathrm{pure}}(\mathcal{H})}$ (with the radial Berezin limit
formula for radially pure tuples), $*$-cyclic subspaces, Cuntz-type $*$-representations, and the
$C^*$-algebra Wold decomposition for unital $*$-representations of $C^*(\mathbf{W})$, from
Section 4 of Gelu Popescu, *Noncommutative domains, universal operator models, and operator
algebras, II* (`arXiv:2404.09073v1`), verified under standard Lean axioms.

## Source correspondence

* Gelu Popescu, *Noncommutative domains, universal operator models, and operator algebras, II*,
  `arXiv:2404.09073v1`: Theorem 4.1 and Theorem 4.2.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_09073

open Filter Topology ContinuousLinearMap HilbertTensor PaperLib
open scoped InnerProductSpace InnerProduct ComplexConjugate ComplexOrder ENNReal NNReal CStarAlgebra

universe u v w

/-! ### Orthogonal Direct Sums of Operators, Tuples, and Representations -/

section DirectSum

variable {E : Type u} {F : Type v}
variable [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable [NormedAddCommGroup F] [InnerProductSpace ℂ F]
private theorem withLpProd_ext {α β : Type*} {x y : WithLp 2 (α × β)}
    (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y :=
  WithLp.ofLp_injective 2 (Prod.ext h1 h2)

/-- Block-diagonal bounded operator $A \oplus B$ on `WithLp 2 (E × F)`. -/
noncomputable def directSumOp (A : E →L[ℂ] E) (B : F →L[ℂ] F) :
    WithLp 2 (E × F) →L[ℂ] WithLp 2 (E × F) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ WithLp.toLp 2 (A x.fst, B x.snd)
      map_add' := fun _ _ ↦ withLpProd_ext (by simp) (by simp)
      map_smul' := fun _ _ ↦ withLpProd_ext (by simp) (by simp) }
    (max ‖A‖ ‖B‖) fun x ↦ by
      change ‖WithLp.toLp 2 (A x.fst, B x.snd)‖ ≤ max ‖A‖ ‖B‖ * ‖x‖
      have hsq : ‖WithLp.toLp 2 (A x.fst, B x.snd)‖ ^ 2 ≤ (max ‖A‖ ‖B‖ * ‖x‖) ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2, mul_pow, WithLp.prod_norm_sq_eq_of_L2, mul_add]
        refine add_le_add ?_ ?_ <;> rw [← mul_pow] <;>
          exact pow_le_pow_left₀ (norm_nonneg _) ((ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right (by first | exact le_max_left _ _ | exact le_max_right _ _)
              (norm_nonneg _))) 2
      nlinarith [norm_nonneg (WithLp.toLp 2 (A x.fst, B x.snd)),
        mul_nonneg ((norm_nonneg A).trans (le_max_left ‖A‖ ‖B‖)) (norm_nonneg x)]
@[simp] theorem directSumOp_apply (A : E →L[ℂ] E) (B : F →L[ℂ] F) (x : WithLp 2 (E × F)) :
    directSumOp A B x = WithLp.toLp 2 (A x.fst, B x.snd) := by rfl
@[simp] theorem directSumOp_zero : directSumOp (0 : E →L[ℂ] E) (0 : F →L[ℂ] F) = 0 :=
  ContinuousLinearMap.ext fun _ ↦ withLpProd_ext rfl rfl
@[simp] theorem directSumOp_one : directSumOp (1 : E →L[ℂ] E) (1 : F →L[ℂ] F) = 1 :=
  ContinuousLinearMap.ext fun _ ↦ withLpProd_ext rfl rfl
theorem directSumOp_add (A₁ A₂ : E →L[ℂ] E) (B₁ B₂ : F →L[ℂ] F) :
    directSumOp (A₁ + A₂) (B₁ + B₂) = directSumOp A₁ B₁ + directSumOp A₂ B₂ :=
  ContinuousLinearMap.ext fun _ ↦ withLpProd_ext rfl rfl
theorem directSumOp_smul (c : ℂ) (A : E →L[ℂ] E) (B : F →L[ℂ] F) :
    directSumOp (c • A) (c • B) = c • directSumOp A B :=
  ContinuousLinearMap.ext fun _ ↦ withLpProd_ext rfl rfl
theorem directSumOp_mul (A₁ A₂ : E →L[ℂ] E) (B₁ B₂ : F →L[ℂ] F) :
    directSumOp (A₁ * A₂) (B₁ * B₂) = directSumOp A₁ B₁ * directSumOp A₂ B₂ :=
  ContinuousLinearMap.ext fun _ ↦ withLpProd_ext rfl rfl
theorem directSumOp_adjoint [CompleteSpace E] [CompleteSpace F] (A : E →L[ℂ] E) (B : F →L[ℂ] F) :
    (directSumOp A B)† = directSumOp (A†) (B†) :=
  ((ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun x y ↦ by
    simp only [directSumOp_apply, WithLp.prod_inner_apply]
    exact congrArg₂ (· + ·) (adjoint_inner_left A y.fst x.fst)
      (adjoint_inner_left B y.snd x.snd)).symm

/-- Direct sum $\pi_0 \oplus \pi_1$ of two unital $*$-representations of a $*$-algebra. -/
noncomputable def directSumRep {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    [CompleteSpace E] [CompleteSpace F]
    (π₀ : A →⋆ₐ[ℂ] (E →L[ℂ] E)) (π₁ : A →⋆ₐ[ℂ] (F →L[ℂ] F)) :
    A →⋆ₐ[ℂ] (WithLp 2 (E × F) →L[ℂ] WithLp 2 (E × F)) where
  toFun a := directSumOp (π₀ a) (π₁ a)
  map_one' := by simp
  map_mul' a b := by rw [map_mul, map_mul, directSumOp_mul]
  map_zero' := by simp
  map_add' a b := by rw [map_add, map_add, directSumOp_add]
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_smul, map_smul,
      map_one, map_one, directSumOp_smul, directSumOp_one]
  map_star' a := by
    rw [star_eq_adjoint, directSumOp_adjoint, ← star_eq_adjoint, ← star_eq_adjoint, map_star,
      map_star]
@[simp] theorem directSumRep_apply {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    [CompleteSpace E] [CompleteSpace F]
    (π₀ : A →⋆ₐ[ℂ] (E →L[ℂ] E)) (π₁ : A →⋆ₐ[ℂ] (F →L[ℂ] F)) (a : A) :
    directSumRep π₀ π₁ a = directSumOp (π₀ a) (π₁ a) := by rfl

/-- Canonical Hilbert-space unitary decomposition $K \simeq_{\ell^2} M \oplus M^\perp$. -/
noncomputable def orthogonalDirectSumEquiv {K : Type u} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] (M : Submodule ℂ K) [M.HasOrthogonalProjection] :
    K ≃ₗᵢ[ℂ] WithLp 2 (M × Mᗮ) where
  toFun x := WithLp.toLp 2 (M.orthogonalProjectionOnto x, Mᗮ.orthogonalProjectionOnto x)
  invFun z := (z.fst : K) + (z.snd : K)
  map_add' _ _ := withLpProd_ext (by simp) (by simp)
  map_smul' _ _ := withLpProd_ext (by simp) (by simp)
  left_inv x := by
    simp only [Submodule.orthogonalProjectionOnto_orthogonal]
    change (M.orthogonalProjectionOnto x : K) + (x - M.orthogonalProjectionOnto x) = x; abel
  right_inv z := withLpProd_ext
    (by change M.orthogonalProjectionOnto ((z.fst : K) + (z.snd : K)) = z.fst
        rw [map_add, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
          Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr z.snd.2, add_zero])
    (by change Mᗮ.orthogonalProjectionOnto ((z.fst : K) + (z.snd : K)) = z.snd
        rw [map_add, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
          Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr (M.le_orthogonal_orthogonal z.fst.2),
          zero_add])
  norm_map' x := by
    set u : M := M.orthogonalProjectionOnto x; set v : Mᗮ := Mᗮ.orthogonalProjectionOnto x
    change ‖WithLp.toLp 2 (u, v)‖ = ‖x‖
    have huv : (u : K) + (v : K) = x := by
      simp only [u, v, Submodule.orthogonalProjectionOnto_orthogonal]
      change (M.orthogonalProjectionOnto x : K) + (x - M.orthogonalProjectionOnto x) = x; abel
    nlinarith [norm_nonneg (WithLp.toLp 2 (u, v)), norm_nonneg x,
      show ‖WithLp.toLp 2 (u, v)‖ ^ 2 = ‖x‖ ^ 2 by
        rw [WithLp.prod_norm_sq_eq_of_L2, ← huv, sq, sq, sq,
          norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (v.2 u u.2)]; rfl]
@[simp] theorem orthogonalDirectSumEquiv_apply {K : Type u} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] (M : Submodule ℂ K) [M.HasOrthogonalProjection] (x : K) :
    orthogonalDirectSumEquiv M x =
      WithLp.toLp 2 (M.orthogonalProjectionOnto x, Mᗮ.orthogonalProjectionOnto x) := by rfl
@[simp] theorem orthogonalDirectSumEquiv_symm_apply {K : Type u} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] (M : Submodule ℂ K) [M.HasOrthogonalProjection]
    (z : WithLp 2 (M × Mᗮ)) : (orthogonalDirectSumEquiv M).symm z = (z.fst : K) + (z.snd : K) :=
  by rfl

end DirectSum

/-! ### Theorem 4.1: The Map $\Psi_T$ on the Operator System $\mathcal{S}$ -/

section TheoremPure

variable {n : ℕ} {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The closed linear span $\mathcal{S} = \overline{\mathrm{span}}\{W_\alpha W_\beta^*\}$ is an
operator system inside $\mathcal{B}(F^2(H_n))$. -/
theorem wordStarSpan_isOperatorSystem (b : FreeMonoid (Fin n) → ℝ)
    (hb : HasPositiveBoundedWeights b) : Submodule.IsOperatorSystem (wordStarSpan b hb) :=
  ⟨one_mem_wordStarSpan b hb, fun _ hX ↦ star_mem_wordStarSpan b hb hX⟩
private theorem tendsto_wordOp_of_tendsto_pi {ι : Type*} {l : Filter ι}
    {S : ι → Fin n → (H →L[ℂ] H)} {T : Fin n → (H →L[ℂ] H)}
    (hS : Tendsto S l (𝓝 T)) (α : FreeMonoid (Fin n)) :
    Tendsto (fun m ↦ wordOp (S m) α) l (𝓝 (wordOp T α)) := by
  induction α using FreeMonoid.mulRecOn with
  | one => simpa only [wordOp_one] using tendsto_const_nhds
  | of_mul i α ih => simpa only [wordOp_mul, wordOp_of] using ((tendsto_pi_nhds.mp hS) i).mul ih
private theorem tendsto_wordOp_mul_adjoint_of_tendsto_pi {ι : Type*} {l : Filter ι}
    {S : ι → Fin n → (H →L[ℂ] H)} {T : Fin n → (H →L[ℂ] H)}
    (hS : Tendsto S l (𝓝 T)) (α β : FreeMonoid (Fin n)) :
    Tendsto (fun m ↦ wordOp (S m) α * (wordOp (S m) β)†) l (𝓝 (wordOp T α * (wordOp T β)†)) :=
  (tendsto_wordOp_of_tendsto_pi hS α).mul
    ((ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := H) (F := H)).continuous.continuousAt.tendsto.comp
      (tendsto_wordOp_of_tendsto_pi hS β))

/-- Berezin-kernel compression $X \mapsto K_{g,S}^* (X \otimes I_{\mathcal{D}_S}) K_{g,S}$ for a
pure tuple $S$. -/
noncomputable def berezinCompression (b : FreeMonoid (Fin n) → ℝ)
    (hb : HasPositiveBoundedWeights b) (S : Fin n → (H →L[ℂ] H)) (hS : IsPureTuple b S) :
    (FullFockSpace n →L[ℂ] FullFockSpace n) →CP (H →L[ℂ] H) :=
  have := (isClosed_defectSpace b S).completeSpace_coe
  CStarAlgebra.compressionCP
    (includeLeftStarAlgHom ℂ (FullFockSpace n) (defectSpace b S)).toNonUnitalStarAlgHom
    (berezinKernel b hb.nonneg S hS.inNoncommDomain)
theorem berezinCompression_apply (b : FreeMonoid (Fin n) → ℝ)
    (hb : HasPositiveBoundedWeights b) (S : Fin n → (H →L[ℂ] H)) (hS : IsPureTuple b S)
    (X : FullFockSpace n →L[ℂ] FullFockSpace n) :
    berezinCompression b hb S hS X = (berezinKernel b hb.nonneg S hS.inNoncommDomain)† ∘L
      mapL X (.id ℂ (defectSpace b S)) ∘L berezinKernel b hb.nonneg S hS.inNoncommDomain := by
  have := (isClosed_defectSpace b S).completeSpace_coe
  unfold berezinCompression; rw [CStarAlgebra.compressionCP_apply]
  simp only [StarAlgHom.coe_toNonUnitalStarAlgHom, includeLeftStarAlgHom_apply]
theorem berezinCompression_one (b : FreeMonoid (Fin n) → ℝ)
    (hb : HasPositiveBoundedWeights b) (S : Fin n → (H →L[ℂ] H)) (hS : IsPureTuple b S) :
    berezinCompression b hb S hS 1 = 1 := by
  have := (isClosed_defectSpace b S).completeSpace_coe
  rw [berezinCompression_apply, one_def, mapL_id_id, id_comp,
    ← toContinuousLinearMap_berezinLinearIsometry b hb S hS]
  exact (berezinLinearIsometry b hb S hS).adjoint_comp_self
theorem berezinCompression_wordOp_mul_adjoint (b : FreeMonoid (Fin n) → ℝ)
    (hb : HasPositiveBoundedWeights b) (S : Fin n → (H →L[ℂ] H)) (hS : IsPureTuple b S)
    (α β : FreeMonoid (Fin n)) :
    berezinCompression b hb S hS
        (wordOp (weightedLeftCreation b hb) α * (wordOp (weightedLeftCreation b hb) β)†) =
      wordOp S α * (wordOp S β)† := by
  have := (isClosed_defectSpace b S).completeSpace_coe
  let K := berezinLinearIsometry b hb S hS; have hK := berezinLinearIsometry_intertwines b hb S hS
  have hα : wordOp S α ∘L K.toContinuousLinearMap† = K.toContinuousLinearMap† ∘L
      mapL (wordOp (weightedLeftCreation b hb) α) (.id ℂ (defectSpace b S)) := by
    simpa only [adjoint_comp, adjoint_adjoint, adjoint_mapL_id_right] using
      congrArg adjoint (wordOp_adjoint_intertwine_of_intertwine b hb S K hK α)
  rw [berezinCompression_apply, ← toContinuousLinearMap_berezinLinearIsometry b hb S hS, mul_def,
    ← id_comp (.id ℂ (defectSpace b S)), mapL_comp, comp_assoc,
    ← wordOp_adjoint_intertwine_of_intertwine b hb S K hK β, ← comp_assoc, ← hα,
    comp_assoc, ← comp_assoc (K.toContinuousLinearMap†), K.adjoint_comp_self, one_def, id_comp,
    mul_def]
theorem berezinCompression_norm_le (b : FreeMonoid (Fin n) → ℝ)
    (hb : HasPositiveBoundedWeights b) (S : Fin n → (H →L[ℂ] H)) (hS : IsPureTuple b S)
    (X : FullFockSpace n →L[ℂ] FullFockSpace n) : ‖berezinCompression b hb S hS X‖ ≤ ‖X‖ := by
  have h := (berezinCompression b hb S hS).norm_apply_le X
  rw [berezinCompression_one] at h; exact h.trans (mul_le_of_le_one_left (norm_nonneg X) norm_id_le)
private lemma tendsto_finset_sum' {ι α E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] {l : Filter ι} {s : Finset α} {f : α → ι → E} {g : α → E}
    (h : ∀ a ∈ s, Tendsto (f a) l (𝓝 (g a))) :
    Tendsto (fun m ↦ ∑ a ∈ s, f a m) l (𝓝 (∑ a ∈ s, g a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun b hb ↦ h b (Finset.mem_insert_of_mem hb))
private theorem tendsto_matrixNorm_of_entrywise {ι : Type*} {l : Filter ι} {p q : ℕ}
    {M : ι → Matrix (Fin p) (Fin q) (H →L[ℂ] H)} {N : Matrix (Fin p) (Fin q) (H →L[ℂ] H)}
    (h : ∀ i j, Tendsto (fun m ↦ M m i j) l (𝓝 (N i j))) :
    Tendsto (fun m ↦ OperatorSpace.matrixNorm ℂ p q (M m)) l
      (𝓝 (OperatorSpace.matrixNorm ℂ p q N)) := by
  have hdiff : Tendsto (fun m ↦
      ‖OpMatrix.ofMatrix (𝕜 := ℂ) (M m) - OpMatrix.ofMatrix (𝕜 := ℂ) N‖) l (𝓝 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ OperatorSpace.matrixNorm_le_sum_norm (M m - N))
      (by simpa using tendsto_finset_sum' fun i _ ↦
        tendsto_finset_sum' fun j _ ↦ tendsto_iff_norm_sub_tendsto_zero.mp (h i j))
  exact (tendsto_iff_norm_sub_tendsto_zero.mpr hdiff).norm
private noncomputable def wordSpan₀ (b : FreeMonoid (Fin n) → ℝ)
    (hb : HasPositiveBoundedWeights b) : Submodule ℂ (FullFockSpace n →L[ℂ] FullFockSpace n) :=
  Submodule.span ℂ {X | ∃ α β : FreeMonoid (Fin n),
    X = wordOp (weightedLeftCreation b hb) α * (wordOp (weightedLeftCreation b hb) β)†}
private theorem wordSpan₀_le (b : FreeMonoid (Fin n) → ℝ) (hb : HasPositiveBoundedWeights b) :
    wordSpan₀ b hb ≤ wordStarSpan b hb := by
  rw [wordStarSpan_def]; exact Submodule.le_topologicalClosure _
private theorem mem_closure_wordSpan₀ {b : FreeMonoid (Fin n) → ℝ}
    {hb : HasPositiveBoundedWeights b} (A : wordStarSpan b hb) :
    (A : FullFockSpace n →L[ℂ] FullFockSpace n) ∈ closure (wordSpan₀ b hb : Set _) :=
  (Set.ext_iff.mp (congrArg SetLike.coe (wordStarSpan_def b hb)) A.1).mp A.2

omit [CompleteSpace H] in
/-- Uniqueness of a continuous linear map on `wordStarSpan b hb` prescribed on $W_\alpha W_\beta^*$.
-/
theorem eq_of_map_wordOp_mul_adjoint (b : FreeMonoid (Fin n) → ℝ)
    (hb : HasPositiveBoundedWeights b) (Ψ₁ Ψ₂ : wordStarSpan b hb →L[ℂ] (H →L[ℂ] H))
    (h : ∀ α β : FreeMonoid (Fin n),
      Ψ₁ ⟨wordOp (weightedLeftCreation b hb) α * (wordOp (weightedLeftCreation b hb) β)†,
          wordOp_mul_adjoint_mem_wordStarSpan b hb α β⟩ =
        Ψ₂ ⟨wordOp (weightedLeftCreation b hb) α * (wordOp (weightedLeftCreation b hb) β)†,
          wordOp_mul_adjoint_mem_wordStarSpan b hb α β⟩) : Ψ₁ = Ψ₂ := by
  have hS₀_eq : ∀ X (hX : X ∈ wordSpan₀ b hb),
      Ψ₁ ⟨X, wordSpan₀_le b hb hX⟩ = Ψ₂ ⟨X, wordSpan₀_le b hb hX⟩ := fun X hX ↦
    Submodule.span_induction (by rintro _ ⟨α, β, rfl⟩; exact h α β)
      (Ψ₁.map_zero.trans Ψ₂.map_zero.symm)
      (fun x y _ _ hx hy ↦ (Ψ₁.map_add ⟨x, _⟩ ⟨y, _⟩).trans
        ((congrArg₂ (· + ·) hx hy).trans (Ψ₂.map_add ⟨x, _⟩ ⟨y, _⟩).symm))
      (fun c x _ hx ↦ (Ψ₁.map_smul c ⟨x, _⟩).trans
        ((congrArg (c • ·) hx).trans (Ψ₂.map_smul c ⟨x, _⟩).symm)) hX
  ext1 A
  obtain ⟨u, huS₀, huA⟩ := mem_closure_iff_seq_limit.mp (mem_closure_wordSpan₀ A)
  have huA' : Tendsto (fun m ↦ (⟨u m, wordSpan₀_le b hb (huS₀ m)⟩ : wordStarSpan b hb))
      atTop (𝓝 A) := tendsto_subtype_rng.mpr huA
  exact tendsto_nhds_unique (Ψ₁.continuous.continuousAt.tendsto.comp huA')
    ((Ψ₂.continuous.continuousAt.tendsto.comp huA').congr fun m ↦ (hS₀_eq (u m) (huS₀ m)).symm)
private theorem exists_tendsto_berezin_of_tendsto_pure {b : FreeMonoid (Fin n) → ℝ}
    (hb : HasPositiveBoundedWeights b) {T : Fin n → (H →L[ℂ] H)}
    (S : ℕ → Fin n → (H →L[ℂ] H)) (hSpure : ∀ m, IsPureTuple b (S m))
    (hSlim : Tendsto S atTop (𝓝 T)) :
    ∀ A : wordStarSpan b hb, ∃ L : H →L[ℂ] H,
      Tendsto (fun m ↦ berezinCompression b hb (S m) (hSpure m) A.1) atTop (𝓝 L) := by
  let Φ (m : ℕ) := berezinCompression b hb (S m) (hSpure m)
  have hS₀_conv : ∀ X ∈ wordSpan₀ b hb, ∃ L : H →L[ℂ] H, Tendsto (fun m ↦ Φ m X) atTop (𝓝 L) :=
    fun X hX ↦ Submodule.span_induction
      (by rintro _ ⟨α, β, rfl⟩; exact ⟨wordOp T α * (wordOp T β)†,
        (tendsto_wordOp_mul_adjoint_of_tendsto_pi hSlim α β).congr fun m ↦
          (berezinCompression_wordOp_mul_adjoint b hb (S m) (hSpure m) α β).symm⟩)
      ⟨0, by simp only [map_zero]; exact tendsto_const_nhds⟩
      (by rintro x y _ _ ⟨Lx, hLx⟩ ⟨Ly, hLy⟩
          exact ⟨Lx + Ly, by simp only [map_add]; exact hLx.add hLy⟩)
      (by rintro c x _ ⟨Lx, hLx⟩
          exact ⟨c • Lx, by simp only [map_smul]; exact hLx.const_smul c⟩) hX
  intro A; refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_)
  obtain ⟨Y, hYS₀, hAY⟩ :=
    Metric.mem_closure_iff.mp (mem_closure_wordSpan₀ A) (ε / 3) (by positivity)
  obtain ⟨LY, hLY⟩ := hS₀_conv Y hYS₀
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hLY.cauchySeq (ε / 3) (by positivity)
  refine ⟨N, fun m hm k hk ↦ ?_⟩; rw [dist_eq_norm]
  have h1 := berezinCompression_norm_le b hb (S m) (hSpure m) (A.1 - Y)
  have h2 := berezinCompression_norm_le b hb (S k) (hSpure k) (Y - A.1)
  have hAY' : ‖A.1 - Y‖ < ε / 3 := by rwa [← dist_eq_norm]
  have hYA' : ‖Y - A.1‖ < ε / 3 := by rwa [norm_sub_rev]
  have hmk : ‖Φ m Y - Φ k Y‖ < ε / 3 := by rw [← dist_eq_norm]; exact hN m hm k hk
  have hsplit : Φ m A.1 - Φ k A.1 = Φ m (A.1 - Y) + (Φ m Y - Φ k Y) + Φ k (Y - A.1) := by
    rw [map_sub, map_sub]; abel
  linarith [(show ‖Φ m A.1 - Φ k A.1‖ ≤ ‖Φ m (A.1 - Y)‖ + ‖Φ m Y - Φ k Y‖ + ‖Φ k (Y - A.1)‖ by
    rw [hsplit]; exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl))]

/-- Theorem 4.1: If $g$ is admissible and
$T \in \overline{\mathcal{D}_{g^{-1}}^{\mathrm{pure}}(\mathcal{H})}$, there exists a unique
unital completely contractive and completely positive continuous linear map
$\Psi_T : \mathcal{S} \to B(\mathcal{H})$ with $\Psi_T(W_\alpha W_\beta^*) = T_\alpha T_\beta^*$
for all $\alpha, \beta \in \mathbb{F}_n^+$. -/
theorem theorem_pure_ucp_map {b : FreeMonoid (Fin n) → ℝ}
    (hb : HasPositiveBoundedWeights b) {T : Fin n → (H →L[ℂ] H)}
    (hT : T ∈ closure {S : Fin n → (H →L[ℂ] H) | IsPureTuple b S}) :
    ∃! Ψ : wordStarSpan b hb →L[ℂ] (H →L[ℂ] H),
      (∀ α β : FreeMonoid (Fin n),
        Ψ ⟨wordOp (weightedLeftCreation b hb) α * (wordOp (weightedLeftCreation b hb) β)†,
          wordOp_mul_adjoint_mem_wordStarSpan b hb α β⟩ = wordOp T α * (wordOp T β)†) ∧
      Ψ ⟨1, one_mem_wordStarSpan b hb⟩ = 1 ∧
      (∀ (p q : ℕ) (X : Matrix (Fin p) (Fin q) (wordStarSpan b hb)),
        OperatorSpace.matrixNorm ℂ p q (X.map Ψ) ≤
          OperatorSpace.matrixNorm ℂ p q (X.map (wordStarSpan b hb).subtype)) ∧
      Submodule.IsCompletelyPositiveOn (wordStarSpan b hb) Ψ.toLinearMap := by
  obtain ⟨S, hSpure, hSlim⟩ := mem_closure_iff_seq_limit.mp hT
  choose ψ hψ using exists_tendsto_berezin_of_tendsto_pure hb S hSpure hSlim
  let Ψ : wordStarSpan b hb →L[ℂ] (H →L[ℂ] H) :=
    { toFun := ψ
      map_add' := fun A B ↦ tendsto_nhds_unique (hψ (A + B)) (((hψ A).add (hψ B)).congr fun m ↦
        (map_add (berezinCompression b hb (S m) (hSpure m)) A.1 B.1).symm)
      map_smul' := fun c A ↦ tendsto_nhds_unique (hψ (c • A)) (((hψ A).const_smul c).congr fun m ↦
        (map_smul (berezinCompression b hb (S m) (hSpure m)) c A.1).symm)
      cont := (LipschitzWith.of_dist_le_mul (K := 1) fun A B ↦ by
        rw [NNReal.coe_one, one_mul, dist_eq_norm, Subtype.dist_eq, dist_eq_norm]
        exact le_of_tendsto ((hψ A).sub (hψ B)).norm (Eventually.of_forall fun m ↦ by
          rw [← map_sub]; exact berezinCompression_norm_le b hb (S m) (hSpure m) (A.1 - B.1))
        ).continuous }
  have hΨ_gen : ∀ α β, Ψ ⟨wordOp (weightedLeftCreation b hb) α *
      (wordOp (weightedLeftCreation b hb) β)†, wordOp_mul_adjoint_mem_wordStarSpan b hb α β⟩ =
      wordOp T α * (wordOp T β)† := fun α β ↦
    tendsto_nhds_unique (hψ ⟨_, wordOp_mul_adjoint_mem_wordStarSpan b hb α β⟩)
      ((tendsto_wordOp_mul_adjoint_of_tendsto_pi hSlim α β).congr fun m ↦
        (berezinCompression_wordOp_mul_adjoint b hb (S m) (hSpure m) α β).symm)
  refine ⟨Ψ, ⟨hΨ_gen, tendsto_nhds_unique (hψ ⟨1, one_mem_wordStarSpan b hb⟩)
      (tendsto_const_nhds.congr fun m ↦ (berezinCompression_one b hb (S m) (hSpure m)).symm),
    fun p q X ↦ le_of_tendsto (tendsto_matrixNorm_of_entrywise fun i j ↦ hψ (X i j))
      (Eventually.of_forall fun m ↦
        (ContinuousLinearMap.isCompleteContraction_iff_forall_matrixNorm_le
          (berezinCompression b hb (S m) (hSpure m)).toContinuousLinearMap).mp
          ((berezinCompression b hb (S m) (hSpure m)).isCompleteContraction_of_map_one
            (berezinCompression_one b hb (S m) (hSpure m))) p q
          (X.map (wordStarSpan b hb).subtype)),
    fun k M hM ↦ ?_⟩, fun Ψ' hΨ' ↦
      eq_of_map_wordOp_mul_adjoint b hb Ψ' Ψ fun α β ↦ (hΨ'.1 α β).trans (hΨ_gen α β).symm⟩
  rw [CStarMatrix.clm_nonneg_iff_blockCLM]; intro ξ
  have hsum : Tendsto (fun m ↦ ∑ p : Fin k, ∑ q : Fin k,
      ⟪ξ p, berezinCompression b hb (S m) (hSpure m) (M p q).1 (ξ q)⟫_ℂ) atTop
      (𝓝 (∑ p : Fin k, ∑ q : Fin k, ⟪ξ p, (M.map Ψ.toLinearMap) p q (ξ q)⟫_ℂ)) :=
    tendsto_finset_sum' fun p _ ↦ tendsto_finset_sum' fun q _ ↦
      (innerSL ℂ (ξ p)).continuous.continuousAt.tendsto.comp
        ((ContinuousLinearMap.apply ℂ H (ξ q)).continuous.continuousAt.tendsto.comp (hψ (M p q)))
  have hnn (m : ℕ) : 0 ≤ ∑ p : Fin k, ∑ q : Fin k,
      ⟪ξ p, berezinCompression b hb (S m) (hSpure m) (M p q).1 (ξ q)⟫_ℂ :=
    (CStarMatrix.clm_nonneg_iff_blockCLM ((M.map (wordStarSpan b hb).subtype).map
      (berezinCompression b hb (S m) (hSpure m)).toLinearMap)).mp
      ((berezinCompression b hb (S m) (hSpure m)).map_cstarMatrix_nonneg _ hM) ξ
  exact Complex.le_def.mpr ⟨ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp hsum)
      (Eventually.of_forall fun m ↦ (Complex.le_def.mp (hnn m)).1),
    (tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp hsum)
      (tendsto_const_nhds.congr fun m ↦ (Complex.le_def.mp (hnn m)).2)).symm⟩

/-- Every radially pure $n$-tuple lies in the closure of the pure tuples. -/
theorem mem_closure_pure_of_isRadiallyPureTuple {b : FreeMonoid (Fin n) → ℝ}
    {T : Fin n → (H →L[ℂ] H)} (hT : IsRadiallyPureTuple b T) :
    T ∈ closure {S : Fin n → (H →L[ℂ] H) | IsPureTuple b S} := by
  obtain ⟨δ, _, hδ1, hpure⟩ := (isRadiallyPureTuple_iff b T).mp hT
  have hlim : Tendsto (fun r : ℝ ↦ fun i : Fin n ↦ (r : ℂ) • T i)
      (nhdsWithin 1 (Set.Iio 1)) (𝓝 T) := tendsto_pi_nhds.mpr fun i ↦ by
    have h1 : Tendsto (fun r : ℝ ↦ (r : ℂ) • T i) (nhdsWithin 1 (Set.Iio 1)) (𝓝 ((1 : ℂ) • T i)) :=
      (Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).smul
        tendsto_const_nhds
    rwa [one_smul] at h1
  have : (nhdsWithin (1 : ℝ) (Set.Iio 1)).NeBot := nhdsLT_neBot 1
  exact mem_closure_of_tendsto hlim
    (Filter.mem_of_superset (Ioo_mem_nhdsLT hδ1) fun r hr ↦ hpure r hr.1 hr.2)

/-- Second clause of Theorem 4.1: for a radially pure $n$-tuple $T$,
$\Psi_T(A) = \lim_{r \to 1^-} K_{g, rT}^* (A \otimes I) K_{g, rT}$ in operator norm for every
$A \in \mathcal{S}$. -/
theorem theorem_pure_ucp_map_radiallyPure {b : FreeMonoid (Fin n) → ℝ}
    (hb : HasPositiveBoundedWeights b) {T : Fin n → (H →L[ℂ] H)}
    (hT : IsRadiallyPureTuple b T) (Ψ : wordStarSpan b hb →L[ℂ] (H →L[ℂ] H))
    (hΨ : ∀ α β : FreeMonoid (Fin n),
      Ψ ⟨wordOp (weightedLeftCreation b hb) α * (wordOp (weightedLeftCreation b hb) β)†,
        wordOp_mul_adjoint_mem_wordStarSpan b hb α β⟩ = wordOp T α * (wordOp T β)†) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
      ∃ hpure : ∀ r : ℝ, δ < r → r < 1 → IsPureTuple b (fun i ↦ (r : ℂ) • T i),
        ∀ A : wordStarSpan b hb,
          Tendsto (fun r : Set.Ioo δ 1 ↦
            berezinCompression b hb (fun i ↦ (r.1 : ℂ) • T i) (hpure r.1 r.2.1 r.2.2) A.1)
            (Filter.comap Subtype.val (nhdsWithin 1 (Set.Iio 1))) (𝓝 (Ψ A)) := by
  obtain ⟨δ, hδ0, hδ1, hpure⟩ := (isRadiallyPureTuple_iff b T).mp hT
  refine ⟨δ, hδ0, hδ1, hpure, fun A ↦ ?_⟩
  let l : Filter (Set.Ioo δ 1) := Filter.comap Subtype.val (nhdsWithin 1 (Set.Iio 1))
  let Φ (r : Set.Ioo δ 1) := berezinCompression b hb (fun i ↦ (r.1 : ℂ) • T i)
    (hpure r.1 r.2.1 r.2.2)
  have hr_lim : Tendsto (fun r : Set.Ioo δ 1 ↦ fun i : Fin n ↦ (r.1 : ℂ) • T i) l (𝓝 T) :=
    tendsto_pi_nhds.mpr fun i ↦ by
      have h1 : Tendsto (fun r : ℝ ↦ (r : ℂ) • T i) (nhdsWithin 1 (Set.Iio 1))
          (𝓝 ((1 : ℂ) • T i)) :=
        (Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).smul
          tendsto_const_nhds
      rw [one_smul] at h1; exact h1.comp tendsto_comap
  have hS₀_tend : ∀ X (hX : X ∈ wordSpan₀ b hb),
      Tendsto (fun r ↦ Φ r X) l (𝓝 (Ψ ⟨X, wordSpan₀_le b hb hX⟩)) := fun X hX ↦
    Submodule.span_induction
      (by rintro _ ⟨α, β, rfl⟩; rw [hΨ α β]
          exact (tendsto_wordOp_mul_adjoint_of_tendsto_pi hr_lim α β).congr fun r ↦
            (berezinCompression_wordOp_mul_adjoint b hb _ _ α β).symm)
      (by rw [show Ψ ⟨0, wordSpan₀_le b hb (wordSpan₀ b hb).zero_mem⟩ = 0 from Ψ.map_zero]
          simp only [map_zero]; exact tendsto_const_nhds)
      (fun x y hx hy ihx ihy ↦ by
        rw [show Ψ ⟨x + y, _⟩ = Ψ ⟨x, wordSpan₀_le b hb hx⟩ + Ψ ⟨y, wordSpan₀_le b hb hy⟩
          from Ψ.map_add ⟨x, _⟩ ⟨y, _⟩]; simp only [map_add]; exact ihx.add ihy)
      (fun c x hx ihx ↦ by
        rw [show Ψ ⟨c • x, _⟩ = c • Ψ ⟨x, wordSpan₀_le b hb hx⟩ from Ψ.map_smul c ⟨x, _⟩]
        simp only [map_smul]; exact ihx.const_smul c) hX
  have hΨ_le : ∀ X : wordStarSpan b hb, ‖Ψ X‖ ≤ ‖X.1‖ := fun X ↦ by
    obtain ⟨Ψ₀, hΨ₀, -⟩ := theorem_pure_ucp_map hb (mem_closure_pure_of_isRadiallyPureTuple hT)
    rw [eq_of_map_wordOp_mul_adjoint b hb Ψ Ψ₀ fun α β ↦ (hΨ α β).trans (hΨ₀.1 α β).symm]
    have h1 := hΨ₀.2.2.1 1 1 (Matrix.of fun _ _ ↦ X)
    change OperatorSpace.matrixNorm ℂ 1 1 (Matrix.of fun _ _ ↦ Ψ₀ X) ≤
      OperatorSpace.matrixNorm ℂ 1 1 (Matrix.of fun _ _ ↦ X.1) at h1
    rwa [OperatorSpace.matrixNorm_one_one, OperatorSpace.matrixNorm_one_one] at h1
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨Y, hYS₀, hAY⟩ :=
    Metric.mem_closure_iff.mp (mem_closure_wordSpan₀ A) (ε / 3) (by positivity)
  have hAY' : ‖A.1 - Y‖ < ε / 3 := by rwa [← dist_eq_norm]
  filter_upwards [Metric.tendsto_nhds.mp (hS₀_tend Y hYS₀) (ε / 3) (by positivity)] with r hr
  rw [dist_eq_norm] at hr ⊢
  have h1 := berezinCompression_norm_le b hb (fun i ↦ (r.1 : ℂ) • T i) (hpure r.1 r.2.1 r.2.2)
    (A.1 - Y)
  have h2 : ‖Ψ (⟨Y, wordSpan₀_le b hb hYS₀⟩ - A)‖ ≤ ‖A.1 - Y‖ := by
    have hle := hΨ_le (⟨Y, wordSpan₀_le b hb hYS₀⟩ - A)
    change ‖Ψ _‖ ≤ ‖Y - A.1‖ at hle; rwa [norm_sub_rev] at hle
  have hsplit : Φ r A.1 - Ψ A = Φ r (A.1 - Y) + (Φ r Y - Ψ ⟨Y, wordSpan₀_le b hb hYS₀⟩) +
      Ψ (⟨Y, wordSpan₀_le b hb hYS₀⟩ - A) := by
    rw [map_sub, Ψ.map_sub ⟨Y, wordSpan₀_le b hb hYS₀⟩ A]; abel
  linarith [(show ‖Φ r A.1 - Ψ A‖ ≤ ‖Φ r (A.1 - Y)‖ + ‖Φ r Y - Ψ ⟨Y, wordSpan₀_le b hb hYS₀⟩‖ +
      ‖Ψ (⟨Y, wordSpan₀_le b hb hYS₀⟩ - A)‖ by
    rw [hsplit]; exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl))]

end TheoremPure

/-! ### $*$-Cyclic Subspaces, Cuntz-Type Representations, and Representation Equivalence -/

section RepDefinitions

variable {n : ℕ} {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- The unital $C^*$-algebra $C^*(\mathcal{Y})$ generated by $\mathcal{Y} \subset B(\mathcal{K})$.
-/
noncomputable def cstarAlgGenerated (Y : Set (K →L[ℂ] K)) : StarSubalgebra ℂ (K →L[ℂ] K) :=
  (StarAlgebra.adjoin ℂ Y).topologicalClosure
theorem cstarAlgGenerated_def (Y : Set (K →L[ℂ] K)) :
    cstarAlgGenerated Y = (StarAlgebra.adjoin ℂ Y).topologicalClosure := by rfl

/-- A subspace $M \subseteq \mathcal{K}$ is $*$-cyclic for $\mathcal{Y} \subset B(\mathcal{K})$
if $\overline{\mathrm{span}}\{X h : X \in C^*(\mathcal{Y}),\, h \in M\} = \mathcal{K}$. -/
def IsStarCyclicFor (Y : Set (K →L[ℂ] K)) (M : Submodule ℂ K) : Prop :=
  (Submodule.span ℂ {z : K | ∃ X ∈ cstarAlgGenerated Y, ∃ h ∈ M, X h = z}).topologicalClosure = ⊤
@[simp] theorem isStarCyclicFor_iff (Y : Set (K →L[ℂ] K)) (M : Submodule ℂ K) :
    IsStarCyclicFor Y M ↔
      (Submodule.span ℂ {z : K | ∃ X ∈ cstarAlgGenerated Y, ∃ h ∈ M, X h = z}).topologicalClosure =
        ⊤ := Iff.rfl

section ModelReps
variable {b : FreeMonoid (Fin n) → ℝ} {hb : HasPositiveBoundedWeights b}

/-- The $n$-tuple $(\pi(W_1), \dots, \pi(W_n))$ associated with a unital $*$-representation
$\pi : C^*(\mathbf{W}) \to B(\mathcal{K})$. -/
noncomputable def repTuple (π : modelCStarAlg b hb →⋆ₐ[ℂ] (K →L[ℂ] K)) (i : Fin n) : K →L[ℂ] K :=
  π ⟨weightedLeftCreation b hb i, weightedLeftCreation_mem_modelCStarAlg b hb i⟩
@[simp] theorem repTuple_apply (π : modelCStarAlg b hb →⋆ₐ[ℂ] (K →L[ℂ] K)) (i : Fin n) :
    repTuple π i =
      π ⟨weightedLeftCreation b hb i, weightedLeftCreation_mem_modelCStarAlg b hb i⟩ := by rfl
theorem wordOp_repTuple (π : modelCStarAlg b hb →⋆ₐ[ℂ] (K →L[ℂ] K)) (α : FreeMonoid (Fin n)) :
    wordOp (repTuple π) α = π ⟨wordOp (weightedLeftCreation b hb) α,
      wordOp_mem_modelCStarAlg b hb α⟩ := by
  induction α using FreeMonoid.mulRecOn with
  | one =>
    rw [wordOp_one, show (⟨wordOp (weightedLeftCreation b hb) 1, wordOp_mem_modelCStarAlg b hb 1⟩ :
      modelCStarAlg b hb) = 1 from Subtype.ext (wordOp_one _), map_one]
  | of_mul i α ih =>
    rw [wordOp_mul, wordOp_of, ih, repTuple_apply, ← map_mul]; congr 1
    exact Subtype.ext (by
      change weightedLeftCreation b hb i * wordOp (weightedLeftCreation b hb) α =
        wordOp (weightedLeftCreation b hb) (FreeMonoid.of i * α); rw [wordOp_mul, wordOp_of])
theorem defectPartialSum_mem_modelCStarAlg (b : FreeMonoid (Fin n) → ℝ)
    (hb : HasPositiveBoundedWeights b) (a : FreeMonoid (Fin n) → ℝ) (k : ℕ) :
    defectPartialSum a (weightedLeftCreation b hb) k ∈ modelCStarAlg b hb := by
  rw [defectPartialSum_def]
  exact sum_mem fun _ _ ↦ sum_mem fun α _ ↦
    Submodule.smul_mem (modelCStarAlg b hb).toSubmodule (a α : ℂ)
      (show wordOp (weightedLeftCreation b hb) α * (wordOp (weightedLeftCreation b hb) α)† ∈
          modelCStarAlg b hb from
        mul_mem (wordOp_mem_modelCStarAlg b hb α) (star_mem (wordOp_mem_modelCStarAlg b hb α)))
theorem defectPartialSum_repTuple (π : modelCStarAlg b hb →⋆ₐ[ℂ] (K →L[ℂ] K))
    (a : FreeMonoid (Fin n) → ℝ) (k : ℕ) :
    defectPartialSum a (repTuple π) k =
      π ⟨defectPartialSum a (weightedLeftCreation b hb) k,
        defectPartialSum_mem_modelCStarAlg b hb a k⟩ := by
  rw [defectPartialSum_def]
  have hsum : (⟨defectPartialSum a (weightedLeftCreation b hb) k,
        defectPartialSum_mem_modelCStarAlg b hb a k⟩ : modelCStarAlg b hb) =
      ∑ p ∈ Finset.range (k + 1), ∑ α ∈ wordsOfLength n p, (a α : ℂ) •
        (⟨wordOp (weightedLeftCreation b hb) α, wordOp_mem_modelCStarAlg b hb α⟩ *
          star ⟨wordOp (weightedLeftCreation b hb) α, wordOp_mem_modelCStarAlg b hb α⟩) := by
    apply Subtype.ext
    change defectPartialSum a (weightedLeftCreation b hb) k = (modelCStarAlg b hb).subtype _
    rw [defectPartialSum_def, map_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_smul, map_mul, map_star]; rfl
  rw [hsum, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [map_smul, map_mul, map_star, ← wordOp_repTuple, star_eq_adjoint]
theorem mem_closure_adjoin_of_mem_modelCStarAlg (a : modelCStarAlg b hb) :
    (a : FullFockSpace n →L[ℂ] FullFockSpace n) ∈
      closure (StarAlgebra.adjoin ℂ (Set.range (weightedLeftCreation b hb)) :
        Set (FullFockSpace n →L[ℂ] FullFockSpace n)) :=
  (Set.ext_iff.mp (congrArg SetLike.coe (modelCStarAlg_def b hb)) a.1).mp a.2

/-- A unital $*$-representation $\pi : C^*(\mathbf{W}) \to B(\mathcal{K})$ is of **Cuntz type** if
$\Delta_{g^{-1}}(\pi(\mathbf{W}), \pi(\mathbf{W}^*)) = 0$. -/
def IsCuntzRep (π : modelCStarAlg b hb →⋆ₐ[ℂ] (K →L[ℂ] K)) : Prop := HasDefectOp b (repTuple π) 0
@[simp] theorem isCuntzRep_iff (π : modelCStarAlg b hb →⋆ₐ[ℂ] (K →L[ℂ] K)) :
    IsCuntzRep π ↔ HasDefectOp b (repTuple π) 0 := Iff.rfl

/-- Under operator-norm convergence of the defect series for $\mathbf{W}$, the vacuum projection
$P_{\mathbb{C} e_1}$ belongs to $C^*(\mathbf{W})$. -/
theorem vacProj_mem_modelCStarAlg (hconv : DefectNormConverges b hb) :
    vacProj n ∈ modelCStarAlg b hb :=
  wordStarSpan_le_modelCStarAlg b hb (vacProj_mem_wordStarSpan_of_defectNormConverges hconv)
theorem tendsto_defectPartialSum_repTuple (hconv : DefectNormConverges b hb)
    (π : modelCStarAlg b hb →⋆ₐ[ℂ] (K →L[ℂ] K)) :
    Tendsto (fun k ↦ defectPartialSum (formalInv b) (repTuple π) k) atTop
      (𝓝 (π ⟨vacProj n, vacProj_mem_modelCStarAlg hconv⟩)) := by
  obtain ⟨L, hL⟩ := (defectNormConverges_iff b hb).mp hconv
  have hsub : Tendsto (fun k ↦ (⟨defectPartialSum (formalInv b) (weightedLeftCreation b hb) k,
      defectPartialSum_mem_modelCStarAlg b hb (formalInv b) k⟩ : modelCStarAlg b hb))
      atTop (𝓝 ⟨vacProj n, vacProj_mem_modelCStarAlg hconv⟩) :=
    tendsto_subtype_rng.mpr (defectNormConverges_limit_eq_vacProj hL ▸ hL)
  have hcont : Continuous π :=
    (NonUnitalStarAlgHom.toContinuousLinearMap π.toNonUnitalStarAlgHom).continuous
  exact (hcont.continuousAt.tendsto.comp hsub).congr fun k ↦
    (defectPartialSum_repTuple π (formalInv b) k).symm
theorem hasDefectOp_repTuple_of_defectNormConverges (hconv : DefectNormConverges b hb)
    (π : modelCStarAlg b hb →⋆ₐ[ℂ] (K →L[ℂ] K)) :
    HasDefectOp b (repTuple π) (π ⟨vacProj n, vacProj_mem_modelCStarAlg hconv⟩) :=
  (hasDefectOp_iff_inner b _ _).mpr fun x y ↦
    (innerSL ℂ x).continuous.continuousAt.tendsto.comp
      ((ContinuousLinearMap.apply ℂ K y).continuous.continuousAt.tendsto.comp
        (tendsto_defectPartialSum_repTuple hconv π))
theorem defectOp_repTuple_of_defectNormConverges (hconv : DefectNormConverges b hb)
    (π : modelCStarAlg b hb →⋆ₐ[ℂ] (K →L[ℂ] K)) :
    defectOp b (repTuple π) = π ⟨vacProj n, vacProj_mem_modelCStarAlg hconv⟩ :=
  defectOp_eq_of_hasDefectOp (hasDefectOp_repTuple_of_defectNormConverges hconv π)
theorem isCuntzRep_iff_map_vacProj_eq_zero (hconv : DefectNormConverges b hb)
    (π : modelCStarAlg b hb →⋆ₐ[ℂ] (K →L[ℂ] K)) :
    IsCuntzRep π ↔ π ⟨vacProj n, vacProj_mem_modelCStarAlg hconv⟩ = 0 :=
  ⟨fun h ↦ (hasDefectOp_repTuple_of_defectNormConverges hconv π).unique h,
    fun h ↦ (isCuntzRep_iff π).mpr (h ▸ hasDefectOp_repTuple_of_defectNormConverges hconv π)⟩

/-- Two unital $*$-representations $\pi, \pi'$ of $C^*(\mathbf{W})$ are unitarily equivalent if
there is a unitary intertwining $\pi(a)$ and $\pi'(a)$ for every $a \in C^*(\mathbf{W})$. -/
def RepsUnitarilyEquiv {K' : Type v} [NormedAddCommGroup K'] [InnerProductSpace ℂ K']
    [CompleteSpace K'] (π : modelCStarAlg b hb →⋆ₐ[ℂ] (K →L[ℂ] K))
    (π' : modelCStarAlg b hb →⋆ₐ[ℂ] (K' →L[ℂ] K')) : Prop :=
  ∃ U : K ≃ₗᵢ[ℂ] K', ∀ a : modelCStarAlg b hb, (U : K →L[ℂ] K') ∘L π a = π' a ∘L (U : K →L[ℂ] K')
@[simp] theorem repsUnitarilyEquiv_iff {K' : Type v} [NormedAddCommGroup K']
    [InnerProductSpace ℂ K'] [CompleteSpace K'] (π : modelCStarAlg b hb →⋆ₐ[ℂ] (K →L[ℂ] K))
    (π' : modelCStarAlg b hb →⋆ₐ[ℂ] (K' →L[ℂ] K')) :
    RepsUnitarilyEquiv π π' ↔
      ∃ U : K ≃ₗᵢ[ℂ] K', ∀ a : modelCStarAlg b hb,
        (U : K →L[ℂ] K') ∘L π a = π' a ∘L (U : K →L[ℂ] K') := Iff.rfl

/-- Two unital $*$-representations $\pi_0, \pi_1$ of $C^*(\mathbf{W})$ are **disjoint** if every
bounded intertwiner $A : \mathcal{K}_0 \to \mathcal{K}_1$ vanishes. -/
def AreDisjointReps {K₁ : Type v} [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁]
    [CompleteSpace K₁] (π₀ : modelCStarAlg b hb →⋆ₐ[ℂ] (K →L[ℂ] K))
    (π₁ : modelCStarAlg b hb →⋆ₐ[ℂ] (K₁ →L[ℂ] K₁)) : Prop :=
  ∀ A : K →L[ℂ] K₁, (∀ a : modelCStarAlg b hb, A ∘L π₀ a = π₁ a ∘L A) → A = 0
@[simp] theorem areDisjointReps_iff {K₁ : Type v} [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁]
    [CompleteSpace K₁] (π₀ : modelCStarAlg b hb →⋆ₐ[ℂ] (K →L[ℂ] K))
    (π₁ : modelCStarAlg b hb →⋆ₐ[ℂ] (K₁ →L[ℂ] K₁)) :
    AreDisjointReps π₀ π₁ ↔
      ∀ A : K →L[ℂ] K₁, (∀ a : modelCStarAlg b hb, A ∘L π₀ a = π₁ a ∘L A) → A = 0 := Iff.rfl

end ModelReps
end RepDefinitions

/-! ### Theorem 4.2: Wold Decomposition for $C^*(\mathbf{W})$ -/

section WoldDecomposition

variable {n : ℕ}
private theorem fock_clm_ext_cod' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : FullFockSpace n →L[ℂ] E} (h : ∀ α, f (fockBasisVec n α) = g (fockBasisVec n α)) :
    f = g :=
  ContinuousLinearMap.ext fun x ↦ tendsto_nhds_unique
    ((f.continuous.tendsto x).comp ((fockHilbertBasis n).hasSum_repr x))
    (((g.continuous.tendsto x).comp ((fockHilbertBasis n).hasSum_repr x)).congr fun _ ↦ by
      simp only [Function.comp_apply, map_sum, map_smul, fockHilbertBasis_apply, h])
private theorem vacProj_mul_wordOp_adjoint_mul_wordOp_mul_vacProj
    (b : FreeMonoid (Fin n) → ℝ) (hb : HasPositiveBoundedWeights b) (α β : FreeMonoid (Fin n)) :
    vacProj n * (wordOp (weightedLeftCreation b hb) α)† *
        wordOp (weightedLeftCreation b hb) β * vacProj n =
      if α = β then (((b α)⁻¹ : ℝ) : ℂ) • vacProj n else 0 := by
  refine fock_clm_ext_cod' fun γ ↦ ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp, vacProj_apply_fockBasisVec]
  by_cases hγ : γ = 1
  · subst hγ; rw [ite_eq_left rfl, wordOp_weightedLeftCreation_apply_vac, map_smul]
    by_cases hαβ : α = β
    · subst hαβ; rw [ite_eq_left rfl, smul_apply, vacProj_apply_fockBasisVec, ite_eq_left rfl]
      have hadj := wordOp_weightedLeftCreation_adjoint_apply_basis b hb α 1
      simp only [mul_one, hb.one, ← fockVac_def] at hadj
      rw [hadj, map_smul, map_smul, fockVac_def, vacProj_apply_fockBasisVec, ite_eq_left rfl,
        smul_smul, ← Complex.ofReal_mul, fockVac_def]
      congr 2; rw [one_div, Real.sqrt_inv, ← mul_inv, Real.mul_self_sqrt (hb.pos α).le]
    · rw [ite_eq_right hαβ, zero_apply]
      by_cases hpre : ∃ δ : FreeMonoid (Fin n), β = α * δ
      · obtain ⟨δ, rfl⟩ := hpre
        rw [wordOp_weightedLeftCreation_adjoint_apply_basis, map_smul, map_smul,
          vacProj_apply_fockBasisVec, ite_eq_right (fun h1 ↦ hαβ (by simp [h1])),
          smul_zero, smul_zero]
      · rw [wordOp_weightedLeftCreation_adjoint_apply_of_not_prefix b hb (by simpa using hpre),
          smul_zero, map_zero]
  · rw [ite_eq_right hγ, map_zero, map_zero, map_zero]; split_ifs <;> simp [Ne.symm hγ]
private theorem weightedLeftCreation_adjoint_mul_wordOp_mul_vacProj
    (b : FreeMonoid (Fin n) → ℝ) (hb : HasPositiveBoundedWeights b)
    (i : Fin n) (β : FreeMonoid (Fin n)) :
    (weightedLeftCreation b hb i)† * wordOp (weightedLeftCreation b hb) β * vacProj n =
      match β.toList with
      | [] => 0
      | j :: l => if i = j then
          ((b (FreeMonoid.ofList l) / b β : ℝ) : ℂ) •
            (wordOp (weightedLeftCreation b hb) (FreeMonoid.ofList l) * vacProj n) else 0 := by
  refine fock_clm_ext_cod' fun γ ↦ ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, vacProj_apply_fockBasisVec]
  by_cases hγ : γ = 1
  · subst hγ; rw [ite_eq_left rfl, wordOp_weightedLeftCreation_apply_vac, map_smul]
    cases hβ : β.toList with
    | nil => have hβ1 : β = 1 := FreeMonoid.ext_iff.mpr hβ; subst hβ1; simp
    | cons j l =>
      dsimp only
      have hβeq : β = FreeMonoid.of j * FreeMonoid.ofList l := FreeMonoid.ext_iff.mpr (by simp [hβ])
      split_ifs with hij
      · subst hij
        rw [smul_apply, mul_apply_eq_comp, vacProj_apply_fockBasisVec, ite_eq_left rfl,
          wordOp_weightedLeftCreation_apply_vac, smul_smul, ← Complex.ofReal_mul, hβeq,
          weightedLeftCreation_adjoint_apply_basis, smul_smul, ← Complex.ofReal_mul, ← hβeq]
        congr 2; have h1 := hb.pos (FreeMonoid.ofList l); have h2 := hb.pos β
        rw [Real.sqrt_div h1.le]
        field_simp [(Real.sqrt_pos.mpr h1).ne', (Real.sqrt_pos.mpr h2).ne']
        rw [Real.sq_sqrt h1.le, Real.sq_sqrt h2.le]; ring
      · rw [hβeq, weightedLeftCreation_adjoint_apply_basis_of_ne b hb hij, smul_zero, zero_apply]
  · rw [ite_eq_right hγ, map_zero, map_zero]
    cases β.toList with | nil => simp | cons _ _ => dsimp only; split_ifs <;>
      simp [mul_apply_eq_comp, Ne.symm hγ]
private theorem isClosed_range_starProjection {K : Type u} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {P : K →L[ℂ] K} (hP : IsStarProjection P) :
    IsClosed (LinearMap.range P.toLinearMap : Set K) := by
  rw [show (LinearMap.range P.toLinearMap : Set K) = {y : K | P y = y} by
    ext y; exact ⟨fun ⟨x, hx⟩ ↦ by rw [← hx]; change (P * P) x = P x; rw [hP.isIdempotentElem],
      fun hy ↦ ⟨y, hy⟩⟩]
  exact isClosed_eq P.continuous continuous_id

section SliceHelpers
variable (n : ℕ) (G : Type u) [NormedAddCommGroup G] [InnerProductSpace ℂ G]
private noncomputable def fockTensorSliceMap (α : FreeMonoid (Fin n)) :
    G →ₗᵢ[ℂ] HilbertTensor ℂ (FullFockSpace n) G where
  toLinearMap := (tmulRight ℂ (fockBasisVec n α)).toLinearMap
  norm_map' y := by simp [norm_tmul, norm_fockBasisVec]
private theorem orthogonalFamily_fockTensorSlice :
    OrthogonalFamily ℂ (fun _ : FreeMonoid (Fin n) ↦ G) (fockTensorSliceMap n G) :=
  fun α β hne x y ↦ by
    change ⟪tmulRight ℂ (fockBasisVec n α) x, tmulRight ℂ (fockBasisVec n β) y⟫_ℂ = 0
    rw [tmulRight_apply, tmulRight_apply, inner_tmul, inner_fockBasisVec, ite_eq_right hne,
      zero_mul]
private noncomputable def fockTensorSliceEquiv [CompleteSpace G] :
    lp (fun _ : FreeMonoid (Fin n) ↦ G) 2 ≃ₗᵢ[ℂ] HilbertTensor ℂ (FullFockSpace n) G := by
  let V := (orthogonalFamily_fockTensorSlice n G).linearIsometry
  have hclosed : IsClosed (LinearMap.range V.toLinearMap :
      Set (HilbertTensor ℂ (FullFockSpace n) G)) := V.isometry.isClosedEmbedding.isClosed_range
  have hrange : LinearMap.range V.toLinearMap = ⊤ := by
    rw [eq_top_iff, ← HilbertTensor.topologicalClosure_span_tmul (𝕜 := ℂ)]
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) hclosed
    rintro _ ⟨x, g, rfl⟩
    have hhas := (tmulLeft ℂ g).hasSum ((fockHilbertBasis n).hasSum_repr x)
    rw [tmulLeft_apply] at hhas
    refine hclosed.mem_of_tendsto hhas (Eventually.of_forall fun s ↦ sum_mem fun α _ ↦ ?_)
    rw [map_smul, fockHilbertBasis_apply, tmulLeft_apply]
    exact Submodule.smul_mem _ _ ⟨(lp.single 2 α g : lp (fun _ : FreeMonoid (Fin n) ↦ G) 2), by
      change V (lp.single 2 α g) = tmul ℂ (fockBasisVec n α) g
      rw [OrthogonalFamily.linearIsometry_apply_single]; exact tmulRight_apply _ _⟩
  exact V.equivRange.trans ((LinearIsometryEquiv.ofEq _ _ hrange).trans
    { Submodule.topEquiv with norm_map' := fun _ ↦ rfl })
private theorem fockTensorSliceEquiv_symm_tmul [CompleteSpace G] (α : FreeMonoid (Fin n)) (g : G) :
    (fockTensorSliceEquiv n G).symm (tmul ℂ (fockBasisVec n α) g) =
      (lp.single 2 α g : lp (fun _ : FreeMonoid (Fin n) ↦ G) 2) :=
  (fockTensorSliceEquiv n G).injective <| by
    rw [(fockTensorSliceEquiv n G).apply_symm_apply]; symm
    change (orthogonalFamily_fockTensorSlice n G).linearIsometry
      (lp.single (E := fun _ : FreeMonoid (Fin n) ↦ G) 2 α g) = tmul ℂ (fockBasisVec n α) g
    rw [OrthogonalFamily.linearIsometry_apply_single]; exact tmulRight_apply _ _

end SliceHelpers

variable {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable {b : FreeMonoid (Fin n) → ℝ} {hb : HasPositiveBoundedWeights b}

/-- The defect range subspace $\mathcal{G} = \mathrm{range}\,\pi(P_{\mathbb{C} e_1})$. -/
noncomputable def woldDefectRange (hconv : DefectNormConverges b hb)
    (π : modelCStarAlg b hb →⋆ₐ[ℂ] (K →L[ℂ] K)) : Submodule ℂ K :=
  LinearMap.range (π ⟨vacProj n, vacProj_mem_modelCStarAlg hconv⟩).toLinearMap
theorem woldDefectRange_def (hconv : DefectNormConverges b hb)
    (π : modelCStarAlg b hb →⋆ₐ[ℂ] (K →L[ℂ] K)) :
    woldDefectRange hconv π =
      LinearMap.range (π ⟨vacProj n, vacProj_mem_modelCStarAlg hconv⟩).toLinearMap := by rfl
theorem isClosed_woldDefectRange (hconv : DefectNormConverges b hb)
    (π : modelCStarAlg b hb →⋆ₐ[ℂ] (K →L[ℂ] K)) : IsClosed (woldDefectRange hconv π : Set K) :=
  isClosed_range_starProjection ⟨by
      change _ * _ = _; rw [← map_mul]; congr 1; exact Subtype.ext (vacProj_mul_self n),
    by rw [IsSelfAdjoint, ← map_star]; congr 1; exact Subtype.ext (vacProj_selfAdjoint n)⟩

/-- The shift subspace $\mathcal{K}_0 = \overline{\mathrm{span}}\{\pi(W_\beta)
\Delta_{g^{-1}}(\pi(\mathbf{W}), \pi(\mathbf{W}^*)) \mathcal{K}\}$ in the Wold decomposition. -/
noncomputable def woldShiftSubspace (hconv : DefectNormConverges b hb)
    (π : modelCStarAlg b hb →⋆ₐ[ℂ] (K →L[ℂ] K)) : Submodule ℂ K :=
  (Submodule.span ℂ {z : K | ∃ (β : FreeMonoid (Fin n)) (x : K),
    π ⟨wordOp (weightedLeftCreation b hb) β, wordOp_mem_modelCStarAlg b hb β⟩
      (π ⟨vacProj n, vacProj_mem_modelCStarAlg hconv⟩ x) = z}).topologicalClosure
theorem isClosed_woldShiftSubspace (hconv : DefectNormConverges b hb)
    (π : modelCStarAlg b hb →⋆ₐ[ℂ] (K →L[ℂ] K)) : IsClosed (woldShiftSubspace hconv π : Set K) :=
  Submodule.isClosed_topologicalClosure _

/-- The Cuntz subspace $\mathcal{K}_1 = \mathcal{K}_0^\perp$ in the Wold decomposition. -/
noncomputable abbrev woldCuntzSubspace (hconv : DefectNormConverges b hb)
    (π : modelCStarAlg b hb →⋆ₐ[ℂ] (K →L[ℂ] K)) : Submodule ℂ K := (woldShiftSubspace hconv π)ᗮ
theorem isClosed_woldCuntzSubspace (hconv : DefectNormConverges b hb)
    (π : modelCStarAlg b hb →⋆ₐ[ℂ] (K →L[ℂ] K)) : IsClosed (woldCuntzSubspace hconv π : Set K) :=
  (woldShiftSubspace hconv π).isClosed_orthogonal
private noncomputable abbrev wGen (b : FreeMonoid (Fin n) → ℝ) (hb : HasPositiveBoundedWeights b)
    (i : Fin n) : modelCStarAlg b hb :=
  ⟨weightedLeftCreation b hb i, weightedLeftCreation_mem_modelCStarAlg b hb i⟩
private noncomputable abbrev wWord (b : FreeMonoid (Fin n) → ℝ) (hb : HasPositiveBoundedWeights b)
    (α : FreeMonoid (Fin n)) : modelCStarAlg b hb :=
  ⟨wordOp (weightedLeftCreation b hb) α, wordOp_mem_modelCStarAlg b hb α⟩
private noncomputable abbrev pVac (hconv : DefectNormConverges b hb) : modelCStarAlg b hb :=
  ⟨vacProj n, vacProj_mem_modelCStarAlg hconv⟩
private theorem woldShiftTerm_inner (hconv : DefectNormConverges b hb)
    (π : modelCStarAlg b hb →⋆ₐ[ℂ] (K →L[ℂ] K)) (α β : FreeMonoid (Fin n))
    (g₁ g₂ : woldDefectRange hconv π) :
    ⟪(Real.sqrt (b α) : ℂ) • π (wWord b hb α) g₁, (Real.sqrt (b β) : ℂ) • π (wWord b hb β) g₂⟫_ℂ =
      if α = β then ⟪g₁, g₂⟫_ℂ else 0 := by
  have hP₁ : ∀ g : woldDefectRange hconv π, π (pVac hconv) (g : K) = g := by
    rintro ⟨_, ⟨x, rfl⟩⟩; change (π (pVac hconv) * π (pVac hconv)) x = π (pVac hconv) x
    rw [← map_mul, show pVac hconv * pVac hconv = pVac hconv from Subtype.ext (vacProj_mul_self n)]
  rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← hP₁ g₁, ← hP₁ g₂,
    ← adjoint_inner_right, ← adjoint_inner_right, ← star_eq_adjoint, ← star_eq_adjoint,
    ← map_star, ← map_star, ← mul_apply_eq_comp, ← mul_apply_eq_comp, ← mul_apply_eq_comp,
    ← map_mul, ← map_mul, ← map_mul]
  have hprod : star (pVac hconv) * star (wWord b hb α) * wWord b hb β * pVac hconv =
      if α = β then (((b α)⁻¹ : ℝ) : ℂ) • pVac hconv else 0 := by
    apply Subtype.ext
    change (star (pVac hconv) : modelCStarAlg b hb).1 * (wordOp (weightedLeftCreation b hb) α)† *
      wordOp (weightedLeftCreation b hb) β * vacProj n = _
    rw [show (star (pVac hconv) : modelCStarAlg b hb).1 = vacProj n from vacProj_selfAdjoint n,
      vacProj_mul_wordOp_adjoint_mul_wordOp_mul_vacProj b hb α β]; split_ifs <;> rfl
  rw [hprod]; split_ifs with hαβ
  · subst hαβ
    rw [map_smul, smul_apply, hP₁ g₂, inner_smul_right, ← mul_assoc, ← mul_assoc,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul, Real.mul_self_sqrt (hb.pos α).le,
      mul_inv_cancel₀ (hb.pos α).ne', Complex.ofReal_one, one_mul]; rfl
  · simp
private noncomputable def woldShiftTerm (hconv : DefectNormConverges b hb)
    (π : modelCStarAlg b hb →⋆ₐ[ℂ] (K →L[ℂ] K)) (β : FreeMonoid (Fin n)) :
    woldDefectRange hconv π →ₗᵢ[ℂ] K where
  toLinearMap := ((Real.sqrt (b β) : ℂ) • π (wWord b hb β) ∘L
    (woldDefectRange hconv π).subtypeL).toLinearMap
  norm_map' g := by
    change ‖(Real.sqrt (b β) : ℂ) • π (wWord b hb β) g‖ = ‖g‖
    nlinarith [norm_nonneg ((Real.sqrt (b β) : ℂ) • π (wWord b hb β) g), norm_nonneg g,
      show ‖(Real.sqrt (b β) : ℂ) • π (wWord b hb β) g‖ ^ 2 = ‖g‖ ^ 2 by
        rw [norm_sq_eq_re_inner (𝕜 := ℂ), woldShiftTerm_inner hconv π β β g g, ite_eq_left rfl,
          ← norm_sq_eq_re_inner (𝕜 := ℂ)]]
private theorem orthogonalFamily_woldShiftTerm (hconv : DefectNormConverges b hb)
    (π : modelCStarAlg b hb →⋆ₐ[ℂ] (K →L[ℂ] K)) :
    OrthogonalFamily ℂ (fun _ : FreeMonoid (Fin n) ↦ woldDefectRange hconv π)
      (woldShiftTerm hconv π) := fun α β hne g₁ g₂ ↦ by
  change ⟪(Real.sqrt (b α) : ℂ) • π (wWord b hb α) g₁,
    (Real.sqrt (b β) : ℂ) • π (wWord b hb β) g₂⟫_ℂ = 0
  rw [woldShiftTerm_inner hconv π α β g₁ g₂, ite_eq_right hne]

/-- Canonical Wold shift isometry $F^2(H_n) \widehat{\otimes} \mathcal{G} \to \mathcal{K}$ sending
$e_\beta \otimes g \mapsto \sqrt{b_\beta}\, \pi(W_\beta) g$. -/
noncomputable def woldShiftIsometry (hconv : DefectNormConverges b hb)
    (π : modelCStarAlg b hb →⋆ₐ[ℂ] (K →L[ℂ] K)) :
    HilbertTensor ℂ (FullFockSpace n) (woldDefectRange hconv π) →ₗᵢ[ℂ] K :=
  have := (isClosed_woldDefectRange hconv π).completeSpace_coe
  (orthogonalFamily_woldShiftTerm hconv π).linearIsometry.comp
    (fockTensorSliceEquiv n (woldDefectRange hconv π)).symm.toLinearIsometry
theorem woldShiftIsometry_tmul (hconv : DefectNormConverges b hb)
    (π : modelCStarAlg b hb →⋆ₐ[ℂ] (K →L[ℂ] K)) (β : FreeMonoid (Fin n))
    (g : woldDefectRange hconv π) :
    woldShiftIsometry hconv π (tmul ℂ (fockBasisVec n β) g) =
      (Real.sqrt (b β) : ℂ) •
        π ⟨wordOp (weightedLeftCreation b hb) β, wordOp_mem_modelCStarAlg b hb β⟩ (g : K) := by
  have := (isClosed_woldDefectRange hconv π).completeSpace_coe
  change (orthogonalFamily_woldShiftTerm hconv π).linearIsometry
    ((fockTensorSliceEquiv n (woldDefectRange hconv π)).symm (tmul ℂ (fockBasisVec n β) g)) = _
  rw [fockTensorSliceEquiv_symm_tmul, OrthogonalFamily.linearIsometry_apply_single]; rfl
theorem range_woldShiftIsometry (hconv : DefectNormConverges b hb)
    (π : modelCStarAlg b hb →⋆ₐ[ℂ] (K →L[ℂ] K)) :
    LinearMap.range (woldShiftIsometry hconv π).toLinearMap = woldShiftSubspace hconv π := by
  have := (isClosed_woldDefectRange hconv π).completeSpace_coe
  let U := woldShiftIsometry hconv π
  refine le_antisymm ?_ ?_
  · rintro _ ⟨ξ, rfl⟩
    refine (show (⊤ : Submodule ℂ (HilbertTensor ℂ (FullFockSpace n) (woldDefectRange hconv π))) ≤
        (woldShiftSubspace hconv π).comap U.toLinearMap by
      rw [← HilbertTensor.topologicalClosure_span_tmul (𝕜 := ℂ)]
      refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
        ((isClosed_woldShiftSubspace hconv π).preimage U.continuous)
      rintro _ ⟨x, g, rfl⟩
      have hhas := (U.toContinuousLinearMap.comp (tmulLeft ℂ g)).hasSum
        ((fockHilbertBasis n).hasSum_repr x)
      rw [comp_apply, tmulLeft_apply] at hhas
      refine (isClosed_woldShiftSubspace hconv π).mem_of_tendsto hhas
        (Eventually.of_forall fun s ↦ sum_mem fun α _ ↦ ?_)
      rw [comp_apply, tmulLeft_apply, smul_tmul', map_smul, fockHilbertBasis_apply]
      change (((fockHilbertBasis n).repr x) α : ℂ) • U (tmul ℂ (fockBasisVec n α) g) ∈ _
      rw [show U (tmul ℂ (fockBasisVec n α) g) = _ from woldShiftIsometry_tmul hconv π α g]
      obtain ⟨y, hy⟩ := g.2
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.le_topologicalClosure _
        (Submodule.subset_span ⟨α, y, congrArg _ hy⟩)))) Submodule.mem_top
  · rw [woldShiftSubspace]
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      U.isometry.isClosedEmbedding.isClosed_range
    rintro _ ⟨β, x, rfl⟩
    have hne : (Real.sqrt (b β) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hb.pos β)).ne'
    refine ⟨(Real.sqrt (b β) : ℂ)⁻¹ • tmul ℂ (fockBasisVec n β) ⟨π (pVac hconv) x, ⟨x, rfl⟩⟩, ?_⟩
    change U ((Real.sqrt (b β) : ℂ)⁻¹ • tmul ℂ (fockBasisVec n β) _) = _
    rw [map_smul, woldShiftIsometry_tmul, smul_smul, inv_mul_cancel₀ hne, one_smul]
private theorem intertwine_starAlgHom_of_adjoin {A : Type*} [CStarAlgebra A]
    {K₁ : Type u} {K₂ : Type v}
    [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁]
    [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]
    (π₁ : A →⋆ₐ[ℂ] (K₁ →L[ℂ] K₁)) (π₂ : A →⋆ₐ[ℂ] (K₂ →L[ℂ] K₂)) (U : K₁ →L[ℂ] K₂)
    (S : Set A) (hS : ∀ a ∈ S, π₂ a ∘L U = U ∘L π₁ a ∧ (π₂ a)† ∘L U = U ∘L (π₁ a)†) :
    ∀ a ∈ (StarAlgebra.adjoin ℂ S).topologicalClosure, π₂ a ∘L U = U ∘L π₁ a := by
  let Good : StarSubalgebra ℂ A :=
    { carrier := {x : A | π₂ x ∘L U = U ∘L π₁ x ∧ (π₂ x)† ∘L U = U ∘L (π₁ x)†}
      one_mem' := ⟨by simp [one_def], by simp [one_def, adjoint_id]⟩
      zero_mem' := ⟨by simp, by simp⟩
      add_mem' := fun hx hy ↦ ⟨by rw [map_add π₂, map_add π₁, add_comp, comp_add, hx.1, hy.1],
        by rw [map_add π₂, map_add π₁, map_add, map_add, add_comp, comp_add, hx.2, hy.2]⟩
      mul_mem' := fun hx hy ↦
        ⟨by rw [map_mul π₂, map_mul π₁, mul_def, mul_def, comp_assoc, hy.1, ← comp_assoc, hx.1,
              comp_assoc],
          by rw [map_mul π₂, map_mul π₁, mul_def, mul_def, adjoint_comp, adjoint_comp, comp_assoc,
            hx.2, ← comp_assoc, hy.2, comp_assoc]⟩
      algebraMap_mem' := fun c ↦
        ⟨by simp [Algebra.algebraMap_eq_smul_one, one_def],
          by simp [Algebra.algebraMap_eq_smul_one, one_def, map_smulₛₗ, adjoint_id]⟩
      star_mem' := fun hx ↦
        ⟨by simpa only [map_star, star_eq_adjoint] using hx.2,
          by simpa only [map_star, star_eq_adjoint, adjoint_adjoint] using hx.1⟩ }
  have hClosed : IsClosed {x : A | π₂ x ∘L U = U ∘L π₁ x} := by
    rw [show {x : A | π₂ x ∘L U = U ∘L π₁ x} = ⋂ ξ : K₁, {x | π₂ x (U ξ) = U (π₁ x ξ)} by
      ext; simp [ContinuousLinearMap.ext_iff]]
    exact isClosed_iInter fun ξ ↦ isClosed_eq
      ((NonUnitalStarAlgHom.toContinuousLinearMap π₂.toNonUnitalStarAlgHom).continuous.clm_apply
        continuous_const)
      (U.continuous.comp
        ((NonUnitalStarAlgHom.toContinuousLinearMap π₁.toNonUnitalStarAlgHom).continuous.clm_apply
          continuous_const))
  have hle : StarAlgebra.adjoin ℂ S ≤ Good := StarAlgebra.adjoin_le_iff.mpr hS
  exact fun a ha ↦ closure_minimal (fun _ hx ↦ (hle hx).1) hClosed ha

/-- If a bounded operator intertwines two unital $*$-representations of $C^*(\mathbf{W})$ on the
generators $W_i$ and $W_i^*$, then it intertwines them on all of $C^*(\mathbf{W})$. -/
theorem intertwine_modelCStarAlg_of_generators {K₁ : Type u} {K₂ : Type v}
    [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁]
    [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]
    (π₁ : modelCStarAlg b hb →⋆ₐ[ℂ] (K₁ →L[ℂ] K₁))
    (π₂ : modelCStarAlg b hb →⋆ₐ[ℂ] (K₂ →L[ℂ] K₂)) (U : K₁ →L[ℂ] K₂)
    (hgen : ∀ i : Fin n,
      repTuple π₂ i ∘L U = U ∘L repTuple π₁ i ∧
      (repTuple π₂ i)† ∘L U = U ∘L (repTuple π₁ i)†) :
    ∀ a : modelCStarAlg b hb, π₂ a ∘L U = U ∘L π₁ a := fun a ↦ by
  let S : Set (modelCStarAlg b hb) := Set.range (wGen b hb)
  have hle : StarAlgebra.adjoin ℂ (Set.range (weightedLeftCreation b hb)) ≤
      (StarAlgebra.adjoin ℂ S).map (modelCStarAlg b hb).subtype := by
    rw [StarAlgebra.adjoin_le_iff]; rintro _ ⟨i, rfl⟩
    exact ⟨wGen b hb i, StarAlgebra.subset_adjoin ℂ S ⟨i, rfl⟩, rfl⟩
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp (mem_closure_adjoin_of_mem_modelCStarAlg a)
  choose y hyS hyEq using fun m ↦ hle (hu m)
  exact intertwine_starAlgHom_of_adjoin π₁ π₂ U S (by rintro _ ⟨i, rfl⟩; exact hgen i) a <|
    (StarSubalgebra.isClosed_topologicalClosure _).mem_of_tendsto
      (tendsto_subtype_rng.mpr (hlim.congr fun m ↦ (hyEq m).symm))
      (Eventually.of_forall fun m ↦ StarSubalgebra.le_topologicalClosure _ (hyS m))
private theorem woldShiftIsometry_intertwines_adjoint_basis (hconv : DefectNormConverges b hb)
    (π : modelCStarAlg b hb →⋆ₐ[ℂ] (K →L[ℂ] K)) (i : Fin n) (β : FreeMonoid (Fin n))
    (g : woldDefectRange hconv π) :
    ((π (wGen b hb i))†) (woldShiftIsometry hconv π (tmul ℂ (fockBasisVec n β) g)) =
      woldShiftIsometry hconv π
        (tmul ℂ (((weightedLeftCreation b hb i)†) (fockBasisVec n β)) g) := by
  have hP₁ : π (pVac hconv) (g : K) = g := by
    obtain ⟨x, hx⟩ := g.2; rw [← hx]; change (π (pVac hconv) * π (pVac hconv)) x = π (pVac hconv) x
    rw [← map_mul, show pVac hconv * pVac hconv = pVac hconv from Subtype.ext (vacProj_mul_self n)]
  rw [← star_eq_adjoint, ← map_star, woldShiftIsometry_tmul, map_smul, ← hP₁,
    ← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul]
  have hprod : star (wGen b hb i) * wWord b hb β * pVac hconv =
      match β.toList with
      | [] => 0
      | j :: l => if i = j then ((b (FreeMonoid.ofList l) / b β : ℝ) : ℂ) •
          (wWord b hb (FreeMonoid.ofList l) * pVac hconv) else 0 := by
    apply Subtype.ext
    change (weightedLeftCreation b hb i)† * wordOp (weightedLeftCreation b hb) β * vacProj n = _
    rw [weightedLeftCreation_adjoint_mul_wordOp_mul_vacProj b hb i β]
    cases β.toList with | nil => rfl | cons j l => dsimp only; split_ifs <;> rfl
  rw [hprod]
  cases hβ : β.toList with
  | nil => have hβ1 : β = 1 := FreeMonoid.ext_iff.mpr hβ; subst hβ1; simp
  | cons j l =>
    dsimp only
    have hβeq : β = FreeMonoid.of j * FreeMonoid.ofList l := FreeMonoid.ext_iff.mpr (by simp [hβ])
    split_ifs with hij
    · subst hij
      rw [map_smul, map_mul, smul_apply, mul_apply_eq_comp, hP₁, smul_smul, ← Complex.ofReal_mul,
        hβeq, weightedLeftCreation_adjoint_apply_basis, smul_tmul', map_smul,
        woldShiftIsometry_tmul, smul_smul, ← Complex.ofReal_mul, ← hβeq]
      congr 2; have h1 := hb.pos (FreeMonoid.ofList l); have h2 := hb.pos β
      rw [Real.sqrt_div h1.le]
      field_simp [(Real.sqrt_pos.mpr h1).ne', (Real.sqrt_pos.mpr h2).ne']
      rw [Real.sq_sqrt h1.le, Real.sq_sqrt h2.le]
    · rw [map_zero, zero_apply, smul_zero, hβeq,
        weightedLeftCreation_adjoint_apply_basis_of_ne b hb hij, zero_tmul, map_zero]
theorem woldShiftIsometry_intertwines (hconv : DefectNormConverges b hb)
    (π : modelCStarAlg b hb →⋆ₐ[ℂ] (K →L[ℂ] K)) (a : modelCStarAlg b hb) :
    π a ∘L (woldShiftIsometry hconv π).toContinuousLinearMap =
      (woldShiftIsometry hconv π).toContinuousLinearMap ∘L
        mapL (a : FullFockSpace n →L[ℂ] FullFockSpace n) (.id ℂ (woldDefectRange hconv π)) := by
  have := (isClosed_woldDefectRange hconv π).completeSpace_coe
  let U := (woldShiftIsometry hconv π).toContinuousLinearMap; let G := woldDefectRange hconv π
  let ι : modelCStarAlg b hb →⋆ₐ[ℂ]
      (HilbertTensor ℂ (FullFockSpace n) G →L[ℂ] HilbertTensor ℂ (FullFockSpace n) G) :=
    (includeLeftStarAlgHom ℂ (FullFockSpace n) G).comp (modelCStarAlg b hb).subtype
  have hι : ∀ x : modelCStarAlg b hb, ι x = mapL (x : FullFockSpace n →L[ℂ] FullFockSpace n)
      (.id ℂ G) := fun x ↦ includeLeftStarAlgHom_apply x.1
  have hU_ext : ∀ {A : K →L[ℂ] K} {B : FullFockSpace n →L[ℂ] FullFockSpace n},
      (∀ (β : FreeMonoid (Fin n)) (g : G),
        A (U (tmul ℂ (fockBasisVec n β) g)) = U (tmul ℂ (B (fockBasisVec n β)) g)) →
      A ∘L U = U ∘L mapL B (.id ℂ G) := fun {A B} hbasis ↦
    HilbertTensor.hom_ext fun x g ↦ by
      have hEq : (A ∘L U).comp (tmulLeft ℂ g) = (U ∘L mapL B (.id ℂ G)).comp (tmulLeft ℂ g) :=
        fock_clm_ext_cod' fun β ↦ by
          simp only [comp_apply, tmulLeft_apply, mapL_tmul, id_apply]; exact hbasis β g
      simpa only [comp_apply, tmulLeft_apply, mapL_tmul, id_apply] using DFunLike.congr_fun hEq x
  rw [← hι a]; refine intertwine_modelCStarAlg_of_generators ι π U (fun i ↦ ⟨?_, ?_⟩) a
  · rw [repTuple_apply, repTuple_apply, hι (wGen b hb i)]
    refine hU_ext fun β g ↦ ?_
    change π (wGen b hb i) (woldShiftIsometry hconv π (tmul ℂ (fockBasisVec n β) g)) =
      woldShiftIsometry hconv π (tmul ℂ (weightedLeftCreation b hb i (fockBasisVec n β)) g)
    have hm : wGen b hb i * wWord b hb β = wWord b hb (FreeMonoid.of i * β) := Subtype.ext (by
      change weightedLeftCreation b hb i * wordOp (weightedLeftCreation b hb) β =
        wordOp (weightedLeftCreation b hb) (FreeMonoid.of i * β); rw [wordOp_mul, wordOp_of])
    rw [woldShiftIsometry_tmul, map_smul, ← mul_apply_eq_comp, ← map_mul, hm,
      weightedLeftCreation_apply_basis, smul_tmul', map_smul, woldShiftIsometry_tmul, smul_smul,
      ← Complex.ofReal_mul, ← Real.sqrt_mul (div_nonneg (hb.pos _).le (hb.pos _).le),
      div_mul_cancel₀ _ (hb.pos _).ne']
  · rw [repTuple_apply, repTuple_apply, hι (wGen b hb i), adjoint_mapL_id_right]
    exact hU_ext (woldShiftIsometry_intertwines_adjoint_basis hconv π i)
theorem woldShiftSubspace_invariant (hconv : DefectNormConverges b hb)
    (π : modelCStarAlg b hb →⋆ₐ[ℂ] (K →L[ℂ] K)) (a : modelCStarAlg b hb)
    {x : K} (hx : x ∈ woldShiftSubspace hconv π) : π a x ∈ woldShiftSubspace hconv π := by
  rw [← range_woldShiftIsometry hconv π] at hx ⊢; obtain ⟨ξ, rfl⟩ := hx
  exact ⟨mapL (a : FullFockSpace n →L[ℂ] FullFockSpace n) (.id ℂ (woldDefectRange hconv π)) ξ,
    (DFunLike.congr_fun (woldShiftIsometry_intertwines hconv π a) ξ).symm⟩
theorem woldCuntzSubspace_invariant (hconv : DefectNormConverges b hb)
    (π : modelCStarAlg b hb →⋆ₐ[ℂ] (K →L[ℂ] K)) (a : modelCStarAlg b hb)
    {y : K} (hy : y ∈ woldCuntzSubspace hconv π) : π a y ∈ woldCuntzSubspace hconv π :=
  fun _ hx ↦ by
    rw [← adjoint_inner_left, ← star_eq_adjoint, ← map_star]
    exact hy _ (woldShiftSubspace_invariant hconv π (star a) hx)

/-- Restriction of a unital $*$-representation to a closed reducing subspace. -/
noncomputable def restrictRep (π : modelCStarAlg b hb →⋆ₐ[ℂ] (K →L[ℂ] K)) (M : Submodule ℂ K)
    [CompleteSpace M] (hM : ∀ a : modelCStarAlg b hb, ∀ x ∈ M, π a x ∈ M) :
    modelCStarAlg b hb →⋆ₐ[ℂ] (M →L[ℂ] M) where
  toFun a := (π a ∘L M.subtypeL).codRestrict M fun x ↦ hM a x x.2
  map_one' := by ext x; simp
  map_mul' a b := by ext x; change π (a * b) x.1 = π a (π b x.1); rw [map_mul]; rfl
  map_zero' := by ext x; simp
  map_add' a b := by ext x; change π (a + b) x.1 = π a x.1 + π b x.1; rw [map_add]; rfl
  commutes' c := by
    ext x; change π (algebraMap ℂ _ c) x = c • (x : K)
    rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one]; rfl
  map_star' a := by
    rw [star_eq_adjoint]; refine (ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun x y ↦ ?_
    change ⟪π (star a) x, (y : K)⟫_ℂ = ⟪(x : K), π a y⟫_ℂ
    rw [map_star, star_eq_adjoint, adjoint_inner_left]
@[simp] theorem coe_restrictRep_apply (π : modelCStarAlg b hb →⋆ₐ[ℂ] (K →L[ℂ] K))
    (M : Submodule ℂ K) [CompleteSpace M] (hM : ∀ a : modelCStarAlg b hb, ∀ x ∈ M, π a x ∈ M)
    (a : modelCStarAlg b hb) (x : M) : (restrictRep π M hM a x : K) = π a (x : K) := by rfl

/-- The shift summand $\pi_0 = \pi|_{\mathcal{K}_0}$ in the Wold decomposition. -/
noncomputable def woldShiftRep (hconv : DefectNormConverges b hb)
    (π : modelCStarAlg b hb →⋆ₐ[ℂ] (K →L[ℂ] K)) :
    have := (isClosed_woldShiftSubspace hconv π).completeSpace_coe
    modelCStarAlg b hb →⋆ₐ[ℂ] (woldShiftSubspace hconv π →L[ℂ] woldShiftSubspace hconv π) :=
  have := (isClosed_woldShiftSubspace hconv π).completeSpace_coe
  restrictRep π (woldShiftSubspace hconv π) (woldShiftSubspace_invariant hconv π)

/-- The Cuntz summand $\pi_1 = \pi|_{\mathcal{K}_1}$ in the Wold decomposition. -/
noncomputable def woldCuntzRep (hconv : DefectNormConverges b hb)
    (π : modelCStarAlg b hb →⋆ₐ[ℂ] (K →L[ℂ] K)) :
    have := (isClosed_woldCuntzSubspace hconv π).completeSpace_coe
    modelCStarAlg b hb →⋆ₐ[ℂ] (woldCuntzSubspace hconv π →L[ℂ] woldCuntzSubspace hconv π) :=
  have := (isClosed_woldCuntzSubspace hconv π).completeSpace_coe
  restrictRep π (woldCuntzSubspace hconv π) (woldCuntzSubspace_invariant hconv π)

/-- Canonical unitary $F^2(H_n) \widehat{\otimes} \mathcal{G} \simeq_{\ell^2} \mathcal{K}_0$. -/
noncomputable def woldShiftEquiv (hconv : DefectNormConverges b hb)
    (π : modelCStarAlg b hb →⋆ₐ[ℂ] (K →L[ℂ] K)) :
    HilbertTensor ℂ (FullFockSpace n) (woldDefectRange hconv π) ≃ₗᵢ[ℂ] woldShiftSubspace hconv π :=
  (woldShiftIsometry hconv π).equivRange.trans
    (LinearIsometryEquiv.ofEq _ _ (range_woldShiftIsometry hconv π))
theorem coe_woldShiftEquiv_apply (hconv : DefectNormConverges b hb)
    (π : modelCStarAlg b hb →⋆ₐ[ℂ] (K →L[ℂ] K))
    (ξ : HilbertTensor ℂ (FullFockSpace n) (woldDefectRange hconv π)) :
    (woldShiftEquiv hconv π ξ : K) = woldShiftIsometry hconv π ξ := by rfl
theorem woldShiftEquiv_intertwines (hconv : DefectNormConverges b hb)
    (π : modelCStarAlg b hb →⋆ₐ[ℂ] (K →L[ℂ] K)) (a : modelCStarAlg b hb) :
    have := (isClosed_woldShiftSubspace hconv π).completeSpace_coe
    (woldShiftEquiv hconv π :
        HilbertTensor ℂ (FullFockSpace n) (woldDefectRange hconv π) →L[ℂ]
          woldShiftSubspace hconv π) ∘L
        mapL (a : FullFockSpace n →L[ℂ] FullFockSpace n) (.id ℂ (woldDefectRange hconv π)) =
      woldShiftRep hconv π a ∘L (woldShiftEquiv hconv π : _ →L[ℂ] _) := by
  have := (isClosed_woldShiftSubspace hconv π).completeSpace_coe; dsimp only
  ext1 ξ; exact Subtype.ext (DFunLike.congr_fun (woldShiftIsometry_intertwines hconv π a) ξ).symm
theorem woldCuntzRep_vacProj (hconv : DefectNormConverges b hb)
    (π : modelCStarAlg b hb →⋆ₐ[ℂ] (K →L[ℂ] K)) :
    have := (isClosed_woldCuntzSubspace hconv π).completeSpace_coe
    woldCuntzRep hconv π ⟨vacProj n, vacProj_mem_modelCStarAlg hconv⟩ = 0 := by
  have := (isClosed_woldCuntzSubspace hconv π).completeSpace_coe; dsimp only
  ext1 y; apply Subtype.ext
  have hmem0 : π (pVac hconv) (y : K) ∈ woldShiftSubspace hconv π := by
    have h1 : π (wWord b hb 1) (π (pVac hconv) (y : K)) ∈ woldShiftSubspace hconv π :=
      Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨1, y, rfl⟩)
    rwa [show wWord b hb 1 = 1 from Subtype.ext (wordOp_one _), map_one, one_apply_eq_self] at h1
  exact inner_self_eq_zero.mp (woldCuntzSubspace_invariant hconv π (pVac hconv) y.2 _ hmem0)
theorem isCuntzRep_woldCuntzRep (hconv : DefectNormConverges b hb)
    (π : modelCStarAlg b hb →⋆ₐ[ℂ] (K →L[ℂ] K)) :
    have := (isClosed_woldCuntzSubspace hconv π).completeSpace_coe
    IsCuntzRep (woldCuntzRep hconv π) := by
  have := (isClosed_woldCuntzSubspace hconv π).completeSpace_coe; dsimp only
  exact (isCuntzRep_iff_map_vacProj_eq_zero hconv _).mpr (woldCuntzRep_vacProj hconv π)

/-- Any unital $*$-representation of $C^*(\mathbf{W})$ annihilating `vacProj n` annihilates every
compact operator in $C^*(\mathbf{W})$. -/
theorem map_eq_zero_of_isCompactOperator_of_map_vacProj_eq_zero (hconv : DefectNormConverges b hb)
    (π : modelCStarAlg b hb →⋆ₐ[ℂ] (K →L[ℂ] K))
    (hvac : π ⟨vacProj n, vacProj_mem_modelCStarAlg hconv⟩ = 0)
    (a : modelCStarAlg b hb) (ha : IsCompactOperator (a : FullFockSpace n →L[ℂ] FullFockSpace n)) :
    π a = 0 := by
  let J : TwoSidedIdeal (modelCStarAlg b hb) := TwoSidedIdeal.ker π.toRingHom
  have hJ_closed : IsClosed (J : Set (modelCStarAlg b hb)) := by
    rw [show (J : Set (modelCStarAlg b hb)) = {x | π x = 0} by
      ext x; exact TwoSidedIdeal.mem_ker (f := π.toRingHom)]
    exact isClosed_eq (NonUnitalStarAlgHom.toContinuousLinearMap π.toNonUnitalStarAlgHom).continuous
      continuous_const
  have hJ_ne : J ≠ ⊥ := fun hbot ↦ by
    have h0 : pVac hconv = 0 :=
      (TwoSidedIdeal.mem_bot _).mp (hbot ▸ (TwoSidedIdeal.mem_ker (f := π.toRingHom)).mpr hvac)
    have hv := congrArg (fun x : modelCStarAlg b hb ↦ x.1 (fockVac n)) h0
    rw [ZeroMemClass.coe_zero, zero_apply, fockVac_def, vacProj_apply_fockBasisVec,
      ite_eq_left rfl, fockVac_def] at hv; exact fockBasisVec_ne_zero n 1 hv
  exact (TwoSidedIdeal.mem_ker (f := π.toRingHom)).mp
    ((theorem_compact_unique_minimal_ideal b hb hconv).2.2.2.1 J hJ_closed hJ_ne
      ((mem_modelCompactIdeal_iff b hb).mpr ha))
theorem woldCuntzRep_compact_eq_zero (hconv : DefectNormConverges b hb)
    (π : modelCStarAlg b hb →⋆ₐ[ℂ] (K →L[ℂ] K)) (a : modelCStarAlg b hb)
    (ha : IsCompactOperator (a : FullFockSpace n →L[ℂ] FullFockSpace n)) :
    have := (isClosed_woldCuntzSubspace hconv π).completeSpace_coe
    woldCuntzRep hconv π a = 0 := by
  have := (isClosed_woldCuntzSubspace hconv π).completeSpace_coe; dsimp only
  exact map_eq_zero_of_isCompactOperator_of_map_vacProj_eq_zero hconv _
    (woldCuntzRep_vacProj hconv π) a ha
theorem areDisjointReps_woldShiftRep_woldCuntzRep (hconv : DefectNormConverges b hb)
    (π : modelCStarAlg b hb →⋆ₐ[ℂ] (K →L[ℂ] K)) :
    have := (isClosed_woldShiftSubspace hconv π).completeSpace_coe
    have := (isClosed_woldCuntzSubspace hconv π).completeSpace_coe
    AreDisjointReps (woldShiftRep hconv π) (woldCuntzRep hconv π) := by
  have := (isClosed_woldShiftSubspace hconv π).completeSpace_coe
  have := (isClosed_woldCuntzSubspace hconv π).completeSpace_coe; dsimp only; intro A hA
  have hP₁_self : ∀ x : K, π (pVac hconv) (π (pVac hconv) x) = π (pVac hconv) x := fun x ↦ by
    change (π (pVac hconv) * π (pVac hconv)) x = π (pVac hconv) x
    rw [← map_mul, show pVac hconv * pVac hconv = pVac hconv from Subtype.ext (vacProj_mul_self n)]
  let B := A.comp (woldShiftSubspace hconv π).orthogonalProjectionOnto
  have hker : woldShiftSubspace hconv π ≤ LinearMap.ker B.toLinearMap := by
    rw [woldShiftSubspace]
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      ((show (LinearMap.ker B.toLinearMap : Set K) = {y | B y = 0} by ext; simp) ▸
        isClosed_eq B.continuous continuous_const)
    rintro _ ⟨β, x, rfl⟩
    let v : woldShiftSubspace hconv π := ⟨_, Submodule.le_topologicalClosure _
      (Submodule.subset_span ⟨β, x, rfl⟩)⟩
    let g : woldShiftSubspace hconv π := ⟨π (pVac hconv) x, by
      have h1 : π (wWord b hb 1) (π (pVac hconv) x) ∈ woldShiftSubspace hconv π :=
        Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨1, x, rfl⟩)
      rwa [show wWord b hb 1 = 1 from Subtype.ext (wordOp_one _), map_one, one_apply_eq_self] at h1⟩
    change A ((woldShiftSubspace hconv π).orthogonalProjectionOnto v.1) = 0
    rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self v,
      show v = woldShiftRep hconv π (wWord b hb β) (woldShiftRep hconv π (pVac hconv) g) from
        Subtype.ext (by change _ = π _ (π (pVac hconv) (π (pVac hconv) x)); rw [hP₁_self])]
    have h1 := DFunLike.congr_fun (hA (wWord b hb β)) (woldShiftRep hconv π (pVac hconv) g)
    have h2 := DFunLike.congr_fun (hA (pVac hconv)) g; simp only [comp_apply] at h1 h2
    rw [h1, h2, woldCuntzRep_vacProj hconv π, zero_apply, map_zero]
  ext1 v; have hBv : B v.1 = 0 := hker v.2
  change A ((woldShiftSubspace hconv π).orthogonalProjectionOnto v.1) = 0 at hBv
  rwa [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self v] at hBv

/-- Theorem 4.2: Wold decomposition for any unital $*$-representation
$\pi : C^*(\mathbf{W}) \to B(\mathcal{K})$. -/
theorem theorem_wold_decomposition (hconv : DefectNormConverges b hb)
    (π : modelCStarAlg b hb →⋆ₐ[ℂ] (K →L[ℂ] K)) :
    have := (isClosed_woldShiftSubspace hconv π).completeSpace_coe
    have := (isClosed_woldCuntzSubspace hconv π).completeSpace_coe
    have := (isClosed_woldDefectRange hconv π).completeSpace_coe
    (∀ a : modelCStarAlg b hb,
      (orthogonalDirectSumEquiv (woldShiftSubspace hconv π) :
        K →L[ℂ] WithLp 2 (woldShiftSubspace hconv π × woldCuntzSubspace hconv π)) ∘L π a =
      directSumRep (woldShiftRep hconv π) (woldCuntzRep hconv π) a ∘L
        (orthogonalDirectSumEquiv (woldShiftSubspace hconv π) : _ →L[ℂ] _)) ∧
    AreDisjointReps (woldShiftRep hconv π) (woldCuntzRep hconv π) ∧
    (∀ a : modelCStarAlg b hb,
      (woldShiftEquiv hconv π :
        HilbertTensor ℂ (FullFockSpace n) (woldDefectRange hconv π) →L[ℂ]
          woldShiftSubspace hconv π) ∘L
        mapL (a : FullFockSpace n →L[ℂ] FullFockSpace n) (.id ℂ (woldDefectRange hconv π)) =
      woldShiftRep hconv π a ∘L (woldShiftEquiv hconv π : _ →L[ℂ] _)) ∧
    (∀ a : modelCStarAlg b hb,
      IsCompactOperator (a : FullFockSpace n →L[ℂ] FullFockSpace n) →
        woldCuntzRep hconv π a = 0) ∧
    IsCuntzRep (woldCuntzRep hconv π) := by
  have := (isClosed_woldShiftSubspace hconv π).completeSpace_coe
  have := (isClosed_woldCuntzSubspace hconv π).completeSpace_coe
  have := (isClosed_woldDefectRange hconv π).completeSpace_coe; dsimp only
  refine ⟨fun a ↦ ?_, areDisjointReps_woldShiftRep_woldCuntzRep hconv π,
    woldShiftEquiv_intertwines hconv π, woldCuntzRep_compact_eq_zero hconv π,
    isCuntzRep_woldCuntzRep hconv π⟩
  ext1 x; let M := woldShiftSubspace hconv π
  let u : M := M.orthogonalProjectionOnto x; let v : Mᗮ := Mᗮ.orthogonalProjectionOnto x
  have hx : x = (u : K) + (v : K) := by
    simp only [u, v, Submodule.orthogonalProjectionOnto_orthogonal]
    change x = (M.orthogonalProjectionOnto x : K) + (x - M.orthogonalProjectionOnto x); abel
  have hu := woldShiftSubspace_invariant hconv π a u.2
  have hv := woldCuntzSubspace_invariant hconv π a v.2
  refine withLpProd_ext (Subtype.ext ?_) (Subtype.ext ?_)
  · change (M.orthogonalProjectionOnto (π a x) : K) = π a (u : K)
    rw [hx, map_add, map_add,
      show M.orthogonalProjectionOnto (π a (u : K)) = ⟨π a (u : K), hu⟩ from
        Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨π a (u : K), hu⟩,
      Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr hv, add_zero]
  · change (Mᗮ.orthogonalProjectionOnto (π a x) : K) = π a (v : K)
    rw [hx, map_add, map_add,
      show Mᗮ.orthogonalProjectionOnto (π a (v : K)) = ⟨π a (v : K), hv⟩ from
        Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨π a (v : K), hv⟩,
      Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr (M.le_orthogonal_orthogonal hu), zero_add]

/-- Two Hilbert spaces of equal Hilbert dimension are unitarily equivalent. -/
theorem exists_unitary_of_hilbertDim_eq {G : Type u} {G' : Type v}
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    [NormedAddCommGroup G'] [InnerProductSpace ℂ G'] [CompleteSpace G']
    (hdim : Cardinal.lift.{v} (hilbertDim G) = Cardinal.lift.{u} (hilbertDim G')) :
    Nonempty (G ≃ₗᵢ[ℂ] G') := by
  obtain ⟨eU⟩ := Cardinal.eq.mp <| by simpa only [hilbertDim_def, ← Cardinal.mk_uLift] using hdim
  let e := Equiv.ulift.symm.trans (eU.trans Equiv.ulift)
  let reidx : lp (fun _ : (exists_hilbertBasis ℂ G).choose ↦ ℂ) 2 ≃ₗᵢ[ℂ]
      lp (fun _ : (exists_hilbertBasis ℂ G').choose ↦ ℂ) 2 :=
    { toFun := fun f ↦ ⟨f ∘ e.symm, (memℓp_gen_iff (by norm_num)).mpr
        (e.symm.summable_iff.mpr ((memℓp_gen_iff (by norm_num)).mp f.2))⟩
      invFun := fun g ↦ ⟨g ∘ e, (memℓp_gen_iff (by norm_num)).mpr
        (e.summable_iff.mpr ((memℓp_gen_iff (by norm_num)).mp g.2))⟩
      map_add' := fun _ _ ↦ by ext; rfl
      map_smul' := fun _ _ ↦ by ext; rfl
      left_inv := fun f ↦ by ext i; exact congrArg f (e.symm_apply_apply i)
      right_inv := fun g ↦ by ext j; exact congrArg g (e.apply_symm_apply j)
      norm_map' := fun f ↦ by
        let y : lp (fun _ : (exists_hilbertBasis ℂ G').choose ↦ ℂ) 2 :=
          ⟨f ∘ e.symm, (memℓp_gen_iff (by norm_num)).mpr
            (e.symm.summable_iff.mpr ((memℓp_gen_iff (by norm_num)).mp f.2))⟩
        have h1 := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) y
        have h3 := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) f
        simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h1 h3
        change ‖y‖ = ‖f‖; nlinarith [norm_nonneg f, norm_nonneg y,
          show ‖y‖ ^ 2 = ‖f‖ ^ 2 by rw [h1, h3]; exact e.symm.tsum_eq fun i ↦ ‖f i‖ ^ 2] }
  exact ⟨(exists_hilbertBasis ℂ G).choose_spec.choose.repr.trans
    (reidx.trans (exists_hilbertBasis ℂ G').choose_spec.choose.repr.symm)⟩
private theorem woldShiftSubspace_map_of_intertwine {L₁ : Type u} {L₂ : Type v}
    [NormedAddCommGroup L₁] [InnerProductSpace ℂ L₁] [CompleteSpace L₁]
    [NormedAddCommGroup L₂] [InnerProductSpace ℂ L₂] [CompleteSpace L₂]
    (hconv : DefectNormConverges b hb) (ρ₁ : modelCStarAlg b hb →⋆ₐ[ℂ] (L₁ →L[ℂ] L₁))
    (ρ₂ : modelCStarAlg b hb →⋆ₐ[ℂ] (L₂ →L[ℂ] L₂)) (V : L₁ ≃ₗᵢ[ℂ] L₂)
    (hV : ∀ a x, V (ρ₁ a x) = ρ₂ a (V x)) {x : L₁} (hx : x ∈ woldShiftSubspace hconv ρ₁) :
    V x ∈ woldShiftSubspace hconv ρ₂ :=
  (show woldShiftSubspace hconv ρ₁ ≤ (woldShiftSubspace hconv ρ₂).comap V.toLinearMap by
    rw [woldShiftSubspace]
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      ((isClosed_woldShiftSubspace hconv ρ₂).preimage V.continuous)
    rintro _ ⟨β, z, rfl⟩
    change V (ρ₁ (wWord b hb β) (ρ₁ (pVac hconv) z)) ∈ woldShiftSubspace hconv ρ₂
    rw [hV, hV]; exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨β, V z, rfl⟩)) hx
private def restrictUnitary {L₁ : Type u} {L₂ : Type v}
    [NormedAddCommGroup L₁] [InnerProductSpace ℂ L₁]
    [NormedAddCommGroup L₂] [InnerProductSpace ℂ L₂]
    (U : L₁ ≃ₗᵢ[ℂ] L₂) (M₁ : Submodule ℂ L₁) (M₂ : Submodule ℂ L₂)
    (h₁ : ∀ x ∈ M₁, U x ∈ M₂) (h₂ : ∀ y ∈ M₂, U.symm y ∈ M₁) : M₁ ≃ₗᵢ[ℂ] M₂ where
  toFun x := ⟨U x.1, h₁ x.1 x.2⟩; invFun y := ⟨U.symm y.1, h₂ y.1 y.2⟩
  map_add' _ _ := Subtype.ext (map_add U _ _); map_smul' _ _ := Subtype.ext (map_smul U _ _)
  left_inv x := Subtype.ext (U.symm_apply_apply x.1)
  right_inv y := Subtype.ext (U.apply_symm_apply y.1); norm_map' x := U.norm_map x.1

/-- Unitary equivalence criterion in Theorem 4.2: two unital $*$-representations
$\pi, \pi'$ of $C^*(\mathbf{W})$ are unitarily equivalent iff their defect spaces have equal
Hilbert dimension and their Cuntz summands $\pi_1, \pi'_1$ are unitarily equivalent. -/
theorem theorem_wold_unitarilyEquiv_iff {K' : Type v}
    [NormedAddCommGroup K'] [InnerProductSpace ℂ K'] [CompleteSpace K']
    (hconv : DefectNormConverges b hb) (π : modelCStarAlg b hb →⋆ₐ[ℂ] (K →L[ℂ] K))
    (π' : modelCStarAlg b hb →⋆ₐ[ℂ] (K' →L[ℂ] K')) :
    have := (isClosed_woldDefectRange hconv π).completeSpace_coe
    have := (isClosed_woldDefectRange hconv π').completeSpace_coe
    have := (isClosed_woldCuntzSubspace hconv π).completeSpace_coe
    have := (isClosed_woldCuntzSubspace hconv π').completeSpace_coe
    RepsUnitarilyEquiv π π' ↔
      Cardinal.lift.{v} (hilbertDim (woldDefectRange hconv π)) =
        Cardinal.lift.{u} (hilbertDim (woldDefectRange hconv π')) ∧
      RepsUnitarilyEquiv (woldCuntzRep hconv π) (woldCuntzRep hconv π') := by
  have := (isClosed_woldDefectRange hconv π).completeSpace_coe
  have := (isClosed_woldDefectRange hconv π').completeSpace_coe
  have := (isClosed_woldShiftSubspace hconv π).completeSpace_coe
  have := (isClosed_woldShiftSubspace hconv π').completeSpace_coe
  have := (isClosed_woldCuntzSubspace hconv π).completeSpace_coe
  have := (isClosed_woldCuntzSubspace hconv π').completeSpace_coe; dsimp only
  constructor
  · rintro ⟨U, hU⟩
    have hUa : ∀ a x, U (π a x) = π' a (U x) := fun a x ↦ DFunLike.congr_fun (hU a) x
    have hUs : ∀ a y, U.symm (π' a y) = π a (U.symm y) := fun a y ↦
      U.injective (by rw [U.apply_symm_apply, hUa, U.apply_symm_apply])
    exact ⟨hilbertDim_eq_of_linearIsometryEquiv (restrictUnitary U (woldDefectRange hconv π)
        (woldDefectRange hconv π')
        (fun _ ⟨x, hx⟩ ↦ ⟨U x, hx ▸ (hUa (pVac hconv) x).symm⟩)
        (fun _ ⟨y, hy⟩ ↦ ⟨U.symm y, hy ▸ (hUs (pVac hconv) y).symm⟩)),
      ⟨restrictUnitary U (woldCuntzSubspace hconv π) (woldCuntzSubspace hconv π')
        (fun _ hv y hy ↦ by
          rw [← U.apply_symm_apply y, U.inner_map_map]
          exact hv _ (woldShiftSubspace_map_of_intertwine hconv π' π U.symm hUs hy))
        (fun _ hv x hx ↦ by
          rw [← U.symm_apply_apply x, U.symm.inner_map_map]
          exact hv _ (woldShiftSubspace_map_of_intertwine hconv π π' U hUa hx)),
        fun a ↦ by ext1 v; exact Subtype.ext (hUa a v.1)⟩⟩
  · rintro ⟨hdim, ⟨U₁, hU₁⟩⟩; obtain ⟨W⟩ := exists_unitary_of_hilbertDim_eq hdim
    let IW := congrIsometry (.refl ℂ (FullFockSpace n)) W
    let U₀ := (woldShiftEquiv hconv π).symm.trans (IW.trans (woldShiftEquiv hconv π'))
    have hU₀ : ∀ a : modelCStarAlg b hb,
        (U₀ : _ →L[ℂ] _) ∘L woldShiftRep hconv π a = woldShiftRep hconv π' a ∘L (U₀ : _ →L[ℂ] _) :=
      fun a ↦ by
        have hIW : (IW : _ →L[ℂ] _) ∘L
              mapL (a : FullFockSpace n →L[ℂ] FullFockSpace n) (.id ℂ (woldDefectRange hconv π)) =
            mapL (a : FullFockSpace n →L[ℂ] FullFockSpace n) (.id ℂ (woldDefectRange hconv π')) ∘L
              (IW : _ →L[ℂ] _) := hom_ext fun _ _ ↦ by simp [IW]
        ext1 v
        have h1' : (woldShiftEquiv hconv π).symm (woldShiftRep hconv π a v) =
            mapL (a : FullFockSpace n →L[ℂ] FullFockSpace n) (.id ℂ (woldDefectRange hconv π))
              ((woldShiftEquiv hconv π).symm v) := (woldShiftEquiv hconv π).injective <| by
          rw [LinearIsometryEquiv.apply_symm_apply]
          have h1v := (DFunLike.congr_fun (woldShiftEquiv_intertwines hconv π a)
            ((woldShiftEquiv hconv π).symm v)).symm
          change woldShiftRep hconv π a (woldShiftEquiv hconv π ((woldShiftEquiv hconv π).symm v)) =
            woldShiftEquiv hconv π _ at h1v; rwa [LinearIsometryEquiv.apply_symm_apply] at h1v
        change woldShiftEquiv hconv π'
            (IW ((woldShiftEquiv hconv π).symm (woldShiftRep hconv π a v))) =
          woldShiftRep hconv π' a (woldShiftEquiv hconv π' (IW ((woldShiftEquiv hconv π).symm v)))
        rw [h1', show IW (mapL (a : FullFockSpace n →L[ℂ] FullFockSpace n) _ _) =
          mapL (a : FullFockSpace n →L[ℂ] FullFockSpace n) _ (IW _) from DFunLike.congr_fun hIW _]
        exact DFunLike.congr_fun (woldShiftEquiv_intertwines hconv π' a) _
    let E := orthogonalDirectSumEquiv (woldShiftSubspace hconv π)
    let E' := orthogonalDirectSumEquiv (woldShiftSubspace hconv π')
    refine ⟨E.trans ((U₀.withLpProdCongr 2 U₁).trans E'.symm), fun a ↦ ?_⟩
    ext1 x; apply E'.injective
    change E' (E'.symm ((U₀.withLpProdCongr 2 U₁) (E (π a x)))) =
      E' (π' a (E'.symm ((U₀.withLpProdCongr 2 U₁) (E x))))
    rw [E'.apply_symm_apply,
      show E' (π' a _) = directSumRep (woldShiftRep hconv π') (woldCuntzRep hconv π') a (E' _)
        from DFunLike.congr_fun ((theorem_wold_decomposition hconv π').1 a) _,
      E'.apply_symm_apply,
      show E (π a x) = directSumRep (woldShiftRep hconv π) (woldCuntzRep hconv π) a (E x)
        from DFunLike.congr_fun ((theorem_wold_decomposition hconv π).1 a) x]
    exact withLpProd_ext (DFunLike.congr_fun (hU₀ a) (E x).fst)
      (DFunLike.congr_fun (hU₁ a) (E x).snd)

end WoldDecomposition

end Papers.arxiv_2404_09073
