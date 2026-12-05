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

public import Papers.arxiv_2404_09073.InvariantSubspaces
public import Papers.arxiv_2404_09073.RegularCommutantLifting
public import Papers.arxiv_2404_09073.Uniqueness

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.InnerProductSpace.Gram.Factor

/-!
# Section 5: Commutant Lifting, Factorizations, and Toeplitz-Corona Theorems

Formalization of Section 5 (Proposition 5.1, Theorem 5.2, Corollary 5.3, Theorem 5.4, repaired
Corollary 5.5, and repaired Theorem 5.6, together with counterexamples to the reversed domain
hypotheses in the printed Corollary 5.5 and Theorem 5.6) of Gelu Popescu, *Noncommutative domains,
universal operator models, and operator algebras, II* (`arXiv:2404.09073v1`), verified under
standard Lean axioms.
-/

public section

namespace Papers.arxiv_2404_09073

open Filter Topology ContinuousLinearMap HilbertTensor
open scoped InnerProductSpace InnerProduct ComplexConjugate ComplexOrder

universe u

/-! ### Auxiliary Hilbert-Space Helpers -/

section Helpers

private theorem tensorModel_eq {n : ℕ} {b : FreeMonoid (Fin n) → ℝ}
    (hb : HasPositiveBoundedWeights b) {K : Type u}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] (i : Fin n) :
    tensorModel b hb K i = mapL (weightedLeftCreation b hb i) (.id ℂ K) := rfl

private theorem re_inner_self_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (x : H) : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := by
  rw [inner_self_eq_norm_sq_to_K]; norm_cast

private theorem norm_le_one_of_comp_adjoint_eq_one {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {F : H →L[ℂ] K} (hF : F ∘L F† = 1) : ‖F‖ ≤ 1 := by
  rw [← ContinuousLinearMap.adjoint.norm_map]
  refine opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]; have hsq : ‖F.adjoint x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← re_inner_self_sq, ← re_inner_self_sq, adjoint_inner_left, ← comp_apply, hF,
      one_apply_eq_self]
  nlinarith [norm_nonneg (F.adjoint x), norm_nonneg x]

private theorem isSelfAdjoint_comp_adjoint {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (A : H →L[ℂ] K) : IsSelfAdjoint (A ∘L A†) := by
  rw [isSelfAdjoint_iff', adjoint_comp, adjoint_adjoint]

private theorem comp_adjoint_le_iff_norm_adjoint_le {H₁ H₂ K : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (A : H₁ →L[ℂ] K) (B : H₂ →L[ℂ] K) :
    A ∘L A† ≤ B ∘L B† ↔ ∀ x : K, ‖A.adjoint x‖ ≤ ‖B.adjoint x‖ := by
  constructor
  · intro hAB x
    have h0 : 0 ≤ B ∘L B† - A ∘L A† := sub_nonneg.mpr hAB
    have hre : 0 ≤ (⟪x, (B ∘L B† - A ∘L A†) x⟫_ℂ).re := by
      rw [← norm_sqrt_apply_sq h0 x]; exact sq_nonneg _
    rw [sub_apply, inner_sub_right, Complex.sub_re, comp_apply, comp_apply,
      ← adjoint_inner_left B, ← adjoint_inner_left A, re_inner_self_sq, re_inner_self_sq] at hre
    nlinarith [norm_nonneg (A.adjoint x), norm_nonneg (B.adjoint x)]
  · intro hnorm
    refine le_of_re_inner_le
      (isSelfAdjoint_comp_adjoint A) (isSelfAdjoint_comp_adjoint B) fun x ↦ ?_
    rw [comp_apply, comp_apply, ← adjoint_inner_left A, ← adjoint_inner_left B,
      re_inner_self_sq, re_inner_self_sq]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hnorm x)

/-- Coordinate projection `PiLp 2 (fun _ : Fin m ↦ F) →L[ℂ] F`. -/
private noncomputable def piLpProj {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (m : ℕ) (k : Fin m) : PiLp 2 (fun _ : Fin m ↦ F) →L[ℂ] F :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ x k, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 fun x ↦ by rw [one_mul]; exact PiLp.norm_apply_le x k

/-- Coordinate inclusion `F →L[ℂ] PiLp 2 (fun _ : Fin m ↦ F)`. -/
private noncomputable def piLpIncl {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (m : ℕ) (k : Fin m) : F →L[ℂ] PiLp 2 (fun _ : Fin m ↦ F) :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ WithLp.toLp 2 (Pi.single (M := fun _ : Fin m ↦ F) k v)
      map_add' := fun u v ↦ by
        apply (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin m ↦ F)).injective
        funext j; change Pi.single (M := fun _ : Fin m ↦ F) k (u + v) j =
          Pi.single (M := fun _ : Fin m ↦ F) k u j + Pi.single (M := fun _ : Fin m ↦ F) k v j
        rw [Pi.single_add]; rfl
      map_smul' := fun c v ↦ by
        apply (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin m ↦ F)).injective
        funext j; change Pi.single (M := fun _ : Fin m ↦ F) k (c • v) j =
          c • Pi.single (M := fun _ : Fin m ↦ F) k v j
        rw [Pi.single_smul]; rfl }
    1 fun v ↦ by
      change ‖(WithLp.toLp 2 (Pi.single (M := fun _ : Fin m ↦ F) k v) :
        PiLp 2 (fun _ : Fin m ↦ F))‖ ≤ 1 * ‖v‖
      rw [one_mul]
      have hsq : ‖(WithLp.toLp 2 (Pi.single (M := fun _ : Fin m ↦ F) k v) :
          PiLp 2 (fun _ : Fin m ↦ F))‖ ^ 2 = ‖v‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        change ∑ j : Fin m, ‖Pi.single (M := fun _ : Fin m ↦ F) k v j‖ ^ 2 = ‖v‖ ^ 2
        rw [Finset.sum_eq_single k (fun j _ hjk ↦ by rw [Pi.single_eq_of_ne hjk, norm_zero, sq,
          mul_zero]) (fun hk ↦ absurd (Finset.mem_univ k) hk), Pi.single_eq_same]
      nlinarith [norm_nonneg (WithLp.toLp 2 (Pi.single (M := fun _ : Fin m ↦ F) k v) :
        PiLp 2 (fun _ : Fin m ↦ F)), norm_nonneg v]

private theorem piLpProj_comp_piLpIncl {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (m : ℕ) (j k : Fin m) :
    (piLpProj (F := F) m j) ∘L (piLpIncl (F := F) m k) = if j = k then 1 else 0 := by
  ext v; change Pi.single (M := fun _ : Fin m ↦ F) k v j = _
  split_ifs with h
  · subst h; rw [Pi.single_eq_same, one_apply_eq_self]
  · rw [Pi.single_eq_of_ne h, zero_apply]

private theorem inner_piLpProj_eq_inner_piLpIncl {F : Type u} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] (m : ℕ) (k : Fin m)
    (x : PiLp 2 (fun _ : Fin m ↦ F)) (v : F) :
    ⟪piLpProj m k x, v⟫_ℂ = ⟪x, piLpIncl m k v⟫_ℂ := by
  rw [PiLp.inner_apply]
  change ⟪x k, v⟫_ℂ = ∑ j : Fin m, ⟪x j, Pi.single (M := fun _ : Fin m ↦ F) k v j⟫_ℂ
  rw [Finset.sum_eq_single k (fun j _ hjk ↦ by rw [Pi.single_eq_of_ne hjk, inner_zero_right])
    (fun hk ↦ absurd (Finset.mem_univ k) hk), Pi.single_eq_same]

end Helpers

/-! ### Proposition 5.1: Isometric Reduction of Commutant Lifting -/

section Proposition51

variable {n : ℕ}

/-- Image of a closed jointly co-invariant subspace under an intertwining isometry `V` is closed
and jointly co-invariant. -/
theorem isJointCoinvariant_map_of_isometry_intertwine {bf bg : FreeMonoid (Fin n) → ℝ}
    {hbf : HasPositiveBoundedWeights bf} {hbg : HasPositiveBoundedWeights bg}
    {Estar F : Type u}
    [NormedAddCommGroup Estar] [InnerProductSpace ℂ Estar]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (V : HilbertTensor ℂ (FullFockSpace n) Estar →ₗᵢ[ℂ] HilbertTensor ℂ (FullFockSpace n) F)
    (hV : ∀ i : Fin n,
      V.toContinuousLinearMap ∘L (tensorModel bf hbf Estar i)† =
        (tensorModel bg hbg F i)† ∘L V.toContinuousLinearMap)
    {G₂ : Submodule ℂ (HilbertTensor ℂ (FullFockSpace n) Estar)}
    (hG₂ : IsJointCoinvariant (tensorModel bf hbf Estar) G₂) :
    IsJointCoinvariant (tensorModel bg hbg F) (G₂.map V.toLinearMap) := by
  obtain ⟨hG₂cl, hG₂inv⟩ := (isJointCoinvariant_iff _ _).mp hG₂
  refine (isJointCoinvariant_iff _ _).mpr ⟨?_, ?_⟩
  · exact V.isometry.isClosedEmbedding.isClosedMap (G₂ : Set _) hG₂cl
  · rintro i _ ⟨x, hx, rfl⟩
    refine ⟨(tensorModel bf hbf Estar i).adjoint x, hG₂inv i x hx, ?_⟩
    exact DFunLike.congr_fun (hV i) x

/-- Restriction of an isometry `V` to `G →ₗᵢ[ℂ] G.map V.toLinearMap`. -/
noncomputable def restrictToImageIsometry {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (V : H →ₗᵢ[ℂ] K) (G : Submodule ℂ H) : G →ₗᵢ[ℂ] G.map V.toLinearMap where
  toLinearMap :=
    { toFun := fun x ↦ ⟨V x.1, x.1, x.2, rfl⟩
      map_add' := fun x y ↦ Subtype.ext (map_add V x.1 y.1)
      map_smul' := fun c x ↦ Subtype.ext (map_smul V c x.1) }
  norm_map' x := V.norm_map x.1

@[simp] theorem restrictToImageIsometry_apply {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (V : H →ₗᵢ[ℂ] K) (G : Submodule ℂ H) (x : G) :
    ((restrictToImageIsometry V G x : G.map V.toLinearMap) : K) = V x.1 := by rfl

/-- **Proposition 5.1** (`\label{reduction}`, `main.tex:1820-1869`): given an intertwining isometry
$V : F^2(H_n) \widehat{\otimes} \mathcal{E}_* \to F^2(H_n) \widehat{\otimes} \mathcal{F}$,
jointly co-invariant closed subspaces $\mathcal{G}_1 \subseteq F^2(H_n) \widehat{\otimes}
\mathcal{E}$ and $\mathcal{G}_2 \subseteq F^2(H_n) \widehat{\otimes} \mathcal{E}_*$, and
$X : \mathcal{G}_1 \to \mathcal{G}_2$ with $\tilde{X} = (V|_{\mathcal{G}_2}) X :
\mathcal{G}_1 \to V(\mathcal{G}_2)$,
(i) $X$ intertwines the compressions of $\mathbf{W}^{(g)} \otimes I_{\mathcal{E}}$ and
$\mathbf{W}^{(f)} \otimes I_{\mathcal{E}_*}$ if and only if $\tilde{X}$ intertwines the
compressions of $\mathbf{W}^{(g)} \otimes I_{\mathcal{E}}$ and
$\mathbf{W}^{(g)} \otimes I_{\mathcal{F}}$;
(ii) $\|X\| \le 1 \iff \|\tilde{X}\| \le 1$ (with $\|\tilde{X}\| = \|X\|$). -/
theorem proposition_commutant_reduction {bf bg : FreeMonoid (Fin n) → ℝ}
    {hbf : HasPositiveBoundedWeights bf} {hbg : HasPositiveBoundedWeights bg}
    {E Estar F : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup Estar] [InnerProductSpace ℂ Estar]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (V : HilbertTensor ℂ (FullFockSpace n) Estar →ₗᵢ[ℂ] HilbertTensor ℂ (FullFockSpace n) F)
    (hV : ∀ i : Fin n,
      V.toContinuousLinearMap ∘L (tensorModel bf hbf Estar i)† =
        (tensorModel bg hbg F i)† ∘L V.toContinuousLinearMap)
    {G₁ : Submodule ℂ (HilbertTensor ℂ (FullFockSpace n) E)}
    {G₂ : Submodule ℂ (HilbertTensor ℂ (FullFockSpace n) Estar)}
    [CompleteSpace G₁] [CompleteSpace G₂] [CompleteSpace (G₂.map V.toLinearMap)]
    (hG₂ : IsJointCoinvariant (tensorModel bf hbf Estar) G₂)
    (X : G₁ →L[ℂ] G₂) :
    let Xtilde : G₁ →L[ℂ] G₂.map V.toLinearMap :=
      (restrictToImageIsometry V G₂).toContinuousLinearMap ∘L X
    ((∀ i : Fin n,
        X ∘L coinvCompression (tensorModel bg hbg E) G₁ i =
          coinvCompression (tensorModel bf hbf Estar) G₂ i ∘L X) ↔
      (∀ i : Fin n,
        Xtilde ∘L coinvCompression (tensorModel bg hbg E) G₁ i =
          coinvCompression (tensorModel bg hbg F) (G₂.map V.toLinearMap) i ∘L Xtilde)) ∧
    ‖Xtilde‖ = ‖X‖ ∧
    (‖X‖ ≤ 1 ↔ ‖Xtilde‖ ≤ 1) := by
  have hVG₂ := isJointCoinvariant_map_of_isometry_intertwine V hV hG₂
  let Vres := restrictToImageIsometry V G₂
  let Xtilde : G₁ →L[ℂ] G₂.map V.toLinearMap := Vres.toContinuousLinearMap ∘L X
  have hVres_adj_apply : ∀ (i : Fin n) (x : G₂),
      Vres ((coinvCompression (tensorModel bf hbf Estar) G₂ i).adjoint x) =
        (coinvCompression (tensorModel bg hbg F) (G₂.map V.toLinearMap) i).adjoint (Vres x) :=
    fun i x ↦ Subtype.ext <| by
      have h1 := coinvCompression_adjoint_eq_restrict (tensorModel bf hbf Estar) hG₂ i x
      have h2 := coinvCompression_adjoint_eq_restrict (tensorModel bg hbg F) hVG₂ i (Vres x)
      exact (congrArg V h1).trans ((DFunLike.congr_fun (hV i) x.1).trans h2.symm)
  have hVres_inter : ∀ (i : Fin n) (x : G₂),
      coinvCompression (tensorModel bg hbg F) (G₂.map V.toLinearMap) i (Vres x) =
        Vres (coinvCompression (tensorModel bf hbf Estar) G₂ i x) := fun i x ↦ by
    refine ext_inner_left ℂ fun y ↦ ?_
    rcases y with ⟨_, z, hz, rfl⟩
    have hy : (⟨V.toLinearMap z, z, hz, rfl⟩ : G₂.map V.toLinearMap) = Vres ⟨z, hz⟩ := rfl
    rw [hy, ← adjoint_inner_left, ← hVres_adj_apply i ⟨z, hz⟩,
      Vres.inner_map_map, Vres.inner_map_map, adjoint_inner_left]
  have hnorm : ‖Xtilde‖ = ‖X‖ := le_antisymm
    (opNorm_le_bound _ (opNorm_nonneg X) fun x ↦ by
      change ‖Vres (X x)‖ ≤ _; rw [Vres.norm_map]; exact X.le_opNorm x)
    (opNorm_le_bound _ (opNorm_nonneg Xtilde) fun x ↦ by
      rw [← Vres.norm_map (X x)]; exact Xtilde.le_opNorm x)
  refine ⟨⟨fun hX i ↦ ?_, fun hXt i ↦ ?_⟩, hnorm, by rw [hnorm]⟩
  · ext1 x
    have h1 := DFunLike.congr_fun (hX i) x
    simp only [comp_apply] at h1 ⊢
    exact (congrArg Vres h1).trans (hVres_inter i (X x)).symm
  · ext1 x; apply Vres.injective
    have h1 := DFunLike.congr_fun (hXt i) x
    simp only [comp_apply] at h1
    exact h1.trans (hVres_inter i (X x))

end Proposition51

/-! ### Theorem 5.2 and Corollary 5.3: Commutant Lifting and Multi-Analytic Factorization -/

section Theorem52

variable {n : ℕ}

private theorem theorem_commutant_lifting_isometry {bf bg : FreeMonoid (Fin n) → ℝ}
    (hf : IsAdmissible bf) (hreg : IsRegular bg) (hsub : PureDomainSubset.{0} bf bg)
    {E Estar H₁ H₂ : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup Estar] [InnerProductSpace ℂ Estar]
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {T : Fin n → (H₁ →L[ℂ] H₁)} {S : Fin n → (H₂ →L[ℂ] H₂)}
    (V₁ : H₁ →ₗᵢ[ℂ] HilbertTensor ℂ (FullFockSpace n) E)
    (V₂ : H₂ →ₗᵢ[ℂ] HilbertTensor ℂ (FullFockSpace n) Estar)
    (hV₁ : ∀ i : Fin n,
      V₁.toContinuousLinearMap ∘L (T i)† =
        (tensorModel bg ((isRegular_iff bg).mp hreg).1 E i)† ∘L V₁.toContinuousLinearMap)
    (hV₂ : ∀ i : Fin n,
      V₂.toContinuousLinearMap ∘L (S i)† =
        (tensorModel bf hf.hasPositiveBoundedWeights Estar i)† ∘L V₂.toContinuousLinearMap)
    (X : H₁ →L[ℂ] H₂) (hXnorm : ‖X‖ ≤ 1)
    (hX : ∀ i : Fin n, X ∘L T i = S i ∘L X) :
    ∃ (Γ : HilbertTensor ℂ (FullFockSpace n) E →L[ℂ] HilbertTensor ℂ (FullFockSpace n) Estar),
      ‖Γ‖ ≤ 1 ∧
      (∀ i : Fin n,
        Γ ∘L tensorModel bg ((isRegular_iff bg).mp hreg).1 E i =
          tensorModel bf hf.hasPositiveBoundedWeights Estar i ∘L Γ) ∧
      (∀ y : H₂, Γ.adjoint (V₂ y) = V₁ (X.adjoint y)) ∧
      ‖Γ‖ = ‖X‖ ∧
      ∃ (F : Type u) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℂ F) (_ : CompleteSpace F)
        (Φ : HilbertTensor ℂ (FullFockSpace n) E →L[ℂ] HilbertTensor ℂ (FullFockSpace n) F)
        (Fop : HilbertTensor ℂ (FullFockSpace n) F →L[ℂ] HilbertTensor ℂ (FullFockSpace n) Estar),
        ‖Φ‖ ≤ 1 ∧
        (∀ i : Fin n,
          Φ ∘L tensorModel bg ((isRegular_iff bg).mp hreg).1 E i =
            tensorModel bg ((isRegular_iff bg).mp hreg).1 F i ∘L Φ) ∧
        Fop ∘L Fop† = 1 ∧
        (∀ i : Fin n,
          Fop ∘L tensorModel bg ((isRegular_iff bg).mp hreg).1 F i =
            tensorModel bf hf.hasPositiveBoundedWeights Estar i ∘L Fop) ∧
        Γ = Fop ∘L Φ := by
  have hbf := hf.hasPositiveBoundedWeights
  have hbg := ((isRegular_iff bg).mp hreg).1
  obtain ⟨F, _, _, _, V, hV_raw⟩ := exists_tensor_intertwining_isometry hf hbf hbg hsub Estar
  have hV : ∀ i : Fin n,
      V.toContinuousLinearMap ∘L (tensorModel bf hbf Estar i)† =
        (tensorModel bg hbg F i)† ∘L V.toContinuousLinearMap := fun i ↦ by
    rw [tensorModel_eq, tensorModel_eq, adjoint_mapL_id_right, adjoint_mapL_id_right]
    exact hV_raw i
  let W₂ : H₂ →ₗᵢ[ℂ] HilbertTensor ℂ (FullFockSpace n) F := V.comp V₂
  have hW₂ : ∀ i : Fin n,
      W₂.toContinuousLinearMap ∘L (S i)† =
        (tensorModel bg hbg F i)† ∘L W₂.toContinuousLinearMap := fun i ↦ by
    ext x
    have h2 := DFunLike.congr_fun (hV₂ i) x
    simp only [comp_apply, LinearIsometry.coe_toContinuousLinearMap] at h2
    exact (congrArg V h2).trans (DFunLike.congr_fun (hV i) (V₂ x))
  obtain ⟨Φ, hΦinter, hΦadj, hΦnorm_eq⟩ :=
    regular_commutant_lifting_isometry hreg V₁ W₂ hV₁ hW₂ X hX
  let Fop : HilbertTensor ℂ (FullFockSpace n) F →L[ℂ] HilbertTensor ℂ (FullFockSpace n) Estar :=
    V.toContinuousLinearMap†
  let Γ : HilbertTensor ℂ (FullFockSpace n) E →L[ℂ] HilbertTensor ℂ (FullFockSpace n) Estar :=
    Fop ∘L Φ
  have hFop_coiso : Fop ∘L Fop† = 1 := by
    simp only [Fop, adjoint_adjoint]; exact V.adjoint_comp_self
  have hFop_inter : ∀ i : Fin n,
      Fop ∘L tensorModel bg hbg F i = tensorModel bf hbf Estar i ∘L Fop := fun i ↦ by
    simpa only [Fop, adjoint_comp, adjoint_adjoint] using (congrArg adjoint (hV i)).symm
  have hΓinter : ∀ i : Fin n,
      Γ ∘L tensorModel bg hbg E i = tensorModel bf hbf Estar i ∘L Γ := fun i ↦ by
    calc Γ ∘L tensorModel bg hbg E i
        = Fop ∘L (Φ ∘L tensorModel bg hbg E i) := by simp only [Γ, comp_assoc]
      _ = (Fop ∘L tensorModel bg hbg F i) ∘L Φ := by rw [hΦinter i]; simp only [comp_assoc]
      _ = tensorModel bf hbf Estar i ∘L Γ := by rw [hFop_inter i]; simp only [Γ, comp_assoc]
  have hΓadj : ∀ y : H₂, Γ.adjoint (V₂ y) = V₁ (X.adjoint y) := fun y ↦ by
    have h1 : Γ.adjoint (V₂ y) = Φ.adjoint (W₂ y) := by
      simp only [Γ, Fop, adjoint_comp, adjoint_adjoint, comp_apply]; rfl
    exact h1.trans (hΦadj y)
  have hΓnorm_eq : ‖Γ‖ = ‖X‖ := le_antisymm
    ((opNorm_comp_le Fop Φ).trans <|
      (mul_le_of_le_one_left (opNorm_nonneg Φ)
        (norm_le_one_of_comp_adjoint_eq_one hFop_coiso)).trans hΦnorm_eq.le)
    (by
      rw [← ContinuousLinearMap.adjoint.norm_map X, ← ContinuousLinearMap.adjoint.norm_map Γ]
      refine opNorm_le_bound _ (opNorm_nonneg Γ.adjoint) fun y ↦ ?_
      rw [← V₁.norm_map (X.adjoint y), ← hΓadj y, ← V₂.norm_map y]
      exact Γ.adjoint.le_opNorm (V₂ y))
  exact ⟨Γ, hΓnorm_eq.le.trans hXnorm, hΓinter, hΓadj, hΓnorm_eq,
    F, inferInstance, inferInstance, inferInstance, Φ, Fop,
    hΦnorm_eq.le.trans hXnorm, hΦinter, hFop_coiso, hFop_inter, rfl⟩

/-- **Theorem 5.2** (`\label{commutant}`, `main.tex:1893-1929`): let $f$ and $g$ be admissible
with $\mathcal{D}_{g^{-1}}$ regular and $\mathcal{D}_{f^{-1}}^{\mathrm{pure}} \subset
\mathcal{D}_{g^{-1}}^{\mathrm{pure}}$. For jointly co-invariant closed subspaces
$\mathcal{G}_1 \subseteq F^2(H_n) \widehat{\otimes} \mathcal{E}$ (under $\mathbf{W}^{(g)} \otimes
I_{\mathcal{E}}$) and $\mathcal{G}_2 \subseteq F^2(H_n) \widehat{\otimes} \mathcal{E}_*$ (under
$\mathbf{W}^{(f)} \otimes I_{\mathcal{E}_*}$) and any contractive intertwiner
$X : \mathcal{G}_1 \to \mathcal{G}_2$ of the compressions, there exist a contraction
$\Gamma : F^2(H_n) \widehat{\otimes} \mathcal{E} \to F^2(H_n) \widehat{\otimes} \mathcal{E}_*$
intertwining $\mathbf{W}^{(g)} \otimes I_{\mathcal{E}}$ with $\mathbf{W}^{(f)} \otimes
I_{\mathcal{E}_*}$ such that $\Gamma^*|_{\mathcal{G}_2} = X^*$ and $\|\Gamma\| = \|X\|$,
together with a Hilbert space $\mathcal{F}$, a contractive multi-analytic operator
$\Phi : F^2(H_n) \widehat{\otimes} \mathcal{E} \to F^2(H_n) \widehat{\otimes} \mathcal{F}$
commuting with $\mathbf{W}^{(g)} \otimes I$, and a co-isometric multi-analytic operator
$F : F^2(H_n) \widehat{\otimes} \mathcal{F} \to F^2(H_n) \widehat{\otimes} \mathcal{E}_*$
such that $\Gamma = F \Phi$. -/
theorem theorem_commutant_lifting {bf bg : FreeMonoid (Fin n) → ℝ}
    (hf : IsAdmissible bf) (hreg : IsRegular bg) (hsub : PureDomainSubset.{0} bf bg)
    {E Estar : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup Estar] [InnerProductSpace ℂ Estar]
    {G₁ : Submodule ℂ (HilbertTensor ℂ (FullFockSpace n) E)}
    {G₂ : Submodule ℂ (HilbertTensor ℂ (FullFockSpace n) Estar)}
    [CompleteSpace G₁] [CompleteSpace G₂]
    (hG₁ : IsJointCoinvariant (tensorModel bg ((isRegular_iff bg).mp hreg).1 E) G₁)
    (hG₂ : IsJointCoinvariant (tensorModel bf hf.hasPositiveBoundedWeights Estar) G₂)
    (X : G₁ →L[ℂ] G₂) (hXnorm : ‖X‖ ≤ 1)
    (hX : ∀ i : Fin n,
      X ∘L coinvCompression (tensorModel bg ((isRegular_iff bg).mp hreg).1 E) G₁ i =
        coinvCompression (tensorModel bf hf.hasPositiveBoundedWeights Estar) G₂ i ∘L X) :
    ∃ (Γ : HilbertTensor ℂ (FullFockSpace n) E →L[ℂ] HilbertTensor ℂ (FullFockSpace n) Estar),
      ‖Γ‖ ≤ 1 ∧
      (∀ i : Fin n,
        Γ ∘L tensorModel bg ((isRegular_iff bg).mp hreg).1 E i =
          tensorModel bf hf.hasPositiveBoundedWeights Estar i ∘L Γ) ∧
      (∀ y : G₂, Γ.adjoint (y : HilbertTensor ℂ (FullFockSpace n) Estar) =
        (X.adjoint y : HilbertTensor ℂ (FullFockSpace n) E)) ∧
      ‖Γ‖ = ‖X‖ ∧
      ∃ (F : Type u) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℂ F) (_ : CompleteSpace F)
        (Φ : HilbertTensor ℂ (FullFockSpace n) E →L[ℂ] HilbertTensor ℂ (FullFockSpace n) F)
        (Fop : HilbertTensor ℂ (FullFockSpace n) F →L[ℂ] HilbertTensor ℂ (FullFockSpace n) Estar),
        ‖Φ‖ ≤ 1 ∧
        (∀ i : Fin n,
          Φ ∘L tensorModel bg ((isRegular_iff bg).mp hreg).1 E i =
            tensorModel bg ((isRegular_iff bg).mp hreg).1 F i ∘L Φ) ∧
        Fop ∘L Fop† = 1 ∧
        (∀ i : Fin n,
          Fop ∘L tensorModel bg ((isRegular_iff bg).mp hreg).1 F i =
            tensorModel bf hf.hasPositiveBoundedWeights Estar i ∘L Fop) ∧
        Γ = Fop ∘L Φ := by
  have hbf := hf.hasPositiveBoundedWeights
  have hbg := ((isRegular_iff bg).mp hreg).1
  exact theorem_commutant_lifting_isometry hf hreg hsub G₁.subtypeₗᵢ G₂.subtypeₗᵢ
    (fun i ↦ by ext x; exact coinvCompression_adjoint_eq_restrict (tensorModel bg hbg E) hG₁ i x)
    (fun i ↦ by
      ext x; exact coinvCompression_adjoint_eq_restrict (tensorModel bf hbf Estar) hG₂ i x)
    X hXnorm hX

/-- **Corollary 5.3** (`main.tex:1932-1957`): under the hypotheses of Theorem 5.2, a bounded
operator $A : F^2(H_n) \widehat{\otimes} \mathcal{E} \to F^2(H_n) \widehat{\otimes} \mathcal{E}_*$
is a contractive multi-analytic operator intertwining $\mathbf{W}^{(g)} \otimes I_{\mathcal{E}}$
with $\mathbf{W}^{(f)} \otimes I_{\mathcal{E}_*}$ if and only if $A = F \Phi$ for a Hilbert space
$\mathcal{F}$, a co-isometric multi-analytic operator $F$ intertwining $\mathbf{W}^{(g)} \otimes
I_{\mathcal{F}}$ with $\mathbf{W}^{(f)} \otimes I_{\mathcal{E}_*}$, and a contractive
multi-analytic operator $\Phi$ commuting with $\mathbf{W}^{(g)} \otimes I$. -/
theorem corollary_multiAnalytic_factorization {bf bg : FreeMonoid (Fin n) → ℝ}
    (hf : IsAdmissible bf) (hreg : IsRegular bg) (hsub : PureDomainSubset.{0} bf bg)
    {E Estar : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup Estar] [InnerProductSpace ℂ Estar]
    (A : HilbertTensor ℂ (FullFockSpace n) E →L[ℂ] HilbertTensor ℂ (FullFockSpace n) Estar) :
    (‖A‖ ≤ 1 ∧
      ∀ i : Fin n,
        A ∘L tensorModel bg ((isRegular_iff bg).mp hreg).1 E i =
          tensorModel bf hf.hasPositiveBoundedWeights Estar i ∘L A) ↔
    ∃ (F : Type u) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℂ F) (_ : CompleteSpace F)
      (Φ : HilbertTensor ℂ (FullFockSpace n) E →L[ℂ] HilbertTensor ℂ (FullFockSpace n) F)
      (Fop : HilbertTensor ℂ (FullFockSpace n) F →L[ℂ] HilbertTensor ℂ (FullFockSpace n) Estar),
      ‖Φ‖ ≤ 1 ∧
      (∀ i : Fin n,
        Φ ∘L tensorModel bg ((isRegular_iff bg).mp hreg).1 E i =
          tensorModel bg ((isRegular_iff bg).mp hreg).1 F i ∘L Φ) ∧
      Fop ∘L Fop† = 1 ∧
      (∀ i : Fin n,
        Fop ∘L tensorModel bg ((isRegular_iff bg).mp hreg).1 F i =
          tensorModel bf hf.hasPositiveBoundedWeights Estar i ∘L Fop) ∧
      A = Fop ∘L Φ := by
  have hbf := hf.hasPositiveBoundedWeights
  have hbg := ((isRegular_iff bg).mp hreg).1
  constructor
  · rintro ⟨hAnorm, hAinter⟩
    obtain ⟨Γ, -, -, hΓadj, -, F, _, _, _, Φ, Fop, hΦnorm, hΦinter, hFop_coiso, hFop_inter, hΓeq⟩ :=
      theorem_commutant_lifting_isometry hf hreg hsub
        (LinearIsometry.id : HilbertTensor ℂ (FullFockSpace n) E →ₗᵢ[ℂ] _)
        (LinearIsometry.id : HilbertTensor ℂ (FullFockSpace n) Estar →ₗᵢ[ℂ] _)
        (fun i ↦ by ext x; rfl) (fun i ↦ by ext x; rfl) A hAnorm hAinter
    have hAeq : A = Γ := by
      rw [← adjoint_adjoint A, ← adjoint_adjoint Γ]; congr 1; ext x; exact (hΓadj x).symm
    exact ⟨F, inferInstance, inferInstance, inferInstance, Φ, Fop,
      hΦnorm, hΦinter, hFop_coiso, hFop_inter, hAeq.trans hΓeq⟩
  · rintro ⟨F, _, _, _, Φ, Fop, hΦnorm, hΦinter, hFop_coiso, hFop_inter, rfl⟩
    refine ⟨(opNorm_comp_le Fop Φ).trans <|
      (mul_le_of_le_one_left (opNorm_nonneg Φ)
        (norm_le_one_of_comp_adjoint_eq_one hFop_coiso)).trans hΦnorm, fun i ↦ ?_⟩
    calc (Fop ∘L Φ) ∘L tensorModel bg hbg E i
        = Fop ∘L (Φ ∘L tensorModel bg hbg E i) := by simp only [comp_assoc]
      _ = (Fop ∘L tensorModel bg hbg F i) ∘L Φ := by rw [hΦinter i]; simp only [comp_assoc]
      _ = tensorModel bf hbf Estar i ∘L (Fop ∘L Φ) := by rw [hFop_inter i]; simp only [comp_assoc]

end Theorem52

/-! ### Theorem 5.4: Multi-Analytic Douglas Factorization -/

section Theorem54

variable {n : ℕ}

/-- **Theorem 5.4** (`\label{corona1}`, `main.tex:1961-2004`): let $f_1, f_2, g$ be admissible
with $\mathcal{D}_{g^{-1}}$ regular and $\mathcal{D}_{f_2^{-1}}^{\mathrm{pure}} \subset
\mathcal{D}_{g^{-1}}^{\mathrm{pure}}$ (the additional inclusion
$\mathcal{D}_{f_1^{-1}}^{\mathrm{pure}} \subset \mathcal{D}_{g^{-1}}^{\mathrm{pure}}$ stated in
`main.tex:1964` is not required by the proof). For multi-analytic operators
$A : F^2(H_n) \widehat{\otimes} \mathcal{F} \to F^2(H_n) \widehat{\otimes} \mathcal{F}_1$
(from $\mathbf{W}^{(g)}$ to $\mathbf{W}^{(f_1)}$) and
$B : F^2(H_n) \widehat{\otimes} \mathcal{F}_2 \to F^2(H_n) \widehat{\otimes} \mathcal{F}_1$
(from $\mathbf{W}^{(f_2)}$ to $\mathbf{W}^{(f_1)}$), there exists a contractive multi-analytic
operator $C : F^2(H_n) \widehat{\otimes} \mathcal{F} \to F^2(H_n) \widehat{\otimes} \mathcal{F}_2$
intertwining $\mathbf{W}^{(g)}$ with $\mathbf{W}^{(f_2)}$ such that $A = B C$ if and only if
$A A^* \le B B^*$. -/
theorem theorem_multiAnalytic_douglas {bf₁ bf₂ bg : FreeMonoid (Fin n) → ℝ}
    (hf₁ : IsAdmissible bf₁) (hf₂ : IsAdmissible bf₂) (hreg : IsRegular bg)
    (hsub₂ : PureDomainSubset.{0} bf₂ bg)
    {F F₁ F₂ : Type u}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup F₁] [InnerProductSpace ℂ F₁]
    [NormedAddCommGroup F₂] [InnerProductSpace ℂ F₂]
    (A : HilbertTensor ℂ (FullFockSpace n) F →L[ℂ] HilbertTensor ℂ (FullFockSpace n) F₁)
    (B : HilbertTensor ℂ (FullFockSpace n) F₂ →L[ℂ] HilbertTensor ℂ (FullFockSpace n) F₁)
    (hA : ∀ i : Fin n,
      A ∘L tensorModel bg ((isRegular_iff bg).mp hreg).1 F i =
        tensorModel bf₁ hf₁.hasPositiveBoundedWeights F₁ i ∘L A)
    (hB : ∀ i : Fin n,
      B ∘L tensorModel bf₂ hf₂.hasPositiveBoundedWeights F₂ i =
        tensorModel bf₁ hf₁.hasPositiveBoundedWeights F₁ i ∘L B) :
    (∃ C : HilbertTensor ℂ (FullFockSpace n) F →L[ℂ] HilbertTensor ℂ (FullFockSpace n) F₂,
      ‖C‖ ≤ 1 ∧
      (∀ i : Fin n,
        C ∘L tensorModel bg ((isRegular_iff bg).mp hreg).1 F i =
          tensorModel bf₂ hf₂.hasPositiveBoundedWeights F₂ i ∘L C) ∧
      A = B ∘L C) ↔
    A ∘L A† ≤ B ∘L B† := by
  have hbf₁ := hf₁.hasPositiveBoundedWeights
  have hbf₂ := hf₂.hasPositiveBoundedWeights
  have hbg := ((isRegular_iff bg).mp hreg).1
  rw [comp_adjoint_le_iff_norm_adjoint_le]
  constructor
  · rintro ⟨C, hCnorm, -, rfl⟩ x
    rw [adjoint_comp, comp_apply]
    have hCadj : ‖C.adjoint‖ ≤ 1 := by rwa [ContinuousLinearMap.adjoint.norm_map]
    exact (C.adjoint.le_opNorm (B.adjoint x)).trans (mul_le_of_le_one_left (norm_nonneg _) hCadj)
  · intro hnorm
    let M : Submodule ℂ (HilbertTensor ℂ (FullFockSpace n) F₂) :=
      (LinearMap.range B.adjoint.toLinearMap).topologicalClosure
    have : CompleteSpace M := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
    have hBadj : ∀ i : Fin n,
        (tensorModel bf₂ hbf₂ F₂ i)† ∘L B† = B† ∘L (tensorModel bf₁ hbf₁ F₁ i)† := fun i ↦ by
      simpa only [adjoint_comp] using congrArg adjoint (hB i)
    have hAadj : ∀ i : Fin n,
        (tensorModel bg hbg F i)† ∘L A† = A† ∘L (tensorModel bf₁ hbf₁ F₁ i)† := fun i ↦ by
      simpa only [adjoint_comp] using congrArg adjoint (hA i)
    have hM : IsJointCoinvariant (tensorModel bf₂ hbf₂ F₂) M := by
      refine (isJointCoinvariant_iff _ _).mpr ⟨Submodule.isClosed_topologicalClosure _, fun i ↦ ?_⟩
      have hle : M ≤ M.comap (tensorModel bf₂ hbf₂ F₂ i).adjoint.toLinearMap :=
        Submodule.topologicalClosure_minimal _
          (by
            rintro _ ⟨x, rfl⟩
            change (tensorModel bf₂ hbf₂ F₂ i).adjoint (B.adjoint x) ∈ M
            rw [← comp_apply, hBadj i, comp_apply]
            exact Submodule.le_topologicalClosure _ ⟨(tensorModel bf₁ hbf₁ F₁ i).adjoint x, rfl⟩)
          ((Submodule.isClosed_topologicalClosure _).preimage
            (tensorModel bf₂ hbf₂ F₂ i).adjoint.continuous)
      exact fun x hx ↦ hle hx
    let Yext : HilbertTensor ℂ (FullFockSpace n) F₂ →L[ℂ] HilbertTensor ℂ (FullFockSpace n) F :=
      A.adjoint.factorThru B.adjoint
    have hYext_norm : ‖Yext‖ ≤ 1 := norm_factorThru_le zero_le_one fun x ↦ by
      rw [one_mul]; exact hnorm x
    have hYext_apply : ∀ x, Yext (B.adjoint x) = A.adjoint x :=
      factorThru_apply_apply ⟨1, fun x ↦ by rw [one_mul]; exact hnorm x⟩
    let Y₀ : M →L[ℂ] HilbertTensor ℂ (FullFockSpace n) F := Yext ∘L M.subtypeL
    let X : HilbertTensor ℂ (FullFockSpace n) F →L[ℂ] M := Y₀†
    have hY₀_norm : ‖Y₀‖ ≤ 1 := opNorm_le_bound _ zero_le_one fun y ↦ by
      rw [one_mul]
      exact (Yext.le_opNorm y.1).trans (mul_le_of_le_one_left (norm_nonneg y.1) hYext_norm)
    have hXnorm : ‖X‖ ≤ 1 := by rwa [ContinuousLinearMap.adjoint.norm_map]
    have hYext_inter_M : ∀ (i : Fin n) (y : HilbertTensor ℂ (FullFockSpace n) F₂), y ∈ M →
        Yext ((tensorModel bf₂ hbf₂ F₂ i).adjoint y) =
          (tensorModel bg hbg F i).adjoint (Yext y) := fun i ↦ by
      let S_eq : Set (HilbertTensor ℂ (FullFockSpace n) F₂) :=
        {y | Yext ((tensorModel bf₂ hbf₂ F₂ i).adjoint y) =
          (tensorModel bg hbg F i).adjoint (Yext y)}
      have hcl : IsClosed S_eq := isClosed_eq
        (Yext.continuous.comp (tensorModel bf₂ hbf₂ F₂ i).adjoint.continuous)
        ((tensorModel bg hbg F i).adjoint.continuous.comp Yext.continuous)
      have hsub : (LinearMap.range B.adjoint.toLinearMap : Set _) ⊆ S_eq := by
        rintro _ ⟨x, rfl⟩
        have hBix := DFunLike.congr_fun (hBadj i) x
        have hAix := DFunLike.congr_fun (hAadj i) x
        simp only [comp_apply] at hBix hAix
        change Yext ((tensorModel bf₂ hbf₂ F₂ i).adjoint (B.adjoint x)) =
          (tensorModel bg hbg F i).adjoint (Yext (B.adjoint x))
        rw [hBix, hYext_apply, hYext_apply, hAix]
      exact fun y hy ↦ hcl.closure_subset_iff.mpr hsub hy
    have hY₀_inter : ∀ i : Fin n,
        Y₀ ∘L (coinvCompression (tensorModel bf₂ hbf₂ F₂) M i)† =
          (tensorModel bg hbg F i)† ∘L Y₀ := fun i ↦ by
      ext y; simp only [Y₀, comp_apply, Submodule.subtypeL_apply]
      rw [coinvCompression_adjoint_eq_restrict (tensorModel bf₂ hbf₂ F₂) hM i y,
        hYext_inter_M i y.1 y.2]
    have hXinter : ∀ i : Fin n,
        X ∘L tensorModel bg hbg F i =
          coinvCompression (tensorModel bf₂ hbf₂ F₂) M i ∘L X := fun i ↦ by
      simpa only [X, adjoint_comp, adjoint_adjoint] using (congrArg adjoint (hY₀_inter i)).symm
    obtain ⟨C, hCnorm, hCinter, hCadj, -⟩ :=
      theorem_commutant_lifting_isometry hf₂ hreg hsub₂
        (LinearIsometry.id : HilbertTensor ℂ (FullFockSpace n) F →ₗᵢ[ℂ] _) M.subtypeₗᵢ
        (fun i ↦ by ext x; rfl)
        (fun i ↦ by
          ext y; exact coinvCompression_adjoint_eq_restrict (tensorModel bf₂ hbf₂ F₂) hM i y)
        X hXnorm hXinter
    refine ⟨C, hCnorm, hCinter, ?_⟩
    rw [← adjoint_adjoint A, ← adjoint_adjoint (B ∘L C)]; congr 1; ext x
    rw [adjoint_comp, comp_apply]
    let y : M := ⟨B.adjoint x, Submodule.le_topologicalClosure _ ⟨x, rfl⟩⟩
    have h1 : C.adjoint y.1 = X.adjoint y := hCadj y
    have hXadj : X.adjoint y = Yext y.1 := by
      simp only [X, adjoint_adjoint, Y₀, comp_apply, Submodule.subtypeL_apply]
    exact ((h1.trans hXadj).trans (hYext_apply x)).symm

end Theorem54

/-! ### Repaired Corollary 5.5 and Theorem 5.6 (Toeplitz-Corona Theorem) -/

section CoronaRepaired

variable {n : ℕ}

private theorem exists_multiAnalytic_right_inverse_of_lower_bound {bg bf₁ : FreeMonoid (Fin n) → ℝ}
    (hg : IsAdmissible bg) (hreg₁ : IsRegular bf₁) (hsub : PureDomainSubset.{0} bg bf₁)
    {F F₁ : Type u}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup F₁] [InnerProductSpace ℂ F₁] [CompleteSpace F₁]
    (Eop : HilbertTensor ℂ (FullFockSpace n) F →L[ℂ] HilbertTensor ℂ (FullFockSpace n) F₁)
    (hE : ∀ i : Fin n,
      Eop ∘L tensorModel bg hg.hasPositiveBoundedWeights F i =
        tensorModel bf₁ ((isRegular_iff bf₁).mp hreg₁).1 F₁ i ∘L Eop)
    {c : ℝ} (hc_pos : 0 < c)
    (hlow : ∀ x : HilbertTensor ℂ (FullFockSpace n) F₁, c * ‖x‖ ≤ ‖Eop.adjoint x‖) :
    ∃ Fop : HilbertTensor ℂ (FullFockSpace n) F₁ →L[ℂ] HilbertTensor ℂ (FullFockSpace n) F,
      (∀ i : Fin n,
        Fop ∘L tensorModel bf₁ ((isRegular_iff bf₁).mp hreg₁).1 F₁ i =
          tensorModel bg hg.hasPositiveBoundedWeights F i ∘L Fop) ∧
      Eop ∘L Fop = 1 := by
  have hbf₁ := ((isRegular_iff bf₁).mp hreg₁).1
  let A : HilbertTensor ℂ (FullFockSpace n) F₁ →L[ℂ] HilbertTensor ℂ (FullFockSpace n) F₁ :=
    (c : ℂ) • 1
  have hA_inter : ∀ i : Fin n,
      A ∘L tensorModel bf₁ hbf₁ F₁ i = tensorModel bf₁ hbf₁ F₁ i ∘L A := fun i ↦ by
    simp only [A, smul_comp, comp_smul, one_def, id_comp, comp_id]
  have hle : A ∘L A† ≤ Eop ∘L Eop† :=
    (comp_adjoint_le_iff_norm_adjoint_le A Eop).mpr fun x ↦ by
      have hAadj : A.adjoint x = (c : ℂ) • x := by
        change (((c : ℂ) • (1 : HilbertTensor ℂ (FullFockSpace n) F₁ →L[ℂ] _)).adjoint) x = _
        rw [map_smulₛₗ, Complex.conj_ofReal, one_def, adjoint_id, smul_apply, id_apply]
      rw [hAadj, norm_smul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
      exact hlow x
  obtain ⟨D, -, hDinter, hAD⟩ :=
    (theorem_multiAnalytic_douglas hreg₁.isAdmissible hg hreg₁ hsub A Eop hA_inter hE).mpr hle
  refine ⟨((c⁻¹ : ℝ) : ℂ) • D, fun i ↦ by simp only [smul_comp, comp_smul, hDinter i], ?_⟩
  rw [comp_smul, ← hAD]; simp only [A, smul_smul, ← Complex.ofReal_mul,
    inv_mul_cancel₀ hc_pos.ne', Complex.ofReal_one, one_smul]

/-- **Sharp Repaired Corollary 5.5** (`\label{multi2}`, `main.tex:2006-2022`): let $g$ and $f_1$
be admissible with $\mathcal{D}_{f_1^{-1}}$ regular and $\mathcal{D}_{g^{-1}}^{\mathrm{pure}}
\subset \mathcal{D}_{f_1^{-1}}^{\mathrm{pure}}$ (repaired domain direction; see
`counterexample_corollary_right_inverse_as_printed` for why the printed direction fails).
A multi-analytic operator $E : F^2(H_n) \widehat{\otimes} \mathcal{F} \to F^2(H_n)
\widehat{\otimes} \mathcal{F}_1$ intertwining $\mathbf{W}^{(g)} \otimes I_{\mathcal{F}}$ with
$\mathbf{W}^{(f_1)} \otimes I_{\mathcal{F}_1}$ admits a bounded right inverse if and only if it
admits a bounded multi-analytic right inverse $F$ intertwining $\mathbf{W}^{(f_1)} \otimes
I_{\mathcal{F}_1}$ with $\mathbf{W}^{(g)} \otimes I_{\mathcal{F}}$. -/
theorem corollary_right_inverse_repaired {bg bf₁ : FreeMonoid (Fin n) → ℝ}
    (hg : IsAdmissible bg) (hreg₁ : IsRegular bf₁) (hsub : PureDomainSubset.{0} bg bf₁)
    {F F₁ : Type u}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup F₁] [InnerProductSpace ℂ F₁] [CompleteSpace F₁]
    (Eop : HilbertTensor ℂ (FullFockSpace n) F →L[ℂ] HilbertTensor ℂ (FullFockSpace n) F₁)
    (hE : ∀ i : Fin n,
      Eop ∘L tensorModel bg hg.hasPositiveBoundedWeights F i =
        tensorModel bf₁ ((isRegular_iff bf₁).mp hreg₁).1 F₁ i ∘L Eop) :
    (∃ R : HilbertTensor ℂ (FullFockSpace n) F₁ →L[ℂ] HilbertTensor ℂ (FullFockSpace n) F,
      Eop ∘L R = 1) ↔
    (∃ Fop : HilbertTensor ℂ (FullFockSpace n) F₁ →L[ℂ] HilbertTensor ℂ (FullFockSpace n) F,
      (∀ i : Fin n,
        Fop ∘L tensorModel bf₁ ((isRegular_iff bf₁).mp hreg₁).1 F₁ i =
          tensorModel bg hg.hasPositiveBoundedWeights F i ∘L Fop) ∧
      Eop ∘L Fop = 1) := by
  constructor
  · rintro ⟨R, hER⟩
    have hRE : R† ∘L Eop† = 1 := by
      simpa only [adjoint_comp, one_def, adjoint_id] using congrArg adjoint hER
    let c : ℝ := (‖R‖ + 1)⁻¹
    have hc_pos : 0 < c := inv_pos.mpr (by linarith [opNorm_nonneg R])
    refine exists_multiAnalytic_right_inverse_of_lower_bound hg hreg₁ hsub Eop hE hc_pos fun x ↦ ?_
    have hx : ‖x‖ ≤ (‖R‖ + 1) * ‖Eop.adjoint x‖ := by
      have h1 : ‖x‖ = ‖R.adjoint (Eop.adjoint x)‖ := by rw [← comp_apply, hRE, one_apply_eq_self]
      have h2 : ‖R.adjoint (Eop.adjoint x)‖ ≤ ‖R‖ * ‖Eop.adjoint x‖ := by
        simpa only [ContinuousLinearMap.adjoint.norm_map] using R.adjoint.le_opNorm (Eop.adjoint x)
      nlinarith [norm_nonneg (Eop.adjoint x)]
    calc c * ‖x‖ ≤ c * ((‖R‖ + 1) * ‖Eop.adjoint x‖) := mul_le_mul_of_nonneg_left hx hc_pos.le
      _ = ‖Eop.adjoint x‖ := by
          rw [← mul_assoc, inv_mul_cancel₀ (by linarith [opNorm_nonneg R]), one_mul]
  · rintro ⟨Fop, -, hEF⟩; exact ⟨Fop, hEF⟩

private theorem directSum_row_props {bg bf₁ : FreeMonoid (Fin n) → ℝ}
    (hbg : HasPositiveBoundedWeights bg) (hbf₁ : HasPositiveBoundedWeights bf₁)
    {F F₁ Fsum : Type u}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup F₁] [InnerProductSpace ℂ F₁]
    [NormedAddCommGroup Fsum] [InnerProductSpace ℂ Fsum]
    (m : ℕ) (proj : Fin m → (Fsum →L[ℂ] F)) (incl : Fin m → (F →L[ℂ] Fsum))
    (hinner : ∀ k x v, ⟪proj k x, v⟫_ℂ = ⟪x, incl k v⟫_ℂ)
    (hcomp : ∀ j k, proj j ∘L incl k = if j = k then 1 else 0)
    (Φ : Fin m →
      (HilbertTensor ℂ (FullFockSpace n) F →L[ℂ] HilbertTensor ℂ (FullFockSpace n) F₁))
    (hΦ : ∀ (k : Fin m) (i : Fin n),
      Φ k ∘L tensorModel bg hbg F i = tensorModel bf₁ hbf₁ F₁ i ∘L Φ k) :
    let P : Fin m →
        (HilbertTensor ℂ (FullFockSpace n) Fsum →L[ℂ] HilbertTensor ℂ (FullFockSpace n) F) :=
      fun k ↦ mapL (.id ℂ (FullFockSpace n)) (proj k)
    let Eop : HilbertTensor ℂ (FullFockSpace n) Fsum →L[ℂ] HilbertTensor ℂ (FullFockSpace n) F₁ :=
      ∑ k : Fin m, Φ k ∘L P k
    (∀ j k : Fin m, P j ∘L (P k)† = if j = k then 1 else 0) ∧
    (∀ (k : Fin m) (i : Fin n),
      P k ∘L tensorModel bg hbg Fsum i = tensorModel bg hbg F i ∘L P k) ∧
    (∀ i : Fin n, Eop ∘L tensorModel bg hbg Fsum i = tensorModel bf₁ hbf₁ F₁ i ∘L Eop) ∧
    (∀ x : HilbertTensor ℂ (FullFockSpace n) F₁,
      ‖Eop.adjoint x‖ ^ 2 = ∑ k : Fin m, ‖(Φ k).adjoint x‖ ^ 2) := by
  intro P Eop
  let Q : Fin m →
      (HilbertTensor ℂ (FullFockSpace n) F →L[ℂ] HilbertTensor ℂ (FullFockSpace n) Fsum) :=
    fun k ↦ mapL (.id ℂ (FullFockSpace n)) (incl k)
  have hP_adj : ∀ k : Fin m, (P k).adjoint = Q k := fun k ↦ by
    refine hom_ext fun x v ↦ ext_inner_tmul_left (E := FullFockSpace n) (F := Fsum) fun y w ↦ ?_
    rw [adjoint_inner_right, mapL_tmul, id_apply, mapL_tmul, id_apply,
      inner_tmul, inner_tmul, hinner k w v]
  have hP_comp_adj : ∀ j k : Fin m, P j ∘L (P k)† = if j = k then 1 else 0 := fun j k ↦ by
    rw [hP_adj k]
    simp only [P, Q, ← mapL_comp, id_comp, hcomp j k]
    split_ifs
    · rw [one_def, mapL_id_id, ← one_def]
    · exact mapL_zero_right _
  have hP_inter : ∀ (k : Fin m) (i : Fin n),
      P k ∘L tensorModel bg hbg Fsum i = tensorModel bg hbg F i ∘L P k := fun k i ↦ by
    simp only [P, tensorModel_eq, ← mapL_comp, id_comp, comp_id]
  have hE_inter : ∀ i : Fin n,
      Eop ∘L tensorModel bg hbg Fsum i = tensorModel bf₁ hbf₁ F₁ i ∘L Eop := fun i ↦ by
    ext x; simp only [Eop, comp_apply, sum_apply, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have h1 := DFunLike.congr_fun (hP_inter k i) x
    have h2 := DFunLike.congr_fun (hΦ k i) (P k x)
    simp only [comp_apply] at h1 h2; rw [h1, h2]
  have hinner_P : ∀ (j k : Fin m) (u v : HilbertTensor ℂ (FullFockSpace n) F),
      ⟪(P j).adjoint u, (P k).adjoint v⟫_ℂ = if j = k then ⟪u, v⟫_ℂ else 0 := fun j k u v ↦ by
    rw [adjoint_inner_left, ← comp_apply, hP_comp_adj j k]
    split_ifs <;> simp
  refine ⟨hP_comp_adj, hP_inter, hE_inter, fun x ↦ ?_⟩
  have hEadj : Eop† = ∑ k : Fin m, (P k)† ∘L (Φ k)† := by
    simp only [Eop, map_sum, adjoint_comp]
  rw [hEadj, ← re_inner_self_sq, sum_apply, sum_inner, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inner_sum, Complex.re_sum, Finset.sum_eq_single j]
  · simp only [comp_apply]; rw [hinner_P j j, ite_eq_left rfl, re_inner_self_sq]
  · intro k _ hkj
    simp only [comp_apply]; rw [hinner_P j k, ite_eq_right (Ne.symm hkj), Complex.zero_re]
  · intro hj; exact absurd (Finset.mem_univ j) hj

private theorem toeplitz_corona_of_directSum {bg bf₁ : FreeMonoid (Fin n) → ℝ}
    (hg : IsAdmissible bg) (hreg₁ : IsRegular bf₁) (hsub : PureDomainSubset.{0} bg bf₁)
    {F F₁ Fsum : Type u}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup F₁] [InnerProductSpace ℂ F₁] [CompleteSpace F₁]
    [NormedAddCommGroup Fsum] [InnerProductSpace ℂ Fsum]
    (m : ℕ)
    (proj : Fin m → (Fsum →L[ℂ] F)) (incl : Fin m → (F →L[ℂ] Fsum))
    (hinner : ∀ k x v, ⟪proj k x, v⟫_ℂ = ⟪x, incl k v⟫_ℂ)
    (hcomp : ∀ j k, proj j ∘L incl k = if j = k then 1 else 0)
    (Φ : Fin m →
      (HilbertTensor ℂ (FullFockSpace n) F →L[ℂ] HilbertTensor ℂ (FullFockSpace n) F₁))
    (hΦ : ∀ (k : Fin m) (i : Fin n),
      Φ k ∘L tensorModel bg hg.hasPositiveBoundedWeights F i =
        tensorModel bf₁ ((isRegular_iff bf₁).mp hreg₁).1 F₁ i ∘L Φ k) :
    (∃ Ψ : Fin m →
        (HilbertTensor ℂ (FullFockSpace n) F₁ →L[ℂ] HilbertTensor ℂ (FullFockSpace n) F),
      (∀ (k : Fin m) (i : Fin n),
        Ψ k ∘L tensorModel bf₁ ((isRegular_iff bf₁).mp hreg₁).1 F₁ i =
          tensorModel bg hg.hasPositiveBoundedWeights F i ∘L Ψ k) ∧
      ∑ k : Fin m, Φ k ∘L Ψ k = 1) ↔
    (∃ δ : ℝ, 0 < δ ∧
      ∀ x : HilbertTensor ℂ (FullFockSpace n) F₁,
        δ * ‖x‖ ^ 2 ≤ ∑ k : Fin m, ‖(Φ k).adjoint x‖ ^ 2) := by
  have hbf₁ := ((isRegular_iff bf₁).mp hreg₁).1
  have hbg := hg.hasPositiveBoundedWeights
  let P : Fin m →
      (HilbertTensor ℂ (FullFockSpace n) Fsum →L[ℂ] HilbertTensor ℂ (FullFockSpace n) F) :=
    fun k ↦ mapL (.id ℂ (FullFockSpace n)) (proj k)
  let Eop : HilbertTensor ℂ (FullFockSpace n) Fsum →L[ℂ] HilbertTensor ℂ (FullFockSpace n) F₁ :=
    ∑ k : Fin m, Φ k ∘L P k
  obtain ⟨hP_comp_adj, hP_inter, hE_inter, hEadj_norm⟩ :=
    directSum_row_props hbg hbf₁ m proj incl hinner hcomp Φ hΦ
  constructor
  · rintro ⟨Ψ, -, hsum⟩
    let R : HilbertTensor ℂ (FullFockSpace n) F₁ →L[ℂ] HilbertTensor ℂ (FullFockSpace n) Fsum :=
      ∑ k : Fin m, (P k)† ∘L Ψ k
    have hER : Eop ∘L R = 1 := by
      rw [← hsum]; ext x
      simp only [Eop, R, comp_apply, sum_apply, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_eq_single k]
      · have hpk := DFunLike.congr_fun (hP_comp_adj k k) (Ψ k x)
        rw [ite_eq_left rfl, comp_apply, one_apply_eq_self] at hpk; rw [hpk]
      · intro j _ hjk
        have hpk := DFunLike.congr_fun (hP_comp_adj j k) (Ψ k x)
        rw [ite_eq_right hjk, comp_apply, zero_apply] at hpk; rw [hpk, map_zero]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    have hRE : R† ∘L Eop† = 1 := by
      simpa only [adjoint_comp, one_def, adjoint_id] using congrArg adjoint hER
    let c : ℝ := (‖R‖ + 1)⁻¹
    have hc_pos : 0 < c := inv_pos.mpr (by linarith [opNorm_nonneg R])
    refine ⟨c ^ 2, sq_pos_of_pos hc_pos, fun x ↦ ?_⟩
    rw [← hEadj_norm x]
    have hx : c * ‖x‖ ≤ ‖Eop.adjoint x‖ := by
      have h1 : ‖x‖ = ‖R.adjoint (Eop.adjoint x)‖ := by rw [← comp_apply, hRE, one_apply_eq_self]
      have h2 : ‖R.adjoint (Eop.adjoint x)‖ ≤ ‖R‖ * ‖Eop.adjoint x‖ := by
        simpa only [ContinuousLinearMap.adjoint.norm_map] using R.adjoint.le_opNorm (Eop.adjoint x)
      have h3 : ‖x‖ ≤ (‖R‖ + 1) * ‖Eop.adjoint x‖ := by nlinarith [norm_nonneg (Eop.adjoint x)]
      calc c * ‖x‖ ≤ c * ((‖R‖ + 1) * ‖Eop.adjoint x‖) := mul_le_mul_of_nonneg_left h3 hc_pos.le
        _ = ‖Eop.adjoint x‖ := by
            rw [← mul_assoc, inv_mul_cancel₀ (by linarith [opNorm_nonneg R]), one_mul]
    rw [← mul_pow]
    exact (sq_le_sq₀ (mul_nonneg hc_pos.le (norm_nonneg x)) (norm_nonneg _)).mpr hx
  · rintro ⟨δ, hδ, hlow⟩
    obtain ⟨Fop, hFop_inter, hEF⟩ := exists_multiAnalytic_right_inverse_of_lower_bound
      hg hreg₁ hsub Eop hE_inter (Real.sqrt_pos.mpr hδ) fun x ↦ by
        have hsq : (Real.sqrt δ * ‖x‖) ^ 2 ≤ ‖Eop.adjoint x‖ ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hδ.le, hEadj_norm x]; exact hlow x
        nlinarith [mul_nonneg (Real.sqrt_nonneg δ) (norm_nonneg x), norm_nonneg (Eop.adjoint x)]
    refine ⟨fun k ↦ P k ∘L Fop, fun k i ↦ ?_, ?_⟩
    · calc (P k ∘L Fop) ∘L tensorModel bf₁ hbf₁ F₁ i
          = P k ∘L (Fop ∘L tensorModel bf₁ hbf₁ F₁ i) := by simp only [comp_assoc]
        _ = (P k ∘L tensorModel bg hbg Fsum i) ∘L Fop := by
              rw [hFop_inter i]; simp only [comp_assoc]
        _ = tensorModel bg hbg F i ∘L (P k ∘L Fop) := by
              rw [hP_inter k i]; simp only [comp_assoc]; rfl
    · ext x
      have hx := DFunLike.congr_fun hEF x
      simpa only [Eop, comp_apply, sum_apply] using hx

/-- **Sharp Repaired Theorem 5.6 (Toeplitz-Corona Theorem)** (`\label{corona2}`,
`main.tex:2024-2053`): let $g$ and $f_1$ be admissible with $\mathcal{D}_{f_1^{-1}}$ regular and
$\mathcal{D}_{g^{-1}}^{\mathrm{pure}} \subset \mathcal{D}_{f_1^{-1}}^{\mathrm{pure}}$ (repaired
domain direction; see `counterexample_theorem_toeplitz_corona_as_printed` for why the printed
direction fails). For multi-analytic operators $\Phi_1, \dots, \Phi_m : F^2(H_n) \widehat{\otimes}
\mathcal{F} \to F^2(H_n) \widehat{\otimes} \mathcal{F}_1$ intertwining $\mathbf{W}^{(g)} \otimes
I_{\mathcal{F}}$ with $\mathbf{W}^{(f_1)} \otimes I_{\mathcal{F}_1}$, there exist multi-analytic
operators $\Psi_1, \dots, \Psi_m$ intertwining $\mathbf{W}^{(f_1)} \otimes I_{\mathcal{F}_1}$
with $\mathbf{W}^{(g)} \otimes I_{\mathcal{F}}$ such that $\sum_k \Phi_k \Psi_k = I$ if and only
if there exists $\delta > 0$ such that $\sum_k \|\Phi_k^* x\|^2 \ge \delta \|x\|^2$ for all
$x \in F^2(H_n) \widehat{\otimes} \mathcal{F}_1$. -/
theorem theorem_toeplitz_corona_repaired {bg bf₁ : FreeMonoid (Fin n) → ℝ}
    (hg : IsAdmissible bg) (hreg₁ : IsRegular bf₁) (hsub : PureDomainSubset.{0} bg bf₁)
    {F F₁ : Type u}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup F₁] [InnerProductSpace ℂ F₁] [CompleteSpace F₁]
    (m : ℕ)
    (Φ : Fin m →
      (HilbertTensor ℂ (FullFockSpace n) F →L[ℂ] HilbertTensor ℂ (FullFockSpace n) F₁))
    (hΦ : ∀ (k : Fin m) (i : Fin n),
      Φ k ∘L tensorModel bg hg.hasPositiveBoundedWeights F i =
        tensorModel bf₁ ((isRegular_iff bf₁).mp hreg₁).1 F₁ i ∘L Φ k) :
    (∃ Ψ : Fin m →
        (HilbertTensor ℂ (FullFockSpace n) F₁ →L[ℂ] HilbertTensor ℂ (FullFockSpace n) F),
      (∀ (k : Fin m) (i : Fin n),
        Ψ k ∘L tensorModel bf₁ ((isRegular_iff bf₁).mp hreg₁).1 F₁ i =
          tensorModel bg hg.hasPositiveBoundedWeights F i ∘L Ψ k) ∧
      ∑ k : Fin m, Φ k ∘L Ψ k = 1) ↔
    (∃ δ : ℝ, 0 < δ ∧
      ∀ x : HilbertTensor ℂ (FullFockSpace n) F₁,
        δ * ‖x‖ ^ 2 ≤ ∑ k : Fin m, ‖(Φ k).adjoint x‖ ^ 2) :=
  toeplitz_corona_of_directSum hg hreg₁ hsub (Fsum := PiLp 2 (fun _ : Fin m ↦ F)) m
    (piLpProj m) (piLpIncl m) (inner_piLpProj_eq_inner_piLpIncl m)
    (piLpProj_comp_piLpIncl m) Φ hΦ

end CoronaRepaired

/-! ### Counterexamples to the Printed Corollary 5.5 and Theorem 5.6 (Erratum 2) -/

section Erratum2

private def doubleWeights : FreeMonoid (Fin 1) → ℝ := fun α ↦ (2 : ℝ) ^ α.toList.length

private theorem isRegular_doubleWeights : IsRegular doubleWeights := by
  have h : doubleWeights = fun α : FreeMonoid (Fin 1) ↦ ((2 : ℝ)⁻¹)⁻¹ ^ α.toList.length :=
    funext fun α ↦ by simp [doubleWeights]
  rw [h]; exact isRegular_scaled_szego 1 (by norm_num)

private theorem pureDomainSubset_double_szego :
    PureDomainSubset.{0} doubleWeights (szegoWeights 1) := by
  have hf := isRegular_doubleWeights.isAdmissible
  have hbf := hf.hasPositiveBoundedWeights
  have hreg_g := isRegular_szegoWeights 1
  have hstep : ∀ (i : Fin 1) (α : FreeMonoid (Fin 1)),
      doubleWeights α / doubleWeights (FreeMonoid.of i * α) ≤ 1 := fun i α ↦ by
    simp only [doubleWeights, FreeMonoid.toList_mul, FreeMonoid.toList_of, List.length_append,
      List.length_singleton, pow_add, pow_one]
    rw [div_le_one (by positivity)]
    linarith [pow_pos (by norm_num : (0 : ℝ) < 2) α.toList.length]
  have hpure : IsPureTuple (szegoWeights 1) (weightedLeftCreation doubleWeights hbf) := by
    have h := isPureTuple_weightedLeftCreation_of_scaled_szego hbf zero_lt_one hstep
    have heq : (fun α : FreeMonoid (Fin 1) ↦ (1 : ℝ)⁻¹ ^ α.toList.length) = szegoWeights 1 :=
      funext fun α ↦ by simp [szegoWeights_apply]
    rwa [heq] at h
  exact ((theorem_domain_inclusion_tfae hf hreg_g.isAdmissible hbf
    (hasPositiveBoundedWeights_szegoWeights 1)).out 1 2).mpr hpure

private theorem norm_weightedLeftCreation_doubleWeights_le :
    ‖weightedLeftCreation doubleWeights
      isRegular_doubleWeights.isAdmissible.hasPositiveBoundedWeights 0‖ ≤ (Real.sqrt 2)⁻¹ := by
  have hbf := isRegular_doubleWeights.isAdmissible.hasPositiveBoundedWeights
  rw [weightedLeftCreation_def]
  refine (opNorm_comp_le _ _).trans ?_
  have hS : ‖leftCreation 1 0‖ ≤ 1 := opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [one_mul, (leftCreation_isometry 1 0).norm_map_of_map_zero (map_zero _)]
  have hD : ‖weightDiag doubleWeights hbf 0‖ ≤ (Real.sqrt 2)⁻¹ := by
    refine (weightDiag_norm_le doubleWeights hbf 0).trans ?_
    rw [← Real.sqrt_inv]
    refine Real.sqrt_le_sqrt <| csSup_le ⟨doubleWeights 1 / doubleWeights (FreeMonoid.of 0 * 1),
      1, rfl⟩ ?_
    rintro _ ⟨α, rfl⟩
    simp only [doubleWeights, FreeMonoid.toList_mul, FreeMonoid.toList_of, List.length_append,
      List.length_singleton, pow_add, pow_one]
    rw [div_eq_mul_inv, mul_inv, mul_comm (2 : ℝ)⁻¹, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ (by norm_num)), one_mul]
  exact (mul_le_mul hS hD (opNorm_nonneg _) zero_le_one).trans_eq (one_mul _)

private theorem no_nonzero_intertwiner_double_to_szego {F : Type}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (Fop : HilbertTensor ℂ (FullFockSpace 1) ℂ →L[ℂ] HilbertTensor ℂ (FullFockSpace 1) F)
    (hFop : Fop ∘L tensorModel doubleWeights
        isRegular_doubleWeights.isAdmissible.hasPositiveBoundedWeights ℂ 0 =
      tensorModel (szegoWeights 1) (hasPositiveBoundedWeights_szegoWeights 1) F 0 ∘L Fop) :
    Fop = 0 := by
  have hbf := isRegular_doubleWeights.isAdmissible.hasPositiveBoundedWeights
  have hbg := hasPositiveBoundedWeights_szegoWeights 1
  let Wf := tensorModel doubleWeights hbf ℂ 0
  let Wg := tensorModel (szegoWeights 1) hbg F 0
  have hWg_iso : ∀ z, ‖Wg z‖ = ‖z‖ := fun z ↦ by
    have h1 : Wg† ∘L Wg = 1 := by
      simp only [Wg, tensorModel_eq, weightedLeftCreation_szegoWeights, adjoint_mapL_id_right,
        ← mapL_comp, id_comp, leftCreation_adjoint_comp_self, mapL_id_id]; rw [one_def]
    have hsq : ‖Wg z‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [← re_inner_self_sq, ← re_inner_self_sq, ← adjoint_inner_right, ← comp_apply, h1,
        one_apply_eq_self]
    nlinarith [norm_nonneg (Wg z), norm_nonneg z]
  have hWg_pow : ∀ (k : ℕ) (z : HilbertTensor ℂ (FullFockSpace 1) F), ‖(Wg ^ k) z‖ = ‖z‖ := by
    intro k; induction k with
    | zero => intro z; simp
    | succ k ih => intro z; rw [pow_succ', mul_apply_eq_comp, hWg_iso, ih]
  have hWf_norm : ‖Wf‖ ≤ (Real.sqrt 2)⁻¹ :=
    (HilbertTensor.norm_mapL_le _ _).trans <|
      (mul_le_of_le_one_right (opNorm_nonneg _) ContinuousLinearMap.norm_id_le).trans
        norm_weightedLeftCreation_doubleWeights_le
  have hWf_pow : ∀ (k : ℕ) (x : HilbertTensor ℂ (FullFockSpace 1) ℂ),
      ‖(Wf ^ k) x‖ ≤ (Real.sqrt 2)⁻¹ ^ k * ‖x‖ := by
    intro k; induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x; rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_assoc]
      exact (Wf.le_opNorm _).trans <|
        mul_le_mul hWf_norm (ih x) (norm_nonneg _) (inv_nonneg.mpr (Real.sqrt_nonneg 2))
  have hinter_pow : ∀ k : ℕ, Fop ∘L (Wf ^ k) = (Wg ^ k) ∘L Fop := by
    intro k; induction k with
    | zero => simp [one_def]
    | succ k ih =>
      calc Fop ∘L (Wf ^ (k + 1)) = (Fop ∘L Wf) ∘L (Wf ^ k) := by
            rw [pow_succ', mul_def, comp_assoc]
        _ = Wg ∘L (Fop ∘L (Wf ^ k)) := by rw [hFop, comp_assoc]
        _ = (Wg ^ (k + 1)) ∘L Fop := by rw [ih, ← comp_assoc, ← mul_def, ← pow_succ']
  ext x; rw [zero_apply, ← norm_eq_zero]
  have hle : ∀ k : ℕ, ‖Fop x‖ ≤ ‖Fop‖ * ((Real.sqrt 2)⁻¹ ^ k * ‖x‖) := fun k ↦ by
    rw [← hWg_pow k (Fop x), ← comp_apply, ← hinter_pow k, comp_apply]
    exact (Fop.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hWf_pow k x) (opNorm_nonneg Fop))
  have hlt1 : (Real.sqrt 2)⁻¹ < 1 :=
    inv_lt_one_of_one_lt₀ (by rw [Real.lt_sqrt zero_le_one]; norm_num)
  have htend : Tendsto (fun k : ℕ ↦ ‖Fop‖ * ((Real.sqrt 2)⁻¹ ^ k * ‖x‖)) atTop (𝓝 0) := by
    simpa only [zero_mul, mul_zero] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (Real.sqrt_nonneg 2)) hlt1).mul_const
        ‖x‖).const_mul ‖Fop‖
  exact le_antisymm (ge_of_tendsto htend (Eventually.of_forall hle)) (norm_nonneg _)

/-- **Counterexample to as-printed Corollary 5.5** (`\label{multi2}`, `main.tex:2006-2022`,
`arXiv:2404.09073v1`): with $n = 1$, $g = (1 - Z)^{-1}$ (`szegoWeights 1`, regular), and
$f_1 = (1 - 2 Z)^{-1}$ (`doubleWeights`, regular and admissible with
$\mathcal{D}_{f_1^{-1}}^{\mathrm{pure}} \subset \mathcal{D}_{g^{-1}}^{\mathrm{pure}}$),
there exists a multi-analytic operator $E : F^2(H_1) \widehat{\otimes} \mathcal{F} \to
F^2(H_1) \widehat{\otimes} \mathbb{C}$ intertwining $W^{(g)} \otimes I_{\mathcal{F}}$ with
$W^{(f_1)} \otimes I_{\mathbb{C}}$ that admits a bounded right inverse (in fact $E E^* = I$), yet
admits **no** bounded multi-analytic right inverse intertwining $W^{(f_1)} \otimes I_{\mathbb{C}}$
with $W^{(g)} \otimes I_{\mathcal{F}}$. -/
theorem counterexample_corollary_right_inverse_as_printed :
    ∃ (bf₁ bg : FreeMonoid (Fin 1) → ℝ) (hf₁ : IsAdmissible bf₁) (hreg : IsRegular bg),
      PureDomainSubset.{0} bf₁ bg ∧
      ∃ (F : Type) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℂ F) (_ : CompleteSpace F)
        (Eop : HilbertTensor ℂ (FullFockSpace 1) F →L[ℂ] HilbertTensor ℂ (FullFockSpace 1) ℂ),
        (∀ i : Fin 1,
          Eop ∘L tensorModel bg ((isRegular_iff bg).mp hreg).1 F i =
            tensorModel bf₁ hf₁.hasPositiveBoundedWeights ℂ i ∘L Eop) ∧
        (∃ R : HilbertTensor ℂ (FullFockSpace 1) ℂ →L[ℂ] HilbertTensor ℂ (FullFockSpace 1) F,
          Eop ∘L R = 1) ∧
        ¬ ∃ Fop : HilbertTensor ℂ (FullFockSpace 1) ℂ →L[ℂ] HilbertTensor ℂ (FullFockSpace 1) F,
          (∀ i : Fin 1,
            Fop ∘L tensorModel bf₁ hf₁.hasPositiveBoundedWeights ℂ i =
              tensorModel bg ((isRegular_iff bg).mp hreg).1 F i ∘L Fop) ∧
          Eop ∘L Fop = 1 := by
  have hf₁ := isRegular_doubleWeights.isAdmissible
  have hbf₁ := hf₁.hasPositiveBoundedWeights
  have hreg := isRegular_szegoWeights 1
  have hbg := ((isRegular_iff (szegoWeights 1)).mp hreg).1
  have hsub := pureDomainSubset_double_szego
  obtain ⟨F, _, _, _, V, hV_raw⟩ := exists_tensor_intertwining_isometry hf₁ hbf₁ hbg hsub ℂ
  let Eop : HilbertTensor ℂ (FullFockSpace 1) F →L[ℂ] HilbertTensor ℂ (FullFockSpace 1) ℂ :=
    V.toContinuousLinearMap†
  have hE : ∀ i : Fin 1, Eop ∘L tensorModel (szegoWeights 1) hbg F i =
      tensorModel doubleWeights hbf₁ ℂ i ∘L Eop := fun i ↦ by
    have hV : V.toContinuousLinearMap ∘L (tensorModel doubleWeights hbf₁ ℂ i)† =
        (tensorModel (szegoWeights 1) hbg F i)† ∘L V.toContinuousLinearMap := by
      rw [tensorModel_eq, tensorModel_eq, adjoint_mapL_id_right, adjoint_mapL_id_right]
      exact hV_raw i
    simpa only [Eop, adjoint_comp, adjoint_adjoint] using (congrArg adjoint hV).symm
  refine ⟨doubleWeights, szegoWeights 1, hf₁, hreg, hsub,
    F, inferInstance, inferInstance, inferInstance, Eop, hE,
    ⟨V.toContinuousLinearMap, V.adjoint_comp_self⟩, ?_⟩
  rintro ⟨Fop, hFop, hEF⟩
  have h0 : Fop = 0 := no_nonzero_intertwiner_double_to_szego Fop (hFop 0)
  rw [h0, comp_zero] at hEF
  have hv : (0 : HilbertTensor ℂ (FullFockSpace 1) ℂ) = tmul ℂ (fockVac 1) (1 : ℂ) := by
    simpa only [zero_apply, one_apply_eq_self] using
      DFunLike.congr_fun hEF (tmul ℂ (fockVac 1) (1 : ℂ))
  have hne : (tmul ℂ (fockVac 1) (1 : ℂ) : HilbertTensor ℂ (FullFockSpace 1) ℂ) ≠ 0 := by
    intro hzero
    have hnorm : ‖tmul ℂ (fockVac 1) (1 : ℂ)‖ = 1 := by
      rw [norm_tmul, fockVac_def, norm_fockBasisVec, norm_one, mul_one]
    rw [hzero, norm_zero] at hnorm; norm_num at hnorm
  exact hne hv.symm

/-- **Counterexample to as-printed Theorem 5.6** (`\label{corona2}`, `main.tex:2024-2053`,
`arXiv:2404.09073v1`): with $m = 1$ and the same regular admissible pair
$(f_1, g) = ((1 - 2Z)^{-1}, (1 - Z)^{-1})$ satisfying
$\mathcal{D}_{f_1^{-1}}^{\mathrm{pure}} \subset \mathcal{D}_{g^{-1}}^{\mathrm{pure}}$, the
single multi-analytic operator $\Phi_1 = E$ satisfies $\|\Phi_1^* x\|^2 \ge \|x\|^2$ ($\delta = 1$),
yet admits no multi-analytic solution $\Psi_1$ to $\Phi_1 \Psi_1 = I$. -/
theorem counterexample_theorem_toeplitz_corona_as_printed :
    ∃ (bf₁ bg : FreeMonoid (Fin 1) → ℝ) (hf₁ : IsAdmissible bf₁) (hreg : IsRegular bg),
      PureDomainSubset.{0} bf₁ bg ∧
      ∃ (F : Type) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℂ F) (_ : CompleteSpace F)
        (Φ : Fin 1 →
          (HilbertTensor ℂ (FullFockSpace 1) F →L[ℂ] HilbertTensor ℂ (FullFockSpace 1) ℂ)),
        (∀ (k : Fin 1) (i : Fin 1),
          Φ k ∘L tensorModel bg ((isRegular_iff bg).mp hreg).1 F i =
            tensorModel bf₁ hf₁.hasPositiveBoundedWeights ℂ i ∘L Φ k) ∧
        (∃ δ : ℝ, 0 < δ ∧
          ∀ x : HilbertTensor ℂ (FullFockSpace 1) ℂ,
            δ * ‖x‖ ^ 2 ≤ ∑ k : Fin 1, ‖(Φ k).adjoint x‖ ^ 2) ∧
        ¬ ∃ Ψ : Fin 1 →
            (HilbertTensor ℂ (FullFockSpace 1) ℂ →L[ℂ] HilbertTensor ℂ (FullFockSpace 1) F),
          (∀ (k : Fin 1) (i : Fin 1),
            Ψ k ∘L tensorModel bf₁ hf₁.hasPositiveBoundedWeights ℂ i =
              tensorModel bg ((isRegular_iff bg).mp hreg).1 F i ∘L Ψ k) ∧
          ∑ k : Fin 1, Φ k ∘L Ψ k = 1 := by
  obtain ⟨bf₁, bg, hf₁, hreg, hsub, F, _, _, _, Eop, hE, ⟨R, hER⟩, hno⟩ :=
    counterexample_corollary_right_inverse_as_printed
  have hRE : R† ∘L Eop† = 1 := by
    simpa only [adjoint_comp, one_def, adjoint_id] using congrArg adjoint hER
  let c : ℝ := (‖R‖ + 1)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr (by linarith [opNorm_nonneg R])
  refine ⟨bf₁, bg, hf₁, hreg, hsub, F, inferInstance, inferInstance, inferInstance,
    fun _ ↦ Eop, fun _ i ↦ hE i, ⟨c ^ 2, sq_pos_of_pos hc_pos, fun x ↦ ?_⟩, ?_⟩
  · rw [Fin.sum_univ_one]
    have hx : c * ‖x‖ ≤ ‖Eop.adjoint x‖ := by
      have h1 : ‖x‖ = ‖R.adjoint (Eop.adjoint x)‖ := by rw [← comp_apply, hRE, one_apply_eq_self]
      have h2 : ‖R.adjoint (Eop.adjoint x)‖ ≤ ‖R‖ * ‖Eop.adjoint x‖ := by
        simpa only [ContinuousLinearMap.adjoint.norm_map] using R.adjoint.le_opNorm (Eop.adjoint x)
      have h3 : ‖x‖ ≤ (‖R‖ + 1) * ‖Eop.adjoint x‖ := by nlinarith [norm_nonneg (Eop.adjoint x)]
      calc c * ‖x‖ ≤ c * ((‖R‖ + 1) * ‖Eop.adjoint x‖) := mul_le_mul_of_nonneg_left h3 hc_pos.le
        _ = ‖Eop.adjoint x‖ := by
            rw [← mul_assoc, inv_mul_cancel₀ (by linarith [opNorm_nonneg R]), one_mul]
    rw [← mul_pow]
    exact (sq_le_sq₀ (mul_nonneg hc_pos.le (norm_nonneg x)) (norm_nonneg _)).mpr hx
  · rintro ⟨Ψ, hΨ, hsum⟩
    rw [Fin.sum_univ_one] at hsum
    exact hno ⟨Ψ 0, hΨ 0, hsum⟩

end Erratum2

end Papers.arxiv_2404_09073
