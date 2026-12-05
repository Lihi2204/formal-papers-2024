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

public import Papers.arxiv_2404_09073.WoldDecomposition
public import Papers.arxiv_2404_09073.MinimalDilations
public import PaperLib.Analysis.OperatorAlgebras.OperatorSpace.ArvesonExtension
public import PaperLib.Analysis.CStarAlgebra.Stinespring
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Spectrum

/-!
# Dilation Theory on Noncommutative Domains (Section 4)

Formalization of the main dilation results from Section 4 of Gelu Popescu, *Noncommutative domains,
universal operator models, and operator algebras, II* (`arXiv:2404.09073v1`), under standard Lean
axioms:
- **Theorem 4.3**: Cuntz-type dilation
  $(\mathbf{W} \otimes I_{\mathcal{D}_T}) \oplus \pi(\mathbf{W})$ for
  $T \in \overline{\mathcal{D}_{g^{-1}}^{\mathrm{pure}}(\mathcal{H})}$, via Arveson's extension,
  Stinespring's dilation, and the Wold decomposition (Theorem 4.2).
- **Corollary 4.4**: Characterization of $\mathcal{D}_{g^{-1}}(\mathcal{H})$ for radially pure
  domains via co-invariant isometric dilations $(\mathbf{W} \otimes I_{\mathcal{D}}) \oplus
  \pi(\mathbf{W})$.
- **Corollary 4.5 & Remark 4.6**: Minimality characterization, uniqueness up to
  unitary equivalence, and unitary equivalence criterion when $C^*(\mathbf{W}) = \mathcal{S}$.
- **Corollary 4.7**: Characterization of pure and Cuntz tuples via their
  minimal dilations.
-/

public section

namespace Papers.arxiv_2404_09073
open Filter Topology ContinuousLinearMap HilbertTensor InnerProductSpace CStarAlgebra PaperLib
open scoped InnerProductSpace InnerProduct ComplexConjugate ComplexOrder
universe u v w
/-- Spectral `StarOrderedRing` structure on `modelCStarAlg b hb`, agreeing with the subspace
order inherited from `FullFockSpace n →L[ℂ] FullFockSpace n`. -/
local instance instStarOrderedRingModelCStarAlg {n : ℕ} {b : FreeMonoid (Fin n) → ℝ}
    {hb : HasPositiveBoundedWeights b} : StarOrderedRing (modelCStarAlg b hb) := by
  let spo := CStarAlgebra.spectralOrder (modelCStarAlg b hb)
  have ssor : @StarOrderedRing (modelCStarAlg b hb) _ spo _ :=
    CStarAlgebra.spectralOrderedRing (modelCStarAlg b hb)
  have hpo : (Subtype.partialOrder (p := fun x ↦ x ∈ modelCStarAlg b hb)) = spo :=
    PartialOrder.ext fun x y ↦ let _ : PartialOrder (modelCStarAlg b hb) := spo;
      have _ : StarOrderedRing (modelCStarAlg b hb) := ssor
      NonUnitalStarAlgHom.map_le_map_iff (modelCStarAlg b hb).subtype.toNonUnitalStarAlgHom
        Subtype.coe_injective
  exact hpo ▸ ssor
/-! ### Direct-Sum Tuples, Model Tensor Representations, and Co-Invariant Pullbacks -/
section DirectSumAndPullbacks
variable {n : ℕ} {E : Type u} {F : Type v} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable [NormedAddCommGroup F] [InnerProductSpace ℂ F]
private theorem withLpProd_ext' {α β : Type*} {x y : WithLp 2 (α × β)}
    (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y := WithLp.ofLp_injective 2 (Prod.ext h1 h2)
omit [InnerProductSpace ℂ E] [InnerProductSpace ℂ F] in
private theorem norm_withLp_inl_zero (x : E) : ‖WithLp.toLp 2 (x, (0 : F))‖ = ‖x‖ := by
  have h : ‖WithLp.toLp 2 (x, (0 : F))‖ ^ 2 = ‖x‖ ^ 2 := by rw [WithLp.prod_norm_sq_eq_of_L2]; simp
  nlinarith [norm_nonneg (WithLp.toLp 2 (x, (0 : F))), norm_nonneg x]
omit [InnerProductSpace ℂ E] [InnerProductSpace ℂ F] in
private theorem norm_withLp_zero_inr (y : F) : ‖WithLp.toLp 2 ((0 : E), y)‖ = ‖y‖ := by
  have h : ‖WithLp.toLp 2 ((0 : E), y)‖ ^ 2 = ‖y‖ ^ 2 := by rw [WithLp.prod_norm_sq_eq_of_L2]; simp
  nlinarith [norm_nonneg (WithLp.toLp 2 ((0 : E), y)), norm_nonneg y]
/-- Direct sum $S \oplus R$ of two $n$-tuples of bounded operators on `WithLp 2 (E × F)`. -/
noncomputable def directSumTuple (S : Fin n → (E →L[ℂ] E)) (R : Fin n → (F →L[ℂ] F)) :
    Fin n → (WithLp 2 (E × F) →L[ℂ] WithLp 2 (E × F)) := fun i ↦ directSumOp (S i) (R i)
@[simp] theorem directSumTuple_apply (S : Fin n → (E →L[ℂ] E)) (R : Fin n → (F →L[ℂ] F))
    (i : Fin n) : directSumTuple S R i = directSumOp (S i) (R i) := by rfl
theorem wordOp_directSumTuple (S : Fin n → (E →L[ℂ] E)) (R : Fin n → (F →L[ℂ] F))
    (α : FreeMonoid (Fin n)) :
    wordOp (directSumTuple S R) α = directSumOp (wordOp S α) (wordOp R α) := by
  induction α using FreeMonoid.mulRecOn with
  | one => simp [wordOp_one]
  | of_mul i α ih => rw [wordOp_mul, wordOp_mul, wordOp_mul, wordOp_of, wordOp_of, wordOp_of, ih,
      directSumTuple_apply, directSumOp_mul]
private theorem directSumOp_sum {ι : Type*} (s : Finset ι)
    (A : ι → (E →L[ℂ] E)) (B : ι → (F →L[ℂ] F)) :
    directSumOp (∑ i ∈ s, A i) (∑ i ∈ s, B i) = ∑ i ∈ s, directSumOp (A i) (B i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.sum_insert hi,
      directSumOp_add, ih]
theorem defectPartialSum_directSumTuple [CompleteSpace E] [CompleteSpace F]
    (a : FreeMonoid (Fin n) → ℝ) (S : Fin n → (E →L[ℂ] E)) (R : Fin n → (F →L[ℂ] F)) (k : ℕ) :
    defectPartialSum a (directSumTuple S R) k =
      directSumOp (defectPartialSum a S k) (defectPartialSum a R k) := by
  rw [defectPartialSum_def, defectPartialSum_def, defectPartialSum_def, directSumOp_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ by
    rw [directSumOp_sum]; refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [wordOp_directSumTuple, directSumOp_adjoint, ← directSumOp_mul, ← directSumOp_smul]
theorem directSumOp_nonneg [CompleteSpace E] [CompleteSpace F] {A : E →L[ℂ] E} {B : F →L[ℂ] F}
    (hA : 0 ≤ A) (hB : 0 ≤ B) : 0 ≤ directSumOp A B := by
  rw [nonneg_iff_isPositive] at hA hB ⊢; rw [isPositive_def']
  refine ⟨by rw [isSelfAdjoint_iff', directSumOp_adjoint, isSelfAdjoint_iff'.mp hA.isSelfAdjoint,
      isSelfAdjoint_iff'.mp hB.isSelfAdjoint], fun x ↦ ?_⟩
  change 0 ≤ RCLike.re ⟪directSumOp A B x, x⟫_ℂ
  rw [directSumOp_apply, WithLp.prod_inner_apply, map_add]
  exact add_nonneg (hA.re_inner_nonneg_left x.ofLp.1) (hB.re_inner_nonneg_left x.ofLp.2)
theorem directSumOp_le_one [CompleteSpace E] [CompleteSpace F] {A : E →L[ℂ] E} {B : F →L[ℂ] F}
    (hA : A ≤ 1) (hB : B ≤ 1) : directSumOp A B ≤ 1 := by
  rw [← sub_nonneg, ← directSumOp_one, show directSumOp (1 : E →L[ℂ] E) (1 : F →L[ℂ] F) -
      directSumOp A B = directSumOp (1 - A) (1 - B) from ContinuousLinearMap.ext fun _ ↦
        withLpProd_ext' (by simp [sub_apply]) (by simp [sub_apply])]
  exact directSumOp_nonneg (sub_nonneg.mpr hA) (sub_nonneg.mpr hB)
theorem hasDefectOp_directSumTuple [CompleteSpace E] [CompleteSpace F]
    {b : FreeMonoid (Fin n) → ℝ} {S : Fin n → (E →L[ℂ] E)} {R : Fin n → (F →L[ℂ] F)}
    {Δ₁ : E →L[ℂ] E} {Δ₂ : F →L[ℂ] F} (h₁ : HasDefectOp b S Δ₁) (h₂ : HasDefectOp b R Δ₂) :
    HasDefectOp b (directSumTuple S R) (directSumOp Δ₁ Δ₂) :=
  (hasDefectOp_iff_inner b _ _).mpr fun x y ↦ by
    simpa only [defectPartialSum_directSumTuple, directSumOp_apply, WithLp.prod_inner_apply] using
      ((hasDefectOp_iff_inner b S Δ₁).mp h₁ x.ofLp.1 y.fst).add
        ((hasDefectOp_iff_inner b R Δ₂).mp h₂ x.ofLp.2 y.snd)
private theorem ofCLM_sum' {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ι : Type*} (s : Finset ι) (f : ι → (H →L[ℂ] H)) :
    ∑ i ∈ s, ContinuousLinearMapWOT.ofCLM (f i) = ContinuousLinearMapWOT.ofCLM (∑ i ∈ s, f i) :=
  (map_sum ContinuousLinearMapWOT.addEquiv.symm f s).symm
theorem hasSum_wot_directSumOp [CompleteSpace E] [CompleteSpace F]
    {ι : Type*} {f : ι → (E →L[ℂ] E)} {g : ι → (F →L[ℂ] F)} {A : E →L[ℂ] E} {B : F →L[ℂ] F}
    (hf : HasSum (fun i ↦ ContinuousLinearMapWOT.ofCLM (f i)) (ContinuousLinearMapWOT.ofCLM A))
    (hg : HasSum (fun i ↦ ContinuousLinearMapWOT.ofCLM (g i)) (ContinuousLinearMapWOT.ofCLM B)) :
    HasSum (fun i ↦ ContinuousLinearMapWOT.ofCLM (directSumOp (f i) (g i)))
      (ContinuousLinearMapWOT.ofCLM (directSumOp A B)) := by
  refine ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.mpr fun x y ↦ ?_
  have hsum := ((ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.mp hf)
    x.ofLp.1 y.ofLp.1).add ((ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.mp hg)
      x.ofLp.2 y.ofLp.2)
  simp only [ContinuousLinearMapWOT.ofCLM_apply, directSumOp_apply, WithLp.prod_inner_apply]
    at hsum ⊢
  refine hsum.congr fun s ↦ ?_
  rw [ofCLM_sum', ofCLM_sum', ofCLM_sum', ContinuousLinearMapWOT.ofCLM_apply,
    ContinuousLinearMapWOT.ofCLM_apply, ContinuousLinearMapWOT.ofCLM_apply, ← directSumOp_sum,
    directSumOp_apply]; rfl
theorem inNoncommDomain_directSumTuple [CompleteSpace E] [CompleteSpace F]
    {b : FreeMonoid (Fin n) → ℝ} {S : Fin n → (E →L[ℂ] E)} {R : Fin n → (F →L[ℂ] F)}
    (hS : InNoncommDomain b S) (hR : InNoncommDomain b R) :
    InNoncommDomain b (directSumTuple S R) := by
  obtain ⟨Δ₁, hΔ₁, hΔ₁0, S₁, hS₁, hsum₁⟩ := (inNoncommDomain_iff b S).mp hS
  obtain ⟨Δ₂, hΔ₂, hΔ₂0, S₂, hS₂, hsum₂⟩ := (inNoncommDomain_iff b R).mp hR
  refine (inNoncommDomain_iff b _).mpr ⟨directSumOp Δ₁ Δ₂, hasDefectOp_directSumTuple hΔ₁ hΔ₂,
    directSumOp_nonneg hΔ₁0 hΔ₂0, directSumOp S₁ S₂, directSumOp_le_one hS₁ hS₂,
    (hasSum_wot_directSumOp hsum₁ hsum₂).congr_fun fun α ↦ congrArg ContinuousLinearMapWOT.ofCLM <|
      by rw [wordOp_directSumTuple, directSumOp_adjoint, ← directSumOp_mul, ← directSumOp_mul,
        ← directSumOp_smul]⟩
/-- The amplified model representation $X \mapsto X \otimes I_{\mathcal{D}}$ of $C^*(\mathbf{W})$
on $F^2(H_n) \widehat{\otimes} \mathcal{D}$. -/
noncomputable def modelTensorRep (b : FreeMonoid (Fin n) → ℝ) (hb : HasPositiveBoundedWeights b)
    (D : Type u) [NormedAddCommGroup D] [InnerProductSpace ℂ D] :
    modelCStarAlg b hb →⋆ₐ[ℂ]
      (HilbertTensor ℂ (FullFockSpace n) D →L[ℂ] HilbertTensor ℂ (FullFockSpace n) D) :=
  (includeLeftStarAlgHom ℂ (FullFockSpace n) D).comp (modelCStarAlg b hb).subtype
@[simp] theorem modelTensorRep_apply (b : FreeMonoid (Fin n) → ℝ)
    (hb : HasPositiveBoundedWeights b) (D : Type u) [NormedAddCommGroup D]
    [InnerProductSpace ℂ D] (a : modelCStarAlg b hb) :
    modelTensorRep b hb D a = mapL (a : FullFockSpace n →L[ℂ] FullFockSpace n) (.id ℂ D) :=
  includeLeftStarAlgHom_apply a.1
@[simp] theorem repTuple_modelTensorRep (b : FreeMonoid (Fin n) → ℝ)
    (hb : HasPositiveBoundedWeights b) (D : Type u) [NormedAddCommGroup D]
    [InnerProductSpace ℂ D] :
    repTuple (modelTensorRep b hb D) = tensorModel b hb D := by
  ext i : 1; rw [repTuple_apply, modelTensorRep_apply]
@[simp] theorem repTuple_directSumRep [CompleteSpace E] [CompleteSpace F]
    {b : FreeMonoid (Fin n) → ℝ} {hb : HasPositiveBoundedWeights b}
    (π₀ : modelCStarAlg b hb →⋆ₐ[ℂ] (E →L[ℂ] E)) (π₁ : modelCStarAlg b hb →⋆ₐ[ℂ] (F →L[ℂ] F)) :
    repTuple (directSumRep π₀ π₁) = directSumTuple (repTuple π₀) (repTuple π₁) := by
  ext i : 1
  rw [repTuple_apply, directSumRep_apply, directSumTuple_apply, repTuple_apply, repTuple_apply]
/-- Every Cuntz-type representation produces a Cuntz $n$-tuple. -/
theorem isCuntzTuple_repTuple_of_isCuntzRep [CompleteSpace E] {b : FreeMonoid (Fin n) → ℝ}
    {hb : HasPositiveBoundedWeights b} {π : modelCStarAlg b hb →⋆ₐ[ℂ] (E →L[ℂ] E)}
    (hπ : IsCuntzRep π) : IsCuntzTuple b (repTuple π) := by
  have h0 : HasDefectOp b (repTuple π) 0 := (isCuntzRep_iff π).mp hπ
  exact (isCuntzTuple_iff b _).mpr ⟨(inNoncommDomain_iff b _).mpr ⟨0, h0, le_rfl, 0, zero_le_one,
    by simp only [mul_zero, zero_mul, smul_zero]; exact hasSum_zero⟩,
    defectOp_eq_of_hasDefectOp h0⟩
variable {H : Type u} {K : Type v}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
private theorem isPositive_adjoint_conj'' {Δ : K →L[ℂ] K} (hΔ : 0 ≤ Δ) (V : H →L[ℂ] K) :
    0 ≤ V† ∘L Δ ∘L V := by
  rw [nonneg_iff_isPositive] at hΔ ⊢; rw [isPositive_def']
  refine ⟨by rw [isSelfAdjoint_iff', adjoint_comp, adjoint_comp, adjoint_adjoint,
      isSelfAdjoint_iff'.mp hΔ.isSelfAdjoint, comp_assoc], fun x ↦ ?_⟩
  change 0 ≤ RCLike.re ⟪(V† ∘L Δ ∘L V) x, x⟫_ℂ
  rw [comp_apply, comp_apply, adjoint_inner_left]; exact hΔ.re_inner_nonneg_left (V x)
theorem wordOp_adjoint_intertwine_of_isometry {T : Fin n → (H →L[ℂ] H)} {S : Fin n → (K →L[ℂ] K)}
    (V : H →L[ℂ] K) (hV : ∀ i : Fin n, V ∘L (T i)† = (S i)† ∘L V) (α : FreeMonoid (Fin n)) :
    V ∘L (wordOp T α)† = (wordOp S α)† ∘L V := by
  induction α using FreeMonoid.mulRecOn with
  | one => simp [one_def, adjoint_id]
  | of_mul i α ih => rw [wordOp_adjoint_mul, wordOp_adjoint_mul, wordOp_of, wordOp_of, mul_def,
      mul_def, ← comp_assoc, ih, comp_assoc, hV i, ← comp_assoc]
theorem wordOp_mul_adjoint_of_isometry_intertwine {T : Fin n → (H →L[ℂ] H)}
    {S : Fin n → (K →L[ℂ] K)} (V : H →ₗᵢ[ℂ] K)
    (hV : ∀ i : Fin n, V.toContinuousLinearMap ∘L (T i)† = (S i)† ∘L V.toContinuousLinearMap)
    (α β : FreeMonoid (Fin n)) :
    V.toContinuousLinearMap† ∘L (wordOp S α * (wordOp S β)†) ∘L V.toContinuousLinearMap =
      wordOp T α * (wordOp T β)† := by
  have hβ := wordOp_adjoint_intertwine_of_isometry V.toContinuousLinearMap hV β
  have hα : wordOp T α ∘L V.toContinuousLinearMap† = V.toContinuousLinearMap† ∘L wordOp S α := by
    simpa [adjoint_comp] using congrArg adjoint
      (wordOp_adjoint_intertwine_of_isometry V.toContinuousLinearMap hV α)
  rw [mul_def, mul_def, comp_assoc, ← hβ, ← comp_assoc, ← hα, comp_assoc,
    ← comp_assoc (V.toContinuousLinearMap†), V.adjoint_comp_self, one_def, id_comp]
private theorem wordOp_conj_of_intertwine' {T : Fin n → (H →L[ℂ] H)} {S : Fin n → (K →L[ℂ] K)}
    (V : H →L[ℂ] K) (hV : ∀ i : Fin n, V ∘L (T i)† = (S i)† ∘L V) (Δ : K →L[ℂ] K)
    (α : FreeMonoid (Fin n)) :
    V† ∘L (wordOp S α * Δ * (wordOp S α)†) ∘L V = wordOp T α * (V† ∘L Δ ∘L V) * (wordOp T α)† := by
  have h1 := wordOp_adjoint_intertwine_of_isometry V hV α
  have h2 : wordOp T α ∘L V† = V† ∘L wordOp S α := by simpa [adjoint_comp] using congrArg adjoint h1
  simp only [mul_def, comp_assoc, ← h1]; rw [← comp_assoc (V†), ← h2, comp_assoc]
theorem hasDefectOp_of_isometry_intertwine' {b : FreeMonoid (Fin n) → ℝ} {T : Fin n → (H →L[ℂ] H)}
    {S : Fin n → (K →L[ℂ] K)} {Δ : K →L[ℂ] K} (hΔ : HasDefectOp b S Δ) (V : H →ₗᵢ[ℂ] K)
    (hV : ∀ i : Fin n, V.toContinuousLinearMap ∘L (T i)† = (S i)† ∘L V.toContinuousLinearMap) :
    HasDefectOp b T (V.toContinuousLinearMap† ∘L Δ ∘L V.toContinuousLinearMap) := by
  have hps : ∀ k, defectPartialSum (formalInv b) T k =
      V.toContinuousLinearMap† ∘L defectPartialSum (formalInv b) S k ∘L V.toContinuousLinearMap :=
    fun k ↦ by
      ext1 x; simp only [defectPartialSum_def, comp_apply, sum_apply, map_sum, smul_apply, map_smul]
      refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun α _ ↦ congrArg _ ?_
      exact (DFunLike.congr_fun (wordOp_mul_adjoint_of_isometry_intertwine V hV α α) x).symm
  refine (hasDefectOp_iff_inner b T _).mpr fun x y ↦ ?_
  simpa only [hps, comp_apply, adjoint_inner_right, LinearIsometry.coe_toContinuousLinearMap] using
    (hasDefectOp_iff_inner b S Δ).mp hΔ (V x) (V y)
private theorem hasSum_wot_pullback {ι : Type*} {f : ι → (K →L[ℂ] K)} {L : K →L[ℂ] K}
    (hf : HasSum (fun i ↦ ContinuousLinearMapWOT.ofCLM (f i)) (ContinuousLinearMapWOT.ofCLM L))
    (V : H →L[ℂ] K) :
    HasSum (fun i ↦ ContinuousLinearMapWOT.ofCLM (V† ∘L f i ∘L V))
      (ContinuousLinearMapWOT.ofCLM (V† ∘L L ∘L V)) := by
  refine ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.mpr fun x y ↦ ?_
  have h := (ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.mp hf) (V x) (V y)
  simp only [ContinuousLinearMapWOT.ofCLM_apply, comp_apply, adjoint_inner_right] at h ⊢
  refine h.congr fun s ↦ ?_
  rw [ofCLM_sum', ofCLM_sum', ContinuousLinearMapWOT.ofCLM_apply,
    ContinuousLinearMapWOT.ofCLM_apply, sum_apply, sum_apply, inner_sum, inner_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [comp_apply, adjoint_inner_right]
theorem inNoncommDomain_of_isometry_intertwine' {b : FreeMonoid (Fin n) → ℝ}
    {T : Fin n → (H →L[ℂ] H)} {S : Fin n → (K →L[ℂ] K)} (hS : InNoncommDomain b S)
    (V : H →ₗᵢ[ℂ] K)
    (hV : ∀ i : Fin n, V.toContinuousLinearMap ∘L (T i)† = (S i)† ∘L V.toContinuousLinearMap) :
    InNoncommDomain b T := by
  obtain ⟨Δ, hΔ, hΔ0, M, hM, hsum⟩ := (inNoncommDomain_iff b S).mp hS
  refine (inNoncommDomain_iff b T).mpr ⟨V.toContinuousLinearMap† ∘L Δ ∘L V.toContinuousLinearMap,
    hasDefectOp_of_isometry_intertwine' hΔ V hV,
    isPositive_adjoint_conj'' hΔ0 V.toContinuousLinearMap,
    V.toContinuousLinearMap† ∘L M ∘L V.toContinuousLinearMap, ?_,
    (hasSum_wot_pullback hsum V.toContinuousLinearMap).congr_fun fun α ↦
      congrArg ContinuousLinearMapWOT.ofCLM <| by
        rw [smul_comp, comp_smul, wordOp_conj_of_intertwine' V.toContinuousLinearMap hV Δ α]⟩
  rw [← sub_nonneg, ← V.adjoint_comp_self, show V.toContinuousLinearMap† ∘L
      V.toContinuousLinearMap - V.toContinuousLinearMap† ∘L M ∘L V.toContinuousLinearMap =
      V.toContinuousLinearMap† ∘L (1 - M) ∘L V.toContinuousLinearMap from by
    ext1 x; rw [sub_apply, comp_apply, comp_apply, comp_apply, comp_apply, comp_apply, sub_apply,
      one_apply_eq_self, map_sub]]
  exact isPositive_adjoint_conj'' (sub_nonneg.mpr hM) V.toContinuousLinearMap
theorem isPureTuple_of_isometry_intertwine' {b : FreeMonoid (Fin n) → ℝ}
    {T : Fin n → (H →L[ℂ] H)} {S : Fin n → (K →L[ℂ] K)} (hS : IsPureTuple b S) (V : H →ₗᵢ[ℂ] K)
    (hV : ∀ i : Fin n, V.toContinuousLinearMap ∘L (T i)† = (S i)† ∘L V.toContinuousLinearMap) :
    IsPureTuple b T := by
  have hΔT := hasDefectOp_of_isometry_intertwine' hS.inNoncommDomain.hasDefectOp V hV
  refine (isPureTuple_iff b T).mpr ⟨inNoncommDomain_of_isometry_intertwine' hS.inNoncommDomain V hV,
    ?_⟩
  rw [defectOp_eq_of_hasDefectOp hΔT]
  have hpb := hasSum_wot_pullback ((isPureTuple_iff b S).mp hS).2 V.toContinuousLinearMap
  rw [one_def, id_comp, V.adjoint_comp_self] at hpb
  exact hpb.congr_fun fun α ↦ congrArg ContinuousLinearMapWOT.ofCLM <| by
    rw [smul_comp, comp_smul, wordOp_conj_of_intertwine' V.toContinuousLinearMap hV _ α]
theorem isCuntzTuple_of_isometry_intertwine' {b : FreeMonoid (Fin n) → ℝ}
    {T : Fin n → (H →L[ℂ] H)} {S : Fin n → (K →L[ℂ] K)} (hS : IsCuntzTuple b S) (V : H →ₗᵢ[ℂ] K)
    (hV : ∀ i : Fin n, V.toContinuousLinearMap ∘L (T i)† = (S i)† ∘L V.toContinuousLinearMap) :
    IsCuntzTuple b T := by
  obtain ⟨hSin, hSΔ0⟩ := (isCuntzTuple_iff b S).mp hS
  have hΔT := hasDefectOp_of_isometry_intertwine' (hSΔ0 ▸ hSin.hasDefectOp) V hV
  simp only [zero_comp, comp_zero] at hΔT
  exact (isCuntzTuple_iff b T).mpr ⟨inNoncommDomain_of_isometry_intertwine' hSin V hV,
    defectOp_eq_of_hasDefectOp hΔT⟩
end DirectSumAndPullbacks
/-! ### $*$-Cyclicity, Stinespring Minimality, and Arveson Extension on $C^*(\mathbf{W})$ -/
section ArvesonAndCyclicity
variable {n : ℕ} {b : FreeMonoid (Fin n) → ℝ} {hb : HasPositiveBoundedWeights b}
variable {H : Type u} {K : Type v}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
private noncomputable abbrev wWord' (b : FreeMonoid (Fin n) → ℝ) (hb : HasPositiveBoundedWeights b)
    (α : FreeMonoid (Fin n)) : modelCStarAlg b hb :=
  ⟨wordOp (weightedLeftCreation b hb) α, wordOp_mem_modelCStarAlg b hb α⟩
private noncomputable abbrev pVac' (hconv : DefectNormConverges b hb) : modelCStarAlg b hb :=
  ⟨vacProj n, vacProj_mem_modelCStarAlg hconv⟩
/-- Every operator $\pi(a)$ ($a \in C^*(\mathbf{W})$) belongs to $C^*(\pi(\mathbf{W}))$. -/
theorem rep_mem_cstarAlgGenerated (π : modelCStarAlg b hb →⋆ₐ[ℂ] (K →L[ℂ] K))
    (a : modelCStarAlg b hb) : π a ∈ cstarAlgGenerated (Set.range (repTuple π)) := by
  rw [cstarAlgGenerated_def]
  let S : Set (modelCStarAlg b hb) := Set.range fun i : Fin n ↦
    ⟨weightedLeftCreation b hb i, weightedLeftCreation_mem_modelCStarAlg b hb i⟩
  have hle : StarAlgebra.adjoin ℂ (Set.range (weightedLeftCreation b hb)) ≤
      (StarAlgebra.adjoin ℂ S).map (modelCStarAlg b hb).subtype := by
    rw [StarAlgebra.adjoin_le_iff]; rintro _ ⟨i, rfl⟩
    exact ⟨_, StarAlgebra.subset_adjoin ℂ S ⟨i, rfl⟩, rfl⟩
  have hsub : StarAlgebra.adjoin ℂ S ≤
      (StarAlgebra.adjoin ℂ (Set.range (repTuple π))).topologicalClosure.comap π := by
    rw [StarAlgebra.adjoin_le_iff]; rintro _ ⟨i, rfl⟩
    exact StarSubalgebra.le_topologicalClosure _
      (StarAlgebra.subset_adjoin ℂ _ ⟨i, repTuple_apply π i⟩)
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp (mem_closure_adjoin_of_mem_modelCStarAlg a)
  choose y hyS hyEq using fun m ↦ hle (hu m)
  exact (StarSubalgebra.isClosed_topologicalClosure _).mem_of_tendsto
    (((NonUnitalStarAlgHom.toContinuousLinearMap
      π.toNonUnitalStarAlgHom).continuous.continuousAt.tendsto.comp
        (tendsto_subtype_rng.mpr (hlim.congr fun m ↦ (hyEq m).symm))))
    (Eventually.of_forall fun m ↦ hsub (hyS m))
omit [CompleteSpace H] in
/-- A subspace `range V` is $*$-cyclic for `repTuple π` iff
$\overline{\mathrm{span}}\{\pi(a) V h : a \in C^*(\mathbf{W}),\, h \in H\} = K$. -/
theorem isStarCyclicFor_repTuple_iff (π : modelCStarAlg b hb →⋆ₐ[ℂ] (K →L[ℂ] K)) (V : H →L[ℂ] K) :
    IsStarCyclicFor (Set.range (repTuple π)) (LinearMap.range V.toLinearMap) ↔
      Dense (Submodule.span ℂ {z : K | ∃ (a : modelCStarAlg b hb) (ξ : H), π a (V ξ) = z} :
        Set K) := by
  let M₁ := Submodule.span ℂ {z : K | ∃ X ∈ cstarAlgGenerated (Set.range (repTuple π)),
    ∃ h ∈ LinearMap.range V.toLinearMap, X h = z}
  let M₂ := Submodule.span ℂ {z : K | ∃ (a : modelCStarAlg b hb) (ξ : H), π a (V ξ) = z}
  have hcl : M₁.topologicalClosure = M₂.topologicalClosure := by
    refine le_antisymm (Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      (Submodule.isClosed_topologicalClosure _))
      (Submodule.topologicalClosure_mono (Submodule.span_mono fun _ ⟨a, ξ, ha⟩ ↦
        ⟨π a, rep_mem_cstarAlgGenerated π a, V ξ, ⟨ξ, rfl⟩, ha⟩))
    rintro _ ⟨X, hX, _, ⟨ξ, rfl⟩, rfl⟩; rw [cstarAlgGenerated_def] at hX
    have hsub : StarAlgebra.adjoin ℂ (Set.range (repTuple π)) ≤
        (⊤ : StarSubalgebra ℂ (modelCStarAlg b hb)).map π := by
      rw [StarAlgebra.adjoin_le_iff]; rintro _ ⟨i, rfl⟩
      exact ⟨⟨weightedLeftCreation b hb i, weightedLeftCreation_mem_modelCStarAlg b hb i⟩,
        trivial, (repTuple_apply π i).symm⟩
    obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp
      (show X ∈ closure (StarAlgebra.adjoin ℂ (Set.range (repTuple π)) : Set _) from hX)
    choose a _ ha using fun m ↦ hsub (hu m)
    exact (Submodule.isClosed_topologicalClosure M₂).mem_of_tendsto
      (((ContinuousLinearMap.apply ℂ K (V ξ)).continuous.continuousAt.tendsto.comp hlim).congr
        fun m ↦ congrFun (congrArg DFunLike.coe (ha m).symm) (V ξ))
      (Eventually.of_forall fun m ↦ Submodule.le_topologicalClosure _
        (Submodule.subset_span ⟨a m, ξ, rfl⟩))
  rw [isStarCyclicFor_iff, hcl, Submodule.dense_iff_topologicalClosure_eq_top]
/-- When $C^*(\mathbf{W}) = \mathcal{S}$ and $V$ is a co-invariant isometry for $\pi(\mathbf{W})$,
$*$-cyclicity of $V\mathcal{H}$ for $\pi(\mathbf{W})$ is equivalent to
$\overline{\mathrm{span}}\{\pi(W_\alpha) V h : \alpha \in \mathbb{F}_n^+,\, h \in \mathcal{H}\} =
\mathcal{K}$. -/
theorem isStarCyclicFor_iff_wordSpan_eq_top (hconv : DefectNormConverges b hb)
    (hratio : ∀ i : Fin n, RatioDiffTendstoZero b i)
    (π : modelCStarAlg b hb →⋆ₐ[ℂ] (K →L[ℂ] K)) {T : Fin n → (H →L[ℂ] H)} (V : H →L[ℂ] K)
    (hV : ∀ i : Fin n, V ∘L (T i)† = (repTuple π i)† ∘L V) :
    IsStarCyclicFor (Set.range (repTuple π)) (LinearMap.range V.toLinearMap) ↔
      (Submodule.span ℂ {z : K | ∃ (α : FreeMonoid (Fin n)) (ξ : H),
        wordOp (repTuple π) α (V ξ) = z}).topologicalClosure = ⊤ := by
  rw [isStarCyclicFor_repTuple_iff, Submodule.dense_iff_topologicalClosure_eq_top]
  let M₂ := Submodule.span ℂ {z : K | ∃ (a : modelCStarAlg b hb) (ξ : H), π a (V ξ) = z}
  let M₃ := Submodule.span ℂ {z : K | ∃ (α : FreeMonoid (Fin n)) (ξ : H),
    wordOp (repTuple π) α (V ξ) = z}
  suffices hEq : M₂.topologicalClosure = M₃.topologicalClosure by rw [hEq]
  refine le_antisymm (Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      (Submodule.isClosed_topologicalClosure _))
    (Submodule.topologicalClosure_mono (Submodule.span_mono fun _ ⟨α, ξ, hα⟩ ↦
      ⟨wWord' b hb α, ξ, (wordOp_repTuple π α).symm ▸ hα⟩))
  rintro _ ⟨a, ξ, rfl⟩
  have haS : (a : FullFockSpace n →L[ℂ] FullFockSpace n) ∈ wordStarSpan b hb :=
    (Set.ext_iff.mp (theorem_modelCStarAlg_eq_wordStarSpan b hb hconv hratio) a.1).mp a.2
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp
    ((Set.ext_iff.mp (congrArg SetLike.coe (wordStarSpan_def b hb)) a.1).mp haS)
  have hmem : ∀ X ∈ Submodule.span ℂ {X : FullFockSpace n →L[ℂ] FullFockSpace n |
      ∃ α β : FreeMonoid (Fin n),
        X = wordOp (weightedLeftCreation b hb) α * (wordOp (weightedLeftCreation b hb) β)†},
      ∃ y : modelCStarAlg b hb, (y : FullFockSpace n →L[ℂ] FullFockSpace n) = X ∧
        π y (V ξ) ∈ M₃ := fun X hX ↦ by
    refine Submodule.span_induction ?_ ⟨0, rfl, by simp⟩ ?_ ?_ hX
    · rintro _ ⟨α, β, rfl⟩; refine ⟨wWord' b hb α * star (wWord' b hb β), rfl, ?_⟩
      rw [map_mul, map_star, mul_apply_eq_comp, ← wordOp_repTuple, ← wordOp_repTuple,
        star_eq_adjoint, ← comp_apply (f := V) (g := (wordOp (repTuple π) β)†),
        ← wordOp_adjoint_intertwine_of_isometry V hV β, comp_apply]
      exact Submodule.subset_span ⟨α, (wordOp T β).adjoint ξ, rfl⟩
    · rintro _ _ _ _ ⟨y₁, rfl, h₁⟩ ⟨y₂, rfl, h₂⟩
      exact ⟨y₁ + y₂, rfl, by rw [map_add, add_apply]; exact add_mem h₁ h₂⟩
    · rintro c _ _ ⟨y, rfl, hy⟩
      exact ⟨c • y, rfl, by rw [map_smul, smul_apply]; exact Submodule.smul_mem _ c hy⟩
  choose y hyEq hyM using fun m ↦ hmem (u m) (hu m)
  exact (Submodule.isClosed_topologicalClosure M₃).mem_of_tendsto
    (((ContinuousLinearMap.apply ℂ K (V ξ)).continuous.continuousAt.tendsto.comp
      ((NonUnitalStarAlgHom.toContinuousLinearMap
        π.toNonUnitalStarAlgHom).continuous.continuousAt.tendsto.comp
          (tendsto_subtype_rng.mpr (hlim.congr fun m ↦ (hyEq m).symm)))))
    (Eventually.of_forall fun m ↦ Submodule.le_topologicalClosure _ (hyM m))
/-- Arveson extension of $\Psi_T$ (Theorem 4.1) to a unital completely positive map
$\Phi_T : C^*(\mathbf{W}) \to B(\mathcal{H})$ satisfying
$\Phi_T(W_\alpha W_\beta^*) = T_\alpha T_\beta^*$. -/
theorem exists_cp_extension_modelCStarAlg {T : Fin n → (H →L[ℂ] H)}
    (hT : T ∈ closure {S : Fin n → (H →L[ℂ] H) | IsPureTuple b S}) :
    ∃ Φ : modelCStarAlg b hb →CP (H →L[ℂ] H),
      Φ 1 = 1 ∧
      ∀ α β : FreeMonoid (Fin n),
        Φ (⟨wordOp (weightedLeftCreation b hb) α, wordOp_mem_modelCStarAlg b hb α⟩ *
            star ⟨wordOp (weightedLeftCreation b hb) β, wordOp_mem_modelCStarAlg b hb β⟩) =
          wordOp T α * (wordOp T β)† := by
  obtain ⟨Ψ, ⟨hΨ_gen, hΨ1, _, hΨ_cp⟩, -⟩ := theorem_pure_ucp_map hb hT
  let S : Submodule ℂ (modelCStarAlg b hb) :=
    (wordStarSpan b hb).comap (modelCStarAlg b hb).subtype.toLinearMap
  let φ : S →ₗ[ℂ] (H →L[ℂ] H) :=
    { toFun := fun x ↦ Ψ ⟨x.1.1, x.2⟩, map_add' := fun x y ↦ Ψ.map_add ⟨x.1.1, x.2⟩ ⟨y.1.1, y.2⟩,
      map_smul' := fun c x ↦ Ψ.map_smul c ⟨x.1.1, x.2⟩ }
  obtain ⟨Φ, hΦ⟩ := Submodule.exists_cp_extension_hilbert S
    ⟨one_mem_wordStarSpan b hb, fun _ hx ↦ star_mem_wordStarSpan b hb hx⟩ φ fun k M hM ↦
    hΨ_cp k (M.map fun x : S ↦ (⟨x.1.1, x.2⟩ : wordStarSpan b hb)) <| by
      rw [show (M.map fun x : S ↦ (⟨x.1.1, x.2⟩ : wordStarSpan b hb)).map
          (wordStarSpan b hb).subtype = (M.map S.subtype).map (modelCStarAlg b hb).subtype from
        CStarMatrix.ext fun _ _ ↦ rfl]
      exact map_nonneg (CStarMatrix.mapₙₐ (modelCStarAlg b hb).subtype.toNonUnitalStarAlgHom) hM
  exact ⟨Φ, (hΦ ⟨1, one_mem_wordStarSpan b hb⟩).trans hΨ1, fun α β ↦
    (hΦ ⟨wWord' b hb α * star (wWord' b hb β),
      wordOp_mul_adjoint_mem_wordStarSpan b hb α β⟩).trans (hΨ_gen α β)⟩
/-! ### Theorem 4.3 and Corollary 4.4 -/
private theorem vacProj_mul_eq_rankOne (X : FullFockSpace n →L[ℂ] FullFockSpace n) :
    vacProj n * X = rankOne ℂ (fockVac n) (X.adjoint (fockVac n)) := by
  ext1 u; rw [mul_apply_eq_comp, vacProj_def, rankOne_apply, rankOne_apply, adjoint_inner_left]
private theorem hasSum_vacProj_mul_fock (a : modelCStarAlg b hb)
    (hconv : DefectNormConverges b hb) :
    HasSum (fun β : FreeMonoid (Fin n) ↦
      ((starRingEnd ℂ ((fockHilbertBasis n).repr
          ((a : FullFockSpace n →L[ℂ] FullFockSpace n).adjoint (fockVac n)) β)) *
        (Real.sqrt (b β) : ℂ)) • (pVac' hconv * star (wWord' b hb β)))
      (pVac' hconv * a) := by
  let w : FullFockSpace n := (a : FullFockSpace n →L[ℂ] FullFockSpace n).adjoint (fockVac n)
  let L : FullFockSpace n →L[ℝ] (FullFockSpace n →L[ℂ] FullFockSpace n) := LinearMap.mkContinuous
    { toFun := fun u ↦ rankOne ℂ (fockVac n) u
      map_add' := fun u v ↦ by ext1 x; simp [rankOne_apply]
      map_smul' := fun c u ↦ by
        ext1 x; simp only [RingHom.id_apply, smul_apply, rankOne_apply]
        have hsm : ∀ v : FullFockSpace n, c • v = (c : ℂ) • v := fun v ↦ by
          rw [← one_smul ℂ v, ← smul_assoc, Complex.real_smul, mul_one, one_smul]
        rw [hsm u, inner_smul_left, Complex.conj_ofReal, mul_smul, ← hsm] } 1 fun u ↦ by
      rw [one_mul, ContinuousLinearMap.opNorm_le_iff (norm_nonneg u)]; intro x
      rw [LinearMap.coe_mk, AddHom.coe_mk, rankOne_apply, norm_smul, fockVac_def,
        norm_fockBasisVec n 1, mul_one]
      exact (norm_inner_le_norm u x).trans (by rw [mul_comm])
  have hhas : HasSum (fun β ↦ L (((fockHilbertBasis n).repr w β) • fockBasisVec n β)) (L w) :=
    (L.continuous.continuousAt.tendsto.comp ((fockHilbertBasis n).hasSum_repr w)).congr
      fun s ↦ by simp only [Function.comp_apply, map_sum, fockHilbertBasis_apply]
  let g : FreeMonoid (Fin n) → modelCStarAlg b hb := fun β ↦
    ((starRingEnd ℂ ((fockHilbertBasis n).repr w β)) * (Real.sqrt (b β) : ℂ)) •
      (pVac' hconv * star (wWord' b hb β))
  refine tendsto_subtype_rng.mpr ?_
  change Tendsto (fun s : Finset (FreeMonoid (Fin n)) ↦
    ((∑ β ∈ s, g β : modelCStarAlg b hb) : FullFockSpace n →L[ℂ] FullFockSpace n))
      atTop (𝓝 (vacProj n * a.1))
  rw [vacProj_mul_eq_rankOne]; refine hhas.congr fun s ↦ ?_
  rw [show (∑ β ∈ s, g β).1 = ∑ β ∈ s, (g β).1 from map_sum (modelCStarAlg b hb).subtype g s]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  have hrk := rankOne_fockBasisVec_eq b hb 1 β; rw [hb.one, one_mul, wordOp_one, one_mul] at hrk
  ext1 x; have hrkx := DFunLike.congr_fun hrk x
  rw [rankOne_apply, ← fockVac_def, smul_apply] at hrkx
  change ⟪((fockHilbertBasis n).repr w β) • fockBasisVec n β, x⟫_ℂ • fockVac n = _
  rw [inner_smul_left, mul_smul, hrkx, smul_smul]; rfl
private theorem norm_sqrt_apply_sq' {A : H →L[ℂ] H} (hA : 0 ≤ A) (x : H) :
    ‖CFC.sqrt A x‖ ^ 2 = RCLike.re ⟪x, A x⟫_ℂ := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), ← adjoint_inner_right,
    isSelfAdjoint_iff'.mp (nonneg_iff_isPositive.mp (CFC.sqrt_nonneg A)).isSelfAdjoint,
    ← mul_apply_eq_comp, CFC.sqrt_mul_sqrt_self A hA]
private theorem denseRange_sqrt_defectOp {T : Fin n → (H →L[ℂ] H)} (hT : InNoncommDomain b T) :
    have := (isClosed_defectSpace b T).completeSpace_coe
    DenseRange (fun h : H ↦ (⟨CFC.sqrt (defectOp b T) h, mem_defectSpace_sqrt hT h⟩ :
      defectSpace b T)) := by
  have := (isClosed_defectSpace b T).completeSpace_coe
  let R : Submodule ℂ (defectSpace b T) := LinearMap.range
    ((CFC.sqrt (defectOp b T)).codRestrict (defectSpace b T) (mem_defectSpace_sqrt hT)).toLinearMap
  change Dense (R : Set (defectSpace b T))
  rw [Submodule.dense_iff_topologicalClosure_eq_top, ← Submodule.orthogonal_eq_bot_iff, eq_bot_iff]
  intro d hd
  have h0 : ⟪CFC.sqrt (defectOp b T) (d : H), (d : H)⟫_ℂ = 0 :=
    hd ⟨CFC.sqrt (defectOp b T) (d : H), mem_defectSpace_sqrt hT (d : H)⟩
      (Submodule.le_topologicalClosure _ ⟨d.1, rfl⟩)
  have hq : CFC.sqrt (CFC.sqrt (defectOp b T)) (d : H) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp <|
    by rw [norm_sqrt_apply_sq' (CFC.sqrt_nonneg _) (d : H), ← inner_conj_symm, h0, map_zero,
      map_zero])
  have hsqrt_d : CFC.sqrt (defectOp b T) (d : H) = 0 := by
    rw [← CFC.sqrt_mul_sqrt_self (CFC.sqrt (defectOp b T)) (CFC.sqrt_nonneg _), mul_apply_eq_comp,
      hq, map_zero]
  have hΔd : defectOp b T (d : H) = 0 := by
    rw [← CFC.sqrt_mul_sqrt_self (defectOp b T) hT.defectOp_nonneg, mul_apply_eq_comp, hsqrt_d,
      map_zero]
  have hd_orth : (d : H) ∈ (defectSpace b T)ᗮ := fun u hu ↦
    inner_eq_zero_symm.mp ((Submodule.topologicalClosure_minimal _ (fun v hv ↦ by
      obtain ⟨y, rfl⟩ := hv; intro z hz; obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
      change ⟪c • (d : H), defectOp b T y⟫_ℂ = 0
      rw [inner_smul_left, ← adjoint_inner_left, isSelfAdjoint_iff'.mp hT.hasDefectOp.isSelfAdjoint,
        hΔd, inner_zero_left, mul_zero])
      (Submodule.span ℂ {(d : H)}).isClosed_orthogonal)
      ((Set.ext_iff.mp (congrArg SetLike.coe (defectSpace_def b T)) u).mp hu)
      (d : H) (Submodule.subset_span rfl))
  exact Subtype.ext (inner_self_eq_zero.mp (hd_orth d.1 d.2))
private theorem intertwine_star_of_rep_unitary {K₁ : Type u} {K₂ : Type v}
    [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁]
    [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]
    {π₁ : modelCStarAlg b hb →⋆ₐ[ℂ] (K₁ →L[ℂ] K₁)} {π₂ : modelCStarAlg b hb →⋆ₐ[ℂ] (K₂ →L[ℂ] K₂)}
    {T : Fin n → (H →L[ℂ] H)} (V₀ : H →ₗᵢ[ℂ] K₁) (U : K₁ ≃ₗᵢ[ℂ] K₂)
    (hV₀ : ∀ i : Fin n, V₀.toContinuousLinearMap ∘L (T i)† =
      (repTuple π₁ i)† ∘L V₀.toContinuousLinearMap)
    (hU : ∀ a : modelCStarAlg b hb, (U : K₁ →L[ℂ] K₂) ∘L π₁ a = π₂ a ∘L (U : K₁ →L[ℂ] K₂)) :
    ∀ i : Fin n, (U.toLinearIsometry.comp V₀).toContinuousLinearMap ∘L (T i)† =
      (repTuple π₂ i)† ∘L (U.toLinearIsometry.comp V₀).toContinuousLinearMap := fun i ↦ by
  ext1 ξ; have hi := DFunLike.congr_fun (hV₀ i) ξ
  have hu := DFunLike.congr_fun (hU (star (wWord' b hb (FreeMonoid.of i)))) (V₀ ξ)
  simp only [comp_apply, map_star, star_eq_adjoint, LinearIsometry.coe_toContinuousLinearMap]
    at hi hu ⊢
  change U (V₀ ((T i).adjoint ξ)) = (repTuple π₂ i).adjoint (U (V₀ ξ))
  rw [hi, ← wordOp_of (T := repTuple π₁), wordOp_repTuple, ← wordOp_of (T := repTuple π₂),
    wordOp_repTuple]; exact hu
private noncomputable def woldDefectRange_equiv_defectSpace {K₀ : Type u} [NormedAddCommGroup K₀]
    [InnerProductSpace ℂ K₀] [CompleteSpace K₀] (hconv : DefectNormConverges b hb)
    {T : Fin n → (H →L[ℂ] H)} (ρ : modelCStarAlg b hb →⋆ₐ[ℂ] (K₀ →L[ℂ] K₀)) (V₀ : H →ₗᵢ[ℂ] K₀)
    (hcoinv : ∀ i : Fin n,
      V₀.toContinuousLinearMap ∘L (T i)† = (repTuple ρ i)† ∘L V₀.toContinuousLinearMap)
    (hcyc : Dense (Submodule.span ℂ {z : K₀ | ∃ (a : modelCStarAlg b hb) (ξ : H), ρ a (V₀ ξ) = z} :
      Set K₀))
    (hΔT : HasDefectOp b T
      (V₀.toContinuousLinearMap† ∘L ρ (pVac' hconv) ∘L V₀.toContinuousLinearMap))
    (hInDom_T : InNoncommDomain b T) : woldDefectRange hconv ρ ≃ₗᵢ[ℂ] defectSpace b T := by
  have := (isClosed_defectSpace b T).completeSpace_coe
  have := (isClosed_woldDefectRange hconv ρ).completeSpace_coe
  let f : H →ₗ[ℂ] woldDefectRange hconv ρ :=
    ((ρ (pVac' hconv) ∘L V₀.toContinuousLinearMap).codRestrict (woldDefectRange hconv ρ)
      fun h ↦ (woldDefectRange_def hconv ρ).symm ▸ ⟨V₀ h, rfl⟩).toLinearMap
  let g : H →ₗ[ℂ] defectSpace b T :=
    ((CFC.sqrt (defectOp b T)).codRestrict (defectSpace b T)
      (mem_defectSpace_sqrt hInDom_T)).toLinearMap
  have hfg_norm : ∀ h : H, ‖g h‖ = ‖f h‖ := fun h ↦ by
    have hvac : (ρ (pVac' hconv)).adjoint (ρ (pVac' hconv) (V₀ h)) = ρ (pVac' hconv) (V₀ h) := by
      rw [← star_eq_adjoint, ← map_star, ← mul_apply_eq_comp, ← map_mul]; congr 2
      exact Subtype.ext (by
        change (vacProj n)† * vacProj n = vacProj n
        rw [isSelfAdjoint_iff'.mp (vacProj_selfAdjoint n), vacProj_mul_self n])
    have hsq : ‖g h‖ ^ 2 = ‖f h‖ ^ 2 := by
      change ‖CFC.sqrt (defectOp b T) h‖ ^ 2 = ‖ρ (pVac' hconv) (V₀ h)‖ ^ 2
      rw [norm_sqrt_apply_sq' hInDom_T.defectOp_nonneg h, defectOp_eq_of_hasDefectOp hΔT,
        norm_sq_eq_re_inner (𝕜 := ℂ), comp_apply, comp_apply]; congr 1
      rw [adjoint_inner_right, ← adjoint_inner_right (ρ (pVac' hconv)) (V₀ h), hvac]; rfl
    nlinarith [norm_nonneg (g h), norm_nonneg (f h)]
  have hf_dense : DenseRange f := by
    rw [DenseRange, ← LinearMap.coe_range, Submodule.dense_iff_topologicalClosure_eq_top,
      eq_top_iff]; rintro ⟨y, hy⟩ _
    obtain ⟨z, rfl⟩ : y ∈ LinearMap.range (ρ (pVac' hconv)).toLinearMap :=
      (woldDefectRange_def hconv ρ) ▸ hy
    let P : K₀ →L[ℂ] woldDefectRange hconv ρ :=
      (ρ (pVac' hconv)).codRestrict (woldDefectRange hconv ρ)
        fun w ↦ (woldDefectRange_def hconv ρ).symm ▸ ⟨w, rfl⟩
    have hP_idemp : ∀ w : K₀, P (ρ (pVac' hconv) w) = P w := fun w ↦ Subtype.ext <| by
      change (ρ (pVac' hconv) * ρ (pVac' hconv)) w = ρ (pVac' hconv) w
      rw [← map_mul, show pVac' hconv * pVac' hconv = pVac' hconv from
        Subtype.ext (vacProj_mul_self n)]
    have hP_gen : ∀ (a : modelCStarAlg b hb) (ξ : H),
        P (ρ a (V₀ ξ)) ∈ (LinearMap.range f).topologicalClosure := fun a ξ ↦ by
      let ψ : modelCStarAlg b hb →L[ℂ] woldDefectRange hconv ρ :=
        P.comp ((ContinuousLinearMap.apply ℂ K₀ (V₀ ξ)).comp
          (NonUnitalStarAlgHom.toContinuousLinearMap ρ.toNonUnitalStarAlgHom))
      have hlim := ψ.hasSum (hasSum_vacProj_mul_fock a hconv)
      rw [show ψ (pVac' hconv * a) = P (ρ a (V₀ ξ)) from by
        change P (ρ (pVac' hconv * a) (V₀ ξ)) = _; rw [map_mul, mul_apply_eq_comp, hP_idemp]]
        at hlim
      refine (Submodule.isClosed_topologicalClosure _).mem_of_tendsto hlim
        (Eventually.of_forall fun s ↦ sum_mem fun β _ ↦ ?_)
      rw [map_smul]; refine Submodule.smul_mem _ _ ?_
      have hβ := DFunLike.congr_fun
        (wordOp_adjoint_intertwine_of_isometry V₀.toContinuousLinearMap hcoinv β) ξ
      change P (ρ (pVac' hconv * star (wWord' b hb β)) (V₀ ξ)) ∈ _
      rw [map_mul, mul_apply_eq_comp, hP_idemp, map_star, star_eq_adjoint, ← wordOp_repTuple,
        show (wordOp (repTuple ρ) β).adjoint (V₀ ξ) = V₀ ((wordOp T β).adjoint ξ) from hβ.symm]
      exact Submodule.le_topologicalClosure _ ⟨(wordOp T β).adjoint ξ, rfl⟩
    have hP_sub : ∀ w ∈ Submodule.span ℂ {z : K₀ | ∃ (a : modelCStarAlg b hb) (ξ : H),
        ρ a (V₀ ξ) = z}, P w ∈ (LinearMap.range f).topologicalClosure := fun w hw ↦
      Submodule.span_induction (by rintro _ ⟨a, ξ, rfl⟩; exact hP_gen a ξ)
        (map_zero P ▸ zero_mem _) (fun _ _ _ _ hx hy ↦ map_add P _ _ ▸ add_mem hx hy)
        (fun c _ _ hx ↦ map_smul P c _ ▸ Submodule.smul_mem _ c hx) hw
    obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp (hcyc z)
    exact (Submodule.isClosed_topologicalClosure _).mem_of_tendsto
      (P.continuous.continuousAt.tendsto.comp hlim)
      (Eventually.of_forall fun m ↦ hP_sub (u m) (hu m))
  exact (LinearEquiv.refl ℂ H).extendOfIsometry f g hf_dense (denseRange_sqrt_defectOp hInDom_T)
    hfg_norm
private theorem congrIsometry_intertwine_modelTensorRep {D₁ D₂ : Type u}
    [NormedAddCommGroup D₁] [InnerProductSpace ℂ D₁]
    [NormedAddCommGroup D₂] [InnerProductSpace ℂ D₂]
    (U : D₁ ≃ₗᵢ[ℂ] D₂) (a : modelCStarAlg b hb) :
    (congrIsometry (.refl ℂ (FullFockSpace n)) U : _ →L[ℂ] _) ∘L modelTensorRep b hb D₁ a =
      modelTensorRep b hb D₂ a ∘L (congrIsometry (.refl ℂ (FullFockSpace n)) U : _ →L[ℂ] _) := by
  rw [modelTensorRep_apply, modelTensorRep_apply]; exact hom_ext fun _ _ ↦ by simp
omit [CompleteSpace H] in
private theorem isStarCyclicFor_of_unitary_conj {K₁ K₂ : Type u}
    [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁]
    [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]
    {ρ₁ : modelCStarAlg b hb →⋆ₐ[ℂ] (K₁ →L[ℂ] K₁)}
    {ρ₂ : modelCStarAlg b hb →⋆ₐ[ℂ] (K₂ →L[ℂ] K₂)}
    (V₀ : H →ₗᵢ[ℂ] K₁) (U : K₁ ≃ₗᵢ[ℂ] K₂)
    (hU : ∀ a : modelCStarAlg b hb, (U : K₁ →L[ℂ] K₂) ∘L ρ₁ a = ρ₂ a ∘L (U : K₁ →L[ℂ] K₂))
    (hcyc : Dense (Submodule.span ℂ {z : K₁ | ∃ (a : modelCStarAlg b hb) (ξ : H),
      ρ₁ a (V₀ ξ) = z} : Set K₁)) :
    IsStarCyclicFor (Set.range (repTuple ρ₂))
      (LinearMap.range (U.toLinearIsometry.comp V₀).toLinearMap) := by
  change IsStarCyclicFor (Set.range (repTuple ρ₂))
    (LinearMap.range (U.toLinearIsometry.comp V₀).toContinuousLinearMap.toLinearMap)
  rw [isStarCyclicFor_repTuple_iff]; intro z
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp (hcyc (U.symm z))
  have hU_mem : ∀ w ∈ Submodule.span ℂ {y : K₁ | ∃ (a : modelCStarAlg b hb) (ξ : H),
      ρ₁ a (V₀ ξ) = y}, U w ∈ Submodule.span ℂ {y : K₂ | ∃ (a : modelCStarAlg b hb) (ξ : H),
        ρ₂ a ((U.toLinearIsometry.comp V₀) ξ) = y} := fun w hw ↦
    Submodule.span_induction
      (fun _ ⟨a, ξ, ha⟩ ↦ Submodule.subset_span
        ⟨a, ξ, ha ▸ (DFunLike.congr_fun (hU a) (V₀ ξ)).symm⟩)
      (map_zero U ▸ zero_mem _) (fun _ _ _ _ hx hy ↦ map_add U _ _ ▸ add_mem hx hy)
      (fun c _ _ hx ↦ map_smul U c _ ▸ Submodule.smul_mem _ c hx) hw
  exact mem_closure_iff_seq_limit.mpr ⟨U ∘ u, fun m ↦ hU_mem (u m) (hu m),
    by simpa only [U.apply_symm_apply] using U.continuous.continuousAt.tendsto.comp hlim⟩
private theorem wold_shift_cuntz_unitary {K₀ : Type u} [NormedAddCommGroup K₀]
    [InnerProductSpace ℂ K₀] [CompleteSpace K₀] (hconv : DefectNormConverges b hb)
    (ρ : modelCStarAlg b hb →⋆ₐ[ℂ] (K₀ →L[ℂ] K₀)) :
    have := (isClosed_woldCuntzSubspace hconv ρ).completeSpace_coe
    have := (isClosed_woldDefectRange hconv ρ).completeSpace_coe
    ∃ U : K₀ ≃ₗᵢ[ℂ] WithLp 2 (HilbertTensor ℂ (FullFockSpace n) (woldDefectRange hconv ρ) ×
        woldCuntzSubspace hconv ρ),
      ∀ a : modelCStarAlg b hb, (U : _ →L[ℂ] _) ∘L ρ a =
        directSumRep (modelTensorRep b hb (woldDefectRange hconv ρ)) (woldCuntzRep hconv ρ) a ∘L
          (U : _ →L[ℂ] _) := by
  have := (isClosed_woldShiftSubspace hconv ρ).completeSpace_coe
  have := (isClosed_woldCuntzSubspace hconv ρ).completeSpace_coe
  have := (isClosed_woldDefectRange hconv ρ).completeSpace_coe
  let eS := orthogonalDirectSumEquiv (woldShiftSubspace hconv ρ)
  refine ⟨eS.trans ((woldShiftEquiv hconv ρ).symm.withLpProdCongr 2 (.refl ℂ _)), fun a ↦ ?_⟩
  ext1 x
  change ((woldShiftEquiv hconv ρ).symm.withLpProdCongr 2 (.refl ℂ _)) (eS (ρ a x)) =
    directSumRep (modelTensorRep b hb _) (woldCuntzRep hconv ρ) a
      (((woldShiftEquiv hconv ρ).symm.withLpProdCongr 2 (.refl ℂ _)) (eS x))
  rw [show eS (ρ a x) = directSumRep (woldShiftRep hconv ρ) (woldCuntzRep hconv ρ) a (eS x) from
    DFunLike.congr_fun ((theorem_wold_decomposition hconv ρ).1 a) x,
    directSumRep_apply, directSumRep_apply, directSumOp_apply, directSumOp_apply]
  refine withLpProd_ext' ?_ rfl
  apply (woldShiftEquiv hconv ρ).injective
  change woldShiftEquiv hconv ρ
    ((woldShiftEquiv hconv ρ).symm (woldShiftRep hconv ρ a (eS x).fst)) =
    woldShiftEquiv hconv ρ (modelTensorRep b hb _ a ((woldShiftEquiv hconv ρ).symm (eS x).fst))
  rw [LinearIsometryEquiv.apply_symm_apply, modelTensorRep_apply]
  have hw := DFunLike.congr_fun (woldShiftEquiv_intertwines hconv ρ a)
    ((woldShiftEquiv hconv ρ).symm (eS x).fst)
  change woldShiftEquiv hconv ρ (mapL _ _ _) =
    woldShiftRep hconv ρ a (woldShiftEquiv hconv ρ ((woldShiftEquiv hconv ρ).symm (eS x).fst)) at hw
  rw [LinearIsometryEquiv.apply_symm_apply] at hw; exact hw.symm
private theorem wold_dilation_of_rep {K₀ : Type u} [NormedAddCommGroup K₀]
    [InnerProductSpace ℂ K₀] [CompleteSpace K₀] (hadm : IsAdmissible b)
    (hconv : DefectNormConverges b hb) {T : Fin n → (H →L[ℂ] H)}
    (ρ : modelCStarAlg b hb →⋆ₐ[ℂ] (K₀ →L[ℂ] K₀)) (V₀ : H →ₗᵢ[ℂ] K₀)
    (hcoinv : ∀ i : Fin n,
      V₀.toContinuousLinearMap ∘L (T i)† = (repTuple ρ i)† ∘L V₀.toContinuousLinearMap)
    (hcyc : Dense (Submodule.span ℂ {z : K₀ | ∃ (a : modelCStarAlg b hb) (ξ : H), ρ a (V₀ ξ) = z} :
      Set K₀)) :
    have := (isClosed_defectSpace b T).completeSpace_coe
    InNoncommDomain b T ∧
    ∃ (K_π : Type u) (_ : NormedAddCommGroup K_π) (_ : InnerProductSpace ℂ K_π)
      (_ : CompleteSpace K_π) (π : modelCStarAlg b hb →⋆ₐ[ℂ] (K_π →L[ℂ] K_π))
      (V : H →ₗᵢ[ℂ] WithLp 2 (HilbertTensor ℂ (FullFockSpace n) (defectSpace b T) × K_π)),
      IsCuntzRep π ∧
      (∀ a : modelCStarAlg b hb,
        IsCompactOperator (a : FullFockSpace n →L[ℂ] FullFockSpace n) → π a = 0) ∧
      (∀ i : Fin n, V.toContinuousLinearMap ∘L (T i)† =
        (directSumTuple (tensorModel b hb (defectSpace b T)) (repTuple π) i)† ∘L
          V.toContinuousLinearMap) ∧
      IsJointCoinvariant (directSumTuple (tensorModel b hb (defectSpace b T)) (repTuple π))
        (LinearMap.range V.toLinearMap) ∧
      IsStarCyclicFor (Set.range (directSumTuple (tensorModel b hb (defectSpace b T)) (repTuple π)))
        (LinearMap.range V.toLinearMap) := by
  have := (isClosed_defectSpace b T).completeSpace_coe; dsimp only
  have := (isClosed_woldCuntzSubspace hconv ρ).completeSpace_coe
  have := (isClosed_woldDefectRange hconv ρ).completeSpace_coe
  have hΔT := hasDefectOp_of_isometry_intertwine'
    (hasDefectOp_repTuple_of_defectNormConverges hconv ρ) V₀ hcoinv
  obtain ⟨U_dec, hU_dec⟩ := wold_shift_cuntz_unitary hconv ρ
  let ρ_dec := directSumRep (modelTensorRep b hb (woldDefectRange hconv ρ)) (woldCuntzRep hconv ρ)
  have hInDom_dec : InNoncommDomain b (repTuple ρ_dec) := by
    rw [repTuple_directSumRep, repTuple_modelTensorRep]
    exact inNoncommDomain_directSumTuple (inNoncommDomain_tensorModel b hb _ hadm)
      ((isCuntzTuple_iff b _).mp (isCuntzTuple_repTuple_of_isCuntzRep
        (isCuntzRep_woldCuntzRep hconv ρ))).1
  have hInDom_T : InNoncommDomain b T := inNoncommDomain_of_isometry_intertwine' hInDom_dec
    (U_dec.toLinearIsometry.comp V₀) (intertwine_star_of_rep_unitary V₀ U_dec hcoinv hU_dec)
  obtain ⟨Λ⟩ : Nonempty (woldDefectRange hconv ρ ≃ₗᵢ[ℂ] defectSpace b T) :=
    ⟨woldDefectRange_equiv_defectSpace hconv ρ V₀ hcoinv hcyc hΔT hInDom_T⟩
  let U_fin := U_dec.trans ((congrIsometry (.refl ℂ (FullFockSpace n)) Λ).withLpProdCongr 2
    (.refl ℂ _))
  let ρ_fin := directSumRep (modelTensorRep b hb (defectSpace b T)) (woldCuntzRep hconv ρ)
  have hU_fin : ∀ a : modelCStarAlg b hb,
      (U_fin : _ →L[ℂ] _) ∘L ρ a = ρ_fin a ∘L (U_fin : _ →L[ℂ] _) := fun a ↦ by
    ext1 x
    change ((congrIsometry (.refl ℂ (FullFockSpace n)) Λ).withLpProdCongr 2 (.refl ℂ _))
        (U_dec (ρ a x)) =
      ρ_fin a (((congrIsometry (.refl ℂ (FullFockSpace n)) Λ).withLpProdCongr 2 (.refl ℂ _))
        (U_dec x))
    rw [show U_dec (ρ a x) = ρ_dec a (U_dec x) from DFunLike.congr_fun (hU_dec a) x,
      directSumRep_apply, directSumRep_apply, directSumOp_apply, directSumOp_apply]
    exact withLpProd_ext'
      (DFunLike.congr_fun (congrIsometry_intertwine_modelTensorRep Λ a) (U_dec x).fst) rfl
  let V := U_fin.toLinearIsometry.comp V₀
  have hV_inter : ∀ i : Fin n, V.toContinuousLinearMap ∘L (T i)† =
      (directSumTuple (tensorModel b hb (defectSpace b T)) (repTuple (woldCuntzRep hconv ρ)) i)† ∘L
        V.toContinuousLinearMap := by
    simpa only [ρ_fin, repTuple_directSumRep, repTuple_modelTensorRep] using
      intertwine_star_of_rep_unitary V₀ U_fin hcoinv hU_fin
  have hV_cyc : IsStarCyclicFor (Set.range (directSumTuple (tensorModel b hb (defectSpace b T))
      (repTuple (woldCuntzRep hconv ρ)))) (LinearMap.range V.toLinearMap) := by
    simpa only [ρ_fin, repTuple_directSumRep, repTuple_modelTensorRep] using
      isStarCyclicFor_of_unitary_conj V₀ U_fin hU_fin hcyc
  exact ⟨hInDom_T, woldCuntzSubspace hconv ρ, inferInstance, inferInstance, inferInstance,
    woldCuntzRep hconv ρ, V, isCuntzRep_woldCuntzRep hconv ρ, woldCuntzRep_compact_eq_zero hconv ρ,
    hV_inter, isJointCoinvariant_range_of_isometry_intertwine V hV_inter, hV_cyc⟩
/-- Theorem 4.3: For admissible $g$ with norm-convergent defect series for
$\mathbf{W}$ and $T \in \overline{\mathcal{D}_{g^{-1}}^{\mathrm{pure}}(\mathcal{H})}$, we have
$T \in \mathcal{D}_{g^{-1}}(\mathcal{H})$ and there exist a Hilbert space $\mathcal{K}_\pi$ (in the
same universe as $\mathcal{H}$), a unital Cuntz-type $*$-representation
$\pi : C^*(\mathbf{W}) \to B(\mathcal{K}_\pi)$ annihilating all compact operators in
$C^*(\mathbf{W})$, and an isometry
$V : \mathcal{H} \to (F^2(H_n) \widehat{\otimes} \mathcal{D}_T) \oplus \mathcal{K}_\pi$ with
jointly co-invariant $*$-cyclic range satisfying
$V T_i^* = ((W_i^* \otimes I_{\mathcal{D}_T}) \oplus \pi(W_i)^*) V$ for all $i$. -/
theorem theorem_dilation (hadm : IsAdmissible b) (hconv : DefectNormConverges b hb)
    {T : Fin n → (H →L[ℂ] H)}
    (hT : T ∈ closure {S : Fin n → (H →L[ℂ] H) | IsPureTuple b S}) :
    have := (isClosed_defectSpace b T).completeSpace_coe
    InNoncommDomain b T ∧
    ∃ (K_π : Type u) (_ : NormedAddCommGroup K_π) (_ : InnerProductSpace ℂ K_π)
      (_ : CompleteSpace K_π) (π : modelCStarAlg b hb →⋆ₐ[ℂ] (K_π →L[ℂ] K_π))
      (V : H →ₗᵢ[ℂ] WithLp 2 (HilbertTensor ℂ (FullFockSpace n) (defectSpace b T) × K_π)),
      IsCuntzRep π ∧
      (∀ a : modelCStarAlg b hb,
        IsCompactOperator (a : FullFockSpace n →L[ℂ] FullFockSpace n) → π a = 0) ∧
      (∀ i : Fin n, V.toContinuousLinearMap ∘L (T i)† =
        (directSumTuple (tensorModel b hb (defectSpace b T)) (repTuple π) i)† ∘L
          V.toContinuousLinearMap) ∧
      IsJointCoinvariant (directSumTuple (tensorModel b hb (defectSpace b T)) (repTuple π))
        (LinearMap.range V.toLinearMap) ∧
      IsStarCyclicFor (Set.range (directSumTuple (tensorModel b hb (defectSpace b T)) (repTuple π)))
        (LinearMap.range V.toLinearMap) := by
  obtain ⟨Φ, hΦ1, hΦ_gen⟩ := exists_cp_extension_modelCStarAlg (hb := hb) hT
  generalize hD : Φ.stinespringDilation = D
  have hD_min : D.IsMinimal := hD ▸ Φ.isMinimal_stinespringDilation; clear hD
  let V₀ : H →ₗᵢ[ℂ] D.Space :=
    { toLinearMap := D.op.toLinearMap,
      norm_map' := fun h ↦ by
        simpa [dist_zero_right] using (D.isometry_op_iff.mpr hΦ1).dist_eq h 0 }
  have hΦ_star : ∀ α : FreeMonoid (Fin n),
      Φ.toLinearMap (star (wWord' b hb α)) = (wordOp T α)† := fun α ↦ by
    have h := hΦ_gen 1 α
    change Φ (wWord' b hb 1 * star (wWord' b hb α)) = wordOp T 1 * (wordOp T α)† at h
    rwa [show wWord' b hb 1 = 1 from Subtype.ext (wordOp_one _), one_mul, wordOp_one, one_mul] at h
  have hD_coinv : ∀ i : Fin n,
      V₀.toContinuousLinearMap ∘L (T i)† = (repTuple D.rep i)† ∘L V₀.toContinuousLinearMap :=
    fun i ↦ by
      have hmul : Φ.toLinearMap (star (star (wWord' b hb (FreeMonoid.of i))) *
          star (wWord' b hb (FreeMonoid.of i))) =
          star (Φ.toLinearMap (star (wWord' b hb (FreeMonoid.of i)))) *
          Φ.toLinearMap (star (wWord' b hb (FreeMonoid.of i))) := by
        change Φ (star (star (wWord' b hb (FreeMonoid.of i))) *
          star (wWord' b hb (FreeMonoid.of i))) = _
        rw [star_star, hΦ_gen _ _, hΦ_star _, star_eq_adjoint, adjoint_adjoint]
      have h1 : D.rep (star (wWord' b hb (FreeMonoid.of i))) = (repTuple D.rep i).adjoint :=
        (D.rep.map_star' _).trans ((ContinuousLinearMap.star_eq_adjoint _).trans
          (congrArg adjoint ((wordOp_repTuple D.rep (FreeMonoid.of i)).symm.trans
            (wordOp_of (repTuple D.rep) i))))
      ext1 ξ
      have h0 := ((D.map_star_mul_self_eq_iff_forall_rep_op_eq hΦ1
        (star (wWord' b hb (FreeMonoid.of i)))).mp hmul ξ).trans
        (congrArg (fun X : H →L[ℂ] H ↦ D.op (X ξ)) (hΦ_star (FreeMonoid.of i)))
      have h2 : D.op ((wordOp T (FreeMonoid.of i)).adjoint ξ) = D.op ((T i).adjoint ξ) :=
        congrArg (fun X : H →L[ℂ] H ↦ D.op (X.adjoint ξ)) (wordOp_of T i)
      exact ((DFunLike.congr_fun h1 (D.op ξ)).symm.trans (h0.trans h2)).symm
  exact wold_dilation_of_rep hadm hconv D.rep V₀ hD_coinv (D.isMinimal_iff.mp hD_min)
/-- Corollary 4.4: If $\mathcal{D}_{g^{-1}}(\mathcal{H})$ is radially pure and the defect series of
$\mathbf{W}$ converges in operator norm, then $T \in \mathcal{D}_{g^{-1}}(\mathcal{H})$ iff $T$
admits a co-invariant isometric dilation of the form
$(\mathbf{W} \otimes I_{\mathcal{D}}) \oplus \pi(\mathbf{W})$ where $\pi$ is a Cuntz-type
$*$-representation of $C^*(\mathbf{W})$. -/
theorem corollary_radiallyPureDomain_dilation_iff (hadm : IsAdmissible b)
    (hconv : DefectNormConverges b hb) (hrp : IsRadiallyPureDomain b H)
    (T : Fin n → (H →L[ℂ] H)) :
    InNoncommDomain b T ↔
      ∃ (D : Type u) (_ : NormedAddCommGroup D) (_ : InnerProductSpace ℂ D) (_ : CompleteSpace D)
        (K_π : Type u) (_ : NormedAddCommGroup K_π) (_ : InnerProductSpace ℂ K_π)
        (_ : CompleteSpace K_π) (π : modelCStarAlg b hb →⋆ₐ[ℂ] (K_π →L[ℂ] K_π))
        (V : H →ₗᵢ[ℂ] WithLp 2 (HilbertTensor ℂ (FullFockSpace n) D × K_π)),
        IsCuntzRep π ∧
        (∀ i : Fin n, V.toContinuousLinearMap ∘L (T i)† =
          (directSumTuple (tensorModel b hb D) (repTuple π) i)† ∘L V.toContinuousLinearMap) := by
  constructor
  · intro hT; have := (isClosed_defectSpace b T).completeSpace_coe
    obtain ⟨_, K_π, _, _, _, π, V, hCuntz, _, hInter, _, _⟩ := theorem_dilation hadm hconv
      (mem_closure_pure_of_isRadiallyPureTuple ((isRadiallyPureDomain_iff b H).mp hrp T hT))
    exact ⟨defectSpace b T, inferInstance, inferInstance, inferInstance,
      K_π, inferInstance, inferInstance, inferInstance, π, V, hCuntz, hInter⟩
  · rintro ⟨D, _, _, _, K_π, _, _, _, π, V, hCuntz, hInter⟩
    exact inNoncommDomain_of_isometry_intertwine'
      (inNoncommDomain_directSumTuple (inNoncommDomain_tensorModel b hb D hadm)
        ((isCuntzTuple_iff b _).mp (isCuntzTuple_repTuple_of_isCuntzRep hCuntz)).1) V hInter
end ArvesonAndCyclicity
/-! ### Corollary 4.5, Remark 4.6, and Corollary 4.7 -/
section UniquenessAndSpecialCases
variable {n : ℕ} {b : FreeMonoid (Fin n) → ℝ} {hb : HasPositiveBoundedWeights b}
private noncomputable def withLpInl (E F : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] : E →L[ℂ] WithLp 2 (E × F) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ WithLp.toLp 2 (x, 0),
      map_add' := fun _ _ ↦ withLpProd_ext' rfl (by simp),
      map_smul' := fun _ _ ↦ withLpProd_ext' rfl (by simp) } 1 fun x ↦ by
    change ‖WithLp.toLp 2 (x, (0 : F))‖ ≤ 1 * ‖x‖; rw [one_mul, norm_withLp_inl_zero]
private noncomputable def withLpSnd (E F : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] : WithLp 2 (E × F) →L[ℂ] F :=
  LinearMap.mkContinuous
    { toFun := fun z ↦ z.snd, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } 1 fun z ↦ by
    change ‖z.snd‖ ≤ 1 * ‖z‖; rw [one_mul]
    have hsq : ‖z.snd‖ ^ 2 ≤ ‖z‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]; linarith [sq_nonneg ‖z.fst‖]
    nlinarith [norm_nonneg z.snd, norm_nonneg z]
private noncomputable def compressCLM {H : Type w} {K : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (ρ : modelCStarAlg b hb →⋆ₐ[ℂ] (K →L[ℂ] K)) (V : H →ₗᵢ[ℂ] K) :
    modelCStarAlg b hb →L[ℂ] (H →L[ℂ] H) :=
  let ρL := NonUnitalStarAlgHom.toContinuousLinearMap ρ.toNonUnitalStarAlgHom
  LinearMap.mkContinuous
    { toFun := fun a ↦ V.toContinuousLinearMap† ∘L ρ a ∘L V.toContinuousLinearMap,
      map_add' := fun _ _ ↦ by rw [map_add, add_comp, comp_add],
      map_smul' := fun _ _ ↦ by rw [map_smul, smul_comp, comp_smul]; rfl } ‖ρL‖ fun a ↦ by
    change ‖V.toContinuousLinearMap† ∘L ρ a ∘L V.toContinuousLinearMap‖ ≤ ‖ρL‖ * ‖a‖
    have h1 : ‖V.toContinuousLinearMap†‖ ≤ 1 := by
      rw [adjoint.norm_map]; exact V.norm_toContinuousLinearMap_le
    have h2 := (opNorm_comp_le (V.toContinuousLinearMap†) (ρ a ∘L V.toContinuousLinearMap)).trans
      (mul_le_mul h1 ((opNorm_comp_le _ _).trans (mul_le_mul (ρL.le_opNorm a)
        V.norm_toContinuousLinearMap_le (norm_nonneg _)
        (mul_nonneg (norm_nonneg ρL) (norm_nonneg a)))) (norm_nonneg _) zero_le_one)
    linarith
private theorem adjoint_intertwine_of_unitary {H : Type u} {H' : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
    (U : H ≃ₗᵢ[ℂ] H') {A : H →L[ℂ] H} {B : H' →L[ℂ] H'}
    (h : (U : H →L[ℂ] H') ∘L A = B ∘L (U : H →L[ℂ] H')) :
    (U : H →L[ℂ] H') ∘L A† = B† ∘L (U : H →L[ℂ] H') := by
  have h' := congrArg adjoint h; simp only [adjoint_comp, LinearIsometryEquiv.adjoint_eq_symm] at h'
  ext1 x; have hx := congrArg U (DFunLike.congr_fun h' (U x))
  change U (A.adjoint (U.symm (U x))) = U (U.symm (B.adjoint (U x))) at hx
  rw [U.symm_apply_apply, U.apply_symm_apply] at hx; exact hx
private theorem areDisjointReps_modelTensorRep_of_isCuntzRep {D : Type u} {K : Type v}
    [NormedAddCommGroup D] [InnerProductSpace ℂ D]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (hconv : DefectNormConverges b hb) {π : modelCStarAlg b hb →⋆ₐ[ℂ] (K →L[ℂ] K)}
    (hπ : IsCuntzRep π) : AreDisjointReps (modelTensorRep b hb D) π :=
  (areDisjointReps_iff _ _).mpr fun A hA ↦ by
    have hvac : π (pVac' hconv) = 0 := (isCuntzRep_iff_map_vacProj_eq_zero hconv π).mp hπ
    refine HilbertTensor.hom_ext fun x d ↦ ?_
    have hEq : A.comp (tmulLeft ℂ d) = 0 := ContinuousLinearMap.ext fun y ↦ tendsto_nhds_unique
      (((A.comp (tmulLeft ℂ d)).continuous.tendsto y).comp ((fockHilbertBasis n).hasSum_repr y))
      ((((0 : FullFockSpace n →L[ℂ] K).continuous.tendsto y).comp
        ((fockHilbertBasis n).hasSum_repr y)).congr fun s ↦ by
        simp only [Function.comp_apply, map_sum, map_smul, fockHilbertBasis_apply, zero_apply]
        refine Finset.sum_congr rfl fun β _ ↦ congrArg _ ?_
        symm; rw [comp_apply, tmulLeft_apply]
        have hfb : fockBasisVec n β = (Real.sqrt (b β) : ℂ) •
            wordOp (weightedLeftCreation b hb) β (vacProj n (fockVac n)) := by
          rw [fockVac_def, vacProj_apply_fockBasisVec, ite_eq_left rfl,
            wordOp_weightedLeftCreation_apply_vac, smul_smul, ← Complex.ofReal_mul,
            mul_inv_cancel₀ (Real.sqrt_pos.mpr (hb.pos β)).ne', Complex.ofReal_one, one_smul]
        rw [hfb, smul_tmul', map_smul, show tmul ℂ (wordOp (weightedLeftCreation b hb) β
            (vacProj n (fockVac n))) d = modelTensorRep b hb D (wWord' b hb β)
              (modelTensorRep b hb D (pVac' hconv) (tmul ℂ (fockVac n) d)) by simp [mapL_tmul]]
        have h1 := DFunLike.congr_fun (hA (wWord' b hb β))
          (modelTensorRep b hb D (pVac' hconv) (tmul ℂ (fockVac n) d))
        have h2 := DFunLike.congr_fun (hA (pVac' hconv)) (tmul ℂ (fockVac n) d)
        simp only [comp_apply] at h1 h2; rw [h1, h2, hvac, zero_apply, map_zero, smul_zero])
    simpa only [comp_apply, tmulLeft_apply, zero_apply] using DFunLike.congr_fun hEq x
private theorem directSum_unitary_block_diagonal {D₁ K₁ : Type u} {D₂ K₂ : Type v}
    [NormedAddCommGroup D₁] [InnerProductSpace ℂ D₁] [CompleteSpace D₁] [NormedAddCommGroup K₁]
    [InnerProductSpace ℂ K₁] [CompleteSpace K₁] [NormedAddCommGroup D₂] [InnerProductSpace ℂ D₂]
    [CompleteSpace D₂] [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]
    (hconv : DefectNormConverges b hb)
    {π₁ : modelCStarAlg b hb →⋆ₐ[ℂ] (K₁ →L[ℂ] K₁)} (hπ₁ : IsCuntzRep π₁)
    {π₂ : modelCStarAlg b hb →⋆ₐ[ℂ] (K₂ →L[ℂ] K₂)} (hπ₂ : IsCuntzRep π₂)
    (W : WithLp 2 (HilbertTensor ℂ (FullFockSpace n) D₁ × K₁) ≃ₗᵢ[ℂ]
      WithLp 2 (HilbertTensor ℂ (FullFockSpace n) D₂ × K₂))
    (hW : ∀ a : modelCStarAlg b hb,
      (W : _ →L[ℂ] _) ∘L directSumRep (modelTensorRep b hb D₁) π₁ a =
        directSumRep (modelTensorRep b hb D₂) π₂ a ∘L (W : _ →L[ℂ] _)) :
    ∃ (U : D₁ ≃ₗᵢ[ℂ] D₂) (Γ : K₁ ≃ₗᵢ[ℂ] K₂),
      (∀ a : modelCStarAlg b hb, (Γ : K₁ →L[ℂ] K₂) ∘L π₁ a = π₂ a ∘L (Γ : K₁ →L[ℂ] K₂)) ∧
      W = (congrIsometry (.refl ℂ (FullFockSpace n)) U).withLpProdCongr 2 Γ := by
  have hWs : ∀ a : modelCStarAlg b hb,
      (W.symm : _ →L[ℂ] _) ∘L directSumRep (modelTensorRep b hb D₂) π₂ a =
        directSumRep (modelTensorRep b hb D₁) π₁ a ∘L (W.symm : _ →L[ℂ] _) := fun a ↦ by
    ext1 z; apply W.injective; have h := DFunLike.congr_fun (hW a) (W.symm z)
    change W (directSumRep _ _ a (W.symm z)) = directSumRep _ _ a (W (W.symm z)) at h
    rw [W.apply_symm_apply] at h
    change W (W.symm (directSumRep _ _ a z)) = W (directSumRep _ _ a (W.symm z))
    rw [W.apply_symm_apply]; exact h.symm
  have hW_snd0 : ∀ x, (W (WithLp.toLp 2 (x, 0))).snd = 0 := fun x ↦ by
    let W₂₁ := withLpSnd (HilbertTensor ℂ (FullFockSpace n) D₂) K₂ ∘L
      W.toLinearIsometry.toContinuousLinearMap ∘L
        withLpInl (HilbertTensor ℂ (FullFockSpace n) D₁) K₁
    have h0 : W₂₁ = 0 := (areDisjointReps_iff _ _).mp
      (areDisjointReps_modelTensorRep_of_isCuntzRep hconv hπ₂) W₂₁ fun a ↦ by
        ext1 u; have h := congrArg WithLp.snd (DFunLike.congr_fun (hW a) (WithLp.toLp 2 (u, 0)))
        simp only [comp_apply, directSumRep_apply, directSumOp_apply] at h
        change (W (WithLp.toLp 2 (modelTensorRep b hb D₁ a u, π₁ a 0))).snd =
          π₂ a (W (WithLp.toLp 2 (u, 0))).snd at h; rw [map_zero] at h; exact h
    exact DFunLike.congr_fun h0 x
  have hWs_snd0 : ∀ x, (W.symm (WithLp.toLp 2 (x, 0))).snd = 0 := fun x ↦ by
    let W₁₂s := withLpSnd (HilbertTensor ℂ (FullFockSpace n) D₁) K₁ ∘L
      W.symm.toLinearIsometry.toContinuousLinearMap ∘L
        withLpInl (HilbertTensor ℂ (FullFockSpace n) D₂) K₂
    have h0 : W₁₂s = 0 := (areDisjointReps_iff _ _).mp
      (areDisjointReps_modelTensorRep_of_isCuntzRep hconv hπ₁) W₁₂s fun a ↦ by
        ext1 u; have h := congrArg WithLp.snd (DFunLike.congr_fun (hWs a) (WithLp.toLp 2 (u, 0)))
        simp only [comp_apply, directSumRep_apply, directSumOp_apply] at h
        change (W.symm (WithLp.toLp 2 (modelTensorRep b hb D₂ a u, π₂ a 0))).snd =
          π₁ a (W.symm (WithLp.toLp 2 (u, 0))).snd at h; rw [map_zero] at h; exact h
    exact DFunLike.congr_fun h0 x
  have hW_fst0 : ∀ y : K₁, (W (WithLp.toLp 2 (0, y))).fst = 0 := fun y ↦ by
    have h0 : ⟪WithLp.toLp 2 ((W (WithLp.toLp 2 (0, y))).fst, (0 : K₂)),
        W (WithLp.toLp 2 (0, y))⟫_ℂ = 0 := by
      rw [← W.apply_symm_apply (WithLp.toLp 2 ((W (WithLp.toLp 2 (0, y))).fst, (0 : K₂))),
        W.inner_map_map, WithLp.prod_inner_apply, inner_zero_right, zero_add,
        show (W.symm (WithLp.toLp 2 ((W (WithLp.toLp 2 (0, y))).fst, (0 : K₂)))).ofLp.2 = 0 from
          hWs_snd0 _, inner_zero_left]
    simpa [WithLp.prod_inner_apply] using h0
  have hWs_fst0 : ∀ y : K₂, (W.symm (WithLp.toLp 2 (0, y))).fst = 0 := fun y ↦ by
    have h0 : ⟪WithLp.toLp 2 ((W.symm (WithLp.toLp 2 (0, y))).fst, (0 : K₁)),
        W.symm (WithLp.toLp 2 (0, y))⟫_ℂ = 0 := by
      rw [← W.symm.apply_symm_apply
        (WithLp.toLp 2 ((W.symm (WithLp.toLp 2 (0, y))).fst, (0 : K₁))),
        W.symm.inner_map_map, WithLp.prod_inner_apply, inner_zero_right, zero_add,
        LinearIsometryEquiv.symm_symm,
        show (W (WithLp.toLp 2 ((W.symm (WithLp.toLp 2 (0, y))).fst, (0 : K₁)))).ofLp.2 = 0 from
          hW_snd0 _, inner_zero_left]
    simpa [WithLp.prod_inner_apply] using h0
  have hW_inl : ∀ x, WithLp.toLp 2 ((W (WithLp.toLp 2 (x, 0))).fst, (0 : K₂)) =
      W (WithLp.toLp 2 (x, 0)) := fun x ↦ withLpProd_ext' rfl (hW_snd0 x).symm
  have hW_inr : ∀ y, WithLp.toLp 2 ((0 : HilbertTensor ℂ (FullFockSpace n) D₂),
      (W (WithLp.toLp 2 (0, y))).snd) = W (WithLp.toLp 2 (0, y)) :=
    fun y ↦ withLpProd_ext' (hW_fst0 y).symm rfl
  let W₁₁ : HilbertTensor ℂ (FullFockSpace n) D₁ ≃ₗᵢ[ℂ] HilbertTensor ℂ (FullFockSpace n) D₂ :=
    { toFun := fun x ↦ (W (WithLp.toLp 2 (x, 0))).fst
      invFun := fun x ↦ (W.symm (WithLp.toLp 2 (x, 0))).fst
      map_add' := fun x₁ x₂ ↦ by
        rw [show WithLp.toLp 2 (x₁ + x₂, (0 : K₁)) = WithLp.toLp 2 (x₁, 0) + WithLp.toLp 2 (x₂, 0)
          from withLpProd_ext' rfl (by simp), map_add]; rfl
      map_smul' := fun c x ↦ by
        rw [show WithLp.toLp 2 (c • x, (0 : K₁)) = c • WithLp.toLp 2 (x, 0) from
          withLpProd_ext' rfl (by simp), map_smul]; rfl
      left_inv := fun x ↦ by dsimp only; rw [hW_inl x, W.symm_apply_apply]; rfl
      right_inv := fun x ↦ by
        dsimp only; rw [show WithLp.toLp 2 ((W.symm (WithLp.toLp 2 (x, 0))).fst, (0 : K₁)) =
          W.symm (WithLp.toLp 2 (x, 0)) from withLpProd_ext' rfl (hWs_snd0 x).symm,
          W.apply_symm_apply]; rfl
      norm_map' := fun x ↦ by
        change ‖(W (WithLp.toLp 2 (x, 0))).fst‖ = ‖x‖
        rw [← norm_withLp_inl_zero (F := K₂), hW_inl x, W.norm_map, norm_withLp_inl_zero] }
  let Γ : K₁ ≃ₗᵢ[ℂ] K₂ :=
    { toFun := fun y ↦ (W (WithLp.toLp 2 (0, y))).snd
      invFun := fun y ↦ (W.symm (WithLp.toLp 2 (0, y))).snd
      map_add' := fun y₁ y₂ ↦ by
        rw [show WithLp.toLp 2 ((0 : HilbertTensor ℂ (FullFockSpace n) D₁), y₁ + y₂) =
          WithLp.toLp 2 (0, y₁) + WithLp.toLp 2 (0, y₂) from withLpProd_ext' (by simp) rfl,
          map_add]; rfl
      map_smul' := fun c y ↦ by
        rw [show WithLp.toLp 2 ((0 : HilbertTensor ℂ (FullFockSpace n) D₁), c • y) =
          c • WithLp.toLp 2 (0, y) from withLpProd_ext' (by simp) rfl, map_smul]; rfl
      left_inv := fun y ↦ by dsimp only; rw [hW_inr y, W.symm_apply_apply]; rfl
      right_inv := fun y ↦ by
        dsimp only; rw [show WithLp.toLp 2 ((0 : HilbertTensor ℂ (FullFockSpace n) D₁),
          (W.symm (WithLp.toLp 2 (0, y))).snd) = W.symm (WithLp.toLp 2 (0, y)) from
          withLpProd_ext' (hWs_fst0 y).symm rfl, W.apply_symm_apply]; rfl
      norm_map' := fun y ↦ by
        change ‖(W (WithLp.toLp 2 (0, y))).snd‖ = ‖y‖
        rw [← norm_withLp_zero_inr (E := HilbertTensor ℂ (FullFockSpace n) D₂), hW_inr y,
          W.norm_map, norm_withLp_zero_inr] }
  obtain ⟨U, hU⟩ := exists_unitary_tensor_of_intertwine_model b hb W₁₁ fun i ↦ by
    ext1 x; have h := congrArg WithLp.fst (DFunLike.congr_fun
      (hW ⟨weightedLeftCreation b hb i, weightedLeftCreation_mem_modelCStarAlg b hb i⟩)
      (WithLp.toLp 2 (x, 0)))
    simp only [comp_apply, directSumRep_apply, directSumOp_apply, modelTensorRep_apply] at h
    change (W (WithLp.toLp 2 (tensorModel b hb D₁ i x,
      π₁ ⟨weightedLeftCreation b hb i, _⟩ 0))).fst =
      tensorModel b hb D₂ i (W (WithLp.toLp 2 (x, 0))).fst at h; rw [map_zero] at h; exact h
  refine ⟨U, Γ, fun a ↦ by
      ext1 y; have h := congrArg WithLp.snd (DFunLike.congr_fun (hW a) (WithLp.toLp 2 (0, y)))
      simp only [comp_apply, directSumRep_apply, directSumOp_apply] at h
      change (W (WithLp.toLp 2 (modelTensorRep b hb D₁ a 0, π₁ a y))).snd =
        π₂ a (W (WithLp.toLp 2 (0, y))).snd at h; rw [map_zero] at h; exact h, ?_⟩
  ext z; rw [show W z = W (WithLp.toLp 2 (z.fst, 0)) + W (WithLp.toLp 2 (0, z.snd)) from by
    rw [← map_add]; congr 1; exact withLpProd_ext' (by simp) (by simp)]
  refine withLpProd_ext' ?_ ?_
  · change (W (WithLp.toLp 2 (z.fst, 0))).fst + (W (WithLp.toLp 2 (0, z.snd))).fst =
      congrIsometry (.refl ℂ (FullFockSpace n)) U z.fst
    rw [hW_fst0, add_zero, ← hU]; rfl
  · change (W (WithLp.toLp 2 (z.fst, 0))).snd + (W (WithLp.toLp 2 (0, z.snd))).snd = Γ z.snd
    rw [hW_snd0, zero_add]; rfl
/-- Corollary 4.5: Under $C^*(\mathbf{W}) = \mathcal{S}$ (guaranteed by
`hconv` and `hratio`), any two minimal Cuntz-type dilations
$((\mathbf{W} \otimes I_{\mathcal{D}_1}) \oplus \pi_1(\mathbf{W}), V_1)$ and
$((\mathbf{W} \otimes I_{\mathcal{D}_2}) \oplus \pi_2(\mathbf{W}), V_2)$ of the same tuple $T$
are unitarily equivalent via a block-diagonal unitary $(I \otimes U) \oplus \Gamma$. -/
theorem corollary_minimal_dilation_unique {H : Type w} {D₁ K₁ : Type u} {D₂ K₂ : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup D₁] [InnerProductSpace ℂ D₁] [CompleteSpace D₁]
    [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁]
    [NormedAddCommGroup D₂] [InnerProductSpace ℂ D₂] [CompleteSpace D₂]
    [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]
    (hconv : DefectNormConverges b hb) (hratio : ∀ i : Fin n, RatioDiffTendstoZero b i)
    {T : Fin n → (H →L[ℂ] H)}
    {π₁ : modelCStarAlg b hb →⋆ₐ[ℂ] (K₁ →L[ℂ] K₁)} (hπ₁ : IsCuntzRep π₁)
    {V₁ : H →ₗᵢ[ℂ] WithLp 2 (HilbertTensor ℂ (FullFockSpace n) D₁ × K₁)}
    (hV₁ : ∀ i : Fin n, V₁.toContinuousLinearMap ∘L (T i)† =
      (directSumTuple (tensorModel b hb D₁) (repTuple π₁) i)† ∘L V₁.toContinuousLinearMap)
    (hmin₁ : (Submodule.span ℂ {z | ∃ (α : FreeMonoid (Fin n)) (ξ : H),
      wordOp (directSumTuple (tensorModel b hb D₁) (repTuple π₁)) α (V₁ ξ) = z}).topologicalClosure
      = ⊤)
    {π₂ : modelCStarAlg b hb →⋆ₐ[ℂ] (K₂ →L[ℂ] K₂)} (hπ₂ : IsCuntzRep π₂)
    {V₂ : H →ₗᵢ[ℂ] WithLp 2 (HilbertTensor ℂ (FullFockSpace n) D₂ × K₂)}
    (hV₂ : ∀ i : Fin n, V₂.toContinuousLinearMap ∘L (T i)† =
      (directSumTuple (tensorModel b hb D₂) (repTuple π₂) i)† ∘L V₂.toContinuousLinearMap)
    (hmin₂ : (Submodule.span ℂ {z | ∃ (α : FreeMonoid (Fin n)) (ξ : H),
      wordOp (directSumTuple (tensorModel b hb D₂) (repTuple π₂)) α (V₂ ξ) = z}).topologicalClosure
      = ⊤) :
    ∃ (U : D₁ ≃ₗᵢ[ℂ] D₂) (Γ : K₁ ≃ₗᵢ[ℂ] K₂),
      (∀ a : modelCStarAlg b hb, (Γ : K₁ →L[ℂ] K₂) ∘L π₁ a = π₂ a ∘L (Γ : K₁ →L[ℂ] K₂)) ∧
      ∀ ξ : H, ((congrIsometry (.refl ℂ (FullFockSpace n)) U).withLpProdCongr 2 Γ) (V₁ ξ) =
        V₂ ξ := by
  let ρ₁ := directSumRep (modelTensorRep b hb D₁) π₁
  let ρ₂ := directSumRep (modelTensorRep b hb D₂) π₂
  let Φ₁ := compressCLM ρ₁ V₁
  let Φ₂ := compressCLM ρ₂ V₂
  have hΦ_eq : Φ₁ = Φ₂ := by
    let e : wordStarSpan b hb →L[ℂ] modelCStarAlg b hb :=
      { toFun := fun x ↦ ⟨x.1, wordStarSpan_le_modelCStarAlg b hb x.2⟩
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
        cont := continuous_induced_rng.mpr continuous_subtype_val }
    have hcomp := eq_of_map_wordOp_mul_adjoint b hb (Φ₁.comp e) (Φ₂.comp e) fun α β ↦ by
      change V₁.toContinuousLinearMap† ∘L
          (ρ₁ (wWord' b hb α * star (wWord' b hb β))) ∘L V₁.toContinuousLinearMap =
        V₂.toContinuousLinearMap† ∘L
          (ρ₂ (wWord' b hb α * star (wWord' b hb β))) ∘L V₂.toContinuousLinearMap
      rw [map_mul, map_star, ← wordOp_repTuple, ← wordOp_repTuple, star_eq_adjoint,
        map_mul, map_star, ← wordOp_repTuple, ← wordOp_repTuple, star_eq_adjoint,
        repTuple_directSumRep, repTuple_modelTensorRep, repTuple_directSumRep,
        repTuple_modelTensorRep, wordOp_mul_adjoint_of_isometry_intertwine V₁ hV₁ α β,
        wordOp_mul_adjoint_of_isometry_intertwine V₂ hV₂ α β]
    ext1 a; exact DFunLike.congr_fun hcomp ⟨a.1,
      (Set.ext_iff.mp (theorem_modelCStarAlg_eq_wordStarSpan b hb hconv hratio) a.1).mp a.2⟩
  let S₁ : StinespringDilation.{u} Φ₁.toLinearMap :=
    { Space := WithLp 2 (HilbertTensor ℂ (FullFockSpace n) D₁ × K₁)
      rep := ρ₁, op := V₁.toContinuousLinearMap, compress_eq := fun _ ↦ rfl }
  let S₂ : StinespringDilation.{v} Φ₁.toLinearMap :=
    { Space := WithLp 2 (HilbertTensor ℂ (FullFockSpace n) D₂ × K₂)
      rep := ρ₂, op := V₂.toContinuousLinearMap
      compress_eq := fun a ↦ (DFunLike.congr_fun hΦ_eq a).symm }
  have hS₁_min : S₁.IsMinimal := S₁.isMinimal_iff.mpr <|
    (isStarCyclicFor_repTuple_iff ρ₁ V₁.toContinuousLinearMap).mp <|
      (isStarCyclicFor_iff_wordSpan_eq_top hconv hratio ρ₁ V₁.toContinuousLinearMap
        (by rw [repTuple_directSumRep, repTuple_modelTensorRep]; exact hV₁)).mpr
        (by rw [repTuple_directSumRep, repTuple_modelTensorRep]; exact hmin₁)
  have hS₂_min : S₂.IsMinimal := S₂.isMinimal_iff.mpr <|
    (isStarCyclicFor_repTuple_iff ρ₂ V₂.toContinuousLinearMap).mp <|
      (isStarCyclicFor_iff_wordSpan_eq_top hconv hratio ρ₂ V₂.toContinuousLinearMap
        (by rw [repTuple_directSumRep, repTuple_modelTensorRep]; exact hV₂)).mpr
        (by rw [repTuple_directSumRep, repTuple_modelTensorRep]; exact hmin₂)
  let W := StinespringDilation.minimalEquiv hS₁_min hS₂_min
  obtain ⟨U, Γ, hΓ, hW⟩ := directSum_unitary_block_diagonal hconv hπ₁ hπ₂ W fun a ↦
    ContinuousLinearMap.ext fun z ↦ StinespringDilation.minimalEquiv_apply_rep hS₁_min hS₂_min a z
  exact ⟨U, Γ, hΓ, fun ξ ↦ hW ▸ StinespringDilation.minimalEquiv_apply_op hS₁_min hS₂_min ξ⟩
/-- Remark 4.6: Under $C^*(\mathbf{W}) = \mathcal{S}$, two tuples $T, T'$ with minimal Cuntz-type
dilations $((\mathbf{W} \otimes I_{\mathcal{D}}) \oplus \pi(\mathbf{W}), V)$ and
$((\mathbf{W} \otimes I_{\mathcal{D}'}) \oplus \pi'(\mathbf{W}), V')$ are unitarily equivalent iff
$\dim \mathcal{D} = \dim \mathcal{D}'$ and there exist unitaries $U : \mathcal{D} \simeq
\mathcal{D}'$ and $\Gamma : \mathcal{K}_\pi \simeq \mathcal{K}_{\pi'}$ intertwining $\pi$ and $\pi'$
such that $((I \otimes U) \oplus \Gamma)(V\mathcal{H}) = V'\mathcal{H}'$. -/
theorem remark_unitarilyEquiv_iff_dilations {H : Type u} {H' : Type v}
    {D K_π : Type u} {D' K_π' : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
    [NormedAddCommGroup D] [InnerProductSpace ℂ D] [CompleteSpace D]
    [NormedAddCommGroup K_π] [InnerProductSpace ℂ K_π] [CompleteSpace K_π]
    [NormedAddCommGroup D'] [InnerProductSpace ℂ D'] [CompleteSpace D']
    [NormedAddCommGroup K_π'] [InnerProductSpace ℂ K_π'] [CompleteSpace K_π']
    (hconv : DefectNormConverges b hb) (hratio : ∀ i : Fin n, RatioDiffTendstoZero b i)
    {T : Fin n → (H →L[ℂ] H)} {T' : Fin n → (H' →L[ℂ] H')}
    {π : modelCStarAlg b hb →⋆ₐ[ℂ] (K_π →L[ℂ] K_π)} (hπ : IsCuntzRep π)
    {V : H →ₗᵢ[ℂ] WithLp 2 (HilbertTensor ℂ (FullFockSpace n) D × K_π)}
    (hV : ∀ i : Fin n, V.toContinuousLinearMap ∘L (T i)† =
      (directSumTuple (tensorModel b hb D) (repTuple π) i)† ∘L V.toContinuousLinearMap)
    (hmin : (Submodule.span ℂ {z | ∃ (α : FreeMonoid (Fin n)) (ξ : H),
      wordOp (directSumTuple (tensorModel b hb D) (repTuple π)) α (V ξ) = z}).topologicalClosure
      = ⊤)
    {π' : modelCStarAlg b hb →⋆ₐ[ℂ] (K_π' →L[ℂ] K_π')} (hπ' : IsCuntzRep π')
    {V' : H' →ₗᵢ[ℂ] WithLp 2 (HilbertTensor ℂ (FullFockSpace n) D' × K_π')}
    (hV' : ∀ i : Fin n, V'.toContinuousLinearMap ∘L (T' i)† =
      (directSumTuple (tensorModel b hb D') (repTuple π') i)† ∘L V'.toContinuousLinearMap)
    (hmin' : (Submodule.span ℂ {z | ∃ (α : FreeMonoid (Fin n)) (ξ : H'),
      wordOp (directSumTuple (tensorModel b hb D') (repTuple π')) α (V' ξ) = z}).topologicalClosure
      = ⊤) :
    AreUnitarilyEquivalent T T' ↔
      Cardinal.lift.{v} (hilbertDim D) = Cardinal.lift.{u} (hilbertDim D') ∧
      ∃ (U : D ≃ₗᵢ[ℂ] D') (Γ : K_π ≃ₗᵢ[ℂ] K_π'),
        (∀ a : modelCStarAlg b hb, (Γ : K_π →L[ℂ] K_π') ∘L π a = π' a ∘L (Γ : K_π →L[ℂ] K_π')) ∧
        ((congrIsometry (.refl ℂ (FullFockSpace n)) U).withLpProdCongr 2 Γ) '' Set.range V =
          Set.range V' := by
  rw [areUnitarilyEquivalent_iff]; constructor
  · rintro ⟨Φu, hΦu⟩; let V₂ := V'.comp Φu.toLinearIsometry
    have hV₂ : ∀ i : Fin n, V₂.toContinuousLinearMap ∘L (T i)† =
        (directSumTuple (tensorModel b hb D') (repTuple π') i)† ∘L V₂.toContinuousLinearMap :=
      fun i ↦ by
        change (V'.toContinuousLinearMap ∘L (Φu : H →L[ℂ] H')) ∘L (T i)† = _
        rw [comp_assoc, adjoint_intertwine_of_unitary Φu (hΦu i), ← comp_assoc, hV' i,
          comp_assoc]; rfl
    have hmin₂ : (Submodule.span ℂ {z | ∃ (α : FreeMonoid (Fin n)) (ξ : H),
        wordOp (directSumTuple (tensorModel b hb D') (repTuple π')) α (V₂ ξ) =
          z}).topologicalClosure = ⊤ := by
      convert hmin' using 3; ext z
      exact ⟨fun ⟨α, ξ, h⟩ ↦ ⟨α, Φu ξ, h⟩, fun ⟨α, ξ', h⟩ ↦ ⟨α, Φu.symm ξ', by simpa [V₂] using h⟩⟩
    obtain ⟨U, Γ, hΓ, hUV⟩ :=
      corollary_minimal_dilation_unique hconv hratio hπ hV hmin hπ' hV₂ hmin₂
    refine ⟨hilbertDim_eq_of_linearIsometryEquiv U, U, Γ, hΓ, Set.ext fun y ↦ ⟨?_, ?_⟩⟩
    · rintro ⟨_, ⟨ξ, rfl⟩, rfl⟩; exact ⟨Φu ξ, (hUV ξ).symm⟩
    · rintro ⟨ξ', rfl⟩
      exact ⟨V (Φu.symm ξ'), ⟨Φu.symm ξ', rfl⟩, by simpa [V₂] using hUV (Φu.symm ξ')⟩
  · rintro ⟨_, U, Γ, hΓ, hrange⟩
    let W := (congrIsometry (.refl ℂ (FullFockSpace n)) U).withLpProdCongr 2 Γ
    have hW_mem : ∀ ξ : H, W (V ξ) ∈ LinearMap.range V'.toLinearMap := fun ξ ↦ by
      obtain ⟨ξ', hξ'⟩ : W (V ξ) ∈ Set.range V' := hrange ▸ ⟨V ξ, ⟨ξ, rfl⟩, rfl⟩; exact ⟨ξ', hξ'⟩
    have hWs_mem : ∀ ξ' : H', W.symm (V' ξ') ∈ LinearMap.range V.toLinearMap := fun ξ' ↦ by
      obtain ⟨_, ⟨ξ, rfl⟩, hEq⟩ := show V' ξ' ∈ W '' Set.range V from hrange.symm ▸ ⟨ξ', rfl⟩
      exact ⟨ξ, by change V ξ = W.symm (V' ξ'); rw [← hEq, W.symm_apply_apply]⟩
    let eR : LinearMap.range V.toLinearMap ≃ₗᵢ[ℂ] LinearMap.range V'.toLinearMap :=
      { toFun := fun x ↦ ⟨W x.1, let ⟨ξ, hξ⟩ := x.2; hξ ▸ hW_mem ξ⟩
        invFun := fun y ↦ ⟨W.symm y.1, let ⟨ξ', hξ'⟩ := y.2; hξ' ▸ hWs_mem ξ'⟩
        map_add' := fun _ _ ↦ Subtype.ext (map_add W _ _)
        map_smul' := fun _ _ ↦ Subtype.ext (map_smul W _ _)
        left_inv := fun x ↦ Subtype.ext (W.symm_apply_apply x.1)
        right_inv := fun y ↦ Subtype.ext (W.apply_symm_apply y.1)
        norm_map' := fun x ↦ W.norm_map x.1 }
    let Φu : H ≃ₗᵢ[ℂ] H' := V.equivRange.trans (eR.trans V'.equivRange.symm)
    have hVΦ : ∀ ξ : H, V' (Φu ξ) = W (V ξ) := fun ξ ↦
      congrArg Subtype.val (V'.equivRange.apply_symm_apply (eR (V.equivRange ξ)))
    have hW_inter : ∀ i : Fin n,
        (W : _ →L[ℂ] _) ∘L (directSumTuple (tensorModel b hb D) (repTuple π) i)† =
          (directSumTuple (tensorModel b hb D') (repTuple π') i)† ∘L (W : _ →L[ℂ] _) := fun i ↦ by
      have hΓi : (Γ : K_π →L[ℂ] K_π') ∘L (repTuple π i)† =
          (repTuple π' i)† ∘L (Γ : K_π →L[ℂ] K_π') := by
        rw [repTuple_apply, repTuple_apply]; simpa only [map_star, star_eq_adjoint] using
          hΓ (star ⟨weightedLeftCreation b hb i, weightedLeftCreation_mem_modelCStarAlg b hb i⟩)
      have hIU : (congrIsometry (.refl ℂ (FullFockSpace n)) U : _ →L[ℂ] _) ∘L
          (tensorModel b hb D i)† = (tensorModel b hb D' i)† ∘L
            (congrIsometry (.refl ℂ (FullFockSpace n)) U : _ →L[ℂ] _) := by
        rw [← repTuple_modelTensorRep, repTuple_apply, modelTensorRep_apply,
          ← repTuple_modelTensorRep, repTuple_apply, modelTensorRep_apply,
          adjoint_mapL_id_right, adjoint_mapL_id_right]; exact hom_ext fun _ _ ↦ by simp
      ext1 z; simp only [comp_apply, directSumTuple_apply, directSumOp_adjoint, directSumOp_apply]
      exact withLpProd_ext' (DFunLike.congr_fun hIU z.fst) (DFunLike.congr_fun hΓi z.snd)
    refine ⟨Φu, fun i ↦ ?_⟩
    have hadj : (Φu : H →L[ℂ] H') ∘L (T i)† = (T' i)† ∘L (Φu : H →L[ℂ] H') := by
      ext1 ξ; apply V'.injective
      have hv' := DFunLike.congr_fun (hV' i) (Φu ξ); have hv := DFunLike.congr_fun (hV i) ξ
      have hw := DFunLike.congr_fun (hW_inter i) (V ξ)
      simp only [comp_apply, LinearIsometry.coe_toContinuousLinearMap] at hv' hv hw
      change V' (Φu ((T i).adjoint ξ)) = V' ((T' i).adjoint (Φu ξ))
      rw [hVΦ, hv, hv', hVΦ]; exact hw
    simpa only [adjoint_adjoint] using adjoint_intertwine_of_unitary Φu hadj
private theorem directSum_pure_and_cuntz_iff {D K_π : Type v}
    [NormedAddCommGroup D] [InnerProductSpace ℂ D]
    [NormedAddCommGroup K_π] [InnerProductSpace ℂ K_π] [CompleteSpace K_π]
    (hadm : IsAdmissible b) {π : modelCStarAlg b hb →⋆ₐ[ℂ] (K_π →L[ℂ] K_π)} (hπ : IsCuntzRep π) :
    (IsPureTuple b (directSumTuple (tensorModel b hb D) (repTuple π)) ↔ Subsingleton K_π) ∧
    (IsCuntzTuple b (directSumTuple (tensorModel b hb D) (repTuple π)) ↔ Subsingleton D) := by
  let S := directSumTuple (tensorModel b hb D) (repTuple π)
  have hS_in : InNoncommDomain b S :=
    inNoncommDomain_directSumTuple (inNoncommDomain_tensorModel b hb D hadm)
      ((isCuntzTuple_iff b _).mp (isCuntzTuple_repTuple_of_isCuntzRep hπ)).1
  have hS_Δ : HasDefectOp b S (directSumOp (mapL (vacProj n) (.id ℂ D)) (0 : K_π →L[ℂ] K_π)) :=
    hasDefectOp_directSumTuple (defectOp_tensorModel b hb D hadm ▸
      (inNoncommDomain_tensorModel b hb D hadm).hasDefectOp) ((isCuntzRep_iff π).mp hπ)
  constructor
  · have hsum1 : HasSum (fun α ↦ ContinuousLinearMapWOT.ofCLM
        ((b α : ℂ) • (wordOp S α * defectOp b S * (wordOp S α)†)))
        (ContinuousLinearMapWOT.ofCLM (directSumOp
          (1 : HilbertTensor ℂ (FullFockSpace n) D →L[ℂ] _) (0 : K_π →L[ℂ] K_π))) := by
      rw [defectOp_eq_of_hasDefectOp hS_Δ]
      have h0 : HasSum (fun α ↦ ContinuousLinearMapWOT.ofCLM
          ((b α : ℂ) • (wordOp (repTuple π) α * (0 : K_π →L[ℂ] K_π) * (wordOp (repTuple π) α)†)))
          (ContinuousLinearMapWOT.ofCLM (0 : K_π →L[ℂ] K_π)) := by
        simp only [mul_zero, zero_mul, smul_zero]; exact hasSum_zero
      have h1 := ((isPureTuple_iff b _).mp (isPureTuple_tensorModel b hb D hadm)).2
      rw [defectOp_tensorModel b hb D hadm] at h1
      exact (hasSum_wot_directSumOp h1 h0).congr_fun fun α ↦ congrArg ContinuousLinearMapWOT.ofCLM
        <| by rw [wordOp_directSumTuple, directSumOp_adjoint, ← directSumOp_mul, ← directSumOp_mul,
          ← directSumOp_smul]
    refine ⟨fun hSp ↦ ⟨fun x y ↦ ?_⟩, fun hsub ↦ (isPureTuple_iff b S).mpr ⟨hS_in, ?_⟩⟩
    · have hEq : directSumOp (1 : HilbertTensor ℂ (FullFockSpace n) D →L[ℂ] _)
          (0 : K_π →L[ℂ] K_π) = 1 :=
        ContinuousLinearMapWOT.ofCLM_injective (hsum1.unique ((isPureTuple_iff b S).mp hSp).2)
      have h0eq : ∀ z : K_π, (0 : K_π) = z := fun z ↦ by
        simpa [directSumOp_apply] using congrArg WithLp.snd
          (DFunLike.congr_fun hEq (WithLp.toLp 2 (0, z)))
      exact (h0eq x).symm.trans (h0eq y)
    · have h01 : (0 : K_π →L[ℂ] K_π) = 1 := ContinuousLinearMap.ext fun _ ↦ Subsingleton.elim _ _
      rwa [h01, directSumOp_one] at hsum1
  · rw [isCuntzTuple_iff, defectOp_eq_of_hasDefectOp hS_Δ]
    refine ⟨fun ⟨_, h0⟩ ↦ ⟨fun d₁ d₂ ↦ ?_⟩, fun hsub ↦ ⟨hS_in, ContinuousLinearMap.ext fun z ↦
      withLpProd_ext' ?_ (by rw [directSumOp_apply]; rfl)⟩⟩
    · have hmap : mapL (vacProj n) (.id ℂ D) = 0 := ContinuousLinearMap.ext fun ξ ↦ by
        have h := congrArg WithLp.fst (DFunLike.congr_fun h0 (WithLp.toLp 2 (ξ, 0)))
        rw [directSumOp_apply, zero_apply] at h; exact h
      have htm : tmul ℂ (fockVac n) (d₁ - d₂) = 0 := by
        have hv := DFunLike.congr_fun hmap (tmul ℂ (fockVac n) (d₁ - d₂))
        rwa [mapL_tmul, id_apply, zero_apply, fockVac_def, vacProj_apply_fockBasisVec,
          ite_eq_left rfl] at hv
      have hn := congrArg norm htm
      rw [norm_tmul, norm_zero, fockVac_def, norm_fockBasisVec n 1, one_mul] at hn
      exact sub_eq_zero.mp (norm_eq_zero.mp hn)
    · have h0D : (.id ℂ D : D →L[ℂ] D) = 0 := ContinuousLinearMap.ext fun _ ↦ Subsingleton.elim _ _
      rw [directSumOp_apply, h0D, mapL_zero_right]; rfl
/-- Under $C^*(\mathbf{W}) = \mathcal{S}$, any $*$-cyclic jointly co-invariant Cuntz-type dilation
$((\mathbf{W} \otimes I_{\mathcal{D}_0}) \oplus \pi_0(\mathbf{W}), V_0)$ is minimal in the strong
word-span sense $\mathcal{K} = \bigvee_{\alpha \in \mathbb{F}_n^+} V_{\mathrm{dil},\alpha}
(V_0 \mathcal{H})$. -/
theorem wordSpan_eq_top_of_starCyclic_directSum {H D₀ K₀ : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup D₀]
    [InnerProductSpace ℂ D₀] [NormedAddCommGroup K₀] [InnerProductSpace ℂ K₀]
    [CompleteSpace K₀] (hconv : DefectNormConverges b hb)
    (hratio : ∀ i : Fin n, RatioDiffTendstoZero b i) {T : Fin n → (H →L[ℂ] H)}
    {π₀ : modelCStarAlg b hb →⋆ₐ[ℂ] (K₀ →L[ℂ] K₀)}
    {V₀ : H →ₗᵢ[ℂ] WithLp 2 (HilbertTensor ℂ (FullFockSpace n) D₀ × K₀)}
    (hV₀ : ∀ i : Fin n, V₀.toContinuousLinearMap ∘L (T i)† =
      (directSumTuple (tensorModel b hb D₀) (repTuple π₀) i)† ∘L V₀.toContinuousLinearMap)
    (hcyc : IsStarCyclicFor (Set.range (directSumTuple (tensorModel b hb D₀) (repTuple π₀)))
      (LinearMap.range V₀.toLinearMap)) :
    (Submodule.span ℂ {z | ∃ (α : FreeMonoid (Fin n)) (ξ : H),
      wordOp (directSumTuple (tensorModel b hb D₀) (repTuple π₀)) α (V₀ ξ) = z}).topologicalClosure
      = ⊤ := by
  let ρ₀ := directSumRep (modelTensorRep b hb D₀) π₀
  have h := (isStarCyclicFor_iff_wordSpan_eq_top hconv hratio ρ₀ (T := T) V₀.toContinuousLinearMap
    (by rw [repTuple_directSumRep, repTuple_modelTensorRep]; exact hV₀)).mp
    (by rw [repTuple_directSumRep, repTuple_modelTensorRep]; exact hcyc)
  rwa [repTuple_directSumRep, repTuple_modelTensorRep] at h

/-- Corollary 4.5 (`\label{unique3}`, full statement): Under the hypotheses of Theorem 4.3 and
`hratio`, the dilation of Theorem 4.3 is minimal in the strong word-span sense
$\mathcal{K} = \bigvee_{\alpha \in \mathbb{F}_n^+} V_\alpha (V \mathcal{H})$ and unique up to
unitary equivalence via a block-diagonal unitary $(I \otimes U) \oplus \Gamma$. -/
theorem corollary_dilation_minimal_and_unique {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (hadm : IsAdmissible b) (hconv : DefectNormConverges b hb)
    (hratio : ∀ i : Fin n, RatioDiffTendstoZero b i) {T : Fin n → (H →L[ℂ] H)}
    (hT : T ∈ closure {S : Fin n → (H →L[ℂ] H) | IsPureTuple b S}) :
    InNoncommDomain b T ∧
    ∃ (K_π : Type u) (_ : NormedAddCommGroup K_π) (_ : InnerProductSpace ℂ K_π)
      (_ : CompleteSpace K_π) (π : modelCStarAlg b hb →⋆ₐ[ℂ] (K_π →L[ℂ] K_π))
      (V : H →ₗᵢ[ℂ] WithLp 2 (HilbertTensor ℂ (FullFockSpace n) (defectSpace b T) × K_π)),
      IsCuntzRep π ∧
      (∀ a : modelCStarAlg b hb, IsCompactOperator (a : FullFockSpace n →L[ℂ] FullFockSpace n) →
        π a = 0) ∧
      (∀ i : Fin n, V.toContinuousLinearMap ∘L (T i)† =
        (directSumTuple (tensorModel b hb (defectSpace b T)) (repTuple π) i)† ∘L
          V.toContinuousLinearMap) ∧
      (Submodule.span ℂ {z | ∃ (α : FreeMonoid (Fin n)) (ξ : H),
        wordOp (directSumTuple (tensorModel b hb (defectSpace b T)) (repTuple π)) α (V ξ) =
          z}).topologicalClosure = ⊤ ∧
      ∀ {D' K' : Type u} [NormedAddCommGroup D'] [InnerProductSpace ℂ D'] [CompleteSpace D']
        [NormedAddCommGroup K'] [InnerProductSpace ℂ K'] [CompleteSpace K']
        {π' : modelCStarAlg b hb →⋆ₐ[ℂ] (K' →L[ℂ] K')} (_ : IsCuntzRep π')
        {V' : H →ₗᵢ[ℂ] WithLp 2 (HilbertTensor ℂ (FullFockSpace n) D' × K')},
        (∀ i : Fin n, V'.toContinuousLinearMap ∘L (T i)† =
          (directSumTuple (tensorModel b hb D') (repTuple π') i)† ∘L
            V'.toContinuousLinearMap) →
        (Submodule.span ℂ {z | ∃ (α : FreeMonoid (Fin n)) (ξ : H),
          wordOp (directSumTuple (tensorModel b hb D') (repTuple π')) α (V' ξ) =
            z}).topologicalClosure = ⊤ →
        ∃ (U : defectSpace b T ≃ₗᵢ[ℂ] D') (Γ : K_π ≃ₗᵢ[ℂ] K'),
          (∀ a : modelCStarAlg b hb, (Γ : K_π →L[ℂ] K') ∘L π a = π' a ∘L (Γ : K_π →L[ℂ] K')) ∧
          ∀ ξ : H, ((congrIsometry (.refl ℂ (FullFockSpace n)) U).withLpProdCongr 2 Γ) (V ξ) =
            V' ξ := by
  have := (isClosed_defectSpace b T).completeSpace_coe
  obtain ⟨hDom, K_π, _, _, _, π, V, hπ, hcomp, hV, _, hcyc⟩ := theorem_dilation hadm hconv hT
  have hmin := wordSpan_eq_top_of_starCyclic_directSum hconv hratio hV hcyc
  refine ⟨hDom, K_π, inferInstance, inferInstance, inferInstance, π, V, hπ, hcomp, hV, hmin, ?_⟩
  intro D' K' _ _ _ _ _ _ π' hπ' V' hV' hmin'
  exact corollary_minimal_dilation_unique hconv hratio hπ hV hmin hπ' hV' hmin'
/-- Corollary 4.7: Under $C^*(\mathbf{W}) = \mathcal{S}$, for the minimal
Cuntz-type dilation $V_{\mathrm{dil}} = (\mathbf{W} \otimes I_{\mathcal{D}}) \oplus \pi(\mathbf{W})$
of $T \in \overline{\mathcal{D}_{g^{-1}}^{\mathrm{pure}}(\mathcal{H})}$:
1. $V_{\mathrm{dil}}$ is pure iff $T$ is pure (iff $\mathcal{K}_\pi = \{0\}$).
2. $V_{\mathrm{dil}}$ is a Cuntz tuple iff $T$ is a Cuntz tuple (iff $\mathcal{D} = \{0\}$). -/
theorem corollary_pure_and_cuntz_dilation_iff {H : Type u} {D K_π : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup D] [InnerProductSpace ℂ D] [CompleteSpace D]
    [NormedAddCommGroup K_π] [InnerProductSpace ℂ K_π] [CompleteSpace K_π]
    (hadm : IsAdmissible b) (hconv : DefectNormConverges b hb)
    (hratio : ∀ i : Fin n, RatioDiffTendstoZero b i) {T : Fin n → (H →L[ℂ] H)}
    (hT_cl : T ∈ closure {S : Fin n → (H →L[ℂ] H) | IsPureTuple b S})
    {π : modelCStarAlg b hb →⋆ₐ[ℂ] (K_π →L[ℂ] K_π)} (hπ : IsCuntzRep π)
    {V : H →ₗᵢ[ℂ] WithLp 2 (HilbertTensor ℂ (FullFockSpace n) D × K_π)}
    (hV : ∀ i : Fin n, V.toContinuousLinearMap ∘L (T i)† =
      (directSumTuple (tensorModel b hb D) (repTuple π) i)† ∘L V.toContinuousLinearMap)
    (hmin : (Submodule.span ℂ {z | ∃ (α : FreeMonoid (Fin n)) (ξ : H),
      wordOp (directSumTuple (tensorModel b hb D) (repTuple π)) α (V ξ) = z}).topologicalClosure
      = ⊤) :
    (IsPureTuple b (directSumTuple (tensorModel b hb D) (repTuple π)) ↔ IsPureTuple b T) ∧
    (IsPureTuple b T ↔ Subsingleton K_π) ∧
    (IsCuntzTuple b (directSumTuple (tensorModel b hb D) (repTuple π)) ↔ IsCuntzTuple b T) ∧
    (IsCuntzTuple b T ↔ Subsingleton D) := by
  obtain ⟨hS_pure_iff, hS_cuntz_iff⟩ := directSum_pure_and_cuntz_iff (hb := hb) (D := D) hadm hπ
  have hpure_sub : IsPureTuple b T → Subsingleton K_π := fun hTp ↦ by
    have := (isClosed_defectSpace b T).completeSpace_coe
    let π₀ : modelCStarAlg b hb →⋆ₐ[ℂ] ((⊥ : Submodule ℂ H) →L[ℂ] (⊥ : Submodule ℂ H)) :=
      { toFun := fun _ ↦ 0, map_one' := Subsingleton.elim _ _, map_mul' := fun _ _ ↦ by simp,
        map_zero' := rfl, map_add' := fun _ _ ↦ by simp,
        commutes' := fun _ ↦ Subsingleton.elim _ _, map_star' := fun _ ↦ Subsingleton.elim _ _ }
    have hπ₀ : IsCuntzRep π₀ := (isCuntzRep_iff π₀).mpr <| (hasDefectOp_iff_inner b _ _).mpr
      fun x _ ↦ by have hx : x = 0 := Subsingleton.elim _ _; subst hx; simp
    let inlD : HilbertTensor ℂ (FullFockSpace n) (defectSpace b T) ≃ₗᵢ[ℂ]
        WithLp 2 (HilbertTensor ℂ (FullFockSpace n) (defectSpace b T) × (⊥ : Submodule ℂ H)) :=
      { toFun := fun x ↦ WithLp.toLp 2 (x, 0), invFun := fun z ↦ z.fst,
        map_add' := fun _ _ ↦ withLpProd_ext' rfl (Subsingleton.elim _ _),
        map_smul' := fun _ _ ↦ withLpProd_ext' rfl (Subsingleton.elim _ _),
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ withLpProd_ext' rfl (Subsingleton.elim _ _),
        norm_map' := fun x ↦ norm_withLp_inl_zero x }
    let Vb := inlD.toLinearIsometry.comp (berezinLinearIsometry b hb T hTp)
    have hVb : ∀ i : Fin n, Vb.toContinuousLinearMap ∘L (T i)† =
        (directSumTuple (tensorModel b hb (defectSpace b T)) (repTuple π₀) i)† ∘L
          Vb.toContinuousLinearMap := fun i ↦ by
      ext1 ξ; rw [comp_apply, comp_apply, directSumTuple_apply, directSumOp_adjoint,
        directSumOp_apply]; refine withLpProd_ext' ?_ (Subsingleton.elim _ _)
      change berezinLinearIsometry b hb T hTp ((T i).adjoint ξ) =
        (tensorModel b hb (defectSpace b T) i).adjoint (berezinLinearIsometry b hb T hTp ξ)
      rw [← repTuple_modelTensorRep, repTuple_apply, modelTensorRep_apply, adjoint_mapL_id_right]
      exact DFunLike.congr_fun (berezinLinearIsometry_intertwines b hb T hTp i) ξ
    have hVb_min : (Submodule.span ℂ {z | ∃ (α : FreeMonoid (Fin n)) (ξ : H),
        wordOp (directSumTuple (tensorModel b hb (defectSpace b T)) (repTuple π₀)) α (Vb ξ) =
          z}).topologicalClosure = ⊤ := by
      have hbm := ((isMinimalDilation_iff b hb T _).mp
        (isMinimalDilation_berezinLinearIsometry hadm hTp)).2
      rw [cyclicSpan_def] at hbm; rw [eq_top_iff]; intro z _
      obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp
        (show z.fst ∈ (Submodule.span ℂ {w | ∃ (α : FreeMonoid (Fin n)) (m : _),
          m ∈ LinearMap.range (berezinLinearIsometry b hb T hTp).toLinearMap ∧
          w = wordOp (tensorModel b hb (defectSpace b T)) α m}).topologicalClosure by
          rw [hbm]; trivial)
      have hmap : ∀ w ∈ Submodule.span ℂ {w | ∃ (α : FreeMonoid (Fin n)) (m : _),
            m ∈ LinearMap.range (berezinLinearIsometry b hb T hTp).toLinearMap ∧
            w = wordOp (tensorModel b hb (defectSpace b T)) α m}, inlD w ∈ Submodule.span ℂ
              {z | ∃ (α : FreeMonoid (Fin n)) (ξ : H),
                wordOp (directSumTuple (tensorModel b hb (defectSpace b T)) (repTuple π₀)) α
                  (Vb ξ) = z} := fun w hw ↦
        Submodule.span_induction
          (by
            rintro _ ⟨α, _, ⟨ξ, rfl⟩, rfl⟩
            exact Submodule.subset_span ⟨α, ξ, withLpProd_ext'
              (by rw [wordOp_directSumTuple, directSumOp_apply]; rfl) (Subsingleton.elim _ _)⟩)
          (map_zero inlD ▸ zero_mem _) (fun _ _ _ _ hx hy ↦ map_add inlD _ _ ▸ add_mem hx hy)
          (fun c _ _ hx ↦ map_smul inlD c _ ▸ Submodule.smul_mem _ c hx) hw
      rw [show z = inlD z.fst from withLpProd_ext' rfl (Subsingleton.elim _ _)]
      exact (Submodule.isClosed_topologicalClosure _).mem_of_tendsto
        (inlD.continuous.continuousAt.tendsto.comp hlim)
        (Eventually.of_forall fun m ↦ Submodule.le_topologicalClosure _ (hmap (u m) (hu m)))
    obtain ⟨_, Γ, _, _⟩ :=
      corollary_minimal_dilation_unique hconv hratio hπ hV hmin hπ₀ hVb hVb_min
    exact Γ.toEquiv.subsingleton
  have hcuntz_sub : IsCuntzTuple b T → Subsingleton D := fun hTc ↦ by
    have := (isClosed_defectSpace b T).completeSpace_coe
    obtain ⟨_, K₂, _, _, _, π₂, V₂, hπ₂, _, hV₂, _, hcyc₂⟩ := theorem_dilation hadm hconv hT_cl
    obtain ⟨U, _, _, _⟩ := corollary_minimal_dilation_unique hconv hratio hπ hV hmin hπ₂ hV₂
      (wordSpan_eq_top_of_starCyclic_directSum hconv hratio hV₂ hcyc₂)
    have hDsub : Subsingleton (defectSpace b T) := ⟨fun x y ↦ Subtype.ext <| by
      have hbot : defectSpace b T = ⊥ := by
        rw [defectSpace_def, ((isCuntzTuple_iff b T).mp hTc).2]; simp
      exact ((Submodule.mem_bot ℂ).mp (hbot ▸ x.2)).trans
        ((Submodule.mem_bot ℂ).mp (hbot ▸ y.2)).symm⟩
    exact U.toEquiv.subsingleton
  refine ⟨⟨fun hSp ↦ isPureTuple_of_isometry_intertwine' hSp V hV,
      fun hTp ↦ hS_pure_iff.mpr (hpure_sub hTp)⟩,
    ⟨hpure_sub, fun hsub ↦ isPureTuple_of_isometry_intertwine' (hS_pure_iff.mpr hsub) V hV⟩,
    ⟨fun hSc ↦ isCuntzTuple_of_isometry_intertwine' hSc V hV,
      fun hTc ↦ hS_cuntz_iff.mpr (hcuntz_sub hTc)⟩,
    ⟨hcuntz_sub, fun hsub ↦ isCuntzTuple_of_isometry_intertwine' (hS_cuntz_iff.mpr hsub) V hV⟩⟩
end UniquenessAndSpecialCases
end Papers.arxiv_2404_09073
