module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wojciech Paupa, Piotr M. Sołtan,
   "Invariants of the quantum graph of the partial trace", arXiv:2408.16858 (v1),
   https://arxiv.org/abs/2408.16858v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorSpace.OperatorSystem
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
public import Papers.arxiv_2408_16858.KetBraAndTrace
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Quantum Confusability Graphs, Strong Products, and Unitary Transport

This module formalizes the quantum confusability graph of a quantum channel, its Kraus-operator
independence, the classical-channel specialization, strong products, and unitary transport of
operator systems from Section 1 of Wojciech Paupa and Piotr M. Sołtan, *Invariants of the quantum
graph of the partial trace* (`arXiv:2408.16858v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2408_16858.opTrace_eq_zero_of_mem_hsOrthogonal`
- `Papers.arxiv_2408_16858.krausOperatorSystem`
- `Papers.arxiv_2408_16858.krausOperatorSystem_eq_of_channel_eq`
- `Papers.arxiv_2408_16858.classicalChannelKraus`
- `Papers.arxiv_2408_16858.krausOperatorSystem_classicalChannelKraus`
- `Papers.arxiv_2408_16858.strongProduct`
- `Papers.arxiv_2408_16858.hsOrthogonal_strongProduct_top`
- `Papers.arxiv_2408_16858.krausOperatorSystem_kronecker`
- `Papers.arxiv_2408_16858.mapOperatorSubsystem`

## Source correspondence

- `main.tex`, lines 87–118 and 136.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_16858

open scoped InnerProductSpace TensorProduct

/-- Every operator in the Hilbert–Schmidt orthogonal complement of an operator system has trace
zero, since $\mathds{1} \in S$. -/
theorem opTrace_eq_zero_of_mem_hsOrthogonal {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    {S : OperatorSubsystem (H →L[ℂ] H)} {T : H →L[ℂ] H} (hT : T ∈ hsOrthogonal S.carrier) :
    opTrace T = 0 := by
  have h1 := mem_hsOrthogonal_iff.mp hT 1 S.one_mem'
  simpa [hilbertSchmidtInner_def] using h1

/-! ### Quantum confusability graph of Kraus operators -/

section KrausConfusability

variable {H K' : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [NormedAddCommGroup K'] [InnerProductSpace ℂ K'] [FiniteDimensional ℂ K']

/-- The quantum confusability graph $S_{\mathcal{N}} = \mathrm{span}\{K_i^* K_j \mid i, j\}
\subset B(\mathscr{H})$ associated to a trace-preserving Kraus family $\{K_i\}_{i \in \iota}$
satisfying $\sum_i K_i^* K_i = \mathds{1}$. -/
noncomputable def krausOperatorSystem {ι : Type*} [Fintype ι]
    (K : ι → (H →L[ℂ] K'))
    (hK : (∑ i : ι, (K i).adjoint ∘L K i) = ContinuousLinearMap.id ℂ H) :
    OperatorSubsystem (H →L[ℂ] H) where
  carrier := Submodule.span ℂ { X : H →L[ℂ] H | ∃ i j : ι, (K i).adjoint ∘L K j = X }
  one_mem' := by
    change (ContinuousLinearMap.id ℂ H : H →L[ℂ] H) ∈ _
    rw [← hK]
    exact sum_mem fun i _ ↦ Submodule.subset_span ⟨i, i, rfl⟩
  star_mem' {X} hX := by
    refine Submodule.span_induction ?_ (by simp)
      (fun A B _ _ hA hB ↦ by rw [star_add]; exact add_mem hA hB)
      (fun c A _ hA ↦ by rw [star_smul]; exact Submodule.smul_mem _ (star c) hA) hX
    rintro _ ⟨i, j, rfl⟩
    change ((K i).adjoint ∘L K j).adjoint ∈ _
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
    exact Submodule.subset_span ⟨j, i, rfl⟩

@[simp, grind =]
theorem mem_krausOperatorSystem_iff {ι : Type*} [Fintype ι]
    (K : ι → (H →L[ℂ] K'))
    (hK : (∑ i : ι, (K i).adjoint ∘L K i) = ContinuousLinearMap.id ℂ H)
    (X : H →L[ℂ] H) :
    X ∈ krausOperatorSystem K hK ↔
      X ∈ Submodule.span ℂ { Y : H →L[ℂ] H | ∃ i j : ι, (K i).adjoint ∘L K j = Y } :=
  Iff.rfl

private theorem sum_kraus_quad_swap {α : Type*} [Fintype α]
    (b : Fin (Module.finrank ℂ H) → H) (v : Fin (Module.finrank ℂ H) → K')
    (F : α → H →L[ℂ] K') :
    (∑ a : α, ∑ q, ∑ r, ⟪v q, (F a ∘L ketBra (b q) (b r) ∘L (F a).adjoint) (v r)⟫_ℂ) =
      ∑ q, ∑ r, ⟪v q, (∑ a : α, F a ∘L ketBra (b q) (b r) ∘L (F a).adjoint) (v r)⟫_ℂ := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [sum_apply, inner_sum]

private theorem span_kraus_le_of_channel_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (K : ι → (H →L[ℂ] K')) (L : κ → (H →L[ℂ] K'))
    (hEq : ∀ A : H →L[ℂ] H,
      (∑ i : ι, K i ∘L A ∘L (K i).adjoint) = ∑ j : κ, L j ∘L A ∘L (L j).adjoint) :
    Submodule.span ℂ (Set.range L) ≤ Submodule.span ℂ (Set.range K) := by
  rw [Submodule.span_le]
  rintro _ ⟨j₀, rfl⟩
  by_contra hj₀
  have hproj : Module.Projective ℂ ((H →L[ℂ] K') ⧸ Submodule.span ℂ (Set.range K)) :=
    Module.Projective.of_basis (Module.Basis.ofVectorSpace ℂ _)
  obtain ⟨φ, hφ_ne, hφ_ker⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hj₀ hproj
  let b := stdOrthonormalBasis ℂ H
  let c := stdOrthonormalBasis ℂ K'
  let v : Fin (Module.finrank ℂ H) → K' := fun q ↦
    ∑ p, star (φ (ketBra (c p) (b q))) • c p
  have hφ_inner (M : H →L[ℂ] K') : φ M = ∑ q, ⟪v q, M (b q)⟫_ℂ := by
    have hlin : φ M = ∑ p, ∑ q, ⟪c p, M (b q)⟫_ℂ * φ (ketBra (c p) (b q)) := by
      conv_lhs => rw [eq_sum_ketBra_orthonormalBasis c b M]
      simp [map_sum, map_smul, smul_eq_mul]
    rw [hlin, Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    simp only [v, sum_inner, inner_smul_left, starRingEnd_apply, star_star]
    exact Finset.sum_congr rfl fun p _ ↦ mul_comm _ _
  have hchan (M : H →L[ℂ] K') :
      (‖φ M‖ ^ 2 : ℂ) =
        ∑ q, ∑ r, ⟪v q, (M ∘L ketBra (b q) (b r) ∘L M.adjoint) (v r)⟫_ℂ := by
    have hnorm : (‖φ M‖ ^ 2 : ℂ) = φ M * star (φ M) := by
      rw [RCLike.star_def, RCLike.mul_conj]; norm_cast
    rw [hnorm, hφ_inner M, star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, ketBra_apply, map_smul, inner_smul_right]
    rw [RCLike.star_def, inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_right, mul_comm]
  have hsq : (∑ i : ι, ‖φ (K i)‖ ^ 2) = ∑ j : κ, ‖φ (L j)‖ ^ 2 := by
    have hC : (∑ i : ι, (‖φ (K i)‖ ^ 2 : ℂ)) = ∑ j : κ, (‖φ (L j)‖ ^ 2 : ℂ) := by
      simp_rw [hchan]
      rw [sum_kraus_quad_swap b v K, sum_kraus_quad_swap b v L]
      refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
      rw [hEq (ketBra (b q) (b r))]
    exact Complex.ofReal_injective (by simpa using hC)
  have hK_zero : (∑ i : ι, ‖φ (K i)‖ ^ 2) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hi : K i ∈ Submodule.span ℂ (Set.range K) := Submodule.subset_span ⟨i, rfl⟩
    have hmem : φ (K i) ∈ Submodule.map φ (Submodule.span ℂ (Set.range K)) :=
      Submodule.mem_map_of_mem hi
    rw [hφ_ker, Submodule.mem_bot] at hmem
    simp [hmem]
  rw [hK_zero] at hsq
  have hL_zero := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg _)).mp hsq.symm
  exact hφ_ne (norm_eq_zero.mp (sq_eq_zero_iff.mp (hL_zero j₀ (Finset.mem_univ j₀))))

private theorem span_adjoint_comp_le_of_span_le {α β : Type*}
    (M : α → (H →L[ℂ] K')) (N : β → (H →L[ℂ] K'))
    (hMN : Submodule.span ℂ (Set.range N) ≤ Submodule.span ℂ (Set.range M)) :
    Submodule.span ℂ { X : H →L[ℂ] H | ∃ p q : β, (N p).adjoint ∘L N q = X } ≤
      Submodule.span ℂ { X : H →L[ℂ] H | ∃ i j : α, (M i).adjoint ∘L M j = X } := by
  rw [Submodule.span_le]
  rintro _ ⟨p, q, rfl⟩
  have hp : N p ∈ Submodule.span ℂ (Set.range M) := hMN (Submodule.subset_span ⟨p, rfl⟩)
  have hq : N q ∈ Submodule.span ℂ (Set.range M) := hMN (Submodule.subset_span ⟨q, rfl⟩)
  let S := Submodule.span ℂ { X : H →L[ℂ] H | ∃ i j : α, (M i).adjoint ∘L M j = X }
  have hadj_right (i : α) : (M i).adjoint ∘L N q ∈ S := by
    refine Submodule.span_induction ?_ (by simp)
      (fun V₁ V₂ _ _ h₁ h₂ ↦ by
        change (M i).adjoint ∘L (V₁ + V₂) ∈ S
        rw [ContinuousLinearMap.comp_add]; exact S.add_mem h₁ h₂)
      (fun c V _ hV ↦ by
        change (M i).adjoint ∘L (c • V) ∈ S
        rw [ContinuousLinearMap.comp_smul]; exact S.smul_mem c hV) hq
    rintro _ ⟨j, rfl⟩
    exact Submodule.subset_span ⟨i, j, rfl⟩
  refine Submodule.span_induction ?_ (by simp)
    (fun U₁ U₂ _ _ h₁ h₂ ↦ by
      change (U₁ + U₂).adjoint ∘L N q ∈ S
      rw [map_add, ContinuousLinearMap.add_comp]; exact S.add_mem h₁ h₂)
    (fun c U _ hU ↦ by
      change (c • U).adjoint ∘L N q ∈ S
      rw [ContinuousLinearMap.adjoint.map_smulₛₗ, ContinuousLinearMap.smul_comp]
      exact S.smul_mem _ hU) hp
  rintro _ ⟨i, rfl⟩
  exact hadj_right i

/-- The operator system $S_{\mathcal{N}} = \mathrm{span}\{K_i^* K_j\}$ depends only on the quantum
channel $\mathcal{N}(A) = \sum_i K_i A K_i^*$ and not on the choice of Kraus operators. -/
theorem krausOperatorSystem_eq_of_channel_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (K : ι → (H →L[ℂ] K'))
    (hK : (∑ i : ι, (K i).adjoint ∘L K i) = ContinuousLinearMap.id ℂ H)
    (L : κ → (H →L[ℂ] K'))
    (hL : (∑ j : κ, (L j).adjoint ∘L L j) = ContinuousLinearMap.id ℂ H)
    (hEq : ∀ A : H →L[ℂ] H,
      (∑ i : ι, K i ∘L A ∘L (K i).adjoint) = ∑ j : κ, L j ∘L A ∘L (L j).adjoint) :
    krausOperatorSystem K hK = krausOperatorSystem L hL := by
  refine OperatorSubsystem.ext fun X ↦ ?_
  rw [mem_krausOperatorSystem_iff, mem_krausOperatorSystem_iff]
  exact ⟨fun hX ↦ span_adjoint_comp_le_of_span_le L K
      (span_kraus_le_of_channel_eq L K fun A ↦ (hEq A).symm) hX,
    fun hX ↦ span_adjoint_comp_le_of_span_le K L
      (span_kraus_le_of_channel_eq K L hEq) hX⟩

/-! ### Classical-channel specialization -/

/-- The Kraus family $K_{x,y} = \sqrt{N(y \mid x)} \, |y\rangle\langle x|$ extending a classical
channel $N(\cdot \mid x)$ on finite sets $X, Y$ to $B(\mathbb{C}^{|X|}) \to B(\mathbb{C}^{|Y|})$. -/
noncomputable def classicalChannelKraus {X Y : Type*} [Fintype X] [Fintype Y]
    (N : X → Y → ℝ) :
    X × Y → (EuclideanSpace ℂ X →L[ℂ] EuclideanSpace ℂ Y) :=
  fun xy ↦ (Real.sqrt (N xy.1 xy.2) : ℂ) •
    ketBra (EuclideanSpace.basisFun Y ℂ xy.2) (EuclideanSpace.basisFun X ℂ xy.1)

theorem classicalChannelKraus_def {X Y : Type*} [Fintype X] [Fintype Y]
    (N : X → Y → ℝ) (xy : X × Y) :
    classicalChannelKraus N xy = (Real.sqrt (N xy.1 xy.2) : ℂ) •
      ketBra (EuclideanSpace.basisFun Y ℂ xy.2) (EuclideanSpace.basisFun X ℂ xy.1) := by rfl

theorem sum_adjoint_comp_classicalChannelKraus {X Y : Type*} [Fintype X] [Fintype Y]
    (N : X → Y → ℝ) (hN_nonneg : ∀ x y, 0 ≤ N x y) (hN_sum : ∀ x, ∑ y : Y, N x y = 1) :
    (∑ xy : X × Y, (classicalChannelKraus N xy).adjoint ∘L classicalChannelKraus N xy) =
      ContinuousLinearMap.id ℂ (EuclideanSpace ℂ X) := by
  classical
  let eX := EuclideanSpace.basisFun X ℂ
  let eY := EuclideanSpace.basisFun Y ℂ
  have hterm (x : X) (y : Y) :
      (classicalChannelKraus N (x, y)).adjoint ∘L classicalChannelKraus N (x, y) =
        (N x y : ℂ) • ketBra (eX x) (eX x) := by
    rw [classicalChannelKraus_def, ContinuousLinearMap.adjoint.map_smulₛₗ,
      ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp, adjoint_ketBra,
      ketBra_comp_ketBra, orthonormal_iff_ite.mp eY.orthonormal y y, ite_eq_left_iff.mpr (by simp),
      one_smul, smul_smul, starRingEnd_apply, Complex.star_def, Complex.conj_ofReal,
      ← Complex.ofReal_mul, Real.mul_self_sqrt (hN_nonneg x y)]
  rw [Fintype.sum_prod_type]
  simp_rw [hterm]
  have hinner (x : X) : (∑ y : Y, (N x y : ℂ) • ketBra (eX x) (eX x)) = ketBra (eX x) (eX x) := by
    rw [← Finset.sum_smul, ← Complex.ofReal_sum, hN_sum x, Complex.ofReal_one, one_smul]
  simp_rw [hinner]
  exact sum_ketBra_orthonormalBasis eX

/-- The quantum confusability graph of the classical-channel extension `classicalChannelKraus N`
is $\mathrm{span}\{|x\rangle\langle x'| \mid \exists y,\, N(y\mid x) > 0 \land N(y\mid x') > 0\}$,
carrying exactly the confusability graph of $N$. -/
theorem krausOperatorSystem_classicalChannelKraus {X Y : Type*} [Fintype X] [Fintype Y]
    (N : X → Y → ℝ) (hN_nonneg : ∀ x y, 0 ≤ N x y) (hN_sum : ∀ x, ∑ y : Y, N x y = 1) :
    (krausOperatorSystem (classicalChannelKraus N)
      (sum_adjoint_comp_classicalChannelKraus N hN_nonneg hN_sum)).carrier =
      Submodule.span ℂ { Z : EuclideanSpace ℂ X →L[ℂ] EuclideanSpace ℂ X |
        ∃ x x' : X, (∃ y : Y, 0 < N x y ∧ 0 < N x' y) ∧
          ketBra (EuclideanSpace.basisFun X ℂ x) (EuclideanSpace.basisFun X ℂ x') = Z } := by
  classical
  let eX := EuclideanSpace.basisFun X ℂ
  let eY := EuclideanSpace.basisFun Y ℂ
  have hprod (x₁ x₂ : X) (y₁ y₂ : Y) :
      (classicalChannelKraus N (x₁, y₁)).adjoint ∘L classicalChannelKraus N (x₂, y₂) =
        if y₁ = y₂ then ((Real.sqrt (N x₁ y₁) * Real.sqrt (N x₂ y₂) : ℝ) : ℂ) •
          ketBra (eX x₁) (eX x₂) else 0 := by
    rw [classicalChannelKraus_def, classicalChannelKraus_def,
      ContinuousLinearMap.adjoint.map_smulₛₗ, ContinuousLinearMap.comp_smul,
      ContinuousLinearMap.smul_comp, adjoint_ketBra, ketBra_comp_ketBra]
    by_cases hy : y₁ = y₂
    · subst hy
      rw [ite_eq_left_iff.mpr (by simp),
        orthonormal_iff_ite.mp eY.orthonormal y₁ y₁, ite_eq_left_iff.mpr (by simp), one_smul,
        smul_smul, starRingEnd_apply, Complex.star_def, Complex.conj_ofReal,
        Complex.ofReal_mul, mul_comm]
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hy h).elim),
        orthonormal_iff_ite.mp eY.orthonormal y₁ y₂,
        ite_eq_right_iff.mpr (fun h ↦ (hy h).elim), zero_smul, smul_zero, smul_zero]
  rw [krausOperatorSystem]
  dsimp only
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩, rfl⟩
    rw [hprod x₁ x₂ y₁ y₂]
    split_ifs with hy
    · subst hy
      by_cases hpos : 0 < N x₁ y₁ ∧ 0 < N x₂ y₁
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x₁, x₂, ⟨y₁, hpos⟩, rfl⟩)
      · have hzero : Real.sqrt (N x₁ y₁) * Real.sqrt (N x₂ y₁) = 0 := by
          rcases not_and_or.mp hpos with h1 | h2
          · rw [Real.sqrt_eq_zero'.mpr (not_lt.mp h1), zero_mul]
          · rw [Real.sqrt_eq_zero'.mpr (not_lt.mp h2), mul_zero]
        simp [hzero]
    · exact Submodule.zero_mem _
  · rw [Submodule.span_le]
    rintro _ ⟨x₁, x₂, ⟨y, hy₁, hy₂⟩, rfl⟩
    have hc : ((Real.sqrt (N x₁ y) * Real.sqrt (N x₂ y) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast mul_ne_zero (Real.sqrt_pos.mpr hy₁).ne' (Real.sqrt_pos.mpr hy₂).ne'
    have hmem : ((Real.sqrt (N x₁ y) * Real.sqrt (N x₂ y) : ℝ) : ℂ) •
        ketBra (eX x₁) (eX x₂) ∈
        Submodule.span ℂ { Z | ∃ p q : X × Y,
          (classicalChannelKraus N p).adjoint ∘L classicalChannelKraus N q = Z } := by
      have h1 := hprod x₁ x₂ y y
      simp only [↓reduceIte] at h1
      rw [← h1]
      exact Submodule.subset_span ⟨(x₁, y), (x₂, y), rfl⟩
    have hsmul := Submodule.smul_mem _ ((Real.sqrt (N x₁ y) * Real.sqrt (N x₂ y) : ℝ) : ℂ)⁻¹ hmem
    rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at hsmul

end KrausConfusability

/-! ### Strong product and isometric transport of operator systems -/

section StrongProductAndTransport

private theorem mapL_sum_left {H₁ H₂ ι : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (s : Finset ι) (f : ι → H₁ →L[ℂ] H₁) (B : H₂ →L[ℂ] H₂) :
    TensorProduct.mapL (∑ i ∈ s, f i) B = ∑ i ∈ s, TensorProduct.mapL (f i) B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, TensorProduct.mapL_add_left, ih]

variable {H₁ H₂ H₃ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [FiniteDimensional ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [FiniteDimensional ℂ H₂]
  [NormedAddCommGroup H₃] [InnerProductSpace ℂ H₃] [FiniteDimensional ℂ H₃]

/-- The strong product $S_1 \otimes S_2 \subset B(\mathscr{H}_1 \otimes \mathscr{H}_2)$ of two
operator systems $S_1 \subset B(\mathscr{H}_1)$ and $S_2 \subset B(\mathscr{H}_2)$. -/
noncomputable def strongProduct
    (S₁ : OperatorSubsystem (H₁ →L[ℂ] H₁))
    (S₂ : OperatorSubsystem (H₂ →L[ℂ] H₂)) :
    OperatorSubsystem ((H₁ ⊗[ℂ] H₂) →L[ℂ] (H₁ ⊗[ℂ] H₂)) where
  carrier := Submodule.span ℂ
    { Z : (H₁ ⊗[ℂ] H₂) →L[ℂ] (H₁ ⊗[ℂ] H₂) |
      ∃ A : H₁ →L[ℂ] H₁, A ∈ S₁ ∧ ∃ B : H₂ →L[ℂ] H₂, B ∈ S₂ ∧ TensorProduct.mapL A B = Z }
  one_mem' := by
    have h1 : TensorProduct.mapL (1 : H₁ →L[ℂ] H₁) (1 : H₂ →L[ℂ] H₂) = 1 :=
      TensorProduct.mapL_id_id
    rw [← h1]
    exact Submodule.subset_span ⟨1, S₁.one_mem', 1, S₂.one_mem', rfl⟩
  star_mem' {Z} hZ := by
    refine Submodule.span_induction ?_ (by simp)
      (fun U V _ _ hU hV ↦ by rw [star_add]; exact add_mem hU hV)
      (fun c U _ hU ↦ by rw [star_smul]; exact Submodule.smul_mem _ (star c) hU) hZ
    rintro _ ⟨A, hA, B, hB, rfl⟩
    change (TensorProduct.mapL A B).adjoint ∈ _
    rw [TensorProduct.adjoint_mapL]
    exact Submodule.subset_span ⟨star A, S₁.star_mem' hA, star B, S₂.star_mem' hB, rfl⟩

theorem mem_strongProduct_tmul
    {S₁ : OperatorSubsystem (H₁ →L[ℂ] H₁)} {S₂ : OperatorSubsystem (H₂ →L[ℂ] H₂)}
    {A : H₁ →L[ℂ] H₁} (hA : A ∈ S₁) {B : H₂ →L[ℂ] H₂} (hB : B ∈ S₂) :
    TensorProduct.mapL A B ∈ strongProduct S₁ S₂ :=
  Submodule.subset_span ⟨A, hA, B, hB, rfl⟩

theorem mem_hsOrthogonal_strongProduct_iff
    {S₁ : OperatorSubsystem (H₁ →L[ℂ] H₁)} {S₂ : OperatorSubsystem (H₂ →L[ℂ] H₂)}
    {X : (H₁ ⊗[ℂ] H₂) →L[ℂ] (H₁ ⊗[ℂ] H₂)} :
    X ∈ hsOrthogonal (strongProduct S₁ S₂).carrier ↔
      ∀ A ∈ S₁, ∀ B ∈ S₂, hilbertSchmidtInner (TensorProduct.mapL A B) X = 0 := by
  change X ∈ hsOrthogonal (Submodule.span ℂ _) ↔ _
  rw [hsOrthogonal_span_iff]
  constructor
  · exact fun h A hA B hB ↦ h _ ⟨A, hA, B, hB, rfl⟩
  · rintro h _ ⟨A, hA, B, hB, rfl⟩
    exact h A hA B hB

/-- Every operator in $B(\mathscr{H}_1 \otimes \mathscr{H}_2)$ is a linear combination of elementary
tensor operators $A \otimes B$, so $B(\mathscr{H}_1) \otimes B(\mathscr{H}_2) =
B(\mathscr{H}_1 \otimes \mathscr{H}_2)$. -/
@[simp]
theorem strongProduct_top_top :
    strongProduct (⊤ : OperatorSubsystem (H₁ →L[ℂ] H₁))
      (⊤ : OperatorSubsystem (H₂ →L[ℂ] H₂)) = ⊤ := by
  ext X
  simp only [OperatorSubsystem.mem_top, iff_true]
  let b₁ := stdOrthonormalBasis ℂ H₁
  let b₂ := stdOrthonormalBasis ℂ H₂
  let b := b₁.tensorProduct b₂
  rw [eq_sum_ketBra_orthonormalBasis b b X]
  refine sum_mem fun p _ ↦ sum_mem fun q _ ↦ Submodule.smul_mem _ _ ?_
  have hb : ketBra (b p) (b q) =
      TensorProduct.mapL (ketBra (b₁ p.1) (b₁ q.1)) (ketBra (b₂ p.2) (b₂ q.2)) := by
    rw [mapL_ketBra, OrthonormalBasis.tensorProduct_apply', OrthonormalBasis.tensorProduct_apply']
  rw [hb]
  exact mem_strongProduct_tmul (OperatorSubsystem.mem_top _) (OperatorSubsystem.mem_top _)

/-- The strong product of Kraus operator systems equals the Kraus operator system of the tensor
product channel $\Phi_1 \otimes \Phi_2$. -/
theorem krausOperatorSystem_kronecker {K₁' K₂' : Type*}
    [NormedAddCommGroup K₁'] [InnerProductSpace ℂ K₁'] [FiniteDimensional ℂ K₁']
    [NormedAddCommGroup K₂'] [InnerProductSpace ℂ K₂'] [FiniteDimensional ℂ K₂']
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (K : ι → (H₁ →L[ℂ] K₁')) (hK : (∑ i, (K i).adjoint ∘L K i) = ContinuousLinearMap.id ℂ H₁)
    (L : κ → (H₂ →L[ℂ] K₂')) (hL : (∑ j, (L j).adjoint ∘L L j) = ContinuousLinearMap.id ℂ H₂)
    (hKL : (∑ p : ι × κ, (TensorProduct.mapL (K p.1) (L p.2)).adjoint ∘L
        TensorProduct.mapL (K p.1) (L p.2)) = ContinuousLinearMap.id ℂ (H₁ ⊗[ℂ] H₂)) :
    strongProduct (krausOperatorSystem K hK) (krausOperatorSystem L hL) =
      krausOperatorSystem (fun p : ι × κ ↦ TensorProduct.mapL (K p.1) (L p.2)) hKL := by
  have hprod (i₁ i₂ : ι) (j₁ j₂ : κ) :
      (TensorProduct.mapL (K i₁) (L j₁)).adjoint ∘L TensorProduct.mapL (K i₂) (L j₂) =
        TensorProduct.mapL ((K i₁).adjoint ∘L K i₂) ((L j₁).adjoint ∘L L j₂) := by
    rw [TensorProduct.adjoint_mapL, ← TensorProduct.mapL_comp]
  apply OperatorSubsystem.ext
  intro X
  change X ∈ (strongProduct (krausOperatorSystem K hK) (krausOperatorSystem L hL)).carrier ↔
    X ∈ (krausOperatorSystem (fun p : ι × κ ↦ TensorProduct.mapL (K p.1) (L p.2)) hKL).carrier
  constructor
  · intro hX
    rw [strongProduct] at hX
    refine Submodule.span_induction ?_ (by simp)
      (fun U V _ _ hU hV ↦ add_mem hU hV)
      (fun c U _ hU ↦ Submodule.smul_mem _ c hU) hX
    rintro _ ⟨A, hA, B, hB, rfl⟩
    rw [mem_krausOperatorSystem_iff] at hA hB
    let S := (krausOperatorSystem
      (fun p : ι × κ ↦ TensorProduct.mapL (K p.1) (L p.2)) hKL).carrier
    have hB_mem (i₁ i₂ : ι) :
        TensorProduct.mapL ((K i₁).adjoint ∘L K i₂) B ∈ S := by
      refine Submodule.span_induction ?_ (by simp [S])
        (fun B₁ B₂ _ _ h₁ h₂ ↦ by
          change TensorProduct.mapL _ (B₁ + B₂) ∈ S
          rw [TensorProduct.mapL_add_right]; exact S.add_mem h₁ h₂)
        (fun c B₁ _ h₁ ↦ by
          change TensorProduct.mapL _ (c • B₁) ∈ S
          rw [TensorProduct.mapL_smul_right]; exact S.smul_mem c h₁) hB
      rintro _ ⟨j₁, j₂, rfl⟩
      rw [← hprod i₁ i₂ j₁ j₂]
      exact Submodule.subset_span ⟨(i₁, j₁), (i₂, j₂), rfl⟩
    refine Submodule.span_induction ?_ (by simp)
      (fun A₁ A₂ _ _ h₁ h₂ ↦ by
        change TensorProduct.mapL (A₁ + A₂) B ∈ S
        rw [TensorProduct.mapL_add_left]; exact S.add_mem h₁ h₂)
      (fun c A₁ _ h₁ ↦ by
        change TensorProduct.mapL (c • A₁) B ∈ S
        rw [TensorProduct.mapL_smul_left]; exact S.smul_mem c h₁) hA
    rintro _ ⟨i₁, i₂, rfl⟩
    exact hB_mem i₁ i₂
  · intro hX
    rw [krausOperatorSystem] at hX
    refine Submodule.span_induction ?_ (by simp)
      (fun U V _ _ hU hV ↦ add_mem hU hV)
      (fun c U _ hU ↦ Submodule.smul_mem _ c hU) hX
    rintro _ ⟨⟨i₁, j₁⟩, ⟨i₂, j₂⟩, rfl⟩
    rw [hprod i₁ i₂ j₁ j₂]
    have h1 : (K i₁).adjoint ∘L K i₂ ∈ krausOperatorSystem K hK := by
      rw [mem_krausOperatorSystem_iff]; exact Submodule.subset_span ⟨i₁, i₂, rfl⟩
    have h2 : (L j₁).adjoint ∘L L j₂ ∈ krausOperatorSystem L hL := by
      rw [mem_krausOperatorSystem_iff]; exact Submodule.subset_span ⟨j₁, j₂, rfl⟩
    exact mem_strongProduct_tmul h1 h2

/-- The Hilbert–Schmidt orthogonal complement of $S \otimes B(\mathscr{H}_2)$ in
$B(\mathscr{H}_1 \otimes \mathscr{H}_2)$ equals $S^\perp \otimes B(\mathscr{H}_2)$. -/
theorem hsOrthogonal_strongProduct_top (S : OperatorSubsystem (H₁ →L[ℂ] H₁)) :
    hsOrthogonal (strongProduct S (⊤ : OperatorSubsystem (H₂ →L[ℂ] H₂))).carrier =
      Submodule.span ℂ
        { Z : (H₁ ⊗[ℂ] H₂) →L[ℂ] (H₁ ⊗[ℂ] H₂) |
          ∃ T ∈ hsOrthogonal S.carrier, ∃ B : H₂ →L[ℂ] H₂, TensorProduct.mapL T B = Z } := by
  apply le_antisymm
  · intro X hX
    let b₁ := stdOrthonormalBasis ℂ H₁
    let b₂ := stdOrthonormalBasis ℂ H₂
    let b := b₁.tensorProduct b₂
    let block : (Fin (Module.finrank ℂ H₂)) → (Fin (Module.finrank ℂ H₂)) → (H₁ →L[ℂ] H₁) :=
      fun r s ↦ ∑ i, ∑ j, ⟪b (i, r), X (b (j, s))⟫_ℂ • ketBra (b₁ i) (b₁ j)
    have hX_decomp : X = ∑ r, ∑ s, TensorProduct.mapL (block r s) (ketBra (b₂ r) (b₂ s)) := by
      conv_lhs => rw [eq_sum_ketBra_orthonormalBasis b b X]
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      have hswap :
          (∑ i, ∑ r, ∑ j, ∑ s, ⟪b (i, r), X (b (j, s))⟫_ℂ • ketBra (b (i, r)) (b (j, s))) =
            ∑ r, ∑ s, ∑ i, ∑ j, ⟪b (i, r), X (b (j, s))⟫_ℂ • ketBra (b (i, r)) (b (j, s)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        conv_lhs =>
          arg 2; ext i
          rw [Finset.sum_comm]
        rw [Finset.sum_comm]
      rw [hswap]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
      simp only [block, mapL_sum_left]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [TensorProduct.mapL_smul_left, mapL_ketBra, OrthonormalBasis.tensorProduct_apply,
        OrthonormalBasis.tensorProduct_apply]
    rw [hX_decomp]
    refine sum_mem fun r _ ↦ sum_mem fun s _ ↦ Submodule.subset_span ⟨block r s, ?_,
      ketBra (b₂ r) (b₂ s), rfl⟩
    rw [mem_hsOrthogonal_iff]
    intro A hA
    have horth := (mem_hsOrthogonal_strongProduct_iff.mp hX) A hA (ketBra (b₂ r) (b₂ s))
      (OperatorSubsystem.mem_top _)
    rw [hX_decomp] at horth
    have hsum_hs :
        hilbertSchmidtInner (TensorProduct.mapL A (ketBra (b₂ r) (b₂ s)))
            (∑ r', ∑ s', TensorProduct.mapL (block r' s') (ketBra (b₂ r') (b₂ s'))) =
          ∑ r', ∑ s', hilbertSchmidtInner A (block r' s') *
            hilbertSchmidtInner (ketBra (b₂ r) (b₂ s)) (ketBra (b₂ r') (b₂ s')) := by
      rw [hilbertSchmidtInner_def, Finset.mul_sum, opTrace_sum]
      refine Finset.sum_congr rfl fun r' _ ↦ ?_
      rw [Finset.mul_sum, opTrace_sum]
      refine Finset.sum_congr rfl fun s' _ ↦ ?_
      rw [← hilbertSchmidtInner_def, hilbertSchmidtInner_mapL]
    rw [hsum_hs] at horth
    rw [← horth]
    symm
    rw [Finset.sum_eq_single r, Finset.sum_eq_single s]
    · rw [hilbertSchmidtInner_ketBra_left, ketBra_apply, inner_smul_right,
        orthonormal_iff_ite.mp b₂.orthonormal s s, orthonormal_iff_ite.mp b₂.orthonormal r r]
      simp
    · intro s' _ hs'
      have h0 : ⟪b₂ s', b₂ s⟫_ℂ = 0 := by
        rw [orthonormal_iff_ite.mp b₂.orthonormal s' s]; simp [hs']
      rw [hilbertSchmidtInner_ketBra_left, ketBra_apply, inner_smul_right, h0, zero_mul,
        mul_zero]
    · exact fun hs ↦ absurd (Finset.mem_univ s) hs
    · intro r' _ hr'
      refine Finset.sum_eq_zero fun s' _ ↦ ?_
      have h0 : ⟪b₂ r, b₂ r'⟫_ℂ = 0 := by
        rw [orthonormal_iff_ite.mp b₂.orthonormal r r']; simp [hr'.symm]
      rw [hilbertSchmidtInner_ketBra_left, ketBra_apply, inner_smul_right, h0, mul_zero,
        mul_zero]
    · exact fun hr ↦ absurd (Finset.mem_univ r) hr
  · rw [Submodule.span_le]
    rintro _ ⟨T, hT, B, rfl⟩
    change TensorProduct.mapL T B ∈ hsOrthogonal (strongProduct S ⊤).carrier
    rw [mem_hsOrthogonal_strongProduct_iff]
    intro A hA C _
    rw [hilbertSchmidtInner_mapL, mem_hsOrthogonal_iff.mp hT A hA, zero_mul]

/-- Transport of an operator system along a linear isometric equivalence
$U : \mathscr{H}_1 \simeq_{\ell_i} \mathscr{H}_2$ via $A \mapsto U A U^{-1}$. -/
noncomputable def mapOperatorSubsystem (U : H₁ ≃ₗᵢ[ℂ] H₂)
    (S : OperatorSubsystem (H₁ →L[ℂ] H₁)) :
    OperatorSubsystem (H₂ →L[ℂ] H₂) where
  carrier :=
    { carrier := { Y : H₂ →L[ℂ] H₂ |
        (U.symm.toContinuousLinearMap ∘L Y) ∘L U.toContinuousLinearMap ∈ S }
      add_mem' := fun {Y₁ Y₂} h₁ h₂ ↦ by
        simp only [Set.mem_ofPred_eq, ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp]
        exact add_mem h₁ h₂
      zero_mem' := by simp [zero_mem]
      smul_mem' := fun c {Y} hY ↦ by
        simp only [Set.mem_ofPred_eq, ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp]
        exact Submodule.smul_mem _ c hY }
  one_mem' := by
    have h :
        (U.symm.toContinuousLinearMap ∘L (1 : H₂ →L[ℂ] H₂)) ∘L U.toContinuousLinearMap = 1 := by
      ext x; simp
    change (U.symm.toContinuousLinearMap ∘L (1 : H₂ →L[ℂ] H₂)) ∘L U.toContinuousLinearMap ∈ S
    rw [h]; exact S.one_mem'
  star_mem' {Y} hY := by
    have hadj : (U.toContinuousLinearMap).adjoint = U.symm.toContinuousLinearMap := by
      ext y; refine ext_inner_left ℂ fun x ↦ ?_
      rw [ContinuousLinearMap.adjoint_inner_right]
      exact U.inner_map_eq_flip x y
    have hadj' : (U.symm.toContinuousLinearMap).adjoint = U.toContinuousLinearMap := by
      rw [← hadj, ContinuousLinearMap.adjoint_adjoint]
    have hstar : (U.symm.toContinuousLinearMap ∘L star Y) ∘L U.toContinuousLinearMap =
        star ((U.symm.toContinuousLinearMap ∘L Y) ∘L U.toContinuousLinearMap) := by
      change (U.symm.toContinuousLinearMap ∘L Y.adjoint) ∘L U.toContinuousLinearMap =
        ((U.symm.toContinuousLinearMap ∘L Y) ∘L U.toContinuousLinearMap).adjoint
      rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp, hadj, hadj',
        ContinuousLinearMap.comp_assoc]
    change (U.symm.toContinuousLinearMap ∘L star Y) ∘L U.toContinuousLinearMap ∈ S
    rw [hstar]
    exact S.star_mem' hY

@[simp, grind =]
theorem mem_mapOperatorSubsystem_iff (U : H₁ ≃ₗᵢ[ℂ] H₂)
    (S : OperatorSubsystem (H₁ →L[ℂ] H₁)) (Y : H₂ →L[ℂ] H₂) :
    Y ∈ mapOperatorSubsystem U S ↔
      (U.symm.toContinuousLinearMap ∘L Y) ∘L U.toContinuousLinearMap ∈ S :=
  Iff.rfl

theorem mem_hsOrthogonal_mapOperatorSubsystem_iff (U : H₁ ≃ₗᵢ[ℂ] H₂)
    (S : OperatorSubsystem (H₁ →L[ℂ] H₁)) (Y : H₂ →L[ℂ] H₂) :
    Y ∈ hsOrthogonal (mapOperatorSubsystem U S).carrier ↔
      (U.symm.toContinuousLinearMap ∘L Y) ∘L U.toContinuousLinearMap ∈ hsOrthogonal S.carrier := by
  have hadj : (U.toContinuousLinearMap).adjoint = U.symm.toContinuousLinearMap := by
    ext y; refine ext_inner_left ℂ fun x ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact U.inner_map_eq_flip x y
  have hadj' : (U.symm.toContinuousLinearMap).adjoint = U.toContinuousLinearMap := by
    rw [← hadj, ContinuousLinearMap.adjoint_adjoint]
  have hinner (A : H₁ →L[ℂ] H₁) :
      hilbertSchmidtInner ((U.toContinuousLinearMap ∘L A) ∘L U.symm.toContinuousLinearMap) Y =
        hilbertSchmidtInner A
          ((U.symm.toContinuousLinearMap ∘L Y) ∘L U.toContinuousLinearMap) := by
    rw [hilbertSchmidtInner_def, hilbertSchmidtInner_def]
    change opTrace ((((U.toContinuousLinearMap ∘L A) ∘L
        U.symm.toContinuousLinearMap).adjoint) ∘L Y) =
      opTrace (A.adjoint ∘L ((U.symm.toContinuousLinearMap ∘L Y) ∘L U.toContinuousLinearMap))
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp, hadj, hadj']
    have hcomp : ((U.toContinuousLinearMap ∘L (A.adjoint ∘L U.symm.toContinuousLinearMap)) ∘L Y) =
        U.toContinuousLinearMap ∘L (A.adjoint ∘L U.symm.toContinuousLinearMap ∘L Y) := by
      ext y; simp
    rw [hcomp, opTrace_comp_comm]
    rfl
  rw [mem_hsOrthogonal_iff, mem_hsOrthogonal_iff]
  constructor
  · intro h A hA
    rw [← hinner A]
    refine h _ ?_
    rw [OperatorSubsystem.mem_carrier, mem_mapOperatorSubsystem_iff]
    have hA' : (U.symm.toContinuousLinearMap ∘L
        ((U.toContinuousLinearMap ∘L A) ∘L U.symm.toContinuousLinearMap)) ∘L
        U.toContinuousLinearMap = A := by ext x; simp
    rw [hA']; exact hA
  · intro h B hB
    have hB_eq : B = (U.toContinuousLinearMap ∘L
        ((U.symm.toContinuousLinearMap ∘L B) ∘L U.toContinuousLinearMap)) ∘L
        U.symm.toContinuousLinearMap := by ext y; simp
    rw [hB_eq, hinner]
    exact h _ ((mem_mapOperatorSubsystem_iff U S B).mp (OperatorSubsystem.mem_carrier.mp hB))

end StrongProductAndTransport

end Papers.arxiv_2408_16858
