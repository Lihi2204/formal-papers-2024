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

public import Papers.arxiv_2404_09073.Defs
public import PaperLib.Analysis.CStarAlgebra.Irreducible
public import PaperLib.Analysis.CStarAlgebra.Calkin
public import PaperLib.Analysis.Fredholm.CalkinAlgebra

import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.InnerProductSpace.RankOne
import TauCeti.Analysis.Normed.Lp.Diagonal.Basic

/-!
# Structure of the Model $C^*$-Algebra $C^*(\mathbf{W})$

Irreducibility, tensor-multiplicity classification, compact-operator inclusion, unique minimal
nonzero closed two-sided ideal property, and closed linear span characterization of
$C^*(\mathbf{W})$ on $F^2(H_n)$, verified under standard Lean axioms.

## Source correspondence

* Gelu Popescu, *Noncommutative domains, universal operator models, and operator algebras, II*,
  `arXiv:2404.09073v1`: `\label{irreducible}` and `\label{compact}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_09073

open Filter Topology
open ContinuousLinearMap (adjoint_comp adjoint_adjoint adjoint_inner_left adjoint_inner_right
  star_eq_adjoint isSelfAdjoint_iff' toSpanSingleton smulRightL compactTwoSidedIdeal
  mem_compactTwoSidedIdeal_iff coe_compactTwoSidedIdeal_eq_closure_hasFiniteRange
  instIsClosedCompactTwoSidedIdeal one_mem_compactTwoSidedIdeal_iff
  exists_hasFiniteRange_norm_sub_le)
open InnerProductSpace (rankOne rankOne_apply)
open Submodule (topologicalClosure_minimal span_le)
open Finset (le_max' max'_lt_iff le_sup' exists_mem_eq_sup' mem_sdiff mem_insert mem_insert_self
  mem_insert_of_mem)
open HilbertTensor (tmul mapL mapL_tmul mapL_comp adjoint_mapL_id_right norm_tmul tmul_add tmul_neg
  tmul_smul smul_tmul smul_tmul' zero_tmul tmulLeft tmulLeft_apply tmulRight tmulRight_apply
  congrIsometry congrIsometry_tmul isometryEquiv_ext ext_inner_tmul_right hom_ext)
open scoped InnerProductSpace InnerProduct ComplexConjugate ENNReal NNReal lp

universe u v

/-- Closedness instance for `modelCStarAlg b hb`, equipping it with a `CStarAlgebra` structure. -/
scoped instance instIsClosedModelCStarAlg {n : ℕ} (b : FreeMonoid (Fin n) → ℝ)
    (hb : HasPositiveBoundedWeights b) :
    IsClosed (modelCStarAlg b hb : Set (FullFockSpace n →L[ℂ] FullFockSpace n)) :=
  isClosed_modelCStarAlg b hb

/-! ### Helper Definitions and Matrix-Unit Lemmas -/

section Helpers
variable {n : ℕ}

private theorem fock_clm_ext_cod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : FullFockSpace n →L[ℂ] E} (h : ∀ α, f (fockBasisVec n α) = g (fockBasisVec n α)) :
    f = g :=
  ContinuousLinearMap.ext fun x ↦ tendsto_nhds_unique
    ((f.continuous.tendsto x).comp ((fockHilbertBasis n).hasSum_repr x))
    (((g.continuous.tendsto x).comp ((fockHilbertBasis n).hasSum_repr x)).congr fun _ ↦ by
      simp only [Function.comp_apply, map_sum, map_smul, fockHilbertBasis_apply, h])
private theorem word_eq_one_or_of_mul (γ : FreeMonoid (Fin n)) :
    γ = 1 ∨ ∃ (i : Fin n) (α : FreeMonoid (Fin n)), γ = FreeMonoid.of i * α := by
  cases h : γ.toList with
  | nil => exact Or.inl (FreeMonoid.ext_iff.mpr h)
  | cons i l => exact Or.inr ⟨i, FreeMonoid.ofList l, FreeMonoid.ext_iff.mpr (by simp [h])⟩
private theorem of_mul_ne_one (i : Fin n) (α : FreeMonoid (Fin n)) : FreeMonoid.of i * α ≠ 1 :=
  fun h ↦ by have := congrArg (fun w : FreeMonoid (Fin n) ↦ w.toList.length) h; simp at this
private theorem tmul_vac_injective {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {x y : E} (hxy : tmul ℂ (fockVac n) x = tmul ℂ (fockVac n) y) : x = y := by
  have h0 : ‖tmul ℂ (fockVac n) (x - y)‖ = 0 := by
    rw [sub_eq_add_neg, tmul_add, tmul_neg, hxy, add_neg_cancel, norm_zero]
  rw [norm_tmul, fockVac_def, norm_fockBasisVec, one_mul] at h0
  exact sub_eq_zero.mp (norm_eq_zero.mp h0)
private theorem hasFiniteRange_rankOne {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (x y : H) : ((rankOne ℂ x y : H →L[ℂ] H) : H →ₗ[ℂ] H).HasFiniteRange :=
  have h : (toSpanSingleton ℂ x).toLinearMap.HasFiniteRange := .of_finite_dom
  h.comp_right (innerSL ℂ y).toLinearMap
private theorem hasFiniteRange_eq_sum_rankOne {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {F : H →L[ℂ] H}
    (hF : (F : H →ₗ[ℂ] H).HasFiniteRange) :
    ∃ (d : ℕ) (u v : Fin d → H), F = ∑ i : Fin d, rankOne ℂ (u i) (v i) := by
  let W := LinearMap.range (F : H →ₗ[ℂ] H); have : FiniteDimensional ℂ W := .of_fg hF
  let b := stdOrthonormalBasis ℂ W
  refine ⟨Module.finrank ℂ W, fun i ↦ (b i : H), fun i ↦ (F†) (b i : H),
    ContinuousLinearMap.ext fun x ↦ ?_⟩
  have hval := congrArg Subtype.val (b.sum_repr ⟨F x, ⟨x, rfl⟩⟩)
  simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, OrthonormalBasis.repr_apply_apply,
    Submodule.coe_inner] at hval
  rw [← hval, sum_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [rankOne_apply, adjoint_inner_left]
private theorem diagonalCLM_apply_fockBasisVec (d : ℓ^∞(FreeMonoid (Fin n), ℂ))
    (γ : FreeMonoid (Fin n)) :
    lp.diagonalCLM (p := 2) d (fockBasisVec n γ) = d γ • fockBasisVec n γ := by
  ext β; rw [lp.diagonalCLM_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, fockBasisVec_apply]
  by_cases h : β = γ <;> simp [h]
private theorem norm_le_of_diag_bound {A : FullFockSpace n →L[ℂ] FullFockSpace n}
    {c : FreeMonoid (Fin n) → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hA : ∀ α, A (fockBasisVec n α) = c α • fockBasisVec n α) (hc : ∀ α, ‖c α‖ ≤ M) : ‖A‖ ≤ M := by
  let d : ℓ^∞(FreeMonoid (Fin n), ℂ) := ⟨c, memℓp_infty ⟨M, fun _ ⟨α, h⟩ ↦ h ▸ hc α⟩⟩
  rw [fock_clm_ext_cod fun α ↦ (hA α).trans (diagonalCLM_apply_fockBasisVec d α).symm,
    lp.norm_diagonalCLM]; exact lp.norm_le_of_forall_le hM hc
private theorem isCompactOperator_of_real_diag_tendsto_zero
    {A : FullFockSpace n →L[ℂ] FullFockSpace n} {c : FreeMonoid (Fin n) → ℝ}
    (hA : ∀ α, A (fockBasisVec n α) = (c α : ℂ) • fockBasisVec n α)
    (hc : Tendsto c cofinite (𝓝 0)) : IsCompactOperator A := by
  let d : ℓ^∞(FreeMonoid (Fin n), ℂ) := ⟨fun α ↦ (c α : ℂ), memℓp_infty ⟨‖A‖, fun _ ⟨α, h⟩ ↦
    h ▸ by simpa only [hA α, norm_smul, norm_fockBasisVec, mul_one] using
      A.le_opNorm (fockBasisVec n α)⟩⟩
  rw [fock_clm_ext_cod fun α ↦ (hA α).trans (diagonalCLM_apply_fockBasisVec d α).symm]
  exact lp.isCompactOperator_diagonalCLM d (by
    simpa only [abs_zero, show (fun α ↦ ‖d α‖) = fun α ↦ |c α| from funext fun α ↦ by
      change ‖(c α : ℂ)‖ = |c α|; rw [Complex.norm_real, Real.norm_eq_abs]] using hc.abs)
private theorem tendsto_cofinite_of_forall_of_mul {f : FreeMonoid (Fin n) → ℝ}
    (h : ∀ p : Fin n, Tendsto (fun γ ↦ f (FreeMonoid.of p * γ)) cofinite (𝓝 0)) :
    Tendsto f cofinite (𝓝 0) :=
  Metric.tendsto_nhds.mpr fun ε hε ↦ eventually_cofinite.mpr <|
    ((Set.finite_singleton (1 : FreeMonoid (Fin n))).union (Set.finite_iUnion fun p ↦
      (eventually_cofinite.mp ((Metric.tendsto_nhds.mp (h p)) ε hε)).image
        (FreeMonoid.of p * ·))).subset fun γ hγ ↦
      (word_eq_one_or_of_mul γ).elim Or.inl
        fun ⟨p, α, hα⟩ ↦ Or.inr (Set.mem_iUnion.mpr ⟨p, ⟨α, by simpa [← hα] using hγ, hα.symm⟩⟩)
private theorem memℓp_comp_equiv {ι₁ : Type u} {ι₂ : Type v} (e : ι₁ ≃ ι₂)
    (f : lp (fun _ : ι₁ ↦ ℂ) 2) : Memℓp (f ∘ e.symm) 2 :=
  (memℓp_gen_iff (by norm_num)).mpr (e.symm.summable_iff.mpr ((memℓp_gen_iff (by norm_num)).mp f.2))
/-- Reindexing unitary $\ell^2(\iota_1, \mathbb{C}) \simeq \ell^2(\iota_2, \mathbb{C})$. -/
private noncomputable def lpReindex {ι₁ : Type u} {ι₂ : Type v} (e : ι₁ ≃ ι₂) :
    lp (fun _ : ι₁ ↦ ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : ι₂ ↦ ℂ) 2 where
  toFun f := ⟨f ∘ e.symm, memℓp_comp_equiv e f⟩
  invFun g := ⟨g ∘ e, memℓp_comp_equiv e.symm g⟩
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  left_inv f := by ext i; exact congrArg f (e.symm_apply_apply i)
  right_inv g := by ext j; exact congrArg g (e.apply_symm_apply j)
  norm_map' f := by
    let y : lp (fun _ : ι₂ ↦ ℂ) 2 := ⟨f ∘ e.symm, memℓp_comp_equiv e f⟩; change ‖y‖ = ‖f‖
    have h1 := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) y
    have h3 := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) f
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h1 h3
    nlinarith [norm_nonneg f, norm_nonneg y,
      show ‖y‖ ^ 2 = ‖f‖ ^ 2 by rw [h1, h3]; exact e.symm.tsum_eq fun i ↦ ‖f i‖ ^ 2]

/-- Vanishing of step-ratio differences for index `i` across all $p \in \mathrm{Fin}\, n$. -/
def RatioDiffTendstoZero (b : FreeMonoid (Fin n) → ℝ) (i : Fin n) : Prop :=
  ∀ p : Fin n, Tendsto (fun γ : FreeMonoid (Fin n) ↦
    b (FreeMonoid.of p * γ) / b (FreeMonoid.of i * (FreeMonoid.of p * γ)) -
      b γ / b (FreeMonoid.of p * γ)) cofinite (𝓝 0)
theorem ratioDiffTendstoZero_iff (b : FreeMonoid (Fin n) → ℝ) (i : Fin n) :
    RatioDiffTendstoZero b i ↔ ∀ p : Fin n, Tendsto (fun γ : FreeMonoid (Fin n) ↦
      b (FreeMonoid.of p * γ) / b (FreeMonoid.of i * (FreeMonoid.of p * γ)) -
        b γ / b (FreeMonoid.of p * γ)) cofinite (𝓝 0) := Iff.rfl
/-- Diagonal eigenvalues of $W_i^* W_i - \sum_{p} W_p W_p^*$ on the canonical Fock basis. -/
private noncomputable def ratioDiffDiag (b : FreeMonoid (Fin n) → ℝ) (i : Fin n)
    (γ : FreeMonoid (Fin n)) : ℝ := match γ.toList with
  | [] => 1 / b (FreeMonoid.of i)
  | p :: l => b (FreeMonoid.of p * FreeMonoid.ofList l) /
      b (FreeMonoid.of i * (FreeMonoid.of p * FreeMonoid.ofList l)) -
    b (FreeMonoid.ofList l) / b (FreeMonoid.of p * FreeMonoid.ofList l)
private theorem tendsto_ratioDiffDiag_cofinite (b : FreeMonoid (Fin n) → ℝ) {i : Fin n}
    (hi : RatioDiffTendstoZero b i) : Tendsto (ratioDiffDiag b i) cofinite (𝓝 0) :=
  tendsto_cofinite_of_forall_of_mul fun p ↦ by
    simpa [ratioDiffDiag] using (ratioDiffTendstoZero_iff b i).mp hi p

section Weighted
variable (b : FreeMonoid (Fin n) → ℝ) (hb : HasPositiveBoundedWeights b)

private theorem weightedLeftCreation_adjoint_mul_self_apply_basis (i : Fin n)
    (γ : FreeMonoid (Fin n)) :
    ((weightedLeftCreation b hb i)† * weightedLeftCreation b hb i) (fockBasisVec n γ) =
      ((b γ / b (FreeMonoid.of i * γ) : ℝ) : ℂ) • fockBasisVec n γ := by
  have hbpos := ((hasPositiveBoundedWeights_iff b).mp hb).2.1
  rw [mul_apply_eq_comp, weightedLeftCreation_apply_basis, map_smul,
    weightedLeftCreation_adjoint_apply_basis, smul_smul, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (div_nonneg (hbpos _).le (hbpos _).le)]

/-- Closed linear span $\overline{\mathrm{span}}\{W_\alpha W_\beta^*\}$ on $F^2(H_n)$. -/
noncomputable def wordStarSpan : Submodule ℂ (FullFockSpace n →L[ℂ] FullFockSpace n) :=
  (Submodule.span ℂ {X | ∃ α β : FreeMonoid (Fin n),
    X = wordOp (weightedLeftCreation b hb) α *
      (wordOp (weightedLeftCreation b hb) β)†}).topologicalClosure
theorem wordStarSpan_def : wordStarSpan b hb = (Submodule.span ℂ {X | ∃ α β : FreeMonoid (Fin n),
    X = wordOp (weightedLeftCreation b hb) α *
      (wordOp (weightedLeftCreation b hb) β)†}).topologicalClosure := by rfl
/-- `wordStarSpan b hb` is closed in the operator-norm topology. -/
theorem isClosed_wordStarSpan :
    IsClosed (wordStarSpan b hb : Set (FullFockSpace n →L[ℂ] FullFockSpace n)) :=
  Submodule.isClosed_topologicalClosure _
/-- Every word-star monomial $W_\alpha W_\beta^*$ belongs to `wordStarSpan b hb`. -/
theorem wordOp_mul_adjoint_mem_wordStarSpan (α β : FreeMonoid (Fin n)) :
    wordOp (weightedLeftCreation b hb) α * (wordOp (weightedLeftCreation b hb) β)† ∈
      wordStarSpan b hb := Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨α, β, rfl⟩)
/-- The identity operator belongs to `wordStarSpan b hb`. -/
theorem one_mem_wordStarSpan : (1 : FullFockSpace n →L[ℂ] FullFockSpace n) ∈ wordStarSpan b hb := by
  simpa only [wordOp_one, ← star_eq_adjoint, star_one, mul_one] using
    wordOp_mul_adjoint_mem_wordStarSpan b hb 1 1
/-- `wordStarSpan b hb` is closed under taking Hilbert-space adjoints (`star`). -/
theorem star_mem_wordStarSpan {X : FullFockSpace n →L[ℂ] FullFockSpace n}
    (hX : X ∈ wordStarSpan b hb) : star X ∈ wordStarSpan b hb := by
  let adj := ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := FullFockSpace n) (F := FullFockSpace n)
  refine (show wordStarSpan b hb ≤ (wordStarSpan b hb).comap adj.toLinearMap by
    rw [wordStarSpan_def]; refine topologicalClosure_minimal _ (span_le.mpr ?_)
      ((isClosed_wordStarSpan b hb).preimage adj.continuous)
    rintro _ ⟨α, β, rfl⟩
    change (wordOp (weightedLeftCreation b hb) α * (wordOp (weightedLeftCreation b hb) β)†)† ∈
      wordStarSpan b hb
    rw [← star_eq_adjoint, star_mul, ← star_eq_adjoint, star_star, star_eq_adjoint]
    exact wordOp_mul_adjoint_mem_wordStarSpan b hb β α) hX
private theorem wordStarSpan_mem_of_clm_generators
    (L : (FullFockSpace n →L[ℂ] FullFockSpace n) →L[ℂ] (FullFockSpace n →L[ℂ] FullFockSpace n))
    (hL : ∀ α β, L (wordOp (weightedLeftCreation b hb) α *
      (wordOp (weightedLeftCreation b hb) β)†) ∈ wordStarSpan b hb)
    {X : FullFockSpace n →L[ℂ] FullFockSpace n} (hX : X ∈ wordStarSpan b hb) :
    L X ∈ wordStarSpan b hb :=
  (show wordStarSpan b hb ≤ (wordStarSpan b hb).comap L.toLinearMap by
    rw [wordStarSpan_def]; exact topologicalClosure_minimal _
      (span_le.mpr fun _ ⟨α, β, h⟩ ↦ h ▸ hL α β)
      ((isClosed_wordStarSpan b hb).preimage L.continuous)) hX
/-- Every word operator $W_\alpha$ belongs to `modelCStarAlg b hb`. -/
theorem wordOp_mem_modelCStarAlg (α : FreeMonoid (Fin n)) :
    wordOp (weightedLeftCreation b hb) α ∈ modelCStarAlg b hb := by
  induction α using FreeMonoid.mulRecOn with
  | one => rw [wordOp_one]; exact one_mem _
  | of_mul i α ih =>
    rw [wordOp_mul, wordOp_of]; exact mul_mem (weightedLeftCreation_mem_modelCStarAlg b hb i) ih
/-- `wordStarSpan b hb` is contained in `modelCStarAlg b hb`. -/
theorem wordStarSpan_le_modelCStarAlg : wordStarSpan b hb ≤ (modelCStarAlg b hb).toSubmodule := by
  rw [wordStarSpan_def]; exact topologicalClosure_minimal _ (span_le.mpr fun _ ⟨α, β, h⟩ ↦
    h ▸ show _ ∈ modelCStarAlg b hb from
      mul_mem (wordOp_mem_modelCStarAlg b hb α) (star_mem (wordOp_mem_modelCStarAlg b hb β)))
    (isClosed_modelCStarAlg b hb)

/-- Norm convergence of $\sum_{k=0}^\infty \sum_{|\alpha|=k} a_\alpha W_\alpha W_\alpha^*$. -/
def DefectNormConverges : Prop :=
  ∃ L : FullFockSpace n →L[ℂ] FullFockSpace n,
    Tendsto (fun k ↦ defectPartialSum (formalInv b) (weightedLeftCreation b hb) k) atTop (𝓝 L)
theorem defectNormConverges_iff : DefectNormConverges b hb ↔
    ∃ L : FullFockSpace n →L[ℂ] FullFockSpace n,
      Tendsto (fun k ↦ defectPartialSum (formalInv b) (weightedLeftCreation b hb) k)
        atTop (𝓝 L) := Iff.rfl
/-- Any operator-norm limit of the defect partial sums for $\mathbf{W}$ equals `vacProj n`. -/
theorem defectNormConverges_limit_eq_vacProj {b : FreeMonoid (Fin n) → ℝ}
    {hb : HasPositiveBoundedWeights b} {L : FullFockSpace n →L[ℂ] FullFockSpace n}
    (hL : Tendsto (fun k ↦ defectPartialSum (formalInv b) (weightedLeftCreation b hb) k)
      atTop (𝓝 L)) : L = vacProj n := by
  have hb1 := ((hasPositiveBoundedWeights_iff b).mp hb).1
  refine fock_clm_ext_cod fun γ ↦ tendsto_nhds_unique
    (((ContinuousLinearMap.apply ℂ (FullFockSpace n) (fockBasisVec n γ)).continuous.tendsto L).comp
      hL) (tendsto_const_nhds.congr' <| (eventually_ge_atTop γ.toList.length).mono fun k hk ↦ by
      dsimp only [Function.comp_apply, ContinuousLinearMap.apply_apply]
      rw [defectPartialSum_weightedLeftCreation_apply_basis, Nat.min_eq_right (Nat.succ_le_succ hk),
        ← seriesMul_def, seriesMul_formalInv_left hb1 γ, vacProj_apply_fockBasisVec]
      by_cases hγ : γ = 1 <;> simp [hγ, hb1, fockVac_def])
/-- Under operator-norm convergence of the defect series, `vacProj n ∈ wordStarSpan b hb`. -/
theorem vacProj_mem_wordStarSpan_of_defectNormConverges {b : FreeMonoid (Fin n) → ℝ}
    {hb : HasPositiveBoundedWeights b} (hconv : DefectNormConverges b hb) :
    vacProj n ∈ wordStarSpan b hb := by
  obtain ⟨_, hL⟩ := (defectNormConverges_iff b hb).mp hconv
  exact (isClosed_wordStarSpan b hb).mem_of_tendsto (defectNormConverges_limit_eq_vacProj hL ▸ hL)
    (Eventually.of_forall fun _ ↦ by
      rw [defectPartialSum_def]; exact sum_mem fun _ _ ↦ sum_mem fun α _ ↦
        Submodule.smul_mem _ _ (wordOp_mul_adjoint_mem_wordStarSpan b hb α α))
/-- Norm convergence of the defect series for a free holomorphic sequence implies admissibility. -/
theorem isAdmissible_of_defectNormConverges {b : FreeMonoid (Fin n) → ℝ}
    {hb : HasPositiveBoundedWeights b} (hhol : IsFreeHolomorphic b)
    (hconv : DefectNormConverges b hb) : IsAdmissible b := by
  obtain ⟨L, hL⟩ := (defectNormConverges_iff b hb).mp hconv
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hL.norm 1 zero_lt_one
  let f (k : ℕ) := ‖defectPartialSum (formalInv b) (weightedLeftCreation b hb) k‖
  refine (isAdmissible_iff b).mpr
    ⟨hb, hhol, max (‖L‖ + 1) ((Finset.range (N + 1)).sup' ⟨0, by simp⟩ f), ?_⟩
  rintro _ ⟨k, rfl⟩; by_cases hk : k < N + 1
  · exact (le_sup' f (Finset.mem_range.mpr hk)).trans (le_max_right _ _)
  · have hlt : |f k - ‖L‖| < 1 := by simpa only [Real.dist_eq] using hN k (by omega)
    exact (by linarith [(abs_le.mp hlt.le).2] : f k ≤ ‖L‖ + 1).trans (le_max_left _ _)

/-- Matrix-unit formula:
$e_\alpha \otimes e_\beta^* = \sqrt{b_\alpha b_\beta}\, W_\alpha P_{\mathbb{C} e_1} W_\beta^*$. -/
theorem rankOne_fockBasisVec_eq (α β : FreeMonoid (Fin n)) :
    rankOne ℂ (fockBasisVec n α) (fockBasisVec n β) = ((Real.sqrt (b α * b β) : ℝ) : ℂ) •
      (wordOp (weightedLeftCreation b hb) α * vacProj n *
        (wordOp (weightedLeftCreation b hb) β)†) := by
  have hbw := (hasPositiveBoundedWeights_iff b).mp hb; refine fock_clm_ext_cod fun γ ↦ ?_
  rw [rankOne_apply, inner_fockBasisVec, smul_apply, mul_apply_eq_comp, mul_apply_eq_comp]
  by_cases hγ : β = γ
  · subst hγ; have h1 := wordOp_weightedLeftCreation_adjoint_apply_basis b hb β 1
    simp only [mul_one, hbw.1, ← fockVac_def] at h1
    rw [ite_eq_left rfl, one_smul, h1, map_smul, fockVac_def, vacProj_apply_fockBasisVec,
      ite_eq_left rfl, map_smul, wordOp_weightedLeftCreation_apply_vac, smul_smul, smul_smul,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul, show Real.sqrt (b α * b β) * Real.sqrt (1 / b β) *
        (Real.sqrt (b α))⁻¹ = 1 by
          rw [Real.sqrt_mul (hbw.2.1 α).le, Real.sqrt_div zero_le_one, Real.sqrt_one]
          have := (Real.sqrt_pos.mpr (hbw.2.1 α)).ne'; have := (Real.sqrt_pos.mpr (hbw.2.1 β)).ne'
          field_simp, Complex.ofReal_one, one_smul]
  · rw [ite_eq_right hγ, zero_smul]
    by_cases hpre : ∃ δ : FreeMonoid (Fin n), γ = β * δ
    · obtain ⟨δ, rfl⟩ := hpre
      rw [wordOp_weightedLeftCreation_adjoint_apply_basis, map_smul, vacProj_apply_fockBasisVec,
        ite_eq_right fun h1 ↦ hγ (by simp [h1]), smul_zero, map_zero, smul_zero]
    · rw [wordOp_weightedLeftCreation_adjoint_apply_of_not_prefix b hb (by simpa using hpre),
        map_zero, map_zero, smul_zero]

/-- Any closed subspace of $\mathcal{B}(F^2(H_n))$ containing `vacProj n` and closed under
$X \mapsto W_\alpha X W_\beta^*$ contains every compact operator on $F^2(H_n)$. -/
theorem compact_mem_of_vacProj_mem {S : Submodule ℂ (FullFockSpace n →L[ℂ] FullFockSpace n)}
    (hS_closed : IsClosed (S : Set (FullFockSpace n →L[ℂ] FullFockSpace n)))
    (hS_vac : vacProj n ∈ S) (hS_mul : ∀ α β : FreeMonoid (Fin n), ∀ X ∈ S,
      wordOp (weightedLeftCreation b hb) α * X * (wordOp (weightedLeftCreation b hb) β)† ∈ S)
    {K : FullFockSpace n →L[ℂ] FullFockSpace n} (hK : IsCompactOperator K) : K ∈ S := by
  have hrank1 : ∀ u v : FullFockSpace n, rankOne ℂ u v ∈ S := fun u v ↦
    hS_closed.mem_of_tendsto (((smulRightL ℂ (FullFockSpace n) (FullFockSpace n)
      (innerSL ℂ v)).continuous.tendsto u).comp ((fockHilbertBasis n).hasSum_repr u))
      (Eventually.of_forall fun _ ↦ by
        dsimp only [Function.comp_apply]; rw [map_sum]; exact sum_mem fun α _ ↦ by
          rw [map_smul, fockHilbertBasis_apply]
          exact Submodule.smul_mem S _ <| hS_closed.mem_of_tendsto
            (((rankOne ℂ (fockBasisVec n α)).continuous.tendsto v).comp
              ((fockHilbertBasis n).hasSum_repr v)) (Eventually.of_forall fun _ ↦ by
              dsimp only [Function.comp_apply]; rw [map_sum]; exact sum_mem fun β _ ↦ by
                rw [map_smulₛₗ, fockHilbertBasis_apply, rankOne_fockBasisVec_eq b hb α β]
                exact Submodule.smul_mem S _ (Submodule.smul_mem S _ (hS_mul _ _ _ hS_vac))))
  have hKmem := mem_compactTwoSidedIdeal_iff.mpr hK
  rw [← SetLike.mem_coe, coe_compactTwoSidedIdeal_eq_closure_hasFiniteRange] at hKmem
  exact closure_minimal (fun _ hR ↦ let ⟨_, _, _, h⟩ := hasFiniteRange_eq_sum_rankOne hR
    h ▸ sum_mem fun _ _ ↦ hrank1 _ _) hS_closed hKmem

end Weighted
end Helpers

/-! ### Irreducibility, Multiplicity Classification, and Compact Operators in $C^*(\mathbf{W})$ -/

section IrreducibleAndMultiplicity
variable {n : ℕ} (b : FreeMonoid (Fin n) → ℝ) (hb : HasPositiveBoundedWeights b)

/-- The joint kernel $\bigcap_{i=1}^n \ker W_i^*$ equals the vacuum line $\mathbb{C} e_1$. -/
theorem ker_weightedLeftCreation_adjoint_eq_span_vac (x : FullFockSpace n) :
    (∀ i : Fin n, (weightedLeftCreation b hb i).adjoint x = 0) ↔
      x ∈ Submodule.span ℂ {fockVac n} := by
  have hbpos := ((hasPositiveBoundedWeights_iff b).mp hb).2.1; rw [Submodule.mem_span_singleton]
  refine ⟨fun hx ↦ ⟨x 1, ?_⟩, fun ⟨_, hc⟩ _ ↦ by
    rw [← hc, map_smul, fockVac_def, weightedLeftCreation_adjoint_apply_one, smul_zero]⟩
  ext γ; simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, fockVac_def, fockBasisVec_apply]
  rcases word_eq_one_or_of_mul γ with rfl | ⟨i, α, rfl⟩
  · simp
  · rw [ite_eq_right (of_mul_ne_one i α), mul_zero]
    have h0 : ⟪fockBasisVec n α, (weightedLeftCreation b hb i).adjoint x⟫_ℂ = 0 := by
      rw [hx i, inner_zero_right]
    rw [adjoint_inner_right, weightedLeftCreation_apply_basis, inner_smul_left,
      inner_fockBasisVec_left, Complex.conj_ofReal, mul_eq_zero] at h0
    exact (h0.resolve_left <| by
      exact_mod_cast (Real.sqrt_pos.mpr (div_pos (hbpos α) (hbpos _))).ne').symm

/-- On $F^2(H_n) \widehat{\otimes} \mathcal{H}$, $\bigcap_i \ker(W_i^* \widehat{\otimes} I)$
consists precisely of the pure tensors $e_1 \widehat{\otimes} h$ ($h \in \mathcal{H}$). -/
theorem ker_tensor_weightedLeftCreation_adjoint_iff {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (ξ : HilbertTensor ℂ (FullFockSpace n) H) :
    (∀ i : Fin n, mapL (weightedLeftCreation b hb i).adjoint (.id ℂ H) ξ = 0) ↔
      ∃ h : H, ξ = tmul ℂ (fockVac n) h := by
  have hbpos := ((hasPositiveBoundedWeights_iff b).mp hb).2.1; let W := weightedLeftCreation b hb
  refine ⟨fun hξ ↦ ?_, fun ⟨_, hh⟩ _ ↦ by
    rw [hh, mapL_tmul, fockVac_def, weightedLeftCreation_adjoint_apply_one, zero_tmul]⟩
  let P := mapL (vacProj n) (.id ℂ H)
  have hPξ : ξ = P ξ := ext_inner_tmul_right fun x y ↦ by
    have hfeq : (innerSL ℂ ξ).comp (tmulLeft ℂ y) = (innerSL ℂ (P ξ)).comp (tmulLeft ℂ y) :=
      fock_clm_ext_cod fun γ ↦ by
        simp only [ContinuousLinearMap.comp_apply, tmulLeft_apply, innerSL_apply_apply]
        rw [← adjoint_inner_right, show P† = P by
          rw [adjoint_mapL_id_right, isSelfAdjoint_iff'.mp (vacProj_selfAdjoint n)],
          mapL_tmul, ContinuousLinearMap.id_apply]
        rcases word_eq_one_or_of_mul γ with rfl | ⟨i, α, rfl⟩
        · rw [vacProj_apply_fockBasisVec, ite_eq_left rfl, fockVac_def]
        · rw [vacProj_apply_fockBasisVec, ite_eq_right (of_mul_ne_one i α), zero_tmul,
            inner_zero_right, show fockBasisVec n (FreeMonoid.of i * α) =
              ((Real.sqrt (b α / b (FreeMonoid.of i * α)) : ℂ)⁻¹) • W i (fockBasisVec n α) by
              rw [weightedLeftCreation_apply_basis, smul_smul, inv_mul_cancel₀, one_smul]
              exact_mod_cast (Real.sqrt_pos.mpr (div_pos (hbpos α) (hbpos _))).ne',
            smul_tmul', inner_smul_right, show tmul ℂ (W i (fockBasisVec n α)) y =
              mapL (W i) (.id ℂ H) (tmul ℂ (fockBasisVec n α) y) by simp,
            ← adjoint_inner_left, adjoint_mapL_id_right, hξ i, inner_zero_left, mul_zero]
    simpa only [ContinuousLinearMap.comp_apply, tmulLeft_apply, innerSL_apply_apply] using
      DFunLike.congr_fun hfeq x
  let V : H →ₗᵢ[ℂ] HilbertTensor ℂ (FullFockSpace n) H :=
    { toLinearMap := (tmulRight ℂ (fockVac n)).toLinearMap
      norm_map' := fun _ ↦ by simp [norm_tmul, fockVac_def, norm_fockBasisVec] }
  obtain ⟨h, hh⟩ := (show (⊤ : Submodule ℂ (HilbertTensor ℂ (FullFockSpace n) H)) ≤
    (LinearMap.range V.toLinearMap).comap P.toLinearMap from by
      rw [← HilbertTensor.topologicalClosure_span_tmul (𝕜 := ℂ)]
      exact topologicalClosure_minimal _ (span_le.mpr fun _ ⟨x, h, eq⟩ ↦ eq ▸ ⟨x 1 • h, by
        simp [V, P, mapL_tmul, vacProj_apply]⟩)
        (V.isometry.isClosedEmbedding.isClosed_range.preimage P.continuous)) Submodule.mem_top
  exact ⟨h, hPξ.trans (by simpa [V] using hh.symm)⟩

/-- Any unitary intertwining $\mathbf{W} \widehat{\otimes} I_{\mathcal{H}}$ and
$\mathbf{W} \widehat{\otimes} I_{\mathcal{H}'}$ equals $I \widehat{\otimes} A$. -/
theorem exists_unitary_tensor_of_intertwine_model {H : Type u} {H' : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
    (U : HilbertTensor ℂ (FullFockSpace n) H ≃ₗᵢ[ℂ] HilbertTensor ℂ (FullFockSpace n) H')
    (hU : ∀ i : Fin n,
      (U : HilbertTensor ℂ (FullFockSpace n) H →L[ℂ] HilbertTensor ℂ (FullFockSpace n) H') ∘L
          mapL (weightedLeftCreation b hb i) (.id ℂ H) =
        mapL (weightedLeftCreation b hb i) (.id ℂ H') ∘L
          (U : HilbertTensor ℂ (FullFockSpace n) H →L[ℂ] HilbertTensor ℂ (FullFockSpace n) H')) :
    ∃ A : H ≃ₗᵢ[ℂ] H', U = congrIsometry (.refl ℂ (FullFockSpace n)) A := by
  have hbpos := ((hasPositiveBoundedWeights_iff b).mp hb).2.1; let W := weightedLeftCreation b hb
  let Uclm := (U : HilbertTensor ℂ (FullFockSpace n) H →L[ℂ] HilbertTensor ℂ (FullFockSpace n) H')
  let Uinv :=
    (U.symm : HilbertTensor ℂ (FullFockSpace n) H' →L[ℂ] HilbertTensor ℂ (FullFockSpace n) H)
  have hUa : ∀ ξ, Uclm ξ = U ξ := fun _ ↦ rfl; have hUi : ∀ ξ, Uinv ξ = U.symm ξ := fun _ ↦ rfl
  have hU_adj_symm (i) : mapL ((W i)†) (.id ℂ H) ∘L Uinv = Uinv ∘L mapL ((W i)†) (.id ℂ H') := by
    have hadj := congrArg ContinuousLinearMap.adjoint (hU i)
    rwa [adjoint_comp, adjoint_comp, adjoint_mapL_id_right, adjoint_mapL_id_right,
      LinearIsometryEquiv.adjoint_eq_symm] at hadj
  have hU_adj (i) : Uclm ∘L mapL ((W i)†) (.id ℂ H) = mapL ((W i)†) (.id ℂ H') ∘L Uclm :=
    ContinuousLinearMap.ext fun ξ ↦ by
      have h1 := DFunLike.congr_fun (hU_adj_symm i) (U ξ)
      simp only [ContinuousLinearMap.comp_apply, hUi, LinearIsometryEquiv.symm_apply_apply] at h1
      simpa only [ContinuousLinearMap.comp_apply, hUa, LinearIsometryEquiv.apply_symm_apply] using
        congrArg U h1
  have hex (h : H) : ∃ h' : H', U (tmul ℂ (fockVac n) h) = tmul ℂ (fockVac n) h' :=
    (ker_tensor_weightedLeftCreation_adjoint_iff b hb _).mp fun i ↦ by
      simpa [hUa, fockVac_def, W, weightedLeftCreation_adjoint_apply_one] using
        (DFunLike.congr_fun (hU_adj i) (tmul ℂ (fockVac n) h)).symm
  have hex_inv (h' : H') : ∃ h : H, U.symm (tmul ℂ (fockVac n) h') = tmul ℂ (fockVac n) h :=
    (ker_tensor_weightedLeftCreation_adjoint_iff b hb _).mp fun i ↦ by
      simpa [hUi, fockVac_def, W, weightedLeftCreation_adjoint_apply_one] using
        DFunLike.congr_fun (hU_adj_symm i) (tmul ℂ (fockVac n) h')
  let f : H → H' := fun h ↦ (hex h).choose; let g : H' → H := fun h' ↦ (hex_inv h').choose
  have hf : ∀ h, U (tmul ℂ (fockVac n) h) = tmul ℂ (fockVac n) (f h) := fun h ↦ (hex h).choose_spec
  have hg : ∀ h', U.symm (tmul ℂ (fockVac n) h') = tmul ℂ (fockVac n) (g h') :=
    fun h' ↦ (hex_inv h').choose_spec
  let A : H ≃ₗᵢ[ℂ] H' :=
    { toFun := f, invFun := g
      map_add' := fun _ _ ↦ tmul_vac_injective <| by
        rw [tmul_add, ← hf, ← hf, ← hf, ← map_add, ← tmul_add]
      map_smul' := fun _ _ ↦ tmul_vac_injective <| by
        rw [RingHom.id_apply, tmul_smul, ← hf, tmul_smul, map_smul, hf]
      left_inv := fun _ ↦ tmul_vac_injective <| by rw [← hg, ← hf, U.symm_apply_apply]
      right_inv := fun _ ↦ tmul_vac_injective <| by rw [← hf, ← hg, U.apply_symm_apply]
      norm_map' := fun h ↦ by
        change ‖f h‖ = ‖h‖; simpa only [norm_tmul, fockVac_def, norm_fockBasisVec, one_mul] using
          (show ‖tmul ℂ (fockVac n) (f h)‖ = ‖tmul ℂ (fockVac n) h‖ by rw [← hf, U.norm_map]) }
  have hUw (α) : Uclm ∘L mapL (wordOp W α) (.id ℂ H) = mapL (wordOp W α) (.id ℂ H') ∘L Uclm := by
    induction α using FreeMonoid.mulRecOn with
    | one => simp [wordOp_one, ContinuousLinearMap.one_def]
    | of_mul i α ih =>
      rw [wordOp_mul, wordOp_of, ContinuousLinearMap.mul_def,
        ← ContinuousLinearMap.id_comp (.id ℂ H), mapL_comp, ← ContinuousLinearMap.comp_assoc,
        hU i, ContinuousLinearMap.comp_assoc, ih, ← ContinuousLinearMap.comp_assoc, ← mapL_comp,
        ContinuousLinearMap.id_comp]
  refine ⟨A, isometryEquiv_ext fun x h ↦ ?_⟩
  let C : HilbertTensor ℂ (FullFockSpace n) H →L[ℂ] HilbertTensor ℂ (FullFockSpace n) H' :=
    congrIsometry (.refl ℂ (FullFockSpace n)) A
  have hCa : ∀ ξ, C ξ = congrIsometry (.refl ℂ (FullFockSpace n)) A ξ := fun _ ↦ rfl
  have hLeq : Uclm.comp (tmulLeft ℂ h) = C.comp (tmulLeft ℂ h) := fock_clm_ext_cod fun α ↦ by
    have h1 := DFunLike.congr_fun (hUw α) (tmul ℂ (fockVac n) h)
    simp only [ContinuousLinearMap.comp_apply, hUa, mapL_tmul, ContinuousLinearMap.id_apply, hf h,
      W, wordOp_weightedLeftCreation_apply_vac, smul_tmul', map_smul] at h1
    have hne := Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr (hbpos α)).ne')
    simp only [ContinuousLinearMap.comp_apply, tmulLeft_apply, hUa, hCa, congrIsometry_tmul,
      smul_right_injective _ hne h1]; rfl
  simpa [hUa, hCa] using DFunLike.congr_fun hLeq x

/-- The model $C^*$-algebra $C^*(\mathbf{W})$ acts irreducibly on $F^2(H_n)$. -/
theorem theorem_modelCStarAlg_isIrreducible : (modelCStarAlg b hb).subtype.IsIrreducible := by
  have hbpos := ((hasPositiveBoundedWeights_iff b).mp hb).2.1
  rw [StarAlgHom.isIrreducible_iff,
    NonUnitalStarAlgHom.isIrreducible_iff_ne_zero_and_commutant_eq_bot]
  refine ⟨fun h0 ↦ fockBasisVec_ne_zero n 1 ?_, le_antisymm (fun A hA ↦ ?_) bot_le⟩
  · simpa [fockVac_def] using DFunLike.congr_fun (DFunLike.congr_fun h0 1) (fockVac n)
  · rw [NonUnitalStarAlgHom.mem_commutant_iff] at hA
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
      ((ker_weightedLeftCreation_adjoint_eq_span_vac b hb (A (fockVac n))).mp fun i ↦ by
        simpa [mul_apply_eq_comp, fockVac_def, weightedLeftCreation_adjoint_apply_one] using
          (DFunLike.congr_fun (hA ⟨(weightedLeftCreation b hb i)†,
            star_mem (weightedLeftCreation_mem_modelCStarAlg b hb i)⟩) (fockVac n)).symm)
    rw [VonNeumannAlgebra.mem_bot]; refine ⟨c, ?_⟩
    rw [Algebra.algebraMap_eq_smul_one]; refine fock_clm_ext_cod fun α ↦ ?_
    have h1 := DFunLike.congr_fun
      (hA ⟨wordOp (weightedLeftCreation b hb) α, wordOp_mem_modelCStarAlg b hb α⟩) (fockVac n)
    simp only [StarAlgHom.coe_toNonUnitalStarAlgHom, StarSubalgebra.coe_subtype, mul_apply_eq_comp,
      ← hc, map_smul, wordOp_weightedLeftCreation_apply_vac] at h1
    have hne := Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr (hbpos α)).ne')
    simpa only [smul_apply, one_apply_eq_self] using
      (smul_right_injective _ hne (by simpa only [smul_comm c] using h1) :
        A (fockBasisVec n α) = c • fockBasisVec n α).symm

/-- Ampliations $\mathbf{W} \widehat{\otimes} I_{\mathcal{H}}$ and $\mathbf{W} \widehat{\otimes}
I_{\mathcal{H}'}$ are unitarily equivalent iff $\dim \mathcal{H} = \dim \mathcal{H}'$. -/
theorem theorem_tensorModel_unitarilyEquiv_iff {H : Type u} {H' : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H'] :
    (∃ U : HilbertTensor ℂ (FullFockSpace n) H ≃ₗᵢ[ℂ] HilbertTensor ℂ (FullFockSpace n) H',
      ∀ i : Fin n,
        (U : HilbertTensor ℂ (FullFockSpace n) H →L[ℂ] HilbertTensor ℂ (FullFockSpace n) H') ∘L
          mapL (weightedLeftCreation b hb i) (.id ℂ H) =
        mapL (weightedLeftCreation b hb i) (.id ℂ H') ∘L
          (U : HilbertTensor ℂ (FullFockSpace n) H →L[ℂ] HilbertTensor ℂ (FullFockSpace n) H')) ↔
      Cardinal.lift.{v} (hilbertDim H) = Cardinal.lift.{u} (hilbertDim H') := by
  refine ⟨fun ⟨U, hU⟩ ↦ hilbertDim_eq_of_linearIsometryEquiv
    (exists_unitary_tensor_of_intertwine_model b hb U hU).choose, fun hdim ↦ ?_⟩
  obtain ⟨eU⟩ := Cardinal.eq.mp <| by simpa only [hilbertDim_def, ← Cardinal.mk_uLift] using hdim
  exact ⟨congrIsometry (.refl ℂ (FullFockSpace n))
    ((exists_hilbertBasis ℂ H).choose_spec.choose.repr.trans
      ((lpReindex (Equiv.ulift.symm.trans (eU.trans Equiv.ulift))).trans
        (exists_hilbertBasis ℂ H').choose_spec.choose.repr.symm)),
    fun _ ↦ hom_ext fun _ _ ↦ by simp⟩

/-- The self-adjoint diagonal operator $W_i^* W_i - \sum_{p} W_p W_p^*$ in $C^*(\mathbf{W})$. -/
private noncomputable def ratioDiffDiagOp (i : Fin n) : FullFockSpace n →L[ℂ] FullFockSpace n :=
  (weightedLeftCreation b hb i)† * weightedLeftCreation b hb i -
    ∑ p : Fin n, weightedLeftCreation b hb p * (weightedLeftCreation b hb p)†
private theorem ratioDiffDiagOp_apply_basis (i : Fin n) (γ : FreeMonoid (Fin n)) :
    ratioDiffDiagOp b hb i (fockBasisVec n γ) = (ratioDiffDiag b i γ : ℂ) • fockBasisVec n γ := by
  have hbw := (hasPositiveBoundedWeights_iff b).mp hb
  rw [ratioDiffDiagOp, sub_apply, weightedLeftCreation_adjoint_mul_self_apply_basis, sum_apply]
  rcases word_eq_one_or_of_mul γ with rfl | ⟨q, α, rfl⟩
  · rw [Finset.sum_eq_zero fun _ _ ↦ by
      rw [mul_apply_eq_comp, weightedLeftCreation_adjoint_apply_one, map_zero],
      sub_zero, hbw.1, mul_one]; simp [ratioDiffDiag]
  · rw [Finset.sum_eq_single q (fun _ _ hpq ↦ by
        rw [mul_apply_eq_comp, weightedLeftCreation_adjoint_apply_basis_of_ne b hb hpq, map_zero])
      (fun h ↦ absurd (Finset.mem_univ q) h), mul_apply_eq_comp,
      weightedLeftCreation_adjoint_apply_basis, map_smul, weightedLeftCreation_apply_basis,
      smul_smul, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (div_nonneg (hbw.2.1 _).le (hbw.2.1 _).le),
      ← sub_smul, ← Complex.ofReal_sub]; simp [ratioDiffDiag]

/-- If step-ratio differences vanish at infinity for some $i \in \mathrm{Fin}\, n$, then
$C^*(\mathbf{W})$ contains every compact operator on $F^2(H_n)$. -/
theorem theorem_compact_le_modelCStarAlg_of_ratioDiff
    (hi : ∃ i : Fin n, RatioDiffTendstoZero b i) :
    ∀ K : FullFockSpace n →L[ℂ] FullFockSpace n, IsCompactOperator K → K ∈ modelCStarAlg b hb := by
  classical
  obtain ⟨i, hi⟩ := hi; have hbw := (hasPositiveBoundedWeights_iff b).mp hb
  let T := ratioDiffDiagOp b hb i; let d := ratioDiffDiag b i
  let mW := weightedLeftCreation_mem_modelCStarAlg b hb; let mw := wordOp_mem_modelCStarAlg b hb
  have hT_mem : T ∈ modelCStarAlg b hb :=
    sub_mem (mul_mem (star_mem (mW i)) (mW i)) (sum_mem fun p _ ↦ mul_mem (mW p) (star_mem (mW p)))
  have hd1_pos : 0 < d 1 := one_div_pos.mpr (hbw.2.1 _)
  have hG_fin : {γ : FreeMonoid (Fin n) | d 1 / 2 ≤ |d γ|}.Finite :=
    (eventually_cofinite.mp ((Metric.tendsto_nhds.mp (tendsto_ratioDiffDiag_cofinite b hi))
      (d 1 / 2) (half_pos hd1_pos))).subset fun _ hγ hlt ↦
      (not_lt.mpr hγ) (by simpa only [Real.dist_eq, sub_zero] using hlt)
  let G := hG_fin.toFinset; have h1_G : (1 : FreeMonoid (Fin n)) ∈ G := by
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, abs_of_pos hd1_pos]; linarith
  let M : ℝ := G.sup' ⟨1, h1_G⟩ fun γ ↦ |d γ|
  have hd1_le_M : d 1 ≤ M := by simpa only [abs_of_pos hd1_pos] using le_sup' (fun γ ↦ |d γ|) h1_G
  have hM_pos : 0 < M := hd1_pos.trans_le hd1_le_M; let F := G.filter fun γ ↦ |d γ| = M
  have hF_ne : F.Nonempty := let ⟨γ, hγ, hMγ⟩ := exists_mem_eq_sup' ⟨1, h1_G⟩ fun γ ↦ |d γ|
    ⟨γ, Finset.mem_filter.mpr ⟨hγ, hMγ.symm⟩⟩
  let vals : Finset ℝ := insert (d 1 / 2) ((G \ F).image fun γ ↦ |d γ|)
  let m : ℝ := vals.max' (Finset.insert_nonempty _ _)
  have hm_lt : m < M := (max'_lt_iff vals _).mpr fun x hx ↦
    (mem_insert.mp hx).elim (fun h ↦ h ▸ by linarith) fun hx' ↦ by
      obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hx'
      exact lt_of_le_of_ne (le_sup' (fun γ ↦ |d γ|) (mem_sdiff.mp hγ).1)
        fun heq ↦ (mem_sdiff.mp hγ).2 (Finset.mem_filter.mpr ⟨(mem_sdiff.mp hγ).1, heq⟩)
  let S : FullFockSpace n →L[ℂ] FullFockSpace n := (((M ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) • (T * T)
  have hS_pow (k γ) : (S ^ k) (fockBasisVec n γ) =
      ((((d γ / M) ^ 2) ^ k : ℝ) : ℂ) • fockBasisVec n γ := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul, smul_apply, mul_apply_eq_comp,
        ratioDiffDiagOp_apply_basis, map_smul, ratioDiffDiagOp_apply_basis, smul_smul, smul_smul,
        smul_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
      congr 2; dsimp only [d]; rw [pow_succ' ((ratioDiffDiag b i γ / M) ^ 2) k, div_pow]
      field_simp [hM_pos.ne']
  let indF : ℓ^∞(FreeMonoid (Fin n), ℂ) := ⟨fun γ ↦ if γ ∈ F then 1 else 0,
    memℓp_infty ⟨1, fun _ ⟨γ, h⟩ ↦ h ▸ by by_cases hγ : γ ∈ F <;> simp [hγ]⟩⟩
  let PF : FullFockSpace n →L[ℂ] FullFockSpace n := lp.diagonalCLM (p := 2) indF
  have hPF_mem : PF ∈ modelCStarAlg b hb := by
    let ρ : ℝ := (m / M) ^ 2; have hρ0 : 0 ≤ ρ := sq_nonneg _
    have hρ1 : ρ < 1 := by
      have hm0 := (half_pos hd1_pos).le.trans (le_max' vals _ (mem_insert_self _ _))
      nlinarith [div_nonneg hm0 hM_pos.le, (div_lt_one hM_pos).mpr hm_lt]
    have hS_mem : S ∈ modelCStarAlg b hb := Submodule.smul_mem (modelCStarAlg b hb).toSubmodule _
      (show T * T ∈ modelCStarAlg b hb from mul_mem hT_mem hT_mem)
    refine (isClosed_modelCStarAlg b hb).mem_of_tendsto
      (tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦
        norm_le_of_diag_bound (c := fun γ ↦ ((((d γ / M) ^ 2) ^ k : ℝ) : ℂ) - indF γ)
          (pow_nonneg hρ0 k) (fun γ ↦ by
            rw [sub_apply, hS_pow, diagonalCLM_apply_fockBasisVec, ← sub_smul]) (fun γ ↦ by
          by_cases hγ : γ ∈ F
          · rw [show (d γ / M) ^ 2 = 1 by rw [div_pow, ← sq_abs, (Finset.mem_filter.mp hγ).2,
              div_self (pow_ne_zero 2 hM_pos.ne')]]; simp [indF, hγ, pow_nonneg hρ0 k]
          · have hle_m : |d γ| ≤ m := if h2 : d 1 / 2 ≤ |d γ| then
              le_max' vals |d γ| (mem_insert_of_mem (Finset.mem_image.mpr
                ⟨γ, mem_sdiff.mpr ⟨hG_fin.mem_toFinset.mpr h2, hγ⟩, rfl⟩))
            else (le_of_not_ge h2).trans (le_max' vals _ (mem_insert_self _ _))
            have hle : (d γ / M) ^ 2 ≤ ρ := by
              dsimp only [ρ]; rw [div_pow, div_pow, ← sq_abs]
              exact div_le_div_of_nonneg_right
                (sq_le_sq' (by linarith [abs_nonneg (d γ)]) hle_m) (sq_nonneg M)
            rw [show indF γ = 0 by simp [indF, hγ], sub_zero, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (pow_nonneg (sq_nonneg _) k)]
            exact pow_le_pow_left₀ (sq_nonneg _) hle k))
        (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1))
      (Eventually.of_forall fun k ↦ pow_mem hS_mem k)
  obtain ⟨α₀, hα₀F, hα₀max⟩ := Finset.exists_max_image F (fun α ↦ α.toList.length) hF_ne
  have hconj_eq : (wordOp (weightedLeftCreation b hb) α₀)† * PF *
      wordOp (weightedLeftCreation b hb) α₀ = ((1 / b α₀ : ℝ) : ℂ) • vacProj n := by
    refine fock_clm_ext_cod fun γ ↦ ?_
    rw [mul_apply_eq_comp, mul_apply_eq_comp, wordOp_weightedLeftCreation_apply_basis, map_smul,
      diagonalCLM_apply_fockBasisVec, map_smul, smul_apply, vacProj_apply_fockBasisVec]
    by_cases hγ : γ = 1
    · subst hγ; have hadj := wordOp_weightedLeftCreation_adjoint_apply_basis b hb α₀ 1
      simp only [mul_one, hbw.1] at hadj
      rw [mul_one, show indF α₀ = 1 by simp [indF, hα₀F], one_smul, ite_eq_left rfl, hadj,
        smul_smul, ← Complex.ofReal_mul, hbw.1,
        Real.mul_self_sqrt (div_nonneg zero_le_one (hbw.2.1 α₀).le), fockVac_def]
    · have hnotF : α₀ * γ ∉ F := fun hmem ↦ by
        have hle := hα₀max _ hmem; simp only [FreeMonoid.toList_mul, List.length_append] at hle
        have := List.length_pos_iff.mpr fun hl ↦ hγ (FreeMonoid.ext_iff.mpr hl); omega
      rw [show indF (α₀ * γ) = 0 by simp [indF, hnotF], zero_smul, map_zero, smul_zero,
        ite_eq_right hγ, smul_zero]
  have hvac_mem : vacProj n ∈ modelCStarAlg b hb := by
    have hsmul := Submodule.smul_mem (modelCStarAlg b hb).toSubmodule (b α₀ : ℂ)
      (hconj_eq ▸ mul_mem (mul_mem (star_mem (mw α₀)) hPF_mem) (mw α₀))
    rwa [smul_smul, ← Complex.ofReal_mul, mul_one_div_cancel (hbw.2.1 α₀).ne', Complex.ofReal_one,
      one_smul] at hsmul
  exact fun _ hK ↦ compact_mem_of_vacProj_mem b hb (S := (modelCStarAlg b hb).toSubmodule)
    (isClosed_modelCStarAlg b hb) hvac_mem (fun α β _ hX ↦ show _ ∈ modelCStarAlg b hb from
      mul_mem (mul_mem (mw α) hX) (star_mem (mw β))) hK

end IrreducibleAndMultiplicity

/-! ### Compact Operators, Minimal Ideal, and Span Characterization of $C^*(\mathbf{W})$ -/

section CompactIdealAndSpan
variable {n : ℕ} (b : FreeMonoid (Fin n) → ℝ) (hb : HasPositiveBoundedWeights b)

/-- Under norm convergence of the defect series, every compact operator on $F^2(H_n)$
lies in $\overline{\mathrm{span}}\{W_\alpha W_\beta^* : \alpha, \beta \in \mathbb{F}_n^+\}$. -/
theorem theorem_compact_le_wordStarSpan (hconv : DefectNormConverges b hb) :
    ∀ K : FullFockSpace n →L[ℂ] FullFockSpace n, IsCompactOperator K → K ∈ wordStarSpan b hb :=
  fun _ hK ↦ compact_mem_of_vacProj_mem b hb (isClosed_wordStarSpan b hb)
    (vacProj_mem_wordStarSpan_of_defectNormConverges hconv) (fun α β _ hX ↦ by
      rw [mul_assoc]; exact wordStarSpan_mem_of_clm_generators b hb
        ((ContinuousLinearMap.mul ℂ _ (wordOp (weightedLeftCreation b hb) α)).comp
          ((ContinuousLinearMap.mul ℂ _).flip ((wordOp (weightedLeftCreation b hb) β)†)))
        (fun μ ν ↦ by
          simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
            ContinuousLinearMap.mul_apply', ← mul_assoc, ← wordOp_mul]
          rw [mul_assoc, ← wordOp_adjoint_mul]
          exact wordOp_mul_adjoint_mem_wordStarSpan b hb (α * μ) (β * ν)) hX) hK

/-- The closed two-sided ideal of compact operators inside $C^*(\mathbf{W})$. -/
noncomputable def modelCompactIdeal : TwoSidedIdeal (modelCStarAlg b hb) :=
  (compactTwoSidedIdeal ℂ (FullFockSpace n)).comap (modelCStarAlg b hb).subtype.toRingHom
theorem modelCompactIdeal_def : modelCompactIdeal b hb =
    (compactTwoSidedIdeal ℂ (FullFockSpace n)).comap
      (modelCStarAlg b hb).subtype.toRingHom := by rfl
@[simp] theorem mem_modelCompactIdeal_iff {x : modelCStarAlg b hb} :
    x ∈ modelCompactIdeal b hb ↔ IsCompactOperator (x : FullFockSpace n →L[ℂ] FullFockSpace n) := by
  rw [modelCompactIdeal_def, TwoSidedIdeal.mem_comap]; exact mem_compactTwoSidedIdeal_iff
/-- `modelCompactIdeal b hb` is closed in `modelCStarAlg b hb`. -/
theorem isClosed_modelCompactIdeal : IsClosed (modelCompactIdeal b hb : Set (modelCStarAlg b hb)) :=
  (show (modelCompactIdeal b hb : Set (modelCStarAlg b hb)) =
      ((↑) : modelCStarAlg b hb → FullFockSpace n →L[ℂ] FullFockSpace n) ⁻¹'
        (compactTwoSidedIdeal ℂ (FullFockSpace n) : Set _) by
    ext x; simp [mem_compactTwoSidedIdeal_iff]) ▸
    instIsClosedCompactTwoSidedIdeal.preimage continuous_subtype_val
/-- For $n \ge 1$, the compact ideal inside $C^*(\mathbf{W})$ is proper. -/
theorem modelCompactIdeal_ne_top [NeZero n] : modelCompactIdeal b hb ≠ ⊤ := fun htop ↦
  fockSpace_not_finiteDimensional n
    ((one_mem_compactTwoSidedIdeal_iff (𝕜 := ℂ) (E := FullFockSpace n)).mp <|
      mem_compactTwoSidedIdeal_iff.mpr <|
        (mem_modelCompactIdeal_iff b hb).mp (htop ▸ (trivial : (1 : modelCStarAlg b hb) ∈ ⊤)))

/-- Under operator-norm convergence of the defect series, `modelCompactIdeal b hb` coincides with
$\mathcal{K}(F^2(H_n))$ and is the unique minimal nonzero closed two-sided ideal of
$C^*(\mathbf{W})$. -/
theorem theorem_compact_unique_minimal_ideal (hconv : DefectNormConverges b hb) :
    IsClosed (modelCompactIdeal b hb : Set (modelCStarAlg b hb)) ∧ modelCompactIdeal b hb ≠ ⊥ ∧
      (∀ K : FullFockSpace n →L[ℂ] FullFockSpace n, IsCompactOperator K →
        ∃ x : modelCStarAlg b hb, (x : FullFockSpace n →L[ℂ] FullFockSpace n) = K ∧
          x ∈ modelCompactIdeal b hb) ∧
      (∀ J : TwoSidedIdeal (modelCStarAlg b hb),
        IsClosed (J : Set (modelCStarAlg b hb)) → J ≠ ⊥ → modelCompactIdeal b hb ≤ J) ∧
      (∀ I : TwoSidedIdeal (modelCStarAlg b hb),
        IsClosed (I : Set (modelCStarAlg b hb)) → I ≠ ⊥ →
        (∀ J : TwoSidedIdeal (modelCStarAlg b hb),
          IsClosed (J : Set (modelCStarAlg b hb)) → J ≠ ⊥ → J ≤ I → J = I) →
        I = modelCompactIdeal b hb) := by
  let C := modelCStarAlg b hb; let B := FullFockSpace n →L[ℂ] FullFockSpace n
  have hK_mem : ∀ K : B, IsCompactOperator K → K ∈ modelCStarAlg b hb := fun K hK ↦
    wordStarSpan_le_modelCStarAlg b hb (theorem_compact_le_wordStarSpan b hb hconv K hK)
  let mkR (u v : FullFockSpace n) : C :=
    ⟨rankOne ℂ u v, hK_mem _ (hasFiniteRange_rankOne u v).isCompactOperator⟩
  have hne_bot : modelCompactIdeal b hb ≠ ⊥ := fun hbot ↦ by
    have hv : mkR (fockVac n) (fockVac n) = 0 := (TwoSidedIdeal.mem_bot _).mp <|
      hbot ▸ (mem_modelCompactIdeal_iff b hb).mpr (hasFiniteRange_rankOne _ _).isCompactOperator
    have h0 : rankOne ℂ (fockVac n) (fockVac n) (fockVac n) = 0 :=
      congrArg (fun x : C ↦ (x : B) (fockVac n)) hv
    rw [← vacProj_def, fockVac_def, vacProj_apply_fockBasisVec, ite_eq_left rfl, fockVac_def] at h0
    exact fockBasisVec_ne_zero n 1 h0
  have hle : ∀ J : TwoSidedIdeal C, IsClosed (J : Set C) → J ≠ ⊥ → modelCompactIdeal b hb ≤ J :=
    fun J hJ_closed hJ_ne ↦ by
      obtain ⟨A, hAJ, x₀, hx₀⟩ : ∃ A ∈ J, ∃ x₀, (A : B) x₀ ≠ 0 := by
        by_contra! h; exact hJ_ne (eq_bot_iff.mpr fun A hA ↦
          (TwoSidedIdeal.mem_bot _).mpr (Subtype.ext (ContinuousLinearMap.ext (h A hA))))
      have hrank1 : ∀ u v, mkR u v ∈ J := fun u v ↦ by
        have h1cpt : IsCompactOperator (TauCeti.rankOneDivNormSq ℂ u ((A : B) x₀)) := by
          rw [TauCeti.rankOneDivNormSq_def, ← one_mul (rankOne ℂ u _), ← smul_mul_assoc]
          exact (hasFiniteRange_rankOne u _).isCompactOperator.mul_left _
        rw [show mkR u v = (⟨_, hK_mem _ h1cpt⟩ : C) * A * mkR x₀ v from
          (Subtype.ext (ContinuousLinearMap.ext fun z ↦ by
            change TauCeti.rankOneDivNormSq ℂ u ((A : B) x₀) ((A : B) (rankOne ℂ x₀ v z)) = _
            rw [rankOne_apply, rankOne_apply, map_smul, map_smul,
              TauCeti.rankOneDivNormSq_apply_self u hx₀])).symm]
        exact J.mul_mem_right _ _ (J.mul_mem_left _ _ hAJ)
      intro x hx; rw [← SetLike.mem_coe, ← hJ_closed.closure_eq, Metric.mem_closure_iff]; intro ε hε
      obtain ⟨R, hR, hKR⟩ := exists_hasFiniteRange_norm_sub_le
        ((mem_modelCompactIdeal_iff b hb).mp hx) (half_pos hε)
      obtain ⟨d, u, v, hsum⟩ := hasFiniteRange_eq_sum_rankOne hR
      refine ⟨∑ i : Fin d, mkR (u i) (v i), sum_mem fun i _ ↦ hrank1 (u i) (v i), ?_⟩
      have hcoe : ((∑ i : Fin d, mkR (u i) (v i) : C) : B) = R := by rw [hsum]; simp [mkR]
      rw [Subtype.dist_eq, dist_eq_norm, hcoe]; exact hKR.trans_lt (half_lt_self hε)
  exact ⟨isClosed_modelCompactIdeal b hb, hne_bot,
    fun K hK ↦ ⟨⟨K, hK_mem K hK⟩, rfl, (mem_modelCompactIdeal_iff b hb).mpr hK⟩, hle,
    fun I hc hne hm ↦ (hm _ (isClosed_modelCompactIdeal b hb) hne_bot (hle I hc hne)).symm⟩

/-- Diagonal operator $W_i^* W_i$ on $F^2(H_n)$. -/
private noncomputable def diagOp (i : Fin n) : FullFockSpace n →L[ℂ] FullFockSpace n :=
  (weightedLeftCreation b hb i)† * weightedLeftCreation b hb i
private theorem isCompactOperator_diag_sub_diag (hratio : ∀ i : Fin n, RatioDiffTendstoZero b i)
    (i j : Fin n) : IsCompactOperator (diagOp b hb i - diagOp b hb j) :=
  isCompactOperator_of_real_diag_tendsto_zero
    (c := fun γ ↦ b γ / b (FreeMonoid.of i * γ) - b γ / b (FreeMonoid.of j * γ)) (fun γ ↦ by
      rw [sub_apply, diagOp, diagOp, weightedLeftCreation_adjoint_mul_self_apply_basis,
        weightedLeftCreation_adjoint_mul_self_apply_basis, ← sub_smul, ← Complex.ofReal_sub])
    (tendsto_cofinite_of_forall_of_mul fun p ↦ by
      simpa only [sub_sub_sub_cancel_right, sub_self] using
        ((ratioDiffTendstoZero_iff b i).mp (hratio i) p).sub
          ((ratioDiffTendstoZero_iff b j).mp (hratio j) p))
private theorem isCompactOperator_diag_comm_weightedLeftCreation
    (hratio : ∀ i : Fin n, RatioDiffTendstoZero b i) (i p : Fin n) :
    IsCompactOperator (diagOp b hb i * weightedLeftCreation b hb p -
      weightedLeftCreation b hb p * diagOp b hb i) := by
  let W := weightedLeftCreation b hb; let D := diagOp b hb i * W p - W p * diagOp b hb p
  obtain ⟨C, hC⟩ := ((hasPositiveBoundedWeights_iff b).mp hb).2.2 p
  let r (γ : FreeMonoid (Fin n)) := b (FreeMonoid.of p * γ) /
    b (FreeMonoid.of i * (FreeMonoid.of p * γ)) - b γ / b (FreeMonoid.of p * γ)
  let d (γ : FreeMonoid (Fin n)) := r γ * Real.sqrt (b γ / b (FreeMonoid.of p * γ))
  have hd_tend : Tendsto d cofinite (𝓝 0) :=
    squeeze_zero_norm (a := fun γ ↦ |r γ| * Real.sqrt C) (fun γ ↦ by
      dsimp only [d]; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hC ⟨γ, rfl⟩)) (abs_nonneg _))
      (by simpa only [abs_zero, zero_mul] using
        ((ratioDiffTendstoZero_iff b i).mp (hratio i) p).abs.mul_const (Real.sqrt C))
  have hD_basis (γ) : D (fockBasisVec n γ) = (d γ : ℂ) • fockBasisVec n (FreeMonoid.of p * γ) := by
    dsimp only [D, diagOp, W, d, r]
    rw [sub_apply, mul_apply_eq_comp, weightedLeftCreation_apply_basis, map_smul,
      weightedLeftCreation_adjoint_mul_self_apply_basis, mul_apply_eq_comp,
      weightedLeftCreation_adjoint_mul_self_apply_basis, map_smul,
      weightedLeftCreation_apply_basis, smul_smul, smul_smul, ← sub_smul, ← Complex.ofReal_mul,
      ← Complex.ofReal_mul, ← Complex.ofReal_sub]; congr 1; push_cast; ring
  rw [show diagOp b hb i * W p - W p * diagOp b hb i =
      D + W p * (diagOp b hb p - diagOp b hb i) by dsimp only [D]; rw [mul_sub]; abel]
  refine IsCompactOperator.add ?_ ((isCompactOperator_diag_sub_diag b hb hratio p i).mul_left _)
  rw [fock_clm_ext_cod (f := D) (g := leftCreation n p * ((leftCreation n p)† * D)) fun γ ↦ by
    rw [hD_basis, mul_apply_eq_comp, mul_apply_eq_comp, hD_basis, map_smul,
      leftCreation_adjoint_apply_basis, map_smul, leftCreation_apply_basis]]
  exact (isCompactOperator_of_real_diag_tendsto_zero (A := (leftCreation n p)† * D) (c := d)
    (fun γ ↦ by rw [mul_apply_eq_comp, hD_basis, map_smul, leftCreation_adjoint_apply_basis])
    hd_tend).mul_left _
private theorem isCompactOperator_diag_comm_wordOp (hratio : ∀ i : Fin n, RatioDiffTendstoZero b i)
    (i : Fin n) (α : FreeMonoid (Fin n)) :
    IsCompactOperator (diagOp b hb i * wordOp (weightedLeftCreation b hb) α -
      wordOp (weightedLeftCreation b hb) α * diagOp b hb i) := by
  let W := weightedLeftCreation b hb; let D := diagOp b hb i
  induction α using FreeMonoid.mulRecOn with
  | one => rw [wordOp_one, mul_one, one_mul, sub_self]; exact isCompactOperator_zero
  | of_mul p α ih =>
    rw [wordOp_mul, wordOp_of, show D * (W p * wordOp W α) - (W p * wordOp W α) * D =
        (D * W p - W p * D) * wordOp W α + W p * (D * wordOp W α - wordOp W α * D) by
      simp only [sub_mul, mul_sub, mul_assoc]; abel]
    exact ((isCompactOperator_diag_comm_weightedLeftCreation b hb hratio i p).mul_right _).add
      (ih.mul_left _)
private theorem isCompactOperator_diag_comm_wordOp_adjoint
    (hratio : ∀ i : Fin n, RatioDiffTendstoZero b i) (i : Fin n) (β : FreeMonoid (Fin n)) :
    IsCompactOperator (diagOp b hb i * (wordOp (weightedLeftCreation b hb) β)† -
      (wordOp (weightedLeftCreation b hb) β)† * diagOp b hb i) := by
  rw [show diagOp b hb i * (wordOp (weightedLeftCreation b hb) β)† -
      (wordOp (weightedLeftCreation b hb) β)† * diagOp b hb i =
      -(diagOp b hb i * wordOp (weightedLeftCreation b hb) β -
        wordOp (weightedLeftCreation b hb) β * diagOp b hb i)† by
    simp only [ContinuousLinearMap.mul_def, map_sub, adjoint_comp,
      show (diagOp b hb i)† = diagOp b hb i by
        simp [diagOp, ContinuousLinearMap.mul_def, adjoint_comp], neg_sub]]
  simpa only [FunLike.coe_neg] using
    (isCompactOperator_diag_comm_wordOp b hb hratio i β).adjoint.neg

/-- Under norm convergence of the defect series and vanishing step-ratio differences,
$C^*(\mathbf{W}) = \overline{\mathrm{span}}\{W_\alpha W_\beta^*\}$. -/
theorem theorem_modelCStarAlg_eq_wordStarSpan (hconv : DefectNormConverges b hb)
    (hratio : ∀ i : Fin n, RatioDiffTendstoZero b i) :
    (modelCStarAlg b hb : Set (FullFockSpace n →L[ℂ] FullFockSpace n)) =
      (wordStarSpan b hb : Set (FullFockSpace n →L[ℂ] FullFockSpace n)) := by
  let W := weightedLeftCreation b hb; let w := wordOp W; let D := diagOp b hb
  let B := FullFockSpace n →L[ℂ] FullFockSpace n
  have hK_span := theorem_compact_le_wordStarSpan b hb hconv
  have hmul_diag (i : Fin n) {X} (hX : X ∈ wordStarSpan b hb) : X * D i ∈ wordStarSpan b hb :=
    wordStarSpan_mem_of_clm_generators b hb ((ContinuousLinearMap.mul ℂ B).flip (D i))
      (fun μ ν ↦ by
        change (w μ * (w ν)†) * D i ∈ wordStarSpan b hb
        have hsum_eq : ∑ q : Fin n, w (μ * FreeMonoid.of q) * (w (ν * FreeMonoid.of q))† =
            w μ * (∑ q : Fin n, W q * (W q)†) * (w ν)† := by
          rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ by
            dsimp only [w]; rw [wordOp_mul, wordOp_of, wordOp_adjoint_mul, wordOp_of]
            simp only [mul_assoc]
        rw [show (w μ * (w ν)†) * D i = -(w μ * (D i * (w ν)† - (w ν)† * D i)) +
            w μ * ratioDiffDiagOp b hb i * (w ν)† +
            ∑ q : Fin n, w (μ * FreeMonoid.of q) * (w (ν * FreeMonoid.of q))† by
          rw [hsum_eq, ratioDiffDiagOp]
          simp only [D, diagOp, W, mul_sub, sub_mul, mul_assoc]; abel]
        exact add_mem (add_mem (neg_mem (hK_span _
            ((isCompactOperator_diag_comm_wordOp_adjoint b hb hratio i ν).mul_left _)))
          (hK_span _ (((isCompactOperator_of_real_diag_tendsto_zero
            (ratioDiffDiagOp_apply_basis b hb i) (tendsto_ratioDiffDiag_cofinite b (hratio i))
            ).mul_left _).mul_right _)))
          (sum_mem fun _ _ ↦ wordOp_mul_adjoint_mem_wordStarSpan b hb _ _)) hX
  have hgen_mul (k : ℕ) : ∀ α β γ δ : FreeMonoid (Fin n), β.toList.length = k →
      (w α * (w β)†) * (w γ * (w δ)†) ∈ wordStarSpan b hb := by
    induction k with
    | zero =>
      intro α β γ δ hlen
      obtain rfl : β = 1 := FreeMonoid.ext_iff.mpr (List.eq_nil_of_length_eq_zero hlen)
      dsimp only [w]
      rw [wordOp_one, ← star_eq_adjoint, star_one, mul_one, ← mul_assoc, ← wordOp_mul]
      exact wordOp_mul_adjoint_mem_wordStarSpan b hb (α * γ) δ
    | succ k ih =>
      intro α β γ δ hlen; rcases word_eq_one_or_of_mul β with rfl | ⟨i, β', rfl⟩
      · simp at hlen
      · rcases word_eq_one_or_of_mul γ with rfl | ⟨j, γ', rfl⟩
        · dsimp only [w]; rw [wordOp_one, one_mul, mul_assoc, ← wordOp_adjoint_mul]
          exact wordOp_mul_adjoint_mem_wordStarSpan b hb α (δ * (FreeMonoid.of i * β'))
        · by_cases hij : i = j
          · subst hij; let Y := w γ' * (w δ)†
            have hDY : IsCompactOperator (D i * Y - Y * D i) := by
              rw [show D i * Y - Y * D i = (D i * w γ' - w γ' * D i) * (w δ)† +
                  w γ' * (D i * (w δ)† - (w δ)† * D i) by
                dsimp only [Y]; simp only [sub_mul, mul_sub, mul_assoc]; abel]
              exact ((isCompactOperator_diag_comm_wordOp b hb hratio i γ').mul_right _).add
                ((isCompactOperator_diag_comm_wordOp_adjoint b hb hratio i δ).mul_left _)
            rw [show (w α * (w (FreeMonoid.of i * β'))†) * (w (FreeMonoid.of i * γ') * (w δ)†) =
                w α * (w β')† * (D i * Y - Y * D i) + ((w α * (w β')†) * Y) * D i by
              dsimp only [w]; rw [wordOp_adjoint_mul, wordOp_of, wordOp_mul, wordOp_of]
              dsimp only [D, diagOp, Y, w]; simp only [mul_sub, mul_assoc]; abel]
            exact add_mem (hK_span _ (hDY.mul_left _))
              (hmul_diag i (ih α β' γ' δ (by simp at hlen; omega)))
          · have h0 : (W i)† * W j = 0 := weightedLeftCreation_adjoint_comp_of_ne b hb hij
            have hz : (w α * (w (FreeMonoid.of i * β'))†) * (w (FreeMonoid.of j * γ') * (w δ)†) =
                0 := by
              dsimp only [w]; rw [wordOp_adjoint_mul, wordOp_of, wordOp_mul, wordOp_of,
                show w α * ((w β')† * (W i)†) * (W j * w γ' * (w δ)†) =
                  w α * (w β')† * ((W i)† * W j) * w γ' * (w δ)† by simp only [w, mul_assoc],
                h0, mul_zero, zero_mul, zero_mul]
            exact hz ▸ zero_mem _
  let WAlg : StarSubalgebra ℂ B :=
    { carrier := (wordStarSpan b hb : Set _), one_mem' := one_mem_wordStarSpan b hb
      add_mem' := fun hx hy ↦ add_mem hx hy, zero_mem' := zero_mem _
      mul_mem' := fun {X _} hX hY ↦ wordStarSpan_mem_of_clm_generators b hb
        (ContinuousLinearMap.mul ℂ B X) (fun γ δ ↦ wordStarSpan_mem_of_clm_generators b hb
          ((ContinuousLinearMap.mul ℂ B).flip (w γ * (w δ)†))
          (fun α β ↦ hgen_mul β.toList.length α β γ δ rfl) hX) hY
      algebraMap_mem' := fun c ↦ (Algebra.algebraMap_eq_smul_one (A := B) c).symm ▸
        Submodule.smul_mem _ c (one_mem_wordStarSpan b hb)
      star_mem' := fun hx ↦ star_mem_wordStarSpan b hb hx }
  have hle : modelCStarAlg b hb ≤ WAlg := by
    rw [modelCStarAlg_def]; refine StarSubalgebra.topologicalClosure_minimal
      (StarAlgebra.adjoin_le_iff.mpr ?_) (isClosed_wordStarSpan b hb)
    rintro _ ⟨i, rfl⟩; change weightedLeftCreation b hb i ∈ wordStarSpan b hb
    simpa only [wordOp_of, wordOp_one, ← star_eq_adjoint, star_one, mul_one] using
      wordOp_mul_adjoint_mem_wordStarSpan b hb (FreeMonoid.of i) 1
  exact Set.Subset.antisymm (fun _ hX ↦ hle hX) (fun _ hX ↦ wordStarSpan_le_modelCStarAlg b hb hX)

end CompactIdealAndSpan

end Papers.arxiv_2404_09073
