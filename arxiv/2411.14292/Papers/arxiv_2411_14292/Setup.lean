module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Ao Chen, Chenghong Zhu, Keming He,
   Yingjian Liu, Xin Wang, "Hypothesis testing of symmetry in quantum dynamics",
   arXiv:2411.14292 (v1), https://arxiv.org/abs/2411.14292. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumChannel.LinkProduct
public import PaperLib.InformationTheory.QuantumEntropy.Multipartite
public import PaperLib.InformationTheory.UnitaryDesign.HaarTwirl
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Group.Circle
public import TauCeti.RepresentationTheory.Compact.Haar
public import TauCeti.Topology.Algebra.UnitaryGroup

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.Matrix.PEquiv
import TauCeti.Topology.Instances.Matrix

/-!
# Haar Moments, Unitary Symmetries, Quantum Comb Hierarchy, and the Performance Operator

Foundational setup for `arXiv:2411.14292v1` (`PRA_v2.tex`):
1. Tensor powers `unitaryTensorPow`, Haar measure `haarUnitaryMeasure`, `k`-moment twirling
   `momentTwirl`, and 1- and 2-moment Haar integrals (App. §I.B Eqs. (S8), (S10), (S11)).
2. T-symmetry (`IsTSymmetric`, `orthogonalToUnitaryHom`, `haarOrthogonalMeasure`) and Z-symmetry
   (`IsZSymmetric`, `diagonalToUnitaryHom`, `haarDiagonalMeasure`) (App. §I.C Defs. S1–S2).
3. Quantum comb hierarchy `IsParallelComb ⊆ IsSequentialComb ⊆ IsQuantumComb`, convexity,
   `constAcceptComb`, `constRejectComb`, `parallelProtocolComb`, and `discardLastSlotComb`.
4. Performance operator `performanceOp`, Prop. S1, `typeIError`, `typeIIError`, and `combZeroBlock`
   (Main text Eqs. (1)–(2); App. §I.C Eqs. (S12)–(S15), Prop. S1).

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2411_14292

open MeasureTheory
open scoped ComplexOrder InnerProductSpace Kronecker Matrix Matrix.Norms.L2Operator MatrixOrder

/-! ### Private matrix-integration and indexing helpers -/

section PrivateHelpers
private lemma integral_matrix_apply {α m : Type*} [MeasurableSpace α] [Fintype m] [DecidableEq m]
    {μ : Measure α} {f : α → Matrix m m ℂ} (hf : Integrable f μ) (i j : m) :
    (∫ x, f x ∂μ) i j = ∫ x, f x i j ∂μ :=
  (({ toFun := fun M : Matrix m m ℂ ↦ M i j, map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl, cont := continuous_id.matrix_elem i j } :
    Matrix m m ℂ →L[ℂ] ℂ).integral_comp_comm hf).symm
private lemma mul_integral_mul {α m : Type*} [MeasurableSpace α] [Fintype m] [DecidableEq m]
    {μ : Measure α} {f : α → Matrix m m ℂ} (hf : Integrable f μ) (A B : Matrix m m ℂ) :
    A * (∫ x, f x ∂μ) * B = ∫ x, A * f x * B ∂μ :=
  (({ toFun := fun X : Matrix m m ℂ ↦ A * X * B, map_add' := fun _ _ ↦ by simp [mul_add, add_mul],
      map_smul' := fun _ _ ↦ by rw [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply],
      cont := (continuous_const.mul continuous_id).mul continuous_const } :
    Matrix m m ℂ →L[ℂ] Matrix m m ℂ).integral_comp_comm hf).symm
private lemma trace_integral {α m : Type*} [MeasurableSpace α] [Fintype m] [DecidableEq m]
    {μ : Measure α} {f : α → Matrix m m ℂ} (hf : Integrable f μ) :
    (∫ x, f x ∂μ).trace = ∫ x, (f x).trace ∂μ :=
  (({ toFun := Matrix.trace, map_add' := Matrix.trace_add, map_smul' := Matrix.trace_smul,
      cont := continuous_finsetSum _ fun i _ ↦ continuous_id.matrix_elem i i } :
    Matrix m m ℂ →L[ℂ] ℂ).integral_comp_comm hf).symm
private def quadFormCLM {m : Type*} [Fintype m] (x : m → ℂ) :
    Matrix m m ℂ →L[ℂ] ℂ :=
  { toFun := fun M ↦ star x ⬝ᵥ (M *ᵥ x)
    map_add' := fun _ _ ↦ by rw [Matrix.add_mulVec, dotProduct_add]
    map_smul' := fun _ _ ↦ by rw [Matrix.smul_mulVec, dotProduct_smul, RingHom.id_apply]
    cont := continuous_finsetSum _ fun i _ ↦ continuous_const.mul <|
      continuous_finsetSum _ fun j _ ↦ (continuous_id.matrix_elem i j).mul continuous_const }
private def linkProductLeftCLM {β γ : Type*} [Fintype β]
    (J : Matrix (β × γ) (β × γ) ℂ) : Matrix β β ℂ →L[ℂ] Matrix γ γ ℂ :=
  { toFun := fun X ↦ Matrix.linkProductLeft X J
    map_add' := fun X Y ↦ Matrix.linkProductLeft_add_left X Y J
    map_smul' := fun _ _ ↦ by simp [Matrix.linkProductLeft_smul_left]
    cont := Matrix.continuous_linkProductLeft.comp (continuous_id.prodMk continuous_const) }
private lemma linkProductLeft_kronecker {β γ : Type*} [Fintype β]
    (X A : Matrix β β ℂ) (B : Matrix γ γ ℂ) :
    Matrix.linkProductLeft X (A ⊗ₖ B) = (Xᵀ * A).trace • B := by
  ext c₁ c₂
  simp only [Matrix.linkProductLeft_apply, Matrix.kroneckerMap_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.sum_mul, mul_assoc]
private def snocEquiv {d : Type*} (m : ℕ) : (Fin m → d) × d ≃ (Fin (m + 1) → d) :=
  ⟨fun p ↦ Fin.snoc p.1 p.2, fun f ↦ (Fin.init f, f (Fin.last m)),
    fun _ ↦ by ext <;> simp, Fin.snoc_init_self⟩
private def prodSnocEquiv {d : Type*} (m : ℕ) :
    ((Fin m → d) × (Fin m → d)) × (d × d) ≃ (Fin (m + 1) → d) × (Fin (m + 1) → d) :=
  ⟨fun p ↦ (Fin.snoc p.1.1 p.2.1, Fin.snoc p.1.2 p.2.2),
    fun q ↦ ((Fin.init q.1, Fin.init q.2), (q.1 (Fin.last m), q.2 (Fin.last m))),
    fun _ ↦ by ext <;> simp, fun _ ↦ by ext <;> simp⟩
private lemma sum_prodSnoc_pair {α d : Type*} [AddCommMonoid α] [Fintype d] {m : ℕ}
    (f : (Fin (m + 1) → d) × (Fin (m + 1) → d) → (Fin (m + 1) → d) × (Fin (m + 1) → d) → α) :
    ∑ p, ∑ q, f p q = ∑ p' : (Fin m → d) × (Fin m → d), ∑ q' : (Fin m → d) × (Fin m → d),
      ∑ x₁ : d, ∑ y₁ : d, ∑ x₂ : d, ∑ y₂ : d,
        f (prodSnocEquiv m (p', (x₁, y₁))) (prodSnocEquiv m (q', (x₂, y₂))) := by
  have h1 (g : (Fin (m + 1) → d) × (Fin (m + 1) → d) → α) :
      ∑ p, g p = ∑ p' : (Fin m → d) × (Fin m → d), ∑ x : d, ∑ y : d,
        g (prodSnocEquiv m (p', (x, y))) := by
    rw [← Equiv.sum_comp (prodSnocEquiv m), Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun _ _ ↦ Fintype.sum_prod_type _
  rw [h1]; refine Finset.sum_congr rfl fun p' _ ↦ ?_; simp_rw [h1]
  exact (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
private lemma fin_ext_init_last {d : Type*} {m : ℕ} {f g : Fin (m + 1) → d} :
    f = g ↔ f (Fin.last m) = g (Fin.last m) ∧ Fin.init f = Fin.init g :=
  ⟨by rintro rfl; exact ⟨rfl, rfl⟩,
    fun ⟨hl, hi⟩ ↦ by rw [← Fin.snoc_init_self f, ← Fin.snoc_init_self g, hi, hl]⟩
private lemma posSemidef_single_diag {m : Type*} [Finite m] [DecidableEq m] (x₀ : m) :
    (Matrix.single x₀ x₀ (1 : ℂ)).PosSemidef := by
  let e : m → ℂ := fun i ↦ if x₀ = i then 1 else 0
  have heq : Matrix.single x₀ x₀ (1 : ℂ) = Matrix.vecMulVec e (star e) := by
    ext i j; by_cases hi : x₀ = i <;> by_cases hj : x₀ = j <;>
      simp [e, Matrix.single_apply, Matrix.vecMulVec_apply, hi, hj]
  exact heq ▸ Matrix.posSemidef_vecMulVec_self_star e
private lemma dotProduct_vecMulVec_mulVec {n : Type*} [Fintype n] (x v : n → ℂ) :
    star x ⬝ᵥ (Matrix.vecMulVec v (star v) *ᵥ x) = ((‖star x ⬝ᵥ v‖ ^ 2 : ℝ) : ℂ) := by
  have hfac : star x ⬝ᵥ (Matrix.vecMulVec v (star v) *ᵥ x) =
      (star x ⬝ᵥ v) * star (star x ⬝ᵥ v) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Pi.star_apply,
      Finset.mul_sum, Finset.sum_mul, star_sum, star_mul, star_star]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hfac, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
end PrivateHelpers

/-! ### 1. Tensor powers and Haar unitary 1- and 2-moment operators -/

section TensorPowAndHaarMomentsExplicit
/-- The `m`-fold tensor power $U^{\otimes m}$ on `Fin m → d` via `Matrix.piKronecker`. -/
def unitaryTensorPow {d : Type*} (m : ℕ) (U : Matrix d d ℂ) :
    Matrix (Fin m → d) (Fin m → d) ℂ := Matrix.piKronecker (fun _ : Fin m ↦ U)
theorem unitaryTensorPow_def {d : Type*} (m : ℕ) (U : Matrix d d ℂ) :
    unitaryTensorPow m U = Matrix.piKronecker (fun _ : Fin m ↦ U) := rfl
@[simp, grind =] theorem unitaryTensorPow_apply {d : Type*} (m : ℕ) (U : Matrix d d ℂ)
    (σ τ : Fin m → d) : unitaryTensorPow m U σ τ = ∏ k : Fin m, U (σ k) (τ k) :=
  Matrix.piKronecker_apply (fun _ : Fin m ↦ U) σ τ
@[simp] theorem unitaryTensorPow_one {d : Type*} [DecidableEq d] (m : ℕ) :
    unitaryTensorPow m (1 : Matrix d d ℂ) = 1 := Matrix.piKronecker_one
/-- Tensor powers respect matrix multiplication: `(U * V)^⊗m = U^⊗m * V^⊗m`. -/
theorem unitaryTensorPow_mul {d : Type*} [Fintype d] (m : ℕ) (U V : Matrix d d ℂ) :
    unitaryTensorPow m (U * V) = unitaryTensorPow m U * unitaryTensorPow m V :=
  (Matrix.piKronecker_mul (fun _ : Fin m ↦ U) (fun _ : Fin m ↦ V)).symm
@[simp] theorem unitaryTensorPow_conjTranspose {d : Type*} (m : ℕ) (U : Matrix d d ℂ) :
    (unitaryTensorPow m U)ᴴ = unitaryTensorPow m Uᴴ := Matrix.piKronecker_conjTranspose _
/-- The `m`-fold tensor power of a unitary matrix is unitary. -/
theorem unitaryTensorPow_mem_unitaryGroup {d : Type*} [Fintype d] [DecidableEq d] (m : ℕ)
    {U : Matrix d d ℂ} (hU : U ∈ Matrix.unitaryGroup d ℂ) :
    unitaryTensorPow m U ∈ Matrix.unitaryGroup (Fin m → d) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, unitaryTensorPow_conjTranspose,
    ← unitaryTensorPow_mul, ← Matrix.star_eq_conjTranspose, Unitary.mul_star_self_of_mem hU,
    unitaryTensorPow_one]
/-- `unitaryTensorPow m` is continuous on `Matrix d d ℂ`. -/
theorem continuous_unitaryTensorPow {d : Type*} (m : ℕ) :
    Continuous (unitaryTensorPow (d := d) m) :=
  continuous_matrix fun σ τ ↦ by
    simp only [unitaryTensorPow_apply]
    exact continuous_finsetProd _ fun k _ ↦ continuous_id.matrix_elem (σ k) (τ k)
/-- The normalized Haar probability measure $\mu_U$ on `Matrix.unitaryGroup d ℂ`. -/
def haarUnitaryMeasure (d : Type*) [Fintype d] [DecidableEq d] :
    Measure (Matrix.unitaryGroup d ℂ) := TauCeti.haarProb (Matrix.unitaryGroup d ℂ)
theorem haarUnitaryMeasure_def (d : Type*) [Fintype d] [DecidableEq d] :
    haarUnitaryMeasure d = TauCeti.haarProb (Matrix.unitaryGroup d ℂ) := rfl
instance instIsProbabilityMeasureHaarUnitaryMeasure (d : Type*) [Fintype d] [DecidableEq d] :
    IsProbabilityMeasure (haarUnitaryMeasure d) := by rw [haarUnitaryMeasure_def]; infer_instance
instance instIsHaarMeasureHaarUnitaryMeasure (d : Type*) [Fintype d] [DecidableEq d] :
    (haarUnitaryMeasure d).IsHaarMeasure := by rw [haarUnitaryMeasure_def]; infer_instance
instance instIsMulRightInvariantHaarUnitaryMeasure (d : Type*) [Fintype d] [DecidableEq d] :
    (haarUnitaryMeasure d).IsMulRightInvariant := by rw [haarUnitaryMeasure_def]; infer_instance
instance instIsInvInvariantHaarUnitaryMeasure (d : Type*) [Fintype d] [DecidableEq d] :
    (haarUnitaryMeasure d).IsInvInvariant := by rw [haarUnitaryMeasure_def]; infer_instance
/-- The bipartite swap operator $S$ on $d \times d$, with entry $\delta_{il}\delta_{jk}$. -/
def swapOp (d : Type*) [DecidableEq d] : Matrix (d × d) (d × d) ℂ :=
  Matrix.of fun p q ↦ if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0
@[simp, grind =] theorem swapOp_apply {d : Type*} [DecidableEq d] (p q : d × d) :
    swapOp d p q = if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0 := rfl
@[simp] theorem swapOp_mul_swapOp (d : Type*) [Fintype d] [DecidableEq d] :
    swapOp d * swapOp d = 1 := by
  ext ⟨i, j⟩ ⟨k, l⟩; simp only [Matrix.mul_apply, swapOp_apply, Matrix.one_apply, Prod.mk.injEq]
  rw [Finset.sum_eq_single_of_mem (j, i) (Finset.mem_univ _) fun r _ hr ↦ by
    simp [show ¬(i = r.2 ∧ j = r.1) from fun ⟨h1, h2⟩ ↦ hr (Prod.ext h2.symm h1.symm)]]
  by_cases hik : i = k <;> by_cases hjl : j = l <;> simp [hik, hjl]
@[simp] theorem swapOp_conjTranspose (d : Type*) [DecidableEq d] : (swapOp d)ᴴ = swapOp d := by
  ext ⟨i, j⟩ ⟨k, l⟩; by_cases h : i = l ∧ j = k
  · rcases h with ⟨rfl, rfl⟩; simp [Matrix.conjTranspose_apply]
  · simp [Matrix.conjTranspose_apply, h,
      show ¬(k = j ∧ l = i) from fun ⟨h1, h2⟩ ↦ h ⟨h2.symm, h1.symm⟩]
@[simp] theorem trace_swapOp (d : Type*) [Fintype d] [DecidableEq d] :
    (swapOp d).trace = (Fintype.card d : ℂ) := by
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, swapOp_apply]
  have hrow (i : d) : (∑ j : d, if i = j ∧ j = i then (1 : ℂ) else 0) = 1 := by
    rw [Finset.sum_eq_single i] <;> simp +contextual
  simp [hrow]
end TensorPowAndHaarMomentsExplicit

section TensorPowAndHaarMoments
variable {d : Type*} [Fintype d] [DecidableEq d]
/-- The `k`-moment twirling operator
$M_\mu^{(k)}(O) = \mathbb{E}_{U \sim \mu}[U^{\dagger \otimes k} O U^{\otimes k}]$. -/
def momentTwirl (μ : Measure (Matrix.unitaryGroup d ℂ)) (k : ℕ)
    (O : Matrix (Fin k → d) (Fin k → d) ℂ) : Matrix (Fin k → d) (Fin k → d) ℂ :=
  ∫ U : Matrix.unitaryGroup d ℂ,
    (unitaryTensorPow k (U : Matrix d d ℂ))ᴴ * O * unitaryTensorPow k (U : Matrix d d ℂ) ∂μ
/-- **First-moment Haar unitary integral:**
$\mathbb{E}_{U \sim \mu_U}[U^\dagger O U] = \frac{\mathrm{Tr}(O)}{d} I$. -/
theorem momentTwirl_haarUnitary_one (O : Matrix d d ℂ) :
    ∫ U : Matrix.unitaryGroup d ℂ,
      (U : Matrix d d ℂ)ᴴ * O * (U : Matrix d d ℂ) ∂haarUnitaryMeasure d =
        (O.trace / (Fintype.card d : ℂ)) • (1 : Matrix d d ℂ) := by
  by_cases hd : Nonempty d
  · have : Nonempty d := hd
    have hfun : (fun U : Matrix.unitaryGroup d ℂ ↦
        ((U⁻¹ : Matrix.unitaryGroup d ℂ) : Matrix d d ℂ) * O *
          ((U⁻¹ : Matrix.unitaryGroup d ℂ) : Matrix d d ℂ)ᴴ) =
        fun U : Matrix.unitaryGroup d ℂ ↦ (U : Matrix d d ℂ)ᴴ * O * (U : Matrix d d ℂ) :=
      funext fun U ↦ by simp [Matrix.star_eq_conjTranspose]
    have hinv := Matrix.integral_unitaryGroup_inv
      (fun U : Matrix.unitaryGroup d ℂ ↦ (U : Matrix d d ℂ) * O * (U : Matrix d d ℂ)ᴴ)
    rw [haarUnitaryMeasure_def, ← hfun, hinv, ← Matrix.haarTwirl_def,
      Matrix.haarTwirl_eq_trace_smul_one]
  · have : IsEmpty d := not_nonempty_iff.mp hd; exact Subsingleton.elim _ _
/-- The swap operator commutes with every symmetric tensor square $U \otimes U$. -/
theorem swapOp_commute_kronecker (U : Matrix d d ℂ) :
    (U ⊗ₖ U) * swapOp d = swapOp d * (U ⊗ₖ U) := by
  ext ⟨i, j⟩ ⟨k, l⟩; simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, swapOp_apply]
  rw [Finset.sum_eq_single_of_mem (l, k) (Finset.mem_univ _) fun r _ hr ↦ by
      simp [show ¬(r.1 = l ∧ r.2 = k) from fun ⟨h1, h2⟩ ↦ hr (Prod.ext h1 h2)],
    Finset.sum_eq_single_of_mem (j, i) (Finset.mem_univ _) fun r _ hr ↦ by
      simp [show ¬(i = r.2 ∧ j = r.1) from fun ⟨h1, h2⟩ ↦ hr (Prod.ext h2.symm h1.symm)]]
  simp [mul_comm]

private def householderVec (i j : d) : d → ℂ := fun x ↦ if x = i then 1 else if x = j then 2 else 0
private def householderTwo (i j : d) : Matrix d d ℂ :=
  1 - (2 / 5 : ℂ) • Matrix.vecMulVec (householderVec i j) (star (householderVec i j))
private lemma householderTwo_mem_unitaryGroup {i j : d} (hij : i ≠ j) :
    householderTwo i j ∈ Matrix.unitaryGroup d ℂ := by
  let w := householderVec i j; let W := Matrix.vecMulVec w (star w)
  have hct : (householderTwo i j)ᴴ = householderTwo i j := by
    rw [householderTwo, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      Matrix.conjTranspose_smul, show Wᴴ = W by
        ext x y; simp [W, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]]
    congr 2; simp [star_div₀]
  have hdot : star w ⬝ᵥ w = 5 := by
    rw [dotProduct, Finset.sum_eq_add i j hij (fun x _ ⟨hxi, hxj⟩ ↦ by simp [w, householderVec,
      hxi, hxj]) (fun h ↦ (h (Finset.mem_univ _)).elim) (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp [w, householderVec, hij.symm]; norm_num
  have hWsq : W * W = (5 : ℂ) • W := by
    ext x y; simp only [W, Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul,
      Pi.star_apply]
    rw [show (∑ z, w x * star (w z) * (w z * star (w y))) = (star w ⬝ᵥ w) * (w x * star (w y)) by
      rw [dotProduct, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Pi.star_apply]; ring, hdot]
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, hct]
  change (1 - (2 / 5 : ℂ) • W) * (1 - (2 / 5 : ℂ) • W) = 1
  rw [sub_mul, mul_sub, mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_smul, hWsq, smul_smul, smul_smul]
  ext x y; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
private lemma eq_smul_one_add_smul_swapOp_of_commute (hd : 2 ≤ Fintype.card d)
    {T : Matrix (d × d) (d × d) ℂ}
    (hT : ∀ V : Matrix.unitaryGroup d ℂ,
      ((V : Matrix d d ℂ) ⊗ₖ (V : Matrix d d ℂ)) * T =
        T * ((V : Matrix d d ℂ) ⊗ₖ (V : Matrix d d ℂ))) :
    ∃ a b : ℂ, T = a • 1 + b • swapOp d := by
  have hzero : ∀ i j k l : d, ¬(i = k ∧ j = l) → ¬(i = l ∧ j = k) → T (i, j) (k, l) = 0 := by
    intro i j k l h1 h2
    have hcnt (r : d) (hneq : T (i, j) (k, l) ≠ 0) :
        (if i = r then (1 : ℕ) else 0) + (if j = r then 1 else 0) =
          (if k = r then 1 else 0) + (if l = r then 1 else 0) := by
      let f : d → ℂ := fun x ↦ if x = r then Complex.I else 1
      let D : Matrix.unitaryGroup d ℂ := ⟨Matrix.diagonal f, by
        rw [Matrix.diagonal_mem_unitary, Unitary.mem_iff]
        constructor <;> ext x <;> by_cases hx : x = r <;> simp [f, hx]⟩
      have hcomm := congrArg (fun M : Matrix (d × d) (d × d) ℂ ↦ M (i, j) (k, l)) (hT D)
      have hDk : (D : Matrix d d ℂ) ⊗ₖ (D : Matrix d d ℂ) =
          Matrix.diagonal (fun p : d × d ↦ f p.1 * f p.2) := by
        ext ⟨a, b⟩ ⟨c, e⟩
        by_cases ha : a = c <;> by_cases hb : b = e <;> simp [D, Matrix.kroneckerMap_apply, ha, hb]
      rw [hDk, Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm (T (i, j) (k, l))] at hcomm
      have hpow (x y : d) : f x * f y =
          Complex.I ^ ((if x = r then (1 : ℕ) else 0) + (if y = r then 1 else 0)) := by
        by_cases hx : x = r <;> by_cases hy : y = r <;> simp [f, hx, hy]
      have hip : ∀ {a b : ℕ}, a ≤ 2 → b ≤ 2 → Complex.I ^ a = Complex.I ^ b → a = b := by
        intro a b ha hb h; interval_cases a <;> interval_cases b <;>
          simp_all [Complex.ext_iff] <;> norm_num at h
      exact hip (by split_ifs <;> omega) (by split_ifs <;> omega)
        (by rw [← hpow, ← hpow]; exact mul_right_cancel₀ hneq hcomm)
    by_contra hneq; have hci := hcnt i hneq; have hcj := hcnt j hneq
    by_cases hij : i = j
    · subst hij; by_cases hki : k = i <;> by_cases hli : l = i
      · exact h1 ⟨hki.symm, hli.symm⟩
      all_goals simp [hki, hli] at hci
    · have hji : j ≠ i := Ne.symm hij
      by_cases hki : k = i <;> by_cases hli : l = i <;>
        by_cases hkj : k = j <;> by_cases hlj : l = j
      all_goals try exact h1 ⟨hki.symm, hlj.symm⟩
      all_goals try exact h2 ⟨hli.symm, hkj.symm⟩
      all_goals simp [hki, hli, hkj, hlj, hij, hji] at hci hcj
  have hswap (x y : d) : ∀ p q : d × d,
      T (Equiv.swap x y p.1, Equiv.swap x y p.2) (Equiv.swap x y q.1, Equiv.swap x y q.2) =
        T p q := by
    intro ⟨p1, p2⟩ ⟨q1, q2⟩; let s := Equiv.swap x y
    let P : Matrix.unitaryGroup d ℂ := ⟨(s.toPEquiv.toMatrix : Matrix d d ℂ), by
      rw [Matrix.mem_unitaryGroup_iff, show star (s.toPEquiv.toMatrix : Matrix d d ℂ) =
          (s.symm.toPEquiv.toMatrix : Matrix d d ℂ) by
        rw [Matrix.star_eq_conjTranspose, Equiv.toPEquiv_symm, PEquiv.toMatrix_symm]
        ext a b; simp [PEquiv.toMatrix_apply], ← PEquiv.toMatrix_trans, ← Equiv.toPEquiv_trans,
        Equiv.self_trans_symm, Equiv.toPEquiv_refl, PEquiv.toMatrix_refl]⟩
    let σ : Equiv.Perm (d × d) := Equiv.prodCongr s s
    have hPk : (P : Matrix d d ℂ) ⊗ₖ (P : Matrix d d ℂ) = σ.toPEquiv.toMatrix := by
      ext ⟨a, b⟩ ⟨c, e⟩
      simp only [P, σ, Matrix.kroneckerMap_apply, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
        Equiv.prodCongr_apply, Prod.map_apply, Option.mem_def, Option.some.injEq, Prod.mk.injEq]
      by_cases h1 : s a = c <;> by_cases h2 : s b = e <;> simp [h1, h2]
    have hcomm := congrArg (fun M : Matrix (d × d) (d × d) ℂ ↦ M (σ (p1, p2)) (q1, q2)) (hT P)
    rw [hPk, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv] at hcomm
    simp only [Matrix.submatrix_apply, id_eq, σ, s, Equiv.prodCongr_symm, Equiv.symm_swap,
      Equiv.prodCongr_apply, Prod.map_apply, Equiv.swap_apply_self] at hcomm
    exact hcomm.symm
  have : Nontrivial d := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨i₀, j₀, hij₀⟩ := exists_pair_ne d
  let a := T (i₀, j₀) (i₀, j₀); let b := T (i₀, j₀) (j₀, i₀)
  have hpair (i j : d) (hij : i ≠ j) : T (i, j) (i, j) = a ∧ T (i, j) (j, i) = b := by
    have h1 := hswap i i₀ (i, j) (i, j); have h2 := hswap i i₀ (i, j) (j, i)
    simp only [Equiv.swap_apply_left] at h1 h2; set j₁ := Equiv.swap i i₀ j
    have hj₁ : j₁ ≠ i₀ := fun heq ↦ hij ((Equiv.swap i i₀).injective (by simpa [j₁] using heq.symm))
    have h3 := hswap j₁ j₀ (i₀, j₁) (i₀, j₁); have h4 := hswap j₁ j₀ (i₀, j₁) (j₁, i₀)
    rw [Equiv.swap_apply_of_ne_of_ne hj₁.symm hij₀, Equiv.swap_apply_left] at h3 h4
    exact ⟨h1.symm.trans h3.symm, h2.symm.trans h4.symm⟩
  have hdiag (i : d) : T (i, i) (i, i) = T (i₀, i₀) (i₀, i₀) := by
    simpa [Equiv.swap_apply_left] using (hswap i i₀ (i, i) (i, i)).symm
  have hc0 : T (i₀, i₀) (i₀, i₀) = a + b := by
    let H : Matrix.unitaryGroup d ℂ := ⟨householderTwo i₀ j₀, householderTwo_mem_unitaryGroup hij₀⟩
    have hHii : (H : Matrix d d ℂ) i₀ i₀ = 3 / 5 := by
      simp [H, householderTwo, Matrix.vecMulVec_apply, householderVec]; norm_num
    have hHij : (H : Matrix d d ℂ) i₀ j₀ = -(4 / 5) := by
      simp [H, householderTwo, Matrix.vecMulVec_apply, householderVec, hij₀, hij₀.symm]; norm_num
    have hcomm := congrArg (fun M : Matrix (d × d) (d × d) ℂ ↦ M (i₀, i₀) (i₀, j₀)) (hT H)
    have hR : (T * ((H : Matrix d d ℂ) ⊗ₖ (H : Matrix d d ℂ))) (i₀, i₀) (i₀, j₀) =
        T (i₀, i₀) (i₀, i₀) * (-(12 / 25) : ℂ) := by
      simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply]
      rw [Finset.sum_eq_single_of_mem (i₀, i₀) (Finset.mem_univ _) fun p _ hp ↦ by
        have hne : ¬(i₀ = p.1 ∧ i₀ = p.2) := fun ⟨h1, h2⟩ ↦ hp (Prod.ext h1.symm h2.symm)
        rw [hzero i₀ i₀ p.1 p.2 hne (fun ⟨h1, h2⟩ ↦ hne ⟨h2, h1⟩), zero_mul], hHii, hHij]; ring
    have hL : (((H : Matrix d d ℂ) ⊗ₖ (H : Matrix d d ℂ)) * T) (i₀, i₀) (i₀, j₀) =
        (a + b) * (-(12 / 25) : ℂ) := by
      simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply]
      rw [Finset.sum_eq_add (i₀, j₀) (j₀, i₀) (fun heq ↦ hij₀ (congrArg Prod.fst heq))
        (fun p _ ⟨hp1, hp2⟩ ↦ by
          rw [hzero p.1 p.2 i₀ j₀ (fun ⟨h1, h2⟩ ↦ hp1 (Prod.ext h1 h2))
            (fun ⟨h1, h2⟩ ↦ hp2 (Prod.ext h1 h2)), mul_zero])
        (fun h ↦ (h (Finset.mem_univ _)).elim) (fun h ↦ (h (Finset.mem_univ _)).elim),
        hHii, hHij, (hpair j₀ i₀ hij₀.symm).2]; change _ = (T (i₀, j₀) (i₀, j₀) + b) * _; ring
    rw [hL, hR] at hcomm
    exact (mul_right_cancel₀ (by norm_num : (-(12 / 25) : ℂ) ≠ 0) hcomm).symm
  refine ⟨a, b, ?_⟩; ext ⟨i, j⟩ ⟨k, l⟩
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Prod.mk.injEq,
    swapOp_apply]
  by_cases h1 : i = k ∧ j = l
  · rcases h1 with ⟨rfl, rfl⟩
    by_cases hij : i = j
    · subst hij; simp [hdiag i, hc0]
    · simp [(hpair i j hij).1, hij]
  · by_cases h2 : i = l ∧ j = k
    · rcases h2 with ⟨rfl, rfl⟩
      have hij : i ≠ j := fun heq ↦ h1 ⟨heq, heq.symm⟩
      simp [(hpair i j hij).2, hij, hij.symm]
    · simp [hzero i j k l h1 h2, h1, h2]
/-- **Second-moment Haar unitary integral:** for `2 ≤ Fintype.card d`,
$\mathbb{E}_{U \sim \mu_U}[U^{\dagger \otimes 2} O U^{\otimes 2}]
  = \frac{1}{d^2 - 1}(\mathrm{Tr}(O) I + \mathrm{Tr}(S O) S)
    - \frac{1}{d(d^2 - 1)}(\mathrm{Tr}(O) S + \mathrm{Tr}(S O) I)$. -/
theorem momentTwirl_haarUnitary_two (hd : 2 ≤ Fintype.card d) (O : Matrix (d × d) (d × d) ℂ) :
    ∫ U : Matrix.unitaryGroup d ℂ,
      ((U : Matrix d d ℂ) ⊗ₖ (U : Matrix d d ℂ))ᴴ * O *
        ((U : Matrix d d ℂ) ⊗ₖ (U : Matrix d d ℂ)) ∂haarUnitaryMeasure d =
      (((Fintype.card d : ℂ) ^ 2 - 1)⁻¹ •
          (O.trace • (1 : Matrix (d × d) (d × d) ℂ) + (swapOp d * O).trace • swapOp d)) -
        (((Fintype.card d : ℂ) * ((Fintype.card d : ℂ) ^ 2 - 1))⁻¹ •
          (O.trace • swapOp d + (swapOp d * O).trace • (1 : Matrix (d × d) (d × d) ℂ))) := by
  let K : Matrix.unitaryGroup d ℂ → Matrix (d × d) (d × d) ℂ :=
    fun U ↦ (U : Matrix d d ℂ) ⊗ₖ (U : Matrix d d ℂ)
  let f : Matrix.unitaryGroup d ℂ → Matrix (d × d) (d × d) ℂ := fun U ↦ (K U)ᴴ * O * K U
  let T : Matrix (d × d) (d × d) ℂ := ∫ U, f U ∂haarUnitaryMeasure d
  have hf_cont : Continuous f := by
    have hk : Continuous K := continuous_matrix fun p q ↦
      (continuous_subtype_val.matrix_elem p.1 q.1).mul (continuous_subtype_val.matrix_elem p.2 q.2)
    exact (hk.matrix_conjTranspose.mul continuous_const).mul hk
  have hf_int : Integrable f (haarUnitaryMeasure d) :=
    hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hkron_unit (U : Matrix.unitaryGroup d ℂ) : K U ∈ Matrix.unitaryGroup (d × d) ℂ :=
    Matrix.kronecker_mem_unitary U.2 U.2
  have hcomm (V : Matrix.unitaryGroup d ℂ) : K V * T = T * K V := by
    have hconj : (K V)ᴴ * T * K V = T := by
      change (K V)ᴴ * (∫ U, f U ∂haarUnitaryMeasure d) * K V = ∫ U, f U ∂haarUnitaryMeasure d
      rw [mul_integral_mul hf_int (K V)ᴴ (K V),
        show (fun U ↦ (K V)ᴴ * f U * K V) = fun U ↦ f (U * V) from funext fun U ↦ by
          have hUV : K (U * V) = K U * K V := by
            simp only [K, Submonoid.coe_mul, Matrix.mul_kronecker_mul]
          simp only [f]; rw [hUV, Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc],
        haarUnitaryMeasure_def]
      exact Matrix.integral_unitaryGroup_mul_right f V
    calc K V * T = K V * ((K V)ᴴ * T * K V) := by rw [hconj]
      _ = (K V * (K V)ᴴ) * T * K V := by simp only [Matrix.mul_assoc]
      _ = T * K V := by
        rw [← Matrix.star_eq_conjTranspose, Unitary.mul_star_self_of_mem (hkron_unit V),
          Matrix.one_mul]
  obtain ⟨a, b, hTab⟩ := eq_smul_one_add_smul_swapOp_of_commute hd hcomm
  have htrT : T.trace = O.trace := by
    change (∫ U, f U ∂haarUnitaryMeasure d).trace = O.trace
    rw [trace_integral hf_int, show (fun U ↦ (f U).trace) = fun _ ↦ O.trace from funext fun U ↦ by
      simp only [f]; rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.star_eq_conjTranspose,
        Unitary.mul_star_self_of_mem (hkron_unit U), Matrix.one_mul],
      integral_const, probReal_univ, one_smul]
  have htrST : (swapOp d * T).trace = (swapOp d * O).trace := by
    have hmul : swapOp d * T = ∫ U, swapOp d * f U ∂haarUnitaryMeasure d := by
      simpa only [Matrix.mul_one] using mul_integral_mul hf_int (swapOp d) 1
    have hf_int2 : Integrable (fun U ↦ swapOp d * f U) (haarUnitaryMeasure d) :=
      (continuous_const.mul hf_cont).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [hmul, trace_integral hf_int2,
      show (fun U ↦ (swapOp d * f U).trace) = fun _ ↦ (swapOp d * O).trace from funext fun U ↦ by
        have hcyc : (swapOp d * ((K U)ᴴ * O * K U)).trace =
            (K U * swapOp d * (K U)ᴴ * O).trace := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm _ (K U)]
          simp only [Matrix.mul_assoc]
        change (swapOp d * ((K U)ᴴ * O * K U)).trace = (swapOp d * O).trace
        rw [hcyc, show K U * swapOp d = swapOp d * K U from swapOp_commute_kronecker _,
          Matrix.mul_assoc (swapOp d), ← Matrix.star_eq_conjTranspose,
          Unitary.mul_star_self_of_mem (hkron_unit U), Matrix.mul_one],
      integral_const, probReal_univ, one_smul]
  set dc : ℂ := (Fintype.card d : ℂ)
  have hdc : dc ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdc2 : dc ^ 2 - 1 ≠ 0 :=
    (show dc ^ 2 - 1 = (((Fintype.card d : ℝ) ^ 2 - 1 : ℝ) : ℂ) by simp [dc]) ▸
      Complex.ofReal_ne_zero.mpr (by
        have : (2 : ℝ) ≤ (Fintype.card d : ℝ) := by exact_mod_cast hd
        nlinarith)
  have heq1 : a * dc ^ 2 + b * dc = O.trace := by
    rw [← htrT, hTab, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one,
      trace_swapOp, Fintype.card_prod, Nat.cast_mul, ← sq, smul_eq_mul, smul_eq_mul]
  have heq2 : a * dc + b * dc ^ 2 = (swapOp d * O).trace := by
    rw [← htrST, hTab, mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one,
      swapOp_mul_swapOp, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, trace_swapOp,
      Matrix.trace_one, Fintype.card_prod, Nat.cast_mul, ← sq, smul_eq_mul, smul_eq_mul]
  have ha : a = (dc ^ 2 - 1)⁻¹ * O.trace - (dc * (dc ^ 2 - 1))⁻¹ * (swapOp d * O).trace := by
    field_simp [hdc, hdc2]; linear_combination dc * heq1 - heq2
  have hb : b = (dc ^ 2 - 1)⁻¹ * (swapOp d * O).trace - (dc * (dc ^ 2 - 1))⁻¹ * O.trace := by
    field_simp [hdc, hdc2]; linear_combination dc * heq2 - heq1
  change T = _; rw [hTab, ha, hb]
  ext p q; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
end TensorPowAndHaarMoments

/-! ### 2. T-symmetry, Z-symmetry, and Haar subgroup measures -/

section SymmetriesExplicit
/-- Group embedding of the real orthogonal group $O(d)$ into $U(d)$ via `Complex.ofReal`. -/
def orthogonalToUnitaryHom (d : Type*) [Fintype d] [DecidableEq d] :
    Matrix.orthogonalGroup d ℝ →* Matrix.unitaryGroup d ℂ where
  toFun O :=
    ⟨(O : Matrix d d ℝ).map Complex.ofReal, by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]; ext i j
      have hO := congrArg (fun M : Matrix d d ℝ ↦ M i j) (Unitary.mul_star_self_of_mem O.2)
      simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
        Matrix.map_apply, star_trivial, Complex.star_def, Complex.conj_ofReal,
        Matrix.one_apply] at hO ⊢
      rw [show (∑ k : d, ((O : Matrix d d ℝ) i k : ℂ) * ((O : Matrix d d ℝ) j k : ℂ)) =
          ((∑ k : d, (O : Matrix d d ℝ) i k * (O : Matrix d d ℝ) j k : ℝ) : ℂ) by
          simp [Complex.ofReal_sum, Complex.ofReal_mul], hO]
      by_cases h : i = j <;> simp [h]⟩
  map_one' := Subtype.ext <| by ext i j; by_cases h : i = j <;> simp [h]
  map_mul' _ _ := Subtype.ext <| by
    ext i j; simp [Submonoid.coe_mul, Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]
/-- The embedding `orthogonalToUnitaryHom d : O(d) → U(d)` is continuous. -/
theorem continuous_orthogonalToUnitaryHom (d : Type*) [Fintype d] [DecidableEq d] :
    Continuous (orthogonalToUnitaryHom d) :=
  Continuous.subtype_mk (continuous_matrix fun i j ↦
    Complex.continuous_ofReal.comp (continuous_subtype_val.matrix_elem i j)) _
/-- The embedding `orthogonalToUnitaryHom d : O(d) → U(d)` is injective. -/
theorem orthogonalToUnitaryHom_injective (d : Type*) [Fintype d] [DecidableEq d] :
    Function.Injective (orthogonalToUnitaryHom d) := fun _ _ h ↦ by
  ext i j; exact Complex.ofReal_injective
    (congrArg (fun U : Matrix.unitaryGroup d ℂ ↦ (U : Matrix d d ℂ) i j) h)
/-- The Haar probability measure $\mu_O$ on $O(d)$ pushed forward into $U(d)$. -/
def haarOrthogonalMeasure (d : Type*) [Fintype d] [DecidableEq d] :
    Measure (Matrix.unitaryGroup d ℂ) :=
  (TauCeti.haarProb (Matrix.orthogonalGroup d ℝ)).map (orthogonalToUnitaryHom d)
theorem haarOrthogonalMeasure_def (d : Type*) [Fintype d] [DecidableEq d] :
    haarOrthogonalMeasure d =
      (TauCeti.haarProb (Matrix.orthogonalGroup d ℝ)).map (orthogonalToUnitaryHom d) := rfl
instance instIsProbabilityMeasureHaarOrthogonalMeasure (d : Type*) [Fintype d] [DecidableEq d] :
    IsProbabilityMeasure (haarOrthogonalMeasure d) :=
  (Measure.isProbabilityMeasure_map_iff
    (continuous_orthogonalToUnitaryHom d).measurable.aemeasurable).mpr inferInstance
/-- Group embedding of the diagonal torus $U(1)^d$ (`d → Circle`) into $U(d)$. -/
def diagonalToUnitaryHom (d : Type*) [Fintype d] [DecidableEq d] :
    (d → Circle) →* Matrix.unitaryGroup d ℂ where
  toFun z :=
    ⟨Matrix.diagonal (fun j ↦ (z j : ℂ)), by
      rw [Matrix.diagonal_mem_unitary, Unitary.mem_iff]
      constructor <;> ext j <;> simp [← Circle.coe_inv_eq_conj, Circle.coe_ne_zero]⟩
  map_one' := Subtype.ext <| by ext i j; by_cases h : i = j <;> simp [h]
  map_mul' _ _ := Subtype.ext <| by simp
/-- The embedding `diagonalToUnitaryHom d : (d → Circle) → U(d)` is continuous. -/
theorem continuous_diagonalToUnitaryHom (d : Type*) [Fintype d] [DecidableEq d] :
    Continuous (diagonalToUnitaryHom d) := by
  refine Continuous.subtype_mk (continuous_matrix fun i j ↦ ?_) _
  by_cases hij : i = j
  · subst hij
    exact (show (fun z : d → Circle ↦
        ((diagonalToUnitaryHom d z : Matrix.unitaryGroup d ℂ) : Matrix d d ℂ) i i) =
        fun z ↦ (z i : ℂ) from funext fun _ ↦ by simp [diagonalToUnitaryHom]) ▸
      continuous_subtype_val.comp (continuous_apply i)
  · exact (show (fun z : d → Circle ↦
        ((diagonalToUnitaryHom d z : Matrix.unitaryGroup d ℂ) : Matrix d d ℂ) i j) =
        fun _ ↦ (0 : ℂ) from funext fun _ ↦ by simp [diagonalToUnitaryHom, hij]) ▸ continuous_const
/-- The embedding `diagonalToUnitaryHom d : (d → Circle) → U(d)` is injective. -/
theorem diagonalToUnitaryHom_injective (d : Type*) [Fintype d] [DecidableEq d] :
    Function.Injective (diagonalToUnitaryHom d) := fun _ _ h ↦ funext fun j ↦
  Circle.coe_injective <| by
    simpa [diagonalToUnitaryHom] using
      congrArg (fun U : Matrix.unitaryGroup d ℂ ↦ (U : Matrix d d ℂ) j j) h
/-- The Haar probability measure $\mu_D$ on the diagonal subgroup $U(1)^d$ pushed into $U(d)$. -/
def haarDiagonalMeasure (d : Type*) [Fintype d] [DecidableEq d] :
    Measure (Matrix.unitaryGroup d ℂ) :=
  (TauCeti.haarProb (d → Circle)).map (diagonalToUnitaryHom d)
theorem haarDiagonalMeasure_def (d : Type*) [Fintype d] [DecidableEq d] :
    haarDiagonalMeasure d =
      (TauCeti.haarProb (d → Circle)).map (diagonalToUnitaryHom d) := rfl
instance instIsProbabilityMeasureHaarDiagonalMeasure (d : Type*) [Fintype d] [DecidableEq d] :
    IsProbabilityMeasure (haarDiagonalMeasure d) :=
  (Measure.isProbabilityMeasure_map_iff
    (continuous_diagonalToUnitaryHom d).measurable.aemeasurable).mpr inferInstance
end SymmetriesExplicit

section SymmetriesImplicit
variable {d : Type*} [Fintype d] [DecidableEq d]
/-- **Definition S1 (T-symmetry):** a unitary $U \in U(d)$ is T-symmetric if $U^* = U$ entrywise. -/
def IsTSymmetric (U : Matrix.unitaryGroup d ℂ) : Prop :=
  (U : Matrix d d ℂ).map star = (U : Matrix d d ℂ)
theorem isTSymmetric_def (U : Matrix.unitaryGroup d ℂ) :
    IsTSymmetric U = ((U : Matrix d d ℂ).map star = (U : Matrix d d ℂ)) := rfl
@[simp, grind =] theorem isTSymmetric_iff (U : Matrix.unitaryGroup d ℂ) :
    IsTSymmetric U ↔ (U : Matrix d d ℂ).map star = (U : Matrix d d ℂ) := Iff.rfl
/-- A unitary matrix is T-symmetric iff every entry has vanishing imaginary part. -/
theorem isTSymmetric_iff_im_eq_zero (U : Matrix.unitaryGroup d ℂ) :
    IsTSymmetric U ↔ ∀ i j : d, ((U : Matrix d d ℂ) i j).im = 0 := by
  rw [isTSymmetric_iff, ← Matrix.ext_iff]
  exact forall_congr' fun _ ↦ forall_congr' fun _ ↦ by
    simp only [Matrix.map_apply, Complex.star_def, Complex.conj_eq_iff_im]
@[simp, grind =] theorem orthogonalToUnitaryHom_apply (O : Matrix.orthogonalGroup d ℝ) (i j : d) :
    ((orthogonalToUnitaryHom d O : Matrix.unitaryGroup d ℂ) : Matrix d d ℂ) i j =
      ((O : Matrix d d ℝ) i j : ℂ) := rfl
/-- Every orthogonal matrix embedded into $U(d)$ is T-symmetric. -/
theorem isTSymmetric_orthogonalToUnitaryHom (O : Matrix.orthogonalGroup d ℝ) :
    IsTSymmetric (orthogonalToUnitaryHom d O) :=
  (isTSymmetric_iff_im_eq_zero _).mpr fun _ _ ↦ by simp
/-- A unitary matrix is T-symmetric iff it lies in the image of `orthogonalToUnitaryHom`. -/
theorem isTSymmetric_iff_exists_orthogonalGroup (U : Matrix.unitaryGroup d ℂ) :
    IsTSymmetric U ↔ ∃ O : Matrix.orthogonalGroup d ℝ, orthogonalToUnitaryHom d O = U := by
  refine ⟨fun hU ↦ ?_, fun ⟨O, hO⟩ ↦ hO ▸ isTSymmetric_orthogonalToUnitaryHom O⟩
  have him := (isTSymmetric_iff_im_eq_zero U).mp hU
  let M : Matrix d d ℝ := (U : Matrix d d ℂ).map Complex.re
  have hMorth : M ∈ Matrix.orthogonalGroup d ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]; ext i j; apply Complex.ofReal_injective
    have hU1 := congrArg (fun X : Matrix d d ℂ ↦ X i j) (Unitary.mul_star_self_of_mem U.2)
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.one_apply, Matrix.transpose_apply, M, Matrix.map_apply] at hU1 ⊢
    rw [Complex.ofReal_sum]
    simp_rw [show ∀ k : d, ((((U : Matrix d d ℂ) i k).re * ((U : Matrix d d ℂ) j k).re : ℝ) : ℂ) =
        (U : Matrix d d ℂ) i k * star ((U : Matrix d d ℂ) j k) from fun k ↦ by
      rw [Complex.ofReal_mul]; exact congrArg₂ (· * ·) (Complex.ext rfl (by simp [him i k]))
        (Complex.ext rfl (by simp [him j k])), hU1]
    by_cases h : i = j <;> simp [h]
  exact ⟨⟨M, hMorth⟩, Subtype.ext <| by ext i j; exact Complex.ext rfl (by simp [M, him i j])⟩
/-- **Definition S2 (Z-symmetry):** a unitary $U \in U(d)$ is Z-symmetric if it is diagonal with
unit-modulus phases $e^{i \phi_j}$. -/
def IsZSymmetric (U : Matrix.unitaryGroup d ℂ) : Prop :=
  ∃ φ : d → ℝ, (U : Matrix d d ℂ) = Matrix.diagonal (fun j ↦ Complex.exp (Complex.I * (φ j : ℂ)))
theorem isZSymmetric_def (U : Matrix.unitaryGroup d ℂ) :
    IsZSymmetric U = ∃ φ : d → ℝ,
      (U : Matrix d d ℂ) = Matrix.diagonal (fun j ↦ Complex.exp (Complex.I * (φ j : ℂ))) := rfl
/-- A unitary matrix is Z-symmetric iff it is diagonal with entries on `Circle`. -/
theorem isZSymmetric_iff_exists_circle (U : Matrix.unitaryGroup d ℂ) :
    IsZSymmetric U ↔
      ∃ z : d → Circle, (U : Matrix d d ℂ) = Matrix.diagonal (fun j ↦ (z j : ℂ)) := by
  refine ⟨fun ⟨φ, hφ⟩ ↦ ⟨fun j ↦ Circle.exp (φ j), ?_⟩,
    fun ⟨z, hz⟩ ↦ ⟨fun j ↦ Complex.arg (z j), ?_⟩⟩
  · rw [hφ]; congr 1; funext j; simp [Circle.coe_exp, mul_comm]
  · rw [hz]; congr 1; funext j
    have h := congrArg Subtype.val (Circle.exp_arg (z j)).symm
    rw [Circle.coe_exp, mul_comm] at h; exact h
/-- A unitary matrix is Z-symmetric iff all its off-diagonal entries vanish. -/
theorem isZSymmetric_iff_diagonal (U : Matrix.unitaryGroup d ℂ) :
    IsZSymmetric U ↔ ∀ i j : d, i ≠ j → (U : Matrix d d ℂ) i j = 0 := by
  rw [isZSymmetric_iff_exists_circle]
  refine ⟨fun ⟨z, hz⟩ i j hij ↦ by rw [hz, Matrix.diagonal_apply_ne _ hij], fun hoff ↦ ?_⟩
  have hnorm (j : d) : (U : Matrix d d ℂ) j j ∈ Metric.sphere (0 : ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm]
    have hmul := congrArg (fun M : Matrix d d ℂ ↦ M j j) (Unitary.star_mul_self_of_mem U.2)
    rw [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.one_apply_eq,
      Finset.sum_eq_single j] at hmul
    · rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_mul',
        ← Complex.ofReal_pow, ← Complex.ofReal_one, Complex.ofReal_inj] at hmul
      nlinarith [norm_nonneg ((U : Matrix d d ℂ) j j)]
    · intro k _ hkj; simp [hoff k j hkj]
    · intro h; exact (h (Finset.mem_univ j)).elim
  refine ⟨fun j ↦ ⟨(U : Matrix d d ℂ) j j, hnorm j⟩, ?_⟩
  ext i j; by_cases hij : i = j
  · subst hij; simp
  · simp [hoff i j hij, Matrix.diagonal_apply_ne _ hij]
@[simp, grind =] theorem diagonalToUnitaryHom_apply (z : d → Circle) (i j : d) :
    ((diagonalToUnitaryHom d z : Matrix.unitaryGroup d ℂ) : Matrix d d ℂ) i j =
      if i = j then (z i : ℂ) else 0 := by
  by_cases h : i = j <;> simp [diagonalToUnitaryHom, h]
/-- Every diagonal torus element embedded into $U(d)$ is Z-symmetric. -/
theorem isZSymmetric_diagonalToUnitaryHom (z : d → Circle) :
    IsZSymmetric (diagonalToUnitaryHom d z) := (isZSymmetric_iff_exists_circle _).mpr ⟨z, rfl⟩
end SymmetriesImplicit

section SymmetriesClosedAE
/-- The set of T-symmetric unitary matrices is closed in `Matrix.unitaryGroup d ℂ`. -/
theorem isClosed_setOf_isTSymmetric (d : Type*) [Fintype d] [DecidableEq d] :
    IsClosed {U : Matrix.unitaryGroup d ℂ | IsTSymmetric U} :=
  isClosed_eq
    (continuous_matrix fun i j ↦ continuous_star.comp (continuous_subtype_val.matrix_elem i j))
    continuous_subtype_val
/-- Almost every unitary sampled from `haarOrthogonalMeasure d` is T-symmetric. -/
theorem ae_isTSymmetric_haarOrthogonalMeasure (d : Type*) [Fintype d] [DecidableEq d] :
    ∀ᵐ U ∂haarOrthogonalMeasure d, IsTSymmetric U := by
  rw [haarOrthogonalMeasure,
    ae_map_iff (continuous_orthogonalToUnitaryHom d).measurable.aemeasurable
      (isClosed_setOf_isTSymmetric d).measurableSet]
  exact Filter.Eventually.of_forall isTSymmetric_orthogonalToUnitaryHom
/-- The set of Z-symmetric unitary matrices is closed in `Matrix.unitaryGroup d ℂ`. -/
theorem isClosed_setOf_isZSymmetric (d : Type*) [Fintype d] [DecidableEq d] :
    IsClosed {U : Matrix.unitaryGroup d ℂ | IsZSymmetric U} := by
  rw [show {U : Matrix.unitaryGroup d ℂ | IsZSymmetric U} =
      ⋂ i : d, ⋂ j : d, ⋂ _ : i ≠ j,
        {U : Matrix.unitaryGroup d ℂ | (U : Matrix d d ℂ) i j = 0} by
      ext U; simp [isZSymmetric_iff_diagonal]]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
    isClosed_eq (continuous_subtype_val.matrix_elem i j) continuous_const
/-- Almost every unitary sampled from `haarDiagonalMeasure d` is Z-symmetric. -/
theorem ae_isZSymmetric_haarDiagonalMeasure (d : Type*) [Fintype d] [DecidableEq d] :
    ∀ᵐ U ∂haarDiagonalMeasure d, IsZSymmetric U := by
  rw [haarDiagonalMeasure,
    ae_map_iff (continuous_diagonalToUnitaryHom d).measurable.aemeasurable
      (isClosed_setOf_isZSymmetric d).measurableSet]
  exact Filter.Eventually.of_forall isZSymmetric_diagonalToUnitaryHom
end SymmetriesClosedAE

/-! ### 3. Quantum comb hierarchy (`Parallel ⊆ Sequential ⊆ General`) -/

section QuantumCombsCore
/-- Index type `((Fin m → d) × (Fin m → d)) × Fin 2` for an `m`-slot quantum tester Choi matrix. -/
abbrev CombIndex (d : Type*) (m : ℕ) : Type _ := ((Fin m → d) × (Fin m → d)) × Fin 2
/-- Action of a comb Choi operator `J` on an `m`-slot process Choi matrix `X`. -/
def combEval {d : Type*} [Fintype d] {m : ℕ} (J : Matrix (CombIndex d m) (CombIndex d m) ℂ)
    (X : Matrix ((Fin m → d) × (Fin m → d)) ((Fin m → d) × (Fin m → d)) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ := Matrix.linkProductLeft X J
theorem combEval_def {d : Type*} [Fintype d] {m : ℕ} (J : Matrix (CombIndex d m) (CombIndex d m) ℂ)
    (X : Matrix ((Fin m → d) × (Fin m → d)) ((Fin m → d) × (Fin m → d)) ℂ) :
    combEval J X = Matrix.linkProductLeft X J := rfl
/-- Action of a comb Choi operator `J` on `m` queries to `U : Matrix d d ℂ`. -/
def combApplyUnitary {d : Type*} [Fintype d] {m : ℕ}
    (J : Matrix (CombIndex d m) (CombIndex d m) ℂ) (U : Matrix d d ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  combEval J (Matrix.choiRankOne (unitaryTensorPow m U))
theorem combApplyUnitary_def {d : Type*} [Fintype d] {m : ℕ}
    (J : Matrix (CombIndex d m) (CombIndex d m) ℂ) (U : Matrix d d ℂ) :
    combApplyUnitary J U = combEval J (Matrix.choiRankOne (unitaryTensorPow m U)) := rfl
/-- Trace out the final input slot `Fin.last m` from `(Fin (m + 1) → d) × (Fin m → d)`. -/
def traceLastInput {d : Type*} [Fintype d] {m : ℕ}
    (C : Matrix ((Fin (m + 1) → d) × (Fin m → d)) ((Fin (m + 1) → d) × (Fin m → d)) ℂ) :
    Matrix ((Fin m → d) × (Fin m → d)) ((Fin m → d) × (Fin m → d)) ℂ :=
  Matrix.of fun p q ↦ ∑ x : d, C (Fin.snoc p.1 x, p.2) (Fin.snoc q.1 x, q.2)
@[simp, grind =] theorem traceLastInput_apply {d : Type*} [Fintype d] {m : ℕ}
    (C : Matrix ((Fin (m + 1) → d) × (Fin m → d)) ((Fin (m + 1) → d) × (Fin m → d)) ℂ)
    (p q : (Fin m → d) × (Fin m → d)) :
    traceLastInput C p q = ∑ x : d, C (Fin.snoc p.1 x, p.2) (Fin.snoc q.1 x, q.2) := rfl
/-- Parallel prepare-apply-measure quantum comb preparing $|\psi\rangle$, applying $U^{\otimes m}$,
and measuring $\{|\psi\rangle\langle\psi|, I - |\psi\rangle\langle\psi|\}$. -/
def parallelProtocolComb {d : Type*} [DecidableEq d] {m : ℕ}
    (ψ : EuclideanSpace ℂ (Fin m → d)) : Matrix (CombIndex d m) (CombIndex d m) ℂ :=
  (Matrix.vecMulVec ψ.ofLp (star ψ.ofLp) ⊗ₖ Matrix.vecMulVec (star ψ.ofLp) ψ.ofLp) ⊗ₖ
      Matrix.single 0 0 1 +
    (Matrix.vecMulVec ψ.ofLp (star ψ.ofLp) ⊗ₖ (1 - Matrix.vecMulVec (star ψ.ofLp) ψ.ofLp)) ⊗ₖ
      Matrix.single 1 1 1
theorem parallelProtocolComb_def {d : Type*} [DecidableEq d] {m : ℕ}
    (ψ : EuclideanSpace ℂ (Fin m → d)) :
    parallelProtocolComb ψ =
      (Matrix.vecMulVec ψ.ofLp (star ψ.ofLp) ⊗ₖ Matrix.vecMulVec (star ψ.ofLp) ψ.ofLp) ⊗ₖ
          Matrix.single 0 0 1 +
        (Matrix.vecMulVec ψ.ofLp (star ψ.ofLp) ⊗ₖ (1 - Matrix.vecMulVec (star ψ.ofLp) ψ.ofLp)) ⊗ₖ
          Matrix.single 1 1 1 := rfl
/-- Lift an `m`-slot comb `J` to an `(m + 1)`-slot comb that feeds `|x₀⟩⟨x₀|` into `Fin.last m`
and discards its output. -/
def discardLastSlotComb {d : Type*} [DecidableEq d] {m : ℕ}
    (J : Matrix (CombIndex d m) (CombIndex d m) ℂ) (x₀ : d) :
    Matrix (CombIndex d (m + 1)) (CombIndex d (m + 1)) ℂ :=
  Matrix.of fun p q ↦
    if p.1.1 (Fin.last m) = x₀ ∧ q.1.1 (Fin.last m) = x₀ ∧
        p.1.2 (Fin.last m) = q.1.2 (Fin.last m) then
      J ((Fin.init p.1.1, Fin.init p.1.2), p.2) ((Fin.init q.1.1, Fin.init q.1.2), q.2)
    else 0
@[simp, grind =] theorem discardLastSlotComb_apply {d : Type*} [DecidableEq d] {m : ℕ}
    (J : Matrix (CombIndex d m) (CombIndex d m) ℂ) (x₀ : d) (p q : CombIndex d (m + 1)) :
    discardLastSlotComb J x₀ p q =
      if p.1.1 (Fin.last m) = x₀ ∧ q.1.1 (Fin.last m) = x₀ ∧
          p.1.2 (Fin.last m) = q.1.2 (Fin.last m) then
        J ((Fin.init p.1.1, Fin.init p.1.2), p.2) ((Fin.init q.1.1, Fin.init q.1.2), q.2)
      else 0 := rfl
/-- `discardLastSlotComb` preserves positive semidefiniteness. -/
theorem posSemidef_discardLastSlotComb {d : Type*} [Finite d] [DecidableEq d] {m : ℕ}
    {J : Matrix (CombIndex d m) (CombIndex d m) ℂ} (hJ : J.PosSemidef) (x₀ : d) :
    (discardLastSlotComb J x₀).PosSemidef := by
  let e : CombIndex d (m + 1) ≃ CombIndex d m × (d × d) :=
    ⟨fun p ↦ (((Fin.init p.1.1, Fin.init p.1.2), p.2), (p.1.1 (Fin.last m), p.1.2 (Fin.last m))),
      fun q ↦ ((Fin.snoc q.1.1.1 q.2.1, Fin.snoc q.1.1.2 q.2.2), q.1.2),
      fun _ ↦ by ext <;> simp, fun _ ↦ by ext <;> simp⟩
  have heq : discardLastSlotComb J x₀ =
      (J ⊗ₖ (Matrix.single x₀ x₀ (1 : ℂ) ⊗ₖ (1 : Matrix d d ℂ))).submatrix e e := by
    ext p q; simp only [discardLastSlotComb_apply, Matrix.submatrix_apply, e, Equiv.coe_fn_mk,
      Matrix.kroneckerMap_apply, Matrix.single_apply, Matrix.one_apply]
    by_cases hx1 : p.1.1 (Fin.last m) = x₀ <;> by_cases hx2 : q.1.1 (Fin.last m) = x₀ <;>
      by_cases hy : p.1.2 (Fin.last m) = q.1.2 (Fin.last m) <;> simp [hx1, hx2, hy, Ne.symm]
  exact heq ▸
    (hJ.kronecker ((posSemidef_single_diag x₀).kronecker Matrix.PosSemidef.one)).submatrix e
end QuantumCombsCore

section QuantumCombs
variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Tensor product of the Choi operators of `m` quantum channels `Φ k`. -/
def productChannelChoi {m : ℕ} (Φ : Fin m → QuantumInformation.QuantumChannel d d) :
    Matrix ((Fin m → d) × (Fin m → d)) ((Fin m → d) × (Fin m → d)) ℂ :=
  Matrix.of fun p q ↦ ∏ k : Fin m,
    QuantumInformation.choiOperator (Φ k).toCP.toLinearMap (p.1 k, p.2 k) (q.1 k, q.2 k)
@[simp, grind =] theorem productChannelChoi_apply {m : ℕ}
    (Φ : Fin m → QuantumInformation.QuantumChannel d d) (p q : (Fin m → d) × (Fin m → d)) :
    productChannelChoi Φ p q = ∏ k : Fin m,
      QuantumInformation.choiOperator (Φ k).toCP.toLinearMap (p.1 k, p.2 k) (q.1 k, q.2 k) := rfl
/-- Tracing out all `m` output slots of `productChannelChoi Φ` yields `1`. -/
theorem partialTraceRight_productChannelChoi {m : ℕ}
    (Φ : Fin m → QuantumInformation.QuantumChannel d d) :
    (productChannelChoi Φ).partialTraceRight = 1 := by
  ext i₁ i₂; simp only [Matrix.partialTraceRight_apply, productChannelChoi_apply]
  rw [(Fintype.prod_sum fun k y ↦
    QuantumInformation.choiOperator (Φ k).toCP.toLinearMap (i₁ k, y) (i₂ k, y)).symm]
  simp_rw [show ∀ k : Fin m, (∑ y : d, QuantumInformation.choiOperator (Φ k).toCP.toLinearMap
      (i₁ k, y) (i₂ k, y)) = (1 : Matrix d d ℂ) (i₁ k) (i₂ k) from fun k ↦ by
    simpa [Matrix.partialTraceRight_apply] using
      congrArg (fun M : Matrix d d ℂ ↦ M (i₁ k) (i₂ k)) (Φ k).partialTraceRight_choiOperator]
  by_cases h : i₁ = i₂
  · subst h; simp
  · obtain ⟨k, hk⟩ := Function.ne_iff.mp h
    simpa [Matrix.one_apply, h] using Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])

/-- Unitary conjugation channel `ρ ↦ U ρ Uᴴ` as a `QuantumInformation.QuantumChannel d d`. -/
def unitaryChannel (U : Matrix.unitaryGroup d ℂ) : QuantumInformation.QuantumChannel d d :=
  QuantumInformation.QuantumChannel.ofSchrodingerKraus
    (fun _ : Unit ↦ CStarMatrix.ofMatrix (U : Matrix d d ℂ)) (by
      rw [Fintype.sum_unique]; ext i j
      have hU := congrArg (fun M : Matrix d d ℂ ↦ M i j) (Unitary.star_mul_self_of_mem U.2)
      simp only [CStarMatrix.mul_apply, CStarMatrix.conjTranspose_apply,
        CStarMatrix.ofMatrix_apply, CStarMatrix.one_apply]
      simpa [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
        Matrix.one_apply] using hU)
/-- The Choi operator of `unitaryChannel U` is `Matrix.choiRankOne U`. -/
theorem choiOperator_unitaryChannel (U : Matrix.unitaryGroup d ℂ) :
    QuantumInformation.choiOperator (unitaryChannel U).toCP.toLinearMap =
      Matrix.choiRankOne (U : Matrix d d ℂ) := by
  let K : Unit → CStarMatrix d d ℂ := fun _ ↦ CStarMatrix.ofMatrix (U : Matrix d d ℂ)
  change QuantumInformation.choiOperator (CStarMatrix.schrodingerKrausLinearMap K) = _
  simpa [K, Fintype.sum_unique] using QuantumInformation.choiOperator_schrodingerKrausLinearMap K
/-- The product Choi matrix of `m` copies of `unitaryChannel U` equals
`Matrix.choiRankOne (unitaryTensorPow m U)`. -/
theorem productChannelChoi_const_unitaryChannel (m : ℕ) (U : Matrix.unitaryGroup d ℂ) :
    productChannelChoi (fun _ : Fin m ↦ unitaryChannel U) =
      Matrix.choiRankOne (unitaryTensorPow m (U : Matrix d d ℂ)) := by
  ext ⟨i₁, o₁⟩ ⟨i₂, o₂⟩
  simp only [productChannelChoi_apply, choiOperator_unitaryChannel, Matrix.choiRankOne_apply,
    unitaryTensorPow_apply, Finset.prod_mul_distrib, star_prod]

/-- A general (possibly indefinite-causal-order) `m`-slot quantum comb Choi operator. -/
def IsQuantumComb {m : ℕ} (J : Matrix (CombIndex d m) (CombIndex d m) ℂ) : Prop :=
  J.PosSemidef ∧ ∀ Φ : Fin m → QuantumInformation.QuantumChannel d d,
    (combEval J (productChannelChoi Φ)).trace = 1
/-- Characterization of `IsQuantumComb`. -/
theorem isQuantumComb_iff {m : ℕ} (J : Matrix (CombIndex d m) (CombIndex d m) ℂ) :
    IsQuantumComb J ↔ J.PosSemidef ∧ ∀ Φ : Fin m → QuantumInformation.QuantumChannel d d,
      (combEval J (productChannelChoi Φ)).trace = 1 := Iff.rfl
/-- Every quantum comb produces a `2 × 2` density matrix when applied to any unitary `U`. -/
theorem IsQuantumComb.isDensityMatrix_combApplyUnitary {m : ℕ}
    {J : Matrix (CombIndex d m) (CombIndex d m) ℂ} (hJ : IsQuantumComb J)
    (U : Matrix.unitaryGroup d ℂ) : (combApplyUnitary J (U : Matrix d d ℂ)).IsDensityMatrix := by
  rw [Matrix.isDensityMatrix_iff]
  refine ⟨(Matrix.posSemidef_choiRankOne _).linkProductLeft hJ.1, ?_⟩
  rw [combApplyUnitary, ← productChannelChoi_const_unitaryChannel]
  exact hJ.2 (fun _ ↦ unitaryChannel U)

/-- A parallel `m`-slot quantum comb: PSD with `J.partialTraceRight = ρᵀ ⊗ₖ 1`. -/
def IsParallelComb {m : ℕ} (J : Matrix (CombIndex d m) (CombIndex d m) ℂ) : Prop :=
  J.PosSemidef ∧ ∃ ρ : Matrix (Fin m → d) (Fin m → d) ℂ,
    ρ.IsDensityMatrix ∧ J.partialTraceRight = ρᵀ ⊗ₖ (1 : Matrix (Fin m → d) (Fin m → d) ℂ)
/-- Equivalent characterization of `IsParallelComb` without transposing `ρ`. -/
theorem isParallelComb_iff_exists_kronecker_one {m : ℕ}
    (J : Matrix (CombIndex d m) (CombIndex d m) ℂ) :
    IsParallelComb J ↔ J.PosSemidef ∧ ∃ ρ : Matrix (Fin m → d) (Fin m → d) ℂ,
      ρ.IsDensityMatrix ∧ J.partialTraceRight = ρ ⊗ₖ (1 : Matrix (Fin m → d) (Fin m → d) ℂ) := by
  have htr_iff (ρ : Matrix (Fin m → d) (Fin m → d) ℂ) : ρᵀ.IsDensityMatrix ↔ ρ.IsDensityMatrix := by
    simp only [Matrix.isDensityMatrix_iff, Matrix.posSemidef_transpose_iff, Matrix.trace_transpose]
  exact and_congr_right fun _ ↦
    ⟨fun ⟨ρ, hρ, htr⟩ ↦ ⟨ρᵀ, (htr_iff ρ).mpr hρ, htr⟩,
     fun ⟨ρ, hρ, htr⟩ ↦ ⟨ρᵀ, (htr_iff ρ).mpr hρ, by simpa using htr⟩⟩

/-- Recursive Chiribella–D'Ariano–Perinotti causality condition for `J.partialTraceRight`. -/
def IsCausalOperator :
    (m : ℕ) → Matrix ((Fin m → d) × (Fin m → d)) ((Fin m → d) × (Fin m → d)) ℂ → Prop
  | 0, M => M = 1
  | m + 1, M =>
      ∃ C : Matrix ((Fin (m + 1) → d) × (Fin m → d)) ((Fin (m + 1) → d) × (Fin m → d)) ℂ,
        C.PosSemidef ∧
        (∀ i₁ o₁ i₂ o₂, M (i₁, o₁) (i₂, o₂) =
          if o₁ (Fin.last m) = o₂ (Fin.last m) then C (i₁, Fin.init o₁) (i₂, Fin.init o₂) else 0) ∧
        IsCausalOperator m (traceLastInput C)
/-- A sequential (adaptive) `m`-slot quantum comb: PSD with causal marginal. -/
def IsSequentialComb {m : ℕ} (J : Matrix (CombIndex d m) (CombIndex d m) ℂ) : Prop :=
  J.PosSemidef ∧ IsCausalOperator m J.partialTraceRight

private lemma isCausalOperator_kronecker_one :
    ∀ (m : ℕ) (ρ : Matrix (Fin m → d) (Fin m → d) ℂ),
      ρ.IsDensityMatrix → IsCausalOperator m (ρᵀ ⊗ₖ (1 : Matrix (Fin m → d) (Fin m → d) ℂ))
  | 0, ρ, hρ => by
    ext ⟨i₁, o₁⟩ ⟨i₂, o₂⟩
    obtain rfl : i₁ = i₂ := Subsingleton.elim _ _; obtain rfl : o₁ = o₂ := Subsingleton.elim _ _
    have htr : ρ i₁ i₁ = 1 := by
      simpa [Subsingleton.elim i₁ default, Matrix.trace, Fintype.sum_unique] using hρ.trace
    simp [Matrix.kroneckerMap_apply, htr]
  | m + 1, ρ, hρ => by
    let C : Matrix ((Fin (m + 1) → d) × (Fin m → d)) ((Fin (m + 1) → d) × (Fin m → d)) ℂ :=
      ρᵀ ⊗ₖ (1 : Matrix (Fin m → d) (Fin m → d) ℂ)
    let ρ' : Matrix (Fin m → d) (Fin m → d) ℂ :=
      Matrix.of fun a b ↦ ∑ x : d, ρ (Fin.snoc a x) (Fin.snoc b x)
    have hρ'_psd : ρ'.PosSemidef :=
      (show ρ' = ∑ x : d, ρ.submatrix (fun a ↦ Fin.snoc a x) (fun a ↦ Fin.snoc a x) by
        ext a b; simp [ρ', Matrix.sum_apply]) ▸
      Matrix.posSemidef_sum _ fun _ _ ↦ hρ.posSemidef.submatrix _
    have hρ'_tr : ρ'.trace = 1 := by
      have htr : ρ'.trace = ∑ p : (Fin m → d) × d, ρ (snocEquiv m p) (snocEquiv m p) := by
        simp [Matrix.trace, ρ', Fintype.sum_prod_type, snocEquiv]
      rw [htr, Equiv.sum_comp (snocEquiv m) fun f ↦ ρ f f]; exact hρ.trace
    refine ⟨C, hρ.posSemidef.transpose.kronecker Matrix.PosSemidef.one, fun i₁ o₁ i₂ o₂ ↦ ?_, ?_⟩
    · simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, C, fin_ext_init_last]
      by_cases hl : o₁ (Fin.last m) = o₂ (Fin.last m) <;>
        by_cases hi : Fin.init o₁ = Fin.init o₂ <;> simp [hl, hi]
    · rw [show traceLastInput C = ρ'ᵀ ⊗ₖ (1 : Matrix (Fin m → d) (Fin m → d) ℂ) by
        ext ⟨i₁, o₁⟩ ⟨i₂, o₂⟩
        simp [traceLastInput_apply, C, ρ', Matrix.kroneckerMap_apply, Finset.sum_mul]]
      exact isCausalOperator_kronecker_one m ρ' (Matrix.isDensityMatrix_iff.mpr ⟨hρ'_psd, hρ'_tr⟩)

/-- Every parallel comb is a sequential comb (`IsParallelComb ⊆ IsSequentialComb`). -/
theorem IsParallelComb.isSequentialComb {m : ℕ}
    {J : Matrix (CombIndex d m) (CombIndex d m) ℂ} (hJ : IsParallelComb J) :
    IsSequentialComb J :=
  let ⟨hpsd, ρ, hρ, htr⟩ := hJ; ⟨hpsd, htr ▸ isCausalOperator_kronecker_one m ρ hρ⟩

private lemma productChannelChoi_prodSnoc {m : ℕ}
    (Φ : Fin (m + 1) → QuantumInformation.QuantumChannel d d)
    (p' q' : (Fin m → d) × (Fin m → d)) (a b : d × d) :
    productChannelChoi Φ (prodSnocEquiv m (q', b)) (prodSnocEquiv m (p', a)) =
      productChannelChoi (fun k : Fin m ↦ Φ k.castSucc) q' p' *
        QuantumInformation.choiOperator (Φ (Fin.last m)).toCP.toLinearMap b a := by
  simp [productChannelChoi_apply, prodSnocEquiv, Fin.prod_univ_castSucc]

private lemma trace_productChannelChoi_transpose_mul_of_isCausalOperator :
    ∀ (m : ℕ) (M : Matrix ((Fin m → d) × (Fin m → d)) ((Fin m → d) × (Fin m → d)) ℂ),
      IsCausalOperator m M →
        ∀ Φ : Fin m → QuantumInformation.QuantumChannel d d,
          ((productChannelChoi Φ)ᵀ * M).trace = 1
  | 0, M, hM, Φ => by subst hM; simp [Matrix.trace, productChannelChoi_apply]
  | m + 1, M, ⟨C, _, hM_eq, hC⟩, Φ => by
    let Φ' : Fin m → QuantumInformation.QuantumChannel d d := fun k ↦ Φ k.castSucc
    let Jlast := QuantumInformation.choiOperator (Φ (Fin.last m)).toCP.toLinearMap
    suffices htr : ((productChannelChoi Φ)ᵀ * M).trace =
        ((productChannelChoi Φ')ᵀ * traceLastInput C).trace by
      rw [htr]
      exact trace_productChannelChoi_transpose_mul_of_isCausalOperator m (traceLastInput C) hC Φ'
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
    rw [sum_prodSnoc_pair]
    refine Finset.sum_congr rfl fun p' _ ↦ Finset.sum_congr rfl fun q' _ ↦ ?_
    simp_rw [productChannelChoi_prodSnoc]
    have hstep (x₁ x₂ : d) :
        (∑ y₁ : d, ∑ y₂ : d, productChannelChoi Φ' q' p' * Jlast (x₂, y₂) (x₁, y₁) *
          M (prodSnocEquiv m (q', (x₂, y₂))) (prodSnocEquiv m (p', (x₁, y₁)))) =
        productChannelChoi Φ' q' p' * (1 : Matrix d d ℂ) x₂ x₁ *
          C (Fin.snoc q'.1 x₂, q'.2) (Fin.snoc p'.1 x₁, p'.2) := by
      have hy (y₁ : d) :
          (∑ y₂ : d, productChannelChoi Φ' q' p' * Jlast (x₂, y₂) (x₁, y₁) *
            M (prodSnocEquiv m (q', (x₂, y₂))) (prodSnocEquiv m (p', (x₁, y₁)))) =
          productChannelChoi Φ' q' p' * Jlast (x₂, y₁) (x₁, y₁) *
            C (Fin.snoc q'.1 x₂, q'.2) (Fin.snoc p'.1 x₁, p'.2) := by
        rw [Finset.sum_eq_single_of_mem y₁ (Finset.mem_univ _) fun y₂ _ hy₂ ↦ by
          simp [prodSnocEquiv, hM_eq, hy₂]]; simp [prodSnocEquiv, hM_eq]
      simp_rw [hy, ← Finset.sum_mul, ← Finset.mul_sum]
      simpa [Jlast, Matrix.partialTraceRight_apply] using congrArg
        (fun z : ℂ ↦ productChannelChoi Φ' q' p' * z *
          C (Fin.snoc q'.1 x₂, q'.2) (Fin.snoc p'.1 x₁, p'.2))
        (congrArg (fun N : Matrix d d ℂ ↦ N x₂ x₁) (Φ (Fin.last m)).partialTraceRight_choiOperator)
    rw [show (∑ x₁ : d, ∑ y₁ : d, ∑ x₂ : d, ∑ y₂ : d,
          productChannelChoi Φ' q' p' * Jlast (x₂, y₂) (x₁, y₁) *
            M (prodSnocEquiv m (q', (x₂, y₂))) (prodSnocEquiv m (p', (x₁, y₁)))) =
        ∑ x₁ : d, ∑ x₂ : d, productChannelChoi Φ' q' p' * (1 : Matrix d d ℂ) x₂ x₁ *
          C (Fin.snoc q'.1 x₂, q'.2) (Fin.snoc p'.1 x₁, p'.2) from
        Finset.sum_congr rfl fun x₁ _ ↦ by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun x₂ _ ↦ hstep x₁ x₂,
      traceLastInput_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
    rw [Finset.sum_eq_single_of_mem x₁ (Finset.mem_univ _) fun _ _ hx₂ ↦ by simp [hx₂]]; simp

/-- Every sequential comb is a quantum comb (`IsSequentialComb ⊆ IsQuantumComb`). -/
theorem IsSequentialComb.isQuantumComb {m : ℕ}
    {J : Matrix (CombIndex d m) (CombIndex d m) ℂ} (hJ : IsSequentialComb J) :
    IsQuantumComb J :=
  ⟨hJ.1, fun Φ ↦ by
    rw [combEval, Matrix.trace_linkProductLeft]
    exact trace_productChannelChoi_transpose_mul_of_isCausalOperator m J.partialTraceRight hJ.2 Φ⟩
/-- Every parallel comb is a quantum comb (`IsParallelComb ⊆ IsQuantumComb`). -/
theorem IsParallelComb.isQuantumComb {m : ℕ}
    {J : Matrix (CombIndex d m) (CombIndex d m) ℂ} (hJ : IsParallelComb J) :
    IsQuantumComb J := hJ.isSequentialComb.isQuantumComb

private lemma convex_isCausalOperator :
    ∀ m : ℕ, Convex ℝ {M : Matrix ((Fin m → d) × (Fin m → d)) ((Fin m → d) × (Fin m → d)) ℂ |
      IsCausalOperator m M}
  | 0 => fun M₁ hM₁ M₂ hM₂ a b _ _ hab ↦ by
      change a • M₁ + b • M₂ = 1; rw [hM₁, hM₂, ← add_smul, hab, one_smul]
  | m + 1 => fun M₁ ⟨C₁, hC₁, hM₁, htr₁⟩ M₂ ⟨C₂, hC₂, hM₂, htr₂⟩ a b ha hb hab ↦ by
      refine ⟨a • C₁ + b • C₂, (hC₁.smul ha).add (hC₂.smul hb), fun i₁ o₁ i₂ o₂ ↦ ?_, ?_⟩
      · simp only [Matrix.add_apply, Matrix.smul_apply, hM₁, hM₂]
        by_cases h : o₁ (Fin.last m) = o₂ (Fin.last m) <;> simp [h]
      · exact (show traceLastInput (a • C₁ + b • C₂) =
            a • traceLastInput C₁ + b • traceLastInput C₂ by
          ext p q; simp [traceLastInput_apply, Finset.sum_add_distrib, Finset.smul_sum]) ▸
          convex_isCausalOperator m htr₁ htr₂ ha hb hab

private lemma one_sub_vecMulVec_posSemidef {n : Type*} [Fintype n] [DecidableEq n]
    {v : EuclideanSpace ℂ n} (hv : ‖v‖ = 1) :
    (1 - Matrix.vecMulVec v.ofLp (star v.ofLp)).PosSemidef := by
  have hherm : (1 - Matrix.vecMulVec v.ofLp (star v.ofLp)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_one]
    congr 1; ext i j; simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hherm fun x ↦ ?_
  let xE : EuclideanSpace ℂ n := WithLp.toLp 2 x
  have hcs : ‖@inner ℂ _ _ xE v‖ ≤ ‖xE‖ := by simpa [hv] using norm_inner_le_norm (𝕜 := ℂ) xE v
  have hnorm_sq : star x ⬝ᵥ x = ((‖xE‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.star_apply, EuclideanSpace.norm_sq_eq, Complex.ofReal_sum,
      Complex.ofReal_pow, xE]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Complex.star_def, Complex.conj_mul']
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, hnorm_sq, dotProduct_vecMulVec_mulVec,
    show star x ⬝ᵥ v.ofLp = @inner ℂ _ _ xE v by simp [PiLp.inner_apply, dotProduct, mul_comm, xE],
    ← Complex.ofReal_sub, Complex.nonneg_iff]
  exact ⟨by simp only [Complex.ofReal_re]; nlinarith [norm_nonneg (@inner ℂ _ _ xE v),
    norm_nonneg xE], (Complex.ofReal_im _).symm⟩

/-- For any unit vector `ψ`, `parallelProtocolComb ψ` is a valid parallel quantum comb. -/
theorem isParallelComb_parallelProtocolComb {m : ℕ} {ψ : EuclideanSpace ℂ (Fin m → d)}
    (hψ : ‖ψ‖ = 1) : IsParallelComb (parallelProtocolComb ψ) := by
  let ψConj : EuclideanSpace ℂ (Fin m → d) := WithLp.toLp 2 (star ψ.ofLp)
  have hψConj_norm : ‖ψConj‖ = 1 := by
    have hsq : ‖ψConj‖ ^ 2 = ‖ψ‖ ^ 2 := by simp [EuclideanSpace.norm_sq_eq, ψConj]
    nlinarith [norm_nonneg ψConj, norm_nonneg ψ, hψ]
  have hP := Matrix.posSemidef_vecMulVec_self_star ψ.ofLp
  have hPc : (Matrix.vecMulVec (star ψ.ofLp) ψ.ofLp).PosSemidef := by
    simpa [star_star] using Matrix.posSemidef_vecMulVec_self_star (star ψ.ofLp)
  have h1sub : (1 - Matrix.vecMulVec (star ψ.ofLp) ψ.ofLp).PosSemidef := by
    simpa [ψConj, star_star] using one_sub_vecMulVec_posSemidef hψConj_norm
  have htrPc : (Matrix.vecMulVec (star ψ.ofLp) ψ.ofLp).trace = 1 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, Pi.star_apply]
    rw [show (∑ i : Fin m → d, star (ψ.ofLp i) * ψ.ofLp i) = ((‖ψ‖ ^ 2 : ℝ) : ℂ) by
      simp only [EuclideanSpace.norm_sq_eq, Complex.ofReal_sum, Complex.ofReal_pow]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Complex.star_def, Complex.conj_mul'], hψ]
    norm_num
  refine ⟨((hP.kronecker hPc).kronecker (posSemidef_single_diag 0)).add
      ((hP.kronecker h1sub).kronecker (posSemidef_single_diag 1)),
    Matrix.vecMulVec (star ψ.ofLp) ψ.ofLp, Matrix.isDensityMatrix_iff.mpr ⟨hPc, htrPc⟩, ?_⟩
  rw [parallelProtocolComb, Matrix.partialTraceRight_add, Matrix.partialTraceRight_kronecker,
    Matrix.partialTraceRight_kronecker, Matrix.trace_single_eq_same, Matrix.trace_single_eq_same,
    one_smul, one_smul, ← Matrix.kronecker_add, add_sub_cancel]
  congr 1; ext i j; simp [Matrix.vecMulVec_apply, mul_comm]

/-- The `|0⟩⟨0|` outcome probability of `parallelProtocolComb ψ` on `U` equals
$|\langle \psi | U^{\otimes m} | \psi \rangle|^2$. -/
theorem combApplyUnitary_parallelProtocolComb_zero_zero {m : ℕ}
    (ψ : EuclideanSpace ℂ (Fin m → d)) (U : Matrix d d ℂ) :
    (combApplyUnitary (parallelProtocolComb ψ) U) 0 0 =
      (‖@inner ℂ _ _ ψ (WithLp.toLp 2 (unitaryTensorPow m U *ᵥ ψ.ofLp))‖ : ℂ) ^ 2 := by
  rw [show @inner ℂ _ _ ψ (WithLp.toLp 2 (unitaryTensorPow m U *ᵥ ψ.ofLp)) =
      star ψ.ofLp ⬝ᵥ (unitaryTensorPow m U *ᵥ ψ.ofLp) by
        simp [PiLp.inner_apply, dotProduct, mul_comm],
    ← Matrix.trace_choiRankOne_mul_kronecker_vecMulVec]
  simp only [combApplyUnitary, combEval, parallelProtocolComb, Matrix.linkProductLeft_apply,
    Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.single_apply, Fin.reduceEq, and_self,
    ↓reduceIte, mul_one, mul_zero, add_zero, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
  simp only [Matrix.vecMulVec_apply, Pi.star_apply]; ring
/-- The `|1⟩⟨1|` outcome probability of `parallelProtocolComb ψ` on any unitary `U` equals
$1 - |\langle \psi | U^{\otimes m} | \psi \rangle|^2$ when `‖ψ‖ = 1`. -/
theorem combApplyUnitary_parallelProtocolComb_one_one {m : ℕ}
    {ψ : EuclideanSpace ℂ (Fin m → d)} (hψ : ‖ψ‖ = 1) (U : Matrix.unitaryGroup d ℂ) :
    (combApplyUnitary (parallelProtocolComb ψ) (U : Matrix d d ℂ)) 1 1 =
      1 - (‖@inner ℂ _ _ ψ
        (WithLp.toLp 2 (unitaryTensorPow m (U : Matrix d d ℂ) *ᵥ ψ.ofLp))‖ : ℂ) ^ 2 := by
  have hQ := (isParallelComb_parallelProtocolComb hψ).isQuantumComb
  have htr := (hQ.isDensityMatrix_combApplyUnitary U).trace
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] at htr
  rw [← combApplyUnitary_parallelProtocolComb_zero_zero ψ (U : Matrix d d ℂ)]
  linear_combination htr

/-- `discardLastSlotComb` preserves `IsParallelComb`. -/
theorem isParallelComb_discardLastSlotComb {m : ℕ}
    {J : Matrix (CombIndex d m) (CombIndex d m) ℂ} (hJ : IsParallelComb J) (x₀ : d) :
    IsParallelComb (discardLastSlotComb J x₀) := by
  rcases hJ with ⟨hpsd, ρ, hρ, htr⟩
  let ρ' : Matrix (Fin (m + 1) → d) (Fin (m + 1) → d) ℂ :=
    (ρ ⊗ₖ Matrix.single x₀ x₀ (1 : ℂ)).submatrix (snocEquiv m).symm (snocEquiv m).symm
  have hρ' : ρ'.IsDensityMatrix := by
    rw [Matrix.isDensityMatrix_iff]
    refine ⟨(hρ.posSemidef.kronecker (posSemidef_single_diag x₀)).submatrix _, ?_⟩
    rw [show ρ'.trace = (ρ ⊗ₖ Matrix.single x₀ x₀ (1 : ℂ)).trace from
        Equiv.sum_comp (snocEquiv m).symm (fun p ↦ (ρ ⊗ₖ Matrix.single x₀ x₀ (1 : ℂ)) p p),
      Matrix.trace_kronecker, hρ.trace, Matrix.trace_single_eq_same, mul_one]
  refine ⟨posSemidef_discardLastSlotComb hpsd x₀, ρ', hρ', ?_⟩
  ext ⟨i₁, o₁⟩ ⟨i₂, o₂⟩
  have hpt : (discardLastSlotComb J x₀).partialTraceRight (i₁, o₁) (i₂, o₂) =
      if i₁ (Fin.last m) = x₀ ∧ i₂ (Fin.last m) = x₀ ∧ o₁ (Fin.last m) = o₂ (Fin.last m) then
        J.partialTraceRight (Fin.init i₁, Fin.init o₁) (Fin.init i₂, Fin.init o₂)
      else 0 := by
    simp only [Matrix.partialTraceRight_apply, discardLastSlotComb_apply]; split_ifs <;> simp
  rw [hpt, htr]
  simp only [ρ', Matrix.kroneckerMap_apply, Matrix.transpose_apply, Matrix.submatrix_apply,
    snocEquiv, Equiv.coe_fn_symm_mk, Matrix.single_apply, Matrix.one_apply, fin_ext_init_last]
  by_cases hi1 : i₁ (Fin.last m) = x₀ <;> by_cases hi2 : i₂ (Fin.last m) = x₀ <;>
    by_cases hl : o₁ (Fin.last m) = o₂ (Fin.last m) <;> by_cases hi : Fin.init o₁ = Fin.init o₂ <;>
    simp [hi1, hi2, hl, hi, Ne.symm]

/-- `discardLastSlotComb` preserves `IsSequentialComb`. -/
theorem isSequentialComb_discardLastSlotComb {m : ℕ}
    {J : Matrix (CombIndex d m) (CombIndex d m) ℂ} (hJ : IsSequentialComb J) (x₀ : d) :
    IsSequentialComb (discardLastSlotComb J x₀) := by
  let e : (Fin (m + 1) → d) × (Fin m → d) ≃ ((Fin m → d) × (Fin m → d)) × d :=
    ⟨fun p ↦ ((Fin.init p.1, p.2), p.1 (Fin.last m)), fun q ↦ (Fin.snoc q.1.1 q.2, q.1.2),
      fun _ ↦ by ext <;> simp, fun _ ↦ by ext <;> simp⟩
  let C : Matrix ((Fin (m + 1) → d) × (Fin m → d)) ((Fin (m + 1) → d) × (Fin m → d)) ℂ :=
    (J.partialTraceRight ⊗ₖ Matrix.single x₀ x₀ (1 : ℂ)).submatrix e e
  refine ⟨posSemidef_discardLastSlotComb hJ.1 x₀, C,
    (hJ.1.partialTraceRight.kronecker (posSemidef_single_diag x₀)).submatrix _, ?_, ?_⟩
  · intro i₁ o₁ i₂ o₂
    simp only [Matrix.partialTraceRight_apply, discardLastSlotComb_apply, C,
      Matrix.submatrix_apply, e, Equiv.coe_fn_mk, Matrix.kroneckerMap_apply, Matrix.single_apply]
    by_cases hx1 : i₁ (Fin.last m) = x₀ <;> by_cases hx2 : i₂ (Fin.last m) = x₀ <;>
      by_cases hy : o₁ (Fin.last m) = o₂ (Fin.last m) <;> simp [hx1, hx2, hy, Ne.symm]
  · have htrC : traceLastInput C = J.partialTraceRight := by
      ext ⟨i₁', o₁'⟩ ⟨i₂', o₂'⟩
      simp only [traceLastInput_apply, C, Matrix.submatrix_apply, e, Equiv.coe_fn_mk,
        Fin.init_snoc, Fin.snoc_last, Matrix.kroneckerMap_apply, Matrix.single_apply]
      rw [Finset.sum_eq_single_of_mem x₀ (Finset.mem_univ _) fun _ _ hx ↦ by simp [hx.symm]]; simp
    exact htrC ▸ hJ.2

private lemma combEval_discardLastSlotComb_productChannelChoi {m : ℕ}
    (J : Matrix (CombIndex d m) (CombIndex d m) ℂ) (x₀ : d)
    (Φ : Fin (m + 1) → QuantumInformation.QuantumChannel d d) :
    combEval (discardLastSlotComb J x₀) (productChannelChoi Φ) =
      combEval J (productChannelChoi (fun k : Fin m ↦ Φ k.castSucc)) := by
  ext c₁ c₂; simp only [combEval, Matrix.linkProductLeft_apply]; rw [sum_prodSnoc_pair]
  refine Finset.sum_congr rfl fun p' _ ↦ Finset.sum_congr rfl fun q' _ ↦ ?_
  simp_rw [productChannelChoi_prodSnoc]
  set Φ' : Fin m → QuantumInformation.QuantumChannel d d := fun k ↦ Φ k.castSucc
  set Jlast := QuantumInformation.choiOperator (Φ (Fin.last m)).toCP.toLinearMap
  rw [Finset.sum_eq_single_of_mem x₀ (Finset.mem_univ _) fun x₁ _ hx₁ ↦
    Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
      simp [prodSnocEquiv, discardLastSlotComb_apply, hx₁]]
  have hy (y₁ : d) :
      (∑ x₂ : d, ∑ y₂ : d, productChannelChoi Φ' q' p' * Jlast (x₂, y₂) (x₀, y₁) *
        discardLastSlotComb J x₀ (prodSnocEquiv m (q', (x₂, y₂)), c₁)
          (prodSnocEquiv m (p', (x₀, y₁)), c₂)) =
      productChannelChoi Φ' q' p' * Jlast (x₀, y₁) (x₀, y₁) * J (q', c₁) (p', c₂) := by
    rw [Finset.sum_eq_single_of_mem x₀ (Finset.mem_univ _) fun x₂ _ hx₂ ↦
        Finset.sum_eq_zero fun _ _ ↦ by simp [prodSnocEquiv, discardLastSlotComb_apply, hx₂],
      Finset.sum_eq_single_of_mem y₁ (Finset.mem_univ _) fun y₂ _ hy₂ ↦ by
        simp [prodSnocEquiv, discardLastSlotComb_apply, hy₂]]
    simp [prodSnocEquiv, discardLastSlotComb_apply]
  simp_rw [hy, ← Finset.sum_mul, ← Finset.mul_sum]
  have htp := congrArg (fun N : Matrix d d ℂ ↦ N x₀ x₀)
    (Φ (Fin.last m)).partialTraceRight_choiOperator
  simp only [Matrix.partialTraceRight_apply, Matrix.one_apply_eq] at htp
  rw [show (∑ y₁ : d, Jlast (x₀, y₁) (x₀, y₁)) = 1 from htp, mul_one]

/-- `discardLastSlotComb` preserves `IsQuantumComb`. -/
theorem isQuantumComb_discardLastSlotComb {m : ℕ}
    {J : Matrix (CombIndex d m) (CombIndex d m) ℂ} (hJ : IsQuantumComb J) (x₀ : d) :
    IsQuantumComb (discardLastSlotComb J x₀) :=
  ⟨posSemidef_discardLastSlotComb hJ.1 x₀, fun Φ ↦ by
    rw [combEval_discardLastSlotComb_productChannelChoi]; exact hJ.2 (fun k ↦ Φ k.castSucc)⟩
/-- Evaluating `discardLastSlotComb J x₀` on any unitary `U` equals `combApplyUnitary J U`. -/
theorem combApplyUnitary_discardLastSlotComb {m : ℕ}
    (J : Matrix (CombIndex d m) (CombIndex d m) ℂ) (x₀ : d) (U : Matrix.unitaryGroup d ℂ) :
    combApplyUnitary (discardLastSlotComb J x₀) (U : Matrix d d ℂ) =
      combApplyUnitary J (U : Matrix d d ℂ) := by
  rw [combApplyUnitary, combApplyUnitary, ← productChannelChoi_const_unitaryChannel (m + 1) U,
    ← productChannelChoi_const_unitaryChannel m U]
  exact combEval_discardLastSlotComb_productChannelChoi J x₀ (fun _ ↦ unitaryChannel U)
end QuantumCombs

section QuantumCombsExplicit
/-- The set of general `m`-slot quantum combs is convex over `ℝ`. -/
theorem convex_setOf_isQuantumComb (d : Type*) [Fintype d] [DecidableEq d] (m : ℕ) :
    Convex ℝ {J : Matrix (CombIndex d m) (CombIndex d m) ℂ | IsQuantumComb J} := by
  intro J₁ hJ₁ J₂ hJ₂ a b ha hb hab
  refine ⟨(hJ₁.1.smul ha).add (hJ₂.1.smul hb), fun Φ ↦ ?_⟩
  rw [combEval, Matrix.linkProductLeft_add_right, Matrix.linkProductLeft_smul_right,
    Matrix.linkProductLeft_smul_right, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul]
  change (a : ℂ) * (combEval J₁ (productChannelChoi Φ)).trace +
      (b : ℂ) * (combEval J₂ (productChannelChoi Φ)).trace = 1
  rw [hJ₁.2 Φ, hJ₂.2 Φ, mul_one, mul_one, ← Complex.ofReal_add, hab, Complex.ofReal_one]
/-- The set of parallel `m`-slot quantum combs is convex over `ℝ`. -/
theorem convex_setOf_isParallelComb (d : Type*) [Fintype d] [DecidableEq d] (m : ℕ) :
    Convex ℝ {J : Matrix (CombIndex d m) (CombIndex d m) ℂ | IsParallelComb J} := by
  intro J₁ ⟨hJ₁, ρ₁, hρ₁, htr₁⟩ J₂ ⟨hJ₂, ρ₂, hρ₂, htr₂⟩ a b ha hb hab
  refine ⟨(hJ₁.smul ha).add (hJ₂.smul hb), a • ρ₁ + b • ρ₂,
    Matrix.convex_setOf_isDensityMatrix hρ₁ hρ₂ ha hb hab, ?_⟩
  rw [Matrix.partialTraceRight_add, Matrix.partialTraceRight_smul, Matrix.partialTraceRight_smul,
    htr₁, htr₂, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul,
    Matrix.add_kronecker, Matrix.smul_kronecker, Matrix.smul_kronecker]
/-- The set of sequential `m`-slot quantum combs is convex over `ℝ`. -/
theorem convex_setOf_isSequentialComb (d : Type*) [Fintype d] [DecidableEq d] (m : ℕ) :
    Convex ℝ {J : Matrix (CombIndex d m) (CombIndex d m) ℂ | IsSequentialComb J} := by
  intro J₁ ⟨hJ₁, hc₁⟩ J₂ ⟨hJ₂, hc₂⟩ a b ha hb hab
  refine ⟨(hJ₁.smul ha).add (hJ₂.smul hb), ?_⟩
  rw [Matrix.partialTraceRight_add, Matrix.partialTraceRight_smul, Matrix.partialTraceRight_smul]
  exact convex_isCausalOperator m hc₁ hc₂ ha hb hab

/-- Constant-accept `m`-slot parallel comb that always outputs $|0\rangle\langle 0|$. -/
def constAcceptComb (d : Type*) [Fintype d] [DecidableEq d] (m : ℕ) :
    Matrix (CombIndex d m) (CombIndex d m) ℂ :=
  (((Fintype.card (Fin m → d) : ℝ)⁻¹ • (1 : Matrix (Fin m → d) (Fin m → d) ℂ)) ⊗ₖ
      (1 : Matrix (Fin m → d) (Fin m → d) ℂ)) ⊗ₖ Matrix.single 0 0 1
/-- Constant-reject `m`-slot parallel comb that always outputs $|1\rangle\langle 1|$. -/
def constRejectComb (d : Type*) [Fintype d] [DecidableEq d] (m : ℕ) :
    Matrix (CombIndex d m) (CombIndex d m) ℂ :=
  (((Fintype.card (Fin m → d) : ℝ)⁻¹ • (1 : Matrix (Fin m → d) (Fin m → d) ℂ)) ⊗ₖ
      (1 : Matrix (Fin m → d) (Fin m → d) ℂ)) ⊗ₖ Matrix.single 1 1 1

private lemma isParallelComb_constDiagComb (d : Type*) [Fintype d] [DecidableEq d] [Nonempty d]
    (m : ℕ) (k : Fin 2) :
    IsParallelComb ((((Fintype.card (Fin m → d) : ℝ)⁻¹ • (1 : Matrix (Fin m → d) (Fin m → d) ℂ))
      ⊗ₖ (1 : Matrix (Fin m → d) (Fin m → d) ℂ)) ⊗ₖ Matrix.single k k 1) := by
  have hρ : ((Fintype.card (Fin m → d) : ℝ)⁻¹ •
      (1 : Matrix (Fin m → d) (Fin m → d) ℂ)).IsDensityMatrix :=
    Matrix.isDensityMatrix_inv_card_smul_one
  refine ⟨(hρ.posSemidef.kronecker Matrix.PosSemidef.one).kronecker (posSemidef_single_diag k),
    (Fintype.card (Fin m → d) : ℝ)⁻¹ • 1, hρ, ?_⟩
  simp [Matrix.partialTraceRight_kronecker, Matrix.trace_single_eq_same]
/-- `constAcceptComb d m` is a parallel comb for nonempty `d`. -/
theorem isParallelComb_constAcceptComb (d : Type*) [Fintype d] [DecidableEq d] [Nonempty d]
    (m : ℕ) : IsParallelComb (constAcceptComb d m) := isParallelComb_constDiagComb d m 0
/-- `constRejectComb d m` is a parallel comb for nonempty `d`. -/
theorem isParallelComb_constRejectComb (d : Type*) [Fintype d] [DecidableEq d] [Nonempty d]
    (m : ℕ) : IsParallelComb (constRejectComb d m) := isParallelComb_constDiagComb d m 1

private lemma combApplyUnitary_constDiagComb {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    (m : ℕ) (k : Fin 2) (U : Matrix.unitaryGroup d ℂ) :
    combApplyUnitary ((((Fintype.card (Fin m → d) : ℝ)⁻¹ •
      (1 : Matrix (Fin m → d) (Fin m → d) ℂ)) ⊗ₖ (1 : Matrix (Fin m → d) (Fin m → d) ℂ)) ⊗ₖ
      Matrix.single k k 1) (U : Matrix d d ℂ) = Matrix.single k k 1 := by
  have htr := ((isParallelComb_constDiagComb d m k).isQuantumComb.isDensityMatrix_combApplyUnitary
    U).trace
  rw [combApplyUnitary, combEval, linkProductLeft_kronecker] at htr ⊢
  rw [Matrix.trace_smul, Matrix.trace_single_eq_same, smul_eq_mul, mul_one] at htr
  rw [htr, one_smul]
/-- Evaluating `constAcceptComb d m` on any unitary `U` yields $|0\rangle\langle 0|$. -/
theorem combApplyUnitary_constAcceptComb {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    (m : ℕ) (U : Matrix.unitaryGroup d ℂ) :
    combApplyUnitary (constAcceptComb d m) (U : Matrix d d ℂ) = Matrix.single 0 0 1 :=
  combApplyUnitary_constDiagComb m 0 U
/-- Evaluating `constRejectComb d m` on any unitary `U` yields $|1\rangle\langle 1|$. -/
theorem combApplyUnitary_constRejectComb {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    (m : ℕ) (U : Matrix.unitaryGroup d ℂ) :
    combApplyUnitary (constRejectComb d m) (U : Matrix d d ℂ) = Matrix.single 1 1 1 :=
  combApplyUnitary_constDiagComb m 1 U
end QuantumCombsExplicit

/-! ### 4. Performance operator, Proposition S1, and Type-I / Type-II errors -/

section PerformanceOperatorExplicit
/-- The integrand `U ↦ Matrix.choiRankOne (unitaryTensorPow m U)` is continuous on `U(d)`. -/
theorem continuous_choiRankOne_unitaryTensorPow (d : Type*) [Fintype d] [DecidableEq d] (m : ℕ) :
    Continuous (fun U : Matrix.unitaryGroup d ℂ ↦
      Matrix.choiRankOne (unitaryTensorPow m (U : Matrix d d ℂ))) := by
  have hcont : Continuous (fun U : Matrix.unitaryGroup d ℂ ↦
      unitaryTensorPow m (U : Matrix d d ℂ)) :=
    (continuous_unitaryTensorPow (d := d) m).comp continuous_subtype_val
  refine continuous_matrix fun p q ↦ ?_
  simp only [Matrix.choiRankOne_apply]
  exact (hcont.matrix_elem p.2 p.1).mul (continuous_star.comp (hcont.matrix_elem q.2 q.1))

/-- Transposed `|0⟩⟨0|` block of an `m`-slot comb Choi operator `J`. -/
def combZeroBlock {d : Type*} {m : ℕ} (J : Matrix (CombIndex d m) (CombIndex d m) ℂ) :
    Matrix ((Fin m → d) × (Fin m → d)) ((Fin m → d) × (Fin m → d)) ℂ :=
  (Matrix.of fun p q ↦ J (p, 0) (q, 0))ᵀ
@[simp, grind =] theorem combZeroBlock_apply {d : Type*} {m : ℕ}
    (J : Matrix (CombIndex d m) (CombIndex d m) ℂ) (p q : (Fin m → d) × (Fin m → d)) :
    combZeroBlock J p q = J (q, 0) (p, 0) := rfl
/-- If `J` is positive semidefinite, then `combZeroBlock J` is positive semidefinite. -/
theorem posSemidef_combZeroBlock {d : Type*} {m : ℕ}
    {J : Matrix (CombIndex d m) (CombIndex d m) ℂ} (hJ : J.PosSemidef) :
    (combZeroBlock J).PosSemidef := (hJ.submatrix (·, 0)).transpose
/-- The `(0, 0)`-block of `parallelProtocolComb ψ` equals
$|\psi\rangle\langle\psi|^* \otimes |\psi\rangle\langle\psi|$. -/
theorem combZeroBlock_parallelProtocolComb {d : Type*} [DecidableEq d] {m : ℕ}
    (ψ : EuclideanSpace ℂ (Fin m → d)) :
    combZeroBlock (parallelProtocolComb ψ) =
      Matrix.vecMulVec (star ψ.ofLp) ψ.ofLp ⊗ₖ Matrix.vecMulVec ψ.ofLp (star ψ.ofLp) := by
  ext ⟨i₁, o₁⟩ ⟨i₂, o₂⟩
  simp only [combZeroBlock_apply, parallelProtocolComb, Matrix.add_apply, Matrix.kroneckerMap_apply,
    Matrix.single_apply, Fin.reduceEq, and_self, ↓reduceIte, mul_one, mul_zero, add_zero,
    Matrix.vecMulVec_apply, Pi.star_apply]; ring
/-- Algebraic trace identity for the `(0, 0)`-entry of `Matrix.linkProductLeft A J`. -/
theorem linkProductLeft_zero_zero_eq_trace_mul_combZeroBlock {d : Type*} [Fintype d] {m : ℕ}
    (A : Matrix ((Fin m → d) × (Fin m → d)) ((Fin m → d) × (Fin m → d)) ℂ)
    (J : Matrix (CombIndex d m) (CombIndex d m) ℂ) :
    Matrix.linkProductLeft A J 0 0 = (A * combZeroBlock J).trace := by
  simp only [Matrix.linkProductLeft_apply, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    combZeroBlock_apply]; exact Finset.sum_comm
end PerformanceOperatorExplicit

section PerformanceOperator
variable {d : Type*} [Fintype d] [DecidableEq d]

/-- The `m`-slot performance operator
$\Omega_\mu^{(m)} := \mathbb{E}_{U \sim \mu}
  |U^{\otimes m}\rangle\!\rangle\langle\!\langle U^{\otimes m}|$. -/
def performanceOp (μ : Measure (Matrix.unitaryGroup d ℂ)) (m : ℕ) :
    Matrix ((Fin m → d) × (Fin m → d)) ((Fin m → d) × (Fin m → d)) ℂ :=
  ∫ U : Matrix.unitaryGroup d ℂ, Matrix.choiRankOne (unitaryTensorPow m (U : Matrix d d ℂ)) ∂μ
theorem performanceOp_def (μ : Measure (Matrix.unitaryGroup d ℂ)) (m : ℕ) :
    performanceOp μ m = ∫ U : Matrix.unitaryGroup d ℂ,
      Matrix.choiRankOne (unitaryTensorPow m (U : Matrix d d ℂ)) ∂μ := rfl
/-- The integrand `U ↦ Matrix.choiRankOne (unitaryTensorPow m U)` is integrable on `U(d)`. -/
theorem integrable_choiRankOne_unitaryTensorPow (μ : Measure (Matrix.unitaryGroup d ℂ))
    [IsFiniteMeasure μ] (m : ℕ) :
    Integrable (fun U : Matrix.unitaryGroup d ℂ ↦
      Matrix.choiRankOne (unitaryTensorPow m (U : Matrix d d ℂ))) μ :=
  (continuous_choiRankOne_unitaryTensorPow d m).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
/-- For any finite measure `μ`, `performanceOp μ m` is Hermitian. -/
theorem performanceOp_isHermitian (μ : Measure (Matrix.unitaryGroup d ℂ)) [IsFiniteMeasure μ]
    (m : ℕ) : (performanceOp μ m).IsHermitian := by
  let ctCLM : Matrix ((Fin m → d) × (Fin m → d)) ((Fin m → d) × (Fin m → d)) ℂ →L[ℝ]
      Matrix ((Fin m → d) × (Fin m → d)) ((Fin m → d) × (Fin m → d)) ℂ :=
    { toFun := Matrix.conjTranspose, map_add' := Matrix.conjTranspose_add,
      map_smul' := fun _ _ ↦ by simp, cont := continuous_id.matrix_conjTranspose }
  rw [Matrix.IsHermitian, performanceOp]; change ctCLM _ = _
  rw [← ctCLM.integral_comp_comm (integrable_choiRankOne_unitaryTensorPow μ m)]
  congr 1; funext U; exact Matrix.choiRankOne_conjTranspose _
/-- For any finite measure `μ`, `performanceOp μ m` is positive semidefinite. -/
theorem performanceOp_posSemidef (μ : Measure (Matrix.unitaryGroup d ℂ)) [IsFiniteMeasure μ]
    (m : ℕ) : (performanceOp μ m).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (performanceOp_isHermitian μ m) fun x ↦ ?_
  let f : Matrix.unitaryGroup d ℂ →
      Matrix ((Fin m → d) × (Fin m → d)) ((Fin m → d) × (Fin m → d)) ℂ :=
    fun U ↦ Matrix.choiRankOne (unitaryTensorPow m (U : Matrix d d ℂ))
  have hquad : star x ⬝ᵥ (performanceOp μ m *ᵥ x) = ∫ U, star x ⬝ᵥ (f U *ᵥ x) ∂μ :=
    ((quadFormCLM x).integral_comp_comm (integrable_choiRankOne_unitaryTensorPow μ m)).symm
  have hq_int : Integrable (fun U ↦ star x ⬝ᵥ (f U *ᵥ x)) μ :=
    ((quadFormCLM x).continuous.comp
      (continuous_choiRankOne_unitaryTensorPow d m)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hpsd (U : Matrix.unitaryGroup d ℂ) : 0 ≤ star x ⬝ᵥ (f U *ᵥ x) :=
    (Matrix.posSemidef_choiRankOne _).dotProduct_mulVec_nonneg x
  rw [hquad, Complex.nonneg_iff]
  refine ⟨?_, ?_⟩
  · rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hq_int]
    exact integral_nonneg fun U ↦ (Complex.nonneg_iff.mp (hpsd U)).1
  · rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hq_int,
      show (fun U ↦ Complex.imCLM (star x ⬝ᵥ (f U *ᵥ x))) = 0 from
        funext fun U ↦ ((Complex.nonneg_iff.mp (hpsd U)).2).symm, Pi.zero_def, integral_zero]
/-- For any probability measure `μ`, `performanceOp μ m` has trace $d^m$. -/
theorem trace_performanceOp (μ : Measure (Matrix.unitaryGroup d ℂ)) [IsProbabilityMeasure μ]
    (m : ℕ) : (performanceOp μ m).trace = (Fintype.card d : ℂ) ^ m := by
  rw [performanceOp, trace_integral (integrable_choiRankOne_unitaryTensorPow μ m),
    show (fun U : Matrix.unitaryGroup d ℂ ↦
        (Matrix.choiRankOne (unitaryTensorPow m (U : Matrix d d ℂ))).trace) =
        fun _ ↦ (Fintype.card d : ℂ) ^ m from funext fun U ↦ by
      rw [Matrix.choiRankOne_unitary_trace (by
        simpa [Matrix.star_eq_conjTranspose] using
          Unitary.star_mul_self_of_mem (unitaryTensorPow_mem_unitaryGroup m U.2)),
        Fintype.card_fun, Fintype.card_fin, Nat.cast_pow],
    integral_const, probReal_univ, one_smul]
/-- For nonempty `d` and any probability measure `μ`, `performanceOp μ m` is nonzero. -/
theorem performanceOp_ne_zero [Nonempty d] (μ : Measure (Matrix.unitaryGroup d ℂ))
    [IsProbabilityMeasure μ] (m : ℕ) : performanceOp μ m ≠ 0 := fun h ↦ by
  have htr := trace_performanceOp μ m; rw [h, Matrix.trace_zero] at htr
  exact pow_ne_zero m (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) htr.symm
/-- The kernel of $\Omega_{\mu_U}^{(m)}$ is contained in the kernel of $\Omega_\mu^{(m)}$. -/
theorem ker_performanceOp_haarUnitary_le (μ : Measure (Matrix.unitaryGroup d ℂ))
    [IsFiniteMeasure μ] (m : ℕ) :
    LinearMap.ker (performanceOp (haarUnitaryMeasure d) m).mulVecLin ≤
      LinearMap.ker (performanceOp μ m).mulVecLin := by
  intro v hv; rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
  let c : Matrix.unitaryGroup d ℂ → Matrix (Fin m → d) (Fin m → d) ℂ :=
    fun U ↦ unitaryTensorPow m (U : Matrix d d ℂ)
  let g : Matrix.unitaryGroup d ℂ → ℝ := fun U ↦ ‖star v ⬝ᵥ Matrix.vecKet (c U)‖ ^ 2
  have hg_cont : Continuous g := by
    have hc : Continuous c := (continuous_unitaryTensorPow (d := d) m).comp continuous_subtype_val
    exact (continuous_norm.comp (continuous_finsetSum _ fun p _ ↦
      continuous_const.mul (hc.matrix_elem p.2 p.1))).pow 2
  have hint_zero : ∫ U, g U ∂haarUnitaryMeasure d = 0 := by
    have h0 : star v ⬝ᵥ (performanceOp (haarUnitaryMeasure d) m *ᵥ v) = 0 := by
      rw [hv, dotProduct_zero]
    have hq : star v ⬝ᵥ (performanceOp (haarUnitaryMeasure d) m *ᵥ v) =
        ∫ U, star v ⬝ᵥ (Matrix.choiRankOne (c U) *ᵥ v) ∂haarUnitaryMeasure d :=
      ((quadFormCLM v).integral_comp_comm
        (integrable_choiRankOne_unitaryTensorPow (haarUnitaryMeasure d) m)).symm
    rw [hq] at h0
    simp_rw [show ∀ U, star v ⬝ᵥ (Matrix.choiRankOne (c U) *ᵥ v) = (g U : ℂ) from
      fun _ ↦ dotProduct_vecMulVec_mulVec v _] at h0
    have hInt : Integrable (fun U ↦ (g U : ℂ)) (haarUnitaryMeasure d) :=
      (Complex.continuous_ofReal.comp hg_cont).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hre := congrArg Complex.re h0
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hInt] at hre; simpa using hre
  have hg_ae : g =ᵐ[haarUnitaryMeasure d] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
      (hg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp hint_zero
  have hg_zero (U : Matrix.unitaryGroup d ℂ) : g U = 0 := by
    by_contra hne
    have hpos := (isOpen_lt continuous_const hg_cont).measure_pos (haarUnitaryMeasure d)
      ⟨U, lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne)⟩
    exact (ne_of_gt hpos) (measure_mono_null (fun _ hW ↦ ne_of_gt hW) hg_ae)
  have hmul_zero (U : Matrix.unitaryGroup d ℂ) : Matrix.choiRankOne (c U) *ᵥ v = 0 := by
    have hdot0 : star (Matrix.vecKet (c U)) ⬝ᵥ v = 0 := by
      have hstar := congrArg star (norm_eq_zero.mp (sq_eq_zero_iff.mp (hg_zero U)))
      simp only [dotProduct, star_sum, star_mul, Pi.star_apply, star_star, star_zero] at hstar ⊢
      simpa only [mul_comm] using hstar
    ext p; simp only [Matrix.mulVec, dotProduct, Matrix.choiRankOne_apply, Matrix.vecKet_apply,
      Pi.zero_apply, Pi.star_apply] at hdot0 ⊢
    rw [show (∑ q, c U p.2 p.1 * star (c U q.2 q.1) * v q) =
        c U p.2 p.1 * ∑ q, star (c U q.2 q.1) * v q by
        simp only [Finset.mul_sum, mul_assoc], hdot0, mul_zero]
  ext p
  let mvCLM : Matrix ((Fin m → d) × (Fin m → d)) ((Fin m → d) × (Fin m → d)) ℂ →L[ℂ] ℂ :=
    { toFun := fun M ↦ (M *ᵥ v) p, map_add' := fun _ _ ↦ by simp [Matrix.add_mulVec],
      map_smul' := fun _ _ ↦ by simp [Matrix.smul_mulVec],
      cont := continuous_finsetSum _ fun q _ ↦
        (continuous_id.matrix_elem p q).mul continuous_const }
  change mvCLM (performanceOp μ m) = 0
  rw [performanceOp, ← mvCLM.integral_comp_comm (integrable_choiRankOne_unitaryTensorPow μ m),
    show (fun U ↦ mvCLM (Matrix.choiRankOne (c U))) = 0 from
      funext fun U ↦ congrFun (hmul_zero U) p, Pi.zero_def, integral_zero]
/-- **Proposition S1 (Performance operator expectation identity):**
$\mathbb{E}_{U \sim \mu} \mathcal{C}(U^{\otimes m}) = J_{\mathcal{C}} * \Omega_\mu^{(m)}$. -/
theorem expectation_combApplyUnitary_eq_linkProductLeft {m : ℕ}
    (μ : Measure (Matrix.unitaryGroup d ℂ)) [IsFiniteMeasure μ]
    (J : Matrix (CombIndex d m) (CombIndex d m) ℂ) :
    ∫ U : Matrix.unitaryGroup d ℂ, combApplyUnitary J (U : Matrix d d ℂ) ∂μ =
      Matrix.linkProductLeft (performanceOp μ m) J :=
  (linkProductLeftCLM J).integral_comp_comm (integrable_choiRankOne_unitaryTensorPow μ m)
/-- Average Type-I error $\alpha(\mathcal{C}) =
\mathrm{Re}\,\mathbb{E}_{U \sim \mu_0}\langle 1 | \mathcal{C}(U^{\otimes m}) | 1 \rangle$. -/
def typeIError (μ₀ : Measure (Matrix.unitaryGroup d ℂ)) (m : ℕ)
    (J : Matrix (CombIndex d m) (CombIndex d m) ℂ) : ℝ :=
  (∫ U : Matrix.unitaryGroup d ℂ, (combApplyUnitary J (U : Matrix d d ℂ)) 1 1 ∂μ₀).re
theorem typeIError_def (μ₀ : Measure (Matrix.unitaryGroup d ℂ)) (m : ℕ)
    (J : Matrix (CombIndex d m) (CombIndex d m) ℂ) :
    typeIError μ₀ m J =
      (∫ U : Matrix.unitaryGroup d ℂ, (combApplyUnitary J (U : Matrix d d ℂ)) 1 1 ∂μ₀).re := rfl
/-- Average Type-II error $\beta(\mathcal{C}) =
\mathrm{Re}\,\mathbb{E}_{U \sim \mu_1}\langle 0 | \mathcal{C}(U^{\otimes m}) | 0 \rangle$. -/
def typeIIError (μ₁ : Measure (Matrix.unitaryGroup d ℂ)) (m : ℕ)
    (J : Matrix (CombIndex d m) (CombIndex d m) ℂ) : ℝ :=
  (∫ U : Matrix.unitaryGroup d ℂ, (combApplyUnitary J (U : Matrix d d ℂ)) 0 0 ∂μ₁).re
theorem typeIIError_def (μ₁ : Measure (Matrix.unitaryGroup d ℂ)) (m : ℕ)
    (J : Matrix (CombIndex d m) (CombIndex d m) ℂ) :
    typeIIError μ₁ m J =
      (∫ U : Matrix.unitaryGroup d ℂ, (combApplyUnitary J (U : Matrix d d ℂ)) 0 0 ∂μ₁).re := rfl

private lemma integrable_combApplyUnitary {m : ℕ} (μ : Measure (Matrix.unitaryGroup d ℂ))
    [IsFiniteMeasure μ] (J : Matrix (CombIndex d m) (CombIndex d m) ℂ) :
    Integrable (fun U : Matrix.unitaryGroup d ℂ ↦ combApplyUnitary J (U : Matrix d d ℂ)) μ :=
  ((linkProductLeftCLM J).continuous.comp
    (continuous_choiRankOne_unitaryTensorPow d m)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
/-- Type-I error via `performanceOp` (Eq. (S14)). -/
theorem typeIError_eq_linkProduct {m : ℕ} (μ₀ : Measure (Matrix.unitaryGroup d ℂ))
    [IsFiniteMeasure μ₀] (J : Matrix (CombIndex d m) (CombIndex d m) ℂ) :
    typeIError μ₀ m J = (Matrix.linkProductLeft (performanceOp μ₀ m) J 1 1).re := by
  rw [typeIError, ← expectation_combApplyUnitary_eq_linkProductLeft μ₀ J,
    integral_matrix_apply (integrable_combApplyUnitary μ₀ J) 1 1]
/-- Type-II error via `performanceOp` (Eq. (S15)). -/
theorem typeIIError_eq_linkProduct {m : ℕ} (μ₁ : Measure (Matrix.unitaryGroup d ℂ))
    [IsFiniteMeasure μ₁] (J : Matrix (CombIndex d m) (CombIndex d m) ℂ) :
    typeIIError μ₁ m J = (Matrix.linkProductLeft (performanceOp μ₁ m) J 0 0).re := by
  rw [typeIIError, ← expectation_combApplyUnitary_eq_linkProductLeft μ₁ J,
    integral_matrix_apply (integrable_combApplyUnitary μ₁ J) 0 0]
/-- For any probability measure `μ₀` and quantum comb `J`,
`typeIError μ₀ m J = 1 - (Matrix.linkProductLeft (performanceOp μ₀ m) J 0 0).re`. -/
theorem typeIError_eq_one_sub_zero_zero {m : ℕ} (μ₀ : Measure (Matrix.unitaryGroup d ℂ))
    [IsProbabilityMeasure μ₀] {J : Matrix (CombIndex d m) (CombIndex d m) ℂ}
    (hJ : IsQuantumComb J) :
    typeIError μ₀ m J = 1 - (Matrix.linkProductLeft (performanceOp μ₀ m) J 0 0).re := by
  have htr : (Matrix.linkProductLeft (performanceOp μ₀ m) J).trace = 1 := by
    rw [← expectation_combApplyUnitary_eq_linkProductLeft μ₀ J,
      trace_integral (integrable_combApplyUnitary μ₀ J),
      show (fun U : Matrix.unitaryGroup d ℂ ↦ (combApplyUnitary J (U : Matrix d d ℂ)).trace) =
        fun _ ↦ 1 from funext fun U ↦ (hJ.isDensityMatrix_combApplyUnitary U).trace,
      integral_const, probReal_univ, one_smul]
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] at htr
  have hre := congrArg Complex.re htr; simp only [Complex.add_re, Complex.one_re] at hre
  rw [typeIError_eq_linkProduct]; linarith
/-- Type-II error as a Hilbert–Schmidt inner product with `combZeroBlock J`. -/
theorem typeIIError_eq_re_trace_mul_zeroBlock {m : ℕ} (μ₁ : Measure (Matrix.unitaryGroup d ℂ))
    [IsFiniteMeasure μ₁] (J : Matrix (CombIndex d m) (CombIndex d m) ℂ) :
    typeIIError μ₁ m J = (performanceOp μ₁ m * combZeroBlock J).trace.re := by
  rw [typeIIError_eq_linkProduct, linkProductLeft_zero_zero_eq_trace_mul_combZeroBlock]
/-- Complementary Type-I success probability as a trace with `combZeroBlock J`. -/
theorem one_sub_typeIError_eq_re_trace_mul_zeroBlock {m : ℕ}
    (μ₀ : Measure (Matrix.unitaryGroup d ℂ)) [IsProbabilityMeasure μ₀]
    {J : Matrix (CombIndex d m) (CombIndex d m) ℂ} (hJ : IsQuantumComb J) :
    1 - typeIError μ₀ m J = (performanceOp μ₀ m * combZeroBlock J).trace.re := by
  rw [typeIError_eq_one_sub_zero_zero μ₀ hJ, linkProductLeft_zero_zero_eq_trace_mul_combZeroBlock]
  ring

private lemma linkProductLeft_performanceOp_diag_nonneg {m : ℕ}
    (μ : Measure (Matrix.unitaryGroup d ℂ)) [IsFiniteMeasure μ]
    {J : Matrix (CombIndex d m) (CombIndex d m) ℂ} (hJ : J.PosSemidef) (k : Fin 2) :
    0 ≤ (Matrix.linkProductLeft (performanceOp μ m) J k k).re :=
  (Complex.nonneg_iff.mp (((performanceOp_posSemidef μ m).linkProductLeft hJ).diag_nonneg)).1
/-- The Type-I error of any quantum comb under a finite measure is nonnegative. -/
theorem typeIError_nonneg {m : ℕ} (μ₀ : Measure (Matrix.unitaryGroup d ℂ)) [IsFiniteMeasure μ₀]
    {J : Matrix (CombIndex d m) (CombIndex d m) ℂ} (hJ : IsQuantumComb J) :
    0 ≤ typeIError μ₀ m J := by
  rw [typeIError_eq_linkProduct]; exact linkProductLeft_performanceOp_diag_nonneg μ₀ hJ.1 1
/-- The Type-II error of any quantum comb under a finite measure is nonnegative. -/
theorem typeIIError_nonneg {m : ℕ} (μ₁ : Measure (Matrix.unitaryGroup d ℂ)) [IsFiniteMeasure μ₁]
    {J : Matrix (CombIndex d m) (CombIndex d m) ℂ} (hJ : IsQuantumComb J) :
    0 ≤ typeIIError μ₁ m J := by
  rw [typeIIError_eq_linkProduct]; exact linkProductLeft_performanceOp_diag_nonneg μ₁ hJ.1 0
/-- The Type-I error of any quantum comb under a probability measure is at most `1`. -/
theorem typeIError_le_one {m : ℕ} (μ₀ : Measure (Matrix.unitaryGroup d ℂ))
    [IsProbabilityMeasure μ₀] {J : Matrix (CombIndex d m) (CombIndex d m) ℂ}
    (hJ : IsQuantumComb J) : typeIError μ₀ m J ≤ 1 := by
  rw [typeIError_eq_one_sub_zero_zero μ₀ hJ]
  linarith [linkProductLeft_performanceOp_diag_nonneg μ₀ hJ.1 0]
/-- The Type-II error of any quantum comb under a probability measure is at most `1`. -/
theorem typeIIError_le_one {m : ℕ} (μ₁ : Measure (Matrix.unitaryGroup d ℂ))
    [IsProbabilityMeasure μ₁] {J : Matrix (CombIndex d m) (CombIndex d m) ℂ}
    (hJ : IsQuantumComb J) : typeIIError μ₁ m J ≤ 1 := by
  have h0 := linkProductLeft_performanceOp_diag_nonneg μ₁ hJ.1 1
  have h1 := typeIError_eq_one_sub_zero_zero μ₁ hJ
  rw [typeIError_eq_linkProduct] at h1; rw [typeIIError_eq_linkProduct]; linarith
/-- Discarding an unused final slot preserves Type-I error identically. -/
theorem typeIError_discardLastSlotComb {m : ℕ} (μ₀ : Measure (Matrix.unitaryGroup d ℂ))
    (J : Matrix (CombIndex d m) (CombIndex d m) ℂ) (x₀ : d) :
    typeIError μ₀ (m + 1) (discardLastSlotComb J x₀) = typeIError μ₀ m J := by
  simp only [typeIError, combApplyUnitary_discardLastSlotComb]
/-- Discarding an unused final slot preserves Type-II error identically. -/
theorem typeIIError_discardLastSlotComb {m : ℕ} (μ₁ : Measure (Matrix.unitaryGroup d ℂ))
    (J : Matrix (CombIndex d m) (CombIndex d m) ℂ) (x₀ : d) :
    typeIIError μ₁ (m + 1) (discardLastSlotComb J x₀) = typeIIError μ₁ m J := by
  simp only [typeIIError, combApplyUnitary_discardLastSlotComb]
end PerformanceOperator
end Papers.arxiv_2411_14292
