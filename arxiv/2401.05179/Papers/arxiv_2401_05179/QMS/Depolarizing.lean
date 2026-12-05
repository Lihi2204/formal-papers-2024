module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Florentin Münch, Melchior Wirth, Haonan Zhang, "Intertwining Curvature Bounds for Graphs and
Quantum Markov Semigroups", arXiv:2401.05179 (v1), https://arxiv.org/abs/2401.05179v1.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Algebra.Algebra.Bilinear
public import Papers.arxiv_2401_05179.Graph.Bounds
public import Papers.arxiv_2401_05179.QMS.Dephasing
public import Papers.arxiv_2401_05179.QMS.Intertwining

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.RingTheory.TensorProduct.Finite
import TauCeti.Analysis.InnerProductSpace.Positive.Basic
import TauCeti.Analysis.InnerProductSpace.Symmetric.FunctionalCalculus

/-!
# Gradient Estimate for the Depolarizing Semigroup

Formalizes Section 3.3 (lines 1377–1645) of Münch, Wirth, and Zhang (`arXiv:2401.05179v1`):
generator (`depolarizingExpectation`, `depolarizingGenerator`), explicit calculus
(`lem:diff_calc_depolarizing`: `depolarizingFODC`), weighted inner product remark (L1399–1404),
eigenbasis orthogonality (`lem:orthogonality_depolarizing`), sharp gradient estimate
(`thm:GE_depolarizing`: `depolarizing_satisfiesGradEst`), symmetric-mean extension
(`depolarizing_satisfiesGradEstAll_of_symm`), and `Fin 2` asymmetric/non-Hermitian counterexample
(`depolarizing_not_satisfiesGradEstAll_leftTrivial`).

## Formalization notes

* `Draft_2024_01_09_f.tex` L1402 (`arXiv:2401.05179v1`): $f(L(\rho)R(\rho)^{-1}) R(\rho)$ is
  written $\Lambda(L(\rho), R(\rho))$, whereas by $\Lambda(s, t) = s f(t/s)$ it equals
  $\Lambda(R(\rho), L(\rho))$; both agree for symmetric $\Lambda$ or on $\partial A$ with $A = A^*$.
* `Draft_2024_01_09_f.tex` L1454 (`lem:orthogonality_depolarizing`): the middle cross terms equal
  $-n^{-2}(\delta_{ip}\delta_{jp}\delta_{kq}\delta_{lq} +
  \delta_{pk}\delta_{pl}\delta_{iq}\delta_{jq})$ rather than
  $-2 n^{-2}\delta_{ip}\delta_{jp}\delta_{kq}\delta_{lq}$; both vanish for $k \ne l$.
-/

@[expose] public section

open scoped ComplexOrder MatrixOrder Matrix InnerProductSpace TensorProduct

namespace Papers.arxiv_2401_05179
namespace QuantumMarkovSemigroup
section DepolarizingSemigroup

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

attribute [local instance] FirstOrderDiffCalc.addCommGroup FirstOrderDiffCalc.moduleC
  FirstOrderDiffCalc.finiteDim FirstOrderDiffCalc.bimodule

/-! ### Depolarizing generator, semigroup formula, and tracial symmetry -/

/-- Generator $\mathcal{L}(A) = A - \tau(A)\mathbf{1}$ of the depolarizing semigroup. -/
noncomputable def depolarizingGenerator : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ :=
  dephasingGenerator depolarizingExpectation

@[simp] lemma depolarizingGenerator_apply (A : Matrix ι ι ℂ) :
    depolarizingGenerator A = A - normTrace A • (1 : Matrix ι ι ℂ) := rfl

omit [Fintype ι] [DecidableEq ι] in
private lemma ode_neg_id_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (p : ℝ → E) (v : E) (t : ℝ) (h0 : p 0 = v) (hd : ∀ s, HasDerivAt p (-p s) s) :
    p t = (Real.exp (-t) : ℂ) • v := by
  have hexp : ∀ s, HasDerivAt (fun u : ℝ ↦ (Real.exp u : ℂ) • p u) 0 s := fun s ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ (Real.exp u : ℂ)) (Real.exp s : ℂ) s := by
      simpa [Function.comp_def] using
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s (Real.hasDerivAt_exp s)
    have hsm := h1.smul (hd s)
    rwa [smul_neg, neg_add_cancel] at hsm
  have hc := is_const_of_deriv_eq_zero (fun s ↦ (hexp s).differentiableAt)
    (fun s ↦ (hexp s).deriv) t 0
  simp only [Real.exp_zero, Complex.ofReal_one, one_smul, h0] at hc
  have hsc := congrArg (fun x ↦ (Real.exp (-t) : ℂ) • x) hc
  rwa [smul_smul, ← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
    Complex.ofReal_one, one_smul] at hsc

omit [Fintype ι] [DecidableEq ι] in
private lemma sum_swap2 {α β γ : Type*} [Fintype α] [Fintype β] [AddCommMonoid γ]
    (f : α → α → β → β → γ) :
    (∑ i, ∑ j, ∑ k, ∑ l, f i j k l) = ∑ k, ∑ l, ∑ i, ∑ j, f i j k l := by
  trans ∑ p : α × α, ∑ q : β × β, f p.1 p.2 q.1 q.2
  · rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      (Fintype.sum_prod_type (fun q : β × β ↦ f _ _ q.1 q.2)).symm
  · rw [Finset.sum_comm, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Fintype.sum_prod_type (fun p : α × α ↦ f p.1 p.2 _ _)

/-- Explicit formula $P_t(A) = e^{-t} A + (1 - e^{-t}) \tau(A)\mathbf{1}$. -/
theorem semigroupExp_depolarizingGenerator [Nonempty ι] (t : ℝ) (A : Matrix ι ι ℂ) :
    semigroupExp depolarizingGenerator t A = (Real.exp (-t) : ℂ) • A +
      (1 - (Real.exp (-t) : ℂ)) • (normTrace A • (1 : Matrix ι ι ℂ)) := by
  simpa [depolarizingGenerator, Complex.ofReal_sub] using
    (isConditionalExpectation_depolarizingExpectation ι).semigroupExp_dephasingGenerator t A

/-- The depolarizing generator generates a quantum Markov semigroup. -/
theorem depolarizingGenerator_isQMSGenerator [Nonempty ι] :
    IsQMSGenerator (depolarizingGenerator (ι := ι)) :=
  (isConditionalExpectation_depolarizingExpectation ι).dephasing_isQMSGenerator

/-- The depolarizing generator is tracially symmetric. -/
theorem depolarizingGenerator_isTraciallySymmetric [Nonempty ι] :
    IsTraciallySymmetric (depolarizingGenerator (ι := ι)) := by
  rw [isTraciallySymmetric_iff_traceAdjoint_eq, eq_comm, eq_traceAdjoint_iff]
  intro A B; simp [sub_mul, mul_sub, mul_comm]

private lemma traceAdjoint_semigroupExp_depolarizingGenerator [Nonempty ι] {t : ℝ} (ht : 0 ≤ t) :
    traceAdjoint (semigroupExp (depolarizingGenerator (ι := ι)) t) =
      semigroupExp depolarizingGenerator t := by
  have h := depolarizingGenerator_isTraciallySymmetric (ι := ι) t ht; rwa [gnsAdjoint_one] at h

/-! ### Explicit first-order differential calculus (`lem:diff_calc_depolarizing`) -/

/-- Canonical equivalence identifying $M_n(\mathbb{C}) \otimes M_n(\mathbb{C})$ with
`ι → ι → Matrix ι ι ℂ` via $A \otimes B \mapsto (i, j \mapsto A_{ij} B)$. -/
noncomputable def tensorToFun : (Matrix ι ι ℂ ⊗[ℂ] Matrix ι ι ℂ) ≃ₗ[ℂ] (ι → ι → Matrix ι ι ℂ) :=
  LinearEquiv.ofLinearMap
    (TensorProduct.lift
      { toFun := fun A ↦
          { toFun := fun B i j ↦ A i j • B
            map_add' := fun _ _ ↦ by ext i j r s; simp [mul_add]
            map_smul' := fun _ _ ↦ by ext i j r s; simp [mul_left_comm] }
        map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by ext i j r s; simp [add_mul]
        map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by ext i j r s; simp [mul_assoc] })
    { toFun := fun f ↦ ∑ i : ι, ∑ j : ι, Matrix.single i j (1 : ℂ) ⊗ₜ[ℂ] f i j
      map_add' := fun _ _ ↦ by simp [TensorProduct.tmul_add, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [TensorProduct.tmul_smul, Finset.smul_sum] }
    (LinearMap.ext fun f ↦ by
      ext i j r s; simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, map_sum,
        TensorProduct.lift.tmul, Finset.sum_apply, Matrix.sum_apply, Matrix.smul_apply,
        Matrix.single_apply, smul_eq_mul, LinearMap.id_apply]
      rw [Finset.sum_eq_single i (fun _ _ ha ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [ha])
          (by simp), Finset.sum_eq_single j (fun _ _ hb ↦ by simp [hb]) (by simp)]; simp)
    (TensorProduct.ext' fun A B ↦ by
      simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, TensorProduct.lift.tmul,
        LinearMap.id_apply, ← TensorProduct.smul_tmul, ← TensorProduct.sum_tmul,
        ← matrix_eq_sum_single A])

@[simp] lemma tensorToFun_tmul (A B : Matrix ι ι ℂ) (i j : ι) :
    tensorToFun (A ⊗ₜ[ℂ] B) i j = A i j • B := by simp [tensorToFun]
/-- Wrapper over `Matrix ι ι ℂ ⊗[ℂ] Matrix ι ι ℂ` carrying
$\langle \cdot, \cdot \rangle_{\tau \otimes \tau}$. -/
@[ext] structure DepolarizingTensor (ι : Type*) where
  /-- Underlying tensor in `Matrix ι ι ℂ ⊗[ℂ] Matrix ι ι ℂ`. -/
  val : Matrix ι ι ℂ ⊗[ℂ] Matrix ι ι ℂ
omit [Fintype ι] [DecidableEq ι] in
instance instAddCommGroupDepolarizingTensor : AddCommGroup (DepolarizingTensor ι) where
  zero := ⟨0⟩; add x y := ⟨x.val + y.val⟩; neg x := ⟨-x.val⟩; sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩; zsmul n x := ⟨n • x.val⟩
  add_assoc _ _ _ := DepolarizingTensor.ext (add_assoc _ _ _)
  zero_add _ := DepolarizingTensor.ext (zero_add _)
  add_zero _ := DepolarizingTensor.ext (add_zero _)
  nsmul_zero _ := DepolarizingTensor.ext (zero_nsmul _)
  nsmul_succ _ _ := DepolarizingTensor.ext (succ_nsmul _ _)
  zsmul_zero' _ := DepolarizingTensor.ext (zero_zsmul _)
  zsmul_succ' n x := DepolarizingTensor.ext (by
    change ((n + 1 : ℕ) : ℤ) • x.val = (n : ℤ) • x.val + x.val
    push_cast; rw [add_zsmul, one_zsmul])
  zsmul_neg' n x := DepolarizingTensor.ext (by
    change Int.negSucc n • x.val = -(((n + 1 : ℕ) : ℤ) • x.val)
    rw [negSucc_zsmul, natCast_zsmul])
  add_comm _ _ := DepolarizingTensor.ext (add_comm _ _)
  sub_eq_add_neg _ _ := DepolarizingTensor.ext (sub_eq_add_neg _ _)
  neg_add_cancel _ := DepolarizingTensor.ext (neg_add_cancel _)
omit [Fintype ι] [DecidableEq ι] in
instance instModuleDepolarizingTensor : Module ℂ (DepolarizingTensor ι) where
  smul c x := ⟨c • x.val⟩; one_smul _ := DepolarizingTensor.ext (one_smul _ _)
  mul_smul _ _ _ := DepolarizingTensor.ext (mul_smul _ _ _)
  smul_zero _ := DepolarizingTensor.ext (smul_zero _)
  smul_add _ _ _ := DepolarizingTensor.ext (smul_add _ _ _)
  add_smul _ _ _ := DepolarizingTensor.ext (add_smul _ _ _)
  zero_smul _ := DepolarizingTensor.ext (zero_smul ℂ _)
omit [Fintype ι] [DecidableEq ι] in
/-- `ℂ`-linear equivalence `DepolarizingTensor ι ≃ₗ[ℂ] (Matrix ι ι ℂ ⊗[ℂ] Matrix ι ι ℂ)`. -/
def depTensorEquiv : DepolarizingTensor ι ≃ₗ[ℂ] (Matrix ι ι ℂ ⊗[ℂ] Matrix ι ι ℂ) where
  toFun := DepolarizingTensor.val; invFun := DepolarizingTensor.mk
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl
omit [Fintype ι] [DecidableEq ι] in
noncomputable instance instFiniteDimensionalDepolarizingTensor [Finite ι] :
    FiniteDimensional ℂ (DepolarizingTensor ι) := depTensorEquiv.symm.finiteDimensional
lemma depTensor_lin_ext {f g : DepolarizingTensor ι →ₗ[ℂ] DepolarizingTensor ι}
    (h : ∀ A B, f ⟨A ⊗ₜ[ℂ] B⟩ = g ⟨A ⊗ₜ[ℂ] B⟩) : f = g :=
  LinearMap.ext fun x ↦ LinearMap.congr_fun (TensorProduct.ext' (M := Matrix ι ι ℂ)
    (N := Matrix ι ι ℂ) (P₂ := DepolarizingTensor ι) (g := f.comp depTensorEquiv.symm.toLinearMap)
    (h := g.comp depTensorEquiv.symm.toLinearMap) h) x.val

/-- Left multiplication $L(M)(A \otimes B) = (MA) \otimes B$ on `DepolarizingTensor ι`. -/
noncomputable def depLeftMulOp :
    Matrix ι ι ℂ →ₗ[ℂ] (DepolarizingTensor ι →ₗ[ℂ] DepolarizingTensor ι) where
  toFun M := depTensorEquiv.symm.toLinearMap ∘ₗ
    TensorProduct.map (LinearMap.mulLeft ℂ M) LinearMap.id ∘ₗ depTensorEquiv.toLinearMap
  map_add' A B := depTensor_lin_ext fun X Y ↦ DepolarizingTensor.ext <| by
    change ((A + B) * X) ⊗ₜ[ℂ] Y = (A * X) ⊗ₜ[ℂ] Y + (B * X) ⊗ₜ[ℂ] Y
    simp [add_mul, TensorProduct.add_tmul]
  map_smul' c A := depTensor_lin_ext fun X Y ↦ DepolarizingTensor.ext <| by
    change ((c • A) * X) ⊗ₜ[ℂ] Y = c • ((A * X) ⊗ₜ[ℂ] Y)
    simp [TensorProduct.smul_tmul']
/-- Right multiplication $R(M)(A \otimes B) = A \otimes (BM)$ on `DepolarizingTensor ι`. -/
noncomputable def depRightMulOp :
    Matrix ι ι ℂ →ₗ[ℂ] (DepolarizingTensor ι →ₗ[ℂ] DepolarizingTensor ι) where
  toFun M := depTensorEquiv.symm.toLinearMap ∘ₗ
    TensorProduct.map LinearMap.id (LinearMap.mulRight ℂ M) ∘ₗ depTensorEquiv.toLinearMap
  map_add' A B := depTensor_lin_ext fun X Y ↦ DepolarizingTensor.ext <| by
    change X ⊗ₜ[ℂ] (Y * (A + B)) = X ⊗ₜ[ℂ] (Y * A) + X ⊗ₜ[ℂ] (Y * B)
    simp [mul_add, TensorProduct.tmul_add]
  map_smul' c A := depTensor_lin_ext fun X Y ↦ DepolarizingTensor.ext <| by
    change X ⊗ₜ[ℂ] (Y * (c • A)) = c • (X ⊗ₜ[ℂ] (Y * A))
    simp [TensorProduct.tmul_smul]

@[simp] lemma depLeftMulOp_tmul (M A B : Matrix ι ι ℂ) :
    depLeftMulOp M ⟨A ⊗ₜ[ℂ] B⟩ = ⟨(M * A) ⊗ₜ[ℂ] B⟩ := by simp [depLeftMulOp, depTensorEquiv]
@[simp] lemma depRightMulOp_tmul (M A B : Matrix ι ι ℂ) :
    depRightMulOp M ⟨A ⊗ₜ[ℂ] B⟩ = ⟨A ⊗ₜ[ℂ] (B * M)⟩ := by simp [depRightMulOp, depTensorEquiv]
lemma depLeftMulOp_one (x : DepolarizingTensor ι) : depLeftMulOp 1 x = x :=
  LinearMap.congr_fun (depTensor_lin_ext (g := LinearMap.id) fun _ _ ↦ by simp) x
lemma depRightMulOp_one (x : DepolarizingTensor ι) : depRightMulOp 1 x = x :=
  LinearMap.congr_fun (depTensor_lin_ext (g := LinearMap.id) fun _ _ ↦ by simp) x
lemma depLeftMulOp_mul (A₁ A₂ : Matrix ι ι ℂ) (x : DepolarizingTensor ι) :
    depLeftMulOp (A₁ * A₂) x = depLeftMulOp A₁ (depLeftMulOp A₂ x) :=
  LinearMap.congr_fun (depTensor_lin_ext (g := (depLeftMulOp A₁).comp (depLeftMulOp A₂))
    fun _ _ ↦ by simp [Matrix.mul_assoc]) x
lemma depRightMulOp_mul (B₁ B₂ : Matrix ι ι ℂ) (x : DepolarizingTensor ι) :
    depRightMulOp (B₁ * B₂) x = depRightMulOp B₂ (depRightMulOp B₁ x) :=
  LinearMap.congr_fun (depTensor_lin_ext (g := (depRightMulOp B₂).comp (depRightMulOp B₁))
    fun _ _ ↦ by simp [Matrix.mul_assoc]) x
lemma depBimod_assoc (A B : Matrix ι ι ℂ) (x : DepolarizingTensor ι) :
    depRightMulOp B (depLeftMulOp A x) = depLeftMulOp A (depRightMulOp B x) :=
  LinearMap.congr_fun (depTensor_lin_ext (f := (depRightMulOp B).comp (depLeftMulOp A))
    (g := (depLeftMulOp A).comp (depRightMulOp B)) fun _ _ ↦ by simp) x

/-- $M_n(\mathbb{C})$-valued inner product $(A_1 \otimes B_1 \mid A_2 \otimes B_2) =
\frac{1}{2}\tau(A_1^* A_2) B_1^* B_2$. -/
noncomputable def depModInner (x y : DepolarizingTensor ι) : Matrix ι ι ℂ :=
  (1 / 2 : ℂ) • (((Fintype.card ι : ℝ) : ℂ)⁻¹ •
    ∑ i : ι, ∑ j : ι, (tensorToFun x.val i j)ᴴ * tensorToFun y.val i j)

@[simp] lemma depModInner_tmul (A₁ B₁ A₂ B₂ : Matrix ι ι ℂ) :
    depModInner ⟨A₁ ⊗ₜ[ℂ] B₁⟩ ⟨A₂ ⊗ₜ[ℂ] B₂⟩ =
      (1 / 2 : ℂ) • (normTrace (A₁ᴴ * A₂) • (B₁ᴴ * B₂)) := by
  simp only [depModInner, tensorToFun_tmul, Matrix.conjTranspose_smul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, ← Finset.sum_smul, normTrace_def, Matrix.trace, Matrix.diag,
    Matrix.mul_apply, Matrix.conjTranspose_apply]
  congr 1; rw [Finset.sum_comm]; congr 1; simp only [Finset.mul_sum, RCLike.star_def]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

lemma depModInner_conjTranspose (x y : DepolarizingTensor ι) :
    (depModInner x y)ᴴ = depModInner y x := by
  simp [depModInner, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum, Matrix.conjTranspose_mul]
lemma depModInner_add_left (x₁ x₂ y : DepolarizingTensor ι) :
    depModInner (x₁ + x₂) y = depModInner x₁ y + depModInner x₂ y := by
  change depModInner ⟨x₁.val + x₂.val⟩ y = _
  simp [depModInner, Matrix.conjTranspose_add, add_mul, Finset.sum_add_distrib, smul_add]
lemma depModInner_add_right (x y₁ y₂ : DepolarizingTensor ι) :
    depModInner x (y₁ + y₂) = depModInner x y₁ + depModInner x y₂ := by
  change depModInner x ⟨y₁.val + y₂.val⟩ = _
  simp [depModInner, mul_add, Finset.sum_add_distrib, smul_add]
lemma depModInner_smul_left (c : ℂ) (x y : DepolarizingTensor ι) :
    depModInner (c • x) y = star c • depModInner x y := by
  change depModInner ⟨c • x.val⟩ y = _
  simp only [depModInner, map_smul, Pi.smul_apply, Matrix.conjTranspose_smul, Matrix.smul_mul,
    ← Finset.smul_sum, smul_smul]; congr 1; ring
lemma depModInner_smul_right (c : ℂ) (x y : DepolarizingTensor ι) :
    depModInner x (c • y) = c • depModInner x y := by
  change depModInner x ⟨c • y.val⟩ = _
  simp only [depModInner, map_smul, Pi.smul_apply, Matrix.mul_smul, ← Finset.smul_sum, smul_smul]
  congr 1; ring

lemma depModInner_bimod (x : DepolarizingTensor ι) (A : Matrix ι ι ℂ)
    (y : DepolarizingTensor ι) (B : Matrix ι ι ℂ) :
    depModInner x (depRightMulOp B (depLeftMulOp A y)) = depModInner (depLeftMulOp Aᴴ x) y * B := by
  cases x with | mk xv => cases y with | mk yv =>
  induction xv using TensorProduct.inductionOn with
  | tmul _ _ =>
    induction yv using TensorProduct.inductionOn with
    | tmul _ _ => simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    | add u v hu hv =>
      have h : (⟨u + v⟩ : DepolarizingTensor ι) = ⟨u⟩ + ⟨v⟩ := rfl
      rw [h, map_add, map_add, depModInner_add_right, depModInner_add_right, add_mul, hu, hv]
  | add u v hu hv =>
    have h : (⟨u + v⟩ : DepolarizingTensor ι) = ⟨u⟩ + ⟨v⟩ := rfl
    rw [h, map_add, depModInner_add_left, depModInner_add_left, add_mul, hu, hv]

lemma depModInner_self_posSemidef (x : DepolarizingTensor ι) : (depModInner x x).PosSemidef := by
  rw [show depModInner x x = ((1 / 2 : ℝ) * (Fintype.card ι : ℝ)⁻¹) •
      ∑ i : ι, ∑ j : ι, (tensorToFun x.val i j)ᴴ * tensorToFun x.val i j by
    ext r s; simp [depModInner, Complex.real_smul]; ring]
  exact (Matrix.posSemidef_sum Finset.univ fun _ _ ↦ Matrix.posSemidef_sum Finset.univ fun _ _ ↦
    Matrix.posSemidef_conjTranspose_mul_self _).smul (by positivity)

lemma depModInner_normTrace_self_eq_zero_iff [Nonempty ι] (x : DepolarizingTensor ι) :
    normTrace (depModInner x x) = 0 ↔ x = 0 := by
  refine ⟨fun htr ↦ ?_, fun h ↦ by
    subst h; simp [depModInner, show (0 : DepolarizingTensor ι).val = 0 from rfl]⟩
  simp only [depModInner, normTrace_smul, normTrace_sum] at htr
  have hre : ∑ i : ι, ∑ j : ι,
      (normTrace ((tensorToFun x.val i j)ᴴ * tensorToFun x.val i j)).re = 0 := by
    have h0 := (mul_eq_zero.mp ((mul_eq_zero.mp htr).resolve_left (by norm_num))).resolve_left
      (inv_ne_zero (by exact_mod_cast Fintype.card_ne_zero))
    simpa [Complex.re_sum] using congrArg Complex.re h0
  have hnn : ∀ i j, 0 ≤ (normTrace ((tensorToFun x.val i j)ᴴ * tensorToFun x.val i j)).re :=
    fun _ _ ↦ normTrace_posSemidef_re_nonneg (Matrix.posSemidef_conjTranspose_mul_self _)
  apply DepolarizingTensor.ext; apply tensorToFun.injective; ext i j r s
  have hij := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ hnn i b).mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
      Finset.sum_nonneg fun b _ ↦ hnn a b).mp hre i (Finset.mem_univ i)) j (Finset.mem_univ j)
  have h0ij : tensorToFun x.val i j = 0 := normTrace_conjTranspose_mul_self_eq_zero_iff.mp
    (Complex.ext hij (normTrace_hermitian_im_eq_zero
      (Matrix.posSemidef_conjTranspose_mul_self _).isHermitian))
  simp [h0ij, show (0 : DepolarizingTensor ι).val = 0 from rfl]

/-- Inner product core $\langle \cdot, \cdot \rangle_{\tau \otimes \tau}$ on
`DepolarizingTensor ι`. -/
@[instance_reducible]
noncomputable def depTensorCore [Nonempty ι] :
    InnerProductSpace.Core ℂ (DepolarizingTensor ι) where
  inner x y := (2 : ℂ) * normTrace (depModInner x y)
  conj_inner_symm _ _ := by
    simp only [map_mul, map_ofNat, ← RCLike.star_def, ← normTrace_conjTranspose,
      depModInner_conjTranspose]
  re_inner_nonneg x := by
    change 0 ≤ ((2 : ℂ) * normTrace (depModInner x x)).re
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
    exact mul_nonneg zero_le_two (normTrace_posSemidef_re_nonneg (depModInner_self_posSemidef x))
  definite x h := (depModInner_normTrace_self_eq_zero_iff x).mp
    ((mul_eq_zero.mp h).resolve_left (by norm_num))
  add_left _ _ _ := by simp [depModInner_add_left, mul_add]
  smul_left _ _ _ := by simp [depModInner_smul_left]; ring

noncomputable instance instNormedAddCommGroupDepolarizingTensor [Nonempty ι] :
    NormedAddCommGroup (DepolarizingTensor ι) := (depTensorCore (ι := ι)).toNormedAddCommGroup
noncomputable instance instInnerProductSpaceDepolarizingTensor [Nonempty ι] :
    InnerProductSpace ℂ (DepolarizingTensor ι) :=
  InnerProductSpace.ofCore (depTensorCore (ι := ι)).toCore

@[simp] lemma depTensor_inner_tmul [Nonempty ι] (A₁ B₁ A₂ B₂ : Matrix ι ι ℂ) :
    ⟪(⟨A₁ ⊗ₜ[ℂ] B₁⟩ : DepolarizingTensor ι), ⟨A₂ ⊗ₜ[ℂ] B₂⟩⟫_ℂ =
      normTrace (A₁ᴴ * A₂) * normTrace (B₁ᴴ * B₂) := by
  change (2 : ℂ) * normTrace (depModInner ⟨A₁ ⊗ₜ[ℂ] B₁⟩ ⟨A₂ ⊗ₜ[ℂ] B₂⟩) = _
  rw [depModInner_tmul, normTrace_smul, normTrace_smul]; ring

/-- Kernel submodule $F = \ker(m : M_n(\mathbb{C}) \otimes M_n(\mathbb{C}) \to M_n(\mathbb{C}))$. -/
noncomputable def depolarizingSubmodule : Submodule ℂ (Matrix ι ι ℂ ⊗[ℂ] Matrix ι ι ℂ) :=
  LinearMap.ker (LinearMap.mul' ℂ (Matrix ι ι ℂ))
noncomputable instance instFiniteDimensionalDepolarizingSubmodule :
    FiniteDimensional ℂ (depolarizingSubmodule (ι := ι)) :=
  inferInstanceAs (FiniteDimensional ℂ (LinearMap.ker (LinearMap.mul' ℂ (Matrix ι ι ℂ))))
lemma depSub_ext {ξ η : depolarizingSubmodule (ι := ι)}
    (h : (⟨ξ.1⟩ : DepolarizingTensor ι) = ⟨η.1⟩) : ξ = η :=
  Subtype.ext (congrArg DepolarizingTensor.val h)
lemma mul'_depLeft (A : Matrix ι ι ℂ) (x : Matrix ι ι ℂ ⊗[ℂ] Matrix ι ι ℂ) :
    LinearMap.mul' ℂ (Matrix ι ι ℂ) (depLeftMulOp A ⟨x⟩).val =
      A * LinearMap.mul' ℂ (Matrix ι ι ℂ) x :=
  LinearMap.congr_fun (TensorProduct.ext' (M := Matrix ι ι ℂ) (N := Matrix ι ι ℂ)
    (P₂ := Matrix ι ι ℂ) (g := (LinearMap.mul' ℂ (Matrix ι ι ℂ)).comp
      (TensorProduct.map (LinearMap.mulLeft ℂ A) LinearMap.id))
    (h := (LinearMap.mulLeft ℂ A).comp (LinearMap.mul' ℂ (Matrix ι ι ℂ)))
    fun _ _ ↦ by simp [Matrix.mul_assoc]) x
lemma mul'_depRight (B : Matrix ι ι ℂ) (x : Matrix ι ι ℂ ⊗[ℂ] Matrix ι ι ℂ) :
    LinearMap.mul' ℂ (Matrix ι ι ℂ) (depRightMulOp B ⟨x⟩).val =
      LinearMap.mul' ℂ (Matrix ι ι ℂ) x * B :=
  LinearMap.congr_fun (TensorProduct.ext' (M := Matrix ι ι ℂ) (N := Matrix ι ι ℂ)
    (P₂ := Matrix ι ι ℂ) (g := (LinearMap.mul' ℂ (Matrix ι ι ℂ)).comp
      (TensorProduct.map LinearMap.id (LinearMap.mulRight ℂ B)))
    (h := (LinearMap.mulRight ℂ B).comp (LinearMap.mul' ℂ (Matrix ι ι ℂ)))
    fun _ _ ↦ by simp [Matrix.mul_assoc]) x
/-- Hilbert $C^*$-bimodule structure on `depolarizingSubmodule` (used locally in
`depolarizingFODC`, avoiding an orphan global instance on `Submodule`). -/
@[instance_reducible]
noncomputable def depolarizingHilbertCStarBimodule [Nonempty ι] :
    HilbertCStarBimodule ι (depolarizingSubmodule (ι := ι)) where
  leftAct A ξ := ⟨(depLeftMulOp A ⟨ξ.1⟩).val, by
    change LinearMap.mul' ℂ (Matrix ι ι ℂ) (depLeftMulOp A ⟨ξ.1⟩).val = 0
    rw [mul'_depLeft, LinearMap.mem_ker.mp ξ.2, Matrix.mul_zero]⟩
  rightAct ξ B := ⟨(depRightMulOp B ⟨ξ.1⟩).val, by
    change LinearMap.mul' ℂ (Matrix ι ι ℂ) (depRightMulOp B ⟨ξ.1⟩).val = 0
    rw [mul'_depRight, LinearMap.mem_ker.mp ξ.2, Matrix.zero_mul]⟩
  leftAct_add_left A₁ A₂ ξ := depSub_ext (LinearMap.congr_fun (map_add depLeftMulOp A₁ A₂) ⟨ξ.1⟩)
  leftAct_add_right A ξ η := depSub_ext (map_add (depLeftMulOp A) ⟨ξ.1⟩ ⟨η.1⟩)
  leftAct_one ξ := depSub_ext (depLeftMulOp_one ⟨ξ.1⟩)
  leftAct_mul A₁ A₂ ξ := depSub_ext (depLeftMulOp_mul A₁ A₂ ⟨ξ.1⟩)
  leftAct_smul_left c A ξ := depSub_ext (LinearMap.congr_fun (map_smul depLeftMulOp c A) ⟨ξ.1⟩)
  leftAct_smul_right A c ξ := depSub_ext (map_smul (depLeftMulOp A) c ⟨ξ.1⟩)
  rightAct_add_left ξ η B := depSub_ext (map_add (depRightMulOp B) ⟨ξ.1⟩ ⟨η.1⟩)
  rightAct_add_right ξ B₁ B₂ := depSub_ext (LinearMap.congr_fun (map_add depRightMulOp B₁ B₂) ⟨ξ.1⟩)
  rightAct_one ξ := depSub_ext (depRightMulOp_one ⟨ξ.1⟩)
  rightAct_mul ξ B₁ B₂ := depSub_ext (depRightMulOp_mul B₁ B₂ ⟨ξ.1⟩)
  rightAct_smul_left c ξ B := depSub_ext (map_smul (depRightMulOp B) c ⟨ξ.1⟩)
  rightAct_smul_right ξ c B := depSub_ext (LinearMap.congr_fun (map_smul depRightMulOp c B) ⟨ξ.1⟩)
  bimod_assoc A ξ B := depSub_ext (depBimod_assoc A B ⟨ξ.1⟩)
  modInner ξ η := depModInner ⟨ξ.1⟩ ⟨η.1⟩
  modInner_add_left ξ₁ ξ₂ η := depModInner_add_left ⟨ξ₁.1⟩ ⟨ξ₂.1⟩ ⟨η.1⟩
  modInner_add_right ξ η₁ η₂ := depModInner_add_right ⟨ξ.1⟩ ⟨η₁.1⟩ ⟨η₂.1⟩
  modInner_smul_left c ξ η := depModInner_smul_left c ⟨ξ.1⟩ ⟨η.1⟩
  modInner_smul_right c ξ η := depModInner_smul_right c ⟨ξ.1⟩ ⟨η.1⟩
  modInner_bimod ξ A η B := depModInner_bimod ⟨ξ.1⟩ A ⟨η.1⟩ B
  modInner_self_posSemidef ξ := depModInner_self_posSemidef ⟨ξ.1⟩
  modInner_self_eq_zero_iff ξ :=
    ⟨fun h ↦ depSub_ext ((depModInner_normTrace_self_eq_zero_iff ⟨ξ.1⟩).mp
      (by rw [h, normTrace_zero])), fun h ↦ by subst h; simp [depModInner]⟩

/-- Anti-linear conjugation $\mathcal{J}(A \otimes B) = -B^* \otimes A^*$ on
`DepolarizingTensor ι`. -/
noncomputable def depJ : DepolarizingTensor ι →ₛₗ[starRingEnd ℂ] DepolarizingTensor ι where
  toFun x := ⟨-∑ i : ι, ∑ j : ι, (tensorToFun x.val i j)ᴴ ⊗ₜ[ℂ] Matrix.single j i (1 : ℂ)⟩
  map_add' x y := DepolarizingTensor.ext <| by
    change -∑ i, ∑ j, (tensorToFun (x.val + y.val) i j)ᴴ ⊗ₜ _ =
      (-∑ i, ∑ j, (tensorToFun x.val i j)ᴴ ⊗ₜ _) + (-∑ i, ∑ j, (tensorToFun y.val i j)ᴴ ⊗ₜ _)
    simp only [map_add, Pi.add_apply, Matrix.conjTranspose_add, TensorProduct.add_tmul,
      Finset.sum_add_distrib, neg_add]
  map_smul' c x := DepolarizingTensor.ext <| by
    change -∑ i, ∑ j, (tensorToFun (c • x.val) i j)ᴴ ⊗ₜ _ =
      (starRingEnd ℂ c) • (-∑ i, ∑ j, (tensorToFun x.val i j)ᴴ ⊗ₜ _)
    simp only [map_smul, Pi.smul_apply, Matrix.conjTranspose_smul, TensorProduct.smul_tmul',
      Finset.smul_sum, smul_neg, RCLike.star_def]

@[simp] lemma depJ_tmul (A B : Matrix ι ι ℂ) : depJ ⟨A ⊗ₜ[ℂ] B⟩ = ⟨-(Bᴴ ⊗ₜ[ℂ] Aᴴ)⟩ := by
  apply DepolarizingTensor.ext
  change -∑ i : ι, ∑ j : ι, (tensorToFun (A ⊗ₜ[ℂ] B) i j)ᴴ ⊗ₜ[ℂ] Matrix.single j i (1 : ℂ) =
    -(Bᴴ ⊗ₜ[ℂ] Aᴴ)
  congr 1; simp only [tensorToFun_tmul, Matrix.conjTranspose_smul, TensorProduct.smul_tmul,
    ← TensorProduct.tmul_sum]
  congr 1; rw [Finset.sum_comm, matrix_eq_sum_single Aᴴ]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
    simp [Matrix.conjTranspose_apply]
lemma mul'_depJ (x : Matrix ι ι ℂ ⊗[ℂ] Matrix ι ι ℂ) :
    LinearMap.mul' ℂ (Matrix ι ι ℂ) (depJ ⟨x⟩).val = -(LinearMap.mul' ℂ (Matrix ι ι ℂ) x)ᴴ := by
  induction x using TensorProduct.inductionOn with
  | tmul _ _ => simp [Matrix.conjTranspose_mul]
  | add u v hu hv =>
    have h : (⟨u + v⟩ : DepolarizingTensor ι) = ⟨u⟩ + ⟨v⟩ := rfl
    rw [h, map_add, show (depJ ⟨u⟩ + depJ ⟨v⟩).val = (depJ ⟨u⟩).val + (depJ ⟨v⟩).val from rfl,
      map_add, map_add, Matrix.conjTranspose_add, neg_add, hu, hv]
lemma matrixCpow_one_base (z : ℂ) : matrixCpow (1 : Matrix ι ι ℂ) z = 1 := by
  have h1 : (1 : Matrix ι ι ℂ).PosDef := Matrix.PosDef.one
  have heig : ∀ i : ι, h1.isHermitian.eigenvalues i = 1 := fun i ↦ by
    have hdiag := congrArg
      (Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) (star h1.isHermitian.eigenvectorUnitary))
      h1.isHermitian.spectral_theorem
    rw [map_one, ← Unitary.conjStarAlgAut_mul_apply, Unitary.star_mul_self, map_one] at hdiag
    simpa [Matrix.diagonal_apply] using (congrFun (congrFun hdiag i) i).symm
  rw [matrixCpow_eq_of_posDef h1]; simp [heig]
lemma modularPower_one_sigma (z : ℂ) (A : Matrix ι ι ℂ) :
    modularPower (1 : Matrix ι ι ℂ) z A = A := by simp [modularPower_def, matrixCpow_one_base]
lemma depFODC_J_inner (xv yv : Matrix ι ι ℂ ⊗[ℂ] Matrix ι ι ℂ) :
    normTrace (depModInner (depJ ⟨xv⟩) (depJ ⟨yv⟩) * 1) =
      normTrace (depModInner ⟨yv⟩ ⟨xv⟩ * 1) := by
  induction xv using TensorProduct.inductionOn with
  | tmul A₁ B₁ =>
    induction yv using TensorProduct.inductionOn with
    | tmul A₂ B₂ =>
      have hneg : ∀ U V : Matrix ι ι ℂ, (⟨-(U ⊗ₜ[ℂ] V)⟩ : DepolarizingTensor ι) =
          (-1 : ℂ) • ⟨U ⊗ₜ[ℂ] V⟩ := fun _ _ ↦ DepolarizingTensor.ext (neg_one_smul ℂ _).symm
      simp only [depJ_tmul, hneg, depModInner_smul_left, depModInner_smul_right, star_neg, star_one,
        smul_smul, neg_mul, one_mul, neg_neg, Matrix.mul_one, depModInner_tmul,
        normTrace_smul, Matrix.conjTranspose_conjTranspose]
      rw [normTrace_mul_comm B₁ B₂ᴴ, normTrace_mul_comm A₁ A₂ᴴ]; ring
    | add u v hu hv =>
      rw [show (⟨u + v⟩ : DepolarizingTensor ι) = ⟨u⟩ + ⟨v⟩ from rfl, map_add,
        depModInner_add_right, depModInner_add_left, add_mul, add_mul, normTrace_add, normTrace_add,
        hu, hv]
  | add u v hu hv =>
    rw [show (⟨u + v⟩ : DepolarizingTensor ι) = ⟨u⟩ + ⟨v⟩ from rfl, map_add,
      depModInner_add_left, depModInner_add_right, add_mul, add_mul, normTrace_add, normTrace_add,
      hu, hv]
lemma depFODC_J_bimod (A B : Matrix ι ι ℂ) (xv : Matrix ι ι ℂ ⊗[ℂ] Matrix ι ι ℂ) :
    depJ (depRightMulOp B (depLeftMulOp A ⟨xv⟩)) =
      depRightMulOp Aᴴ (depLeftMulOp Bᴴ (depJ ⟨xv⟩)) := by
  induction xv using TensorProduct.inductionOn with
  | tmul _ _ =>
    simp only [depLeftMulOp_tmul, depRightMulOp_tmul, depJ_tmul, Matrix.conjTranspose_mul,
      show ∀ U V : Matrix ι ι ℂ, (⟨-(U ⊗ₜ[ℂ] V)⟩ : DepolarizingTensor ι) = -⟨U ⊗ₜ[ℂ] V⟩ from
        fun _ _ ↦ rfl, map_neg]
  | add u v hu hv =>
    rw [show (⟨u + v⟩ : DepolarizingTensor ι) = ⟨u⟩ + ⟨v⟩ from rfl, map_add, map_add, map_add,
      map_add, map_add, map_add, hu, hv]

/-- Matrix unit $u E_{pq} u^*$ conjugated by a unitary matrix $u$. -/
noncomputable def unitaryMatrixUnit (u : Matrix.unitaryGroup ι ℂ) (p q : ι) : Matrix ι ι ℂ :=
  Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) u (Matrix.single p q 1)
private lemma unitaryMatrixUnit_conjTranspose (u : Matrix.unitaryGroup ι ℂ) (p q : ι) :
    (unitaryMatrixUnit u p q)ᴴ = unitaryMatrixUnit u q p := by
  change star (Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) u (Matrix.single p q 1)) = _
  rw [← map_star, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_single, star_one]; rfl
private lemma unitaryMatrixUnit_mul (u : Matrix.unitaryGroup ι ℂ) (p q r s : ι) :
    unitaryMatrixUnit u p q * unitaryMatrixUnit u r s =
      if q = r then unitaryMatrixUnit u p s else 0 := by
  rw [unitaryMatrixUnit, unitaryMatrixUnit, ← map_mul]; split_ifs with hqr
  · subst hqr; simp [Matrix.single_mul_single_same, unitaryMatrixUnit]
  · rw [Matrix.single_mul_single_of_ne _ _ _ _ hqr, map_zero]
private lemma normTrace_unitaryMatrixUnit (u : Matrix.unitaryGroup ι ℂ) (p q : ι) :
    normTrace (unitaryMatrixUnit u p q) = if p = q then (Fintype.card ι : ℂ)⁻¹ else 0 := by
  rw [unitaryMatrixUnit, Unitary.conjStarAlgAut_apply, Matrix.mul_assoc,
    normTrace_mul_comm (u : Matrix ι ι ℂ) _, Matrix.mul_assoc, Unitary.coe_star_mul_self,
    Matrix.mul_one, normTrace_def, Matrix.trace]; by_cases hpq : p = q <;> simp [hpq]
private lemma unitary_diag_eq_sum (u : Matrix.unitaryGroup ι ℂ) (μ : ι → ℂ) :
    Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) u (Matrix.diagonal μ) =
      ∑ p : ι, μ p • unitaryMatrixUnit u p p := by
  have hdiag : Matrix.diagonal μ = ∑ p : ι, μ p • Matrix.single p p (1 : ℂ) := by
    ext r s; simp only [Matrix.diagonal_apply, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.single_apply, smul_eq_mul]
    by_cases hrs : r = s
    · subst hrs; rw [Finset.sum_eq_single r (fun _ _ hp ↦ by simp [hp]) (by simp)]; simp
    · simp only [hrs, ↓reduceIte]; symm
      exact Finset.sum_eq_zero fun p _ ↦ by by_cases h : p = r <;> simp_all
  rw [hdiag, map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ map_smul _ _ _
private lemma sum_unitaryMatrixUnit_diag (u : Matrix.unitaryGroup ι ℂ) :
    (∑ p : ι, unitaryMatrixUnit u p p) = 1 := by
  simpa [one_smul] using (unitary_diag_eq_sum u (fun _ ↦ 1)).symm.trans
    (by rw [Matrix.diagonal_one, map_one])
private lemma unitary_diag_mul_unitaryMatrixUnit (u : Matrix.unitaryGroup ι ℂ) (μ : ι → ℂ)
    (p q : ι) :
    Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) u (Matrix.diagonal μ) * unitaryMatrixUnit u p q =
      μ p • unitaryMatrixUnit u p q := by
  rw [unitaryMatrixUnit, ← map_mul, ← map_smul]; congr 1; ext r s
  by_cases h : p = r <;> simp [Matrix.diagonal_mul, Matrix.single_apply, h]
private lemma unitaryMatrixUnit_mul_unitary_diag (u : Matrix.unitaryGroup ι ℂ) (μ : ι → ℂ)
    (p q : ι) :
    unitaryMatrixUnit u p q * Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) u (Matrix.diagonal μ) =
      μ q • unitaryMatrixUnit u p q := by
  rw [unitaryMatrixUnit, ← map_mul, ← map_smul]; congr 1; ext r s
  by_cases h : q = s <;> simp [Matrix.mul_diagonal, Matrix.single_apply, h]

variable [Nonempty ι]

lemma depFODC_modInner_partialMap (A B : Matrix ι ι ℂ) :
    depModInner ((⟨A ⊗ₜ[ℂ] 1⟩ : DepolarizingTensor ι) - ⟨1 ⊗ₜ[ℂ] A⟩)
        ((⟨B ⊗ₜ[ℂ] 1⟩ : DepolarizingTensor ι) - ⟨1 ⊗ₜ[ℂ] B⟩) =
      carreDuChamp depolarizingGenerator A B := by
  have hsubL : ∀ x₁ x₂ y : DepolarizingTensor ι,
      depModInner (x₁ - x₂) y = depModInner x₁ y - depModInner x₂ y := fun _ x₂ _ ↦ by
    rw [sub_eq_add_neg, ← neg_one_smul ℂ x₂, depModInner_add_left, depModInner_smul_left,
      star_neg, star_one, neg_smul, one_smul, sub_eq_add_neg]
  have hsubR : ∀ x y₁ y₂ : DepolarizingTensor ι,
      depModInner x (y₁ - y₂) = depModInner x y₁ - depModInner x y₂ := fun _ _ y₂ ↦ by
    rw [sub_eq_add_neg, ← neg_one_smul ℂ y₂, depModInner_add_right, depModInner_smul_right,
      neg_smul, one_smul, sub_eq_add_neg]
  rw [hsubL, hsubR, hsubR]
  simp only [depModInner_tmul, carreDuChamp_def, depolarizingGenerator_apply,
    Matrix.conjTranspose_one, Matrix.mul_one, Matrix.one_mul, normTrace_one, one_smul,
    Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, sub_mul, mul_sub, Matrix.smul_mul,
    Matrix.mul_smul, normTrace_conjTranspose, ← smul_sub]; congr 1; abel

/-- Derivation $\partial(A) = A \otimes 1 - 1 \otimes A \in F$ for the depolarizing calculus. -/
noncomputable def depPartialMap : Matrix ι ι ℂ →ₗ[ℂ] depolarizingSubmodule (ι := ι) where
  toFun A := ⟨A ⊗ₜ[ℂ] (1 : Matrix ι ι ℂ) - (1 : Matrix ι ι ℂ) ⊗ₜ[ℂ] A, by
    simp [depolarizingSubmodule]⟩
  map_add' _ _ := Subtype.ext <| by
    simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, Submodule.coe_add]; abel
  map_smul' _ _ := Subtype.ext <| by
    simp only [TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_sub,
      Submodule.coe_smul_of_tower, RingHom.id_apply]

attribute [local instance] depolarizingHilbertCStarBimodule in
lemma depFODC_span_eq_top :
    Submodule.span ℂ {ξ : depolarizingSubmodule (ι := ι) |
      ∃ A B : Matrix ι ι ℂ, ξ = HilbertCStarBimodule.rightAct (depPartialMap A) B} = ⊤ := by
  rw [eq_top_iff]; intro ξ _; let f := tensorToFun ξ.1
  have hmul0 : ∑ i : ι, ∑ j : ι, Matrix.single i j (1 : ℂ) * f i j = 0 := by
    have h0 := LinearMap.mem_ker.mp ξ.2; rw [← tensorToFun.symm_apply_apply ξ.1] at h0
    change LinearMap.mul' ℂ (Matrix ι ι ℂ)
      (∑ i : ι, ∑ j : ι, Matrix.single i j (1 : ℂ) ⊗ₜ[ℂ] f i j) = 0 at h0
    simpa [map_sum] using h0
  have hξ_eq : ξ = ∑ i : ι, ∑ j : ι,
      HilbertCStarBimodule.rightAct (depPartialMap (Matrix.single i j (1 : ℂ))) (f i j) := by
    apply Subtype.ext; rw [← tensorToFun.symm_apply_apply ξ.1]
    change ∑ i : ι, ∑ j : ι, Matrix.single i j (1 : ℂ) ⊗ₜ[ℂ] f i j = _
    rw [show (∑ i : ι, ∑ j : ι, Matrix.single i j (1 : ℂ) ⊗ₜ[ℂ] f i j) =
        (∑ i : ι, ∑ j : ι, Matrix.single i j (1 : ℂ) ⊗ₜ[ℂ] f i j) -
          (1 : Matrix ι ι ℂ) ⊗ₜ[ℂ] (∑ i : ι, ∑ j : ι, Matrix.single i j (1 : ℂ) * f i j) by
      rw [hmul0, TensorProduct.tmul_zero, sub_zero], TensorProduct.tmul_sum]
    simp_rw [TensorProduct.tmul_sum, ← Finset.sum_sub_distrib, Submodule.coe_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hR : depRightMulOp (f i j) (⟨Matrix.single i j 1 ⊗ₜ[ℂ] 1⟩ -
        ⟨1 ⊗ₜ[ℂ] Matrix.single i j 1⟩) =
        ⟨Matrix.single i j 1 ⊗ₜ[ℂ] f i j - 1 ⊗ₜ[ℂ] (Matrix.single i j 1 * f i j)⟩ := by
      rw [map_sub, depRightMulOp_tmul, depRightMulOp_tmul]; simp; rfl
    exact (congrArg DepolarizingTensor.val hR).symm
  rw [hξ_eq]; exact Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦
    Submodule.subset_span ⟨Matrix.single i j 1, f i j, rfl⟩

attribute [local instance] depolarizingHilbertCStarBimodule in
/-- Explicit first-order differential calculus for the depolarizing semigroup
(`lem:diff_calc_depolarizing`). -/
noncomputable def depolarizingFODC :
    FirstOrderDiffCalc (Matrix.PosDef.one (n := ι) (R := ℂ)) depolarizingGenerator where
  F := depolarizingSubmodule (ι := ι); bimodule := depolarizingHilbertCStarBimodule
  V := fun _ ↦ LinearMap.id
  V_zero := rfl; V_add _ _ := rfl; V_continuous _ := continuous_const; V_isometry _ _ _ := rfl
  V_bimod _ _ _ _ := by simp [modularPower_one_sigma]
  J :=
    { toFun := fun ξ ↦ ⟨(depJ ⟨ξ.1⟩).val, by
        change LinearMap.mul' ℂ (Matrix ι ι ℂ) (depJ ⟨ξ.1⟩).val = 0
        rw [mul'_depJ, LinearMap.mem_ker.mp ξ.2, Matrix.conjTranspose_zero, neg_zero]⟩
      map_add' := fun ξ η ↦ depSub_ext (depJ.map_add ⟨ξ.1⟩ ⟨η.1⟩)
      map_smul' := fun c ξ ↦ depSub_ext (depJ.map_smulₛₗ c ⟨ξ.1⟩) }
  J_bimod A ξ B := depSub_ext <| by
    rw [modularPower_one_sigma, modularPower_one_sigma]; exact depFODC_J_bimod A B ξ.1
  J_inner ξ η := depFODC_J_inner ξ.1 η.1; J_comm_V _ _ := rfl; partialMap := depPartialMap
  partialMap_mul A B := Subtype.ext <| by
    have h : (⟨(A * B) ⊗ₜ[ℂ] (1 : Matrix ι ι ℂ) - (1 : Matrix ι ι ℂ) ⊗ₜ[ℂ] (A * B)⟩ :
        DepolarizingTensor ι) =
        depLeftMulOp A (⟨B ⊗ₜ[ℂ] 1⟩ - ⟨1 ⊗ₜ[ℂ] B⟩) +
          depRightMulOp B (⟨A ⊗ₜ[ℂ] 1⟩ - ⟨1 ⊗ₜ[ℂ] A⟩) := by
      rw [map_sub, map_sub, depLeftMulOp_tmul, depLeftMulOp_tmul, depRightMulOp_tmul,
        depRightMulOp_tmul]; apply DepolarizingTensor.ext
      change (A * B) ⊗ₜ[ℂ] 1 - 1 ⊗ₜ[ℂ] (A * B) =
        ((A * B) ⊗ₜ[ℂ] 1 - (A * 1) ⊗ₜ[ℂ] B) + (A ⊗ₜ[ℂ] (1 * B) - 1 ⊗ₜ[ℂ] (A * B))
      simp only [Matrix.mul_one, Matrix.one_mul]; abel
    exact congrArg DepolarizingTensor.val h
  partialMap_modular _ _ := by simp [modularPower_one_sigma]
  partialMap_J A := Subtype.ext <| by
    rw [modularPower_one_sigma]
    have h : (⟨Aᴴ ⊗ₜ[ℂ] (1 : Matrix ι ι ℂ) - (1 : Matrix ι ι ℂ) ⊗ₜ[ℂ] Aᴴ⟩ : DepolarizingTensor ι) =
        depJ (⟨A ⊗ₜ[ℂ] 1⟩ - ⟨1 ⊗ₜ[ℂ] A⟩) := by
      rw [map_sub, depJ_tmul, depJ_tmul]; apply DepolarizingTensor.ext
      change Aᴴ ⊗ₜ[ℂ] 1 - 1 ⊗ₜ[ℂ] Aᴴ = -(1ᴴ ⊗ₜ[ℂ] Aᴴ) - -(Aᴴ ⊗ₜ[ℂ] 1ᴴ); simp; abel
    exact congrArg DepolarizingTensor.val h
  span_eq_top := depFODC_span_eq_top; modInner_partialMap := depFODC_modInner_partialMap

/-- Canonical isometric inclusion `(depolarizingFODC (ι := ι)).F →ₗ[ℂ] DepolarizingTensor ι`. -/
noncomputable def toDepolarizingTensor :
    (depolarizingFODC (ι := ι)).F →ₗ[ℂ] DepolarizingTensor ι where
  toFun ξ := ⟨ξ.1⟩; map_add' _ _ := rfl; map_smul' _ _ := rfl

@[simp] lemma toDepolarizingTensor_partialMap (A : Matrix ι ι ℂ) :
    toDepolarizingTensor (depolarizingFODC.partialMap A) = ⟨A ⊗ₜ[ℂ] 1 - 1 ⊗ₜ[ℂ] A⟩ := rfl

/-! ### Weighted inner product remark (L1399–1404) and eigenbasis expansion -/

/-- Positivity of left multiplication $L(\rho)$ on `DepolarizingTensor ι` for $\rho > 0$. -/
lemma depLeftMulOp_isPositive {ρ : Matrix ι ι ℂ} (hρ : ρ.PosDef) : (depLeftMulOp ρ).IsPositive := by
  have hA : (matrixCpow ρ (1 / 2))ᴴ * matrixCpow ρ (1 / 2) = ρ := by
    rw [(matrixCpow_half_posDef hρ).isHermitian.eq]; exact matrixCpow_half_sq hρ
  have hL : ∀ (M : Matrix ι ι ℂ) (x y : DepolarizingTensor ι),
      depModInner x (depLeftMulOp M y) = depModInner (depLeftMulOp Mᴴ x) y := fun M x y ↦ by
    simpa [depRightMulOp_one] using depModInner_bimod x M y 1
  have hsym : (depLeftMulOp ρ).IsSymmetric := fun _ _ ↦ by
    change (2 : ℂ) * normTrace _ = (2 : ℂ) * normTrace _; rw [hL, hρ.isHermitian.eq]
  refine ⟨hsym, fun x ↦ ?_⟩
  rw [hsym x x]; change 0 ≤ RCLike.re ((2 : ℂ) * normTrace (depModInner x (depLeftMulOp ρ x)))
  rw [← hA, depLeftMulOp_mul, hL, Matrix.conjTranspose_conjTranspose]
  exact inner_self_nonneg (𝕜 := ℂ) (x := depLeftMulOp (matrixCpow ρ (1 / 2)) x)
/-- Positivity of right multiplication $R(\rho)$ on `DepolarizingTensor ι` for $\rho > 0$. -/
lemma depRightMulOp_isPositive {ρ : Matrix ι ι ℂ} (hρ : ρ.PosDef) :
    (depRightMulOp ρ).IsPositive := by
  have hA : matrixCpow ρ (1 / 2) * (matrixCpow ρ (1 / 2))ᴴ = ρ := by
    rw [(matrixCpow_half_posDef hρ).isHermitian.eq]; exact matrixCpow_half_sq hρ
  have hR : ∀ (M : Matrix ι ι ℂ) (x y : DepolarizingTensor ι),
      depModInner x (depRightMulOp M y) = depModInner x y * M := fun M x y ↦ by
    simpa [depLeftMulOp_one] using depModInner_bimod x 1 y M
  have hRL : ∀ (M : Matrix ι ι ℂ) (x y : DepolarizingTensor ι),
      depModInner (depRightMulOp M x) y = Mᴴ * depModInner x y := fun M x y ↦ by
    rw [← depModInner_conjTranspose y, hR, Matrix.conjTranspose_mul, depModInner_conjTranspose]
  have hsym : (depRightMulOp ρ).IsSymmetric := fun _ _ ↦ by
    change (2 : ℂ) * normTrace _ = (2 : ℂ) * normTrace _
    rw [hRL, hR, hρ.isHermitian.eq, normTrace_mul_comm]
  refine ⟨hsym, fun x ↦ ?_⟩
  rw [hsym x x]; change 0 ≤ RCLike.re ((2 : ℂ) * normTrace (depModInner x (depRightMulOp ρ x)))
  rw [hR, ← hA, ← Matrix.mul_assoc, normTrace_mul_comm _ (matrixCpow ρ (1 / 2))ᴴ,
    ← hR (matrixCpow ρ (1 / 2)) x x, ← hRL (matrixCpow ρ (1 / 2)) x (depRightMulOp _ x)]
  exact inner_self_nonneg (𝕜 := ℂ) (x := depRightMulOp (matrixCpow ρ (1 / 2)) x)

private lemma operatorMean_depMul_of_unitary_diag (u : Matrix.unitaryGroup ι ℂ) {μ : ι → ℝ}
    (hμ : ∀ p, 0 < μ p) {ρ : Matrix ι ι ℂ} (hρ : ρ.PosDef)
    (hρ_eq : ρ = Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) u (Matrix.diagonal fun p ↦ (μ p : ℂ)))
    {Λ : ℝ → ℝ → ℝ} (hΛ : Matrix.IsOperatorMean Λ) (x : DepolarizingTensor ι) :
    LinearMap.operatorMean Λ (depRightMulOp ρ) (depLeftMulOp ρ) x =
      ∑ p : ι, ∑ q : ι, (Λ (μ q) (μ p) : ℂ) • depLeftMulOp (unitaryMatrixUnit u p p)
        (depRightMulOp (unitaryMatrixUnit u q q) x) ∧
    LinearMap.operatorMean Λ (depLeftMulOp ρ) (depRightMulOp ρ) x =
      ∑ p : ι, ∑ q : ι, (Λ (μ p) (μ q) : ℂ) • depLeftMulOp (unitaryMatrixUnit u p p)
        (depRightMulOp (unitaryMatrixUnit u q q) x) := by
  let E := fun p q ↦
    depLeftMulOp (unitaryMatrixUnit u p p) (depRightMulOp (unitaryMatrixUnit u q q) x)
  have hsum : ∑ p : ι, ∑ q : ι, E p q = x := by
    simp only [E, ← map_sum, ← LinearMap.sum_apply, sum_unitaryMatrixUnit_diag,
      depLeftMulOp_one, depRightMulOp_one]
  have hLeig : ∀ p q, depLeftMulOp ρ (E p q) = (μ p : ℂ) • E p q := fun p q ↦ by
    rw [← depLeftMulOp_mul, hρ_eq, unitary_diag_mul_unitaryMatrixUnit, map_smul,
      LinearMap.smul_apply]
  have hReig : ∀ p q, depRightMulOp ρ (E p q) = (μ q : ℂ) • E p q := fun p q ↦ by
    rw [depBimod_assoc, ← depRightMulOp_mul, hρ_eq, unitaryMatrixUnit_mul_unitary_diag, map_smul,
      LinearMap.smul_apply, map_smul]
  have hpair : ∀ {A B : DepolarizingTensor ι →ₗ[ℂ] DepolarizingTensor ι}
      (hA : A.IsPositive) (hB : B.IsPositive) (a b : ι → ι → ℝ),
      (∀ p q, 0 < a p q) → (∀ p q, 0 < b p q) → (∀ p q, A (E p q) = (a p q : ℂ) • E p q) →
      (∀ p q, B (E p q) = (b p q : ℂ) • E p q) →
      LinearMap.operatorMean Λ A B x = ∑ p : ι, ∑ q : ι, (Λ (a p q) (b p q) : ℂ) • E p q := by
    intro A B hA hB a b ha hb hxA hxB; conv_lhs => rw [← hsum]
    simp only [map_sum]; refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    rw [LinearMap.operatorMean_def Λ hA hB]
    have hsq := hA.isSymmetric.cfc_apply_of_apply_eq_smul Real.sqrt (hxA p q)
    have hinv := hA.isSymmetric.cfc_apply_of_apply_eq_smul (fun t ↦ (Real.sqrt t)⁻¹) (hxA p q)
    have hX : ((hA.isSymmetric.cfc (fun t ↦ (Real.sqrt t)⁻¹)) ∘ₗ B ∘ₗ
        (hA.isSymmetric.cfc (fun t ↦ (Real.sqrt t)⁻¹))) (E p q) =
        ((b p q / a p q : ℝ) : ℂ) • E p q := by
      simp only [LinearMap.comp_apply, hinv, map_smul, hxB p q, smul_smul]; congr 1
      change (((Real.sqrt (a p q))⁻¹ : ℝ) : ℂ) * (b p q : ℂ) *
        (((Real.sqrt (a p q))⁻¹ : ℝ) : ℂ) = ((b p q / a p q : ℝ) : ℂ)
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]; exact congrArg Complex.ofReal (by
        rw [mul_comm _ (b p q), mul_assoc, ← mul_inv, Real.mul_self_sqrt (ha p q).le,
          div_eq_mul_inv])
    simp only [LinearMap.comp_apply, hsq, map_smul,
      (LinearMap.isPositive_cfc_conj hA hB _).isSymmetric.cfc_apply_of_apply_eq_smul _ hX,
      smul_smul]; congr 1; rw [hΛ.mul_representingFun (ha p q) (hb p q).le]
    change ((Real.sqrt (a p q) : ℝ) : ℂ) * ((Λ 1 (b p q / a p q) : ℝ) : ℂ) *
      ((Real.sqrt (a p q) : ℝ) : ℂ) = ((a p q * Λ 1 (b p q / a p q) : ℝ) : ℂ)
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]; exact congrArg Complex.ofReal (by
      rw [mul_comm (Real.sqrt (a p q)), mul_assoc, Real.mul_self_sqrt (ha p q).le, mul_comm])
  exact ⟨hpair (depRightMulOp_isPositive hρ) (depLeftMulOp_isPositive hρ)
      (fun _ q ↦ μ q) (fun p _ ↦ μ p) (fun _ q ↦ hμ q) (fun p _ ↦ hμ p) hReig hLeig,
    hpair (depLeftMulOp_isPositive hρ) (depRightMulOp_isPositive hρ)
      (fun p _ ↦ μ p) (fun _ q ↦ μ q) (fun p _ ↦ hμ p) (fun _ q ↦ hμ q) hLeig hReig⟩

/-- Eigenbasis expansion of `weightedInner` on `depolarizingFODC` for
$\rho = u \mathrm{diag}(\mu) u^*$. -/
theorem weightedInner_depolarizingFODC_of_unitary_diag (u : Matrix.unitaryGroup ι ℂ) {μ : ι → ℝ}
    (hμ : ∀ p, 0 < μ p) {ρ : Matrix ι ι ℂ} (hρ : ρ.PosDef)
    (hρ_eq : ρ = Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) u (Matrix.diagonal fun p ↦ (μ p : ℂ)))
    {Λ : ℝ → ℝ → ℝ} (hΛ : Matrix.IsOperatorMean Λ) (ξ η : (depolarizingFODC (ι := ι)).F) :
    weightedInner depolarizingFODC Λ hρ ξ η =
      (1 / 2 : ℂ) * ∑ p : ι, ∑ q : ι, (Λ (μ q) (μ p) : ℂ) *
        ⟪toDepolarizingTensor ξ,
          depLeftMulOp (unitaryMatrixUnit u p p)
            (depRightMulOp (unitaryMatrixUnit u q q) (toDepolarizingTensor η))⟫_ℂ := by
  have hAE : ∀ (z : ℂ) (ζ : (depolarizingFODC (ι := ι)).F),
      analyticExtension depolarizingFODC z ζ = ζ := fun z ζ ↦
    Submodule.span_induction (p := fun w _ ↦ analyticExtension depolarizingFODC z w = w)
      (s := {ξ : (depolarizingFODC (ι := ι)).F |
        ∃ A B : Matrix ι ι ℂ, ξ = HilbertCStarBimodule.rightAct (depolarizingFODC.partialMap A) B})
      (fun _ ⟨A, B, hw⟩ ↦ by
        subst hw; simpa [HilbertCStarBimodule.leftAct_one, modularPower_one_sigma,
          ← analyticExtension_partialMap depolarizingFODC z A] using
          analyticExtension_bimod depolarizingFODC z 1 (depolarizingFODC.partialMap A) B)
      (map_zero _) (fun _ _ _ _ ha hb ↦ by rw [map_add, ha, hb])
      (fun c _ _ ha ↦ by rw [map_smul, ha])
      ((depolarizingFODC (ι := ι)).span_eq_top ▸ Submodule.mem_top)
  let P : ι → ι → (depolarizingFODC (ι := ι)).F := fun p q ↦
    HilbertCStarBimodule.leftAct (unitaryMatrixUnit u p p)
      (HilbertCStarBimodule.rightAct η (unitaryMatrixUnit u q q))
  have hη_sum : toGNSBimodule _ hρ η = ∑ p : ι, ∑ q : ι, toGNSBimodule _ hρ (P p q) := by
    simp only [← map_sum, P, ← leftAct_sum_right, ← rightAct_sum_right, ← leftAct_sum_left,
      sum_unitaryMatrixUnit_diag, HilbertCStarBimodule.leftAct_one,
      HilbertCStarBimodule.rightAct_one]
  have hρ_inv : ρ⁻¹ = Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) u
      (Matrix.diagonal fun p ↦ ((μ p)⁻¹ : ℂ)) := by
    apply Matrix.inv_eq_right_inv; rw [hρ_eq, ← map_mul, Matrix.diagonal_mul_diagonal]
    convert map_one (Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) u); ext i j
    by_cases h : i = j
    · subst h; simp [mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (hμ i).ne')]
    · simp [h]
  have heig : ∀ p q : ι, twistedVNegI depolarizingFODC hρ (toGNSBimodule _ hρ (P p q)) =
      ((μ p / μ q : ℝ) : ℂ) • toGNSBimodule _ hρ (P p q) := fun p q ↦ by
    apply GNSBimodule.ext
    change twistedV depolarizingFODC ρ (-Complex.I) (P p q) = ((μ p / μ q : ℝ) : ℂ) • P p q
    simp only [twistedV_def, show Complex.I * (-Complex.I) = 1 by simp,
      show -Complex.I * (-Complex.I) = -1 by simp, hAE, matrixCpow_one_base,
      matrixCpow_one hρ, matrixCpow_neg_one hρ, Matrix.mul_one, Matrix.one_mul, P]
    rw [← HilbertCStarBimodule.leftAct_mul, HilbertCStarBimodule.bimod_assoc,
      ← HilbertCStarBimodule.rightAct_mul, hρ_inv, unitaryMatrixUnit_mul_unitary_diag,
      hρ_eq, unitary_diag_mul_unitaryMatrixUnit, HilbertCStarBimodule.leftAct_smul_left,
      HilbertCStarBimodule.rightAct_smul_right, HilbertCStarBimodule.leftAct_smul_right, smul_smul]
    congr 1; simp [div_eq_mul_inv]
  rw [weightedInner_def, hη_sum, map_sum, inner_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [map_sum, inner_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [(twistedVNegI_isPositive depolarizingFODC hρ).isSymmetric.cfc_apply_of_apply_eq_smul
      (fun t ↦ Λ 1 t) (heig p q), inner_smul_right, gnsBimodule_inner_eq]
  have hgns : gnsBimoduleInner ρ ξ (P p q) =
      (1 / 2 : ℂ) * ((μ q : ℂ) * ⟪toDepolarizingTensor ξ, toDepolarizingTensor (P p q)⟫_ℂ) := by
    have hReig : depRightMulOp ρ (toDepolarizingTensor (P p q)) =
        (μ q : ℂ) • toDepolarizingTensor (P p q) := by
      change toDepolarizingTensor (HilbertCStarBimodule.rightAct (P p q) ρ) = _
      dsimp only [P]
      rw [HilbertCStarBimodule.bimod_assoc, ← HilbertCStarBimodule.rightAct_mul, hρ_eq,
        unitaryMatrixUnit_mul_unitary_diag, HilbertCStarBimodule.rightAct_smul_right,
        HilbertCStarBimodule.leftAct_smul_right, map_smul]
    rw [← inner_smul_right, ← hReig]
    change normTrace (depModInner ⟨ξ.1⟩ ⟨(P p q).1⟩ * ρ) =
      (1 / 2 : ℂ) * ((2 : ℂ) * normTrace (depModInner ⟨ξ.1⟩ (depRightMulOp ρ ⟨(P p q).1⟩)))
    have h := depModInner_bimod (⟨ξ.1⟩ : DepolarizingTensor ι) 1 ⟨(P p q).1⟩ ρ
    rw [depLeftMulOp_one, Matrix.conjTranspose_one, depLeftMulOp_one] at h; rw [h]; ring
  rw [hgns]
  have hsc : (Λ 1 (μ p / μ q) : ℂ) * (μ q : ℂ) = (Λ (μ q) (μ p) : ℂ) := by
    rw [← Complex.ofReal_mul, mul_comm, ← hΛ.mul_representingFun (hμ q) (hμ p).le]
  calc (Λ 1 (μ p / μ q) : ℂ) * ((1 / 2 : ℂ) * ((μ q : ℂ) *
          ⟪toDepolarizingTensor ξ, toDepolarizingTensor (P p q)⟫_ℂ))
      = (1 / 2 : ℂ) * (((Λ 1 (μ p / μ q) : ℂ) * (μ q : ℂ)) *
          ⟪toDepolarizingTensor ξ, toDepolarizingTensor (P p q)⟫_ℂ) := by ring
    _ = _ := by rw [hsc]; rfl

/-- Exact operator-mean representation of the weighted inner product (Remark L1399–1404):
$\langle \xi, \eta \rangle_{\Lambda, \rho} = \frac{1}{2}
\langle \xi, \Lambda(R(\rho), L(\rho)) \eta \rangle_{\tau \otimes \tau}$. -/
theorem weightedInner_depolarizingFODC_eq_operatorMean_symm {Λ : ℝ → ℝ → ℝ}
    (hΛ : Matrix.IsOperatorMean Λ) {ρ : Matrix ι ι ℂ} (hρ : ρ.PosDef)
    (ξ η : (depolarizingFODC (ι := ι)).F) :
    weightedInner depolarizingFODC Λ hρ ξ η =
      (1 / 2 : ℂ) * ⟪toDepolarizingTensor ξ,
        LinearMap.operatorMean Λ (depRightMulOp ρ) (depLeftMulOp ρ)
          (toDepolarizingTensor η)⟫_ℂ := by
  rw [weightedInner_depolarizingFODC_of_unitary_diag hρ.isHermitian.eigenvectorUnitary
      hρ.eigenvalues_pos hρ hρ.isHermitian.spectral_theorem hΛ,
    (operatorMean_depMul_of_unitary_diag hρ.isHermitian.eigenvectorUnitary hρ.eigenvalues_pos hρ
      hρ.isHermitian.spectral_theorem hΛ _).1, inner_sum]
  congr 1; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [inner_sum]; exact Finset.sum_congr rfl fun _ _ ↦ (inner_smul_right _ _ _).symm
/-- Remark (L1399–1404) with $\Lambda(L(\rho), R(\rho))$ when $\Lambda$ is symmetric. -/
theorem weightedInner_depolarizingFODC_eq_operatorMean {Λ : ℝ → ℝ → ℝ}
    (hΛ : Matrix.IsOperatorMean Λ) (hsymm : ∀ s t : ℝ, Λ s t = Λ t s)
    {ρ : Matrix ι ι ℂ} (hρ : ρ.PosDef) (ξ η : (depolarizingFODC (ι := ι)).F) :
    weightedInner depolarizingFODC Λ hρ ξ η =
      (1 / 2 : ℂ) * ⟪toDepolarizingTensor ξ,
        LinearMap.operatorMean Λ (depLeftMulOp ρ) (depRightMulOp ρ)
          (toDepolarizingTensor η)⟫_ℂ := by
  have h := operatorMean_depMul_of_unitary_diag hρ.isHermitian.eigenvectorUnitary
    hρ.eigenvalues_pos hρ hρ.isHermitian.spectral_theorem hΛ (toDepolarizingTensor η)
  rw [weightedInner_depolarizingFODC_eq_operatorMean_symm hΛ hρ ξ η, h.1, h.2]; simp_rw [hsymm]
private lemma inner_depPartial_leftRight_eq (A B P Q : Matrix ι ι ℂ) :
    ⟪toDepolarizingTensor (depolarizingFODC.partialMap A),
      depLeftMulOp P (depRightMulOp Q (toDepolarizingTensor (depolarizingFODC.partialMap B)))⟫_ℂ =
      normTrace (Aᴴ * P * B) * normTrace Q - normTrace (Aᴴ * P) * normTrace (B * Q) -
        normTrace (P * B) * normTrace (Aᴴ * Q) + normTrace P * normTrace (Aᴴ * B * Q) := by
  have hA : toDepolarizingTensor (depolarizingFODC.partialMap A) = ⟨A ⊗ₜ[ℂ] 1⟩ - ⟨1 ⊗ₜ[ℂ] A⟩ := rfl
  have hB : toDepolarizingTensor (depolarizingFODC.partialMap B) = ⟨B ⊗ₜ[ℂ] 1⟩ - ⟨1 ⊗ₜ[ℂ] B⟩ := rfl
  rw [hA, hB, map_sub, map_sub, depRightMulOp_tmul, depRightMulOp_tmul, depLeftMulOp_tmul,
    depLeftMulOp_tmul, inner_sub_left, inner_sub_right, inner_sub_right]
  simp only [depTensor_inner_tmul, Matrix.mul_one, Matrix.one_mul, Matrix.conjTranspose_one,
    Matrix.mul_assoc]; ring
/-- For Hermitian $A$, $\Lambda(L(\rho), R(\rho))$ and $\Lambda(R(\rho), L(\rho))$ yield the same
quadratic form on $\partial A$ (Remark L1399–1404). -/
theorem weightedInner_depolarizingFODC_partialMap_eq_operatorMean {Λ : ℝ → ℝ → ℝ}
    (hΛ : Matrix.IsOperatorMean Λ) {ρ : Matrix ι ι ℂ} (hρ : ρ.PosDef) {A : Matrix ι ι ℂ}
    (hA : A.IsHermitian) :
    weightedInner depolarizingFODC Λ hρ (depolarizingFODC.partialMap A)
        (depolarizingFODC.partialMap A) =
      (1 / 2 : ℂ) * ⟪toDepolarizingTensor (depolarizingFODC.partialMap A),
        LinearMap.operatorMean Λ (depLeftMulOp ρ) (depRightMulOp ρ)
          (toDepolarizingTensor (depolarizingFODC.partialMap A))⟫_ℂ := by
  let u := hρ.isHermitian.eigenvectorUnitary
  have hsymm : ∀ P Q : Matrix ι ι ℂ,
      ⟪toDepolarizingTensor (depolarizingFODC.partialMap A),
        depLeftMulOp Q (depRightMulOp P
          (toDepolarizingTensor (depolarizingFODC.partialMap A)))⟫_ℂ =
      ⟪toDepolarizingTensor (depolarizingFODC.partialMap A),
        depLeftMulOp P (depRightMulOp Q
          (toDepolarizingTensor (depolarizingFODC.partialMap A)))⟫_ℂ := fun P Q ↦ by
    have htr : ∀ X : Matrix ι ι ℂ, normTrace (A * X * A) = normTrace (A * A * X) := fun X ↦ by
      rw [normTrace_mul_comm (A * X) A, ← Matrix.mul_assoc]
    rw [inner_depPartial_leftRight_eq, inner_depPartial_leftRight_eq, hA.eq,
      htr Q, htr P, normTrace_mul_comm Q A, normTrace_mul_comm P A]; ring
  rw [weightedInner_depolarizingFODC_of_unitary_diag u hρ.eigenvalues_pos hρ
      hρ.isHermitian.spectral_theorem hΛ,
    (operatorMean_depMul_of_unitary_diag u hρ.eigenvalues_pos hρ
      hρ.isHermitian.spectral_theorem hΛ _).2, inner_sum]
  congr 1; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [inner_sum]; refine Finset.sum_congr rfl fun q _ ↦ ?_; rw [inner_smul_right, hsymm]
/-! ### Orthogonality in an eigenbasis of $\rho$ (`lem:orthogonality_depolarizing`) -/
/-- Rank-one matrix unit $E_{ij} = \langle e_j, \cdot \rangle e_i$ in an orthonormal basis `b`. -/
noncomputable def basisMatrixUnit (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) (i j : ι) :
    Matrix ι ι ℂ := Matrix.of fun r s ↦ (b i).ofLp r * star ((b j).ofLp s)
/-- Unitary matrix whose columns are the vectors of an orthonormal basis `b`. -/
noncomputable def basisUnitary (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) :
    Matrix.unitaryGroup ι ℂ :=
  ⟨Matrix.of fun r c ↦ (b c).ofLp r, by
    rw [Matrix.mem_unitaryGroup_iff']; ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    have hi : ⟪b i, b j⟫_ℂ = if i = j then 1 else 0 := b.inner_eq_ite i j
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at hi; simpa [mul_comm] using hi⟩
omit [Nonempty ι] in
private lemma unitaryMatrixUnit_basisUnitary (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι))
    (i j : ι) : unitaryMatrixUnit (basisUnitary b) i j = basisMatrixUnit b i j := by
  ext r s
  simp only [unitaryMatrixUnit, Unitary.conjStarAlgAut_apply, basisUnitary, basisMatrixUnit,
    Matrix.mul_apply, Matrix.single_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    Matrix.of_apply]
  rw [Finset.sum_eq_single j (fun _ _ hx ↦ by simp [Ne.symm hx]) (by simp),
    Finset.sum_eq_single i (fun _ _ hx ↦ by simp [Ne.symm hx]) (by simp)]; simp
private lemma inner_depPartial_unitaryMatrixUnit_of_ne (u : Matrix.unitaryGroup ι ℂ)
    {i j k l : ι} (p q : ι) (hkl : k ≠ l) :
    ⟪toDepolarizingTensor (depolarizingFODC.partialMap (unitaryMatrixUnit u i j)),
      depLeftMulOp (unitaryMatrixUnit u p p)
        (depRightMulOp (unitaryMatrixUnit u q q)
          (toDepolarizingTensor (depolarizingFODC.partialMap (unitaryMatrixUnit u k l))))⟫_ℂ =
      if i = k ∧ j = l then
        ((Fintype.card ι : ℂ)⁻¹ * (Fintype.card ι : ℂ)⁻¹) *
          ((if p = k then (1 : ℂ) else 0) + (if q = l then 1 else 0))
      else 0 := by
  have ht : ∀ a b c d : ι, normTrace (unitaryMatrixUnit u a b * unitaryMatrixUnit u c d) =
      if b = c ∧ a = d then (Fintype.card ι : ℂ)⁻¹ else 0 := fun a b c d ↦ by
    rw [unitaryMatrixUnit_mul]; by_cases hbc : b = c
    · subst hbc; simp [normTrace_unitaryMatrixUnit]
    · simp [hbc]
  have ht3 : ∀ a b c d e f : ι,
      normTrace (unitaryMatrixUnit u a b * unitaryMatrixUnit u c d * unitaryMatrixUnit u e f) =
        if b = c ∧ d = e ∧ a = f then (Fintype.card ι : ℂ)⁻¹ else 0 := fun a b c d e f ↦ by
    rw [unitaryMatrixUnit_mul]; by_cases hbc : b = c
    · subst hbc; simp [ht]
    · simp [hbc]
  rw [inner_depPartial_leftRight_eq, unitaryMatrixUnit_conjTranspose, ht3,
    ht j i p p, ht k l q q, ht p p k l, ht j i q q, ht3 j i k l q q,
    normTrace_unitaryMatrixUnit u p p, normTrace_unitaryMatrixUnit u q q]
  have h1 : ¬(p = k ∧ p = l) := fun ⟨a, b⟩ ↦ hkl (a.symm.trans b)
  have h2 : ¬(l = q ∧ k = q) := fun ⟨a, b⟩ ↦ hkl (b.trans a.symm)
  simp only [↓reduceIte, h1, h2, mul_zero, zero_mul, sub_zero]
  by_cases hik : i = k <;> by_cases hjl : j = l
  · subst hik; subst hjl; by_cases hpk : p = i <;> by_cases hql : q = j
    · simp [hpk, hql]; ring
    · simp [hpk, hql, Ne.symm hql]
    · simp [hpk, Ne.symm hpk, hql]
    · simp [hpk, Ne.symm hpk, hql, Ne.symm hql]
  · simp [hik, hjl, show ¬(l = q ∧ j = q) from fun ⟨a, b⟩ ↦ hjl (b.trans a.symm), eq_comm]
  · simp [hik, hjl, show ¬(i = p ∧ k = p) from fun ⟨a, b⟩ ↦ hik (a.trans b.symm), eq_comm]
  · simp [hik, hjl, eq_comm]
/-- Orthogonality of off-diagonal matrix unit gradients in an eigenbasis of $\rho$
(`lem:orthogonality_depolarizing`, first part). -/
theorem depolarizing_orthogonality_matrixUnit
    (C : FirstOrderDiffCalc (Matrix.PosDef.one (n := ι) (R := ℂ)) depolarizingGenerator)
    (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) {lam : ι → ℝ} (hlam : ∀ p, 0 < lam p)
    {ρ : Matrix ι ι ℂ} (hρ : ρ.PosDef)
    (hρ_eq : ρ = ∑ p : ι, (lam p : ℂ) • basisMatrixUnit b p p)
    {Λ : ℝ → ℝ → ℝ} (hΛ : Matrix.IsOperatorMean Λ)
    {i j k l : ι} (hkl : k ≠ l) (hne : ¬(i = k ∧ j = l)) :
    weightedInner C Λ hρ (C.partialMap (basisMatrixUnit b i j))
      (C.partialMap (basisMatrixUnit b k l)) = 0 := by
  rw [← fodcIso_partialMap depolarizingFODC C, ← fodcIso_partialMap depolarizingFODC C,
    fodcIso_weightedInner]
  have hρ_diag : ρ = Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) (basisUnitary b)
      (Matrix.diagonal fun p ↦ (lam p : ℂ)) := by
    rw [hρ_eq, unitary_diag_eq_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [unitaryMatrixUnit_basisUnitary]
  rw [weightedInner_depolarizingFODC_of_unitary_diag (basisUnitary b) hlam hρ hρ_diag hΛ,
    ← unitaryMatrixUnit_basisUnitary b i j, ← unitaryMatrixUnit_basisUnitary b k l]
  simp_rw [inner_depPartial_unitaryMatrixUnit_of_ne (basisUnitary b) _ _ hkl, hne]; simp
/-- Orthogonality between diagonal and vanishing-diagonal observables in an eigenbasis of $\rho$
(`lem:orthogonality_depolarizing`, second part). -/
theorem depolarizing_orthogonality_diag_offDiag
    (C : FirstOrderDiffCalc (Matrix.PosDef.one (n := ι) (R := ℂ)) depolarizingGenerator)
    (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) {lam : ι → ℝ} (hlam : ∀ p, 0 < lam p)
    {ρ : Matrix ι ι ℂ} (hρ : ρ.PosDef)
    (hρ_eq : ρ = ∑ p : ι, (lam p : ℂ) • basisMatrixUnit b p p)
    {Λ : ℝ → ℝ → ℝ} (hΛ : Matrix.IsOperatorMean Λ) {A B : Matrix ι ι ℂ}
    (hA_diag : ∀ i j : ι, i ≠ j → ⟪b i, A.toEuclideanLin (b j)⟫_ℂ = 0)
    (hB_off : ∀ i : ι, ⟪b i, B.toEuclideanLin (b i)⟫_ℂ = 0) :
    weightedInner C Λ hρ (C.partialMap A) (C.partialMap B) = 0 := by
  have hexp : ∀ M : Matrix ι ι ℂ,
      M = ∑ i : ι, ∑ j : ι, ⟪b i, M.toEuclideanLin (b j)⟫_ℂ • basisMatrixUnit b i j := fun M ↦ by
    have hM : M = Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) (basisUnitary b)
        (Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) (star (basisUnitary b)) M) := by
      rw [← Unitary.conjStarAlgAut_mul_apply]; simp
    conv_lhs => rw [hM, matrix_eq_sum_single
      (Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) (star (basisUnitary b)) M)]
    simp only [map_sum, map_smul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← unitaryMatrixUnit_basisUnitary b i j]; congr 1
    simp only [Unitary.conjStarAlgAut_apply, Unitary.coe_star, Matrix.star_eq_conjTranspose,
      basisUnitary, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Matrix.toLpLin_apply, Matrix.mulVec,
      Finset.sum_mul, star_star]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ac_rfl
  have hA_eq : A = ∑ i : ι, ⟪b i, A.toEuclideanLin (b i)⟫_ℂ • basisMatrixUnit b i i := by
    conv_lhs => rw [hexp A]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_eq_single i
      (fun j _ hj ↦ by rw [hA_diag i j hj.symm, zero_smul]) (by simp)
  have hB_eq : B = ∑ k : ι, ∑ l : ι,
      (if k ≠ l then ⟪b k, B.toEuclideanLin (b l)⟫_ℂ else 0) • basisMatrixUnit b k l := by
    conv_lhs => rw [hexp B]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    by_cases hkl : k = l <;> simp [hkl, hB_off]
  rw [hA_eq, hB_eq, map_sum, map_sum, weightedInner_def]
  simp only [map_sum, map_smul, sum_inner, inner_smul_left]; simp only [inner_sum, inner_smul_right]
  refine Finset.sum_eq_zero fun i _ ↦ mul_eq_zero_of_right _ (Finset.sum_eq_zero fun k _ ↦
    Finset.sum_eq_zero fun l _ ↦ ?_)
  by_cases hkl : k = l
  · simp [hkl]
  · have h0 := depolarizing_orthogonality_matrixUnit C b hlam hρ hρ_eq hΛ (i := i) (j := i) hkl
      (fun h ↦ hkl (h.1.symm.trans h.2))
    rw [weightedInner_def] at h0; simp [h0]
/-! ### Sharp gradient estimate (`thm:GE_depolarizing` and remark L1620–1626) -/
omit [Fintype ι] [DecidableEq ι] [Nonempty ι] in
private lemma uniformCompleteWeightedGraph_heatSemigroup_eq (n : ℕ) [NeZero n] (t : ℝ)
    (f : WeightedGraphCurvature.VertexL2 (WeightedGraphCurvature.uniformCompleteWeightedGraph n))
    (x : Fin n) :
    (WeightedGraphCurvature.uniformCompleteWeightedGraph n).heatSemigroup t f x =
      (Real.exp (-t) : ℂ) * f x +
        (1 - (Real.exp (-t) : ℂ)) * ((n : ℂ)⁻¹ * ∑ y : Fin n, f y) := by
  let G := WeightedGraphCurvature.uniformCompleteWeightedGraph n
  have hm : ∀ y : Fin n, G.m y = (n : ℝ)⁻¹ := fun _ ↦ one_div (n : ℝ)
  have hones : ⟪WeightedGraphCurvature.VertexL2.ones G, f⟫_ℂ = (n : ℂ)⁻¹ * ∑ y : Fin n, f y := by
    rw [WeightedGraphCurvature.VertexL2.inner_eq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ ↦ by
      rw [WeightedGraphCurvature.VertexL2.ones_apply, star_one, one_mul, mul_comm, hm y]; simp
  have hlap : ∀ g : WeightedGraphCurvature.VertexL2 G, ∀ y : Fin n,
      G.laplacian g y = g y - ⟪WeightedGraphCurvature.VertexL2.ones G, g⟫_ℂ := fun g y ↦
    WeightedGraphCurvature.laplacian_completeWeightedGraph
      (fun _ ↦ one_div_pos.mpr (Nat.cast_pos.mpr (NeZero.pos n))) (by simp) g y
  have hlap_idem : G.laplacian (G.laplacian f) = G.laplacian f := by
    ext y; rw [hlap, ← G.laplacian_isSymmetric, show WeightedGraphCurvature.VertexL2.ones G =
      WeightedGraphCurvature.VertexL2.ofFun G (fun _ ↦ 1) from rfl, G.laplacian_const,
      inner_zero_left, sub_zero]
  have hLf : G.heatSemigroup t (G.laplacian f) = (Real.exp (-t) : ℂ) • G.laplacian f :=
    ode_neg_id_eq (fun u ↦ G.heatSemigroup u (G.laplacian f)) (G.laplacian f) t (by simp)
      fun s ↦ by
        simpa [G.laplacian_heatSemigroup_apply, hlap_idem] using
          G.hasDerivAt_heatSemigroup_apply (G.laplacian f) s
  conv_lhs => rw [show f = WeightedGraphCurvature.VertexL2.ofFun G
      (fun _ ↦ ⟪WeightedGraphCurvature.VertexL2.ones G, f⟫_ℂ) + G.laplacian f by
    ext y; simp [hlap f y]]
  rw [map_add, G.heatSemigroup_const, hLf]
  change ⟪WeightedGraphCurvature.VertexL2.ones G, f⟫_ℂ +
      (Real.exp (-t) : ℂ) * G.laplacian f x = _; rw [hlap f x, hones]; ring

omit [DecidableEq ι] in
private lemma offDiag_symmMean_le {Λ : ℝ → ℝ → ℝ} (hΛ : Matrix.IsOperatorMean Λ)
    {lam : ι → ℝ} (hlam : ∀ r, 0 < lam r) {t : ℝ} (ht : 0 ≤ t) {p q : ι} (hpq : p ≠ q) :
    let τlam : ℝ := (Fintype.card ι : ℝ)⁻¹ * ∑ r : ι, lam r
    let lam_t : ι → ℝ := fun r ↦ Real.exp (-t) * lam r + (1 - Real.exp (-t)) * τlam
    (Λ (lam p) (lam q) + Λ (lam q) (lam p)) / 2 ≤
      Real.exp ((1 - 2 / (Fintype.card ι : ℝ)) * t) *
        ((Λ (lam_t p) (lam_t q) + Λ (lam_t q) (lam_t p)) / 2) := by
  classical
  intro τlam lam_t; let n : ℕ := Fintype.card ι; let c : ℝ := 2 / (n : ℝ)
  have hn : 2 ≤ n := Fintype.one_lt_card_iff.mpr ⟨p, q, hpq⟩
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le zero_lt_two hn)
  have hc1 : c ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast hn)
  have hge1 : 1 ≤ (1 - c) * Real.exp (-c * t) + c * Real.exp ((1 - c) * t) := by
    have h := convexOn_exp.2 (Set.mem_univ (-c * t)) (Set.mem_univ ((1 - c) * t))
      (sub_nonneg.mpr hc1) (by positivity : 0 ≤ c) (by ring)
    rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      show (1 - c) * (-c * t) + c * ((1 - c) * t) = 0 by ring, Real.exp_zero] at h; exact h
  have hτ_nn : 0 ≤ τlam := mul_nonneg (inv_nonneg.mpr hn_pos.le)
    (Finset.sum_nonneg fun r _ ↦ (hlam r).le)
  have he2 : 0 ≤ 1 - Real.exp (-t) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht))
  have hconc : ∀ a b, 0 < a → 0 < b → Real.exp (-t) * Λ a b + (1 - Real.exp (-t)) * τlam ≤
      Λ (Real.exp (-t) * a + (1 - Real.exp (-t)) * τlam)
        (Real.exp (-t) * b + (1 - Real.exp (-t)) * τlam) := fun a b ha hb ↦ by
    simpa [hΛ.diag_eq hτ_nn] using hΛ.concaveOn.2
      (Set.mk_mem_prod (Set.mem_Ici.mpr ha.le) (Set.mem_Ici.mpr hb.le))
      (Set.mk_mem_prod (Set.mem_Ici.mpr hτ_nn) (Set.mem_Ici.mpr hτ_nn)) (Real.exp_pos _).le he2
      (by ring)
  have hconc1 := hconc (lam p) (lam q) (hlam p) (hlam q)
  have hconc2 := hconc (lam q) (lam p) (hlam q) (hlam p)
  have hmul := mul_le_mul_of_nonneg_left
    (show Real.exp (-t) * ((Λ (lam p) (lam q) + Λ (lam q) (lam p)) / 2) +
        (1 - Real.exp (-t)) * τlam ≤ (Λ (lam_t p) (lam_t q) + Λ (lam_t q) (lam_t p)) / 2 by
      dsimp only [lam_t]; linarith) (Real.exp_pos ((1 - c) * t)).le
  have hexp_mul : Real.exp ((1 - c) * t) * Real.exp (-t) = Real.exp (-c * t) := by
    rw [← Real.exp_add]; congr 1; ring
  have hsum_pq : lam p + lam q ≤ ∑ r : ι, lam r := by
    simpa [Finset.sum_pair hpq] using Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ ({p, q} : Finset ι)) fun r _ _ ↦ (hlam r).le
  have hmean_le : c * ((Λ (lam p) (lam q) + Λ (lam q) (lam p)) / 2) ≤ τlam :=
    ((mul_le_mul_of_nonneg_left (hΛ.symm_le_arithMean (hlam p).le (hlam q).le)
      (by positivity : (0 : ℝ) ≤ c)).trans_eq (by dsimp only [c, n]; field_simp [hn_pos.ne'])).trans
      (mul_le_mul_of_nonneg_left hsum_pq (inv_nonneg.mpr hn_pos.le))
  have hdiff_nn : 0 ≤ Real.exp ((1 - c) * t) - Real.exp (-c * t) := by
    rw [sub_nonneg, Real.exp_le_exp]; nlinarith
  have hstep2 := mul_le_mul_of_nonneg_left hmean_le hdiff_nn
  have hstep3 := mul_le_mul_of_nonneg_right hge1
    (div_nonneg (add_nonneg (hΛ.nonneg (hlam p).le (hlam q).le)
      (hΛ.nonneg (hlam q).le (hlam p).le)) zero_le_two)
  have halg : Real.exp ((1 - c) * t) *
      (Real.exp (-t) * ((Λ (lam p) (lam q) + Λ (lam q) (lam p)) / 2) + (1 - Real.exp (-t)) * τlam) =
    Real.exp (-c * t) * ((Λ (lam p) (lam q) + Λ (lam q) (lam p)) / 2) +
      (Real.exp ((1 - c) * t) - Real.exp (-c * t)) * τlam := by
    rw [mul_add, ← mul_assoc, hexp_mul, ← mul_assoc (Real.exp _), mul_sub, mul_one, hexp_mul]
  linarith

private lemma weightedNormSq_depolarizing_semigroupExp (Λ : ℝ → ℝ → ℝ)
    {ρ : Matrix ι ι ℂ} (hρ : ρ.PosDef) (t : ℝ) (A : Matrix ι ι ℂ) :
    weightedNormSq depolarizingFODC Λ hρ
        (depolarizingFODC.partialMap (semigroupExp depolarizingGenerator t A)) =
      Real.exp (-2 * t) *
        weightedNormSq depolarizingFODC Λ hρ (depolarizingFODC.partialMap A) := by
  have hpart : depolarizingFODC.partialMap (semigroupExp depolarizingGenerator t A) =
      (Real.exp (-t) : ℂ) • depolarizingFODC.partialMap A := by
    rw [semigroupExp_depolarizingGenerator, map_add, map_smul, map_smul, map_smul,
      show depolarizingFODC.partialMap (1 : Matrix ι ι ℂ) = 0 from depSub_ext (sub_self _),
      smul_zero, smul_zero, add_zero]
  rw [hpart, weightedNormSq_def, weightedInner_def, map_smul, map_smul, inner_smul_left,
    inner_smul_right, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add,
    show -t + -t = -2 * t by ring, Complex.re_ofReal_mul]; rfl

private lemma depolarizing_gradEst_core {Λ : ℝ → ℝ → ℝ} (hΛ : Matrix.IsOperatorMean Λ)
    (A : Matrix ι ι ℂ) (hcond : A.IsHermitian ∨ ∀ s r : ℝ, Λ s r = Λ r s)
    {ρ : Matrix ι ι ℂ} (hρ : ρ.PosDef) {t : ℝ} (ht : 0 ≤ t) :
    weightedNormSq depolarizingFODC Λ hρ
        (depolarizingFODC.partialMap (semigroupExp depolarizingGenerator t A)) ≤
      Real.exp (-2 * (1 / 2 + 1 / (Fintype.card ι : ℝ)) * t) *
        weightedNormSq depolarizingFODC Λ
          (semigroupExp_traceAdjoint_posDef Matrix.PosDef.one depolarizingGenerator_isQMSGenerator
            depolarizingGenerator_isTraciallySymmetric hρ ht)
          (depolarizingFODC.partialMap A) := by
  let n : ℕ := Fintype.card ι; have : NeZero n := ⟨Fintype.card_ne_zero⟩
  let ρt := traceAdjoint (semigroupExp depolarizingGenerator t) ρ
  let hρt : ρt.PosDef := semigroupExp_traceAdjoint_posDef Matrix.PosDef.one
    depolarizingGenerator_isQMSGenerator depolarizingGenerator_isTraciallySymmetric hρ ht
  rw [weightedNormSq_depolarizing_semigroupExp,
    show Real.exp (-2 * (1 / 2 + 1 / (n : ℝ)) * t) =
      Real.exp (-2 * t) * Real.exp ((1 - 2 / (n : ℝ)) * t) by rw [← Real.exp_add]; congr 1; ring,
    mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  let u := hρ.isHermitian.eigenvectorUnitary; let lam := hρ.isHermitian.eigenvalues
  let lam_t : ι → ℝ := fun p ↦ Real.exp (-t) * lam p +
    (1 - Real.exp (-t)) * ((n : ℝ)⁻¹ * ∑ r : ι, lam r)
  have hlam_t : ∀ p, 0 < lam_t p := fun p ↦ add_pos_of_pos_of_nonneg
    (mul_pos (Real.exp_pos _) (hρ.eigenvalues_pos p))
    (mul_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)))
      (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun r _ ↦ (hρ.eigenvalues_pos r).le)))
  have hρ_eq := hρ.isHermitian.spectral_theorem
  have hρt_eq : ρt = Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) u
      (Matrix.diagonal fun p ↦ (lam_t p : ℂ)) := by
    have hτ : normTrace ρ = (((n : ℝ)⁻¹ * ∑ r : ι, lam r : ℝ) : ℂ) := by
      rw [hρ_eq, Unitary.conjStarAlgAut_apply, Matrix.mul_assoc,
        normTrace_mul_comm (u : Matrix ι ι ℂ) _, Matrix.mul_assoc, Unitary.coe_star_mul_self,
        Matrix.mul_one, normTrace_def, Matrix.trace]; simp [Matrix.diag_apply, n, lam]
    change traceAdjoint (semigroupExp depolarizingGenerator t) ρ = _
    rw [traceAdjoint_semigroupExp_depolarizingGenerator ht, semigroupExp_depolarizingGenerator,
      hτ, hρ_eq, ← map_one (Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) u), ← map_smul, ← map_smul,
      ← map_smul, ← map_add]
    congr 1; ext i j; by_cases h : i = j <;> simp [h, lam_t, lam]
  let M : Matrix ι ι ℂ := Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) (star u) A
  let A_diag := Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) u (Matrix.diagonal fun i ↦ M i i)
  let A_off := ∑ k : ι, ∑ l : ι, (if k ≠ l then M k l else 0) • unitaryMatrixUnit u k l
  have hA_split : A = A_diag + A_off := by
    have hA : A = Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) u M := by
      dsimp only [M]; rw [← Unitary.conjStarAlgAut_mul_apply]; simp
    conv_lhs => rw [hA, matrix_eq_sum_single M]
    simp only [map_sum, map_smul, A_diag, A_off, unitary_diag_eq_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show M k k • unitaryMatrixUnit u k k =
        ∑ l : ι, (if k = l then M k l else 0) • unitaryMatrixUnit u k l by
      rw [Finset.sum_eq_single k (fun l _ hlk ↦ by simp [hlk.symm]) (by simp)]; simp,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ by by_cases h : k = l <;> simp [h, unitaryMatrixUnit]
  have horth : ∀ (μ : ι → ℝ) (_hμ : ∀ p, 0 < μ p) {X : Matrix ι ι ℂ} (hX : X.PosDef),
      X = Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) u (Matrix.diagonal fun p ↦ (μ p : ℂ)) →
      weightedNormSq depolarizingFODC Λ hX (depolarizingFODC.partialMap A) =
        weightedNormSq depolarizingFODC Λ hX (depolarizingFODC.partialMap A_diag) +
          weightedNormSq depolarizingFODC Λ hX (depolarizingFODC.partialMap A_off) := by
    intro μ hμ X hX hXeq
    have hcross : weightedInner depolarizingFODC Λ hX
        (depolarizingFODC.partialMap A_diag) (depolarizingFODC.partialMap A_off) = 0 := by
      rw [weightedInner_depolarizingFODC_of_unitary_diag u hμ hX hXeq hΛ]
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun q _ ↦
        mul_eq_zero_of_right _ ?_)
      simp_rw [A_diag, unitary_diag_eq_sum, A_off, map_sum, map_smul, sum_inner, inner_sum,
        inner_smul_left, inner_smul_right]
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun k _ ↦
        Finset.sum_eq_zero fun l _ ↦ ?_
      by_cases hkl : k ≠ l
      · rw [inner_depPartial_unitaryMatrixUnit_of_ne u p q hkl]
        simp [show ¬(i = k ∧ i = l) from fun ⟨h1, h2⟩ ↦ hkl (h1.symm.trans h2)]
      · simp [hkl]
    have hcross' : weightedInner depolarizingFODC Λ hX
        (depolarizingFODC.partialMap A_off) (depolarizingFODC.partialMap A_diag) = 0 := by
      rw [weightedInner_def] at hcross ⊢
      rw [← (twistedVNegI_isPositive depolarizingFODC hX).isSymmetric.isSymmetric_cfc
        (fun s ↦ Λ 1 s)] at hcross
      exact inner_eq_zero_symm.mp hcross
    rw [hA_split, weightedNormSq_def, weightedNormSq_def, weightedNormSq_def, map_add,
      weightedInner_def, map_add, map_add, inner_add_left, inner_add_right, inner_add_right]
    change (weightedInner depolarizingFODC Λ hX _ _ + weightedInner depolarizingFODC Λ hX _ _ +
      (weightedInner depolarizingFODC Λ hX _ _ + weightedInner depolarizingFODC Λ hX _ _)).re = _
    rw [hcross, hcross', add_zero, zero_add, Complex.add_re]
  rw [horth lam hρ.eigenvalues_pos hρ hρ_eq, horth lam_t hlam_t hρt hρt_eq, mul_add]
  have hdiag_le : weightedNormSq depolarizingFODC Λ hρ (depolarizingFODC.partialMap A_diag) ≤
      Real.exp ((1 - 2 / (n : ℝ)) * t) *
        weightedNormSq depolarizingFODC Λ hρt (depolarizingFODC.partialMap A_diag) := by
    let G := WeightedGraphCurvature.uniformCompleteWeightedGraph n
    let e : Fin n ≃ ι := (Fintype.equivFin ι).symm
    let f : WeightedGraphCurvature.VertexL2 G := ⟨fun k ↦ M (e k) (e k)⟩
    let ρG : Fin n → ℝ := fun k ↦ lam (e k)
    have hAstar : A_diagᴴ = Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) u
        (Matrix.diagonal fun p ↦ star (M p p)) := by
      change star (Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) u _) = _
      rw [← map_star]; congr 1; ext i j
      by_cases h : i = j <;> simp [h, Matrix.diagonal_apply_ne, Ne.symm]
    have hdiag_norm : ∀ (μ : ι → ℝ) (_hμ : ∀ p, 0 < μ p) {X : Matrix ι ι ℂ} (hX : X.PosDef),
        X = Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) u (Matrix.diagonal fun p ↦ (μ p : ℂ)) →
        weightedNormSq depolarizingFODC Λ hX (depolarizingFODC.partialMap A_diag) =
          (1 / 2 : ℝ) * ∑ q : ι, ∑ p : ι, ((n : ℝ)⁻¹ * (n : ℝ)⁻¹) * Λ (μ q) (μ p) *
            ‖M q q - M p p‖ ^ 2 := fun μ hμ X hX hXeq ↦ by
      rw [weightedNormSq_def, weightedInner_depolarizingFODC_of_unitary_diag u hμ hX hXeq hΛ]
      have hin : ∀ p q : ι, ⟪toDepolarizingTensor (depolarizingFODC.partialMap A_diag),
          depLeftMulOp (unitaryMatrixUnit u p p) (depRightMulOp (unitaryMatrixUnit u q q)
            (toDepolarizingTensor (depolarizingFODC.partialMap A_diag)))⟫_ℂ =
          ((((n : ℝ)⁻¹ * (n : ℝ)⁻¹) * ‖M q q - M p p‖ ^ 2 : ℝ) : ℂ) := fun p q ↦ by
        rw [inner_depPartial_leftRight_eq, hAstar]
        simp only [A_diag, unitary_diag_mul_unitaryMatrixUnit, unitaryMatrixUnit_mul_unitary_diag,
          Matrix.smul_mul, Matrix.mul_smul, smul_smul, normTrace_smul, normTrace_unitaryMatrixUnit,
          ↓reduceIte, Matrix.mul_assoc, Complex.ofReal_mul, Complex.ofReal_inv,
          Complex.ofReal_natCast, Complex.ofReal_pow, n]
        rw [show (‖M q q - M p p‖ ^ 2 : ℂ) = star (M q q - M p p) * (M q q - M p p) from
          (Complex.conj_mul' _).symm, star_sub]; ring
      simp_rw [hin, ← Complex.ofReal_mul, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
        Complex.re_ofReal_mul, Complex.re_sum, Complex.ofReal_re]
      rw [Finset.sum_comm]; congr 1
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hG := (WeightedGraphCurvature.uniformCompleteWeightedGraph_hasIntertwiningCurvature
      n).satisfiesGradEst hΛ f ρG (fun k ↦ (hρ.eigenvalues_pos (e k)).le) t ht
    rw [G.inner_edgeMul_real_re, G.inner_edgeMul_real_re] at hG
    have hGeval : ∀ (w : Fin n → Fin n → ℝ) (g : WeightedGraphCurvature.VertexL2 G),
        (1 / 2 : ℝ) * ∑ x : Fin n, ∑ y : Fin n, G.b x y * w x y * ‖(G.grad g).eval x y‖ ^ 2 =
          (1 / 2 : ℝ) * ∑ x : Fin n, ∑ y : Fin n, ((n : ℝ)⁻¹ * (n : ℝ)⁻¹) * w x y *
            ‖g x - g y‖ ^ 2 := fun w g ↦ by
      congr 1; refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases hxy : x = y
      · subst hxy; simp [G.b_diag]
      · have hb : G.b x y = (n : ℝ)⁻¹ * (n : ℝ)⁻¹ :=
          (WeightedGraphCurvature.completeWeightedGraph_b_of_ne (fun _ : Fin n ↦ (1 / (n : ℝ)))
            (fun _ ↦ one_div_pos.mpr (Nat.cast_pos.mpr (NeZero.pos n))) hxy).trans
            (by simp)
        rw [G.grad_eval_of_pos g (by rw [hb]; positivity), hb]
    rw [hGeval, hGeval] at hG
    have hLHS : (1 / 2 : ℝ) * ∑ x : Fin n, ∑ y : Fin n, ((n : ℝ)⁻¹ * (n : ℝ)⁻¹) * Λ (ρG x) (ρG y) *
          ‖G.heatSemigroup t f x - G.heatSemigroup t f y‖ ^ 2 =
        Real.exp (-2 * t) *
          weightedNormSq depolarizingFODC Λ hρ (depolarizingFODC.partialMap A_diag) := by
      rw [hdiag_norm lam hρ.eigenvalues_pos hρ hρ_eq, ← mul_assoc, mul_comm (Real.exp (-2 * t)),
        mul_assoc]; congr 1
      rw [Finset.mul_sum, ← Equiv.sum_comp e]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum, ← Equiv.sum_comp e]; refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [show G.heatSemigroup t f x - G.heatSemigroup t f y =
          (Real.exp (-t) : ℂ) * (f x - f y) by
        rw [uniformCompleteWeightedGraph_heatSemigroup_eq n t f x,
          uniformCompleteWeightedGraph_heatSemigroup_eq n t f y]; ring,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow,
        ← Real.exp_nat_mul, show (2 : ℕ) * (-t) = -2 * t by push_cast; ring]; dsimp [ρG, f]; ring
    have hRHS : (1 / 2 : ℝ) * ∑ x : Fin n, ∑ y : Fin n, ((n : ℝ)⁻¹ * (n : ℝ)⁻¹) *
          Λ (G.heatSemigroupReal t ρG x) (G.heatSemigroupReal t ρG y) * ‖f x - f y‖ ^ 2 =
        weightedNormSq depolarizingFODC Λ hρt (depolarizingFODC.partialMap A_diag) := by
      rw [hdiag_norm lam_t hlam_t hρt hρt_eq]; congr 1
      rw [← Equiv.sum_comp e]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← Equiv.sum_comp e]; refine Finset.sum_congr rfl fun y _ ↦ ?_
      have hP : ∀ z : Fin n, G.heatSemigroupReal t ρG z = lam_t (e z) := fun z ↦ by
        rw [G.heatSemigroupReal_def, uniformCompleteWeightedGraph_heatSemigroup_eq n t,
          show ∑ w : Fin n, WeightedGraphCurvature.VertexL2.ofReal G ρG w =
            ((∑ r : ι, lam r : ℝ) : ℂ) by rw [← Equiv.sum_comp e]; simp [ρG]]
        have hre_inv : ((n : ℂ)⁻¹).re = (n : ℝ)⁻¹ := by
          rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_re]
        simp only [WeightedGraphCurvature.VertexL2.ofReal_apply, ρG, lam_t, n,
          Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.one_re,
          Complex.one_im, Complex.ofReal_re, Complex.ofReal_im, hre_inv, sub_self, mul_zero,
          sub_zero, zero_mul]
      rw [hP x, hP y]; rfl
    rw [hLHS, hRHS, show Real.exp (-2 * (1 / 2 + 1 / (n : ℝ)) * t) =
        Real.exp (-2 * t) * Real.exp ((1 - 2 / (n : ℝ)) * t) by rw [← Real.exp_add]; congr 1; ring,
      mul_assoc] at hG
    exact le_of_mul_le_mul_left hG (Real.exp_pos _)
  have hoff_le : weightedNormSq depolarizingFODC Λ hρ (depolarizingFODC.partialMap A_off) ≤
      Real.exp ((1 - 2 / (n : ℝ)) * t) *
        weightedNormSq depolarizingFODC Λ hρt (depolarizingFODC.partialMap A_off) := by
    have hn_nn : (0 : ℝ) ≤ (n : ℝ)⁻¹ * (n : ℝ)⁻¹ := by positivity
    let cOff : ι → ι → ℝ := fun p q ↦ ∑ k : ι, ∑ l : ι, if k ≠ l then
      Complex.normSq (M k l) * ((n : ℝ)⁻¹ * (n : ℝ)⁻¹) *
        ((if p = k then (1 : ℝ) else 0) + (if q = l then 1 else 0)) else 0
    have hcOff_nn : ∀ p q, 0 ≤ cOff p q := fun p q ↦ Finset.sum_nonneg fun k _ ↦
      Finset.sum_nonneg fun l _ ↦ by
        by_cases hkl : k ≠ l
        · simp only [ne_eq, hkl, not_false_eq_true, ↓reduceIte]
          exact mul_nonneg (mul_nonneg (Complex.normSq_nonneg _) hn_nn) (by split_ifs <;> norm_num)
        · simp [hkl]
    have hinner_off : ∀ p q : ι,
        ⟪toDepolarizingTensor (depolarizingFODC.partialMap A_off),
          depLeftMulOp (unitaryMatrixUnit u p p) (depRightMulOp (unitaryMatrixUnit u q q)
            (toDepolarizingTensor (depolarizingFODC.partialMap A_off)))⟫_ℂ = (cOff p q : ℂ) := by
      intro p q; dsimp only [A_off, cOff]
      simp_rw [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
        Complex.ofReal_sum]
      rw [sum_swap2]; refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      by_cases hkl : k ≠ l
      · simp_rw [inner_depPartial_unitaryMatrixUnit_of_ne u p q hkl]
        rw [Finset.sum_eq_single k (fun _ _ hik ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hik])
            (by simp), Finset.sum_eq_single l (fun _ _ hjl ↦ by simp [hjl]) (by simp)]
        simp only [ne_eq, hkl, not_false_eq_true, ↓reduceIte, and_self]; push_cast
        rw [← mul_assoc, ← RCLike.star_def, show star (M k l) * M k l = (Complex.normSq (M k l) : ℂ)
          by rw [Complex.star_def, mul_comm, Complex.mul_conj]]
        by_cases hpk : p = k <;> by_cases hql : q = l <;> simp [hpk, hql, n]; ring
      · simp [hkl]
    have hnorm_symm : ∀ (μ : ι → ℝ) (_hμ : ∀ p, 0 < μ p) {X : Matrix ι ι ℂ} (hX : X.PosDef),
        X = Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) u (Matrix.diagonal fun p ↦ (μ p : ℂ)) →
        weightedNormSq depolarizingFODC Λ hX (depolarizingFODC.partialMap A_off) =
          (1 / 2 : ℝ) * ∑ p : ι, ∑ q : ι, ((Λ (μ p) (μ q) + Λ (μ q) (μ p)) / 2) * cOff p q := by
      intro μ hμ X hX hXeq
      rw [weightedNormSq_def, weightedInner_depolarizingFODC_of_unitary_diag u hμ hX hXeq hΛ]
      simp_rw [hinner_off, ← Complex.ofReal_mul, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
        Complex.re_ofReal_mul, Complex.re_sum, Complex.ofReal_re]
      congr 1; rcases hcond with hA | hsymm
      · have hM : M.IsHermitian := by
          rw [Matrix.IsHermitian]; dsimp only [M]
          change star (Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) (star u) A) = _
          rw [← map_star, Matrix.star_eq_conjTranspose, hA.eq]
        have hcOff_symm : ∀ p q : ι, cOff q p = cOff p q := fun p q ↦ by
          dsimp only [cOff]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
          have hMkl : Complex.normSq (M l k) = Complex.normSq (M k l) := by
            have h := congrFun (congrFun hM.eq l) k
            simp only [Matrix.conjTranspose_apply, RCLike.star_def] at h
            rw [← h, Complex.normSq_conj]
          by_cases hkl : k = l <;> simp [hkl, Ne.symm, hMkl, add_comm]
        have hswap : (∑ p : ι, ∑ q : ι, Λ (μ q) (μ p) * cOff p q) =
            ∑ p : ι, ∑ q : ι, Λ (μ p) (μ q) * cOff p q := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by rw [hcOff_symm q p]
        rw [show (∑ p : ι, ∑ q : ι, Λ (μ q) (μ p) * cOff p q) =
            (1 / 2 : ℝ) * ((∑ p, ∑ q, Λ (μ p) (μ q) * cOff p q) +
              ∑ p, ∑ q, Λ (μ q) (μ p) * cOff p q) by linarith,
          ← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [hsymm]; ring
    rw [hnorm_symm lam hρ.eigenvalues_pos hρ hρ_eq, hnorm_symm lam_t hlam_t hρt hρt_eq]
    have hsplit : ∀ w : ι → ι → ℝ, (∑ p : ι, ∑ q : ι, w p q * cOff p q) =
        (∑ p : ι, ∑ q : ι, if p ≠ q then w p q * cOff p q else 0) + ∑ p : ι, w p p * cOff p p :=
      fun w ↦ by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [show w p p * cOff p p = ∑ q : ι, if p = q then w p q * cOff p q else 0 by
          rw [Finset.sum_eq_single p (fun _ _ h ↦ by simp [h.symm]) (by simp)]; simp,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun q _ ↦ by by_cases h : p = q <;> simp [h]
    rw [hsplit, hsplit]
    have hneq : (∑ p : ι, ∑ q : ι,
          if p ≠ q then ((Λ (lam p) (lam q) + Λ (lam q) (lam p)) / 2) * cOff p q else 0) ≤
        Real.exp ((1 - 2 / (n : ℝ)) * t) * ∑ p : ι, ∑ q : ι,
          if p ≠ q then ((Λ (lam_t p) (lam_t q) + Λ (lam_t q) (lam_t p)) / 2) * cOff p q else 0 :=
      by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun p _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun q _ ↦ ?_
        by_cases hpq : p ≠ q
        · simp only [ne_eq, hpq, not_false_eq_true, ↓reduceIte]
          linarith [mul_le_mul_of_nonneg_right
            (offDiag_symmMean_le hΛ hρ.eigenvalues_pos ht hpq) (hcOff_nn p q)]
        · simp [hpq]
    have hdiag_eq : ∀ (μ : ι → ℝ), (∀ p, 0 < μ p) →
        (∑ p : ι, ((Λ (μ p) (μ p) + Λ (μ p) (μ p)) / 2) * cOff p p) =
          ∑ k : ι, ∑ l : ι, if k ≠ l then
            Complex.normSq (M k l) * ((n : ℝ)⁻¹ * (n : ℝ)⁻¹) * (μ k + μ l) else 0 := fun μ hμ ↦ by
      simp_rw [show ∀ p, (Λ (μ p) (μ p) + Λ (μ p) (μ p)) / 2 = μ p from fun p ↦ by
        rw [hΛ.diag_eq (hμ p).le]; ring, cOff, Finset.mul_sum]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ ↦ ?_
      by_cases hkl : k ≠ l
      · simp only [ne_eq, hkl, not_false_eq_true, ↓reduceIte, mul_add]
        rw [Finset.sum_add_distrib, Finset.sum_eq_single k (fun _ _ hp ↦ by simp [hp]) (by simp),
          Finset.sum_eq_single l (fun _ _ hp ↦ by simp [hp]) (by simp)]; simp; ring
      · simp [hkl]
    have heq_part : (∑ p : ι, ((Λ (lam p) (lam p) + Λ (lam p) (lam p)) / 2) * cOff p p) ≤
        Real.exp ((1 - 2 / (n : ℝ)) * t) *
          ∑ p : ι, ((Λ (lam_t p) (lam_t p) + Λ (lam_t p) (lam_t p)) / 2) * cOff p p := by
      rw [hdiag_eq lam hρ.eigenvalues_pos, hdiag_eq lam_t hlam_t, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun l _ ↦ ?_
      by_cases hkl : k ≠ l
      · simp only [ne_eq, hkl, not_false_eq_true, ↓reduceIte]
        have htriv :=
          offDiag_symmMean_le Matrix.isOperatorMean_leftTrivial hρ.eigenvalues_pos ht hkl
        linarith [mul_le_mul_of_nonneg_left
          (show lam k + lam l ≤ Real.exp ((1 - 2 / (n : ℝ)) * t) * (lam_t k + lam_t l) by linarith)
          (mul_nonneg (Complex.normSq_nonneg (M k l)) hn_nn)]
      · simp [hkl]
    linarith
  exact add_le_add hdiag_le hoff_le

/-- The depolarizing semigroup on $M_n(\mathbb{C})$ satisfies the gradient estimate
$\mathrm{GE}_\Lambda(\frac{1}{2} + \frac{1}{n}, \infty)$ for every operator mean function
$\Lambda$ (`thm:GE_depolarizing`; holds for all nonempty `ι`, in particular $n \ge 2$). -/
theorem depolarizing_satisfiesGradEst
    (C : FirstOrderDiffCalc (Matrix.PosDef.one (n := ι) (R := ℂ)) depolarizingGenerator)
    {Λ : ℝ → ℝ → ℝ} (hΛ : Matrix.IsOperatorMean Λ) :
    SatisfiesGradEst depolarizingGenerator_isQMSGenerator
      depolarizingGenerator_isTraciallySymmetric C Λ (1 / 2 + 1 / (Fintype.card ι : ℝ)) :=
  (satisfiesGradEst_iff_of_fodc depolarizingGenerator_isQMSGenerator
    depolarizingGenerator_isTraciallySymmetric depolarizingFODC C Λ _).mp
    fun A hA {_} hρ {_} ht ↦ depolarizing_gradEst_core hΛ A (Or.inl hA) hρ ht

/-- When $\Lambda$ is symmetric, $\mathrm{GE}_\Lambda(\frac{1}{2} + \frac{1}{n}, \infty)$ holds
for all matrices $A \in M_n(\mathbb{C})$ (Remark L1620–1626). -/
theorem depolarizing_satisfiesGradEstAll_of_symm
    (C : FirstOrderDiffCalc (Matrix.PosDef.one (n := ι) (R := ℂ)) depolarizingGenerator)
    {Λ : ℝ → ℝ → ℝ} (hΛ : Matrix.IsOperatorMean Λ) (hsymm : ∀ s t : ℝ, Λ s t = Λ t s) :
    SatisfiesGradEstAll depolarizingGenerator_isQMSGenerator
      depolarizingGenerator_isTraciallySymmetric C Λ (1 / 2 + 1 / (Fintype.card ι : ℝ)) :=
  (satisfiesGradEstAll_iff_of_fodc depolarizingGenerator_isQMSGenerator
    depolarizingGenerator_isTraciallySymmetric depolarizingFODC C Λ _).mp
    fun A {_} hρ {_} ht ↦ depolarizing_gradEst_core hΛ A (Or.inr hsymm) hρ ht

/-- Explicit $M_2(\mathbb{C})$ counterexample (Remark L1620–1626): for $\Lambda(s, t) = s$,
`SatisfiesGradEstAll` fails on $A = E_{01}$, $\rho = \mathrm{diag}(1, 3)$, $t = 1$. -/
theorem depolarizing_not_satisfiesGradEstAll_leftTrivial
    (C : FirstOrderDiffCalc (Matrix.PosDef.one (n := Fin 2) (R := ℂ)) depolarizingGenerator) :
    ¬ SatisfiesGradEstAll depolarizingGenerator_isQMSGenerator
      depolarizingGenerator_isTraciallySymmetric C (fun s _ ↦ s)
      (1 / 2 + 1 / (Fintype.card (Fin 2) : ℝ)) := by
  intro hGE
  have hGE' := (satisfiesGradEstAll_iff_of_fodc depolarizingGenerator_isQMSGenerator
    depolarizingGenerator_isTraciallySymmetric depolarizingFODC C _ _).mpr hGE
  let μ : Fin 2 → ℝ := ![1, 3]; let μ_t : Fin 2 → ℝ := ![2 - Real.exp (-1), 2 + Real.exp (-1)]
  let ρ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(1 : ℂ), 3]
  have hlt : Real.exp (-1) < 1 := by simp
  have hμ : ∀ p : Fin 2, 0 < μ p := fun p ↦ by fin_cases p <;> norm_num [μ]
  have hμt : ∀ p : Fin 2, 0 < μ_t p := fun p ↦ by
    have hpos := Real.exp_pos (-1 : ℝ); fin_cases p <;> dsimp [μ_t] <;> linarith
  have hρ : ρ.PosDef := Matrix.PosDef.diagonal fun p ↦ by
    fin_cases p <;> simp [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hρ_eq : ρ = Unitary.conjStarAlgAut ℂ (Matrix (Fin 2) (Fin 2) ℂ) 1
      (Matrix.diagonal fun p ↦ (μ p : ℂ)) := by
    simp only [map_one]; ext i j; fin_cases i <;> fin_cases j <;> simp [ρ, μ]
  let hρt := semigroupExp_traceAdjoint_posDef Matrix.PosDef.one depolarizingGenerator_isQMSGenerator
    depolarizingGenerator_isTraciallySymmetric hρ zero_le_one
  have hρt_eq : traceAdjoint (semigroupExp depolarizingGenerator 1) ρ =
      Unitary.conjStarAlgAut ℂ (Matrix (Fin 2) (Fin 2) ℂ) 1
        (Matrix.diagonal fun p ↦ (μ_t p : ℂ)) := by
    rw [traceAdjoint_semigroupExp_depolarizingGenerator zero_le_one,
      semigroupExp_depolarizingGenerator, show normTrace ρ = 2 by
        simp [ρ, normTrace_def, Matrix.trace, Matrix.diag, Fin.sum_univ_two]; norm_num]
    simp only [map_one]; ext i j; fin_cases i <;> fin_cases j <;> simp [ρ, μ_t] <;> ring
  have hnorm : ∀ (ν : Fin 2 → ℝ), (∀ p, 0 < ν p) → ∀ {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : X.PosDef),
      X = Unitary.conjStarAlgAut ℂ (Matrix (Fin 2) (Fin 2) ℂ) 1
        (Matrix.diagonal fun p ↦ (ν p : ℂ)) →
      weightedNormSq depolarizingFODC (fun s _ ↦ s) hX
        (depolarizingFODC.partialMap (Matrix.single 0 1 1)) = (1 / 8 : ℝ) * (ν 0 + 3 * ν 1) :=
    fun ν hν X hX hXeq ↦ by
      rw [weightedNormSq_def, weightedInner_depolarizingFODC_of_unitary_diag 1 hν hX hXeq
        Matrix.isOperatorMean_leftTrivial,
        show (Matrix.single 0 1 (1 : ℂ)) = unitaryMatrixUnit (1 : Matrix.unitaryGroup (Fin 2) ℂ) 0 1
          by simp [unitaryMatrixUnit]]
      simp_rw [inner_depPartial_unitaryMatrixUnit_of_ne 1 _ _ (by decide : (0 : Fin 2) ≠ 1)]
      simp [Fin.sum_univ_two]; ring
  have hineq := hGE' (Matrix.single 0 1 1) hρ zero_le_one
  rw [weightedNormSq_depolarizing_semigroupExp, hnorm μ hμ hρ hρ_eq, hnorm μ_t hμt hρt hρt_eq,
    show (-2 : ℝ) * (1 / 2 + 1 / (Fintype.card (Fin 2) : ℝ)) * 1 = -2 by norm_num,
    show (-2 : ℝ) * 1 = -2 by norm_num] at hineq
  have hle := le_of_mul_le_mul_left hineq (Real.exp_pos (-2))
  simp only [μ, μ_t, Matrix.cons_val_zero, Matrix.cons_val_one] at hle; linarith

end DepolarizingSemigroup
end QuantumMarkovSemigroup
end Papers.arxiv_2401_05179
