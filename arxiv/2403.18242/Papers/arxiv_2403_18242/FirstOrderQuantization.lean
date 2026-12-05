module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen Ebert, Christian Ferko, Cian Luke
   Martin, Gabriele Tartaglino-Mazzucchelli, "Flows in the Space of Interacting Chiral Boson
   Theories", arXiv:2403.18242 (v3), https://arxiv.org/abs/2403.18242, DOI:
   https://doi.org/10.1103/PhysRevD.110.046005. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_18242.Defs
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.NumberTheory.Bernoulli
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.Tactic

/-!
# First-Order Quantization Along Classical Flows (`arXiv:2403.18242`, Section 4.1)

Formalizes Section 4.1 of *Flows in the Space of Interacting Chiral Boson Theories* under
standard Lean axioms.

## Main declarations

- First-order particle mechanics: `firstOrderMechL`, `matrixSymPart`, `matrixSkewPart`,
  `hasDerivAt_symPart_quad`, `firstOrderMechP`, `fderiv_firstOrderMechL_qdot`,
  `firstOrderMech_legendre`, `firstOrderMech_eulerLagrange_iff`.
- Quantization & factor of 2: `orderedOpEval`, `heisenberg_eq_eulerLagrange_orderedOpEval`,
  `firstOrderMech_factor_of_two`, `symplecticJ2`, `firstOrderMech_symplecticJ2_witness`.
- 1D Green's function & $S^1$ modes: `chiralGreenKernel`, `integral_chiralGreenKernel_mul_deriv`,
  `modeField`, `intervalIntegral_fourierOsc`, `intervalIntegral_chiralLagrangian`.
- Fock algebra & Casimir energy: `fockAnnih`, `fockCreate`, `fockNumber`, `modeOp`,
  `MultiBosonFock`, `normal_order_ladder`, `riemannZeta_neg_one`, `casimir_energy_single_boson`,
  `casimir_energy_multi_boson`.
-/

public section

open Matrix MeasureTheory Set intervalIntegral

namespace Papers.arxiv_2403_18242

/-! ### 1. First-Order Particle Mechanics -/

/-- First-order $(0+1)$-dimensional Lagrangian
$L(q, \dot{q}) = \frac{1}{2} q^T C \dot{q} - V(q)$. -/
noncomputable def firstOrderMechL {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (V : (Fin n → ℝ) → ℝ) (q qdot : Fin n → ℝ) : ℝ := (q ⬝ᵥ (C *ᵥ qdot)) / 2 - V q
theorem firstOrderMechL_def {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (V : (Fin n → ℝ) → ℝ)
    (q qdot : Fin n → ℝ) : firstOrderMechL C V q qdot = (q ⬝ᵥ (C *ᵥ qdot)) / 2 - V q := by
  unfold firstOrderMechL; rfl

/-- Symmetric part $\frac{1}{2}(C + C^T)$ of a matrix $C$. -/
noncomputable def matrixSymPart {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ := (1 / 2 : ℝ) • (C + Cᵀ)
theorem matrixSymPart_def {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    matrixSymPart C = (1 / 2 : ℝ) • (C + Cᵀ) := by unfold matrixSymPart; rfl
/-- Skew-symmetric part $\frac{1}{2}(C - C^T)$ of a matrix $C$. -/
noncomputable def matrixSkewPart {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ := (1 / 2 : ℝ) • (C - Cᵀ)
theorem matrixSkewPart_def {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    matrixSkewPart C = (1 / 2 : ℝ) • (C - Cᵀ) := by unfold matrixSkewPart; rfl
lemma matrixSymPart_add_skewPart {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    matrixSymPart C + matrixSkewPart C = C := by
  ext i j; simp [matrixSymPart_def, matrixSkewPart_def]; ring
lemma matrixSymPart_transpose {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    (matrixSymPart C)ᵀ = matrixSymPart C := by ext i j; simp [matrixSymPart_def]; ring
lemma matrixSkewPart_transpose {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    (matrixSkewPart C)ᵀ = -matrixSkewPart C := by ext i j; simp [matrixSkewPart_def]; ring
lemma firstOrderMechL_split_sym_skew {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (V : (Fin n → ℝ) → ℝ) (q qdot : Fin n → ℝ) : firstOrderMechL C V q qdot =
      firstOrderMechL (matrixSkewPart C) V q qdot + (q ⬝ᵥ (matrixSymPart C *ᵥ qdot)) / 2 := by
  rw [firstOrderMechL_def, firstOrderMechL_def]; conv_lhs =>
    rw [(matrixSymPart_add_skewPart C).symm.trans (add_comm _ _), add_mulVec, dotProduct_add]
  ring

/-- The symmetric term $\frac{1}{2} q \cdot (C_{\mathrm{sym}} \dot{q})$ is the exact time
derivative of $\frac{1}{4} q \cdot (C_{\mathrm{sym}} q)$. -/
theorem hasDerivAt_symPart_quad {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    {q q' : ℝ → Fin n → ℝ} {t : ℝ} (hq : HasDerivAt q (q' t) t) :
    HasDerivAt (fun s ↦ (q s ⬝ᵥ (matrixSymPart C *ᵥ q s)) / 4)
      ((q t ⬝ᵥ (matrixSymPart C *ᵥ q' t)) / 2) t := by
  have hcoord := hasDerivAt_pi.mp hq
  have hswap : (∑ i : Fin n, ∑ j : Fin n, q' t i * (matrixSymPart C i j * q t j)) =
      ∑ i : Fin n, ∑ j : Fin n, q t i * (matrixSymPart C i j * q' t j) := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hij := congrFun (congrFun (matrixSymPart_transpose C) i) j
    simp only [Matrix.transpose_apply] at hij; rw [hij]; ring
  rw [show (fun s ↦ (q s ⬝ᵥ (matrixSymPart C *ᵥ q s)) / 4) = fun s ↦
      (∑ i : Fin n, ∑ j : Fin n, q s i * (matrixSymPart C i j * q s j)) / 4 from by
      ext s; simp [dotProduct, Matrix.mulVec, Finset.mul_sum],
    show (q t ⬝ᵥ (matrixSymPart C *ᵥ q' t)) / 2 = (∑ i : Fin n, ∑ j : Fin n,
      (q' t i * (matrixSymPart C i j * q t j) + q t i * (matrixSymPart C i j * q' t j))) / 4
      from by simp only [Finset.sum_add_distrib, hswap, dotProduct, Matrix.mulVec,
        Finset.mul_sum]; ring]
  exact (HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦
    (hcoord i).mul (((hasDerivAt_const t _).mul (hcoord j)).congr_deriv (by ring))).div_const 4

/-- Canonical momentum $p = \frac{1}{2} C^T q$ conjugate to $\dot{q}$. -/
noncomputable def firstOrderMechP {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ) :
    Fin n → ℝ := (1 / 2 : ℝ) • (Cᵀ *ᵥ q)
theorem firstOrderMechP_def {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ) :
    firstOrderMechP C q = (1 / 2 : ℝ) • (Cᵀ *ᵥ q) := by unfold firstOrderMechP; rfl
@[simp] lemma firstOrderMechP_apply {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ)
    (j : Fin n) : firstOrderMechP C q j = (Cᵀ *ᵥ q) j / 2 := by
  simp [firstOrderMechP_def, div_eq_inv_mul]
lemma firstOrderMechP_eq_neg_of_skew {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hskew : Cᵀ = -C) (q : Fin n → ℝ) : firstOrderMechP C q = -(1 / 2 : ℝ) • (C *ᵥ q) := by
  ext j; simp [hskew, Matrix.neg_mulVec]; ring
private lemma dotProduct_transpose_mulVec {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (q v : Fin n → ℝ) : q ⬝ᵥ (C *ᵥ v) = v ⬝ᵥ (Cᵀ *ᵥ q) := by
  rw [Matrix.mulVec_transpose, dotProduct_comm v, ← Matrix.dotProduct_mulVec]
private noncomputable def halfDotLin {n : ℕ} (v : Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] ℝ where
  toFun x := (x ⬝ᵥ v) / 2
  map_add' a b := by rw [add_dotProduct]; ring
  map_smul' r a := by simp [smul_dotProduct]; ring
  cont := by
    rw [show (fun x : Fin n → ℝ ↦ (x ⬝ᵥ v) / 2) = fun x ↦ ∑ i : Fin n, x i * (v i / 2) from by
      ext x; simp [dotProduct, Finset.sum_div, mul_div_assoc]]; fun_prop

/-- Partial derivative $\partial L / \partial \dot{q}_j = (C^T q)_j / 2$. -/
theorem fderiv_firstOrderMechL_qdot {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (V : (Fin n → ℝ) → ℝ) (q qdot : Fin n → ℝ) (j : Fin n) :
    fderiv ℝ (fun v ↦ firstOrderMechL C V q v) qdot (Pi.single j 1) = firstOrderMechP C q j := by
  have hd : HasFDerivAt (fun v ↦ firstOrderMechL C V q v) (halfDotLin (Cᵀ *ᵥ q)) qdot := by
    rw [show (fun v ↦ firstOrderMechL C V q v) = fun v ↦ halfDotLin (Cᵀ *ᵥ q) v - V q from by
      ext v; rw [firstOrderMechL_def, dotProduct_transpose_mulVec]; rfl]
    exact (halfDotLin (Cᵀ *ᵥ q)).hasFDerivAt.sub_const (V q)
  rw [hd.fderiv]; simp [halfDotLin, dotProduct, Pi.single_apply]

/-- Legendre transform identity: $p \cdot \dot{q} - L(q, \dot{q}) = V(q)$. -/
theorem firstOrderMech_legendre {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (V : (Fin n → ℝ) → ℝ) (q qdot : Fin n → ℝ) :
    firstOrderMechP C q ⬝ᵥ qdot - firstOrderMechL C V q qdot = V q := by
  rw [firstOrderMechL_def, firstOrderMechP_def, smul_dotProduct, dotProduct_comm,
    ← dotProduct_transpose_mulVec]; ring

/-- Euler–Lagrange reduction for skew-symmetric invertible $C$:
$(d/dt)(\partial L / \partial \dot{q}_j) - \partial L / \partial q_j = 0$ holds iff
$\dot{q} = C^{-1} \nabla V$. -/
theorem firstOrderMech_eulerLagrange_iff {n : ℕ}
    {C CInv : Matrix (Fin n) (Fin n) ℝ} (hskew : Cᵀ = -C)
    (hCInvL : CInv * C = 1) (hCInvR : C * CInv = 1) (V : (Fin n → ℝ) → ℝ)
    {q q' : ℝ → Fin n → ℝ} {t : ℝ} (hq : HasDerivAt q (q' t) t)
    (hV : DifferentiableAt ℝ V (q t)) :
    (∀ j : Fin n, deriv (fun s ↦ fderiv ℝ (fun v ↦ firstOrderMechL C V (q s) v) (q' s)
        (Pi.single j 1)) t -
      fderiv ℝ (fun x ↦ firstOrderMechL C V x (q' t)) (q t) (Pi.single j 1) = 0) ↔
    q' t = CInv *ᵥ (fun j ↦ fderiv ℝ V (q t) (Pi.single j 1)) := by
  have hcoord := hasDerivAt_pi.mp hq
  have htime (j : Fin n) : deriv (fun s ↦ fderiv ℝ (fun v ↦ firstOrderMechL C V (q s) v)
      (q' s) (Pi.single j 1)) t = -(C *ᵥ q' t) j / 2 := by
    rw [show (fun s ↦ fderiv ℝ (fun v ↦ firstOrderMechL C V (q s) v) (q' s) (Pi.single j 1)) =
        fun s ↦ -(C *ᵥ q s) j / 2 from by
      ext s; simp [fderiv_firstOrderMechL_qdot, hskew, Matrix.neg_mulVec]]
    exact (by simpa [Matrix.mulVec, dotProduct] using (HasDerivAt.fun_sum fun i _ ↦
      (hcoord i).const_mul (C j i)).neg.div_const 2 : HasDerivAt _ (-(C *ᵥ q' t) j / 2) t).deriv
  have hpos (j : Fin n) : fderiv ℝ (fun x ↦ firstOrderMechL C V x (q' t)) (q t) (Pi.single j 1) =
      (C *ᵥ q' t) j / 2 - fderiv ℝ V (q t) (Pi.single j 1) := by
    have hsub : HasFDerivAt (fun x ↦ firstOrderMechL C V x (q' t))
        (halfDotLin (C *ᵥ q' t) - fderiv ℝ V (q t)) (q t) := by
      rw [show (fun x ↦ firstOrderMechL C V x (q' t)) = fun x ↦ halfDotLin (C *ᵥ q' t) x - V x
        from by ext x; simp [firstOrderMechL_def, halfDotLin]]
      exact (halfDotLin (C *ᵥ q' t)).hasFDerivAt.sub hV.hasFDerivAt
    rw [hsub.fderiv]; simp [halfDotLin]
  simp_rw [htime, hpos]
  rw [show (∀ j : Fin n, -(C *ᵥ q' t) j / 2 - ((C *ᵥ q' t) j / 2 -
      fderiv ℝ V (q t) (Pi.single j 1)) = 0) ↔
      C *ᵥ q' t = fun j ↦ fderiv ℝ V (q t) (Pi.single j 1) from
    ⟨fun h ↦ funext fun j ↦ by linarith [h j], fun h j ↦ by linarith [congrFun h j]⟩]
  exact ⟨fun h ↦ by rw [← Matrix.one_mulVec (q' t), ← hCInvL, ← Matrix.mulVec_mulVec, h],
    fun h ↦ by rw [h, Matrix.mulVec_mulVec, hCInvR, Matrix.one_mulVec]⟩

private lemma inv_skew_of_skew {n : ℕ} {C CInv : Matrix (Fin n) (Fin n) ℝ}
    (hskew : Cᵀ = -C) (hCInvR : C * CInv = 1) : CInvᵀ = -CInv := by
  have hT : (-CInvᵀ) * C = 1 := by simpa [Matrix.neg_mul, hskew] using congrArg transpose hCInvR
  calc CInvᵀ = -((-CInvᵀ) * (C * CInv)) := by rw [hCInvR, Matrix.mul_one, neg_neg]
    _ = -CInv := by rw [← Matrix.mul_assoc, hT, Matrix.one_mul]

/-- Canonical coordinate-ordered product $\prod_{j \in L} q_j^{f(j)}$ over a list of indices. -/
def orderedListProd {n : ℕ} {A : Type*} [Ring A] (q : Fin n → A)
    (f : Fin n →₀ ℕ) (L : List (Fin n)) : A := L.foldr (fun j acc ↦ q j ^ f j * acc) 1
theorem orderedListProd_def {n : ℕ} {A : Type*} [Ring A] (q : Fin n → A) (f : Fin n →₀ ℕ)
    (L : List (Fin n)) : orderedListProd q f L = L.foldr (fun j acc ↦ q j ^ f j * acc) 1 := by
  unfold orderedListProd; rfl

/-- Index-ordered quantization map sending $P(X_0, \dots, X_{n-1})$ to an operator in `A`. -/
noncomputable def orderedOpEval {n : ℕ} {A : Type*} [Ring A] [Algebra ℂ A]
    (q : Fin n → A) : MvPolynomial (Fin n) ℂ →ₗ[ℂ] A where
  toFun P := ∑ f ∈ P.support, P.coeff f • orderedListProd q f (List.finRange n)
  map_add' P Q := by
    classical
    have hsub (R : MvPolynomial (Fin n) ℂ) {S} (h : R.support ⊆ S) :
        (∑ f ∈ R.support, R.coeff f • orderedListProd q f (List.finRange n)) =
          ∑ f ∈ S, R.coeff f • orderedListProd q f (List.finRange n) :=
      Finset.sum_subset h fun f _ hf ↦ by rw [MvPolynomial.notMem_support_iff.mp hf, zero_smul]
    rw [hsub P Finset.subset_union_left, hsub Q Finset.subset_union_right,
      hsub (P + Q) MvPolynomial.support_add, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun f _ ↦ by
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, add_smul]
  map_smul' a P := by
    classical
    have hsub : (a • P).support ⊆ P.support := fun f hf ↦ by
      rw [MvPolynomial.mem_support_iff] at hf ⊢; exact fun h0 ↦ hf (by simp [h0])
    rw [RingHom.id_apply, Finset.smul_sum, Finset.sum_subset hsub fun f _ hf ↦ by
      rw [MvPolynomial.notMem_support_iff.mp hf, zero_smul]]
    exact Finset.sum_congr rfl fun f _ ↦ by rw [MvPolynomial.coeff_smul, smul_eq_mul, smul_smul]

theorem orderedOpEval_monomial {n : ℕ} {A : Type*} [Ring A] [Algebra ℂ A]
    (q : Fin n → A) (f : Fin n →₀ ℕ) (c : ℂ) :
    orderedOpEval q (MvPolynomial.monomial f c) = c • orderedListProd q f (List.finRange n) := by
  classical change ∑ g ∈ (MvPolynomial.monomial f c).support,
    (MvPolynomial.monomial f c).coeff g • orderedListProd q g (List.finRange n) = _
  by_cases hc : c = 0; · subst hc; simp
  rw [show (MvPolynomial.monomial f c).support = {f} from by
    ext g; simp [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial, hc, eq_comm]]; simp

private lemma comm_pow_of_central {A : Type*} [Ring A] [Algebra ℂ A] {x y : A} {c : ℂ}
    (hxy : x * y - y * x = c • (1 : A)) :
    ∀ m : ℕ, x ^ m * y - y * x ^ m = ((m : ℂ) * c) • x ^ (m - 1)
  | 0 => by simp
  | m + 1 => by
    rw [pow_succ' x m, show x * x ^ m * y - y * (x * x ^ m) =
        x * (x ^ m * y - y * x ^ m) + (x * y - y * x) * x ^ m from by noncomm_ring,
      comm_pow_of_central hxy m, hxy]
    cases m with
    | zero => simp
    | succ k => rw [show k + 1 - 1 = k from rfl, smul_mul_assoc, one_mul, mul_smul_comm,
        ← pow_succ' x k, ← add_smul]; congr 1; push_cast; ring

private lemma orderedListProd_congr_of_notMem {n : ℕ} {A : Type*} [Ring A] (q : Fin n → A)
    {f g : Fin n →₀ ℕ} {L : List (Fin n)} (hfg : ∀ k ∈ L, f k = g k) :
    orderedListProd q f L = orderedListProd q g L := by
  induction L with
  | nil => simp [orderedListProd_def]
  | cons a t ih => simp only [orderedListProd_def, List.foldr_cons] at ih ⊢
                   rw [hfg a List.mem_cons_self, ih fun k hk ↦ hfg k (List.mem_cons_of_mem a hk)]

private lemma comm_orderedListProd {n : ℕ} {A : Type*} [Ring A] [Algebra ℂ A]
    (q : Fin n → A) (c : Fin n → Fin n → ℂ)
    (hcomm : ∀ j i : Fin n, q j * q i - q i * q j = (c j i) • (1 : A))
    (f : Fin n →₀ ℕ) (i : Fin n) : ∀ L : List (Fin n), L.Nodup →
      orderedListProd q f L * q i - q i * orderedListProd q f L =
        ∑ k ∈ L.toFinset, ((f k : ℂ) * c k i) •
          orderedListProd q (f - Finsupp.single k (1 : ℕ)) L
  | [], _ => by simp [orderedListProd_def]
  | j :: js, hnodup => by
    rcases List.nodup_cons.mp hnodup with ⟨hj, hjs⟩
    rw [show orderedListProd q f (j :: js) * q i - q i * orderedListProd q f (j :: js) =
        q j ^ f j * (orderedListProd q f js * q i - q i * orderedListProd q f js) +
        (q j ^ f j * q i - q i * q j ^ f j) * orderedListProd q f js from by
      simp only [orderedListProd_def, List.foldr_cons]; noncomm_ring,
      comm_orderedListProd q c hcomm f i js hjs, comm_pow_of_central (hcomm j i) (f j),
      Finset.mul_sum, List.toFinset_cons, Finset.sum_insert (by simpa using hj), add_comm]
    refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun k hk ↦ ?_)
    · rw [smul_mul_assoc]; congr 1
      have htail := orderedListProd_congr_of_notMem q (L := js) (f := f)
        (g := f - Finsupp.single j 1) fun k hk ↦ by simp [show k ≠ j from fun h ↦ hj (h ▸ hk)]
      simp only [orderedListProd_def, List.foldr_cons] at htail ⊢
      rw [show f j - 1 = (f - Finsupp.single j (1 : ℕ)) j by simp, htail]
    · rw [mul_smul_comm]; congr 1
      simp [orderedListProd_def, show j ≠ k from fun h ↦ hj (h ▸ List.mem_toFinset.mp hk)]

/-- Algebraic Heisenberg equation of motion for any ordered polynomial Hamiltonian
$H = \mathrm{orderedOpEval}(q, P)$ under $[q_j, q_k] = i C^{-1}_{jk} \cdot 1$:
$i [H, q_i] = \sum_j C^{-1}_{ij} (\partial_j H)$. -/
theorem heisenberg_eq_eulerLagrange_orderedOpEval {n : ℕ} {W : Type*}
    [AddCommGroup W] [Module ℂ W] {C CInv : Matrix (Fin n) (Fin n) ℝ} (hskew : Cᵀ = -C)
    (hCInvR : C * CInv = 1) (q : Fin n → Module.End ℂ W) (hccr : ∀ j k : Fin n,
      q j * q k - q k * q j = (Complex.I * (CInv j k : ℂ)) • (1 : Module.End ℂ W))
    (P : MvPolynomial (Fin n) ℂ) (i : Fin n) :
    Complex.I • (orderedOpEval q P * q i - q i * orderedOpEval q P) =
      ∑ j : Fin n, (CInv i j : ℂ) • orderedOpEval q (MvPolynomial.pderiv j P) := by
  have hInvSkew := inv_skew_of_skew hskew hCInvR
  refine MvPolynomial.induction_on' P (fun f c ↦ ?_) (fun P₁ P₂ h₁ h₂ ↦ ?_)
  · rw [orderedOpEval_monomial, smul_mul_assoc, mul_smul_comm, ← smul_sub,
      comm_orderedListProd q _ hccr f i (List.finRange n) (List.nodup_finRange n),
      smul_comm Complex.I c, show (List.finRange n).toFinset = Finset.univ from by ext k; simp,
      Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [MvPolynomial.pderiv_monomial, orderedOpEval_monomial, smul_smul, smul_smul, smul_smul]
    have hij := congrFun (congrFun hInvSkew j) i
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at hij
    have hijC : -(CInv j i : ℂ) = (CInv i j : ℂ) := by exact_mod_cast hij.symm
    rw [show c * Complex.I * ((f j : ℂ) * (Complex.I * (CInv j i : ℂ))) =
        (CInv i j : ℂ) * (c * (f j : ℂ)) from by
      calc _ = (Complex.I * Complex.I) * (CInv j i : ℂ) * (c * (f j : ℂ)) := by ring
        _ = _ := by rw [Complex.I_mul_I, ← hijC]; ring]
  · simp only [map_add, add_mul, mul_add]
    rw [show (orderedOpEval q P₁ * q i + orderedOpEval q P₂ * q i) -
        (q i * orderedOpEval q P₁ + q i * orderedOpEval q P₂) =
        (orderedOpEval q P₁ * q i - q i * orderedOpEval q P₁) +
          (orderedOpEval q P₂ * q i - q i * orderedOpEval q P₂) from by abel,
      smul_add, h₁, h₂, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ (smul_add ..).symm

/-- Factor-of-2 discrepancy: if $p^k = \frac{1}{2}\sum_m C^{mk} q_m$ and $[q_i, p^k] =
i \delta_{ik} \cdot 1$, then $[q_i, q_j] = 2 i C^{-1}_{ij} \cdot 1$. -/
theorem firstOrderMech_factor_of_two {n : ℕ} {W : Type*}
    [AddCommGroup W] [Module ℂ W] {C CInv : Matrix (Fin n) (Fin n) ℝ} (hCInvR : C * CInv = 1)
    (q : Fin n → Module.End ℂ W) (hnaive : ∀ i k : Fin n,
      q i * ((1 / 2 : ℂ) • ∑ m : Fin n, (C m k : ℂ) • q m) -
        ((1 / 2 : ℂ) • ∑ m : Fin n, (C m k : ℂ) • q m) * q i =
        Complex.I • (if i = k then (1 : Module.End ℂ W) else 0)) (i j : Fin n) :
    q i * q j - q j * q i = (2 * Complex.I * (CInv i j : ℂ)) • (1 : Module.End ℂ W) := by
  let p : Fin n → Module.End ℂ W := fun k ↦ (1 / 2 : ℂ) • ∑ m : Fin n, (C m k : ℂ) • q m
  have hp : ∑ k : Fin n, (CInv k j : ℂ) • p k = (1 / 2 : ℂ) • q j := by
    simp only [p, smul_comm (CInv _ j : ℂ) (1 / 2 : ℂ), ← Finset.smul_sum]; congr 1
    simp only [Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
    have hid (m : Fin n) : (∑ k : Fin n, (CInv k j : ℂ) * (C m k : ℂ)) =
        if m = j then 1 else 0 := by
      have h := congrFun (congrFun hCInvR m) j
      simp only [Matrix.mul_apply, Matrix.one_apply] at h
      rw [show (∑ k : Fin n, (CInv k j : ℂ) * (C m k : ℂ)) =
          ((∑ k : Fin n, C m k * CInv k j : ℝ) : ℂ) from by
        push_cast; exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _, h]; split_ifs <;> simp
    exact (Finset.sum_congr rfl fun m _ ↦ by rw [← Finset.sum_smul, hid m]).trans (by simp)
  have hhalf : (1 / 2 : ℂ) • (q i * q j - q j * q i) =
      (Complex.I * (CInv i j : ℂ)) • (1 : Module.End ℂ W) := calc
    _ = q i * ((1 / 2 : ℂ) • q j) - ((1 / 2 : ℂ) • q j) * q i := by
        rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]
    _ = ∑ k : Fin n, (CInv k j : ℂ) • (q i * p k - p k * q i) := by
        rw [← hp, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]
    _ = _ := by rw [Finset.sum_congr rfl fun k _ ↦ by rw [hnaive i k]]; simp [smul_ite, smul_smul,
        mul_comm]
  rw [show q i * q j - q j * q i = (2 : ℂ) • ((1 / 2 : ℂ) • (q i * q j - q j * q i)) from by
    rw [smul_smul]; norm_num, hhalf, smul_smul]; congr 1; ring

/-! ### 2. Continuous 1D Chiral Boson Green's Function -/

/-- Equal-time Green's function kernel $-\frac{1}{2}\mathrm{sgn}(x - y)$. -/
noncomputable def chiralGreenKernel (x y : ℝ) : ℝ := -(1 / 2 : ℝ) * (if x < y then -1 else 1)
theorem chiralGreenKernel_def (x y : ℝ) :
    chiralGreenKernel x y = -(1 / 2 : ℝ) * (if x < y then -1 else 1) := by
  unfold chiralGreenKernel; rfl

/-- Distribution inverse identity: $\int_{\mathbb{R}} (-\frac{1}{2}\mathrm{sgn}(x - y))
f'(x)\,dx = f(y)$ for compactly supported $C^1$ $f$. -/
theorem integral_chiralGreenKernel_mul_deriv {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hsupp : HasCompactSupport f) (y : ℝ) :
    ∫ x : ℝ, chiralGreenKernel x y * deriv f x = f y := by
  have hint : Integrable (fun x ↦ chiralGreenKernel x y * deriv f x) volume :=
    ((hf.continuous_deriv (by simp)).integrable_of_hasCompactSupport hsupp.deriv).bdd_mul
      (by simp only [chiralGreenKernel_def]; exact (measurable_const.mul (Measurable.ite
        (measurableSet_lt measurable_id measurable_const) measurable_const
        measurable_const)).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ show ‖chiralGreenKernel x y‖ ≤ (1 / 2 : ℝ) by
        rw [chiralGreenKernel_def]; split_ifs <;> norm_num)
  rw [← intervalIntegral.integral_Iic_add_Ioi (b := y) hint.integrableOn hint.integrableOn]
  have hne : ∀ᵐ x ∂volume.restrict (Iic y), x ≠ y := by
    rw [ae_iff]; exact measure_mono_null (fun x hx ↦ by simpa using hx : {x : ℝ | ¬x ≠ y} ⊆ {y})
      (by simp)
  have hL : (fun x ↦ chiralGreenKernel x y * deriv f x) =ᵐ[volume.restrict (Iic y)]
      fun x ↦ (1 / 2 : ℝ) * deriv f x := by
    filter_upwards [ae_restrict_mem measurableSet_Iic, hne] with x hx hne'
    simp [chiralGreenKernel_def, lt_of_le_of_ne hx hne']
  have hR : (fun x ↦ chiralGreenKernel x y * deriv f x) =ᵐ[volume.restrict (Ioi y)]
      fun x ↦ -(1 / 2 : ℝ) * deriv f x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    simp [chiralGreenKernel_def, not_lt.mpr (le_of_lt hx)]
  rw [integral_congr_ae hL, integral_congr_ae hR, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul, hsupp.integral_Iic_deriv_eq hf y,
    hsupp.integral_Ioi_deriv_eq hf y]; ring

/-! ### 3. Finite-Volume $S^1$ Mode Expansion, Fock Space & Casimir Energy -/

/-- Exact orthogonality integral $\int_0^{2\pi} e^{i m \theta}\, d\theta = 2\pi \delta_{m,0}$. -/
theorem integral_cexp_int_mul (m : ℤ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (m : ℂ) * θ)) =
      if m = 0 then (2 * Real.pi : ℂ) else 0 := by
  by_cases hm : m = 0
  · subst hm; simp [Complex.real_smul]
  · simp only [hm, ↓reduceIte]
    rw [show (fun θ : ℝ ↦ Complex.exp (Complex.I * (m : ℂ) * θ)) =
        fun θ : ℝ ↦ Complex.exp ((Complex.I * (m : ℂ)) * θ) from rfl,
      integral_exp_mul_complex (mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hm)),
      show Complex.exp (Complex.I * (m : ℂ) * (2 * Real.pi : ℝ)) = 1 from by
        convert Complex.exp_int_mul_two_pi_mul_I m using 2; push_cast; ring]; simp

/-- Finite Fourier oscillatory combination $\sum_{n=0}^{M-1} (u_n e^{i(n+1)\theta} +
v_n e^{-i(n+1)\theta})$. -/
noncomputable def fourierOsc (M : ℕ) (u v : Fin M → ℂ) (θ : ℝ) : ℂ :=
  ∑ n : Fin M, (u n * Complex.exp (Complex.I * (((n : ℕ) + 1 : ℕ) : ℂ) * θ) +
    v n * Complex.exp (-Complex.I * (((n : ℕ) + 1 : ℕ) : ℂ) * θ))
theorem fourierOsc_def (M : ℕ) (u v : Fin M → ℂ) (θ : ℝ) :
    fourierOsc M u v θ = ∑ n : Fin M,
      (u n * Complex.exp (Complex.I * (((n : ℕ) + 1 : ℕ) : ℂ) * θ) +
        v n * Complex.exp (-Complex.I * (((n : ℕ) + 1 : ℕ) : ℂ) * θ)) := by unfold fourierOsc; rfl
lemma fourierOsc_continuous (M : ℕ) (u v : Fin M → ℂ) : Continuous (fourierOsc M u v) := by
  change Continuous fun θ ↦ fourierOsc M u v θ; simp only [fourierOsc_def]; fun_prop

private lemma hasDerivAt_fourierOsc (M : ℕ) (u v : Fin M → ℂ) (θ : ℝ) :
    HasDerivAt (fourierOsc M u v) (fourierOsc M
      (fun n ↦ Complex.I * (((n : ℕ) + 1 : ℕ) : ℂ) * u n)
      (fun n ↦ -Complex.I * (((n : ℕ) + 1 : ℕ) : ℂ) * v n) θ) θ := by
  have hid : HasDerivAt (fun φ : ℝ ↦ (φ : ℂ)) 1 θ := (hasDerivAt_id θ).ofReal_comp
  rw [show fourierOsc M u v = _ from funext (fourierOsc_def M u v)]; simp only [fourierOsc_def]
  refine HasDerivAt.fun_sum fun n _ ↦ ?_
  have h1 := (by simpa using hid.const_mul (Complex.I * (((n : ℕ) + 1 : ℕ) : ℂ)) :
    HasDerivAt (fun φ : ℝ ↦ Complex.I * (((n : ℕ) + 1 : ℕ) : ℂ) * φ) _ θ).cexp.const_mul (u n)
  have h2 := (by simpa using hid.const_mul (-Complex.I * (((n : ℕ) + 1 : ℕ) : ℂ)) :
    HasDerivAt (fun φ : ℝ ↦ -Complex.I * (((n : ℕ) + 1 : ℕ) : ℂ) * φ) _ θ).cexp.const_mul (v n)
  exact (h1.fun_add h2).congr_deriv (by push_cast; ring)

/-- Truncated finite-volume Fourier mode expansion (with $M$ positive modes). -/
noncomputable def modeField (M : ℕ) (x p : ℝ) (a adag : Fin M → ℂ) (θ : ℝ) : ℂ :=
  (x : ℂ) / Real.pi + (p : ℂ) * θ + ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
    fourierOsc M (fun n ↦ ((Real.sqrt ((n : ℕ) + 1))⁻¹ : ℂ) * a n)
      (fun n ↦ ((Real.sqrt ((n : ℕ) + 1))⁻¹ : ℂ) * adag n) θ
theorem modeField_def (M : ℕ) (x p : ℝ) (a adag : Fin M → ℂ) (θ : ℝ) :
    modeField M x p a adag θ = (x : ℂ) / Real.pi + (p : ℂ) * θ +
      ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
        fourierOsc M (fun n ↦ ((Real.sqrt ((n : ℕ) + 1))⁻¹ : ℂ) * a n)
          (fun n ↦ ((Real.sqrt ((n : ℕ) + 1))⁻¹ : ℂ) * adag n) θ := by unfold modeField; rfl

/-- Spatial derivative $\partial_\theta \phi(t, \theta)$ of the truncated mode expansion. -/
noncomputable def modeFieldThetaDeriv (M : ℕ) (p : ℝ) (a adag : Fin M → ℂ) (θ : ℝ) : ℂ :=
  (p : ℂ) + ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * fourierOsc M
    (fun n ↦ ((Real.sqrt ((n : ℕ) + 1))⁻¹ : ℂ) * (Complex.I * (((n : ℕ) + 1 : ℕ) : ℂ) * a n))
    (fun n ↦ -((Real.sqrt ((n : ℕ) + 1))⁻¹ : ℂ) * (Complex.I * (((n : ℕ) + 1 : ℕ) : ℂ) * adag n))
    θ
theorem modeFieldThetaDeriv_def (M : ℕ) (p : ℝ) (a adag : Fin M → ℂ) (θ : ℝ) :
    modeFieldThetaDeriv M p a adag θ = (p : ℂ) + ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
      fourierOsc M
        (fun n ↦ ((Real.sqrt ((n : ℕ) + 1))⁻¹ : ℂ) * (Complex.I * (((n : ℕ) + 1 : ℕ) : ℂ) * a n))
        (fun n ↦ -((Real.sqrt ((n : ℕ) + 1))⁻¹ : ℂ) *
          (Complex.I * (((n : ℕ) + 1 : ℕ) : ℂ) * adag n)) θ := by unfold modeFieldThetaDeriv; rfl

/-- Time derivative $\partial_t \phi(t, \theta)$ for constant quantized momentum $p$. -/
noncomputable def modeFieldTimeDeriv (M : ℕ) (xdot : ℝ) (adot adotDag : Fin M → ℂ) (θ : ℝ) : ℂ :=
  (xdot : ℂ) / Real.pi + ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
    fourierOsc M (fun n ↦ ((Real.sqrt ((n : ℕ) + 1))⁻¹ : ℂ) * adot n)
      (fun n ↦ ((Real.sqrt ((n : ℕ) + 1))⁻¹ : ℂ) * adotDag n) θ
theorem modeFieldTimeDeriv_def (M : ℕ) (xdot : ℝ) (adot adotDag : Fin M → ℂ) (θ : ℝ) :
    modeFieldTimeDeriv M xdot adot adotDag θ = (xdot : ℂ) / Real.pi +
      ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
        fourierOsc M (fun n ↦ ((Real.sqrt ((n : ℕ) + 1))⁻¹ : ℂ) * adot n)
          (fun n ↦ ((Real.sqrt ((n : ℕ) + 1))⁻¹ : ℂ) * adotDag n) θ := by
  unfold modeFieldTimeDeriv; rfl

lemma hasDerivAt_modeField_theta (M : ℕ) (x p : ℝ) (a adag : Fin M → ℂ) (θ : ℝ) :
    HasDerivAt (fun φ ↦ modeField M x p a adag φ) (modeFieldThetaDeriv M p a adag θ) θ := by
  have hlin : HasDerivAt (fun φ : ℝ ↦ (x : ℂ) / Real.pi + (p : ℂ) * φ) (p : ℂ) θ :=
    ((hasDerivAt_const θ _).fun_add
      (by simpa using (hasDerivAt_id θ).ofReal_comp.const_mul (p : ℂ))).congr_deriv (by ring)
  have hosc := (hasDerivAt_fourierOsc M (fun n ↦ ((Real.sqrt ((n : ℕ) + 1))⁻¹ : ℂ) * a n)
    (fun n ↦ ((Real.sqrt ((n : ℕ) + 1))⁻¹ : ℂ) * adag n) θ).const_mul
      ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ)
  rw [show (fun φ ↦ modeField M x p a adag φ) = _ from funext (modeField_def M x p a adag)]
  refine (hlin.fun_add hosc).congr_deriv ?_
  simp only [modeFieldThetaDeriv_def, fourierOsc_def, Finset.mul_sum]; congr 1
  exact Finset.sum_congr rfl fun n _ ↦ by ring

lemma hasDerivAt_modeField_time (M : ℕ) (p0 : ℝ) (θ : ℝ) {x : ℝ → ℝ} {xdot : ℝ}
    {a adag : ℝ → Fin M → ℂ} {adot adotDag : Fin M → ℂ} {t : ℝ} (hx : HasDerivAt x xdot t)
    (ha : ∀ n : Fin M, HasDerivAt (fun s ↦ a s n) (adot n) t)
    (hadag : ∀ n : Fin M, HasDerivAt (fun s ↦ adag s n) (adotDag n) t) :
    HasDerivAt (fun s ↦ modeField M (x s) p0 (a s) (adag s) θ)
      (modeFieldTimeDeriv M xdot adot adotDag θ) t := by
  have hx' : HasDerivAt (fun s : ℝ ↦ (x s : ℂ) / Real.pi + (p0 : ℂ) * θ)
      ((xdot : ℂ) / Real.pi) t := ((hx.ofReal_comp.div_const (Real.pi : ℂ)).fun_add
      (hasDerivAt_const t ((p0 : ℂ) * θ))).congr_deriv (by ring)
  simp only [modeField_def, modeFieldTimeDeriv_def, fourierOsc_def]
  exact hx'.fun_add ((HasDerivAt.fun_sum fun n _ ↦ (((ha n).const_mul _).mul_const _).fun_add
    (((hadag n).const_mul _).mul_const _)).const_mul ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ))

private lemma ii_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ} (hf : ∀ i ∈ s, Continuous (f i)) :
    (∫ x in (0 : ℝ)..(2 * Real.pi), ∑ i ∈ s, f i x) =
      ∑ i ∈ s, ∫ x in (0 : ℝ)..(2 * Real.pi), f i x := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hks ih =>
    have hs (i) (hi : i ∈ s) := hf i (Finset.mem_insert_of_mem hi)
    have hsum : IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) volume 0 (2 * Real.pi) := by
      rw [show (fun x ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, f i from by ext x; simp]
      exact IntervalIntegrable.sum s fun i hi ↦ (hs i hi).intervalIntegrable _ _
    simp only [Finset.sum_insert hks]
    rw [intervalIntegral.integral_add ((hf k (Finset.mem_insert_self k s)).intervalIntegrable _ _)
      hsum, ih hs]

private lemma ii_cexp_term (c : ℂ) (s₁ s₂ : ℤ) (a b : ℕ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), c * (Complex.exp ((s₁ : ℂ) * Complex.I * (a : ℂ) * θ) *
      Complex.exp ((s₂ : ℂ) * Complex.I * (b : ℂ) * θ))) =
      if s₁ * (a : ℤ) + s₂ * (b : ℤ) = 0 then (2 * Real.pi : ℂ) * c else 0 := by
  rw [intervalIntegral.integral_const_mul,
    show (fun θ : ℝ ↦ Complex.exp ((s₁ : ℂ) * Complex.I * (a : ℂ) * θ) *
      Complex.exp ((s₂ : ℂ) * Complex.I * (b : ℂ) * θ)) =
      fun θ : ℝ ↦ Complex.exp (Complex.I * ((s₁ * (a : ℤ) + s₂ * (b : ℤ) : ℤ) : ℂ) * θ) from by
    ext θ; rw [← Complex.exp_add]; congr 1; push_cast; ring, integral_cexp_int_mul]
  split_ifs <;> simp [mul_comm]

private lemma ii_add_c {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), f θ + g θ) = (∫ θ in (0 : ℝ)..(2 * Real.pi), f θ) +
      ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ :=
  intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)
private lemma ii_sub_c {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), f θ - g θ) = (∫ θ in (0 : ℝ)..(2 * Real.pi), f θ) -
      ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ :=
  intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)

/-- Mean zero of a finite Fourier oscillatory sum over $[0, 2\pi]$. -/
theorem intervalIntegral_fourierOsc (M : ℕ) (u v : Fin M → ℂ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), fourierOsc M u v θ) = 0 := by
  simp only [fourierOsc_def]; rw [ii_sum _ fun n _ ↦ by fun_prop]
  refine Finset.sum_eq_zero fun n _ ↦ ?_
  have hP := ii_cexp_term (u n) 1 0 ((n : ℕ) + 1) 0
  have hM := ii_cexp_term (v n) (-1) 0 ((n : ℕ) + 1) 0
  rw [ite_eq_right_iff.mpr (by omega)] at hP hM
  rw [ii_add_c (by fun_prop) (by fun_prop)]; simpa using congrArg₂ (· + ·) hP hM

private lemma ii_fourier_pair {M : ℕ} (u₁ v₁ u₂ v₂ : ℂ) (n m : Fin M) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
      (u₁ * Complex.exp ((1 : ℤ) * Complex.I * (((n : ℕ) + 1 : ℕ) : ℂ) * θ) +
        v₁ * Complex.exp ((-1 : ℤ) * Complex.I * (((n : ℕ) + 1 : ℕ) : ℂ) * θ)) *
      (u₂ * Complex.exp ((1 : ℤ) * Complex.I * (((m : ℕ) + 1 : ℕ) : ℂ) * θ) +
        v₂ * Complex.exp ((-1 : ℤ) * Complex.I * (((m : ℕ) + 1 : ℕ) : ℂ) * θ))) =
      if n = m then (2 * Real.pi : ℂ) * (u₁ * v₂ + v₁ * u₂) else 0 := by
  let e (s : ℤ) (k : Fin M) (θ : ℝ) :=
    Complex.exp (s * Complex.I * (((k : ℕ) + 1 : ℕ) : ℂ) * θ)
  have he (s : ℤ) (k : Fin M) : Continuous (e s k) := by dsimp [e]; fun_prop
  rw [show (fun θ ↦ (u₁ * e 1 n θ + v₁ * e (-1) n θ) * (u₂ * e 1 m θ + v₂ * e (-1) m θ)) =
      fun θ ↦ u₁ * u₂ * (e 1 n θ * e 1 m θ) + u₁ * v₂ * (e 1 n θ * e (-1) m θ) +
        v₁ * u₂ * (e (-1) n θ * e 1 m θ) + v₁ * v₂ * (e (-1) n θ * e (-1) m θ) from by
      ext θ; simp only [e, Int.cast_one, Int.cast_neg]; ring,
    ii_add_c, ii_add_c, ii_add_c,
    ii_cexp_term (u₁ * u₂) 1 1 ((n : ℕ) + 1) ((m : ℕ) + 1),
    ii_cexp_term (u₁ * v₂) 1 (-1) ((n : ℕ) + 1) ((m : ℕ) + 1),
    ii_cexp_term (v₁ * u₂) (-1) 1 ((n : ℕ) + 1) ((m : ℕ) + 1),
    ii_cexp_term (v₁ * v₂) (-1) (-1) ((n : ℕ) + 1) ((m : ℕ) + 1),
    ite_eq_right_iff.mpr (by omega :
      (1 : ℤ) * (((n : ℕ) + 1 : ℕ) : ℤ) + 1 * (((m : ℕ) + 1 : ℕ) : ℤ) = 0 → _),
    ite_eq_right_iff.mpr (by omega :
      (-1 : ℤ) * (((n : ℕ) + 1 : ℕ) : ℤ) + (-1) * (((m : ℕ) + 1 : ℕ) : ℤ) = 0 → _)]
  · by_cases hnm : n = m
    · subst hnm; rw [ite_eq_left_iff.mpr (fun _ ↦ by omega),
        ite_eq_left_iff.mpr (fun _ ↦ by omega)]; simp; ring
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (Fin.ext (by omega)) hnm),
        ite_eq_right_iff.mpr (fun h ↦ absurd (Fin.ext (by omega)) hnm),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hnm)]; ring
  all_goals fun_prop

/-- Orthogonality inner product of two finite Fourier oscillatory sums over $[0, 2\pi]$. -/
theorem intervalIntegral_fourierOsc_mul (M : ℕ) (u₁ v₁ u₂ v₂ : Fin M → ℂ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), fourierOsc M u₁ v₁ θ * fourierOsc M u₂ v₂ θ) =
      (2 * Real.pi : ℂ) * ∑ n : Fin M, (u₁ n * v₂ n + v₁ n * u₂ n) := by
  let f (u v : Fin M → ℂ) (n : Fin M) (θ : ℝ) :=
    u n * Complex.exp ((1 : ℤ) * Complex.I * (((n : ℕ) + 1 : ℕ) : ℂ) * θ) +
      v n * Complex.exp ((-1 : ℤ) * Complex.I * (((n : ℕ) + 1 : ℕ) : ℂ) * θ)
  rw [show (fun θ ↦ fourierOsc M u₁ v₁ θ * fourierOsc M u₂ v₂ θ) =
      fun θ ↦ ∑ n : Fin M, ∑ m : Fin M, f u₁ v₁ n θ * f u₂ v₂ m θ from by
    ext θ; simp only [fourierOsc_def, f, Int.cast_one, Int.cast_neg, one_mul, neg_mul]
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun n _ ↦ Finset.mul_sum _ _ _,
    ii_sum _ fun n _ ↦ by dsimp [f]; fun_prop, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [ii_sum _ fun m _ ↦ by dsimp [f]; fun_prop]; simp only [f, ii_fourier_pair]; simp

private lemma fourierOsc_const_mul (M : ℕ) (c : ℂ) (u v : Fin M → ℂ) (θ : ℝ) :
    c * fourierOsc M u v θ = fourierOsc M (fun n ↦ c * u n) (fun n ↦ c * v n) θ := by
  simp only [fourierOsc_def, Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ ↦ by ring
private lemma inv_sqrt_sq_mul {k : ℝ} (hk : 0 < k) :
    ((Real.sqrt k)⁻¹ : ℂ) * ((Real.sqrt k)⁻¹ : ℂ) * (k : ℂ) = 1 :=
  mod_cast (show (Real.sqrt k)⁻¹ * (Real.sqrt k)⁻¹ * k = 1 by
    rw [← mul_inv, Real.mul_self_sqrt hk.le, inv_mul_cancel₀ hk.ne'])

/-- Exact Fourier mode integral for the cylinder chiral boson Lagrangian
$L = \int_0^{2\pi} \frac{1}{2}(\phi'\dot{\phi} - \phi'^2)\,d\theta$. -/
theorem intervalIntegral_chiralLagrangian (M : ℕ) (xdot p : ℝ)
    (a adag adot adotDag : Fin M → ℂ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
      (modeFieldThetaDeriv M p a adag θ * modeFieldTimeDeriv M xdot adot adotDag θ -
        modeFieldThetaDeriv M p a adag θ ^ 2) / 2) =
      (p : ℂ) * xdot - Real.pi * (p : ℂ) ^ 2 +
        (Complex.I / 2) * ∑ n : Fin M, (adotDag n * a n - adot n * adag n) -
        (1 / 2 : ℂ) * ∑ n : Fin M, (((n : ℕ) + 1 : ℕ) : ℂ) * (a n * adag n + adag n * a n) := by
  let cPi : ℂ := ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ)
  let r (n : Fin M) : ℂ := ((Real.sqrt ((n : ℕ) + 1))⁻¹ : ℂ)
  let uP (n : Fin M) := cPi * (r n * (Complex.I * (((n : ℕ) + 1 : ℕ) : ℂ) * a n))
  let vP (n : Fin M) := cPi * (-r n * (Complex.I * (((n : ℕ) + 1 : ℕ) : ℂ) * adag n))
  let uD (n : Fin M) := cPi * (r n * adot n); let vD (n : Fin M) := cPi * (r n * adotDag n)
  have hcD := fourierOsc_continuous M uD vD; have hcP := fourierOsc_continuous M uP vP
  rw [show (fun θ ↦ (modeFieldThetaDeriv M p a adag θ * modeFieldTimeDeriv M xdot adot adotDag θ -
        modeFieldThetaDeriv M p a adag θ ^ 2) / 2) = fun θ ↦ (1 / 2 : ℂ) *
      (((p : ℂ) * ((xdot : ℂ) / Real.pi) - (p : ℂ) ^ 2) + (p : ℂ) * fourierOsc M uD vD θ +
        (((xdot : ℂ) / Real.pi) - 2 * (p : ℂ)) * fourierOsc M uP vP θ +
        fourierOsc M uP vP θ * fourierOsc M uD vD θ -
        fourierOsc M uP vP θ * fourierOsc M uP vP θ) from by
      ext θ; rw [modeFieldThetaDeriv_def, modeFieldTimeDeriv_def, fourierOsc_const_mul,
        fourierOsc_const_mul]; ring,
    intervalIntegral.integral_const_mul, ii_sub_c, ii_add_c, ii_add_c, ii_add_c,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral_fourierOsc,
    intervalIntegral_fourierOsc, intervalIntegral_fourierOsc_mul, intervalIntegral_fourierOsc_mul]
  · have hcPi_sq : cPi * cPi * (2 * Real.pi : ℂ) = 1 := by
      dsimp [cPi]; simpa using inv_sqrt_sq_mul (by positivity : (0 : ℝ) < 2 * Real.pi)
    have hr_sq (n : Fin M) : r n * r n * (((n : ℕ) + 1 : ℕ) : ℂ) = 1 := by
      dsimp [r]; exact_mod_cast inv_sqrt_sq_mul (by positivity : (0 : ℝ) < ((n : ℕ) + 1 : ℕ))
    rw [show (2 * Real.pi : ℂ) * ∑ n : Fin M, (uP n * vD n + vP n * uD n) =
        Complex.I * ∑ n : Fin M, (adotDag n * a n - adot n * adag n) from by
        rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [show (2 * Real.pi : ℂ) * (uP n * vD n + vP n * uD n) = (cPi * cPi * (2 * Real.pi : ℂ))
          * (r n * r n * (((n : ℕ) + 1 : ℕ) : ℂ)) * (Complex.I * (adotDag n * a n -
          adot n * adag n)) from by dsimp [uP, vP, uD, vD]; ring,
          hcPi_sq, hr_sq, one_mul, one_mul],
      show (2 * Real.pi : ℂ) * ∑ n : Fin M, (uP n * vP n + vP n * uP n) =
        ∑ n : Fin M, (((n : ℕ) + 1 : ℕ) : ℂ) * (a n * adag n + adag n * a n) from by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [show (2 * Real.pi : ℂ) * (uP n * vP n + vP n * uP n) = (cPi * cPi * (2 * Real.pi : ℂ))
          * (r n * r n * (((n : ℕ) + 1 : ℕ) : ℂ)) * (-(Complex.I * Complex.I)) *
          (((n : ℕ) + 1 : ℕ) : ℂ) * (a n * adag n + adag n * a n) from by dsimp [uP, vP]; ring,
          hcPi_sq, hr_sq, Complex.I_mul_I]; ring,
      show ((2 * Real.pi - 0 : ℝ) • ((p : ℂ) * ((xdot : ℂ) / Real.pi) - (p : ℂ) ^ 2)) =
        2 * (p : ℂ) * xdot - 2 * Real.pi * (p : ℂ) ^ 2 from by
        have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        rw [sub_zero, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_ofNat]
        field_simp [hpi]]
    simp only [mul_zero, add_zero]; ring
  all_goals fun_prop

/-- Canonical Fock annihilation operator $a_k = \partial/\partial X_k$ on `MvPolynomial ι ℂ`. -/
noncomputable def fockAnnih {ι : Type*} (k : ι) : Module.End ℂ (MvPolynomial ι ℂ) :=
  (MvPolynomial.pderiv k).toLinearMap
theorem fockAnnih_def {ι : Type*} (k : ι) :
    fockAnnih k = (MvPolynomial.pderiv k).toLinearMap := by unfold fockAnnih; rfl
@[simp] theorem fockAnnih_apply {ι : Type*} (k : ι) (f : MvPolynomial ι ℂ) :
    fockAnnih k f = MvPolynomial.pderiv k f := by unfold fockAnnih; rfl
/-- Canonical Fock creation operator $a_k^\dagger = X_k \cdot (-)$ on `MvPolynomial ι ℂ`. -/
noncomputable def fockCreate {ι : Type*} (k : ι) : Module.End ℂ (MvPolynomial ι ℂ) :=
  LinearMap.mulLeft ℂ (MvPolynomial.X k)
theorem fockCreate_def {ι : Type*} (k : ι) :
    fockCreate k = LinearMap.mulLeft ℂ (MvPolynomial.X k) := by unfold fockCreate; rfl
@[simp] theorem fockCreate_apply {ι : Type*} (k : ι) (f : MvPolynomial ι ℂ) :
    fockCreate k f = MvPolynomial.X k * f := by unfold fockCreate; rfl
/-- Fock number operator $N_k = a_k^\dagger a_k$ on `MvPolynomial ι ℂ`. -/
noncomputable def fockNumber {ι : Type*} (k : ι) : Module.End ℂ (MvPolynomial ι ℂ) :=
  fockCreate k * fockAnnih k
theorem fockNumber_def {ι : Type*} (k : ι) :
    fockNumber k = fockCreate k * fockAnnih k := by unfold fockNumber; rfl
@[simp] theorem fockNumber_monomial {ι : Type*} (k : ι) (f : ι →₀ ℕ) (c : ℂ) :
    fockNumber k (MvPolynomial.monomial f c) = (f k : ℂ) • MvPolynomial.monomial f c := by
  rw [fockNumber_def]; change fockCreate k (fockAnnih k (MvPolynomial.monomial f c)) = _
  rw [fockCreate_apply, fockAnnih_apply, MvPolynomial.X_mul_pderiv_monomial,
    ← Nat.cast_smul_eq_nsmul ℂ]

/-- Canonical ladder commutation relation $[a_n, a_m^\dagger] = \delta_{n,m}$. -/
theorem fockAnnih_comm_fockCreate {ι : Type*} [DecidableEq ι] (n m : ι) :
    fockAnnih n * fockCreate m - fockCreate m * fockAnnih n =
      if n = m then (1 : Module.End ℂ (MvPolynomial ι ℂ)) else 0 := by
  apply LinearMap.ext; intro f; simp only [LinearMap.sub_apply]
  change fockAnnih n (fockCreate m f) - fockCreate m (fockAnnih n f) = _
  simp only [fockAnnih_apply, fockCreate_apply, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X]
  by_cases hnm : n = m <;> simp [hnm]
/-- Vanishing commutator $[a_n, a_m] = 0$. -/
theorem fockAnnih_comm_fockAnnih {ι : Type*} (n m : ι) :
    fockAnnih n * fockAnnih m - fockAnnih m * fockAnnih n = 0 := by
  apply LinearMap.ext; intro f; simp only [LinearMap.sub_apply, LinearMap.zero_apply, sub_eq_zero]
  change fockAnnih n (fockAnnih m f) = fockAnnih m (fockAnnih n f)
  simp only [fockAnnih_apply]; classical
  refine MvPolynomial.induction_on' f (fun s a ↦ ?_) (fun p q hp hq ↦ by simp [hp, hq])
  simp only [MvPolynomial.pderiv_monomial]; by_cases hnm : n = m; · subst hnm; rfl
  rw [show s - Finsupp.single m 1 - Finsupp.single n 1 = s - Finsupp.single n 1 -
    Finsupp.single m 1 from by ext k; simp; omega]; simp [hnm, Ne.symm hnm, mul_right_comm]
/-- Vanishing commutator $[a_n^\dagger, a_m^\dagger] = 0$. -/
theorem fockCreate_comm_fockCreate {ι : Type*} (n m : ι) :
    fockCreate n * fockCreate m - fockCreate m * fockCreate n = 0 := by
  apply LinearMap.ext; intro f
  change fockCreate n (fockCreate m f) - fockCreate m (fockCreate n f) = 0
  simp only [fockCreate_apply]; ring

/-- Unified integer-indexed chiral mode operator $a_n$ with $a_{-n} = a_n^\dagger$ ($n > 0$). -/
noncomputable def modeOp (n : ℤ) : Module.End ℂ (MvPolynomial ℕ ℂ) :=
  if 0 < n then fockAnnih n.natAbs else if n < 0 then fockCreate n.natAbs else 0
theorem modeOp_def (n : ℤ) : modeOp n =
    if 0 < n then fockAnnih n.natAbs else if n < 0 then fockCreate n.natAbs else 0 := by
  unfold modeOp; rfl
/-- Mode commutator $[a_n, a_m] = \mathrm{sgn}(n)\delta_{n,-m}$. -/
theorem modeOp_comm (n m : ℤ) :
    modeOp n * modeOp m - modeOp m * modeOp n =
      (Int.sign n : ℂ) • (if n = -m then (1 : Module.End ℂ (MvPolynomial ℕ ℂ)) else 0) := by
  by_cases hn0 : n = 0; · subst hn0; simp [modeOp_def]
  by_cases hm0 : m = 0; · subst hm0; simp [modeOp_def, hn0]
  rcases lt_or_gt_of_ne hn0 with hn | hn <;> rcases lt_or_gt_of_ne hm0 with hm | hm
  · simp [modeOp_def, not_lt.mpr hn.le, hn, hm, show n ≠ -m by omega, not_lt.mpr hm.le,
      fockCreate_comm_fockCreate]
  · have hiff : (m.natAbs = n.natAbs) ↔ (n = -m) := by omega
    simp only [modeOp_def, not_lt.mpr hn.le, ↓reduceIte, hn, hm, Int.sign_eq_neg_one_of_neg hn,
      Int.cast_neg, Int.cast_one]
    rw [show fockCreate n.natAbs * fockAnnih m.natAbs - fockAnnih m.natAbs * fockCreate n.natAbs =
        -(fockAnnih m.natAbs * fockCreate n.natAbs - fockCreate n.natAbs * fockAnnih m.natAbs)
        from by abel, fockAnnih_comm_fockCreate, ← neg_one_smul ℂ]
    congr 1; by_cases heq : n = -m <;> simp [heq, mt hiff.mp]
  · have hiff : (n.natAbs = m.natAbs) ↔ (n = -m) := by omega
    simp only [modeOp_def, hn, ↓reduceIte, not_lt.mpr hm.le, hm, Int.sign_eq_one_of_pos hn,
      Int.cast_one, one_smul, fockAnnih_comm_fockCreate]
    by_cases heq : n = -m <;> simp [heq, mt hiff.mp]
  · simp [modeOp_def, hn, hm, show n ≠ -m by omega, fockAnnih_comm_fockAnnih]

/-- Combined Fock and zero-mode space for $N$ chiral and $\overbar{N}$ anti-chiral bosons. -/
abbrev MultiBosonFock (N NBar : ℕ) : Type :=
  MvPolynomial ((Fin N ⊕ Fin NBar) ⊕ ((Fin N ⊕ Fin NBar) × ℕ)) ℂ
/-- Chiral zero-mode position operator $x_i$ on `MultiBosonFock`. -/
noncomputable abbrev multiChiralX {N NBar : ℕ} (i : Fin N) :
    Module.End ℂ (MultiBosonFock N NBar) := fockCreate (Sum.inl (Sum.inl i))
/-- Chiral zero-mode momentum operator $p_i$ on `MultiBosonFock`. -/
noncomputable abbrev multiChiralP {N NBar : ℕ} (i : Fin N) :
    Module.End ℂ (MultiBosonFock N NBar) := (-Complex.I) • fockAnnih (Sum.inl (Sum.inl i))
/-- Anti-chiral zero-mode position operator $\overbar{x}_{\overline{i}}$ on `MultiBosonFock`. -/
noncomputable abbrev multiAntiChiralX {N NBar : ℕ} (ibar : Fin NBar) :
    Module.End ℂ (MultiBosonFock N NBar) := fockCreate (Sum.inl (Sum.inr ibar))
/-- Anti-chiral zero-mode momentum operator $\overbar{p}_{\overline{i}}$ on `MultiBosonFock`. -/
noncomputable abbrev multiAntiChiralP {N NBar : ℕ} (ibar : Fin NBar) :
    Module.End ℂ (MultiBosonFock N NBar) := (-Complex.I) • fockAnnih (Sum.inl (Sum.inr ibar))
/-- Chiral annihilation mode operator $a_{i,n}$ on `MultiBosonFock`. -/
noncomputable abbrev multiChiralA {N NBar : ℕ} (i : Fin N) (n : ℕ) :
    Module.End ℂ (MultiBosonFock N NBar) := fockAnnih (Sum.inr (Sum.inl i, n))
/-- Chiral creation mode operator $a_{i,n}^\dagger$ on `MultiBosonFock`. -/
noncomputable abbrev multiChiralADag {N NBar : ℕ} (i : Fin N) (n : ℕ) :
    Module.End ℂ (MultiBosonFock N NBar) := fockCreate (Sum.inr (Sum.inl i, n))
/-- Anti-chiral annihilation mode operator $b_{\overline{i},n}$ on `MultiBosonFock`. -/
noncomputable abbrev multiAntiChiralB {N NBar : ℕ} (ibar : Fin NBar) (n : ℕ) :
    Module.End ℂ (MultiBosonFock N NBar) := fockAnnih (Sum.inr (Sum.inr ibar, n))
/-- Anti-chiral creation mode operator $b_{\overline{i},n}^\dagger$ on `MultiBosonFock`. -/
noncomputable abbrev multiAntiChiralBDag {N NBar : ℕ} (ibar : Fin NBar) (n : ℕ) :
    Module.End ℂ (MultiBosonFock N NBar) := fockCreate (Sum.inr (Sum.inr ibar, n))

private lemma fock_x_comm_negI_p {ι : Type*} [DecidableEq ι] (i j : ι) :
    fockCreate i * ((-Complex.I) • fockAnnih j) - ((-Complex.I) • fockAnnih j) * fockCreate i =
      Complex.I • (if i = j then (1 : Module.End ℂ (MvPolynomial ι ℂ)) else 0) := by
  apply LinearMap.ext; intro p; simp only [LinearMap.sub_apply, LinearMap.smul_apply]
  change fockCreate i ((-Complex.I) • fockAnnih j p) - (-Complex.I) • fockAnnih j
    (fockCreate i p) = _; simp only [fockCreate_apply, fockAnnih_apply, MvPolynomial.pderiv_mul,
    MvPolynomial.pderiv_X, mul_smul_comm]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte, Pi.single_eq_same, one_mul, one_apply_eq_self]; module
  · simp [hij]

theorem multiChiralX_comm_P {N NBar : ℕ} (i j : Fin N) :
    multiChiralX (NBar := NBar) i * multiChiralP j -
      multiChiralP j * multiChiralX (NBar := NBar) i =
      Complex.I • (if i = j then (1 : Module.End ℂ (MultiBosonFock N NBar)) else 0) := by
  simpa using fock_x_comm_negI_p (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inl j))
theorem multiAntiChiralX_comm_P {N NBar : ℕ} (ibar jbar : Fin NBar) :
    multiAntiChiralX (N := N) ibar * multiAntiChiralP jbar -
      multiAntiChiralP jbar * multiAntiChiralX (N := N) ibar =
      Complex.I • (if ibar = jbar then (1 : Module.End ℂ (MultiBosonFock N NBar)) else 0) := by
  simpa using fock_x_comm_negI_p (Sum.inl (Sum.inr ibar)) (Sum.inl (Sum.inr jbar))
theorem multiChiralA_comm_ADag {N NBar : ℕ} (i j : Fin N) (n m : ℕ) :
    multiChiralA (NBar := NBar) i n * multiChiralADag j m -
      multiChiralADag j m * multiChiralA (NBar := NBar) i n =
      if i = j ∧ n = m then (1 : Module.End ℂ (MultiBosonFock N NBar)) else 0 := by
  rw [multiChiralA, multiChiralADag, fockAnnih_comm_fockCreate]; simp
theorem multiAntiChiralB_comm_BDag {N NBar : ℕ} (ibar jbar : Fin NBar) (n m : ℕ) :
    multiAntiChiralB (N := N) ibar n * multiAntiChiralBDag jbar m -
      multiAntiChiralBDag jbar m * multiAntiChiralB (N := N) ibar n =
      if ibar = jbar ∧ n = m then (1 : Module.End ℂ (MultiBosonFock N NBar)) else 0 := by
  rw [multiAntiChiralB, multiAntiChiralBDag, fockAnnih_comm_fockCreate]; simp
theorem multiChiralA_comm_antiChiralBDag {N NBar : ℕ} (i : Fin N) (jbar : Fin NBar) (n m : ℕ) :
    multiChiralA (NBar := NBar) i n * multiAntiChiralBDag (N := N) jbar m -
      multiAntiChiralBDag (N := N) jbar m * multiChiralA (NBar := NBar) i n = 0 := by
  simp [fockAnnih_comm_fockCreate]
theorem multiBosonFock_nontrivial (N NBar : ℕ) :
    (1 : Module.End ℂ (MultiBosonFock N NBar)) ≠ 0 := fun h ↦ by
  have h1 := congrArg (fun T : Module.End ℂ (MultiBosonFock N NBar) ↦ T 1) h; simp at h1

/-- Normal-ordering identity
$\frac{1}{2}(a a^\dagger + a^\dagger a) = a^\dagger a + \frac{1}{2}$. -/
theorem normal_order_ladder {A : Type*} [Ring A] [Algebra ℂ A] {a adag : A}
    (hccr : a * adag - adag * a = 1) :
    (1 / 2 : ℂ) • (a * adag + adag * a) = adag * a + (1 / 2 : ℂ) • 1 := by
  have ha : a * adag = adag * a + 1 := (sub_add_cancel _ _).symm.trans (by rw [hccr, add_comm])
  rw [ha, show adag * a + 1 + adag * a = (2 : ℂ) • (adag * a) + 1 from by rw [two_smul]; abel,
    smul_add, smul_smul]; norm_num
theorem fock_normal_order {ι : Type*} (n : ι) :
    (1 / 2 : ℂ) • (fockAnnih n * fockCreate n + fockCreate n * fockAnnih n) =
      fockCreate n * fockAnnih n + (1 / 2 : ℂ) • 1 := by
  classical exact normal_order_ladder (by simpa using fockAnnih_comm_fockCreate n n)

/-- Value $\zeta(-1) = -1/12$ via `riemannZeta_neg_nat_eq_bernoulli 1`. -/
theorem riemannZeta_neg_one : riemannZeta (-1 : ℂ) = (-1 / 12 : ℂ) := by
  have h := riemannZeta_neg_nat_eq_bernoulli 1
  simp only [Nat.cast_one, pow_one, Nat.reduceAdd, bernoulli_two, Rat.cast_inv,
    Rat.cast_ofNat] at h; rw [h]; norm_num
/-- Zeta-regularized vacuum Casimir energy $\frac{1}{2}\zeta(-1) = -\frac{1}{24}$ per boson. -/
theorem casimir_energy_single_boson : (1 / 2 : ℂ) * riemannZeta (-1 : ℂ) = (-1 / 24 : ℂ) := by
  rw [riemannZeta_neg_one]; norm_num
/-- Total Casimir energy $-\frac{N + \overbar{N}}{24}$ for $N$ chiral and $\overbar{N}$
anti-chiral bosons. -/
theorem casimir_energy_multi_boson (N NBar : ℕ) :
    ((N : ℂ) + (NBar : ℂ)) * ((1 / 2 : ℂ) * riemannZeta (-1 : ℂ)) =
      -(((N : ℂ) + (NBar : ℂ)) / 24) := by rw [casimir_energy_single_boson]; ring

/-- Symplectic $2 \times 2$ matrix $J = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}$. -/
def symplecticJ2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, (1 : ℝ)], ![-1, 0]]
theorem symplecticJ2_def : symplecticJ2 = Matrix.of ![![0, (1 : ℝ)], ![-1, 0]] := by
  unfold symplecticJ2; rfl

/-- Nontrivial representation on $\mathbb{C}[x]$ witnessing Euler–Lagrange CCR satisfiability
and the factor-of-2 discrepancy. -/
theorem firstOrderMech_symplecticJ2_witness :
    ∃ (C CInv : Matrix (Fin 2) (Fin 2) ℝ)
      (q : Fin 2 → Module.End ℂ (MvPolynomial (Fin 1) ℂ)),
      Cᵀ = -C ∧ CInv * C = 1 ∧ C * CInv = 1 ∧
      (∀ j k : Fin 2, q j * q k - q k * q j =
          (Complex.I * (CInv j k : ℂ)) • (1 : Module.End ℂ (MvPolynomial (Fin 1) ℂ))) ∧
      (Complex.I * (CInv 0 1 : ℂ)) • (1 : Module.End ℂ (MvPolynomial (Fin 1) ℂ)) ≠
        (2 * Complex.I * (CInv 0 1 : ℂ)) • (1 : Module.End ℂ (MvPolynomial (Fin 1) ℂ)) := by
  let C := symplecticJ2; let CInv := -symplecticJ2
  let q : Fin 2 → Module.End ℂ (MvPolynomial (Fin 1) ℂ) :=
    ![fockCreate 0, Complex.I • fockAnnih 0]
  refine ⟨C, CInv, q, by ext i j; fin_cases i <;> fin_cases j <;> simp [C, symplecticJ2_def],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [C, CInv, symplecticJ2_def],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [C, CInv, symplecticJ2_def],
    ?_, fun heq ↦ ?_⟩
  · have h01 : q 0 * q 1 - q 1 * q 0 =
        (-Complex.I) • (1 : Module.End ℂ (MvPolynomial (Fin 1) ℂ)) := by
      apply LinearMap.ext; intro p; simp only [LinearMap.sub_apply, LinearMap.smul_apply]
      change fockCreate 0 (Complex.I • fockAnnih 0 p) - Complex.I • fockAnnih 0
        (fockCreate 0 p) = _
      simp only [fockCreate_apply, fockAnnih_apply, MvPolynomial.pderiv_mul,
        MvPolynomial.pderiv_X_self, one_mul, mul_smul_comm, one_apply_eq_self]; module
    intro j k; fin_cases j <;> fin_cases k <;> dsimp
    · simp [CInv, symplecticJ2_def]
    · simpa [CInv, symplecticJ2_def] using h01
    · rw [show q 1 * q 0 - q 0 * q 1 = -(q 0 * q 1 - q 1 * q 0) from by abel, h01]
      apply LinearMap.ext; intro p; simp [CInv, symplecticJ2_def]
    · simp [CInv, symplecticJ2_def]
  · have hc := congrArg (fun T : Module.End ℂ (MvPolynomial (Fin 1) ℂ) ↦
      AddMonoidAlgebra.coeff (T 1) 0) heq
    simp [CInv, symplecticJ2_def, MvPolynomial.smul_eq_C_mul] at hc

end Papers.arxiv_2403_18242
