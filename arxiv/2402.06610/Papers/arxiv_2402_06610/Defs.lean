module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoon Hong, Irina A. Kogan, "Equi-affine
   minimal-degree moving frames for polynomial curves", arXiv:2402.06610 (v2),
   https://arxiv.org/abs/2402.06610. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Papers.arxiv_2402_06610.Equivariantization

import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Core Definitions, Actions, and Domain Predicates

Foundational definitions for Hong and Kogan (`arXiv:2402.06610v2`):
degrees of polynomial vectors and matrices (`def-mdeg`), polynomial vector operations,
group actions of `SL_n(K)`, parameter shifts `K`, translations `K^n`, and `SA_n(K)`,
generic polynomial curves (`def-regc`), moving frames (`def-mf`, `def-eamf`),
regular polynomial vectors (`def-regpv`), and matrix completions (`def-mc`, `def-emc`).
-/

public section

namespace Papers.arxiv_2402_06610

open Polynomial Matrix

noncomputable section

section VectorMatrixOps

variable {K : Type*} [Field K]

/-- Degree of a polynomial vector `v ∈ K[t]^n`, defined as `max_i deg(v_i)` (`def-mdeg`).
For nonzero vectors this agrees with the mathematical maximum degree; for `0` it yields `0`. -/
def vecDeg {n : ℕ} (v : Fin n → K[X]) : ℕ :=
  Finset.univ.sup (fun i ↦ (v i).natDegree)

theorem vecDeg_def {n : ℕ} (v : Fin n → K[X]) :
    vecDeg v = Finset.univ.sup (fun i ↦ (v i).natDegree) := by
  unfold vecDeg
  rfl

lemma natDegree_le_vecDeg {n : ℕ} (v : Fin n → K[X]) (i : Fin n) :
    (v i).natDegree ≤ vecDeg v := by
  rw [vecDeg_def]
  exact Finset.le_sup (f := fun i ↦ (v i).natDegree) (Finset.mem_univ i)

lemma vecDeg_le_iff {n : ℕ} {v : Fin n → K[X]} {d : ℕ} :
    vecDeg v ≤ d ↔ ∀ i, (v i).natDegree ≤ d := by
  rw [vecDeg_def, Finset.sup_le_iff]
  simp only [Finset.mem_univ, forall_const]

@[simp]
lemma vecDeg_zero {n : ℕ} : vecDeg (0 : Fin n → K[X]) = 0 := by
  apply Nat.le_zero.mp
  rw [vecDeg_le_iff]
  intro i
  simp only [Pi.zero_apply, natDegree_zero, le_refl]

/-- Degree of a polynomial matrix `W ∈ K[t]^{n × l}`, defined as the sum of column degrees
(`def-mdeg`). -/
def matDeg {n l : ℕ} (W : Matrix (Fin n) (Fin l) K[X]) : ℕ :=
  ∑ j : Fin l, vecDeg (fun i ↦ W i j)

theorem matDeg_def {n l : ℕ} (W : Matrix (Fin n) (Fin l) K[X]) :
    matDeg W = ∑ j : Fin l, vecDeg (fun i ↦ W i j) := by
  unfold matDeg
  rfl

lemma vecDeg_col_le_matDeg {n l : ℕ} (W : Matrix (Fin n) (Fin l) K[X]) (j : Fin l) :
    vecDeg (fun i ↦ W i j) ≤ matDeg W := by
  rw [matDeg_def]
  refine Finset.single_le_sum (f := fun j ↦ vecDeg (fun i ↦ W i j)) ?_ (Finset.mem_univ j)
  exact fun _ _ ↦ Nat.zero_le _

/-- Dot product `⟨w, b⟩ = ∑ i, w_i * b_i` of two polynomial vectors. -/
def vecDot {n : ℕ} (w b : Fin n → K[X]) : K[X] :=
  ∑ i : Fin n, w i * b i

theorem vecDot_def {n : ℕ} (w b : Fin n → K[X]) :
    vecDot w b = ∑ i : Fin n, w i * b i := by
  unfold vecDot
  rfl

lemma vecDot_comm {n : ℕ} (w b : Fin n → K[X]) :
    vecDot w b = vecDot b w := by
  simp only [vecDot_def, mul_comm]

/-- Componentwise polynomial derivative of a polynomial vector. -/
def vecDeriv {n : ℕ} (c : Fin n → K[X]) : Fin n → K[X] :=
  fun i ↦ Polynomial.derivative (c i)

@[simp]
lemma vecDeriv_apply {n : ℕ} (c : Fin n → K[X]) (i : Fin n) :
    vecDeriv c i = Polynomial.derivative (c i) := by
  unfold vecDeriv
  rfl

/-- Evaluation of a polynomial vector at a scalar `t ∈ K`. -/
def vecEval {n : ℕ} (v : Fin n → K[X]) (t : K) : Fin n → K :=
  fun i ↦ (v i).eval t

@[simp]
lemma vecEval_apply {n : ℕ} (v : Fin n → K[X]) (t : K) (i : Fin n) :
    vecEval v t i = (v i).eval t := by
  unfold vecEval
  rfl

/-- Evaluation of a polynomial vector at `t ∈ AlgebraicClosure K`. -/
def vecEvalAlg {n : ℕ} (v : Fin n → K[X]) (t : AlgebraicClosure K) :
    Fin n → AlgebraicClosure K :=
  fun i ↦ Polynomial.eval₂ (algebraMap K (AlgebraicClosure K)) t (v i)

@[simp]
lemma vecEvalAlg_apply {n : ℕ} (v : Fin n → K[X]) (t : AlgebraicClosure K) (i : Fin n) :
    vecEvalAlg v t i = Polynomial.eval₂ (algebraMap K (AlgebraicClosure K)) t (v i) := by
  unfold vecEvalAlg
  rfl

/-- Monic greatest common divisor of the components of `v : Fin n → K[X]`, normalized so that
the leading coefficient is `1` (or `0` when `v = 0`). -/
noncomputable def vecGcd {n : ℕ} (v : Fin n → K[X]) : K[X] :=
  let g := Submodule.IsPrincipal.generator (Ideal.span (Set.range v))
  C g.leadingCoeff⁻¹ * g

theorem vecGcd_def {n : ℕ} (v : Fin n → K[X]) :
    vecGcd v = C (Submodule.IsPrincipal.generator (Ideal.span (Set.range v))).leadingCoeff⁻¹ *
      Submodule.IsPrincipal.generator (Ideal.span (Set.range v)) := by
  unfold vecGcd
  rfl

lemma vecGcd_dvd {n : ℕ} (v : Fin n → K[X]) (i : Fin n) :
    vecGcd v ∣ v i := by
  rw [vecGcd_def]
  let g := Submodule.IsPrincipal.generator (Ideal.span (Set.range v))
  change C g.leadingCoeff⁻¹ * g ∣ v i
  by_cases hg : g = 0
  · have hv : v i ∈ Ideal.span (Set.range v) := Ideal.subset_span ⟨i, rfl⟩
    have hbot : Ideal.span (Set.range v) = ⊥ := by
      rw [← Submodule.IsPrincipal.span_singleton_generator (Ideal.span (Set.range v))]
      change Ideal.span ({g} : Set K[X]) = ⊥
      rw [hg, Ideal.span_singleton_zero]
    rw [hbot, Ideal.mem_bot] at hv
    simp [hv, hg]
  · have hdvd : g ∣ v i := by
      have hv : v i ∈ Ideal.span (Set.range v) := Ideal.subset_span ⟨i, rfl⟩
      rw [← Submodule.IsPrincipal.span_singleton_generator (Ideal.span (Set.range v))] at hv
      exact Ideal.mem_span_singleton.mp hv
    rcases hdvd with ⟨q, hq⟩
    refine ⟨C g.leadingCoeff * q, ?_⟩
    have hlc : g.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg
    calc
      v i = g * q := hq
      _ = C (g.leadingCoeff⁻¹ * g.leadingCoeff) * (g * q) := by
            rw [inv_mul_cancel₀ hlc, C_1, one_mul]
      _ = (C g.leadingCoeff⁻¹ * g) * (C g.leadingCoeff * q) := by
            rw [C_mul]
            ring

lemma dvd_vecGcd_iff {n : ℕ} (v : Fin n → K[X]) (p : K[X]) :
    p ∣ vecGcd v ↔ ∀ i, p ∣ v i := by
  constructor
  · intro hp i
    exact hp.trans (vecGcd_dvd v i)
  · intro hp
    rw [vecGcd_def]
    let g := Submodule.IsPrincipal.generator (Ideal.span (Set.range v))
    change p ∣ C g.leadingCoeff⁻¹ * g
    have hg_mem : g ∈ Ideal.span (Set.range v) := Submodule.IsPrincipal.generator_mem _
    have hle : Ideal.span (Set.range v) ≤ Ideal.span ({p} : Set K[X]) := by
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      exact Ideal.mem_span_singleton.mpr (hp i)
    have hgdvd : p ∣ g := Ideal.mem_span_singleton.mp (hle hg_mem)
    exact dvd_mul_of_dvd_right hgdvd _

lemma vecGcd_eq_zero_iff {n : ℕ} (v : Fin n → K[X]) :
    vecGcd v = 0 ↔ v = 0 := by
  constructor
  · intro h
    funext i
    exact zero_dvd_iff.mp (h ▸ vecGcd_dvd v i)
  · intro h
    subst h
    have h0 : (0 : K[X]) ∣ vecGcd (0 : Fin n → K[X]) :=
      (dvd_vecGcd_iff 0 0).mpr (fun _ ↦ dvd_refl 0)
    exact zero_dvd_iff.mp h0

lemma vecGcd_monic_of_ne_zero {n : ℕ} {v : Fin n → K[X]} (hv : v ≠ 0) :
    (vecGcd v).Monic := by
  rw [vecGcd_def]
  let g := Submodule.IsPrincipal.generator (Ideal.span (Set.range v))
  change (C g.leadingCoeff⁻¹ * g).Monic
  have hg : g ≠ 0 := by
    intro hg0
    have hz : vecGcd v = 0 := by
      rw [vecGcd_def]
      change C g.leadingCoeff⁻¹ * g = 0
      rw [hg0, mul_zero]
    exact hv ((vecGcd_eq_zero_iff v).mp hz)
  rw [mul_comm]
  exact Polynomial.monic_mul_leadingCoeff_inv hg

lemma vecGcd_eq_one_iff_span_eq_top {n : ℕ} (v : Fin n → K[X]) :
    vecGcd v = 1 ↔ Ideal.span (Set.range v) = ⊤ := by
  constructor
  · intro h
    rw [Ideal.eq_top_iff_one]
    have h1 : (1 : K[X]) ∈ Ideal.span (Set.range v) := by
      rw [← h, vecGcd_def]
      exact Ideal.mul_mem_left _ _ (Submodule.IsPrincipal.generator_mem _)
    exact h1
  · intro htop
    have hdvd : vecGcd v ∣ 1 := by
      rw [Ideal.eq_top_iff_one] at htop
      have hle : Ideal.span (Set.range v) ≤ Ideal.span ({vecGcd v} : Set K[X]) := by
        rw [Ideal.span_le]
        rintro _ ⟨i, rfl⟩
        exact Ideal.mem_span_singleton.mpr (vecGcd_dvd v i)
      exact Ideal.mem_span_singleton.mp (hle htop)
    have hne : v ≠ 0 := by
      intro hv0
      rw [hv0] at htop
      have hbot : Ideal.span (Set.range (0 : Fin n → K[X])) = ⊥ := by
        rw [Ideal.span_eq_bot]
        rintro _ ⟨_, rfl⟩
        rfl
      rw [hbot] at htop
      exact bot_ne_top htop
    have hm : (vecGcd v).Monic := vecGcd_monic_of_ne_zero hne
    rcases hdvd with ⟨q, hq⟩
    have hq0 : q ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hq
      exact one_ne_zero hq
    have hdeg0 : (vecGcd v).natDegree = 0 := by
      have hsum := Polynomial.natDegree_mul hm.ne_zero hq0
      rw [← hq, Polynomial.natDegree_one] at hsum
      omega
    have heqC : vecGcd v = C ((vecGcd v).coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero hdeg0
    have hlc : (vecGcd v).coeff 0 = 1 := by
      have hl := hm.leadingCoeff
      rwa [Polynomial.leadingCoeff, hdeg0] at hl
    rw [heqC, hlc, C_1]

end VectorMatrixOps

section PolynomialShifts

variable {K : Type*} [Field K]

/-- Parameter shift `p(t) ↦ p(t + s)` on `K[X]`. -/
def shiftPoly (s : K) (p : K[X]) : K[X] :=
  p.comp (X + C s)

@[simp]
lemma shiftPoly_apply (s : K) (p : K[X]) :
    shiftPoly s p = p.comp (X + C s) := by
  unfold shiftPoly
  rfl

lemma shiftPoly_zero (p : K[X]) : shiftPoly (0 : K) p = p := by
  simp only [shiftPoly_apply, C_0, add_zero, comp_X]

lemma shiftPoly_add_param (s₁ s₂ : K) (p : K[X]) :
    shiftPoly (s₁ + s₂) p = shiftPoly s₁ (shiftPoly s₂ p) := by
  simp only [shiftPoly_apply, comp_assoc, add_comp, X_comp, C_comp, C_add]
  rw [add_assoc, add_comm (C s₁) (C s₂)]

lemma shiftPoly_algEquiv_apply (s : K) (p : K[X]) :
    shiftPoly s (shiftPoly (-s) p) = p := by
  rw [← shiftPoly_add_param, add_neg_cancel, shiftPoly_zero]

/-- Parameter shift as a `K`-algebra automorphism of `K[X]`. -/
private def shiftPolyAlgEquiv (s : K) : K[X] ≃ₐ[K] K[X] where
  toFun := shiftPoly s
  invFun := shiftPoly (-s)
  left_inv p := by rw [← shiftPoly_add_param, neg_add_cancel, shiftPoly_zero]
  right_inv p := by rw [← shiftPoly_add_param, add_neg_cancel, shiftPoly_zero]
  map_mul' p q := by simp only [shiftPoly_apply, mul_comp]
  map_add' p q := by simp only [shiftPoly_apply, add_comp]
  commutes' c := by simp only [shiftPoly_apply, algebraMap_eq, C_comp]

lemma natDegree_shiftPoly (s : K) (p : K[X]) :
    (shiftPoly s p).natDegree = p.natDegree := by
  rw [shiftPoly_apply, Polynomial.natDegree_comp]
  have h1 : (X + C s : K[X]).natDegree = 1 := by
    rw [natDegree_add_C, natDegree_X]
  rw [h1, mul_one]

lemma derivative_shiftPoly (s : K) (p : K[X]) :
    Polynomial.derivative (shiftPoly s p) = shiftPoly s (Polynomial.derivative p) := by
  rw [shiftPoly_apply, Polynomial.derivative_comp, derivative_add, derivative_X, derivative_C,
    add_zero, one_mul, shiftPoly_apply]

end PolynomialShifts

section GroupActions

variable {K : Type*} [Field K]

/-- `SL_n(K)` action on polynomial vectors `K[t]^n`: `(L · v)(t) = L * v(t)` (`L-act`). -/
def slActVec {n : ℕ} (L : Matrix.SpecialLinearGroup (Fin n) K)
    (v : Fin n → K[X]) : Fin n → K[X] :=
  (L.1.map C) *ᵥ v

@[simp]
lemma slActVec_apply {n : ℕ} (L : Matrix.SpecialLinearGroup (Fin n) K)
    (v : Fin n → K[X]) (i : Fin n) :
    slActVec L v i = ∑ j : Fin n, C (L.1 i j) * v j := by
  unfold slActVec
  simp [Matrix.mulVec, dotProduct]

lemma isGroupAction_slActVec {n : ℕ} :
    IsGroupAction (slActVec (K := K) (n := n)) := by
  rw [isGroupAction_def]
  refine ⟨fun L₁ L₂ v ↦ ?_, fun v ↦ ?_⟩
  · ext i
    simp only [slActVec, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.map_mul (f := (C : K →+* K[X])), Matrix.mulVec_mulVec]
  · ext i
    simp only [slActVec, Matrix.SpecialLinearGroup.coe_one, Matrix.map_one C C_0 C_1,
      Matrix.one_mulVec]

/-- `SL_n(K)` action on polynomial matrices `K[t]^{n × l}` (`L-act`). -/
def slActMat {n l : ℕ} (L : Matrix.SpecialLinearGroup (Fin n) K)
    (W : Matrix (Fin n) (Fin l) K[X]) : Matrix (Fin n) (Fin l) K[X] :=
  (L.1.map C) * W

@[simp]
lemma slActMat_apply {n l : ℕ} (L : Matrix.SpecialLinearGroup (Fin n) K)
    (W : Matrix (Fin n) (Fin l) K[X]) (i : Fin n) (j : Fin l) :
    slActMat L W i j = ∑ k : Fin n, C (L.1 i k) * W k j := by
  unfold slActMat
  simp [Matrix.mul_apply]

lemma isGroupAction_slActMat {n l : ℕ} :
    IsGroupAction (slActMat (K := K) (n := n) (l := l)) := by
  rw [isGroupAction_def]
  refine ⟨fun L₁ L₂ W ↦ ?_, fun W ↦ ?_⟩
  · simp only [slActMat, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.map_mul (f := (C : K →+* K[X])), Matrix.mul_assoc]
  · simp only [slActMat, Matrix.SpecialLinearGroup.coe_one, Matrix.map_one C C_0 C_1,
      Matrix.one_mul]

/-- Parameter-shift action of `K` on `K[t]^n`: `(s · v)(t) = v(t + s)` (`s-act`). -/
def shiftActVec {n : ℕ} (s : Multiplicative K) (v : Fin n → K[X]) : Fin n → K[X] :=
  fun i ↦ shiftPoly (Multiplicative.toAdd s) (v i)

@[simp]
lemma shiftActVec_apply {n : ℕ} (s : Multiplicative K) (v : Fin n → K[X]) (i : Fin n) :
    shiftActVec s v i = shiftPoly (Multiplicative.toAdd s) (v i) := by
  unfold shiftActVec
  rfl

lemma isGroupAction_shiftActVec {n : ℕ} :
    IsGroupAction (shiftActVec (K := K) (n := n)) := by
  rw [isGroupAction_def]
  refine ⟨fun s₁ s₂ v ↦ ?_, fun v ↦ ?_⟩
  · ext i
    simp only [shiftActVec_apply, toAdd_mul, shiftPoly_add_param]
  · ext i
    simp only [shiftActVec_apply, toAdd_one, shiftPoly_zero]

/-- Parameter-shift action of `K` on `K[t]^{n × l}` (`s-act`). -/
def shiftActMat {n l : ℕ} (s : Multiplicative K)
    (W : Matrix (Fin n) (Fin l) K[X]) : Matrix (Fin n) (Fin l) K[X] :=
  W.map (shiftPoly (Multiplicative.toAdd s))

@[simp]
lemma shiftActMat_apply {n l : ℕ} (s : Multiplicative K)
    (W : Matrix (Fin n) (Fin l) K[X]) (i : Fin n) (j : Fin l) :
    shiftActMat s W i j = shiftPoly (Multiplicative.toAdd s) (W i j) := by
  unfold shiftActMat
  rfl

lemma isGroupAction_shiftActMat {n l : ℕ} :
    IsGroupAction (shiftActMat (K := K) (n := n) (l := l)) := by
  rw [isGroupAction_def]
  refine ⟨fun s₁ s₂ W ↦ ?_, fun W ↦ ?_⟩
  · ext i j
    simp only [shiftActMat_apply, toAdd_mul, shiftPoly_add_param]
  · ext i j
    simp only [shiftActMat_apply, toAdd_one, shiftPoly_zero]

/-- Commutativity of `slActVec` and `shiftActVec`. -/
lemma slActVec_shiftActVec_comm {n : ℕ} (L : Matrix.SpecialLinearGroup (Fin n) K)
    (s : Multiplicative K) (v : Fin n → K[X]) :
    slActVec L (shiftActVec s v) = shiftActVec s (slActVec L v) := by
  ext i
  simp only [slActVec_apply, shiftActVec_apply, shiftPoly_apply, sum_comp, mul_comp, C_comp]

/-- Commutativity of `slActMat` and `shiftActMat`. -/
lemma slActMat_shiftActMat_comm {n l : ℕ} (L : Matrix.SpecialLinearGroup (Fin n) K)
    (s : Multiplicative K) (W : Matrix (Fin n) (Fin l) K[X]) :
    slActMat L (shiftActMat s W) = shiftActMat s (slActMat L W) := by
  ext i j
  simp only [slActMat_apply, shiftActMat_apply, shiftPoly_apply, sum_comp, mul_comp, C_comp]

/-- Direct-product action of `SL_n(K) × Multiplicative K` on `K[t]^n` (`Ls-act`). -/
def lsActVec {n : ℕ} (g : Matrix.SpecialLinearGroup (Fin n) K × Multiplicative K)
    (v : Fin n → K[X]) : Fin n → K[X] :=
  prodAction slActVec shiftActVec g v

lemma lsActVec_eq_prodAction {n : ℕ} :
    (lsActVec (K := K) (n := n)) = prodAction slActVec shiftActVec := by
  unfold lsActVec
  rfl

@[simp]
lemma lsActVec_apply {n : ℕ} (L : Matrix.SpecialLinearGroup (Fin n) K)
    (s : Multiplicative K) (v : Fin n → K[X]) :
    lsActVec (L, s) v = slActVec L (shiftActVec s v) := by
  unfold lsActVec
  simp only [prodAction_apply]

lemma isGroupAction_lsActVec {n : ℕ} :
    IsGroupAction (lsActVec (K := K) (n := n)) :=
  isGroupAction_prod isGroupAction_slActVec isGroupAction_shiftActVec slActVec_shiftActVec_comm

/-- Direct-product action of `SL_n(K) × Multiplicative K` on `K[t]^{n × l}` (`Ls-act`). -/
def lsActMat {n l : ℕ} (g : Matrix.SpecialLinearGroup (Fin n) K × Multiplicative K)
    (W : Matrix (Fin n) (Fin l) K[X]) : Matrix (Fin n) (Fin l) K[X] :=
  prodAction slActMat shiftActMat g W

@[simp]
lemma lsActMat_apply {n l : ℕ} (L : Matrix.SpecialLinearGroup (Fin n) K)
    (s : Multiplicative K) (W : Matrix (Fin n) (Fin l) K[X]) :
    lsActMat (L, s) W = slActMat L (shiftActMat s W) := by
  unfold lsActMat
  simp only [prodAction_apply]

lemma isGroupAction_lsActMat {n l : ℕ} :
    IsGroupAction (lsActMat (K := K) (n := n) (l := l)) :=
  isGroupAction_prod isGroupAction_slActMat isGroupAction_shiftActMat slActMat_shiftActMat_comm

/-- Translation action of `K^n` on polynomial vectors `K[t]^n` (`a-act`). -/
def transActVec {n : ℕ} (a : Multiplicative (Fin n → K)) (v : Fin n → K[X]) : Fin n → K[X] :=
  fun i ↦ v i + C (Multiplicative.toAdd a i)

@[simp]
lemma transActVec_apply {n : ℕ} (a : Multiplicative (Fin n → K)) (v : Fin n → K[X]) (i : Fin n) :
    transActVec a v i = v i + C (Multiplicative.toAdd a i) := by
  unfold transActVec
  rfl

lemma isGroupAction_transActVec {n : ℕ} :
    IsGroupAction (transActVec (K := K) (n := n)) := by
  rw [isGroupAction_def]
  refine ⟨fun a₁ a₂ v ↦ ?_, fun v ↦ ?_⟩
  · ext i
    simp only [transActVec_apply, toAdd_mul, Pi.add_apply, C_add, add_assoc]
    rw [add_comm (C (Multiplicative.toAdd a₁ i))]
  · ext i
    simp only [transActVec_apply, toAdd_one, Pi.zero_apply, C_0, add_zero]

end GroupActions

section SpecialAffineGroupDef

/-- Multiplicative automorphism of `K^n` induced by left multiplication by `L ∈ SL_n(K)`. -/
def saMulAut (K : Type*) [Field K] {n : ℕ}
    (L : Matrix.SpecialLinearGroup (Fin n) K) : MulAut (Multiplicative (Fin n → K)) where
  toFun a := Multiplicative.ofAdd (L.1 *ᵥ Multiplicative.toAdd a)
  invFun a := Multiplicative.ofAdd (L⁻¹.1 *ᵥ Multiplicative.toAdd a)
  left_inv a := by
    simp only [toAdd_ofAdd, Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul,
      inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec, ofAdd_toAdd]
  right_inv a := by
    simp only [toAdd_ofAdd, Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul,
      mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec, ofAdd_toAdd]
  map_mul' a b := by
    simp only [toAdd_mul, Matrix.mulVec_add, ofAdd_add]

/-- Group homomorphism `SL_n(K) →* MulAut (Multiplicative (Fin n → K))` defining `SA_n(K)`. -/
def saActionHom (K : Type*) [Field K] (n : ℕ) :
    Matrix.SpecialLinearGroup (Fin n) K →* MulAut (Multiplicative (Fin n → K)) where
  toFun := saMulAut K
  map_one' := by
    ext a i
    simp [saMulAut, Matrix.SpecialLinearGroup.coe_one]
  map_mul' L₁ L₂ := by
    ext a i
    simp [saMulAut, Matrix.SpecialLinearGroup.coe_mul, Matrix.mulVec_mulVec]

/-- The special affine group `SA_n(K) = SL_n(K) ⋉ K^n` as a Mathlib `SemidirectProduct`. -/
abbrev SpecialAffineGroup (K : Type*) [Field K] (n : ℕ) : Type _ :=
  Multiplicative (Fin n → K) ⋊[saActionHom K n] Matrix.SpecialLinearGroup (Fin n) K

end SpecialAffineGroupDef

section AffineGroupActions

variable {K : Type*} [Field K]

/-- Action of `SA_n(K)` on `K[t]^n`: `(a, L) · v = L * v + a`. -/
def saActVec {n : ℕ} (g : SpecialAffineGroup K n) (v : Fin n → K[X]) : Fin n → K[X] :=
  transActVec g.left (slActVec g.right v)

@[simp]
lemma saActVec_apply {n : ℕ} (g : SpecialAffineGroup K n) (v : Fin n → K[X]) :
    saActVec g v = transActVec g.left (slActVec g.right v) := by
  unfold saActVec
  rfl

lemma isGroupAction_saActVec {n : ℕ} :
    IsGroupAction (saActVec (K := K) (n := n)) := by
  rw [isGroupAction_def]
  refine ⟨fun g₁ g₂ v ↦ ?_, fun v ↦ ?_⟩
  · funext i
    have hmul : Multiplicative.toAdd (saActionHom K n g₁.right g₂.left) =
        g₁.right.1 *ᵥ Multiplicative.toAdd g₂.left := rfl
    simp only [saActVec_apply, SemidirectProduct.mul_left, SemidirectProduct.mul_right,
      transActVec_apply, slActVec_apply, toAdd_mul, Pi.add_apply, hmul,
      Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply]
    simp only [Matrix.mulVec, dotProduct, map_sum, map_add, map_mul, mul_add,
      Finset.sum_mul, Finset.mul_sum, Finset.sum_add_distrib]
    rw [Finset.sum_comm]
    simp only [mul_assoc]
    abel
  · ext i
    simp only [saActVec_apply, SemidirectProduct.one_left, SemidirectProduct.one_right,
      isGroupAction_slActVec.one, isGroupAction_transActVec.one]

/-- Combined action of `SA_n(K) × K` on `K[t]^n` (`all-act`). -/
def allActVec {n : ℕ} (g : SpecialAffineGroup K n × Multiplicative K)
    (v : Fin n → K[X]) : Fin n → K[X] :=
  prodAction saActVec shiftActVec g v

@[simp]
lemma allActVec_apply {n : ℕ} (g : SpecialAffineGroup K n × Multiplicative K)
    (v : Fin n → K[X]) :
    allActVec g v = saActVec g.1 (shiftActVec g.2 v) := by
  unfold allActVec
  simp only [prodAction_apply]

lemma isGroupAction_allActVec {n : ℕ} :
    IsGroupAction (allActVec (K := K) (n := n)) := by
  refine isGroupAction_prod isGroupAction_saActVec isGroupAction_shiftActVec ?_
  intro g s v
  ext i
  simp only [saActVec_apply, transActVec_apply, shiftActVec_apply, slActVec_apply,
    shiftPoly_apply, add_comp, C_comp, sum_comp, mul_comp]

end AffineGroupActions

section PaperPredicates

section GenericCurveDefs

variable {K : Type*} [Field K]

/-- A polynomial curve `c ∈ K[t]^n` is generic (`def-regc`) if:
1. `c'(t) ≠ 0` for every `t ∈ AlgebraicClosure K`,
2. `c` does not lie in a proper affine subspace of `K^n`, and
3. `deg c > n`. -/
def IsGenericCurve {n : ℕ} (c : Fin n → K[X]) : Prop :=
  (∀ t : AlgebraicClosure K, vecEvalAlg (vecDeriv c) t ≠ 0) ∧
  (∀ S : AffineSubspace K (Fin n → K), (∀ t : K, vecEval c t ∈ S) → S = ⊤) ∧
  n < vecDeg c

theorem isGenericCurve_def {n : ℕ} (c : Fin n → K[X]) :
    IsGenericCurve c ↔
      (∀ t : AlgebraicClosure K, vecEvalAlg (vecDeriv c) t ≠ 0) ∧
      (∀ S : AffineSubspace K (Fin n → K), (∀ t : K, vecEval c t ∈ S) → S = ⊤) ∧
      n < vecDeg c := by
  unfold IsGenericCurve
  rfl

end GenericCurveDefs

/-- The type of generic polynomial curves `C ⊆ K[t]^n`. -/
abbrev GenericCurve (K : Type*) [Field K] (n : ℕ) : Type _ :=
  { c : Fin n → K[X] // IsGenericCurve c }

section MovingFrameAndRegPVDefs

variable {K : Type*} [Field K]

/-- A polynomial matrix `F ∈ K[t]^{n × n}` is a moving frame of `c` (`def-mf`) if its first
column is `c'` and `det F = 1`. -/
def IsMovingFrame {n : ℕ} [NeZero n] (c : Fin n → K[X])
    (F : Matrix (Fin n) (Fin n) K[X]) : Prop :=
  (∀ i : Fin n, F i 0 = vecDeriv c i) ∧ F.det = 1

theorem isMovingFrame_def {n : ℕ} [NeZero n] (c : Fin n → K[X])
    (F : Matrix (Fin n) (Fin n) K[X]) :
    IsMovingFrame c F ↔ (∀ i : Fin n, F i 0 = vecDeriv c i) ∧ F.det = 1 := by
  unfold IsMovingFrame
  rfl

/-- `F` is a minimal-degree moving frame of `c` (`def-mf`). -/
def IsMinDegMovingFrame {n : ℕ} [NeZero n] (c : Fin n → K[X])
    (F : Matrix (Fin n) (Fin n) K[X]) : Prop :=
  IsMovingFrame c F ∧ ∀ G : Matrix (Fin n) (Fin n) K[X], IsMovingFrame c G → matDeg F ≤ matDeg G

theorem isMinDegMovingFrame_def {n : ℕ} [NeZero n] (c : Fin n → K[X])
    (F : Matrix (Fin n) (Fin n) K[X]) :
    IsMinDegMovingFrame c F ↔
      IsMovingFrame c F ∧
        ∀ G : Matrix (Fin n) (Fin n) K[X], IsMovingFrame c G → matDeg F ≤ matDeg G := by
  unfold IsMinDegMovingFrame
  rfl

/-- `M : GenericCurve K n → K[t]^{n × n}` is a moving frame map (`def-mf`). -/
def IsMovingFrameMap {n : ℕ} [NeZero n]
    (F : GenericCurve K n → Matrix (Fin n) (Fin n) K[X]) : Prop :=
  ∀ c : GenericCurve K n, IsMovingFrame c.1 (F c)

theorem isMovingFrameMap_def {n : ℕ} [NeZero n]
    (F : GenericCurve K n → Matrix (Fin n) (Fin n) K[X]) :
    IsMovingFrameMap F ↔ ∀ c : GenericCurve K n, IsMovingFrame c.1 (F c) := by
  unfold IsMovingFrameMap
  rfl

/-- `F` is a minimal-degree moving frame map (`def-mf`). -/
def IsMinDegMovingFrameMap {n : ℕ} [NeZero n]
    (F : GenericCurve K n → Matrix (Fin n) (Fin n) K[X]) : Prop :=
  ∀ c : GenericCurve K n, IsMinDegMovingFrame c.1 (F c)

theorem isMinDegMovingFrameMap_def {n : ℕ} [NeZero n]
    (F : GenericCurve K n → Matrix (Fin n) (Fin n) K[X]) :
    IsMinDegMovingFrameMap F ↔ ∀ c : GenericCurve K n, IsMinDegMovingFrame c.1 (F c) := by
  unfold IsMinDegMovingFrameMap
  rfl

/-- A polynomial vector `v ∈ K[t]^n` is regular (`def-regpv`) if:
1. `gcd(v) = 1`,
2. the components of `v` are `K`-linearly independent, and
3. `deg v ≥ n`. -/
def IsRegularPolyVec {n : ℕ} (v : Fin n → K[X]) : Prop :=
  vecGcd v = 1 ∧ LinearIndependent K v ∧ n ≤ vecDeg v

theorem isRegularPolyVec_def {n : ℕ} (v : Fin n → K[X]) :
    IsRegularPolyVec v ↔ vecGcd v = 1 ∧ LinearIndependent K v ∧ n ≤ vecDeg v := by
  unfold IsRegularPolyVec
  rfl

end MovingFrameAndRegPVDefs

/-- The type of regular polynomial vectors `V ⊆ K[t]^n`. -/
abbrev RegularPolyVec (K : Type*) [Field K] (n : ℕ) : Type _ :=
  { v : Fin n → K[X] // IsRegularPolyVec v }

section MatrixCompletionDefs

variable {K : Type*} [Field K]

/-- A matrix `M ∈ K[t]^{n × n}` is a matrix completion of `v` (`def-mc`) if its first column is
`v` and `det M = 1`. -/
def IsMatrixCompletion {n : ℕ} [NeZero n] (v : Fin n → K[X])
    (M : Matrix (Fin n) (Fin n) K[X]) : Prop :=
  (∀ i : Fin n, M i 0 = v i) ∧ M.det = 1

theorem isMatrixCompletion_def {n : ℕ} [NeZero n] (v : Fin n → K[X])
    (M : Matrix (Fin n) (Fin n) K[X]) :
    IsMatrixCompletion v M ↔ (∀ i : Fin n, M i 0 = v i) ∧ M.det = 1 := by
  unfold IsMatrixCompletion
  rfl

/-- `M` is a minimal-degree matrix completion of `v` (`def-mc`). -/
def IsMinDegMatrixCompletion {n : ℕ} [NeZero n] (v : Fin n → K[X])
    (M : Matrix (Fin n) (Fin n) K[X]) : Prop :=
  IsMatrixCompletion v M ∧
    ∀ N : Matrix (Fin n) (Fin n) K[X], IsMatrixCompletion v N → matDeg M ≤ matDeg N

theorem isMinDegMatrixCompletion_def {n : ℕ} [NeZero n] (v : Fin n → K[X])
    (M : Matrix (Fin n) (Fin n) K[X]) :
    IsMinDegMatrixCompletion v M ↔
      IsMatrixCompletion v M ∧
        ∀ N : Matrix (Fin n) (Fin n) K[X], IsMatrixCompletion v N → matDeg M ≤ matDeg N := by
  unfold IsMinDegMatrixCompletion
  rfl

/-- `M : RegularPolyVec K n → K[t]^{n × n}` is a matrix-completion map (`def-mc`). -/
def IsMatrixCompletionMap {n : ℕ} [NeZero n]
    (M : RegularPolyVec K n → Matrix (Fin n) (Fin n) K[X]) : Prop :=
  ∀ v : RegularPolyVec K n, IsMatrixCompletion v.1 (M v)

theorem isMatrixCompletionMap_def {n : ℕ} [NeZero n]
    (M : RegularPolyVec K n → Matrix (Fin n) (Fin n) K[X]) :
    IsMatrixCompletionMap M ↔ ∀ v : RegularPolyVec K n, IsMatrixCompletion v.1 (M v) := by
  unfold IsMatrixCompletionMap
  rfl

/-- `M` is a minimal-degree matrix-completion map (`def-mc`). -/
def IsMinDegMatrixCompletionMap {n : ℕ} [NeZero n]
    (M : RegularPolyVec K n → Matrix (Fin n) (Fin n) K[X]) : Prop :=
  ∀ v : RegularPolyVec K n, IsMinDegMatrixCompletion v.1 (M v)

theorem isMinDegMatrixCompletionMap_def {n : ℕ} [NeZero n]
    (M : RegularPolyVec K n → Matrix (Fin n) (Fin n) K[X]) :
    IsMinDegMatrixCompletionMap M ↔
      ∀ v : RegularPolyVec K n, IsMinDegMatrixCompletion v.1 (M v) := by
  unfold IsMinDegMatrixCompletionMap
  rfl

end MatrixCompletionDefs

end PaperPredicates

section ClosureAndEquivariance

variable {K : Type*} [Field K]

lemma vecDeg_slActVec {n : ℕ} (L : Matrix.SpecialLinearGroup (Fin n) K)
    (v : Fin n → K[X]) : vecDeg (slActVec L v) = vecDeg v := by
  have hle : ∀ L₀ : Matrix.SpecialLinearGroup (Fin n) K, ∀ w : Fin n → K[X],
      vecDeg (slActVec L₀ w) ≤ vecDeg w := by
    intro L₀ w
    rw [vecDeg_le_iff]
    intro i
    rw [slActVec_apply]
    refine le_trans (natDegree_sum_le _ _) ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun j _ ↦ ?_⟩
    refine le_trans (natDegree_mul_le) ?_
    rw [natDegree_C, zero_add]
    exact natDegree_le_vecDeg w j
  refine le_antisymm (hle L v) ?_
  have hback := hle L⁻¹ (slActVec L v)
  have hid : slActVec L⁻¹ (slActVec L v) = v := by
    rw [← isGroupAction_slActVec.mul, inv_mul_cancel, isGroupAction_slActVec.one]
  rwa [hid] at hback

lemma vecDeg_shiftActVec {n : ℕ} (s : Multiplicative K) (v : Fin n → K[X]) :
    vecDeg (shiftActVec s v) = vecDeg v := by
  simp only [vecDeg_def, shiftActVec_apply, natDegree_shiftPoly]

lemma vecDeg_lsActVec {n : ℕ} (g : Matrix.SpecialLinearGroup (Fin n) K × Multiplicative K)
    (v : Fin n → K[X]) : vecDeg (lsActVec g v) = vecDeg v := by
  rcases g with ⟨L, s⟩
  rw [lsActVec_apply, vecDeg_slActVec, vecDeg_shiftActVec]

lemma vecDeg_transActVec {n : ℕ} (a : Multiplicative (Fin n → K)) (v : Fin n → K[X]) :
    vecDeg (transActVec a v) = vecDeg v := by
  simp only [vecDeg_def, transActVec_apply, natDegree_add_C]

lemma vecDeg_allActVec {n : ℕ} (g : SpecialAffineGroup K n × Multiplicative K)
    (v : Fin n → K[X]) : vecDeg (allActVec g v) = vecDeg v := by
  rw [allActVec_apply, saActVec_apply, vecDeg_transActVec, vecDeg_slActVec, vecDeg_shiftActVec]

/-- Action `allActVec` preserves generic polynomial curves (Proposition at line 504). -/
lemma isGenericCurve_allActVec {n : ℕ} (g : SpecialAffineGroup K n × Multiplicative K)
    {c : Fin n → K[X]} (hc : IsGenericCurve c) :
    IsGenericCurve (allActVec g c) := by
  rcases hc with ⟨hderiv, haff, hdeg⟩
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    let f : K →+* AlgebraicClosure K := algebraMap K (AlgebraicClosure K)
    have hdrv : vecDeriv (allActVec g c) =
        fun i ↦ ∑ j : Fin n, C (g.1.right.1 i j) * shiftPoly (Multiplicative.toAdd g.2)
          (vecDeriv c j) := by
      ext i
      simp only [vecDeriv_apply, allActVec_apply, saActVec_apply, transActVec_apply,
        derivative_add, derivative_C, add_zero, slActVec_apply, map_sum, derivative_mul,
        zero_mul, zero_add, shiftActVec_apply, derivative_shiftPoly]
    have hev : ∀ i, vecEvalAlg (vecDeriv c) (t + f (Multiplicative.toAdd g.2)) i = 0 := by
      intro i
      have hsum : ∀ j, vecEvalAlg (vecDeriv (allActVec g c)) t j = 0 :=
        fun j ↦ congrFun ht j
      have hlin : ∀ k : Fin n,
          vecEvalAlg (vecDeriv c) (t + f (Multiplicative.toAdd g.2)) k =
            ∑ j : Fin n, f (g.1.right⁻¹.1 k j) *
              vecEvalAlg (vecDeriv (allActVec g c)) t j := by
        intro k
        have hstep : ∑ j : Fin n, f (g.1.right⁻¹.1 k j) *
            vecEvalAlg (vecDeriv (allActVec g c)) t j =
            ∑ j : Fin n, f (g.1.right⁻¹.1 k j) *
              ∑ m : Fin n, f (g.1.right.1 j m) *
                vecEvalAlg (vecDeriv c) (t + f (Multiplicative.toAdd g.2)) m := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          congr 1
          let ev := Polynomial.eval₂RingHom f t
          rw [vecEvalAlg_apply, hdrv]
          change ev (∑ x, C (g.1.right.1 j x) *
              shiftPoly (Multiplicative.toAdd g.2) (vecDeriv c x)) = _
          simp only [ev, map_sum, map_mul, coe_eval₂RingHom, eval₂_C, shiftPoly_apply,
            eval₂_comp, eval₂_add, eval₂_X, vecEvalAlg_apply]
          rfl
        rw [hstep]
        symm
        calc
          ∑ j : Fin n, f (g.1.right⁻¹.1 k j) *
              ∑ m : Fin n, f (g.1.right.1 j m) *
                vecEvalAlg (vecDeriv c) (t + f (Multiplicative.toAdd g.2)) m
              = ∑ m : Fin n, ∑ j : Fin n, f (g.1.right⁻¹.1 k j) *
                  (f (g.1.right.1 j m) *
                    vecEvalAlg (vecDeriv c) (t + f (Multiplicative.toAdd g.2)) m) := by
                  simp_rw [Finset.mul_sum]
                  exact Finset.sum_comm
          _ = ∑ m : Fin n, (∑ j : Fin n, f (g.1.right⁻¹.1 k j * g.1.right.1 j m)) *
                  vecEvalAlg (vecDeriv c) (t + f (Multiplicative.toAdd g.2)) m := by
                  refine Finset.sum_congr rfl fun m _ ↦ ?_
                  rw [Finset.sum_mul]
                  refine Finset.sum_congr rfl fun j _ ↦ ?_
                  rw [map_mul, mul_assoc]
          _ = ∑ m : Fin n, f ((g.1.right⁻¹.1 * g.1.right.1) k m) *
                vecEvalAlg (vecDeriv c) (t + f (Multiplicative.toAdd g.2)) m := by
                refine Finset.sum_congr rfl fun m _ ↦ ?_
                rw [Matrix.mul_apply, map_sum]
          _ = vecEvalAlg (vecDeriv c) (t + f (Multiplicative.toAdd g.2)) k := by
                rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
                  Matrix.SpecialLinearGroup.coe_one]
                simp [Matrix.one_apply]
      rw [hlin i]
      exact Finset.sum_eq_zero fun j _ ↦ by rw [hsum j, mul_zero]
    exact hderiv (t + f (Multiplicative.toAdd g.2)) (funext hev)
  · intro S hS
    let L := g.1.right.1
    let a := Multiplicative.toAdd g.1.left
    let s := Multiplicative.toAdd g.2
    let lin : (Fin n → K) →ₗ[K] (Fin n → K) := Matrix.mulVecLin L
    let aff : (Fin n → K) →ᵃ[K] (Fin n → K) :=
      { toFun := fun x ↦ L *ᵥ x + a
        linear := lin
        map_vadd' := fun x v ↦ by
          dsimp [lin]
          rw [Matrix.mulVec_add, add_assoc] }
    let S' : AffineSubspace K (Fin n → K) := S.comap aff
    have hS' : ∀ u : K, vecEval c u ∈ S' := by
      intro u
      have hu := hS (u - s)
      have heq : aff (vecEval c u) = vecEval (allActVec g c) (u - s) := by
        ext i
        let ev := Polynomial.evalRingHom (u - s)
        simp only [aff, AffineMap.coe_mk, Pi.add_apply, Matrix.mulVec, dotProduct,
          vecEval_apply, allActVec_apply, saActVec_apply, transActVec_apply, slActVec_apply,
          shiftActVec_apply, shiftPoly_apply]
        change _ = ev ((∑ j, C (L i j) * (c j).comp (X + C s)) + C (a i))
        simp only [ev, map_add, map_sum, map_mul, coe_evalRingHom, eval_C, eval_comp,
          eval_add, eval_X, sub_add_cancel]
      rwa [AffineSubspace.mem_comap, heq]
    have htop' : S' = ⊤ := haff S' hS'
    rw [eq_top_iff]
    intro x _
    have hx_pre : g.1.right⁻¹.1 *ᵥ (x - a) ∈ S' := by
      rw [htop']
      trivial
    rw [AffineSubspace.mem_comap] at hx_pre
    have heq : aff (g.1.right⁻¹.1 *ᵥ (x - a)) = x := by
      change g.1.right.1 *ᵥ (g.1.right⁻¹.1 *ᵥ (x - Multiplicative.toAdd g.1.left)) +
        Multiplicative.toAdd g.1.left = x
      rw [Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
        Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec, sub_add_cancel]
    rwa [heq] at hx_pre
  · rwa [vecDeg_allActVec]

/-- Action `lsActVec` preserves regular polynomial vectors (Section 3.1). -/
lemma isRegularPolyVec_lsActVec {n : ℕ}
    (g : Matrix.SpecialLinearGroup (Fin n) K × Multiplicative K)
    {v : Fin n → K[X]} (hv : IsRegularPolyVec v) :
    IsRegularPolyVec (lsActVec g v) := by
  rcases hv with ⟨hgcd, hli, hdeg⟩
  rcases g with ⟨L, s⟩
  have hshift : IsRegularPolyVec (shiftActVec s v) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [vecGcd_eq_one_iff_span_eq_top] at hgcd ⊢
      let e := shiftPolyAlgEquiv (K := K) (Multiplicative.toAdd s)
      have hmap : Ideal.span (Set.range (shiftActVec s v)) =
          Ideal.map e.toRingHom (Ideal.span (Set.range v)) := by
        rw [Ideal.map_span]
        congr 1
        ext p
        simp only [Set.mem_image, Set.mem_range, shiftActVec_apply]
        constructor
        · rintro ⟨i, rfl⟩
          exact ⟨v i, ⟨i, rfl⟩, rfl⟩
        · rintro ⟨q, ⟨i, rfl⟩, rfl⟩
          exact ⟨i, rfl⟩
      rw [hmap, hgcd, Ideal.map_top]
    · let e := (shiftPolyAlgEquiv (K := K) (Multiplicative.toAdd s)).toLinearEquiv
      have hcomp : shiftActVec s v = e ∘ v := by
        funext i
        rfl
      rw [hcomp]
      exact hli.map' e.toLinearMap e.ker
    · rwa [vecDeg_shiftActVec]
  rcases hshift with ⟨hgcd', hli', hdeg'⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [vecGcd_eq_one_iff_span_eq_top] at hgcd' ⊢
    rw [lsActVec_apply]
    have hle : Ideal.span (Set.range (shiftActVec s v)) ≤
        Ideal.span (Set.range (slActVec L (shiftActVec s v))) := by
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      have hback : shiftActVec s v i =
          ∑ j : Fin n, C (L⁻¹.1 i j) * slActVec L (shiftActVec s v) j := by
        have h := congrFun (congrArg (fun f ↦ f) (isGroupAction_slActVec.inv_mul_cancel L
          (shiftActVec s v))) i
        simpa [slActVec_apply] using h.symm
      rw [hback]
      exact Ideal.sum_mem _ fun j _ ↦
        Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)
    exact top_le_iff.mp (hgcd' ▸ hle)
  · rw [lsActVec_apply]
    rw [Fintype.linearIndependent_iff] at hli' ⊢
    intro c hc i
    have hc' : ∑ j : Fin n, (∑ k : Fin n, c k * L.1 k j) • shiftActVec s v j = 0 := by
      calc
        ∑ j : Fin n, (∑ k : Fin n, c k * L.1 k j) • shiftActVec s v j
            = ∑ j : Fin n, ∑ k : Fin n,
                C (c k) * (C (L.1 k j) * shiftActVec s v j) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              simp only [Polynomial.smul_eq_C_mul, map_sum, map_mul, Finset.sum_mul, mul_assoc]
        _ = ∑ k : Fin n, C (c k) *
              ∑ j : Fin n, C (L.1 k j) * shiftActVec s v j := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [Finset.mul_sum]
        _ = ∑ k : Fin n, c k • slActVec L (shiftActVec s v) k := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [← slActVec_apply, ← Polynomial.smul_eq_C_mul]
        _ = 0 := hc
    have h0 := hli' _ hc'
    have hmul : ∑ j : Fin n, (∑ k : Fin n, c k * L.1 k j) * L⁻¹.1 j i = 0 := by
      exact Finset.sum_eq_zero fun j _ ↦ by rw [h0 j, zero_mul]
    calc
      c i = ∑ k : Fin n, c k * (L.1 * L⁻¹.1) k i := by
            rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
              Matrix.SpecialLinearGroup.coe_one]
            simp [Matrix.one_apply]
      _ = ∑ j : Fin n, (∑ k : Fin n, c k * L.1 k j) * L⁻¹.1 j i := by
            simp_rw [Matrix.mul_apply, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [mul_assoc]
      _ = 0 := hmul
  · rw [lsActVec_apply, vecDeg_slActVec]
    exact hdeg'

/-- Restricted `SA_n(K) × K` action on `GenericCurve K n`. -/
def allActCurve {n : ℕ} (g : SpecialAffineGroup K n × Multiplicative K)
    (c : GenericCurve K n) : GenericCurve K n :=
  ⟨allActVec g c.1, isGenericCurve_allActVec g c.2⟩

@[simp]
lemma allActCurve_coe {n : ℕ} (g : SpecialAffineGroup K n × Multiplicative K)
    (c : GenericCurve K n) :
    (allActCurve g c).1 = allActVec g c.1 := by
  unfold allActCurve
  rfl

lemma isGroupAction_allActCurve {n : ℕ} :
    IsGroupAction (allActCurve (K := K) (n := n)) := by
  rw [isGroupAction_def]
  refine ⟨fun g₁ g₂ c ↦ Subtype.ext ?_, fun c ↦ Subtype.ext ?_⟩
  · simp only [allActCurve_coe, isGroupAction_allActVec.mul]
  · simp only [allActCurve_coe, isGroupAction_allActVec.one]

/-- Restricted `SL_n(K) × K` action on `RegularPolyVec K n`. -/
def lsActReg {n : ℕ} (g : Matrix.SpecialLinearGroup (Fin n) K × Multiplicative K)
    (v : RegularPolyVec K n) : RegularPolyVec K n :=
  ⟨lsActVec g v.1, isRegularPolyVec_lsActVec g v.2⟩

@[simp]
lemma lsActReg_coe {n : ℕ} (g : Matrix.SpecialLinearGroup (Fin n) K × Multiplicative K)
    (v : RegularPolyVec K n) :
    (lsActReg g v).1 = lsActVec g v.1 := by
  unfold lsActReg
  rfl

lemma isGroupAction_lsActReg {n : ℕ} :
    IsGroupAction (lsActReg (K := K) (n := n)) := by
  rw [isGroupAction_def]
  refine ⟨fun g₁ g₂ v ↦ Subtype.ext ?_, fun v ↦ Subtype.ext ?_⟩
  · simp only [lsActReg_coe, isGroupAction_lsActVec.mul]
  · simp only [lsActReg_coe, isGroupAction_lsActVec.one]

/-- A moving frame map `F : C → K[t]^{n × n}` is equi-affine (`def-eamf`) if it satisfies
ambient `SA_n(K)`-equivariance (`a · (L · c) ↦ L · F(c)`) and parameter-shift equivariance
(`s · c ↦ s · F(c)`). -/
def IsEquiAffineMovingFrameMap {n : ℕ} [NeZero n]
    (F : GenericCurve K n → Matrix (Fin n) (Fin n) K[X]) : Prop :=
  IsMovingFrameMap F ∧
  (∀ (c : GenericCurve K n) (L : Matrix.SpecialLinearGroup (Fin n) K)
    (a : Multiplicative (Fin n → K)),
    F (allActCurve (⟨a, L⟩, 1) c) = slActMat L (F c)) ∧
  (∀ (c : GenericCurve K n) (s : Multiplicative K),
    F (allActCurve (1, s) c) = shiftActMat s (F c))

theorem isEquiAffineMovingFrameMap_def {n : ℕ} [NeZero n]
    (F : GenericCurve K n → Matrix (Fin n) (Fin n) K[X]) :
    IsEquiAffineMovingFrameMap F ↔
      IsMovingFrameMap F ∧
      (∀ (c : GenericCurve K n) (L : Matrix.SpecialLinearGroup (Fin n) K)
        (a : Multiplicative (Fin n → K)),
        F (allActCurve (⟨a, L⟩, 1) c) = slActMat L (F c)) ∧
      (∀ (c : GenericCurve K n) (s : Multiplicative K),
        F (allActCurve (1, s) c) = shiftActMat s (F c)) := by
  unfold IsEquiAffineMovingFrameMap
  rfl

/-- `M : V → K[t]^{n × n}` is an `SL_n(K) × K`-equivariant matrix-completion map (`def-emc`). -/
def IsEquivariantMatrixCompletionMap {n : ℕ} [NeZero n]
    (M : RegularPolyVec K n → Matrix (Fin n) (Fin n) K[X]) : Prop :=
  IsMatrixCompletionMap M ∧ IsEquivariant lsActReg lsActMat M

theorem isEquivariantMatrixCompletionMap_def {n : ℕ} [NeZero n]
    (M : RegularPolyVec K n → Matrix (Fin n) (Fin n) K[X]) :
    IsEquivariantMatrixCompletionMap M ↔
      IsMatrixCompletionMap M ∧ IsEquivariant lsActReg lsActMat M := by
  unfold IsEquivariantMatrixCompletionMap
  rfl

end ClosureAndEquivariance

end

end Papers.arxiv_2402_06610
