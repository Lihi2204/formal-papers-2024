module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fumio Hiroshima, Noriaki Teranishi,
   "Conjugate Operators of 1D-harmonic Oscillator", arXiv:2404.12286 (v1),
   https://arxiv.org/abs/2404.12286. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Roots
public import Papers.arxiv_2404_12286.Defs

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.PSeries
import Papers.arxiv_2404_12286.Foundations

/-!
# Polynomial Logarithmic Conjugate Operators (Section 5.3)

Formalization of Section 5.3 (lines 1841–1962) of Fumio Hiroshima and Noriaki Teranishi,
*Conjugate Operators of 1D-harmonic Oscillator* (`arXiv:2404.12286v1`,
`CAOT2.tex`):

- `polyConj`, `polyEvalL`, `polyEvalR`, `opYp`, `opYpAdj`, `opXp`, `polyFactorOp`, `polyRev`
- `lemma_5_8_left`, `lemma_5_8_right`, `lemma_5_8_right_real`: Lemma 5.11 (`\label{tera1}`)
- `theorem_5_9_ccrDomain`, `theorem_5_9_isConjugateOperator`: Theorem 5.12 (`\label{N_fL}`)
- `corollary_5_10_isTimeOperator`: Corollary 5.13 (`\label{T8}`).

Appendix A (Dunford functional calculus, Lemma A.1, and Theorem A.2) is formalized in
`Papers/arxiv-2404.12286/DunfordCalculus.lean`.
-/

@[expose] public section

noncomputable section

open Filter Metric Polynomial Topology
open scoped ComplexConjugate InnerProductSpace

namespace Papers.arxiv_2404_12286

/-! ### 1. Polynomial Shift Operators, Reversal, Adjoints, and `opLog` Helpers -/

/-- Complex conjugation of coefficients of a complex polynomial `p`. -/
def polyConj (p : Polynomial ℂ) : Polynomial ℂ := p.map (starRingEnd ℂ)
/-- Polynomial functional calculus `p(L)` in the left shift `leftShift`. -/
def polyEvalL (p : Polynomial ℂ) : ell2 →L[ℂ] ell2 := Polynomial.aeval leftShift p
/-- Polynomial functional calculus `p(L*)` in the right shift `rightShift`. -/
def polyEvalR (p : Polynomial ℂ) : ell2 →L[ℂ] ell2 := Polynomial.aeval rightShift p
/-- The operator `Y_p = 1 - p(L)` of Section 5.3. -/
def opYp (p : Polynomial ℂ) : ell2 →L[ℂ] ell2 := ContinuousLinearMap.id ℂ ell2 - polyEvalL p
/-- The Hilbert-space adjoint `Y_p* = 1 - \bar{p}(L*)` of `opYp p`. -/
def opYpAdj (p : Polynomial ℂ) : ell2 →L[ℂ] ell2 := ContinuousLinearMap.adjoint (opYp p)
/-- The operator `X_p = log(Y_p) - log(Y_p*)` of Section 5.3. -/
def opXp (p : Polynomial ℂ) : ell2 →ₗ.[ℂ] ell2 :=
  opLog ((opYp p).toLinearMap.toPMap ⊤) - opLog ((opYpAdj p).toLinearMap.toPMap ⊤)
/-- Degree-`m` reversal `∑_{k=0}^m f_k X^{m - k}` of a polynomial `f`. -/
def polyRev (m : ℕ) (f : Polynomial ℂ) : Polynomial ℂ :=
  ∑ k ∈ Finset.range (m + 1), C (f.coeff k) * X ^ (m - k)

theorem polyConj_def (p : Polynomial ℂ) : polyConj p = p.map (starRingEnd ℂ) := rfl
theorem polyEvalL_def (p : Polynomial ℂ) : polyEvalL p = Polynomial.aeval leftShift p := rfl
theorem polyEvalR_def (p : Polynomial ℂ) : polyEvalR p = Polynomial.aeval rightShift p := rfl
theorem polyRev_def (m : ℕ) (f : Polynomial ℂ) :
    polyRev m f = ∑ k ∈ Finset.range (m + 1), C (f.coeff k) * X ^ (m - k) := rfl
theorem aeval_C_mul (A : ell2 →L[ℂ] ell2) (c : ℂ) (f : Polynomial ℂ) :
    Polynomial.aeval A (C c * f) = c • Polynomial.aeval A f := by
  rw [map_mul, aeval_C, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
theorem aeval_monomial_eq (A : ell2 →L[ℂ] ell2) (k : ℕ) (c : ℂ) :
    Polynomial.aeval A (monomial k c) = c • A ^ k := by
  rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
theorem polyEvalL_C_mul (c : ℂ) (f : Polynomial ℂ) :
    polyEvalL (C c * f) = c • polyEvalL f := aeval_C_mul leftShift c f
theorem polyEvalR_C_mul (c : ℂ) (f : Polynomial ℂ) :
    polyEvalR (C c * f) = c • polyEvalR f := aeval_C_mul rightShift c f

@[simp]
theorem polyConj_polyConj (p : Polynomial ℂ) : polyConj (polyConj p) = p := by
  simp only [polyConj, Polynomial.map_map]
  rw [show (starRingEnd ℂ).comp (starRingEnd ℂ) = RingHom.id ℂ from by ext z; simp,
    Polynomial.map_id]
theorem polyConj_derivative (p : Polynomial ℂ) :
    (polyConj p).derivative = polyConj p.derivative := by simp [polyConj]

theorem polyEvalL_adjoint (p : Polynomial ℂ) :
    ContinuousLinearMap.adjoint (polyEvalL p) = polyEvalR (polyConj p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [polyEvalL, polyEvalR, polyConj, map_add, Polynomial.map_add] at hp hq ⊢; rw [hp, hq]
  | monomial k c =>
    rw [polyEvalL, aeval_monomial_eq, polyConj, Polynomial.map_monomial, polyEvalR,
      aeval_monomial_eq, map_smulₛₗ]
    congr 1; induction k with
    | zero => exact ContinuousLinearMap.adjoint_id
    | succ k ih =>
      rw [pow_succ', pow_succ]
      exact (ContinuousLinearMap.adjoint_comp leftShift (leftShift ^ k)).trans
        (by rw [ih, leftShift_adjoint]; rfl)
theorem polyEvalR_adjoint (p : Polynomial ℂ) :
    ContinuousLinearMap.adjoint (polyEvalR p) = polyEvalL (polyConj p) := by
  rw [← polyConj_polyConj p, ← polyEvalL_adjoint, ContinuousLinearMap.adjoint_adjoint,
    polyConj_polyConj]
theorem opYpAdj_eq (p : Polynomial ℂ) :
    opYpAdj p = ContinuousLinearMap.id ℂ ell2 - polyEvalR (polyConj p) := by
  rw [opYpAdj, opYp, map_sub, ContinuousLinearMap.adjoint_id, polyEvalL_adjoint]

theorem leftShift_pow_mul_rightShift_pow {k m : ℕ} (hkm : k ≤ m) :
    leftShift ^ k * rightShift ^ m = rightShift ^ (m - k) := by
  induction k generalizing m with
  | zero => simp
  | succ k ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hkm
    calc leftShift ^ (k + 1) * rightShift ^ (m + (k + 1))
        = (leftShift ^ k * (leftShift * rightShift)) * rightShift ^ (m + k) := by
          rw [pow_succ, show m + (k + 1) = 1 + (m + k) by omega, pow_add, pow_one]; simp [mul_assoc]
      _ = rightShift ^ (m + (k + 1) - (k + 1)) := by
          rw [show leftShift * rightShift = 1 from leftShift_comp_rightShift, mul_one,
            ih (Nat.le_add_left k m)]; congr 1; omega

theorem polyEvalL_mul_rightShift_pow {f : Polynomial ℂ} {m : ℕ} (hdeg : f.natDegree ≤ m) :
    polyEvalL f * rightShift ^ m = polyEvalR (polyRev m f) := by
  conv_lhs => rw [f.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hdeg)]
  simp only [polyEvalL, polyEvalR, polyRev, map_sum, Finset.sum_mul, aeval_C_mul, aeval_X_pow,
    smul_mul_assoc]
  exact Finset.sum_congr rfl fun k hk ↦ by
    rw [leftShift_pow_mul_rightShift_pow (Nat.le_of_lt_succ (Finset.mem_range.mp hk))]

theorem polyRev_eval {m : ℕ} {f : Polynomial ℂ} (hdeg : f.natDegree ≤ m) {z : ℂ} (hz : z ≠ 0) :
    (polyRev m f).eval z = z ^ m * f.eval z⁻¹ := by
  change Polynomial.evalRingHom z (polyRev m f) = z ^ m * Polynomial.evalRingHom z⁻¹ f
  conv_rhs => rw [f.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hdeg)]
  simp only [polyRev, map_sum, map_mul, Polynomial.coe_evalRingHom, eval_C, eval_pow, eval_X,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hpow : z ^ (m - k) = z ^ m * (z⁻¹) ^ k := by
    rw [inv_pow, ← div_eq_mul_inv, eq_div_iff (pow_ne_zero k hz), ← pow_add,
      Nat.sub_add_cancel (Nat.le_of_lt_succ (Finset.mem_range.mp hk))]
  rw [hpow]; ring

private theorem poly_eq_of_eval_eq_ne_zero {f g : Polynomial ℂ}
    (h : ∀ z : ℂ, z ≠ 0 → f.eval z = g.eval z) : f = g := by
  by_contra hne
  have hinf : Set.Infinite {z : ℂ | (f - g).eval z = 0} :=
    Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ))
      (fun a b hab ↦ Nat.succ.inj (Nat.cast_injective hab)) fun n ↦ by
        rw [Set.mem_ofPred_eq, eval_sub, sub_eq_zero]
        exact h _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
  exact hinf ((f - g).roots.toFinset.finite_toSet.subset fun z hz ↦
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (sub_ne_zero.mpr hne)).mpr hz))

theorem polyRev_mul {m₁ m₂ : ℕ} {f g : Polynomial ℂ}
    (hf : f.natDegree ≤ m₁) (hg : g.natDegree ≤ m₂) :
    polyRev (m₁ + m₂) (f * g) = polyRev m₁ f * polyRev m₂ g :=
  poly_eq_of_eval_eq_ne_zero fun z hz ↦ by
    rw [polyRev_eval (Polynomial.natDegree_mul_le.trans (add_le_add hf hg)) hz, eval_mul, eval_mul,
      polyRev_eval hf hz, polyRev_eval hg hz, pow_add]; ring

theorem natDegree_X_mul_derivative_le {m : ℕ} {f : Polynomial ℂ} (hf : f.natDegree ≤ m) :
    (X * f.derivative).natDegree ≤ m := by
  by_cases hd : f.derivative = 0
  · simp [hd]
  · have h1 : (X * f.derivative).natDegree ≤ 1 + f.derivative.natDegree := by
      simpa using Polynomial.natDegree_mul_le (p := X) (q := f.derivative)
    have h2 := Polynomial.natDegree_derivative_lt (p := f) fun h0 ↦ by
      rw [Polynomial.eq_C_of_natDegree_eq_zero h0, derivative_C] at hd; exact hd rfl
    omega

theorem polyRev_X_mul_derivative {m : ℕ} {f : Polynomial ℂ} (hf : f.natDegree ≤ m) :
    polyRev m (X * f.derivative) = C (m : ℂ) * polyRev m f - X * (polyRev m f).derivative := by
  refine poly_eq_of_eval_eq_ne_zero fun z hz ↦ ?_
  have h1 := (hasDerivAt_pow m z).mul ((f.hasDerivAt z⁻¹).comp z (hasDerivAt_inv hz))
  have heq : (fun w : ℂ ↦ (polyRev m f).eval w) =ᶠ[𝓝 z] (fun w : ℂ ↦ w ^ m * f.eval w⁻¹) := by
    filter_upwards [isOpen_ne.mem_nhds hz] with w hw; exact polyRev_eval hf hw
  have hderiv := (((polyRev m f).hasDerivAt z).congr_of_eventuallyEq heq.symm).unique h1
  dsimp only [Function.comp_def] at hderiv
  rw [polyRev_eval (natDegree_X_mul_derivative_le hf) hz, eval_sub, eval_mul, eval_mul, eval_C,
    eval_X, polyRev_eval hf hz, eval_mul, eval_X, hderiv]
  cases m with
  | zero =>
    rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hf), derivative_C]; simp
  | succ m => rw [Nat.add_sub_cancel]; field_simp [hz]; ring

private theorem splits_complex (f : Polynomial ℂ) : f.Splits := by
  simpa using IsAlgClosed.splits_domain (f := RingHom.id ℂ) f

theorem mem_numberOp_of_eq {v w : ell2} (h : ∀ n : ℕ, (n : ℂ) * v n = w n) :
    ∃ hv : v ∈ numberOp.domain, numberOp ⟨v, hv⟩ = w := by
  have hv : v ∈ numberOp.domain := by
    rw [numberOp_def, MeasureTheory.lpDiagonalOp_domain,
      MeasureTheory.mem_lpDiagonalOpDomain_iff_summable]
    simpa only [← mul_pow, ← norm_mul, h] using ell2_summable_norm_sq w
  exact ⟨hv, by ext n; exact h n⟩

theorem numberOp_polyEvalL_comm_coord (q : Polynomial ℂ) {φ : ell2}
    (hφ : φ ∈ numberOp.domain) (n : ℕ) :
    (n : ℂ) * polyEvalL q φ n - polyEvalL q (numberOp ⟨φ, hφ⟩) n =
      -((leftShift * polyEvalL q.derivative) φ n) := by
  induction q using Polynomial.induction_on' with
  | add p r hp hr =>
    simp only [polyEvalL, map_add, add_apply, lp.coeFn_add, Pi.add_apply, mul_add] at hp hr ⊢
    linear_combination hp + hr
  | monomial k c =>
    have hL : ∀ v : ell2, polyEvalL (monomial k c) v n = c * v (n + k) := fun v ↦ by
      rw [polyEvalL, aeval_monomial_eq, smul_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
        leftShift_pow_apply]
    rw [hL, hL, numberOp_apply]
    cases k with
    | zero => simp [polyEvalL]; ring
    | succ k =>
      rw [Polynomial.derivative_monomial, polyEvalL, aeval_monomial_eq, mul_apply_eq_comp,
        leftShift_apply, smul_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
        leftShift_pow_apply, show n + 1 + (k + 1 - 1) = n + (k + 1) by omega]; push_cast; ring

theorem numberOp_polyEvalR_comm_coord (q : Polynomial ℂ) {φ : ell2}
    (hφ : φ ∈ numberOp.domain) (n : ℕ) :
    (n : ℂ) * polyEvalR q φ n - polyEvalR q (numberOp ⟨φ, hφ⟩) n =
      (rightShift * polyEvalR q.derivative) φ n := by
  induction q using Polynomial.induction_on' with
  | add p r hp hr =>
    simp only [polyEvalR, map_add, add_apply, lp.coeFn_add, Pi.add_apply, mul_add] at hp hr ⊢
    linear_combination hp + hr
  | monomial k c =>
    have hR : ∀ v : ell2,
        polyEvalR (monomial k c) v n = c * (if k ≤ n then v (n - k) else 0) := fun v ↦ by
      rw [polyEvalR, aeval_monomial_eq, smul_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
        rightShift_pow_apply]
    rw [hR, hR]
    cases k with
    | zero => simp [polyEvalR]; ring
    | succ k =>
      rw [Polynomial.derivative_monomial, polyEvalR, aeval_monomial_eq, mul_apply_eq_comp,
        smul_apply]
      cases n with
      | zero => simp
      | succ m =>
        rw [rightShift_apply_succ, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, rightShift_pow_apply]
        split_ifs with h1 h2
        · rw [numberOp_apply, Nat.add_sub_add_right, Nat.add_sub_cancel,
            Nat.cast_sub (by omega : k ≤ m)]
          push_cast; ring
        · omega
        · omega
        · ring

private theorem opLog_congr {A B : ell2 →L[ℂ] ell2} (h : A = B) {x : ell2}
    (hx : x ∈ (opLog (A.toLinearMap.toPMap ⊤)).domain) :
    opLog (A.toLinearMap.toPMap ⊤) ⟨x, hx⟩ = opLog (B.toLinearMap.toPMap ⊤) ⟨x, h ▸ hx⟩ := by
  subst h; rfl

private theorem opLog_oneSub_eq (B : ell2 →L[ℂ] ell2) :
    opLog ((ContinuousLinearMap.id ℂ ell2 - B).toLinearMap.toPMap ⊤) =
      opSeries (fun k ↦ (-(((k + 1 : ℕ) : ℂ)⁻¹) • (B ^ (k + 1))).toLinearMap.toPMap ⊤) := by
  have h1 : oneSubOp ((ContinuousLinearMap.id ℂ ell2 - B).toLinearMap.toPMap ⊤) =
      B.toLinearMap.toPMap ⊤ :=
    LinearPMap.ext (by simp) fun x _ _ ↦ by change x - (x - B x) = B x; abel
  have hpow : ∀ k : ℕ, (B.toLinearMap.toPMap ⊤).pow k = (B ^ k).toLinearMap.toPMap ⊤ := fun k ↦ by
    induction k with
    | zero => rw [LinearPMap.pow_zero, pow_zero]; rfl
    | succ k ih =>
      have hdom : ((B.toLinearMap.toPMap ⊤).pow (k + 1)).domain = ⊤ := by
        rw [LinearPMap.pow_domain, eq_top_iff]; intro x _
        rw [LinearPMap.mem_domainPow_succ]
        have h := congrArg LinearPMap.domain ih; rw [LinearPMap.pow_domain] at h
        exact ⟨trivial, by simp [h]⟩
      refine LinearPMap.ext hdom fun x _ _ ↦ ?_
      rw [LinearPMap.pow_succ_apply]
      have hx' : B x ∈ ((B.toLinearMap.toPMap ⊤).pow k).domain := by rw [ih]; trivial
      have hst : (B.toLinearMap.toPMap ⊤).pow k ⟨B x, hx'⟩ = (B ^ k) (B x) :=
        (congrArg (fun T : ell2 →ₗ.[ℂ] ell2 ↦
          ∀ h : B x ∈ T.domain, T ⟨B x, h⟩ = (B ^ k) (B x)) ih).mpr (fun _ ↦ rfl) hx'
      change (B.toLinearMap.toPMap ⊤).pow k ⟨B x, hx'⟩ = (B ^ (k + 1)) x
      rw [hst, pow_succ, mul_apply_eq_comp]
  change opSeries (fun k ↦ (-(((k + 1 : ℕ) : ℂ)⁻¹)) •
    (oneSubOp ((ContinuousLinearMap.id ℂ ell2 - B).toLinearMap.toPMap ⊤)).pow (k + 1)) = _
  congr 1; funext k; rw [h1, hpow]; exact LinearPMap.ext rfl fun _ _ _ ↦ rfl

theorem mem_opLog_oneSub_iff (B : ell2 →L[ℂ] ell2) (φ : ell2) :
    φ ∈ (opLog ((ContinuousLinearMap.id ℂ ell2 - B).toLinearMap.toPMap ⊤)).domain ↔
      ∃ L : ell2, Tendsto
        (fun K : ℕ ↦ ∑ k ∈ Finset.range K, (-(((k + 1 : ℕ) : ℂ)⁻¹)) • (B ^ (k + 1)) φ)
        atTop (𝓝 L) := by
  rw [opLog_oneSub_eq, opSeries_domain, mem_opSeriesDomain_iff]
  exact ⟨fun ⟨_, L, hL⟩ ↦ ⟨L, hL⟩, fun ⟨L, hL⟩ ↦ ⟨fun _ ↦ trivial, L, hL⟩⟩

theorem tendsto_opLog_oneSub (B : ell2 →L[ℂ] ell2)
    (φ : (opLog ((ContinuousLinearMap.id ℂ ell2 - B).toLinearMap.toPMap ⊤)).domain) :
    Tendsto (fun K : ℕ ↦ ∑ k ∈ Finset.range K, (-(((k + 1 : ℕ) : ℂ)⁻¹)) • (B ^ (k + 1)) φ.1)
      atTop (𝓝 (opLog ((ContinuousLinearMap.id ℂ ell2 - B).toLinearMap.toPMap ⊤) φ)) := by
  obtain ⟨L, hL⟩ := (mem_opLog_oneSub_iff B φ.1).mp φ.2
  have hval : opLog ((ContinuousLinearMap.id ℂ ell2 - B).toLinearMap.toPMap ⊤) φ = L := by
    have hc : ∀ (T : ell2 →ₗ.[ℂ] ell2)
        (hT : opLog ((ContinuousLinearMap.id ℂ ell2 - B).toLinearMap.toPMap ⊤) = T)
        (hm : φ.1 ∈ T.domain),
        opLog ((ContinuousLinearMap.id ℂ ell2 - B).toLinearMap.toPMap ⊤) φ = T ⟨φ.1, hm⟩ := by
      rintro _ rfl _; rfl
    rw [hc _ (opLog_oneSub_eq B) (opLog_oneSub_eq B ▸ φ.2)]
    exact opSeries_apply_eq
      (T := fun k ↦ (-(((k + 1 : ℕ) : ℂ)⁻¹) • (B ^ (k + 1))).toLinearMap.toPMap ⊤)
      (hdom := fun _ ↦ trivial) hL
  rwa [hval]

theorem opYp_injective_of_tendsto {p : Polynomial ℂ}
    (hlim : ∀ v : ell2, Tendsto (fun k : ℕ ↦ (polyEvalL p ^ k) v) atTop (𝓝 0)) :
    Function.Injective (opYp p) := by
  rw [injective_iff_map_eq_zero]; intro v hv
  have hfix : polyEvalL p v = v := (sub_eq_zero.mp hv).symm
  have hpow : ∀ k : ℕ, (polyEvalL p ^ k) v = v := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', mul_apply_eq_comp, ih, hfix]
  exact tendsto_nhds_unique (tendsto_const_nhds.congr fun k ↦ (hpow k).symm) (hlim v)

theorem polyEvalR_apply_coord (H : Polynomial ℂ) (ψ : ell2) (n : ℕ) :
    polyEvalR H ψ n =
      ∑ k ∈ Finset.range (H.natDegree + 1), H.coeff k * (if k ≤ n then ψ (n - k) else 0) := by
  conv_lhs => rw [H.as_sum_range_C_mul_X_pow]
  simp only [polyEvalR, map_sum, aeval_C_mul, aeval_X_pow, FunLike.coe_sum, Finset.sum_apply,
    lp.coeFn_sum, smul_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, rightShift_pow_apply]

theorem polyEvalR_injective_of_ne_zero {H : Polynomial ℂ} (hH : H ≠ 0) :
    Function.Injective (polyEvalR H) := by
  classical
  rw [injective_iff_map_eq_zero]; intro ψ hψ; by_contra hne
  have hψex : ∃ n : ℕ, ψ n ≠ 0 := by
    by_contra h; push Not at h; exact hne (by ext n; exact h n)
  have hHex : ∃ k : ℕ, H.coeff k ≠ 0 := by
    by_contra h; push Not at h; exact hH (by ext k; simpa using h k)
  let n₀ := Nat.find hψex; let k₀ := Nat.find hHex
  have hval : polyEvalR H ψ (n₀ + k₀) = H.coeff k₀ * ψ n₀ := by
    rw [polyEvalR_apply_coord, Finset.sum_eq_single k₀]
    · simp
    · intro k _ hkne
      rcases lt_or_gt_of_ne hkne with hlt | hgt
      · have h0 : H.coeff k = 0 := by have := Nat.find_min hHex hlt; push Not at this; exact this
        rw [h0, zero_mul]
      · by_cases hle : k ≤ n₀ + k₀
        · have h0 : ψ (n₀ + k₀ - k) = 0 := by
            have := Nat.find_min hψex (show n₀ + k₀ - k < n₀ by omega)
            push Not at this; exact this
          simp [hle, h0]
        · simp [hle]
    · exact fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le
        (Polynomial.le_natDegree_of_ne_zero (Nat.find_spec hHex)))) hnot
  exact mul_ne_zero (Nat.find_spec hHex) (Nat.find_spec hψex) (hval.symm.trans (by rw [hψ]; rfl))

/-! ### 2. Lemma 5.11, Theorem 5.12, and Corollary 5.13 -/

private theorem numberOp_opLog_oneSub_comm_coord {B D : ell2 →L[ℂ] ell2} {φ ψ : ell2}
    (hψ : (ContinuousLinearMap.id ℂ ell2 - B) ψ = φ) (hφN : φ ∈ numberOp.domain)
    (hφL : φ ∈ (opLog ((ContinuousLinearMap.id ℂ ell2 - B).toLinearMap.toPMap ⊤)).domain)
    (hNφL : numberOp ⟨φ, hφN⟩ ∈
      (opLog ((ContinuousLinearMap.id ℂ ell2 - B).toLinearMap.toPMap ⊤)).domain) (n : ℕ)
    (hcomm : ∀ k : ℕ, (n : ℂ) * (B ^ (k + 1)) φ n - (B ^ (k + 1)) (numberOp ⟨φ, hφN⟩) n =
      -(((k + 1 : ℕ) : ℂ) * (D * B ^ k) φ n))
    (htail : Tendsto (fun K : ℕ ↦ D ((B ^ K) ψ) n) atTop (𝓝 0)) :
    (n : ℂ) * opLog ((ContinuousLinearMap.id ℂ ell2 - B).toLinearMap.toPMap ⊤) ⟨φ, hφL⟩ n -
        opLog ((ContinuousLinearMap.id ℂ ell2 - B).toLinearMap.toPMap ⊤)
          ⟨numberOp ⟨φ, hφN⟩, hNφL⟩ n = D ψ n := by
  let ev := lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 n
  have hdiff := ((continuous_const (y := (n : ℂ)).mul ev.continuous).continuousAt.tendsto.comp
    (tendsto_opLog_oneSub B ⟨φ, hφL⟩)).sub
    (ev.continuous.continuousAt.tendsto.comp (tendsto_opLog_oneSub B ⟨numberOp ⟨φ, hφN⟩, hNφL⟩))
  have htele : ∀ K : ℕ,
      (n : ℂ) * (∑ k ∈ Finset.range K, (-(((k + 1 : ℕ) : ℂ)⁻¹)) • (B ^ (k + 1)) φ) n -
        (∑ k ∈ Finset.range K, (-(((k + 1 : ℕ) : ℂ)⁻¹)) • (B ^ (k + 1)) (numberOp ⟨φ, hφN⟩)) n =
      D ψ n - D ((B ^ K) ψ) n := fun K ↦ by
    simp only [lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hterm : ∀ k : ℕ,
        (n : ℂ) * (-(((k + 1 : ℕ) : ℂ)⁻¹) * (B ^ (k + 1)) φ n) -
          -(((k + 1 : ℕ) : ℂ)⁻¹) * (B ^ (k + 1)) (numberOp ⟨φ, hφN⟩) n =
        D ((B ^ k) ψ) n - D ((B ^ (k + 1)) ψ) n := fun k ↦ by
      have hk0 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      calc _ = -(((k + 1 : ℕ) : ℂ)⁻¹) *
              ((n : ℂ) * (B ^ (k + 1)) φ n - (B ^ (k + 1)) (numberOp ⟨φ, hφN⟩) n) := by ring
        _ = (D * B ^ k) φ n := by rw [hcomm k]; field_simp [hk0]
        _ = D ((B ^ k) ψ) n - D ((B ^ (k + 1)) ψ) n := by
              rw [← hψ, sub_apply, ContinuousLinearMap.id_apply, mul_apply_eq_comp, map_sub,
                map_sub, lp.coeFn_sub, Pi.sub_apply, pow_succ, mul_apply_eq_comp]
    simp_rw [hterm]
    simpa only [pow_zero, one_apply_eq_self] using
      Finset.sum_range_sub' (fun k ↦ D ((B ^ k) ψ) n) K
  have hsub : Tendsto (fun K : ℕ ↦ D ψ n - D ((B ^ K) ψ) n) atTop (𝓝 (D ψ n)) := by
    simpa using (tendsto_const_nhds (x := D ψ n)).sub htail
  exact tendsto_nhds_unique hdiff (hsub.congr fun K ↦ (htele K).symm)

private theorem polyEvalL_pow_adjoint (p : Polynomial ℂ) (k : ℕ) :
    ContinuousLinearMap.adjoint (polyEvalL p ^ k) = polyEvalR (polyConj p) ^ k := by
  have h1 : polyEvalL (p ^ k) = polyEvalL p ^ k := map_pow (Polynomial.aeval leftShift) p k
  have h2 : polyEvalR (polyConj p ^ k) = polyEvalR (polyConj p) ^ k :=
    map_pow (Polynomial.aeval rightShift) (polyConj p) k
  rw [← h1, polyEvalL_adjoint, polyConj, Polynomial.map_pow, ← polyConj, h2]

private theorem numberOp_opLog_opYp_comm_coord {p : Polynomial ℂ}
    (hlim : ∀ v : ell2, Tendsto (fun k : ℕ ↦ (polyEvalL p ^ k) v) atTop (𝓝 0))
    {φ ψ : ell2} (hψ : opYp p ψ = φ) (hφN : φ ∈ numberOp.domain)
    (hφL : φ ∈ (opLog ((opYp p).toLinearMap.toPMap ⊤)).domain)
    (hNφL : numberOp ⟨φ, hφN⟩ ∈ (opLog ((opYp p).toLinearMap.toPMap ⊤)).domain) (n : ℕ) :
    (n : ℂ) * opLog ((opYp p).toLinearMap.toPMap ⊤) ⟨φ, hφL⟩ n -
        opLog ((opYp p).toLinearMap.toPMap ⊤) ⟨numberOp ⟨φ, hφN⟩, hNφL⟩ n =
      (leftShift * polyEvalL p.derivative) ψ n := by
  refine numberOp_opLog_oneSub_comm_coord hψ hφN hφL hNφL n (fun k ↦ ?_) ?_
  · have h := numberOp_polyEvalL_comm_coord (p ^ (k + 1)) hφN n
    have hmul : polyEvalL (p.derivative * p ^ k) = polyEvalL p.derivative * polyEvalL p ^ k := by
      rw [polyEvalL, map_mul, map_pow]; rfl
    rw [show polyEvalL (p ^ (k + 1)) = polyEvalL p ^ (k + 1) from map_pow _ _ _,
      show (p ^ (k + 1)).derivative = C ((k + 1 : ℕ) : ℂ) * (p.derivative * p ^ k) by
        rw [Polynomial.derivative_pow]; simp only [Nat.add_sub_cancel]; ring,
      polyEvalL_C_mul, hmul, mul_smul_comm, ← mul_assoc, smul_apply, lp.coeFn_smul, Pi.smul_apply,
      smul_eq_mul] at h
    exact h
  · have hc := ((lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 n).comp
      (leftShift * polyEvalL p.derivative)).continuous.continuousAt.tendsto.comp (hlim ψ)
    rw [map_zero] at hc; exact hc

private theorem numberOp_opLog_opYpAdj_comm_coord {p : Polynomial ℂ}
    (hlim : ∀ v : ell2, Tendsto (fun k : ℕ ↦ (polyEvalL p ^ k) v) atTop (𝓝 0))
    {φ ψ : ell2} (hψ : opYpAdj p ψ = φ) (hφN : φ ∈ numberOp.domain)
    (hφL : φ ∈ (opLog ((opYpAdj p).toLinearMap.toPMap ⊤)).domain)
    (hNφL : numberOp ⟨φ, hφN⟩ ∈ (opLog ((opYpAdj p).toLinearMap.toPMap ⊤)).domain) (n : ℕ) :
    (n : ℂ) * opLog ((opYpAdj p).toLinearMap.toPMap ⊤) ⟨φ, hφL⟩ n -
        opLog ((opYpAdj p).toLinearMap.toPMap ⊤) ⟨numberOp ⟨φ, hφN⟩, hNφL⟩ n =
      -((rightShift * polyEvalR (polyConj p).derivative) ψ n) := by
  let q := polyConj p
  rw [opLog_congr (opYpAdj_eq p) hφL, opLog_congr (opYpAdj_eq p) hNφL]
  have hres := numberOp_opLog_oneSub_comm_coord (B := polyEvalR q)
    (D := -(rightShift * polyEvalR q.derivative)) (by rwa [← opYpAdj_eq]) hφN
    (opYpAdj_eq p ▸ hφL) (opYpAdj_eq p ▸ hNφL) n (fun k ↦ ?_) ?_
  · simpa using hres
  · have h := numberOp_polyEvalR_comm_coord (q ^ (k + 1)) hφN n
    have hmul : polyEvalR (q.derivative * q ^ k) = polyEvalR q.derivative * polyEvalR q ^ k := by
      rw [polyEvalR, map_mul, map_pow]; rfl
    rw [show polyEvalR (q ^ (k + 1)) = polyEvalR q ^ (k + 1) from map_pow _ _ _,
      show (q ^ (k + 1)).derivative = C ((k + 1 : ℕ) : ℂ) * (q.derivative * q ^ k) by
        rw [Polynomial.derivative_pow]; simp only [Nat.add_sub_cancel]; ring,
      polyEvalR_C_mul, hmul, mul_smul_comm, ← mul_assoc] at h
    rw [h, neg_mul, neg_apply, lp.coeFn_neg, Pi.neg_apply, smul_apply, lp.coeFn_smul,
      Pi.smul_apply, smul_eq_mul, mul_neg, neg_neg]
  · have hadj : ∀ K : ℕ, (-(rightShift * polyEvalR q.derivative)) ((polyEvalR q ^ K) ψ) n =
        -⟪(polyEvalL p ^ K) ((polyEvalL p.derivative * leftShift) (xi n)), ψ⟫_ℂ := fun K ↦ by
      rw [neg_apply, lp.coeFn_neg, Pi.neg_apply, ← inner_xi_apply, ← mul_apply_eq_comp,
        ← ContinuousLinearMap.adjoint_inner_left]
      congr 1; apply congrArg (fun u : ell2 ↦ ⟪u, ψ⟫_ℂ)
      have hK : ContinuousLinearMap.adjoint (polyEvalR q ^ K) = polyEvalL p ^ K := by
        rw [← polyEvalL_pow_adjoint, ContinuousLinearMap.adjoint_adjoint]
      have hD : ContinuousLinearMap.adjoint (rightShift * polyEvalR q.derivative) =
          polyEvalL p.derivative * leftShift :=
        (ContinuousLinearMap.adjoint_comp rightShift (polyEvalR q.derivative)).trans (by
          rw [polyEvalR_adjoint, rightShift_adjoint, polyConj_derivative, polyConj_polyConj]; rfl)
      have hC := (ContinuousLinearMap.adjoint_comp (rightShift * polyEvalR q.derivative)
        (polyEvalR q ^ K)).trans (by rw [hK, hD])
      exact congrArg (fun T : ell2 →L[ℂ] ell2 ↦ T (xi n)) hC
    simp_rw [hadj]
    have hc : Continuous (fun v : ell2 ↦ -⟪v, ψ⟫_ℂ) := (continuous_id.inner continuous_const).neg
    have ht := hc.continuousAt.tendsto.comp (hlim ((polyEvalL p.derivative * leftShift) (xi n)))
    rw [inner_zero_left, neg_zero] at ht; exact ht

/-- **Lemma 5.11(1)** (`\label{tera1}`, eq. `\label{l1}`): `[N, log Y_p] φ = L p'(L) ψ`. -/
theorem lemma_5_8_left {p : Polynomial ℂ}
    (hlim : ∀ v : ell2, Tendsto (fun k : ℕ ↦ (polyEvalL p ^ k) v) atTop (𝓝 0))
    (φ : (opComm numberOp (opLog ((opYp p).toLinearMap.toPMap ⊤))).domain)
    {ψ : ell2} (hψ : opYp p ψ = φ.1) :
    opComm numberOp (opLog ((opYp p).toLinearMap.toPMap ⊤)) φ =
      (leftShift * polyEvalL p.derivative) ψ := by
  obtain ⟨⟨hφL, hLφN⟩, ⟨hφN, hNφL⟩⟩ := mem_opComm_domain_iff.mp φ.2
  ext n; simpa only [opComm_apply hφL hLφN hφN hNφL, lp.coeFn_sub, Pi.sub_apply, numberOp_apply]
    using numberOp_opLog_opYp_comm_coord hlim hψ hφN hφL hNφL n

/-- **Lemma 5.11(2)** (`\label{tera1}`, corrected eq. `\label{l2}` for complex polynomials). -/
theorem lemma_5_8_right {p : Polynomial ℂ}
    (hlim : ∀ v : ell2, Tendsto (fun k : ℕ ↦ (polyEvalL p ^ k) v) atTop (𝓝 0))
    (φ : (opComm numberOp (opLog ((opYpAdj p).toLinearMap.toPMap ⊤))).domain)
    {ψ : ell2} (hψ : opYpAdj p ψ = φ.1) :
    opComm numberOp (opLog ((opYpAdj p).toLinearMap.toPMap ⊤)) φ =
      -((rightShift * polyEvalR (polyConj p).derivative) ψ) := by
  obtain ⟨⟨hφL, hLφN⟩, ⟨hφN, hNφL⟩⟩ := mem_opComm_domain_iff.mp φ.2
  ext n; simpa only [opComm_apply hφL hLφN hφN hNφL, lp.coeFn_sub, Pi.sub_apply, numberOp_apply,
    lp.coeFn_neg, Pi.neg_apply] using numberOp_opLog_opYpAdj_comm_coord hlim hψ hφN hφL hNφL n

/-- **Lemma 5.11(2)** specialized to real-coefficient polynomials (`polyConj p = p`). -/
theorem lemma_5_8_right_real {p : Polynomial ℂ} (hreal : polyConj p = p)
    (hlim : ∀ v : ell2, Tendsto (fun k : ℕ ↦ (polyEvalL p ^ k) v) atTop (𝓝 0))
    (φ : (opComm numberOp (opLog ((opYpAdj p).toLinearMap.toPMap ⊤))).domain)
    {ψ : ell2} (hψ : opYpAdj p ψ = φ.1) :
    opComm numberOp (opLog ((opYpAdj p).toLinearMap.toPMap ⊤)) φ =
      -((rightShift * polyEvalR p.derivative) ψ) := by
  simpa [hreal] using lemma_5_8_right hlim φ hψ

/-- The root-factor operator `∏_{α ∈ roots(1 - p)} (α L* - 1)` of Theorem 5.12 (`\label{N_fL}`). -/
def polyFactorOp (p : Polynomial ℂ) : ell2 →L[ℂ] ell2 :=
  polyEvalR (((1 - p).roots.map (fun α ↦ C α * X - 1)).prod)

private theorem polyRev_multiset_linear (s : Multiset ℂ) :
    (s.map (fun α ↦ C α - X)).prod.natDegree ≤ s.card ∧
      polyRev s.card (s.map (fun α ↦ C α - X)).prod = (s.map (fun α ↦ C α * X - 1)).prod := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨by simp, by simp [polyRev]⟩
  | cons α s ih =>
    have h1 : (C α - X).natDegree ≤ 1 := by simpa using Polynomial.natDegree_sub_le (C α) X
    have hrev1 : polyRev 1 (C α - X) = C α * X - 1 := by
      simp [polyRev, Finset.sum_range_succ]; ring
    refine ⟨by simpa [Nat.add_comm] using
      Polynomial.natDegree_mul_le.trans (add_le_add h1 ih.1), ?_⟩
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
    rw [Nat.add_comm, polyRev_mul h1 ih.1, hrev1, ih.2]

theorem polyFactorOp_eq_list_prod {p : Polynomial ℂ} {l : List ℂ}
    (hl : (l : Multiset ℂ) = (1 - p).roots) :
    polyFactorOp p = (l.map (fun α ↦ α • rightShift - ContinuousLinearMap.id ℂ ell2)).prod := by
  rw [polyFactorOp, ← hl, Multiset.map_coe, Multiset.prod_coe, polyEvalR, map_list_prod,
    List.map_map]
  exact congrArg List.prod (List.map_congr_left fun α _ ↦ by
    simp [Algebra.algebraMap_eq_smul_one]; rfl)

theorem list_left_mul_rightShift_pow (l : List ℂ) :
    (l.map (fun α ↦ α • ContinuousLinearMap.id ℂ ell2 - leftShift)).prod *
        rightShift ^ l.length =
      (l.map (fun α ↦ α • rightShift - ContinuousLinearMap.id ℂ ell2)).prod := by
  have hL : (l.map (fun α ↦ α • ContinuousLinearMap.id ℂ ell2 - leftShift)).prod =
      polyEvalL (((l : Multiset ℂ).map (fun α ↦ C α - X)).prod) := by
    rw [Multiset.map_coe, Multiset.prod_coe, polyEvalL, map_list_prod, List.map_map]
    exact congrArg List.prod (List.map_congr_left fun α _ ↦ by
      simp [Algebra.algebraMap_eq_smul_one]; rfl)
  have hR : (l.map (fun α ↦ α • rightShift - ContinuousLinearMap.id ℂ ell2)).prod =
      polyEvalR (((l : Multiset ℂ).map (fun α ↦ C α * X - 1)).prod) := by
    rw [Multiset.map_coe, Multiset.prod_coe, polyEvalR, map_list_prod, List.map_map]
    exact congrArg List.prod (List.map_congr_left fun α _ ↦ by
      simp [Algebra.algebraMap_eq_smul_one]; rfl)
  have hrev := polyRev_multiset_linear (l : Multiset ℂ)
  rw [show (l : Multiset ℂ).card = l.length from Multiset.coe_card l] at hrev
  rw [hL, hR, polyEvalL_mul_rightShift_pow hrev.1, hrev.2]

private theorem poly_one_sub_identities {p : Polynomial ℂ} (hm : 1 ≤ p.natDegree)
    (hroots : ∀ z : ℂ, 1 - p.eval z = 0 → ‖z‖ = 1) :
    (1 - p).natDegree = p.natDegree ∧
      (-1 : ℂ) ^ p.natDegree * (1 - p).leadingCoeff ≠ 0 ∧
      polyRev p.natDegree (1 - p) = C ((-1 : ℂ) ^ p.natDegree * (1 - p).leadingCoeff) *
        ((1 - p).roots.map (fun α ↦ C α * X - 1)).prod ∧
      (1 - p).roots.prod / conj (1 - p).leadingCoeff ≠ 0 ∧
      ((1 - p).roots.map (fun α ↦ C α * X - 1)).prod =
        C ((1 - p).roots.prod / conj (1 - p).leadingCoeff) * polyConj (1 - p) := by
  set r := 1 - p; set c := (-1 : ℂ) ^ p.natDegree * r.leadingCoeff
  set u := r.roots.prod / conj r.leadingCoeff
  have hrdeg : r.natDegree = p.natDegree := by
    change (1 - p).natDegree = p.natDegree
    rw [sub_eq_add_neg, add_comm, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_neg p
    · rw [Polynomial.natDegree_neg, Polynomial.natDegree_one]; omega
  have hrne : r ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hrdeg; omega
  have hlc : r.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hrne
  have hclc : conj r.leadingCoeff ≠ 0 := (map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr hlc
  have hsp := splits_complex r
  have hcard : r.roots.card = p.natDegree := by rw [← hrdeg, hsp.natDegree_eq_card_roots]
  have hrev_r : polyRev p.natDegree r = C c * (r.roots.map (fun α ↦ C α * X - 1)).prod := by
    have hmap : r.roots.map (fun α ↦ X - C α) = r.roots.map (fun α ↦ C (-1 : ℂ) * (C α - X)) :=
      Multiset.map_congr rfl fun α _ ↦ by simp [sub_eq_add_neg, add_comm]
    have heq : r = C c * (r.roots.map (fun α ↦ C α - X)).prod := by
      conv_lhs => rw [hsp.eq_prod_roots]
      rw [hmap, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, ← map_pow,
        hcard, ← mul_assoc, ← map_mul, mul_comm r.leadingCoeff]
    have hlin := polyRev_multiset_linear r.roots
    conv_lhs => rw [heq, ← hcard, show r.roots.card = 0 + r.roots.card by omega]
    rw [polyRev_mul (Polynomial.natDegree_C c).le hlin.1, hlin.2]; simp [polyRev]
  have hnorm_root : ∀ α ∈ r.roots, ‖α‖ = 1 := fun α hα ↦
    hroots α (by simpa [r] using (Polynomial.mem_roots hrne).mp hα)
  have hprod_ne : r.roots.prod ≠ 0 := fun h0 ↦ by
    have := hnorm_root 0 (Multiset.prod_eq_zero_iff.mp h0); norm_num at this
  have hconj_r : polyConj r = C (conj r.leadingCoeff) *
      (r.roots.map (fun α ↦ X - C (conj α))).prod := by
    conv_lhs => rw [hsp.eq_prod_roots]
    simp only [polyConj, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_multiset_prod,
      Multiset.map_map]
    congr 2; exact Multiset.map_congr rfl fun α _ ↦ by simp
  have hF_conj : (r.roots.map (fun α ↦ C α * X - 1)).prod = C u * polyConj r := by
    have h1 : r.roots.map (fun α ↦ C α * X - 1) =
        r.roots.map (fun α ↦ C α * (X - C (conj α))) :=
      Multiset.map_congr rfl fun α hα ↦ by
        have hα1 : α * conj α = 1 := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm_root α hα]; simp
        rw [mul_sub, ← map_mul, hα1, map_one]
    rw [h1, Multiset.prod_map_mul, ← map_multiset_prod C, hconj_r, ← mul_assoc, ← map_mul]
    congr 1; dsimp only [u]; field_simp [hclc]
  exact ⟨hrdeg, mul_ne_zero (pow_ne_zero _ (by norm_num)) hlc, hrev_r,
    div_ne_zero hprod_ne hclc, hF_conj⟩

theorem opComm_smul_domain {c : ℂ} (hc : c ≠ 0) (B : ell2 →ₗ.[ℂ] ell2) :
    (opComm numberOp (c • B)).domain = (opComm numberOp B).domain := by
  ext x; simp only [mem_opComm_domain_iff]
  refine and_congr ⟨fun ⟨hx, hBx⟩ ↦ ⟨hx, ?_⟩, fun ⟨hx, hBx⟩ ↦ ⟨hx, numberOp.domain.smul_mem c hBx⟩⟩
    Iff.rfl
  simpa [LinearPMap.smul_apply, smul_smul, inv_mul_cancel₀ hc] using
    numberOp.domain.smul_mem c⁻¹ hBx

private theorem opComm_smul_apply (c : ℂ) (B : ell2 →ₗ.[ℂ] ell2)
    (x : (opComm numberOp B).domain) (hx : x.1 ∈ (opComm numberOp (c • B)).domain) :
    opComm numberOp (c • B) ⟨x.1, hx⟩ = c • opComm numberOp B x := by
  obtain ⟨⟨hxB, hBxN⟩, ⟨hxN, hNxB⟩⟩ := mem_opComm_domain_iff.mp x.2
  ext n
  change (numberOp ⟨c • B ⟨x.1, hxB⟩, numberOp.domain.smul_mem c hBxN⟩ -
      c • B ⟨numberOp ⟨x.1, hxN⟩, hNxB⟩) n =
    (c • (numberOp ⟨B ⟨x.1, hxB⟩, hBxN⟩ - B ⟨numberOp ⟨x.1, hxN⟩, hNxB⟩)) n
  simp only [lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, numberOp_apply]
  ring

theorem opComm_numberOp_opXp_on_polyFactorOp {p : Polynomial ℂ} (hm : 1 ≤ p.natDegree)
    (hlim : ∀ v : ell2, Tendsto (fun k : ℕ ↦ (polyEvalL p ^ k) v) atTop (𝓝 0))
    (hroots : ∀ z : ℂ, 1 - p.eval z = 0 → ‖z‖ = 1)
    (φ : ↥((LinearMap.range (polyFactorOp p).toLinearMap) ⊓ (opComm numberOp (opXp p)).domain)) :
    opComm numberOp ((Complex.I / (p.natDegree : ℂ)) • opXp p)
      ⟨φ.1, by
        rw [opComm_smul_domain (div_ne_zero Complex.I_ne_zero (Nat.cast_ne_zero.mpr (by omega)))]
        exact φ.2.2⟩ = (-Complex.I) • φ.1 := by
  obtain ⟨η, hη⟩ := φ.2.1; obtain ⟨⟨hφX, hXφN⟩, ⟨hφN, hNφX⟩⟩ := mem_opComm_domain_iff.mp φ.2.2
  have hm0 : (p.natDegree : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨hrdeg, hc, hrev_r, _, hF_conj⟩ := poly_one_sub_identities hm hroots
  set r := 1 - p; set c := (-1 : ℂ) ^ p.natDegree * r.leadingCoeff
  set u := r.roots.prod / conj r.leadingCoeff; set F := (r.roots.map (fun α ↦ C α * X - 1)).prod
  have hYp_id : opYp p * rightShift ^ p.natDegree = c • polyFactorOp p := by
    rw [show opYp p = polyEvalL r from by simp [opYp, polyEvalL, r]; rfl,
      polyEvalL_mul_rightShift_pow hrdeg.le, hrev_r, polyEvalR_C_mul]; rfl
  have hYpAdj_id : polyFactorOp p = u • opYpAdj p := by
    change polyEvalR F = u • opYpAdj p
    rw [hF_conj, polyEvalR_C_mul, show polyEvalR (polyConj r) = opYpAdj p from by
      rw [opYpAdj_eq]; simp [r, polyConj, polyEvalR]; rfl]
  have hψ₁ : opYp p (c⁻¹ • (rightShift ^ p.natDegree) η) = φ.1 := by
    rw [← hη, map_smul, ← mul_apply_eq_comp, hYp_id, smul_apply, smul_smul, inv_mul_cancel₀ hc,
      one_smul]; rfl
  have hψ₂ : opYpAdj p (u • η) = φ.1 := by rw [← hη, map_smul, hYpAdj_id]; rfl
  have hpoly_id : c⁻¹ • (leftShift * polyEvalL p.derivative * rightShift ^ p.natDegree) +
      u • (rightShift * polyEvalR (polyConj p).derivative) =
      (-(p.natDegree : ℂ)) • polyFactorOp p := by
    have hT1 : c⁻¹ • (leftShift * polyEvalL p.derivative * rightShift ^ p.natDegree) =
        polyEvalR (X * F.derivative - C (p.natDegree : ℂ) * F) := by
      have h1 : leftShift * polyEvalL p.derivative = polyEvalL (-(X * r.derivative)) := by
        rw [show p.derivative = -r.derivative by simp [r]]; simp [polyEvalL]
      rw [h1, polyEvalL_mul_rightShift_pow
        ((Polynomial.natDegree_neg _).le.trans (natDegree_X_mul_derivative_le hrdeg.le)),
        show polyRev p.natDegree (-(X * r.derivative)) = -polyRev p.natDegree (X * r.derivative) by
          simp [polyRev, Finset.sum_neg_distrib], polyRev_X_mul_derivative hrdeg.le, hrev_r]
      have hF : C c⁻¹ * (-(C (p.natDegree : ℂ) * (C c * F) - X * (C c * F).derivative)) =
          X * F.derivative - C (p.natDegree : ℂ) * F := by
        rw [derivative_C_mul]
        have hc1 : C c⁻¹ * C c = 1 := by rw [← map_mul, inv_mul_cancel₀ hc, map_one]
        calc _ = (C c⁻¹ * C c) * (X * F.derivative - C (p.natDegree : ℂ) * F) := by ring
          _ = _ := by rw [hc1, one_mul]
      rw [← hF, polyEvalR_C_mul]
    have hT2 : u • (rightShift * polyEvalR (polyConj p).derivative) =
        polyEvalR (-(X * F.derivative)) := by
      have hFder : F.derivative = -(C u * (polyConj p).derivative) := by
        rw [hF_conj, show polyConj r = 1 - polyConj p by simp [r, polyConj], derivative_C_mul,
          derivative_sub, derivative_one, zero_sub, mul_neg]
      rw [← show C u * (X * (polyConj p).derivative) = -(X * F.derivative) by rw [hFder]; ring,
        polyEvalR_C_mul]; simp [polyEvalR]
    rw [hT1, hT2, show polyEvalR (X * F.derivative - C (p.natDegree : ℂ) * F) +
        polyEvalR (-(X * F.derivative)) =
        polyEvalR (X * F.derivative - C (p.natDegree : ℂ) * F + -(X * F.derivative)) from
          (map_add (Polynomial.aeval rightShift) _ _).symm,
      show X * F.derivative - C (p.natDegree : ℂ) * F + -(X * F.derivative) =
        C (-(p.natDegree : ℂ)) * F by rw [map_neg]; ring, polyEvalR_C_mul]; rfl
  rw [opComm_smul_apply (Complex.I / (p.natDegree : ℂ)) (opXp p) ⟨φ.1, φ.2.2⟩]
  ext n
  have hL := numberOp_opLog_opYp_comm_coord hlim hψ₁ hφN hφX.1 hNφX.1 n
  have hR := numberOp_opLog_opYpAdj_comm_coord hlim hψ₂ hφN hφX.2 hNφX.2 n
  have hηeval := congrArg (fun T : ell2 →L[ℂ] ell2 ↦ T η n) hpoly_id
  simp only [add_apply, smul_apply, mul_apply_eq_comp, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul] at hηeval
  have hηn : polyFactorOp p η n = φ.1 n := congrArg (fun v : ell2 ↦ v n) hη
  rw [hηn] at hηeval
  have hXp_n : opComm numberOp (opXp p) ⟨φ.1, φ.2.2⟩ n = -((p.natDegree : ℂ) * φ.1 n) := by
    rw [opComm_apply hφX hXφN hφN hNφX, lp.coeFn_sub, Pi.sub_apply, numberOp_apply]
    have hsplit : (n : ℂ) * (opLog ((opYp p).toLinearMap.toPMap ⊤) ⟨φ.1, hφX.1⟩ n -
          opLog ((opYpAdj p).toLinearMap.toPMap ⊤) ⟨φ.1, hφX.2⟩ n) -
        (opLog ((opYp p).toLinearMap.toPMap ⊤) ⟨numberOp ⟨φ.1, hφN⟩, hNφX.1⟩ n -
          opLog ((opYpAdj p).toLinearMap.toPMap ⊤) ⟨numberOp ⟨φ.1, hφN⟩, hNφX.2⟩ n) =
        (leftShift * polyEvalL p.derivative) (c⁻¹ • (rightShift ^ p.natDegree) η) n +
          (rightShift * polyEvalR (polyConj p).derivative) (u • η) n := by
      linear_combination hL - hR
    change (n : ℂ) * (opLog ((opYp p).toLinearMap.toPMap ⊤) ⟨φ.1, hφX.1⟩ n -
          opLog ((opYpAdj p).toLinearMap.toPMap ⊤) ⟨φ.1, hφX.2⟩ n) -
        (opLog ((opYp p).toLinearMap.toPMap ⊤) ⟨numberOp ⟨φ.1, hφN⟩, hNφX.1⟩ n -
          opLog ((opYpAdj p).toLinearMap.toPMap ⊤) ⟨numberOp ⟨φ.1, hφN⟩, hNφX.2⟩ n) = _
    rw [hsplit]
    simp only [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_apply_eq_comp]
    rw [hηeval]; ring
  rw [lp.coeFn_smul, lp.coeFn_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hXp_n]
  field_simp [hm0]

private theorem summable_inv_succ_sq : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)⁻¹ ^ 2) := by
  simpa only [inv_pow] using (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr one_lt_two)
private theorem tendsto_inv_succ_zero :
    Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp
    (tendsto_add_atTop_nat 1))
private theorem inv_succ_mul_le (r : ℕ) :
    (((r + 1 : ℕ) : ℝ) * ((r + 2 : ℕ) : ℝ))⁻¹ ≤ ((r + 1 : ℕ) : ℝ)⁻¹ ^ 2 := by
  rw [inv_pow]
  have h12 : ((r + 1 : ℕ) : ℝ) ≤ ((r + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
  exact inv_anti₀ (by positivity) (by nlinarith)
private theorem finSupp_mem_numberOp {v : ell2} {N : ℕ} (hv : ∀ j, N < j → v j = 0) :
    v ∈ numberOp.domain := by
  rw [numberOp_def, MeasureTheory.lpDiagonalOp_domain,
    MeasureTheory.mem_lpDiagonalOpDomain_iff_summable]
  exact summable_of_ne_finset_zero (s := Finset.range (N + 1)) fun j hj ↦ by
    simp [hv j (by simp only [Finset.mem_range, not_lt] at hj; omega)]
private theorem finSupp_numberOp_norm_le {v : ell2} {N : ℕ} (hv : ∀ j, N < j → v j = 0) :
    ‖numberOp ⟨v, finSupp_mem_numberOp hv⟩‖ ≤ (N : ℝ) * ‖v‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg N) (norm_nonneg v)), mul_pow,
    ell2_norm_sq_eq_tsum, ell2_norm_sq_eq_tsum, ← tsum_mul_left]
  refine (ell2_summable_norm_sq _).tsum_le_tsum (fun j ↦ ?_) ((ell2_summable_norm_sq v).mul_left _)
  by_cases hj : j ≤ N
  · simp only [numberOp_apply, norm_mul, Complex.norm_natCast, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hj) 2)
      (sq_nonneg _)
  · simp [hv j (by omega)]
private theorem finSupp_polyEvalL {v : ell2} {N : ℕ} (hv : ∀ j, N < j → v j = 0)
    (q : Polynomial ℂ) (j : ℕ) (hj : N < j) : polyEvalL q v j = 0 := by
  induction q using Polynomial.induction_on' with
  | add f g hf hg =>
    simp only [polyEvalL, map_add, add_apply, lp.coeFn_add, Pi.add_apply] at hf hg ⊢
    rw [hf, hg, add_zero]
  | monomial k c =>
    rw [polyEvalL, aeval_monomial_eq, smul_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      leftShift_pow_apply, hv (j + k) (by omega), mul_zero]
private theorem finSupp_polyEvalR {v : ell2} {N : ℕ} (hv : ∀ j, N < j → v j = 0)
    (q : Polynomial ℂ) (j : ℕ) (hj : N + q.natDegree < j) : polyEvalR q v j = 0 := by
  rw [polyEvalR_apply_coord]; refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hk_le := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  split_ifs with hkn
  · rw [hv (j - k) (by omega), mul_zero]
  · rw [mul_zero]

private theorem finSupp_mem_opLog_opYp {p : Polynomial ℂ} (ha : ‖p.eval 0‖ < 1)
    {v : ell2} {N : ℕ} (hv : ∀ j, N < j → v j = 0) :
    ∃ hmem : v ∈ (opLog ((opYp p).toLinearMap.toPMap ⊤)).domain,
      ∀ j, N < j → opLog ((opYp p).toLinearMap.toPMap ⊤) ⟨v, hmem⟩ j = 0 := by
  let a := p.eval 0; let r : ℝ := (1 + ‖a‖) / 2; let T := leftShift * polyEvalL p.divX
  have har : ‖a‖ < r := by dsimp [r]; linarith
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hr0 : 0 ≤ r := (norm_nonneg a).trans har.le
  have hp_split : ∀ u : ell2, polyEvalL p u = a • u + T u := fun u ↦ by
    conv_lhs => rw [show p = Polynomial.C a + X * p.divX by
      simpa [a, Polynomial.coeff_zero_eq_eval_zero, add_comm] using
        (Polynomial.X_mul_divX_add p).symm]
    simp [polyEvalL, T, Algebra.algebraMap_eq_smul_one, mul_apply_eq_comp]
  have hdecay : ∀ (M : ℕ) (u : ell2), (∀ j, M < j → u j = 0) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, ‖(polyEvalL p ^ k) u‖ ≤ C * r ^ k := fun M ↦ by
    induction M with
    | zero =>
      intro u hu; refine ⟨‖u‖, norm_nonneg u, fun k ↦ ?_⟩
      have hTu : T u = 0 := by ext j; exact finSupp_polyEvalL hu p.divX (j + 1) (Nat.succ_pos j)
      have hpow : ∀ k, (polyEvalL p ^ k) u = a ^ k • u := fun k ↦ by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hp_split, hTu, add_zero, smul_smul,
            pow_succ]
      rw [hpow, norm_smul, norm_pow, mul_comm]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg a) har.le k) (norm_nonneg u)
    | succ M ih =>
      intro u hu
      obtain ⟨C₀, _, hTbound⟩ := ih (T u) fun j hj ↦ finSupp_polyEvalL hu p.divX (j + 1) (by omega)
      let C := max ‖u‖ (C₀ / (r - ‖a‖))
      refine ⟨C, (norm_nonneg u).trans (le_max_left _ _), fun k ↦ ?_⟩
      induction k with
      | zero => simp [C]
      | succ k ihk =>
        have hC₀_le : C₀ ≤ (r - ‖a‖) * C := by
          rw [mul_comm]; exact (div_le_iff₀ (sub_pos.mpr har)).mp (le_max_right _ _)
        rw [pow_succ, mul_apply_eq_comp, hp_split, map_add, map_smul]
        have h1 : ‖a • (polyEvalL p ^ k) u‖ ≤ ‖a‖ * (C * r ^ k) := by
          rw [norm_smul]; exact mul_le_mul_of_nonneg_left ihk (norm_nonneg a)
        calc _ ≤ ‖a‖ * (C * r ^ k) + C₀ * r ^ k :=
              (norm_add_le _ _).trans (add_le_add h1 (hTbound k))
          _ ≤ (‖a‖ * C + (r - ‖a‖) * C) * r ^ k := by nlinarith [pow_nonneg hr0 k]
          _ = C * r ^ (k + 1) := by rw [pow_succ]; ring
  obtain ⟨C, _, hC⟩ := hdecay N v hv
  have hsum : Summable (fun k : ℕ ↦ (-(((k + 1 : ℕ) : ℂ)⁻¹)) • (polyEvalL p ^ (k + 1)) v) := by
    refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one hr0 hr1)).mul_left C))
    have hinv : ‖(-(((k + 1 : ℕ) : ℂ)⁻¹))‖ ≤ 1 := by
      rw [norm_neg, norm_inv, Complex.norm_natCast]
      exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos k)
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_right hinv (norm_nonneg _)).trans (by simpa using hC (k + 1))
  have hmem : v ∈ (opLog ((opYp p).toLinearMap.toPMap ⊤)).domain := by
    rw [opYp, mem_opLog_oneSub_iff]; exact ⟨_, hsum.hasSum.tendsto_sum_nat⟩
  refine ⟨hmem, fun j hj ↦ tendsto_nhds_unique
    (((lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 j).continuous.continuousAt.tendsto).comp
      (tendsto_opLog_oneSub (polyEvalL p) ⟨v, hmem⟩)) (tendsto_const_nhds.congr fun K ↦ ?_)⟩
  symm; change (∑ k ∈ Finset.range K, (-(((k + 1 : ℕ) : ℂ)⁻¹)) • (polyEvalL p ^ (k + 1)) v) j = 0
  rw [lp.coeFn_sum, Finset.sum_apply]
  exact Finset.sum_eq_zero fun k _ ↦ by
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      ← show polyEvalL (p ^ (k + 1)) = polyEvalL p ^ (k + 1) from map_pow _ _ _,
      finSupp_polyEvalL hv _ j hj, mul_zero]

private theorem tsum_by_parts {c : ℕ → ℂ} {Q : ell2 →L[ℂ] ell2} {M : ℝ}
    (hbound : ∀ k : ℕ, ‖Q ^ k‖ ≤ M) (hc0 : Tendsto c atTop (𝓝 0))
    (hdiff : Summable fun r : ℕ ↦ ‖c (r + 1) - c r‖) (v : ell2) :
    Tendsto (fun K : ℕ ↦ ∑ k ∈ Finset.range K, c k • (Q ^ (k + 1)) (v - Q v)) atTop
      (𝓝 (c 0 • Q v + ∑' r : ℕ, (c (r + 1) - c r) • (Q ^ (r + 2)) v)) := by
  have hpart : ∀ K : ℕ, 1 ≤ K →
      ∑ k ∈ Finset.range K, c k • (Q ^ (k + 1)) (v - Q v) =
        c 0 • Q v + ∑ r ∈ Finset.range (K - 1), (c (r + 1) - c r) • (Q ^ (r + 2)) v -
          c (K - 1) • (Q ^ (K + 1)) v := fun K hK ↦ by
    have hsub : ∀ k : ℕ, (Q ^ (k + 1)) (v - Q v) = (Q ^ (k + 1)) v - (Q ^ (k + 2)) v := fun k ↦ by
      rw [map_sub, ← mul_apply_eq_comp, ← pow_succ]
    induction K, hK using Nat.le_induction with
    | base => simp [hsub, smul_sub]
    | succ K hK ih =>
      rw [Finset.sum_range_succ, ih, hsub K, show K + 1 - 1 = (K - 1) + 1 by omega,
        Finset.sum_range_succ, show K - 1 + 1 = K by omega, show K - 1 + 2 = K + 1 by omega,
        smul_sub, sub_smul]; module
  have hQv : ∀ k : ℕ, ‖(Q ^ k) v‖ ≤ M * ‖v‖ := fun k ↦
    ((Q ^ k).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hbound k) (norm_nonneg _))
  have hsum : Summable (fun r : ℕ ↦ (c (r + 1) - c r) • (Q ^ (r + 2)) v) :=
    Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun r ↦ by rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hQv _) (norm_nonneg _))
      (hdiff.mul_right (M * ‖v‖)))
  have hB : Tendsto (fun K : ℕ ↦ c (K - 1) • (Q ^ (K + 1)) v) atTop (𝓝 0) :=
    squeeze_zero_norm (a := fun K : ℕ ↦ ‖c (K - 1)‖ * (M * ‖v‖)) (fun K ↦ by
      rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hQv _) (norm_nonneg _))
      (by simpa using ((hc0.comp (tendsto_sub_atTop_nat 1)).norm).mul_const (M * ‖v‖))
  have hlim : Tendsto (fun K : ℕ ↦ c 0 • Q v +
      ∑ r ∈ Finset.range (K - 1), (c (r + 1) - c r) • (Q ^ (r + 2)) v -
      c (K - 1) • (Q ^ (K + 1)) v) atTop
      (𝓝 (c 0 • Q v + ∑' r : ℕ, (c (r + 1) - c r) • (Q ^ (r + 2)) v)) := by
    have hS := hsum.hasSum.tendsto_sum_nat.comp (tendsto_sub_atTop_nat 1)
    simpa only [sub_zero, Function.comp_def] using (tendsto_const_nhds.add hS).sub hB
  exact hlim.congr' (eventually_atTop.mpr ⟨1, fun K hK ↦ (hpart K hK).symm⟩)

private theorem inv_succ_sub_inv_succ (r : ℕ) :
    -(((r + 2 : ℕ) : ℂ)⁻¹) - -(((r + 1 : ℕ) : ℂ)⁻¹) =
      (((r + 1 : ℕ) : ℂ) * ((r + 2 : ℕ) : ℂ))⁻¹ := by
  have h1 : ((r + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)
  have h2 : ((r + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (r + 1))
  push_cast at h1 h2 ⊢; field_simp [h1, h2]; ring

private theorem opYpAdj_single_mem {p : Polynomial ℂ} {M : ℝ}
    (hbound : ∀ k : ℕ, ‖polyEvalR (polyConj p) ^ k‖ ≤ M) (v : ell2) :
    ∃ hw : opYpAdj p v ∈ (opLog ((opYpAdj p).toLinearMap.toPMap ⊤)).domain,
      opLog ((opYpAdj p).toLinearMap.toPMap ⊤) ⟨opYpAdj p v, hw⟩ =
        -(polyEvalR (polyConj p) v) + ∑' r : ℕ,
          (((r + 1 : ℕ) : ℂ) * ((r + 2 : ℕ) : ℂ))⁻¹ • (polyEvalR (polyConj p) ^ (r + 2)) v := by
  let Q := polyEvalR (polyConj p)
  have hc0 : Tendsto (fun k : ℕ ↦ -(((k + 1 : ℕ) : ℂ)⁻¹)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact tendsto_inv_succ_zero.congr fun k ↦ by rw [norm_neg, norm_inv, Complex.norm_natCast]
  have hdiff : Summable fun r : ℕ ↦ ‖-(((r + 2 : ℕ) : ℂ)⁻¹) - -(((r + 1 : ℕ) : ℂ)⁻¹)‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun r ↦ by
      rw [inv_succ_sub_inv_succ, norm_inv, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
      exact inv_succ_mul_le r) summable_inv_succ_sq
  have hconv := tsum_by_parts hbound hc0 hdiff v
  simp_rw [inv_succ_sub_inv_succ] at hconv
  have h0 : (-(((0 + 1 : ℕ) : ℂ)⁻¹)) • Q v = -(Q v) := by simp
  rw [h0] at hconv
  have hw : opYpAdj p v ∈ (opLog ((opYpAdj p).toLinearMap.toPMap ⊤)).domain := by
    rw [opYpAdj_eq, mem_opLog_oneSub_iff]; exact ⟨_, hconv.congr fun _ ↦ rfl⟩
  refine ⟨hw, ?_⟩
  rw [opLog_congr (opYpAdj_eq p) hw]
  exact tendsto_nhds_unique (tendsto_opLog_oneSub Q ⟨opYpAdj p v, opYpAdj_eq p ▸ hw⟩)
    (by simpa [opYpAdj_eq, sub_apply, ContinuousLinearMap.id_apply] using hconv)

private theorem opYpAdj_double_mem_numberOp {p : Polynomial ℂ} {M : ℝ}
    (hbound : ∀ k : ℕ, ‖polyEvalR (polyConj p) ^ k‖ ≤ M) :
    let w := opYpAdj p (opYpAdj p (xi 0))
    ∃ hw : w ∈ (opLog ((opYpAdj p).toLinearMap.toPMap ⊤)).domain,
      opLog ((opYpAdj p).toLinearMap.toPMap ⊤) ⟨w, hw⟩ ∈ numberOp.domain := by
  intro w; let Q := polyEvalR (polyConj p); let m := (polyConj p).natDegree
  have hM : 0 ≤ M := (norm_nonneg _).trans (hbound 0)
  let d : ℕ → ℂ := fun r ↦ (((r + 1 : ℕ) : ℂ) * ((r + 2 : ℕ) : ℂ))⁻¹
  let a : ℕ → ℂ := fun r ↦ -(2 : ℂ) / (((r + 1 : ℕ) : ℂ) * ((r + 2 : ℕ) : ℂ) * ((r + 3 : ℕ) : ℂ))
  have hda : ∀ r : ℕ, d (r + 1) - d r = a r := fun r ↦ by
    have h1 : (r : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero r
    have h2 : (r : ℂ) + 2 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (r + 1)
    have h3 : (r : ℂ) + 3 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (r + 2)
    dsimp only [d, a]
    rw [show r + 1 + 1 = r + 2 by omega, show r + 1 + 2 = r + 3 by omega]
    push_cast; field_simp [h1, h2, h3]; ring
  obtain ⟨hw, hval⟩ := opYpAdj_single_mem hbound (opYpAdj p (xi 0))
  refine ⟨hw, ?_⟩
  have hQnorm : ∀ r : ℕ, ‖(Q ^ r) (xi 0)‖ ≤ M := fun r ↦ by
    simpa [norm_xi] using ((Q ^ r).le_opNorm (xi 0)).trans
      (mul_le_mul_of_nonneg_right (hbound r) (norm_nonneg _))
  have hQsupp : ∀ r j : ℕ, r * m < j → (Q ^ r) (xi 0) j = 0 := fun r j hj ↦ by
    rw [← show polyEvalR (polyConj p ^ r) = Q ^ r from map_pow _ _ _]
    exact finSupp_polyEvalR (N := 0) (fun k hk ↦ by simp [xi_apply, Nat.ne_of_gt hk]) _ j
      (lt_of_le_of_lt (by simp [m]) hj)
  have ha_le : ∀ r : ℕ, ‖a r‖ * ((r + 3 : ℕ) : ℝ) ≤ 2 * ((r + 1 : ℕ) : ℝ)⁻¹ ^ 2 := fun r ↦ by
    simp only [a, norm_div, norm_neg, norm_mul, Complex.norm_ofNat, Complex.norm_natCast]
    have h3 : ((r + 3 : ℕ) : ℝ) ≠ 0 := by positivity
    calc 2 / (((r + 1 : ℕ) : ℝ) * ((r + 2 : ℕ) : ℝ) * ((r + 3 : ℕ) : ℝ)) * ((r + 3 : ℕ) : ℝ)
        = 2 * (((r + 1 : ℕ) : ℝ) * ((r + 2 : ℕ) : ℝ))⁻¹ := by field_simp [h3]
      _ ≤ 2 * ((r + 1 : ℕ) : ℝ)⁻¹ ^ 2 :=
          mul_le_mul_of_nonneg_left (inv_succ_mul_le r) (by positivity)
  have hdiff_a : Summable fun r : ℕ ↦ ‖d (r + 1) - d r‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun r ↦ by
      rw [hda r]; exact (le_mul_of_one_le_right (norm_nonneg _)
        (by exact_mod_cast Nat.succ_pos (r + 2))).trans (ha_le r)) (summable_inv_succ_sq.mul_left 2)
  have hd0 : Tendsto d atTop (𝓝 0) :=
    squeeze_zero_norm (fun r ↦ by
      simp only [d, norm_inv, norm_mul, Complex.norm_natCast]
      have h2 : (1 : ℝ) ≤ ((r + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (r + 1)
      have h1p : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
      exact inv_anti₀ (by positivity) (by nlinarith)) tendsto_inv_succ_zero
  have hbp := tsum_by_parts hbound hd0 hdiff_a (Q (xi 0))
  have hsum_orig : Summable (fun r : ℕ ↦ d r • (Q ^ (r + 2)) (opYpAdj p (xi 0))) :=
    Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun r ↦ by
      rw [norm_smul]; simp only [d, norm_inv, norm_mul, Complex.norm_natCast]
      have hq := ((Q ^ (r + 2)).le_opNorm (opYpAdj p (xi 0))).trans
        (mul_le_mul_of_nonneg_right (hbound _) (norm_nonneg _))
      exact (mul_le_mul (inv_succ_mul_le r) hq (norm_nonneg _) (by positivity)).trans_eq (by ring))
      (summable_inv_succ_sq.mul_left (M * ‖opYpAdj p (xi 0)‖)))
  have htsum_eq : (∑' r : ℕ, d r • (Q ^ (r + 2)) (opYpAdj p (xi 0))) =
      d 0 • (Q ^ 2) (xi 0) + ∑' r : ℕ, a r • (Q ^ (r + 3)) (xi 0) := by
    have hrew : ∀ r : ℕ, (Q ^ (r + 2)) (opYpAdj p (xi 0)) =
        (Q ^ (r + 1)) (Q (xi 0) - Q (Q (xi 0))) := fun r ↦ by
      rw [opYpAdj_eq, sub_apply, ContinuousLinearMap.id_apply, ← map_sub, pow_succ,
        mul_apply_eq_comp]
    have hpow2 : ∀ r : ℕ, (Q ^ (r + 2)) (Q (xi 0)) = (Q ^ (r + 3)) (xi 0) := fun r ↦ by
      rw [← mul_apply_eq_comp, ← pow_succ]
    have hq2 : Q (Q (xi 0)) = (Q ^ 2) (xi 0) := by rw [sq, mul_apply_eq_comp]
    change Tendsto (fun K ↦ ∑ k ∈ Finset.range K, d k • (Q ^ (k + 1)) (Q (xi 0) - Q (Q (xi 0))))
      atTop (𝓝 (d 0 • Q (Q (xi 0)) + ∑' r : ℕ, (d (r + 1) - d r) • (Q ^ (r + 2)) (Q (xi 0))))
      at hbp
    simp_rw [hda, hpow2, hq2] at hbp
    exact tendsto_nhds_unique hsum_orig.hasSum.tendsto_sum_nat
      (hbp.congr fun K ↦ Finset.sum_congr rfl fun r _ ↦ by rw [hrew r, hq2])
  have hsum_vec : Summable (fun r : ℕ ↦ a r • (Q ^ (r + 3)) (xi 0)) :=
    Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun r ↦ by
      rw [norm_smul, ← hda r]; exact mul_le_mul_of_nonneg_left (hQnorm _) (norm_nonneg _))
      (hdiff_a.mul_right M))
  have hsum_N : Summable (fun r : ℕ ↦
      a r • numberOp ⟨(Q ^ (r + 3)) (xi 0), finSupp_mem_numberOp (hQsupp (r + 3))⟩) :=
    Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun r ↦ by
      rw [norm_smul]
      have hNle : ‖numberOp ⟨(Q ^ (r + 3)) (xi 0), finSupp_mem_numberOp (hQsupp (r + 3))⟩‖ ≤
          ((r + 3 : ℕ) : ℝ) * (m : ℝ) * M :=
        (finSupp_numberOp_norm_le (hQsupp (r + 3))).trans
          (by rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_left (hQnorm _) (by positivity))
      nlinarith [norm_nonneg (a r), ha_le r, mul_nonneg (Nat.cast_nonneg m) hM])
      (summable_inv_succ_sq.mul_left (2 * (m : ℝ) * M)))
  have htail_mem : (∑' r : ℕ, a r • (Q ^ (r + 3)) (xi 0)) ∈ numberOp.domain := by
    refine (mem_numberOp_of_eq (w := ∑' r : ℕ,
        a r • numberOp ⟨(Q ^ (r + 3)) (xi 0), finSupp_mem_numberOp (hQsupp (r + 3))⟩) fun n ↦ ?_).1
    let ev := lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 n
    refine tendsto_nhds_unique
      ((continuous_const (y := (n : ℂ)).mul ev.continuous).continuousAt.tendsto.comp
        hsum_vec.hasSum.tendsto_sum_nat)
      ((ev.continuous.continuousAt.tendsto.comp hsum_N.hasSum.tendsto_sum_nat).congr fun K ↦ ?_)
    change (∑ r ∈ Finset.range K,
        a r • numberOp ⟨(Q ^ (r + 3)) (xi 0), finSupp_mem_numberOp (hQsupp (r + 3))⟩) n =
      (n : ℂ) * (∑ r ∈ Finset.range K, a r • (Q ^ (r + 3)) (xi 0)) n
    simp only [lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum, numberOp_apply]
    exact Finset.sum_congr rfl fun r _ ↦ by ring
  rw [hval, show ∑' r : ℕ, (((r + 1 : ℕ) : ℂ) * ((r + 2 : ℕ) : ℂ))⁻¹ •
      (Q ^ (r + 2)) (opYpAdj p (xi 0)) = _ from htsum_eq,
    show Q (opYpAdj p (xi 0)) = Q (xi 0) - (Q ^ 2) (xi 0) by
      rw [opYpAdj_eq, sub_apply, ContinuousLinearMap.id_apply, map_sub, sq, mul_apply_eq_comp]]
  exact numberOp.domain.add_mem
    (numberOp.domain.neg_mem (numberOp.domain.sub_mem (finSupp_mem_numberOp (hQsupp 1))
      (finSupp_mem_numberOp (hQsupp 2))))
    (numberOp.domain.add_mem (numberOp.domain.smul_mem _ (finSupp_mem_numberOp (hQsupp 2)))
      htail_mem)

/-- **Theorem 5.12** (`\label{N_fL}`): `D_p = ran(polyFactorOp p) ∩ D([N, X_p])` is a nonzero
CCR-domain for `[N, (i/m) X_p] = -i 1`. -/
theorem theorem_5_9_ccrDomain {p : Polynomial ℂ} (hm : 1 ≤ p.natDegree)
    (hlim : ∀ v : ell2, Tendsto (fun k : ℕ ↦ (polyEvalL p ^ k) v) atTop (𝓝 0))
    (hroots : ∀ z : ℂ, 1 - p.eval z = 0 → ‖z‖ = 1) :
    IsCCRDomain numberOp ((Complex.I / (p.natDegree : ℂ)) • opXp p)
      ((LinearMap.range (polyFactorOp p).toLinearMap) ⊓ (opComm numberOp (opXp p)).domain) := by
  have hdom := opComm_smul_domain
    (div_ne_zero Complex.I_ne_zero (Nat.cast_ne_zero.mpr (by omega : p.natDegree ≠ 0))) (opXp p)
  refine ⟨?_, hdom ▸ inf_le_right, fun φ ↦ opComm_numberOp_opXp_on_polyFactorOp hm hlim hroots φ⟩
  obtain ⟨K₀, hK₀⟩ := banach_steinhaus (g := fun k : ℕ ↦ polyEvalL p ^ k) fun v ↦ by
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (hlim v)) 1 zero_lt_one
    refine ⟨max 1 (∑ k ∈ Finset.range N, ‖(polyEvalL p ^ k) v‖), fun k ↦ ?_⟩
    by_cases hk : k < N
    · exact (Finset.single_le_sum (f := fun j ↦ ‖(polyEvalL p ^ j) v‖)
        (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.mpr hk)).trans (le_max_right _ _)
    · exact ((dist_zero_right _).symm.trans_le (hN k (not_lt.mp hk)).le).trans (le_max_left _ _)
  have hbound : ∀ k : ℕ, ‖polyEvalR (polyConj p) ^ k‖ ≤ K₀ := fun k ↦ by
    rw [← polyEvalL_pow_adjoint, ContinuousLinearMap.adjoint.norm_map]; exact hK₀ k
  have ha : ‖p.eval 0‖ < 1 := by
    have h1 : polyEvalL p (xi 0) = p.eval 0 • xi 0 := by
      ext n
      conv_lhs => rw [show p = Polynomial.C (p.eval 0) + X * p.divX by
        simpa [Polynomial.coeff_zero_eq_eval_zero, add_comm] using
          (Polynomial.X_mul_divX_add p).symm]
      simp only [polyEvalL, map_add, map_mul, aeval_C, aeval_X, add_apply, mul_apply_eq_comp,
        Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self, lp.coeFn_add, lp.coeFn_smul,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, leftShift_apply]
      rw [← polyEvalL, finSupp_polyEvalL (N := 0)
        (fun j hj ↦ by simp [xi_apply, Nat.ne_of_gt hj]) _ _ (by omega), add_zero]
    have hxi0 : ∀ k : ℕ, (polyEvalL p ^ k) (xi 0) = (p.eval 0) ^ k • xi 0 := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ', mul_apply_eq_comp, ih, map_smul, h1, smul_smul, pow_succ]
    by_contra hge; push Not at hge
    have hnorm := (hlim (xi 0)).norm
    simp_rw [hxi0, norm_smul, norm_pow, norm_xi, mul_one] at hnorm
    have := ge_of_tendsto' hnorm (fun k ↦ one_le_pow₀ hge); norm_num at this
  obtain ⟨_, _, _, hu, hF_conj⟩ := poly_one_sub_identities hm hroots
  set u := (1 - p).roots.prod / conj (1 - p).leadingCoeff
  let w : ell2 := opYpAdj p (opYpAdj p (xi 0)); let φ : ell2 := u • w
  have hY : polyEvalR (1 - polyConj p) = opYpAdj p := by rw [opYpAdj_eq]; simp [polyEvalR]; rfl
  have hφ_ran : φ ∈ LinearMap.range (polyFactorOp p).toLinearMap := by
    refine ⟨opYpAdj p (xi 0), ?_⟩
    have hId : polyFactorOp p = u • opYpAdj p := by
      rw [polyFactorOp, hF_conj, polyEvalR_C_mul,
        show polyConj (1 - p) = 1 - polyConj p by simp [polyConj], hY]
    change polyFactorOp p (opYpAdj p (xi 0)) = u • w; rw [hId, smul_apply]
  have hφ_ne : φ ≠ 0 := by
    have h1mQ : 1 - polyConj p ≠ 0 := fun h0 ↦ by
      have := congrArg (Polynomial.eval 0) h0
      simp only [eval_sub, eval_one, eval_zero, polyConj] at this
      have h0' : conj (p.eval 0) = 1 := by
        simpa [Polynomial.eval_map_apply] using (sub_eq_zero.mp this).symm
      have : ‖p.eval 0‖ = 1 := by rw [← Complex.norm_conj, h0', norm_one]
      linarith
    have hinj : Function.Injective (opYpAdj p) := hY ▸ polyEvalR_injective_of_ne_zero h1mQ
    exact smul_ne_zero hu fun h0 ↦
      (by intro h; have := congrArg (fun v : ell2 ↦ v 0) h; simp [xi_apply] at this : xi 0 ≠ 0)
        (hinj (hinj (by simpa [w] using h0)))
  have hw_eq : w = polyEvalR ((1 - polyConj p) ^ 2) (xi 0) := by
    rw [show polyEvalR ((1 - polyConj p) ^ 2) = opYpAdj p ^ 2 from by
      rw [← hY]; exact map_pow (Polynomial.aeval rightShift) _ 2, sq, mul_apply_eq_comp]
  have hw_supp : ∀ j, 2 * (polyConj p).natDegree < j → w j = 0 := fun j hj ↦ by
    rw [hw_eq]
    refine finSupp_polyEvalR (N := 0) (fun k hk ↦ by simp [xi_apply, Nat.ne_of_gt hk]) _ j ?_
    have h1 := Polynomial.natDegree_pow_le (p := 1 - polyConj p) (n := 2)
    have h2 : (1 - polyConj p).natDegree ≤ (polyConj p).natDegree := by
      simpa using Polynomial.natDegree_sub_le (1 : Polynomial ℂ) (polyConj p)
    omega
  have hwN := finSupp_mem_numberOp hw_supp
  obtain ⟨hwL, hwLN_supp⟩ := finSupp_mem_opLog_opYp ha hw_supp
  obtain ⟨hNwL, _⟩ := finSupp_mem_opLog_opYp ha (v := numberOp ⟨w, hwN⟩)
    (fun j hj ↦ by rw [numberOp_apply, hw_supp j hj, mul_zero])
  obtain ⟨hwR, hwRN⟩ := opYpAdj_double_mem_numberOp hbound
  have hNwR : numberOp ⟨w, hwN⟩ ∈ (opLog ((opYpAdj p).toLinearMap.toPMap ⊤)).domain := by
    have hNw_eq : numberOp ⟨w, hwN⟩ =
        opYpAdj p (((-2 : ℂ) • (rightShift * polyEvalR (polyConj p).derivative)) (xi 0)) := by
      ext n
      have h0mem := finSupp_mem_numberOp (N := 0) (v := xi 0) fun k hk ↦ by
        simp [xi_apply, Nat.ne_of_gt hk]
      have hcomm := numberOp_polyEvalR_comm_coord ((1 - polyConj p) ^ 2) h0mem n
      have hNxi0 : numberOp ⟨xi 0, h0mem⟩ = 0 := by
        ext k; rw [numberOp_apply]; cases k <;> simp [xi_apply]
      rw [hNxi0, map_zero, lp.coeFn_zero, Pi.zero_apply, sub_zero] at hcomm
      have hval : numberOp ⟨w, hwN⟩ n = (n : ℂ) * polyEvalR ((1 - polyConj p) ^ 2) (xi 0) n := by
        change (n : ℂ) * w n = _; rw [hw_eq]
      have hder : ((1 - polyConj p) ^ 2).derivative =
          (1 - polyConj p) * (Polynomial.C (-2 : ℂ) * (polyConj p).derivative) := by
        rw [Polynomial.derivative_pow, derivative_sub, derivative_one]; simp; ring
      have hX : rightShift * opYpAdj p = opYpAdj p * rightShift := by
        have h := congrArg (Polynomial.aeval rightShift) (mul_comm X (1 - polyConj p))
        simp only [map_mul, aeval_X] at h; rwa [← polyEvalR, hY] at h
      have hT : rightShift * (opYpAdj p * ((-2 : ℂ) • polyEvalR (polyConj p).derivative)) =
          opYpAdj p * ((-2 : ℂ) • (rightShift * polyEvalR (polyConj p).derivative)) := by
        rw [mul_smul_comm, mul_smul_comm, ← mul_assoc, hX, mul_assoc, ← mul_smul_comm]
      rw [hval, hcomm, hder, show polyEvalR ((1 - polyConj p) *
          (Polynomial.C (-2 : ℂ) * (polyConj p).derivative)) =
          opYpAdj p * ((-2 : ℂ) • polyEvalR (polyConj p).derivative) by
            rw [polyEvalR, map_mul, ← polyEvalR, ← polyEvalR, hY, polyEvalR_C_mul],
        hT, mul_apply_eq_comp]
    rw [hNw_eq]; exact (opYpAdj_single_mem hbound _).1
  have hw_comm : w ∈ (opComm numberOp (opXp p)).domain :=
    mem_opComm_domain_iff.mpr ⟨⟨⟨hwL, hwR⟩,
      numberOp.domain.sub_mem (finSupp_mem_numberOp hwLN_supp) hwRN⟩, ⟨hwN, ⟨hNwL, hNwR⟩⟩⟩
  intro hbot
  have hmem : φ ∈ (LinearMap.range (polyFactorOp p).toLinearMap) ⊓
      (opComm numberOp (opXp p)).domain :=
    ⟨hφ_ran, (opComm numberOp (opXp p)).domain.smul_mem u hw_comm⟩
  rw [hbot] at hmem; exact hφ_ne hmem

/-- **Theorem 5.12** (`\label{N_fL}`): `(i / m) X_p` is a conjugate operator of `N`. -/
theorem theorem_5_9_isConjugateOperator {p : Polynomial ℂ} (hm : 1 ≤ p.natDegree)
    (hlim : ∀ v : ell2, Tendsto (fun k : ℕ ↦ (polyEvalL p ^ k) v) atTop (𝓝 0))
    (hroots : ∀ z : ℂ, 1 - p.eval z = 0 → ‖z‖ = 1) :
    IsConjugateOperator numberOp ((Complex.I / (p.natDegree : ℂ)) • opXp p) :=
  ⟨isSelfAdjoint_numberOp, _, theorem_5_9_ccrDomain hm hlim hroots⟩

theorem isFormalAdjoint_opXp_smul (p : Polynomial ℂ) (m : ℕ) :
    ((Complex.I / (m : ℂ)) • opXp p).IsFormalAdjoint ((Complex.I / (m : ℂ)) • opXp p) := by
  intro φ ψ
  have hpair : ∀ (x : (opLog ((opYp p).toLinearMap.toPMap ⊤)).domain)
      (y : (opLog ((opYpAdj p).toLinearMap.toPMap ⊤)).domain),
      ⟪opLog ((opYp p).toLinearMap.toPMap ⊤) x, y.1⟫_ℂ =
        ⟪x.1, opLog ((opYpAdj p).toLinearMap.toPMap ⊤) y⟫_ℂ := fun x y ↦ by
    rw [opLog_congr (opYpAdj_eq p) y.2]
    refine tendsto_nhds_unique ((continuous_id.inner continuous_const).continuousAt.tendsto.comp
        (tendsto_opLog_oneSub (polyEvalL p) x))
      (((continuous_const.inner continuous_id).continuousAt.tendsto.comp
        (tendsto_opLog_oneSub (polyEvalR (polyConj p)) ⟨y.1, opYpAdj_eq p ▸ y.2⟩)).congr fun K ↦ ?_)
    dsimp only [Function.comp_def, id_eq]; rw [sum_inner, inner_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [inner_smul_left, inner_smul_right,
        show conj (-(((k + 1 : ℕ) : ℂ)⁻¹)) = -(((k + 1 : ℕ) : ℂ)⁻¹) by simp,
        ← ContinuousLinearMap.adjoint_inner_right, polyEvalL_pow_adjoint]
  have h1 := hpair ⟨φ.1, φ.2.1⟩ ⟨ψ.1, ψ.2.2⟩
  have h2 := congrArg (starRingEnd ℂ) (hpair ⟨ψ.1, ψ.2.1⟩ ⟨φ.1, φ.2.2⟩)
  simp only [inner_conj_symm] at h2
  change ⟪(Complex.I / (m : ℂ)) • (opLog ((opYp p).toLinearMap.toPMap ⊤) ⟨φ.1, φ.2.1⟩ -
      opLog ((opYpAdj p).toLinearMap.toPMap ⊤) ⟨φ.1, φ.2.2⟩), ψ.1⟫_ℂ =
    ⟪φ.1, (Complex.I / (m : ℂ)) • (opLog ((opYp p).toLinearMap.toPMap ⊤) ⟨ψ.1, ψ.2.1⟩ -
      opLog ((opYpAdj p).toLinearMap.toPMap ⊤) ⟨ψ.1, ψ.2.2⟩)⟫_ℂ
  rw [inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right,
    show conj (Complex.I / (m : ℂ)) = -(Complex.I / (m : ℂ)) by simp [neg_div], h1, ← h2]; ring

/-- **Corollary 5.13** (`\label{T8}`): for `1 ≤ m` and `‖ω‖ = 1`, the operator
`(i / m) (log(1 - ω L^m) - log(1 - conj ω (L*)^m))` is a time operator of `N`. -/
theorem corollary_5_10_isTimeOperator {m : ℕ} (hm : 1 ≤ m) {ω : ℂ} (hω : ‖ω‖ = 1) :
    IsTimeOperator numberOp
      ((Complex.I / (m : ℂ)) •
        (opLog (oneSubOp ((ω • leftShift ^ m).toLinearMap.toPMap ⊤)) -
          opLog (oneSubOp ((conj ω • rightShift ^ m).toLinearMap.toPMap ⊤)))) := by
  let p : Polynomial ℂ := C ω * X ^ m
  have hω0 : ω ≠ 0 := norm_ne_zero_iff.mp (by rw [hω]; exact one_ne_zero)
  have hdeg : p.natDegree = m := by simp [p, Polynomial.natDegree_C_mul hω0]
  have hpL : polyEvalL p = ω • leftShift ^ m := by rw [polyEvalL_C_mul]; simp [polyEvalL]
  have hpR : polyEvalR (polyConj p) = conj ω • rightShift ^ m := by
    rw [show polyConj p = C (conj ω) * X ^ m by simp [p, polyConj], polyEvalR_C_mul]
    simp [polyEvalR]
  have hOp_eq : opLog (oneSubOp ((ω • leftShift ^ m).toLinearMap.toPMap ⊤)) -
      opLog (oneSubOp ((conj ω • rightShift ^ m).toLinearMap.toPMap ⊤)) = opXp p := by
    have h1 : oneSubOp ((ω • leftShift ^ m).toLinearMap.toPMap ⊤) =
        (opYp p).toLinearMap.toPMap ⊤ :=
      LinearPMap.ext (by simp) fun x _ _ ↦ by
        change x - (ω • leftShift ^ m) x = opYp p x; simp [opYp, hpL]
    have h2 : oneSubOp ((conj ω • rightShift ^ m).toLinearMap.toPMap ⊤) =
        (opYpAdj p).toLinearMap.toPMap ⊤ :=
      LinearPMap.ext (by simp) fun x _ _ ↦ by
        change x - (conj ω • rightShift ^ m) x = opYpAdj p x; simp [opYpAdj_eq, hpR]
    rw [h1, h2]; rfl
  rw [hOp_eq, ← hdeg]
  have hlim : ∀ v : ell2, Tendsto (fun k : ℕ ↦ (polyEvalL p ^ k) v) atTop (𝓝 0) := fun v ↦ by
    have hrew : ∀ k : ℕ, ‖(polyEvalL p ^ k) v‖ ^ 2 =
        (∑' n : ℕ, ‖v n‖ ^ 2) - ∑ n ∈ Finset.range (m * k), ‖v n‖ ^ 2 := fun k ↦ by
      rw [hpL, smul_pow, ← pow_mul, smul_apply, norm_smul, norm_pow, hω, one_pow, one_mul,
        ell2_norm_sq_eq_tsum]
      have hshift := (ell2_summable_norm_sq v).sum_add_tsum_nat_add (m * k)
      have hc : (fun n : ℕ ↦ ‖(leftShift ^ (m * k)) v n‖ ^ 2) = fun n ↦ ‖v (n + m * k)‖ ^ 2 := by
        ext n; simp
      rw [hc]; linarith
    have htail := (ell2_summable_norm_sq v).hasSum.tendsto_sum_nat.comp
      (tendsto_atTop_atTop_of_monotone (fun a b hab ↦ Nat.mul_le_mul_left m hab)
        fun b ↦ ⟨b, Nat.le_mul_of_pos_left b (by omega)⟩)
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hsq : Tendsto (fun k : ℕ ↦ ‖(polyEvalL p ^ k) v‖ ^ 2) atTop (𝓝 0) := by
      have h0 := (tendsto_const_nhds (x := ∑' n : ℕ, ‖v n‖ ^ 2)).sub htail
      rw [sub_self] at h0; exact h0.congr fun k ↦ (hrew k).symm
    simpa [Real.sqrt_sq (norm_nonneg _)] using hsq.sqrt
  have hroots : ∀ z : ℂ, 1 - p.eval z = 0 → ‖z‖ = 1 := fun z hz ↦ by
    have h2 : ‖z‖ ^ m = 1 := by
      have := congrArg norm (show ω * z ^ m = 1 by simpa [p] using (sub_eq_zero.mp hz).symm)
      rwa [norm_mul, hω, one_mul, norm_pow, norm_one] at this
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact absurd h2 (ne_of_lt (pow_lt_one₀ (norm_nonneg z) hlt (by omega)))
    · exact absurd h2 (ne_of_gt (one_lt_pow₀ hgt (by omega)))
  refine ⟨theorem_5_9_isConjugateOperator (by omega) hlim hroots, ?_,
    isFormalAdjoint_opXp_smul p p.natDegree⟩
  have hbound : ∀ k : ℕ, ‖polyEvalR (polyConj p) ^ k‖ ≤ 1 := fun k ↦ by
    rw [hpR, smul_pow, ← pow_mul, norm_smul, norm_pow, Complex.norm_conj, hω, one_pow, one_mul]
    rcases eq_or_ne (m * k) 0 with h0 | h0
    · rw [h0, pow_zero]; exact ContinuousLinearMap.norm_id_le
    · exact (norm_pow_le' _ (Nat.pos_of_ne_zero h0)).trans (by rw [norm_rightShift, one_pow])
  have hmem_ran : ∀ n : ℕ, opYpAdj p (xi n) ∈ ((Complex.I / (p.natDegree : ℂ)) • opXp p).domain :=
    fun n ↦ by
      have hsupp : ∀ j, n + (polyConj p).natDegree < j → opYpAdj p (xi n) j = 0 := fun j hj ↦ by
        rw [opYpAdj_eq, sub_apply, ContinuousLinearMap.id_apply, lp.coeFn_sub, Pi.sub_apply,
          xi_apply, ite_eq_right (by omega),
          finSupp_polyEvalR (N := n) (fun k hk ↦ by simp [xi_apply, Nat.ne_of_gt hk]) _ j hj,
          sub_zero]
      exact ⟨(finSupp_mem_opLog_opYp (by simp [p, zero_pow (by omega : m ≠ 0)]) hsupp).1,
        (opYpAdj_single_mem hbound (xi n)).1⟩
  rw [Submodule.dense_iff_topologicalClosure_eq_top]
  have : CompleteSpace (((Complex.I / (p.natDegree : ℂ)) • opXp p).domain.topologicalClosure) :=
    Submodule.isClosed_topologicalClosure _ |>.completeSpace_coe
  rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
  intro v hv
  have h0 : opYp p v = 0 := by
    ext n; rw [← inner_xi_apply, ← ContinuousLinearMap.adjoint_inner_left]
    exact hv _ (Submodule.le_topologicalClosure _ (hmem_ran n))
  exact opYp_injective_of_tendsto hlim (h0.trans (map_zero _).symm)

end Papers.arxiv_2404_12286

end
