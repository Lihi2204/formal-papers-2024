module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sartaj Ul Hasan, Ramandeep Kaur, "Some new
   classes of permutation polynomials and their compositional inverses", arXiv:2407.12688,
   https://arxiv.org/abs/2407.12688, DOI: https://doi.org/10.1016/j.ffa.2025.102685. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.PermutationPolynomial.Equivalence
public import Papers.arxiv_2407_12688.OddAndArbitraryClasses

import Mathlib.FieldTheory.Finite.Trace
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.RingTheory.Trace.Basic

/-!
# Linear and Quasi-Multiplicative Inequivalence of Table 2 Polynomials

This module formalizes Subsection 4.2.1 (Proposition 4.4 / `\label{P1}` and Table 2) of Sartaj Ul
Hasan and Ramandeep Kaur, *Some new classes of permutation polynomials and their compositional
inverses* (`arXiv:2407.12688`, `main.tex`, lines 616–659), with
counterexamples and sharp repairs.

## Main declarations

* `Papers.arxiv_2407_12688.exists_isQLinearized_eval_eq_linearMap_of_algebra`,
  `Papers.arxiv_2407_12688.exists_isQLinearized_eval_eq_linearMap`: trace-dual realization of
  any $F$-linear endomorphism as a $q$-linearized polynomial.
* `Papers.arxiv_2407_12688.isLinearlyEquivalent_cubicTrace`,
  `Papers.arxiv_2407_12688.exists_counterexample_table2_linearlyEquivalent`,
  `Papers.arxiv_2407_12688.exists_counterexample_table2_linearlyEquivalent_charTwo`: linear
  equivalence of Table-2 permutation polynomials sharing $s$.
* `Papers.arxiv_2407_12688.permPolyF1_one_eq_permPolyF5`,
  `Papers.arxiv_2407_12688.permPolyF5_eq_permPolyF6_of_cube_eq_one`,
  `Papers.arxiv_2407_12688.exists_counterexample_prop44_seven_torsion`,
  `Papers.arxiv_2407_12688.exists_counterexample_prop44_dvd`: counterexamples to Prop. 4.4.
* `Papers.arxiv_2407_12688.not_isQMEquivalent_cubicTrace`: sharp repaired QM-inequivalence
  among Table-2 permutation polynomials.
-/

public section

namespace Papers.arxiv_2407_12688

open Finset Polynomial

/-! ### 1. Trace-Dual Bridge from Linear Maps to Linearized Polynomials -/

section LinearMapBridge

private lemma ringChar_galoisField (p n : ℕ) [Fact p.Prime] : ringChar (GaloisField p n) = p :=
  CharP.ringChar_of_prime_eq_zero Fact.out (CharP.cast_eq_zero _ p)

private lemma cast_two_eq_zero_galoisField (n : ℕ) : (2 : GaloisField 2 n) = 0 := by
  simpa using CharP.cast_eq_zero (GaloisField 2 n) 2

private lemma cast_three_eq_zero_galoisField (n : ℕ) : (3 : GaloisField 3 n) = 0 := by
  simpa using CharP.cast_eq_zero (GaloisField 3 n) 3

/-- Over any finite field extension $E / F$ with $q = |F|$ and $n = [E : F]$, every $F$-linear
endomorphism $T : E \to_F E$ is realized by evaluating a $q$-linearized polynomial
$P(X) = \sum_{j = 0}^{n - 1} \left(\sum_k (e^*_k)^{q^j} T(e_k)\right) X^{q^j} \in E[X]$. -/
theorem exists_isQLinearized_eval_eq_linearMap_of_algebra {F E : Type*} [Field F] [Field E]
    [Finite E] [Algebra F E] (T : E →ₗ[F] E) :
    ∃ P : E[X], P.IsQLinearized (Nat.card F) ∧ ∀ x : E, P.eval x = T x := by
  let _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  let _ : FiniteDimensional F E := Module.Finite.of_finite
  let q := Nat.card F; let n := Module.finrank F E
  let b : Module.Basis (Fin n) F E := Module.finBasis F E; let bDual := b.traceDual
  let P : E[X] :=
    ∑ j ∈ Finset.range n, C (∑ k : Fin n, bDual k ^ (q ^ j) * T (b k)) * X ^ (q ^ j)
  refine ⟨P, isQLinearized_sum_range q n _, fun x ↦ ?_⟩
  have hx_repr : ∀ k : Fin n, b.repr x k = Algebra.trace F E (bDual k * x) := fun k ↦ by
    calc b.repr x k = bDual.traceDual.repr x k := by rw [Module.Basis.traceDual_traceDual]
      _ = Algebra.traceForm F E x (bDual k) := Module.Basis.traceDual_repr_apply bDual x k
      _ = Algebra.trace F E (bDual k * x) := by rw [Algebra.traceForm_apply, mul_comm]
  have hTx : T x = ∑ k : Fin n, algebraMap F E (Algebra.trace F E (bDual k * x)) * T (b k) := by
    conv_lhs => rw [← b.sum_repr x]
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, Algebra.smul_def, hx_repr k]
  have htr : ∀ k : Fin n, algebraMap F E (Algebra.trace F E (bDual k * x)) =
      ∑ j ∈ Finset.range n, bDual k ^ (q ^ j) * x ^ (q ^ j) := fun k ↦ by
    rw [FiniteField.algebraMap_trace_eq_sum_pow]
    exact Finset.sum_congr rfl fun j _ ↦ mul_pow _ _ _
  rw [hTx]; simp_rw [htr, Finset.sum_mul]; rw [Finset.sum_comm]
  dsimp only [P]; rw [← coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [coe_evalRingHom, eval_mul, eval_C, eval_X_pow, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Over `GaloisField p (3 * m)` ($0 < m$), every `baseField p m (3 * m)`-linear endomorphism $T$
is realized by evaluating a polynomial $P$ that is $(p^m)$-linearized (hence $p$-linearized). -/
theorem exists_isQLinearized_eval_eq_linearMap {p m : ℕ} [Fact p.Prime] (hm : 0 < m)
    (T : GaloisField p (3 * m) →ₗ[baseField p m (3 * m)] GaloisField p (3 * m)) :
    ∃ P : (GaloisField p (3 * m))[X],
      P.IsQLinearized (p ^ m) ∧ P.IsQLinearized p ∧ ∀ x, P.eval x = T x := by
  obtain ⟨P, hPq, hPe⟩ := exists_isQLinearized_eval_eq_linearMap_of_algebra T
  rw [natCard_baseField_three_mul hm] at hPq
  exact ⟨P, hPq, isQLinearized_of_isQLinearized_pow hPq, hPe⟩

end LinearMapBridge

/-! ### 2. Linear Equivalence among Table 2 Permutation Polynomials (Erratum 1) -/

section Table2LinearEquivalence

private lemma exists_ker_localTrace_trace_eq_one {p m : ℕ} [Fact p.Prime] (hm : 0 < m)
    {a b : GaloisField p (3 * m)}
    (ha : a ∈ unitCircle (GaloisField p (3 * m)) ((p ^ m) ^ 2 + p ^ m + 1))
    (hb : b ∈ unitCircle (GaloisField p (3 * m)) ((p ^ m) ^ 2 + p ^ m + 1))
    (hdet : (FiniteField.localMethodD2 (p ^ m) 3 ![a, b, 1]).det ≠ 0) :
    ∃ e : GaloisField p (3 * m),
      (FiniteField.localTracePoly (p ^ m) 3 a).eval e = 0 ∧
      (FiniteField.localTracePoly (p ^ m) 3 b).eval e = 0 ∧
      Algebra.trace (baseField p m (3 * m)) (GaloisField p (3 * m)) e = 1 := by
  let E := GaloisField p (3 * m); let F := baseField p m (3 * m); let q := p ^ m
  have hq0 : q ≠ 0 := pow_ne_zero m (Fact.out : p.Prime).ne_zero
  let D2 := FiniteField.localMethodD2 q 3 ![a, b, 1]
  let target : Fin 3 → E := ![0, 0, 1]; let v : Fin 3 → E := D2⁻¹.mulVec target
  have hD2v : D2.mulVec v = target := by
    dsimp only [v]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet),
      Matrix.one_mulVec]
  have h_eq : ∀ i : Fin 3,
      v 0 + ![a, b, 1] i * v 1 + (![a, b, 1] i) ^ (1 + q ^ 2) * v 2 = target i := fun i ↦ by
    have hi := congrFun hD2v i; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at hi
    simpa [D2, FiniteField.localMethodD2_apply] using hi
  have hF : ∀ i : Fin 3,
      v 1 ^ q + ![a, b, 1] i * v 2 ^ q + (![a, b, 1] i) ^ (1 + q ^ 2) * v 0 ^ q = target i := by
    intro i; let c : E := ![a, b, 1] i
    have hc : c ∈ unitCircle E (q ^ 2 + q + 1) := by
      fin_cases i <;> [exact ha; exact hb; exact one_mem_unitCircle _]
    have hall : c ^ (1 + q ^ 2) * c ^ q = 1 := by
      rw [← pow_add, show 1 + q ^ 2 + q = q ^ 2 + q + 1 by ring]; exact mem_unitCircle.mp hc
    have hpow := congrArg (c ^ (1 + q ^ 2) * ·) (congrArg (· ^ q) (h_eq i))
    have hc_pow : (c ^ (1 + q ^ 2)) ^ q = c ^ q * c := by
      rw [← pow_mul, show (1 + q ^ 2) * q = q + q ^ 3 by ring, pow_add, pow_cube_eq_self hc]
    rw [add_pow_char_pow, add_pow_char_pow, mul_pow, mul_pow, hc_pow] at hpow
    have hrhs : c ^ (1 + q ^ 2) * target i ^ q = target i := by
      fin_cases i <;> simp [c, target, zero_pow hq0]
    rw [hrhs] at hpow
    calc v 1 ^ q + c * v 2 ^ q + c ^ (1 + q ^ 2) * v 0 ^ q
        = (c ^ (1 + q ^ 2) * c ^ q) * v 1 ^ q + (c ^ (1 + q ^ 2) * c ^ q) * c * v 2 ^ q +
            c ^ (1 + q ^ 2) * v 0 ^ q := by rw [hall, one_mul, one_mul]
      _ = target i := by rw [← hpow]; ring
  let w : Fin 3 → E := ![v 1 ^ q, v 2 ^ q, v 0 ^ q]
  have hD2w : D2.mulVec w = target := by
    ext i; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    simpa [D2, w, FiniteField.localMethodD2_apply] using hF i
  have hwv : w = v := sub_eq_zero.mp (Matrix.eq_zero_of_mulVec_eq_zero hdet
    (by rw [Matrix.mulVec_sub, hD2w, hD2v, sub_self]))
  have hv1 : v 1 = v 2 ^ q := by simpa [w] using (congrFun hwv 1).symm
  have hv0 : v 0 = v 2 ^ (q ^ 2) := by
    simpa [w, hv1, ← pow_mul, sq] using (congrFun hwv 0).symm
  let e : E := v 2
  have hv_pow : v = fun j : Fin 3 ↦ e ^ (q ^ (3 - 1 - (j : ℕ))) := by
    ext j; fin_cases j <;> simp [e, hv0, hv1]
  have heval := FiniteField.localMethodD2_mulVec_pow q 3 ![a, b, 1] e
  rw [← hv_pow, hD2v] at heval
  refine ⟨e, by simpa [target] using (congrFun heval 0).symm,
    by simpa [target] using (congrFun heval 1).symm, (algebraMap F E).injective ?_⟩
  rw [map_one, ← eval_relTracePoly_eq_algebraTrace hm (by positivity) (dvd_mul_left m 3),
    relTracePoly_three_mul_eq_localTracePoly_one _ p hm]
  simpa [target] using (congrFun heval 2).symm

/-- **Erratum 1 (line 628)**: Any two cubic local-method permutation polynomials
$f_t(X) = A_{a_t}(X) + A_{b_t}(X) + \mathrm{Tr}_m^{3m}(X)^s$ ($t = 1, 2$) over
`GaloisField p (3 * m)` ($0 < m$, $0 < s$) sharing the same exponent $s$ are linearly equivalent
over `GaloisField p (3 * m)`. -/
theorem isLinearlyEquivalent_cubicTrace {p m s : ℕ} [Fact p.Prime] (hm : 0 < m) (hs : 0 < s)
    {a₁ b₁ a₂ b₂ : GaloisField p (3 * m)}
    (ha₁ : a₁ ∈ unitCircle (GaloisField p (3 * m)) ((p ^ m) ^ 2 + p ^ m + 1))
    (hb₁ : b₁ ∈ unitCircle (GaloisField p (3 * m)) ((p ^ m) ^ 2 + p ^ m + 1))
    (ha₂ : a₂ ∈ unitCircle (GaloisField p (3 * m)) ((p ^ m) ^ 2 + p ^ m + 1))
    (hb₂ : b₂ ∈ unitCircle (GaloisField p (3 * m)) ((p ^ m) ^ 2 + p ^ m + 1))
    (hf₁ : (FiniteField.localMethodPoly (p ^ m) 3 ![a₁, b₁, 1] 1 ![1, 1, s]).IsPermutation)
    (hf₂ : (FiniteField.localMethodPoly (p ^ m) 3 ![a₂, b₂, 1] 1 ![1, 1, s]).IsPermutation) :
    FiniteField.IsLinearlyEquivalent
      (FiniteField.localMethodPoly (p ^ m) 3 ![a₁, b₁, 1] 1 ![1, 1, s])
      (FiniteField.localMethodPoly (p ^ m) 3 ![a₂, b₂, 1] 1 ![1, 1, s]) := by
  let E := GaloisField p (3 * m); let F := baseField p m (3 * m); let q := p ^ m
  let _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  let _ : FiniteDimensional F E := Module.Finite.of_finite
  have hq_card : Nat.card F = q := natCard_baseField_three_mul hm
  let f₁ := FiniteField.localMethodPoly q 3 ![a₁, b₁, 1] 1 ![1, 1, s]
  let f₂ := FiniteField.localMethodPoly q 3 ![a₂, b₂, 1] 1 ![1, 1, s]
  let Lp₁ := FiniteField.localTracePoly q 3 a₁ + FiniteField.localTracePoly q 3 b₁
  let Lp₂ := FiniteField.localTracePoly q 3 a₂ + FiniteField.localTracePoly q 3 b₂
  let L₁ : E →ₗ[F] E :=
    (hq_card ▸ (FiniteField.isQLinearized_localTracePoly q 3 a₁).add
      (FiniteField.isQLinearized_localTracePoly q 3 b₁) :
        Lp₁.IsQLinearized (Nat.card F)).evalLinearMap
  let L₂ : E →ₗ[F] E :=
    (hq_card ▸ (FiniteField.isQLinearized_localTracePoly q 3 a₂).add
      (FiniteField.isQLinearized_localTracePoly q 3 b₂) :
        Lp₂.IsQLinearized (Nat.card F)).evalLinearMap
  let Tr : E →ₗ[F] F := Algebra.trace F E
  have hfeval : ∀ {a b : E} {L : E →ₗ[F] E},
      (∀ x : E, L x = (FiniteField.localTracePoly q 3 a).eval x +
        (FiniteField.localTracePoly q 3 b).eval x) →
      ∀ x : E, (FiniteField.localMethodPoly q 3 ![a, b, 1] 1 ![1, 1, s]).eval x =
        L x + algebraMap F E ((Tr x) ^ s) := fun hLx x ↦ by
    have htr : (FiniteField.localTracePoly q 3 1).eval x = algebraMap F E (Tr x) := by
      rw [← relTracePoly_three_mul_eq_localTracePoly_one _ p hm,
        eval_relTracePoly_eq_algebraTrace hm (by positivity) (dvd_mul_left m 3)]
    rw [FiniteField.eval_localMethodPoly, Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Pi.one_apply, ite_self,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, one_mul, pow_one, htr, map_pow, hLx x]
  have hfe₁ : ∀ x : E, f₁.eval x = L₁ x + algebraMap F E ((Tr x) ^ s) :=
    hfeval fun x ↦ by simp [L₁, Lp₁]
  have hfe₂ : ∀ x : E, f₂.eval x = L₂ x + algebraMap F E ((Tr x) ^ s) :=
    hfeval fun x ↦ by simp [L₂, Lp₂]
  obtain ⟨e₁, h1a, h1b, he₁_tr⟩ := exists_ker_localTrace_trace_eq_one hm ha₁ hb₁
    ((isPermutation_cubicLocalMethod_iff hm hs ha₁ hb₁).mp hf₁).2.2
  obtain ⟨e₂, h2a, h2b, he₂_tr⟩ := exists_ker_localTrace_trace_eq_one hm ha₂ hb₂
    ((isPermutation_cubicLocalMethod_iff hm hs ha₂ hb₂).mp hf₂).2.2
  have he₁_tr' : Tr e₁ = 1 := he₁_tr; have he₂_tr' : Tr e₂ = 1 := he₂_tr
  have he₁_L : L₁ e₁ = 0 := by
    change (FiniteField.localTracePoly q 3 a₁ + FiniteField.localTracePoly q 3 b₁).eval e₁ = 0
    rw [eval_add, h1a, h1b, add_zero]
  have he₂_L : L₂ e₂ = 0 := by
    change (FiniteField.localTracePoly q 3 a₂ + FiniteField.localTracePoly q 3 b₂).eval e₂ = 0
    rw [eval_add, h2a, h2b, add_zero]
  let T₁ : E →ₗ[F] E := LinearMap.id + Tr.smulRight (e₂ - e₁)
  let S₁ : E →ₗ[F] E := LinearMap.id + Tr.smulRight (e₁ - e₂)
  have hTr_T₁ : ∀ x : E, Tr (T₁ x) = Tr x := fun x ↦ by
    change Tr (x + Tr x • (e₂ - e₁)) = Tr x
    rw [map_add, map_smul, map_sub, smul_eq_mul, he₂_tr', he₁_tr', sub_self, mul_zero, add_zero]
  have hT₁_bij : Function.Bijective T₁ := by
    refine Function.bijective_iff_has_inverse.mpr ⟨S₁, fun x ↦ ?_, fun x ↦ ?_⟩
    · dsimp only [S₁]; rw [LinearMap.add_apply, LinearMap.id_apply,
        LinearMap.smulRight_apply, hTr_T₁ x]; dsimp only [T₁]; simp; module
    · have hTr_S₁ : Tr (S₁ x) = Tr x := by
        change Tr (x + Tr x • (e₁ - e₂)) = Tr x
        rw [map_add, map_smul, map_sub, smul_eq_mul, he₁_tr', he₂_tr', sub_self, mul_zero, add_zero]
      dsimp only [T₁]; rw [LinearMap.add_apply, LinearMap.id_apply,
        LinearMap.smulRight_apply, hTr_S₁]; dsimp only [S₁]; simp; module
  have hdim_ker : Module.finrank F (LinearMap.ker Tr) = 2 := by
    rw [FiniteField.finrank_ker_trace, finrank_baseField_three_mul hm]
  let bKer : Module.Basis (Fin 2) F (LinearMap.ker Tr) :=
    (Module.finBasis F (LinearMap.ker Tr)).reindex (finCongr hdim_ker)
  let mkFrame : (E →ₗ[F] E) → Fin 3 → E := fun L ↦ ![1, L (bKer 0), L (bKer 1)]
  have hli : ∀ {L : E →ₗ[F] E} {f : E[X]} {e : E}, f.IsPermutation →
      (∀ x : E, f.eval x = L x + algebraMap F E ((Tr x) ^ s)) →
      L e = 0 → Tr e = 1 → LinearIndependent F (mkFrame L) := by
    intro L f e hf hfe heL heTr
    rw [Fintype.linearIndependent_iff]; intro c hc; rw [Fin.sum_univ_three] at hc
    let z : LinearMap.ker Tr := c 1 • bKer 0 + c 2 • bKer 1
    have hLz : L (z : E) = (-c 0) • (1 : E) := by
      have hsum : c 0 • (1 : E) + L (z : E) = 0 := by
        simpa [mkFrame, z, map_add, map_smul, add_assoc] using hc
      rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hsum
    have hc0 : c 0 = 0 := by
      by_contra hne
      let w : LinearMap.ker Tr := (-c 0)⁻¹ • z
      have hLw : L (w : E) = 1 := by
        change L ((-c 0)⁻¹ • (z : E)) = 1
        rw [map_smul, hLz, smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr hne), one_smul]
      have hwe : (w : E) = e := hf.1 <| by
        change f.eval (w : E) = f.eval e
        rw [hfe, hLw, LinearMap.mem_ker.mp w.2, zero_pow hs.ne', map_zero, add_zero, hfe, heL,
          heTr, one_pow, map_one, zero_add]
      exact zero_ne_one (by rw [← LinearMap.mem_ker.mp w.2, hwe, heTr])
    rw [hc0, neg_zero, zero_smul] at hLz
    have hz0 : z = 0 := Subtype.ext (hf.1 <| by
      change f.eval (z : E) = f.eval (0 : E)
      rw [hfe, hLz, LinearMap.mem_ker.mp z.2, zero_pow hs.ne', map_zero, add_zero, hfe, map_zero,
        map_zero, zero_pow hs.ne', map_zero, add_zero])
    have hc12 := Fintype.linearIndependent_iff.mp bKer.linearIndependent ![c 1, c 2]
      (by simpa [z, Fin.sum_univ_two] using hz0)
    intro i; fin_cases i <;> [exact hc0; exact hc12 0; exact hc12 1]
  have hcard3 : Fintype.card (Fin 3) = Module.finrank F E := by
    rw [Fintype.card_fin, finrank_baseField_three_mul hm]
  let B₁ := basisOfLinearIndependentOfCardEqFinrank (hli hf₁ hfe₁ he₁_L he₁_tr') hcard3
  let B₂ := basisOfLinearIndependentOfCardEqFinrank (hli hf₂ hfe₂ he₂_L he₂_tr') hcard3
  let T₂Equiv : E ≃ₗ[F] E := B₂.equiv B₁ (Equiv.refl (Fin 3))
  have hB₁_coe := congrFun (coe_basisOfLinearIndependentOfCardEqFinrank
    (hli hf₁ hfe₁ he₁_L he₁_tr') hcard3)
  have hB₂_coe := congrFun (coe_basisOfLinearIndependentOfCardEqFinrank
    (hli hf₂ hfe₂ he₂_L he₂_tr') hcard3)
  have hT₂_one : T₂Equiv 1 = 1 := by
    have h20 : B₂ 0 = 1 := hB₂_coe 0; have h10 : B₁ 0 = 1 := hB₁_coe 0
    nth_rw 1 [← h20]; rw [Module.Basis.equiv_apply, Equiv.refl_apply, h10]
  have hT₂_ker : ∀ z : LinearMap.ker Tr, T₂Equiv (L₂ z) = L₁ z := fun z ↦ by
    have hdecomp : z = bKer.repr z 0 • bKer 0 + bKer.repr z 1 • bKer 1 := by
      conv_lhs => rw [← bKer.sum_repr z, Fin.sum_univ_two]
    have hz_coe : (z : E) = bKer.repr z 0 • (bKer 0 : E) + bKer.repr z 1 • (bKer 1 : E) := by
      simpa using congrArg Subtype.val hdecomp
    have h0 : T₂Equiv (L₂ (bKer 0)) = L₁ (bKer 0) := by
      have h21 : B₂ 1 = L₂ (bKer 0) := hB₂_coe 1; have h11 : B₁ 1 = L₁ (bKer 0) := hB₁_coe 1
      rw [← h21, Module.Basis.equiv_apply, Equiv.refl_apply, h11]
    have h1 : T₂Equiv (L₂ (bKer 1)) = L₁ (bKer 1) := by
      have h22 : B₂ 2 = L₂ (bKer 1) := hB₂_coe 2; have h12 : B₁ 2 = L₁ (bKer 1) := hB₁_coe 2
      rw [← h22, Module.Basis.equiv_apply, Equiv.refl_apply, h12]
    simp only [hz_coe, map_add, map_smul, h0, h1]
  obtain ⟨A₁, _, hA₁_lin, hA₁_eval⟩ := exists_isQLinearized_eval_eq_linearMap hm T₁
  obtain ⟨A₂, _, hA₂_lin, hA₂_eval⟩ := exists_isQLinearized_eval_eq_linearMap hm T₂Equiv.toLinearMap
  refine ⟨A₁, A₂, by simpa [ringChar_galoisField] using hA₁_lin,
    by simpa [ringChar_galoisField] using hA₂_lin,
    by rwa [Polynomial.isPermutation_iff, funext hA₁_eval],
    by rw [Polynomial.isPermutation_iff, funext hA₂_eval]; exact T₂Equiv.bijective, fun x ↦ ?_⟩
  rw [hA₁_eval, hA₂_eval]; change f₁.eval x = T₂Equiv (f₂.eval (T₁ x))
  let z : LinearMap.ker Tr := ⟨x - Tr x • e₁, by
    rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, he₁_tr', mul_one, sub_self]⟩
  have hL₁x : L₁ x = L₁ z := by
    have hx : x = (z : E) + Tr x • e₁ := by simp [z]
    rw [hx, map_add, map_smul, he₁_L, smul_zero, add_zero]
  have hL₂Tx : L₂ (T₁ x) = L₂ z := by
    have hTx : T₁ x = (z : E) + Tr x • e₂ := by
      simp only [T₁, LinearMap.add_apply, LinearMap.id_apply, LinearMap.smulRight_apply, z,
        smul_sub]; abel
    rw [hTx, map_add, map_smul, he₂_L, smul_zero, add_zero]
  rw [hfe₁, hfe₂, hL₁x, hL₂Tx, hTr_T₁, map_add, hT₂_ker z, Algebra.algebraMap_eq_smul_one,
    map_smul, hT₂_one]

/-- Concrete counterexample to the linear-inequivalence claim in line 628 over
`GaloisField 5 (3 * 1)` ($q = 5$, $s = 3 > 1$): `permPolyF5 5 1 3 a`, `permPolyF6 5 1 3 a`, and
`permPolyF2 5 1 3 a` are all distinct permutation polynomials, yet are pairwise linearly
equivalent. -/
theorem exists_counterexample_table2_linearlyEquivalent :
    let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    ∃ a ∈ unitCircle (GaloisField 5 (3 * 1)) ((5 ^ 1) ^ 2 + 5 ^ 1 + 1), a ≠ 1 ∧
      (permPolyF5 5 1 3 a).IsPermutation ∧ (permPolyF6 5 1 3 a).IsPermutation ∧
      (permPolyF2 5 1 3 a).IsPermutation ∧
      a ^ 2 ≠ a ^ (5 ^ 1 + (5 ^ 1) ^ 2) ∧ a ^ (5 ^ 1) ≠ a ^ 2 ∧
      permPolyF5 5 1 3 a ≠ permPolyF6 5 1 3 a ∧ permPolyF2 5 1 3 a ≠ permPolyF5 5 1 3 a ∧
      FiniteField.IsLinearlyEquivalent (permPolyF5 5 1 3 a) (permPolyF6 5 1 3 a) ∧
      FiniteField.IsLinearlyEquivalent (permPolyF2 5 1 3 a) (permPolyF5 5 1 3 a) := by
  let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩; let K := GaloisField 5 (3 * 1)
  obtain ⟨a, ha, ha1⟩ := exists_mem_cubicUnitCircle_ne_one 5 (by decide : 0 < 1)
  have ha0 : a ≠ 0 := ne_zero_of_mem_cubicUnitCircle ha
  have ha31 : a ^ 31 = 1 := by simpa using mem_unitCircle.mp ha
  have ha3 : a ^ 3 ≠ 1 := fun h ↦ ha1 <| by
    calc a = a * (a ^ 3) ^ 10 := by rw [h, one_pow]; exact (mul_one a).symm
      _ = 1 := by simpa only [← ha31] using (by ring : a * (a ^ 3) ^ 10 = a ^ 31)
  have hb56 : a ^ 2 ≠ a ^ (5 ^ 1 + (5 ^ 1) ^ 2) := fun h ↦ ha3 <| by
    calc a ^ 3 = a * a ^ 2 := by ring
      _ = a * a ^ (5 ^ 1 + (5 ^ 1) ^ 2) := by rw [h]
      _ = 1 := by simpa only [← ha31] using (by ring : a * a ^ (5 ^ 1 + (5 ^ 1) ^ 2) = a ^ 31)
  have hb25 : a ^ (5 ^ 1) ≠ a ^ 2 := fun h ↦ ha3 <|
    mul_left_cancel₀ (pow_ne_zero 2 ha0) (by linear_combination (by simpa using h : a ^ 5 = a ^ 2))
  have hf5 : (permPolyF5 5 1 3 a).IsPermutation :=
    (isPermutation_permPolyF5_iff (by decide) (by decide) ha).mpr ⟨ha1, by decide⟩
  have hf6 : (permPolyF6 5 1 3 a).IsPermutation :=
    (isPermutation_permPolyF6_iff (by decide) (by decide) ha).mpr ⟨ha1, by decide⟩
  have hf2 : (permPolyF2 5 1 3 a).IsPermutation :=
    (isPermutation_permPolyF2_iff_of_mod_three_eq_two (by decide) (by decide) (by decide)
      (by decide) ha).mpr ⟨ha1, by decide⟩
  refine ⟨a, ha, ha1, hf5, hf6, hf2, hb56, hb25, ?_, ?_, ?_, ?_⟩
  · intro heq; rw [permPolyF5_def, permPolyF6_def] at heq
    have hc := congrArg (fun P : K[X] ↦ P.coeff 5) (add_right_cancel heq)
    rw [linPartF5_def, linPartF6_def] at hc
    simp only [coeff_add, coeff_ofNat_mul, coeff_X_pow, coeff_C_mul, coeff_X] at hc
    norm_num at hc; exact hb56 hc
  · intro heq; rw [permPolyF2_def, permPolyF5_def] at heq
    have hc := congrArg (fun P : K[X] ↦ P.coeff 5) (add_right_cancel heq)
    rw [linPartF2_def, linPartF5_def] at hc
    simp only [coeff_add, coeff_ofNat_mul, coeff_X_pow, coeff_C_mul, coeff_X] at hc
    norm_num at hc; exact hb25 hc
  · rw [permPolyF5_eq_localMethodPoly (by decide : 0 < 1),
      permPolyF6_eq_localMethodPoly (by decide : 0 < 1) 3 ha]
    exact isLinearlyEquivalent_cubicTrace (by decide) (by decide) ha (pow_mem_unitCircle ha 2) ha
      (pow_mem_unitCircle ha _) (by rwa [← permPolyF5_eq_localMethodPoly (by decide : 0 < 1)])
      (by rwa [← permPolyF6_eq_localMethodPoly (by decide : 0 < 1) 3 ha])
  · rw [permPolyF2_eq_localMethodPoly (by decide : 0 < 1) 3 ha,
      permPolyF5_eq_localMethodPoly (by decide : 0 < 1)]
    exact isLinearlyEquivalent_cubicTrace (by decide) (by decide) ha (pow_q_mem_cubicUnitCircle ha)
      ha (pow_mem_unitCircle ha 2)
      (by rwa [← permPolyF2_eq_localMethodPoly (by decide : 0 < 1) 3 ha])
      (by rwa [← permPolyF5_eq_localMethodPoly (by decide : 0 < 1)])

/-- Characteristic-2 counterexample to line 628 over `GaloisField 2 (3 * 1)` ($q = 2$, $s = 3$):
`permPolyF5 2 1 3 a` and `permPolyF6 2 1 3 a` are distinct permutation polynomials with distinct
middle parameters $a^2 \neq a^6$, yet are linearly equivalent. -/
theorem exists_counterexample_table2_linearlyEquivalent_charTwo :
    ∃ a ∈ unitCircle (GaloisField 2 (3 * 1)) ((2 ^ 1) ^ 2 + 2 ^ 1 + 1), a ≠ 1 ∧
      (permPolyF5 2 1 3 a).IsPermutation ∧ (permPolyF6 2 1 3 a).IsPermutation ∧
      a ^ 2 ≠ a ^ (2 ^ 1 + (2 ^ 1) ^ 2) ∧ permPolyF5 2 1 3 a ≠ permPolyF6 2 1 3 a ∧
      FiniteField.IsLinearlyEquivalent (permPolyF5 2 1 3 a) (permPolyF6 2 1 3 a) := by
  let K := GaloisField 2 (3 * 1)
  obtain ⟨a, ha, ha1⟩ := exists_mem_cubicUnitCircle_ne_one 2 (by decide : 0 < 1)
  have ha7 : a ^ 7 = 1 := by simpa using mem_unitCircle.mp ha
  have hb56 : a ^ 2 ≠ a ^ (2 ^ 1 + (2 ^ 1) ^ 2) := fun h ↦ ha1 <| by
    have ha3 : a ^ 3 = 1 := by
      calc a ^ 3 = a * a ^ 2 := by ring
        _ = a * a ^ 6 := by rw [(by simpa using h : a ^ 2 = a ^ 6)]
        _ = 1 := by simpa only [← ha7] using (by ring : a * a ^ 6 = a ^ 7)
    calc a = a * (a ^ 3) ^ 2 := by rw [ha3, one_pow]; exact (mul_one a).symm
      _ = 1 := by simpa only [← ha7] using (by ring : a * (a ^ 3) ^ 2 = a ^ 7)
  have hf5 : (permPolyF5 2 1 3 a).IsPermutation :=
    (isPermutation_permPolyF5_iff (by decide) (by decide) ha).mpr ⟨ha1, by decide⟩
  have hf6 : (permPolyF6 2 1 3 a).IsPermutation :=
    (isPermutation_permPolyF6_iff (by decide) (by decide) ha).mpr ⟨ha1, by decide⟩
  refine ⟨a, ha, ha1, hf5, hf6, hb56, ?_, ?_⟩
  · intro heq; rw [permPolyF5_def, permPolyF6_def] at heq
    have hc := congrArg (fun P : K[X] ↦ P.coeff 2) (add_right_cancel heq)
    rw [linPartF5_def, linPartF6_def] at hc
    simp only [coeff_add, coeff_ofNat_mul, coeff_X_pow, coeff_C_mul, coeff_X] at hc
    norm_num at hc; exact hb56 hc
  · rw [permPolyF5_eq_localMethodPoly (by decide : 0 < 1),
      permPolyF6_eq_localMethodPoly (by decide : 0 < 1) 3 ha]
    exact isLinearlyEquivalent_cubicTrace (by decide) (by decide) ha (pow_mem_unitCircle ha 2) ha
      (pow_mem_unitCircle ha _) (by rwa [← permPolyF5_eq_localMethodPoly (by decide : 0 < 1)])
      (by rwa [← permPolyF6_eq_localMethodPoly (by decide : 0 < 1) 3 ha])

end Table2LinearEquivalence

/-! ### 3. Counterexamples to Verbatim Proposition 4.4 -/

section Prop44Counterexamples

/-- At $k = 1$ in characteristic $2$, `permPolyF1 m 1 s a` coincides identically with
`permPolyF5 2 m s a`. -/
theorem permPolyF1_one_eq_permPolyF5 (m s : ℕ) (a : GaloisField 2 (3 * m)) :
    permPolyF1 m 1 s a = permPolyF5 2 m s a := by
  have h2 : (2 : (GaloisField 2 (3 * m))[X]) = 0 := CharP.cast_eq_zero _ 2
  rw [permPolyF1_def, permPolyF5_def, linPartF1_def, linPartF5_def, h2, zero_mul, zero_add]
  norm_num

/-- Counterexample to verbatim Proposition 4.4 over `GaloisField 2 (3 * 1)` ($q = 2$, $s = 3 > 1$):
`permPolyF1 1 1 3 a = permPolyF5 2 1 3 a` are permutation polynomials and QM-equivalent. -/
theorem exists_counterexample_prop44_f1_eq_f5 :
    ∃ a ∈ unitCircle (GaloisField 2 (3 * 1)) ((2 ^ 1) ^ 2 + 2 ^ 1 + 1), a ≠ 1 ∧
      permPolyF1 1 1 3 a = permPolyF5 2 1 3 a ∧
      (permPolyF1 1 1 3 a).IsPermutation ∧ (permPolyF5 2 1 3 a).IsPermutation ∧
      FiniteField.IsQMEquivalent (permPolyF1 1 1 3 a) (permPolyF5 2 1 3 a) := by
  obtain ⟨a, ha, ha1⟩ := exists_mem_cubicUnitCircle_ne_one 2 (by decide : 0 < 1)
  have hf5 : (permPolyF5 2 1 3 a).IsPermutation :=
    (isPermutation_permPolyF5_iff (by decide) (by decide) ha).mpr ⟨ha1, by decide⟩
  have heq := permPolyF1_one_eq_permPolyF5 1 3 a
  have hcard : 3 ≤ Nat.card (GaloisField 2 (3 * 1)) := by
    rw [GaloisField.card 2 3 (by decide)]; decide
  exact ⟨a, ha, ha1, heq, heq ▸ hf5, hf5, heq ▸ FiniteField.IsQMEquivalent.refl hcard _⟩

/-- Whenever $a \in \mu_{q^2 + q + 1}$ satisfies $a^3 = 1$, `permPolyF5 p m s a` coincides
identically with `permPolyF6 p m s a`. -/
theorem permPolyF5_eq_permPolyF6_of_cube_eq_one {p m : ℕ} [Fact p.Prime] (s : ℕ)
    {a : GaloisField p (3 * m)}
    (ha : a ∈ unitCircle (GaloisField p (3 * m)) ((p ^ m) ^ 2 + p ^ m + 1)) (ha3 : a ^ 3 = 1) :
    permPolyF5 p m s a = permPolyF6 p m s a := by
  set q := p ^ m; have ha0 : a ≠ 0 := ne_zero_of_mem_cubicUnitCircle ha
  have hb : a ^ 2 = a ^ (q + q ^ 2) :=
    (mul_left_cancel₀ ha0 (by rw [← pow_succ', ha3, mul_inv_cancel₀ ha0])).trans
      (inv_eq_pow_add_sq ha)
  have hlin_c : a ^ (2 * (1 + q ^ 2)) = a ^ q := by
    have haq3 : (a ^ q) ^ 3 = 1 := by rw [← pow_mul, mul_comm q 3, pow_mul, ha3, one_pow]
    have haq0 : a ^ q ≠ 0 := pow_ne_zero q ha0
    have haq_inv : ((a ^ q)⁻¹) ^ 2 = a ^ q := by
      rw [inv_pow, inv_eq_iff_eq_inv]
      exact (mul_left_cancel₀ haq0 (by rw [← pow_succ', haq3, mul_inv_cancel₀ haq0])).symm
    rw [mul_comm 2 (1 + q ^ 2), pow_mul, pow_one_add_sq_eq_inv_pow ha, haq_inv]
  rw [permPolyF5_def, permPolyF6_def, linPartF5_def, linPartF6_def, hb, hlin_c]

/-- Concrete counterexample to verbatim Proposition 4.4 over `GaloisField 7 (3 * 1)` ($q = 7$,
$s = 5 > 1$, $(q - 1) \nmid (s - 1)$): at $a = 2 \in \mu_{57} \setminus \{1\}$ ($2^3 = 1$),
`permPolyF5 7 1 5 2 = permPolyF6 7 1 5 2` are both permutation polynomials and QM-equivalent. -/
theorem exists_counterexample_prop44_cube_eq_one :
    let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    ∃ a ∈ unitCircle (GaloisField 7 (3 * 1)) ((7 ^ 1) ^ 2 + 7 ^ 1 + 1), a ≠ 1 ∧
      ¬ (7 ^ 1 - 1) ∣ (5 - 1) ∧ permPolyF5 7 1 5 a = permPolyF6 7 1 5 a ∧
      (permPolyF5 7 1 5 a).IsPermutation ∧ (permPolyF6 7 1 5 a).IsPermutation ∧
      FiniteField.IsQMEquivalent (permPolyF5 7 1 5 a) (permPolyF6 7 1 5 a) := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩; let K := GaloisField 7 (3 * 1); let a : K := 2
  have h7 : (7 : K) = 0 := by simpa using CharP.cast_eq_zero K 7
  have ha3 : a ^ 3 = 1 := sub_eq_zero.mp (by rw [← h7]; norm_num [a])
  have ha_mem : a ∈ unitCircle K ((7 ^ 1) ^ 2 + 7 ^ 1 + 1) := by
    rw [mem_unitCircle, show (7 ^ 1) ^ 2 + 7 ^ 1 + 1 = 3 * 19 by decide, pow_mul, ha3, one_pow]
  have ha1 : a ≠ 1 := fun h ↦ by have h1 : (2 : K) - 1 = 0 := sub_eq_zero.mpr h; norm_num at h1
  have heq := permPolyF5_eq_permPolyF6_of_cube_eq_one 5 ha_mem ha3
  have hf5 : (permPolyF5 7 1 5 a).IsPermutation :=
    (isPermutation_permPolyF5_iff (by decide) (by decide) ha_mem).mpr ⟨ha1, by decide⟩
  have hcard : 3 ≤ Nat.card K := by rw [GaloisField.card 7 3 (by decide)]; decide
  exact ⟨a, ha_mem, ha1, by decide, heq, hf5, heq ▸ hf5,
    heq ▸ FiniteField.IsQMEquivalent.refl hcard _⟩

/-- Concrete $7$-torsion counterexample to verbatim Proposition 4.4 over `GaloisField 3 (3 * 2)`
($q = 9$, $s = 5 > 1$, $(q - 1) \nmid (s - 1)$): for $a \in \mu_7 \setminus \{1\} \subseteq
\mu_{91}$, we have $f_2 = f_5$ and $f_4 = f_6$, and all four are permutation polynomials. -/
theorem exists_counterexample_prop44_seven_torsion :
    ∃ a ∈ unitCircle (GaloisField 3 (3 * 2)) ((3 ^ 2) ^ 2 + 3 ^ 2 + 1), a ≠ 1 ∧
      ¬ (3 ^ 2 - 1) ∣ (5 - 1) ∧
      permPolyF2 3 2 5 a = permPolyF5 3 2 5 a ∧ permPolyF4 3 2 5 a = permPolyF6 3 2 5 a ∧
      (permPolyF2 3 2 5 a).IsPermutation ∧ (permPolyF5 3 2 5 a).IsPermutation ∧
      (permPolyF4 3 2 5 a).IsPermutation ∧ (permPolyF6 3 2 5 a).IsPermutation ∧
      FiniteField.IsQMEquivalent (permPolyF2 3 2 5 a) (permPolyF5 3 2 5 a) ∧
      FiniteField.IsQMEquivalent (permPolyF4 3 2 5 a) (permPolyF6 3 2 5 a) := by
  let K := GaloisField 3 (3 * 2); obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hord : orderOf g = 728 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units,
      GaloisField.card 3 6 (by decide)]; norm_num
  let u : Kˣ := g ^ 104; let a : K := u
  have ha7 : a ^ 7 = 1 := by
    have hu7 : u ^ 7 = 1 := by
      dsimp only [u]; rw [← pow_mul, show 104 * 7 = 728 by decide, ← hord, pow_orderOf_eq_one]
    simpa [a, Units.val_pow_eq_pow_val] using congrArg Units.val hu7
  have ha1 : a ≠ 1 := fun h ↦ by
    have : 728 ∣ 104 := hord ▸ orderOf_dvd_of_pow_eq_one (Units.ext h); omega
  have ha_mem : a ∈ unitCircle K ((3 ^ 2) ^ 2 + 3 ^ 2 + 1) := by
    rw [mem_unitCircle, show (3 ^ 2) ^ 2 + 3 ^ 2 + 1 = 7 * 13 by decide, pow_mul, ha7, one_pow]
  have hpow_mod : ∀ n : ℕ, a ^ n = a ^ (n % 7) := fun n ↦ by
    conv_lhs => rw [← Nat.div_add_mod n 7]; rw [pow_add, pow_mul, ha7, one_pow, one_mul]
  have h3k : (3 : K) = 0 := cast_three_eq_zero_galoisField 6
  have ha9 := hpow_mod 9; have ha10 := hpow_mod 10
  have heq25 : permPolyF2 3 2 5 a = permPolyF5 3 2 5 a := by
    rw [permPolyF2_def, permPolyF5_def, linPartF2_def, linPartF5_def]
    norm_num [ha9, ha10, hpow_mod 164]
  have heq46 : permPolyF4 3 2 5 a = permPolyF6 3 2 5 a := by
    rw [permPolyF4_def, permPolyF6_def, linPartF4_def, linPartF6_def]
    norm_num [hpow_mod 83, hpow_mod 90, hpow_mod 163, ha9]
  have hc1 : a ^ (3 ^ 2 + 1) + a + 1 ≠ 0 := fun h ↦ ha1 <| by
    have h10 : a ^ 3 + a + 1 = 0 := by simpa [ha10] using h
    have ha2_eq : a ^ 2 = 1 := sub_eq_zero.mp <| by
      have := congrArg id (show a ^ 2 - 1 = (a ^ 4 - a ^ 2 - a + 1) * (a ^ 3 + a + 1) -
        (a ^ 7 - 1) + (a ^ 2 - 1) * 3 by ring)
      rw [h10, ha7, h3k] at this; simpa using this
    calc a = a * (a ^ 2) ^ 3 := by rw [ha2_eq, one_pow]; exact (mul_one a).symm
      _ = 1 := by simpa only [← ha7] using (by ring : a * (a ^ 2) ^ 3 = a ^ 7)
  have hc2 : a ^ (3 ^ 2 + 1) + a ^ (3 ^ 2) + 1 ≠ 0 := fun h ↦ ha1 <| by
    have h10 : a ^ 3 + a ^ 2 + 1 = 0 := by simpa [ha10, ha9] using h
    have ha_sq : (a - 1) ^ 2 = 0 := by
      have := congrArg id (show (a - 1) ^ 2 = (a ^ 4 - a ^ 3 + a ^ 2 + a) * (a ^ 3 + a ^ 2 + 1) -
        (a ^ 7 - 1) - (a ^ 4 + a) * 3 by ring)
      rw [h10, ha7, h3k] at this; simpa using this
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ha_sq)
  have hf2 : (permPolyF2 3 2 5 a).IsPermutation :=
    (isPermutation_permPolyF2_iff_of_mod_three_eq_zero (by decide) (by decide) (by decide)
      ha_mem).mpr ⟨hc1, hc2, by decide⟩
  have hf4 : (permPolyF4 3 2 5 a).IsPermutation :=
    (isPermutation_permPolyF4_iff_of_mod_three_eq_zero (by decide) (by decide) (by decide)
      ha_mem).mpr ⟨hc1, hc2, by decide⟩
  have hcard : 3 ≤ Nat.card K := by rw [GaloisField.card 3 6 (by decide)]; decide
  exact ⟨a, ha_mem, ha1, by decide, heq25, heq46, hf2, heq25 ▸ hf2, hf4, heq46 ▸ hf4,
    heq25 ▸ FiniteField.IsQMEquivalent.refl hcard _,
    heq46 ▸ FiniteField.IsQMEquivalent.refl hcard _⟩

private lemma exists_root_X_cube_sub_X_sub_one_galoisField_three_three :
    ∃ a ∈ unitCircle (GaloisField 3 (3 * 1)) ((3 ^ 1) ^ 2 + 3 ^ 1 + 1), a ≠ 1 ∧
      a ^ 3 - a - 1 = 0 ∧ a ^ (3 ^ 1 + 1) + a + 1 ≠ 0 ∧ a ^ (3 ^ 1 + 1) + a ^ (3 ^ 1) + 1 ≠ 0 := by
  let K := GaloisField 3 (3 * 1); have _ : Fintype K := Fintype.ofFinite _
  have _ : Polynomial.IsSplittingField (ZMod 3) K (X ^ (3 ^ 3) - X) :=
    FiniteField.isSplittingField_of_card_eq 3 3 (by
      rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 3 3 (by decide))
  have hsplits27 : ((X ^ 27 - X : K[X])).Splits := by
    have hmap : Polynomial.map (algebraMap (ZMod 3) K) (X ^ (3 ^ 3) - X) =
        (X ^ 27 - X : K[X]) := by simp [Polynomial.map_sub, Polynomial.map_pow]
    rw [← hmap]; exact Polynomial.IsSplittingField.splits K (X ^ (3 ^ 3) - X : (ZMod 3)[X])
  let g : K[X] := X ^ 3 - X - 1
  let qpoly : K[X] := X ^ 10 + X ^ 8 + X ^ 7 + X ^ 6 - X ^ 5 - X ^ 4 + X ^ 2 - X + 1
  have h13 : X ^ 13 - 1 = g * qpoly := by
    dsimp only [g, qpoly]
    have h0 : X ^ 13 - 1 - (X ^ 3 - X - 1) * qpoly = 3 * (X ^ 8 + X ^ 7 - X ^ 5) := by
      dsimp only [qpoly]; ring
    have h3p : (3 : K[X]) = 0 := by simpa using CharP.cast_eq_zero K[X] 3
    rw [h3p, zero_mul, sub_eq_zero] at h0; exact h0
  have h27 : X ^ 27 - X = g * (qpoly * (X ^ 14 + X)) := by
    calc X ^ 27 - X = (X ^ 13 - 1) * (X ^ 14 + X) := by ring
      _ = g * (qpoly * (X ^ 14 + X)) := by rw [h13, mul_assoc]
  have h27_ne : (X ^ 27 - X : K[X]) ≠ 0 := fun h ↦ by
    have hc := congrArg (fun P : K[X] ↦ P.coeff 27) h; simp [coeff_X] at hc
  have hgdeg : g.degree ≠ 0 := by
    have hc3 : g.coeff 3 = 1 := by dsimp only [g]; simp [coeff_X, coeff_one]
    have hle : (3 : WithBot ℕ) ≤ g.degree :=
      Polynomial.le_degree_of_ne_zero (by rw [hc3]; exact one_ne_zero)
    intro h0; rw [h0] at hle; exact absurd hle (by decide)
  obtain ⟨a, ha_root⟩ := (hsplits27.of_dvd h27_ne ⟨qpoly * (X ^ 14 + X), h27⟩).exists_eval_eq_zero
    hgdeg
  have ha3 : a ^ 3 - a - 1 = 0 := by simpa [g] using ha_root
  have h3k : (3 : K) = 0 := cast_three_eq_zero_galoisField 3
  have ha_mem : a ∈ unitCircle K ((3 ^ 1) ^ 2 + 3 ^ 1 + 1) := by
    rw [mem_unitCircle, show (3 ^ 1) ^ 2 + 3 ^ 1 + 1 = 13 by norm_num]
    have h13_eval := congrArg (Polynomial.eval a) h13
    simp only [eval_sub, eval_pow, eval_X, eval_one, eval_mul, ha_root, zero_mul] at h13_eval
    exact sub_eq_zero.mp h13_eval
  have ha1 : a ≠ 1 := by rintro rfl; exact one_ne_zero (by linear_combination -ha3 : (1 : K) = 0)
  have hc1 : a ^ (3 ^ 1 + 1) + a + 1 ≠ 0 := fun h ↦ by
    have hsq : (a + 1) ^ 2 = 0 := by
      have hid : a ^ (3 ^ 1 + 1) + a + 1 = (a + 1) ^ 2 + a * (a ^ 3 - a - 1) := by ring
      rw [hid, ha3, mul_zero, add_zero] at h; exact h
    rw [eq_neg_of_add_eq_zero_left (sq_eq_zero_iff.mp hsq)] at ha3
    exact one_ne_zero (by linear_combination -ha3 : (1 : K) = 0)
  have hc2 : a ^ (3 ^ 1 + 1) + a ^ (3 ^ 1) + 1 ≠ 0 := fun h ↦ by
    have h4 : a ^ 4 + a ^ 3 + 1 = 0 := by simpa using h
    have hid : a = 3 * (a ^ 2 + 2 * a + 1) -
        ((a + 1) * (a ^ 4 + a ^ 3 + 1) - (a ^ 2 + 2 * a + 2) * (a ^ 3 - a - 1)) := by ring
    rw [h4, ha3, h3k] at hid
    have ha0' : a = 0 := by simpa using hid
    rw [ha0'] at ha3; exact one_ne_zero (by linear_combination -ha3 : (1 : K) = 0)
  exact ⟨a, ha_mem, ha1, ha3, hc1, hc2⟩

/-- Counterexamples to verbatim Proposition 4.4 when $(q - 1) \mid (s - 1)$ with $b_i \neq b_j$:
over `GaloisField 2 (3 * 1)` (`permPolyF5` vs `permPolyF6`) and `GaloisField 3 (3 * 1)`
(`permPolyF2` vs `permPolyF5`). -/
theorem exists_counterexample_prop44_dvd :
    (∃ a ∈ unitCircle (GaloisField 2 (3 * 1)) ((2 ^ 1) ^ 2 + 2 ^ 1 + 1), a ≠ 1 ∧
      (2 ^ 1 - 1) ∣ (3 - 1) ∧ a ^ 2 ≠ a ^ (2 ^ 1 + (2 ^ 1) ^ 2) ∧
      (permPolyF5 2 1 3 a).IsPermutation ∧ (permPolyF6 2 1 3 a).IsPermutation ∧
      FiniteField.IsQMEquivalent (permPolyF5 2 1 3 a) (permPolyF6 2 1 3 a)) ∧
    (∃ a ∈ unitCircle (GaloisField 3 (3 * 1)) ((3 ^ 1) ^ 2 + 3 ^ 1 + 1), a ≠ 1 ∧
      (3 ^ 1 - 1) ∣ (3 - 1) ∧ a ^ (3 ^ 1) ≠ a ^ 2 ∧
      (permPolyF2 3 1 3 a).IsPermutation ∧ (permPolyF5 3 1 3 a).IsPermutation ∧
      FiniteField.IsQMEquivalent (permPolyF2 3 1 3 a) (permPolyF5 3 1 3 a)) := by
  constructor
  · let K := GaloisField 2 (3 * 1)
    obtain ⟨a, ha, ha1⟩ := exists_mem_cubicUnitCircle_ne_one 2 (by decide : 0 < 1)
    have ha0 : a ≠ 0 := ne_zero_of_mem_cubicUnitCircle ha
    have ha7 : a ^ 7 = 1 := by simpa using mem_unitCircle.mp ha
    have hb56 : a ^ 2 ≠ a ^ (2 ^ 1 + (2 ^ 1) ^ 2) := fun h ↦ ha1 <| by
      have ha3 : a ^ 3 = 1 := by
        calc a ^ 3 = a * a ^ 2 := by ring
          _ = a * a ^ 6 := by rw [(by simpa using h : a ^ 2 = a ^ 6)]
          _ = 1 := by simpa only [← ha7] using (by ring : a * a ^ 6 = a ^ 7)
      calc a = a * (a ^ 3) ^ 2 := by rw [ha3, one_pow]; exact (mul_one a).symm
        _ = 1 := by simpa only [← ha7] using (by ring : a * (a ^ 3) ^ 2 = a ^ 7)
    have hf5 : (permPolyF5 2 1 3 a).IsPermutation :=
      (isPermutation_permPolyF5_iff (by decide) (by decide) ha).mpr ⟨ha1, by decide⟩
    have hf6 : (permPolyF6 2 1 3 a).IsPermutation :=
      (isPermutation_permPolyF6_iff (by decide) (by decide) ha).mpr ⟨ha1, by decide⟩
    refine ⟨a, ha, ha1, by decide, hb56, hf5, hf6, ?_⟩
    rw [FiniteField.isQMEquivalent_iff, GaloisField.card 2 3 (by decide)]
    refine ⟨1, le_rfl, by decide, by decide, a ^ 2, pow_ne_zero 2 ha0, a ^ 3, pow_ne_zero 3 ha0,
      fun x ↦ ?_⟩
    have htr3 : ∀ y : K, ((relTracePoly K 2 1 3).eval y) ^ 3 = y + y ^ 2 + y ^ 4 := fun y ↦ by
      have hy8 : y ^ 8 = y := by
        let _ := Fintype.ofFinite K
        have hc : Fintype.card K = 8 := by
          rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 3 (by decide)
        simpa [hc] using FiniteField.pow_card y
      have htr_eq : (relTracePoly K 2 1 3).eval y = y + y ^ 2 + y ^ 4 := by
        rw [relTracePoly_three_mul _ 2 (by decide : 0 < 1)]
        simp only [eval_add, eval_X, eval_pow]; norm_num
      have hsq : (y + y ^ 2 + y ^ 4) ^ 2 = y + y ^ 2 + y ^ 4 := by
        rw [add_pow_char, add_pow_char, ← pow_mul, ← pow_mul, (hy8 : y ^ (4 * 2) = y)]; ring
      rw [htr_eq]
      calc (y + y ^ 2 + y ^ 4) ^ 3 = (y + y ^ 2 + y ^ 4) ^ 2 * (y + y ^ 2 + y ^ 4) := by ring
        _ = y + y ^ 2 + y ^ 4 := by rw [hsq, ← sq, hsq]
    rw [eval_permPolyF5, eval_permPolyF6, eval_linPartF5, eval_linPartF6, htr3 x,
      htr3 (a ^ 3 * x ^ 1)]
    norm_num; rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
    have ha10 : a ^ 10 = a ^ 3 := by calc a ^ 10 = a ^ 7 * a ^ 3 := by ring
      _ = a ^ 3 := by rw [ha7, one_mul]
    have ha8 : a ^ 8 = a := by calc a ^ 8 = a ^ 7 * a := by ring
      _ = a := by rw [ha7, one_mul]
    have ha9 : a ^ 9 = a ^ 2 := by calc a ^ 9 = a ^ 7 * a ^ 2 := by ring
      _ = a ^ 2 := by rw [ha7, one_mul]
    have ha14 : a ^ 14 = 1 := by calc a ^ 14 = (a ^ 7) ^ 2 := by ring
      _ = 1 := by rw [ha7, one_pow]
    rw [ha10]
    have hid : a ^ 2 * (2 * (a ^ 12 * x ^ 4) + (a + a ^ 6) * (a ^ 6 * x ^ 2) +
        (a ^ 5 + a ^ 2) * (a ^ 3 * x) + (a ^ 3 * x + a ^ 6 * x ^ 2 + a ^ 12 * x ^ 4)) -
        (2 * x ^ 4 + (a + a ^ 2) * x ^ 2 + (a ^ 5 + a ^ 3) * x + (x + x ^ 2 + x ^ 4)) =
        x ^ 4 * (a ^ 14 - 1) * 3 + x ^ 2 * (a ^ 14 - 1 + a ^ 8 - a + a ^ 9 - a ^ 2) +
        x * (a ^ 10 - a ^ 3 + a ^ 7 - 1) := by ring
    rw [ha14, ha8, ha9, ha10, ha7] at hid; linear_combination -hid
  · let K := GaloisField 3 (3 * 1)
    obtain ⟨a, ha, ha1, ha3, hc1, hc2⟩ := exists_root_X_cube_sub_X_sub_one_galoisField_three_three
    have ha0 : a ≠ 0 := ne_zero_of_mem_cubicUnitCircle ha
    have h3 : (3 : K) = 0 := cast_three_eq_zero_galoisField 3
    have hb25 : a ^ (3 ^ 1) ≠ a ^ 2 := fun h ↦ ha1 <| mul_left_cancel₀ (pow_ne_zero 2 ha0)
      (by linear_combination (by simpa using h : a ^ 3 = a ^ 2))
    have hf2 : (permPolyF2 3 1 3 a).IsPermutation :=
      (isPermutation_permPolyF2_iff_of_mod_three_eq_zero (by decide) (by decide) (by decide)
        ha).mpr ⟨hc1, hc2, by decide⟩
    have hf5 : (permPolyF5 3 1 3 a).IsPermutation :=
      (isPermutation_permPolyF5_iff (by decide) (by decide) ha).mpr ⟨ha1, by decide⟩
    refine ⟨a, ha, ha1, by decide, hb25, hf2, hf5, ?_⟩
    rw [FiniteField.isQMEquivalent_iff, GaloisField.card 3 3 (by decide)]
    refine ⟨1, le_rfl, by decide, by decide, -a⁻¹, neg_ne_zero.mpr (inv_ne_zero ha0), a ^ 4,
      pow_ne_zero 4 ha0, fun x ↦ ?_⟩
    have htr3 : ∀ y : K, ((relTracePoly K 3 1 3).eval y) ^ 3 = y + y ^ 3 + y ^ 9 := fun y ↦ by
      have hy27 : y ^ 27 = y := by
        let _ := Fintype.ofFinite K
        have hc : Fintype.card K = 27 := by
          rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 3 3 (by decide)
        simpa [hc] using FiniteField.pow_card y
      rw [relTracePoly_three_mul _ 3 (by decide : 0 < 1)]
      simp only [eval_add, eval_X, eval_pow]; norm_num
      rw [add_pow_char, add_pow_char, ← pow_mul, ← pow_mul, (hy27 : y ^ (9 * 3) = y)]; ring
    have ha13 : a ^ 13 = 1 := by simpa using mem_unitCircle.mp ha
    have ha_inv : a⁻¹ = a ^ 12 :=
      mul_left_cancel₀ ha0 (by rw [mul_inv_cancel₀ ha0, ← pow_succ', ha13])
    have ha12_eq : a ^ 12 = a ^ 2 - 1 :=
      mul_left_cancel₀ ha0 (by rw [← pow_succ', ha13]; linear_combination -ha3)
    have ha9_eq : a ^ 9 = a + 2 := by
      have h3_1 : a ^ 3 = a + 1 := by linear_combination ha3
      calc a ^ 9 = (a ^ 3) ^ 3 := by ring
        _ = (a + 1) ^ 3 := by rw [h3_1]
        _ = a ^ 3 + 1 := by rw [add_pow_char, one_pow]
        _ = a + 2 := by rw [h3_1]; ring
    have ha10_eq : a ^ 10 = a ^ 2 + 2 * a := by
      calc a ^ 10 = a ^ 9 * a := by ring
        _ = (a + 2) * a := by rw [ha9_eq]
        _ = a ^ 2 + 2 * a := by ring
    have ha11_eq : a ^ 11 = 2 * a ^ 2 + a + 1 := by
      calc a ^ 11 = a ^ 9 * a ^ 2 := by ring
        _ = (a + 2) * a ^ 2 := by rw [ha9_eq]
        _ = (a ^ 3 - a - 1) + 2 * a ^ 2 + a + 1 := by ring
        _ = 2 * a ^ 2 + a + 1 := by rw [ha3, zero_add]
    have ha16_eq : a ^ 16 = a ^ 3 := by calc a ^ 16 = a ^ 13 * a ^ 3 := by ring
      _ = a ^ 3 := by rw [ha13, one_mul]
    have ha24_eq : a ^ 24 = a ^ 11 := by calc a ^ 24 = a ^ 13 * a ^ 11 := by ring
      _ = a ^ 11 := by rw [ha13, one_mul]
    have ha26_eq : a ^ 26 = 1 := by calc a ^ 26 = (a ^ 13) ^ 2 := by ring
      _ = 1 := by rw [ha13, one_pow]
    have ha36_eq : a ^ 36 = a ^ 10 := by calc a ^ 36 = (a ^ 13) ^ 2 * a ^ 10 := by ring
      _ = a ^ 10 := by rw [ha13, one_pow, one_mul]
    rw [eval_permPolyF2, eval_permPolyF5, eval_linPartF2, eval_linPartF5, htr3 x,
      htr3 (a ^ 4 * x ^ 1), ha_inv]
    norm_num; rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
    have ha43 : a ^ (4 * 3) = a ^ 12 := by ring
    have ha49 : a ^ (4 * 9) = a ^ 36 := by ring
    rw [ha43, ha49]
    have hlhs : 2 * x ^ 9 + (a + a ^ 3) * x ^ 3 + (a ^ 10 + a ^ 4) * x + (x + x ^ 3 + x ^ 9) =
        (2 * a + 2) * x ^ 3 + (2 * a ^ 2 + 1) * x := by
      linear_combination (x ^ 9 + a * x) * h3 + x ^ 3 * ha3 + x * ha10_eq + x * a * ha3
    have hrhs : -(a ^ 12 * (2 * (a ^ 36 * x ^ 9) + (a + a ^ 2) * (a ^ 12 * x ^ 3) +
        (a ^ 10 + a ^ 20) * (a ^ 4 * x) + (a ^ 4 * x + a ^ 12 * x ^ 3 + a ^ 36 * x ^ 9))) =
        -(a ^ 13 + a ^ 12 + a ^ 11) * x ^ 3 - (a ^ 26 + a ^ 36 + a ^ 16) * x := by
      have hid : -(a ^ 12 * (2 * (a ^ 36 * x ^ 9) + (a + a ^ 2) * (a ^ 12 * x ^ 3) +
          (a ^ 10 + a ^ 20) * (a ^ 4 * x) + (a ^ 4 * x + a ^ 12 * x ^ 3 + a ^ 36 * x ^ 9))) +
          (a ^ 13 + a ^ 12 + a ^ 11) * x ^ 3 + (a ^ 26 + a ^ 36 + a ^ 16) * x =
          -a ^ 12 * a ^ 36 * x ^ 9 * 3 + x ^ 3 * (a ^ 13 - a ^ 26 + a ^ 12 - a ^ 24 * a +
            a ^ 11 - a ^ 24) + x * (a ^ 36 - a ^ 16 * a ^ 20 + a ^ 26 - a ^ 12 * a ^ 10 * a ^ 4) :=
        by ring
      have ha11a : a ^ 11 * a = a ^ 12 := by ring
      have ha16_20 : a ^ 16 * a ^ 20 = a ^ 36 := by ring
      have ha_26 : a ^ 12 * a ^ 10 * a ^ 4 = a ^ 26 := by ring
      rw [h3, mul_zero, zero_add, ha13, ha24_eq, ha11a, ha16_20, ha_26, ha26_eq] at hid
      linear_combination hid + x ^ 3 * ha13 + x * ha26_eq
    rw [hlhs, hrhs, ha13, ha12_eq, ha11_eq, ha26_eq, ha36_eq, ha16_eq, ha10_eq]
    linear_combination (a ^ 2 * x ^ 3 + a * x ^ 3 + x ^ 3 + a ^ 2 * x + a * x + x) * h3 + x * ha3

end Prop44Counterexamples

/-! ### 4. Sharp Repaired QM-Inequivalence for Table 2 (Proposition 4.4) -/

section Prop44Repaired

private lemma pow_q_mul_sq_eq_self {p m : ℕ} [Fact p.Prime] {a : GaloisField p (3 * m)}
    (ha : a ∈ unitCircle (GaloisField p (3 * m)) ((p ^ m) ^ 2 + p ^ m + 1)) :
    (a ^ (p ^ m)) ^ ((p ^ m) ^ 2) = a := by
  rw [← pow_mul, show p ^ m * (p ^ m) ^ 2 = (p ^ m) ^ 3 by ring, pow_cube_eq_self ha]

private lemma pow_sq_mul_q_eq_self {p m : ℕ} [Fact p.Prime] {a : GaloisField p (3 * m)}
    (ha : a ∈ unitCircle (GaloisField p (3 * m)) ((p ^ m) ^ 2 + p ^ m + 1)) :
    (a ^ ((p ^ m) ^ 2)) ^ (p ^ m) = a := by
  rw [← pow_mul, show (p ^ m) ^ 2 * p ^ m = (p ^ m) ^ 3 by ring, pow_cube_eq_self ha]

private lemma cubic_mul_all_eq_one {p m : ℕ} [Fact p.Prime] {a : GaloisField p (3 * m)}
    (ha : a ∈ unitCircle (GaloisField p (3 * m)) ((p ^ m) ^ 2 + p ^ m + 1)) :
    a * a ^ (p ^ m) * a ^ ((p ^ m) ^ 2) = 1 := by
  rw [← pow_succ', ← pow_add, show p ^ m + 1 + (p ^ m) ^ 2 = (p ^ m) ^ 2 + p ^ m + 1 by ring]
  exact mem_unitCircle.mp ha

private lemma eval_qLinearized_mul {p m : ℕ} [Fact p.Prime] (hm : 0 < m)
    {P : (GaloisField p (3 * m))[X]} (hP : P.IsQLinearized (p ^ m))
    (c : baseField p m (3 * m)) (x : GaloisField p (3 * m)) :
    P.eval (algebraMap (baseField p m (3 * m)) (GaloisField p (3 * m)) c * x) =
      algebraMap (baseField p m (3 * m)) (GaloisField p (3 * m)) c * P.eval x := by
  have hc : Nat.card (baseField p m (3 * m)) = p ^ m := natCard_baseField_three_mul hm
  simpa [Algebra.smul_def] using (hc ▸ hP).eval_smul c x

private lemma pow_mod_card_sub_one_of_coprime {p m r : ℕ} [Fact p.Prime] (hm : 0 < m)
    (hr : 1 ≤ r) (hcop : r.Coprime ((p ^ m) ^ 3 - 1)) (x : GaloisField p (3 * m)) :
    x ^ r = x ^ (r % ((p ^ m) ^ 3 - 1)) := by
  let E := GaloisField p (3 * m); set q := p ^ m
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hq2 : 2 ≤ q := le_trans hp2 (Nat.le_self_pow hm.ne' p)
  have hq3 : 8 ≤ q ^ 3 := (by decide : 8 ≤ 2 ^ 3).trans (Nat.pow_le_pow_left hq2 3)
  have hcard : Nat.card E = q ^ 3 := by
    rw [GaloisField.card p (3 * m) (by positivity), mul_comm 3 m, pow_mul]
  have hmod_pos : 1 ≤ r % (q ^ 3 - 1) := by
    by_contra h0; have h0' : r % (q ^ 3 - 1) = 0 := by omega
    have hdvd1 : (q ^ 3 - 1) ∣ r.gcd (q ^ 3 - 1) :=
      Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0') dvd_rfl
    rw [hcop.gcd_eq_one] at hdvd1; have := Nat.le_of_dvd one_pos hdvd1; omega
  by_cases hx : x = 0
  · subst hx; rw [zero_pow (by omega), zero_pow (by omega)]
  · let _ := Fintype.ofFinite E
    have hx1 : x ^ (q ^ 3 - 1) = 1 := by
      rw [← hcard, Nat.card_eq_fintype_card]; exact FiniteField.pow_card_sub_one_eq_one x hx
    conv_lhs => rw [← Nat.div_add_mod r (q ^ 3 - 1)]
    rw [pow_add, pow_mul, hx1, one_pow, one_mul]

private lemma cubic_linPart_coeffs_ne_zero {p m : ℕ} [Fact p.Prime]
    {a b : GaloisField p (3 * m)}
    (ha : a ∈ unitCircle (GaloisField p (3 * m)) ((p ^ m) ^ 2 + p ^ m + 1))
    (hb : b ∈ unitCircle (GaloisField p (3 * m)) ((p ^ m) ^ 2 + p ^ m + 1))
    (hdet : (FiniteField.localMethodD2 (p ^ m) 3 ![a, b, 1]).det ≠ 0) :
    a + b ≠ 0 ∧ a ^ (1 + (p ^ m) ^ 2) + b ^ (1 + (p ^ m) ^ 2) ≠ 0 := by
  set q := p ^ m; let E := GaloisField p (3 * m)
  have hab_ne : a ≠ b := by rintro rfl; apply hdet; rw [det_cubicD2]; ring
  have hpow_odd : (q ^ 2 + q + 1) % 2 = 1 := by
    rcases Nat.even_or_odd q with ⟨k, hk⟩ | ⟨k, hk⟩ <;> [rw [hk]; rw [hk]] <;> ring_nf <;> omega
  have hsum_ne : ∀ {u v : E}, u ∈ unitCircle E (q ^ 2 + q + 1) →
      v ∈ unitCircle E (q ^ 2 + q + 1) → u ≠ v → u + v ≠ 0 := by
    intro u v hu hv huv hadd
    rcases eq_or_ne p 2 with rfl | hp2
    · exact huv (by linear_combination hadd - v * cast_two_eq_zero_galoisField (3 * m))
    · have hneg : (-1 : E) ^ (q ^ 2 + q + 1) = -1 := by
        rw [← Nat.div_add_mod (q ^ 2 + q + 1) 2, hpow_odd, pow_add, pow_mul, neg_one_sq,
          one_pow, one_mul, pow_one]
      have h1 : (1 : E) = -1 := by
        calc (1 : E) = u ^ (q ^ 2 + q + 1) := (mem_unitCircle.mp hu).symm
          _ = (-1 * v) ^ (q ^ 2 + q + 1) := by rw [eq_neg_of_add_eq_zero_left hadd]; ring
          _ = -1 := by rw [mul_pow, hneg, mem_unitCircle.mp hv, mul_one]
      have h2 : (2 : E) = 0 := by linear_combination h1
      exact hp2 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp
        ((CharP.cast_eq_zero_iff E p 2).mp h2))
  have haq_ne : a ^ q ≠ b ^ q := fun h ↦ hab_ne <| by
    have hq2 := congrArg (· ^ (q ^ 2)) h
    rwa [pow_q_mul_sq_eq_self ha, pow_q_mul_sq_eq_self hb] at hq2
  refine ⟨hsum_ne ha hb hab_ne, fun hinv ↦ ?_⟩
  rw [pow_one_add_sq_eq_inv_pow ha, pow_one_add_sq_eq_inv_pow hb] at hinv
  have haq0 : a ^ q ≠ 0 := pow_ne_zero q (ne_zero_of_mem_cubicUnitCircle ha)
  have hbq0 : b ^ q ≠ 0 := pow_ne_zero q (ne_zero_of_mem_cubicUnitCircle hb)
  apply hsum_ne (pow_q_mem_cubicUnitCircle ha) (pow_q_mem_cubicUnitCircle hb) haq_ne
  have hmul : a ^ q * b ^ q * ((a ^ q)⁻¹ + (b ^ q)⁻¹) = a ^ q + b ^ q := by
    field_simp [haq0, hbq0]; ring
  rw [hinv, mul_zero] at hmul; exact hmul.symm

private lemma pow_q_eq_self_of_add_mem_baseField {p m : ℕ} [Fact p.Prime]
    {a b : GaloisField p (3 * m)}
    (ha : a ∈ unitCircle (GaloisField p (3 * m)) ((p ^ m) ^ 2 + p ^ m + 1)) (ha1 : a ≠ 1)
    (hadd : (a + b) ^ (p ^ m) = a + b)
    (hb : b = a ^ (p ^ m) ∨ b = a ^ 2 ∨ b = a ^ (p ^ m + (p ^ m) ^ 2)) :
    a ^ (p ^ m) = a := by
  set q := p ^ m; have ha0 : a ≠ 0 := ne_zero_of_mem_cubicUnitCircle ha
  have haq0 : a ^ q ≠ 0 := pow_ne_zero q ha0
  rw [add_pow_char_pow] at hadd
  rcases hb with rfl | rfl | rfl
  · have hq2 : a ^ (q ^ 2) = a := by
      have hsq : (a ^ q) ^ q = a ^ (q ^ 2) := by rw [← pow_mul, ← sq]
      rw [hsq] at hadd; linear_combination hadd
    calc a ^ q = (a ^ (q ^ 2)) ^ q := by rw [hq2]
      _ = a := pow_sq_mul_q_eq_self ha
  · have hfac : (a - a ^ q) * (a + a ^ q + 1) = 0 := by
      have hsq : (a ^ 2) ^ q = (a ^ q) ^ 2 := by rw [← pow_mul, mul_comm 2 q, pow_mul]
      rw [hsq] at hadd; linear_combination -hadd
    rcases mul_eq_zero.mp hfac with heq | hsum
    · exact (sub_eq_zero.mp heq).symm
    · have hsum_q : a ^ q + a ^ (q ^ 2) + 1 = 0 := by
        have hp := congrArg (· ^ q) hsum
        have hsq : (a ^ q) ^ q = a ^ (q ^ 2) := by rw [← pow_mul, ← sq]
        rw [add_pow_char_pow, add_pow_char_pow, one_pow, zero_pow (pow_ne_zero m
          (Fact.out : p.Prime).ne_zero), hsq] at hp
        exact hp
      have hq2 : a ^ (q ^ 2) = a := by linear_combination hsum_q - hsum
      calc a ^ q = (a ^ (q ^ 2)) ^ q := by rw [hq2]
        _ = a := pow_sq_mul_q_eq_self ha
  · rw [← inv_eq_pow_add_sq ha, inv_pow] at hadd
    have hmul : (a - a ^ q) * (a * a ^ q - 1) = 0 := by
      have : a * a ^ q * (a + a⁻¹ - (a ^ q + (a ^ q)⁻¹)) = (a - a ^ q) * (a * a ^ q - 1) := by
        field_simp [ha0, haq0]; ring
      rw [sub_eq_zero.mpr hadd.symm, mul_zero] at this; exact this.symm
    rcases mul_eq_zero.mp hmul with h1 | h2
    · exact (sub_eq_zero.mp h1).symm
    · exfalso
      have haq2 : a ^ (q ^ 2) = 1 := by
        linear_combination cubic_mul_all_eq_one ha - a ^ (q ^ 2) * h2
      exact ha1 ((pow_sq_eq_one_iff ha).mp haq2)

private lemma pow_q_eq_self_of_inv_add_mem_baseField {p m : ℕ} [Fact p.Prime]
    {a b : GaloisField p (3 * m)}
    (ha : a ∈ unitCircle (GaloisField p (3 * m)) ((p ^ m) ^ 2 + p ^ m + 1)) (ha1 : a ≠ 1)
    (hadd : (a⁻¹ + b⁻¹) ^ (p ^ m) = a⁻¹ + b⁻¹)
    (hb : b = a ^ (p ^ m) ∨ b = a ^ 2 ∨ b = a ^ (p ^ m + (p ^ m) ^ 2)) :
    a ^ (p ^ m) = a := by
  set q := p ^ m
  have hbinv : b⁻¹ = a⁻¹ ^ q ∨ b⁻¹ = a⁻¹ ^ 2 ∨ b⁻¹ = a⁻¹ ^ (q + q ^ 2) := by
    rcases hb with rfl | rfl | rfl
    · exact Or.inl (inv_pow a q).symm
    · exact Or.inr (Or.inl (inv_pow a 2).symm)
    · exact Or.inr (Or.inr (inv_pow a (q + q ^ 2)).symm)
  have hainv_q := pow_q_eq_self_of_add_mem_baseField (inv_mem_unitCircle ha)
    (fun h ↦ ha1 (inv_eq_one.mp h)) hadd hbinv
  rwa [inv_pow, inv_inj] at hainv_q

private lemma contradiction_of_cubic_cross_eq {p m : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {a b₁ b₂ lam : GaloisField p (3 * m)}
    (ha : a ∈ unitCircle (GaloisField p (3 * m)) ((p ^ m) ^ 2 + p ^ m + 1)) (ha1 : a ≠ 1)
    (hb₁ : b₁ ∈ unitCircle (GaloisField p (3 * m)) ((p ^ m) ^ 2 + p ^ m + 1))
    (hb₂ : b₂ ∈ unitCircle (GaloisField p (3 * m)) ((p ^ m) ^ 2 + p ^ m + 1))
    (hb_ne : b₁ ≠ b₂)
    (hdet₁ : (FiniteField.localMethodD2 (p ^ m) 3 ![a, b₁, 1]).det ≠ 0)
    (hdet₂ : (FiniteField.localMethodD2 (p ^ m) 3 ![a, b₂, 1]).det ≠ 0)
    (hlam : lam ^ (p ^ m) = lam)
    (hb₁_set : b₁ = a ^ (p ^ m) ∨ b₁ = a ^ (2 + p ^ m) ∨ b₁ = a ^ (2 + (p ^ m) ^ 2) ∨
      b₁ = a ^ 2 ∨ b₁ = a ^ (p ^ m + (p ^ m) ^ 2))
    (hb₂_set : b₂ = a ^ (p ^ m) ∨ b₂ = a ^ (2 + p ^ m) ∨ b₂ = a ^ (2 + (p ^ m) ^ 2) ∨
      b₂ = a ^ 2 ∨ b₂ = a ^ (p ^ m + (p ^ m) ^ 2))
    (h1 : (2 : GaloisField p (3 * m)) = lam * (a + b₂))
    (h2 : a + b₁ = lam * (a ^ (1 + (p ^ m) ^ 2) + b₂ ^ (1 + (p ^ m) ^ 2)))
    (h3 : a ^ (1 + (p ^ m) ^ 2) + b₁ ^ (1 + (p ^ m) ^ 2) = 2 * lam) : False := by
  set q := p ^ m; let E := GaloisField p (3 * m)
  have h2_ne : (2 : E) ≠ 0 := fun h ↦ hp2 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp
    ((CharP.cast_eq_zero_iff E p 2).mp (by simpa using h)))
  have hlam0 : lam ≠ 0 := fun h ↦ h2_ne (by simpa [h] using h1)
  have h2_q : (2 : E) ^ q = 2 := by rw [← one_add_one_eq_two, add_pow_char_pow, one_pow]
  have haq_of_sq : a ^ 2 = (a ^ (q ^ 2)) ^ 2 → a ^ q = a := fun ha_sq ↦ by
    rcases mul_eq_zero.mp (show (a - a ^ (q ^ 2)) * (a + a ^ (q ^ 2)) = 0 by
        linear_combination ha_sq) with hsub | hadd
    · calc a ^ q = (a ^ (q ^ 2)) ^ q := congrArg (· ^ q) (sub_eq_zero.mp hsub)
        _ = a := pow_sq_mul_q_eq_self ha
    · exfalso
      have hpow_odd : (q ^ 2 + q + 1) % 2 = 1 := by
        rcases Nat.even_or_odd q with ⟨k, hk⟩ | ⟨k, hk⟩ <;> [rw [hk]; rw [hk]] <;> ring_nf <;> omega
      have hneg : (-1 : E) ^ (q ^ 2 + q + 1) = -1 := by
        rw [← Nat.div_add_mod (q ^ 2 + q + 1) 2, hpow_odd, pow_add, pow_mul, neg_one_sq,
          one_pow, one_mul, pow_one]
      have ha_neg : a = -(a ^ (q ^ 2)) := eq_neg_of_add_eq_zero_left hadd
      have h1_neg : (1 : E) = -1 := by
        calc (1 : E) = a ^ (q ^ 2 + q + 1) := (mem_unitCircle.mp ha).symm
          _ = (-1 * a ^ (q ^ 2)) ^ (q ^ 2 + q + 1) :=
            congrArg (· ^ _) (by rw [neg_one_mul]; exact ha_neg)
          _ = (-1) ^ (q ^ 2 + q + 1) * (a ^ (q ^ 2)) ^ (q ^ 2 + q + 1) := mul_pow _ _ _
          _ = -1 := by rw [hneg, mem_unitCircle.mp (pow_sq_mem_cubicUnitCircle ha), mul_one]
      exact h2_ne (by linear_combination h1_neg)
  have haq_self : a ^ q = a := by
    by_cases h2_tri : b₂ = a ^ q ∨ b₂ = a ^ 2 ∨ b₂ = a ^ (q + q ^ 2)
    · refine pow_q_eq_self_of_add_mem_baseField ha ha1 ?_ h2_tri
      have h' : a + b₂ = 2 * lam⁻¹ := mul_left_cancel₀ hlam0 (by
        rw [mul_left_comm, mul_inv_cancel₀ hlam0, mul_one]; exact h1.symm)
      rw [h', mul_pow, inv_pow, h2_q, hlam]
    · by_cases h1_tri : b₁ = a ^ q ∨ b₁ = a ^ 2 ∨ b₁ = a ^ (q + q ^ 2)
      · refine pow_q_eq_self_of_inv_add_mem_baseField ha ha1 ?_ h1_tri
        have hq_inv : (a ^ (1 + q ^ 2) + b₁ ^ (1 + q ^ 2)) ^ q =
            a ^ (1 + q ^ 2) + b₁ ^ (1 + q ^ 2) := by rw [h3, mul_pow, h2_q, hlam]
        have hq2_eq : q ^ 2 = p ^ (2 * m) := by dsimp only [q]; rw [← pow_mul, mul_comm m 2]
        have hpow2 := congrArg (· ^ (p ^ (2 * m))) hq_inv
        have hinv_eq : (a ^ (1 + q ^ 2) + b₁ ^ (1 + q ^ 2)) ^ (p ^ (2 * m)) = a⁻¹ + b₁⁻¹ := by
          rw [add_pow_char_pow, pow_one_add_sq_eq_inv_pow ha, pow_one_add_sq_eq_inv_pow hb₁,
            inv_pow, inv_pow, ← hq2_eq, pow_q_mul_sq_eq_self ha, pow_q_mul_sq_eq_self hb₁]
        rw [← pow_mul, mul_comm q (p ^ (2 * m)), pow_mul, hinv_eq] at hpow2
        exact hpow2
      · have hb₁' : b₁ = a ^ (2 + q) ∨ b₁ = a ^ (2 + q ^ 2) := by
          rcases hb₁_set with h | h | h | h | h
          · exact absurd (Or.inl h) h1_tri
          · exact Or.inl h
          · exact Or.inr h
          · exact absurd (Or.inr (Or.inl h)) h1_tri
          · exact absurd (Or.inr (Or.inr h)) h1_tri
        have hb₂' : b₂ = a ^ (2 + q) ∨ b₂ = a ^ (2 + q ^ 2) := by
          rcases hb₂_set with h | h | h | h | h
          · exact absurd (Or.inl h) h2_tri
          · exact Or.inl h
          · exact Or.inr h
          · exact absurd (Or.inr (Or.inl h)) h2_tri
          · exact absurd (Or.inr (Or.inr h)) h2_tri
        have hf3_f4_id : (a ^ (q ^ 2)) ^ 2 * (a + a ^ (2 + q)) =
            a ^ (1 + q ^ 2) + (a ^ (2 + q ^ 2)) ^ (1 + q ^ 2) := by
          have hb4 : (a ^ (2 + q ^ 2)) ^ (1 + q ^ 2) = a * (a ^ (q ^ 2)) ^ 2 := by
            rw [← pow_mul, show (2 + q ^ 2) * (1 + q ^ 2) = (2 + 3 * q ^ 2) + q ^ 3 * q by ring,
              pow_add, pow_mul, pow_cube_eq_self ha, ← pow_add,
              show 2 + 3 * q ^ 2 + q = (q ^ 2 + q + 1) + (1 + 2 * q ^ 2) by ring, pow_add,
              mem_unitCircle.mp ha, one_mul, pow_add, pow_one, mul_comm 2 (q ^ 2), pow_mul]
          rw [hb4, pow_add a 2 q, pow_add a 1 (q ^ 2), pow_one]
          linear_combination (a * a ^ (q ^ 2)) * cubic_mul_all_eq_one ha
        rcases hb₁' with g | g <;> rcases hb₂' with h | h
        · exact absurd (g.trans h.symm) hb_ne
        · have hc₀'_eq : a ^ (1 + q ^ 2) + (a ^ (2 + q ^ 2)) ^ (1 + q ^ 2) ≠ 0 := by
            rw [← h]; exact (cubic_linPart_coeffs_ne_zero ha hb₂ hdet₂).2
          have hlam_eq : (a ^ (q ^ 2)) ^ 2 * lam = 1 := mul_right_cancel₀ hc₀'_eq <| by
            rw [one_mul, mul_assoc, ← h, ← h2, g, hf3_f4_id, ← h]
          exact haq_of_sq <| mul_right_cancel₀ hlam0 <| by
            have hq := congrArg (· ^ q) hlam_eq
            rw [mul_pow, hlam, one_pow, ← pow_mul, mul_comm 2 q, pow_mul,
              pow_sq_mul_q_eq_self ha] at hq
            exact hq.trans hlam_eq.symm
        · have hc1'_eq : a + a ^ (2 + q) ≠ 0 := by
            rw [← h]; exact (cubic_linPart_coeffs_ne_zero ha hb₂ hdet₂).1
          have hsq : lam ^ 2 = (a ^ (q ^ 2)) ^ 2 := mul_right_cancel₀ hc1'_eq <| by
            rw [hf3_f4_id, ← g, h3, ← h]; linear_combination -lam * h1
          exact haq_of_sq <| by
            have hq := congrArg (· ^ q) hsq
            rw [← pow_mul, mul_comm 2 q, pow_mul, hlam, ← pow_mul, mul_comm 2 q, pow_mul,
              pow_sq_mul_q_eq_self ha] at hq
            exact hq.symm.trans hsq
        · exact absurd (g.trans h.symm) hb_ne
  have haq2 : a ^ (q ^ 2) = a := by rw [sq, pow_mul, haq_self, haq_self]
  have ha3 : a ^ 3 = 1 := by
    have hall := cubic_mul_all_eq_one ha
    rw [haq_self, haq2] at hall; exact (by linear_combination hall : a ^ 3 = 1)
  have hk2 : ∀ {b : E}, (FiniteField.localMethodD2 q 3 ![a, b, 1]).det ≠ 0 →
      b = a ^ q ∨ b = a ^ (2 + q) ∨ b = a ^ (2 + q ^ 2) ∨ b = a ^ 2 ∨ b = a ^ (q + q ^ 2) →
      b = a ^ 2 := fun hdet hbset ↦ by
    rcases hbset with rfl | rfl | rfl | rfl | rfl
    · exfalso; apply hdet; rw [det_cubicD2, haq_self]; ring
    · exfalso; apply hdet; rw [det_cubicD2, pow_add a 2 q, haq_self, ← pow_succ, ha3]; ring
    · exfalso; apply hdet; rw [det_cubicD2, pow_add a 2 (q ^ 2), haq2, ← pow_succ, ha3]; ring
    · rfl
    · rw [pow_add, haq_self, haq2, ← sq]
  exact hb_ne ((hk2 hdet₁ hb₁_set).trans (hk2 hdet₂ hb₂_set).symm)

private noncomputable def cubicLinPart {p m : ℕ} [Fact p.Prime] (a b : GaloisField p (3 * m)) :
    (GaloisField p (3 * m))[X] :=
  2 * X ^ ((p ^ m) ^ 2) + C (a + b) * X ^ (p ^ m) +
    C (a ^ (1 + (p ^ m) ^ 2) + b ^ (1 + (p ^ m) ^ 2)) * X

private lemma isQLinearized_cubicLinPart {p m : ℕ} [Fact p.Prime] (a b : GaloisField p (3 * m)) :
    (cubicLinPart a b).IsQLinearized (p ^ m) :=
  (((Polynomial.IsQLinearized.X_pow (p ^ m) 2).C_mul 2).add
    (by simpa only [pow_one] using Polynomial.IsQLinearized.C_mul_X_pow (p ^ m) 1 (a + b))).add
    (Polynomial.IsQLinearized.C_mul_X (p ^ m) _)

private lemma qm_cubicTrace_split {p m s d : ℕ} [Fact p.Prime] (hm : 0 < m) (hs : 0 < s)
    (hndvd : ¬ (p ^ m - 1) ∣ (s - 1)) {a b₁ b₂ α β : GaloisField p (3 * m)}
    (hf₁ : (FiniteField.localMethodPoly (p ^ m) 3 ![a, b₁, 1] 1 ![1, 1, s]).IsPermutation)
    (hf₂ : (FiniteField.localMethodPoly (p ^ m) 3 ![a, b₂, 1] 1 ![1, 1, s]).IsPermutation)
    (hd1 : 1 ≤ d) (hcop : d.Coprime ((p ^ m) ^ 3 - 1)) (hα : α ≠ 0) (hβ : β ≠ 0)
    (heval : ∀ x, (FiniteField.localMethodPoly (p ^ m) 3 ![a, b₁, 1] 1 ![1, 1, s]).eval x =
      α * (FiniteField.localMethodPoly (p ^ m) 3 ![a, b₂, 1] 1 ![1, 1, s]).eval (β * x ^ d)) :
    (∀ x, (cubicLinPart a b₁).eval x = α * (cubicLinPart a b₂).eval (β * x ^ d)) ∧
      (∀ x, ((relTracePoly (GaloisField p (3 * m)) p m (3 * m)).eval x) ^ s =
        α * ((relTracePoly (GaloisField p (3 * m)) p m (3 * m)).eval (β * x ^ d)) ^ s) := by
  let E := GaloisField p (3 * m); let F := baseField p m (3 * m); set q := p ^ m
  have hp : p.Prime := Fact.out; have hq2 : 2 ≤ q := le_trans hp.two_le (Nat.le_self_pow hm.ne' p)
  have h3m_pos : 0 < 3 * m := Nat.mul_pos (by decide) hm
  have hcardF : Nat.card F = q := natCard_baseField_three_mul hm
  have hcardE : Nat.card E = q ^ 3 := by
    rw [GaloisField.card p (3 * m) h3m_pos.ne', mul_comm 3 m, pow_mul]
  let Tr := relTracePoly E p m (3 * m); let L₁ := cubicLinPart a b₁; let L₂ := cubicLinPart a b₂
  have hf_eq : ∀ b, FiniteField.localMethodPoly q 3 ![a, b, 1] 1 ![1, 1, s] =
      cubicLinPart a b + Tr ^ s := fun b ↦ by
    rw [localMethodPoly_cubic_eq, ← relTracePoly_three_mul_eq_localTracePoly_one _ p hm]; rfl
  have hdvd_pow : (q - 1) ∣ (q ^ 3 - 1) := by
    simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow q 1 3
  have hcopF : d.Coprime (Nat.card F - 1) := hcardF.symm ▸ hcop.coprime_dvd_right hdvd_pow
  have hTr_lin : Tr.IsQLinearized (p ^ m) := isQLinearized_relTracePoly E p m (3 * m)
  have heval' : ∀ x : E, (L₁ + Tr ^ s).eval x = α * (L₂ + Tr ^ s).eval (β * x ^ d) := fun x ↦ by
    rw [← hf_eq b₁, ← hf_eq b₂]; exact heval x
  have hmod_d : d ≡ 1 [MOD q - 1] := by
    let S : Set E := {x : E | Tr.eval x = 0}; let K₂ : Set E := {y : E | L₂.eval y = 0}
    have hS_eq : ∀ x : E, x ∈ S ↔ x ∈ LinearMap.ker (Algebra.trace F E) := fun x ↦ by
      rw [Set.mem_ofPred_eq, LinearMap.mem_ker,
        eval_relTracePoly_eq_algebraTrace hm h3m_pos (dvd_mul_left m 3) x,
        ← map_zero (algebraMap F E), (algebraMap F E).injective.eq_iff]
    have hS_card : Nat.card S = q ^ 2 := by
      rw [Nat.card_congr (Equiv.subtypeEquivRight hS_eq), FiniteField.natCard_ker_trace,
        finrank_baseField_three_mul hm, hcardF]
    have hKS_disj : ∀ z : E, z ∈ K₂ → z ∈ S → z = 0 := fun z hzK hzS ↦ hf₂.1 <| by
      change (FiniteField.localMethodPoly q 3 ![a, b₂, 1] 1 ![1, 1, s]).eval z =
        (FiniteField.localMethodPoly q 3 ![a, b₂, 1] 1 ![1, 1, s]).eval 0
      rw [hf_eq b₂, eval_add, eval_pow, (hzK : L₂.eval z = 0), (hzS : Tr.eval z = 0),
        zero_pow hs.ne', zero_add, eval_add, eval_pow,
        (isQLinearized_cubicLinPart a b₂).eval_zero (by omega),
        hTr_lin.eval_zero (by omega), zero_pow hs.ne', zero_add]
    have hL₂_sub : ∀ x y : E, L₂.eval (x - y) = L₂.eval x - L₂.eval y :=
      Polynomial.IsQLinearized.eval_sub (F := F) (hcardF.symm ▸ isQLinearized_cubicLinPart a b₂)
    have hTr_sub : ∀ x y : E, Tr.eval (x - y) = Tr.eval x - Tr.eval y :=
      Polynomial.IsQLinearized.eval_sub (F := F) (hcardF.symm ▸ hTr_lin)
    have hKS_inj : Function.Injective (fun p : K₂ × S ↦ (p.1 : E) + p.2) := by
      rintro ⟨⟨u₁, hu₁⟩, ⟨v₁, hv₁⟩⟩ ⟨⟨u₂, hu₂⟩, ⟨v₂, hv₂⟩⟩ hsum
      have hdiff : u₁ - u₂ = v₂ - v₁ := by linear_combination hsum
      have hz := hKS_disj (u₁ - u₂)
        (show L₂.eval (u₁ - u₂) = 0 by rw [hL₂_sub, hu₁, hu₂, sub_self])
        (hdiff ▸ show Tr.eval (v₂ - v₁) = 0 by rw [hTr_sub, hv₂, hv₁, sub_self])
      exact Prod.ext (Subtype.ext (sub_eq_zero.mp hz))
        (Subtype.ext (sub_eq_zero.mp (hdiff ▸ hz)).symm)
    have hK_le : Nat.card K₂ ≤ q := by
      have hle : Nat.card K₂ * q ^ 2 ≤ q ^ 3 := by
        calc Nat.card K₂ * q ^ 2 = Nat.card (K₂ × S) := by rw [Nat.card_prod, hS_card]
          _ ≤ Nat.card E := Nat.card_le_card_of_injective _ hKS_inj
          _ = q ^ 3 := hcardE
      exact Nat.le_of_mul_le_mul_right (by simpa [pow_succ'] using hle) (by positivity)
    have hnot_all : ∃ x ∈ S, L₂.eval (β * x ^ d) ≠ 0 := by
      by_contra h; push Not at h
      have hxd_inj : Function.Injective (fun x : E ↦ β * x ^ d) := fun x y hxy ↦ by
        apply ((FiniteField.isPermutation_X_pow_iff hd1).mpr (hcardE ▸ hcop)).1
        simpa using mul_left_cancel₀ hβ hxy
      have hq2_le : q ^ 2 ≤ Nat.card K₂ := hS_card ▸ Nat.card_le_card_of_injective
        (fun x : S ↦ (⟨β * (x : E) ^ d, h x x.2⟩ : K₂))
        (fun x y hxy ↦ Subtype.ext (hxd_inj (congrArg Subtype.val hxy)))
      nlinarith
    obtain ⟨x₀, hx₀_S, hx₀_ne⟩ := hnot_all
    have hL₁_x₀ : L₁.eval x₀ ≠ 0 := fun h0 ↦ hx₀_ne <| by
      have hx₀_0 : x₀ = 0 := hf₁.1 <| by
        change (FiniteField.localMethodPoly q 3 ![a, b₁, 1] 1 ![1, 1, s]).eval x₀ =
          (FiniteField.localMethodPoly q 3 ![a, b₁, 1] 1 ![1, 1, s]).eval 0
        rw [hf_eq b₁, eval_add, eval_pow, h0, (hx₀_S : Tr.eval x₀ = 0), zero_pow hs.ne', zero_add,
          eval_add, eval_pow, (isQLinearized_cubicLinPart a b₁).eval_zero (by omega),
          hTr_lin.eval_zero (by omega), zero_pow hs.ne', zero_add]
      rw [hx₀_0, zero_pow (by omega), mul_zero,
        (isQLinearized_cubicLinPart a b₂).eval_zero (by omega)]
    have heq_c : ∀ c : F, c ≠ 0 →
        algebraMap F E c * L₁.eval x₀ =
          algebraMap F E (c ^ d) * (α * L₂.eval (β * x₀ ^ d)) +
            algebraMap F E (c ^ (d * s)) * (α * (Tr.eval (β * x₀ ^ d)) ^ s) := fun c _ ↦ by
      have hc := heval' (algebraMap F E c * x₀); simp only [eval_add, eval_pow] at hc
      have harg : β * (algebraMap F E c * x₀) ^ d = algebraMap F E (c ^ d) * (β * x₀ ^ d) := by
        rw [mul_pow, ← map_pow]; ring
      rw [eval_qLinearized_mul hm hTr_lin, (hx₀_S : Tr.eval x₀ = 0), mul_zero, zero_pow hs.ne',
        add_zero, harg, eval_qLinearized_mul hm (isQLinearized_cubicLinPart a b₁),
        eval_qLinearized_mul hm (isQLinearized_cubicLinPart a b₂),
        eval_qLinearized_mul hm hTr_lin, mul_pow, ← map_pow, ← pow_mul] at hc
      rw [hc]; ring
    rcases FiniteField.subfield_homogeneity_dichotomy hs (hcardF.symm ▸ hndvd) hd1 hcopF
        hL₁_x₀ heq_c with ⟨hmod, _⟩ | ⟨_, hu⟩
    · exact hcardF ▸ hmod
    · exact absurd ((mul_eq_zero.mp hu).resolve_left hα) hx₀_ne
  have hL_all : ∀ x : E, (L₁.eval x = α * L₂.eval (β * x ^ d)) ∧
      ((Tr.eval x) ^ s = α * (Tr.eval (β * x ^ d)) ^ s) := fun x ↦ by
    refine FiniteField.subfield_homogeneity_eq hs (hcardF.symm ▸ hndvd) hd1
      (hcardF.symm ▸ hmod_d) fun c _ ↦ ?_
    have hc := heval' (algebraMap F E c * x); simp only [eval_add, eval_pow] at hc
    have harg : β * (algebraMap F E c * x) ^ d = algebraMap F E (c ^ d) * (β * x ^ d) := by
      rw [mul_pow, ← map_pow]; ring
    rw [harg, eval_qLinearized_mul hm (isQLinearized_cubicLinPart a b₁),
      eval_qLinearized_mul hm hTr_lin, eval_qLinearized_mul hm (isQLinearized_cubicLinPart a b₂),
      eval_qLinearized_mul hm hTr_lin, mul_pow, mul_pow, ← map_pow, ← map_pow, ← pow_mul] at hc
    rw [hc]; ring
  exact ⟨fun x ↦ (hL_all x).1, fun x ↦ (hL_all x).2⟩

private lemma qm_cubicTrace_pow_q {p m s d : ℕ} [Fact p.Prime] (hm : 0 < m) (hs : 0 < s)
    {a b₁ α β : GaloisField p (3 * m)}
    (ha : a ∈ unitCircle (GaloisField p (3 * m)) ((p ^ m) ^ 2 + p ^ m + 1))
    (hb₁ : b₁ ∈ unitCircle (GaloisField p (3 * m)) ((p ^ m) ^ 2 + p ^ m + 1))
    (hdet₁ : (FiniteField.localMethodD2 (p ^ m) 3 ![a, b₁, 1]).det ≠ 0)
    (hα : α ≠ 0) (hβ : β ≠ 0) (hd_cases : d = 1 ∨ d = p ^ m ∨ d = (p ^ m) ^ 2)
    (hTr_s : ∀ x, ((relTracePoly (GaloisField p (3 * m)) p m (3 * m)).eval x) ^ s =
      α * ((relTracePoly (GaloisField p (3 * m)) p m (3 * m)).eval (β * x ^ d)) ^ s) :
    β ^ (p ^ m) = β ∧ α ^ (p ^ m) = α := by
  let E := GaloisField p (3 * m); let F := baseField p m (3 * m); set q := p ^ m
  have hp : p.Prime := Fact.out; have hq2 : 2 ≤ q := le_trans hp.two_le (Nat.le_self_pow hm.ne' p)
  have h3m_pos : 0 < 3 * m := Nat.mul_pos (by decide) hm
  have hcardF : Nat.card F = q := natCard_baseField_three_mul hm
  have hcardE : Nat.card E = q ^ 3 := by
    rw [GaloisField.card p (3 * m) h3m_pos.ne', mul_comm 3 m, pow_mul]
  let Tr := relTracePoly E p m (3 * m); let _ : Fintype E := Fintype.ofFinite E
  have hcardE_fin : Fintype.card E = q ^ 3 := by rw [← Nat.card_eq_fintype_card]; exact hcardE
  have hpow_q3 : ∀ x : E, x ^ (q ^ 3) = x := fun x ↦ by
    simpa [hcardE_fin] using FiniteField.pow_card x
  have hTr_eval : ∀ x : E, Tr.eval x = x + x ^ q + x ^ (q ^ 2) := fun x ↦ by
    dsimp only [Tr]; rw [relTracePoly_three_mul E p hm]; simp only [eval_add, eval_X, eval_pow]; rfl
  have hTr_pow_q : ∀ x : E, Tr.eval (x ^ q) = Tr.eval x := fun x ↦ by
    rw [hTr_eval, hTr_eval, ← pow_mul, ← pow_mul, ← sq, show q * q ^ 2 = q ^ 3 by ring, hpow_q3]
    ring
  have hTr_pow_q2 : ∀ x : E, Tr.eval (x ^ (q ^ 2)) = Tr.eval x := fun x ↦ by
    rw [sq, pow_mul, hTr_pow_q, hTr_pow_q]
  have hTr_mul_s : ∀ y : E, (Tr.eval y) ^ s = α * (Tr.eval (β * y)) ^ s := fun y ↦ by
    rcases hd_cases with rfl | rfl | rfl
    · simpa only [pow_one] using hTr_s y
    · have hx := hTr_s (y ^ (q ^ 2))
      rwa [hTr_pow_q2, ← pow_mul, show q ^ 2 * q = q ^ 3 by ring, hpow_q3] at hx
    · have hx := hTr_s (y ^ q)
      rwa [hTr_pow_q, ← pow_mul, show q * q ^ 2 = q ^ 3 by ring, hpow_q3] at hx
  have h1q : 1 ≠ q := by omega
  have hβ_q : β ^ q = β := by
    let S : Set E := {y : E | Tr.eval y = 0}
    have hS_eq : ∀ y : E, y ∈ S ↔ y ∈ LinearMap.ker (Algebra.trace F E) := fun y ↦ by
      rw [Set.mem_ofPred_eq, LinearMap.mem_ker,
        eval_relTracePoly_eq_algebraTrace hm h3m_pos (dvd_mul_left m 3) y,
        ← map_zero (algebraMap F E), (algebraMap F E).injective.eq_iff]
    let _ : Fintype S := Fintype.ofFinite S
    have hS_card : Fintype.card S = q ^ 2 := by
      rw [← Nat.card_eq_fintype_card, Nat.card_congr (Equiv.subtypeEquivRight hS_eq),
        FiniteField.natCard_ker_trace, finrank_baseField_three_mul hm, hcardF]
    let P : E[X] := C (β - β ^ (q ^ 2)) * X ^ 1 + C (β ^ q - β ^ (q ^ 2)) * X ^ q
    have hP_zero : P = 0 := by
      refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero P Subtype.val_injective
        (fun y : S ↦ ?_) ?_
      · have hy0 : Tr.eval (y : E) = 0 := y.2
        have hβy0 : Tr.eval (β * (y : E)) = 0 := by
          have hs0 := hTr_mul_s (y : E); rw [hy0, zero_pow hs.ne'] at hs0
          exact (pow_eq_zero_iff hs.ne').mp ((mul_eq_zero.mp hs0.symm).resolve_left hα)
        rw [hTr_eval] at hy0 hβy0; rw [mul_pow, mul_pow] at hβy0
        dsimp only [P]; simp only [eval_add, eval_mul, eval_C, eval_X_pow, eval_X, pow_one]
        linear_combination hβy0 - β ^ (q ^ 2) * hy0
      · rw [hS_card]
        have hP_deg : P.natDegree ≤ q := (natDegree_add_le _ _).trans
          (max_le ((natDegree_C_mul_X_pow_le _ _).trans (by omega))
            (natDegree_C_mul_X_pow_le _ _))
        nlinarith
    have hβ_q2 : β = β ^ (q ^ 2) := sub_eq_zero.mp <| by
      have hc := congrArg (fun f : E[X] ↦ f.coeff 1) hP_zero; dsimp only [P] at hc
      simp only [coeff_add, coeff_C_mul_X_pow, coeff_zero, ↓reduceIte, h1q, add_zero] at hc
      exact hc
    calc β ^ q = (β ^ (q ^ 2)) ^ q := by rw [← hβ_q2]
      _ = β ^ (q ^ 3) := by rw [← pow_mul, show q ^ 2 * q = q ^ 3 by ring]
      _ = β := hpow_q3 β
  have hβ_q2 : β ^ (q ^ 2) = β := by rw [sq, pow_mul, hβ_q, hβ_q]
  have hα_q : α ^ q = α := by
    obtain ⟨y₀, _, _, hy₀_tr⟩ := exists_ker_localTrace_trace_eq_one hm ha hb₁ hdet₁
    have hTr_y₀ : Tr.eval y₀ = 1 := by
      dsimp only [Tr]
      rw [eval_relTracePoly_eq_algebraTrace hm h3m_pos (dvd_mul_left m 3), hy₀_tr, map_one]
    have hTr_βy₀ : Tr.eval (β * y₀) = β := by
      rw [hTr_eval, mul_pow, mul_pow, hβ_q, hβ_q2]
      calc β * y₀ + β * y₀ ^ q + β * y₀ ^ (q ^ 2) = β * Tr.eval y₀ := by rw [hTr_eval]; ring
        _ = β := by rw [hTr_y₀, mul_one]
    have hαβ : α * β ^ s = 1 := by
      have hs0 := hTr_mul_s y₀; rw [hTr_y₀, one_pow, hTr_βy₀] at hs0; exact hs0.symm
    have hβs_q : (β ^ s) ^ q = β ^ s := by rw [← pow_mul, mul_comm s q, pow_mul, hβ_q]
    have hα_eq : α = (β ^ s)⁻¹ :=
      mul_right_cancel₀ (pow_ne_zero s hβ) (by rw [hαβ, inv_mul_cancel₀ (pow_ne_zero s hβ)])
    rw [hα_eq, inv_pow, hβs_q]
  exact ⟨hβ_q, hα_q⟩

/-- **Sharp Repaired Proposition 4.4**: for $0 < m$, $0 < s$,
$(p^m - 1) \nmid (s - 1)$, $a \in \mu_{q^2 + q + 1} \setminus \{1\}$, and distinct middle
parameters $b_1 \neq b_2$ (with $p = 2$ or $b_1, b_2 \in \{a^q, a^{2+q}, a^{2+q^2}, a^2,
a^{q+q^2}\}$), two Table-2 permutation polynomials $f_1, f_2$ sharing $a$ and $s$ are NOT
QM-equivalent. -/
theorem not_isQMEquivalent_cubicTrace {p m s : ℕ} [Fact p.Prime] (hm : 0 < m) (hs : 0 < s)
    (hndvd : ¬ (p ^ m - 1) ∣ (s - 1)) {a b₁ b₂ : GaloisField p (3 * m)}
    (ha : a ∈ unitCircle (GaloisField p (3 * m)) ((p ^ m) ^ 2 + p ^ m + 1)) (ha1 : a ≠ 1)
    (hb₁ : b₁ ∈ unitCircle (GaloisField p (3 * m)) ((p ^ m) ^ 2 + p ^ m + 1))
    (hb₂ : b₂ ∈ unitCircle (GaloisField p (3 * m)) ((p ^ m) ^ 2 + p ^ m + 1))
    (hb_ne : b₁ ≠ b₂)
    (hb₁_set : p = 2 ∨ b₁ = a ^ (p ^ m) ∨ b₁ = a ^ (2 + p ^ m) ∨ b₁ = a ^ (2 + (p ^ m) ^ 2) ∨
      b₁ = a ^ 2 ∨ b₁ = a ^ (p ^ m + (p ^ m) ^ 2))
    (hb₂_set : p = 2 ∨ b₂ = a ^ (p ^ m) ∨ b₂ = a ^ (2 + p ^ m) ∨ b₂ = a ^ (2 + (p ^ m) ^ 2) ∨
      b₂ = a ^ 2 ∨ b₂ = a ^ (p ^ m + (p ^ m) ^ 2))
    (hf₁ : (FiniteField.localMethodPoly (p ^ m) 3 ![a, b₁, 1] 1 ![1, 1, s]).IsPermutation)
    (hf₂ : (FiniteField.localMethodPoly (p ^ m) 3 ![a, b₂, 1] 1 ![1, 1, s]).IsPermutation) :
    ¬ FiniteField.IsQMEquivalent
      (FiniteField.localMethodPoly (p ^ m) 3 ![a, b₁, 1] 1 ![1, 1, s])
      (FiniteField.localMethodPoly (p ^ m) 3 ![a, b₂, 1] 1 ![1, 1, s]) := by
  let E := GaloisField p (3 * m); set q := p ^ m
  have hp : p.Prime := Fact.out; have hq2 : 2 ≤ q := le_trans hp.two_le (Nat.le_self_pow hm.ne' p)
  have h3m_pos : 0 < 3 * m := Nat.mul_pos (by decide) hm
  have hcardE : Nat.card E = q ^ 3 := by
    rw [GaloisField.card p (3 * m) h3m_pos.ne', mul_comm 3 m, pow_mul]
  let L₁ := cubicLinPart a b₁; let L₂ := cubicLinPart a b₂
  have hdet₁ := ((isPermutation_cubicLocalMethod_iff hm hs ha hb₁).mp hf₁).2.2
  have hdet₂ := ((isPermutation_cubicLocalMethod_iff hm hs ha hb₂).mp hf₂).2.2
  have hcoeff₁ := cubic_linPart_coeffs_ne_zero ha hb₁ hdet₁
  have hcoeff₂ := cubic_linPart_coeffs_ne_zero ha hb₂ hdet₂
  rintro ⟨d, hd1, hd2, hcop, α, hα, β, hβ, heval⟩
  rw [hcardE] at hd2 hcop
  have hsplit := qm_cubicTrace_split hm hs hndvd hf₁ hf₂ hd1 hcop hα hβ heval
  let M := q ^ 3 - 1
  have hq_sq : 4 ≤ q ^ 2 := by nlinarith
  have hq_cu : q ^ 3 = q * q ^ 2 := by ring
  have hq3_ge : 8 ≤ q ^ 3 := by nlinarith
  have hq_cop : q.Coprime M := Nat.coprime_of_dvd fun k hk hkq hkM ↦
    hk.not_isUnit (isUnit_of_dvd_one ((Nat.dvd_add_right hkM).mp (by
      rw [Nat.sub_add_cancel (by omega)]
      exact hkq.trans (dvd_pow_self q (by decide)))))
  let e₀ := d % M; let e₁ := (d * q) % M; let e₂ := (d * q ^ 2) % M
  have hq2_lt : q ^ 2 + 1 < q ^ 3 := by nlinarith
  have hq_le_q2 : q ≤ q ^ 2 := by nlinarith
  have hM_lt : 1 < M ∧ q < M ∧ q ^ 2 < M := ⟨by omega, by omega, by omega⟩
  have he_lt : e₀ < M ∧ e₁ < M ∧ e₂ < M :=
    ⟨Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega)⟩
  let R : E[X] := C (α * 2 * β ^ (q ^ 2)) * X ^ e₂ +
    C (α * (a + b₂) * β ^ q) * X ^ e₁ + C (α * (a ^ (1 + q ^ 2) + b₂ ^ (1 + q ^ 2)) * β) * X ^ e₀
  have hL₁_eq_R : L₁ = R := by
    let _ : Fintype E := Fintype.ofFinite E
    apply sub_eq_zero.mp
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero (L₁ - R) Function.injective_id
      (fun x ↦ ?_) ?_
    · rw [id_eq, eval_sub, hsplit.1 x, sub_eq_zero]
      dsimp only [R, L₂, cubicLinPart]
      simp only [eval_add, eval_mul, eval_ofNat, eval_C, eval_X_pow, eval_X, mul_pow]
      rw [← pow_mul x d (q ^ 2), ← pow_mul x d q,
        pow_mod_card_sub_one_of_coprime hm (Nat.mul_pos hd1 (by positivity))
          (hcop.mul_left (hq_cop.pow_left 2)) x,
        pow_mod_card_sub_one_of_coprime hm (Nat.mul_pos hd1 (by positivity))
          (hcop.mul_left hq_cop) x,
        pow_mod_card_sub_one_of_coprime hm hd1 hcop x]
      ring
    · have hL₁_deg : L₁.natDegree ≤ q ^ 2 := by
        dsimp only [L₁, cubicLinPart]
        refine (natDegree_add_le _ _).trans
          (max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_)
        · rw [(map_ofNat C 2).symm]; exact natDegree_C_mul_X_pow_le _ _
        · exact (natDegree_C_mul_X_pow_le _ _).trans hq_le_q2
        · exact (natDegree_C_mul_le _ _).trans (natDegree_X_le.trans (by nlinarith))
      have hR_deg : R.natDegree < M := by
        dsimp only [R]
        refine (natDegree_add_le _ _).trans_lt
          (max_lt ((natDegree_add_le _ _).trans_lt (max_lt ?_ ?_)) ?_)
        · exact (natDegree_C_mul_X_pow_le _ _).trans_lt he_lt.2.2
        · exact (natDegree_C_mul_X_pow_le _ _).trans_lt he_lt.2.1
        · exact (natDegree_C_mul_X_pow_le _ _).trans_lt he_lt.1
      have hcardE_fin : Fintype.card E = q ^ 3 := by
        rw [← Nat.card_eq_fintype_card]; exact hcardE
      rw [hcardE_fin]
      exact (natDegree_sub_le _ _).trans_lt (max_lt (by omega) (by omega))
  have h1q : 1 ≠ q := by omega
  have hq2_1 : q ^ 2 ≠ 1 := by nlinarith
  have hq2_q : q ^ 2 ≠ q := by nlinarith
  have hcoeff3 : ∀ (c₂ c₁ c₀ : E) (n₂ n₁ n₀ k : ℕ),
      (C c₂ * X ^ n₂ + C c₁ * X ^ n₁ + C c₀ * X ^ n₀).coeff k =
        (if k = n₂ then c₂ else 0) + (if k = n₁ then c₁ else 0) +
          (if k = n₀ then c₀ else 0) := fun c₂ c₁ c₀ n₂ n₁ n₀ k ↦ by
    simp only [coeff_add, coeff_C_mul_X_pow]
  have hL₁_coeff : L₁.coeff (q ^ 2) = 2 ∧ L₁.coeff q = a + b₁ ∧
      L₁.coeff 1 = a ^ (1 + q ^ 2) + b₁ ^ (1 + q ^ 2) := by
    have hL₁_form : L₁ = C 2 * X ^ (q ^ 2) + C (a + b₁) * X ^ q +
        C (a ^ (1 + q ^ 2) + b₁ ^ (1 + q ^ 2)) * X ^ 1 := by
      dsimp only [L₁, cubicLinPart]; rw [pow_one, (map_ofNat C 2).symm]
    rw [hL₁_form, hcoeff3, hcoeff3, hcoeff3]
    simp only [↓reduceIte, hq2_q, hq2_1, hq2_q.symm, h1q.symm, hq2_1.symm, h1q, add_zero, zero_add,
      and_self]
  have hd_mod : d % M = d := Nat.mod_eq_of_lt (by omega)
  have hq3_mod : q ^ 3 ≡ 1 [MOD M] := by
    rw [Nat.ModEq, Nat.mod_eq_of_lt hM_lt.1]
    have hq3_eq : q ^ 3 = 1 + M := by omega
    rw [hq3_eq, Nat.add_mod_right, Nat.mod_eq_of_lt hM_lt.1]
  have hd_cases : d = 1 ∨ d = q ∨ d = q ^ 2 := by
    have h1_mem : 1 = e₀ ∨ 1 = e₁ ∨ 1 = e₂ := by
      by_contra hnot; push Not at hnot
      have hR1 : R.coeff 1 = 0 := by
        dsimp only [R]; rw [hcoeff3]
        simp only [hnot.1, hnot.2.1, hnot.2.2, ↓reduceIte, add_zero]
      exact hcoeff₁.2 (by rw [← hL₁_coeff.2.2, hL₁_eq_R, hR1])
    rcases h1_mem with h1 | h1 | h1
    · exact Or.inl (by dsimp only [e₀] at h1; rw [hd_mod] at h1; exact h1.symm)
    · right; right
      have hmod : d * q ≡ 1 [MOD M] := by
        rw [Nat.ModEq, Nat.mod_eq_of_lt hM_lt.1]; exact h1.symm
      have hmul := hmod.mul_right (q ^ 2)
      have hlhs : d * q * q ^ 2 = d * q ^ 3 := by ring
      rw [hlhs, one_mul] at hmul
      have hdm : d ≡ q ^ 2 [MOD M] :=
        ((hq3_mod.mul_left d).trans (by rw [mul_one])).symm.trans hmul
      rw [Nat.ModEq, hd_mod, Nat.mod_eq_of_lt hM_lt.2.2] at hdm
      exact hdm
    · right; left
      have hmod : d * q ^ 2 ≡ 1 [MOD M] := by
        rw [Nat.ModEq, Nat.mod_eq_of_lt hM_lt.1]; exact h1.symm
      have hmul := hmod.mul_right q
      have hlhs : d * q ^ 2 * q = d * q ^ 3 := by ring
      rw [hlhs, one_mul] at hmul
      have hdm : d ≡ q [MOD M] :=
        ((hq3_mod.mul_left d).trans (by rw [mul_one])).symm.trans hmul
      rw [Nat.ModEq, hd_mod, Nat.mod_eq_of_lt hM_lt.2.1] at hdm
      exact hdm
  obtain ⟨hβ_q, hα_q⟩ := qm_cubicTrace_pow_q hm hs ha hb₁ hdet₁ hα hβ hd_cases hsplit.2
  have hβ_q2 : β ^ (q ^ 2) = β := by rw [sq, pow_mul, hβ_q, hβ_q]
  let lam : E := α * β
  have hlam0 : lam ≠ 0 := mul_ne_zero hα hβ
  have hlam_q : lam ^ q = lam := by dsimp only [lam]; rw [mul_pow, hα_q, hβ_q]
  have hR_simp : R = C (2 * lam) * X ^ e₂ + C (lam * (a + b₂)) * X ^ e₁ +
      C (lam * (a ^ (1 + q ^ 2) + b₂ ^ (1 + q ^ 2))) * X ^ e₀ := by
    dsimp only [R, lam]; rw [hβ_q2, hβ_q]; ring_nf
  have hR_eq : L₁ = C (2 * lam) * X ^ e₂ + C (lam * (a + b₂)) * X ^ e₁ +
      C (lam * (a ^ (1 + q ^ 2) + b₂ ^ (1 + q ^ 2))) * X ^ e₀ := hL₁_eq_R.trans hR_simp
  rcases hd_cases with rfl | rfl | rfl
  · have he0 : e₀ = 1 := hd_mod
    have he1 : e₁ = q := by dsimp only [e₁]; rw [one_mul]; exact Nat.mod_eq_of_lt hM_lt.2.1
    have he2 : e₂ = q ^ 2 := by dsimp only [e₂]; rw [one_mul]; exact Nat.mod_eq_of_lt hM_lt.2.2
    rw [he0, he1, he2] at hR_eq
    have hc1 : a + b₁ = lam * (a + b₂) := by
      have hc := congrArg (fun f : E[X] ↦ f.coeff q) hR_eq
      rw [hL₁_coeff.2.1, hcoeff3] at hc
      simp only [hq2_q.symm, ↓reduceIte, h1q.symm, zero_add, add_zero] at hc
      exact hc
    have hc0 : a ^ (1 + q ^ 2) + b₁ ^ (1 + q ^ 2) =
        lam * (a ^ (1 + q ^ 2) + b₂ ^ (1 + q ^ 2)) := by
      have hc := congrArg (fun f : E[X] ↦ f.coeff 1) hR_eq
      rw [hL₁_coeff.2.2, hcoeff3] at hc
      simp only [hq2_1.symm, h1q, ↓reduceIte, zero_add] at hc
      exact hc
    have hq2_eq : q ^ 2 = p ^ (2 * m) := by dsimp only [q]; rw [← pow_mul, mul_comm m 2]
    have hlam_q2 : lam ^ (p ^ (2 * m)) = lam := by rw [← hq2_eq, sq, pow_mul, hlam_q, hlam_q]
    have hinv_eq : a⁻¹ + b₁⁻¹ = lam * (a⁻¹ + b₂⁻¹) := by
      have hp2m := congrArg (· ^ (p ^ (2 * m))) hc0
      rw [add_pow_char_pow, mul_pow, hlam_q2, add_pow_char_pow, ← hq2_eq,
        pow_one_add_sq_eq_inv_pow ha, pow_one_add_sq_eq_inv_pow hb₁,
        pow_one_add_sq_eq_inv_pow hb₂, inv_pow, inv_pow, inv_pow,
        pow_q_mul_sq_eq_self ha, pow_q_mul_sq_eq_self hb₁, pow_q_mul_sq_eq_self hb₂] at hp2m
      exact hp2m
    have ha0 : a ≠ 0 := ne_zero_of_mem_cubicUnitCircle ha
    have hb₁0 : b₁ ≠ 0 := ne_zero_of_mem_cubicUnitCircle hb₁
    have hb₂0 : b₂ ≠ 0 := ne_zero_of_mem_cubicUnitCircle hb₂
    have hfrac : lam * ((a + b₂) * (a * b₁)⁻¹) = lam * ((a + b₂) * (a * b₂)⁻¹) := by
      have h1 : a⁻¹ + b₁⁻¹ = (a + b₁) * (a * b₁)⁻¹ := by field_simp [ha0, hb₁0]; ring
      have h2 : a⁻¹ + b₂⁻¹ = (a + b₂) * (a * b₂)⁻¹ := by field_simp [ha0, hb₂0]; ring
      rw [← mul_assoc, ← hc1, ← h1, hinv_eq, h2]
    have hinv_ab : (a * b₁)⁻¹ = (a * b₂)⁻¹ :=
      mul_left_cancel₀ hcoeff₂.1 (mul_left_cancel₀ hlam0 hfrac)
    exact hb_ne (mul_left_cancel₀ ha0 (inv_injective hinv_ab))
  · have he0 : e₀ = q := hd_mod
    have he1 : e₁ = q ^ 2 := by
      dsimp only [e₁]; rw [← sq]; exact Nat.mod_eq_of_lt hM_lt.2.2
    have he2 : e₂ = 1 := by
      dsimp only [e₂]; rw [show q * q ^ 2 = q ^ 3 by ring]
      exact Eq.trans hq3_mod (Nat.mod_eq_of_lt hM_lt.1)
    rw [he0, he1, he2] at hR_eq
    have h1 : (2 : E) = lam * (a + b₂) := by
      have hc := congrArg (fun f : E[X] ↦ f.coeff (q ^ 2)) hR_eq
      rw [hL₁_coeff.1, hcoeff3] at hc
      simp only [hq2_1, ↓reduceIte, hq2_q, zero_add, add_zero] at hc
      exact hc
    have h2 : a + b₁ = lam * (a ^ (1 + q ^ 2) + b₂ ^ (1 + q ^ 2)) := by
      have hc := congrArg (fun f : E[X] ↦ f.coeff q) hR_eq
      rw [hL₁_coeff.2.1, hcoeff3] at hc
      simp only [h1q.symm, hq2_q.symm, ↓reduceIte, zero_add] at hc
      exact hc
    have h3 : a ^ (1 + q ^ 2) + b₁ ^ (1 + q ^ 2) = 2 * lam := by
      have hc := congrArg (fun f : E[X] ↦ f.coeff 1) hR_eq
      rw [hL₁_coeff.2.2, hcoeff3] at hc
      simp only [↓reduceIte, hq2_1.symm, h1q, add_zero] at hc
      exact hc
    rcases eq_or_ne p 2 with rfl | hp2
    · rw [cast_two_eq_zero_galoisField (3 * m), zero_mul] at h3
      exact hcoeff₁.2 h3
    · exact contradiction_of_cubic_cross_eq hp2 ha ha1 hb₁ hb₂ hb_ne hdet₁ hdet₂ hlam_q
        (hb₁_set.resolve_left hp2) (hb₂_set.resolve_left hp2) h1 h2 h3
  · have he0 : e₀ = q ^ 2 := hd_mod
    have he1 : e₁ = 1 := by
      dsimp only [e₁]; rw [show q ^ 2 * q = q ^ 3 by ring]
      exact Eq.trans hq3_mod (Nat.mod_eq_of_lt hM_lt.1)
    have he2 : e₂ = q := by
      dsimp only [e₂]; rw [show q ^ 2 * q ^ 2 = q ^ 3 * q by ring]
      have hmod : q ^ 3 * q ≡ q [MOD M] := by simpa [one_mul] using hq3_mod.mul_right q
      exact Eq.trans hmod (Nat.mod_eq_of_lt hM_lt.2.1)
    rw [he0, he1, he2] at hR_eq
    have hc2 : (2 : E) = lam * (a ^ (1 + q ^ 2) + b₂ ^ (1 + q ^ 2)) := by
      have hc := congrArg (fun f : E[X] ↦ f.coeff (q ^ 2)) hR_eq
      rw [hL₁_coeff.1, hcoeff3] at hc
      simp only [hq2_q, hq2_1, ↓reduceIte, zero_add] at hc
      exact hc
    have hc1 : a + b₁ = 2 * lam := by
      have hc := congrArg (fun f : E[X] ↦ f.coeff q) hR_eq
      rw [hL₁_coeff.2.1, hcoeff3] at hc
      simp only [↓reduceIte, h1q.symm, hq2_q.symm, add_zero] at hc
      exact hc
    have hc0 : a ^ (1 + q ^ 2) + b₁ ^ (1 + q ^ 2) = lam * (a + b₂) := by
      have hc := congrArg (fun f : E[X] ↦ f.coeff 1) hR_eq
      rw [hL₁_coeff.2.2, hcoeff3] at hc
      simp only [h1q, ↓reduceIte, hq2_1.symm, zero_add, add_zero] at hc
      exact hc
    rcases eq_or_ne p 2 with rfl | hp2
    · rw [cast_two_eq_zero_galoisField (3 * m), zero_mul] at hc1
      exact hcoeff₁.1 hc1
    · have h1' : (2 : E) = lam⁻¹ * (a + b₁) :=
        mul_left_cancel₀ hlam0 (by rw [← mul_assoc, mul_inv_cancel₀ hlam0, one_mul, hc1]; ring)
      have h2' : a + b₂ = lam⁻¹ * (a ^ (1 + q ^ 2) + b₁ ^ (1 + q ^ 2)) :=
        mul_left_cancel₀ hlam0 (by rw [← mul_assoc, mul_inv_cancel₀ hlam0, one_mul]; exact hc0.symm)
      have h3' : a ^ (1 + q ^ 2) + b₂ ^ (1 + q ^ 2) = 2 * lam⁻¹ :=
        mul_left_cancel₀ hlam0 (by
          rw [mul_left_comm, mul_inv_cancel₀ hlam0, mul_one]; exact hc2.symm)
      exact contradiction_of_cubic_cross_eq hp2 ha ha1 hb₂ hb₁ hb_ne.symm hdet₂ hdet₁
        (by rw [inv_pow, hlam_q]) (hb₂_set.resolve_left hp2) (hb₁_set.resolve_left hp2) h1' h2' h3'

end Prop44Repaired

end Papers.arxiv_2407_12688
