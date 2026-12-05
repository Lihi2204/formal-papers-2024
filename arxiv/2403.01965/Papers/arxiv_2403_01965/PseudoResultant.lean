module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mrinal Kumar, Varun Ramanathan, Ramprasad
   Saptharishi, Ben Lee Volk, "Towards Deterministic Algorithms for Constant-Depth Factors of
   Constant-Depth Circuits", arXiv:2403.01965, https://arxiv.org/abs/2403.01965. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.MvPolynomial.LastVariable
public import CslibFrontier.Foundations.Data.MvPolynomial.Shift
public import CslibFrontier.Foundations.Data.MvPolynomial.TruncateTotalDegree
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Papers.arxiv_2403_01965.AlgebraPrelims
public import Papers.arxiv_2403_01965.Defs
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pseudo-Quotients, Pseudo-Resultants, and Starting Points (`arXiv:2403.01965`, Sections 3.2 & 4)

This module formalizes Forbes's divisibility testing via pseudo-quotients and the core technical
machinery of Section 4 of `2023-KRSV-Sparse.tex`:

- `forbes_div_testing_uni`, `forbes_div_testing`, and `forbes_div_testing_at`
  (`thm: forbes div testing`, L294–296).
- `coeff_zero_lastVariableEquiv`, `pseudoQuotient_mul_den_eq_num`, `pseudoResultant_mul_den_eq_num`,
  `evalPrefixPoly_pseudoQuotientNum`, `evalPrefixPoly_pseudoResultantNum`, and
  `obs_divisibility_under_substitutions` (`obs: divisibility-under-substitutions`, L313–331).
- `pseudoResultant_ne_zero` and `exists_simple_root_of_uniPseudoResultant_ne_zero`
  (`lem: pseudo-resultant properties`, L336–368).
- `pseudoResultantProdFormula` and `starting_point_for_newton_iteration`
  (`lem:starting-point-for-newton-iteration`, L374–401), achieving the paper's exact bounds
  (`productDepth ≤ max Δ₁ Δ₂ + 2`, `nodeCount ≤ 11 * s₁ * s₂ * D ^ 5`, `totalDegree ≤ 5 * D ^ 2`),
  plus the companion lemma `starting_point_of_zero_const_factor` for the `g(x, 0) = 0` (`g = y`)
  case used in Algorithm 1.
-/

public section

namespace Papers.arxiv_2403_01965

open Cslib.Circuits Cslib.Circuits.Arithmetic Finset MvPolynomial

/-! ### Divisibility testing to PIT (`thm: forbes div testing`, Forbes 2015) -/

private theorem geom_sum_one_sub {R : Type*} [CommRing R] (x : R) (k : ℕ) :
    (1 - x) * ∑ i ∈ range (k + 1), x ^ i = 1 - x ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, mul_add, ih]
    ring

private theorem coeff_pow_eq_zero_of_coeff_zero {R : Type*} [CommRing R] {p : Polynomial R}
    (hp : p.coeff 0 = 0) : ∀ (m i : ℕ), i < m → (p ^ m).coeff i = 0 := by
  intro m
  induction m with
  | zero => intro i hi; omega
  | succ m ih =>
    intro i hi
    rw [pow_succ, Polynomial.coeff_mul]
    refine sum_eq_zero fun x hx => ?_
    have hsum : x.1 + x.2 = i := Finset.mem_antidiagonal.1 hx
    by_cases h2 : x.2 = 0
    · rw [h2, hp, mul_zero]
    · rw [ih x.1 (by omega), zero_mul]

private theorem polyTrunc_mul_eq_zero_of_coeff_lt {R : Type*} [CommRing R] (k : ℕ)
    {h r : Polynomial R} (hr : ∀ i ≤ k, r.coeff i = 0) :
    polyTrunc k (h * r) = 0 := by
  ext i
  rw [coeff_polyTrunc, Polynomial.coeff_zero]
  split_ifs with hi
  · rw [Polynomial.coeff_mul]
    refine sum_eq_zero fun x hx => ?_
    have hsum : x.1 + x.2 = i := Finset.mem_antidiagonal.1 hx
    rw [hr x.2 (by omega), mul_zero]
  · rfl

/-- **Univariate divisibility testing via pseudo-quotients** (`thm: forbes div testing`, L294):
for nonzero `f, g ∈ F[y]` with `g(0) ≠ 0`, `g ∣ f` iff `f - uniPseudoQuotient f g * g = 0`. -/
theorem forbes_div_testing_uni {F : Type*} [Field F] {f g : Polynomial F}
    (hf : f ≠ 0) (hg : g ≠ 0) (hg0 : g.coeff 0 ≠ 0) :
    g ∣ f ↔ f - uniPseudoQuotient f g * g = 0 := by
  constructor
  · rintro ⟨h, hf_eq⟩
    have hh : h ≠ 0 := fun h0 => hf (by rw [hf_eq, h0, mul_zero])
    have hdeg : f.natDegree = g.natDegree + h.natDegree := by
      rw [hf_eq, Polynomial.natDegree_mul hg hh]
    have hle : g.natDegree ≤ f.natDegree := by omega
    have hK : f.natDegree - g.natDegree = h.natDegree := by omega
    set K := f.natDegree - g.natDegree
    set β := g.coeff 0
    set gTilde := 1 - Polynomial.C β⁻¹ * g
    have hgTilde0 : gTilde.coeff 0 = 0 := by
      simp [gTilde, β, inv_mul_cancel₀ hg0]
    have h1sub : 1 - gTilde = Polynomial.C β⁻¹ * g := by simp [gTilde]
    have hprod : Polynomial.C β⁻¹ * f * ∑ i ∈ range (K + 1), gTilde ^ i =
        h - h * gTilde ^ (K + 1) := by
      calc Polynomial.C β⁻¹ * f * ∑ i ∈ range (K + 1), gTilde ^ i
          = h * ((Polynomial.C β⁻¹ * g) * ∑ i ∈ range (K + 1), gTilde ^ i) := by
              rw [hf_eq]; ring
        _ = h * ((1 - gTilde) * ∑ i ∈ range (K + 1), gTilde ^ i) := by rw [← h1sub]
        _ = h * (1 - gTilde ^ (K + 1)) := by rw [geom_sum_one_sub]
        _ = h - h * gTilde ^ (K + 1) := by ring
    have hQ : uniPseudoQuotient f g = h := by
      rw [uniPseudoQuotient_eq_ite]
      rw [ite_eq_left hle]
      change polyTrunc K (Polynomial.C β⁻¹ * f * ∑ i ∈ range (K + 1), gTilde ^ i) = h
      rw [hprod, polyTrunc_sub, polyTrunc_eq_self (by omega),
        polyTrunc_mul_eq_zero_of_coeff_lt K (fun i hi =>
          coeff_pow_eq_zero_of_coeff_zero hgTilde0 (K + 1) i (by omega)), sub_zero]
    rw [hQ, hf_eq, mul_comm, sub_self]
  · intro hsub
    refine ⟨uniPseudoQuotient f g, ?_⟩
    rw [mul_comm]
    exact sub_eq_zero.1 hsub

theorem totalDegree_mul_eq_of_isDomain {σ R : Type*} [CommRing R] [IsDomain R]
    {p q : MvPolynomial σ R} (hp : p ≠ 0) (hq : q ≠ 0) :
    (p * q).totalDegree = p.totalDegree + q.totalDegree := by
  classical
  apply le_antisymm (totalDegree_mul p q)
  have hhp : homogeneousComponent p.totalDegree p ≠ 0 := by
    obtain ⟨m, hm, hdeg⟩ := Finset.exists_mem_eq_sup p.support (p.support_nonempty.2 hp)
      (fun s => s.sum fun _ e => e)
    intro h0
    have hc := congrArg (fun r => r.coeff m) h0
    rw [coeff_homogeneousComponent] at hc
    have hmeq : m.degree = p.totalDegree := by
      rw [Finsupp.degree_apply, totalDegree, hdeg]; rfl
    rw [ite_eq_left hmeq] at hc
    exact (mem_support_iff.1 hm) hc
  have hhq : homogeneousComponent q.totalDegree q ≠ 0 := by
    obtain ⟨m, hm, hdeg⟩ := Finset.exists_mem_eq_sup q.support (q.support_nonempty.2 hq)
      (fun s => s.sum fun _ e => e)
    intro h0
    have hc := congrArg (fun r => r.coeff m) h0
    rw [coeff_homogeneousComponent] at hc
    have hmeq : m.degree = q.totalDegree := by
      rw [Finsupp.degree_apply, totalDegree, hdeg]; rfl
    rw [ite_eq_left hmeq] at hc
    exact (mem_support_iff.1 hm) hc
  have hprod_ne : homogeneousComponent p.totalDegree p * homogeneousComponent q.totalDegree q ≠ 0 :=
    mul_ne_zero hhp hhq
  have hhom_eq : homogeneousComponent (p.totalDegree + q.totalDegree) (p * q) =
      homogeneousComponent p.totalDegree p * homogeneousComponent q.totalDegree q := by
    ext m
    rw [coeff_homogeneousComponent, coeff_mul]
    by_cases hm : m.degree = p.totalDegree + q.totalDegree
    · rw [ite_eq_left hm, coeff_mul]
      refine sum_congr rfl fun x hx => ?_
      have hdeg_sum : x.1.degree + x.2.degree = m.degree := by
        rw [← map_add, Finset.mem_antidiagonal.1 hx]
      rw [coeff_homogeneousComponent, coeff_homogeneousComponent]
      by_cases hx1 : p.coeff x.1 = 0
      · simp [hx1]
      by_cases hx2 : q.coeff x.2 = 0
      · simp [hx2]
      have hle1 : x.1.degree ≤ p.totalDegree := by
        rw [Finsupp.degree_apply]; exact le_totalDegree (mem_support_iff.2 hx1)
      have hle2 : x.2.degree ≤ q.totalDegree := by
        rw [Finsupp.degree_apply]; exact le_totalDegree (mem_support_iff.2 hx2)
      have heq1 : x.1.degree = p.totalDegree := by omega
      have heq2 : x.2.degree = q.totalDegree := by omega
      rw [ite_eq_left heq1, ite_eq_left heq2]
    · rw [ite_eq_right hm, coeff_mul]
      refine (sum_eq_zero fun x hx => ?_).symm
      have hdeg_sum : x.1.degree + x.2.degree = m.degree := by
        rw [← map_add, Finset.mem_antidiagonal.1 hx]
      rw [coeff_homogeneousComponent, coeff_homogeneousComponent]
      split_ifs with h1 h2
      · exfalso; omega
      · simp
      · simp
      · simp
  obtain ⟨m, hm⟩ :=
    (homogeneousComponent (p.totalDegree + q.totalDegree) (p * q)).support_nonempty.2
      (hhom_eq ▸ hprod_ne)
  have hc_ne : (homogeneousComponent (p.totalDegree + q.totalDegree) (p * q)).coeff m ≠ 0 :=
    mem_support_iff.1 hm
  rw [coeff_homogeneousComponent] at hc_ne
  split_ifs at hc_ne with hdeg
  · calc p.totalDegree + q.totalDegree = m.degree := hdeg.symm
      _ = m.sum fun _ e => e := Finsupp.degree_apply m
      _ ≤ (p * q).totalDegree := le_totalDegree (mem_support_iff.2 hc_ne)
  · exact absurd rfl hc_ne

private theorem coeff_pow_eq_zero_of_constantCoeff_zero {σ R : Type*} [CommRing R]
    {p : MvPolynomial σ R} (hp : constantCoeff p = 0) :
    ∀ (m : ℕ) (s : σ →₀ ℕ), s.degree < m → (p ^ m).coeff s = 0 := by
  classical
  intro m
  induction m with
  | zero => intro s hs; omega
  | succ m ih =>
    intro s hs
    rw [pow_succ, coeff_mul]
    refine sum_eq_zero fun x hx => ?_
    have hsum : x.1.degree + x.2.degree = s.degree := by
      rw [← map_add, Finset.mem_antidiagonal.1 hx]
    by_cases h2 : x.2.degree = 0
    · have hx20 : x.2 = 0 := by
        ext i
        by_contra hi
        have hpos : 0 < x.2 i := Nat.pos_of_ne_zero hi
        have hle : x.2 i ≤ x.2.degree := by
          rw [Finsupp.degree_apply]
          exact Finset.single_le_sum (fun _ _ => Nat.zero_le _)
            (Finsupp.mem_support_iff.2 hi)
        omega
      rw [hx20, ← constantCoeff_eq, hp, mul_zero]
    · rw [ih x.1 (by omega), zero_mul]

private theorem truncateTotalDegree_mul_eq_zero_of_coeff_lt {σ R : Type*} [CommRing R] (k : ℕ)
    {h r : MvPolynomial σ R} (hr : ∀ s : σ →₀ ℕ, s.degree ≤ k → r.coeff s = 0) :
    truncateTotalDegree k (h * r) = 0 := by
  classical
  ext s
  rw [coeff_truncateTotalDegree]
  change (if s.degree ≤ k then (h * r).coeff s else 0) = 0
  split_ifs with hs
  · rw [coeff_mul]
    refine sum_eq_zero fun x hx => ?_
    have hsum : x.1.degree + x.2.degree = s.degree := by
      rw [← map_add, Finset.mem_antidiagonal.1 hx]
    rw [hr x.2 (by omega), mul_zero]
  · rfl

/-- **Multivariate divisibility testing to PIT** (`thm: forbes div testing`, L294–296, [Forbes15]):
for nonzero `f, g ∈ F[x]` with `g(0) ≠ 0`, `g ∣ f` iff `f - mvPseudoQuotient f g * g = 0`. -/
theorem forbes_div_testing {σ F : Type*} [Field F] {f g : MvPolynomial σ F}
    (hf : f ≠ 0) (hg : g ≠ 0) (hg0 : constantCoeff g ≠ 0) :
    g ∣ f ↔ f - mvPseudoQuotient f g * g = 0 := by
  constructor
  · rintro ⟨h, hf_eq⟩
    have hh : h ≠ 0 := fun h0 => hf (by rw [hf_eq, h0, mul_zero])
    have hdeg : f.totalDegree = g.totalDegree + h.totalDegree := by
      rw [hf_eq, totalDegree_mul_eq_of_isDomain hg hh]
    have hle : g.totalDegree ≤ f.totalDegree := by omega
    have hK : f.totalDegree - g.totalDegree = h.totalDegree := by omega
    set K := f.totalDegree - g.totalDegree
    set β := constantCoeff g
    set gTilde := 1 - C β⁻¹ * g
    have hgTilde0 : constantCoeff gTilde = 0 := by
      simp [gTilde, β, inv_mul_cancel₀ hg0]
    have h1sub : 1 - gTilde = C β⁻¹ * g := by simp [gTilde]
    have hprod : C β⁻¹ * f * ∑ i ∈ range (K + 1), gTilde ^ i =
        h - h * gTilde ^ (K + 1) := by
      calc C β⁻¹ * f * ∑ i ∈ range (K + 1), gTilde ^ i
          = h * ((C β⁻¹ * g) * ∑ i ∈ range (K + 1), gTilde ^ i) := by
              rw [hf_eq]; ring
        _ = h * ((1 - gTilde) * ∑ i ∈ range (K + 1), gTilde ^ i) := by rw [← h1sub]
        _ = h * (1 - gTilde ^ (K + 1)) := by rw [geom_sum_one_sub]
        _ = h - h * gTilde ^ (K + 1) := by ring
    have hQ : mvPseudoQuotient f g = h := by
      rw [mvPseudoQuotient_eq_ite]
      rw [ite_eq_left hle]
      change truncateTotalDegree K (C β⁻¹ * f * ∑ i ∈ range (K + 1), gTilde ^ i) = h
      rw [hprod]
      have hsub_tr : truncateTotalDegree K (h - h * gTilde ^ (K + 1)) =
          truncateTotalDegree K h - truncateTotalDegree K (h * gTilde ^ (K + 1)) := by
        simpa [truncateTotalDegreeₗ_apply] using map_sub (truncateTotalDegreeₗ (V := σ) (R := F) K)
          h (h * gTilde ^ (K + 1))
      rw [hsub_tr, truncateTotalDegree_eq_self (by omega),
        truncateTotalDegree_mul_eq_zero_of_coeff_lt K (fun s hs =>
          coeff_pow_eq_zero_of_constantCoeff_zero hgTilde0 (K + 1) s (by omega)), sub_zero]
    rw [hQ, hf_eq, mul_comm, sub_self]
  · intro hsub
    refine ⟨mvPseudoQuotient f g, ?_⟩
    rw [mul_comm]
    exact sub_eq_zero.1 hsub

/-- **Divisibility testing around any point `α`** (`defn:pseudo-quotient` +
`thm: forbes div testing`, L289–296): when `g(α) ≠ 0`, `g ∣ f` iff
`f - mvPseudoQuotientAt α f g * g = 0`. -/
theorem forbes_div_testing_at {σ F : Type*} [Field F] (α : σ → F) {f g : MvPolynomial σ F}
    (hf : f ≠ 0) (hg : g ≠ 0) (hgα : eval α g ≠ 0) :
    g ∣ f ↔ f - mvPseudoQuotientAt α f g * g = 0 := by
  have hshift_inj : Function.Injective (shift α : MvPolynomial σ F → MvPolynomial σ F) :=
    shift_injective (RingHom.injective (algebraMap F F)) α
  have hsf : shift α f ≠ 0 := fun h0 => hf (hshift_inj (h0.trans (map_zero _).symm))
  have hsg : shift α g ≠ 0 := fun h0 => hg (hshift_inj (h0.trans (map_zero _).symm))
  have hsg0 : constantCoeff (shift α g) ≠ 0 := by
    rw [constantCoeff_eq, coeff_zero_shift]
    exact hgα
  have hback : ∀ p : MvPolynomial σ F, shift (-α) (shift α p) = p := shift_neg_shift α
  have hdiv_iff : g ∣ f ↔ shift α g ∣ shift α f := by
    constructor
    · rintro ⟨q, rfl⟩; exact ⟨shift α q, map_mul (shift α) g q⟩
    · rintro ⟨q, hq⟩
      refine ⟨shift (-α) q, ?_⟩
      have := congrArg (shift (-α)) hq
      rwa [map_mul, hback, hback] at this
  rw [hdiv_iff, forbes_div_testing hsf hsg hsg0]
  constructor
  · intro h0
    have := congrArg (shift (-α)) h0
    rw [map_sub, map_mul, map_zero, hback, hback] at this
    exact this
  · intro h0
    have := congrArg (shift α) h0
    rw [map_sub, map_mul, map_zero, mvPseudoQuotientAt_eq_shift] at this
    have hfwd : ∀ p : MvPolynomial σ F, shift α (shift (-α) p) = p := fun p => by
      have := shift_neg_shift (-α) p
      simpa using this
    rwa [hfwd] at this

/-! ### Cleared numerator/denominator identities and substitutions
(`obs: divisibility-under-substitutions`, L313–331) -/

private theorem toRatFuncPoly_rename_castSucc {F : Type*} [Field F] {n : ℕ}
    (p : MvPolynomial (Fin n) F) :
    toRatFuncPoly (rename Fin.castSucc p) =
      Polynomial.C (algebraMap (MvPolynomial (Fin n) F) _ p) := by
  rw [toRatFuncPoly_eq_map]
  have hC : lastVariableEquiv F n (rename Fin.castSucc p) = Polynomial.C p := by
    have h : (lastVariableEquiv F n).toAlgHom.comp (rename Fin.castSucc) =
        (Polynomial.CAlgHom (R := F)).comp (AlgHom.id F _) := by
      apply MvPolynomial.algHom_ext
      intro i
      simp [lastVariableEquiv_X_castSucc]
    exact AlgHom.congr_fun h p
  rw [hC, Polynomial.map_C]

private theorem evalPrefixPoly_rename_castSucc {R : Type*} [CommSemiring R] {n : ℕ}
    (a : Fin n → R) (p : MvPolynomial (Fin n) R) :
    evalPrefixPoly a (rename Fin.castSucc p) = Polynomial.C (eval a p) := by
  rw [evalPrefixPoly_eq_map]
  have hC : lastVariableEquiv R n (rename Fin.castSucc p) = Polynomial.C p := by
    have h : (lastVariableEquiv R n).toAlgHom.comp (rename Fin.castSucc) =
        (Polynomial.CAlgHom (R := R)).comp (AlgHom.id R _) := by
      apply MvPolynomial.algHom_ext
      intro i
      simp [lastVariableEquiv_X_castSucc]
    exact AlgHom.congr_fun h p
  rw [hC, Polynomial.map_C]

theorem coeff_zero_lastVariableEquiv {R : Type*} [CommSemiring R] {n : ℕ}
    (p : MvPolynomial (Fin (n + 1)) R) :
    (lastVariableEquiv R n p).coeff 0 = specializeLast 0 p := by
  rw [specializeLast_apply, C_0, Polynomial.coeff_zero_eq_eval_zero]

private theorem coeff_zero_toRatFuncPoly {F : Type*} [Field F] {n : ℕ}
    (p : MvPolynomial (Fin (n + 1)) F) :
    (toRatFuncPoly p).coeff 0 =
      algebraMap (MvPolynomial (Fin n) F) _ (specializeLast 0 p) := by
  rw [toRatFuncPoly_eq_map, Polynomial.coeff_map, coeff_zero_lastVariableEquiv]

private theorem coeff_zero_evalPrefixPoly {R : Type*} [CommSemiring R] {n : ℕ}
    (a : Fin n → R) (p : MvPolynomial (Fin (n + 1)) R) :
    (evalPrefixPoly a p).coeff 0 = eval a (specializeLast 0 p) := by
  rw [evalPrefixPoly_eq_map, Polynomial.coeff_map, coeff_zero_lastVariableEquiv]

theorem eval_specializeLast_zero {R : Type*} [CommSemiring R] {n : ℕ}
    (a : Fin n → R) (p : MvPolynomial (Fin (n + 1)) R) :
    eval a (specializeLast 0 p) = eval (Fin.snoc a 0) p := by
  rw [← eval_evalPrefixPoly, ← Polynomial.coeff_zero_eq_eval_zero, coeff_zero_evalPrefixPoly]

private theorem toRatFuncPoly_truncLastVar {F : Type*} [Field F] {n : ℕ} (k : ℕ)
    (p : MvPolynomial (Fin (n + 1)) F) :
    toRatFuncPoly (truncLastVar k p) = polyTrunc k (toRatFuncPoly p) := by
  rw [toRatFuncPoly_eq_map, lastVariableEquiv_truncLastVar, polyTrunc_map, toRatFuncPoly_eq_map]

private theorem evalPrefixPoly_truncLastVar {R : Type*} [CommSemiring R] {n : ℕ} (k : ℕ)
    (a : Fin n → R) (p : MvPolynomial (Fin (n + 1)) R) :
    evalPrefixPoly a (truncLastVar k p) = polyTrunc k (evalPrefixPoly a p) := by
  rw [evalPrefixPoly_eq_map, lastVariableEquiv_truncLastVar, polyTrunc_map, evalPrefixPoly_eq_map]

private theorem polyTrunc_C_mul {R : Type*} [CommSemiring R] (k : ℕ) (c : R) (p : Polynomial R) :
    polyTrunc k (Polynomial.C c * p) = Polynomial.C c * polyTrunc k p := by
  ext i
  simp only [coeff_polyTrunc, Polynomial.coeff_C_mul]
  split_ifs <;> simp

private theorem cleared_pseudoQuotient_identity {F : Type*} [Field F]
    (s g : Polynomial F) (K : ℕ) (hK : s.natDegree - g.natDegree = K)
    (hle : g.natDegree ≤ s.natDegree) (hg0 : g.coeff 0 ≠ 0) :
    let β := g.coeff 0
    Polynomial.C (β ^ (K + 1)) * uniPseudoQuotient s g =
      polyTrunc K (s * ∑ i ∈ range (K + 1), Polynomial.C (β ^ (K - i)) *
        (Polynomial.C β - g) ^ i) := by
  intro β
  rw [uniPseudoQuotient_eq_ite]
  rw [ite_eq_left hle, hK, ← polyTrunc_C_mul]
  congr 1
  have hCpow : ∀ m : ℕ, Polynomial.C (β ^ m) = Polynomial.C β ^ m := fun m => map_pow _ _ _
  have h1 : Polynomial.C β⁻¹ * s * Polynomial.C (β ^ (K + 1)) = s * Polynomial.C (β ^ K) := by
    rw [pow_succ, map_mul]
    have hinv : Polynomial.C β⁻¹ * Polynomial.C β = 1 := by
      rw [← map_mul, inv_mul_cancel₀ hg0, map_one]
    calc Polynomial.C β⁻¹ * s * (Polynomial.C (β ^ K) * Polynomial.C β)
        = s * Polynomial.C (β ^ K) * (Polynomial.C β⁻¹ * Polynomial.C β) := by ring
      _ = s * Polynomial.C (β ^ K) := by rw [hinv, mul_one]
  change Polynomial.C (β ^ (K + 1)) * (Polynomial.C β⁻¹ * s * ∑ i ∈ range (K + 1),
      (1 - Polynomial.C β⁻¹ * g) ^ i) = _
  rw [← mul_assoc, mul_comm (Polynomial.C (β ^ (K + 1))), h1, Finset.mul_sum, Finset.mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hik : i ≤ K := Nat.lt_succ_iff.1 (mem_range.1 hi)
  have hpow_split : Polynomial.C (β ^ K) = Polynomial.C (β ^ (K - i)) * Polynomial.C (β ^ i) := by
    rw [← map_mul, ← pow_add, Nat.sub_add_cancel hik]
  have hterm : Polynomial.C (β ^ i) * (1 - Polynomial.C β⁻¹ * g) ^ i =
      (Polynomial.C β - g) ^ i := by
    rw [hCpow, ← mul_pow]
    congr 1
    rw [mul_sub, mul_one, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hg0, map_one, one_mul]
  calc s * Polynomial.C (β ^ K) * (1 - Polynomial.C β⁻¹ * g) ^ i
      = s * Polynomial.C (β ^ (K - i)) * (Polynomial.C (β ^ i) *
          (1 - Polynomial.C β⁻¹ * g) ^ i) := by rw [hpow_split]; ring
    _ = s * (Polynomial.C (β ^ (K - i)) * (Polynomial.C β - g) ^ i) := by rw [hterm]; ring

/-- Clearing denominators in `pseudoQuotient`:
`P_den(x) · Q(x, y) = Q_num(x, y)` in `F(x)[y]` whenever `g(x, 0) ≠ 0`. -/
theorem pseudoQuotient_mul_den_eq_num {F : Type*} [Field F] {n : ℕ}
    {f g : MvPolynomial (Fin (n + 1)) F} (hg0 : specializeLast 0 g ≠ 0) :
    Polynomial.C (algebraMap (MvPolynomial (Fin n) F) _ (pseudoResultantDen f g)) *
        uniPseudoQuotient (toRatFuncPoly (derivSq f)) (toRatFuncPoly g) =
      toRatFuncPoly (pseudoQuotientNum f g) := by
  let φ := algebraMap (MvPolynomial (Fin n) F) (FractionRing (MvPolynomial (Fin n) F))
  have hφ : Function.Injective φ := IsFractionRing.injective _ _
  have hg0K : (toRatFuncPoly g).coeff 0 ≠ 0 := by
    rw [coeff_zero_toRatFuncPoly]
    exact fun h0 => hg0 (hφ (h0.trans (map_zero φ).symm))
  have hds : (toRatFuncPoly (derivSq f)).natDegree = (derivSq f).degreeOf (Fin.last n) :=
    natDegree_toRatFuncPoly _
  have hdg : (toRatFuncPoly g).natDegree = g.degreeOf (Fin.last n) := natDegree_toRatFuncPoly _
  rw [pseudoResultantDen_eq_pow, pseudoQuotientNum_eq_ite]
  by_cases hle : g.degreeOf (Fin.last n) ≤ (derivSq f).degreeOf (Fin.last n)
  · rw [ite_eq_left hle, map_pow]
    have hK : (toRatFuncPoly (derivSq f)).natDegree - (toRatFuncPoly g).natDegree =
        (derivSq f).degreeOf (Fin.last n) - g.degreeOf (Fin.last n) := by rw [hds, hdg]
    have hcle := cleared_pseudoQuotient_identity (toRatFuncPoly (derivSq f)) (toRatFuncPoly g)
      ((derivSq f).degreeOf (Fin.last n) - g.degreeOf (Fin.last n)) hK (by omega) hg0K
    rw [coeff_zero_toRatFuncPoly] at hcle
    rw [hcle, toRatFuncPoly_truncLastVar]
    congr 1
    rw [toRatFuncPoly_mul]
    congr 1
    simp only [toRatFuncPoly_eq_map, map_sum, map_mul, map_pow, map_sub, Polynomial.map_sum,
      Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub]
    refine sum_congr rfl fun i _ => ?_
    have hg0_eq : (lastVariableEquiv F n (rename Fin.castSucc (specializeLast 0 g))).map φ =
        Polynomial.C (φ (specializeLast 0 g)) := toRatFuncPoly_rename_castSucc _
    rw [hg0_eq, ← Polynomial.C_pow]
  · rw [ite_eq_right hle]
    rw [uniPseudoQuotient_eq_ite]
    rw [ite_eq_right (by omega), mul_zero, toRatFuncPoly_eq_map, map_zero, Polynomial.map_zero]

/-- Clearing denominators in the pseudo-resultant:
`P_den(x) · R_{f,g}(x, y) = P_num(x, y)` in `F(x)[y]` whenever `g(x, 0) ≠ 0`. -/
theorem pseudoResultant_mul_den_eq_num {F : Type*} [Field F] {n : ℕ}
    {f g : MvPolynomial (Fin (n + 1)) F} (hg0 : specializeLast 0 g ≠ 0) :
    Polynomial.C (algebraMap (MvPolynomial (Fin n) F) _ (pseudoResultantDen f g)) *
        pseudoResultant f g =
      toRatFuncPoly (pseudoResultantNum f g) := by
  rw [pseudoResultant_eq_sub, mul_sub, ← mul_assoc, pseudoQuotient_mul_den_eq_num hg0,
    pseudoResultantNum_eq_sub]
  simp only [toRatFuncPoly_eq_map, map_sub, map_mul, Polynomial.map_sub, Polynomial.map_mul]
  have hden := toRatFuncPoly_rename_castSucc (pseudoResultantDen f g)
  rw [toRatFuncPoly_eq_map] at hden
  rw [hden]

private theorem monic_evalPrefixPoly {R : Type*} [CommSemiring R] {n : ℕ}
    (a : Fin n → R) {p : MvPolynomial (Fin (n + 1)) R} (hp : (lastVariableEquiv R n p).Monic) :
    (evalPrefixPoly a p).Monic :=
  hp.map (eval a)

theorem natDegree_evalPrefixPoly_of_monic' {R : Type*} [CommRing R] [Nontrivial R] {n : ℕ}
    (a : Fin n → R) {p : MvPolynomial (Fin (n + 1)) R} (hp : (lastVariableEquiv R n p).Monic) :
    (evalPrefixPoly a p).natDegree = p.degreeOf (Fin.last n) := by
  rw [evalPrefixPoly_eq_map, hp.natDegree_map (eval a), natDegree_lastVariableEquiv]

theorem natDegree_derivSq_of_monic {F : Type*} [Field F] [CharZero F] {n : ℕ}
    {f : MvPolynomial (Fin (n + 1)) F} (hf : (lastVariableEquiv F n f).Monic) :
    (derivSq f).degreeOf (Fin.last n) = 2 * (f.degreeOf (Fin.last n) - 1) := by
  set P := lastVariableEquiv F n f
  have hPdeg : P.natDegree = f.degreeOf (Fin.last n) := natDegree_lastVariableEquiv f
  rw [← natDegree_lastVariableEquiv, lastVariableEquiv_derivSq, uniDerivSq_eq_sq]
  change (P.derivative ^ 2).natDegree = 2 * (f.degreeOf (Fin.last n) - 1)
  rcases Nat.eq_zero_or_pos P.natDegree with h0 | hpos
  · have hP1 : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero h0
    rw [hP1, Polynomial.derivative_C, zero_pow two_ne_zero, Polynomial.natDegree_zero]
    omega
  · have hlc_d : P.derivative.coeff (P.natDegree - 1) = C (P.natDegree : F) := by
      rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hpos, ← Polynomial.leadingCoeff,
        hf.leadingCoeff, one_mul]
      have hcast : ((P.natDegree - 1 : ℕ) : MvPolynomial (Fin n) F) + 1 =
          C (P.natDegree : F) := by
        rw [C_eq_natCast]
        norm_cast
        omega
      exact hcast
    have hlc_ne : P.derivative.coeff (P.natDegree - 1) ≠ 0 := by
      rw [hlc_d]
      exact C_ne_zero.2 (Nat.cast_ne_zero.2 hpos.ne')
    have hdeg_d : P.derivative.natDegree = P.natDegree - 1 := by
      apply le_antisymm
      · exact Nat.le_sub_one_of_lt (Polynomial.natDegree_derivative_lt hpos.ne')
      · exact Polynomial.le_natDegree_of_ne_zero hlc_ne
    have hd_ne : P.derivative ≠ 0 := fun h => hlc_ne (by rw [h, Polynomial.coeff_zero])
    rw [sq, Polynomial.natDegree_mul hd_ne hd_ne, hdeg_d, hPdeg]
    omega

private theorem natDegree_uniDerivSq_of_monic {F : Type*} [Field F] [CharZero F]
    {p : Polynomial F} (hp : p.Monic) :
    (uniDerivSq p).natDegree = 2 * (p.natDegree - 1) := by
  rw [uniDerivSq_eq_sq]
  rcases Nat.eq_zero_or_pos p.natDegree with h0 | hpos
  · conv_lhs => rw [Polynomial.eq_C_of_natDegree_eq_zero h0]
    simp [h0]
  · have hlc_d : p.derivative.coeff (p.natDegree - 1) = (p.natDegree : F) := by
      rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hpos, ← Polynomial.leadingCoeff,
        hp.leadingCoeff, one_mul]
      norm_cast
      omega
    have hlc_ne : p.derivative.coeff (p.natDegree - 1) ≠ 0 := by
      rw [hlc_d]; exact Nat.cast_ne_zero.2 hpos.ne'
    have hdeg_d : p.derivative.natDegree = p.natDegree - 1 :=
      le_antisymm (Nat.le_sub_one_of_lt (Polynomial.natDegree_derivative_lt hpos.ne'))
        (Polynomial.le_natDegree_of_ne_zero hlc_ne)
    have hd_ne : p.derivative ≠ 0 := fun h => hlc_ne (by rw [h, Polynomial.coeff_zero])
    rw [sq, Polynomial.natDegree_mul hd_ne hd_ne, hdeg_d]
    omega

private theorem evalPrefixPoly_pseudoQuotientNum_of_deg {F : Type*} [Field F] [CharZero F] {n : ℕ}
    (a : Fin n → F) {f g : MvPolynomial (Fin (n + 1)) F}
    (hf : (lastVariableEquiv F n f).Monic)
    (hg_deg : (evalPrefixPoly a g).natDegree = g.degreeOf (Fin.last n))
    (hg0 : eval (Fin.snoc a 0) g ≠ 0) :
    Polynomial.C (eval a (pseudoResultantDen f g)) *
        uniPseudoQuotient (uniDerivSq (evalPrefixPoly a f)) (evalPrefixPoly a g) =
      evalPrefixPoly a (pseudoQuotientNum f g) := by
  have hg0' : (evalPrefixPoly a g).coeff 0 ≠ 0 := by
    rwa [coeff_zero_evalPrefixPoly, eval_specializeLast_zero]
  have hds : (uniDerivSq (evalPrefixPoly a f)).natDegree = (derivSq f).degreeOf (Fin.last n) := by
    rw [natDegree_uniDerivSq_of_monic (monic_evalPrefixPoly a hf),
      natDegree_evalPrefixPoly_of_monic' a hf, natDegree_derivSq_of_monic hf]
  rw [pseudoResultantDen_eq_pow, pseudoQuotientNum_eq_ite]
  by_cases hle : g.degreeOf (Fin.last n) ≤ (derivSq f).degreeOf (Fin.last n)
  · rw [ite_eq_left hle, map_pow]
    have hK : (uniDerivSq (evalPrefixPoly a f)).natDegree - (evalPrefixPoly a g).natDegree =
        (derivSq f).degreeOf (Fin.last n) - g.degreeOf (Fin.last n) := by rw [hds, hg_deg]
    have hcle := cleared_pseudoQuotient_identity (uniDerivSq (evalPrefixPoly a f))
      (evalPrefixPoly a g) ((derivSq f).degreeOf (Fin.last n) - g.degreeOf (Fin.last n))
      hK (by omega) hg0'
    rw [coeff_zero_evalPrefixPoly] at hcle
    rw [hcle, evalPrefixPoly_truncLastVar]
    congr 1
    rw [evalPrefixPoly_mul, evalPrefixPoly_derivSq]
    congr 1
    simp only [evalPrefixPoly_eq_map, map_sum, map_mul, map_pow, map_sub, Polynomial.map_sum,
      Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub]
    refine sum_congr rfl fun i _ => ?_
    have hg0_eq : (lastVariableEquiv F n (rename Fin.castSucc (specializeLast 0 g))).map (eval a) =
        Polynomial.C (eval a (specializeLast 0 g)) := evalPrefixPoly_rename_castSucc a _
    rw [hg0_eq, ← Polynomial.C_pow]
  · rw [ite_eq_right hle]
    rw [uniPseudoQuotient_eq_ite]
    rw [ite_eq_right (by omega), mul_zero, evalPrefixPoly_eq_map, map_zero, Polynomial.map_zero]

/-- **Cleared substitution identity for the pseudo-resultant**
(`obs: divisibility-under-substitutions`, L313–331):
if `f` is monic in `y`, `deg_y(g(a, y)) = deg_y(g)` (in particular whenever `g` is monic in `y` or
divides `f`), and `g(a, 0) ≠ 0`, then
`P_den(a) · R_{f(a, y), g(a, y)}(y) = P_num(a, y)`. -/
theorem evalPrefixPoly_pseudoResultantNum {F : Type*} [Field F] [CharZero F] {n : ℕ}
    (a : Fin n → F) {f g : MvPolynomial (Fin (n + 1)) F}
    (hf : (lastVariableEquiv F n f).Monic)
    (hg_deg : (evalPrefixPoly a g).natDegree = g.degreeOf (Fin.last n))
    (hg0 : eval (Fin.snoc a 0) g ≠ 0) :
    Polynomial.C (eval a (pseudoResultantDen f g)) *
        uniPseudoResultant (evalPrefixPoly a f) (evalPrefixPoly a g) =
      evalPrefixPoly a (pseudoResultantNum f g) := by
  rw [uniPseudoResultant_eq_sub, mul_sub, ← mul_assoc,
    evalPrefixPoly_pseudoQuotientNum_of_deg a hf hg_deg hg0, pseudoResultantNum_eq_sub,
    ← evalPrefixPoly_derivSq]
  simp only [evalPrefixPoly_eq_map, map_sub, map_mul, Polynomial.map_sub, Polynomial.map_mul]
  have hden := evalPrefixPoly_rename_castSucc a (pseudoResultantDen f g)
  rw [evalPrefixPoly_eq_map] at hden
  rw [hden]

/-- **Observation `obs: divisibility-under-substitutions`** (L313–331):
for `f, g ∈ F[x, y]` monic in `y` and `a ∈ Fⁿ` with `g(a, 0) ≠ 0`, evaluating the cleared rational
expressions `Q(x, y) = Q_num / P_den` and `R_{f,g}(x, y) = P_num / P_den` at `x = a` yields the
exact univariate pseudo-quotient `Q'(y)` and univariate pseudo-resultant `R_{f(a, y), g(a, y)}(y)`.
-/
theorem obs_divisibility_under_substitutions {F : Type*} [Field F] [CharZero F] {n : ℕ}
    (a : Fin n → F) {f g : MvPolynomial (Fin (n + 1)) F}
    (hf : (lastVariableEquiv F n f).Monic) (hg : (lastVariableEquiv F n g).Monic)
    (hg0 : eval (Fin.snoc a 0) g ≠ 0) :
    eval a (pseudoResultantDen f g) ≠ 0 ∧
      Polynomial.C (eval a (pseudoResultantDen f g))⁻¹ * evalPrefixPoly a (pseudoQuotientNum f g) =
        uniPseudoQuotient (uniDerivSq (evalPrefixPoly a f)) (evalPrefixPoly a g) ∧
      Polynomial.C (eval a (pseudoResultantDen f g))⁻¹ * evalPrefixPoly a (pseudoResultantNum f g) =
        uniPseudoResultant (evalPrefixPoly a f) (evalPrefixPoly a g) := by
  have hg_deg : (evalPrefixPoly a g).natDegree = g.degreeOf (Fin.last n) :=
    natDegree_evalPrefixPoly_of_monic' a hg
  have hden_ne : eval a (pseudoResultantDen f g) ≠ 0 := by
    rw [pseudoResultantDen_eq_pow]
    rw [map_pow]
    exact pow_ne_zero _ (by rwa [eval_specializeLast_zero])
  refine ⟨hden_ne, ?_, ?_⟩
  · rw [← evalPrefixPoly_pseudoQuotientNum_of_deg a hf hg_deg hg0, ← mul_assoc, ← map_mul,
      inv_mul_cancel₀ hden_ne, map_one, one_mul]
  · rw [← evalPrefixPoly_pseudoResultantNum a hf hg_deg hg0, ← mul_assoc, ← map_mul,
      inv_mul_cancel₀ hden_ne, map_one, one_mul]

/-! ### Properties of the pseudo-resultant (`lem: pseudo-resultant properties`, L336–368) -/

private theorem leadingCoeff_isUnit_of_dvd_monic {F : Type*} [Field F] {n : ℕ}
    {f g : MvPolynomial (Fin (n + 1)) F} (hf : (lastVariableEquiv F n f).Monic) (hdvd : g ∣ f) :
    IsUnit (lastVariableEquiv F n g).leadingCoeff := by
  obtain ⟨h, hfh⟩ := hdvd
  have hmul := congrArg (lastVariableEquiv F n) hfh
  rw [map_mul] at hmul
  have hlc : (lastVariableEquiv F n g).leadingCoeff *
      (lastVariableEquiv F n h).leadingCoeff = 1 := by
    rw [← Polynomial.leadingCoeff_mul, ← hmul, hf.leadingCoeff]
  exact IsUnit.of_mul_eq_one _ hlc

private theorem isPrimitive_of_isUnit_leadingCoeff {R : Type*} [CommRing R] {p : Polynomial R}
    (hu : IsUnit p.leadingCoeff) : p.IsPrimitive := by
  intro r hr
  obtain ⟨q, hq⟩ := hr
  have hlc : p.leadingCoeff = r * q.coeff p.natDegree := by
    rw [Polynomial.leadingCoeff, hq, Polynomial.coeff_C_mul]
  obtain ⟨v, hv⟩ := hu
  refine IsUnit.of_mul_eq_one (q.coeff p.natDegree * (v⁻¹ : Rˣ)) ?_
  calc r * (q.coeff p.natDegree * ↑v⁻¹) = (r * q.coeff p.natDegree) * ↑v⁻¹ := by ring
    _ = p.leadingCoeff * ↑v⁻¹ := by rw [← hlc]
    _ = ↑v * ↑v⁻¹ := by rw [hv]
    _ = 1 := Units.mul_inv v

private theorem natDegree_evalPrefixPoly_of_dvd_monic {F : Type*} [Field F] {n : ℕ}
    (a : Fin n → F) {f g : MvPolynomial (Fin (n + 1)) F}
    (hf : (lastVariableEquiv F n f).Monic) (hdvd : g ∣ f) :
    (evalPrefixPoly a g).natDegree = g.degreeOf (Fin.last n) := by
  have hu := leadingCoeff_isUnit_of_dvd_monic hf hdvd
  have hne : eval a (lastVariableEquiv F n g).leadingCoeff ≠ 0 := (hu.map (eval a)).ne_zero
  rw [evalPrefixPoly_eq_map, ← natDegree_lastVariableEquiv]
  exact le_antisymm Polynomial.natDegree_map_le
    (Polynomial.le_natDegree_of_ne_zero (by rw [Polynomial.coeff_map]; exact hne))

/-- **Properties of the pseudo-resultant — Part 1** (`lem: pseudo-resultant properties`, L339):
if `f ∈ F[x, y]` is monic in `y` (`char F = 0`), `f = g * h` with `g` irreducible, `g ∤ h`, and
`1 ≤ deg_y(g)`, then `g ∤ S_f` in both `F[x, y]` and `F(x)[y]`, and `R_{f,g} ≠ 0` in `F(x)[y]`;
moreover, when `g(x, 0) ≠ 0`, `P_num(x, y) ≠ 0` and `P_den(x) ≠ 0`. -/
theorem pseudoResultant_ne_zero {F : Type*} [Field F] [CharZero F] {n : ℕ}
    {f g h : MvPolynomial (Fin (n + 1)) F} (hf : (lastVariableEquiv F n f).Monic)
    (hfac : f = g * h) (hgirr : Irreducible g) (hndvd : ¬ g ∣ h)
    (hgdeg : 1 ≤ g.degreeOf (Fin.last n)) :
    ¬ g ∣ derivSq f ∧
      ¬ toRatFuncPoly g ∣ toRatFuncPoly (derivSq f) ∧
      pseudoResultant f g ≠ 0 := by
  let e := lastVariableEquiv F n
  set G := e g
  set H := e h
  have hGirr : Irreducible G := (MulEquiv.irreducible_iff (f := e.toMulEquiv)).2 hgirr
  have hGprime : Prime G := UniqueFactorizationMonoid.irreducible_iff_prime.1 hGirr
  have hGndvdH : ¬ G ∣ H := fun hd => hndvd (by
    obtain ⟨q, hq⟩ := hd
    exact ⟨e.symm q, by apply e.injective; rw [map_mul, e.apply_symm_apply]; exact hq⟩)
  have hGdeg : 1 ≤ G.natDegree := by rwa [natDegree_lastVariableEquiv]
  have hGndvd_dG : ¬ G ∣ G.derivative := by
    intro hd
    have hGderiv_ne : G.derivative ≠ 0 := by
      intro h0
      have hlc := congrArg (fun p : Polynomial (MvPolynomial (Fin n) F) =>
        p.coeff (G.natDegree - 1)) h0
      rw [Polynomial.coeff_derivative, Polynomial.coeff_zero, Nat.sub_add_cancel hGdeg] at hlc
      have hcast : ((G.natDegree - 1 : ℕ) : MvPolynomial (Fin n) F) + 1 =
          C (G.natDegree : F) := by
        rw [C_eq_natCast]; norm_cast; omega
      rw [hcast] at hlc
      exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.2 hGirr.ne_zero)
        (C_ne_zero.2 (Nat.cast_ne_zero.2 (by omega))) hlc
    have hle := Polynomial.natDegree_le_of_dvd hd hGderiv_ne
    have hlt := Polynomial.natDegree_derivative_lt (by omega : G.natDegree ≠ 0)
    omega
  have hndvd_Sf : ¬ g ∣ derivSq f := by
    intro hd
    have hG_Sf : G ∣ (G * H).derivative ^ 2 := by
      obtain ⟨q, hq⟩ := hd
      refine ⟨e q, ?_⟩
      have := congrArg e hq
      rw [lastVariableEquiv_derivSq, uniDerivSq_eq_sq, hfac] at this
      simpa [G, H, map_mul] using this
    have hG_df : G ∣ (G * H).derivative := hGprime.dvd_of_dvd_pow hG_Sf
    rw [Polynomial.derivative_mul] at hG_df
    have hG_prod : G ∣ G.derivative * H := by
      obtain ⟨q, hq⟩ := hG_df
      refine ⟨q - H.derivative, ?_⟩
      linear_combination hq
    rcases hGprime.dvd_or_dvd hG_prod with hd1 | hd2
    · exact hGndvd_dG hd1
    · exact hGndvdH hd2
  have hGprim : G.IsPrimitive :=
    isPrimitive_of_isUnit_leadingCoeff (leadingCoeff_isUnit_of_dvd_monic hf ⟨h, hfac⟩)
  have hndvd_K : ¬ toRatFuncPoly g ∣ toRatFuncPoly (derivSq f) := by
    intro hdK
    apply hndvd_Sf
    have hdR : G ∣ e (derivSq f) :=
      hGprim.dvd_of_fraction_map_dvd_fraction_map hdK
    obtain ⟨q, hq⟩ := hdR
    exact ⟨e.symm q, by apply e.injective; rw [map_mul, e.apply_symm_apply]; exact hq⟩
  have hSf_ne : toRatFuncPoly (derivSq f) ≠ 0 := by
    intro h0
    apply hndvd_K
    rw [h0]
    exact dvd_zero _
  have hgK_ne : toRatFuncPoly g ≠ 0 := by
    intro h0
    have hdeg := natDegree_toRatFuncPoly g
    rw [h0, Polynomial.natDegree_zero] at hdeg
    omega
  refine ⟨hndvd_Sf, hndvd_K, ?_⟩
  by_cases hg0 : (toRatFuncPoly g).coeff 0 = 0
  · rw [pseudoResultant_eq_sub, uniPseudoQuotient_eq_ite]
    rw [hg0, inv_zero, map_zero, zero_mul, zero_mul]
    split_ifs <;> simp [polyTrunc_zero, hSf_ne]
  · intro hR0
    exact hndvd_K ((forbes_div_testing_uni hSf_ne hgK_ne hg0).2 hR0)

theorem pseudoResultantNum_ne_zero {F : Type*} [Field F] [CharZero F] {n : ℕ}
    {f g h : MvPolynomial (Fin (n + 1)) F} (hf : (lastVariableEquiv F n f).Monic)
    (hfac : f = g * h) (hgirr : Irreducible g) (hndvd : ¬ g ∣ h)
    (hgdeg : 1 ≤ g.degreeOf (Fin.last n)) (hg0 : specializeLast 0 g ≠ 0) :
    pseudoResultantNum f g ≠ 0 ∧ pseudoResultantDen f g ≠ 0 := by
  have hden_ne : pseudoResultantDen f g ≠ 0 :=
    pow_ne_zero _ hg0
  have hR_ne := (pseudoResultant_ne_zero hf hfac hgirr hndvd hgdeg).2.2
  have hnum_ne : pseudoResultantNum f g ≠ 0 := by
    intro h0
    have hmul := pseudoResultant_mul_den_eq_num (f := f) hg0
    rw [h0, toRatFuncPoly_eq_map, map_zero, Polynomial.map_zero] at hmul
    rcases mul_eq_zero.1 hmul with hC0 | hR0
    · have hφ := IsFractionRing.injective (MvPolynomial (Fin n) F)
        (FractionRing (MvPolynomial (Fin n) F))
      exact hden_ne (hφ ((Polynomial.C_eq_zero.1 hC0).trans (map_zero _).symm))
    · exact hR_ne hR0
  exact ⟨hnum_ne, hden_ne⟩

private theorem dvd_map_iff_of_field {F K : Type*} [Field F] [Field K] (φ : F →+* K)
    {p q : Polynomial F} (hp : p ≠ 0) :
    p.map φ ∣ q.map φ ↔ p ∣ q := by
  constructor
  · intro hd
    set pM := Polynomial.C p.leadingCoeff⁻¹ * p
    have hpM_monic : pM.Monic := Polynomial.monic_mul_leadingCoeff_inv hp |> fun hm => by
      simpa [pM, mul_comm] using hm
    have hunit : IsUnit (Polynomial.C p.leadingCoeff⁻¹ : Polynomial F) :=
      Polynomial.isUnit_C.2
        (isUnit_iff_ne_zero.2 (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.2 hp)))
    have hdM : pM.map φ ∣ q.map φ := by
      rw [Polynomial.map_mul]
      exact ((hunit.map (Polynomial.mapRingHom φ)).mul_left_dvd).2 hd
    have hmod0 : (q.map φ) %ₘ (pM.map φ) = 0 :=
      (Polynomial.modByMonic_eq_zero_iff_dvd (hpM_monic.map φ)).2 hdM
    rw [← Polynomial.map_modByMonic φ hpM_monic] at hmod0
    have hmodF0 : q %ₘ pM = 0 :=
      (Polynomial.map_eq_zero_iff φ.injective).1 hmod0
    have hdF : pM ∣ q := (Polynomial.modByMonic_eq_zero_iff_dvd hpM_monic).1 hmodF0
    exact (hunit.mul_left_dvd).1 hdF
  · exact Polynomial.map_dvd φ

private theorem pow_dvd_deriv_sq_of_dvd {K : Type*} [Field K] {g h : Polynomial K} {u : K}
    {e : ℕ} (he : 2 ≤ e) (hdvd : (Polynomial.X - Polynomial.C u) ^ e ∣ g) :
    (Polynomial.X - Polynomial.C u) ^ e ∣ (g * h).derivative ^ 2 := by
  obtain ⟨q, hq⟩ := hdvd
  set L := Polynomial.X - Polynomial.C u
  have hdL : L.derivative = 1 := by simp [L]
  have hd_g : L ^ (e - 1) ∣ g.derivative := by
    rw [hq, Polynomial.derivative_mul, Polynomial.derivative_pow, hdL, mul_one]
    have hpow : L ^ e = L ^ (e - 1) * L := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ e)]
    refine ⟨Polynomial.C (e : K) * q + L * q.derivative, ?_⟩
    rw [hpow]
    ring
  have hd_f : L ^ (e - 1) ∣ (g * h).derivative := by
    rw [Polynomial.derivative_mul]
    have hd_g' : L ^ (e - 1) ∣ g :=
      (pow_dvd_pow L (Nat.sub_le e 1)).trans ⟨q, hq⟩
    exact dvd_add (dvd_mul_of_dvd_left hd_g h) (dvd_mul_of_dvd_left hd_g' h.derivative)
  have hd_sq : (L ^ (e - 1)) ^ 2 ∣ (g * h).derivative ^ 2 := pow_dvd_pow_of_dvd hd_f 2
  rw [← pow_mul] at hd_sq
  exact (pow_dvd_pow L (by omega : e ≤ (e - 1) * 2)).trans hd_sq

/-- **Properties of the pseudo-resultant — Part 2** (`lem: pseudo-resultant properties`, L340):
for any `a ∈ Fⁿ` with `g(a, 0) ≠ 0` and `R_{f(a, y), g(a, y)} ≠ 0`, there exists a root
`u ∈ AlgebraicClosure F` of `g(a, y)` (hence of `f(a, y)`) such that `h(a, u) ≠ 0` and
`∂_y f(a, u) ≠ 0`; in particular, `u` is a multiplicity-1 root of `f(a, y)`. -/
theorem exists_simple_root_of_uniPseudoResultant_ne_zero {F : Type*} [Field F] {n : ℕ}
    {f g h : MvPolynomial (Fin (n + 1)) F} (hfac : f = g * h) (a : Fin n → F)
    (hg0 : eval (Fin.snoc a 0) g ≠ 0)
    (hR : uniPseudoResultant (evalPrefixPoly a f) (evalPrefixPoly a g) ≠ 0) :
    let φ := algebraMap F (AlgebraicClosure F)
    ∃ u : AlgebraicClosure F,
      ((evalPrefixPoly a g).map φ).eval u = 0 ∧
      ((evalPrefixPoly a f).map φ).eval u = 0 ∧
      ((evalPrefixPoly a h).map φ).eval u ≠ 0 ∧
      ((evalPrefixPoly a f).derivative.map φ).eval u ≠ 0 ∧
      ((evalPrefixPoly a f).map φ).rootMultiplicity u = 1 := by
  classical
  intro φ
  set fa := evalPrefixPoly a f
  set ga := evalPrefixPoly a g
  set ha := evalPrefixPoly a h
  have hfa_eq : fa = ga * ha := by dsimp only [fa, ga, ha]; rw [hfac, evalPrefixPoly_mul]
  have hga0 : ga.coeff 0 ≠ 0 := by rwa [coeff_zero_evalPrefixPoly, eval_specializeLast_zero]
  have hga_ne : ga ≠ 0 := fun h0 => hga0 (by rw [h0, Polynomial.coeff_zero])
  have hSfa_ne : uniDerivSq fa ≠ 0 := by
    intro h0
    apply hR
    rw [uniPseudoResultant_eq_sub, uniPseudoQuotient_eq_ite]
    rw [h0]
    split_ifs <;> simp [polyTrunc_zero]
  have hndvdF : ¬ ga ∣ uniDerivSq fa := fun hd =>
    hR ((forbes_div_testing_uni hSfa_ne hga_ne hga0).1 hd)
  set fK := fa.map φ
  set gK := ga.map φ
  set hK := ha.map φ
  have hfK_eq : fK = gK * hK := by dsimp only [fK, gK, hK]; rw [hfa_eq, Polynomial.map_mul]
  have hgK_ne : gK ≠ 0 := (Polynomial.map_ne_zero_iff φ.injective).2 hga_ne
  have hndvdK : ¬ gK ∣ fK.derivative ^ 2 := by
    intro hd
    apply hndvdF
    rw [← dvd_map_iff_of_field φ hga_ne]
    simpa [uniDerivSq_eq_sq, Polynomial.map_pow, Polynomial.derivative_map, fK, gK] using hd
  have hsplits : gK.Splits := IsAlgClosed.splits gK
  -- If every root `u` of `gK` had either `2 ≤ mult(u, gK)` or `fK'(u) = 0`, then `gK ∣ (fK')^2`.
  have hex : ∃ u ∈ gK.roots.toFinset, gK.rootMultiplicity u = 1 ∧ fK.derivative.eval u ≠ 0 := by
    by_contra! hall
    apply hndvdK
    have hprod_eq : gK = Polynomial.C gK.leadingCoeff *
        ∏ u ∈ gK.roots.toFinset, (Polynomial.X - Polynomial.C u) ^ (gK.rootMultiplicity u) := by
      have h1 := hsplits.eq_prod_roots
      conv_lhs => rw [h1]
      congr 1
      have hmult : ∀ u ∈ gK.roots.toFinset, gK.roots.count u = gK.rootMultiplicity u :=
        fun u _ => Polynomial.count_roots gK
      rw [Finset.prod_multiset_map_count]
      refine Finset.prod_congr rfl fun u hu => by rw [hmult u hu]
    rw [hprod_eq]
    have hunit : IsUnit (Polynomial.C gK.leadingCoeff) :=
      Polynomial.isUnit_C.2 (isUnit_iff_ne_zero.2 (Polynomial.leadingCoeff_ne_zero.2 hgK_ne))
    rw [hunit.mul_left_dvd]
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro u _ v _ huv
      have hsub : IsUnit (v - u) := isUnit_iff_ne_zero.2 (sub_ne_zero.2 huv.symm)
      have hcop : IsCoprime (Polynomial.X - Polynomial.C u) (Polynomial.X - Polynomial.C v) := by
        refine ⟨Polynomial.C (v - u)⁻¹, -Polynomial.C (v - u)⁻¹, ?_⟩
        have hv : v - u ≠ 0 := sub_ne_zero.2 huv.symm
        calc Polynomial.C (v - u)⁻¹ * (Polynomial.X - Polynomial.C u) +
                -Polynomial.C (v - u)⁻¹ * (Polynomial.X - Polynomial.C v)
            = Polynomial.C ((v - u)⁻¹ * (v - u)) := by
                rw [map_mul, map_sub]; ring
          _ = 1 := by rw [inv_mul_cancel₀ hv, map_one]
      exact (hcop.pow_left).pow_right
    · intro u hu
      have hmem : u ∈ gK.roots := Multiset.mem_toFinset.1 hu
      have hpos : 1 ≤ gK.rootMultiplicity u :=
        Nat.succ_le_iff.2 ((Polynomial.rootMultiplicity_pos hgK_ne).2
          ((Polynomial.mem_roots hgK_ne).1 hmem))
      by_cases h1 : gK.rootMultiplicity u = 1
      · have hdf0 : fK.derivative.eval u = 0 := hall u hu h1
        rw [h1, pow_one]
        exact (Polynomial.dvd_iff_isRoot.2 hdf0).trans (dvd_pow_self _ two_ne_zero)
      · have hge2 : 2 ≤ gK.rootMultiplicity u := by omega
        rw [hfK_eq]
        exact pow_dvd_deriv_sq_of_dvd hge2 (Polynomial.pow_rootMultiplicity_dvd gK u)
  obtain ⟨u, hu_mem, _, hdf_ne⟩ := hex
  have hg_root : gK.eval u = 0 :=
    (Polynomial.mem_roots hgK_ne).1 (Multiset.mem_toFinset.1 hu_mem)
  have hf_root : fK.eval u = 0 := by rw [hfK_eq, Polynomial.eval_mul, hg_root, zero_mul]
  have hdf_eq : fK.derivative.eval u = gK.derivative.eval u * hK.eval u := by
    rw [hfK_eq, Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_mul, hg_root, zero_mul, add_zero]
  have hh_ne : hK.eval u ≠ 0 := fun h0 => hdf_ne (by rw [hdf_eq, h0, mul_zero])
  have hf_ne : fK ≠ 0 :=
    fun h0 => hdf_ne (by rw [h0, Polynomial.derivative_zero, Polynomial.eval_zero])
  have hmult1 : fK.rootMultiplicity u = 1 := by
    have hpos : 1 ≤ fK.rootMultiplicity u :=
      Nat.succ_le_iff.2 ((Polynomial.rootMultiplicity_pos hf_ne).2 hf_root)
    have hle1 : fK.rootMultiplicity u ≤ 1 := by
      by_contra hgt
      have hge2 : 2 ≤ fK.rootMultiplicity u := by omega
      obtain ⟨q, hq⟩ := Polynomial.pow_rootMultiplicity_dvd fK u
      have h1 : (Polynomial.X - Polynomial.C u) ∣ fK.derivative := by
        rw [hq, Polynomial.derivative_mul, Polynomial.derivative_pow]
        have hpow1 : (Polynomial.X - Polynomial.C u) ^ (fK.rootMultiplicity u) =
            (Polynomial.X - Polynomial.C u) *
              (Polynomial.X - Polynomial.C u) ^ (fK.rootMultiplicity u - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hpos]
        have hpow2 : (Polynomial.X - Polynomial.C u) ^ (fK.rootMultiplicity u - 1) =
            (Polynomial.X - Polynomial.C u) *
              (Polynomial.X - Polynomial.C u) ^ (fK.rootMultiplicity u - 2) := by
          rw [← pow_succ', show fK.rootMultiplicity u - 2 + 1 = fK.rootMultiplicity u - 1 by omega]
        refine dvd_add ?_ ?_
        · rw [hpow2]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
            (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) _) _
        · rw [hpow1]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
      exact hdf_ne (Polynomial.dvd_iff_isRoot.1 h1)
    omega
  refine ⟨u, hg_root, hf_root, hh_ne, ?_, hmult1⟩
  rw [← Polynomial.derivative_map]
  exact hdf_ne


end Papers.arxiv_2403_01965

end
