module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aard Vark, Yan X Zhang, "Folding Custom
   Gates with Verifier Input", arXiv:2401.11364, https://arxiv.org/abs/2401.11364. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Rat.Init
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Homogenization and Cross-Term Expansion

This module formalizes Section 2.4 (`main.tex:146-175`) of Aard Vark and Yan X Zhang,
*Folding Custom Gates with Verifier Input* (`arXiv:2401.11364`).

## Main definitions

* `Papers.arxiv_2401_11364.homogenize`: homogenizes a multivariate polynomial `p` of degree at
  most `d` in `σ` variables into a degree-`d` homogeneous polynomial in `Option σ` variables
  (`none` represents the homogenizing scalar `u`, and `some i` represents `x_i`).
* `Papers.arxiv_2401_11364.shiftPoly`: the univariate polynomial `p(x + r • y)` in
  `Polynomial (MvPolynomial (σ ⊕ σ) R)`.
* `Papers.arxiv_2401_11364.crossTerm`: the `k`-th cross-term polynomial `Δ^k p(x, y)` in
  `MvPolynomial (σ ⊕ σ) R`.

## Main results

* `Papers.arxiv_2401_11364.isHomogeneous_homogenize`: `homogenize d p` is homogeneous of
  degree `d`.
* `Papers.arxiv_2401_11364.eval_homogenize_one`: `p^{homog}(x, 1) = p(x)` whenever
  `p.totalDegree ≤ d`.
* `Papers.arxiv_2401_11364.eval_homogenize_zero`: `p^{homog}(0, 0) = 0` whenever `1 ≤ d`.
* `Papers.arxiv_2401_11364.isHomogeneous_crossTerm` and
  `Papers.arxiv_2401_11364.totalDegree_crossTerm_le`: each `Δ^k p` is homogeneous of degree `d`
  (hence of total degree at most `d`).
* `Papers.arxiv_2401_11364.eval_add_smul_eq_crossTerm_sum` (`\label{prop:delta}`,
  `main.tex:150-166`): Proposition 2.1, expanding `p(x + r • y)` for homogeneous `p` of degree
  `d ≥ 1`.
* `Papers.arxiv_2401_11364.aeval_add_X_mul_eq_crossTerm_sum`: polynomial-in-`r` form of
  Proposition 2.1 used in the Appendix A knowledge-soundness proof (`main.tex:721-725`).
* `Papers.arxiv_2401_11364.prop_delta_zero_degree_counterexample`: demonstrates why `1 ≤ d` is
  necessary for the separated-endpoint form of Proposition 2.1.
-/

public section

namespace Papers.arxiv_2401_11364

open MvPolynomial

section Homogenize

variable {σ R : Type*} [CommSemiring R]

/-- Homogenize a multivariate polynomial `p` to total degree `d` by multiplying its degree-`d'`
homogeneous component by `u ^ (d - d')`, where `u = X none` and `x_i = X (some i)`
(`main.tex:168-174`). -/
noncomputable def homogenize (d : ℕ) (p : MvPolynomial σ R) : MvPolynomial (Option σ) R :=
  ∑ d' ∈ Finset.range (d + 1),
    X none ^ (d - d') * rename some (homogeneousComponent d' p)

/-- The homogenization `homogenize d p` is homogeneous of degree `d`. -/
theorem isHomogeneous_homogenize (d : ℕ) (p : MvPolynomial σ R) :
    (homogenize d p).IsHomogeneous d := by
  unfold homogenize
  refine IsHomogeneous.sum _ _ _ fun d' hd' => ?_
  have hd'_le : d' ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd')
  have h1 : (X (R := R) (none : Option σ) ^ (d - d')).IsHomogeneous (d - d') :=
    isHomogeneous_X_pow none (d - d')
  have h2 : (rename (some : σ → Option σ) (homogeneousComponent d' p)).IsHomogeneous d' :=
    IsHomogeneous.rename_isHomogeneous (homogeneousComponent_isHomogeneous d' p)
  simpa [Nat.sub_add_cancel hd'_le] using h1.mul h2

/-- The total degree of `homogenize d p` is at most `d`. -/
theorem totalDegree_homogenize_le (d : ℕ) (p : MvPolynomial σ R) :
    (homogenize d p).totalDegree ≤ d :=
  (isHomogeneous_homogenize d p).totalDegree_le

/-- Homogenization is additive in `p`. -/
theorem homogenize_add (d : ℕ) (p q : MvPolynomial σ R) :
    homogenize d (p + q) = homogenize d p + homogenize d q := by
  simp only [homogenize, map_add, mul_add, Finset.sum_add_distrib]

/-- Homogenization of `0` is `0`. -/
@[simp]
theorem homogenize_zero (d : ℕ) : homogenize d (0 : MvPolynomial σ R) = 0 := by
  simp [homogenize]

/-- Evaluating `homogenize d p` at `(x, u)` directly in terms of homogeneous components. -/
theorem eval_homogenize (d : ℕ) (p : MvPolynomial σ R) (x : σ → R) (u : R) :
    eval (Option.elim' u x) (homogenize d p) =
      ∑ d' ∈ Finset.range (d + 1), u ^ (d - d') * eval x (homogeneousComponent d' p) := by
  unfold homogenize
  rw [map_sum]
  refine Finset.sum_congr rfl fun d' _ => ?_
  rw [map_mul, map_pow, eval_X, Option.elim'_none, eval_rename]
  rfl

/-- Evaluating `homogenize d p` at `u = 1` recovers `p(x)` whenever `p.totalDegree ≤ d`
(`main.tex:174`). -/
theorem eval_homogenize_one (d : ℕ) (p : MvPolynomial σ R) (hp : p.totalDegree ≤ d) (x : σ → R) :
    eval (Option.elim' 1 x) (homogenize d p) = eval x p := by
  rw [eval_homogenize]
  have hsum : ∑ d' ∈ Finset.range (d + 1), homogeneousComponent d' p = p := by
    conv_rhs => rw [← sum_homogeneousComponent p]
    symm
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hp)) fun d' _ hmem => ?_
    exact homogeneousComponent_eq_zero d' p
      (Nat.lt_of_not_ge fun hle => hmem (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)))
  calc
    ∑ d' ∈ Finset.range (d + 1), (1 : R) ^ (d - d') * eval x (homogeneousComponent d' p)
        = ∑ d' ∈ Finset.range (d + 1), eval x (homogeneousComponent d' p) := by
          simp only [one_pow, one_mul]
    _ = eval x (∑ d' ∈ Finset.range (d + 1), homogeneousComponent d' p) := by
          rw [map_sum]
    _ = eval x p := by rw [hsum]

/-- Evaluating a homogeneous polynomial of degree `d ≥ 1` at the zero vector gives `0`. -/
theorem eval_zero_of_isHomogeneous {d : ℕ} (hd : 1 ≤ d) {p : MvPolynomial σ R}
    (hp : p.IsHomogeneous d) : eval (0 : σ → R) p = 0 := by
  have h0 : eval (0 : σ → R) p = (0 : R) ^ d * eval (0 : σ → R) p := by
    simpa [Pi.smul_def, smul_eq_mul] using hp.eval_smul (0 : R) (0 : σ → R)
  rw [h0, zero_pow (by omega), zero_mul]

/-- Evaluating `homogenize d p` at `(0, 0)` gives `0` whenever `1 ≤ d` (used for the initial
cumulative relaxed AIR instance in Protocols 3.2 and 3.3). -/
theorem eval_homogenize_zero {d : ℕ} (hd : 1 ≤ d) (p : MvPolynomial σ R) :
    eval (0 : Option σ → R) (homogenize d p) = 0 :=
  eval_zero_of_isHomogeneous hd (isHomogeneous_homogenize d p)

/-- If `p` is already homogeneous of degree `d`, then `homogenize d p = rename some p`. -/
theorem homogenize_eq_rename_of_isHomogeneous {d : ℕ} {p : MvPolynomial σ R}
    (hp : p.IsHomogeneous d) : homogenize d p = rename some p := by
  unfold homogenize
  rw [Finset.sum_eq_single d]
  · simp [homogeneousComponent_of_mem (mem_homogeneousSubmodule d p |>.mpr hp)]
  · intro d' _ hne
    have hzero : homogeneousComponent d' p = 0 := by
      ext m
      rw [coeff_homogeneousComponent, show (0 : MvPolynomial σ R).coeff m = 0 from rfl]
      split_ifs with hm
      · exact hp.coeff_eq_zero (by omega)
      · rfl
    simp [hzero]
  · intro h
    exact absurd (Finset.self_mem_range_succ d) h

end Homogenize

section CrossTerms

variable {σ R : Type*} [CommSemiring R]

/-- The univariate polynomial in `r` obtained by substituting `x_i + r * y_i` into `p`, with
coefficients in `MvPolynomial (σ ⊕ σ) R`. -/
noncomputable def shiftPoly (p : MvPolynomial σ R) : Polynomial (MvPolynomial (σ ⊕ σ) R) :=
  aeval (fun i => Polynomial.C (X (Sum.inl i)) + Polynomial.C (X (Sum.inr i)) * Polynomial.X) p

/-- The `k`-th cross-term polynomial `Δ^k p(x, y)` in `2n` variables (`σ ⊕ σ`) from
Proposition 2.1 (`\label{prop:delta}`, `main.tex:150-166`). -/
noncomputable def crossTerm (k : ℕ) (p : MvPolynomial σ R) : MvPolynomial (σ ⊕ σ) R :=
  (shiftPoly p).coeff k

/-- `shiftPoly` evaluated on a constant polynomial `C c`. -/
theorem shiftPoly_C (c : R) : shiftPoly (C c : MvPolynomial σ R) = Polynomial.C (C c) := by
  simp [shiftPoly]

/-- `shiftPoly` evaluated on a single variable `X i`. -/
theorem shiftPoly_X (i : σ) :
    shiftPoly (X i : MvPolynomial σ R) =
      Polynomial.C (X (Sum.inl i)) + Polynomial.C (X (Sum.inr i)) * Polynomial.X := by
  simp [shiftPoly]

/-- `shiftPoly` preserves addition. -/
theorem shiftPoly_add (p q : MvPolynomial σ R) :
    shiftPoly (p + q) = shiftPoly p + shiftPoly q :=
  map_add _ p q

/-- `shiftPoly` preserves multiplication. -/
theorem shiftPoly_mul (p q : MvPolynomial σ R) :
    shiftPoly (p * q) = shiftPoly p * shiftPoly q :=
  map_mul _ p q

/-- `shiftPoly` preserves zero. -/
theorem shiftPoly_zero : shiftPoly (0 : MvPolynomial σ R) = 0 :=
  map_zero _

/-- `shiftPoly` preserves one. -/
theorem shiftPoly_one : shiftPoly (1 : MvPolynomial σ R) = 1 :=
  map_one _

/-- `crossTerm k` is additive in `p`. -/
theorem crossTerm_add (k : ℕ) (p q : MvPolynomial σ R) :
    crossTerm k (p + q) = crossTerm k p + crossTerm k q := by
  simp [crossTerm, shiftPoly_add]

/-- `crossTerm k` of `0` is `0`. -/
@[simp]
theorem crossTerm_zero_poly (k : ℕ) : crossTerm k (0 : MvPolynomial σ R) = 0 := by
  simp [crossTerm, shiftPoly_zero]

/-- `crossTerm 0 p` is `p(x)`, i.e., `rename Sum.inl p`. -/
theorem crossTerm_zero (p : MvPolynomial σ R) :
    crossTerm 0 p = rename Sum.inl p := by
  have h : (Polynomial.evalRingHom (0 : MvPolynomial (σ ⊕ σ) R)).comp
      (aeval (fun i => Polynomial.C (X (Sum.inl i)) +
        Polynomial.C (X (Sum.inr i)) * Polynomial.X)).toRingHom =
      (rename (R := R) (Sum.inl : σ → σ ⊕ σ)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp
    · intro i; simp
  have hp := RingHom.congr_fun h p
  rw [crossTerm, Polynomial.coeff_zero_eq_eval_zero]
  exact hp

/-- Helper lemma: multiplying two polynomials whose coefficients are homogeneous of degrees
`d₁` and `d₂` and vanish above `d₁` and `d₂` preserves these three invariants with degree
`d₁ + d₂`. -/
private lemma poly_mul_homog_props {d₁ d₂ : ℕ}
    {P Q : Polynomial (MvPolynomial (σ ⊕ σ) R)}
    (hP_hom : ∀ k, (P.coeff k).IsHomogeneous d₁)
    (hP_van : ∀ k, d₁ < k → P.coeff k = 0)
    (hQ_hom : ∀ k, (Q.coeff k).IsHomogeneous d₂)
    (hQ_van : ∀ k, d₂ < k → Q.coeff k = 0) :
    (∀ k, ((P * Q).coeff k).IsHomogeneous (d₁ + d₂)) ∧
    (∀ k, d₁ + d₂ < k → (P * Q).coeff k = 0) ∧
    (P * Q).coeff (d₁ + d₂) = P.coeff d₁ * Q.coeff d₂ := by
  refine ⟨fun k => ?_, fun k hk => ?_, ?_⟩
  · rw [Polynomial.coeff_mul]
    exact IsHomogeneous.sum _ _ _ fun x _ => (hP_hom x.1).mul (hQ_hom x.2)
  · rw [Polynomial.coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    have hsum : x.1 + x.2 = k := Finset.mem_antidiagonal.mp hx
    by_cases h1 : d₁ < x.1
    · simp [hP_van x.1 h1]
    · have h2 : d₂ < x.2 := by omega
      simp [hQ_van x.2 h2]
  · rw [Polynomial.coeff_mul, Finset.sum_eq_single (d₁, d₂)]
    · intro x hx hne
      have hsum : x.1 + x.2 = d₁ + d₂ := Finset.mem_antidiagonal.mp hx
      by_cases h1 : d₁ < x.1
      · simp [hP_van x.1 h1]
      · have h2 : d₂ < x.2 := by
          rcases x with ⟨a, b⟩
          have : a ≠ d₁ ∨ b ≠ d₂ := by
            by_contra hall
            push Not at hall
            exact hne (Prod.ext hall.1 hall.2)
          omega
        simp [hQ_van x.2 h2]
    · intro hnot
      exact absurd (Finset.mem_antidiagonal.mpr (rfl : (d₁, d₂).1 + (d₁, d₂).2 = d₁ + d₂)) hnot

/-- Helper lemma: invariants of `shiftPoly (X i)`. -/
private lemma shiftPoly_X_props (i : σ) :
    (∀ k, ((shiftPoly (X i : MvPolynomial σ R)).coeff k).IsHomogeneous 1) ∧
    (∀ k, 1 < k → (shiftPoly (X i : MvPolynomial σ R)).coeff k = 0) ∧
    (shiftPoly (X i : MvPolynomial σ R)).coeff 1 = X (Sum.inr i) := by
  rw [shiftPoly_X]
  refine ⟨fun k => ?_, fun k hk => ?_, ?_⟩
  · rcases k with _ | _ | k
    · simp [isHomogeneous_X]
    · simp [isHomogeneous_X]
    · simp [isHomogeneous_zero]
  · rcases k with _ | _ | k
    · omega
    · omega
    · simp
  · simp

/-- Helper lemma: invariants of `shiftPoly (X i ^ n)`. -/
private lemma shiftPoly_X_pow_props (i : σ) (n : ℕ) :
    (∀ k, ((shiftPoly (X i ^ n : MvPolynomial σ R)).coeff k).IsHomogeneous n) ∧
    (∀ k, n < k → (shiftPoly (X i ^ n : MvPolynomial σ R)).coeff k = 0) ∧
    (shiftPoly (X i ^ n : MvPolynomial σ R)).coeff n = X (Sum.inr i) ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, shiftPoly_one]
    refine ⟨fun k => ?_, fun k hk => ?_, ?_⟩
    · by_cases hk0 : k = 0
      · subst hk0; simp [isHomogeneous_one]
      · simp [Polynomial.coeff_one, hk0, isHomogeneous_zero]
    · simp [Polynomial.coeff_one, Nat.ne_of_gt hk]
    · simp
  | succ m ih =>
    rw [pow_succ, shiftPoly_mul]
    obtain ⟨h1, h2, h3⟩ := shiftPoly_X_props (R := R) i
    obtain ⟨hm1, hm2, hm3⟩ := poly_mul_homog_props ih.1 ih.2.1 h1 h2
    refine ⟨hm1, hm2, ?_⟩
    rw [hm3, ih.2.2, h3, pow_succ]

/-- Helper lemma: invariants of `shiftPoly (monomial s c)`. -/
private lemma shiftPoly_monomial_props (s : σ →₀ ℕ) (c : R) :
    (∀ k, ((shiftPoly (monomial s c)).coeff k).IsHomogeneous s.degree) ∧
    (∀ k, s.degree < k → (shiftPoly (monomial s c)).coeff k = 0) ∧
    (shiftPoly (monomial s c)).coeff s.degree = rename Sum.inr (monomial s c) := by
  classical
  induction s using Finsupp.induction with
  | zero =>
    have hmon : monomial (0 : σ →₀ ℕ) c = C c := by simp [monomial_zero']
    have hdeg0 : (0 : σ →₀ ℕ).degree = 0 := map_zero Finsupp.degree
    rw [hmon, shiftPoly_C, hdeg0, rename_C]
    refine ⟨fun k => ?_, fun k hk => ?_, ?_⟩
    · by_cases hk0 : k = 0
      · subst hk0; simp [isHomogeneous_C]
      · simp [Polynomial.coeff_C, hk0, isHomogeneous_zero]
    · simp [Polynomial.coeff_C, Nat.ne_of_gt hk]
    · simp
  | single_add i n f hi hn ih =>
    have hmon : monomial (Finsupp.single i n + f) c = X i ^ n * monomial f c := by
      rw [X_pow_eq_monomial, monomial_mul_monomial, one_mul]
    have hdeg : (Finsupp.single i n + f).degree = n + f.degree := by
      rw [map_add, Finsupp.degree_single]
    rw [hmon, shiftPoly_mul, hdeg, map_mul, map_pow, rename_X]
    obtain ⟨hX1, hX2, hX3⟩ := shiftPoly_X_pow_props (R := R) i n
    obtain ⟨hm1, hm2, hm3⟩ := poly_mul_homog_props hX1 hX2 ih.1 ih.2.1
    exact ⟨hm1, hm2, by rw [hm3, hX3, ih.2.2]⟩

/-- Every cross-term polynomial `Δ^k p` of a degree-`d` homogeneous polynomial `p` is homogeneous
of degree `d`. -/
theorem isHomogeneous_crossTerm {d : ℕ} {p : MvPolynomial σ R} (hp : p.IsHomogeneous d) (k : ℕ) :
    (crossTerm k p).IsHomogeneous d := by
  classical
  rw [p.as_sum, crossTerm, shiftPoly, map_sum, Polynomial.finsetSum_coeff]
  refine IsHomogeneous.sum _ _ _ fun s hs => ?_
  have hdeg : s.degree = d := by
    simpa [Finsupp.degree_apply, Finsupp.weight_apply, Finsupp.sum] using hp (mem_support_iff.mp hs)
  rw [← hdeg]
  exact (shiftPoly_monomial_props s (p.coeff s)).1 k

/-- Every cross-term polynomial `Δ^k p` of a degree-`d` homogeneous polynomial `p` has total degree
at most `d` (`\label{prop:delta}`, `main.tex:152`). -/
theorem totalDegree_crossTerm_le {d : ℕ} {p : MvPolynomial σ R} (hp : p.IsHomogeneous d) (k : ℕ) :
    (crossTerm k p).totalDegree ≤ d :=
  (isHomogeneous_crossTerm hp k).totalDegree_le

/-- For a degree-`d` homogeneous polynomial `p`, `crossTerm k p = 0` for all `k > d`. -/
theorem crossTerm_eq_zero_of_lt {d : ℕ} {p : MvPolynomial σ R} (hp : p.IsHomogeneous d)
    {k : ℕ} (hk : d < k) : crossTerm k p = 0 := by
  classical
  rw [p.as_sum, crossTerm, shiftPoly, map_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun s hs => ?_
  have hdeg : s.degree = d := by
    simpa [Finsupp.degree_apply, Finsupp.weight_apply, Finsupp.sum] using hp (mem_support_iff.mp hs)
  exact (shiftPoly_monomial_props s (p.coeff s)).2.1 k (hdeg.symm ▸ hk)

/-- For a degree-`d` homogeneous polynomial `p`, `crossTerm d p = rename Sum.inr p`. -/
theorem crossTerm_self {d : ℕ} {p : MvPolynomial σ R} (hp : p.IsHomogeneous d) :
    crossTerm d p = rename Sum.inr p := by
  classical
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  rw [crossTerm, shiftPoly, map_sum, Polynomial.finsetSum_coeff, map_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hdeg : s.degree = d := by
    simpa [Finsupp.degree_apply, Finsupp.weight_apply, Finsupp.sum] using hp (mem_support_iff.mp hs)
  rw [← hdeg]
  exact (shiftPoly_monomial_props s (p.coeff s)).2.2

/-- The degree of `shiftPoly p` is at most `d` for any degree-`d` homogeneous `p`. -/
theorem natDegree_shiftPoly_le {d : ℕ} {p : MvPolynomial σ R} (hp : p.IsHomogeneous d) :
    (shiftPoly p).natDegree ≤ d := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  exact crossTerm_eq_zero_of_lt hp hk

/-- Substituting `C (x i) + C (y i) * X` into `p` equals mapping `eval (Sum.elim x y)` over
`shiftPoly p`. -/
theorem aeval_add_X_mul_eq_map_shiftPoly (p : MvPolynomial σ R) (x y : σ → R) :
    aeval (R := R) (fun i => Polynomial.C (x i) + Polynomial.C (y i) * Polynomial.X) p =
      (shiftPoly p).map (eval (Sum.elim x y)) := by
  have h : (Polynomial.mapRingHom (eval (Sum.elim x y))).comp
      (aeval (R := R) (fun i => Polynomial.C (X (Sum.inl i)) +
        Polynomial.C (X (Sum.inr i)) * Polynomial.X)).toRingHom =
      (aeval (R := R) (fun i => Polynomial.C (x i) +
        Polynomial.C (y i) * Polynomial.X)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C,
        Polynomial.coe_mapRingHom, Polynomial.algebraMap_apply, algebraMap_eq, Polynomial.map_C,
        eval_C, Algebra.algebraMap_self, RingHom.id_apply]
    · intro i
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X,
        Polynomial.coe_mapRingHom, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_X, eval_X, Sum.elim_inl, Sum.elim_inr]
  exact (RingHom.congr_fun h p).symm

/-- Helper: evaluating `aeval (C (x i) + C (y i) * X) p` at `r` equals `eval (x + r • y) p`. -/
private lemma eval_aeval_add_X_mul (p : MvPolynomial σ R) (x y : σ → R) (r : R) :
    Polynomial.eval r
      (aeval (R := R) (fun i => Polynomial.C (x i) + Polynomial.C (y i) * Polynomial.X) p) =
      eval (fun i => x i + r * y i) p := by
  have h : (Polynomial.evalRingHom r).comp
      (aeval (R := R) (fun i => Polynomial.C (x i) +
        Polynomial.C (y i) * Polynomial.X)).toRingHom =
      eval (fun i => x i + r * y i) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C,
        Polynomial.coe_evalRingHom, Polynomial.algebraMap_eq, Polynomial.eval_C, eval_C]
    · intro i
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X,
        Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, eval_X, mul_comm]
  exact RingHom.congr_fun h p

/-- Polynomial-in-`r` form of Proposition 2.1 (`\label{prop:delta}`, `main.tex:150-154`, and
Equation (A.1), `main.tex:721-725`): for a homogeneous polynomial `p` of degree `d ≥ 1`,
`p(x + r y)` as a polynomial in `r` splits into
`p(x) + p(y) r^d + ∑_{k=1}^{d-1} Δ^k p(x, y) r^k`. -/
theorem aeval_add_X_mul_eq_crossTerm_sum {d : ℕ} (hd : 1 ≤ d) {p : MvPolynomial σ R}
    (hp : p.IsHomogeneous d) (x y : σ → R) :
    aeval (R := R) (fun i => Polynomial.C (x i) + Polynomial.C (y i) * Polynomial.X) p =
      Polynomial.C (eval x p) + Polynomial.C (eval y p) * Polynomial.X ^ d +
        ∑ k ∈ Finset.Icc 1 (d - 1),
          Polynomial.C (eval (Sum.elim x y) (crossTerm k p)) * Polynomial.X ^ k := by
  rw [aeval_add_X_mul_eq_map_shiftPoly]
  ext k
  rw [Polynomial.coeff_map, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C,
    Polynomial.coeff_C_mul_X_pow, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  change eval (Sum.elim x y) (crossTerm k p) = _
  by_cases hk0 : k = 0
  · subst hk0
    have hsum0 : ∑ i ∈ Finset.Icc 1 (d - 1),
        (if (0 : ℕ) = i then eval (Sum.elim x y) (crossTerm i p) else 0) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      simp [show (0 : ℕ) ≠ i by omega]
    have h0d : (0 : ℕ) ≠ d := by omega
    simp only [↓reduceIte, h0d, hsum0, add_zero, crossTerm_zero, eval_rename]
    rfl
  · by_cases hkd : k = d
    · have hsum0 : ∑ i ∈ Finset.Icc 1 (d - 1),
          (if k = i then eval (Sum.elim x y) (crossTerm i p) else 0) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hi_le : i ≤ d - 1 := (Finset.mem_Icc.mp hi).2
        simp [show k ≠ i by omega]
      have hd0 : d ≠ 0 := by omega
      rw [hsum0, add_zero]
      simp only [hkd, hd0, ↓reduceIte, zero_add, crossTerm_self hp, eval_rename]
      rfl
    · by_cases hklt : k < d
      · have hmem : k ∈ Finset.Icc 1 (d - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        simp only [hk0, hkd, ↓reduceIte, zero_add]
        rw [Finset.sum_eq_single k]
        · simp
        · intro i _ hne
          simp [Ne.symm hne]
        · intro hnot
          exact absurd hmem hnot
      · have hgt : d < k := by omega
        have hsum0 : ∑ i ∈ Finset.Icc 1 (d - 1),
            (if k = i then eval (Sum.elim x y) (crossTerm i p) else 0) = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          have hi_le : i ≤ d - 1 := (Finset.mem_Icc.mp hi).2
          simp [show k ≠ i by omega]
        simp only [hk0, hkd, ↓reduceIte, hsum0, add_zero, crossTerm_eq_zero_of_lt hp hgt, map_zero]

/-- **Proposition 2.1 (`\label{prop:delta}`, `main.tex:150-154`)**:
For any homogeneous polynomial `p` of degree `d ≥ 1` and any vectors `x, y : σ → R` and scalar
`r : R`,
`p(x + r • y) = p(x) + r^d p(y) + ∑_{k=1}^{d-1} r^k Δ^k p(x, y)`. -/
theorem eval_add_smul_eq_crossTerm_sum {d : ℕ} (hd : 1 ≤ d) {p : MvPolynomial σ R}
    (hp : p.IsHomogeneous d) (x y : σ → R) (r : R) :
    eval (fun i => x i + r * y i) p =
      eval x p + r ^ d * eval y p +
        ∑ k ∈ Finset.Icc 1 (d - 1), r ^ k * eval (Sum.elim x y) (crossTerm k p) := by
  have heval := congrArg (Polynomial.evalRingHom r) (aeval_add_X_mul_eq_crossTerm_sum hd hp x y)
  rw [map_add, map_add, map_sum, map_mul, map_pow, Polynomial.coe_evalRingHom,
    eval_aeval_add_X_mul] at heval
  simpa only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X, mul_comm] using heval

/-- Existential form matching Proposition 2.1 (`\label{prop:delta}`, `main.tex:150-154`):
for any homogeneous `p` of degree `d ≥ 1`, there exist `Δ^1 p, ..., Δ^{d-1} p` of total degree
at most `d` in `σ ⊕ σ` satisfying the folding identity. -/
theorem exists_crossTerms_of_isHomogeneous {d : ℕ} (hd : 1 ≤ d) {p : MvPolynomial σ R}
    (hp : p.IsHomogeneous d) :
    ∃ Δ : ℕ → MvPolynomial (σ ⊕ σ) R,
      (∀ k ∈ Finset.Icc 1 (d - 1), (Δ k).totalDegree ≤ d) ∧
      ∀ (x y : σ → R) (r : R),
        eval (fun i => x i + r * y i) p =
          eval x p + r ^ d * eval y p +
            ∑ k ∈ Finset.Icc 1 (d - 1), r ^ k * eval (Sum.elim x y) (Δ k) :=
  ⟨fun k => crossTerm k p,
    fun k _ => totalDegree_crossTerm_le hp k,
    fun x y r => eval_add_smul_eq_crossTerm_sum hd hp x y r⟩

/-- All-degrees form of the cross-term expansion (valid for all `d : ℕ`, including `d = 0`). -/
theorem eval_add_smul_eq_range_sum {d : ℕ} {p : MvPolynomial σ R}
    (hp : p.IsHomogeneous d) (x y : σ → R) (r : R) :
    eval (fun i => x i + r * y i) p =
      ∑ k ∈ Finset.range (d + 1), r ^ k * eval (Sum.elim x y) (crossTerm k p) := by
  have hpoly : aeval (R := R) (fun i => Polynomial.C (x i) + Polynomial.C (y i) * Polynomial.X) p =
      ∑ k ∈ Finset.range (d + 1),
        Polynomial.C (eval (Sum.elim x y) (crossTerm k p)) * Polynomial.X ^ k := by
    rw [aeval_add_X_mul_eq_map_shiftPoly]
    ext k
    rw [Polynomial.coeff_map, Polynomial.finsetSum_coeff]
    simp_rw [Polynomial.coeff_C_mul_X_pow]
    change eval (Sum.elim x y) (crossTerm k p) = _
    by_cases hk : k < d + 1
    · rw [Finset.sum_eq_single k]
      · simp
      · intro i _ hne
        simp [Ne.symm hne]
      · intro hnot
        exact absurd (Finset.mem_range.mpr hk) hnot
    · have hgt : d < k := by omega
      rw [crossTerm_eq_zero_of_lt hp hgt, map_zero]
      symm
      refine Finset.sum_eq_zero fun i hi => ?_
      have hi_lt : i < d + 1 := Finset.mem_range.mp hi
      simp [show k ≠ i by omega]
  have heval := congrArg (Polynomial.evalRingHom r) hpoly
  rw [map_sum, Polynomial.coe_evalRingHom, eval_aeval_add_X_mul] at heval
  simpa only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X, mul_comm] using heval

/-- Explicit computation matching `main.tex:162`: `Δ^1 (x_0 x_1) = x_0 y_1 + y_0 x_1`. -/
theorem crossTerm_one_mul_X (i j : σ) :
    crossTerm 1 (X i * X j : MvPolynomial σ R) =
      X (Sum.inl i) * X (Sum.inr j) + X (Sum.inr i) * X (Sum.inl j) := by
  simp only [crossTerm, shiftPoly_mul, shiftPoly_X, Polynomial.mul_coeff_one,
    Polynomial.coeff_add, Polynomial.coeff_C_zero, Polynomial.coeff_mul_X_zero]
  simp [add_comm]

/-- Explicit computation matching `main.tex:163`:
`Δ^2 (x_0 x_1 x_2) = x_0 y_1 y_2 + y_0 x_1 y_2 + y_0 y_1 x_2`. -/
theorem crossTerm_two_mul_three_X (i j k : σ) :
    crossTerm 2 (X i * X j * X k : MvPolynomial σ R) =
      X (Sum.inl i) * X (Sum.inr j) * X (Sum.inr k) +
      X (Sum.inr i) * X (Sum.inl j) * X (Sum.inr k) +
      X (Sum.inr i) * X (Sum.inr j) * X (Sum.inl k) := by
  have h1 : shiftPoly (X i * X j * X k : MvPolynomial σ R) =
      Polynomial.C (X (Sum.inl i) * X (Sum.inl j) * X (Sum.inl k)) +
      Polynomial.C (X (Sum.inl i) * X (Sum.inl j) * X (Sum.inr k) +
        X (Sum.inl i) * X (Sum.inr j) * X (Sum.inl k) +
        X (Sum.inr i) * X (Sum.inl j) * X (Sum.inl k)) * Polynomial.X +
      Polynomial.C (X (Sum.inl i) * X (Sum.inr j) * X (Sum.inr k) +
        X (Sum.inr i) * X (Sum.inl j) * X (Sum.inr k) +
        X (Sum.inr i) * X (Sum.inr j) * X (Sum.inl k)) * Polynomial.X ^ 2 +
      Polynomial.C (X (Sum.inr i) * X (Sum.inr j) * X (Sum.inr k)) * Polynomial.X ^ 3 := by
    simp only [shiftPoly_mul, shiftPoly_X, map_add, map_mul]
    ring
  rw [crossTerm, h1, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add,
    Polynomial.coeff_C, Polynomial.coeff_C_mul_X, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_C_mul_X_pow]
  simp

/-- Counterexample showing why `1 ≤ d` is necessary for the separated-endpoint identity of
Proposition 2.1 (`\label{prop:delta}`, `main.tex:150-154`): for the degree-`0` homogeneous
polynomial `p = 1` over `ℚ`, `p(x + r y) = 1 ≠ 2 = p(x) + r^0 p(y) + ∑_{k=1}^{0-1} ...`. -/
theorem prop_delta_zero_degree_counterexample :
    ∃ (p : MvPolynomial (Fin 1) ℚ),
      p.IsHomogeneous 0 ∧
      ∀ Δ : ℕ → MvPolynomial (Fin 1 ⊕ Fin 1) ℚ,
        ∃ (x y : Fin 1 → ℚ) (r : ℚ),
          eval (fun i => x i + r * y i) p ≠
            eval x p + r ^ 0 * eval y p +
              ∑ k ∈ Finset.Icc 1 (0 - 1), r ^ k * eval (Sum.elim x y) (Δ k) := by
  refine ⟨1, isHomogeneous_one (Fin 1) ℚ, fun _ => ⟨0, 0, 1, ?_⟩⟩
  norm_num

end CrossTerms

end Papers.arxiv_2401_11364
