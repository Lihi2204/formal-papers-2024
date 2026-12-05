module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aihua Fan, Shilei Fan, Yahia Mwanis, Yuefei
   Wang, "$p$-adic rational maps having empty Fatou set", arXiv:2401.06314,
   https://arxiv.org/abs/2401.06314. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Polynomial.SphericalMetric
public import Papers.arxiv_2401_06314.MonomialBounds

/-!
# Target Rational Map, Mapping Invariance, and Local Scaling (Lemma 3.1)

This module constructs the paper's rational function
$$\phi(z) = \frac{z^{p^f} - z}{\pi + z^{p^{mf}} - z^{p^{nf}}} \in K(z)$$
(`targetRatFunc p K m n π`) from `main.tex`, proves coprimality of
its numerator and denominator polynomials (`targetNumPoly`, `targetDenomPoly`) via an explicit
Bézout identity, establishes $\deg \phi = p^{mf} \ge 2$ (`natDegree_targetRatFunc`) and projective
evaluation formulas (`evalP1_targetRatFunc_finite`, `evalP1_targetRatFunc_infty`), verifies
Section 3 mapping properties
- $\phi(\mathbb{P}^1(K) \setminus \mathcal{O}_K) \subseteq \mathfrak{m}_K$
  (`targetRatFunc_mapsTo_maximalIdeal_of_not_mem_integerRing`),
- $\phi(\mathcal{O}_K) \subseteq \mathcal{O}_K$ (`targetRatFunc_mapsTo_integerRing`, bundled
  as a continuous self-map `restrictedRatMap`),
and proves Lemma 3.1 (`lemma_3_1_local_scaling`) showing
$|\phi(x) - \phi(y)|_p = p^{1/e} |x - y|_p$ for all $x, y \in \mathcal{O}_K$ with $|x - y|_p < 1$
and **all** $m > n \ge 1$ (including $n = 1$, using `frac_lemma_eq_of_mem_maximalIdeal`).

## Main declarations

- `Papers.arxiv_2401_06314.targetNumPoly`, `Papers.arxiv_2401_06314.targetDenomPoly`,
  `Papers.arxiv_2401_06314.targetRatFunc`: numerator, denominator, and rational function $\phi$.
- `Papers.arxiv_2401_06314.isCoprime_targetNumPoly_targetDenomPoly`,
  `Papers.arxiv_2401_06314.isRationalMapPair_target`,
  `Papers.arxiv_2401_06314.natDegree_targetRatFunc`,
  `Papers.arxiv_2401_06314.two_le_natDegree_targetRatFunc`: Bézout coprimality, rational map
  pair property, and degree $p^{mf} \ge 2$.
- `Papers.arxiv_2401_06314.targetRatFunc_mapsTo_maximalIdeal_of_not_mem_integerRing`,
  `Papers.arxiv_2401_06314.targetRatFunc_mapsTo_integerRing`,
  `Papers.arxiv_2401_06314.restrictedRatMap`,
  `Papers.arxiv_2401_06314.continuous_restrictedRatMap`: mapping stability of $\mathcal{O}_K$
  and attraction of $\mathbb{P}^1(K) \setminus \mathcal{O}_K$ into $\mathfrak{m}_K$.
- `Papers.arxiv_2401_06314.lemma_3_1_local_scaling`,
  `Papers.arxiv_2401_06314.lemma_3_1_sphericalDist`: Lemma 3.1 for all $m > n \ge 1$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2401.06314`), Sections 1 & 3:
- Formula in Theorem 1.1 (`main.tex:104`): `targetNumPoly`, `targetDenomPoly`, `targetRatFunc`,
  `isCoprime_targetNumPoly_targetDenomPoly`, `isRationalMapPair_target`,
  `natDegree_targetRatFunc`, `two_le_natDegree_targetRatFunc`.
- Lemma 3.1 (`main.tex:271-298`): `lemma_3_1_local_scaling`, `lemma_3_1_sphericalDist` (proved for
  all $m > n \ge 1$, bridging the $n \ge 2$ proof specialization at `main.tex:288` via
  `frac_lemma_eq_of_mem_maximalIdeal`).
- Proof of Theorem 1.1 (`main.tex:301-308`):
  `targetRatFunc_mapsTo_maximalIdeal_of_not_mem_integerRing`, `targetRatFunc_mapsTo_integerRing`,
  `restrictedRatMap`, `continuous_restrictedRatMap`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_06314

open IsLocalRing ValuativeRel IsNonarchimedeanLocalField Polynomial
open scoped P1.Spherical

section TargetRatFunc

variable (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [TauCeti.FinitePadicExtension K p]

/-- Numerator polynomial $z^{p^f} - z \in K[X]$ of the target rational map $\phi$. -/
noncomputable def targetNumPoly : K[X] :=
  X ^ (p ^ TauCeti.inertiaDegree ℚ_[p] K) - X

/-- Denominator polynomial $\pi + z^{p^{mf}} - z^{p^{nf}} \in K[X]$ of the target rational map
$\phi$. -/
noncomputable def targetDenomPoly (m n : ℕ) (π : K) : K[X] :=
  C π + X ^ (p ^ (m * TauCeti.inertiaDegree ℚ_[p] K)) -
    X ^ (p ^ (n * TauCeti.inertiaDegree ℚ_[p] K))

/-- The target rational function
$\phi(z) = (z^{p^f} - z) / (\pi + z^{p^{mf}} - z^{p^{nf}}) \in K(z)$. -/
noncomputable def targetRatFunc (m n : ℕ) (π : K) : RatFunc K :=
  algebraMap K[X] (RatFunc K) (targetNumPoly p K) /
    algebraMap K[X] (RatFunc K) (targetDenomPoly p K m n π)

/-- Definitional unfolding of `targetNumPoly`. -/
lemma targetNumPoly_def :
    targetNumPoly p K = X ^ (p ^ TauCeti.inertiaDegree ℚ_[p] K) - X := rfl

/-- Definitional unfolding of `targetDenomPoly`. -/
lemma targetDenomPoly_def (m n : ℕ) (π : K) :
    targetDenomPoly p K m n π = C π + X ^ (p ^ (m * TauCeti.inertiaDegree ℚ_[p] K)) -
      X ^ (p ^ (n * TauCeti.inertiaDegree ℚ_[p] K)) := rfl

/-- Definitional unfolding of `targetRatFunc`. -/
lemma targetRatFunc_def (m n : ℕ) (π : K) :
    targetRatFunc p K m n π =
      algebraMap K[X] (RatFunc K) (targetNumPoly p K) /
        algebraMap K[X] (RatFunc K) (targetDenomPoly p K m n π) := rfl

/-- Pointwise evaluation of `targetNumPoly` at $z \in K$. -/
@[simp]
lemma eval_targetNumPoly (z : K) :
    (targetNumPoly p K).eval z = monomialPow p K 1 z - z := by
  simp [targetNumPoly_def, monomialPow_def]

/-- Algebra evaluation of `targetNumPoly` at $z \in K$. -/
@[simp]
lemma aeval_targetNumPoly (z : K) :
    aeval z (targetNumPoly p K) = monomialPow p K 1 z - z := by
  simp [targetNumPoly_def, monomialPow_def]

/-- Pointwise evaluation of `targetDenomPoly` at $z \in K$. -/
@[simp]
lemma eval_targetDenomPoly (m n : ℕ) (π z : K) :
    (targetDenomPoly p K m n π).eval z = π + (monomialPow p K m z - monomialPow p K n z) := by
  simp [targetDenomPoly_def, monomialPow_def, add_sub_assoc]

/-- Algebra evaluation of `targetDenomPoly` at $z \in K$. -/
@[simp]
lemma aeval_targetDenomPoly (m n : ℕ) (π z : K) :
    aeval z (targetDenomPoly p K m n π) = π + (monomialPow p K m z - monomialPow p K n z) := by
  simp [targetDenomPoly_def, monomialPow_def, add_sub_assoc]

/-- The numerator polynomial $z^{p^f} - z$ has degree $p^f \ge 2$. -/
lemma natDegree_targetNumPoly :
    (targetNumPoly p K).natDegree = p ^ TauCeti.inertiaDegree ℚ_[p] K := by
  rw [targetNumPoly_def, natDegree_sub_eq_left_of_natDegree_lt]
  · exact natDegree_X_pow _
  · rw [natDegree_X, natDegree_X_pow]
    exact lt_of_lt_of_le one_lt_two (two_le_prime_pow_inertiaDegree p K)

/-- For $n < m$, the denominator polynomial $\pi + z^{p^{mf}} - z^{p^{nf}}$ has degree
$p^{mf}$. -/
lemma natDegree_targetDenomPoly {m n : ℕ} (hmn : n < m) (π : K) :
    (targetDenomPoly p K m n π).natDegree = p ^ (m * TauCeti.inertiaDegree ℚ_[p] K) := by
  set f := TauCeti.inertiaDegree ℚ_[p] K
  have hf : 0 < f := TauCeti.inertiaDegree_pos
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hlt : n * f < m * f := Nat.mul_lt_mul_of_pos_right hmn hf
  have hpow_lt : p ^ (n * f) < p ^ (m * f) := Nat.pow_lt_pow_right hp hlt
  have hrew : targetDenomPoly p K m n π =
      X ^ (p ^ (m * f)) + (C π - X ^ (p ^ (n * f))) := by
    rw [targetDenomPoly_def]; ring
  rw [hrew, natDegree_add_eq_left_of_natDegree_lt]
  · exact natDegree_X_pow _
  · rw [natDegree_X_pow]
    refine lt_of_le_of_lt (natDegree_sub_le _ _) ?_
    rw [natDegree_C, natDegree_X_pow]
    exact max_lt (Nat.pow_pos (Fact.out : p.Prime).pos) hpow_lt

/-- For $n < m$, the denominator polynomial `targetDenomPoly p K m n π` is nonzero. -/
lemma targetDenomPoly_ne_zero {m n : ℕ} (hmn : n < m) (π : K) :
    targetDenomPoly p K m n π ≠ 0 := by
  intro h0
  have hdeg := natDegree_targetDenomPoly p K hmn π
  rw [h0, natDegree_zero] at hdeg
  exact (Nat.pow_pos (Fact.out : p.Prime).pos).ne' hdeg.symm

end TargetRatFunc

section CoprimalityAndRatFuncBridge

private lemma X_pow_sub_X_dvd_X_pow_pow_sub_X {R : Type*} [CommRing R] (a : ℕ) :
    ∀ k : ℕ, 1 ≤ k → (X ^ a - X : R[X]) ∣ X ^ (a ^ k) - X := by
  intro k hk
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  induction s with
  | zero => simp
  | succ s ih =>
    have hih : (X ^ a - X : R[X]) ∣ X ^ (a ^ (s + 1)) - X := ih (by omega)
    have hstep : (X ^ (a ^ (s + 1)) - X : R[X]) ∣ (X ^ (a ^ (s + 1))) ^ a - X ^ a :=
      sub_dvd_pow_sub_pow _ _ a
    have hrew : (X ^ (a ^ (s + 2)) - X : R[X]) =
        ((X ^ (a ^ (s + 1))) ^ a - X ^ a) + (X ^ a - X) := by
      rw [pow_succ, pow_mul, sub_add_sub_cancel]
    rw [hrew]
    exact dvd_add (dvd_trans hih hstep) dvd_rfl

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [TauCeti.FinitePadicExtension K p]

/-- Explicit Bézout coprimality of `targetNumPoly` and `targetDenomPoly` whenever $m, n \ge 1$ and
$\pi \ne 0$. -/
theorem isCoprime_targetNumPoly_targetDenomPoly {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {π : K} (hπ : π ≠ 0) :
    IsCoprime (targetNumPoly p K) (targetDenomPoly p K m n π) := by
  set f := TauCeti.inertiaDegree ℚ_[p] K
  set a := p ^ f
  have hdvd_m : targetNumPoly p K ∣ X ^ (p ^ (m * f)) - X := by
    rw [targetNumPoly_def, mul_comm m f, pow_mul]
    exact X_pow_sub_X_dvd_X_pow_pow_sub_X a m hm
  have hdvd_n : targetNumPoly p K ∣ X ^ (p ^ (n * f)) - X := by
    rw [targetNumPoly_def, mul_comm n f, pow_mul]
    exact X_pow_sub_X_dvd_X_pow_pow_sub_X a n hn
  have hdvd_sub : targetNumPoly p K ∣ targetDenomPoly p K m n π - C π := by
    have hrew : targetDenomPoly p K m n π - C π =
        (X ^ (p ^ (m * f)) - X) - (X ^ (p ^ (n * f)) - X) := by
      rw [targetDenomPoly_def]; ring
    rw [hrew]
    exact dvd_sub hdvd_m hdvd_n
  obtain ⟨q, hq⟩ := hdvd_sub
  refine ⟨-C π⁻¹ * q, C π⁻¹ * 1, ?_⟩
  have hsub : targetDenomPoly p K m n π - targetNumPoly p K * q = C π := by
    rw [← hq]; ring
  calc (-C π⁻¹ * q) * targetNumPoly p K + C π⁻¹ * 1 * targetDenomPoly p K m n π
      = C π⁻¹ * (targetDenomPoly p K m n π - targetNumPoly p K * q) := by ring
    _ = C π⁻¹ * C π := by rw [hsub]
    _ = 1 := by rw [← C_mul, inv_mul_cancel₀ hπ, map_one]

/-- `(targetNumPoly p K, targetDenomPoly p K m n π)` is a `Polynomial.IsRationalMapPair` of formal
degree $p^{mf}$. -/
theorem isRationalMapPair_target {m n : ℕ} (hn : 1 ≤ n) (hmn : n < m)
    {π : K} (hπ : π ≠ 0) :
    IsRationalMapPair (p ^ (m * TauCeti.inertiaDegree ℚ_[p] K))
      (targetNumPoly p K) (targetDenomPoly p K m n π) := by
  set f := TauCeti.inertiaDegree ℚ_[p] K
  have hf : 0 < f := TauCeti.inertiaDegree_pos
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have h1m : 1 ≤ m := by omega
  refine ⟨Or.inr (targetDenomPoly_ne_zero p K hmn π), ?_,
    isCoprime_targetNumPoly_targetDenomPoly h1m hn hπ⟩
  rw [natDegree_targetNumPoly, natDegree_targetDenomPoly p K hmn π, max_eq_right]
  exact Nat.pow_le_pow_right hp.le (Nat.le_mul_of_pos_left f h1m)

/-- The rational function `targetRatFunc p K m n π` has degree $p^{mf}$. -/
theorem natDegree_targetRatFunc {m n : ℕ} (hn : 1 ≤ n) (hmn : n < m)
    {π : K} (hπ : π ≠ 0) :
    (targetRatFunc p K m n π).natDegree = p ^ (m * TauCeti.inertiaDegree ℚ_[p] K) := by
  have hpair := isRationalMapPair_target (p := p) hn hmn hπ
  rw [targetRatFunc_def, RatFunc.natDegree_div_of_isCoprime hpair.isCoprime
    (targetDenomPoly_ne_zero p K hmn π), hpair.max_natDegree]

/-- The target rational function has degree at least $2$. -/
theorem two_le_natDegree_targetRatFunc {m n : ℕ} (hn : 1 ≤ n) (hmn : n < m)
    {π : K} (hπ : π ≠ 0) :
    2 ≤ (targetRatFunc p K m n π).natDegree := by
  rw [natDegree_targetRatFunc hn hmn hπ]
  have hf : 1 ≤ TauCeti.inertiaDegree ℚ_[p] K := TauCeti.inertiaDegree_pos
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have h1mf : 1 ≤ m * TauCeti.inertiaDegree ℚ_[p] K := Nat.mul_pos (by omega) hf
  calc 2 ≤ p := hp2
    _ = p ^ 1 := (pow_one p).symm
    _ ≤ p ^ (m * TauCeti.inertiaDegree ℚ_[p] K) := Nat.pow_le_pow_right (by omega) h1mf

private lemma exists_unit_mul_target_eq {m n : ℕ} (hn : 1 ≤ n) (hmn : n < m)
    {π : K} (hπ : π ≠ 0) :
    ∃ c : K, c ≠ 0 ∧
      targetNumPoly p K = C c * (targetRatFunc p K m n π).num ∧
      targetDenomPoly p K m n π = C c * (targetRatFunc p K m n π).denom := by
  set φ := targetRatFunc p K m n π
  have h1m : 1 ≤ m := by omega
  have hcop : IsCoprime (targetNumPoly p K) (targetDenomPoly p K m n π) :=
    isCoprime_targetNumPoly_targetDenomPoly h1m hn hπ
  have hne : targetDenomPoly p K m n π ≠ 0 := targetDenomPoly_ne_zero p K hmn π
  have heq : algebraMap K[X] (RatFunc K) (targetNumPoly p K) /
      algebraMap K[X] (RatFunc K) (targetDenomPoly p K m n π) =
      algebraMap K[X] (RatFunc K) φ.num / algebraMap K[X] (RatFunc K) φ.denom :=
    (targetRatFunc_def p K m n π).symm.trans (RatFunc.num_div_denom φ).symm
  have hcross : targetNumPoly p K * φ.denom = φ.num * targetDenomPoly p K m n π := by
    apply RatFunc.algebraMap_injective K
    rw [map_mul, map_mul]
    have h1 : algebraMap K[X] (RatFunc K) (targetDenomPoly p K m n π) ≠ 0 :=
      RatFunc.algebraMap_ne_zero hne
    have h2 : algebraMap K[X] (RatFunc K) φ.denom ≠ 0 := RatFunc.algebraMap_ne_zero φ.denom_ne_zero
    rwa [div_eq_div_iff h1 h2] at heq
  have hdvd12 : targetDenomPoly p K m n π ∣ φ.denom :=
    hcop.symm.dvd_of_dvd_mul_left ⟨φ.num, by rw [hcross, mul_comm]⟩
  have hdvd21 : φ.denom ∣ targetDenomPoly p K m n π :=
    φ.isCoprime_num_denom.symm.dvd_of_dvd_mul_left ⟨targetNumPoly p K, by rw [← hcross, mul_comm]⟩
  obtain ⟨u, hu⟩ := associated_of_dvd_dvd hdvd21 hdvd12
  obtain ⟨c, hc_unit, hcu⟩ := Polynomial.isUnit_iff.mp u.isUnit
  have hc : c ≠ 0 := hc_unit.ne_zero
  have hden : targetDenomPoly p K m n π = C c * φ.denom := by rw [← hu, ← hcu, mul_comm]
  have hnum : targetNumPoly p K = C c * φ.num := by
    apply mul_right_cancel₀ φ.denom_ne_zero
    rw [hcross, hden]
    ring
  exact ⟨c, hc, hnum, hden⟩

/-- Projective evaluation of `targetRatFunc p K m n π` agrees with `Polynomial.evalP1` on the
unnormalized pair `(targetNumPoly p K, targetDenomPoly p K m n π)`. -/
theorem evalP1_targetRatFunc_eq {m n : ℕ} (hn : 1 ≤ n) (hmn : n < m)
    {π : K} (hπ : π ≠ 0) (z : P1 K) :
    (targetRatFunc p K m n π).evalP1 K z =
      Polynomial.evalP1 K (p ^ (m * TauCeti.inertiaDegree ℚ_[p] K))
        (targetNumPoly p K) (targetDenomPoly p K m n π) z := by
  obtain ⟨c, hc, hnum, hden⟩ := exists_unit_mul_target_eq (p := p) hn hmn hπ
  rw [RatFunc.evalP1_def, natDegree_targetRatFunc hn hmn hπ,
    ← evalP1_C_mul _ _ _ hc, ← hnum, ← hden]

/-- Projective evaluation of `targetRatFunc p K m n π` at an affine point `P1.finite z`. -/
@[simp]
lemma evalP1_targetRatFunc_finite {m n : ℕ} (hn : 1 ≤ n) (hmn : n < m)
    {π : K} (hπ : π ≠ 0) (z : K) :
    (targetRatFunc p K m n π).evalP1 K (P1.finite z) =
      P1.mkHom (monomialPow p K 1 z - z)
        (π + (monomialPow p K m z - monomialPow p K n z)) := by
  have hpair := isRationalMapPair_target (p := p) hn hmn hπ
  rw [evalP1_targetRatFunc_eq hn hmn hπ,
    evalP1_finite hpair.natDegree_left_le hpair.natDegree_right_le,
    aeval_targetNumPoly, aeval_targetDenomPoly]

/-- Projective evaluation of `targetRatFunc p K m n π` at `P1.infty` equals `P1.finite 0`. -/
@[simp]
lemma evalP1_targetRatFunc_infty {m n : ℕ} (hn : 1 ≤ n) (hmn : n < m)
    {π : K} (hπ : π ≠ 0) :
    (targetRatFunc p K m n π).evalP1 K P1.infty = P1.finite 0 := by
  set f := TauCeti.inertiaDegree ℚ_[p] K
  have hf : 0 < f := TauCeti.inertiaDegree_pos
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have h1m : 1 ≤ m := by omega
  have hlt : f < m * f := by
    rcases eq_or_ne m 1 with rfl | hm1
    · omega
    · exact lt_mul_of_one_lt_left hf (by omega)
  have hnum_lt : (targetNumPoly p K).natDegree < p ^ (m * f) := by
    rw [natDegree_targetNumPoly]
    exact Nat.pow_lt_pow_right hp hlt
  have hcoeff_num : (targetNumPoly p K).coeff (p ^ (m * f)) = 0 :=
    coeff_eq_zero_of_natDegree_lt hnum_lt
  have hcoeff_den : (targetDenomPoly p K m n π).coeff (p ^ (m * f)) = 1 := by
    have hdeg := natDegree_targetDenomPoly p K hmn π
    have hrew : targetDenomPoly p K m n π =
        X ^ (p ^ (m * f)) + (C π - X ^ (p ^ (n * f))) := by
      rw [targetDenomPoly_def]; ring
    have hlt_tail : (C π - X ^ (p ^ (n * f)) : K[X]).natDegree < p ^ (m * f) := by
      refine lt_of_le_of_lt (natDegree_sub_le _ _) ?_
      rw [natDegree_C, natDegree_X_pow]
      exact max_lt (Nat.pow_pos (Fact.out : p.Prime).pos)
        (Nat.pow_lt_pow_right hp (Nat.mul_lt_mul_of_pos_right hmn hf))
    rw [hrew, coeff_add, coeff_X_pow_self, coeff_eq_zero_of_natDegree_lt hlt_tail, add_zero]
  rw [evalP1_targetRatFunc_eq hn hmn hπ, evalP1_infty]
  simp [f, hcoeff_num, hcoeff_den]

end CoprimalityAndRatFuncBridge

section MappingPropertiesAndLemma3_1

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [TauCeti.FinitePadicExtension K p]

/-- On $\mathcal{O}_K$, the denominator $\pi + M_m(x) - M_n(x)$ takes the form $\pi(1 + u)$
with $u \in \mathfrak{m}_K$, so it is nonzero and has absolute value $|\pi|_p$. -/
lemma padicAbs_targetDenom_of_mem_integerRing {m n : ℕ} (hn : 1 ≤ n) (hmn : n < m)
    {π : Kˣ} (hπ : TauCeti.IsUniformizer K π) {x : K} (hx : x ∈ 𝒪[K]) :
    padicAbs p K ((π : K) + (monomialPow p K m x - monomialPow p K n x)) = padicAbs p K (π : K) ∧
      (π : K) + (monomialPow p K m x - monomialPow p K n x) ≠ 0 := by
  have hlt : padicAbs p K (monomialPow p K m x - monomialPow p K n x) < padicAbs p K (π : K) :=
    mono_lemma1 (p := p) hn hmn hπ hx
  have heq : padicAbs p K ((π : K) + (monomialPow p K m x - monomialPow p K n x)) =
      padicAbs p K (π : K) :=
    padicAbs_add_eq_left_of_lt (p := p) hlt
  have hne : (π : K) + (monomialPow p K m x - monomialPow p K n x) ≠ 0 := by
    intro h0
    rw [h0, padicAbs_zero] at heq
    exact π.ne_zero ((padicAbs_eq_zero_iff (p := p)).mp heq.symm)
  exact ⟨heq, hne⟩

/-- For integers $m > n \ge 1$ and a uniformizer $\pi \in K^\times$, every point of
$\mathbb{P}^1(K) \setminus \mathcal{O}_K$ is mapped by `targetRatFunc.evalP1` into the maximal
ideal $\mathfrak{m}_K \subseteq \mathcal{O}_K$. -/
theorem targetRatFunc_mapsTo_maximalIdeal_of_not_mem_integerRing {m n : ℕ} (hn : 1 ≤ n)
    (hmn : n < m) {π : Kˣ} (hπ : TauCeti.IsUniformizer K π) {z : P1 K}
    (hz : ∀ x : 𝒪[K], z ≠ P1.finite (x : K)) :
    ∃ y : 𝒪[K], y ∈ 𝓂[K] ∧ (targetRatFunc p K m n (π : K)).evalP1 K z = P1.finite (y : K) := by
  cases z with
  | infty =>
    refine ⟨0, Ideal.zero_mem _, ?_⟩
    simpa only [ZeroMemClass.coe_zero] using
      evalP1_targetRatFunc_infty (p := p) hn hmn π.ne_zero
  | finite w =>
    have hw_not : w ∉ 𝒪[K] := fun hw ↦ hz ⟨w, hw⟩ rfl
    have hw_gt : 1 < padicAbs p K w := by
      rw [mem_integerRing_iff_padicAbs_le_one (p := p)] at hw_not
      exact lt_of_not_ge hw_not
    set f := TauCeti.inertiaDegree ℚ_[p] K
    have hf : 1 ≤ f := TauCeti.inertiaDegree_pos
    have h2f : 2 ≤ p ^ f := two_le_prime_pow_inertiaDegree p K
    have hpf_lt_nf : p ^ f ≤ p ^ (n * f) := by
      rw [mul_comm n f, pow_mul]
      exact Nat.le_self_pow (by omega) _
    have hpnf_lt_mf : p ^ (n * f) < p ^ (m * f) :=
      Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt (Nat.mul_lt_mul_of_pos_right hmn hf)
    have hw_pf : padicAbs p K w < padicAbs p K (monomialPow p K 1 w) := by
      rw [monomialPow_def, one_mul, padicAbs_pow]
      exact lt_self_pow₀ hw_gt h2f
    have hnum_abs : padicAbs p K (monomialPow p K 1 w - w) = padicAbs p K w ^ (p ^ f) := by
      rw [padicAbs_sub_eq_left_of_lt (p := p) hw_pf, monomialPow_def, one_mul, padicAbs_pow]
    obtain ⟨ϖ, hϖ, hϖπ⟩ := (TauCeti.isUniformizer_iff_exists_irreducible K π).mp hπ
    have hπ_lt : padicAbs p K (π : K) < 1 :=
      hϖπ ▸ (padicAbs_irreducible_pos_lt_one (p := p) hϖ).2
    have hw_nf_gt : 1 < padicAbs p K (monomialPow p K n w) := by
      rw [monomialPow_def, padicAbs_pow]
      exact one_lt_pow₀ hw_gt (Nat.pow_pos (Fact.out : p.Prime).pos).ne'
    have hπ_lt_nf : padicAbs p K (π : K) < padicAbs p K (monomialPow p K n w) :=
      hπ_lt.trans hw_nf_gt
    have hw_nf_lt_mf : padicAbs p K (monomialPow p K n w) < padicAbs p K (monomialPow p K m w) := by
      rw [monomialPow_def, monomialPow_def, padicAbs_pow, padicAbs_pow]
      exact pow_lt_pow_right₀ hw_gt hpnf_lt_mf
    have htail_abs : padicAbs p K ((π : K) - monomialPow p K n w) =
        padicAbs p K (monomialPow p K n w) := by
      rw [padicAbs_sub_eq_max_of_ne (p := p) hπ_lt_nf.ne, max_eq_right hπ_lt_nf.le]
    have hden_rew : (π : K) + (monomialPow p K m w - monomialPow p K n w) =
        monomialPow p K m w + ((π : K) - monomialPow p K n w) := by ring
    have hden_abs : padicAbs p K ((π : K) + (monomialPow p K m w - monomialPow p K n w)) =
        padicAbs p K w ^ (p ^ (m * f)) := by
      rw [hden_rew, padicAbs_add_eq_left_of_lt (p := p) (htail_abs.symm ▸ hw_nf_lt_mf),
        monomialPow_def, padicAbs_pow]
    have hden_ne : (π : K) + (monomialPow p K m w - monomialPow p K n w) ≠ 0 := by
      intro h0
      rw [h0, padicAbs_zero] at hden_abs
      exact (pow_pos (zero_lt_one.trans hw_gt) (p ^ (m * f))).ne hden_abs
    set val : K := (monomialPow p K 1 w - w) /
      ((π : K) + (monomialPow p K m w - monomialPow p K n w))
    have hval_lt : padicAbs p K val < 1 := by
      dsimp [val]
      rw [padicAbs_div, hnum_abs, hden_abs]
      have hsub_pos : 0 < p ^ (m * f) - p ^ f := by omega
      have hpow_lt : padicAbs p K w ^ (p ^ f) < padicAbs p K w ^ (p ^ (m * f)) :=
        pow_lt_pow_right₀ hw_gt (by omega)
      exact (div_lt_one (pow_pos (zero_lt_one.trans hw_gt) _)).mpr hpow_lt
    have hval_mem : val ∈ 𝒪[K] :=
      (mem_integerRing_iff_padicAbs_le_one (p := p) val).mpr hval_lt.le
    refine ⟨⟨val, hval_mem⟩, (mem_maximalIdeal_iff_padicAbs_lt_one (p := p) ⟨val, hval_mem⟩).mpr
      hval_lt, ?_⟩
    rw [evalP1_targetRatFunc_finite hn hmn π.ne_zero, P1.mkHom_of_ne_zero _ hden_ne]

/-- For integers $m > n \ge 1$, a uniformizer $\pi \in K^\times$, and $x \in \mathcal{O}_K$,
$(M_1(x) - x) / (\pi + M_m(x) - M_n(x)) \in \mathcal{O}_K$. -/
theorem targetRatFunc_mapsTo_integerRing {m n : ℕ} (hn : 1 ≤ n) (hmn : n < m)
    {π : Kˣ} (hπ : TauCeti.IsUniformizer K π) {x : K} (hx : x ∈ 𝒪[K]) :
    (monomialPow p K 1 x - x) / ((π : K) + (monomialPow p K m x - monomialPow p K n x)) ∈ 𝒪[K] := by
  obtain ⟨hden_abs, _⟩ := padicAbs_targetDenom_of_mem_integerRing (p := p) hn hmn hπ hx
  have hnum_mem : (⟨x, hx⟩ : 𝒪[K]) ^ (p ^ TauCeti.inertiaDegree ℚ_[p] K) - ⟨x, hx⟩ ∈ 𝓂[K] :=
    monomialPow_one_sub_self_mem_maximalIdeal ⟨x, hx⟩
  have hnum_le : padicAbs p K (monomialPow p K 1 x - x) ≤ padicAbs p K (π : K) := by
    have hle := (mem_maximalIdeal_pow_iff_padicAbs_le_of_isUniformizer (p := p) hπ _ 1).mp
      (by simpa only [pow_one] using hnum_mem)
    simpa only [AddSubgroupClass.coe_sub, SubmonoidClass.coe_pow, monomialPow_def, one_mul,
      pow_one] using hle
  rw [mem_integerRing_iff_padicAbs_le_one (p := p), padicAbs_div, hden_abs]
  have hπ_pos : 0 < padicAbs p K (π : K) := (padicAbs_pos_iff (p := p)).mpr π.ne_zero
  exact (div_le_one hπ_pos).mpr hnum_le

variable (p) in
/-- Restricted self-map $\phi|_{\mathcal{O}_K} : \mathcal{O}_K \to \mathcal{O}_K$ of
`targetRatFunc p K m n π`. -/
noncomputable def restrictedRatMap {m n : ℕ} (hn : 1 ≤ n) (hmn : n < m)
    {π : Kˣ} (hπ : TauCeti.IsUniformizer K π) (x : 𝒪[K]) : 𝒪[K] :=
  ⟨(monomialPow p K 1 (x : K) - (x : K)) /
      ((π : K) + (monomialPow p K m (x : K) - monomialPow p K n (x : K))),
    targetRatFunc_mapsTo_integerRing (p := p) hn hmn hπ x.2⟩

/-- Explicit value of `restrictedRatMap` coerced into $K$. -/
@[simp]
lemma coe_restrictedRatMap {m n : ℕ} (hn : 1 ≤ n) (hmn : n < m)
    {π : Kˣ} (hπ : TauCeti.IsUniformizer K π) (x : 𝒪[K]) :
    ((restrictedRatMap p hn hmn hπ x : 𝒪[K]) : K) =
      (monomialPow p K 1 (x : K) - (x : K)) /
        ((π : K) + (monomialPow p K m (x : K) - monomialPow p K n (x : K))) := rfl

/-- Projective evaluation of `targetRatFunc` on `P1.finite (x : K)` agrees with
`restrictedRatMap`. -/
lemma evalP1_targetRatFunc_coe_integerRing {m n : ℕ} (hn : 1 ≤ n) (hmn : n < m)
    {π : Kˣ} (hπ : TauCeti.IsUniformizer K π) (x : 𝒪[K]) :
    (targetRatFunc p K m n (π : K)).evalP1 K (P1.finite (x : K)) =
      P1.finite ((restrictedRatMap p hn hmn hπ x : 𝒪[K]) : K) := by
  have hne := (padicAbs_targetDenom_of_mem_integerRing (p := p) hn hmn hπ x.2).2
  rw [evalP1_targetRatFunc_finite hn hmn π.ne_zero, P1.mkHom_of_ne_zero _ hne,
    coe_restrictedRatMap]

/-- Iterating `targetRatFunc.evalP1` on `P1.finite (x : K)` agrees with iterating
`restrictedRatMap`. -/
lemma evalP1_targetRatFunc_iterate_coe_integerRing {m n : ℕ} (hn : 1 ≤ n) (hmn : n < m)
    {π : Kˣ} (hπ : TauCeti.IsUniformizer K π) (k : ℕ) (x : 𝒪[K]) :
    ((targetRatFunc p K m n (π : K)).evalP1 K)^[k] (P1.finite (x : K)) =
      P1.finite (((restrictedRatMap p hn hmn hπ)^[k] x : 𝒪[K]) : K) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, evalP1_targetRatFunc_coe_integerRing hn hmn hπ, ih,
      ← Function.iterate_succ_apply]

/-- Continuity of `restrictedRatMap` on $\mathcal{O}_K$. -/
theorem continuous_restrictedRatMap {m n : ℕ} (hn : 1 ≤ n) (hmn : n < m)
    {π : Kˣ} (hπ : TauCeti.IsUniformizer K π) :
    Continuous (restrictedRatMap p hn hmn hπ) := by
  refine Continuous.subtype_mk ?_ _
  have hnum : Continuous (fun x : ↥𝒪[K] ↦ monomialPow p K 1 (x : K) - (x : K)) := by
    simp only [monomialPow_def]
    fun_prop
  have hden : Continuous (fun x : ↥𝒪[K] ↦
      (π : K) + (monomialPow p K m (x : K) - monomialPow p K n (x : K))) := by
    simp only [monomialPow_def]
    fun_prop
  exact hnum.div hden fun x ↦ (padicAbs_targetDenom_of_mem_integerRing (p := p) hn hmn hπ x.2).2

/-- Local scaling law on residue balls of $\mathcal{O}_K$: for integers $m > n \ge 1$, a
uniformizer $\pi \in K^\times$, and $x, y \in \mathcal{O}_K$ with $|x - y|_p < 1$,
$|\phi(x) - \phi(y)|_p = p^{1/e} |x - y|_p$. -/
theorem lemma_3_1_local_scaling {m n : ℕ} (hn : 1 ≤ n) (hmn : n < m)
    {π : Kˣ} (hπ : TauCeti.IsUniformizer K π) {x y : 𝒪[K]}
    (hxy : padicAbs p K ((x : K) - (y : K)) < 1) :
    padicAbs p K (((restrictedRatMap p hn hmn hπ x : 𝒪[K]) : K) -
        ((restrictedRatMap p hn hmn hπ y : 𝒪[K]) : K)) =
      (p : ℝ) ^ ((1 : ℝ) / TauCeti.absoluteRamificationIndex K p) *
        padicAbs p K ((x : K) - (y : K)) := by
  have hm1 : 1 ≤ m := by omega
  let x' : 𝒪[K] := ⟨monomialPow p K 1 (x : K) - (x : K),
    Subring.sub_mem _ (monomialPow_mem_integerRing 1 x.2) x.2⟩
  let y' : 𝒪[K] := ⟨monomialPow p K 1 (y : K) - (y : K),
    Subring.sub_mem _ (monomialPow_mem_integerRing 1 y.2) y.2⟩
  have hx'_mem : x' ∈ 𝓂[K] := by
    have hcoe : x' = x ^ (p ^ TauCeti.inertiaDegree ℚ_[p] K) - x := by
      apply Subtype.ext
      simp [x', monomialPow_def]
    rw [hcoe]
    exact monomialPow_one_sub_self_mem_maximalIdeal x
  have hux_mem_sq : (⟨monomialPow p K m (x : K) - monomialPow p K n (x : K),
      Subring.sub_mem _ (monomialPow_mem_integerRing m x.2)
        (monomialPow_mem_integerRing n x.2)⟩ : 𝒪[K]) ∈ 𝓂[K] ^ 2 := by
    convert mono_lemma1_mem_maximalIdeal_sq (p := p) hm1 hn x using 1
    apply Subtype.ext
    simp [monomialPow_def]
  have huy_mem_sq : (⟨monomialPow p K m (y : K) - monomialPow p K n (y : K),
      Subring.sub_mem _ (monomialPow_mem_integerRing m y.2)
        (monomialPow_mem_integerRing n y.2)⟩ : 𝒪[K]) ∈ 𝓂[K] ^ 2 := by
    convert mono_lemma1_mem_maximalIdeal_sq (p := p) hm1 hn y using 1
    apply Subtype.ext
    simp [monomialPow_def]
  have hux_lt : padicAbs p K ((monomialPow p K m (x : K) - monomialPow p K n (x : K)) / (π : K)) <
      1 := by
    have hle :=
      (mem_maximalIdeal_pow_iff_padicAbs_le_of_isUniformizer (p := p) hπ _ 2).mp hux_mem_sq
    obtain ⟨ϖ, hϖ, hϖπ⟩ := (TauCeti.isUniformizer_iff_exists_irreducible K π).mp hπ
    obtain ⟨hπ_pos, hπ_lt⟩ := padicAbs_irreducible_pos_lt_one (p := p) hϖ
    rw [hϖπ] at hπ_pos hπ_lt
    rw [padicAbs_div]
    calc padicAbs p K (monomialPow p K m (x : K) - monomialPow p K n (x : K)) /
          padicAbs p K (π : K)
        ≤ padicAbs p K (π : K) ^ 2 / padicAbs p K (π : K) := by
          gcongr
      _ = padicAbs p K (π : K) := by rw [sq, mul_div_cancel_right₀ _ hπ_pos.ne']
      _ < 1 := hπ_lt
  have huy_lt : padicAbs p K ((monomialPow p K m (y : K) - monomialPow p K n (y : K)) / (π : K)) <
      1 := by
    have hle :=
      (mem_maximalIdeal_pow_iff_padicAbs_le_of_isUniformizer (p := p) hπ _ 2).mp huy_mem_sq
    obtain ⟨ϖ, hϖ, hϖπ⟩ := (TauCeti.isUniformizer_iff_exists_irreducible K π).mp hπ
    obtain ⟨hπ_pos, hπ_lt⟩ := padicAbs_irreducible_pos_lt_one (p := p) hϖ
    rw [hϖπ] at hπ_pos hπ_lt
    rw [padicAbs_div]
    calc padicAbs p K (monomialPow p K m (y : K) - monomialPow p K n (y : K)) /
          padicAbs p K (π : K)
        ≤ padicAbs p K (π : K) ^ 2 / padicAbs p K (π : K) := by
          gcongr
      _ = padicAbs p K (π : K) := by rw [sq, mul_div_cancel_right₀ _ hπ_pos.ne']
      _ < 1 := hπ_lt
  let u : 𝒪[K] := ⟨(monomialPow p K m (x : K) - monomialPow p K n (x : K)) / (π : K),
    (mem_integerRing_iff_padicAbs_le_one (p := p) _).mpr hux_lt.le⟩
  let v : 𝒪[K] := ⟨(monomialPow p K m (y : K) - monomialPow p K n (y : K)) / (π : K),
    (mem_integerRing_iff_padicAbs_le_one (p := p) _).mpr huy_lt.le⟩
  have hu_mem : u ∈ 𝓂[K] := (mem_maximalIdeal_iff_padicAbs_lt_one (p := p) u).mpr hux_lt
  have hv_mem : v ∈ 𝓂[K] := (mem_maximalIdeal_iff_padicAbs_lt_one (p := p) v).mpr huy_lt
  have hxy'_eq : padicAbs p K ((x' : K) - (y' : K)) = padicAbs p K ((x : K) - (y : K)) :=
    monomialPow_one_sub_id_padicAbs_eq (p := p) x.2 y.2 hxy
  have huv_le : padicAbs p K ((u : K) - (v : K)) ≤ padicAbs p K ((x' : K) - (y' : K)) := by
    obtain ⟨ϖ, hϖ, hϖπ⟩ := (TauCeti.isUniformizer_iff_exists_irreducible K π).mp hπ
    obtain ⟨hπ_pos, hπ_lt⟩ := padicAbs_irreducible_pos_lt_one (p := p) hϖ
    rw [hϖπ] at hπ_pos hπ_lt
    have hsub_uv : (u : K) - (v : K) =
        ((monomialPow p K m (x : K) - monomialPow p K n (x : K)) -
          (monomialPow p K m (y : K) - monomialPow p K n (y : K))) / (π : K) := by
      dsimp [u, v]; ring
    rw [hsub_uv, padicAbs_div, mono_lemma2_diff_eq (p := p) hn hmn x.2 y.2 hxy, hxy'_eq]
    have hcor := mono_cor (p := p) n hπ x.2 y.2 hxy
    have hn_rew : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
    have hpow_le : padicAbs p K (π : K) ^ (n - 1) ≤ 1 := pow_le_one₀ hπ_pos.le hπ_lt.le
    calc padicAbs p K (monomialPow p K n (x : K) - monomialPow p K n (y : K)) /
          padicAbs p K (π : K)
        ≤ (padicAbs p K (π : K) ^ n * padicAbs p K ((x : K) - (y : K))) /
            padicAbs p K (π : K) := by gcongr
      _ = padicAbs p K (π : K) ^ (n - 1) * padicAbs p K ((x : K) - (y : K)) := by
          conv_lhs => rw [hn_rew, pow_succ]
          field_simp [hπ_pos.ne']
      _ ≤ 1 * padicAbs p K ((x : K) - (y : K)) :=
          mul_le_mul_of_nonneg_right hpow_le (padicAbs_nonneg _)
      _ = padicAbs p K ((x : K) - (y : K)) := one_mul _
  have hfrac : padicAbs p K ((x' : K) / (1 + (u : K)) - (y' : K) / (1 + (v : K))) =
      padicAbs p K ((x' : K) - (y' : K)) :=
    frac_lemma_eq_of_mem_maximalIdeal (p := p) hx'_mem hu_mem hv_mem huv_le
  have hphi_rew : ((restrictedRatMap p hn hmn hπ x : 𝒪[K]) : K) -
      ((restrictedRatMap p hn hmn hπ y : 𝒪[K]) : K) =
      (π : K)⁻¹ * ((x' : K) / (1 + (u : K)) - (y' : K) / (1 + (v : K))) := by
    dsimp [restrictedRatMap, x', y', u, v]
    have hx_den : (π : K) + (monomialPow p K m (x : K) - monomialPow p K n (x : K)) =
        (π : K) * (1 + (monomialPow p K m (x : K) - monomialPow p K n (x : K)) / (π : K)) := by
      field_simp [π.ne_zero]
    have hy_den : (π : K) + (monomialPow p K m (y : K) - monomialPow p K n (y : K)) =
        (π : K) * (1 + (monomialPow p K m (y : K) - monomialPow p K n (y : K)) / (π : K)) := by
      field_simp [π.ne_zero]
    rw [hx_den, hy_den]
    field_simp [π.ne_zero]
  rw [hphi_rew, padicAbs_mul, padicAbs_inv_uniformizer hπ, hfrac, hxy'_eq]

/-- Spherical-metric local scaling on residue balls of $\mathcal{O}_K$: for integers
$m > n \ge 1$, a uniformizer $\pi \in K^\times$, and $x, y \in \mathcal{O}_K$ with
$|x - y|_p < 1$, `targetRatFunc.evalP1` scales spherical distance by $p^{1/e}$. -/
theorem lemma_3_1_sphericalDist {m n : ℕ} (hn : 1 ≤ n) (hmn : n < m)
    {π : Kˣ} (hπ : TauCeti.IsUniformizer K π) {x y : 𝒪[K]}
    (hxy : padicAbs p K ((x : K) - (y : K)) < 1) :
    let _instNF := spectralNormedField p K
    P1.sphericalDist ((targetRatFunc p K m n (π : K)).evalP1 K (P1.finite (x : K)))
      ((targetRatFunc p K m n (π : K)).evalP1 K (P1.finite (y : K))) =
      (p : ℝ) ^ ((1 : ℝ) / TauCeti.absoluteRamificationIndex K p) *
        P1.sphericalDist (P1.finite (x : K)) (P1.finite (y : K)) := by
  let _instNF := spectralNormedField p K
  have hx_le : ‖(x : K)‖ ≤ 1 := (mem_integerRing_iff_padicAbs_le_one (p := p) (x : K)).mp x.2
  have hy_le : ‖(y : K)‖ ≤ 1 := (mem_integerRing_iff_padicAbs_le_one (p := p) (y : K)).mp y.2
  have hfx_le : ‖((restrictedRatMap p hn hmn hπ x : 𝒪[K]) : K)‖ ≤ 1 :=
    (mem_integerRing_iff_padicAbs_le_one (p := p) _).mp (restrictedRatMap p hn hmn hπ x).2
  have hfy_le : ‖((restrictedRatMap p hn hmn hπ y : 𝒪[K]) : K)‖ ≤ 1 :=
    (mem_integerRing_iff_padicAbs_le_one (p := p) _).mp (restrictedRatMap p hn hmn hπ y).2
  have h1 : @P1.sphericalDist K _instNF
      ((targetRatFunc p K m n (π : K)).evalP1 K (P1.finite (x : K)))
      ((targetRatFunc p K m n (π : K)).evalP1 K (P1.finite (y : K))) =
      padicAbs p K (((restrictedRatMap p hn hmn hπ x : 𝒪[K]) : K) -
        ((restrictedRatMap p hn hmn hπ y : 𝒪[K]) : K)) := by
    rw [evalP1_targetRatFunc_coe_integerRing hn hmn hπ,
      evalP1_targetRatFunc_coe_integerRing hn hmn hπ,
      P1.sphericalDist_finite_finite_of_norm_le_one hfx_le hfy_le]
    rfl
  have h2 : @P1.sphericalDist K _instNF (P1.finite (x : K)) (P1.finite (y : K)) =
      padicAbs p K ((x : K) - (y : K)) :=
    P1.sphericalDist_finite_finite_of_norm_le_one hx_le hy_le
  exact h1.trans ((lemma_3_1_local_scaling (p := p) hn hmn hπ hxy).trans (by rw [h2]))

end MappingPropertiesAndLemma3_1

end Papers.arxiv_2401_06314
