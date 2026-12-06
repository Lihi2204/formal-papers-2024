module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian Barquero-Sanchez, Jimmy Calvo-Monge,
   "The density and distribution of CM elliptic curves over Q", arXiv:2411.13526,
   https://arxiv.org/abs/2411.13526, DOI: https://doi.org/10.1016/j.jmaa.2024.129192. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.EllipticCurve.ShortTwist
public import PaperLib.NumberTheory.ArithmeticFunction.PowerFree
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Papers.arxiv_2411_13526.CMRepresentatives

import PaperLib.NumberTheory.ClassNumberOne.RationalCM
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Tactic.IntervalCases
import Papers.arxiv_2411_13526.BrumerCount

/-!
# Fixed-$j$ Curve Counts, Cuspidal Cubics, and Natural Density of CM Elliptic Curves

Formalizes $k$-free integer counts, the secant parametrization and integral-point bounds on
cuspidal cubics $\mathcal{C}_a : y^2 = a x^3$, the thirteen-stratum decomposition of
$\mathcal{E}^{\mathrm{cm}}$, fixed-$j$ and total CM asymptotics,
$d(\mathcal{E}^{\mathrm{cm}}) = 0$ in $\mathcal{E}$, and $100\%$ concentration at $j = 0$ for
Barquero-Sanchez and Calvo-Monge (`arXiv:2411.13526`,
`Densities.tex`, lines 310–477, 701–938).

## Main declarations

- **Gegenbauer $k$-free bounds and cuspidal cubics**:
  `abs_kFreeCount_sub_le`, `isBigO_kFreeCount_sub`, `cuspidalCubic`, `cuspidalCubicInt`,
  `cuspidalCubicEquiv`, `cuspidalCubicRealEquiv`, `cuspidalCubicRatEquiv`,
  `cuspidalCubicInt_diophantine`, `abs_num_div_le_of_mem_cuspidalCubicInt`,
  `finite_cuspidalCubicInt_abs_le`, `ncard_cuspidalCubicInt_ne_zero_le`,
  `ncard_cuspidalCubicInt_le`, `isBigO_cuspidalCubicInt_ncard`.
- **CM curve decomposition and fixed-$j$ / total CM asymptotics**:
  `minimalShortCurvesOfJ_subset_cmMinimalShortCurves`, `cmMinimalShortCurves_eq_biUnion`,
  `cmMinimalShortCurvesLe_eq_biUnion`, `ncard_cmMinimalShortCurvesLe_eq_sum`,
  `ncard_minimalShortCurvesOfJLe_zero`, `isBigO_minimalShortCurvesOfJLe_zero_ncard_sub`,
  `ncard_minimalShortCurvesOfJLe_1728`, `isBigO_minimalShortCurvesOfJLe_1728_ncard_sub`,
  `j_shortCurve_eq_iff_mem_cuspidalCubicInt`, `shortCurve_mem_minimalShortCurvesOfJ_ne_iff`,
  `isBigO_minimalShortCurvesOfJLe_ne_ncard`, `isBigO_minimalShortCurvesOfJLe_ncard`,
  `isBigO_cmMinimalShortCurvesLe_ncard_sub`.
- **Natural density and errata counterexamples**:
  `hasCurveNaturalDensity_cmMinimalShortCurves`,
  `hasNaturalDensityIn_cmMinimalShortCurvesLe_zero`,
  `not_ncard_cuspidalCubicInt_le_two_mul_sigma_zero`,
  `not_isBigO_minimalShortCurvesOfJLe_1728_ncard_sub_sqrt_two`,
  `not_mem_cuspidalCubicInt_unscaled_table3`.

## Source correspondence

- `\label{thm:density-k-free-integers}`: `abs_kFreeCount_sub_le`, `isBigO_kFreeCount_sub`.
- `\label{fig:cuspidal-cubic}`, `\label{eq:cuspidal-diophantine}`,
  `\label{lemma:technical_lemma}`, `\label{eq:integral-points-bound}`,
  `\label{eq:bound_lemma_1}`: `cuspidalCubic`, `cuspidalCubicInt`, `cuspidalCubicEquiv`,
  `cuspidalCubicInt_diophantine`, `ncard_cuspidalCubicInt_ne_zero_le`,
  `ncard_cuspidalCubicInt_le`, `isBigO_cuspidalCubicInt_ncard`.
- `\label{eqn:decomposition_cm_elliptic_curves}`, `\label{eq:Ecm-decomposition}`:
  `cmMinimalShortCurves_eq_biUnion`, `ncard_cmMinimalShortCurvesLe_eq_sum`.
- `\label{thm:asymptotic-count-cm-elliptic-curves}`,
  `\label{theo:size_of_cm_elliptic_curves_j_inv}`: `ncard_minimalShortCurvesOfJLe_zero`,
  `ncard_minimalShortCurvesOfJLe_1728`, `isBigO_minimalShortCurvesOfJLe_ne_ncard`,
  `isBigO_minimalShortCurvesOfJLe_ncard`, `isBigO_cmMinimalShortCurvesLe_ncard_sub`.
- `\label{thm:density-of-cm-elliptic-curves}`, `\label{thm:density-j-0}`,
  `\label{theo:density_of_cm_elliptic_curves}`,
  `\label{theo:distribution_of_cm_elliptic_curves}`:
  `hasCurveNaturalDensity_cmMinimalShortCurves`,
  `hasNaturalDensityIn_cmMinimalShortCurvesLe_zero`.

## Formalization notes

- `(2.10)` (`\label{eq:integral-points-bound}`, `Densities.tex` lines 717–719):
  `cuspidalCubicInt_one_le_one`, `ncard_cuspidalCubicInt_one_le_one`,
  `not_ncard_cuspidalCubicInt_le_two_mul_sigma_zero` disprove the missing $+ 1$ cusp term at
  $p = q = T = 1$; repaired in `ncard_cuspidalCubicInt_ne_zero_le` and `ncard_cuspidalCubicInt_le`.
- `(2.24)` (`Densities.tex` lines 880–882): `two_div_two_rpow_two_thirds` and
  `not_isBigO_minimalShortCurvesOfJLe_1728_ncard_sub_sqrt_two` refute $2^{1/2}/\zeta(4)$ in
  place of $2^{1/3}/\zeta(4)$.
- `(2.25)` (`\label{eq:cuspidal-cubic}`, `Densities.tex` lines 890–892):
  `not_mem_cuspidalCubicInt_unscaled_table3` refutes $(1728 - 4j)/(27j)$ on $E_{-15,22}$;
  repaired in `j_shortCurve_eq_iff_mem_cuspidalCubicInt`.
-/

public section

namespace Papers.arxiv_2411_13526

open WeierstrassCurve
open scoped Asymptotics

/-! ### Counting $k$-free integers -/

/-- Explicit remainder bound for $Q_k(X)$ ($k \ge 2$, $X \ge 0$). -/
theorem abs_kFreeCount_sub_le {k : ℕ} {X : ℝ} (hk : 2 ≤ k) (hX : 0 ≤ X) :
    |(Nat.kFreeCount k X : ℝ) - X / (riemannZeta k).re| ≤
      ((2 * (k : ℝ) - 1) / ((k : ℝ) - 1)) * X ^ (1 / (k : ℝ)) :=
  Nat.abs_kFreeCount_sub_le hk hX

/-- Asymptotic formula $Q_k(X) = X / \zeta(k) + O(X^{1/k})$ for $k$-free integers ($k \ge 2$). -/
theorem isBigO_kFreeCount_sub {k : ℕ} (hk : 2 ≤ k) :
    (fun X : ℝ ↦ (Nat.kFreeCount k X : ℝ) - X / (riemannZeta k).re)
      =O[Filter.atTop] (fun X : ℝ ↦ X ^ (1 / (k : ℝ))) :=
  Nat.isBigO_kFreeCount_sub hk

/-! ### Secant parametrization and integral points on the cuspidal cubic $\mathcal{C}_a$ -/

/-- Affine cuspidal cubic locus $\mathcal{C}_a(R) = \{(x, y) \in R^2 \mid y^2 = a x^3\}$. -/
def cuspidalCubic {R : Type*} [CommRing R] (a : R) : Set (R × R) := {P | P.2 ^ 2 = a * P.1 ^ 3}
theorem cuspidalCubic_def {R : Type*} [CommRing R] (a : R) :
    cuspidalCubic a = {P : R × R | P.2 ^ 2 = a * P.1 ^ 3} := by rfl
@[simp, grind =] theorem mem_cuspidalCubic_iff {R : Type*} [CommRing R] {a : R} {P : R × R} :
    P ∈ cuspidalCubic a ↔ P.2 ^ 2 = a * P.1 ^ 3 := by rfl

/-- Integral points $\mathcal{C}_a(\mathbb{Z}) = \{(x_0, y_0) \mid y_0^2 = a x_0^3\}$. -/
def cuspidalCubicInt (a : ℚ) : Set (ℤ × ℤ) := {P | (P.2 : ℚ) ^ 2 = a * (P.1 : ℚ) ^ 3}
theorem cuspidalCubicInt_def (a : ℚ) :
    cuspidalCubicInt a = {P : ℤ × ℤ | (P.2 : ℚ) ^ 2 = a * (P.1 : ℚ) ^ 3} := by rfl
@[simp, grind =] theorem mem_cuspidalCubicInt_iff {a : ℚ} {P : ℤ × ℤ} :
    P ∈ cuspidalCubicInt a ↔ (P.2 : ℚ) ^ 2 = a * (P.1 : ℚ) ^ 3 := by rfl

/-- Secant intersection `(t x)^2 = a x^3 ↔ x = 0 ∨ x = t^2 / a` on $\mathcal{C}_a(K)$. -/
theorem secant_inter_cuspidalCubic_iff {K : Type*} [Field K] {a : K} (ha : a ≠ 0) (t x : K) :
    (t * x) ^ 2 = a * x ^ 3 ↔ x = 0 ∨ x = t ^ 2 / a := by
  refine ⟨fun h ↦ or_iff_not_imp_left.mpr fun hx ↦ ?_, ?_⟩
  · have hfac : x ^ 2 * (a * x - t ^ 2) = 0 := by
      rw [show x ^ 2 * (a * x - t ^ 2) = a * x ^ 3 - (t * x) ^ 2 by ring, sub_eq_zero.mpr h.symm]
    exact (mul_eq_zero.mp hfac).elim (fun hx2 ↦ absurd (eq_zero_of_pow_eq_zero hx2) hx)
      fun hax ↦ by rw [eq_div_iff ha, mul_comm]; exact sub_eq_zero.mp hax
  · rintro (rfl | rfl) <;> [simp; field_simp [ha]]

/-- Secant parametrization $K \simeq \mathcal{C}_a(K)$, $t \mapsto (t^2 / a, t^3 / a)$. -/
noncomputable def cuspidalCubicEquiv {K : Type*} [Field K] {a : K} (ha : a ≠ 0) :
    K ≃ cuspidalCubic a where
  toFun t := ⟨(t ^ 2 / a, t ^ 3 / a), by rw [mem_cuspidalCubic_iff]; dsimp; field_simp [ha]⟩
  invFun P := @ite K (P.1.1 = 0) (Classical.propDecidable _) 0 (P.1.2 / P.1.1)
  left_inv t := by
    dsimp; split_ifs with hx
    · by_contra ht; exact div_ne_zero (pow_ne_zero 2 (ne_comm.mp ht)) ha hx
    · have ht : t ≠ 0 := fun h0 ↦ hx (by simp [h0]); field_simp [ha, ht]
  right_inv := by
    rintro ⟨⟨x, y⟩, hP⟩; rw [mem_cuspidalCubic_iff] at hP; dsimp at hP ⊢
    ext <;> dsimp <;> split_ifs with hx
    · simp [hx]
    · rw [div_pow, div_div, div_eq_iff (mul_ne_zero (pow_ne_zero 2 hx) ha), hP]; ring
    · subst hx; simp [eq_zero_of_pow_eq_zero (by simpa using hP : y ^ 2 = 0)]
    · rw [div_pow, div_div, div_eq_iff (mul_ne_zero (pow_ne_zero 3 hx) ha),
        show y ^ 3 = y * y ^ 2 by ring, hP]; ring

@[simp] theorem cuspidalCubicEquiv_coe_apply {K : Type*} [Field K] {a : K} (ha : a ≠ 0) (t : K) :
    ((cuspidalCubicEquiv ha t : cuspidalCubic a) : K × K) = (t ^ 2 / a, t ^ 3 / a) := by rfl
theorem cuspidalCubicEquiv_symm_def {K : Type*} [Field K] {a : K} (ha : a ≠ 0) :
    ((cuspidalCubicEquiv ha).symm : cuspidalCubic a → K) =
      fun P ↦ @ite K (P.1.1 = 0) (Classical.propDecidable _) 0 (P.1.2 / P.1.1) := by rfl

/-- Inverse formula for `(cuspidalCubicEquiv ha).symm` when `K` has decidable equality. -/
theorem cuspidalCubicEquiv_symm_apply {K : Type*} [Field K] [DecidableEq K] {a : K} (ha : a ≠ 0)
    (P : cuspidalCubic a) :
    (cuspidalCubicEquiv ha).symm P = if P.1.1 = 0 then 0 else P.1.2 / P.1.1 := by
  rw [cuspidalCubicEquiv_symm_def]; dsimp; split_ifs <;> rfl

/-- Real secant parametrization $\varphi : \mathbb{R} \simeq \mathcal{C}_a(\mathbb{R})$. -/
noncomputable def cuspidalCubicRealEquiv {a : ℝ} (ha : a ≠ 0) : ℝ ≃ cuspidalCubic a :=
  cuspidalCubicEquiv ha
theorem cuspidalCubicRealEquiv_def {a : ℝ} (ha : a ≠ 0) :
    cuspidalCubicRealEquiv ha = cuspidalCubicEquiv ha := by rfl

/-- Rational parametrization $\widetilde{\varphi} : \mathbb{Q} \simeq \mathcal{C}_a(\mathbb{Q})$. -/
noncomputable def cuspidalCubicRatEquiv {a : ℚ} (ha : a ≠ 0) : ℚ ≃ cuspidalCubic a :=
  cuspidalCubicEquiv ha
theorem cuspidalCubicRatEquiv_def {a : ℚ} (ha : a ≠ 0) :
    cuspidalCubicRatEquiv ha = cuspidalCubicEquiv ha := by rfl

private lemma cast_natAbs_real (n : ℤ) : (n.natAbs : ℝ) = |(n : ℝ)| := by
  rw [Nat.cast_natAbs, Int.cast_abs]

private lemma rat_div_coprime_num_den {p q : ℤ} (hq : q ≠ 0) (hcop : Int.gcd p q = 1) :
    ((p : ℚ) / (q : ℚ)).den = q.natAbs ∧
      |(((p : ℚ) / (q : ℚ)).num * (((p : ℚ) / (q : ℚ)).den : ℤ) : ℝ)| = |(p * q : ℝ)| ∧
      ((((p : ℚ) / (q : ℚ)).num = p ∧ (((p : ℚ) / (q : ℚ)).den : ℤ) = q) ∨
        (((p : ℚ) / (q : ℚ)).num = -p ∧ (((p : ℚ) / (q : ℚ)).den : ℤ) = -q)) := by
  set a : ℚ := (p : ℚ) / (q : ℚ)
  have heq_int : a.num * q = p * (a.den : ℤ) := by
    exact_mod_cast (div_eq_div_iff (Nat.cast_ne_zero.mpr a.den_nz)
      (Int.cast_ne_zero.mpr hq)).mp (Rat.num_div_den a)
  have heq_nat : a.num.natAbs * q.natAbs = p.natAbs * a.den := by
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using congrArg Int.natAbs heq_int
  have hden : a.den = q.natAbs := Nat.dvd_antisymm
    (a.reduced.symm.dvd_of_dvd_mul_left ⟨p.natAbs, heq_nat.trans (mul_comm _ _)⟩)
    ((Nat.Coprime.symm hcop).dvd_of_dvd_mul_left ⟨a.num.natAbs, heq_nat.symm.trans (mul_comm _ _)⟩)
  have hnum : a.num.natAbs = p.natAbs :=
    Nat.mul_right_cancel (Int.natAbs_pos.mpr hq) (hden ▸ heq_nat)
  refine ⟨hden, by rw [Int.cast_natCast, abs_mul, Nat.abs_cast, ← cast_natAbs_real, hnum, hden,
    cast_natAbs_real, cast_natAbs_real, abs_mul], ?_⟩
  rcases le_or_gt 0 q with hq0 | hq0
  · have hd : (a.den : ℤ) = q := by rw [hden, Int.natAbs_of_nonneg hq0]
    exact Or.inl ⟨mul_right_cancel₀ hq (by rwa [hd] at heq_int), hd⟩
  · have hd : (a.den : ℤ) = -q := by rw [hden, Int.ofNat_natAbs_of_nonpos hq0.le]
    exact Or.inr ⟨mul_right_cancel₀ hq (by rw [hd] at heq_int; linarith), hd⟩

private lemma cuspidalCubicInt_intrinsic {a : ℚ} (ha : a ≠ 0) {x₀ y₀ : ℤ}
    (hP : (x₀, y₀) ∈ cuspidalCubicInt a) (hx₀ : x₀ ≠ 0) :
    let t₀ : ℚ := (y₀ : ℚ) / (x₀ : ℚ)
    (a.den : ℤ) * t₀.num ^ 2 = x₀ * a.num * (t₀.den : ℤ) ^ 2 ∧
      (a.den : ℤ) * t₀.num ^ 3 = y₀ * a.num * (t₀.den : ℤ) ^ 3 ∧
      t₀.den ^ 2 ∣ a.den ∧ t₀.den ∣ a.den ∧ t₀.num ≠ 0 := by
  set t₀ : ℚ := (y₀ : ℚ) / (x₀ : ℚ)
  rw [mem_cuspidalCubicInt_iff] at hP; dsimp at hP ⊢
  have hx₀_q : (x₀ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hx₀
  have ht2 : t₀ ^ 2 = a * (x₀ : ℚ) := by dsimp [t₀]; rw [div_pow, hP]; field_simp [hx₀_q]
  have ht3 : t₀ ^ 3 = a * (y₀ : ℚ) := by
    rw [show t₀ ^ 3 = t₀ ^ 2 * t₀ by ring, ht2]; dsimp [t₀]; field_simp [hx₀_q]
  rw [← Rat.num_div_den t₀, ← Rat.num_div_den a, div_pow, div_mul_eq_mul_div, div_eq_div_iff
    (pow_ne_zero 2 (Nat.cast_ne_zero.mpr t₀.den_nz)) (Nat.cast_ne_zero.mpr a.den_nz)] at ht2
  rw [← Rat.num_div_den t₀, ← Rat.num_div_den a, div_pow, div_mul_eq_mul_div, div_eq_div_iff
    (pow_ne_zero 3 (Nat.cast_ne_zero.mpr t₀.den_nz)) (Nat.cast_ne_zero.mpr a.den_nz)] at ht3
  have h1 : (a.den : ℤ) * t₀.num ^ 2 = x₀ * a.num * (t₀.den : ℤ) ^ 2 := by
    exact_mod_cast (by linear_combination ht2 :
      (a.den : ℚ) * (t₀.num : ℚ) ^ 2 = (x₀ : ℚ) * (a.num : ℚ) * (t₀.den : ℚ) ^ 2)
  have h2 : (a.den : ℤ) * t₀.num ^ 3 = y₀ * a.num * (t₀.den : ℤ) ^ 3 := by
    exact_mod_cast (by linear_combination ht3 :
      (a.den : ℚ) * (t₀.num : ℚ) ^ 3 = (y₀ : ℚ) * (a.num : ℚ) * (t₀.den : ℚ) ^ 3)
  have h1_nat : a.den * t₀.num.natAbs ^ 2 = (x₀ * a.num).natAbs * t₀.den ^ 2 := by
    simpa only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] using congrArg Int.natAbs h1
  have hdvd2 : t₀.den ^ 2 ∣ a.den := (t₀.reduced.symm.pow 2 2).dvd_of_dvd_mul_right
    ⟨(x₀ * a.num).natAbs, h1_nat.trans (mul_comm _ _)⟩
  refine ⟨h1, h2, hdvd2, (dvd_pow_self t₀.den (by decide : 2 ≠ 0)).trans hdvd2, fun hr0 ↦ ?_⟩
  rw [hr0, sq, mul_zero, mul_zero] at h1
  exact mul_ne_zero (mul_ne_zero hx₀ (Rat.num_ne_zero.mpr ha))
    (pow_ne_zero 2 (Int.natCast_ne_zero.mpr t₀.den_nz)) h1.symm

private lemma abs_num_div_le_intrinsic {a : ℚ} (ha : a ≠ 0) {x₀ y₀ : ℤ} {T : ℝ}
    (hP : (x₀, y₀) ∈ cuspidalCubicInt a) (hx₀ : x₀ ≠ 0) (hT : 0 ≤ T) (hxT : |(x₀ : ℝ)| ≤ T) :
    |(((y₀ : ℚ) / (x₀ : ℚ)).num : ℝ)| ≤
      Real.sqrt |(a.num * (a.den : ℤ) : ℝ)| * T ^ (1 / 2 : ℝ) := by
  obtain ⟨h1, -, -, hdvd, -⟩ := cuspidalCubicInt_intrinsic ha hP hx₀
  set t₀ : ℚ := (y₀ : ℚ) / (x₀ : ℚ)
  have hs_le : (t₀.den : ℝ) ≤ (a.den : ℝ) := by exact_mod_cast Nat.le_of_dvd a.pos hdvd
  have habs := congrArg abs (show ((a.den : ℤ) * t₀.num ^ 2 : ℝ) =
    (x₀ * a.num * (t₀.den : ℤ) ^ 2 : ℝ) by exact_mod_cast h1)
  push_cast at habs; simp only [abs_mul, abs_pow, Nat.abs_cast] at habs
  have hmul_le : (a.den : ℝ) * |(t₀.num : ℝ)| ^ 2 ≤
      (a.den : ℝ) * (|(a.num * (a.den : ℤ) : ℝ)| * T) := by
    rw [habs, Int.cast_natCast, abs_mul, Nat.abs_cast]
    exact (by gcongr : _ ≤ T * |(a.num : ℝ)| * (a.den : ℝ) ^ 2).trans_eq (by ring)
  refine (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, Real.sq_sqrt (abs_nonneg _), ← Real.rpow_natCast (T ^ _), ← Real.rpow_mul hT,
    show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one]
  exact le_of_mul_le_mul_left hmul_le (Nat.cast_pos.mpr a.pos)

/-- Diophantine reduction for nonzero integral points on $\mathcal{C}_{p/q}(\mathbb{Z})$. -/
theorem cuspidalCubicInt_diophantine {p q x₀ y₀ : ℤ} (hp : p ≠ 0) (hq : q ≠ 0)
    (hcop : Int.gcd p q = 1) (hP : (x₀, y₀) ∈ cuspidalCubicInt ((p : ℚ) / (q : ℚ)))
    (hx₀ : x₀ ≠ 0) :
    q * ((y₀ : ℚ) / (x₀ : ℚ)).num ^ 2 = x₀ * p * (((y₀ : ℚ) / (x₀ : ℚ)).den : ℤ) ^ 2 ∧
      q * ((y₀ : ℚ) / (x₀ : ℚ)).num ^ 3 = y₀ * p * (((y₀ : ℚ) / (x₀ : ℚ)).den : ℤ) ^ 3 ∧
      ((y₀ : ℚ) / (x₀ : ℚ)).den ^ 2 ∣ q.natAbs ∧
      ((y₀ : ℚ) / (x₀ : ℚ)).den ∣ q.natAbs ∧
      ((y₀ : ℚ) / (x₀ : ℚ)).num ≠ 0 := by
  have ha : (p : ℚ) / (q : ℚ) ≠ 0 := div_ne_zero (Int.cast_ne_zero.mpr hp) (Int.cast_ne_zero.mpr hq)
  obtain ⟨h1, h2, hdvd2, hdvd, hr_ne⟩ := cuspidalCubicInt_intrinsic ha hP hx₀
  obtain ⟨hden, -, ⟨hn, hd⟩ | ⟨hn, hd⟩⟩ := rat_div_coprime_num_den hq hcop <;>
    rw [hden] at hdvd2 hdvd <;> rw [hn, hd] at h1 h2
  · exact ⟨h1, h2, hdvd2, hdvd, hr_ne⟩
  · exact ⟨by linear_combination -h1, by linear_combination -h2, hdvd2, hdvd, hr_ne⟩

/-- Reduced-numerator bound $|r_0| \le \sqrt{|p q|} T^{1/2}$ on $\mathcal{C}_{p/q}(\mathbb{Z})$. -/
theorem abs_num_div_le_of_mem_cuspidalCubicInt {p q x₀ y₀ : ℤ} {T : ℝ} (hp : p ≠ 0) (hq : q ≠ 0)
    (hcop : Int.gcd p q = 1) (hP : (x₀, y₀) ∈ cuspidalCubicInt ((p : ℚ) / (q : ℚ)))
    (hx₀ : x₀ ≠ 0) (hT : 0 ≤ T) (hxT : |(x₀ : ℝ)| ≤ T) :
    |(((y₀ : ℚ) / (x₀ : ℚ)).num : ℝ)| ≤ Real.sqrt |(p * q : ℝ)| * T ^ (1 / 2 : ℝ) := by
  have ha : (p : ℚ) / (q : ℚ) ≠ 0 := div_ne_zero (Int.cast_ne_zero.mpr hp) (Int.cast_ne_zero.mpr hq)
  exact (rat_div_coprime_num_den hq hcop).2.1 ▸ abs_num_div_le_intrinsic ha hP hx₀ hT hxT

private lemma finite_and_ncard_ne_zero_intrinsic {a : ℚ} {T : ℝ} (ha : a ≠ 0) (hT : 0 ≤ T) :
    {P ∈ cuspidalCubicInt a | P.1 ≠ 0 ∧ |(P.1 : ℝ)| ≤ T}.Finite ∧
      ({P ∈ cuspidalCubicInt a | P.1 ≠ 0 ∧ |(P.1 : ℝ)| ≤ T}.ncard : ℝ) ≤
        2 * (ArithmeticFunction.sigma 0 a.den : ℝ) *
          Real.sqrt |(a.num * (a.den : ℤ) : ℝ)| * T ^ (1 / 2 : ℝ) := by
  let R : ℝ := Real.sqrt |(a.num * (a.den : ℤ) : ℝ)| * T ^ (1 / 2 : ℝ)
  let M : ℕ := ⌊R⌋₊
  let target : Finset (ℕ × ℤ) := a.den.divisors ×ˢ ((Finset.Icc (-(M : ℤ)) (M : ℤ)).erase 0)
  let f : ℤ × ℤ → ℕ × ℤ := fun P ↦ (((P.2 : ℚ) / (P.1 : ℚ)).den, ((P.2 : ℚ) / (P.1 : ℚ)).num)
  let S : Set (ℤ × ℤ) := {P ∈ cuspidalCubicInt a | P.1 ≠ 0 ∧ |(P.1 : ℝ)| ≤ T}
  have hmaps : Set.MapsTo f S (target : Set (ℕ × ℤ)) := by
    rintro ⟨x₀, y₀⟩ ⟨hP, hx₀, hxT⟩
    obtain ⟨-, -, -, hdvd, hr_ne⟩ := cuspidalCubicInt_intrinsic ha hP hx₀
    have hr_nat : ((y₀ : ℚ) / (x₀ : ℚ)).num.natAbs ≤ M := Nat.le_floor
      ((cast_natAbs_real _).trans_le (abs_num_div_le_intrinsic ha hP hx₀ hT hxT))
    simp only [Finset.mem_coe, target, Finset.mem_product, Nat.mem_divisors, Finset.mem_erase,
      Finset.mem_Icc, f]; exact ⟨⟨hdvd, a.den_nz⟩, hr_ne, by omega⟩
  have hinj : Set.InjOn f S := by
    rintro ⟨x₁, y₁⟩ ⟨hP₁, hx₁, -⟩ ⟨x₂, y₂⟩ ⟨hP₂, hx₂, -⟩ hfeq
    simp only [f, Prod.mk.injEq] at hfeq
    have ht_eq : (y₁ : ℚ) / (x₁ : ℚ) = (y₂ : ℚ) / (x₂ : ℚ) := by
      rw [← Rat.num_div_den ((y₁ : ℚ) / (x₁ : ℚ)), ← Rat.num_div_den ((y₂ : ℚ) / (x₂ : ℚ)),
        hfeq.1, hfeq.2]
    have hsymm := (cuspidalCubicRatEquiv ha).symm.injective (a₁ := ⟨(x₁, y₁), hP₁⟩)
      (a₂ := ⟨(x₂, y₂), hP₂⟩)
      (by simp [cuspidalCubicRatEquiv_def, cuspidalCubicEquiv_symm_apply, hx₁, hx₂, ht_eq])
    injection hsymm with hp; injection hp with hxq hyq
    exact Prod.ext (Int.cast_injective hxq) (Int.cast_injective hyq)
  have hncard : S.ncard ≤ 2 * ArithmeticFunction.sigma 0 a.den * M := by
    rw [← hinj.ncard_image, ← show target.card = 2 * ArithmeticFunction.sigma 0 a.den * M by
      rw [Finset.card_product, Finset.card_erase_of_mem (by rw [Finset.mem_Icc]; omega),
        Int.card_Icc, show ((M : ℤ) + 1 - -(M : ℤ)).toNat - 1 = 2 * M by omega,
        ← ArithmeticFunction.sigma_zero_apply]; ring, ← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard hmaps.image_subset target.finite_toSet
  refine ⟨target.finite_toSet.of_injOn hmaps hinj, (Nat.cast_le.mpr hncard).trans ?_⟩
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
  exact (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by positivity)).trans_eq
    (by dsimp [R]; ring)

private lemma cuspidalCubicInt_abs_le_eq_insert {a : ℚ} {T : ℝ} (hT : 0 ≤ T) :
    {P ∈ cuspidalCubicInt a | |(P.1 : ℝ)| ≤ T} =
      insert ((0 : ℤ), (0 : ℤ)) {P ∈ cuspidalCubicInt a | P.1 ≠ 0 ∧ |(P.1 : ℝ)| ≤ T} := by
  ext ⟨x, y⟩; simp only [Set.mem_ofPred_eq, mem_cuspidalCubicInt_iff, Set.mem_insert_iff,
    Prod.mk.injEq]
  refine ⟨fun ⟨hP, hxT⟩ ↦ ?_, fun h ↦ h.elim (by rintro ⟨rfl, rfl⟩; exact ⟨by norm_num, by simpa⟩)
    fun ⟨hP, _, hxT⟩ ↦ ⟨hP, hxT⟩⟩
  by_cases hx : x = 0
  · subst hx; exact Or.inl ⟨rfl, by simpa using hP⟩
  · exact Or.inr ⟨hP, hx, hxT⟩

/-- Finiteness of $\{(x_0, y_0) \in \mathcal{C}_a(\mathbb{Z}) \mid |x_0| \le T\}$ for $a \ne 0$. -/
theorem finite_cuspidalCubicInt_abs_le {a : ℚ} (ha : a ≠ 0) (T : ℝ) :
    {P ∈ cuspidalCubicInt a | |(P.1 : ℝ)| ≤ T}.Finite := by
  rcases lt_or_ge T 0 with hT | hT
  · exact Set.finite_empty.subset fun P ⟨_, hle⟩ ↦ False.elim (by linarith [abs_nonneg (P.1 : ℝ)])
  · rw [cuspidalCubicInt_abs_le_eq_insert hT]
    exact (finite_and_ncard_ne_zero_intrinsic ha hT).1.insert _

/-- Explicit points of $\mathcal{C}_1(\mathbb{Z})$ with $|x_0| \le 1$: $\{(0, 0), (1, \pm 1)\}$. -/
theorem cuspidalCubicInt_one_le_one :
    {P ∈ cuspidalCubicInt 1 | |(P.1 : ℝ)| ≤ 1} = {(0, 0), (1, 1), (1, -1)} := by
  ext ⟨x, y⟩; simp only [Set.mem_ofPred_eq, mem_cuspidalCubicInt_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff, Prod.mk.injEq]
  refine ⟨fun ⟨hP, hx⟩ ↦ ?_, fun h ↦ by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num⟩
  have hP_int : y ^ 2 = x ^ 3 := by rw [one_mul] at hP; exact_mod_cast hP
  have hx1 : -1 ≤ x := by exact_mod_cast (abs_le.mp hx).1
  have hx2 : x ≤ 1 := by exact_mod_cast (abs_le.mp hx).2
  interval_cases x
  · exfalso; linarith [sq_nonneg y, show y ^ 2 = -1 by simpa using hP_int]
  · exact Or.inl ⟨rfl, eq_zero_of_pow_eq_zero (by simpa using hP_int : y ^ 2 = 0)⟩
  · exact (sq_eq_one_iff.mp (by simpa using hP_int : y ^ 2 = 1)).elim
      (fun hy ↦ Or.inr (Or.inl ⟨rfl, hy⟩)) fun hy ↦ Or.inr (Or.inr ⟨rfl, hy⟩)

/-- Cardinality `#\{(x_0, y_0) \in \mathcal{C}_1(\mathbb{Z}) \mid |x_0| \le 1\} = 3`. -/
theorem ncard_cuspidalCubicInt_one_le_one :
    {P ∈ cuspidalCubicInt 1 | |(P.1 : ℝ)| ≤ 1}.ncard = 3 := by
  rw [cuspidalCubicInt_one_le_one, Set.ncard_insert_of_notMem (by simp), Set.ncard_pair (by decide)]

/-- Disproof of the unshifted $2 \sigma_0(|q|) \sqrt{|p q|} T^{1/2}$ bound on all integral points of
$\mathcal{C}_{p/q}(\mathbb{Z})$ at $p = q = 1, T = 1$ ($3 > 2$). -/
theorem not_ncard_cuspidalCubicInt_le_two_mul_sigma_zero :
    ¬ ∀ (p q : ℤ) (T : ℝ), p ≠ 0 → q ≠ 0 → Int.gcd p q = 1 → 0 < T →
      ({P ∈ cuspidalCubicInt ((p : ℚ) / (q : ℚ)) | |(P.1 : ℝ)| ≤ T}.ncard : ℝ) ≤
        2 * (ArithmeticFunction.sigma 0 q.natAbs : ℝ) * Real.sqrt |(p * q : ℝ)| *
          T ^ (1 / 2 : ℝ) := fun hall ↦ by
  have h1 := hall 1 1 1 one_ne_zero one_ne_zero (by decide) zero_lt_one
  rw [show ((1 : ℤ) : ℚ) / ((1 : ℤ) : ℚ) = 1 by norm_num, ncard_cuspidalCubicInt_one_le_one,
    show (1 : ℤ).natAbs = 1 from rfl, ArithmeticFunction.sigma_one] at h1; norm_num at h1

/-- Exact bound $2 \sigma_0(|q|) \sqrt{|p q|} T^{1/2}$ on nonzero integral points of
$\mathcal{C}_{p/q}(\mathbb{Z})$. -/
theorem ncard_cuspidalCubicInt_ne_zero_le {p q : ℤ} {T : ℝ} (hp : p ≠ 0) (hq : q ≠ 0)
    (hcop : Int.gcd p q = 1) (hT : 0 ≤ T) :
    ({P ∈ cuspidalCubicInt ((p : ℚ) / (q : ℚ)) | P.1 ≠ 0 ∧ |(P.1 : ℝ)| ≤ T}.ncard : ℝ) ≤
      2 * (ArithmeticFunction.sigma 0 q.natAbs : ℝ) * Real.sqrt |(p * q : ℝ)| *
        T ^ (1 / 2 : ℝ) := by
  have ha : (p : ℚ) / (q : ℚ) ≠ 0 := div_ne_zero (Int.cast_ne_zero.mpr hp) (Int.cast_ne_zero.mpr hq)
  have hbound := (finite_and_ncard_ne_zero_intrinsic ha hT).2
  obtain ⟨hden, habs, -⟩ := rat_div_coprime_num_den hq hcop
  rw [habs] at hbound; rwa [hden] at hbound

/-- Bound $1 + 2 \sigma_0(|q|) \sqrt{|p q|} T^{1/2}$ on all integral points of
$\mathcal{C}_{p/q}(\mathbb{Z})$ with $|x_0| \le T$. -/
theorem ncard_cuspidalCubicInt_le {p q : ℤ} {T : ℝ} (hp : p ≠ 0) (hq : q ≠ 0)
    (hcop : Int.gcd p q = 1) (hT : 0 ≤ T) :
    ({P ∈ cuspidalCubicInt ((p : ℚ) / (q : ℚ)) | |(P.1 : ℝ)| ≤ T}.ncard : ℝ) ≤
      1 + 2 * (ArithmeticFunction.sigma 0 q.natAbs : ℝ) * Real.sqrt |(p * q : ℝ)| *
        T ^ (1 / 2 : ℝ) := by
  have ha : (p : ℚ) / (q : ℚ) ≠ 0 := div_ne_zero (Int.cast_ne_zero.mpr hp) (Int.cast_ne_zero.mpr hq)
  rw [cuspidalCubicInt_abs_le_eq_insert hT, Set.ncard_insert_of_notMem (by simp)
    (finite_and_ncard_ne_zero_intrinsic ha hT).1, Nat.cast_add, Nat.cast_one, add_comm _ 1]
  exact add_le_add_right (ncard_cuspidalCubicInt_ne_zero_le hp hq hcop hT) 1

/-- Asymptotic $O(T^{1/2})$ bound on integral points of $\mathcal{C}_a(\mathbb{Z})$ ($a \ne 0$). -/
theorem isBigO_cuspidalCubicInt_ncard {a : ℚ} (ha : a ≠ 0) :
    (fun T : ℝ ↦ ({P ∈ cuspidalCubicInt a | |(P.1 : ℝ)| ≤ T}.ncard : ℝ))
      =O[Filter.atTop] (fun T : ℝ ↦ T ^ (1 / 2 : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound (1 + 2 * (ArithmeticFunction.sigma 0 a.den : ℝ) *
    Real.sqrt |(a.num * (a.den : ℤ) : ℝ)|) ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with T hT
  have hle := Rat.num_div_den a ▸ ncard_cuspidalCubicInt_le (Rat.num_ne_zero.mpr ha)
    (Int.natCast_ne_zero.mpr a.den_nz) a.reduced (zero_le_one.trans hT)
  rw [Int.natAbs_natCast] at hle
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  linarith [Real.one_le_rpow hT (by positivity : (0 : ℝ) ≤ 1 / 2)]

/-! ### Thirteen-stratum disjoint-union decomposition of $\mathcal{E}^{\mathrm{cm}}$ -/

/-- Inclusion $\mathcal{E}_j \subseteq \mathcal{E}^{\mathrm{cm}}$ for rational CM $j$-invariants. -/
theorem minimalShortCurvesOfJ_subset_cmMinimalShortCurves {j : ℚ} (hj : j ∈ cmJInvariants) :
    minimalShortCurvesOfJ j ⊆ cmMinimalShortCurves := by
  intro W hW; obtain ⟨hmin, rfl⟩ := mem_minimalShortCurvesOfJ_iff.mp hW
  have hEll : (W.baseChange ℚ).IsElliptic := (mem_minimalShortCurves_iff.mp hmin).2
  exact mem_cmMinimalShortCurves_iff.mpr ⟨hmin,
    WeierstrassCurve.hasGeometricCM_of_j_mem_rationalCMJInvariants _
      (cmJInvariants_eq_rationalCMJInvariants ▸ hj)⟩

/-- Disjoint decomposition $\mathcal{E}^{\mathrm{cm}} = \bigsqcup_{j \in \mathcal{J}^{\mathrm{cm}}}
\mathcal{E}_j$. -/
theorem cmMinimalShortCurves_eq_biUnion :
    cmMinimalShortCurves = ⋃ j ∈ cmJInvariants, minimalShortCurvesOfJ j := by
  ext W; simp only [Set.mem_iUnion]
  refine ⟨fun hW ↦ ?_, fun ⟨j, hj, hW⟩ ↦ minimalShortCurvesOfJ_subset_cmMinimalShortCurves hj hW⟩
  obtain ⟨hmin, hcm⟩ := mem_cmMinimalShortCurves_iff.mp hW
  have hEll : (W.baseChange ℚ).IsElliptic := (mem_minimalShortCurves_iff.mp hmin).2
  exact ⟨(W.baseChange ℚ).j,
    cmJInvariants_eq_rationalCMJInvariants ▸ (WeierstrassCurve.hasGeometricCM_rat_iff _).mp hcm,
    mem_minimalShortCurvesOfJ_iff.mpr ⟨hmin, rfl⟩⟩

/-- Bounded decomposition $\mathcal{E}^{\mathrm{cm}}(X) = \bigsqcup_j \mathcal{E}_j(X)$. -/
theorem cmMinimalShortCurvesLe_eq_biUnion (X : ℝ) :
    cmMinimalShortCurvesLe X = ⋃ j ∈ cmJInvariants, minimalShortCurvesOfJLe j X := by
  ext W; simp only [mem_cmMinimalShortCurvesLe_iff, cmMinimalShortCurves_eq_biUnion, Set.mem_iUnion,
    minimalShortCurvesOfJLe_eq_inter, Set.mem_inter_iff]
  exact ⟨fun ⟨hle, j, hj, hWj⟩ ↦ ⟨j, hj, hWj, hle⟩, fun ⟨j, hj, hWj, hle⟩ ↦ ⟨hle, j, hj, hWj⟩⟩

/-- Cardinality sum `#\mathcal{E}^{\mathrm{cm}}(X) = \sum_j #\mathcal{E}_j(X)`. -/
theorem ncard_cmMinimalShortCurvesLe_eq_sum (X : ℝ) : (cmMinimalShortCurvesLe X).ncard =
    ∑ j ∈ cmJInvariants, (minimalShortCurvesOfJLe j X).ncard := by
  rw [cmMinimalShortCurvesLe_eq_biUnion, ncard_biUnion_finset _ _
    ((pairwiseDisjoint_minimalShortCurvesOfJLe X).subset (Set.subset_univ _))
    (fun j _ ↦ finite_minimalShortCurvesOfJLe j X)]

/-! ### Fixed-$j$ and total CM asymptotic curve counts -/

private lemma mem_minimalShortCurvesOfJLe_iff_exists {j : ℚ} {X : ℝ} (hX : 0 ≤ X)
    {W : WeierstrassCurve ℤ} :
    W ∈ minimalShortCurvesOfJLe j X ↔ ∃ A B : ℤ, shortCurve A B = W ∧
      shortCurve A B ∈ minimalShortCurvesOfJ j ∧
      |(A : ℝ)| ≤ X ^ (1 / 3 : ℝ) / 2 ^ (2 / 3 : ℝ) ∧
      |(B : ℝ)| ≤ X ^ (1 / 2 : ℝ) / 3 ^ (3 / 2 : ℝ) := by
  rw [mem_minimalShortCurvesOfJLe_iff]
  refine ⟨fun ⟨hWj, hle⟩ ↦ ?_, fun ⟨A, B, hW, hWj, hA, hB⟩ ↦ ?_⟩
  · have hS : W.IsShortNF := (mem_minimalShortCurves_iff.mp
      (minimalShortCurvesOfJ_subset_minimalShortCurves j hWj)).1.isShortNF
    have hW_eq : shortCurve W.a₄ W.a₆ = W := W.shortCurve_a₄_a₆
    rw [← hW_eq, shortEquationHeight_shortCurve_le_iff hX] at hle
    exact ⟨W.a₄, W.a₆, hW_eq, hW_eq.symm ▸ hWj, hle.1, hle.2⟩
  · subst hW; exact ⟨hWj, (shortEquationHeight_shortCurve_le_iff hX).mpr ⟨hA, hB⟩⟩

private lemma isBigO_two_mul_kFreeCount_rpow (k : ℕ) (a c e : ℝ) (hk : 2 ≤ k) (hc : 0 < c)
    (hae : a * (1 / (k : ℝ)) = e) :
    (fun X : ℝ ↦ ((2 * Nat.kFreeCount k (X ^ a / c) : ℕ) : ℝ) -
      (2 / (c * (riemannZeta k).re)) * X ^ a) =O[Filter.atTop] (fun X : ℝ ↦ X ^ e) := by
  refine Asymptotics.IsBigO.of_bound (6 / c ^ (1 / (k : ℝ))) ?_
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with X hX
  let Y : ℝ := X ^ a / c
  have hY : Y ^ (1 / (k : ℝ)) = X ^ e / c ^ (1 / (k : ℝ)) := by
    dsimp [Y]; rw [Real.div_rpow (by positivity) hc.le, ← Real.rpow_mul hX, hae]
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), Nat.cast_mul, Nat.cast_ofNat,
    show (2 : ℝ) * (Nat.kFreeCount k Y : ℝ) - 2 / (c * (riemannZeta k).re) * X ^ a =
      2 * ((Nat.kFreeCount k Y : ℝ) - Y / (riemannZeta k).re) by dsimp [Y]; ring,
    abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2)]
  exact (mul_le_mul_of_nonneg_left (Nat.abs_kFreeCount_sub_le_three_mul hk (by positivity))
    (by norm_num)).trans_eq (by rw [hY]; ring)

private lemma shortCurve_mem_minimalShortCurvesOfJ_zero_iff {A B : ℤ} :
    shortCurve A B ∈ minimalShortCurvesOfJ 0 ↔ A = 0 ∧ Int.IsKFree 6 B := by
  rw [shortCurve_mem_minimalShortCurvesOfJ_iff, shortCurve_mem_minimalShortCurves_iff]
  refine ⟨fun ⟨⟨hprim, hΔ⟩, hj⟩ ↦ ?_, fun ⟨hA, hB⟩ ↦ ?_⟩
  · have h427_q : 4 * (A : ℚ) ^ 3 + 27 * (B : ℚ) ^ 2 ≠ 0 := by
      exact_mod_cast (fun h0 ↦ hΔ (by rw [h0, mul_zero]) : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    have hA0 : A = 0 := Int.cast_injective <| eq_zero_of_pow_eq_zero <|
      (mul_eq_zero.mp ((div_eq_zero_iff.mp hj).resolve_right h427_q)).resolve_left (by norm_num)
    subst hA0; exact ⟨rfl, Int.isKFree_iff.mpr fun ℓ hℓ hdvd ↦ hprim ℓ hℓ ⟨dvd_zero _, hdvd⟩⟩
  · subst hA; refine ⟨⟨fun ℓ hℓ hdvd ↦ Int.isKFree_iff.mp hB ℓ hℓ hdvd.2, ?_⟩, by simp⟩
    have := sq_pos_of_ne_zero hB.ne_zero; omega

/-- Exact Eisenstein count `#\mathcal{E}_0(X) = 2 Q_6(X^{1/2} / 3^{3/2})` for $X \ge 0$. -/
theorem ncard_minimalShortCurvesOfJLe_zero {X : ℝ} (hX : 0 ≤ X) :
    (minimalShortCurvesOfJLe 0 X).ncard =
      2 * Nat.kFreeCount 6 (X ^ (1 / 2 : ℝ) / 3 ^ (3 / 2 : ℝ)) := by
  let S : Set ℤ := {B : ℤ | Int.IsKFree 6 B ∧ |(B : ℝ)| ≤ X ^ (1 / 2 : ℝ) / 3 ^ (3 / 2 : ℝ)}
  have heq : minimalShortCurvesOfJLe 0 X = (fun B : ℤ ↦ shortCurve 0 B) '' S := by
    ext W; rw [mem_minimalShortCurvesOfJLe_iff_exists hX]
    simp only [Set.mem_image, S, Set.mem_ofPred_eq, shortCurve_mem_minimalShortCurvesOfJ_zero_iff]
    exact ⟨fun ⟨A, B, hW, ⟨hA, hB⟩, _, hBle⟩ ↦ ⟨B, ⟨hB, hBle⟩, hA ▸ hW⟩,
      fun ⟨B, ⟨hB, hBle⟩, hW⟩ ↦ ⟨0, B, hW, ⟨rfl, hB⟩, by rw [Int.cast_zero, abs_zero]; positivity,
        hBle⟩⟩
  rw [heq, Set.ncard_image_of_injective S (fun _ _ h ↦ (shortCurve_int_inj.mp h).2),
    Nat.ncard_setOf_int_isKFree_and_abs_le]

/-- Asymptotic count `#\mathcal{E}_0(X) = \frac{2}{3^{3/2} \zeta(6)} X^{1/2} + O(X^{1/12})`. -/
theorem isBigO_minimalShortCurvesOfJLe_zero_ncard_sub :
    (fun X : ℝ ↦ ((minimalShortCurvesOfJLe 0 X).ncard : ℝ) -
      (2 / (3 ^ (3 / 2 : ℝ) * (riemannZeta 6).re)) * X ^ (1 / 2 : ℝ))
      =O[Filter.atTop] (fun X : ℝ ↦ X ^ (1 / 12 : ℝ)) := by
  refine (isBigO_two_mul_kFreeCount_rpow 6 (1 / 2) (3 ^ (3 / 2 : ℝ)) (1 / 12) (by decide)
    (by positivity) (by norm_num)).congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with X hX
  rw [ncard_minimalShortCurvesOfJLe_zero hX]; norm_num

private lemma shortCurve_mem_minimalShortCurvesOfJ_1728_iff {A B : ℤ} :
    shortCurve A B ∈ minimalShortCurvesOfJ 1728 ↔ Int.IsKFree 4 A ∧ B = 0 := by
  rw [shortCurve_mem_minimalShortCurvesOfJ_iff, shortCurve_mem_minimalShortCurves_iff]
  refine ⟨fun ⟨⟨hprim, hΔ⟩, hj⟩ ↦ ?_, fun ⟨hA, hB⟩ ↦ ?_⟩
  · have h427_q : 4 * (A : ℚ) ^ 3 + 27 * (B : ℚ) ^ 2 ≠ 0 := by
      exact_mod_cast (fun h0 ↦ hΔ (by rw [h0, mul_zero]) : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    have heq := (div_eq_iff h427_q).mp hj
    have hB0 : B = 0 := Int.cast_injective (eq_zero_of_pow_eq_zero (by linarith : (B : ℚ) ^ 2 = 0))
    subst hB0; exact ⟨Int.isKFree_iff.mpr fun ℓ hℓ hdvd ↦ hprim ℓ hℓ ⟨hdvd, dvd_zero _⟩, rfl⟩
  · subst hB; have hA_q : (A : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hA.ne_zero
    refine ⟨⟨fun ℓ hℓ hdvd ↦ Int.isKFree_iff.mp hA ℓ hℓ hdvd.1, ?_⟩, by field_simp [hA_q]; ring⟩
    have := pow_ne_zero 3 hA.ne_zero; omega

/-- Exact Gaussian count `#\mathcal{E}_{1728}(X) = 2 Q_4(X^{1/3} / 2^{2/3})` for $X \ge 0$. -/
theorem ncard_minimalShortCurvesOfJLe_1728 {X : ℝ} (hX : 0 ≤ X) :
    (minimalShortCurvesOfJLe 1728 X).ncard =
      2 * Nat.kFreeCount 4 (X ^ (1 / 3 : ℝ) / 2 ^ (2 / 3 : ℝ)) := by
  let S : Set ℤ := {A : ℤ | Int.IsKFree 4 A ∧ |(A : ℝ)| ≤ X ^ (1 / 3 : ℝ) / 2 ^ (2 / 3 : ℝ)}
  have heq : minimalShortCurvesOfJLe 1728 X = (fun A : ℤ ↦ shortCurve A 0) '' S := by
    ext W; rw [mem_minimalShortCurvesOfJLe_iff_exists hX]
    simp only [Set.mem_image, S, Set.mem_ofPred_eq, shortCurve_mem_minimalShortCurvesOfJ_1728_iff]
    exact ⟨fun ⟨A, B, hW, ⟨hA, hB⟩, hAle, _⟩ ↦ ⟨A, ⟨hA, hAle⟩, hB ▸ hW⟩,
      fun ⟨A, ⟨hA, hAle⟩, hW⟩ ↦ ⟨A, 0, hW, ⟨hA, rfl⟩, hAle, by
        rw [Int.cast_zero, abs_zero]; positivity⟩⟩
  rw [heq, Set.ncard_image_of_injective S (fun _ _ h ↦ (shortCurve_int_inj.mp h).1),
    Nat.ncard_setOf_int_isKFree_and_abs_le]

/-- Identity $2 / 2^{2/3} = 2^{1/3}$ and inequality $2^{1/3} \ne 2^{1/2}$ over $\mathbb{R}$. -/
theorem two_div_two_rpow_two_thirds :
    (2 : ℝ) / 2 ^ (2 / 3 : ℝ) = 2 ^ (1 / 3 : ℝ) ∧ (2 : ℝ) ^ (1 / 3 : ℝ) ≠ 2 ^ (1 / 2 : ℝ) :=
  ⟨by rw [div_eq_iff (by positivity), ← Real.rpow_add (by positivity)]; norm_num,
    (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)).ne⟩

/-- Asymptotic count `#\mathcal{E}_{1728}(X) = \frac{2^{1/3}}{\zeta(4)} X^{1/3} + O(X^{1/12})`. -/
theorem isBigO_minimalShortCurvesOfJLe_1728_ncard_sub :
    (fun X : ℝ ↦ ((minimalShortCurvesOfJLe 1728 X).ncard : ℝ) -
      (2 ^ (1 / 3 : ℝ) / (riemannZeta 4).re) * X ^ (1 / 3 : ℝ))
      =O[Filter.atTop] (fun X : ℝ ↦ X ^ (1 / 12 : ℝ)) := by
  refine (isBigO_two_mul_kFreeCount_rpow 4 (1 / 3) (2 ^ (2 / 3 : ℝ)) (1 / 12) (by decide)
    (by positivity) (by norm_num)).congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with X hX
  rw [ncard_minimalShortCurvesOfJLe_1728 hX, ← two_div_two_rpow_two_thirds.1,
    show ((4 : ℕ) : ℂ) = 4 by norm_num]; ring

private lemma tendsto_div_rpow_of_sub_isBigO {g : ℝ → ℝ} {c a b : ℝ} (hab : a < b)
    (hf : (fun X : ℝ ↦ g X - c * X ^ b) =O[Filter.atTop] (fun X : ℝ ↦ X ^ a)) :
    Filter.Tendsto (fun X : ℝ ↦ g X / X ^ b) Filter.atTop (nhds c) := by
  obtain ⟨C, hC⟩ := hf.bound
  have hrem : Filter.Tendsto (fun X : ℝ ↦ (g X - c * X ^ b) / X ^ b) Filter.atTop (nhds 0) := by
    refine (Asymptotics.IsBigO.of_bound (max C 0) ?_).trans_tendsto
      (tendsto_rpow_neg_atTop (sub_pos.mpr hab))
    filter_upwards [hC, Filter.eventually_ge_atTop (1 : ℝ)] with X hCX hX1
    have hX : 0 < X := zero_lt_one.trans_le hX1
    have hXb : 0 < X ^ b := Real.rpow_pos_of_pos hX b
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), abs_div, abs_of_nonneg hXb.le,
      div_le_iff₀ hXb]
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hX.le a)] at hCX
    exact (hCX.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity))).trans_eq
      (by rw [mul_assoc, ← Real.rpow_add hX, show -(b - a) + b = a by ring])
  have hsum : Filter.Tendsto (fun X : ℝ ↦ c + (g X - c * X ^ b) / X ^ b) Filter.atTop (nhds c) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := c)).add hrem
  refine hsum.congr' ?_; filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with X hX
  have hXb : X ^ b ≠ 0 := (Real.rpow_pos_of_pos (zero_lt_one.trans_le hX) _).ne'
  field_simp [hXb]; ring

/-- Disproof of the `(2^{1/2} / \zeta(4)) X^{1/3}` asymptotic with `O(X^{1/12})` remainder on
`minimalShortCurvesOfJLe 1728`. -/
theorem not_isBigO_minimalShortCurvesOfJLe_1728_ncard_sub_sqrt_two :
    ¬ ((fun X : ℝ ↦ ((minimalShortCurvesOfJLe 1728 X).ncard : ℝ) -
        (2 ^ (1 / 2 : ℝ) / (riemannZeta 4).re) * X ^ (1 / 3 : ℝ))
      =O[Filter.atTop] (fun X : ℝ ↦ X ^ (1 / 12 : ℝ))) := fun hbad ↦ by
  have h1 :=
    tendsto_div_rpow_of_sub_isBigO (by norm_num) isBigO_minimalShortCurvesOfJLe_1728_ncard_sub
  have h2 := tendsto_div_rpow_of_sub_isBigO (by norm_num) hbad
  have hzeta : (riemannZeta 4).re ≠ 0 := by
    have hpos := riemannZeta_re_pos_of_one_lt (by norm_num : (1 : ℝ) < 4)
    rw [show ((4 : ℝ) : ℂ) = 4 by norm_num] at hpos
    exact hpos.ne'
  exact two_div_two_rpow_two_thirds.2 ((div_left_inj₀ hzeta).mp (tendsto_nhds_unique h1 h2))

/-- Reduction of $j(E_{A, B}) = j$ ($j \ne 0, 1728$) to $\mathcal{C}_{4(1728 - j)/(27 j)}$. -/
theorem j_shortCurve_eq_iff_mem_cuspidalCubicInt {j : ℚ} {A B : ℤ} (hj0 : j ≠ 0)
    (hj1728 : j ≠ 1728) (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) :
    6912 * (A : ℚ) ^ 3 / (4 * (A : ℚ) ^ 3 + 27 * (B : ℚ) ^ 2) = j ↔
      A ≠ 0 ∧ B ≠ 0 ∧ (A, B) ∈ cuspidalCubicInt (4 * (1728 - j) / (27 * j)) := by
  have hΔ_q : 4 * (A : ℚ) ^ 3 + 27 * (B : ℚ) ^ 2 ≠ 0 := by exact_mod_cast hΔ
  have h27j : 27 * j ≠ 0 := mul_ne_zero (by norm_num) hj0
  rw [div_eq_iff hΔ_q, mem_cuspidalCubicInt_iff]; dsimp
  refine ⟨fun heq ↦ ?_, fun ⟨_, _, hmem⟩ ↦ ?_⟩
  · have hA : A ≠ 0 := fun hA0 ↦ by
      subst hA0; simp only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero, zero_add] at heq hΔ_q; exact mul_ne_zero hj0 hΔ_q heq.symm
    have hB : B ≠ 0 := fun hB0 ↦ by
      subst hB0; have hA_q : (A : ℚ) ^ 3 ≠ 0 := pow_ne_zero 3 (Int.cast_ne_zero.mpr hA)
      exact hj1728 (by linarith [mul_right_cancel₀ hA_q (by linear_combination -heq :
        4 * j * (A : ℚ) ^ 3 = 6912 * (A : ℚ) ^ 3)])
    exact ⟨hA, hB, by rw [div_mul_eq_mul_div, eq_div_iff h27j]; linear_combination -heq⟩
  · rw [div_mul_eq_mul_div, eq_div_iff h27j] at hmem; linear_combination -hmem

/-- Criterion for $E_{A, B} \in \mathcal{E}_j$ ($j \ne 0, 1728$) via `cuspidalCubicInt`. -/
theorem shortCurve_mem_minimalShortCurvesOfJ_ne_iff {j : ℚ} {A B : ℤ} (hj0 : j ≠ 0)
    (hj1728 : j ≠ 1728) :
    shortCurve A B ∈ minimalShortCurvesOfJ j ↔
      shortCurve A B ∈ minimalShortCurves ∧ A ≠ 0 ∧ B ≠ 0 ∧
        (A, B) ∈ cuspidalCubicInt (4 * (1728 - j) / (27 * j)) := by
  rw [shortCurve_mem_minimalShortCurvesOfJ_iff]
  exact and_congr_right fun hmin ↦ j_shortCurve_eq_iff_mem_cuspidalCubicInt hj0 hj1728 fun h0 ↦
    (shortCurve_mem_minimalShortCurves_iff.mp hmin).2 (by rw [h0]; ring)

/-- Counterexample on $E_{-15, 22} \in \mathcal{E}_{54000}$ to the unscaled cuspidal-cubic
coefficient $(1728 - 4 j) / (27 j)$. -/
theorem not_mem_cuspidalCubicInt_unscaled_table3 :
    shortCurve (-15) 22 ∈ minimalShortCurvesOfJ 54000 ∧
      ((-15 : ℤ), (22 : ℤ)) ∉ cuspidalCubicInt ((1728 - 4 * (54000 : ℚ)) / (27 * 54000)) :=
  ⟨by simpa [table3Entries_def] using shortCurve_table3Entries_mem_minimalShortCurvesOfJ 1,
    by rw [mem_cuspidalCubicInt_iff]; norm_num⟩

/-- Upper bound `#\mathcal{E}_j(X) = O(X^{1/6})` for $j \ne 0, 1728$. -/
theorem isBigO_minimalShortCurvesOfJLe_ne_ncard {j : ℚ} (hj0 : j ≠ 0) (hj1728 : j ≠ 1728) :
    (fun X : ℝ ↦ ((minimalShortCurvesOfJLe j X).ncard : ℝ))
      =O[Filter.atTop] (fun X : ℝ ↦ X ^ (1 / 6 : ℝ)) := by
  let a : ℚ := 4 * (1728 - j) / (27 * j)
  have ha : a ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hj1728.symm))
    (mul_ne_zero (by norm_num) hj0)
  refine Asymptotics.IsBigO.of_bound (2 * (ArithmeticFunction.sigma 0 a.den : ℝ) *
    Real.sqrt |(a.num * (a.den : ℤ) : ℝ)| / 2 ^ (1 / 3 : ℝ)) ?_
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with X hX
  let T : ℝ := X ^ (1 / 3 : ℝ) / 2 ^ (2 / 3 : ℝ)
  let S_pts : Set (ℤ × ℤ) := {P ∈ cuspidalCubicInt a | P.1 ≠ 0 ∧ |(P.1 : ℝ)| ≤ T}
  obtain ⟨hfin, hbound⟩ := finite_and_ncard_ne_zero_intrinsic ha (by positivity : 0 ≤ T)
  have hsub : minimalShortCurvesOfJLe j X ⊆ (fun P : ℤ × ℤ ↦ shortCurve P.1 P.2) '' S_pts := by
    intro W hW; obtain ⟨A, B, rfl, hWj, hA, -⟩ := (mem_minimalShortCurvesOfJLe_iff_exists hX).mp hW
    rw [shortCurve_mem_minimalShortCurvesOfJ_ne_iff hj0 hj1728] at hWj
    exact ⟨(A, B), ⟨hWj.2.2.2, hWj.2.1, hA⟩, rfl⟩
  have hncard_le : (minimalShortCurvesOfJLe j X).ncard ≤ S_pts.ncard :=
    Set.ncard_image_of_injective S_pts (fun (P₁ P₂ : ℤ × ℤ) h ↦
      Prod.ext (shortCurve_int_inj.mp h).1 (shortCurve_int_inj.mp h).2) ▸
      Set.ncard_le_ncard hsub (hfin.image _)
  have hT : T ^ (1 / 2 : ℝ) = X ^ (1 / 6 : ℝ) / 2 ^ (1 / 3 : ℝ) := by
    dsimp [T]; rw [Real.div_rpow (by positivity) (by positivity), ← Real.rpow_mul hX,
      ← Real.rpow_mul (by positivity)]; norm_num
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  exact (Nat.cast_le.mpr hncard_le).trans (hbound.trans_eq (by rw [hT]; ring))

private lemma isBigO_rpow_of_le {a b : ℝ} (hab : a ≤ b) :
    (fun X : ℝ ↦ X ^ a) =O[Filter.atTop] (fun X : ℝ ↦ X ^ b) := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with X hX
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hX) _),
    Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hX) _), one_mul]
  exact Real.rpow_le_rpow_of_exponent_le hX hab

private lemma isBigO_of_sub_isBigO_rpow {g : ℝ → ℝ} {c a b : ℝ} (hab : a ≤ b)
    (h : (fun X : ℝ ↦ g X - c * X ^ b) =O[Filter.atTop] (fun X : ℝ ↦ X ^ a)) :
    g =O[Filter.atTop] (fun X : ℝ ↦ X ^ b) := by
  simpa only [Pi.add_apply, sub_add_cancel] using (h.trans (isBigO_rpow_of_le hab)).add
    ((Asymptotics.isBigO_refl (fun X : ℝ ↦ X ^ b) Filter.atTop).const_mul_left c)

/-- Fixed-$j$ upper bound `#\mathcal{E}_j(X) = O(X^{1 / m(j)})` as $X \to \infty$. -/
theorem isBigO_minimalShortCurvesOfJLe_ncard (j : ℚ) :
    (fun X : ℝ ↦ ((minimalShortCurvesOfJLe j X).ncard : ℝ))
      =O[Filter.atTop] (fun X : ℝ ↦ X ^ (1 / (WeierstrassCurve.twistHeightExp j : ℝ))) := by
  by_cases hj0 : j = 0
  · subst hj0; rw [WeierstrassCurve.twistHeightExp_zero]; norm_num
    exact isBigO_of_sub_isBigO_rpow (by norm_num) isBigO_minimalShortCurvesOfJLe_zero_ncard_sub
  · by_cases hj1728 : j = 1728
    · subst hj1728; rw [WeierstrassCurve.twistHeightExp_1728 (by norm_num)]; norm_num
      exact isBigO_of_sub_isBigO_rpow (by norm_num) isBigO_minimalShortCurvesOfJLe_1728_ncard_sub
    · rw [WeierstrassCurve.twistHeightExp_of_ne hj0 hj1728]; norm_num
      exact isBigO_minimalShortCurvesOfJLe_ne_ncard hj0 hj1728

/-- Asymptotic count for `#\mathcal{E}^{\mathrm{cm}}(X)` up to error $O(X^{1/6})$. -/
theorem isBigO_cmMinimalShortCurvesLe_ncard_sub :
    (fun X : ℝ ↦ ((cmMinimalShortCurvesLe X).ncard : ℝ) -
      ((2 / (3 ^ (3 / 2 : ℝ) * (riemannZeta 6).re)) * X ^ (1 / 2 : ℝ) +
        (2 ^ (1 / 3 : ℝ) / (riemannZeta 4).re) * X ^ (1 / 3 : ℝ)))
      =O[Filter.atTop] (fun X : ℝ ↦ X ^ (1 / 6 : ℝ)) := by
  let S_rem : Finset ℚ := (cmJInvariants.erase 0).erase 1728
  let c₀ : ℝ := 2 / (3 ^ (3 / 2 : ℝ) * (riemannZeta 6).re)
  let c₁ : ℝ := 2 ^ (1 / 3 : ℝ) / (riemannZeta 4).re
  have h1728 : (1728 : ℚ) ∈ cmJInvariants.erase 0 :=
    Finset.mem_erase.mpr ⟨by norm_num, mem_cmJInvariants_1728⟩
  have hdecomp : ∀ X : ℝ, ((cmMinimalShortCurvesLe X).ncard : ℝ) -
      (c₀ * X ^ (1 / 2 : ℝ) + c₁ * X ^ (1 / 3 : ℝ)) =
      ((((minimalShortCurvesOfJLe 0 X).ncard : ℝ) - c₀ * X ^ (1 / 2 : ℝ)) +
        (((minimalShortCurvesOfJLe 1728 X).ncard : ℝ) - c₁ * X ^ (1 / 3 : ℝ))) +
      ∑ j ∈ S_rem, ((minimalShortCurvesOfJLe j X).ncard : ℝ) := fun X ↦ by
    have hsum := congrArg (Nat.cast (R := ℝ)) (ncard_cmMinimalShortCurvesLe_eq_sum X)
    rw [Nat.cast_sum, ← Finset.add_sum_erase _ _ zero_mem_cmJInvariants,
      ← Finset.add_sum_erase _ _ h1728] at hsum; rw [hsum]; dsimp [S_rem]; ring
  dsimp only [c₀, c₁] at hdecomp; simp_rw [hdecomp]
  refine ((isBigO_minimalShortCurvesOfJLe_zero_ncard_sub.trans
    (isBigO_rpow_of_le (by norm_num))).add (isBigO_minimalShortCurvesOfJLe_1728_ncard_sub.trans
    (isBigO_rpow_of_le (by norm_num)))).add ?_
  rw [show (fun X : ℝ ↦ ∑ j ∈ S_rem, ((minimalShortCurvesOfJLe j X).ncard : ℝ)) =
    ∑ j ∈ S_rem, fun X : ℝ ↦ ((minimalShortCurvesOfJLe j X).ncard : ℝ) by ext X; simp]
  exact Asymptotics.IsBigO.sum fun j hj ↦ by
    simp only [S_rem, Finset.mem_erase] at hj
    exact isBigO_minimalShortCurvesOfJLe_ne_ncard hj.2.1 hj.1

/-! ### Zero natural density of $\mathcal{E}^{\mathrm{cm}}$ and $100\%$ concentration at $j = 0$ -/

private lemma eisensteinMainConst_pos : 0 < 2 / (3 ^ (3 / 2 : ℝ) * (riemannZeta 6).re) := by
  have := riemannZeta_re_pos_of_one_lt (by norm_num : (1 : ℝ) < 6)
  rw [show ((6 : ℝ) : ℂ) = 6 by norm_num] at this; positivity

private lemma tendsto_ncard_cmMinimalShortCurvesLe_div_rpow :
    Filter.Tendsto (fun X : ℝ ↦ ((cmMinimalShortCurvesLe X).ncard : ℝ) / X ^ (1 / 2 : ℝ))
      Filter.atTop (nhds (2 / (3 ^ (3 / 2 : ℝ) * (riemannZeta 6).re))) := by
  refine tendsto_div_rpow_of_sub_isBigO (a := 1 / 3) (by norm_num) ?_
  have h1 := isBigO_cmMinimalShortCurvesLe_ncard_sub.trans
    (isBigO_rpow_of_le (by norm_num : (1 / 6 : ℝ) ≤ 1 / 3))
  have h2 := (Asymptotics.isBigO_refl (fun X : ℝ ↦ X ^ (1 / 3 : ℝ)) Filter.atTop).const_mul_left
    (2 ^ (1 / 3 : ℝ) / (riemannZeta 4).re)
  simpa only [Pi.add_apply, sub_add_eq_sub_sub, sub_add_cancel] using h1.add h2

/-- Zero limit `#\mathcal{E}^{\mathrm{cm}}(X) / #\mathcal{E}(X) \to 0`. -/
theorem tendsto_ncard_cmMinimalShortCurvesLe_div :
    Filter.Tendsto
      (fun X : ℝ ↦ ((cmMinimalShortCurvesLe X).ncard : ℝ) / ((minimalShortCurvesLe X).ncard : ℝ))
      Filter.atTop (nhds 0) := by
  have hquot := tendsto_ncard_cmMinimalShortCurvesLe_div_rpow.div
    tendsto_ncard_minimalShortCurvesLe_div_rpow_brumerMainConst brumerMainConst_pos.ne'
  have hprod := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).mul hquot
  rw [zero_mul] at hprod; refine hprod.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (4 : ℝ)] with X hX
  dsimp only [Pi.div_apply]; have hX_pos : 0 < X := by linarith
  have hX12 : X ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hX_pos _).ne'
  have hX56 : X ^ (5 / 6 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hX_pos _).ne'
  have hE : ((minimalShortCurvesLe X).ncard : ℝ) ≠ 0 := by
    exact_mod_cast (ncard_minimalShortCurvesLe_pos hX).ne'
  have hX_exp : X ^ (-(1 / 3 : ℝ)) * X ^ (5 / 6 : ℝ) = X ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hX_pos]; norm_num
  field_simp [hX12, hX56, hE]; linear_combination ((cmMinimalShortCurvesLe X).ncard : ℝ) * hX_exp

/-- Zero natural density of $\mathcal{E}^{\mathrm{cm}}$ in $\mathcal{E}$. -/
theorem hasCurveNaturalDensity_cmMinimalShortCurves :
    HasCurveNaturalDensity cmMinimalShortCurves 0 := by
  rw [hasCurveNaturalDensity_iff]; simp_rw [← cmMinimalShortCurvesLe_def]
  exact tendsto_ncard_cmMinimalShortCurvesLe_div

/-- Nonemptiness of $\mathcal{E}^{\mathrm{cm}}(X)$ for $X \ge 4$, witnessed by $E_{1, 0}$. -/
theorem nonempty_cmMinimalShortCurvesLe {X : ℝ} (hX : 4 ≤ X) :
    (cmMinimalShortCurvesLe X).Nonempty := by
  refine ⟨shortCurve 1 0, ?_⟩
  rw [mem_cmMinimalShortCurvesLe_iff, mem_minimalShortCurvesLe_iff, mem_cmMinimalShortCurves_iff]
  have hmin := shortCurve_one_zero_mem_minimalShortCurves
  have hEll : ((shortCurve (1 : ℤ) 0).baseChange ℚ).IsElliptic :=
    (mem_minimalShortCurves_iff.mp hmin).2
  refine ⟨⟨hmin, ?_⟩, hmin,
    ((shortCurve (1 : ℤ) 0).baseChange ℚ).hasGeometricCM_of_a₆_eq_zero (by simp)⟩
  rw [shortEquationHeight_def, shortCurve_a₄, shortCurve_a₆]; norm_num; exact hX

/-- Eventual finiteness and nonemptiness of $\mathcal{E}^{\mathrm{cm}}(X)$. -/
theorem eventually_finite_and_nonempty_cmMinimalShortCurvesLe :
    ∀ᶠ X in Filter.atTop,
      (cmMinimalShortCurvesLe X).Finite ∧ (cmMinimalShortCurvesLe X).Nonempty := by
  filter_upwards [Filter.eventually_ge_atTop (4 : ℝ)] with X hX
  exact ⟨finite_cmMinimalShortCurvesLe X, nonempty_cmMinimalShortCurvesLe hX⟩

/-- Asymptotic limit `#\mathcal{E}_0(X) / #\mathcal{E}^{\mathrm{cm}}(X) \to 1` as $X \to \infty$. -/
theorem tendsto_ncard_minimalShortCurvesOfJLe_zero_div_cm :
    Filter.Tendsto (fun X : ℝ ↦
      ((minimalShortCurvesOfJLe 0 X).ncard : ℝ) / ((cmMinimalShortCurvesLe X).ncard : ℝ))
      Filter.atTop (nhds 1) := by
  have hc₀ : 2 / (3 ^ (3 / 2 : ℝ) * (riemannZeta 6).re) ≠ 0 := eisensteinMainConst_pos.ne'
  have h0 :=
    tendsto_div_rpow_of_sub_isBigO (by norm_num) isBigO_minimalShortCurvesOfJLe_zero_ncard_sub
  have hquot := h0.div tendsto_ncard_cmMinimalShortCurvesLe_div_rpow hc₀
  rw [div_self hc₀] at hquot; refine hquot.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (4 : ℝ)] with X hX
  dsimp only [Pi.div_apply]
  have hX12 : X ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by linarith) _).ne'
  have hcm : ((cmMinimalShortCurvesLe X).ncard : ℝ) ≠ 0 := by
    exact_mod_cast ((Set.ncard_pos (finite_cmMinimalShortCurvesLe X)).mpr
      (nonempty_cmMinimalShortCurvesLe hX)).ne'
  field_simp [hX12, hcm]

/-- Relative density $1$ of $\mathcal{E}_0$ inside $\mathcal{E}^{\mathrm{cm}}(X)$. -/
theorem hasNaturalDensityIn_cmMinimalShortCurvesLe_zero :
    HasNaturalDensityIn cmMinimalShortCurvesLe (minimalShortCurvesOfJ 0) 1 := by
  rw [hasNaturalDensityIn_iff]; refine ⟨eventually_finite_and_nonempty_cmMinimalShortCurvesLe, ?_⟩
  have hinter : ∀ X : ℝ,
      cmMinimalShortCurvesLe X ∩ minimalShortCurvesOfJ 0 = minimalShortCurvesOfJLe 0 X := fun X ↦ by
    have hsub := minimalShortCurvesOfJ_subset_cmMinimalShortCurves zero_mem_cmJInvariants
    ext W
    simp only [Set.mem_inter_iff, mem_cmMinimalShortCurvesLe_iff, minimalShortCurvesOfJLe_eq_inter]
    exact ⟨fun ⟨⟨hle, _⟩, hj⟩ ↦ ⟨hj, hle⟩, fun ⟨hj, hle⟩ ↦ ⟨⟨hle, hsub hj⟩, hj⟩⟩
  simp_rw [hinter]; exact tendsto_ncard_minimalShortCurvesOfJLe_zero_div_cm

end Papers.arxiv_2411_13526
