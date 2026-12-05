module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin W Cripps, "The Asymptotic Cost of
   Complexity", arXiv:2408.14949 (v1), https://arxiv.org/abs/2408.14949. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_14949.HolderLowerBound
public import Papers.arxiv_2408_14949.MetricEntropy

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Minimax Learning Efficiency Rates for Nonparametric Hölder Density Classes

Formalizes the Hölder density subset `holderDensitySet` in `BoundedDensity 0 1 M`, the
$L^2$–$d_K$ norm equivalence $\frac{1}{2\sqrt{M}} \|p - q\|_2 \le d_K(p, q) \le \sqrt{M}
\|p - q\|_2$, the two-sided $d_K$-metric entropy bounds for Hölder classes, and Proposition 4
(`\label{tig}`, minimax learning efficiency rate $C' t^{-2r / (1 + 2r)} - O(t^{-1}) \le C_t \le
C t^{-2r / (1 + 2r)}$ for $r = n + \alpha$) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2408_14949.densityExt`,
  `Papers.arxiv_2408_14949.holderFnToDensity`,
  `Papers.arxiv_2408_14949.holderDensitySet`: Hölder density class embedded in
  `BoundedDensity 0 1 M`.
* `Papers.arxiv_2408_14949.holderDensitySet_nonempty`,
  `Papers.arxiv_2408_14949.holderDensitySet_convex`: nonemptiness and convexity of
  `holderDensitySet`.
* `Papers.arxiv_2408_14949.l2DistDensity_div_two_sqrt_le_klDistDensity`,
  `Papers.arxiv_2408_14949.klDistDensity_le_sqrt_mul_l2DistDensity`: $L^2$–$d_K$ equivalence.
* `Papers.arxiv_2408_14949.klCoveringNumber_holder_upper`,
  `Papers.arxiv_2408_14949.klCoveringNumber_holder_lower`: two-sided $d_K$-covering entropy
  bounds for `holderDensitySet`.
* `Papers.arxiv_2408_14949.proposition_4_upper`,
  `Papers.arxiv_2408_14949.proposition_4_lower`,
  `Papers.arxiv_2408_14949.proposition_4`: Proposition 4 (`\label{tig}`) minimax risk bounds
  and learning efficiency rate for `holderDensitySet`.

## Source correspondence

From Martin W. Cripps, *"The Asymptotic Cost of Complexity"*, `arXiv:2408.14949v1`:

* Section 4.4, Definition 4 (lines 574–580): `holderDensitySet`,
  `holderDensitySet_nonempty`, `holderDensitySet_convex`.
* Appendix A.5 (lines 1169–1215): `l2DistDensity_div_two_sqrt_le_klDistDensity`,
  `klDistDensity_le_sqrt_mul_l2DistDensity`, `klCoveringNumber_holder_upper`,
  `klCoveringNumber_holder_lower`.
* Section 4.4, Proposition 4 (`\label{tig}`, lines 609–620, Appendix A.5 lines 1217–1283):
  `proposition_4_upper`, `proposition_4_lower`, `proposition_4`.
-/

public section

open Filter Function MeasureTheory Real Set Topology
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2408_14949

/-! ### 1. Embedding `IsHolderDensityFn` into `BoundedDensity 0 1 M` -/

section HolderDensitySet

/-- Extend a `BoundedDensity 0 1 M` to `ℝ → ℝ` by zero outside `[0, 1]`. -/
@[expose] noncomputable def densityExt {M : ℝ} (p : BoundedDensity 0 1 M) (x : ℝ) : ℝ :=
  if _hx : x ∈ Set.Icc (0 : ℝ) 1 then p ⟨x, _hx⟩ else 0

theorem densityExt_def {M : ℝ} (p : BoundedDensity 0 1 M) (x : ℝ) :
    densityExt p x = if _hx : x ∈ Set.Icc (0 : ℝ) 1 then p ⟨x, _hx⟩ else 0 := rfl

@[simp]
theorem densityExt_of_mem {M : ℝ} (p : BoundedDensity 0 1 M) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) : densityExt p x = p ⟨x, hx⟩ := by
  simp [densityExt_def, hx]

@[simp]
theorem densityExt_of_notMem {M : ℝ} (p : BoundedDensity 0 1 M) {x : ℝ}
    (hx : x ∉ Set.Icc (0 : ℝ) 1) : densityExt p x = 0 := by
  simp [densityExt_def, hx]

theorem densityExt_injective {M : ℝ} : Function.Injective (densityExt (M := M)) := by
  intro p q h
  ext x
  have h0 := congrFun h (x : ℝ)
  simpa [x.2] using h0

/-- The Hölder density class `holderDensitySet M α lam n` inside `BoundedDensity 0 1 M`. -/
@[expose] def holderDensitySet (M α lam : ℝ) (n : ℕ) : Set (BoundedDensity 0 1 M) :=
  {p | IsHolderDensityFn M α lam n (densityExt p)}

theorem holderDensitySet_def (M α lam : ℝ) (n : ℕ) :
    holderDensitySet M α lam n = {p | IsHolderDensityFn M α lam n (densityExt p)} := rfl

@[simp, grind =]
theorem mem_holderDensitySet_iff {M α lam : ℝ} {n : ℕ} {p : BoundedDensity 0 1 M} :
    p ∈ holderDensitySet M α lam n ↔ IsHolderDensityFn M α lam n (densityExt p) := Iff.rfl

/-- Map an element `f ∈ holderDensityFnSet M α lam n` to `BoundedDensity 0 1 M`. -/
@[expose] noncomputable def holderFnToDensity {M α lam : ℝ} {n : ℕ} {f : ℝ → ℝ}
    (hf : IsHolderDensityFn M α lam n f) : BoundedDensity 0 1 M where
  toFun := fun x ↦ f x
  measurable_toFun :=
    (continuousOn_iff_continuous_domRestrict.mp hf.2.2.2.1.continuousOn).measurable
  lower_bound := fun x ↦ (hf.2.1 x.1 x.2).1
  upper_bound := fun x ↦ (hf.2.1 x.1 x.2).2
  integral_eq_one := by
    rw [intervalLebesgue_def,
      integral_subtype_comap measurableSet_Icc f]
    exact hf.2.2.1

@[simp]
theorem holderFnToDensity_apply {M α lam : ℝ} {n : ℕ} {f : ℝ → ℝ}
    (hf : IsHolderDensityFn M α lam n f) (x : Set.Icc (0 : ℝ) 1) :
    holderFnToDensity hf x = f x := rfl

@[simp]
theorem densityExt_holderFnToDensity {M α lam : ℝ} {n : ℕ} {f : ℝ → ℝ}
    (hf : IsHolderDensityFn M α lam n f) :
    densityExt (holderFnToDensity hf) = f := by
  ext x
  by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
  · rw [densityExt_of_mem _ hx, holderFnToDensity_apply]
  · rw [densityExt_of_notMem _ hx, hf.1 x hx]

theorem holderFnToDensity_mem_holderDensitySet {M α lam : ℝ} {n : ℕ} {f : ℝ → ℝ}
    (hf : IsHolderDensityFn M α lam n f) :
    holderFnToDensity hf ∈ holderDensitySet M α lam n := by
  rw [mem_holderDensitySet_iff, densityExt_holderFnToDensity hf]
  exact hf

theorem densityExt_image_holderDensitySet {M α lam : ℝ} (n : ℕ) :
    densityExt '' holderDensitySet M α lam n = holderDensityFnSet M α lam n := by
  ext f
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact hp
  · intro hf
    exact ⟨holderFnToDensity hf, holderFnToDensity_mem_holderDensitySet hf,
      densityExt_holderFnToDensity hf⟩

theorem uniformZeroOne_mem_holderDensitySet {M α lam : ℝ} (hM : 1 ≤ M) (hα : 0 < α)
    (hlam : 0 ≤ lam) (n : ℕ) :
    BoundedDensity.uniformZeroOne hM ∈ holderDensitySet M α lam n := by
  rw [mem_holderDensitySet_iff]
  have heq : densityExt (BoundedDensity.uniformZeroOne hM) =
      Set.indicator (Set.Icc (0 : ℝ) 1) 1 := by
    ext x
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · simp [hx]
    · simp [hx]
  rw [heq]
  exact isHolderDensityFn_uniform hM hα hlam n

theorem holderDensitySet_nonempty {M α lam : ℝ} (hM : 1 ≤ M) (hα : 0 < α) (hlam : 0 ≤ lam)
    (n : ℕ) : (holderDensitySet M α lam n).Nonempty :=
  ⟨BoundedDensity.uniformZeroOne hM, uniformZeroOne_mem_holderDensitySet hM hα hlam n⟩

/-- Convexity of `holderDensitySet M α lam n` under pointwise convex combinations of densities,
connecting directly to Proposition 2's convexity hypothesis. -/
theorem holderDensitySet_convex {M α lam : ℝ} (n : ℕ) :
    Convex ℝ ((fun p : BoundedDensity 0 1 M ↦ (p : Set.Icc (0 : ℝ) 1 → ℝ)) ''
      holderDensitySet M α lam n) := by
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ a b ha hb hab
  rw [mem_holderDensitySet_iff] at hp hq
  have hcomb_fn : IsHolderDensityFn M α lam n (a • densityExt p + b • densityExt q) :=
    holderDensityFnSet_convex M α lam n hp hq ha hb hab
  refine ⟨holderFnToDensity hcomb_fn, holderFnToDensity_mem_holderDensitySet hcomb_fn, ?_⟩
  ext x
  simp only [holderFnToDensity_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    densityExt_of_mem _ x.2]

end HolderDensitySet

/-! ### 2. $L^2$–$d_K$ Norm Equivalence and Transferred Covering Numbers -/

section L2KLEquivalence

/-- Agreement between `l2DistDensity p q` on `BoundedDensity 0 1 M` and `l2IntervalDist` on
their extensions `densityExt p` and `densityExt q`. -/
theorem l2DistDensity_eq_l2IntervalDist {M : ℝ} (p q : BoundedDensity 0 1 M) :
    l2DistDensity p q = l2IntervalDist (densityExt p) (densityExt q) := by
  rw [l2DistDensity_def, l2IntervalDist_def]
  congr 1
  rw [intervalLebesgue_def, ← integral_subtype_comap measurableSet_Icc
      (fun x : ℝ ↦ (densityExt p x - densityExt q x) ^ 2)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [densityExt_of_mem p x.2, densityExt_of_mem q x.2]

private lemma integrable_sq_diff_density {a b M : ℝ} (hab : a < b) (p q : BoundedDensity a b M) :
    Integrable (fun x : Set.Icc a b ↦ (p x - q x) ^ 2) (intervalLebesgue a b) := by
  have hM : 0 < M := p.pos_M hab
  refine (integrable_const ((2 * M) ^ 2)).mono'
    ((p.measurable_toFun.sub q.measurable_toFun).pow_const 2).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
  have h1 : -M ≤ p x - q x := by linarith [p.nonneg hab x, q.upper_bound_coe x]
  have h2 : p x - q x ≤ M := by linarith [p.upper_bound_coe x, q.nonneg hab x]
  rw [abs_le]; constructor <;> linarith

private lemma integrable_kl_integrand_density {a b M : ℝ} (hab : a < b)
    (p q : BoundedDensity a b M) :
    Integrable (fun x : Set.Icc a b ↦ p x * Real.log (p x / q x)) (intervalLebesgue a b) := by
  have hM : 0 < M := p.pos_M hab
  have hM_inv : 0 < M⁻¹ := inv_pos.mpr hM
  refine (integrable_const (M * (|Real.log (M⁻¹ / M)| + |Real.log (M / M⁻¹)|))).mono'
    (p.measurable_toFun.mul (p.measurable_toFun.div q.measurable_toFun).log).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (p.nonneg hab x)]
  refine mul_le_mul (p.upper_bound_coe x) ?_ (abs_nonneg _) hM.le
  rw [abs_le]
  have h1 : M⁻¹ / M ≤ p x / q x :=
    div_le_div₀ (p.nonneg hab x) (p.lower_bound_coe x) (q.pos hab x) (q.upper_bound_coe x)
  have h2 : p x / q x ≤ M / M⁻¹ :=
    div_le_div₀ hM.le (p.upper_bound_coe x) hM_inv (q.lower_bound_coe x)
  have hlog1 := Real.log_le_log (div_pos hM_inv hM) h1
  have hlog2 := Real.log_le_log (div_pos (p.pos hab x) (q.pos hab x)) h2
  constructor
  · linarith [neg_abs_le (Real.log (M⁻¹ / M)), abs_nonneg (Real.log (M / M⁻¹))]
  · linarith [le_abs_self (Real.log (M / M⁻¹)), abs_nonneg (Real.log (M⁻¹ / M))]

private lemma integrable_sq_diff_div_density {a b M : ℝ} (hab : a < b)
    (p q : BoundedDensity a b M) :
    Integrable (fun x : Set.Icc a b ↦ (p x - q x) ^ 2 / q x) (intervalLebesgue a b) := by
  have hM : 0 < M := p.pos_M hab
  refine ((integrable_sq_diff_density hab p q).const_mul M).mono'
    (((p.measurable_toFun.sub q.measurable_toFun).pow_const 2).div
      q.measurable_toFun).aestronglyMeasurable ?_
  filter_upwards with x
  have hqx := q.pos hab x
  rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) hqx.le)]
  calc (p x - q x) ^ 2 / q x = (q x)⁻¹ * (p x - q x) ^ 2 := div_eq_inv_mul _ _
    _ ≤ M * (p x - q x) ^ 2 := by
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        rw [inv_le_comm₀ hqx hM]
        exact q.lower_bound_coe x

/-- Lower equivalence (Appendix A.5, line 1192):
$\frac{1}{2\sqrt{M}} \|p - q\|_2 \le h(p, q)$. -/
theorem l2DistDensity_div_two_sqrt_le_hellingerDistDensity {a b M : ℝ} (hab : a < b)
    (p q : BoundedDensity a b M) :
    l2DistDensity p q / (2 * Real.sqrt M) ≤ hellingerDistDensity p q := by
  have hM : 0 < M := p.pos_M hab
  have hsq_M : 0 < 4 * M := by positivity
  have hint_sq : Integrable (fun x : Set.Icc a b ↦
      (Real.sqrt (p x) - Real.sqrt (q x)) ^ 2) (intervalLebesgue a b) := by
    have heq : (fun x : Set.Icc a b ↦ (Real.sqrt (p x) - Real.sqrt (q x)) ^ 2) =
        fun x ↦ p x + q x - 2 * Real.sqrt (p x * q x) := by
      ext x; rw [sub_sq, Real.sq_sqrt (p.nonneg hab x), Real.sq_sqrt (q.nonneg hab x),
        Real.sqrt_mul (p.nonneg hab x)]; ring
    rw [heq]
    exact (p.integrable.add q.integrable).sub ((integrable_sqrt_mul_density hab p q).const_mul 2)
  have hpt : ∀ x : Set.Icc a b,
      (p x - q x) ^ 2 ≤ (4 * M) * (Real.sqrt (p x) - Real.sqrt (q x)) ^ 2 := fun x ↦ by
    have hp := p.nonneg hab x; have hq := q.nonneg hab x
    have hdiff : p x - q x = (Real.sqrt (p x) - Real.sqrt (q x)) *
        (Real.sqrt (p x) + Real.sqrt (q x)) := by
      rw [mul_comm, ← sq_sub_sq, Real.sq_sqrt hp, Real.sq_sqrt hq]
    have hsum_sq : (Real.sqrt (p x) + Real.sqrt (q x)) ^ 2 ≤ 4 * M := by
      have hs1 : Real.sqrt (p x) ≤ Real.sqrt M := Real.sqrt_le_sqrt (p.upper_bound_coe x)
      have hs2 : Real.sqrt (q x) ≤ Real.sqrt M := Real.sqrt_le_sqrt (q.upper_bound_coe x)
      calc (Real.sqrt (p x) + Real.sqrt (q x)) ^ 2
          ≤ (2 * Real.sqrt M) ^ 2 :=
            pow_le_pow_left₀ (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (by linarith) 2
        _ = 4 * M := by rw [mul_pow, Real.sq_sqrt hM.le]; ring
    rw [hdiff, mul_pow, mul_comm (4 * M)]
    exact mul_le_mul_of_nonneg_left hsum_sq (sq_nonneg _)
  have hint_le : ∫ x : Set.Icc a b, (p x - q x) ^ 2 ∂(intervalLebesgue a b) ≤
      (4 * M) * hellingerSqDensity p q := by
    rw [hellingerSqDensity_def, ← integral_const_mul]
    exact integral_mono (integrable_sq_diff_density hab p q) (hint_sq.const_mul (4 * M)) hpt
  have hsqrt := Real.sqrt_le_sqrt hint_le
  rw [Real.sqrt_mul hsq_M.le, ← l2DistDensity_def, ← hellingerDistDensity_def,
    show 4 * M = 2 ^ 2 * M by ring, Real.sqrt_mul (by norm_num),
    Real.sqrt_sq (by norm_num)] at hsqrt
  exact (div_le_iff₀' (by positivity : 0 < 2 * Real.sqrt M)).mpr hsqrt

/-- Lower equivalence (Appendix A.5, line 1192):
$\frac{1}{2\sqrt{M}} \|p - q\|_2 \le d_K(p, q)$. -/
theorem l2DistDensity_div_two_sqrt_le_klDistDensity {a b M : ℝ} (hab : a < b)
    (p q : BoundedDensity a b M) :
    l2DistDensity p q / (2 * Real.sqrt M) ≤ klDistDensity p q :=
  (l2DistDensity_div_two_sqrt_le_hellingerDistDensity hab p q).trans
    (hellingerDistDensity_le_klDistDensity hab p q)

/-- Upper equivalence (Appendix A.5, line 1192):
$d_K(p, q) \le \sqrt{M} \|p - q\|_2$. -/
theorem klDistDensity_le_sqrt_mul_l2DistDensity {a b M : ℝ} (hab : a < b)
    (p q : BoundedDensity a b M) :
    klDistDensity p q ≤ Real.sqrt M * l2DistDensity p q := by
  have hM : 0 < M := p.pos_M hab
  have hdiv_le : klDivDensity p q ≤ M * (l2DistDensity p q) ^ 2 := by
    rw [klDivDensity_eq_integral_log hab p q, l2DistDensity_def,
      Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _), ← integral_const_mul]
    have h1 : ∫ x : Set.Icc a b, p x * Real.log (p x / q x) ∂(intervalLebesgue a b) ≤
        ∫ x : Set.Icc a b, (p x - q x) ^ 2 / q x ∂(intervalLebesgue a b) := by
      have hsub_eq : (fun x : Set.Icc a b ↦ (p x - q x) ^ 2 / q x) =
          fun x ↦ p x * (p x / q x - 1) - (p x - q x) := by
        ext x
        have hqx : q x ≠ 0 := (q.pos hab x).ne'
        field_simp [hqx]
      have h0 : ∫ x : Set.Icc a b, (p x - q x) ∂(intervalLebesgue a b) = 0 := by
        rw [integral_sub p.integrable q.integrable, p.integral_eq_one_coe, q.integral_eq_one_coe,
          sub_self]
      have hint_rhs : Integrable (fun x : Set.Icc a b ↦ p x * (p x / q x - 1))
          (intervalLebesgue a b) := by
        have heq : (fun x : Set.Icc a b ↦ p x * (p x / q x - 1)) =
            fun x ↦ (p x - q x) ^ 2 / q x + (p x - q x) := by
          ext x; have hqx : q x ≠ 0 := (q.pos hab x).ne'; field_simp [hqx]; ring
        rw [heq]; exact (integrable_sq_diff_div_density hab p q).add (p.integrable.sub q.integrable)
      have hmono : ∫ x : Set.Icc a b, p x * Real.log (p x / q x) ∂(intervalLebesgue a b) ≤
          ∫ x : Set.Icc a b, (p x * (p x / q x - 1)) ∂(intervalLebesgue a b) := by
        refine integral_mono (integrable_kl_integrand_density hab p q) hint_rhs fun x ↦ ?_
        have hpos := div_pos (p.pos hab x) (q.pos hab x)
        exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hpos) (p.nonneg hab x)
      calc ∫ x : Set.Icc a b, p x * Real.log (p x / q x) ∂(intervalLebesgue a b)
          ≤ ∫ x : Set.Icc a b, p x * (p x / q x - 1) ∂(intervalLebesgue a b) := hmono
        _ = (∫ x : Set.Icc a b, p x * (p x / q x - 1) ∂(intervalLebesgue a b)) -
              ∫ x : Set.Icc a b, (p x - q x) ∂(intervalLebesgue a b) := by rw [h0, sub_zero]
        _ = ∫ x : Set.Icc a b, (p x * (p x / q x - 1) - (p x - q x)) ∂(intervalLebesgue a b) := by
              have hsub := integral_sub hint_rhs (p.integrable.sub q.integrable)
              dsimp only [Pi.sub_apply] at hsub
              rw [← hsub]
        _ = ∫ x : Set.Icc a b, (p x - q x) ^ 2 / q x ∂(intervalLebesgue a b) := by rw [hsub_eq]
    refine h1.trans (integral_mono (integrable_sq_diff_div_density hab p q)
      ((integrable_sq_diff_density hab p q).const_mul M) fun x ↦ ?_)
    have hqx := q.pos hab x
    calc (p x - q x) ^ 2 / q x = (q x)⁻¹ * (p x - q x) ^ 2 := div_eq_inv_mul _ _
      _ ≤ M * (p x - q x) ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          rw [inv_le_comm₀ hqx hM]
          exact q.lower_bound_coe x
  have hsqrt := Real.sqrt_le_sqrt hdiv_le
  rw [← klDistDensity_def, Real.sqrt_mul hM.le, Real.sqrt_sq (l2DistDensity_nonneg p q)] at hsqrt
  exact hsqrt

/-- Equation `\eqref{hj}` (Appendix A.5, line 1197) lower inequality:
`l2CoveringNumber (2 * √M * ε) (densityExt '' P) ≤ klCoveringNumber ε P`. -/
theorem l2CoveringNumber_two_sqrt_le_klCoveringNumber {M : ℝ} (hM : 0 < M) (ε : ℝ)
    (P : Set (BoundedDensity 0 1 M)) :
    l2CoveringNumber (2 * Real.sqrt M * ε) (densityExt '' P) ≤ klCoveringNumber ε P := by
  rw [l2CoveringNumber_def, klCoveringNumber_def]
  refine le_iInf fun C ↦ le_iInf fun hCP ↦ le_iInf fun hcov ↦ ?_
  have hsub : densityExt '' C ⊆ densityExt '' P := Set.image_mono hCP
  have hcov2 : ∀ f ∈ densityExt '' P,
      ∃ c ∈ densityExt '' C, l2IntervalDist f c ≤ 2 * Real.sqrt M * ε := by
    rintro _ ⟨p, hpP, rfl⟩
    obtain ⟨q, hqC, hdist⟩ := hcov p hpP
    refine ⟨densityExt q, Set.mem_image_of_mem _ hqC, ?_⟩
    rw [← l2DistDensity_eq_l2IntervalDist p q]
    exact (div_le_iff₀' (by positivity : 0 < 2 * Real.sqrt M)).mp
      ((l2DistDensity_div_two_sqrt_le_klDistDensity zero_lt_one p q).trans hdist)
  exact (iInf₂_le (densityExt '' C) hsub).trans ((iInf_le _ hcov2).trans (Set.encard_image_le _ _))

/-- Equation `\eqref{hj}` (Appendix A.5, line 1197) upper inequality:
`klCoveringNumber ε P ≤ l2CoveringNumber (ε / √M) (densityExt '' P)`. -/
theorem klCoveringNumber_le_l2CoveringNumber_div_sqrt {M : ℝ} (hM : 0 < M) (ε : ℝ)
    (P : Set (BoundedDensity 0 1 M)) :
    klCoveringNumber ε P ≤ l2CoveringNumber (ε / Real.sqrt M) (densityExt '' P) := by
  rw [klCoveringNumber_def, l2CoveringNumber_def]
  refine le_iInf fun C2 ↦ le_iInf fun hC2P ↦ le_iInf fun hcov2 ↦ ?_
  let C : Set (BoundedDensity 0 1 M) := densityExt ⁻¹' C2
  have hCP : C ⊆ P := fun p hp ↦ by
    rcases hC2P hp with ⟨q, hqP, hq_eq⟩
    exact densityExt_injective hq_eq ▸ hqP
  have hcov : ∀ p ∈ P, ∃ q ∈ C, klDistDensity p q ≤ ε := fun p hpP ↦ by
    obtain ⟨g, hgC2, hdist⟩ := hcov2 (densityExt p) (Set.mem_image_of_mem _ hpP)
    obtain ⟨q, _, hq_eq⟩ := hC2P hgC2
    have hqC : q ∈ C := by simp only [C, Set.mem_preimage, hq_eq, hgC2]
    refine ⟨q, hqC, ?_⟩
    have hl2 : l2DistDensity p q ≤ ε / Real.sqrt M := by
      rw [l2DistDensity_eq_l2IntervalDist p q, hq_eq]
      exact hdist
    calc klDistDensity p q ≤ Real.sqrt M * l2DistDensity p q :=
          klDistDensity_le_sqrt_mul_l2DistDensity zero_lt_one p q
      _ ≤ Real.sqrt M * (ε / Real.sqrt M) :=
          mul_le_mul_of_nonneg_left hl2 (Real.sqrt_nonneg M)
      _ = ε := mul_div_cancel₀ ε (Real.sqrt_pos.mpr hM).ne'
  have hcard : C.encard ≤ C2.encard := by
    have hinj : Set.InjOn densityExt C := fun x _ y _ h ↦ densityExt_injective h
    exact hinj.encard_image.symm.trans_le (Set.encard_le_encard (Set.image_preimage_subset _ _))
  exact (iInf₂_le C hCP).trans ((iInf_le _ hcov).trans hcard)

/-- Finiteness and polynomial upper bound (Appendix A.5, Equation `\eqref{we}`, line 1211) for
the $d_K$-covering entropy of `holderDensitySet M α lam n`. -/
theorem klCoveringNumber_holder_upper {M α lam : ℝ} (hM : 1 ≤ M) (hα : 0 < α) (hα1 : α ≤ 1)
    (hlam : 0 ≤ lam) (n : ℕ) :
    ∃ G' > 0, ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      klCoveringNumber ε (holderDensitySet M α lam n) ≠ ⊤ ∧
        Real.log ((klCoveringNumber ε (holderDensitySet M α lam n)).toNat : ℝ) ≤
          G' * ε ^ (-(1 / ((n : ℝ) + α))) := by
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  obtain ⟨G, hG, ε₂, hε₂, hup⟩ := l2CoveringNumber_holder_upper hM hα hα1 hlam n
  let r : ℝ := (n : ℝ) + α
  have hr : 0 < r := by positivity
  let G' : ℝ := G * M ^ (1 / (2 * r))
  let ε₀ : ℝ := Real.sqrt M * ε₂
  refine ⟨G', by positivity, ε₀, by positivity, fun ε hε hε_lt ↦ ?_⟩
  have hε_div_pos : 0 < ε / Real.sqrt M := div_pos hε (Real.sqrt_pos.mpr hM_pos)
  have hε_div_lt : ε / Real.sqrt M < ε₂ := (div_lt_iff₀' (Real.sqrt_pos.mpr hM_pos)).mpr hε_lt
  obtain ⟨hne_l2, hlog_l2⟩ := hup (ε / Real.sqrt M) hε_div_pos hε_div_lt
  have him : densityExt '' holderDensitySet M α lam n = holderDensityFnSet M α lam n :=
    densityExt_image_holderDensitySet n
  have hle := klCoveringNumber_le_l2CoveringNumber_div_sqrt hM_pos ε (holderDensitySet M α lam n)
  rw [him] at hle
  have hne_kl : klCoveringNumber ε (holderDensitySet M α lam n) ≠ ⊤ :=
    ne_top_of_le_ne_top hne_l2 hle
  refine ⟨hne_kl, ?_⟩
  set N_kl : ℕ := (klCoveringNumber ε (holderDensitySet M α lam n)).toNat
  set N_l2 : ℕ := (l2CoveringNumber (ε / Real.sqrt M) (holderDensityFnSet M α lam n)).toNat
  have hN_le : N_kl ≤ N_l2 := by
    rw [← ENat.natCast_le_natCast, ENat.natCast_toNat hne_kl, ENat.natCast_toNat hne_l2]
    exact hle
  rcases eq_or_ne N_kl 0 with hN0 | hN0
  · simp only [hN0, Nat.cast_zero, Real.log_zero]; positivity
  · have hlog_le : Real.log (N_kl : ℝ) ≤ Real.log (N_l2 : ℝ) :=
      Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hN0) (by exact_mod_cast hN_le)
    have hrpow_sqrt : (Real.sqrt M) ^ (1 / r) = M ^ (1 / (2 * r)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hM_pos.le]
      congr 1; ring_nf
    have hrpow_div : (ε / Real.sqrt M) ^ (-(1 / r)) = M ^ (1 / (2 * r)) * ε ^ (-(1 / r)) := by
      rw [Real.rpow_neg hε_div_pos.le, Real.div_rpow hε.le (Real.sqrt_nonneg M), inv_div,
        hrpow_sqrt, div_eq_mul_inv, ← Real.rpow_neg hε.le]
    calc Real.log (N_kl : ℝ) ≤ Real.log (N_l2 : ℝ) := hlog_le
      _ ≤ G * (ε / Real.sqrt M) ^ (-(1 / r)) := hlog_l2
      _ = G' * ε ^ (-(1 / r)) := by dsimp [G']; rw [hrpow_div]; ring

private lemma klCoveringNumber_holder_ne_top {M α lam : ℝ} (hM : 1 ≤ M) (hα : 0 < α)
    (hα1 : α ≤ 1) (hlam : 0 ≤ lam) (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    klCoveringNumber δ (holderDensitySet M α lam n) ≠ ⊤ := by
  obtain ⟨_, _, ε₃, hε₃, hup3⟩ := klCoveringNumber_holder_upper hM hα hα1 hlam n
  rcases lt_or_ge δ ε₃ with hlt3 | hge3
  · exact (hup3 δ hδ hlt3).1
  · have hδ' : 0 < min δ (ε₃ / 2) := lt_min hδ (by positivity)
    have hlt3' : min δ (ε₃ / 2) < ε₃ := (min_le_right _ _).trans_lt (by linarith)
    have hne3 := (hup3 _ hδ' hlt3').1
    have hmono : klCoveringNumber δ (holderDensitySet M α lam n) ≤
        klCoveringNumber (min δ (ε₃ / 2)) (holderDensitySet M α lam n) := by
      rw [klCoveringNumber_def, klCoveringNumber_def]
      refine le_iInf fun C ↦ le_iInf fun hCP ↦ le_iInf fun hcov ↦ ?_
      exact iInf_le_of_le C (iInf_le_of_le hCP (iInf_le _ fun p hp ↦
        let ⟨q, hqC, hd⟩ := hcov p hp
        ⟨q, hqC, hd.trans (min_le_left _ _)⟩))
    exact ne_top_of_le_ne_top hne3 hmono

/-- Lower polynomial bound (Appendix A.5, Equation `\eqref{we}`, line 1211) for
the $d_K$-covering entropy of `holderDensitySet M α lam n`. -/
theorem klCoveringNumber_holder_lower {M α lam : ℝ} (hM : 1 < M) (hα : 0 < α) (hα1 : α ≤ 1)
    (hlam : 0 < lam) (n : ℕ) :
    ∃ g' > 0, ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      g' * ε ^ (-(1 / ((n : ℝ) + α))) ≤
        Real.log ((klCoveringNumber ε (holderDensitySet M α lam n)).toNat : ℝ) := by
  have hM_pos : 0 < M := zero_lt_one.trans hM
  obtain ⟨g, hg, ε₂, hε₂, hlo⟩ := l2CoveringNumber_holder_lower hM hα hα1 hlam n
  let r : ℝ := (n : ℝ) + α
  have hr : 0 < r := by positivity
  let c : ℝ := 2 * Real.sqrt M
  have hc : 0 < c := by positivity
  let g' : ℝ := g * c ^ (-(1 / r))
  let ε₀ : ℝ := ε₂ / c
  refine ⟨g', by positivity, ε₀, by positivity, fun ε hε hε_lt ↦ ?_⟩
  have hcε_pos : 0 < c * ε := mul_pos hc hε
  have hcε_lt : c * ε < ε₂ := (lt_div_iff₀' hc).mp hε_lt
  have hlo_l2 := hlo (c * ε) hcε_pos hcε_lt
  have hne_l2 := l2CoveringNumber_holder_ne_top hM.le hα hα1 hlam.le n hcε_pos
  have him : densityExt '' holderDensitySet M α lam n = holderDensityFnSet M α lam n :=
    densityExt_image_holderDensitySet n
  have hle := l2CoveringNumber_two_sqrt_le_klCoveringNumber hM_pos ε (holderDensitySet M α lam n)
  rw [him] at hle
  change l2CoveringNumber (c * ε) (holderDensityFnSet M α lam n) ≤
    klCoveringNumber ε (holderDensitySet M α lam n) at hle
  have hfin_kl := klCoveringNumber_holder_ne_top hM.le hα hα1 hlam.le n hε
  set N_l2 : ℕ := (l2CoveringNumber (c * ε) (holderDensityFnSet M α lam n)).toNat
  set N_kl : ℕ := (klCoveringNumber ε (holderDensitySet M α lam n)).toNat
  have hN_le : N_l2 ≤ N_kl := by
    rw [← ENat.natCast_le_natCast, ENat.natCast_toNat hne_l2, ENat.natCast_toNat hfin_kl]
    exact hle
  have hN_l2_pos : 0 < N_l2 := by
    by_contra h0
    have hN0 : N_l2 = 0 := by omega
    have hpos_lhs : 0 < g * (c * ε) ^ (-(1 / r)) := by positivity
    simp only [hN0, Nat.cast_zero, Real.log_zero] at hlo_l2
    linarith
  have hlog_le : Real.log (N_l2 : ℝ) ≤ Real.log (N_kl : ℝ) :=
    Real.log_le_log (by exact_mod_cast hN_l2_pos) (by exact_mod_cast hN_le)
  have hrpow_mul : (c * ε) ^ (-(1 / r)) = c ^ (-(1 / r)) * ε ^ (-(1 / r)) := by
    rw [Real.rpow_neg hcε_pos.le, Real.mul_rpow hc.le hε.le, mul_inv,
      ← Real.rpow_neg hc.le, ← Real.rpow_neg hε.le]
  calc g' * ε ^ (-(1 / r)) = g * (c * ε) ^ (-(1 / r)) := by
        dsimp [g']; rw [hrpow_mul]; ring
    _ ≤ Real.log (N_l2 : ℝ) := hlo_l2
    _ ≤ Real.log (N_kl : ℝ) := hlog_le

end L2KLEquivalence

/-! ### 3. Proposition 4 (`\label{tig}`): Minimax Rates for Hölder Density Classes -/

section Proposition4

private lemma upper_rate_identity {r G' t_r : ℝ} (hr : 0 < r) (hG' : 0 < G') (ht : 0 < t_r) :
    let eps : ℝ := (G' / (2 * r * t_r)) ^ (r / (1 + 2 * r))
    eps ^ 2 + t_r⁻¹ * (G' * eps ^ (-(1 / r))) =
      (2 * r + 1) * (G' / (2 * r)) ^ (2 * r / (1 + 2 * r)) *
        t_r ^ (-(2 * r / (1 + 2 * r))) := by
  intro eps
  have h12r : 0 < 1 + 2 * r := by positivity
  have hdiv : 0 < G' / (2 * r * t_r) := by positivity
  have heps2 : eps ^ 2 = (G' / (2 * r)) ^ (2 * r / (1 + 2 * r)) *
      t_r ^ (-(2 * r / (1 + 2 * r))) := by
    dsimp [eps]
    rw [← Real.rpow_natCast ((G' / (2 * r * t_r)) ^ (r / (1 + 2 * r))) 2,
      ← Real.rpow_mul hdiv.le]
    have hexp : (r / (1 + 2 * r)) * (2 : ℕ) = 2 * r / (1 + 2 * r) := by push_cast; ring
    rw [hexp, show G' / (2 * r * t_r) = (G' / (2 * r)) / t_r by ring,
      Real.div_rpow (by positivity) ht.le, div_eq_mul_inv, ← Real.rpow_neg ht.le]
  have heps_inv : t_r⁻¹ * (G' * eps ^ (-(1 / r))) =
      2 * r * (G' / (2 * r)) ^ (2 * r / (1 + 2 * r)) *
        t_r ^ (-(2 * r / (1 + 2 * r))) := by
    dsimp [eps]
    rw [← Real.rpow_mul hdiv.le]
    have hexp : (r / (1 + 2 * r)) * (-(1 / r)) = -(1 / (1 + 2 * r)) := by
      field_simp [hr.ne', h12r.ne']
    rw [hexp, show G' / (2 * r * t_r) = (G' / (2 * r)) / t_r by ring,
      Real.rpow_neg (div_nonneg (by positivity) ht.le),
      Real.div_rpow (by positivity) ht.le, inv_div]
    have hpow_g : (G' / (2 * r)) ^ (2 * r / (1 + 2 * r)) =
        (G' / (2 * r)) * ((G' / (2 * r)) ^ (1 / (1 + 2 * r)))⁻¹ := by
      have hdiv_pos : 0 < G' / (2 * r) := div_pos hG' (by positivity)
      rw [← Real.rpow_neg hdiv_pos.le]
      conv_rhs => lhs; rw [← Real.rpow_one (G' / (2 * r))]
      rw [← Real.rpow_add hdiv_pos]
      congr 1; field_simp [h12r.ne']; ring
    have hpow_t : t_r⁻¹ * t_r ^ (1 / (1 + 2 * r)) = t_r ^ (-(2 * r / (1 + 2 * r))) := by
      rw [← Real.rpow_neg_one t_r, ← Real.rpow_add ht]
      congr 1; field_simp [h12r.ne']; ring
    calc t_r⁻¹ * (G' * (t_r ^ (1 / (1 + 2 * r)) / (G' / (2 * r)) ^ (1 / (1 + 2 * r))))
        = 2 * r * ((G' / (2 * r)) * ((G' / (2 * r)) ^ (1 / (1 + 2 * r)))⁻¹) *
            (t_r⁻¹ * t_r ^ (1 / (1 + 2 * r))) := by
          have hr0 : r ≠ 0 := hr.ne'
          field_simp [hr0]
      _ = 2 * r * (G' / (2 * r)) ^ (2 * r / (1 + 2 * r)) *
            t_r ^ (-(2 * r / (1 + 2 * r))) := by rw [← hpow_g, hpow_t]
  rw [heps2, heps_inv]; ring

/-- Minimax upper bound for the Hölder density class (`Proposition 4`, `\label{tig}`):
there exists a constant `C > 0` (depending on `M, α, lam, n`) such that for all `t ≥ 1`,
$C_t \le C t^{-2r / (1 + 2r)}$ where $r = n + \alpha$. -/
theorem proposition_4_upper {M α lam : ℝ} (hM : 1 ≤ M) (hα : 0 < α) (hα1 : α ≤ 1)
    (hlam : 0 ≤ lam) (n : ℕ) :
    ∃ C > 0, ∀ t : ℕ, 1 ≤ t →
      minimaxRiskSet (holderDensitySet M α lam n) t ≤
        C * (t : ℝ) ^ (-(2 * ((n : ℝ) + α) / (1 + 2 * ((n : ℝ) + α)))) := by
  obtain ⟨G', hG', ε₀, hε₀, hup⟩ := klCoveringNumber_holder_upper hM hα hα1 hlam n
  let r : ℝ := (n : ℝ) + α
  have hr : 0 < r := by positivity
  have h12r : 0 < 1 + 2 * r := by positivity
  let C_opt : ℝ := (2 * r + 1) * (G' / (2 * r)) ^ (2 * r / (1 + 2 * r))
  have hC_opt_pos : 0 < C_opt := by positivity
  let T₀ : ℝ := max 1 (G' / (2 * r * ε₀ ^ ((1 + 2 * r) / r)))
  have hT₀_pos : 0 < T₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let C₀ : ℝ := max C_opt (2 * T₀ ^ (2 * r / (1 + 2 * r)))
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le hC_opt_pos (le_max_left _ _)
  refine ⟨C₀, hC₀_pos, fun t ht ↦ ?_⟩
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  by_cases hbig : T₀ < (t : ℝ)
  · let eps : ℝ := (G' / (2 * r * (t : ℝ))) ^ (r / (1 + 2 * r))
    have heps_pos : 0 < eps := by positivity
    have heps_lt : eps < ε₀ := by
      have hr_pos : 0 < r / (1 + 2 * r) := div_pos hr h12r
      have ht_gt : G' / (2 * r * ε₀ ^ ((1 + 2 * r) / r)) < (t : ℝ) :=
        lt_of_le_of_lt (le_max_right _ _) hbig
      have hdiv_lt : G' / (2 * r * (t : ℝ)) < ε₀ ^ ((1 + 2 * r) / r) := by
        rw [div_lt_iff₀ (by positivity)] at ht_gt ⊢
        linarith [show (t : ℝ) * (2 * r * ε₀ ^ ((1 + 2 * r) / r)) =
          ε₀ ^ ((1 + 2 * r) / r) * (2 * r * (t : ℝ)) by ring]
      calc eps = (G' / (2 * r * (t : ℝ))) ^ (r / (1 + 2 * r)) := rfl
        _ < (ε₀ ^ ((1 + 2 * r) / r)) ^ (r / (1 + 2 * r)) :=
            Real.rpow_lt_rpow (by positivity) hdiv_lt hr_pos
        _ = ε₀ := by
            rw [← Real.rpow_mul hε₀.le, show ((1 + 2 * r) / r) * (r / (1 + 2 * r)) = 1 by
              field_simp [hr.ne', h12r.ne'], Real.rpow_one]
    obtain ⟨hne_cov, hlog_le⟩ := hup eps heps_pos heps_lt
    have hp2 := proposition_2 zero_lt_one (holderDensitySet_convex n) hne_cov ht
    calc minimaxRiskSet (holderDensitySet M α lam n) t
        ≤ eps ^ 2 + (t : ℝ)⁻¹ *
            Real.log ((klCoveringNumber eps (holderDensitySet M α lam n)).toNat : ℝ) := hp2
      _ ≤ eps ^ 2 + (t : ℝ)⁻¹ * (G' * eps ^ (-(1 / r))) := by
          linarith [mul_le_mul_of_nonneg_left hlog_le (inv_nonneg.mpr ht_pos.le)]
      _ = C_opt * (t : ℝ) ^ (-(2 * r / (1 + 2 * r))) := upper_rate_identity hr hG' ht_pos
      _ ≤ C₀ * (t : ℝ) ^ (-(2 * r / (1 + 2 * r))) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg ht_pos.le _)
  · have htle : (t : ℝ) ≤ T₀ := le_of_not_gt hbig
    have hpow_le : 1 ≤ (T₀ / (t : ℝ)) ^ (2 * r / (1 + 2 * r)) :=
      Real.one_le_rpow ((one_le_div ht_pos).mpr htle) (by positivity)
    have hrisk2 : minimaxRiskSet (holderDensitySet M α lam n) t ≤ 2 := by
      obtain ⟨p₀, hp₀⟩ := holderDensitySet_nonempty hM hα hlam n
      rw [minimaxRiskSet_def]
      have hbdd : BddBelow {r : ℝ | ∃ est : (Fin t → Set.Icc (0 : ℝ) 1) → BoundedDensity 0 1 M,
          Measurable est ∧ (∀ xs, est xs ∈ holderDensitySet M α lam n) ∧
            r = sSup ((fun p ↦ expectedHellingerRisk p t est) '' holderDensitySet M α lam n)} :=
        ⟨0, by rintro _ ⟨est, _, _, rfl⟩
               exact Real.sSup_nonneg fun y ⟨q, _, hq⟩ ↦ hq ▸ expectedHellingerRisk_nonneg q t est⟩
      refine (csInf_le hbdd ⟨fun _ ↦ p₀, measurable_const, fun _ ↦ hp₀, rfl⟩).trans ?_
      exact Real.sSup_le
        (by rintro _ ⟨q, _, rfl⟩; exact expectedHellingerRisk_le_two zero_lt_one q t _)
        (by norm_num)
    have hT0_split : (T₀ / (t : ℝ)) ^ (2 * r / (1 + 2 * r)) =
        T₀ ^ (2 * r / (1 + 2 * r)) * (t : ℝ) ^ (-(2 * r / (1 + 2 * r))) := by
      rw [Real.div_rpow hT₀_pos.le ht_pos.le, div_eq_mul_inv, ← Real.rpow_neg ht_pos.le]
    calc minimaxRiskSet (holderDensitySet M α lam n) t ≤ 2 := hrisk2
      _ ≤ 2 * (T₀ / (t : ℝ)) ^ (2 * r / (1 + 2 * r)) := by linarith
      _ = (2 * T₀ ^ (2 * r / (1 + 2 * r))) * (t : ℝ) ^ (-(2 * r / (1 + 2 * r))) := by
          rw [hT0_split]; ring
      _ ≤ C₀ * (t : ℝ) ^ (-(2 * r / (1 + 2 * r))) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg ht_pos.le _)

/-- Minimax lower bound for the Hölder density class (`Proposition 4`, `\label{tig}`):
for `M > 1`, `0 < α ≤ 1`, `lam > 0`, and `n : ℕ`, there exist constants `C' > 0` and `K ≥ 0`
(so $K t^{-1} = O(t^{-1})$) such that for all `t ≥ 1`,
$C' t^{-2r / (1 + 2r)} - K t^{-1} \le C_t$ where $r = n + \alpha$. -/
theorem proposition_4_lower {M α lam : ℝ} (hM : 1 < M) (hα : 0 < α) (hα1 : α ≤ 1)
    (hlam : 0 < lam) (n : ℕ) :
    ∃ C' > 0, ∃ K ≥ 0, ∀ t : ℕ, 1 ≤ t →
      C' * (t : ℝ) ^ (-(2 * ((n : ℝ) + α) / (1 + 2 * ((n : ℝ) + α)))) - K * (t : ℝ)⁻¹ ≤
        minimaxRiskSet (holderDensitySet M α lam n) t := by
  have hM_pos : 0 < M := zero_lt_one.trans hM
  obtain ⟨G', hG', ε₁, hε₁, hup⟩ := klCoveringNumber_holder_upper hM.le hα hα1 hlam.le n
  obtain ⟨g', hg', ε₂, hε₂, hlo⟩ := klCoveringNumber_holder_lower hM hα hα1 hlam n
  let r : ℝ := (n : ℝ) + α
  have hr : 0 < r := by positivity
  have h12r : 0 < 1 + 2 * r := by positivity
  let C_up : ℝ := (2 * r + 1) * (G' / (2 * r)) ^ (2 * r / (1 + 2 * r))
  have hC_up_pos : 0 < C_up := by positivity
  let c_M : ℝ := Real.sqrt 2 * M
  have hc_M_pos : 0 < c_M := by positivity
  let g'' : ℝ := g' * c_M ^ (-(1 / r))
  have hg''_pos : 0 < g'' := by positivity
  let A_xi : ℝ := (g'' / (2 * C_up)) ^ r
  have hA_xi_pos : 0 < A_xi := by positivity
  let C' : ℝ := A_xi ^ 2 / 8
  have hC'_pos : 0 < C' := by positivity
  let T₀ : ℝ := max 1 (max ((G' / (2 * r)) * ε₁ ^ (-((1 + 2 * r) / r)))
    (max ((c_M * A_xi / ε₂) ^ ((1 + 2 * r) / r))
      ((Real.log 2 / (g'' * A_xi ^ (-(1 / r)) / 2)) ^ (1 + 2 * r))))
  have hT₀_pos : 0 < T₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let K₀ : ℝ := C' * T₀ ^ (1 / (1 + 2 * r)) + 1
  have hK₀_nn : 0 ≤ K₀ := by positivity
  refine ⟨C', hC'_pos, K₀, hK₀_nn, fun t ht ↦ ?_⟩
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  by_cases hbig : T₀ < (t : ℝ)
  · let eps : ℝ := (G' / (2 * r * (t : ℝ))) ^ (r / (1 + 2 * r))
    have heps_pos : 0 < eps := by positivity
    have heps_lt : eps < ε₁ := by
      have ht_gt : (G' / (2 * r)) * ε₁ ^ (-((1 + 2 * r) / r)) < (t : ℝ) :=
        lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hbig
      have hdiv_lt : G' / (2 * r * (t : ℝ)) < ε₁ ^ ((1 + 2 * r) / r) := by
        rw [Real.rpow_neg hε₁.le, mul_inv_lt_iff₀ (Real.rpow_pos_of_pos hε₁ _)] at ht_gt
        have hlt2 := (div_lt_iff₀ (by positivity : 0 < 2 * r)).mp ht_gt
        rw [div_lt_iff₀ (by positivity)]
        linarith [hlt2]
      calc eps = (G' / (2 * r * (t : ℝ))) ^ (r / (1 + 2 * r)) := rfl
        _ < (ε₁ ^ ((1 + 2 * r) / r)) ^ (r / (1 + 2 * r)) :=
            Real.rpow_lt_rpow (by positivity) hdiv_lt (div_pos hr h12r)
        _ = ε₁ := by
            rw [← Real.rpow_mul hε₁.le, show ((1 + 2 * r) / r) * (r / (1 + 2 * r)) = 1 by
              field_simp [hr.ne', h12r.ne'], Real.rpow_one]
    let xi : ℝ := A_xi * (t : ℝ) ^ (-(r / (1 + 2 * r)))
    have hxi_pos : 0 < xi := by positivity
    have hcM_xi_pos : 0 < c_M * xi := mul_pos hc_M_pos hxi_pos
    have hcM_xi_lt : c_M * xi < ε₂ := by
      have ht_gt : (c_M * A_xi / ε₂) ^ ((1 + 2 * r) / r) < (t : ℝ) :=
        lt_of_le_of_lt
          (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) hbig
      have hpow_r : c_M * A_xi / ε₂ < (t : ℝ) ^ (r / (1 + 2 * r)) := by
        rcases le_or_gt (c_M * A_xi / ε₂) 0 with hle | hpos
        · exact hle.trans_lt (Real.rpow_pos_of_pos ht_pos _)
        · calc c_M * A_xi / ε₂
              = ((c_M * A_xi / ε₂) ^ ((1 + 2 * r) / r)) ^ (r / (1 + 2 * r)) := by
                rw [← Real.rpow_mul hpos.le,
                  show ((1 + 2 * r) / r) * (r / (1 + 2 * r)) = 1 by field_simp [hr.ne', h12r.ne'],
                  Real.rpow_one]
            _ < (t : ℝ) ^ (r / (1 + 2 * r)) :=
                Real.rpow_lt_rpow (by positivity) ht_gt (div_pos hr h12r)
      have hmul : c_M * A_xi < ε₂ * (t : ℝ) ^ (r / (1 + 2 * r)) :=
        ((div_lt_iff₀ hε₂).mp hpow_r).trans_eq (mul_comm _ _)
      calc c_M * xi = (c_M * A_xi) * (t : ℝ) ^ (-(r / (1 + 2 * r))) := by dsimp [xi]; ring
        _ < (ε₂ * (t : ℝ) ^ (r / (1 + 2 * r))) * (t : ℝ) ^ (-(r / (1 + 2 * r))) :=
            mul_lt_mul_of_pos_right hmul (Real.rpow_pos_of_pos ht_pos _)
        _ = ε₂ := by
            rw [mul_assoc, ← Real.rpow_add ht_pos, add_neg_cancel, Real.rpow_zero, mul_one]
    obtain ⟨hne_eps, hlog_eps⟩ := hup eps heps_pos heps_lt
    have hlog_xi := hlo (c_M * xi) hcM_xi_pos hcM_xi_lt
    have hD_lb : g'' * xi ^ (-(1 / r)) ≤
        Real.log ((klCoveringNumber (c_M * xi) (holderDensitySet M α lam n)).toNat : ℝ) := by
      have hrpow_mul : (c_M * xi) ^ (-(1 / r)) = c_M ^ (-(1 / r)) * xi ^ (-(1 / r)) := by
        rw [Real.rpow_neg hcM_xi_pos.le, Real.mul_rpow hc_M_pos.le hxi_pos.le, mul_inv,
          ← Real.rpow_neg hc_M_pos.le, ← Real.rpow_neg hxi_pos.le]
      calc g'' * xi ^ (-(1 / r)) = g' * (c_M * xi) ^ (-(1 / r)) := by
            dsimp [g'']; rw [hrpow_mul]; ring
        _ ≤ Real.log ((klCoveringNumber (c_M * xi) (holderDensitySet M α lam n)).toNat : ℝ) :=
            hlog_xi
    have hD_eq : g'' * xi ^ (-(1 / r)) = 2 * C_up * (t : ℝ) ^ (1 / (1 + 2 * r)) := by
      have hrpow_xi : xi ^ (-(1 / r)) = A_xi ^ (-(1 / r)) * (t : ℝ) ^ (1 / (1 + 2 * r)) := by
        dsimp [xi]
        rw [Real.rpow_neg hxi_pos.le,
          Real.mul_rpow hA_xi_pos.le (Real.rpow_nonneg ht_pos.le _),
          mul_inv, ← Real.rpow_neg hA_xi_pos.le, ← Real.rpow_neg (Real.rpow_nonneg ht_pos.le _),
          ← Real.rpow_mul ht_pos.le,
          show (-(r / (1 + 2 * r))) * (-(1 / r)) = 1 / (1 + 2 * r) by
            field_simp [hr.ne', h12r.ne']]
      have hAxi_pow : A_xi ^ (-(1 / r)) = 2 * C_up / g'' := by
        dsimp [A_xi]
        rw [← Real.rpow_mul (by positivity),
          show r * (-(1 / r)) = -1 by field_simp [hr.ne'],
          Real.rpow_neg_one, inv_div]
      rw [hrpow_xi, hAxi_pow]
      field_simp [hg''_pos.ne']
    have hG_bound : Real.log ((klCoveringNumber eps (holderDensitySet M α lam n)).toNat : ℝ) +
        (t : ℝ) * eps ^ 2 ≤ C_up * (t : ℝ) ^ (1 / (1 + 2 * r)) := by
      have h1 : (t : ℝ) * (eps ^ 2 + (t : ℝ)⁻¹ * (G' * eps ^ (-(1 / r)))) =
          C_up * (t : ℝ) ^ (1 / (1 + 2 * r)) := by
        rw [upper_rate_identity hr hG' ht_pos]
        calc (t : ℝ) * (C_up * (t : ℝ) ^ (-(2 * r / (1 + 2 * r))))
            = C_up * ((t : ℝ) ^ (1 : ℝ) * (t : ℝ) ^ (-(2 * r / (1 + 2 * r)))) := by
              rw [Real.rpow_one]; ring
          _ = C_up * (t : ℝ) ^ (1 / (1 + 2 * r)) := by
              rw [← Real.rpow_add ht_pos]; congr 2; field_simp [h12r.ne']; ring
      have h2 : Real.log ((klCoveringNumber eps (holderDensitySet M α lam n)).toNat : ℝ) +
          (t : ℝ) * eps ^ 2 ≤ (t : ℝ) * (eps ^ 2 + (t : ℝ)⁻¹ * (G' * eps ^ (-(1 / r)))) := by
        have hmul := mul_le_mul_of_nonneg_left hlog_eps ht_pos.le
        have hinv : (t : ℝ) * ((t : ℝ)⁻¹ * (G' * eps ^ (-(1 / r)))) = G' * eps ^ (-(1 / r)) := by
          field_simp [ht_pos.ne']
        linarith
      exact h2.trans_eq h1
    have hAxi_id : g'' * A_xi ^ (-(1 / r)) / 2 = C_up := by
      have h1 : A_xi ^ (-(1 / r)) = 2 * C_up / g'' := by
        dsimp [A_xi]
        rw [← Real.rpow_mul (by positivity), show r * (-(1 / r)) = -1 by field_simp [hr.ne'],
          Real.rpow_neg_one, inv_div]
      rw [h1]; field_simp [hg''_pos.ne']
    have hAxi_id' : g'' * A_xi ^ (-r⁻¹) / 2 = C_up := by
      simpa only [one_div] using hAxi_id
    have ht_log2 : Real.log 2 < C_up * (t : ℝ) ^ (1 / (1 + 2 * r)) := by
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
      have ht_gt : (Real.log 2 / C_up) ^ (1 + 2 * r) < (t : ℝ) := by
        have hgt0 : (Real.log 2 / (g'' * A_xi ^ (-(1 / r)) / 2)) ^ (1 + 2 * r) < (t : ℝ) :=
          lt_of_le_of_lt
            (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) hbig
        simpa only [one_div, hAxi_id'] using hgt0
      have hpow_lt : Real.log 2 / C_up < (t : ℝ) ^ (1 / (1 + 2 * r)) := by
        calc Real.log 2 / C_up
            = ((Real.log 2 / C_up) ^ (1 + 2 * r)) ^ (1 / (1 + 2 * r)) := by
              rw [← Real.rpow_mul (by positivity), mul_one_div_cancel h12r.ne', Real.rpow_one]
          _ < (t : ℝ) ^ (1 / (1 + 2 * r)) := Real.rpow_lt_rpow (by positivity) ht_gt (by positivity)
      exact (div_lt_iff₀' hC_up_pos).mp hpow_lt
    have hD_gt_log2 : Real.log 2 <
        Real.log ((klCoveringNumber (c_M * xi) (holderDensitySet M α lam n)).toNat : ℝ) := by
      have hCup_pos : 0 < C_up * (t : ℝ) ^ (1 / (1 + 2 * r)) := by positivity
      linarith [hD_lb, hD_eq, ht_log2]
    have hfin_xi := klCoveringNumber_holder_ne_top hM.le hα hα1 hlam.le n hcM_xi_pos
    have hN_ge2 : 2 ≤ klCoveringNumber (c_M * xi) (holderDensitySet M α lam n) := by
      have hlt1 : (1 : ℝ) <
          ((klCoveringNumber (c_M * xi) (holderDensitySet M α lam n)).toNat : ℝ) := by
        by_contra hle1
        push Not at hle1
        have hlog_le0 : Real.log ((klCoveringNumber (c_M * xi)
            (holderDensitySet M α lam n)).toNat : ℝ) ≤ 0 := by
          rcases le_or_gt ((klCoveringNumber (c_M * xi)
              (holderDensitySet M α lam n)).toNat : ℝ) 0 with h0 | hpos
          · have hnat0 : (klCoveringNumber (c_M * xi) (holderDensitySet M α lam n)).toNat = 0 := by
              exact_mod_cast le_antisymm h0 (Nat.cast_nonneg _)
            simp [hnat0]
          · exact Real.log_nonpos hpos.le hle1
        linarith [Real.log_pos one_lt_two]
      have hnat2 : 2 ≤ (klCoveringNumber (c_M * xi) (holderDensitySet M α lam n)).toNat := by
        have : (1 : ℕ) < (klCoveringNumber (c_M * xi) (holderDensitySet M α lam n)).toNat := by
          exact_mod_cast hlt1
        omega
      rw [← ENat.natCast_toNat hfin_xi]
      exact Nat.cast_le.mpr hnat2
    have h3 := proposition_3 zero_lt_one hxi_pos hne_eps hfin_xi hN_ge2 t
    set D_log := Real.log ((klCoveringNumber (c_M * xi) (holderDensitySet M α lam n)).toNat : ℝ)
    set N_log := Real.log ((klCoveringNumber eps (holderDensitySet M α lam n)).toNat : ℝ)
    have hD_pos : 0 < D_log := lt_trans (Real.log_pos one_lt_two) hD_gt_log2
    have hfrac : (N_log + (t : ℝ) * eps ^ 2 + Real.log 2) / D_log ≤
        1 / 2 + Real.log 2 / (2 * C_up * (t : ℝ) ^ (1 / (1 + 2 * r))) := by
      have hN_nn : 0 ≤ N_log := Real.log_natCast_nonneg _
      have hlog2_nn : 0 ≤ Real.log 2 := (Real.log_pos one_lt_two).le
      have hsum_nn : 0 ≤ N_log + (t : ℝ) * eps ^ 2 := add_nonneg hN_nn (by positivity)
      have hCup_pow_nn : 0 ≤ C_up * (t : ℝ) ^ (1 / (1 + 2 * r)) := by positivity
      have hden_ge : 2 * C_up * (t : ℝ) ^ (1 / (1 + 2 * r)) ≤ D_log := by
        calc 2 * C_up * (t : ℝ) ^ (1 / (1 + 2 * r)) = g'' * xi ^ (-(1 / r)) := hD_eq.symm
          _ ≤ D_log := hD_lb
      have hden_pos : 0 < 2 * C_up * (t : ℝ) ^ (1 / (1 + 2 * r)) := by positivity
      calc (N_log + (t : ℝ) * eps ^ 2 + Real.log 2) / D_log
          = (N_log + (t : ℝ) * eps ^ 2) / D_log + Real.log 2 / D_log := add_div _ _ _
        _ ≤ (C_up * (t : ℝ) ^ (1 / (1 + 2 * r))) / (2 * C_up * (t : ℝ) ^ (1 / (1 + 2 * r))) +
              Real.log 2 / (2 * C_up * (t : ℝ) ^ (1 / (1 + 2 * r))) :=
            add_le_add
              ((div_le_div_of_nonneg_right hG_bound hD_pos.le).trans
                (div_le_div_of_nonneg_left hCup_pow_nn hden_pos hden_ge))
              (div_le_div_of_nonneg_left hlog2_nn hden_pos hden_ge)
        _ = 1 / 2 + Real.log 2 / (2 * C_up * (t : ℝ) ^ (1 / (1 + 2 * r))) := by
            congr 1; field_simp [hC_up_pos.ne', (Real.rpow_pos_of_pos ht_pos _).ne']
    have h1_sub : 1 / 2 - Real.log 2 / (2 * C_up * (t : ℝ) ^ (1 / (1 + 2 * r))) ≤
        1 - (N_log + (t : ℝ) * eps ^ 2 + Real.log 2) / D_log := by linarith
    have hxi_sq : xi ^ 2 / 4 = (A_xi ^ 2 / 4) * (t : ℝ) ^ (-(2 * r / (1 + 2 * r))) := by
      dsimp [xi]
      rw [mul_pow, ← Real.rpow_natCast ((t : ℝ) ^ (-(r / (1 + 2 * r)))) 2,
        ← Real.rpow_mul ht_pos.le,
        show -(r / (1 + 2 * r)) * (2 : ℕ) = -(2 * r / (1 + 2 * r)) by push_cast; ring]
      ring
    have hcomb : C' * (t : ℝ) ^ (-(2 * r / (1 + 2 * r))) - K₀ * (t : ℝ)⁻¹ ≤
        (xi ^ 2 / 4) * (1 - (N_log + (t : ℝ) * eps ^ 2 + Real.log 2) / D_log) := by
      have hterm2 : (A_xi ^ 2 / 4) * (t : ℝ) ^ (-(2 * r / (1 + 2 * r))) *
          (Real.log 2 / (2 * C_up * (t : ℝ) ^ (1 / (1 + 2 * r)))) =
          (A_xi ^ 2 * Real.log 2 / (8 * C_up)) * (t : ℝ)⁻¹ := by
        have hpow_add : (t : ℝ) ^ (-(2 * r / (1 + 2 * r))) *
            ((t : ℝ) ^ (1 / (1 + 2 * r)))⁻¹ = (t : ℝ)⁻¹ := by
          rw [← Real.rpow_neg ht_pos.le, ← Real.rpow_add ht_pos,
            show -(2 * r / (1 + 2 * r)) + -(1 / (1 + 2 * r)) = -1 by
              field_simp [h12r.ne']; ring,
            Real.rpow_neg_one]
        calc (A_xi ^ 2 / 4) * (t : ℝ) ^ (-(2 * r / (1 + 2 * r))) *
              (Real.log 2 / (2 * C_up * (t : ℝ) ^ (1 / (1 + 2 * r))))
            = (A_xi ^ 2 * Real.log 2 / (8 * C_up)) *
                ((t : ℝ) ^ (-(2 * r / (1 + 2 * r))) *
                  ((t : ℝ) ^ (1 / (1 + 2 * r)))⁻¹) := by
              simp only [div_eq_mul_inv, mul_inv]; ring
          _ = (A_xi ^ 2 * Real.log 2 / (8 * C_up)) * (t : ℝ)⁻¹ := by rw [hpow_add]
      have hK_ge : A_xi ^ 2 * Real.log 2 / (8 * C_up) ≤ K₀ := by
        have hC_ge1 : Real.log 2 / C_up ≤ T₀ ^ (1 / (1 + 2 * r)) := by
          have h1 : (Real.log 2 / C_up) ^ (1 + 2 * r) ≤ T₀ := by
            have h1' : (Real.log 2 / (g'' * A_xi ^ (-(1 / r)) / 2)) ^ (1 + 2 * r) ≤ T₀ :=
              ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
            simpa only [one_div, hAxi_id'] using h1'
          calc Real.log 2 / C_up
              = ((Real.log 2 / C_up) ^ (1 + 2 * r)) ^ (1 / (1 + 2 * r)) := by
                rw [← Real.rpow_mul (by positivity), mul_one_div_cancel h12r.ne', Real.rpow_one]
            _ ≤ T₀ ^ (1 / (1 + 2 * r)) := Real.rpow_le_rpow (by positivity) h1 (by positivity)
        have h1 : A_xi ^ 2 * Real.log 2 / (8 * C_up) = C' * (Real.log 2 / C_up) := by
          dsimp [C']; simp only [div_eq_mul_inv, mul_inv]; ring
        have h2 : C' * (Real.log 2 / C_up) ≤ C' * T₀ ^ (1 / (1 + 2 * r)) :=
          mul_le_mul_of_nonneg_left hC_ge1 hC'_pos.le
        dsimp [K₀]; linarith
      calc C' * (t : ℝ) ^ (-(2 * r / (1 + 2 * r))) - K₀ * (t : ℝ)⁻¹
          ≤ C' * (t : ℝ) ^ (-(2 * r / (1 + 2 * r))) -
              (A_xi ^ 2 * Real.log 2 / (8 * C_up)) * (t : ℝ)⁻¹ :=
            sub_le_sub_left (mul_le_mul_of_nonneg_right hK_ge (inv_nonneg.mpr ht_pos.le)) _
        _ = (A_xi ^ 2 / 4) * (t : ℝ) ^ (-(2 * r / (1 + 2 * r))) *
              (1 / 2 - Real.log 2 / (2 * C_up * (t : ℝ) ^ (1 / (1 + 2 * r)))) := by
            rw [← hterm2]; dsimp [C']; ring
        _ = (xi ^ 2 / 4) *
              (1 / 2 - Real.log 2 / (2 * C_up * (t : ℝ) ^ (1 / (1 + 2 * r)))) := by
            rw [hxi_sq]
        _ ≤ (xi ^ 2 / 4) * (1 - (N_log + (t : ℝ) * eps ^ 2 + Real.log 2) / D_log) :=
            mul_le_mul_of_nonneg_left h1_sub (by positivity)
    exact hcomb.trans h3
  · have htle : (t : ℝ) ≤ T₀ := le_of_not_gt hbig
    have hpow_le : (t : ℝ) ^ (1 / (1 + 2 * r)) ≤ T₀ ^ (1 / (1 + 2 * r)) :=
      Real.rpow_le_rpow ht_pos.le htle (by positivity)
    have hnonpos : C' * (t : ℝ) ^ (-(2 * r / (1 + 2 * r))) - K₀ * (t : ℝ)⁻¹ ≤ 0 := by
      have hfactor : (t : ℝ) ^ (-(2 * r / (1 + 2 * r))) =
          (t : ℝ) ^ (1 / (1 + 2 * r)) * (t : ℝ)⁻¹ := by
        rw [← Real.rpow_neg_one (t : ℝ), ← Real.rpow_add ht_pos]
        congr 1; field_simp [h12r.ne']; ring
      rw [hfactor]
      have hsub : C' * (t : ℝ) ^ (1 / (1 + 2 * r)) ≤ K₀ := by
        dsimp [K₀]
        linarith [mul_le_mul_of_nonneg_left hpow_le hC'_pos.le]
      have := mul_le_mul_of_nonneg_right hsub (inv_nonneg.mpr ht_pos.le)
      linarith
    exact hnonpos.trans (minimaxRiskSet_nonneg _ t)

/-- **Proposition 4 (`\label{tig}`, minimax learning rate for Hölder density classes)**:
for `M > 1`, `0 < α ≤ 1`, `lam > 0`, and `n : ℕ`, with $r = n + \alpha$, there exist constants
`C' > 0`, `C > 0`, and `K ≥ 0` (so $K t^{-1} = O(t^{-1})$) such that for all `t ≥ 1`,
$C' t^{-2r / (1 + 2r)} - K t^{-1} \le C_t \le C t^{-2r / (1 + 2r)}$. -/
theorem proposition_4 {M α lam : ℝ} (hM : 1 < M) (hα : 0 < α) (hα1 : α ≤ 1)
    (hlam : 0 < lam) (n : ℕ) :
    ∃ C' > 0, ∃ C > 0, ∃ K ≥ 0, ∀ t : ℕ, 1 ≤ t →
      C' * (t : ℝ) ^ (-(2 * ((n : ℝ) + α) / (1 + 2 * ((n : ℝ) + α)))) - K * (t : ℝ)⁻¹ ≤
        minimaxRiskSet (holderDensitySet M α lam n) t ∧
      minimaxRiskSet (holderDensitySet M α lam n) t ≤
        C * (t : ℝ) ^ (-(2 * ((n : ℝ) + α) / (1 + 2 * ((n : ℝ) + α)))) := by
  obtain ⟨C', hC', K, hK, hlo⟩ := proposition_4_lower hM hα hα1 hlam n
  obtain ⟨C, hC, hup⟩ := proposition_4_upper hM.le hα hα1 hlam.le n
  exact ⟨C', hC', C, hC, K, hK, fun t ht ↦ ⟨hlo t ht, hup t ht⟩⟩

/-- Learning efficiency corollary of Proposition 4: for `1 ≤ M`, `0 < α ≤ 1`, `0 ≤ lam`, and
`n : ℕ`, the Hölder density class has learning efficiency `(t : ℝ) ^ (-2r / (1 + 2r))` where
$r = n + \alpha$. -/
theorem proposition_4_learning_efficiency {M α lam : ℝ} (hM : 1 ≤ M) (hα : 0 < α) (hα1 : α ≤ 1)
    (hlam : 0 ≤ lam) (n : ℕ) :
    HasLearningEfficiency (minimaxRiskSet (holderDensitySet M α lam n))
      (fun t : ℕ ↦ (t : ℝ) ^ (-(2 * ((n : ℝ) + α) / (1 + 2 * ((n : ℝ) + α))))) := by
  obtain ⟨C, hC, hup⟩ := proposition_4_upper hM hα hα1 hlam n
  let r : ℝ := (n : ℝ) + α
  have hr : 0 < r := by positivity
  rw [hasLearningEfficiency_iff_eventually_le]
  refine ⟨?_, ?_, C, hC.le, ?_⟩
  · exact (tendsto_rpow_neg_atTop (by positivity : 0 < 2 * r / (1 + 2 * r))).comp
      tendsto_natCast_atTop_atTop
  · refine (Filter.eventually_ge_atTop 1).mono fun t ht ↦ ?_
    have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
    exact Real.rpow_pos_of_pos ht_pos _
  · refine (Filter.eventually_ge_atTop 1).mono fun t ht ↦ ?_
    have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
    have hrpow_pos : 0 < (t : ℝ) ^ (-(2 * r / (1 + 2 * r))) := Real.rpow_pos_of_pos ht_pos _
    rw [div_le_iff₀ hrpow_pos]
    exact hup t ht

end Proposition4

end Papers.arxiv_2408_14949
