module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# Subdivision Scheme and Laurent Symbol Support

Self-contained support definitions and theorems for finitely supported mask Laurent polynomials,
formal bilateral Laurent series, and convergent stationary binary subdivision schemes used by
`Papers.arxiv_2410_12625.SubdivisionActivation` and `Papers.arxiv_2410_12625.SplineActivation`.
-/

@[expose] public section

open scoped ENNReal LaurentPolynomial

namespace LaurentPolynomial

/-- Laurent polynomial symbol associated to a finitely supported integer mask `a : ℤ → R`. -/
noncomputable def ofMask {R : Type*} [Semiring R] (a : ℤ → R)
    (ha : (Function.support a).Finite) : R[T;T⁻¹] :=
  AddMonoidAlgebra.ofCoeff (Finsupp.ofSupportFinite a ha)

/-- The `i`-th coefficient of `LaurentPolynomial.ofMask a ha` equals `a i`. -/
@[simp] theorem coeff_ofMask {R : Type*} [Semiring R] {a : ℤ → R}
    (ha : (Function.support a).Finite) (i : ℤ) :
    (ofMask a ha).coeff i = a i := rfl

/-- Evaluation of a Laurent polynomial at a unit `u : Rˣ` as a ring homomorphism. -/
noncomputable def evalUnit {R : Type*} [CommRing R] (u : Rˣ) : R[T;T⁻¹] →+* R :=
  eval₂ (RingHom.id R) u

/-- Evaluating a Laurent polynomial at `1 : Rˣ` sums all of its coefficients. -/
theorem evalUnit_one_apply {R : Type*} [CommRing R] (p : R[T;T⁻¹]) :
    evalUnit 1 p = p.coeff.sum (fun _ c ↦ c) := by
  change eval₂ (algebraMap R R) (1 : Rˣ) p = _
  rw [eval₂_eq_smeval, smeval_eq_sum]
  refine Finsupp.sum_congr fun _ _ ↦ ?_
  simp

/-- Evaluating `ofMask b hb` at `1` equals the finite sum over any finset containing `support b`. -/
theorem evalUnit_one_ofMask_eq_sum {R : Type*} [CommRing R] {b : ℤ → R}
    (hb : (Function.support b).Finite) {s : Finset ℤ}
    (hs : ∀ i : ℤ, b i ≠ 0 → i ∈ s) :
    evalUnit 1 (ofMask b hb) = ∑ i ∈ s, b i := by
  rw [evalUnit_one_apply, Finsupp.sum]
  refine Finset.sum_subset
    (fun i hi ↦ hs i (by simpa [coeff_ofMask] using Finsupp.mem_support_iff.mp hi)) ?_
  intro i _ hi
  simpa [coeff_ofMask] using Finsupp.notMem_support_iff.mp hi

/-- Coefficient of `(1 + T 1) * q` at index `i`. -/
theorem coeff_one_add_T_mul {R : Type*} [CommRing R] (q : R[T;T⁻¹]) (i : ℤ) :
    ((1 + T 1) * q).coeff i = q.coeff i + q.coeff (i - 1) := by
  rw [add_mul, one_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  congr 1
  induction q using LaurentPolynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ =>
    rw [mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp₁, hp₂]
  | C_mul_T n r =>
    rw [T_mul, mul_assoc, ← T_add, ← single_eq_C_mul_T, ← single_eq_C_mul_T]
    simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases h : n + 1 = i
    · have h' : n = i - 1 := by omega
      simp [h']
    · have h' : n ≠ i - 1 := by omega
      simp [h, h']

/-- Support contraction under multiplication by `1 + T 1`: if `p = (1 + T 1) * q` and `p` is
supported in `[0, d + 1]`, then `q` is supported in `[0, d]`. -/
theorem coeff_eq_zero_outside_Icc_of_one_add_T_mul {p q : ℝ[T;T⁻¹]} {d : ℕ}
    (hpq : p = (1 + T 1) * q)
    (hp : ∀ i : ℤ, p.coeff i ≠ 0 → 0 ≤ i ∧ i ≤ (d : ℤ) + 1)
    {l : ℤ} (hl : q.coeff l ≠ 0) :
    0 ≤ l ∧ l ≤ (d : ℤ) := by
  have hne : q.coeff.support.Nonempty := ⟨l, Finsupp.mem_support_iff.mpr hl⟩
  set kmin := q.coeff.support.min' hne
  set kmax := q.coeff.support.max' hne
  have hkmin_mem : kmin ∈ q.coeff.support := Finset.min'_mem _ hne
  have hkmax_mem : kmax ∈ q.coeff.support := Finset.max'_mem _ hne
  have hl_ge : kmin ≤ l := Finset.min'_le _ _ (Finsupp.mem_support_iff.mpr hl)
  have hl_le : l ≤ kmax := Finset.le_max' _ _ (Finsupp.mem_support_iff.mpr hl)
  have hkmin_pred : q.coeff (kmin - 1) = 0 := by
    by_contra h
    have := Finset.min'_le _ _ (Finsupp.mem_support_iff.mpr h)
    omega
  have hkmax_succ : q.coeff (kmax + 1) = 0 := by
    by_contra h
    have := Finset.le_max' _ _ (Finsupp.mem_support_iff.mpr h)
    omega
  have hp_min : p.coeff kmin ≠ 0 := by
    rw [hpq, coeff_one_add_T_mul, hkmin_pred, add_zero]
    exact Finsupp.mem_support_iff.mp hkmin_mem
  have hp_max : p.coeff (kmax + 1) ≠ 0 := by
    rw [hpq, coeff_one_add_T_mul, hkmax_succ, zero_add, add_sub_cancel_right]
    exact Finsupp.mem_support_iff.mp hkmax_mem
  exact ⟨(hp kmin hp_min).1.trans hl_ge, by linarith [(hp (kmax + 1) hp_max).2, hl_le]⟩

/-- If `p = (1 + T 1) * q` and `evalUnit 1 p = 2`, then `evalUnit 1 q = 1`. -/
theorem evalUnit_one_of_eq_one_add_T_mul {p q : ℝ[T;T⁻¹]}
    (hpq : p = (1 + T 1) * q) (hp : evalUnit 1 p = 2) :
    evalUnit 1 q = 1 := by
  have h1 : evalUnit (1 : ℝˣ) (1 + T 1) = 2 := by
    rw [map_add, map_one, evalUnit, eval₂_T, zpow_one, Units.val_one]
    norm_num
  have hmul := congrArg (evalUnit (1 : ℝˣ)) hpq
  rw [map_mul, h1, hp] at hmul
  linarith

/-- Factorization and unit-evaluation identities for the degree-`d` binomial B-spline symbol. -/
theorem binomialSymbol_parity_and_factorization (d : ℕ) :
    let p : ℝ[T;T⁻¹] := C ((2 : ℝ)⁻¹ ^ d) * (1 + T 1) ^ (d + 1)
    let q : ℝ[T;T⁻¹] := C ((2 : ℝ)⁻¹ ^ d) * (1 + T 1) ^ d
    p = (1 + T 1) * q ∧ evalUnit 1 p = 2 ∧ evalUnit (-1) p = 0 ∧
      True ∧ True ∧ evalUnit 1 q = 1 := by
  dsimp only
  have h1T : evalUnit (1 : ℝˣ) (1 + T 1) = 2 := by
    rw [map_add, map_one, evalUnit, eval₂_T, zpow_one, Units.val_one]; norm_num
  have hm1T : evalUnit (-1 : ℝˣ) (1 + T 1) = 0 := by
    rw [map_add, map_one, evalUnit, eval₂_T, zpow_one, Units.val_neg, Units.val_one]; norm_num
  have hC : ∀ (u : ℝˣ) (r : ℝ), evalUnit u (C r) = r := fun u r ↦ by
    rw [evalUnit, eval₂_C]; rfl
  have hq1 : evalUnit 1 (C ((2 : ℝ)⁻¹ ^ d) * (1 + T 1) ^ d) = 1 := by
    rw [map_mul, hC, map_pow, h1T, ← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow]
  refine ⟨?_, ?_, ?_, trivial, trivial, hq1⟩
  · rw [pow_succ']; ring
  · rw [map_mul, hC, map_pow, h1T, pow_succ, ← mul_assoc, ← mul_pow,
      inv_mul_cancel₀ (by norm_num), one_pow, one_mul]
  · rw [map_mul, hC, map_pow, hm1T, zero_pow (Nat.succ_ne_zero d), mul_zero]

end LaurentPolynomial

namespace Subdivision

/-- Bi-infinite discrete Heaviside sequence taking value `0` on negative integers and `1` on
nonnegative integers. -/
def heavisideSeq {R : Type*} [Zero R] [One R] (l : ℤ) : R :=
  if l < 0 then 0 else 1

/-- Definitional unfolding of `Subdivision.heavisideSeq`. -/
theorem heavisideSeq_def {R : Type*} [Zero R] [One R] (l : ℤ) :
    heavisideSeq (R := R) l = if l < 0 then 0 else 1 := rfl

/-- `heavisideSeq` vanishes on negative integers. -/
@[simp] theorem heavisideSeq_of_neg {R : Type*} [Zero R] [One R] {l : ℤ} (hl : l < 0) :
    heavisideSeq (R := R) l = 0 := by
  simp [heavisideSeq, hl]

/-- `heavisideSeq` equals `1` on nonnegative integers. -/
@[simp] theorem heavisideSeq_of_nonneg {R : Type*} [Zero R] [One R] {l : ℤ} (hl : 0 ≤ l) :
    heavisideSeq (R := R) l = 1 := by
  simp [heavisideSeq, not_lt.mpr hl]

/-- `heavisideSeq` belongs to `ℓ^∞(ℤ)`. -/
theorem memℓp_infty_heavisideSeq : Memℓp (heavisideSeq (R := ℝ)) ∞ := by
  rw [memℓp_infty_iff]
  refine ⟨1, ?_⟩
  rintro _ ⟨l, rfl⟩
  dsimp only
  rw [heavisideSeq_def]
  split_ifs <;> norm_num

/-- Bundled discrete Heaviside sequence in `lp (fun _ : ℤ ↦ ℝ) ∞`. -/
noncomputable def heavisideLp : lp (fun _ : ℤ ↦ ℝ) ∞ :=
  ⟨heavisideSeq, memℓp_infty_heavisideSeq⟩

/-- Pointwise evaluation of `Subdivision.heavisideLp`. -/
@[simp] theorem heavisideLp_apply (l : ℤ) : heavisideLp l = heavisideSeq l := rfl

/-- Formal bilateral Laurent series with coefficients in `R` indexed by `ℤ`. -/
structure BilateralSeries (R : Type*) where
  /-- The `i`-th coefficient of the bilateral series. -/
  coeff : ℤ → R

namespace BilateralSeries

/-- Extensionality for formal bilateral Laurent series. -/
@[ext] theorem ext {R : Type*} {s t : BilateralSeries R} (h : ∀ i : ℤ, s.coeff i = t.coeff i) :
    s = t := by
  cases s; cases t; congr; funext i; exact h i

/-- Wrap an integer-indexed sequence as a `BilateralSeries`. -/
def ofSeq {R : Type*} (c : ℤ → R) : BilateralSeries R := ⟨c⟩

/-- The `i`-th coefficient of `ofSeq c` is `c i`. -/
@[simp] theorem ofSeq_coeff {R : Type*} (c : ℤ → R) (i : ℤ) : (ofSeq c).coeff i = c i := rfl

/-- Wrap a bounded sequence in `lp (fun _ : ℤ ↦ ℝ) ∞` as a `BilateralSeries ℝ`. -/
noncomputable def ofLp (c : lp (fun _ : ℤ ↦ ℝ) ∞) : BilateralSeries ℝ :=
  ⟨fun i ↦ c i⟩

/-- The `i`-th coefficient of `ofLp c` is `c i`. -/
@[simp] theorem ofLp_coeff (c : lp (fun _ : ℤ ↦ ℝ) ∞) (i : ℤ) :
    (ofLp c).coeff i = c i := rfl

/-- Dyadic upsampling `S(z) ↦ S(z^2)` on formal bilateral Laurent series. -/
def compSq {R : Type*} [Zero R] (s : BilateralSeries R) : BilateralSeries R :=
  ⟨fun i ↦ if 2 ∣ i then s.coeff (i / 2) else 0⟩

/-- Cauchy convolution action of `R[T;T⁻¹]` on `BilateralSeries R`. -/
noncomputable instance instSMul {R : Type*} [Semiring R] :
    SMul (R[T;T⁻¹]) (BilateralSeries R) where
  smul p s := ⟨fun i ↦ ∑ k ∈ p.coeff.support, p.coeff k * s.coeff (i - k)⟩

/-- Coefficient formula for `p • s`. -/
theorem smul_coeff {R : Type*} [Semiring R] (p : R[T;T⁻¹]) (s : BilateralSeries R) (i : ℤ) :
    (p • s).coeff i = ∑ k ∈ p.coeff.support, p.coeff k * s.coeff (i - k) := rfl

/-- Coefficient formula for `p • s` as an infinite sum over `ℤ`. -/
theorem smul_coeff_eq_tsum (p : ℝ[T;T⁻¹]) (s : BilateralSeries ℝ) (i : ℤ) :
    (p • s).coeff i = ∑' k : ℤ, p.coeff k * s.coeff (i - k) := by
  rw [smul_coeff, tsum_eq_sum]
  intro k hk
  rw [Finsupp.notMem_support_iff.mp hk, zero_mul]

/-- Coefficient formula for `p • s.compSq` as an infinite sum over `ℤ`. -/
theorem smul_compSq_coeff_eq_tsum (p : ℝ[T;T⁻¹]) (s : BilateralSeries ℝ) (i : ℤ) :
    (p • s.compSq).coeff i = ∑' m : ℤ, s.coeff m * p.coeff (i - 2 * m) := by
  classical
  rw [smul_coeff]
  let F : Finset ℤ := p.coeff.support.image fun k ↦ (i - k) / 2
  rw [tsum_eq_sum (s := F)]
  · have h1 : (∑ k ∈ p.coeff.support, p.coeff k * s.compSq.coeff (i - k)) =
        ∑ k ∈ {k ∈ p.coeff.support | 2 ∣ (i - k)}, p.coeff k * s.coeff ((i - k) / 2) := by
      rw [← Finset.sum_filter_add_sum_filter_not p.coeff.support (fun k ↦ 2 ∣ (i - k))]
      have hzero : ∑ k ∈ {k ∈ p.coeff.support | ¬ 2 ∣ (i - k)},
          p.coeff k * s.compSq.coeff (i - k) = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        simp only [Finset.mem_filter] at hk
        simp [compSq, hk.2]
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp only [Finset.mem_filter] at hk
      simp [compSq, hk.2]
    have h2 : (∑ m ∈ F, s.coeff m * p.coeff (i - 2 * m)) =
        ∑ m ∈ {m ∈ F | i - 2 * m ∈ p.coeff.support}, s.coeff m * p.coeff (i - 2 * m) := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun m hm hnot ↦ ?_).symm
      simp only [Finset.mem_filter, hm, true_and] at hnot
      rw [Finsupp.notMem_support_iff.mp hnot, mul_zero]
    rw [h1, h2]
    refine Finset.sum_bij' (fun k _ ↦ (i - k) / 2) (fun m _ ↦ i - 2 * m) ?_ ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter] at hk ⊢
      refine ⟨Finset.mem_image.mpr ⟨k, hk.1, rfl⟩, ?_⟩
      obtain ⟨m, hm⟩ := hk.2
      have : i - 2 * ((i - k) / 2) = k := by omega
      rw [this]
      exact hk.1
    · intro m hm
      simp only [Finset.mem_filter] at hm ⊢
      exact ⟨hm.2, ⟨m, by omega⟩⟩
    · intro k hk
      simp only [Finset.mem_filter] at hk
      obtain ⟨m, hm⟩ := hk.2
      omega
    · intro m _
      omega
    · intro k hk
      simp only [Finset.mem_filter] at hk
      obtain ⟨m, hm⟩ := hk.2
      have : i - 2 * ((i - k) / 2) = k := by omega
      rw [this, mul_comm]
  · intro m hm
    have hp0 : p.coeff (i - 2 * m) = 0 := by
      by_contra hne
      exact hm (Finset.mem_image.mpr ⟨i - 2 * m, Finsupp.mem_support_iff.mpr hne, by omega⟩)
    rw [hp0, mul_zero]

/-- Associativity of the `R[T;T⁻¹]` action on `BilateralSeries R`. -/
theorem mul_smul_eq (p q : ℝ[T;T⁻¹]) (s : BilateralSeries ℝ) :
    (p * q) • s = p • (q • s) := by
  ext i
  induction p using LaurentPolynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ =>
    rw [add_mul]
    have hadd : ∀ (a b : ℝ[T;T⁻¹]) (u : BilateralSeries ℝ),
        ((a + b) • u).coeff i = (a • u).coeff i + (b • u).coeff i := by
      intro a b u
      rw [smul_coeff_eq_tsum, smul_coeff_eq_tsum, smul_coeff_eq_tsum]
      have ha : Summable (fun k : ℤ ↦ a.coeff k * u.coeff (i - k)) :=
        summable_of_ne_finset_zero (s := a.coeff.support) fun k hk ↦ by
          rw [Finsupp.notMem_support_iff.mp hk, zero_mul]
      have hb : Summable (fun k : ℤ ↦ b.coeff k * u.coeff (i - k)) :=
        summable_of_ne_finset_zero (s := b.coeff.support) fun k hk ↦ by
          rw [Finsupp.notMem_support_iff.mp hk, zero_mul]
      rw [← ha.tsum_add hb]
      refine tsum_congr fun k ↦ by
        rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, add_mul]
    rw [hadd, hadd, hp₁, hp₂]
  | C_mul_T n r =>
    have hCT : ∀ (u : BilateralSeries ℝ) (j : ℤ),
        ((LaurentPolynomial.C r * LaurentPolynomial.T n) • u).coeff j = r * u.coeff (j - n) := by
      intro u j
      rw [smul_coeff_eq_tsum, ← LaurentPolynomial.single_eq_C_mul_T, tsum_eq_single n]
      · simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
      · intro k hk
        simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Ne.symm hk, ite_false,
          zero_mul]
    rw [hCT]
    have hmul_coeff : ∀ k : ℤ,
        ((LaurentPolynomial.C r * LaurentPolynomial.T n) * q).coeff k = r * q.coeff (k - n) := by
      intro k
      induction q using LaurentPolynomial.induction_on' with
      | add q₁ q₂ hq₁ hq₂ =>
        rw [mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
          AddMonoidAlgebra.coeff_add, Finsupp.add_apply, mul_add, hq₁, hq₂]
      | C_mul_T m t =>
        rw [mul_assoc, ← mul_assoc (LaurentPolynomial.T n), LaurentPolynomial.T_mul, mul_assoc,
          ← LaurentPolynomial.T_add, ← mul_assoc, ← map_mul,
          ← LaurentPolynomial.single_eq_C_mul_T, ← LaurentPolynomial.single_eq_C_mul_T]
        simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
        by_cases h : n + m = k
        · have h' : m = k - n := by omega
          simp [h']
        · have h' : m ≠ k - n := by omega
          simp [h, h']
    rw [smul_coeff_eq_tsum, smul_coeff_eq_tsum, ← tsum_mul_left]
    simp_rw [hmul_coeff, mul_assoc]
    refine (Equiv.tsum_eq (Equiv.addRight n)
      (fun k ↦ r * (q.coeff (k - n) * s.coeff (i - k)))).symm.trans ?_
    refine tsum_congr fun k ↦ ?_
    change r * (q.coeff (k + n - n) * s.coeff (i - (k + n))) =
      r * (q.coeff k * s.coeff (i - n - k))
    rw [add_sub_cancel_right]
    congr 3; omega

/-- Coefficient formula for `(ofMask a ha) • (ofLp c).compSq`. -/
theorem ofMask_smul_compSq_ofLp_coeff {a : ℤ → ℝ} (ha : (Function.support a).Finite)
    (c : lp (fun _ : ℤ ↦ ℝ) ∞) (i : ℤ) :
    ((LaurentPolynomial.ofMask a ha) • (ofLp c).compSq).coeff i =
      ∑' m : ℤ, c m * a (i - 2 * m) := by
  rw [smul_compSq_coeff_eq_tsum]
  simp only [ofLp_coeff, LaurentPolynomial.coeff_ofMask]

/-- Coefficientwise equality of upsampled and ordinary Cauchy convolutions. -/
theorem tsum_mul_coeff_eq_of_smul_compSq_eq {p q : ℝ[T;T⁻¹]} {s : BilateralSeries ℝ}
    (h : p • s.compSq = q • s) (i : ℤ) :
    (∑' m : ℤ, s.coeff m * p.coeff (i - 2 * m)) =
      ∑' l : ℤ, q.coeff l * s.coeff (i - l) := by
  have hi := congrArg (fun u : BilateralSeries ℝ ↦ u.coeff i) h
  rw [smul_compSq_coeff_eq_tsum, smul_coeff_eq_tsum] at hi
  exact hi

/-- Coefficientwise equality of upsampled and ordinary Cauchy convolutions for masks and
`ℓ^∞`. -/
theorem tsum_lp_mul_mask_eq_of_smul_compSq_eq {a b : ℤ → ℝ}
    (ha : (Function.support a).Finite) (hb : (Function.support b).Finite)
    {c : lp (fun _ : ℤ ↦ ℝ) ∞}
    (h : (LaurentPolynomial.ofMask a ha) • (ofLp c).compSq =
      (LaurentPolynomial.ofMask b hb) • ofLp c)
    (i : ℤ) :
    (∑' m : ℤ, c m * a (i - 2 * m)) = ∑' m : ℤ, b m * c (i - m) := by
  simpa only [ofLp_coeff, LaurentPolynomial.coeff_ofMask] using
    tsum_mul_coeff_eq_of_smul_compSq_eq h i

end BilateralSeries

private lemma one_add_T_smul_compSq_heaviside :
    ((1 + LaurentPolynomial.T 1 : ℝ[T;T⁻¹]) •
      (BilateralSeries.ofSeq (heavisideSeq (R := ℝ))).compSq) =
      BilateralSeries.ofSeq (heavisideSeq (R := ℝ)) := by
  ext i
  rw [BilateralSeries.smul_coeff_eq_tsum]
  have h1 : ∀ k : ℤ, (1 + LaurentPolynomial.T 1 : ℝ[T;T⁻¹]).coeff k =
      (if k = 0 then (1 : ℝ) else 0) + (if k = 1 then 1 else 0) := fun k ↦ by
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ← LaurentPolynomial.T_zero,
      LaurentPolynomial.T_apply, LaurentPolynomial.T_apply]
    simp [eq_comm]
  rw [tsum_eq_sum (s := ({0, 1} : Finset ℤ))]
  · rw [Finset.sum_pair (by decide : (0 : ℤ) ≠ 1)]
    simp only [h1, ite_true, zero_ne_one, one_ne_zero, ite_false, add_zero, zero_add, one_mul,
      sub_zero, BilateralSeries.compSq, BilateralSeries.ofSeq_coeff]
    rcases lt_or_ge i 0 with hlt | hge
    · rw [heavisideSeq_of_neg hlt]
      split_ifs
      · rw [heavisideSeq_of_neg (by omega), heavisideSeq_of_neg (by omega), add_zero]
      · rw [heavisideSeq_of_neg (by omega), add_zero]
      · rw [heavisideSeq_of_neg (by omega), zero_add]
      · ring
    · rw [heavisideSeq_of_nonneg hge]
      rcases Int.even_or_odd' i with ⟨k, rfl | rfl⟩
      · have h0 : (2 : ℤ) ∣ 2 * k := ⟨k, rfl⟩
        have h1' : ¬ (2 : ℤ) ∣ (2 * k - 1) := by omega
        simp only [h0, h1', ite_true, ite_false, add_zero,
          Int.mul_ediv_cancel_left k (by decide : (2 : ℤ) ≠ 0)]
        exact heavisideSeq_of_nonneg (by omega)
      · have h0 : ¬ (2 : ℤ) ∣ (2 * k + 1) := by omega
        have h1' : (2 : ℤ) ∣ 2 * k := ⟨k, rfl⟩
        simp only [h0, add_sub_cancel_right, h1', ite_true, ite_false, zero_add,
          Int.mul_ediv_cancel_left k (by decide : (2 : ℤ) ≠ 0)]
        exact heavisideSeq_of_nonneg (by omega)
  · intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    rw [h1]
    simp [hk.1, hk.2]

private lemma one_sub_T_smul_heaviside :
    ((1 - LaurentPolynomial.T 1 : ℝ[T;T⁻¹]) •
      BilateralSeries.ofSeq (heavisideSeq (R := ℝ))) =
      BilateralSeries.ofSeq (fun i : ℤ ↦ if i = 0 then (1 : ℝ) else 0) := by
  ext i
  rw [BilateralSeries.smul_coeff_eq_tsum]
  have h1 : ∀ k : ℤ, (1 - LaurentPolynomial.T 1 : ℝ[T;T⁻¹]).coeff k =
      (if k = 0 then (1 : ℝ) else 0) - (if k = 1 then 1 else 0) := fun k ↦ by
    rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, ← LaurentPolynomial.T_zero,
      LaurentPolynomial.T_apply, LaurentPolynomial.T_apply]
    simp [eq_comm]
  rw [tsum_eq_sum (s := ({0, 1} : Finset ℤ))]
  · rw [Finset.sum_pair (by decide : (0 : ℤ) ≠ 1)]
    simp only [h1, ite_true, zero_ne_one, one_ne_zero, ite_false, sub_zero, zero_sub, one_mul,
      neg_mul, BilateralSeries.ofSeq_coeff]
    rcases lt_trichotomy i 0 with hlt | rfl | hgt
    · rw [heavisideSeq_of_neg hlt, heavisideSeq_of_neg (by omega : i - 1 < 0)]
      simp [ne_of_lt hlt]
    · rw [heavisideSeq_of_nonneg le_rfl, heavisideSeq_of_neg (by omega : (0 : ℤ) - 1 < 0)]
      simp
    · rw [heavisideSeq_of_nonneg hgt.le, heavisideSeq_of_nonneg (by omega : 0 ≤ i - 1)]
      simp [ne_of_gt hgt]
  · intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    rw [h1]
    simp [hk.1, hk.2]

/-- Equivalence `p • H(z^2) = q • H(z) ↔ p = (1 + T 1) * q` for the Heaviside series. -/
theorem smul_compSq_heavisideSeq_eq_smul_iff (p q : ℝ[T;T⁻¹]) :
    p • (BilateralSeries.ofSeq (heavisideSeq (R := ℝ))).compSq =
      q • BilateralSeries.ofSeq (heavisideSeq (R := ℝ)) ↔
      p = (1 + LaurentPolynomial.T 1) * q := by
  constructor
  · intro h
    have hmul : (1 - LaurentPolynomial.T 1 : ℝ[T;T⁻¹]) •
        ((1 + LaurentPolynomial.T 1 : ℝ[T;T⁻¹]) •
          (p • (BilateralSeries.ofSeq (heavisideSeq (R := ℝ))).compSq)) =
        (1 - LaurentPolynomial.T 1 : ℝ[T;T⁻¹]) •
          ((1 + LaurentPolynomial.T 1 : ℝ[T;T⁻¹]) •
            (q • BilateralSeries.ofSeq (heavisideSeq (R := ℝ)))) := by
      rw [h]
    have hlhs : (1 - LaurentPolynomial.T 1 : ℝ[T;T⁻¹]) •
        ((1 + LaurentPolynomial.T 1 : ℝ[T;T⁻¹]) •
          (p • (BilateralSeries.ofSeq (heavisideSeq (R := ℝ))).compSq)) =
        p • BilateralSeries.ofSeq (fun i : ℤ ↦ if i = 0 then (1 : ℝ) else 0) := by
      rw [← BilateralSeries.mul_smul_eq, ← BilateralSeries.mul_smul_eq,
        show (1 - LaurentPolynomial.T 1) * (1 + LaurentPolynomial.T 1) * p =
          p * ((1 - LaurentPolynomial.T 1) * (1 + LaurentPolynomial.T 1)) by ring,
        BilateralSeries.mul_smul_eq, BilateralSeries.mul_smul_eq,
        one_add_T_smul_compSq_heaviside, one_sub_T_smul_heaviside]
    have hrhs : (1 - LaurentPolynomial.T 1 : ℝ[T;T⁻¹]) •
        ((1 + LaurentPolynomial.T 1 : ℝ[T;T⁻¹]) •
          (q • BilateralSeries.ofSeq (heavisideSeq (R := ℝ)))) =
        ((1 + LaurentPolynomial.T 1) * q) •
          BilateralSeries.ofSeq (fun i : ℤ ↦ if i = 0 then (1 : ℝ) else 0) := by
      rw [← BilateralSeries.mul_smul_eq, ← BilateralSeries.mul_smul_eq,
        show (1 - LaurentPolynomial.T 1) * (1 + LaurentPolynomial.T 1) * q =
          ((1 + LaurentPolynomial.T 1) * q) * (1 - LaurentPolynomial.T 1) by ring,
        BilateralSeries.mul_smul_eq, one_sub_T_smul_heaviside]
    rw [hlhs, hrhs] at hmul
    ext i
    have hi := congrArg (fun u : BilateralSeries ℝ ↦ u.coeff i) hmul
    have hdelta : ∀ r : ℝ[T;T⁻¹],
        (r • BilateralSeries.ofSeq (fun j : ℤ ↦ if j = 0 then (1 : ℝ) else 0)).coeff i =
          r.coeff i := fun r ↦ by
      rw [BilateralSeries.smul_coeff_eq_tsum, tsum_eq_single i]
      · simp
      · intro k hk; simp [sub_eq_zero.not.mpr (Ne.symm hk)]
    simpa only [hdelta] using hi
  · rintro rfl
    rw [mul_comm, BilateralSeries.mul_smul_eq, one_add_T_smul_compSq_heaviside]

/-- `ℓ^∞` version of `smul_compSq_heavisideSeq_eq_smul_iff`. -/
theorem smul_compSq_heavisideLp_eq_smul_iff (p q : ℝ[T;T⁻¹]) :
    p • (BilateralSeries.ofLp heavisideLp).compSq =
      q • BilateralSeries.ofLp heavisideLp ↔
      p = (1 + LaurentPolynomial.T 1) * q :=
  smul_compSq_heavisideSeq_eq_smul_iff p q

/-! ### Stationary Binary Subdivision Schemes -/

/-- Kronecker delta sequence at `0 : ℤ`. -/
def deltaSeq (i : ℤ) : ℝ := if i = 0 then 1 else 0

/-- `deltaSeq` belongs to `ℓ^∞(ℤ)`. -/
theorem memℓp_infty_deltaSeq : Memℓp deltaSeq ∞ := by
  rw [memℓp_infty_iff]
  refine ⟨1, ?_⟩
  rintro _ ⟨i, rfl⟩
  dsimp only [deltaSeq]
  split_ifs <;> norm_num

/-- Bundled Kronecker delta sequence in `lp (fun _ : ℤ ↦ ℝ) ∞`. -/
noncomputable def deltaLp : lp (fun _ : ℤ ↦ ℝ) ∞ :=
  ⟨deltaSeq, memℓp_infty_deltaSeq⟩

/-- One step of binary subdivision preserves `ℓ^∞(ℤ)` for finitely supported masks. -/
theorem memℓp_infty_subdivisionStep {a : ℤ → ℝ} (ha : (Function.support a).Finite)
    (c : lp (fun _ : ℤ ↦ ℝ) ∞) :
    Memℓp (fun i : ℤ ↦ ∑' j : ℤ, a (i - 2 * j) * c j) ∞ := by
  classical
  rw [memℓp_infty_iff]
  refine ⟨(∑ k ∈ ha.toFinset, |a k|) * ‖c‖, ?_⟩
  rintro _ ⟨i, rfl⟩
  dsimp only
  let F : Finset ℤ := ha.toFinset.image fun k ↦ (i - k) / 2
  rw [tsum_eq_sum (s := F)]
  · calc
      ‖∑ j ∈ F, a (i - 2 * j) * c j‖
          ≤ ∑ j ∈ F, ‖a (i - 2 * j) * c j‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ F, |a (i - 2 * j)| * ‖c‖ := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [norm_mul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm ENNReal.top_ne_zero c j)
            (abs_nonneg _)
      _ = (∑ j ∈ F, |a (i - 2 * j)|) * ‖c‖ := (Finset.sum_mul _ _ _).symm
      _ ≤ (∑ k ∈ ha.toFinset, |a k|) * ‖c‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg c)
          have hsub : (∑ j ∈ F, |a (i - 2 * j)|) =
              ∑ j ∈ {j ∈ F | i - 2 * j ∈ ha.toFinset}, |a (i - 2 * j)| := by
            refine (Finset.sum_subset (Finset.filter_subset _ _) fun j hj hnot ↦ ?_).symm
            simp only [Finset.mem_filter, hj, true_and] at hnot
            have ha0 : a (i - 2 * j) = 0 := by
              by_contra hne; exact hnot (ha.mem_toFinset.mpr hne)
            rw [ha0, abs_zero]
          rw [hsub, ← Finset.sum_image (f := fun k ↦ |a k|) (g := fun j ↦ i - 2 * j)
            (fun j₁ _ j₂ _ h ↦ by dsimp only at h; omega)]
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (fun k hk ↦ by
              rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
              exact (Finset.mem_filter.mp hj).2)
            (fun _ _ _ ↦ abs_nonneg _)
  · intro j hj
    have ha0 : a (i - 2 * j) = 0 := by
      by_contra hne
      exact hj (Finset.mem_image.mpr ⟨i - 2 * j, ha.mem_toFinset.mpr hne, by omega⟩)
    rw [ha0, zero_mul]

/-- One step of the stationary binary subdivision operator `S_a` on `ℓ^∞(ℤ)`. -/
noncomputable def subdivisionStep (a : ℤ → ℝ) (c : lp (fun _ : ℤ ↦ ℝ) ∞) :
    lp (fun _ : ℤ ↦ ℝ) ∞ := by
  classical
  by_cases ha : (Function.support a).Finite
  · exact ⟨fun i ↦ ∑' j : ℤ, a (i - 2 * j) * c j, memℓp_infty_subdivisionStep ha c⟩
  · exact 0

private lemma subdivisionStep_apply {a : ℤ → ℝ} (ha : (Function.support a).Finite)
    (c : lp (fun _ : ℤ ↦ ℝ) ∞) (i : ℤ) :
    subdivisionStep a c i = ∑' j : ℤ, a (i - 2 * j) * c j := by
  classical
  simp [subdivisionStep, ha]

/-- `k`-fold iterate `S_a^k` of the stationary binary subdivision operator on `ℓ^∞(ℤ)`. -/
noncomputable def subdivisionIter (a : ℤ → ℝ) :
    ℕ → lp (fun _ : ℤ ↦ ℝ) ∞ → lp (fun _ : ℤ ↦ ℝ) ∞
  | 0, c => c
  | k + 1, c => subdivisionStep a (subdivisionIter a k c)

/-- Predicate asserting that the stationary binary subdivision scheme with mask `a` converges
uniformly on dyadic grids for every bounded initial sequence, with nonzero continuous basic limit
function `φ`. -/
def IsConvergentScheme (a : ℤ → ℝ) (φ : ℝ → ℝ) : Prop :=
  (Function.support a).Finite ∧
  Continuous φ ∧
  (∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∀ i : ℤ,
    |subdivisionIter a k deltaLp i - φ ((2 : ℝ) ^ (-(k : ℤ)) * (i : ℝ))| < ε) ∧
  (∀ c : lp (fun _ : ℤ ↦ ℝ) ∞, ∃ f_inf : ℝ → ℝ, Continuous f_inf ∧
    ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∀ i : ℤ,
      |subdivisionIter a k c i - f_inf ((2 : ℝ) ^ (-(k : ℤ)) * (i : ℝ))| < ε) ∧
  (∃ t : ℝ, φ t ≠ 0)

/-- Definitional unfolding of `Subdivision.IsConvergentScheme`. -/
theorem isConvergentScheme_def (a : ℤ → ℝ) (φ : ℝ → ℝ) :
    IsConvergentScheme a φ ↔
      (Function.support a).Finite ∧
      Continuous φ ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∀ i : ℤ,
        |subdivisionIter a k deltaLp i - φ ((2 : ℝ) ^ (-(k : ℤ)) * (i : ℝ))| < ε) ∧
      (∀ c : lp (fun _ : ℤ ↦ ℝ) ∞, ∃ f_inf : ℝ → ℝ, Continuous f_inf ∧
        ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∀ i : ℤ,
          |subdivisionIter a k c i - f_inf ((2 : ℝ) ^ (-(k : ℤ)) * (i : ℝ))| < ε) ∧
      (∃ t : ℝ, φ t ≠ 0) :=
  Iff.rfl

private lemma dyadic_floor_dist (k : ℕ) (x : ℝ) :
    |(2 : ℝ) ^ (-(k : ℤ)) * ((⌊(2 : ℝ) ^ k * x⌋ : ℤ) : ℝ) - x| <
      (2 : ℝ) ^ (-(k : ℤ)) := by
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hinv_pos : (0 : ℝ) < ((2 : ℝ) ^ k)⁻¹ := inv_pos.mpr h2k_pos
  have hfl1 : ((⌊(2 : ℝ) ^ k * x⌋ : ℤ) : ℝ) ≤ (2 : ℝ) ^ k * x := Int.floor_le _
  have hfl2 : (2 : ℝ) ^ k * x - 1 < ((⌊(2 : ℝ) ^ k * x⌋ : ℤ) : ℝ) := by
    linarith [Int.lt_floor_add_one ((2 : ℝ) ^ k * x)]
  rw [zpow_neg, zpow_natCast, abs_lt]
  constructor
  · have := mul_lt_mul_of_pos_left hfl2 hinv_pos
    rw [mul_sub, inv_mul_cancel_left₀ h2k_pos.ne', mul_one] at this; linarith
  · have := mul_le_mul_of_nonneg_left hfl1 hinv_pos.le
    rw [inv_mul_cancel_left₀ h2k_pos.ne'] at this; linarith

private lemma subdivisionIter_deltaLp_support_bound {a : ℤ → ℝ}
    (ha : (Function.support a).Finite)
    {M : ℕ} (hM : ∀ k : ℤ, a k ≠ 0 → |k| ≤ (M : ℤ)) :
    ∀ (k : ℕ) (i : ℤ), (((2 : ℤ) ^ k - 1) * (M : ℤ) < |i|) →
      subdivisionIter a k deltaLp i = 0
  | 0, i, hi => by
    simp only [subdivisionIter, pow_zero, sub_self, zero_mul] at hi ⊢
    change deltaSeq i = 0
    simp only [deltaSeq, ite_eq_right_iff]
    intro h0; subst h0; simp at hi
  | k + 1, i, hi => by
    rw [subdivisionIter, subdivisionStep_apply ha]
    refine (tsum_congr fun j ↦ ?_).trans tsum_zero
    by_cases ha0 : a (i - 2 * j) = 0
    · rw [ha0, zero_mul]
    · have habs := hM (i - 2 * j) ha0
      have hj : ((2 : ℤ) ^ k - 1) * (M : ℤ) < |j| := by
        have htri : |i| ≤ |i - 2 * j| + 2 * |j| := by
          have := abs_add_le (i - 2 * j) (2 * j)
          rw [sub_add_cancel, abs_mul, show |(2 : ℤ)| = 2 by decide] at this
          exact this
        rw [pow_succ'] at hi
        linarith
      rw [subdivisionIter_deltaLp_support_bound ha hM k j hj, mul_zero]

private lemma mem_Icc_of_abs_sub_mul_le {i l : ℤ} {M k : ℕ}
    (h : |i - (2 : ℤ) ^ (k + 1) * l| ≤ (M : ℤ) + (2 : ℤ) ^ (k + 1) * (M : ℤ)) :
    l ∈ Finset.Icc ((i - (2 : ℤ) ^ (k + 1) * (M : ℤ)) / (2 : ℤ) ^ (k + 1) - (M : ℤ) - 2)
      ((i + (2 : ℤ) ^ (k + 1) * (M : ℤ)) / (2 : ℤ) ^ (k + 1) + (M : ℤ) + 2) := by
  have hpow : (0 : ℤ) < (2 : ℤ) ^ (k + 1) := by positivity
  have h1le : (1 : ℤ) ≤ (2 : ℤ) ^ (k + 1) := by
    exact_mod_cast Nat.one_le_pow (k + 1) 2 (by decide)
  have h1 : i - (2 : ℤ) ^ (k + 1) * l ≤ (M : ℤ) + (2 : ℤ) ^ (k + 1) * (M : ℤ) :=
    (abs_le.mp h).2
  have h2 : -((M : ℤ) + (2 : ℤ) ^ (k + 1) * (M : ℤ)) ≤ i - (2 : ℤ) ^ (k + 1) * l :=
    (abs_le.mp h).1
  have hlo : (i - (2 : ℤ) ^ (k + 1) * (M : ℤ)) / (2 : ℤ) ^ (k + 1) - (M : ℤ) - 2 ≤ l := by
    have := Int.ediv_le_of_le_mul hpow
      (show i - (2 : ℤ) ^ (k + 1) * (M : ℤ) ≤
        (l + (M : ℤ)) * (2 : ℤ) ^ (k + 1) by nlinarith)
    omega
  have hhi : l ≤ (i + (2 : ℤ) ^ (k + 1) * (M : ℤ)) / (2 : ℤ) ^ (k + 1) + (M : ℤ) + 2 := by
    have := Int.le_ediv_of_mul_le hpow
      (show (l - (M : ℤ)) * (2 : ℤ) ^ (k + 1) ≤
        i + (2 : ℤ) ^ (k + 1) * (M : ℤ) by nlinarith)
    omega
  exact Finset.mem_Icc.mpr ⟨hlo, hhi⟩

private lemma subdivisionIter_eq_tsum_delta {a : ℤ → ℝ} (ha : (Function.support a).Finite)
    {M : ℕ} (hM : ∀ k : ℤ, a k ≠ 0 → |k| ≤ (M : ℤ))
    (c : lp (fun _ : ℤ ↦ ℝ) ∞) :
    ∀ (k : ℕ) (i : ℤ),
      subdivisionIter a k c i =
        ∑' l : ℤ, c l * subdivisionIter a k deltaLp (i - (2 : ℤ) ^ k * l)
  | 0, i => by
    simp only [subdivisionIter, pow_zero, one_mul]
    rw [tsum_eq_single i]
    · change c i = c i * deltaSeq (i - i); simp [deltaSeq]
    · intro l hl
      change c l * deltaSeq (i - l) = 0
      simp [deltaSeq, sub_eq_zero.not.mpr (Ne.symm hl)]
  | k + 1, i => by
    classical
    rw [subdivisionIter, subdivisionStep_apply ha]
    have hstep := subdivisionIter_eq_tsum_delta ha hM c k
    let Fj : Finset ℤ := ha.toFinset.image fun r ↦ (i - r) / 2
    let Fl : Finset ℤ :=
      Finset.Icc ((i - (2 : ℤ) ^ (k + 1) * (M : ℤ)) / (2 : ℤ) ^ (k + 1) - (M : ℤ) - 2)
        ((i + (2 : ℤ) ^ (k + 1) * (M : ℤ)) / (2 : ℤ) ^ (k + 1) + (M : ℤ) + 2)
    have hFl_outer : ∀ l : ℤ, l ∉ Fl →
        subdivisionIter a (k + 1) deltaLp (i - (2 : ℤ) ^ (k + 1) * l) = 0 := by
      intro l hl
      refine subdivisionIter_deltaLp_support_bound ha hM (k + 1) _ ?_
      by_contra hle; push Not at hle
      exact hl (mem_Icc_of_abs_sub_mul_le (by nlinarith))
    have hFl_inner : ∀ j ∈ Fj, ∀ l : ℤ, l ∉ Fl →
        a (i - 2 * j) * (c l * subdivisionIter a k deltaLp (j - (2 : ℤ) ^ k * l)) = 0 := by
      intro j _ l hl
      by_cases ha0 : a (i - 2 * j) = 0
      · rw [ha0, zero_mul]
      · have habs := hM (i - 2 * j) ha0
        have hzero : subdivisionIter a k deltaLp (j - (2 : ℤ) ^ k * l) = 0 := by
          refine subdivisionIter_deltaLp_support_bound ha hM k _ ?_
          by_contra hle; push Not at hle
          have htri : |i - (2 : ℤ) ^ (k + 1) * l| ≤
              (M : ℤ) + (2 : ℤ) ^ (k + 1) * (M : ℤ) := by
            have heq : i - (2 : ℤ) ^ (k + 1) * l =
                (i - 2 * j) + 2 * (j - (2 : ℤ) ^ k * l) := by rw [pow_succ']; ring
            rw [heq]
            calc
              |(i - 2 * j) + 2 * (j - (2 : ℤ) ^ k * l)|
                  ≤ |i - 2 * j| + |2 * (j - (2 : ℤ) ^ k * l)| := abs_add_le _ _
              _ = |i - 2 * j| + 2 * |j - (2 : ℤ) ^ k * l| := by
                  rw [abs_mul, show |(2 : ℤ)| = 2 by decide]
              _ ≤ (M : ℤ) + 2 * ((2 : ℤ) ^ k * (M : ℤ)) := by nlinarith
              _ = (M : ℤ) + (2 : ℤ) ^ (k + 1) * (M : ℤ) := by rw [pow_succ']; ring
          exact hl (mem_Icc_of_abs_sub_mul_le htri)
        rw [hzero, mul_zero, mul_zero]
    rw [tsum_eq_sum (s := Fj), tsum_eq_sum (s := Fl)]
    · calc
        ∑ j ∈ Fj, a (i - 2 * j) * subdivisionIter a k c j
            = ∑ j ∈ Fj, ∑ l ∈ Fl,
                a (i - 2 * j) * (c l * subdivisionIter a k deltaLp (j - (2 : ℤ) ^ k * l)) := by
              refine Finset.sum_congr rfl fun j hj ↦ ?_
              rw [hstep j, ← tsum_mul_left, tsum_eq_sum (s := Fl) (hFl_inner j hj)]
        _ = ∑ l ∈ Fl, c l *
              ∑ j ∈ Fj,
                a (i - 2 * j) * subdivisionIter a k deltaLp (j - (2 : ℤ) ^ k * l) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun l _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = ∑ l ∈ Fl,
              c l * subdivisionIter a (k + 1) deltaLp (i - (2 : ℤ) ^ (k + 1) * l) := by
              refine Finset.sum_congr rfl fun l _ ↦ ?_
              congr 1
              rw [subdivisionIter, subdivisionStep_apply ha]
              have hshift :
                  (∑' m : ℤ, a (i - (2 : ℤ) ^ (k + 1) * l - 2 * m) *
                    subdivisionIter a k deltaLp m) =
                  ∑' j : ℤ, a (i - 2 * j) *
                    subdivisionIter a k deltaLp (j - (2 : ℤ) ^ k * l) := by
                refine (Equiv.tsum_eq (Equiv.subRight ((2 : ℤ) ^ k * l)) _).symm.trans ?_
                refine tsum_congr fun j ↦ ?_
                congr 2
                simp only [Equiv.subRight_apply]
                rw [pow_succ']; ring
              rw [hshift, tsum_eq_sum (s := Fj)]
              intro j hj
              have ha0 : a (i - 2 * j) = 0 := by
                by_contra hne
                exact hj (Finset.mem_image.mpr ⟨i - 2 * j, ha.mem_toFinset.mpr hne, by omega⟩)
              rw [ha0, zero_mul]
    · intro l hl; rw [hFl_outer l hl, mul_zero]
    · intro j hj
      have ha0 : a (i - 2 * j) = 0 := by
        by_contra hne
        exact hj (Finset.mem_image.mpr ⟨i - 2 * j, ha.mem_toFinset.mpr hne, by omega⟩)
      rw [ha0, zero_mul]

private lemma exists_mask_bound {a : ℤ → ℝ} (ha : (Function.support a).Finite) :
    ∃ M : ℕ, ∀ k : ℤ, a k ≠ 0 → |k| ≤ (M : ℤ) := by
  classical
  refine ⟨ha.toFinset.sup fun k ↦ k.natAbs, fun k hk ↦ ?_⟩
  have hle : k.natAbs ≤ ha.toFinset.sup fun j ↦ j.natAbs :=
    Finset.le_sup (f := fun j : ℤ ↦ j.natAbs) (ha.mem_toFinset.mpr hk)
  have hcast : (k.natAbs : ℤ) ≤ ((ha.toFinset.sup fun j ↦ j.natAbs : ℕ) : ℤ) :=
    Int.ofNat_le.mpr hle
  rwa [Int.natCast_natAbs] at hcast

private lemma phi_eq_zero_of_abs_gt {a : ℤ → ℝ} {φ : ℝ → ℝ}
    (hconv : IsConvergentScheme a φ) {M : ℕ} (hM : ∀ k : ℤ, a k ≠ 0 → |k| ≤ (M : ℤ))
    {x : ℝ} (hx : (M : ℝ) < |x|) :
    φ x = 0 := by
  rcases hconv with ⟨ha, hφ_cont, hφ_conv, _, _⟩
  by_contra hne
  have hpos : 0 < |φ x| := abs_pos.mpr hne
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.continuousAt_iff.mp hφ_cont.continuousAt (|φ x| / 2) (by linarith)
  obtain ⟨K, hK⟩ := hφ_conv (|φ x| / 2) (by linarith)
  have hgap : 0 < |x| - (M : ℝ) := by linarith
  obtain ⟨k, hkK, hk_δ, hk_gap⟩ : ∃ k : ℕ, K ≤ k ∧ (2 : ℝ) ^ (-(k : ℤ)) < δ ∧
      (2 : ℝ) ^ (-(k : ℤ)) < |x| - (M : ℝ) := by
    have htend : Filter.Tendsto (fun n : ℕ ↦ ((2 : ℝ)⁻¹) ^ n) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp htend) δ hδ_pos
    obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp htend) (|x| - (M : ℝ)) hgap
    refine ⟨max K (max N₁ N₂), le_max_left _ _, ?_, ?_⟩
    · have := hN₁ (max K (max N₁ N₂)) ((le_max_left _ _).trans (le_max_right _ _))
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
      rwa [zpow_neg, zpow_natCast, ← inv_pow]
    · have := hN₂ (max K (max N₁ N₂)) ((le_max_right _ _).trans (le_max_right _ _))
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
      rwa [zpow_neg, zpow_natCast, ← inv_pow]
  set i : ℤ := ⌊(2 : ℝ) ^ k * x⌋
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hdist : |(2 : ℝ) ^ (-(k : ℤ)) * (i : ℝ) - x| < (2 : ℝ) ^ (-(k : ℤ)) :=
    dyadic_floor_dist k x
  have hi_gt : ((2 : ℤ) ^ k - 1) * (M : ℤ) < |i| := by
    have hi_gt' : (2 : ℤ) ^ k * (M : ℤ) < |i| := by
      have hreal : ((2 : ℤ) ^ k * (M : ℤ) : ℝ) < |(i : ℝ)| := by
        have htri : |x| - |(2 : ℝ) ^ (-(k : ℤ)) * (i : ℝ) - x| ≤
            |(2 : ℝ) ^ (-(k : ℤ)) * (i : ℝ)| := by
          linarith [abs_sub_abs_le_abs_sub x ((2 : ℝ) ^ (-(k : ℤ)) * (i : ℝ)),
            abs_sub_comm x ((2 : ℝ) ^ (-(k : ℤ)) * (i : ℝ))]
        have h1 : (M : ℝ) < |(2 : ℝ) ^ (-(k : ℤ)) * (i : ℝ)| := by linarith
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (-(k : ℤ))),
          zpow_neg, zpow_natCast] at h1
        have h2 := mul_lt_mul_of_pos_left h1 h2k_pos
        rw [← mul_assoc, mul_inv_cancel₀ h2k_pos.ne', one_mul] at h2
        simpa using h2
      exact_mod_cast hreal
    nlinarith
  have hzero := subdivisionIter_deltaLp_support_bound ha hM k i hi_gt
  have hconv_i := hK k hkK i
  rw [hzero, zero_sub, abs_neg] at hconv_i
  have hcont_i := hδ (show dist ((2 : ℝ) ^ (-(k : ℤ)) * (i : ℝ)) x < δ by
    rw [Real.dist_eq]; exact hdist.trans hk_δ)
  rw [Real.dist_eq] at hcont_i
  have htri : |φ x| ≤ |φ ((2 : ℝ) ^ (-(k : ℤ)) * (i : ℝ)) - φ x| +
      |φ ((2 : ℝ) ^ (-(k : ℤ)) * (i : ℝ))| := by
    have := abs_sub_abs_le_abs_sub (φ x) (φ ((2 : ℝ) ^ (-(k : ℤ)) * (i : ℝ)))
    rw [abs_sub_comm] at this; linarith
  linarith

/-- Basic limit function representation: every continuous dyadic limit of `S_a^k c` equals
`t ↦ ∑' l : ℤ, c l * φ (t - l)`. -/
theorem IsConvergentScheme.limit_eq_tsum {a : ℤ → ℝ} {φ : ℝ → ℝ}
    (hconv : IsConvergentScheme a φ) (c : lp (fun _ : ℤ ↦ ℝ) ∞) {f_inf : ℝ → ℝ}
    (hf_cont : Continuous f_inf)
    (hf_conv : ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∀ i : ℤ,
      |subdivisionIter a k c i - f_inf ((2 : ℝ) ^ (-(k : ℤ)) * (i : ℝ))| < ε)
    (t : ℝ) :
    f_inf t = ∑' l : ℤ, c l * φ (t - (l : ℝ)) := by
  have ⟨ha, hφ_cont, hφ_conv, _, _⟩ := hconv
  obtain ⟨M, hM⟩ := exists_mask_bound ha
  let F : Finset ℤ := Finset.Icc (⌊t⌋ - (M : ℤ) - 2) (⌈t⌉ + (M : ℤ) + 2)
  have hphi_zero : ∀ l : ℤ, l ∉ F → φ (t - (l : ℝ)) = 0 := by
    intro l hl
    refine phi_eq_zero_of_abs_gt hconv hM ?_
    by_contra hle; push Not at hle
    have hfl := Int.floor_le t; have hcl := Int.le_ceil t
    have h1 : ((⌊t⌋ - (M : ℤ) - 2 : ℤ) : ℝ) < (l : ℝ) := by
      push_cast; linarith [(abs_le.mp hle).2]
    have h2 : (l : ℝ) < ((⌈t⌉ + (M : ℤ) + 2 : ℤ) : ℝ) := by
      push_cast; linarith [(abs_le.mp hle).1]
    exact hl (Finset.mem_Icc.mpr ⟨by exact_mod_cast h1.le, by exact_mod_cast h2.le⟩)
  rw [tsum_eq_sum (s := F) (fun l hl ↦ by rw [hphi_zero l hl, mul_zero])]
  by_contra hne
  set ε : ℝ := |f_inf t - ∑ l ∈ F, c l * φ (t - (l : ℝ))|
  have hε : 0 < ε := abs_pos.mpr (sub_ne_zero.mpr hne)
  set W : ℝ := (F.card : ℝ) * ‖c‖ + 1
  have hW : 0 < W :=
    add_pos_of_nonneg_of_pos (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)) zero_lt_one
  have hε4W : 0 < ε / (4 * W) := div_pos hε (mul_pos (by norm_num) hW)
  obtain ⟨δf, hδf_pos, hδf⟩ :=
    Metric.continuousAt_iff.mp hf_cont.continuousAt (ε / 4) (by linarith)
  obtain ⟨Kf, hKf⟩ := hf_conv (ε / 4) (by linarith)
  obtain ⟨Kφ, hKφ⟩ := hφ_conv (ε / (4 * W)) hε4W
  have hδφ_ex : ∃ δ : ℝ, 0 < δ ∧ ∀ l ∈ F, ∀ u : ℝ,
      |u - (t - (l : ℝ))| < δ → |φ u - φ (t - (l : ℝ))| < ε / (4 * W) := by
    have hcont :
        Continuous (fun s : ℝ ↦ ∑ l ∈ F, |φ (s - (l : ℝ)) - φ (t - (l : ℝ))|) := by
      refine Finset.induction_on F (by simpa using continuous_const) fun a s ha hs ↦ ?_
      simp_rw [Finset.sum_insert ha]
      exact (((hφ_cont.comp (continuous_id.sub continuous_const)).sub
        continuous_const).abs).add hs
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      Metric.continuousAt_iff.mp hcont.continuousAt (ε / (4 * W)) hε4W
    refine ⟨δ, hδ_pos, fun l hl u hu ↦ ?_⟩
    have hs := hδ (show dist (u + (l : ℝ)) t < δ by
      rw [Real.dist_eq]; simpa [sub_sub_eq_add_sub, add_sub_right_comm] using hu)
    have h0 : (∑ j ∈ F, |φ (t - (j : ℝ)) - φ (t - (j : ℝ))|) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by simp only [sub_self, abs_zero]
    rw [Real.dist_eq, h0, sub_zero,
      abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)] at hs
    have hle : |φ u - φ (t - (l : ℝ))| ≤
        ∑ j ∈ F, |φ (u + (l : ℝ) - (j : ℝ)) - φ (t - (j : ℝ))| := by
      simpa using Finset.single_le_sum
        (f := fun j : ℤ ↦ |φ (u + (l : ℝ) - (j : ℝ)) - φ (t - (j : ℝ))|)
        (fun _ _ ↦ abs_nonneg _) hl
    exact hle.trans_lt hs
  obtain ⟨δφ, hδφ_pos, hδφ⟩ := hδφ_ex
  have htend : Filter.Tendsto (fun n : ℕ ↦ ((2 : ℝ)⁻¹) ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp htend) (min (min δf δφ) 1)
    (lt_min (lt_min hδf_pos hδφ_pos) zero_lt_one)
  let k : ℕ := max (max Kf Kφ) N₁
  have hk_pow : (2 : ℝ) ^ (-(k : ℤ)) < min (min δf δφ) 1 := by
    have := hN₁ k (le_max_right _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
    rwa [zpow_neg, zpow_natCast, ← inv_pow]
  set i : ℤ := ⌊(2 : ℝ) ^ k * t⌋
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hdist : |(2 : ℝ) ^ (-(k : ℤ)) * (i : ℝ) - t| < (2 : ℝ) ^ (-(k : ℤ)) :=
    dyadic_floor_dist k t
  have h1 : |f_inf ((2 : ℝ) ^ (-(k : ℤ)) * (i : ℝ)) - f_inf t| < ε / 4 := by
    have := hδf (show dist ((2 : ℝ) ^ (-(k : ℤ)) * (i : ℝ)) t < δf by
      rw [Real.dist_eq]
      exact hdist.trans (hk_pow.trans_le ((min_le_left _ _).trans (min_le_left _ _))))
    rwa [Real.dist_eq] at this
  have h2 : |subdivisionIter a k c i - f_inf ((2 : ℝ) ^ (-(k : ℤ)) * (i : ℝ))| < ε / 4 :=
    hKf k ((le_max_left _ _).trans (le_max_left _ _)) i
  have hiter_eq : subdivisionIter a k c i =
      ∑ l ∈ F, c l * subdivisionIter a k deltaLp (i - (2 : ℤ) ^ k * l) := by
    rw [subdivisionIter_eq_tsum_delta ha hM c k i, tsum_eq_sum (s := F)]
    intro l hl
    have hzero : subdivisionIter a k deltaLp (i - (2 : ℤ) ^ k * l) = 0 := by
      refine subdivisionIter_deltaLp_support_bound ha hM k _ ?_
      by_contra hle; push Not at hle
      have hle' : |i - (2 : ℤ) ^ k * l| ≤ (2 : ℤ) ^ k * (M : ℤ) := by nlinarith
      have hreal : |(2 : ℝ) ^ (-(k : ℤ)) * (i : ℝ) - (l : ℝ)| ≤ (M : ℝ) := by
        have hcast : |(i : ℝ) - (2 : ℝ) ^ k * (l : ℝ)| ≤ (2 : ℝ) ^ k * (M : ℝ) := by
          exact_mod_cast hle'
        have hmul := mul_le_mul_of_nonneg_left hcast (inv_nonneg.mpr h2k_pos.le)
        rw [← abs_of_pos (inv_pos.mpr h2k_pos), ← abs_mul, mul_sub,
          inv_mul_cancel_left₀ h2k_pos.ne', abs_of_pos (inv_pos.mpr h2k_pos),
          inv_mul_cancel_left₀ h2k_pos.ne'] at hmul
        simpa [zpow_neg, zpow_natCast] using hmul
      have htri : |t - (l : ℝ)| < (M : ℝ) + 1 := by
        have hle1 : (2 : ℝ) ^ (-(k : ℤ)) < 1 := hk_pow.trans_le (min_le_right _ _)
        have := abs_add_le (t - (2 : ℝ) ^ (-(k : ℤ)) * (i : ℝ))
          ((2 : ℝ) ^ (-(k : ℤ)) * (i : ℝ) - (l : ℝ))
        rw [sub_add_sub_cancel, abs_sub_comm t ((2 : ℝ) ^ (-(k : ℤ)) * (i : ℝ))] at this
        linarith
      have hfl := Int.floor_le t; have hcl := Int.le_ceil t
      have hlo : ((⌊t⌋ - (M : ℤ) - 2 : ℤ) : ℝ) < (l : ℝ) := by
        push_cast; linarith [(abs_lt.mp htri).2]
      have hhi : (l : ℝ) < ((⌈t⌉ + (M : ℤ) + 2 : ℤ) : ℝ) := by
        push_cast; linarith [(abs_lt.mp htri).1]
      exact hl (Finset.mem_Icc.mpr ⟨by exact_mod_cast hlo.le, by exact_mod_cast hhi.le⟩)
    rw [hzero, mul_zero]
  have h3 : |subdivisionIter a k c i - ∑ l ∈ F, c l * φ (t - (l : ℝ))| < ε / 2 := by
    rw [hiter_eq, ← Finset.sum_sub_distrib]
    calc
      |∑ l ∈ F, (c l * subdivisionIter a k deltaLp (i - (2 : ℤ) ^ k * l) -
          c l * φ (t - (l : ℝ)))|
          ≤ ∑ l ∈ F, |c l * subdivisionIter a k deltaLp (i - (2 : ℤ) ^ k * l) -
              c l * φ (t - (l : ℝ))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ l ∈ F, ‖c‖ * (ε / (2 * W)) := by
          refine Finset.sum_le_sum fun l hl ↦ ?_
          rw [← mul_sub, abs_mul]
          have hcl : |c l| ≤ ‖c‖ := by
            simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero c l
          have harg : (2 : ℝ) ^ (-(k : ℤ)) * ((i - (2 : ℤ) ^ k * l : ℤ) : ℝ) =
              (2 : ℝ) ^ (-(k : ℤ)) * (i : ℝ) - (l : ℝ) := by
            push_cast; rw [zpow_neg, zpow_natCast, mul_sub, ← mul_assoc,
              inv_mul_cancel₀ h2k_pos.ne', one_mul]
          have hA := hKφ k ((le_max_right _ _).trans (le_max_left _ _)) (i - (2 : ℤ) ^ k * l)
          rw [harg] at hA
          have hB := hδφ l hl ((2 : ℝ) ^ (-(k : ℤ)) * (i : ℝ) - (l : ℝ)) (by
            have : (2 : ℝ) ^ (-(k : ℤ)) * (i : ℝ) - (l : ℝ) - (t - (l : ℝ)) =
                (2 : ℝ) ^ (-(k : ℤ)) * (i : ℝ) - t := by ring
            rw [this]
            exact hdist.trans (hk_pow.trans_le ((min_le_left _ _).trans (min_le_right _ _))))
          have hAB : |subdivisionIter a k deltaLp (i - (2 : ℤ) ^ k * l) - φ (t - (l : ℝ))| ≤
              ε / (2 * W) := by
            have := abs_add_le
              (subdivisionIter a k deltaLp (i - (2 : ℤ) ^ k * l) -
                φ ((2 : ℝ) ^ (-(k : ℤ)) * (i : ℝ) - (l : ℝ)))
              (φ ((2 : ℝ) ^ (-(k : ℤ)) * (i : ℝ) - (l : ℝ)) - φ (t - (l : ℝ)))
            rw [sub_add_sub_cancel] at this
            have hhalf : ε / (4 * W) + ε / (4 * W) = ε / (2 * W) := by field_simp; ring
            linarith
          exact mul_le_mul hcl hAB (abs_nonneg _) (norm_nonneg c)
      _ = ((F.card : ℝ) * ‖c‖) * (ε / (2 * W)) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ < W * (ε / (2 * W)) := by
          refine mul_lt_mul_of_pos_right ?_ (div_pos hε (mul_pos (by norm_num) hW))
          dsimp [W]; linarith
      _ = ε / 2 := by field_simp
  have h12 := abs_add_le (f_inf t - f_inf ((2 : ℝ) ^ (-(k : ℤ)) * (i : ℝ)))
    (f_inf ((2 : ℝ) ^ (-(k : ℤ)) * (i : ℝ)) - subdivisionIter a k c i)
  rw [sub_add_sub_cancel, abs_sub_comm (f_inf t) (f_inf ((2 : ℝ) ^ (-(k : ℤ)) * (i : ℝ))),
    abs_sub_comm (f_inf ((2 : ℝ) ^ (-(k : ℤ)) * (i : ℝ))) (subdivisionIter a k c i)] at h12
  have h123 := abs_add_le (f_inf t - subdivisionIter a k c i)
    (subdivisionIter a k c i - ∑ l ∈ F, c l * φ (t - (l : ℝ)))
  rw [sub_add_sub_cancel] at h123
  change ε ≤ _ at h123
  linarith

/-- Two-scale refinability of the basic limit function `φ`. -/
theorem IsConvergentScheme.two_scale_refinable {a : ℤ → ℝ} {φ : ℝ → ℝ}
    (hconv : IsConvergentScheme a φ) (t : ℝ) :
    φ t = ∑' k : ℤ, a k * φ (2 * t - (k : ℝ)) := by
  have ha := hconv.1
  let c₁ : lp (fun _ : ℤ ↦ ℝ) ∞ := subdivisionStep a deltaLp
  have hc₁ : ∀ k : ℤ, c₁ k = a k := fun k ↦ by
    dsimp [c₁]
    rw [subdivisionStep_apply ha, tsum_eq_single 0]
    · change a (k - 2 * 0) * deltaSeq 0 = a k; simp [deltaSeq]
    · intro j hj; change a (k - 2 * j) * deltaSeq j = 0; simp [deltaSeq, hj]
  have hiter : ∀ (n : ℕ), subdivisionIter a n c₁ = subdivisionIter a (n + 1) deltaLp := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => simp only [subdivisionIter, ih]
  have hf_cont : Continuous (fun s : ℝ ↦ φ (s / 2)) :=
    hconv.2.1.comp (continuous_id.div_const 2)
  have hf_conv : ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ n : ℕ, K ≤ n → ∀ i : ℤ,
      |subdivisionIter a n c₁ i - φ (((2 : ℝ) ^ (-(n : ℤ)) * (i : ℝ)) / 2)| < ε := by
    intro ε hε
    obtain ⟨K, hK⟩ := hconv.2.2.1 ε hε
    refine ⟨K, fun n hn i ↦ ?_⟩
    rw [hiter n]
    have harg : ((2 : ℝ) ^ (-(n : ℤ)) * (i : ℝ)) / 2 =
        (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) * (i : ℝ) := by
      push_cast; rw [neg_add, zpow_add₀ (by norm_num), zpow_neg_one]; ring
    rw [harg]
    exact hK (n + 1) (by omega) i
  have hlim := hconv.limit_eq_tsum c₁ hf_cont hf_conv (2 * t)
  simp_rw [hc₁] at hlim
  simpa [mul_div_cancel_left₀ t (by norm_num : (2 : ℝ) ≠ 0)] using hlim

private lemma even_odd_mask_sum_eq_one {a : ℤ → ℝ} {φ : ℝ → ℝ}
    (hconv : IsConvergentScheme a φ) (r : ℤ) :
    (∑' m : ℤ, a (r + 2 * m)) = 1 := by
  classical
  have ⟨ha, hφ_cont, hφ_conv, _, t₀, ht₀⟩ := hconv
  let F : Finset ℤ := ha.toFinset.image fun k ↦ (k - r) / 2
  have hsum : (∑' m : ℤ, a (r + 2 * m)) = ∑ m ∈ F, a (r + 2 * m) := by
    refine tsum_eq_sum fun m hm ↦ ?_
    by_contra hne
    exact hm (Finset.mem_image.mpr ⟨r + 2 * m, ha.mem_toFinset.mpr hne, by omega⟩)
  set S : ℝ := ∑ m ∈ F, a (r + 2 * m)
  rw [hsum]
  suffices h : φ t₀ = S * φ t₀ by
    have : (1 - S) * φ t₀ = 0 := by linarith
    rcases mul_eq_zero.mp this with h1 | h2
    · linarith
    · exact absurd h2 ht₀
  by_contra hne
  set ε : ℝ := |φ t₀ - S * φ t₀|
  have hε : 0 < ε := abs_pos.mpr (sub_ne_zero.mpr hne)
  set A : ℝ := ∑ m ∈ F, |a (r + 2 * m)| + 1
  have hA : 0 < A :=
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) zero_lt_one
  have hε4A : 0 < ε / (4 * A) := div_pos hε (mul_pos (by norm_num) hA)
  obtain ⟨K, hK⟩ := hφ_conv (ε / (4 * A)) hε4A
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.continuousAt_iff.mp hφ_cont.continuousAt (ε / (4 * A)) hε4A
  let R : ℕ := (F.sup fun m ↦ m.natAbs) + r.natAbs + 2
  have htend : Filter.Tendsto (fun n : ℕ ↦ ((2 : ℝ)⁻¹) ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) (δ / ((R : ℝ) + 1)) (by positivity)
  let k : ℕ := max K N
  have hk_pow : (2 : ℝ) ^ (-(k : ℤ)) < δ / ((R : ℝ) + 1) := by
    have := hN k (le_max_right _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
    rwa [zpow_neg, zpow_natCast, ← inv_pow]
  set j : ℤ := ⌊(2 : ℝ) ^ k * t₀⌋
  have hj_dist : |(2 : ℝ) ^ (-(k : ℤ)) * (j : ℝ) - t₀| < (2 : ℝ) ^ (-(k : ℤ)) :=
    dyadic_floor_dist k t₀
  set i : ℤ := 2 * j + r
  set x : ℝ := (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) * (i : ℝ)
  have hi_dist : |x - t₀| < δ := by
    have heq : x - t₀ = ((2 : ℝ) ^ (-(k : ℤ)) * (j : ℝ) - t₀) +
        (2 : ℝ) ^ (-(k : ℤ)) * ((r : ℝ) / 2) := by
      dsimp [x, i]; push_cast; rw [neg_add, zpow_add₀ (by norm_num), zpow_neg_one]; ring
    rw [heq]
    calc
      |((2 : ℝ) ^ (-(k : ℤ)) * (j : ℝ) - t₀) + (2 : ℝ) ^ (-(k : ℤ)) * ((r : ℝ) / 2)|
          ≤ |(2 : ℝ) ^ (-(k : ℤ)) * (j : ℝ) - t₀| +
              |(2 : ℝ) ^ (-(k : ℤ)) * ((r : ℝ) / 2)| := abs_add_le _ _
      _ < (2 : ℝ) ^ (-(k : ℤ)) + (2 : ℝ) ^ (-(k : ℤ)) * (|(r : ℝ)| / 2) := by
            rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (-(k : ℤ))),
              abs_div, show |(2 : ℝ)| = 2 by norm_num]
            linarith
      _ ≤ (2 : ℝ) ^ (-(k : ℤ)) * ((R : ℝ) + 1) := by
            have hr : |(r : ℝ)| ≤ (R : ℝ) := by
              have : |r| ≤ (R : ℤ) := by
                rw [← Int.natCast_natAbs]; exact_mod_cast (show r.natAbs ≤ R by omega)
              exact_mod_cast this
            have hr0 : 0 ≤ |(r : ℝ)| := abs_nonneg _
            have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (-(k : ℤ)) := by positivity
            nlinarith
      _ < (δ / ((R : ℝ) + 1)) * ((R : ℝ) + 1) :=
            mul_lt_mul_of_pos_right hk_pow (by positivity)
      _ = δ := div_mul_cancel₀ δ (by positivity)
  have hLHS1 : |subdivisionIter a (k + 1) deltaLp i - φ x| < ε / (4 * A) :=
    hK (k + 1) (by omega) i
  have hLHS2 : |φ x - φ t₀| < ε / (4 * A) := by
    have := hδ (show dist x t₀ < δ by rwa [Real.dist_eq])
    rwa [Real.dist_eq] at this
  have hstep_i : subdivisionIter a (k + 1) deltaLp i =
      ∑ m ∈ F, a (r + 2 * m) * subdivisionIter a k deltaLp (j - m) := by
    rw [subdivisionIter, subdivisionStep_apply ha]
    have hbij : (∑' l : ℤ, a (i - 2 * l) * subdivisionIter a k deltaLp l) =
        ∑' m : ℤ, a (r + 2 * m) * subdivisionIter a k deltaLp (j - m) := by
      refine (Equiv.tsum_eq (Equiv.subLeft j) _).symm.trans ?_
      refine tsum_congr fun m ↦ ?_
      congr 2
      simp only [Equiv.subLeft_apply, i]
      omega
    rw [hbij, tsum_eq_sum (s := F)]
    intro m hm
    have ha0 : a (r + 2 * m) = 0 := by
      by_contra hne
      exact hm (Finset.mem_image.mpr ⟨r + 2 * m, ha.mem_toFinset.mpr hne, by omega⟩)
    rw [ha0, zero_mul]
  have hRHS : |subdivisionIter a (k + 1) deltaLp i - S * φ t₀| < ε / 2 := by
    rw [hstep_i, show S * φ t₀ = ∑ m ∈ F, a (r + 2 * m) * φ t₀ by rw [← Finset.sum_mul]]
    rw [← Finset.sum_sub_distrib]
    calc
      |∑ m ∈ F, (a (r + 2 * m) * subdivisionIter a k deltaLp (j - m) - a (r + 2 * m) * φ t₀)|
          ≤ ∑ m ∈ F, |a (r + 2 * m) * subdivisionIter a k deltaLp (j - m) -
              a (r + 2 * m) * φ t₀| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ F, |a (r + 2 * m)| * (ε / (2 * A)) := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          rw [← mul_sub, abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have hA1 := hK k (le_max_left _ _) (j - m)
          have hmd : |(2 : ℝ) ^ (-(k : ℤ)) * ((j - m : ℤ) : ℝ) - t₀| < δ := by
            have heq : (2 : ℝ) ^ (-(k : ℤ)) * ((j - m : ℤ) : ℝ) - t₀ =
                ((2 : ℝ) ^ (-(k : ℤ)) * (j : ℝ) - t₀) -
                  (2 : ℝ) ^ (-(k : ℤ)) * (m : ℝ) := by
              push_cast; ring
            rw [heq]
            have hm_le : |(m : ℝ)| ≤ (R : ℝ) := by
              have h1 : m.natAbs ≤ F.sup fun x ↦ x.natAbs := Finset.le_sup hm
              have h2 : |m| ≤ (R : ℤ) := by
                rw [← Int.natCast_natAbs]; exact_mod_cast (show m.natAbs ≤ R by omega)
              exact_mod_cast h2
            calc
              |((2 : ℝ) ^ (-(k : ℤ)) * (j : ℝ) - t₀) - (2 : ℝ) ^ (-(k : ℤ)) * (m : ℝ)|
                  ≤ |(2 : ℝ) ^ (-(k : ℤ)) * (j : ℝ) - t₀| +
                    |(2 : ℝ) ^ (-(k : ℤ)) * (m : ℝ)| := abs_sub _ _
              _ < (2 : ℝ) ^ (-(k : ℤ)) + (2 : ℝ) ^ (-(k : ℤ)) * |(m : ℝ)| := by
                  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (-(k : ℤ)))]
                  linarith
              _ ≤ (2 : ℝ) ^ (-(k : ℤ)) * ((R : ℝ) + 1) := by
                  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (-(k : ℤ)) := by positivity
                  nlinarith
              _ < (δ / ((R : ℝ) + 1)) * ((R : ℝ) + 1) :=
                  mul_lt_mul_of_pos_right hk_pow (by positivity)
              _ = δ := div_mul_cancel₀ δ (by positivity)
          have hA2 := hδ (show dist _ t₀ < δ by rwa [Real.dist_eq])
          rw [Real.dist_eq] at hA2
          have := abs_add_le
            (subdivisionIter a k deltaLp (j - m) -
              φ ((2 : ℝ) ^ (-(k : ℤ)) * ((j - m : ℤ) : ℝ)))
            (φ ((2 : ℝ) ^ (-(k : ℤ)) * ((j - m : ℤ) : ℝ)) - φ t₀)
          rw [sub_add_sub_cancel] at this
          have hhalf : ε / (4 * A) + ε / (4 * A) = ε / (2 * A) := by field_simp; ring
          linarith
      _ = (∑ m ∈ F, |a (r + 2 * m)|) * (ε / (2 * A)) := (Finset.sum_mul _ _ _).symm
      _ < A * (ε / (2 * A)) :=
          mul_lt_mul_of_pos_right (by dsimp [A]; linarith) (div_pos hε (mul_pos (by norm_num) hA))
      _ = ε / 2 := by field_simp
  have h1A : (1 : ℝ) ≤ A := by
    dsimp [A]; linarith [Finset.sum_nonneg (s := F) fun m _ ↦ abs_nonneg (a (r + 2 * m))]
  have hdiv : ε / (4 * A) ≤ ε / 4 :=
    div_le_div_of_nonneg_left hε.le (by norm_num) (by linarith)
  have h12 := abs_add_le (φ t₀ - φ x) (φ x - subdivisionIter a (k + 1) deltaLp i)
  rw [sub_add_sub_cancel, abs_sub_comm (φ t₀) (φ x),
    abs_sub_comm (φ x) (subdivisionIter a (k + 1) deltaLp i)] at h12
  have h123 := abs_add_le (φ t₀ - subdivisionIter a (k + 1) deltaLp i)
    (subdivisionIter a (k + 1) deltaLp i - S * φ t₀)
  rw [sub_add_sub_cancel] at h123
  change ε ≤ _ at h123
  linarith

/-- Dyn–Levin necessary condition: the mask of a convergent binary subdivision scheme sums
to `2`. -/
theorem IsConvergentScheme.evalUnit_one_eq_two {a : ℤ → ℝ} {φ : ℝ → ℝ}
    (hconv : IsConvergentScheme a φ) (ha : (Function.support a).Finite) :
    LaurentPolynomial.evalUnit 1 (LaurentPolynomial.ofMask a ha) = 2 := by
  classical
  rw [LaurentPolynomial.evalUnit_one_ofMask_eq_sum ha (s := ha.toFinset)
    (fun i hi ↦ ha.mem_toFinset.mpr hi)]
  have h0 := even_odd_mask_sum_eq_one hconv 0
  have h1 := even_odd_mask_sum_eq_one hconv 1
  rw [← Finset.sum_filter_add_sum_filter_not ha.toFinset (fun k : ℤ ↦ 2 ∣ k)]
  have heven : (∑ k ∈ {k ∈ ha.toFinset | 2 ∣ k}, a k) = ∑' m : ℤ, a (0 + 2 * m) := by
    rw [tsum_eq_sum (s := ({k ∈ ha.toFinset | 2 ∣ k}).image fun k ↦ k / 2)]
    · rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        obtain ⟨m, hm⟩ := (Finset.mem_filter.mp hk).2
        congr 1; omega
      · intro k₁ hk₁ k₂ hk₂ h
        obtain ⟨m₁, rfl⟩ := (Finset.mem_filter.mp hk₁).2
        obtain ⟨m₂, rfl⟩ := (Finset.mem_filter.mp hk₂).2
        dsimp only at h
        omega
    · intro m hm
      by_contra hne
      exact hm (Finset.mem_image.mpr ⟨2 * m, Finset.mem_filter.mpr
        ⟨ha.mem_toFinset.mpr (by simpa using hne), ⟨m, rfl⟩⟩, by omega⟩)
  have hodd : (∑ k ∈ {k ∈ ha.toFinset | ¬ 2 ∣ k}, a k) = ∑' m : ℤ, a (1 + 2 * m) := by
    rw [tsum_eq_sum (s := ({k ∈ ha.toFinset | ¬ 2 ∣ k}).image fun k ↦ (k - 1) / 2)]
    · rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hnd := (Finset.mem_filter.mp hk).2
        congr 1; omega
      · intro k₁ hk₁ k₂ hk₂ h
        have h1 := (Finset.mem_filter.mp hk₁).2
        have h2 := (Finset.mem_filter.mp hk₂).2
        dsimp only at h
        rcases Int.even_or_odd' k₁ with ⟨m₁, rfl | rfl⟩ <;>
          rcases Int.even_or_odd' k₂ with ⟨m₂, rfl | rfl⟩ <;> omega
    · intro m hm
      by_contra hne
      exact hm (Finset.mem_image.mpr ⟨1 + 2 * m, Finset.mem_filter.mpr
        ⟨ha.mem_toFinset.mpr hne, by omega⟩, by omega⟩)
  rw [heven, hodd, h0, h1]
  norm_num

/-- Partition of unity: integer translates of the basic limit function `φ` sum to `1`. -/
theorem IsConvergentScheme.tsum_shift_eq_one {a : ℤ → ℝ} {φ : ℝ → ℝ}
    (hconv : IsConvergentScheme a φ) (t : ℝ) :
    (∑' l : ℤ, φ (t - (l : ℝ))) = 1 := by
  have hmem : Memℓp (fun _ : ℤ ↦ (1 : ℝ)) ∞ := by
    rw [memℓp_infty_iff]; refine ⟨1, ?_⟩; rintro _ ⟨_, rfl⟩; norm_num
  let oneLp : lp (fun _ : ℤ ↦ ℝ) ∞ := ⟨fun _ ↦ 1, hmem⟩
  have hstep : subdivisionStep a oneLp = oneLp := by
    ext i
    rw [subdivisionStep_apply hconv.1]
    change (∑' j : ℤ, a (i - 2 * j) * 1) = 1
    simp_rw [mul_one]
    rcases Int.even_or_odd' i with ⟨q, rfl | rfl⟩
    · have hbij : (∑' j : ℤ, a (2 * q - 2 * j)) = ∑' m : ℤ, a (0 + 2 * m) := by
        refine (Equiv.tsum_eq (Equiv.subLeft q) _).symm.trans (tsum_congr fun m ↦ ?_)
        congr 1; simp only [Equiv.subLeft_apply]; omega
      rw [hbij, even_odd_mask_sum_eq_one hconv 0]
    · have hbij : (∑' j : ℤ, a (2 * q + 1 - 2 * j)) = ∑' m : ℤ, a (1 + 2 * m) := by
        refine (Equiv.tsum_eq (Equiv.subLeft q) _).symm.trans (tsum_congr fun m ↦ ?_)
        congr 1; simp only [Equiv.subLeft_apply]; omega
      rw [hbij, even_odd_mask_sum_eq_one hconv 1]
  have hiter : ∀ k : ℕ, subdivisionIter a k oneLp = oneLp := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => rw [subdivisionIter, ih, hstep]
  have hlim := hconv.limit_eq_tsum oneLp (f_inf := fun _ ↦ 1) continuous_const
    (fun ε hε ↦ ⟨0, fun k _ i ↦ by rw [hiter k]; simpa [oneLp] using hε⟩) t
  simpa [oneLp] using hlim.symm

/-- Support containment for the subdivision mask: if `support φ ⊆ (0, d + 1)`, then `1 ≤ d` and
`support a ⊆ [0, d + 1]`. -/
theorem IsConvergentScheme.mask_support_subset_of_support_subset
    {a : ℤ → ℝ} {φ : ℝ → ℝ}
    (hconv : IsConvergentScheme a φ) {d : ℕ}
    (hsupp : Function.support φ ⊆ Set.Ioo (0 : ℝ) ((d : ℝ) + 1)) :
    1 ≤ d ∧ ∀ {i : ℤ}, a i ≠ 0 → 0 ≤ i ∧ i ≤ (d : ℤ) + 1 := by
  classical
  have hd1 : 1 ≤ d := by
    by_contra hd0
    have hd_eq : d = 0 := by omega
    subst hd_eq
    have hsum := hconv.tsum_shift_eq_one 0
    have hzero : (∑' l : ℤ, φ (0 - (l : ℝ))) = 0 := by
      refine (tsum_congr fun l ↦ ?_).trans tsum_zero
      by_contra hne
      have hm := hsupp hne
      rw [Nat.cast_zero, zero_add, zero_sub, Set.mem_Ioo] at hm
      have h1 : (0 : ℤ) < -l := by exact_mod_cast hm.1
      have h2 : -l < (1 : ℤ) := by exact_mod_cast hm.2
      omega
    linarith
  refine ⟨hd1, fun {i} hi ↦ ?_⟩
  have ha := hconv.1
  have hne_a : ha.toFinset.Nonempty := ⟨i, ha.mem_toFinset.mpr hi⟩
  set m := ha.toFinset.min' hne_a
  set M := ha.toFinset.max' hne_a
  have hm_le_i : m ≤ i := Finset.min'_le _ _ (ha.mem_toFinset.mpr hi)
  have hi_le_M : i ≤ M := Finset.le_max' _ _ (ha.mem_toFinset.mpr hi)
  have ham : a m ≠ 0 := ha.mem_toFinset.mp (Finset.min'_mem _ hne_a)
  have haM : a M ≠ 0 := ha.mem_toFinset.mp (Finset.max'_mem _ hne_a)
  have hsupp_ne : (Function.support φ).Nonempty := hconv.2.2.2.2
  have hbdd_below : BddBelow (Function.support φ) := ⟨0, fun x hx ↦ (hsupp hx).1.le⟩
  have hbdd_above : BddAbove (Function.support φ) :=
    ⟨(d : ℝ) + 1, fun x hx ↦ (hsupp hx).2.le⟩
  set t₀ := sInf (Function.support φ)
  set t₁ := sSup (Function.support φ)
  have ht₀_ge : 0 ≤ t₀ := le_csInf hsupp_ne fun x hx ↦ (hsupp hx).1.le
  have ht₁_le : t₁ ≤ (d : ℝ) + 1 := csSup_le hsupp_ne fun x hx ↦ (hsupp hx).2.le
  have hm_ge : (0 : ℝ) ≤ (m : ℝ) := by
    suffices h : t₀ ≤ (m : ℝ) by linarith
    by_contra hlt; push Not at hlt
    set δ : ℝ := min 1 (t₀ - (m : ℝ))
    have hδ : 0 < δ := lt_min zero_lt_one (by linarith)
    obtain ⟨u, hu_mem, hu_lt⟩ := Real.lt_sInf_add_pos hsupp_ne hδ
    have hu_ge : t₀ ≤ u := csInf_le hbdd_below hu_mem
    set t : ℝ := (u + (m : ℝ)) / 2
    have hphi_t : φ t = a m * φ u := by
      rw [hconv.two_scale_refinable t, tsum_eq_single m]
      · congr 2; dsimp [t]; ring
      · intro k hk
        by_cases hak : a k = 0
        · rw [hak, zero_mul]
        · have hmk : m < k := lt_of_le_of_ne (Finset.min'_le _ _ (ha.mem_toFinset.mpr hak))
            (Ne.symm hk)
          have harg : 2 * t - (k : ℝ) < t₀ := by
            have hmk' : (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (show m + 1 ≤ k by omega)
            have hδ1 : δ ≤ 1 := min_le_left _ _
            dsimp [t]; linarith
          have hphi0 : φ (2 * t - (k : ℝ)) = 0 := by
            by_contra hne
            linarith [csInf_le hbdd_below hne]
          rw [hphi0, mul_zero]
    have ht_mem : t ∈ Function.support φ := by
      rw [Function.mem_support, hphi_t]
      exact mul_ne_zero ham hu_mem
    have ht_ge : t₀ ≤ t := csInf_le hbdd_below ht_mem
    have hδ2 : δ ≤ t₀ - (m : ℝ) := min_le_right _ _
    dsimp [t] at ht_ge; linarith
  have hM_le : (M : ℝ) ≤ (d : ℝ) + 1 := by
    suffices h : (M : ℝ) ≤ t₁ by linarith
    by_contra hgt; push Not at hgt
    set δ : ℝ := min 1 ((M : ℝ) - t₁)
    have hδ : 0 < δ := lt_min zero_lt_one (by linarith)
    obtain ⟨u, hu_mem, hu_gt⟩ := Real.add_neg_lt_sSup hsupp_ne (show -δ < 0 by linarith)
    have hu_le : u ≤ t₁ := le_csSup hbdd_above hu_mem
    set t : ℝ := (u + (M : ℝ)) / 2
    have hphi_t : φ t = a M * φ u := by
      rw [hconv.two_scale_refinable t, tsum_eq_single M]
      · congr 2; dsimp [t]; ring
      · intro k hk
        by_cases hak : a k = 0
        · rw [hak, zero_mul]
        · have hkM : k < M := lt_of_le_of_ne (Finset.le_max' _ _ (ha.mem_toFinset.mpr hak)) hk
          have harg : t₁ < 2 * t - (k : ℝ) := by
            have hkM' : (k : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast (show k + 1 ≤ M by omega)
            have hδ1 : δ ≤ 1 := min_le_left _ _
            dsimp [t]; linarith
          have hphi0 : φ (2 * t - (k : ℝ)) = 0 := by
            by_contra hne
            linarith [le_csSup hbdd_above hne]
          rw [hphi0, mul_zero]
    have ht_mem : t ∈ Function.support φ := by
      rw [Function.mem_support, hphi_t]
      exact mul_ne_zero haM hu_mem
    have ht_le : t ≤ t₁ := le_csSup hbdd_above ht_mem
    have hδ2 : δ ≤ (M : ℝ) - t₁ := min_le_right _ _
    dsimp [t] at ht_le; linarith
  exact ⟨(show (0 : ℤ) ≤ m by exact_mod_cast hm_ge).trans hm_le_i,
    hi_le_M.trans (by exact_mod_cast hM_le)⟩

/-- Monotonicity preservation: if `a(z) = (1 + z) b(z)` with `b ≥ 0` and the initial sequence `c`
is monotone, then the continuous dyadic limit `f_inf` is monotone on `ℝ`. -/
theorem IsConvergentScheme.monotone_limit {a b : ℤ → ℝ} {φ : ℝ → ℝ}
    (_hconv : IsConvergentScheme a φ) {ha : (Function.support a).Finite}
    {hb : (Function.support b).Finite}
    (hab : LaurentPolynomial.ofMask a ha =
      (1 + LaurentPolynomial.T 1) * LaurentPolynomial.ofMask b hb)
    (hb_nonneg : ∀ l : ℤ, 0 ≤ b l) {c : lp (fun _ : ℤ ↦ ℝ) ∞}
    (hc_mono : Monotone (fun i : ℤ ↦ c i)) {f_inf : ℝ → ℝ}
    (hf_cont : Continuous f_inf)
    (hf_conv : ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∀ i : ℤ,
      |subdivisionIter a k c i - f_inf ((2 : ℝ) ^ (-(k : ℤ)) * (i : ℝ))| < ε) :
    Monotone f_inf := by
  have ha_eq : ∀ k : ℤ, a k = b k + b (k - 1) := fun k ↦ by
    have := congrArg (fun p : ℝ[T;T⁻¹] ↦ p.coeff k) hab
    simpa only [LaurentPolynomial.coeff_ofMask, LaurentPolynomial.coeff_one_add_T_mul] using this
  have hstep_mono : ∀ u : lp (fun _ : ℤ ↦ ℝ) ∞,
      Monotone (fun i : ℤ ↦ u i) → Monotone (fun i : ℤ ↦ subdivisionStep a u i) := by
    intro u hu
    refine monotone_iff_forall_lt.mpr fun i₁ i₂ hlt ↦ ?_
    have hsucc : ∀ i : ℤ, subdivisionStep a u i ≤ subdivisionStep a u (i + 1) := fun i ↦ by
      classical
      rw [subdivisionStep_apply ha, subdivisionStep_apply ha]
      let F : Finset ℤ := hb.toFinset.image (fun k ↦ (i - k) / 2) ∪
        hb.toFinset.image (fun k ↦ (i - 1 - k) / 2) ∪
        hb.toFinset.image (fun k ↦ (i + 1 - k) / 2)
      have h1 : (∑' j : ℤ, a (i - 2 * j) * u j) =
          (∑' j : ℤ, b (i - 2 * j) * u j) + ∑' j : ℤ, b (i - 1 - 2 * j) * u j := by
        have hs1 : Summable (fun j : ℤ ↦ b (i - 2 * j) * u j) :=
          summable_of_ne_finset_zero (s := F) fun j hj ↦ by
            have hb0 : b (i - 2 * j) = 0 := by
              by_contra hne
              exact hj (Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_image.mpr ⟨i - 2 * j, hb.mem_toFinset.mpr hne, by omega⟩)))
            rw [hb0, zero_mul]
        have hs2 : Summable (fun j : ℤ ↦ b (i - 1 - 2 * j) * u j) :=
          summable_of_ne_finset_zero (s := F) fun j hj ↦ by
            have hb0 : b (i - 1 - 2 * j) = 0 := by
              by_contra hne
              exact hj (Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_image.mpr ⟨i - 1 - 2 * j, hb.mem_toFinset.mpr hne, by omega⟩)))
            rw [hb0, zero_mul]
        rw [← hs1.tsum_add hs2]
        refine tsum_congr fun j ↦ ?_
        rw [ha_eq, add_mul, show i - 2 * j - 1 = i - 1 - 2 * j by omega]
      have h2 : (∑' j : ℤ, a (i + 1 - 2 * j) * u j) =
          (∑' j : ℤ, b (i + 1 - 2 * j) * u j) + ∑' j : ℤ, b (i - 2 * j) * u j := by
        have hs1 : Summable (fun j : ℤ ↦ b (i + 1 - 2 * j) * u j) :=
          summable_of_ne_finset_zero (s := F) fun j hj ↦ by
            have hb0 : b (i + 1 - 2 * j) = 0 := by
              by_contra hne
              exact hj (Finset.mem_union_right _
                (Finset.mem_image.mpr ⟨i + 1 - 2 * j, hb.mem_toFinset.mpr hne, by omega⟩))
            rw [hb0, zero_mul]
        have hs2 : Summable (fun j : ℤ ↦ b (i - 2 * j) * u j) :=
          summable_of_ne_finset_zero (s := F) fun j hj ↦ by
            have hb0 : b (i - 2 * j) = 0 := by
              by_contra hne
              exact hj (Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_image.mpr ⟨i - 2 * j, hb.mem_toFinset.mpr hne, by omega⟩)))
            rw [hb0, zero_mul]
        rw [← hs1.tsum_add hs2]
        refine tsum_congr fun j ↦ ?_
        rw [ha_eq, add_mul, show i + 1 - 2 * j - 1 = i - 2 * j by omega]
      have hshift : (∑' j : ℤ, b (i + 1 - 2 * j) * u j) =
          ∑' j : ℤ, b (i - 1 - 2 * j) * u (j + 1) := by
        refine (Equiv.tsum_eq (Equiv.addRight (1 : ℤ)) _).symm.trans (tsum_congr fun j ↦ ?_)
        change b (i + 1 - 2 * (j + 1)) * u (j + 1) = b (i - 1 - 2 * j) * u (j + 1)
        congr 2; omega
      rw [h1, h2, hshift]
      have hle : (∑' j : ℤ, b (i - 1 - 2 * j) * u j) ≤
          ∑' j : ℤ, b (i - 1 - 2 * j) * u (j + 1) := by
        rw [tsum_eq_sum (s := F), tsum_eq_sum (s := F)]
        · exact Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (hu (by omega)) (hb_nonneg _)
        · intro j hj
          have hb0 : b (i - 1 - 2 * j) = 0 := by
            by_contra hne
            exact hj (Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨i - 1 - 2 * j, hb.mem_toFinset.mpr hne, by omega⟩)))
          rw [hb0, zero_mul]
        · intro j hj
          have hb0 : b (i - 1 - 2 * j) = 0 := by
            by_contra hne
            exact hj (Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨i - 1 - 2 * j, hb.mem_toFinset.mpr hne, by omega⟩)))
          rw [hb0, zero_mul]
      linarith
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hlt.le)
    have hhi : i₂ = i₁ + (n : ℤ) := by omega
    rw [hhi]
    clear hn hhi hlt i₂
    induction n with
    | zero => simp
    | succ n ih =>
      have : i₁ + ((n + 1 : ℕ) : ℤ) = (i₁ + (n : ℤ)) + 1 := by push_cast; omega
      rw [this]
      exact ih.trans (hsucc (i₁ + (n : ℤ)))
  have hiter_mono : ∀ k : ℕ, Monotone (fun i : ℤ ↦ subdivisionIter a k c i) := by
    intro k; induction k with
    | zero => exact hc_mono
    | succ k ih => exact hstep_mono _ ih
  intro t₁ t₂ ht
  by_contra hgt; push Not at hgt
  set ε : ℝ := f_inf t₁ - f_inf t₂
  have hε : 0 < ε := sub_pos.mpr hgt
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
    Metric.continuousAt_iff.mp hf_cont.continuousAt (ε / 4) (by linarith)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ :=
    Metric.continuousAt_iff.mp hf_cont.continuousAt (ε / 4) (by linarith)
  obtain ⟨K, hK⟩ := hf_conv (ε / 4) (by linarith)
  have htend : Filter.Tendsto (fun n : ℕ ↦ ((2 : ℝ)⁻¹) ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨N, hN⟩ :=
    (Metric.tendsto_atTop.mp htend) (min δ₁ δ₂) (lt_min hδ₁_pos hδ₂_pos)
  let k : ℕ := max K N
  have hk_pow : (2 : ℝ) ^ (-(k : ℤ)) < min δ₁ δ₂ := by
    have := hN k (le_max_right _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
    rwa [zpow_neg, zpow_natCast, ← inv_pow]
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  set i₁ : ℤ := ⌊(2 : ℝ) ^ k * t₁⌋
  set i₂ : ℤ := ⌊(2 : ℝ) ^ k * t₂⌋
  have hi_le : i₁ ≤ i₂ := Int.floor_mono (mul_le_mul_of_nonneg_left ht h2k_pos.le)
  have hc1 := hK k (le_max_left _ _) i₁
  have hc2 := hK k (le_max_left _ _) i₂
  have hf1 := hδ₁ (show dist ((2 : ℝ) ^ (-(k : ℤ)) * (i₁ : ℝ)) t₁ < δ₁ by
    rw [Real.dist_eq]
    exact (dyadic_floor_dist k t₁).trans (hk_pow.trans_le (min_le_left _ _)))
  have hf2 := hδ₂ (show dist ((2 : ℝ) ^ (-(k : ℤ)) * (i₂ : ℝ)) t₂ < δ₂ by
    rw [Real.dist_eq]
    exact (dyadic_floor_dist k t₂).trans (hk_pow.trans_le (min_le_right _ _)))
  rw [Real.dist_eq] at hf1 hf2
  have hmono := hiter_mono k hi_le
  linarith [(abs_lt.mp hc1).1, (abs_lt.mp hc2).2, (abs_lt.mp hf1).1, (abs_lt.mp hf2).2]

end Subdivision
