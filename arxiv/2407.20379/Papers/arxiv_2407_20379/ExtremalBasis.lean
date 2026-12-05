module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: W. Riley Casper, Milen Yakimov, "The
   restricted discrete Fourier transform", arXiv:2407.20379, https://arxiv.org/abs/2407.20379.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_20379.CommutingOperators

/-!
# An Extremal Basis for `𝒞_a` and Extremal Support (Section 3)

Formalization of Section 3 (Theorem 3.1 / Spectral Theorem (a), Definition 3.2, and Theorem 3.3)
of W. Riley Casper and Milen Yakimov, *The restricted Discrete Fourier Transform*
(`arXiv:2407.20379`), proved under standard Lean axioms:

1. **`q`-Pochhammer symbols, Gaussian `q`-binomial coefficients, and the `q`-binomial theorem
   (Section 3)**: `qPochhammer`, `qBinomial`, the `q`-Pascal identity `qBinomial_succ`, and
   `qBinomial_expansion`.
2. **Primitive root nonvanishing and DFT of `q`-binomial coefficients**: `xiRoot_pow_ne_one`,
   `one_sub_xiRoot_pow_ne_zero`, and `dft_qBinomial_term`.
3. **`q`-Pochhammer representation and support of `ψ_a` (Theorem 3.1)**:
   `psiFunc_eq_qPochhammer` and `psiFunc_support_eq`, showing `supp(ψ_a) = [-a, a]`.
4. **Explicit DFT and frequency support of the extremal basis (Theorem 3.1)**:
   `dft_extremalBasisVec_eq` and `support_dft_extremalBasisVec`, showing that the discrete
   Fourier transform of `x ↦ ξ^{-k x} ψ_a(x)` is supported on `[-a + r - 1 - k, a - k]` where
   `r = 4a + 2 - N`.
5. **Extremal basis of `𝒞_a` and extremal support (Theorems 3.1 and 3.3)**:
   `extremalBasisVec_mem_restrictedDFTSubspace`, `extremalBasisVec_linearIndependent`,
   `extremalBasis`, and `extremalBasisVec_hasExtremalSupport`.

## Main declarations

* `qPochhammer`, `qBinomial`, `qBinomial_succ`, `qBinomial_expansion`: `q`-Pochhammer symbols,
  Gaussian `q`-binomial coefficients, and the `q`-binomial expansion.
* `xiRoot_pow_ne_one`, `one_sub_xiRoot_pow_ne_zero`, `dft_qBinomial_term`: nonvanishing of
  `1 - ξ^k` for `0 < k < N` and DFT evaluation of `q`-binomial terms.
* `psiFunc_eq_qPochhammer`, `psiFunc_support_eq`: `q`-Pochhammer representation and exact
  support of `ψ_a`.
* `dft_extremalBasisVec_eq`, `support_dft_extremalBasisVec`: explicit DFT and frequency support of
  `extremalBasisVec N a k`.
* `extremalBasisVec_mem_restrictedDFTSubspace`, `extremalBasisVec_linearIndependent`,
  `extremalBasis`, `extremalBasisVec_hasExtremalSupport`: Theorems 3.1 and 3.3.
-/

@[expose] public section

namespace Papers.arxiv_2407_20379

open scoped BigOperators ComplexConjugate InnerProductSpace Matrix ZMod

/-! ### `q`-Pochhammer Symbols, Gaussian `q`-Binomial Coefficients, and the `q`-Binomial Theorem -/

section QBinomial

/-- The `q`-Pochhammer symbol `(z; q)_n = ∏_{k=0}^{n-1} (1 - z q^k)`. -/
def qPochhammer (z q : ℂ) (n : ℕ) : ℂ :=
  ∏ k ∈ Finset.range n, (1 - z * q ^ k)

@[simp]
theorem qPochhammer_zero (z q : ℂ) : qPochhammer z q 0 = 1 := by
  simp [qPochhammer]

@[simp]
theorem qPochhammer_succ (z q : ℂ) (n : ℕ) :
    qPochhammer z q (n + 1) = qPochhammer z q n * (1 - z * q ^ n) := by
  simp [qPochhammer, Finset.prod_range_succ]

theorem qPochhammer_succ_left (z q : ℂ) (n : ℕ) :
    qPochhammer z q (n + 1) = (1 - z) * qPochhammer (z * q) q n := by
  simp only [qPochhammer, Finset.prod_range_succ', pow_zero, mul_one]
  rw [mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [pow_succ', mul_assoc]

/-- The Gaussian `q`-binomial coefficient `binom(n, x)_q`, defined as
`∏_{k=0}^{x-1} (1 - q^{n-k}) / ∏_{k=0}^{x-1} (1 - q^{k+1})` for `x ≤ n` and `0` for `n < x`. -/
noncomputable def qBinomial (q : ℂ) (n x : ℕ) : ℂ :=
  if x ≤ n then
    (∏ k ∈ Finset.range x, (1 - q ^ (n - k))) / (∏ k ∈ Finset.range x, (1 - q ^ (k + 1)))
  else
    0

@[simp]
theorem qBinomial_zero (q : ℂ) (n : ℕ) : qBinomial q n 0 = 1 := by
  simp [qBinomial]

theorem qBinomial_self {q : ℂ} {n : ℕ}
    (hq : ∏ k ∈ Finset.range n, (1 - q ^ (k + 1)) ≠ 0) :
    qBinomial q n n = 1 := by
  simp only [qBinomial, le_refl, reduceIte]
  have hnum : (∏ k ∈ Finset.range n, (1 - q ^ (n - k))) =
      ∏ k ∈ Finset.range n, (1 - q ^ (k + 1)) := by
    rw [← Finset.prod_range_reflect (fun k ↦ 1 - q ^ (k + 1)) n]
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    have hk' : k < n := Finset.mem_range.mp hk
    congr 2
    omega
  rw [hnum, div_self hq]

@[simp]
theorem qBinomial_of_gt {q : ℂ} {n x : ℕ} (hx : n < x) : qBinomial q n x = 0 := by
  simp [qBinomial, not_le.mpr hx]

/-- The `q`-Pascal recurrence for Gaussian `q`-binomial coefficients:
`binom(n + 1, x)_q = binom(n, x - 1)_q + q^x binom(n, x)_q` for `1 ≤ x ≤ n`. -/
theorem qBinomial_succ {q : ℂ} {n x : ℕ} (hx1 : 1 ≤ x) (hxn : x ≤ n)
    (hq : ∏ k ∈ Finset.range x, (1 - q ^ (k + 1)) ≠ 0) :
    qBinomial q (n + 1) x = qBinomial q n (x - 1) + q ^ x * qBinomial q n x := by
  obtain ⟨y, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : x ≠ 0)
  have hy_le : y ≤ n := by omega
  have hy1_le_n1 : y + 1 ≤ n + 1 := by omega
  have hy_eq : y.succ - 1 = y := Nat.succ_sub_one y
  simp only [qBinomial, hy1_le_n1, hy_le, hxn, reduceIte, hy_eq]
  set Dy : ℂ := ∏ k ∈ Finset.range y, (1 - q ^ (k + 1))
  set Ny : ℂ := ∏ k ∈ Finset.range y, (1 - q ^ (n - k))
  have hDx : (∏ k ∈ Finset.range (y + 1), (1 - q ^ (k + 1))) = Dy * (1 - q ^ (y + 1)) := by
    simp [Dy, Finset.prod_range_succ]
  have hDy : Dy ≠ 0 := by
    intro h0
    apply hq
    rw [hDx, h0, zero_mul]
  have h1q : 1 - q ^ (y + 1) ≠ 0 := by
    intro h0
    apply hq
    rw [hDx, h0, mul_zero]
  have hN1 : (∏ k ∈ Finset.range (y + 1), (1 - q ^ (n + 1 - k))) =
      (1 - q ^ (n + 1)) * Ny := by
    rw [Finset.prod_range_succ']
    simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, mul_comm]
    congr 1
  have hN3 : (∏ k ∈ Finset.range (y + 1), (1 - q ^ (n - k))) =
      Ny * (1 - q ^ (n - y)) := by
    simp [Ny, Finset.prod_range_succ]
  rw [hDx, hN1, hN3]
  have hpow : q ^ (y + 1) * q ^ (n - y) = q ^ (n + 1) := by
    rw [← pow_add]
    congr 1
    omega
  field_simp [hDy, h1q]
  linear_combination Ny * hpow

private lemma nat_triangular_succ (x : ℕ) :
    x + x * (x - 1) / 2 = x * (x + 1) / 2 := by
  rcases x with _ | x
  · simp
  · have h : (x + 1) + (x + 1) * x / 2 = ((x + 1) * x + 2 * (x + 1)) / 2 := by omega
    rw [Nat.succ_sub_one, h]
    congr 1
    ring

/-- Section 3: the `q`-binomial theorem
`(z; q)_m = ∑_{x=0}^m (-z)^x q^{x(x-1)/2} binom(m, x)_q`. -/
theorem qBinomial_expansion (m : ℕ) (z q : ℂ) (hq : ∀ k < m, 1 - q ^ (k + 1) ≠ 0) :
    qPochhammer z q m =
      ∑ x ∈ Finset.range (m + 1), (-z) ^ x * q ^ (x * (x - 1) / 2) * qBinomial q m x := by
  induction m generalizing z with
  | zero =>
    simp
  | succ m ih =>
    have hq_m : ∀ k < m, 1 - q ^ (k + 1) ≠ 0 := fun k hk ↦ hq k (by omega)
    have hprod_ne : ∀ x ≤ m + 1, ∏ k ∈ Finset.range x, (1 - q ^ (k + 1)) ≠ 0 := by
      intro x hx
      refine Finset.prod_ne_zero_iff.mpr fun k hk ↦ ?_
      have hk' : k < x := Finset.mem_range.mp hk
      exact hq k (by omega)
    rw [qPochhammer_succ_left, ih (z * q) hq_m, Finset.mul_sum]
    have hterm :
        ∀ x ∈ Finset.range (m + 1),
          (1 - z) * ((-(z * q)) ^ x * q ^ (x * (x - 1) / 2) * qBinomial q m x) =
            (-z) ^ x * q ^ (x * (x + 1) / 2) * qBinomial q m x +
              (-z) ^ (x + 1) * q ^ (x * (x + 1) / 2) * qBinomial q m x := by
      intro x _
      have hneg : -(z * q) = (-z) * q := by ring
      rw [hneg, mul_pow, mul_assoc ((-z) ^ x), ← pow_add, nat_triangular_succ x]
      calc
        (1 - z) * ((-z) ^ x * q ^ (x * (x + 1) / 2) * qBinomial q m x)
            = (-z) ^ x * q ^ (x * (x + 1) / 2) * qBinomial q m x +
                ((-z) ^ x * (-z)) * q ^ (x * (x + 1) / 2) * qBinomial q m x := by ring
        _ = (-z) ^ x * q ^ (x * (x + 1) / 2) * qBinomial q m x +
              (-z) ^ (x + 1) * q ^ (x * (x + 1) / 2) * qBinomial q m x := by
            rw [← pow_succ]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    set A : ℕ → ℂ := fun x ↦ (-z) ^ x * q ^ (x * (x + 1) / 2) * qBinomial q m x
    set B : ℕ → ℂ := fun x ↦ (-z) ^ (x + 1) * q ^ (x * (x + 1) / 2) * qBinomial q m x
    have hA : ∑ x ∈ Finset.range (m + 1), A x =
        (∑ x ∈ Finset.range m, A (x + 1)) + A 0 := Finset.sum_range_succ' A m
    have hB : ∑ x ∈ Finset.range (m + 1), B x =
        (∑ x ∈ Finset.range m, B x) + B m := Finset.sum_range_succ B m
    have hR :
        (∑ x ∈ Finset.range (m + 2),
            (-z) ^ x * q ^ (x * (x - 1) / 2) * qBinomial q (m + 1) x) =
          ((∑ x ∈ Finset.range m,
              (-z) ^ (x + 1) * q ^ ((x + 1) * x / 2) * qBinomial q (m + 1) (x + 1)) +
            (-z) ^ 0 * q ^ 0 * qBinomial q (m + 1) 0) +
            (-z) ^ (m + 1) * q ^ ((m + 1) * m / 2) * qBinomial q (m + 1) (m + 1) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      simp only [Nat.add_sub_cancel, zero_mul, Nat.zero_div]
    rw [hA, hB, hR]
    have h0 : A 0 = (-z) ^ 0 * q ^ 0 * qBinomial q (m + 1) 0 := by simp [A]
    have hm_top : B m = (-z) ^ (m + 1) * q ^ ((m + 1) * m / 2) * qBinomial q (m + 1) (m + 1) := by
      simp only [B, qBinomial_self (hprod_ne m (by omega)),
        qBinomial_self (hprod_ne (m + 1) le_rfl), mul_one, mul_comm (m + 1) m]
    have hmid :
        (∑ x ∈ Finset.range m, A (x + 1)) + (∑ x ∈ Finset.range m, B x) =
          ∑ x ∈ Finset.range m,
            (-z) ^ (x + 1) * q ^ ((x + 1) * x / 2) * qBinomial q (m + 1) (x + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hxm : x < m := Finset.mem_range.mp hx
      rw [qBinomial_succ (by omega) (by omega) (hprod_ne (x + 1) (by omega))]
      simp only [A, B, Nat.add_sub_cancel]
      have hexp : x + 1 + (x + 1) * x / 2 = (x + 1) * (x + 2) / 2 := by
        simpa [Nat.mul_comm (x + 1) x] using nat_triangular_succ (x + 1)
      calc
        (-z) ^ (x + 1) * q ^ ((x + 1) * (x + 2) / 2) * qBinomial q m (x + 1) +
            (-z) ^ (x + 1) * q ^ (x * (x + 1) / 2) * qBinomial q m x
          = (-z) ^ (x + 1) * q ^ (x + 1 + (x + 1) * x / 2) * qBinomial q m (x + 1) +
              (-z) ^ (x + 1) * q ^ ((x + 1) * x / 2) * qBinomial q m x := by
            rw [hexp, mul_comm x (x + 1)]
        _ = (-z) ^ (x + 1) * q ^ ((x + 1) * x / 2) *
              (qBinomial q m x + q ^ (x + 1) * qBinomial q m (x + 1)) := by
            rw [pow_add]
            ring
    rw [h0, hm_top, ← hmid]
    ring

end QBinomial

/-! ### Primitive Root Nonvanishing and DFT of `q`-Binomial Terms -/

section DftQBinomial

/-- For `0 < k < N`, the `k`-th power of `ξ = exp(2πi / N)` is not equal to `1`. -/
theorem xiRoot_pow_ne_one {N k : ℕ} (hk0 : 0 < k) (hkN : k < N) :
    (xiRoot N) ^ k ≠ 1 := by
  have : NeZero N := ⟨by omega⟩
  intro h
  rw [xiRoot_eq_stdAddChar_one, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one,
    ← (ZMod.stdAddChar (N := N)).map_zero_eq_one] at h
  have hk0Z : (k : ZMod N) = 0 := ZMod.injective_stdAddChar h
  have hdvd : N ∣ k := (ZMod.natCast_eq_zero_iff k N).mp hk0Z
  exact Nat.not_lt.mpr (Nat.le_of_dvd hk0 hdvd) hkN

/-- For `0 < k < N`, `1 - ξ^k ≠ 0`. -/
theorem one_sub_xiRoot_pow_ne_zero {N k : ℕ} (hk0 : 0 < k) (hkN : k < N) :
    1 - (xiRoot N) ^ k ≠ 0 :=
  sub_ne_zero.mpr (Ne.symm (xiRoot_pow_ne_one hk0 hkN))

private lemma prod_one_sub_xiRoot_pow_ne_zero {N x : ℕ} (hxN : x < N) :
    ∏ k ∈ Finset.range x, (1 - (xiRoot N) ^ (k + 1)) ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun k hk ↦ ?_
  have hk' : k < x := Finset.mem_range.mp hk
  exact one_sub_xiRoot_pow_ne_zero (by omega) (by omega)

/-- For `s < N` and `z : ℂ`, the DFT of `u ↦ (-z)^u ξ^{u(u-1)/2} binom(s, u)_ξ` (supported on
`0 ≤ u.val ≤ s`) evaluates at `y : ZMod N` to the `ξ`-Pochhammer symbol `(z χ(-y); ξ)_s`. -/
theorem dft_qBinomial_term {N s : ℕ} [NeZero N] (hs : s < N) (z : ℂ) (y : ZMod N) :
    𝓕 (fun u : ZMod N ↦
        if u.val ≤ s then
          (-z) ^ u.val * (xiRoot N) ^ (u.val * (u.val - 1) / 2) * qBinomial (xiRoot N) s u.val
        else 0) y =
      qPochhammer (z * ZMod.stdAddChar (-y)) (xiRoot N) s := by
  rw [ZMod.dft_apply]
  have hbij :
      (∑ u : ZMod N,
        ZMod.stdAddChar (-(u * y)) •
          (if u.val ≤ s then
            (-z) ^ u.val * (xiRoot N) ^ (u.val * (u.val - 1) / 2) * qBinomial (xiRoot N) s u.val
          else 0)) =
      ∑ x ∈ Finset.range N,
        (ZMod.stdAddChar (-y)) ^ x *
          (if x ≤ s then
            (-z) ^ x * (xiRoot N) ^ (x * (x - 1) / 2) * qBinomial (xiRoot N) s x
          else 0) := by
    refine Finset.sum_bij (fun (u : ZMod N) _ ↦ u.val)
      (fun u _ ↦ Finset.mem_range.mpr (ZMod.val_lt u))
      (fun u₁ _ u₂ _ h ↦ ZMod.val_injective N h)
      (fun x hx ↦
        ⟨(x : ZMod N), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hx)⟩)
      fun u _ ↦ ?_
    rw [smul_eq_mul]
    congr 1
    have hu : -(u * y) = u.val • (-y) := by
      rw [nsmul_eq_mul, ZMod.natCast_zmod_val]
      ring
    rw [hu, AddChar.map_nsmul_eq_pow]
  rw [hbij]
  have hsub :
      (∑ x ∈ Finset.range N,
        (ZMod.stdAddChar (-y)) ^ x *
          (if x ≤ s then
            (-z) ^ x * (xiRoot N) ^ (x * (x - 1) / 2) * qBinomial (xiRoot N) s x
          else 0)) =
      ∑ x ∈ Finset.range (s + 1),
        (-(z * ZMod.stdAddChar (-y))) ^ x * (xiRoot N) ^ (x * (x - 1) / 2) *
          qBinomial (xiRoot N) s x := by
    rw [← Finset.sum_subset (Finset.range_mono (by omega : s + 1 ≤ N))]
    · refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hxs : x ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
      simp only [hxs, reduceIte]
      have hneg : -(z * ZMod.stdAddChar (-y)) = (-z) * ZMod.stdAddChar (-y) := by ring
      rw [hneg, mul_pow]
      ring
    · intro x _ hx_not
      have hgt : ¬ x ≤ s := by
        rw [Finset.mem_range] at hx_not
        omega
      simp [hgt]
  rw [hsub, qBinomial_expansion s (z * ZMod.stdAddChar (-y)) (xiRoot N)
    fun k hk ↦ one_sub_xiRoot_pow_ne_zero (by omega) (by omega)]

end DftQBinomial

/-! ### `q`-Pochhammer Formula and Support of `ψ_a` (Theorem 3.1) -/

section PsiFuncQPochhammer

private lemma sin_pi_mul_eq_half_exp_mul_one_sub (θ : ℝ) :
    (Real.sin (Real.pi * θ) : ℂ) =
      (1 / 2 : ℂ) * Complex.exp (Real.pi * Complex.I * (1 / 2 - (θ : ℂ))) *
        (1 - Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ))) := by
  rw [Complex.ofReal_sin, Complex.sin, Complex.ofReal_mul]
  set E : ℂ := Complex.exp ((Real.pi : ℂ) * (θ : ℂ) * Complex.I)
  set Em : ℂ := Complex.exp (-((Real.pi : ℂ) * (θ : ℂ) * Complex.I))
  have hhalf : Complex.exp (Real.pi * Complex.I / 2) = Complex.I := by
    rw [show Real.pi * Complex.I / 2 = Real.pi / 2 * Complex.I by ring]
    exact Complex.exp_pi_div_two_mul_I
  have h1 : Complex.exp (Real.pi * Complex.I * (1 / 2 - (θ : ℂ))) = Complex.I * Em := by
    have hsplit : Real.pi * Complex.I * (1 / 2 - (θ : ℂ)) =
        Real.pi * Complex.I / 2 + (-((Real.pi : ℂ) * (θ : ℂ) * Complex.I)) := by ring
    rw [hsplit, Complex.exp_add, hhalf]
  have h2 : Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ)) = E * E := by
    simp only [E, ← Complex.exp_add]
    congr 1
    ring
  have hcancel : Em * E = 1 := by
    simp only [Em, E, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have hEm : Complex.exp (-((Real.pi : ℂ) * (θ : ℂ)) * Complex.I) = Em := by
    congr 1
    ring
  rw [h1, h2, hEm]
  linear_combination (1 / 2 : ℂ) * Complex.I * E * hcancel

/-- Theorem 3.1: `q`-Pochhammer representation of `ψ_a(j)` for `-a ≤ j ≤ a`. -/
theorem psiFunc_eq_qPochhammer {N a : ℕ} [NeZero N] (ha : 2 * a + 1 ≤ N) {j : ℤ}
    (hj_lo : -(a : ℤ) ≤ j) (hj_hi : j ≤ (a : ℤ)) :
    psiFunc N a (Int.cast j) =
      (1 / 2 : ℂ) ^ (N - 2 * a - 1) *
        ZMod.stdAddChar (((a : ℤ) * j : ℤ) : ZMod N) *
        qPochhammer (ZMod.stdAddChar (((a : ℤ) + 1 - j : ℤ) : ZMod N))
          (xiRoot N) (N - 2 * a - 1) := by
  rw [psiFunc_intCast ha hj_lo hj_hi]
  set s := N - 2 * a - 1
  have hsN : (s : ℤ) = (N : ℤ) - 2 * (a : ℤ) - 1 := by omega
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hIcc : Finset.Icc 1 s = (Finset.range s).map ⟨(· + 1), add_left_injective 1⟩ := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨x - 1, by omega, by omega⟩, fun ⟨m, hm, hmx⟩ ↦ ⟨by omega, by omega⟩⟩
  have hprod_shift :
      (∏ k ∈ Finset.Icc 1 s,
        (Real.sin (Real.pi * ((a : ℝ) + (k : ℝ) - (j : ℝ)) / (N : ℝ)) : ℂ)) =
      ∏ m ∈ Finset.range s,
        (Real.sin (Real.pi * (((a : ℝ) + (m : ℝ) + 1 - (j : ℝ)) / (N : ℝ))) : ℂ) := by
    rw [hIcc, Finset.prod_map]
    refine Finset.prod_congr rfl fun m _ ↦ ?_
    dsimp only [Function.Embedding.coeFn_mk]
    push_cast
    ring_nf
  rw [hprod_shift]
  have hfactor :
      ∀ m ∈ Finset.range s,
        (Real.sin (Real.pi * (((a : ℝ) + (m : ℝ) + 1 - (j : ℝ)) / (N : ℝ))) : ℂ) =
          (1 / 2 : ℂ) *
            Complex.exp (Real.pi * Complex.I *
              (1 / 2 - (((a : ℂ) + (m : ℂ) + 1 - (j : ℂ)) / (N : ℂ)))) *
            (1 - ZMod.stdAddChar (((a : ℤ) + 1 - j : ℤ) : ZMod N) * (xiRoot N) ^ m) := by
    intro m _
    rw [sin_pi_mul_eq_half_exp_mul_one_sub]
    push_cast
    congr 2
    have harg :
        ((a : ZMod N) + 1 - (j : ZMod N) + (m : ZMod N)) =
          (((a : ℤ) + 1 - j + (m : ℤ) : ℤ) : ZMod N) := by
      push_cast
      ring
    rw [xiRoot_eq_stdAddChar_one, ← AddChar.map_nsmul_eq_pow, ← AddChar.map_add_eq_mul,
      nsmul_eq_mul, mul_one, harg, ZMod.stdAddChar_coe]
    congr 1
    push_cast
    ring
  rw [Finset.prod_congr rfl hfactor, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_range, ← Complex.exp_sum]
  have hsC : (s : ℂ) = (N : ℂ) - 2 * (a : ℂ) - 1 := by exact_mod_cast hsN
  have hsum_arg :
      (∑ m ∈ Finset.range s,
        Real.pi * Complex.I * (1 / 2 - (((a : ℂ) + (m : ℂ) + 1 - (j : ℂ)) / (N : ℂ)))) =
      Real.pi * Complex.I * (s : ℂ) * (j : ℂ) / (N : ℂ) := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hsum_num :
        (∑ m ∈ Finset.range s, (((a : ℂ) + (m : ℂ) + 1 - (j : ℂ)) / (N : ℂ))) =
          ((s : ℂ) * ((a : ℂ) + 1 - (j : ℂ)) + (s : ℂ) * ((s : ℂ) - 1) / 2) / (N : ℂ) := by
      rw [← Finset.sum_div]
      congr 1
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul]
      have hgauss : (∑ m ∈ Finset.range s, (m : ℂ)) = (s : ℂ) * ((s : ℂ) - 1) / 2 := by
        rcases s with _ | s'
        · simp
        · have hnat : 2 * (∑ m ∈ Finset.range (s' + 1), m) = (s' + 1) * s' := by
            simpa [Nat.mul_comm] using Finset.sum_range_id_mul_two (s' + 1)
          have hcast :
              ((2 * ∑ m ∈ Finset.range (s' + 1), m : ℕ) : ℂ) =
                (((s' + 1) * s' : ℕ) : ℂ) := congrArg Nat.cast hnat
          push_cast at hcast ⊢
          linear_combination hcast / 2
      rw [hgauss]
      ring
    rw [hsum_num, hsC]
    field_simp [hN]
    ring
  rw [hsum_arg]
  have hexp_comb :
      Complex.exp (Real.pi * Complex.I * ((4 * (a : ℤ) + 2 - (N : ℤ) - 1 : ℤ) : ℂ) *
        (j : ℂ) / (N : ℂ)) *
        Complex.exp (Real.pi * Complex.I * (s : ℂ) * (j : ℂ) / (N : ℂ)) =
      ZMod.stdAddChar (((a : ℤ) * j : ℤ) : ZMod N) := by
    rw [← Complex.exp_add, ZMod.stdAddChar_coe]
    congr 1
    rw [hsC]
    push_cast
    field_simp [hN]
    ring
  calc
    Complex.exp (Real.pi * Complex.I * ((4 * (a : ℤ) + 2 - (N : ℤ) - 1 : ℤ) : ℂ) *
        (j : ℂ) / (N : ℂ)) *
      ((1 / 2 : ℂ) ^ s *
        Complex.exp (Real.pi * Complex.I * (s : ℂ) * (j : ℂ) / (N : ℂ)) *
        ∏ x ∈ Finset.range s,
          (1 - ZMod.stdAddChar (((a : ℤ) + 1 - j : ℤ) : ZMod N) * (xiRoot N) ^ x))
      = (1 / 2 : ℂ) ^ s *
          (Complex.exp (Real.pi * Complex.I * ((4 * (a : ℤ) + 2 - (N : ℤ) - 1 : ℤ) : ℂ) *
            (j : ℂ) / (N : ℂ)) *
            Complex.exp (Real.pi * Complex.I * (s : ℂ) * (j : ℂ) / (N : ℂ))) *
          qPochhammer (ZMod.stdAddChar (((a : ℤ) + 1 - j : ℤ) : ZMod N)) (xiRoot N) s := by
        simp only [qPochhammer]
        ring
    _ = (1 / 2 : ℂ) ^ s * ZMod.stdAddChar (((a : ℤ) * j : ℤ) : ZMod N) *
          qPochhammer (ZMod.stdAddChar (((a : ℤ) + 1 - j : ℤ) : ZMod N)) (xiRoot N) s := by
        rw [hexp_comb]

/-- Theorem 3.1: for `2 * a + 1 ≤ N`, `supp(ψ_a) = [-a, a]`. -/
theorem psiFunc_support_eq {N a : ℕ} (ha : 2 * a + 1 ≤ N) :
    Function.support (psiFunc N a) = discreteInterval N a := by
  ext x
  rw [Function.mem_support]
  constructor
  · intro hne
    by_contra hnx
    exact hne (psiFunc_apply_of_notMem hnx)
  · rintro ⟨j, hj_lo, hj_hi, rfl⟩
    rw [psiFunc_intCast ha hj_lo hj_hi]
    refine mul_ne_zero (Complex.exp_ne_zero _) ?_
    refine Finset.prod_ne_zero_iff.mpr fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hnum_pos : (0 : ℝ) < (a : ℝ) + (k : ℝ) - (j : ℝ) := by
      have : (1 : ℤ) ≤ (a : ℤ) + (k : ℤ) - j := by omega
      exact_mod_cast this
    have hnum_lt : (a : ℝ) + (k : ℝ) - (j : ℝ) < (N : ℝ) := by
      have : (a : ℤ) + (k : ℤ) - j < (N : ℤ) := by omega
      exact_mod_cast this
    have harg_pos : 0 < Real.pi * ((a : ℝ) + (k : ℝ) - (j : ℝ)) / (N : ℝ) :=
      div_pos (mul_pos Real.pi_pos hnum_pos) hN_pos
    have harg_lt : Real.pi * ((a : ℝ) + (k : ℝ) - (j : ℝ)) / (N : ℝ) < Real.pi := by
      rw [div_lt_iff₀ hN_pos]
      nlinarith [Real.pi_pos]
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sin_pos_of_pos_of_lt_pi harg_pos harg_lt))

end PsiFuncQPochhammer

/-! ### Explicit DFT and Frequency Support of the Extremal Basis (Theorem 3.1) -/

section DftExtremalBasis

private lemma extremalBasisVec_apply_eq (N a k : ℕ) [NeZero N] (x : ZMod N) :
    extremalBasisVec N a k x = ZMod.stdAddChar (-((k : ZMod N) * x)) * psiFunc N a x :=
  rfl

/-- Theorem 3.1 (explicit DFT formula): for `2 * a + 1 ≤ N`, `0 < 4 * a + 2 - N`, and
`0 ≤ k < 4 * a + 2 - N`, the discrete Fourier transform of `x ↦ ξ^{-k x} ψ_a(x)` at `y : ZMod N`
is given explicitly in terms of `qBinomial (xiRoot N) (N - 2 * a - 1)`. -/
theorem dft_extremalBasisVec_eq {N a : ℕ} [NeZero N] (ha : 2 * a + 1 ≤ N)
    (k : ℕ) (y : ZMod N) :
    𝓕 (extremalBasisVec N a k) y =
      let s := N - 2 * a - 1
      let w : ZMod N := (((a : ℤ) - (k : ℤ) : ℤ) : ZMod N) - y
      (N : ℂ) * (1 / 2 : ℂ) ^ s *
        ZMod.stdAddChar
          (((a : ZMod N) * y - (((a : ℤ) - (k : ℤ) : ℤ) : ZMod N) * (a : ZMod N))) *
        (if w.val ≤ s then
          (-1 : ℂ) ^ w.val *
            (xiRoot N) ^ ((2 * a + 1) * w.val + w.val * (w.val - 1) / 2) *
            qBinomial (xiRoot N) s w.val
        else 0) := by
  dsimp only
  set s := N - 2 * a - 1
  set z : ℂ := ZMod.stdAddChar (((2 * (a : ℤ) + 1 : ℤ) : ZMod N))
  set g : ZMod N → ℂ := fun u ↦
    if u.val ≤ s then
      (-z) ^ u.val * (xiRoot N) ^ (u.val * (u.val - 1) / 2) * qBinomial (xiRoot N) s u.val
    else 0
  have hsN : s < N := by omega
  rw [ZMod.dft_apply]
  have hsum_int :
      (∑ x : ZMod N, ZMod.stdAddChar (-(x * y)) • extremalBasisVec N a k x) =
        ∑ i : Fin (2 * a + 1),
          ZMod.stdAddChar (-(intervalEmbed N a i * y)) •
            extremalBasisVec N a k (intervalEmbed N a i) := by
    refine sum_zmod_eq_sum_fin_of_support_subset_range (intervalEmbed_injective ha) _ fun x hx ↦ ?_
    rw [range_intervalEmbed] at hx
    simp [extremalBasisVec_apply_eq, psiFunc_apply_of_notMem hx]
  rw [hsum_int]
  have hterm_i :
      ∀ i : Fin (2 * a + 1),
        ZMod.stdAddChar (-(intervalEmbed N a i * y)) •
          extremalBasisVec N a k (intervalEmbed N a i) =
        (1 / 2 : ℂ) ^ s *
          ZMod.stdAddChar
            (((a : ZMod N) * y - (((a : ℤ) - (k : ℤ) : ℤ) : ZMod N) * (a : ZMod N))) *
          (ZMod.stdAddChar (-((i : ZMod N) * (y - (((a : ℤ) - (k : ℤ) : ℤ) : ZMod N)))) *
            𝓕 g (i : ZMod N)) := by
    intro i
    set j : ℤ := (i : ℤ) - (a : ℤ)
    have hj_lo : -(a : ℤ) ≤ j := by omega
    have hj_hi : j ≤ (a : ℤ) := by have := i.2; omega
    have hi_eq : intervalEmbed N a i = (j : ZMod N) := rfl
    rw [hi_eq, smul_eq_mul, extremalBasisVec_apply_eq, psiFunc_eq_qPochhammer ha hj_lo hj_hi]
    have hpoch :
        qPochhammer (ZMod.stdAddChar (((a : ℤ) + 1 - j : ℤ) : ZMod N)) (xiRoot N) s =
          𝓕 g (i : ZMod N) := by
      rw [dft_qBinomial_term hsN z (i : ZMod N)]
      congr 1
      simp only [z, ← AddChar.map_add_eq_mul]
      congr 1
      have harg : (2 * (a : ℤ) + 1) - (i : ℤ) = (a : ℤ) + 1 - j := by omega
      have hcast_eq :
          (((2 * (a : ℤ) + 1 - (i : ℤ) : ℤ) : ZMod N)) =
            (((a : ℤ) + 1 - j : ℤ) : ZMod N) := by rw [harg]
      rw [← hcast_eq]
      push_cast
      ring
    rw [hpoch]
    have hchar :
        ZMod.stdAddChar (-((j : ZMod N) * y)) *
          (ZMod.stdAddChar (-((k : ZMod N) * (j : ZMod N))) *
            ZMod.stdAddChar (((a : ℤ) * j : ℤ) : ZMod N)) =
        ZMod.stdAddChar
            (((a : ZMod N) * y - (((a : ℤ) - (k : ℤ) : ℤ) : ZMod N) * (a : ZMod N))) *
          ZMod.stdAddChar (-((i : ZMod N) * (y - (((a : ℤ) - (k : ℤ) : ℤ) : ZMod N)))) := by
      rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
      congr 1
      simp only [j, Int.cast_sub, Int.cast_natCast]
      push_cast
      ring
    calc
      ZMod.stdAddChar (-((j : ZMod N) * y)) *
          (ZMod.stdAddChar (-((k : ZMod N) * (j : ZMod N))) *
            ((1 / 2 : ℂ) ^ s * ZMod.stdAddChar (((a : ℤ) * j : ℤ) : ZMod N) *
              𝓕 g (i : ZMod N)))
        = (1 / 2 : ℂ) ^ s *
            (ZMod.stdAddChar (-((j : ZMod N) * y)) *
              (ZMod.stdAddChar (-((k : ZMod N) * (j : ZMod N))) *
                ZMod.stdAddChar (((a : ℤ) * j : ℤ) : ZMod N))) *
            𝓕 g (i : ZMod N) := by ring
      _ = (1 / 2 : ℂ) ^ s *
            ZMod.stdAddChar
              (((a : ZMod N) * y - (((a : ℤ) - (k : ℤ) : ℤ) : ZMod N) * (a : ZMod N))) *
            (ZMod.stdAddChar (-((i : ZMod N) * (y - (((a : ℤ) - (k : ℤ) : ℤ) : ZMod N)))) *
              𝓕 g (i : ZMod N)) := by
          rw [hchar]
          ring
  rw [Finset.sum_congr rfl fun i _ ↦ hterm_i i, ← Finset.mul_sum]
  have hsum_extend :
      (∑ i : Fin (2 * a + 1),
        ZMod.stdAddChar (-((i : ZMod N) * (y - (((a : ℤ) - (k : ℤ) : ℤ) : ZMod N)))) *
          𝓕 g (i : ZMod N)) =
      ∑ u : ZMod N,
        ZMod.stdAddChar (-(u * (y - (((a : ℤ) - (k : ℤ) : ℤ) : ZMod N)))) * 𝓕 g u := by
    symm
    refine sum_zmod_eq_sum_fin_of_support_subset_range
      (fun (i₁ i₂ : Fin (2 * a + 1)) (h : (i₁ : ZMod N) = (i₂ : ZMod N)) ↦ by
        have h1 := ZMod.val_natCast_of_lt (show (i₁ : ℕ) < N by have := i₁.2; omega)
        have h2 := ZMod.val_natCast_of_lt (show (i₂ : ℕ) < N by have := i₂.2; omega)
        exact Fin.ext (by rw [← h1, ← h2, h]))
      _ fun u hu ↦ ?_
    have hge : 2 * a + 1 ≤ u.val := by
      by_contra hlt
      apply hu
      refine ⟨⟨u.val, by omega⟩, ?_⟩
      simp
    have huN : u.val < N := ZMod.val_lt u
    rw [dft_qBinomial_term hsN z u]
    have hpoch0 : qPochhammer (z * ZMod.stdAddChar (-u)) (xiRoot N) s = 0 := by
      simp only [qPochhammer]
      refine Finset.prod_eq_zero (i := u.val - (2 * a + 1)) (Finset.mem_range.mpr (by omega)) ?_
      have h1 : z * ZMod.stdAddChar (-u) * (xiRoot N) ^ (u.val - (2 * a + 1)) = 1 := by
        simp only [z, xiRoot_eq_stdAddChar_one, ← AddChar.map_nsmul_eq_pow,
          ← AddChar.map_add_eq_mul, nsmul_eq_mul, mul_one]
        have hzero :
            (((2 * (a : ℤ) + 1 : ℤ) : ZMod N)) + -u +
              ((u.val - (2 * a + 1) : ℕ) : ZMod N) = 0 := by
          have hu_eq : (u.val : ZMod N) = u := ZMod.natCast_zmod_val u
          have hsub_cast :
              (((u.val - (2 * a + 1) : ℕ) : ZMod N)) =
                (u.val : ZMod N) - ((2 * a + 1 : ℕ) : ZMod N) := by
            rw [Nat.cast_sub hge]
          rw [hsub_cast, hu_eq]
          push_cast
          ring
        rw [hzero, AddChar.map_zero_eq_one]
      rw [h1, sub_self]
    rw [hpoch0, mul_zero]
  rw [hsum_extend]
  have hdft2 :
      (∑ u : ZMod N,
        ZMod.stdAddChar (-(u * (y - (((a : ℤ) - (k : ℤ) : ℤ) : ZMod N)))) * 𝓕 g u) =
      (N : ℂ) * g ((((a : ℤ) - (k : ℤ) : ℤ) : ZMod N) - y) := by
    have h := congrFun (ZMod.dft_dft g) (y - (((a : ℤ) - (k : ℤ) : ℤ) : ZMod N))
    rw [ZMod.dft_apply] at h
    simp only [smul_eq_mul, neg_sub] at h
    exact h
  rw [hdft2]
  set w : ZMod N := (((a : ℤ) - (k : ℤ) : ℤ) : ZMod N) - y
  simp only [g]
  split_ifs with hw
  · have hz_pow : (-z) ^ w.val =
        (-1 : ℂ) ^ w.val * (xiRoot N) ^ ((2 * a + 1) * w.val) := by
      have hneg : -z = (-1 : ℂ) * z := by ring
      have hz_eq : z = (xiRoot N) ^ (2 * a + 1) := by
        simp only [z, xiRoot_eq_stdAddChar_one, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one]
        push_cast
        rfl
      rw [hneg, mul_pow, hz_eq, ← pow_mul]
    rw [hz_pow, pow_add]
    ring
  · ring

/-- Theorem 3.1 (frequency support): for `2 * a + 1 ≤ N`, the discrete Fourier transform of
`x ↦ ξ^{-k x} ψ_a(x)` has exact support `[-a + r - 1 - k, a - k]` where `r = 4a + 2 - N`. -/
theorem support_dft_extremalBasisVec {N a : ℕ} [NeZero N] (ha : 2 * a + 1 ≤ N) (k : ℕ) :
    Function.support (𝓕 (extremalBasisVec N a k)) =
      {y : ZMod N | ∃ j : ℤ,
        -(a : ℤ) + ((4 * (a : ℤ) + 2 - (N : ℤ)) - 1) - (k : ℤ) ≤ j ∧
          j ≤ (a : ℤ) - (k : ℤ) ∧ (j : ZMod N) = y} := by
  ext y
  rw [Function.mem_support, Set.mem_ofPred_eq, dft_extremalBasisVec_eq ha k y]
  dsimp only
  set s := N - 2 * a - 1
  set w : ZMod N := (((a : ℤ) - (k : ℤ) : ℤ) : ZMod N) - y
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hhalf_ne : (1 / 2 : ℂ) ^ s ≠ 0 := pow_ne_zero _ (by norm_num)
  have hchar_ne :
      ZMod.stdAddChar
        (((a : ZMod N) * y - (((a : ℤ) - (k : ℤ) : ℤ) : ZMod N) * (a : ZMod N))) ≠ 0 := by
    intro h0
    have hnorm := (ZMod.stdAddChar (N := N)).norm_apply
      (((a : ZMod N) * y - (((a : ℤ) - (k : ℤ) : ℤ) : ZMod N) * (a : ZMod N)))
    rw [h0, norm_zero] at hnorm
    exact zero_ne_one hnorm
  have hpre_ne :
      (N : ℂ) * (1 / 2 : ℂ) ^ s *
        ZMod.stdAddChar
          (((a : ZMod N) * y - (((a : ℤ) - (k : ℤ) : ℤ) : ZMod N) * (a : ZMod N))) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hN_ne hhalf_ne) hchar_ne
  constructor
  · intro hne
    have hw : w.val ≤ s := by
      by_contra hgt
      simp [hgt] at hne
    refine ⟨(a : ℤ) - (k : ℤ) - (w.val : ℤ), by omega, by omega, ?_⟩
    push_cast
    rw [ZMod.natCast_zmod_val]
    simp only [w]
    push_cast
    ring
  · rintro ⟨j, hj_lo, hj_hi, rfl⟩
    have hw : w.val ≤ s := by
      set m : ℤ := (a : ℤ) - (k : ℤ) - j
      have hm_nn : 0 ≤ m := by omega
      have hm_le : m ≤ (s : ℤ) := by omega
      have hm_ltN : m.toNat < N := by omega
      have hw_eq : w = (m.toNat : ZMod N) := by
        have hm_coe : ((m.toNat : ℕ) : ℤ) = m := Int.toNat_of_nonneg hm_nn
        have hcast : (((m.toNat : ℕ) : ℤ) : ZMod N) = (m : ZMod N) := by rw [hm_coe]
        rw [Int.cast_natCast] at hcast
        rw [hcast]
        simp only [w, m]
        push_cast
        ring
      rw [hw_eq, ZMod.val_natCast_of_lt hm_ltN]
      omega
    simp only [hw, reduceIte]
    refine mul_ne_zero hpre_ne (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
      (pow_ne_zero _ (Complex.exp_ne_zero _))) ?_)
    simp only [qBinomial, hw, reduceIte]
    refine div_ne_zero ?_ (prod_one_sub_xiRoot_pow_ne_zero (by omega))
    refine Finset.prod_ne_zero_iff.mpr fun i hi ↦ ?_
    have hi' : i < w.val := Finset.mem_range.mp hi
    exact one_sub_xiRoot_pow_ne_zero (by omega) (by omega)

end DftExtremalBasis

/-! ### Extremal Basis of `𝒞_a` and Extremal Support (Theorems 3.1 and 3.3) -/

section BasisAndExtremalSupport

private lemma intCast_ne_of_abs_lt {N : ℕ} {j₁ j₂ : ℤ} (h : |j₁ - j₂| < N)
    (hne : j₁ ≠ j₂) : (j₁ : ZMod N) ≠ (j₂ : ZMod N) := by
  intro hcast
  rw [ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd] at hcast
  have hdiff : ((N : ℤ)) ∣ (j₁ - j₂) := by
    rw [show j₁ - j₂ = -(j₂ - j₁) by ring]
    exact dvd_neg.mpr hcast
  exact hne (sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd hdiff h))

private lemma dft_extremalBasisVec_ne_zero_of_mem {N a k : ℕ} [NeZero N] (ha : 2 * a + 1 ≤ N)
    {j : ℤ} (hj_lo : -(a : ℤ) + ((4 * (a : ℤ) + 2 - (N : ℤ)) - 1) - (k : ℤ) ≤ j)
    (hj_hi : j ≤ (a : ℤ) - (k : ℤ)) :
    𝓕 (extremalBasisVec N a k) (j : ZMod N) ≠ 0 := by
  rw [← Function.mem_support, support_dft_extremalBasisVec ha k]
  exact ⟨j, hj_lo, hj_hi, rfl⟩

private lemma dft_extremalBasisVec_eq_zero_of_not_in_window {N a k : ℕ} [NeZero N]
    (ha : 2 * a + 1 ≤ N) (hk : k < 4 * a + 2 - N) {j₀ : ℤ}
    (hj₀_lo : -(a : ℤ) ≤ j₀) (hj₀_hi : j₀ ≤ (a : ℤ))
    (hout : j₀ < -(a : ℤ) + ((4 * (a : ℤ) + 2 - (N : ℤ)) - 1) - (k : ℤ) ∨
      (a : ℤ) - (k : ℤ) < j₀) :
    𝓕 (extremalBasisVec N a k) (j₀ : ZMod N) = 0 := by
  by_contra hne
  change 𝓕 (extremalBasisVec N a k) (j₀ : ZMod N) ≠ 0 at hne
  rw [← Function.mem_support, support_dft_extremalBasisVec ha k] at hne
  obtain ⟨j, hj_lo, hj_hi, hcast⟩ := hne
  have habs : |j - j₀| < N := abs_lt.mpr ⟨by omega, by omega⟩
  exact intCast_ne_of_abs_lt habs (by omega) hcast

/-- Theorem 3.1 (membership): for `0 ≤ k < 4a + 2 - N`, `x ↦ ξ^{-k x} ψ_a(x)` belongs to
`𝒞_a = L²([-a, a]) ∩ F_N⁻¹(L²([-a, a]))`. -/
theorem extremalBasisVec_mem_restrictedDFTSubspace {N a k : ℕ} [NeZero N] (ha : 2 * a + 1 ≤ N)
    (hr : 0 < 4 * a + 2 - N) (hk : k < 4 * a + 2 - N) :
    extremalBasisVec N a k ∈ restrictedDFTSubspace N a := by
  refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · simp [extremalBasisVec_apply_eq, psiFunc_apply_of_notMem hx]
  · by_contra hne
    change 𝓕 (extremalBasisVec N a k) y ≠ 0 at hne
    rw [← Function.mem_support, support_dft_extremalBasisVec ha k] at hne
    obtain ⟨j, hj_lo, hj_hi, rfl⟩ := hne
    exact hy ⟨j, by omega, by omega, rfl⟩

/-- Theorem 3.1 (linear independence): the `4a + 2 - N` modulated functions
`{x ↦ ξ^{-k x} ψ_a(x) : 0 ≤ k < 4a + 2 - N}` are linearly independent over `ℂ`. -/
theorem extremalBasisVec_linearIndependent {N a : ℕ} [NeZero N] (ha : 2 * a + 1 ≤ N)
    (hr : 0 < 4 * a + 2 - N) :
    LinearIndependent ℂ (fun k : Fin (4 * a + 2 - N) ↦ extremalBasisVec N a k.1) := by
  rw [Fintype.linearIndependent_iff]
  intro c hsum
  have hdft : ∑ k : Fin (4 * a + 2 - N), c k • 𝓕 (extremalBasisVec N a k.1) = 0 := by
    have h0 := congrArg (ZMod.dft (N := N) (E := ℂ)) hsum
    simpa [map_sum, map_smul] using h0
  have hzero : ∀ idx < 4 * a + 2 - N, ∀ (k : Fin (4 * a + 2 - N)), k.1 = idx → c k = 0 := by
    intro idx
    induction idx using Nat.strong_induction_on with
    | ind idx ih =>
      intro hidx k hk_eq
      subst hk_eq
      set y : ZMod N := (((a : ℤ) - (k : ℤ) : ℤ) : ZMod N)
      have heval := congrFun hdft y
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at heval
      rw [Finset.sum_eq_single k] at heval
      · have hne : 𝓕 (extremalBasisVec N a k.1) y ≠ 0 :=
          dft_extremalBasisVec_ne_zero_of_mem ha (by omega) le_rfl
        exact (mul_eq_zero.mp heval).resolve_right hne
      · intro m _ hmk
        rcases lt_trichotomy m.1 k.1 with hlt | heq | hgt
        · rw [ih m.1 hlt (by omega) m rfl, zero_mul]
        · exact absurd (Fin.ext heq) hmk
        · have hm0 : 𝓕 (extremalBasisVec N a m.1) y = 0 :=
            dft_extremalBasisVec_eq_zero_of_not_in_window ha m.2 (by omega) (by omega)
              (Or.inr (by omega))
          rw [hm0, mul_zero]
      · intro hk_not
        exact absurd (Finset.mem_univ k) hk_not
  exact fun k ↦ hzero k.1 k.2 k rfl

/-- Theorem 3.1 / Spectral Theorem (a): the extremal basis
`{x ↦ ξ^{-k x} ψ_a(x) : 0 ≤ k < 4a + 2 - N}` of `𝒞_a`. -/
noncomputable def extremalBasis (N a : ℕ) [NeZero N] (ha : 2 * a + 1 ≤ N)
    (hr : 0 < 4 * a + 2 - N) :
    Module.Basis (Fin (4 * a + 2 - N)) ℂ (restrictedDFTSubspace N a) := by
  have : Nonempty (Fin (4 * a + 2 - N)) := ⟨⟨0, hr⟩⟩
  refine basisOfLinearIndependentOfCardEqFinrank
    (b := fun k : Fin (4 * a + 2 - N) ↦
      ⟨extremalBasisVec N a k.1, extremalBasisVec_mem_restrictedDFTSubspace ha hr k.2⟩)
    ?_
    (by rw [Fintype.card_fin, finrank_restrictedDFTSubspace ha (by omega)])
  rw [Fintype.linearIndependent_iff]
  intro c hsum
  have hcoe : ∑ k : Fin (4 * a + 2 - N), c k • extremalBasisVec N a k.1 = 0 := by
    have h0 := congrArg Subtype.val hsum
    simpa [Submodule.coe_sum, Submodule.coe_smul] using h0
  exact Fintype.linearIndependent_iff.mp (extremalBasisVec_linearIndependent ha hr) c hcoe

@[simp]
theorem extremalBasis_apply {N a : ℕ} [NeZero N] (ha : 2 * a + 1 ≤ N)
    (hr : 0 < 4 * a + 2 - N) (k : Fin (4 * a + 2 - N)) :
    (extremalBasis N a ha hr k : ZMod N → ℂ) = extremalBasisVec N a k.1 := by
  simp [extremalBasis, coe_basisOfLinearIndependentOfCardEqFinrank]

/-- Theorem 3.3: every element `x ↦ ξ^{-k x} ψ_a(x)` (`0 ≤ k < 4a + 2 - N`) of the extremal basis
of `𝒞_a` is a function of extremal support on `ZMod N`. -/
theorem extremalBasisVec_hasExtremalSupport {N a : ℕ} [NeZero N] (ha : 2 * a + 1 ≤ N)
    (hr : 0 < 4 * a + 2 - N) (k₀ : Fin (4 * a + 2 - N)) :
    hasExtremalSupport N (extremalBasisVec N a k₀.1) := by
  intro g hg_supp hg_dft_supp
  have hf_mem := extremalBasisVec_mem_restrictedDFTSubspace ha hr k₀.2
  have hg_mem : g ∈ restrictedDFTSubspace N a := by
    refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
    · by_contra hgx
      have hfx : extremalBasisVec N a k₀.1 x ≠ 0 := hg_supp hgx
      exact hfx (hf_mem.1 x hx)
    · by_contra hgy
      have hfy : 𝓕 (extremalBasisVec N a k₀.1) y ≠ 0 := hg_dft_supp hgy
      exact hfy (hf_mem.2 y hy)
  let c : Fin (4 * a + 2 - N) → ℂ := fun k ↦ (extremalBasis N a ha hr).repr ⟨g, hg_mem⟩ k
  have hg_repr : g = ∑ k : Fin (4 * a + 2 - N), c k • extremalBasisVec N a k.1 := by
    have hsum := (extremalBasis N a ha hr).sum_repr ⟨g, hg_mem⟩
    have hcoe : (⟨g, hg_mem⟩ : restrictedDFTSubspace N a).1 =
        (∑ k : Fin (4 * a + 2 - N),
          (extremalBasis N a ha hr).repr ⟨g, hg_mem⟩ k • extremalBasis N a ha hr k).1 :=
      congrArg Subtype.val hsum.symm
    rw [Submodule.coe_sum] at hcoe
    refine hcoe.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
    rw [Submodule.coe_smul, extremalBasis_apply]
  have hdft_repr :
      𝓕 g = ∑ k : Fin (4 * a + 2 - N), c k • 𝓕 (extremalBasisVec N a k.1) := by
    rw [hg_repr, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ map_smul _ _ _
  have hc_lt : ∀ idx < k₀.1, ∀ (k : Fin (4 * a + 2 - N)), k.1 = idx → c k = 0 := by
    intro idx
    induction idx using Nat.strong_induction_on with
    | ind idx ih =>
      intro hidx k hk_eq
      subst hk_eq
      set y : ZMod N := (((a : ℤ) - (k : ℤ) : ℤ) : ZMod N)
      have hgy : 𝓕 g y = 0 := by
        by_contra hne
        have hfy : 𝓕 (extremalBasisVec N a k₀.1) y ≠ 0 := hg_dft_supp hne
        exact hfy (dft_extremalBasisVec_eq_zero_of_not_in_window ha k₀.2 (by omega) (by omega)
          (Or.inr (by omega)))
      have heval := congrFun hdft_repr y
      rw [hgy] at heval
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at heval
      rw [Finset.sum_eq_single k] at heval
      · have hne : 𝓕 (extremalBasisVec N a k.1) y ≠ 0 :=
          dft_extremalBasisVec_ne_zero_of_mem ha (by omega) le_rfl
        exact (mul_eq_zero.mp heval.symm).resolve_right hne
      · intro m _ hmk
        rcases lt_trichotomy m.1 k.1 with hlt | heq | hgt
        · rw [ih m.1 hlt (by omega) m rfl, zero_mul]
        · exact absurd (Fin.ext heq) hmk
        · have hm0 : 𝓕 (extremalBasisVec N a m.1) y = 0 :=
            dft_extremalBasisVec_eq_zero_of_not_in_window ha m.2 (by omega) (by omega)
              (Or.inr (by omega))
          rw [hm0, mul_zero]
      · intro hk_not
        exact absurd (Finset.mem_univ k) hk_not
  have hc_gt :
      ∀ dist : ℕ, ∀ (k : Fin (4 * a + 2 - N)),
        k₀.1 < k.1 → (4 * a + 2 - N) - 1 - k.1 = dist → c k = 0 := by
    intro dist
    induction dist using Nat.strong_induction_on with
    | ind dist ih =>
      intro k hk_gt hdist
      set y : ZMod N := ((-(a : ℤ) + (((4 * a + 2 - N : ℕ) : ℤ) - 1) - (k : ℤ) : ℤ) : ZMod N)
      have hgy : 𝓕 g y = 0 := by
        by_contra hne
        have hfy : 𝓕 (extremalBasisVec N a k₀.1) y ≠ 0 := hg_dft_supp hne
        exact hfy (dft_extremalBasisVec_eq_zero_of_not_in_window ha k₀.2 (by omega) (by omega)
          (Or.inl (by omega)))
      have heval := congrFun hdft_repr y
      rw [hgy] at heval
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at heval
      rw [Finset.sum_eq_single k] at heval
      · have hne : 𝓕 (extremalBasisVec N a k.1) y ≠ 0 :=
          dft_extremalBasisVec_ne_zero_of_mem ha (by omega) (by omega)
        exact (mul_eq_zero.mp heval.symm).resolve_right hne
      · intro m _ hmk
        rcases lt_trichotomy m.1 k.1 with hlt | heq | hgt
        · have hm0 : 𝓕 (extremalBasisVec N a m.1) y = 0 :=
            dft_extremalBasisVec_eq_zero_of_not_in_window ha m.2 (by omega) (by omega)
              (Or.inl (by omega))
          rw [hm0, mul_zero]
        · exact absurd (Fin.ext heq) hmk
        · rw [ih ((4 * a + 2 - N) - 1 - m.1) (by omega) m (by omega) rfl, zero_mul]
      · intro hk_not
        exact absurd (Finset.mem_univ k) hk_not
  refine ⟨c k₀, ?_⟩
  rw [hg_repr, Finset.sum_eq_single k₀]
  · intro k _ hkk₀
    rcases lt_trichotomy k.1 k₀.1 with hlt | heq | hgt
    · rw [hc_lt k.1 hlt k rfl, zero_smul]
    · exact absurd (Fin.ext heq) hkk₀
    · rw [hc_gt ((4 * a + 2 - N) - 1 - k.1) k hgt rfl, zero_smul]
  · intro hk₀_not
    exact absurd (Finset.mem_univ k₀) hk₀_not

end BasisAndExtremalSupport

end Papers.arxiv_2407_20379
