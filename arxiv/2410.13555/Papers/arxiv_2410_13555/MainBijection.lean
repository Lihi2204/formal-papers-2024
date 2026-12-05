module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nasser Abdo Saeed Bulkhali, Gedela Kavya
   Keerthana, Ranganatha Dasappa, "On a product of three theta functions and the number of
   representations of integers as mixed ternary sums involving squares, triangular, pentagonal
   and octagonal numbers", arXiv:2410.13555v1, https://arxiv.org/abs/2410.13555, DOI:
   https://doi.org/10.1016/j.jmaa.2025.129676. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Int.Interval
public import Papers.arxiv_2410_13555.ThetaIdentities

/-!
# Summation Bijection and Quadratic Factorization Helpers for Theorem 1.1

Arithmetic parity lemmas, absolute summability for bilateral quadratic-exponent theta series,
triple-sum factorization, and the explicit index bijection `mainEquiv` underlying the proof of
Theorem 1.1.

## Main declarations

* `Papers.arxiv_2410_13555.mainEquiv`: bijection partitioning $\mathbb{Z}^3$ into three pieces
  indexed by $\alpha$.
* `Papers.arxiv_2410_13555.quad_triple_factor`: factors a triple sum over $\mathbb{Z}^3$ into a
  product of three `ramanujanFδ` factors.
* `Papers.arxiv_2410_13555.sum_three_tsum_split`, `Papers.arxiv_2410_13555.tsum_icc_prod`:
  sum-splitting and finite-sum interchange lemmas.

## Source correspondence

* `pro-3theta-repers.tex` (`arXiv:2410.13555v1`): Section 3
  change-of-variables bijection and triple-sum factorization (lines 394–560).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2410_13555

open QAnalogue

/-- For `Nat.gcd (2 * k) (k - r) = 1`, `k - r` is odd. -/
theorem odd_sub_of_gcd_two_mul {k r : ℕ} (hgcd : Nat.gcd (2 * k) (k - r) = 1) :
    (k - r) % 2 = 1 := by
  by_contra h
  have hd : 2 ∣ (k - r) := by omega
  have hdv : 2 ∣ Nat.gcd (2 * k) (k - r) := Nat.dvd_gcd (dvd_mul_right 2 k) hd
  rw [hgcd] at hdv
  omega

/-- From odd `k - r` and `2 * S₁ = r * (k - r) * S₃`, deduce `2 ∣ r * S₃`. -/
theorem two_dvd_r_mul_S3 {k r : ℕ} {S₁ S₃ : ℤ} (hkr_odd : ((k : ℤ) - r) % 2 = 1)
    (h2S1 : 2 * S₁ = (r : ℤ) * ((k : ℤ) - r) * S₃) :
    (2 : ℤ) ∣ (r : ℤ) * S₃ := by
  have hmod : (((r : ℤ) * S₃) * ((k : ℤ) - r)) % 2 = 0 := by
    rw [show (r : ℤ) * S₃ * ((k : ℤ) - r) = (r : ℤ) * ((k : ℤ) - r) * S₃ by ring, ← h2S1]
    omega
  rw [Int.mul_emod, hkr_odd, mul_one, Int.emod_emod] at hmod
  exact Int.dvd_of_emod_eq_zero hmod

/-- Parity lemma: if `S % 2 = D % 2`, then `(S * x ^ 2 + D * x) % 2 = 0`. -/
theorem even_quad_of_parity {S D x : ℤ} (hSD : S % 2 = D % 2) :
    (S * x ^ 2 + D * x) % 2 = 0 := by
  obtain ⟨a, ha⟩ := Int.dvd_of_emod_eq_zero (show (S - D) % 2 = 0 by omega)
  have hS : S = D + 2 * a := by omega
  obtain ⟨b, hb⟩ := (Int.even_mul_succ_self x).two_dvd
  have h1 : x * (x + 1) = 2 * b := hb
  have h2 : S * x ^ 2 + D * x = 2 * (D * b + a * x ^ 2) := by
    rw [hS]; linear_combination D * h1
  rw [h2]; omega

private lemma neg_one_zpow_add_two_mul (a b : ℤ) :
    (-1 : ℂ) ^ (a + 2 * b) = (-1 : ℂ) ^ a := by
  rw [zpow_add₀ (by norm_num), zpow_mul, zpow_two, neg_mul_neg, one_mul, one_zpow, mul_one]

/-- Parity congruence for integer powers of `-1` in `ℂ`. -/
theorem neg_one_zpow_congr {a b : ℤ} (hab : (a - b) % 2 = 0) :
    (-1 : ℂ) ^ a = (-1 : ℂ) ^ b := by
  obtain ⟨t, ht⟩ := Int.dvd_of_emod_eq_zero hab
  have ha : a = b + 2 * t := by omega
  rw [ha, neg_one_zpow_add_two_mul]

/-- Conversion between `f(ε a, ε b)` for `ε ∈ {1, -1}` and `f_δ(a, b)` with `δ = (1 - ε)/2`. -/
theorem ramanujanF_eps_eq_delta {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (a b : ℂ) :
    ramanujanF ((ε : ℂ) * a) ((ε : ℂ) * b) = ramanujanFδ ((1 - ε) / 2) a b := by
  rcases hε with rfl | rfl
  · simp
  · simp

/-- Quadratic-exponent bilateral series representation for `ramanujanFδ δ (q ^ A) (q ^ B)`. -/
theorem ramanujanFδ_eq_tsum_quad {δ : ℤ} {A B : ℤ} {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    (hAB : 0 < A + B) :
    ramanujanFδ δ (q ^ A) (q ^ B) =
      ∑' n : ℤ, (-1 : ℂ) ^ (δ * n) * q ^ (((A + B) * n ^ 2 + (A - B) * n) / 2) := by
  rw [ramanujanFδ_eq_tsum (norm_zpow_mul_zpow_lt_one hq0 hq1 hAB)]
  refine tsum_congr fun n ↦ ?_
  rw [jacobiTerm_zpow_quad hq0 A B n]

/-- Absolute summability of the quadratic-exponent bilateral series for `ramanujanFδ`. -/
theorem summable_norm_delta_quad {δ : ℤ} {A B : ℤ} {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    (hAB : 0 < A + B) :
    Summable fun n : ℤ ↦
      ‖(-1 : ℂ) ^ (δ * n) * q ^ (((A + B) * n ^ 2 + (A - B) * n) / 2)‖ := by
  refine (summable_norm_jacobiTerm (norm_zpow_mul_zpow_lt_one hq0 hq1 hAB)).congr fun n ↦ ?_
  rw [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, jacobiTerm_zpow_quad hq0 A B n]

private lemma int_ediv_unique_mul_add {k x q₁ r₁ : ℤ} (hk : 0 < k) (hr0 : 0 ≤ r₁) (hrk : r₁ < k)
    (hx : x = k * q₁ + r₁) : x / k = q₁ ∧ x % k = r₁ := by
  subst hx
  have hq : (k * q₁ + r₁) / k = q₁ := by
    rw [add_comm, Int.add_mul_ediv_left r₁ q₁ hk.ne', Int.ediv_eq_zero_of_lt hr0 hrk, zero_add]
  have hr : (k * q₁ + r₁) % k = r₁ := by
    rw [add_comm, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hr0 hrk]
  exact ⟨hq, hr⟩

/-- Exact index bijection partitioning $\mathbb{Z}^3$ into the three index pieces of Theorem 1.1.
-/
noncomputable def mainEquiv (k r : ℕ) (hk : 0 < k) (hkr_odd : ((k : ℤ) - r) % 2 = 1) :
    ((Finset.Icc ((2 - (k : ℤ)) / 2) ((k : ℤ) / 2) × ℤ × ℤ × ℤ) ⊕
     (Finset.Icc (1 : ℤ) (((k : ℤ) + 1) / 2) × ℤ × ℤ × ℤ)) ⊕
     (Finset.Icc (1 : ℤ) ((k : ℤ) / 2) × ℤ × ℤ × ℤ) ≃ ℤ × ℤ × ℤ :=
  let lo : ℤ := (2 - (k : ℤ)) / 2
  let d₂ : ℤ := (-(k : ℤ) + r - 1) / 2
  have hk0 : (0 : ℤ) < k := by omega
  have hlo : lo + k - 1 = (k : ℤ) / 2 := by dsimp [lo]; omega
  have hd₂ : 2 * d₂ = -(k : ℤ) + r - 1 := by dsimp [d₂]; omega
  { toFun := fun s ↦ match s with
      | .inl (.inl (α, L, M, N)) =>
          (L + M + N, L - M + N, (r : ℤ) * L - ((k : ℤ) - r) * N + α.1)
      | .inl (.inr (α, L, M, N)) =>
          (L + M + N + 1, L - M + N, (r : ℤ) * L - ((k : ℤ) - r) * N + (d₂ + α.1))
      | .inr (α, L, M, N) =>
          (L + M + N, L - M + N - 1, (r : ℤ) * L - ((k : ℤ) - r) * N - d₂ - α.1)
    invFun := fun p ↦
      let l := p.1
      let m := p.2.1
      let n := p.2.2
      if (l - m) % 2 = 0 then
        let M := (l - m) / 2
        let s := (l + m) / 2
        let x := ((k : ℤ) - r) * s + n
        let L := (x - lo) / k
        let α := lo + (x - lo) % k
        have hα : α ∈ Finset.Icc ((2 - (k : ℤ)) / 2) ((k : ℤ) / 2) := by
          have hr1 := Int.emod_nonneg (x - lo) hk0.ne'
          have hr2 := Int.emod_lt_of_pos (x - lo) hk0
          rw [Finset.mem_Icc]
          exact ⟨by omega, by omega⟩
        .inl (.inl (⟨α, hα⟩, L, M, s - L))
      else
        let M := (l - m - 1) / 2
        let s := (l + m - 1) / 2
        let x' := ((k : ℤ) - r) * s + n - d₂ - 1
        let q' := x' / k
        let rem := x' % k
        if hrem : rem < ((k : ℤ) + 1) / 2 then
          have hα : rem + 1 ∈ Finset.Icc (1 : ℤ) (((k : ℤ) + 1) / 2) := by
            have hr1 := Int.emod_nonneg x' hk0.ne'
            rw [Finset.mem_Icc]
            exact ⟨by omega, by omega⟩
          .inl (.inr (⟨rem + 1, hα⟩, q', M, s - q'))
        else
          have hα : (k : ℤ) - rem ∈ Finset.Icc (1 : ℤ) ((k : ℤ) / 2) := by
            have hr2 := Int.emod_lt_of_pos x' hk0
            rw [Finset.mem_Icc]
            exact ⟨by omega, by omega⟩
          .inr (⟨(k : ℤ) - rem, hα⟩, q' + 1, M, s - q')
    left_inv := by
      rintro (⟨⟨⟨α, hα⟩, L, M, N⟩ | ⟨⟨α, hα⟩, L, M, N⟩⟩ | ⟨⟨α, hα⟩, L, M, N⟩)
      · rw [Finset.mem_Icc] at hα
        dsimp only
        have hev : (L + M + N - (L - M + N)) % 2 = 0 := by omega
        have hs : (L + M + N + (L - M + N)) / 2 = L + N := by omega
        have hm : (L + M + N - (L - M + N)) / 2 = M := by omega
        rw [ite_eq_left_iff.mpr fun h' ↦ absurd hev h']
        have hx : ((k : ℤ) - r) * ((L + M + N + (L - M + N)) / 2) +
            ((r : ℤ) * L - ((k : ℤ) - r) * N + α) - lo = (k : ℤ) * L + (α - lo) := by
          rw [hs]; ring
        have hdq := int_ediv_unique_mul_add hk0 (by omega : 0 ≤ α - lo) (by omega : α - lo < k) hx
        refine congrArg (Sum.inl ∘ Sum.inl) ?_
        refine Prod.ext (Subtype.ext ?_) (Prod.ext ?_ (Prod.ext ?_ ?_))
        · dsimp only; rw [hdq.2]; omega
        · dsimp only; exact hdq.1
        · dsimp only; exact hm
        · dsimp only; rw [hdq.1, hs]; ring
      · rw [Finset.mem_Icc] at hα
        dsimp only
        have hodd : (L + M + N + 1 - (L - M + N)) % 2 ≠ 0 := by omega
        have hs : (L + M + N + 1 + (L - M + N) - 1) / 2 = L + N := by omega
        have hm : (L + M + N + 1 - (L - M + N) - 1) / 2 = M := by omega
        rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' hodd]
        have hx : ((k : ℤ) - r) * ((L + M + N + 1 + (L - M + N) - 1) / 2) +
            ((r : ℤ) * L - ((k : ℤ) - r) * N + (d₂ + α)) - d₂ - 1 =
            (k : ℤ) * L + (α - 1) := by
          rw [hs]; ring
        have hdq := int_ediv_unique_mul_add hk0 (by omega : 0 ≤ α - 1) (by omega : α - 1 < k) hx
        have hrem : ((((k : ℤ) - r) * ((L + M + N + 1 + (L - M + N) - 1) / 2) +
            ((r : ℤ) * L - ((k : ℤ) - r) * N + (d₂ + α)) - d₂ - 1) % k) <
            ((k : ℤ) + 1) / 2 := by
          rw [hdq.2]; omega
        split_ifs
        refine congrArg (Sum.inl ∘ Sum.inr) ?_
        refine Prod.ext (Subtype.ext ?_) (Prod.ext ?_ (Prod.ext ?_ ?_))
        · dsimp only; rw [hdq.2]; omega
        · dsimp only; exact hdq.1
        · dsimp only; exact hm
        · dsimp only; rw [hdq.1, hs]; ring
      · rw [Finset.mem_Icc] at hα
        dsimp only
        have hodd : (L + M + N - (L - M + N - 1)) % 2 ≠ 0 := by omega
        have hs : (L + M + N + (L - M + N - 1) - 1) / 2 = L + N - 1 := by omega
        have hm : (L + M + N - (L - M + N - 1) - 1) / 2 = M := by omega
        rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' hodd]
        have hx : ((k : ℤ) - r) * ((L + M + N + (L - M + N - 1) - 1) / 2) +
            ((r : ℤ) * L - ((k : ℤ) - r) * N - d₂ - α) - d₂ - 1 =
            (k : ℤ) * (L - 1) + ((k : ℤ) - α) := by
          rw [hs]; linear_combination -hd₂
        have hdq := int_ediv_unique_mul_add hk0
          (by omega : 0 ≤ (k : ℤ) - α) (by omega : (k : ℤ) - α < k) hx
        have hnrem : ¬ ((((k : ℤ) - r) * ((L + M + N + (L - M + N - 1) - 1) / 2) +
            ((r : ℤ) * L - ((k : ℤ) - r) * N - d₂ - α) - d₂ - 1) % k) <
            ((k : ℤ) + 1) / 2 := by
          rw [hdq.2]; omega
        split_ifs
        refine congrArg Sum.inr ?_
        refine Prod.ext (Subtype.ext ?_) (Prod.ext ?_ (Prod.ext ?_ ?_))
        · dsimp only; rw [hdq.2]; omega
        · dsimp only; rw [hdq.1]; ring
        · dsimp only; exact hm
        · dsimp only; rw [hdq.1, hs]; ring
    right_inv := by
      rintro ⟨l, m, n⟩
      dsimp only
      by_cases hev : (l - m) % 2 = 0
      · rw [ite_eq_left_iff.mpr fun h' ↦ absurd hev h']
        dsimp only
        have h1 : (l - m) / 2 * 2 = l - m := by omega
        have h2 : (l + m) / 2 * 2 = l + m := by omega
        set x := ((k : ℤ) - r) * ((l + m) / 2) + n
        have hdiv := Int.mul_ediv_add_emod (x - lo) k
        ext <;> dsimp only
        · omega
        · omega
        · linear_combination hdiv
      · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' hev]
        set s := (l + m - 1) / 2
        set x' := ((k : ℤ) - r) * s + n - d₂ - 1
        have hdiv := Int.mul_ediv_add_emod x' k
        split_ifs
        · dsimp only
          ext <;> dsimp only
          · omega
          · omega
          · linear_combination hdiv
        · dsimp only
          ext <;> dsimp only
          · omega
          · omega
          · linear_combination hdiv - hd₂ }

/-- Evaluation of `mainEquiv` on the first piece `.inl (.inl _)`. -/
theorem mainEquiv_inl_inl {k r : ℕ} (hk : 0 < k) (hkr_odd : ((k : ℤ) - r) % 2 = 1)
    (α : Finset.Icc ((2 - (k : ℤ)) / 2) ((k : ℤ) / 2)) (p : ℤ × ℤ × ℤ) :
    mainEquiv k r hk hkr_odd (.inl (.inl (α, p))) =
      (p.1 + p.2.1 + p.2.2, p.1 - p.2.1 + p.2.2, (r : ℤ) * p.1 - ((k : ℤ) - r) * p.2.2 + α.1) :=
  rfl

/-- Evaluation of `mainEquiv` on the second piece `.inl (.inr _)`. -/
theorem mainEquiv_inl_inr {k r : ℕ} (hk : 0 < k) (hkr_odd : ((k : ℤ) - r) % 2 = 1)
    (α : Finset.Icc (1 : ℤ) (((k : ℤ) + 1) / 2)) (p : ℤ × ℤ × ℤ) :
    mainEquiv k r hk hkr_odd (.inl (.inr (α, p))) =
      (p.1 + p.2.1 + p.2.2 + 1, p.1 - p.2.1 + p.2.2,
        (r : ℤ) * p.1 - ((k : ℤ) - r) * p.2.2 + ((-(k : ℤ) + r - 1) / 2 + α.1)) :=
  rfl

/-- Evaluation of `mainEquiv` on the third piece `.inr _`. -/
theorem mainEquiv_inr {k r : ℕ} (hk : 0 < k) (hkr_odd : ((k : ℤ) - r) % 2 = 1)
    (α : Finset.Icc (1 : ℤ) ((k : ℤ) / 2)) (p : ℤ × ℤ × ℤ) :
    mainEquiv k r hk hkr_odd (.inr (α, p)) =
      (p.1 + p.2.1 + p.2.2, p.1 - p.2.1 + p.2.2 - 1,
        (r : ℤ) * p.1 - ((k : ℤ) - r) * p.2.2 - (-(k : ℤ) + r - 1) / 2 - α.1) :=
  rfl

/-- Split a `tsum` over a three-way disjoint union `(A ⊕ B) ⊕ C`. -/
theorem sum_three_tsum_split {A B C : Type*} {f : (A ⊕ B) ⊕ C → ℂ} (hs : Summable f) :
    ∑' x, f x = (∑' a, f (.inl (.inl a))) + (∑' b, f (.inl (.inr b))) + (∑' c, f (.inr c)) := by
  have hs12 : Summable (f ∘ Sum.inl) := hs.comp_injective Sum.inl_injective
  have hs3 : Summable (f ∘ Sum.inr) := hs.comp_injective Sum.inr_injective
  have hs1 : Summable ((f ∘ Sum.inl) ∘ Sum.inl) := hs12.comp_injective Sum.inl_injective
  have hs2 : Summable ((f ∘ Sum.inl) ∘ Sum.inr) := hs12.comp_injective Sum.inr_injective
  have h12 : (∑' x, (f ∘ Sum.inl) x) =
      (∑' a, (f ∘ Sum.inl) (.inl a)) + ∑' b, (f ∘ Sum.inl) (.inr b) := hs1.tsum_sum hs2
  have h123 : (∑' x, f x) = (∑' x, f (.inl x)) + ∑' c, f (.inr c) := hs12.tsum_sum hs3
  exact h123.trans (congrArg (· + ∑' c, f (.inr c)) h12)

/-- Interchange a `tsum` over `s × (ℤ × ℤ × ℤ)` into a finite `Finset` sum of `tsum`s. -/
theorem tsum_icc_prod {s : Finset ℤ} (g : ℤ → ℤ × ℤ × ℤ → ℂ)
    (hs : Summable fun x : s × ℤ × ℤ × ℤ ↦ g x.1.1 x.2) :
    ∑' x : s × ℤ × ℤ × ℤ, g x.1.1 x.2 =
      ∑ α ∈ s, ∑' p : ℤ × ℤ × ℤ, g α p := by
  rw [hs.tsum_prod, tsum_fintype, ← Finset.sum_attach s (fun α ↦ ∑' p : ℤ × ℤ × ℤ, g α p)]
  rfl

/-- Factor a triple `tsum` over `ℤ × ℤ × ℤ` into a product of three single `tsum`s. -/
theorem triple_tsum_factor {q1 q2 q3 : ℤ → ℂ}
    (hs1 : Summable fun m ↦ ‖q1 m‖) (hs2 : Summable fun l ↦ ‖q2 l‖)
    (hs3 : Summable fun n ↦ ‖q3 n‖) :
    (∑' p : ℤ × ℤ × ℤ, q1 p.2.1 * q2 p.1 * q3 p.2.2) =
      (∑' m : ℤ, q1 m) * (∑' l : ℤ, q2 l) * (∑' n : ℤ, q3 n) := by
  have hs12 : Summable fun r : ℤ × ℤ ↦ ‖q1 r.2 * q2 r.1‖ :=
    (hs2.mul_norm hs1).congr fun r ↦ by simp only [norm_mul, mul_comm]
  have hp12 : (∑' m : ℤ, q1 m) * (∑' l : ℤ, q2 l) = ∑' r : ℤ × ℤ, q1 r.2 * q2 r.1 := by
    rw [mul_comm, tsum_mul_tsum_of_summable_norm hs2 hs1]
    exact tsum_congr fun r ↦ mul_comm _ _
  rw [hp12, tsum_mul_tsum_of_summable_norm hs12 hs3]
  let e : ℤ × ℤ × ℤ ≃ (ℤ × ℤ) × ℤ :=
    { toFun := fun p ↦ ((p.1, p.2.1), p.2.2)
      invFun := fun r ↦ (r.1.1, r.1.2, r.2)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact (e.tsum_eq fun r : (ℤ × ℤ) × ℤ ↦ q1 r.1.2 * q2 r.1.1 * q3 r.2)

/-- Factor a quadratic-exponent triple series over `ℤ × ℤ × ℤ` into a product of `ramanujanFδ`
functions. -/
theorem quad_triple_factor {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    (c : ℂ) (dM dL dN sM lM sL lL sN lN : ℤ)
    (hsM : 0 < sM) (hM1 : (sM + lM) % 2 = 0) (hM2 : (sM - lM) % 2 = 0)
    (hsL : 0 < sL) (hL1 : (sL + lL) % 2 = 0) (hL2 : (sL - lL) % 2 = 0)
    (hsN : 0 < sN) (hN1 : (sN + lN) % 2 = 0) (hN2 : (sN - lN) % 2 = 0) :
    (∑' p : ℤ × ℤ × ℤ, c *
      (((-1 : ℂ) ^ (dM * p.2.1) * q ^ ((sM * p.2.1 ^ 2 + lM * p.2.1) / 2)) *
       ((-1 : ℂ) ^ (dL * p.1) * q ^ ((sL * p.1 ^ 2 + lL * p.1) / 2)) *
       ((-1 : ℂ) ^ (dN * p.2.2) * q ^ ((sN * p.2.2 ^ 2 + lN * p.2.2) / 2)))) =
      c * ramanujanFδ dM (q ^ ((sM + lM) / 2)) (q ^ ((sM - lM) / 2)) *
        ramanujanFδ dL (q ^ ((sL + lL) / 2)) (q ^ ((sL - lL) / 2)) *
        ramanujanFδ dN (q ^ ((sN + lN) / 2)) (q ^ ((sN - lN) / 2)) := by
  have hMsum : (sM + lM) / 2 + (sM - lM) / 2 = sM := by omega
  have hMdif : (sM + lM) / 2 - (sM - lM) / 2 = lM := by omega
  have hLsum : (sL + lL) / 2 + (sL - lL) / 2 = sL := by omega
  have hLdif : (sL + lL) / 2 - (sL - lL) / 2 = lL := by omega
  have hNsum : (sN + lN) / 2 + (sN - lN) / 2 = sN := by omega
  have hNdif : (sN + lN) / 2 - (sN - lN) / 2 = lN := by omega
  rw [ramanujanFδ_eq_tsum_quad hq0 hq1 (hMsum.symm ▸ hsM),
    ramanujanFδ_eq_tsum_quad hq0 hq1 (hLsum.symm ▸ hsL),
    ramanujanFδ_eq_tsum_quad hq0 hq1 (hNsum.symm ▸ hsN)]
  simp only [hMsum, hMdif, hLsum, hLdif, hNsum, hNdif]
  have hsM' := summable_norm_delta_quad (δ := dM) hq0 hq1 (hMsum.symm ▸ hsM)
  have hsL' := summable_norm_delta_quad (δ := dL) hq0 hq1 (hLsum.symm ▸ hsL)
  have hsN' := summable_norm_delta_quad (δ := dN) hq0 hq1 (hNsum.symm ▸ hsN)
  simp only [hMsum, hMdif, hLsum, hLdif, hNsum, hNdif] at hsM' hsL' hsN'
  rw [tsum_mul_left, triple_tsum_factor hsM' hsL' hsN']
  ring

/-- Parity of `S₃ * (k ∓ 2*α) ∓ D₃` used in the first piece of `mainThm3`. -/
theorem two_dvd_s3_k_shift {k r : ℕ} {S₁ S₃ D₃ : ℤ}
    (hkr_odd : ((k : ℤ) - r) % 2 = 1) (h2S1 : 2 * S₁ = (r : ℤ) * ((k : ℤ) - r) * S₃)
    (hSD3 : S₃ % 2 = D₃ % 2) (α : ℤ) :
    (2 : ℤ) ∣ (S₃ * ((k : ℤ) - 2 * α) - D₃) ∧ (2 : ℤ) ∣ (S₃ * ((k : ℤ) + 2 * α) + D₃) := by
  have hrS3 := two_dvd_r_mul_S3 hkr_odd h2S1
  by_cases hk2 : (k : ℤ) % 2 = 0
  · have hr_odd : (r : ℤ) % 2 = 1 := by omega
    have hS3_2 : S₃ % 2 = 0 := by
      obtain ⟨t, ht⟩ := hrS3
      have hm : ((r : ℤ) * S₃) % 2 = 0 := by omega
      rw [Int.mul_emod, hr_odd, one_mul, Int.emod_emod] at hm
      exact hm
    have hD3_2 : D₃ % 2 = 0 := by omega
    obtain ⟨a, ha⟩ := Int.dvd_of_emod_eq_zero hS3_2
    obtain ⟨b, hb⟩ := Int.dvd_of_emod_eq_zero hD3_2
    exact ⟨⟨a * ((k : ℤ) - 2 * α) - b, by rw [ha, hb]; ring⟩,
      ⟨a * ((k : ℤ) + 2 * α) + b, by rw [ha, hb]; ring⟩⟩
  · have hk1 : (k : ℤ) % 2 = 1 := by omega
    obtain ⟨k', hk'⟩ : ∃ k' : ℤ, (k : ℤ) = 2 * k' + 1 := ⟨(k : ℤ) / 2, by omega⟩
    obtain ⟨d, hd⟩ := Int.dvd_of_emod_eq_zero (show (S₃ - D₃) % 2 = 0 by omega)
    have hS_eq : S₃ = D₃ + 2 * d := by omega
    exact ⟨⟨D₃ * (k' - α) + d * (2 * k' + 1 - 2 * α), by rw [hk', hS_eq]; ring⟩,
      ⟨D₃ * (k' + 1 + α) + d * (2 * k' + 1 + 2 * α), by rw [hk', hS_eq]; ring⟩⟩

/-- Parity of `S₃ * (2*u - 1) ± D₃` and `S₃ * (2*u + 1) ∓ D₃` for `S₃ ≡ D₃ (mod 2)`. -/
theorem two_dvd_s3_odd_shift {S₃ D₃ : ℤ} (hSD3 : S₃ % 2 = D₃ % 2) (u : ℤ) :
    (2 : ℤ) ∣ (S₃ * (2 * u - 1) + D₃) ∧
      (2 : ℤ) ∣ (S₃ * (2 * u + 1) - D₃) ∧
      (2 : ℤ) ∣ (S₃ * (2 * u - 1) - D₃) ∧
      (2 : ℤ) ∣ (S₃ * (2 * u + 1) + D₃) := by
  obtain ⟨d, hd⟩ := Int.dvd_of_emod_eq_zero (show (S₃ - D₃) % 2 = 0 by omega)
  have hS_eq : S₃ = D₃ + 2 * d := by omega
  refine ⟨⟨D₃ * u + d * (2 * u - 1), by rw [hS_eq]; ring⟩,
    ⟨D₃ * u + d * (2 * u + 1), by rw [hS_eq]; ring⟩,
    ⟨D₃ * (u - 1) + d * (2 * u - 1), by rw [hS_eq]; ring⟩,
    ⟨D₃ * (u + 1) + d * (2 * u + 1), by rw [hS_eq]; ring⟩⟩

end Papers.arxiv_2410_13555
