module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George E. Andrews, Mohamed El Bachraoui,
   "Legendre theorems for certain overpartitions and overpartition pairs", arXiv:2412.11508,
   https://arxiv.org/abs/2412.11508. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_11508.TheoremsA
public import Papers.arxiv_2412_11508.TheoremC
public import Papers.arxiv_2412_11508.TheoremD

import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Section 9 Corollaries, Integer Evaluation of `B'`, and Subclass Equinumerosities

Formalization of `B'_eq`, the elementary characterization of sums of two triangular numbers via
sums of two squares (`8n + 2 = x^2 + y^2`), Corollaries 1–4, the resulting overpartition-pair
subclass
equinumerosities (`A₀ = A₁`, `A₂ = A₃`, `B₀ = B₁`, `C₀ = C₁`, `D₀ = D₁`), and concrete
non-vacuity witnesses from Section 9 of George E. Andrews and Mohamed El Bachraoui, *"Legendre
theorems for certain overpartitions and overpartition pairs"* (`arXiv:2412.11508v1`), under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2412_11508.B'_eq`: closed-form finite integer evaluation of `B'(n)` deduced
  analytically from Theorem 4.
- `Papers.arxiv_2412_11508.eight_mul_add_two_sum_two_sq_iff_sum_two_triangular`,
  `Papers.arxiv_2412_11508.eight_mul_add_two_sum_two_sq_int_iff_sum_two_triangular`:
  equivalence between `8n + 2` being a sum of two squares (over `ℕ` or `ℤ`) and `n` being a sum
  of two triangular numbers.
- `Papers.arxiv_2412_11508.cor_A'_A''`: Corollary 1, `A'(n) = 0` and
  `A''(n) = 0` for non-triangular `n`.
- `Papers.arxiv_2412_11508.B'_eq_zero_of_not_sum_two_triangular`,
  `Papers.arxiv_2412_11508.C'_eq_zero_of_not_sum_two_triangular`,
  `Papers.arxiv_2412_11508.D'_eq_zero_of_not_sum_two_triangular`: Corollaries 2–4.
- `Papers.arxiv_2412_11508.A_subclasses_eq_of_not_triangular`,
  `Papers.arxiv_2412_11508.B₀_eq_B₁_of_not_sum_two_triangular`,
  `Papers.arxiv_2412_11508.C₀_eq_C₁_of_not_sum_two_triangular`,
  `Papers.arxiv_2412_11508.D₀_eq_D₁_of_not_sum_two_triangular`: Section 9 subclass
  equinumerosities.
- `Papers.arxiv_2412_11508.nonvacuity_nonzero_evaluations`,
  `Papers.arxiv_2412_11508.nonvacuity_vanishing_five`,
  `Papers.arxiv_2412_11508.joint_analytic_real_witness`,
  `Papers.arxiv_2412_11508.C_three_pair_erratum_witness`: non-vacuity checks, joint
  satisfiability on `ℝ` at `q = 1 / 2`, and witness for the `((\bar{2}), (\bar{1}))` example typo.

## Source correspondence

Corresponds to Section 9 (`\label{sec conclusion}`, Corollaries 1–4 `\label{cor A'-A''}`, and
the subclass equality remarks,
`main.tex` lines 898–930) of `arXiv:2412.11508v1`.

## Formalization Notes

`C_three_pair_erratum_witness` disproves membership of `((\bar{2}), (\bar{1}))` in `CSet 3`
(Section 2 example, `main.tex` lines 405, 410), confirming `((\bar{1}), (\bar{2})) \in CSet 3`.
Otherwise None.
-/

public section

namespace Papers.arxiv_2412_11508

section PrivateHelpers

private def triNat (a : ℕ) : ℕ := a * (a + 1) / 2

private lemma two_mul_triNat (a : ℕ) : 2 * triNat a = a * (a + 1) :=
  Nat.mul_div_cancel' (Nat.even_mul_succ_self a).two_dvd

private lemma triNat_zero : triNat 0 = 0 := rfl

private lemma le_triNat (a : ℕ) : a ≤ triNat a := by
  have h := two_mul_triNat a
  cases a with
  | zero => simp [triNat]
  | succ m =>
    have hm : 2 * (m + 1) ≤ (m + 1) * (m + 1 + 1) := by nlinarith
    omega

private lemma triNat_injective : Function.Injective triNat := by
  intro a b hab
  have ha := two_mul_triNat a
  have hb := two_mul_triNat b
  have heq : a * (a + 1) = b * (b + 1) := by omega
  nlinarith

private lemma eight_mul_triNat_add_one (a : ℕ) : 8 * triNat a + 1 = (2 * a + 1) ^ 2 := by
  calc 8 * triNat a + 1
      = 4 * (2 * triNat a) + 1 := by ring
    _ = 4 * (a * (a + 1)) + 1 := by rw [two_mul_triNat]
    _ = (2 * a + 1) ^ 2 := by ring

private def rhsB'₁ (n : ℕ) : ℤ :=
  ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1),
    if n = triNat a + triNat b then 1 else 0

private def rhsB'₂ (n : ℕ) : ℤ :=
  ∑ a ∈ Finset.range (n + 1), if n = triNat a then 1 else 0

private def rhsB' (n : ℕ) : ℤ := rhsB'₁ n - rhsB'₂ n

private lemma rhsB'_zero : rhsB' 0 = 0 := by decide

private lemma natAbs_rhsB'₁_le (n : ℕ) : ((rhsB'₁ n).natAbs : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by
  have h1 : (rhsB'₁ n).natAbs ≤ (n + 1) * (n + 1) := by
    calc (rhsB'₁ n).natAbs
        ≤ ∑ a ∈ Finset.range (n + 1),
            (∑ b ∈ Finset.range (n + 1),
              if n = triNat a + triNat b then (1 : ℤ) else 0).natAbs := Int.natAbs_sum_le _ _
      _ ≤ ∑ _a ∈ Finset.range (n + 1), (n + 1) := by
          refine Finset.sum_le_sum fun a _ ↦ ?_
          calc (∑ b ∈ Finset.range (n + 1),
                  if n = triNat a + triNat b then (1 : ℤ) else 0).natAbs
              ≤ ∑ b ∈ Finset.range (n + 1),
                  (if n = triNat a + triNat b then (1 : ℤ) else 0).natAbs :=
                Int.natAbs_sum_le _ _
            _ ≤ ∑ _b ∈ Finset.range (n + 1), 1 :=
                Finset.sum_le_sum fun b _ ↦ by split_ifs <;> norm_num
            _ = n + 1 := by simp
      _ = (n + 1) * (n + 1) := by simp
  have h2 : ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) = ((n : ℝ) + 1) ^ 2 := by push_cast; ring
  have h3 : ((rhsB'₁ n).natAbs : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) := by
    exact_mod_cast h1
  linarith

private lemma rhsB'₂_eval (k : ℕ) : rhsB'₂ (triNat k) = 1 := by
  dsimp only [rhsB'₂]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hjk
    exact ite_eq_right_iff.mpr fun h ↦ (hjk (triNat_injective h.symm)).elim
  · intro hk
    exact (hk (Finset.mem_range.mpr (Nat.lt_succ_of_le (le_triNat k)))).elim

private lemma rhsB'₂_eq_zero {n : ℕ} (hn : ∀ k : ℕ, n ≠ triNat k) : rhsB'₂ n = 0 :=
  Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun h ↦ (hn k h).elim

private lemma natAbs_rhsB'₂_le (n : ℕ) : ((rhsB'₂ n).natAbs : ℝ) ≤ 1 := by
  by_cases h : ∃ k : ℕ, n = triNat k
  · obtain ⟨k, rfl⟩ := h
    rw [rhsB'₂_eval]
    norm_num
  · push Not at h
    rw [rhsB'₂_eq_zero h]
    norm_num

private lemma norm_intCast_le_natAbs (z : ℤ) : |(z : ℝ)| ≤ (z.natAbs : ℝ) := by
  rcases Int.natAbs_eq z with h | h
  · conv_lhs => rw [h, Int.cast_natCast]
    exact le_of_eq (abs_of_nonneg (Nat.cast_nonneg _))
  · conv_lhs => rw [h, Int.cast_neg, Int.cast_natCast, abs_neg]
    exact le_of_eq (abs_of_nonneg (Nat.cast_nonneg _))

private lemma summable_abs_B'_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun n : ℕ ↦ |(B' n : ℝ)| * r ^ n := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    (summable_distinctOverpartitionPairs_mul_pow hr0 hr1)
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hr0 n)
  have hcard_univ : (Finset.univ : Finset (DistinctOverpartitionPair n)).card =
      (distinctOverpartitionPairs n).card := by
    rw [Finset.card_univ, Fintype.card_coe]
  have h0 : (B₀ n : ℝ) ≤ (distinctOverpartitionPairs n).card := by
    rw [← hcard_univ]
    exact Nat.cast_le.mpr (Finset.card_le_card (Finset.subset_univ _))
  have h1 : (B₁ n : ℝ) ≤ (distinctOverpartitionPairs n).card := by
    rw [← hcard_univ]
    exact Nat.cast_le.mpr (Finset.card_le_card (Finset.subset_univ _))
  have h0_nn : (0 : ℝ) ≤ B₀ n := Nat.cast_nonneg _
  have h1_nn : (0 : ℝ) ≤ B₁ n := Nat.cast_nonneg _
  rw [B'_def, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, abs_le]
  exact ⟨by linarith, by linarith⟩

private lemma summable_nat_add_one_sq_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun n : ℕ ↦ ((n : ℝ) + 1) ^ 2 * r ^ n := by
  have hr_norm : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr0]
  have h0 := summable_geometric_of_lt_one hr0 hr1
  have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 hr_norm
  have h2 := summable_pow_mul_geometric_of_norm_lt_one 2 hr_norm
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    ((h2.add (h1.mul_left 2)).add h0)
  rw [pow_one]
  linarith

private lemma summable_rhsB'_parts {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun n : ℕ ↦ (rhsB'₁ n : ℝ) * q ^ n) ∧
    Summable (fun n : ℕ ↦ (rhsB'₂ n : ℝ) * q ^ n) := by
  have hs := summable_nat_add_one_sq_mul_pow hq0 hq1
  refine ⟨Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hs,
    Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hs⟩
  · rw [norm_mul, Real.norm_eq_abs, norm_pow, Real.norm_of_nonneg hq0]
    exact mul_le_mul_of_nonneg_right
      ((norm_intCast_le_natAbs _).trans (natAbs_rhsB'₁_le n)) (pow_nonneg hq0 n)
  · rw [norm_mul, Real.norm_eq_abs, norm_pow, Real.norm_of_nonneg hq0]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hq0 n)
    have hle := (norm_intCast_le_natAbs (rhsB'₂ n)).trans (natAbs_rhsB'₂_le n)
    nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

private lemma summable_abs_rhsB'_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun n : ℕ ↦ |(rhsB' n : ℝ)| * r ^ n := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    ((summable_nat_add_one_sq_mul_pow hr0 hr1).mul_left 2)
  have h1 : |(rhsB'₁ n : ℝ)| ≤ ((n : ℝ) + 1) ^ 2 :=
    (norm_intCast_le_natAbs _).trans (natAbs_rhsB'₁_le n)
  have h2 : |(rhsB'₂ n : ℝ)| ≤ ((n : ℝ) + 1) ^ 2 := by
    have hle := (norm_intCast_le_natAbs (rhsB'₂ n)).trans (natAbs_rhsB'₂_le n)
    nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have htri := abs_sub (rhsB'₁ n : ℝ) (rhsB'₂ n : ℝ)
  have htot : |(rhsB' n : ℝ)| ≤ 2 * ((n : ℝ) + 1) ^ 2 := by
    dsimp only [rhsB']; push_cast; linarith
  calc |(rhsB' n : ℝ)| * r ^ n
      ≤ 2 * ((n : ℝ) + 1) ^ 2 * r ^ n := mul_le_mul_of_nonneg_right htot (pow_nonneg hr0 n)
    _ = 2 * (((n : ℝ) + 1) ^ 2 * r ^ n) := by ring

private lemma tsum_rhsB'₁_mul_pow {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    (∑' n : ℕ, (rhsB'₁ n : ℝ) * q ^ n) = (∑' a : ℕ, q ^ triNat a) ^ 2 := by
  let φ : ℕ × ℕ → ℕ := fun p ↦ triNat p.1 + triNat p.2
  let g : ℕ × ℕ → ℝ := fun p ↦ q ^ φ p
  let F : ℕ → ℕ × ℕ → ℝ := fun n p ↦ if n = φ p then g p else 0
  have hsq : Summable g := by
    refine Summable.of_nonneg_of_le (fun _ ↦ pow_nonneg hq0 _) (fun p ↦ ?_)
      ((summable_geometric_of_lt_one hq0 hq1).mul_of_nonneg
        (summable_geometric_of_lt_one hq0 hq1)
        (fun _ ↦ pow_nonneg hq0 _) (fun _ ↦ pow_nonneg hq0 _))
    dsimp only [g, φ]
    rw [pow_add]
    exact mul_le_mul (pow_le_pow_of_le_one hq0 hq1.le (le_triNat p.1))
      (pow_le_pow_of_le_one hq0 hq1.le (le_triNat p.2))
      (pow_nonneg hq0 _) (pow_nonneg hq0 _)
  have hinj : Function.Injective (fun p : ℕ × ℕ ↦ (φ p, p)) := fun _ _ h ↦ (Prod.mk.inj h).2
  have hsupp : ∀ x : ℕ × (ℕ × ℕ),
      x ∉ Set.range (fun p : ℕ × ℕ ↦ (φ p, p)) → Function.uncurry F x = 0 := by
    rintro ⟨n, p⟩ hx
    dsimp only [Function.uncurry, F]
    exact ite_eq_right_iff.mpr fun hn ↦ (hx ⟨p, Prod.ext hn.symm rfl⟩).elim
  have hF_sum : Summable (Function.uncurry F) :=
    (hinj.summable_iff hsupp).mp (hsq.congr fun p ↦ by simp [Function.uncurry, F])
  have hrow : ∀ n : ℕ, (rhsB'₁ n : ℝ) * q ^ n = ∑' p : ℕ × ℕ, F n p := fun n ↦ by
    have hfin : ∀ p ∉ Finset.range (n + 1) ×ˢ Finset.range (n + 1), F n p = 0 := fun p hp ↦ by
      dsimp only [F]
      refine ite_eq_right_iff.mpr fun hn ↦ (hp (Finset.mem_product.mpr ⟨?_, ?_⟩)).elim
      · exact Finset.mem_range.mpr (by
          dsimp only [φ] at hn
          linarith [le_triNat p.1, le_triNat p.2])
      · exact Finset.mem_range.mpr (by
          dsimp only [φ] at hn
          linarith [le_triNat p.1, le_triNat p.2])
    rw [tsum_eq_sum hfin, Finset.sum_product]
    dsimp only [rhsB'₁, F, g, φ]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    split_ifs with h
    · rw [h, one_mul]
    · simp
  rw [tsum_congr hrow, ← hF_sum.tsum_comm]
  have hcol : ∀ p : ℕ × ℕ, (∑' n : ℕ, F n p) = g p := fun p ↦ by
    dsimp only [F]
    exact tsum_ite_eq (φ p) (fun _ ↦ g p)
  have hsq' : Summable fun p : ℕ × ℕ ↦ q ^ triNat p.1 * q ^ triNat p.2 :=
    hsq.congr fun p ↦ pow_add q (triNat p.1) (triNat p.2)
  rw [tsum_congr hcol, sq]
  symm
  calc (∑' a : ℕ, q ^ triNat a) * ∑' b : ℕ, q ^ triNat b
      = ∑' a : ℕ, (q ^ triNat a * ∑' b : ℕ, q ^ triNat b) := tsum_mul_right.symm
    _ = ∑' a : ℕ, ∑' b : ℕ, q ^ triNat a * q ^ triNat b :=
        tsum_congr fun a ↦ tsum_mul_left.symm
    _ = ∑' p : ℕ × ℕ, q ^ triNat p.1 * q ^ triNat p.2 := hsq'.tsum_prod.symm
    _ = ∑' p : ℕ × ℕ, q ^ (triNat p.1 + triNat p.2) :=
        tsum_congr fun p ↦ (pow_add q (triNat p.1) (triNat p.2)).symm

end PrivateHelpers

/-! ### Closed-Form Integer Coefficient Formula for `B'` -/

/-- Closed-form finite integer sum evaluation for `B'(n)` deduced analytically from Theorem 4:
`B'(n)` equals the number of ordered pairs `(a, b)` with `n = T_a + T_b` minus
`1` when `n` is itself a triangular number (`0` otherwise). -/
theorem B'_eq (n : ℕ) :
    B' n =
      (∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1),
        if n = a * (a + 1) / 2 + b * (b + 1) / 2 then (1 : ℤ) else 0) -
      ∑ a ∈ Finset.range (n + 1), if n = a * (a + 1) / 2 then (1 : ℤ) else 0 := by
  change B' n = rhsB' n
  refine int_eq_of_tsum_real_pow_eq (fun _ ↦ summable_abs_B'_mul_pow)
    (fun _ ↦ summable_abs_rhsB'_mul_pow) (fun q hq0 hq1 ↦ ?_) n
  have hq_norm : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq0.le]
  have hsB : Summable fun m : ℕ ↦ (B' m : ℝ) * q ^ m :=
    Summable.of_norm ((summable_abs_B'_mul_pow hq0.le hq1).congr fun m ↦ by
      rw [norm_mul, Real.norm_eq_abs, norm_pow, Real.norm_of_nonneg hq0.le])
  rw [hsB.tsum_eq_zero_add, B'_zero, Int.cast_zero, zero_mul, zero_add, thm_B'_tsum hq_norm]
  obtain ⟨hs1, hs2⟩ := summable_rhsB'_parts hq0.le hq1
  have hrew : (fun m : ℕ ↦ (rhsB' m : ℝ) * q ^ m) = fun m ↦
      (rhsB'₁ m : ℝ) * q ^ m - (rhsB'₂ m : ℝ) * q ^ m := funext fun m ↦ by
    dsimp only [rhsB']; push_cast; ring
  rw [hrew, hs1.tsum_sub hs2, tsum_rhsB'₁_mul_pow hq0.le hq1]
  congr 1
  have hbij₂ := triNat_injective.tsum_eq (f := fun m : ℕ ↦ (rhsB'₂ m : ℝ) * q ^ m) fun m hm ↦
    by_contra fun hnot ↦ hm (by
      dsimp only
      rw [rhsB'₂_eq_zero fun k hk ↦ hnot ⟨k, hk.symm⟩, Int.cast_zero, zero_mul])
  rw [← hbij₂]
  refine tsum_congr fun k ↦ ?_
  rw [rhsB'₂_eval, Int.cast_one, one_mul]
  rfl

/-! ### Elementary Characterization of Sums of Two Triangular Numbers -/

/-- A natural number `n` is a sum of two triangular numbers `a(a + 1)/2 + b(b + 1)/2` if and only
if `8n + 2` is a sum of two natural-number squares `x^2 + y^2` (Section 9, line 910). -/
theorem eight_mul_add_two_sum_two_sq_iff_sum_two_triangular (n : ℕ) :
    (∃ x y : ℕ, 8 * n + 2 = x ^ 2 + y ^ 2) ↔
      ∃ a b : ℕ, n = a * (a + 1) / 2 + b * (b + 1) / 2 := by
  constructor
  · rintro ⟨x, y, hxy⟩
    have hsq_mod : ∀ z : ℕ, z ^ 2 % 4 = 0 ∨ z ^ 2 % 4 = 1 := fun z ↦ by
      rcases Nat.even_or_odd z with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · left; have : (k + k) ^ 2 = 4 * k ^ 2 := by ring
        omega
      · right; have : (2 * k + 1) ^ 2 = 4 * (k ^ 2 + k) + 1 := by ring
        omega
    have hx_odd : x % 2 = 1 := by
      rcases hsq_mod x with hx0 | hx1 <;> rcases hsq_mod y with hy0 | hy1
      · omega
      · omega
      · omega
      · by_contra hx0
        have heven : ∃ k, x = 2 * k := ⟨x / 2, by omega⟩
        obtain ⟨k, rfl⟩ := heven
        have h4 : (2 * k) ^ 2 = 4 * k ^ 2 := by ring
        omega
    have hy_odd : y % 2 = 1 := by
      rcases hsq_mod x with hx0 | hx1 <;> rcases hsq_mod y with hy0 | hy1
      · omega
      · omega
      · omega
      · by_contra hy0
        have heven : ∃ k, y = 2 * k := ⟨y / 2, by omega⟩
        obtain ⟨k, rfl⟩ := heven
        have h4 : (2 * k) ^ 2 = 4 * k ^ 2 := by ring
        omega
    refine ⟨x / 2, y / 2, ?_⟩
    have hx_eq : x = 2 * (x / 2) + 1 := by omega
    have hy_eq : y = 2 * (y / 2) + 1 := by omega
    have hta := eight_mul_triNat_add_one (x / 2)
    have htb := eight_mul_triNat_add_one (y / 2)
    change 8 * triNat (x / 2) + 1 = (2 * (x / 2) + 1) ^ 2 at hta
    change 8 * triNat (y / 2) + 1 = (2 * (y / 2) + 1) ^ 2 at htb
    have hsum : 8 * n + 2 = 8 * (triNat (x / 2) + triNat (y / 2)) + 2 := by
      calc 8 * n + 2 = x ^ 2 + y ^ 2 := hxy
        _ = (2 * (x / 2) + 1) ^ 2 + (2 * (y / 2) + 1) ^ 2 := by rw [← hx_eq, ← hy_eq]
        _ = 8 * (triNat (x / 2) + triNat (y / 2)) + 2 := by linarith
    have htri : n = triNat (x / 2) + triNat (y / 2) := by omega
    exact htri
  · rintro ⟨a, b, rfl⟩
    refine ⟨2 * a + 1, 2 * b + 1, ?_⟩
    have hta := eight_mul_triNat_add_one a
    have htb := eight_mul_triNat_add_one b
    change 8 * (a * (a + 1) / 2) + 1 = (2 * a + 1) ^ 2 at hta
    change 8 * (b * (b + 1) / 2) + 1 = (2 * b + 1) ^ 2 at htb
    omega

/-- Integer-square formulation of `eight_mul_add_two_sum_two_sq_iff_sum_two_triangular`: `8n + 2`
is a sum of two integer squares if and only if `n` is a sum of two triangular numbers. -/
theorem eight_mul_add_two_sum_two_sq_int_iff_sum_two_triangular (n : ℕ) :
    (∃ x y : ℤ, (8 * n + 2 : ℤ) = x ^ 2 + y ^ 2) ↔
      ∃ a b : ℕ, n = a * (a + 1) / 2 + b * (b + 1) / 2 := by
  rw [← eight_mul_add_two_sum_two_sq_iff_sum_two_triangular n]
  constructor
  · rintro ⟨x, y, hxy⟩
    refine ⟨x.natAbs, y.natAbs, ?_⟩
    have h1 : ((x.natAbs ^ 2 : ℕ) : ℤ) = x ^ 2 := by
      rw [Nat.cast_pow, sq, Int.natAbs_mul_self', ← sq]
    have h2 : ((y.natAbs ^ 2 : ℕ) : ℤ) = y ^ 2 := by
      rw [Nat.cast_pow, sq, Int.natAbs_mul_self', ← sq]
    have h3 : ((x.natAbs ^ 2 + y.natAbs ^ 2 : ℕ) : ℤ) = x ^ 2 + y ^ 2 := by
      rw [Nat.cast_add, h1, h2]
    exact_mod_cast (show ((8 * n + 2 : ℕ) : ℤ) = ((x.natAbs ^ 2 + y.natAbs ^ 2 : ℕ) : ℤ) by
      rw [h3]; exact_mod_cast hxy)
  · rintro ⟨x, y, hxy⟩
    exact ⟨x, y, by exact_mod_cast hxy⟩

/-! ### Section 9 Corollaries 1–4 and Subclass Equinumerosities -/

/-- Corollary 1: whenever `n` is not a triangular number (in particular
`0 < n`), `A'(n) = 0` and `A''(n) = 0`. -/
theorem cor_A'_A'' {n : ℕ} (h : ∀ m : ℕ, n ≠ m * (m + 1) / 2) : A' n = 0 ∧ A'' n = 0 :=
  ⟨A'_eq_zero_of_forall_ne h, A''_eq_zero_of_forall_ne h⟩

/-- Subclass equinumerosities from Corollary 1 (`\label{cor A'-A''}`, Section 9): whenever `n` is
not a triangular number, `A₀(n) = A₁(n)` and `A₂(n) = A₃(n)`. -/
theorem A_subclasses_eq_of_not_triangular {n : ℕ} (h : ∀ m : ℕ, n ≠ m * (m + 1) / 2) :
    A₀ n = A₁ n ∧ A₂ n = A₃ n := by
  obtain ⟨h1, h2⟩ := cor_A'_A'' h
  rw [A'_def] at h1
  rw [A''_def] at h2
  exact ⟨Int.ofNat.inj (sub_eq_zero.mp h1).symm, Int.ofNat.inj (sub_eq_zero.mp h2)⟩

/-- Corollary 2: whenever `n` is not the sum of two triangular numbers (in
particular `0 < n`), `B'(n) = 0`. -/
theorem B'_eq_zero_of_not_sum_two_triangular {n : ℕ}
    (h : ∀ a b : ℕ, n ≠ a * (a + 1) / 2 + b * (b + 1) / 2) : B' n = 0 := by
  rw [B'_eq n]
  have h1 : (∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1),
      if n = a * (a + 1) / 2 + b * (b + 1) / 2 then (1 : ℤ) else 0) = 0 :=
    Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦
      ite_eq_right_iff.mpr fun hab ↦ (h a b hab).elim
  have h2 : (∑ a ∈ Finset.range (n + 1), if n = a * (a + 1) / 2 then (1 : ℤ) else 0) = 0 :=
    Finset.sum_eq_zero fun a _ ↦ ite_eq_right_iff.mpr fun ha ↦
      (h a 0 (by simpa using ha)).elim
  rw [h1, h2, sub_zero]

/-- Subclass equinumerosity from Corollary 2 (`\label{cor B'}`, Section 9): whenever `n` is not
the sum of two triangular numbers, `B₀(n) = B₁(n)`. -/
theorem B₀_eq_B₁_of_not_sum_two_triangular {n : ℕ}
    (h : ∀ a b : ℕ, n ≠ a * (a + 1) / 2 + b * (b + 1) / 2) : B₀ n = B₁ n := by
  have hz := B'_eq_zero_of_not_sum_two_triangular h
  rw [B'_def] at hz
  exact Int.ofNat.inj (sub_eq_zero.mp hz)

/-- Corollary 3: whenever `n` is not the sum of two triangular numbers (in
particular `0 < n`), `C'(n) = 0`. -/
theorem C'_eq_zero_of_not_sum_two_triangular {n : ℕ}
    (h : ∀ a b : ℕ, n ≠ a * (a + 1) / 2 + b * (b + 1) / 2) : C' n = 0 := by
  have hn : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ h 0 0 (by simp [h0])
  have hsq : ∀ x y : ℕ, 8 * n + 2 ≠ x ^ 2 + y ^ 2 := fun x y hxy ↦ by
    obtain ⟨a, b, hab⟩ := (eight_mul_add_two_sum_two_sq_iff_sum_two_triangular n).mp ⟨x, y, hxy⟩
    exact h a b hab
  exact C'_eq_zero_of_eight_mul_add_two_not_sum_two_sq hn hsq

/-- Subclass equinumerosity from Corollary 3 (`\label{cor C'}`, Section 9): whenever `n` is not
the sum of two triangular numbers, `C₀(n) = C₁(n)`. -/
theorem C₀_eq_C₁_of_not_sum_two_triangular {n : ℕ}
    (h : ∀ a b : ℕ, n ≠ a * (a + 1) / 2 + b * (b + 1) / 2) : C₀ n = C₁ n := by
  have hz := C'_eq_zero_of_not_sum_two_triangular h
  rw [C'_def] at hz
  exact Int.ofNat.inj (sub_eq_zero.mp hz).symm

/-- Corollary 4: whenever `n` is not the sum of two triangular numbers (in
particular `0 < n`), `D'(n) = 0`. -/
theorem D'_eq_zero_of_not_sum_two_triangular {n : ℕ}
    (h : ∀ a b : ℕ, n ≠ a * (a + 1) / 2 + b * (b + 1) / 2) : D' n = 0 := by
  have hn : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ h 0 0 (by simp [h0])
  have hsq : ∀ x y : ℕ, 8 * n + 2 ≠ x ^ 2 + y ^ 2 := fun x y hxy ↦ by
    obtain ⟨a, b, hab⟩ := (eight_mul_add_two_sum_two_sq_iff_sum_two_triangular n).mp ⟨x, y, hxy⟩
    exact h a b hab
  exact D'_eq_zero_of_eight_mul_add_two_not_sum_two_sq hn hsq

/-- Subclass equinumerosity from Corollary 4 (`\label{cor D'}`, Section 9): whenever `n` is not
the sum of two triangular numbers, `D₀(n) = D₁(n)`. -/
theorem D₀_eq_D₁_of_not_sum_two_triangular {n : ℕ}
    (h : ∀ a b : ℕ, n ≠ a * (a + 1) / 2 + b * (b + 1) / 2) : D₀ n = D₁ n := by
  have hz := D'_eq_zero_of_not_sum_two_triangular h
  rw [D'_def] at hz
  exact Int.ofNat.inj (sub_eq_zero.mp hz)

/-! ### Non-Vacuity Witnesses and Joint Satisfiability -/

/-- Non-degenerate nonzero evaluations of `F'`, `G'`, `A'`, `A''`, `B'`, `C'`, and `D'` verifying
that the signed difference sequences are non-trivial outside small exceptions. -/
theorem nonvacuity_nonzero_evaluations :
    F' 5 = -1 ∧ G' 2 = 2 ∧ A' 6 = 3 ∧ A'' 6 = 3 ∧ B' 4 = 2 ∧ C' 2 = -1 ∧ D' 2 = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using F'_pentagonal_pos 1
  · simpa using G'_second_pentagonal_odd 0
  · simpa using A'_triangular 3
  · simpa using A''_triangular 3
  · rw [B'_eq 4]; decide
  · rw [C'_eq 2]; decide
  · rw [D'_eq 2]; decide

/-- Concrete intended-domain non-vacuity check at `n = 5`, which is neither triangular nor a sum
of two triangular numbers, realizing all four corollaries and five subclass equalities. -/
theorem nonvacuity_vanishing_five :
    A' 5 = 0 ∧ A'' 5 = 0 ∧ B' 5 = 0 ∧ C' 5 = 0 ∧ D' 5 = 0 ∧
      A₀ 5 = A₁ 5 ∧ A₂ 5 = A₃ 5 ∧ B₀ 5 = B₁ 5 ∧ C₀ 5 = C₁ 5 ∧ D₀ 5 = D₁ 5 := by
  have htri : ∀ m : ℕ, 5 ≠ m * (m + 1) / 2 := fun m hm ↦ by
    rcases lt_or_ge m 5 with hlt | hge
    · interval_cases m <;> norm_num at hm
    · have h2 := two_mul_triNat m
      change 2 * (m * (m + 1) / 2) = m * (m + 1) at h2
      have : 2 * 5 < m * (m + 1) := by nlinarith
      omega
  have hsum2 : ∀ a b : ℕ, 5 ≠ a * (a + 1) / 2 + b * (b + 1) / 2 := fun a b hab ↦ by
    have ha : a ≤ a * (a + 1) / 2 := le_triNat a
    have hb : b ≤ b * (b + 1) / 2 := le_triNat b
    have hlt_a : a < 6 := by omega
    have hlt_b : b < 6 := by omega
    interval_cases a <;> interval_cases b <;> norm_num at hab
  have hA := cor_A'_A'' htri
  have hAs := A_subclasses_eq_of_not_triangular htri
  exact ⟨hA.1, hA.2, B'_eq_zero_of_not_sum_two_triangular hsum2,
    C'_eq_zero_of_not_sum_two_triangular hsum2, D'_eq_zero_of_not_sum_two_triangular hsum2,
    hAs.1, hAs.2, B₀_eq_B₁_of_not_sum_two_triangular hsum2,
    C₀_eq_C₁_of_not_sum_two_triangular hsum2, D₀_eq_D₁_of_not_sum_two_triangular hsum2⟩

/-- Joint satisfiability witness verifying all analytic main theorems (`thm_F'_tsum`,
`thm_G'_tsum`, `thm_A'_tsum`, `thm_A''_tsum`, `thm_B'_tsum`, `thm_C'_tsum`, `thm_D'_tsum`)
simultaneously over `ℝ` at `q = 1 / 2`. -/
theorem joint_analytic_real_witness :
    let q : ℝ := 1 / 2
    (∑' n : ℕ, (F' (n + 1) : ℝ) * q ^ (n + 1)) =
        ∑' n : ℕ, (-1 : ℝ) ^ (n + 2) * q ^ ((n + 1) * (3 * (n + 1) - 1) / 2) ∧
      (∑' n : ℕ, (G' (n + 1) : ℝ) * q ^ (n + 1)) =
        (∑' n : ℕ, (-1 : ℝ) ^ (n + 2) * q ^ ((n + 1) * (3 * (n + 1) - 1) / 2)) +
          2 * ∑' n : ℕ, q ^ (6 * n ^ 2 + 7 * n + 2) ∧
      (∑' n : ℕ, (A' (n + 1) : ℝ) * q ^ (n + 1)) =
        ∑' n : ℕ, (-1 : ℝ) ^ (n + 2) * (n + 1 : ℝ) * q ^ ((n + 1) * (n + 2) / 2) ∧
      (∑' n : ℕ, (A'' (n + 1) : ℝ) * q ^ (n + 1)) =
        ∑' n : ℕ, (n + 1 : ℝ) * q ^ ((n + 1) * (n + 2) / 2) ∧
      (∑' n : ℕ, (B' (n + 1) : ℝ) * q ^ (n + 1)) =
        (∑' n : ℕ, q ^ (n * (n + 1) / 2)) ^ 2 - ∑' n : ℕ, q ^ (n * (n + 1) / 2) ∧
      (∑' n : ℕ, (C' (n + 1) : ℝ) * q ^ (8 * (n + 1) + 2)) =
        2 * (∑' r : ℕ, ∑' n : ℕ, (-1 : ℝ) ^ (n + 1) *
            q ^ ((2 * r + 3) ^ 2 + (2 * r + 3 + 2 * n) ^ 2)) +
          (∑' n : ℕ, (-1 : ℝ) ^ (n + 2) * q ^ (1 + (2 * (n + 1) + 1) ^ 2)) +
          ∑' n : ℕ, q ^ (2 * (2 * (n + 1) + 1) ^ 2) ∧
      (∑' n : ℕ, (D' (n + 1) : ℝ) * q ^ (8 * (n + 1) + 2)) =
        2 * (∑' r : ℕ, ∑' n : ℕ, (-1 : ℝ) ^ n *
            q ^ ((2 * r + 1) ^ 2 + (2 * r + 1 + 2 * n) ^ 2)) -
          (∑' n : ℕ, (-1 : ℝ) ^ n * (n + 1 : ℝ) * q ^ (1 + (2 * n + 1) ^ 2)) -
          ∑' n : ℕ, q ^ (2 * (2 * n + 1) ^ 2) := by
  dsimp only
  have hq : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  exact ⟨thm_F'_tsum hq, thm_G'_tsum hq, thm_A'_tsum hq, thm_A''_tsum hq, thm_B'_tsum hq,
    thm_C'_tsum hq, thm_D'_tsum hq⟩

/-- Witness for the Section 2 `C(3)` example slip (`main.tex` lines 405, 410): the pair
`((\bar{2}), (\bar{1}))` has `s(\pi) = 1 \ne 2 = s(\lambda_1)` and does not lie in `CSet 3`,
whereas `((\bar{1}), (\bar{2}))` does lie in `CSet 3`. -/
theorem C_three_pair_erratum_witness :
    let bad := (distinctOverpartitionPairsEquiv 3).symm
      ⟨(({2}, ∅), ({1}, ∅)), ⟨fun a ha ↦ by simp_all, fun _ ha ↦ by simp at ha⟩,
        ⟨fun a ha ↦ by simp_all, fun _ ha ↦ by simp at ha⟩, by decide⟩
    let good := (distinctOverpartitionPairsEquiv 3).symm
      ⟨(({1}, ∅), ({2}, ∅)), ⟨fun a ha ↦ by simp_all, fun _ ha ↦ by simp at ha⟩,
        ⟨fun a ha ↦ by simp_all, fun _ ha ↦ by simp at ha⟩, by decide⟩
    bad ∉ CSet 3 ∧ good ∈ CSet 3 := by
  dsimp only
  constructor
  · intro hmem
    have h := (mem_CSet.mp hmem).2.1
    have hsm : smallestPart ((distinctOverpartitionPairsEquiv 3).symm
        ⟨(({2}, ∅), ({1}, ∅)), ⟨fun a ha ↦ by simp_all, fun _ ha ↦ by simp at ha⟩,
          ⟨fun a ha ↦ by simp_all, fun _ ha ↦ by simp at ha⟩, by decide⟩) = 1 := by
      rw [smallestPart_def]
      decide
    rw [hsm, ← distinctOverpartitionPairsEquiv_apply_fst_fst, Equiv.apply_symm_apply] at h
    exact absurd h (by decide)
  · rw [mem_CSet]
    have hsm : smallestPart ((distinctOverpartitionPairsEquiv 3).symm
        ⟨(({1}, ∅), ({2}, ∅)), ⟨fun a ha ↦ by simp_all, fun _ ha ↦ by simp at ha⟩,
          ⟨fun a ha ↦ by simp_all, fun _ ha ↦ by simp at ha⟩, by decide⟩) = 1 := by
      rw [smallestPart_def]
      decide
    have hov : overpartitionSmallestPart ((distinctOverpartitionPairsEquiv 3).symm
        ⟨(({1}, ∅), ({2}, ∅)), ⟨fun a ha ↦ by simp_all, fun _ ha ↦ by simp at ha⟩,
          ⟨fun a ha ↦ by simp_all, fun _ ha ↦ by simp at ha⟩, by decide⟩).1.2.1 = 1 := by
      rw [overpartitionSmallestPart_def]
      decide
    refine ⟨hsm.trans hov.symm, ?_, ?_, ?_⟩
    · rw [hsm, ← distinctOverpartitionPairsEquiv_apply_fst_fst, Equiv.apply_symm_apply]
      decide
    · intro a ha
      rw [hsm]
      rw [← distinctOverpartitionPairsEquiv_apply_snd_fst, Equiv.apply_symm_apply] at ha
      rw [Finset.mem_singleton] at ha
      omega
    · intro a ha
      rw [nonOverlinedParts_def, ← Multiset.mem_toFinset,
        ← distinctOverpartitionPairsEquiv_apply_snd_snd, Equiv.apply_symm_apply] at ha
      simp at ha

end Papers.arxiv_2412_11508
