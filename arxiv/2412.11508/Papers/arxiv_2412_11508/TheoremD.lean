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

public import Papers.arxiv_2412_11508.ConjBailey
public import Papers.arxiv_2412_11508.TheoremFG
public import Papers.arxiv_2412_11508.AndrewsWarnaar

import PaperLib.Analysis.QCalculus.AnalyticBailey
import PaperLib.Analysis.QCalculus.QBinomial
import PaperLib.Analysis.QCalculus.QGauss
import PaperLib.Analysis.QCalculus.Summation
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Proof of Theorem 6 (`D'`) via Slater's Bailey Pair

Formalization of Section 8, Theorem 6, the exact
integer coefficient evaluation for `D'`, and vanishing outside sums of two squares from George E.
Andrews and Mohamed El Bachraoui, *"Legendre theorems for certain overpartitions and overpartition
pairs"* (`arXiv:2412.11508v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2412_11508.tsum_slater_conj_bailey`: specialization of the conjugate-Bailey
  identity to Slater's Bailey pair at `a = -1`,
  establishing Equation `(8.2)`.
- `Papers.arxiv_2412_11508.tsum_D'_qPochhammer_eq_series`,
  `Papers.arxiv_2412_11508.tsum_D'_eq_triangular`: triangular-number series identity for
  `∑_{n ≥ 1} D'(n) q^n` and its `q`-Pochhammer series over any complete normed field `𝕜` with
  `‖q‖ < 1`.
- `Papers.arxiv_2412_11508.thm_D'_qPochhammer_tsum`,
  `Papers.arxiv_2412_11508.thm_D'_tsum`,
  `Papers.arxiv_2412_11508.thm_D'_tsum_prod`: Theorem 6 alternating
  odd-square series identities for `∑_{n ≥ 1} D'(n) q^{8n + 2}` over any complete normed field
  `𝕜` with `‖q‖ < 1`.
- `Papers.arxiv_2412_11508.D'_eq`,
  `Papers.arxiv_2412_11508.D'_eq_zero_of_eight_mul_add_two_not_sum_two_sq`,
  `Papers.arxiv_2412_11508.D₀_eq_D₁_of_eight_mul_add_two_not_sum_two_sq`: closed-form finite
  integer evaluation for `D'(n)` and equinumerosity `D₀(n) = D₁(n)` whenever `8n + 2` is not
  a sum of two squares.

## Source correspondence

Corresponds to Theorem 6 (`\label{thm D'}`, `main.tex` lines
214–228) and Section 8 (`\label{sec proof D'}`, Equations `(8.2)`–`(8.4)` `\label{help B-1}`,
`main.tex` lines
766–894) of `arXiv:2412.11508v1`.

## Formalization Notes

None (for the duplicate `if n = 0` typographical slip in Slater's Bailey pair `(8.1)` at line 772
of `main.tex`, see `slater_erratum_witness` in `ConjBailey.lean`).
-/

public section

namespace Papers.arxiv_2412_11508

open TauCeti (qPochhammer qPochhammer_zero qPochhammer_one qPochhammer_succ
  qPochhammer_succ_left qPochhammer_add qPochhammerInf)

section PrivateHelpers

private def triNat (a : ℕ) : ℕ := a * (a + 1) / 2

private lemma two_mul_triNat (a : ℕ) : 2 * triNat a = a * (a + 1) :=
  Nat.mul_div_cancel' (Nat.even_mul_succ_self a).two_dvd

private lemma le_triNat (a : ℕ) : a ≤ triNat a := by
  have h := two_mul_triNat a
  cases a with
  | zero => simp [triNat]
  | succ m =>
    have hm : 2 * (m + 1) ≤ (m + 1) * (m + 1 + 1) := by nlinarith
    omega

private lemma triNat_eq_zero_iff (a : ℕ) : triNat a = 0 ↔ a = 0 := by
  have := le_triNat a
  constructor
  · intro h; omega
  · rintro rfl; simp [triNat]

private lemma triNat_injective : Function.Injective triNat := by
  intro a b hab
  have ha := two_mul_triNat a
  have hb := two_mul_triNat b
  nlinarith

private lemma two_mul_n_sq_add_n_eq_triNat (n : ℕ) : 2 * n ^ 2 + n = triNat (2 * n) := by
  have h := two_mul_triNat (2 * n)
  nlinarith

private lemma two_mul_n_sq_add_three_n_add_one_eq_triNat (n : ℕ) :
    2 * n ^ 2 + 3 * n + 1 = triNat (2 * n + 1) := by
  have h := two_mul_triNat (2 * n + 1)
  nlinarith

private lemma eight_mul_triNat_add_one (a : ℕ) : 8 * triNat a + 1 = (2 * a + 1) ^ 2 := by
  calc 8 * triNat a + 1
      = 4 * (2 * triNat a) + 1 := by ring
    _ = 4 * (a * (a + 1)) + 1 := by rw [two_mul_triNat]
    _ = (2 * a + 1) ^ 2 := by ring

private lemma eight_mul_add_triNat_add_two (a b : ℕ) :
    8 * (triNat a + triNat b) + 2 = (2 * a + 1) ^ 2 + (2 * b + 1) ^ 2 := by
  calc 8 * (triNat a + triNat b) + 2
      = (8 * triNat a + 1) + (8 * triNat b + 1) := by ring
    _ = (2 * a + 1) ^ 2 + (2 * b + 1) ^ 2 := by
        rw [eight_mul_triNat_add_one, eight_mul_triNat_add_one]

private lemma exp_E1_eq_triNat (r n : ℕ) :
    2 * n ^ 2 + 2 * n * (r + 1) + (r + 1) ^ 2 + n =
      triNat r + triNat (r + 2 * n + 1) := by
  have h1 : 8 * (2 * n ^ 2 + 2 * n * (r + 1) + (r + 1) ^ 2 + n) + 2 =
      (2 * r + 1) ^ 2 + (2 * (r + 2 * n + 1) + 1) ^ 2 := by ring
  have h2 := eight_mul_add_triNat_add_two r (r + 2 * n + 1)
  omega

private lemma exp_E2_eq_triNat (r n : ℕ) :
    2 * n ^ 2 + 2 * n * (r + 1) + (r + 1) ^ 2 + n + (r + 1) + (r + 2 * n + 2) =
      triNat (r + 1) + triNat (r + 2 * n + 2) := by
  have h1 : 8 * (2 * n ^ 2 + 2 * n * (r + 1) + (r + 1) ^ 2 + n + (r + 1) +
        (r + 2 * n + 2)) + 2 =
      (2 * (r + 1) + 1) ^ 2 + (2 * (r + 2 * n + 2) + 1) ^ 2 := by ring
  have h2 := eight_mul_add_triNat_add_two (r + 1) (r + 2 * n + 2)
  omega

private lemma exp_E3_eq_triNat (r n : ℕ) :
    2 * n ^ 2 + 2 * n * (r + 1) + (r + 1) ^ 2 + n + (r + 1) =
      triNat (r + 1) + triNat (r + 2 * n + 1) := by
  have h1 : 8 * (2 * n ^ 2 + 2 * n * (r + 1) + (r + 1) ^ 2 + n + (r + 1)) + 2 =
      (2 * (r + 1) + 1) ^ 2 + (2 * (r + 2 * n + 1) + 1) ^ 2 := by ring
  have h2 := eight_mul_add_triNat_add_two (r + 1) (r + 2 * n + 1)
  omega

private lemma exp_E4_eq_triNat (r n : ℕ) :
    2 * n ^ 2 + 2 * n * (r + 1) + (r + 1) ^ 2 + n + (r + 2 * n + 2) =
      triNat r + triNat (r + 2 * n + 2) := by
  have h1 : 8 * (2 * n ^ 2 + 2 * n * (r + 1) + (r + 1) ^ 2 + n + (r + 2 * n + 2)) + 2 =
      (2 * r + 1) ^ 2 + (2 * (r + 2 * n + 2) + 1) ^ 2 := by ring
  have h2 := eight_mul_add_triNat_add_two r (r + 2 * n + 2)
  omega

private lemma eight_mul_eq_double_sq_iff (n r k : ℕ) :
    8 * n + 2 = (2 * r + 1) ^ 2 + (2 * r + 1 + 2 * k) ^ 2 ↔
      n = triNat r + triNat (r + k) := by
  have h := eight_mul_add_triNat_add_two r (r + k)
  have hrw : (2 * r + 1) ^ 2 + (2 * (r + k) + 1) ^ 2 =
      (2 * r + 1) ^ 2 + (2 * r + 1 + 2 * k) ^ 2 := by ring
  rw [hrw] at h
  omega

private lemma eight_mul_eq_one_add_sq_iff (n k : ℕ) :
    8 * n + 2 = 1 + (2 * k + 1) ^ 2 ↔ n = triNat k := by
  have h := eight_mul_triNat_add_one k
  omega

private lemma eight_mul_eq_two_mul_sq_iff (n k : ℕ) :
    8 * n + 2 = 2 * (2 * k + 1) ^ 2 ↔ n = 2 * triNat k := by
  have h := eight_mul_triNat_add_one k
  omega

private lemma norm_pow_lt_one_succ {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) (m : ℕ) :
    ‖q ^ (m + 1)‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero m)

private lemma norm_natCast_le {𝕜 : Type*} [NormedField 𝕜] (n : ℕ) : ‖(n : 𝕜)‖ ≤ (n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, Nat.cast_succ]
    exact (norm_add_le (n : 𝕜) 1).trans (by simpa using add_le_add_right ih 1)

private lemma norm_intCast_le {𝕜 : Type*} [NormedField 𝕜] (z : ℤ) :
    ‖(z : 𝕜)‖ ≤ (z.natAbs : ℝ) := by
  rcases Int.natAbs_eq z with h | h
  · conv_lhs => rw [h, Int.cast_natCast]
    exact norm_natCast_le z.natAbs
  · conv_lhs => rw [h, Int.cast_neg, Int.cast_natCast, norm_neg]
    exact norm_natCast_le z.natAbs

private lemma summable_nat_add_one_sq_mul_norm_pow {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜}
    (hq : ‖q‖ < 1) : Summable fun n : ℕ ↦ ((n : ℝ) + 1) ^ 2 * ‖q‖ ^ n := by
  have hqn : ‖‖q‖‖ < 1 := by simpa using hq
  have h0 := summable_geometric_of_lt_one (norm_nonneg q) hq
  have h1 : Summable fun n : ℕ ↦ (n : ℝ) * ‖q‖ ^ n := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hqn
  have h2 := summable_pow_mul_geometric_of_norm_lt_one 2 hqn
  refine ((h2.add (h1.mul_left 2)).add h0).congr fun n ↦ ?_
  ring

private lemma summable_norm_one_dim_pow {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜} (hq : ‖q‖ < 1)
    {c : ℕ → 𝕜} (hc : ∀ n, ‖c n‖ ≤ 1) {e : ℕ → ℕ} (he : ∀ n, n ≤ e n) :
    Summable fun n : ℕ ↦ ‖c n * q ^ e n‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (summable_geometric_of_lt_one (norm_nonneg q) hq)
  rw [norm_mul, norm_pow]
  calc ‖c n‖ * ‖q‖ ^ e n
      ≤ 1 * ‖q‖ ^ n := mul_le_mul (hc n)
        (pow_le_pow_of_le_one (norm_nonneg q) hq.le (he n)) (by positivity) zero_le_one
    _ = ‖q‖ ^ n := one_mul _

private lemma summable_norm_two_dim_pow {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜} (hq : ‖q‖ < 1)
    {c : ℕ × ℕ → 𝕜} (hc : ∀ p, ‖c p‖ ≤ 1) {e : ℕ × ℕ → ℕ} (he : ∀ p, p.1 + p.2 ≤ e p) :
    Summable fun p : ℕ × ℕ ↦ ‖c p * q ^ e p‖ := by
  have hg := summable_geometric_of_lt_one (norm_nonneg q) hq
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_)
    (hg.mul_of_nonneg hg (fun _ ↦ by positivity) (fun _ ↦ by positivity))
  rw [norm_mul, norm_pow]
  calc ‖c p‖ * ‖q‖ ^ e p
      ≤ 1 * ‖q‖ ^ (p.1 + p.2) := mul_le_mul (hc p)
        (pow_le_pow_of_le_one (norm_nonneg q) hq.le (he p)) (by positivity) zero_le_one
    _ = ‖q‖ ^ p.1 * ‖q‖ ^ p.2 := by rw [one_mul, pow_add]

private lemma summable_norm_one_dim_unit_pow {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜} (hq : ‖q‖ < 1)
    {e : ℕ → ℕ} (he : ∀ n, n ≤ e n) : Summable fun n : ℕ ↦ ‖q ^ e n‖ := by
  simpa only [one_mul] using
    summable_norm_one_dim_pow hq (c := fun _ ↦ (1 : 𝕜)) (fun _ ↦ by simp) he

private lemma summable_norm_two_dim_unit_pow {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜} (hq : ‖q‖ < 1)
    {e : ℕ × ℕ → ℕ} (he : ∀ p, p.1 + p.2 ≤ e p) : Summable fun p : ℕ × ℕ ↦ ‖q ^ e p‖ := by
  simpa only [one_mul] using
    summable_norm_two_dim_pow hq (c := fun _ ↦ (1 : 𝕜)) (fun _ ↦ by simp) he

private lemma summable_tsum_snd_of_norm {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {f : ℕ × ℕ → 𝕜} (hf : Summable fun p : ℕ × ℕ ↦ ‖f p‖) :
    Summable fun r : ℕ ↦ ∑' n : ℕ, f (r, n) := by
  obtain ⟨hrow, houter⟩ := (summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mp hf
  exact Summable.of_norm_bounded houter fun r ↦ norm_tsum_le_tsum_norm (hrow r)

private def boolProdNatEquivNatParity : Bool × ℕ ≃ ℕ where
  toFun p := 2 * p.2 + cond p.1 1 0
  invFun n := (n % 2 == 1, n / 2)
  left_inv := by
    rintro ⟨_ | _, k⟩
    · have hm : (2 * k) % 2 = 0 := by omega
      have hd : (2 * k) / 2 = k := by omega
      simp only [Bool.cond_false, add_zero, hm, hd]
      rfl
    · have hm : (2 * k + 1) % 2 = 1 := by omega
      have hd : (2 * k + 1) / 2 = k := by omega
      simp only [Bool.cond_true, hm, hd]
      rfl
  right_inv n := by
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h] <;> omega

private lemma tsum_even_add_odd_of_norm {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {f : ℕ → 𝕜} (hf : Summable fun n : ℕ ↦ ‖f n‖) :
    (∑' n : ℕ, f n) = (∑' k : ℕ, f (2 * k)) + ∑' k : ℕ, f (2 * k + 1) := by
  have hinj₀ : Function.Injective (fun k : ℕ ↦ 2 * k) :=
    fun a b (h : 2 * a = 2 * b) ↦ by omega
  have hinj₁ : Function.Injective (fun k : ℕ ↦ 2 * k + 1) :=
    fun a b (h : 2 * a + 1 = 2 * b + 1) ↦ by omega
  have hs₀ : Summable fun k : ℕ ↦ f (2 * k) := (hf.comp_injective hinj₀).of_norm
  have hs₁ : Summable fun k : ℕ ↦ f (2 * k + 1) := (hf.comp_injective hinj₁).of_norm
  let fEven : Bool × ℕ → 𝕜 := fun p ↦ if p.1 = false then f (2 * p.2) else 0
  let fOdd : Bool × ℕ → 𝕜 := fun p ↦ if p.1 = true then f (2 * p.2 + 1) else 0
  have hadd : ∀ p : Bool × ℕ, f (boolProdNatEquivNatParity p) = fEven p + fOdd p := by
    rintro ⟨_ | _, k⟩ <;> simp [fEven, fOdd, boolProdNatEquivNatParity]
  have hi₀ : Function.Injective (fun k : ℕ ↦ (false, k)) := fun _ _ h ↦ (Prod.mk.inj h).2
  have hsupp₀ : ∀ p : Bool × ℕ, p ∉ Set.range (fun k : ℕ ↦ (false, k)) → fEven p = 0 := by
    rintro ⟨_ | _, k⟩ hp
    · exact (hp ⟨k, rfl⟩).elim
    · rfl
  have hi₁ : Function.Injective (fun k : ℕ ↦ (true, k)) := fun _ _ h ↦ (Prod.mk.inj h).2
  have hsupp₁ : ∀ p : Bool × ℕ, p ∉ Set.range (fun k : ℕ ↦ (true, k)) → fOdd p = 0 := by
    rintro ⟨_ | _, k⟩ hp
    · rfl
    · exact (hp ⟨k, rfl⟩).elim
  have hse : Summable fEven := (hi₀.summable_iff hsupp₀).mp hs₀
  have hso : Summable fOdd := (hi₁.summable_iff hsupp₁).mp hs₁
  rw [← boolProdNatEquivNatParity.tsum_eq f, tsum_congr hadd, hse.tsum_add hso,
    ← hi₀.tsum_eq (fun p hp ↦ by_contra fun h ↦ hp (hsupp₀ p h)),
    ← hi₁.tsum_eq (fun p hp ↦ by_contra fun h ↦ hp (hsupp₁ p h))]
  simp [fEven, fOdd]

private lemma qPochhammer_neg_mul_odd_succ {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜}
    (hq : ‖q‖ < 1) (m : ℕ) :
    qPochhammer (-q) q m * qPochhammer q (q ^ 2) (m + 1) =
      qPochhammer (q ^ (m + 1)) q (m + 1) := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one_succ hq 1
  have h_neg :
      qPochhammerInf (-q) q = qPochhammer (-q) q m * qPochhammerInf (-q ^ (m + 1)) q := by
    simpa only [neg_mul, ← pow_succ'] using TauCeti.qPochhammerInf_eq_qPochhammer_mul hq (-q) m
  have h_odd : qPochhammerInf q (q ^ 2) =
      qPochhammer q (q ^ 2) (m + 1) * qPochhammerInf (q ^ (2 * m + 3)) (q ^ 2) := by
    have h := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq2 q (m + 1)
    rwa [← pow_mul, ← pow_succ', show 2 * (m + 1) + 1 = 2 * m + 3 by omega] at h
  have h_euler := QCalculus.qPochhammerInf_neg_mul_odd_eq_one hq
  have h_sq : qPochhammerInf (q ^ (2 * m + 2)) (q ^ 2) =
      qPochhammerInf (q ^ (m + 1)) q * qPochhammerInf (-q ^ (m + 1)) q := by
    have h := QCalculus.qPochhammerInf_sq_eq_mul_neg (q ^ (m + 1)) hq
    rwa [← pow_mul, show (m + 1) * 2 = 2 * m + 2 by omega] at h
  have h_eo : qPochhammerInf (q ^ (2 * m + 2)) q =
      qPochhammerInf (q ^ (2 * m + 2)) (q ^ 2) * qPochhammerInf (q ^ (2 * m + 3)) (q ^ 2) := by
    simpa only [← pow_succ] using QCalculus.qPochhammerInf_eq_mul_even_odd (q ^ (2 * m + 2)) hq
  have h_shift : qPochhammerInf (q ^ (m + 1)) q =
      qPochhammer (q ^ (m + 1)) q (m + 1) * qPochhammerInf (q ^ (2 * m + 2)) q := by
    have h := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq (q ^ (m + 1)) (m + 1)
    rwa [← pow_add, show m + 1 + (m + 1) = 2 * m + 2 by omega] at h
  have h_ineg : qPochhammerInf (-q ^ (m + 1)) q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq
      (by rw [norm_neg]; exact norm_pow_lt_one_succ hq m)
  have h_i2m3 : qPochhammerInf (q ^ (2 * m + 3)) (q ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 (norm_pow_lt_one_succ hq (2 * m + 2))
  have h_ipos : qPochhammerInf (q ^ (m + 1)) q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (norm_pow_lt_one_succ hq m)
  refine mul_right_cancel₀ (mul_ne_zero (mul_ne_zero h_ineg h_i2m3) h_ipos) ?_
  calc qPochhammer (-q) q m * qPochhammer q (q ^ 2) (m + 1) *
          (qPochhammerInf (-q ^ (m + 1)) q * qPochhammerInf (q ^ (2 * m + 3)) (q ^ 2) *
            qPochhammerInf (q ^ (m + 1)) q)
      = (qPochhammer (-q) q m * qPochhammerInf (-q ^ (m + 1)) q) *
          (qPochhammer q (q ^ 2) (m + 1) * qPochhammerInf (q ^ (2 * m + 3)) (q ^ 2)) *
          qPochhammerInf (q ^ (m + 1)) q := by ring
    _ = qPochhammerInf (-q) q * qPochhammerInf q (q ^ 2) *
          qPochhammerInf (q ^ (m + 1)) q := by rw [← h_neg, ← h_odd]
    _ = qPochhammerInf (q ^ (m + 1)) q := by rw [h_euler, one_mul]
    _ = qPochhammer (q ^ (m + 1)) q (m + 1) *
          ((qPochhammerInf (q ^ (m + 1)) q * qPochhammerInf (-q ^ (m + 1)) q) *
            qPochhammerInf (q ^ (2 * m + 3)) (q ^ 2)) := by
          conv_lhs => rw [h_shift, h_eo, h_sq]
    _ = qPochhammer (q ^ (m + 1)) q (m + 1) *
          (qPochhammerInf (-q ^ (m + 1)) q * qPochhammerInf (q ^ (2 * m + 3)) (q ^ 2) *
            qPochhammerInf (q ^ (m + 1)) q) := by ring

private lemma summable_slater_lhs_term {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦
      q ^ (2 * (n + 1)) * qPochhammer (-q) q n * qPochhammer q (q ^ 2) (n + 1) /
        qPochhammer q q (n + 1) ^ 3 := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one_succ hq 1
  have hqq := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  let Cq : ℝ := (1 + ‖q‖) * Real.exp (‖q‖ / (1 - ‖q‖)) / ‖qPochhammerInf q q‖
  let K : ℝ := Real.exp (‖-q‖ / (1 - ‖q‖)) * Real.exp (‖q‖ / (1 - ‖q ^ 2‖)) * Cq ^ 3
  refine Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left K)
  rw [div_eq_mul_inv, ← inv_pow, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow]
  have b1 := QCalculus.norm_qPochhammer_le_exp (-q) hq n
  have b2 := QCalculus.norm_qPochhammer_le_exp q hq2 (n + 1)
  have b3 := QCalculus.norm_inv_qPochhammer_le hq hqq (n + 1)
  have bq : ‖q‖ ^ (2 * (n + 1)) ≤ ‖q‖ ^ n :=
    pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega)
  dsimp only [K, Cq]
  calc ‖q‖ ^ (2 * (n + 1)) * ‖qPochhammer (-q) q n‖ * ‖qPochhammer q (q ^ 2) (n + 1)‖ *
        ‖(qPochhammer q q (n + 1))⁻¹‖ ^ 3
      ≤ ‖q‖ ^ n * Real.exp (‖-q‖ / (1 - ‖q‖)) * Real.exp (‖q‖ / (1 - ‖q ^ 2‖)) *
          ((1 + ‖q‖) * Real.exp (‖q‖ / (1 - ‖q‖)) / ‖qPochhammerInf q q‖) ^ 3 := by gcongr
    _ = _ := by ring

end PrivateHelpers

/-! ### Conjugate-Bailey Specialization to Slater's Bailey Pair and Section 8 Identities -/

/-- Specialization of the conjugate-Bailey identity to Slater's Bailey
pair relative to `1` at `a = -1`, establishing Equation `(8.2)`. -/
theorem tsum_slater_conj_bailey {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] [CharZero 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    qPochhammerInf q q ^ 3 / 2 +
      qPochhammerInf q q ^ 3 *
        (∑' n : ℕ, q ^ (2 * (n + 1)) * qPochhammer (-q) q n *
          qPochhammer q (q ^ 2) (n + 1) / qPochhammer q q (n + 1) ^ 3) =
      (1 / 2 : 𝕜) * (∑' n : ℕ, (1 - q ^ (2 * n + 1)) * q ^ (2 * n ^ 2 + n)) -
        ∑' r : ℕ, ∑' n : ℕ,
          (1 - q ^ (r + 1)) * (1 - q ^ (r + 2 * n + 2)) *
            q ^ (2 * n ^ 2 + 2 * n * (r + 1) + (r + 1) ^ 2 + n) := by
  have hpair : QCalculus.IsBaileyPair ((-1 : 𝕜) ^ 2) q (slaterBaileyAlpha q)
      (slaterBaileyBeta q) := by
    rw [neg_one_sq]
    exact isBaileyPair_slater hq0 fun m ↦ QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq m
  have ha : (-1 : 𝕜) ≠ 1 := fun h ↦ (two_ne_zero : (2 : 𝕜) ≠ 0) (by linear_combination -h)
  have ha2q : qPochhammerInf ((-1 : 𝕜) ^ 2 * q) q ≠ 0 := by
    rw [neg_one_sq, one_mul]
    exact TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have hcb := congrArg (· / 2)
    (tsum_conj_bailey hpair hq ha ha2q (summable_norm_slaterBaileyAlpha hq))
  let g : ℕ → 𝕜 := fun n ↦
    q ^ (2 * (n + 1)) * qPochhammer (-q) q n * qPochhammer q (q ^ 2) (n + 1) /
      qPochhammer q q (n + 1) ^ 3
  have hg_sum : Summable g := summable_slater_lhs_term hq
  let f : ℕ → 𝕜 := fun n ↦
    q ^ n * qPochhammer (-1) q n * qPochhammer ((-1 : 𝕜) ^ 2 * q) (q ^ 2) n /
      qPochhammer (-(-1 : 𝕜) * q) q n * slaterBaileyBeta q n
  have hf_succ (n : ℕ) : f (n + 1) = 2 * g n := by
    dsimp only [f, g]
    rw [neg_one_sq, one_mul, neg_neg, one_mul, slaterBaileyBeta_def,
      qPochhammer_succ_left (-1 : 𝕜) q n, neg_one_mul,
      show (1 - (-1 : 𝕜)) = 2 by ring, show (2 * (n + 1)) = (n + 1) + (n + 1) by omega,
      pow_add q (n + 1) (n + 1)]
    ring
  have hf_sum : Summable f :=
    (summable_nat_add_iff 1).mp ((hg_sum.mul_left 2).congr fun n ↦ (hf_succ n).symm)
  have hf_tsum : (∑' n : ℕ, f n) = 1 + 2 * ∑' n : ℕ, g n := by
    rw [hf_sum.tsum_eq_zero_add, show f 0 = 1 by simp [f],
      tsum_congr hf_succ, tsum_mul_left]
  have hlhs : qPochhammerInf q q * qPochhammerInf (-(-1 : 𝕜) * q) q ^ 2 * (∑' n : ℕ, f n) / 2 =
      qPochhammerInf q q ^ 3 / 2 + qPochhammerInf q q ^ 3 * ∑' n : ℕ, g n := by
    rw [neg_neg, one_mul, show qPochhammerInf q q * qPochhammerInf q q ^ 2 =
        qPochhammerInf q q ^ 3 by ring, hf_tsum]
    field_simp [(two_ne_zero : (2 : 𝕜) ≠ 0)]
  let h : ℕ → ℕ → 𝕜 := fun r n ↦
    (1 + (-1 : 𝕜) * q ^ (r + 2 * n + 1)) / (1 - (-1 : 𝕜) * q ^ r) *
      (-1 : 𝕜) ^ (2 * n) * q ^ (2 * n ^ 2 + 2 * n * r + n + r) * slaterBaileyAlpha q r
  set Cinv : ℝ := max ‖(2 : 𝕜)⁻¹‖ ((1 - ‖q‖)⁻¹)
  have hCinv : ∀ r : ℕ, ‖(1 - (-1 : 𝕜) * q ^ r)⁻¹‖ ≤ Cinv := fun r ↦ by
    cases r with
    | zero =>
      rw [pow_zero, mul_one, show (1 - (-1 : 𝕜)) = 2 by ring]
      exact le_max_left _ _
    | succ k =>
      have hlb : 1 - ‖q‖ ≤ ‖(1 : 𝕜) - (-1 : 𝕜) * q ^ (k + 1)‖ := by
        rw [neg_one_mul, sub_neg_eq_add]
        have h1 : 1 - ‖q ^ (k + 1)‖ ≤ ‖(1 : 𝕜) + q ^ (k + 1)‖ := by
          simpa only [norm_one, norm_neg, sub_neg_eq_add] using
            norm_sub_norm_le (1 : 𝕜) (-(q ^ (k + 1)))
        have h2 : ‖q ^ (k + 1)‖ ≤ ‖q‖ := by
          rw [norm_pow, pow_succ']
          exact mul_le_of_le_one_right (norm_nonneg q) (pow_le_one₀ (norm_nonneg q) hq.le)
        linarith
      rw [norm_inv]
      exact (inv_anti₀ (sub_pos.mpr hq) hlb).trans (le_max_right _ _)
  have hh_norm : Summable fun p : ℕ × ℕ ↦ ‖h p.1 p.2‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun ⟨r, n⟩ ↦ ?_)
      (((summable_norm_slaterBaileyAlpha hq).mul_of_nonneg
        (summable_geometric_of_lt_one (norm_nonneg q) hq)
        (fun _ ↦ by positivity) (fun _ ↦ by positivity)).mul_left (2 * Cinv))
    dsimp only [h]
    rw [div_eq_mul_inv, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow]
    have hnum : ‖1 + (-1 : 𝕜) * q ^ (r + 2 * n + 1)‖ ≤ 2 := (norm_add_le 1 _).trans <| by
      rw [norm_one, norm_mul, norm_neg, norm_one, one_mul, norm_pow]
      linarith [pow_le_one₀ (norm_nonneg q) hq.le (n := r + 2 * n + 1)]
    have hsign : ‖(-1 : 𝕜)‖ ^ (2 * n) = 1 := by rw [norm_neg, norm_one, one_pow]
    have hqpow : ‖q‖ ^ (2 * n ^ 2 + 2 * n * r + n + r) ≤ ‖q‖ ^ r * ‖q‖ ^ n := by
      rw [← pow_add]; exact pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega)
    have hi := hCinv r
    rw [hsign]
    calc ‖1 + (-1 : 𝕜) * q ^ (r + 2 * n + 1)‖ * ‖(1 - (-1 : 𝕜) * q ^ r)⁻¹‖ *
          1 * ‖q‖ ^ (2 * n ^ 2 + 2 * n * r + n + r) * ‖slaterBaileyAlpha q r‖
        ≤ 2 * Cinv * 1 * (‖q‖ ^ r * ‖q‖ ^ n) * ‖slaterBaileyAlpha q r‖ := by gcongr
      _ = 2 * Cinv * (‖slaterBaileyAlpha q r‖ * ‖q‖ ^ r * ‖q‖ ^ n) := by ring
  have hh_outer : Summable fun r : ℕ ↦ ∑' n : ℕ, h r n := summable_tsum_snd_of_norm hh_norm
  have hr0 (n : ℕ) : h 0 n = (1 / 2 : 𝕜) * ((1 - q ^ (2 * n + 1)) * q ^ (2 * n ^ 2 + n)) := by
    dsimp only [h]
    rw [pow_zero, mul_one, zero_add, mul_zero, add_zero, slaterBaileyAlpha_zero,
      mul_one, neg_one_mul, ← sub_eq_add_neg, show 1 - (-1 : 𝕜) = 2 by ring,
      pow_mul, neg_one_sq, one_pow]
    ring
  have hr_succ (r n : ℕ) :
      h (r + 1) n = -((1 - q ^ (r + 1)) * (1 - q ^ (r + 2 * n + 2)) *
        q ^ (2 * n ^ 2 + 2 * n * (r + 1) + (r + 1) ^ 2 + n)) := by
    dsimp only [h]
    have hqr_ne : q ^ (r + 1) ≠ 0 := pow_ne_zero (r + 1) hq0
    have h1qr : 1 + q ^ (r + 1) ≠ 0 := fun hz ↦ by
      have h1 : ‖q ^ (r + 1)‖ = ‖(-1 : 𝕜)‖ := congrArg norm (eq_neg_of_add_eq_zero_right hz)
      rw [norm_neg, norm_one] at h1
      linarith [norm_pow_lt_one_succ hq r]
    rw [slaterBaileyAlpha_succ_eq_sub hq0 r]
    simp_rw [neg_one_mul]
    rw [← sub_eq_add_neg, sub_neg_eq_add,
      show r + 1 + 2 * n + 1 = r + 2 * n + 2 by omega, pow_mul, neg_one_sq, one_pow, mul_one]
    have hexp1 : q ^ (2 * n ^ 2 + 2 * n * (r + 1) + n + (r + 1)) *
        q ^ ((r + 1) ^ 2 + (r + 1)) =
        (q ^ (r + 1)) ^ 2 * q ^ (2 * n ^ 2 + 2 * n * (r + 1) + (r + 1) ^ 2 + n) := by
      rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
    have hexp2 : q ^ (2 * n ^ 2 + 2 * n * (r + 1) + n + (r + 1)) * q ^ (r ^ 2 + r) =
        q ^ (2 * n ^ 2 + 2 * n * (r + 1) + (r + 1) ^ 2 + n) := by
      rw [← pow_add]; congr 1; ring
    field_simp [h1qr]
    linear_combination (1 - q ^ (r + 2 * n + 2)) * (hexp1 - hexp2)
  have hrhs : (1 - (-1 : 𝕜)) * (∑' r : ℕ, ∑' n : ℕ, h r n) / 2 =
      (1 / 2 : 𝕜) * (∑' n : ℕ, (1 - q ^ (2 * n + 1)) * q ^ (2 * n ^ 2 + n)) -
        ∑' r : ℕ, ∑' n : ℕ,
          (1 - q ^ (r + 1)) * (1 - q ^ (r + 2 * n + 2)) *
            q ^ (2 * n ^ 2 + 2 * n * (r + 1) + (r + 1) ^ 2 + n) := by
    have h2div : (1 - (-1 : 𝕜)) * (∑' r : ℕ, ∑' n : ℕ, h r n) / 2 = ∑' r : ℕ, ∑' n : ℕ, h r n := by
      rw [show 1 - (-1 : 𝕜) = 2 by ring, mul_div_cancel_left₀ _ (two_ne_zero : (2 : 𝕜) ≠ 0)]
    rw [h2div, hh_outer.tsum_eq_zero_add, tsum_congr hr0, tsum_mul_left,
      tsum_congr (fun r ↦ tsum_congr (hr_succ r)),
      tsum_congr (fun r ↦ tsum_neg), tsum_neg, sub_eq_add_neg]
  exact hlhs.symm.trans (hcb.trans hrhs)

private lemma slater_qPochhammer_eq_D'_series {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    qPochhammerInf q q ^ 3 *
        (∑' n : ℕ, q ^ (2 * (n + 1)) * qPochhammer (-q) q n *
          qPochhammer q (q ^ 2) (n + 1) / qPochhammer q q (n + 1) ^ 3) =
      ∑' m : ℕ, q ^ (2 * (m + 1)) * qPochhammerInf (q ^ (m + 2)) q ^ 3 *
        qPochhammer (q ^ (m + 1)) q (m + 1) := by
  rw [← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  have hfac : qPochhammerInf q q = qPochhammer q q (m + 1) * qPochhammerInf (q ^ (m + 2)) q := by
    simpa only [← pow_succ'] using TauCeti.qPochhammerInf_eq_qPochhammer_mul hq q (m + 1)
  have hqq_ne := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq (m + 1)
  rw [hfac, mul_pow, ← qPochhammer_neg_mul_odd_succ hq m]
  field_simp [hqq_ne]

private lemma tsum_D'_eq_triangular_charZero {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    [CharZero 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (D' (n + 1) : 𝕜) * q ^ (n + 1)) =
      2 * (∑' r : ℕ, ∑' n : ℕ, (-1 : 𝕜) ^ n *
          q ^ (triNat r + triNat (r + n))) -
        (∑' n : ℕ, (-1 : 𝕜) ^ n * (n + 1 : 𝕜) * q ^ triNat n) -
        ∑' n : ℕ, q ^ (2 * triNat n) := by
  by_cases hq0 : q = 0
  · subst hq0
    have h1 : (∑' r : ℕ, ∑' n : ℕ, (-1 : 𝕜) ^ n *
        (0 : 𝕜) ^ (triNat r + triNat (r + n))) = 1 := by
      have h0 : (∑' n : ℕ, (-1 : 𝕜) ^ n * (0 : 𝕜) ^ (triNat 0 + triNat (0 + n))) = 1 := by
        rw [tsum_eq_single 0]
        · simp [triNat]
        · intro n hn
          rw [zero_add, triNat, zero_mul, Nat.zero_div, zero_add,
            zero_pow ((triNat_eq_zero_iff n).not.mpr hn), mul_zero]
      rw [tsum_eq_single 0]
      · exact h0
      · intro r hr
        refine (tsum_congr fun n ↦ ?_).trans tsum_zero
        have hpos : triNat r + triNat (r + n) ≠ 0 := by
          have := (triNat_eq_zero_iff r).not.mpr hr; omega
        rw [zero_pow hpos, mul_zero]
    have h2 : (∑' n : ℕ, (-1 : 𝕜) ^ n * (n + 1 : 𝕜) * (0 : 𝕜) ^ triNat n) = 1 := by
      rw [tsum_eq_single 0]
      · simp [triNat]
      · intro n hn; rw [zero_pow ((triNat_eq_zero_iff n).not.mpr hn), mul_zero]
    have h3 : (∑' n : ℕ, (0 : 𝕜) ^ (2 * triNat n)) = 1 := by
      rw [tsum_eq_single 0]
      · simp [triNat]
      · intro n hn
        have hpos : 2 * triNat n ≠ 0 := by
          have := (triNat_eq_zero_iff n).not.mpr hn; omega
        rw [zero_pow hpos]
    simp only [zero_pow (Nat.succ_ne_zero _), mul_zero, tsum_zero, h1, h2, h3]
    ring
  have hs_E : Summable fun n : ℕ ↦ q ^ triNat (2 * n) :=
    (summable_norm_one_dim_unit_pow hq fun n ↦ by linarith [le_triNat (2 * n)]).of_norm
  have hs_O : Summable fun n : ℕ ↦ q ^ triNat (2 * n + 1) :=
    (summable_norm_one_dim_unit_pow hq fun n ↦ by linarith [le_triNat (2 * n + 1)]).of_norm
  have hs_D : Summable fun n : ℕ ↦ q ^ (2 * triNat n) :=
    (summable_norm_one_dim_unit_pow hq fun n ↦ by linarith [le_triNat n]).of_norm
  have hn_Se : Summable fun p : ℕ × ℕ ↦ ‖q ^ (triNat p.1 + triNat (p.1 + 2 * p.2))‖ :=
    summable_norm_two_dim_unit_pow hq fun p ↦ by
      linarith [le_triNat p.1, le_triNat (p.1 + 2 * p.2)]
  have hn_So : Summable fun p : ℕ × ℕ ↦ ‖q ^ (triNat p.1 + triNat (p.1 + 2 * p.2 + 1))‖ :=
    summable_norm_two_dim_unit_pow hq fun p ↦ by
      linarith [le_triNat p.1, le_triNat (p.1 + 2 * p.2 + 1)]
  have hn_S2 : Summable fun p : ℕ × ℕ ↦ ‖q ^ (triNat (p.1 + 1) + triNat (p.1 + 2 * p.2 + 2))‖ :=
    summable_norm_two_dim_unit_pow hq fun p ↦ by
      linarith [le_triNat (p.1 + 1), le_triNat (p.1 + 2 * p.2 + 2)]
  have hn_S3 : Summable fun p : ℕ × ℕ ↦ ‖q ^ (triNat (p.1 + 1) + triNat (p.1 + 2 * p.2 + 1))‖ :=
    summable_norm_two_dim_unit_pow hq fun p ↦ by
      linarith [le_triNat (p.1 + 1), le_triNat (p.1 + 2 * p.2 + 1)]
  have hn_S4 : Summable fun p : ℕ × ℕ ↦ ‖q ^ (triNat p.1 + triNat (p.1 + 2 * p.2 + 2))‖ :=
    summable_norm_two_dim_unit_pow hq fun p ↦ by
      linarith [le_triNat p.1, le_triNat (p.1 + 2 * p.2 + 2)]
  have hs_Se := hn_Se.of_norm
  have hs_So := hn_So.of_norm
  have hs_S2 := hn_S2.of_norm
  have hs_S3 := hn_S3.of_norm
  have hs_S4 := hn_S4.of_norm
  let E : 𝕜 := ∑' n : ℕ, q ^ triNat (2 * n)
  let O : 𝕜 := ∑' n : ℕ, q ^ triNat (2 * n + 1)
  let D : 𝕜 := ∑' n : ℕ, q ^ (2 * triNat n)
  let S_even : 𝕜 := ∑' r : ℕ, ∑' n : ℕ, q ^ (triNat r + triNat (r + 2 * n))
  let S_odd : 𝕜 := ∑' r : ℕ, ∑' n : ℕ, q ^ (triNat r + triNat (r + 2 * n + 1))
  let S2 : 𝕜 := ∑' r : ℕ, ∑' n : ℕ, q ^ (triNat (r + 1) + triNat (r + 2 * n + 2))
  let S3 : 𝕜 := ∑' r : ℕ, ∑' n : ℕ, q ^ (triNat (r + 1) + triNat (r + 2 * n + 1))
  let S4 : 𝕜 := ∑' r : ℕ, ∑' n : ℕ, q ^ (triNat r + triNat (r + 2 * n + 2))
  have h_one : (∑' n : ℕ, (1 - q ^ (2 * n + 1)) * q ^ (2 * n ^ 2 + n)) = E - O := by
    have hterm (n : ℕ) : (1 - q ^ (2 * n + 1)) * q ^ (2 * n ^ 2 + n) =
        q ^ triNat (2 * n) - q ^ triNat (2 * n + 1) := by
      rw [sub_mul, one_mul, ← pow_add,
        show 2 * n + 1 + (2 * n ^ 2 + n) = 2 * n ^ 2 + 3 * n + 1 by ring,
        two_mul_n_sq_add_n_eq_triNat, two_mul_n_sq_add_three_n_add_one_eq_triNat]
    rw [tsum_congr hterm, hs_E.tsum_sub hs_O]
  have h_dbl : (∑' r : ℕ, ∑' n : ℕ, (1 - q ^ (r + 1)) * (1 - q ^ (r + 2 * n + 2)) *
      q ^ (2 * n ^ 2 + 2 * n * (r + 1) + (r + 1) ^ 2 + n)) = (S_odd + S2) - (S3 + S4) := by
    have h_exp (r n : ℕ) :
        (1 - q ^ (r + 1)) * (1 - q ^ (r + 2 * n + 2)) *
          q ^ (2 * n ^ 2 + 2 * n * (r + 1) + (r + 1) ^ 2 + n) =
          (q ^ (triNat r + triNat (r + 2 * n + 1)) +
            q ^ (triNat (r + 1) + triNat (r + 2 * n + 2))) -
          (q ^ (triNat (r + 1) + triNat (r + 2 * n + 1)) +
            q ^ (triNat r + triNat (r + 2 * n + 2))) := by
      set eB : ℕ := 2 * n ^ 2 + 2 * n * (r + 1) + (r + 1) ^ 2 + n
      have hB1 : q ^ eB = q ^ (triNat r + triNat (r + 2 * n + 1)) := by
        dsimp only [eB]; rw [exp_E1_eq_triNat]
      have hB2 : q ^ eB * q ^ (r + 1) * q ^ (r + 2 * n + 2) =
          q ^ (triNat (r + 1) + triNat (r + 2 * n + 2)) := by
        dsimp only [eB]; rw [← pow_add, ← pow_add, exp_E2_eq_triNat]
      have hB3 : q ^ eB * q ^ (r + 1) = q ^ (triNat (r + 1) + triNat (r + 2 * n + 1)) := by
        dsimp only [eB]; rw [← pow_add, exp_E3_eq_triNat]
      have hB4 : q ^ eB * q ^ (r + 2 * n + 2) = q ^ (triNat r + triNat (r + 2 * n + 2)) := by
        dsimp only [eB]; rw [← pow_add, exp_E4_eq_triNat]
      linear_combination hB1 + hB2 - hB3 - hB4
    have hp := ((hs_So.add hs_S2).sub (hs_S3.add hs_S4)).tsum_prod
    rw [tsum_congr fun r ↦ tsum_congr (h_exp r), ← hp,
      (hs_So.add hs_S2).tsum_sub (hs_S3.add hs_S4), hs_So.tsum_add hs_S2,
      hs_S3.tsum_add hs_S4, hs_So.tsum_prod, hs_S2.tsum_prod, hs_S3.tsum_prod, hs_S4.tsum_prod]
  have hS_odd : S_odd = O + S2 := by
    rw [show S_odd = _ from (summable_tsum_snd_of_norm hn_So).tsum_eq_zero_add]
    congr 1
    · refine tsum_congr fun n ↦ ?_; simp [triNat]
    · refine tsum_congr fun r ↦ tsum_congr fun n ↦ ?_
      rw [show r + 1 + 2 * n + 1 = r + 2 * n + 2 by omega]
  have hSe_r : S_even = E + S3 := by
    rw [show S_even = _ from (summable_tsum_snd_of_norm hn_Se).tsum_eq_zero_add]
    congr 1
    · refine tsum_congr fun n ↦ ?_; simp [triNat]
    · refine tsum_congr fun r ↦ tsum_congr fun n ↦ ?_
      rw [show r + 1 + 2 * n = r + 2 * n + 1 by omega]
  have hSe_n : S_even = D + S4 := by
    have h_inner (r : ℕ) : (∑' n : ℕ, q ^ (triNat r + triNat (r + 2 * n))) =
        q ^ (2 * triNat r) + ∑' n : ℕ, q ^ (triNat r + triNat (r + 2 * n + 2)) := by
      rw [(hs_Se.prod_factor r).tsum_eq_zero_add]
      dsimp only
      rw [mul_zero, add_zero, ← two_mul]
      congr 1
    rw [show S_even = _ from tsum_congr h_inner, hs_D.tsum_add (summable_tsum_snd_of_norm hn_S4)]
  have h_alt2 : (∑' r : ℕ, ∑' n : ℕ, (-1 : 𝕜) ^ n * q ^ (triNat r + triNat (r + n))) =
      S_even - S_odd := by
    have hrow (r : ℕ) : (∑' n : ℕ, (-1 : 𝕜) ^ n * q ^ (triNat r + triNat (r + n))) =
        (∑' n : ℕ, q ^ (triNat r + triNat (r + 2 * n))) -
          ∑' n : ℕ, q ^ (triNat r + triNat (r + 2 * n + 1)) := by
      have hnorm : Summable fun n : ℕ ↦ ‖(-1 : 𝕜) ^ n * q ^ (triNat r + triNat (r + n))‖ :=
        summable_norm_one_dim_pow hq (fun _ ↦ by simp) fun n ↦ by
          linarith [le_triNat r, le_triNat (r + n)]
      rw [tsum_even_add_odd_of_norm hnorm]
      have hev : (∑' k : ℕ, (-1 : 𝕜) ^ (2 * k) * q ^ (triNat r + triNat (r + 2 * k))) =
          ∑' k : ℕ, q ^ (triNat r + triNat (r + 2 * k)) :=
        tsum_congr fun k ↦ by rw [pow_mul, neg_one_sq, one_pow, one_mul]
      have hodd : (∑' k : ℕ, (-1 : 𝕜) ^ (2 * k + 1) *
          q ^ (triNat r + triNat (r + (2 * k + 1)))) =
          -∑' k : ℕ, q ^ (triNat r + triNat (r + 2 * k + 1)) := by
        rw [← tsum_neg]
        exact tsum_congr fun k ↦ by
          rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one, neg_one_mul,
            show r + (2 * k + 1) = r + 2 * k + 1 by omega]
      rw [hev, hodd, sub_eq_add_neg]
    rw [tsum_congr hrow,
      (summable_tsum_snd_of_norm hn_Se).tsum_sub (summable_tsum_snd_of_norm hn_So)]
  have h_alt1 : (∑' n : ℕ, (-1 : 𝕜) ^ n * q ^ triNat n) = E - O := by
    have hnorm : Summable fun n : ℕ ↦ ‖(-1 : 𝕜) ^ n * q ^ triNat n‖ :=
      summable_norm_one_dim_pow hq (fun _ ↦ by simp) le_triNat
    rw [tsum_even_add_odd_of_norm hnorm]
    have hev : (∑' k : ℕ, (-1 : 𝕜) ^ (2 * k) * q ^ triNat (2 * k)) = E :=
      tsum_congr fun k ↦ by rw [pow_mul, neg_one_sq, one_pow, one_mul]
    have hodd : (∑' k : ℕ, (-1 : 𝕜) ^ (2 * k + 1) * q ^ triNat (2 * k + 1)) = -O := by
      rw [← tsum_neg]
      exact tsum_congr fun k ↦ by
        rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one, neg_one_mul]
    rw [hev, hodd, sub_eq_add_neg]
  have h_jacobi : qPochhammerInf q q ^ 3 / 2 =
      (1 / 2 : 𝕜) * (∑' n : ℕ, (-1 : 𝕜) ^ n * (2 * (n : 𝕜) + 1) * q ^ triNat n) := by
    have htri : (∑' n : ℕ, (-1 : 𝕜) ^ n * (2 * (n : 𝕜) + 1) * q ^ triNat n) =
        ∑' n : ℕ, (-1 : 𝕜) ^ n * (2 * (n : 𝕜) + 1) * q ^ (n * (n + 1) / 2) := rfl
    rw [htri, tsum_jacobi_cube hq]
    ring
  have hs_mid1 : Summable fun n : ℕ ↦ (-1 : 𝕜) ^ n * q ^ triNat n :=
    (summable_norm_one_dim_pow hq (fun _ ↦ by simp) le_triNat).of_norm
  have hs_mid2 : Summable fun n : ℕ ↦ (-1 : 𝕜) ^ n * (2 * (n : 𝕜) + 1) * q ^ triNat n := by
    refine Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      ((summable_nat_add_one_sq_mul_norm_pow hq).mul_left 2)
    rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
    have hbd : ‖2 * (n : 𝕜) + 1‖ ≤ 2 * ((n : ℝ) + 1) ^ 2 := by
      calc ‖2 * (n : 𝕜) + 1‖ ≤ ‖(2 : 𝕜) * (n : 𝕜)‖ + ‖(1 : 𝕜)‖ := norm_add_le _ _
        _ ≤ 2 * (n : ℝ) + 1 := by
          rw [norm_mul, norm_one, show (2 : 𝕜) = ((2 : ℕ) : 𝕜) from rfl]
          gcongr
          · exact (norm_natCast_le 2).trans (by norm_num)
          · exact norm_natCast_le n
        _ ≤ 2 * ((n : ℝ) + 1) ^ 2 := by nlinarith
    calc ‖2 * (n : 𝕜) + 1‖ * ‖q‖ ^ triNat n
        ≤ 2 * ((n : ℝ) + 1) ^ 2 * ‖q‖ ^ n :=
          mul_le_mul hbd (pow_le_pow_of_le_one (norm_nonneg q) hq.le (le_triNat n))
            (by positivity) (by positivity)
      _ = 2 * (((n : ℝ) + 1) ^ 2 * ‖q‖ ^ n) := by ring
  have h_mid_comb : (1 / 2 : 𝕜) * (∑' n : ℕ, (-1 : 𝕜) ^ n * q ^ triNat n) +
      (1 / 2 : 𝕜) * (∑' n : ℕ, (-1 : 𝕜) ^ n * (2 * (n : 𝕜) + 1) * q ^ triNat n) =
      ∑' n : ℕ, (-1 : 𝕜) ^ n * (n + 1 : 𝕜) * q ^ triNat n := by
    rw [← mul_add, ← hs_mid1.tsum_add hs_mid2, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    field_simp [(two_ne_zero : (2 : 𝕜) ≠ 0)]
    ring
  have h82 := tsum_slater_conj_bailey hq hq0
  have h84 := (tsum_D' hq).2.trans (slater_qPochhammer_eq_D'_series hq).symm
  rw [h_one, h_dbl] at h82
  linear_combination h84 + h82 - h_jacobi - 2 * h_alt2 - h_mid_comb +
    hS_odd - hSe_r - hSe_n + (1 / 2 : 𝕜) * h_alt1

section IntegerFormulaHelpers

private def rhsD'₁ (n : ℕ) : ℤ :=
  ∑ r ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
    if 8 * n + 2 = (2 * r + 1) ^ 2 + (2 * r + 1 + 2 * k) ^ 2 then (-1 : ℤ) ^ k else 0

private def rhsD'₂ (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1),
    if 8 * n + 2 = 1 + (2 * k + 1) ^ 2 then (-1 : ℤ) ^ k * (k + 1 : ℤ) else 0

private def rhsD'₃ (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1),
    if 8 * n + 2 = 2 * (2 * k + 1) ^ 2 then 1 else 0

private def rhsD' (n : ℕ) : ℤ := 2 * rhsD'₁ n - rhsD'₂ n - rhsD'₃ n

private lemma rhsD'_zero : rhsD' 0 = 0 := by decide

private lemma rhsD'₂_eval (k : ℕ) : rhsD'₂ (triNat k) = (-1 : ℤ) ^ k * (k + 1 : ℤ) := by
  dsimp only [rhsD'₂]
  rw [Finset.sum_eq_single k]
  · rw [ite_eq_left_iff]; intro h; exact (h ((eight_mul_eq_one_add_sq_iff _ k).mpr rfl)).elim
  · intro j _ hjk
    rw [ite_eq_right_iff]; intro h
    exact (hjk (triNat_injective ((eight_mul_eq_one_add_sq_iff _ j).mp h).symm)).elim
  · intro hk; exact (hk (Finset.mem_range.mpr (Nat.lt_succ_of_le (le_triNat k)))).elim

private lemma rhsD'₂_eq_zero {n : ℕ} (hn : ∀ k : ℕ, n ≠ triNat k) : rhsD'₂ n = 0 :=
  Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun h ↦
    (hn k ((eight_mul_eq_one_add_sq_iff n k).mp h)).elim

private lemma rhsD'₃_eval (k : ℕ) : rhsD'₃ (2 * triNat k) = 1 := by
  dsimp only [rhsD'₃]
  rw [Finset.sum_eq_single k]
  · rw [ite_eq_left_iff]; intro h; exact (h ((eight_mul_eq_two_mul_sq_iff _ k).mpr rfl)).elim
  · intro j _ hjk
    rw [ite_eq_right_iff]; intro h
    have heq := (eight_mul_eq_two_mul_sq_iff _ j).mp h
    exact (hjk (triNat_injective (by omega))).elim
  · intro hk
    have hlt : k < 2 * triNat k + 1 := by have := le_triNat k; omega
    exact (hk (Finset.mem_range.mpr hlt)).elim

private lemma rhsD'₃_eq_zero {n : ℕ} (hn : ∀ k : ℕ, n ≠ 2 * triNat k) : rhsD'₃ n = 0 :=
  Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun h ↦
    (hn k ((eight_mul_eq_two_mul_sq_iff n k).mp h)).elim

private lemma natAbs_rhsD'₁_le (n : ℕ) : (rhsD'₁ n).natAbs ≤ (n + 1) ^ 2 := by
  dsimp only [rhsD'₁]
  calc (∑ r ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
          if 8 * n + 2 = (2 * r + 1) ^ 2 + (2 * r + 1 + 2 * k) ^ 2
          then (-1 : ℤ) ^ k else 0).natAbs
      ≤ ∑ r ∈ Finset.range (n + 1), (∑ k ∈ Finset.range (n + 1),
          if 8 * n + 2 = (2 * r + 1) ^ 2 + (2 * r + 1 + 2 * k) ^ 2
          then (-1 : ℤ) ^ k else 0).natAbs := Int.natAbs_sum_le _ _
    _ ≤ ∑ _r ∈ Finset.range (n + 1), ∑ _k ∈ Finset.range (n + 1), 1 := by
        refine Finset.sum_le_sum fun r _ ↦ (Int.natAbs_sum_le _ _).trans ?_
        refine Finset.sum_le_sum fun k _ ↦ ?_
        split_ifs <;> simp
    _ = (n + 1) ^ 2 := by simp [sq]

private lemma natAbs_rhsD'₂_le (n : ℕ) : (rhsD'₂ n).natAbs ≤ n + 1 := by
  by_cases h : ∃ k : ℕ, n = triNat k
  · obtain ⟨k, rfl⟩ := h
    rw [rhsD'₂_eval, Int.natAbs_mul, Int.natAbs_pow]
    have hkn := le_triNat k
    have habs : ((k + 1 : ℤ)).natAbs = k + 1 := by omega
    simp only [Int.natAbs_neg, Int.natAbs_one, one_pow, one_mul, habs]
    omega
  · push Not at h
    rw [rhsD'₂_eq_zero h]
    simp

private lemma natAbs_rhsD'₃_le (n : ℕ) : (rhsD'₃ n).natAbs ≤ 1 := by
  by_cases h : ∃ k : ℕ, n = 2 * triNat k
  · obtain ⟨k, rfl⟩ := h; rw [rhsD'₃_eval]; simp
  · push Not at h; rw [rhsD'₃_eq_zero h]; simp

private lemma summable_rhsD'_parts {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜}
    (hq : ‖q‖ < 1) :
    (Summable fun n : ℕ ↦ (rhsD'₁ n : 𝕜) * q ^ n) ∧
      (Summable fun n : ℕ ↦ (rhsD'₂ n : 𝕜) * q ^ n) ∧
      (Summable fun n : ℕ ↦ (rhsD'₃ n : 𝕜) * q ^ n) := by
  have hs := summable_nat_add_one_sq_mul_norm_pow hq
  refine ⟨Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun n ↦ ?_) hs,
    Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun n ↦ ?_) hs,
    Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun n ↦ ?_) hs⟩
  · rw [norm_mul, norm_pow]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg q) n)
    exact (norm_intCast_le _).trans (by exact_mod_cast natAbs_rhsD'₁_le n)
  · rw [norm_mul, norm_pow]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg q) n)
    refine (norm_intCast_le _).trans ?_
    have hle : ((rhsD'₂ n).natAbs : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast natAbs_rhsD'₂_le n
    nlinarith
  · rw [norm_mul, norm_pow]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg q) n)
    refine (norm_intCast_le _).trans ?_
    have hle : ((rhsD'₃ n).natAbs : ℝ) ≤ 1 := by exact_mod_cast natAbs_rhsD'₃_le n
    nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

private lemma tsum_rhsD'₁_mul_pow {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜}
    (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (rhsD'₁ n : 𝕜) * q ^ n) =
      ∑' r : ℕ, ∑' k : ℕ, (-1 : 𝕜) ^ k * q ^ (triNat r + triNat (r + k)) := by
  let φ : ℕ × ℕ → ℕ := fun p ↦ triNat p.1 + triNat (p.1 + p.2)
  let g : ℕ × ℕ → 𝕜 := fun p ↦ (-1 : 𝕜) ^ p.2 * q ^ φ p
  let F : ℕ → ℕ × ℕ → 𝕜 := fun n p ↦ if n = φ p then g p else 0
  have hg_sum : Summable g :=
    (summable_norm_two_dim_pow hq (fun _ ↦ by simp) fun p ↦ by
      dsimp only [φ]; linarith [le_triNat p.1, le_triNat (p.1 + p.2)]).of_norm
  have hinj : Function.Injective (fun p : ℕ × ℕ ↦ (φ p, p)) := fun _ _ h ↦ (Prod.mk.inj h).2
  have hsupp : ∀ x : ℕ × (ℕ × ℕ),
      x ∉ Set.range (fun p : ℕ × ℕ ↦ (φ p, p)) → Function.uncurry F x = 0 := by
    rintro ⟨n, p⟩ hx
    dsimp only [Function.uncurry, F]
    exact ite_eq_right_iff.mpr fun hn ↦ (hx ⟨p, Prod.ext hn.symm rfl⟩).elim
  have hF_sum : Summable (Function.uncurry F) :=
    (hinj.summable_iff hsupp).mp (hg_sum.congr fun p ↦ by simp [Function.uncurry, F])
  have hrow : ∀ n : ℕ, (rhsD'₁ n : 𝕜) * q ^ n = ∑' p : ℕ × ℕ, F n p := fun n ↦ by
    have hfin : ∀ p ∉ Finset.range (n + 1) ×ˢ Finset.range (n + 1), F n p = 0 := fun p hp ↦ by
      dsimp only [F]
      refine ite_eq_right_iff.mpr fun hn ↦ (hp (Finset.mem_product.mpr ⟨?_, ?_⟩)).elim
      · exact Finset.mem_range.mpr (by
          dsimp only [φ] at hn
          linarith [le_triNat p.1, le_triNat (p.1 + p.2)])
      · exact Finset.mem_range.mpr (by
          dsimp only [φ] at hn
          linarith [le_triNat p.1, le_triNat (p.1 + p.2)])
    rw [tsum_eq_sum hfin, Finset.sum_product]
    dsimp only [rhsD'₁, F, g, φ]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp_rw [eight_mul_eq_double_sq_iff]
    split_ifs with h
    · rw [h]
    · simp
  rw [tsum_congr hrow, ← hF_sum.tsum_comm]
  have hcol : ∀ p : ℕ × ℕ, (∑' n : ℕ, F n p) = g p := fun p ↦ by
    dsimp only [F]
    exact tsum_ite_eq (φ p) (fun _ ↦ g p)
  rw [tsum_congr hcol, hg_sum.tsum_prod]

private lemma tsum_rhsD'_eq_triangular {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜}
    (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (rhsD' (n + 1) : 𝕜) * q ^ (n + 1)) =
      2 * (∑' r : ℕ, ∑' n : ℕ, (-1 : 𝕜) ^ n * q ^ (triNat r + triNat (r + n))) -
        (∑' n : ℕ, (-1 : 𝕜) ^ n * (n + 1 : 𝕜) * q ^ triNat n) -
        ∑' n : ℕ, q ^ (2 * triNat n) := by
  obtain ⟨hs1, hs2, hs3⟩ := summable_rhsD'_parts hq
  have hs : Summable fun n : ℕ ↦ (rhsD' n : 𝕜) * q ^ n :=
    (((hs1.mul_left 2).sub hs2).sub hs3).congr fun n ↦ by
      dsimp only [rhsD']; push_cast; ring
  have hsplit : (∑' n : ℕ, (rhsD' n : 𝕜) * q ^ n) =
      2 * (∑' n : ℕ, (rhsD'₁ n : 𝕜) * q ^ n) -
        (∑' n : ℕ, (rhsD'₂ n : 𝕜) * q ^ n) -
        ∑' n : ℕ, (rhsD'₃ n : 𝕜) * q ^ n := by
    have hrew : (fun n : ℕ ↦ (rhsD' n : 𝕜) * q ^ n) = fun n ↦
        (2 * ((rhsD'₁ n : 𝕜) * q ^ n) - (rhsD'₂ n : 𝕜) * q ^ n) - (rhsD'₃ n : 𝕜) * q ^ n :=
      funext fun n ↦ by dsimp only [rhsD']; push_cast; ring
    rw [hrew, ((hs1.mul_left 2).sub hs2).tsum_sub hs3, (hs1.mul_left 2).tsum_sub hs2,
      tsum_mul_left]
  rw [← zero_add (∑' n : ℕ, (rhsD' (n + 1) : 𝕜) * q ^ (n + 1)),
    show (0 : 𝕜) = (rhsD' 0 : 𝕜) * q ^ 0 by rw [rhsD'_zero, Int.cast_zero, zero_mul],
    ← hs.tsum_eq_zero_add, hsplit, tsum_rhsD'₁_mul_pow hq]
  congr 1
  · congr 1
    have hbij₂ := triNat_injective.tsum_eq
      (f := fun m : ℕ ↦ (rhsD'₂ m : 𝕜) * q ^ m) fun m hm ↦
      by_contra fun hnot ↦ hm (by
        dsimp only
        rw [rhsD'₂_eq_zero fun k hk ↦ hnot ⟨k, hk.symm⟩, Int.cast_zero, zero_mul])
    rw [← hbij₂]
    refine tsum_congr fun k ↦ ?_
    rw [rhsD'₂_eval]
    push_cast; rfl
  · have hinj₃ : Function.Injective (fun k : ℕ ↦ 2 * triNat k) := fun a b h ↦
      triNat_injective (Nat.mul_left_cancel two_pos h)
    have hbij₃ := hinj₃.tsum_eq (f := fun m : ℕ ↦ (rhsD'₃ m : 𝕜) * q ^ m) fun m hm ↦
      by_contra fun hnot ↦ hm (by
        dsimp only
        rw [rhsD'₃_eq_zero fun k hk ↦ hnot ⟨k, hk.symm⟩, Int.cast_zero, zero_mul])
    rw [← hbij₃]
    refine tsum_congr fun k ↦ ?_
    rw [rhsD'₃_eval, Int.cast_one, one_mul]

private theorem summable_abs_D'_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun n : ℕ ↦ |(D' n : ℝ)| * r ^ n := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    (summable_distinctOverpartitionPairs_mul_pow hr0 hr1)
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hr0 n)
  have hcard_univ : (Finset.univ : Finset (DistinctOverpartitionPair n)).card =
      (distinctOverpartitionPairs n).card := by
    rw [Finset.card_univ, Fintype.card_coe]
  have h0 : (D₀ n : ℝ) ≤ (distinctOverpartitionPairs n).card := by
    rw [← hcard_univ]
    exact Nat.cast_le.mpr (Finset.card_le_card (Finset.subset_univ _))
  have h1 : (D₁ n : ℝ) ≤ (distinctOverpartitionPairs n).card := by
    rw [← hcard_univ]
    exact Nat.cast_le.mpr (Finset.card_le_card (Finset.subset_univ _))
  have h0_nn : (0 : ℝ) ≤ D₀ n := Nat.cast_nonneg _
  have h1_nn : (0 : ℝ) ≤ D₁ n := Nat.cast_nonneg _
  rw [D'_def, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, abs_le]
  exact ⟨by linarith, by linarith⟩

private theorem summable_abs_rhsD'_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun n : ℕ ↦ |(rhsD' n : ℝ)| * r ^ n := by
  have hr_norm : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr0]
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    ((summable_nat_add_one_sq_mul_norm_pow hr_norm).mul_left 4)
  rw [Real.norm_of_nonneg hr0]
  have h1 : |(rhsD'₁ n : ℝ)| ≤ ((n : ℝ) + 1) ^ 2 :=
    (Real.norm_eq_abs _).symm.trans_le
      ((norm_intCast_le (rhsD'₁ n)).trans (by exact_mod_cast natAbs_rhsD'₁_le n))
  have h2 : |(rhsD'₂ n : ℝ)| ≤ ((n : ℝ) + 1) ^ 2 := by
    have habs : |(rhsD'₂ n : ℝ)| ≤ (n : ℝ) + 1 :=
      (Real.norm_eq_abs _).symm.trans_le
        ((norm_intCast_le (rhsD'₂ n)).trans (by exact_mod_cast natAbs_rhsD'₂_le n))
    nlinarith
  have h3 : |(rhsD'₃ n : ℝ)| ≤ ((n : ℝ) + 1) ^ 2 := by
    have habs : |(rhsD'₃ n : ℝ)| ≤ 1 :=
      (Real.norm_eq_abs _).symm.trans_le
        ((norm_intCast_le (rhsD'₃ n)).trans (by exact_mod_cast natAbs_rhsD'₃_le n))
    nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have htri1 := abs_sub (2 * (rhsD'₁ n : ℝ) - (rhsD'₂ n : ℝ)) (rhsD'₃ n : ℝ)
  have htri2 := abs_sub (2 * (rhsD'₁ n : ℝ)) (rhsD'₂ n : ℝ)
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri2
  have htot : |(rhsD' n : ℝ)| ≤ 4 * ((n : ℝ) + 1) ^ 2 := by
    dsimp only [rhsD']; push_cast; linarith
  calc |(rhsD' n : ℝ)| * r ^ n
      ≤ 4 * ((n : ℝ) + 1) ^ 2 * r ^ n := mul_le_mul_of_nonneg_right htot (pow_nonneg hr0 n)
    _ = 4 * (((n : ℝ) + 1) ^ 2 * r ^ n) := by ring

private lemma D'_eq_rhsD' (n : ℕ) : D' n = rhsD' n := by
  refine int_eq_of_tsum_real_pow_eq (fun _ ↦ summable_abs_D'_mul_pow)
    (fun _ ↦ summable_abs_rhsD'_mul_pow) (fun q hq0 hq1 ↦ ?_) n
  have hq_norm : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq0.le]
  have hsD : Summable fun m : ℕ ↦ (D' m : ℝ) * q ^ m :=
    Summable.of_norm ((summable_abs_D'_mul_pow hq0.le hq1).congr fun m ↦ by
      rw [norm_mul, Real.norm_eq_abs, norm_pow, Real.norm_of_nonneg hq0.le])
  have hsR : Summable fun m : ℕ ↦ (rhsD' m : ℝ) * q ^ m :=
    Summable.of_norm ((summable_abs_rhsD'_mul_pow hq0.le hq1).congr fun m ↦ by
      rw [norm_mul, Real.norm_eq_abs, norm_pow, Real.norm_of_nonneg hq0.le])
  rw [hsD.tsum_eq_zero_add, D'_zero, Int.cast_zero, zero_mul, zero_add,
    hsR.tsum_eq_zero_add, rhsD'_zero, Int.cast_zero, zero_mul, zero_add,
    tsum_D'_eq_triangular_charZero hq_norm, tsum_rhsD'_eq_triangular hq_norm]

end IntegerFormulaHelpers

/-- Triangular-number series identity for `∑_{n ≥ 1} D'(n) q^n` over any complete normed field
`𝕜` with `‖q‖ < 1` (combining Equations `(8.2)`–`(8.4)`). -/
theorem tsum_D'_eq_triangular {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜}
    (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (D' (n + 1) : 𝕜) * q ^ (n + 1)) =
      2 * (∑' r : ℕ, ∑' n : ℕ, (-1 : 𝕜) ^ n *
          q ^ (r * (r + 1) / 2 + (r + n) * (r + n + 1) / 2)) -
        (∑' n : ℕ, (-1 : 𝕜) ^ n * (n + 1 : 𝕜) * q ^ (n * (n + 1) / 2)) -
        ∑' n : ℕ, q ^ (2 * (n * (n + 1) / 2)) := by
  have hcongr : (∑' n : ℕ, (D' (n + 1) : 𝕜) * q ^ (n + 1)) =
      ∑' n : ℕ, (rhsD' (n + 1) : 𝕜) * q ^ (n + 1) :=
    tsum_congr fun n ↦ by rw [D'_eq_rhsD']
  exact hcongr.trans (tsum_rhsD'_eq_triangular hq)

/-- Triangular-number series evaluation of the `q`-Pochhammer series for `D'` over any complete
normed field `𝕜` with `‖q‖ < 1` (Equations `(8.3)`–`(8.4)`). -/
theorem tsum_D'_qPochhammer_eq_series {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜}
    (hq : ‖q‖ < 1) :
    (∑' m : ℕ, q ^ (2 * (m + 1)) * qPochhammerInf (q ^ (m + 2)) q ^ 3 *
        qPochhammer (q ^ (m + 1)) q (m + 1)) =
      2 * (∑' r : ℕ, ∑' n : ℕ, (-1 : 𝕜) ^ n *
          q ^ (r * (r + 1) / 2 + (r + n) * (r + n + 1) / 2)) -
        (∑' n : ℕ, (-1 : 𝕜) ^ n * (n + 1 : 𝕜) * q ^ (n * (n + 1) / 2)) -
        ∑' n : ℕ, q ^ (2 * (n * (n + 1) / 2)) :=
  (tsum_D' hq).2.symm.trans (tsum_D'_eq_triangular hq)

/-! ### Theorem 6: Alternating Odd-Square Identities -/

/-- Theorem 6, `q`-Pochhammer series form: over any complete normed field `𝕜`
with `‖q‖ < 1`, evaluating at `q ↦ q^8` and multiplying by `q^2` gives the alternating odd-square
series identity. -/
theorem thm_D'_qPochhammer_tsum {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜}
    (hq : ‖q‖ < 1) :
    (∑' n : ℕ, q ^ (16 * (n + 1) + 2) * qPochhammerInf (q ^ (8 * (n + 2))) (q ^ 8) ^ 3 *
        qPochhammer (q ^ (8 * (n + 1))) (q ^ 8) (n + 1)) =
      2 * (∑' r : ℕ, ∑' n : ℕ, (-1 : 𝕜) ^ n *
          q ^ ((2 * r + 1) ^ 2 + (2 * r + 1 + 2 * n) ^ 2)) -
        (∑' n : ℕ, (-1 : 𝕜) ^ n * (n + 1 : 𝕜) * q ^ (1 + (2 * n + 1) ^ 2)) -
        ∑' n : ℕ, q ^ (2 * (2 * n + 1) ^ 2) := by
  have hq8 : ‖q ^ 8‖ < 1 := norm_pow_lt_one_succ hq 7
  have hbase := congrArg (q ^ 2 * ·) (tsum_D'_qPochhammer_eq_series hq8)
  have hlhs : q ^ 2 * (∑' n : ℕ, (q ^ 8) ^ (2 * (n + 1)) *
        qPochhammerInf ((q ^ 8) ^ (n + 2)) (q ^ 8) ^ 3 *
        qPochhammer ((q ^ 8) ^ (n + 1)) (q ^ 8) (n + 1)) =
      ∑' n : ℕ, q ^ (16 * (n + 1) + 2) * qPochhammerInf (q ^ (8 * (n + 2))) (q ^ 8) ^ 3 *
        qPochhammer (q ^ (8 * (n + 1))) (q ^ 8) (n + 1) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [← pow_mul q 8 (2 * (n + 1)), ← pow_mul q 8 (n + 2), ← pow_mul q 8 (n + 1)]
    have hp : q ^ 2 * q ^ (8 * (2 * (n + 1))) = q ^ (16 * (n + 1) + 2) := by
      rw [← pow_add]; congr 1; omega
    linear_combination hp * qPochhammerInf (q ^ (8 * (n + 2))) (q ^ 8) ^ 3 *
      qPochhammer (q ^ (8 * (n + 1))) (q ^ 8) (n + 1)
  have hrhs : q ^ 2 * (2 * (∑' r : ℕ, ∑' n : ℕ, (-1 : 𝕜) ^ n *
          (q ^ 8) ^ (r * (r + 1) / 2 + (r + n) * (r + n + 1) / 2)) -
        (∑' n : ℕ, (-1 : 𝕜) ^ n * (n + 1 : 𝕜) * (q ^ 8) ^ (n * (n + 1) / 2)) -
        ∑' n : ℕ, (q ^ 8) ^ (2 * (n * (n + 1) / 2))) =
      2 * (∑' r : ℕ, ∑' n : ℕ, (-1 : 𝕜) ^ n *
          q ^ ((2 * r + 1) ^ 2 + (2 * r + 1 + 2 * n) ^ 2)) -
        (∑' n : ℕ, (-1 : 𝕜) ^ n * (n + 1 : 𝕜) * q ^ (1 + (2 * n + 1) ^ 2)) -
        ∑' n : ℕ, q ^ (2 * (2 * n + 1) ^ 2) := by
    have h1 : q ^ 2 * (2 * (∑' r : ℕ, ∑' n : ℕ, (-1 : 𝕜) ^ n *
          (q ^ 8) ^ (r * (r + 1) / 2 + (r + n) * (r + n + 1) / 2))) =
        2 * ∑' r : ℕ, ∑' n : ℕ, (-1 : 𝕜) ^ n *
          q ^ ((2 * r + 1) ^ 2 + (2 * r + 1 + 2 * n) ^ 2) := by
      rw [mul_left_comm, ← tsum_mul_left]
      congr 1
      refine tsum_congr fun r ↦ ?_
      rw [← tsum_mul_left]
      refine tsum_congr fun n ↦ ?_
      have hexp : 8 * (triNat r + triNat (r + n)) + 2 =
          (2 * r + 1) ^ 2 + (2 * r + 1 + 2 * n) ^ 2 := by
        rw [eight_mul_add_triNat_add_two]
        ring
      change q ^ 2 * ((-1 : 𝕜) ^ n * (q ^ 8) ^ (triNat r + triNat (r + n))) = _
      rw [← pow_mul, mul_left_comm (q ^ 2), ← pow_add, add_comm 2, hexp]
    have h2 : q ^ 2 * (∑' n : ℕ, (-1 : 𝕜) ^ n * (n + 1 : 𝕜) * (q ^ 8) ^ (n * (n + 1) / 2)) =
        ∑' n : ℕ, (-1 : 𝕜) ^ n * (n + 1 : 𝕜) * q ^ (1 + (2 * n + 1) ^ 2) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun n ↦ ?_
      have hexp : 8 * triNat n + 2 = 1 + (2 * n + 1) ^ 2 := by
        have h := eight_mul_triNat_add_one n; omega
      change q ^ 2 * ((-1 : 𝕜) ^ n * (n + 1 : 𝕜) * (q ^ 8) ^ triNat n) = _
      rw [← pow_mul, mul_left_comm (q ^ 2), ← pow_add, add_comm 2, hexp]
    have h3 : q ^ 2 * (∑' n : ℕ, (q ^ 8) ^ (2 * (n * (n + 1) / 2))) =
        ∑' n : ℕ, q ^ (2 * (2 * n + 1) ^ 2) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun n ↦ ?_
      have hexp : 8 * (2 * triNat n) + 2 = 2 * (2 * n + 1) ^ 2 := by
        have h := eight_mul_triNat_add_one n; omega
      change q ^ 2 * (q ^ 8) ^ (2 * triNat n) = _
      rw [← pow_mul, ← pow_add, add_comm 2, hexp]
    rw [mul_sub, mul_sub, h1, h2, h3]
  exact hlhs.symm.trans (hbase.trans hrhs)

/-- Theorem 6: over any complete normed field `𝕜` with `‖q‖ < 1`,
`\sum_{n=1}^\infty D'(n) q^{8n+2} = 2 \sum_{r,n=0}^\infty (-1)^n q^{(2r+1)^2 + (2r+1+2n)^2}
- \sum_{n=0}^\infty (-1)^n (n+1) q^{1+(2n+1)^2} - \sum_{n=0}^\infty q^{2(2n+1)^2}`. -/
theorem thm_D'_tsum {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (D' (n + 1) : 𝕜) * q ^ (8 * (n + 1) + 2)) =
      2 * (∑' r : ℕ, ∑' n : ℕ, (-1 : 𝕜) ^ n *
          q ^ ((2 * r + 1) ^ 2 + (2 * r + 1 + 2 * n) ^ 2)) -
        (∑' n : ℕ, (-1 : 𝕜) ^ n * (n + 1 : 𝕜) * q ^ (1 + (2 * n + 1) ^ 2)) -
        ∑' n : ℕ, q ^ (2 * (2 * n + 1) ^ 2) := by
  have hq8 : ‖q ^ 8‖ < 1 := norm_pow_lt_one_succ hq 7
  have hgen := congrArg (q ^ 2 * ·) (tsum_D' hq8).2
  have hlhs : q ^ 2 * (∑' n : ℕ, (D' (n + 1) : 𝕜) * (q ^ 8) ^ (n + 1)) =
      ∑' n : ℕ, (D' (n + 1) : 𝕜) * q ^ (8 * (n + 1) + 2) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [← pow_mul, mul_left_comm (q ^ 2), ← pow_add, add_comm 2]
  have hrhs : q ^ 2 * (∑' m : ℕ, (q ^ 8) ^ (2 * (m + 1)) *
        qPochhammerInf ((q ^ 8) ^ (m + 2)) (q ^ 8) ^ 3 *
        qPochhammer ((q ^ 8) ^ (m + 1)) (q ^ 8) (m + 1)) =
      ∑' m : ℕ, q ^ (16 * (m + 1) + 2) * qPochhammerInf (q ^ (8 * (m + 2))) (q ^ 8) ^ 3 *
        qPochhammer (q ^ (8 * (m + 1))) (q ^ 8) (m + 1) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    rw [← pow_mul q 8 (2 * (m + 1)), ← pow_mul q 8 (m + 2), ← pow_mul q 8 (m + 1)]
    have hp : q ^ 2 * q ^ (8 * (2 * (m + 1))) = q ^ (16 * (m + 1) + 2) := by
      rw [← pow_add]; congr 1; omega
    linear_combination hp * qPochhammerInf (q ^ (8 * (m + 2))) (q ^ 8) ^ 3 *
      qPochhammer (q ^ (8 * (m + 1))) (q ^ 8) (m + 1)
  exact (hlhs.symm.trans (hgen.trans hrhs)).trans (thm_D'_qPochhammer_tsum hq)

/-- Uncurried `ℕ × ℕ` double-series formulation of Theorem 6 over any complete
normed field `𝕜` with `‖q‖ < 1`. -/
theorem thm_D'_tsum_prod {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (D' (n + 1) : 𝕜) * q ^ (8 * (n + 1) + 2)) =
      2 * (∑' p : ℕ × ℕ, (-1 : 𝕜) ^ p.2 *
          q ^ ((2 * p.1 + 1) ^ 2 + (2 * p.1 + 1 + 2 * p.2) ^ 2)) -
        (∑' n : ℕ, (-1 : 𝕜) ^ n * (n + 1 : 𝕜) * q ^ (1 + (2 * n + 1) ^ 2)) -
        ∑' n : ℕ, q ^ (2 * (2 * n + 1) ^ 2) := by
  have hs : Summable fun p : ℕ × ℕ ↦
      (-1 : 𝕜) ^ p.2 * q ^ ((2 * p.1 + 1) ^ 2 + (2 * p.1 + 1 + 2 * p.2) ^ 2) :=
    (summable_norm_two_dim_pow hq (fun _ ↦ by simp) fun p ↦ by nlinarith).of_norm
  rw [thm_D'_tsum hq, hs.tsum_prod]

/-! ### Exact Integer Coefficient Formula and Vanishing Outside Sums of Two Squares -/

/-- Closed-form finite integer sum evaluation for `D'(n)` deduced analytically from the
generating series identity for `D'`. -/
theorem D'_eq (n : ℕ) :
    D' n =
      2 * (∑ r ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
        if 8 * n + 2 = (2 * r + 1) ^ 2 + (2 * r + 1 + 2 * k) ^ 2
        then (-1 : ℤ) ^ k else 0) -
      (∑ k ∈ Finset.range (n + 1),
        if 8 * n + 2 = 1 + (2 * k + 1) ^ 2 then (-1 : ℤ) ^ k * (k + 1 : ℤ) else 0) -
      ∑ k ∈ Finset.range (n + 1),
        if 8 * n + 2 = 2 * (2 * k + 1) ^ 2 then 1 else 0 :=
  D'_eq_rhsD' n

/-- For every positive integer `n` such that `8n + 2` is not the sum of two squares,
`D'(n) = 0`. -/
theorem D'_eq_zero_of_eight_mul_add_two_not_sum_two_sq {n : ℕ} (hn : 0 < n)
    (hsq : ∀ x y : ℕ, 8 * n + 2 ≠ x ^ 2 + y ^ 2) : D' n = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [D'_eq (m + 1)]
  have h1 : (∑ r ∈ Finset.range (m + 1 + 1), ∑ k ∈ Finset.range (m + 1 + 1),
      if 8 * (m + 1) + 2 = (2 * r + 1) ^ 2 + (2 * r + 1 + 2 * k) ^ 2
      then (-1 : ℤ) ^ k else 0) = 0 :=
    Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun k _ ↦
      ite_eq_right_iff.mpr fun h ↦ (hsq (2 * r + 1) (2 * r + 1 + 2 * k) h).elim
  have h2 : (∑ k ∈ Finset.range (m + 1 + 1),
      if 8 * (m + 1) + 2 = 1 + (2 * k + 1) ^ 2
      then (-1 : ℤ) ^ k * (k + 1 : ℤ) else 0) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun h ↦
      (hsq 1 (2 * k + 1) (by simpa only [one_pow] using h)).elim
  have h3 : (∑ k ∈ Finset.range (m + 1 + 1),
      if 8 * (m + 1) + 2 = 2 * (2 * k + 1) ^ 2 then (1 : ℤ) else 0) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun h ↦
      (hsq (2 * k + 1) (2 * k + 1) (by rw [← two_mul]; exact h)).elim
  rw [h1, h2, h3, mul_zero, sub_zero, sub_zero]

/-- Equinumerosity `D₀ n = D₁ n` whenever `n > 0` and `8n + 2` is not a sum of two squares. -/
theorem D₀_eq_D₁_of_eight_mul_add_two_not_sum_two_sq {n : ℕ} (hn : 0 < n)
    (hsq : ∀ x y : ℕ, 8 * n + 2 ≠ x ^ 2 + y ^ 2) : D₀ n = D₁ n := by
  have hz := D'_eq_zero_of_eight_mul_add_two_not_sum_two_sq hn hsq
  rw [D'_def] at hz
  exact Int.ofNat.inj (sub_eq_zero.mp hz)

end Papers.arxiv_2412_11508
