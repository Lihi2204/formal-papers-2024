module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ronald Orozco López, "On the Heine Binomial Operators", arXiv:2410.18058v1,
https://arxiv.org/abs/2410.18058v1. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2410_18058/README.md. -/

public import Papers.arxiv_2410_18058.Operators

/-!
# Source Discrepancy Counterexamples and Non-Vacuity Witnesses (`arXiv:2410.18058v1`)

Formalizes under standard Lean axioms concrete real and complex counterexamples for the 10 printed
statement discrepancies in Ronald Orozco López, *On the Heine Binomial Operators*,
`arXiv:2410.18058v1` (`main.tex`), together with explicit intended-domain joint-satisfiability
witnesses for Theorems 1–13.

## Main declarations

* Counterexamples: `Papers.arxiv_2410_18058.erratum1_qExpLittle_neg_z`,
  `Papers.arxiv_2410_18058.erratum2_eqn_iden3_aq`,
  `Papers.arxiv_2410_18058.erratum3_eqn_leibniz`,
  `Papers.arxiv_2410_18058.erratum4_thm3_zero`,
  `Papers.arxiv_2410_18058.erratum4_thm3_nonzero`,
  `Papers.arxiv_2410_18058.erratum5_thm5`,
  `Papers.arxiv_2410_18058.erratum6_thm6_diverges`,
  `Papers.arxiv_2410_18058.erratum7_thm9`,
  `Papers.arxiv_2410_18058.erratum8_thm10`,
  `Papers.arxiv_2410_18058.erratum9_thm11`,
  `Papers.arxiv_2410_18058.erratum10_thm12_k0`,
  `Papers.arxiv_2410_18058.erratum10_thm12_xy_prefactor`.
* Non-vacuity witnesses: `Papers.arxiv_2410_18058.thm1_to_13_joint_satisfiability_real`,
  `Papers.arxiv_2410_18058.thm1_to_13_joint_satisfiability_complex`,
  `Papers.arxiv_2410_18058.thm6_analytic_joint_satisfiability`.

## Source correspondence

* `main.tex` (`arXiv:2410.18058v1`):
  - `L109` (`erratum1_qExpLittle_neg_z`), `L122` `\label{eqn_iden3}` (`erratum2_eqn_iden3_aq`),
    `L130` `\label{eqn_leibniz}` (`erratum3_eqn_leibniz`).
  - `L219–251` (`Theorem 3`, `erratum4_thm3_zero`, `erratum4_thm3_nonzero`),
    `L312–333` (`Theorem 5`, `erratum5_thm5`),
    `L340–343` (`Theorem 6`, `erratum6_thm6_diverges`).
  - `L408–427` (`Theorem 9`, `erratum7_thm9`), `L433–435` (`Theorem 10`, `erratum8_thm10`),
    `L463–465` (`Theorem 11`, `erratum9_thm11`),
    `L479–506` (`Theorem 12`, `erratum10_thm12_k0`, `erratum10_thm12_xy_prefactor`).

## Formalization Notes

See `README.md#formalization-notes` for full mathematical documentation of each discrepancy and
its sharp repaired counterpart across `Defs`, `KernelActions`, `GeneratingFunctions`, and
`MehlerRogers`.
-/

public section

namespace Papers.arxiv_2410_18058

open QCalculus

/-! ### Private Helpers for Real $q$-Pochhammer Bounds, Tails, and Reindexing -/

section Helpers

private lemma prod_one_sub_ge_one_sub_sum {u : ℕ → ℝ} (hu0 : ∀ j, 0 ≤ u j)
    (hu1 : ∀ j, u j ≤ 1) (k : ℕ) :
    1 - ∑ j ∈ Finset.range k, u j ≤ ∏ j ∈ Finset.range k, (1 - u j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have hS : 0 ≤ ∑ j ∈ Finset.range k, u j := Finset.sum_nonneg fun j _ ↦ hu0 j
    have hmul : (1 - ∑ j ∈ Finset.range k, u j) * (1 - u k) ≤
        (∏ j ∈ Finset.range k, (1 - u j)) * (1 - u k) :=
      mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr (hu1 k))
    have hprod : 0 ≤ (∑ j ∈ Finset.range k, u j) * u k := mul_nonneg hS (hu0 k)
    linarith

private lemma qPochhammer_nonneg_and_le_one {a q : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (k : ℕ) :
    0 ≤ TauCeti.qPochhammer a q k ∧ TauCeti.qPochhammer a q k ≤ 1 := by
  rw [TauCeti.qPochhammer_def]
  have hfac : ∀ j : ℕ, 0 ≤ 1 - a * q ^ j ∧ 1 - a * q ^ j ≤ 1 := fun j ↦ by
    have hq_le : a * q ^ j ≤ 1 :=
      (mul_le_of_le_one_left (pow_nonneg hq0 j) ha1).trans (pow_le_one₀ hq0 hq1)
    exact ⟨sub_nonneg.mpr hq_le, sub_le_self 1 (mul_nonneg ha0 (pow_nonneg hq0 j))⟩
  exact ⟨Finset.prod_nonneg fun j _ ↦ (hfac j).1,
    Finset.prod_le_one₀ (fun j _ ↦ (hfac j).1) (fun j _ ↦ (hfac j).2)⟩

private lemma qp_half_bounds (k : ℕ) :
    0 ≤ TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 2) k ∧
      TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 2) k ≤ 1 :=
  qPochhammer_nonneg_and_le_one (by norm_num) (by norm_num) (by norm_num) (by norm_num) k

private lemma qPochhammer_antitone_left {a b q : ℝ} (hab : a ≤ b) (hb : b ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (k : ℕ) :
    TauCeti.qPochhammer b q k ≤ TauCeti.qPochhammer a q k := by
  rw [TauCeti.qPochhammer_def, TauCeti.qPochhammer_def]
  refine Finset.prod_le_prod₀ (fun j _ ↦ ?_) (fun j _ ↦ ?_)
  · have hpow : q ^ j ≤ 1 := pow_le_one₀ hq0 hq1
    have hbq : b * q ^ j ≤ 1 := (mul_le_of_le_one_left (pow_nonneg hq0 j) hb).trans hpow
    linarith
  · have hq_nn : 0 ≤ q ^ j := pow_nonneg hq0 j
    nlinarith

private lemma qPochhammerInf_nonneg_and_le_one {a q : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q < 1) :
    0 ≤ TauCeti.qPochhammerInf a q ∧ TauCeti.qPochhammerInf a q ≤ 1 := by
  have hq : ‖q‖ < 1 := by rw [Real.norm_of_nonneg hq0]; exact hq1
  have ht := TauCeti.tendsto_qPochhammer hq a
  exact ⟨ge_of_tendsto ht (Filter.Eventually.of_forall fun k ↦
    (qPochhammer_nonneg_and_le_one ha0 ha1 hq0 hq1.le k).1),
    le_of_tendsto ht (Filter.Eventually.of_forall fun k ↦
    (qPochhammer_nonneg_and_le_one ha0 ha1 hq0 hq1.le k).2)⟩

private lemma qPochhammer_half_ge {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (k : ℕ) :
    1 - 2 * a ≤ TauCeti.qPochhammer a (1 / 2) k := by
  rw [TauCeti.qPochhammer_def]
  have h1 := prod_one_sub_ge_one_sub_sum (u := fun j : ℕ ↦ a * (1 / 2 : ℝ) ^ j)
    (fun j ↦ by positivity) (fun j ↦ by
      have : (1 / 2 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      nlinarith) k
  have hsum : ∑ j ∈ Finset.range k, a * (1 / 2 : ℝ) ^ j ≤ 2 * a := by
    have hs : Summable fun j : ℕ ↦ a * (1 / 2 : ℝ) ^ j :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left a
    have hle := hs.sum_le_tsum (Finset.range k) fun j _ ↦ by positivity
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at hle
    linarith
  linarith

private lemma qPochhammerInf_half_ge {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    1 - 2 * a ≤ TauCeti.qPochhammerInf a (1 / 2) :=
  ge_of_tendsto (TauCeti.tendsto_qPochhammer (q := (1 / 2 : ℝ)) (by norm_num) a)
    (Filter.Eventually.of_forall (qPochhammer_half_ge ha0 ha1))

private lemma qPochhammer_half_half_ge_pow (k : ℕ) :
    (1 / 2 : ℝ) ^ k ≤ TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 2) k := by
  rw [TauCeti.qPochhammer_def]
  calc
    (1 / 2 : ℝ) ^ k = ∏ _j ∈ Finset.range k, (1 / 2 : ℝ) := by
          rw [Finset.prod_const, Finset.card_range]
    _ ≤ ∏ j ∈ Finset.range k, (1 - (1 / 2 : ℝ) * (1 / 2) ^ j) := by
          gcongr with j
          have : (1 / 2 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          linarith

private lemma qPochhammer_half_half_ge_quarter (k : ℕ) :
    (1 / 4 : ℝ) ≤ TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 2) k := by
  have h1 : (1 / 4 : ℝ) ≤ TauCeti.qPochhammerInf (1 / 2 : ℝ) (1 / 2) := by
    rw [TauCeti.qPochhammerInf_eq_mul_shift (q := (1 / 2 : ℝ)) (by norm_num) (1 / 2)]
    have hq := qPochhammerInf_half_ge (a := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
    norm_num at hq; nlinarith
  have hfac :=
    TauCeti.qPochhammerInf_eq_qPochhammer_mul (q := (1 / 2 : ℝ)) (by norm_num) (1 / 2) k
  have hpow_le : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have htail := (qPochhammerInf_nonneg_and_le_one (a := (1 / 2 : ℝ) * (1 / 2) ^ k)
    (q := (1 / 2 : ℝ)) (by positivity) (by linarith) (by norm_num) (by norm_num)).2
  have hqp := (qp_half_bounds k).1
  nlinarith

private lemma tsum_le_geom_shift {f : ℕ → ℝ} {C r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hs : Summable f) (hf : ∀ m : ℕ, f m ≤ C * r ^ (m + 2)) :
    ∑' m : ℕ, f m ≤ C * r ^ 2 / (1 - r) := by
  have hg : Summable fun m : ℕ ↦ C * r ^ (m + 2) :=
    ((summable_geometric_of_lt_one hr0 hr1).comp_injective (add_left_injective 2)).mul_left C
  have hle := hs.tsum_le_tsum hf hg
  have hval : (∑' m : ℕ, C * r ^ (m + 2)) = C * r ^ 2 / (1 - r) := by
    have hfun : (fun m : ℕ ↦ C * r ^ (m + 2)) = fun m ↦ (C * r ^ 2) * r ^ m :=
      funext fun m ↦ by rw [pow_add]; ring
    rw [hfun, tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, div_eq_mul_inv]
  linarith

private lemma one_le_choose_two_add_two (m : ℕ) : 1 ≤ (m + 2).choose 2 := by
  rw [Nat.choose_two_right, show m + 2 - 1 = m + 1 by omega]
  exact Nat.div_pos (by nlinarith) (by decide)

private lemma phi21_half_zero_zero_half_quarter :
    TauCeti.qPochhammerInf (0 : ℝ) (1 / 2) *
      phi21 ((1 / 2 : ℝ) ^ 1) 0 0 (1 / 2) (1 / 2 * (1 / 2)) = 4 / 3 := by
  rw [TauCeti.qPochhammerInf_zero_left, one_mul, pow_one, phi21_eq_tsum]
  have hcongr : (∑' k : ℕ, TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 2) k *
      TauCeti.qPochhammer 0 (1 / 2) k /
      (TauCeti.qPochhammer (1 / 2) (1 / 2) k * TauCeti.qPochhammer 0 (1 / 2) k) *
      (1 / 2 * (1 / 2)) ^ k) = ∑' k : ℕ, (1 / 4 : ℝ) ^ k := tsum_congr fun k ↦ by
    have hne := qPochhammer_self_ne_zero_of_norm_lt_one (q := (1 / 2 : ℝ)) (by norm_num) k
    rw [TauCeti.qPochhammer_zero_left, mul_one, div_self hne, one_mul]; norm_num
  rw [hcongr, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num

private lemma summable_neg_choose_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun k : ℕ ↦ (-1 : ℝ) ^ k * (1 / 2 : ℝ) ^ k.choose 2 * r ^ k :=
  Summable.of_norm_bounded (summable_geometric_of_lt_one hr0 hr1) fun k ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_pow, abs_pow, abs_neg, abs_one,
      one_pow, one_mul, abs_of_nonneg (by norm_num), abs_of_nonneg hr0]
    exact mul_le_of_le_one_left (pow_nonneg hr0 k) (pow_le_one₀ (by norm_num) (by norm_num))

private lemma summable_succ_mul_pow_half_mul {t : ℝ} (ht : ‖t‖ < 2) :
    Summable fun r : ℕ ↦ ((r : ℝ) + 1) * (1 / 2 : ℝ) ^ r * ‖t‖ ^ r := by
  rw [Real.norm_eq_abs] at ht
  set u : ℝ := (1 / 2 : ℝ) * |t|
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u < 1 := by dsimp [u]; linarith
  have hgeom := summable_geometric_of_lt_one hu0 hu1
  have hprod := hgeom.mul_of_nonneg hgeom (fun _ ↦ pow_nonneg hu0 _) (fun _ ↦ pow_nonneg hu0 _)
  refine (summable_sum_mul_range_of_summable_mul hprod).congr fun r ↦ ?_
  have hsum : (∑ k ∈ Finset.range (r + 1), u ^ k * u ^ (r - k)) = ((r : ℝ) + 1) * u ^ r := by
    calc
      (∑ k ∈ Finset.range (r + 1), u ^ k * u ^ (r - k))
          = ∑ _k ∈ Finset.range (r + 1), u ^ r := Finset.sum_congr rfl fun k hk ↦ by
              rw [← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
      _ = ((r : ℝ) + 1) * u ^ r := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  rw [hsum]; dsimp [u]; rw [mul_pow, mul_assoc]

private lemma inv_one_sub_half_sq_eq_tsum {t : ℝ} (ht : ‖t‖ < 2) :
    (1 - (1 / 2 : ℝ) * t)⁻¹ * (1 - (1 / 2 : ℝ) * t)⁻¹ =
      ∑' r : ℕ, ((r : ℝ) + 1) * (1 / 2 : ℝ) ^ r * t ^ r := by
  rw [Real.norm_eq_abs] at ht
  set v : ℝ := (1 / 2 : ℝ) * t
  have hv_norm : ‖v‖ < 1 := by
    rw [show v = (1 / 2 : ℝ) * t from rfl, norm_mul, Real.norm_of_nonneg (by norm_num),
      Real.norm_eq_abs]
    linarith
  have hhas := hasSum_geometric_of_norm_lt_one hv_norm
  have hnorm := summable_geometric_of_lt_one (norm_nonneg v) hv_norm
  have hprod : Summable fun p : ℕ × ℕ ↦ v ^ p.1 * v ^ p.2 :=
    Summable.of_norm_bounded (hnorm.mul_of_nonneg hnorm (fun _ ↦ pow_nonneg (norm_nonneg v) _)
      (fun _ ↦ pow_nonneg (norm_nonneg v) _)) fun p ↦ by rw [norm_mul, norm_pow, norm_pow]
  rw [← hhas.tsum_eq, hhas.summable.tsum_mul_tsum_eq_tsum_sum_range hhas.summable hprod]
  refine tsum_congr fun r ↦ ?_
  calc
    (∑ k ∈ Finset.range (r + 1), v ^ k * v ^ (r - k))
        = ∑ _k ∈ Finset.range (r + 1), v ^ r := Finset.sum_congr rfl fun k hk ↦ by
            rw [← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
    _ = ((r : ℝ) + 1) * (1 / 2 : ℝ) ^ r * t ^ r := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
            show v = (1 / 2 : ℝ) * t from rfl, mul_pow, mul_assoc]

private lemma tsum_antidiagonal_eq_sum_range (F : ℕ × ℕ → ℝ) (r : ℕ) :
    (∑' x : Finset.antidiagonal r,
      F (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd ⟨r, x⟩)) =
      ∑ i ∈ Finset.range (r + 1), F (i, r - i) := by
  rw [tsum_fintype]
  simp only [Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd_apply]
  rw [Finset.sum_coe_sort (Finset.antidiagonal r) F,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ F (a, b))]

private lemma tsum_prod_eq_tsum_sum_range_of_nonneg {F : ℕ × ℕ → ℝ} (hF : ∀ p, 0 ≤ F p)
    (hs : Summable fun r : ℕ ↦ ∑ i ∈ Finset.range (r + 1), F (i, r - i)) :
    (∑' p : ℕ × ℕ, F p) = ∑' r : ℕ, ∑ i ∈ Finset.range (r + 1), F (i, r - i) := by
  have hsig : Summable fun s : (Σ r : ℕ, Finset.antidiagonal r) ↦
      F (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd s) := by
    rw [summable_sigma_of_nonneg fun s ↦ hF _]
    exact ⟨fun _ ↦ Summable.of_finite, hs.congr fun r ↦ (tsum_antidiagonal_eq_sum_range F r).symm⟩
  rw [← Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq F,
    hsig.tsum_sigma' fun _ ↦ Summable.of_finite]
  exact tsum_congr (tsum_antidiagonal_eq_sum_range F)

private lemma tsum_prod_eq_tsum_sum_range_of_summable {F : ℕ × ℕ → ℝ} (hs : Summable F) :
    (∑' p : ℕ × ℕ, F p) = ∑' r : ℕ, ∑ i ∈ Finset.range (r + 1), F (i, r - i) := by
  have hsig : Summable fun s : (Σ r : ℕ, Finset.antidiagonal r) ↦
      F (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd s) :=
    Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.summable_iff.mpr hs
  rw [← Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq F,
    hsig.tsum_sigma' fun _ ↦ Summable.of_finite]
  exact tsum_congr (tsum_antidiagonal_eq_sum_range F)

end Helpers

/-! ### Counterexamples for Errata 1–5 (Section 1 and Theorems 3, 5) -/

section Errata1to5

/-- At $q = 1/2$ and $z = 1/2$, $\mathrm{e}_q(z) \ne {}_1\phi_0(0; -; q, -z)$ (since
$\mathrm{e}_{1/2}(1/2) \ge 2$ while ${}_1\phi_0(0; -; 1/2, -1/2) \le 1/2$). -/
theorem erratum1_qExpLittle_neg_z :
    qExpLittle (1 / 2 : ℝ) (1 / 2) ≠ basicHypergeom ![0] ![] (1 / 2) (-(1 / 2)) := by
  have hlhs_sum : Summable fun n : ℕ ↦ (1 / 2 : ℝ) ^ n / TauCeti.qPochhammer (1 / 2) (1 / 2) n :=
    (hasSum_inv_qPochhammer_mul_pow (q := (1 / 2 : ℝ)) (t := (1 / 2 : ℝ))
      (by norm_num) (by norm_num)).summable
  have hlhs_ge : (2 : ℝ) ≤ qExpLittle (1 / 2 : ℝ) (1 / 2) := by
    rw [qExpLittle_def]
    have hle := hlhs_sum.sum_le_tsum (Finset.range 2) fun n _ ↦
      div_nonneg (by positivity) (qp_half_bounds n).1
    norm_num [Finset.sum_range_succ, TauCeti.qPochhammer_one] at hle
    exact hle
  have hrhs_eq : basicHypergeom ![0] ![] (1 / 2 : ℝ) (-(1 / 2)) =
      1 / TauCeti.qPochhammerInf (-(1 / 2 : ℝ)) (1 / 2) := by
    rw [basicHypergeom_one_zero (0 : ℝ) (q := (1 / 2 : ℝ)) (z := -(1 / 2))
      (by norm_num) (by norm_num), zero_mul, TauCeti.qPochhammerInf_zero_left]
  have hbig : (2 : ℝ) ≤ TauCeti.qPochhammerInf (-(1 / 2 : ℝ)) (1 / 2) := by
    rw [← qExpBig_eq_qPochhammerInf (q := (1 / 2 : ℝ)) (by norm_num) (1 / 2 : ℝ), qExpBig_def]
    have hs := (hasSum_euler_qPochhammerInf (q := (1 / 2 : ℝ)) (by norm_num)
      (-(1 / 2 : ℝ))).summable
    have hs' : Summable fun n : ℕ ↦
        (1 / 2 : ℝ) ^ n.choose 2 * (1 / 2 : ℝ) ^ n / TauCeti.qPochhammer (1 / 2) (1 / 2) n :=
      hs.congr fun n ↦ by
        rw [show (-(1 / 2 : ℝ)) ^ n = (-1 : ℝ) ^ n * (1 / 2 : ℝ) ^ n by
          rw [← neg_one_mul, mul_pow]]
        have hsq : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
        calc
          (-1 : ℝ) ^ n * (1 / 2 : ℝ) ^ n.choose 2 * ((-1 : ℝ) ^ n * (1 / 2 : ℝ) ^ n) /
              TauCeti.qPochhammer (1 / 2) (1 / 2) n
              = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) * (1 / 2 : ℝ) ^ n.choose 2 * (1 / 2 : ℝ) ^ n /
                  TauCeti.qPochhammer (1 / 2) (1 / 2) n := by ring
          _ = _ := by rw [hsq, one_mul]
    have hle := hs'.sum_le_tsum (Finset.range 2) fun n _ ↦
      div_nonneg (by positivity) (qp_half_bounds n).1
    norm_num [Finset.sum_range_succ, TauCeti.qPochhammer_one] at hle
    exact hle
  have hrhs_le : basicHypergeom ![0] ![] (1 / 2 : ℝ) (-(1 / 2)) ≤ 1 / 2 := by
    rw [hrhs_eq]
    exact div_le_div_of_nonneg_left zero_le_one (by norm_num) hbig
  linarith

/-- Replacing $a^{-1}$ by $a^q$ in the subtractive $q$-Pochhammer shift formula fails at
$q = 1/2, a = 1/2, n = 2, k = 1$ (LHS $= 1/2$, while RHS equals $(-3/2)/(1 - \sqrt{2})$). -/
theorem erratum2_eqn_iden3_aq :
    TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 2) (2 - 1) ≠
      (TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 2) 2 /
          TauCeti.qPochhammer (((1 / 2 : ℝ) ^ (1 / 2 : ℝ)) * (1 / 2 : ℝ) ^ (1 - (2 : ℤ)))
            (1 / 2) 1) *
        (-(1 / 2 : ℝ) * (1 / 2 : ℝ)⁻¹) ^ 1 *
        (1 / 2 : ℝ) ^ ((Nat.choose 1 2 : ℤ) - (2 : ℤ) * 1) := by
  set s : ℝ := (1 / 2 : ℝ) ^ (1 / 2 : ℝ)
  have hs_sq : s ^ 2 = 1 / 2 := by
    dsimp [s]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hden_ne : 1 - 2 * s ≠ 0 := fun h ↦ by
    have h2 : 2 * s = 1 := by linarith
    have hsq : (2 * s) ^ 2 = 1 := by rw [h2, one_pow]
    nlinarith [hs_sq]
  intro heq
  norm_num [TauCeti.qPochhammer_succ, TauCeti.qPochhammer_one] at heq
  have heq' : (1 / 2 : ℝ) = (3 / 8 : ℝ) / (1 - 2 * s) * (-1) * 4 := by
    have heq1 : (1 / 2 : ℝ) = -(3 / 8 / (1 - s * 2) * 4) := heq
    rw [mul_comm s 2] at heq1
    linarith
  have hmul := congrArg (· * (1 - 2 * s)) heq'
  field_simp [hden_ne] at hmul
  have hs_eq : s = 2 := by linarith
  nlinarith [hs_sq]

/-- Including $q^{k(n-k)}$ alongside $D_q^{n-k}\{g\}(q^k x)$ in the iterated Chen--Liu
$q$-Leibniz formula fails at $q = 1/2, n = 2, f = g = \mathrm{id}, x = 1$ ($3/8 \ne 3/16$). -/
theorem erratum3_eqn_leibniz :
    (chenLiuDeriv (1 / 2 : ℝ))^[2] (fun t ↦ id t * id t) 1 ≠
      ∑ k ∈ Finset.range 3,
        (1 / 2 : ℝ) ^ (k * (2 - k)) * QAnalogue.qBinom (1 / 2) 2 k *
          (chenLiuDeriv (1 / 2))^[k] id 1 *
          (chenLiuDeriv (1 / 2))^[2 - k] id ((1 / 2) ^ k * 1) := by
  have hlhs : (chenLiuDeriv (1 / 2 : ℝ))^[2] (fun t ↦ id t * id t) 1 = 3 / 8 := by
    have hfn : (fun t : ℝ ↦ id t * id t) = fun t ↦ t ^ 2 := funext fun t ↦ by simp [sq]
    rw [hfn, iterate_chenLiuDeriv_pow]
    norm_num [TauCeti.qPochhammer_succ]
  have hd1 : ∀ y : ℝ, (chenLiuDeriv (1 / 2 : ℝ))^[1] id y = 1 / 2 := fun y ↦ by
    rw [Function.iterate_one, chenLiuDeriv_id]; norm_num
  have hd2 : ∀ y : ℝ, (chenLiuDeriv (1 / 2 : ℝ))^[2] id y = 0 := fun y ↦ by
    have hfun : (chenLiuDeriv (1 / 2 : ℝ)) id = fun _ ↦ (1 / 2 : ℝ) :=
      funext fun t ↦ by rw [chenLiuDeriv_id]; norm_num
    rw [Function.iterate_succ_apply, hfun, Function.iterate_one, chenLiuDeriv_const]
  have hrhs : (∑ k ∈ Finset.range 3,
      (1 / 2 : ℝ) ^ (k * (2 - k)) * QAnalogue.qBinom (1 / 2) 2 k *
        (chenLiuDeriv (1 / 2))^[k] id 1 *
        (chenLiuDeriv (1 / 2))^[2 - k] id ((1 / 2) ^ k * 1)) = 3 / 16 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.sub_zero, Nat.sub_self, Function.iterate_zero_apply, id_eq]
    rw [hd2, hd1, hd1, hd2, show 2 - 1 = 1 by rfl]
    norm_num [QAnalogue.qBinom_succ_succ]
  rw [hlhs, hrhs]
  norm_num

/-- Both ${}_2\phi_1(q^n, 0; -a x; q, a b)$ and ${}_2\phi_1(q^n, 0; a x; q, a b)$ fail for
$\mathrm{H}_n(b D_q)\{(a x; q)_\infty\}$ at $q = 1/2, n = 1, a = 1/2, b = 1/2, x = 0$
(LHS $\le 5/6 < 4/3 =$ RHS). -/
theorem erratum4_thm3_zero :
    heineBinomialOp (1 / 2 : ℝ) (1 / 2) 1
        (fun t ↦ TauCeti.qPochhammerInf (1 / 2 * t) (1 / 2)) 0 ≠
      TauCeti.qPochhammerInf (1 / 2 * 0) (1 / 2) *
        phi21 ((1 / 2 : ℝ) ^ 1) 0 (-(1 / 2 * 0)) (1 / 2) (1 / 2 * 1 / 2) ∧
    heineBinomialOp (1 / 2 : ℝ) (1 / 2) 1
        (fun t ↦ TauCeti.qPochhammerInf (1 / 2 * t) (1 / 2)) 0 ≠
      TauCeti.qPochhammerInf (1 / 2 * 0) (1 / 2) *
        phi21 ((1 / 2 : ℝ) ^ 1) 0 (1 / 2 * 0) (1 / 2) (1 / 2 * 1 / 2) := by
  have hlhs_eq : heineBinomialOp (1 / 2 : ℝ) (1 / 2) 1
      (fun t ↦ TauCeti.qPochhammerInf (1 / 2 * t) (1 / 2)) 0 =
      ∑' k : ℕ, (-1 : ℝ) ^ k * (1 / 2 : ℝ) ^ k.choose 2 * (1 / 4 : ℝ) ^ k := by
    rw [heineBinomialOp_def]
    refine tsum_congr fun k ↦ ?_
    rw [heineWeight_succ_left, zero_add, QAnalogue.qBinom_self, one_mul,
      iterate_chenLiuDeriv_qPochhammerInf (q := (1 / 2 : ℝ)) (by norm_num) (1 / 2) k 0,
      mul_zero, TauCeti.qPochhammerInf_zero_left, mul_one,
      show (-(1 / 2 : ℝ)) ^ k = (-1 : ℝ) ^ k * (1 / 2 : ℝ) ^ k by rw [← neg_one_mul, mul_pow],
      show (1 / 4 : ℝ) ^ k = (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k by rw [← mul_pow]; norm_num]
    ring
  have hs := summable_neg_choose_mul_pow (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
  have hlhs_le : heineBinomialOp (1 / 2 : ℝ) (1 / 2) 1
      (fun t ↦ TauCeti.qPochhammerInf (1 / 2 * t) (1 / 2)) 0 ≤ 5 / 6 := by
    rw [hlhs_eq, hs.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hs).tsum_eq_zero_add]
    have htail := tsum_le_geom_shift (C := (1 : ℝ)) (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
      ((summable_nat_add_iff 2).mpr hs) fun m ↦ by
        refine (le_abs_self _).trans ?_
        rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4), one_mul]
        have h1 : (1 / 2 : ℝ) ^ (m + 2).choose 2 ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) (m + 2)]
    norm_num at htail ⊢
    linarith
  have hrhs_val : TauCeti.qPochhammerInf (1 / 2 * 0) (1 / 2 : ℝ) *
      phi21 ((1 / 2 : ℝ) ^ 1) 0 (1 / 2 * 0) (1 / 2) (1 / 2 * 1 / 2) = 4 / 3 := by
    rw [mul_zero, mul_div_assoc]; exact phi21_half_zero_zero_half_quarter
  have hneg0 : -(1 / 2 * (0 : ℝ)) = 1 / 2 * 0 := by ring
  refine ⟨?_, ?_⟩
  · rw [hneg0, hrhs_val]; linarith
  · rw [hrhs_val]; linarith

/-- The expression $(a x; q)_\infty {}_2\phi_1(q^n, 0; -a x; q, a b)$ also fails for
$\mathrm{H}_n(b D_q)\{(a x; q)_\infty\}$ at nonzero $x = 1/2$ with $q = 1/2, n = 1, a = 1/2,
b = 1/2$. -/
theorem erratum4_thm3_nonzero :
    heineBinomialOp (1 / 2 : ℝ) (1 / 2) 1
        (fun t ↦ TauCeti.qPochhammerInf (1 / 2 * t) (1 / 2)) (1 / 2) ≠
      TauCeti.qPochhammerInf (1 / 2 * (1 / 2)) (1 / 2) *
        phi21 ((1 / 2 : ℝ) ^ 1) 0 (-(1 / 2 * (1 / 2))) (1 / 2) (1 / 2 * 1 / 2) := by
  let term : ℕ → ℝ := fun k ↦
    (-1 : ℝ) ^ k * (1 / 2 : ℝ) ^ k.choose 2 * (1 / 4 : ℝ) ^ k *
      TauCeti.qPochhammerInf (1 / 4 * (1 / 2) ^ k) (1 / 2)
  have hinf_bd : ∀ k : ℕ, 0 ≤ TauCeti.qPochhammerInf (1 / 4 * (1 / 2 : ℝ) ^ k) (1 / 2) ∧
      TauCeti.qPochhammerInf (1 / 4 * (1 / 2 : ℝ) ^ k) (1 / 2) ≤ 1 := fun k ↦
    qPochhammerInf_nonneg_and_le_one (by positivity)
      (by have : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num); linarith)
      (by norm_num) (by norm_num)
  have hlhs_eq : heineBinomialOp (1 / 2 : ℝ) (1 / 2) 1
      (fun t ↦ TauCeti.qPochhammerInf (1 / 2 * t) (1 / 2)) (1 / 2) = ∑' k : ℕ, term k := by
    rw [heineBinomialOp_def]
    refine tsum_congr fun k ↦ ?_
    rw [heineWeight_succ_left, zero_add, QAnalogue.qBinom_self, one_mul,
      iterate_chenLiuDeriv_qPochhammerInf (q := (1 / 2 : ℝ)) (by norm_num) (1 / 2) k (1 / 2)]
    dsimp [term]
    rw [show (-(1 / 2 : ℝ)) ^ k = (-1 : ℝ) ^ k * (1 / 2 : ℝ) ^ k by rw [← neg_one_mul, mul_pow],
      show (1 / 4 : ℝ) ^ k = (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k by rw [← mul_pow]; norm_num,
      show (1 / 2 : ℝ) * (1 / 2) ^ k * (1 / 2) = 1 / 4 * (1 / 2) ^ k by ring]
    ring
  have hs : Summable term := Summable.of_norm_bounded
    (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1)) fun k ↦ by
      dsimp [term]
      have hinf := hinf_bd k
      rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_pow, abs_pow, abs_neg, abs_one, one_pow,
        one_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4), abs_of_nonneg hinf.1]
      exact (mul_le_mul (mul_le_of_le_one_left (pow_nonneg (by norm_num) _)
        (pow_le_one₀ (by norm_num) (by norm_num))) hinf.2 hinf.1 (by positivity)).trans_eq
        (mul_one _)
  have hlhs_lt : heineBinomialOp (1 / 2 : ℝ) (1 / 2) 1
      (fun t ↦ TauCeti.qPochhammerInf (1 / 2 * t) (1 / 2)) (1 / 2) <
      TauCeti.qPochhammerInf (1 / 4 : ℝ) (1 / 2) := by
    rw [hlhs_eq, hs.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hs).tsum_eq_zero_add]
    have ht0 : term 0 = TauCeti.qPochhammerInf (1 / 4 : ℝ) (1 / 2) := by dsimp [term]; simp
    have ht1 : term 1 ≤ -(3 / 16 : ℝ) := by
      dsimp [term]; norm_num
      have hge := qPochhammerInf_half_ge (a := (1 / 8 : ℝ)) (by norm_num) (by norm_num)
      norm_num at hge; nlinarith
    have htail := tsum_le_geom_shift (C := (1 / 2 : ℝ)) (r := (1 / 4 : ℝ))
      (by norm_num) (by norm_num) ((summable_nat_add_iff 2).mpr hs) fun m ↦ by
        refine (le_abs_self _).trans ?_
        dsimp [term]
        have hinf := hinf_bd (m + 2)
        rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_pow, abs_pow, abs_neg, abs_one, one_pow,
          one_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4), abs_of_nonneg hinf.1]
        have hpow_half : (1 / 2 : ℝ) ^ (m + 2).choose 2 ≤ 1 / 2 := by
          simpa using pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
            (one_le_choose_two_add_two m)
        exact (mul_le_mul (mul_le_mul_of_nonneg_right hpow_half (by positivity))
          hinf.2 hinf.1 (by positivity)).trans_eq (mul_one _)
    norm_num at htail; linarith
  have hrhs_ge : TauCeti.qPochhammerInf (1 / 4 : ℝ) (1 / 2) ≤
      TauCeti.qPochhammerInf (1 / 2 * (1 / 2)) (1 / 2) *
        phi21 ((1 / 2 : ℝ) ^ 1) 0 (-(1 / 2 * (1 / 2))) (1 / 2) (1 / 2 * 1 / 2) := by
    rw [show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num, pow_one, phi21_eq_tsum]
    have hphi_sum : Summable fun k : ℕ ↦
        TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 2) k * TauCeti.qPochhammer 0 (1 / 2) k /
          (TauCeti.qPochhammer (1 / 2) (1 / 2) k * TauCeti.qPochhammer (-(1 / 4)) (1 / 2) k) *
          (1 / 4 : ℝ) ^ k :=
      summable_phi21_term (1 / 2 : ℝ) 0 (c := -(1 / 4 : ℝ)) (q := (1 / 2 : ℝ))
        (z := (1 / 4 : ℝ)) (by norm_num) (by norm_num) fun k _ ↦ by
          have : -(1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
          linarith
    have hphi_ge1 : (1 : ℝ) ≤ ∑' k : ℕ,
        TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 2) k * TauCeti.qPochhammer 0 (1 / 2) k /
          (TauCeti.qPochhammer (1 / 2) (1 / 2) k * TauCeti.qPochhammer (-(1 / 4)) (1 / 2) k) *
          (1 / 4 : ℝ) ^ k := by
      have hle := hphi_sum.sum_le_tsum (Finset.range 1) fun k _ ↦ by
        have hp1 := (qp_half_bounds k).1
        have hp2 := (TauCeti.qPochhammer_pos (a := -(1 / 4 : ℝ)) (q := (1 / 2 : ℝ))
          (by norm_num) (by norm_num) (by norm_num) k).le
        rw [TauCeti.qPochhammer_zero_left]
        exact mul_nonneg (div_nonneg (mul_nonneg hp1 zero_le_one) (mul_nonneg hp1 hp2))
          (by positivity)
      simpa using hle
    have hinf_pos : 0 ≤ TauCeti.qPochhammerInf (1 / 4 : ℝ) (1 / 2) :=
      (hinf_bd 0).1.trans_eq (by simp)
    nlinarith
  linarith

/-- At $q = 1/2, n = 1, a = 0, b = 0, c = 1, d = 1/2, x = 0$, the operator value
$\mathrm{H}_n(d D_q)\{(c x; q)_\infty / (a x, b x; q)_\infty\}$ is $\le 3/4$, whereas the sum
with $b^l$ in place of $d^l$ equals $1$ and the sum with $d^l$ omitting
$(-1)^{l-m} q^{\binom{l-m}{2}}$ equals $2$. -/
theorem erratum5_thm5 :
    let lhs := heineBinomialOp (1 / 2 : ℝ) (1 / 2) 1
      (fun t ↦ TauCeti.qPochhammerInf (1 * t) (1 / 2) /
        (TauCeti.qPochhammerInf (0 * t) (1 / 2) * TauCeti.qPochhammerInf (0 * t) (1 / 2))) 0
    let rhs_bl := (TauCeti.qPochhammerInf ((1 : ℝ) * 0) (1 / 2) /
        (TauCeti.qPochhammerInf (0 * 0) (1 / 2) * TauCeti.qPochhammerInf (0 * 0) (1 / 2))) *
      ∑' l : ℕ, (TauCeti.qPochhammer ((1 / 2 : ℝ) ^ 1) (1 / 2) l /
          (TauCeti.qPochhammer (1 / 2) (1 / 2) l * TauCeti.qPochhammer (1 * 0) (1 / 2) l)) *
        (0 : ℝ) ^ l * ∑ m ∈ Finset.range (l + 1),
          QAnalogue.qBinom (1 / 2) l m * hahnPoly m (1 / 2) (0 * 0) 0 0 * (1 : ℝ) ^ (l - m)
    let rhs_dl := (TauCeti.qPochhammerInf ((1 : ℝ) * 0) (1 / 2) /
        (TauCeti.qPochhammerInf (0 * 0) (1 / 2) * TauCeti.qPochhammerInf (0 * 0) (1 / 2))) *
      ∑' l : ℕ, (TauCeti.qPochhammer ((1 / 2 : ℝ) ^ 1) (1 / 2) l /
          (TauCeti.qPochhammer (1 / 2) (1 / 2) l * TauCeti.qPochhammer (1 * 0) (1 / 2) l)) *
        (1 / 2 : ℝ) ^ l * ∑ m ∈ Finset.range (l + 1),
          QAnalogue.qBinom (1 / 2) l m * hahnPoly m (1 / 2) (0 * 0) 0 0 * (1 : ℝ) ^ (l - m)
    lhs ≠ rhs_bl ∧ lhs ≠ rhs_dl := by
  dsimp only
  have hlhs_eq : heineBinomialOp (1 / 2 : ℝ) (1 / 2) 1
      (fun t ↦ TauCeti.qPochhammerInf (1 * t) (1 / 2) /
        (TauCeti.qPochhammerInf (0 * t) (1 / 2) * TauCeti.qPochhammerInf (0 * t) (1 / 2))) 0 =
      ∑' l : ℕ, (-1 : ℝ) ^ l * (1 / 2 : ℝ) ^ l.choose 2 * (1 / 2 : ℝ) ^ l := by
    rw [heineBinomialOp_def]
    have hfun : (fun t : ℝ ↦ TauCeti.qPochhammerInf (1 * t) (1 / 2) /
        (TauCeti.qPochhammerInf (0 * t) (1 / 2) * TauCeti.qPochhammerInf (0 * t) (1 / 2))) =
        fun t ↦ TauCeti.qPochhammerInf (1 * t) (1 / 2) := funext fun t ↦ by simp
    rw [hfun]
    refine tsum_congr fun l ↦ ?_
    rw [heineWeight_succ_left, zero_add, QAnalogue.qBinom_self, one_mul,
      iterate_chenLiuDeriv_qPochhammerInf (q := (1 / 2 : ℝ)) (by norm_num) 1 l 0,
      mul_zero, TauCeti.qPochhammerInf_zero_left, mul_one]
    ring
  have hs := summable_neg_choose_mul_pow (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have hlhs_le : heineBinomialOp (1 / 2 : ℝ) (1 / 2) 1
      (fun t ↦ TauCeti.qPochhammerInf (1 * t) (1 / 2) /
        (TauCeti.qPochhammerInf (0 * t) (1 / 2) * TauCeti.qPochhammerInf (0 * t) (1 / 2))) 0 ≤
      3 / 4 := by
    rw [hlhs_eq, hs.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hs).tsum_eq_zero_add]
    have htail := tsum_le_geom_shift (C := (1 / 2 : ℝ)) (r := (1 / 2 : ℝ))
      (by norm_num) (by norm_num) ((summable_nat_add_iff 2).mpr hs) fun m ↦ by
        refine (le_abs_self _).trans ?_
        rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_nonneg (by norm_num)]
        have hpow_half : (1 / 2 : ℝ) ^ (m + 2).choose 2 ≤ 1 / 2 := by
          simpa using pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
            (one_le_choose_two_add_two m)
        exact mul_le_mul_of_nonneg_right hpow_half (by positivity)
    norm_num at htail ⊢; linarith
  have hinner : ∀ l : ℕ, (∑ m ∈ Finset.range (l + 1),
      QAnalogue.qBinom (1 / 2 : ℝ) l m * hahnPoly m (1 / 2) 0 0 0 * (1 : ℝ) ^ (l - m)) = 1 :=
    fun l ↦ by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro m _ hm; rw [hahnPoly_zero_left, zero_pow hm, mul_zero, zero_mul]
      · simp
  have hrhs_bl : (TauCeti.qPochhammerInf ((1 : ℝ) * 0) (1 / 2) /
      (TauCeti.qPochhammerInf (0 * 0) (1 / 2) * TauCeti.qPochhammerInf (0 * 0) (1 / 2))) *
      ∑' l : ℕ, (TauCeti.qPochhammer ((1 / 2 : ℝ) ^ 1) (1 / 2) l /
          (TauCeti.qPochhammer (1 / 2) (1 / 2) l * TauCeti.qPochhammer (1 * 0) (1 / 2) l)) *
        (0 : ℝ) ^ l * ∑ m ∈ Finset.range (l + 1),
          QAnalogue.qBinom (1 / 2) l m * hahnPoly m (1 / 2) (0 * 0) 0 0 *
            (1 : ℝ) ^ (l - m) = 1 := by
    simp only [mul_zero, TauCeti.qPochhammerInf_zero_left, mul_one, div_one, one_mul]
    rw [tsum_eq_single 0]
    · simp
    · intro l hl; rw [zero_pow hl, mul_zero, zero_mul]
  have hrhs_dl : (TauCeti.qPochhammerInf ((1 : ℝ) * 0) (1 / 2) /
      (TauCeti.qPochhammerInf (0 * 0) (1 / 2) * TauCeti.qPochhammerInf (0 * 0) (1 / 2))) *
      ∑' l : ℕ, (TauCeti.qPochhammer ((1 / 2 : ℝ) ^ 1) (1 / 2) l /
          (TauCeti.qPochhammer (1 / 2) (1 / 2) l * TauCeti.qPochhammer (1 * 0) (1 / 2) l)) *
        (1 / 2 : ℝ) ^ l * ∑ m ∈ Finset.range (l + 1),
          QAnalogue.qBinom (1 / 2) l m * hahnPoly m (1 / 2) (0 * 0) 0 0 *
            (1 : ℝ) ^ (l - m) = 2 := by
    simp only [mul_zero, TauCeti.qPochhammerInf_zero_left, mul_one, div_one, one_mul, pow_one]
    have hcongr : (∑' l : ℕ, (TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 2) l /
        (TauCeti.qPochhammer (1 / 2) (1 / 2) l * TauCeti.qPochhammer 0 (1 / 2) l)) *
        (1 / 2 : ℝ) ^ l * ∑ m ∈ Finset.range (l + 1),
          QAnalogue.qBinom (1 / 2) l m * hahnPoly m (1 / 2) 0 0 0 * (1 : ℝ) ^ (l - m)) =
        ∑' l : ℕ, (1 / 2 : ℝ) ^ l := tsum_congr fun l ↦ by
      have hne := qPochhammer_self_ne_zero_of_norm_lt_one (q := (1 / 2 : ℝ)) (by norm_num) l
      rw [hinner l, TauCeti.qPochhammer_zero_left]
      field_simp [hne]
    rw [hcongr, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  refine ⟨?_, ?_⟩
  · rw [hrhs_bl]; linarith
  · rw [hrhs_dl]; linarith

end Errata1to5

/-! ### Counterexamples for Errata 6–10 (Theorems 6, 9, 10, 11, 12) -/

section Errata6to10

/-- For $\lVert q \rVert < 1$, the partial theta generating series
$\sum_{k=0}^\infty q^{-\binom{k}{2}} \Phi_k^{(q^n)}(b, x \mid q) y^k$ diverges at
$q = 1/2, n = 0, b = 0, x = 1, y = 1$ and at $q = 1/2, n = 1, b = 1/2, x = 0, y = 1$. -/
theorem erratum6_thm6_diverges :
    ¬ Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (-(k.choose 2 : ℤ)) *
        hahnPoly k (1 / 2) ((1 / 2) ^ 0) 0 1 * (1 : ℝ) ^ k) ∧
    ¬ Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (-(k.choose 2 : ℤ)) *
        hahnPoly k (1 / 2) ((1 / 2) ^ 1) (1 / 2) 0 * (1 : ℝ) ^ k) := by
  refine ⟨?_, ?_⟩
  · intro hs
    have hle : ∀ k : ℕ, (1 : ℝ) ≤ (1 / 2 : ℝ) ^ (-(k.choose 2 : ℤ)) *
        hahnPoly k (1 / 2) ((1 / 2) ^ 0) 0 1 * (1 : ℝ) ^ k := fun k ↦ by
      rw [pow_zero, hahnPoly_one_param, one_pow, mul_one, mul_one, zpow_neg, zpow_natCast,
        one_div, inv_pow, inv_inv]
      exact one_le_pow₀ (by norm_num)
    have hlim_le : (1 : ℝ) ≤ 0 :=
      le_of_tendsto_of_tendsto tendsto_const_nhds hs.tendsto_atTop_zero
        (Filter.Eventually.of_forall hle)
    linarith
  · intro hs
    have hge : ∀ᶠ k : ℕ in Filter.atTop, (1 : ℝ) ≤ (1 / 2 : ℝ) ^ (-(k.choose 2 : ℤ)) *
        hahnPoly k (1 / 2) ((1 / 2) ^ 1) (1 / 2) 0 * (1 : ℝ) ^ k := by
      filter_upwards [Filter.eventually_ge_atTop 5] with k hk
      rw [pow_one, hahnPoly_zero_right, one_pow, mul_one, zpow_neg, zpow_natCast, one_div,
        inv_pow, inv_inv]
      have hqp : (2⁻¹ : ℝ) ^ k ≤ TauCeti.qPochhammer (2⁻¹ : ℝ) 2⁻¹ k := by
        simpa only [one_div] using qPochhammer_half_half_ge_pow k
      have h2k : 2 * k ≤ k.choose 2 := by
        rw [Nat.choose_two_right]
        obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
        have h4 : 4 * (5 + r) ≤ (5 + r) * (5 + r - 1) := by
          rw [show 5 + r - 1 = 4 + r by omega]; nlinarith
        exact (Nat.le_div_iff_mul_le (by decide)).mpr (by linarith [h4])
      have hpow : (2 : ℝ) ^ (2 * k) ≤ (2 : ℝ) ^ k.choose 2 :=
        pow_le_pow_right₀ (by norm_num) h2k
      have hprod_ge : (1 : ℝ) ≤ (2 : ℝ) ^ k.choose 2 * ((2⁻¹ : ℝ) ^ k * (2⁻¹ : ℝ) ^ k) := by
        calc
          (1 : ℝ) = (2 : ℝ) ^ (2 * k) * ((2⁻¹ : ℝ) ^ k * (2⁻¹ : ℝ) ^ k) := by
                rw [two_mul, pow_add]; ring_nf; simp
          _ ≤ (2 : ℝ) ^ k.choose 2 * ((2⁻¹ : ℝ) ^ k * (2⁻¹ : ℝ) ^ k) := by gcongr
      have hmul_le : (2 : ℝ) ^ k.choose 2 * ((2⁻¹ : ℝ) ^ k * (2⁻¹ : ℝ) ^ k) ≤
          (2 : ℝ) ^ k.choose 2 *
            (TauCeti.qPochhammer (2⁻¹ : ℝ) 2⁻¹ k * (2⁻¹ : ℝ) ^ k) := by gcongr
      exact hprod_ge.trans hmul_le
    have hlim_le : (1 : ℝ) ≤ 0 :=
      le_of_tendsto_of_tendsto tendsto_const_nhds hs.tendsto_atTop_zero hge
    linarith

/-- Both $(x y; q)_\infty {}_2\phi_1(q^n, 0; -x y; q, b y)$ and
$(x y; q)_\infty {}_2\phi_1(q^n, 0; x y; q, b y)$ fail for the second $q$-exponential generating
series at $q = 1/2, n = 0, b = 0, x = 1, y = 1$ and at $q = 1/2, n = 1, b = 1/2, x = 0,
y = 1/2$. -/
theorem erratum7_thm9 :
    (∑' m : ℕ, (1 / 2 : ℝ) ^ m.choose 2 * hahnPoly m (1 / 2) ((1 / 2) ^ 0) 0 1 *
        (1 : ℝ) ^ m / TauCeti.qPochhammer (1 / 2) (1 / 2) m ≠
      TauCeti.qPochhammerInf (1 * 1 : ℝ) (1 / 2) *
        phi21 ((1 / 2 : ℝ) ^ 0) 0 (-(1 * 1)) (1 / 2) (0 * 1)) ∧
    (∑' m : ℕ, (1 / 2 : ℝ) ^ m.choose 2 * hahnPoly m (1 / 2) ((1 / 2) ^ 1) (1 / 2) 0 *
        (1 / 2 : ℝ) ^ m / TauCeti.qPochhammer (1 / 2) (1 / 2) m ≠
      TauCeti.qPochhammerInf (0 * (1 / 2) : ℝ) (1 / 2) *
        phi21 ((1 / 2 : ℝ) ^ 1) 0 (-(0 * (1 / 2))) (1 / 2) (1 / 2 * (1 / 2))) ∧
    (∑' m : ℕ, (1 / 2 : ℝ) ^ m.choose 2 * hahnPoly m (1 / 2) ((1 / 2) ^ 1) (1 / 2) 0 *
        (1 / 2 : ℝ) ^ m / TauCeti.qPochhammer (1 / 2) (1 / 2) m ≠
      TauCeti.qPochhammerInf (0 * (1 / 2) : ℝ) (1 / 2) *
        phi21 ((1 / 2 : ℝ) ^ 1) 0 (0 * (1 / 2)) (1 / 2) (1 / 2 * (1 / 2))) := by
  have hcase1 : (3 : ℝ) ≤ ∑' m : ℕ, (1 / 2 : ℝ) ^ m.choose 2 *
      hahnPoly m (1 / 2) ((1 / 2) ^ 0) 0 1 * (1 : ℝ) ^ m /
        TauCeti.qPochhammer (1 / 2) (1 / 2) m := by
    have hsimp : (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m.choose 2 * hahnPoly m (1 / 2) ((1 / 2) ^ 0) 0 1 *
        (1 : ℝ) ^ m / TauCeti.qPochhammer (1 / 2) (1 / 2) m) =
        fun m ↦ (1 / 2 : ℝ) ^ m.choose 2 / TauCeti.qPochhammer (1 / 2) (1 / 2) m :=
      funext fun m ↦ by rw [pow_zero, hahnPoly_one_param, one_pow, mul_one, mul_one]
    have hcongr : (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m.choose 2 / TauCeti.qPochhammer (1 / 2) (1 / 2) m) =
        fun m ↦ (-1 : ℝ) ^ m * (1 / 2 : ℝ) ^ m.choose 2 * (-1 : ℝ) ^ m /
          TauCeti.qPochhammer (1 / 2) (1 / 2) m := funext fun m ↦ by
      have hsq : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      calc
        (1 / 2 : ℝ) ^ m.choose 2 / TauCeti.qPochhammer (1 / 2) (1 / 2) m
            = ((-1 : ℝ) ^ m * (-1 : ℝ) ^ m) * (1 / 2 : ℝ) ^ m.choose 2 /
                TauCeti.qPochhammer (1 / 2) (1 / 2) m := by rw [hsq, one_mul]
        _ = _ := by ring
    have hs : Summable fun m : ℕ ↦
        (1 / 2 : ℝ) ^ m.choose 2 / TauCeti.qPochhammer (1 / 2) (1 / 2) m := by
      rw [hcongr]
      exact (hasSum_euler_qPochhammerInf (q := (1 / 2 : ℝ)) (by norm_num) (-1 : ℝ)).summable
    have hle := hs.sum_le_tsum (Finset.range 2) fun m _ ↦
      div_nonneg (by positivity) (qp_half_bounds m).1
    norm_num [Finset.sum_range_succ, TauCeti.qPochhammer_one] at hle
    rw [hsimp]
    exact hle
  have hcase2_lhs : ∑' m : ℕ, (1 / 2 : ℝ) ^ m.choose 2 *
      hahnPoly m (1 / 2) ((1 / 2) ^ 1) (1 / 2) 0 * (1 / 2 : ℝ) ^ m /
        TauCeti.qPochhammer (1 / 2) (1 / 2) m ≤ 31 / 24 := by
    have hcongr : (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m.choose 2 *
        hahnPoly m (1 / 2) ((1 / 2) ^ 1) (1 / 2) 0 * (1 / 2 : ℝ) ^ m /
          TauCeti.qPochhammer (1 / 2) (1 / 2) m) =
        fun m ↦ (1 / 2 : ℝ) ^ m.choose 2 * (1 / 4 : ℝ) ^ m := funext fun m ↦ by
      rw [pow_one, hahnPoly_zero_right]
      have hne := qPochhammer_self_ne_zero_of_norm_lt_one (q := (1 / 2 : ℝ)) (by norm_num) m
      rw [show (1 / 4 : ℝ) ^ m = (1 / 2 : ℝ) ^ m * (1 / 2 : ℝ) ^ m by rw [← mul_pow]; norm_num]
      field_simp [hne]
    rw [hcongr]
    have hs : Summable fun m : ℕ ↦ (1 / 2 : ℝ) ^ m.choose 2 * (1 / 4 : ℝ) ^ m :=
      Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦
        mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)))
        (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1))
    rw [hs.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hs).tsum_eq_zero_add]
    have htail := tsum_le_geom_shift (C := (1 / 2 : ℝ)) (r := (1 / 4 : ℝ))
      (by norm_num) (by norm_num) ((summable_nat_add_iff 2).mpr hs) fun m ↦ by
        have hpow_half : (1 / 2 : ℝ) ^ (m + 2).choose 2 ≤ 1 / 2 := by
          simpa using pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
            (one_le_choose_two_add_two m)
        exact mul_le_mul_of_nonneg_right hpow_half (by positivity)
    norm_num at htail ⊢
    linarith
  have hcase2_rhs : TauCeti.qPochhammerInf (0 * (1 / 2) : ℝ) (1 / 2) *
      phi21 ((1 / 2 : ℝ) ^ 1) 0 (0 * (1 / 2)) (1 / 2) (1 / 2 * (1 / 2)) = 4 / 3 := by
    rw [zero_mul]; exact phi21_half_zero_zero_half_quarter
  refine ⟨?_, ?_, ?_⟩
  · rw [mul_one, TauCeti.qPochhammerInf_one_left, zero_mul]; linarith
  · rw [show -(0 * (1 / 2 : ℝ)) = 0 * (1 / 2) by ring, hcase2_rhs]; linarith
  · rw [hcase2_rhs]; linarith

/-- At $n = 1, k = 0, q = 1/2, b = 0, x = 0, y = 1/2, z = 1/2$, varying $a = 0$ vs. $a = 1$
changes $\sum_{m=0}^\infty \Phi_m^{(q^n)}(a, x \mid q) \Phi_m^{(q^k)}(b, y \mid q) z^m$ ($1$ vs.
$\ge 9/8$), whereas the $a$-free triple sum has $(q^0; q)_1 = 0$ in its $(i = 0, l = 1)$
denominator and evaluates to $1 \ne \mathrm{LHS}(a=1)$. -/
theorem erratum8_thm10 :
    let lhs : ℝ → ℝ := fun a ↦ ∑' m : ℕ,
      hahnPoly m (1 / 2) ((1 / 2) ^ 1) a 0 * hahnPoly m (1 / 2) ((1 / 2) ^ 0) 0 (1 / 2) *
        (1 / 2 : ℝ) ^ m
    let printedRHS : ℝ := ∑' m : ℕ,
      TauCeti.qPochhammer ((1 / 2 : ℝ) ^ 0) (1 / 2) m * TauCeti.qPochhammer (1 / 2) (1 / 2) m *
        (0 * (1 / 2 : ℝ)) ^ m * ∑' i : ℕ,
          (TauCeti.qPochhammer ((1 / 2 : ℝ) ^ 1) (1 / 2) i * ((1 / 2 : ℝ) * (1 / 2)) ^ i /
            ((TauCeti.qPochhammer (1 / 2) (1 / 2) i) ^ 2 *
              TauCeti.qPochhammer (0 * (1 / 2) * (1 / 2) : ℝ) (1 / 2) (m + i + 1))) *
          ∑' l : ℕ, TauCeti.qPochhammer ((1 / 2 : ℝ) ^ (1 + i)) (1 / 2) l * (0 : ℝ) ^ (m - l) /
            (TauCeti.qPochhammer ((1 / 2 : ℝ) ^ i) (1 / 2) l *
              TauCeti.qPochhammer (1 / 2) (1 / 2) l *
              TauCeti.qPochhammer (1 / 2) (1 / 2) (m - l))
    TauCeti.qPochhammer ((1 / 2 : ℝ) ^ (0 : ℕ)) (1 / 2) 1 = 0 ∧
      lhs 0 = 1 ∧ 9 / 8 ≤ lhs 1 ∧ lhs 1 ≠ printedRHS := by
  dsimp only
  have hden0 : TauCeti.qPochhammer ((1 / 2 : ℝ) ^ (0 : ℕ)) (1 / 2) 1 = 0 := by simp
  have hlhs0 : (∑' m : ℕ, hahnPoly m (1 / 2 : ℝ) ((1 / 2) ^ 1) 0 0 *
      hahnPoly m (1 / 2) ((1 / 2) ^ 0) 0 (1 / 2) * (1 / 2 : ℝ) ^ m) = 1 := by
    rw [tsum_eq_single 0]
    · simp
    · intro m hm; rw [hahnPoly_zero_right, zero_pow hm, mul_zero, zero_mul, zero_mul]
  have hlhs1_congr : (fun m : ℕ ↦ hahnPoly m (1 / 2 : ℝ) ((1 / 2) ^ 1) 1 0 *
      hahnPoly m (1 / 2) ((1 / 2) ^ 0) 0 (1 / 2) * (1 / 2 : ℝ) ^ m) =
      fun m ↦ TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 2) m * (1 / 4 : ℝ) ^ m := funext fun m ↦ by
    rw [pow_one, pow_zero, hahnPoly_zero_right, hahnPoly_one_param, one_pow, mul_one,
      show (1 / 4 : ℝ) ^ m = (1 / 2 : ℝ) ^ m * (1 / 2 : ℝ) ^ m by rw [← mul_pow]; norm_num]
    ring
  have hlhs1_sum : Summable fun m : ℕ ↦ TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 2) m *
      (1 / 4 : ℝ) ^ m := Summable.of_nonneg_of_le
    (fun m ↦ mul_nonneg (qp_half_bounds m).1 (by positivity))
    (fun m ↦ mul_le_of_le_one_left (by positivity) (qp_half_bounds m).2)
    (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1))
  have hlhs1_ge : (9 / 8 : ℝ) ≤ ∑' m : ℕ, hahnPoly m (1 / 2 : ℝ) ((1 / 2) ^ 1) 1 0 *
      hahnPoly m (1 / 2) ((1 / 2) ^ 0) 0 (1 / 2) * (1 / 2 : ℝ) ^ m := by
    rw [hlhs1_congr]
    have hle := hlhs1_sum.sum_le_tsum (Finset.range 2) fun m _ ↦
      mul_nonneg (qp_half_bounds m).1 (by positivity)
    norm_num [Finset.sum_range_succ, TauCeti.qPochhammer_one] at hle
    exact hle
  have hrhs_eq : (∑' m : ℕ,
      TauCeti.qPochhammer ((1 / 2 : ℝ) ^ 0) (1 / 2) m * TauCeti.qPochhammer (1 / 2) (1 / 2) m *
        (0 * (1 / 2 : ℝ)) ^ m * ∑' i : ℕ,
          (TauCeti.qPochhammer ((1 / 2 : ℝ) ^ 1) (1 / 2) i * ((1 / 2 : ℝ) * (1 / 2)) ^ i /
            ((TauCeti.qPochhammer (1 / 2) (1 / 2) i) ^ 2 *
              TauCeti.qPochhammer (0 * (1 / 2) * (1 / 2) : ℝ) (1 / 2) (m + i + 1))) *
          ∑' l : ℕ, TauCeti.qPochhammer ((1 / 2 : ℝ) ^ (1 + i)) (1 / 2) l * (0 : ℝ) ^ (m - l) /
            (TauCeti.qPochhammer ((1 / 2 : ℝ) ^ i) (1 / 2) l *
              TauCeti.qPochhammer (1 / 2) (1 / 2) l *
              TauCeti.qPochhammer (1 / 2) (1 / 2) (m - l))) = 1 := by
    rw [tsum_eq_single 0]
    · simp only [pow_zero, TauCeti.qPochhammer_zero, mul_one, one_mul, zero_mul, zero_add,
        Nat.zero_sub, TauCeti.qPochhammer_zero_left]
      rw [tsum_eq_single 0]
      · simp only [TauCeti.qPochhammer_zero, one_pow, mul_one, div_one, pow_zero, add_zero]
        rw [tsum_eq_single 0]
        · simp
        · intro l hl
          obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl
          simp [TauCeti.qPochhammer_one_left_succ]
      · intro i hi
        have hnot : ¬ Summable fun l : ℕ ↦
            TauCeti.qPochhammer ((1 / 2 : ℝ) ^ (1 + i)) (1 / 2) l * (1 : ℝ) /
              (TauCeti.qPochhammer ((1 / 2 : ℝ) ^ i) (1 / 2) l *
                TauCeti.qPochhammer (1 / 2) (1 / 2) l * 1) := by
          intro hsum
          have hge : ∀ l : ℕ, (1 / 4 : ℝ) ≤
              TauCeti.qPochhammer ((1 / 2 : ℝ) ^ (1 + i)) (1 / 2) l * (1 : ℝ) /
                (TauCeti.qPochhammer ((1 / 2 : ℝ) ^ i) (1 / 2) l *
                  TauCeti.qPochhammer (1 / 2) (1 / 2) l * 1) := fun l ↦ by
            have hle1 : (1 / 2 : ℝ) ^ (1 + i) ≤ 1 / 2 := by
              simpa using pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
                (by omega : 1 ≤ 1 + i)
            have hnum : (1 / 4 : ℝ) ≤ TauCeti.qPochhammer ((1 / 2 : ℝ) ^ (1 + i)) (1 / 2) l :=
              (qPochhammer_half_half_ge_quarter l).trans
                (qPochhammer_antitone_left hle1 (by norm_num) (by norm_num) (by norm_num) l)
            have hden1 := qPochhammer_nonneg_and_le_one (a := (1 / 2 : ℝ) ^ i)
              (q := (1 / 2 : ℝ)) (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
              (by norm_num) (by norm_num) l
            have hden2 := qp_half_bounds l
            have hi_pos := TauCeti.qPochhammer_pos (a := (1 / 2 : ℝ) ^ i) (q := (1 / 2 : ℝ))
              (pow_lt_one₀ (by norm_num) (by norm_num) hi) (by norm_num) (by norm_num) l
            have hq_pos := TauCeti.qPochhammer_pos (a := (1 / 2 : ℝ)) (q := (1 / 2 : ℝ))
              (by norm_num) (by norm_num) (by norm_num) l
            rw [le_div_iff₀ (by positivity), mul_one]
            nlinarith [hden1.1, hden1.2, hden2.1, hden2.2]
          have hlim_le : (1 / 4 : ℝ) ≤ 0 :=
            le_of_tendsto_of_tendsto tendsto_const_nhds hsum.tendsto_atTop_zero
              (Filter.Eventually.of_forall hge)
          linarith
        rw [tsum_eq_zero_of_not_summable (by simpa using hnot), mul_zero]
    · intro m hm; rw [zero_mul, zero_pow hm, mul_zero, zero_mul]
  refine ⟨hden0, hlhs0, hlhs1_ge, ?_⟩
  rw [hrhs_eq]
  linarith

/-- At $q = 1/2, n = 1, k = 0, a = 1/2, b = 0, x = 0, y = 1/2, z = 1/2$, the Rogers-type
bilinear series equals $8/7$ while the $(b z)^m$ sum equals $1$; and replacing $(b z)^m$ by $a^m$
without $(-1)^{m-l} q^{\binom{m-l}{2}}$ still fails at $q = 1/2, n = 1, k = 1, a = 1/2,
b = 1/2, x = 0, y = 0, z = 1/2$. -/
theorem erratum9_thm11 :
    (∑' m : ℕ, hahnPoly m (1 / 2 : ℝ) ((1 / 2) ^ 1) (1 / 2) 0 *
        hahnPoly m (1 / 2) ((1 / 2) ^ 0) 0 (1 / 2) * (1 / 2 : ℝ) ^ m /
          TauCeti.qPochhammer (1 / 2) (1 / 2) m ≠
      (TauCeti.qPochhammerInf ((1 / 2 : ℝ) ^ 0 * 0 * 0 * (1 / 2)) (1 / 2) /
          (TauCeti.qPochhammerInf (0 * (1 / 2) * (1 / 2) : ℝ) (1 / 2) *
            TauCeti.qPochhammerInf (0 * 0 * (1 / 2) : ℝ) (1 / 2))) *
        ∑' m : ℕ, (TauCeti.qPochhammer ((1 / 2 : ℝ) ^ 1) (1 / 2) m /
            (TauCeti.qPochhammer (1 / 2) (1 / 2) m *
              TauCeti.qPochhammer ((1 / 2 : ℝ) ^ 0 * 0 * 0 * (1 / 2)) (1 / 2) m)) *
          (0 * (1 / 2 : ℝ)) ^ m * ∑ l ∈ Finset.range (m + 1),
            QAnalogue.qBinom (1 / 2) m l *
              hahnPoly l (1 / 2) (0 * 0 * (1 / 2)) ((1 / 2) * (1 / 2)) (0 * (1 / 2)) *
              ((1 / 2 : ℝ) ^ 0 * 0 * (1 / 2)) ^ (m - l)) ∧
    (∑' m : ℕ, hahnPoly m (1 / 2 : ℝ) ((1 / 2) ^ 1) (1 / 2) 0 *
        hahnPoly m (1 / 2) ((1 / 2) ^ 1) (1 / 2) 0 * (1 / 2 : ℝ) ^ m /
          TauCeti.qPochhammer (1 / 2) (1 / 2) m ≠
      (TauCeti.qPochhammerInf ((1 / 2 : ℝ) ^ 1 * (1 / 2) * 0 * (1 / 2)) (1 / 2) /
          (TauCeti.qPochhammerInf (0 * 0 * (1 / 2) : ℝ) (1 / 2) *
            TauCeti.qPochhammerInf ((1 / 2) * 0 * (1 / 2) : ℝ) (1 / 2))) *
        ∑' m : ℕ, (TauCeti.qPochhammer ((1 / 2 : ℝ) ^ 1) (1 / 2) m /
            (TauCeti.qPochhammer (1 / 2) (1 / 2) m *
              TauCeti.qPochhammer ((1 / 2 : ℝ) ^ 1 * (1 / 2) * 0 * (1 / 2)) (1 / 2) m)) *
          (1 / 2 : ℝ) ^ m * ∑ l ∈ Finset.range (m + 1),
            QAnalogue.qBinom (1 / 2) m l *
              hahnPoly l (1 / 2) ((1 / 2) * 0 * (1 / 2)) (0 * (1 / 2)) ((1 / 2) * (1 / 2)) *
              ((1 / 2 : ℝ) ^ 1 * (1 / 2) * (1 / 2)) ^ (m - l)) := by
  refine ⟨?_, ?_⟩
  · have hlhs1 : (∑' m : ℕ, hahnPoly m (1 / 2 : ℝ) ((1 / 2) ^ 1) (1 / 2) 0 *
        hahnPoly m (1 / 2) ((1 / 2) ^ 0) 0 (1 / 2) * (1 / 2 : ℝ) ^ m /
          TauCeti.qPochhammer (1 / 2) (1 / 2) m) = 8 / 7 := by
      have hcongr : (fun m : ℕ ↦ hahnPoly m (1 / 2 : ℝ) ((1 / 2) ^ 1) (1 / 2) 0 *
          hahnPoly m (1 / 2) ((1 / 2) ^ 0) 0 (1 / 2) * (1 / 2 : ℝ) ^ m /
            TauCeti.qPochhammer (1 / 2) (1 / 2) m) = fun m ↦ (1 / 8 : ℝ) ^ m := funext fun m ↦ by
        rw [pow_one, pow_zero, hahnPoly_zero_right, hahnPoly_one_param]
        have hne := qPochhammer_self_ne_zero_of_norm_lt_one (q := (1 / 2 : ℝ)) (by norm_num) m
        rw [show (1 / 8 : ℝ) ^ m = (1 / 2 : ℝ) ^ m * (1 / 2 : ℝ) ^ m * (1 / 2 : ℝ) ^ m by
          rw [← mul_pow, ← mul_pow]; norm_num]
        field_simp [hne]
      rw [hcongr, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num
    have hrhs1 : ((TauCeti.qPochhammerInf ((1 / 2 : ℝ) ^ 0 * 0 * 0 * (1 / 2)) (1 / 2) /
        (TauCeti.qPochhammerInf (0 * (1 / 2) * (1 / 2) : ℝ) (1 / 2) *
          TauCeti.qPochhammerInf (0 * 0 * (1 / 2) : ℝ) (1 / 2))) *
        ∑' m : ℕ, (TauCeti.qPochhammer ((1 / 2 : ℝ) ^ 1) (1 / 2) m /
            (TauCeti.qPochhammer (1 / 2) (1 / 2) m *
              TauCeti.qPochhammer ((1 / 2 : ℝ) ^ 0 * 0 * 0 * (1 / 2)) (1 / 2) m)) *
          (0 * (1 / 2 : ℝ)) ^ m * ∑ l ∈ Finset.range (m + 1),
            QAnalogue.qBinom (1 / 2) m l *
              hahnPoly l (1 / 2) (0 * 0 * (1 / 2)) ((1 / 2) * (1 / 2)) (0 * (1 / 2)) *
              ((1 / 2 : ℝ) ^ 0 * 0 * (1 / 2)) ^ (m - l)) = 1 := by
      simp only [mul_zero, zero_mul, TauCeti.qPochhammerInf_zero_left, mul_one, div_one, one_mul]
      rw [tsum_eq_single 0]
      · simp
      · intro m hm; rw [zero_pow hm, mul_zero, zero_mul]
    rw [hlhs1, hrhs1]; norm_num
  · have hlhs2_congr : (fun m : ℕ ↦ hahnPoly m (1 / 2 : ℝ) ((1 / 2) ^ 1) (1 / 2) 0 *
        hahnPoly m (1 / 2) ((1 / 2) ^ 1) (1 / 2) 0 * (1 / 2 : ℝ) ^ m /
          TauCeti.qPochhammer (1 / 2) (1 / 2) m) =
        fun m ↦ TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 2) m * (1 / 8 : ℝ) ^ m := funext fun m ↦ by
      rw [pow_one, hahnPoly_zero_right]
      have hne := qPochhammer_self_ne_zero_of_norm_lt_one (q := (1 / 2 : ℝ)) (by norm_num) m
      rw [show (1 / 8 : ℝ) ^ m = (1 / 2 : ℝ) ^ m * (1 / 2 : ℝ) ^ m * (1 / 2 : ℝ) ^ m by
        rw [← mul_pow, ← mul_pow]; norm_num]
      field_simp [hne]
    have hlhs2_sum : Summable fun m : ℕ ↦ TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 2) m *
        (1 / 8 : ℝ) ^ m := Summable.of_nonneg_of_le
      (fun m ↦ mul_nonneg (qp_half_bounds m).1 (by positivity))
      (fun m ↦ mul_le_of_le_one_left (by positivity) (qp_half_bounds m).2)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 8 : ℝ) < 1))
    have hlhs2_le : (∑' m : ℕ, TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 2) m *
        (1 / 8 : ℝ) ^ m) ≤ 15 / 14 := by
      rw [hlhs2_sum.tsum_eq_zero_add]
      have hgeom : Summable fun m : ℕ ↦ (1 / 2 : ℝ) * (1 / 8 : ℝ) ^ (m + 1) :=
        ((summable_geometric_of_lt_one (by norm_num)
          (by norm_num : (1 / 8 : ℝ) < 1)).comp_injective (add_left_injective 1)).mul_left (1 / 2)
      have htail := ((summable_nat_add_iff 1).mpr hlhs2_sum).tsum_le_tsum (fun m ↦ by
        have hqp_le : TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 2) (m + 1) ≤ 1 / 2 := by
          rw [TauCeti.qPochhammer_succ_left]
          have hle1 := (qPochhammer_nonneg_and_le_one (a := (1 / 2 : ℝ) * (1 / 2))
            (q := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) m).2
          linarith
        exact mul_le_mul_of_nonneg_right hqp_le (by positivity)) hgeom
      have hgeom_val : (∑' m : ℕ, (1 / 2 : ℝ) * (1 / 8 : ℝ) ^ (m + 1)) = 1 / 14 := by
        have hg : (fun m : ℕ ↦ (1 / 2 : ℝ) * (1 / 8 : ℝ) ^ (m + 1)) =
            fun m ↦ (1 / 16 : ℝ) * (1 / 8 : ℝ) ^ m := funext fun m ↦ by rw [pow_add]; ring
        rw [hg, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        norm_num
      norm_num at htail ⊢
      linarith
    have hrhs2_eq : ((TauCeti.qPochhammerInf ((1 / 2 : ℝ) ^ 1 * (1 / 2) * 0 * (1 / 2)) (1 / 2) /
        (TauCeti.qPochhammerInf (0 * 0 * (1 / 2) : ℝ) (1 / 2) *
          TauCeti.qPochhammerInf ((1 / 2) * 0 * (1 / 2) : ℝ) (1 / 2))) *
        ∑' m : ℕ, (TauCeti.qPochhammer ((1 / 2 : ℝ) ^ 1) (1 / 2) m /
            (TauCeti.qPochhammer (1 / 2) (1 / 2) m *
              TauCeti.qPochhammer ((1 / 2 : ℝ) ^ 1 * (1 / 2) * 0 * (1 / 2)) (1 / 2) m)) *
          (1 / 2 : ℝ) ^ m * ∑ l ∈ Finset.range (m + 1),
            QAnalogue.qBinom (1 / 2) m l *
              hahnPoly l (1 / 2) ((1 / 2) * 0 * (1 / 2)) (0 * (1 / 2)) ((1 / 2) * (1 / 2)) *
              ((1 / 2 : ℝ) ^ 1 * (1 / 2) * (1 / 2)) ^ (m - l)) =
        ∑' m : ℕ, (1 / 2 : ℝ) ^ m * ∑ l ∈ Finset.range (m + 1),
          QAnalogue.qBinom (1 / 2) m l * (1 / 4 : ℝ) ^ l * (1 / 8 : ℝ) ^ (m - l) := by
      simp only [mul_zero, zero_mul, TauCeti.qPochhammerInf_zero_left, mul_one, div_one, one_mul,
        pow_one, TauCeti.qPochhammer_zero_left]
      refine tsum_congr fun m ↦ ?_
      have hne := qPochhammer_self_ne_zero_of_norm_lt_one (q := (1 / 2 : ℝ)) (by norm_num) m
      rw [div_self hne, one_mul]
      congr 1
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [hahnPoly_zero_left]; norm_num
    rw [hlhs2_congr, hrhs2_eq]
    by_cases hs : Summable fun m : ℕ ↦ (1 / 2 : ℝ) ^ m * ∑ l ∈ Finset.range (m + 1),
        QAnalogue.qBinom (1 / 2) m l * (1 / 4 : ℝ) ^ l * (1 / 8 : ℝ) ^ (m - l)
    · have hge := hs.sum_le_tsum (Finset.range 2) fun m _ ↦ by
        refine mul_nonneg (by positivity) (Finset.sum_nonneg fun l _ ↦ ?_)
        have hqb : 0 ≤ QAnalogue.qBinom (1 / 2 : ℝ) m l := by
          by_cases hlm : l ≤ m
          · rw [qBinom_eq_qPochhammer_div_of_norm_lt_one (q := (1 / 2 : ℝ)) (by norm_num) hlm]
            exact div_nonneg (qp_half_bounds m).1
              (mul_nonneg (qp_half_bounds l).1 (qp_half_bounds (m - l)).1)
          · rw [QAnalogue.qBinom_eq_zero_of_lt _ (Nat.lt_of_not_ge hlm)]
        positivity
      have hfin : (∑ m ∈ Finset.range 2, (1 / 2 : ℝ) ^ m * ∑ l ∈ Finset.range (m + 1),
          QAnalogue.qBinom (1 / 2) m l * (1 / 4 : ℝ) ^ l * (1 / 8 : ℝ) ^ (m - l)) = 19 / 16 := by
        norm_num [Finset.sum_range_succ, QAnalogue.qBinom_succ_succ]
      rw [hfin] at hge
      linarith
    · have hlhs2_ge : (1 : ℝ) ≤ ∑' m : ℕ, TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 2) m *
          (1 / 8 : ℝ) ^ m := by
        have hle := hlhs2_sum.sum_le_tsum (Finset.range 1) fun m _ ↦
          mul_nonneg (qp_half_bounds m).1 (by positivity)
        simpa using hle
      rw [tsum_eq_zero_of_not_summable hs]
      linarith

/-- At $q = 1/2, k = 0, b = 0, x = y = z = 1/2$, the double ordinary generating series equals
$16/9$ whereas factoring $((1 - x z)(1 - x y))^{-1}$ outside $(x z; q)_{i+1}^{-1}$ yields
$64/27$. -/
theorem erratum10_thm12_k0 :
    (∑' p : ℕ × ℕ, hahnPoly (p.1 + p.2) (1 / 2 : ℝ) ((1 / 2) ^ 0) 0 (1 / 2) *
        (1 / 2 : ℝ) ^ p.1 * (1 / 2 : ℝ) ^ p.2) = 16 / 9 ∧
    (1 / ((1 - (1 / 2 : ℝ) * (1 / 2)) * (1 - (1 / 2) * (1 / 2))) *
      ∑' i : ℕ, (TauCeti.qPochhammer ((1 / 2 : ℝ) ^ 0) (1 / 2) i * (0 * (1 / 2 : ℝ)) ^ i /
          TauCeti.qPochhammer ((1 / 2) * (1 / 2) : ℝ) (1 / 2) (i + 1)) *
        phi21 ((1 / 2 : ℝ) ^ (0 + i)) (1 / 2) ((1 / 2) ^ (i + 1) * (1 / 2) * (1 / 2))
          (1 / 2) (0 * (1 / 2))) = 64 / 27 ∧
    (∑' p : ℕ × ℕ, hahnPoly (p.1 + p.2) (1 / 2 : ℝ) ((1 / 2) ^ 0) 0 (1 / 2) *
        (1 / 2 : ℝ) ^ p.1 * (1 / 2 : ℝ) ^ p.2) ≠
      1 / ((1 - (1 / 2 : ℝ) * (1 / 2)) * (1 - (1 / 2) * (1 / 2))) *
        ∑' i : ℕ, (TauCeti.qPochhammer ((1 / 2 : ℝ) ^ 0) (1 / 2) i * (0 * (1 / 2 : ℝ)) ^ i /
            TauCeti.qPochhammer ((1 / 2) * (1 / 2) : ℝ) (1 / 2) (i + 1)) *
          phi21 ((1 / 2 : ℝ) ^ (0 + i)) (1 / 2) ((1 / 2) ^ (i + 1) * (1 / 2) * (1 / 2))
            (1 / 2) (0 * (1 / 2)) := by
  have hlhs : (∑' p : ℕ × ℕ, hahnPoly (p.1 + p.2) (1 / 2 : ℝ) ((1 / 2) ^ 0) 0 (1 / 2) *
      (1 / 2 : ℝ) ^ p.1 * (1 / 2 : ℝ) ^ p.2) = 16 / 9 := by
    have hcongr : (fun p : ℕ × ℕ ↦ hahnPoly (p.1 + p.2) (1 / 2 : ℝ) ((1 / 2) ^ 0) 0 (1 / 2) *
        (1 / 2 : ℝ) ^ p.1 * (1 / 2 : ℝ) ^ p.2) =
        fun p : ℕ × ℕ ↦ (1 / 4 : ℝ) ^ p.1 * (1 / 4 : ℝ) ^ p.2 := funext fun p ↦ by
      rw [pow_zero, hahnPoly_one_param, pow_add,
        show (1 / 4 : ℝ) ^ p.1 = (1 / 2 : ℝ) ^ p.1 * (1 / 2 : ℝ) ^ p.1 by
          rw [← mul_pow]; norm_num,
        show (1 / 4 : ℝ) ^ p.2 = (1 / 2 : ℝ) ^ p.2 * (1 / 2 : ℝ) ^ p.2 by
          rw [← mul_pow]; norm_num]
      ring
    have hs : Summable fun n : ℕ ↦ (1 / 4 : ℝ) ^ n :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have hprod : HasSum (fun p : ℕ × ℕ ↦ (1 / 4 : ℝ) ^ p.1 * (1 / 4 : ℝ) ^ p.2)
        ((∑' n : ℕ, (1 / 4 : ℝ) ^ n) * (∑' m : ℕ, (1 / 4 : ℝ) ^ m)) :=
      hs.hasSum.mul hs.hasSum
        (hs.mul_of_nonneg hs (fun _ ↦ by positivity) (fun _ ↦ by positivity))
    rw [hcongr, hprod.tsum_eq, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  have hrhs : (1 / ((1 - (1 / 2 : ℝ) * (1 / 2)) * (1 - (1 / 2) * (1 / 2))) *
      ∑' i : ℕ, (TauCeti.qPochhammer ((1 / 2 : ℝ) ^ 0) (1 / 2) i * (0 * (1 / 2 : ℝ)) ^ i /
          TauCeti.qPochhammer ((1 / 2) * (1 / 2) : ℝ) (1 / 2) (i + 1)) *
        phi21 ((1 / 2 : ℝ) ^ (0 + i)) (1 / 2) ((1 / 2) ^ (i + 1) * (1 / 2) * (1 / 2))
          (1 / 2) (0 * (1 / 2))) = 64 / 27 := by
    have hsum_i : (∑' i : ℕ, (TauCeti.qPochhammer ((1 / 2 : ℝ) ^ 0) (1 / 2) i *
        (0 * (1 / 2 : ℝ)) ^ i /
          TauCeti.qPochhammer ((1 / 2) * (1 / 2) : ℝ) (1 / 2) (i + 1)) *
        phi21 ((1 / 2 : ℝ) ^ (0 + i)) (1 / 2) ((1 / 2) ^ (i + 1) * (1 / 2) * (1 / 2))
          (1 / 2) (0 * (1 / 2))) = 4 / 3 := by
      rw [tsum_eq_single 0]
      · have hphi0 : phi21 ((1 / 2 : ℝ) ^ (0 + 0)) (1 / 2)
            ((1 / 2) ^ (0 + 1) * (1 / 2) * (1 / 2)) (1 / 2) (0 * (1 / 2)) = 1 := by
          rw [phi21_eq_tsum, zero_mul, tsum_eq_single 0]
          · simp
          · intro l hl; rw [zero_pow hl, mul_zero]
        rw [hphi0, mul_one, pow_zero, TauCeti.qPochhammer_zero, pow_zero, mul_one, zero_add,
          TauCeti.qPochhammer_one]
        norm_num
      · intro i hi; rw [zero_mul, zero_pow hi, mul_zero, zero_div, zero_mul]
    rw [hsum_i]; norm_num
  refine ⟨hlhs, hrhs, ?_⟩
  rw [hlhs, hrhs]; norm_num

private noncomputable def thm12DoubleTerm (i m : ℕ) : ℝ :=
  (TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 2) i * (1 / 4 : ℝ) ^ i /
      TauCeti.qPochhammer (1 / 4 : ℝ) (1 / 2) (i + 1)) *
    (TauCeti.qPochhammer ((1 / 2 : ℝ) ^ (1 + i)) (1 / 2) m * (1 / 4 : ℝ) ^ m /
      TauCeti.qPochhammer ((1 / 2 : ℝ) ^ i * (1 / 4)) (1 / 2) (m + 1))

private lemma thm12DoubleTerm_nonneg (i m : ℕ) : 0 ≤ thm12DoubleTerm i m := by
  dsimp [thm12DoubleTerm]
  have h1 := (qp_half_bounds i).1
  have h2 := (qPochhammer_nonneg_and_le_one (a := (1 / 4 : ℝ)) (q := (1 / 2 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (i + 1)).1
  have h3 := (qPochhammer_nonneg_and_le_one (a := (1 / 2 : ℝ) ^ (1 + i)) (q := (1 / 2 : ℝ))
    (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)) (by norm_num) (by norm_num) m).1
  have hpow : (1 / 2 : ℝ) ^ i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h4 := (qPochhammer_nonneg_and_le_one (a := (1 / 2 : ℝ) ^ i * (1 / 4)) (q := (1 / 2 : ℝ))
    (by positivity) (by linarith) (by norm_num) (by norm_num) (m + 1)).1
  positivity

private lemma thm12DoubleTerm_le (i m : ℕ) :
    thm12DoubleTerm i m ≤ 4 * ((1 / 4 : ℝ) ^ i * (1 / 4 : ℝ) ^ m) := by
  dsimp [thm12DoubleTerm]
  have h1 := (qp_half_bounds i).2
  have hqp_ge : ∀ r : ℕ, (1 / 2 : ℝ) ≤ TauCeti.qPochhammer (1 / 4 : ℝ) (1 / 2) r := fun r ↦ by
    simpa only [show (1 : ℝ) - 2 * (1 / 4) = 1 / 2 by norm_num] using
      qPochhammer_half_ge (a := (1 / 4 : ℝ)) (by norm_num) (by norm_num) r
  have h2a := hqp_ge (i + 1)
  have h3b := qPochhammer_nonneg_and_le_one (a := (1 / 2 : ℝ) ^ (1 + i)) (q := (1 / 2 : ℝ))
    (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)) (by norm_num) (by norm_num) m
  have hpow : (1 / 2 : ℝ) ^ i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hle_a : (1 / 2 : ℝ) ^ i * (1 / 4) ≤ 1 / 4 := by nlinarith
  have h4 := (hqp_ge (m + 1)).trans
    (qPochhammer_antitone_left hle_a (by norm_num) (by norm_num) (by norm_num) (m + 1))
  have ha : TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 2) i * (1 / 4 : ℝ) ^ i /
      TauCeti.qPochhammer (1 / 4 : ℝ) (1 / 2) (i + 1) ≤ 2 * (1 / 4 : ℝ) ^ i := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) i]
  have hb : TauCeti.qPochhammer ((1 / 2 : ℝ) ^ (1 + i)) (1 / 2) m * (1 / 4 : ℝ) ^ m /
      TauCeti.qPochhammer ((1 / 2 : ℝ) ^ i * (1 / 4)) (1 / 2) (m + 1) ≤ 2 * (1 / 4 : ℝ) ^ m := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) m]
  have hmul_le := mul_le_mul ha hb (div_nonneg (mul_nonneg h3b.1 (by positivity)) (by linarith))
    (by positivity)
  linarith [show (2 * (1 / 4 : ℝ) ^ i) * (2 * (1 / 4 : ℝ) ^ m) =
    4 * ((1 / 4 : ℝ) ^ i * (1 / 4 : ℝ) ^ m) by ring]

private lemma summable_thm12DoubleTerm : Summable (Function.uncurry thm12DoubleTerm) := by
  have hs := summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1)
  have hprod := (hs.mul_of_nonneg hs (fun _ ↦ by positivity) (fun _ ↦ by positivity)).mul_left 4
  exact Summable.of_nonneg_of_le (fun p ↦ thm12DoubleTerm_nonneg p.1 p.2)
    (fun p ↦ thm12DoubleTerm_le p.1 p.2) hprod

private lemma summable_thm12DoubleTerm_row (i : ℕ) : Summable (thm12DoubleTerm i) := by
  have hs := (summable_geometric_of_lt_one (by norm_num)
    (by norm_num : (1 / 4 : ℝ) < 1)).mul_left (4 * (1 / 4 : ℝ) ^ i)
  refine Summable.of_nonneg_of_le (thm12DoubleTerm_nonneg i) (fun m ↦ ?_) hs
  exact (thm12DoubleTerm_le i m).trans_eq (by ring)

private lemma thm12_lhs_eq_double_tsum :
    (∑' p : ℕ × ℕ, hahnPoly (p.1 + p.2) (1 / 2 : ℝ) ((1 / 2) ^ 1) (1 / 2) (1 / 2) *
        (1 / 2 : ℝ) ^ p.1 * (1 / 2 : ℝ) ^ p.2) = ∑' p : ℕ × ℕ, thm12DoubleTerm p.1 p.2 := by
  let f : ℝ → ℝ := fun t ↦ (1 - (1 / 2 : ℝ) * t)⁻¹ * (1 - (1 / 2 : ℝ) * t)⁻¹
  let c : ℕ → ℝ := fun r ↦ ((r : ℝ) + 1) * (1 / 2 : ℝ) ^ r
  have hc_disk : ∀ t : ℝ, ‖t‖ < 2 → Summable fun r : ℕ ↦ ‖c r‖ * ‖t‖ ^ r := fun t ht ↦ by
    refine (summable_succ_mul_pow_half_mul ht).congr fun r ↦ ?_
    dsimp [c]
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((r : ℝ) + 1) * (1 / 2 : ℝ) ^ r)]
  have hc_rho : Summable fun r : ℕ ↦ ‖c r‖ * (1 : ℝ) ^ r := by simpa using hc_disk 1 (by norm_num)
  have hf_tsum : ∀ t : ℝ, ‖t‖ < 2 → f t = ∑' r : ℕ, c r * t ^ r := fun t ht ↦
    inv_one_sub_half_sq_eq_tsum ht
  have hinter := sum_hahnPoly_eq_heineBinomialOp_of_tsum_pow (q := (1 / 2 : ℝ)) (by norm_num)
    (1 / 2 : ℝ) (1 / 2 : ℝ) 1 (c := c) (R := 2) (ρ := 1) (by norm_num) (by norm_num)
    (by norm_num) hc_disk hc_rho hf_tsum
  let F : ℕ × ℕ → ℝ := fun p ↦
    hahnPoly (p.1 + p.2) (1 / 2 : ℝ) ((1 / 2) ^ 1) (1 / 2) (1 / 2) *
      (1 / 2 : ℝ) ^ p.1 * (1 / 2 : ℝ) ^ p.2
  have hF_nn : ∀ p : ℕ × ℕ, 0 ≤ F p := fun p ↦ by
    dsimp [F]
    have hp_nn : 0 ≤ hahnPoly (p.1 + p.2) (1 / 2 : ℝ) ((1 / 2) ^ 1) (1 / 2) (1 / 2) := by
      rw [hahnPoly_def]
      refine Finset.sum_nonneg fun j _ ↦ ?_
      have hqb : 0 ≤ QAnalogue.qBinom (1 / 2 : ℝ) (p.1 + p.2) j := by
        by_cases hjl : j ≤ p.1 + p.2
        · rw [qBinom_eq_qPochhammer_div_of_norm_lt_one (q := (1 / 2 : ℝ)) (by norm_num) hjl]
          exact div_nonneg (qp_half_bounds _).1
            (mul_nonneg (qp_half_bounds j).1 (qp_half_bounds _).1)
        · rw [QAnalogue.qBinom_eq_zero_of_lt _ (Nat.lt_of_not_ge hjl)]
      have hqp := (qp_half_bounds j).1; rw [pow_one]; positivity
    positivity
  have hF_row : ∀ r : ℕ, (∑ i ∈ Finset.range (r + 1), F (i, r - i)) =
      c r * hahnPoly r (1 / 2 : ℝ) ((1 / 2) ^ 1) (1 / 2) (1 / 2) := fun r ↦ by
    have hcon : (∑ i ∈ Finset.range (r + 1), F (i, r - i)) =
        ∑ _i ∈ Finset.range (r + 1),
          hahnPoly r (1 / 2 : ℝ) ((1 / 2) ^ 1) (1 / 2) (1 / 2) * (1 / 2 : ℝ) ^ r := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hir : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      dsimp [F]; rw [Nat.add_sub_cancel' hir, mul_assoc, ← pow_add, Nat.add_sub_cancel' hir]
    rw [hcon, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    dsimp [c]; ring
  have hlhs_eq_op : (∑' p : ℕ × ℕ, F p) = heineBinomialOp (1 / 2 : ℝ) (1 / 2) 1 f (1 / 2) := by
    rw [tsum_prod_eq_tsum_sum_range_of_nonneg hF_nn (hinter.1.congr fun r ↦ (hF_row r).symm),
      ← hinter.2]
    exact tsum_congr hF_row
  change (∑' p : ℕ × ℕ, F p) = ∑' p : ℕ × ℕ, Function.uncurry thm12DoubleTerm p
  rw [hlhs_eq_op, tsum_prod_eq_tsum_sum_range_of_summable summable_thm12DoubleTerm,
    heineBinomialOp_def]
  refine tsum_congr fun l ↦ ?_
  rw [heineWeight_succ_left, zero_add, QAnalogue.qBinom_self, one_mul]
  have hder := iterate_chenLiuDeriv_mul_of_ne_zero (q := (1 / 2 : ℝ)) (by norm_num) l
    (fun t ↦ (1 - (1 / 2 : ℝ) * t)⁻¹) (fun t ↦ (1 - (1 / 2 : ℝ) * t)⁻¹) (x := (1 / 2 : ℝ))
    (by norm_num)
  rw [show f = fun t ↦ (1 - (1 / 2 : ℝ) * t)⁻¹ * (1 - (1 / 2 : ℝ) * t)⁻¹ from rfl, hder,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hil : i ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h1 : TauCeti.qPochhammer ((1 / 2 : ℝ) * (1 / 2)) (1 / 2) (i + 1) ≠ 0 :=
    (TauCeti.qPochhammer_pos (a := (1 / 2 : ℝ) * (1 / 2)) (q := (1 / 2 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) (i + 1)).ne'
  have h2 : TauCeti.qPochhammer ((1 / 2 : ℝ) * ((1 / 2) ^ i * (1 / 2))) (1 / 2) (l - i + 1) ≠ 0 :=
    (TauCeti.qPochhammer_pos (by
      have : (1 / 2 : ℝ) ^ i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num); nlinarith)
      (by norm_num) (by norm_num) (l - i + 1)).ne'
  rw [iterate_chenLiuDeriv_inv_one_sub_mul (q := (1 / 2 : ℝ)) (by norm_num) (1 / 2) i h1,
    iterate_chenLiuDeriv_inv_one_sub_mul (q := (1 / 2 : ℝ)) (by norm_num) (1 / 2) (l - i) h2]
  have hsplit_qp : TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 2) l =
      TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 2) i *
        TauCeti.qPochhammer ((1 / 2 : ℝ) ^ (1 + i)) (1 / 2) (l - i) := by
    have hadd := TauCeti.qPochhammer_add (1 / 2 : ℝ) (1 / 2) i (l - i)
    rwa [Nat.add_sub_cancel' hil, ← pow_succ' (1 / 2 : ℝ) i, show i + 1 = 1 + i by omega] at hadd
  have h12 : (1 / 2 : ℝ) ^ l = (1 / 2 : ℝ) ^ i * (1 / 2 : ℝ) ^ (l - i) := by
    rw [← pow_add, Nat.add_sub_cancel' hil]
  have hpow_half : (1 / 2 : ℝ) ^ l * (1 / 2 : ℝ) ^ i * (1 / 2 : ℝ) ^ (l - i) =
      (1 / 4 : ℝ) ^ i * (1 / 4 : ℝ) ^ (l - i) := by
    rw [h12, show (1 / 4 : ℝ) = (1 / 2) * (1 / 2) by norm_num, mul_pow, mul_pow]; ring
  have hqb_mul := qBinom_mul_qPochhammer_mul_qPochhammer (1 / 2 : ℝ) hil
  dsimp [Function.uncurry, thm12DoubleTerm]
  rw [show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num] at h1 ⊢
  rw [show (1 / 2 : ℝ) * ((1 / 2) ^ i * (1 / 2)) = (1 / 2 : ℝ) ^ i * (1 / 4) by ring]
  calc
    _ = ((1 / 2 : ℝ) ^ l * (1 / 2 : ℝ) ^ i * (1 / 2 : ℝ) ^ (l - i)) *
          (QAnalogue.qBinom (1 / 2) l i * TauCeti.qPochhammer (1 / 2) (1 / 2) i *
            TauCeti.qPochhammer (1 / 2) (1 / 2) (l - i)) /
          (TauCeti.qPochhammer (1 / 4) (1 / 2) (i + 1) *
            TauCeti.qPochhammer ((1 / 2) ^ i * (1 / 4)) (1 / 2) (l - i + 1)) := by ring
    _ = ((1 / 4 : ℝ) ^ i * (1 / 4 : ℝ) ^ (l - i)) * TauCeti.qPochhammer (1 / 2) (1 / 2) l /
          (TauCeti.qPochhammer (1 / 4) (1 / 2) (i + 1) *
            TauCeti.qPochhammer ((1 / 2) ^ i * (1 / 4)) (1 / 2) (l - i + 1)) := by
          rw [hpow_half, mul_assoc (QAnalogue.qBinom (1 / 2 : ℝ) l i), hqb_mul]
    _ = _ := by rw [hsplit_qp]; ring

private lemma thm12_row_eq (i : ℕ) :
    (∑' m : ℕ, thm12DoubleTerm i m) =
      (1 / (1 - (1 / 2 : ℝ) ^ i * (1 / 4))) *
        ((TauCeti.qPochhammer ((1 / 2 : ℝ) ^ 1) (1 / 2) i * ((1 / 2 : ℝ) * (1 / 2)) ^ i /
            TauCeti.qPochhammer ((1 / 2) * (1 / 2) : ℝ) (1 / 2) (i + 1)) *
          phi21 ((1 / 2 : ℝ) ^ (1 + i)) (1 / 2) ((1 / 2) ^ (i + 1) * (1 / 2) * (1 / 2))
            (1 / 2) ((1 / 2) * (1 / 2))) := by
  dsimp [thm12DoubleTerm]
  rw [tsum_mul_left, phi21_eq_tsum]
  simp only [pow_one, show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num,
    show (1 / 2 : ℝ) ^ (i + 1) * (1 / 2) * (1 / 2) = (1 / 2 : ℝ) ^ (i + 1) * (1 / 4) by ring]
  rw [mul_left_comm]; congr 1; rw [← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  have hne := qPochhammer_self_ne_zero_of_norm_lt_one (q := (1 / 2 : ℝ)) (by norm_num) m
  rw [TauCeti.qPochhammer_succ_left ((1 / 2 : ℝ) ^ i * (1 / 4)) (1 / 2) m,
    show (1 / 2 : ℝ) ^ i * (1 / 4) * (1 / 2) = (1 / 2 : ℝ) ^ (i + 1) * (1 / 4) by
      rw [pow_succ]; ring]
  have hne_den : 1 - (1 / 2 : ℝ) ^ i * (1 / 4) ≠ 0 := by
    have : (1 / 2 : ℝ) ^ i * (1 / 4) ≤ 1 / 4 :=
      mul_le_of_le_one_left (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))
    linarith
  field_simp [hne, hne_den]

/-- Even without the extra $(1 - x z)^{-1}$ prefactor, replacing $(1 - q^i x y)^{-1}$ inside the
$i$-sum by $(1 - x y)^{-1}$ outside fails at $q = 1/2, k = 1, b = x = y = z = 1/2$. -/
theorem erratum10_thm12_xy_prefactor :
    (∑' p : ℕ × ℕ, hahnPoly (p.1 + p.2) (1 / 2 : ℝ) ((1 / 2) ^ 1) (1 / 2) (1 / 2) *
        (1 / 2 : ℝ) ^ p.1 * (1 / 2 : ℝ) ^ p.2) ≠
      1 / (1 - (1 / 2 : ℝ) * (1 / 2)) *
        ∑' i : ℕ, (TauCeti.qPochhammer ((1 / 2 : ℝ) ^ 1) (1 / 2) i * ((1 / 2 : ℝ) * (1 / 2)) ^ i /
            TauCeti.qPochhammer ((1 / 2) * (1 / 2) : ℝ) (1 / 2) (i + 1)) *
          phi21 ((1 / 2 : ℝ) ^ (1 + i)) (1 / 2) ((1 / 2) ^ (i + 1) * (1 / 2) * (1 / 2))
            (1 / 2) ((1 / 2) * (1 / 2)) := by
  have hfib := summable_thm12DoubleTerm.hasSum.prod_fiberwise fun i ↦
    (summable_thm12DoubleTerm_row i).hasSum
  have hsum_rows : Summable fun i : ℕ ↦ ∑' m : ℕ, thm12DoubleTerm i m := hfib.summable
  have hlhs_rows : (∑' p : ℕ × ℕ, hahnPoly (p.1 + p.2) (1 / 2 : ℝ) ((1 / 2) ^ 1) (1 / 2) (1 / 2) *
      (1 / 2 : ℝ) ^ p.1 * (1 / 2 : ℝ) ^ p.2) = ∑' i : ℕ, ∑' m : ℕ, thm12DoubleTerm i m := by
    rw [thm12_lhs_eq_double_tsum]; exact hfib.tsum_eq.symm
  let A : ℕ → ℝ := fun i ↦
    (TauCeti.qPochhammer ((1 / 2 : ℝ) ^ 1) (1 / 2) i * ((1 / 2 : ℝ) * (1 / 2)) ^ i /
        TauCeti.qPochhammer ((1 / 2) * (1 / 2) : ℝ) (1 / 2) (i + 1)) *
      phi21 ((1 / 2 : ℝ) ^ (1 + i)) (1 / 2) ((1 / 2) ^ (i + 1) * (1 / 2) * (1 / 2))
        (1 / 2) ((1 / 2) * (1 / 2))
  have hpow_le : ∀ i : ℕ, (1 / 2 : ℝ) ^ i * (1 / 4) ≤ 1 / 4 := fun i ↦
    mul_le_of_le_one_left (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))
  have hden_pos : ∀ i : ℕ, 0 < 1 - (1 / 2 : ℝ) ^ i * (1 / 4) := fun i ↦ by linarith [hpow_le i]
  have hA_nonneg : ∀ i : ℕ, 0 ≤ A i := fun i ↦ by
    have hsum_nn : 0 ≤ ∑' m : ℕ, thm12DoubleTerm i m :=
      tsum_nonneg fun m ↦ thm12DoubleTerm_nonneg i m
    rw [thm12_row_eq i] at hsum_nn
    exact nonneg_of_mul_nonneg_right hsum_nn (one_div_pos.mpr (hden_pos i))
  have hA_summable : Summable A := Summable.of_nonneg_of_le hA_nonneg (fun i ↦ by
    have hle1 : 1 ≤ 1 / (1 - (1 / 2 : ℝ) ^ i * (1 / 4)) := by
      rw [le_div_iff₀ (hden_pos i), one_mul]
      linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) i]
    change A i ≤ ∑' m : ℕ, thm12DoubleTerm i m
    rw [thm12_row_eq i]; exact le_mul_of_one_le_left (hA_nonneg i) hle1) hsum_rows
  have hrhs_eq : (1 / (1 - (1 / 2 : ℝ) * (1 / 2)) * ∑' i : ℕ, A i) =
      ∑' i : ℕ, (1 / (1 - (1 / 4 : ℝ))) * A i := by rw [← tsum_mul_left]; norm_num
  have hlt : (∑' i : ℕ, ∑' m : ℕ, thm12DoubleTerm i m) <
      ∑' i : ℕ, (1 / (1 - (1 / 4 : ℝ))) * A i := by
    refine hsum_rows.tsum_lt_tsum (i := 1) (fun i ↦ ?_) ?_ (hA_summable.mul_left _)
    · rw [thm12_row_eq i]
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith [hpow_le i]))
        (hA_nonneg i)
    · rw [thm12_row_eq 1]
      have hA1_pos : 0 < A 1 := by
        dsimp [A]
        have hphi_sum : Summable fun m : ℕ ↦
            TauCeti.qPochhammer ((1 / 2 : ℝ) ^ (1 + 1)) (1 / 2) m *
              TauCeti.qPochhammer (1 / 2) (1 / 2) m /
              (TauCeti.qPochhammer (1 / 2) (1 / 2) m *
                TauCeti.qPochhammer ((1 / 2) ^ (1 + 1) * (1 / 2) * (1 / 2)) (1 / 2) m) *
              ((1 / 2 : ℝ) * (1 / 2)) ^ m :=
          summable_phi21_term ((1 / 2 : ℝ) ^ (1 + 1)) (1 / 2 : ℝ)
            (c := (1 / 2 : ℝ) ^ (1 + 1) * (1 / 2) * (1 / 2)) (q := (1 / 2 : ℝ))
            (z := (1 / 2 : ℝ) * (1 / 2)) (by norm_num) (by norm_num) fun m _ ↦ by
              have : (1 / 2 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num); nlinarith
        have hphi_ge1 : (1 : ℝ) ≤ phi21 ((1 / 2 : ℝ) ^ (1 + 1)) (1 / 2)
            ((1 / 2) ^ (1 + 1) * (1 / 2) * (1 / 2)) (1 / 2) ((1 / 2) * (1 / 2)) := by
          rw [phi21_eq_tsum]
          simpa using hphi_sum.sum_le_tsum (Finset.range 1) fun m _ ↦ by
            have h1 := (qPochhammer_nonneg_and_le_one (a := (1 / 2 : ℝ) ^ (1 + 1))
              (q := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) m).1
            have h2 := (qp_half_bounds m).1
            have h3 := (qPochhammer_nonneg_and_le_one
              (a := (1 / 2 : ℝ) ^ (1 + 1) * (1 / 2) * (1 / 2)) (q := (1 / 2 : ℝ))
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) m).1
            positivity
        have hpre_pos : 0 < TauCeti.qPochhammer ((1 / 2 : ℝ) ^ 1) (1 / 2) 1 *
            ((1 / 2 : ℝ) * (1 / 2)) ^ 1 /
              TauCeti.qPochhammer ((1 / 2) * (1 / 2) : ℝ) (1 / 2) (1 + 1) := by
          norm_num [TauCeti.qPochhammer_succ, TauCeti.qPochhammer_one]
        exact mul_pos hpre_pos (by linarith)
      exact mul_lt_mul_of_pos_right (by norm_num) hA1_pos
  change (∑' p : ℕ × ℕ, _) ≠ 1 / (1 - (1 / 2 : ℝ) * (1 / 2)) * ∑' i : ℕ, A i
  rw [hlhs_rows, hrhs_eq]; exact hlt.ne

end Errata6to10

/-! ### Non-Vacuity: Intended-Domain Joint-Satisfiability Witnesses (Theorems 1–13) -/

section NonVacuity

/-- Joint satisfiability of all standing and local unit-disk hypotheses on nonzero real parameters
(`q = a = b = c = d = x = y = z = 1/2`, `n = k = 1`): $0 < \lVert q \rVert < 1$, all parameters
nonzero, all $q$-shifted products inside the open unit disk, and nonvanishing infinite
$q$-Pochhammer denominators. -/
theorem thm1_to_13_joint_satisfiability_real :
    let q : ℝ := 1 / 2; let a : ℝ := 1 / 2; let b : ℝ := 1 / 2; let c : ℝ := 1 / 2
    let d : ℝ := 1 / 2; let x : ℝ := 1 / 2; let y : ℝ := 1 / 2; let z : ℝ := 1 / 2
    let n : ℕ := 1; let k : ℕ := 1
    0 < ‖q‖ ∧ ‖q‖ < 1 ∧
      a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 ∧ x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧
      ‖a * x‖ < 1 ∧ ‖a * b‖ < 1 ∧ ‖b * x‖ < 1 ∧ ‖c * x‖ < 1 ∧ ‖a * c‖ < 1 ∧
      ‖c * d‖ < 1 ∧ ‖x * y‖ < 1 ∧ ‖b * y‖ < 1 ∧ ‖x * z‖ < 1 ∧ ‖b * z‖ < 1 ∧
      ‖a * z‖ < 1 ∧ ‖y * z‖ < 1 ∧ ‖x * y * z‖ < 1 ∧ ‖b * x * z‖ < 1 ∧
      max ‖a‖ ‖x‖ * max ‖b‖ ‖y‖ * ‖z‖ < 1 ∧
      TauCeti.qPochhammerInf (a * x) q ≠ 0 ∧ TauCeti.qPochhammerInf (b * x) q ≠ 0 ∧
      TauCeti.qPochhammerInf (c * x) q ≠ 0 ∧ TauCeti.qPochhammerInf (a * b) q ≠ 0 ∧
      TauCeti.qPochhammerInf (a * c) q ≠ 0 ∧ TauCeti.qPochhammerInf (q ^ n * a * c) q ≠ 0 ∧
      TauCeti.qPochhammerInf (x * y) q ≠ 0 ∧ TauCeti.qPochhammerInf (-x * y) q ≠ 0 ∧
      TauCeti.qPochhammerInf (x * z) q ≠ 0 ∧ TauCeti.qPochhammerInf (b * z) q ≠ 0 ∧
      TauCeti.qPochhammerInf (q ^ k * b * z) q ≠ 0 ∧ TauCeti.qPochhammerInf (x * y * z) q ≠ 0 ∧
      TauCeti.qPochhammerInf (b * x * z) q ≠ 0 ∧
      TauCeti.qPochhammerInf (q ^ k * b * x * z) q ≠ 0 := by
  dsimp only; repeat' apply And.intro
  all_goals first | (norm_num; done) |
    exact TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (by norm_num) (by norm_num)

/-- Joint satisfiability of all standing and local unit-disk hypotheses on nonzero complex
parameters (`q = a = b = c = d = x = y = z = 1/2`, `n = k = 1`): $0 < \lVert q \rVert < 1$, all
parameters nonzero, all $q$-shifted products inside the open unit disk, and nonvanishing infinite
$q$-Pochhammer denominators. -/
theorem thm1_to_13_joint_satisfiability_complex :
    let q : ℂ := 1 / 2; let a : ℂ := 1 / 2; let b : ℂ := 1 / 2; let c : ℂ := 1 / 2
    let d : ℂ := 1 / 2; let x : ℂ := 1 / 2; let y : ℂ := 1 / 2; let z : ℂ := 1 / 2
    let n : ℕ := 1; let k : ℕ := 1
    0 < ‖q‖ ∧ ‖q‖ < 1 ∧
      a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 ∧ x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧
      ‖a * x‖ < 1 ∧ ‖a * b‖ < 1 ∧ ‖b * x‖ < 1 ∧ ‖c * x‖ < 1 ∧ ‖a * c‖ < 1 ∧
      ‖c * d‖ < 1 ∧ ‖x * y‖ < 1 ∧ ‖b * y‖ < 1 ∧ ‖x * z‖ < 1 ∧ ‖b * z‖ < 1 ∧
      ‖a * z‖ < 1 ∧ ‖y * z‖ < 1 ∧ ‖x * y * z‖ < 1 ∧ ‖b * x * z‖ < 1 ∧
      max ‖a‖ ‖x‖ * max ‖b‖ ‖y‖ * ‖z‖ < 1 ∧
      TauCeti.qPochhammerInf (a * x) q ≠ 0 ∧ TauCeti.qPochhammerInf (b * x) q ≠ 0 ∧
      TauCeti.qPochhammerInf (c * x) q ≠ 0 ∧ TauCeti.qPochhammerInf (a * b) q ≠ 0 ∧
      TauCeti.qPochhammerInf (a * c) q ≠ 0 ∧ TauCeti.qPochhammerInf (q ^ n * a * c) q ≠ 0 ∧
      TauCeti.qPochhammerInf (x * y) q ≠ 0 ∧ TauCeti.qPochhammerInf (-x * y) q ≠ 0 ∧
      TauCeti.qPochhammerInf (x * z) q ≠ 0 ∧ TauCeti.qPochhammerInf (b * z) q ≠ 0 ∧
      TauCeti.qPochhammerInf (q ^ k * b * z) q ≠ 0 ∧ TauCeti.qPochhammerInf (x * y * z) q ≠ 0 ∧
      TauCeti.qPochhammerInf (b * x * z) q ≠ 0 ∧
      TauCeti.qPochhammerInf (q ^ k * b * x * z) q ≠ 0 := by
  dsimp only; repeat' apply And.intro
  all_goals first | (norm_num; done) |
    exact TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (by norm_num) (by norm_num)

private lemma qBinom_inv_eq {K : Type*} [Field K] {q : K} (hq : q ≠ 0) (n k : ℕ) :
    QAnalogue.qBinom q n k = q ^ (k * (n - k)) * QAnalogue.qBinom q⁻¹ n k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rcases lt_or_ge n k with hlt | hle
      · have hlt' : n + 1 < k + 1 := by omega
        rw [QAnalogue.qBinom_eq_zero_of_lt _ hlt', QAnalogue.qBinom_eq_zero_of_lt _ hlt']
        rw [mul_zero]
      · have hsub : n + 1 - (k + 1) = n - k := by omega
        rw [hsub]
        rcases eq_or_lt_of_le hle with rfl | hlt
        · simp
        · have hsub1 : n - (k + 1) + 1 = n - k := by omega
          rw [QAnalogue.qBinom_succ_succ, ih (k + 1), ih k, QAnalogue.qBinom_succ_succ',
            mul_add, ← mul_assoc, ← mul_assoc]
          congr 1
          · rw [← pow_add,
              show (k + 1) + (k + 1) * (n - (k + 1)) = (k + 1) * (n - (k + 1) + 1) by ring, hsub1]
          · rw [inv_pow, show (k + 1) * (n - k) = k * (n - k) + (n - k) by ring, pow_add]
            field_simp [pow_ne_zero (n - k) hq]

private lemma mul_sub_add_choose_two_le {k j : ℕ} (hjk : j ≤ k) :
    j * (k - j) + j.choose 2 ≤ k.choose 2 := by
  induction k with
  | zero => obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hjk; simp
  | succ k ih =>
    rcases eq_or_lt_of_le hjk with rfl | hlt
    · simp
    · have hk : j ≤ k := Nat.le_of_lt_succ hlt
      have hsub : k + 1 - j = k - j + 1 := by omega
      rw [hsub, Nat.choose_succ_succ, Nat.choose_one_right, mul_add, mul_one,
        add_right_comm, add_comm k (k.choose 2)]
      exact Nat.add_le_add (ih hk) hk

/-- Joint satisfiability of the analytic $1 < \lVert q \rVert$ partial theta generating function
hypotheses on nonzero real parameters (`q = 2, n = 1, b = x = y = 1/4`), including convergence of
the generating series. -/
theorem thm6_analytic_joint_satisfiability :
    let q : ℝ := 2; let n : ℕ := 1; let b : ℝ := 1 / 4; let x : ℝ := 1 / 4; let y : ℝ := 1 / 4
    1 < ‖q‖ ∧ b ≠ 0 ∧ x ≠ 0 ∧ y ≠ 0 ∧ ‖q ^ n * b * y‖ < 1 ∧ ‖q * x * y‖ < 1 ∧
      Summable (fun k : ℕ ↦ q ^ (-(k.choose 2 : ℤ)) * hahnPoly k q (q ^ n) b x * y ^ k) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  set C_B : ℝ :=
    2 * Real.exp (2 / (1 - ‖(1 / 2 : ℝ)‖)) / ‖TauCeti.qPochhammerInf (1 / 2 : ℝ) (1 / 2)‖
  have hCB_nn : 0 ≤ C_B := by positivity
  have hqb : ∀ k j : ℕ, ‖QAnalogue.qBinom (2 : ℝ) k j‖ ≤ (2 : ℝ) ^ (j * (k - j)) * C_B :=
    fun k j ↦ by
      rw [qBinom_inv_eq (by norm_num : (2 : ℝ) ≠ 0), norm_mul,
        Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (j * (k - j))),
        show (2 : ℝ)⁻¹ = 1 / 2 by norm_num]
      exact mul_le_mul_of_nonneg_left
        (norm_qBinom_le (q := (1 / 2 : ℝ)) (by norm_num) k j) (by positivity)
  have hqp2 : ∀ j : ℕ, ‖TauCeti.qPochhammer (2 : ℝ) 2 j‖ ≤ (2 : ℝ) ^ (j.choose 2 + j) := by
    intro j; rw [TauCeti.qPochhammer_def, norm_prod]
    calc
      (∏ m ∈ Finset.range j, ‖1 - (2 : ℝ) * (2 : ℝ) ^ m‖)
          ≤ ∏ m ∈ Finset.range j, (2 : ℝ) ^ (m + 1) := by
            gcongr with m
            rw [← pow_succ', Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg]
            · linarith
            · have : (1 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := one_le_pow₀ (by norm_num); linarith
      _ = (2 : ℝ) ^ (∑ m ∈ Finset.range j, (m + 1)) := by rw [Finset.prod_pow_eq_pow_sum]
      _ = (2 : ℝ) ^ (j.choose 2 + j) := by
            congr 1; induction j with
            | zero => simp
            | succ j ih =>
              rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ, Nat.choose_one_right]; ring
  have hsum_dom : Summable fun k : ℕ ↦ C_B * (((k : ℝ) + 1) * (1 / 8 : ℝ) ^ k) := by
    refine ((summable_succ_mul_pow_half_mul (t := (1 / 4 : ℝ)) (by norm_num)).mul_left C_B).congr
      fun k ↦ ?_
    rw [Real.norm_of_nonneg (by norm_num)]; congr 1; rw [mul_assoc, ← mul_pow]; norm_num
  refine Summable.of_norm_bounded hsum_dom fun k ↦ ?_
  rw [hahnPoly_def, pow_one, norm_mul, norm_mul, zpow_neg, zpow_natCast, norm_inv,
    Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k.choose 2),
    Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ k)]
  have hterm_le : ∀ j ∈ Finset.range (k + 1),
      ((2 : ℝ) ^ k.choose 2)⁻¹ *
        ‖QAnalogue.qBinom (2 : ℝ) k j * TauCeti.qPochhammer 2 2 j * (1 / 4 : ℝ) ^ j *
          (1 / 4 : ℝ) ^ (k - j)‖ * (1 / 4 : ℝ) ^ k ≤ C_B * (1 / 8 : ℝ) ^ k := fun j hj ↦ by
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    have h1 := hqb k j; have h2 := hqp2 j
    have h3 : ((2 : ℝ) ^ k.choose 2)⁻¹ * ((2 : ℝ) ^ (j * (k - j)) * (2 : ℝ) ^ j.choose 2) ≤
        1 := by
      rw [← pow_add, inv_mul_le_one₀ (by positivity)]
      exact pow_le_pow_right₀ (by norm_num) (mul_sub_add_choose_two_le hjk)
    have h4 : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hjk
    have h5 : (1 / 4 : ℝ) ^ j * (1 / 4 : ℝ) ^ (k - j) * (1 / 4 : ℝ) ^ k = (1 / 16 : ℝ) ^ k := by
      rw [← pow_add, Nat.add_sub_cancel' hjk, ← mul_pow]; norm_num
    have h6 : (2 : ℝ) ^ k * (1 / 16 : ℝ) ^ k = (1 / 8 : ℝ) ^ k := by rw [← mul_pow]; norm_num
    calc
      _ ≤ ((2 : ℝ) ^ k.choose 2)⁻¹ * (((2 : ℝ) ^ (j * (k - j)) * C_B) *
            (2 : ℝ) ^ (j.choose 2 + j) * (1 / 4 : ℝ) ^ j * (1 / 4 : ℝ) ^ (k - j)) *
            (1 / 4 : ℝ) ^ k := by gcongr
      _ = C_B * (((2 : ℝ) ^ k.choose 2)⁻¹ * ((2 : ℝ) ^ (j * (k - j)) * (2 : ℝ) ^ j.choose 2)) *
            ((2 : ℝ) ^ j * ((1 / 4 : ℝ) ^ j * (1 / 4 : ℝ) ^ (k - j) * (1 / 4 : ℝ) ^ k)) := by
            rw [pow_add (2 : ℝ) (j.choose 2) j]; ring
      _ ≤ C_B * 1 * ((2 : ℝ) ^ k * (1 / 16 : ℝ) ^ k) := by
            rw [h5]
            exact mul_le_mul (mul_le_mul_of_nonneg_left h3 hCB_nn)
              (mul_le_mul_of_nonneg_right h4 (by positivity)) (by positivity) (by positivity)
      _ = C_B * (1 / 8 : ℝ) ^ k := by rw [mul_one, h6]
  calc
    _ ≤ ((2 : ℝ) ^ k.choose 2)⁻¹ *
          (∑ j ∈ Finset.range (k + 1),
            ‖QAnalogue.qBinom (2 : ℝ) k j * TauCeti.qPochhammer 2 2 j * (1 / 4 : ℝ) ^ j *
              (1 / 4 : ℝ) ^ (k - j)‖) * (1 / 4 : ℝ) ^ k := by gcongr; exact norm_sum_le _ _
    _ = ∑ j ∈ Finset.range (k + 1), ((2 : ℝ) ^ k.choose 2)⁻¹ *
          ‖QAnalogue.qBinom (2 : ℝ) k j * TauCeti.qPochhammer 2 2 j * (1 / 4 : ℝ) ^ j *
            (1 / 4 : ℝ) ^ (k - j)‖ * (1 / 4 : ℝ) ^ k := by rw [Finset.mul_sum, Finset.sum_mul]
    _ ≤ ∑ _j ∈ Finset.range (k + 1), C_B * (1 / 8 : ℝ) ^ k := Finset.sum_le_sum hterm_le
    _ = C_B * (((k : ℝ) + 1) * (1 / 8 : ℝ) ^ k) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]; ring

end NonVacuity

end Papers.arxiv_2410_18058
