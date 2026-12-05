module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ronald Orozco López, "On the Heine Binomial Operators", arXiv:2410.18058v1,
https://arxiv.org/abs/2410.18058v1. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2410_18058/README.md. -/

public import Papers.arxiv_2410_18058.GeneratingFunctions

/-!
# Mehler, Rogers-Type, and Double Generating Functions (Theorems 10–13)

Formalizes under standard Lean axioms Theorems 10–13 of Ronald Orozco López, *On the Heine
Binomial Operators*, `arXiv:2410.18058v1` (`L431–537`).

## Main declarations

* `Papers.arxiv_2410_18058.tsum_hahnPoly_mul_hahnPoly_mul_pow_repaired`,
  `Papers.arxiv_2410_18058.tsum_hahnPoly_mul_hahnPoly_mul_pow_eq_hahnPoly`,
  `Papers.arxiv_2410_18058.tsum_hahnPoly_mul_hahnPoly_mul_pow_div_qPochhammer_repaired`,
  `Papers.arxiv_2410_18058.tsum_hahnPoly_mul_hahnPoly_mul_pow_div_qPochhammer_of_max`,
  `Papers.arxiv_2410_18058.tsum_hahnPoly_add_mul_pow_repaired`,
  `Papers.arxiv_2410_18058.tsum_hahnPoly_add_mul_pow_div_qPochhammer`.

## Source correspondence

* `main.tex` (`arXiv:2410.18058v1`): `L431–459` (`Theorem 10`,
  repaired: `tsum_hahnPoly_mul_hahnPoly_mul_pow_repaired`,
  `tsum_hahnPoly_mul_hahnPoly_mul_pow_eq_hahnPoly`); `L462–475` (`Theorem 11`, repaired:
  `tsum_hahnPoly_mul_hahnPoly_mul_pow_div_qPochhammer_repaired`,
  `tsum_hahnPoly_mul_hahnPoly_mul_pow_div_qPochhammer_of_max`); `L477–509` (`Theorem 12`, repaired:
  `tsum_hahnPoly_add_mul_pow_repaired`); `L511–537` (`Theorem 13`:
  `tsum_hahnPoly_add_mul_pow_div_qPochhammer`).

## Formalization Notes

* Theorem 10 (`L434, L457`): the printed formula omits $a^{i + l}$, $(q^{m+1}; q)_i =
  (q; q)_{m+i} / (q; q)_m$, and $(q^i)^{m-l}$ on $x^{m-l}$, and introduces $(q; q)_i^2 (q^i; q)_l$
  in the denominator (which vanishes whenever $i = 0$ and $l \ge 1$ since $(1; q)_l = 0$). The
  repaired inner $l$-sum runs over $0 \le l \le m$ and equals
  $\Phi_m^{(q^{n+i})}(a, q^i x \mid q) / (q; q)_m$.
* Theorem 11 (`L464, L472–473`): inherits the Theorem 5 omissions of $a^m$ (printing $(b z)^m$
  instead) and $(-1)^{m-l} q^{\binom{m-l}{2}}$ on $(q^k b z)^{m-l}$, while `L472` prints
  $(y x z, b x z; q)_\infty$ for $(x y z, b x z; q)_\infty$.
* Theorem 12 (`L479, L496, L499–500`): `L479` and `L500` pull out $1 / ((1 - x z)(1 - x y))$
  while keeping $(x z; q)_{i+1}$ inside the $i$-sum and dropping $(1 - q^i x y)^{-1}$ from the
  inner factor (`L496` also writes $\binom{i}{l}_q$ for $\binom{l}{i}_q$). The repaired identity
  retains $((x z; q)_{i+1} (1 - q^i x y))^{-1}$ inside the sum over $i$.
-/

public section

namespace Papers.arxiv_2410_18058

open QCalculus

/-! ### Reusable Norm, Summability, and Disk-Congruence Helpers -/

section Helpers

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

private def sumFinEquiv : (Σ r : ℕ, Fin (r + 1)) ≃ ℕ × ℕ where
  toFun s := (s.2.1, s.1 - s.2.1)
  invFun p := ⟨p.1 + p.2, ⟨p.1, by omega⟩⟩
  left_inv s := by
    rcases s with ⟨r, ⟨n, hn⟩⟩
    have hadd : n + (r - n) = r := by omega
    refine Sigma.ext hadd ?_
    exact (Fin.heq_ext_iff (congrArg (· + 1) hadd)).mpr rfl
  right_inv p := by ext <;> [rfl; (dsimp; omega)]

private def mehlerEquiv : (Σ L : ℕ, Fin (L + 1) × ℕ) ≃ ℕ × ℕ × ℕ :=
  (Equiv.sigmaProdDistrib (fun L : ℕ ↦ Fin (L + 1)) ℕ).symm.trans
    ((sumFinEquiv.prodCongr (Equiv.refl ℕ)).trans (Equiv.prodComm (ℕ × ℕ) ℕ))

private lemma pow_mul_pow_le_max_pow {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {n r : ℕ} (hnr : n ≤ r) :
    a ^ n * b ^ (r - n) ≤ max a b ^ r := by
  calc
    a ^ n * b ^ (r - n) ≤ max a b ^ n * max a b ^ (r - n) :=
      mul_le_mul (pow_le_pow_left₀ ha (le_max_left a b) n)
        (pow_le_pow_left₀ hb (le_max_right a b) (r - n)) (by positivity) (by positivity)
    _ = max a b ^ (n + (r - n)) := (pow_add _ _ _).symm
    _ = max a b ^ r := by rw [Nat.add_sub_cancel' hnr]

private lemma norm_mul_lt_one_of_max {y z t : 𝕜} {R : ℝ} (ht : ‖t‖ < R)
    (hmul : ∀ {w : ℝ}, w < R → max ‖y‖ ‖z‖ * w < 1) :
    ‖y * t‖ < 1 ∧ ‖z * t‖ < 1 :=
  ⟨(by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _) :
      ‖y * t‖ ≤ max ‖y‖ ‖z‖ * ‖t‖).trans_lt (hmul ht),
   (by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _) :
      ‖z * t‖ ≤ max ‖y‖ ‖z‖ * ‖t‖).trans_lt (hmul ht)⟩

private lemma mid_radius_props (M r₂ : ℝ) (hM : 0 ≤ M) (hr₂ : 0 ≤ r₂) (hMr : M * r₂ < 1) :
    let R : ℝ := if r₂ = 0 then M + 2 else r₂⁻¹
    let ρ : ℝ := (M + R) / 2
    0 < ρ ∧ ρ < R ∧ M < ρ ∧ (∀ {w : ℝ}, w < R → r₂ * w < 1) := by
  intro R ρ
  have hMR : M < R := by
    dsimp [R]; split_ifs with hr0
    · linarith
    · rw [← one_div, lt_div_iff₀ (lt_of_le_of_ne hr₂ (Ne.symm hr0))]; exact hMr
  refine ⟨by dsimp [ρ]; linarith, by dsimp [ρ]; linarith, by dsimp [ρ]; linarith, fun {w} hw ↦ ?_⟩
  dsimp [R] at hw; split_ifs at hw with hr0
  · rw [hr0, zero_mul]; norm_num
  · rw [← lt_div_iff₀' (lt_of_le_of_ne hr₂ (Ne.symm hr0)), div_eq_mul_inv, one_mul]; exact hw

private lemma summable_succ_mul_pow_real {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    Summable fun r : ℕ ↦ ((r : ℝ) + 1) * u ^ r := by
  by_cases hu_zero : u = 0
  · subst hu_zero
    refine summable_of_ne_finset_zero (s := {0}) fun r hr ↦ ?_
    rw [Finset.mem_singleton] at hr; rw [zero_pow hr, mul_zero]
  · set s : ℝ := (1 + u) / 2
    have hs_lt : s < 1 := by dsimp [s]; linarith
    have hs_sub_pos : 0 < s - u := by dsimp [s]; linarith
    obtain ⟨N, hN⟩ := exists_nat_gt (u / (s - u))
    refine summable_of_ratio_norm_eventually_le hs_lt ?_
    filter_upwards [Filter.eventually_ge_atTop N] with r hr
    have hrN : u / (s - u) ≤ (r : ℝ) + 1 := by
      have hle : (N : ℝ) ≤ r := Nat.cast_le.mpr hr; linarith
    have hkey : ((r : ℝ) + 2) * u ≤ s * ((r : ℝ) + 1) := by
      have hm := mul_le_mul_of_nonneg_right hrN hs_sub_pos.le
      rw [div_mul_cancel₀ _ hs_sub_pos.ne'] at hm; linarith
    rw [Nat.cast_add, Nat.cast_one, show (r : ℝ) + 1 + 1 = (r : ℝ) + 2 by ring, pow_succ,
      Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    calc
      ((r : ℝ) + 2) * (u ^ r * u) = (((r : ℝ) + 2) * u) * u ^ r := by ring
      _ ≤ (s * ((r : ℝ) + 1)) * u ^ r := mul_le_mul_of_nonneg_right hkey (pow_nonneg hu0 r)
      _ = s * (((r : ℝ) + 1) * u ^ r) := by ring

private lemma summable_add_succ_mul_pow_real (L : ℕ) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    Summable fun s : ℕ ↦ ((s + L : ℝ) + 1) * u ^ s := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun s ↦ ?_)
    ((summable_succ_mul_pow_real hu0 hu1).mul_left ((L : ℝ) + 1))
  have hle : (s + L : ℝ) + 1 ≤ ((L : ℝ) + 1) * ((s : ℝ) + 1) := by nlinarith
  exact (mul_le_mul_of_nonneg_right hle (pow_nonneg hu0 s)).trans_eq (mul_assoc _ _ _)

private lemma norm_qPochhammer_pow_le_exp {q : 𝕜} (hq : ‖q‖ < 1) (a m : ℕ) :
    ‖TauCeti.qPochhammer (q ^ a) q m‖ ≤ Real.exp (1 / (1 - ‖q‖)) :=
  (norm_qPochhammer_le_exp (q ^ a) hq m).trans (Real.exp_le_exp.mpr
    (div_le_div_of_nonneg_right
      (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hq.le) (sub_pos.mpr hq).le))

private lemma qPochhammer_ne_zero_of_norm_lt_one [CompleteSpace 𝕜] {a q : 𝕜}
    (ha : ‖a‖ < 1) (hq : ‖q‖ < 1) (m : ℕ) : TauCeti.qPochhammer a q m ≠ 0 :=
  left_ne_zero_of_mul ((TauCeti.qPochhammerInf_eq_qPochhammer_mul hq a m) ▸
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq ha)

private lemma norm_inv_qPochhammer_pow_mul_le [CompleteSpace 𝕜] {q c : 𝕜}
    (hq : ‖q‖ < 1) (hc : ‖c‖ < 1) (i m : ℕ) :
    ‖(TauCeti.qPochhammer (c * q ^ i) q m)⁻¹‖ ≤
      Real.exp (‖c‖ / (1 - ‖q‖)) * ((1 + ‖c‖) * Real.exp (‖c‖ / (1 - ‖q‖))) /
        ‖TauCeti.qPochhammerInf c q‖ := by
  have hc_ne := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hc
  have hfac1 := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq c i
  have hci_ne : TauCeti.qPochhammerInf (c * q ^ i) q ≠ 0 := right_ne_zero_of_mul (hfac1 ▸ hc_ne)
  have hfac2 := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq (c * q ^ i) m
  have hqm_ne : TauCeti.qPochhammer (c * q ^ i) q m ≠ 0 := left_ne_zero_of_mul (hfac2 ▸ hci_ne)
  have hinv : (TauCeti.qPochhammer (c * q ^ i) q m)⁻¹ =
      TauCeti.qPochhammer c q i * TauCeti.qPochhammerInf (c * q ^ (i + m)) q /
        TauCeti.qPochhammerInf c q := by
    rw [eq_div_iff hc_ne, inv_mul_eq_iff_eq_mul₀ hqm_ne, hfac1, hfac2, mul_assoc c, ← pow_add]; ring
  rw [hinv, norm_div, norm_mul]
  refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
  have hle : ‖c * q ^ (i + m)‖ ≤ ‖c‖ := by
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg c) (pow_le_one₀ (norm_nonneg q) hq.le)
  have ha1 : ‖1 - c * q ^ (i + m)‖ ≤ 1 + ‖c‖ :=
    (norm_sub_le (1 : 𝕜) (c * q ^ (i + m))).trans (by rw [norm_one]; linarith)
  have ha2 : ‖q‖ * ‖c * q ^ (i + m)‖ / (1 - ‖q‖) ≤ ‖c‖ / (1 - ‖q‖) :=
    div_le_div_of_nonneg_right
      ((mul_le_of_le_one_left (norm_nonneg _) hq.le).trans hle) (sub_pos.mpr hq).le
  exact mul_le_mul (norm_qPochhammer_le_exp c hq i) ((TauCeti.norm_qPochhammerInf_le hq _).trans
    (mul_le_mul ha1 (Real.exp_le_exp.mpr ha2) (Real.exp_nonneg _) (by positivity)))
    (norm_nonneg _) (Real.exp_nonneg _)

private lemma iterate_chenLiuDeriv_congr_disk {q : 𝕜} (hq : ‖q‖ ≤ 1) {R : ℝ} (hR : 0 < R)
    {f g : 𝕜 → 𝕜} (hfg : ∀ t : 𝕜, ‖t‖ < R → f t = g t) (k : ℕ) {x : 𝕜} (hx : ‖x‖ < R) :
    (chenLiuDeriv q)^[k] f x = (chenLiuDeriv q)^[k] g x := by
  induction k generalizing x with
  | zero => exact hfg x hx
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    by_cases hx0 : x = 0
    · subst hx0; rw [chenLiuDeriv_zero, chenLiuDeriv_zero]
      have hev : (chenLiuDeriv q)^[k] f =ᶠ[nhds (0 : 𝕜)] (chenLiuDeriv q)^[k] g := by
        filter_upwards [Metric.ball_mem_nhds (0 : 𝕜) hR] with t ht
        rw [Metric.mem_ball, dist_zero_right] at ht; exact ih ht
      rw [hev.deriv_eq]
    · have hqx : ‖q * x‖ < R := by
        rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg x) hq).trans_lt hx
      rw [chenLiuDeriv_of_ne_zero hx0, chenLiuDeriv_of_ne_zero hx0, ih hx, ih hqx]

private lemma heineBinomialOp_congr_disk {q : 𝕜} (hq : ‖q‖ ≤ 1) (b : 𝕜) (n : ℕ) {R : ℝ}
    (hR : 0 < R) {f g : 𝕜 → 𝕜} (hfg : ∀ t : 𝕜, ‖t‖ < R → f t = g t) {x : 𝕜} (hx : ‖x‖ < R) :
    heineBinomialOp q b n f x = heineBinomialOp q b n g x := by
  rw [heineBinomialOp_def, heineBinomialOp_def]
  exact tsum_congr fun k ↦ by rw [iterate_chenLiuDeriv_congr_disk hq hR hfg k hx]

private lemma qBinom_zero_left_eq (n k : ℕ) :
    QAnalogue.qBinom (0 : 𝕜) n k = if k ≤ n then 1 else 0 := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [QAnalogue.qBinom_succ_succ, zero_pow (Nat.succ_ne_zero k), zero_mul, zero_add, ih k]; simp

private lemma tsum_mul_tsum_pow_eq_cauchy [CompleteSpace 𝕜] (a b : ℕ → 𝕜) (t : 𝕜)
    (ha : Summable fun n : ℕ ↦ ‖a n * t ^ n‖) (hb : Summable fun m : ℕ ↦ ‖b m * t ^ m‖) :
    (∑' n : ℕ, a n * t ^ n) * (∑' m : ℕ, b m * t ^ m) =
      ∑' r : ℕ, (∑ n ∈ Finset.range (r + 1), a n * b (r - n)) * t ^ r := by
  have hp_norm : Summable fun p : ℕ × ℕ ↦ ‖(a p.1 * t ^ p.1) * (b p.2 * t ^ p.2)‖ :=
    (ha.mul_of_nonneg hb (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)).congr fun p ↦ by
      simp only [norm_mul]
  have hsigma : Summable fun s : (Σ r : ℕ, Fin (r + 1)) ↦
      (a (sumFinEquiv s).1 * t ^ (sumFinEquiv s).1) *
        (b (sumFinEquiv s).2 * t ^ (sumFinEquiv s).2) :=
    sumFinEquiv.summable_iff.mpr hp_norm.of_norm
  rw [tsum_mul_tsum_of_summable_norm ha hb,
    ← sumFinEquiv.tsum_eq (fun p : ℕ × ℕ ↦ (a p.1 * t ^ p.1) * (b p.2 * t ^ p.2)),
    hsigma.tsum_sigma' (fun _ ↦ Summable.of_finite)]
  refine tsum_congr fun r ↦ ?_
  rw [tsum_fintype]; dsimp [sumFinEquiv]
  rw [Fin.sum_univ_eq_sum_range (fun n ↦ (a n * t ^ n) * (b (r - n) * t ^ (r - n))) (r + 1),
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hnr : n ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  rw [show t ^ r = t ^ n * t ^ (r - n) by rw [← pow_add, Nat.add_sub_cancel' hnr]]; ring

private lemma summable_hahnPoly_add_mul [CompleteSpace 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) (k : ℕ)
    (b x : 𝕜) (f₁ f₂ : ℕ → 𝕜) {C₁ C₂ r₁ r₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (hu₁ : max ‖b‖ ‖x‖ * r₁ < 1) (hu₂ : max ‖b‖ ‖x‖ * r₂ < 1)
    (hf₁ : ∀ n : ℕ, ‖f₁ n‖ ≤ C₁ * r₁ ^ n) (hf₂ : ∀ m : ℕ, ‖f₂ m‖ ≤ C₂ * r₂ ^ m) :
    Summable (fun p : ℕ × ℕ ↦ hahnPoly (p.1 + p.2) q (q ^ k) b x * f₁ p.1 * f₂ p.2) ∧
      (∀ n : ℕ, Summable fun m : ℕ ↦ hahnPoly (n + m) q (q ^ k) b x * f₁ n * f₂ m) ∧
      (∑' p : ℕ × ℕ, hahnPoly (p.1 + p.2) q (q ^ k) b x * f₁ p.1 * f₂ p.2) =
        ∑' r : ℕ, (∑ n ∈ Finset.range (r + 1), f₁ n * f₂ (r - n)) *
          hahnPoly r q (q ^ k) b x := by
  let u₁ : ℝ := max ‖b‖ ‖x‖ * r₁
  let u₂ : ℝ := max ‖b‖ ‖x‖ * r₂
  let K_H : ℝ := 2 * Real.exp ((2 + ‖q ^ k‖) / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf q q‖
  have hK_nn : 0 ≤ K_H := by dsimp [K_H]; positivity
  have hprod_norm : Summable fun p : ℕ × ℕ ↦
      ‖hahnPoly (p.1 + p.2) q (q ^ k) b x * f₁ p.1 * f₂ p.2‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_)
      (((summable_succ_mul_pow_real (by positivity) hu₁).mul_of_nonneg
        (summable_succ_mul_pow_real (by positivity) hu₂) (fun _ ↦ by positivity)
        (fun _ ↦ by positivity)).mul_left (K_H * C₁ * C₂))
    rw [norm_mul, norm_mul]
    have hh := norm_hahnPoly_le hq (q ^ k) b x (p.1 + p.2)
    have h1n := hf₁ p.1; have h2m := hf₂ p.2
    have hdeg : (p.1 + p.2 : ℝ) + 1 ≤ ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) := by nlinarith
    calc
      ‖hahnPoly (p.1 + p.2) q (q ^ k) b x‖ * ‖f₁ p.1‖ * ‖f₂ p.2‖
          ≤ (K_H * ((p.1 + p.2 : ℝ) + 1) * max ‖b‖ ‖x‖ ^ (p.1 + p.2)) *
              (C₁ * r₁ ^ p.1) * (C₂ * r₂ ^ p.2) := by push_cast at hh ⊢; gcongr
      _ = (K_H * C₁ * C₂) * ((p.1 + p.2 : ℝ) + 1) * (u₁ ^ p.1 * u₂ ^ p.2) := by
            dsimp [u₁, u₂]; rw [pow_add, mul_pow, mul_pow]; ring
      _ ≤ (K_H * C₁ * C₂) * (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1)) * (u₁ ^ p.1 * u₂ ^ p.2) := by
            gcongr
      _ = (K_H * C₁ * C₂) * (((p.1 : ℝ) + 1) * u₁ ^ p.1 * (((p.2 : ℝ) + 1) * u₂ ^ p.2)) := by
            ring
  have hprod_sum := hprod_norm.of_norm
  have hrow_sum : ∀ n : ℕ, Summable fun m : ℕ ↦
      hahnPoly (n + m) q (q ^ k) b x * f₁ n * f₂ m := fun n ↦
    ((summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mp hprod_norm).1 n |>.of_norm
  have hsigma : Summable fun s : (Σ r : ℕ, Fin (r + 1)) ↦
      hahnPoly ((sumFinEquiv s).1 + (sumFinEquiv s).2) q (q ^ k) b x *
        f₁ (sumFinEquiv s).1 * f₂ (sumFinEquiv s).2 :=
    sumFinEquiv.summable_iff.mpr hprod_sum
  refine ⟨hprod_sum, hrow_sum, ?_⟩
  rw [← sumFinEquiv.tsum_eq, hsigma.tsum_sigma' (fun _ ↦ Summable.of_finite)]
  refine tsum_congr fun r ↦ ?_
  rw [tsum_fintype]; dsimp [sumFinEquiv]
  rw [Fin.sum_univ_eq_sum_range (fun n ↦
    hahnPoly (n + (r - n)) q (q ^ k) b x * f₁ n * f₂ (r - n)) (r + 1), Finset.sum_mul]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hnr : n ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  rw [Nat.add_sub_cancel' hnr]; ring

private lemma heineBinomialOp_of_cauchy_hasSum [CompleteSpace 𝕜] {q : 𝕜} (hq : ‖q‖ < 1)
    (k : ℕ) (b x : 𝕜) (c : ℕ → 𝕜) (g : 𝕜 → 𝕜) (r₂ : ℝ) (hr₂ : 0 ≤ r₂)
    (hMr : max ‖b‖ ‖x‖ * r₂ < 1)
    (hbd : ∀ {w : ℝ}, 0 ≤ w → w < (if r₂ = 0 then max ‖b‖ ‖x‖ + 3 else r₂⁻¹) →
      Summable fun r : ℕ ↦ ‖c r‖ * w ^ r)
    (hf : ∀ t : 𝕜, ‖t‖ < (if r₂ = 0 then max ‖b‖ ‖x‖ + 3 else r₂⁻¹) →
      g t = ∑' r : ℕ, c r * t ^ r) :
    (∑' r : ℕ, c r * hahnPoly r q (q ^ k) b x) = heineBinomialOp q b k g x := by
  classical
  obtain ⟨hρ_pos, hρ_lt_R, hmax_lt_ρ, _⟩ := mid_radius_props (max ‖b‖ ‖x‖) r₂
    (by positivity) hr₂ hMr
  have hR_le : (if r₂ = 0 then max ‖b‖ ‖x‖ + 2 else r₂⁻¹) ≤
      if r₂ = 0 then max ‖b‖ ‖x‖ + 3 else r₂⁻¹ := by split_ifs <;> linarith
  exact (sum_hahnPoly_eq_heineBinomialOp_of_tsum_pow hq b x k hρ_lt_R
    ((le_max_left ‖b‖ ‖x‖).trans_lt hmax_lt_ρ) ((le_max_right ‖b‖ ‖x‖).trans_lt hmax_lt_ρ)
    (fun t ht ↦ hbd (norm_nonneg t) (ht.trans_le hR_le))
    (hbd hρ_pos.le (hρ_lt_R.trans_le hR_le))
    (fun t ht ↦ hf t (ht.trans_le hR_le))).2

end Helpers

/-! ### Theorem 10: Mehler's Bilinear Generating Function (Repaired, `L431–459`) -/

section Theorem10

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]

private lemma pow_div_qPochhammer_succ_hasSum_pow {q : 𝕜} (hq : ‖q‖ < 1) (c x : 𝕜) (m : ℕ) :
    let R : ℝ := if ‖c‖ = 0 then ‖x‖ + 1 else ‖c‖⁻¹
    let γ : ℕ → 𝕜 := fun r ↦ if m ≤ r then QAnalogue.qBinom q r (r - m) * c ^ (r - m) else 0
    (0 < R) ∧
      (∀ t : 𝕜, ‖t‖ < R → Summable fun r : ℕ ↦ ‖γ r‖ * ‖t‖ ^ r) ∧
      (∀ t : 𝕜, ‖t‖ < R →
        t ^ m / TauCeti.qPochhammer (c * t) q (m + 1) = ∑' r : ℕ, γ r * t ^ r) := by
  intro R γ
  have hR_pos : 0 < R := by
    dsimp [R]; split_ifs with hc0
    · positivity
    · exact inv_pos.mpr (lt_of_le_of_ne (norm_nonneg c) (Ne.symm hc0))
  have hct_lt : ∀ t : 𝕜, ‖t‖ < R → ‖c * t‖ < 1 := fun t ht ↦ by
    dsimp [R] at ht; split_ifs at ht with hc0
    · rw [norm_mul, hc0, zero_mul]; exact zero_lt_one
    · have hc_pos : 0 < ‖c‖ := lt_of_le_of_ne (norm_nonneg c) (Ne.symm hc0)
      rw [norm_mul, ← lt_div_iff₀' hc_pos, div_eq_mul_inv, one_mul]; exact ht
  have hsum_tail : ∀ t : 𝕜, ‖t‖ < R →
      Summable fun j : ℕ ↦ ‖QAnalogue.qBinom q (m + j) j * c ^ j‖ * ‖t‖ ^ j := fun t ht ↦ by
    let C_B : ℝ := 2 * Real.exp (2 / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf q q‖
    have hct := hct_lt t ht
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun j ↦ ?_)
      ((summable_geometric_of_lt_one (norm_nonneg (c * t)) hct).mul_left C_B)
    rw [norm_mul, norm_pow]; have hb := norm_qBinom_le hq (m + j) j
    calc
      ‖QAnalogue.qBinom q (m + j) j‖ * ‖c‖ ^ j * ‖t‖ ^ j
          ≤ C_B * ‖c‖ ^ j * ‖t‖ ^ j := by gcongr
      _ = C_B * ‖c * t‖ ^ j := by rw [norm_mul, mul_pow]; ring
  refine ⟨hR_pos, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hshift : Summable fun j : ℕ ↦ ‖γ (j + m)‖ * ‖t‖ ^ (j + m) := by
      refine ((hsum_tail t ht).mul_right (‖t‖ ^ m)).congr fun j ↦ ?_
      dsimp [γ]
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h (Nat.le_add_left m j))), Nat.add_sub_cancel,
        add_comm j m, pow_add]; ring
    rw [← summable_nat_add_iff m]; exact hshift
  · have hct := hct_lt t ht
    have h1 := heineBinomial_formula_succ m hq hct
    rw [div_eq_mul_inv, ← one_div, mul_comm (t ^ m), h1, ← tsum_mul_right]
    have htail_eq :
        (∑' j : ℕ, QAnalogue.qBinom q (m + j) j * (c * t) ^ j * t ^ m) =
          ∑' j : ℕ, γ (j + m) * t ^ (j + m) := by
      refine tsum_congr fun j ↦ ?_; dsimp [γ]
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h (Nat.le_add_left m j))), Nat.add_sub_cancel,
        add_comm j m, pow_add, mul_pow]; ring
    have hshift : Summable fun j : ℕ ↦ γ (j + m) * t ^ (j + m) := by
      refine ((hsum_tail t ht).mul_right (‖t‖ ^ m)).of_norm_bounded_eventually ?_
      filter_upwards with j; dsimp [γ]
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h (Nat.le_add_left m j))), Nat.add_sub_cancel,
        add_comm j m, pow_add, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow]
      exact le_of_eq (by ring)
    have hfull : Summable fun r : ℕ ↦ γ r * t ^ r := (summable_nat_add_iff m).mp hshift
    rw [htail_eq, ← hfull.sum_add_tsum_nat_add m, Finset.sum_eq_zero (fun r hr ↦ ?_), zero_add]
    have hr_lt : r < m := Finset.mem_range.mp hr
    dsimp [γ]; rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (by omega)), zero_mul]

private lemma iterate_chenLiuDeriv_pow_div_qPochhammer_succ {q : 𝕜} (hq : ‖q‖ < 1)
    (c : 𝕜) (m L : ℕ) {x : 𝕜} (hc : ‖c * x‖ < 1) :
    (chenLiuDeriv q)^[L] (fun t ↦ t ^ m / TauCeti.qPochhammer (c * t) q (m + 1)) x =
      ∑ i ∈ Finset.range (L + 1),
        QAnalogue.qBinom q L i *
          (c ^ i * TauCeti.qPochhammer (q ^ (m + 1)) q i /
            TauCeti.qPochhammer (c * x) q (m + i + 1)) *
          (QAnalogue.qBinom q m (L - i) * TauCeti.qPochhammer q q (L - i) *
            (q ^ i * x) ^ (m - (L - i))) := by
  classical
  by_cases hx : x = 0
  · subst hx
    obtain ⟨hR, hsum, hf⟩ := pow_div_qPochhammer_succ_hasSum_pow hq c 0 m
    rw [iterate_chenLiuDeriv_zero_of_hasSum_pow hq.le hR hsum hf L]
    by_cases hmL : m ≤ L
    · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hmL))]
      have himem : L - m ∈ Finset.range (L + 1) := Finset.mem_range.mpr (by omega)
      rw [Finset.sum_eq_single (L - m)]
      · have hsub : L - (L - m) = m := by omega
        have hmul_qp : TauCeti.qPochhammer q q L =
            TauCeti.qPochhammer q q m * TauCeti.qPochhammer (q ^ (m + 1)) q (L - m) := by
          have hL : L = m + (L - m) := (Nat.add_sub_cancel' hmL).symm
          conv_lhs => rw [hL]; rw [TauCeti.qPochhammer_add, ← pow_succ' q m]
        rw [hsub, Nat.sub_self, pow_zero, mul_one, mul_zero,
          TauCeti.qPochhammer_zero_left, div_one, QAnalogue.qBinom_self, one_mul, hmul_qp]; ring
      · intro i hi hne
        rw [Finset.mem_range, Nat.lt_succ_iff] at hi
        by_cases hgt : m < L - i
        · rw [QAnalogue.qBinom_eq_zero_of_lt q hgt, zero_mul, zero_mul, mul_zero]
        · have hne0 : m - (L - i) ≠ 0 := by omega
          simp [mul_zero, zero_pow hne0]
      · intro h; exact False.elim (h himem)
    · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hmL h)), mul_zero]; symm
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [Finset.mem_range, Nat.lt_succ_iff] at hi
      have hne0 : m - (L - i) ≠ 0 := by omega
      simp [mul_zero, zero_pow hne0]
  · by_cases hq0 : q = 0
    · subst hq0
      have hzero_rhs : ∀ (n : ℕ) (w : 𝕜),
          (∑ i ∈ Finset.range (n + 1),
            QAnalogue.qBinom (0 : 𝕜) n i *
              (c ^ i * TauCeti.qPochhammer ((0 : 𝕜) ^ (m + 1)) 0 i /
                TauCeti.qPochhammer (c * w) 0 (m + i + 1)) *
              (QAnalogue.qBinom (0 : 𝕜) m (n - i) * TauCeti.qPochhammer (0 : 𝕜) 0 (n - i) *
                ((0 : 𝕜) ^ i * w) ^ (m - (n - i)))) =
            (if n ≤ m then w ^ (m - n) else c ^ (n - m)) / (1 - c * w) := by
        intro n w
        have hterm0 : ∀ i ∈ Finset.range (n + 1),
            QAnalogue.qBinom (0 : 𝕜) n i *
                (c ^ i * TauCeti.qPochhammer ((0 : 𝕜) ^ (m + 1)) 0 i /
                  TauCeti.qPochhammer (c * w) 0 (m + i + 1)) *
                (QAnalogue.qBinom (0 : 𝕜) m (n - i) * TauCeti.qPochhammer (0 : 𝕜) 0 (n - i) *
                  ((0 : 𝕜) ^ i * w) ^ (m - (n - i))) =
              if i = 0 then (if n ≤ m then w ^ (m - n) / (1 - c * w) else 0)
              else if m < n ∧ i = n - m then c ^ (n - m) / (1 - c * w) else 0 := by
          intro i hi
          rw [Finset.mem_range, Nat.lt_succ_iff] at hi
          rw [qBinom_zero_left_eq n i, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hi)), one_mul,
            zero_pow (Nat.succ_ne_zero m), TauCeti.qPochhammer_zero_left, mul_one,
            TauCeti.qPochhammer_zero_right_succ (c * w) (m + i),
            TauCeti.qPochhammer_zero_right 0 (n - i),
            show (if n - i = 0 then (1 : 𝕜) else 1 - 0) = 1 by split_ifs <;> ring, mul_one,
            qBinom_zero_left_eq m (n - i)]
          cases i with
          | zero => simp only [↓reduceIte, pow_zero, one_mul, Nat.sub_zero]; split_ifs <;> ring
          | succ i =>
            simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
              zero_pow (Nat.succ_ne_zero i), zero_mul]
            by_cases heq : n - (i + 1) = m
            · have hmn : m < n := by omega
              have him : i + 1 = n - m := by omega
              rw [heq]; simp [hmn, him]
            · by_cases hle : n - (i + 1) ≤ m
              · have hne0 : m - (n - (i + 1)) ≠ 0 := by omega
                have hnot : ¬ (m < n ∧ i + 1 = n - m) := fun ⟨_, hh⟩ ↦ heq (by omega)
                simp [hle, zero_pow hne0, hnot]
              · have hnot : ¬ (m < n ∧ i + 1 = n - m) := fun ⟨_, hh⟩ ↦ heq (by omega)
                simp [hle, hnot]
        rw [Finset.sum_congr rfl hterm0]
        by_cases hnm : n ≤ m
        · have h0 : ∀ i ∈ Finset.range (n + 1), i ≠ 0 →
              (if i = 0 then (if n ≤ m then w ^ (m - n) / (1 - c * w) else 0) else
                if m < n ∧ i = n - m then c ^ (n - m) / (1 - c * w) else 0) = 0 := by
            intro i _ hi0; simp [hi0, show ¬ (m < n ∧ i = n - m) from fun ⟨h, _⟩ ↦ by omega]
          rw [Finset.sum_eq_single 0 h0
            (fun h ↦ False.elim (h (Finset.mem_range.mpr (Nat.succ_pos n))))]; simp [hnm]
        · have hmn : m < n := Nat.lt_of_not_ge hnm
          have hmem : n - m ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
          rw [Finset.sum_eq_single (n - m)]
          · simp [show n - m ≠ 0 by omega, hmn, hnm]
          · intro i _ hne
            split_ifs with hi0 hh
            · simp
            · exact False.elim (hne hh.2)
            · rfl
          · intro h; exact False.elim (h hmem)
      rw [hzero_rhs L x]
      have h1cx : 1 - c * x ≠ 0 := by
        simpa [TauCeti.qPochhammer_zero_right_succ] using
          qPochhammer_ne_zero_of_norm_lt_one hc hq (m + 1)
      induction L with
      | zero => simp [TauCeti.qPochhammer_zero_right_succ]
      | succ L ih =>
        rw [Function.iterate_succ_apply', chenLiuDeriv_of_ne_zero hx, ih, zero_mul]
        have h0 : (chenLiuDeriv (0 : 𝕜))^[L]
            (fun t ↦ t ^ m / TauCeti.qPochhammer (c * t) 0 (m + 1)) 0 =
            if m ≤ L then c ^ (L - m) else 0 := by
          obtain ⟨hR, hsum, hf⟩ := pow_div_qPochhammer_succ_hasSum_pow hq c 0 m
          rw [iterate_chenLiuDeriv_zero_of_hasSum_pow hq.le hR hsum hf L,
            TauCeti.qPochhammer_zero_right,
            show (if L = 0 then (1 : 𝕜) else 1 - 0) = 1 by split_ifs <;> ring, one_mul]
          split_ifs with hmL
          · rw [qBinom_zero_left_eq]; simp [Nat.sub_le L m]
          · rfl
        rw [h0]
        by_cases hLm : L < m
        · have hLm1 : L + 1 ≤ m := hLm
          simp only [hLm.le, ↓reduceIte, show ¬ m ≤ L by omega, sub_zero, hLm1,
            show m - L = (m - (L + 1)) + 1 by omega, pow_succ' x]
          field_simp [hx, h1cx]
        · by_cases hLeq : L = m
          · subst hLeq
            simp only [le_refl, ↓reduceIte, Nat.not_succ_le_self, Nat.sub_self, pow_zero,
              show L + 1 - L = 1 by omega, pow_one]
            field_simp [hx, h1cx]; ring
          · have hmL : m < L := by omega
            simp only [show ¬ L ≤ m by omega, ↓reduceIte, hmL.le, show ¬ L + 1 ≤ m by omega,
              show L + 1 - m = (L - m) + 1 by omega, pow_succ' c]
            field_simp [hx, h1cx]; ring
    · have hfun : (fun t : 𝕜 ↦ t ^ m / TauCeti.qPochhammer (c * t) q (m + 1)) =
          fun t : 𝕜 ↦ (TauCeti.qPochhammer (c * t) q (m + 1))⁻¹ * t ^ m := by
        ext t; exact div_eq_inv_mul _ _
      rw [hfun, chenLiuDeriv_leibniz_repaired hq0 L _ _ hx]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hcx_ne : TauCeti.qPochhammer (c * x) q (m + i + 1) ≠ 0 :=
        qPochhammer_ne_zero_of_norm_lt_one hc hq (m + i + 1)
      rw [iterate_chenLiuDeriv_inv_qPochhammer_succ hq c m i hcx_ne,
        iterate_chenLiuDeriv_pow q (L - i) m (q ^ i * x)]

private lemma iterate_chenLiuDeriv_tsum_hahnPoly_mul_pow {q : 𝕜} (hq : ‖q‖ < 1)
    (k : ℕ) (a b x y z : 𝕜) (hmax : max ‖a‖ ‖x‖ * max ‖b‖ ‖y‖ * ‖z‖ < 1) (L : ℕ) :
    let r₂ : ℝ := max ‖b‖ ‖y‖ * ‖z‖
    let R : ℝ := if r₂ = 0 then max ‖a‖ ‖x‖ + 2 else r₂⁻¹
    let c : ℕ → 𝕜 := fun r ↦ hahnPoly r q (q ^ k) b y * z ^ r
    (0 < R) ∧
      (∀ t : 𝕜, ‖t‖ < R → Summable fun r : ℕ ↦ ‖c r‖ * ‖t‖ ^ r) ∧
      (chenLiuDeriv q)^[L] (fun t ↦ ∑' r : ℕ, c r * t ^ r) x =
        ∑' m : ℕ,
          TauCeti.qPochhammer (q ^ k) q m * (b * z) ^ m *
            (chenLiuDeriv q)^[L] (fun t ↦ t ^ m / TauCeti.qPochhammer (y * z * t) q (m + 1)) x := by
  classical
  intro r₂ R c
  have hr₂_nn : 0 ≤ r₂ := by dsimp [r₂]; positivity
  obtain ⟨hρ_pos, hρ_lt_R, hmax_lt_ρ, hr₂_mul⟩ := mid_radius_props (max ‖a‖ ‖x‖) r₂
    (by positivity) hr₂_nn (by simpa [r₂, mul_assoc] using hmax)
  have hR_pos : 0 < R := hρ_pos.trans hρ_lt_R
  have hx_lt_R : ‖x‖ < R := ((le_max_right ‖a‖ ‖x‖).trans_lt hmax_lt_ρ).trans hρ_lt_R
  have hsum_disk : ∀ t : 𝕜, ‖t‖ < R → Summable fun r : ℕ ↦ ‖c r‖ * ‖t‖ ^ r := fun t ht ↦ by
    let K_H : ℝ := 2 * Real.exp ((2 + ‖q ^ k‖) / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf q q‖
    have hrt : r₂ * ‖t‖ < 1 := hr₂_mul ht
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun r ↦ ?_)
      ((summable_succ_mul_pow_real (by positivity) hrt).mul_left K_H)
    dsimp [c]; rw [norm_mul, norm_pow]; have hh := norm_hahnPoly_le hq (q ^ k) b y r
    calc
      ‖hahnPoly r q (q ^ k) b y‖ * ‖z‖ ^ r * ‖t‖ ^ r
          ≤ K_H * (r + 1 : ℝ) * max ‖b‖ ‖y‖ ^ r * ‖z‖ ^ r * ‖t‖ ^ r := by gcongr
      _ = K_H * ((r + 1 : ℝ) * (r₂ * ‖t‖) ^ r) := by dsimp [r₂]; rw [mul_pow, mul_pow]; ring
  let γ : ℕ → ℕ → 𝕜 := fun m r ↦
    if m ≤ r then QAnalogue.qBinom q r (r - m) * (y * z) ^ (r - m) else 0
  let G : ℕ × ℕ → 𝕜 := fun p ↦
    TauCeti.qPochhammer (q ^ k) q p.1 * (b * z) ^ p.1 *
      (QAnalogue.qBinom q (p.2 + L) L * TauCeti.qPochhammer q q L * γ p.1 (p.2 + L) * x ^ p.2)
  let C_B : ℝ := 2 * Real.exp (2 / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf q q‖
  let C_P : ℝ := Real.exp (1 / (1 - ‖q‖))
  let K_G : ℝ := C_P * C_B ^ 2 * ‖TauCeti.qPochhammer q q L‖ * r₂ ^ L
  have hG_norm : Summable fun p : ℕ × ℕ ↦ ‖G p‖ := by
    rw [← (Equiv.prodComm ℕ ℕ).summable_iff]; dsimp only [Function.comp_def]
    rw [summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)]
    refine ⟨fun s ↦ summable_of_ne_finset_zero (s := Finset.range (s + L + 1)) fun m hm ↦ ?_, ?_⟩
    · rw [Finset.mem_range, not_lt] at hm; dsimp [G, γ]
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (by omega))]; simp
    · have hrx : r₂ * ‖x‖ < 1 := hr₂_mul hx_lt_R
      refine Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) (fun s ↦ ?_)
        ((summable_add_succ_mul_pow_real L (by positivity) hrx).mul_left K_G)
      rw [tsum_eq_sum (s := Finset.range (s + L + 1)) fun m hm ↦ ?_]
      · calc
          ∑ m ∈ Finset.range (s + L + 1), ‖G (m, s)‖
              ≤ ∑ _m ∈ Finset.range (s + L + 1), K_G * (r₂ * ‖x‖) ^ s := by
                refine Finset.sum_le_sum fun m hm ↦ ?_
                have hms : m ≤ s + L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
                dsimp [G, γ]; rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hms))]
                simp only [norm_mul, norm_pow]
                have h1 := norm_qPochhammer_pow_le_exp hq k m
                have h2 := norm_qBinom_le hq (s + L) L
                have h3 := norm_qBinom_le hq (s + L) (s + L - m)
                have hbz : ‖b‖ * ‖z‖ ≤ r₂ := by
                  dsimp [r₂]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg z)
                have hyz : ‖y‖ * ‖z‖ ≤ r₂ := by
                  dsimp [r₂]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg z)
                have hpow : (‖b‖ * ‖z‖) ^ m * (‖y‖ * ‖z‖) ^ (s + L - m) ≤ r₂ ^ (s + L) :=
                  (mul_le_mul (pow_le_pow_left₀ (by positivity) hbz m)
                    (pow_le_pow_left₀ (by positivity) hyz (s + L - m))
                    (by positivity) (by positivity)).trans_eq
                    (by rw [← pow_add, Nat.add_sub_cancel' hms])
                calc
                  ‖TauCeti.qPochhammer (q ^ k) q m‖ * (‖b‖ * ‖z‖) ^ m *
                      (‖QAnalogue.qBinom q (s + L) L‖ * ‖TauCeti.qPochhammer q q L‖ *
                        (‖QAnalogue.qBinom q (s + L) (s + L - m)‖ *
                          (‖y‖ * ‖z‖) ^ (s + L - m)) * ‖x‖ ^ s)
                      = (‖TauCeti.qPochhammer (q ^ k) q m‖ * ‖QAnalogue.qBinom q (s + L) L‖ *
                            ‖QAnalogue.qBinom q (s + L) (s + L - m)‖ *
                            ‖TauCeti.qPochhammer q q L‖) *
                          ((‖b‖ * ‖z‖) ^ m * (‖y‖ * ‖z‖) ^ (s + L - m)) * ‖x‖ ^ s := by ring
                  _ ≤ (C_P * C_B * C_B * ‖TauCeti.qPochhammer q q L‖) *
                        r₂ ^ (s + L) * ‖x‖ ^ s := by gcongr
                  _ = K_G * (r₂ * ‖x‖) ^ s := by
                        dsimp [K_G]; rw [pow_add r₂ s L, mul_pow]; ring
          _ = K_G * (((s + L : ℝ) + 1) * (r₂ * ‖x‖) ^ s) := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
      · rw [Finset.mem_range, not_lt] at hm; dsimp [G, γ]
        rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (by omega))]; simp
  have hG : Summable G := hG_norm.of_norm
  have hG' : Summable (Function.uncurry fun s m ↦ G (m, s)) :=
    (Equiv.prodComm ℕ ℕ).summable_iff.mpr hG
  have hcol : ∀ m : ℕ, Summable fun s : ℕ ↦ G (m, s) := fun m ↦
    ((summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mp hG_norm).1 m |>.of_norm
  have hrow : ∀ s : ℕ, Summable fun m : ℕ ↦ G (m, s) := fun s ↦
    ((summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mp
      ((Equiv.prodComm ℕ ℕ).summable_iff.mpr hG_norm)).1 s |>.of_norm
  have hway1 : (∑' p : ℕ × ℕ, G p) =
      (chenLiuDeriv q)^[L] (fun t ↦ ∑' r : ℕ, c r * t ^ r) x := by
    rw [hG.tsum_prod' hcol, Summable.tsum_comm' hG' hrow hcol,
      (iterate_chenLiuDeriv_of_hasSum_pow hq.le hR_pos hsum_disk (fun _ _ ↦ rfl) L).2 x hx_lt_R]
    refine tsum_congr fun s ↦ ?_
    rw [tsum_eq_sum (s := Finset.range (s + L + 1)) fun m hm ↦ ?_]
    · dsimp [c]; rw [hahnPoly_def, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hms : m ≤ s + L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      dsimp [G, γ]
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hms)), QAnalogue.qBinom_sub_self q hms,
        mul_pow, mul_pow, show z ^ (s + L) = z ^ m * z ^ (s + L - m) by
          rw [← pow_add, Nat.add_sub_cancel' hms]]; ring
    · rw [Finset.mem_range, not_lt] at hm; dsimp [G, γ]
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (by omega))]; simp
  have hway2 : (∑' p : ℕ × ℕ, G p) =
      ∑' m : ℕ, TauCeti.qPochhammer (q ^ k) q m * (b * z) ^ m *
        (chenLiuDeriv q)^[L] (fun t ↦ t ^ m / TauCeti.qPochhammer (y * z * t) q (m + 1)) x := by
    rw [hG.tsum_prod' hcol]
    refine tsum_congr fun m ↦ ?_
    have hyzx : ‖y * z * x‖ < 1 := by
      have h : ‖y * z‖ * ‖x‖ ≤ r₂ * ‖x‖ := by
        dsimp [r₂]; rw [norm_mul]; exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)) (norm_nonneg _)
      rw [norm_mul]; exact h.trans_lt (hr₂_mul hx_lt_R)
    obtain ⟨hRm, hsum_m, hf_m⟩ := pow_div_qPochhammer_succ_hasSum_pow hq (y * z) x m
    have hx_lt_Rm : ‖x‖ < if ‖y * z‖ = 0 then ‖x‖ + 1 else ‖y * z‖⁻¹ := by
      split_ifs with hyz0
      · linarith
      · have hyz_pos : 0 < ‖y * z‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hyz0)
        rw [← one_div, lt_div_iff₀ hyz_pos]; simpa [norm_mul, mul_comm, mul_left_comm] using hyzx
    have hder := (iterate_chenLiuDeriv_of_hasSum_pow hq.le hRm hsum_m hf_m L).2 x hx_lt_Rm
    dsimp [G]; rw [tsum_mul_left, ← hder]
  refine ⟨hR_pos, hsum_disk, ?_⟩
  rw [← hway1, hway2]

private def mehlerOuter (q : 𝕜) (n k : ℕ) (a b x y z : 𝕜) (m i : ℕ) : 𝕜 :=
  TauCeti.qPochhammer (q ^ k) q m * (b * z) ^ m *
    (TauCeti.qPochhammer (q ^ n) q i * TauCeti.qPochhammer q q (m + i) * (a * y * z) ^ i /
      (TauCeti.qPochhammer q q i * TauCeti.qPochhammer (x * y * z) q (m + i + 1)))

private def mehlerInner (q : 𝕜) (n : ℕ) (a x : 𝕜) (m i l : ℕ) : 𝕜 :=
  TauCeti.qPochhammer (q ^ (n + i)) q l * a ^ l * (q ^ i * x) ^ (m - l) /
    (TauCeti.qPochhammer q q l * TauCeti.qPochhammer q q (m - l))

private def mehlerF (q : 𝕜) (n k : ℕ) (a b x y z : 𝕜) (m i l : ℕ) : 𝕜 :=
  if l ≤ m then mehlerOuter q n k a b x y z m i * mehlerInner q n a x m i l else 0

private lemma mehler_triple_summable {q : 𝕜} (hq : ‖q‖ < 1) (n k : ℕ) {a b x y z : 𝕜}
    (hmax : max ‖a‖ ‖x‖ * max ‖b‖ ‖y‖ * ‖z‖ < 1) :
    Summable fun p : ℕ × ℕ × ℕ ↦ ‖mehlerF q n k a b x y z p.1 p.2.1 p.2.2‖ := by
  let u : ℝ := max ‖a‖ ‖x‖ * max ‖b‖ ‖y‖ * ‖z‖
  have hu_nn : 0 ≤ u := by dsimp [u]; positivity
  have hxyz : ‖x * y * z‖ < 1 := by
    have hle : ‖x * y * z‖ ≤ u := by
      dsimp [u]; rw [norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (le_max_right _ _) (le_max_right _ _) (norm_nonneg _) (by positivity))
        (norm_nonneg _)
    exact hle.trans_lt hmax
  let C_q : ℝ := 2 * Real.exp (1 / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf q q‖
  let C_P : ℝ := Real.exp (1 / (1 - ‖q‖))
  let C_D : ℝ := Real.exp (‖x * y * z‖ / (1 - ‖q‖)) *
    ((1 + ‖x * y * z‖) * Real.exp (‖x * y * z‖ / (1 - ‖q‖))) /
    ‖TauCeti.qPochhammerInf (x * y * z) q‖
  let K : ℝ := C_P ^ 4 * C_q ^ 3 * C_D
  have hK_nn : 0 ≤ K := by dsimp [K, C_P, C_q, C_D]; positivity
  have hT_le {m i l : ℕ} (hlm : l ≤ m) :
      ‖mehlerOuter q n k a b x y z m i * mehlerInner q n a x m i l‖ ≤ K * u ^ m * u ^ i := by
    have h8 : ‖(TauCeti.qPochhammer (x * y * z) q (m + i + 1))⁻¹‖ ≤ C_D := by
      simpa [C_D] using norm_inv_qPochhammer_pow_mul_le hq hxyz 0 (m + i + 1)
    dsimp [mehlerOuter, mehlerInner]; simp only [div_eq_mul_inv, mul_inv, norm_mul, norm_pow]
    have h1 := norm_qPochhammer_pow_le_exp hq k m; have h2 := norm_qPochhammer_pow_le_exp hq n i
    have h3 : ‖TauCeti.qPochhammer q q (m + i)‖ ≤ C_P := by
      dsimp [C_P]; simpa [pow_one] using norm_qPochhammer_pow_le_exp hq 1 (m + i)
    have h4 := norm_qPochhammer_pow_le_exp hq (n + i) l
    have h5 := norm_inv_qPochhammer_self_le hq i; have h6 := norm_inv_qPochhammer_self_le hq l
    have h7 := norm_inv_qPochhammer_self_le hq (m - l)
    have hqx_le : ‖q‖ ^ i * ‖x‖ ≤ max ‖a‖ ‖x‖ :=
      (mul_le_of_le_one_left (norm_nonneg x) (pow_le_one₀ (norm_nonneg q) hq.le)).trans
        (le_max_right _ _)
    have hpow_m : (‖b‖ * ‖z‖) ^ m * (‖a‖ ^ l * (‖q‖ ^ i * ‖x‖) ^ (m - l)) ≤ u ^ m :=
      (mul_le_mul (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right (le_max_left ‖b‖ ‖y‖) (norm_nonneg _)) m)
        (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (le_max_left ‖a‖ ‖x‖) l)
          (pow_le_pow_left₀ (by positivity) hqx_le (m - l)) (by positivity) (by positivity))
        (by positivity) (by positivity)).trans_eq
        (by rw [← pow_add, Nat.add_sub_cancel' hlm]; dsimp [u]; rw [mul_pow]; ring)
    have hpow_i : (‖a‖ * ‖y‖ * ‖z‖) ^ i ≤ u ^ i :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right
        (mul_le_mul (le_max_left _ _) (le_max_right _ _) (norm_nonneg _) (by positivity))
        (norm_nonneg _)) i
    calc
      ‖TauCeti.qPochhammer (q ^ k) q m‖ * (‖b‖ * ‖z‖) ^ m *
          (‖TauCeti.qPochhammer (q ^ n) q i‖ * ‖TauCeti.qPochhammer q q (m + i)‖ *
              (‖a‖ * ‖y‖ * ‖z‖) ^ i *
            (‖(TauCeti.qPochhammer q q i)⁻¹‖ *
              ‖(TauCeti.qPochhammer (x * y * z) q (m + i + 1))⁻¹‖)) *
          (‖TauCeti.qPochhammer (q ^ (n + i)) q l‖ * ‖a‖ ^ l * (‖q‖ ^ i * ‖x‖) ^ (m - l) *
            (‖(TauCeti.qPochhammer q q l)⁻¹‖ * ‖(TauCeti.qPochhammer q q (m - l))⁻¹‖))
          = (‖TauCeti.qPochhammer (q ^ k) q m‖ * ‖TauCeti.qPochhammer (q ^ n) q i‖ *
              ‖TauCeti.qPochhammer q q (m + i)‖ * ‖TauCeti.qPochhammer (q ^ (n + i)) q l‖ *
              (‖(TauCeti.qPochhammer q q i)⁻¹‖ * ‖(TauCeti.qPochhammer q q l)⁻¹‖ *
                ‖(TauCeti.qPochhammer q q (m - l))⁻¹‖) *
              ‖(TauCeti.qPochhammer (x * y * z) q (m + i + 1))⁻¹‖) *
            ((‖b‖ * ‖z‖) ^ m * (‖a‖ ^ l * (‖q‖ ^ i * ‖x‖) ^ (m - l))) *
            (‖a‖ * ‖y‖ * ‖z‖) ^ i := by ring
      _ ≤ (C_P * C_P * C_P * C_P * (C_q * C_q * C_q) * C_D) * u ^ m * u ^ i := by gcongr
      _ = K * u ^ m * u ^ i := by dsimp [K]; ring
  have hrow_i : ∀ m i : ℕ, Summable (fun l : ℕ ↦ ‖mehlerF q n k a b x y z m i l‖) ∧
      (∑' l : ℕ, ‖mehlerF q n k a b x y z m i l‖) ≤ K * (m + 1 : ℝ) * u ^ m * u ^ i :=
    fun m i ↦ by
      have h0 : ∀ l ∉ Finset.range (m + 1), ‖mehlerF q n k a b x y z m i l‖ = 0 := fun l hl ↦ by
        rw [Finset.mem_range, not_lt] at hl; dsimp [mehlerF]
        rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (by omega)), norm_zero]
      refine ⟨summable_of_ne_finset_zero h0, ?_⟩
      rw [tsum_eq_sum h0]
      calc
        ∑ l ∈ Finset.range (m + 1), ‖mehlerF q n k a b x y z m i l‖
            ≤ ∑ _l ∈ Finset.range (m + 1), K * u ^ m * u ^ i :=
          Finset.sum_le_sum fun l hl ↦ by
            have hlm : l ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
            dsimp [mehlerF]; rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hlm))]
            exact hT_le hlm
        _ = K * (m + 1 : ℝ) * u ^ m * u ^ i := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  have hgeom : Summable fun i : ℕ ↦ u ^ i := summable_geometric_of_lt_one hu_nn hmax
  have hsub_m : ∀ m : ℕ, Summable fun p : ℕ × ℕ ↦ ‖mehlerF q n k a b x y z m p.1 p.2‖ :=
    fun m ↦ (summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mpr
      ⟨fun i ↦ (hrow_i m i).1, Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦
        norm_nonneg _) (fun i ↦ (hrow_i m i).2) (hgeom.mul_left (K * (m + 1 : ℝ) * u ^ m))⟩
  rw [summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)]
  refine ⟨hsub_m, Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _)
    (fun m ↦ ?_) ((summable_succ_mul_pow_real hu_nn hmax).mul_left (K * ∑' i : ℕ, u ^ i))⟩
  rw [(hsub_m m).tsum_prod' (fun i ↦ (hrow_i m i).1)]
  exact (Summable.tsum_le_tsum (fun i ↦ (hrow_i m i).2)
    ((summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mp (hsub_m m)).2
    (hgeom.mul_left _)).trans_eq (by rw [tsum_mul_left]; ring)

omit [CompleteSpace 𝕜] in
private lemma mehler_term_algebra {q : 𝕜} (hq : ‖q‖ < 1) (n k m L i : ℕ) (a b x y z : 𝕜)
    (hiL : i ≤ L) (hlm : L - i ≤ m) :
    mehlerOuter q n k a b x y z m i * mehlerInner q n a x m i (L - i) =
      heineWeight q n L * a ^ L *
        (TauCeti.qPochhammer (q ^ k) q m * (b * z) ^ m *
          (QAnalogue.qBinom q L i *
            ((y * z) ^ i * TauCeti.qPochhammer (q ^ (m + 1)) q i /
              TauCeti.qPochhammer (y * z * x) q (m + i + 1)) *
            (QAnalogue.qBinom q m (L - i) * TauCeti.qPochhammer q q (L - i) *
              (q ^ i * x) ^ (m - (L - i))))) := by
  have hqi := qPochhammer_self_ne_zero_of_norm_lt_one hq i
  have hqLi := qPochhammer_self_ne_zero_of_norm_lt_one hq (L - i)
  have hqL := qPochhammer_self_ne_zero_of_norm_lt_one hq L
  have hqm := qPochhammer_self_ne_zero_of_norm_lt_one hq m
  have hqmLi := qPochhammer_self_ne_zero_of_norm_lt_one hq (m - (L - i))
  have hqnL : TauCeti.qPochhammer (q ^ n) q L =
      TauCeti.qPochhammer (q ^ n) q i * TauCeti.qPochhammer (q ^ (n + i)) q (L - i) := by
    have hL : L = i + (L - i) := (Nat.add_sub_cancel' hiL).symm
    conv_lhs => rw [hL]; rw [TauCeti.qPochhammer_add, ← pow_add]
  have hqmi : TauCeti.qPochhammer q q (m + i) =
      TauCeti.qPochhammer q q m * TauCeti.qPochhammer (q ^ (m + 1)) q i := by
    rw [TauCeti.qPochhammer_add, ← pow_succ' q m]
  have haL : a ^ L = a ^ i * a ^ (L - i) := by rw [← pow_add, Nat.add_sub_cancel' hiL]
  dsimp [mehlerOuter, mehlerInner]
  rw [heineWeight_eq_qPochhammer_div_of_norm_lt_one hq n L,
    qBinom_eq_qPochhammer_div_of_norm_lt_one hq hiL,
    qBinom_eq_qPochhammer_div_of_norm_lt_one hq hlm, hqnL, hqmi, haL,
    show y * z * x = x * y * z by ring,
    show (a * y * z) ^ i = a ^ i * (y * z) ^ i by rw [mul_assoc, mul_pow]]
  generalize TauCeti.qPochhammer q q i = d1 at hqi ⊢
  generalize TauCeti.qPochhammer q q (L - i) = d2 at hqLi ⊢
  generalize TauCeti.qPochhammer q q L = d3 at hqL ⊢
  generalize TauCeti.qPochhammer q q m = d4 at hqm ⊢
  generalize TauCeti.qPochhammer q q (m - (L - i)) = d5 at hqmLi ⊢
  generalize TauCeti.qPochhammer (x * y * z) q (m + i + 1) = D0
  generalize TauCeti.qPochhammer (q ^ k) q m * (b * z) ^ m = P1
  generalize TauCeti.qPochhammer (q ^ n) q i = P2a
  generalize TauCeti.qPochhammer (q ^ (n + i)) q (L - i) = P2b
  generalize TauCeti.qPochhammer (q ^ (m + 1)) q i = P3; generalize a ^ i = P4a
  generalize a ^ (L - i) = P4b; generalize (y * z) ^ i = P4c
  generalize (q ^ i * x) ^ (m - (L - i)) = P4d
  field_simp [hqi, hqLi, hqL, hqm, hqmLi]

private lemma mehler_tsum_rhs {q : 𝕜} (hq : ‖q‖ < 1) (n k : ℕ) {a b x y z : 𝕜}
    (hmax : max ‖a‖ ‖x‖ * max ‖b‖ ‖y‖ * ‖z‖ < 1) :
    (∑' p : ℕ × ℕ × ℕ, mehlerF q n k a b x y z p.1 p.2.1 p.2.2) =
      ∑' m : ℕ, ∑' i : ℕ,
        mehlerOuter q n k a b x y z m i *
          ∑ l ∈ Finset.range (m + 1), mehlerInner q n a x m i l := by
  have hF : Summable fun p : ℕ × ℕ × ℕ ↦ mehlerF q n k a b x y z p.1 p.2.1 p.2.2 :=
    (mehler_triple_summable hq n k hmax).of_norm
  have hrow_m (m : ℕ) : Summable fun p : ℕ × ℕ ↦ mehlerF q n k a b x y z m p.1 p.2 :=
    hF.comp_injective (show Function.Injective (fun p : ℕ × ℕ ↦ (m, p)) from
      fun _ _ h ↦ (Prod.mk.inj h).2)
  have hcol_mi (m i : ℕ) : Summable fun l : ℕ ↦ mehlerF q n k a b x y z m i l :=
    (hrow_m m).comp_injective (show Function.Injective (fun l : ℕ ↦ (i, l)) from
      fun _ _ h ↦ (Prod.mk.inj h).2)
  rw [hF.tsum_prod' hrow_m]
  refine tsum_congr fun m ↦ ?_
  rw [(hrow_m m).tsum_prod' (hcol_mi m)]
  refine tsum_congr fun i ↦ ?_
  rw [tsum_eq_sum (s := Finset.range (m + 1)) fun l hl ↦ ?_]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hlm : l ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    dsimp [mehlerF]; rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hlm))]
  · rw [Finset.mem_range, not_lt] at hl; dsimp [mehlerF]
    rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (by omega))]

private lemma tsum_fin_prod {N : ℕ} (g : Fin N → ℕ → 𝕜)
    (hg : Summable fun p : Fin N × ℕ ↦ g p.1 p.2) :
    (∑' p : Fin N × ℕ, g p.1 p.2) = ∑' m : ℕ, ∑ i : Fin N, g i m := by
  have hcol (i : Fin N) : Summable (g i) :=
    hg.comp_injective (show Function.Injective (fun m : ℕ ↦ (i, m)) from
      fun _ _ h ↦ (Prod.mk.inj h).2)
  rw [hg.tsum_prod' hcol]
  dsimp only
  rw [tsum_fintype, Summable.tsum_finsetSum (fun i _ ↦ hcol i)]

private lemma tsum_mehler_reindex (f : ℕ → ℕ → ℕ → 𝕜)
    (hf : Summable fun p : ℕ × ℕ × ℕ ↦ ‖f p.1 p.2.1 p.2.2‖) :
    (∑' p : ℕ × ℕ × ℕ, f p.1 p.2.1 p.2.2) =
      ∑' L : ℕ, ∑' m : ℕ, ∑ i ∈ Finset.range (L + 1), f m i (L - i) := by
  have hE : Summable fun s : (Σ L : ℕ, Fin (L + 1) × ℕ) ↦
      ‖f s.2.2 s.2.1.1 (s.1 - s.2.1.1)‖ :=
    mehlerEquiv.summable_iff.mpr hf
  have hfun (s : Σ L : ℕ, Fin (L + 1) × ℕ) : mehlerEquiv s = (s.2.2, s.2.1.1, s.1 - s.2.1.1) := rfl
  rw [← mehlerEquiv.tsum_eq (fun p : ℕ × ℕ × ℕ ↦ f p.1 p.2.1 p.2.2)]
  simp_rw [hfun]
  rw [hE.of_norm.tsum_sigma' (fun L ↦ (hE.sigma_factor L).of_norm)]
  refine tsum_congr fun L ↦ ?_
  rw [tsum_fin_prod (fun (i : Fin (L + 1)) (m : ℕ) ↦ f m i.1 (L - i.1))
    ((hE.sigma_factor L).of_norm)]
  exact tsum_congr fun m ↦ Fin.sum_univ_eq_sum_range (fun i ↦ f m i (L - i)) (L + 1)

private lemma mehler_L_term {q : 𝕜} (hq : ‖q‖ < 1) (n k m L : ℕ) {a b x y z : 𝕜}
    (hxyz : ‖x * y * z‖ < 1) :
    (∑ i ∈ Finset.range (L + 1), mehlerF q n k a b x y z m i (L - i)) =
      heineWeight q n L * a ^ L *
        (TauCeti.qPochhammer (q ^ k) q m * (b * z) ^ m *
          (chenLiuDeriv q)^[L] (fun t ↦ t ^ m / TauCeti.qPochhammer (y * z * t) q (m + 1)) x) := by
  rw [iterate_chenLiuDeriv_pow_div_qPochhammer_succ hq (y * z) m L
      (by rw [show y * z * x = x * y * z by ring]; exact hxyz),
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hiL : i ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  by_cases hlm : L - i ≤ m
  · dsimp [mehlerF]; rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hlm))]
    exact mehler_term_algebra hq n k m L i a b x y z hiL hlm
  · have hgt : m < L - i := Nat.lt_of_not_ge hlm
    dsimp [mehlerF]; rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hlm h)),
      QAnalogue.qBinom_eq_zero_of_lt q hgt]; simp

private lemma mehler_tsum_lhs {q : 𝕜} (hq : ‖q‖ < 1) (n k : ℕ) {a b x y z : 𝕜}
    (hmax : max ‖a‖ ‖x‖ * max ‖b‖ ‖y‖ * ‖z‖ < 1) :
    (∑' p : ℕ × ℕ × ℕ, mehlerF q n k a b x y z p.1 p.2.1 p.2.2) =
      heineBinomialOp q a n (fun t ↦ ∑' r : ℕ, hahnPoly r q (q ^ k) b y * z ^ r * t ^ r) x := by
  have hxyz : ‖x * y * z‖ < 1 := by
    have hle : ‖x * y * z‖ ≤ max ‖a‖ ‖x‖ * max ‖b‖ ‖y‖ * ‖z‖ := by
      rw [norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (le_max_right _ _) (le_max_right _ _) (norm_nonneg _) (by positivity))
        (norm_nonneg _)
    exact hle.trans_lt hmax
  rw [tsum_mehler_reindex (mehlerF q n k a b x y z) (mehler_triple_summable hq n k hmax),
    heineBinomialOp_def]
  refine tsum_congr fun L ↦ ?_
  have hder := (iterate_chenLiuDeriv_tsum_hahnPoly_mul_pow hq k a b x y z hmax L).2.2
  dsimp only at hder
  rw [hder, ← tsum_mul_left]
  exact tsum_congr fun m ↦ mehler_L_term hq n k m L hxyz

/-- Mehler-type bilinear ordinary generating function for homogeneous Hahn polynomials: for
$\lVert q \rVert < 1$ and
$\max(\lVert a \rVert, \lVert x \rVert) \max(\lVert b \rVert, \lVert y \rVert) \lVert z \rVert <
1$,
$\sum_{m=0}^\infty \Phi_m^{(q^n)}(a, x \mid q) \Phi_m^{(q^k)}(b, y \mid q) z^m =
\sum_{m=0}^\infty (q^k; q)_m (b z)^m \sum_{i=0}^\infty
\frac{(q^n; q)_i (q; q)_{m+i} (a y z)^i}{(q; q)_i (x y z; q)_{m+i+1}}
\sum_{l=0}^m \frac{(q^{n+i}; q)_l a^l (q^i x)^{m-l}}{(q; q)_l (q; q)_{m-l}}$. -/
theorem tsum_hahnPoly_mul_hahnPoly_mul_pow_repaired {q : 𝕜} (hq : ‖q‖ < 1) (n k : ℕ)
    {a b x y z : 𝕜} (hmax : max ‖a‖ ‖x‖ * max ‖b‖ ‖y‖ * ‖z‖ < 1) :
    Summable (fun m : ℕ ↦ hahnPoly m q (q ^ n) a x * hahnPoly m q (q ^ k) b y * z ^ m) ∧
      (∑' m : ℕ, hahnPoly m q (q ^ n) a x * hahnPoly m q (q ^ k) b y * z ^ m) =
        ∑' m : ℕ,
          TauCeti.qPochhammer (q ^ k) q m * (b * z) ^ m *
            ∑' i : ℕ,
              (TauCeti.qPochhammer (q ^ n) q i * TauCeti.qPochhammer q q (m + i) *
                  (a * y * z) ^ i /
                (TauCeti.qPochhammer q q i * TauCeti.qPochhammer (x * y * z) q (m + i + 1))) *
              ∑ l ∈ Finset.range (m + 1),
                TauCeti.qPochhammer (q ^ (n + i)) q l * a ^ l * (q ^ i * x) ^ (m - l) /
                  (TauCeti.qPochhammer q q l * TauCeti.qPochhammer q q (m - l)) := by
  classical
  let r₂ : ℝ := max ‖b‖ ‖y‖ * ‖z‖
  let R : ℝ := if r₂ = 0 then max ‖a‖ ‖x‖ + 2 else r₂⁻¹
  let ρ : ℝ := (max ‖a‖ ‖x‖ + R) / 2
  obtain ⟨_, hρ_lt_R, hmax_lt_ρ, hr₂_mul⟩ := mid_radius_props (max ‖a‖ ‖x‖) r₂
    (by positivity) (by dsimp [r₂]; positivity) (by simpa [r₂, mul_assoc] using hmax)
  let c : ℕ → 𝕜 := fun r ↦ hahnPoly r q (q ^ k) b y * z ^ r
  have hsum_ρ : Summable fun r : ℕ ↦ ‖c r‖ * ρ ^ r := by
    let K_H : ℝ := 2 * Real.exp ((2 + ‖q ^ k‖) / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf q q‖
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun r ↦ ?_)
      ((summable_succ_mul_pow_real (by positivity) (hr₂_mul hρ_lt_R)).mul_left K_H)
    dsimp [c]; rw [norm_mul, norm_pow]; have hh := norm_hahnPoly_le hq (q ^ k) b y r
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh (by positivity))
      (by positivity)).trans_eq (by dsimp [r₂]; rw [mul_pow, mul_pow]; ring)
  obtain ⟨hsum_c, h_eq⟩ := sum_hahnPoly_eq_heineBinomialOp_of_tsum_pow hq a x n hρ_lt_R
    ((le_max_left ‖a‖ ‖x‖).trans_lt hmax_lt_ρ) ((le_max_right ‖a‖ ‖x‖).trans_lt hmax_lt_ρ)
    ((iterate_chenLiuDeriv_tsum_hahnPoly_mul_pow hq k a b x y z hmax 0).2.1)
    hsum_ρ (fun _ _ ↦ rfl)
  have hcomm (m : ℕ) : c m * hahnPoly m q (q ^ n) a x =
      hahnPoly m q (q ^ n) a x * hahnPoly m q (q ^ k) b y * z ^ m := by dsimp [c]; ring
  refine ⟨hsum_c.congr hcomm, ?_⟩
  rw [← tsum_congr hcomm, h_eq, ← mehler_tsum_lhs hq n k hmax, mehler_tsum_rhs hq n k hmax]
  refine tsum_congr fun m ↦ ?_
  dsimp [mehlerOuter, mehlerInner]
  rw [← tsum_mul_left]; exact tsum_congr fun i ↦ by ring

/-- Compact Hahn-polynomial form of the Mehler-type bilinear generating function, expressing the
inner finite $l$-sum as $\Phi_m^{(q^{n+i})}(a, q^i x \mid q) / (q; q)_m$. -/
theorem tsum_hahnPoly_mul_hahnPoly_mul_pow_eq_hahnPoly {q : 𝕜} (hq : ‖q‖ < 1) (n k : ℕ)
    {a b x y z : 𝕜} (hmax : max ‖a‖ ‖x‖ * max ‖b‖ ‖y‖ * ‖z‖ < 1) :
    (∑' m : ℕ, hahnPoly m q (q ^ n) a x * hahnPoly m q (q ^ k) b y * z ^ m) =
      ∑' m : ℕ,
        TauCeti.qPochhammer (q ^ k) q m * (b * z) ^ m *
          ∑' i : ℕ,
            (TauCeti.qPochhammer (q ^ n) q i * TauCeti.qPochhammer q q (m + i) *
                (a * y * z) ^ i /
              (TauCeti.qPochhammer q q i * TauCeti.qPochhammer (x * y * z) q (m + i + 1))) *
            (hahnPoly m q (q ^ (n + i)) a (q ^ i * x) / TauCeti.qPochhammer q q m) := by
  rw [(tsum_hahnPoly_mul_hahnPoly_mul_pow_repaired hq n k hmax).2]
  refine tsum_congr fun m ↦ ?_
  congr 1; refine tsum_congr fun i ↦ ?_; congr 1
  rw [hahnPoly_def, Finset.sum_div]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hlm : l ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  have hqm := qPochhammer_self_ne_zero_of_norm_lt_one hq m
  have hql := qPochhammer_self_ne_zero_of_norm_lt_one hq l
  have hqml := qPochhammer_self_ne_zero_of_norm_lt_one hq (m - l)
  rw [qBinom_eq_qPochhammer_div_of_norm_lt_one hq hlm]
  field_simp [hqm, hql, hqml]

end Theorem10

/-! ### Theorem 11: Rogers-Type Bilinear Generating Function (Repaired, `L462–475`) -/

section Theorem11

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]

/-- Rogers-type bilinear $q$-exponential generating function for homogeneous Hahn polynomials: for
$\lVert q \rVert < 1$ and $\lVert x y z \rVert, \lVert b x z \rVert, \lVert a y z \rVert,
\lVert a b z \rVert < 1$,
$\sum_{m=0}^\infty \Phi_m^{(q^n)}(a, x \mid q) \Phi_m^{(q^k)}(b, y \mid q) \frac{z^m}{(q; q)_m}
= \frac{(q^k b x z; q)_\infty}{(x y z, b x z; q)_\infty}
\sum_{m=0}^\infty \frac{(q^n; q)_m}{(q, q^k b x z; q)_m} a^m \sum_{l=0}^m \binom{m}{l}_q
\Phi_l^{(b x z)}(y z, b z \mid q) (-q^k b z)^{m - l} q^{\binom{m - l}{2}}$. -/
theorem tsum_hahnPoly_mul_hahnPoly_mul_pow_div_qPochhammer_repaired {q : 𝕜} (hq : ‖q‖ < 1)
    (n k : ℕ) {a b x y z : 𝕜} (hxyz : ‖x * y * z‖ < 1) (hbxz : ‖b * x * z‖ < 1)
    (hayz : ‖a * y * z‖ < 1) (habz : ‖a * b * z‖ < 1) :
    Summable (fun m : ℕ ↦
        hahnPoly m q (q ^ n) a x * hahnPoly m q (q ^ k) b y * z ^ m /
          TauCeti.qPochhammer q q m) ∧
      (∑' m : ℕ,
          hahnPoly m q (q ^ n) a x * hahnPoly m q (q ^ k) b y * z ^ m /
            TauCeti.qPochhammer q q m) =
        (TauCeti.qPochhammerInf (q ^ k * b * x * z) q /
            (TauCeti.qPochhammerInf (x * y * z) q * TauCeti.qPochhammerInf (b * x * z) q)) *
          ∑' m : ℕ,
            (TauCeti.qPochhammer (q ^ n) q m /
                (TauCeti.qPochhammer q q m * TauCeti.qPochhammer (q ^ k * b * x * z) q m)) *
              a ^ m *
              ∑ l ∈ Finset.range (m + 1),
                QAnalogue.qBinom q m l * hahnPoly l q (b * x * z) (y * z) (b * z) *
                  (-q ^ k * b * z) ^ (m - l) * q ^ (m - l).choose 2 := by
  classical
  have hmax : max ‖a‖ ‖x‖ * max ‖b‖ ‖y‖ * ‖z‖ < 1 := by
    have h1 : max ‖b‖ ‖y‖ * ‖z‖ = max ‖b * z‖ ‖y * z‖ := by
      rw [max_mul_of_nonneg _ _ (norm_nonneg z), ← norm_mul, ← norm_mul]
    rw [mul_assoc, h1, mul_max_of_nonneg _ _ (by positivity),
      max_mul_of_nonneg _ _ (norm_nonneg _), max_mul_of_nonneg _ _ (norm_nonneg _)]
    exact max_lt (max_lt (by simpa [norm_mul, mul_assoc] using habz)
      (by simpa [norm_mul, mul_assoc, mul_left_comm] using hbxz))
      (max_lt (by simpa [norm_mul, mul_assoc] using hayz)
        (by simpa [norm_mul, mul_assoc] using hxyz))
  let r₂ : ℝ := max ‖b‖ ‖y‖ * ‖z‖
  let R : ℝ := if r₂ = 0 then max ‖a‖ ‖x‖ + 2 else r₂⁻¹
  let ρ : ℝ := (max ‖a‖ ‖x‖ + R) / 2
  obtain ⟨hρ_pos, hρ_lt_R, hmax_lt_ρ, hr₂_mul⟩ := mid_radius_props (max ‖a‖ ‖x‖) r₂
    (by positivity) (by dsimp [r₂]; positivity) (by simpa [r₂, mul_assoc] using hmax)
  have hR_pos : 0 < R := hρ_pos.trans hρ_lt_R
  have haρ : ‖a‖ < ρ := (le_max_left ‖a‖ ‖x‖).trans_lt hmax_lt_ρ
  have hxρ : ‖x‖ < ρ := (le_max_right ‖a‖ ‖x‖).trans_lt hmax_lt_ρ
  have hxR : ‖x‖ < R := hxρ.trans hρ_lt_R
  let c : ℕ → 𝕜 := fun m ↦ hahnPoly m q (q ^ k) b y * z ^ m / TauCeti.qPochhammer q q m
  let C_q : ℝ := 2 * Real.exp (1 / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf q q‖
  let K_H : ℝ := 2 * Real.exp ((2 + ‖q ^ k‖) / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf q q‖
  have hsum_bd {w : ℝ} (hw0 : 0 ≤ w) (hwR : w < R) : Summable fun m : ℕ ↦ ‖c m‖ * w ^ m := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_)
      ((summable_succ_mul_pow_real (by positivity) (hr₂_mul hwR)).mul_left (K_H * C_q))
    dsimp [c]; rw [div_eq_mul_inv, norm_mul, norm_mul, norm_pow]
    calc
      ‖hahnPoly m q (q ^ k) b y‖ * ‖z‖ ^ m * ‖(TauCeti.qPochhammer q q m)⁻¹‖ * w ^ m
          ≤ (K_H * (m + 1 : ℝ) * max ‖b‖ ‖y‖ ^ m) * ‖z‖ ^ m * C_q * w ^ m :=
            mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right
              (norm_hahnPoly_le hq (q ^ k) b y m) (by positivity))
              (norm_inv_qPochhammer_self_le hq m) (by positivity) (by positivity))
              (pow_nonneg hw0 m)
      _ = (K_H * C_q) * ((m + 1 : ℝ) * (r₂ * w) ^ m) := by dsimp [r₂]; rw [mul_pow, mul_pow]; ring
  let f : 𝕜 → 𝕜 := fun t ↦ ∑' m : ℕ, c m * t ^ m
  let g : 𝕜 → 𝕜 := fun t ↦
    TauCeti.qPochhammerInf (q ^ k * b * z * t) q /
      (TauCeti.qPochhammerInf (y * z * t) q * TauCeti.qPochhammerInf (b * z * t) q)
  have hfg : ∀ t : 𝕜, ‖t‖ < R → f t = g t := fun t ht ↦ by
    have hyt : ‖y * (z * t)‖ < 1 := by
      have h : ‖y * (z * t)‖ ≤ r₂ * ‖t‖ := by
        dsimp [r₂]; rw [norm_mul, norm_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      exact h.trans_lt (hr₂_mul ht)
    have hbt : ‖b * (z * t)‖ < 1 := by
      have h : ‖b * (z * t)‖ ≤ r₂ * ‖t‖ := by
        dsimp [r₂]; rw [norm_mul, norm_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      exact h.trans_lt (hr₂_mul ht)
    have h8 := (tsum_hahnPoly_mul_pow_div_qPochhammer hq k hyt hbt).2
    dsimp [f, g, c]
    rw [show (∑' m : ℕ, hahnPoly m q (q ^ k) b y * z ^ m / TauCeti.qPochhammer q q m * t ^ m) =
        ∑' m : ℕ, hahnPoly m q (q ^ k) b y * (z * t) ^ m / TauCeti.qPochhammer q q m by
      refine tsum_congr fun m ↦ ?_; rw [mul_pow]; ring, h8]
    simp only [mul_assoc]
  obtain ⟨hsum_c, h_eq⟩ := sum_hahnPoly_eq_heineBinomialOp_of_tsum_pow hq a x n hρ_lt_R haρ hxρ
    (fun t ht ↦ hsum_bd (norm_nonneg t) ht) (hsum_bd hρ_pos.le hρ_lt_R) (fun _ _ ↦ rfl)
  have hcomm (m : ℕ) : c m * hahnPoly m q (q ^ n) a x =
      hahnPoly m q (q ^ n) a x * hahnPoly m q (q ^ k) b y * z ^ m / TauCeti.qPochhammer q q m := by
    dsimp [c]; ring
  refine ⟨hsum_c.congr hcomm, ?_⟩
  have hqbxz : ‖(q ^ k * b * z) * x‖ < 1 := by
    rw [show q ^ k * b * z * x = q ^ k * (b * x * z) by ring, norm_mul, norm_pow]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hq.le)).trans_lt hbxz
  have h5 := (heineBinomialOp_qPochhammerInf_div_repaired hq (a := y * z) (b := b * z)
    (c := q ^ k * b * z) (d := a) (x := x) (by rw [← mul_assoc]; exact hayz)
    (by rw [← mul_assoc]; exact habz)
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by rwa [show y * z * x = x * y * z by ring]))
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by rwa [show b * z * x = b * x * z by ring]))
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hqbxz) n).2
  rw [← tsum_congr hcomm, h_eq, heineBinomialOp_congr_disk hq.le a n hR_pos hfg hxR]
  dsimp [g]
  rw [show (fun t : 𝕜 ↦ TauCeti.qPochhammerInf (q ^ k * b * z * t) q /
        (TauCeti.qPochhammerInf (y * z * t) q * TauCeti.qPochhammerInf (b * z * t) q)) =
      (fun t : 𝕜 ↦ TauCeti.qPochhammerInf ((q ^ k * b * z) * t) q /
        (TauCeti.qPochhammerInf ((y * z) * t) q * TauCeti.qPochhammerInf ((b * z) * t) q)) by
    ext t; simp only [mul_assoc], h5]
  simp only [show q ^ k * b * z * x = q ^ k * b * x * z by ring,
    show y * z * x = x * y * z by ring, show b * z * x = b * x * z by ring,
    show -(q ^ k * b * z) = -q ^ k * b * z by ring]

/-- Rogers-type bilinear $q$-exponential generating function under the single norm bound
$\max(\lVert a \rVert, \lVert x \rVert) \max(\lVert b \rVert, \lVert y \rVert) \lVert z \rVert <
1$. -/
theorem tsum_hahnPoly_mul_hahnPoly_mul_pow_div_qPochhammer_of_max {q : 𝕜} (hq : ‖q‖ < 1)
    (n k : ℕ) {a b x y z : 𝕜} (hmax : max ‖a‖ ‖x‖ * max ‖b‖ ‖y‖ * ‖z‖ < 1) :
    Summable (fun m : ℕ ↦
        hahnPoly m q (q ^ n) a x * hahnPoly m q (q ^ k) b y * z ^ m /
          TauCeti.qPochhammer q q m) ∧
      (∑' m : ℕ,
          hahnPoly m q (q ^ n) a x * hahnPoly m q (q ^ k) b y * z ^ m /
            TauCeti.qPochhammer q q m) =
        (TauCeti.qPochhammerInf (q ^ k * b * x * z) q /
            (TauCeti.qPochhammerInf (x * y * z) q * TauCeti.qPochhammerInf (b * x * z) q)) *
          ∑' m : ℕ,
            (TauCeti.qPochhammer (q ^ n) q m /
                (TauCeti.qPochhammer q q m * TauCeti.qPochhammer (q ^ k * b * x * z) q m)) *
              a ^ m *
              ∑ l ∈ Finset.range (m + 1),
                QAnalogue.qBinom q m l * hahnPoly l q (b * x * z) (y * z) (b * z) *
                  (-q ^ k * b * z) ^ (m - l) * q ^ (m - l).choose 2 := by
  have hbnd {u v : 𝕜} (hu : ‖u‖ ≤ max ‖a‖ ‖x‖) (hv : ‖v‖ ≤ max ‖b‖ ‖y‖) : ‖u * v * z‖ < 1 := by
    rw [norm_mul, norm_mul]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul hu hv (norm_nonneg _) (by positivity)) (norm_nonneg _)).trans_lt hmax
  exact tsum_hahnPoly_mul_hahnPoly_mul_pow_div_qPochhammer_repaired hq n k
    (hbnd (le_max_right _ _) (le_max_right _ _))
    (by rw [mul_comm b x]; exact hbnd (le_max_right _ _) (le_max_left _ _))
    (hbnd (le_max_left _ _) (le_max_right _ _)) (hbnd (le_max_left _ _) (le_max_left _ _))

end Theorem11

/-! ### Theorem 12: Double Ordinary Generating Function (Repaired, `L477–509`) -/

section Theorem12

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]

private lemma inv_one_sub_mul_prod_hasSum_pow (M : ℝ) (y z : 𝕜) :
    let R : ℝ := if max ‖z‖ ‖y‖ = 0 then M + 3 else (max ‖z‖ ‖y‖)⁻¹
    let c : ℕ → 𝕜 := fun r ↦ ∑ n ∈ Finset.range (r + 1), z ^ n * y ^ (r - n)
    (∀ {w : ℝ}, 0 ≤ w → w < R → Summable fun r : ℕ ↦ ‖c r‖ * w ^ r) ∧
      (∀ t : 𝕜, ‖t‖ < R → (1 - z * t)⁻¹ * (1 - y * t)⁻¹ = ∑' r : ℕ, c r * t ^ r) := by
  intro R c
  let r₂ : ℝ := max ‖z‖ ‖y‖
  have hr₂_nn : 0 ≤ r₂ := by dsimp [r₂]; positivity
  have hr₂_mul : ∀ {w : ℝ}, w < R → r₂ * w < 1 := fun {w} hw ↦ by
    dsimp [R] at hw; split_ifs at hw with hr0
    · change r₂ = 0 at hr0; rw [hr0, zero_mul]; norm_num
    · have hr_pos : 0 < r₂ := lt_of_le_of_ne hr₂_nn (Ne.symm hr0)
      rw [← lt_div_iff₀' hr_pos, div_eq_mul_inv, one_mul]; exact hw
  refine ⟨fun {w} hw0 hw ↦ ?_, fun t ht ↦ ?_⟩
  · refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun r ↦ ?_)
      (summable_succ_mul_pow_real (by positivity) (hr₂_mul hw))
    have hc_le : ‖c r‖ ≤ (r + 1 : ℝ) * r₂ ^ r := by
      calc
        ‖c r‖ ≤ ∑ n ∈ Finset.range (r + 1), ‖z ^ n * y ^ (r - n)‖ := norm_sum_le _ _
        _ ≤ ∑ _n ∈ Finset.range (r + 1), r₂ ^ r :=
          Finset.sum_le_sum fun n hn ↦ by
            rw [norm_mul, norm_pow, norm_pow]
            exact pow_mul_pow_le_max_pow (norm_nonneg z) (norm_nonneg y)
              (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))
        _ = (r + 1 : ℝ) * r₂ ^ r := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    exact (mul_le_mul_of_nonneg_right hc_le (pow_nonneg hw0 r)).trans_eq (by rw [mul_pow]; ring)
  · obtain ⟨hzt, hyt⟩ := norm_mul_lt_one_of_max ht hr₂_mul
    have hs : ∀ {u : 𝕜}, ‖u * t‖ < 1 → Summable fun n : ℕ ↦ ‖u ^ n * t ^ n‖ := fun hut ↦
      (summable_geometric_of_lt_one (norm_nonneg _) hut).congr fun n ↦ by
        simp only [norm_mul, norm_pow, mul_pow]
    rw [← tsum_geometric_of_norm_lt_one hzt, ← tsum_geometric_of_norm_lt_one hyt,
      show (∑' n : ℕ, (z * t) ^ n) = ∑' n : ℕ, z ^ n * t ^ n from tsum_congr (mul_pow z t),
      show (∑' m : ℕ, (y * t) ^ m) = ∑' m : ℕ, y ^ m * t ^ m from tsum_congr (mul_pow y t)]
    exact tsum_mul_tsum_pow_eq_cauchy (fun n ↦ z ^ n) (fun m ↦ y ^ m) t (hs hzt) (hs hyt)

private lemma iterate_chenLiuDeriv_inv_one_sub_mul_prod {q : 𝕜} (hq : ‖q‖ < 1) (y z : 𝕜) (l : ℕ)
    {x : 𝕜} (hxz : ‖x * z‖ < 1) (hxy : ‖x * y‖ < 1) :
    (chenLiuDeriv q)^[l] (fun t ↦ (1 - z * t)⁻¹ * (1 - y * t)⁻¹) x =
      ∑ i ∈ Finset.range (l + 1),
        QAnalogue.qBinom q l i *
          (z ^ i * TauCeti.qPochhammer q q i / TauCeti.qPochhammer (z * x) q (i + 1)) *
          (y ^ (l - i) * TauCeti.qPochhammer q q (l - i) /
            TauCeti.qPochhammer (y * (q ^ i * x)) q (l - i + 1)) := by
  classical
  by_cases hx : x = 0
  · subst hx
    obtain ⟨hbd, hf⟩ := inv_one_sub_mul_prod_hasSum_pow 0 y z
    rw [iterate_chenLiuDeriv_zero_of_hasSum_pow hq.le (by split_ifs <;> positivity)
      (fun t ht ↦ hbd (norm_nonneg t) ht) hf l, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hil : i ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hqi := qPochhammer_self_ne_zero_of_norm_lt_one hq i
    have hqli := qPochhammer_self_ne_zero_of_norm_lt_one hq (l - i)
    have hql := qPochhammer_self_ne_zero_of_norm_lt_one hq l
    rw [mul_zero, TauCeti.qPochhammer_zero_left, div_one, mul_zero, mul_zero,
      TauCeti.qPochhammer_zero_left, div_one, qBinom_eq_qPochhammer_div_of_norm_lt_one hq hil]
    field_simp [hqi, hqli, hql]
  · by_cases hq0 : q = 0
    · subst hq0
      have hzero_rhs : ∀ (n : ℕ) (w : 𝕜),
          (∑ i ∈ Finset.range (n + 1),
            QAnalogue.qBinom (0 : 𝕜) n i *
              (z ^ i * TauCeti.qPochhammer (0 : 𝕜) 0 i / TauCeti.qPochhammer (z * w) 0 (i + 1)) *
              (y ^ (n - i) * TauCeti.qPochhammer (0 : 𝕜) 0 (n - i) /
                TauCeti.qPochhammer (y * ((0 : 𝕜) ^ i * w)) 0 (n - i + 1))) =
            if n = 0 then (1 - z * w)⁻¹ * (1 - y * w)⁻¹
            else y ^ n / ((1 - z * w) * (1 - y * w)) +
              (∑ i ∈ Finset.Ico 1 (n + 1), z ^ i * y ^ (n - i)) / (1 - z * w) := by
        intro n w
        have hterm0 : ∀ i ∈ Finset.range (n + 1),
            QAnalogue.qBinom (0 : 𝕜) n i *
                (z ^ i * TauCeti.qPochhammer (0 : 𝕜) 0 i / TauCeti.qPochhammer (z * w) 0 (i + 1)) *
                (y ^ (n - i) * TauCeti.qPochhammer (0 : 𝕜) 0 (n - i) /
                  TauCeti.qPochhammer (y * ((0 : 𝕜) ^ i * w)) 0 (n - i + 1)) =
              if i = 0 then y ^ n / ((1 - z * w) * (1 - y * w))
              else z ^ i * y ^ (n - i) / (1 - z * w) := by
          intro i hi
          rw [Finset.mem_range, Nat.lt_succ_iff] at hi
          rw [qBinom_zero_left_eq n i, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hi)), one_mul,
            TauCeti.qPochhammer_zero_right 0 i,
            show (if i = 0 then (1 : 𝕜) else 1 - 0) = 1 by split_ifs <;> ring, mul_one,
            TauCeti.qPochhammer_zero_right 0 (n - i),
            show (if n - i = 0 then (1 : 𝕜) else 1 - 0) = 1 by split_ifs <;> ring, mul_one,
            TauCeti.qPochhammer_zero_right_succ (z * w) i,
            TauCeti.qPochhammer_zero_right_succ (y * ((0 : 𝕜) ^ i * w)) (n - i)]
          cases i with
          | zero =>
            simp only [↓reduceIte, pow_zero, one_mul, Nat.sub_zero]
            rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv_rev]; ring
          | succ i =>
            simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
              zero_pow (Nat.succ_ne_zero i), zero_mul, mul_zero, sub_zero, div_one]; ring
        rw [Finset.sum_congr rfl hterm0]
        cases n with
        | zero =>
          simp only [zero_add, Finset.range_one, Finset.sum_singleton, ↓reduceIte, pow_zero]
          rw [div_eq_mul_inv, mul_inv_rev]; ring
        | succ n =>
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
          rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos (n + 1))]
          simp only [↓reduceIte]; congr 1; rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hi0 : i ≠ 0 := by rw [Finset.mem_Ico] at hi; omega
          simp [hi0]
      rw [hzero_rhs l x]
      have h1zx : 1 - z * x ≠ 0 := by
        simpa [TauCeti.qPochhammer_zero_right_succ] using
          qPochhammer_ne_zero_of_norm_lt_one (by rwa [mul_comm]) hq (l + 1)
      have h1yx : 1 - y * x ≠ 0 := by
        simpa [TauCeti.qPochhammer_zero_right_succ] using
          qPochhammer_ne_zero_of_norm_lt_one (by rwa [mul_comm]) hq (l + 1)
      have h1xy : 1 - x * y ≠ 0 := by rwa [mul_comm]
      induction l with
      | zero => simp
      | succ l ih =>
        rw [Function.iterate_succ_apply', chenLiuDeriv_of_ne_zero hx, ih, zero_mul]
        have h0 : (chenLiuDeriv (0 : 𝕜))^[l] (fun t ↦ (1 - z * t)⁻¹ * (1 - y * t)⁻¹) 0 =
            ∑ i ∈ Finset.range (l + 1), z ^ i * y ^ (l - i) := by
          obtain ⟨hbd, hf⟩ := inv_one_sub_mul_prod_hasSum_pow 0 y z
          rw [iterate_chenLiuDeriv_zero_of_hasSum_pow hq.le (by split_ifs <;> positivity)
            (fun t ht ↦ hbd (norm_nonneg t) ht) hf l, TauCeti.qPochhammer_zero_right]
          split_ifs <;> ring
        rw [h0]; cases l with
        | zero =>
          simp only [zero_add, ↓reduceIte, one_ne_zero, Finset.range_one, Finset.sum_singleton,
            pow_zero, mul_one, pow_one, Nat.Ico_succ_singleton, Nat.sub_self]
          field_simp [hx, h1zx, h1yx, h1xy]; ring
        | succ l =>
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
          have hsum_split : (∑ i ∈ Finset.range (l + 2), z ^ i * y ^ (l + 1 - i)) =
              y ^ (l + 1) + ∑ i ∈ Finset.Ico 1 (l + 2), z ^ i * y ^ (l + 1 - i) := by
            rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos (l + 1))]; simp
          have hshift : (∑ i ∈ Finset.Ico 1 (l + 3), z ^ i * y ^ (l + 2 - i)) =
              z * y ^ (l + 1) + z * ∑ i ∈ Finset.Ico 1 (l + 2), z ^ i * y ^ (l + 1 - i) := by
            rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < l + 3)]
            simp only [pow_one, show l + 2 - 1 = l + 1 by omega]; congr 1
            have hIco : Finset.Ico 2 (l + 3) = Finset.image (· + 1) (Finset.Ico 1 (l + 2)) := by
              ext j; simp [Finset.mem_Ico]; omega
            rw [hIco, Finset.sum_image (fun a _ b _ h ↦ by omega), Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [show l + 2 - (i + 1) = l + 1 - i by omega, pow_succ']; ring
          rw [hsum_split, hshift]
          generalize ∑ i ∈ Finset.Ico 1 (l + 2), z ^ i * y ^ (l + 1 - i) = S
          field_simp [hx, h1zx, h1yx, h1xy]; ring
    · rw [chenLiuDeriv_leibniz_repaired hq0 l _ _ hx]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hzx : TauCeti.qPochhammer (z * x) q (i + 1) ≠ 0 :=
        qPochhammer_ne_zero_of_norm_lt_one (by rwa [mul_comm]) hq (i + 1)
      have hyx : TauCeti.qPochhammer (y * (q ^ i * x)) q (l - i + 1) ≠ 0 := by
        refine qPochhammer_ne_zero_of_norm_lt_one ?_ hq (l - i + 1)
        rw [show y * (q ^ i * x) = q ^ i * (x * y) by ring, norm_mul, norm_pow]
        exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hq.le)).trans_lt
          hxy
      rw [iterate_chenLiuDeriv_inv_one_sub_mul hq z i hzx,
        iterate_chenLiuDeriv_inv_one_sub_mul hq y (l - i) hyx]

private lemma heineBinomialOp_inv_one_sub_mul_prod {q : 𝕜} (hq : ‖q‖ < 1) (k : ℕ)
    {b x y z : 𝕜} (hbz : ‖b * z‖ < 1) (hby : ‖b * y‖ < 1) (hxz : ‖x * z‖ < 1)
    (hxy : ‖x * y‖ < 1) :
    heineBinomialOp q b k (fun t ↦ (1 - z * t)⁻¹ * (1 - y * t)⁻¹) x =
      ∑' i : ℕ,
        (TauCeti.qPochhammer (q ^ k) q i * (b * z) ^ i /
            (TauCeti.qPochhammer (x * z) q (i + 1) * (1 - q ^ i * x * y))) *
          phi21 (q ^ (k + i)) q (q ^ (i + 1) * x * y) q (b * y) := by
  let G : ℕ × ℕ → 𝕜 := fun p ↦
    (TauCeti.qPochhammer (q ^ k) q p.1 * (b * z) ^ p.1 /
        TauCeti.qPochhammer (x * z) q (p.1 + 1)) *
      (TauCeti.qPochhammer (q ^ (k + p.1)) q p.2 * (b * y) ^ p.2 /
        TauCeti.qPochhammer (y * (q ^ p.1 * x)) q (p.2 + 1))
  let C_P : ℝ := Real.exp (1 / (1 - ‖q‖))
  let C_zx : ℝ := Real.exp (‖x * z‖ / (1 - ‖q‖)) *
    ((1 + ‖x * z‖) * Real.exp (‖x * z‖ / (1 - ‖q‖))) / ‖TauCeti.qPochhammerInf (x * z) q‖
  let C_yx : ℝ := Real.exp (‖x * y‖ / (1 - ‖q‖)) *
    ((1 + ‖x * y‖) * Real.exp (‖x * y‖ / (1 - ‖q‖))) / ‖TauCeti.qPochhammerInf (y * x) q‖
  let K_G : ℝ := C_P * C_zx * C_P * C_yx
  have hG_norm : Summable fun p : ℕ × ℕ ↦ ‖G p‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_)
      (((summable_geometric_of_lt_one (norm_nonneg (b * z)) hbz).mul_of_nonneg
        (summable_geometric_of_lt_one (norm_nonneg (b * y)) hby)
        (fun _ ↦ by positivity) (fun _ ↦ by positivity)).mul_left K_G)
    have hd1 : ‖(TauCeti.qPochhammer (x * z) q (p.1 + 1))⁻¹‖ ≤ C_zx := by
      simpa [C_zx] using norm_inv_qPochhammer_pow_mul_le hq hxz 0 (p.1 + 1)
    have hd2 : ‖(TauCeti.qPochhammer (y * (q ^ p.1 * x)) q (p.2 + 1))⁻¹‖ ≤ C_yx := by
      dsimp [C_yx]
      rw [show y * (q ^ p.1 * x) = (y * x) * q ^ p.1 by ring,
        show ‖x * y‖ = ‖y * x‖ by rw [mul_comm]]
      exact norm_inv_qPochhammer_pow_mul_le hq (by rwa [mul_comm] : ‖y * x‖ < 1) p.1 (p.2 + 1)
    dsimp [G]; simp only [div_eq_mul_inv, norm_mul, norm_pow]
    have hp1 := norm_qPochhammer_pow_le_exp hq k p.1
    have hp2 := norm_qPochhammer_pow_le_exp hq (k + p.1) p.2
    calc
      ‖TauCeti.qPochhammer (q ^ k) q p.1‖ * (‖b‖ * ‖z‖) ^ p.1 *
          ‖(TauCeti.qPochhammer (x * z) q (p.1 + 1))⁻¹‖ *
          (‖TauCeti.qPochhammer (q ^ (k + p.1)) q p.2‖ * (‖b‖ * ‖y‖) ^ p.2 *
            ‖(TauCeti.qPochhammer (y * (q ^ p.1 * x)) q (p.2 + 1))⁻¹‖)
          = (‖TauCeti.qPochhammer (q ^ k) q p.1‖ *
              ‖(TauCeti.qPochhammer (x * z) q (p.1 + 1))⁻¹‖ *
              ‖TauCeti.qPochhammer (q ^ (k + p.1)) q p.2‖ *
              ‖(TauCeti.qPochhammer (y * (q ^ p.1 * x)) q (p.2 + 1))⁻¹‖) *
            ((‖b‖ * ‖z‖) ^ p.1 * (‖b‖ * ‖y‖) ^ p.2) := by ring
      _ ≤ (C_P * C_zx * C_P * C_yx) * ((‖b‖ * ‖z‖) ^ p.1 * (‖b‖ * ‖y‖) ^ p.2) := by gcongr
      _ = K_G * ((‖b‖ * ‖z‖) ^ p.1 * (‖b‖ * ‖y‖) ^ p.2) := rfl
  have hG : Summable G := hG_norm.of_norm
  have hG_sigma : Summable fun s : (Σ r : ℕ, Fin (r + 1)) ↦ G (sumFinEquiv s) :=
    sumFinEquiv.summable_iff.mpr hG
  have hG_way1 : (∑' p : ℕ × ℕ, G p) =
      heineBinomialOp q b k (fun t ↦ (1 - z * t)⁻¹ * (1 - y * t)⁻¹) x := by
    rw [← sumFinEquiv.tsum_eq G, hG_sigma.tsum_sigma' (fun _ ↦ Summable.of_finite),
      heineBinomialOp_def]
    refine tsum_congr fun l ↦ ?_
    rw [heineWeight_eq_qPochhammer_div_of_norm_lt_one hq k l,
      iterate_chenLiuDeriv_inv_one_sub_mul_prod hq y z l hxz hxy, tsum_fintype]
    dsimp [sumFinEquiv]
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ G (i, l - i)) (l + 1), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hil : i ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hqi := qPochhammer_self_ne_zero_of_norm_lt_one hq i
    have hqli := qPochhammer_self_ne_zero_of_norm_lt_one hq (l - i)
    have hql := qPochhammer_self_ne_zero_of_norm_lt_one hq l
    have hqkl : TauCeti.qPochhammer (q ^ k) q l =
        TauCeti.qPochhammer (q ^ k) q i * TauCeti.qPochhammer (q ^ (k + i)) q (l - i) := by
      conv_lhs => rw [(Nat.add_sub_cancel' hil).symm]; rw [TauCeti.qPochhammer_add, ← pow_add]
    have hb : b ^ l = b ^ i * b ^ (l - i) := by rw [← pow_add, Nat.add_sub_cancel' hil]
    dsimp [G]
    rw [hqkl, hb, qBinom_eq_qPochhammer_div_of_norm_lt_one hq hil, mul_pow, mul_pow,
      show z * x = x * z by ring]
    field_simp [hqi, hqli, hql]
  have hG_way2 : (∑' p : ℕ × ℕ, G p) =
      ∑' i : ℕ,
        (TauCeti.qPochhammer (q ^ k) q i * (b * z) ^ i /
            (TauCeti.qPochhammer (x * z) q (i + 1) * (1 - q ^ i * x * y))) *
          phi21 (q ^ (k + i)) q (q ^ (i + 1) * x * y) q (b * y) := by
    rw [hG.tsum_prod' (fun i ↦ hG.comp_injective
      (show Function.Injective (fun r : ℕ ↦ (i, r)) from fun _ _ h ↦ (Prod.mk.inj h).2))]
    refine tsum_congr fun i ↦ ?_
    rw [phi21_eq_tsum, ← tsum_mul_left]
    refine tsum_congr fun r ↦ ?_
    have hqr := qPochhammer_self_ne_zero_of_norm_lt_one hq r
    have hstep : TauCeti.qPochhammer (y * (q ^ i * x)) q (r + 1) =
        (1 - q ^ i * x * y) * TauCeti.qPochhammer (q ^ (i + 1) * x * y) q r := by
      rw [TauCeti.qPochhammer_succ_left]; congr 1; · ring
      · congr 1; rw [pow_succ']; ring
    dsimp [G]; rw [hstep]; field_simp [hqr]
  rw [← hG_way1, hG_way2]

/-- Double ordinary generating function of homogeneous Hahn polynomials: for
$\lVert q \rVert < 1$ and $\lVert b z \rVert, \lVert b y \rVert, \lVert x z \rVert,
\lVert x y \rVert < 1$,
$\sum_{n=0}^\infty \sum_{m=0}^\infty \Phi_{n+m}^{(q^k)}(b, x \mid q) z^n y^m =
\sum_{i=0}^\infty \frac{(q^k; q)_i (b z)^i}{(x z; q)_{i+1} (1 - q^i x y)}
{}_2\phi_1(q^{k+i}, q; q^{i+1} x y; q, b y)$. -/
theorem tsum_hahnPoly_add_mul_pow_repaired {q : 𝕜} (hq : ‖q‖ < 1) (k : ℕ) {b x y z : 𝕜}
    (hbz : ‖b * z‖ < 1) (hby : ‖b * y‖ < 1) (hxz : ‖x * z‖ < 1) (hxy : ‖x * y‖ < 1) :
    Summable (fun p : ℕ × ℕ ↦ hahnPoly (p.1 + p.2) q (q ^ k) b x * z ^ p.1 * y ^ p.2) ∧
      (∑' p : ℕ × ℕ, hahnPoly (p.1 + p.2) q (q ^ k) b x * z ^ p.1 * y ^ p.2) =
        (∑' i : ℕ,
          (TauCeti.qPochhammer (q ^ k) q i * (b * z) ^ i /
              (TauCeti.qPochhammer (x * z) q (i + 1) * (1 - q ^ i * x * y))) *
            phi21 (q ^ (k + i)) q (q ^ (i + 1) * x * y) q (b * y)) ∧
      (∑' n : ℕ, ∑' m : ℕ, hahnPoly (n + m) q (q ^ k) b x * z ^ n * y ^ m) =
        ∑' i : ℕ,
          (TauCeti.qPochhammer (q ^ k) q i * (b * z) ^ i /
              (TauCeti.qPochhammer (x * z) q (i + 1) * (1 - q ^ i * x * y))) *
            phi21 (q ^ (k + i)) q (q ^ (i + 1) * x * y) q (b * y) := by
  have hu {u : 𝕜} (hbu : ‖b * u‖ < 1) (hxu : ‖x * u‖ < 1) : max ‖b‖ ‖x‖ * ‖u‖ < 1 := by
    rw [max_mul_of_nonneg _ _ (norm_nonneg u), ← norm_mul, ← norm_mul]; exact max_lt hbu hxu
  obtain ⟨hprod_sum, hrow_sum, hsum_grouped⟩ := summable_hahnPoly_add_mul hq k b x
    (fun n ↦ z ^ n) (fun m ↦ y ^ m) zero_le_one zero_le_one (norm_nonneg z) (norm_nonneg y)
    (hu hbz hxz) (hu hby hxy)
    (fun n ↦ by rw [one_mul, norm_pow]) (fun m ↦ by rw [one_mul, norm_pow])
  obtain ⟨hbd, hf⟩ := inv_one_sub_mul_prod_hasSum_pow (max ‖b‖ ‖x‖) y z
  have hMr : max ‖b‖ ‖x‖ * max ‖z‖ ‖y‖ < 1 := by
    rw [max_mul_of_nonneg _ _ (by positivity), mul_max_of_nonneg _ _ (norm_nonneg _),
      mul_max_of_nonneg _ _ (norm_nonneg _)]
    simpa [← norm_mul] using max_lt (max_lt hbz hby) (max_lt hxz hxy)
  have heq := hsum_grouped.trans ((heineBinomialOp_of_cauchy_hasSum hq k b x _ _
    (max ‖z‖ ‖y‖) (by positivity) hMr hbd hf).trans
    (heineBinomialOp_inv_one_sub_mul_prod hq k hbz hby hxz hxy))
  exact ⟨hprod_sum, heq, by rw [← hprod_sum.tsum_prod' hrow_sum, heq]⟩

end Theorem12

/-! ### Theorem 13: Double $q$-Exponential Generating Function (`L511–537`) -/

section Theorem13

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]

private lemma inv_qPochhammerInf_mul_hasSum_pow' {q : 𝕜} (hq : ‖q‖ < 1) (M : ℝ) (y z : 𝕜) :
    let R : ℝ := if max ‖y‖ ‖z‖ = 0 then M + 3 else (max ‖y‖ ‖z‖)⁻¹
    let c : ℕ → 𝕜 := fun r ↦
      ∑ n ∈ Finset.range (r + 1),
        (y ^ n / TauCeti.qPochhammer q q n) * (z ^ (r - n) / TauCeti.qPochhammer q q (r - n))
    (∀ {w : ℝ}, 0 ≤ w → w < R → Summable fun r : ℕ ↦ ‖c r‖ * w ^ r) ∧
      (∀ t : 𝕜, ‖t‖ < R →
        (TauCeti.qPochhammerInf (y * t) q * TauCeti.qPochhammerInf (z * t) q)⁻¹ =
          ∑' r : ℕ, c r * t ^ r) := by
  intro R c
  let r₂ : ℝ := max ‖y‖ ‖z‖
  have hr₂_nn : 0 ≤ r₂ := by dsimp [r₂]; positivity
  have hr₂_mul {w : ℝ} (hw : w < R) : r₂ * w < 1 := by
    dsimp [R] at hw; split_ifs at hw with hr0
    · change r₂ = 0 at hr0; rw [hr0, zero_mul]; norm_num
    · rw [← lt_div_iff₀' (lt_of_le_of_ne hr₂_nn (Ne.symm hr0)), div_eq_mul_inv, one_mul]; exact hw
  let C_q : ℝ := 2 * Real.exp (1 / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf q q‖
  refine ⟨fun {w} hw0 hw ↦ ?_, fun t ht ↦ ?_⟩
  · refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun r ↦ ?_)
      ((summable_succ_mul_pow_real (by positivity) (hr₂_mul hw)).mul_left (C_q ^ 2))
    have hc_le : ‖c r‖ ≤ C_q ^ 2 * (r + 1 : ℝ) * r₂ ^ r := by
      calc
        ‖c r‖ ≤ ∑ n ∈ Finset.range (r + 1),
            ‖(y ^ n / TauCeti.qPochhammer q q n) *
              (z ^ (r - n) / TauCeti.qPochhammer q q (r - n))‖ := norm_sum_le _ _
        _ ≤ ∑ _n ∈ Finset.range (r + 1), C_q ^ 2 * r₂ ^ r :=
          Finset.sum_le_sum fun n hn ↦ by
            rw [norm_mul, div_eq_mul_inv, div_eq_mul_inv, norm_mul, norm_mul, norm_pow, norm_pow]
            calc
              ‖y‖ ^ n * ‖(TauCeti.qPochhammer q q n)⁻¹‖ *
                  (‖z‖ ^ (r - n) * ‖(TauCeti.qPochhammer q q (r - n))⁻¹‖)
                  = (‖(TauCeti.qPochhammer q q n)⁻¹‖ * ‖(TauCeti.qPochhammer q q (r - n))⁻¹‖) *
                      (‖y‖ ^ n * ‖z‖ ^ (r - n)) := by ring
              _ ≤ (C_q * C_q) * r₂ ^ r :=
                mul_le_mul (mul_le_mul (norm_inv_qPochhammer_self_le hq n)
                  (norm_inv_qPochhammer_self_le hq (r - n)) (norm_nonneg _) (by positivity))
                  (pow_mul_pow_le_max_pow (norm_nonneg y) (norm_nonneg z)
                    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))) (by positivity) (by positivity)
              _ = C_q ^ 2 * r₂ ^ r := by ring
        _ = C_q ^ 2 * (r + 1 : ℝ) * r₂ ^ r := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    exact (mul_le_mul_of_nonneg_right hc_le (pow_nonneg hw0 r)).trans_eq (by rw [mul_pow]; ring)
  · obtain ⟨hyt, hzt⟩ := norm_mul_lt_one_of_max ht hr₂_mul
    have hinv {u : 𝕜} (hut : ‖u * t‖ < 1) : (TauCeti.qPochhammerInf (u * t) q)⁻¹ =
        ∑' n : ℕ, (u ^ n / TauCeti.qPochhammer q q n) * t ^ n := by
      have h := tsum_inv_qPochhammer_mul_pow hq hut
      rw [one_div] at h; rw [← h]; exact tsum_congr fun n ↦ by rw [mul_pow]; ring
    have hsum_u {u : 𝕜} (hut : ‖u * t‖ < 1) :
        Summable fun n : ℕ ↦ ‖(u ^ n / TauCeti.qPochhammer q q n) * t ^ n‖ :=
      (summable_norm_qBinomial_term 0 hq hut).congr fun n ↦ by
        simp only [TauCeti.qPochhammer_zero_left, one_div_mul_eq_div, norm_div, norm_mul, norm_pow]
        ring
    rw [mul_inv_rev, mul_comm, hinv hyt, hinv hzt]
    exact tsum_mul_tsum_pow_eq_cauchy (fun n ↦ y ^ n / TauCeti.qPochhammer q q n)
      (fun m ↦ z ^ m / TauCeti.qPochhammer q q m) t (hsum_u hyt) (hsum_u hzt)

/-- Double $q$-exponential generating function of homogeneous Hahn polynomials: for
$\lVert q \rVert < 1$ and $\lVert b z \rVert, \lVert b y \rVert, \lVert x z \rVert,
\lVert x y \rVert < 1$,
$\sum_{n=0}^\infty \sum_{m=0}^\infty \Phi_{n+m}^{(q^k)}(b, x \mid q)
\frac{y^n}{(q; q)_n} \frac{z^m}{(q; q)_m} =
\frac{(q^k b z; q)_\infty}{(y x, x z, b z; q)_\infty}
{}_2\phi_1(q^k, x z; q^k b z; q, b y)$. -/
theorem tsum_hahnPoly_add_mul_pow_div_qPochhammer {q : 𝕜} (hq : ‖q‖ < 1) (k : ℕ) {b x y z : 𝕜}
    (hbz : ‖b * z‖ < 1) (hby : ‖b * y‖ < 1) (hxz : ‖x * z‖ < 1) (hxy : ‖x * y‖ < 1) :
    Summable (fun p : ℕ × ℕ ↦
        hahnPoly (p.1 + p.2) q (q ^ k) b x * (y ^ p.1 / TauCeti.qPochhammer q q p.1) *
          (z ^ p.2 / TauCeti.qPochhammer q q p.2)) ∧
      (∑' p : ℕ × ℕ,
          hahnPoly (p.1 + p.2) q (q ^ k) b x * (y ^ p.1 / TauCeti.qPochhammer q q p.1) *
            (z ^ p.2 / TauCeti.qPochhammer q q p.2)) =
        (TauCeti.qPochhammerInf (q ^ k * b * z) q /
            (TauCeti.qPochhammerInf (y * x) q * TauCeti.qPochhammerInf (x * z) q *
              TauCeti.qPochhammerInf (b * z) q)) *
          phi21 (q ^ k) (x * z) (q ^ k * b * z) q (b * y) ∧
      (∑' n : ℕ, ∑' m : ℕ,
          hahnPoly (n + m) q (q ^ k) b x * (y ^ n / TauCeti.qPochhammer q q n) *
            (z ^ m / TauCeti.qPochhammer q q m)) =
        (TauCeti.qPochhammerInf (q ^ k * b * z) q /
            (TauCeti.qPochhammerInf (y * x) q * TauCeti.qPochhammerInf (x * z) q *
              TauCeti.qPochhammerInf (b * z) q)) *
          phi21 (q ^ k) (x * z) (q ^ k * b * z) q (b * y) := by
  let C_q : ℝ := 2 * Real.exp (1 / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf q q‖
  have hCq_nn : 0 ≤ C_q := by dsimp [C_q]; positivity
  have hu {u : 𝕜} (hbu : ‖b * u‖ < 1) (hxu : ‖x * u‖ < 1) : max ‖b‖ ‖x‖ * ‖u‖ < 1 := by
    rw [max_mul_of_nonneg _ _ (norm_nonneg u), ← norm_mul, ← norm_mul]; exact max_lt hbu hxu
  have hcf (u : 𝕜) (n : ℕ) : ‖u ^ n / TauCeti.qPochhammer q q n‖ ≤ C_q * ‖u‖ ^ n := by
    rw [div_eq_mul_inv, norm_mul, norm_pow, mul_comm]
    exact mul_le_mul_of_nonneg_right (norm_inv_qPochhammer_self_le hq n) (by positivity)
  obtain ⟨hprod_sum, hrow_sum, hsum_grouped⟩ := summable_hahnPoly_add_mul hq k b x
    (fun n ↦ y ^ n / TauCeti.qPochhammer q q n) (fun m ↦ z ^ m / TauCeti.qPochhammer q q m)
    hCq_nn hCq_nn (norm_nonneg y) (norm_nonneg z) (hu hby hxy) (hu hbz hxz) (hcf y) (hcf z)
  obtain ⟨hbd, hf⟩ := inv_qPochhammerInf_mul_hasSum_pow' hq (max ‖b‖ ‖x‖) y z
  have hMr : max ‖b‖ ‖x‖ * max ‖y‖ ‖z‖ < 1 := by
    rw [max_mul_of_nonneg _ _ (by positivity), mul_max_of_nonneg _ _ (norm_nonneg _),
      mul_max_of_nonneg _ _ (norm_nonneg _)]
    simpa [← norm_mul] using max_lt (max_lt hby hbz) (max_lt hxy hxz)
  have heq := hsum_grouped.trans ((heineBinomialOp_of_cauchy_hasSum hq k b x _ _
    (max ‖y‖ ‖z‖) (by positivity) hMr hbd hf).trans
    ((heineBinomialOp_inv_qPochhammerInf_mul hq hby hbz
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by rwa [mul_comm]))
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by rwa [mul_comm])) k).trans
      (by rw [show z * x = x * z by ring])))
  exact ⟨hprod_sum, heq, by rw [← hprod_sum.tsum_prod' hrow_sum, heq]⟩

end Theorem13

end Papers.arxiv_2410_18058
