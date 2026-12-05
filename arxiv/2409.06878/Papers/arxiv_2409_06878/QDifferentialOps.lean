module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Orozco López, "Deformed Homogeneous
   Polynomials and the Generalized $q$-Exponential Operator", arXiv:2409.06878,
   https://arxiv.org/abs/2409.06878, DOI: https://doi.org/10.46298/cm.16723. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_06878.BasicIdentities

import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Section 2: The $q$-Differential Operator $D_q$ and Infinite-Product Leibniz Identities

Formalization of Section 2 (`cimart.tex:201-239`) of Ronald Orozco
López, *Deformed homogeneous polynomials and the deformed $q$-exponential operator*
(`arXiv:2409.06878`, Communications in Mathematics 34 (2026), no. 2, 7):

1. The Chen--Liu $q$-differential operator $D_q$ (`eqn_qdiff`), its iterated $q$-Leibniz rule
   (`eqn_leibniz`), and the monomial power rule.
2. The $q$-difference identity and iterated derivative formula for $\mathrm{e}_q(a x, u)$
   (`eqn_kder_basic`) and for products $\mathrm{e}_q(a x, u) \mathrm{e}_q(b x, v)$
   (`eqn_lei_prod_exp`), valid for all $x$ in the convergence domain including $x = 0$.
3. Disproof (`iterate_chenLiuDeriv_qPochhammerInf_mul_cimart_false`) and $(-1)^n$-repair
   (`iterate_chenLiuDeriv_qPochhammerInf_mul`) of `eqn_iden6`, plus `eqn_iden7` and `eqn_iden8`.

## Main declarations

* `chenLiuDeriv_eq_div`, `iterate_chenLiuDeriv_mul_leibniz`, `iterate_chenLiuDeriv_pow_eq_div`,
  `iterate_chenLiuDeriv_pow_eq_div_of_norm_lt_one`, `iterate_chenLiuDeriv_pow_eq_zero_of_lt`.
* `deformedQExp_qdiff_identity`, `iterate_chenLiuDeriv_deformedQExp`,
  `iterate_chenLiuDeriv_mul_deformedQExp`.
* `iterate_chenLiuDeriv_qPochhammerInf_mul_cimart_false`,
  `iterate_chenLiuDeriv_qPochhammerInf_mul`, `iterate_chenLiuDeriv_qPochhammerInf_div`,
  `iterate_chenLiuDeriv_inv_qPochhammerInf_mul`.

## Source correspondence

* `cimart.tex:204-213` (`eqn_qdiff`, `eqn_leibniz`): `chenLiuDeriv_eq_div`,
  `iterate_chenLiuDeriv_mul_leibniz`, `iterate_chenLiuDeriv_pow_eq_div`,
  `iterate_chenLiuDeriv_pow_eq_div_of_norm_lt_one`, `iterate_chenLiuDeriv_pow_eq_zero_of_lt`.
* `cimart.tex:215-225` (`eqn_kder_basic`, `eqn_lei_prod_exp`): `deformedQExp_qdiff_identity`,
  `iterate_chenLiuDeriv_deformedQExp`, `iterate_chenLiuDeriv_mul_deformedQExp`.
* `cimart.tex:226-238` (`eqn_iden6`--`eqn_iden8`):
  `iterate_chenLiuDeriv_qPochhammerInf_mul_cimart_false`,
  `iterate_chenLiuDeriv_qPochhammerInf_mul`, `iterate_chenLiuDeriv_qPochhammerInf_div`,
  `iterate_chenLiuDeriv_inv_qPochhammerInf_mul`.

## Formalization Notes

* `cimart.tex:228` (`eqn_iden6`): drops the sign prefactor $(-1)^n$; refuted in
  `iterate_chenLiuDeriv_qPochhammerInf_mul_cimart_false` and repaired in
  `iterate_chenLiuDeriv_qPochhammerInf_mul`.
-/

public section

namespace Papers.arxiv_2409_06878

section Section2

/-- Difference-quotient formula for the Chen--Liu $q$-differential operator (`cimart.tex:204`,
`eqn_qdiff`): $D_q f(x) = \frac{f(x) - f(q x)}{x}$ for $x \ne 0$. -/
theorem chenLiuDeriv_eq_div {𝕜 : Type*} [NontriviallyNormedField 𝕜] (q : 𝕜) (f : 𝕜 → 𝕜)
    {x : 𝕜} (hx : x ≠ 0) :
    QCalculus.chenLiuDeriv q f x = (f x - f (q * x)) / x :=
  QCalculus.chenLiuDeriv_of_ne_zero hx

/-- Iterated $q$-Leibniz rule (`cimart.tex:208`, `eqn_leibniz`) for $q \ne 0$ and $x \ne 0$:
$D_q^n\{f(x) g(x)\} = \sum_{k=0}^n q^{k(k-n)} \binom{n}{k}_q D_q^k\{f(x)\}
D_q^{n-k}\{g(q^k x)\}$. -/
theorem iterate_chenLiuDeriv_mul_leibniz {𝕜 : Type*} [NontriviallyNormedField 𝕜] {q : 𝕜}
    (hq : q ≠ 0) (n : ℕ) (f g : 𝕜 → 𝕜) {x : 𝕜} (hx : x ≠ 0) :
    (QCalculus.chenLiuDeriv q)^[n] (fun t ↦ f t * g t) x =
      ∑ k ∈ Finset.range (n + 1),
        (q ^ (k * (n - k)))⁻¹ * QAnalogue.qBinom q n k *
          (QCalculus.chenLiuDeriv q)^[k] f x *
          (QCalculus.chenLiuDeriv q)^[n - k] (fun t ↦ g (q ^ k * t)) x :=
  QCalculus.iterate_chenLiuDeriv_mul_comp_of_ne_zero hq n f g hx

/-- Iterated $q$-derivative of a monomial (`cimart.tex:212`) for $n \le k$ and
$(q; q)_{k - n} \ne 0$: $D_q^n x^k = \frac{(q; q)_k}{(q; q)_{k - n}} x^{k - n}$. -/
theorem iterate_chenLiuDeriv_pow_eq_div {𝕜 : Type*} [NontriviallyNormedField 𝕜] (q : 𝕜)
    {n k : ℕ} (hnk : n ≤ k) (hqkn : TauCeti.qPochhammer q q (k - n) ≠ 0) (x : 𝕜) :
    (QCalculus.chenLiuDeriv q)^[n] (fun t ↦ t ^ k) x =
      TauCeti.qPochhammer q q k / TauCeti.qPochhammer q q (k - n) * x ^ (k - n) := by
  rw [QCalculus.iterate_chenLiuDeriv_pow]
  have hmul := QCalculus.qBinom_mul_qPochhammer_mul_qPochhammer q hnk
  have hdiv : QAnalogue.qBinom q k n * TauCeti.qPochhammer q q n =
      TauCeti.qPochhammer q q k / TauCeti.qPochhammer q q (k - n) :=
    eq_div_of_mul_eq hqkn (by linear_combination hmul)
  rw [hdiv]

/-- Iterated $q$-derivative of a monomial for $\lVert q \rVert < 1$ and $n \le k$. -/
theorem iterate_chenLiuDeriv_pow_eq_div_of_norm_lt_one {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) {n k : ℕ} (hnk : n ≤ k) (x : 𝕜) :
    (QCalculus.chenLiuDeriv q)^[n] (fun t ↦ t ^ k) x =
      TauCeti.qPochhammer q q k / TauCeti.qPochhammer q q (k - n) * x ^ (k - n) :=
  iterate_chenLiuDeriv_pow_eq_div q hnk
    (QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq (k - n)) x

/-- Iterated $q$-derivative of a monomial vanishes when $k < n$. -/
theorem iterate_chenLiuDeriv_pow_eq_zero_of_lt {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (q : 𝕜) {n k : ℕ} (hkn : k < n) (x : 𝕜) :
    (QCalculus.chenLiuDeriv q)^[n] (fun t ↦ t ^ k) x = 0 := by
  rw [QCalculus.iterate_chenLiuDeriv_pow, QAnalogue.qBinom_eq_zero_of_lt q hkn, zero_mul, zero_mul]

/-- $q$-difference identity for the deformed $q$-exponential (`cimart.tex:216`, `eqn_kder_basic`):
$\mathrm{e}_q(z, u) - \mathrm{e}_q(q z, u) - z\,\mathrm{e}_q(u z, u) = 0$. -/
theorem deformedQExp_qdiff_identity {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {q u z : 𝕜} (hq : ‖q‖ < 1) (huz : ‖u‖ < 1 ∨ (‖u‖ ≤ 1 ∧ ‖z‖ < 1)) :
    QCalculus.deformedQExp q u z - QCalculus.deformedQExp q u (q * z) -
      z * QCalculus.deformedQExp q u (u * z) = 0 := by
  have hqz : ‖u‖ < 1 ∨ (‖u‖ ≤ 1 ∧ ‖q * z‖ < 1) := huz.imp id fun ⟨hu, hz⟩ ↦ ⟨hu, by
    rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg z) hq.le).trans_lt hz⟩
  have hs1 := QCalculus.summable_deformedQExpTerm hq huz
  have hs2 := QCalculus.summable_deformedQExpTerm hq hqz
  rw [QCalculus.deformedQExp_eq_tsum, QCalculus.deformedQExp_eq_tsum,
    QCalculus.deformedQExp_eq_tsum, ← hs1.tsum_sub hs2, (hs1.sub hs2).tsum_eq_zero_add]
  simp only [QCalculus.deformedQExpTerm_zero, sub_self, zero_add]
  have hterm : (∑' n : ℕ, (QCalculus.deformedQExpTerm q u z (n + 1) -
      QCalculus.deformedQExpTerm q u (q * z) (n + 1))) =
      z * ∑' n : ℕ, QCalculus.deformedQExpTerm q u (u * z) n := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    have hch : (n + 1).choose 2 = n.choose 2 + n := by
      rw [Nat.choose_succ_succ' n 1, Nat.choose_one_right, add_comm]
    have h1q : 1 - q ^ (n + 1) ≠ 0 := sub_ne_zero.mpr fun h ↦ by
      have : ‖q ^ (n + 1)‖ < 1 := by
        rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero n)
      rw [← h, norm_one] at this; exact lt_irrefl 1 this
    have hqn := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq n
    rw [QCalculus.deformedQExpTerm_def, QCalculus.deformedQExpTerm_def,
      QCalculus.deformedQExpTerm_def, hch, pow_add u (n.choose 2) n, mul_pow q z (n + 1),
      mul_pow u z n, TauCeti.qPochhammer_succ q q n, ← pow_succ' q n, pow_succ' z n]
    field_simp [hqn, h1q]
  rw [hterm, sub_self]

/-- Helper transferring iterated Chen--Liu derivatives between functions agreeing on a disk around
`0`. -/
theorem iterate_chenLiuDeriv_congr_ball {𝕜 : Type*} [NontriviallyNormedField 𝕜] {q : 𝕜}
    (hq : ‖q‖ ≤ 1) {r : ℝ} (hr : 0 < r) {f g : 𝕜 → 𝕜}
    (hfg : ∀ t : 𝕜, ‖t‖ < r → f t = g t) (n : ℕ) :
    ∀ t : 𝕜, ‖t‖ < r → (QCalculus.chenLiuDeriv q)^[n] f t = (QCalculus.chenLiuDeriv q)^[n] g t := by
  induction n with
  | zero => exact hfg
  | succ n ih =>
    intro t ht
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    by_cases ht0 : t = 0
    · subst ht0
      rw [QCalculus.chenLiuDeriv_zero, QCalculus.chenLiuDeriv_zero]
      have hev : (QCalculus.chenLiuDeriv q)^[n] f =ᶠ[nhds (0 : 𝕜)]
          (QCalculus.chenLiuDeriv q)^[n] g := by
        filter_upwards [Metric.ball_mem_nhds (0 : 𝕜) hr] with s hs
        rw [Metric.mem_ball, dist_zero_right] at hs
        exact ih s hs
      rw [hev.deriv_eq]
    · rw [QCalculus.chenLiuDeriv_of_ne_zero ht0, QCalculus.chenLiuDeriv_of_ne_zero ht0, ih t ht]
      have hqt : ‖q * t‖ < r := by
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg t) hq).trans_lt ht
      rw [ih (q * t) hqt]

/-- Positive disk radius covering `x` on which `t ↦ deformedQExp q u (a * t)` converges. -/
theorem deformedQExp_radius_pos_and_bound {𝕜 : Type*} [NormedField 𝕜] {u a x : 𝕜}
    (huax : ‖u‖ < 1 ∨ (‖u‖ ≤ 1 ∧ ‖a * x‖ < 1)) :
    ∃ r : ℝ, 0 < r ∧ ‖x‖ < r ∧ ∀ t : 𝕜, ‖t‖ < r → ‖u‖ < 1 ∨ (‖u‖ ≤ 1 ∧ ‖a * t‖ < 1) := by
  rcases huax with hu | ⟨hu, hax⟩
  · exact ⟨‖x‖ + 1, by positivity, by linarith, fun _ _ ↦ Or.inl hu⟩
  · by_cases ha : a = 0
    · subst ha
      refine ⟨‖x‖ + 1, by positivity, by linarith, fun t _ ↦ Or.inr ⟨hu, by simp⟩⟩
    · have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
      refine ⟨‖a‖⁻¹, inv_pos.mpr ha_pos, ?_, fun t ht ↦ Or.inr ⟨hu, ?_⟩⟩
      · rw [norm_mul] at hax
        calc ‖x‖ = ‖a‖⁻¹ * (‖a‖ * ‖x‖) := by field_simp [ha_pos.ne']
          _ < ‖a‖⁻¹ * 1 := by gcongr
          _ = ‖a‖⁻¹ := mul_one _
      · rw [norm_mul]
        calc ‖a‖ * ‖t‖ < ‖a‖ * ‖a‖⁻¹ := by gcongr
          _ = 1 := mul_inv_cancel₀ ha_pos.ne'

private lemma deformedQExp_hasSum_pow_on_ball {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q u a : 𝕜} (hq : ‖q‖ < 1) {r : ℝ}
    (hdom : ∀ t : 𝕜, ‖t‖ < r → ‖u‖ < 1 ∨ (‖u‖ ≤ 1 ∧ ‖a * t‖ < 1)) :
    (∀ t : 𝕜, ‖t‖ < r →
      Summable fun m : ℕ ↦ ‖u ^ (m.choose 2) * a ^ m / TauCeti.qPochhammer q q m‖ * ‖t‖ ^ m) ∧
    (∀ t : 𝕜, ‖t‖ < r → QCalculus.deformedQExp q u (a * t) =
      ∑' m : ℕ, (u ^ (m.choose 2) * a ^ m / TauCeti.qPochhammer q q m) * t ^ m) := by
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · refine (QCalculus.summable_norm_deformedQExpTerm hq (hdom t ht)).congr fun m ↦ ?_
    simp only [QCalculus.deformedQExpTerm_def, mul_pow, norm_mul, norm_div, norm_pow]; ring
  · rw [QCalculus.deformedQExp_eq_tsum]
    refine tsum_congr fun m ↦ ?_
    rw [QCalculus.deformedQExpTerm_def, mul_pow]; ring

/-- Iterated $q$-derivative of the deformed $q$-exponential (`cimart.tex:217`, `eqn_kder_basic`),
valid for every $x$ in the convergence domain including $x = 0$:
$D_q^k\{\mathrm{e}_q(a x, u)\} = a^k u^{\binom{k}{2}} \mathrm{e}_q(a u^k x, u)$. -/
theorem iterate_chenLiuDeriv_deformedQExp {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {q u a x : 𝕜} (hq : ‖q‖ < 1) (huax : ‖u‖ < 1 ∨ (‖u‖ ≤ 1 ∧ ‖a * x‖ < 1)) (k : ℕ) :
    (QCalculus.chenLiuDeriv q)^[k] (fun t ↦ QCalculus.deformedQExp q u (a * t)) x =
      a ^ k * u ^ (k.choose 2) * QCalculus.deformedQExp q u (a * u ^ k * x) := by
  obtain ⟨r, hr, hxr, hdom⟩ := deformedQExp_radius_pos_and_bound huax
  obtain ⟨hsum, hf⟩ := deformedQExp_hasSum_pow_on_ball hq hdom
  rw [(QCalculus.iterate_chenLiuDeriv_of_hasSum_pow hq.le hr hsum hf k).2 x hxr,
    QCalculus.deformedQExp_eq_tsum, ← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  have hqk := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq k
  have hqm := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq m
  have hqmk := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq (m + k)
  have hbin : QAnalogue.qBinom q (m + k) k * TauCeti.qPochhammer q q k =
      TauCeti.qPochhammer q q (m + k) / TauCeti.qPochhammer q q m := by
    have hm := QCalculus.qBinom_mul_qPochhammer_mul_qPochhammer q (Nat.le_add_left k m)
    rw [Nat.add_sub_cancel] at hm
    exact eq_div_of_mul_eq hqm (by linear_combination hm)
  rw [QCalculus.deformedQExpTerm_def, hbin, choose_two_add, pow_add u, pow_add u, pow_add a,
    mul_pow (a * u ^ k) x m, mul_pow a (u ^ k) m, ← pow_mul u k m, mul_comm k m]
  field_simp [hqk, hqm, hqmk]

/-- Iterated $q$-Leibniz formula for analytic power series on a disk around `0`. -/
theorem iterate_chenLiuDeriv_mul_of_hasSum_pow {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] {q : 𝕜} (hq : ‖q‖ ≤ 1) {c d : ℕ → 𝕜} {r : ℝ} (hr : 0 < r)
    (hc : ∀ t : 𝕜, ‖t‖ < r → Summable fun m : ℕ ↦ ‖c m‖ * ‖t‖ ^ m)
    (hd : ∀ t : 𝕜, ‖t‖ < r → Summable fun m : ℕ ↦ ‖d m‖ * ‖t‖ ^ m)
    {f g : 𝕜 → 𝕜} (hf : ∀ t : 𝕜, ‖t‖ < r → f t = ∑' m : ℕ, c m * t ^ m)
    (hg : ∀ t : 𝕜, ‖t‖ < r → g t = ∑' m : ℕ, d m * t ^ m) (n : ℕ) {x : 𝕜} (hx : ‖x‖ < r) :
    (QCalculus.chenLiuDeriv q)^[n] (fun t ↦ f t * g t) x =
      ∑ k ∈ Finset.range (n + 1),
        QAnalogue.qBinom q n k * (QCalculus.chenLiuDeriv q)^[k] f x *
          (QCalculus.chenLiuDeriv q)^[n - k] g (q ^ k * x) := by
  let e : ℕ → 𝕜 := fun m ↦ ∑ j ∈ Finset.range (m + 1), c j * d (m - j)
  have he_sum : ∀ t : 𝕜, ‖t‖ < r → Summable fun m : ℕ ↦ ‖e m‖ * ‖t‖ ^ m := fun t ht ↦ by
    have hct : Summable fun m : ℕ ↦ ‖‖c m * t ^ m‖‖ :=
      (hc t ht).congr fun m ↦ by simp only [norm_norm, norm_mul, norm_pow]
    have hdt : Summable fun m : ℕ ↦ ‖‖d m * t ^ m‖‖ :=
      (hd t ht).congr fun m ↦ by simp only [norm_norm, norm_mul, norm_pow]
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_)
      (hasSum_sum_range_mul_of_summable_norm hct hdt).summable
    refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)).trans_eq ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp only [norm_mul, norm_pow]
    rw [mul_mul_mul_comm, ← pow_add ‖t‖ j (m - j), Nat.add_sub_of_le hjm]
  have hfg : ∀ t : 𝕜, ‖t‖ < r → f t * g t = ∑' m : ℕ, e m * t ^ m := fun t ht ↦ by
    have hct : Summable fun m : ℕ ↦ ‖c m * t ^ m‖ :=
      (hc t ht).congr fun m ↦ by rw [norm_mul, norm_pow]
    have hdt : Summable fun m : ℕ ↦ ‖d m * t ^ m‖ :=
      (hd t ht).congr fun m ↦ by rw [norm_mul, norm_pow]
    have hcauchy := hasSum_sum_range_mul_of_summable_norm hct hdt
    rw [← hf t ht, ← hg t ht] at hcauchy
    rw [← hcauchy.tsum_eq]
    refine tsum_congr fun m ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [mul_mul_mul_comm, ← pow_add t j (m - j), Nat.add_sub_of_le hjm]
  let F : PowerSeries 𝕜 := PowerSeries.mk c
  let G : PowerSeries 𝕜 := PowerSeries.mk d
  have hLHS := (QCalculus.iterate_chenLiuDeriv_of_hasSum_pow hq hr he_sum hfg n).2 x hx
  have hRHS : ∀ k ∈ Finset.range (n + 1),
      Summable (fun m : ℕ ↦ (QAnalogue.qBinom q n k * PowerSeries.coeff m
        (((QCalculus.chenLiuSeriesDeriv q)^[k] F) *
          PowerSeries.rescale (q ^ k) ((QCalculus.chenLiuSeriesDeriv q)^[n - k] G))) * x ^ m) ∧
      QAnalogue.qBinom q n k * (QCalculus.chenLiuDeriv q)^[k] f x *
          (QCalculus.chenLiuDeriv q)^[n - k] g (q ^ k * x) =
        ∑' m : ℕ, (QAnalogue.qBinom q n k * PowerSeries.coeff m
          (((QCalculus.chenLiuSeriesDeriv q)^[k] F) *
            PowerSeries.rescale (q ^ k) ((QCalculus.chenLiuSeriesDeriv q)^[n - k] G))) *
            x ^ m := by
    intro k _
    have hfk := QCalculus.iterate_chenLiuDeriv_of_hasSum_pow hq hr hc hf k
    have hgk := QCalculus.iterate_chenLiuDeriv_of_hasSum_pow hq hr hd hg (n - k)
    have hqx : ‖q ^ k * x‖ < r := by
      rw [norm_mul, norm_pow]
      exact (mul_le_of_le_one_left (norm_nonneg x) (pow_le_one₀ (norm_nonneg q) hq)).trans_lt hx
    have hsA : Summable fun i : ℕ ↦
        ‖(QAnalogue.qBinom q (i + k) k * TauCeti.qPochhammer q q k * c (i + k)) * x ^ i‖ :=
      (hfk.1 x hx).congr fun i ↦ by simp only [norm_mul, norm_pow]
    have hsB : Summable fun j : ℕ ↦
        ‖(QAnalogue.qBinom q (j + (n - k)) (n - k) * TauCeti.qPochhammer q q (n - k) *
          d (j + (n - k)) * (q ^ k) ^ j) * x ^ j‖ :=
      (hgk.1 (q ^ k * x) hqx).congr fun j ↦ by simp only [norm_mul, norm_pow, mul_pow, mul_assoc]
    have hcauchy := hasSum_sum_range_mul_of_summable_norm hsA hsB
    have hcoeff_eq : ∀ m : ℕ,
        (∑ j ∈ Finset.range (m + 1),
          (QAnalogue.qBinom q (j + k) k * TauCeti.qPochhammer q q k * c (j + k)) * x ^ j *
          ((QAnalogue.qBinom q ((m - j) + (n - k)) (n - k) * TauCeti.qPochhammer q q (n - k) *
            d ((m - j) + (n - k)) * (q ^ k) ^ (m - j)) * x ^ (m - j))) =
          PowerSeries.coeff m (((QCalculus.chenLiuSeriesDeriv q)^[k] F) *
            PowerSeries.rescale (q ^ k) ((QCalculus.chenLiuSeriesDeriv q)^[n - k] G)) *
            x ^ m := fun m ↦ by
      rw [PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ PowerSeries.coeff i
          ((QCalculus.chenLiuSeriesDeriv q)^[k] F) *
          PowerSeries.coeff j (PowerSeries.rescale (q ^ k)
            ((QCalculus.chenLiuSeriesDeriv q)^[n - k] G))), Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [QCalculus.coeff_iterate_chenLiuSeriesDeriv, PowerSeries.coeff_rescale,
        QCalculus.coeff_iterate_chenLiuSeriesDeriv, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
      have hxm : x ^ j * x ^ (m - j) = x ^ m := by rw [← pow_add, Nat.add_sub_of_le hjm]
      calc _ = (QAnalogue.qBinom q (j + k) k * TauCeti.qPochhammer q q k * c (j + k)) *
            ((q ^ k) ^ (m - j) * (QAnalogue.qBinom q (m - j + (n - k)) (n - k) *
              TauCeti.qPochhammer q q (n - k) * d (m - j + (n - k)))) *
            (x ^ j * x ^ (m - j)) := by ring
        _ = _ := by rw [hxm]
    have hsm : (QCalculus.chenLiuDeriv q)^[k] f x *
        (QCalculus.chenLiuDeriv q)^[n - k] g (q ^ k * x) =
        ∑' m : ℕ, PowerSeries.coeff m (((QCalculus.chenLiuSeriesDeriv q)^[k] F) *
          PowerSeries.rescale (q ^ k) ((QCalculus.chenLiuSeriesDeriv q)^[n - k] G)) *
            x ^ m := by
      rw [hfk.2 x hx, hgk.2 (q ^ k * x) hqx]
      have hcongr : (∑' m : ℕ, (QAnalogue.qBinom q (m + (n - k)) (n - k) *
          TauCeti.qPochhammer q q (n - k) * d (m + (n - k)) * (q ^ k) ^ m) * x ^ m) =
          ∑' m : ℕ, (QAnalogue.qBinom q (m + (n - k)) (n - k) * TauCeti.qPochhammer q q (n - k) *
            d (m + (n - k))) * (q ^ k * x) ^ m := tsum_congr fun m ↦ by rw [mul_pow]; ring
      rw [← hcongr, ← hcauchy.tsum_eq]
      exact tsum_congr hcoeff_eq
    refine ⟨by simpa only [mul_assoc] using (hcauchy.summable.congr hcoeff_eq).mul_left _, ?_⟩
    rw [mul_assoc, hsm, ← tsum_mul_left]
    exact tsum_congr fun m ↦ by ring
  rw [hLHS, Finset.sum_congr rfl fun k hk ↦ (hRHS k hk).2,
    ← Summable.tsum_finsetSum (fun k hk ↦ (hRHS k hk).1)]
  refine tsum_congr fun m ↦ ?_
  rw [← Finset.sum_mul]
  congr 1
  have hfg_mul : F * G = PowerSeries.mk e := by
    ext j
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mk,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i l ↦ PowerSeries.coeff i F *
        PowerSeries.coeff l G)]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [F, G]
  have hser := congrArg (PowerSeries.coeff m) (QCalculus.iterate_chenLiuSeriesDeriv_mul q n F G)
  rw [hfg_mul, QCalculus.coeff_iterate_chenLiuSeriesDeriv, PowerSeries.coeff_mk] at hser
  simpa only [map_sum, PowerSeries.coeff_smul, smul_eq_mul] using hser

/-- Iterated $q$-Leibniz formula for products of deformed $q$-exponentials (`cimart.tex:220-225`,
`eqn_lei_prod_exp`), valid for every $x$ in the convergence domain including $x = 0$:
$D_q^n\{\mathrm{e}_q(a x, u)\mathrm{e}_q(b x, v)\} =
\sum_{k=0}^n \binom{n}{k}_q u^{\binom{k}{2}} v^{\binom{n-k}{2}} a^k b^{n-k}
\mathrm{e}_q(a u^k x, u)\mathrm{e}_q(b q^k v^{n-k} x, v)$. -/
theorem iterate_chenLiuDeriv_mul_deformedQExp {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] {q u v a b x : 𝕜} (hq : ‖q‖ < 1)
    (huax : ‖u‖ < 1 ∨ (‖u‖ ≤ 1 ∧ ‖a * x‖ < 1))
    (hvbx : ‖v‖ < 1 ∨ (‖v‖ ≤ 1 ∧ ‖b * x‖ < 1)) (n : ℕ) :
    (QCalculus.chenLiuDeriv q)^[n]
        (fun t ↦ QCalculus.deformedQExp q u (a * t) * QCalculus.deformedQExp q v (b * t)) x =
      ∑ k ∈ Finset.range (n + 1),
        QAnalogue.qBinom q n k * u ^ (k.choose 2) * v ^ ((n - k).choose 2) * a ^ k * b ^ (n - k) *
          QCalculus.deformedQExp q u (a * u ^ k * x) *
          QCalculus.deformedQExp q v (b * q ^ k * v ^ (n - k) * x) := by
  obtain ⟨r₁, hr₁, hxr₁, hdom₁⟩ := deformedQExp_radius_pos_and_bound huax
  obtain ⟨r₂, hr₂, hxr₂, hdom₂⟩ := deformedQExp_radius_pos_and_bound hvbx
  obtain ⟨hsum₁, hf⟩ :=
    deformedQExp_hasSum_pow_on_ball hq (fun t ht ↦ hdom₁ t (ht.trans_le (min_le_left _ _)))
  obtain ⟨hsum₂, hg⟩ :=
    deformedQExp_hasSum_pow_on_ball hq (fun t ht ↦ hdom₂ t (ht.trans_le (min_le_right _ _)))
  rw [iterate_chenLiuDeriv_mul_of_hasSum_pow hq.le (lt_min hr₁ hr₂) hsum₁ hsum₂ hf hg n
    (lt_min hxr₁ hxr₂)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hqx_dom : ‖v‖ < 1 ∨ (‖v‖ ≤ 1 ∧ ‖b * (q ^ k * x)‖ < 1) := hdom₂ (q ^ k * x) <| by
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_left (norm_nonneg x) (pow_le_one₀ (norm_nonneg q) hq.le)).trans_lt hxr₂
  rw [iterate_chenLiuDeriv_deformedQExp hq huax k,
    iterate_chenLiuDeriv_deformedQExp hq hqx_dom (n - k),
    show b * v ^ (n - k) * (q ^ k * x) = b * q ^ k * v ^ (n - k) * x by ring]
  ring

private lemma qPochhammerInf_pos_half' (c : ℝ) (hc : ‖c‖ < 1) :
    0 < TauCeti.qPochhammerInf c (1 / 2) := by
  have hq : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  have hne := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hc
  have hge : 0 ≤ TauCeti.qPochhammerInf c (1 / 2) :=
    ge_of_tendsto (TauCeti.tendsto_qPochhammer hq c) <|
      Filter.Eventually.of_forall fun m ↦ Finset.prod_nonneg fun k _ ↦ sub_nonneg.mpr <| by
        have hk : ‖c * (1 / 2 : ℝ) ^ k‖ ≤ ‖c‖ := by
          rw [norm_mul, norm_pow]
          exact mul_le_of_le_one_right (norm_nonneg c) (pow_le_one₀ (by positivity) hq.le)
        exact (le_abs_self _).trans (hk.trans hc.le)
  exact lt_of_le_of_ne hge hne.symm

/-- Disproof of `cimart.tex:228` (`eqn_iden6`, missing $(-1)^n$): at $n = 1$, $a = 1$, $b = 0$,
$q = 1 / 2$, $x = 1 / 2$, the left-hand side is strictly negative while the literal right-hand side
is strictly positive. -/
theorem iterate_chenLiuDeriv_qPochhammerInf_mul_cimart_false :
    QCalculus.chenLiuDeriv (1 / 2 : ℝ)
        (fun t ↦ TauCeti.qPochhammerInf (1 * t) (1 / 2) *
          TauCeti.qPochhammerInf (0 * t) (1 / 2)) (1 / 2) < 0 ∧
      0 < (1 / 2 : ℝ) ^ (Nat.choose 1 2) *
        (TauCeti.qPochhammerInf (1 * (1 / 2)) (1 / 2) *
          TauCeti.qPochhammerInf (0 * (1 / 2) ^ 1 * (1 / 2)) (1 / 2)) *
        ∑ k ∈ Finset.range 2, QAnalogue.qBinom (1 / 2 : ℝ) 1 k *
          ((1 / 2 : ℝ) ^ (k * (1 - k)))⁻¹ *
          ((1 : ℝ) ^ k * (0 : ℝ) ^ (1 - k) / TauCeti.qPochhammer (1 * (1 / 2)) (1 / 2) k) := by
  have hq : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  have h14_pos := qPochhammerInf_pos_half' (1 / 4) (by norm_num)
  have h12_pos := qPochhammerInf_pos_half' (1 / 2) (by norm_num)
  have hfun : (fun t : ℝ ↦ TauCeti.qPochhammerInf (1 * t) (1 / 2) *
      TauCeti.qPochhammerInf (0 * t) (1 / 2)) = fun t ↦ TauCeti.qPochhammerInf (1 * t) (1 / 2) := by
    ext t; simp
  have hLHS : QCalculus.chenLiuDeriv (1 / 2 : ℝ)
      (fun t ↦ TauCeti.qPochhammerInf (1 * t) (1 / 2) *
        TauCeti.qPochhammerInf (0 * t) (1 / 2)) (1 / 2) =
      -TauCeti.qPochhammerInf (1 / 4 : ℝ) (1 / 2) := by
    rw [hfun, QCalculus.chenLiuDeriv_qPochhammerInf hq 1 (1 / 2)]
    norm_num
  have hRHS : (1 / 2 : ℝ) ^ (Nat.choose 1 2) *
      (TauCeti.qPochhammerInf (1 * (1 / 2)) (1 / 2) *
        TauCeti.qPochhammerInf (0 * (1 / 2) ^ 1 * (1 / 2)) (1 / 2)) *
      ∑ k ∈ Finset.range 2, QAnalogue.qBinom (1 / 2 : ℝ) 1 k * ((1 / 2 : ℝ) ^ (k * (1 - k)))⁻¹ *
        ((1 : ℝ) ^ k * (0 : ℝ) ^ (1 - k) / TauCeti.qPochhammer (1 * (1 / 2)) (1 / 2) k) =
      2 * TauCeti.qPochhammerInf (1 / 2 : ℝ) (1 / 2) := by
    simp [Finset.sum_range_succ, TauCeti.qPochhammer_one]
    ring
  rw [hLHS, hRHS]
  exact ⟨by linarith, by linarith⟩

/-- Repaired infinite-product Leibniz identity (`cimart.tex:228`, `eqn_iden6`) with the $(-1)^n$
sign factor restored:
$D_q^n\{(a x, b x; q)_\infty\} = (-1)^n q^{\binom{n}{2}} (a x, b q^n x; q)_\infty
\sum_{k=0}^n \binom{n}{k}_q q^{k(k-n)} \frac{a^k b^{n-k}}{(a x; q)_k}$. -/
theorem iterate_chenLiuDeriv_qPochhammerInf_mul {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] (a b : 𝕜) {q x : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (n : ℕ)
    (hax : TauCeti.qPochhammer (a * x) q n ≠ 0) :
    (QCalculus.chenLiuDeriv q)^[n]
        (fun t ↦ TauCeti.qPochhammerInf (a * t) q * TauCeti.qPochhammerInf (b * t) q) x =
      (-1 : 𝕜) ^ n * q ^ (n.choose 2) *
        (TauCeti.qPochhammerInf (a * x) q * TauCeti.qPochhammerInf (b * q ^ n * x) q) *
        ∑ k ∈ Finset.range (n + 1),
          QAnalogue.qBinom q n k * (q ^ (k * (n - k)))⁻¹ *
            (a ^ k * b ^ (n - k) / TauCeti.qPochhammer (a * x) q k) := by
  have hcongr : (fun t ↦ TauCeti.qPochhammerInf (a * t) q * TauCeti.qPochhammerInf (b * t) q) =
      fun t ↦ QCalculus.deformedQExp q q ((-a) * t) * QCalculus.deformedQExp q q ((-b) * t) := by
    ext t
    rw [show (-a) * t = -(a * t) by ring, show (-b) * t = -(b * t) by ring,
      QCalculus.deformedQExp_self_mid hq, QCalculus.deformedQExp_self_mid hq]
  rw [hcongr, iterate_chenLiuDeriv_mul_deformedQExp hq (Or.inl hq) (Or.inl hq) n, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hax_k : TauCeti.qPochhammer (a * x) q k ≠ 0 := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hkn
    rw [hm, TauCeti.qPochhammer_add] at hax
    exact left_ne_zero_of_mul hax
  have hinf := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq (a * x) k
  rw [show (-a) * q ^ k * x = -(a * x * q ^ k) by ring,
    show (-b) * q ^ k * q ^ (n - k) * x = -(b * q ^ n * x) by
      rw [mul_assoc (-b) (q ^ k), ← pow_add, Nat.add_sub_of_le hkn]; ring,
    QCalculus.deformedQExp_self_mid hq, QCalculus.deformedQExp_self_mid hq]
  have hneg : (-a) ^ k * (-b) ^ (n - k) = (-1 : 𝕜) ^ n * a ^ k * b ^ (n - k) := by
    rw [neg_eq_neg_one_mul a, neg_eq_neg_one_mul b, mul_pow, mul_pow]
    calc ((-1 : 𝕜) ^ k * a ^ k) * ((-1 : 𝕜) ^ (n - k) * b ^ (n - k))
        = ((-1 : 𝕜) ^ k * (-1 : 𝕜) ^ (n - k)) * a ^ k * b ^ (n - k) := by ring
      _ = _ := by rw [← pow_add, Nat.add_sub_of_le hkn]
  have hch : k.choose 2 + (n - k).choose 2 + k * (n - k) = n.choose 2 := by
    have := choose_two_add k (n - k)
    rw [Nat.add_sub_of_le hkn] at this; omega
  have hqpow : q ^ (k.choose 2) * q ^ ((n - k).choose 2) =
      q ^ (n.choose 2) * (q ^ (k * (n - k)))⁻¹ := by
    rw [← pow_add, ← hch, pow_add q _ (k * (n - k)), mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ hq0), mul_one]
  calc
    QAnalogue.qBinom q n k * q ^ (k.choose 2) * q ^ ((n - k).choose 2) * (-a) ^ k *
        (-b) ^ (n - k) * TauCeti.qPochhammerInf (a * x * q ^ k) q *
        TauCeti.qPochhammerInf (b * q ^ n * x) q
        = QAnalogue.qBinom q n k * (q ^ (k.choose 2) * q ^ ((n - k).choose 2)) *
            ((-a) ^ k * (-b) ^ (n - k)) * TauCeti.qPochhammerInf (a * x * q ^ k) q *
            TauCeti.qPochhammerInf (b * q ^ n * x) q := by ring
    _ = QAnalogue.qBinom q n k * (q ^ (n.choose 2) * (q ^ (k * (n - k)))⁻¹) *
          ((-1 : 𝕜) ^ n * a ^ k * b ^ (n - k)) * TauCeti.qPochhammerInf (a * x * q ^ k) q *
          TauCeti.qPochhammerInf (b * q ^ n * x) q := by rw [hqpow, hneg]
    _ = _ := by rw [hinf]; field_simp [hax_k]

private lemma deformedQExp_one_ball {𝕜 : Type*} [NormedField 𝕜] {a x : 𝕜} (hax : ‖a * x‖ < 1) :
    ∃ r : ℝ, 0 < r ∧ ‖x‖ < r ∧ ∀ t : 𝕜, ‖t‖ < r → ‖a * t‖ < 1 := by
  obtain ⟨r, hr, hxr, hdom⟩ :=
    deformedQExp_radius_pos_and_bound (u := (1 : 𝕜)) (Or.inr ⟨norm_one.le, hax⟩)
  exact ⟨r, hr, hxr, fun t ht ↦ by rcases hdom t ht with h | ⟨_, h⟩ <;> [norm_num at h; exact h]⟩

private lemma inv_qPochhammerInf_mul_qPow_eq {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q b x : 𝕜} (hq : ‖q‖ < 1) (hbx : ‖b * x‖ < 1) (k : ℕ) :
    ‖b * q ^ k * x‖ < 1 ∧
      (TauCeti.qPochhammerInf (b * q ^ k * x) q)⁻¹ =
        TauCeti.qPochhammer (b * x) q k / TauCeti.qPochhammerInf (b * x) q := by
  have hbqk : ‖b * q ^ k * x‖ < 1 := by
    rw [mul_assoc b, mul_comm (q ^ k) x, ← mul_assoc b, norm_mul, norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg q) hq.le)).trans_lt hbx
  have hbx_ne := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hbx
  have hbqk_ne := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hbqk
  refine ⟨hbqk, eq_div_of_mul_eq hbx_ne ?_⟩
  rw [show b * q ^ k * x = b * x * q ^ k by ring,
    TauCeti.qPochhammerInf_eq_qPochhammer_mul hq (b * x) k, mul_comm, mul_inv_cancel_right₀]
  simpa only [show b * q ^ k * x = b * x * q ^ k by ring] using hbqk_ne

/-- Iterated $q$-derivative of $(-a x; q)_\infty / (b x; q)_\infty$ (`cimart.tex:232`, `eqn_iden7`):
$D_q^n\bigl\{\frac{(-a x; q)_\infty}{(b x; q)_\infty}\bigr\} =
\frac{(-a x; q)_\infty}{(b x; q)_\infty} \sum_{k=0}^n \binom{n}{k}_q q^{\binom{k}{2}} a^k b^{n-k}
\frac{(b x; q)_k}{(-a x; q)_k}$. -/
theorem iterate_chenLiuDeriv_qPochhammerInf_div {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] (a b : 𝕜) {q x : 𝕜} (hq : ‖q‖ < 1) (hbx : ‖b * x‖ < 1) (n : ℕ)
    (hax : ∀ k < n, -a * x * q ^ k ≠ 1) :
    (QCalculus.chenLiuDeriv q)^[n]
        (fun t ↦ TauCeti.qPochhammerInf (-a * t) q / TauCeti.qPochhammerInf (b * t) q) x =
      (TauCeti.qPochhammerInf (-a * x) q / TauCeti.qPochhammerInf (b * x) q) *
        ∑ k ∈ Finset.range (n + 1),
          QAnalogue.qBinom q n k * q ^ (k.choose 2) * a ^ k * b ^ (n - k) *
            (TauCeti.qPochhammer (b * x) q k / TauCeti.qPochhammer (-a * x) q k) := by
  obtain ⟨r, hr, hxr, hdom⟩ := deformedQExp_one_ball hbx
  have hcongr : ∀ t : 𝕜, ‖t‖ < r →
      TauCeti.qPochhammerInf (-a * t) q / TauCeti.qPochhammerInf (b * t) q =
        QCalculus.deformedQExp q q (a * t) * QCalculus.deformedQExp q 1 (b * t) := fun t ht ↦ by
    rw [show a * t = -(-a * t) by ring, QCalculus.deformedQExp_self_mid hq,
      QCalculus.deformedQExp_one_mid hq (hdom t ht), div_eq_mul_inv]
  rw [iterate_chenLiuDeriv_congr_ball hq.le hr hcongr n x hxr,
    iterate_chenLiuDeriv_mul_deformedQExp hq (Or.inl hq) (Or.inr ⟨norm_one.le, hbx⟩) n,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hax_k : TauCeti.qPochhammer (-a * x) q k ≠ 0 :=
    TauCeti.qPochhammer_ne_zero_iff.mpr fun j hj ↦ hax j (lt_of_lt_of_le hj hkn)
  obtain ⟨hbqk, hinf_b⟩ := inv_qPochhammerInf_mul_qPow_eq hq hbx k
  have hinf_a : TauCeti.qPochhammerInf (-a * x * q ^ k) q =
      TauCeti.qPochhammerInf (-a * x) q / TauCeti.qPochhammer (-a * x) q k :=
    eq_div_of_mul_eq hax_k (by rw [mul_comm, ← TauCeti.qPochhammerInf_eq_qPochhammer_mul hq])
  simp only [one_pow, mul_one]
  rw [show a * q ^ k * x = -(-a * x * q ^ k) by ring, QCalculus.deformedQExp_self_mid hq,
    QCalculus.deformedQExp_one_mid hq hbqk, hinf_a, hinf_b]
  ring

/-- Iterated $q$-derivative of $((a x; q)_\infty (b x; q)_\infty)^{-1}$ (`cimart.tex:236`,
`eqn_iden8`):
$D_q^n\bigl\{\frac{1}{(a x, b x; q)_\infty}\bigr\} =
\frac{1}{(a x, b x; q)_\infty} \sum_{k=0}^n \binom{n}{k}_q a^k b^{n-k} (b x; q)_k$. -/
theorem iterate_chenLiuDeriv_inv_qPochhammerInf_mul {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] (a b : 𝕜) {q x : 𝕜} (hq : ‖q‖ < 1) (hax : ‖a * x‖ < 1) (hbx : ‖b * x‖ < 1)
    (n : ℕ) :
    (QCalculus.chenLiuDeriv q)^[n]
        (fun t ↦ (TauCeti.qPochhammerInf (a * t) q * TauCeti.qPochhammerInf (b * t) q)⁻¹) x =
      (TauCeti.qPochhammerInf (a * x) q * TauCeti.qPochhammerInf (b * x) q)⁻¹ *
        ∑ k ∈ Finset.range (n + 1),
          QAnalogue.qBinom q n k * a ^ k * b ^ (n - k) * TauCeti.qPochhammer (b * x) q k := by
  obtain ⟨r₁, hr₁, hxr₁, hdom₁⟩ := deformedQExp_one_ball hax
  obtain ⟨r₂, hr₂, hxr₂, hdom₂⟩ := deformedQExp_one_ball hbx
  have hcongr : ∀ t : 𝕜, ‖t‖ < min r₁ r₂ →
      (TauCeti.qPochhammerInf (a * t) q * TauCeti.qPochhammerInf (b * t) q)⁻¹ =
        QCalculus.deformedQExp q 1 (a * t) * QCalculus.deformedQExp q 1 (b * t) := fun t ht ↦ by
    rw [QCalculus.deformedQExp_one_mid hq (hdom₁ t (ht.trans_le (min_le_left _ _))),
      QCalculus.deformedQExp_one_mid hq (hdom₂ t (ht.trans_le (min_le_right _ _))), mul_inv]
  rw [iterate_chenLiuDeriv_congr_ball hq.le (lt_min hr₁ hr₂) hcongr n x (lt_min hxr₁ hxr₂),
    iterate_chenLiuDeriv_mul_deformedQExp hq (Or.inr ⟨norm_one.le, hax⟩)
      (Or.inr ⟨norm_one.le, hbx⟩) n, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  obtain ⟨hbqk, hinf_b⟩ := inv_qPochhammerInf_mul_qPow_eq hq hbx k
  simp only [one_pow, mul_one]
  rw [QCalculus.deformedQExp_one_mid hq hax, QCalculus.deformedQExp_one_mid hq hbqk,
    hinf_b, mul_inv]
  ring

end Section2

end Papers.arxiv_2409_06878
