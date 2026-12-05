module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Sowa, J. Fransson, "Nonlocal coherent
   states in an infinite array of boson sites", arXiv:2412.05991 (v1),
   https://arxiv.org/abs/2412.05991. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_05991.PrimeZetaSeries

import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

/-!
# Euler-Exponential Prime Series, Fröberg's Series, and Tail Nonvanishing

This module formalizes multiplicative factorial Euler-exponential identities, fixed-sector Poisson
series, normalization and reproducing-kernel Dirichlet series, Fröberg's geometric-prime Dirichlet
series $(1 - P_1(s))^{-1} = \sum_{k \ge 1} (\Omega(k)! / x_k^2) k^{-s}$, and half-plane
nonvanishing $P_1(s) \ne 0$ for $\mathrm{Re}(s) \ge 2$ under standard Lean axioms
(`arXiv:2412.05991v1`, Subsections 2.1, 2.4, 4.1, and 6.2).

## Main declarations

- `Papers.arxiv_2412_05991.eulerCoeffComplex`, `Papers.arxiv_2412_05991.eulerCoeffReal`:
  multiplicative factorial Euler coefficients, exponential identities `tsum_eulerCoeffComplex` and
  `tsum_eulerCoeffReal`, and fixed-sector identities `tsum_sector_eulerCoeffComplex` and
  `tsum_sector_eulerCoeffReal`.
- `Papers.arxiv_2412_05991.tsum_pnat_rpow_neg_div_pnatFactSq`,
  `Papers.arxiv_2412_05991.tsum_sector_pnat_rpow_neg_div_pnatFactSq`,
  `Papers.arxiv_2412_05991.tsum_pnat_cpow_neg_div_pnatFactSq`,
  `Papers.arxiv_2412_05991.tsum_weighted_rpow_neg_div_pnatFactSq`,
  `Papers.arxiv_2412_05991.tsum_weighted_cpow_neg_div_pnatFactSq`: normalization, Poisson sector,
  and overlap Dirichlet series.
- `Papers.arxiv_2412_05991.tsum_froebergSeries_of_primeZeta_lt_one`,
  `Papers.arxiv_2412_05991.tsum_froebergSeries_of_re_ge_two`: Fröberg's Dirichlet series.
- `Papers.arxiv_2412_05991.norm_two_cpow_neg_gt_primeZeta_tail`,
  `Papers.arxiv_2412_05991.complexPrimeZeta_ne_zero_of_re_ge`: tail domination and zero-free
  half-plane $\mathrm{Re}(s) \ge 2$ for `Complex.primeZeta`.

## Source correspondence

Corresponds to `arXiv:2412.05991v1`, Subsections 2.1 (`\label{the_N}`, and
Fröberg's series remark), 2.4, 4.1, and 6.2.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped ComplexConjugate ENNReal NNReal Topology
open Filter Finset

namespace Papers.arxiv_2412_05991

private abbrev mkPrime (p : ℕ) (hp : p.Prime) : Nat.Primes := ⟨p, hp⟩

/-! ### Multiplicative factorial Euler-exponential identities -/

/-- Complex multiplicative factorial Euler coefficient
$\prod_{p \mid k} \frac{h(p)^{a_p(k)}}{a_p(k)!}$ for $k \in \mathbb{N}_+$. -/
def eulerCoeffComplex (h : Nat.Primes → ℂ) (k : ℕ+) : ℂ :=
  ∏ p ∈ primeFactorFinset k, (h p ^ primeExp p k / ((primeExp p k).factorial : ℂ))

theorem eulerCoeffComplex_def (h : Nat.Primes → ℂ) (k : ℕ+) :
    eulerCoeffComplex h k =
      ∏ p ∈ primeFactorFinset k, (h p ^ primeExp p k / ((primeExp p k).factorial : ℂ)) := by rfl

/-- Real multiplicative factorial Euler coefficient
$\prod_{p \mid k} \frac{g(p)^{a_p(k)}}{a_p(k)!}$ for $k \in \mathbb{N}_+$. -/
def eulerCoeffReal (g : Nat.Primes → ℝ) (k : ℕ+) : ℝ :=
  ∏ p ∈ primeFactorFinset k, (g p ^ primeExp p k / ((primeExp p k).factorial : ℝ))

theorem eulerCoeffReal_def (g : Nat.Primes → ℝ) (k : ℕ+) :
    eulerCoeffReal g k =
      ∏ p ∈ primeFactorFinset k, (g p ^ primeExp p k / ((primeExp p k).factorial : ℝ)) := by rfl

/-- Coercion from `ℝ` to `ℂ` commutes with multiplicative factorial Euler coefficients. -/
theorem eulerCoeffComplex_ofReal (g : Nat.Primes → ℝ) (k : ℕ+) :
    eulerCoeffComplex (fun p ↦ (g p : ℂ)) k = (eulerCoeffReal g k : ℂ) := by
  rw [eulerCoeffComplex_def, eulerCoeffReal_def, Complex.ofReal_prod]
  exact Finset.prod_congr rfl fun p _ ↦ by simp

/-- Quotient representation $\mathrm{eulerCoeffComplex}(h, k) = (\prod_{p \mid k} h(p)^{a_p(k)}) /
x_k^2$. -/
theorem eulerCoeffComplex_eq_div (h : Nat.Primes → ℂ) (k : ℕ+) :
    eulerCoeffComplex h k = pnatPrimeProd h k / (pnatFactSq k : ℂ) := by
  rw [eulerCoeffComplex_def, pnatPrimeProd_def, pnatFactSq_def, Nat.cast_prod,
    ← Finset.prod_div_distrib]

/-- Real quotient representation $\mathrm{eulerCoeffReal}(g, k) =
(\prod_{p \mid k} g(p)^{a_p(k)}) / x_k^2$. -/
theorem eulerCoeffReal_eq_div (g : Nat.Primes → ℝ) (k : ℕ+) :
    eulerCoeffReal g k = pnatRealPrimeProd g k / (pnatFactSq k : ℝ) := by
  rw [eulerCoeffReal_def, pnatRealPrimeProd_def, pnatFactSq_def, Nat.cast_prod,
    ← Finset.prod_div_distrib]

@[simp, grind =] theorem eulerCoeffComplex_one (h : Nat.Primes → ℂ) :
    eulerCoeffComplex h 1 = 1 := by
  rw [eulerCoeffComplex_eq_div, pnatPrimeProd_one, pnatFactSq_one, Nat.cast_one, div_one]

private lemma pnatPrimeProd_pow (w : Nat.Primes → ℂ) (k : ℕ+) (e : ℕ) :
    pnatPrimeProd w (k ^ e) = pnatPrimeProd w k ^ e := by
  induction e with
  | zero => simp
  | succ e ih => rw [pow_succ, pnatPrimeProd_mul, ih, pow_succ]

/-- Evaluation of `eulerCoeffComplex` on prime powers: $h(p)^e / e!$. -/
theorem eulerCoeffComplex_prime_pow (h : Nat.Primes → ℂ) (p : Nat.Primes) (e : ℕ) :
    eulerCoeffComplex h ((p : ℕ+) ^ e) = h p ^ e / (e.factorial : ℂ) := by
  rw [eulerCoeffComplex_eq_div, pnatFactSq_prime_pow, pnatPrimeProd_pow, pnatPrimeProd_prime]

/-- Coprime multiplicativity of `eulerCoeffComplex`. -/
theorem eulerCoeffComplex_mul_of_coprime (h : Nat.Primes → ℂ) {m n : ℕ+}
    (hmn : Nat.Coprime m n) :
    eulerCoeffComplex h (m * n) = eulerCoeffComplex h m * eulerCoeffComplex h n := by
  rw [eulerCoeffComplex_eq_div, eulerCoeffComplex_eq_div, eulerCoeffComplex_eq_div,
    pnatPrimeProd_mul, pnatFactSq_mul_of_coprime hmn, Nat.cast_mul, div_mul_div_comm]

/-- Homogeneous scaling $\mathrm{eulerCoeffComplex}(z h, k) = z^{\Omega(k)}
\mathrm{eulerCoeffComplex}(h, k)$. -/
theorem eulerCoeffComplex_smul (h : Nat.Primes → ℂ) (z : ℂ) (k : ℕ+) :
    eulerCoeffComplex (fun p ↦ z * h p) k = z ^ primeOmega k * eulerCoeffComplex h k := by
  rw [eulerCoeffComplex_eq_div, eulerCoeffComplex_eq_div, pnatPrimeProd_mul_weights,
    mul_div_assoc, pnatPrimeProd_def, Finset.prod_pow_eq_pow_sum, primeOmega_eq_sum_primeExp]

private def eulerExt (h : Nat.Primes → ℂ) (n : ℕ) : ℂ :=
  if hn : n = 0 then 0 else eulerCoeffComplex h ⟨n, Nat.pos_of_ne_zero hn⟩

private lemma eulerExt_zero (h : Nat.Primes → ℂ) : eulerExt h 0 = 0 := dite_eq_left rfl

private lemma eulerExt_one (h : Nat.Primes → ℂ) : eulerExt h 1 = 1 := by
  rw [eulerExt, dite_eq_right one_ne_zero]; exact eulerCoeffComplex_one h

private lemma eulerExt_pnat (h : Nat.Primes → ℂ) (k : ℕ+) :
    eulerExt h k = eulerCoeffComplex h k := by rw [eulerExt, dite_eq_right k.ne_zero]; rfl

private lemma eulerExt_mul_of_coprime (h : Nat.Primes → ℂ) {m n : ℕ} (hmn : Nat.Coprime m n) :
    eulerExt h (m * n) = eulerExt h m * eulerExt h n := by
  rcases eq_or_ne m 0 with rfl | hm; · simp [eulerExt_zero]
  rcases eq_or_ne n 0 with rfl | hn; · simp [eulerExt_zero]
  let mp : ℕ+ := ⟨m, Nat.pos_of_ne_zero hm⟩; let np : ℕ+ := ⟨n, Nat.pos_of_ne_zero hn⟩
  change eulerExt h (mp * np : ℕ+) = eulerExt h mp * eulerExt h np
  rw [eulerExt_pnat, eulerExt_pnat, eulerExt_pnat]; exact eulerCoeffComplex_mul_of_coprime h hmn

private lemma eulerExt_prime_pow (h : Nat.Primes → ℂ) (p : Nat.Primes) (e : ℕ) :
    eulerExt h ((p : ℕ) ^ e) = h p ^ e / (e.factorial : ℂ) := by
  rw [show ((p : ℕ) ^ e) = (((p : ℕ+) ^ e : ℕ+) : ℕ) by rw [PNat.pow_coe, Nat.Primes.coe_pnat_nat],
    eulerExt_pnat, eulerCoeffComplex_prime_pow]

private lemma hasSum_norm_eulerExt_prime_pow (h : Nat.Primes → ℂ) (p : Nat.Primes) :
    HasSum (fun e : ℕ ↦ ‖eulerExt h ((p : ℕ) ^ e)‖) (Real.exp ‖h p‖) := by
  have hc : HasSum (fun e : ℕ ↦ ((‖h p‖ : ℝ) : ℂ) ^ e / (e.factorial : ℂ))
      (Complex.exp (‖h p‖ : ℂ)) := by
    rw [Complex.exp_eq_exp_ℂ]; exact NormedSpace.expSeries_div_hasSum_exp (‖h p‖ : ℂ)
  rw [← Complex.ofReal_exp] at hc
  have hr : HasSum (fun e : ℕ ↦ ‖h p‖ ^ e / (e.factorial : ℝ)) (Real.exp ‖h p‖) :=
    Complex.hasSum_ofReal.mp (hc.congr fun e ↦ by push_cast; rfl)
  exact hr.congr_fun fun e ↦ by
    rw [eulerExt_prime_pow h p e, norm_div, norm_pow, Complex.norm_natCast]

private lemma summable_norm_eulerExt {h : Nat.Primes → ℂ}
    (hh : Summable (fun p : Nat.Primes ↦ ‖h p‖)) : Summable (fun n : ℕ ↦ ‖eulerExt h n‖) := by
  let g : ℕ → ℝ := fun n ↦ ‖eulerExt h n‖
  have hg1 : g 1 = 1 := by simp [g, eulerExt_one]
  have hgmul : ∀ {m n : ℕ}, Nat.Coprime m n → g (m * n) = g m * g n := fun {_ _} hmn ↦ by
    simp only [g, eulerExt_mul_of_coprime h hmn, norm_mul]
  have hgsum : ∀ {p : ℕ}, p.Prime → Summable (fun e : ℕ ↦ ‖g (p ^ e)‖) := fun {p} hp ↦ by
    simp only [g, norm_norm]; exact (hasSum_norm_eulerExt_prime_pow h (mkPrime p hp)).summable
  refine summable_of_sum_le (c := Real.exp (∑' p : Nat.Primes, ‖h p‖))
    (fun _ ↦ norm_nonneg _) fun u ↦ ?_
  let uPos := u.filter (· ≠ 0); let s : Finset ℕ := uPos.biUnion Nat.primeFactors
  have hu_eq : ∑ n ∈ u, g n = ∑ n ∈ uPos, g n := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun n _ ↦ by by_cases hn0 : n = 0 <;> simp [hn0, g, eulerExt_zero]
  have hfact_sub : (uPos : Set ℕ) ⊆ Nat.factoredNumbers s := fun n hn ↦ by
    rw [Finset.mem_coe, Finset.mem_filter] at hn; rw [Nat.mem_factoredNumbers]
    exact ⟨hn.2, fun p hp ↦ Finset.mem_biUnion.mpr ⟨n, Finset.mem_filter.mpr hn,
      Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactorsList hp,
        Nat.dvd_of_mem_primeFactorsList hp, hn.2⟩⟩⟩
  have heuler := EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum
    hg1 hgmul hgsum s
  have hsub_sum : ∑ n ∈ uPos, g n ≤ ∑' m : Nat.factoredNumbers s, g m := by
    let emb : uPos ↪ Nat.factoredNumbers s :=
      ⟨fun x ↦ ⟨x.1, hfact_sub x.2⟩,
        fun _ _ h ↦ Subtype.ext (congrArg (fun m : Nat.factoredNumbers s ↦ (m : ℕ)) h)⟩
    have hmap : ∑ n ∈ uPos, g n = ∑ m ∈ uPos.attach.map emb, g m.1 := by
      rw [Finset.sum_map]; exact (Finset.sum_attach uPos g).symm
    rw [hmap]; exact heuler.2.summable.sum_le_tsum _ (fun _ _ ↦ norm_nonneg _)
  let S : Finset Nat.Primes :=
    (s.filter Nat.Prime).attach.image (fun x ↦ mkPrime x.1 (Finset.mem_filter.mp x.2).2)
  let embP : Nat.Primes ↪ ℕ := ⟨Subtype.val, Subtype.val_injective⟩
  have hmap_eq : s.filter Nat.Prime = S.map embP := by
    ext p; simp only [S, embP, Finset.mem_map]
    exact ⟨fun hp ↦ ⟨mkPrime p (Finset.mem_filter.mp hp).2,
      Finset.mem_image.mpr ⟨⟨p, hp⟩, Finset.mem_attach _ _, rfl⟩, rfl⟩,
      by rintro ⟨q, hq, rfl⟩; rcases Finset.mem_image.mp hq with ⟨⟨r, hr⟩, _, rfl⟩; exact hr⟩
  have hprod_eq : (∏ p ∈ s with p.Prime, ∑' e : ℕ, g (p ^ e)) ≤
      Real.exp (∑' p : Nat.Primes, ‖h p‖) := by
    have hS_prod : (∏ p ∈ s with p.Prime, ∑' e : ℕ, g (p ^ e)) = ∏ q ∈ S, Real.exp ‖h q‖ := by
      rw [hmap_eq, Finset.prod_map]
      exact Finset.prod_congr rfl fun q _ ↦ (hasSum_norm_eulerExt_prime_pow h q).tsum_eq
    rw [hS_prod, ← Real.exp_sum]
    exact Real.exp_le_exp.mpr (hh.sum_le_tsum S (fun _ _ ↦ norm_nonneg _))
  exact hu_eq.trans_le (hsub_sum.trans (heuler.2.tsum_eq.trans_le hprod_eq))

/-- Summability of `eulerCoeffComplex h` whenever $\sum_p \|h(p)\| < \infty$. -/
theorem summable_eulerCoeffComplex {h : Nat.Primes → ℂ}
    (hh : Summable (fun p : Nat.Primes ↦ ‖h p‖)) : Summable (eulerCoeffComplex h) := by
  rw [show eulerCoeffComplex h = (eulerExt h) ∘ Subtype.val from funext fun k ↦
    (eulerExt_pnat h k).symm]
  exact (summable_norm_eulerExt hh).of_norm.comp_injective PNat.coe_injective

/-- Norm-summability of `eulerCoeffComplex h` whenever $\sum_p \|h(p)\| < \infty$. -/
theorem summable_norm_eulerCoeffComplex {h : Nat.Primes → ℂ}
    (hh : Summable (fun p : Nat.Primes ↦ ‖h p‖)) :
    Summable (fun k : ℕ+ ↦ ‖eulerCoeffComplex h k‖) :=
  ((summable_norm_eulerExt hh).comp_injective PNat.coe_injective).congr
    (fun k ↦ congrArg norm (eulerExt_pnat h k))

/-- Exponential Euler-sum identity
$\sum_{k \in \mathbb{N}_+} \prod_{p \mid k} \frac{h(p)^{a_p(k)}}{a_p(k)!} = \exp(\sum_p h(p))$. -/
theorem tsum_eulerCoeffComplex {h : Nat.Primes → ℂ}
    (hh : Summable (fun p : Nat.Primes ↦ ‖h p‖)) :
    ∑' k : ℕ+, eulerCoeffComplex h k = Complex.exp (∑' p : Nat.Primes, h p) := by
  have heuler : ∏' p : Nat.Primes, ∑' e : ℕ, eulerExt h ((p : ℕ) ^ e) = ∑' n : ℕ, eulerExt h n :=
    EulerProduct.eulerProduct_tprod (eulerExt_one h)
      (fun {_ _} hmn ↦ eulerExt_mul_of_coprime h hmn) (summable_norm_eulerExt hh) (eulerExt_zero h)
  have hfactor : ∀ p : Nat.Primes, ∑' e : ℕ, eulerExt h ((p : ℕ) ^ e) = Complex.exp (h p) :=
    fun p ↦ by
      rw [tsum_congr (eulerExt_prime_pow h p), Complex.exp_eq_exp_ℂ]
      exact (NormedSpace.expSeries_div_hasSum_exp (h p)).tsum_eq
  simp_rw [hfactor] at heuler
  have hprod_exp : HasProd (fun p : Nat.Primes ↦ Complex.exp (h p))
      (Complex.exp (∑' p : Nat.Primes, h p)) := by
    simp_rw [HasProd, ← Complex.exp_sum]
    exact (Complex.continuous_exp.tendsto (∑' p : Nat.Primes, h p)).comp hh.of_norm.hasSum
  have hpnat_tsum : ∑' n : ℕ, eulerExt h n = ∑' k : ℕ+, eulerCoeffComplex h k := by
    have hsub : (∑' n : ℕ, eulerExt h n) = ∑' n : {n : ℕ // 0 < n}, eulerExt h n.1 :=
      (tsum_subtype_eq_of_support_subset (s := {n : ℕ | 0 < n}) fun n hn ↦
        Nat.pos_of_ne_zero fun hn0 ↦ Function.mem_support.mp hn (hn0 ▸ eulerExt_zero h)).symm
    let e : ℕ+ ≃ {n : ℕ // 0 < n} :=
      ⟨fun k ↦ ⟨k.1, k.prop⟩, fun n ↦ ⟨n.1, n.2⟩, fun _ ↦ PNat.coe_inj.mp rfl, fun _ ↦ rfl⟩
    rw [hsub, ← e.tsum_eq]; exact tsum_congr (eulerExt_pnat h)
  rw [← hpnat_tsum, ← heuler, hprod_exp.tprod_eq]

private lemma hasFPowerSeriesOnBall_of_norm_bound {c : ℕ → ℂ} {C : ℝ}
    (hC : ∀ n : ℕ, ‖c n‖ ≤ C) :
    HasFPowerSeriesOnBall (fun z : ℂ ↦ ∑' n : ℕ, c n * z ^ n)
      (FormalMultilinearSeries.ofScalars ℂ c) 0 ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
  have hC0 : 0 ≤ C := (norm_nonneg (c 0)).trans (hC 0)
  refine ⟨?_, by simp, ?_⟩
  · refine (FormalMultilinearSeries.ofScalars ℂ c).le_radius_of_bound C (r := (1 / 2 : ℝ≥0))
      fun n ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_norm]
    exact (mul_le_mul (hC n) (pow_le_one₀ (by norm_num) (by norm_num)) (by positivity)
      hC0).trans_eq (mul_one C)
  · intro y hy
    rw [Metric.mem_eball, edist_zero_right, eNorm_lt_coe, ← NNReal.coe_lt_coe, coe_nnNorm] at hy
    have hsum : Summable (fun n : ℕ ↦ c n * y ^ n) :=
      Summable.of_norm_bounded (g := fun n : ℕ ↦ C * ‖y‖ ^ n)
        ((summable_geometric_of_lt_one (norm_nonneg y) (lt_trans hy (by norm_num))).mul_left C)
        fun n ↦ by rw [norm_mul, norm_pow]; exact mul_le_mul_of_nonneg_right (hC n) (by positivity)
    simpa only [zero_add, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] using
      hsum.hasSum

/-- Fixed-sector Euler-sum identity
$\sum_{\Omega(k) = n} \prod_{p \mid k} \frac{h(p)^{a_p(k)}}{a_p(k)!} =
\frac{1}{n!}(\sum_p h(p))^n$. -/
theorem tsum_sector_eulerCoeffComplex {h : Nat.Primes → ℂ}
    (hh : Summable (fun p : Nat.Primes ↦ ‖h p‖)) (n : ℕ) :
    ∑' k : ℕ+, (if primeOmega k = n then eulerCoeffComplex h k else 0) =
      (∑' p : Nat.Primes, h p) ^ n / (n.factorial : ℂ) := by
  set S : ℂ := ∑' p : Nat.Primes, h p
  let a : ℕ → ℂ := fun m ↦ ∑' k : ℕ+, if primeOmega k = m then eulerCoeffComplex h k else 0
  let b : ℕ → ℂ := fun m ↦ S ^ m / (m.factorial : ℂ)
  have ha_bound : ∀ m : ℕ, ‖a m‖ ≤ ∑' k : ℕ+, ‖eulerCoeffComplex h k‖ := fun m ↦ by
    have hnorm_sum := summable_norm_eulerCoeffComplex hh
    have hm_sum : Summable (fun k : ℕ+ ↦ ‖if primeOmega k = m then eulerCoeffComplex h k else 0‖) :=
      hnorm_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun _ ↦ by split_ifs <;> simp)
    exact (norm_tsum_le_tsum_norm hm_sum).trans
      (hm_sum.tsum_le_tsum (fun _ ↦ by split_ifs <;> simp) hnorm_sum)
  have hb_bound : ∀ m : ℕ, ‖b m‖ ≤ Real.exp ‖S‖ := fun m ↦ by
    have hexp : HasSum (fun k : ℕ ↦ ((‖S‖ : ℝ) : ℂ) ^ k / (k.factorial : ℂ))
        (Complex.exp (‖S‖ : ℂ)) := by
      rw [Complex.exp_eq_exp_ℂ]; exact NormedSpace.expSeries_div_hasSum_exp (‖S‖ : ℂ)
    rw [← Complex.ofReal_exp] at hexp
    have hexpR : HasSum (fun k : ℕ ↦ ‖S‖ ^ k / (k.factorial : ℝ)) (Real.exp ‖S‖) :=
      Complex.hasSum_ofReal.mp (hexp.congr fun k ↦ by push_cast; rfl)
    rw [show ‖b m‖ = ‖S‖ ^ m / (m.factorial : ℝ) by simp [b], ← hexpR.tsum_eq]
    exact hexpR.summable.le_tsum m (fun _ _ ↦ by positivity)
  have heq_on : Set.EqOn (fun z : ℂ ↦ ∑' m : ℕ, a m * z ^ m)
      (fun z : ℂ ↦ ∑' m : ℕ, b m * z ^ m) (Metric.eball 0 ((1 / 2 : ℝ≥0) : ℝ≥0∞)) := by
    intro z _hz
    have hhz : Summable (fun p : Nat.Primes ↦ ‖z * h p‖) := by
      simp_rw [norm_mul]; exact hh.mul_left ‖z‖
    have hcongr_z : (fun k : ℕ+ ↦ eulerCoeffComplex (fun p ↦ z * h p) k) =
        fun k : ℕ+ ↦ eulerCoeffComplex h k * z ^ primeOmega k :=
      funext fun k ↦ by rw [eulerCoeffComplex_smul, mul_comm]
    have hfib := ((summable_eulerCoeffComplex hhz).congr (congrFun hcongr_z)).hasSum.tsum_fiberwise
      primeOmega
    have hfib_eq : (fun m : ℕ ↦ ∑' k : primeOmega ⁻¹' {m},
        eulerCoeffComplex h k.1 * z ^ primeOmega k.1) = fun m : ℕ ↦ a m * z ^ m := by
      ext m
      have hsub_term : ∀ k : primeOmega ⁻¹' {m},
          eulerCoeffComplex h k.1 * z ^ primeOmega k.1 = eulerCoeffComplex h k.1 * z ^ m := by
        rintro ⟨k, hk⟩; rw [Set.mem_preimage, Set.mem_singleton_iff] at hk; rw [hk]
      simp_rw [hsub_term, tsum_mul_right]; congr 1; symm; rw [_root_.tsum_subtype]
      exact tsum_congr fun k ↦ by by_cases hk : primeOmega k = m <;> simp [hk]
    rw [hfib_eq] at hfib
    have hlhs : (∑' m : ℕ, a m * z ^ m) = Complex.exp (z * S) := by
      rw [hfib.tsum_eq]; simp_rw [← hcongr_z]; rw [tsum_eulerCoeffComplex hhz, tsum_mul_left]
    have hrhs : (∑' m : ℕ, b m * z ^ m) = Complex.exp (z * S) := by
      rw [Complex.exp_eq_exp_ℂ, ← (NormedSpace.expSeries_div_hasSum_exp (z * S)).tsum_eq]
      exact tsum_congr fun m ↦ by dsimp only [b]; rw [mul_pow]; ring
    exact hlhs.trans hrhs.symm
  have h1 := (hasFPowerSeriesOnBall_of_norm_bound ha_bound).congr heq_on
  have h2 := hasFPowerSeriesOnBall_of_norm_bound hb_bound
  exact congrFun (FormalMultilinearSeries.ofScalars_series_injective ℂ ℂ
    (h1.hasFPowerSeriesAt.eq_formalMultilinearSeries h2.hasFPowerSeriesAt)) n

/-- Summability of `eulerCoeffReal g` whenever $\sum_p |g(p)| < \infty$. -/
theorem summable_eulerCoeffReal {g : Nat.Primes → ℝ}
    (hg : Summable (fun p : Nat.Primes ↦ ‖g p‖)) : Summable (eulerCoeffReal g) := by
  rw [← Complex.summable_ofReal]
  exact (summable_eulerCoeffComplex (by simpa only [Complex.norm_real] using hg)).congr
    (eulerCoeffComplex_ofReal g)

/-- Real exponential Euler-sum identity
$\sum_{k \in \mathbb{N}_+} \prod_{p \mid k} \frac{g(p)^{a_p(k)}}{a_p(k)!} = \exp(\sum_p g(p))$. -/
theorem tsum_eulerCoeffReal {g : Nat.Primes → ℝ}
    (hg : Summable (fun p : Nat.Primes ↦ ‖g p‖)) :
    ∑' k : ℕ+, eulerCoeffReal g k = Real.exp (∑' p : Nat.Primes, g p) := by
  have hc := tsum_eulerCoeffComplex (h := fun p ↦ (g p : ℂ))
    (by simpa only [Complex.norm_real] using hg)
  rw [funext (eulerCoeffComplex_ofReal g), ← Complex.ofReal_tsum, ← Complex.ofReal_tsum,
    ← Complex.ofReal_exp] at hc
  exact Complex.ofReal_inj.mp hc

/-- Real fixed-sector Euler-sum identity
$\sum_{\Omega(k) = n} \prod_{p \mid k} \frac{g(p)^{a_p(k)}}{a_p(k)!} =
\frac{1}{n!}(\sum_p g(p))^n$. -/
theorem tsum_sector_eulerCoeffReal {g : Nat.Primes → ℝ}
    (hg : Summable (fun p : Nat.Primes ↦ ‖g p‖)) (n : ℕ) :
    ∑' k : ℕ+, (if primeOmega k = n then eulerCoeffReal g k else 0) =
      (∑' p : Nat.Primes, g p) ^ n / (n.factorial : ℝ) := by
  have hc := tsum_sector_eulerCoeffComplex (h := fun p ↦ (g p : ℂ))
    (by simpa only [Complex.norm_real] using hg) n
  have hcongr :
      (fun k : ℕ+ ↦ if primeOmega k = n then eulerCoeffComplex (fun p ↦ (g p : ℂ)) k else 0) =
      fun k : ℕ+ ↦ ((if primeOmega k = n then eulerCoeffReal g k else 0 : ℝ) : ℂ) := by
    ext k; by_cases hk : primeOmega k = n <;> simp [hk, eulerCoeffComplex_ofReal]
  rw [hcongr, ← Complex.ofReal_tsum, ← Complex.ofReal_tsum, ← Complex.ofReal_pow,
    ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_inj] at hc
  exact hc

/-! ### Normalization, sector, and overlap Dirichlet series -/

private lemma eulerCoeffComplex_cpow_neg_mul_weights (s : ℂ) (w : Nat.Primes → ℂ) (k : ℕ+) :
    eulerCoeffComplex (fun p ↦ (p : ℂ) ^ (-s) * w p) k =
      ((k : ℂ) ^ (-s) / (pnatFactSq k : ℂ)) * pnatPrimeProd w k := by
  rw [eulerCoeffComplex_eq_div, ← cpow_neg_mul_pnatPrimeProd, div_mul_eq_mul_div]

private lemma eulerCoeffReal_rpow_neg_mul_weights (σ : ℝ) (r : Nat.Primes → ℝ) (k : ℕ+) :
    eulerCoeffReal (fun p ↦ (p : ℝ) ^ (-σ) * r p) k =
      ((k : ℝ) ^ (-σ) / (pnatFactSq k : ℝ)) * pnatRealPrimeProd r k := by
  rw [eulerCoeffReal_eq_div, ← rpow_neg_mul_pnatRealPrimeProd, div_mul_eq_mul_div]

private lemma eulerCoeffReal_rpow_neg_two_mul (σ : ℝ) (k : ℕ+) :
    eulerCoeffReal (fun p : Nat.Primes ↦ (p : ℝ) ^ (-2 * σ)) k =
      (k : ℝ) ^ (-2 * σ) / (pnatFactSq k : ℝ) := by
  have h1 := eulerCoeffReal_rpow_neg_mul_weights (2 * σ) (fun _ ↦ 1) k
  rw [pnatRealPrimeProd_const_one, mul_one] at h1
  simpa only [mul_one, show (-2 * σ : ℝ) = -(2 * σ) by ring] using h1

private lemma summable_norm_prime_rpow_neg_two_mul {σ : ℝ} (hσ : 1 / 2 < σ) :
    Summable (fun p : Nat.Primes ↦ ‖(p : ℝ) ^ (-2 * σ)‖) := by
  refine (Real.summable_prime_rpow_neg_iff.mpr (by linarith : 1 < 2 * σ)).congr fun p ↦ ?_
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]; ring_nf

/-- Summability of $\sum_{k \in \mathbb{N}_+} k^{-2\sigma} / x_k^2$ for $\sigma > 1/2$. -/
theorem summable_pnat_rpow_neg_div_pnatFactSq {σ : ℝ} (hσ : 1 / 2 < σ) :
    Summable (fun k : ℕ+ ↦ (k : ℝ) ^ (-2 * σ) / (pnatFactSq k : ℝ)) :=
  (summable_eulerCoeffReal (summable_norm_prime_rpow_neg_two_mul hσ)).congr
    (eulerCoeffReal_rpow_neg_two_mul σ)

/-- Normalization identity $\sum_{k \in \mathbb{N}_+} k^{-2\sigma} / x_k^2 = \exp(P_1(2\sigma))$
for $\sigma > 1/2$. -/
theorem tsum_pnat_rpow_neg_div_pnatFactSq {σ : ℝ} (hσ : 1 / 2 < σ) :
    ∑' k : ℕ+, (k : ℝ) ^ (-2 * σ) / (pnatFactSq k : ℝ) =
      Real.exp (Real.primeZeta (2 * σ)) := by
  have ht := tsum_eulerCoeffReal (summable_norm_prime_rpow_neg_two_mul hσ)
  simp_rw [eulerCoeffReal_rpow_neg_two_mul] at ht
  rw [ht, Real.primeZeta_def]; congr 1; exact tsum_congr fun p ↦ by ring_nf

/-- Sector Poisson identity $\sum_{\Omega(k) = n} k^{-2\sigma} / x_k^2 = P_1(2\sigma)^n / n!$
for $\sigma > 1/2$. -/
theorem tsum_sector_pnat_rpow_neg_div_pnatFactSq (n : ℕ) {σ : ℝ} (hσ : 1 / 2 < σ) :
    ∑' k : ℕ+, (if primeOmega k = n then (k : ℝ) ^ (-2 * σ) / (pnatFactSq k : ℝ) else 0) =
      Real.primeZeta (2 * σ) ^ n / (n.factorial : ℝ) := by
  have ht := tsum_sector_eulerCoeffReal (summable_norm_prime_rpow_neg_two_mul hσ) n
  simp_rw [eulerCoeffReal_rpow_neg_two_mul] at ht
  rw [ht, Real.primeZeta_def]; congr 2; exact tsum_congr fun p ↦ by ring_nf

private lemma eulerCoeffComplex_cpow_neg (s : ℂ) (k : ℕ+) :
    eulerCoeffComplex (fun p : Nat.Primes ↦ (p : ℂ) ^ (-s)) k =
      (k : ℂ) ^ (-s) / (pnatFactSq k : ℂ) := by
  have h1 := eulerCoeffComplex_cpow_neg_mul_weights s (fun _ ↦ 1) k
  rw [pnatPrimeProd_const_one, mul_one] at h1; simpa only [mul_one] using h1

/-- Summability of $\sum_{k \in \mathbb{N}_+} k^{-(s_1^* + s_2)} / x_k^2$ for
$\mathrm{Re}(s_1), \mathrm{Re}(s_2) > 1/2$. -/
theorem summable_pnat_cpow_neg_div_pnatFactSq {s₁ s₂ : ℂ}
    (hs₁ : 1 / 2 < s₁.re) (hs₂ : 1 / 2 < s₂.re) :
    Summable (fun k : ℕ+ ↦ (k : ℂ) ^ (-(star s₁ + s₂)) / (pnatFactSq k : ℂ)) := by
  have hre : 1 < (star s₁ + s₂).re := by
    simp only [Complex.add_re, Complex.star_def, Complex.conj_re]; linarith
  exact (summable_eulerCoeffComplex (Complex.summable_prime_cpow_neg_iff.mpr hre).norm).congr
    (eulerCoeffComplex_cpow_neg (star s₁ + s₂))

/-- Overlap series identity $\sum_{k \in \mathbb{N}_+} k^{-(s_1^* + s_2)} / x_k^2 =
\exp(P_1(s_1^* + s_2))$ for $\mathrm{Re}(s_1), \mathrm{Re}(s_2) > 1/2$. -/
theorem tsum_pnat_cpow_neg_div_pnatFactSq {s₁ s₂ : ℂ}
    (hs₁ : 1 / 2 < s₁.re) (hs₂ : 1 / 2 < s₂.re) :
    ∑' k : ℕ+, (k : ℂ) ^ (-(star s₁ + s₂)) / (pnatFactSq k : ℂ) =
      Complex.exp (Complex.primeZeta (star s₁ + s₂)) := by
  have hre : 1 < (star s₁ + s₂).re := by
    simp only [Complex.add_re, Complex.star_def, Complex.conj_re]; linarith
  have ht := tsum_eulerCoeffComplex (Complex.summable_prime_cpow_neg_iff.mpr hre).norm
  simp_rw [eulerCoeffComplex_cpow_neg] at ht; rw [ht, Complex.primeZeta_def]

private lemma eulerCoeffReal_weighted_rpow (σ : ℝ) (z : Nat.Primes → ℂ) (k : ℕ+) :
    eulerCoeffReal (fun p : Nat.Primes ↦ (p : ℝ) ^ (-2 * σ) * ‖z p‖ ^ 2) k =
      ((k : ℝ) ^ (-2 * σ) / (pnatFactSq k : ℝ)) * pnatRealPrimeProd (fun p ↦ ‖z p‖ ^ 2) k := by
  simpa only [show (-2 * σ : ℝ) = -(2 * σ) by ring] using
    eulerCoeffReal_rpow_neg_mul_weights (2 * σ) (fun p ↦ ‖z p‖ ^ 2) k

/-- Summability of the weighted coherent-state norm series whenever
$\sum_p p^{-2\sigma} |z_p|^2 < \infty$. -/
theorem summable_weighted_rpow_neg_div_pnatFactSq {σ : ℝ} {z : Nat.Primes → ℂ}
    (hz : Summable (fun p : Nat.Primes ↦ (p : ℝ) ^ (-2 * σ) * ‖z p‖ ^ 2)) :
    Summable (fun k : ℕ+ ↦ ((k : ℝ) ^ (-2 * σ) / (pnatFactSq k : ℝ)) *
      pnatRealPrimeProd (fun p ↦ ‖z p‖ ^ 2) k) :=
  (summable_eulerCoeffReal (hz.congr fun _ ↦ (Real.norm_of_nonneg (mul_nonneg
    (Real.rpow_nonneg (Nat.cast_nonneg _) _) (sq_nonneg _))).symm)).congr
    (eulerCoeffReal_weighted_rpow σ z)

/-- Weighted normalization identity $\sum_{k \in \mathbb{N}_+} (k^{-2\sigma} / x_k^2) \prod_p
|z_p|^{2 a_p(k)} = \exp(\sum_p p^{-2\sigma} |z_p|^2)$. -/
theorem tsum_weighted_rpow_neg_div_pnatFactSq {σ : ℝ} {z : Nat.Primes → ℂ}
    (hz : Summable (fun p : Nat.Primes ↦ (p : ℝ) ^ (-2 * σ) * ‖z p‖ ^ 2)) :
    ∑' k : ℕ+, ((k : ℝ) ^ (-2 * σ) / (pnatFactSq k : ℝ)) *
        pnatRealPrimeProd (fun p ↦ ‖z p‖ ^ 2) k =
      Real.exp (∑' p : Nat.Primes, (p : ℝ) ^ (-2 * σ) * ‖z p‖ ^ 2) := by
  have ht := tsum_eulerCoeffReal (hz.congr fun _ ↦ (Real.norm_of_nonneg (mul_nonneg
    (Real.rpow_nonneg (Nat.cast_nonneg _) _) (sq_nonneg _))).symm)
  simp_rw [eulerCoeffReal_weighted_rpow] at ht; exact ht

private lemma summable_norm_weighted_cpow_neg {s₁ s₂ : ℂ} {z₁ z₂ : Nat.Primes → ℂ}
    (hz₁ : Summable (fun p : Nat.Primes ↦ (p : ℝ) ^ (-2 * s₁.re) * ‖z₁ p‖ ^ 2))
    (hz₂ : Summable (fun p : Nat.Primes ↦ (p : ℝ) ^ (-2 * s₂.re) * ‖z₂ p‖ ^ 2)) :
    Summable (fun p : Nat.Primes ↦ ‖(p : ℂ) ^ (-(star s₁ + s₂)) * (star (z₁ p) * z₂ p)‖) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_) ((hz₁.add hz₂).div_const 2)
  have hp : 0 < (p : ℝ) := Nat.cast_pos.mpr p.prop.pos
  rw [norm_mul, norm_mul, norm_star, ← Complex.ofReal_natCast,
    Complex.norm_cpow_eq_rpow_re_of_pos hp, show (-(star s₁ + s₂)).re = -s₁.re + -s₂.re by
      simp only [Complex.neg_re, Complex.add_re, Complex.star_def, Complex.conj_re]; ring,
    Real.rpow_add hp]
  have ham := two_mul_le_add_sq ((p : ℝ) ^ (-s₁.re) * ‖z₁ p‖) ((p : ℝ) ^ (-s₂.re) * ‖z₂ p‖)
  have hsq : ∀ σ r : ℝ, ((p : ℝ) ^ (-σ) * r) ^ 2 = (p : ℝ) ^ (-2 * σ) * r ^ 2 := fun σ r ↦ by
    rw [mul_pow, ← Real.rpow_natCast ((p : ℝ) ^ (-σ)) 2, ← Real.rpow_mul hp.le]; ring_nf
  rw [hsq s₁.re ‖z₁ p‖, hsq s₂.re ‖z₂ p‖] at ham; linarith

/-- Summability of the weighted coherent-state overlap series. -/
theorem summable_weighted_cpow_neg_div_pnatFactSq {s₁ s₂ : ℂ} {z₁ z₂ : Nat.Primes → ℂ}
    (hz₁ : Summable (fun p : Nat.Primes ↦ (p : ℝ) ^ (-2 * s₁.re) * ‖z₁ p‖ ^ 2))
    (hz₂ : Summable (fun p : Nat.Primes ↦ (p : ℝ) ^ (-2 * s₂.re) * ‖z₂ p‖ ^ 2)) :
    Summable (fun k : ℕ+ ↦ ((k : ℂ) ^ (-(star s₁ + s₂)) / (pnatFactSq k : ℂ)) *
      pnatPrimeProd (fun p ↦ star (z₁ p) * z₂ p) k) :=
  (summable_eulerCoeffComplex (summable_norm_weighted_cpow_neg hz₁ hz₂)).congr
    (eulerCoeffComplex_cpow_neg_mul_weights (star s₁ + s₂) (fun p ↦ star (z₁ p) * z₂ p))

/-- Weighted overlap series identity $\sum_{k \in \mathbb{N}_+} (k^{-(s_1^* + s_2)} / x_k^2)
\prod_p (z_{1,p}^* z_{2,p})^{a_p(k)} = \exp(\sum_p p^{-(s_1^* + s_2)} z_{1,p}^* z_{2,p})$. -/
theorem tsum_weighted_cpow_neg_div_pnatFactSq {s₁ s₂ : ℂ} {z₁ z₂ : Nat.Primes → ℂ}
    (hz₁ : Summable (fun p : Nat.Primes ↦ (p : ℝ) ^ (-2 * s₁.re) * ‖z₁ p‖ ^ 2))
    (hz₂ : Summable (fun p : Nat.Primes ↦ (p : ℝ) ^ (-2 * s₂.re) * ‖z₂ p‖ ^ 2)) :
    ∑' k : ℕ+, ((k : ℂ) ^ (-(star s₁ + s₂)) / (pnatFactSq k : ℂ)) *
        pnatPrimeProd (fun p ↦ star (z₁ p) * z₂ p) k =
      Complex.exp (∑' p : Nat.Primes, (p : ℂ) ^ (-(star s₁ + s₂)) * (star (z₁ p) * z₂ p)) := by
  have ht := tsum_eulerCoeffComplex (summable_norm_weighted_cpow_neg hz₁ hz₂)
  simp_rw [eulerCoeffComplex_cpow_neg_mul_weights] at ht; exact ht

/-! ### Fröberg's Dirichlet series for $(1 - P_1(s))^{-1}$ -/

/-- Absolute summability of Fröberg's Dirichlet series
$\sum_{k \in \mathbb{N}_+} \frac{\Omega(k)!}{x_k^2} k^{-s}$ whenever $\mathrm{Re}(s) > 1$ and
$P_1(\mathrm{Re}(s)) < 1$. -/
theorem summable_froebergSeries_of_primeZeta_lt_one {s : ℂ} (hs : 1 < s.re)
    (hpz : Real.primeZeta s.re < 1) :
    Summable (fun k : ℕ+ ↦ (((primeOmega k).factorial : ℂ) / (pnatFactSq k : ℂ)) *
      (k : ℂ) ^ (-s)) := by
  let g : ℕ+ → ℝ := fun k ↦
    ((primeOmega k).factorial : ℝ) * eulerCoeffReal (fun p ↦ (p : ℝ) ^ (-s.re)) k
  have hg_norm : ∀ k : ℕ+,
      ‖(((primeOmega k).factorial : ℂ) / (pnatFactSq k : ℂ)) * (k : ℂ) ^ (-s)‖ = g k := fun k ↦ by
    have hr := eulerCoeffReal_rpow_neg_mul_weights s.re (fun _ ↦ 1) k
    rw [pnatRealPrimeProd_const_one, mul_one] at hr; simp only [mul_one] at hr; dsimp only [g]
    rw [norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast, ← Complex.ofReal_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr k.pos), Complex.neg_re, hr]; ring
  have hg_prime : Summable (fun p : Nat.Primes ↦ ‖(p : ℝ) ^ (-s.re)‖) :=
    (Real.summable_prime_rpow_neg_iff.mpr hs).congr fun p ↦
      (Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)).symm
  have heu_nonneg : ∀ k : ℕ+, 0 ≤ eulerCoeffReal (fun p ↦ (p : ℝ) ^ (-s.re)) k := fun k ↦ by
    rw [eulerCoeffReal_eq_div, pnatRealPrimeProd_def]
    exact div_nonneg (Finset.prod_nonneg fun _ _ ↦
      pow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) _) (Nat.cast_nonneg _)
  have hg_nonneg : ∀ k : ℕ+, 0 ≤ g k := fun k ↦ mul_nonneg (Nat.cast_nonneg _) (heu_nonneg k)
  have hgeom := summable_geometric_of_lt_one (Real.primeZeta_nonneg s.re) hpz
  refine Summable.of_norm ((summable_congr hg_norm).mpr
    (summable_of_sum_le hg_nonneg (c := ∑' n : ℕ, Real.primeZeta s.re ^ n) fun u ↦ ?_))
  let N := u.sup primeOmega + 1
  have hmaps : ∀ k ∈ u, primeOmega k ∈ Finset.range N := fun k hk ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := primeOmega) hk))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine (Finset.sum_le_sum fun n _ ↦ ?_).trans
    (hgeom.sum_le_tsum _ fun _ _ ↦ pow_nonneg (Real.primeZeta_nonneg _) _)
  have hsec_sum : Summable (fun k : ℕ+ ↦
      if primeOmega k = n then eulerCoeffReal (fun p ↦ (p : ℝ) ^ (-s.re)) k else 0) :=
    (summable_eulerCoeffReal hg_prime).of_nonneg_of_le (fun _ ↦ by split_ifs <;> simp [heu_nonneg])
      fun _ ↦ by split_ifs <;> simp [heu_nonneg]
  have hle_n : ∑ k ∈ u with primeOmega k = n, g k ≤
      (n.factorial : ℝ) * ∑' k : ℕ+,
        if primeOmega k = n then eulerCoeffReal (fun p ↦ (p : ℝ) ^ (-s.re)) k else 0 := by
    rw [Finset.sum_filter, show (∑ k ∈ u, if primeOmega k = n then g k else 0) =
      (n.factorial : ℝ) * ∑ k ∈ u,
        if primeOmega k = n then eulerCoeffReal (fun p ↦ (p : ℝ) ^ (-s.re)) k else 0 by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by split_ifs with hk <;> simp [g, hk]]
    exact mul_le_mul_of_nonneg_left
      (hsec_sum.sum_le_tsum u fun _ _ ↦ by split_ifs <;> simp [heu_nonneg]) (Nat.cast_nonneg _)
  exact hle_n.trans_eq (by
    rw [tsum_sector_eulerCoeffReal hg_prime n, ← Real.primeZeta_def,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))])

/-- Fröberg's Dirichlet series identity
$\sum_{k \in \mathbb{N}_+} \frac{\Omega(k)!}{x_k^2} k^{-s} = (1 - P_1(s))^{-1}$ whenever
$\mathrm{Re}(s) > 1$ and $P_1(\mathrm{Re}(s)) < 1$. -/
theorem tsum_froebergSeries_of_primeZeta_lt_one {s : ℂ} (hs : 1 < s.re)
    (hpz : Real.primeZeta s.re < 1) :
    ∑' k : ℕ+, (((primeOmega k).factorial : ℂ) / (pnatFactSq k : ℂ)) * (k : ℂ) ^ (-s) =
      (1 - Complex.primeZeta s)⁻¹ := by
  let term : ℕ+ → ℂ := fun k ↦
    (((primeOmega k).factorial : ℂ) / (pnatFactSq k : ℂ)) * (k : ℂ) ^ (-s)
  have hsum : Summable term := summable_froebergSeries_of_primeZeta_lt_one hs hpz
  rw [show (∑' k : ℕ+, (((primeOmega k).factorial : ℂ) / (pnatFactSq k : ℂ)) * (k : ℂ) ^ (-s)) =
    ∑' k : ℕ+, term k from rfl, ← (hsum.hasSum.tsum_fiberwise primeOmega).tsum_eq]
  have hprime_norm : Summable (fun p : Nat.Primes ↦ ‖(p : ℂ) ^ (-s)‖) :=
    (Complex.summable_prime_cpow_neg_iff.mpr hs).norm
  have hfib : ∀ n : ℕ, (∑' k : primeOmega ⁻¹' {n}, term k.1) = Complex.primeZeta s ^ n :=
    fun n ↦ by
      rw [_root_.tsum_subtype (primeOmega ⁻¹' {n}) term]
      have hcongr : (primeOmega ⁻¹' {n}).indicator term =
          fun k : ℕ+ ↦ (n.factorial : ℂ) *
            (if primeOmega k = n then eulerCoeffComplex (fun p ↦ (p : ℂ) ^ (-s)) k else 0) := by
        ext k; by_cases hk : primeOmega k = n
        · rw [Set.indicator_of_mem hk, ite_eq_left hk]; dsimp only [term]
          rw [hk, eulerCoeffComplex_cpow_neg]; ring
        · rw [Set.indicator_of_notMem hk, ite_eq_right hk, mul_zero]
      rw [hcongr, tsum_mul_left, tsum_sector_eulerCoeffComplex hprime_norm n,
        ← Complex.primeZeta_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]
  simp_rw [hfib]; refine tsum_geometric_of_norm_lt_one ?_; rw [Complex.primeZeta_def]
  refine (norm_tsum_le_tsum_norm hprime_norm).trans_lt ?_
  rw [show (∑' p : Nat.Primes, ‖(p : ℂ) ^ (-s)‖) = Real.primeZeta s.re by
    rw [Real.primeZeta_def]; exact tsum_congr fun p ↦ by
      rw [← Complex.ofReal_natCast,
        Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr p.prop.pos), Complex.neg_re]]
  exact hpz

/-- Upper bound $P_1(\sigma) < 1$ for every $\sigma \ge 2$. -/
theorem realPrimeZeta_lt_one_of_two_le {σ : ℝ} (hσ : 2 ≤ σ) : Real.primeZeta σ < 1 := by
  have h2 : Real.primeZeta 2 < 1 := by
    have hz := Real.primeZeta_two_lt_riemannZeta_two_sub_one; rw [riemannZeta_two] at hz
    have hre : (((Real.pi : ℂ) ^ 2 / 6).re) = Real.pi ^ 2 / 6 := by
      rw [← Complex.ofReal_pow]; norm_cast
    rw [hre] at hz; nlinarith [Real.pi_lt_d2, Real.pi_pos]
  rcases eq_or_lt_of_le hσ with rfl | hlt; · exact h2
  exact (Real.primeZeta_strictAntiOn (Set.mem_Ioi.mpr one_lt_two)
    (Set.mem_Ioi.mpr (by linarith)) hlt).trans h2

/-- Summability of Fröberg's Dirichlet series on the half-plane $\mathrm{Re}(s) \ge 2$. -/
theorem summable_froebergSeries_of_re_ge_two {s : ℂ} (hs : 2 ≤ s.re) :
    Summable (fun k : ℕ+ ↦ (((primeOmega k).factorial : ℂ) / (pnatFactSq k : ℂ)) *
      (k : ℂ) ^ (-s)) :=
  summable_froebergSeries_of_primeZeta_lt_one (by linarith) (realPrimeZeta_lt_one_of_two_le hs)

/-- Fröberg's Dirichlet series identity
$\sum_{k \in \mathbb{N}_+} \frac{\Omega(k)!}{x_k^2} k^{-s} = (1 - P_1(s))^{-1}$ for
$\mathrm{Re}(s) \ge 2$. -/
theorem tsum_froebergSeries_of_re_ge_two {s : ℂ} (hs : 2 ≤ s.re) :
    ∑' k : ℕ+, (((primeOmega k).factorial : ℂ) / (pnatFactSq k : ℂ)) * (k : ℂ) ^ (-s) =
      (1 - Complex.primeZeta s)⁻¹ :=
  tsum_froebergSeries_of_primeZeta_lt_one (by linarith) (realPrimeZeta_lt_one_of_two_le hs)

/-! ### Large-$\sigma$ nonvanishing of $P_1(s)$ -/

private lemma primeZeta_tail_two_lt :
    (∑' p : Nat.Primes, if 3 ≤ (p : ℕ) then (p : ℝ) ^ (-2 : ℝ) else 0) < 1 / 4 := by
  let tailOdd : ℕ → ℝ := fun m ↦ if 1 ≤ m then ((2 * (m : ℝ) + 1) ^ 2)⁻¹ else 0
  let teleOdd : ℕ → ℝ :=
    fun m ↦ if 1 ≤ m then (1 / 4 : ℝ) * ((m : ℝ)⁻¹ - ((m + 1 : ℕ) : ℝ)⁻¹) else 0
  have htele_nonneg : ∀ m : ℕ, 0 ≤ teleOdd m := fun m ↦ by
    dsimp [teleOdd]; split_ifs with hm
    · exact mul_nonneg (by norm_num) (sub_nonneg.mpr (inv_anti₀ (Nat.cast_pos.mpr hm)
        (by exact_mod_cast Nat.le_succ m)))
    · exact le_rfl
  have htele_partial : ∀ N : ℕ,
      ∑ m ∈ Finset.range (N + 1), teleOdd m = (1 / 4 : ℝ) * (1 - ((N + 1 : ℕ) : ℝ)⁻¹) := fun N ↦ by
    induction N with
    | zero => simp [teleOdd]
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      simp only [teleOdd, ite_eq_left (Nat.le_add_left 1 N)]; push_cast; ring
  have htele_hasSum : HasSum teleOdd (1 / 4 : ℝ) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg htele_nonneg, ← tendsto_add_atTop_iff_nat 1]
    simp_rw [htele_partial]
    have hinv_lim : Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    simpa using (tendsto_const_nhds (x := (1 : ℝ)).sub hinv_lim).const_mul (1 / 4 : ℝ)
  have hle_odd : ∀ m : ℕ, tailOdd m ≤ teleOdd m := fun m ↦ by
    dsimp [tailOdd, teleOdd]; split_ifs with hm
    · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      have hdiff : (1 / 4 : ℝ) * ((m : ℝ)⁻¹ - ((m + 1 : ℕ) : ℝ)⁻¹) - ((2 * (m : ℝ) + 1) ^ 2)⁻¹ =
          (4 * (m : ℝ) * ((m : ℝ) + 1) * (2 * (m : ℝ) + 1) ^ 2)⁻¹ := by
        push_cast; field_simp; ring
      linarith [show 0 < (4 * (m : ℝ) * ((m : ℝ) + 1) * (2 * (m : ℝ) + 1) ^ 2)⁻¹ by positivity]
    · exact le_rfl
  have htail_sum : Summable tailOdd :=
    htele_hasSum.summable.of_nonneg_of_le (fun _ ↦ by dsimp [tailOdd]; split_ifs <;> positivity)
      hle_odd
  have hodd_lt : ∑' m : ℕ, tailOdd m < 1 / 4 :=
    htele_hasSum.tsum_eq ▸ htail_sum.tsum_lt_tsum hle_odd (by norm_num [tailOdd, teleOdd] :
      tailOdd 1 < teleOdd 1) htele_hasSum.summable
  let toOdd : Nat.Primes → ℕ := fun p ↦ if (p : ℕ) = 2 then 0 else ((p : ℕ) - 1) / 2
  have htoOdd_spec : ∀ p : Nat.Primes, ((p : ℕ) = 2 ∧ toOdd p = 0) ∨
      (3 ≤ (p : ℕ) ∧ 1 ≤ toOdd p ∧ 2 * toOdd p + 1 = (p : ℕ)) := fun p ↦ by
    have hp2 := p.prop.two_le; rcases eq_or_ne (p : ℕ) 2 with h2 | hne
    · exact Or.inl ⟨h2, by simp [toOdd, h2]⟩
    · have hp_odd := p.prop.eq_two_or_odd.resolve_left hne
      refine Or.inr ⟨by omega, ?_, ?_⟩ <;> dsimp [toOdd] <;> rw [ite_eq_right hne] <;> omega
  have htoOdd_inj : Function.Injective toOdd := fun p₁ p₂ h ↦ by
    rcases htoOdd_spec p₁ with ⟨h2₁, _⟩ | ⟨_, _, _⟩ <;>
      rcases htoOdd_spec p₂ with ⟨h2₂, _⟩ | ⟨_, _, _⟩ <;>
      first | exact Subtype.ext (h2₁.trans h2₂.symm) | exact Subtype.ext (by omega)
  have hterm_eq : (fun p : Nat.Primes ↦ if 3 ≤ (p : ℕ) then (p : ℝ) ^ (-2 : ℝ) else 0) =
      tailOdd ∘ toOdd := funext fun p ↦ by
    rcases htoOdd_spec p with ⟨_, hz⟩ | ⟨h3, hge, heq⟩
    · simp [show ¬ 3 ≤ (p : ℕ) by omega, hz, tailOdd]
    · simp only [Function.comp_apply, ite_eq_left h3, tailOdd, ite_eq_left hge]
      rw [show 2 * (toOdd p : ℝ) + 1 = (p : ℝ) by exact_mod_cast heq,
        Real.rpow_neg (Nat.cast_nonneg _)]; norm_num
  rw [hterm_eq]; change (∑' p : Nat.Primes, tailOdd (toOdd p)) < 1 / 4
  refine (le_trans ?_ (le_rfl : ∑' m : ℕ, tailOdd m ≤ _)).trans_lt hodd_lt
  rw [← tsum_range tailOdd htoOdd_inj, _root_.tsum_subtype]
  refine (htail_sum.indicator (Set.range toOdd)).tsum_le_tsum (fun m ↦ ?_) htail_sum
  by_cases hm : m ∈ Set.range toOdd; · simp [hm]
  simp only [Set.indicator_of_notMem hm]; dsimp [tailOdd]; split_ifs <;> positivity

/-- Tail bound $\sum_{p \ge 3} p^{-\sigma} < 2^{-\sigma}$ for every $\sigma \ge 2$. -/
theorem primeZeta_tail_lt_two_rpow_neg {σ : ℝ} (hσ : 2 ≤ σ) :
    (∑' p : Nat.Primes, if 3 ≤ (p : ℕ) then (p : ℝ) ^ (-σ) else 0) < (2 : ℝ) ^ (-σ) := by
  have hsum2 : Summable (fun p : Nat.Primes ↦ if 3 ≤ (p : ℕ) then (p : ℝ) ^ (-2 : ℝ) else 0) :=
    (Real.summable_prime_rpow_neg_iff.mpr one_lt_two).of_nonneg_of_le
      (fun _ ↦ by split_ifs <;> positivity)
      (fun _ ↦ by split_ifs <;> first | exact le_rfl | positivity)
  have hle : ∀ p : Nat.Primes, (if 3 ≤ (p : ℕ) then (p : ℝ) ^ (-σ) else 0) ≤
      (4 * (2 : ℝ) ^ (-σ)) * (if 3 ≤ (p : ℕ) then (p : ℝ) ^ (-2 : ℝ) else 0) := fun p ↦ by
    split_ifs with hp; swap; · simp
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr p.prop.pos
    have hrpow := Real.rpow_le_rpow_of_exponent_ge (by positivity : 0 < (2 : ℝ) / p)
      ((div_le_one hp_pos).mpr (by exact_mod_cast (by omega : 2 ≤ (p : ℕ)))) hσ
    have h1 : (p : ℝ) ^ (-σ) = (2 : ℝ) ^ (-σ) * ((2 : ℝ) / p) ^ σ := by
      rw [Real.div_rpow (by norm_num) hp_pos.le, ← mul_div_assoc, ← Real.rpow_add (by norm_num),
        neg_add_cancel, Real.rpow_zero, one_div, Real.rpow_neg hp_pos.le]
    have h2 : ((2 : ℝ) / p) ^ (2 : ℝ) = 4 * (p : ℝ) ^ (-2 : ℝ) := by
      rw [Real.div_rpow (by norm_num) hp_pos.le, Real.rpow_neg hp_pos.le]; norm_num; ring
    exact h1.trans_le ((mul_le_mul_of_nonneg_left hrpow (by positivity)).trans_eq
      (by rw [h2]; ring))
  calc (∑' p : Nat.Primes, if 3 ≤ (p : ℕ) then (p : ℝ) ^ (-σ) else 0)
    _ ≤ (4 * (2 : ℝ) ^ (-σ)) *
        ∑' p : Nat.Primes, if 3 ≤ (p : ℕ) then (p : ℝ) ^ (-2 : ℝ) else 0 := by
        rw [← tsum_mul_left]
        exact ((hsum2.mul_left _).of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
          hle).tsum_le_tsum hle (hsum2.mul_left _)
    _ < (4 * (2 : ℝ) ^ (-σ)) * (1 / 4) :=
        mul_lt_mul_of_pos_left primeZeta_tail_two_lt (by positivity)
    _ = (2 : ℝ) ^ (-σ) := by ring

/-- Complex tail domination $\|\sum_{p \ge 3} p^{-s}\| < \|2^{-s}\|$ for $\mathrm{Re}(s) \ge 2$. -/
theorem norm_two_cpow_neg_gt_primeZeta_tail {s : ℂ} (hs : 2 ≤ s.re) :
    ‖∑' p : Nat.Primes, if 3 ≤ (p : ℕ) then (p : ℂ) ^ (-s) else 0‖ < ‖(2 : ℂ) ^ (-s)‖ := by
  have hsum_tail : Summable (fun p : Nat.Primes ↦
      ‖if 3 ≤ (p : ℕ) then (p : ℂ) ^ (-s) else 0‖) :=
    (Complex.summable_prime_cpow_neg_iff.mpr (by linarith)).norm.of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) (fun p ↦ by by_cases hp : 3 ≤ (p : ℕ) <;> simp [hp])
  have hnorm_eq : (fun p : Nat.Primes ↦ ‖if 3 ≤ (p : ℕ) then (p : ℂ) ^ (-s) else 0‖) =
      fun p : Nat.Primes ↦ if 3 ≤ (p : ℕ) then (p : ℝ) ^ (-s.re) else 0 := funext fun p ↦ by
    split_ifs; swap; · simp
    rw [← Complex.ofReal_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr p.prop.pos), Complex.neg_re]
  refine (norm_tsum_le_tsum_norm hsum_tail).trans_lt ?_
  rw [hnorm_eq, ← Complex.ofReal_ofNat, Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num),
    Complex.neg_re]
  exact primeZeta_tail_lt_two_rpow_neg hs

/-- Nonvanishing $P_1(s) \ne 0$ throughout the half-plane $\mathrm{Re}(s) \ge 2$. -/
theorem complexPrimeZeta_ne_zero_of_re_ge {s : ℂ} (hs : 2 ≤ s.re) :
    Complex.primeZeta s ≠ 0 := by
  have hsum : Summable (fun p : Nat.Primes ↦ (p : ℂ) ^ (-s)) :=
    Complex.summable_prime_cpow_neg_iff.mpr (by linarith)
  let p2 : Nat.Primes := mkPrime 2 Nat.prime_two
  have hsplit : Complex.primeZeta s =
      (2 : ℂ) ^ (-s) + ∑' p : Nat.Primes, if 3 ≤ (p : ℕ) then (p : ℂ) ^ (-s) else 0 := by
    rw [Complex.primeZeta_def, hsum.tsum_eq_add_tsum_ite p2]
    congr 1; refine tsum_congr fun p ↦ ?_; have hp2 := p.prop.two_le
    by_cases h : p = p2
    · subst h; simp [p2]
    · rw [ite_eq_right h, ite_eq_left (by
        have : (p : ℕ) ≠ 2 := fun hv ↦ h (Subtype.ext hv); omega : 3 ≤ (p : ℕ))]
  intro hz; rw [hsplit, add_eq_zero_iff_eq_neg] at hz
  have hlt := norm_two_cpow_neg_gt_primeZeta_tail hs
  rw [hz, norm_neg] at hlt; exact lt_irrefl _ hlt

end Papers.arxiv_2412_05991

end
