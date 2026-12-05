module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thi Thu Nguyen, "Goldbach representations
   with several primes", arXiv:2409.13368, https://arxiv.org/abs/2409.13368, DOI:
   https://doi.org/10.1016/j.jnt.2025.07.008. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Analytic.PolyaVinogradov
public import Papers.arxiv_2409_13368.Defs
public import Papers.arxiv_2409_13368.PrimeProgressions
public import Papers.arxiv_2409_13368.CesaroDecomposition
import Papers.arxiv_2409_13368.LandauPageProgressions
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaExplicitFormula
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Contour.Curve.Rectangle
import TauCeti.Analysis.Contour.Residue.Cycle
import TauCeti.Analysis.Contour.Residue.LogDeriv
import TauCeti.Analysis.Contour.Residue.SimplePole
import TauCeti.Analysis.Contour.Winding.Number.Rectangle
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Perron.Formula
import TauCeti.NumberTheory.LSeries.RiemannZeta.LogDerivNearOne

/-!
# Section 5 Omega Bounds, Difference Reduction, and Errata Disproofs

This module formalizes Section 5 of Thi Thu Nguyen, *Goldbach representations with several
primes* (`arXiv:2409.13368v1`, §5), together with unconditional ZFC disproofs of three
statement discrepancies in Section 5:

1. **Progression convolution lower bound & `G_2(n)` Omega bound
   (`sum_goldbachWeight_two_dvd_ge`, `exists_goldbachWeight_two_ge_log_log`,
   `not_isLittleO_goldbachWeight_two`)**:
   lower bound on `∑_{n ≤ 4x, q ∣ n} G_2(n)` by pairing complementary coprime residue classes
   `a` and `q - a`, yielding `G_2(n) = Ω(n log log n)` via the Landau–Page progression bound.
2. **Difference reduction & Theorem `\label{omega}` for `k = 2`
   (`exists_abs_goldbachZeroSum_natCast_sub_le`,
   `not_isLittleO_goldbachAverage_sub_of_not_isLittleO_weight`, `goldbachAverage_two_omega`,
   `goldbachAverage_two_omega_real`)**:
   using `G_k(n) = S_k(n) - S_k(n - 1)` and `H_k(n) - H_k(n - 1) = O_k(n^{k - 1})`, any
   `Ω(g)` bound for `G_k` with `n^{k - 1} = o(g(n))` and `g(n - 1) = O(g(n))` transfers to
   `S_k(n) - (n^k / k! + H_k(n))`, proving Theorem `\label{omega}` for `k = 2`.
3. **Sharp lower bounds for general `k ≥ 2` (`exists_goldbachWeight_ge_pow`,
   `not_isLittleO_goldbachWeight_pow`)**:
   the Bhowmik–Schlage-Puchta lower bound `G_k(n) = Ω_k(n^{k - 1})` for all `k ≥ 2`
   (paired with the unconditional upper bound `exists_goldbachWeight_le_of_three_le` in
   `PrimeProgressions`).
4. **Unconditional ZFC disproofs for Section 5 errata (`errata_k_ge_three_isLittleO`,
   `errata_line_1058_empty_multiples`, `errata_line_1058_psiMod_zero`,
   `errata_line_1058_primesLT_empty`, `errata_line_1062_not_coprime_sub`,
   `errata_line_1062_not_coprime_mod_sub`, `errata_line_1062_parity_obstruction`,
   `errata_line_1062_sum_G2_lt`)**:
   disproof of `G_k(n) = Ω(n^{k - 1} log log n)` for `k ≥ 3`, empty-multiples and vanishing
   progression obstructions when `q > 2 k x`, and parity obstructions when `2 ∣ q` and
   `Nat.Coprime b q`.

* **Source correspondence** (`arXiv:2409.13368v1`): Section 5 proof of **Theorem `\label{omega}`**
  (`k = 2`), first-difference reduction, and sharp `k ≥ 3` lower bound `G_k(n) = Ω_k(n^{k - 1})`.
* **Source discrepancies**: Section 5 pointwise claim `G_k(n) = Ω(n^{k - 1} log log n)` (`k ≥ 3`),
  full primorial modulus `∏_{p < x} p`, and arbitrary coprime `b` in the even-modulus binary
  progression inequality; see `README.md#formalization-notes`.

All statements are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

@[expose] public section

open Asymptotics Complex Filter Finset Real Set Topology
open scoped BigOperators ArithmeticFunction

namespace Papers.arxiv_2409_13368

/-! ### 1. Progression Convolution Lower Bound and `G_2(n)` Omega Bound -/

private lemma coprime_sub_of_coprime_of_lt {a q : ℕ} (haq : a < q) (hcop : Nat.Coprime a q) :
    Nat.Coprime (q - a) q := by
  refine Nat.coprime_of_dvd fun p hp hpd1 hpd2 ↦ hp.not_dvd_one ?_
  have hdvd_a : p ∣ a := by
    have hsub := Nat.dvd_sub hpd2 hpd1; rwa [Nat.sub_sub_self haq.le] at hsub
  exact hcop ▸ Nat.dvd_gcd hdvd_a hpd2

/-- Lower bound on `∑_{1 ≤ n ≤ 4x, q ∣ n} G_2(n)` by pairing complementary coprime residue classes
`a` and `q - a` modulo `q`. -/
theorem sum_goldbachWeight_two_dvd_ge {x : ℝ} (hx : 1 ≤ x) {q : ℕ} :
    ∑ a ∈ (Finset.range q).filter (fun a ↦ Nat.Coprime a q),
        Chebyshev.psiMod q (a : ZMod q) (2 * x) *
          Chebyshev.psiMod q ((q - a : ℕ) : ZMod q) (2 * x) ≤
      ∑ n ∈ (Finset.Icc 1 ⌊4 * x⌋₊).filter (fun n ↦ q ∣ n), goldbachWeight 2 n := by
  rcases q.eq_zero_or_pos with rfl | hq
  · simp only [Finset.range_zero, Finset.filter_empty, Finset.sum_empty]
    exact Finset.sum_nonneg fun _ _ ↦ goldbachWeight_nonneg 2 _
  have : NeZero q := ⟨hq.ne'⟩
  let A : Finset ℕ := (Finset.range q).filter (fun a ↦ Nat.Coprime a q)
  let I : Finset ℕ := Finset.Icc 1 ⌊2 * x⌋₊
  let N : Finset ℕ := (Finset.Icc 1 ⌊4 * x⌋₊).filter (fun n ↦ q ∣ n)
  let S : Finset (ℕ × ℕ × ℕ) :=
    (A ×ˢ (I ×ˢ I)).filter (fun t ↦ t.2.1 % q = t.1 % q ∧ t.2.2 % q = (q - t.1) % q)
  have hlhs :
      (∑ a ∈ A, Chebyshev.psiMod q (a : ZMod q) (2 * x) *
          Chebyshev.psiMod q ((q - a : ℕ) : ZMod q) (2 * x)) =
        ∑ t ∈ S, Λ t.2.1 * Λ t.2.2 := by
    have hterm : ∀ a ∈ A,
        Chebyshev.psiMod q (a : ZMod q) (2 * x) *
            Chebyshev.psiMod q ((q - a : ℕ) : ZMod q) (2 * x) =
          ∑ p ∈ (I ×ˢ I).filter (fun p : ℕ × ℕ ↦ p.1 % q = a % q ∧ p.2 % q = (q - a) % q),
            Λ p.1 * Λ p.2 := fun a _ ↦ by
      rw [Chebyshev.psiMod_def, Chebyshev.psiMod_def, Finset.sum_mul]
      simp_rw [Finset.mul_sum]; rw [← Finset.sum_product']
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext ⟨n₁, n₂⟩
      simp only [I, Finset.mem_product, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc,
        ZMod.natCast_eq_natCast_iff']
      omega
    rw [Finset.sum_congr rfl hterm]; dsimp only [A, S]
    calc ∑ a ∈ (Finset.range q).filter (fun a ↦ Nat.Coprime a q),
            ∑ p ∈ (I ×ˢ I).filter (fun p : ℕ × ℕ ↦ p.1 % q = a % q ∧ p.2 % q = (q - a) % q),
              Λ p.1 * Λ p.2
        = ∑ a ∈ (Finset.range q).filter (fun a ↦ Nat.Coprime a q), ∑ p ∈ I ×ˢ I,
            if p.1 % q = a % q ∧ p.2 % q = (q - a) % q then Λ p.1 * Λ p.2 else 0 :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_filter _ _
      _ = ∑ t ∈ (Finset.range q).filter (fun a ↦ Nat.Coprime a q) ×ˢ (I ×ˢ I),
            if t.2.1 % q = t.1 % q ∧ t.2.2 % q = (q - t.1) % q then Λ t.2.1 * Λ t.2.2 else 0 :=
          (Finset.sum_product' _ _ _).symm
      _ = ∑ t ∈ S, Λ t.2.1 * Λ t.2.2 := (Finset.sum_filter _ _).symm
  have hrhs :
      (∑ n ∈ N, goldbachWeight 2 n) =
        ∑ p ∈ N.sigma (fun n ↦ Finset.range (n + 1)), Λ p.2 * Λ (p.1 - p.2) := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [goldbachWeight_succ]; exact Finset.sum_congr rfl fun m _ ↦ by rw [goldbachWeight_one]
  let φ : ℕ × ℕ × ℕ → Σ n : ℕ, ℕ := fun t ↦ ⟨t.2.1 + t.2.2, t.2.1⟩
  have hmaps : ∀ t ∈ S, φ t ∈ N.sigma (fun n ↦ Finset.range (n + 1)) := by
    intro t ht
    rcases Finset.mem_filter.mp ht with ⟨htP, hmod₁, hmod₂⟩
    rcases Finset.mem_product.mp htP with ⟨ha, hnP⟩
    rcases Finset.mem_product.mp hnP with ⟨hn₁, hn₂⟩
    have haq : t.1 < q := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
    rcases Finset.mem_Icc.mp hn₁ with ⟨hn₁_1, hn₁_le⟩
    rcases Finset.mem_Icc.mp hn₂ with ⟨hn₂_1, hn₂_le⟩
    rw [Finset.mem_sigma]; dsimp only [φ]
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, ?_⟩, ?_⟩,
      Finset.mem_range.mpr (by omega)⟩
    · have hfl : (⌊2 * x⌋₊ : ℝ) ≤ 2 * x := Nat.floor_le (by linarith)
      have h1 : (t.2.1 : ℝ) ≤ (⌊2 * x⌋₊ : ℝ) := by exact_mod_cast hn₁_le
      have h2 : (t.2.2 : ℝ) ≤ (⌊2 * x⌋₊ : ℝ) := by exact_mod_cast hn₂_le
      exact Nat.le_floor (by push_cast; linarith)
    · rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, hmod₁, hmod₂, ← Nat.add_mod,
        Nat.add_sub_of_le haq.le, Nat.mod_self]
  have hinj : Set.InjOn φ (S : Set (ℕ × ℕ × ℕ)) := by
    intro t₁ ht₁ t₂ ht₂ heq
    have ha₁ : t₁.1 < q := Finset.mem_range.mp
      (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp ht₁).1).1).1
    have ha₂ : t₂.1 < q := Finset.mem_range.mp
      (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp ht₂).1).1).1
    have hfst : t₁.2.1 + t₁.2.2 = t₂.2.1 + t₂.2.2 := congrArg Sigma.fst heq
    have hsnd : t₁.2.1 = t₂.2.1 := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
    have ha_eq : t₁.1 = t₂.1 := by
      calc t₁.1 = t₁.1 % q := (Nat.mod_eq_of_lt ha₁).symm
        _ = t₁.2.1 % q := (Finset.mem_filter.mp ht₁).2.1.symm
        _ = t₂.2.1 % q := by rw [hsnd]
        _ = t₂.1 % q := (Finset.mem_filter.mp ht₂).2.1
        _ = t₂.1 := Nat.mod_eq_of_lt ha₂
    exact Prod.ext ha_eq (Prod.ext hsnd (by omega))
  rw [hlhs, hrhs]
  calc ∑ t ∈ S, Λ t.2.1 * Λ t.2.2
      = ∑ t ∈ S, Λ (φ t).2 * Λ ((φ t).1 - (φ t).2) :=
          Finset.sum_congr rfl fun t _ ↦ by dsimp only [φ]; rw [Nat.add_sub_cancel_left]
    _ = ∑ p ∈ S.image φ, Λ p.2 * Λ (p.1 - p.2) :=
          (Finset.sum_image (f := fun p : Σ n : ℕ, ℕ ↦ Λ p.2 * Λ (p.1 - p.2)) hinj).symm
    _ ≤ ∑ p ∈ N.sigma (fun n ↦ Finset.range (n + 1)), Λ p.2 * Λ (p.1 - p.2) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
            fun _ _ _ ↦ mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
              ArithmeticFunction.vonMangoldt_nonneg

private lemma log_log_four_mul_le {x : ℝ} (hx : Real.exp 2 ≤ x) :
    Real.log (Real.log (4 * x)) ≤ 2 * Real.log (Real.log x) := by
  have hexp2_gt4 : (4 : ℝ) < Real.exp 2 := by
    have h := pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9] : (2 : ℝ) < Real.exp 1)
      (by norm_num) (by decide : 2 ≠ 0)
    rw [← Real.exp_nat_mul] at h; norm_num at h; linarith
  have hx_pos : 0 < x := by linarith [Real.exp_pos 2]
  have hx_ge4 : (4 : ℝ) ≤ x := hexp2_gt4.le.trans hx
  have h2_le_lx : 2 ≤ Real.log x := (Real.le_log_iff_exp_le hx_pos).mpr hx
  have hl4x_pos : 0 < Real.log (4 * x) := Real.log_pos (by nlinarith)
  have hl4x : Real.log (4 * x) ≤ (Real.log x) ^ 2 := by
    calc Real.log (4 * x) ≤ Real.log (x ^ 2) := Real.log_le_log (by linarith) (by nlinarith)
      _ = 2 * Real.log x := by rw [Real.log_pow]; push_cast; ring
      _ ≤ (Real.log x) ^ 2 := by nlinarith
  exact (Real.log_le_log hl4x_pos hl4x).trans_eq (by rw [Real.log_pow]; push_cast; ring)

private lemma log_sq_four_mul_sq_le {M : ℕ} (hM : 2 ^ 24 ≤ M) :
    32 * (Real.log (4 * ((M : ℝ) ^ 2))) ^ 2 < (M : ℝ) := by
  have hM_r : (16777216 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith
  have h2M_pos : (0 : ℝ) < 2 * (M : ℝ) := by linarith
  have hlog_rpow : Real.log (2 * (M : ℝ)) ≤ 4 * (2 * (M : ℝ)) ^ (1 / 4 : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos h2M_pos (1 / 4 : ℝ))
    rw [Real.log_rpow h2M_pos] at h1; linarith
  have h4x_eq : Real.log (4 * ((M : ℝ) ^ 2)) = 2 * Real.log (2 * (M : ℝ)) := by
    rw [show 4 * ((M : ℝ) ^ 2) = (2 * (M : ℝ)) ^ 2 by ring, Real.log_pow]; push_cast; ring
  have hlog2M_nn : 0 ≤ Real.log (2 * (M : ℝ)) := Real.log_nonneg (by linarith)
  have hsq1 : (Real.log (4 * ((M : ℝ) ^ 2))) ^ 2 ≤ 64 * (2 * (M : ℝ)) ^ (1 / 2 : ℝ) := by
    rw [h4x_eq]
    calc (2 * Real.log (2 * (M : ℝ))) ^ 2
        ≤ (2 * (4 * (2 * (M : ℝ)) ^ (1 / 4 : ℝ))) ^ 2 := by gcongr
      _ = 64 * ((2 * (M : ℝ)) ^ (1 / 4 : ℝ)) ^ 2 := by ring
      _ = 64 * (2 * (M : ℝ)) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul h2M_pos.le]; norm_num
  have hrpow_lt : 2048 * (2 * (M : ℝ)) ^ (1 / 2 : ℝ) < (M : ℝ) := by
    refine lt_of_pow_lt_pow_left₀ 2 hM_pos.le ?_
    rw [mul_pow, ← Real.rpow_natCast ((2 * (M : ℝ)) ^ (1 / 2 : ℝ)) 2,
      ← Real.rpow_mul h2M_pos.le]
    norm_num; nlinarith
  linarith

/-- Pointwise Omega lower bound for `G_2(n)`: there exist `c > 0` and `N₀ : ℕ` such that for every
`M ≥ N₀`, there is an integer `n ≥ M` satisfying `c * n * log (log n) ≤ G_2(n)`. -/
theorem exists_goldbachWeight_two_ge_log_log :
    ∃ c > 0, ∃ N₀ : ℕ, ∀ M : ℕ, N₀ ≤ M →
      ∃ n : ℕ, M ≤ n ∧ c * (n : ℝ) * Real.log (Real.log n) ≤ goldbachWeight 2 n := by
  obtain ⟨c₀, hc₀, X₀, hX₀16, hprog⟩ := exists_page_primorial_psiMod_lower_bound
  let N₀ : ℕ := max (max ⌈X₀⌉₊ ⌈Real.exp 2⌉₊) (2 ^ 24)
  refine ⟨c₀ / 256, by positivity, N₀, fun M hM ↦ ?_⟩
  have hM_24 : 2 ^ 24 ≤ M := (le_max_right _ _).trans hM
  have hM_ge2 : (2 : ℝ) ≤ (M : ℝ) := by
    have : (16777216 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_24
    linarith
  let x : ℝ := (M : ℝ) ^ 2
  have hx_ge_M : (M : ℝ) ≤ x := by dsimp only [x]; nlinarith
  have hx_X₀ : X₀ ≤ x :=
    (Nat.le_of_ceil_le ((le_max_left _ _).trans ((le_max_left _ _).trans hM))).trans hx_ge_M
  have hx_exp : Real.exp 2 ≤ x :=
    (Nat.le_of_ceil_le ((le_max_right _ _).trans ((le_max_left _ _).trans hM))).trans hx_ge_M
  have hx16 : 16 ≤ x := hX₀16.trans hx_X₀
  obtain ⟨q, _, hq1, _, htot_ratio, hpsi_q⟩ := hprog x hx_X₀
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq1
  have htot_pos : (0 : ℝ) < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq1)
  have hratio_ge1 : 1 ≤ (q : ℝ) / (q.totient : ℝ) :=
    (one_le_div htot_pos).mpr (by exact_mod_cast Nat.totient_le q)
  let A : Finset ℕ := (Finset.range q).filter (fun a ↦ Nat.Coprime a q)
  have hA_card : (A.card : ℝ) = (q.totient : ℝ) := by
    have hA_eq : A = (Finset.range q).filter (fun a ↦ Nat.Coprime q a) := by
      ext a; simp only [A, Finset.mem_filter, Nat.coprime_comm]
    rw [hA_eq, ← Nat.totient_eq_card_coprime]
  have hsum_A :
      x ^ 2 / (4 * (q.totient : ℝ)) ≤
        ∑ a ∈ A, Chebyshev.psiMod q (a : ZMod q) (2 * x) *
          Chebyshev.psiMod q ((q - a : ℕ) : ZMod q) (2 * x) := by
    have hterm : ∀ a ∈ A,
        (x / (2 * (q.totient : ℝ))) ^ 2 ≤
          Chebyshev.psiMod q (a : ZMod q) (2 * x) *
            Chebyshev.psiMod q ((q - a : ℕ) : ZMod q) (2 * x) := fun a ha ↦ by
      rcases Finset.mem_filter.mp ha with ⟨haq, hcop⟩
      rw [sq]
      exact mul_le_mul (hpsi_q a hcop)
        (hpsi_q (q - a) (coprime_sub_of_coprime_of_lt (Finset.mem_range.mp haq) hcop))
        (by positivity) (Chebyshev.psiMod_nonneg _ _ _)
    calc x ^ 2 / (4 * (q.totient : ℝ))
        = (A.card : ℝ) * (x / (2 * (q.totient : ℝ))) ^ 2 := by
            rw [hA_card]; field_simp [htot_pos.ne']; ring
      _ ≤ ∑ a ∈ A, Chebyshev.psiMod q (a : ZMod q) (2 * x) *
            Chebyshev.psiMod q ((q - a : ℕ) : ZMod q) (2 * x) := by
            rw [← nsmul_eq_mul]; exact Finset.card_nsmul_le_sum A _ _ hterm
  have hsum_N := hsum_A.trans (sum_goldbachWeight_two_dvd_ge (by linarith))
  let N : Finset ℕ := (Finset.Icc 1 ⌊4 * x⌋₊).filter (fun n ↦ q ∣ n)
  have hN_card : (N.card : ℝ) ≤ 4 * x / (q : ℝ) := by
    have hsub : N ⊆ (Finset.Icc 1 (⌊4 * x⌋₊ / q)).image (fun r ↦ q * r) := by
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hnI, hqn⟩
      rcases Finset.mem_Icc.mp hnI with ⟨hn1, hn_fl⟩
      exact Finset.mem_image.mpr ⟨n / q, Finset.mem_Icc.mpr
        ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hqn) hq1, Nat.div_le_div_right hn_fl⟩,
        Nat.mul_div_cancel' hqn⟩
    have h1 : (N.card : ℝ) ≤ ((⌊4 * x⌋₊ / q : ℕ) : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans
        (Finset.card_image_le.trans (by rw [Nat.card_Icc, Nat.add_sub_cancel]))
    have h2 : ((⌊4 * x⌋₊ / q : ℕ) : ℝ) ≤ (⌊4 * x⌋₊ : ℝ) / (q : ℝ) :=
      (le_div_iff₀ hq_pos).mpr (by exact_mod_cast Nat.div_mul_le_self ⌊4 * x⌋₊ q)
    exact h1.trans (h2.trans (div_le_div_of_nonneg_right (Nat.floor_le (by linarith)) hq_pos.le))
  let B : ℝ := (x / 32) * ((q : ℝ) / (q.totient : ℝ))
  have hB_pos : 0 < B := by dsimp only [B]; positivity
  have hex_n : ∃ n ∈ N, B < goldbachWeight 2 n := by
    by_contra! hall
    have h1 : ∑ n ∈ N, goldbachWeight 2 n ≤ (N.card : ℝ) * B := by
      rw [← nsmul_eq_mul]; exact Finset.sum_le_card_nsmul N _ B hall
    have h2 : (N.card : ℝ) * B ≤ x ^ 2 / (8 * (q.totient : ℝ)) :=
      (mul_le_mul_of_nonneg_right hN_card hB_pos.le).trans_eq
        (by dsimp only [B]; field_simp [hq_pos.ne', htot_pos.ne']; ring)
    have hlt : x ^ 2 / (8 * (q.totient : ℝ)) < x ^ 2 / (4 * (q.totient : ℝ)) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_pos_of_pos (by linarith : 0 < x)]
    linarith [hsum_N.trans (h1.trans h2)]
  obtain ⟨n, hnN, hnB⟩ := hex_n
  rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hnN).1 with ⟨hn1, hn_fl⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hn_le_4x : (n : ℝ) ≤ 4 * x :=
    (by exact_mod_cast hn_fl : (n : ℝ) ≤ ⌊4 * x⌋₊).trans (Nat.floor_le (by linarith))
  have hMn : M ≤ n := by
    by_contra! hn_lt_M
    have hn_lt_Mr : (n : ℝ) < (M : ℝ) := by exact_mod_cast hn_lt_M
    have hG2_up : goldbachWeight 2 n ≤ (n : ℝ) * (Real.log (4 * x)) ^ 2 := by
      have h1 := goldbachWeight_le (by decide : 1 ≤ 2) hn1
      simp only [Nat.reduceSub, pow_one] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast hn1))
          (Real.log_le_log hn_pos hn_le_4x) 2) hn_pos.le)
    have hG2_lt : goldbachWeight 2 n < (M : ℝ) * (Real.log (4 * x)) ^ 2 :=
      hG2_up.trans_lt
        (mul_lt_mul_of_pos_right hn_lt_Mr (sq_pos_of_pos (Real.log_pos (by linarith))))
    have hB_ge : (M : ℝ) * (Real.log (4 * x)) ^ 2 ≤ B := by
      have h1 : (M : ℝ) * (Real.log (4 * x)) ^ 2 ≤ x / 32 := by
        dsimp only [x]; have hsq := log_sq_four_mul_sq_le hM_24; nlinarith
      exact h1.trans (le_mul_of_one_le_right (by positivity) hratio_ge1)
    linarith
  have hn16 : (16 : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast ((by decide : 16 ≤ 2 ^ 24).trans hM_24).trans hMn
  have hll_le : Real.log (Real.log (n : ℝ)) ≤ 2 * Real.log (Real.log x) := by
    have hln16 : 2 < Real.log 16 := by
      have : Real.exp 2 < 16 := by
        have h := pow_lt_pow_left₀ (by linarith [Real.exp_one_lt_d9] : Real.exp 1 < 4)
          (Real.exp_pos 1).le (by decide : 2 ≠ 0)
        rw [← Real.exp_nat_mul] at h; norm_num at h; linarith
      simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 2) this
    have hln_gt2 : 2 < Real.log (n : ℝ) := hln16.trans_le (Real.log_le_log (by norm_num) hn16)
    exact (Real.log_le_log (by linarith) (Real.log_le_log hn_pos hn_le_4x)).trans
      (log_log_four_mul_le hx_exp)
  have hll_x_nn : 0 ≤ Real.log (Real.log x) := by
    have h2_le_lx : 2 ≤ Real.log x := (Real.le_log_iff_exp_le (by linarith)).mpr hx_exp
    exact Real.log_nonneg (by linarith)
  refine ⟨n, hMn, ?_⟩
  calc (c₀ / 256) * (n : ℝ) * Real.log (Real.log (n : ℝ))
      ≤ (c₀ / 256) * (4 * x) * (2 * Real.log (Real.log x)) := by
        have : (c₀ / 256) * (n : ℝ) ≤ (c₀ / 256) * (4 * x) := by gcongr
        have : 0 ≤ (c₀ / 256) * (n : ℝ) := by positivity
        nlinarith
    _ = (x / 32) * (c₀ * Real.log (Real.log x)) := by ring
    _ ≤ (x / 32) * ((q : ℝ) / (q.totient : ℝ)) := by gcongr
    _ ≤ goldbachWeight 2 n := hnB.le

/-- `G_2(n)` is not `o(n log log n)`. -/
theorem not_isLittleO_goldbachWeight_two :
    ¬ (fun n : ℕ ↦ goldbachWeight 2 n) =o[Filter.atTop]
        (fun n : ℕ ↦ (n : ℝ) * Real.log (Real.log n)) := by
  intro ho
  obtain ⟨c, hc, N₀, hN₀⟩ := exists_goldbachWeight_two_ge_log_log
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (ho.def (half_pos hc))
  obtain ⟨n, hnM, hgn⟩ := hN₀ (max (max N₀ N₁) 16) ((le_max_left _ _).trans (le_max_left _ _))
  have hn16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_right _ _).trans hnM
  have hexp1 : Real.exp 1 < (16 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have hll_pos : 0 < Real.log (Real.log (n : ℝ)) :=
    Real.log_pos ((Real.lt_log_iff_exp_lt (by linarith)).mpr (by linarith))
  have hbd := hN₁ n (((le_max_right _ _).trans (le_max_left _ _)).trans hnM)
  rw [Real.norm_of_nonneg (goldbachWeight_nonneg 2 n),
    Real.norm_of_nonneg (by positivity)] at hbd
  set P : ℝ := (n : ℝ) * Real.log (Real.log (n : ℝ))
  have hgn' : c * P ≤ goldbachWeight 2 n := by dsimp only [P]; linarith
  have hbd' : goldbachWeight 2 n ≤ (c / 2) * P := by dsimp only [P]; linarith
  have hP_pos : 0 < P := by dsimp only [P]; positivity
  nlinarith

/-! ### 2. Difference Reduction and Omega Bound for `k = 2` -/

private lemma natCast_pow_sub_pred_pow_le {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    |(n : ℝ) ^ k / (k.factorial : ℝ) - ((n - 1 : ℕ) : ℝ) ^ k / (k.factorial : ℝ)| ≤
      ((k : ℝ) / (k.factorial : ℝ)) * (n : ℝ) ^ (k - 1) := by
  have hn_eq : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast Nat.sub_add_cancel hn
  have h0_le : (0 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hle_n : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by linarith
  have hdiff_nn : 0 ≤ (n : ℝ) ^ k - ((n - 1 : ℕ) : ℝ) ^ k :=
    sub_nonneg.mpr (pow_le_pow_left₀ h0_le hle_n k)
  have hgeom : (n : ℝ) ^ k - ((n - 1 : ℕ) : ℝ) ^ k =
      ∑ i ∈ Finset.range k, (n : ℝ) ^ i * ((n - 1 : ℕ) : ℝ) ^ (k - 1 - i) := by
    have h := geom_sum₂_mul (n : ℝ) ((n - 1 : ℕ) : ℝ) k
    rw [show (n : ℝ) - ((n - 1 : ℕ) : ℝ) = 1 by linarith, mul_one] at h; exact h.symm
  have hsum_le : (n : ℝ) ^ k - ((n - 1 : ℕ) : ℝ) ^ k ≤ (k : ℝ) * (n : ℝ) ^ (k - 1) := by
    rw [hgeom]
    calc ∑ i ∈ Finset.range k, (n : ℝ) ^ i * ((n - 1 : ℕ) : ℝ) ^ (k - 1 - i)
        ≤ ∑ _i ∈ Finset.range k, (n : ℝ) ^ (k - 1) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hik : i ≤ k - 1 := Nat.le_pred_of_lt (Finset.mem_range.mp hi)
          exact (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ h0_le hle_n _) (by positivity)).trans_eq
            (by rw [← pow_add, show i + (k - 1 - i) = k - 1 by omega])
      _ = (k : ℝ) * (n : ℝ) ^ (k - 1) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [← sub_div, abs_div, abs_of_nonneg hdiff_nn,
    abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos k))]
  exact (div_le_div_of_nonneg_right hsum_le (Nat.cast_nonneg _)).trans_eq (by ring)

/-- First-difference reduction: if `g : ℕ → ℝ` dominates `n^{k - 1}` asymptotically
(`n^{k - 1} = o(g(n))`), satisfies `g(n - 1) = O(g(n))`, and `G_k(n)` is not `o(g(n))`, then
`S_k(n) - (n^k / k! + H_k(n))` is not `o(g(n))`. -/
theorem not_isLittleO_goldbachAverage_sub_of_not_isLittleO_weight {k : ℕ} (hk : 2 ≤ k)
    {g : ℕ → ℝ} (hg : (fun n : ℕ ↦ (n : ℝ) ^ (k - 1)) =o[Filter.atTop] g)
    (hg_shift : (fun n : ℕ ↦ g (n - 1)) =O[Filter.atTop] g)
    (hG : ¬ (fun n : ℕ ↦ goldbachWeight k n) =o[Filter.atTop] g) :
    ¬ (fun n : ℕ ↦ goldbachAverage k (n : ℝ) -
        ((n : ℝ) ^ k / (k.factorial : ℝ) + goldbachZeroSum k (n : ℝ))) =o[Filter.atTop] g := by
  intro hE; apply hG
  let E : ℕ → ℝ := fun n ↦
    goldbachAverage k (n : ℝ) - ((n : ℝ) ^ k / (k.factorial : ℝ) + goldbachZeroSum k (n : ℝ))
  let M_diff : ℕ → ℝ := fun n ↦
    ((n : ℝ) ^ k / (k.factorial : ℝ) - ((n - 1 : ℕ) : ℝ) ^ k / (k.factorial : ℝ)) +
      (goldbachZeroSum k (n : ℝ) - goldbachZeroSum k ((n - 1 : ℕ) : ℝ))
  obtain ⟨C_H, _, hH⟩ := exists_abs_goldbachZeroSum_natCast_sub_le hk
  have hM_bigO : M_diff =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ (k - 1)) := by
    refine Asymptotics.isBigO_iff.mpr ⟨(k : ℝ) / (k.factorial : ℝ) + C_H, ?_⟩
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn2
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
    have hp := natCast_pow_sub_pred_pow_le (by omega : 1 ≤ k) (by omega : 1 ≤ n)
    have hz := hH hn2; dsimp only [M_diff]
    exact (abs_add_le _ _).trans ((add_le_add hp hz).trans_eq (by ring))
  have hE_shift : (fun n : ℕ ↦ E (n - 1)) =o[Filter.atTop] g :=
    (hE.comp_tendsto (Filter.tendsto_sub_atTop_nat 1)).trans_isBigO hg_shift
  refine ((hE.sub hE_shift).add (hM_bigO.trans_isLittleO hg)).congr' ?_ EventuallyEq.rfl
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn2
  dsimp only [Pi.add_apply, Pi.sub_apply, E, M_diff]
  have := goldbachAverage_natCast_sub k (by omega : 1 ≤ n); linarith

/-- Unconditional Omega bound for `k = 2`:
`S_2(n) - (n^2 / 2 + H_2(n))` is not `o(n log log n)`. -/
theorem goldbachAverage_two_omega :
    ¬ (fun n : ℕ ↦ goldbachAverage 2 (n : ℝ) -
        ((n : ℝ) ^ 2 / 2 + goldbachZeroSum 2 (n : ℝ))) =o[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) * Real.log (Real.log n)) := by
  let g : ℕ → ℝ := fun n ↦ (n : ℝ) * Real.log (Real.log n)
  have hg_mono : ∀ n : ℕ, 5 ≤ n → 0 < g (n - 1) ∧ g (n - 1) ≤ g n := by
    intro n hn5
    have hn1_ge4 : (4 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ n - 1)
    have hn_ge : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
    have hexp1 : Real.exp 1 < (4 : ℝ) := by linarith [Real.exp_one_lt_d9]
    have hln1_gt1 : 1 < Real.log ((n - 1 : ℕ) : ℝ) :=
      (Real.lt_log_iff_exp_lt (by linarith)).mpr (by linarith)
    have hln1_pos : 0 < Real.log ((n - 1 : ℕ) : ℝ) := by linarith
    have hll_pos : 0 < Real.log (Real.log ((n - 1 : ℕ) : ℝ)) := Real.log_pos hln1_gt1
    have hll_le : Real.log (Real.log ((n - 1 : ℕ) : ℝ)) ≤ Real.log (Real.log (n : ℝ)) :=
      Real.log_le_log hln1_pos (Real.log_le_log (by linarith) hn_ge)
    dsimp only [g]
    exact ⟨by positivity, mul_le_mul hn_ge hll_le hll_pos.le (by linarith)⟩
  have hg : (fun n : ℕ ↦ (n : ℝ) ^ (2 - 1)) =o[Filter.atTop] g := by
    rw [Asymptotics.isLittleO_iff]; intro ε hε
    filter_upwards
        [Filter.eventually_ge_atTop (max 5 ⌈Real.exp (Real.exp ε⁻¹)⌉₊)] with n hn
    have hn5 : 5 ≤ n := (le_max_left _ _).trans hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hexp_le : Real.exp (Real.exp ε⁻¹) ≤ (n : ℝ) :=
      Nat.le_of_ceil_le ((le_max_right _ _).trans hn)
    have hll_ge : ε⁻¹ ≤ Real.log (Real.log (n : ℝ)) := by
      have h1 := (Real.le_log_iff_exp_le hn_pos).mpr hexp_le
      exact (Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos _) h1)).mpr h1
    have h1_le : 1 ≤ ε * Real.log (Real.log (n : ℝ)) :=
      (mul_inv_cancel₀ hε.ne').symm.trans_le (mul_le_mul_of_nonneg_left hll_ge hε.le)
    have hg_pos : 0 < g n := lt_of_lt_of_le (hg_mono n hn5).1 (hg_mono n hn5).2
    norm_num; rw [abs_of_nonneg hg_pos.le]; dsimp only [g]; nlinarith
  have hg_shift : (fun n : ℕ ↦ g (n - 1)) =O[Filter.atTop] g := by
    refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
    filter_upwards [Filter.eventually_ge_atTop 5] with n hn5
    obtain ⟨hpos, hle⟩ := hg_mono n hn5
    rw [Real.norm_of_nonneg hpos.le, Real.norm_of_nonneg (hpos.trans_le hle).le, one_mul]; exact hle
  simpa only [Nat.factorial_two, Nat.cast_ofNat] using
    not_isLittleO_goldbachAverage_sub_of_not_isLittleO_weight
      (by decide : 2 ≤ 2) hg hg_shift not_isLittleO_goldbachWeight_two

/-- Continuous-variable unconditional Omega bound for `k = 2`:
`S_2(X) - (X^2 / 2 + H_2(X))` is not `o(X log log X)` as `X → ∞`. -/
theorem goldbachAverage_two_omega_real :
    ¬ (fun X : ℝ ↦ goldbachAverage 2 X - (X ^ 2 / 2 + goldbachZeroSum 2 X)) =o[Filter.atTop]
      (fun X : ℝ ↦ X * Real.log (Real.log X)) := by
  intro ho
  exact goldbachAverage_two_omega (ho.comp_tendsto tendsto_natCast_atTop_atTop)

/-! ### 3. Sharp Lower Bounds for `k ≥ 2` (`Ω(n^{k - 1})`) -/

private lemma sum_Icc_mul_goldbachWeight_ge_psi_pow {k : ℕ} (hk : 1 ≤ k) (x : ℕ) :
    (Chebyshev.psi (x : ℝ)) ^ k ≤ ∑ n ∈ Finset.Icc 1 (k * x), goldbachWeight k n := by
  induction k, hk using Nat.le_induction with
  | base =>
    simp only [pow_one, one_mul, goldbachWeight_one, Chebyshev.psi, Nat.floor_natCast]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun n hn ↦ ?_) fun _ _ _ ↦
      ArithmeticFunction.vonMangoldt_nonneg
    rcases Finset.mem_Ioc.mp hn with ⟨_, h2⟩; exact Finset.mem_Icc.mpr ⟨by omega, h2⟩
  | succ m hm ih =>
    let I_m := Finset.Icc 1 (m * x); let I_1 := Finset.Icc 1 x; let N := Finset.Icc 1 ((m + 1) * x)
    let φ : ℕ × ℕ → Σ n : ℕ, ℕ := fun p ↦ ⟨p.1 + p.2, p.1⟩
    have hmaps : ∀ p ∈ I_m ×ˢ I_1, φ p ∈ N.sigma (fun n ↦ Finset.range (n + 1)) := by
      intro p hp
      rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
      rcases Finset.mem_Icc.mp hp1 with ⟨_, h1b⟩; rcases Finset.mem_Icc.mp hp2 with ⟨_, h2b⟩
      rw [Finset.mem_sigma]; dsimp only [φ]
      exact ⟨Finset.mem_Icc.mpr ⟨by omega, by nlinarith⟩, Finset.mem_range.mpr (by omega)⟩
    have hinj : Set.InjOn φ ((I_m ×ˢ I_1 : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
      intro p₁ _ p₂ _ heq
      have hfst : p₁.1 + p₁.2 = p₂.1 + p₂.2 := congrArg Sigma.fst heq
      have hsnd : p₁.1 = p₂.1 := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
      exact Prod.ext hsnd (by omega)
    have hpsi_eq : Chebyshev.psi (x : ℝ) = ∑ r ∈ I_1, Λ r := by
      rw [Chebyshev.psi, Nat.floor_natCast]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext r; simp only [Finset.mem_Ioc, Finset.mem_Icc, I_1]; omega
    calc (Chebyshev.psi (x : ℝ)) ^ (m + 1)
        = (Chebyshev.psi (x : ℝ)) ^ m * Chebyshev.psi (x : ℝ) := pow_succ _ m
      _ ≤ (∑ a ∈ I_m, goldbachWeight m a) * (∑ r ∈ I_1, Λ r) := by
          rw [← hpsi_eq]; exact mul_le_mul_of_nonneg_right ih (Chebyshev.psi_nonneg _)
      _ = ∑ p ∈ I_m ×ˢ I_1, goldbachWeight m (φ p).2 * Λ ((φ p).1 - (φ p).2) := by
          rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]; rw [← Finset.sum_product']
          exact Finset.sum_congr rfl fun p _ ↦ by dsimp only [φ]; rw [Nat.add_sub_cancel_left]
      _ = ∑ q ∈ (I_m ×ˢ I_1).image φ, goldbachWeight m q.2 * Λ (q.1 - q.2) :=
          (Finset.sum_image (f := fun q : Σ n : ℕ, ℕ ↦ goldbachWeight m q.2 * Λ (q.1 - q.2))
            hinj).symm
      _ ≤ ∑ q ∈ N.sigma (fun n ↦ Finset.range (n + 1)), goldbachWeight m q.2 * Λ (q.1 - q.2) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
            fun _ _ _ ↦ mul_nonneg (goldbachWeight_nonneg m _) ArithmeticFunction.vonMangoldt_nonneg
      _ = ∑ n ∈ N, goldbachWeight (m + 1) n := by
          rw [Finset.sum_sigma]; exact Finset.sum_congr rfl fun n _ ↦ (goldbachWeight_succ m n).symm

private lemma sum_Icc_goldbachWeight_le_psi_pow {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    (∑ n ∈ Finset.Icc 1 m, goldbachWeight k n) ≤ (Chebyshev.psi (m : ℝ)) ^ k := by
  have hpsi_eq : Chebyshev.psi (m : ℝ) = ∑ r ∈ Finset.Icc 1 m, Λ r := by
    rw [Chebyshev.psi, Nat.floor_natCast]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext r; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
  induction k, hk using Nat.le_induction with
  | base => rw [pow_one, hpsi_eq]; exact (Finset.sum_congr rfl fun n _ ↦ goldbachWeight_one n).le
  | succ k hk ih =>
    let I := Finset.Icc 1 m; let D := I.sigma (fun n ↦ Finset.range (n + 1))
    let ψ : (Σ n : ℕ, ℕ) → ℕ × ℕ := fun p ↦ (p.2, p.1 - p.2)
    have hD_eq : (∑ n ∈ I, goldbachWeight (k + 1) n) =
        ∑ p ∈ D.filter (fun p ↦ 1 ≤ p.2 ∧ 1 ≤ p.1 - p.2), goldbachWeight k p.2 * Λ (p.1 - p.2) := by
      dsimp only [D]; rw [Finset.sum_filter, Finset.sum_sigma]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [goldbachWeight_succ]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases ha : 1 ≤ a ∧ 1 ≤ n - a
      · simp [ha]
      · simp only [ha, ↓reduceIte]
        rcases eq_or_ne a 0 with rfl | ha0
        · rw [goldbachWeight_zero_right (by omega : 1 ≤ k), zero_mul]
        · have hna : n - a = 0 := by omega
          simp [hna, ArithmeticFunction.map_zero]
    have hmaps : ∀ p ∈ D.filter (fun p ↦ 1 ≤ p.2 ∧ 1 ≤ p.1 - p.2), ψ p ∈ I ×ˢ I := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpD, hp2, hsub⟩
      rcases Finset.mem_sigma.mp hpD with ⟨hp1, hrange⟩
      have hp1_le : p.1 ≤ m := (Finset.mem_Icc.mp hp1).2
      have hp2_le : p.2 ≤ p.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hrange)
      exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hp2, hp2_le.trans hp1_le⟩,
        Finset.mem_Icc.mpr ⟨hsub, (Nat.sub_le p.1 p.2).trans hp1_le⟩⟩
    have hinj : Set.InjOn ψ ((D.filter (fun p ↦ 1 ≤ p.2 ∧ 1 ≤ p.1 - p.2)) : Set (Σ n : ℕ, ℕ)) := by
      intro p₁ hp₁ p₂ hp₂ heq
      have h1_le : p₁.2 ≤ p₁.1 :=
        Nat.lt_succ_iff.mp
          (Finset.mem_range.mp (Finset.mem_sigma.mp (Finset.mem_filter.mp hp₁).1).2)
      have h2_le : p₂.2 ≤ p₂.1 :=
        Nat.lt_succ_iff.mp
          (Finset.mem_range.mp (Finset.mem_sigma.mp (Finset.mem_filter.mp hp₂).1).2)
      have hsnd : p₁.2 = p₂.2 := congrArg Prod.fst heq
      have hsub : p₁.1 - p₁.2 = p₂.1 - p₂.2 := congrArg Prod.snd heq
      have hfst : p₁.1 = p₂.1 := by omega
      rcases p₁ with ⟨a₁, b₁⟩; rcases p₂ with ⟨a₂, b₂⟩; dsimp at hfst hsnd; subst hfst hsnd; rfl
    calc ∑ n ∈ I, goldbachWeight (k + 1) n
        = ∑ q ∈ (D.filter (fun p ↦ 1 ≤ p.2 ∧ 1 ≤ p.1 - p.2)).image ψ,
            goldbachWeight k q.1 * Λ q.2 := by rw [hD_eq, Finset.sum_image hinj]
      _ ≤ ∑ q ∈ I ×ˢ I, goldbachWeight k q.1 * Λ q.2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
            fun _ _ _ ↦ mul_nonneg (goldbachWeight_nonneg k _) ArithmeticFunction.vonMangoldt_nonneg
      _ = (∑ a ∈ I, goldbachWeight k a) * (∑ b ∈ I, Λ b) := by
          rw [Finset.sum_product, Finset.sum_mul]; simp_rw [Finset.mul_sum]
      _ ≤ (Chebyshev.psi (m : ℝ)) ^ k * Chebyshev.psi (m : ℝ) := by
          rw [← hpsi_eq]; exact mul_le_mul_of_nonneg_right ih (Chebyshev.psi_nonneg _)
      _ = (Chebyshev.psi (m : ℝ)) ^ (k + 1) := (pow_succ _ k).symm

/-- **Pointwise Bhowmik–Schlage-Puchta `Ω_k(n^{k - 1})` lower bound**: for every `k ≥ 2`, there
exists `c_k > 0` such that for every `M : ℕ`, there is `n ≥ M` with
`c_k n^{k - 1} ≤ G_k(n)`. -/
theorem exists_goldbachWeight_ge_pow {k : ℕ} (hk : 2 ≤ k) :
    ∃ c > 0, ∀ M : ℕ, ∃ n : ℕ, M ≤ n ∧ c * (n : ℝ) ^ (k - 1) ≤ goldbachWeight k n := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  let δ : ℝ := Real.log 2 / (2 * (Real.log 4 + 4))
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hδ_lt1 : δ < 1 := by
    dsimp only [δ]; rw [div_lt_one (by positivity)]
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≤ 4); linarith
  let c : ℝ := (Real.log 2) ^ k / (4 * (k : ℝ) ^ k)
  refine ⟨c, by dsimp only [c]; positivity, fun M ↦ ?_⟩
  let x : ℕ := max (max ⌈(M : ℝ) / δ⌉₊ 7) ⌈δ⁻¹⌉₊
  have hx7 : 7 ≤ x := (le_max_right _ _).trans (le_max_left _ _)
  have hx_pos : (0 : ℝ) < (x : ℝ) := Nat.cast_pos.mpr (by omega)
  have hx_inv : δ⁻¹ ≤ (x : ℝ) := Nat.le_of_ceil_le (le_max_right _ _)
  have hM_div : (M : ℝ) / δ ≤ (x : ℝ) :=
    Nat.le_of_ceil_le ((le_max_left _ _).trans (le_max_left _ _))
  let m : ℕ := ⌊δ * (x : ℝ)⌋₊
  have hm1 : 1 ≤ m := Nat.le_floor
    ((by push_cast; exact (mul_inv_cancel₀ hδ_pos.ne').symm : ((1 : ℕ) : ℝ) = δ * δ⁻¹).trans_le
      (mul_le_mul_of_nonneg_left hx_inv hδ_pos.le))
  have hm_le_r : (m : ℝ) ≤ δ * (x : ℝ) := Nat.floor_le (by positivity)
  have hm_lt_x : m < x :=
    Nat.cast_lt.mp (hm_le_r.trans_lt (mul_lt_of_lt_one_left hx_pos hδ_lt1))
  have htotal : ((x : ℝ) * Real.log 2) ^ k ≤ ∑ n ∈ Finset.Icc 1 (k * x), goldbachWeight k n :=
    (pow_le_pow_left₀ (by positivity) (Chebyshev.psi_ge_of_seven_le hx7) k).trans
      (sum_Icc_mul_goldbachWeight_ge_psi_pow (by omega : 1 ≤ k) x)
  have hhead : (∑ n ∈ Finset.Icc 1 m, goldbachWeight k n) ≤
      (1 / 2 : ℝ) * ((x : ℝ) * Real.log 2) ^ k := by
    have h1 := sum_Icc_goldbachWeight_le_psi_pow (by omega : 1 ≤ k) m
    have h2 : Chebyshev.psi (m : ℝ) ≤ (Real.log 4 + 4) * (m : ℝ) :=
      Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg m)
    have h3 : (Real.log 4 + 4) * (m : ℝ) ≤ ((x : ℝ) * Real.log 2) / 2 :=
      (mul_le_mul_of_nonneg_left hm_le_r (by positivity)).trans_eq
        (by dsimp only [δ]; field_simp [(by positivity : Real.log 4 + 4 ≠ 0)])
    have h4 : (((x : ℝ) * Real.log 2) / 2) ^ k ≤ (1 / 2 : ℝ) * ((x : ℝ) * Real.log 2) ^ k := by
      rw [div_pow]
      have h2k : (2 : ℝ) ≤ (2 : ℝ) ^ k :=
        (pow_one (2 : ℝ)).symm.trans_le (pow_le_pow_right₀ (by norm_num) (by omega))
      exact (div_le_div_of_nonneg_left (by positivity) (by norm_num) h2k).trans_eq (by ring)
    exact h1.trans ((pow_le_pow_left₀ (Chebyshev.psi_nonneg _) (h2.trans h3) k).trans h4)
  have hx_le_kx : x ≤ k * x := Nat.le_mul_of_pos_left x (by omega)
  have hsplit : Finset.Icc 1 (k * x) = Finset.Icc 1 m ∪ Finset.Icc (m + 1) (k * x) := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 m) (Finset.Icc (m + 1) (k * x)) :=
    Finset.disjoint_left.mpr fun n h1 h2 ↦ by rw [Finset.mem_Icc] at h1 h2; omega
  have htail : (1 / 2 : ℝ) * ((x : ℝ) * Real.log 2) ^ k ≤
      ∑ n ∈ Finset.Icc (m + 1) (k * x), goldbachWeight k n := by
    rw [hsplit, Finset.sum_union hdisj] at htotal; linarith
  have hcard_le : ((Finset.Icc (m + 1) (k * x)).card : ℝ) ≤ (k : ℝ) * (x : ℝ) := by
    rw [Nat.card_Icc]; exact_mod_cast (by omega : k * x + 1 - (m + 1) ≤ k * x)
  let B : ℝ := ((Real.log 2) ^ k / (4 * (k : ℝ))) * (x : ℝ) ^ (k - 1)
  have hB_pos : 0 < B := by dsimp only [B]; positivity
  have hex_n : ∃ n ∈ Finset.Icc (m + 1) (k * x), B ≤ goldbachWeight k n := by
    by_contra! hall
    have h1 : ∑ n ∈ Finset.Icc (m + 1) (k * x), goldbachWeight k n ≤
        ((Finset.Icc (m + 1) (k * x)).card : ℝ) * B := by
      rw [← nsmul_eq_mul]; exact Finset.sum_le_card_nsmul _ _ B fun n hn ↦ (hall n hn).le
    have h2 : ((Finset.Icc (m + 1) (k * x)).card : ℝ) * B ≤ ((k : ℝ) * (x : ℝ)) * B :=
      mul_le_mul_of_nonneg_right hcard_le hB_pos.le
    have h3 : ((k : ℝ) * (x : ℝ)) * B = (1 / 4 : ℝ) * ((x : ℝ) * Real.log 2) ^ k := by
      dsimp only [B]; have hk_ne : (k : ℝ) ≠ 0 := by positivity
      calc ((k : ℝ) * (x : ℝ)) * (((Real.log 2) ^ k / (4 * (k : ℝ))) * (x : ℝ) ^ (k - 1))
          = (1 / 4 : ℝ) * ((x : ℝ) ^ (k - 1) * (x : ℝ)) * (Real.log 2) ^ k := by field_simp [hk_ne]
        _ = (1 / 4 : ℝ) * ((x : ℝ) * Real.log 2) ^ k := by
              rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k), mul_pow]; ring
    have : 0 < ((x : ℝ) * Real.log 2) ^ k := by positivity
    linarith
  obtain ⟨n, hnI, hnB⟩ := hex_n
  rcases Finset.mem_Icc.mp hnI with ⟨hnm1, hnkx⟩
  have hMn : M ≤ n := by
    have hM_le : (M : ℝ) ≤ δ * (x : ℝ) := by
      have h1 := (div_le_iff₀ hδ_pos).mp hM_div; linarith
    have hm_lt : δ * (x : ℝ) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    have hn_ge : ((m + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnm1
    push_cast at hn_ge; exact Nat.cast_le.mp (hM_le.trans (hm_lt.le.trans hn_ge))
  refine ⟨n, hMn, ?_⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hpow_le : (n : ℝ) ^ (k - 1) ≤ ((k : ℝ) * (x : ℝ)) ^ (k - 1) :=
    pow_le_pow_left₀ (Nat.cast_nonneg n) (by exact_mod_cast hnkx) (k - 1)
  have hkk : (k : ℝ) ^ k = (k : ℝ) ^ (k - 1) * (k : ℝ) := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]
  calc c * (n : ℝ) ^ (k - 1)
      ≤ c * ((k : ℝ) * (x : ℝ)) ^ (k - 1) :=
        mul_le_mul_of_nonneg_left hpow_le (by dsimp only [c]; positivity)
    _ = B := by dsimp only [c, B]; rw [mul_pow, hkk]; field_simp [hk_pos.ne']
    _ ≤ goldbachWeight k n := hnB

/-- For every `k ≥ 2`, `G_k(n)` is not `o(n^{k - 1})`. -/
theorem not_isLittleO_goldbachWeight_pow {k : ℕ} (hk : 2 ≤ k) :
    ¬ (fun n : ℕ ↦ goldbachWeight k n) =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ (k - 1)) := by
  intro ho
  obtain ⟨c, hc, hpow⟩ := exists_goldbachWeight_ge_pow hk
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (ho.def (half_pos hc))
  obtain ⟨n, hn1, hgn⟩ := hpow (max N₁ 1)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr ((le_max_right _ _).trans hn1)
  have hpow_pos : 0 < (n : ℝ) ^ (k - 1) := pow_pos hn_pos (k - 1)
  have hbd := hN₁ n ((le_max_left _ _).trans hn1)
  rw [Real.norm_of_nonneg (goldbachWeight_nonneg k n),
    Real.norm_of_nonneg hpow_pos.le] at hbd
  nlinarith

/-! ### 5. Unconditional ZFC Disproofs for Section 5 Errata -/

/-- **ZFC refutation of `G_k(n) = Ω(n^{k - 1} log log n)` for `k ≥ 3`**: for every `k ≥ 3`,
`G_k(n) = o(n^{k - 1} log log n)`. -/
theorem errata_k_ge_three_isLittleO {k : ℕ} (hk : 3 ≤ k) :
    (fun n : ℕ ↦ goldbachWeight k n) =o[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (k - 1) * Real.log (Real.log n)) := by
  obtain ⟨C, hC, hup⟩ := exists_goldbachWeight_le_of_three_le hk
  rw [Asymptotics.isLittleO_iff]; intro ε hε
  filter_upwards [Filter.eventually_ge_atTop (max 20 ⌈Real.exp (Real.exp (C / ε))⌉₊)] with n hn
  have hn20 : 20 ≤ n := (le_max_left _ _).trans hn
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hexp_le : Real.exp (Real.exp (C / ε)) ≤ (n : ℝ) :=
    Nat.le_of_ceil_le ((le_max_right _ _).trans hn)
  have hll_ge : C / ε ≤ Real.log (Real.log (n : ℝ)) := by
    have h1 := (Real.le_log_iff_exp_le hn_pos).mpr hexp_le
    exact (Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos _) h1)).mpr h1
  have hll_pos : 0 < Real.log (Real.log (n : ℝ)) := lt_of_lt_of_le (by positivity) hll_ge
  have hC_le : C ≤ ε * Real.log (Real.log (n : ℝ)) := by
    have := (div_le_iff₀ hε).mp hll_ge; linarith
  have hpow_nn : 0 ≤ (n : ℝ) ^ (k - 1) := pow_nonneg hn_pos.le (k - 1)
  rw [Real.norm_of_nonneg (goldbachWeight_nonneg k n),
    Real.norm_of_nonneg (mul_nonneg hpow_nn hll_pos.le)]
  exact (hup n hn1).trans ((mul_le_mul_of_nonneg_right hC_le hpow_nn).trans_eq (by ring))

/-- Empty-multiples obstruction for the full primorial modulus: for every `k ≥ 1` and all
sufficiently large `x`, setting `q = primorial ⌊x⌋₊` gives `2 k x < q`, so
`∑_{1 ≤ n ≤ 2kx, q ∣ n} G_k(n) = 0`, whereas `x^k / (2^k φ(q)) > 0`. -/
theorem errata_line_1058_empty_multiples {k : ℕ} (hk : 1 ≤ k) :
    ∃ X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x →
      let q := primorial ⌊x⌋₊
      2 * (k : ℝ) * x < (q : ℝ) ∧
        (∑ n ∈ (Finset.Icc 1 ⌊2 * (k : ℝ) * x⌋₊).filter (fun n ↦ q ∣ n), goldbachWeight k n = 0) ∧
        0 < x ^ k / (2 ^ k * (q.totient : ℝ)) := by
  obtain ⟨X₀, hX₀1, hprim⟩ := exists_primorial_exceeds_linear k
  refine ⟨X₀, fun x hx ↦ ?_⟩; dsimp only
  have hlt : 2 * (k : ℝ) * x < (primorial ⌊x⌋₊ : ℝ) := hprim x hx
  have hempty :
      (Finset.Icc 1 ⌊2 * (k : ℝ) * x⌋₊).filter (fun n ↦ primorial ⌊x⌋₊ ∣ n) = ∅ := by
    rw [Finset.filter_eq_empty_iff]; intro n hn hqn
    rcases Finset.mem_Icc.mp hn with ⟨hn1, hn_fl⟩
    have hq_le_n : (primorial ⌊x⌋₊ : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.le_of_dvd (by omega) hqn
    have hn_le_2kx : (n : ℝ) ≤ 2 * (k : ℝ) * x :=
      (by exact_mod_cast hn_fl : (n : ℝ) ≤ ⌊2 * (k : ℝ) * x⌋₊).trans
        (Nat.floor_le (by positivity [show 0 < x by linarith]))
    linarith
  have hx_pos : 0 < x := by linarith
  have htot_pos : (0 : ℝ) < ((primorial ⌊x⌋₊).totient : ℝ) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (primorial_pos _))
  exact ⟨hlt, by rw [hempty, Finset.sum_empty], by positivity⟩

/-- Vanishing progression obstruction for the full primorial modulus: for all sufficiently large
`x`, setting `q = primorial ⌊x⌋₊` gives `2 x + 1 < q`, `Nat.Coprime (q - 1) q`, and
`Chebyshev.psiMod q ((q - 1 : ℕ) : ZMod q) (2 * x) = 0`, whereas `x / (2 φ(q)) > 0`. -/
theorem errata_line_1058_psiMod_zero :
    ∃ X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x →
      let q := primorial ⌊x⌋₊
      2 * x + 1 < (q : ℝ) ∧ Nat.Coprime (q - 1) q ∧
        Chebyshev.psiMod q ((q - 1 : ℕ) : ZMod q) (2 * x) = 0 ∧
        0 < x / (2 * (q.totient : ℝ)) := by
  obtain ⟨X₀, _, hprim⟩ := exists_primorial_exceeds_linear 2
  refine ⟨max X₀ 2, fun x hx ↦ ?_⟩
  have hxX₀ : X₀ ≤ x := (le_max_left _ _).trans hx
  have hx2 : 2 ≤ x := (le_max_right _ _).trans hx
  have h4x : 2 * (2 : ℝ) * x < (primorial ⌊x⌋₊ : ℝ) := hprim x hxX₀
  have hlt : 2 * x + 1 < (primorial ⌊x⌋₊ : ℝ) := by linarith
  have hq_pos : 1 ≤ primorial ⌊x⌋₊ := primorial_pos _
  have hnq : NeZero (primorial ⌊x⌋₊) := ⟨(primorial_pos _).ne'⟩
  have hcop : Nat.Coprime (primorial ⌊x⌋₊ - 1) (primorial ⌊x⌋₊) := by
    refine Nat.coprime_of_dvd fun p hp h1 h2 ↦ hp.not_dvd_one ?_
    have hsub := Nat.dvd_sub h2 h1
    rwa [Nat.sub_sub_self hq_pos] at hsub
  have hempty :
      (Finset.Ioc 0 ⌊2 * x⌋₊).filter
        (fun n : ℕ ↦ (n : ZMod (primorial ⌊x⌋₊)) =
          ((primorial ⌊x⌋₊ - 1 : ℕ) : ZMod (primorial ⌊x⌋₊))) = ∅ := by
    rw [Finset.filter_eq_empty_iff]; intro n hn hmod
    rcases Finset.mem_Ioc.mp hn with ⟨_, hn_fl⟩
    rw [ZMod.natCast_eq_natCast_iff'] at hmod
    have hn_lt : n < primorial ⌊x⌋₊ - 1 := by
      have h1 : (n : ℝ) ≤ 2 * x := (by exact_mod_cast hn_fl : (n : ℝ) ≤ ⌊2 * x⌋₊).trans
        (Nat.floor_le (by linarith))
      have h2 : ((primorial ⌊x⌋₊ - 1 : ℕ) : ℝ) = (primorial ⌊x⌋₊ : ℝ) - 1 := by
        rw [Nat.cast_sub hq_pos, Nat.cast_one]
      have h3 : (n : ℝ) < ((primorial ⌊x⌋₊ - 1 : ℕ) : ℝ) := by linarith
      exact Nat.cast_lt.mp h3
    have hq_le : primorial ⌊x⌋₊ - 1 < primorial ⌊x⌋₊ := Nat.sub_lt hq_pos one_pos
    rw [Nat.mod_eq_of_lt (hn_lt.trans hq_le), Nat.mod_eq_of_lt hq_le] at hmod
    omega
  have hpsi0 : Chebyshev.psiMod (primorial ⌊x⌋₊)
      ((primorial ⌊x⌋₊ - 1 : ℕ) : ZMod (primorial ⌊x⌋₊)) (2 * x) = 0 := by
    rw [Chebyshev.psiMod_def, hempty, Finset.sum_empty]
  have htot_pos : (0 : ℝ) < ((primorial ⌊x⌋₊).totient : ℝ) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr hq_pos)
  exact ⟨hlt, hcop, hpsi0, by positivity⟩

/-- Vanishing progression and empty-multiples obstruction for the literal primorial
`q = ∏ p ∈ (Finset.range ⌈x⌉₊).filter Nat.Prime, p`: for all sufficiently large `x`,
`2 * k * x + 1 < q`, `Chebyshev.psiMod q ((q - 1 : ℕ) : ZMod q) (2 * x) = 0`, and
`∑_{1 ≤ n ≤ 2kx, q ∣ n} G_k(n) = 0`. -/
theorem errata_line_1058_primesLT_empty {k : ℕ} (hk : 1 ≤ k) :
    ∃ X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x →
      let q := ∏ p ∈ (Finset.range ⌈x⌉₊).filter Nat.Prime, p
      2 * (k : ℝ) * x + 1 < (q : ℝ) ∧ Nat.Coprime (q - 1) q ∧
        Chebyshev.psiMod q ((q - 1 : ℕ) : ZMod q) (2 * x) = 0 ∧
        (∑ n ∈ (Finset.Icc 1 ⌊2 * (k : ℝ) * x⌋₊).filter (fun n ↦ q ∣ n),
          goldbachWeight k n = 0) := by
  obtain ⟨X₀, hX₀1, hprim⟩ := exists_primorial_exceeds_linear (2 * (k + 1))
  refine ⟨max (X₀ + 1) 2, fun x hx ↦ ?_⟩
  have hxX₀ : X₀ ≤ x - 1 := by linarith [(le_max_left _ _).trans hx]
  have hx2 : 2 ≤ x := (le_max_right _ _).trans hx
  have hceil1 : 1 ≤ ⌈x⌉₊ := Nat.pos_of_ne_zero fun h0 ↦ by
    have h1 := Nat.le_ceil x
    rw [h0, Nat.cast_zero] at h1
    linarith
  set q := ∏ p ∈ (Finset.range ⌈x⌉₊).filter Nat.Prime, p
  have hq_eq : q = primorial (⌈x⌉₊ - 1) := by
    dsimp only [q]; rw [primorial_eq_prod_primesLE]; congr 1
    ext p; simp only [Finset.mem_filter, Finset.mem_range, Nat.mem_primesLE]
    exact ⟨fun ⟨hp1, hp2⟩ ↦ ⟨by omega, hp2⟩, fun ⟨hp1, hp2⟩ ↦ ⟨by omega, hp2⟩⟩
  have hfl_le : ⌊x - 1⌋₊ ≤ ⌈x⌉₊ - 1 := by
    have h1 : (⌊x - 1⌋₊ : ℝ) ≤ x - 1 := Nat.floor_le (by linarith)
    have h2 : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
    have h3 : ((⌈x⌉₊ - 1 : ℕ) : ℝ) = (⌈x⌉₊ : ℝ) - 1 := by rw [Nat.cast_sub hceil1, Nat.cast_one]
    have h4 : (⌊x - 1⌋₊ : ℝ) ≤ ((⌈x⌉₊ - 1 : ℕ) : ℝ) := by linarith
    exact Nat.cast_le.mp h4
  have hprim_lt : 2 * ((2 * (k + 1) : ℕ) : ℝ) * (x - 1) < (primorial ⌊x - 1⌋₊ : ℝ) :=
    hprim (x - 1) hxX₀
  have hmono : (primorial ⌊x - 1⌋₊ : ℝ) ≤ (primorial (⌈x⌉₊ - 1) : ℝ) :=
    Nat.cast_le.mpr (primorial_mono hfl_le)
  have hlt_q : 2 * (k : ℝ) * x + 1 < (q : ℝ) := by
    rw [hq_eq]; push_cast at hprim_lt
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    nlinarith
  have hq_pos : 1 ≤ q := by rw [hq_eq]; exact primorial_pos _
  have hnq : NeZero q := ⟨by omega⟩
  have hcop : Nat.Coprime (q - 1) q := by
    refine Nat.coprime_of_dvd fun p hp h1 h2 ↦ hp.not_dvd_one ?_
    have hsub := Nat.dvd_sub h2 h1
    rwa [Nat.sub_sub_self hq_pos] at hsub
  have hempty_psi :
      (Finset.Ioc 0 ⌊2 * x⌋₊).filter
        (fun n : ℕ ↦ (n : ZMod q) = ((q - 1 : ℕ) : ZMod q)) = ∅ := by
    rw [Finset.filter_eq_empty_iff]; intro n hn hmod
    rcases Finset.mem_Ioc.mp hn with ⟨_, hn_fl⟩
    rw [ZMod.natCast_eq_natCast_iff'] at hmod
    have hn_lt : n < q - 1 := by
      have h1 : (n : ℝ) ≤ 2 * x := (by exact_mod_cast hn_fl : (n : ℝ) ≤ ⌊2 * x⌋₊).trans
        (Nat.floor_le (by linarith))
      have h2 : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by rw [Nat.cast_sub hq_pos, Nat.cast_one]
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have h3 : (n : ℝ) < ((q - 1 : ℕ) : ℝ) := by nlinarith
      exact Nat.cast_lt.mp h3
    have hq_le : q - 1 < q := Nat.sub_lt hq_pos one_pos
    rw [Nat.mod_eq_of_lt (hn_lt.trans hq_le), Nat.mod_eq_of_lt hq_le] at hmod
    omega
  have hempty_G : (Finset.Icc 1 ⌊2 * (k : ℝ) * x⌋₊).filter (fun n ↦ q ∣ n) = ∅ := by
    rw [Finset.filter_eq_empty_iff]; intro n hn hqn
    rcases Finset.mem_Icc.mp hn with ⟨hn1, hn_fl⟩
    have hq_le_n : (q : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.le_of_dvd (by omega) hqn
    have hn_le : (n : ℝ) ≤ 2 * (k : ℝ) * x :=
      (by exact_mod_cast hn_fl : (n : ℝ) ≤ ⌊2 * (k : ℝ) * x⌋₊).trans
        (Nat.floor_le (by positivity))
    linarith
  exact ⟨hlt_q, hcop, by rw [Chebyshev.psiMod_def, hempty_psi, Finset.sum_empty],
    by rw [hempty_G, Finset.sum_empty]⟩

/-- Parity obstruction for integer subtraction modulo an even modulus: if `2 ∣ q`,
`Nat.Coprime b q`, and `Nat.Coprime a q` with `a ≤ b`, then `b - a` is even and therefore not
coprime to `q`. -/
theorem errata_line_1062_not_coprime_sub {q a b : ℕ} (hq : 2 ∣ q)
    (hb : Nat.Coprime b q) (ha : Nat.Coprime a q) (hab : a ≤ b) :
    ¬ Nat.Coprime (b - a) q := by
  intro hcop
  have ha_odd : a % 2 = 1 := by
    by_contra h; have h2a : 2 ∣ a := by omega
    exact Nat.prime_two.not_dvd_one (ha ▸ Nat.dvd_gcd h2a hq)
  have hb_odd : b % 2 = 1 := by
    by_contra h; have h2b : 2 ∣ b := by omega
    exact Nat.prime_two.not_dvd_one (hb ▸ Nat.dvd_gcd h2b hq)
  have h2sub : 2 ∣ b - a := by omega
  exact Nat.prime_two.not_dvd_one (hcop ▸ Nat.dvd_gcd h2sub hq)

/-- Parity obstruction for modular subtraction modulo an even modulus: whenever `2 ∣ q`,
`Nat.Coprime b q`, and `Nat.Coprime a q`, the canonical residue of `(b : ℤ) - a` modulo `q` is
even and therefore not coprime to `q`. -/
theorem errata_line_1062_not_coprime_mod_sub {q a b : ℕ} (hq : 2 ∣ q)
    (hb : Nat.Coprime b q) (ha : Nat.Coprime a q) :
    ¬ Nat.Coprime (Int.natAbs (((b : ℤ) - (a : ℤ)) % (q : ℤ))) q := by
  intro hcop
  have ha_odd : a % 2 = 1 := by
    by_contra h; have h2a : 2 ∣ a := by omega
    exact Nat.prime_two.not_dvd_one (ha ▸ Nat.dvd_gcd h2a hq)
  have hb_odd : b % 2 = 1 := by
    by_contra h; have h2b : 2 ∣ b := by omega
    exact Nat.prime_two.not_dvd_one (hb ▸ Nat.dvd_gcd h2b hq)
  have h2q : (2 : ℤ) ∣ (q : ℤ) := Int.natCast_dvd_natCast.mpr hq
  have h2mod : (2 : ℤ) ∣ ((b : ℤ) - (a : ℤ)) % (q : ℤ) := by
    rw [Int.emod_def]
    exact dvd_sub (by omega : (2 : ℤ) ∣ (b : ℤ) - (a : ℤ)) (dvd_mul_of_dvd_left h2q _)
  have h2abs : 2 ∣ Int.natAbs (((b : ℤ) - (a : ℤ)) % (q : ℤ)) :=
    Int.natCast_dvd.mp h2mod
  exact Nat.prime_two.not_dvd_one (hcop ▸ Nat.dvd_gcd h2abs hq)

/-- Parity obstruction on the coprime-paired sub-sum for even moduli: when `q = 6` (`2 ∣ q`) and
`b = 1` (`Nat.Coprime 1 6`), no residue `a` satisfies `Nat.Coprime a 6 ∧ Nat.Coprime (7 - a) 6`,
so the coprime-paired sub-sum vanishes for all `x ≥ 2` while `x^2 / (4 φ(6)) > 0`. -/
theorem errata_line_1062_parity_obstruction {x : ℝ} (hx : 2 ≤ x) :
    (∑ a ∈ (Finset.range 6).filter (fun a ↦ Nat.Coprime a 6 ∧ Nat.Coprime (7 - a) 6),
        Chebyshev.psiMod 6 (a : ZMod 6) (2 * x) *
          Chebyshev.psiMod 6 ((7 - a : ℕ) : ZMod 6) (2 * x) = 0) ∧
      0 < x ^ 2 / (4 * ((6 : ℕ).totient : ℝ)) := by
  have hempty :
      (Finset.range 6).filter (fun a ↦ Nat.Coprime a 6 ∧ Nat.Coprime (7 - a) 6) = ∅ := by decide
  have htot6 : (6 : ℕ).totient = 2 := by decide
  have hx_pos : 0 < x := by linarith
  exact ⟨by rw [hempty, Finset.sum_empty], by rw [htot6]; norm_num; positivity⟩

private lemma goldbachWeight_two_odd_le {m : ℕ} (hm1 : 1 ≤ m) (hodd : ¬ 2 ∣ m) :
    goldbachWeight 2 m ≤ 6 * (Real.log m) ^ 3 := by
  classical
  by_cases hm_eq1 : m = 1
  · subst hm_eq1
    rw [goldbachWeight_eq_zero_of_lt (by decide : 1 < 2), Nat.cast_one, Real.log_one]
    norm_num
  have hm3 : 3 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hm1_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hlog_nn : 0 ≤ Real.log m := Real.log_natCast_nonneg m
  have hpow2 : ∀ a : ℕ, 2 ∣ a → Λ a ≠ 0 → a = 2 ^ (a.factorization 2) := fun a h2a hne ↦ by
    obtain ⟨p, k, hp, _, hpk⟩ := ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hne
    have hp2 : p = 2 := ((Nat.prime_iff.mpr hp).dvd_iff_eq (by decide)).mp
      (Nat.prime_two.dvd_of_dvd_pow (hpk ▸ h2a))
    rw [show a.factorization 2 = k by
      rw [← hpk, hp2, Nat.prime_two.factorization_pow, Finsupp.single_eq_same], ← hp2, hpk]
  have hcard_pow2 : ∀ (g : ℕ → ℕ), (∀ a ∈ Finset.range (m + 1), g a ≤ m) →
      Set.InjOn g (Finset.range (m + 1)) →
      ((Finset.range (m + 1)).filter (fun a : ℕ ↦ 2 ∣ g a ∧ Λ (g a) ≠ 0)).card ≤
        Nat.log 2 m + 1 := fun g hg_le hg_inj ↦
    (Finset.card_le_card_of_injOn (fun a : ℕ ↦ (g a).factorization 2) (fun a ha ↦ by
        rcases Finset.mem_filter.mp ha with ⟨ha_rng, h2g, hg_ne⟩
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by decide)
          (hpow2 (g a) h2g hg_ne ▸ hg_le a ha_rng)))) (fun a₁ ha₁ a₂ ha₂ heq ↦ by
        rcases Finset.mem_filter.mp ha₁ with ⟨ha₁_r, h2g₁, hg₁_ne⟩
        rcases Finset.mem_filter.mp ha₂ with ⟨ha₂_r, h2g₂, hg₂_ne⟩; dsimp only at heq
        exact hg_inj ha₁_r ha₂_r
          (by rw [hpow2 (g a₁) h2g₁ hg₁_ne, hpow2 (g a₂) h2g₂ hg₂_ne, heq]))).trans
      (Finset.card_range _).le
  let S_even := (Finset.range (m + 1)).filter (fun a : ℕ ↦ 2 ∣ a ∧ Λ a ≠ 0)
  let S_odd := (Finset.range (m + 1)).filter (fun a : ℕ ↦ 2 ∣ m - a ∧ Λ (m - a) ≠ 0)
  have hsub : (Finset.range (m + 1)).filter (fun a ↦ Λ a * Λ (m - a) ≠ 0) ⊆
      S_even ∪ S_odd := fun a ha ↦ by
    rcases Finset.mem_filter.mp ha with ⟨ha_rng, hprod⟩
    have ha_le : a ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha_rng); by_cases h2a : 2 ∣ a
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha_rng, h2a, left_ne_zero_of_mul hprod⟩)
    · exact Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨ha_rng, by omega, right_ne_zero_of_mul hprod⟩)
  have hlog2_ge_half : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have hlog4 : 1 < Real.log 4 := by
      simpa [Real.log_exp] using
        Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9] : Real.exp 1 < 4)
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at hlog4; push_cast at hlog4; linarith
  have hlog2_le : (Nat.log 2 m : ℝ) ≤ 2 * Real.log m := by
    have hlog := Real.log_le_log (by positivity)
      (by exact_mod_cast Nat.pow_log_le_self 2 (by omega) : (2 : ℝ) ^ Nat.log 2 m ≤ m)
    rw [Real.log_pow] at hlog; nlinarith
  have hlog1 : 1 ≤ Real.log m := by
    have hm3_r : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
    simpa [Real.log_exp] using
      (Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9] : Real.exp 1 < m)).le
  have hcard_union : ((S_even ∪ S_odd).card : ℝ) ≤ 6 * Real.log m := by
    have hnat : ((S_even ∪ S_odd).card : ℝ) ≤ ((Nat.log 2 m + 1 + (Nat.log 2 m + 1) : ℕ) : ℝ) :=
      Nat.cast_le.mpr ((Finset.card_union_le S_even S_odd).trans (Nat.add_le_add
        (hcard_pow2 id (fun _ ha ↦ Nat.lt_succ_iff.mp (Finset.mem_range.mp ha))
          (fun _ _ _ _ h ↦ h))
        (hcard_pow2 (fun a ↦ m - a) (fun a _ ↦ Nat.sub_le m a) (fun a₁ ha₁ a₂ ha₂ heq ↦ by
          dsimp only at heq; have h1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha₁)
          have h2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha₂); omega))))
    push_cast at hnat; linarith
  have hterm : ∀ a ∈ S_even ∪ S_odd, Λ a * Λ (m - a) ≤ (Real.log m) ^ 2 := fun a ha ↦ by
    have ha_le : a ≤ m := by
      rcases Finset.mem_union.mp ha with h | h
      · exact Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp h).1)
      · exact Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp h).1)
    have hL : ∀ k : ℕ, k ≤ m → Λ k ≤ Real.log m := fun k hk_le ↦ by
      rcases k.eq_zero_or_pos with rfl | hk0
      · simpa [ArithmeticFunction.map_zero] using hlog_nn
      · exact ArithmeticFunction.vonMangoldt_le_log.trans
          (Real.log_le_log (by exact_mod_cast hk0) (by exact_mod_cast hk_le))
    rw [sq]
    exact mul_le_mul (hL a ha_le) (hL (m - a) (Nat.sub_le m a))
      ArithmeticFunction.vonMangoldt_nonneg hlog_nn
  calc goldbachWeight 2 m
      = ∑ a ∈ (Finset.range (m + 1)).filter (fun a ↦ Λ a * Λ (m - a) ≠ 0),
          Λ a * Λ (m - a) := by
          rw [goldbachWeight_succ]
          simp_rw [goldbachWeight_one]
          exact (Finset.sum_filter_ne_zero _).symm
    _ ≤ ∑ a ∈ S_even ∪ S_odd, Λ a * Λ (m - a) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
            mul_nonneg ArithmeticFunction.vonMangoldt_nonneg ArithmeticFunction.vonMangoldt_nonneg
    _ ≤ ((S_even ∪ S_odd).card : ℝ) * (Real.log m) ^ 2 :=
          (Finset.sum_le_card_nsmul _ _ _ hterm).trans_eq (nsmul_eq_mul _ _)
    _ ≤ (6 * Real.log m) * (Real.log m) ^ 2 :=
          mul_le_mul_of_nonneg_right hcard_union (sq_nonneg _)
    _ = 6 * (Real.log m) ^ 3 := by ring

/-- Unconditional refutation of the outer residue-class inequality for even moduli: for `q = 6`
and `b = 1` (`Nat.Coprime 1 6`), every `n ≡ 1 (mod 6)` is odd so `G_2(n) ≤ 6 (log n)^3`, giving
`∑_{1 ≤ n ≤ 4x, n ≡ 1 (mod 6)} G_2(n) < x^2 / (4 φ(6))` for all sufficiently large `x`. -/
theorem errata_line_1062_sum_G2_lt :
    ∃ X₀ : ℝ, 2 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x →
      ∑ n ∈ (Finset.Icc 1 ⌊4 * x⌋₊).filter (fun n ↦ n % 6 = 1), goldbachWeight 2 n <
        x ^ 2 / (4 * ((6 : ℕ).totient : ℝ)) := by
  refine ⟨2 ^ 33, by norm_num, fun x hx ↦ ?_⟩
  have hx33 : (8589934592 : ℝ) ≤ x := by norm_num at hx ⊢; linarith
  have hx_pos : 0 < x := by linarith
  have h4x_pos : 0 < 4 * x := by linarith
  have hterm : ∀ n ∈ (Finset.Icc 1 ⌊4 * x⌋₊).filter (fun n ↦ n % 6 = 1),
      goldbachWeight 2 n ≤ 6 * (Real.log (4 * x)) ^ 3 := fun n hn ↦ by
    rcases Finset.mem_filter.mp hn with ⟨hnI, hn_mod⟩
    rcases Finset.mem_Icc.mp hnI with ⟨hn1, hn_fl⟩
    have hodd : ¬ 2 ∣ n := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hn_le_4x : (n : ℝ) ≤ 4 * x :=
      (by exact_mod_cast hn_fl : (n : ℝ) ≤ ⌊4 * x⌋₊).trans (Nat.floor_le h4x_pos.le)
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg n
    exact (goldbachWeight_two_odd_le hn1 hodd).trans
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hlog_nn (Real.log_le_log hn_pos hn_le_4x) 3) (by norm_num))
  have hsum_le :
      (∑ n ∈ (Finset.Icc 1 ⌊4 * x⌋₊).filter (fun n ↦ n % 6 = 1), goldbachWeight 2 n) ≤
        24 * x * (Real.log (4 * x)) ^ 3 := by
    have hcard :
        (((Finset.Icc 1 ⌊4 * x⌋₊).filter (fun n ↦ n % 6 = 1)).card : ℝ) ≤ 4 * x := by
      have hc : ((Finset.Icc 1 ⌊4 * x⌋₊).filter (fun n ↦ n % 6 = 1)).card ≤ ⌊4 * x⌋₊ := by
        calc ((Finset.Icc 1 ⌊4 * x⌋₊).filter (fun n ↦ n % 6 = 1)).card
            ≤ (Finset.Icc 1 ⌊4 * x⌋₊).card := Finset.card_filter_le _ _
          _ = ⌊4 * x⌋₊ := by rw [Nat.card_Icc, Nat.add_sub_cancel]
      exact (Nat.cast_le.mpr hc).trans (Nat.floor_le h4x_pos.le)
    calc ∑ n ∈ (Finset.Icc 1 ⌊4 * x⌋₊).filter (fun n ↦ n % 6 = 1), goldbachWeight 2 n
        ≤ (((Finset.Icc 1 ⌊4 * x⌋₊).filter (fun n ↦ n % 6 = 1)).card : ℝ) *
            (6 * (Real.log (4 * x)) ^ 3) :=
          (Finset.sum_le_card_nsmul _ _ _ hterm).trans_eq (nsmul_eq_mul _ _)
      _ ≤ (4 * x) * (6 * (Real.log (4 * x)) ^ 3) :=
          mul_le_mul_of_nonneg_right hcard (by
            have h14x : 1 ≤ 4 * x := by linarith
            exact mul_nonneg (by norm_num) (pow_nonneg (Real.log_nonneg h14x) 3))
      _ = 24 * x * (Real.log (4 * x)) ^ 3 := by ring
  have hlog_rpow : Real.log (4 * x) ≤ 6 * (4 * x) ^ (1 / 6 : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos h4x_pos (1 / 6 : ℝ))
    rw [Real.log_rpow h4x_pos] at h1; linarith
  have hlog4x_nn : 0 ≤ Real.log (4 * x) := Real.log_nonneg (by linarith)
  have hcube : (Real.log (4 * x)) ^ 3 ≤ 432 * x ^ (1 / 2 : ℝ) := by
    calc (Real.log (4 * x)) ^ 3
        ≤ (6 * (4 * x) ^ (1 / 6 : ℝ)) ^ 3 := pow_le_pow_left₀ hlog4x_nn hlog_rpow 3
      _ = 216 * ((4 * x) ^ (1 / 6 : ℝ)) ^ 3 := by ring
      _ = 216 * (4 * x) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul h4x_pos.le]; norm_num
      _ = 216 * ((2 ^ 2 : ℝ) ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ)) := by
          rw [Real.mul_rpow (by norm_num) hx_pos.le]; norm_num
      _ = 432 * x ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_natCast (2 : ℝ) 2, ← Real.rpow_mul (by norm_num)]; norm_num; ring
  have hrpow_lt : 82944 * x ^ (1 / 2 : ℝ) < x := by
    refine lt_of_pow_lt_pow_left₀ 2 hx_pos.le ?_
    rw [mul_pow, ← Real.rpow_natCast (x ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hx_pos.le]
    norm_num; nlinarith
  have hlt_x : 24 * x * (Real.log (4 * x)) ^ 3 < x ^ 2 / 8 := by
    have h1 : 24 * x * (Real.log (4 * x)) ^ 3 ≤ 24 * x * (432 * x ^ (1 / 2 : ℝ)) :=
      mul_le_mul_of_nonneg_left hcube (by positivity)
    have h2 : 8 * (24 * x * (432 * x ^ (1 / 2 : ℝ))) = x * (82944 * x ^ (1 / 2 : ℝ)) := by ring
    have h3 : x * (82944 * x ^ (1 / 2 : ℝ)) < x * x := mul_lt_mul_of_pos_left hrpow_lt hx_pos
    linarith
  have hrhs : x ^ 2 / (4 * ((6 : ℕ).totient : ℝ)) = x ^ 2 / 8 := by
    have htot6 : (6 : ℕ).totient = 2 := by decide
    rw [htot6]; norm_num
  rw [hrhs]; exact hsum_le.trans_lt hlt_x

end Papers.arxiv_2409_13368
