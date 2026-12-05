module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Archit Agarwal, Subhash Chand Bhoria, Pramod Eyyunni, and Bibekananda Maji, "A divisor generating
q-series identity and its applications to probability theory and random graphs", arXiv:2405.01877v1,
https://arxiv.org/abs/2405.01877v1. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.QCalculus.QBinomial
public import PaperLib.Analysis.SpecialFunctions.ComplexPolylog
public import Mathlib.NumberTheory.TsumDivisorsAntidiagonal
public import Papers.arxiv_2405_01877.SpecialPolynomials

import PaperLib.Analysis.QCalculus.ClassicalLimit
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Generalized Divisor Generating Series and Bell-Polynomial $q$-Series Identities

This module formalizes the generalized weighted divisor sums $\sigma_{m, c}(n)$, the Uchimura and
divisor $q$-series $M_{m, c}(q)$, $K_{m, c}(q)$, $S_{m, c}(q)$, $R_{m, z}(q)$, and
$\mathfrak{S}_{m, a, c}(q)$, the Lambert-series equivalence $S_{m, c}(q) = K_{m + 1, c}(q)$, and
the Bell-polynomial identities for $M_{m, c}(q)$ and $M_{m, 1}(q)$ from `arXiv:2405.01877`.

## Main declarations

- `weightedDivisorSum`, `uchimuraM`, `divisorK`, `divisorS`, `divisorR`, `divisorFrakS`:
  generalized divisor functions and $q$-series.
- `divisorS_eq_divisorK`: Lambert-series / divisor-sum equivalence $S_{m, c}(q) = K_{m + 1, c}(q)$
  on $\lVert q \rVert < 1$, $\lVert c q \rVert < 1$.
- `uchimuraM_zero`, `uchimuraM_eq_qPochhammerInf_div_mul_completeBellPoly`,
  `uchimuraM_one_eq_completeBellPoly`, `uchimuraM_one_one`: zeroth evaluation $M_{0, c}(q)$ and
  Bell-polynomial identities for $M_{m, c}(q)$ and $M_m(q)$.

## Source correspondence

Source paper: Agarwal--Bhoria--Eyyunni--Maji, `arXiv:2405.01877` (`main.tex`):
- `\label{BEM}`: `weightedDivisorSum`, `weightedDivisorSum_one_right`,
  `weightedDivisorSum_one_two_six`.
- `\label{M_m and K_(m+1)}`, `\label{uchimura ideantity polynomial version}`:
  `uchimuraM_one_eq_completeBellPoly`, `uchimuraM_one_one`.
- `\label{K function}`, `\label{2nd gen_Uchimura by ABEM}`: `uchimuraM`, `divisorK`,
  `uchimuraM_zero`, `uchimuraM_eq_qPochhammerInf_div_mul_completeBellPoly`.
- `\label{new generalization of divisor function of gupta and kumar}`, `\label{define S_{m,c}}`,
  `\label{define R_{m,ac}}`: `divisorS`, `divisorR`, `divisorFrakS`, `divisorS_eq_divisorK`.
-/

@[expose] public section

namespace Papers.arxiv_2405_01877

open Finset Filter Topology
open scoped Nat

/-! ### Generalized divisor functions and Bell-polynomial identities -/

section GeneralizedDivisors

/-- Generalized weighted divisor sum $\sigma_{m, c}(n) = \sum_{d \mid n} d^m c^d$
over $\mathbb{C}$. -/
def weightedDivisorSum (m : ℕ) (c : ℂ) (n : ℕ) : ℂ :=
  ∑ d ∈ n.divisors, (d : ℂ) ^ m * c ^ d

/-- Definitional expansion of `weightedDivisorSum`. -/
theorem weightedDivisorSum_def (m : ℕ) (c : ℂ) (n : ℕ) :
    weightedDivisorSum m c n = ∑ d ∈ n.divisors, (d : ℂ) ^ m * c ^ d := rfl

/-- Specialization at $c = 1$: $\sigma_{m, 1}(n) = \sigma_m(n)$. -/
@[simp, grind =]
theorem weightedDivisorSum_one_right (m n : ℕ) :
    weightedDivisorSum m 1 n = (ArithmeticFunction.sigma m n : ℂ) := by
  simp [weightedDivisorSum, ArithmeticFunction.sigma_apply]

/-- Generalized Uchimura $q$-series
$M_{m, c}(q) = \sum_{n = 0}^\infty (n + 1)^m c^{n + 1} q^{n + 1} (q^{n + 2}; q)_\infty$
(representing $\sum_{n = 1}^\infty n^m c^n q^n (q^{n + 1}; q)_\infty$). -/
noncomputable def uchimuraM (m : ℕ) (c q : ℂ) : ℂ :=
  ∑' n : ℕ, ((n + 1 : ℂ) ^ m) * c ^ (n + 1) * q ^ (n + 1) * TauCeti.qPochhammerInf (q ^ (n + 2)) q

/-- Definitional expansion of `uchimuraM`. -/
theorem uchimuraM_def (m : ℕ) (c q : ℂ) :
    uchimuraM m c q =
      ∑' n : ℕ, ((n + 1 : ℂ) ^ m) * c ^ (n + 1) * q ^ (n + 1) *
        TauCeti.qPochhammerInf (q ^ (n + 2)) q := rfl

/-- Generalized divisor generating series
$K_{m, c}(q) = \sum_{n = 0}^\infty \sigma_{m - 1, c}(n + 1) q^{n + 1}$
(representing $\sum_{n = 1}^\infty \sigma_{m - 1, c}(n) q^n$ for $m \ge 1$). -/
noncomputable def divisorK (m : ℕ) (c q : ℂ) : ℂ :=
  ∑' n : ℕ, weightedDivisorSum (m - 1) c (n + 1) * q ^ (n + 1)

/-- Definitional expansion of `divisorK`. -/
theorem divisorK_def (m : ℕ) (c q : ℂ) :
    divisorK m c q = ∑' n : ℕ, weightedDivisorSum (m - 1) c (n + 1) * q ^ (n + 1) := rfl

/-- Generalized Lambert series
$S_{m, c}(q) = \sum_{n = 0}^\infty \frac{(n + 1)^m c^{n + 1} q^{n + 1}}{1 - q^{n + 1}}$
(representing $\sum_{n = 1}^\infty \frac{n^m c^n q^n}{1 - q^n}$). -/
noncomputable def divisorS (m : ℕ) (c q : ℂ) : ℂ :=
  ∑' n : ℕ, ((n + 1 : ℂ) ^ m) * c ^ (n + 1) * q ^ (n + 1) / (1 - q ^ (n + 1))

/-- Definitional expansion of `divisorS`. -/
theorem divisorS_def (m : ℕ) (c q : ℂ) :
    divisorS m c q =
      ∑' n : ℕ, ((n + 1 : ℂ) ^ m) * c ^ (n + 1) * q ^ (n + 1) / (1 - q ^ (n + 1)) := rfl

/-- Gupta–Kumar-type shifted divisor series
$R_{m, z}(q) = \mathrm{Li}_{-m}(z) + S_{m, z}(q)$. -/
noncomputable def divisorR (m : ℕ) (z q : ℂ) : ℂ :=
  Complex.polylog (-(m : ℂ)) z + divisorS m z q

/-- Definitional expansion of `divisorR`. -/
theorem divisorR_def (m : ℕ) (z q : ℂ) :
    divisorR m z q = Complex.polylog (-(m : ℂ)) z + divisorS m z q := rfl

/-- Two-variable divisor difference series
$\mathfrak{S}_{m, a, c}(q) = S_{m, c}(q) - R_{m, a c}(q)$. -/
noncomputable def divisorFrakS (m : ℕ) (a c q : ℂ) : ℂ :=
  divisorS m c q - divisorR m (a * c) q

/-- Definitional expansion of `divisorFrakS`. -/
theorem divisorFrakS_def (m : ℕ) (a c q : ℂ) :
    divisorFrakS m a c q = divisorS m c q - divisorR m (a * c) q := rfl

private lemma summable_norm_divisor_prod (m : ℕ) {c q : ℂ} (hq : ‖q‖ < 1) (hcq : ‖c * q‖ < 1) :
    Summable fun p : ℕ+ × ℕ+ ↦
      ((p.2 : ℂ) ^ m) * c ^ (p.2 : ℕ) * q ^ ((p.1 : ℕ) * (p.2 : ℕ)) := by
  let r : ℝ := max ‖q‖ ‖c * q‖
  have hr0 : 0 ≤ r := le_trans (norm_nonneg q) (le_max_left _ _)
  have hr1 : r < 1 := max_lt hq hcq
  have hr_norm : ‖r‖ < 1 := by simpa [Real.norm_of_nonneg hr0] using hr1
  have hmaj : Summable fun n : ℕ+ ↦ (n : ℝ) ^ (m + 1) * r ^ (n : ℕ) :=
    (summable_pow_mul_geometric_of_norm_lt_one (m + 1) hr_norm).subtype _
  have hnorm : Summable fun n : ℕ+ ↦
      ∑ x ∈ (n : ℕ).divisorsAntidiagonal,
        ‖((x.2 : ℂ) ^ m) * c ^ x.2 * q ^ (x.1 * x.2)‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) ?_ hmaj
    intro b
    have hrewrite :
        ∑ x ∈ (b : ℕ).divisorsAntidiagonal,
          ‖((x.2 : ℂ) ^ m) * c ^ x.2 * q ^ (x.1 * x.2)‖ =
        ∑ d ∈ (b : ℕ).divisors, (d : ℝ) ^ m * ‖c‖ ^ d * ‖q‖ ^ (b : ℕ) := by
      simp_rw [norm_mul, norm_pow, Complex.norm_natCast]
      rw [Nat.sum_divisorsAntidiagonal' (n := (b : ℕ))
        (f := fun e d ↦ (d : ℝ) ^ m * ‖c‖ ^ d * ‖q‖ ^ (e * d))]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      rw [mul_comm, Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)]
      ring
    have hterm_le : ∀ d ∈ (b : ℕ).divisors,
        (d : ℝ) ^ m * ‖c‖ ^ d * ‖q‖ ^ (b : ℕ) ≤ (b : ℝ) ^ m * r ^ (b : ℕ) := by
      intro d hd
      have hdb : d ≤ b := Nat.le_of_dvd b.2 (Nat.dvd_of_mem_divisors hd)
      have hdm : (d : ℝ) ^ m ≤ (b : ℝ) ^ m := by gcongr
      have hcq_pow : ‖c‖ ^ d * ‖q‖ ^ (b : ℕ) ≤ r ^ (b : ℕ) := by
        have hqb : ‖q‖ ^ (b : ℕ) = ‖q‖ ^ d * ‖q‖ ^ ((b : ℕ) - d) := by
          rw [← pow_add, Nat.add_sub_of_le hdb]
        rw [hqb, ← mul_assoc, ← mul_pow, ← norm_mul]
        calc (‖c * q‖ ^ d) * ‖q‖ ^ ((b : ℕ) - d)
            ≤ r ^ d * r ^ ((b : ℕ) - d) := by
              gcongr
              · exact le_max_right _ _
              · exact le_max_left _ _
          _ = r ^ (b : ℕ) := by rw [← pow_add, Nat.add_sub_of_le hdb]
      calc (d : ℝ) ^ m * ‖c‖ ^ d * ‖q‖ ^ (b : ℕ)
          = (d : ℝ) ^ m * (‖c‖ ^ d * ‖q‖ ^ (b : ℕ)) := by ring
        _ ≤ (b : ℝ) ^ m * r ^ (b : ℕ) :=
            mul_le_mul hdm hcq_pow (by positivity) (by positivity)
    rw [hrewrite]
    calc ∑ d ∈ (b : ℕ).divisors, (d : ℝ) ^ m * ‖c‖ ^ d * ‖q‖ ^ (b : ℕ)
        ≤ ∑ _d ∈ (b : ℕ).divisors, (b : ℝ) ^ m * r ^ (b : ℕ) := Finset.sum_le_sum hterm_le
      _ = ((b : ℕ).divisors.card : ℝ) * ((b : ℝ) ^ m * r ^ (b : ℕ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (b : ℝ) * ((b : ℝ) ^ m * r ^ (b : ℕ)) := by
          gcongr
          exact_mod_cast Nat.card_divisors_le_self b
      _ = (b : ℝ) ^ (m + 1) * r ^ (b : ℕ) := by rw [pow_succ']; ring
  have hsig : Summable fun p : (n : ℕ+) × Nat.divisorsAntidiagonal n ↦
      ‖((p.2.1.2 : ℂ) ^ m) * c ^ p.2.1.2 * q ^ (p.2.1.1 * p.2.1.2)‖ := by
    rw [summable_sigma_of_nonneg (fun _ ↦ by positivity)]
    refine ⟨fun _ ↦ (hasSum_fintype _).summable, ?_⟩
    refine hnorm.congr fun n ↦ ?_
    rw [tsum_fintype, Finset.univ_eq_attach]
    exact ((n : ℕ).divisorsAntidiagonal.sum_attach
      (fun x ↦ ‖((x.2 : ℂ) ^ m) * c ^ x.2 * q ^ (x.1 * x.2)‖)).symm
  have h1' : Summable fun p : (n : ℕ+) × Nat.divisorsAntidiagonal n ↦
      ((p.2.1.2 : ℂ) ^ m) * c ^ p.2.1.2 * q ^ (p.2.1.1 * p.2.1.2) := hsig.of_norm
  exact (sigmaAntidiagonalEquivProd.symm.summable_iff).2 h1'

/-- Lambert-series / divisor-sum equivalence: for $m \in \mathbb{N}$ and $\lVert q \rVert < 1$,
$\lVert c q \rVert < 1$,
$$S_{m, c}(q) = K_{m + 1, c}(q).$$ -/
theorem divisorS_eq_divisorK (m : ℕ) {c q : ℂ} (hq : ‖q‖ < 1) (hcq : ‖c * q‖ < 1) :
    divisorS m c q = divisorK (m + 1) c q := by
  have hs := summable_norm_divisor_prod m hq hcq
  have hs_comm : ∑' (d : ℕ+) (e : ℕ+),
      ((d : ℂ) ^ m) * c ^ (d : ℕ) * q ^ ((e : ℕ) * (d : ℕ)) =
      ∑' (e : ℕ+) (d : ℕ+),
        ((d : ℂ) ^ m) * c ^ (d : ℕ) * q ^ ((e : ℕ) * (d : ℕ)) := by
    have hs_swap : Summable (Function.uncurry fun (d e : ℕ+) ↦
        ((d : ℂ) ^ m) * c ^ (d : ℕ) * q ^ ((e : ℕ) * (d : ℕ))) := hs.prod_symm
    exact hs_swap.tsum_comm.symm
  have hLHS : divisorS m c q = ∑' (d : ℕ+) (e : ℕ+),
      ((d : ℂ) ^ m) * c ^ (d : ℕ) * q ^ ((e : ℕ) * (d : ℕ)) := by
    rw [divisorS]
    have hpnat : (∑' d : ℕ+, ((d : ℂ) ^ m) * c ^ (d : ℕ) * q ^ (d : ℕ) / (1 - q ^ (d : ℕ))) =
        ∑' n : ℕ, ((n + 1 : ℂ) ^ m) * c ^ (n + 1) * q ^ (n + 1) / (1 - q ^ (n + 1)) := by
      simpa [Nat.cast_add, Nat.cast_one] using
        tsum_pnat_eq_tsum_succ (f := fun n ↦ (n : ℂ) ^ m * c ^ n * q ^ n / (1 - q ^ n))
    rw [← hpnat]
    refine tsum_congr fun d ↦ ?_
    have hd_lt : ‖q ^ (d : ℕ)‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq d.2.ne'
    have hgeom := (hasSum_geometric_of_norm_lt_one hd_lt).mul_left
      (((d : ℂ) ^ m) * c ^ (d : ℕ) * q ^ (d : ℕ))
    have hsum_eq : (∑' e : ℕ+, ((d : ℂ) ^ m) * c ^ (d : ℕ) * q ^ ((e : ℕ) * (d : ℕ))) =
        (((d : ℂ) ^ m) * c ^ (d : ℕ) * q ^ (d : ℕ)) * (1 - q ^ (d : ℕ))⁻¹ := by
      have hp : (∑' e : ℕ+, ((d : ℂ) ^ m) * c ^ (d : ℕ) * q ^ ((e : ℕ) * (d : ℕ))) =
          ∑' b : ℕ, ((d : ℂ) ^ m) * c ^ (d : ℕ) * q ^ ((b + 1) * (d : ℕ)) :=
        tsum_pnat_eq_tsum_succ (f := fun e ↦ ((d : ℂ) ^ m) * c ^ (d : ℕ) * q ^ (e * (d : ℕ)))
      rw [← hgeom.tsum_eq, hp]
      refine tsum_congr fun b ↦ ?_
      have hpow_eq : q ^ ((b + 1) * (d : ℕ)) = q ^ (d : ℕ) * (q ^ (d : ℕ)) ^ b := by
        rw [add_mul, one_mul, pow_add, ← pow_mul, mul_comm (d : ℕ) b, mul_comm (q ^ (d : ℕ))]
      rw [hpow_eq]; ring
    rw [hsum_eq, div_eq_mul_inv]
  have hRHS : divisorK (m + 1) c q = ∑' (e : ℕ+) (d : ℕ+),
      ((d : ℂ) ^ m) * c ^ (d : ℕ) * q ^ ((e : ℕ) * (d : ℕ)) := by
    rw [divisorK]
    have hpnat : (∑' n : ℕ+, weightedDivisorSum (m + 1 - 1) c n * q ^ (n : ℕ)) =
        ∑' n : ℕ, weightedDivisorSum (m + 1 - 1) c (n + 1) * q ^ (n + 1) :=
      tsum_pnat_eq_tsum_succ (f := fun n ↦ weightedDivisorSum (m + 1 - 1) c n * q ^ n)
    rw [← hpnat]
    have h2 : Summable fun p : (n : ℕ+) × Nat.divisorsAntidiagonal n ↦
        ((p.2.1.2 : ℂ) ^ m) * c ^ p.2.1.2 * q ^ (p.2.1.1 * p.2.1.2) :=
      (sigmaAntidiagonalEquivProd.symm.summable_iff).mp (by
        refine hs.congr fun p ↦ ?_
        simp [sigmaAntidiagonalEquivProd])
    have hdouble : ∑' (n : ℕ+),
        ∑' (x : (n : ℕ).divisorsAntidiagonal),
          ((x.1.2 : ℂ) ^ m) * c ^ x.1.2 * q ^ (x.1.1 * x.1.2) =
        ∑' (e : ℕ+) (d : ℕ+), ((d : ℂ) ^ m) * c ^ (d : ℕ) * q ^ ((e : ℕ) * (d : ℕ)) := by
      rw [← h2.tsum_sigma, ← hs.tsum_prod, ← sigmaAntidiagonalEquivProd.tsum_eq]
      refine tsum_congr fun p ↦ ?_
      simp [sigmaAntidiagonalEquivProd, divisorsAntidiagonalFactors]
    rw [← hdouble]
    refine tsum_congr fun n ↦ ?_
    simp only [Nat.add_sub_cancel, weightedDivisorSum, tsum_fintype, Finset.univ_eq_attach]
    rw [(n : ℕ).divisorsAntidiagonal.sum_attach
      (fun x ↦ (x.2 : ℂ) ^ m * c ^ x.2 * q ^ (x.1 * x.2))]
    have hanti : (∑ d ∈ (n : ℕ).divisors, (d : ℂ) ^ m * c ^ d) * q ^ (n : ℕ) =
        ∑ x ∈ (n : ℕ).divisorsAntidiagonal, (x.2 : ℂ) ^ m * c ^ x.2 * q ^ (x.1 * x.2) := by
      rw [Finset.sum_mul, Nat.sum_divisorsAntidiagonal' (n := (n : ℕ))
        (f := fun e d ↦ (d : ℂ) ^ m * c ^ d * q ^ (e * d))]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hmul : (n : ℕ) / d * d = (n : ℕ) := Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)
      rw [mul_comm, hmul]
      ring
    exact hanti
  rw [hLHS, hRHS, hs_comm]

private lemma tsum_uchimuraM_genFun {c q t : ℂ} (hq : ‖q‖ < 1) (hct : ‖c * q * Complex.exp t‖ < 1) :
    TauCeti.qPochhammerInf q q / TauCeti.qPochhammerInf (c * q * Complex.exp t) q =
      TauCeti.qPochhammerInf q q +
        ∑' n : ℕ,
          (c * Complex.exp t) ^ (n + 1) * q ^ (n + 1) * TauCeti.qPochhammerInf (q ^ (n + 2)) q := by
  have heul := (QCalculus.hasSum_inv_qPochhammer_mul_pow hq hct).mul_left
    (TauCeti.qPochhammerInf q q)
  have h1 := heul.tsum_eq
  rw [mul_one_div] at h1
  have hne : ∀ n : ℕ, TauCeti.qPochhammer q q (n + 1) ≠ 0 := fun n ↦
    QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq (n + 1)
  have hshift := (QCalculus.hasSum_inv_qPochhammer_mul_pow hq hct).summable.mul_left
    (TauCeti.qPochhammerInf q q)
  rw [hshift.tsum_eq_zero_add] at h1
  simp only [pow_zero, TauCeti.qPochhammer_zero, div_one, mul_one] at h1
  rw [← h1]
  congr 1
  refine tsum_congr fun n ↦ ?_
  have hfac := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq q (n + 1)
  rw [← pow_succ' q (n + 1)] at hfac
  have heq : q ^ (n + 1 + 1) = q ^ (n + 2) := by ring
  rw [heq] at hfac
  calc TauCeti.qPochhammerInf q q *
        ((c * q * Complex.exp t) ^ (n + 1) / TauCeti.qPochhammer q q (n + 1))
      = (TauCeti.qPochhammer q q (n + 1) * TauCeti.qPochhammerInf (q ^ (n + 2)) q) *
          ((c * q * Complex.exp t) ^ (n + 1) / TauCeti.qPochhammer q q (n + 1)) := by rw [← hfac]
    _ = TauCeti.qPochhammerInf (q ^ (n + 2)) q * (c * q * Complex.exp t) ^ (n + 1) := by
        rw [mul_assoc, mul_comm (TauCeti.qPochhammer q q (n + 1)), mul_assoc,
          div_mul_cancel₀ _ (hne n)]
    _ = (c * Complex.exp t) ^ (n + 1) * q ^ (n + 1) * TauCeti.qPochhammerInf (q ^ (n + 2)) q := by
        rw [mul_pow, mul_pow]; ring

private lemma iteratedDeriv_uchimura_rhs_ball {c q : ℂ} (hq : ‖q‖ < 1) (hcq : ‖c * q‖ < 1) :
    ∃ r > (0 : ℝ), ‖c * q‖ * Real.exp r < 1 ∧
      ∀ t ∈ Metric.ball (0 : ℂ) r,
        TauCeti.qPochhammerInf q q / TauCeti.qPochhammerInf (c * q * Complex.exp t) q =
          TauCeti.qPochhammerInf q q * Complex.exp
            (∑' k : ℕ,
              ((c * q) ^ (k + 1) / (((k + 1 : ℕ) : ℂ) * (1 - q ^ (k + 1)))) *
                Complex.exp ((k + 1 : ℂ) * t)) := by
  let ρ : ℝ := (1 + ‖c * q‖) / 2
  have hρ_pos : 0 < ρ := by dsimp [ρ]; linarith [norm_nonneg (c * q)]
  have hρ_lt : ρ < 1 := by dsimp [ρ]; linarith
  obtain ⟨r, hr_pos, hr_lt⟩ : ∃ r > (0 : ℝ), ‖c * q‖ * Real.exp r < 1 := by
    by_cases h0 : ‖c * q‖ = 0
    · exact ⟨1, one_pos, by rw [h0, zero_mul]; exact zero_lt_one⟩
    · have hpos : 0 < ‖c * q‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      have hlog : 0 < Real.log (ρ / ‖c * q‖) := Real.log_pos (by
        rw [one_lt_div hpos]; dsimp [ρ]; linarith)
      refine ⟨Real.log (ρ / ‖c * q‖), hlog, ?_⟩
      rw [Real.exp_log (div_pos hρ_pos hpos), mul_div_cancel₀ ρ hpos.ne']
      exact hρ_lt
  refine ⟨r, hr_pos, hr_lt, fun t ht ↦ ?_⟩
  have hct : ‖c * q * Complex.exp t‖ < 1 := by
    rw [Metric.mem_ball, dist_zero_right] at ht
    rw [norm_mul, Complex.norm_exp]
    have hre : t.re ≤ r := (Complex.re_le_norm t).trans ht.le
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hre) (norm_nonneg _)).trans_lt hr_lt
  rw [QCalculus.qPochhammerInf_eq_exp_neg_tsum hq hct, div_eq_mul_inv, ← Complex.exp_neg, neg_neg]
  congr 2
  refine tsum_congr fun k ↦ ?_
  rw [mul_pow, ← Complex.exp_nat_mul]
  calc (c * q) ^ (k + 1) * Complex.exp (↑(k + 1) * t) / (↑(k + 1) * (1 - q ^ (k + 1)))
      = ((c * q) ^ (k + 1) / (↑(k + 1) * (1 - q ^ (k + 1)))) *
          Complex.exp ((k + 1 : ℂ) * t) := by
        push_cast; ring

/-- Zeroth Uchimura evaluation (`m = 0`): for $\lVert q \rVert < 1$ and $\lVert c q \rVert < 1$,
$$M_{0, c}(q) = \frac{(q; q)_\infty}{(c q; q)_\infty} - (q; q)_\infty.$$ -/
theorem uchimuraM_zero {c q : ℂ} (hq : ‖q‖ < 1) (hcq : ‖c * q‖ < 1) :
    uchimuraM 0 c q =
      TauCeti.qPochhammerInf q q / TauCeti.qPochhammerInf (c * q) q -
        TauCeti.qPochhammerInf q q := by
  have h0 := tsum_uchimuraM_genFun hq (t := 0) (by simpa using hcq)
  have hM : uchimuraM 0 c q = ∑' n : ℕ,
      (c * Complex.exp 0) ^ (n + 1) * q ^ (n + 1) * TauCeti.qPochhammerInf (q ^ (n + 2)) q := by
    rw [uchimuraM]
    refine tsum_congr fun n ↦ ?_
    simp
  rw [hM]
  exact eq_sub_of_add_eq' (by simpa [Complex.exp_zero, mul_one] using h0.symm)

/-- **ABEM Bell-polynomial identity**: for every $m \ge 1$ and $c, q \in \mathbb{C}$ with
$\lVert q \rVert < 1$ and $\lVert c q \rVert < 1$,
$$M_{m, c}(q) =
\frac{(q; q)_\infty}{(c q; q)_\infty} Y_m\bigl(K_{1, c}(q), \dots, K_{m, c}(q)\bigr).$$ -/
theorem uchimuraM_eq_qPochhammerInf_div_mul_completeBellPoly {m : ℕ} (hm : 1 ≤ m)
    {c q : ℂ} (hq : ‖q‖ < 1) (hcq : ‖c * q‖ < 1) :
    uchimuraM m c q =
      TauCeti.qPochhammerInf q q / TauCeti.qPochhammerInf (c * q) q *
        completeBellPoly m (fun j ↦ divisorK j c q) := by
  obtain ⟨r, hr_pos, hr_lt, hball⟩ := iteratedDeriv_uchimura_rhs_ball hq hcq
  let F₁ : ℕ → ℂ → ℂ := fun n t ↦
    c ^ (n + 1) * q ^ (n + 1) * TauCeti.qPochhammerInf (q ^ (n + 2)) q *
      Complex.exp ((n + 1 : ℂ) * t)
  let F₂ : ℕ → ℂ → ℂ := fun k t ↦
    ((c * q) ^ (k + 1) / (((k + 1 : ℕ) : ℂ) * (1 - q ^ (k + 1)))) *
      Complex.exp ((k + 1 : ℂ) * t)
  have hF₁_diff : ∀ n : ℕ, DifferentiableOn ℂ (F₁ n) (Metric.ball (0 : ℂ) r) := fun n ↦
    ((Complex.differentiable_exp.comp
      (differentiable_const _ |>.mul differentiable_id)).const_mul _).differentiableOn
  have hF₂_diff : ∀ k : ℕ, DifferentiableOn ℂ (F₂ k) (Metric.ball (0 : ℂ) r) := fun k ↦
    ((Complex.differentiable_exp.comp
      (differentiable_const _ |>.mul differentiable_id)).const_mul _).differentiableOn
  let ρ : ℝ := ‖c * q‖ * Real.exp r
  have hρ_norm : ‖ρ‖ < 1 := by
    rw [Real.norm_of_nonneg (by positivity)]
    exact hr_lt
  have hbound₁ : ∀ p : ℕ, p ≤ m → ∃ u : ℕ → ℝ, Summable u ∧
      ∀ n : ℕ, ∀ w ∈ Metric.ball (0 : ℂ) r, ‖iteratedDeriv p (F₁ n) w‖ ≤ u n := by
    intro p _
    let C₁ : ℝ := 2 * Real.exp (‖q‖ / (1 - ‖q‖)) * ‖c * q‖ * Real.exp r
    let u : ℕ → ℝ := fun n ↦ (C₁ * (n + 1 : ℝ) ^ p) * ρ ^ n
    have hu : Summable u := by
      have hs := summable_pow_mul_geometric_of_norm_lt_one p hρ_norm
      have hshift : Summable fun n : ℕ ↦ ((n + 1 : ℝ) ^ p) * ρ ^ (n + 1) := by
        simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).2 hs
      by_cases hρ0 : ρ = 0
      · refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
        rw [Finset.mem_singleton] at hn
        simp [u, hρ0, zero_pow hn]
      · refine ((hshift.mul_right ρ⁻¹).mul_left C₁).congr fun n ↦ ?_
        dsimp [u]
        calc C₁ * ((n + 1 : ℝ) ^ p * ρ ^ (n + 1) * ρ⁻¹)
            = C₁ * (n + 1 : ℝ) ^ p * (ρ ^ n * (ρ * ρ⁻¹)) := by rw [pow_succ]; ring
          _ = C₁ * (n + 1 : ℝ) ^ p * ρ ^ n := by rw [mul_inv_cancel₀ hρ0, mul_one]
    refine ⟨u, hu, fun n w hw ↦ ?_⟩
    have hderiv : iteratedDeriv p (F₁ n) w =
        c ^ (n + 1) * q ^ (n + 1) * TauCeti.qPochhammerInf (q ^ (n + 2)) q *
          (n + 1 : ℂ) ^ p * Complex.exp ((n + 1 : ℂ) * w) := by
      have hfun : F₁ n = fun z : ℂ ↦
          (c ^ (n + 1) * q ^ (n + 1) * TauCeti.qPochhammerInf (q ^ (n + 2)) q) *
            Complex.exp ((n + 1 : ℂ) * z) := rfl
      rw [hfun, iteratedDeriv_const_mul_exp_linear, mul_assoc, mul_assoc]
    have hpoch : ‖TauCeti.qPochhammerInf (q ^ (n + 2)) q‖ ≤
        ‖1 - q ^ (n + 2)‖ * Real.exp (‖q‖ * ‖q ^ (n + 2)‖ / (1 - ‖q‖)) :=
      TauCeti.norm_qPochhammerInf_le hq _
    have h1q_le : ‖1 - q ^ (n + 2)‖ ≤ 2 := by
      calc ‖1 - q ^ (n + 2)‖ ≤ ‖(1 : ℂ)‖ + ‖q ^ (n + 2)‖ := norm_sub_le _ _
        _ = 1 + ‖q‖ ^ (n + 2) := by rw [norm_one, norm_pow]
        _ ≤ 1 + 1 := by linarith [pow_le_one₀ (norm_nonneg q) hq.le (n := n + 2)]
        _ = 2 := by norm_num
    have hq_le1 : ‖q‖ * ‖q ^ (n + 2)‖ / (1 - ‖q‖) ≤ ‖q‖ / (1 - ‖q‖) := by
      rw [norm_pow]
      refine div_le_div_of_nonneg_right ?_ (sub_pos.mpr hq).le
      exact mul_le_of_le_one_right (norm_nonneg q) (pow_le_one₀ (norm_nonneg q) hq.le)
    have hpoch2 : ‖TauCeti.qPochhammerInf (q ^ (n + 2)) q‖ ≤
        2 * Real.exp (‖q‖ / (1 - ‖q‖)) :=
      hpoch.trans (mul_le_mul h1q_le (Real.exp_le_exp.mpr hq_le1) (by positivity) (by positivity))
    have hexp_le : Real.exp (((n + 1 : ℂ) * w).re) ≤ Real.exp ((n + 1 : ℝ) * r) := by
      refine Real.exp_le_exp.mpr ?_
      rw [Metric.mem_ball, dist_zero_right] at hw
      calc ((n + 1 : ℂ) * w).re ≤ ‖(n + 1 : ℂ) * w‖ := Complex.re_le_norm _
        _ = (n + 1 : ℝ) * ‖w‖ := by
            rw [norm_mul, show ((n + 1 : ℂ)) = ((n + 1 : ℝ) : ℂ) by push_cast; rfl,
              Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        _ ≤ (n + 1 : ℝ) * r := mul_le_mul_of_nonneg_left hw.le (by positivity)
    have hnorm_F₁ : ‖iteratedDeriv p (F₁ n) w‖ =
        ‖c‖ ^ (n + 1) * ‖q‖ ^ (n + 1) * ‖TauCeti.qPochhammerInf (q ^ (n + 2)) q‖ *
          (n + 1 : ℝ) ^ p * Real.exp (((n + 1 : ℂ) * w).re) := by
      rw [hderiv, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow,
        show ((n + 1 : ℂ)) = ((n + 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), Complex.norm_exp]
    have hexp_split : Real.exp ((n + 1 : ℝ) * r) = Real.exp r * (Real.exp r) ^ n := by
      rw [add_mul, one_mul, Real.exp_add, ← Real.exp_nat_mul, mul_comm (n : ℝ), mul_comm]
    have hcq_split : ‖c‖ ^ (n + 1) * ‖q‖ ^ (n + 1) = ‖c * q‖ * ‖c * q‖ ^ n := by
      rw [← mul_pow, ← norm_mul, pow_succ']
    have hle_step : ‖c‖ ^ (n + 1) * ‖q‖ ^ (n + 1) * ‖TauCeti.qPochhammerInf (q ^ (n + 2)) q‖ *
          (n + 1 : ℝ) ^ p * Real.exp (((n + 1 : ℂ) * w).re) ≤
        (‖c * q‖ * ‖c * q‖ ^ n) * (2 * Real.exp (‖q‖ / (1 - ‖q‖))) * (n + 1 : ℝ) ^ p *
            (Real.exp r * (Real.exp r) ^ n) := by
      rw [hcq_split, ← hexp_split]
      gcongr
    rw [hnorm_F₁]
    refine hle_step.trans_eq ?_
    dsimp [u, C₁, ρ]; rw [mul_pow]; ring
  have hbound₂ : ∀ p : ℕ, p ≤ m → ∃ u : ℕ → ℝ, Summable u ∧
      ∀ k : ℕ, ∀ w ∈ Metric.ball (0 : ℂ) r, ‖iteratedDeriv p (F₂ k) w‖ ≤ u k := by
    intro p _
    let C₂ : ℝ := (1 - ‖q‖)⁻¹ * ‖c * q‖ * Real.exp r
    let u : ℕ → ℝ := fun k ↦ (C₂ * (k + 1 : ℝ) ^ p) * ρ ^ k
    have hu : Summable u := by
      have hs := summable_pow_mul_geometric_of_norm_lt_one p hρ_norm
      have hshift : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ p) * ρ ^ (k + 1) := by
        simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).2 hs
      by_cases hρ0 : ρ = 0
      · refine summable_of_ne_finset_zero (s := {0}) fun k hk ↦ ?_
        rw [Finset.mem_singleton] at hk
        simp [u, hρ0, zero_pow hk]
      · refine ((hshift.mul_right ρ⁻¹).mul_left C₂).congr fun k ↦ ?_
        dsimp [u]
        calc C₂ * ((k + 1 : ℝ) ^ p * ρ ^ (k + 1) * ρ⁻¹)
            = C₂ * (k + 1 : ℝ) ^ p * (ρ ^ k * (ρ * ρ⁻¹)) := by rw [pow_succ]; ring
          _ = C₂ * (k + 1 : ℝ) ^ p * ρ ^ k := by rw [mul_inv_cancel₀ hρ0, mul_one]
    refine ⟨u, hu, fun k w hw ↦ ?_⟩
    have hderiv : iteratedDeriv p (F₂ k) w =
        ((c * q) ^ (k + 1) / (((k + 1 : ℕ) : ℂ) * (1 - q ^ (k + 1)))) *
          (k + 1 : ℂ) ^ p * Complex.exp ((k + 1 : ℂ) * w) := by
      have hfun : F₂ k = fun z : ℂ ↦
          ((c * q) ^ (k + 1) / (((k + 1 : ℕ) : ℂ) * (1 - q ^ (k + 1)))) *
            Complex.exp ((k + 1 : ℂ) * z) := rfl
      rw [hfun, iteratedDeriv_const_mul_exp_linear, mul_assoc]
    have hnorm_F₂ : ‖iteratedDeriv p (F₂ k) w‖ =
        ‖c * q‖ ^ (k + 1) / ((k + 1 : ℝ) * ‖1 - q ^ (k + 1)‖) *
          (k + 1 : ℝ) ^ p * Real.exp (((k + 1 : ℂ) * w).re) := by
      rw [hderiv, norm_mul, norm_mul, norm_div, norm_pow, norm_mul, norm_mul,
        show ((k + 1 : ℕ) : ℂ) = ((k + 1 : ℝ) : ℂ) by push_cast; rfl,
        show (k + 1 : ℂ) = ((k + 1 : ℝ) : ℂ) by push_cast; rfl,
        norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity), Complex.norm_exp]
    have h1q : 1 - ‖q‖ ≤ ((k + 1 : ℕ) : ℝ) * ‖1 - q ^ (k + 1)‖ := by
      have hrev := norm_sub_norm_le (1 : ℂ) (q ^ (k + 1))
      rw [norm_one, norm_pow] at hrev
      have hpow : ‖q‖ ^ (k + 1) ≤ ‖q‖ := by
        simpa only [pow_one] using pow_le_pow_of_le_one (norm_nonneg q) hq.le (Nat.succ_pos k)
      have h1 : 1 - ‖q‖ ≤ ‖1 - q ^ (k + 1)‖ := by linarith
      simpa only [one_mul] using
        mul_le_mul (by exact_mod_cast Nat.succ_pos k : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ)) h1
          (sub_pos.mpr hq).le (by positivity)
    have hinv : (((k + 1 : ℝ)) * ‖1 - q ^ (k + 1)‖)⁻¹ ≤ (1 - ‖q‖)⁻¹ := by
      rw [← show ((k + 1 : ℕ) : ℝ) = (k + 1 : ℝ) by push_cast; rfl]
      exact inv_anti₀ (sub_pos.mpr hq) h1q
    have hexp_le : Real.exp (((k + 1 : ℂ) * w).re) ≤ Real.exp ((k + 1 : ℝ) * r) := by
      refine Real.exp_le_exp.mpr ?_
      rw [Metric.mem_ball, dist_zero_right] at hw
      calc ((k + 1 : ℂ) * w).re ≤ ‖(k + 1 : ℂ) * w‖ := Complex.re_le_norm _
        _ = (k + 1 : ℝ) * ‖w‖ := by
            rw [norm_mul, show ((k + 1 : ℂ)) = ((k + 1 : ℝ) : ℂ) by push_cast; rfl,
              Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        _ ≤ (k + 1 : ℝ) * r := mul_le_mul_of_nonneg_left hw.le (by positivity)
    have hexp_split : Real.exp ((k + 1 : ℝ) * r) = Real.exp r * (Real.exp r) ^ k := by
      rw [add_mul, one_mul, Real.exp_add, ← Real.exp_nat_mul, mul_comm (k : ℝ), mul_comm]
    have hcq_split : ‖c * q‖ ^ (k + 1) = ‖c * q‖ * ‖c * q‖ ^ k := pow_succ' _ _
    have hle_step : ‖c * q‖ ^ (k + 1) / ((k + 1 : ℝ) * ‖1 - q ^ (k + 1)‖) *
          (k + 1 : ℝ) ^ p * Real.exp (((k + 1 : ℂ) * w).re) ≤
        ((‖c * q‖ * ‖c * q‖ ^ k) * (1 - ‖q‖)⁻¹) * (k + 1 : ℝ) ^ p *
            (Real.exp r * (Real.exp r) ^ k) := by
      rw [div_eq_mul_inv, hcq_split, ← hexp_split]
      gcongr
    rw [hnorm_F₂]
    refine hle_step.trans_eq ?_
    dsimp [u, C₂, ρ]; rw [mul_pow]; ring
  let g₁ : ℂ → ℂ := fun t ↦ ∑' n : ℕ, F₁ n t
  let g₂ : ℂ → ℂ := fun t ↦ ∑' k : ℕ, F₂ k t
  have heq_balls : Set.EqOn
      (fun t : ℂ ↦ TauCeti.qPochhammerInf q q + g₁ t)
      (fun t : ℂ ↦ TauCeti.qPochhammerInf q q * Complex.exp (g₂ t))
      (Metric.ball (0 : ℂ) r) := by
    intro t ht
    have hct : ‖c * q * Complex.exp t‖ < 1 := by
      rw [Metric.mem_ball, dist_zero_right] at ht
      rw [norm_mul, Complex.norm_exp]
      have hre : t.re ≤ r := (Complex.re_le_norm t).trans ht.le
      exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hre) (norm_nonneg _)).trans_lt hr_lt
    have h1 := (tsum_uchimuraM_genFun hq hct).symm.trans (hball t ht)
    change TauCeti.qPochhammerInf q q + g₁ t = TauCeti.qPochhammerInf q q * Complex.exp (g₂ t)
    rw [← h1]
    dsimp only [g₁, F₁]
    congr 1
    refine tsum_congr fun n ↦ ?_
    rw [mul_pow, ← Complex.exp_nat_mul]
    simp only [Nat.cast_add, Nat.cast_one]
    ring
  have hdiff_LHS : (fun t : ℂ ↦ TauCeti.qPochhammerInf q q + g₁ t) =ᶠ[𝓝 (0 : ℂ)]
      fun t : ℂ ↦ TauCeti.qPochhammerInf q q * Complex.exp (g₂ t) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_pos)] with t ht
    exact heq_balls ht
  have hm_ne : m ≠ 0 := by omega
  have hiter_LHS : iteratedDeriv m (fun t : ℂ ↦ TauCeti.qPochhammerInf q q + g₁ t) 0 =
      uchimuraM m c q := by
    rw [iteratedDeriv_const_add (by omega)]
    have hs₁ := iteratedDeriv_tsum_of_summable_norm Metric.isOpen_ball hF₁_diff m hbound₁ 0
      (Metric.mem_ball_self hr_pos)
    rw [← hs₁.tsum_eq, uchimuraM]
    refine tsum_congr fun n ↦ ?_
    have hfun : F₁ n = fun z : ℂ ↦
        (c ^ (n + 1) * q ^ (n + 1) * TauCeti.qPochhammerInf (q ^ (n + 2)) q) *
          Complex.exp ((n + 1 : ℂ) * z) := rfl
    rw [hfun, iteratedDeriv_const_mul_exp_linear, mul_zero, Complex.exp_zero, mul_one]
    ring
  have hg₂_diff : DifferentiableOn ℂ g₂ (Metric.ball (0 : ℂ) r) := by
    obtain ⟨u, hu, hle⟩ := hbound₂ 0 (Nat.zero_le m)
    exact Complex.differentiableOn_tsum_of_summable_norm hu hF₂_diff Metric.isOpen_ball
      fun k w hw ↦ by simpa using hle k w hw
  have hg₂_cd : ContDiffAt ℂ ⊤ g₂ 0 :=
    ((hg₂_diff.analyticOnNhd Metric.isOpen_ball).contDiffOn
      Metric.isOpen_ball.uniqueDiffOn).contDiffAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_pos))
  have hiter_RHS :
      iteratedDeriv m (fun t : ℂ ↦ TauCeti.qPochhammerInf q q * Complex.exp (g₂ t)) 0 =
        TauCeti.qPochhammerInf q q / TauCeti.qPochhammerInf (c * q) q *
          completeBellPoly m (fun j ↦ divisorK j c q) := by
    rw [iteratedDeriv_const_mul_exp hg₂_cd]
    have hexp0 : TauCeti.qPochhammerInf q q * Complex.exp (g₂ 0) =
        TauCeti.qPochhammerInf q q / TauCeti.qPochhammerInf (c * q) q := by
      have h0 := hball 0 (Metric.mem_ball_self hr_pos)
      simpa [g₂, F₂] using h0.symm
    rw [hexp0]
    congr 1
    refine completeBellPoly_congr fun j hj1 hjm ↦ ?_
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hj1
    have hs₂ := iteratedDeriv_tsum_of_summable_norm Metric.isOpen_ball hF₂_diff (d + 1)
      (fun p hp ↦ hbound₂ p (le_trans hp hjm)) 0 (Metric.mem_ball_self hr_pos)
    rw [← hs₂.tsum_eq, ← divisorS_eq_divisorK d hq hcq, divisorS]
    refine tsum_congr fun k ↦ ?_
    have hfun : F₂ k = fun z : ℂ ↦
        ((c * q) ^ (k + 1) / (((k + 1 : ℕ) : ℂ) * (1 - q ^ (k + 1)))) *
          Complex.exp ((k + 1 : ℂ) * z) := rfl
    rw [hfun, iteratedDeriv_const_mul_exp_linear, mul_zero, Complex.exp_zero, mul_one]
    have hk1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    rw [pow_succ ((k + 1 : ℂ)) d, mul_pow]
    push_cast
    field_simp [hk1]
  rw [← hiter_LHS, hdiff_LHS.iteratedDeriv_eq m, hiter_RHS]

/-- **Uchimura's Bell-polynomial identity** ($c = 1$ specialization): for every $m \ge 1$ and
$\lVert q \rVert < 1$,
$$M_{m, 1}(q) = Y_m\bigl(K_{1, 1}(q), \dots, K_{m, 1}(q)\bigr).$$ -/
theorem uchimuraM_one_eq_completeBellPoly {m : ℕ} (hm : 1 ≤ m) {q : ℂ} (hq : ‖q‖ < 1) :
    uchimuraM m 1 q = completeBellPoly m (fun j ↦ divisorK j 1 q) := by
  have h := uchimuraM_eq_qPochhammerInf_div_mul_completeBellPoly hm hq
    (by simpa [one_mul] using hq : ‖(1 : ℂ) * q‖ < 1)
  rwa [one_mul, div_self (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq), one_mul] at h

/-- Classical Uchimura identity ($m = 1, c = 1$): for $\lVert q \rVert < 1$,
$\sum_{n = 1}^\infty n q^n (q^{n + 1}; q)_\infty = \sum_{n = 1}^\infty \sigma_0(n) q^n$. -/
theorem uchimuraM_one_one {q : ℂ} (hq : ‖q‖ < 1) :
    uchimuraM 1 1 q = divisorK 1 1 q := by
  rw [uchimuraM_one_eq_completeBellPoly le_rfl hq, completeBellPoly_one]


/-- Concrete non-vacuity check: $\sigma_{1, 2}(6) = 1 \cdot 2^1 + 2 \cdot 2^2 + 3 \cdot 2^3 +
6 \cdot 2^6 = 418$. -/
theorem weightedDivisorSum_one_two_six : weightedDivisorSum 1 2 6 = 418 := by
  have hdiv : (6 : ℕ).divisors = {1, 2, 3, 6} := by decide
  rw [weightedDivisorSum_def, hdiv]
  norm_num

end GeneralizedDivisors

end Papers.arxiv_2405_01877
