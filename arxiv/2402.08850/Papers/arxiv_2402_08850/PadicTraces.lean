module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernard de Mathan, "Simultaneous
   Diophantine approximation with a divisibility condition", arXiv:2402.08850,
   https://arxiv.org/abs/2402.08850, DOI: https://doi.org/10.5802/jtnb.1303. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.Padics.Complex

import Mathlib.NumberTheory.NumberField.Norm
import TauCeti.NumberTheory.LocalField.FiniteExtension.IntermediateField
import TauCeti.NumberTheory.LocalField.InertiaDegree
import TauCeti.NumberTheory.LocalField.Padic

/-!
# p-adic Trace Divisibility for Cubic Units

This module formalizes the arithmetic multiplier `psi`, the $p$-adic norm bound for powers of
cubic algebraic units over $\mathbf{Q}_p$, and the resulting divisibility of traces in cubic
number fields, following Bernard de Mathan, *Simultaneous Diophantine approximation with a
divisibility condition*, `arXiv:2402.08850`.

## Main declarations

* `psi`, `psi_def`, `psi_zero`, `psi_one`, `psi_pos`, `le_psi`, `psi_prime_pow`,
  `psi_coprime_mul`, `psi_mul_le`, `primePow_mul_dvd_psi`: the multiplicative arithmetic function
  $\psi(D) = D \prod_{p \mid D} (p^6 - 1)$ on positive integers (with $\psi(0) = 0$) and its
  basic order, multiplicativity, and divisibility properties.
* `norm_one_add_pow_prime_sub_one_le`: ultrametric binomial estimate
  $\|(1 + u)^p - 1\| \le \|u\| \max(p^{-1}, \|u\|^{p-1})$ for $\|u\| < 1$ in `PadicAlgCl p`.
* `norm_one_add_pow_prime_pow_sub_one_le`: iterated bound
  $\|(1 + u)^{p^\nu} - 1\| \le p^{-\nu} \|u\|$ for $\|u\| \le p^{-1/(p-1)}$.
* `norm_pow_psi_primePow_sub_one_lt`: for $\zeta \in \Omega_p$ of degree at most $3$ over
  $\mathbf{Q}_p$ with $\|\zeta\| = 1$ and $\nu > 0$,
  $\|\zeta^{(p^6 - 1) p^\nu} - 1\| < p^{-\nu + 1}$.
* `dvd_trace_mul_pow_psi`, `exists_int_mul_eq_trace_mul_pow_psi`: for a cubic number field $E$,
  $\theta \in \mathcal{O}_E$ with $\mathrm{Tr}_{E/\mathbf{Q}}(\theta) = 0$, a unit
  $\zeta \in \mathcal{O}_E^\times$, and $D > 0$, $D$ divides
  $\mathrm{Tr}_{E/\mathbf{Q}}(\theta \zeta^{\psi(D)})$.

## Source correspondence

* `main.tex`:
  - Section 1, lines 151–152: `psi` and its multiplicativity API.
  - Section 3, Lemma 3.1 (lines 296–315): `norm_one_add_pow_prime_sub_one_le`,
    `norm_one_add_pow_prime_pow_sub_one_le`, and `norm_pow_psi_primePow_sub_one_lt`.
  - Section 3, Lemma 3.2 (lines 317–325): `dvd_trace_mul_pow_psi` and
    `exists_int_mul_eq_trace_mul_pow_psi`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_08850

open scoped IntermediateField NumberField Polynomial

section ArithmeticPsi

/-- The arithmetic function $\psi(D) = D \prod_{p \mid D} (p^6 - 1)$ for $D > 0$, with
$\psi(0) = 0$. -/
def psi (D : ℕ) : ℕ :=
  if D = 0 then 0 else D * ∏ p ∈ D.primeFactors, (p ^ 6 - 1)

/-- Definitional unfolding of `psi`. -/
theorem psi_def (D : ℕ) :
    psi D = if D = 0 then 0 else D * ∏ p ∈ D.primeFactors, (p ^ 6 - 1) := by
  rfl

/-- Value of `psi` at `0`. -/
@[simp, grind =]
theorem psi_zero : psi 0 = 0 := by
  simp [psi]

/-- Value of `psi` at `1`. -/
@[simp, grind =]
theorem psi_one : psi 1 = 1 := by
  simp [psi]

private lemma one_le_prod_primeFactors_pow_six_sub_one (D : ℕ) :
    1 ≤ ∏ p ∈ D.primeFactors, (p ^ 6 - 1) := by
  refine Finset.one_le_prod fun p hp ↦ ?_
  have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
  have hp6 : 2 ^ 6 ≤ p ^ 6 := Nat.pow_le_pow_left hp2 6
  omega

/-- For every positive integer `D`, `psi D` is positive. -/
theorem psi_pos {D : ℕ} (hD : 0 < D) : 0 < psi D := by
  rw [psi, ite_eq_right hD.ne']
  exact Nat.mul_pos hD (one_le_prod_primeFactors_pow_six_sub_one D)

/-- Every natural number `D` satisfies `D ≤ psi D`. -/
theorem le_psi (D : ℕ) : D ≤ psi D := by
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · simp
  · rw [psi, ite_eq_right hD.ne']
    exact Nat.le_mul_of_pos_right D (one_le_prod_primeFactors_pow_six_sub_one D)

/-- On a positive prime power `p ^ ν`, `psi (p ^ ν) = (p ^ 6 - 1) * p ^ ν`. -/
@[simp]
theorem psi_prime_pow {p ν : ℕ} (hp : Nat.Prime p) (hν : 0 < ν) :
    psi (p ^ ν) = (p ^ 6 - 1) * p ^ ν := by
  have hne : p ^ ν ≠ 0 := pow_ne_zero ν hp.ne_zero
  rw [psi, ite_eq_right hne, Nat.primeFactors_pow p hν.ne', hp.primeFactors,
    Finset.prod_singleton, mul_comm]

/-- Multiplicativity of `psi` on coprime natural numbers: `psi (m * n) = psi m * psi n`. -/
theorem psi_coprime_mul {m n : ℕ} (hcop : Nat.Coprime m n) :
    psi (m * n) = psi m * psi n := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hmn : m * n ≠ 0 := mul_ne_zero hm.ne' hn.ne'
  rw [psi, ite_eq_right hmn, psi, ite_eq_right hm.ne', psi, ite_eq_right hn.ne',
    Nat.primeFactors_mul hm.ne' hn.ne', Finset.prod_union hcop.disjoint_primeFactors]
  ring

/-- Submultiplicativity of `psi` on positive integers: `psi (G * D) ≤ psi G * psi D`. -/
theorem psi_mul_le {G D : ℕ} (hG : 0 < G) (hD : 0 < D) :
    psi (G * D) ≤ psi G * psi D := by
  have hGD : G * D ≠ 0 := mul_ne_zero hG.ne' hD.ne'
  rw [psi, ite_eq_right hGD, psi, ite_eq_right hG.ne', psi, ite_eq_right hD.ne',
    Nat.primeFactors_mul hG.ne' hD.ne']
  have hprod : ∏ p ∈ G.primeFactors ∪ D.primeFactors, (p ^ 6 - 1) ≤
      (∏ p ∈ G.primeFactors, (p ^ 6 - 1)) * ∏ p ∈ D.primeFactors, (p ^ 6 - 1) := by
    rw [← Finset.prod_union_inter]
    exact Nat.le_mul_of_pos_right _ <| Finset.prod_pos fun p hp ↦ by
      have hp2 : 2 ≤ p :=
        (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1).two_le
      have hp6 : 2 ^ 6 ≤ p ^ 6 := Nat.pow_le_pow_left hp2 6
      omega
  calc
    G * D * ∏ p ∈ G.primeFactors ∪ D.primeFactors, (p ^ 6 - 1)
      ≤ G * D * ((∏ p ∈ G.primeFactors, (p ^ 6 - 1)) *
          ∏ p ∈ D.primeFactors, (p ^ 6 - 1)) := Nat.mul_le_mul_left _ hprod
    _ = (G * ∏ p ∈ G.primeFactors, (p ^ 6 - 1)) *
          (D * ∏ p ∈ D.primeFactors, (p ^ 6 - 1)) := by ring

/-- If a prime power `p ^ ν` (`ν > 0`) divides a positive integer `D`, then
`(p ^ 6 - 1) * p ^ ν` divides `psi D`. -/
theorem primePow_mul_dvd_psi {p ν D : ℕ} (hp : Nat.Prime p) (hν : 0 < ν)
    (hdvd : p ^ ν ∣ D) (hD : 0 < D) : (p ^ 6 - 1) * p ^ ν ∣ psi D := by
  have hp_dvd : p ∣ D := (dvd_pow_self p hν.ne').trans hdvd
  have hmem : p ∈ D.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hp_dvd, hD.ne'⟩
  rw [psi, ite_eq_right hD.ne', mul_comm D]
  exact mul_dvd_mul (Finset.dvd_prod_of_mem (fun q ↦ q ^ 6 - 1) hmem) hdvd

end ArithmeticPsi

section PadicUnitPowers

private lemma norm_choose_prime_eq {p k : ℕ} [hp : Fact p.Prime]
    (hk0 : 0 < k) (hkp : k < p) :
    ‖(p.choose k : PadicAlgCl p)‖ = (p : ℝ)⁻¹ := by
  have hpos : 0 < p.choose k := Nat.choose_pos hkp.le
  have hne : ((p.choose k : ℕ) : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  have hcoe : (p.choose k : PadicAlgCl p) = ((p.choose k : ℚ_[p]) : PadicAlgCl p) := by
    norm_cast
  rw [hcoe, PadicAlgCl.norm_extends, Padic.norm_eq_zpow_neg_valuation hne, Padic.valuation_natCast]
  have hlog : Nat.log p p < 2 := by
    rw [Nat.log_lt_iff_lt_pow hp.out.one_lt hp.out.ne_zero]
    nlinarith [hp.out.one_lt]
  have hmult : multiplicity p (p.choose k) = 1 := by
    rw [multiplicity_choose hkp.le hlog, Nat.Ico_succ_singleton]
    have hpred : p ^ 1 ≤ k % p ^ 1 + (p - k) % p ^ 1 := by
      simp [Nat.mod_eq_of_lt hkp, Nat.mod_eq_of_lt (Nat.sub_lt hp.out.pos hk0),
        Nat.add_sub_cancel' hkp.le]
    rw [Finset.filter_singleton, ite_eq_left hpred, Finset.card_singleton]
  rw [hmult, Nat.cast_one, zpow_neg_one]

/-- Ultrametric binomial estimate in `PadicAlgCl p`: for `‖u‖ < 1`,
`‖(1 + u) ^ p - 1‖ ≤ ‖u‖ * max ((p : ℝ)⁻¹) (‖u‖ ^ (p - 1))`. -/
theorem norm_one_add_pow_prime_sub_one_le {p : ℕ} [hp : Fact p.Prime] {u : PadicAlgCl p}
    (hu : ‖u‖ < 1) :
    ‖(1 + u) ^ p - 1‖ ≤ ‖u‖ * max ((p : ℝ)⁻¹) (‖u‖ ^ (p - 1)) := by
  have hp_pos : 0 < p := hp.out.pos
  have hexp : (1 + u) ^ p - 1 =
      (∑ k ∈ Finset.Ico 1 p, (p.choose k : PadicAlgCl p) * u ^ k) + u ^ p := by
    rw [add_comm (1 : PadicAlgCl p) u, add_pow, Finset.sum_range_succ, Finset.range_eq_Ico,
      Finset.sum_eq_sum_Ico_succ_bot hp_pos]
    simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.cast_one, Nat.choose_self]
    have hsum : ∑ k ∈ Finset.Ico 1 p, u ^ k * (p.choose k : PadicAlgCl p) =
        ∑ k ∈ Finset.Ico 1 p, (p.choose k : PadicAlgCl p) * u ^ k :=
      Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    rw [hsum]
    ring
  let B : ℝ := ‖u‖ * max ((p : ℝ)⁻¹) (‖u‖ ^ (p - 1))
  have hB : 0 ≤ B := by positivity
  have hup : ‖u ^ p‖ ≤ B := by
    have hpow : ‖u‖ ^ p = ‖u‖ * ‖u‖ ^ (p - 1) := by
      calc
        ‖u‖ ^ p = ‖u‖ ^ (p - 1 + 1) := by congr 1; omega
        _ = ‖u‖ * ‖u‖ ^ (p - 1) := pow_succ' _ _
    rw [norm_pow, hpow]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg u)
  have hsum_le : ‖∑ k ∈ Finset.Ico 1 p, (p.choose k : PadicAlgCl p) * u ^ k‖ ≤ B := by
    have : IsUltrametricDist (PadicAlgCl p) := inferInstance
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hB fun k hk ↦ ?_
    rw [Finset.mem_Ico] at hk
    rw [norm_mul, norm_pow, norm_choose_prime_eq hk.1 hk.2]
    have huk : ‖u‖ ^ k ≤ ‖u‖ := by
      have h1 : ‖u‖ ^ k ≤ ‖u‖ ^ 1 := pow_le_pow_of_le_one (norm_nonneg u) hu.le hk.1
      simpa using h1
    calc
      (p : ℝ)⁻¹ * ‖u‖ ^ k ≤ (p : ℝ)⁻¹ * ‖u‖ :=
        mul_le_mul_of_nonneg_left huk (by positivity)
      _ = ‖u‖ * (p : ℝ)⁻¹ := mul_comm _ _
      _ ≤ B := mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg u)
  rw [hexp]
  exact (PadicAlgCl.isNonarchimedean p _ _).trans (max_le hsum_le hup)

private lemma norm_one_add_pow_prime_sub_one_le_inv {p : ℕ} [hp : Fact p.Prime]
    {u : PadicAlgCl p} (hu : ‖u‖ ≤ (p : ℝ) ^ (-1 / ((p : ℝ) - 1))) :
    ‖(1 + u) ^ p - 1‖ ≤ (p : ℝ)⁻¹ * ‖u‖ := by
  have hp1 : (1 : ℝ) < p := Nat.one_lt_cast.mpr hp.out.one_lt
  have hp_sub_pos : 0 < (p : ℝ) - 1 := sub_pos.mpr hp1
  have hu_lt : ‖u‖ < 1 :=
    hu.trans_lt (Real.rpow_lt_one_of_one_lt_of_neg hp1
      (div_neg_of_neg_of_pos (by norm_num) hp_sub_pos))
  have hpow_le : ‖u‖ ^ (p - 1) ≤ (p : ℝ)⁻¹ := by
    have h1 : ‖u‖ ^ (p - 1) ≤ ((p : ℝ) ^ (-1 / ((p : ℝ) - 1))) ^ (p - 1) :=
      pow_le_pow_left₀ (norm_nonneg u) hu (p - 1)
    have hexp : ((p : ℝ) ^ (-1 / ((p : ℝ) - 1))) ^ (p - 1) = (p : ℝ)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        Nat.cast_sub hp.out.one_lt.le, Nat.cast_one,
        div_mul_cancel₀ _ hp_sub_pos.ne', Real.rpow_neg_one]
    exact h1.trans_eq hexp
  have hstep := norm_one_add_pow_prime_sub_one_le hu_lt
  rwa [max_eq_left hpow_le, mul_comm] at hstep

/-- Iterated ultrametric power bound in `PadicAlgCl p`: if `‖u‖ ≤ p ^ (-1 / (p - 1))`, then
for every `ν : ℕ`, `‖(1 + u) ^ (p ^ ν) - 1‖ ≤ p ^ (-(ν : ℤ)) * ‖u‖`. -/
theorem norm_one_add_pow_prime_pow_sub_one_le {p : ℕ} [hp : Fact p.Prime]
    {u : PadicAlgCl p} (hu : ‖u‖ ≤ (p : ℝ) ^ (-1 / ((p : ℝ) - 1))) (ν : ℕ) :
    ‖(1 + u) ^ (p ^ ν) - 1‖ ≤ (p : ℝ) ^ (-(ν : ℤ)) * ‖u‖ := by
  induction ν with
  | zero => simp
  | succ ν ih =>
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
    have hp_inv_le : (p : ℝ) ^ (-(ν : ℤ)) ≤ 1 := by
      rw [← zpow_zero (p : ℝ)]
      exact zpow_le_zpow_right₀ (Nat.one_le_cast.mpr hp.out.one_lt.le) (by omega)
    set w : PadicAlgCl p := (1 + u) ^ (p ^ ν) - 1
    have hw_le : ‖w‖ ≤ (p : ℝ) ^ (-1 / ((p : ℝ) - 1)) := by
      calc
        ‖w‖ ≤ (p : ℝ) ^ (-(ν : ℤ)) * ‖u‖ := ih
        _ ≤ 1 * ‖u‖ := mul_le_mul_of_nonneg_right hp_inv_le (norm_nonneg u)
        _ = ‖u‖ := one_mul _
        _ ≤ (p : ℝ) ^ (-1 / ((p : ℝ) - 1)) := hu
    have hstep := norm_one_add_pow_prime_sub_one_le_inv hw_le
    have hpow_eq : (1 + u) ^ (p ^ (ν + 1)) - 1 = (1 + w) ^ p - 1 := by
      simp [w, pow_succ, pow_mul]
    rw [hpow_eq]
    calc
      ‖(1 + w) ^ p - 1‖ ≤ (p : ℝ)⁻¹ * ‖w‖ := hstep
      _ ≤ (p : ℝ)⁻¹ * ((p : ℝ) ^ (-(ν : ℤ)) * ‖u‖) :=
        mul_le_mul_of_nonneg_left ih (by positivity)
      _ = (p : ℝ) ^ (-((ν + 1 : ℕ) : ℤ)) * ‖u‖ := by
        rw [← mul_assoc, ← zpow_neg_one, ← zpow_add₀ hp_pos.ne']
        congr 2
        omega

private lemma norm_coe_eq_norm_algebraicExtension {p : ℕ} [Fact p.Prime]
    (M : IntermediateField ℚ_[p] (PadicAlgCl p)) (x : M) :
    @norm M (TauCeti.algebraicExtensionNormedField ℚ_[p] M).toNorm x = ‖(x : PadicAlgCl p)‖ := by
  let f : AbsoluteValue M ℝ :=
    { toFun y := ‖(y : PadicAlgCl p)‖
      map_mul' y z := by simp
      nonneg' y := norm_nonneg _
      eq_zero' y := by simp
      add_le' y z := norm_add_le _ _ }
  have hf : ∀ r : ℚ_[p], f (algebraMap ℚ_[p] M r) =
      TauCeti.normalizedAbsoluteValue ℚ_[p] r := by
    intro r
    change ‖((algebraMap ℚ_[p] M r : M) : PadicAlgCl p)‖ = _
    have hmap : ((algebraMap ℚ_[p] M r : M) : PadicAlgCl p) = (r : PadicAlgCl p) := by
      simp
    rw [hmap, PadicAlgCl.norm_extends, ← coe_nnNorm,
      ← Padic.normalizedAbsoluteValue_eq_nnnorm p r]
    norm_cast
  exact (TauCeti.algebraicExtensionNormedField_norm_unique ℚ_[p] hf x).symm

private lemma valuation_lt_one_iff_norm_coe_lt_one {p : ℕ} [Fact p.Prime]
    (M : IntermediateField ℚ_[p] (PadicAlgCl p))
    [ValuativeRel M] [ValuativeExtension ℚ_[p] M] (x : M) :
    ValuativeRel.valuation M x < 1 ↔ ‖(x : PadicAlgCl p)‖ < 1 := by
  have hv1 : (1 : M) ≤ᵥ x ↔ (1 : ℝ) ≤ ‖(x : PadicAlgCl p)‖ := by
    have hvle := TauCeti.vle_iff_algebraicExtensionNormedField_norm_le ℚ_[p] (1 : M) x
    rw [norm_coe_eq_norm_algebraicExtension M 1,
      norm_coe_eq_norm_algebraicExtension M x] at hvle
    simpa using hvle
  have hv2 : (1 : M) ≤ᵥ x ↔ 1 ≤ ValuativeRel.valuation M x := by
    rw [(ValuativeRel.valuation M).vle_iff_le, map_one]
  rw [← not_le, ← not_le, ← hv2, hv1]

private lemma norm_pow_six_sub_one_sub_one_lt_one {p : ℕ} [Fact p.Prime]
    (ζ : PadicAlgCl p) (hdeg : (minpoly ℚ_[p] ζ).natDegree ≤ 3) (hnorm : ‖ζ‖ = 1) :
    ‖ζ ^ (p ^ 6 - 1) - 1‖ < 1 := by
  let M : IntermediateField ℚ_[p] (PadicAlgCl p) := ℚ_[p]⟮ζ⟯
  have hζ_int : IsIntegral ℚ_[p] ζ := (Algebra.IsAlgebraic.isAlgebraic ζ).isIntegral
  have : FiniteDimensional ℚ_[p] M := IntermediateField.adjoin.finiteDimensional hζ_int
  have hfinM : Module.finrank ℚ_[p] M = (minpoly ℚ_[p] ζ).natDegree :=
    IntermediateField.adjoin.finrank hζ_int
  let : ValuativeRel M := TauCeti.finiteIntermediateFieldValuativeRel ℚ_[p] (PadicAlgCl p) M
  let : TopologicalSpace M := TauCeti.finiteIntermediateFieldTopology ℚ_[p] (PadicAlgCl p) M
  have : ValuativeExtension ℚ_[p] M :=
    TauCeti.finiteIntermediateField_valuativeExtension ℚ_[p] (PadicAlgCl p) M
  have : IsNonarchimedeanLocalField M :=
    TauCeti.finiteIntermediateField_isNonarchimedeanLocalField ℚ_[p] (PadicAlgCl p) M
  let ζM : M := IntermediateField.AdjoinSimple.gen ℚ_[p] ζ
  have hζM_coe : (ζM : PadicAlgCl p) = ζ := IntermediateField.AdjoinSimple.coe_gen ℚ_[p] ζ
  have hv_le : ValuativeRel.valuation M ζM ≤ 1 := by
    have hvle : ζM ≤ᵥ (1 : M) :=
      (TauCeti.vle_iff_algebraicExtensionNormedField_norm_le ℚ_[p] ζM (1 : M)).mpr (by
        rw [norm_coe_eq_norm_algebraicExtension, norm_coe_eq_norm_algebraicExtension]
        simp [hζM_coe, hnorm])
    simpa using ((ValuativeRel.valuation M).vle_iff_le).mp hvle
  have hv_eq : ValuativeRel.valuation M ζM = 1 := by
    refine le_antisymm hv_le ?_
    rw [← not_lt, valuation_lt_one_iff_norm_coe_lt_one, hζM_coe, hnorm]
    exact lt_irrefl 1
  let ζM_int : (ValuativeRel.valuation M).integer :=
    ⟨ζM, (Valuation.mem_integer_iff _ _).mpr hv_le⟩
  have hu : IsUnit ζM_int :=
    (Valuation.integer.integers (ValuativeRel.valuation M)).isUnit_of_one' hv_eq
  let u : ((ValuativeRel.valuation M).integer)ˣ := hu.unit
  let r : (IsLocalRing.ResidueField (ValuativeRel.valuation M).integer)ˣ :=
    Units.map (IsLocalRing.residue (ValuativeRel.valuation M).integer).toMonoidHom u
  have hf_dvd : TauCeti.inertiaDegree ℚ_[p] M ∣ 6 := by
    have hef : TauCeti.ramificationIndex ℚ_[p] M * TauCeti.inertiaDegree ℚ_[p] M =
        Module.finrank ℚ_[p] M := TauCeti.ramificationIndex_mul_inertiaDegree ℚ_[p] M
    have he_pos : 0 < TauCeti.ramificationIndex ℚ_[p] M := TauCeti.ramificationIndex_pos
    have hf_pos : 0 < TauCeti.inertiaDegree ℚ_[p] M := TauCeti.inertiaDegree_pos
    have hf_le : TauCeti.inertiaDegree ℚ_[p] M ≤ 3 := by
      have : TauCeti.inertiaDegree ℚ_[p] M ≤ Module.finrank ℚ_[p] M := by
        calc
          TauCeti.inertiaDegree ℚ_[p] M
            = 1 * TauCeti.inertiaDegree ℚ_[p] M := (one_mul _).symm
          _ ≤ TauCeti.ramificationIndex ℚ_[p] M * TauCeti.inertiaDegree ℚ_[p] M :=
            Nat.mul_le_mul_right _ he_pos
          _ = Module.finrank ℚ_[p] M := hef
      omega
    interval_cases hf_val : TauCeti.inertiaDegree ℚ_[p] M <;> simp
  have hdvd_pow : p ^ TauCeti.inertiaDegree ℚ_[p] M - 1 ∣ p ^ 6 - 1 :=
    Nat.pow_sub_one_dvd_pow_sub_one p hf_dvd
  have hcard : Nat.card (IsLocalRing.ResidueField (ValuativeRel.valuation M).integer)ˣ =
      p ^ TauCeti.inertiaDegree ℚ_[p] M - 1 := by
    rw [Nat.card_units, TauCeti.natCard_residueField ℚ_[p] M, Padic.natCard_residueField p]
  have hr_pow : r ^ (p ^ 6 - 1) = 1 := by
    obtain ⟨m, hm⟩ := hdvd_pow
    rw [hm, ← hcard, pow_mul, pow_card_eq_one', one_pow]
  have hmem_max : (u : (ValuativeRel.valuation M).integer) ^ (p ^ 6 - 1) - 1 ∈
      IsLocalRing.maximalIdeal (ValuativeRel.valuation M).integer := by
    rw [← IsLocalRing.residue_eq_zero_iff, map_sub, map_pow, map_one]
    have hval := congrArg Units.val hr_pow
    simpa [r] using sub_eq_zero.mpr hval
  have hv_sub : ValuativeRel.valuation M (ζM ^ (p ^ 6 - 1) - 1) < 1 := by
    have hv' := (Valuation.mem_maximalIdeal_iff
      (v := ValuativeRel.valuation M)).mp hmem_max
    simpa [u, ζM_int, hu.unit_spec] using hv'
  have hlt := (valuation_lt_one_iff_norm_coe_lt_one M (ζM ^ (p ^ 6 - 1) - 1)).mp hv_sub
  simpa [hζM_coe] using hlt

private lemma norm_le_rpow_inv_finrank_of_lt_one {p : ℕ} [hp : Fact p.Prime]
    (M : IntermediateField ℚ_[p] (PadicAlgCl p)) [Module.Finite ℚ_[p] M]
    {x : M} (hx : ‖(x : PadicAlgCl p)‖ < 1) :
    ‖(x : PadicAlgCl p)‖ ≤ (p : ℝ) ^ (-1 / (Module.finrank ℚ_[p] M : ℝ)) := by
  let d := Module.finrank ℚ_[p] M
  have hd_pos : 0 < d := Module.finrank_pos
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
  rcases eq_or_ne x 0 with rfl | hx0
  · simp only [ZeroMemClass.coe_zero, norm_zero]
    positivity
  let : ValuativeRel M := TauCeti.finiteIntermediateFieldValuativeRel ℚ_[p] (PadicAlgCl p) M
  let : TopologicalSpace M := TauCeti.finiteIntermediateFieldTopology ℚ_[p] (PadicAlgCl p) M
  have : ValuativeExtension ℚ_[p] M :=
    TauCeti.finiteIntermediateField_valuativeExtension ℚ_[p] (PadicAlgCl p) M
  have : IsNonarchimedeanLocalField M :=
    TauCeti.finiteIntermediateField_isNonarchimedeanLocalField ℚ_[p] (PadicAlgCl p) M
  have hx_lt : ValuativeRel.valuation M x < 1 :=
    (valuation_lt_one_iff_norm_coe_lt_one M x).mpr hx
  let xu : Mˣ := Units.mk0 x hx0
  have hxu_nonneg : 0 ≤ (TauCeti.normalizedValuation M xu).toAdd :=
    (TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg xu).mp
      ((Valuation.mem_integer_iff _ _).mpr hx_lt.le)
  have hxu_ne_zero : (TauCeti.normalizedValuation M xu).toAdd ≠ 0 := by
    intro h0
    have h1 : TauCeti.normalizedValuation M xu = 1 := Multiplicative.toAdd.injective h0
    have hveq : ValuativeRel.valuation M x = 1 :=
      (TauCeti.normalizedValuation_eq_one_iff xu).mp h1
    exact hx_lt.ne hveq
  have hxu_ge_one : (1 : ℤ) ≤ (TauCeti.normalizedValuation M xu).toAdd := by omega
  have hpM : (p : M) ≠ 0 := by
    intro h
    have : (p : ℚ_[p]) = 0 := (algebraMap ℚ_[p] M).injective (by simpa using h)
    exact (Nat.cast_ne_zero.mpr hp.out.ne_zero) this
  let pu : Mˣ := Units.mk0 (p : M) hpM
  have he_le_d : TauCeti.ramificationIndex ℚ_[p] M ≤ d := by
    have hef : TauCeti.ramificationIndex ℚ_[p] M * TauCeti.inertiaDegree ℚ_[p] M = d :=
      TauCeti.ramificationIndex_mul_inertiaDegree ℚ_[p] M
    have hf_pos : 0 < TauCeti.inertiaDegree ℚ_[p] M := TauCeti.inertiaDegree_pos
    calc
      TauCeti.ramificationIndex ℚ_[p] M
        = TauCeti.ramificationIndex ℚ_[p] M * 1 := (mul_one _).symm
      _ ≤ TauCeti.ramificationIndex ℚ_[p] M * TauCeti.inertiaDegree ℚ_[p] M :=
        Nat.mul_le_mul_left _ hf_pos
      _ = d := hef
  have hpu_val : (TauCeti.normalizedValuation M pu).toAdd =
      (TauCeti.ramificationIndex ℚ_[p] M : ℤ) := by
    rw [show pu = Units.mk0 (p : M) hpM from rfl,
      TauCeti.toAdd_normalizedValuation_natCast M p hpM,
      TauCeti.natCastValuation_eq_ramificationIndex_mul (K := ℚ_[p]) p
        (Nat.cast_ne_zero.mpr hp.out.ne_zero),
      Padic.natCastValuation_self p, mul_one]
  have hval_le : (TauCeti.normalizedValuation M pu).toAdd ≤
      (TauCeti.normalizedValuation M (xu ^ d)).toAdd := by
    rw [hpu_val, map_pow, toAdd_pow, nsmul_eq_mul]
    have hd_nonneg : (0 : ℤ) ≤ d := Int.natCast_nonneg d
    calc
      (TauCeti.ramificationIndex ℚ_[p] M : ℤ) ≤ d := Int.ofNat_le.mpr he_le_d
      _ = d * 1 := (mul_one _).symm
      _ ≤ d * (TauCeti.normalizedValuation M xu).toAdd :=
        Int.mul_le_mul_of_nonneg_left hxu_ge_one hd_nonneg
  have hv_le : ValuativeRel.valuation M (x ^ d) ≤ ValuativeRel.valuation M (p : M) := by
    have h1 := (TauCeti.toAdd_normalizedValuation_le_iff_valuation_le pu (xu ^ d)).mp hval_le
    simpa [pu, xu] using h1
  have hpow_le : ‖(x : PadicAlgCl p)‖ ^ d ≤ (p : ℝ)⁻¹ := by
    have hvle : (x ^ d : M) ≤ᵥ (p : M) :=
      ((ValuativeRel.valuation M).vle_iff_le).mpr hv_le
    have hnorm := (TauCeti.vle_iff_algebraicExtensionNormedField_norm_le ℚ_[p]
      (x ^ d : M) (p : M)).mp hvle
    rw [norm_coe_eq_norm_algebraicExtension M (x ^ d),
      norm_coe_eq_norm_algebraicExtension M (p : M), IntermediateField.coe_pow, norm_pow] at hnorm
    have hp_norm : ‖((p : M) : PadicAlgCl p)‖ = (p : ℝ)⁻¹ := by
      have hp_eq : ((p : M) : PadicAlgCl p) = ((p : ℚ_[p]) : PadicAlgCl p) := by norm_cast
      rw [hp_eq, PadicAlgCl.norm_extends, Padic.norm_p]
    exact hnorm.trans hp_norm.le
  have hd_real : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
  calc
    ‖(x : PadicAlgCl p)‖
      = (‖(x : PadicAlgCl p)‖ ^ d) ^ (1 / (d : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), one_div,
          mul_inv_cancel₀ hd_real.ne', Real.rpow_one]
    _ ≤ ((p : ℝ)⁻¹) ^ (1 / (d : ℝ)) :=
        Real.rpow_le_rpow (pow_nonneg (norm_nonneg _) d) hpow_le (by positivity)
    _ = (p : ℝ) ^ (-1 / (d : ℝ)) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_mul hp_pos.le, neg_one_mul, neg_div]

private lemma norm_pow_sub_one_lt_of_le_rpow {p : ℕ} [hp : Fact p.Prime] {w : PadicAlgCl p}
    (hw_lt : ‖w‖ < 1) (hw_le : ‖w‖ ≤ (p : ℝ) ^ (-1 / ((p : ℝ) - 1))) (m : ℕ) :
    ‖(1 + w) ^ (p ^ m) - 1‖ < (p : ℝ) ^ (-(m : ℤ) + 1) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
  have hp_gt_one : (1 : ℝ) < p := Nat.one_lt_cast.mpr hp.out.one_lt
  have hz := norm_one_add_pow_prime_pow_sub_one_le hw_le m
  have hzpos : (0 : ℝ) < (p : ℝ) ^ (-(m : ℤ)) := zpow_pos hp_pos _
  calc
    ‖(1 + w) ^ (p ^ m) - 1‖ ≤ (p : ℝ) ^ (-(m : ℤ)) * ‖w‖ := hz
    _ < (p : ℝ) ^ (-(m : ℤ)) * 1 := mul_lt_mul_of_pos_left hw_lt hzpos
    _ < (p : ℝ) ^ (-(m : ℤ)) * (p : ℝ) := by
      rw [mul_one]
      exact (lt_mul_iff_one_lt_right hzpos).mpr hp_gt_one
    _ = (p : ℝ) ^ (-(m : ℤ) + 1) := by
      calc
        (p : ℝ) ^ (-(m : ℤ)) * (p : ℝ)
          = (p : ℝ) ^ (-(m : ℤ)) * (p : ℝ) ^ (1 : ℤ) := by rw [zpow_one]
        _ = (p : ℝ) ^ (-(m : ℤ) + 1) := (zpow_add₀ hp_pos.ne' _ _).symm

private lemma norm_pow_sub_one_lt_of_le_inv {p : ℕ} [hp : Fact p.Prime] {w : PadicAlgCl p}
    (hw_inv : ‖w‖ ≤ (p : ℝ)⁻¹) (m : ℕ) :
    ‖(1 + w) ^ (p ^ m) - 1‖ < (p : ℝ) ^ (-((m + 1 : ℕ) : ℤ) + 1) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
  have hp_gt_one : (1 : ℝ) < p := Nat.one_lt_cast.mpr hp.out.one_lt
  have hpow_le : (p : ℝ)⁻¹ ≤ (p : ℝ) ^ (-1 / ((p : ℝ) - 1)) := by
    rw [← Real.rpow_neg_one]
    refine Real.rpow_le_rpow_of_exponent_le hp_gt_one.le ?_
    have hp1 : (1 : ℝ) ≤ (p : ℝ) - 1 := by
      have : (2 : ℝ) ≤ p := Nat.ofNat_le_cast.mpr hp.out.two_le
      linarith
    rw [neg_div, neg_le_neg_iff, div_le_one (by linarith)]
    exact hp1
  have hz := norm_one_add_pow_prime_pow_sub_one_le (hw_inv.trans hpow_le) m
  have hzpos : (0 : ℝ) < (p : ℝ) ^ (-(m : ℤ)) := zpow_pos hp_pos _
  calc
    ‖(1 + w) ^ (p ^ m) - 1‖ ≤ (p : ℝ) ^ (-(m : ℤ)) * ‖w‖ := hz
    _ ≤ (p : ℝ) ^ (-(m : ℤ)) * (p : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hw_inv hzpos.le
    _ < (p : ℝ) ^ (-(m : ℤ)) * 1 :=
      mul_lt_mul_of_pos_left (inv_lt_one_of_one_lt₀ hp_gt_one) hzpos
    _ = (p : ℝ) ^ (-((m + 1 : ℕ) : ℤ) + 1) := by
      rw [mul_one]
      congr 1
      omega

private lemma norm_pow_two_sub_one_lt_of_deg_three {u₀ : PadicAlgCl 2}
    (hu₀_lt : ‖u₀‖ < 1) (hu₀_third : ‖u₀‖ ≤ (2 : ℝ) ^ (-1 / 3 : ℝ)) {ν : ℕ} (hν : 0 < ν) :
    ‖(1 + u₀) ^ (2 ^ ν) - 1‖ < (2 : ℝ) ^ (-(ν : ℤ) + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hν.ne'
  set u₁ : PadicAlgCl 2 := (1 + u₀) ^ 2 - 1
  have hthird_ge : (2 : ℝ)⁻¹ ≤ (2 : ℝ) ^ (-1 / 3 : ℝ) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have hu₁_le : ‖u₁‖ ≤ (2 : ℝ) ^ (-2 / 3 : ℝ) := by
    have hstep := norm_one_add_pow_prime_sub_one_le hu₀_lt
    have hmax : max ((2 : ℝ)⁻¹) (‖u₀‖ ^ (2 - 1)) ≤ (2 : ℝ) ^ (-1 / 3 : ℝ) :=
      max_le hthird_ge (by simpa using hu₀_third)
    calc
      ‖u₁‖ ≤ ‖u₀‖ * max ((2 : ℝ)⁻¹) (‖u₀‖ ^ (2 - 1)) := hstep
      _ ≤ (2 : ℝ) ^ (-1 / 3 : ℝ) * (2 : ℝ) ^ (-1 / 3 : ℝ) :=
        mul_le_mul hu₀_third hmax (by positivity) (by positivity)
      _ = (2 : ℝ) ^ (-2 / 3 : ℝ) := by
        rw [← Real.rpow_add (by norm_num)]
        norm_num
  have hu₁_lt : ‖u₁‖ < 1 :=
    hu₁_le.trans_lt (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simpa [u₁] using hu₁_lt
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    set u₂ : PadicAlgCl 2 := (1 + u₁) ^ 2 - 1
    have h2 : (1 + u₀) ^ (2 ^ (k + 1 + 1)) - 1 = (1 + u₂) ^ (2 ^ k) - 1 := by
      have hexp : (2 ^ (k + 1 + 1) : ℕ) = (2 * 2) * 2 ^ k := by ring
      have hfour : (1 + u₀) ^ (2 * 2) = (1 + u₁) ^ 2 := by
        simp only [u₁, add_sub_cancel]
        ring
      rw [hexp, pow_mul, hfour]
      simp [u₂]
    rw [h2]
    have htwo_thirds_ge : (2 : ℝ)⁻¹ ≤ (2 : ℝ) ^ (-2 / 3 : ℝ) := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have hu₂_lt : ‖u₂‖ < (2 : ℝ)⁻¹ := by
      have hstep := norm_one_add_pow_prime_sub_one_le hu₁_lt
      have hmax : max ((2 : ℝ)⁻¹) (‖u₁‖ ^ (2 - 1)) ≤ (2 : ℝ) ^ (-2 / 3 : ℝ) :=
        max_le htwo_thirds_ge (by simpa using hu₁_le)
      calc
        ‖u₂‖ ≤ ‖u₁‖ * max ((2 : ℝ)⁻¹) (‖u₁‖ ^ (2 - 1)) := hstep
        _ ≤ (2 : ℝ) ^ (-2 / 3 : ℝ) * (2 : ℝ) ^ (-2 / 3 : ℝ) :=
          mul_le_mul hu₁_le hmax (by positivity) (by positivity)
        _ = (2 : ℝ) ^ (-4 / 3 : ℝ) := by
          rw [← Real.rpow_add (by norm_num)]
          norm_num
        _ < (2 : ℝ) ^ (-1 : ℝ) :=
          Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
        _ = (2 : ℝ)⁻¹ := Real.rpow_neg_one 2
    have hexp_eq : -((k + 1 + 1 : ℕ) : ℤ) + 1 = -((k + 1 : ℕ) : ℤ) := by omega
    rw [hexp_eq]
    have hz := norm_one_add_pow_prime_pow_sub_one_le (p := 2) (u := u₂) (by
      calc
        ‖u₂‖ ≤ (2 : ℝ)⁻¹ := hu₂_lt.le
        _ = (2 : ℝ) ^ (-1 / ((2 : ℝ) - 1)) := by norm_num) k
    have hkpos : (0 : ℝ) < (2 : ℝ) ^ (-(k : ℤ)) := zpow_pos (by norm_num) _
    calc
      ‖(1 + u₂) ^ (2 ^ k) - 1‖ ≤ (2 : ℝ) ^ (-(k : ℤ)) * ‖u₂‖ := hz
      _ < (2 : ℝ) ^ (-(k : ℤ)) * (2 : ℝ)⁻¹ := mul_lt_mul_of_pos_left hu₂_lt hkpos
      _ = (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) := by
        rw [← zpow_neg_one, ← zpow_add₀ (by norm_num)]
        congr 1
        omega

/-- For an element `ζ : PadicAlgCl p` of degree at most `3` over `ℚ_[p]` with `‖ζ‖ = 1` and
any positive integer `ν`, `‖ζ ^ ((p ^ 6 - 1) * p ^ ν) - 1‖ < p ^ (-(ν : ℤ) + 1)`. -/
theorem norm_pow_psi_primePow_sub_one_lt {p : ℕ} [hp : Fact p.Prime] (ζ : PadicAlgCl p)
    (hdeg : (minpoly ℚ_[p] ζ).natDegree ≤ 3) (hnorm : ‖ζ‖ = 1) {ν : ℕ} (hν : 0 < ν) :
    ‖ζ ^ ((p ^ 6 - 1) * p ^ ν) - 1‖ < (p : ℝ) ^ (-(ν : ℤ) + 1) := by
  let M : IntermediateField ℚ_[p] (PadicAlgCl p) := ℚ_[p]⟮ζ⟯
  have hζ_int : IsIntegral ℚ_[p] ζ := (Algebra.IsAlgebraic.isAlgebraic ζ).isIntegral
  have : FiniteDimensional ℚ_[p] M := IntermediateField.adjoin.finiteDimensional hζ_int
  have hfinM : Module.finrank ℚ_[p] M = (minpoly ℚ_[p] ζ).natDegree :=
    IntermediateField.adjoin.finrank hζ_int
  set d := Module.finrank ℚ_[p] M
  have hd_pos : 0 < d := Module.finrank_pos
  have hd_le : d ≤ 3 := hfinM ▸ hdeg
  let u₀M : M := (IntermediateField.AdjoinSimple.gen ℚ_[p] ζ) ^ (p ^ 6 - 1) - 1
  let u₀ : PadicAlgCl p := (u₀M : PadicAlgCl p)
  have hu₀_eq : u₀ = ζ ^ (p ^ 6 - 1) - 1 := by
    simp [u₀, u₀M, IntermediateField.AdjoinSimple.coe_gen]
  have hu₀_lt : ‖u₀‖ < 1 := hu₀_eq ▸ norm_pow_six_sub_one_sub_one_lt_one ζ hdeg hnorm
  have hu₀_bound : ‖u₀‖ ≤ (p : ℝ) ^ (-1 / (d : ℝ)) :=
    norm_le_rpow_inv_finrank_of_lt_one M hu₀_lt
  have hpow_rw : ∀ m : ℕ, ζ ^ ((p ^ 6 - 1) * p ^ m) - 1 = (1 + u₀) ^ (p ^ m) - 1 := by
    intro m
    rw [hu₀_eq, add_sub_cancel, ← pow_mul]
  have hp_gt_one : (1 : ℝ) < p := Nat.one_lt_cast.mpr hp.out.one_lt
  by_cases hp2 : p = 2
  · subst hp2
    interval_cases hd_val : d
    · rw [hpow_rw]
      have hu₀_le : ‖u₀‖ ≤ (2 : ℝ) ^ (-1 / ((2 : ℝ) - 1)) := by
        have h1 : (2 : ℝ) ^ (-1 / ((2 : ℝ) - 1)) = (2 : ℝ) ^ (-1 / (1 : ℝ)) := by norm_num
        rw [h1]
        simpa [hd_val] using hu₀_bound
      exact norm_pow_sub_one_lt_of_le_rpow hu₀_lt hu₀_le ν
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hν.ne'
      rw [hpow_rw, pow_succ', pow_mul]
      set u₁ : PadicAlgCl 2 := (1 + u₀) ^ 2 - 1
      have h1 : ((1 + u₀) ^ 2) ^ (2 ^ m) - 1 = (1 + u₁) ^ (2 ^ m) - 1 := by
        simp [u₁]
      rw [h1]
      have hu₀_half : ‖u₀‖ ≤ (2 : ℝ) ^ (-1 / 2 : ℝ) := by
        simpa [hd_val, neg_div] using hu₀_bound
      have hhalf_ge : (2 : ℝ)⁻¹ ≤ (2 : ℝ) ^ (-1 / 2 : ℝ) := by
        rw [← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      have hu₁_le : ‖u₁‖ ≤ (2 : ℝ)⁻¹ := by
        have hstep := norm_one_add_pow_prime_sub_one_le hu₀_lt
        have hmax : max ((2 : ℝ)⁻¹) (‖u₀‖ ^ (2 - 1)) ≤ (2 : ℝ) ^ (-1 / 2 : ℝ) :=
          max_le hhalf_ge (by simpa using hu₀_half)
        calc
          ‖u₁‖ ≤ ‖u₀‖ * max ((2 : ℝ)⁻¹) (‖u₀‖ ^ (2 - 1)) := hstep
          _ ≤ (2 : ℝ) ^ (-1 / 2 : ℝ) * (2 : ℝ) ^ (-1 / 2 : ℝ) :=
            mul_le_mul hu₀_half hmax (by positivity) (by positivity)
          _ = (2 : ℝ)⁻¹ := by
            rw [← Real.rpow_add (by norm_num)]
            norm_num
      exact norm_pow_sub_one_lt_of_le_inv hu₁_le m
    · rw [hpow_rw]
      exact norm_pow_two_sub_one_lt_of_deg_three hu₀_lt (by simpa [hd_val, neg_div] using hu₀_bound)
        hν
  · by_cases hp3 : p = 3
    · subst hp3
      rcases lt_or_eq_of_le hd_le with hd2 | hd3
      · have hu₀_le : ‖u₀‖ ≤ (3 : ℝ) ^ (-1 / ((3 : ℝ) - 1)) := by
          refine hu₀_bound.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
          have hd_le2 : (d : ℝ) ≤ (3 : ℝ) - 1 := by
            have : d ≤ 2 := by omega
            have : (d : ℝ) ≤ 2 := by exact_mod_cast this
            linarith
          have hd_real : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
          rw [neg_div, neg_div, neg_le_neg_iff]
          exact one_div_le_one_div_of_le hd_real hd_le2
        rw [hpow_rw]
        exact norm_pow_sub_one_lt_of_le_rpow hu₀_lt hu₀_le ν
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hν.ne'
        rw [hpow_rw, pow_succ', pow_mul]
        set u₁ : PadicAlgCl 3 := (1 + u₀) ^ 3 - 1
        have h1 : ((1 + u₀) ^ 3) ^ (3 ^ m) - 1 = (1 + u₁) ^ (3 ^ m) - 1 := by
          simp [u₁]
        rw [h1]
        have hu₀_third : ‖u₀‖ ≤ (3 : ℝ) ^ (-1 / 3 : ℝ) := by
          simpa [hd3, neg_div] using hu₀_bound
        have hu₀_sq : ‖u₀‖ ^ (3 - 1) ≤ (3 : ℝ) ^ (-2 / 3 : ℝ) := by
          calc
            ‖u₀‖ ^ (3 - 1) = ‖u₀‖ ^ 2 := rfl
            _ ≤ ((3 : ℝ) ^ (-1 / 3 : ℝ)) ^ 2 := pow_le_pow_left₀ (norm_nonneg u₀) hu₀_third 2
            _ = (3 : ℝ) ^ (-2 / 3 : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
              norm_num
        have hthird_ge : (3 : ℝ)⁻¹ ≤ (3 : ℝ) ^ (-2 / 3 : ℝ) := by
          rw [← Real.rpow_neg_one]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        have hu₁_le : ‖u₁‖ ≤ (3 : ℝ)⁻¹ := by
          have hstep := norm_one_add_pow_prime_sub_one_le hu₀_lt
          calc
            ‖u₁‖ ≤ ‖u₀‖ * max ((3 : ℝ)⁻¹) (‖u₀‖ ^ (3 - 1)) := hstep
            _ ≤ (3 : ℝ) ^ (-1 / 3 : ℝ) * (3 : ℝ) ^ (-2 / 3 : ℝ) :=
              mul_le_mul hu₀_third (max_le hthird_ge hu₀_sq) (by positivity) (by positivity)
            _ = (3 : ℝ)⁻¹ := by
              rw [← Real.rpow_add (by norm_num)]
              norm_num
        exact norm_pow_sub_one_lt_of_le_inv hu₁_le m
    · have hp5 : 5 ≤ p := by
        have hp2_le : 2 ≤ p := hp.out.two_le
        have hp4 : p ≠ 4 := fun h ↦ by
          have h4 : Nat.Prime 4 := h ▸ hp.out
          exact absurd h4 (by decide)
        omega
      have hu₀_le : ‖u₀‖ ≤ (p : ℝ) ^ (-1 / ((p : ℝ) - 1)) := by
        refine hu₀_bound.trans (Real.rpow_le_rpow_of_exponent_le hp_gt_one.le ?_)
        have hd_le_sub : (d : ℝ) ≤ (p : ℝ) - 1 := by
          have : d ≤ p - 1 := by omega
          have : (d : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := Nat.cast_le.mpr this
          rwa [Nat.cast_sub hp.out.one_lt.le, Nat.cast_one] at this
        have hd_real : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
        rw [neg_div, neg_div, neg_le_neg_iff]
        exact one_div_le_one_div_of_le hd_real hd_le_sub
      rw [hpow_rw]
      exact norm_pow_sub_one_lt_of_le_rpow hu₀_lt hu₀_le ν

end PadicUnitPowers

section CubicTraceDivisibility

private lemma norm_le_one_of_isIntegral_int {p : ℕ} [Fact p.Prime] {x : PadicAlgCl p}
    (hx : IsIntegral ℤ x) : ‖x‖ ≤ 1 := by
  obtain ⟨P, hPmon, hPx⟩ := hx
  let Q : ℚ_[p][X] := P.map (Int.castRingHom ℚ_[p])
  have hQmon : Q.Monic := hPmon.map _
  have hQx : Polynomial.aeval x Q = 0 := by
    have hev : Polynomial.eval₂ (algebraMap ℤ (PadicAlgCl p)) x P = 0 := hPx
    have hcomp : (algebraMap ℚ_[p] (PadicAlgCl p)).comp (Int.castRingHom ℚ_[p]) =
        algebraMap ℤ (PadicAlgCl p) := by
      ext z
      simp
    simpa [Q, Polynomial.aeval_def, Polynomial.eval₂_map, hcomp] using hev
  have hspec : spectralValue Q ≤ 1 := by
    rw [spectralValue_le_one_iff hQmon]
    intro n
    simp only [Q, Polynomial.coeff_map, eq_intCast]
    exact Padic.norm_int_le_one (P.coeff n)
  have hle := norm_root_le_spectralValue (f := spectralAlgNorm ℚ_[p] (PadicAlgCl p))
    (isPowMul_spectralNorm) (isNonarchimedean_spectralNorm) hQmon hQx
  rw [spectralAlgNorm_def, PadicAlgCl.spectralNorm_eq] at hle
  exact hle.trans hspec

private lemma natDegree_minpoly_padic_le {E : Type*} [Field E] [NumberField E]
    (hdeg : Module.finrank ℚ E = 3) (p : ℕ) [Fact p.Prime]
    (φ : E →ₐ[ℚ] PadicAlgCl p) (x : E) :
    (minpoly ℚ_[p] (φ x)).natDegree ≤ 3 := by
  have hx_int : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
  have hmon : (minpoly ℚ x).Monic := minpoly.monic hx_int
  have hmap_mon : ((minpoly ℚ x).map (algebraMap ℚ ℚ_[p])).Monic := hmon.map _
  have haeval : Polynomial.aeval (φ x) ((minpoly ℚ x).map (algebraMap ℚ ℚ_[p])) = 0 := by
    have h_alg : Polynomial.aeval (φ x) (minpoly ℚ x) = 0 := by
      rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
    have hcomp : (algebraMap ℚ_[p] (PadicAlgCl p)).comp (algebraMap ℚ ℚ_[p]) =
        algebraMap ℚ (PadicAlgCl p) := by
      ext z
      simp
    simpa [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp] using h_alg
  have hdvd : minpoly ℚ_[p] (φ x) ∣ (minpoly ℚ x).map (algebraMap ℚ ℚ_[p]) :=
    minpoly.dvd ℚ_[p] (φ x) haeval
  have hle1 : (minpoly ℚ_[p] (φ x)).natDegree ≤
      ((minpoly ℚ x).map (algebraMap ℚ ℚ_[p])).natDegree :=
    Polynomial.natDegree_le_of_dvd hdvd hmap_mon.ne_zero
  have hle2 : ((minpoly ℚ x).map (algebraMap ℚ ℚ_[p])).natDegree ≤ (minpoly ℚ x).natDegree :=
    Polynomial.natDegree_map_le
  have hle3 : (minpoly ℚ x).natDegree ≤ 3 :=
    (minpoly.natDegree_le x).trans hdeg.le
  exact hle1.trans (hle2.trans hle3)

/-- For a cubic number field `E`, an algebraic integer `θ : 𝓞 E` with trace `0`, a unit
`ζ : (𝓞 E)ˣ`, and a positive integer `D`, `D` divides
`Algebra.trace ℤ (𝓞 E) (θ * (ζ : 𝓞 E) ^ psi D)`. -/
theorem dvd_trace_mul_pow_psi {E : Type*} [Field E] [NumberField E]
    (hdeg : Module.finrank ℚ E = 3) (θ : 𝓞 E) (htr : Algebra.trace ℚ E (θ : E) = 0)
    (ζ : (𝓞 E)ˣ) {D : ℕ} (hD : 0 < D) :
    (D : ℤ) ∣ Algebra.trace ℤ (𝓞 E) (θ * ((ζ : 𝓞 E) ^ psi D)) := by
  classical
  set T : ℤ := Algebra.trace ℤ (𝓞 E) (θ * ((ζ : 𝓞 E) ^ psi D))
  have hD_prod : (D : ℤ) = ∏ p ∈ D.primeFactors, ((p ^ D.factorization p : ℕ) : ℤ) := by
    have hnat : D = ∏ p ∈ D.primeFactors, p ^ D.factorization p :=
      Nat.prod_primeFactors_pow_factorization hD.ne'
    exact_mod_cast hnat
  rw [hD_prod]
  refine Finset.prod_dvd_of_coprime ?_ fun p hp ↦ ?_
  · intro p hp q hq hpq
    have hpp : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    have hqp : Nat.Prime q := Nat.prime_of_mem_primeFactors hq
    exact Nat.isCoprime_iff_coprime.mpr (Nat.coprime_pow_primes _ _ hpp hqp hpq)
  · have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    have : Fact p.Prime := ⟨hp_prime⟩
    set ν : ℕ := D.factorization p
    have hν_pos : 0 < ν := Nat.Prime.factorization_pos_of_dvd hp_prime hD.ne'
      (Nat.dvd_of_mem_primeFactors hp)
    have hpν_dvd : p ^ ν ∣ D := Nat.ordProj_dvd D p
    obtain ⟨N, hN⟩ := primePow_mul_dvd_psi hp_prime hν_pos hpν_dvd hD
    let η : (𝓞 E)ˣ := ζ ^ N
    have hη_pow : ((η : 𝓞 E) ^ ((p ^ 6 - 1) * p ^ ν)) = (ζ : 𝓞 E) ^ psi D := by
      calc
        (η : 𝓞 E) ^ ((p ^ 6 - 1) * p ^ ν)
          = ((ζ : 𝓞 E) ^ N) ^ ((p ^ 6 - 1) * p ^ ν) := by simp [η]
        _ = (ζ : 𝓞 E) ^ (N * ((p ^ 6 - 1) * p ^ ν)) := (pow_mul _ _ _).symm
        _ = (ζ : 𝓞 E) ^ psi D := by rw [hN, mul_comm]
    have hT_rat : (T : ℚ) =
        Algebra.trace ℚ E ((θ : E) * (((η : 𝓞 E) : E) ^ ((p ^ 6 - 1) * p ^ ν) - 1)) := by
      have hcoe : (T : ℚ) = Algebra.trace ℚ E ((θ : E) * ((ζ : 𝓞 E) : E) ^ psi D) := by
        simpa [T] using (Algebra.coe_trace_int (θ * ((ζ : 𝓞 E) ^ psi D)))
      have hpow_coe : (((η : 𝓞 E) : E) ^ ((p ^ 6 - 1) * p ^ ν)) =
          ((ζ : 𝓞 E) : E) ^ psi D := by
        have := congrArg (fun x : 𝓞 E ↦ (x : E)) hη_pow
        simpa using this
      rw [hcoe, ← hpow_coe, mul_sub_one, map_sub, htr, sub_zero]
    have hT_alg : (T : PadicAlgCl p) =
        ∑ φ : E →ₐ[ℚ] PadicAlgCl p,
          φ ((θ : E) * (((η : 𝓞 E) : E) ^ ((p ^ 6 - 1) * p ^ ν) - 1)) := by
      have hsum := trace_eq_sum_embeddings (K := ℚ) (L := E) (PadicAlgCl p)
        (x := (θ : E) * (((η : 𝓞 E) : E) ^ ((p ^ 6 - 1) * p ^ ν) - 1))
      simpa [← hT_rat] using hsum
    have : Nonempty (E →ₐ[ℚ] PadicAlgCl p) :=
      ⟨IsAlgClosed.lift (M := PadicAlgCl p) (R := ℚ) (S := E)⟩
    have hnorm_T : ‖(T : ℚ_[p])‖ < (p : ℝ) ^ (-(ν : ℤ) + 1) := by
      have hnorm_eq : ‖(T : ℚ_[p])‖ = ‖(T : PadicAlgCl p)‖ := by
        have hcoe : (T : PadicAlgCl p) = ((T : ℚ_[p]) : PadicAlgCl p) := by norm_cast
        rw [hcoe, PadicAlgCl.norm_extends]
      rw [hnorm_eq, hT_alg]
      obtain ⟨φ₀, -, hφ₀⟩ := IsUltrametricDist.exists_norm_finsetSum_le
        (Finset.univ : Finset (E →ₐ[ℚ] PadicAlgCl p))
        (fun φ ↦ φ ((θ : E) * (((η : 𝓞 E) : E) ^ ((p ^ 6 - 1) * p ^ ν) - 1)))
      refine hφ₀.trans_lt ?_
      rw [map_mul, map_sub, map_pow, map_one, norm_mul]
      have hθ_norm : ‖φ₀ (θ : E)‖ ≤ 1 :=
        norm_le_one_of_isIntegral_int (map_isIntegral_int φ₀.toRingHom θ.isIntegral_coe)
      have hη_norm_le : ‖φ₀ ((η : 𝓞 E) : E)‖ ≤ 1 :=
        norm_le_one_of_isIntegral_int
          (map_isIntegral_int φ₀.toRingHom (η : 𝓞 E).isIntegral_coe)
      have hη_inv_le : ‖φ₀ (((η⁻¹ : (𝓞 E)ˣ) : 𝓞 E) : E)‖ ≤ 1 :=
        norm_le_one_of_isIntegral_int
          (map_isIntegral_int φ₀.toRingHom ((η⁻¹ : (𝓞 E)ˣ) : 𝓞 E).isIntegral_coe)
      have hη_mul : φ₀ ((η : 𝓞 E) : E) * φ₀ (((η⁻¹ : (𝓞 E)ˣ) : 𝓞 E) : E) = 1 := by
        rw [← map_mul]
        have hmul : ((η : 𝓞 E) : E) * (((η⁻¹ : (𝓞 E)ˣ) : 𝓞 E) : E) = 1 := by
          calc
            ((η : 𝓞 E) : E) * (((η⁻¹ : (𝓞 E)ˣ) : 𝓞 E) : E)
              = (((η * η⁻¹ : (𝓞 E)ˣ) : 𝓞 E) : E) := by push_cast; rfl
            _ = 1 := by simp
        rw [hmul, map_one]
      have hη_norm : ‖φ₀ ((η : 𝓞 E) : E)‖ = 1 := by
        have h1 : ‖φ₀ ((η : 𝓞 E) : E)‖ * ‖φ₀ (((η⁻¹ : (𝓞 E)ˣ) : 𝓞 E) : E)‖ = 1 := by
          rw [← norm_mul, hη_mul, norm_one]
        nlinarith [norm_nonneg (φ₀ ((η : 𝓞 E) : E)),
          norm_nonneg (φ₀ (((η⁻¹ : (𝓞 E)ˣ) : 𝓞 E) : E))]
      have hη_deg : (minpoly ℚ_[p] (φ₀ ((η : 𝓞 E) : E))).natDegree ≤ 3 :=
        natDegree_minpoly_padic_le hdeg p φ₀ ((η : 𝓞 E) : E)
      have hlt := norm_pow_psi_primePow_sub_one_lt (φ₀ ((η : 𝓞 E) : E)) hη_deg hη_norm hν_pos
      calc
        ‖φ₀ (θ : E)‖ * ‖φ₀ ((η : 𝓞 E) : E) ^ ((p ^ 6 - 1) * p ^ ν) - 1‖
          ≤ 1 * ‖φ₀ ((η : 𝓞 E) : E) ^ ((p ^ 6 - 1) * p ^ ν) - 1‖ :=
            mul_le_mul_of_nonneg_right hθ_norm (norm_nonneg _)
        _ < 1 * (p : ℝ) ^ (-(ν : ℤ) + 1) := by
            rw [one_mul, one_mul]
            exact hlt
        _ = (p : ℝ) ^ (-(ν : ℤ) + 1) := one_mul _
    have hle_pow : ‖(T : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(ν : ℤ)) := by
      rw [Padic.norm_lt_pow_iff_norm_le_pow_sub_one] at hnorm_T
      simpa using hnorm_T
    exact (Padic.norm_int_le_pow_iff_dvd T ν).mp (by simpa using hle_pow)

/-- Rational-trace form of trace divisibility: under the same hypotheses,
`Algebra.trace ℚ E ((θ : E) * ((ζ : 𝓞 E) : E) ^ psi D)` is an integer multiple of `D`. -/
theorem exists_int_mul_eq_trace_mul_pow_psi {E : Type*} [Field E] [NumberField E]
    (hdeg : Module.finrank ℚ E = 3) (θ : 𝓞 E) (htr : Algebra.trace ℚ E (θ : E) = 0)
    (ζ : (𝓞 E)ˣ) {D : ℕ} (hD : 0 < D) :
    ∃ k : ℤ, Algebra.trace ℚ E ((θ : E) * ((ζ : 𝓞 E) : E) ^ psi D) = (D : ℚ) * k := by
  obtain ⟨k, hk⟩ := dvd_trace_mul_pow_psi hdeg θ htr ζ hD
  refine ⟨k, ?_⟩
  have hcast : ((θ * ((ζ : 𝓞 E) ^ psi D) : 𝓞 E) : E) = (θ : E) * ((ζ : 𝓞 E) : E) ^ psi D := by
    push_cast
    rfl
  rw [← hcast, ← Algebra.coe_trace_int]
  exact_mod_cast hk

end CubicTraceDivisibility

end Papers.arxiv_2402_08850
