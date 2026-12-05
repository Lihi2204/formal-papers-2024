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

public import Papers.arxiv_2402_08850.CubicEffective
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.Basic.ENNReal.Basic

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Topology.Order.IntermediateValue

/-!
# $p$-adic Liminf Consequences of Theorem 1.5 and Concrete Cubic Field Witnesses

This module derives the $p$-adic simultaneous Diophantine approximation consequences stated
after Theorem 1.5 in Bernard de Mathan, *Simultaneous Diophantine approximation with a divisibility
condition* (`arXiv:2402.08850`, `main.tex`, Section 1, lines
148–167), and constructs explicit intended-domain cubic number fields verifying joint consistency
and non-vacuity of every main theorem.

## Main declarations

- `frequently_bugeaud_padic_uniqueReal` and `bugeaud_padic_liminf_uniqueReal`: Bugeaud's $p$-adic
  liminf inequality `(1.7)[4]`
  `liminf_{Q → ∞} Q ^ (1 / 2) * (log Q) * |Q|_p * max(‖Q α‖, ‖Q β‖) < +∞`
  for a basis `(1, α, β)` of a cubic number field with a unique real embedding (Theorem 1.5(a)).
- `frequently_demathan_teulie_padic_totallyReal` and `demathan_teulie_padic_liminf_totallyReal`:
  the de Mathan–Teulié $p$-adic liminf inequality
  `liminf_{Q → ∞} Q ^ (1 / 2) * (log Q) ^ (1 / 2) * |Q|_p * max(‖Q α‖, ‖Q β‖) < +∞`
  for a basis `(1, α, β)` of a totally real cubic number field (Theorem 1.5(b)).
- `corollary_1_4_of_cubic_basis`: Bugeaud's Lagrange-constant decay `(1.10)`
  `c(D α, D β) ≪ D ^ (-1 / 2)` and `lim_{D → ∞} c(D α, D β) = 0` for any real-embedded cubic basis.
- `witness_uniqueReal_cubic_and_recurrent`: explicit cubic field `ℚ(∛2)` (`nrRealPlaces = 1`)
  together with the Pisot trace sequence `(q_n, r_n, s_n)` of `u = 1 + ∛2 + ∛4` satisfying the
  constant recurrent relation `(3, 3, 1)`, jointly inhabiting Proposition 1.1, Lemma 1.2,
  Theorem 1.3, `(1.9)`, Corollary 1.4, Theorem 1.5(a), and `(1.7)[4]`.
- `witness_totallyReal_cubic`: explicit totally real cubic field `ℚ[X] / (X ^ 3 - 3 X - 1)`
  jointly inhabiting Theorem 1.5(b), `(Ldiv2)`, the de Mathan–Teulié $p$-adic liminf bound, and
  Corollary 1.4.

## Source correspondence & errata

- `main.tex`, Section 1, lines 148–167.
- Source discrepancies: None.
-/

public section

open Filter NumberField Polynomial Topology
open scoped ENNReal NumberField

namespace Papers.arxiv_2402_08850

/-! ### 1. $p$-adic liminf consequences of Theorem 1.5 (`main.tex` lines 161–167) -/

section PadicLiminf

private lemma padic_norm_natCast_le_one (p : ℕ) [Fact p.Prime] (k : ℕ) :
    ‖(k : ℚ_[p])‖ ≤ 1 := by
  simpa using (Padic.norm_int_le_one (p := p) (k : ℤ))

private lemma padic_norm_of_prime_pow_dvd {p : ℕ} [hp : Fact p.Prime] {ν : ℕ} {Q : ℤ}
    (hQ : 0 < Q) (hdvd : ((p ^ ν : ℕ) : ℤ) ∣ Q) :
    p ^ ν ≤ Q.toNat ∧ ‖(Q.toNat : ℚ_[p])‖ ≤ ((p ^ ν : ℕ) : ℝ)⁻¹ := by
  obtain ⟨k, hk⟩ := hdvd
  have hpv_pos : 0 < p ^ ν := pow_pos hp.out.pos ν
  have hk_pos : 0 < k := by nlinarith
  have hk_nat : Q.toNat = p ^ ν * k.toNat := by
    apply Nat.cast_injective (R := ℤ)
    rw [Int.toNat_of_nonneg hQ.le, Nat.cast_mul, Int.toNat_of_nonneg hk_pos.le]
    exact hk
  refine ⟨?_, ?_⟩
  · rw [hk_nat]
    exact Nat.le_mul_of_pos_right _ (by omega)
  · rw [hk_nat, Nat.cast_mul, Nat.cast_pow, norm_mul, Padic.norm_p_pow]
    have hpow : (p : ℝ) ^ (-(ν : ℤ)) = ((p ^ ν : ℕ) : ℝ)⁻¹ := by
      rw [zpow_neg, zpow_natCast, Nat.cast_pow]
    rw [hpow]
    exact mul_le_of_le_one_right (by positivity) (padic_norm_natCast_le_one p k.toNat)

private lemma nat_lt_prime_pow_max {p : ℕ} [hp : Fact p.Prime] (N : ℕ) :
    N < p ^ max 1 (N + 1) := by
  have h2 : 2 ≤ p := hp.out.two_le
  have h1 : N < 2 ^ (N + 1) :=
    Nat.lt_two_pow_self.trans (Nat.pow_lt_pow_right (by omega) (by omega))
  calc N < 2 ^ (N + 1) := h1
    _ ≤ 2 ^ max 1 (N + 1) := Nat.pow_le_pow_right (by omega) (le_max_right 1 (N + 1))
    _ ≤ p ^ max 1 (N + 1) := Nat.pow_le_pow_left h2 _

/-- For any basis `(1, α, β)` of a real-embedded cubic number field `E` with a unique real
infinite place (`nrRealPlaces E = 1`) and any prime `p`, there exists a constant `C > 0` such
that infinitely many positive integers `Q` satisfy
`Q ^ (1 / 2) * log Q * |Q|_p * max(‖Q α‖, ‖Q β‖) ≤ C`. -/
theorem frequently_bugeaud_padic_uniqueReal {E : Type*} [Field E] [NumberField E] [Algebra E ℝ]
    (hdeg : Module.finrank ℚ E = 3) (hr1 : NumberField.InfinitePlace.nrRealPlaces E = 1)
    {α β : E} (hbasis : LinearIndependent ℚ ![1, α, β]) (p : ℕ) [hp : Fact p.Prime] :
    ∃ C : ℝ, 0 < C ∧ ∃ᶠ Q : ℕ in Filter.atTop,
      (Q : ℝ) ^ (1 / 2 : ℝ) * Real.log (Q : ℝ) * ‖(Q : ℚ_[p])‖ *
        max (Real.distInt ((Q : ℝ) * algebraMap E ℝ α))
            (Real.distInt ((Q : ℝ) * algebraMap E ℝ β)) ≤ C := by
  obtain ⟨C₂, C₃, hC₂, hC₃, hmain⟩ := theorem_1_5_a hdeg hr1 hbasis
  set αR : ℝ := algebraMap E ℝ α
  set βR : ℝ := algebraMap E ℝ β
  have hp6 : 0 < p ^ 6 - 1 := Nat.sub_pos_of_lt (one_lt_pow₀ hp.out.one_lt (by norm_num))
  set C : ℝ := max 1 C₂ * (C₃ * ((p ^ 6 - 1 : ℕ) : ℝ))
  have hC_pos : 0 < C := by
    have h1 : (0 : ℝ) < max 1 C₂ := lt_max_of_lt_left zero_lt_one
    have h2 : (0 : ℝ) < (p ^ 6 - 1 : ℕ) := Nat.cast_pos.mpr hp6
    positivity
  refine ⟨C, hC_pos, Filter.frequently_atTop.mpr fun N ↦ ?_⟩
  set ν : ℕ := max 1 (N + 1)
  have hν_pos : 0 < ν := lt_max_of_lt_left Nat.zero_lt_one
  have hD_pos : 0 < p ^ ν := pow_pos hp.out.pos ν
  obtain ⟨Q, R, S, hQ1, -, hα_bd, hβ_bd, hDQ, -, hlog_bd⟩ :=
    hmain 1 zero_lt_one le_rfl (p ^ ν) hD_pos
  have hQ_pos : 0 < Q := lt_trans zero_lt_one hQ1
  obtain ⟨hpv_le, hpadic_le⟩ := padic_norm_of_prime_pow_dvd hQ_pos hDQ
  set q : ℕ := Q.toNat
  have hq_eq : (q : ℤ) = Q := Int.toNat_of_nonneg hQ_pos.le
  have hq_real : (q : ℝ) = (Q : ℝ) := by exact_mod_cast hq_eq
  have hq_pos : (0 : ℝ) < q := by rw [hq_real]; exact Int.cast_pos.mpr hQ_pos
  have hN_le_q : N ≤ q := (nat_lt_prime_pow_max (p := p) N).le.trans hpv_le
  refine ⟨q, hN_le_q, ?_⟩
  have hdist_α : Real.distInt ((q : ℝ) * αR) ≤ (q : ℝ) ^ (-1 / 2 : ℝ) := by
    refine (Real.distInt_le_abs_sub_int _ R).trans ?_
    simpa [hq_real, αR] using hα_bd
  have hdist_β : Real.distInt ((q : ℝ) * βR) ≤ C₂ * (q : ℝ) ^ (-1 / 2 : ℝ) := by
    refine (Real.distInt_le_abs_sub_int _ S).trans ?_
    simpa [hq_real, βR] using hβ_bd
  have hmax_bd : (q : ℝ) ^ (1 / 2 : ℝ) *
      max (Real.distInt ((q : ℝ) * αR)) (Real.distInt ((q : ℝ) * βR)) ≤ max 1 C₂ := by
    have hmax1 : max (Real.distInt ((q : ℝ) * αR)) (Real.distInt ((q : ℝ) * βR)) ≤
        max 1 C₂ * (q : ℝ) ^ (-1 / 2 : ℝ) :=
      max_le
        (hdist_α.trans (le_mul_of_one_le_left (Real.rpow_nonneg hq_pos.le _) (le_max_left _ _)))
        (hdist_β.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
          (Real.rpow_nonneg hq_pos.le _)))
    calc (q : ℝ) ^ (1 / 2 : ℝ) *
          max (Real.distInt ((q : ℝ) * αR)) (Real.distInt ((q : ℝ) * βR))
        ≤ (q : ℝ) ^ (1 / 2 : ℝ) * (max 1 C₂ * (q : ℝ) ^ (-1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hmax1 (Real.rpow_nonneg hq_pos.le _)
      _ = max 1 C₂ * ((q : ℝ) ^ (1 / 2 : ℝ) * (q : ℝ) ^ (-1 / 2 : ℝ)) := by ring
      _ = max 1 C₂ := by rw [← Real.rpow_add hq_pos]; norm_num
  have hlog_nn : 0 ≤ Real.log (q : ℝ) :=
    Real.log_nonneg (by rw [hq_real]; exact_mod_cast hQ1.le)
  have hlog_padic : Real.log (q : ℝ) * ‖(q : ℚ_[p])‖ ≤ C₃ * ((p ^ 6 - 1 : ℕ) : ℝ) := by
    have hlog_ub : Real.log (q : ℝ) ≤ C₃ * ((p ^ 6 - 1 : ℕ) : ℝ) * ((p ^ ν : ℕ) : ℝ) := by
      rw [hq_real]
      have h1 : Real.log (Q : ℝ) ≤ C₃ * (psi (p ^ ν) : ℝ) := by simpa using hlog_bd
      rw [psi_prime_pow hp.out hν_pos, Nat.cast_mul] at h1
      linarith
    have hpv_posR : (0 : ℝ) < (p ^ ν : ℕ) := Nat.cast_pos.mpr hD_pos
    calc Real.log (q : ℝ) * ‖(q : ℚ_[p])‖
        ≤ (C₃ * ((p ^ 6 - 1 : ℕ) : ℝ) * ((p ^ ν : ℕ) : ℝ)) * ((p ^ ν : ℕ) : ℝ)⁻¹ :=
          mul_le_mul hlog_ub hpadic_le (norm_nonneg _) (by positivity)
      _ = C₃ * ((p ^ 6 - 1 : ℕ) : ℝ) := by field_simp [hpv_posR.ne']
  have hrearr : (q : ℝ) ^ (1 / 2 : ℝ) * Real.log (q : ℝ) * ‖(q : ℚ_[p])‖ *
      max (Real.distInt ((q : ℝ) * αR)) (Real.distInt ((q : ℝ) * βR)) =
      ((q : ℝ) ^ (1 / 2 : ℝ) * max (Real.distInt ((q : ℝ) * αR)) (Real.distInt ((q : ℝ) * βR))) *
        (Real.log (q : ℝ) * ‖(q : ℚ_[p])‖) := by ring
  rw [hrearr]
  exact mul_le_mul hmax_bd hlog_padic (mul_nonneg hlog_nn (norm_nonneg _))
    (le_max_of_le_left zero_le_one)

/-- For every `ℚ`-basis `(1, α, β)` of a real-embedded cubic number field `E` with a unique real
infinite place (`nrRealPlaces E = 1`) and any prime `p`, the lower limit in `ℝ≥0∞` of
`Q ^ (1 / 2) * log Q * |Q|_p * max(‖Q α‖, ‖Q β‖)` as `Q → ∞` is finite. -/
theorem bugeaud_padic_liminf_uniqueReal {E : Type*} [Field E] [NumberField E] [Algebra E ℝ]
    (hdeg : Module.finrank ℚ E = 3) (hr1 : NumberField.InfinitePlace.nrRealPlaces E = 1)
    {α β : E} (hbasis : LinearIndependent ℚ ![1, α, β]) (p : ℕ) [Fact p.Prime] :
    Filter.liminf
      (fun Q : ℕ ↦ ENNReal.ofReal ((Q : ℝ) ^ (1 / 2 : ℝ) * Real.log (Q : ℝ) * ‖(Q : ℚ_[p])‖ *
        max (Real.distInt ((Q : ℝ) * algebraMap E ℝ α))
            (Real.distInt ((Q : ℝ) * algebraMap E ℝ β))))
      Filter.atTop < ⊤ := by
  obtain ⟨C, -, hfreq⟩ := frequently_bugeaud_padic_uniqueReal hdeg hr1 hbasis p
  refine (Filter.liminf_le_of_frequently_le (a := ENNReal.ofReal C) ?_).trans_lt
    (ENNReal.ofReal_lt_top (r := C))
  exact hfreq.mono fun _ h ↦ ENNReal.ofReal_le_ofReal h

/-- For any `ℚ`-basis `(1, α, β)` of a real-embedded totally real cubic number field `E`
(`NumberField.IsTotallyReal E`) and any prime `p`, there exists a constant `C > 0` such that
infinitely many positive integers `Q` satisfy
`Q ^ (1 / 2) * (log Q) ^ (1 / 2) * |Q|_p * max(‖Q α‖, ‖Q β‖) ≤ C`. -/
theorem frequently_demathan_teulie_padic_totallyReal {E : Type*} [Field E] [NumberField E]
    [Algebra E ℝ] (hdeg : Module.finrank ℚ E = 3) (htr : NumberField.IsTotallyReal E)
    {α β : E} (hbasis : LinearIndependent ℚ ![1, α, β]) (p : ℕ) [hp : Fact p.Prime] :
    ∃ C : ℝ, 0 < C ∧ ∃ᶠ Q : ℕ in Filter.atTop,
      (Q : ℝ) ^ (1 / 2 : ℝ) * (Real.log (Q : ℝ)) ^ (1 / 2 : ℝ) * ‖(Q : ℚ_[p])‖ *
        max (Real.distInt ((Q : ℝ) * algebraMap E ℝ α))
            (Real.distInt ((Q : ℝ) * algebraMap E ℝ β)) ≤ C := by
  obtain ⟨C₂, C₃, hC₂, hC₃, hmain⟩ := theorem_1_5_b hdeg htr hbasis
  set αR : ℝ := algebraMap E ℝ α
  set βR : ℝ := algebraMap E ℝ β
  have hp6 : 0 < p ^ 6 - 1 := Nat.sub_pos_of_lt (one_lt_pow₀ hp.out.one_lt (by norm_num))
  set C : ℝ := max 1 C₂ * (Real.sqrt C₃ * ((p ^ 6 - 1 : ℕ) : ℝ))
  have hC_pos : 0 < C := by
    have h1 : (0 : ℝ) < max 1 C₂ := lt_max_of_lt_left zero_lt_one
    have h2 : (0 : ℝ) < (p ^ 6 - 1 : ℕ) := Nat.cast_pos.mpr hp6
    have h3 : 0 < Real.sqrt C₃ := Real.sqrt_pos.mpr hC₃
    positivity
  refine ⟨C, hC_pos, Filter.frequently_atTop.mpr fun N ↦ ?_⟩
  set ν : ℕ := max 1 (N + 1)
  have hν_pos : 0 < ν := lt_max_of_lt_left Nat.zero_lt_one
  have hD_pos : 0 < p ^ ν := pow_pos hp.out.pos ν
  obtain ⟨Q, R, S, hQ1, -, hα_bd, hβ_bd, hDQ, -, hlog_bd⟩ :=
    hmain 1 zero_lt_one le_rfl (p ^ ν) hD_pos
  have hQ_pos : 0 < Q := lt_trans zero_lt_one hQ1
  obtain ⟨hpv_le, hpadic_le⟩ := padic_norm_of_prime_pow_dvd hQ_pos hDQ
  set q : ℕ := Q.toNat
  have hq_eq : (q : ℤ) = Q := Int.toNat_of_nonneg hQ_pos.le
  have hq_real : (q : ℝ) = (Q : ℝ) := by exact_mod_cast hq_eq
  have hq_pos : (0 : ℝ) < q := by rw [hq_real]; exact Int.cast_pos.mpr hQ_pos
  have hN_le_q : N ≤ q := (nat_lt_prime_pow_max (p := p) N).le.trans hpv_le
  refine ⟨q, hN_le_q, ?_⟩
  have hdist_α : Real.distInt ((q : ℝ) * αR) ≤ (q : ℝ) ^ (-1 / 2 : ℝ) := by
    refine (Real.distInt_le_abs_sub_int _ R).trans ?_
    simpa [hq_real, αR] using hα_bd
  have hdist_β : Real.distInt ((q : ℝ) * βR) ≤ C₂ * (q : ℝ) ^ (-1 / 2 : ℝ) := by
    refine (Real.distInt_le_abs_sub_int _ S).trans ?_
    simpa [hq_real, βR] using hβ_bd
  have hmax_bd : (q : ℝ) ^ (1 / 2 : ℝ) *
      max (Real.distInt ((q : ℝ) * αR)) (Real.distInt ((q : ℝ) * βR)) ≤ max 1 C₂ := by
    have hmax1 : max (Real.distInt ((q : ℝ) * αR)) (Real.distInt ((q : ℝ) * βR)) ≤
        max 1 C₂ * (q : ℝ) ^ (-1 / 2 : ℝ) :=
      max_le
        (hdist_α.trans (le_mul_of_one_le_left (Real.rpow_nonneg hq_pos.le _) (le_max_left _ _)))
        (hdist_β.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
          (Real.rpow_nonneg hq_pos.le _)))
    calc (q : ℝ) ^ (1 / 2 : ℝ) *
          max (Real.distInt ((q : ℝ) * αR)) (Real.distInt ((q : ℝ) * βR))
        ≤ (q : ℝ) ^ (1 / 2 : ℝ) * (max 1 C₂ * (q : ℝ) ^ (-1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hmax1 (Real.rpow_nonneg hq_pos.le _)
      _ = max 1 C₂ * ((q : ℝ) ^ (1 / 2 : ℝ) * (q : ℝ) ^ (-1 / 2 : ℝ)) := by ring
      _ = max 1 C₂ := by rw [← Real.rpow_add hq_pos]; norm_num
  have hlog_nn : 0 ≤ Real.log (q : ℝ) :=
    Real.log_nonneg (by rw [hq_real]; exact_mod_cast hQ1.le)
  have hlog_sqrt_padic :
      (Real.log (q : ℝ)) ^ (1 / 2 : ℝ) * ‖(q : ℚ_[p])‖ ≤ Real.sqrt C₃ * ((p ^ 6 - 1 : ℕ) : ℝ) := by
    have hlog_ub : Real.log (q : ℝ) ≤
        (Real.sqrt C₃ * (((p ^ 6 - 1 : ℕ) : ℝ) * ((p ^ ν : ℕ) : ℝ))) ^ 2 := by
      rw [hq_real, mul_pow, Real.sq_sqrt hC₃.le]
      have h1 : Real.log (Q : ℝ) ≤ C₃ * (psi (p ^ ν) : ℝ) ^ 2 := by simpa using hlog_bd
      rw [psi_prime_pow hp.out hν_pos, Nat.cast_mul] at h1
      exact h1
    have hsqrt_ub : (Real.log (q : ℝ)) ^ (1 / 2 : ℝ) ≤
        Real.sqrt C₃ * ((p ^ 6 - 1 : ℕ) : ℝ) * ((p ^ ν : ℕ) : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      calc Real.sqrt (Real.log (q : ℝ))
          ≤ Real.sqrt ((Real.sqrt C₃ * (((p ^ 6 - 1 : ℕ) : ℝ) * ((p ^ ν : ℕ) : ℝ))) ^ 2) :=
            Real.sqrt_le_sqrt hlog_ub
        _ = Real.sqrt C₃ * (((p ^ 6 - 1 : ℕ) : ℝ) * ((p ^ ν : ℕ) : ℝ)) :=
            Real.sqrt_sq (by positivity)
        _ = Real.sqrt C₃ * ((p ^ 6 - 1 : ℕ) : ℝ) * ((p ^ ν : ℕ) : ℝ) := by ring
    have hpv_posR : (0 : ℝ) < (p ^ ν : ℕ) := Nat.cast_pos.mpr hD_pos
    calc (Real.log (q : ℝ)) ^ (1 / 2 : ℝ) * ‖(q : ℚ_[p])‖
        ≤ (Real.sqrt C₃ * ((p ^ 6 - 1 : ℕ) : ℝ) * ((p ^ ν : ℕ) : ℝ)) * ((p ^ ν : ℕ) : ℝ)⁻¹ :=
          mul_le_mul hsqrt_ub hpadic_le (norm_nonneg _) (by positivity)
      _ = Real.sqrt C₃ * ((p ^ 6 - 1 : ℕ) : ℝ) := by field_simp [hpv_posR.ne']
  have hrearr : (q : ℝ) ^ (1 / 2 : ℝ) * (Real.log (q : ℝ)) ^ (1 / 2 : ℝ) * ‖(q : ℚ_[p])‖ *
      max (Real.distInt ((q : ℝ) * αR)) (Real.distInt ((q : ℝ) * βR)) =
      ((q : ℝ) ^ (1 / 2 : ℝ) * max (Real.distInt ((q : ℝ) * αR)) (Real.distInt ((q : ℝ) * βR))) *
        ((Real.log (q : ℝ)) ^ (1 / 2 : ℝ) * ‖(q : ℚ_[p])‖) := by ring
  rw [hrearr]
  exact mul_le_mul hmax_bd hlog_sqrt_padic
    (mul_nonneg (Real.rpow_nonneg hlog_nn _) (norm_nonneg _)) (le_max_of_le_left zero_le_one)

/-- For every `ℚ`-basis `(1, α, β)` of a real-embedded totally real cubic number field `E` and any
prime `p`, the lower limit in `ℝ≥0∞` of
`Q ^ (1 / 2) * (log Q) ^ (1 / 2) * |Q|_p * max(‖Q α‖, ‖Q β‖)` as `Q → ∞` is finite. -/
theorem demathan_teulie_padic_liminf_totallyReal {E : Type*} [Field E] [NumberField E]
    [Algebra E ℝ] (hdeg : Module.finrank ℚ E = 3) (htr : NumberField.IsTotallyReal E)
    {α β : E} (hbasis : LinearIndependent ℚ ![1, α, β]) (p : ℕ) [Fact p.Prime] :
    Filter.liminf
      (fun Q : ℕ ↦ ENNReal.ofReal ((Q : ℝ) ^ (1 / 2 : ℝ) * (Real.log (Q : ℝ)) ^ (1 / 2 : ℝ) *
        ‖(Q : ℚ_[p])‖ *
        max (Real.distInt ((Q : ℝ) * algebraMap E ℝ α))
            (Real.distInt ((Q : ℝ) * algebraMap E ℝ β))))
      Filter.atTop < ⊤ := by
  obtain ⟨C, -, hfreq⟩ := frequently_demathan_teulie_padic_totallyReal hdeg htr hbasis p
  refine (Filter.liminf_le_of_frequently_le (a := ENNReal.ofReal C) ?_).trans_lt
    (ENNReal.ofReal_lt_top (r := C))
  exact hfreq.mono fun _ h ↦ ENNReal.ofReal_le_ofReal h

/-- For every `ℚ`-basis `(1, α, β)` of a real-embedded cubic number field `E`, there exists
`C₀ > 0` such that the pair Lagrange constant satisfies `c(D α, D β) ≤ C₀ D ^ (-1 / 2)` for all
positive integers `D`, and consequently `lim_{D → ∞} c(D α, D β) = 0`. -/
theorem corollary_1_4_of_cubic_basis {E : Type*} [Field E] [NumberField E] [Algebra E ℝ]
    (hdeg : Module.finrank ℚ E = 3) {α β : E} (hbasis : LinearIndependent ℚ ![1, α, β]) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      (∀ D : ℕ, 0 < D →
        pairLagrangeConstant ((D : ℝ) * algebraMap E ℝ α) ((D : ℝ) * algebraMap E ℝ β) ≤
          C₀ * (D : ℝ) ^ (-1 / 2 : ℝ)) ∧
      Filter.Tendsto
        (fun D : ℕ ↦
          pairLagrangeConstant (((D + 1 : ℕ) : ℝ) * algebraMap E ℝ α)
            (((D + 1 : ℕ) : ℝ) * algebraMap E ℝ β))
        Filter.atTop (nhds 0) := by
  set αR : ℝ := algebraMap E ℝ α
  set βR : ℝ := algebraMap E ℝ β
  have h15 : ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ D : ℕ, 0 < D →
      ∃ Q R S : ℤ, 1 < Q ∧
        |(Q : ℝ) * αR - R| ≤ (Q : ℝ) ^ (-1 / 2 : ℝ) ∧
        |(Q : ℝ) * βR - S| ≤ C₂ * (Q : ℝ) ^ (-1 / 2 : ℝ) ∧
        (D : ℤ) ∣ Q := by
    rcases cubic_nrRealPlaces_one_or_three hdeg with ⟨hr1, -, -⟩ | ⟨htr, -, -⟩
    · obtain ⟨C₂, _, hC₂, -, hmain⟩ := theorem_1_5_a hdeg hr1 hbasis
      refine ⟨C₂, hC₂, fun D hD ↦ ?_⟩
      obtain ⟨Q, R, S, hQ1, -, hα, hβ, hDQ, -, -⟩ := hmain 1 zero_lt_one le_rfl D hD
      exact ⟨Q, R, S, hQ1, by simpa using hα, hβ, hDQ⟩
    · obtain ⟨C₂, _, hC₂, -, hmain⟩ := theorem_1_5_b hdeg htr hbasis
      refine ⟨C₂, hC₂, fun D hD ↦ ?_⟩
      obtain ⟨Q, R, S, hQ1, -, hα, hβ, hDQ, -, -⟩ := hmain 1 zero_lt_one le_rfl D hD
      exact ⟨Q, R, S, hQ1, by simpa using hα, hβ, hDQ⟩
  obtain ⟨C₂, hC₂, hmain⟩ := h15
  set C₀ : ℝ := max 1 C₂
  have hC₀_pos : 0 < C₀ := lt_max_of_lt_left zero_lt_one
  have hbound : ∀ D : ℕ, 0 < D →
      pairLagrangeConstant ((D : ℝ) * αR) ((D : ℝ) * βR) ≤ C₀ * (D : ℝ) ^ (-1 / 2 : ℝ) := by
    intro D hD
    have hD_posR : (0 : ℝ) < D := Nat.cast_pos.mpr hD
    rw [pairLagrangeConstant_def]
    refine Filter.liminf_le_of_frequently_le (Filter.frequently_atTop.mpr fun N ↦ ?_)
      (isBoundedUnder_ge_pairLagrangeSeq _ _)
    have hND_pos : 0 < (N + 1) * D := Nat.mul_pos (Nat.succ_pos N) hD
    obtain ⟨Q, R, S, hQ1, hα_bd, hβ_bd, hND_Q⟩ := hmain ((N + 1) * D) hND_pos
    have hQ_pos : 0 < Q := lt_trans zero_lt_one hQ1
    obtain ⟨kZ, hkZ⟩ := hND_Q
    have hkZ_pos : 0 < kZ := by nlinarith
    set q : ℕ := ((N + 1) * kZ.toNat)
    have hq_pos : 0 < q := Nat.mul_pos (Nat.succ_pos N) (by omega)
    have hQ_eq : Q = (D : ℤ) * (q : ℤ) := by
      have hk_nat : (kZ.toNat : ℤ) = kZ := Int.toNat_of_nonneg hkZ_pos.le
      simp only [q, Nat.cast_mul, hk_nat]
      rw [hkZ]; push_cast; ring
    have hq_gt : N < q := by
      calc N < N + 1 := Nat.lt_succ_self N
        _ ≤ (N + 1) * kZ.toNat := Nat.le_mul_of_pos_right _ (by omega)
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_one_of_ne_zero hq_pos.ne'
    refine ⟨m, by omega, ?_⟩
    have hm_posR : (0 : ℝ) < (m + 1 : ℕ) := Nat.cast_pos.mpr (by omega)
    have hQR_eq : (Q : ℝ) = (D : ℝ) * ((m + 1 : ℕ) : ℝ) := by
      rw [hQ_eq, hm]; push_cast; ring
    have hQR_pos : (0 : ℝ) < Q := Int.cast_pos.mpr hQ_pos
    have hmul_α : ((m + 1 : ℕ) : ℝ) * ((D : ℝ) * αR) = (Q : ℝ) * αR := by rw [hQR_eq]; ring
    have hmul_β : ((m + 1 : ℕ) : ℝ) * ((D : ℝ) * βR) = (Q : ℝ) * βR := by rw [hQR_eq]; ring
    have hdist_max : max (Real.distInt (((m + 1 : ℕ) : ℝ) * ((D : ℝ) * αR)))
        (Real.distInt (((m + 1 : ℕ) : ℝ) * ((D : ℝ) * βR))) ≤ C₀ * (Q : ℝ) ^ (-1 / 2 : ℝ) := by
      rw [hmul_α, hmul_β]
      exact max_le
        ((Real.distInt_le_abs_sub_int _ R).trans (hα_bd.trans
          (le_mul_of_one_le_left (Real.rpow_nonneg hQR_pos.le _) (le_max_left _ _))))
        ((Real.distInt_le_abs_sub_int _ S).trans (hβ_bd.trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hQR_pos.le _))))
    calc ((m + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) *
          max (Real.distInt (((m + 1 : ℕ) : ℝ) * ((D : ℝ) * αR)))
              (Real.distInt (((m + 1 : ℕ) : ℝ) * ((D : ℝ) * βR)))
        ≤ ((m + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) * (C₀ * (Q : ℝ) ^ (-1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hdist_max (Real.rpow_nonneg hm_posR.le _)
      _ = ((m + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) *
            (C₀ * ((D : ℝ) ^ (-1 / 2 : ℝ) * ((m + 1 : ℕ) : ℝ) ^ (-1 / 2 : ℝ))) := by
          rw [hQR_eq, Real.mul_rpow hD_posR.le hm_posR.le]
      _ = C₀ * (D : ℝ) ^ (-1 / 2 : ℝ) *
            (((m + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) * ((m + 1 : ℕ) : ℝ) ^ (-1 / 2 : ℝ)) := by ring
      _ = C₀ * (D : ℝ) ^ (-1 / 2 : ℝ) := by rw [← Real.rpow_add hm_posR]; norm_num
  refine ⟨C₀, hC₀_pos, hbound, ?_⟩
  refine squeeze_zero (fun D ↦ pairLagrangeConstant_nonneg _ _)
    (fun D ↦ hbound (D + 1) (Nat.succ_pos D)) ?_
  have hrpow : Filter.Tendsto (fun D : ℕ ↦ ((D + 1 : ℕ) : ℝ) ^ (-1 / 2 : ℝ))
      Filter.atTop (nhds 0) := by
    have h1 := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (Filter.tendsto_add_atTop_nat 1))
    simpa [Function.comp_def, neg_div] using h1
  simpa using hrpow.const_mul C₀

end PadicLiminf

/-! ### 2. Concrete intended-domain cubic field witnesses -/

section ConcreteCubicWitnesses

private noncomputable def pureCubicTwoPoly : ℚ[X] := X ^ 3 - C 2

private noncomputable def totallyRealCubicPoly : ℚ[X] := X ^ 3 - C 3 * X - 1

private lemma natDegree_pureCubicTwoPoly : pureCubicTwoPoly.natDegree = 3 := by
  dsimp only [pureCubicTwoPoly]; compute_degree!

private lemma irreducible_pureCubicTwoPoly : Irreducible pureCubicTwoPoly := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    (by rw [natDegree_pureCubicTwoPoly]; decide) ?_
  intro q hroot
  rw [Polynomial.IsRoot, pureCubicTwoPoly, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hroot
  have hden_pos : 0 < q.den := q.den_pos
  have hmul : q.num ^ 3 = 2 * (q.den : ℤ) ^ 3 := by
    have hq_eq : (q : ℚ) = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
    rw [hq_eq, div_pow, div_eq_iff (pow_ne_zero 3 (Nat.cast_ne_zero.mpr hden_pos.ne'))] at hroot
    exact_mod_cast hroot
  have h2_num : (2 : ℤ) ∣ q.num :=
    Int.prime_two.dvd_of_dvd_pow ⟨(q.den : ℤ) ^ 3, hmul⟩
  have h2_nat_num : 2 ∣ q.num.natAbs := Int.natCast_dvd.mp h2_num
  obtain ⟨k, hk⟩ := h2_num
  have h2_den_cube : (2 : ℤ) ∣ (q.den : ℤ) ^ 3 :=
    ⟨2 * k ^ 3, by rw [hk] at hmul; linarith⟩
  have h2_den : (2 : ℤ) ∣ (q.den : ℤ) := Int.prime_two.dvd_of_dvd_pow h2_den_cube
  have h2_nat_den : 2 ∣ q.den := Int.natCast_dvd_natCast.mp h2_den
  have h2_gcd : 2 ∣ q.num.natAbs.gcd q.den := Nat.dvd_gcd h2_nat_num h2_nat_den
  rw [q.reduced] at h2_gcd
  omega

private lemma natDegree_totallyRealCubicPoly : totallyRealCubicPoly.natDegree = 3 := by
  dsimp only [totallyRealCubicPoly]; compute_degree!

private lemma irreducible_totallyRealCubicPoly : Irreducible totallyRealCubicPoly := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    (by rw [natDegree_totallyRealCubicPoly]; decide) ?_
  intro q hroot
  rw [Polynomial.IsRoot, totallyRealCubicPoly, Polynomial.eval_sub, Polynomial.eval_sub,
    Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_one] at hroot
  have hden_pos : 0 < q.den := q.den_pos
  have hnum_eq : q.num ^ 3 - 3 * q.num * (q.den : ℤ) ^ 2 - (q.den : ℤ) ^ 3 = 0 := by
    have hq_eq : (q : ℚ) = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
    rw [hq_eq] at hroot
    have hcleared :
        ((q.num : ℚ) ^ 3 - 3 * (q.num : ℚ) * (q.den : ℚ) ^ 2 - (q.den : ℚ) ^ 3) = 0 := by
      have h1 := congrArg (· * (q.den : ℚ) ^ 3) hroot
      simp only [zero_mul] at h1
      have hd0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hden_pos.ne'
      field_simp [hd0] at h1
      linarith
    exact_mod_cast hcleared
  have hden_dvd_num3 : (q.den : ℤ) ∣ q.num ^ 3 :=
    ⟨3 * q.num * (q.den : ℤ) + (q.den : ℤ) ^ 2, by linarith⟩
  have hgcd : Int.gcd (q.den : ℤ) q.num = 1 := by
    rw [Int.gcd_comm]
    simpa [Int.gcd] using q.reduced
  have hcop : IsCoprime (q.den : ℤ) (q.num ^ 3) :=
    (Int.isCoprime_iff_gcd_eq_one.mpr hgcd).pow_right
  have hden_unit : IsUnit (q.den : ℤ) :=
    hcop.isUnit_of_dvd' (dvd_refl _) hden_dvd_num3
  have hden_one : q.den = 1 := by
    rcases Int.isUnit_iff.mp hden_unit with h | h <;> omega
  simp only [hden_one, Nat.cast_one, one_pow, mul_one] at hnum_eq
  have hnum_dvd : q.num ∣ 1 := ⟨q.num ^ 2 - 3, by linarith⟩
  rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hnum_dvd) with h | h <;>
    rw [h] at hnum_eq <;> norm_num at hnum_eq

private lemma linearIndependent_one_root_rootSq {f : ℚ[X]} (hf : Irreducible f)
    (hdeg : f.natDegree = 3) :
    LinearIndependent ℚ ![1, AdjoinRoot.root f, AdjoinRoot.root f ^ 2] := by
  have : Fact (Irreducible f) := ⟨hf⟩
  let pb := AdjoinRoot.powerBasis hf.ne_zero
  have hdim : pb.dim = 3 := by simpa [pb, AdjoinRoot.powerBasis_dim] using hdeg
  have hfun : ![1, AdjoinRoot.root f, AdjoinRoot.root f ^ 2] =
      fun i : Fin 3 ↦ pb.basis (Fin.cast hdim.symm i) := by
    ext i; fin_cases i <;> simp [pb]
  rw [hfun]
  exact pb.basis.linearIndependent.comp _ (Fin.cast_injective hdim.symm)

/-- Constant-coefficient ternary linear recurrence `x_{n+3} = 3 x_{n+2} + 3 x_{n+1} + x_n`
satisfied by the trace sequences of the Pisot unit `u = 1 + ∛2 + ∛4` in `ℚ(∛2)`. -/
private def pisotTraceSeq (x₀ x₁ x₂ : ℤ) : ℕ → ℤ
  | 0 => x₀
  | 1 => x₁
  | 2 => x₂
  | n + 3 => 3 * pisotTraceSeq x₀ x₁ x₂ (n + 2) + 3 * pisotTraceSeq x₀ x₁ x₂ (n + 1) +
      pisotTraceSeq x₀ x₁ x₂ n

private lemma pisotTraceSeq_rec (x₀ x₁ x₂ : ℤ) {n : ℕ} (hn : 2 ≤ n) :
    pisotTraceSeq x₀ x₁ x₂ (n + 1) =
      3 * pisotTraceSeq x₀ x₁ x₂ n + 3 * pisotTraceSeq x₀ x₁ x₂ (n - 1) +
        pisotTraceSeq x₀ x₁ x₂ (n - 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp [pisotTraceSeq]

private lemma pisotTraceSeq_complex_formula (x₀ x₁ x₂ : ℤ) (a b c u z : ℂ)
    (hu : u ^ 3 = 3 * u ^ 2 + 3 * u + 1) (hz : z ^ 3 = 3 * z ^ 2 + 3 * z + 1)
    (h0 : (x₀ : ℂ) = a + b + c)
    (h1 : (x₁ : ℂ) = a * u + b * z + c * star z)
    (h2 : (x₂ : ℂ) = a * u ^ 2 + b * z ^ 2 + c * (star z) ^ 2) :
    ∀ n : ℕ, (pisotTraceSeq x₀ x₁ x₂ n : ℂ) = a * u ^ n + b * z ^ n + c * (star z) ^ n := by
  have hsz : (star z) ^ 3 = 3 * (star z) ^ 2 + 3 * star z + 1 := by
    have h := congrArg star hz
    simpa [map_pow, map_add, map_mul, map_ofNat] using h
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simpa [pisotTraceSeq] using h0
    | 1 => simpa [pisotTraceSeq] using h1
    | 2 => simpa [pisotTraceSeq] using h2
    | k + 3 =>
      simp only [pisotTraceSeq, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
      rw [ih (k + 2) (by omega), ih (k + 1) (by omega), ih k (by omega)]
      have hu' : u ^ (k + 3) = 3 * u ^ (k + 2) + 3 * u ^ (k + 1) + u ^ k := by
        calc u ^ (k + 3) = u ^ k * u ^ 3 := by ring
          _ = u ^ k * (3 * u ^ 2 + 3 * u + 1) := by rw [hu]
          _ = 3 * u ^ (k + 2) + 3 * u ^ (k + 1) + u ^ k := by ring
      have hz' : z ^ (k + 3) = 3 * z ^ (k + 2) + 3 * z ^ (k + 1) + z ^ k := by
        calc z ^ (k + 3) = z ^ k * z ^ 3 := by ring
          _ = z ^ k * (3 * z ^ 2 + 3 * z + 1) := by rw [hz]
          _ = 3 * z ^ (k + 2) + 3 * z ^ (k + 1) + z ^ k := by ring
      have hsz' : (star z) ^ (k + 3) =
          3 * (star z) ^ (k + 2) + 3 * (star z) ^ (k + 1) + (star z) ^ k := by
        calc (star z) ^ (k + 3) = (star z) ^ k * (star z) ^ 3 := by ring
          _ = (star z) ^ k * (3 * (star z) ^ 2 + 3 * star z + 1) := by rw [hsz]
          _ = 3 * (star z) ^ (k + 2) + 3 * (star z) ^ (k + 1) + (star z) ^ k := by ring
      rw [hu', hz', hsz']; ring

private lemma cubicTwo_unit_sq {t : ℂ} (ht : t ^ 3 = 2) :
    (1 + t + t ^ 2) ^ 2 = 5 + 4 * t + 3 * t ^ 2 := by
  linear_combination (t + 2) * ht

private lemma cubicTwo_unit_rec {t : ℂ} (ht : t ^ 3 = 2) :
    (1 + t + t ^ 2) ^ 3 = 3 * (1 + t + t ^ 2) ^ 2 + 3 * (1 + t + t ^ 2) + 1 := by
  linear_combination (t ^ 3 + 3 * t ^ 2 + 3 * t + 3) * ht

private lemma cubicTwo_binet_base (a w : ℂ) (ha : a ^ 3 = 2) (hw : w ^ 2 + w + 1 = 0) :
    let t₀ : ℂ := a
    let t₁ : ℂ := a * w
    let t₂ : ℂ := a * w ^ 2
    let u₀ : ℂ := 1 + t₀ + t₀ ^ 2
    let u₁ : ℂ := 1 + t₁ + t₁ ^ 2
    let u₂ : ℂ := 1 + t₂ + t₂ ^ 2
    u₀ ^ 3 = 3 * u₀ ^ 2 + 3 * u₀ + 1 ∧
    u₁ ^ 3 = 3 * u₁ ^ 2 + 3 * u₁ + 1 ∧
    u₀ * u₁ * u₂ = 1 ∧
    (3 : ℂ) = 1 * u₀ + 1 * u₁ + 1 * u₂ ∧
    (15 : ℂ) = 1 * u₀ ^ 2 + 1 * u₁ ^ 2 + 1 * u₂ ^ 2 ∧
    (0 : ℂ) = t₀ + t₁ + t₂ ∧
    (6 : ℂ) = t₀ * u₀ + t₁ * u₁ + t₂ * u₂ ∧
    (18 : ℂ) = t₀ * u₀ ^ 2 + t₁ * u₁ ^ 2 + t₂ * u₂ ^ 2 ∧
    (0 : ℂ) = t₀ ^ 2 + t₁ ^ 2 + t₂ ^ 2 ∧
    (6 : ℂ) = t₀ ^ 2 * u₀ + t₁ ^ 2 * u₁ + t₂ ^ 2 * u₂ ∧
    (24 : ℂ) = t₀ ^ 2 * u₀ ^ 2 + t₁ ^ 2 * u₁ ^ 2 + t₂ ^ 2 * u₂ ^ 2 := by
  intro t₀ t₁ t₂ u₀ u₁ u₂
  have hw3 : w ^ 3 = 1 := by linear_combination (w - 1) * hw
  have ht₀ : t₀ ^ 3 = 2 := ha
  have ht₁ : t₁ ^ 3 = 2 := by simp only [t₁, mul_pow, ha, hw3, mul_one]
  have ht₂ : t₂ ^ 3 = 2 := by
    have hw6 : (w ^ 2) ^ 3 = 1 := by
      calc (w ^ 2) ^ 3 = (w ^ 3) ^ 2 := by ring
        _ = 1 := by rw [hw3, one_pow]
    simp only [t₂, mul_pow, ha, hw6, mul_one]
  have hs1 : t₀ + t₁ + t₂ = 0 := by simp only [t₀, t₁, t₂]; linear_combination a * hw
  have hs2 : t₀ ^ 2 + t₁ ^ 2 + t₂ ^ 2 = 0 := by
    have hw4 : w ^ 4 = w := by calc w ^ 4 = w ^ 3 * w := by ring
      _ = w := by rw [hw3, one_mul]
    simp only [t₀, t₁, t₂, mul_pow, ← pow_mul]
    rw [hw4]; linear_combination a ^ 2 * hw
  have hs3 : t₀ ^ 3 + t₁ ^ 3 + t₂ ^ 3 = 6 := by rw [ht₀, ht₁, ht₂]; norm_num
  have hs4 : t₀ ^ 4 + t₁ ^ 4 + t₂ ^ 4 = 0 := by
    calc t₀ ^ 4 + t₁ ^ 4 + t₂ ^ 4 = t₀ ^ 3 * t₀ + t₁ ^ 3 * t₁ + t₂ ^ 3 * t₂ := by ring
      _ = 2 * (t₀ + t₁ + t₂) := by rw [ht₀, ht₁, ht₂]; ring
      _ = 0 := by rw [hs1, mul_zero]
  have hu₀_sq := cubicTwo_unit_sq ht₀
  have hu₁_sq := cubicTwo_unit_sq ht₁
  have hu₂_sq := cubicTwo_unit_sq ht₂
  refine ⟨cubicTwo_unit_rec ht₀, cubicTwo_unit_rec ht₁, ?_, ?_, ?_, hs1.symm, ?_, ?_, hs2.symm,
    ?_, ?_⟩
  · have hinv₀ : (t₀ - 1) * u₀ = 1 := by linear_combination ht₀
    have hinv₁ : (t₁ - 1) * u₁ = 1 := by linear_combination ht₁
    have hinv₂ : (t₂ - 1) * u₂ = 1 := by linear_combination ht₂
    have hfac : (t₀ - 1) * (t₁ - 1) * (t₂ - 1) = 1 := by
      have hprod : t₀ * t₁ * t₂ = 2 := by
        simp only [t₀, t₁, t₂]
        calc a * (a * w) * (a * w ^ 2) = a ^ 3 * w ^ 3 := by ring
          _ = 2 := by rw [ha, hw3, mul_one]
      have hpair : t₀ * t₁ + t₁ * t₂ + t₂ * t₀ = 0 := by
        simp only [t₀, t₁, t₂]
        linear_combination a ^ 2 * w * hw
      linear_combination hprod - hpair + hs1
    have hmul := congrArg₂ (· * ·) (congrArg₂ (· * ·) hinv₀ hinv₁) hinv₂
    linear_combination hmul - u₀ * u₁ * u₂ * hfac
  · linear_combination -hs1 - hs2
  · rw [hu₀_sq, hu₁_sq, hu₂_sq]; linear_combination -4 * hs1 - 3 * hs2
  · linear_combination -hs1 - hs2 - hs3
  · rw [hu₀_sq, hu₁_sq, hu₂_sq]; linear_combination -5 * hs1 - 4 * hs2 - 3 * hs3
  · linear_combination -hs2 - hs3 - hs4
  · rw [hu₀_sq, hu₁_sq, hu₂_sq]; linear_combination -5 * hs2 - 4 * hs3 - 3 * hs4

/-- Explicit unique-real cubic field witness `ℚ(∛2)` and its Pisot trace sequence `(q_n, r_n, s_n)`
associated with `u = 1 + ∛2 + ∛4`: exhibits a real-embedded cubic number field with a unique real
infinite place, its basis `(1, ∛2, ∛4)`, simultaneous bad approximability, a constant (hence
recurrent) three-term linear recurrence satisfying `HasApproxErrorBound`, `HasBoundedRatio`,
`HasGeometricGrowth`, and `HasNonzeroTripleDet`, and `SatisfiesLittlewoodDiv2` for
`((2 : ℝ) ^ (1 / 3), (2 : ℝ) ^ (2 / 3))`. -/
theorem witness_uniqueReal_cubic_and_recurrent :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra E ℝ) (α β : E),
      Module.finrank ℚ E = 3 ∧
      NumberField.InfinitePlace.nrRealPlaces E = 1 ∧
      LinearIndependent ℚ ![1, α, β] ∧
      algebraMap E ℝ α = (2 : ℝ) ^ (1 / 3 : ℝ) ∧
      algebraMap E ℝ β = (2 : ℝ) ^ (2 / 3 : ℝ) ∧
      IsSimultaneouslyBadlyApproximable ((2 : ℝ) ^ (1 / 3 : ℝ)) ((2 : ℝ) ^ (2 / 3 : ℝ)) ∧
      (∃ (q r s : ℕ → ℤ) (a b c : ℕ → ℚ),
        (∀ n, 0 < q n) ∧
        HasApproxErrorBound ((2 : ℝ) ^ (1 / 3 : ℝ)) ((2 : ℝ) ^ (2 / 3 : ℝ)) q r s ∧
        HasBoundedRatio q ∧
        HasGeometricGrowth q ∧
        HasNonzeroTripleDet q r s ∧
        SatisfiesThreeTermRecurrence q r s a b c ∧
        IsPrefixRecurrent (fun n ↦ (a (n + 3), b (n + 3), c (n + 3))) ∧
        InfiniteWord.IsRecurrentOneSided (fun n ↦ (a (n + 3), b (n + 3), c (n + 3)))) ∧
      SatisfiesLittlewoodDiv2 ((2 : ℝ) ^ (1 / 3 : ℝ)) ((2 : ℝ) ^ (2 / 3 : ℝ)) := by
  classical
  have : Fact (Irreducible pureCubicTwoPoly) := ⟨irreducible_pureCubicTwoPoly⟩
  let E := AdjoinRoot pureCubicTwoPoly
  let θ : E := AdjoinRoot.root pureCubicTwoPoly
  have hfin : Module.finrank ℚ E = 3 := by
    let pb := AdjoinRoot.powerBasis irreducible_pureCubicTwoPoly.ne_zero
    rw [pb.finrank]; simpa [pb, AdjoinRoot.powerBasis_dim] using natDegree_pureCubicTwoPoly
  have : FiniteDimensional ℚ E := Module.finite_of_finrank_pos (by omega)
  have : NumberField E := {}
  set αR : ℝ := (2 : ℝ) ^ (1 / 3 : ℝ)
  set βR : ℝ := (2 : ℝ) ^ (2 / 3 : ℝ)
  have hαR_pos : 0 < αR := Real.rpow_pos_of_pos two_pos _
  have hαR_cube : αR ^ 3 = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]; norm_num
  have hβR_eq : βR = αR ^ 2 := by
    simp only [βR, αR]
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (1 / 3 : ℝ)) 2, ← Real.rpow_mul zero_le_two]
    norm_num
  have haeval_αR : Polynomial.aeval αR pureCubicTwoPoly = 0 := by
    simp [pureCubicTwoPoly, hαR_cube]
  let embR : E →ₐ[ℚ] ℝ := AdjoinRoot.liftAlgHom pureCubicTwoPoly (Algebra.ofId ℚ ℝ) αR haeval_αR
  let : Algebra E ℝ := embR.toRingHom.toAlgebra
  have hθ_img : algebraMap E ℝ θ = αR := AdjoinRoot.liftAlgHom_root _ _ _ _
  have hθ2_img : algebraMap E ℝ (θ ^ 2) = βR := by
    rw [map_pow, hθ_img, hβR_eq]
  have hbasis : LinearIndependent ℚ ![1, θ, θ ^ 2] :=
    linearIndependent_one_root_rootSq irreducible_pureCubicTwoPoly natDegree_pureCubicTwoPoly
  have hr1 : NumberField.InfinitePlace.nrRealPlaces E = 1 := by
    have hsub : Subsingleton {φ : E →+* ℂ // NumberField.ComplexEmbedding.IsReal φ} := by
      refine ⟨fun ⟨φ₁, h₁⟩ ⟨φ₂, h₂⟩ ↦ Subtype.ext ?_⟩
      have hroot_eq (φ : E →+* ℂ) (hφ : NumberField.ComplexEmbedding.IsReal φ) :
          φ θ = (αR : ℂ) := by
        have him : (φ θ).im = 0 := by
          have hconj := RingHom.congr_fun (NumberField.ComplexEmbedding.isReal_iff.mp hφ) θ
          exact Complex.conj_eq_iff_im.mp hconj
        have hcube_C : (φ θ) ^ 3 = 2 := by
          have hθ3 : θ ^ 3 = 2 := by
            have hr := AdjoinRoot.eval₂_root pureCubicTwoPoly
            change Polynomial.eval₂ (AdjoinRoot.of pureCubicTwoPoly) θ (X ^ 3 - C 2) = 0 at hr
            rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, map_ofNat,
              sub_eq_zero] at hr
            exact hr
          have h := congrArg φ hθ3
          simpa [map_pow, map_ofNat] using h
        have hre_cube : (φ θ).re ^ 3 = αR ^ 3 := by
          have hre := congrArg Complex.re hcube_C
          have hreal_eq : φ θ = ((φ θ).re : ℂ) := Complex.ext rfl (by simpa using him)
          rw [hreal_eq, ← Complex.ofReal_pow, Complex.ofReal_re] at hre
          rw [hαR_cube]; simpa using hre
        have hre_eq : (φ θ).re = αR :=
          (StrictMono.injective (Odd.strictMono_pow (by decide))) hre_cube
        exact Complex.ext hre_eq (by simpa using him)
      have hrat : ∀ φ : E →+* ℂ, φ.comp (AdjoinRoot.of pureCubicTwoPoly) = Rat.castHom ℂ :=
        fun φ ↦ RingHom.ext_rat _ _
      exact AdjoinRoot.ringHom_ext (by rw [hrat φ₁, hrat φ₂])
        (by rw [hroot_eq φ₁ h₁, hroot_eq φ₂ h₂])
    have hle : NumberField.InfinitePlace.nrRealPlaces E ≤ 1 := by
      rw [← NumberField.InfinitePlace.card_real_embeddings]
      exact Fintype.card_le_one_iff_subsingleton.mpr hsub
    rcases cubic_nrRealPlaces_one_or_three hfin with ⟨h1, -, -⟩ | ⟨-, h3, -⟩
    · exact h1
    · omega
  have hBad : IsSimultaneouslyBadlyApproximable αR βR := by
    simpa [hθ_img, hθ2_img] using isSimultaneouslyBadlyApproximable_of_cubic_basis hfin hbasis
  have hLdiv2 : SatisfiesLittlewoodDiv2 αR βR := by
    simpa [hθ_img, hθ2_img] using satisfiesLittlewoodDiv2_of_cubic_basis hfin hbasis
  -- Explicit Pisot trace sequence for u = 1 + ∛2 + ∛4
  let q := pisotTraceSeq 3 3 15
  let r := pisotTraceSeq 0 6 18
  let s := pisotTraceSeq 0 6 24
  have hq_mono_pos : ∀ n : ℕ, 3 ≤ q n ∧ q n ≤ q (n + 1) ∧ q (n + 1) ≤ 7 * q n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      match n with
      | 0 => simp [q, pisotTraceSeq]
      | 1 => simp [q, pisotTraceSeq]
      | 2 =>
        have hq3 : q (2 + 1) = 57 := by simp [q, pisotTraceSeq]
        have hq2 : q 2 = 15 := rfl
        omega
      | k + 3 =>
        have h0 : 3 ≤ q k ∧ q k ≤ q (k + 1) ∧ q (k + 1) ≤ 7 * q k := ih k (by omega)
        have h1 : 3 ≤ q (k + 1) ∧ q (k + 1) ≤ q (k + 2) ∧ q (k + 2) ≤ 7 * q (k + 1) :=
          ih (k + 1) (by omega)
        have h2 : 3 ≤ q (k + 2) ∧ q (k + 2) ≤ q (k + 3) ∧ q (k + 3) ≤ 7 * q (k + 2) :=
          ih (k + 2) (by omega)
        have hrec : q (k + 3 + 1) = 3 * q (k + 3) + 3 * q (k + 2) + q (k + 1) := by
          simp [q, pisotTraceSeq]
        have hrec3 : q (k + 3) = 3 * q (k + 2) + 3 * q (k + 1) + q k := by
          simp [q, pisotTraceSeq]
        omega
  have hq_pos : ∀ n, 0 < q n := fun n ↦ by linarith [(hq_mono_pos n).1]
  have hratio : HasBoundedRatio q := by
    rw [hasBoundedRatio_iff]
    refine ⟨1, 7, zero_lt_one, by norm_num, fun n ↦ ?_⟩
    have h := hq_mono_pos n
    exact ⟨by rw [one_mul]; exact_mod_cast (by linarith : q n ≤ q (n + 1)),
      by exact_mod_cast (by linarith : q (n + 1) ≤ 7 * q n)⟩
  have hgeom : HasGeometricGrowth q := by
    rw [hasGeometricGrowth_iff]
    refine ⟨2, 3, by norm_num, by norm_num, fun n ↦ ?_⟩
    match n with
    | 0 => norm_num [q, pisotTraceSeq]
    | 1 => norm_num [q, pisotTraceSeq]
    | k + 2 =>
      have h0 := hq_mono_pos k
      have h1 := hq_mono_pos (k + 1)
      have h2 := hq_mono_pos (k + 2)
      have h3 := hq_mono_pos (k + 3)
      have hrec : q (k + 4) = 3 * q (k + 3) + 3 * q (k + 2) + q (k + 1) := by
        simp [q, pisotTraceSeq]
      have hge : 3 * q (k + 2) ≤ q (k + 4) := by omega
      exact_mod_cast hge
  have hdet : HasNonzeroTripleDet q r s := by
    have hdet_eq : ∀ n : ℕ, 2 ≤ n → tripleDet q r s n = -108 := by
      intro n hn
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
      induction k with
      | zero =>
        rw [tripleDet_def, Matrix.det_fin_three]
        simp [q, r, s, pisotTraceSeq]
      | succ k ih =>
        let A : Matrix (Fin 3) (Fin 3) ℤ := ![![3, 3, 1], ![1, 0, 0], ![0, 1, 0]]
        have hmat : tripleMatrix q r s (k + 1 + 2) = A * tripleMatrix q r s (k + 2) := by
          ext i j
          rw [Matrix.mul_apply, Fin.sum_univ_three]
          fin_cases i <;> fin_cases j <;> simp [A, q, r, s, pisotTraceSeq]
        have hdetA : A.det = 1 := by rw [Matrix.det_fin_three]; simp [A]
        rw [tripleDet_def, hmat, Matrix.det_mul, hdetA, one_mul, ← tripleDet_def]
        exact ih (by omega)
    rw [hasNonzeroTripleDet_iff]
    intro n hn
    rw [hdet_eq n hn]; norm_num
  have hrec_all : SatisfiesThreeTermRecurrence q r s (fun _ ↦ 3) (fun _ ↦ 3) (fun _ ↦ 1) := by
    rw [satisfiesThreeTermRecurrence_iff]
    intro n hn
    refine ⟨?_, ?_, ?_⟩ <;>
      · simpa using congrArg (Int.cast : ℤ → ℚ) (pisotTraceSeq_rec _ _ _ hn)
  have hpref : IsPrefixRecurrent (fun _ : ℕ ↦ ((3 : ℚ), (3 : ℚ), (1 : ℚ))) := by
    rw [isPrefixRecurrent_iff]
    exact fun _ ↦ ⟨1, Nat.zero_lt_one, fun _ _ ↦ rfl⟩
  have hone : InfiniteWord.IsRecurrentOneSided (fun _ : ℕ ↦ ((3 : ℚ), (3 : ℚ), (1 : ℚ))) :=
    isPrefixRecurrent_iff_isRecurrentOneSided.mp hpref
  -- Closed-form Binet bound proving `(1.1)` HasApproxErrorBound
  have happrox : HasApproxErrorBound αR βR q r s := by
    rw [hasApproxErrorBound_iff]
    set uR : ℝ := 1 + αR + βR
    have huR_gt1 : 1 < uR := by
      have hβR_pos : 0 < βR := Real.rpow_pos_of_pos two_pos _
      linarith
    have huR_pos : 0 < uR := zero_lt_one.trans huR_gt1
    set ω : ℂ := ((-1 : ℂ) + (Real.sqrt 3 : ℂ) * Complex.I) / 2
    have hω_sq : ω ^ 2 + ω + 1 = 0 := by
      simp only [ω]
      have h3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
      have hI : Complex.I ^ 2 = -1 := Complex.I_sq
      ring_nf; rw [h3, hI]; ring
    have hω_cube : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω_sq
    have hstar_ω : star ω = ω ^ 2 := by
      simp only [ω, Complex.star_def, map_div₀, map_add, map_neg, map_one, map_mul,
        Complex.conj_ofReal, Complex.conj_I, map_ofNat]
      have h3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
      have hI : Complex.I ^ 2 = -1 := Complex.I_sq
      ring_nf; rw [h3, hI]; ring
    have hαC3 : (αR : ℂ) ^ 3 = 2 := by exact_mod_cast hαR_cube
    have hβC : (βR : ℂ) = (αR : ℂ) ^ 2 := by exact_mod_cast hβR_eq
    have huC_eq : (uR : ℂ) = 1 + (αR : ℂ) + (αR : ℂ) ^ 2 := by
      simp only [uR, Complex.ofReal_add, Complex.ofReal_one, hβC]
    set z : ℂ := 1 + (αR : ℂ) * ω + ((αR : ℂ) * ω) ^ 2
    have hstar_z : star z = 1 + (αR : ℂ) * ω ^ 2 + ((αR : ℂ) * ω ^ 2) ^ 2 := by
      simp only [z, map_add, map_one, map_mul, map_pow, Complex.star_def, Complex.conj_ofReal]
      rw [← Complex.star_def, hstar_ω]
    obtain ⟨hu_rec, hz_rec, hprod, hq1, hq2, hr0, hr1_b, hr2, hs0, hs1_b, hs2⟩ :=
      cubicTwo_binet_base (αR : ℂ) ω hαC3 hω_sq
    rw [← huC_eq] at hu_rec hprod hq1 hq2 hr1_b hr2 hs1_b hs2
    rw [← hstar_z] at hprod hq1 hq2 hr1_b hr2 hs1_b hs2
    have hnorm_z_sq : uR * ‖z‖ ^ 2 = 1 := by
      have h1 := congrArg (‖·‖) hprod
      rw [norm_mul, norm_mul, norm_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos huR_pos,
        norm_star, mul_assoc, ← sq] at h1
      exact h1
    have hnorm_z_eq : ‖z‖ = uR ^ (-1 / 2 : ℝ) := by
      have hsq_eq : ‖z‖ ^ 2 = (uR ^ (-1 / 2 : ℝ)) ^ 2 := by
        rw [← Real.rpow_natCast (uR ^ (-1 / 2 : ℝ)) 2, ← Real.rpow_mul huR_pos.le]
        norm_num
        rw [Real.rpow_neg_one]
        exact eq_inv_of_mul_eq_one_right (by linarith)
      nlinarith [norm_nonneg z, Real.rpow_nonneg huR_pos.le (-1 / 2 : ℝ)]
    have hnorm_z_le1 : ‖z‖ ≤ 1 := by
      rw [hnorm_z_eq]
      exact Real.rpow_le_one_of_one_le_of_nonpos huR_gt1.le (by norm_num)
    have hq_binet := pisotTraceSeq_complex_formula 3 3 15 1 1 1 (uR : ℂ) z hu_rec hz_rec
      (by norm_num) (by simpa using hq1) (by simpa using hq2)
    have hr_binet := pisotTraceSeq_complex_formula 0 6 18 (αR : ℂ) ((αR : ℂ) * ω)
      ((αR : ℂ) * ω ^ 2) (uR : ℂ) z hu_rec hz_rec
      (by simpa using hr0) (by simpa using hr1_b) (by simpa using hr2)
    have hs_binet := pisotTraceSeq_complex_formula 0 6 24 ((αR : ℂ) ^ 2) (((αR : ℂ) * ω) ^ 2)
      (((αR : ℂ) * ω ^ 2) ^ 2) (uR : ℂ) z hu_rec hz_rec
      (by simpa using hs0) (by simpa using hs1_b) (by simpa using hs2)
    set C_err : ℝ := 1 + Real.sqrt 3 *
      max (‖(αR : ℂ) * (1 - ω)‖ + ‖(αR : ℂ) * (1 - ω ^ 2)‖)
          (‖(βR : ℂ) * (1 - ω ^ 2)‖ + ‖(βR : ℂ) * (1 - ω)‖)
    have hC_err_pos : 0 < C_err := by
      have : 0 ≤ max (‖(αR : ℂ) * (1 - ω)‖ + ‖(αR : ℂ) * (1 - ω ^ 2)‖)
          (‖(βR : ℂ) * (1 - ω ^ 2)‖ + ‖(βR : ℂ) * (1 - ω)‖) :=
        le_max_of_le_left (by positivity)
      positivity
    refine ⟨C_err, hC_err_pos, fun n ↦ ?_⟩
    have hqn_ub : (q n : ℝ) ≤ 3 * uR ^ n := by
      have hC := congrArg (‖·‖) (hq_binet n)
      rw [Complex.norm_intCast, abs_of_pos (Int.cast_pos.mpr (hq_pos n))] at hC
      rw [hC]
      have h1 : ‖(1 : ℂ) * (uR : ℂ) ^ n + 1 * z ^ n + 1 * (star z) ^ n‖ ≤
          uR ^ n + ‖z‖ ^ n + ‖z‖ ^ n := by
        calc ‖(1 : ℂ) * (uR : ℂ) ^ n + 1 * z ^ n + 1 * (star z) ^ n‖
            ≤ ‖(1 : ℂ) * (uR : ℂ) ^ n + 1 * z ^ n‖ + ‖(1 : ℂ) * (star z) ^ n‖ := norm_add_le _ _
          _ ≤ ‖(1 : ℂ) * (uR : ℂ) ^ n‖ + ‖(1 : ℂ) * z ^ n‖ + ‖(1 : ℂ) * (star z) ^ n‖ := by
              gcongr; exact norm_add_le _ _
          _ = uR ^ n + ‖z‖ ^ n + ‖z‖ ^ n := by
              simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos huR_pos]
      have hz_le_u : ‖z‖ ^ n ≤ uR ^ n :=
        (pow_le_one₀ (norm_nonneg z) hnorm_z_le1).trans (one_le_pow₀ huR_gt1.le)
      linarith
    have hqn_sqrt : (q n : ℝ) ^ (1 / 2 : ℝ) ≤ Real.sqrt 3 * (uR ^ n) ^ (1 / 2 : ℝ) := by
      calc (q n : ℝ) ^ (1 / 2 : ℝ)
          ≤ (3 * uR ^ n) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (Int.cast_nonneg (hq_pos n).le) hqn_ub (by norm_num)
        _ = (3 : ℝ) ^ (1 / 2 : ℝ) * (uR ^ n) ^ (1 / 2 : ℝ) :=
            Real.mul_rpow (by norm_num) (pow_nonneg huR_pos.le n)
        _ = Real.sqrt 3 * (uR ^ n) ^ (1 / 2 : ℝ) := by rw [Real.sqrt_eq_rpow]
    have hzn_eq : ‖z‖ ^ n = (uR ^ n) ^ (-1 / 2 : ℝ) := by
      rw [hnorm_z_eq, ← Real.rpow_natCast (uR ^ (-1 / 2 : ℝ)) n, ← Real.rpow_mul huR_pos.le,
        ← Real.rpow_natCast uR n, ← Real.rpow_mul huR_pos.le]
      congr 1; ring
    have hcancel : (uR ^ n) ^ (1 / 2 : ℝ) * ‖z‖ ^ n = 1 := by
      rw [hzn_eq, ← Real.rpow_add (pow_pos huR_pos n)]; norm_num
    refine ⟨?_, ?_⟩
    · have hsub : (((q n : ℝ) * αR - (r n : ℝ) : ℝ) : ℂ) =
          (αR : ℂ) * (1 - ω) * z ^ n + (αR : ℂ) * (1 - ω ^ 2) * (star z) ^ n := by
        push_cast; rw [hq_binet n, hr_binet n]; ring
      have hnorm := congrArg (‖·‖) hsub
      rw [Complex.norm_real, Real.norm_eq_abs] at hnorm
      have herr : |(q n : ℝ) * αR - r n| ≤
          (‖(αR : ℂ) * (1 - ω)‖ + ‖(αR : ℂ) * (1 - ω ^ 2)‖) * ‖z‖ ^ n := by
        rw [hnorm]
        calc ‖(αR : ℂ) * (1 - ω) * z ^ n + (αR : ℂ) * (1 - ω ^ 2) * (star z) ^ n‖
            ≤ ‖(αR : ℂ) * (1 - ω) * z ^ n‖ + ‖(αR : ℂ) * (1 - ω ^ 2) * (star z) ^ n‖ :=
              norm_add_le _ _
          _ = (‖(αR : ℂ) * (1 - ω)‖ + ‖(αR : ℂ) * (1 - ω ^ 2)‖) * ‖z‖ ^ n := by
              simp only [norm_mul, norm_pow, norm_star]; ring
      calc (q n : ℝ) ^ (1 / 2 : ℝ) * |(q n : ℝ) * αR - r n|
          ≤ (Real.sqrt 3 * (uR ^ n) ^ (1 / 2 : ℝ)) *
              ((‖(αR : ℂ) * (1 - ω)‖ + ‖(αR : ℂ) * (1 - ω ^ 2)‖) * ‖z‖ ^ n) :=
            mul_le_mul hqn_sqrt herr (abs_nonneg _) (by positivity)
        _ = Real.sqrt 3 * (‖(αR : ℂ) * (1 - ω)‖ + ‖(αR : ℂ) * (1 - ω ^ 2)‖) *
              ((uR ^ n) ^ (1 / 2 : ℝ) * ‖z‖ ^ n) := by ring
        _ = Real.sqrt 3 * (‖(αR : ℂ) * (1 - ω)‖ + ‖(αR : ℂ) * (1 - ω ^ 2)‖) := by
            rw [hcancel, mul_one]
        _ ≤ C_err := by
            have h1 := mul_le_mul_of_nonneg_left
              (le_max_left (‖(αR : ℂ) * (1 - ω)‖ + ‖(αR : ℂ) * (1 - ω ^ 2)‖)
                (‖(βR : ℂ) * (1 - ω ^ 2)‖ + ‖(βR : ℂ) * (1 - ω)‖)) (Real.sqrt_nonneg 3)
            linarith
    · have hω4 : ω ^ 4 = ω := by
        calc ω ^ 4 = ω ^ 3 * ω := by ring
          _ = ω := by rw [hω_cube, one_mul]
      have hsub : (((q n : ℝ) * βR - (s n : ℝ) : ℝ) : ℂ) =
          (βR : ℂ) * (1 - ω ^ 2) * z ^ n + (βR : ℂ) * (1 - ω) * (star z) ^ n := by
        push_cast; rw [hq_binet n, hs_binet n, hβC]
        have h1 : (((αR : ℂ) * ω ^ 2) ^ 2) = (αR : ℂ) ^ 2 * ω := by
          rw [mul_pow, ← pow_mul, hω4]
        rw [h1]; ring
      have hnorm := congrArg (‖·‖) hsub
      rw [Complex.norm_real, Real.norm_eq_abs] at hnorm
      have herr : |(q n : ℝ) * βR - s n| ≤
          (‖(βR : ℂ) * (1 - ω ^ 2)‖ + ‖(βR : ℂ) * (1 - ω)‖) * ‖z‖ ^ n := by
        rw [hnorm]
        calc ‖(βR : ℂ) * (1 - ω ^ 2) * z ^ n + (βR : ℂ) * (1 - ω) * (star z) ^ n‖
            ≤ ‖(βR : ℂ) * (1 - ω ^ 2) * z ^ n‖ + ‖(βR : ℂ) * (1 - ω) * (star z) ^ n‖ :=
              norm_add_le _ _
          _ = (‖(βR : ℂ) * (1 - ω ^ 2)‖ + ‖(βR : ℂ) * (1 - ω)‖) * ‖z‖ ^ n := by
              simp only [norm_mul, norm_pow, norm_star]; ring
      calc (q n : ℝ) ^ (1 / 2 : ℝ) * |(q n : ℝ) * βR - s n|
          ≤ (Real.sqrt 3 * (uR ^ n) ^ (1 / 2 : ℝ)) *
              ((‖(βR : ℂ) * (1 - ω ^ 2)‖ + ‖(βR : ℂ) * (1 - ω)‖) * ‖z‖ ^ n) :=
            mul_le_mul hqn_sqrt herr (abs_nonneg _) (by positivity)
        _ = Real.sqrt 3 * (‖(βR : ℂ) * (1 - ω ^ 2)‖ + ‖(βR : ℂ) * (1 - ω)‖) *
              ((uR ^ n) ^ (1 / 2 : ℝ) * ‖z‖ ^ n) := by ring
        _ = Real.sqrt 3 * (‖(βR : ℂ) * (1 - ω ^ 2)‖ + ‖(βR : ℂ) * (1 - ω)‖) := by
            rw [hcancel, mul_one]
        _ ≤ C_err := by
            have h1 := mul_le_mul_of_nonneg_left
              (le_max_right (‖(αR : ℂ) * (1 - ω)‖ + ‖(αR : ℂ) * (1 - ω ^ 2)‖)
                (‖(βR : ℂ) * (1 - ω ^ 2)‖ + ‖(βR : ℂ) * (1 - ω)‖)) (Real.sqrt_nonneg 3)
            linarith
  exact ⟨E, inferInstance, inferInstance, inferInstance, θ, θ ^ 2, hfin, hr1, hbasis, hθ_img,
    hθ2_img, hBad,
    ⟨q, r, s, fun _ ↦ 3, fun _ ↦ 3, fun _ ↦ 1, hq_pos, happrox, hratio, hgeom, hdet, hrec_all,
      hpref, hone⟩,
    hLdiv2⟩

/-- Explicit totally real cubic field witness `ℚ[X] / (X ^ 3 - 3 X - 1)`: exhibits a real-embedded
totally real cubic number field `E` and `ℚ`-basis `(1, α, β)` satisfying
`SatisfiesLittlewoodDiv2` and jointly inhabiting the hypotheses of `theorem_1_5_b`,
`satisfiesLittlewoodDiv2_of_cubic_basis`, `demathan_teulie_padic_liminf_totallyReal`, and
`corollary_1_4_of_cubic_basis`. -/
theorem witness_totallyReal_cubic :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra E ℝ) (α β : E),
      Module.finrank ℚ E = 3 ∧
      NumberField.IsTotallyReal E ∧
      LinearIndependent ℚ ![1, α, β] ∧
      SatisfiesLittlewoodDiv2 (algebraMap E ℝ α) (algebraMap E ℝ β) := by
  classical
  have : Fact (Irreducible totallyRealCubicPoly) := ⟨irreducible_totallyRealCubicPoly⟩
  let E := AdjoinRoot totallyRealCubicPoly
  let θ : E := AdjoinRoot.root totallyRealCubicPoly
  have hfin : Module.finrank ℚ E = 3 := by
    let pb := AdjoinRoot.powerBasis irreducible_totallyRealCubicPoly.ne_zero
    rw [pb.finrank]; simpa [pb, AdjoinRoot.powerBasis_dim] using natDegree_totallyRealCubicPoly
  have : FiniteDimensional ℚ E := Module.finite_of_finrank_pos (by omega)
  have : NumberField E := {}
  let g : ℝ → ℝ := fun x ↦ x ^ 3 - 3 * x - 1
  have hg_cont : Continuous g := by fun_prop
  have hex_root (a b : ℝ) (hab : a ≤ b) (hfa : g a ≤ 0) (hfb : 0 ≤ g b) :
      ∃ x ∈ Set.Icc a b, g x = 0 :=
    intermediate_value_Icc hab hg_cont.continuousOn ⟨hfa, hfb⟩
  obtain ⟨r₁, ⟨hr₁_lo, hr₁_hi⟩, hr₁_zero⟩ :=
    hex_root (-2) (-1) (by norm_num) (by norm_num [g]) (by norm_num [g])
  obtain ⟨r₃, ⟨hr₃_lo, hr₃_hi⟩, hr₃_zero⟩ :=
    hex_root 0 2 (by norm_num) (by norm_num [g]) (by norm_num [g])
  have hr₁_ne_r₃ : r₁ ≠ r₃ := by linarith
  have haeval (r : ℝ) (hr : g r = 0) : Polynomial.aeval r totallyRealCubicPoly = 0 := by
    simpa [totallyRealCubicPoly, g] using hr
  let emb₁ : E →ₐ[ℚ] ℝ :=
    AdjoinRoot.liftAlgHom totallyRealCubicPoly (Algebra.ofId ℚ ℝ) r₁ (haeval r₁ hr₁_zero)
  let emb₃ : E →ₐ[ℚ] ℝ :=
    AdjoinRoot.liftAlgHom totallyRealCubicPoly (Algebra.ofId ℚ ℝ) r₃ (haeval r₃ hr₃_zero)
  let : Algebra E ℝ := emb₃.toRingHom.toAlgebra
  have hbasis : LinearIndependent ℚ ![1, θ, θ ^ 2] :=
    linearIndependent_one_root_rootSq irreducible_totallyRealCubicPoly
      natDegree_totallyRealCubicPoly
  have htr : NumberField.IsTotallyReal E := by
    let φ₁ : E →+* ℂ := Complex.ofRealHom.comp emb₁.toRingHom
    let φ₃ : E →+* ℂ := Complex.ofRealHom.comp emb₃.toRingHom
    have hφ₁_real : NumberField.ComplexEmbedding.IsReal φ₁ :=
      NumberField.ComplexEmbedding.isReal_iff.mpr (RingHom.ext fun x ↦ Complex.conj_ofReal _)
    have hφ₃_real : NumberField.ComplexEmbedding.IsReal φ₃ :=
      NumberField.ComplexEmbedding.isReal_iff.mpr (RingHom.ext fun x ↦ Complex.conj_ofReal _)
    have hne : (⟨φ₁, hφ₁_real⟩ : {φ : E →+* ℂ // NumberField.ComplexEmbedding.IsReal φ}) ≠
        ⟨φ₃, hφ₃_real⟩ := by
      intro heq
      have hθ := RingHom.congr_fun (congrArg Subtype.val heq) θ
      have h1 : emb₁ θ = r₁ := AdjoinRoot.liftAlgHom_root _ _ _ _
      have h3 : emb₃ θ = r₃ := AdjoinRoot.liftAlgHom_root _ _ _ _
      simp only [φ₁, φ₃, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Complex.ofRealHom_eq_coe, Complex.ofReal_inj, h1, h3] at hθ
      exact hr₁_ne_r₃ hθ
    have hgt1 : 1 < NumberField.InfinitePlace.nrRealPlaces E := by
      rw [← NumberField.InfinitePlace.card_real_embeddings]
      exact Fintype.one_lt_card_iff.mpr ⟨⟨φ₁, hφ₁_real⟩, ⟨φ₃, hφ₃_real⟩, hne⟩
    rcases cubic_nrRealPlaces_one_or_three hfin with ⟨h1, -, -⟩ | ⟨htr, -, -⟩
    · omega
    · exact htr
  exact ⟨E, inferInstance, inferInstance, inferInstance, θ, θ ^ 2, hfin, htr, hbasis,
    satisfiesLittlewoodDiv2_of_cubic_basis hfin hbasis⟩

end ConcreteCubicWitnesses

end Papers.arxiv_2402_08850
