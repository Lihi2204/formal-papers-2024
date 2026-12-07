module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Schager, Michael Wallner, "A
   Bijection between Stacked Directed Polyominoes and Motzkin Paths with Alternative
   Catastrophes", arXiv:2406.16417 (v2), https://arxiv.org/abs/2406.16417, DOI:
   https://doi.org/10.4204/EPTCS.403.34. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Analytic.SingularityTransfer
public import PaperLib.Combinatorics.Enumerative.Motzkin
public import Mathlib.Basic.Real.Basic
public import TauCeti.RingTheory.PowerSeries.OpenDisc.Basic
public import TauCeti.RingTheory.PowerSeries.OpenDisc.Eval

/-!
# Analyticity of Motzkin Series and Polar Singularity Transfer

Establishes the analytic-combinatorics engine on `PowerSeries.OnOpenDisc` needed for the
asymptotic parameter analysis of `arXiv:2406.16417v2` under standard Lean axioms:

1. Open-disc analyticity of `PowerSeries.motzkinSeries ℝ`, `PowerSeries.motzkinDiscriminant ℝ`,
   and `PowerSeries.posSqrt (PowerSeries.motzkinDiscriminant ℝ)` on `|z| < 1 / 3`.
2. Exact evaluations of `PowerSeries.posSqrt (PowerSeries.motzkinDiscriminant ℝ)` and
   `PowerSeries.motzkinSeries ℝ` at the dominant pole `ρ₀ = 2 / 7`.
3. Linear-factor division `(1 - C ρ⁻¹ * X)` and shift division `X ^ m` inside `OnOpenDisc R₀`.
4. Simple-pole and double-pole singularity transfer theorems, including ratio limits and
   `X ^ k`-cleared variants.
-/

public section

namespace Papers.arxiv_2406_16417

open Filter Asymptotics
open scoped Topology Asymptotics PowerSeries

section OpenDiscEvalHelpers

/-- Evaluation of a difference of two power series on an open disc splits into the difference of
their evaluations at any point strictly inside the disc. -/
theorem evalAt_sub_onOpenDisc {R A : Type*} [NormedCommRing R] [NormedRing A] [Algebra R A]
    [IsBoundedSMul R A] [CompleteSpace A] {R₀ : ℝ} {f g : R⟦X⟧} {b : A}
    (hf : f.OnOpenDisc R₀) (hg : g.OnOpenDisc R₀) (hb : ‖b‖ < R₀) :
    (f - g).evalAt b = f.evalAt b - g.evalAt b := by
  rw [sub_eq_add_neg, hf.evalAt_add hg.neg hb, PowerSeries.evalAt_neg, sub_eq_add_neg]

/-- Evaluation of a natural-number power of a power series on an open disc equals the power of
its evaluation at any point strictly inside the disc. -/
theorem evalAt_pow_onOpenDisc {R A : Type*} [NormedCommRing R] [NormedRing A] [Algebra R A]
    [IsBoundedSMul R A] [CompleteSpace A] {R₀ : ℝ} {f : R⟦X⟧} {b : A}
    (hf : f.OnOpenDisc R₀) (k : ℕ) (hb : ‖b‖ < R₀) :
    (f ^ k).evalAt b = f.evalAt b ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, (hf.pow k).evalAt_mul hf hb, ih]

/-- Evaluation of `X ^ k` at `b` equals `b ^ k`. -/
theorem evalAt_X_pow {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    [TopologicalSpace A] (k : ℕ) (b : A) :
    ((PowerSeries.X : R⟦X⟧) ^ k).evalAt b = b ^ k := by
  have hcoe : ((PowerSeries.X : R⟦X⟧) ^ k) = ((Polynomial.X ^ k : Polynomial R) : R⟦X⟧) := by
    simp
  rw [hcoe, PowerSeries.evalAt_coe, map_pow, Polynomial.aeval_X]

end OpenDiscEvalHelpers

section MotzkinOpenDisc

/-- The real Motzkin generating series `∑ Mₙ Xⁿ` lies on the open disc of radius `1 / 3`. -/
theorem onOpenDisc_motzkinSeries : (PowerSeries.motzkinSeries ℝ).OnOpenDisc (1 / 3) := by
  rw [PowerSeries.onOpenDisc_iff]
  intro r hr0 hr
  rw [PowerSeries.isRestricted_iff']
  have hlim : Tendsto (fun n : ℕ ↦ (3 * r) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by linarith)
  refine squeeze_zero (fun n ↦ by positivity) (fun n ↦ ?_) hlim
  rw [PowerSeries.coeff_motzkinSeries, Real.norm_of_nonneg (Nat.cast_nonneg _), mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hr0.le n)
  exact_mod_cast Nat.motzkin_le_three_pow n

/-- The Motzkin discriminant `1 - 2X - 3X²` lies on the open disc of radius `1 / 3`. -/
theorem onOpenDisc_motzkinDiscriminant :
    (PowerSeries.motzkinDiscriminant ℝ).OnOpenDisc (1 / 3) := by
  have h2 : (2 : ℝ⟦X⟧) = PowerSeries.C 2 := (map_ofNat (PowerSeries.C (R := ℝ)) 2).symm
  have h3 : (3 : ℝ⟦X⟧) = PowerSeries.C 3 := (map_ofNat (PowerSeries.C (R := ℝ)) 3).symm
  rw [PowerSeries.motzkinDiscriminant_def, h2, h3]
  exact ((PowerSeries.onOpenDisc_one.sub
    ((PowerSeries.onOpenDisc_C 2).mul PowerSeries.onOpenDisc_X)).sub
    ((PowerSeries.onOpenDisc_C 3).mul (PowerSeries.onOpenDisc_X.pow 2)))

/-- The principal square root `√(1 - 2X - 3X²)` of the Motzkin discriminant lies on the open
disc of radius `1 / 3`. -/
theorem onOpenDisc_posSqrt_motzkinDiscriminant :
    (PowerSeries.posSqrt (PowerSeries.motzkinDiscriminant ℝ)).OnOpenDisc (1 / 3) := by
  rw [← PowerSeries.one_sub_X_sub_two_mul_X_sq_mul_motzkinSeries_eq_posSqrt]
  have h2 : (2 : ℝ⟦X⟧) = PowerSeries.C 2 := (map_ofNat (PowerSeries.C (R := ℝ)) 2).symm
  rw [h2]
  exact (PowerSeries.onOpenDisc_one.sub PowerSeries.onOpenDisc_X).sub
    (((PowerSeries.onOpenDisc_C 2).mul (PowerSeries.onOpenDisc_X.pow 2)).mul
      onOpenDisc_motzkinSeries)

private theorem evalAt_motzkin_two_sevenths_rel :
    5 / 7 - (8 / 49) * (PowerSeries.motzkinSeries ℝ).evalAt (2 / 7 : ℝ) =
      (PowerSeries.posSqrt (PowerSeries.motzkinDiscriminant ℝ)).evalAt (2 / 7 : ℝ) := by
  have hb : ‖(2 / 7 : ℝ)‖ < 1 / 3 := by norm_num
  have h2 : (2 : ℝ⟦X⟧) = PowerSeries.C 2 := (map_ofNat (PowerSeries.C (R := ℝ)) 2).symm
  have hlin :
      1 - PowerSeries.X - PowerSeries.C 2 * PowerSeries.X ^ 2 * PowerSeries.motzkinSeries ℝ =
        PowerSeries.posSqrt (PowerSeries.motzkinDiscriminant ℝ) := by
    rw [← h2]
    exact PowerSeries.one_sub_X_sub_two_mul_X_sq_mul_motzkinSeries_eq_posSqrt ℝ
  have heval := congrArg (fun f : ℝ⟦X⟧ ↦ f.evalAt (2 / 7 : ℝ)) hlin
  have h1X : (1 - PowerSeries.X : ℝ⟦X⟧).OnOpenDisc (1 / 3) :=
    PowerSeries.onOpenDisc_one.sub PowerSeries.onOpenDisc_X
  have h2X2 : (PowerSeries.C 2 * PowerSeries.X ^ 2 : ℝ⟦X⟧).OnOpenDisc (1 / 3) :=
    (PowerSeries.onOpenDisc_C 2).mul (PowerSeries.onOpenDisc_X.pow 2)
  rw [evalAt_sub_onOpenDisc h1X (h2X2.mul onOpenDisc_motzkinSeries) hb,
    evalAt_sub_onOpenDisc PowerSeries.onOpenDisc_one PowerSeries.onOpenDisc_X hb,
    h2X2.evalAt_mul onOpenDisc_motzkinSeries hb,
    (PowerSeries.onOpenDisc_C 2).evalAt_mul (PowerSeries.onOpenDisc_X.pow 2) hb,
    PowerSeries.evalAt_one, PowerSeries.evalAt_X, PowerSeries.evalAt_C, evalAt_X_pow] at heval
  norm_num at heval
  linarith

/-- At `z = 2 / 7`, the principal square root `√(1 - 2z - 3z²)` evaluates to `3 / 7`. -/
theorem evalAt_two_sevenths_posSqrt_motzkinDiscriminant :
    (PowerSeries.posSqrt (PowerSeries.motzkinDiscriminant ℝ)).evalAt (2 / 7 : ℝ) = 3 / 7 := by
  have hb : ‖(2 / 7 : ℝ)‖ < 1 / 3 := by norm_num
  have h2 : (2 : ℝ⟦X⟧) = PowerSeries.C 2 := (map_ofNat (PowerSeries.C (R := ℝ)) 2).symm
  have h3 : (3 : ℝ⟦X⟧) = PowerSeries.C 3 := (map_ofNat (PowerSeries.C (R := ℝ)) 3).symm
  have hΔ_sq :
      PowerSeries.posSqrt (PowerSeries.motzkinDiscriminant ℝ) ^ 2 =
        1 - PowerSeries.C 2 * PowerSeries.X - PowerSeries.C 3 * PowerSeries.X ^ 2 := by
    rw [PowerSeries.posSqrt_sq (PowerSeries.constantCoeff_motzkinDiscriminant (R := ℝ)),
      PowerSeries.motzkinDiscriminant_def, h2, h3]
  have heval := congrArg (fun f : ℝ⟦X⟧ ↦ f.evalAt (2 / 7 : ℝ)) hΔ_sq
  have h2X : (PowerSeries.C 2 * PowerSeries.X : ℝ⟦X⟧).OnOpenDisc (1 / 3) :=
    (PowerSeries.onOpenDisc_C 2).mul PowerSeries.onOpenDisc_X
  have h3X2 : (PowerSeries.C 3 * PowerSeries.X ^ 2 : ℝ⟦X⟧).OnOpenDisc (1 / 3) :=
    (PowerSeries.onOpenDisc_C 3).mul (PowerSeries.onOpenDisc_X.pow 2)
  rw [evalAt_pow_onOpenDisc onOpenDisc_posSqrt_motzkinDiscriminant 2 hb,
    evalAt_sub_onOpenDisc (PowerSeries.onOpenDisc_one.sub h2X) h3X2 hb,
    evalAt_sub_onOpenDisc PowerSeries.onOpenDisc_one h2X hb,
    (PowerSeries.onOpenDisc_C 2).evalAt_mul PowerSeries.onOpenDisc_X hb,
    (PowerSeries.onOpenDisc_C 3).evalAt_mul (PowerSeries.onOpenDisc_X.pow 2) hb,
    PowerSeries.evalAt_one, PowerSeries.evalAt_C, PowerSeries.evalAt_C,
    PowerSeries.evalAt_X, evalAt_X_pow] at heval
  norm_num at heval
  have hsq : ((PowerSeries.posSqrt (PowerSeries.motzkinDiscriminant ℝ)).evalAt (2 / 7 : ℝ)) ^ 2 =
      (3 / 7 : ℝ) ^ 2 := by
    linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
  · exact hpos
  · have hM7 : (PowerSeries.motzkinSeries ℝ).evalAt (2 / 7 : ℝ) = 7 := by
      linarith [evalAt_motzkin_two_sevenths_rel]
    have hsumM : HasSum (fun n : ℕ ↦ (Nat.motzkin n : ℝ) * (2 / 7 : ℝ) ^ n) 7 := by
      simpa [hM7, PowerSeries.coeff_motzkinSeries] using onOpenDisc_motzkinSeries.hasSum_evalAt hb
    have hsumG : HasSum (fun n : ℕ ↦ (6 / 7 : ℝ) ^ n) 7 := by
      have hgeo := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 6 / 7)
        (by norm_num : (6 / 7 : ℝ) < 1)
      norm_num at hgeo
      exact hgeo
    have hle : ∀ n : ℕ, (Nat.motzkin n : ℝ) * (2 / 7 : ℝ) ^ n ≤ (6 / 7 : ℝ) ^ n := by
      intro n
      have hm : (Nat.motzkin n : ℝ) ≤ (3 : ℝ) ^ n := by exact_mod_cast Nat.motzkin_le_three_pow n
      calc
        (Nat.motzkin n : ℝ) * (2 / 7 : ℝ) ^ n ≤ (3 : ℝ) ^ n * (2 / 7 : ℝ) ^ n := by gcongr
        _ = (6 / 7 : ℝ) ^ n := by rw [← mul_pow]; norm_num
    have hlt1 : (Nat.motzkin 1 : ℝ) * (2 / 7 : ℝ) ^ 1 < (6 / 7 : ℝ) ^ 1 := by
      rw [Nat.motzkin_one]
      norm_num
    have hlt := hasSum_lt hle hlt1 hsumM hsumG
    linarith

/-- At `z = 2 / 7`, the real Motzkin generating series evaluates to `7 / 4`. -/
theorem evalAt_two_sevenths_motzkinSeries :
    (PowerSeries.motzkinSeries ℝ).evalAt (2 / 7 : ℝ) = 7 / 4 := by
  linarith [evalAt_motzkin_two_sevenths_rel, evalAt_two_sevenths_posSqrt_motzkinDiscriminant]

end MotzkinOpenDisc

section OpenDiscDivision

/-- Linear-factor division in `OnOpenDisc R₀`: if `H` lies on the open disc of radius `R₀` and
`0 < ρ < R₀`, then `H - C (H.evalAt ρ) = (1 - C ρ⁻¹ * X) * Q` for a series `Q` on the same
open disc `R₀`. -/
theorem exists_onOpenDisc_sub_evalAt_div {H : ℝ⟦X⟧} {R₀ ρ : ℝ}
    (hH : H.OnOpenDisc R₀) (hρ0 : 0 < ρ) (hρR : ρ < R₀) :
    ∃ Q : ℝ⟦X⟧, Q.OnOpenDisc R₀ ∧
      H - PowerSeries.C (H.evalAt ρ) = (1 - PowerSeries.C ρ⁻¹ * PowerSeries.X) * Q := by
  have hρ_norm : ‖ρ‖ < R₀ := by rwa [Real.norm_of_nonneg hρ0.le]
  have hsumH : Summable fun m : ℕ ↦ PowerSeries.coeff m H * ρ ^ m :=
    hH.summable_coeff_mul_pow hρ_norm
  have hsum_q : ∀ n : ℕ, Summable fun j : ℕ ↦ PowerSeries.coeff (n + 1 + j) H * ρ ^ (j + 1) := by
    intro n
    have hshift : Summable fun j : ℕ ↦ PowerSeries.coeff (j + (n + 1)) H * ρ ^ (j + (n + 1)) :=
      (summable_nat_add_iff (n + 1)).mpr hsumH
    refine (hshift.mul_right ((ρ ^ n)⁻¹)).congr fun j ↦ ?_
    have hidx : j + (n + 1) = n + 1 + j := by omega
    have hpow_idx : n + 1 + j = (j + 1) + n := by omega
    have hpow : ρ ^ n ≠ 0 := pow_ne_zero n hρ0.ne'
    rw [hidx, hpow_idx, pow_add, mul_assoc, mul_assoc, mul_inv_cancel₀ hpow, mul_one]
  let q : ℕ → ℝ := fun n ↦ -∑' j : ℕ, PowerSeries.coeff (n + 1 + j) H * ρ ^ (j + 1)
  let Q : ℝ⟦X⟧ := PowerSeries.mk q
  have hq0 : q 0 = PowerSeries.coeff 0 H - H.evalAt ρ := by
    have hev : HasSum (fun m : ℕ ↦ PowerSeries.coeff m H * ρ ^ m) (H.evalAt ρ) := by
      simpa only [smul_eq_mul] using hH.hasSum_evalAt hρ_norm
    have hsplit : H.evalAt ρ =
        PowerSeries.coeff 0 H * ρ ^ 0 + ∑' j : ℕ, PowerSeries.coeff (j + 1) H * ρ ^ (j + 1) := by
      rw [← hev.tsum_eq, hsumH.tsum_eq_zero_add]
    have hsum1 :
        ∑' j : ℕ, PowerSeries.coeff (0 + 1 + j) H * ρ ^ (j + 1) =
          ∑' j : ℕ, PowerSeries.coeff (j + 1) H * ρ ^ (j + 1) := by
      refine tsum_congr fun j ↦ ?_
      rw [zero_add, add_comm 1 j]
    dsimp [q]
    rw [hsum1]
    rw [pow_zero, mul_one] at hsplit
    linarith
  have hq_succ : ∀ n : ℕ, q (n + 1) - ρ⁻¹ * q n = PowerSeries.coeff (n + 1) H := by
    intro n
    have hsplit := (hsum_q n).tsum_eq_zero_add
    have htail :
        (∑' j : ℕ, PowerSeries.coeff (n + 1 + (j + 1)) H * ρ ^ (j + 1 + 1)) =
          ρ * ∑' j : ℕ, PowerSeries.coeff (n + 1 + 1 + j) H * ρ ^ (j + 1) := by
      calc
        (∑' j : ℕ, PowerSeries.coeff (n + 1 + (j + 1)) H * ρ ^ (j + 1 + 1))
          = ∑' j : ℕ, ρ * (PowerSeries.coeff (n + 1 + 1 + j) H * ρ ^ (j + 1)) := by
            refine tsum_congr fun j ↦ ?_
            rw [show n + 1 + (j + 1) = n + 1 + 1 + j by omega, pow_succ']
            ring
        _ = ρ * ∑' j : ℕ, PowerSeries.coeff (n + 1 + 1 + j) H * ρ ^ (j + 1) := tsum_mul_left
    have hq_rel : q n = -(PowerSeries.coeff (n + 1) H * ρ) + ρ * q (n + 1) := by
      dsimp [q]
      rw [hsplit, zero_add, pow_one, add_zero, htail]
      ring
    have hρ_ne : ρ ≠ 0 := hρ0.ne'
    calc
      q (n + 1) - ρ⁻¹ * q n
        = q (n + 1) - ρ⁻¹ * (-(PowerSeries.coeff (n + 1) H * ρ) + ρ * q (n + 1)) := by
          rw [hq_rel]
      _ = PowerSeries.coeff (n + 1) H := by field_simp; ring
  have hQ_eq : H - PowerSeries.C (H.evalAt ρ) = (1 - PowerSeries.C ρ⁻¹ * PowerSeries.X) * Q := by
    ext n
    rcases n with _ | n
    · simp [Q, hq0, sub_mul, one_mul]
    · simp only [map_sub, PowerSeries.coeff_C, Nat.add_one_ne_zero, ↓reduceIte, sub_zero,
        sub_mul, one_mul, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
        Q, PowerSeries.coeff_mk]
      exact (hq_succ n).symm
  have hQ_disc : Q.OnOpenDisc R₀ := by
    rw [PowerSeries.onOpenDisc_iff]
    intro r hr0 hrR
    rw [PowerSeries.isRestricted_iff']
    let s : ℝ := max ((r + R₀) / 2) ((ρ + R₀) / 2)
    have hrs : r < s := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hρs : ρ < s := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hs0 : 0 < s := hr0.trans hrs
    have hsR : s < R₀ := max_lt (by linarith) (by linarith)
    have hs_rest : H.IsRestricted s := (PowerSeries.onOpenDisc_iff.mp hH) s hs0 hsR
    obtain ⟨B, hB⟩ := ((PowerSeries.isRestricted_iff' s H).mp hs_rest).bddAbove_range
    have hB_le : ∀ m : ℕ, ‖PowerSeries.coeff m H‖ * s ^ m ≤ B := fun m ↦ hB ⟨m, rfl⟩
    have hqs : (ρ / s) < 1 := (div_lt_one hs0).mpr hρs
    have hq_nonneg : 0 ≤ ρ / s := by positivity
    have hnorm_q : ∀ n : ℕ, ‖q n‖ ≤ (B * ρ / s ^ (n + 1)) * (1 - ρ / s)⁻¹ := by
      intro n
      have hterm : ∀ j : ℕ, ‖PowerSeries.coeff (n + 1 + j) H * ρ ^ (j + 1)‖ ≤
          (B * ρ / s ^ (n + 1)) * (ρ / s) ^ j := by
        intro j
        have hs_pow : 0 < s ^ (n + 1 + j) := pow_pos hs0 _
        have hcoeff_le : ‖PowerSeries.coeff (n + 1 + j) H‖ ≤ B / s ^ (n + 1 + j) :=
          (le_div_iff₀ hs_pow).mpr (hB_le (n + 1 + j))
        rw [norm_mul, Real.norm_of_nonneg (pow_nonneg hρ0.le _)]
        calc
          ‖PowerSeries.coeff (n + 1 + j) H‖ * ρ ^ (j + 1)
            ≤ (B / s ^ (n + 1 + j)) * ρ ^ (j + 1) := by gcongr
          _ = (B * ρ / s ^ (n + 1)) * (ρ / s) ^ j := by
            rw [pow_add, pow_succ ρ j, div_pow]
            field_simp
      have hhas : HasSum (fun j : ℕ ↦ (B * ρ / s ^ (n + 1)) * (ρ / s) ^ j)
          ((B * ρ / s ^ (n + 1)) * (1 - ρ / s)⁻¹) :=
        (hasSum_geometric_of_lt_one hq_nonneg hqs).mul_left _
      simpa only [q, Real.norm_eq_abs, abs_neg] using tsum_of_norm_bounded hhas hterm
    have hlim : Tendsto (fun n : ℕ ↦ (B * ρ / s * (1 - ρ / s)⁻¹) * (r / s) ^ n)
        atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ((div_lt_one hs0).mpr hrs)).const_mul
          (B * ρ / s * (1 - ρ / s)⁻¹)
    refine squeeze_zero (fun n ↦ by positivity) (fun n ↦ ?_) hlim
    rw [PowerSeries.coeff_mk]
    calc
      ‖q n‖ * r ^ n ≤ ((B * ρ / s ^ (n + 1)) * (1 - ρ / s)⁻¹) * r ^ n := by gcongr; exact hnorm_q n
      _ = (B * ρ / s * (1 - ρ / s)⁻¹) * (r / s) ^ n := by
        rw [pow_succ', div_pow]
        field_simp
  exact ⟨Q, hQ_disc, hQ_eq⟩

/-- Linear-factor division when `H.evalAt ρ = 0`: `H = (1 - C ρ⁻¹ * X) * Q` for a series `Q` on
the same open disc `R₀`. -/
theorem exists_onOpenDisc_div_of_evalAt_eq_zero {H : ℝ⟦X⟧} {R₀ ρ : ℝ}
    (hH : H.OnOpenDisc R₀) (hρ0 : 0 < ρ) (hρR : ρ < R₀) (hzero : H.evalAt ρ = 0) :
    ∃ Q : ℝ⟦X⟧, Q.OnOpenDisc R₀ ∧ H = (1 - PowerSeries.C ρ⁻¹ * PowerSeries.X) * Q := by
  obtain ⟨Q, hQ, hdiv⟩ := exists_onOpenDisc_sub_evalAt_div hH hρ0 hρR
  rw [hzero, map_zero, sub_zero] at hdiv
  exact ⟨Q, hQ, hdiv⟩

/-- Shift division by `X ^ m` in `OnOpenDisc R₀`: if `H` lies on the open disc of radius `R₀`
and its first `m` coefficients vanish, then `H = X ^ m * G` where `G` lies on `OnOpenDisc R₀`
and `coeff n G = coeff (n + m) H`. -/
theorem exists_onOpenDisc_X_pow_mul_eq {H : ℝ⟦X⟧} {R₀ : ℝ} {m : ℕ}
    (hH : H.OnOpenDisc R₀) (hzero : ∀ k < m, PowerSeries.coeff k H = 0) :
    ∃ G : ℝ⟦X⟧, G.OnOpenDisc R₀ ∧ PowerSeries.X ^ m * G = H ∧
      ∀ n : ℕ, PowerSeries.coeff n G = PowerSeries.coeff (n + m) H := by
  let G : ℝ⟦X⟧ := PowerSeries.mk fun n ↦ PowerSeries.coeff (n + m) H
  refine ⟨G, ?_, ?_, fun n ↦ PowerSeries.coeff_mk n _⟩
  · rw [PowerSeries.onOpenDisc_iff]
    intro r hr0 hrR
    rw [PowerSeries.isRestricted_iff']
    have hlimH : Tendsto (fun k : ℕ ↦ ‖PowerSeries.coeff k H‖ * r ^ k) atTop (𝓝 0) :=
      (PowerSeries.isRestricted_iff' r H).mp ((PowerSeries.onOpenDisc_iff.mp hH) r hr0 hrR)
    have hshift : Tendsto (fun n : ℕ ↦ ‖PowerSeries.coeff (n + m) H‖ * r ^ (n + m))
        atTop (𝓝 0) :=
      hlimH.comp (tendsto_add_atTop_nat m)
    have hscaled : Tendsto
        (fun n : ℕ ↦ (‖PowerSeries.coeff (n + m) H‖ * r ^ (n + m)) * (r ^ m)⁻¹) atTop (𝓝 0) := by
      simpa only [zero_mul] using hshift.mul_const (r ^ m)⁻¹
    refine hscaled.congr' (Eventually.of_forall fun n ↦ ?_)
    have hrpow : r ^ m ≠ 0 := pow_ne_zero m hr0.ne'
    dsimp only [G]
    rw [PowerSeries.coeff_mk, pow_add, mul_assoc, mul_assoc, mul_inv_cancel₀ hrpow, mul_one]
  · ext k
    rw [PowerSeries.coeff_X_pow_mul']
    split_ifs with hk
    · rw [PowerSeries.coeff_mk, Nat.sub_add_cancel hk]
    · exact (hzero k (lt_of_not_ge hk)).symm

/-- Relation between evaluations under `X ^ m * G = H`: `ρ ^ m * G.evalAt ρ = H.evalAt ρ`. -/
theorem evalAt_of_X_pow_mul_eq {H G : ℝ⟦X⟧} {R₀ ρ : ℝ} {m : ℕ}
    (hG : G.OnOpenDisc R₀) (hmul : PowerSeries.X ^ m * G = H) (hρ : |ρ| < R₀) :
    ρ ^ m * G.evalAt ρ = H.evalAt ρ := by
  have hρ_norm : ‖ρ‖ < R₀ := by simpa only [Real.norm_eq_abs] using hρ
  rw [← hmul, (PowerSeries.onOpenDisc_X.pow m).evalAt_mul hG hρ_norm, evalAt_X_pow]

/-- Cancellation of `X ^ m` in formal power series over a commutative semiring. -/
theorem eq_of_X_pow_mul_eq {R : Type*} [CommSemiring R] {F G : R⟦X⟧} {m : ℕ}
    (h : PowerSeries.X ^ m * F = PowerSeries.X ^ m * G) : F = G := by
  ext n
  simpa [PowerSeries.coeff_X_pow_mul] using congrArg (PowerSeries.coeff (n + m)) h

end OpenDiscDivision

section PolarSingularityTransfer

private noncomputable def linearInvSeries (ρ : ℝ) : ℝ⟦X⟧ :=
  PowerSeries.mk fun n ↦ (ρ⁻¹) ^ n

private theorem one_sub_mul_linearInvSeries (ρ : ℝ) :
    (1 - PowerSeries.C ρ⁻¹ * PowerSeries.X) * linearInvSeries ρ = 1 := by
  ext n
  rcases n with _ | n
  · simp [linearInvSeries]
  · simp [linearInvSeries, sub_mul, one_mul, mul_assoc, pow_succ']; ring

private theorem coeff_linearInvSeries_sq (ρ : ℝ) (n : ℕ) :
    PowerSeries.coeff n (linearInvSeries ρ ^ 2) = ((n + 1 : ℕ) : ℝ) * (ρ ^ n)⁻¹ := by
  rw [sq, PowerSeries.coeff_mul]
  have hterm : ∀ p ∈ Finset.antidiagonal n,
      PowerSeries.coeff p.1 (linearInvSeries ρ) * PowerSeries.coeff p.2 (linearInvSeries ρ) =
        (ρ ^ n)⁻¹ := by
    intro p hp
    have hp_sum : p.1 + p.2 = n := Finset.mem_antidiagonal.mp hp
    simp only [linearInvSeries, PowerSeries.coeff_mk]
    rw [← pow_add, hp_sum, inv_pow]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul]

private theorem coeff_simple_pole_decomp {F H : ℝ⟦X⟧} {R₀ ρ : ℝ}
    (hH : H.OnOpenDisc R₀) (hρ0 : 0 < ρ) (hρR : ρ < R₀)
    (hF : (1 - PowerSeries.C ρ⁻¹ * PowerSeries.X) * F = H) :
    ∃ Q : ℝ⟦X⟧, Q.OnOpenDisc R₀ ∧
      ∀ n : ℕ, PowerSeries.coeff n F = H.evalAt ρ * (ρ ^ n)⁻¹ + PowerSeries.coeff n Q := by
  obtain ⟨Q, hQ, hdiv⟩ := exists_onOpenDisc_sub_evalAt_div hH hρ0 hρR
  have hL : H = PowerSeries.C (H.evalAt ρ) + (1 - PowerSeries.C ρ⁻¹ * PowerSeries.X) * Q := by
    rw [add_comm, ← hdiv, sub_add_cancel]
  have hF_eq : F = PowerSeries.C (H.evalAt ρ) * linearInvSeries ρ + Q := by
    calc
      F = (linearInvSeries ρ * (1 - PowerSeries.C ρ⁻¹ * PowerSeries.X)) * F := by
        rw [mul_comm (linearInvSeries ρ), one_sub_mul_linearInvSeries, one_mul]
      _ = linearInvSeries ρ * H := by rw [mul_assoc, hF]
      _ = linearInvSeries ρ *
            (PowerSeries.C (H.evalAt ρ) + (1 - PowerSeries.C ρ⁻¹ * PowerSeries.X) * Q) :=
          congrArg (linearInvSeries ρ * ·) hL
      _ = PowerSeries.C (H.evalAt ρ) * linearInvSeries ρ +
            ((1 - PowerSeries.C ρ⁻¹ * PowerSeries.X) * linearInvSeries ρ) * Q := by ring
      _ = PowerSeries.C (H.evalAt ρ) * linearInvSeries ρ + Q := by
          rw [one_sub_mul_linearInvSeries, one_mul]
  refine ⟨Q, hQ, fun n ↦ ?_⟩
  rw [hF_eq, map_add, PowerSeries.coeff_C_mul]
  simp [linearInvSeries, inv_pow]

private theorem coeff_double_pole_decomp {G H : ℝ⟦X⟧} {R₀ ρ : ℝ}
    (hH : H.OnOpenDisc R₀) (hρ0 : 0 < ρ) (hρR : ρ < R₀)
    (hG : (1 - PowerSeries.C ρ⁻¹ * PowerSeries.X) ^ 2 * G = H) :
    ∃ (c₁ : ℝ) (Q₂ : ℝ⟦X⟧), Q₂.OnOpenDisc R₀ ∧
      ∀ n : ℕ, PowerSeries.coeff n G =
        H.evalAt ρ * ((n + 1 : ℕ) : ℝ) * (ρ ^ n)⁻¹ + c₁ * (ρ ^ n)⁻¹ + PowerSeries.coeff n Q₂ := by
  obtain ⟨Q₁, hQ₁, hdiv₁⟩ := exists_onOpenDisc_sub_evalAt_div hH hρ0 hρR
  obtain ⟨Q₂, hQ₂, hdiv₂⟩ := exists_onOpenDisc_sub_evalAt_div hQ₁ hρ0 hρR
  let L : ℝ⟦X⟧ := 1 - PowerSeries.C ρ⁻¹ * PowerSeries.X
  have hL_inv : L * linearInvSeries ρ = 1 := one_sub_mul_linearInvSeries ρ
  have h1 : H = PowerSeries.C (H.evalAt ρ) + L * Q₁ := by
    dsimp [L]; rw [add_comm, ← hdiv₁, sub_add_cancel]
  have h2 : Q₁ = PowerSeries.C (Q₁.evalAt ρ) + L * Q₂ := by
    dsimp [L]; rw [add_comm, ← hdiv₂, sub_add_cancel]
  have hH_eq : H = PowerSeries.C (H.evalAt ρ) + L * PowerSeries.C (Q₁.evalAt ρ) + L ^ 2 * Q₂ := by
    calc
      H = PowerSeries.C (H.evalAt ρ) + L * Q₁ := h1
      _ = PowerSeries.C (H.evalAt ρ) + L * (PowerSeries.C (Q₁.evalAt ρ) + L * Q₂) :=
          congrArg (PowerSeries.C (H.evalAt ρ) + L * ·) h2
      _ = PowerSeries.C (H.evalAt ρ) + L * PowerSeries.C (Q₁.evalAt ρ) + L ^ 2 * Q₂ := by ring
  have hG_eq : G = PowerSeries.C (H.evalAt ρ) * linearInvSeries ρ ^ 2 +
      PowerSeries.C (Q₁.evalAt ρ) * linearInvSeries ρ + Q₂ := by
    calc
      G = (linearInvSeries ρ ^ 2 * L ^ 2) * G := by
        rw [← mul_pow, mul_comm (linearInvSeries ρ), hL_inv, one_pow, one_mul]
      _ = linearInvSeries ρ ^ 2 * H := by rw [mul_assoc]; exact congrArg _ hG
      _ = linearInvSeries ρ ^ 2 *
            (PowerSeries.C (H.evalAt ρ) + L * PowerSeries.C (Q₁.evalAt ρ) + L ^ 2 * Q₂) :=
          congrArg (linearInvSeries ρ ^ 2 * ·) hH_eq
      _ = PowerSeries.C (H.evalAt ρ) * linearInvSeries ρ ^ 2 +
            PowerSeries.C (Q₁.evalAt ρ) * ((L * linearInvSeries ρ) * linearInvSeries ρ) +
            (L * linearInvSeries ρ) ^ 2 * Q₂ := by ring
      _ = PowerSeries.C (H.evalAt ρ) * linearInvSeries ρ ^ 2 +
            PowerSeries.C (Q₁.evalAt ρ) * linearInvSeries ρ + Q₂ := by
          rw [hL_inv, one_mul, one_pow, one_mul]
  refine ⟨Q₁.evalAt ρ, Q₂, hQ₂, fun n ↦ ?_⟩
  rw [hG_eq, map_add, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
    coeff_linearInvSeries_sq]
  simp only [linearInvSeries, PowerSeries.coeff_mk, inv_pow, mul_assoc]

/-- Normalized simple-pole coefficient limit: if `(1 - C ρ⁻¹ * X) * F = H` with `H.OnOpenDisc R₀`
and `0 < ρ < R₀`, then `coeff n F / (ρ ^ n)⁻¹ → H.evalAt ρ`. -/
theorem tendsto_coeff_div_inv_pow_simple_pole {F H : ℝ⟦X⟧} {R₀ ρ : ℝ}
    (hH : H.OnOpenDisc R₀) (hρ0 : 0 < ρ) (hρR : ρ < R₀)
    (hF : (1 - PowerSeries.C ρ⁻¹ * PowerSeries.X) * F = H) :
    Filter.Tendsto (fun n : ℕ ↦ PowerSeries.coeff n F / (ρ ^ n)⁻¹)
      Filter.atTop (nhds (H.evalAt ρ)) := by
  obtain ⟨Q, hQ, hcoeff⟩ := coeff_simple_pole_decomp hH hρ0 hρR hF
  have hρ_norm : ‖ρ‖ < R₀ := by rwa [Real.norm_of_nonneg hρ0.le]
  have ho := PowerSeries.isLittleO_coeff_rpow_mul_inv_pow hρ0.ne' hQ hρ_norm (0 : ℝ)
  have hQ_lim : Tendsto (fun n : ℕ ↦ PowerSeries.coeff n Q / (ρ ^ n)⁻¹) atTop (𝓝 0) := by
    refine ho.tendsto_div_nhds_zero.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    simp [Real.rpow_zero]
  have hsum : Tendsto (fun n : ℕ ↦ H.evalAt ρ + PowerSeries.coeff n Q / (ρ ^ n)⁻¹)
      atTop (𝓝 (H.evalAt ρ)) := by
    simpa only [add_zero] using tendsto_const_nhds.add hQ_lim
  refine hsum.congr' (Eventually.of_forall fun n ↦ ?_)
  have hinv_ne : (ρ ^ n)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero n hρ0.ne')
  dsimp only
  rw [hcoeff n, add_div, mul_div_cancel_right₀ _ hinv_ne]

/-- **Simple-pole singularity transfer:** if `H.OnOpenDisc R₀`, `0 < ρ < R₀`, `H.evalAt ρ ≠ 0`,
and `(1 - C ρ⁻¹ * X) * F = H`, then `coeff n F ~ H.evalAt ρ * (ρ ^ n)⁻¹`. -/
theorem isEquivalent_coeff_simple_pole {F H : ℝ⟦X⟧} {R₀ ρ : ℝ}
    (hH : H.OnOpenDisc R₀) (hρ0 : 0 < ρ) (hρR : ρ < R₀) (hHρ : H.evalAt ρ ≠ 0)
    (hF : (1 - PowerSeries.C ρ⁻¹ * PowerSeries.X) * F = H) :
    (fun n : ℕ ↦ PowerSeries.coeff n F) ~[Filter.atTop]
      (fun n : ℕ ↦ H.evalAt ρ * (ρ ^ n)⁻¹) := by
  obtain ⟨Q, hQ, hcoeff⟩ := coeff_simple_pole_decomp hH hρ0 hρR hF
  have hρ_norm : ‖ρ‖ < R₀ := by rwa [Real.norm_of_nonneg hρ0.le]
  have ha : ∀ n : ℕ, PowerSeries.coeff n F =
      H.evalAt ρ * ((n + 0).choose 0 : ℝ) * (ρ ^ n)⁻¹ + PowerSeries.coeff n Q := by
    intro n
    simpa only [Nat.add_zero, Nat.choose_zero_right, Nat.cast_one, mul_one] using hcoeff n
  have heq := PowerSeries.isEquivalent_of_eq_choose_mul_inv_pow_add_coeff_real
    0 hHρ hρ0.ne' hQ hρ_norm ha
  refine heq.congr_right (Eventually.of_forall fun n ↦ ?_)
  simp

/-- Normalized double-pole coefficient limit (valid even when `H.evalAt ρ = 0`): if
`(1 - C ρ⁻¹ * X) ^ 2 * G = H` with `H.OnOpenDisc R₀` and `0 < ρ < R₀`, then
`coeff n G / (n * (ρ ^ n)⁻¹) → H.evalAt ρ`. -/
theorem tendsto_coeff_div_mul_inv_pow_double_pole {G H : ℝ⟦X⟧} {R₀ ρ : ℝ}
    (hH : H.OnOpenDisc R₀) (hρ0 : 0 < ρ) (hρR : ρ < R₀)
    (hG : (1 - PowerSeries.C ρ⁻¹ * PowerSeries.X) ^ 2 * G = H) :
    Filter.Tendsto (fun n : ℕ ↦ PowerSeries.coeff n G / ((n : ℝ) * (ρ ^ n)⁻¹))
      Filter.atTop (nhds (H.evalAt ρ)) := by
  obtain ⟨c₁, Q₂, hQ₂, hcoeff⟩ := coeff_double_pole_decomp hH hρ0 hρR hG
  have hρ_norm : ‖ρ‖ < R₀ := by rwa [Real.norm_of_nonneg hρ0.le]
  have ho := PowerSeries.isLittleO_coeff_rpow_mul_inv_pow hρ0.ne' hQ₂ hρ_norm (1 : ℝ)
  have hQ_lim : Tendsto (fun n : ℕ ↦ PowerSeries.coeff n Q₂ / ((n : ℝ) * (ρ ^ n)⁻¹))
      atTop (𝓝 0) := by
    refine ho.tendsto_div_nhds_zero.congr' (Eventually.of_forall fun n ↦ ?_)
    simp [Real.rpow_one]
  have h1_lim : Tendsto (fun n : ℕ ↦ H.evalAt ρ * (((n : ℝ) + 1) / (n : ℝ)))
      atTop (𝓝 (H.evalAt ρ)) := by
    have hnat : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 1) := by
      have hdiv : Tendsto (fun n : ℕ ↦ 1 + (1 : ℝ) / (n : ℝ)) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      rw [add_zero] at hdiv
      refine hdiv.congr' ?_
      filter_upwards [eventually_ne_atTop 0] with n hn
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      field_simp
    simpa only [mul_one] using tendsto_const_nhds.mul hnat
  have h2_lim : Tendsto (fun n : ℕ ↦ c₁ / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hsum : Tendsto (fun n : ℕ ↦
      H.evalAt ρ * (((n : ℝ) + 1) / (n : ℝ)) + c₁ / (n : ℝ) +
        PowerSeries.coeff n Q₂ / ((n : ℝ) * (ρ ^ n)⁻¹))
      atTop (𝓝 (H.evalAt ρ)) := by
    simpa only [add_zero] using (h1_lim.add h2_lim).add hQ_lim
  refine hsum.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hinv_ne : (ρ ^ n)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero n hρ0.ne')
  rw [hcoeff n, Nat.cast_add, Nat.cast_one]
  field_simp

/-- **Double-pole singularity transfer:** if `H.OnOpenDisc R₀`, `0 < ρ < R₀`, `H.evalAt ρ ≠ 0`,
and `(1 - C ρ⁻¹ * X) ^ 2 * G = H`, then `coeff n G ~ H.evalAt ρ * n * (ρ ^ n)⁻¹`. -/
theorem isEquivalent_coeff_double_pole {G H : ℝ⟦X⟧} {R₀ ρ : ℝ}
    (hH : H.OnOpenDisc R₀) (hρ0 : 0 < ρ) (hρR : ρ < R₀) (hHρ : H.evalAt ρ ≠ 0)
    (hG : (1 - PowerSeries.C ρ⁻¹ * PowerSeries.X) ^ 2 * G = H) :
    (fun n : ℕ ↦ PowerSeries.coeff n G) ~[Filter.atTop]
      (fun n : ℕ ↦ H.evalAt ρ * (n : ℝ) * (ρ ^ n)⁻¹) := by
  obtain ⟨c₁, Q₂, hQ₂, hcoeff⟩ := coeff_double_pole_decomp hH hρ0 hρR hG
  have hρ_norm : ‖ρ‖ < R₀ := by rwa [Real.norm_of_nonneg hρ0.le]
  let a₀ : ℕ → ℝ := fun n ↦
    H.evalAt ρ * ((n + 1).choose 1 : ℝ) * (ρ ^ n)⁻¹ + PowerSeries.coeff n Q₂
  have ha₀ : a₀ ~[atTop] (fun n : ℕ ↦ H.evalAt ρ * (n : ℝ) * (ρ ^ n)⁻¹) := by
    have heq := PowerSeries.isEquivalent_of_eq_choose_mul_inv_pow_add_coeff_real
      1 hHρ hρ0.ne' hQ₂ hρ_norm (fun _ ↦ rfl)
    refine heq.congr_right (Eventually.of_forall fun n ↦ ?_)
    simp
  have ho : (fun n : ℕ ↦ c₁ * (ρ ^ n)⁻¹) =o[atTop]
      (fun n : ℕ ↦ H.evalAt ρ * (n : ℝ) * (ρ ^ n)⁻¹) := by
    rw [isLittleO_iff_tendsto']
    · have hlim : Tendsto (fun n : ℕ ↦ (c₁ / H.evalAt ρ) / (n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      refine hlim.congr' ?_
      filter_upwards [eventually_ne_atTop 0] with n hn
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      have hinv_ne : (ρ ^ n)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero n hρ0.ne')
      field_simp
    · filter_upwards [eventually_ne_atTop 0] with n hn h0
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      have hinv_ne : (ρ ^ n)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero n hρ0.ne')
      exact absurd h0 (mul_ne_zero (mul_ne_zero hHρ hn_ne) hinv_ne)
  refine (ha₀.add_isLittleO ho).congr_left (Eventually.of_forall fun n ↦ ?_)
  dsimp [a₀]
  rw [hcoeff n, Nat.choose_one_right]
  ring

/-- **Ratio limit for a double pole over a simple pole:** given
`(1 - C ρ⁻¹ * X) * F = H₁` and `(1 - C ρ⁻¹ * X) ^ 2 * G = H₂` with `H₁, H₂` analytic on `R₀`,
`0 < ρ < R₀`, and `H₁.evalAt ρ ≠ 0`, the normalized ratio `(coeff n G / coeff n F) / n` converges
to `H₂.evalAt ρ / H₁.evalAt ρ` (whether `H₂.evalAt ρ` is zero or nonzero). -/
theorem tendsto_coeff_div_coeff_div_nat_double_simple_pole
    {F G H₁ H₂ : ℝ⟦X⟧} {R₀ ρ : ℝ}
    (hH₁ : H₁.OnOpenDisc R₀) (hH₂ : H₂.OnOpenDisc R₀)
    (hρ0 : 0 < ρ) (hρR : ρ < R₀) (hH₁ρ : H₁.evalAt ρ ≠ 0)
    (hF : (1 - PowerSeries.C ρ⁻¹ * PowerSeries.X) * F = H₁)
    (hG : (1 - PowerSeries.C ρ⁻¹ * PowerSeries.X) ^ 2 * G = H₂) :
    Filter.Tendsto
      (fun n : ℕ ↦ (PowerSeries.coeff n G / PowerSeries.coeff n F) / (n : ℝ))
      Filter.atTop (nhds (H₂.evalAt ρ / H₁.evalAt ρ)) := by
  have h1 := tendsto_coeff_div_inv_pow_simple_pole hH₁ hρ0 hρR hF
  have h2 := tendsto_coeff_div_mul_inv_pow_double_pole hH₂ hρ0 hρR hG
  refine (h2.div h1 hH₁ρ).congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hinv_ne : (ρ ^ n)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero n hρ0.ne')
  by_cases hFn : PowerSeries.coeff n F = 0
  · simp [hFn]
  · simp only [Pi.div_apply]
    field_simp

/-- Shifted ratio limit `(coeff (n + k) G / coeff (n + k) F) / (n + k) → H₂(ρ) / H₁(ρ)` for a
double pole over a simple pole. -/
theorem tendsto_coeff_add_div_coeff_add_div_nat_double_simple_pole
    {F G H₁ H₂ : ℝ⟦X⟧} {R₀ ρ : ℝ} (k : ℕ)
    (hH₁ : H₁.OnOpenDisc R₀) (hH₂ : H₂.OnOpenDisc R₀)
    (hρ0 : 0 < ρ) (hρR : ρ < R₀) (hH₁ρ : H₁.evalAt ρ ≠ 0)
    (hF : (1 - PowerSeries.C ρ⁻¹ * PowerSeries.X) * F = H₁)
    (hG : (1 - PowerSeries.C ρ⁻¹ * PowerSeries.X) ^ 2 * G = H₂) :
    Filter.Tendsto
      (fun n : ℕ ↦
        (PowerSeries.coeff (n + k) G / PowerSeries.coeff (n + k) F) /
          ((n + k : ℕ) : ℝ))
      Filter.atTop (nhds (H₂.evalAt ρ / H₁.evalAt ρ)) :=
  (tendsto_coeff_div_coeff_div_nat_double_simple_pole hH₁ hH₂ hρ0 hρR hH₁ρ hF hG).comp
    (tendsto_add_atTop_nat k)

/-- Index-`(n + 1)` ratio limit `(coeff (n + 1) G / coeff (n + 1) F) / (n + 1) → H₂(ρ) / H₁(ρ)`
for a double pole over a simple pole. -/
theorem tendsto_coeff_succ_div_coeff_succ_div_succ_double_simple_pole
    {F G H₁ H₂ : ℝ⟦X⟧} {R₀ ρ : ℝ}
    (hH₁ : H₁.OnOpenDisc R₀) (hH₂ : H₂.OnOpenDisc R₀)
    (hρ0 : 0 < ρ) (hρR : ρ < R₀) (hH₁ρ : H₁.evalAt ρ ≠ 0)
    (hF : (1 - PowerSeries.C ρ⁻¹ * PowerSeries.X) * F = H₁)
    (hG : (1 - PowerSeries.C ρ⁻¹ * PowerSeries.X) ^ 2 * G = H₂) :
    Filter.Tendsto
      (fun n : ℕ ↦
        (PowerSeries.coeff (n + 1) G / PowerSeries.coeff (n + 1) F) /
          ((n + 1 : ℕ) : ℝ))
      Filter.atTop (nhds (H₂.evalAt ρ / H₁.evalAt ρ)) :=
  tendsto_coeff_add_div_coeff_add_div_nat_double_simple_pole 1 hH₁ hH₂ hρ0 hρR hH₁ρ hF hG

private theorem reduce_X_pow_pole_simple {F H : ℝ⟦X⟧} {R₀ ρ : ℝ} {k : ℕ}
    (hH : H.OnOpenDisc R₀) (hρ0 : 0 < ρ) (hρR : ρ < R₀)
    (hF : (1 - PowerSeries.C ρ⁻¹ * PowerSeries.X) * (PowerSeries.X ^ k * F) = H) :
    ∃ H' : ℝ⟦X⟧, H'.OnOpenDisc R₀ ∧ (1 - PowerSeries.C ρ⁻¹ * PowerSeries.X) * F = H' ∧
      H'.evalAt ρ = H.evalAt ρ / ρ ^ k := by
  have hzero : ∀ j < k, PowerSeries.coeff j H = 0 := by
    intro j hj
    have hmul : PowerSeries.X ^ k * ((1 - PowerSeries.C ρ⁻¹ * PowerSeries.X) * F) = H := by
      calc
        PowerSeries.X ^ k * ((1 - PowerSeries.C ρ⁻¹ * PowerSeries.X) * F)
          = (1 - PowerSeries.C ρ⁻¹ * PowerSeries.X) * (PowerSeries.X ^ k * F) := by ring
        _ = H := hF
    rw [← hmul, PowerSeries.coeff_X_pow_mul', ite_eq_right (not_le_of_gt hj)]
  obtain ⟨H', hH', hXmul, _⟩ := exists_onOpenDisc_X_pow_mul_eq hH hzero
  have heval : ρ ^ k * H'.evalAt ρ = H.evalAt ρ :=
    evalAt_of_X_pow_mul_eq hH' hXmul (by rwa [abs_of_pos hρ0])
  have hF' : (1 - PowerSeries.C ρ⁻¹ * PowerSeries.X) * F = H' := by
    apply eq_of_X_pow_mul_eq (m := k)
    calc
      PowerSeries.X ^ k * ((1 - PowerSeries.C ρ⁻¹ * PowerSeries.X) * F)
        = (1 - PowerSeries.C ρ⁻¹ * PowerSeries.X) * (PowerSeries.X ^ k * F) := by ring
      _ = H := hF
      _ = PowerSeries.X ^ k * H' := hXmul.symm
  refine ⟨H', hH', hF', ?_⟩
  exact eq_div_of_mul_eq (pow_ne_zero k hρ0.ne') (by rw [mul_comm]; exact heval)

private theorem reduce_X_pow_pole_double {G H : ℝ⟦X⟧} {R₀ ρ : ℝ} {k : ℕ}
    (hH : H.OnOpenDisc R₀) (hρ0 : 0 < ρ) (hρR : ρ < R₀)
    (hG : (1 - PowerSeries.C ρ⁻¹ * PowerSeries.X) ^ 2 * (PowerSeries.X ^ k * G) = H) :
    ∃ H' : ℝ⟦X⟧, H'.OnOpenDisc R₀ ∧ (1 - PowerSeries.C ρ⁻¹ * PowerSeries.X) ^ 2 * G = H' ∧
      H'.evalAt ρ = H.evalAt ρ / ρ ^ k := by
  have hzero : ∀ j < k, PowerSeries.coeff j H = 0 := by
    intro j hj
    have hmul : PowerSeries.X ^ k * ((1 - PowerSeries.C ρ⁻¹ * PowerSeries.X) ^ 2 * G) = H := by
      calc
        PowerSeries.X ^ k * ((1 - PowerSeries.C ρ⁻¹ * PowerSeries.X) ^ 2 * G)
          = (1 - PowerSeries.C ρ⁻¹ * PowerSeries.X) ^ 2 * (PowerSeries.X ^ k * G) := by ring
        _ = H := hG
    rw [← hmul, PowerSeries.coeff_X_pow_mul', ite_eq_right (not_le_of_gt hj)]
  obtain ⟨H', hH', hXmul, _⟩ := exists_onOpenDisc_X_pow_mul_eq hH hzero
  have heval : ρ ^ k * H'.evalAt ρ = H.evalAt ρ :=
    evalAt_of_X_pow_mul_eq hH' hXmul (by rwa [abs_of_pos hρ0])
  have hG' : (1 - PowerSeries.C ρ⁻¹ * PowerSeries.X) ^ 2 * G = H' := by
    apply eq_of_X_pow_mul_eq (m := k)
    calc
      PowerSeries.X ^ k * ((1 - PowerSeries.C ρ⁻¹ * PowerSeries.X) ^ 2 * G)
        = (1 - PowerSeries.C ρ⁻¹ * PowerSeries.X) ^ 2 * (PowerSeries.X ^ k * G) := by ring
      _ = H := hG
      _ = PowerSeries.X ^ k * H' := hXmul.symm
  refine ⟨H', hH', hG', ?_⟩
  exact eq_div_of_mul_eq (pow_ne_zero k hρ0.ne') (by rw [mul_comm]; exact heval)

/-- Simple-pole singularity transfer after clearing a factor `X ^ k`: if
`(1 - C ρ⁻¹ * X) * (X ^ k * F) = H` with `H.OnOpenDisc R₀`, `0 < ρ < R₀`, and `H.evalAt ρ ≠ 0`,
then `coeff n F ~ (H.evalAt ρ / ρ ^ k) * (ρ ^ n)⁻¹`. -/
theorem isEquivalent_coeff_simple_pole_of_X_pow_mul {F H : ℝ⟦X⟧} {R₀ ρ : ℝ} (k : ℕ)
    (hH : H.OnOpenDisc R₀) (hρ0 : 0 < ρ) (hρR : ρ < R₀) (hHρ : H.evalAt ρ ≠ 0)
    (hF : (1 - PowerSeries.C ρ⁻¹ * PowerSeries.X) * (PowerSeries.X ^ k * F) = H) :
    (fun n : ℕ ↦ PowerSeries.coeff n F) ~[Filter.atTop]
      (fun n : ℕ ↦ (H.evalAt ρ / ρ ^ k) * (ρ ^ n)⁻¹) := by
  obtain ⟨H', hH', hF', heval⟩ := reduce_X_pow_pole_simple hH hρ0 hρR hF
  have hH'ρ : H'.evalAt ρ ≠ 0 := by rw [heval]; exact div_ne_zero hHρ (pow_ne_zero k hρ0.ne')
  simpa only [heval] using isEquivalent_coeff_simple_pole hH' hρ0 hρR hH'ρ hF'

/-- Double-pole singularity transfer after clearing a factor `X ^ k`: if
`(1 - C ρ⁻¹ * X) ^ 2 * (X ^ k * G) = H` with `H.OnOpenDisc R₀`, `0 < ρ < R₀`, and
`H.evalAt ρ ≠ 0`, then `coeff n G ~ (H.evalAt ρ / ρ ^ k) * n * (ρ ^ n)⁻¹`. -/
theorem isEquivalent_coeff_double_pole_of_X_pow_mul {G H : ℝ⟦X⟧} {R₀ ρ : ℝ} (k : ℕ)
    (hH : H.OnOpenDisc R₀) (hρ0 : 0 < ρ) (hρR : ρ < R₀) (hHρ : H.evalAt ρ ≠ 0)
    (hG : (1 - PowerSeries.C ρ⁻¹ * PowerSeries.X) ^ 2 * (PowerSeries.X ^ k * G) = H) :
    (fun n : ℕ ↦ PowerSeries.coeff n G) ~[Filter.atTop]
      (fun n : ℕ ↦ (H.evalAt ρ / ρ ^ k) * (n : ℝ) * (ρ ^ n)⁻¹) := by
  obtain ⟨H', hH', hG', heval⟩ := reduce_X_pow_pole_double hH hρ0 hρR hG
  have hH'ρ : H'.evalAt ρ ≠ 0 := by rw [heval]; exact div_ne_zero hHρ (pow_ne_zero k hρ0.ne')
  simpa only [heval] using isEquivalent_coeff_double_pole hH' hρ0 hρR hH'ρ hG'

/-- Ratio limit for a double pole over a simple pole after clearing `X ^ k₁` and `X ^ k₂`:
`(coeff n G / coeff n F) / n → (H₂.evalAt ρ / ρ ^ k₂) / (H₁.evalAt ρ / ρ ^ k₁)`. -/
theorem tendsto_coeff_div_coeff_div_nat_double_simple_pole_of_X_pow_mul
    {F G H₁ H₂ : ℝ⟦X⟧} {R₀ ρ : ℝ} (k₁ k₂ : ℕ)
    (hH₁ : H₁.OnOpenDisc R₀) (hH₂ : H₂.OnOpenDisc R₀)
    (hρ0 : 0 < ρ) (hρR : ρ < R₀) (hH₁ρ : H₁.evalAt ρ ≠ 0)
    (hF : (1 - PowerSeries.C ρ⁻¹ * PowerSeries.X) * (PowerSeries.X ^ k₁ * F) = H₁)
    (hG : (1 - PowerSeries.C ρ⁻¹ * PowerSeries.X) ^ 2 * (PowerSeries.X ^ k₂ * G) = H₂) :
    Filter.Tendsto
      (fun n : ℕ ↦ (PowerSeries.coeff n G / PowerSeries.coeff n F) / (n : ℝ))
      Filter.atTop (nhds ((H₂.evalAt ρ / ρ ^ k₂) / (H₁.evalAt ρ / ρ ^ k₁))) := by
  obtain ⟨H₁', hH₁', hF', heval₁⟩ := reduce_X_pow_pole_simple hH₁ hρ0 hρR hF
  obtain ⟨H₂', hH₂', hG', heval₂⟩ := reduce_X_pow_pole_double hH₂ hρ0 hρR hG
  have hH₁'ρ : H₁'.evalAt ρ ≠ 0 := by rw [heval₁]; exact div_ne_zero hH₁ρ (pow_ne_zero k₁ hρ0.ne')
  simpa only [heval₁, heval₂] using
    tendsto_coeff_div_coeff_div_nat_double_simple_pole hH₁' hH₂' hρ0 hρR hH₁'ρ hF' hG'

/-- Shifted ratio limit for a double pole over a simple pole after clearing `X ^ k₁` and `X ^ k₂`:
`(coeff (n + m) G / coeff (n + m) F) / (n + m) → (H₂(ρ) / ρ ^ k₂) / (H₁(ρ) / ρ ^ k₁)`. -/
theorem tendsto_coeff_add_div_coeff_add_div_nat_double_simple_pole_of_X_pow_mul
    {F G H₁ H₂ : ℝ⟦X⟧} {R₀ ρ : ℝ} (k₁ k₂ m : ℕ)
    (hH₁ : H₁.OnOpenDisc R₀) (hH₂ : H₂.OnOpenDisc R₀)
    (hρ0 : 0 < ρ) (hρR : ρ < R₀) (hH₁ρ : H₁.evalAt ρ ≠ 0)
    (hF : (1 - PowerSeries.C ρ⁻¹ * PowerSeries.X) * (PowerSeries.X ^ k₁ * F) = H₁)
    (hG : (1 - PowerSeries.C ρ⁻¹ * PowerSeries.X) ^ 2 * (PowerSeries.X ^ k₂ * G) = H₂) :
    Filter.Tendsto
      (fun n : ℕ ↦
        (PowerSeries.coeff (n + m) G / PowerSeries.coeff (n + m) F) /
          ((n + m : ℕ) : ℝ))
      Filter.atTop (nhds ((H₂.evalAt ρ / ρ ^ k₂) / (H₁.evalAt ρ / ρ ^ k₁))) :=
  (tendsto_coeff_div_coeff_div_nat_double_simple_pole_of_X_pow_mul
    k₁ k₂ hH₁ hH₂ hρ0 hρR hH₁ρ hF hG).comp (tendsto_add_atTop_nat m)

end PolarSingularityTransfer

end Papers.arxiv_2406_16417
