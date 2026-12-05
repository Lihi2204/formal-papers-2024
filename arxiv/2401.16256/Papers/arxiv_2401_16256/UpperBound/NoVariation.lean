module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seth Hardy, "Bounds for Exponential Sums
   With Random Multiplicative Coefficients", arXiv:2401.16256, https://arxiv.org/abs/2401.16256,
   DOI: https://doi.org/10.1093/imrn/rnae234. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_16256.Defs

import PaperLib.NumberTheory.ArithmeticFunction.VaughanWooleyFactor
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Unshifted Conditional Variance Bound — Lemma 2 (`arXiv:2401.16256`)

This module proves Lemma 2 (`\label{l:novariation}`, `main.tex:284-287, 322-362`) of Seth Hardy,
*Bounds for exponential sums with random multiplicative coefficients* (`arXiv:2401.16256`),
bounding $\max_{1 \le q \le \lfloor 4\pi\sqrt{N}\rfloor} \mathrm{noVariationSum}(f, N, q)$ by
$C (\log N)^{3/2 + \varepsilon}$ with probability tending to $1$ as $N \to \infty$. Following
Section 3.1 (`main.tex:322-362`), we split into diagonal and dyadically grouped off-diagonal parts,
telescope the $r$-weights, bound Ramanujan sums via $\gcd(m_1 - m_2, q)$, apply Steinhaus
fourth-moment orthogonality, factor multiplicative quadruples via Vaughan--Wooley, and sum over
progressions and moduli.

## Main declarations

- `Papers.arxiv_2401_16256.lemma_no_variation`: Lemma 2.

## Source correspondence

`main.tex` (`arXiv:2401.16256`):
- `\label{l:novariation}` (`main.tex:284-287, 322-362`): `lemma_no_variation`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory PaperLib.RandomMultiplicative Finset Filter
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2401_16256

/-! ### 1. Arithmetic, telescoping, and dyadic-partition helpers -/

private lemma card_Icc_filter_coprime_eq_totient {q : ℕ} (hq : 1 ≤ q) :
    ((Icc 1 q).filter (Nat.Coprime · q)).card = q.totient := by
  rcases eq_or_lt_of_le hq with rfl | hq2
  · decide
  · rw [Nat.totient_eq_card_coprime]; refine congrArg card ?_; ext b
    simp only [Finset.mem_filter, mem_Icc, mem_range, Nat.coprime_comm]
    refine ⟨fun ⟨⟨_, hbq⟩, hcop⟩ ↦ ⟨lt_of_le_of_ne hbq fun h_eq ↦ ?_, hcop⟩,
      fun ⟨hbq, hcop⟩ ↦ ⟨⟨?_, hbq.le⟩, hcop⟩⟩
    · rw [h_eq, Nat.coprime_self] at hcop; omega
    · rcases eq_or_ne b 0 with rfl | _; · rw [Nat.coprime_zero_right] at hcop; omega
      · omega

private lemma sum_Icc_inv_mul_add_one_eq {M : ℕ} (hM : 1 ≤ M) :
    ∀ k : ℕ, ∑ r ∈ Icc M (M + k), 1 / ((r : ℝ) * ((r : ℝ) + 1)) =
      1 / (M : ℝ) - 1 / (((M + k : ℕ) : ℝ) + 1)
  | 0 => by
    have : (M : ℝ) ≠ 0 := by positivity
    have : (M : ℝ) + 1 ≠ 0 := by positivity
    simp only [add_zero, Icc_self, sum_singleton]; field_simp; ring
  | k + 1 => by
    rw [show M + (k + 1) = (M + k) + 1 by omega, sum_Icc_succ_top (by omega),
      sum_Icc_inv_mul_add_one_eq hM k]
    have : ((M + k : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    have : (((M + k + 1 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
    rw [show ((M + k + 1 : ℕ) : ℝ) = ((M + k : ℕ) : ℝ) + 1 by push_cast; ring]; field_simp; ring

private lemma sum_Icc_inv_mul_add_one_le {M : ℕ} (hM : 1 ≤ M) :
    ∑ r ∈ Icc M (2 * M), 1 / ((r : ℝ) * ((r : ℝ) + 1)) ≤ 1 / (M : ℝ) := by
  rw [show 2 * M = M + M by omega, sum_Icc_inv_mul_add_one_eq hM M]
  linarith [show (0 : ℝ) ≤ 1 / (((M + M : ℕ) : ℝ) + 1) by positivity]

private lemma sum_Icc_inv_add_one_le (R : ℕ) :
    ∑ r ∈ Icc 1 R, 1 / ((r : ℝ) + 1) ≤ 1 + Real.log (R : ℝ) := by
  have hle : ∑ r ∈ Icc 1 R, 1 / ((r : ℝ) + 1) ≤ ∑ r ∈ Icc 1 R, 1 / (r : ℝ) :=
    sum_le_sum fun r hr ↦
      one_div_le_one_div_of_le (Nat.cast_pos.mpr (mem_Icc.mp hr).1) (by linarith)
  have hharm := harmonic_le_one_add_log R
  rw [harmonic_eq_sum_Icc, Rat.cast_sum] at hharm
  exact hle.trans (by simpa only [Rat.cast_inv, Rat.cast_natCast, one_div] using hharm)

private lemma dyadic_bounds_of_mem_filter {R l r : ℕ}
    (hr : r ∈ (Icc 1 R).filter (fun r ↦ Nat.log 2 r = l)) : 2 ^ l ≤ r ∧ r ≤ 2 * 2 ^ l := by
  rcases Finset.mem_filter.mp hr with ⟨hr_icc, rfl⟩
  have hr1 := (mem_Icc.mp hr_icc).1
  have hhi : r < 2 ^ (Nat.log 2 r + 1) := Nat.lt_pow_succ_log_self (by decide) r
  rw [pow_succ'] at hhi; exact ⟨Nat.pow_log_le_self 2 (by omega), by omega⟩

private lemma sum_Icc_eq_sum_dyadic {α : Type*} [AddCommMonoid α] (R : ℕ) (g : ℕ → α) :
    ∑ r ∈ Icc 1 R, g r =
      ∑ l ∈ range (Nat.log 2 R + 1), ∑ r ∈ (Icc 1 R).filter (fun r ↦ Nat.log 2 r = l), g r :=
  (sum_fiberwise_of_maps_to (fun _ hr ↦ mem_range.mpr
    (Nat.lt_succ_of_le (Nat.log_mono_right (mem_Icc.mp hr).2))) g).symm

private lemma two_le_log_of_eight_le {n : ℕ} (hn : 8 ≤ n) : 2 ≤ Real.log (n : ℝ) := by
  have he2 : Real.exp 2 ≤ (8 : ℝ) := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 2) (he2.trans (by exact_mod_cast hn))

private lemma scale_bounds_of_sixteen_le {N : ℕ} (hN : 16 ≤ N) :
    1 ≤ ⌊(N : ℝ) ^ (0.2 : ℝ)⌋₊ ∧ ⌊(N : ℝ) ^ (0.2 : ℝ)⌋₊ ≤ N ∧ 2 ≤ Real.log (N : ℝ) ∧
      8 ≤ ⌊4 * Real.pi * Real.sqrt (N : ℝ)⌋₊ ∧
      (⌊4 * Real.pi * Real.sqrt (N : ℝ)⌋₊ : ℝ) ≤ (N : ℝ) ^ 2 ∧
      ((Nat.log 2 ⌊(N : ℝ) ^ (0.2 : ℝ)⌋₊ + 1 : ℕ) : ℝ) ≤ 3 * Real.log (N : ℝ) := by
  set R := ⌊(N : ℝ) ^ (0.2 : ℝ)⌋₊; set Q := ⌊4 * Real.pi * Real.sqrt (N : ℝ)⌋₊
  have hN_real : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN1_real : (1 : ℝ) ≤ (N : ℝ) := by linarith
  have hlogN : 2 ≤ Real.log (N : ℝ) := two_le_log_of_eight_le (by omega)
  have hR1 : 1 ≤ R := Nat.le_floor (by exact_mod_cast Real.one_le_rpow hN1_real (by norm_num))
  have hRN : R ≤ N := by
    exact_mod_cast (Nat.floor_le (by positivity : (0 : ℝ) ≤ (N : ℝ) ^ (0.2 : ℝ))).trans
      ((Real.rpow_le_rpow_of_exponent_le hN1_real (by norm_num)).trans_eq (Real.rpow_one _))
  have hsqrt4 : (4 : ℝ) ≤ Real.sqrt (N : ℝ) := by
    rw [show (4 : ℝ) = Real.sqrt (4 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hsqrt_le_N : Real.sqrt (N : ℝ) ≤ (N : ℝ) := by
    nlinarith [Real.mul_self_sqrt (by linarith : (0 : ℝ) ≤ (N : ℝ))]
  have hQ_le_sq : (Q : ℝ) ≤ (N : ℝ) ^ 2 :=
    (Nat.floor_le (by positivity)).trans <|
      (show 4 * Real.pi * Real.sqrt (N : ℝ) ≤ 16 * Real.sqrt (N : ℝ) by
        nlinarith [Real.pi_lt_four, Real.sqrt_nonneg (N : ℝ)]).trans <|
        (mul_le_mul hN_real hsqrt_le_N (Real.sqrt_nonneg _) (by linarith)).trans_eq (sq _).symm
  have hpow_le_N : ((2 ^ Nat.log 2 R : ℕ) : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast (Nat.pow_log_le_self 2 (by omega)).trans hRN
  have hlog_pow : (Nat.log 2 R : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
    simpa [Real.log_pow] using Real.log_le_log (by positivity) hpow_le_N
  have h1 : (Nat.log 2 R : ℝ) * (1 / 2) ≤ Real.log (N : ℝ) :=
    (mul_le_mul_of_nonneg_left (by linarith [Real.log_two_gt_d9])
      (Nat.cast_nonneg _)).trans hlog_pow
  exact ⟨hR1, hRN, hlogN, Nat.le_floor (by push_cast; nlinarith [Real.pi_gt_three]),
    hQ_le_sq, by push_cast; linarith⟩

/-! ### 2. Diagonal / off-diagonal decomposition and dyadic off-diagonal blocks -/

private def offDiagPairs (B : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc 1 B) ×ˢ (Icc 1 B)).filter (fun p ↦ p.1 ≠ p.2)

private lemma mem_offDiagPairs_iff {B : ℕ} {p : ℕ × ℕ} :
    p ∈ offDiagPairs B ↔ p.1 ∈ Icc 1 B ∧ p.2 ∈ Icc 1 B ∧ p.1 ≠ p.2 := by
  simp [offDiagPairs, and_assoc]

private lemma offDiagPairs_eq_filter_of_le {r B : ℕ} (hrB : r ≤ B) :
    offDiagPairs r = (offDiagPairs B).filter (fun p ↦ p.1 ≤ r ∧ p.2 ≤ r) := by
  ext ⟨m₁, m₂⟩; simp only [mem_offDiagPairs_iff, Finset.mem_filter, mem_Icc]; omega

private noncomputable def diffPhase (q b : ℕ) (p : ℕ × ℕ) : ℂ :=
  CircleMethod.stdExp ((b : ℝ) * (((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℝ) / (q : ℝ))

private lemma norm_sum_stdExp_sq_eq (r q b : ℕ) (z : ℕ → ℂ) (hz : ∀ m ∈ Icc 1 r, ‖z m‖ = 1) :
    ‖∑ m ∈ Icc 1 r, z m * CircleMethod.stdExp ((m : ℝ) * (b : ℝ) / (q : ℝ))‖ ^ 2 =
      (r : ℝ) + (∑ p ∈ offDiagPairs r, z p.1 * starRingEnd ℂ (z p.2) * diffPhase q b p).re := by
  let w (m : ℕ) : ℂ := z m * CircleMethod.stdExp ((m : ℝ) * (b : ℝ) / (q : ℝ))
  have hsq (u : ℂ) : ‖u‖ ^ 2 = (u * starRingEnd ℂ u).re := by
    have h := Complex.mul_conj' u; rw [← Complex.ofReal_pow] at h
    exact (congrArg Complex.re h).symm.trans (Complex.ofReal_re _)
  change ‖∑ m ∈ Icc 1 r, w m‖ ^ 2 = _
  rw [hsq, map_sum, sum_mul]; simp_rw [mul_sum]
  rw [← sum_product', ← sum_filter_add_sum_filter_not (Icc 1 r ×ˢ Icc 1 r)
    (fun p : ℕ × ℕ ↦ p.1 = p.2), Complex.add_re]; congr 1
  · have hdiag : (Icc 1 r ×ˢ Icc 1 r).filter (fun p : ℕ × ℕ ↦ p.1 = p.2) =
        (Icc 1 r).image (fun m ↦ (m, m)) := by
      ext ⟨m₁, m₂⟩; simp only [Finset.mem_filter, mem_product, mem_image, Prod.mk.injEq]
      exact ⟨fun ⟨⟨h1, _⟩, h⟩ ↦ ⟨m₁, h1, rfl, h⟩,
        by rintro ⟨m, hm, rfl, rfl⟩; exact ⟨⟨hm, hm⟩, rfl⟩⟩
    rw [hdiag, sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).1), Complex.re_sum]
    have hterm : ∀ m ∈ Icc 1 r, (w m * starRingEnd ℂ (w m)).re = (1 : ℝ) := fun m hm ↦ by
      rw [← hsq, norm_mul, hz m hm, CircleMethod.norm_stdExp, mul_one, one_pow]
    rw [sum_congr rfl hterm, sum_const, Nat.card_Icc, show r + 1 - 1 = r by omega,
      nsmul_eq_mul, mul_one]
  · congr 1; refine sum_congr rfl fun p _ ↦ ?_; dsimp [w, diffPhase]
    have hstar : starRingEnd ℂ (CircleMethod.stdExp ((p.2 : ℝ) * (b : ℝ) / (q : ℝ))) =
        CircleMethod.stdExp (-((p.2 : ℝ) * (b : ℝ) / (q : ℝ))) := CircleMethod.star_stdExp _
    rw [map_mul, hstar, show z p.1 * CircleMethod.stdExp ((p.1 : ℝ) * (b : ℝ) / (q : ℝ)) *
          (starRingEnd ℂ (z p.2) * CircleMethod.stdExp (-((p.2 : ℝ) * (b : ℝ) / (q : ℝ)))) =
        z p.1 * starRingEnd ℂ (z p.2) * (CircleMethod.stdExp ((p.1 : ℝ) * (b : ℝ) / (q : ℝ)) *
          CircleMethod.stdExp (-((p.2 : ℝ) * (b : ℝ) / (q : ℝ)))) by ring,
      ← CircleMethod.stdExp_add]
    congr 2; push_cast; ring

private noncomputable def offDiagCoeff (N l q : ℕ) (p : ℕ × ℕ) : ℂ :=
  (((1 / ((q.totient : ℝ) * Real.log (N : ℝ))) *
    ∑ r ∈ ((Icc 1 ⌊(N : ℝ) ^ (0.2 : ℝ)⌋₊).filter (fun r ↦ Nat.log 2 r = l)).filter
      (fun r ↦ p.1 ≤ r ∧ p.2 ≤ r), 1 / ((r : ℝ) * ((r : ℝ) + 1)) : ℝ) : ℂ) *
    ∑ b ∈ (Icc 1 q).filter (Nat.Coprime · q), diffPhase q b p

private noncomputable def dyadicOffDiag {Ω : Type*} (f : ℕ → Ω → ℂ) (N l q : ℕ) (ω : Ω) : ℂ :=
  ∑ p ∈ offDiagPairs (2 * 2 ^ l), offDiagCoeff N l q p * (f p.1 ω * starRingEnd ℂ (f p.2 ω))

private lemma dyadic_block_re_eq {Ω : Type*} (f : ℕ → Ω → ℂ) (N l q : ℕ) (ω : Ω) :
    ∑ r ∈ (Icc 1 ⌊(N : ℝ) ^ (0.2 : ℝ)⌋₊).filter (fun r ↦ Nat.log 2 r = l),
      ∑ b ∈ (Icc 1 q).filter (Nat.Coprime · q),
        1 / ((r : ℝ) * ((r : ℝ) + 1) * (q.totient : ℝ) * Real.log (N : ℝ)) *
          (∑ p ∈ offDiagPairs r, f p.1 ω * starRingEnd ℂ (f p.2 ω) * diffPhase q b p).re =
      (dyadicOffDiag f N l q ω).re := by
  let Il := (Icc 1 ⌊(N : ℝ) ^ (0.2 : ℝ)⌋₊).filter (fun r ↦ Nat.log 2 r = l)
  let Cq := (Icc 1 q).filter (Nat.Coprime · q)
  have hre_mul (c : ℝ) (z : ℂ) : c * z.re = ((c : ℂ) * z).re := by simp [Complex.mul_re]
  simp_rw [hre_mul, ← Complex.re_sum]; congr 1
  have hr_eq : ∀ r ∈ Il,
      ∑ b ∈ Cq, ((1 / ((r : ℝ) * ((r : ℝ) + 1) * (q.totient : ℝ) * Real.log (N : ℝ)) : ℝ) : ℂ) *
        ∑ p ∈ offDiagPairs r, f p.1 ω * starRingEnd ℂ (f p.2 ω) * diffPhase q b p =
      ∑ p ∈ offDiagPairs (2 * 2 ^ l), if p.1 ≤ r ∧ p.2 ≤ r then
        ((1 / ((r : ℝ) * ((r : ℝ) + 1) * (q.totient : ℝ) * Real.log (N : ℝ)) : ℝ) : ℂ) *
          (∑ b ∈ Cq, diffPhase q b p) * (f p.1 ω * starRingEnd ℂ (f p.2 ω)) else 0 := fun r hr ↦ by
    rw [offDiagPairs_eq_filter_of_le (dyadic_bounds_of_mem_filter hr).2]
    simp_rw [mul_sum]; rw [sum_comm]; simp_rw [sum_filter]
    refine sum_congr rfl fun p _ ↦ ?_; split_ifs with hp
    · rw [sum_mul]; exact sum_congr rfl fun b _ ↦ by ring
    · simp
  rw [sum_congr rfl hr_eq, sum_comm]; refine sum_congr rfl fun p _ ↦ ?_
  rw [← sum_filter]; dsimp [dyadicOffDiag, offDiagCoeff]
  rw [← sum_mul, ← sum_mul]; congr 2; rw [← Complex.ofReal_sum]
  exact congrArg Complex.ofReal
    (by rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by simp only [one_div, mul_inv_rev]; ring)

private lemma noVariationSum_le_two_add_sum_norm_dyadicOffDiag {Ω : Type*} (f : ℕ → Ω → ℂ)
    {N q : ℕ} (hN : 16 ≤ N) (hq : 1 ≤ q) {ω : Ω}
    (hunit : ∀ m ∈ Icc 1 ⌊(N : ℝ) ^ (0.2 : ℝ)⌋₊, ‖f m ω‖ = 1) :
    noVariationSum f N q ω ≤
      2 + ∑ l ∈ range (Nat.log 2 ⌊(N : ℝ) ^ (0.2 : ℝ)⌋₊ + 1), ‖dyadicOffDiag f N l q ω‖ := by
  obtain ⟨hR1, hRN, hlogN, _, _, _⟩ := scale_bounds_of_sixteen_le hN
  have hlog_pos : 0 < Real.log (N : ℝ) := by linarith
  have hphi_pos : (0 : ℝ) < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  let R := ⌊(N : ℝ) ^ (0.2 : ℝ)⌋₊; let Cq := (Icc 1 q).filter (Nat.Coprime · q)
  rw [noVariationSum_def]
  have hsplit : ∀ r ∈ Icc 1 R, ∀ b ∈ Cq,
      1 / ((r : ℝ) * ((r : ℝ) + 1) * (q.totient : ℝ) * Real.log (N : ℝ)) *
        ‖∑ m ∈ Icc 1 r, f m ω * CircleMethod.stdExp ((m : ℝ) * (b : ℝ) / (q : ℝ))‖ ^ 2 =
      1 / (((r : ℝ) + 1) * (q.totient : ℝ) * Real.log (N : ℝ)) +
        1 / ((r : ℝ) * ((r : ℝ) + 1) * (q.totient : ℝ) * Real.log (N : ℝ)) *
          (∑ p ∈ offDiagPairs r, f p.1 ω * starRingEnd ℂ (f p.2 ω) * diffPhase q b p).re := by
    intro r hr b _
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (mem_Icc.mp hr).1
    have hunit_r : ∀ m ∈ Icc 1 r, ‖f m ω‖ = 1 := fun m hm ↦
      hunit m (mem_Icc.mpr ⟨(mem_Icc.mp hm).1, (mem_Icc.mp hm).2.trans (mem_Icc.mp hr).2⟩)
    rw [norm_sum_stdExp_sq_eq r q b (fun m ↦ f m ω) hunit_r, mul_add]
    congr 1; field_simp [hr_pos.ne', hphi_pos.ne', hlog_pos.ne']
  rw [sum_congr rfl fun r hr ↦ sum_congr rfl fun b hb ↦ hsplit r hr b hb]
  simp_rw [sum_add_distrib]; refine add_le_add ?_ ?_
  · have hdiag : ∀ r ∈ Icc 1 R,
        (∑ _b ∈ Cq, 1 / (((r : ℝ) + 1) * (q.totient : ℝ) * Real.log (N : ℝ))) =
          (1 / Real.log (N : ℝ)) * (1 / ((r : ℝ) + 1)) := fun r _ ↦ by
      rw [sum_const, card_Icc_filter_coprime_eq_totient hq, nsmul_eq_mul]
      field_simp [hphi_pos.ne', hlog_pos.ne']
    rw [sum_congr rfl hdiag, ← mul_sum]
    have hlogR : Real.log (R : ℝ) ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by exact_mod_cast hR1) (by exact_mod_cast hRN)
    calc (1 / Real.log (N : ℝ)) * ∑ r ∈ Icc 1 R, 1 / ((r : ℝ) + 1)
        ≤ (1 / Real.log (N : ℝ)) * (1 + Real.log (R : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_Icc_inv_add_one_le R) (by positivity)
      _ ≤ (1 / Real.log (N : ℝ)) * (2 * Real.log (N : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 2 := by field_simp [hlog_pos.ne']
  · rw [sum_Icc_eq_sum_dyadic]
    exact sum_le_sum fun l _ ↦ (dyadic_block_re_eq f N l q ω).trans_le (Complex.re_le_norm _)

/-! ### 3. Deterministic coefficient bound and Steinhaus fourth-moment orthogonality -/

private lemma norm_offDiagCoeff_le {N l q : ℕ} (hN : 16 ≤ N) (hq : 1 ≤ q) (p : ℕ × ℕ) :
    ‖offDiagCoeff N l q p‖ ≤ (Int.gcd ((p.1 : ℤ) - (p.2 : ℤ)) q : ℝ) /
      (((2 ^ l : ℕ) : ℝ) * (q.totient : ℝ) * Real.log (N : ℝ)) := by
  obtain ⟨_, _, hlogN, _, _, _⟩ := scale_bounds_of_sixteen_le hN
  have hlog_pos : 0 < Real.log (N : ℝ) := by linarith
  have hphi_pos : (0 : ℝ) < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  let M : ℕ := 2 ^ l
  have hM1 : 1 ≤ M := Nat.one_le_pow l 2 (by decide)
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
  let Rset := ((Icc 1 ⌊(N : ℝ) ^ (0.2 : ℝ)⌋₊).filter (fun r ↦ Nat.log 2 r = l)).filter
    (fun r ↦ p.1 ≤ r ∧ p.2 ≤ r)
  have hsub : Rset ⊆ Icc M (2 * M) := fun r hr ↦
    mem_Icc.mpr (dyadic_bounds_of_mem_filter (Finset.mem_filter.mp hr).1)
  have hr_sum : ∑ r ∈ Rset, 1 / ((r : ℝ) * ((r : ℝ) + 1)) ≤ 1 / (M : ℝ) :=
    (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans
      (sum_Icc_inv_mul_add_one_le hM1)
  have hr_nn : 0 ≤ (1 / ((q.totient : ℝ) * Real.log (N : ℝ))) *
      ∑ r ∈ Rset, 1 / ((r : ℝ) * ((r : ℝ) + 1)) :=
    mul_nonneg (by positivity) (sum_nonneg fun _ _ ↦ by positivity)
  rw [offDiagCoeff, norm_mul, Complex.norm_of_nonneg hr_nn]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hr_sum (by positivity))
    (CircleMethod.norm_sum_coprime_stdExp_le_gcd hq ((p.1 : ℤ) - (p.2 : ℤ)))
    (norm_nonneg _) (by positivity)).trans_eq ?_
  dsimp [M]; field_simp [hM_pos.ne', hphi_pos.ne', hlog_pos.ne']

private lemma aemeasurable_dyadicOffDiag {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : ℕ → Ω → ℂ} (hf : IsSteinhausRMF f P) (N l q : ℕ) :
    AEMeasurable (dyadicOffDiag f N l q) P := by
  unfold dyadicOffDiag; refine aemeasurable_fun_sum _ fun p _ ↦ aemeasurable_const.mul ?_
  exact (hf.aemeasurable p.1).mul
    (Complex.continuous_conj.measurable.comp_aemeasurable (hf.aemeasurable p.2))

private lemma integrable_norm_dyadicOffDiag_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : ℕ → Ω → ℂ} (hf : IsSteinhausRMF f P) (N l q : ℕ) :
    Integrable (fun ω ↦ ‖dyadicOffDiag f N l q ω‖ ^ 2) P := by
  let M : ℝ := ∑ p ∈ offDiagPairs (2 * 2 ^ l), ‖offDiagCoeff N l q p‖
  have hmeas : AEStronglyMeasurable (fun ω ↦ ‖dyadicOffDiag f N l q ω‖ ^ 2) P :=
    (((continuous_pow 2).comp continuous_norm).measurable.comp_aemeasurable
      (aemeasurable_dyadicOffDiag hf N l q)).aestronglyMeasurable
  have hae_all : ∀ᵐ ω ∂P, ∀ m ∈ Icc 1 (2 * 2 ^ l), ‖f m ω‖ ≤ 1 :=
    (ae_ball_iff (Icc 1 (2 * 2 ^ l)).countable_toSet).mpr fun m _ ↦ hf.ae_norm_le_one m
  refine Integrable.of_bound hmeas (M ^ 2) ?_; filter_upwards [hae_all] with ω hω
  have hnorm_le : ‖dyadicOffDiag f N l q ω‖ ≤ M := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun p hp ↦ ?_)
    rcases mem_offDiagPairs_iff.mp hp with ⟨hp1, hp2, _⟩
    rw [norm_mul, norm_mul, Complex.norm_conj]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (by simpa using mul_le_mul (hω p.1 hp1) (hω p.2 hp2) (norm_nonneg _) zero_le_one)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2

private lemma integral_norm_dyadicOffDiag_sq_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : ℕ → Ω → ℂ} (hf : IsSteinhausRMF f P)
    {N l q : ℕ} (hN : 16 ≤ N) (hq : 1 ≤ q) :
    ∫ ω, ‖dyadicOffDiag f N l q ω‖ ^ 2 ∂P ≤
      1 / (((2 ^ l : ℕ) : ℝ) ^ 2 * (q.totient : ℝ) ^ 2 * (Real.log (N : ℝ)) ^ 2) *
        ∑ w ∈ (offDiagPairs (2 * 2 ^ l) ×ˢ offDiagPairs (2 * 2 ^ l)).filter
            (fun w ↦ w.1.1 * w.2.2 = w.1.2 * w.2.1),
          (Int.gcd ((w.1.1 : ℤ) - (w.1.2 : ℤ)) q : ℝ) *
            (Int.gcd ((w.2.1 : ℤ) - (w.2.2 : ℤ)) q : ℝ) := by
  let S := offDiagPairs (2 * 2 ^ l)
  let c := offDiagCoeff N l q
  let prod4 (p₁ p₂ : ℕ × ℕ) (ω : Ω) : ℂ :=
    f p₁.1 ω * starRingEnd ℂ (f p₁.2 ω) * starRingEnd ℂ (f p₂.1 ω) * f p₂.2 ω
  have hm (k : ℕ) := (hf.aemeasurable k).aestronglyMeasurable
  have hmc (k : ℕ) := (Complex.continuous_conj.measurable.comp_aemeasurable
    (hf.aemeasurable k)).aestronglyMeasurable
  have hint4 (p₁ p₂ : ℕ × ℕ) :
      Integrable (fun ω ↦ c p₁ * starRingEnd ℂ (c p₂) * prod4 p₁ p₂ ω) P := by
    refine Integrable.of_bound (aestronglyMeasurable_const.mul
      ((((hm p₁.1).mul (hmc p₁.2)).mul (hmc p₂.1)).mul (hm p₂.2))) (‖c p₁‖ * ‖c p₂‖) ?_
    filter_upwards [hf.ae_norm_le_one p₁.1, hf.ae_norm_le_one p₁.2,
      hf.ae_norm_le_one p₂.1, hf.ae_norm_le_one p₂.2] with ω h1 h2 h3 h4
    dsimp [prod4]; simp only [norm_mul, Complex.norm_conj]
    have h12 : ‖f p₁.1 ω‖ * ‖f p₁.2 ω‖ ≤ 1 := by
      simpa using mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
    have h123 : ‖f p₁.1 ω‖ * ‖f p₁.2 ω‖ * ‖f p₂.1 ω‖ ≤ 1 := by
      simpa using mul_le_mul h12 h3 (norm_nonneg _) zero_le_one
    exact mul_le_of_le_one_right (by positivity)
      (by simpa using mul_le_mul h123 h4 (norm_nonneg _) zero_le_one)
  have hexpand (ω : Ω) : ((‖dyadicOffDiag f N l q ω‖ ^ 2 : ℝ) : ℂ) =
      ∑ w ∈ S ×ˢ S, c w.1 * starRingEnd ℂ (c w.2) * prod4 w.1 w.2 ω := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj']
    change (∑ p₁ ∈ S, c p₁ * (f p₁.1 ω * starRingEnd ℂ (f p₁.2 ω))) *
      starRingEnd ℂ (∑ p₂ ∈ S, c p₂ * (f p₂.1 ω * starRingEnd ℂ (f p₂.2 ω))) = _
    rw [map_sum, sum_mul]; simp_rw [mul_sum]; rw [← sum_product']
    exact sum_congr rfl fun w _ ↦ by
      dsimp [prod4]; simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]; ring
  have hcast_eq : ((∫ ω, ‖dyadicOffDiag f N l q ω‖ ^ 2 ∂P : ℝ) : ℂ) =
      ∑ w ∈ (S ×ˢ S).filter (fun w ↦ w.1.1 * w.2.2 = w.1.2 * w.2.1),
        c w.1 * starRingEnd ℂ (c w.2) := by
    rw [← integral_complex_ofReal]; simp_rw [hexpand]
    rw [integral_finsetSum _ fun w _ ↦ hint4 w.1 w.2]
    have hterm : ∀ w ∈ S ×ˢ S, ∫ ω, c w.1 * starRingEnd ℂ (c w.2) * prod4 w.1 w.2 ω ∂P =
        if w.1.1 * w.2.2 = w.1.2 * w.2.1 then c w.1 * starRingEnd ℂ (c w.2) else 0 := by
      intro w hw; rcases mem_product.mp hw with ⟨hw1, hw2⟩; dsimp [prod4]
      rw [integral_const_mul, hf.integral_four_prod (mem_Icc.mp (mem_offDiagPairs_iff.mp hw1).1).1
        (mem_Icc.mp (mem_offDiagPairs_iff.mp hw1).2.1).1
        (mem_Icc.mp (mem_offDiagPairs_iff.mp hw2).1).1
        (mem_Icc.mp (mem_offDiagPairs_iff.mp hw2).2.1).1]
      split_ifs <;> simp
    rw [sum_congr rfl hterm, ← sum_filter]
  rw [← Complex.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _), hcast_eq]
  refine (norm_sum_le _ _).trans ?_; rw [mul_sum]; refine sum_le_sum fun w _ ↦ ?_
  rw [norm_mul, Complex.norm_conj]
  exact (mul_le_mul (norm_offDiagCoeff_le hN hq w.1) (norm_offDiagCoeff_le hN hq w.2)
    (norm_nonneg _) (by positivity)).trans_eq (by ring)

/-! ### 4. Vaughan--Wooley quadruple counting and modulus-summed second-moment bound -/

private noncomputable def vwInner (B d₁ d₂ : ℕ) : ℝ :=
  ∑ a₁ ∈ Icc 1 B, ∑ a₂ ∈ Icc 1 B,
    1 / (((max a₁ a₂ : ℕ) : ℝ) ^ 2 * (Nat.lcm (d₁ / Nat.gcd a₁ d₁) (d₂ / Nat.gcd a₂ d₂) : ℝ))

private lemma card_pairs_dvd_sub_le (K L : ℕ) (hL : 1 ≤ L) :
    (((Icc 1 K ×ˢ Icc 1 K).filter
        (fun p : ℕ × ℕ ↦ p.1 ≠ p.2 ∧ (L : ℤ) ∣ (p.1 : ℤ) - (p.2 : ℤ))).card : ℝ) ≤
      2 * (K : ℝ) ^ 2 / (L : ℝ) := by
  let S := (Icc 1 K ×ˢ Icc 1 K).filter
    (fun p : ℕ × ℕ ↦ p.1 ≠ p.2 ∧ (L : ℤ) ∣ (p.1 : ℤ) - (p.2 : ℤ))
  let S_gt := (Icc 1 K ×ˢ Icc 1 K).filter
    (fun p : ℕ × ℕ ↦ p.2 < p.1 ∧ (L : ℤ) ∣ (p.1 : ℤ) - (p.2 : ℤ))
  have hsub : S ⊆ S_gt ∪ S_gt.image Prod.swap := fun ⟨p₁, p₂⟩ hp ↦ by
    simp only [S, S_gt, Finset.mem_filter, mem_union, mem_image, mem_product] at hp ⊢
    rcases lt_or_gt_of_ne hp.2.1 with h | h
    · exact Or.inr ⟨(p₂, p₁),
        ⟨⟨hp.1.2, hp.1.1⟩, h, by simpa [neg_sub] using hp.2.2.neg_right⟩, rfl⟩
    · exact Or.inl ⟨hp.1, h, hp.2.2⟩
  have hgt_le : S_gt.card ≤ K * (K / L) := by
    rw [show K * (K / L) = (Icc 1 K ×ˢ Icc 1 (K / L)).card by simp [Nat.card_Icc]]
    refine card_le_card_of_injOn (fun p ↦ (p.2, (p.1 - p.2) / L))
      (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
    · simp only [mem_coe, S_gt, Finset.mem_filter, mem_product, mem_Icc] at hp ⊢
      rcases hp with ⟨⟨hp1, hp2⟩, hlt, hdvd⟩
      have hdvd_nat : L ∣ p.1 - p.2 := by rw [← Int.ofNat_dvd, Nat.cast_sub hlt.le]; exact hdvd
      exact ⟨hp2, Nat.div_pos (Nat.le_of_dvd (by omega) hdvd_nat) hL,
        Nat.div_le_div_right (by omega)⟩
    · simp only [mem_coe, S_gt, Finset.mem_filter] at hp₁ hp₂
      have h2_eq : p₁.2 = p₂.2 := congrArg Prod.fst heq
      have hq_eq : (p₁.1 - p₁.2) / L = (p₂.1 - p₂.2) / L := congrArg Prod.snd heq
      have hd1 : L ∣ p₁.1 - p₁.2 := by rw [← Int.ofNat_dvd, Nat.cast_sub hp₁.2.1.le]; exact hp₁.2.2
      have hd2 : L ∣ p₂.1 - p₂.2 := by rw [← Int.ofNat_dvd, Nat.cast_sub hp₂.2.1.le]; exact hp₂.2.2
      have : p₁.1 - p₁.2 = p₂.1 - p₂.2 := by
        rw [← Nat.mul_div_cancel' hd1, ← Nat.mul_div_cancel' hd2, hq_eq]
      exact Prod.ext (by omega) h2_eq
  have hswap_card : (S_gt.image Prod.swap).card ≤ S_gt.card := card_image_le
  have hcard_nat : S.card ≤ 2 * (K * (K / L)) :=
    (card_le_card hsub).trans ((card_union_le _ _).trans (by omega))
  calc (S.card : ℝ) ≤ (2 * (K * (K / L)) : ℕ) := by exact_mod_cast hcard_nat
    _ = 2 * (K : ℝ) * ((K / L : ℕ) : ℝ) := by push_cast; ring
    _ ≤ 2 * (K : ℝ) * ((K : ℝ) / (L : ℝ)) :=
        mul_le_mul_of_nonneg_left Nat.cast_div_le (by positivity)
    _ = 2 * (K : ℝ) ^ 2 / (L : ℝ) := by ring

private lemma card_mulQuadruples_dvd_le (B : ℕ) {d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) :
    ((((offDiagPairs B ×ˢ offDiagPairs B).filter (fun w ↦ w.1.1 * w.2.2 = w.1.2 * w.2.1 ∧
        (d₁ : ℤ) ∣ (w.1.1 : ℤ) - (w.1.2 : ℤ) ∧
        (d₂ : ℤ) ∣ (w.2.1 : ℤ) - (w.2.2 : ℤ))).card : ℝ)) ≤
      2 * (B : ℝ) ^ 2 * vwInner B d₁ d₂ := by
  let Qset := (offDiagPairs B ×ˢ offDiagPairs B).filter (fun w ↦ w.1.1 * w.2.2 = w.1.2 * w.2.1 ∧
    (d₁ : ℤ) ∣ (w.1.1 : ℤ) - (w.1.2 : ℤ) ∧ (d₂ : ℤ) ∣ (w.2.1 : ℤ) - (w.2.2 : ℤ))
  let Lfn (a₁ a₂ : ℕ) := Nat.lcm (d₁ / Nat.gcd a₁ d₁) (d₂ / Nat.gcd a₂ d₂)
  let Pset (a : ℕ × ℕ) := (Icc 1 (B / max a.1 a.2) ×ˢ Icc 1 (B / max a.1 a.2)).filter
    (fun p ↦ p.1 ≠ p.2 ∧ (Lfn a.1 a.2 : ℤ) ∣ (p.1 : ℤ) - (p.2 : ℤ))
  let Tset := (Icc 1 B ×ˢ Icc 1 B).biUnion (fun a ↦ (Pset a).image (fun p ↦ (a, p)))
  let vwMap (w : (ℕ × ℕ) × ℕ × ℕ) :=
    ((w.1.1.gcd w.1.2, w.2.1 / (w.1.1 / w.1.1.gcd w.1.2)),
      (w.1.1 / w.1.1.gcd w.1.2, w.1.2 / w.1.1.gcd w.1.2))
  have hrec : ∀ w ∈ Qset, let v := vwMap w
      v ∈ Tset ∧ w.1.1 = v.1.1 * v.2.1 ∧ w.1.2 = v.1.1 * v.2.2 ∧
        w.2.1 = v.1.2 * v.2.1 ∧ w.2.2 = v.1.2 * v.2.2 := by
    intro w hw; rcases Finset.mem_filter.mp hw with ⟨hw_prod, hmul, hdiv₁, hdiv₂⟩
    rcases mem_product.mp hw_prod with ⟨hw1, hw2⟩
    rcases mem_offDiagPairs_iff.mp hw1 with ⟨hm1_icc, hm2_icc, hm12_ne⟩
    rcases mem_offDiagPairs_iff.mp hw2 with ⟨hu1_icc, hu2_icc, _⟩
    rcases mem_Icc.mp hm1_icc with ⟨hm1_lo, hm1_hi⟩; rcases mem_Icc.mp hu2_icc with ⟨hu2_lo, hu2_hi⟩
    obtain ⟨a₁, a₂, a₃, a₄, ha₁, ha₂, ha₃, ha₄, h1, h2, h3, h4, hcop, hne_imp, hlcm_dvd⟩ :=
      Nat.exists_vaughanWooley_factor_of_dvd hm1_lo hu2_lo hd₁ hd₂ hmul hdiv₁
        (by simpa [neg_sub] using hdiv₂.neg_right)
    obtain ⟨ha₁_eq, ha₃_eq, ha₄_eq, ha₂_eq⟩ :=
      Nat.vaughanWooley_factor_unique ha₁ ha₃ h1 h2 h4 hcop
    rw [show vwMap w = ((a₁, a₂), (a₃, a₄)) from
      Prod.ext (Prod.ext ha₁_eq.symm ha₂_eq.symm) (Prod.ext ha₃_eq.symm ha₄_eq.symm)]
    refine ⟨?_, h1, h2, h4, h3⟩
    have ha₁_hi : a₁ ≤ B := (Nat.le_mul_of_pos_right a₁ ha₃).trans (h1 ▸ hm1_hi)
    have ha₂_hi : a₂ ≤ B := (Nat.le_mul_of_pos_right a₂ ha₃).trans (h4 ▸ (mem_Icc.mp hu1_icc).2)
    have hmax_pos : 0 < max a₁ a₂ := lt_of_lt_of_le ha₁ (le_max_left a₁ a₂)
    have ha₃_hi : a₃ ≤ B / max a₁ a₂ := by
      rw [Nat.le_div_iff_mul_le hmax_pos]; rcases le_total a₁ a₂ with hle | hle
      · rw [max_eq_right hle, mul_comm]; exact h4 ▸ (mem_Icc.mp hu1_icc).2
      · rw [max_eq_left hle, mul_comm]; exact h1 ▸ hm1_hi
    have ha₄_hi : a₄ ≤ B / max a₁ a₂ := by
      rw [Nat.le_div_iff_mul_le hmax_pos]; rcases le_total a₁ a₂ with hle | hle
      · rw [max_eq_right hle, mul_comm]; exact h3 ▸ hu2_hi
      · rw [max_eq_left hle, mul_comm]; exact h2 ▸ (mem_Icc.mp hm2_icc).2
    exact mem_biUnion.mpr ⟨(a₁, a₂),
      mem_product.mpr ⟨mem_Icc.mpr ⟨ha₁, ha₁_hi⟩, mem_Icc.mpr ⟨ha₂, ha₂_hi⟩⟩,
      mem_image.mpr ⟨(a₃, a₄), Finset.mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_Icc.mpr ⟨ha₃, ha₃_hi⟩, mem_Icc.mpr ⟨ha₄, ha₄_hi⟩⟩, hne_imp hm12_ne, hlcm_dvd⟩, rfl⟩⟩
  have hinj_card : Qset.card ≤ Tset.card := by
    refine card_le_card_of_injOn vwMap (fun w hw ↦ (hrec w (mem_coe.mp hw)).1)
      (fun w₁ hw₁ w₂ hw₂ heq ↦ ?_)
    obtain ⟨_, h11, h12, h21, h22⟩ := hrec w₁ (mem_coe.mp hw₁)
    obtain ⟨_, g11, g12, g21, g22⟩ := hrec w₂ (mem_coe.mp hw₂)
    rcases w₁ with ⟨⟨_, _⟩, ⟨_, _⟩⟩; rcases w₂ with ⟨⟨_, _⟩, ⟨_, _⟩⟩
    dsimp only at h11 h12 h21 h22 g11 g12 g21 g22; rw [heq] at h11 h12 h21 h22
    exact Prod.ext (Prod.ext (h11.trans g11.symm) (h12.trans g12.symm))
      (Prod.ext (h21.trans g21.symm) (h22.trans g22.symm))
  have hbi : Tset.card ≤ ∑ a ∈ Icc 1 B ×ˢ Icc 1 B, (Pset a).card :=
    card_biUnion_le.trans (sum_le_sum fun _ _ ↦ card_image_le)
  refine (Nat.cast_le.mpr hinj_card).trans ((Nat.cast_le.mpr hbi).trans ?_)
  dsimp [vwInner]; rw [Nat.cast_sum, sum_product, mul_sum]; refine sum_le_sum fun a₁ ha₁ ↦ ?_
  rw [mul_sum]; refine sum_le_sum fun a₂ ha₂ ↦ ?_
  have hD₁ : 0 < d₁ / Nat.gcd a₁ d₁ :=
    Nat.div_pos (Nat.gcd_le_right a₁ hd₁) (Nat.gcd_pos_of_pos_left d₁ (mem_Icc.mp ha₁).1)
  have hD₂ : 0 < d₂ / Nat.gcd a₂ d₂ :=
    Nat.div_pos (Nat.gcd_le_right a₂ hd₂) (Nat.gcd_pos_of_pos_left d₂ (mem_Icc.mp ha₂).1)
  have hL_pos : 1 ≤ Lfn a₁ a₂ := Nat.pos_of_ne_zero (Nat.lcm_ne_zero hD₁.ne' hD₂.ne')
  have hdiv_sq : ((B / max a₁ a₂ : ℕ) : ℝ) ^ 2 ≤ (B : ℝ) ^ 2 / ((max a₁ a₂ : ℕ) : ℝ) ^ 2 :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) Nat.cast_div_le 2).trans_eq (div_pow _ _ 2)
  exact (card_pairs_dvd_sub_le (B / max a₁ a₂) (Lfn a₁ a₂) hL_pos).trans <|
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdiv_sq zero_le_two)
      (Nat.cast_nonneg _)).trans_eq (by ring)

private lemma gcd_le_sum_common_divisors {B q : ℕ} (hq : 1 ≤ q) {p : ℕ × ℕ}
    (hp : p ∈ offDiagPairs B) : (Int.gcd ((p.1 : ℤ) - (p.2 : ℤ)) q : ℝ) ≤
      ∑ d ∈ (Icc 1 B).filter (fun d ↦ d ∣ q ∧ (d : ℤ) ∣ (p.1 : ℤ) - (p.2 : ℤ)), (d : ℝ) := by
  rcases mem_offDiagPairs_iff.mp hp with ⟨hp1, hp2, hne⟩
  rcases mem_Icc.mp hp1 with ⟨_, hp1_hi⟩; rcases mem_Icc.mp hp2 with ⟨_, hp2_hi⟩
  set n : ℤ := (p.1 : ℤ) - (p.2 : ℤ); set g : ℕ := Int.gcd n q
  have hn_pos : 0 < n.natAbs := Int.natAbs_pos.mpr (by dsimp [n]; omega)
  have hg_le : g ≤ B :=
    (Nat.le_of_dvd hn_pos (Nat.gcd_dvd_left n.natAbs q)).trans (by dsimp [n]; omega)
  exact single_le_sum (f := fun d : ℕ ↦ (d : ℝ)) (fun d _ ↦ Nat.cast_nonneg d)
    (Finset.mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.gcd_pos_of_pos_right n.natAbs hq, hg_le⟩,
      Nat.gcd_dvd_right n.natAbs q, Int.gcd_dvd_left n q⟩)

private lemma sum_max_sq_lcm_le_two_mul_vw (B : ℕ) :
    ∑ d₁ ∈ Icc 1 B, ∑ d₂ ∈ Icc 1 B,
      ((d₁ : ℝ) * (d₂ : ℝ) / (Nat.lcm d₁ d₂ : ℝ) ^ 2) * vwInner B d₁ d₂ ≤
      1024 * (1 + Real.log (B : ℝ)) ^ 2 := by
  let term (d₁ d₂ a₁ a₂ : ℕ) : ℝ :=
    1 / ((a₁ : ℝ) ^ 2 * (Nat.lcm (d₁ / Nat.gcd a₁ d₁) (d₂ / Nat.gcd a₂ d₂) : ℝ))
  have hterm_nn : ∀ d₁ d₂ a₁ a₂, 0 ≤ term d₁ d₂ a₁ a₂ := fun _ _ _ _ ↦ by dsimp [term]; positivity
  have hinner : ∀ d₁ d₂ : ℕ, vwInner B d₁ d₂ ≤
      (∑ a₁ ∈ Icc 1 B, ∑ a₂ ∈ Icc 1 a₁, term d₁ d₂ a₁ a₂) +
        ∑ a₂ ∈ Icc 1 B, ∑ a₁ ∈ Icc 1 a₂, term d₂ d₁ a₂ a₁ := fun d₁ d₂ ↦ by
    have hsplit_a : ∀ a₁ ∈ Icc 1 B, ∀ a₂ ∈ Icc 1 B,
        1 / (((max a₁ a₂ : ℕ) : ℝ) ^ 2 *
            (Nat.lcm (d₁ / Nat.gcd a₁ d₁) (d₂ / Nat.gcd a₂ d₂) : ℝ)) ≤
          (if a₂ ≤ a₁ then term d₁ d₂ a₁ a₂ else 0) +
            (if a₁ ≤ a₂ then term d₂ d₁ a₂ a₁ else 0) := by
      intro a₁ _ a₂ _; rcases le_total a₂ a₁ with hle | hle
      · rw [max_eq_left hle, ite_eq_left hle]
        exact le_add_of_nonneg_right (by by_cases h : a₁ ≤ a₂ <;> simp [h, hterm_nn])
      · rw [max_eq_right hle, ite_eq_left hle, Nat.lcm_comm (d₁ / Nat.gcd a₁ d₁)]
        exact le_add_of_nonneg_left (by by_cases h : a₂ ≤ a₁ <;> simp [h, hterm_nn])
    refine (sum_le_sum fun a₁ ha₁ ↦ sum_le_sum fun a₂ ha₂ ↦ hsplit_a a₁ ha₁ a₂ ha₂).trans_eq ?_
    simp_rw [sum_add_distrib]; congr 1
    · refine sum_congr rfl fun a₁ ha₁ ↦ ?_
      rw [← sum_filter, show (Icc 1 B).filter (· ≤ a₁) = Icc 1 a₁ by
        ext x; simp only [Finset.mem_filter, mem_Icc]; have := (mem_Icc.mp ha₁).2; omega]
    · rw [sum_comm]; refine sum_congr rfl fun a₂ ha₂ ↦ ?_
      rw [← sum_filter, show (Icc 1 B).filter (· ≤ a₂) = Icc 1 a₂ by
        ext x; simp only [Finset.mem_filter, mem_Icc]; have := (mem_Icc.mp ha₂).2; omega]
  have hswap : ∑ d₁ ∈ Icc 1 B, ∑ d₂ ∈ Icc 1 B, ((d₁ : ℝ) * (d₂ : ℝ) / (Nat.lcm d₁ d₂ : ℝ) ^ 2) *
        ∑ a₂ ∈ Icc 1 B, ∑ a₁ ∈ Icc 1 a₂, term d₂ d₁ a₂ a₁ =
      ∑ d₁ ∈ Icc 1 B, ∑ d₂ ∈ Icc 1 B, ((d₁ : ℝ) * (d₂ : ℝ) / (Nat.lcm d₁ d₂ : ℝ) ^ 2) *
        ∑ a₁ ∈ Icc 1 B, ∑ a₂ ∈ Icc 1 a₁, term d₁ d₂ a₁ a₂ := by
    rw [sum_comm]; exact sum_congr rfl fun d₂ _ ↦ sum_congr rfl fun d₁ _ ↦ by
      rw [mul_comm (d₁ : ℝ) (d₂ : ℝ), Nat.lcm_comm d₁ d₂]
  refine (sum_le_sum fun d₁ _ ↦ sum_le_sum fun d₂ _ ↦
    mul_le_mul_of_nonneg_left (hinner d₁ d₂) (by positivity)).trans ?_
  simp_rw [mul_add, sum_add_distrib]; rw [hswap, ← two_mul]
  exact (mul_le_mul_of_nonneg_left (Nat.sum_vaughanWooley_lcm_bound_sq B) zero_le_two).trans_eq
    (by ring)

private lemma sum_Icc_integral_norm_dyadicOffDiag_sq_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : ℕ → Ω → ℂ} (hf : IsSteinhausRMF f P)
    {N l : ℕ} (hN : 16 ≤ N) (hl : l ≤ Nat.log 2 ⌊(N : ℝ) ^ (0.2 : ℝ)⌋₊) :
    ∑ q ∈ Icc 1 ⌊4 * Real.pi * Real.sqrt (N : ℝ)⌋₊, ∫ ω, ‖dyadicOffDiag f N l q ω‖ ^ 2 ∂P ≤
      589824 * Real.exp 22 * (1 + Real.log (Real.log (N : ℝ))) ^ 2 := by
  obtain ⟨hR1, hRN, hlogN, hQ8, hQ_le_sq, _⟩ := scale_bounds_of_sixteen_le hN
  set Q := ⌊4 * Real.pi * Real.sqrt (N : ℝ)⌋₊; set M : ℕ := 2 ^ l; set B := 2 * M
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.one_le_pow l 2 (by decide))
  let Mset := (offDiagPairs B ×ˢ offDiagPairs B).filter (fun w ↦ w.1.1 * w.2.2 = w.1.2 * w.2.1)
  let gcdProd (q : ℕ) (w : (ℕ × ℕ) × ℕ × ℕ) : ℝ :=
    (Int.gcd ((w.1.1 : ℤ) - (w.1.2 : ℤ)) q : ℝ) * (Int.gcd ((w.2.1 : ℤ) - (w.2.2 : ℤ)) q : ℝ)
  let Qcard (d₁ d₂ : ℕ) : ℝ := ((Mset.filter (fun w ↦
    (d₁ : ℤ) ∣ (w.1.1 : ℤ) - (w.1.2 : ℤ) ∧ (d₂ : ℤ) ∣ (w.2.1 : ℤ) - (w.2.2 : ℤ))).card : ℝ)
  have hQcard_le (d₁ d₂ : ℕ) (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) :
      Qcard d₁ d₂ ≤ 2 * (B : ℝ) ^ 2 * vwInner B d₁ d₂ := by
    dsimp [Qcard, Mset]; rw [Finset.filter_filter]; exact card_mulQuadruples_dvd_le B hd₁ hd₂
  have hquad_q : ∀ q ∈ Icc 1 Q, (1 / (q.totient : ℝ) ^ 2) * ∑ w ∈ Mset, gcdProd q w ≤
      ∑ d₁ ∈ Icc 1 B, ∑ d₂ ∈ Icc 1 B, if Nat.lcm d₁ d₂ ∣ q
        then ((d₁ : ℝ) * (d₂ : ℝ) / (q.totient : ℝ) ^ 2) * Qcard d₁ d₂ else (0 : ℝ) := by
    intro q hq; have hq1 : 1 ≤ q := (mem_Icc.mp hq).1
    let ind (w : (ℕ × ℕ) × ℕ × ℕ) (d₁ d₂ : ℕ) : ℝ :=
      if (d₁ ∣ q ∧ (d₁ : ℤ) ∣ (w.1.1 : ℤ) - (w.1.2 : ℤ)) ∧
         (d₂ ∣ q ∧ (d₂ : ℤ) ∣ (w.2.1 : ℤ) - (w.2.2 : ℤ)) then (d₁ : ℝ) * (d₂ : ℝ) else 0
    have hstep1 : ∑ w ∈ Mset, gcdProd q w ≤
        ∑ w ∈ Mset, ∑ d₁ ∈ Icc 1 B, ∑ d₂ ∈ Icc 1 B, ind w d₁ d₂ := by
      refine sum_le_sum fun w hw ↦ ?_
      rcases mem_product.mp (Finset.mem_filter.mp hw).1 with ⟨hw1, hw2⟩
      refine (mul_le_mul (gcd_le_sum_common_divisors hq1 hw1) (gcd_le_sum_common_divisors hq1 hw2)
        (Nat.cast_nonneg _) (sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)).trans_eq ?_
      simp_rw [sum_filter, sum_mul]; refine sum_congr rfl fun d₁ _ ↦ ?_
      rw [mul_sum]; refine sum_congr rfl fun d₂ _ ↦ ?_; dsimp [ind]; split_ifs <;> simp_all
    have hswap_w : (1 / (q.totient : ℝ) ^ 2) *
          ∑ w ∈ Mset, ∑ d₁ ∈ Icc 1 B, ∑ d₂ ∈ Icc 1 B, ind w d₁ d₂ =
        ∑ d₁ ∈ Icc 1 B, ∑ d₂ ∈ Icc 1 B, if Nat.lcm d₁ d₂ ∣ q
          then ((d₁ : ℝ) * (d₂ : ℝ) / (q.totient : ℝ) ^ 2) * Qcard d₁ d₂ else (0 : ℝ) := by
      simp_rw [mul_sum]; rw [sum_comm]; refine sum_congr rfl fun d₁ _ ↦ ?_
      rw [sum_comm]; refine sum_congr rfl fun d₂ _ ↦ ?_
      by_cases hdq : d₁ ∣ q ∧ d₂ ∣ q
      · rw [ite_eq_left (Nat.lcm_dvd hdq.1 hdq.2)]
        have hsimp : ∀ w ∈ Mset, (1 / (q.totient : ℝ) ^ 2) * ind w d₁ d₂ =
            if (d₁ : ℤ) ∣ (w.1.1 : ℤ) - (w.1.2 : ℤ) ∧ (d₂ : ℤ) ∣ (w.2.1 : ℤ) - (w.2.2 : ℤ)
            then (d₁ : ℝ) * (d₂ : ℝ) / (q.totient : ℝ) ^ 2 else 0 := fun w _ ↦ by
          dsimp [ind]
          by_cases hw : (d₁ : ℤ) ∣ (w.1.1 : ℤ) - (w.1.2 : ℤ) ∧ (d₂ : ℤ) ∣ (w.2.1 : ℤ) - (w.2.2 : ℤ)
          · rw [ite_eq_left ⟨⟨hdq.1, hw.1⟩, ⟨hdq.2, hw.2⟩⟩, ite_eq_left hw]; ring
          · rw [ite_eq_right (fun h ↦ hw ⟨h.1.2, h.2.2⟩), ite_eq_right hw, mul_zero]
        rw [sum_congr rfl hsimp, ← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
      · rw [ite_eq_right (mt Nat.lcm_dvd_iff.mp hdq)]
        exact sum_eq_zero fun w _ ↦ by
          dsimp [ind]; rw [ite_eq_right (fun h ↦ hdq ⟨h.1.1, h.2.1⟩), mul_zero]
    exact (mul_le_mul_of_nonneg_left hstep1 (by positivity)).trans_eq hswap_w
  have hsum_q : ∑ q ∈ Icc 1 Q, (1 / (q.totient : ℝ) ^ 2) * ∑ w ∈ Mset, gcdProd q w ≤
      4096 * Real.exp 22 * (B : ℝ) ^ 2 *
        (1 + Real.log (Real.log (Q : ℝ))) ^ 2 * (1 + Real.log (B : ℝ)) ^ 2 := by
    refine (sum_le_sum hquad_q).trans ?_; rw [sum_comm]
    have hswap_q : ∀ d₁ ∈ Icc 1 B, ∑ q ∈ Icc 1 Q, ∑ d₂ ∈ Icc 1 B,
          (if Nat.lcm d₁ d₂ ∣ q then ((d₁ : ℝ) * (d₂ : ℝ) / (q.totient : ℝ) ^ 2) * Qcard d₁ d₂
           else (0 : ℝ)) =
        ∑ d₂ ∈ Icc 1 B, ((d₁ : ℝ) * (d₂ : ℝ)) *
          (∑ q ∈ (Icc 1 Q).filter (Nat.lcm d₁ d₂ ∣ ·), 1 / (q.totient : ℝ) ^ 2) *
          Qcard d₁ d₂ := fun d₁ _ ↦ by
      rw [sum_comm]; refine sum_congr rfl fun d₂ _ ↦ ?_
      rw [← sum_filter, mul_sum, sum_mul]; exact sum_congr rfl fun _ _ ↦ by ring
    rw [sum_congr rfl hswap_q]
    have hbound_d : ∑ d₁ ∈ Icc 1 B, ∑ d₂ ∈ Icc 1 B, ((d₁ : ℝ) * (d₂ : ℝ)) *
          (∑ q ∈ (Icc 1 Q).filter (Nat.lcm d₁ d₂ ∣ ·), 1 / (q.totient : ℝ) ^ 2) * Qcard d₁ d₂ ≤
        (4 * Real.exp 22 * (B : ℝ) ^ 2 * (1 + Real.log (Real.log (Q : ℝ))) ^ 2) *
          ∑ d₁ ∈ Icc 1 B, ∑ d₂ ∈ Icc 1 B,
            ((d₁ : ℝ) * (d₂ : ℝ) / (Nat.lcm d₁ d₂ : ℝ) ^ 2) * vwInner B d₁ d₂ := by
      rw [mul_sum]; refine sum_le_sum fun d₁ hd₁ ↦ ?_
      rw [mul_sum]; refine sum_le_sum fun d₂ hd₂ ↦ ?_
      have hd₁1 : 1 ≤ d₁ := (mem_Icc.mp hd₁).1
      have hd₂1 : 1 ≤ d₂ := (mem_Icc.mp hd₂).1
      have hlcm1 : 1 ≤ Nat.lcm d₁ d₂ := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
      exact (mul_le_mul
        (mul_le_mul_of_nonneg_left (Nat.sum_Icc_dvd_inv_totient_sq_le hQ8 hlcm1) (by positivity))
        (hQcard_le d₁ d₂ hd₁1 hd₂1) (by dsimp [Qcard]; positivity)
        (by positivity)).trans_eq (by ring)
    exact hbound_d.trans ((mul_le_mul_of_nonneg_left (sum_max_sq_lcm_le_two_mul_vw B)
      (by positivity)).trans_eq (by ring))
  have hllQ_le : (1 + Real.log (Real.log (Q : ℝ))) ^ 2 ≤
      4 * (1 + Real.log (Real.log (N : ℝ))) ^ 2 := by
    have hlogQ_ge2 : 2 ≤ Real.log (Q : ℝ) := two_le_log_of_eight_le hQ8
    have hlogQ_le : Real.log (Q : ℝ) ≤ 2 * Real.log (N : ℝ) := by
      simpa [Real.log_pow] using Real.log_le_log (by exact_mod_cast (by omega : 0 < Q)) hQ_le_sq
    have hll_le : Real.log (Real.log (Q : ℝ)) ≤ 1 + Real.log (Real.log (N : ℝ)) :=
      (Real.log_le_log (by linarith) hlogQ_le).trans <|
        (Real.log_mul two_ne_zero hlogN_pos.ne').trans_le (by linarith [Real.log_two_lt_d9])
    have hllN_nn : 0 ≤ Real.log (Real.log (N : ℝ)) := Real.log_nonneg (by linarith)
    exact (pow_le_pow_left₀ (by linarith [Real.log_nonneg (by linarith : 1 ≤ Real.log (Q : ℝ))])
      (by linarith : 1 + Real.log (Real.log (Q : ℝ)) ≤ 2 * (1 + Real.log (Real.log (N : ℝ))))
      2).trans_eq (by ring)
  have hlogB_le : (1 + Real.log (B : ℝ)) ^ 2 ≤ 9 * (Real.log (N : ℝ)) ^ 2 := by
    have hpow_le : M ≤ N :=
      ((Nat.pow_le_pow_right (by decide) hl).trans (Nat.pow_log_le_self 2 (by omega))).trans hRN
    have hB_le_sq : (B : ℝ) ≤ (N : ℝ) ^ 2 := by
      simpa [sq] using (Nat.cast_le (α := ℝ).mpr
        (show B ≤ N * N by dsimp [B]; nlinarith [show 2 ≤ N by omega]))
    have hB1 : 1 ≤ B := by dsimp [B, M]; have := Nat.one_le_pow l 2 (by decide); omega
    have hlogB : Real.log (B : ℝ) ≤ 2 * Real.log (N : ℝ) := by
      simpa [Real.log_pow] using Real.log_le_log (Nat.cast_pos.mpr hB1) hB_le_sq
    exact (pow_le_pow_left₀ (by linarith [Real.log_nonneg (Nat.one_le_cast.mpr hB1)])
      (by linarith : 1 + Real.log (B : ℝ) ≤ 3 * Real.log (N : ℝ)) 2).trans_eq (by ring)
  have hB_eq : (B : ℝ) = 2 * (M : ℝ) := by dsimp [B]; push_cast; ring
  calc ∑ q ∈ Icc 1 Q, ∫ ω, ‖dyadicOffDiag f N l q ω‖ ^ 2 ∂P
      ≤ (1 / ((M : ℝ) ^ 2 * (Real.log (N : ℝ)) ^ 2)) *
          ∑ q ∈ Icc 1 Q, (1 / (q.totient : ℝ) ^ 2) * ∑ w ∈ Mset, gcdProd q w := by
        rw [mul_sum]; refine sum_le_sum fun q hq ↦ ?_
        exact (integral_norm_dyadicOffDiag_sq_le hf hN (mem_Icc.mp hq).1).trans_eq
          (by dsimp [M, B, Mset, gcdProd]; ring)
    _ ≤ (1 / ((M : ℝ) ^ 2 * (Real.log (N : ℝ)) ^ 2)) * (4096 * Real.exp 22 * (B : ℝ) ^ 2 *
          (1 + Real.log (Real.log (Q : ℝ))) ^ 2 * (1 + Real.log (B : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_left hsum_q (by positivity)
    _ ≤ (1 / ((M : ℝ) ^ 2 * (Real.log (N : ℝ)) ^ 2)) * (4096 * Real.exp 22 * (B : ℝ) ^ 2 *
          (4 * (1 + Real.log (Real.log (N : ℝ))) ^ 2) * (9 * (Real.log (N : ℝ)) ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hllQ_le (by positivity))
          hlogB_le (sq_nonneg _) (by positivity)) (by positivity)
    _ = 589824 * Real.exp 22 * (1 + Real.log (Real.log (N : ℝ))) ^ 2 := by
        rw [hB_eq]; field_simp [hM_pos.ne', hlogN_pos.ne']; ring

/-! ### 5. Second-moment Markov inequality, dyadic union bound, and Lemma 2 -/

private lemma measureReal_gt_norm_le_div_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {g : Ω → ℂ} (hg : AEMeasurable g P)
    (hint : Integrable (fun ω ↦ ‖g ω‖ ^ 2) P) {τ : ℝ} (hτ : 0 < τ) :
    P.real {ω | τ < ‖g ω‖} ≤ (∫ ω, ‖g ω‖ ^ 2 ∂P) / τ ^ 2 := by
  have hsq_pos : 0 < τ ^ 2 := sq_pos_of_pos hτ
  have hX_meas : AEMeasurable (fun ω ↦ ENNReal.ofReal (‖g ω‖ ^ 2)) P :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      (((continuous_pow 2).comp continuous_norm).measurable.comp_aemeasurable hg)
  have hsub : {ω | τ < ‖g ω‖} ⊆ {ω | ENNReal.ofReal (τ ^ 2) ≤ ENNReal.ofReal (‖g ω‖ ^ 2)} :=
    fun _ hω ↦ ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hτ.le (le_of_lt hω) 2)
  have hmarkov := mul_meas_ge_le_lintegral₀ hX_meas (ENNReal.ofReal (τ ^ 2))
  rw [(ofReal_integral_eq_lintegral_ofReal hint (ae_of_all P fun _ ↦ sq_nonneg _)).symm] at hmarkov
  have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmarkov
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hsq_pos.le,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _), ← Measure.real] at htoReal
  exact (measureReal_mono hsub).trans ((le_div_iff₀' hsq_pos).mpr htoReal)

private lemma tendsto_one_add_log_log_sq_div_rpow {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N : ℕ ↦ (1 + Real.log (Real.log (N : ℝ))) ^ 2 / (Real.log (N : ℝ)) ^ (2 * ε))
      atTop (nhds 0) := by
  have h1 : Tendsto (fun y : ℝ ↦ (1 : ℝ) / y ^ ε) atTop (nhds 0) :=
    ((tendsto_rpow_atTop hε).inv_tendsto_atTop).congr (fun y ↦ (one_div (y ^ ε)).symm)
  have h2 : Tendsto (fun y : ℝ ↦ Real.log y / y ^ ε) atTop (nhds 0) :=
    (isLittleO_log_rpow_atTop hε).tendsto_div_nhds_zero
  have hsq : Tendsto (fun y : ℝ ↦ ((1 + Real.log y) / y ^ ε) ^ 2) atTop (nhds 0) := by
    simpa using (show Tendsto (fun y : ℝ ↦ (1 + Real.log y) / y ^ ε) atTop (nhds 0) by
      simpa [add_div] using h1.add h2).pow 2
  have hev : (fun y : ℝ ↦ ((1 + Real.log y) / y ^ ε) ^ 2) =ᶠ[atTop]
      fun y : ℝ ↦ (1 + Real.log y) ^ 2 / y ^ (2 * ε) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    rw [div_pow, ← Real.rpow_natCast (y ^ ε) 2, ← Real.rpow_mul hy.le]; ring_nf
  exact (hsq.congr' hev).comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

/-- **Lemma 2** (`\label{l:novariation}`, `main.tex:284-287, 322-362`):
for any Steinhaus random multiplicative function $f$, there exists an absolute constant $C > 0$
such that for every $\varepsilon > 0$,
$$\mathbb{P}\!\left(\max_{1 \le q \le \lfloor 4\pi \sqrt{N}\rfloor}
  \mathrm{noVariationSum}(f, N, q) \le C (\log N)^{3/2 + \varepsilon}\right) \to 1$$
as $N \to \infty$. -/
theorem lemma_no_variation {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : ℕ → Ω → ℂ} (hf : IsSteinhausRMF f P) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε →
      Tendsto (fun N : ℕ ↦ P.real {ω |
        maxNoVariation f N ω ≤ C * (Real.log (N : ℝ)) ^ ((3 : ℝ) / 2 + ε)}) atTop (nhds 1) := by
  refine ⟨3, by norm_num, fun ε hε ↦ ?_⟩
  let C₀ : ℝ := 589824 * Real.exp 22
  let err (N : ℕ) : ℝ :=
    27 * C₀ * ((1 + Real.log (Real.log (N : ℝ))) ^ 2 / (Real.log (N : ℝ)) ^ (2 * ε))
  have herr_tendsto : Tendsto err atTop (nhds 0) := by
    simpa [err, mul_zero] using (tendsto_one_add_log_log_sq_div_rpow hε).const_mul (27 * C₀)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using tendsto_const_nhds.sub herr_tendsto) tendsto_const_nhds ?_
    (Eventually.of_forall fun _ ↦ (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
  filter_upwards [eventually_ge_atTop 16] with N hN
  obtain ⟨_, _, hlogN, _, _, hK_le⟩ := scale_bounds_of_sixteen_le hN
  have hN1 : 1 ≤ N := by omega
  let R := ⌊(N : ℝ) ^ (0.2 : ℝ)⌋₊; let Q := ⌊4 * Real.pi * Real.sqrt (N : ℝ)⌋₊
  let K : ℕ := Nat.log 2 R + 1; let L : ℝ := Real.log (N : ℝ)
  let τ : ℝ := L ^ ((3 : ℝ) / 2 + ε) / (K : ℝ)
  have hL_pos : 0 < L := by dsimp [L]; linarith
  have hL1 : 1 ≤ L := by dsimp [L]; linarith
  have hK_pos : (0 : ℝ) < (K : ℝ) := by dsimp [K]; positivity
  have hτ_pos : 0 < τ := div_pos (Real.rpow_pos_of_pos hL_pos _) hK_pos
  let Good : Set Ω := {ω | maxNoVariation f N ω ≤ 3 * L ^ ((3 : ℝ) / 2 + ε)}
  have hGood_null : NullMeasurableSet Good P :=
    (aemeasurable_maxNoVariation hf.aemeasurable hN1).nullMeasurable measurableSet_Iic
  let UnitCompl : Set Ω := {ω | ∃ m ∈ Icc 1 R, ‖f m ω‖ ≠ 1}
  have hUnitCompl_zero : P.real UnitCompl = 0 := by
    have hae : ∀ᵐ ω ∂P, ∀ m ∈ Icc 1 R, ‖f m ω‖ = 1 :=
      (ae_ball_iff (Icc 1 R).countable_toSet).mpr fun m hm ↦ hf.ae_norm_eq_one (mem_Icc.mp hm).1
    have hP0 : P UnitCompl = 0 := by
      rw [ae_iff] at hae; refine measure_mono_null (fun ω hω ↦ ?_) hae
      intro h_all; rcases hω with ⟨m, hm, hne⟩; exact hne (h_all m hm)
    simp [Measure.real, hP0]
  let BadOff : Set Ω := ⋃ l ∈ range K, ⋃ q ∈ Icc 1 Q, {ω | τ < ‖dyadicOffDiag f N l q ω‖}
  have hcompl_sub : Goodᶜ ⊆ UnitCompl ∪ BadOff := by
    intro ω hω; by_cases hunit : ∀ m ∈ Icc 1 R, ‖f m ω‖ = 1
    · right; by_contra hnot_bad
      simp only [BadOff, Set.mem_iUnion, exists_prop, not_exists, not_and] at hnot_bad
      apply hω; rw [Set.mem_ofPred_eq, maxNoVariation_le_iff f hN1 ω]; intro q hq
      have hsum_off : ∑ l ∈ range K, ‖dyadicOffDiag f N l q ω‖ ≤ L ^ ((3 : ℝ) / 2 + ε) := by
        calc ∑ l ∈ range K, ‖dyadicOffDiag f N l q ω‖
            ≤ ∑ _l ∈ range K, τ := sum_le_sum fun l hl ↦ le_of_not_gt (hnot_bad l hl q hq)
          _ = (K : ℝ) * τ := by rw [sum_const, card_range, nsmul_eq_mul]
          _ = L ^ ((3 : ℝ) / 2 + ε) := mul_div_cancel₀ _ hK_pos.ne'
      have hrpow_ge1 : 1 ≤ L ^ ((3 : ℝ) / 2 + ε) := Real.one_le_rpow hL1 (by linarith)
      have hbase := noVariationSum_le_two_add_sum_norm_dyadicOffDiag f hN (mem_Icc.mp hq).1 hunit
      dsimp [K, R] at hsum_off ⊢; linarith
    · left; push Not at hunit; exact hunit
  have hBad_le : P.real BadOff ≤ err N := by
    calc P.real BadOff
        ≤ ∑ l ∈ range K, ∑ q ∈ Icc 1 Q, P.real {ω | τ < ‖dyadicOffDiag f N l q ω‖} :=
          (measureReal_biUnion_finset_le _ _).trans
            (sum_le_sum fun _ _ ↦ measureReal_biUnion_finset_le _ _)
      _ ≤ ∑ l ∈ range K, ∑ q ∈ Icc 1 Q, (∫ ω, ‖dyadicOffDiag f N l q ω‖ ^ 2 ∂P) / τ ^ 2 :=
          sum_le_sum fun l _ ↦ sum_le_sum fun q _ ↦
            measureReal_gt_norm_le_div_sq (aemeasurable_dyadicOffDiag hf N l q)
              (integrable_norm_dyadicOffDiag_sq hf N l q) hτ_pos
      _ ≤ ∑ _l ∈ range K, (C₀ * (1 + Real.log (Real.log (N : ℝ))) ^ 2) / τ ^ 2 :=
          sum_le_sum fun l hl ↦ (sum_div _ _ _).symm.trans_le <| div_le_div_of_nonneg_right
            (sum_Icc_integral_norm_dyadicOffDiag_sq_le hf hN
              (Nat.lt_succ_iff.mp (mem_range.mp hl))) (sq_nonneg _)
      _ = (K : ℝ) ^ 3 * C₀ * (1 + Real.log (Real.log (N : ℝ))) ^ 2 /
            (L ^ ((3 : ℝ) / 2 + ε)) ^ 2 := by
          rw [sum_const, card_range, nsmul_eq_mul]; dsimp [τ]
          field_simp [hK_pos.ne', (Real.rpow_pos_of_pos hL_pos ((3 : ℝ) / 2 + ε)).ne']
      _ ≤ (3 * L) ^ 3 * C₀ * (1 + Real.log (Real.log (N : ℝ))) ^ 2 /
            (L ^ ((3 : ℝ) / 2 + ε)) ^ 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hK_pos.le hK_le 3)
              (by dsimp [C₀]; positivity)) (sq_nonneg _)) (sq_nonneg _)
      _ = err N := by
          have hrpow_sq : (L ^ ((3 : ℝ) / 2 + ε)) ^ 2 = L ^ 3 * L ^ (2 * ε) := by
            rw [← Real.rpow_natCast (L ^ _) 2, ← Real.rpow_mul hL_pos.le,
              show ((3 : ℝ) / 2 + ε) * ((2 : ℕ) : ℝ) = (3 : ℝ) + 2 * ε by push_cast; ring,
              Real.rpow_add hL_pos, Real.rpow_ofNat]
          rw [hrpow_sq]; dsimp [err, L]
          field_simp [hL_pos.ne', (Real.rpow_pos_of_pos hL_pos (2 * ε)).ne']; ring
  have hcompl_le : P.real Goodᶜ ≤ err N :=
    (measureReal_mono hcompl_sub).trans
      ((measureReal_union_le _ _).trans (by rw [hUnitCompl_zero, zero_add]; exact hBad_le))
  linarith [probReal_compl_eq_one_sub₀ hGood_null]

end Papers.arxiv_2401_16256
