module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayar Karmakar, Moumanti Podder, Souvik
   Roy, Soumyarup Sadhukhan, "Percolation games on rooted, edge-weighted random trees",
   arXiv:2406.00831, https://arxiv.org/abs/2406.00831v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_00831.KappaThreeSpecial2

/-!
# Counterexample to the Printed Derivative Bound in `Theorem~\ref{thm:kappa=3_special}`(2)

This module constructs a genuine probability measure
$\chi = 0.001\,\delta_{64} + 0.999\,\delta_{512 \times 10^9}$ on $\mathbb{N}$ and edge-weight
parameters $p_1 = 3 / 1024000000000$, $p_{-1} = 1 - p_1$, $p_0 = 0$ demonstrating that the printed
derivative inequality
$$p_{-1}(1 - p_{-1}) G'[1 - (1 - p_{-1})G(p_{-1})] G'[p_{-1}\{1 - G(p_{-1})\}] < 1$$
in `Theorem~\ref{thm:kappa=3_special}` part `(2)` (`\eqref{Lipschitz_cond}`) of `arXiv:2406.00831v1`
holds while both $b^{[2]} \circ a^{[2]}$ and $b \circ a^{[2]} \circ b$ admit multiple fixed points
in $[0, 1]$ and $d_{i,j} > 0$ for every $(i, j) \in \{1, 2\}^2$.

## Main declarations

- `Papers.arxiv_2406_00831.thm_kappa3_special_part2_counterexample`

## Source correspondence

- `arXiv:2406.00831v1` §4 (`Theorem~\ref{thm:kappa=3_special}` part 2) and §6.7.4
  (`\eqref{Lipschitz_cond}`).

## Formalization Notes

See `README.md#formalization-notes` for details of the domain mismatch on the inner steps of
$b^{[2]} \circ a^{[2]}$ and the sharp repair `thm_kappa3_special_part2_repaired`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory Topology

namespace Papers.arxiv_2406_00831

section Part2Counterexample

private lemma one_sub_mul_le_pow_nat {u : ℝ} (_hu0 : 0 ≤ u) (hu1 : u ≤ 1) (n : ℕ) :
    1 - (n : ℝ) * u ≤ (1 - u) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h1mu : 0 ≤ 1 - u := by linarith
    have hmul : (1 - (k : ℝ) * u) * (1 - u) ≤ (1 - u) ^ k * (1 - u) :=
      mul_le_mul_of_nonneg_right ih h1mu
    have hexp : 1 - ((k + 1 : ℕ) : ℝ) * u ≤ (1 - (k : ℝ) * u) * (1 - u) := by
      push_cast
      nlinarith [sq_nonneg u, Nat.cast_nonneg (α := ℝ) k]
    simpa [pow_succ] using hexp.trans hmul

private lemma one_add_mul_le_pow_nat {u : ℝ} (hu0 : 0 ≤ u) (n : ℕ) :
    1 + (n : ℝ) * u ≤ (1 + u) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h1pu : 0 ≤ 1 + u := by linarith
    have hmul : (1 + (k : ℝ) * u) * (1 + u) ≤ (1 + u) ^ k * (1 + u) :=
      mul_le_mul_of_nonneg_right ih h1pu
    have hexp : 1 + ((k + 1 : ℕ) : ℝ) * u ≤ (1 + (k : ℝ) * u) * (1 + u) := by
      push_cast
      nlinarith [sq_nonneg u, Nat.cast_nonneg (α := ℝ) k]
    simpa [pow_succ] using hexp.trans hmul

private lemma pow_one_sub_le_inv_one_add_mul {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (n : ℕ) :
    (1 - u) ^ n ≤ 1 / (1 + (n : ℝ) * u) := by
  have h1pu_pos : 0 < 1 + u := by linarith
  have h1nu_pos : 0 < 1 + (n : ℝ) * u := by positivity
  have hstep : 1 - u ≤ 1 / (1 + u) := by
    rw [le_div_iff₀ h1pu_pos]
    nlinarith [sq_nonneg u]
  have hpow : (1 - u) ^ n ≤ (1 / (1 + u)) ^ n :=
    pow_le_pow_left₀ (by linarith) hstep n
  rw [one_div_pow] at hpow
  exact hpow.trans (one_div_le_one_div_of_le h1nu_pos (one_add_mul_le_pow_nat hu0 n))

private lemma pow64_ge {x a1 a2 a3 a4 a5 a6 : ℝ} (_h0 : 0 ≤ x)
    (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (ha3 : 0 ≤ a3) (ha4 : 0 ≤ a4) (ha5 : 0 ≤ a5)
    (s1 : a1 ≤ x ^ 2) (s2 : a2 ≤ a1 ^ 2) (s3 : a3 ≤ a2 ^ 2)
    (s4 : a4 ≤ a3 ^ 2) (s5 : a5 ≤ a4 ^ 2) (s6 : a6 ≤ a5 ^ 2) :
    a6 ≤ x ^ 64 := by
  have p2 : a1 ≤ x ^ 2 := s1
  have p4 : a2 ≤ x ^ 4 := s2.trans ((pow_le_pow_left₀ ha1 p2 2).trans_eq (by ring))
  have p8 : a3 ≤ x ^ 8 := s3.trans ((pow_le_pow_left₀ ha2 p4 2).trans_eq (by ring))
  have p16 : a4 ≤ x ^ 16 := s4.trans ((pow_le_pow_left₀ ha3 p8 2).trans_eq (by ring))
  have p32 : a5 ≤ x ^ 32 := s5.trans ((pow_le_pow_left₀ ha4 p16 2).trans_eq (by ring))
  exact s6.trans ((pow_le_pow_left₀ ha5 p32 2).trans_eq (by ring))

private lemma pow64_le {x a1 a2 a3 a4 a5 a6 : ℝ} (_hx : 0 ≤ x)
    (s1 : x ^ 2 ≤ a1) (s2 : a1 ^ 2 ≤ a2) (s3 : a2 ^ 2 ≤ a3)
    (s4 : a3 ^ 2 ≤ a4) (s5 : a4 ^ 2 ≤ a5) (s6 : a5 ^ 2 ≤ a6) :
    x ^ 64 ≤ a6 := by
  have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
  have ha1 : 0 ≤ a1 := hx2.trans s1
  have ha2 : 0 ≤ a2 := (sq_nonneg a1).trans s2
  have ha3 : 0 ≤ a3 := (sq_nonneg a2).trans s3
  have ha4 : 0 ≤ a4 := (sq_nonneg a3).trans s4
  have p4 : x ^ 4 ≤ a2 := (show x ^ 4 = (x ^ 2) ^ 2 by ring) ▸ (pow_le_pow_left₀ hx2 s1 2).trans s2
  have p8 : x ^ 8 ≤ a3 :=
    (show x ^ 8 = (x ^ 4) ^ 2 by ring) ▸ (pow_le_pow_left₀ (by positivity) p4 2).trans s3
  have p16 : x ^ 16 ≤ a4 :=
    (show x ^ 16 = (x ^ 8) ^ 2 by ring) ▸ (pow_le_pow_left₀ (by positivity) p8 2).trans s4
  have p32 : x ^ 32 ≤ a5 :=
    (show x ^ 32 = (x ^ 16) ^ 2 by ring) ▸ (pow_le_pow_left₀ (by positivity) p16 2).trans s5
  exact (show x ^ 64 = (x ^ 32) ^ 2 by ring) ▸ (pow_le_pow_left₀ (by positivity) p32 2).trans s6

/-- Intermediate exponent $8 \times 10^9$, marked `@[irreducible]` to prevent kernel `pow`
unfolding during unification. -/
@[irreducible] private def midDeg : ℕ := 8000000000

/-- Large atom location $512 \times 10^9 = 8 \times 10^9 \times 64$, marked `@[irreducible]` so
arithmetic tactics never attempt unary/bignum `Nat.pow` evaluation at exponent $512 \times 10^9$. -/
@[irreducible] private def bigDeg : ℕ := 512000000000

/-- Predecessor $512 \times 10^9 - 1$ of `bigDeg`. -/
@[irreducible] private def bigDegPred : ℕ := 511999999999

private lemma midDeg_cast : (midDeg : ℝ) = 8000000000 := by
  unfold midDeg; norm_num

private lemma bigDeg_eq_mul : bigDeg = midDeg * 64 := by
  unfold bigDeg midDeg; norm_num

private lemma bigDeg_ne_zero : bigDeg ≠ 0 := by
  unfold bigDeg; omega

private lemma bigDeg_sub_one : bigDeg - 1 = bigDegPred := by
  unfold bigDeg bigDegPred; omega

private lemma bigDeg_cast : (bigDeg : ℝ) = 512000000000 := by
  unfold bigDeg; norm_num

private lemma le_bigDeg : 128 ≤ bigDeg := by
  unfold bigDeg; omega

private lemma le_bigDegPred : 128 ≤ bigDegPred := by
  unfold bigDegPred; omega

private lemma pow_512e9_ge {u b a1 a2 a3 a4 a5 a6 : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hb0 : 0 ≤ b) (hb : b ≤ 1 - (8000000000 : ℝ) * u)
    (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (ha3 : 0 ≤ a3) (ha4 : 0 ≤ a4) (ha5 : 0 ≤ a5)
    (s1 : a1 ≤ b ^ 2) (s2 : a2 ≤ a1 ^ 2) (s3 : a3 ≤ a2 ^ 2)
    (s4 : a4 ≤ a3 ^ 2) (s5 : a5 ≤ a4 ^ 2) (s6 : a6 ≤ a5 ^ 2) :
    a6 ≤ (1 - u) ^ bigDeg := by
  have hbern : 1 - (8000000000 : ℝ) * u ≤ (1 - u) ^ midDeg := by
    simpa only [midDeg_cast] using one_sub_mul_le_pow_nat hu0 hu1 midDeg
  have hstep : b ≤ (1 - u) ^ midDeg := hb.trans hbern
  have h64 : a6 ≤ b ^ 64 := pow64_ge hb0 ha1 ha2 ha3 ha4 ha5 s1 s2 s3 s4 s5 s6
  have hpow : b ^ 64 ≤ ((1 - u) ^ midDeg) ^ 64 := pow_le_pow_left₀ hb0 hstep 64
  rw [← pow_mul, ← bigDeg_eq_mul] at hpow
  exact h64.trans hpow

private lemma pow_512e9_le {u b a1 a2 a3 a4 a5 a6 : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hb : 1 / (1 + (8000000000 : ℝ) * u) ≤ b)
    (s1 : b ^ 2 ≤ a1) (s2 : a1 ^ 2 ≤ a2) (s3 : a2 ^ 2 ≤ a3)
    (s4 : a3 ^ 2 ≤ a4) (s5 : a4 ^ 2 ≤ a5) (s6 : a5 ^ 2 ≤ a6) :
    (1 - u) ^ bigDeg ≤ a6 := by
  have hinv : (1 - u) ^ midDeg ≤ 1 / (1 + (8000000000 : ℝ) * u) := by
    simpa only [midDeg_cast] using pow_one_sub_le_inv_one_add_mul hu0 hu1 midDeg
  have hstep : (1 - u) ^ midDeg ≤ b := hinv.trans hb
  have h0 : 0 ≤ (1 - u) ^ midDeg := pow_nonneg (by linarith) _
  have hb0 : 0 ≤ b := h0.trans hstep
  have hpow : ((1 - u) ^ midDeg) ^ 64 ≤ b ^ 64 := pow_le_pow_left₀ h0 hstep 64
  rw [← pow_mul, ← bigDeg_eq_mul] at hpow
  exact hpow.trans (pow64_le hb0 s1 s2 s3 s4 s5 s6)

/-- Two-atom offspring distribution $\chi = 0.001\,\delta_{64} + 0.999\,\delta_{512\times 10^9}$. -/
private def counterexampleChi : Measure ℕ :=
  ENNReal.ofReal (1 / 1000) • Measure.dirac 64 +
    ENNReal.ofReal (999 / 1000) • Measure.dirac bigDeg

private lemma isProbabilityMeasure_counterexampleChi :
    IsProbabilityMeasure counterexampleChi := by
  refine ⟨?_⟩
  simp only [counterexampleChi, add_apply, smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
    mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

private lemma pgf_counterexampleChi (t : ℝ) :
    TauCeti.Probability.pgf id counterexampleChi t =
      (1 / 1000 : ℝ) * t ^ 64 + (999 / 1000 : ℝ) * t ^ bigDeg := by
  rw [TauCeti.Probability.pgf_def]
  simp only [id_eq, counterexampleChi]
  have hi1 : Integrable (fun k : ℕ ↦ t ^ k)
      (ENNReal.ofReal (1 / 1000) • Measure.dirac 64) :=
    (integrable_dirac (a := 64) (f := fun k : ℕ ↦ t ^ k) (by simp)).smul_measure
      ENNReal.ofReal_ne_top
  have hi2 : Integrable (fun k : ℕ ↦ t ^ k)
      (ENNReal.ofReal (999 / 1000) • Measure.dirac bigDeg) :=
    (integrable_dirac (a := bigDeg) (f := fun k : ℕ ↦ t ^ k) (by simp)).smul_measure
      ENNReal.ofReal_ne_top
  rw [integral_add_measure hi1 hi2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, ENNReal.toReal_ofReal (by norm_num),
    ENNReal.toReal_ofReal (by norm_num)]
  simp [smul_eq_mul]

private lemma derivWithin_pgf_counterexampleChi {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    derivWithin (TauCeti.Probability.pgf id counterexampleChi) (Icc (0 : ℝ) 1) t =
      (1 / 1000 : ℝ) * 64 * t ^ 63 + (999 / 1000 : ℝ) * 512000000000 * t ^ bigDegPred := by
  have heq : TauCeti.Probability.pgf id counterexampleChi =
      fun x : ℝ ↦ (1 / 1000 : ℝ) * x ^ 64 + (999 / 1000 : ℝ) * x ^ bigDeg :=
    funext pgf_counterexampleChi
  have hd1 : HasDerivAt (fun x : ℝ ↦ (1 / 1000 : ℝ) * x ^ 64)
      ((1 / 1000 : ℝ) * ((64 : ℕ) * t ^ (64 - 1))) t :=
    (hasDerivAt_pow 64 t).const_mul (1 / 1000 : ℝ)
  have hd2 : HasDerivAt (fun x : ℝ ↦ (999 / 1000 : ℝ) * x ^ bigDeg)
      ((999 / 1000 : ℝ) * ((bigDeg : ℝ) * t ^ (bigDeg - 1))) t :=
    (hasDerivAt_pow bigDeg t).const_mul (999 / 1000 : ℝ)
  rw [heq]
  refine ((hd1.add hd2).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)).trans ?_
  have h1 : (64 - 1 : ℕ) = 63 := by omega
  rw [h1, bigDeg_sub_one, bigDeg_cast]
  simp only [Nat.cast_ofNat, mul_assoc]

private lemma pgf_counterexampleChi_ge {t c1 c2 c : ℝ}
    (h1 : c1 ≤ t ^ 64) (h2 : c2 ≤ t ^ bigDeg)
    (hc : c ≤ (1 / 1000) * c1 + (999 / 1000) * c2) :
    c ≤ TauCeti.Probability.pgf id counterexampleChi t := by
  rw [pgf_counterexampleChi]
  generalize t ^ 64 = A at h1 ⊢
  generalize t ^ bigDeg = B at h2 ⊢
  linarith

private lemma pgf_counterexampleChi_le {t c1 c2 c : ℝ}
    (h1 : t ^ 64 ≤ c1) (h2 : t ^ bigDeg ≤ c2)
    (hc : (1 / 1000) * c1 + (999 / 1000) * c2 ≤ c) :
    TauCeti.Probability.pgf id counterexampleChi t ≤ c := by
  rw [pgf_counterexampleChi]
  generalize t ^ 64 = A at h1 ⊢
  generalize t ^ bigDeg = B at h2 ⊢
  linarith

private lemma derivWithin_pgf_counterexampleChi_le {t c1 c2 c : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h1 : t ^ 63 ≤ c1) (h2 : t ^ bigDegPred ≤ c2)
    (hc : (1 / 1000 : ℝ) * 64 * c1 + (999 / 1000 : ℝ) * 512000000000 * c2 ≤ c) :
    derivWithin (TauCeti.Probability.pgf id counterexampleChi) (Icc (0 : ℝ) 1) t ≤ c := by
  rw [derivWithin_pgf_counterexampleChi ht]
  generalize t ^ 63 = A at h1 ⊢
  generalize t ^ bigDegPred = B at h2 ⊢
  linarith

private lemma counterexample_F_lt_quarter :
    let p1 : ℝ := 3 / 1024000000000
    let pm1 : ℝ := 1 - p1
    ((kappa3b counterexampleChi p1)^[2] ∘ (kappa3a counterexampleChi pm1)^[2]) (1 / 4) <
      1 / 4 := by
  intro p1 pm1
  have := isProbabilityMeasure_counterexampleChi
  have hpm1_0 : 0 ≤ pm1 := by dsimp [pm1, p1]; norm_num
  have hpm1_1 : pm1 ≤ 1 := by dsimp [pm1, p1]; norm_num
  have hp1_0 : 0 ≤ p1 := by dsimp [p1]; norm_num
  have hp1_1 : p1 ≤ 1 := by dsimp [p1]; norm_num
  let y1 := kappa3a counterexampleChi pm1 (1 / 4)
  let y2 := kappa3a counterexampleChi pm1 y1
  let y3 := kappa3b counterexampleChi p1 y2
  have hy1_mem : y1 ∈ Icc (0 : ℝ) 1 := kappa3a_mapsTo _ hpm1_0 hpm1_1 (by norm_num)
  have hy2_mem : y2 ∈ Icc (0 : ℝ) 1 := kappa3a_mapsTo _ hpm1_0 hpm1_1 hy1_mem
  have hy3_mem : y3 ∈ Icc (0 : ℝ) 1 := kappa3b_mapsTo _ hp1_0 hp1_1 hy2_mem
  have hy1_lo : (8 : ℝ) / 1000000000000 ≤ y1 := by
    have hbase : (749 : ℝ) / 1000 ≤ pm1 - pm1 * (1 / 4) := by dsimp [pm1, p1]; norm_num
    have h64 : (9 : ℝ) / 1000000000 ≤ (pm1 - pm1 * (1 / 4)) ^ 64 :=
      (pow64_ge (a1 := 561001 / 1000000) (a2 := 157361061 / 500000000)
        (a3 := 49525007 / 500000000) (a4 := 1962181 / 200000000) (a5 := 96253 / 1000000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans
        (pow_le_pow_left₀ (by norm_num) hbase 64)
    have hd2_0 : 0 ≤ (pm1 - pm1 * (1 / 4)) ^ bigDeg :=
      pow_nonneg (by dsimp [pm1, p1]; norm_num) _
    dsimp only [y1]
    rw [kappa3a_apply]
    exact pgf_counterexampleChi_ge h64 hd2_0 (by norm_num)
  have hy2_hi : y2 ≤ 201 / 10000 := by
    have hmono : y2 ≤ TauCeti.Probability.pgf id counterexampleChi (1 - 8 / 1000000000000) := by
      dsimp only [y2]
      rw [kappa3a_apply]
      refine monotoneOn_pgf_Icc _ ⟨by nlinarith [hy1_mem.1, hy1_mem.2],
        by nlinarith [hy1_mem.1, hy1_mem.2]⟩ (by norm_num) ?_
      dsimp [pm1, p1]
      nlinarith [hy1_lo]
    have hd2 : (1 - (8 : ℝ) / 1000000000000) ^ bigDeg ≤ 191 / 10000 :=
      pow_512e9_le (u := 8 / 1000000000000) (b := 9399 / 10000)
        (a1 := 1767 / 2000) (a2 := 3903 / 5000) (a3 := 3047 / 5000)
        (a4 := 1857 / 5000) (a5 := 69 / 500)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
    have hd1 : (1 - (8 : ℝ) / 1000000000000) ^ 64 ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    exact hmono.trans (pgf_counterexampleChi_le hd1 hd2 (by norm_num))
  have hy3_lo : (1209 : ℝ) / 1250 ≤ y3 := by
    have hmono : TauCeti.Probability.pgf id counterexampleChi (1 - p1 * (201 / 10000)) ≤ y3 := by
      dsimp only [y3]
      rw [kappa3b_apply]
      refine monotoneOn_pgf_Icc _ (by dsimp [p1]; norm_num)
        ⟨by nlinarith [hy2_mem.1, hy2_mem.2], by nlinarith [hy2_mem.1, hy2_mem.2]⟩ ?_
      nlinarith [hy2_hi, hp1_0]
    have hd2 : (4841 : ℝ) / 5000 ≤ (1 - p1 * (201 / 10000)) ^ bigDeg :=
      pow_512e9_ge (u := p1 * (201 / 10000)) (b := 1999 / 2000)
        (a1 := 999 / 1000) (a2 := 499 / 500) (a3 := 249 / 250)
        (a4 := 124 / 125) (a5 := 123 / 125)
        (by dsimp [p1]; norm_num) (by dsimp [p1]; norm_num) (by norm_num)
        (by dsimp [p1]; norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)
    have hd1 : 0 ≤ (1 - p1 * (201 / 10000)) ^ 64 := pow_nonneg (by dsimp [p1]; norm_num) _
    exact (pgf_counterexampleChi_ge hd1 hd2 (by norm_num)).trans hmono
  have hF_hi : kappa3b counterexampleChi p1 y3 ≤ 6019 / 25000 := by
    have hmono : kappa3b counterexampleChi p1 y3 ≤
        TauCeti.Probability.pgf id counterexampleChi (1 - p1 * (1209 / 1250)) := by
      rw [kappa3b_apply]
      refine monotoneOn_pgf_Icc _ ⟨by nlinarith [hy3_mem.1, hy3_mem.2],
        by nlinarith [hy3_mem.1, hy3_mem.2]⟩ (by dsimp [p1]; norm_num) ?_
      nlinarith [hy3_lo, hp1_0]
    have hd2 : (1 - p1 * (1209 / 1250)) ^ bigDeg ≤ 6 / 25 :=
      pow_512e9_le (u := p1 * (1209 / 1250)) (b := 9779 / 10000)
        (a1 := 9563 / 10000) (a2 := 4573 / 5000) (a3 := 1673 / 2000)
        (a4 := 3499 / 5000) (a5 := 2449 / 5000)
        (by dsimp [p1]; norm_num) (by dsimp [p1]; norm_num) (by dsimp [p1]; norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hd1 : (1 - p1 * (1209 / 1250)) ^ 64 ≤ 1 :=
      pow_le_one₀ (by dsimp [p1]; norm_num) (by dsimp [p1]; norm_num)
    exact hmono.trans (pgf_counterexampleChi_le hd1 hd2 (by norm_num))
  simp only [Function.comp_apply, Function.iterate_succ, Function.iterate_zero, id_eq]
  change kappa3b counterexampleChi p1 y3 < 1 / 4
  linarith

private lemma counterexample_F_gt_three_tenths :
    let p1 : ℝ := 3 / 1024000000000
    let pm1 : ℝ := 1 - p1
    (3 : ℝ) / 10 <
      ((kappa3b counterexampleChi p1)^[2] ∘ (kappa3a counterexampleChi pm1)^[2]) (3 / 10) := by
  intro p1 pm1
  have := isProbabilityMeasure_counterexampleChi
  have hpm1_0 : 0 ≤ pm1 := by dsimp [pm1, p1]; norm_num
  have hpm1_1 : pm1 ≤ 1 := by dsimp [pm1, p1]; norm_num
  have hp1_0 : 0 ≤ p1 := by dsimp [p1]; norm_num
  have hp1_1 : p1 ≤ 1 := by dsimp [p1]; norm_num
  let z1 := kappa3a counterexampleChi pm1 (3 / 10)
  let z2 := kappa3a counterexampleChi pm1 z1
  let z3 := kappa3b counterexampleChi p1 z2
  have hz1_mem : z1 ∈ Icc (0 : ℝ) 1 := kappa3a_mapsTo _ hpm1_0 hpm1_1 (by norm_num)
  have hz2_mem : z2 ∈ Icc (0 : ℝ) 1 := kappa3a_mapsTo _ hpm1_0 hpm1_1 hz1_mem
  have hz3_mem : z3 ∈ Icc (0 : ℝ) 1 := kappa3b_mapsTo _ hp1_0 hp1_1 hz2_mem
  have hz1_hi : z1 ≤ 1 / 5000000000000 := by
    have hmono : z1 ≤ TauCeti.Probability.pgf id counterexampleChi (7 / 10) := by
      dsimp only [z1]
      rw [kappa3a_apply]
      exact monotoneOn_pgf_Icc _ (by dsimp [pm1, p1]; norm_num) (by norm_num)
        (by dsimp [pm1, p1]; norm_num)
    have h64 : (7 / 10 : ℝ) ^ 64 ≤ 13 / 100000000000 :=
      pow64_le (a1 := 49 / 100) (a2 := 2401 / 10000) (a3 := 5764801 / 100000000)
        (a4 := 166164653 / 50000000000) (a5 := 276107 / 25000000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)
    have hd2 : (7 / 10 : ℝ) ^ bigDeg ≤ (13 / 100000000000 : ℝ) ^ 2 := by
      have hd2' : (7 / 10 : ℝ) ^ bigDeg ≤ ((7 / 10 : ℝ) ^ 64) ^ 2 := by
        rw [← pow_mul]
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) le_bigDeg
      exact hd2'.trans (pow_le_pow_left₀ (pow_nonneg (by norm_num) _) h64 2)
    exact hmono.trans (pgf_counterexampleChi_le h64 hd2 (by norm_num))
  have hz2_lo : (489 : ℝ) / 2500 ≤ z2 := by
    let u2 : ℝ := 1 / 5000000000000 + p1
    have hmono : TauCeti.Probability.pgf id counterexampleChi (1 - u2) ≤ z2 := by
      dsimp only [z2]
      rw [kappa3a_apply]
      refine monotoneOn_pgf_Icc _ (by dsimp [u2, p1]; norm_num)
        ⟨by nlinarith [hz1_mem.1, hz1_mem.2], by nlinarith [hz1_mem.1, hz1_mem.2]⟩ ?_
      dsimp [u2, pm1, p1]
      nlinarith [hz1_hi, hz1_mem.1]
    have hd2 : (979 : ℝ) / 5000 ≤ (1 - u2) ^ bigDeg :=
      pow_512e9_ge (u := u2) (b := 9749 / 10000)
        (a1 := 594 / 625) (a2 := 1129 / 1250) (a3 := 8157 / 10000)
        (a4 := 6653 / 10000) (a5 := 2213 / 5000)
        (by dsimp [u2, p1]; norm_num) (by dsimp [u2, p1]; norm_num) (by norm_num)
        (by dsimp [u2, p1]; norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)
    have hd1 : 0 ≤ (1 - u2) ^ 64 := pow_nonneg (by dsimp [u2, p1]; norm_num) _
    exact (pgf_counterexampleChi_ge hd1 hd2 (by norm_num)).trans hmono
  have hz3_hi : z3 ≤ 7527 / 10000 := by
    have hmono : z3 ≤ TauCeti.Probability.pgf id counterexampleChi (1 - p1 * (489 / 2500)) := by
      dsimp only [z3]
      rw [kappa3b_apply]
      refine monotoneOn_pgf_Icc _ ⟨by nlinarith [hz2_mem.1, hz2_mem.2],
        by nlinarith [hz2_mem.1, hz2_mem.2]⟩ (by dsimp [p1]; norm_num) ?_
      nlinarith [hz2_lo, hp1_0]
    have hd2 : (1 - p1 * (489 / 2500)) ^ bigDeg ≤ 1881 / 2500 :=
      pow_512e9_le (u := p1 * (489 / 2500)) (b := 1991 / 2000)
        (a1 := 9911 / 10000) (a2 := 9823 / 10000) (a3 := 193 / 200)
        (a4 := 9313 / 10000) (a5 := 4337 / 5000)
        (by dsimp [p1]; norm_num) (by dsimp [p1]; norm_num) (by dsimp [p1]; norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hd1 : (1 - p1 * (489 / 2500)) ^ 64 ≤ 1 :=
      pow_le_one₀ (by dsimp [p1]; norm_num) (by dsimp [p1]; norm_num)
    exact hmono.trans (pgf_counterexampleChi_le hd1 hd2 (by norm_num))
  have hF_lo : (1589 : ℝ) / 5000 ≤ kappa3b counterexampleChi p1 z3 := by
    have hmono : TauCeti.Probability.pgf id counterexampleChi (1 - p1 * (7527 / 10000)) ≤
        kappa3b counterexampleChi p1 z3 := by
      rw [kappa3b_apply]
      refine monotoneOn_pgf_Icc _ (by dsimp [p1]; norm_num)
        ⟨by nlinarith [hz3_mem.1, hz3_mem.2], by nlinarith [hz3_mem.1, hz3_mem.2]⟩ ?_
      nlinarith [hz3_hi, hp1_0]
    have hd2 : (1591 : ℝ) / 5000 ≤ (1 - p1 * (7527 / 10000)) ^ bigDeg :=
      pow_512e9_ge (u := p1 * (7527 / 10000)) (b := 9823 / 10000)
        (a1 := 9649 / 10000) (a2 := 931 / 1000) (a3 := 8667 / 10000)
        (a4 := 7511 / 10000) (a5 := 5641 / 10000)
        (by dsimp [p1]; norm_num) (by dsimp [p1]; norm_num) (by norm_num)
        (by dsimp [p1]; norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)
    have hd1 : 0 ≤ (1 - p1 * (7527 / 10000)) ^ 64 := pow_nonneg (by dsimp [p1]; norm_num) _
    exact (pgf_counterexampleChi_ge hd1 hd2 (by norm_num)).trans hmono
  simp only [Function.comp_apply, Function.iterate_succ, Function.iterate_zero, id_eq]
  change (3 : ℝ) / 10 < kappa3b counterexampleChi p1 z3
  linarith

/-- **Genuine-carrier counterexample to the printed sufficient condition in
`Theorem~\ref{thm:kappa=3_special}` part `(2)`**: there exist a probability measure $\chi$ on
$\mathbb{N}$ (with $\chi(\{0\}) = 0 < 1$, strictly increasing differentiable PGF $G$ on $[0, 1]$)
and $p_{-1}, p_1 > 0$ with $p_{-1} + p_1 = 1$ ($p_0 = 0$) such that
$$p_{-1}(1 - p_{-1}) G'[1 - (1 - p_{-1})G(p_{-1})] G'[p_{-1}\{1 - G(p_{-1})\}] < 1,$$
yet neither $b^{[2]} \circ a^{[2]}$ nor $b \circ a^{[2]} \circ b$ has a unique fixed point in
$[0, 1]$, and $d_{i,j} > 0$ for every $(i, j) \in \{1, 2\}^2$. -/
theorem thm_kappa3_special_part2_counterexample :
    ∃ (χ : Measure ℕ) (pm1 p1 : ℝ),
      IsProbabilityMeasure χ ∧
      χ.real {0} = 0 ∧
      StrictMonoOn (TauCeti.Probability.pgf id χ) (Icc (0 : ℝ) 1) ∧
      DifferentiableOn ℝ (TauCeti.Probability.pgf id χ) (Icc (0 : ℝ) 1) ∧
      0 < pm1 ∧ 0 < p1 ∧ pm1 + p1 = 1 ∧
      pm1 * (1 - pm1) *
        derivWithin (TauCeti.Probability.pgf id χ) (Icc (0 : ℝ) 1)
          (1 - (1 - pm1) * TauCeti.Probability.pgf id χ pm1) *
        derivWithin (TauCeti.Probability.pgf id χ) (Icc (0 : ℝ) 1)
          (pm1 * (1 - TauCeti.Probability.pgf id χ pm1)) < 1 ∧
      ¬ (∃! x ∈ Icc (0 : ℝ) 1, ((kappa3b χ p1)^[2] ∘ (kappa3a χ pm1)^[2]) x = x) ∧
      ¬ (∃! x ∈ Icc (0 : ℝ) 1, (kappa3b χ p1 ∘ (kappa3a χ pm1)^[2] ∘ kappa3b χ p1) x = x) ∧
      (∀ i ∈ ({1, 2} : Finset ℕ), ∀ j ∈ ({1, 2} : Finset ℕ),
        0 < drawProb χ pm1 0 p1 3 i j) := by
  let p1 : ℝ := 3 / 1024000000000
  let pm1 : ℝ := 1 - p1
  have hprob : IsProbabilityMeasure counterexampleChi := isProbabilityMeasure_counterexampleChi
  refine ⟨counterexampleChi, pm1, p1, hprob, ?_, ?_, ?_,
    by dsimp [pm1, p1]; norm_num, by dsimp [p1]; norm_num, by dsimp [pm1]; ring, ?_, ?_⟩
  · simp [counterexampleChi, Measure.real, bigDeg_ne_zero.symm]
  · intro x hx y _hy hxy
    rw [pgf_counterexampleChi, pgf_counterexampleChi]
    have h1 : x ^ 64 < y ^ 64 := pow_lt_pow_left₀ hxy hx.1 (by omega)
    have h2 : x ^ bigDeg < y ^ bigDeg := pow_lt_pow_left₀ hxy hx.1 bigDeg_ne_zero
    linarith
  · rw [show TauCeti.Probability.pgf id counterexampleChi =
        fun x : ℝ ↦ (1 / 1000 : ℝ) * x ^ 64 + (999 / 1000 : ℝ) * x ^ bigDeg from
        funext pgf_counterexampleChi]
    exact (((differentiable_pow 64).const_mul _).add
      ((differentiable_pow bigDeg).const_mul _)).differentiableOn
  · have hg_mem : TauCeti.Probability.pgf id counterexampleChi pm1 ∈ Icc (0 : ℝ) 1 :=
      mapsTo_pgf_Icc _ ⟨by dsimp [pm1, p1]; norm_num, by dsimp [pm1, p1]; norm_num⟩
    have hg_lo : (1 : ℝ) / 5 ≤ TauCeti.Probability.pgf id counterexampleChi pm1 := by
      have hd2 : (1087 : ℝ) / 5000 ≤ (1 - p1) ^ bigDeg :=
        pow_512e9_ge (u := p1) (b := 1953 / 2000)
          (a1 := 1907 / 2000) (a2 := 9091 / 10000) (a3 := 1033 / 1250)
          (a4 := 6829 / 10000) (a5 := 4663 / 10000)
          (by dsimp [p1]; norm_num) (by dsimp [p1]; norm_num) (by norm_num)
          (by dsimp [p1]; norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num)
      have hd1 : 0 ≤ pm1 ^ 64 := pow_nonneg (by dsimp [pm1, p1]; norm_num) _
      exact pgf_counterexampleChi_ge hd1 hd2 (by norm_num)
    let t1 : ℝ := 1 - (1 - pm1) * TauCeti.Probability.pgf id counterexampleChi pm1
    let t2 : ℝ := pm1 * (1 - TauCeti.Probability.pgf id counterexampleChi pm1)
    have hpm1_0 : 0 ≤ pm1 := by dsimp [pm1, p1]; norm_num
    have hpm1_1 : pm1 ≤ 1 := by dsimp [pm1, p1]; norm_num
    have ht1_mem : t1 ∈ Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr ((mul_le_of_le_one_left hg_mem.1 (sub_le_self 1 hpm1_0)).trans hg_mem.2),
       sub_le_self 1 (mul_nonneg (sub_nonneg.mpr hpm1_1) hg_mem.1)⟩
    have ht2_mem : t2 ∈ Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg hpm1_0 (sub_nonneg.mpr hg_mem.2),
       (mul_le_of_le_one_left (sub_nonneg.mpr hg_mem.2) hpm1_1).trans (sub_le_self 1 hg_mem.1)⟩
    have ht2_hi : t2 ≤ 4 / 5 :=
      (mul_le_of_le_one_left (sub_nonneg.mpr hg_mem.2) hpm1_1).trans
        ((sub_le_sub_left hg_lo 1).trans_eq (by norm_num))
    have hd_t1 : derivWithin (TauCeti.Probability.pgf id counterexampleChi) (Icc (0 : ℝ) 1) t1 ≤
        512000000064 :=
      derivWithin_pgf_counterexampleChi_le ht1_mem (pow_le_one₀ ht1_mem.1 ht1_mem.2)
        (pow_le_one₀ ht1_mem.1 ht1_mem.2) (by norm_num)
    have hd_t2 : derivWithin (TauCeti.Probability.pgf id counterexampleChi) (Icc (0 : ℝ) 1) t2 ≤
        3 / 10 := by
      have p2_le : t2 ^ bigDegPred ≤ (63 / 100000000 : ℝ) ^ 2 := by
        have h64 : (4 / 5 : ℝ) ^ 64 ≤ 63 / 100000000 :=
          pow64_le (a1 := 16 / 25) (a2 := 256 / 625) (a3 := 65536 / 390625)
            (a4 := 11259 / 400000) (a5 := 79229 / 100000000)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num)
        have hle128 : t2 ^ bigDegPred ≤ t2 ^ 128 :=
          pow_le_pow_of_le_one ht2_mem.1 ht2_mem.2 le_bigDegPred
        have hle45 : t2 ^ 128 ≤ ((4 / 5 : ℝ) ^ 64) ^ 2 := by
          rw [← pow_mul]
          exact pow_le_pow_left₀ ht2_mem.1 ht2_hi 128
        exact hle128.trans (hle45.trans (pow_le_pow_left₀ (pow_nonneg (by norm_num) _) h64 2))
      exact derivWithin_pgf_counterexampleChi_le ht2_mem (pow_le_one₀ ht2_mem.1 ht2_mem.2)
        p2_le (by norm_num)
    have hd_t2_0 : 0 ≤
        derivWithin (TauCeti.Probability.pgf id counterexampleChi) (Icc (0 : ℝ) 1) t2 := by
      rw [derivWithin_pgf_counterexampleChi ht2_mem]
      exact add_nonneg (mul_nonneg (by norm_num) (pow_nonneg ht2_mem.1 _))
        (mul_nonneg (by norm_num) (pow_nonneg ht2_mem.1 _))
    have hcoeff : 0 ≤ pm1 * (1 - pm1) := by dsimp [pm1, p1]; norm_num
    have hmul1 : derivWithin (TauCeti.Probability.pgf id counterexampleChi) (Icc (0 : ℝ) 1) t1 *
        derivWithin (TauCeti.Probability.pgf id counterexampleChi) (Icc (0 : ℝ) 1) t2 ≤
        512000000064 * (3 / 10) :=
      mul_le_mul hd_t1 hd_t2 hd_t2_0 (by norm_num)
    have hmul2 := mul_le_mul_of_nonneg_left hmul1 hcoeff
    rw [mul_assoc]
    exact hmul2.trans_lt (by dsimp [pm1, p1]; norm_num)
  · let F := (kappa3b counterexampleChi p1)^[2] ∘ (kappa3a counterexampleChi pm1)^[2]
    let M := kappa3b counterexampleChi p1 ∘ (kappa3a counterexampleChi pm1)^[2] ∘
      kappa3b counterexampleChi p1
    have hpm1_0 : 0 ≤ pm1 := by dsimp [pm1, p1]; norm_num
    have hpm1_1 : pm1 ≤ 1 := by dsimp [pm1, p1]; norm_num
    have hp1_0 : 0 ≤ p1 := by dsimp [p1]; norm_num
    have hp1_1 : p1 ≤ 1 := by dsimp [p1]; norm_num
    have ha_m := kappa3a_mapsTo counterexampleChi hpm1_0 hpm1_1
    have hb_m := kappa3b_mapsTo counterexampleChi hp1_0 hp1_1
    have ha_c := kappa3a_continuousOn counterexampleChi hpm1_0 hpm1_1
    have hb_c := kappa3b_continuousOn counterexampleChi hp1_0 hp1_1
    have hF_maps : MapsTo F (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) := fun x hx ↦
      hb_m (hb_m (ha_m (ha_m hx)))
    have hF_cont : ContinuousOn F (Icc (0 : ℝ) 1) := by
      have ha2_c : ContinuousOn ((kappa3a counterexampleChi pm1)^[2]) (Icc (0 : ℝ) 1) :=
        ha_c.comp ha_c ha_m
      have hb2_c : ContinuousOn ((kappa3b counterexampleChi p1)^[2]) (Icc (0 : ℝ) 1) :=
        hb_c.comp hb_c hb_m
      exact hb2_c.comp ha2_c fun x hx ↦ ha_m (ha_m hx)
    have hφ_cont : ContinuousOn (fun x ↦ F x - x) (Icc (0 : ℝ) 1) :=
      hF_cont.sub continuousOn_id
    have hlt_q : F (1 / 4) < 1 / 4 := counterexample_F_lt_quarter
    have hgt_t : (3 : ℝ) / 10 < F (3 / 10) := counterexample_F_gt_three_tenths
    have h0_iv1 : (0 : ℝ) ∈ Icc ((fun x ↦ F x - x) (1 / 4)) ((fun x ↦ F x - x) 0) :=
      ⟨sub_nonpos.mpr hlt_q.le,
       by simpa using (hF_maps (by norm_num : (0 : ℝ) ∈ Icc 0 1)).1⟩
    obtain ⟨r₁, hr₁_mem, hr₁_eq⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (hφ_cont.mono (Icc_subset_Icc_right (by norm_num))) h0_iv1
    have h0_iv2 : (0 : ℝ) ∈ Icc ((fun x ↦ F x - x) 1) ((fun x ↦ F x - x) (3 / 10)) :=
      ⟨sub_nonpos.mpr (hF_maps (by norm_num : (1 : ℝ) ∈ Icc 0 1)).2,
       sub_nonneg.mpr hgt_t.le⟩
    obtain ⟨r₂, hr₂_mem, hr₂_eq⟩ := intermediate_value_Icc' (by norm_num : (3 : ℝ) / 10 ≤ 1)
      (hφ_cont.mono (Icc_subset_Icc_left (by norm_num))) h0_iv2
    have hr₁_Icc : r₁ ∈ Icc (0 : ℝ) 1 := ⟨hr₁_mem.1, hr₁_mem.2.trans (by norm_num)⟩
    have hr₂_Icc : r₂ ∈ Icc (0 : ℝ) 1 :=
      ⟨(by norm_num : (0 : ℝ) ≤ 3 / 10).trans hr₂_mem.1, hr₂_mem.2⟩
    have hr₁_fix : F r₁ = r₁ := sub_eq_zero.mp hr₁_eq
    have hr₂_fix : F r₂ = r₂ := sub_eq_zero.mp hr₂_eq
    have hr_ne : r₁ ≠ r₂ := ne_of_lt (lt_of_le_of_lt hr₁_mem.2
      (lt_of_lt_of_le (by norm_num : (1 : ℝ) / 4 < 3 / 10) hr₂_mem.1))
    have hF_not_uniq : ¬ (∃! x ∈ Icc (0 : ℝ) 1, F x = x) := by
      rintro ⟨x₀, _, huniq⟩
      exact hr_ne ((huniq r₁ ⟨hr₁_Icc, hr₁_fix⟩).trans (huniq r₂ ⟨hr₂_Icc, hr₂_fix⟩).symm)
    have hM_not_uniq : ¬ (∃! x ∈ Icc (0 : ℝ) 1, M x = x) := by
      rintro ⟨y₀, _, huniq⟩
      let s₁ := kappa3b counterexampleChi p1 ((kappa3a counterexampleChi pm1)^[2] r₁)
      let s₂ := kappa3b counterexampleChi p1 ((kappa3a counterexampleChi pm1)^[2] r₂)
      have hs₁_mem : s₁ ∈ Icc (0 : ℝ) 1 := hb_m (ha_m (ha_m hr₁_Icc))
      have hs₂_mem : s₂ ∈ Icc (0 : ℝ) 1 := hb_m (ha_m (ha_m hr₂_Icc))
      have hbs₁ : kappa3b counterexampleChi p1 s₁ = r₁ := hr₁_fix
      have hbs₂ : kappa3b counterexampleChi p1 s₂ = r₂ := hr₂_fix
      have hs₁_fix : M s₁ = s₁ := by simp only [M, Function.comp_apply]; rw [hbs₁]
      have hs₂_fix : M s₂ = s₂ := by simp only [M, Function.comp_apply]; rw [hbs₂]
      have hs_eq : s₁ = s₂ :=
        (huniq s₁ ⟨hs₁_mem, hs₁_fix⟩).trans (huniq s₂ ⟨hs₂_mem, hs₂_fix⟩).symm
      exact hr_ne (by rw [← hbs₁, ← hbs₂, hs_eq])
    have hiff := thm_kappa3_special_part2_iff counterexampleChi hpm1_0 hp1_0 (by dsimp [pm1]; ring)
    have hd11_ne : drawProb counterexampleChi pm1 0 p1 3 1 1 ≠ 0 := mt hiff.2.1.mp hF_not_uniq
    have hd22_ne : drawProb counterexampleChi pm1 0 p1 3 2 2 ≠ 0 := mt hiff.1.mpr hd11_ne
    have hd12_ne : drawProb counterexampleChi pm1 0 p1 3 1 2 ≠ 0 := mt hiff.2.2.2.mp hM_not_uniq
    have hd21_ne : drawProb counterexampleChi pm1 0 p1 3 2 1 ≠ 0 := mt hiff.2.2.1.mpr hd12_ne
    refine ⟨hF_not_uniq, hM_not_uniq, fun i hi j hj ↦ ?_⟩
    have hnn := drawProb_nonneg counterexampleChi pm1 0 p1 3 i j
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · exact lt_of_le_of_ne hnn hd11_ne.symm
    · exact lt_of_le_of_ne hnn hd12_ne.symm
    · exact lt_of_le_of_ne hnn hd21_ne.symm
    · exact lt_of_le_of_ne hnn hd22_ne.symm

end Part2Counterexample

end Papers.arxiv_2406_00831
