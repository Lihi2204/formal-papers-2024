module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Béguinot and Olivier Rioul,
   "What can Information Guess? Guessing Advantage vs. Rényi Entropy for Small Leakages",
   arXiv:2401.17057 (v1), https://arxiv.org/abs/2401.17057. Original paper copyright (c) 2024
   Julien Béguinot and Olivier Rioul, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2401_17057.Conditional
public import Papers.arxiv_2401_17057.BinaryFunctions

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Guessing Entropy vs. Min-Entropy Bounds (Section III-C, Example 2)

Formalizes Section III-C, Example 2 (`α = ∞`, `main.tex`, lines
570–606) of Béguinot & Rioul (`arXiv:2401.17057v1`) under standard Lean axioms:
- Display `(22)` conditional lower and upper bounds (`minEntropyLowerBound`,
  `minEntropyUpperBound`, `minEntropyLowerBound_le_condGuessingEntropy`,
  `condGuessingEntropy_le_minEntropyUpperBound`).
- `ρ = 1` simplifications (`minEntropy_rho_one_lower_bound`, `minEntropy_rho_one_upper_bound`).
- Small maximal-leakage bounds (`small_maxLeakage_guessingAdvantage_bounds`), slope limits,
  unconditional linear lower bound (`half_maxLeakageInfo_le_guessingAdvantage`), first-order
  asymptotics `eq. (23)` (`small_maxLeakage_first_order_asymptotics`), and non-vacuity witness
  `nonvacuity_minEntropyBounds`.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_17057

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set

/-! ### Section 5: Example 2 — Guessing Entropy vs. Min-Entropy (`α = ∞`, lines 570–606) -/

section MinEntropyBounds

/-- Lower bound on `ρ`-guessing entropy in terms of `K = exp (-H_∞(X|Y))` (`main.tex` line 579):
`K * ∑_{i=1}^{⌊K⁻¹⌋} i^ρ + (1 - K * ⌊K⁻¹⌋) * (1 + ⌊K⁻¹⌋)^ρ`. -/
def minEntropyLowerBound (ρ K : ℝ) : ℝ :=
  K * (∑ i ∈ Finset.range ⌊K⁻¹⌋₊, ((i : ℝ) + 1) ^ ρ) +
    (1 - K * (⌊K⁻¹⌋₊ : ℝ)) * (1 + (⌊K⁻¹⌋₊ : ℝ)) ^ ρ

/-- Definitional unfolding of `minEntropyLowerBound`. -/
lemma minEntropyLowerBound_def (ρ K : ℝ) :
    minEntropyLowerBound ρ K = K * (∑ i ∈ Finset.range ⌊K⁻¹⌋₊, ((i : ℝ) + 1) ^ ρ) +
      (1 - K * (⌊K⁻¹⌋₊ : ℝ)) * (1 + (⌊K⁻¹⌋₊ : ℝ)) ^ ρ := by rw [minEntropyLowerBound]

/-- Upper bound on `ρ`-guessing entropy in terms of `M` and `K = exp (-H_∞(X|Y))`
(`main.tex` line 583): `1 + (M / (M - 1)) * (G_ρ(M) - 1) * (1 - K)`. -/
def minEntropyUpperBound (M : ℕ) (ρ K : ℝ) : ℝ :=
  1 + ((M : ℝ) / ((M : ℝ) - 1)) * (uniformGuessingEntropy ρ M - 1) * (1 - K)

/-- Definitional unfolding of `minEntropyUpperBound`. -/
lemma minEntropyUpperBound_def (M : ℕ) (ρ K : ℝ) : minEntropyUpperBound M ρ K =
    1 + ((M : ℝ) / ((M : ℝ) - 1)) * (uniformGuessingEntropy ρ M - 1) * (1 - K) := by
  rw [minEntropyUpperBound]

private lemma prob_perm_zero_eq_maxProb {M : ℕ} [NeZero M] (q : PMF (Fin M))
    {σ : Equiv.Perm (Fin M)} (hσ : Antitone (fun i ↦ prob q (σ i))) :
    prob q (σ 0) = maxProb q := by
  refine le_antisymm (prob_le_maxProb q (σ 0)) ?_
  obtain ⟨i₀, hi₀⟩ := exists_prob_eq_maxProb q
  rw [← hi₀, ← σ.apply_symm_apply i₀]; exact hσ (Fin.zero_le _)

private lemma monotone_nat_add_one_rpow {ρ : ℝ} (hρ : 0 ≤ ρ) :
    Monotone (fun i : ℕ ↦ ((i : ℝ) + 1) ^ ρ) := fun _ _ hij ↦
  Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1) hρ

private lemma affine_minorant_le_minEntropyLowerBound {ρ K : ℝ} (hρ : 0 ≤ ρ)
    (hK0 : 0 < K) (m : ℕ) : K * (∑ i ∈ Finset.range m, ((i : ℝ) + 1) ^ ρ) +
      (1 - K * (m : ℝ)) * (1 + (m : ℝ)) ^ ρ ≤ minEntropyLowerBound ρ K := by
  rw [minEntropyLowerBound_def]
  set n : ℕ := ⌊K⁻¹⌋₊; set r : ℕ → ℝ := fun i ↦ ((i : ℝ) + 1) ^ ρ
  have hr : Monotone r := monotone_nat_add_one_rpow hρ
  rw [show (1 + (n : ℝ)) ^ ρ = r n by simp [r, add_comm],
    show (1 + (m : ℝ)) ^ ρ = r m by simp [r, add_comm]]
  rcases le_or_gt m n with hmn | hnm
  · have hKn : K * (n : ℝ) ≤ 1 := (mul_le_mul_of_nonneg_left
      (Nat.floor_le (inv_nonneg.mpr hK0.le)) hK0.le).trans_eq (mul_inv_cancel₀ hK0.ne')
    have hle : ((n : ℝ) - m) * r m ≤ ∑ i ∈ Finset.Ico m n, r i := by
      calc ((n : ℝ) - m) * r m
          = ∑ _i ∈ Finset.Ico m n, r m := by
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hmn]
        _ ≤ ∑ i ∈ Finset.Ico m n, r i :=
            Finset.sum_le_sum fun i hi ↦ hr (Finset.mem_Ico.mp hi).1
    have hid : K * (∑ i ∈ Finset.range n, r i) + (1 - K * (n : ℝ)) * r n -
        (K * (∑ i ∈ Finset.range m, r i) + (1 - K * (m : ℝ)) * r m) =
        (1 - K * (n : ℝ)) * (r n - r m) +
          K * (∑ i ∈ Finset.Ico m n, r i - ((n : ℝ) - m) * r m) := by
      rw [← Finset.sum_range_add_sum_Ico r hmn]; ring
    linarith [mul_nonneg (sub_nonneg.mpr hKn) (sub_nonneg.mpr (hr hmn)),
      mul_nonneg hK0.le (sub_nonneg.mpr hle)]
  · have h1Kn : 1 ≤ K * ((n : ℝ) + 1) := (mul_inv_cancel₀ hK0.ne').symm.trans_le
      (mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one K⁻¹).le hK0.le)
    have hle : ∑ i ∈ Finset.Ico (n + 1) m, r i ≤ ((m : ℝ) - ((n : ℝ) + 1)) * r m := by
      calc ∑ i ∈ Finset.Ico (n + 1) m, r i
          ≤ ∑ _i ∈ Finset.Ico (n + 1) m, r m :=
            Finset.sum_le_sum fun i hi ↦ hr (Finset.mem_Ico.mp hi).2.le
        _ = ((m : ℝ) - ((n : ℝ) + 1)) * r m := by
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hnm, Nat.cast_succ]
    have hid : K * (∑ i ∈ Finset.range n, r i) + (1 - K * (n : ℝ)) * r n -
        (K * (∑ i ∈ Finset.range m, r i) + (1 - K * (m : ℝ)) * r m) =
        (K * ((n : ℝ) + 1) - 1) * (r m - r n) +
          K * (((m : ℝ) - ((n : ℝ) + 1)) * r m - ∑ i ∈ Finset.Ico (n + 1) m, r i) := by
      rw [← Finset.sum_range_add_sum_Ico r hnm.le, Finset.sum_eq_sum_Ico_succ_bot hnm]; ring
    linarith [mul_nonneg (sub_nonneg.mpr h1Kn) (sub_nonneg.mpr (hr hnm.le)),
      mul_nonneg hK0.le (sub_nonneg.mpr hle)]

private lemma minEntropyLowerBound_le_guessingEntropy {M : ℕ} [NeZero M] {ρ : ℝ} (hρ : 0 ≤ ρ)
    (q : PMF (Fin M)) : minEntropyLowerBound ρ (maxProb q) ≤ guessingEntropy ρ q := by
  obtain ⟨σ, hσ⟩ := exists_perm_antitone_prob q
  have hk_eq : prob q (σ 0) = maxProb q := prob_perm_zero_eq_maxProb q hσ
  set k : ℝ := maxProb q
  have hkinv : k⁻¹ ≤ (M : ℝ) := by
    rw [inv_le_iff_one_le_mul₀' (maxProb_pos q), mul_comm]
    exact (inv_le_iff_one_le_mul₀' (Nat.cast_pos.mpr (NeZero.pos M))).mp (inv_card_le_maxProb q)
  set n : ℕ := ⌊k⁻¹⌋₊; have hn_le : n ≤ M := Nat.floor_le_of_le hkinv
  let p : ℕ → ℝ := fun i ↦ if h : i < M then prob q (σ ⟨i, h⟩) else 0
  let r : ℕ → ℝ := fun i ↦ ((i : ℝ) + 1) ^ ρ
  have hp_sum : ∑ i ∈ Finset.range M, p i = 1 := by
    rw [← Fin.sum_univ_eq_sum_range p M]; simp only [p, Fin.is_lt, ↓reduceDIte, Fin.eta]
    rw [Equiv.sum_comp σ (fun i ↦ prob q i), sum_prob]
  have hG_eq : guessingEntropy ρ q = ∑ i ∈ Finset.range M, p i * r i := by
    rw [guessingEntropy_eq_of_antitone_perm hρ q hσ, guessingMomentPerm_def,
      ← Fin.sum_univ_eq_sum_range (fun i ↦ p i * r i) M]; simp [p, r]
  have hsplit_p := (Finset.sum_range_add_sum_Ico p hn_le).trans hp_sum
  have hsum_rn :
      (∑ i ∈ Finset.range n, p i) * r n + (∑ i ∈ Finset.Ico n M, p i) * r n = r n := by
    rw [← add_mul, hsplit_p, one_mul]
  have h1 : 0 ≤ ∑ i ∈ Finset.range n, (k - p i) * (r n - r i) :=
    Finset.sum_nonneg fun i hi ↦ mul_nonneg (sub_nonneg.mpr (by
      dsimp [p]; split_ifs with hlt
      exacts [hk_eq ▸ hσ (Fin.zero_le _),
        absurd (lt_of_lt_of_le (Finset.mem_range.mp hi) hn_le) hlt]))
      (sub_nonneg.mpr (monotone_nat_add_one_rpow hρ (Finset.mem_range.mp hi).le))
  have h2 : 0 ≤ ∑ i ∈ Finset.Ico n M, p i * (r i - r n) :=
    Finset.sum_nonneg fun i hi ↦ mul_nonneg (by dsimp [p]; split_ifs; exacts [prob_nonneg q _,
      le_rfl]) (sub_nonneg.mpr (monotone_nat_add_one_rpow hρ (Finset.mem_Ico.mp hi).1))
  rw [hG_eq, ← Finset.sum_range_add_sum_Ico (fun i ↦ p i * r i) hn_le, minEntropyLowerBound_def,
    show (1 + (n : ℝ)) ^ ρ = r n by simp [r, add_comm]]
  simp_rw [sub_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1 h2
  linarith [h1, h2, hsum_rn]

/-- **Example 2, display (22) lower bound**: for `[NeZero M]`, `ρ ≥ 0`, and any measurable
posterior `(ν, p)`, `minEntropyLowerBound ρ (exp (-H_∞(X|Y))) ≤ G_ρ(X|Y)`. -/
theorem minEntropyLowerBound_le_condGuessingEntropy {M : ℕ} [NeZero M] {Y : Type*}
    [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν] {p : Y → PMF (Fin M)}
    (hp : IsMeasurablePosterior p) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    minEntropyLowerBound ρ (Real.exp (-condMinEntropy ν p)) ≤ condGuessingEntropy ρ ν p := by
  rw [exp_neg_condMinEntropy ν hp]; set m : ℕ := ⌊(condMaxProb ν p)⁻¹⌋₊
  set S : ℝ := ∑ i ∈ Finset.range m, ((i : ℝ) + 1) ^ ρ; set R : ℝ := (1 + (m : ℝ)) ^ ρ
  have hint1 : Integrable (fun y ↦ maxProb (p y) * S) ν := hp.integrable_maxProb.mul_const S
  have hint2 : Integrable (fun y ↦ (1 - maxProb (p y) * (m : ℝ)) * R) ν := by
    simpa [Pi.sub_apply, Pi.mul_apply] using
      ((integrable_const (μ := ν) (1 : ℝ)).sub (hp.integrable_maxProb.mul_const m)).mul_const R
  have hint := (integral_add hint1 hint2).symm.trans_le (integral_mono (hint1.add hint2)
    (hp.integrable_guessingEntropy ρ) fun y ↦
      (affine_minorant_le_minEntropyLowerBound hρ (maxProb_pos (p y)) m).trans
        (minEntropyLowerBound_le_guessingEntropy hρ (p y)))
  rw [integral_mul_const, integral_mul_const, integral_sub (integrable_const (μ := ν) (1 : ℝ))
    (hp.integrable_maxProb.mul_const (m : ℝ)), integral_const, probReal_univ, one_smul,
    integral_mul_const, ← condMaxProb_def, ← condGuessingEntropy_def] at hint
  dsimp [S, m, R] at hint
  rw [← minEntropyLowerBound_def] at hint; exact hint

private lemma chebyshev_antitone_monotone {ι : Type*} [LinearOrder ι] (S : Finset ι)
    {f g : ι → ℝ} (hf : AntitoneOn f S) (hg : MonotoneOn g S) :
    (S.card : ℝ) * ∑ i ∈ S, f i * g i ≤ (∑ i ∈ S, f i) * (∑ i ∈ S, g i) := by
  have hnonpos : ∑ i ∈ S, ∑ j ∈ S, (f i - f j) * (g i - g j) ≤ 0 :=
    Finset.sum_nonpos fun i hi ↦ Finset.sum_nonpos fun j hj ↦ by
      rcases le_total i j with hij | hji
      exacts [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hf hi hj hij))
          (sub_nonpos.mpr (hg hi hj hij)),
        mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hf hj hi hji))
          (sub_nonneg.mpr (hg hj hi hji))]
  simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    ← Finset.mul_sum, ← Finset.sum_mul] at hnonpos
  linarith

private lemma guessingEntropy_le_minEntropyUpperBound {M : ℕ} (hM : 2 ≤ M) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (q : PMF (Fin M)) : guessingEntropy ρ q ≤ minEntropyUpperBound M ρ (maxProb q) := by
  have : NeZero M := ⟨by omega⟩; obtain ⟨σ, hσ⟩ := exists_perm_antitone_prob q
  have hk_eq : prob q (σ 0) = maxProb q := prob_perm_zero_eq_maxProb q hσ
  let S : Finset (Fin M) := Finset.univ.erase 0
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hM1 : 0 < (M : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ M by exact_mod_cast hM]
  have hS_card : (S.card : ℝ) = (M : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (by omega), Nat.cast_one]
  have hS_prob : ∑ i ∈ S, prob q (σ i) = 1 - maxProb q := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ 0), Equiv.sum_comp σ (fun i ↦ prob q i),
      sum_prob, hk_eq]
  have hS_rank : ∑ i ∈ S, rankVal i ^ ρ = (M : ℝ) * uniformGuessingEntropy ρ M - 1 := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ 0), uniformGuessingEntropy_def,
      mul_inv_cancel_left₀ hM0]
    simp [rankVal_apply]
  have hcheb := chebyshev_antitone_monotone S (fun _ _ _ _ hij ↦ hσ hij)
    (fun _ _ _ _ hij ↦ rankVal_rpow_mono hρ hij)
  rw [hS_card, hS_prob, hS_rank] at hcheb
  have hdiv : ∑ i ∈ S, prob q (σ i) * rankVal i ^ ρ ≤
      ((1 - maxProb q) * ((M : ℝ) * uniformGuessingEntropy ρ M - 1)) / ((M : ℝ) - 1) :=
    (le_div_iff₀ hM1).mpr (by linarith)
  have hG_split : guessingEntropy ρ q = maxProb q + ∑ i ∈ S, prob q (σ i) * rankVal i ^ ρ := by
    have h0 : rankVal (0 : Fin M) ^ ρ = 1 := by simp [rankVal_apply]
    rw [guessingEntropy_eq_of_antitone_perm hρ q hσ, guessingMomentPerm_def, ← Finset.add_sum_erase
      Finset.univ (fun i ↦ prob q (σ i) * rankVal i ^ ρ) (Finset.mem_univ 0), hk_eq, h0, mul_one]
  rw [hG_split, minEntropyUpperBound_def]; have hM1_ne : (M : ℝ) - 1 ≠ 0 := hM1.ne'
  set u : ℝ := uniformGuessingEntropy ρ M; set k : ℝ := maxProb q
  linarith [show k + ((1 - k) * ((M : ℝ) * u - 1)) / ((M : ℝ) - 1) =
    1 + ((M : ℝ) / ((M : ℝ) - 1)) * (u - 1) * (1 - k) by field_simp; ring]

/-- **Example 2, display (22) upper bound**: for `2 ≤ M`, `ρ ≥ 0`, and any measurable posterior
`(ν, p)`, `G_ρ(X|Y) ≤ minEntropyUpperBound M ρ (exp (-H_∞(X|Y)))`. -/
theorem condGuessingEntropy_le_minEntropyUpperBound {M : ℕ} (hM : 2 ≤ M) {Y : Type*}
    [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν] {p : Y → PMF (Fin M)}
    (hp : IsMeasurablePosterior p) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    condGuessingEntropy ρ ν p ≤ minEntropyUpperBound M ρ (Real.exp (-condMinEntropy ν p)) := by
  have : NeZero M := ⟨by omega⟩; rw [exp_neg_condMinEntropy ν hp]
  let C : ℝ := ((M : ℝ) / ((M : ℝ) - 1)) * (uniformGuessingEntropy ρ M - 1)
  have hint2 : Integrable (fun y ↦ C * (1 - maxProb (p y))) ν := by
    simpa [Pi.sub_apply, Pi.mul_apply] using
      ((integrable_const (μ := ν) (1 : ℝ)).sub hp.integrable_maxProb).const_mul C
  have hint := (integral_mono (hp.integrable_guessingEntropy ρ)
    ((integrable_const (μ := ν) (1 : ℝ)).add hint2) fun y ↦ by
      simpa [minEntropyUpperBound_def, C] using
        guessingEntropy_le_minEntropyUpperBound hM hρ (p y)).trans_eq
    (integral_add (integrable_const (μ := ν) (1 : ℝ)) hint2)
  rw [integral_const, probReal_univ, one_smul, integral_const_mul,
    integral_sub (integrable_const (μ := ν) (1 : ℝ)) hp.integrable_maxProb, integral_const,
    probReal_univ, one_smul, ← condMaxProb_def, ← condGuessingEntropy_def] at hint
  simpa [minEntropyUpperBound_def, C] using hint

private lemma sum_range_add_one (n : ℕ) :
    ∑ i ∈ Finset.range n, ((i : ℝ) + 1) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
  induction n with | zero => simp | succ n ih => rw [Finset.sum_range_succ, ih, Nat.cast_succ]; ring

/-- **Example 2, `ρ = 1` lower bound (`main.tex` line 589)**:
`(⌊K⁻¹⌋ + 1) * (1 - (⌊K⁻¹⌋ / 2) * K) ≤ G_1(X|Y)` where `K = exp (-H_∞(X|Y))`. -/
theorem minEntropy_rho_one_lower_bound {M : ℕ} [NeZero M] {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] {p : Y → PMF (Fin M)} (hp : IsMeasurablePosterior p) :
    ((⌊(Real.exp (-condMinEntropy ν p))⁻¹⌋₊ : ℝ) + 1) *
        (1 - ((⌊(Real.exp (-condMinEntropy ν p))⁻¹⌋₊ : ℝ) / 2) * Real.exp (-condMinEntropy ν p)) ≤
      condGuessingEntropy 1 ν p := by
  have hlow := minEntropyLowerBound_le_condGuessingEntropy ν hp zero_le_one
  rw [minEntropyLowerBound_def] at hlow; simp only [Real.rpow_one, sum_range_add_one] at hlow
  convert hlow using 1; ring

/-- **Example 2, `ρ = 1` upper bound (`main.tex` line 591)**:
`G_1(X|Y) ≤ 1 + (M / 2) * (1 - K)` where `K = exp (-H_∞(X|Y))`. -/
theorem minEntropy_rho_one_upper_bound {M : ℕ} (hM : 2 ≤ M) {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] {p : Y → PMF (Fin M)} (hp : IsMeasurablePosterior p) :
    condGuessingEntropy 1 ν p ≤ 1 + ((M : ℝ) / 2) * (1 - Real.exp (-condMinEntropy ν p)) := by
  have : NeZero M := ⟨by omega⟩
  have hup := condGuessingEntropy_le_minEntropyUpperBound hM ν hp zero_le_one
  rw [minEntropyUpperBound_def, uniformGuessingEntropy_one] at hup
  have hM1 : (M : ℝ) - 1 ≠ 0 := by linarith [show (2 : ℝ) ≤ M by exact_mod_cast hM]
  convert hup using 1; field_simp; ring

private lemma half_exp_sub_one_le_guessingAdvantage {M : ℕ} (hM : 2 ≤ M) {Y : Type*}
    [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν] {p : Y → PMF (Fin M)}
    (hp : IsMeasurablePosterior p) :
    (1 / 2 : ℝ) * (Real.exp (maxLeakageInfo ν p) - 1) ≤ guessingAdvantage 1 ν p := by
  have : NeZero M := ⟨by omega⟩; have hup := minEntropy_rho_one_upper_bound hM ν hp
  have hexp := exp_maxLeakageInfo ν hp; rw [← exp_neg_condMinEntropy ν hp] at hexp
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  set E : ℝ := Real.exp (maxLeakageInfo ν p)
  rw [show Real.exp (-condMinEntropy ν p) = E / M by rw [hexp, mul_div_cancel_left₀ _ hM_ne],
    show 1 + ((M : ℝ) / 2) * (1 - E / M) = ((M : ℝ) + 1) / 2 - (1 / 2) * (E - 1) by
      field_simp; ring] at hup
  rw [guessingAdvantage_def, uniformGuessingEntropy_one]; linarith

/-- **Example 2, small maximal-leakage bounds (`main.tex` line 597)**:
for `2 ≤ M` and `I_∞(K; Y) ≤ log (M / (M - 1))`,
`(1 / 2) * (exp (I_∞(K; Y)) - 1) ≤ ΔG_1(K; Y) ≤ ((M - 1) / 2) * (exp (I_∞(K; Y)) - 1)`. -/
theorem small_maxLeakage_guessingAdvantage_bounds {M : ℕ} (hM : 2 ≤ M) {Y : Type*}
    [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν] {p : Y → PMF (Fin M)}
    (hp : IsMeasurablePosterior p)
    (hI : maxLeakageInfo ν p ≤ Real.log ((M : ℝ) / ((M : ℝ) - 1))) :
    (1 / 2 : ℝ) * (Real.exp (maxLeakageInfo ν p) - 1) ≤ guessingAdvantage 1 ν p ∧
      guessingAdvantage 1 ν p ≤ (((M : ℝ) - 1) / 2) * (Real.exp (maxLeakageInfo ν p) - 1) := by
  refine ⟨half_exp_sub_one_le_guessingAdvantage hM ν hp, ?_⟩
  have : NeZero M := ⟨by omega⟩; have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hM1_pos : (0 : ℝ) < (M : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ M by exact_mod_cast hM]
  have hexp_eq := exp_maxLeakageInfo ν hp; rw [← exp_neg_condMinEntropy ν hp] at hexp_eq
  set K : ℝ := Real.exp (-condMinEntropy ν p); set E : ℝ := Real.exp (maxLeakageInfo ν p)
  have hK_eq : K = E / M := by rw [hexp_eq, mul_div_cancel_left₀ _ hM_pos.ne']
  have hlow := minEntropy_rho_one_lower_bound ν hp
  change ((⌊K⁻¹⌋₊ : ℝ) + 1) * (1 - ((⌊K⁻¹⌋₊ : ℝ) / 2) * K) ≤ condGuessingEntropy 1 ν p at hlow
  have hexp_le : E ≤ (M : ℝ) / ((M : ℝ) - 1) :=
    (Real.exp_le_exp.mpr hI).trans_eq (Real.exp_log (div_pos hM_pos hM1_pos))
  have hK_pos : 0 < K := by dsimp [K]; rw [exp_neg_condMinEntropy ν hp]; exact condMaxProb_pos ν hp
  have hM1_inv : (M : ℝ) - 1 ≤ K⁻¹ := by
    rw [hK_eq, inv_div, le_div_iff₀ (by positivity),
      mul_comm]; exact (le_div_iff₀ hM1_pos).mp hexp_le
  have hinv_M : K⁻¹ ≤ (M : ℝ) := by
    rw [hK_eq, inv_div, div_le_iff₀ (by positivity)]
    exact le_mul_of_one_le_right hM_pos.le (Real.one_le_exp (maxLeakageInfo_nonneg ν hp))
  have hcond_ge : (M : ℝ) - (((M : ℝ) - 1) / 2) * E ≤ condGuessingEntropy 1 ν p := by
    rcases eq_or_lt_of_le hinv_M with heq | hlt
    · have hK_inv : K = (M : ℝ)⁻¹ := by rw [← inv_inv K, heq]
      have hE1 : E = 1 :=
        ((div_eq_iff hM_pos.ne').mp (hK_eq.symm.trans hK_inv)).trans (inv_mul_cancel₀ hM_pos.ne')
      rw [heq, Nat.floor_natCast, hK_inv] at hlow
      linarith [show ((M : ℝ) + 1) * (1 - ((M : ℝ) / 2) * (M : ℝ)⁻¹) =
        (M : ℝ) - (((M : ℝ) - 1) / 2) * E by rw [hE1]; field_simp; ring]
    · have hfl : ⌊K⁻¹⌋₊ = M - 1 := (Nat.floor_eq_iff (inv_nonneg.mpr hK_pos.le)).mpr
        ⟨by rw [Nat.cast_sub (by omega), Nat.cast_one]; exact hM1_inv,
         by rw [Nat.cast_sub (by omega), Nat.cast_one]; linarith⟩
      rw [hfl, Nat.cast_sub (by omega), Nat.cast_one, hK_eq] at hlow
      linarith [show (((M : ℝ) - 1 + 1) * (1 - (((M : ℝ) - 1) / 2) * (E / M))) =
        (M : ℝ) - (((M : ℝ) - 1) / 2) * E by field_simp; ring]
  rw [guessingAdvantage_def, uniformGuessingEntropy_one]; linarith

/-- Derivative at `0` of the lower bounding curve `x ↦ (1 / 2) * (exp x - 1)` is `1 / 2`. -/
theorem hasDerivAt_small_maxLeakage_lower_zero :
    HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * (Real.exp x - 1)) (1 / 2) 0 :=
  (((Real.hasDerivAt_exp 0).sub (hasDerivAt_const 0 (1 : ℝ))).const_mul (1 / 2)).congr_deriv
    (by simp)

/-- Derivative at `0` of `x ↦ ((M - 1) / 2) * (exp x - 1)` is `(M - 1) / 2`. -/
theorem hasDerivAt_small_maxLeakage_upper_zero (M : ℕ) :
    HasDerivAt (fun x : ℝ ↦ (((M : ℝ) - 1) / 2) * (Real.exp x - 1)) (((M : ℝ) - 1) / 2) 0 :=
  (((Real.hasDerivAt_exp 0).sub (hasDerivAt_const 0 (1 : ℝ))).const_mul
    (((M : ℝ) - 1) / 2)).congr_deriv (by simp)

/-- Small-leakage slope limits as `x → 0⁺` of the lower and upper min-entropy advantage bounds. -/
theorem tendsto_small_maxLeakage_bounds_div_zero (M : ℕ) :
    Tendsto (fun x : ℝ ↦ ((1 / 2 : ℝ) * (Real.exp x - 1)) / x) (𝓝[>] 0)
        (𝓝 ((1 / 2 : ℝ) / Real.log (Real.exp 1))) ∧
      Tendsto (fun x : ℝ ↦ ((((M : ℝ) - 1) / 2) * (Real.exp x - 1)) / x) (𝓝[>] 0)
        (𝓝 ((((M : ℝ) - 1) / 2) / Real.log (Real.exp 1))) := by
  rw [Real.log_exp, div_one, div_one]
  exact ⟨by simpa [div_eq_inv_mul] using
      hasDerivAt_small_maxLeakage_lower_zero.tendsto_slope_zero_right,
    by simpa [div_eq_inv_mul] using
      (hasDerivAt_small_maxLeakage_upper_zero M).tendsto_slope_zero_right⟩

/-- Unconditional linear lower bound `I_∞(K; Y) / (2 log e) ≤ ΔG_1(K; Y)`. -/
theorem half_maxLeakageInfo_le_guessingAdvantage {M : ℕ} (hM : 2 ≤ M) {Y : Type*}
    [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν] {p : Y → PMF (Fin M)}
    (hp : IsMeasurablePosterior p) :
    (1 / 2 : ℝ) * (maxLeakageInfo ν p / Real.log (Real.exp 1)) ≤ guessingAdvantage 1 ν p := by
  rw [Real.log_exp, div_one]
  linarith [Real.add_one_le_exp (maxLeakageInfo ν p), half_exp_sub_one_le_guessingAdvantage hM ν hp]

/-- **Example 2, first-order asymptotics (`main.tex` eq. (23), lines 601–602)**:
for `2 ≤ M` and every `ε > 0`, there exists `η > 0` such that for any measurable posterior `(ν, p)`
with `I_∞(K; Y) < η`,
`(1 / 2) * (I_∞(K; Y) / log e) ≤ ΔG_1(K; Y) ≤ (1 + ε) * ((M - 1) / 2) * (I_∞(K; Y) / log e)`. -/
theorem small_maxLeakage_first_order_asymptotics {M : ℕ} (hM : 2 ≤ M) :
    ∀ ε > 0, ∃ η > 0, ∀ {Y : Type*} [MeasurableSpace Y] (ν : Measure Y)
      [IsProbabilityMeasure ν] (p : Y → PMF (Fin M)),
      IsMeasurablePosterior p → maxLeakageInfo ν p < η →
      (1 / 2 : ℝ) * (maxLeakageInfo ν p / Real.log (Real.exp 1)) ≤ guessingAdvantage 1 ν p ∧
        guessingAdvantage 1 ν p ≤
          (1 + ε) * (((M : ℝ) - 1) / 2) * (maxLeakageInfo ν p / Real.log (Real.exp 1)) := by
  intro ε hε; have : NeZero M := ⟨by omega⟩
  have hM1_pos : (0 : ℝ) < (M : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ M by exact_mod_cast hM]
  obtain ⟨η₁, hη₁, hbound⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    (tendsto_small_maxLeakage_bounds_div_zero M).2 (ε * (((M : ℝ) - 1) / 2)) (by positivity)
  refine ⟨min η₁ (Real.log ((M : ℝ) / ((M : ℝ) - 1))),
    lt_min hη₁ (Real.log_pos (one_lt_div hM1_pos |>.mpr (by linarith))),
    fun {Y} _ ν _ p hp hinfo ↦ ?_⟩
  have hbounds := small_maxLeakage_guessingAdvantage_bounds hM ν hp
    ((le_of_lt hinfo).trans (min_le_right _ _))
  refine ⟨half_maxLeakageInfo_le_guessingAdvantage hM ν hp, ?_⟩; rw [Real.log_exp, div_one]
  rcases eq_or_lt_of_le (maxLeakageInfo_nonneg ν hp) with h0 | hpos
  · rw [← h0, Real.exp_zero, sub_self, mul_zero] at hbounds; simpa [← h0] using hbounds.2
  · have hdist := hbound hpos (by
      simpa [Real.dist_eq, abs_of_pos hpos] using lt_of_lt_of_le hinfo (min_le_left _ _))
    rw [Real.log_exp, div_one, Real.dist_eq, abs_lt] at hdist
    have hmul_le := (div_le_iff₀ hpos).mp (by linarith [hdist.2] :
      (((M : ℝ) - 1) / 2) * (Real.exp (maxLeakageInfo ν p) - 1) / maxLeakageInfo ν p ≤
        (1 + ε) * (((M : ℝ) - 1) / 2))
    exact hbounds.2.trans (by linarith)

/-- Standing-hypothesis non-vacuity witness for `MinEntropyBounds`: exhibits a non-degenerate
measurable posterior over `Bool` with `M = 2` having strictly positive maximal leakage in the
small-leakage regime `I_∞(K; Y) ≤ log (M / (M - 1))` and strictly positive guessing advantage. -/
theorem nonvacuity_minEntropyBounds :
    ∃ (M : ℕ) (_ : 2 ≤ M) (ν : Measure Bool) (_ : IsProbabilityMeasure ν)
      (p : Bool → PMF (Fin M)), IsMeasurablePosterior p ∧ 0 < maxLeakageInfo ν p ∧
        maxLeakageInfo ν p ≤ Real.log ((M : ℝ) / ((M : ℝ) - 1)) ∧
        0 < guessingAdvantage 1 ν p := by
  let q : PMF (Fin 2) := bernoulliPMF (1 / 4) (by norm_num) (by norm_num)
  have hq0 : prob q 0 = 3 / 4 := by rw [prob_bernoulliPMF_zero]; norm_num
  have hq1 : prob q 1 = 1 / 4 := prob_bernoulliPMF_one (by norm_num) (by norm_num)
  have hmax : maxProb q = 3 / 4 := by
    rw [maxProb_def]; refine le_antisymm (ciSup_le fun i ↦ ?_)
      (hq0 ▸ le_ciSup (Finite.bddAbove_range (fun i ↦ prob q i)) (0 : Fin 2))
    fin_cases i
    · dsimp; exact hq0.le
    · dsimp; linarith
  have hI : maxLeakageInfo (Measure.dirac true) (fun _ ↦ q) = Real.log (2 * (3 / 4)) := by
    rw [maxLeakageInfo_const, minEntropy_def, hmax, sub_neg_eq_add,
      show ((2 : ℕ) : ℝ) = 2 by norm_num, ← Real.log_mul (by norm_num) (by norm_num)]
  have hG : 0 < guessingAdvantage 1 (Measure.dirac true) (fun _ ↦ q) := by
    have hlow := half_maxLeakageInfo_le_guessingAdvantage (M := 2) le_rfl
      (Measure.dirac true) (isMeasurablePosterior_const q)
    rw [Real.log_exp, div_one, hI] at hlow
    exact lt_of_lt_of_le (mul_pos (by norm_num) (Real.log_pos (by norm_num))) hlow
  refine ⟨2, le_rfl, Measure.dirac true, inferInstance, fun _ ↦ q, isMeasurablePosterior_const q,
    hI ▸ Real.log_pos (by norm_num), hI ▸ Real.log_le_log (by norm_num) (by norm_num), hG⟩

end MinEntropyBounds

end Papers.arxiv_2401_17057

end
