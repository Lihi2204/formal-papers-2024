module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitris Diamantidis, Takis
   Konstantopoulos, Linglong Yuan, "A combinatorial approach to phase transitions in random
   graph isomorphism problems", arXiv:2410.00214, https://arxiv.org/abs/2410.00214. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Phase Transition Parameters, Admissible Region, and Threshold Sequences

Definitions and elementary analytic inequalities for the parameters appearing in Theorems 1 and 2
of Diamantidis–Konstantopoulos–Yuan (`arXiv:2410.00214`):

1. Coincidence probabilities `taujk`, `tau`, parameter `lam`, and admissible region
   `admissibleRegion` (`\mathbb{Y}`), with symmetry and non-vacuous interior/exterior witnesses.
2. Correlation parameters `omegaParam`, `betaParam`, `gammaParam` and their bounds
   `0 < \omega < 1`, `0 < \beta < 1`, `1/2 < \gamma \le 1`.
3. Threshold sequences `embedLowerSeq`, `embedUpperSeq` for Theorem 1 (plus Remark `Wrem` (iii)
   at `2^k`), and functions `lamW`, `lamR` for Theorem 2.

## Main declarations

- `taujk`, `tau`, `lam`, `taujk_half_le`, `admissibleRegion`, `half_half_mem_admissibleRegion`,
  `tenth_nine_tenths_not_mem_admissibleRegion`.
- `omegaParam`, `betaParam`, `gammaParam`, `omegaParam_pos_lt_one`, `betaParam_pos_lt_one`,
  `half_lt_gammaParam_le_one`.
- `embedLowerSeq`, `embedUpperSeq`, `embedUpperSeq_sub_embedLowerSeq_two_pow`, `lamW`, `lamR`.

## Source correspondence

- `isomphasetr_arxivV2.tex` `\label{Wrem}` (iii): `embedUpperSeq_sub_embedLowerSeq_two_pow`.
- `isomphasetr_arxivV2.tex` `\label{taujk}`, `\label{gammadef}`:
  `taujk`, `tau`, `lam`, `lamW`, `admissibleRegion`, `omegaParam`, `betaParam`, `gammaParam`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2410_00214

/-- Coincidence probability `\tau_{j,k}(p,q) = p^j q^k + (1-p)^j (1-q)^k`. -/
@[expose] def taujk (p q : ℝ) (j k : ℕ) : ℝ :=
  p ^ j * q ^ k + (1 - p) ^ j * (1 - q) ^ k

/-- Unfolding lemma for `taujk`. -/
theorem taujk_def (p q : ℝ) (j k : ℕ) :
    taujk p q j k = p ^ j * q ^ k + (1 - p) ^ j * (1 - q) ^ k := rfl

/-- Symmetry `\tau_{j,k}(p, q) = \tau_{k,j}(q, p)`. -/
theorem taujk_symm (p q : ℝ) (j k : ℕ) :
    taujk p q j k = taujk q p k j := by
  simp only [taujk_def]; ring

/-- `\tau(p, q) = \tau_{1,1}(p, q) = pq + (1-p)(1-q)`. -/
@[expose] def tau (p q : ℝ) : ℝ := taujk p q 1 1

/-- Formula for `tau`. -/
@[simp]
theorem tau_eq (p q : ℝ) : tau p q = p * q + (1 - p) * (1 - q) := by
  simp [tau, taujk_def]

/-- Symmetry `\tau(p, q) = \tau(q, p)`. -/
theorem tau_symm (p q : ℝ) : tau p q = tau q p := by
  simp [tau_eq, mul_comm]

/-- For `(p, q) ∈ (0, 1)^2`, `0 < \tau(p, q)`. -/
theorem tau_pos {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    0 < tau p q := by
  rw [tau_eq]
  positivity [hp.1, hq.1, sub_pos.mpr hp.2, sub_pos.mpr hq.2]

/-- For `(p, q) ∈ (0, 1)^2`, `\tau(p, q) < 1`. -/
theorem tau_lt_one {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    tau p q < 1 := by
  rw [tau_eq]
  have h1 : 0 < p * (1 - q) + (1 - p) * q :=
    add_pos (mul_pos hp.1 (sub_pos.mpr hq.2)) (mul_pos (sub_pos.mpr hp.2) hq.1)
  linarith

/-- For `(p, q) ∈ (0, 1)^2`, `0 < \tau_{j,k}(p, q)`. -/
theorem taujk_pos {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (j k : ℕ) : 0 < taujk p q j k := by
  rw [taujk_def]
  have hp1 : 0 < 1 - p := sub_pos.mpr hp.2
  have hq1 : 0 < 1 - q := sub_pos.mpr hq.2
  positivity [hp.1, hq.1, hp1, hq1]

/-- For `(p, q) ∈ (0, 1)^2` and `j, k ≥ 1`, `\tau_{j,k}(p, q) < 1`. -/
theorem taujk_lt_one {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k) : taujk p q j k < 1 := by
  rw [taujk_def]
  have h1 : p ^ j ≤ p := pow_le_of_le_one hp.1.le hp.2.le (by omega)
  have h2 : q ^ k < 1 := pow_lt_one₀ hq.1.le hq.2 (by omega)
  have h3 : (1 - p) ^ j ≤ 1 - p :=
    pow_le_of_le_one (sub_nonneg.mpr hp.2.le) (by linarith [hp.1]) (by omega)
  have h4 : (1 - q) ^ k < 1 :=
    pow_lt_one₀ (sub_nonneg.mpr hq.2.le) (by linarith [hq.1]) (by omega)
  have hq_nn : 0 ≤ q ^ k := pow_nonneg hq.1.le _
  have h1q_nn : 0 ≤ (1 - q) ^ k := pow_nonneg (sub_nonneg.mpr hq.2.le) _
  calc
    p ^ j * q ^ k + (1 - p) ^ j * (1 - q) ^ k
        ≤ p * q ^ k + (1 - p) * (1 - q) ^ k :=
      add_le_add (mul_le_mul_of_nonneg_right h1 hq_nn)
        (mul_le_mul_of_nonneg_right h3 h1q_nn)
    _ < p * 1 + (1 - p) * 1 :=
      add_lt_add (mul_lt_mul_of_pos_left h2 hp.1)
        (mul_lt_mul_of_pos_left h4 (sub_pos.mpr hp.2))
    _ = 1 := by ring

/-- `\lambda(p, q) = 1 / \log(1 / \tau(p, q))`. -/
@[expose] noncomputable def lam (p q : ℝ) : ℝ := 1 / Real.log (1 / tau p q)

/-- Unfolding lemma for `lam`. -/
theorem lam_def (p q : ℝ) : lam p q = 1 / Real.log (1 / tau p q) := rfl

/-- For `(p, q) ∈ (0, 1)^2`, `0 < \lambda(p, q)`. -/
theorem lam_pos {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    0 < lam p q := by
  rw [lam_def, one_div_pos]
  exact Real.log_pos (one_lt_one_div (tau_pos hp hq) (tau_lt_one hp hq))

/-- Symmetry `\lambda(p, q) = \lambda(q, p)`. -/
theorem lam_symm (p q : ℝ) : lam p q = lam q p := by
  rw [lam_def, lam_def, tau_symm p q]

/-- Upper bound `\tau_{j,k}(p, 1/2) ≤ \max(p, 1-p)^{j-1} 2^{-k}` for `j ≥ 1`. -/
theorem taujk_half_le (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) {j : ℕ} (hj : 1 ≤ j) (k : ℕ) :
    taujk p (1 / 2) j k ≤ (max p (1 - p)) ^ (j - 1) * (1 / 2 : ℝ) ^ k := by
  rw [taujk_def]
  have hpow1 : p ^ j ≤ p * (max p (1 - p)) ^ (j - 1) := by
    have hsplit : p ^ j = p * p ^ (j - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hj, pow_succ']
    rw [hsplit]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.1.le (le_max_left _ _) _) hp.1.le
  have hpow2 : (1 - p) ^ j ≤ (1 - p) * (max p (1 - p)) ^ (j - 1) := by
    have hsplit : (1 - p) ^ j = (1 - p) * (1 - p) ^ (j - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hj, pow_succ']
    rw [hsplit]
    have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp.2.le
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h1p (le_max_right _ _) _) h1p
  have hhalf : (1 / 2 : ℝ) ^ k = (1 - (1 / 2 : ℝ)) ^ k := by norm_num
  rw [← hhalf]
  calc
    p ^ j * (1 / 2 : ℝ) ^ k + (1 - p) ^ j * (1 / 2 : ℝ) ^ k
        = (p ^ j + (1 - p) ^ j) * (1 / 2 : ℝ) ^ k := by ring
    _ ≤ (p * (max p (1 - p)) ^ (j - 1) + (1 - p) * (max p (1 - p)) ^ (j - 1)) *
          (1 / 2 : ℝ) ^ k := by
      gcongr
    _ = (max p (1 - p)) ^ (j - 1) * (1 / 2 : ℝ) ^ k := by ring

/-- Admissible region `\mathbb{Y} \subseteq (0, 1)^2` for Theorem 2. -/
@[expose] def admissibleRegion : Set (ℝ × ℝ) :=
  {x : ℝ × ℝ |
    x.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ x.2 ∈ Set.Ioo (0 : ℝ) 1 ∧
      max (taujk x.1 x.2 1 2) (taujk x.1 x.2 2 1) < tau x.1 x.2 ^ ((3 : ℝ) / 2)}

/-- Membership criterion for `admissibleRegion`. -/
@[simp]
theorem mem_admissibleRegion_iff {p q : ℝ} :
    (p, q) ∈ admissibleRegion ↔
      p ∈ Set.Ioo (0 : ℝ) 1 ∧ q ∈ Set.Ioo (0 : ℝ) 1 ∧
        max (taujk p q 1 2) (taujk p q 2 1) < tau p q ^ ((3 : ℝ) / 2) := Iff.rfl

/-- Symmetry of `admissibleRegion` under `(p, q) ↔ (q, p)`. -/
theorem admissibleRegion_symm {p q : ℝ} :
    (p, q) ∈ admissibleRegion ↔ (q, p) ∈ admissibleRegion := by
  simp only [mem_admissibleRegion_iff, taujk_symm p q 1 2, taujk_symm p q 2 1,
    tau_symm p q, max_comm, and_left_comm]

/-- Non-vacuous intended-domain witness: `(1/2, 1/2) ∈ admissibleRegion`. -/
theorem half_half_mem_admissibleRegion : ((1 / 2 : ℝ), (1 / 2 : ℝ)) ∈ admissibleRegion := by
  rw [mem_admissibleRegion_iff]
  refine ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ?_⟩
  have h12 : taujk (1 / 2 : ℝ) (1 / 2) 1 2 = 1 / 4 := by norm_num [taujk_def]
  have h21 : taujk (1 / 2 : ℝ) (1 / 2) 2 1 = 1 / 4 := by norm_num [taujk_def]
  have ht : tau (1 / 2 : ℝ) (1 / 2) = 1 / 2 := by norm_num [tau_eq]
  rw [h12, h21, ht, max_self]
  have hsq : ((1 / 2 : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 = 1 / 8 := by
    rw [← Real.rpow_natCast ((1 / 2 : ℝ) ^ ((3 : ℝ) / 2)) 2,
      ← Real.rpow_mul (by norm_num), show ((3 : ℝ) / 2) * (2 : ℕ) = 3 by norm_num]
    norm_num
  nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2) ((3 : ℝ) / 2)]

/-- Non-vacuous witness outside `admissibleRegion`: `(1/10, 9/10) ∉ admissibleRegion`. -/
theorem tenth_nine_tenths_not_mem_admissibleRegion :
    ((1 / 10 : ℝ), (9 / 10 : ℝ)) ∉ admissibleRegion := by
  rw [mem_admissibleRegion_iff]
  rintro ⟨_, _, hmax⟩
  have h12 : taujk (1 / 10 : ℝ) (9 / 10) 1 2 = 9 / 100 := by norm_num [taujk_def]
  have ht : tau (1 / 10 : ℝ) (9 / 10) = 18 / 100 := by norm_num [tau_eq]
  have hlt : taujk (1 / 10 : ℝ) (9 / 10) 1 2 < tau (1 / 10 : ℝ) (9 / 10) ^ ((3 : ℝ) / 2) :=
    lt_of_le_of_lt (le_max_left _ _) hmax
  rw [h12, ht] at hlt
  have hsq : ((18 / 100 : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 = (18 / 100 : ℝ) ^ 3 := by
    rw [← Real.rpow_natCast ((18 / 100 : ℝ) ^ ((3 : ℝ) / 2)) 2,
      ← Real.rpow_mul (by norm_num), show ((3 : ℝ) / 2) * (2 : ℕ) = 3 by norm_num]
    norm_num
  have hpos : 0 ≤ (18 / 100 : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_nonneg (by norm_num) _
  nlinarith

/-- `\omega(p, q) = \max(pq, (1-p)(1-q)) / \tau(p, q)`. -/
@[expose] noncomputable def omegaParam (p q : ℝ) : ℝ :=
  max (p * q) ((1 - p) * (1 - q)) / tau p q

/-- `\beta(p, q) = \sqrt{\max(\omega(p,q), \tau_{1,2}(p,q)\tau_{2,1}(p,q)/\tau(p,q)^3)}`. -/
@[expose] noncomputable def betaParam (p q : ℝ) : ℝ :=
  Real.sqrt (max (omegaParam p q) (taujk p q 1 2 * taujk p q 2 1 / tau p q ^ 3))

/-- `\gamma(p, q) = \lambda(p, q) \log(\tau(p, q) / \tau_{1,2}(p, q))`. -/
@[expose] noncomputable def gammaParam (p q : ℝ) : ℝ :=
  lam p q * Real.log (tau p q / taujk p q 1 2)

/-- For `(p, q) ∈ (0, 1)^2`, `0 < \omega(p, q) < 1`. -/
theorem omegaParam_pos_lt_one {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    0 < omegaParam p q ∧ omegaParam p q < 1 := by
  have htau := tau_pos hp hq
  have hpq : 0 < p * q := mul_pos hp.1 hq.1
  have hpq' : 0 < (1 - p) * (1 - q) := mul_pos (sub_pos.mpr hp.2) (sub_pos.mpr hq.2)
  rw [omegaParam]
  refine ⟨div_pos (lt_of_lt_of_le hpq (le_max_left _ _)) htau, ?_⟩
  rw [div_lt_one htau, tau_eq]
  exact max_lt (lt_add_of_pos_right _ hpq') (lt_add_of_pos_left _ hpq)

/-- For `(p, q) ∈ \mathbb{Y}`, `0 < \beta(p, q) < 1`. -/
theorem betaParam_pos_lt_one {p q : ℝ} (hpq : (p, q) ∈ admissibleRegion) :
    0 < betaParam p q ∧ betaParam p q < 1 := by
  rcases mem_admissibleRegion_iff.mp hpq with ⟨hp, hq, hmax⟩
  have htau := tau_pos hp hq
  have hom := omegaParam_pos_lt_one hp hq
  rw [betaParam]
  have hpos : 0 < max (omegaParam p q) (taujk p q 1 2 * taujk p q 2 1 / tau p q ^ 3) :=
    lt_of_lt_of_le hom.1 (le_max_left _ _)
  refine ⟨Real.sqrt_pos.mpr hpos, ?_⟩
  rw [Real.sqrt_lt' one_pos, one_pow]
  refine max_lt hom.2 ?_
  rw [div_lt_one (pow_pos htau 3)]
  have h12 : taujk p q 1 2 < tau p q ^ ((3 : ℝ) / 2) := lt_of_le_of_lt (le_max_left _ _) hmax
  have h21 : taujk p q 2 1 < tau p q ^ ((3 : ℝ) / 2) := lt_of_le_of_lt (le_max_right _ _) hmax
  have hprod : taujk p q 1 2 * taujk p q 2 1 <
      tau p q ^ ((3 : ℝ) / 2) * tau p q ^ ((3 : ℝ) / 2) :=
    mul_lt_mul'' h12 h21 (taujk_pos hp hq 1 2).le (taujk_pos hp hq 2 1).le
  have hsq : tau p q ^ ((3 : ℝ) / 2) * tau p q ^ ((3 : ℝ) / 2) = tau p q ^ 3 := by
    rw [← Real.rpow_add htau]
    norm_num
  exact hsq ▸ hprod

/-- Elementary inequality `\tau(p, q)^2 ≤ \tau_{1,2}(p, q)` for `p ∈ [0, 1]`. -/
theorem tau_sq_le_taujk_one_two {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (q : ℝ) :
    tau p q ^ 2 ≤ taujk p q 1 2 := by
  rw [tau_eq, taujk_def]
  have hid : p ^ 1 * q ^ 2 + (1 - p) ^ 1 * (1 - q) ^ 2 - (p * q + (1 - p) * (1 - q)) ^ 2 =
      p * (1 - p) * (2 * q - 1) ^ 2 := by ring
  have hnn : 0 ≤ p * (1 - p) * (2 * q - 1) ^ 2 :=
    mul_nonneg (mul_nonneg hp.1 (sub_nonneg.mpr hp.2)) (sq_nonneg _)
  linarith

/-- For `(p, q) ∈ \mathbb{Y}`, `1 / 2 < \gamma(p, q) ≤ 1`. -/
theorem half_lt_gammaParam_le_one {p q : ℝ} (hpq : (p, q) ∈ admissibleRegion) :
    (1 / 2 : ℝ) < gammaParam p q ∧ gammaParam p q ≤ 1 := by
  rcases mem_admissibleRegion_iff.mp hpq with ⟨hp, hq, hmax⟩
  have htau := tau_pos hp hq
  have htau1 := tau_lt_one hp hq
  have h12pos := taujk_pos hp hq 1 2
  have hlogτ : 0 < Real.log (1 / tau p q) :=
    Real.log_pos (one_lt_one_div htau htau1)
  rw [gammaParam]
  refine ⟨?_, ?_⟩
  · have hlt : taujk p q 1 2 < tau p q ^ ((3 : ℝ) / 2) := lt_of_le_of_lt (le_max_left _ _) hmax
    have hrpow : tau p q ^ (-(1 / 2 : ℝ)) < tau p q / taujk p q 1 2 := by
      have hhalf : tau p q ^ ((3 : ℝ) / 2) = tau p q * tau p q ^ (1 / 2 : ℝ) := by
        conv_lhs => rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add htau,
          Real.rpow_one]
      rw [hhalf] at hlt
      have hinv : tau p q ^ (-(1 / 2 : ℝ)) = (tau p q ^ (1 / 2 : ℝ))⁻¹ :=
        Real.rpow_neg htau.le _
      rw [hinv, inv_eq_one_div, div_lt_div_iff₀ (Real.rpow_pos_of_pos htau _) h12pos, one_mul]
      linarith
    have hlog_lt : (1 / 2 : ℝ) * Real.log (1 / tau p q) <
        Real.log (tau p q / taujk p q 1 2) := by
      have hpos_rpow : 0 < tau p q ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos htau _
      have heq : (1 / 2 : ℝ) * Real.log (1 / tau p q) = Real.log (tau p q ^ (-(1 / 2 : ℝ))) := by
        rw [Real.log_rpow htau, one_div (tau p q), Real.log_inv]
        ring
      rw [heq]
      exact Real.log_lt_log hpos_rpow hrpow
    rw [lam_def, one_div_mul_eq_div, lt_div_iff₀ hlogτ]
    linarith
  · have hsq : tau p q / taujk p q 1 2 ≤ 1 / tau p q := by
      rw [div_le_div_iff₀ h12pos htau, one_mul, ← sq]
      exact tau_sq_le_taujk_one_two ⟨hp.1.le, hp.2.le⟩ q
    have hlog_le : Real.log (tau p q / taujk p q 1 2) ≤ Real.log (1 / tau p q) :=
      Real.log_le_log (div_pos htau h12pos) hsq
    rw [lam_def, one_div_mul_eq_div, div_le_one hlogτ]
    exact hlog_le

/-- Lower threshold sequence `m_-(n) = \lfloor 2 \log_2 n + 1 - C_n / \log n \rfloor` for
Theorem 1. -/
@[expose] noncomputable def embedLowerSeq (C : ℕ → ℝ) (n : ℕ) : ℕ :=
  Nat.floor (2 * Real.logb 2 n + 1 - C n / Real.log n)

/-- Upper threshold sequence `m_+(n) = \lceil 2 \log_2 n + 1 + C_n / \log n \rceil` for
Theorem 1. -/
@[expose] noncomputable def embedUpperSeq (C : ℕ → ℝ) (n : ℕ) : ℕ :=
  Nat.ceil (2 * Real.logb 2 n + 1 + C n / Real.log n)

/-- Remark `Wrem` (iii): for `n = 2 ^ k` with `k ≥ 1` and `0 < C n / \log n < 1`,
`m_+(n) - m_-(n) = 2`. -/
theorem embedUpperSeq_sub_embedLowerSeq_two_pow (C : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k)
    (hpos : 0 < C (2 ^ k) / Real.log ((2 ^ k : ℕ) : ℝ))
    (hlt : C (2 ^ k) / Real.log ((2 ^ k : ℕ) : ℝ) < 1) :
    embedUpperSeq C (2 ^ k) - embedLowerSeq C (2 ^ k) = 2 := by
  have hlogb : Real.logb 2 ((2 ^ k : ℕ) : ℝ) = k := by
    push_cast
    rw [← Real.rpow_natCast, Real.logb_rpow (by norm_num) (by norm_num)]
  have hlow : embedLowerSeq C (2 ^ k) = 2 * k := by
    rw [embedLowerSeq, hlogb]
    refine Nat.floor_eq_iff (by linarith [show (0 : ℝ) ≤ 2 * (k : ℝ) by positivity]) |>.mpr ?_
    constructor
    · push_cast at *; linarith
    · push_cast at *; linarith
  have hhigh : embedUpperSeq C (2 ^ k) = 2 * k + 2 := by
    rw [embedUpperSeq, hlogb, Nat.ceil_eq_iff (by omega)]
    constructor
    · push_cast at *; linarith
    · push_cast at *; linarith
  omega

/-- Auxiliary function `W(x) = x + 2 \lambda \log x + (\lambda / x) \log(2\pi x)` for
Theorem 2. -/
@[expose] noncomputable def lamW (p q x : ℝ) : ℝ :=
  x + 2 * lam p q * Real.log x + (lam p q / x) * Real.log (2 * Real.pi * x)

/-- Unfolding lemma for `lamW`. -/
theorem lamW_def (p q x : ℝ) :
    lamW p q x = x + 2 * lam p q * Real.log x + (lam p q / x) * Real.log (2 * Real.pi * x) := rfl

/-- Right-hand side function `R(x) = 4 \lambda \log x + 2 \lambda + 1` defining `m_*(n)`. -/
@[expose] noncomputable def lamR (p q x : ℝ) : ℝ :=
  4 * lam p q * Real.log x + 2 * lam p q + 1

/-- Unfolding lemma for `lamR`. -/
theorem lamR_def (p q x : ℝ) :
    lamR p q x = 4 * lam p q * Real.log x + 2 * lam p q + 1 := rfl

end Papers.arxiv_2410_00214
