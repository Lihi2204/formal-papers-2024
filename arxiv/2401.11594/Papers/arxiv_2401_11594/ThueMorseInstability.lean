module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damian Głodkowski, Jacek Miȩkisz, "On
   non-stability of one-dimensional non-periodic ground states", arXiv:2401.11594 (v1),
   https://arxiv.org/abs/2401.11594. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_11594.ThueMorse
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Instability of the Thue-Morse Ground State under Power-Law Four-Spin Interactions

This module completes the formalization of Section 4 (`main.tex:296–323`, equations (4.3)–(4.5),
and Theorem 4.1) of Głodkowski and Miękisz (`arXiv:2401.11594v1`) under standard Lean axioms:

* finite-support vanishing of the four-spin interaction factor outside the interaction window
  (`thueMorseFourSpinFactor_patchExcitation_eq_zero_of_not_mem`),
* the four-spin energy sums `thueMorseHrp`, `thueMorseHr`, and `thueMorseTotalEnergy`, together
  with exact vanishing of `thueMorseHr` at all scales $r < 2 n_0$
  (`thueMorseHr_tmPatch_eq_zero_of_lt`),
* the power-law energy bounds (4.3)–(4.5) (`card_nonzero_fourSpin_le_min`, `thueMorseHr_le`,
  `thueMorseTotalEnergy_le`),
* Theorem 4.1 (`thueMorse_instability`): instability of the Thue-Morse ground state against any
  chemical potential $\mu > 0$ favoring $A$-molecules for all power-law decay exponents
  $\alpha > 1$.

## Main declarations

* `Papers.arxiv_2401_11594.thueMorseFourSpinFactor_patchExcitation_eq_zero_of_not_mem`
* `Papers.arxiv_2401_11594.thueMorseHrp`
* `Papers.arxiv_2401_11594.thueMorseHrp_eq_tsum`
* `Papers.arxiv_2401_11594.thueMorseHr`
* `Papers.arxiv_2401_11594.thueMorseTotalEnergy`
* `Papers.arxiv_2401_11594.card_nonzero_fourSpin_le_min`
* `Papers.arxiv_2401_11594.thueMorseHr_le`
* `Papers.arxiv_2401_11594.thueMorseHr_tmPatch_eq_zero_of_lt`
* `Papers.arxiv_2401_11594.thueMorseTotalEnergy_le`
* `Papers.arxiv_2401_11594.thueMorse_instability`

## Source correspondence

* `main.tex`, Section 4, lines 274–323, equations (4.3)–(4.5), and
  Theorem 4.1.
-/

public section

namespace Papers.arxiv_2401_11594

open Filter Topology

/-! ### Four-Spin Energy Bounds and Instability Theorem -/

/-- Outside the window $[-(2p+2)2^r, L)$, every four-spin interaction term of a patch excitation
on $[0, L)$ vanishes. -/
theorem thueMorseFourSpinFactor_patchExcitation_eq_zero_of_not_mem (w₀ : ℤ) (L r p : ℕ) {i : ℤ}
    (hi : ¬ (-(((2 * p + 2) * 2 ^ r : ℕ) : ℤ) ≤ i ∧ i < (L : ℤ))) :
    thueMorseFourSpinFactor (patchExcitation thueMorseConfig 0 w₀ L) r p i = 0 := by
  have hnot : ∀ t : ℕ, t ≤ (2 * p + 2) * 2 ^ r →
      ¬ ((0 : ℤ) ≤ i + (t : ℤ) ∧ i + (t : ℤ) < 0 + (L : ℤ)) := by
    intro t ht
    by_cases hlt : i < -(((2 * p + 2) * 2 ^ r : ℕ) : ℤ)
    · omega
    · have hge : (L : ℤ) ≤ i := by omega
      omega
  rw [thueMorseFourSpinFactor_def]
  have h0 := hnot 0 (Nat.zero_le _)
  have h1 := hnot (2 ^ r) (by
    have : 1 ≤ 2 * p + 2 := by omega
    nlinarith [Nat.one_le_pow r 2 (by norm_num)])
  have h2 := hnot ((2 * p + 1) * 2 ^ r) (by
    exact Nat.mul_le_mul_right (2 ^ r) (by omega))
  have h3 := hnot ((2 * p + 2) * 2 ^ r) le_rfl
  rw [Nat.cast_zero, add_zero] at h0
  rw [Nat.cast_pow, Nat.cast_ofNat] at h1
  have h2' : ¬ ((0 : ℤ) ≤ i + ((2 * p + 1) * 2 ^ r : ℤ) ∧
      i + ((2 * p + 1) * 2 ^ r : ℤ) < 0 + (L : ℤ)) := by
    simpa [Nat.cast_mul, Nat.cast_add, Nat.cast_pow] using h2
  have h3' : ¬ ((0 : ℤ) ≤ i + ((2 * p + 2) * 2 ^ r : ℤ) ∧
      i + ((2 * p + 2) * 2 ^ r : ℤ) < 0 + (L : ℤ)) := by
    simpa [Nat.cast_mul, Nat.cast_add, Nat.cast_pow] using h3
  rw [patchExcitation_of_not_mem _ _ _ _ h0,
    patchExcitation_of_not_mem _ _ _ _ h1,
    patchExcitation_of_not_mem _ _ _ _ h2',
    patchExcitation_of_not_mem _ _ _ _ h3',
    ← thueMorseFourSpinFactor_def]
  exact thueMorseFourSpinFactor_thueMorseConfig r p i

private theorem thueMorseFourSpinFactor_patchExcitation_eq_zero_of_interior (w₀ : ℤ) (L r p : ℕ)
    {i : ℤ} (h1 : 0 ≤ i) (h2 : i + (((2 * p + 2) * 2 ^ r : ℕ) : ℤ) < (L : ℤ)) :
    thueMorseFourSpinFactor (patchExcitation thueMorseConfig 0 w₀ L) r p i = 0 := by
  have hmem : ∀ t : ℕ, t ≤ (2 * p + 2) * 2 ^ r →
      (0 : ℤ) ≤ i + (t : ℤ) ∧ i + (t : ℤ) < 0 + (L : ℤ) := by
    intro t ht
    omega
  rw [thueMorseFourSpinFactor_def]
  have hm0 := hmem 0 (Nat.zero_le _)
  have hm1 := hmem (2 ^ r) (by
    have : 1 ≤ 2 * p + 2 := by omega
    nlinarith [Nat.one_le_pow r 2 (by norm_num)])
  have hm2 := hmem ((2 * p + 1) * 2 ^ r) (Nat.mul_le_mul_right (2 ^ r) (by omega))
  have hm3 := hmem ((2 * p + 2) * 2 ^ r) le_rfl
  rw [Nat.cast_zero, add_zero] at hm0
  rw [Nat.cast_pow, Nat.cast_ofNat] at hm1
  have hm2' : (0 : ℤ) ≤ i + ((2 * p + 1) * 2 ^ r : ℤ) ∧
      i + ((2 * p + 1) * 2 ^ r : ℤ) < 0 + (L : ℤ) := by
    simpa [Nat.cast_mul, Nat.cast_add, Nat.cast_pow] using hm2
  have hm3' : (0 : ℤ) ≤ i + ((2 * p + 2) * 2 ^ r : ℤ) ∧
      i + ((2 * p + 2) * 2 ^ r : ℤ) < 0 + (L : ℤ) := by
    simpa [Nat.cast_mul, Nat.cast_add, Nat.cast_pow] using hm3
  rw [patchExcitation_of_mem _ _ _ _ hm0.1 hm0.2,
    patchExcitation_of_mem _ _ _ _ hm1.1 hm1.2,
    patchExcitation_of_mem _ _ _ _ hm2'.1 hm2'.2,
    patchExcitation_of_mem _ _ _ _ hm3'.1 hm3'.2]
  have e0 : w₀ + (i - 0) = w₀ + i := by ring
  have e1 : w₀ + (i + (2 ^ r : ℤ) - 0) = (w₀ + i) + (2 ^ r : ℤ) := by ring
  have e2 : w₀ + (i + ((2 * p + 1) * 2 ^ r : ℤ) - 0) =
      (w₀ + i) + ((2 * p + 1) * 2 ^ r : ℤ) := by ring
  have e3 : w₀ + (i + ((2 * p + 2) * 2 ^ r : ℤ) - 0) =
      (w₀ + i) + ((2 * p + 2) * 2 ^ r : ℤ) := by ring
  rw [e0, e1, e2, e3, ← thueMorseFourSpinFactor_def]
  exact thueMorseFourSpinFactor_thueMorseConfig r p (w₀ + i)

/-- The finite-support relative four-spin interaction energy $H_{r,p}(Y \mid X_{TM})$ for the
patch excitation `Y = patchExcitation thueMorseConfig 0 w₀ L`. -/
noncomputable def thueMorseHrp (J : ℕ → ℕ → ℝ) (w₀ : ℤ) (L r p : ℕ) : ℝ :=
  J r p *
    ∑ i ∈ Finset.Ico (-(((2 * p + 2) * 2 ^ r : ℕ) : ℤ)) (L : ℤ),
      (thueMorseFourSpinFactor (patchExcitation thueMorseConfig 0 w₀ L) r p i : ℝ)

theorem thueMorseHrp_def (J : ℕ → ℕ → ℝ) (w₀ : ℤ) (L r p : ℕ) :
    thueMorseHrp J w₀ L r p =
      J r p *
        ∑ i ∈ Finset.Ico (-(((2 * p + 2) * 2 ^ r : ℕ) : ℤ)) (L : ℤ),
          (thueMorseFourSpinFactor (patchExcitation thueMorseConfig 0 w₀ L) r p i : ℝ) := by
  rfl

/-- `thueMorseHrp` equals the exact sum over all lattice sites $i \in \mathbb{Z}$. -/
theorem thueMorseHrp_eq_tsum (J : ℕ → ℕ → ℝ) (w₀ : ℤ) (L r p : ℕ) :
    thueMorseHrp J w₀ L r p =
      ∑' i : ℤ,
        J r p * (thueMorseFourSpinFactor (patchExcitation thueMorseConfig 0 w₀ L) r p i : ℝ) := by
  rw [thueMorseHrp_def, Finset.mul_sum]
  symm
  refine tsum_eq_sum fun i hi ↦ ?_
  rw [Finset.mem_Ico] at hi
  rw [thueMorseFourSpinFactor_patchExcitation_eq_zero_of_not_mem w₀ L r p hi]
  simp

theorem thueMorseHrp_nonneg {J : ℕ → ℕ → ℝ} (hJ : ∀ r p, 0 ≤ J r p) (w₀ : ℤ) (L r p : ℕ) :
    0 ≤ thueMorseHrp J w₀ L r p := by
  rw [thueMorseHrp_def]
  refine mul_nonneg (hJ r p) (Finset.sum_nonneg fun i _ ↦ ?_)
  exact_mod_cast thueMorseFourSpinFactor_nonneg _ r p i

/-- The scale-`r` relative four-spin interaction energy $H_r(Y \mid X_{TM}) = \sum_{p=0}^\infty
H_{r,p}(Y \mid X_{TM})$. -/
noncomputable def thueMorseHr (J : ℕ → ℕ → ℝ) (w₀ : ℤ) (L r : ℕ) : ℝ :=
  ∑' p : ℕ, thueMorseHrp J w₀ L r p

theorem thueMorseHr_def (J : ℕ → ℕ → ℝ) (w₀ : ℤ) (L r : ℕ) :
    thueMorseHr J w₀ L r = ∑' p : ℕ, thueMorseHrp J w₀ L r p := by
  rfl

/-- Total relative four-spin energy $H(Y \mid X_{TM}) = \sum_{r=0}^\infty H_r(Y \mid X_{TM})$. -/
noncomputable def thueMorseTotalEnergy (J : ℕ → ℕ → ℝ) (w₀ : ℤ) (L : ℕ) : ℝ :=
  ∑' r : ℕ, thueMorseHr J w₀ L r

theorem thueMorseTotalEnergy_def (J : ℕ → ℕ → ℝ) (w₀ : ℤ) (L : ℕ) :
    thueMorseTotalEnergy J w₀ L = ∑' r : ℕ, thueMorseHr J w₀ L r := by
  rfl

private theorem card_nonzero_fourSpin_le_two_mul_span (w₀ : ℤ) (L r p : ℕ) :
    ((Finset.Ico (-(((2 * p + 2) * 2 ^ r : ℕ) : ℤ)) (L : ℤ)).filter
      (fun i : ℤ ↦
        thueMorseFourSpinFactor (patchExcitation thueMorseConfig 0 w₀ L) r p i ≠ 0)).card ≤
      2 * ((2 * p + 2) * 2 ^ r) := by
  set d : ℕ := (2 * p + 2) * 2 ^ r
  have hsub : (Finset.Ico (-(d : ℤ)) (L : ℤ)).filter
      (fun i : ℤ ↦
        thueMorseFourSpinFactor (patchExcitation thueMorseConfig 0 w₀ L) r p i ≠ 0) ⊆
      Finset.Ico (-(d : ℤ)) 0 ∪ Finset.Ico ((L : ℤ) - (d : ℤ)) (L : ℤ) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_Ico] at hi
    rw [Finset.mem_union, Finset.mem_Ico, Finset.mem_Ico]
    by_contra hnot
    push Not at hnot
    have h1 : 0 ≤ i := by
      by_contra hlt
      exact absurd (lt_of_not_ge hlt) (not_lt.mpr (hnot.1 hi.1.1))
    have h2 : i + (d : ℤ) < (L : ℤ) := by
      by_contra hge
      have := hnot.2 (by omega)
      omega
    exact hi.2 (thueMorseFourSpinFactor_patchExcitation_eq_zero_of_interior w₀ L r p h1 h2)
  calc
    _ ≤ (Finset.Ico (-(d : ℤ)) 0 ∪ Finset.Ico ((L : ℤ) - (d : ℤ)) (L : ℤ)).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.Ico (-(d : ℤ)) 0).card + (Finset.Ico ((L : ℤ) - (d : ℤ)) (L : ℤ)).card :=
        Finset.card_union_le _ _
    _ = 2 * d := by
        rw [Int.card_Ico, Int.card_Ico]
        omega

private theorem card_nonzero_fourSpin_le_four_mul_length (w₀ : ℤ) (L r p : ℕ) :
    ((Finset.Ico (-(((2 * p + 2) * 2 ^ r : ℕ) : ℤ)) (L : ℤ)).filter
      (fun i : ℤ ↦
        thueMorseFourSpinFactor (patchExcitation thueMorseConfig 0 w₀ L) r p i ≠ 0)).card ≤
      4 * L := by
  set t1 : ℤ := (2 ^ r : ℤ)
  set t2 : ℤ := ((2 * p + 1) * 2 ^ r : ℤ)
  set t3 : ℤ := ((2 * p + 2) * 2 ^ r : ℤ)
  let S0 := Finset.Ico (0 : ℤ) (L : ℤ)
  let S1 := Finset.Ico (-t1) ((L : ℤ) - t1)
  let S2 := Finset.Ico (-t2) ((L : ℤ) - t2)
  let S3 := Finset.Ico (-t3) ((L : ℤ) - t3)
  have hsub : (Finset.Ico (-(((2 * p + 2) * 2 ^ r : ℕ) : ℤ)) (L : ℤ)).filter
      (fun i : ℤ ↦
        thueMorseFourSpinFactor (patchExcitation thueMorseConfig 0 w₀ L) r p i ≠ 0) ⊆
      ((S0 ∪ S1) ∪ S2) ∪ S3 := by
    intro i hi
    simp only [Finset.mem_filter] at hi
    by_contra hnot
    simp only [Finset.mem_union, not_or, S0, S1, S2, S3, Finset.mem_Ico] at hnot
    have hn0 : ¬ (0 ≤ i ∧ i < 0 + (L : ℤ)) := by omega
    have hn1 : ¬ (0 ≤ i + t1 ∧ i + t1 < 0 + (L : ℤ)) := by omega
    have hn2 : ¬ (0 ≤ i + t2 ∧ i + t2 < 0 + (L : ℤ)) := by omega
    have hn3 : ¬ (0 ≤ i + t3 ∧ i + t3 < 0 + (L : ℤ)) := by omega
    apply hi.2
    rw [thueMorseFourSpinFactor_def,
      patchExcitation_of_not_mem _ _ _ _ hn0,
      patchExcitation_of_not_mem _ _ _ _ hn1,
      patchExcitation_of_not_mem _ _ _ _ hn2,
      patchExcitation_of_not_mem _ _ _ _ hn3]
    dsimp only [t1, t2, t3]
    rw [← thueMorseFourSpinFactor_def]
    exact thueMorseFourSpinFactor_thueMorseConfig r p i
  have hc0 : S0.card = L := by rw [Int.card_Ico]; omega
  have hc1 : S1.card = L := by rw [Int.card_Ico]; omega
  have hc2 : S2.card = L := by rw [Int.card_Ico]; omega
  have hc3 : S3.card = L := by rw [Int.card_Ico]; omega
  calc
    _ ≤ (((S0 ∪ S1) ∪ S2) ∪ S3).card := Finset.card_le_card hsub
    _ ≤ ((S0 ∪ S1) ∪ S2).card + S3.card := Finset.card_union_le _ _
    _ ≤ (S0 ∪ S1).card + S2.card + S3.card := by gcongr; exact Finset.card_union_le _ _
    _ ≤ S0.card + S1.card + S2.card + S3.card := by gcongr; exact Finset.card_union_le _ _
    _ = 4 * L := by rw [hc0, hc1, hc2, hc3]; omega

/-- Counting bound on the number of active four-spin terms at scale `r` and separation `p`. -/
theorem card_nonzero_fourSpin_le_min (w₀ : ℤ) (L r p : ℕ) :
    ((Finset.Ico (-(((2 * p + 2) * 2 ^ r : ℕ) : ℤ)) (L : ℤ)).filter
      (fun i : ℤ ↦
        thueMorseFourSpinFactor (patchExcitation thueMorseConfig 0 w₀ L) r p i ≠ 0)).card ≤
      min (2 * ((2 * p + 2) * 2 ^ r)) (4 * L) :=
  le_min (card_nonzero_fourSpin_le_two_mul_span w₀ L r p)
    (card_nonzero_fourSpin_le_four_mul_length w₀ L r p)

private theorem sum_fourSpin_le_mul_card (w₀ : ℤ) (L r p : ℕ) :
    ∑ i ∈ Finset.Ico (-(((2 * p + 2) * 2 ^ r : ℕ) : ℤ)) (L : ℤ),
      (thueMorseFourSpinFactor (patchExcitation thueMorseConfig 0 w₀ L) r p i : ℝ) ≤
      16 * (((Finset.Ico (-(((2 * p + 2) * 2 ^ r : ℕ) : ℤ)) (L : ℤ)).filter
        (fun i : ℤ ↦
          thueMorseFourSpinFactor
            (patchExcitation thueMorseConfig 0 w₀ L) r p i ≠ 0)).card : ℝ) := by
  set S := Finset.Ico (-(((2 * p + 2) * 2 ^ r : ℕ) : ℤ)) (L : ℤ)
  set F := S.filter (fun i : ℤ ↦
    thueMorseFourSpinFactor (patchExcitation thueMorseConfig 0 w₀ L) r p i ≠ 0)
  have hsum : ∑ i ∈ S,
      (thueMorseFourSpinFactor (patchExcitation thueMorseConfig 0 w₀ L) r p i : ℝ) =
      ∑ i ∈ F,
        (thueMorseFourSpinFactor (patchExcitation thueMorseConfig 0 w₀ L) r p i : ℝ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with h
    · rfl
    · push Not at h
      simp [h]
  rw [hsum]
  calc
    ∑ i ∈ F, (thueMorseFourSpinFactor (patchExcitation thueMorseConfig 0 w₀ L) r p i : ℝ)
      ≤ ∑ _i ∈ F, (16 : ℝ) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact_mod_cast thueMorseFourSpinFactor_le _ r p i
    _ = 16 * (F.card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

private theorem thueMorseHrp_le_short {J : ℕ → ℕ → ℝ} {α : ℝ}
    (hJ : ∀ r p, J r p ≤ 1 / (((2 * p + 2) * 2 ^ r : ℕ) : ℝ) ^ α)
    (w₀ : ℤ) (L r p : ℕ) :
    thueMorseHrp J w₀ L r p ≤
      32 / (((2 ^ (r + 1) : ℕ) : ℝ) ^ (α - 1) * ((p + 1 : ℕ) : ℝ) ^ (α - 1)) := by
  set d : ℕ := (2 * p + 2) * 2 ^ r
  have hd_eq : d = (2 ^ (r + 1)) * (p + 1) := by
    dsimp [d]
    rw [pow_succ']
    ring
  have hd_pos : (0 : ℝ) < (d : ℝ) := by
    have : 0 < d := by positivity
    exact_mod_cast this
  have hsum_le : ∑ i ∈ Finset.Ico (-(d : ℤ)) (L : ℤ),
      (thueMorseFourSpinFactor (patchExcitation thueMorseConfig 0 w₀ L) r p i : ℝ) ≤
      32 * (d : ℝ) := by
    have h1 := sum_fourSpin_le_mul_card w₀ L r p
    have h2 : (((Finset.Ico (-(d : ℤ)) (L : ℤ)).filter
        (fun i : ℤ ↦
          thueMorseFourSpinFactor (patchExcitation thueMorseConfig 0 w₀ L) r p i ≠ 0)).card : ℝ) ≤
        2 * (d : ℝ) := by
      exact_mod_cast card_nonzero_fourSpin_le_two_mul_span w₀ L r p
    linarith
  have hsum_nn : 0 ≤ ∑ i ∈ Finset.Ico (-(d : ℤ)) (L : ℤ),
      (thueMorseFourSpinFactor (patchExcitation thueMorseConfig 0 w₀ L) r p i : ℝ) := by
    refine Finset.sum_nonneg fun i _ ↦ ?_
    exact_mod_cast thueMorseFourSpinFactor_nonneg _ r p i
  rw [thueMorseHrp_def]
  calc
    J r p * ∑ i ∈ Finset.Ico (-(d : ℤ)) (L : ℤ),
        (thueMorseFourSpinFactor (patchExcitation thueMorseConfig 0 w₀ L) r p i : ℝ)
      ≤ (1 / (d : ℝ) ^ α) * (32 * (d : ℝ)) := by
          exact mul_le_mul (hJ r p) hsum_le hsum_nn (by positivity)
    _ = 32 / (d : ℝ) ^ (α - 1) := by
          rw [Real.rpow_sub hd_pos, Real.rpow_one]
          field_simp [hd_pos.ne', (Real.rpow_pos_of_pos hd_pos α).ne']
    _ = 32 / (((2 ^ (r + 1) : ℕ) : ℝ) ^ (α - 1) * ((p + 1 : ℕ) : ℝ) ^ (α - 1)) := by
          rw [hd_eq, Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]

private theorem thueMorseHrp_le_long {J : ℕ → ℕ → ℝ} {α : ℝ}
    (hJ : ∀ r p, J r p ≤ 1 / (((2 * p + 2) * 2 ^ r : ℕ) : ℝ) ^ α)
    (w₀ : ℤ) (L r p : ℕ) :
    thueMorseHrp J w₀ L r p ≤
      64 * (L : ℝ) / (((2 ^ (r + 1) : ℕ) : ℝ) ^ α * ((p + 1 : ℕ) : ℝ) ^ α) := by
  set d : ℕ := (2 * p + 2) * 2 ^ r
  have hd_eq : d = (2 ^ (r + 1)) * (p + 1) := by
    dsimp [d]
    rw [pow_succ']
    ring
  have hsum_le : ∑ i ∈ Finset.Ico (-(d : ℤ)) (L : ℤ),
      (thueMorseFourSpinFactor (patchExcitation thueMorseConfig 0 w₀ L) r p i : ℝ) ≤
      64 * (L : ℝ) := by
    have h1 := sum_fourSpin_le_mul_card w₀ L r p
    have h2 : (((Finset.Ico (-(d : ℤ)) (L : ℤ)).filter
        (fun i : ℤ ↦
          thueMorseFourSpinFactor (patchExcitation thueMorseConfig 0 w₀ L) r p i ≠ 0)).card : ℝ) ≤
        4 * (L : ℝ) := by
      exact_mod_cast card_nonzero_fourSpin_le_four_mul_length w₀ L r p
    linarith
  have hsum_nn : 0 ≤ ∑ i ∈ Finset.Ico (-(d : ℤ)) (L : ℤ),
      (thueMorseFourSpinFactor (patchExcitation thueMorseConfig 0 w₀ L) r p i : ℝ) := by
    refine Finset.sum_nonneg fun i _ ↦ ?_
    exact_mod_cast thueMorseFourSpinFactor_nonneg _ r p i
  rw [thueMorseHrp_def]
  calc
    J r p * ∑ i ∈ Finset.Ico (-(d : ℤ)) (L : ℤ),
        (thueMorseFourSpinFactor (patchExcitation thueMorseConfig 0 w₀ L) r p i : ℝ)
      ≤ (1 / (d : ℝ) ^ α) * (64 * (L : ℝ)) := by
          exact mul_le_mul (hJ r p) hsum_le hsum_nn (by positivity)
    _ = 64 * (L : ℝ) / (d : ℝ) ^ α := by ring
    _ = 64 * (L : ℝ) / (((2 ^ (r + 1) : ℕ) : ℝ) ^ α * ((p + 1 : ℕ) : ℝ) ^ α) := by
          rw [hd_eq, Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]

private theorem summable_thueMorseHrp {J : ℕ → ℕ → ℝ} {α : ℝ} (hα : 1 < α)
    (hJ0 : ∀ r p, 0 ≤ J r p)
    (hJ : ∀ r p, J r p ≤ 1 / (((2 * p + 2) * 2 ^ r : ℕ) : ℝ) ^ α)
    (w₀ : ℤ) (L r : ℕ) :
    Summable (fun p : ℕ ↦ thueMorseHrp J w₀ L r p) := by
  have hbase : Summable (fun p : ℕ ↦ ((p + 1 : ℕ) : ℝ) ^ (-α)) := by
    have h1 : Summable (fun n : ℕ ↦ ((n : ℝ) ^ α)⁻¹) := Real.summable_nat_rpow_inv.mpr hα
    have h2 : Summable (fun p : ℕ ↦ (((p + 1 : ℕ) : ℝ) ^ α)⁻¹) :=
      (summable_nat_add_iff 1).mpr h1
    refine h2.congr fun p ↦ ?_
    rw [Real.rpow_neg (by positivity)]
  have hdom : Summable (fun p : ℕ ↦
      (64 * (L : ℝ) / ((2 ^ (r + 1) : ℕ) : ℝ) ^ α) * ((p + 1 : ℕ) : ℝ) ^ (-α)) :=
    hbase.mul_left _
  refine Summable.of_nonneg_of_le (fun p ↦ thueMorseHrp_nonneg hJ0 w₀ L r p) (fun p ↦ ?_) hdom
  have hle := thueMorseHrp_le_long hJ w₀ L r p
  refine hle.trans_eq ?_
  rw [Real.rpow_neg (by positivity)]
  ring

private theorem inv_rpow_sub_one_le_diff {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) (k : ℕ) :
    1 / ((k + 1 : ℕ) : ℝ) ^ (α - 1) ≤
      (((k + 1 : ℕ) : ℝ) ^ (2 - α) - (k : ℝ) ^ (2 - α)) / (2 - α) := by
  have h2α : 0 < 2 - α := by linarith
  rcases k with _ | k
  · simp only [Nat.cast_zero, zero_add, Nat.cast_one, Real.one_rpow, div_one,
      Real.zero_rpow h2α.ne', sub_zero]
    rw [le_div_iff₀ h2α]
    linarith
  · set a : ℝ := ((k + 1 : ℕ) : ℝ)
    set b : ℝ := ((k + 2 : ℕ) : ℝ)
    have ha : 0 < a := by positivity
    have hab : a < b := by
      dsimp [a, b]
      exact_mod_cast Nat.lt_succ_self (k + 1)
    have hba : b - a = 1 := by
      dsimp [a, b]
      push_cast
      ring
    have hcont : ContinuousOn (fun x : ℝ ↦ x ^ (2 - α)) (Set.Icc a b) :=
      fun x hx ↦
        (Real.continuousAt_rpow_const x (2 - α)
          (Or.inl (lt_of_lt_of_le ha hx.1).ne')).continuousWithinAt
    have hdiff : DifferentiableOn ℝ (fun x : ℝ ↦ x ^ (2 - α)) (Set.Ioo a b) :=
      fun x hx ↦
        (Real.hasDerivAt_rpow_const
          (Or.inl (lt_trans ha hx.1).ne')).differentiableAt.differentiableWithinAt
    rcases exists_deriv_eq_slope (fun x : ℝ ↦ x ^ (2 - α)) hab hcont hdiff with ⟨c, hc, hderiv⟩
    have hc_pos : 0 < c := lt_trans ha hc.1
    have hd : deriv (fun x : ℝ ↦ x ^ (2 - α)) c = (2 - α) * c ^ (1 - α) := by
      have hhas := Real.hasDerivAt_rpow_const (x := c) (p := 2 - α) (Or.inl hc_pos.ne')
      have heq : 2 - α - 1 = 1 - α := by ring
      rw [heq] at hhas
      exact hhas.deriv
    rw [hd, hba, div_one] at hderiv
    have hmono : b ^ (1 - α) ≤ c ^ (1 - α) :=
      Real.rpow_le_rpow_of_nonpos hc_pos hc.2.le (by linarith)
    have hmul : (2 - α) * b ^ (1 - α) ≤ b ^ (2 - α) - a ^ (2 - α) := by
      calc
        (2 - α) * b ^ (1 - α) ≤ (2 - α) * c ^ (1 - α) := by gcongr
        _ = b ^ (2 - α) - a ^ (2 - α) := hderiv
    have hrewrite : 1 / b ^ (α - 1) = b ^ (1 - α) := by
      rw [show (1 - α : ℝ) = -(α - 1) by ring, Real.rpow_neg (lt_trans ha hab).le, one_div]
    rw [hrewrite, le_div_iff₀ h2α]
    linarith

private theorem sum_range_inv_rpow_sub_one_le {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) (K : ℕ) :
    ∑ p ∈ Finset.range K, 1 / ((p + 1 : ℕ) : ℝ) ^ (α - 1) ≤ (K : ℝ) ^ (2 - α) / (2 - α) := by
  have h2α : 0 < 2 - α := by linarith
  calc
    ∑ p ∈ Finset.range K, 1 / ((p + 1 : ℕ) : ℝ) ^ (α - 1)
      ≤ ∑ p ∈ Finset.range K, (((p + 1 : ℕ) : ℝ) ^ (2 - α) - (p : ℝ) ^ (2 - α)) / (2 - α) :=
        Finset.sum_le_sum fun p _ ↦ inv_rpow_sub_one_le_diff hα1 hα2 p
    _ = (∑ p ∈ Finset.range K, (((p + 1 : ℕ) : ℝ) ^ (2 - α) - (p : ℝ) ^ (2 - α))) / (2 - α) := by
        rw [Finset.sum_div]
    _ = ((K : ℝ) ^ (2 - α) - (0 : ℝ) ^ (2 - α)) / (2 - α) := by
        rw [Finset.sum_range_sub (fun n : ℕ ↦ (n : ℝ) ^ (2 - α)) K, Nat.cast_zero]
    _ = (K : ℝ) ^ (2 - α) / (2 - α) := by
        rw [Real.zero_rpow h2α.ne', sub_zero]

private theorem inv_rpow_le_diff {α : ℝ} (hα1 : 1 < α) {n : ℕ} (hn : 1 ≤ n) :
    1 / ((n + 1 : ℕ) : ℝ) ^ α ≤
      ((n : ℝ) ^ (1 - α) - ((n + 1 : ℕ) : ℝ) ^ (1 - α)) / (α - 1) := by
  have hα1' : 0 < α - 1 := by linarith
  set a : ℝ := (n : ℝ)
  set b : ℝ := ((n + 1 : ℕ) : ℝ)
  have ha : 0 < a := by
    dsimp [a]
    exact_mod_cast hn
  have hab : a < b := by
    dsimp [a, b]
    exact_mod_cast Nat.lt_succ_self n
  have hba : b - a = 1 := by
    dsimp [a, b]
    push_cast
    ring
  have hcont : ContinuousOn (fun x : ℝ ↦ -(x ^ (1 - α))) (Set.Icc a b) :=
    fun x hx ↦
      ((Real.continuousAt_rpow_const x (1 - α)
        (Or.inl (lt_of_lt_of_le ha hx.1).ne')).neg).continuousWithinAt
  have hdiff : DifferentiableOn ℝ (fun x : ℝ ↦ -(x ^ (1 - α))) (Set.Ioo a b) :=
    fun x hx ↦
      ((Real.hasDerivAt_rpow_const
        (Or.inl (lt_trans ha hx.1).ne')).neg).differentiableAt.differentiableWithinAt
  rcases exists_deriv_eq_slope (fun x : ℝ ↦ -(x ^ (1 - α))) hab hcont hdiff with ⟨c, hc, hderiv⟩
  have hc_pos : 0 < c := lt_trans ha hc.1
  have hd : deriv (fun x : ℝ ↦ -(x ^ (1 - α))) c = (α - 1) * c ^ (-α) := by
    have hhas := (Real.hasDerivAt_rpow_const (x := c) (p := 1 - α) (Or.inl hc_pos.ne')).neg
    have hval : deriv (fun x : ℝ ↦ -(x ^ (1 - α))) c = -((1 - α) * c ^ (1 - α - 1)) := hhas.deriv
    have heq1 : 1 - α - 1 = -α := by ring
    rw [hval, heq1]
    ring
  rw [hd, hba, div_one] at hderiv
  have hmono : b ^ (-α) ≤ c ^ (-α) :=
    Real.rpow_le_rpow_of_nonpos hc_pos hc.2.le (by linarith)
  have hmul : (α - 1) * b ^ (-α) ≤ a ^ (1 - α) - b ^ (1 - α) := by
    calc
      (α - 1) * b ^ (-α) ≤ (α - 1) * c ^ (-α) := by gcongr
      _ = -(b ^ (1 - α)) - -(a ^ (1 - α)) := hderiv
      _ = a ^ (1 - α) - b ^ (1 - α) := by ring
  have hrewrite : 1 / b ^ α = b ^ (-α) := by
    rw [Real.rpow_neg (lt_trans ha hab).le, one_div]
  rw [hrewrite, le_div_iff₀ hα1']
  linarith

private theorem tsum_inv_rpow_shift_le {α : ℝ} (hα1 : 1 < α) {K : ℕ} (hK : 1 ≤ K) :
    ∑' m : ℕ, 1 / ((K + m + 1 : ℕ) : ℝ) ^ α ≤ (K : ℝ) ^ (1 - α) / (α - 1) := by
  have hα1' : 0 < α - 1 := by linarith
  have hs : Summable (fun m : ℕ ↦ 1 / ((K + m + 1 : ℕ) : ℝ) ^ α) := by
    have h1 : Summable (fun n : ℕ ↦ ((n : ℝ) ^ α)⁻¹) := Real.summable_nat_rpow_inv.mpr hα1
    have h2 : Summable (fun m : ℕ ↦ (((m + (K + 1) : ℕ) : ℝ) ^ α)⁻¹) :=
      (summable_nat_add_iff (K + 1)).mpr h1
    refine h2.congr fun m ↦ ?_
    rw [one_div, show m + (K + 1) = K + m + 1 by omega]
  refine hs.tsum_le_of_sum_range_le fun N ↦ ?_
  calc
    ∑ m ∈ Finset.range N, 1 / ((K + m + 1 : ℕ) : ℝ) ^ α
      ≤ ∑ m ∈ Finset.range N,
          (((K + m : ℕ) : ℝ) ^ (1 - α) - ((K + m + 1 : ℕ) : ℝ) ^ (1 - α)) / (α - 1) := by
        refine Finset.sum_le_sum fun m _ ↦ inv_rpow_le_diff hα1 (by omega)
    _ = (∑ m ∈ Finset.range N,
          (((K + m : ℕ) : ℝ) ^ (1 - α) - ((K + (m + 1) : ℕ) : ℝ) ^ (1 - α))) / (α - 1) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [add_assoc]
    _ = ((K : ℝ) ^ (1 - α) - ((K + N : ℕ) : ℝ) ^ (1 - α)) / (α - 1) := by
        rw [Finset.sum_range_sub' (fun m : ℕ ↦ ((K + m : ℕ) : ℝ) ^ (1 - α)) N, add_zero]
    _ ≤ (K : ℝ) ^ (1 - α) / (α - 1) := by
        have hnn : 0 ≤ ((K + N : ℕ) : ℝ) ^ (1 - α) := Real.rpow_nonneg (by positivity) _
        exact div_le_div_of_nonneg_right (by linarith) hα1'.le

private theorem tsum_inv_rpow_succ_le {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) :
    ∑' p : ℕ, 1 / ((p + 1 : ℕ) : ℝ) ^ α ≤ 2 / (α - 1) := by
  have hs : Summable (fun p : ℕ ↦ 1 / ((p + 1 : ℕ) : ℝ) ^ α) := by
    have h1 : Summable (fun n : ℕ ↦ ((n : ℝ) ^ α)⁻¹) := Real.summable_nat_rpow_inv.mpr hα1
    have h2 : Summable (fun p : ℕ ↦ (((p + 1 : ℕ) : ℝ) ^ α)⁻¹) :=
      (summable_nat_add_iff 1).mpr h1
    exact h2.congr fun p ↦ (one_div _).symm
  rw [hs.tsum_eq_zero_add]
  have htail := tsum_inv_rpow_shift_le hα1 (K := 1) le_rfl
  have hshift : (∑' p : ℕ, 1 / ((p + 1 + 1 : ℕ) : ℝ) ^ α) =
      ∑' m : ℕ, 1 / ((1 + m + 1 : ℕ) : ℝ) ^ α := by
    congr 1
    ext m
    rw [show m + 1 + 1 = 1 + m + 1 by omega]
  rw [hshift]
  simp only [zero_add, Nat.cast_one, Real.one_rpow, div_one] at htail ⊢
  have hα1' : 0 < α - 1 := by linarith
  have h1 : (1 : ℝ) ≤ 1 / (α - 1) := by
    rw [le_div_iff₀ hα1']
    linarith
  calc
    1 + ∑' m : ℕ, 1 / ((1 + m + 1 : ℕ) : ℝ) ^ α
      ≤ 1 / (α - 1) + 1 / (α - 1) := add_le_add h1 htail
    _ = 2 / (α - 1) := by ring

/-- Scale-`r` power-law energy bound for $1 < \alpha < 2$:
$H_r(Y \mid X_{TM}) \le \frac{64}{(\alpha - 1)(2 - \alpha)} \cdot \frac{L^{2 - \alpha}}{2^r}$. -/
theorem thueMorseHr_le {J : ℕ → ℕ → ℝ} {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2)
    (hJ0 : ∀ r p, 0 ≤ J r p)
    (hJ : ∀ r p, J r p ≤ 1 / (((2 * p + 2) * 2 ^ r : ℕ) : ℝ) ^ α)
    (w₀ : ℤ) (L r : ℕ) :
    thueMorseHr J w₀ L r ≤
      (64 / ((α - 1) * (2 - α))) * (L : ℝ) ^ (2 - α) / (2 ^ r : ℝ) := by
  have hα1' : 0 < α - 1 := by linarith
  have h2α : 0 < 2 - α := by linarith
  have hs := summable_thueMorseHrp hα1 hJ0 hJ w₀ L r
  set B : ℕ := 2 ^ (r + 1)
  have hB_pos : (0 : ℝ) < (B : ℝ) := by positivity
  have hB_cast : (B : ℝ) = 2 * (2 ^ r : ℝ) := by
    dsimp [B]
    rw [pow_succ']
    push_cast
    ring
  rcases Nat.eq_zero_or_pos L with rfl | hL_pos
  · have hzero : ∀ p : ℕ, thueMorseHrp J w₀ 0 r p = 0 := by
      intro p
      have h0 := thueMorseHrp_nonneg hJ0 w₀ 0 r p
      have h1 := thueMorseHrp_le_long hJ w₀ 0 r p
      simp only [Nat.cast_zero, mul_zero, zero_div] at h1
      linarith
    rw [thueMorseHr_def, tsum_congr hzero, tsum_zero]
    positivity
  have hLr_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
  by_cases hLB : L < B
  · -- Case 1: L < 2^(r+1); use the long-range bound for all p.
    have hdom_s : Summable (fun p : ℕ ↦
        (64 * (L : ℝ) / (B : ℝ) ^ α) * (1 / ((p + 1 : ℕ) : ℝ) ^ α)) := by
      have h1 : Summable (fun n : ℕ ↦ ((n : ℝ) ^ α)⁻¹) := Real.summable_nat_rpow_inv.mpr hα1
      have h2 : Summable (fun p : ℕ ↦ 1 / ((p + 1 : ℕ) : ℝ) ^ α) :=
        ((summable_nat_add_iff 1).mpr h1).congr fun p ↦ (one_div _).symm
      exact h2.mul_left _
    have hle_sum : thueMorseHr J w₀ L r ≤
        (64 * (L : ℝ) / (B : ℝ) ^ α) * ∑' p : ℕ, 1 / ((p + 1 : ℕ) : ℝ) ^ α := by
      rw [thueMorseHr_def, ← tsum_mul_left]
      refine hs.tsum_le_tsum (fun p ↦ ?_) hdom_s
      have h := thueMorseHrp_le_long hJ w₀ L r p
      exact h.trans_eq (by ring)
    have hratio : (L : ℝ) / (B : ℝ) ≤ 1 := by
      rw [div_le_one hB_pos]
      exact_mod_cast hLB.le
    have hpow_le : ((L : ℝ) / (B : ℝ)) ^ (α - 1) ≤ 1 :=
      Real.rpow_le_one (by positivity) hratio hα1'.le
    have hL_id : (L : ℝ) / (B : ℝ) ^ α =
        ((L : ℝ) / (B : ℝ)) ^ (α - 1) * ((L : ℝ) ^ (2 - α) / (B : ℝ)) := by
      rw [Real.div_rpow hLr_pos.le hB_pos.le]
      have h1 : (L : ℝ) ^ (α - 1) * (L : ℝ) ^ (2 - α) = (L : ℝ) := by
        rw [← Real.rpow_add hLr_pos, show (α - 1) + (2 - α) = 1 by ring, Real.rpow_one]
      have h2 : (B : ℝ) ^ (α - 1) * (B : ℝ) = (B : ℝ) ^ α := by
        conv_lhs => arg 2; rw [← Real.rpow_one (B : ℝ)]
        rw [← Real.rpow_add hB_pos, show (α - 1) + 1 = α by ring]
      rw [div_mul_div_comm, h1, h2]
    have hL_bound : (L : ℝ) / (B : ℝ) ^ α ≤ (L : ℝ) ^ (2 - α) / (B : ℝ) := by
      rw [hL_id]
      have hnn : 0 ≤ (L : ℝ) ^ (2 - α) / (B : ℝ) := by positivity
      calc
        ((L : ℝ) / (B : ℝ)) ^ (α - 1) * ((L : ℝ) ^ (2 - α) / (B : ℝ))
          ≤ 1 * ((L : ℝ) ^ (2 - α) / (B : ℝ)) := by gcongr
        _ = (L : ℝ) ^ (2 - α) / (B : ℝ) := one_mul _
    calc
      thueMorseHr J w₀ L r
        ≤ (64 * ((L : ℝ) / (B : ℝ) ^ α)) * (2 / (α - 1)) := by
            have h1 := tsum_inv_rpow_succ_le hα1 hα2
            have hnn : 0 ≤ 64 * (L : ℝ) / (B : ℝ) ^ α := by positivity
            calc
              thueMorseHr J w₀ L r
                ≤ (64 * (L : ℝ) / (B : ℝ) ^ α) * (2 / (α - 1)) :=
                  hle_sum.trans (mul_le_mul_of_nonneg_left h1 hnn)
              _ = (64 * ((L : ℝ) / (B : ℝ) ^ α)) * (2 / (α - 1)) := by ring
      _ ≤ (64 * ((L : ℝ) ^ (2 - α) / (B : ℝ))) * (2 / (α - 1)) := by gcongr
      _ = (64 / (α - 1)) * (L : ℝ) ^ (2 - α) / (2 ^ r : ℝ) := by
            rw [hB_cast]
            ring
      _ ≤ (64 / ((α - 1) * (2 - α))) * (L : ℝ) ^ (2 - α) / (2 ^ r : ℝ) := by
            have hcoeff : 64 / (α - 1) ≤ 64 / ((α - 1) * (2 - α)) := by
              rw [div_le_div_iff₀ hα1' (mul_pos hα1' h2α)]
              nlinarith
            gcongr
  · -- Case 2: 2^(r+1) ≤ L; split at K = L / 2^(r+1) ≥ 1.
    set K : ℕ := L / B
    have hK_pos : 1 ≤ K := Nat.div_pos (not_lt.mp hLB) (by positivity)
    have hKr_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
    have hKB_le : (K : ℝ) * (B : ℝ) ≤ (L : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self L B
    have hL_le_2KB : (L : ℝ) ≤ 2 * (K : ℝ) * (B : ℝ) := by
      have h1 : L < (K + 1) * B := by
        have := Nat.lt_div_mul_add (a := L) (b := B) (by positivity)
        rw [Nat.add_mul, one_mul]
        exact this
      have h2 : K + 1 ≤ 2 * K := by omega
      have h3 : (K + 1) * B ≤ 2 * K * B := Nat.mul_le_mul_right B h2
      exact_mod_cast le_trans h1.le h3
    rw [thueMorseHr_def, ← hs.sum_add_tsum_nat_add K]
    -- Part 1: finite sum over p < K
    have hpart1 : ∑ p ∈ Finset.range K, thueMorseHrp J w₀ L r p ≤
        (16 / (2 - α)) * (L : ℝ) ^ (2 - α) / (2 ^ r : ℝ) := by
      have h1 : ∑ p ∈ Finset.range K, thueMorseHrp J w₀ L r p ≤
          (32 / (B : ℝ) ^ (α - 1)) * ∑ p ∈ Finset.range K, 1 / ((p + 1 : ℕ) : ℝ) ^ (α - 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun p _ ↦ ?_
        exact (thueMorseHrp_le_short hJ w₀ L r p).trans_eq (by ring)
      have hK_div : (K : ℝ) ≤ (L : ℝ) / (B : ℝ) := by
        rw [le_div_iff₀ hB_pos]
        exact hKB_le
      have hK_rpow : (K : ℝ) ^ (2 - α) ≤ (L : ℝ) ^ (2 - α) / (B : ℝ) ^ (2 - α) := by
        rw [← Real.div_rpow hLr_pos.le hB_pos.le]
        exact Real.rpow_le_rpow hKr_pos.le hK_div h2α.le
      have hB_exp : (B : ℝ) ^ (α - 1) * (B : ℝ) ^ (2 - α) = (B : ℝ) := by
        rw [← Real.rpow_add hB_pos, show (α - 1) + (2 - α) = 1 by ring, Real.rpow_one]
      calc
        ∑ p ∈ Finset.range K, thueMorseHrp J w₀ L r p
          ≤ (32 / (B : ℝ) ^ (α - 1)) * ((K : ℝ) ^ (2 - α) / (2 - α)) :=
            h1.trans (mul_le_mul_of_nonneg_left (sum_range_inv_rpow_sub_one_le hα1 hα2 K)
              (by positivity))
        _ ≤ (32 / (B : ℝ) ^ (α - 1)) * (((L : ℝ) ^ (2 - α) / (B : ℝ) ^ (2 - α)) / (2 - α)) := by
            gcongr
        _ = (32 / (2 - α)) * (L : ℝ) ^ (2 - α) / ((B : ℝ) ^ (α - 1) * (B : ℝ) ^ (2 - α)) := by
            ring
        _ = (16 / (2 - α)) * (L : ℝ) ^ (2 - α) / (2 ^ r : ℝ) := by
            rw [hB_exp, hB_cast]
            ring
    -- Part 2: tail sum over p = m + K
    have hpart2 : ∑' m : ℕ, thueMorseHrp J w₀ L r (m + K) ≤
        (64 / (α - 1)) * (L : ℝ) ^ (2 - α) / (2 ^ r : ℝ) := by
      have hs_tail : Summable (fun m : ℕ ↦ thueMorseHrp J w₀ L r (m + K)) :=
        (summable_nat_add_iff K).mpr hs
      have hdom_tail : Summable (fun m : ℕ ↦
          (64 * (L : ℝ) / (B : ℝ) ^ α) * (1 / ((K + m + 1 : ℕ) : ℝ) ^ α)) := by
        have h1 : Summable (fun n : ℕ ↦ ((n : ℝ) ^ α)⁻¹) := Real.summable_nat_rpow_inv.mpr hα1
        have h2 : Summable (fun m : ℕ ↦ 1 / ((K + m + 1 : ℕ) : ℝ) ^ α) :=
          ((summable_nat_add_iff (K + 1)).mpr h1).congr fun m ↦ by
            rw [one_div, show m + (K + 1) = K + m + 1 by omega]
        exact h2.mul_left _
      have h1 : ∑' m : ℕ, thueMorseHrp J w₀ L r (m + K) ≤
          (64 * (L : ℝ) / (B : ℝ) ^ α) * ∑' m : ℕ, 1 / ((K + m + 1 : ℕ) : ℝ) ^ α := by
        rw [← tsum_mul_left]
        refine hs_tail.tsum_le_tsum (fun m ↦ ?_) hdom_tail
        have h := thueMorseHrp_le_long hJ w₀ L r (m + K)
        rw [show m + K + 1 = K + m + 1 by omega] at h
        exact h.trans_eq (by ring)
      have hdiv_le_K : (L : ℝ) / (2 * (B : ℝ)) ≤ (K : ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      have hK_neg : (K : ℝ) ^ (1 - α) ≤ ((L : ℝ) / (2 * (B : ℝ))) ^ (1 - α) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hdiv_le_K (by linarith)
      have h2_le : (2 : ℝ) ^ (α - 1) ≤ 2 := by
        calc
          (2 : ℝ) ^ (α - 1) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 2 := Real.rpow_one 2
      have hK_bound : (K : ℝ) ^ (1 - α) ≤
          2 * (L : ℝ) ^ (1 - α) * (B : ℝ) ^ (α - 1) := by
        refine hK_neg.trans ?_
        rw [Real.div_rpow hLr_pos.le (by positivity),
          Real.mul_rpow (by norm_num) hB_pos.le,
          show (1 - α : ℝ) = -(α - 1) by ring,
          Real.rpow_neg hLr_pos.le,
          Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
          Real.rpow_neg hB_pos.le]
        have heq :
            ((L : ℝ) ^ (α - 1))⁻¹ / (((2 : ℝ) ^ (α - 1))⁻¹ * ((B : ℝ) ^ (α - 1))⁻¹) =
              (2 : ℝ) ^ (α - 1) * ((L : ℝ) ^ (α - 1))⁻¹ * (B : ℝ) ^ (α - 1) := by
          field_simp [(Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (α - 1)).ne',
            (Real.rpow_pos_of_pos hB_pos (α - 1)).ne',
            (Real.rpow_pos_of_pos hLr_pos (α - 1)).ne']
        rw [heq]
        gcongr
      have hL_exp : (L : ℝ) * (L : ℝ) ^ (1 - α) = (L : ℝ) ^ (2 - α) := by
        conv_lhs => arg 1; rw [← Real.rpow_one (L : ℝ)]
        rw [← Real.rpow_add hLr_pos, show 1 + (1 - α) = 2 - α by ring]
      have hB_exp : (B : ℝ) ^ (α - 1) / (B : ℝ) ^ α = 1 / (B : ℝ) := by
        rw [← Real.rpow_sub hB_pos, show (α - 1) - α = -1 by ring,
          Real.rpow_neg_one, one_div]
      calc
        ∑' m : ℕ, thueMorseHrp J w₀ L r (m + K)
          ≤ (64 * (L : ℝ) / (B : ℝ) ^ α) * ((K : ℝ) ^ (1 - α) / (α - 1)) :=
            h1.trans (mul_le_mul_of_nonneg_left (tsum_inv_rpow_shift_le hα1 hK_pos) (by positivity))
        _ ≤ (64 * (L : ℝ) / (B : ℝ) ^ α) *
              ((2 * (L : ℝ) ^ (1 - α) * (B : ℝ) ^ (α - 1)) / (α - 1)) := by
            gcongr
        _ = (128 / (α - 1)) * ((L : ℝ) * (L : ℝ) ^ (1 - α)) *
              ((B : ℝ) ^ (α - 1) / (B : ℝ) ^ α) := by
            ring
        _ = (64 / (α - 1)) * (L : ℝ) ^ (2 - α) / (2 ^ r : ℝ) := by
            rw [hL_exp, hB_exp, hB_cast]
            ring
    have hcoeff : 16 / (2 - α) + 64 / (α - 1) ≤ 64 / ((α - 1) * (2 - α)) := by
      have h1 : 16 / (2 - α) + 64 / (α - 1) =
          (16 * (α - 1) + 64 * (2 - α)) / ((α - 1) * (2 - α)) := by
        field_simp [hα1'.ne', h2α.ne']
      rw [h1]
      exact div_le_div_of_nonneg_right (by linarith) (mul_pos hα1' h2α).le
    calc
      ∑ p ∈ Finset.range K, thueMorseHrp J w₀ L r p +
          ∑' m : ℕ, thueMorseHrp J w₀ L r (m + K)
        ≤ (16 / (2 - α)) * (L : ℝ) ^ (2 - α) / (2 ^ r : ℝ) +
            (64 / (α - 1)) * (L : ℝ) ^ (2 - α) / (2 ^ r : ℝ) := add_le_add hpart1 hpart2
      _ = (16 / (2 - α) + 64 / (α - 1)) * (L : ℝ) ^ (2 - α) / (2 ^ r : ℝ) := by ring
      _ ≤ (64 / ((α - 1) * (2 - α))) * (L : ℝ) ^ (2 - α) / (2 ^ r : ℝ) := by gcongr

/-- For an aligned dyadic Thue-Morse patch at scale `2 * n₀`, all interaction terms with
`r < 2 * n₀` vanish identically. -/
theorem thueMorseHr_tmPatch_eq_zero_of_lt (J : ℕ → ℕ → ℝ) (n₀ M r : ℕ) (hr : r < 2 * n₀) :
    thueMorseHr J (tmSourceStart n₀ M : ℤ) (tmPatchLength n₀ M) r = 0 := by
  have hbl : HasThueMorseBlocks (r + 1)
      (patchExcitation thueMorseConfig 0 (tmSourceStart n₀ M : ℤ) (tmPatchLength n₀ M)) :=
    (hasThueMorseBlocks_tmPatch n₀ M).of_le (by omega)
  have hzero : ∀ p : ℕ, thueMorseHrp J (tmSourceStart n₀ M : ℤ) (tmPatchLength n₀ M) r p = 0 := by
    intro p
    rw [thueMorseHrp_def]
    have hsum : ∑ i ∈ Finset.Ico (-(((2 * p + 2) * 2 ^ r : ℕ) : ℤ)) (tmPatchLength n₀ M : ℤ),
        (thueMorseFourSpinFactor
          (patchExcitation thueMorseConfig 0 (tmSourceStart n₀ M : ℤ) (tmPatchLength n₀ M))
          r p i : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [thueMorseFourSpinFactor_eq_zero_of_hasThueMorseBlocks hbl p i, Int.cast_zero]
    rw [hsum, mul_zero]
  rw [thueMorseHr_def, tsum_congr hzero, tsum_zero]

/-- Total relative four-spin energy bound for the aligned dyadic Thue-Morse patch when
$1 < \alpha < 2$:
$H(Y \mid X_{TM}) \le \frac{128}{(\alpha - 1)(2 - \alpha)} \cdot \frac{L^{2 - \alpha}}{4^{n_0}}$. -/
theorem thueMorseTotalEnergy_le {J : ℕ → ℕ → ℝ} {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2)
    (hJ0 : ∀ r p, 0 ≤ J r p)
    (hJ : ∀ r p, J r p ≤ 1 / (((2 * p + 2) * 2 ^ r : ℕ) : ℝ) ^ α)
    (n₀ M : ℕ) :
    thueMorseTotalEnergy J (tmSourceStart n₀ M : ℤ) (tmPatchLength n₀ M) ≤
      (128 / ((α - 1) * (2 - α))) * ((tmPatchLength n₀ M : ℝ) ^ (2 - α)) / (4 ^ n₀ : ℝ) := by
  set w₀ : ℤ := (tmSourceStart n₀ M : ℤ)
  set L : ℕ := tmPatchLength n₀ M
  set C : ℝ := 64 / ((α - 1) * (2 - α))
  have hC_nn : 0 ≤ C := by
    dsimp [C]
    have : 0 < (α - 1) * (2 - α) := mul_pos (by linarith) (by linarith)
    positivity
  have hHr_nn : ∀ r : ℕ, 0 ≤ thueMorseHr J w₀ L r := fun r ↦
    tsum_nonneg fun p ↦ thueMorseHrp_nonneg hJ0 w₀ L r p
  have hgeom : Summable (fun r : ℕ ↦ (1 / 2 : ℝ) ^ r) :=
    summable_geometric_of_lt_one (by positivity) (by norm_num)
  have hdom : Summable (fun r : ℕ ↦ (C * (L : ℝ) ^ (2 - α)) * (1 / 2 : ℝ) ^ r) :=
    hgeom.mul_left _
  have hs_r : Summable (fun r : ℕ ↦ thueMorseHr J w₀ L r) := by
    refine Summable.of_nonneg_of_le hHr_nn (fun r ↦ ?_) hdom
    have h := thueMorseHr_le hα1 hα2 hJ0 hJ w₀ L r
    refine h.trans_eq ?_
    rw [one_div, inv_pow]
    ring
  rw [thueMorseTotalEnergy_def, ← hs_r.sum_add_tsum_nat_add (2 * n₀)]
  have hinit : ∑ r ∈ Finset.range (2 * n₀), thueMorseHr J w₀ L r = 0 := by
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    rw [Finset.mem_range] at hr
    exact thueMorseHr_tmPatch_eq_zero_of_lt J n₀ M r hr
  rw [hinit, zero_add]
  have hs_tail : Summable (fun k : ℕ ↦ thueMorseHr J w₀ L (k + 2 * n₀)) :=
    (summable_nat_add_iff (2 * n₀)).mpr hs_r
  have hdom_tail : Summable (fun k : ℕ ↦
      (C * (L : ℝ) ^ (2 - α) / (4 ^ n₀ : ℝ)) * (1 / 2 : ℝ) ^ k) :=
    hgeom.mul_left _
  calc
    ∑' k : ℕ, thueMorseHr J w₀ L (k + 2 * n₀)
      ≤ ∑' k : ℕ, (C * (L : ℝ) ^ (2 - α) / (4 ^ n₀ : ℝ)) * (1 / 2 : ℝ) ^ k := by
        refine hs_tail.tsum_le_tsum (fun k ↦ ?_) hdom_tail
        have h := thueMorseHr_le hα1 hα2 hJ0 hJ w₀ L (k + 2 * n₀)
        refine h.trans_eq ?_
        have hpow : (2 ^ (k + 2 * n₀) : ℝ) = (4 ^ n₀ : ℝ) * (2 ^ k : ℝ) := by
          rw [pow_add, pow_mul]
          norm_num
          ring
        rw [hpow, one_div, inv_pow]
        ring
    _ = (C * (L : ℝ) ^ (2 - α) / (4 ^ n₀ : ℝ)) * ∑' k : ℕ, (1 / 2 : ℝ) ^ k :=
        tsum_mul_left
    _ = (C * (L : ℝ) ^ (2 - α) / (4 ^ n₀ : ℝ)) * 2 := by
        rw [tsum_geometric_two]
    _ = (128 / ((α - 1) * (2 - α))) * ((L : ℝ) ^ (2 - α)) / (4 ^ n₀ : ℝ) := by
        dsimp [C]
        ring

private theorem thueMorse_instability_of_lt_two {α μ : ℝ} (hα1 : 1 < α) (hα2 : α < 2) (hμ : 0 < μ)
    {J : ℕ → ℕ → ℝ} (hJ0 : ∀ r p, 0 ≤ J r p)
    (hJ : ∀ r p, J r p ≤ 1 / (((2 * p + 2) * 2 ^ r : ℕ) : ℝ) ^ α) :
    ∃ (n₀ M : ℕ), 1 ≤ M ∧
      let w₀ : ℤ := (tmSourceStart n₀ M : ℤ)
      let L : ℕ := tmPatchLength n₀ M
      let Y : ℤ → Bool := patchExcitation thueMorseConfig 0 w₀ L
      1 ≤ L ∧
      IsFiniteExcitation thueMorseConfig Y ∧
      0 < thueMorseMoleculeDiff n₀ M ∧
      thueMorseTotalEnergy J w₀ L - μ * (thueMorseMoleculeDiff n₀ M : ℝ) < 0 := by
  set M : ℕ := 3
  set A : ℝ := (128 / ((α - 1) * (2 - α))) * ((4 ^ (M + 1) : ℕ) : ℝ) ^ (2 - α)
  set q : ℝ := (4 : ℝ) ^ (-(α - 1))
  have hq_nn : 0 ≤ q := Real.rpow_nonneg (by norm_num) _
  have hq_lt : q < 1 := by
    dsimp [q]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have htend : Tendsto (fun n₀ : ℕ ↦ A * q ^ n₀) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n₀ : ℕ ↦ q ^ n₀) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt
    simpa using h0.const_mul A
  have hev : ∀ᶠ n₀ : ℕ in atTop, A * q ^ n₀ < μ :=
    htend.eventually (gt_mem_nhds hμ)
  rcases (Filter.eventually_atTop.mp hev) with ⟨n₀, hn₀⟩
  have hsmall : A * q ^ n₀ < μ := hn₀ n₀ le_rfl
  refine ⟨n₀, M, by decide, tmPatchLength_pos n₀ M,
    isFiniteExcitation_patchExcitation thueMorseConfig 0 (tmSourceStart n₀ M : ℤ)
      (tmPatchLength n₀ M), ?_, ?_⟩
  · have hdiff := sub_two_le_thueMorseMoleculeDiff n₀ M
    omega
  · have hdiff : (1 : ℝ) ≤ (thueMorseMoleculeDiff n₀ M : ℝ) := by
      have hd := sub_two_le_thueMorseMoleculeDiff n₀ M
      have hd1 : (1 : ℤ) ≤ thueMorseMoleculeDiff n₀ M := by omega
      exact_mod_cast hd1
    have hL_le : (tmPatchLength n₀ M : ℝ) ≤ (4 ^ n₀ : ℝ) * ((4 ^ (M + 1) : ℕ) : ℝ) := by
      exact_mod_cast tmPatchLength_le n₀ M
    have hL_rpow : (tmPatchLength n₀ M : ℝ) ^ (2 - α) ≤
        (4 ^ n₀ : ℝ) ^ (2 - α) * ((4 ^ (M + 1) : ℕ) : ℝ) ^ (2 - α) := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      exact Real.rpow_le_rpow (by positivity) hL_le (by linarith)
    have hpow_id : (4 ^ n₀ : ℝ) ^ (2 - α) / (4 ^ n₀ : ℝ) = q ^ n₀ := by
      have h4_pos : (0 : ℝ) < (4 ^ n₀ : ℝ) := by positivity
      calc
        (4 ^ n₀ : ℝ) ^ (2 - α) / (4 ^ n₀ : ℝ)
          = (4 ^ n₀ : ℝ) ^ ((2 - α) - 1) := by
              conv_lhs => arg 2; rw [← Real.rpow_one (4 ^ n₀ : ℝ)]
              rw [← Real.rpow_sub h4_pos]
        _ = (4 ^ n₀ : ℝ) ^ (-(α - 1)) := by ring_nf
        _ = ((4 : ℝ) ^ (n₀ : ℝ)) ^ (-(α - 1)) := by rw [Real.rpow_natCast]
        _ = (4 : ℝ) ^ ((n₀ : ℝ) * (-(α - 1))) := by rw [← Real.rpow_mul (by norm_num)]
        _ = (4 : ℝ) ^ ((-(α - 1)) * (n₀ : ℝ)) := by ring_nf
        _ = q ^ n₀ := by rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
    have hE_le : thueMorseTotalEnergy J (tmSourceStart n₀ M : ℤ) (tmPatchLength n₀ M) ≤
        A * q ^ n₀ := by
      have h1 := thueMorseTotalEnergy_le hα1 hα2 hJ0 hJ n₀ M
      have hC_nn : 0 ≤ 128 / ((α - 1) * (2 - α)) := by
        have : 0 < (α - 1) * (2 - α) := mul_pos (by linarith) (by linarith)
        positivity
      calc
        thueMorseTotalEnergy J (tmSourceStart n₀ M : ℤ) (tmPatchLength n₀ M)
          ≤ (128 / ((α - 1) * (2 - α))) * ((tmPatchLength n₀ M : ℝ) ^ (2 - α)) / (4 ^ n₀ : ℝ) :=
            h1
        _ ≤ (128 / ((α - 1) * (2 - α))) *
              ((4 ^ n₀ : ℝ) ^ (2 - α) * ((4 ^ (M + 1) : ℕ) : ℝ) ^ (2 - α)) / (4 ^ n₀ : ℝ) := by
            gcongr
        _ = A * ((4 ^ n₀ : ℝ) ^ (2 - α) / (4 ^ n₀ : ℝ)) := by
            dsimp [A]
            ring
        _ = A * q ^ n₀ := by rw [hpow_id]
    have hμ_le : μ ≤ μ * (thueMorseMoleculeDiff n₀ M : ℝ) := by nlinarith
    linarith

/-- Instability of the Thue-Morse ground state against an arbitrarily small chemical potential
`μ > 0` favoring $A$-molecules, for any power-law four-spin interaction decay exponent `α > 1`. -/
theorem thueMorse_instability {α μ : ℝ} (hα : 1 < α) (hμ : 0 < μ)
    {J : ℕ → ℕ → ℝ} (hJ0 : ∀ r p, 0 ≤ J r p)
    (hJ : ∀ r p, J r p ≤ 1 / (((2 * p + 2) * 2 ^ r : ℕ) : ℝ) ^ α) :
    ∃ (n₀ M : ℕ), 1 ≤ M ∧
      let w₀ : ℤ := (tmSourceStart n₀ M : ℤ)
      let L : ℕ := tmPatchLength n₀ M
      let Y : ℤ → Bool := patchExcitation thueMorseConfig 0 w₀ L
      1 ≤ L ∧
      IsFiniteExcitation thueMorseConfig Y ∧
      0 < thueMorseMoleculeDiff n₀ M ∧
      thueMorseTotalEnergy J w₀ L - μ * (thueMorseMoleculeDiff n₀ M : ℝ) < 0 := by
  by_cases hα2 : α < 2
  · exact thueMorse_instability_of_lt_two hα hα2 hμ hJ0 hJ
  · refine thueMorse_instability_of_lt_two (α := 3 / 2) (by norm_num) (by norm_num) hμ hJ0
      (fun r p ↦ ?_)
    refine (hJ r p).trans ?_
    have hd1 : (1 : ℝ) ≤ (((2 * p + 2) * 2 ^ r : ℕ) : ℝ) := by
      have : 0 < (2 * p + 2) * 2 ^ r := Nat.mul_pos (by omega) (by positivity)
      exact_mod_cast this
    have hpow : (((2 * p + 2) * 2 ^ r : ℕ) : ℝ) ^ (3 / 2 : ℝ) ≤
        (((2 * p + 2) * 2 ^ r : ℕ) : ℝ) ^ α :=
      Real.rpow_le_rpow_of_exponent_le hd1 (by linarith)
    exact one_div_le_one_div_of_le (by positivity) hpow

end Papers.arxiv_2401_11594
