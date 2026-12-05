module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josh Alman, Alexandr Andoni, Hengjie Zhang,
   "Faster Algorithms for Average-Case Orthogonal Vectors and Closest Pair Problems",
   arXiv:2410.22477, https://arxiv.org/abs/2410.22477. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_22477.OVCoreLemma
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Key Analysis Lemma and Minimum Distance for Closest Pair (Section 3, Lemma 3.1)

This module proves the probabilistic foundations for Section 3 of Alman, Andoni, and Zhang
(`arXiv:2410.22477`):

1. Shift-invariance of Hamming distance under `uniformVecPMF d`, together with a two-sided
   Hoeffding tail bound and an elementary binomial lower bound for `Pr[‖u - v‖₁ ≤ (1/2 - δ) d]`
   at `δ = 1 / (4 √c)`.
2. Pairwise independence of Hamming distances across all `n²` pairs `(X i, Y j)` under
   `cpDistribution n d`, yielding the high-probability upper bound `min_{i,j} ‖X i - Y j‖₁ ≤
   ⌊(1/2 - δ) d⌋` with probability at least `1 - n⁻¹` (Section 3.1, `main.tex:438-442`).
3. **Lemma 3.1 (`lem:core_lemma_cp`, `main.tex:458-533`)**: for any fixed `c > 1`, with even
   degree `q = cpDegree c n` and power-of-two group size `s = cpGroupSize c n =
   n ^ Θ(log log c / log c)`, a random group `X_i` and independent vector `y_j` satisfy
   `A_{i,j} < (d/2 - t)^q` (and `cpGroupSumInt q X_i y_j < (d - 2t)^q`) for every
   `t ≤ (1/2 - δ) d` with probability at least `1 - n ^ (-1/200)`.

## Main definitions

* `cpGroupPairPMF`: the joint law of a uniform group `X_i : Fin s → Fin d → Bool` and an
  independent uniform vector `y_j : Fin d → Bool`.
* `cpThresholdDelta`: `δ = 1 / (4 √c)` (`main.tex:438-442`).
* `cpDelta2`: `δ₂ = 1 / (10 √c)` (`main.tex:474-476`).
* `cpEventE2`, `cpEventE3`: the high-probability events `E₂` and `E₃` (`main.tex:473-480`).

## Main results

* `uniform_hammingDist_hoeffding`: two-sided Hoeffding bound for `hammingDist u v`.
* `uniform_hammingDist_le_lower`: lower bound `Pr[‖u - v‖₁ ≤ ⌊(1/2 - δ) d⌋] ≥ n ^ (-1/2)`.
* `cp_min_dist_whp`: `Pr[∃ i j, ‖X i - Y j‖₁ ≤ ⌊(1/2 - δ) d⌋] ≥ 1 - n⁻¹`.
* `cp_core_lemma`: Lemma 3.1 (`lem:core_lemma_cp`, `main.tex:458-463`).
* `cp_core_lemma_int`: scaled integer companion for `cpGroupSumInt`.
-/

public section

namespace Papers.arxiv_2410_22477

open Cslib.Probability
open scoped BigOperators ENNReal

/-! ### Uniform distribution symmetries and Hoeffding / binomial bounds -/

/-- Joint distribution of a uniform group `X_i : Fin s → Fin d → Bool` and an independent
uniform vector `y_j : Fin d → Bool`. -/
noncomputable def cpGroupPairPMF (s d : ℕ) :
    PMF ((Fin s → Fin d → Bool) × (Fin d → Bool)) :=
  (Cslib.Probability.PMF.iid (uniformVecPMF d) s).bind fun grp =>
    (uniformVecPMF d).map fun y => (grp, y)

/-- Definitional product expansion of `cpGroupPairPMF`. -/
theorem cpGroupPairPMF_eq (s d : ℕ) :
    cpGroupPairPMF s d =
      (Cslib.Probability.PMF.iid (uniformVecPMF d) s).bind fun grp =>
        (uniformVecPMF d).map fun y => (grp, y) := by
  unfold cpGroupPairPMF; rfl

/-- `uniformVecPMF d` equals the `d`-fold i.i.d. product of fair `Bernoulli(1/2)` bits. -/
theorem uniformVecPMF_eq_iid_half (d : ℕ) :
    uniformVecPMF d =
      Cslib.Probability.PMF.iid (bernoulliBitPMF (1 / 2) (by norm_num) (by norm_num)) d := by
  ext x
  rw [uniformVecPMF_apply, Cslib.Probability.PMF.iid_apply]
  have hbit : ∀ b : Bool,
      bernoulliBitPMF (1 / 2) (by norm_num) (by norm_num) b = (2 : ℝ≥0∞)⁻¹ := by
    intro b
    have htoReal : (bernoulliBitPMF (1 / 2) (by norm_num) (by norm_num) b).toReal = 1 / 2 := by
      cases b <;> simp; norm_num
    have hne : bernoulliBitPMF (1 / 2) (by norm_num) (by norm_num) b ≠ ⊤ := PMF.apply_ne_top _ _
    have hne2 : (2 : ℝ≥0∞)⁻¹ ≠ ⊤ := by simp
    rw [← ENNReal.ofReal_toReal hne, htoReal]
    rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, ENNReal.ofReal_inv_of_pos (by norm_num)]
    simp
  rw [Finset.prod_congr rfl fun k _ => hbit (x k)]
  simp [ENNReal.inv_pow]

/-- Bitwise XOR with a fixed vector `v` preserves `uniformVecPMF d`. -/
theorem uniformVecPMF_map_xor (d : ℕ) (v : Fin d → Bool) :
    (uniformVecPMF d).map (fun u : Fin d → Bool => fun k => u k != v k) = uniformVecPMF d := by
  ext w
  rw [PMF.map_apply, uniformVecPMF_apply]
  have huniq : ∀ u : Fin d → Bool, (fun k => u k != v k) = w ↔ u = fun k => w k != v k := by
    intro u
    constructor
    · intro h; ext k; have hk := congrFun h k
      rcases hu : u k with _ | _ <;> rcases hv : v k with _ | _ <;>
        rcases hw : w k with _ | _ <;> simp_all
    · intro h; subst h; ext k
      rcases hw : w k with _ | _ <;> rcases hv : v k with _ | _ <;> simp [hw, hv]
  rw [tsum_eq_single (fun k => w k != v k)]
  · simp [uniformVecPMF_apply]
  · intro u hu
    have hne : w ≠ fun k => u k != v k := fun h => hu ((huniq u).mp h.symm)
    simp [hne]

/-- For any fixed `v : Fin d → Bool` and any predicate `P : ℕ → Prop`, the probability that
`P (hammingDist u v)` under `u ~ uniformVecPMF d` equals `Pr_{w ~ uniformVecPMF d}[P (‖w‖₁)]`. -/
theorem uniformVec_hammingDist_prob_eq (d : ℕ) (v : Fin d → Bool) (P : ℕ → Prop) :
    ((uniformVecPMF d).toOuterMeasure {u | P (hammingDist u v)}).toReal =
      ((uniformVecPMF d).toOuterMeasure {w | P (hammingWeight w)}).toReal := by
  have hdw : ∀ u : Fin d → Bool, hammingDist u v = hammingWeight (fun k => u k != v k) := fun u =>
    by exact_mod_cast (hammingDist_cast u v).trans (hammingWeight_cast (fun k => u k != v k)).symm
  have heq : (uniformVecPMF d).toOuterMeasure {u | P (hammingDist u v)} =
      ((uniformVecPMF d).map (fun u : Fin d → Bool => fun k => u k != v k)).toOuterMeasure
        {w | P (hammingWeight w)} := by
    rw [PMF.toOuterMeasure_map_apply]
    congr 1; ext u; simp only [Set.mem_preimage, Set.mem_ofPred_eq, hdw]
  rw [heq, uniformVecPMF_map_xor]

/-- Two-sided Hoeffding bound for the Hamming distance `‖u - v‖₁` from any fixed vector `v` to a
uniformly random vector `u ∈ {0, 1}^d`: `Pr[|‖u - v‖₁ - d/2| ≥ γ d] ≤ 2 exp(-2 d γ²)`. -/
theorem uniform_hammingDist_hoeffding (d : ℕ) (v : Fin d → Bool) {γ : ℝ} (hγ : 0 ≤ γ) :
    ((uniformVecPMF d).toOuterMeasure
        {u | (d : ℝ) * γ ≤ |(hammingDist u v : ℝ) - (d : ℝ) / 2|}).toReal ≤
      2 * Real.exp (-2 * (d : ℝ) * γ ^ 2) := by
  rw [uniformVec_hammingDist_prob_eq d v (fun k => (d : ℝ) * γ ≤ |(k : ℝ) - (d : ℝ) / 2|),
    uniformVecPMF_eq_iid_half]
  have h := Cslib.Probability.PMF.pi_sum_abs_sub_mean_ge_card_mul
    (p := fun _ : Fin d => bernoulliBitPMF (1 / 2) (by norm_num) (by norm_num))
    (score := fun _ b => if b then (1 : ℝ) else 0)
    (fun _ b _ => by cases b <;> norm_num) hγ
  rw [← Cslib.Probability.PMF.iid_eq_pi] at h
  have hmean : ∑ _k : Fin d, ∑ b : Bool,
      (bernoulliBitPMF (1 / 2) (by norm_num) (by norm_num) b).toReal *
        (if b then (1 : ℝ) else 0) = (d : ℝ) / 2 := by
    simp [div_eq_mul_inv]
  have hcard : (Fintype.card (Fin d) : ℝ) = (d : ℝ) := by simp
  rw [hmean, hcard] at h
  have hset : {w : Fin d → Bool | (d : ℝ) * γ ≤ |(hammingWeight w : ℝ) - (d : ℝ) / 2|} =
      {w : Fin d → Bool | (d : ℝ) * γ ≤
        |∑ k : Fin d, (if w k then (1 : ℝ) else 0) - (d : ℝ) / 2|} := by
    ext w; simp [hammingWeight_cast]
  rw [hset]
  exact h

/-- Elementary binomial maximum-term lower bound: for `0 < m < d` and `p = m / d`,
`1 ≤ (d + 1) * C(d, m) * p^m * (1 - p)^(d - m)`. -/
theorem binom_max_term_lower {d m : ℕ} (hm0 : 0 < m) (hmd : m < d) :
    let p : ℝ := (m : ℝ) / (d : ℝ)
    1 ≤ ((d : ℝ) + 1) * (d.choose m : ℝ) * p ^ m * (1 - p) ^ (d - m) := by
  intro p
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hp_pos : 0 < p := div_pos (by exact_mod_cast hm0) hd_pos
  have h1p_pos : 0 < 1 - p := by
    dsimp only [p]; rw [sub_pos, div_lt_one hd_pos]; exact_mod_cast hmd
  let a : ℕ → ℝ := fun j => (d.choose j : ℝ) * p ^ j * (1 - p) ^ (d - j)
  have hstep_up : ∀ j : ℕ, j < m → a j ≤ a (j + 1) := by
    intro j hj
    dsimp only [a]
    have hjd : j + 1 ≤ d := by omega
    have hch : (d.choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) =
        (d.choose j : ℝ) * ((d - j : ℕ) : ℝ) := by exact_mod_cast Nat.choose_succ_right_eq d j
    have hpow1 : p ^ (j + 1) = p ^ j * p := pow_succ p j
    have hpow2 : (1 - p) ^ (d - j) = (1 - p) ^ (d - (j + 1)) * (1 - p) := by
      rw [← pow_succ, show d - (j + 1) + 1 = d - j by omega]
    have hrat : (d.choose j : ℝ) * (1 - p) ≤ (d.choose (j + 1) : ℝ) * p := by
      have hj1_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
      rw [← mul_le_mul_iff_left₀ hj1_pos]
      have hlhs : (d.choose j : ℝ) * (1 - p) * ((j + 1 : ℕ) : ℝ) =
          (d.choose j : ℝ) * (((d - m : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) / (d : ℝ)) := by
        dsimp only [p]
        rw [Nat.cast_sub hmd.le]
        field_simp
      have hrhs : (d.choose (j + 1) : ℝ) * p * ((j + 1 : ℕ) : ℝ) =
          (d.choose j : ℝ) * (((d - j : ℕ) : ℝ) * (m : ℝ) / (d : ℝ)) := by
        calc (d.choose (j + 1) : ℝ) * p * ((j + 1 : ℕ) : ℝ)
            = ((d.choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ)) * p := by ring
          _ = (d.choose j : ℝ) * ((d - j : ℕ) : ℝ) * ((m : ℝ) / (d : ℝ)) := by rw [hch]
          _ = (d.choose j : ℝ) * (((d - j : ℕ) : ℝ) * (m : ℝ) / (d : ℝ)) := by ring
      rw [hlhs, hrhs]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      refine div_le_div_of_nonneg_right ?_ hd_pos.le
      have hnat : (d - m) * (j + 1) ≤ (d - j) * m := by
        have h1 : (d - m) * (j + 1) + m * (j + 1) = d * (j + 1) := by
          rw [← Nat.add_mul, Nat.sub_add_cancel hmd.le]
        have h2 : (d - j) * m + j * m = d * m := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
        have h3 : d * (j + 1) ≤ d * m := Nat.mul_le_mul_left d (by omega)
        have h4 : j * m ≤ m * (j + 1) := by
          calc j * m = m * j := Nat.mul_comm j m
            _ ≤ m * (j + 1) := Nat.mul_le_mul_left m (by omega)
        omega
      exact_mod_cast hnat
    rw [hpow1, hpow2]
    have hlhs : (d.choose j : ℝ) * p ^ j * ((1 - p) ^ (d - (j + 1)) * (1 - p)) =
        ((d.choose j : ℝ) * (1 - p)) * (p ^ j * (1 - p) ^ (d - (j + 1))) := by ring
    have hrhs : (d.choose (j + 1) : ℝ) * (p ^ j * p) * (1 - p) ^ (d - (j + 1)) =
        ((d.choose (j + 1) : ℝ) * p) * (p ^ j * (1 - p) ^ (d - (j + 1))) := by ring
    rw [hlhs, hrhs]
    exact mul_le_mul_of_nonneg_right hrat (by positivity)
  have hstep_dn : ∀ j : ℕ, m ≤ j → j < d → a (j + 1) ≤ a j := by
    intro j hmj hjd
    dsimp only [a]
    have hch : (d.choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) =
        (d.choose j : ℝ) * ((d - j : ℕ) : ℝ) := by exact_mod_cast Nat.choose_succ_right_eq d j
    have hpow1 : p ^ (j + 1) = p ^ j * p := pow_succ p j
    have hpow2 : (1 - p) ^ (d - j) = (1 - p) ^ (d - (j + 1)) * (1 - p) := by
      rw [← pow_succ, show d - (j + 1) + 1 = d - j by omega]
    have hrat : (d.choose (j + 1) : ℝ) * p ≤ (d.choose j : ℝ) * (1 - p) := by
      have hj1_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
      rw [← mul_le_mul_iff_left₀ hj1_pos]
      have hlhs : (d.choose (j + 1) : ℝ) * p * ((j + 1 : ℕ) : ℝ) =
          (d.choose j : ℝ) * (((d - j : ℕ) : ℝ) * (m : ℝ) / (d : ℝ)) := by
        calc (d.choose (j + 1) : ℝ) * p * ((j + 1 : ℕ) : ℝ)
            = ((d.choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ)) * p := by ring
          _ = (d.choose j : ℝ) * ((d - j : ℕ) : ℝ) * ((m : ℝ) / (d : ℝ)) := by rw [hch]
          _ = (d.choose j : ℝ) * (((d - j : ℕ) : ℝ) * (m : ℝ) / (d : ℝ)) := by ring
      have hrhs : (d.choose j : ℝ) * (1 - p) * ((j + 1 : ℕ) : ℝ) =
          (d.choose j : ℝ) * (((d - m : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) / (d : ℝ)) := by
        dsimp only [p]
        rw [Nat.cast_sub hmd.le]
        field_simp
      rw [hlhs, hrhs]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      refine div_le_div_of_nonneg_right ?_ hd_pos.le
      have hnat : (d - j) * m ≤ (d - m) * (j + 1) := by
        have h1 : (d - m) * (j + 1) + m * j + m = d * (j + 1) := by
          zify [hmd.le]; ring
        have h2 : (d - j) * m + m * j = d * m := by
          zify [hjd.le]; ring
        have h3 : d * m + m ≤ d * (j + 1) := by
          have : m + 1 ≤ j + 1 := by omega
          calc d * m + m ≤ d * m + d := by omega
            _ = d * (m + 1) := by ring
            _ ≤ d * (j + 1) := Nat.mul_le_mul_left d this
        omega
      exact_mod_cast hnat
    rw [hpow1, hpow2]
    have hlhs : (d.choose (j + 1) : ℝ) * (p ^ j * p) * (1 - p) ^ (d - (j + 1)) =
        ((d.choose (j + 1) : ℝ) * p) * (p ^ j * (1 - p) ^ (d - (j + 1))) := by ring
    have hrhs : (d.choose j : ℝ) * p ^ j * ((1 - p) ^ (d - (j + 1)) * (1 - p)) =
        ((d.choose j : ℝ) * (1 - p)) * (p ^ j * (1 - p) ^ (d - (j + 1))) := by ring
    rw [hlhs, hrhs]
    exact mul_le_mul_of_nonneg_right hrat (by positivity)
  have hmax : ∀ j ≤ d, a j ≤ a m := by
    intro j hj
    rcases le_or_gt j m with hjm | hmj
    · have hup : ∀ k, j + k ≤ m → a j ≤ a (j + k) := by
        intro k
        induction k with
        | zero => intro _; simp
        | succ k ih =>
          intro hk
          exact (ih (by omega)).trans (by
            have hadd : j + (k + 1) = (j + k) + 1 := by omega
            rw [hadd]; exact hstep_up (j + k) (by omega))
      have hmj_eq : j + (m - j) = m := Nat.add_sub_of_le hjm
      simpa only [hmj_eq] using hup (m - j) (by omega)
    · have hdn : ∀ k, m + k ≤ d → a (m + k) ≤ a m := by
        intro k
        induction k with
        | zero => intro _; simp
        | succ k ih =>
          intro hk
          have hstep : a (m + (k + 1)) ≤ a (m + k) := by
            rw [show m + (k + 1) = (m + k) + 1 by omega]
            exact hstep_dn (m + k) (by omega) (by omega)
          exact hstep.trans (ih (by omega))
      have hjm_eq : m + (j - m) = j := Nat.add_sub_of_le hmj.le
      simpa only [hjm_eq] using hdn (j - m) (by omega)
  have hsum_one : ∑ j ∈ Finset.range (d + 1), a j = 1 := by
    have hbin := add_pow p (1 - p) d
    rw [add_sub_cancel, one_pow] at hbin
    rw [hbin]
    refine Finset.sum_congr rfl fun j _ => by dsimp only [a]; ring
  calc (1 : ℝ) = ∑ j ∈ Finset.range (d + 1), a j := hsum_one.symm
    _ ≤ ∑ _j ∈ Finset.range (d + 1), a m :=
        Finset.sum_le_sum fun j hj => hmax j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    _ = ((d : ℝ) + 1) * a m := by simp [Nat.cast_add]
    _ = ((d : ℝ) + 1) * (d.choose m : ℝ) * p ^ m * (1 - p) ^ (d - m) := by dsimp only [a]; ring

/-- Elementary upper bound on the binary KL divergence from `1/2`:
`p log(2 p) + (1 - p) log(2 (1 - p)) ≤ (1 - 2 p)²` for `0 < p < 1`. -/
theorem kl_half_le_sq {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    p * Real.log (2 * p) + (1 - p) * Real.log (2 * (1 - p)) ≤ (1 - 2 * p) ^ 2 := by
  have h1 := Real.log_le_sub_one_of_pos (show 0 < 2 * p by positivity)
  have h2 := Real.log_le_sub_one_of_pos (show 0 < 2 * (1 - p) by linarith)
  have hm1 := mul_le_mul_of_nonneg_left h1 hp0.le
  have hm2 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ 1 - p)
  nlinarith only [hm1, hm2]

/-- Exact probability mass of `{w ∈ {0, 1}^d | ‖w‖₁ = m}` under `uniformVecPMF d`. -/
theorem uniformVec_hammingWeight_eq (d m : ℕ) :
    ((uniformVecPMF d).toOuterMeasure {w | hammingWeight w = m}).toReal =
      (d.choose m : ℝ) / (2 : ℝ) ^ d := by
  classical
  rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
  have hval : ∀ w : Fin d → Bool, (uniformVecPMF d w).toReal = ((2 : ℝ) ^ d)⁻¹ := by
    intro w
    rw [uniformVecPMF_apply, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
  simp_rw [hval, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    div_eq_mul_inv]
  congr 1
  have hcard : (Finset.univ.filter fun w : Fin d → Bool => w ∈ {w | hammingWeight w = m}).card =
      d.choose m := by
    let e : (Fin d → Bool) ≃ Finset (Fin d) :=
      { toFun := fun w => Finset.univ.filter fun k => w k = true
        invFun := fun S k => decide (k ∈ S)
        left_inv := fun w => by ext k; simp
        right_inv := fun S => by ext k; simp }
    have hwt_eq : ∀ w : Fin d → Bool,
        (Finset.univ.filter fun k : Fin d => w k = true).card = hammingWeight w := by
      intro w
      have hR : (((Finset.univ.filter fun k : Fin d => w k = true).card : ℕ) : ℝ) =
          (hammingWeight w : ℝ) := by
        rw [Finset.card_filter, Nat.cast_sum, hammingWeight_cast]
        refine Finset.sum_congr rfl fun k _ => by cases w k <;> simp
      exact_mod_cast hR
    have hbij : Finset.card (Finset.univ.filter fun w : Fin d → Bool =>
          w ∈ {w | hammingWeight w = m}) =
        Finset.card ((Finset.univ : Finset (Fin d)).powersetCard m) := by
      refine Finset.card_bij (fun w _ => e w) ?_ ?_ ?_
      · intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hw
        simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and]
        exact (hwt_eq w).trans hw
      · intro w₁ _ w₂ _ h; exact e.injective h
      · intro S hS
        obtain ⟨-, hScard⟩ := Finset.mem_powersetCard.mp hS
        refine ⟨e.symm S, ?_, e.apply_symm_apply S⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
        rw [← hwt_eq (e.symm S)]
        have hfil : Finset.univ.filter (fun k : Fin d => e.symm S k = true) = S := by
          ext k; simp [e]
        rw [hfil, hScard]
    rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  exact_mod_cast hcard

/-- Explicit threshold `δ = 1 / (4 √c)` (`main.tex:438-442`). -/
noncomputable def cpThresholdDelta (c : ℝ) : ℝ :=
  1 / (4 * Real.sqrt c)

/-- Explicit formula for `cpThresholdDelta`. -/
theorem cpThresholdDelta_eq (c : ℝ) : cpThresholdDelta c = 1 / (4 * Real.sqrt c) := by
  unfold cpThresholdDelta; rfl

/-- Explicit inner window `δ₂ = 1 / (10 √c)` (`main.tex:474-476`). -/
noncomputable def cpDelta2 (c : ℝ) : ℝ :=
  1 / (10 * Real.sqrt c)

/-- Explicit formula for `cpDelta2`. -/
theorem cpDelta2_eq (c : ℝ) : cpDelta2 c = 1 / (10 * Real.sqrt c) := by
  unfold cpDelta2; rfl

/-- Generalized binomial lower bound for any integer threshold `m` satisfying
`((1/2) - 0.252 / √c) * d - 1 ≤ m ≤ ((1/2) - 1/(4 √c)) * d`. -/
theorem uniform_hammingDist_le_lower_of_tMax {c : ℝ} (hc : 1 < c) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ d m : ℕ,
      c * Real.logb 2 (n : ℝ) - 1 ≤ (d : ℝ) →
      (d : ℝ) ≤ c * Real.logb 2 (n : ℝ) →
      ((1 / 2 : ℝ) - 0.252 / Real.sqrt c) * (d : ℝ) - 1 ≤ (m : ℝ) →
      (m : ℝ) ≤ ((1 / 2 : ℝ) - cpThresholdDelta c) * (d : ℝ) →
      ∀ v : Fin d → Bool,
      (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤
        ((uniformVecPMF d).toOuterMeasure {u | hammingDist u v ≤ m}).toReal := by
  have hc_pos : 0 < c := by linarith
  have hsqrt_gt : 1 < Real.sqrt c := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) hc
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_gt : (0.69 : ℝ) < Real.log 2 := Real.log_two_gt_d9.trans' (by norm_num)
  let B : ℝ := max (Real.exp 2000) (Real.exp (1000 * c + 1000))
  refine ⟨Nat.ceil B + 4, fun n hn d m hd_lo hd_hi hm_gt_real hm_le_real v => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hB_le : B ≤ (n : ℝ) := by
    have h1 : B ≤ (Nat.ceil B : ℝ) := Nat.le_ceil B
    have h2 : (Nat.ceil B : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show Nat.ceil B ≤ n by omega)
    linarith
  have hln_ge : 2000 ≤ Real.log (n : ℝ) :=
    (Real.le_log_iff_exp_le hn_pos).mpr ((le_max_left _ _).trans hB_le)
  have hln_ge_c : 1000 * c + 1000 ≤ Real.log (n : ℝ) :=
    (Real.le_log_iff_exp_le hn_pos).mpr ((le_max_right _ _).trans hB_le)
  have hln_pos : 0 < Real.log (n : ℝ) := by linarith
  have hlogbn_pos : 0 < Real.logb 2 (n : ℝ) := div_pos hln_pos hlog2_pos
  have hlogbn_ge : 1000 * c + 1000 ≤ Real.logb 2 (n : ℝ) := by
    have hlog2_lt : Real.log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
    rw [Real.logb, le_div_iff₀ hlog2_pos]; nlinarith only [hln_ge_c, hln_pos, hlog2_lt, hc]
  have hd_ge : 500 * Real.sqrt c ≤ (d : ℝ) := by
    have hsq_le : Real.sqrt c ≤ c := by
      have : Real.sqrt c * 1 ≤ Real.sqrt c * Real.sqrt c := by nlinarith only [hsqrt_gt]
      rw [Real.mul_self_sqrt hc_pos.le] at this; linarith
    nlinarith only [hd_lo, hlogbn_ge, hsq_le, hc]
  have hd_pos : (0 : ℝ) < (d : ℝ) := by nlinarith only [hd_ge, hsqrt_gt]
  have hδ_pos : 0 < cpThresholdDelta c := by unfold cpThresholdDelta; positivity
  have hδ2_le : 0.252 / Real.sqrt c ≤ 0.252 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have hm0 : 0 < m := by
    have h1 : (1 : ℝ) < (m : ℝ) := by nlinarith only [hm_gt_real, hδ2_le, hd_ge, hsqrt_gt]
    exact_mod_cast (show (0 : ℝ) < (m : ℝ) by linarith)
  have hmd : m < d := by
    have h1 : (m : ℝ) < (d : ℝ) := by nlinarith only [hm_le_real, hδ_pos, hd_pos]
    exact_mod_cast h1
  have hslice : ((uniformVecPMF d).toOuterMeasure {u | hammingDist u v = m}).toReal ≤
      ((uniformVecPMF d).toOuterMeasure {u | hammingDist u v ≤ m}).toReal :=
    toOuterMeasure_mono_toReal _ fun u hu => by simp only [Set.mem_ofPred_eq] at hu ⊢; omega
  refine le_trans ?_ hslice
  rw [uniformVec_hammingDist_prob_eq d v (fun k => k = m), uniformVec_hammingWeight_eq]
  set p : ℝ := (m : ℝ) / (d : ℝ)
  have hp0 : 0 < p := div_pos (by exact_mod_cast hm0) hd_pos
  have hp1 : p < 1 := by dsimp only [p]; rw [div_lt_one hd_pos]; exact_mod_cast hmd
  have hmax := binom_max_term_lower hm0 hmd
  have htwo_pow : (2 : ℝ) ^ d * (p ^ m * (1 - p) ^ (d - m)) =
      (2 * p) ^ m * (2 * (1 - p)) ^ (d - m) := by
    rw [mul_pow, mul_pow, show (2 : ℝ) ^ d = (2 : ℝ) ^ m * (2 : ℝ) ^ (d - m) by
      rw [← pow_add, Nat.add_sub_of_le hmd.le]]
    ring
  have hkl_exp : (2 * p) ^ m * (2 * (1 - p)) ^ (d - m) ≤ Real.exp ((d : ℝ) * (1 - 2 * p) ^ 2) := by
    have h2p : 0 < 2 * p := by positivity
    have h21p : 0 < 2 * (1 - p) := by linarith
    have heq_exp : (2 * p) ^ m * (2 * (1 - p)) ^ (d - m) =
        Real.exp ((d : ℝ) * (p * Real.log (2 * p) + (1 - p) * Real.log (2 * (1 - p)))) := by
      rw [← Real.rpow_natCast (2 * p), ← Real.rpow_natCast (2 * (1 - p)),
        Real.rpow_def_of_pos h2p, Real.rpow_def_of_pos h21p, ← Real.exp_add]
      congr 1
      have hdm : ((d - m : ℕ) : ℝ) = (d : ℝ) * (1 - p) := by
        rw [Nat.cast_sub hmd.le]; dsimp only [p]; field_simp
      have hm_eq : (m : ℝ) = (d : ℝ) * p := by dsimp only [p]; field_simp
      rw [hdm, hm_eq]; ring
    rw [heq_exp]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (kl_half_le_sq hp0 hp1) hd_pos.le)
  have h12p : 0 ≤ 1 - 2 * p ∧ 1 - 2 * p ≤ 0.51 / Real.sqrt c := by
    have hlo_p : (1 / 2 : ℝ) - 0.252 / Real.sqrt c - 1 / (d : ℝ) ≤ p := by
      dsimp only [p]; rw [le_div_iff₀ hd_pos]; linarith [mul_div_cancel₀ (1 : ℝ) hd_pos.ne']
    have hhi_p : p ≤ (1 / 2 : ℝ) - cpThresholdDelta c := by
      dsimp only [p]; rw [div_le_iff₀ hd_pos]; exact hm_le_real
    have h2d : 2 / (d : ℝ) ≤ 0.005 / Real.sqrt c := by
      rw [div_le_div_iff₀ hd_pos (Real.sqrt_pos.mpr hc_pos)]; linarith
    unfold cpThresholdDelta at hhi_p
    have h2δ : 2 * (0.252 / Real.sqrt c) = 0.504 / Real.sqrt c := by ring
    have h2d' : 2 * (1 / (d : ℝ)) = 2 / (d : ℝ) := by ring
    have h51 : (0.504 : ℝ) / Real.sqrt c + 0.005 / Real.sqrt c ≤ 0.51 / Real.sqrt c := by
      rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) (Real.sqrt_nonneg c)
    have hsq_inv : 0 ≤ 1 / (4 * Real.sqrt c) := by positivity
    refine ⟨by linarith only [hhi_p, hsq_inv], by linarith only [hlo_p, h2d, h2d', h2δ, h51]⟩
  have hexp_d : (d : ℝ) * (1 - 2 * p) ^ 2 ≤ 0.38 * Real.log (n : ℝ) := by
    have hsq : (1 - 2 * p) ^ 2 ≤ (0.51 / Real.sqrt c) ^ 2 :=
      pow_le_pow_left₀ h12p.1 h12p.2 2
    have hsq_eq : (0.51 / Real.sqrt c) ^ 2 = 0.2601 / c := by
      rw [div_pow, Real.sq_sqrt hc_pos.le]; norm_num
    rw [hsq_eq] at hsq
    calc (d : ℝ) * (1 - 2 * p) ^ 2
        ≤ (c * Real.logb 2 (n : ℝ)) * (0.2601 / c) :=
          mul_le_mul hd_hi hsq (sq_nonneg _) (by positivity)
      _ = 0.2601 * (Real.log (n : ℝ) / Real.log 2) := by rw [Real.logb]; field_simp
      _ ≤ 0.38 * Real.log (n : ℝ) := by
          rw [mul_div_assoc', div_le_iff₀ hlog2_pos]; nlinarith only [hln_pos, hlog2_gt]
  have hd1_le : (d : ℝ) + 1 ≤ (n : ℝ) ^ (0.12 : ℝ) := by
    rw [Real.rpow_def_of_pos hn_pos]
    have hd_n : (d : ℝ) + 1 ≤ 2 * c * Real.log (n : ℝ) := by
      have hlb2 : Real.logb 2 (n : ℝ) ≤ 1.5 * Real.log (n : ℝ) := by
        rw [Real.logb, div_le_iff₀ hlog2_pos]; nlinarith only [hln_pos, hlog2_gt]
      nlinarith only [hd_hi, hlb2, hc, hln_ge]
    have hlog_d1 : Real.log ((d : ℝ) + 1) ≤ Real.log (n : ℝ) * 0.12 := by
      have h1 : Real.log ((d : ℝ) + 1) ≤ Real.log (2 * c * Real.log (n : ℝ)) :=
        Real.log_le_log (by linarith) hd_n
      have h2 : Real.log (2 * c * Real.log (n : ℝ)) =
          Real.log (2 * c) + Real.log (Real.log (n : ℝ) / 20) + Real.log 20 := by
        rw [Real.log_mul (by positivity) hln_pos.ne',
          Real.log_div hln_pos.ne' (by norm_num)]; ring
      have h3 := Real.log_le_sub_one_of_pos (show 0 < 2 * c by positivity)
      have h4 := Real.log_le_sub_one_of_pos (show 0 < Real.log (n : ℝ) / 20 by positivity)
      have h5 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 20 by norm_num)
      have hdiv20 : Real.log (n : ℝ) / 20 = 0.05 * Real.log (n : ℝ) := by ring
      linarith only [h1, h2, h3, h4, h5, hdiv20, hln_ge_c, hc]
    exact (Real.log_le_iff_le_exp (by linarith)).mp hlog_d1
  have hdenom_pos : 0 < ((d : ℝ) + 1) * ((2 * p) ^ m * (2 * (1 - p)) ^ (d - m)) := by positivity
  have hcomb : ((d : ℝ) + 1) * ((2 * p) ^ m * (2 * (1 - p)) ^ (d - m)) ≤
      (n : ℝ) ^ (1 / 2 : ℝ) := by
    have hexp38 : Real.exp (0.38 * Real.log (n : ℝ)) = (n : ℝ) ^ (0.38 : ℝ) := by
      rw [Real.rpow_def_of_pos hn_pos, mul_comm]
    calc ((d : ℝ) + 1) * ((2 * p) ^ m * (2 * (1 - p)) ^ (d - m))
        ≤ (n : ℝ) ^ (0.12 : ℝ) * Real.exp (0.38 * Real.log (n : ℝ)) :=
          mul_le_mul hd1_le (hkl_exp.trans (Real.exp_le_exp.mpr hexp_d)) (by positivity)
            (by positivity)
      _ = (n : ℝ) ^ (0.12 : ℝ) * (n : ℝ) ^ (0.38 : ℝ) := by rw [hexp38]
      _ = (n : ℝ) ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
  have hch_ge : (((d : ℝ) + 1) * ((2 * p) ^ m * (2 * (1 - p)) ^ (d - m)))⁻¹ ≤
      (d.choose m : ℝ) / (2 : ℝ) ^ d := by
    rw [inv_eq_one_div, div_le_div_iff₀ hdenom_pos (by positivity)]
    have hmul : 1 * (2 : ℝ) ^ d ≤
        ((d : ℝ) + 1) * (d.choose m : ℝ) * p ^ m * (1 - p) ^ (d - m) * (2 : ℝ) ^ d := by
      rw [one_mul]
      calc (2 : ℝ) ^ d = 1 * (2 : ℝ) ^ d := (one_mul _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right hmax (by positivity)
    have hrhs : (d.choose m : ℝ) * (((d : ℝ) + 1) * ((2 * p) ^ m * (2 * (1 - p)) ^ (d - m))) =
        ((d : ℝ) + 1) * (d.choose m : ℝ) * p ^ m * (1 - p) ^ (d - m) * (2 : ℝ) ^ d := by
      rw [← htwo_pow]; ring
    linarith only [hmul, hrhs]
  calc (n : ℝ) ^ (-(1 / 2 : ℝ))
      = ((n : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by rw [Real.rpow_neg hn_pos.le]
    _ ≤ (((d : ℝ) + 1) * ((2 * p) ^ m * (2 * (1 - p)) ^ (d - m)))⁻¹ :=
        inv_anti₀ hdenom_pos hcomb
    _ ≤ (d.choose m : ℝ) / (2 : ℝ) ^ d := hch_ge

theorem uniform_hammingDist_le_lower {c : ℝ} (hc : 1 < c) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ d : ℕ,
      c * Real.logb 2 (n : ℝ) - 1 ≤ (d : ℝ) →
      (d : ℝ) ≤ c * Real.logb 2 (n : ℝ) →
      ∀ v : Fin d → Bool,
      (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤
        ((uniformVecPMF d).toOuterMeasure
          {u | hammingDist u v ≤ ⌊((1 / 2 : ℝ) - cpThresholdDelta c) * (d : ℝ)⌋₊}).toReal := by
  obtain ⟨n₀, hn₀⟩ := uniform_hammingDist_le_lower_of_tMax hc
  refine ⟨n₀, fun n hn d hd_lo hd_hi v => hn₀ n hn d _ hd_lo hd_hi ?_ ?_ v⟩
  · have hc_pos : 0 < c := by linarith
    have hle : cpThresholdDelta c ≤ 0.252 / Real.sqrt c := by
      rw [cpThresholdDelta_eq]
      have : 1 / (4 * Real.sqrt c) = 0.25 / Real.sqrt c := by ring
      rw [this]; exact div_le_div_of_nonneg_right (by norm_num) (Real.sqrt_nonneg c)
    have hfl := Nat.lt_floor_add_one (((1 / 2 : ℝ) - cpThresholdDelta c) * (d : ℝ))
    have hmul := mul_le_mul_of_nonneg_right (show (1 / 2 : ℝ) - 0.252 / Real.sqrt c ≤
      (1 / 2 : ℝ) - cpThresholdDelta c by linarith) (Nat.cast_nonneg (α := ℝ) d)
    linarith
  · have hδ_le : cpThresholdDelta c ≤ 1 / 4 := by
      rw [cpThresholdDelta_eq]
      have : 1 < Real.sqrt c := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) hc
      rw [div_le_iff₀ (by positivity)]; linarith
    exact Nat.floor_le (by nlinarith [Nat.cast_nonneg (α := ℝ) d])

/-! ### Pairwise independence and minimum Hamming distance w.h.p. (`main.tex:438-442`) -/

/-- Pairwise independence of Hamming-distance events `‖X i - Y j‖₁ ≤ t` under `cpDistribution n d`:
for any two distinct pairs `(i, j) ≠ (i', j')`, the joint probability equals `q₀²`, where
`q₀ = Pr_{w ~ uniformVecPMF d}[‖w‖₁ ≤ t]`. -/
theorem cpDistribution_pair_indep (n d t : ℕ) {i j i' j' : Fin n} (hne : (i, j) ≠ (i', j')) :
    ((cpDistribution n d).toOuterMeasure
        {ω | hammingDist (ω.1 i) (ω.2 j) ≤ t ∧ hammingDist (ω.1 i') (ω.2 j') ≤ t}).toReal =
      ((uniformVecPMF d).toOuterMeasure {w | hammingWeight w ≤ t}).toReal ^ 2 := by
  classical
  set q₀ : ℝ := ((uniformVecPMF d).toOuterMeasure {w | hammingWeight w ≤ t}).toReal
  have hfix : ∀ u : Fin d → Bool,
      ((uniformVecPMF d).toOuterMeasure {v | hammingDist u v ≤ t}).toReal = q₀ := fun u => by
    have hcomm : {v : Fin d → Bool | hammingDist u v ≤ t} =
        {v : Fin d → Bool | hammingDist v u ≤ t} := by
      ext v; simp [hammingDist_comm]
    rw [hcomm]; exact uniformVec_hammingDist_prob_eq d u (fun k => k ≤ t)
  -- Helper: two-coordinate marginal of `iid μ n` at distinct indices `a ≠ b`.
  have hiid2 : ∀ (a b : Fin n) (_hab : a ≠ b) (E₁ E₂ : Set (Fin d → Bool)),
      ((Cslib.Probability.PMF.iid (uniformVecPMF d) n).toOuterMeasure
          {Z | Z a ∈ E₁ ∧ Z b ∈ E₂}).toReal =
        ((uniformVecPMF d).toOuterMeasure E₁).toReal *
          ((uniformVecPMF d).toOuterMeasure E₂).toReal := by
    intro a b hab E₁ E₂
    rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite,
      Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite,
      Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
    let e : (Fin n → Fin d → Bool) ≃
        ((Fin d → Bool) × (Fin d → Bool) × ({k : Fin n // k ≠ a ∧ k ≠ b} → Fin d → Bool)) :=
      { toFun := fun Z => (Z a, Z b, fun k => Z k.1)
        invFun := fun ⟨u, v, rest⟩ k =>
          if hka : k = a then u else if hkb : k = b then v else rest ⟨k, hka, hkb⟩
        left_inv := fun Z => by ext k; dsimp only; split_ifs <;> simp_all
        right_inv := fun ⟨u, v, rest⟩ => by
          refine Prod.ext (by simp) (Prod.ext (by simp [hab.symm]) ?_)
          ext ⟨k, hka, hkb⟩; simp [hka, hkb] }
    have hpmf : ∀ Z : Fin n → Fin d → Bool,
        ((Cslib.Probability.PMF.iid (uniformVecPMF d) n) Z).toReal =
          (uniformVecPMF d (Z a)).toReal * (uniformVecPMF d (Z b)).toReal *
            ∏ k : {k : Fin n // k ≠ a ∧ k ≠ b}, (uniformVecPMF d (Z k.1)).toReal := by
      intro Z
      rw [Cslib.Probability.PMF.iid_apply, ENNReal.toReal_prod]
      have hsplit : (Finset.univ : Finset (Fin n)) =
          insert a (insert b (Finset.univ.filter fun k : Fin n => k ≠ a ∧ k ≠ b)) := by
        ext k; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and,
          true_iff]; tauto
      have hna : a ∉ insert b (Finset.univ.filter fun k : Fin n => k ≠ a ∧ k ≠ b) := by
        simp [hab]
      have hnb : b ∉ (Finset.univ.filter fun k : Fin n => k ≠ a ∧ k ≠ b) := by simp
      rw [hsplit, Finset.prod_insert hna, Finset.prod_insert hnb, mul_assoc]
      congr 1; congr 1
      exact Finset.prod_subtype (p := fun k : Fin n => k ≠ a ∧ k ≠ b)
        (Finset.univ.filter fun k : Fin n => k ≠ a ∧ k ≠ b)
        (fun _ => by simp) (fun k => (uniformVecPMF d (Z k)).toReal)
    have hrest_sum : ∑ rest : {k : Fin n // k ≠ a ∧ k ≠ b} → Fin d → Bool,
        ∏ k : {k : Fin n // k ≠ a ∧ k ≠ b}, (uniformVecPMF d (rest k)).toReal = 1 := by
      rw [← Fintype.prod_sum
        (f := fun (_ : {k : Fin n // k ≠ a ∧ k ≠ b}) (v : Fin d → Bool) =>
          (uniformVecPMF d v).toReal)]
      exact Finset.prod_eq_one fun _ _ => Cslib.Probability.PMF.sum_toReal _
    rw [← Equiv.sum_comp e.symm]
    simp_rw [hpmf, Fintype.sum_prod_type]
    have hterm : ∀ u v rest,
        (uniformVecPMF d (e.symm (u, v, rest) a)).toReal *
          (uniformVecPMF d (e.symm (u, v, rest) b)).toReal *
          (∏ k : {k : Fin n // k ≠ a ∧ k ≠ b},
            (uniformVecPMF d (e.symm (u, v, rest) k.1)).toReal) *
          (if e.symm (u, v, rest) ∈ {Z | Z a ∈ E₁ ∧ Z b ∈ E₂} then (1 : ℝ) else 0) =
        ((uniformVecPMF d u).toReal * if u ∈ E₁ then 1 else 0) *
          ((uniformVecPMF d v).toReal * if v ∈ E₂ then 1 else 0) *
          (∏ k : {k : Fin n // k ≠ a ∧ k ≠ b}, (uniformVecPMF d (rest k)).toReal) := by
      intro u v rest
      have ha_eq : e.symm (u, v, rest) a = u := by simp [e]
      have hb_eq : e.symm (u, v, rest) b = v := by simp [e, hab.symm]
      have hk_eq : ∀ k : {k : Fin n // k ≠ a ∧ k ≠ b}, e.symm (u, v, rest) k.1 = rest k := by
        intro ⟨k, hka, hkb⟩; simp [e, hka, hkb]
      simp only [Set.mem_ofPred_eq, ha_eq, hb_eq, hk_eq]
      by_cases h1 : u ∈ E₁ <;> by_cases h2 : v ∈ E₂ <;> simp [h1, h2]
    simp_rw [hterm]
    simp_rw [← Finset.mul_sum, hrest_sum, mul_one, ← Finset.mul_sum, ← Finset.sum_mul]
  -- Now expand the product `cpDistribution n d = (iid n) × (iid n)` by conditioning on `X`!
  rw [cpDistribution_eq_pair, Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite,
    Fintype.sum_prod_type]
  have hprod : ∀ X Y,
      (((Cslib.Probability.PMF.iid (uniformVecPMF d) n).bind fun X' =>
          (Cslib.Probability.PMF.iid (uniformVecPMF d) n).map fun Y' => (X', Y')) (X, Y)).toReal =
        ((Cslib.Probability.PMF.iid (uniformVecPMF d) n) X).toReal *
          ((Cslib.Probability.PMF.iid (uniformVecPMF d) n) Y).toReal := fun X Y => by
    rw [pair_pmf_apply, ENNReal.toReal_mul]
  simp_rw [hprod]
  by_cases hj : j = j'
  · -- `j = j'`, hence `i ≠ i'`: condition on `Y`!
    subst hj
    have hii' : i ≠ i' := fun h => hne (by rw [h])
    rw [Finset.sum_comm]
    have hinner : ∀ Y : Fin n → Fin d → Bool,
        ∑ X : Fin n → Fin d → Bool,
          ((Cslib.Probability.PMF.iid (uniformVecPMF d) n) X).toReal *
            ((Cslib.Probability.PMF.iid (uniformVecPMF d) n) Y).toReal *
            (if (X, Y) ∈ {ω | hammingDist (ω.1 i) (ω.2 j) ≤ t ∧
                hammingDist (ω.1 i') (ω.2 j) ≤ t} then (1 : ℝ) else 0) =
          ((Cslib.Probability.PMF.iid (uniformVecPMF d) n) Y).toReal * q₀ ^ 2 := by
      intro Y
      have hfactor : ∀ X : Fin n → Fin d → Bool,
          ((Cslib.Probability.PMF.iid (uniformVecPMF d) n) X).toReal *
            ((Cslib.Probability.PMF.iid (uniformVecPMF d) n) Y).toReal *
            (if (X, Y) ∈ {ω | hammingDist (ω.1 i) (ω.2 j) ≤ t ∧
                hammingDist (ω.1 i') (ω.2 j) ≤ t} then (1 : ℝ) else 0) =
          ((Cslib.Probability.PMF.iid (uniformVecPMF d) n) Y).toReal *
            (((Cslib.Probability.PMF.iid (uniformVecPMF d) n) X).toReal *
              if X ∈ {Z | Z i ∈ {u | hammingDist u (Y j) ≤ t} ∧
                  Z i' ∈ {u | hammingDist u (Y j) ≤ t}} then (1 : ℝ) else 0) := by
        intro X; simp only [Set.mem_ofPred_eq]; ring
      simp_rw [hfactor, ← Finset.mul_sum, ← Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
      rw [hiid2 i i' hii', uniformVec_hammingDist_prob_eq d (Y j) (fun k => k ≤ t), sq]
    simp_rw [hinner, ← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
  · -- `j ≠ j'`: condition on `X`!
    have hinner : ∀ X : Fin n → Fin d → Bool,
        ∑ Y : Fin n → Fin d → Bool,
          ((Cslib.Probability.PMF.iid (uniformVecPMF d) n) X).toReal *
            ((Cslib.Probability.PMF.iid (uniformVecPMF d) n) Y).toReal *
            (if (X, Y) ∈ {ω | hammingDist (ω.1 i) (ω.2 j) ≤ t ∧
                hammingDist (ω.1 i') (ω.2 j') ≤ t} then (1 : ℝ) else 0) =
          ((Cslib.Probability.PMF.iid (uniformVecPMF d) n) X).toReal * q₀ ^ 2 := by
      intro X
      have hfactor : ∀ Y : Fin n → Fin d → Bool,
          ((Cslib.Probability.PMF.iid (uniformVecPMF d) n) X).toReal *
            ((Cslib.Probability.PMF.iid (uniformVecPMF d) n) Y).toReal *
            (if (X, Y) ∈ {ω | hammingDist (ω.1 i) (ω.2 j) ≤ t ∧
                hammingDist (ω.1 i') (ω.2 j') ≤ t} then (1 : ℝ) else 0) =
          ((Cslib.Probability.PMF.iid (uniformVecPMF d) n) X).toReal *
            (((Cslib.Probability.PMF.iid (uniformVecPMF d) n) Y).toReal *
              if Y ∈ {Z | Z j ∈ {v | hammingDist (X i) v ≤ t} ∧
                  Z j' ∈ {v | hammingDist (X i') v ≤ t}} then (1 : ℝ) else 0) := by
        intro Y; simp only [Set.mem_ofPred_eq]; ring
      simp_rw [hfactor, ← Finset.mul_sum, ← Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
      rw [hiid2 j j' hj, hfix (X i), hfix (X i'), sq]
    simp_rw [hinner, ← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]

/-- Marginal single-pair distance probability under `cpDistribution n d`. -/
theorem cpDistribution_single_dist_prob (n d t : ℕ) (i j : Fin n) :
    ((cpDistribution n d).toOuterMeasure {ω | hammingDist (ω.1 i) (ω.2 j) ≤ t}).toReal =
      ((uniformVecPMF d).toOuterMeasure {w | hammingWeight w ≤ t}).toReal := by
  classical
  rw [cpDistribution_eq_pair]
  have heval_x : (Cslib.Probability.PMF.iid (uniformVecPMF d) n).map (fun X => X i) =
      uniformVecPMF d := by
    rw [← Cslib.Probability.PMF.piFin_const]; exact Cslib.Probability.PMF.piFin_map_eval _ i
  have heval_y : (Cslib.Probability.PMF.iid (uniformVecPMF d) n).map (fun Y => Y j) =
      uniformVecPMF d := by
    rw [← Cslib.Probability.PMF.piFin_const]; exact Cslib.Probability.PMF.piFin_map_eval _ j
  have hmap : ((Cslib.Probability.PMF.iid (uniformVecPMF d) n).bind fun X =>
        (Cslib.Probability.PMF.iid (uniformVecPMF d) n).map fun Y => (X, Y)).map
        (fun ω => (ω.1 i, ω.2 j)) =
      (uniformVecPMF d).bind fun u => (uniformVecPMF d).map fun v => (u, v) := by
    calc ((Cslib.Probability.PMF.iid (uniformVecPMF d) n).bind fun X =>
            (Cslib.Probability.PMF.iid (uniformVecPMF d) n).map fun Y => (X, Y)).map
            (fun ω => (ω.1 i, ω.2 j))
        = (Cslib.Probability.PMF.iid (uniformVecPMF d) n).bind fun X =>
            ((Cslib.Probability.PMF.iid (uniformVecPMF d) n).map fun Y => Y j).map fun v =>
              (X i, v) := by
          rw [PMF.map_bind]; congr 1; funext X; rw [PMF.map_comp, PMF.map_comp]; rfl
      _ = (Cslib.Probability.PMF.iid (uniformVecPMF d) n).bind fun X =>
            (uniformVecPMF d).map fun v => (X i, v) := by simp_rw [heval_y]
      _ = ((Cslib.Probability.PMF.iid (uniformVecPMF d) n).map fun X => X i).bind fun u =>
            (uniformVecPMF d).map fun v => (u, v) := by rw [PMF.bind_map]; rfl
      _ = (uniformVecPMF d).bind fun u => (uniformVecPMF d).map fun v => (u, v) := by
          rw [heval_x]
  have heq : ((Cslib.Probability.PMF.iid (uniformVecPMF d) n).bind fun X =>
        (Cslib.Probability.PMF.iid (uniformVecPMF d) n).map fun Y => (X, Y)).toOuterMeasure
        {ω | hammingDist (ω.1 i) (ω.2 j) ≤ t} =
      ((uniformVecPMF d).bind fun u => (uniformVecPMF d).map fun v => (u, v)).toOuterMeasure
        {p | hammingDist p.1 p.2 ≤ t} := by
    conv_rhs => rw [← hmap]
    rw [PMF.toOuterMeasure_map_apply]; rfl
  rw [heq, Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite, Fintype.sum_prod_type]
  have hprod : ∀ u v, (((uniformVecPMF d).bind fun u' =>
      (uniformVecPMF d).map fun v' => (u', v')) (u, v)).toReal =
      (uniformVecPMF d u).toReal * (uniformVecPMF d v).toReal := fun u v => by
    rw [pair_pmf_apply, ENNReal.toReal_mul]
  simp_rw [hprod]
  rw [Finset.sum_comm]
  have hinner : ∀ v : Fin d → Bool,
      ∑ u : Fin d → Bool, (uniformVecPMF d u).toReal * (uniformVecPMF d v).toReal *
        (if (u, v) ∈ {p | hammingDist p.1 p.2 ≤ t} then (1 : ℝ) else 0) =
      (uniformVecPMF d v).toReal *
        ((uniformVecPMF d).toOuterMeasure {w | hammingWeight w ≤ t}).toReal := by
    intro v
    have hfac : ∀ u, (uniformVecPMF d u).toReal * (uniformVecPMF d v).toReal *
        (if (u, v) ∈ {p | hammingDist p.1 p.2 ≤ t} then (1 : ℝ) else 0) =
      (uniformVecPMF d v).toReal * ((uniformVecPMF d u).toReal *
        if u ∈ {u | hammingDist u v ≤ t} then (1 : ℝ) else 0) := by
      intro u; simp only [Set.mem_ofPred_eq]; ring
    simp_rw [hfac, ← Finset.mul_sum, ← Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
    rw [uniformVec_hammingDist_prob_eq d v (fun k => k ≤ t)]
  simp_rw [hinner, ← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]

/-- Generalized high-probability minimum Hamming distance valid for any integer threshold `tMax`
satisfying `((1/2) - 0.252 / √c) * d - 1 ≤ tMax ≤ ((1/2) - 1/(4 √c)) * d`. -/
theorem cp_min_dist_whp_of_tMax {c : ℝ} (hc : 1 < c) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ d tMax : ℕ,
      c * Real.logb 2 (n : ℝ) - 1 ≤ (d : ℝ) →
      (d : ℝ) ≤ c * Real.logb 2 (n : ℝ) →
      ((1 / 2 : ℝ) - 0.252 / Real.sqrt c) * (d : ℝ) - 1 ≤ (tMax : ℝ) →
      (tMax : ℝ) ≤ ((1 / 2 : ℝ) - cpThresholdDelta c) * (d : ℝ) →
      1 - (n : ℝ)⁻¹ ≤
        ((cpDistribution n d).toOuterMeasure
          {ω | ∃ i j : Fin n, hammingDist (ω.1 i) (ω.2 j) ≤ tMax}).toReal := by
  classical
  obtain ⟨n₁, hn₁⟩ := uniform_hammingDist_le_lower_of_tMax hc
  refine ⟨max n₁ 4, fun n hn d tMax hd_lo hd_hi ht_lo ht_hi => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hq₀_lo : (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤
      ((uniformVecPMF d).toOuterMeasure {w | hammingWeight w ≤ tMax}).toReal := by
    have h0 := hn₁ n ((le_max_left _ _).trans hn) d tMax hd_lo hd_hi ht_lo ht_hi (fun _ => false)
    rwa [uniformVec_hammingDist_prob_eq d (fun _ => false) (fun k => k ≤ tMax)] at h0
  set q₀ : ℝ := ((uniformVecPMF d).toOuterMeasure {w | hammingWeight w ≤ tMax}).toReal
  have hq₀_pos : 0 < q₀ := lt_of_lt_of_le (Real.rpow_pos_of_pos hn_pos _) hq₀_lo
  -- Let `S(ω) = ∑_{p : Fin n × Fin n} 1_{dist(X p.1, Y p.2) ≤ tMax}`.
  let S : ((Fin n → Fin d → Bool) × (Fin n → Fin d → Bool)) → ℝ := fun ω =>
    ∑ p : Fin n × Fin n, if hammingDist (ω.1 p.1) (ω.2 p.2) ≤ tMax then (1 : ℝ) else 0
  have hE1 : ∑ ω, (cpDistribution n d ω).toReal * S ω = (n : ℝ) ^ 2 * q₀ := by
    simp_rw [S, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hpair : ∀ p : Fin n × Fin n,
        ∑ ω, (cpDistribution n d ω).toReal *
          (if hammingDist (ω.1 p.1) (ω.2 p.2) ≤ tMax then (1 : ℝ) else 0) = q₀ := by
      intro ⟨i, j⟩
      have h := cpDistribution_single_dist_prob n d tMax i j
      rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite] at h
      simpa only [Set.mem_ofPred_eq] using h
    simp_rw [hpair]
    simp [sq]
  have hE2 : ∑ ω, (cpDistribution n d ω).toReal * (S ω) ^ 2 ≤
      (n : ℝ) ^ 2 * q₀ + ((n : ℝ) ^ 2 * q₀) ^ 2 := by
    have hsq_exp : ∀ ω, (S ω) ^ 2 =
        ∑ p₁ : Fin n × Fin n, ∑ p₂ : Fin n × Fin n,
          if hammingDist (ω.1 p₁.1) (ω.2 p₁.2) ≤ tMax ∧
             hammingDist (ω.1 p₂.1) (ω.2 p₂.2) ≤ tMax then (1 : ℝ) else 0 := by
      intro ω
      dsimp only [S]
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p₂ _ => ?_
      split_ifs <;> simp_all
    simp_rw [hsq_exp, Finset.mul_sum]
    rw [Finset.sum_comm]
    have houter : ∀ p₁ : Fin n × Fin n,
        ∑ ω, ∑ p₂ : Fin n × Fin n, (cpDistribution n d ω).toReal *
            (if hammingDist (ω.1 p₁.1) (ω.2 p₁.2) ≤ tMax ∧
                hammingDist (ω.1 p₂.1) (ω.2 p₂.2) ≤ tMax then (1 : ℝ) else 0) ≤
          q₀ + (n : ℝ) ^ 2 * q₀ ^ 2 := by
      intro p₁
      rw [Finset.sum_comm]
      have hterm : ∀ p₂ : Fin n × Fin n,
          ∑ ω, (cpDistribution n d ω).toReal *
            (if hammingDist (ω.1 p₁.1) (ω.2 p₁.2) ≤ tMax ∧
                hammingDist (ω.1 p₂.1) (ω.2 p₂.2) ≤ tMax then (1 : ℝ) else 0) =
            if p₁ = p₂ then q₀ else q₀ ^ 2 := by
        intro p₂
        split_ifs with heq
        · subst heq
          have h := cpDistribution_single_dist_prob n d tMax p₁.1 p₁.2
          rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite] at h
          simpa only [Set.mem_ofPred_eq, and_self] using h
        · have h := cpDistribution_pair_indep n d tMax heq
          rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite] at h
          simpa only [Set.mem_ofPred_eq] using h
      simp_rw [hterm]
      calc ∑ p₂ : Fin n × Fin n, (if p₁ = p₂ then q₀ else q₀ ^ 2)
          ≤ ∑ p₂ : Fin n × Fin n, ((if p₁ = p₂ then q₀ else 0) + q₀ ^ 2) := by
            refine Finset.sum_le_sum fun p₂ _ => ?_
            split_ifs <;> linarith [sq_nonneg q₀]
        _ = q₀ + (n : ℝ) ^ 2 * q₀ ^ 2 := by
            rw [Finset.sum_add_distrib]
            simp [sq]
    calc ∑ p₁ : Fin n × Fin n, ∑ ω, ∑ p₂ : Fin n × Fin n, _
        ≤ ∑ _p₁ : Fin n × Fin n, (q₀ + (n : ℝ) ^ 2 * q₀ ^ 2) :=
          Finset.sum_le_sum fun p₁ _ => houter p₁
      _ = (n : ℝ) ^ 2 * q₀ + ((n : ℝ) ^ 2 * q₀) ^ 2 := by simp [sq]; ring
  -- Second-moment Chebyshev bound on `{S = 0}`:
  set μ : ℝ := (n : ℝ) ^ 2 * q₀
  have hμ_pos : 0 < μ := by positivity
  have hvar : ∑ ω, (cpDistribution n d ω).toReal * (S ω - μ) ^ 2 ≤ μ := by
    have hexp : ∀ ω, (cpDistribution n d ω).toReal * (S ω - μ) ^ 2 =
        (cpDistribution n d ω).toReal * (S ω) ^ 2 -
          2 * μ * ((cpDistribution n d ω).toReal * S ω) +
          μ ^ 2 * (cpDistribution n d ω).toReal := fun ω => by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Cslib.Probability.PMF.sum_toReal, hE1]
    linarith only [hE2]
  have hfail_le : ((cpDistribution n d).toOuterMeasure
      {ω | ¬∃ i j : Fin n, hammingDist (ω.1 i) (ω.2 j) ≤ tMax}).toReal ≤ μ⁻¹ := by
    rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
    have hpt : ∀ ω, μ ^ 2 * ((cpDistribution n d ω).toReal *
          if ω ∈ {ω | ¬∃ i j : Fin n, hammingDist (ω.1 i) (ω.2 j) ≤ tMax} then (1 : ℝ) else 0) ≤
        (cpDistribution n d ω).toReal * (S ω - μ) ^ 2 := by
      intro ω
      by_cases h0 : ¬∃ i j : Fin n, hammingDist (ω.1 i) (ω.2 j) ≤ tMax
      · have hSz : S ω = 0 := by
          dsimp only [S]
          refine Finset.sum_eq_zero fun ⟨i, j⟩ _ => ?_
          have hno : ¬(hammingDist (ω.1 i) (ω.2 j) ≤ tMax) := fun h => h0 ⟨i, j, h⟩
          simp [hno]
        simp only [Set.mem_ofPred_eq, ite_eq_left h0, mul_one, hSz, zero_sub, neg_sq]
        linarith
      · simp only [Set.mem_ofPred_eq, ite_eq_right h0, mul_zero]
        exact mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
    have hsum : μ ^ 2 * ∑ ω, (cpDistribution n d ω).toReal *
          (if ω ∈ {ω | ¬∃ i j : Fin n, hammingDist (ω.1 i) (ω.2 j) ≤ tMax} then (1 : ℝ) else 0) ≤
        μ := by
      rw [Finset.mul_sum]
      exact (Finset.sum_le_sum fun ω _ => hpt ω).trans hvar
    rw [inv_eq_one_div, le_div_iff₀ hμ_pos]
    have hcancel : μ ^ 2 * _ ≤ μ := hsum
    nlinarith only [hsum, hμ_pos]
  have hμ_ge : (n : ℝ) ≤ μ := by
    dsimp only [μ]
    calc (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (n : ℝ) ^ (3 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num)
      _ = (n : ℝ) ^ 2 * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
          rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hn_pos]; norm_num
      _ ≤ (n : ℝ) ^ 2 * q₀ := mul_le_mul_of_nonneg_left hq₀_lo (sq_nonneg _)
  have hcompl := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl (cpDistribution n d)
    {ω | ∃ i j : Fin n, hammingDist (ω.1 i) (ω.2 j) ≤ tMax}
  have hinv_le : μ⁻¹ ≤ (n : ℝ)⁻¹ := inv_anti₀ hn_pos hμ_ge
  have hcompl_eq : ({ω : (Fin n → Fin d → Bool) × (Fin n → Fin d → Bool) |
      ∃ i j : Fin n, hammingDist (ω.1 i) (ω.2 j) ≤ tMax})ᶜ =
      {ω | ¬∃ i j : Fin n, hammingDist (ω.1 i) (ω.2 j) ≤ tMax} := rfl
  rw [hcompl_eq] at hcompl
  linarith only [hcompl, hfail_le, hinv_le]

/-- **High-probability minimum Hamming distance** (Section 3.1, `main.tex:438-442`): for any
`c > 1` and sufficiently large `n`, with `c log₂ n - 1 ≤ d ≤ c log₂ n`, with probability at least
`1 - n⁻¹` there exists a pair `(i, j)` with `hammingDist (X i) (Y j) ≤ ⌊(1/2 - 1/(4 √c)) d⌋`. -/
theorem cp_min_dist_whp {c : ℝ} (hc : 1 < c) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ d : ℕ,
      c * Real.logb 2 (n : ℝ) - 1 ≤ (d : ℝ) →
      (d : ℝ) ≤ c * Real.logb 2 (n : ℝ) →
      let tMax := ⌊((1 / 2 : ℝ) - cpThresholdDelta c) * (d : ℝ)⌋₊
      1 - (n : ℝ)⁻¹ ≤
        ((cpDistribution n d).toOuterMeasure
          {ω | ∃ i j : Fin n, hammingDist (ω.1 i) (ω.2 j) ≤ tMax}).toReal := by
  obtain ⟨n₀, hn₀⟩ := cp_min_dist_whp_of_tMax hc
  refine ⟨n₀, fun n hn d hd_lo hd_hi => hn₀ n hn d _ hd_lo hd_hi ?_ ?_⟩
  · have hle : cpThresholdDelta c ≤ 0.252 / Real.sqrt c := by
      rw [cpThresholdDelta_eq]
      have : 1 / (4 * Real.sqrt c) = 0.25 / Real.sqrt c := by ring
      rw [this]; exact div_le_div_of_nonneg_right (by norm_num) (Real.sqrt_nonneg c)
    have hfl := Nat.lt_floor_add_one (((1 / 2 : ℝ) - cpThresholdDelta c) * (d : ℝ))
    have hmul := mul_le_mul_of_nonneg_right (show (1 / 2 : ℝ) - 0.252 / Real.sqrt c ≤
      (1 / 2 : ℝ) - cpThresholdDelta c by linarith) (Nat.cast_nonneg (α := ℝ) d)
    linarith
  · have hδ_le : cpThresholdDelta c ≤ 1 / 4 := by
      rw [cpThresholdDelta_eq]
      have : 1 < Real.sqrt c := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) hc
      rw [div_le_iff₀ (by positivity)]; linarith
    exact Nat.floor_le (by nlinarith [Nat.cast_nonneg (α := ℝ) d])

end Papers.arxiv_2410_22477
