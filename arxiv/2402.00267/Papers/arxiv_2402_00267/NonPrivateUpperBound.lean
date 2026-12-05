module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Bun, Gautam Kamath, Argyris Mouzakis,
   Vikrant Singhal, "Not All Learnable Distribution Classes are Privately Learnable",
   arXiv:2402.00267, https://arxiv.org/abs/2402.00267. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_00267.Defs
public import CslibFrontier.Probability.BoundedDifferences
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Non-Private Sample Complexity Upper Bound

This module formalizes Lemma 3.6 of Bun, Kamath, Mouzakis, and Singhal,
*Not All Learnable Distribution Classes are Privately Learnable* (`arXiv:2402.00267`), together
with the dimension-oblivious non-private learner over `H_{α/2} = ⋃_{d ≥ 2} H_{α/2, d}` used in
Theorem 3.7 Part 1.

## Main definitions

* `Papers.arxiv_2402_00267.sampleMean`: empirical mean of `m` binary vectors in `{0, 1}^d`.
* `Papers.arxiv_2402_00267.nonPrivEstMean`, `nonPrivAlgo`: fixed-dimension non-private learner
  averaging all first-component samples from `{0, 1}^d`.
* `Papers.arxiv_2402_00267.nonPrivUniversalAlgo`: dimension-oblivious non-private learner on
  `AmbientSample` reading `d` from the first binary-vector sample and averaging all binary samples.

## Main results

* `Papers.arxiv_2402_00267.bernoulliProduct_sampleMean_l2_prob`: folklore `ℓ₂` concentration for
  binary product sample mean, proved via McDiarmid's bounded-differences inequality
  (`Cslib.Probability.HasBoundedDifferences.pi_ge_mean_add`).
* `non_priv_ub`, `non_priv_ub_exists`: Lemma 3.6, showing `n = O(log(1/β) / α³)` samples suffice
  to learn `H_{α/2, d}`
  to TV error `≤ α` with probability `≥ 1 - β` (independent of `d`).
* `Papers.arxiv_2402_00267.non_priv_universal_ub`: dimension-oblivious `O(log(2/β) / α³)` sample
  complexity over the entire union class `H_{α/2}`.
-/

public section

namespace Papers.arxiv_2402_00267

open scoped ENNReal BigOperators
open Cslib.Probability

/-! ### Empirical Mean and McDiarmid `ℓ₂` Concentration for Binary Product Distributions -/

/-- Empirical mean of `m` binary vectors `Y : Fin m → Fin d → Bool`. -/
noncomputable def sampleMean {m d : ℕ} (Y : Fin m → Fin d → Bool) : Fin d → ℝ :=
  fun j => (∑ r : Fin m, if Y r j then (1 : ℝ) else 0) / (m : ℝ)

/-- Every coordinate of `sampleMean Y` lies in `[0, 1]`. -/
theorem sampleMean_inUnitCube {m d : ℕ} (Y : Fin m → Fin d → Bool) :
    InUnitCube d (sampleMean Y) := by
  intro j
  unfold sampleMean
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    constructor
    · exact div_nonneg (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num) hmR.le
    · rw [div_le_one hmR]
      calc
        ∑ r : Fin m, (if Y r j then (1 : ℝ) else 0) ≤ ∑ _r : Fin m, (1 : ℝ) :=
          Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num
        _ = (m : ℝ) := by simp

private theorem sqrt_l2DistSq_triangle {d : ℕ} (u v : Fin d → ℝ) :
    Real.sqrt (∑ j : Fin d, (u j + v j) ^ 2) ≤
      Real.sqrt (∑ j : Fin d, (u j) ^ 2) + Real.sqrt (∑ j : Fin d, (v j) ^ 2) := by
  have hsu : 0 ≤ ∑ j : Fin d, (u j) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsv : 0 ≤ ∑ j : Fin d, (v j) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [Real.sqrt_le_iff]
  refine ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d)) u v
  have hinner : ∑ j : Fin d, u j * v j ≤
      Real.sqrt (∑ j : Fin d, (u j) ^ 2) * Real.sqrt (∑ j : Fin d, (v j) ^ 2) := by
    rw [← Real.sqrt_mul hsu]
    exact Real.le_sqrt_of_sq_le hcs
  have hexp : ∑ j : Fin d, (u j + v j) ^ 2 =
      (∑ j : Fin d, (u j) ^ 2) + 2 * (∑ j : Fin d, u j * v j) + ∑ j : Fin d, (v j) ^ 2 := by
    simp_rw [add_sq, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  have hrhs :
      (Real.sqrt (∑ j : Fin d, (u j) ^ 2) + Real.sqrt (∑ j : Fin d, (v j) ^ 2)) ^ 2 =
        (∑ j : Fin d, (u j) ^ 2) +
          2 * (Real.sqrt (∑ j : Fin d, (u j) ^ 2) * Real.sqrt (∑ j : Fin d, (v j) ^ 2)) +
          ∑ j : Fin d, (v j) ^ 2 := by
    rw [add_sq, Real.sq_sqrt hsu, Real.sq_sqrt hsv]
    ring
  linarith

/-- Changing one sample row alters `‖sampleMean Y - p‖₂` by at most `√d / m`. -/
theorem hasBoundedDifferences_l2Err_sampleMean {m d : ℕ} (hm : 0 < m) (p : Fin d → ℝ) :
    HasBoundedDifferences
      (fun Y : Fin m → Fin d → Bool => Real.sqrt (l2DistSq (sampleMean Y) p))
      (fun _ : Fin m => Real.sqrt (d : ℝ) / (m : ℝ)) := by
  intro Y r a
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  let Y' := Function.update Y r a
  let w : Fin d → ℝ := fun j => sampleMean Y' j - sampleMean Y j
  have hw_coord (j : Fin d) : |w j| ≤ 1 / (m : ℝ) := by
    dsimp only [w, Y']
    unfold sampleMean
    rw [← sub_div, ← Finset.sum_sub_distrib,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
    have hrest : ∑ i ∈ Finset.univ.erase r,
        ((if Function.update Y r a i j then (1 : ℝ) else 0) - (if Y i j then 1 else 0)) = 0 :=
      Finset.sum_eq_zero fun i hi => by
        rw [Function.update_of_ne (Finset.mem_erase.mp hi).1, sub_self]
    rw [hrest, add_zero, Function.update_self, abs_div, abs_of_pos hmR]
    refine div_le_div_of_nonneg_right ?_ hmR.le
    cases a j <;> cases Y r j <;> norm_num
  have hw_norm : Real.sqrt (∑ j : Fin d, (w j) ^ 2) ≤ Real.sqrt (d : ℝ) / (m : ℝ) := by
    rw [Real.sqrt_le_iff]
    refine ⟨div_nonneg (Real.sqrt_nonneg _) hmR.le, ?_⟩
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    calc
      ∑ j : Fin d, (w j) ^ 2 ≤ ∑ _j : Fin d, (1 / (m : ℝ)) ^ 2 := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hw_coord j) 2
      _ = (d : ℝ) / (m : ℝ) ^ 2 := by simp [div_eq_mul_inv]
  have h1 : Real.sqrt (l2DistSq (sampleMean Y') p) ≤
      Real.sqrt (l2DistSq (sampleMean Y) p) + Real.sqrt (∑ j : Fin d, (w j) ^ 2) := by
    rw [l2DistSq_eq_sum, l2DistSq_eq_sum]
    have hrew : (fun j : Fin d => (sampleMean Y' j - p j) ^ 2) =
        fun j => ((sampleMean Y j - p j) + w j) ^ 2 := by
      funext j; dsimp only [w]; ring
    rw [hrew]
    exact sqrt_l2DistSq_triangle (fun j => sampleMean Y j - p j) w
  have h2 : Real.sqrt (l2DistSq (sampleMean Y) p) ≤
      Real.sqrt (l2DistSq (sampleMean Y') p) + Real.sqrt (∑ j : Fin d, (w j) ^ 2) := by
    rw [l2DistSq_eq_sum, l2DistSq_eq_sum]
    have hrew : (fun j : Fin d => (sampleMean Y j - p j) ^ 2) =
        fun j => ((sampleMean Y' j - p j) + (-w j)) ^ 2 := by
      funext j; dsimp only [w]; ring
    rw [hrew]
    have ht := sqrt_l2DistSq_triangle (fun j => sampleMean Y' j - p j) (fun j => -w j)
    simpa [neg_sq] using ht
  rw [abs_le]
  constructor <;> linarith

/-- Expected squared `ℓ₂` error of `sampleMean` under `m` i.i.d. draws from `bernoulliProduct p` is
at most `d / (4 * m)`. -/
theorem bernoulliProduct_sampleMean_mse_le {m d : ℕ} (hm : 0 < m)
    {p : Fin d → ℝ} (hp : InUnitCube d p) :
    ∑ Y : Fin m → Fin d → Bool,
        (Cslib.Probability.PMF.pi (fun _ : Fin m => bernoulliProduct p hp) Y).toReal *
          l2DistSq (sampleMean Y) p ≤
      (d : ℝ) / (4 * (m : ℝ)) := by
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  simp_rw [l2DistSq_eq_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hcoord (j : Fin d) :
      ∑ Y : Fin m → Fin d → Bool,
          (Cslib.Probability.PMF.pi (fun _ : Fin m => bernoulliProduct p hp) Y).toReal *
            (sampleMean Y j - p j) ^ 2 ≤
        1 / (4 * (m : ℝ)) := by
    let Pj := Cslib.Probability.PMF.pi fun _ : Fin m => bernoulliPMF (p j) (hp j)
    have hmap :
        (Cslib.Probability.PMF.pi fun _ : Fin m => bernoulliProduct p hp).map
          (fun (Y : Fin m → Fin d → Bool) (r : Fin m) => Y r j) = Pj := by
      dsimp only [Pj]
      rw [← Cslib.Probability.PMF.pi_map
        (p := fun _ : Fin m => bernoulliProduct p hp) (f := fun _ v => v j)]
      congr 1
      funext _
      exact bernoulliProduct_map_eval p hp j
    have hpush := Cslib.Probability.PMF.sum_map_mul
      (Cslib.Probability.PMF.pi fun _ : Fin m => bernoulliProduct p hp)
      (fun (Y : Fin m → Fin d → Bool) (r : Fin m) => Y r j)
      (fun y : Fin m → Bool =>
        ((∑ r : Fin m, if y r then (1 : ℝ) else 0) / (m : ℝ) - p j) ^ 2)
    rw [hmap] at hpush
    have hEq :
        ∑ Y : Fin m → Fin d → Bool,
            (Cslib.Probability.PMF.pi (fun _ : Fin m => bernoulliProduct p hp) Y).toReal *
              (sampleMean Y j - p j) ^ 2 =
        ∑ y : Fin m → Bool, (Pj y).toReal *
          ((∑ r : Fin m, ((if y r then (1 : ℝ) else 0) - p j)) / (m : ℝ)) ^ 2 := by
      unfold sampleMean
      rw [← hpush]
      refine Finset.sum_congr rfl fun y _ => congrArg _ ?_
      have hsub : (∑ r : Fin m, if y r then (1 : ℝ) else 0) / (m : ℝ) - p j =
          (∑ r : Fin m, ((if y r then (1 : ℝ) else 0) - p j)) / (m : ℝ) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        field_simp
      rw [hsub]
    rw [hEq]
    let c (b : Bool) : ℝ := (if b then (1 : ℝ) else 0) - p j
    have hsq (y : Fin m → Bool) :
        (Pj y).toReal * ((∑ r : Fin m, c (y r)) / (m : ℝ)) ^ 2 =
          (1 / (m : ℝ) ^ 2) * ∑ r₁ : Fin m, ∑ r₂ : Fin m,
            (Pj y).toReal * (c (y r₁) * c (y r₂)) := by
      rw [div_pow, sq, Finset.sum_mul_sum, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun r₁ _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r₂ _ => by ring
    change ∑ y : Fin m → Bool, (Pj y).toReal * ((∑ r : Fin m, c (y r)) / (m : ℝ)) ^ 2 ≤ _
    simp_rw [hsq]
    rw [← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hcomm :
        ∑ r₁ : Fin m, ∑ y : Fin m → Bool, ∑ r₂ : Fin m,
            (Pj y).toReal * (c (y r₁) * c (y r₂)) =
        ∑ r₁ : Fin m, ∑ r₂ : Fin m, ∑ y : Fin m → Bool,
            (Pj y).toReal * (c (y r₁) * c (y r₂)) :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hcomm]
    have hoff (r₁ r₂ : Fin m) (hne : r₁ ≠ r₂) :
        ∑ y : Fin m → Bool, (Pj y).toReal * (c (y r₁) * c (y r₂)) = 0 := by
      have hpi (y : Fin m → Bool) :
          (Pj y).toReal * (c (y r₁) * c (y r₂)) =
            ∏ l : Fin m, (bernoulliPMF (p j) (hp j) (y l)).toReal *
              (if l = r₁ then c (y l) else if l = r₂ then c (y l) else 1) := by
        dsimp only [Pj]
        rw [Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod, Finset.prod_mul_distrib]
        congr 1
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ r₁), ite_eq_left rfl,
          ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ r₂⟩),
          ite_eq_right hne.symm, ite_eq_left rfl]
        have hrest :
            ∏ l ∈ (Finset.univ.erase r₁).erase r₂,
              (if l = r₁ then c (y l) else if l = r₂ then c (y l) else 1) = 1 :=
          Finset.prod_eq_one fun l hl => by
            have hl2 := (Finset.mem_erase.mp hl).1
            have hl1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
            rw [ite_eq_right hl1, ite_eq_right hl2]
        rw [hrest, mul_one]
      simp_rw [hpi]
      rw [← Fintype.prod_sum (fun l b => (bernoulliPMF (p j) (hp j) b).toReal *
        (if l = r₁ then c b else if l = r₂ then c b else 1))]
      refine Finset.prod_eq_zero (Finset.mem_univ r₁) ?_
      simp only [↓reduceIte, Bool.false_eq_true, Fintype.sum_bool, bernoulliPMF_toReal_true,
        bernoulliPMF_toReal_false, c]
      ring
    have hdiag (r₁ : Fin m) :
        ∑ y : Fin m → Bool, (Pj y).toReal * (c (y r₁) * c (y r₁)) = p j * (1 - p j) := by
      have heval := Cslib.Probability.PMF.sum_pi_mul_eval
        (fun _ : Fin m => bernoulliPMF (p j) (hp j)) r₁ (fun b => c b * c b)
      rw [heval, Fintype.sum_bool, bernoulliPMF_toReal_true, bernoulliPMF_toReal_false]
      dsimp only [c]
      simp only [↓reduceIte, Bool.false_eq_true]
      ring
    have hsum_eq :
        ∑ r₁ : Fin m, ∑ r₂ : Fin m, ∑ y : Fin m → Bool,
            (Pj y).toReal * (c (y r₁) * c (y r₂)) =
        (m : ℝ) * (p j * (1 - p j)) := by
      calc
        ∑ r₁ : Fin m, ∑ r₂ : Fin m, ∑ y : Fin m → Bool,
            (Pj y).toReal * (c (y r₁) * c (y r₂))
            = ∑ r₁ : Fin m, p j * (1 - p j) := by
              refine Finset.sum_congr rfl fun r₁ _ => ?_
              rw [Finset.sum_eq_single r₁]
              · exact hdiag r₁
              · intro r₂ _ hr; exact hoff r₁ r₂ hr.symm
              · intro hr; exact absurd (Finset.mem_univ r₁) hr
        _ = (m : ℝ) * (p j * (1 - p j)) := by simp
    rw [hsum_eq]
    have hvar : p j * (1 - p j) ≤ 1 / 4 := by
      nlinarith [sq_nonneg (p j - 1 / 2)]
    have hstep : 1 / (m : ℝ) ^ 2 * ((m : ℝ) * (p j * (1 - p j))) = p j * (1 - p j) / (m : ℝ) := by
      field_simp
    rw [hstep]
    rw [div_le_div_iff₀ hmR (by positivity)]
    nlinarith
  calc
    ∑ j : Fin d, ∑ Y : Fin m → Fin d → Bool,
        (Cslib.Probability.PMF.pi (fun _ : Fin m => bernoulliProduct p hp) Y).toReal *
          (sampleMean Y j - p j) ^ 2
        ≤ ∑ _j : Fin d, (1 / (4 * (m : ℝ))) := Finset.sum_le_sum fun j _ => hcoord j
    _ = (d : ℝ) / (4 * (m : ℝ)) := by simp [div_eq_mul_inv]

/-- Folklore `ℓ₂` concentration for binary product sample mean (`main.tex:555-557`):
if `m ≥ max(4 / α², 8 * log(2 / β) / α²)`, then `Pr[‖sampleMean Y - p‖₂ > √d * α / 2] ≤ β / 2`. -/
theorem bernoulliProduct_sampleMean_l2_prob {m d : ℕ} (hm : 0 < m) (hd : 0 < d)
    {α β : ℝ} (hα : 0 < α) (hβ0 : 0 < β)
    (hm1 : 4 / α ^ 2 ≤ (m : ℝ)) (hm2 : 8 * Real.log (2 / β) / α ^ 2 ≤ (m : ℝ))
    {p : Fin d → ℝ} (hp : InUnitCube d p) :
    ((Cslib.Probability.PMF.pi (fun _ : Fin m => bernoulliProduct p hp)).toOuterMeasure
      {Y | Real.sqrt (d : ℝ) * α / 2 < Real.sqrt (l2DistSq (sampleMean Y) p)}).toReal ≤
      β / 2 := by
  let μ := Cslib.Probability.PMF.pi fun _ : Fin m => bernoulliProduct p hp
  let f : (Fin m → Fin d → Bool) → ℝ := fun Y => Real.sqrt (l2DistSq (sampleMean Y) p)
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hmean_sq : (∑ Y, (μ Y).toReal * f Y) ^ 2 ≤ (d : ℝ) / (4 * (m : ℝ)) := by
    have hf_bdd : ∀ Y, |f Y| ≤ Real.sqrt (d : ℝ) := fun Y => by
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      refine Real.sqrt_le_sqrt ?_
      rw [l2DistSq_eq_sum]
      calc
        ∑ j : Fin d, (sampleMean Y j - p j) ^ 2 ≤ ∑ _j : Fin d, (1 : ℝ) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have h1 := sampleMean_inUnitCube Y j
          have h2 := hp j
          rw [← sq_abs]
          have ha : |sampleMean Y j - p j| ≤ 1 :=
            abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
          nlinarith [abs_nonneg (sampleMean Y j - p j)]
        _ = (d : ℝ) := by simp
    have hj := sq_pmfExpect_le_pmfExpect_sq μ hf_bdd
    rw [pmfExpect_eq_sum, pmfExpect_eq_sum] at hj
    have hf2 : ∀ Y, (f Y) ^ 2 = l2DistSq (sampleMean Y) p := fun Y =>
      Real.sq_sqrt (l2DistSq_nonneg _ _)
    simp_rw [hf2] at hj
    exact hj.trans (bernoulliProduct_sampleMean_mse_le hm hp)
  have hmean : ∑ Y, (μ Y).toReal * f Y ≤ Real.sqrt (d : ℝ) * α / 4 := by
    have h1 : (d : ℝ) / (4 * (m : ℝ)) ≤ (Real.sqrt (d : ℝ) * α / 4) ^ 2 := by
      rw [div_pow, mul_pow, Real.sq_sqrt hdR.le, div_le_div_iff₀ (by positivity) (by norm_num)]
      have hαm : 4 ≤ α ^ 2 * (m : ℝ) := by
        have := (div_le_iff₀ (sq_pos_of_pos hα)).mp hm1
        linarith
      nlinarith
    have hsq := hmean_sq.trans h1
    have hrhs0 : 0 ≤ Real.sqrt (d : ℝ) * α / 4 := by positivity
    nlinarith [Real.sqrt_nonneg (d : ℝ)]
  let t : ℝ := Real.sqrt (d : ℝ) * α / 4
  have ht0 : 0 ≤ t := by positivity
  have hsub : {Y | Real.sqrt (d : ℝ) * α / 2 < f Y} ⊆
      {Y | (∑ Z, (μ Z).toReal * f Z) + t ≤ f Y} := fun Y hY => by
    simp only [Set.mem_ofPred_eq] at hY ⊢
    dsimp only [t]
    linarith
  have hmc := (hasBoundedDifferences_l2Err_sampleMean hm p).pi_ge_mean_add
    (fun _ : Fin m => bernoulliProduct p hp) ht0
  have hmono : (μ.toOuterMeasure {Y | Real.sqrt (d : ℝ) * α / 2 < f Y}).toReal ≤
      (μ.toOuterMeasure {Y | (∑ Z, (μ Z).toReal * f Z) + t ≤ f Y}).toReal :=
    ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      (MeasureTheory.measure_mono hsub)
  refine (hmono.trans hmc).trans ?_
  have hexp_eq :
      -2 * t ^ 2 / ∑ _i : Fin m, (Real.sqrt (d : ℝ) / (m : ℝ)) ^ 2 = -((m : ℝ) * α ^ 2 / 8) := by
    dsimp only [t]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow,
      mul_pow, Real.sq_sqrt hdR.le]
    field_simp
    ring
  rw [hexp_eq]
  have hlog_le : Real.log (2 / β) ≤ (m : ℝ) * α ^ 2 / 8 := by
    have := (div_le_iff₀ (sq_pos_of_pos hα)).mp hm2
    linarith
  calc
    Real.exp (-((m : ℝ) * α ^ 2 / 8)) ≤ Real.exp (-Real.log (2 / β)) :=
      Real.exp_le_exp.mpr (by linarith)
    _ = β / 2 := by
      rw [Real.exp_neg, Real.exp_log (div_pos two_pos hβ0), inv_div]

/-! ### Fixed-Dimension Non-Private Learner (Lemma 3.6) -/

/-- Indices of samples coming from the first component `{0, 1}^d`. -/
def firstComponentIndices {n d : ℕ} (X : Fin n → Sample d) : Finset (Fin n) :=
  Finset.univ.filter fun i => (X i).isLeft

/-- Non-private parameter estimator averaging all first-component `{0, 1}^d` samples in `X`
(defaulting to `1/2` if none appear). -/
noncomputable def nonPrivEstMean {n d : ℕ} (X : Fin n → Sample d) : Fin d → ℝ :=
  let S := firstComponentIndices X
  if S.card = 0 then fun _ => (1 : ℝ) / 2
  else fun j =>
    (∑ i ∈ S, match X i with | Sum.inl v => if v j then (1 : ℝ) else 0 | Sum.inr _ => 0) /
      (S.card : ℝ)

/-- `nonPrivEstMean X` always lies in `[0, 1]^d`. -/
theorem nonPrivEstMean_inUnitCube {n d : ℕ} (X : Fin n → Sample d) :
    InUnitCube d (nonPrivEstMean X) := by
  intro j
  unfold nonPrivEstMean
  split_ifs with h0
  · norm_num
  · have hc : (0 : ℝ) < ((firstComponentIndices X).card : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
    constructor
    · refine div_nonneg (Finset.sum_nonneg fun i _ => ?_) hc.le
      cases X i with
      | inl v => dsimp only; split_ifs <;> norm_num
      | inr _ => dsimp only; exact le_rfl
    · rw [div_le_one hc]
      calc
        ∑ i ∈ firstComponentIndices X,
            (match X i with | Sum.inl v => if v j then (1 : ℝ) else 0 | Sum.inr _ => 0)
            ≤ ∑ _i ∈ firstComponentIndices X, (1 : ℝ) := by
              refine Finset.sum_le_sum fun i _ => ?_
              cases X i with
              | inl v => dsimp only; split_ifs <;> norm_num
              | inr _ => dsimp only; norm_num
        _ = ((firstComponentIndices X).card : ℝ) := by simp

/-- The fixed-dimension proper non-private learning algorithm `A : (Sample d)^n → H_{w, d}`. -/
noncomputable def nonPrivAlgo {n d : ℕ} (w : ℝ) (hw : w ∈ Set.Icc (0 : ℝ) 1) (hd : 0 < d)
    (X : Fin n → Sample d) : PMF (Sample d) :=
  trapdoorDist w hw hd (nonPrivEstMean X) (nonPrivEstMean_inUnitCube X)

/-- `nonPrivAlgo` always outputs a distribution in `trapdoorClass w hw d hd`. -/
theorem nonPrivAlgo_mem {n d : ℕ} (w : ℝ) (hw : w ∈ Set.Icc (0 : ℝ) 1) (hd : 2 ≤ d)
    (X : Fin n → Sample d) :
    nonPrivAlgo w hw (by omega) X ∈ trapdoorClass w hw d hd :=
  mem_trapdoorClass_iff.mpr ⟨nonPrivEstMean X, nonPrivEstMean_inUnitCube X, rfl⟩

/-- Two-stage decomposition of `D_{w, d, p}^{⊗ n}` into component indicators `z ~ Bern(w)^{⊗ n}`
and conditional draws. -/
private theorem pi_trapdoorDist_eq_bind_indicators {n d : ℕ} (w : ℝ)
    (hw : w ∈ Set.Icc (0 : ℝ) 1) (hd : 0 < d) (p : Fin d → ℝ) (hp : InUnitCube d p) :
    Cslib.Probability.PMF.pi (fun _ : Fin n => trapdoorDist w hw hd p hp) =
      (Cslib.Probability.PMF.pi fun _ : Fin n => bernoulliPMF w hw).bind fun z =>
        Cslib.Probability.PMF.pi fun i =>
          if z i then (bernoulliProduct p hp).map Sum.inl
          else (signedComponentPMF hd p hp).map Sum.inr := by
  simp_rw [trapdoorDist_eq_bind]
  exact Cslib.Probability.PMF.pi_bind
    (p := fun _ : Fin n => bernoulliPMF w hw)
    (kernel := fun (_ : Fin n) (c : Bool) =>
      if c then (bernoulliProduct p hp).map Sum.inl
      else (signedComponentPMF hd p hp).map Sum.inr)

/-- Projecting a conditional sample `X` (given indicator vector `z` with `k` true coordinates) onto
the `k` true coordinates yields `bernoulliProduct p^{⊗ k}` identically. -/
private theorem condDist_map_extract {n d k : ℕ} (hd : 0 < d) (p : Fin d → ℝ) (hp : InUnitCube d p)
    (z : Fin n → Bool) (e : Fin k ≃ {i : Fin n // z i = true}) :
    let condDist : PMF (Fin n → Sample d) := Cslib.Probability.PMF.pi fun i =>
      if z i then (bernoulliProduct p hp).map Sum.inl
      else (signedComponentPMF hd p hp).map Sum.inr
    let proj : (Fin n → Sample d) → (Fin k → Fin d → Bool) := fun X r =>
      match X (e r).1 with | Sum.inl v => v | Sum.inr _ => fun _ => false
    condDist.map proj = Cslib.Probability.PMF.pi fun _ : Fin k => bernoulliProduct p hp := by
  classical
  intro condDist proj
  ext Y
  rw [PMF.map_apply, tsum_fintype]
  let S : Finset (Fin n) := Finset.univ.filter fun i => z i = true
  have hcard : Fintype.card {i : Fin n // z i = true} = k :=
    (Fintype.card_congr e.symm).trans (Fintype.card_fin k)
  let comp (i : Fin n) : PMF (Sample d) :=
    if z i then (bernoulliProduct p hp).map Sum.inl
    else (signedComponentPMF hd p hp).map Sum.inr
  let f (i : Fin n) (s : Sample d) : ℝ≥0∞ :=
    if h : z i = true then
      if s = Sum.inl (Y (e.symm ⟨i, h⟩)) then comp i s else 0
    else comp i s
  have hterm (X : Fin n → Sample d) :
      (if Y = proj X then condDist X else 0) = ∏ i : Fin n, f i (X i) := by
    by_cases hX : ∀ i : Fin n, ∀ h : z i = true, X i = Sum.inl (Y (e.symm ⟨i, h⟩))
    · have hproj : Y = proj X := by
        funext r
        dsimp only [proj]
        rw [hX (e r).1 (e r).2]
        simp
      rw [ite_eq_left hproj]
      dsimp only [condDist, f]
      rw [Cslib.Probability.PMF.pi_apply]
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases hzi : z i = true
      · rw [dite_eq_left hzi, ite_eq_left (hX i hzi)]
      · rw [dite_eq_right hzi]
    · push Not at hX
      rcases hX with ⟨i₀, hi₀, hne⟩
      have hR : ∏ i : Fin n, f i (X i) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [f, hi₀, hne])
      rw [hR]
      by_cases hproj : Y = proj X
      · rw [ite_eq_left hproj]
        dsimp only [condDist]
        rw [Cslib.Probability.PMF.pi_apply]
        have hXi₀ : (if z i₀ then (bernoulliProduct p hp).map Sum.inl
            else (signedComponentPMF hd p hp).map Sum.inr) (X i₀) = 0 := by
          rw [ite_eq_left hi₀]
          cases hXval : X i₀ with
          | inl v =>
            exfalso
            have hv := congr_fun hproj (e.symm ⟨i₀, hi₀⟩)
            dsimp only [proj] at hv
            simp only [Equiv.apply_symm_apply, hXval] at hv
            exact hne (by rw [hXval, hv])
          | inr jb =>
            rw [PMF.map_apply, tsum_eq_zero_iff]
            intro v; simp
        exact Finset.prod_eq_zero (Finset.mem_univ i₀) hXi₀
      · rw [ite_eq_right hproj]
  trans (∑ X : Fin n → Sample d, ∏ i : Fin n, f i (X i))
  · exact Finset.sum_congr rfl fun X _ => by convert hterm X
  rw [← Fintype.prod_sum]
  have hsum_i (i : Fin n) :
      ∑ s : Sample d, f i s =
        if h : z i = true then bernoulliProduct p hp (Y (e.symm ⟨i, h⟩)) else 1 := by
    by_cases hzi : z i = true
    · simp only [f, hzi, ↓reduceDIte]
      rw [Finset.sum_eq_single (Sum.inl (Y (e.symm ⟨i, hzi⟩)))]
      · simp only [↓reduceIte, comp, hzi]
        rw [PMF.map_apply, tsum_eq_single (Y (e.symm ⟨i, hzi⟩))]
        · simp
        · intro v hv; simp [Ne.symm hv]
      · intro s _ hs; simp [hs]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · simp only [f, hzi, Bool.false_eq_true, ↓reduceDIte]
      simpa only [tsum_fintype] using (comp i).tsum_coe
  simp_rw [hsum_i, Cslib.Probability.PMF.pi_apply]
  have hprod_filter :
      ∏ i : Fin n, (if h : z i = true then bernoulliProduct p hp (Y (e.symm ⟨i, h⟩)) else 1) =
        ∏ r : Fin k, bernoulliProduct p hp (Y r) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => z i = true)]
    have hnot :
        ∏ i ∈ Finset.univ.filter (fun i => ¬z i = true),
          (if h : z i = true then bernoulliProduct p hp (Y (e.symm ⟨i, h⟩)) else 1) = 1 :=
      Finset.prod_eq_one fun i hi => by
        have hzi := (Finset.mem_filter.mp hi).2
        simp [hzi]
    rw [hnot, mul_one]
    refine Finset.prod_bij (fun i hi => e.symm ⟨i, (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro i₁ hi₁ i₂ hi₂ heq
      have h1 := e.symm.injective heq
      exact congrArg Subtype.val h1
    · intro r _
      exact ⟨(e r).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (e r).2⟩, by simp⟩
    · intro i hi
      have hzi := (Finset.mem_filter.mp hi).2
      simp [hzi]
  exact hprod_filter

/-- Core quantitative form of Lemma 3.6: for any `d ≥ 2`, `α ∈ (0, 1]`,
`β ∈ (0, 1]`, and `n` large enough that `m = ⌈max(4/α², 8 log(2/β)/α²)⌉` satisfies
`n ≥ max(4 m / α, 8 log(2/β) / α²)`, the algorithm `nonPrivAlgo` succeeds with probability
`≥ 1 - β` (in fact, on the same good event where at least `m ≥ 1` first-component samples appear
and `‖nonPrivEstMean X - p‖₂ ≤ √d * α / 2`). -/
theorem non_priv_ub_core {d n m : ℕ} (hd : 2 ≤ d) (hm : 0 < m)
    {α β : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ0 : 0 < β)
    (hm1 : 4 / α ^ 2 ≤ (m : ℝ)) (hm2 : 8 * Real.log (2 / β) / α ^ 2 ≤ (m : ℝ))
    (hn1 : 4 * (m : ℝ) / α ≤ (n : ℝ)) (hn2 : 8 * Real.log (2 / β) / α ^ 2 ≤ (n : ℝ))
    (p : Fin d → ℝ) (hp : InUnitCube d p) :
    let hw : α / 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    let μX := Cslib.Probability.PMF.pi fun _ : Fin n => trapdoorDist (α / 2) hw (by omega) p hp
    1 - β ≤ (μX.toOuterMeasure {X |
      1 ≤ (firstComponentIndices X).card ∧
      tvDistPMF (nonPrivAlgo (α / 2) hw (by omega) X)
        (trapdoorDist (α / 2) hw (by omega) p hp) ≤ α}).toReal := by
  classical
  intro hw μX
  let E_good : Set (Fin n → Sample d) := {X |
    1 ≤ (firstComponentIndices X).card ∧
    tvDistPMF (nonPrivAlgo (α / 2) hw (by omega) X)
      (trapdoorDist (α / 2) hw (by omega) p hp) ≤ α}
  have hcompl := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl μX E_good
  suffices hfail : (μX.toOuterMeasure E_goodᶜ).toReal ≤ β by linarith
  let E_bad : Set (Fin n → Sample d) := {X |
    (firstComponentIndices X).card < m ∨
    Real.sqrt (d : ℝ) * α / 2 < Real.sqrt (l2DistSq (nonPrivEstMean X) p)}
  have hsub_bad : E_goodᶜ ⊆ E_bad := by
    intro X hX
    by_contra hnot
    simp only [E_bad, Set.mem_ofPred_eq, not_or, not_lt] at hnot
    apply hX
    refine ⟨le_trans hm hnot.1, ?_⟩
    unfold nonPrivAlgo
    rw [tvDistPMF_trapdoorDist]
    have htv1 : tvDistPMF (bernoulliProduct (nonPrivEstMean X) (nonPrivEstMean_inUnitCube X))
        (bernoulliProduct p hp) ≤ 1 := tvDistPMF_le_one _ _
    have hl1 : l1Dist (nonPrivEstMean X) p ≤ (d : ℝ) * α / 2 := by
      calc
        l1Dist (nonPrivEstMean X) p
            ≤ Real.sqrt (d : ℝ) * Real.sqrt (l2DistSq (nonPrivEstMean X) p) :=
              l1Dist_le_sqrt_mul_sqrt_l2DistSq _ _
        _ ≤ Real.sqrt (d : ℝ) * (Real.sqrt (d : ℝ) * α / 2) :=
              mul_le_mul_of_nonneg_left hnot.2 (Real.sqrt_nonneg _)
        _ = (d : ℝ) * α / 2 := by
              rw [← mul_div_assoc, ← mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg d)]
    have h2 : (1 - α / 2) / (d : ℝ) * l1Dist (nonPrivEstMean X) p ≤ α / 2 := by
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
      have h1w : 0 ≤ 1 - α / 2 := by linarith
      calc
        (1 - α / 2) / (d : ℝ) * l1Dist (nonPrivEstMean X) p
            ≤ (1 - α / 2) / (d : ℝ) * ((d : ℝ) * α / 2) :=
              mul_le_mul_of_nonneg_left hl1 (div_nonneg h1w hd_pos.le)
        _ = (1 - α / 2) * (α / 2) := by field_simp
        _ ≤ 1 * (α / 2) := by nlinarith
        _ = α / 2 := one_mul _
    nlinarith
  have hmono_bad : (μX.toOuterMeasure E_goodᶜ).toReal ≤ (μX.toOuterMeasure E_bad).toReal :=
    ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      (MeasureTheory.measure_mono hsub_bad)
  refine hmono_bad.trans ?_
  let μZ := Cslib.Probability.PMF.pi fun _ : Fin n => bernoulliPMF (α / 2) hw
  let condDist (z : Fin n → Bool) : PMF (Fin n → Sample d) := Cslib.Probability.PMF.pi fun i =>
    if z i then (bernoulliProduct p hp).map Sum.inl
    else (signedComponentPMF (by omega) p hp).map Sum.inr
  have hdecomp : μX = μZ.bind condDist :=
    pi_trapdoorDist_eq_bind_indicators (α / 2) hw (by omega) p hp
  rw [hdecomp, PMF.toOuterMeasure_bind_apply, tsum_fintype,
    ENNReal.toReal_sum fun z _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
      (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)]
  simp_rw [ENNReal.toReal_mul]
  let countZ (z : Fin n → Bool) : ℕ := (Finset.univ.filter fun i => z i = true).card
  have hcond_good (z : Fin n → Bool) (hz : m ≤ countZ z) :
      ((condDist z).toOuterMeasure E_bad).toReal ≤ β / 2 := by
    let k := countZ z
    have hk_pos : 0 < k := lt_of_lt_of_le hm hz
    have hcard_eq : Fintype.card {i : Fin n // z i = true} = k := by
      simp [k, countZ, Fintype.card_subtype]
    let e : Fin k ≃ {i : Fin n // z i = true} := (Fintype.equivFinOfCardEq hcard_eq).symm
    let proj : (Fin n → Sample d) → (Fin k → Fin d → Bool) := fun X r =>
      match X (e r).1 with | Sum.inl v => v | Sum.inr _ => fun _ => false
    have hsupp_eq : ∀ X ∈ (condDist z).support,
        firstComponentIndices X = Finset.univ.filter (fun i => z i = true) ∧
        nonPrivEstMean X = sampleMean (proj X) := by
      intro X hX
      rw [Cslib.Probability.PMF.mem_support_pi_iff] at hX
      have hleft (i : Fin n) : (X i).isLeft = true ↔ z i = true := by
        have hXi := hX i
        by_cases hzi : z i = true
        · rw [ite_eq_left hzi, PMF.mem_support_map_iff] at hXi
          rcases hXi with ⟨v, _, hv⟩
          simp [← hv, hzi]
        · rw [ite_eq_right hzi, PMF.mem_support_map_iff] at hXi
          rcases hXi with ⟨jb, _, hjb⟩
          simp [← hjb, hzi]
      have hS : firstComponentIndices X = Finset.univ.filter (fun i => z i = true) := by
        ext i
        simp [firstComponentIndices, hleft i]
      refine ⟨hS, ?_⟩
      funext j
      unfold nonPrivEstMean sampleMean
      rw [hS]
      have hcard_ne : (Finset.univ.filter fun i => z i = true).card ≠ 0 := Nat.ne_of_gt hk_pos
      rw [ite_eq_right hcard_ne]
      change (∑ i ∈ Finset.univ.filter (fun i => z i = true),
          match X i with | Sum.inl v => if v j then (1 : ℝ) else 0 | Sum.inr _ => 0) / (k : ℝ) =
        (∑ r : Fin k, if proj X r j then (1 : ℝ) else 0) / (k : ℝ)
      congr 1
      refine Finset.sum_bij (fun i hi => e.symm ⟨i, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro i₁ hi₁ i₂ hi₂ heq
        exact congrArg Subtype.val (e.symm.injective heq)
      · intro r _
        exact ⟨(e r).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (e r).2⟩, by simp⟩
      · intro i hi
        have hzi := (Finset.mem_filter.mp hi).2
        have hXi := hX i
        rw [ite_eq_left hzi, PMF.mem_support_map_iff] at hXi
        rcases hXi with ⟨v, _, hv⟩
        dsimp only [proj]
        simp only [Equiv.apply_symm_apply, ← hv]
    have hE_eq : (condDist z).toOuterMeasure E_bad =
        (condDist z).toOuterMeasure
          (proj ⁻¹' {Y | Real.sqrt (d : ℝ) * α / 2 < Real.sqrt (l2DistSq (sampleMean Y) p)}) := by
      rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
      refine tsum_congr fun X => ?_
      by_cases h0 : condDist z X = 0
      · simp [Set.indicator, h0]
      · have hX : X ∈ (condDist z).support := (PMF.mem_support_iff _ _).mpr h0
        obtain ⟨hS, hmean⟩ := hsupp_eq X hX
        have hiff : X ∈ E_bad ↔
            X ∈ proj ⁻¹' {Y |
              Real.sqrt (d : ℝ) * α / 2 < Real.sqrt (l2DistSq (sampleMean Y) p)} := by
          simp only [E_bad, Set.mem_preimage, Set.mem_ofPred_eq, hS, hmean]
          have hnotlt : ¬ (Finset.univ.filter fun i => z i = true).card < m := not_lt.mpr hz
          simp [hnotlt]
        by_cases hm_in : X ∈ E_bad
        · rw [Set.indicator_of_mem hm_in, Set.indicator_of_mem (hiff.mp hm_in)]
        · rw [Set.indicator_of_notMem hm_in, Set.indicator_of_notMem (mt hiff.mpr hm_in)]
    rw [hE_eq, ← PMF.toOuterMeasure_map_apply, condDist_map_extract (by omega) p hp z e]
    have hk1 : 4 / α ^ 2 ≤ (k : ℝ) := hm1.trans (Nat.cast_le.mpr hz)
    have hk2 : 8 * Real.log (2 / β) / α ^ 2 ≤ (k : ℝ) := hm2.trans (Nat.cast_le.mpr hz)
    exact bernoulliProduct_sampleMean_l2_prob hk_pos (by omega) hα0 hβ0 hk1 hk2 hp
  have hhoeff : (μZ.toOuterMeasure {z | countZ z < m}).toReal ≤ β / 2 := by
    have hsub_z : {z : Fin n → Bool | countZ z < m} ⊆
        {z | (∑ i : Fin n, if z i then (1 : ℝ) else 0) ≤
          (∑ _i : Fin n, ∑ b : Bool, (bernoulliPMF (α / 2) hw b).toReal *
            (if b then (1 : ℝ) else 0)) - (Fintype.card (Fin n) : ℝ) * (α / 4)} := by
      intro z hz
      simp only [Set.mem_ofPred_eq] at hz ⊢
      have hsum_z : (∑ i : Fin n, if z i then (1 : ℝ) else 0) = (countZ z : ℝ) := by
        simp [countZ, Finset.sum_boole]
      have hmean_z :
          (∑ _i : Fin n, ∑ b : Bool, (bernoulliPMF (α / 2) hw b).toReal *
            (if b then (1 : ℝ) else 0)) = (n : ℝ) * (α / 2) := by
        have h1 : (∑ b : Bool, (bernoulliPMF (α / 2) hw b).toReal *
            (if b then (1 : ℝ) else 0)) = α / 2 := by
          rw [Fintype.sum_bool]
          simp only [↓reduceIte, Bool.false_eq_true, mul_one, mul_zero, add_zero,
            bernoulliPMF_toReal_true]
        simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hsum_z, hmean_z, Fintype.card_fin]
      have hcz : (countZ z : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (le_of_lt hz)
      have h4m : 4 * (m : ℝ) ≤ (n : ℝ) * α := (div_le_iff₀ hα0).mp hn1
      linarith
    have hmono_z : (μZ.toOuterMeasure {z | countZ z < m}).toReal ≤
        (μZ.toOuterMeasure {z | (∑ i : Fin n, if z i then (1 : ℝ) else 0) ≤
          (∑ _i : Fin n, ∑ b : Bool, (bernoulliPMF (α / 2) hw b).toReal *
            (if b then (1 : ℝ) else 0)) - (Fintype.card (Fin n) : ℝ) * (α / 4)}).toReal :=
      ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
        (MeasureTheory.measure_mono hsub_z)
    have hh := Cslib.Probability.PMF.pi_sum_le_mean_sub_card_mul
      (fun _ : Fin n => bernoulliPMF (α / 2) hw)
      (fun _ b => if b then (1 : ℝ) else 0)
      (fun _ b _ => by cases b <;> norm_num) (γ := α / 4) (by linarith)
    refine (hmono_z.trans hh).trans ?_
    rw [Fintype.card_fin]
    have hlog_n : Real.log (2 / β) ≤ (n : ℝ) * α ^ 2 / 8 := by
      have := (div_le_iff₀ (sq_pos_of_pos hα0)).mp hn2
      linarith
    calc
      Real.exp (-2 * (n : ℝ) * (α / 4) ^ 2) = Real.exp (-((n : ℝ) * α ^ 2 / 8)) := by
        congr 1; ring
      _ ≤ Real.exp (-Real.log (2 / β)) := Real.exp_le_exp.mpr (by linarith)
      _ = β / 2 := by rw [Real.exp_neg, Real.exp_log (div_pos two_pos hβ0), inv_div]
  calc
    ∑ z : Fin n → Bool, (μZ z).toReal * ((condDist z).toOuterMeasure E_bad).toReal
        ≤ ∑ z : Fin n → Bool, (μZ z).toReal *
            ((if countZ z < m then (1 : ℝ) else 0) + β / 2) := by
          refine Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          by_cases hz : countZ z < m
          · rw [ite_eq_left hz]
            have hle1 : ((condDist z).toOuterMeasure E_bad).toReal ≤ 1 := by
              rw [← ENNReal.toReal_one]
              exact ENNReal.toReal_mono ENNReal.one_ne_top
                (Cslib.Probability.PMF.toOuterMeasure_le_one _ _)
            linarith
          · rw [ite_eq_right hz, zero_add]
            exact hcond_good z (not_lt.mp hz)
    _ = (μZ.toOuterMeasure {z | countZ z < m}).toReal + β / 2 := by
          simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
            Cslib.Probability.PMF.sum_toReal, one_mul]
          congr 1
          rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
          rfl
    _ ≤ β / 2 + β / 2 := add_le_add hhoeff le_rfl
    _ = β := by ring

/-- Explicit sample-size formula `n(α, β) = ⌈32 * (1 + log(2 / β)) / α³⌉ + 4 / α` satisfying
`n = O(log(2/β) / α³)` (and `O(log(1/β) / α³)` for `β ≤ 1/2`), independent of `d`. -/
noncomputable def nonPrivSampleCount (α β : ℝ) : ℕ :=
  let m : ℕ := Nat.ceil (8 * (1 + Real.log (2 / β)) / α ^ 2)
  Nat.ceil (4 * (m : ℝ) / α)

/-- Lemma 3.6: for every `d ≥ 2`, `α ∈ (0, 1]`, `β ∈ (0, 1]`, with
`n = nonPrivSampleCount α β ≤ 64 * (1 + log(2 / β)) / α³`, there exists a proper deterministic
algorithm `A : (Sample d)^n → H_{α/2, d}` achieving TV error `≤ α` with probability `≥ 1 - β` for
every `p ∈ [0, 1]^d`. -/
theorem non_priv_ub {d : ℕ} (hd : 2 ≤ d) {α β : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    let hw : α / 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    let n := nonPrivSampleCount α β
    (n : ℝ) ≤ 64 * (1 + Real.log (2 / β)) / α ^ 3 ∧
      ∀ (p : Fin d → ℝ) (hp : InUnitCube d p),
        1 - β ≤
          ((Cslib.Probability.PMF.pi fun _ : Fin n =>
            trapdoorDist (α / 2) hw (by omega) p hp).toOuterMeasure
            {X | tvDistPMF (nonPrivAlgo (α / 2) hw (by omega) X)
              (trapdoorDist (α / 2) hw (by omega) p hp) ≤ α}).toReal := by
  intro hw n
  have hlog_pos : 0 < Real.log (2 / β) := Real.log_pos (by
    rw [one_lt_div hβ0]; linarith)
  set m : ℕ := Nat.ceil (8 * (1 + Real.log (2 / β)) / α ^ 2)
  have hm_ge : 8 * (1 + Real.log (2 / β)) / α ^ 2 ≤ (m : ℝ) := Nat.le_ceil _
  have hm1 : 4 / α ^ 2 ≤ (m : ℝ) := by
    refine le_trans ?_ hm_ge
    rw [div_le_div_iff_of_pos_right (sq_pos_of_pos hα0)]
    linarith
  have hm2 : 8 * Real.log (2 / β) / α ^ 2 ≤ (m : ℝ) := by
    refine le_trans ?_ hm_ge
    rw [div_le_div_iff_of_pos_right (sq_pos_of_pos hα0)]
    linarith
  have hm_pos : 0 < m := by
    have hpos : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le (by positivity) hm1
    exact Nat.cast_pos.mp hpos
  have hn1 : 4 * (m : ℝ) / α ≤ (n : ℝ) := Nat.le_ceil _
  have hn2 : 8 * Real.log (2 / β) / α ^ 2 ≤ (n : ℝ) := by
    calc
      8 * Real.log (2 / β) / α ^ 2 ≤ (m : ℝ) := hm2
      _ ≤ 4 * (m : ℝ) / α := by
        rw [le_div_iff₀ hα0]
        nlinarith [Nat.cast_nonneg (α := ℝ) m]
      _ ≤ (n : ℝ) := hn1
  have hn_ub : (n : ℝ) ≤ 64 * (1 + Real.log (2 / β)) / α ^ 3 := by
    have hm_lt : (m : ℝ) < 8 * (1 + Real.log (2 / β)) / α ^ 2 + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hn_lt : (n : ℝ) < 4 * (m : ℝ) / α + 1 := Nat.ceil_lt_add_one (by positivity)
    have hα3 : 0 < α ^ 3 := pow_pos hα0 3
    have h1_le_α2 : 1 ≤ 1 / α ^ 2 := (one_le_div (sq_pos_of_pos hα0)).mpr (by nlinarith)
    have h1_le_α3 : 1 ≤ 1 / α ^ 3 := (one_le_div hα3).mpr (by
      calc α ^ 3 ≤ 1 ^ 3 := pow_le_pow_left₀ hα0.le hα1 3
        _ = 1 := one_pow 3)
    have hm_bound : (m : ℝ) ≤ 9 * (1 + Real.log (2 / β)) / α ^ 2 := by
      have hadd : (1 : ℝ) ≤ (1 + Real.log (2 / β)) / α ^ 2 := by
        rw [one_le_div (sq_pos_of_pos hα0)]
        nlinarith
      calc
        (m : ℝ) ≤ 8 * (1 + Real.log (2 / β)) / α ^ 2 + 1 := hm_lt.le
        _ ≤ 8 * (1 + Real.log (2 / β)) / α ^ 2 + (1 + Real.log (2 / β)) / α ^ 2 := by linarith
        _ = 9 * (1 + Real.log (2 / β)) / α ^ 2 := by ring
    have h4m : 4 * (m : ℝ) / α ≤ 36 * (1 + Real.log (2 / β)) / α ^ 3 := by
      have hrew : 4 * (9 * (1 + Real.log (2 / β)) / α ^ 2) / α =
          36 * (1 + Real.log (2 / β)) / α ^ 3 := by field_simp; ring
      rw [← hrew]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm_bound (by norm_num)) hα0.le
    have h1_bound : (1 : ℝ) ≤ (1 + Real.log (2 / β)) / α ^ 3 := by
      rw [one_le_div hα3]
      have : α ^ 3 ≤ 1 := by
        calc α ^ 3 ≤ 1 ^ 3 := pow_le_pow_left₀ hα0.le hα1 3
          _ = 1 := one_pow 3
      linarith
    have hpos3 : 0 ≤ (1 + Real.log (2 / β)) / α ^ 3 := by positivity
    calc
      (n : ℝ) ≤ 4 * (m : ℝ) / α + 1 := hn_lt.le
      _ ≤ 36 * (1 + Real.log (2 / β)) / α ^ 3 + (1 + Real.log (2 / β)) / α ^ 3 := by linarith
      _ = 37 * ((1 + Real.log (2 / β)) / α ^ 3) := by ring
      _ ≤ 64 * ((1 + Real.log (2 / β)) / α ^ 3) := by linarith
      _ = 64 * (1 + Real.log (2 / β)) / α ^ 3 := by ring
  refine ⟨hn_ub, fun p hp => ?_⟩
  have hcore := non_priv_ub_core hd hm_pos hα0 hα1 hβ0 hm1 hm2 hn1 hn2 p hp
  refine hcore.trans (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
    (MeasureTheory.measure_mono fun X hX => hX.2))

/-! ### Dimension-Oblivious Universal Non-Private Learner on `AmbientSample` -/

/-- Helper checking whether an `AmbientSample` is a first-component binary vector. -/
private def isAmbientBits : AmbientSample → Bool
  | AmbientSample.bits _ _ _ => true
  | AmbientSample.signed _ _ => false

/-- Dimension-oblivious non-private learner on `AmbientSample`: locates the first binary-vector
sample to identify `d ≥ 2`, averages all length-`d` binary-vector samples to obtain `p̂ ∈ [0, 1]^d`,
and outputs `D_{w, d, p̂} ∈ H_w` (defaulting to `D_{w, 2, (1/2, 1/2)}` if none appear). -/
noncomputable def nonPrivUniversalAlgo {n : ℕ} (w : ℝ) (hw : w ∈ Set.Icc (0 : ℝ) 1)
    (X : Fin n → AmbientSample) : PMF AmbientSample :=
  match (List.finRange n).find? (fun i => isAmbientBits (X i)) with
  | none =>
      trapdoorDistAmbient w hw 2 le_rfl (fun _ => (1 : ℝ) / 2) fun _ => by norm_num
  | some i₀ =>
      match X i₀ with
      | AmbientSample.signed _ _ =>
          trapdoorDistAmbient w hw 2 le_rfl (fun _ => (1 : ℝ) / 2) fun _ => by norm_num
      | AmbientSample.bits d hd _ =>
          let S : Finset (Fin n) := Finset.univ.filter fun i =>
            (match X i with
            | AmbientSample.bits d' _ _ => decide (d' = d)
            | AmbientSample.signed _ _ => false) = true
          let pHat : Fin d → ℝ := fun j =>
            (∑ i ∈ S,
              match X i with
              | AmbientSample.bits d' _ v =>
                  if h : d' = d then (if v (j.cast h.symm) then (1 : ℝ) else 0) else 0
              | AmbientSample.signed _ _ => 0) / (S.card : ℝ)
          have hpHat : InUnitCube d pHat := by
            intro j
            dsimp only [pHat]
            rcases Nat.eq_zero_or_pos S.card with h0 | hpos
            · simp [h0]
            · have hc : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hpos
              constructor
              · refine div_nonneg (Finset.sum_nonneg fun i _ => ?_) hc.le
                cases X i with
                | bits d' _ v => dsimp only; split_ifs <;> norm_num
                | signed _ _ => dsimp only; exact le_rfl
              · rw [div_le_one hc]
                calc
                  ∑ i ∈ S, (match X i with
                    | AmbientSample.bits d' _ v =>
                        if h : d' = d then (if v (j.cast h.symm) then (1 : ℝ) else 0) else 0
                    | AmbientSample.signed _ _ => 0)
                      ≤ ∑ _i ∈ S, (1 : ℝ) := by
                        refine Finset.sum_le_sum fun i _ => ?_
                        cases X i with
                        | bits d' _ v => dsimp only; split_ifs <;> norm_num
                        | signed _ _ => dsimp only; norm_num
                  _ = (S.card : ℝ) := by simp
          trapdoorDistAmbient w hw d hd pHat hpHat

/-- `nonPrivUniversalAlgo` always outputs a distribution in the union class `H_w`. -/
theorem nonPrivUniversalAlgo_mem {n : ℕ} (w : ℝ) (hw : w ∈ Set.Icc (0 : ℝ) 1)
    (X : Fin n → AmbientSample) :
    nonPrivUniversalAlgo w hw X ∈ trapdoorClassUnion w hw := by
  unfold nonPrivUniversalAlgo
  cases hfind : (List.finRange n).find? (fun i => isAmbientBits (X i)) with
  | none =>
      dsimp only
      exact mem_trapdoorClassUnion_iff.mpr ⟨2, le_rfl, _, _, rfl⟩
  | some i₀ =>
      dsimp only
      cases hXi₀ : X i₀ with
      | signed _ _ =>
          dsimp only
          exact mem_trapdoorClassUnion_iff.mpr ⟨2, le_rfl, _, _, rfl⟩
      | bits d hd _ =>
          dsimp only
          exact mem_trapdoorClassUnion_iff.mpr ⟨d, hd, _, _, rfl⟩

/-- On any embedded `d`-dimensional dataset containing at least one first-component sample,
`nonPrivUniversalAlgo` agrees identically with `(nonPrivAlgo ...).map (embedSample d hd)`. -/
theorem nonPrivUniversalAlgo_embed_eq {n d : ℕ} (w : ℝ) (hw : w ∈ Set.Icc (0 : ℝ) 1)
    (hd : 2 ≤ d) (X : Fin n → Sample d) (h1 : 1 ≤ (firstComponentIndices X).card) :
    nonPrivUniversalAlgo w hw (fun i => embedSample d hd (X i)) =
      (nonPrivAlgo w hw (by omega) X).map (embedSample d hd) := by
  have hex : ∃ i ∈ List.finRange n, isAmbientBits (embedSample d hd (X i)) = true := by
    obtain ⟨i, hi⟩ := Finset.card_pos.mp h1
    refine ⟨i, List.mem_finRange i, ?_⟩
    simp only [firstComponentIndices, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    cases hXi : X i with
    | inl v => simp [embedSample_inl, isAmbientBits]
    | inr jb => simp [hXi] at hi
  cases hfind : (List.finRange n).find? (fun i => isAmbientBits (embedSample d hd (X i))) with
  | none =>
    exfalso
    rcases hex with ⟨i, hi, hbi⟩
    have hnone := List.find?_eq_none.mp hfind i hi
    exact hnone hbi
  | some i₀ =>
    have hbit : isAmbientBits (embedSample d hd (X i₀)) = true :=
      List.find?_some (p := fun i => isAmbientBits (embedSample d hd (X i))) hfind
    cases hXi₀ : X i₀ with
    | inr jb =>
      rcases jb with ⟨j, b⟩
      cases b <;> simp [hXi₀, embedSample_inr_true, embedSample_inr_false, isAmbientBits] at hbit
    | inl v₀ =>
      unfold nonPrivUniversalAlgo nonPrivAlgo
      rw [hfind]
      simp only [hXi₀, embedSample_inl]
      rw [← trapdoorDistAmbient_eq_map]
      congr 1
      funext j
      have hS :
          (Finset.univ.filter fun i : Fin n =>
            (match embedSample d hd (X i) with
            | AmbientSample.bits d' _ _ => decide (d' = d)
            | AmbientSample.signed _ _ => false) = true) =
          firstComponentIndices X := by
        ext i
        simp only [firstComponentIndices, Finset.mem_filter, Finset.mem_univ, true_and]
        cases X i with
        | inl v => simp [embedSample_inl]
        | inr jb =>
          rcases jb with ⟨k, b⟩
          cases b <;> simp [embedSample_inr_true, embedSample_inr_false]
      have hcard_ne : (firstComponentIndices X).card ≠ 0 := by omega
      unfold nonPrivEstMean
      rw [hS, ite_eq_right hcard_ne]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      cases X i with
      | inl v => simp [embedSample_inl]
      | inr jb =>
        rcases jb with ⟨k, b⟩
        cases b <;> simp [embedSample_inr_true, embedSample_inr_false]

/-- Universal (dimension-oblivious) non-private upper bound over `H_{α/2} = ⋃_{d ≥ 2} H_{α/2, d}`:
using `n = nonPrivSampleCount α β = O(log(2/β) / α³)` samples (independent of `d`),
`nonPrivUniversalAlgo` learns every `D ∈ H_{α/2}` to TV error `≤ α` with probability `≥ 1 - β`. -/
theorem non_priv_universal_ub {α β : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    let hw : α / 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    let n := nonPrivSampleCount α β
    (n : ℝ) ≤ 64 * (1 + Real.log (2 / β)) / α ^ 3 ∧
      ∀ (d : ℕ) (hd : 2 ≤ d) (p : Fin d → ℝ) (hp : InUnitCube d p),
        1 - β ≤
          ((Cslib.Probability.PMF.pi fun _ : Fin n =>
            trapdoorDist (α / 2) hw (by omega) p hp).toOuterMeasure
            {X | tvDistPMF (nonPrivUniversalAlgo (α / 2) hw (fun i => embedSample d hd (X i)))
              (trapdoorDistAmbient (α / 2) hw d hd p hp) ≤ α}).toReal := by
  intro hw n
  refine ⟨(non_priv_ub (d := 2) le_rfl hα0 hα1 hβ0 hβ1).1, fun d hd p hp => ?_⟩
  have hlog_pos : 0 < Real.log (2 / β) := Real.log_pos (by rw [one_lt_div hβ0]; linarith)
  set m : ℕ := Nat.ceil (8 * (1 + Real.log (2 / β)) / α ^ 2)
  have hm_ge : 8 * (1 + Real.log (2 / β)) / α ^ 2 ≤ (m : ℝ) := Nat.le_ceil _
  have hm1 : 4 / α ^ 2 ≤ (m : ℝ) :=
    (div_le_div_of_nonneg_right (by linarith) (sq_nonneg α)).trans hm_ge
  have hm2 : 8 * Real.log (2 / β) / α ^ 2 ≤ (m : ℝ) :=
    (div_le_div_of_nonneg_right (by linarith) (sq_nonneg α)).trans hm_ge
  have hm_pos : 0 < m := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hm1)
  have hn1 : 4 * (m : ℝ) / α ≤ (n : ℝ) := Nat.le_ceil _
  have hn2 : 8 * Real.log (2 / β) / α ^ 2 ≤ (n : ℝ) := by
    calc
      8 * Real.log (2 / β) / α ^ 2 ≤ (m : ℝ) := hm2
      _ ≤ 4 * (m : ℝ) / α := by rw [le_div_iff₀ hα0]; nlinarith [Nat.cast_nonneg (α := ℝ) m]
      _ ≤ (n : ℝ) := hn1
  have hcore := non_priv_ub_core hd hm_pos hα0 hα1 hβ0 hm1 hm2 hn1 hn2 p hp
  refine hcore.trans (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
    (MeasureTheory.measure_mono fun X hX => ?_))
  simp only [Set.mem_ofPred_eq] at hX ⊢
  rw [nonPrivUniversalAlgo_embed_eq (α / 2) hw hd X hX.1, trapdoorDistAmbient_eq_map,
    tvDistPMF_map_injective _ _ (embedSample_injective d hd)]
  exact hX.2

end Papers.arxiv_2402_00267
