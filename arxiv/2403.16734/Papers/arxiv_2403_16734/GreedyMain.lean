module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haishan Ye, Dachao Lin, Xiangyu Chang,
   Zhihua Zhang, "Anderson Acceleration Without Restart: A Novel Method with $n$-Step Super
   Quadratic Convergence Rate", arXiv:2403.16734v1, https://arxiv.org/abs/2403.16734.
   Copyright (c) 2024 Haishan Ye, Dachao Lin, Xiangyu Chang, Zhihua Zhang, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (CC BY 4.0 Section 5, https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_16734.NonlinearTail

/-!
# Main Convergence Theorem for Greedy `AAA` (`arXiv:2403.16734v1`, Theorem 4.12 Part 1)

Formalization of `Theorem 4.12` Part 1 (`\label{thm:main}`, `\label{eq:main1}`, `\label{eq:rho}`,
`\label{eq:main2}`), the $n$-step super quadratic convergence rate (`Definition 2.1`
`\label{def:qq}`, `Remark 4.13`), and a joint non-degenerate nonlinear system witness for Ye, Lin,
Chang, and Zhang (`arXiv:2403.16734v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2403_16734.greedy_n_step_super_quadratic_repeat`: `Theorem 4.12` Part 1a
  (`\label{eq:main1}`), $n$-step super quadratic bound when a coordinate direction repeats within
  `n` steps.
* `Papers.arxiv_2403_16734.greedy_n_step_super_quadratic_distinct`: `Theorem 4.12` Part 1b
  (`\label{eq:main2}`), $n$-step super quadratic bound when all `n` directions are distinct.
* `Papers.arxiv_2403_16734.greedy_n_step_super_quadratic_bound`: unified $n$-step super
  quadratic inequality across both cases.
* `Papers.arxiv_2403_16734.greedy_isNStepSuperQuadratic`: `IsNStepSuperQuadratic` convergence
  (`\label{def:qq}`, `Remark 4.13`) for greedy `AAA` under the paper's initialization bounds.
* `Papers.«arxiv-2403.16734».exists_nontrivial_greedy_aaa_witness`: joint satisfiability witness
  on a non-degenerate nonlinear equation in `ℝ²`.

## Source correspondence

* `main.tex`:
  * `\label{thm:main}`, `\label{eq:main1}`, `\label{eq:rho}`:
    `greedy_n_step_super_quadratic_repeat`.
  * `\label{thm:main}`, `\label{eq:main2}`, `\label{eq:rho}`:
    `greedy_n_step_super_quadratic_distinct`, `greedy_n_step_super_quadratic_bound`.
  * `\label{def:qq}`, `Remark 4.10` (`main.tex:1190`--`1203`): `greedy_isNStepSuperQuadratic`.
-/

public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Topology
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2403_16734

section GreedyMain

variable {n : ℕ}

private lemma one_le_cast_of_nonempty'' [Nonempty (Fin n)] : (1 : ℝ) ≤ n := by
  have h := Fintype.card_pos (α := Fin n); rw [Fintype.card_fin] at h; exact Nat.one_le_cast.mpr h

private lemma invJacNorm_nonneg (A : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ invJacNorm A := by
  rw [invJacNorm_def]; exact opNorm_nonneg _

private lemma jacErrNorm_nonneg (B J : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ jacErrNorm B J := by
  rw [jacErrNorm_def]; exact frobeniusNorm_nonneg _

private lemma errRadius_nonneg (x y : EuclideanSpace ℝ (Fin n)) : 0 ≤ errRadius x y := by
  rw [errRadius_def]; exact norm_nonneg _

private lemma one_sub_inv_4n_nonneg [Nonempty (Fin n)] : 0 ≤ 1 - 1 / (4 * (n : ℝ)) := by
  have hn_ge_one : (1 : ℝ) ≤ n := one_le_cast_of_nonempty''
  have : 1 / (4 * (n : ℝ)) ≤ 1 / 4 :=
    div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
  linarith

private lemma greedy_radius_halving [Nonempty (Fin n)]
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {J : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} {M : ℝ}
    (hF : HasDifferentiableJacobian F J) (hLip : HasJacobianLipschitzAt J xStar M)
    (hRoot : IsNondegenerateRoot F J xStar)
    (x₀ : EuclideanSpace ℝ (Fin n)) (B₀ : Matrix (Fin n) (Fin n) ℝ)
    (hInit : invJacNorm (J xStar) *
      (jacErrNorm B₀ (J xStar) + 4 * M * errRadius x₀ xStar) ≤ 1 / 3) (t : ℕ) :
    let iter := greedyAAAIter F J x₀ B₀
    let r := fun m ↦ errRadius (iter m).1 xStar
    let σ := fun m ↦ jacErrNorm (iter m).2 (J xStar)
    r (t + 1) ≤ r t / 2 ∧ invJacNorm (J xStar) * (σ t + M * r t) ≤ 1 / 3 := by
  intro iter r σ
  set ω_g : ℕ → EuclideanSpace ℝ (Fin n) := fun m ↦ greedyDirection (iter m).2 (J (iter m).1)
  have h := radius_halving_of_init hF hLip hRoot x₀ B₀ ω_g hInit t
  have heq : ∀ m, randomAAAIter F J x₀ B₀ ω_g m = iter m :=
    fun m ↦ (greedyAAAIter_eq_randomAAAIter F J x₀ B₀ m).symm
  dsimp only at h; rw [heq (t + 1), heq t] at h; exact ⟨h.1, h.2.2⟩

private lemma greedy_radius_le_of_le [Nonempty (Fin n)]
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {J : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} {M : ℝ}
    (hF : HasDifferentiableJacobian F J) (hLip : HasJacobianLipschitzAt J xStar M)
    (hRoot : IsNondegenerateRoot F J xStar)
    (x₀ : EuclideanSpace ℝ (Fin n)) (B₀ : Matrix (Fin n) (Fin n) ℝ)
    (hInit : invJacNorm (J xStar) *
      (jacErrNorm B₀ (J xStar) + 4 * M * errRadius x₀ xStar) ≤ 1 / 3)
    {a b : ℕ} (hab : a ≤ b) :
    errRadius (greedyAAAIter F J x₀ B₀ b).1 xStar ≤
      (1 / 2 : ℝ) ^ (b - a) * errRadius (greedyAAAIter F J x₀ B₀ a).1 xStar := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ m ham ih =>
    have hhalf := (greedy_radius_halving hF hLip hRoot x₀ B₀ hInit m).1
    dsimp only at hhalf
    rw [Nat.succ_sub ham, pow_succ]
    calc errRadius (greedyAAAIter F J x₀ B₀ (m + 1)).1 xStar
        ≤ errRadius (greedyAAAIter F J x₀ B₀ m).1 xStar / 2 := hhalf
      _ ≤ ((1 / 2 : ℝ) ^ (m - a) * errRadius (greedyAAAIter F J x₀ B₀ a).1 xStar) / 2 :=
            div_le_div_of_nonneg_right ih zero_le_two
      _ = (1 / 2 : ℝ) ^ (m - a) * (1 / 2 : ℝ) *
            errRadius (greedyAAAIter F J x₀ B₀ a).1 xStar := by ring

private lemma greedy_radius_antitone [Nonempty (Fin n)]
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {J : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} {M : ℝ}
    (hF : HasDifferentiableJacobian F J) (hLip : HasJacobianLipschitzAt J xStar M)
    (hRoot : IsNondegenerateRoot F J xStar)
    (x₀ : EuclideanSpace ℝ (Fin n)) (B₀ : Matrix (Fin n) (Fin n) ℝ)
    (hInit : invJacNorm (J xStar) *
      (jacErrNorm B₀ (J xStar) + 4 * M * errRadius x₀ xStar) ≤ 1 / 3)
    {a b : ℕ} (hab : a ≤ b) :
    errRadius (greedyAAAIter F J x₀ B₀ b).1 xStar ≤
      errRadius (greedyAAAIter F J x₀ B₀ a).1 xStar :=
  (greedy_radius_le_of_le hF hLip hRoot x₀ B₀ hInit hab).trans
    ((mul_le_mul_of_nonneg_right (pow_le_one₀ (by norm_num) (by norm_num))
      (errRadius_nonneg _ _)).trans_eq (one_mul _))

private lemma greedy_step_three_halves [Nonempty (Fin n)]
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {J : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} {M : ℝ}
    (hF : HasDifferentiableJacobian F J) (hLip : HasJacobianLipschitzAt J xStar M)
    (hRoot : IsNondegenerateRoot F J xStar)
    (x₀ : EuclideanSpace ℝ (Fin n)) (B₀ : Matrix (Fin n) (Fin n) ℝ)
    (hInit : invJacNorm (J xStar) *
      (jacErrNorm B₀ (J xStar) + 4 * M * errRadius x₀ xStar) ≤ 1 / 3) (m : ℕ) :
    let iter := greedyAAAIter F J x₀ B₀
    let r := fun t ↦ errRadius (iter t).1 xStar
    let c := invJacNorm (J xStar)
    r (m + 1) ≤
      (3 / 2 : ℝ) * c * (jacErrNorm (iter m).2 (J xStar) + (3 / 2 : ℝ) * M * r m) * r m := by
  intro iter r c
  have hc : 0 ≤ c := invJacNorm_nonneg _
  have hM : 0 ≤ M := ((hasJacobianLipschitzAt_iff J xStar M).mp hLip).1
  have hr_nn : 0 ≤ r m := errRadius_nonneg _ _
  have hσ_nn : 0 ≤ jacErrNorm (iter m).2 (J xStar) := jacErrNorm_nonneg _ _
  have hhalf := (greedy_radius_halving hF hLip hRoot x₀ B₀ hInit m).2
  have hstep := (one_step_radius_bound hF hLip hRoot (iter m).1 (iter m).2
    (lt_of_le_of_lt hhalf (by norm_num))).2
  have hdenom_ge : 2 / 3 ≤ 1 - c * (jacErrNorm (iter m).2 (J xStar) + M * r m) := by linarith
  have hnum_nn : 0 ≤ 3 * c * M * r m / 2 + c * jacErrNorm (iter m).2 (J xStar) := by positivity
  have hdiv := div_le_div_of_nonneg_left hnum_nn (by norm_num : (0 : ℝ) < 2 / 3) hdenom_ge
  have hmul := mul_le_mul_of_nonneg_right hdiv hr_nn
  dsimp only [r, iter, c] at hmul ⊢
  rw [greedyAAAIter_succ, greedyAAAStep_def]
  have halg : ((3 * invJacNorm (J xStar) * M * errRadius (greedyAAAIter F J x₀ B₀ m).1 xStar /
      2 + invJacNorm (J xStar) * jacErrNorm (greedyAAAIter F J x₀ B₀ m).2 (J xStar)) /
      (2 / 3)) * errRadius (greedyAAAIter F J x₀ B₀ m).1 xStar =
      (3 / 2 : ℝ) * invJacNorm (J xStar) *
        (jacErrNorm (greedyAAAIter F J x₀ B₀ m).2 (J xStar) +
          (3 / 2 : ℝ) * M * errRadius (greedyAAAIter F J x₀ B₀ m).1 xStar) *
        errRadius (greedyAAAIter F J x₀ B₀ m).1 xStar := by ring
  linarith [hstep, hmul, halg]

private lemma greedyRateFactor_nonneg [Nonempty (Fin n)]
    {c M σ₀ r₀ : ℝ} (hc : 0 ≤ c) (hM : 0 ≤ M) (hσ₀ : 0 ≤ σ₀) (hr₀ : 0 ≤ r₀) (t : ℕ) :
    0 ≤ greedyRateFactor n c M σ₀ r₀ t := by
  rw [greedyRateFactor_def]
  have hbase : 0 ≤ 1 - 1 / (4 * (n : ℝ)) := one_sub_inv_4n_nonneg
  positivity

private lemma greedyRateFactor_le_half [Nonempty (Fin n)]
    {c M σ₀ r₀ : ℝ} (hc : 0 ≤ c) (hM : 0 ≤ M) (hσ₀ : 0 ≤ σ₀) (hr₀ : 0 ≤ r₀)
    (hInit : c * (σ₀ + 4 * M * r₀) ≤ 1 / 3) (t : ℕ) :
    greedyRateFactor n c M σ₀ r₀ t ≤ 1 / 2 := by
  rw [greedyRateFactor_def]
  have hn_ge_one : (1 : ℝ) ≤ n := one_le_cast_of_nonempty''
  have hbase_nn : 0 ≤ 1 - 1 / (4 * (n : ℝ)) := one_sub_inv_4n_nonneg
  have hpow_le : (1 - 1 / (4 * (n : ℝ))) ^ t ≤ 1 :=
    pow_le_one₀ hbase_nn (by linarith [show (0 : ℝ) < 1 / (4 * (n : ℝ)) by positivity])
  have hcS : c * (σ₀ + 3 * M * r₀) ≤ 1 / 3 := by
    have hle : σ₀ + 3 * M * r₀ ≤ σ₀ + 4 * M * r₀ := by linarith [mul_nonneg hM hr₀]
    exact (mul_le_mul_of_nonneg_left hle hc).trans hInit
  calc (3 / 2 : ℝ) * (1 - 1 / (4 * (n : ℝ))) ^ t * c * (σ₀ + 3 * M * r₀)
      = (3 / 2 : ℝ) * (1 - 1 / (4 * (n : ℝ))) ^ t * (c * (σ₀ + 3 * M * r₀)) := by ring
    _ ≤ (3 / 2 : ℝ) * 1 * (1 / 3) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpow_le (by norm_num)) hcS
            (mul_nonneg hc (by positivity)) (by norm_num)
    _ = 1 / 2 := by ring

private lemma greedyRateFactor_antitone [Nonempty (Fin n)]
    {c M σ₀ r₀ : ℝ} (hc : 0 ≤ c) (hM : 0 ≤ M) (hσ₀ : 0 ≤ σ₀) (hr₀ : 0 ≤ r₀) :
    Antitone (greedyRateFactor n c M σ₀ r₀) := by
  intro a b hab
  rw [greedyRateFactor_def, greedyRateFactor_def]
  have hn_ge_one : (1 : ℝ) ≤ n := one_le_cast_of_nonempty''
  have hbase_nn : 0 ≤ 1 - 1 / (4 * (n : ℝ)) := one_sub_inv_4n_nonneg
  have hbase_le : 1 - 1 / (4 * (n : ℝ)) ≤ 1 := by
    linarith [show (0 : ℝ) < 1 / (4 * (n : ℝ)) by positivity]
  have hpow : (1 - 1 / (4 * (n : ℝ))) ^ b ≤ (1 - 1 / (4 * (n : ℝ))) ^ a :=
    pow_le_pow_of_le_one hbase_nn hbase_le hab
  have hfac_nn : 0 ≤ (3 / 2 : ℝ) * c * (σ₀ + 3 * M * r₀) := by positivity
  calc (3 / 2 : ℝ) * (1 - 1 / (4 * (n : ℝ))) ^ b * c * (σ₀ + 3 * M * r₀)
      = ((3 / 2 : ℝ) * c * (σ₀ + 3 * M * r₀)) * (1 - 1 / (4 * (n : ℝ))) ^ b := by ring
    _ ≤ ((3 / 2 : ℝ) * c * (σ₀ + 3 * M * r₀)) * (1 - 1 / (4 * (n : ℝ))) ^ a :=
          mul_le_mul_of_nonneg_left hpow hfac_nn
    _ = (3 / 2 : ℝ) * (1 - 1 / (4 * (n : ℝ))) ^ a * c * (σ₀ + 3 * M * r₀) := by ring

private lemma greedy_radius_prod_bound [Nonempty (Fin n)]
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {J : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} {M : ℝ}
    (hF : HasDifferentiableJacobian F J) (hLip : HasJacobianLipschitzAt J xStar M)
    (hRoot : IsNondegenerateRoot F J xStar)
    (x₀ : EuclideanSpace ℝ (Fin n)) (B₀ : Matrix (Fin n) (Fin n) ℝ)
    (hSmall : (n : ℝ) * invJacNorm (J xStar) * M * errRadius x₀ xStar ≤ 1 / 24)
    (hInit : invJacNorm (J xStar) *
      (jacErrNorm B₀ (J xStar) + 4 * M * errRadius x₀ xStar) ≤ 1 / 3)
    {a b : ℕ} (hab : a ≤ b) :
    let iter := greedyAAAIter F J x₀ B₀
    let r := fun t ↦ errRadius (iter t).1 xStar
    let ρ := greedyRateFactor n (invJacNorm (J xStar)) M
      (jacErrNorm B₀ (J xStar)) (errRadius x₀ xStar)
    r b ≤ (∏ t ∈ Finset.Ico a b, ρ t) * r a := by
  intro iter r ρ
  have hc := invJacNorm_nonneg (J xStar)
  have hM : 0 ≤ M := ((hasJacobianLipschitzAt_iff J xStar M).mp hLip).1
  have hσ₀ := jacErrNorm_nonneg B₀ (J xStar)
  have hr₀ := errRadius_nonneg x₀ xStar
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ m ham ih =>
    have hstep := greedy_radius_contraction hF hLip hRoot x₀ B₀ hSmall hInit m
    dsimp only at hstep
    rw [Finset.prod_Ico_succ_top ham]
    have hρ_nn : 0 ≤ ρ m := greedyRateFactor_nonneg hc hM hσ₀ hr₀ m
    calc r (m + 1) ≤ ρ m * r m := hstep
      _ ≤ ρ m * ((∏ t ∈ Finset.Ico a m, ρ t) * r a) := mul_le_mul_of_nonneg_left ih hρ_nn
      _ = ((∏ t ∈ Finset.Ico a m, ρ t) * ρ m) * r a := by ring

private lemma greedy_setup_nonneg {J : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} {M : ℝ} (hLip : HasJacobianLipschitzAt J xStar M)
    (x₀ : EuclideanSpace ℝ (Fin n)) (B₀ : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ invJacNorm (J xStar) ∧ 0 ≤ M ∧
      0 ≤ jacErrNorm B₀ (J xStar) ∧ 0 ≤ errRadius x₀ xStar :=
  ⟨invJacNorm_nonneg _, ((hasJacobianLipschitzAt_iff J xStar M).mp hLip).1,
    jacErrNorm_nonneg _ _, errRadius_nonneg _ _⟩

private lemma geom_sum_half_Icc {a b : ℕ} (hab : a ≤ b) :
    ∑ t ∈ Finset.Icc a b, (1 / 2 : ℝ) ^ (t - a) = 2 - (1 / 2 : ℝ) ^ (b - a) := by
  have hrew : ∑ t ∈ Finset.Icc a b, (1 / 2 : ℝ) ^ (t - a) =
      ∑ u ∈ Finset.range (b - a + 1), (1 / 2 : ℝ) ^ u := by
    refine Finset.sum_nbij' (fun t ↦ t - a) (fun u ↦ a + u)
      (fun t ht ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp ht; omega))
      (fun u hu ↦ Finset.mem_Icc.mpr (by have := Finset.mem_range.mp hu; omega))
      (fun t ht ↦ by have := Finset.mem_Icc.mp ht; omega)
      (fun u _ ↦ by omega) (fun _ _ ↦ rfl)
  rw [hrew, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1), pow_succ]
  ring

private lemma geom_sum_half_Ico {a b : ℕ} (hab : a ≤ b) :
    ∑ t ∈ Finset.Ico a b, (1 / 2 : ℝ) ^ (t - a) = 2 - 2 * (1 / 2 : ℝ) ^ (b - a) := by
  have hrew : ∑ t ∈ Finset.Ico a b, (1 / 2 : ℝ) ^ (t - a) =
      ∑ u ∈ Finset.range (b - a), (1 / 2 : ℝ) ^ u := by
    refine Finset.sum_nbij' (fun t ↦ t - a) (fun u ↦ a + u)
      (fun t ht ↦ Finset.mem_range.mpr (by have := Finset.mem_Ico.mp ht; omega))
      (fun u hu ↦ Finset.mem_Ico.mpr (by have := Finset.mem_range.mp hu; omega))
      (fun t ht ↦ by have := Finset.mem_Ico.mp ht; omega)
      (fun u _ ↦ by omega) (fun _ _ ↦ rfl)
  rw [hrew, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
  ring

private lemma finset_prod_le_one {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha0 := h0 a (Finset.mem_insert_self a s)
    have ha1 := h1 a (Finset.mem_insert_self a s)
    have hs1 := ih (fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ h1 i (Finset.mem_insert_of_mem hi))
    have hs0 : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi)
    calc f a * ∏ i ∈ s, f i ≤ 1 * 1 := mul_le_mul ha1 hs1 hs0 zero_le_one
      _ = 1 := one_mul 1

/-- **Theorem 4.12, Part 1a (`\label{thm:main}`, `\label{eq:main1}`, `\label{eq:rho}`)**:
Under `n c M r_0 ≤ 1 / 24` and `c (σ_0 + 4 M r_0) ≤ 1 / 3`, if the greedy `AAA` directions repeat
within `n` steps (`s_{k+i} = s_{k+j}` with `0 ≤ i < j < n`), then
`r_{k+n+1} ≤ r_{k+j+1} ≤ 6 c √n M (∏_{t=k+i}^{k+j-1} ρ_t) r_{k+i}²`
and `6 c √n M (∏_{t=k+i}^{k+j-1} ρ_t) r_{k+i}² ≤ 6 c √n M (∏_{t=k+i}^{k+j-1} ρ_t) r_k²`. -/
theorem greedy_n_step_super_quadratic_repeat [Nonempty (Fin n)]
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {J : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} {M : ℝ}
    (hF : HasDifferentiableJacobian F J) (hLip : HasJacobianLipschitzAt J xStar M)
    (hRoot : IsNondegenerateRoot F J xStar)
    (x₀ : EuclideanSpace ℝ (Fin n)) (B₀ : Matrix (Fin n) (Fin n) ℝ)
    (hSmall : (n : ℝ) * invJacNorm (J xStar) * M * errRadius x₀ xStar ≤ 1 / 24)
    (hInit : invJacNorm (J xStar) *
      (jacErrNorm B₀ (J xStar) + 4 * M * errRadius x₀ xStar) ≤ 1 / 3)
    (k i j : ℕ) (hij : i < j) (hjn : j < n)
    (hrep : greedyDirection (greedyAAAIter F J x₀ B₀ (k + i)).2
        (J (greedyAAAIter F J x₀ B₀ (k + i)).1) =
      greedyDirection (greedyAAAIter F J x₀ B₀ (k + j)).2
        (J (greedyAAAIter F J x₀ B₀ (k + j)).1)) :
    let iter := greedyAAAIter F J x₀ B₀
    let r := fun t ↦ errRadius (iter t).1 xStar
    let c := invJacNorm (J xStar)
    let ρ := greedyRateFactor n c M (jacErrNorm B₀ (J xStar)) (errRadius x₀ xStar)
    r (k + n + 1) ≤ r (k + j + 1) ∧
      r (k + j + 1) ≤ 6 * c * Real.sqrt n * M * (∏ t ∈ Finset.Ico (k + i) (k + j), ρ t) *
        r (k + i) ^ 2 ∧
      6 * c * Real.sqrt n * M * (∏ t ∈ Finset.Ico (k + i) (k + j), ρ t) * r (k + i) ^ 2 ≤
        6 * c * Real.sqrt n * M * (∏ t ∈ Finset.Ico (k + i) (k + j), ρ t) * r k ^ 2 := by
  intro iter r c ρ
  obtain ⟨hc, hM, hσ₀, hr₀⟩ := greedy_setup_nonneg hLip x₀ B₀
  have hsqrt_ge_one : 1 ≤ Real.sqrt n := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt one_le_cast_of_nonempty''
  have hr_nn : ∀ t, 0 ≤ r t := fun t ↦ errRadius_nonneg _ _
  have h1 : r (k + n + 1) ≤ r (k + j + 1) :=
    greedy_radius_antitone hF hLip hRoot x₀ B₀ hInit (by omega)
  have h3 : 6 * c * Real.sqrt n * M * (∏ t ∈ Finset.Ico (k + i) (k + j), ρ t) * r (k + i) ^ 2 ≤
      6 * c * Real.sqrt n * M * (∏ t ∈ Finset.Ico (k + i) (k + j), ρ t) * r k ^ 2 := by
    have hri_le := greedy_radius_antitone hF hLip hRoot x₀ B₀ hInit (by omega : k ≤ k + i)
    have hsq : r (k + i) ^ 2 ≤ r k ^ 2 :=
      sq_le_sq.mpr (by rwa [abs_of_nonneg (hr_nn _), abs_of_nonneg (hr_nn _)])
    have hprod_nn : 0 ≤ ∏ t ∈ Finset.Ico (k + i) (k + j), ρ t :=
      Finset.prod_nonneg fun t _ ↦ greedyRateFactor_nonneg hc hM hσ₀ hr₀ t
    exact mul_le_mul_of_nonneg_left hsq (by positivity)
  refine ⟨h1, ?_, h3⟩
  have hstep_simp := greedy_step_three_halves hF hLip hRoot x₀ B₀ hInit (k + j)
  dsimp only at hstep_simp
  have hrep_bound := greedy_jacErr_repeat_bound hLip x₀ B₀ k i j hij hrep
  dsimp only at hrep_bound
  set d : ℝ := (1 / 2 : ℝ) ^ (j - i)
  have hd_nn : 0 ≤ d := by dsimp only [d]; positivity
  have hd_le_half : d ≤ 1 / 2 :=
    pow_le_of_le_one (by norm_num) (by norm_num) (by omega : j - i ≠ 0)
  have hsum_le : ∑ t ∈ Finset.Icc (k + i) (k + j), M * r t ≤ (2 - d) * M * r (k + i) := by
    calc ∑ t ∈ Finset.Icc (k + i) (k + j), M * r t
        ≤ ∑ t ∈ Finset.Icc (k + i) (k + j), M * ((1 / 2 : ℝ) ^ (t - (k + i)) * r (k + i)) :=
          Finset.sum_le_sum fun t ht ↦ mul_le_mul_of_nonneg_left
            (greedy_radius_le_of_le hF hLip hRoot x₀ B₀ hInit (Finset.mem_Icc.mp ht).1) hM
      _ = (∑ t ∈ Finset.Icc (k + i) (k + j), (1 / 2 : ℝ) ^ (t - (k + i))) * (M * r (k + i)) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun t _ ↦ by ring
      _ = (2 - d) * M * r (k + i) := by
          rw [geom_sum_half_Icc (by omega : k + i ≤ k + j),
            show k + j - (k + i) = j - i by omega]; dsimp only [d]; ring
  have hrkj_le : r (k + j) ≤ d * r (k + i) := by
    simpa only [d, show k + j - (k + i) = j - i by omega] using
      greedy_radius_le_of_le hF hLip hRoot x₀ B₀ hInit (by omega : k + i ≤ k + j)
  have hbracket : jacErrNorm (iter (k + j)).2 (J xStar) + (3 / 2 : ℝ) * M * r (k + j) ≤
      4 * Real.sqrt n * M * r (k + i) := by
    have h1' := mul_le_mul_of_nonneg_left hsum_le (Real.sqrt_nonneg n)
    have h2' : (2 * Real.sqrt n + 3 / 2) * (M * r (k + j)) ≤
        (2 * Real.sqrt n + 3 / 2) * (d * (M * r (k + i))) :=
      mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hM (hr_nn (k + i))]) (by positivity)
    have h3' : Real.sqrt n * ((2 - d) * M * r (k + i)) +
          (2 * Real.sqrt n + 3 / 2) * (d * (M * r (k + i))) =
        (2 * Real.sqrt n + (Real.sqrt n + 3 / 2) * d) * (M * r (k + i)) := by ring
    have h4' : 2 * Real.sqrt n + (Real.sqrt n + 3 / 2) * d ≤ 4 * Real.sqrt n := by
      have : (Real.sqrt n + 3 / 2) * d ≤ (Real.sqrt n + 3 / 2) * (1 / 2) :=
        mul_le_mul_of_nonneg_left hd_le_half (by positivity)
      linarith
    have h5' : (2 * Real.sqrt n + (Real.sqrt n + 3 / 2) * d) * (M * r (k + i)) ≤
        4 * Real.sqrt n * (M * r (k + i)) :=
      mul_le_mul_of_nonneg_right h4' (mul_nonneg hM (hr_nn (k + i)))
    linarith [hrep_bound, h1', h2', h3', h5']
  have hprod := greedy_radius_prod_bound hF hLip hRoot x₀ B₀ hSmall hInit (by omega : k + i ≤ k + j)
  dsimp only at hprod
  have hprod_nn : 0 ≤ ∏ t ∈ Finset.Ico (k + i) (k + j), ρ t :=
    Finset.prod_nonneg fun t _ ↦ greedyRateFactor_nonneg hc hM hσ₀ hr₀ t
  calc r (k + j + 1)
      ≤ (3 / 2 : ℝ) * c * (jacErrNorm (iter (k + j)).2 (J xStar) + (3 / 2 : ℝ) * M * r (k + j)) *
          r (k + j) := hstep_simp
    _ ≤ (3 / 2 : ℝ) * c * (4 * Real.sqrt n * M * r (k + i)) *
          ((∏ t ∈ Finset.Ico (k + i) (k + j), ρ t) * r (k + i)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hbracket (by positivity)) hprod (hr_nn (k + j))
            (by positivity [hr_nn (k + i)])
    _ = 6 * c * Real.sqrt n * M * (∏ t ∈ Finset.Ico (k + i) (k + j), ρ t) * r (k + i) ^ 2 := by
          ring

/-- **Theorem 4.12, Part 1b (`\label{thm:main}`, `\label{eq:main2}`, `\label{eq:rho}`)**:
Under `n c M r_0 ≤ 1 / 24` and `c (σ_0 + 4 M r_0) ≤ 1 / 3`, if the `n` greedy `AAA` directions
`s_k, ..., s_{k+n-1}` are pairwise distinct, then
`r_{k+n+1} ≤ 3 c √n M (∏_{t=k}^{k+n-1} ρ_t) r_k²`. -/
theorem greedy_n_step_super_quadratic_distinct [Nonempty (Fin n)]
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {J : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} {M : ℝ}
    (hF : HasDifferentiableJacobian F J) (hLip : HasJacobianLipschitzAt J xStar M)
    (hRoot : IsNondegenerateRoot F J xStar)
    (x₀ : EuclideanSpace ℝ (Fin n)) (B₀ : Matrix (Fin n) (Fin n) ℝ)
    (hSmall : (n : ℝ) * invJacNorm (J xStar) * M * errRadius x₀ xStar ≤ 1 / 24)
    (hInit : invJacNorm (J xStar) *
      (jacErrNorm B₀ (J xStar) + 4 * M * errRadius x₀ xStar) ≤ 1 / 3)
    (k : ℕ)
    (hdist : ∀ i < n, ∀ j < n, i ≠ j →
      greedyDirection (greedyAAAIter F J x₀ B₀ (k + i)).2
          (J (greedyAAAIter F J x₀ B₀ (k + i)).1) ≠
        greedyDirection (greedyAAAIter F J x₀ B₀ (k + j)).2
          (J (greedyAAAIter F J x₀ B₀ (k + j)).1)) :
    let iter := greedyAAAIter F J x₀ B₀
    let r := fun t ↦ errRadius (iter t).1 xStar
    let c := invJacNorm (J xStar)
    let ρ := greedyRateFactor n c M (jacErrNorm B₀ (J xStar)) (errRadius x₀ xStar)
    r (k + n + 1) ≤ 3 * c * Real.sqrt n * M * (∏ t ∈ Finset.Ico k (k + n), ρ t) * r k ^ 2 := by
  intro iter r c ρ
  obtain ⟨hc, hM, hσ₀, hr₀⟩ := greedy_setup_nonneg hLip x₀ B₀
  have hsqrt_ge_one : 1 ≤ Real.sqrt n := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt one_le_cast_of_nonempty''
  have hr_nn : ∀ t, 0 ≤ r t := fun t ↦ errRadius_nonneg _ _
  have hstep_simp := greedy_step_three_halves hF hLip hRoot x₀ B₀ hInit (k + n)
  dsimp only at hstep_simp
  have hdist_bound := greedy_jacErr_n_step_bound hLip x₀ B₀ k hdist
  dsimp only at hdist_bound
  set d : ℝ := (1 / 2 : ℝ) ^ n
  have hd_nn : 0 ≤ d := by dsimp only [d]; positivity
  have hsum_le : ∑ t ∈ Finset.Ico k (k + n), M * r t ≤ (2 - 2 * d) * M * r k := by
    calc ∑ t ∈ Finset.Ico k (k + n), M * r t
        ≤ ∑ t ∈ Finset.Ico k (k + n), M * ((1 / 2 : ℝ) ^ (t - k) * r k) :=
          Finset.sum_le_sum fun t ht ↦ mul_le_mul_of_nonneg_left
            (greedy_radius_le_of_le hF hLip hRoot x₀ B₀ hInit (Finset.mem_Ico.mp ht).1) hM
      _ = (∑ t ∈ Finset.Ico k (k + n), (1 / 2 : ℝ) ^ (t - k)) * (M * r k) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun t _ ↦ by ring
      _ = (2 - 2 * d) * M * r k := by
          rw [geom_sum_half_Ico (Nat.le_add_right k n), Nat.add_sub_cancel_left]
          dsimp only [d]; ring
  have hrkn_le : r (k + n) ≤ d * r k := by
    simpa only [d, Nat.add_sub_cancel_left] using
      greedy_radius_le_of_le hF hLip hRoot x₀ B₀ hInit (Nat.le_add_right k n)
  have hbracket : jacErrNorm (iter (k + n)).2 (J xStar) + (3 / 2 : ℝ) * M * r (k + n) ≤
      2 * Real.sqrt n * M * r k := by
    have h1 := mul_le_mul_of_nonneg_left hsum_le (Real.sqrt_nonneg n)
    have h2 : (3 / 2 : ℝ) * M * r (k + n) ≤ (3 / 2 : ℝ) * (d * (M * r k)) := by
      nlinarith [mul_nonneg hM (hr_nn k)]
    have h3 : Real.sqrt n * ((2 - 2 * d) * M * r k) + (3 / 2 : ℝ) * (d * (M * r k)) =
        2 * Real.sqrt n * (M * r k) - (2 * Real.sqrt n - 3 / 2) * d * (M * r k) := by ring
    have h4 : 0 ≤ (2 * Real.sqrt n - 3 / 2) * d * (M * r k) :=
      mul_nonneg (mul_nonneg (by linarith) hd_nn) (mul_nonneg hM (hr_nn k))
    linarith [hdist_bound, h1, h2, h3, h4]
  have hprod := greedy_radius_prod_bound hF hLip hRoot x₀ B₀ hSmall hInit (Nat.le_add_right k n)
  dsimp only at hprod
  have hprod_nn : 0 ≤ ∏ t ∈ Finset.Ico k (k + n), ρ t :=
    Finset.prod_nonneg fun t _ ↦ greedyRateFactor_nonneg hc hM hσ₀ hr₀ t
  calc r (k + n + 1)
      ≤ (3 / 2 : ℝ) * c * (jacErrNorm (iter (k + n)).2 (J xStar) + (3 / 2 : ℝ) * M * r (k + n)) *
          r (k + n) := hstep_simp
    _ ≤ (3 / 2 : ℝ) * c * (2 * Real.sqrt n * M * r k) *
          ((∏ t ∈ Finset.Ico k (k + n), ρ t) * r k) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hbracket (by positivity)) hprod (hr_nn (k + n))
            (by positivity [hr_nn k])
    _ = 3 * c * Real.sqrt n * M * (∏ t ∈ Finset.Ico k (k + n), ρ t) * r k ^ 2 := by ring

/-- Unified $n$-step super quadratic bound for greedy `AAA` (`Theorem 4.12`, Part 1):
for every `k ≥ 0`, `r_{k+n+1} ≤ 6 c √n M ρ_k r_k²`. -/
theorem greedy_n_step_super_quadratic_bound [Nonempty (Fin n)]
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {J : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} {M : ℝ}
    (hF : HasDifferentiableJacobian F J) (hLip : HasJacobianLipschitzAt J xStar M)
    (hRoot : IsNondegenerateRoot F J xStar)
    (x₀ : EuclideanSpace ℝ (Fin n)) (B₀ : Matrix (Fin n) (Fin n) ℝ)
    (hSmall : (n : ℝ) * invJacNorm (J xStar) * M * errRadius x₀ xStar ≤ 1 / 24)
    (hInit : invJacNorm (J xStar) *
      (jacErrNorm B₀ (J xStar) + 4 * M * errRadius x₀ xStar) ≤ 1 / 3) (k : ℕ) :
    let iter := greedyAAAIter F J x₀ B₀
    let r := fun t ↦ errRadius (iter t).1 xStar
    let c := invJacNorm (J xStar)
    let ρ := greedyRateFactor n c M (jacErrNorm B₀ (J xStar)) (errRadius x₀ xStar)
    r (k + n + 1) ≤ 6 * c * Real.sqrt n * M * ρ k * r k ^ 2 := by
  intro iter r c ρ
  obtain ⟨hc, hM, hσ₀, hr₀⟩ := greedy_setup_nonneg hLip x₀ B₀
  have hn_pos : 1 ≤ n := by
    have h := Fin.pos (Classical.arbitrary (Fin n)); omega
  have hprod_le_rho : ∀ {a b : ℕ}, k ≤ a → a < b →
      ∏ t ∈ Finset.Ico a b, ρ t ≤ ρ k := fun {a b} hka hab ↦ by
    have hsplit : Finset.Ico a b = insert a (Finset.Ico (a + 1) b) := by
      ext t; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hsplit, Finset.prod_insert (by simp)]
    have hrest : ∏ t ∈ Finset.Ico (a + 1) b, ρ t ≤ 1 :=
      finset_prod_le_one _ _ (fun t _ ↦ greedyRateFactor_nonneg hc hM hσ₀ hr₀ t)
        (fun t _ ↦ (greedyRateFactor_le_half hc hM hσ₀ hr₀ hInit t).trans (by norm_num))
    calc ρ a * ∏ t ∈ Finset.Ico (a + 1) b, ρ t
        ≤ ρ a * 1 := mul_le_mul_of_nonneg_left hrest (greedyRateFactor_nonneg hc hM hσ₀ hr₀ a)
      _ = ρ a := mul_one _
      _ ≤ ρ k := greedyRateFactor_antitone hc hM hσ₀ hr₀ hka
  by_cases hex : ∃ i < n, ∃ j < n, i < j ∧
      greedyDirection (iter (k + i)).2 (J (iter (k + i)).1) =
        greedyDirection (iter (k + j)).2 (J (iter (k + j)).1)
  · obtain ⟨i, _, j, hjn, hij, hrep⟩ := hex
    have hrep_thm := greedy_n_step_super_quadratic_repeat hF hLip hRoot x₀ B₀ hSmall hInit
      k i j hij hjn hrep
    dsimp only at hrep_thm
    have hprod_le := hprod_le_rho (by omega : k ≤ k + i) (by omega : k + i < k + j)
    calc r (k + n + 1)
        ≤ 6 * c * Real.sqrt n * M * (∏ t ∈ Finset.Ico (k + i) (k + j), ρ t) * r k ^ 2 :=
            hrep_thm.1.trans (hrep_thm.2.1.trans hrep_thm.2.2)
      _ ≤ 6 * c * Real.sqrt n * M * ρ k * r k ^ 2 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hprod_le (by positivity)) (sq_nonneg _)
  · push Not at hex
    have hdist : ∀ i < n, ∀ j < n, i ≠ j →
        greedyDirection (iter (k + i)).2 (J (iter (k + i)).1) ≠
          greedyDirection (iter (k + j)).2 (J (iter (k + j)).1) := by
      intro i hi j hj hij hEq
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact hex i hi j hj hlt hEq
      · exact hex j hj i hi hgt hEq.symm
    have hdist_thm := greedy_n_step_super_quadratic_distinct hF hLip hRoot x₀ B₀ hSmall hInit
      k hdist
    dsimp only at hdist_thm
    have hprod_le := hprod_le_rho (le_refl k) (by omega : k < k + n)
    have hprod_nn : 0 ≤ ∏ t ∈ Finset.Ico k (k + n), ρ t :=
      Finset.prod_nonneg fun t _ ↦ greedyRateFactor_nonneg hc hM hσ₀ hr₀ t
    have hnonneg : 0 ≤ c * Real.sqrt n * M * (∏ t ∈ Finset.Ico k (k + n), ρ t) * r k ^ 2 := by
      positivity
    calc r (k + n + 1)
        ≤ 3 * c * Real.sqrt n * M * (∏ t ∈ Finset.Ico k (k + n), ρ t) * r k ^ 2 := hdist_thm
      _ ≤ 6 * c * Real.sqrt n * M * (∏ t ∈ Finset.Ico k (k + n), ρ t) * r k ^ 2 := by
            linarith
      _ ≤ 6 * c * Real.sqrt n * M * ρ k * r k ^ 2 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hprod_le (by positivity)) (sq_nonneg _)

/-- **Corollary of Theorem 4.12 Part 1 (`\label{def:qq}`, `Remark 4.13`, `main.tex:1190`--`1203`)**:
Under `n c M r_0 ≤ 1 / 24` and `c (σ_0 + 4 M r_0) ≤ 1 / 3`, the greedy `AAA` iterates converge to
`x*` at an $n$-step super quadratic rate (`IsNStepSuperQuadratic`). -/
theorem greedy_isNStepSuperQuadratic [Nonempty (Fin n)]
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {J : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} {M : ℝ}
    (hF : HasDifferentiableJacobian F J) (hLip : HasJacobianLipschitzAt J xStar M)
    (hRoot : IsNondegenerateRoot F J xStar)
    (x₀ : EuclideanSpace ℝ (Fin n)) (B₀ : Matrix (Fin n) (Fin n) ℝ)
    (hSmall : (n : ℝ) * invJacNorm (J xStar) * M * errRadius x₀ xStar ≤ 1 / 24)
    (hInit : invJacNorm (J xStar) *
      (jacErrNorm B₀ (J xStar) + 4 * M * errRadius x₀ xStar) ≤ 1 / 3) :
    IsNStepSuperQuadratic n (fun k ↦ (greedyAAAIter F J x₀ B₀ k).1) xStar := by
  rw [isNStepSuperQuadratic_iff]
  set iter := greedyAAAIter F J x₀ B₀
  set r := fun t ↦ errRadius (iter t).1 xStar
  set c := invJacNorm (J xStar)
  set ρ := greedyRateFactor n c M (jacErrNorm B₀ (J xStar)) (errRadius x₀ xStar)
  have hc := invJacNorm_nonneg (J xStar)
  have hM : 0 ≤ M := ((hasJacobianLipschitzAt_iff J xStar M).mp hLip).1
  have hσ₀ := jacErrNorm_nonneg B₀ (J xStar)
  have hr₀ := errRadius_nonneg x₀ xStar
  have hn_ge_one : (1 : ℝ) ≤ n := one_le_cast_of_nonempty''
  refine ⟨?_, ?_⟩
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    have hupper : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k * r 0) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
        (by norm_num : (1 / 2 : ℝ) < 1)).mul tendsto_const_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun k ↦ norm_nonneg _) fun k ↦ ?_
    have hle := greedy_radius_le_of_le hF hLip hRoot x₀ B₀ hInit (Nat.zero_le k)
    simpa [r, iter, errRadius_def] using hle
  · have hratio_le : ∀ k : ℕ, ‖(iter (k + n + 1)).1 - xStar‖ / ‖(iter k).1 - xStar‖ ^ 2 ≤
        6 * c * Real.sqrt n * M * ρ k := fun k ↦ by
      simp_rw [← errRadius_def]
      change r (k + n + 1) / r k ^ 2 ≤ 6 * c * Real.sqrt n * M * ρ k
      by_cases hrk : r k = 0
      · rw [hrk]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero]
        have hρ_nn : 0 ≤ ρ k := greedyRateFactor_nonneg hc hM hσ₀ hr₀ k
        positivity
      · have hrk_sq_pos : 0 < r k ^ 2 := sq_pos_of_ne_zero hrk
        rw [div_le_iff₀ hrk_sq_pos]
        exact greedy_n_step_super_quadratic_bound hF hLip hRoot x₀ B₀ hSmall hInit k
    have hbase_lt : 1 - 1 / (4 * (n : ℝ)) < 1 := by
      linarith [show (0 : ℝ) < 1 / (4 * (n : ℝ)) by positivity]
    have hρ_tendsto : Tendsto ρ atTop (𝓝 0) := by
      have hpow_lim : Tendsto (fun k : ℕ ↦ (1 - 1 / (4 * (n : ℝ))) ^ k) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one one_sub_inv_4n_nonneg hbase_lt
      have hmul_lim : Tendsto (fun k : ℕ ↦
          (3 / 2 : ℝ) * (1 - 1 / (4 * (n : ℝ))) ^ k * c *
            (jacErrNorm B₀ (J xStar) + 3 * M * errRadius x₀ xStar)) atTop (𝓝 0) := by
        simpa using ((tendsto_const_nhds.mul hpow_lim).mul tendsto_const_nhds).mul
          tendsto_const_nhds
      have hρ_eq : ρ = fun k ↦ (3 / 2 : ℝ) * (1 - 1 / (4 * (n : ℝ))) ^ k * c *
          (jacErrNorm B₀ (J xStar) + 3 * M * errRadius x₀ xStar) :=
        funext fun k ↦ greedyRateFactor_def _ _ _ _ _ k
      rwa [hρ_eq]
    have hdom_tendsto : Tendsto (fun k : ℕ ↦ 6 * c * Real.sqrt n * M * ρ k) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul hρ_tendsto
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdom_tendsto
      (fun k ↦ div_nonneg (norm_nonneg _) (sq_nonneg _)) hratio_le

/-- **Intended-domain non-vacuity witness**: on `ℝ²` (`n = 2`), the nonlinear system
`F(x₁, x₂) = (x₁ + (1/100) x₁², 2 x₂ + (1/100) x₂²)` with root `x* = (0, 0)`, initial point
`x₀ = (1, 0)`, and initial Jacobian `B₀ = diag(1, 21/10)` satisfies all assumptions of
`Theorem 4.12` Part 1 (`M > 0`, `σ₀ > 0`, `r₀ > 0`) and yields `IsNStepSuperQuadratic`. -/
theorem exists_nontrivial_greedy_aaa_witness :
    ∃ (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (J : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
      (xStar x₀ : EuclideanSpace ℝ (Fin 2)) (B₀ : Matrix (Fin 2) (Fin 2) ℝ) (M : ℝ),
      0 < M ∧ 0 < jacErrNorm B₀ (J xStar) ∧ 0 < errRadius x₀ xStar ∧
      HasDifferentiableJacobian F J ∧ HasJacobianLipschitzAt J xStar M ∧
      IsNondegenerateRoot F J xStar ∧
      (2 : ℝ) * invJacNorm (J xStar) * M * errRadius x₀ xStar ≤ 1 / 24 ∧
      invJacNorm (J xStar) * (jacErrNorm B₀ (J xStar) + 4 * M * errRadius x₀ xStar) ≤ 1 / 3 ∧
      IsNStepSuperQuadratic 2 (fun k ↦ (greedyAAAIter F J x₀ B₀ k).1) xStar := by
  let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦
    WithLp.toLp 2 ![x.ofLp 0 + (1 / 100 : ℝ) * x.ofLp 0 ^ 2,
      2 * x.ofLp 1 + (1 / 100 : ℝ) * x.ofLp 1 ^ 2]
  let J : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun x ↦
    Matrix.of ![![1 + (1 / 50 : ℝ) * x.ofLp 0, 0], ![0, 2 + (1 / 50 : ℝ) * x.ofLp 1]]
  let xStar : EuclideanSpace ℝ (Fin 2) := 0
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 0]
  let B₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 0], ![0, 21 / 10]]
  have hF : HasDifferentiableJacobian F J := by
    rw [hasDifferentiableJacobian_iff F J]
    intro x
    let L₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
    let L₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
    let d₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := L₀ + (1 / 100 : ℝ) • ((2 * x.ofLp 0) • L₀)
    let d₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
      (2 : ℝ) • L₁ + (1 / 100 : ℝ) • ((2 * x.ofLp 1) • L₁)
    have hd₀ : HasFDerivAt
        (fun y : EuclideanSpace ℝ (Fin 2) ↦ y.ofLp 0 + (1 / 100 : ℝ) * y.ofLp 0 ^ 2) d₀ x :=
      (L₀.hasFDerivAt.add (((L₀.hasFDerivAt).pow 2).const_mul (1 / 100 : ℝ))).congr_fderiv
        (by ext v; simp [d₀, L₀])
    have hd₁ : HasFDerivAt
        (fun y : EuclideanSpace ℝ (Fin 2) ↦ 2 * y.ofLp 1 + (1 / 100 : ℝ) * y.ofLp 1 ^ 2) d₁ x :=
      (((L₁.hasFDerivAt).const_mul 2).add
        (((L₁.hasFDerivAt).pow 2).const_mul (1 / 100 : ℝ))).congr_fderiv
        (by ext v; simp [d₁, L₁])
    have hpi : HasFDerivAt
        (fun y : EuclideanSpace ℝ (Fin 2) ↦
          ![y.ofLp 0 + (1 / 100 : ℝ) * y.ofLp 0 ^ 2,
            2 * y.ofLp 1 + (1 / 100 : ℝ) * y.ofLp 1 ^ 2])
        (ContinuousLinearMap.pi ![d₀, d₁]) x := by
      rw [hasFDerivAt_pi]; intro i; fin_cases i
      · exact hd₀
      · exact hd₁
    let eL := (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv
    have hfn : F = fun y : EuclideanSpace ℝ (Fin 2) ↦
        eL ![y.ofLp 0 + (1 / 100 : ℝ) * y.ofLp 0 ^ 2,
          2 * y.ofLp 1 + (1 / 100 : ℝ) * y.ofLp 1 ^ 2] := by
      funext y; ext i; fin_cases i <;> rfl
    have hderiv : Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (J x) =
        eL.toContinuousLinearMap.comp (ContinuousLinearMap.pi ![d₀, d₁]) := by
      ext v i
      rw [Matrix.ofLp_toEuclideanCLM]
      fin_cases i <;>
        simp [eL, Matrix.mulVec, dotProduct, Fin.sum_univ_two, J, d₀, d₁, L₀, L₁] <;> ring
    rw [hfn, hderiv]
    exact eL.toContinuousLinearMap.hasFDerivAt.comp x hpi
  have hLip : HasJacobianLipschitzAt J xStar (1 / 50) := by
    rw [hasJacobianLipschitzAt_iff J xStar (1 / 50)]
    refine ⟨by norm_num, fun x ↦ ?_⟩
    have hfrob_sq : frobeniusNorm (J x - J xStar) ^ 2 =
        ((1 / 50 : ℝ) * x.ofLp 0) ^ 2 + ((1 / 50 : ℝ) * x.ofLp 1) ^ 2 := by
      rw [frobeniusNorm_sq, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]; simp [J, xStar]
    have hnorm_sq : ‖x - xStar‖ ^ 2 = x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 := by
      rw [sub_zero, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    have hsq : frobeniusNorm (J x - J xStar) ^ 2 ≤ ((1 / 50 : ℝ) * ‖x - xStar‖) ^ 2 := by
      rw [hfrob_sq, mul_pow (1 / 50 : ℝ) ‖x - xStar‖, hnorm_sq]; ring_nf; exact le_rfl
    nlinarith [frobeniusNorm_nonneg (J x - J xStar), norm_nonneg (x - xStar)]
  have hJStar_eq : J xStar = Matrix.of ![![(1 : ℝ), 0], ![0, 2]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [J, xStar]
  have hJStar_inv : (J xStar)⁻¹ = Matrix.of ![![(1 : ℝ), 0], ![0, 1 / 2]] := by
    apply Matrix.inv_eq_right_inv
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [hJStar_eq, Matrix.mul_apply, Fin.sum_univ_two]
  have hRoot : IsNondegenerateRoot F J xStar := by
    rw [isNondegenerateRoot_iff F J xStar]
    refine ⟨?_, (Matrix.isUnit_iff_isUnit_det (J xStar)).mpr ?_⟩
    · ext i; fin_cases i <;> simp [F, xStar]
    · rw [hJStar_eq, Matrix.det_fin_two]; norm_num
  have hc_le : invJacNorm (J xStar) ≤ 1 := by
    rw [invJacNorm_def, opNorm_le_iff zero_le_one]
    intro v
    have hsq : ‖WithLp.toLp 2 ((J xStar)⁻¹ *ᵥ v.ofLp)‖ ^ 2 ≤ (1 * ‖v‖) ^ 2 := by
      rw [one_mul, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hJStar_inv, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.norm_eq_abs,
        sq_abs]
      nlinarith [sq_nonneg (v.ofLp 1)]
    nlinarith [norm_nonneg (WithLp.toLp 2 ((J xStar)⁻¹ *ᵥ v.ofLp)), norm_nonneg v]
  have hc_nn : 0 ≤ invJacNorm (J xStar) := by rw [invJacNorm_def]; exact opNorm_nonneg _
  have hσ₀_eq : jacErrNorm B₀ (J xStar) = 1 / 10 := by
    rw [jacErrNorm_def, frobeniusNorm_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Matrix.sub_apply, hJStar_eq, B₀, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have h100 : Real.sqrt (100 : ℝ) = 10 := by
      rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num; rw [h100]; norm_num
  have hr₀_eq : errRadius x₀ xStar = 1 := by
    rw [errRadius_def, sub_zero, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [x₀]
  have hSmall : (2 : ℝ) * invJacNorm (J xStar) * (1 / 50) * errRadius x₀ xStar ≤ 1 / 24 := by
    rw [hr₀_eq]; nlinarith
  have hInit : invJacNorm (J xStar) *
      (jacErrNorm B₀ (J xStar) + 4 * (1 / 50) * errRadius x₀ xStar) ≤ 1 / 3 := by
    rw [hσ₀_eq, hr₀_eq]; nlinarith
  refine ⟨F, J, xStar, x₀, B₀, 1 / 50, by norm_num, ?_, ?_, hF, hLip, hRoot, hSmall, hInit,
    greedy_isNStepSuperQuadratic hF hLip hRoot x₀ B₀ hSmall hInit⟩
  · rw [hσ₀_eq]; norm_num
  · rw [hr₀_eq]; norm_num

end GreedyMain

end Papers.arxiv_2403_16734
