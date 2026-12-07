module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihailo Stojnic, "Deep ReLU networks --
   injectivity capacity upper bounds", arXiv:2412.19677 (v1), https://arxiv.org/abs/2412.19677v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_19677.RandomDuality2Layer
public import Papers.arxiv_2412_19677.LagrangianDuality
import PaperLib.Probability.LogSobolev.Gaussian
import Mathlib.Probability.Moments.IntegrableExpMul

/-!
# Partially Lifted Random Duality Comparison and Asymptotic Injectivity (Theorem 3)

Formalizes the finite-grid Euclidean-ReLU norm perturbation lemma, the constant-radius slice
domains and lifted Gordon MGF comparison (`integral_exp_neg_fRpLifted2AtRBall_le`), the finite-`n`
to asymptotic lifted probability transfer (`tendsto_measureReal_fRp2Ball_gt_of_liftedDualPot2`),
**Theorem 3 (`thm:thm2`, `(eq:plta16)`–`(eq:plta17)`)** on `phiBar0TwoScaledBall`, and the
unconditional lifted saddle-point theorems (`isTypicallyInjectiveByMode_two_of_plRdtObjective2_pos`,
`isTypicallyInjectiveByMode_two_of_plRdtObjective2AtC3_pos`, and
`isTypicallyInjectiveByMode_two_of_plRdtObjective2BallAtC3_pos`) without external convergence or
inner-supremum boundedness hypotheses, from Mihailo Stojnic, *"Deep ReLU networks -- injectivity
capacity upper bounds"*, `arXiv:2412.19677v1` (Section 4.1).

## Source Correspondence

- Constant-radius lifted Gordon MGF comparison (`integral_exp_neg_fRpLifted2AtRBall_le`) and
  Theorem 3 (`tendsto_measureReal_fRp2_pos_of_phiBar0_2ScaledBall_pos`,
  `isTypicallyInjectiveByMode_two_of_phiBar0_2ScaledBall_pos`): Theorem 3 (`thm:thm2`,
  `(eq:plta16)`–`(eq:plta17)`).
- Unconditional lifted saddle-point injectivity bounds (`fq1Lift_half_le`,
  `plRdtObjective2AtC3_le_plRdtObjective2BallAtC3`,
  `isTypicallyInjectiveByMode_two_of_plRdtObjective2_pos`): `(eq:plhrd6)`, `(eq:plhrd16)`,
  `(eq:plhrd16a0)`, and `(eq:plhrd17)`.
-/

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal Topology Matrix

namespace Papers.arxiv_2412_19677

/-! ### Part 1: Radius Grid Perturbation and Constant-Radius Slice Domains -/

private lemma euclNorm_add_le_lift {d : ℕ} (a b : Fin d → ℝ) :
    euclNorm (a + b) ≤ euclNorm a + euclNorm b := by
  have hsq : euclNorm (a + b) ^ 2 ≤ (euclNorm a + euclNorm b) ^ 2 := by
    have hcs : ∑ i : Fin d, a i * b i ≤ euclNorm a * euclNorm b :=
      (le_abs_self _).trans (abs_sum_mul_le_euclNorm a b)
    have hexp : ∑ i : Fin d, (a i + b i) ^ 2 =
        (∑ i : Fin d, a i ^ 2) + 2 * (∑ i : Fin d, a i * b i) + (∑ i : Fin d, b i ^ 2) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [euclNorm_sq, Pi.add_def, hexp, add_sq, euclNorm_sq, euclNorm_sq]
    linarith
  nlinarith [euclNorm_nonneg (a + b), euclNorm_nonneg a, euclNorm_nonneg b]

public section

/-- **Radius grid perturbation lemma.** Given `z : Fin m → ℝ` (`m ≥ (R / δ)²`) with
`‖z‖₂ ≤ R * s`, `0 < s`, `0 < δ`, and `2 * δ < R`, there exist a positive grid index
`k : Fin ⌊R / δ⌋₊` (`r := (k + 1) δ ∈ [δ, R]`) and a perturbed vector `z'` staying inside
`‖z'‖₂ ≤ R * s` whose ReLU norm hits `‖max(z', 0)‖₂ = r * s` while moving both `z` and
`max(z, 0)` by `O(δ * s)`. -/
theorem exists_grid_relu_norm_perturbation {m : ℕ} [NeZero m]
    {R δ s : ℝ} (hs : 0 < s) (hδ : 0 < δ) (h2δ : 2 * δ < R)
    (hm : (R / δ) ^ 2 ≤ (m : ℝ))
    (z : Fin m → ℝ) (hz : euclNorm z ≤ R * s) :
    ∃ (k : Fin ⌊R / δ⌋₊) (z' : Fin m → ℝ),
      δ ≤ ((k.val : ℝ) + 1) * δ ∧ ((k.val : ℝ) + 1) * δ ≤ R ∧
      euclNorm z' ≤ R * s ∧
      euclNorm (reluVec z') = (((k.val : ℝ) + 1) * δ) * s ∧
      euclNorm (z' - z) ≤ 4 * δ * s ∧
      euclNorm (reluVec z' - reluVec z) ≤ 2 * δ * s := by
  have hR_pos : 0 < R := by linarith
  have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  let K := ⌊R / δ⌋₊
  have hK_lt_add : R / δ < (K : ℝ) + 1 := Nat.lt_floor_add_one (R / δ)
  have hK_le : (K : ℝ) ≤ R / δ := Nat.floor_le (div_nonneg hR_pos.le hδ.le)
  let t : ℝ := 1 - 2 * δ / R
  have ht_pos : 0 < t := by
    dsimp [t]; rw [sub_pos, div_lt_one hR_pos]; exact h2δ
  have ht_lt : t < 1 := by
    dsimp [t]; linarith [div_pos (mul_pos two_pos hδ) hR_pos]
  let z₀ : Fin m → ℝ := t • z
  have hz₀_norm : euclNorm z₀ ≤ (R - 2 * δ) * s := by
    calc euclNorm z₀ = t * euclNorm z := by rw [euclNorm_smul, abs_of_pos ht_pos]
      _ ≤ t * (R * s) := mul_le_mul_of_nonneg_left hz ht_pos.le
      _ = (R - 2 * δ) * s := by dsimp [t]; field_simp [hR_pos.ne']
  have hz₀_diff : euclNorm (z₀ - z) ≤ 2 * δ * s := by
    have hsub : z₀ - z = (-(2 * δ / R)) • z := by
      ext i; simp only [z₀, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, t]; ring
    rw [hsub, euclNorm_smul, abs_neg, abs_of_nonneg (div_nonneg (by positivity) hR_pos.le)]
    calc (2 * δ / R) * euclNorm z ≤ (2 * δ / R) * (R * s) :=
          mul_le_mul_of_nonneg_left hz (by positivity)
      _ = 2 * δ * s := by field_simp [hR_pos.ne']
  have hrv₀ : reluVec z₀ = t • reluVec z := reluVec_smul_of_nonneg ht_pos.le z
  let u : ℝ := euclNorm (reluVec z) / s
  let u₀ : ℝ := euclNorm (reluVec z₀) / s
  have hu_nn : 0 ≤ u := div_nonneg (euclNorm_nonneg _) hs.le
  have hu_le : u ≤ R := (div_le_iff₀ hs).mpr ((euclNorm_reluVec_le_norm z).trans hz)
  have hu₀_eq : u₀ = t * u := by
    dsimp [u₀, u]; rw [hrv₀, euclNorm_smul, abs_of_pos ht_pos, mul_div_assoc]
  have hu₀_nn : 0 ≤ u₀ := div_nonneg (euclNorm_nonneg _) hs.le
  have hu₀_le : u₀ ≤ R - 2 * δ := by
    rw [div_le_iff₀ hs]; exact (euclNorm_reluVec_le_norm z₀).trans hz₀_norm
  let q := ⌊u₀ / δ⌋₊
  have hq_le : (q : ℝ) ≤ u₀ / δ := Nat.floor_le (div_nonneg hu₀_nn hδ.le)
  have hq_lt_add : u₀ / δ < (q : ℝ) + 1 := Nat.lt_floor_add_one (u₀ / δ)
  have hq_lt_K : q < K := by
    have hq_real : (q : ℝ) < (K : ℝ) := calc
      (q : ℝ) ≤ u₀ / δ := hq_le
      _ ≤ (R - 2 * δ) / δ := div_le_div_of_nonneg_right hu₀_le hδ.le
      _ = R / δ - 2 := by field_simp [hδ.ne']
      _ < (K : ℝ) := by linarith
    exact_mod_cast hq_real
  let k : Fin K := ⟨q, hq_lt_K⟩
  let r : ℝ := ((k.val : ℝ) + 1) * δ
  have hr_ge : δ ≤ r := by dsimp [r]; nlinarith [Nat.cast_nonneg (α := ℝ) k.val]
  have hr_le_sub : r ≤ R - δ := calc
    r = ((q : ℝ) + 1) * δ := rfl
    _ ≤ (u₀ / δ + 1) * δ := mul_le_mul_of_nonneg_right (by linarith) hδ.le
    _ = u₀ + δ := by field_simp [hδ.ne']
    _ ≤ R - δ := by linarith
  have hr_le : r ≤ R := by linarith
  have hr_gt_u₀ : u₀ < r := by
    have := (div_lt_iff₀ hδ).mp hq_lt_add
    dsimp [r, k]; linarith
  have hr_sub_u₀ : r - u₀ ≤ δ := by
    have := (le_div_iff₀ hδ).mp hq_le
    dsimp [r, k]; linarith
  have hr_sub_u_abs : |r - u| ≤ 2 * δ := by
    have hu₀_ge : u - 2 * δ ≤ u₀ := by
      rw [hu₀_eq]; dsimp [t]
      have hdiv : u / R ≤ 1 := (div_le_one hR_pos).mpr hu_le
      nlinarith [show (2 * δ / R) * u = 2 * δ * (u / R) by ring]
    have hu₀_le_u : u₀ ≤ u := by
      rw [hu₀_eq]; exact mul_le_of_le_one_left hu_nn ht_lt.le
    rw [abs_le]; constructor <;> linarith
  rcases hu₀_nn.eq_or_lt with hu₀_zero | hu₀_pos
  · have hq_zero : q = 0 := by simp [q, ← hu₀_zero]
    have hr_eq : r = δ := by dsimp [r, k]; rw [hq_zero]; simp
    have hrv₀_zero : reluVec z₀ = 0 :=
      (euclNorm_eq_zero_iff (reluVec z₀)).mp (by
        calc euclNorm (reluVec z₀) = u₀ * s := by dsimp [u₀]; field_simp [hs.ne']
          _ = 0 := by rw [← hu₀_zero, zero_mul])
    have hrv_zero : reluVec z = 0 := by
      rw [hrv₀] at hrv₀_zero
      ext i
      have hti : t * reluVec z i = 0 := by
        simpa [Pi.smul_apply, smul_eq_mul] using congrFun hrv₀_zero i
      exact (mul_eq_zero.mp hti).resolve_left ht_pos.ne'
    have hz₀_np : ∀ i : Fin m, z₀ i ≤ 0 := fun i ↦ by
      by_contra! hi
      have h0 : reluVec z₀ i = 0 := by rw [hrv₀_zero]; rfl
      rw [reluVec_apply, relu_of_nonneg hi.le] at h0
      exact hi.ne' h0
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ (fun i : Fin m ↦ z₀ i ^ 2)
      Finset.univ_nonempty
    have hmin_sq : (m : ℝ) * z₀ i₀ ^ 2 ≤ (R * s) ^ 2 := by
      have hz₀_le_Rs : euclNorm z₀ ≤ R * s :=
        hz₀_norm.trans (mul_le_mul_of_nonneg_right (by linarith) hs.le)
      calc (m : ℝ) * z₀ i₀ ^ 2 = ∑ _i : Fin m, z₀ i₀ ^ 2 := by simp
        _ ≤ ∑ i : Fin m, z₀ i ^ 2 := Finset.sum_le_sum fun i _ ↦ hi₀ i (Finset.mem_univ i)
        _ = euclNorm z₀ ^ 2 := (euclNorm_sq z₀).symm
        _ ≤ (R * s) ^ 2 := sq_le_sq' (by linarith [euclNorm_nonneg z₀]) hz₀_le_Rs
    have hzi₀_sq : z₀ i₀ ^ 2 ≤ (δ * s) ^ 2 := by
      have hm_le : (R * s) ^ 2 ≤ (m : ℝ) * (δ * s) ^ 2 := by
        have hm' := mul_le_mul_of_nonneg_right hm (sq_nonneg (δ * s))
        have hrw : (R / δ) ^ 2 * (δ * s) ^ 2 = (R * s) ^ 2 := by
          field_simp [hδ.ne']
        rwa [hrw] at hm'
      nlinarith only [hm_pos, hmin_sq, hm_le]
    have hzi₀_ge : -(δ * s) ≤ z₀ i₀ := by
      nlinarith only [hzi₀_sq, mul_pos hδ hs]
    let z' : Fin m → ℝ := Function.update z₀ i₀ (δ * s)
    have hz'_relu : reluVec z' = Function.update (0 : Fin m → ℝ) i₀ (δ * s) := by
      ext i; rw [reluVec_apply]
      by_cases hi : i = i₀
      · subst hi; simp [z', relu_of_nonneg (mul_pos hδ hs).le]
      · simp [z', hi, relu_of_nonpos (hz₀_np i)]
    have hz'_relu_norm : euclNorm (reluVec z') = r * s := by
      rw [hz'_relu, hr_eq, euclNorm_def]
      have hsum : (∑ i : Fin m, Function.update (0 : Fin m → ℝ) i₀ (δ * s) i ^ 2) =
          (δ * s) ^ 2 := by
        rw [Finset.sum_eq_single i₀]
        · simp
        · intro i _ hi; simp [hi]
        · intro hi; exact (hi (Finset.mem_univ i₀)).elim
      rw [hsum, Real.sqrt_sq (mul_pos hδ hs).le]
    have hz'_norm : euclNorm z' ≤ R * s := by
      have hsq : euclNorm z' ^ 2 ≤ (R * s) ^ 2 := by
        have hdiff_sum : (∑ i : Fin m, z' i ^ 2) =
            (∑ i : Fin m, z₀ i ^ 2) - z₀ i₀ ^ 2 + (δ * s) ^ 2 := by
          have hs1 := Finset.add_sum_erase Finset.univ (fun i ↦ z' i ^ 2) (Finset.mem_univ i₀)
          have hs2 := Finset.add_sum_erase Finset.univ (fun i ↦ z₀ i ^ 2) (Finset.mem_univ i₀)
          have heq_er : ∑ i ∈ Finset.univ.erase i₀, z' i ^ 2 =
              ∑ i ∈ Finset.univ.erase i₀, z₀ i ^ 2 :=
            Finset.sum_congr rfl fun i hi ↦ by
              simp [z', (Finset.mem_erase.mp hi).1]
          have hzi' : z' i₀ = δ * s := by simp [z']
          rw [← hs1, ← hs2, ← heq_er, hzi']; ring
        rw [euclNorm_sq, hdiff_sum, ← euclNorm_sq]
        have hz₀_sq : euclNorm z₀ ^ 2 ≤ (R - 2 * δ) ^ 2 * s ^ 2 := by
          nlinarith only [euclNorm_nonneg z₀, hz₀_norm]
        have hpoly0 : (R - 2 * δ) ^ 2 + δ ^ 2 ≤ R ^ 2 := by
          nlinarith only [hδ, h2δ]
        have hpoly : (R - 2 * δ) ^ 2 * s ^ 2 + (δ * s) ^ 2 ≤ (R * s) ^ 2 := by
          have hmul := mul_le_mul_of_nonneg_right hpoly0 (sq_nonneg s)
          linarith [show ((R - 2 * δ) ^ 2 + δ ^ 2) * s ^ 2 =
              (R - 2 * δ) ^ 2 * s ^ 2 + (δ * s) ^ 2 by ring,
            show R ^ 2 * s ^ 2 = (R * s) ^ 2 by ring]
        linarith [hz₀_sq, hpoly, sq_nonneg (z₀ i₀)]
      exact le_of_pow_le_pow_left₀ two_ne_zero (mul_pos hR_pos hs).le hsq
    have hz'_z₀ : euclNorm (z' - z₀) ≤ 2 * δ * s := by
      have hsum : (∑ i : Fin m, (z' - z₀) i ^ 2) = (δ * s - z₀ i₀) ^ 2 := by
        rw [Finset.sum_eq_single i₀]
        · simp [z']
        · intro i _ hi; simp [z', hi]
        · intro hi; exact (hi (Finset.mem_univ i₀)).elim
      rw [euclNorm_def, hsum, Real.sqrt_sq (by linarith [hz₀_np i₀, mul_pos hδ hs])]
      linarith
    have hz'_z : euclNorm (z' - z) ≤ 4 * δ * s := by
      have hrew : z' - z = (z' - z₀) + (z₀ - z) := by ext i; simp
      rw [hrew]; exact (euclNorm_add_le_lift _ _).trans (by linarith)
    have hrv_diff : euclNorm (reluVec z' - reluVec z) ≤ 2 * δ * s := by
      rw [hrv_zero, sub_zero, hz'_relu_norm, hr_eq]; nlinarith [mul_pos hδ hs]
    exact ⟨k, z', hr_ge, hr_le, hz'_norm, hz'_relu_norm, hz'_z, hrv_diff⟩
  · have hu_pos : 0 < u := by
      rw [hu₀_eq] at hu₀_pos; exact (mul_pos_iff_of_pos_left ht_pos).mp hu₀_pos
    let c : ℝ := r / u₀
    have hc_gt : 1 < c := (one_lt_div hu₀_pos).mpr hr_gt_u₀
    let z' : Fin m → ℝ := fun i ↦ if 0 < z₀ i then c * z₀ i else z₀ i
    have hz'_relu : reluVec z' = c • reluVec z₀ := by
      ext i
      rw [reluVec_apply, Pi.smul_apply, smul_eq_mul, reluVec_apply]
      by_cases hi : 0 < z₀ i
      · have hci : 0 < c * z₀ i := mul_pos (by positivity) hi
        simp [z', hi, relu_of_nonneg hi.le, relu_of_nonneg hci.le]
      · have hnp : z₀ i ≤ 0 := not_lt.mp hi
        simp [z', hi, relu_of_nonpos hnp]
    have hz'_relu_norm : euclNorm (reluVec z') = r * s := by
      rw [hz'_relu, euclNorm_smul, abs_of_pos (by positivity)]
      calc c * euclNorm (reluVec z₀) = (r / u₀) * (u₀ * s) := by
            dsimp [c, u₀]; field_simp [hs.ne']
        _ = r * s := by field_simp [hu₀_pos.ne']
    have hz'_z₀ : euclNorm (z' - z₀) ≤ δ * s := by
      have hsub : z' - z₀ = (c - 1) • reluVec z₀ := by
        ext i; rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, reluVec_apply]
        by_cases hi : 0 < z₀ i
        · simp [z', hi, relu_of_nonneg hi.le]; ring
        · have hnp : z₀ i ≤ 0 := not_lt.mp hi
          simp [z', hi, relu_of_nonpos hnp]
      rw [hsub, euclNorm_smul, abs_of_nonneg (by linarith)]
      calc (c - 1) * euclNorm (reluVec z₀) = (r / u₀ - 1) * (u₀ * s) := by
            dsimp [c, u₀]; field_simp [hs.ne']
        _ = (r - u₀) * s := by field_simp [hu₀_pos.ne']
        _ ≤ δ * s := mul_le_mul_of_nonneg_right hr_sub_u₀ hs.le
    have hz'_z : euclNorm (z' - z) ≤ 4 * δ * s := by
      have hrew : z' - z = (z' - z₀) + (z₀ - z) := by ext i; simp
      refine (hrew ▸ euclNorm_add_le_lift _ _).trans ?_
      linarith [mul_pos hδ hs]
    have hz'_norm : euclNorm z' ≤ R * s := by
      have hsq_coord : ∀ i : Fin m, z' i ^ 2 = z₀ i ^ 2 + (c ^ 2 - 1) * relu (z₀ i) ^ 2 := by
        intro i
        by_cases hi : 0 < z₀ i
        · simp [z', hi, relu_of_nonneg hi.le]; ring
        · have hnp : z₀ i ≤ 0 := not_lt.mp hi
          simp [z', hi, relu_of_nonpos hnp]
      have hsq : euclNorm z' ^ 2 ≤ (R * s) ^ 2 := by
        rw [euclNorm_sq]
        simp_rw [hsq_coord, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [← euclNorm_sq]
        have hrv_sq : ∑ i : Fin m, relu (z₀ i) ^ 2 = (u₀ * s) ^ 2 := by
          have : ∑ i : Fin m, relu (z₀ i) ^ 2 = euclNorm (reluVec z₀) ^ 2 := by
            rw [euclNorm_sq]
            exact Finset.sum_congr rfl fun i _ ↦ by rw [reluVec_apply]
          rw [this]; dsimp [u₀]; field_simp [hs.ne']
        have hscale_sq : (c ^ 2 - 1) * (u₀ * s) ^ 2 = (r ^ 2 - u₀ ^ 2) * s ^ 2 := by
          dsimp [c]; field_simp [hu₀_pos.ne']
        have hz₀_sq : euclNorm z₀ ^ 2 ≤ (R - 2 * δ) ^ 2 * s ^ 2 :=
          by nlinarith only [euclNorm_nonneg z₀, hz₀_norm]
        have hru_sq : r ^ 2 - u₀ ^ 2 ≤ δ * (2 * R - 3 * δ) := by
          have h1 : r + u₀ ≤ 2 * R - 3 * δ := by linarith
          nlinarith only [hr_sub_u₀, h1, hr_gt_u₀, hu₀_nn]
        have hbase : (R - 2 * δ) ^ 2 + δ * (2 * R - 3 * δ) ≤ R ^ 2 := by
          nlinarith only [hδ, h2δ]
        have hpoly : ((R - 2 * δ) ^ 2 + δ * (2 * R - 3 * δ)) * s ^ 2 ≤ (R * s) ^ 2 := by
          calc ((R - 2 * δ) ^ 2 + δ * (2 * R - 3 * δ)) * s ^ 2
              ≤ R ^ 2 * s ^ 2 := mul_le_mul_of_nonneg_right hbase (sq_nonneg s)
            _ = (R * s) ^ 2 := by ring
        rw [hrv_sq, hscale_sq]
        have hmul : (r ^ 2 - u₀ ^ 2) * s ^ 2 ≤ δ * (2 * R - 3 * δ) * s ^ 2 :=
          mul_le_mul_of_nonneg_right hru_sq (sq_nonneg s)
        linarith [hz₀_sq, hmul, hpoly]
      exact le_of_pow_le_pow_left₀ two_ne_zero (mul_pos hR_pos hs).le hsq
    have hrv_diff : euclNorm (reluVec z' - reluVec z) ≤ 2 * δ * s := by
      have hrew : reluVec z' - reluVec z = (r / u - 1) • reluVec z := by
        rw [hz'_relu, hrv₀, smul_smul, sub_smul, one_smul]
        congr 1
        dsimp [c]; rw [hu₀_eq]; field_simp [ht_pos.ne', hu_pos.ne']
      rw [hrew, euclNorm_smul]
      calc |r / u - 1| * euclNorm (reluVec z)
          = |r / u - 1| * (u * s) := by dsimp [u]; field_simp [hs.ne']
        _ = (|r / u - 1| * |u|) * s := by rw [abs_of_pos hu_pos]; ring
        _ = |r - u| * s := by
            rw [← abs_mul]; congr 2; field_simp [hu_pos.ne']
        _ ≤ 2 * δ * s := mul_le_mul_of_nonneg_right hr_sub_u_abs hs.le
    exact ⟨k, z', hr_ge, hr_le, hz'_norm, hz'_relu_norm, hz'_z, hrv_diff⟩

/-- Primal counterpart of `fRdLifted2AtRBall`: ball-regularized 2-layer partially lifted primal
minimax objective `f̄_{rp}^{ball}(𝒜_{1:2}; R)` at unscaled active radius `‖max(z, 0)‖₂ = R`. -/
noncomputable def fRpLifted2AtRBall (mode : InjectivityMode) (R₁ R₂ : ℝ) {n m₁ m₂ : ℕ}
    (A₁ : Matrix (Fin m₁) (Fin n) ℝ) (A₂ : Matrix (Fin m₂) (Fin m₁) ℝ) (R : ℝ) : ℝ :=
  sInf {v : ℝ | ∃ (x : Fin n → ℝ) (z : Fin m₁ → ℝ) (t : Fin m₂ → ℝ),
    euclNorm x = 1 ∧ euclNorm z ≤ R₁ * √(n : ℝ) ∧ euclNorm t ≤ R₂ * (n : ℝ) ∧
    euclNorm (reluVec z) = R ∧ fInj mode n t < 0 ∧
    v = sSup {w : ℝ | ∃ (y₁ : Fin m₁ → ℝ) (y₂ : Fin m₂ → ℝ),
      euclNorm y₁ = 1 ∧ euclNorm y₂ = (√(n : ℝ))⁻¹ ∧
      w = phiRp2 A₁ A₂ x z t y₁ y₂}}

theorem fRpLifted2AtRBall_def (mode : InjectivityMode) (R₁ R₂ : ℝ) {n m₁ m₂ : ℕ}
    (A₁ : Matrix (Fin m₁) (Fin n) ℝ) (A₂ : Matrix (Fin m₂) (Fin m₁) ℝ) (R : ℝ) :
    fRpLifted2AtRBall mode R₁ R₂ A₁ A₂ R =
      sInf {v : ℝ | ∃ (x : Fin n → ℝ) (z : Fin m₁ → ℝ) (t : Fin m₂ → ℝ),
        euclNorm x = 1 ∧ euclNorm z ≤ R₁ * √(n : ℝ) ∧ euclNorm t ≤ R₂ * (n : ℝ) ∧
        euclNorm (reluVec z) = R ∧ fInj mode n t < 0 ∧
        v = sSup {w : ℝ | ∃ (y₁ : Fin m₁ → ℝ) (y₂ : Fin m₂ → ℝ),
          euclNorm y₁ = 1 ∧ euclNorm y₂ = (√(n : ℝ))⁻¹ ∧
          w = phiRp2 A₁ A₂ x z t y₁ y₂}} := by
  unfold fRpLifted2AtRBall; rfl

/-- Constant-active-radius (`‖max(z, 0)‖₂ = R`) slice of `outerSet2` for lifted Gordon
comparison. -/
def sliceSet2 (mode : InjectivityMode) (R₁ R₂ : ℝ) (n m₁ m₂ : ℕ) (R : ℝ) :
    Set ((Fin n → ℝ) × (Fin m₁ → ℝ) × (Fin m₂ → ℝ)) :=
  {p | euclNorm p.1 = 1 ∧ euclNorm p.2.1 ≤ R₁ * √(n : ℝ) ∧
    euclNorm p.2.2 ≤ R₂ * (n : ℝ) ∧ euclNorm (reluVec p.2.1) = R ∧ fInj mode n p.2.2 < 0}

theorem mem_sliceSet2_iff (mode : InjectivityMode) (R₁ R₂ : ℝ) (n m₁ m₂ : ℕ) (R : ℝ)
    (p : (Fin n → ℝ) × (Fin m₁ → ℝ) × (Fin m₂ → ℝ)) :
    p ∈ sliceSet2 mode R₁ R₂ n m₁ m₂ R ↔
      euclNorm p.1 = 1 ∧ euclNorm p.2.1 ≤ R₁ * √(n : ℝ) ∧
        euclNorm p.2.2 ≤ R₂ * (n : ℝ) ∧ euclNorm (reluVec p.2.1) = R ∧ fInj mode n p.2.2 < 0 := by
  unfold sliceSet2; rfl

/-- Compactness and nonemptiness of `sliceSet2 mode R₁ R₂ n m₁ m₂ R` for `0 ≤ R ≤ R₁ * √n` and
`0 ≤ R₂`. -/
theorem slice2_compact_nonempty (mode : InjectivityMode) {R₁ R₂ R : ℝ}
    (n m₁ m₂ : ℕ) [NeZero n] [NeZero m₁] [NeZero m₂]
    (hR_nn : 0 ≤ R) (hR_le : R ≤ R₁ * √(n : ℝ)) (hR₂ : 0 ≤ R₂) :
    CompactSpace ↥(sliceSet2 mode R₁ R₂ n m₁ m₂ R) ∧
      Nonempty ↥(sliceSet2 mode R₁ R₂ n m₁ m₂ R) := by
  have hsub : sliceSet2 mode R₁ R₂ n m₁ m₂ R =
      outerSet2 mode R₁ R₂ n m₁ m₂ ∩ {p | euclNorm (reluVec p.2.1) = R} := by
    ext p
    rw [Set.mem_inter_iff, mem_sliceSet2_iff, mem_outerSet2_iff]
    simp only [Set.mem_ofPred_eq]; tauto
  obtain ⟨hcomp_out, -, -, -⟩ := outer2_compact_nonempty mode
    (by
      by_contra! hR₁
      have hpos : R₁ * √(n : ℝ) < 0 :=
        mul_neg_of_neg_of_pos hR₁ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos n)))
      linarith) hR₂ n m₁ m₂
  have hclosed_slice : IsClosed {p : (Fin n → ℝ) × (Fin m₁ → ℝ) × (Fin m₂ → ℝ) |
      euclNorm (reluVec p.2.1) = R} :=
    isClosed_eq ((continuous_euclNorm m₁).comp
      ((continuous_reluVec m₁).comp (continuous_fst.comp continuous_snd))) continuous_const
  have hcomp_slice : IsCompact (sliceSet2 mode R₁ R₂ n m₁ m₂ R) := by
    rw [hsub]
    exact (isCompact_iff_compactSpace.mpr hcomp_out).inter_right hclosed_slice
  let x₀ : Fin n → ℝ := Pi.single 0 1
  let z₀ : Fin m₁ → ℝ := R • Pi.single 0 1
  let t₀ : Fin m₂ → ℝ := 0
  have hx₀ : euclNorm x₀ = 1 := by simpa [x₀] using euclNorm_single_eq zero_le_one (d := n)
  have hz₀ : euclNorm z₀ = R := by simpa [z₀] using euclNorm_single_eq hR_nn (d := m₁)
  have hrv : reluVec z₀ = z₀ := by
    ext i; rw [reluVec_apply, relu_of_nonneg]
    by_cases hi : i = 0
    · subst hi; simp [z₀, hR_nn]
    · simp [z₀, Pi.single_eq_of_ne hi]
  have hne : (sliceSet2 mode R₁ R₂ n m₁ m₂ R).Nonempty :=
    ⟨(x₀, z₀, t₀), hx₀, hz₀.le.trans hR_le, by rw [euclNorm_zero]; positivity,
      by rw [hrv, hz₀], fInj_zero_lt_zero mode n m₂⟩
  exact ⟨isCompact_iff_compactSpace.mp hcomp_slice, hne.to_subtype⟩

/-- Nonnegativity `0 ≤ fRpLifted2AtRBall mode R₁ R₂ A₁ A₂ R` for `n, m₁, m₂ ≥ 1`. -/
theorem fRpLifted2AtRBall_nonneg (mode : InjectivityMode) {R₁ R₂ R : ℝ}
    {n m₁ m₂ : ℕ} [NeZero n] [NeZero m₁] [NeZero m₂]
    (hR_nn : 0 ≤ R) (hR_le : R ≤ R₁ * √(n : ℝ)) (hR₂ : 0 ≤ R₂)
    (A₁ : Matrix (Fin m₁) (Fin n) ℝ) (A₂ : Matrix (Fin m₂) (Fin m₁) ℝ) :
    0 ≤ fRpLifted2AtRBall mode R₁ R₂ A₁ A₂ R := by
  obtain ⟨_, ⟨⟨⟨x₀, z₀, t₀⟩, hx₀, hz₀, ht₀, hrz₀, hfi₀⟩⟩⟩ :=
    slice2_compact_nonempty mode n m₁ m₂ hR_nn hR_le hR₂
  rw [fRpLifted2AtRBall_def]
  refine le_csInf ⟨_, x₀, z₀, t₀, hx₀, hz₀, ht₀, hrz₀, hfi₀, rfl⟩ ?_
  rintro v ⟨x, z, t, _, _, _, _, _, rfl⟩
  rw [sSup_phiRp2_eq]
  exact add_nonneg (euclNorm_nonneg _) (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
    (euclNorm_nonneg _))

end

private lemma fRpLifted2AtRBall_eq_iInf_iSup (mode : InjectivityMode) (R₁ R₂ : ℝ)
    {n m₁ m₂ : ℕ} (A₁ : Matrix (Fin m₁) (Fin n) ℝ) (A₂ : Matrix (Fin m₂) (Fin m₁) ℝ) (R : ℝ) :
    fRpLifted2AtRBall mode R₁ R₂ A₁ A₂ R =
      ⨅ p : ↥(sliceSet2 mode R₁ R₂ n m₁ m₂ R), ⨆ q : ↥(innerSet2 n m₁ m₂),
        phiRp2 A₁ A₂ p.1.1 p.1.2.1 p.1.2.2 q.1.1 q.1.2 := by
  rw [fRpLifted2AtRBall_def]
  rw [← sInf_sSup_subtype_eq (sliceSet2 mode R₁ R₂ n m₁ m₂ R) (innerSet2 n m₁ m₂)
    (fun p q ↦ phiRp2 A₁ A₂ p.1 p.2.1 p.2.2 q.1 q.2)]
  congr 1; ext v
  simp only [Set.mem_ofPred_eq, Prod.exists, mem_sliceSet2_iff, mem_innerSet2_iff, and_assoc]

private lemma fRdLifted2AtRBall_eq_iInf_iSup (mode : InjectivityMode) (R₁ R₂ : ℝ)
    {n m₁ m₂ : ℕ} (G : GaussianDual2 n m₁ m₂) (R : ℝ) :
    fRdLifted2AtRBall mode R₁ R₂ G R =
      ⨅ p : ↥(sliceSet2 mode R₁ R₂ n m₁ m₂ R), ⨆ q : ↥(innerSet2 n m₁ m₂),
        phiRd2 G p.1.1 p.1.2.1 p.1.2.2 q.1.1 q.1.2 := by
  rw [fRdLifted2AtRBall_def]
  rw [← sInf_sSup_subtype_eq (sliceSet2 mode R₁ R₂ n m₁ m₂ R) (innerSet2 n m₁ m₂)
    (fun p q ↦ phiRd2 G p.1 p.2.1 p.2.2 q.1 q.2)]
  congr 1; ext v
  simp only [Set.mem_ofPred_eq, Prod.exists, mem_sliceSet2_iff, mem_innerSet2_iff, and_assoc]

private lemma fRpLifted2AtRBall_primal2MeasEquiv_eq (mode : InjectivityMode) (R₁ R₂ : ℝ)
    {n m₁ m₂ : ℕ} (R : ℝ) (g : Primal2Idx n m₁ m₂ → ℝ) :
    fRpLifted2AtRBall mode R₁ R₂
        (primal2MeasEquiv n m₁ m₂ g).1 (primal2MeasEquiv n m₁ m₂ g).2 R =
      (1 : ℝ) * ⨅ p : ↥(sliceSet2 mode R₁ R₂ n m₁ m₂ R), ⨆ q : ↥(innerSet2 n m₁ m₂),
        ((∑ a, Sum.elim (layer1PrimalCoeff p.1.1 q.1.1)
            (layerReluPrimalCoeff (reluVec p.1.2.1) q.1.2) a * g a) +
          (-(∑ i, q.1.1 i * p.1.2.1 i) - ∑ j, q.1.2 j * p.1.2.2 j)) := by
  rw [one_mul, primal2MeasEquiv_apply, fRpLifted2AtRBall_eq_iInf_iSup]
  exact iInf_congr fun p ↦ iSup_congr fun q ↦ phiRp2_primal2OfFlat_eq p.1 q.1 g

private lemma fRdLifted2AtRBall_dual2MeasEquiv_eq (mode : InjectivityMode) (R₁ R₂ : ℝ)
    {n m₁ m₂ : ℕ} (R : ℝ) (h : Dual2Idx n m₁ m₂ → ℝ) :
    fRdLifted2AtRBall mode R₁ R₂ (dual2MeasEquiv n m₁ m₂ h) R =
      (1 : ℝ) * ⨅ p : ↥(sliceSet2 mode R₁ R₂ n m₁ m₂ R), ⨆ q : ↥(innerSet2 n m₁ m₂),
        ((∑ b, Sum.elim (layer1DualCoeff p.1.1 q.1.1)
            (layerReluDualCoeff (√(n : ℝ))⁻¹ (reluVec p.1.2.1) q.1.2) b * h b) +
          (-(∑ i, q.1.1 i * p.1.2.1 i) - ∑ j, q.1.2 j * p.1.2.2 j)) := by
  rw [one_mul, dual2MeasEquiv_apply, fRdLifted2AtRBall_eq_iInf_iSup]
  exact iInf_congr fun p ↦ iSup_congr fun q ↦ phiRd2_dual2OfFlat_eq p.1 q.1 h

private lemma slice2_gordon_hypotheses (mode : InjectivityMode) {R₁ R₂ r : ℝ}
    (n m₁ m₂ : ℕ) [NeZero n] :
    let X := ↥(sliceSet2 mode R₁ R₂ n m₁ m₂ (r * √(n : ℝ)))
    let Y := ↥(innerSet2 n m₁ m₂)
    let A : X → Y → Primal2Idx n m₁ m₂ → ℝ := fun p q ↦
      Sum.elim (layer1PrimalCoeff p.1.1 q.1.1) (layerReluPrimalCoeff (reluVec p.1.2.1) q.1.2)
    let B : X → Y → Dual2Idx n m₁ m₂ → ℝ := fun p q ↦
      Sum.elim (layer1DualCoeff p.1.1 q.1.1)
        (layerReluDualCoeff (√(n : ℝ))⁻¹ (reluVec p.1.2.1) q.1.2)
    let d : X → Y → ℝ := fun p q ↦
      -(∑ i : Fin m₁, q.1.1 i * p.1.2.1 i) - (∑ j : Fin m₂, q.1.2 j * p.1.2.2 j)
    (∀ a, Continuous (Function.uncurry fun p q ↦ A p q a)) ∧
      (∀ b, Continuous (Function.uncurry fun p q ↦ B p q b)) ∧
      Continuous (Function.uncurry d) ∧
      (∀ p x' : X, ∀ q y' : Y,
        (∑ b, B p q b * B x' y' b) - (∑ a, A p q a * A x' y' a) ≤ 1 + r ^ 2) ∧
      (∀ p : X, ∀ q : Y, 1 + r ^ 2 ≤ (∑ b, B p q b ^ 2) - (∑ a, A p q a ^ 2)) ∧
      (∀ p : X, ∀ q q' : Y, ∑ b, (B p q b - B p q' b) ^ 2 ≤ ∑ a, (A p q a - A p q' a) ^ 2) ∧
      (∀ p : X, ∀ q : Y, ∑ a, A p q a ^ 2 ≤ 1 + r ^ 2) ∧
      (∀ p : X, ∀ q : Y, ∑ b, B p q b ^ 2 ≤ 2 + 2 * r ^ 2) := by
  intro X Y A B d
  have hcr := continuous_reluVec m₁; have hcn := continuous_euclNorm m₁
  have hp1 : Continuous (fun pq : X × Y ↦ pq.1.1.1) :=
    continuous_fst.comp (continuous_subtype_val.comp continuous_fst)
  have hp21 : Continuous (fun pq : X × Y ↦ pq.1.1.2.1) :=
    continuous_fst.comp (continuous_snd.comp (continuous_subtype_val.comp continuous_fst))
  have hp22 : Continuous (fun pq : X × Y ↦ pq.1.1.2.2) :=
    continuous_snd.comp (continuous_snd.comp (continuous_subtype_val.comp continuous_fst))
  have hq1 : Continuous (fun pq : X × Y ↦ pq.2.1.1) :=
    continuous_fst.comp (continuous_subtype_val.comp continuous_snd)
  have hq2 : Continuous (fun pq : X × Y ↦ pq.2.1.2) :=
    continuous_snd.comp (continuous_subtype_val.comp continuous_snd)
  have hp : ∀ p : X, euclNorm p.1.1 = 1 ∧ euclNorm p.1.2.1 ≤ R₁ * √(n : ℝ) ∧
      euclNorm p.1.2.2 ≤ R₂ * (n : ℝ) ∧ euclNorm (reluVec p.1.2.1) = r * √(n : ℝ) ∧
      fInj mode n p.1.2.2 < 0 :=
    fun p ↦ (mem_sliceSet2_iff mode R₁ R₂ n m₁ m₂ (r * √(n : ℝ)) p.1).mp p.2
  have hq : ∀ q : Y, euclNorm q.1.1 = 1 ∧ euclNorm q.1.2 = (√(n : ℝ))⁻¹ :=
    fun q ↦ (mem_innerSet2_iff n m₁ m₂ q.1).mp q.2
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hsq_r : ∀ p : X, (√(n : ℝ))⁻¹ ^ 2 * euclNorm (reluVec p.1.2.1) ^ 2 = r ^ 2 := fun p ↦ by
    rw [(hp p).2.2.2.1, mul_pow, inv_pow, Real.sq_sqrt hn_pos.le]; field_simp [hn_pos.ne']
  have hprod_r : ∀ p x' : X,
      (√(n : ℝ))⁻¹ ^ 2 * euclNorm (reluVec p.1.2.1) * euclNorm (reluVec x'.1.2.1) = r ^ 2 :=
    fun p x' ↦ by
      rw [(hp p).2.2.2.1, (hp x').2.2.2.1]
      calc (√(n : ℝ))⁻¹ ^ 2 * (r * √(n : ℝ)) * (r * √(n : ℝ))
          = r ^ 2 * ((√(n : ℝ))⁻¹ * √(n : ℝ)) ^ 2 := by ring
        _ = r ^ 2 := by rw [inv_mul_cancel₀ (Real.sqrt_pos.mpr hn_pos).ne', one_pow, mul_one]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (⟨i, a⟩ | ⟨j, i⟩)
    · simp only [A, Sum.elim_inl, layer1PrimalCoeff_apply]
      exact ((continuous_apply i).comp hq1).mul ((continuous_apply a).comp hp1)
    · simp only [A, Sum.elim_inr, layerReluPrimalCoeff_apply]
      exact ((continuous_apply j).comp hq2).mul (((continuous_apply i).comp hcr).comp hp21)
  · rintro ((i | a) | (j | i))
    · simp only [B, Sum.elim_inl, layer1DualCoeff_def]; exact (continuous_apply i).comp hq1
    · simp only [B, Sum.elim_inl, layer1DualCoeff_def]; exact (continuous_apply a).comp hp1
    · simp only [B, Sum.elim_inr, layerReluDualCoeff_def]
      exact ((hcn.comp hcr).comp hp21).mul ((continuous_apply j).comp hq2)
    · simp only [B, Sum.elim_inr, layerReluDualCoeff_def]
      exact continuous_const.mul (((continuous_apply i).comp hcr).comp hp21)
  · have h1 : Continuous (fun pq : X × Y ↦ ∑ i : Fin m₁, pq.2.1.1 i * pq.1.1.2.1 i) :=
      continuous_finsetSum _ fun i _ ↦
        ((continuous_apply i).comp hq1).mul ((continuous_apply i).comp hp21)
    have h2 : Continuous (fun pq : X × Y ↦ ∑ j : Fin m₂, pq.2.1.2 j * pq.1.1.2.2 j) :=
      continuous_finsetSum _ fun j _ ↦
        ((continuous_apply j).comp hq2).mul ((continuous_apply j).comp hp22)
    exact h1.neg.sub h2
  · intro p x' q y'; dsimp only [A, B]
    rw [Fintype.sum_sum_type (f := fun b : Dual2Idx n m₁ m₂ ↦ _),
      Fintype.sum_sum_type (f := fun a : Primal2Idx n m₁ m₂ ↦ _)]
    simp only [Sum.elim_inl, Sum.elim_inr]
    have h1 := layer1_cov_sub_le (hp p).1 (hp x').1 (hq q).1 (hq y').1
    have h2 := layerRelu_cov_sub_le (reluVec p.1.2.1) (reluVec x'.1.2.1) (hq q).2 (hq y').2
    rw [hprod_r p x'] at h2; linarith
  · intro p q; dsimp only [A, B]
    rw [Fintype.sum_sum_type (f := fun b : Dual2Idx n m₁ m₂ ↦ _),
      Fintype.sum_sum_type (f := fun a : Primal2Idx n m₁ m₂ ↦ _)]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [layer1_primal_var_eq (hp p).1 (hq q).1, layerRelu_primal_var_eq _ (hq q).2,
      layer1_dual_var_eq (hp p).1 (hq q).1, layerRelu_dual_var_eq _ (hq q).2,
      mul_assoc 2 _ _, hsq_r p]; linarith
  · intro p q q'; dsimp only [A, B]
    rw [Fintype.sum_sum_type (f := fun b : Dual2Idx n m₁ m₂ ↦ _),
      Fintype.sum_sum_type (f := fun a : Primal2Idx n m₁ m₂ ↦ _)]
    simp only [Sum.elim_inl, Sum.elim_inr]
    linarith [layer1_increment_sub_eq_zero_of_eq (hp p).1 (hq q).1 (hq q').1,
      layerRelu_increment_sub_eq_zero_of_eq (reluVec p.1.2.1) (hq q).2 (hq q').2]
  · intro p q; dsimp only [A]
    rw [Fintype.sum_sum_type (f := fun a : Primal2Idx n m₁ m₂ ↦ _)]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [layer1_primal_var_eq (hp p).1 (hq q).1, layerRelu_primal_var_eq _ (hq q).2, hsq_r p]
  · intro p q; dsimp only [B]
    rw [Fintype.sum_sum_type (f := fun b : Dual2Idx n m₁ m₂ ↦ _)]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [layer1_dual_var_eq (hp p).1 (hq q).1, layerRelu_dual_var_eq _ (hq q).2,
      mul_assoc 2 _ _, hsq_r p]

public section

/-! ### Part 2: Lifted Gordon Comparison and Finite-`n` Probability Bounds -/

/-- Measurability of `A ↦ fRpLifted2AtRBall mode R₁ R₂ A.1 A.2 (r * √n)`. -/
theorem measurable_fRpLifted2AtRBall (mode : InjectivityMode) {R₁ R₂ r : ℝ}
    (hr : 0 ≤ r) (hrR₁ : r ≤ R₁) (hR₂ : 0 ≤ R₂) (n m₁ m₂ : ℕ) [NeZero n] [NeZero m₁] [NeZero m₂] :
    Measurable (fun A : Matrix (Fin m₁) (Fin n) ℝ × Matrix (Fin m₂) (Fin m₁) ℝ ↦
      fRpLifted2AtRBall mode R₁ R₂ A.1 A.2 (r * √(n : ℝ))) := by
  have hr_le : r * √(n : ℝ) ≤ R₁ * √(n : ℝ) := mul_le_mul_of_nonneg_right hrR₁ (Real.sqrt_nonneg _)
  obtain ⟨_, _⟩ := slice2_compact_nonempty mode n m₁ m₂
    (mul_nonneg hr (Real.sqrt_nonneg _)) hr_le hR₂
  obtain ⟨_, _⟩ := inner2_compact_nonempty n m₁ m₂
  obtain ⟨_, _, hdc, _, _, _, hAbnd, _⟩ :=
    slice2_gordon_hypotheses mode (R₁ := R₁) (R₂ := R₂) n m₁ m₂
  refine measurable_of_flat_equiv (primal2MeasEquiv n m₁ m₂) ?_
  have hc := continuous_scaled_iInf_iSup_flat _ _ hdc zero_le_one (by positivity) hAbnd
  have hfn : ((fun A : Matrix (Fin m₁) (Fin n) ℝ × Matrix (Fin m₂) (Fin m₁) ℝ ↦
        fRpLifted2AtRBall mode R₁ R₂ A.1 A.2 (r * √(n : ℝ))) ∘ ⇑(primal2MeasEquiv n m₁ m₂)) =
      fun g : Primal2Idx n m₁ m₂ → ℝ ↦ (1 : ℝ) *
        ⨅ p : ↥(sliceSet2 mode R₁ R₂ n m₁ m₂ (r * √(n : ℝ))), ⨆ q : ↥(innerSet2 n m₁ m₂),
          ((∑ a, Sum.elim (layer1PrimalCoeff p.1.1 q.1.1)
              (layerReluPrimalCoeff (reluVec p.1.2.1) q.1.2) a * g a) +
            (-(∑ i, q.1.1 i * p.1.2.1 i) - ∑ j, q.1.2 j * p.1.2.2 j)) :=
    funext (fRpLifted2AtRBall_primal2MeasEquiv_eq mode R₁ R₂ (r * √(n : ℝ)))
  rw [hfn]; exact hc

/-- Lipschitz property of `G ↦ fRdLifted2AtRBall mode R₁ R₂ G (r * √n)` on flat coordinates. -/
theorem lipschitzWith_fRdLifted2AtRBall (mode : InjectivityMode) {R₁ R₂ r : ℝ}
    (hr : 0 ≤ r) (hrR₁ : r ≤ R₁) (hR₂ : 0 ≤ R₂) (n m₁ m₂ : ℕ) [NeZero n] [NeZero m₁] [NeZero m₂] :
    LipschitzWith (⟨1 * √(2 + 2 * r ^ 2), by positivity⟩ : ℝ≥0)
      (fun u : EuclideanSpace ℝ (Dual2Idx n m₁ m₂) ↦
        fRdLifted2AtRBall mode R₁ R₂ (dual2OfFlat u.ofLp) (r * √(n : ℝ))) := by
  have hr_le : r * √(n : ℝ) ≤ R₁ * √(n : ℝ) := mul_le_mul_of_nonneg_right hrR₁ (Real.sqrt_nonneg _)
  obtain ⟨_, _⟩ := slice2_compact_nonempty mode n m₁ m₂
    (mul_nonneg hr (Real.sqrt_nonneg _)) hr_le hR₂
  obtain ⟨_, _⟩ := inner2_compact_nonempty n m₁ m₂
  obtain ⟨_, _, hdc, _, _, _, _, hBbnd⟩ :=
    slice2_gordon_hypotheses mode (R₁ := R₁) (R₂ := R₂) n m₁ m₂
  have hlip := lipschitzWith_iInf_iSup_linear _ _ hdc zero_le_one (by positivity) hBbnd
  have hfn : (fun u : EuclideanSpace ℝ (Dual2Idx n m₁ m₂) ↦
      fRdLifted2AtRBall mode R₁ R₂ (dual2OfFlat u.ofLp) (r * √(n : ℝ))) =
      fun u ↦ (1 : ℝ) * ⨅ p : ↥(sliceSet2 mode R₁ R₂ n m₁ m₂ (r * √(n : ℝ))),
        ⨆ q : ↥(innerSet2 n m₁ m₂), ((∑ b, Sum.elim (layer1DualCoeff p.1.1 q.1.1)
          (layerReluDualCoeff (√(n : ℝ))⁻¹ (reluVec p.1.2.1) q.1.2) b * u.ofLp b) +
          (-(∑ i, q.1.1 i * p.1.2.1 i) - ∑ j, q.1.2 j * p.1.2.2 j)) :=
    funext fun u ↦ by
      rw [← dual2MeasEquiv_apply u.ofLp, fRdLifted2AtRBall_dual2MeasEquiv_eq]
  simpa only [hfn] using hlip

/-- Integrability and strict positivity of the lifted dual MGF in `liftedDualPot2`. -/
theorem integrable_exp_neg_fRdLifted2AtRBall (mode : InjectivityMode) {R₁ R₂ c₃ r : ℝ}
    (hr : 0 ≤ r) (hrR₁ : r ≤ R₁) (hR₂ : 0 ≤ R₂) (n m₁ m₂ : ℕ) [NeZero n] [NeZero m₁] [NeZero m₂] :
    Integrable
        (fun G : GaussianDual2 n m₁ m₂ ↦
          Real.exp (-c₃ * √(n : ℝ) * fRdLifted2AtRBall mode R₁ R₂ G (r * √(n : ℝ))))
        (gaussianDual2Measure n m₁ m₂) ∧
      0 < ∫ G : GaussianDual2 n m₁ m₂,
          Real.exp (-c₃ * √(n : ℝ) * fRdLifted2AtRBall mode R₁ R₂ G (r * √(n : ℝ)))
        ∂(gaussianDual2Measure n m₁ m₂) := by
  let μf : Measure (Dual2Idx n m₁ m₂ → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
  let f : (Dual2Idx n m₁ m₂ → ℝ) → ℝ :=
    fun h ↦ fRdLifted2AtRBall mode R₁ R₂ (dual2OfFlat h) (r * √(n : ℝ))
  have hlip : LipschitzWith (⟨1 * √(2 + 2 * r ^ 2), by positivity⟩ : ℝ≥0)
      (fun u : EuclideanSpace ℝ (Dual2Idx n m₁ m₂) ↦ f u.ofLp) :=
    lipschitzWith_fRdLifted2AtRBall mode (R₁ := R₁) (R₂ := R₂) hr hrR₁ hR₂ n m₁ m₂
  have hsub := (hasSubgaussianMGF_pi_gaussianReal_sub_integral_of_lipschitzWith hlip).neg
  let c : ℝ := c₃ * √(n : ℝ)
  have hint_mgf := hsub.integrable_exp_mul c
  have hint_flat : Integrable (fun h ↦ Real.exp (-c * f h)) μf := by
    have hshift : (fun h ↦ Real.exp (-c * f h)) =
        fun h ↦ Real.exp (-c * ∫ y, f y ∂μf) * Real.exp (c * -(f h - ∫ y, f y ∂μf)) := by
      ext h; rw [← Real.exp_add]; congr 1; ring
    rw [hshift]; exact hint_mgf.const_mul _
  have hmpD := measurePreserving_dual2MeasEquiv n m₁ m₂
  have hmeas_G : Measurable (fun G : GaussianDual2 n m₁ m₂ ↦
      Real.exp (-c * fRdLifted2AtRBall mode R₁ R₂ G (r * √(n : ℝ)))) :=
    Real.continuous_exp.measurable.comp (measurable_const.mul
      (measurable_of_flat_equiv (dual2MeasEquiv n m₁ m₂) (by
        have heq : ((fun G : GaussianDual2 n m₁ m₂ ↦
            fRdLifted2AtRBall mode R₁ R₂ G (r * √(n : ℝ))) ∘ ⇑(dual2MeasEquiv n m₁ m₂)) = f :=
          funext fun h ↦ congrArg (fun G ↦ fRdLifted2AtRBall mode R₁ R₂ G (r * √(n : ℝ)))
            (dual2MeasEquiv_apply h)
        rw [heq]; exact hlip.continuous.comp (PiLp.continuous_toLp 2 _))))
  have hint_G : Integrable
      (fun G : GaussianDual2 n m₁ m₂ ↦
        Real.exp (-c * fRdLifted2AtRBall mode R₁ R₂ G (r * √(n : ℝ))))
      (gaussianDual2Measure n m₁ m₂) := by
    refine (hmpD.integrable_comp_emb (dual2MeasEquiv n m₁ m₂).measurableEmbedding).mp ?_
    refine hint_flat.congr (Eventually.of_forall fun h ↦ ?_)
    dsimp [Function.comp_def, f]; rw [dual2MeasEquiv_apply]
  have hint_G' : Integrable
      (fun G : GaussianDual2 n m₁ m₂ ↦
        Real.exp (-c₃ * √(n : ℝ) * fRdLifted2AtRBall mode R₁ R₂ G (r * √(n : ℝ))))
      (gaussianDual2Measure n m₁ m₂) := by
    simpa [c, mul_assoc] using hint_G
  refine ⟨hint_G', ?_⟩
  refine (integral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) hint_G').mpr ?_
  have hsupp : Function.support (fun G : GaussianDual2 n m₁ m₂ ↦
      Real.exp (-c₃ * √(n : ℝ) * fRdLifted2AtRBall mode R₁ R₂ G (r * √(n : ℝ)))) = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun _ ↦ (Real.exp_pos _).ne'
  rw [hsupp]; simp

/-- **2-Layer Continuum Lifted Gordon MGF Comparison** (`(eq:plta16)`):
`𝔼[exp(-c₃ √n f̄_{rp}^{ball}(r √n))] ≤ exp(-c₃² n (1 + r²) / 2)
𝔼[exp(-c₃ √n f̄_{rd}^{ball}(r √n))]`. -/
theorem integral_exp_neg_fRpLifted2AtRBall_le (mode : InjectivityMode)
    {R₁ R₂ c₃ r : ℝ} (hc₃ : 0 ≤ c₃) (hr : 0 ≤ r) (hrR₁ : r ≤ R₁) (hR₂ : 0 ≤ R₂)
    (n m₁ m₂ : ℕ) [NeZero n] [NeZero m₁] [NeZero m₂] :
    ∫ A, Real.exp (-c₃ * √(n : ℝ) * fRpLifted2AtRBall mode R₁ R₂ A.1 A.2 (r * √(n : ℝ)))
        ∂((stdGaussianMatrix m₁ n).prod (stdGaussianMatrix m₂ m₁)) ≤
      Real.exp (-c₃ ^ 2 * (n : ℝ) * (1 + r ^ 2) / 2) *
        ∫ G, Real.exp (-c₃ * √(n : ℝ) * fRdLifted2AtRBall mode R₁ R₂ G (r * √(n : ℝ)))
          ∂(gaussianDual2Measure n m₁ m₂) := by
  have hr_le : r * √(n : ℝ) ≤ R₁ * √(n : ℝ) := mul_le_mul_of_nonneg_right hrR₁ (Real.sqrt_nonneg _)
  obtain ⟨_, _⟩ := slice2_compact_nonempty mode n m₁ m₂
    (mul_nonneg hr (Real.sqrt_nonneg _)) hr_le hR₂
  obtain ⟨_, _⟩ := inner2_compact_nonempty n m₁ m₂
  obtain ⟨hAc, hBc, hdc, hcov, hdiag, hrow, _, _⟩ :=
    slice2_gordon_hypotheses mode (R₁ := R₁) (R₂ := R₂) n m₁ m₂
  have hcmp := integral_exp_neg_scaled_le_mul_exp_of_gordon
    (primal2MeasEquiv n m₁ m₂) (dual2MeasEquiv n m₁ m₂)
    (measurePreserving_primal2MeasEquiv n m₁ m₂) (measurePreserving_dual2MeasEquiv n m₁ m₂)
    _ _ _ zero_le_one (1 + r ^ 2) (c₃ * √(n : ℝ)) (mul_nonneg hc₃ (Real.sqrt_nonneg _))
    (fun A ↦ fRpLifted2AtRBall mode R₁ R₂ A.1 A.2 (r * √(n : ℝ)))
    (fun G ↦ fRdLifted2AtRBall mode R₁ R₂ G (r * √(n : ℝ)))
    (fRpLifted2AtRBall_primal2MeasEquiv_eq mode R₁ R₂ (r * √(n : ℝ)))
    (fRdLifted2AtRBall_dual2MeasEquiv_eq mode R₁ R₂ (r * √(n : ℝ)))
    hAc hBc hdc hcov hdiag hrow
  have hpref : -(c₃ * √(n : ℝ) * 1) ^ 2 * (1 + r ^ 2) / 2 =
      -c₃ ^ 2 * (n : ℝ) * (1 + r ^ 2) / 2 := by
    rw [mul_one, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; ring
  have hexpP : (fun A : Matrix (Fin m₁) (Fin n) ℝ × Matrix (Fin m₂) (Fin m₁) ℝ ↦
      Real.exp (-(c₃ * √(n : ℝ)) * fRpLifted2AtRBall mode R₁ R₂ A.1 A.2 (r * √(n : ℝ)))) =
      fun A ↦ Real.exp (-c₃ * √(n : ℝ) * fRpLifted2AtRBall mode R₁ R₂ A.1 A.2 (r * √(n : ℝ))) := by
    ext A; congr 2; ring
  have hexpD : (fun G : GaussianDual2 n m₁ m₂ ↦
      Real.exp (-(c₃ * √(n : ℝ)) * fRdLifted2AtRBall mode R₁ R₂ G (r * √(n : ℝ)))) =
      fun G ↦ Real.exp (-c₃ * √(n : ℝ) * fRdLifted2AtRBall mode R₁ R₂ G (r * √(n : ℝ))) := by
    ext G; congr 2; ring
  rw [hpref, hexpP, hexpD] at hcmp
  exact hcmp

/-- Markov tail bound from `liftedDualPot2`: if `b ≤ liftedDualPot2 mode R₁ R₂ c₃ r m n`, then
`ℙ(f̄_{rp}^{ball}(r √n) ≤ a √n) ≤ exp(-c₃ (b - a) n)`. -/
theorem measureReal_fRpLifted2AtRBall_le_of_liftedDualPot2 (mode : InjectivityMode)
    {R₁ R₂ c₃ r a b : ℝ} {m : ℕ → Fin 3 → ℕ} {n : ℕ}
    (hn : 1 ≤ n) (hm0 : m n 0 = n) (hm1 : 0 < m n 1) (hm2 : 0 < m n 2)
    (hc₃ : 0 < c₃) (hr : 0 < r) (hrR₁ : r ≤ R₁) (hR₂ : 0 ≤ R₂)
    (hb : b ≤ liftedDualPot2 mode R₁ R₂ c₃ r m n) :
    ((stdGaussianMatrix (m n 1) (m n 0)).prod (stdGaussianMatrix (m n 2) (m n 1))).real
        {A | fRpLifted2AtRBall mode R₁ R₂ A.1 A.2 (r * √(n : ℝ)) ≤ a * √(n : ℝ)} ≤
      Real.exp (-c₃ * (b - a) * (n : ℝ)) := by
  have : NeZero (m n 0) := ⟨by rw [hm0]; exact Nat.pos_iff_ne_zero.mp hn⟩
  have : NeZero (m n 1) := ⟨Nat.pos_iff_ne_zero.mp hm1⟩
  have : NeZero (m n 2) := ⟨Nat.pos_iff_ne_zero.mp hm2⟩
  have : NeZero n := ⟨Nat.pos_iff_ne_zero.mp hn⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let μP := (stdGaussianMatrix (m n 1) (m n 0)).prod (stdGaussianMatrix (m n 2) (m n 1))
  let F : Matrix (Fin (m n 1)) (Fin (m n 0)) ℝ ×
      Matrix (Fin (m n 2)) (Fin (m n 1)) ℝ → ℝ :=
    fun A ↦ Real.exp (-c₃ * √(n : ℝ) * fRpLifted2AtRBall mode R₁ R₂ A.1 A.2 (r * √(n : ℝ)))
  have hr_le0 : r * √(m n 0 : ℝ) ≤ R₁ * √(m n 0 : ℝ) :=
    mul_le_mul_of_nonneg_right hrR₁ (Real.sqrt_nonneg _)
  have hF_meas : Measurable F := by
    dsimp [F]
    refine Real.continuous_exp.measurable.comp (measurable_const.mul ?_)
    simpa only [hm0] using
      measurable_fRpLifted2AtRBall mode (R₁ := R₁) (R₂ := R₂) hr.le hrR₁ hR₂
        (m n 0) (m n 1) (m n 2)
  have hF_le1 : ∀ A, ‖F A‖ ≤ 1 := fun A ↦ by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    have hnn0 := fRpLifted2AtRBall_nonneg mode (R₁ := R₁) (R₂ := R₂)
      (mul_nonneg hr.le (Real.sqrt_nonneg _)) hr_le0 hR₂ A.1 A.2
    have hnn : 0 ≤ fRpLifted2AtRBall mode R₁ R₂ A.1 A.2 (r * √(n : ℝ)) := by
      rwa [show r * √(n : ℝ) = r * √(m n 0 : ℝ) by rw [hm0]]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc₃.le) (Real.sqrt_nonneg _)) hnn
  have hF_int : Integrable F μP :=
    Integrable.of_bound hF_meas.aestronglyMeasurable 1 (Eventually.of_forall hF_le1)
  let t := Real.exp (-c₃ * a * (n : ℝ))
  have ht_pos : 0 < t := Real.exp_pos _
  have hsub : {A | fRpLifted2AtRBall mode R₁ R₂ A.1 A.2 (r * √(n : ℝ)) ≤ a * √(n : ℝ)} ⊆
      {A | t ≤ F A} := fun A hA ↦ by
    simp only [Set.mem_ofPred_eq, F, t, Real.exp_le_exp] at hA ⊢
    calc -c₃ * a * (n : ℝ) = -c₃ * √(n : ℝ) * (a * √(n : ℝ)) := by
          conv_lhs =>
            rw [show (n : ℝ) = √(n : ℝ) * √(n : ℝ) from (Real.mul_self_sqrt hn_pos.le).symm]
          ring
      _ ≤ -c₃ * √(n : ℝ) * fRpLifted2AtRBall mode R₁ R₂ A.1 A.2 (r * √(n : ℝ)) :=
          mul_le_mul_of_nonpos_left hA
            (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc₃.le) (Real.sqrt_nonneg _))
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) hF_int t
  have hgordon := integral_exp_neg_fRpLifted2AtRBall_le mode (R₁ := R₁) (R₂ := R₂)
    hc₃.le hr.le hrR₁ hR₂ (m n 0) (m n 1) (m n 2)
  have hgordon' : ∫ A, F A ∂μP ≤
      Real.exp (-c₃ ^ 2 * (n : ℝ) * (1 + r ^ 2) / 2) *
        ∫ G, Real.exp (-c₃ * √(n : ℝ) * fRdLifted2AtRBall mode R₁ R₂ G (r * √(n : ℝ)))
          ∂(gaussianDual2Measure (m n 0) (m n 1) (m n 2)) := by
    simpa [F, μP, hm0] using hgordon
  have hD_pos := (integrable_exp_neg_fRdLifted2AtRBall mode (R₁ := R₁) (R₂ := R₂)
    (c₃ := c₃) hr.le hrR₁ hR₂ (m n 0) (m n 1) (m n 2)).2
  have hD_pos' : 0 < ∫ G, Real.exp (-c₃ * √(n : ℝ) *
      fRdLifted2AtRBall mode R₁ R₂ G (r * √(n : ℝ)))
      ∂(gaussianDual2Measure (m n 0) (m n 1) (m n 2)) := by
    simpa [hm0] using hD_pos
  have hlog_le : Real.log (∫ G, Real.exp (-c₃ * √(n : ℝ) *
      fRdLifted2AtRBall mode R₁ R₂ G (r * √(n : ℝ)))
      ∂(gaussianDual2Measure (m n 0) (m n 1) (m n 2))) ≤
      c₃ ^ 2 * (n : ℝ) * (1 + r ^ 2) / 2 - c₃ * b * (n : ℝ) := by
    rw [liftedDualPot2_def] at hb
    have hcn_pos : 0 < c₃ * (n : ℝ) := mul_pos hc₃ hn_pos
    have h1 : (c₃ * (n : ℝ))⁻¹ * Real.log (∫ G, Real.exp (-c₃ * √(n : ℝ) *
        fRdLifted2AtRBall mode R₁ R₂ G (r * √(n : ℝ)))
        ∂(gaussianDual2Measure (m n 0) (m n 1) (m n 2))) ≤ c₃ / 2 + c₃ / 2 * r ^ 2 - b := by
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hcn_pos.le
    rw [mul_inv_cancel_left₀ hcn_pos.ne'] at h2
    linarith [show c₃ * (n : ℝ) * (c₃ / 2 + c₃ / 2 * r ^ 2 - b) =
      c₃ ^ 2 * (n : ℝ) * (1 + r ^ 2) / 2 - c₃ * b * (n : ℝ) by ring]
  have hD_le : ∫ G, Real.exp (-c₃ * √(n : ℝ) * fRdLifted2AtRBall mode R₁ R₂ G (r * √(n : ℝ)))
      ∂(gaussianDual2Measure (m n 0) (m n 1) (m n 2)) ≤
      Real.exp (c₃ ^ 2 * (n : ℝ) * (1 + r ^ 2) / 2 - c₃ * b * (n : ℝ)) := by
    calc ∫ G, _ ∂_ = Real.exp (Real.log _) := (Real.exp_log hD_pos').symm
      _ ≤ Real.exp _ := Real.exp_le_exp.mpr hlog_le
  have hF_bound : ∫ A, F A ∂μP ≤ Real.exp (-c₃ * b * (n : ℝ)) := by
    calc ∫ A, F A ∂μP
        ≤ Real.exp (-c₃ ^ 2 * (n : ℝ) * (1 + r ^ 2) / 2) *
            Real.exp (c₃ ^ 2 * (n : ℝ) * (1 + r ^ 2) / 2 - c₃ * b * (n : ℝ)) :=
          hgordon'.trans (mul_le_mul_of_nonneg_left hD_le (Real.exp_pos _).le)
      _ = Real.exp (-c₃ * b * (n : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
  have hmeas_le : t * μP.real {A | fRpLifted2AtRBall mode R₁ R₂ A.1 A.2 (r * √(n : ℝ)) ≤
      a * √(n : ℝ)} ≤ Real.exp (-c₃ * b * (n : ℝ)) :=
    (mul_le_mul_of_nonneg_left (measureReal_mono hsub) ht_pos.le).trans (hmarkov.trans hF_bound)
  rw [← le_div_iff₀' ht_pos, div_eq_mul_inv, ← Real.exp_neg] at hmeas_le
  refine hmeas_le.trans_eq ?_
  rw [← Real.exp_add]; congr 1; ring

private lemma eventually_dims3_pos_lift {α₁ α₂ : ℝ} {m : ℕ → Fin 3 → ℕ}
    (hprop : IsProportionalRegime m ![1, α₁, α₂]) (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) :
    ∀ᶠ n : ℕ in atTop, 0 < m n 0 ∧ 0 < m n 1 ∧ 0 < m n 2 := by
  obtain ⟨hm0, _, hlim⟩ := (isProportionalRegime_iff m ![1, α₁, α₂]).mp hprop
  have hm1_ev : ∀ᶠ n : ℕ in atTop, 0 < m n 1 := by
    filter_upwards [(by simpa using hlim 1 :
        Tendsto (fun n ↦ (m n 1 : ℝ) / (n : ℝ)) atTop (nhds α₁)).eventually (lt_mem_nhds hα₁),
      Filter.eventually_ge_atTop 1] with n hn _
    by_contra h0; simp [Nat.eq_zero_of_not_pos h0] at hn
  have hm2_ev : ∀ᶠ n : ℕ in atTop, 0 < m n 2 := by
    filter_upwards [(by simpa using hlim 2 :
        Tendsto (fun n ↦ (m n 2 : ℝ) / (n : ℝ)) atTop (nhds α₂)).eventually (lt_mem_nhds hα₂),
      Filter.eventually_ge_atTop 1] with n hn _
    by_contra h0; simp [Nat.eq_zero_of_not_pos h0] at hn
  filter_upwards [Filter.eventually_ge_atTop 1, hm1_ev, hm2_ev] with n hn hm1 hm2
  exact ⟨by rw [hm0 n]; exact hn, hm1, hm2⟩

/-- **Unified Lifted Probability Bridge:** if `φ > 0` and `3 * φ / 4 ≤ liftedDualPot2` holds
eventually for each fixed `r ∈ (0, R₁]`, then `ℙ(φ / 4 < fRp2Ball) → 1` along the proportional
regime `m`. -/
theorem tendsto_measureReal_fRp2Ball_gt_of_liftedDualPot2 (mode : InjectivityMode)
    {α₁ α₂ R₁ R₂ c₃ φ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hc₃ : 0 < c₃)
    (hR₁ : 2 * (√α₁ + 1) < R₁) (hR₂ : 2 * R₁ * (√α₂ + √α₁) < R₂)
    {m : ℕ → Fin 3 → ℕ} (hprop : IsProportionalRegime m ![1, α₁, α₂])
    (hφ : 0 < φ)
    (hlift : ∀ r : ℝ, 0 < r → r ≤ R₁ →
      ∀ᶠ n : ℕ in atTop, 3 * φ / 4 ≤ liftedDualPot2 mode R₁ R₂ c₃ r m n) :
    Tendsto (fun n ↦ ((stdGaussianMatrix (m n 1) (m n 0)).prod
        (stdGaussianMatrix (m n 2) (m n 1))).real
      {A | φ / 4 < fRp2Ball mode R₁ R₂ A.1 A.2}) atTop (nhds 1) := by
  classical
  have hR₁_pos : 0 < R₁ := by nlinarith [Real.sqrt_nonneg α₁]
  have hR₂_pos : 0 < R₂ := by nlinarith [Real.sqrt_nonneg α₂, Real.sqrt_nonneg α₁]
  let B₂ : ℝ := R₂ / (2 * R₁)
  have hB₂_pos : 0 < B₂ := by positivity
  let δ : ℝ := min (R₁ / 4) (φ / (8 * (4 + 2 * B₂)))
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have h2δ : 2 * δ < R₁ := by
    have := min_le_left (R₁ / 4) (φ / (8 * (4 + 2 * B₂)))
    linarith
  have hδ_err : (4 + 2 * B₂) * δ ≤ φ / 8 := by
    have := min_le_right (R₁ / 4) (φ / (8 * (4 + 2 * B₂)))
    calc (4 + 2 * B₂) * δ ≤ (4 + 2 * B₂) * (φ / (8 * (4 + 2 * B₂))) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = φ / 8 := by field_simp [(show 0 < 4 + 2 * B₂ by positivity).ne']
  let K := ⌊R₁ / δ⌋₊
  have hK_pos : 0 < K := by
    have : (2 : ℝ) < R₁ / δ := (lt_div_iff₀ hδ).mpr h2δ
    exact Nat.floor_pos.mpr (by linarith)
  have : NeZero K := ⟨hK_pos.ne'⟩
  let rGrid : Fin K → ℝ := fun k ↦ ((k.val : ℝ) + 1) * δ
  have hr_pos : ∀ k : Fin K, 0 < rGrid k := fun k ↦ by
    dsimp [rGrid]; positivity
  have hr_le : ∀ k : Fin K, rGrid k ≤ R₁ := fun k ↦ by
    have hk_le : (k.val : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast k.isLt
    have hK_le : (K : ℝ) ≤ R₁ / δ := Nat.floor_le (div_nonneg hR₁_pos.le hδ.le)
    calc rGrid k ≤ (K : ℝ) * δ := mul_le_mul_of_nonneg_right hk_le hδ.le
      _ ≤ (R₁ / δ) * δ := mul_le_mul_of_nonneg_right hK_le hδ.le
      _ = R₁ := div_mul_cancel₀ R₁ hδ.ne'
  obtain ⟨hm0, _, hlim⟩ := (isProportionalRegime_iff m ![1, α₁, α₂]).mp hprop
  have hm1_lim : Tendsto (fun n ↦ (m n 1 : ℝ) / (n : ℝ)) atTop (nhds α₁) := by simpa using hlim 1
  have hm2_lim : Tendsto (fun n ↦ (m n 2 : ℝ) / (n : ℝ)) atTop (nhds α₂) := by simpa using hlim 2
  have hop2 : Tendsto (fun n ↦ (stdGaussianMatrix (m n 2) (m n 1)).real
      {A₂ | ‖A₂.toEuclideanLin.toContinuousLinearMap‖ ≤ B₂ * √(n : ℝ)}) atTop (nhds 1) :=
    tendsto_measureReal_opNorm_le hm2_lim hm1_lim (by
      dsimp [B₂]; rw [lt_div_iff₀ (by positivity : 0 < 2 * R₁)]; linarith)
  let μ := fun n ↦ (stdGaussianMatrix (m n 1) (m n 0)).prod (stdGaussianMatrix (m n 2) (m n 1))
  let S_op := fun n ↦ (Set.univ : Set (Matrix (Fin (m n 1)) (Fin (m n 0)) ℝ)) ×ˢ
    {A₂ : Matrix (Fin (m n 2)) (Fin (m n 1)) ℝ |
      ‖A₂.toEuclideanLin.toContinuousLinearMap‖ ≤ B₂ * √(n : ℝ)}
  have hSop_m : ∀ n, MeasurableSet (S_op n) := fun n ↦
    MeasurableSet.univ.prod (measurableSet_opNorm_le _ _ _)
  have hSop_t : Tendsto (fun n ↦ (μ n).real (S_op n)) atTop (nhds 1) := by
    refine hop2.congr fun n ↦ ?_
    simp only [μ, S_op, Measure.real, Measure.prod_prod, measure_univ, one_mul]
  let S_grid : ∀ n, Set (Matrix (Fin (m n 1)) (Fin (m n 0)) ℝ ×
      Matrix (Fin (m n 2)) (Fin (m n 1)) ℝ) := fun n ↦
    if 0 < m n 0 ∧ 0 < m n 1 ∧ 0 < m n 2 then
      ⋂ k : Fin K, {A | (5 * φ / 8) * √(n : ℝ) <
        fRpLifted2AtRBall mode R₁ R₂ A.1 A.2 (rGrid k * √(n : ℝ))}
    else Set.univ
  have hSgrid_m : ∀ n, MeasurableSet (S_grid n) := fun n ↦ by
    by_cases hd : 0 < m n 0 ∧ 0 < m n 1 ∧ 0 < m n 2
    · have : NeZero (m n 0) := ⟨hd.1.ne'⟩
      have : NeZero (m n 1) := ⟨hd.2.1.ne'⟩
      have : NeZero (m n 2) := ⟨hd.2.2.ne'⟩
      have hS : S_grid n = ⋂ k : Fin K, {A | (5 * φ / 8) * √(n : ℝ) <
          fRpLifted2AtRBall mode R₁ R₂ A.1 A.2 (rGrid k * √(n : ℝ))} := by
        dsimp only [S_grid]; split_ifs; rfl
      rw [hS]
      refine MeasurableSet.iInter fun k ↦ measurableSet_lt measurable_const ?_
      have hm : Measurable (fun A : Matrix (Fin (m n 1)) (Fin (m n 0)) ℝ ×
          Matrix (Fin (m n 2)) (Fin (m n 1)) ℝ ↦
          fRpLifted2AtRBall mode R₁ R₂ A.1 A.2 (rGrid k * √(n : ℝ))) := by
        simpa only [hm0 n] using
          measurable_fRpLifted2AtRBall mode (R₁ := R₁) (R₂ := R₂) (hr_pos k).le (hr_le k)
            hR₂_pos.le (m n 0) (m n 1) (m n 2)
      exact hm
    · have hS : S_grid n = Set.univ := by dsimp only [S_grid]; split_ifs; rfl
      rw [hS]; exact MeasurableSet.univ
  have hm1_big : ∀ᶠ n : ℕ in atTop, (R₁ / δ) ^ 2 ≤ (m n 1 : ℝ) := by
    have hm1_top : Tendsto (fun n : ℕ ↦ (m n 1 : ℝ)) atTop atTop := by
      have hmul := Filter.Tendsto.pos_mul_atTop hα₁ hm1_lim tendsto_natCast_atTop_atTop
      exact hmul.congr' (by
        filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
        exact div_mul_cancel₀ _ hn_ne)
    exact hm1_top.eventually_ge_atTop ((R₁ / δ) ^ 2)
  have hgrid_all : ∀ᶠ n : ℕ in atTop,
      ∀ k : Fin K, 3 * φ / 4 ≤ liftedDualPot2 mode R₁ R₂ c₃ (rGrid k) m n :=
    Filter.eventually_all.mpr fun k ↦ hlift (rGrid k) (hr_pos k) (hr_le k)
  have hSgrid_t : Tendsto (fun n ↦ (μ n).real (S_grid n)) atTop (nhds 1) := by
    let rate : ℝ := c₃ * (φ / 8)
    have hrate : 0 < rate := by positivity
    refine tendsto_measureReal_one_of_one_sub_le μ S_grid
      (fun n ↦ (K : ℝ) * Real.exp (-rate * (n : ℝ)))
      (by simpa using (Real.tendsto_exp_atBot.comp (Filter.Tendsto.const_mul_atTop_of_neg
        (neg_lt_zero.mpr hrate) tendsto_natCast_atTop_atTop)).const_mul (K : ℝ)) ?_
    filter_upwards [Filter.eventually_ge_atTop 1, eventually_dims3_pos_lift hprop hα₁ hα₂,
      hgrid_all] with n hn1 hd hpot
    have hBad_m : ∀ k : Fin K, MeasurableSet {A : Matrix (Fin (m n 1)) (Fin (m n 0)) ℝ ×
        Matrix (Fin (m n 2)) (Fin (m n 1)) ℝ |
        fRpLifted2AtRBall mode R₁ R₂ A.1 A.2 (rGrid k * √(n : ℝ)) ≤ (5 * φ / 8) * √(n : ℝ)} := by
      intro k
      have : NeZero (m n 0) := ⟨hd.1.ne'⟩
      have : NeZero (m n 1) := ⟨hd.2.1.ne'⟩
      have : NeZero (m n 2) := ⟨hd.2.2.ne'⟩
      have hm : Measurable (fun A : Matrix (Fin (m n 1)) (Fin (m n 0)) ℝ ×
          Matrix (Fin (m n 2)) (Fin (m n 1)) ℝ ↦
          fRpLifted2AtRBall mode R₁ R₂ A.1 A.2 (rGrid k * √(n : ℝ))) := by
        simpa only [hm0 n] using
          measurable_fRpLifted2AtRBall mode (R₁ := R₁) (R₂ := R₂) (hr_pos k).le (hr_le k)
            hR₂_pos.le (m n 0) (m n 1) (m n 2)
      exact measurableSet_le hm measurable_const
    have hS : S_grid n = ⋂ k : Fin K, {A | (5 * φ / 8) * √(n : ℝ) <
        fRpLifted2AtRBall mode R₁ R₂ A.1 A.2 (rGrid k * √(n : ℝ))} := by
      dsimp only [S_grid]; split_ifs; rfl
    have hcompl : (S_grid n)ᶜ = ⋃ k : Fin K, {A | fRpLifted2AtRBall mode R₁ R₂ A.1 A.2
        (rGrid k * √(n : ℝ)) ≤ (5 * φ / 8) * √(n : ℝ)} := by
      rw [hS, Set.compl_iInter]; congr 1; ext k A; simp [not_lt]
    have htail_k : ∀ k : Fin K, (μ n).real {A | fRpLifted2AtRBall mode R₁ R₂ A.1 A.2
        (rGrid k * √(n : ℝ)) ≤ (5 * φ / 8) * √(n : ℝ)} ≤ Real.exp (-rate * (n : ℝ)) := by
      intro k
      have h1 := measureReal_fRpLifted2AtRBall_le_of_liftedDualPot2 mode (a := 5 * φ / 8)
        (b := 3 * φ / 4) hn1 (hm0 n) hd.2.1 hd.2.2 hc₃ (hr_pos k) (hr_le k) hR₂_pos.le (hpot k)
      have hrate_eq : -c₃ * (3 * φ / 4 - 5 * φ / 8) * (n : ℝ) = -rate * (n : ℝ) := by
        dsimp [rate]; ring
      rwa [hrate_eq] at h1
    have hunion : (μ n).real (S_grid n)ᶜ ≤ (K : ℝ) * Real.exp (-rate * (n : ℝ)) := by
      rw [hcompl]
      calc (μ n).real (⋃ k : Fin K, _)
          ≤ ∑ k : Fin K, (μ n).real _ := measureReal_iUnion_fintype_le _
        _ ≤ ∑ _k : Fin K, Real.exp (-rate * (n : ℝ)) := Finset.sum_le_sum fun k _ ↦ htail_k k
        _ = (K : ℝ) * Real.exp (-rate * (n : ℝ)) := by simp
    rw [probReal_compl_eq_one_sub (hSgrid_m n)] at hunion
    linarith
  have hinter : Tendsto (fun n ↦ (μ n).real (S_op n ∩ S_grid n)) atTop (nhds 1) :=
    tendsto_measureReal_inter_one μ S_op S_grid hSop_m hSgrid_m hSop_t hSgrid_t
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hinter tendsto_const_nhds ?_
    (Eventually.of_forall fun _ ↦ measureReal_le_one)
  filter_upwards [Filter.eventually_ge_atTop 1, eventually_dims3_pos_lift hprop hα₁ hα₂,
    hm1_big] with n hn1 hd hm1b
  have : NeZero (m n 0) := ⟨hd.1.ne'⟩
  have : NeZero (m n 1) := ⟨hd.2.1.ne'⟩
  have : NeZero (m n 2) := ⟨hd.2.2.ne'⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hsn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hsqrt_eq : √(m n 0 : ℝ) = √(n : ℝ) := by rw [hm0 n]
  refine measureReal_mono fun A ⟨hAop, hAgrid⟩ ↦ ?_
  dsimp only [S_op, S_grid] at hAop hAgrid ⊢
  split_ifs at hAgrid
  simp only [Set.mem_prod, Set.mem_univ, true_and, Set.mem_iInter, Set.mem_ofPred_eq]
    at hAop hAgrid ⊢
  rw [fRp2Ball_eq_sInf_norm]
  have hS_ne : {v : ℝ | ∃ (x : Fin (m n 0) → ℝ) (z : Fin (m n 1) → ℝ) (t : Fin (m n 2) → ℝ),
      euclNorm x = 1 ∧ euclNorm z ≤ R₁ * √(m n 0 : ℝ) ∧ euclNorm t ≤ R₂ * (m n 0 : ℝ) ∧
      fInj mode (m n 0) t < 0 ∧
      v = euclNorm (A.1.mulVec x - z) +
        (√(m n 0 : ℝ))⁻¹ * euclNorm (A.2.mulVec (reluVec z) - t)}.Nonempty :=
    ⟨_, Pi.single 0 1, 0, 0, by simp [euclNorm_def, Pi.single_apply],
      by rw [euclNorm_zero]; positivity, by rw [euclNorm_zero]; positivity,
      fInj_zero_lt_zero mode (m n 0) (m n 2), rfl⟩
  have hsInf_ge : (φ / 2) * √(n : ℝ) ≤ sInf {v : ℝ |
      ∃ (x : Fin (m n 0) → ℝ) (z : Fin (m n 1) → ℝ) (t : Fin (m n 2) → ℝ),
        euclNorm x = 1 ∧ euclNorm z ≤ R₁ * √(m n 0 : ℝ) ∧ euclNorm t ≤ R₂ * (m n 0 : ℝ) ∧
        fInj mode (m n 0) t < 0 ∧
        v = euclNorm (A.1.mulVec x - z) +
          (√(m n 0 : ℝ))⁻¹ * euclNorm (A.2.mulVec (reluVec z) - t)} := by
    refine le_csInf hS_ne ?_
    rintro v ⟨x, z, t, hx, hz, ht, hfi, rfl⟩
    rw [hm0 n] at hz
    obtain ⟨k, z', _, hkr_le, hz'_le, hz'_rv, hz'_diff, hrv_diff⟩ :=
      exists_grid_relu_norm_perturbation (R := R₁) (δ := δ) (s := √(n : ℝ))
        hsn_pos hδ h2δ hm1b z hz
    have hslice_ge : (5 * φ / 8) * √(n : ℝ) <
        euclNorm (A.1.mulVec x - z') +
          (√(m n 0 : ℝ))⁻¹ * euclNorm (A.2.mulVec (reluVec z') - t) := by
      have hk := hAgrid k
      rw [fRpLifted2AtRBall_def] at hk
      have hmem : euclNorm (A.1.mulVec x - z') +
            (√(m n 0 : ℝ))⁻¹ * euclNorm (A.2.mulVec (reluVec z') - t) ∈
          {w : ℝ | ∃ (x' : Fin (m n 0) → ℝ) (z'' : Fin (m n 1) → ℝ) (t' : Fin (m n 2) → ℝ),
            euclNorm x' = 1 ∧ euclNorm z'' ≤ R₁ * √(m n 0 : ℝ) ∧ euclNorm t' ≤ R₂ * (m n 0 : ℝ) ∧
            euclNorm (reluVec z'') = rGrid k * √(n : ℝ) ∧ fInj mode (m n 0) t' < 0 ∧
            w = sSup {w' : ℝ | ∃ (y₁ : Fin (m n 1) → ℝ) (y₂ : Fin (m n 2) → ℝ),
              euclNorm y₁ = 1 ∧ euclNorm y₂ = (√(m n 0 : ℝ))⁻¹ ∧
              w' = phiRp2 A.1 A.2 x' z'' t' y₁ y₂}} := by
        refine ⟨x, z', t, hx, ?_, ht, ?_, hfi, (sSup_phiRp2_eq A.1 A.2 x z' t).symm⟩
        · simpa only [hm0 n] using hz'_le
        · exact hz'_rv
      have hbdd : BddBelow {w : ℝ |
          ∃ (x' : Fin (m n 0) → ℝ) (z'' : Fin (m n 1) → ℝ) (t' : Fin (m n 2) → ℝ),
            euclNorm x' = 1 ∧ euclNorm z'' ≤ R₁ * √(m n 0 : ℝ) ∧ euclNorm t' ≤ R₂ * (m n 0 : ℝ) ∧
            euclNorm (reluVec z'') = rGrid k * √(n : ℝ) ∧ fInj mode (m n 0) t' < 0 ∧
            w = sSup {w' : ℝ | ∃ (y₁ : Fin (m n 1) → ℝ) (y₂ : Fin (m n 2) → ℝ),
              euclNorm y₁ = 1 ∧ euclNorm y₂ = (√(m n 0 : ℝ))⁻¹ ∧
              w' = phiRp2 A.1 A.2 x' z'' t' y₁ y₂}} := by
        refine ⟨0, ?_⟩
        rintro w ⟨x', z'', t', _, _, _, _, _, rfl⟩
        rw [sSup_phiRp2_eq]
        exact add_nonneg (euclNorm_nonneg _) (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
          (euclNorm_nonneg _))
      exact hk.trans_le (csInf_le hbdd hmem)
    have htri1 : euclNorm (A.1.mulVec x - z') ≤
        euclNorm (A.1.mulVec x - z) + euclNorm (z - z') := by
      have hrew : A.1.mulVec x - z' = (A.1.mulVec x - z) + (z - z') := by ext i; simp
      exact hrew ▸ euclNorm_add_le_lift _ _
    have hzz' : euclNorm (z - z') = euclNorm (z' - z) := by
      have : z - z' = (-1 : ℝ) • (z' - z) := by ext i; simp
      rw [this, euclNorm_smul]; simp
    have htri2 : euclNorm (A.2.mulVec (reluVec z') - t) ≤
        euclNorm (A.2.mulVec (reluVec z) - t) + euclNorm (A.2.mulVec (reluVec z' - reluVec z)) := by
      have hrew : A.2.mulVec (reluVec z') - t =
          (A.2.mulVec (reluVec z) - t) + A.2.mulVec (reluVec z' - reluVec z) := by
        ext j; simp [Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]
      exact hrew ▸ euclNorm_add_le_lift _ _
    have hop_A2 : (√(m n 0 : ℝ))⁻¹ * euclNorm (A.2.mulVec (reluVec z' - reluVec z)) ≤
        2 * B₂ * δ * √(n : ℝ) := by
      rw [hsqrt_eq]
      calc (√(n : ℝ))⁻¹ * euclNorm (A.2.mulVec (reluVec z' - reluVec z))
          ≤ (√(n : ℝ))⁻¹ * (‖A.2.toEuclideanLin.toContinuousLinearMap‖ *
              euclNorm (reluVec z' - reluVec z)) :=
            mul_le_mul_of_nonneg_left (euclNorm_mulVec_le_of_opNorm A.2 _)
              (inv_nonneg.mpr hsn_pos.le)
        _ ≤ (√(n : ℝ))⁻¹ * ((B₂ * √(n : ℝ)) * (2 * δ * √(n : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hAop hrv_diff (euclNorm_nonneg _)
              (by positivity)) (inv_nonneg.mpr hsn_pos.le)
        _ = 2 * B₂ * δ * √(n : ℝ) := by field_simp [hsn_pos.ne']
    have herr_bnd : 4 * δ * √(n : ℝ) + 2 * B₂ * δ * √(n : ℝ) ≤ (φ / 8) * √(n : ℝ) := by
      have h1 : 4 * δ * √(n : ℝ) + 2 * B₂ * δ * √(n : ℝ) = ((4 + 2 * B₂) * δ) * √(n : ℝ) := by ring
      rw [h1]; exact mul_le_mul_of_nonneg_right hδ_err hsn_pos.le
    have htri2' := mul_le_mul_of_nonneg_left htri2 (inv_nonneg.mpr (Real.sqrt_nonneg (m n 0 : ℝ)))
    rw [mul_add] at htri2'
    linarith [hzz' ▸ hz'_diff]
  have hfRp_ge : φ / 2 ≤ (√(m n 0 : ℝ))⁻¹ * sInf {v : ℝ |
      ∃ (x : Fin (m n 0) → ℝ) (z : Fin (m n 1) → ℝ) (t : Fin (m n 2) → ℝ),
        euclNorm x = 1 ∧ euclNorm z ≤ R₁ * √(m n 0 : ℝ) ∧ euclNorm t ≤ R₂ * (m n 0 : ℝ) ∧
        fInj mode (m n 0) t < 0 ∧
        v = euclNorm (A.1.mulVec x - z) +
          (√(m n 0 : ℝ))⁻¹ * euclNorm (A.2.mulVec (reluVec z) - t)} := by
    calc φ / 2 = (√(m n 0 : ℝ))⁻¹ * ((φ / 2) * √(n : ℝ)) := by
          rw [hsqrt_eq]; field_simp [hsn_pos.ne']
      _ ≤ (√(m n 0 : ℝ))⁻¹ * sInf _ :=
          mul_le_mul_of_nonneg_left hsInf_ge (inv_nonneg.mpr (Real.sqrt_nonneg _))
  linarith

/-- Transfer from `3 * φ / 4 ≤ liftedDualPot2` (`∀ r ∈ (0, R₁]`) to typical injectivity. -/
theorem isTypicallyInjectiveByMode_two_of_liftedDualPot2_pos (mode : InjectivityMode)
    {α₁ α₂ R₁ R₂ c₃ φ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hc₃ : 0 < c₃)
    (hR₁ : 2 * (√α₁ + 1) < R₁) (hR₂ : 2 * R₁ * (√α₂ + √α₁) < R₂)
    {m : ℕ → Fin 3 → ℕ} (hprop : IsProportionalRegime m ![1, α₁, α₂])
    (hPrev : IsTypicallyInjectiveByMode mode (fun n j ↦ m n j.castSucc))
    (hφ : 0 < φ)
    (hlift : ∀ r : ℝ, 0 < r → r ≤ R₁ →
      ∀ᶠ n : ℕ in atTop, 3 * φ / 4 ≤ liftedDualPot2 mode R₁ R₂ c₃ r m n) :
    IsTypicallyInjectiveByMode mode m := by
  obtain ⟨hm0, _, _⟩ := (isProportionalRegime_iff m ![1, α₁, α₂]).mp hprop
  have hball := tendsto_measureReal_fRp2Ball_gt_of_liftedDualPot2 mode hα₁ hα₂ hc₃ hR₁ hR₂ hprop
    hφ hlift
  have hprod := tendsto_measureReal_fRp2_pos_of_ball mode (by positivity : 0 < φ / 4)
    hα₁ hα₂ hR₁ hR₂ hprop hball
  refine isTypicallyInjectiveByMode_two_of_fRp2_pos mode hm0 hPrev (hprod.congr' ?_)
  filter_upwards [eventually_dims3_pos_lift hprop hα₁ hα₂] with n hd
  have : NeZero (m n 0) := ⟨hd.1.ne'⟩
  have : NeZero (m n 1) := ⟨hd.2.1.ne'⟩
  have : NeZero (m n 2) := ⟨hd.2.2.ne'⟩
  exact (measurePreserving_two_matrixChainMeasure (m n)).measureReal_preimage
    (measurableSet_fRp2_pos mode (m n 0) (m n 1) (m n 2)).nullMeasurableSet |>.symm

/-! ### Part 3: Theorem 3 (`phiBar0TwoScaledBall`) and Unconditional Lifted Saddle-Point Bounds -/

/-- **Theorem 3 (`thm:thm2`, `(eq:plta16)`–`(eq:plta17)`), primal probability implication:** if
`0 < phiBar0TwoScaledBall mode R₁ R₂ m c₃` and `liftedDualPot2` converges along `n → ∞` for each
`r ∈ (0, R₁]`, then `ℙ(0 < fRp2 mode A₁ A₂) → 1`. -/
theorem tendsto_measureReal_fRp2_pos_of_phiBar0_2ScaledBall_pos (mode : InjectivityMode)
    {α₁ α₂ R₁ R₂ c₃ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hc₃ : 0 < c₃)
    (hR₁ : 2 * (√α₁ + 1) < R₁) (hR₂ : 2 * R₁ * (√α₂ + √α₁) < R₂)
    {m : ℕ → Fin 3 → ℕ} (hprop : IsProportionalRegime m ![1, α₁, α₂])
    (hconv : ∀ r : ℝ, 0 < r → r ≤ R₁ →
      ∃ L : ℝ, Tendsto (liftedDualPot2 mode R₁ R₂ c₃ r m) atTop (𝓝 L))
    (hphi : 0 < phiBar0TwoScaledBall mode R₁ R₂ m c₃) :
    Tendsto (fun n ↦ ((stdGaussianMatrix (m n 1) (m n 0)).prod
        (stdGaussianMatrix (m n 2) (m n 1))).real
      {A | 0 < fRp2 mode A.1 A.2}) atTop (nhds 1) := by
  let φ := phiBar0TwoScaledBall mode R₁ R₂ m c₃
  let S : Set ℝ := {val : ℝ | ∃ r : ℝ, 0 < r ∧ r ≤ R₁ ∧
    val = limUnder atTop (liftedDualPot2 mode R₁ R₂ c₃ r m)}
  have hS_bdd : BddBelow S := by
    by_contra hnb
    have h0 : φ = 0 := by
      dsimp [φ]; rw [phiBar0_2ScaledBall_def]; exact Real.sInf_of_not_bddBelow hnb
    linarith
  have hlift : ∀ r : ℝ, 0 < r → r ≤ R₁ →
      ∀ᶠ n : ℕ in atTop, 3 * φ / 4 ≤ liftedDualPot2 mode R₁ R₂ c₃ r m n := by
    intro r hr hrR₁
    obtain ⟨L, hL⟩ := hconv r hr hrR₁
    have hL_ge : φ ≤ L := by
      rw [← hL.limUnder_eq]
      dsimp [φ]; rw [phiBar0_2ScaledBall_def]
      exact csInf_le hS_bdd ⟨r, hr, hrR₁, rfl⟩
    exact (hL.eventually (lt_mem_nhds (by linarith : 3 * φ / 4 < L))).mono fun _ h ↦ h.le
  have hball := tendsto_measureReal_fRp2Ball_gt_of_liftedDualPot2 mode hα₁ hα₂ hc₃ hR₁ hR₂ hprop
    hphi hlift
  exact tendsto_measureReal_fRp2_pos_of_ball mode (by positivity : 0 < φ / 4)
    hα₁ hα₂ hR₁ hR₂ hprop hball

/-- **Theorem 3 (`thm:thm2`, `(eq:plta16)`–`(eq:plta17)`):** if
`0 < phiBar0TwoScaledBall mode R₁ R₂ m c₃` with convergent `liftedDualPot2` and a typically
injective first-layer prefix, then the 2-layer Gaussian ReLU network is typically injective in
`mode`. -/
theorem isTypicallyInjectiveByMode_two_of_phiBar0_2ScaledBall_pos (mode : InjectivityMode)
    {α₁ α₂ R₁ R₂ c₃ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hc₃ : 0 < c₃)
    (hR₁ : 2 * (√α₁ + 1) < R₁) (hR₂ : 2 * R₁ * (√α₂ + √α₁) < R₂)
    {m : ℕ → Fin 3 → ℕ} (hprop : IsProportionalRegime m ![1, α₁, α₂])
    (hPrev : IsTypicallyInjectiveByMode mode (fun n j ↦ m n j.castSucc))
    (hconv : ∀ r : ℝ, 0 < r → r ≤ R₁ →
      ∃ L : ℝ, Tendsto (liftedDualPot2 mode R₁ R₂ c₃ r m) atTop (𝓝 L))
    (hphi : 0 < phiBar0TwoScaledBall mode R₁ R₂ m c₃) :
    IsTypicallyInjectiveByMode mode m := by
  obtain ⟨hm0, _, _⟩ := (isProportionalRegime_iff m ![1, α₁, α₂]).mp hprop
  have hprod := tendsto_measureReal_fRp2_pos_of_phiBar0_2ScaledBall_pos mode hα₁ hα₂ hc₃ hR₁ hR₂
    hprop hconv hphi
  refine isTypicallyInjectiveByMode_two_of_fRp2_pos mode hm0 hPrev (hprod.congr' ?_)
  filter_upwards [eventually_dims3_pos_lift hprop hα₁ hα₂] with n hd
  have : NeZero (m n 0) := ⟨hd.1.ne'⟩
  have : NeZero (m n 1) := ⟨hd.2.1.ne'⟩
  have : NeZero (m n 2) := ⟨hd.2.2.ne'⟩
  exact (measurePreserving_two_matrixChainMeasure (m n)).measureReal_preimage
    (measurableSet_fRp2_pos mode (m n 0) (m n 1) (m n 2)).nullMeasurableSet |>.symm

/-- Global `γ = c₃ / 2` slice upper bound `fq1Lift c₃ gbar1 (c₃ / 2) ≤ 1 + √(1 + 2 c₃ gbar1)` valid
for all `c₃ > 0` and `gbar1 > 0`. -/
theorem fq1Lift_half_le {c₃ gbar1 : ℝ} (hc₃ : 0 < c₃) (hgbar1 : 0 < gbar1) :
    fq1Lift c₃ gbar1 (c₃ / 2) ≤ 1 + √(1 + 2 * c₃ * gbar1) := by
  let u : ℝ := 1 + 2 * c₃ * gbar1
  have hu_pos : 0 < u := by dsimp [u]; positivity
  have hu_nn : 0 ≤ u := hu_pos.le
  let v : ℝ≥0 := ⟨u, hu_nn⟩
  have hv_ne : v ≠ 0 := NNReal.coe_ne_zero.mp hu_pos.ne'
  let quadDom : ℝ × ℝ → ℝ := fun p ↦
    Real.exp (-c₃ * p.1 ^ 2 / (4 * gbar1) +
      (c₃ * gbar1 / u) * (p.1 / (2 * gbar1) - p.2) ^ 2)
  have hpt : ∀ p : ℝ × ℝ,
      Real.exp (-c₃ * fq1Bar p.1 p.2 gbar1 (c₃ / 2)) ≤ 1 + quadDom p := by
    intro p
    have hden_eq : 1 + 4 * (c₃ / 2) * gbar1 = u := by dsimp [u]; ring
    have hrl_sq : relu (p.1 - 2 * p.2 * gbar1) ^ 2 ≤ (p.1 - 2 * p.2 * gbar1) ^ 2 := by
      rcases le_total (p.1 - 2 * p.2 * gbar1) 0 with h | h <;> simp [relu_def, h, sq_nonneg]
    have hquad_eq : c₃ * ((p.1 - 2 * p.2 * gbar1) ^ 2 / (4 * gbar1 * u)) =
        (c₃ * gbar1 / u) * (p.1 / (2 * gbar1) - p.2) ^ 2 := by
      field_simp [hgbar1.ne', hu_pos.ne']; ring
    let R : ℝ := p.1 ^ 2 / (4 * gbar1) - relu (p.1 - 2 * p.2 * gbar1) ^ 2 / (4 * gbar1 * u)
    have hR_bound : Real.exp (-c₃ * R) ≤ quadDom p := by
      rw [Real.exp_le_exp]
      have hdiv : relu (p.1 - 2 * p.2 * gbar1) ^ 2 / (4 * gbar1 * u) ≤
          (p.1 - 2 * p.2 * gbar1) ^ 2 / (4 * gbar1 * u) :=
        div_le_div_of_nonneg_right hrl_sq (by positivity)
      calc -c₃ * R = -c₃ * p.1 ^ 2 / (4 * gbar1) +
            c₃ * (relu (p.1 - 2 * p.2 * gbar1) ^ 2 / (4 * gbar1 * u)) := by dsimp [R]; ring
        _ ≤ -c₃ * p.1 ^ 2 / (4 * gbar1) +
            c₃ * ((p.1 - 2 * p.2 * gbar1) ^ 2 / (4 * gbar1 * u)) := by gcongr
        _ = -c₃ * p.1 ^ 2 / (4 * gbar1) +
            (c₃ * gbar1 / u) * (p.1 / (2 * gbar1) - p.2) ^ 2 := by rw [hquad_eq]
    rw [fq1Bar_def, hden_eq]
    change Real.exp (-c₃ * (if p.1 ≤ 0 then min 0 R else R)) ≤ 1 + quadDom p
    have hq_nn : 0 ≤ quadDom p := (Real.exp_pos _).le
    split_ifs
    · rcases le_total 0 R with h0R | hR0
      · rw [min_eq_left h0R, mul_zero, Real.exp_zero]
        linarith
      · rw [min_eq_right hR0]
        exact hR_bound.trans (by linarith)
    · exact hR_bound.trans (by linarith)
  have hpdf_eq : ∀ g₁ h₂ : ℝ,
      gaussianPDFReal 0 1 h₂ * quadDom (g₁, h₂) =
        √u * gaussianPDFReal (-c₃ * g₁) v h₂ := by
    intro g₁ h₂
    rw [ProbabilityTheory.gaussianPDFReal_def, ProbabilityTheory.gaussianPDFReal_def]
    simp only [sub_zero, NNReal.coe_one, mul_one]
    have hcoe : (v : ℝ) = u := rfl
    have hneg_add : h₂ - -c₃ * g₁ = h₂ + c₃ * g₁ := by ring
    rw [hcoe, hneg_add]
    have hsqrt_u : √u * (√(2 * Real.pi * u))⁻¹ = (√(2 * Real.pi))⁻¹ := by
      rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi), mul_inv, mul_comm (√(2 * Real.pi))⁻¹,
        ← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr hu_pos).ne', one_mul]
    have hexp_comb : -h₂ ^ 2 / 2 +
        (-c₃ * g₁ ^ 2 / (4 * gbar1) + (c₃ * gbar1 / u) * (g₁ / (2 * gbar1) - h₂) ^ 2) =
        -((h₂ + c₃ * g₁) ^ 2 / (2 * u)) := by
      dsimp [u]; field_simp [hgbar1.ne', hu_pos.ne']; ring
    have hneg_div : -((h₂ + c₃ * g₁) ^ 2 / (2 * u)) = -(h₂ + c₃ * g₁) ^ 2 / (2 * u) := by ring
    dsimp [quadDom]
    calc (√(2 * Real.pi))⁻¹ * Real.exp (-h₂ ^ 2 / 2) *
          Real.exp (-c₃ * g₁ ^ 2 / (4 * gbar1) + (c₃ * gbar1 / u) * (g₁ / (2 * gbar1) - h₂) ^ 2)
        = (√(2 * Real.pi))⁻¹ * Real.exp (-h₂ ^ 2 / 2 +
            (-c₃ * g₁ ^ 2 / (4 * gbar1) + (c₃ * gbar1 / u) * (g₁ / (2 * gbar1) - h₂) ^ 2)) := by
          rw [mul_assoc, ← Real.exp_add]
      _ = (√(2 * Real.pi))⁻¹ * Real.exp (-(h₂ + c₃ * g₁) ^ 2 / (2 * u)) := by
          rw [hexp_comb, hneg_div]
      _ = √u * ((√(2 * Real.pi * u))⁻¹ * Real.exp (-(h₂ + c₃ * g₁) ^ 2 / (2 * u))) := by
          rw [← mul_assoc, hsqrt_u]
  have hint_snd : ∀ g₁ : ℝ, Integrable (fun h₂ : ℝ ↦ quadDom (g₁, h₂)) (gaussianReal 0 1) := by
    intro g₁
    refine (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
      one_ne_zero).mpr ?_
    simp only [smul_eq_mul, hpdf_eq g₁]
    have hpdf_int : Integrable (gaussianPDFReal (-c₃ * g₁) v) := by
      have h := (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
        (μ := -c₃ * g₁) hv_ne).mp (integrable_const (1 : ℝ))
      simpa [smul_eq_mul] using h
    exact hpdf_int.const_mul (√u)
  have hint_snd_val : ∀ g₁ : ℝ, ∫ h₂ : ℝ, quadDom (g₁, h₂) ∂(gaussianReal 0 1) = √u := by
    intro g₁
    rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul one_ne_zero]
    simp only [smul_eq_mul, hpdf_eq g₁, integral_const_mul]
    have hprob : ∫ h₂ : ℝ, gaussianPDFReal (-c₃ * g₁) v h₂ = 1 := by
      have h := ProbabilityTheory.integral_gaussianReal_eq_integral_smul
        (μ := -c₃ * g₁) (f := fun _ : ℝ ↦ (1 : ℝ)) hv_ne
      simpa using h.symm
    rw [hprob, mul_one]
  have hdom_cont : Continuous (fun p : ℝ × ℝ ↦ 1 + quadDom p) := by dsimp [quadDom]; fun_prop
  have hdom_int : Integrable (fun p : ℝ × ℝ ↦ 1 + quadDom p)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
    rw [MeasureTheory.integrable_prod_iff hdom_cont.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun g₁ ↦ (integrable_const 1).add (hint_snd g₁), ?_⟩
    have hnorm : (fun g₁ : ℝ ↦ ∫ h₂ : ℝ, ‖1 + quadDom (g₁, h₂)‖ ∂(gaussianReal 0 1)) =
        fun _ ↦ 1 + √u := by
      ext g₁
      have hnn : ∀ h₂, ‖1 + quadDom (g₁, h₂)‖ = 1 + quadDom (g₁, h₂) := fun h₂ ↦
        Real.norm_of_nonneg (by dsimp [quadDom]; positivity)
      simp_rw [hnn]
      rw [integral_add (integrable_const 1) (hint_snd g₁), integral_const, probReal_univ, one_smul,
        hint_snd_val g₁]
    rw [hnorm]; exact integrable_const _
  have hdom_val : ∫ p : ℝ × ℝ, (1 + quadDom p) ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) =
      1 + √u := by
    rw [MeasureTheory.integral_prod _ hdom_int]
    have hinner : ∀ g₁ : ℝ, ∫ h₂ : ℝ, (1 + quadDom (g₁, h₂)) ∂(gaussianReal 0 1) = 1 + √u :=
      fun g₁ ↦ by
        rw [integral_add (integrable_const 1) (hint_snd g₁), integral_const, probReal_univ,
          one_smul, hint_snd_val g₁]
    simp_rw [hinner, integral_const, probReal_univ, one_smul]
  have hval := isValidPlDual2_zero_half hc₃ one_pos hgbar1 one_pos
  obtain ⟨_, hden, hb, hquad, _⟩ := (isValidPlDual2_iff _ _ _ _ _ _).mp hval
  have hint_fq1 := integrable_exp_fq1Bar_prod hc₃ hgbar1 hden hb hquad
  rw [fq1Lift_def]
  exact (integral_mono hint_fq1 hdom_int hpt).trans_eq hdom_val

/-- Uniform lower bound on `gbar * r - (α / c₃) * log(fq1Lift (c₃ * r) gbar ((c₃ * r) / 2))`. -/
theorem neg_mul_log_fq1Lift_half_ge {α c₃ gbar r : ℝ} (hα : 0 < α) (hc₃ : 0 < c₃)
    (hgbar : 0 < gbar) (hr : 0 < r) :
    -((α / c₃) * Real.log 2 +
        (α / (2 * c₃)) * (Real.log (max 1 α) + (max 1 α)⁻¹ - 1)) ≤
      gbar * r - (α / c₃) * Real.log (fq1Lift (c₃ * r) gbar ((c₃ * r) / 2)) := by
  let c' := c₃ * r
  have hc' : 0 < c' := mul_pos hc₃ hr
  obtain ⟨_, hden, hb, hquad, _⟩ :=
    (isValidPlDual2_iff _ _ _ _ _ _).mp (isValidPlDual2_zero_half hc' one_pos hgbar one_pos)
  have hfq1_pos := fq1Lift_pos hc' hgbar hden hb hquad
  have hfq1_le := fq1Lift_half_le hc' hgbar
  have hu_pos : 0 < 1 + 2 * c' * gbar := by positivity
  have hu_ge : 1 ≤ √(1 + 2 * c' * gbar) := Real.one_le_sqrt.mpr (by linarith [mul_pos hc' hgbar])
  have hlog_le : Real.log (fq1Lift c' gbar (c' / 2)) ≤
      Real.log 2 + (1 / 2) * Real.log (1 + 2 * c' * gbar) := by
    have h1 := Real.log_le_log hfq1_pos (by linarith : fq1Lift c' gbar (c' / 2) ≤
      2 * √(1 + 2 * c' * gbar))
    rw [Real.log_mul two_pos.ne' (by linarith : (0 : ℝ) < √(1 + 2 * c' * gbar)).ne',
      Real.sqrt_eq_rpow, Real.log_rpow hu_pos] at h1
    linarith
  let β : ℝ := max 1 α
  have hβ_pos : 0 < β := by positivity
  have hlog_u : Real.log (1 + 2 * c' * gbar) ≤
      Real.log β + β⁻¹ - 1 + 2 * c' * gbar / β := by
    have hlin := Real.log_le_sub_one_of_pos (div_pos hu_pos hβ_pos)
    rw [show Real.log (1 + 2 * c' * gbar) =
        Real.log β + Real.log ((1 + 2 * c' * gbar) / β) by
      rw [Real.log_div hu_pos.ne' hβ_pos.ne']; ring]
    linarith [show (1 + 2 * c' * gbar) / β = β⁻¹ + 2 * c' * gbar / β by ring]
  have h1 := mul_le_mul_of_nonneg_left hlog_le (div_nonneg hα.le hc₃.le)
  have h2 := mul_le_mul_of_nonneg_left hlog_u (by positivity : 0 ≤ α / (2 * c₃))
  have hα_div_β : (α / (2 * c₃)) * (2 * c' * gbar / β) = (α / β) * (gbar * r) := by
    dsimp [c']; field_simp [hc₃.ne', hβ_pos.ne']
  have hle_g : (α / β) * (gbar * r) ≤ gbar * r :=
    mul_le_of_le_one_left (mul_pos hgbar hr).le ((div_le_one hβ_pos).mpr (le_max_right 1 α))
  linarith [show (α / c₃) * (Real.log 2 + 1 / 2 * Real.log (1 + 2 * c' * gbar)) =
    (α / c₃) * Real.log 2 + (α / (2 * c₃)) * Real.log (1 + 2 * c' * gbar) by ring]

/-- Unconditional uniform lower bound on `plRdtKernel2` along `(ν, γ) = (0, c₃ / 2)`, independent
of `r > 0`, `gbar1 > 0`, and `gbar2 > 0`. -/
theorem lower_bound_plRdtKernel2_zero_half (mode : InjectivityMode)
    {α₁ α₂ c₃ r gbar1 gbar2 : ℝ} (hα₁ : 0 < α₁) (hc₃ : 0 < c₃)
    (hr : 0 < r) (hgbar1 : 0 < gbar1) (hgbar2 : 0 < gbar2) :
    c₃ / 2 - (α₁ / c₃) * Real.log 2 -
        (α₁ / (2 * c₃)) * (Real.log (max 1 α₁) + (max 1 α₁)⁻¹ - 1) +
        sphSaddleObj c₃ (gammaSphHat c₃) ≤
      plRdtKernel2 mode α₁ α₂ c₃ r gbar1 gbar2 0 (c₃ / 2) := by
  obtain ⟨_, _, _, _, hs2⟩ := (isValidPlDual2_iff _ _ _ _ _ _).mp
    (isValidPlDual2_zero_half hc₃ hr hgbar1 hgbar2)
  have h1 := neg_mul_log_fq1Lift_half_ge hα₁ hc₃ hgbar1 one_pos
  simp only [mul_one] at h1
  rw [plRdtKernel2_def, show 4 * gbar2 * 0 / r ^ 2 = 0 by ring, fq2Lift_zero_eq_one hs2,
    Real.log_one, mul_zero, sub_zero, zero_mul, sub_zero]
  have hcan : c₃ / 2 + c₃ / 2 * r ^ 2 + gbar1 - (α₁ / c₃) * Real.log (fq1Lift c₃ gbar1 (c₃ / 2)) -
      c₃ / 2 * r ^ 2 + gbar2 + sphSaddleObj c₃ (gammaSphHat c₃) =
      c₃ / 2 + (gbar1 - (α₁ / c₃) * Real.log (fq1Lift c₃ gbar1 (c₃ / 2))) + gbar2 +
        sphSaddleObj c₃ (gammaSphHat c₃) := by ring
  rw [hcan]; linarith

/-- Uniform upper bound on the `ν`-dependent terms of `plRdtKernel2` and `plRdtKernelMulti` for
`ν ≥ 0`. -/
theorem plRdtNuTerm_le (mode : InjectivityMode) {α₂ c₃ r gbar2 ν : ℝ}
    (hc₃ : 0 < c₃) (hr : 0 < r) (hgbar2 : 0 < gbar2) (hν : 0 ≤ ν) :
    -ν * (2 * (mode.threshold 1 : ℝ) - α₂) -
        (α₂ / c₃) * Real.log (fq2Lift c₃ r gbar2 (4 * gbar2 * ν / r ^ 2)) ≤
      max ((α₂ / c₃) * Real.log 2) 0 := by
  let ν₁ : ℝ := 4 * gbar2 * ν / r ^ 2
  have hν₁ : 0 ≤ ν₁ := by dsimp [ν₁]; positivity
  have hfq2_ge := fq2Lift_ge_half_exp ν₁ hc₃ hr hgbar2
  have hfq2_le := fq2Lift_le_exp hc₃ hr hgbar2 hν₁
  have hfq2_pos : 0 < fq2Lift c₃ r gbar2 ν₁ :=
    lt_of_lt_of_le (div_pos (Real.exp_pos _) two_pos) hfq2_ge
  have hsν : c₃ * (r ^ 2 / (4 * gbar2)) * ν₁ = c₃ * ν := by
    dsimp [ν₁]; field_simp [hr.ne', hgbar2.ne']
  have hlog2_ge : c₃ * ν - Real.log 2 ≤ Real.log (fq2Lift c₃ r gbar2 ν₁) := by
    have h1 := Real.log_le_log (div_pos (Real.exp_pos _) two_pos) hfq2_ge
    rwa [Real.log_div (Real.exp_pos _).ne' two_pos.ne', Real.log_exp, hsν] at h1
  have hlog2_le : Real.log (fq2Lift c₃ r gbar2 ν₁) ≤ c₃ * ν := by
    have h1 := Real.log_le_log hfq2_pos hfq2_le
    rwa [Real.log_exp, hsν] at h1
  have hthr : 0 ≤ 2 * ν * (mode.threshold 1 : ℝ) := by positivity
  have hsplit : -ν * (2 * (mode.threshold 1 : ℝ) - α₂) =
      -2 * ν * (mode.threshold 1 : ℝ) + α₂ * ν := by ring
  rcases le_or_gt 0 α₂ with hα₂_nn | hα₂_neg
  · have hm := mul_le_mul_of_nonpos_left hlog2_ge (neg_nonpos.mpr (div_nonneg hα₂_nn hc₃.le))
    have hrew : -(α₂ / c₃) * (c₃ * ν - Real.log 2) = -α₂ * ν + (α₂ / c₃) * Real.log 2 := by
      field_simp [hc₃.ne']; ring
    linarith [le_max_left ((α₂ / c₃) * Real.log 2) 0]
  · have hm := mul_le_mul_of_nonneg_left hlog2_le
      (by linarith [div_neg_of_neg_of_pos hα₂_neg hc₃] : 0 ≤ -(α₂ / c₃))
    have hrew : -(α₂ / c₃) * (c₃ * ν) = -α₂ * ν := by field_simp [hc₃.ne']
    linarith [le_max_right ((α₂ / c₃) * Real.log 2) 0]

private lemma bddBelow_of_zero_lt_sInf {S : Set ℝ} (hpos : 0 < sInf S) : BddBelow S := by
  by_contra hnb
  have h0 : sInf S = 0 := Real.sInf_of_not_bddBelow hnb
  linarith

private lemma bddAbove_plRdtKernel2_set (mode : InjectivityMode)
    {α₁ α₂ c₃ r gbar1 gbar2 : ℝ} (hα₁ : 0 < α₁) (hc₃ : 0 < c₃)
    (hr : 0 < r) (hgbar1 : 0 < gbar1) (hgbar2 : 0 < gbar2) :
    BddAbove {w : ℝ | ∃ ν γ : ℝ, IsValidPlDual2 c₃ r gbar1 gbar2 ν γ ∧
      w = plRdtKernel2 mode α₁ α₂ c₃ r gbar1 gbar2 ν γ} := by
  let C₁ : ℝ := c₃ / 2 + c₃ / 2 * r ^ 2 + gbar1 -
    (α₁ / c₃) * Real.log ((1 + c₃ / (2 * gbar1)) ^ (-(1 / 2 : ℝ))) +
    r ^ 2 / (4 * gbar1) + gbar2 + max ((α₂ / c₃) * Real.log 2) 0 +
    sphSaddleObj c₃ (gammaSphHat c₃)
  refine ⟨C₁, ?_⟩
  rintro w ⟨ν, γ, hvalid, rfl⟩
  obtain ⟨hν, hden, hb, hquad, _⟩ := (isValidPlDual2_iff _ _ _ _ _ _).mp hvalid
  have hlog1 : -(α₁ / c₃) * Real.log (fq1Lift c₃ gbar1 γ) ≤
      -(α₁ / c₃) * Real.log ((1 + c₃ / (2 * gbar1)) ^ (-(1 / 2 : ℝ))) :=
    mul_le_mul_of_nonpos_left
      (Real.log_le_log (Real.rpow_pos_of_pos (by positivity) _)
        (fq1Lift_ge_inv_sqrt hc₃ hgbar1 hden hb hquad))
      (neg_nonpos.mpr (div_nonneg hα₁.le hc₃.le))
  have hgam : -γ * r ^ 2 ≤ r ^ 2 / (4 * gbar1) := by
    have hpos : 0 < (1 + 4 * γ * gbar1) / (4 * gbar1) := div_pos hden (by positivity)
    have heq : (1 + 4 * γ * gbar1) / (4 * gbar1) = 1 / (4 * gbar1) + γ := by
      field_simp [hgbar1.ne']
    have hmul := mul_le_mul_of_nonneg_right (by linarith : -γ ≤ 1 / (4 * gbar1)) (sq_nonneg r)
    linarith [show (1 / (4 * gbar1)) * r ^ 2 = r ^ 2 / (4 * gbar1) by ring]
  have hν_term := plRdtNuTerm_le mode (α₂ := α₂) hc₃ hr hgbar2 hν
  rw [plRdtKernel2_def]; dsimp [C₁]; linarith

/-- Monotonicity `plRdtObjective2AtC3 ≤ plRdtObjective2BallAtC3` for all `α₁, α₂, c₃, R₁ > 0`
(no boundedness assumption on the inner supremum). -/
theorem plRdtObjective2AtC3_le_plRdtObjective2BallAtC3 (mode : InjectivityMode)
    {α₁ α₂ c₃ R₁ : ℝ} (hα₁ : 0 < α₁) (hc₃ : 0 < c₃) (hR₁ : 0 < R₁) :
    plRdtObjective2AtC3 mode α₁ α₂ c₃ ≤ plRdtObjective2BallAtC3 mode α₁ α₂ c₃ R₁ := by
  let S_full : Set ℝ := {val : ℝ | ∃ r gbar1 gbar2 : ℝ, 0 < r ∧ 0 < gbar1 ∧ 0 < gbar2 ∧
    val = sSup {w : ℝ | ∃ ν γ : ℝ, IsValidPlDual2 c₃ r gbar1 gbar2 ν γ ∧
      w = plRdtKernel2 mode α₁ α₂ c₃ r gbar1 gbar2 ν γ}}
  let S_ball : Set ℝ := {val : ℝ | ∃ r gbar1 gbar2 : ℝ, 0 < r ∧ r ≤ R₁ ∧ 0 < gbar1 ∧ 0 < gbar2 ∧
    val = sSup {w : ℝ | ∃ ν γ : ℝ, IsValidPlDual2 c₃ r gbar1 gbar2 ν γ ∧
      w = plRdtKernel2 mode α₁ α₂ c₃ r gbar1 gbar2 ν γ}}
  let L₀ : ℝ := c₃ / 2 - (α₁ / c₃) * Real.log 2 -
    (α₁ / (2 * c₃)) * (Real.log (max 1 α₁) + (max 1 α₁)⁻¹ - 1) +
    sphSaddleObj c₃ (gammaSphHat c₃)
  have hS_bdd : BddBelow S_full := by
    refine ⟨L₀, ?_⟩
    rintro val ⟨r, gbar1, gbar2, hr, hg1, hg2, rfl⟩
    exact (lower_bound_plRdtKernel2_zero_half mode hα₁ hc₃ hr hg1 hg2).trans
      (le_csSup (bddAbove_plRdtKernel2_set mode hα₁ hc₃ hr hg1 hg2)
        ⟨0, c₃ / 2, isValidPlDual2_zero_half hc₃ hr hg1 hg2, rfl⟩)
  have hS_ball_ne : S_ball.Nonempty := ⟨_, R₁, 1, 1, hR₁, le_rfl, one_pos, one_pos, rfl⟩
  rw [plRdtObjective2AtC3_def, plRdtObjective2BallAtC3_def]
  exact csInf_le_csInf hS_bdd hS_ball_ne fun val ⟨r, g1, g2, hr, _, hg1, hg2, hv⟩ ↦
    ⟨r, g1, g2, hr, hg1, hg2, hv⟩

/-- **Unconditional Lifted Saddle-Point Injectivity Theorem (Ball-Bounded `c₃`):** if
`0 < plRdtObjective2BallAtC3 mode α₁ α₂ c₃ R₁` (with zero convergence or inner-supremum
boundedness assumptions), then the 2-layer Gaussian ReLU network is typically injective in `mode`.
-/
theorem isTypicallyInjectiveByMode_two_of_plRdtObjective2BallAtC3_pos (mode : InjectivityMode)
    {α₁ α₂ R₁ R₂ c₃ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hc₃ : 0 < c₃)
    (hR₁ : 2 * (√α₁ + 1) < R₁) (hR₂ : 2 * R₁ * (√α₂ + √α₁) < R₂)
    {m : ℕ → Fin 3 → ℕ} (hprop : IsProportionalRegime m ![1, α₁, α₂])
    (hPrev : IsTypicallyInjectiveByMode mode (fun n j ↦ m n j.castSucc))
    (hpos : 0 < plRdtObjective2BallAtC3 mode α₁ α₂ c₃ R₁) :
    IsTypicallyInjectiveByMode mode m := by
  let φ := plRdtObjective2BallAtC3 mode α₁ α₂ c₃ R₁
  have hR₁_pos : 0 < R₁ := by nlinarith [Real.sqrt_nonneg α₁]
  have hR₂_pos : 0 < R₂ := by nlinarith [Real.sqrt_nonneg α₂, Real.sqrt_nonneg α₁]
  let S : Set ℝ := {val : ℝ | ∃ r gbar1 gbar2 : ℝ, 0 < r ∧ r ≤ R₁ ∧ 0 < gbar1 ∧ 0 < gbar2 ∧
    val = sSup {w : ℝ | ∃ ν γ : ℝ, IsValidPlDual2 c₃ r gbar1 gbar2 ν γ ∧
      w = plRdtKernel2 mode α₁ α₂ c₃ r gbar1 gbar2 ν γ}}
  have hS_bdd : BddBelow S :=
    bddBelow_of_zero_lt_sInf (show (0 : ℝ) < sInf S by rwa [← plRdtObjective2BallAtC3_def])
  have hlift : ∀ r : ℝ, 0 < r → r ≤ R₁ →
      ∀ᶠ n : ℕ in atTop, 3 * φ / 4 ≤ liftedDualPot2 mode R₁ R₂ c₃ r m n := by
    intro r hr hrR₁
    have hV_ev := eventually_ge_sub_liftedDualPot2 mode hprop hα₁ hα₂ hc₃ hr hrR₁ hR₂_pos.le
      (V := 7 * φ / 8) (ε := φ / 8) ?_ (by positivity)
    · exact hV_ev.mono fun n h ↦ by linarith
    · intro gbar1 gbar2 hgbar1 hgbar2
      let W : Set ℝ := {w : ℝ | ∃ ν γ : ℝ, IsValidPlDual2 c₃ r gbar1 gbar2 ν γ ∧
        w = plRdtKernel2 mode α₁ α₂ c₃ r gbar1 gbar2 ν γ}
      have hW_ne : W.Nonempty :=
        ⟨_, 0, c₃ / 2, isValidPlDual2_zero_half hc₃ hr hgbar1 hgbar2, rfl⟩
      have hinf_le : φ ≤ sSup W := by
        dsimp [φ]; rw [plRdtObjective2BallAtC3_def]
        exact csInf_le hS_bdd ⟨r, gbar1, gbar2, hr, hrR₁, hgbar1, hgbar2, rfl⟩
      obtain ⟨w, ⟨ν, γ, hvalid, rfl⟩, hw⟩ :=
        exists_lt_of_lt_csSup hW_ne (by linarith : 7 * φ / 8 < sSup W)
      exact ⟨ν, γ, hvalid, hw.le⟩
  exact isTypicallyInjectiveByMode_two_of_liftedDualPot2_pos mode hα₁ hα₂ hc₃ hR₁ hR₂ hprop hPrev
    hpos hlift

/-- **Unconditional Lifted Saddle-Point Injectivity Theorem (Fixed `c₃ > 0`):** if
`0 < plRdtObjective2AtC3 mode α₁ α₂ c₃`, then the 2-layer Gaussian ReLU network is typically
injective in `mode`. -/
theorem isTypicallyInjectiveByMode_two_of_plRdtObjective2AtC3_pos (mode : InjectivityMode)
    {α₁ α₂ c₃ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hc₃ : 0 < c₃)
    {m : ℕ → Fin 3 → ℕ} (hprop : IsProportionalRegime m ![1, α₁, α₂])
    (hPrev : IsTypicallyInjectiveByMode mode (fun n j ↦ m n j.castSucc))
    (hpos : 0 < plRdtObjective2AtC3 mode α₁ α₂ c₃) :
    IsTypicallyInjectiveByMode mode m := by
  let R₁ := 2 * (√α₁ + 1) + 1
  let R₂ := 2 * R₁ * (√α₂ + √α₁) + 1
  have hR₁_pos : 0 < R₁ := by dsimp [R₁]; positivity
  have hball_pos : 0 < plRdtObjective2BallAtC3 mode α₁ α₂ c₃ R₁ :=
    lt_of_lt_of_le hpos (plRdtObjective2AtC3_le_plRdtObjective2BallAtC3 mode hα₁ hc₃ hR₁_pos)
  exact isTypicallyInjectiveByMode_two_of_plRdtObjective2BallAtC3_pos mode hα₁ hα₂ hc₃
    (R₁ := R₁) (R₂ := R₂) (by dsimp [R₁]; linarith) (by dsimp [R₂]; linarith)
    hprop hPrev hball_pos

/-- **Unconditional Lifted Saddle-Point Injectivity Theorem (`(eq:plhrd16a0)`–`(eq:plhrd17)`):** if
`0 < plRdtObjective2 mode α₁ α₂` (with zero external convergence or boundedness assumptions), then
the 2-layer Gaussian ReLU network is typically injective in `mode`. -/
theorem isTypicallyInjectiveByMode_two_of_plRdtObjective2_pos (mode : InjectivityMode)
    {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    {m : ℕ → Fin 3 → ℕ} (hprop : IsProportionalRegime m ![1, α₁, α₂])
    (hPrev : IsTypicallyInjectiveByMode mode (fun n j ↦ m n j.castSucc))
    (hpos : 0 < plRdtObjective2 mode α₁ α₂) :
    IsTypicallyInjectiveByMode mode m := by
  let V : Set ℝ := {v : ℝ | ∃ c₃ : ℝ, 0 < c₃ ∧ v = plRdtObjective2AtC3 mode α₁ α₂ c₃}
  have hV_ne : V.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have h0 : plRdtObjective2 mode α₁ α₂ = 0 := by
      rw [plRdtObjective2_def]; change sSup V = 0; rw [hemp]; exact Real.sSup_empty
    linarith
  obtain ⟨v, ⟨c₃, hc₃, rfl⟩, hv⟩ := exists_lt_of_lt_csSup hV_ne
    (show (0 : ℝ) < sSup V by rwa [← plRdtObjective2_def])
  exact isTypicallyInjectiveByMode_two_of_plRdtObjective2AtC3_pos mode hα₁ hα₂ hc₃ hprop hPrev hv

end

end Papers.arxiv_2412_19677
