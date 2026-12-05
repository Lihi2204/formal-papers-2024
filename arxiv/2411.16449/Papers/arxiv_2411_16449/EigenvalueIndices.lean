module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huda Mahdi, Jan Sieber, Krasimira
   Tsaneva-Atanasova, "Alpha-Delta Transitions in Cortical Rhythms as grazing bifurcations",
   arXiv:2411.16449, https://arxiv.org/abs/2411.16449. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_16449.Stability

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Polynomial.ContinuityOfRoots.Basic

/-!
# Root-Continuity Perturbation and Finite-ε Eigenvalue Indices for Table 3 Equilibria

This module completes the linearized stability and eigenvalue-index analysis of Section 3.3
(`\label{subsec:Equilibria in the  limit}`, Table 3 `\label{tab:xeqresults}`) of Mahdi, Sieber,
and Tsaneva-Atanasova (`arXiv:2411.16449`):
1. Homotopy invariance of open left/right half-plane root counts for the six-dimensional
   characteristic polynomial `jacobianCharpolyPoly b K₁₂ K₁₃` whenever no root crosses the
   imaginary axis (`jacobianCharpolyPoly_homotopy_rootCount`).
2. Quantitative perturbation bounds (`unstableRootCount_saddle_perturbed`,
   `unstableRootCount_hopfPseudo_perturbed`) proving that Index `1` (`1` eigenvalue with
   `Re(λ) > 0`, `5` with `Re(λ) < 0`) and Index `2` (`2` eigenvalues with `Re(λ) > 0`, `4` with
   `Re(λ) < 0`) persist when the small off-diagonal coupling `K₁₂` or `K₁₃` is turned on.
3. Finite-`ε` Table 3 eigenvalue indices along smooth equilibrium families converging to every
   Table 3 branch as `ε → 0⁺` (`isHurwitzStable_smoothEquilibrium_along_off_threshold`,
   `unstableRootCount_smoothEquilibrium_near_eqSaddle`,
   `unstableRootCount_smoothEquilibrium_near_eqHopfPseudo`), together with unconditional
   existence of smooth equilibria of the prescribed index
   (`exists_hurwitzStable_smoothEquilibrium_*`,
   `exists_indexOne_smoothEquilibrium_near_eqSaddle`,
   `exists_indexTwo_smoothEquilibrium_near_eqHopfPseudo`).

## Main declarations

* `Papers.arxiv_2411_16449.jacobianCharpolyPoly_homotopy_rootCount`,
  `Papers.arxiv_2411_16449.unstableRootCount_saddle_perturbed`,
  `Papers.arxiv_2411_16449.unstableRootCount_hopfPseudo_perturbed`.
* `Papers.arxiv_2411_16449.isHurwitzStable_smoothEquilibrium_along_off_threshold`,
  `Papers.arxiv_2411_16449.unstableRootCount_smoothEquilibrium_near_eqSaddle`,
  `Papers.arxiv_2411_16449.unstableRootCount_smoothEquilibrium_near_eqHopfPseudo`.
* `Papers.arxiv_2411_16449.exists_hurwitzStable_smoothEquilibrium_near_eqLow`,
  `Papers.arxiv_2411_16449.exists_hurwitzStable_smoothEquilibrium_near_eqHigh`,
  `Papers.arxiv_2411_16449.exists_hurwitzStable_smoothEquilibrium_near_eqMidStable`,
  `Papers.arxiv_2411_16449.exists_indexOne_smoothEquilibrium_near_eqSaddle`,
  `Papers.arxiv_2411_16449.exists_indexTwo_smoothEquilibrium_near_eqHopfPseudo`.

## Source correspondence

* `main.tex`, Section 3.3 (`\label{subsec:Equilibria in the  limit}`,
  Table 3 `\label{tab:xeqresults}`):
  - Index `0` on `y_{eq₁}` (`I₁`–`I₄`), `y_{eq₃}` (`I₁`), and `y_{eq₄}^{(I₃)}` (`I₃`):
    `isHurwitzStable_smoothEquilibrium_along_off_threshold`,
    `exists_hurwitzStable_smoothEquilibrium_near_eqLow`,
    `exists_hurwitzStable_smoothEquilibrium_near_eqHigh`,
    `exists_hurwitzStable_smoothEquilibrium_near_eqMidStable`.
  - Index `1` on `y_{eq₂}` (`I₁`–`I₃`): `unstableRootCount_saddle_perturbed`,
    `unstableRootCount_smoothEquilibrium_near_eqSaddle`,
    `exists_indexOne_smoothEquilibrium_near_eqSaddle`.
  - Index `2` on `y_{eq₄}^{(I₂)}` (`I₂`): `unstableRootCount_hopfPseudo_perturbed`,
    `unstableRootCount_smoothEquilibrium_near_eqHopfPseudo`,
    `exists_indexTwo_smoothEquilibrium_near_eqHopfPseudo`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Matrix Polynomial Topology
open scoped Matrix

namespace Papers.arxiv_2411_16449

/-! ### 1. Root-Continuity Perturbation for Pseudo-Equilibria (`K₁₂ > 0`, `K₁₃ > 0`) -/

private lemma abs_re_sub_lt_of_norm_sub_lt {z w : ℂ} (hz : z.re ≠ 0) (hzw : ‖z - w‖ < |z.re|) :
    (0 < z.re ↔ 0 < w.re) ∧ (z.re < 0 ↔ w.re < 0) := by
  have hre : |z.re - w.re| < |z.re| := by
    have h1 : |z.re - w.re| = |(z - w).re| := by simp
    exact h1.symm ▸ (Complex.abs_re_le_norm (z - w)).trans_lt hzw
  rcases lt_or_gt_of_ne hz with hz_neg | hz_pos
  · rw [abs_of_neg hz_neg] at hre
    have hw_neg : w.re < 0 := by linarith [(abs_lt.mp hre).1]
    exact ⟨⟨fun h ↦ False.elim (lt_asymm hz_neg h), fun h ↦ False.elim (lt_asymm hw_neg h)⟩,
      ⟨fun _ ↦ hw_neg, fun _ ↦ hz_neg⟩⟩
  · rw [abs_of_pos hz_pos] at hre
    have hw_pos : 0 < w.re := by linarith [(abs_lt.mp hre).2]
    exact ⟨⟨fun _ ↦ hw_pos, fun _ ↦ hz_pos⟩,
      ⟨fun h ↦ False.elim (lt_asymm h hz_pos), fun h ↦ False.elim (lt_asymm h hw_pos)⟩⟩

private lemma jacobianCharpolyPoly_map_monic_and_degree (b K12 K13 : ℝ) :
    ((jacobianCharpolyPoly b K12 K13).map (algebraMap ℝ ℂ)).Monic ∧
    ((jacobianCharpolyPoly b K12 K13).map (algebraMap ℝ ℂ)).degree = (6 : ℕ) := by
  let Q₀ : ℂ[X] := (X + 1) ^ 4 * (X + C (b : ℂ)) ^ 2
  let R : ℂ[X] :=
    C ((K12 : ℝ) : ℂ) * (X + 1) ^ 2 - C ((K13 : ℝ) : ℂ) * (X + C (b : ℂ)) ^ 2
  have hsplit : (jacobianCharpolyPoly b K12 K13).map (algebraMap ℝ ℂ) = Q₀ + R := by
    rw [jacobianCharpolyPoly_def]
    simp only [Q₀, R, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one, Polynomial.map_C,
      Complex.coe_algebraMap]
    ring
  have h1m : (X + 1 : ℂ[X]).Monic := by simpa using Polynomial.monic_X_add_C (1 : ℂ)
  have hbm : (X + C (b : ℂ) : ℂ[X]).Monic := Polynomial.monic_X_add_C (b : ℂ)
  have hQ0m : Q₀.Monic := (h1m.pow 4).mul (hbm.pow 2)
  have hQ0n : Q₀.natDegree = 6 := by
    rw [Polynomial.natDegree_mul (h1m.pow 4).ne_zero (hbm.pow 2).ne_zero]
    have h1n : ((X + 1 : ℂ[X]) ^ 4).natDegree = 4 := by
      simp
    have hbn : ((X + C (b : ℂ) : ℂ[X]) ^ 2).natDegree = 2 :=
      Polynomial.natDegree_pow_X_add_C 2 (b : ℂ)
    rw [h1n, hbn]
  have hQ0d : Q₀.degree = (6 : ℕ) := by
    rw [Polynomial.degree_eq_natDegree (Polynomial.Monic.ne_zero hQ0m), hQ0n]
  have hR1 : (C ((K12 : ℝ) : ℂ) * (X + 1) ^ 2).degree ≤ (2 : WithBot ℕ) := by
    refine (Polynomial.degree_mul_le _ _).trans ?_
    have h2 : ((X + 1 : ℂ[X]) ^ 2).degree = (2 : WithBot ℕ) := by
      rw [Polynomial.degree_eq_natDegree (Polynomial.Monic.ne_zero (h1m.pow 2))]
      have hn : ((X + 1 : ℂ[X]) ^ 2).natDegree = 2 := by
        simp
      rw [hn]
      rfl
    rw [h2]
    exact add_le_of_nonpos_left Polynomial.degree_C_le
  have hR2 : (C ((K13 : ℝ) : ℂ) * (X + C (b : ℂ)) ^ 2).degree ≤ (2 : WithBot ℕ) := by
    refine (Polynomial.degree_mul_le _ _).trans ?_
    have h2 : ((X + C (b : ℂ) : ℂ[X]) ^ 2).degree = (2 : WithBot ℕ) := by
      rw [Polynomial.degree_eq_natDegree (Polynomial.Monic.ne_zero (hbm.pow 2)),
        Polynomial.natDegree_pow_X_add_C 2 (b : ℂ)]
      rfl
    rw [h2]
    exact add_le_of_nonpos_left Polynomial.degree_C_le
  have hRd : R.degree < Q₀.degree := by
    rw [hQ0d]
    exact (Polynomial.degree_sub_le _ _).trans_lt (max_lt_iff.mpr
      ⟨hR1.trans_lt (by decide), hR2.trans_lt (by decide)⟩)
  rw [hsplit]
  exact ⟨by
      rw [Polynomial.Monic, add_comm, Polynomial.leadingCoeff_add_of_degree_lt hRd]
      exact hQ0m,
    by rw [Polynomial.degree_add_eq_left_of_degree_lt hRd, hQ0d]⟩

/-- **Homotopy invariance of half-plane root counts for `jacobianCharpolyPoly`**: along any
continuous path `(K₁₂(t), K₁₃(t))` on `[0, 1]` whose characteristic polynomial has no purely
imaginary roots `z = i y`, the numbers of eigenvalues in `{Re(z) > 0}` and `{Re(z) < 0}` are
identical at `t = 0` and `t = 1`. -/
theorem jacobianCharpolyPoly_homotopy_rootCount {b : ℝ} {K12 K13 : ℝ → ℝ}
    (hK12 : Continuous K12) (hK13 : Continuous K13)
    (hno_im : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y : ℝ,
      aeval (Complex.I * (y : ℂ)) (jacobianCharpolyPoly b (K12 t) (K13 t)) ≠ 0) :
    ((jacobianCharpolyPoly b (K12 1) (K13 1)).map (algebraMap ℝ ℂ)).roots.countP
        (fun z : ℂ ↦ 0 < z.re) =
      ((jacobianCharpolyPoly b (K12 0) (K13 0)).map (algebraMap ℝ ℂ)).roots.countP
        (fun z : ℂ ↦ 0 < z.re) ∧
    ((jacobianCharpolyPoly b (K12 1) (K13 1)).map (algebraMap ℝ ℂ)).roots.countP
        (fun z : ℂ ↦ z.re < 0) =
      ((jacobianCharpolyPoly b (K12 0) (K13 0)).map (algebraMap ℝ ℂ)).roots.countP
        (fun z : ℂ ↦ z.re < 0) := by
  let t' : ℝ → ℝ := fun t ↦ max 0 (min 1 t)
  have ht'_cont : Continuous t' := continuous_const.max (continuous_const.min continuous_id)
  have ht'_mem : ∀ t : ℝ, t' t ∈ Set.Icc (0 : ℝ) 1 :=
    fun t ↦ ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have ht'0 : t' 0 = 0 := by norm_num [t']
  have ht'1 : t' 1 = 1 := by norm_num [t']
  let P : ℝ → ℂ[X] := fun t ↦ (jacobianCharpolyPoly b (K12 (t' t)) (K13 (t' t))).map
    (algebraMap ℝ ℂ)
  have hP_cont : ∀ i : ℕ, Continuous (fun t : ℝ ↦ (P t).coeff i) := fun i ↦ by
    have hcoeff : (fun t : ℝ ↦ (P t).coeff i) = fun t : ℝ ↦
        ((X + 1 : ℂ[X]) ^ 4 * (X + C (b : ℂ)) ^ 2).coeff i +
          ((K12 (t' t) : ℝ) : ℂ) * ((X + 1 : ℂ[X]) ^ 2).coeff i -
          ((K13 (t' t) : ℝ) : ℂ) * ((X + C (b : ℂ) : ℂ[X]) ^ 2).coeff i := by
      ext t
      simp only [P, jacobianCharpolyPoly_def, Polynomial.map_sub, Polynomial.map_add,
        Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one,
        Polynomial.map_C, Complex.coe_algebraMap, Polynomial.coeff_sub, Polynomial.coeff_add,
        Polynomial.coeff_C_mul]
    rw [hcoeff]
    exact (continuous_const.add ((Complex.continuous_ofReal.comp (hK12.comp ht'_cont)).mul
      continuous_const)).sub
      ((Complex.continuous_ofReal.comp (hK13.comp ht'_cont)).mul continuous_const)
  have hP_deg : ∀ t : ℝ, (P t).degree = (6 : ℕ) :=
    fun t ↦ (jacobianCharpolyPoly_map_monic_and_degree b (K12 (t' t)) (K13 (t' t))).2
  have hP_monic : ∀ t : ℝ, (P t).Monic :=
    fun t ↦ (jacobianCharpolyPoly_map_monic_and_degree b (K12 (t' t)) (K13 (t' t))).1
  have hP_no_re : ∀ t : ℝ, ∀ z : ℂ, (P t).eval z = 0 → z.re ≠ 0 := by
    intro t z hz hre
    have hz_eq : z = Complex.I * (z.im : ℂ) := by
      apply Complex.ext <;> simp [hre]
    have haeval : aeval (Complex.I * (z.im : ℂ))
        (jacobianCharpolyPoly b (K12 (t' t)) (K13 (t' t))) = 0 := by
      rw [← hz_eq]
      simpa [P, Polynomial.eval_map_algebraMap] using hz
    exact hno_im (t' t) (ht'_mem t) z.im haeval
  have hlocal : ∀ (p : ℂ → Prop) [DecidablePred p],
      (∀ z w : ℂ, z.re ≠ 0 → ‖z - w‖ < |z.re| → (p z ↔ p w)) →
      IsLocallyConstant (fun t : ℝ ↦ (P t).roots.countP p) := by
    intro p _ hp
    rw [IsLocallyConstant.iff_eventually_eq]
    intro t₀
    obtain ⟨a, _, ha_eq, _, _⟩ :=
      (Polynomial.eventually_exists_C_mul_prod_X_sub_C_norm_sub_lt (F := P) (x₀ := t₀) (d := 6)
        (fun i _ ↦ (hP_cont i).continuousAt) (Eventually.of_forall hP_deg)
        zero_lt_one).self_of_nhds
    rw [(hP_monic t₀).leadingCoeff, C_1, one_mul] at ha_eq
    have ha_pos : ∀ i : Fin 6, 0 < |(a i).re| := fun i ↦ by
      refine abs_pos.mpr (hP_no_re t₀ (a i) ?_)
      rw [ha_eq, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    set ρ : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i : Fin 6 ↦ |(a i).re|)
    have hρ : 0 < ρ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ ha_pos i
    refine (Polynomial.eventually_exists_C_mul_prod_X_sub_C_norm_sub_lt (F := P) (x₀ := t₀)
      (d := 6) (fun i _ ↦ (hP_cont i).continuousAt) (Eventually.of_forall hP_deg) hρ).mono
      fun t ⟨a', b', ht0, htt, hab⟩ ↦ ?_
    rw [(hP_monic t₀).leadingCoeff, C_1, one_mul] at ht0
    rw [(hP_monic t).leadingCoeff, C_1, one_mul] at htt
    have ha'_prod : (∏ i : Fin 6, (X - C (a' i))) =
        (X - C (a' 0)) * (X - C (a' 1)) * (X - C (a' 2)) *
        (X - C (a' 3)) * (X - C (a' 4)) * (X - C (a' 5)) := by
      rw [Fin.prod_univ_six]
    have hb'_prod : (∏ i : Fin 6, (X - C (b' i))) =
        (X - C (b' 0)) * (X - C (b' 1)) * (X - C (b' 2)) *
        (X - C (b' 3)) * (X - C (b' 4)) * (X - C (b' 5)) := by
      rw [Fin.prod_univ_six]
    rw [htt, hb'_prod, roots_countP_linear_six, ht0, ha'_prod, roots_countP_linear_six]
    have hiff : ∀ i : Fin 6, p (b' i) ↔ p (a' i) := fun i ↦ by
      have hev0 : (P t₀).eval (a' i) = 0 := by
        rw [ht0, Polynomial.eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
      have heva : (∏ j : Fin 6, (a' i - a j)) = 0 := by
        simpa [ha_eq, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_C] using hev0
      obtain ⟨j, _, hj⟩ := Finset.prod_eq_zero_iff.mp heva
      have hij : a' i = a j := sub_eq_zero.mp hj
      have hre_ne : (a' i).re ≠ 0 := hP_no_re t₀ (a' i) hev0
      have hle_re : ρ ≤ |(a' i).re| := by
        rw [hij]
        exact Finset.inf'_le (fun k : Fin 6 ↦ |(a k).re|) (Finset.mem_univ j)
      exact (hp (a' i) (b' i) hre_ne ((hab i).trans_le hle_re)).symm
    simp only [hiff]
  have hplus := (hlocal (fun z : ℂ ↦ 0 < z.re)
    (fun z w hz hzw ↦ (abs_re_sub_lt_of_norm_sub_lt hz hzw).1)).apply_eq_of_preconnectedSpace
    (1 : ℝ) (0 : ℝ)
  have hminus := (hlocal (fun z : ℂ ↦ z.re < 0)
    (fun z w hz hzw ↦ (abs_re_sub_lt_of_norm_sub_lt hz hzw).2)).apply_eq_of_preconnectedSpace
    (1 : ℝ) (0 : ℝ)
  simp only [P, ht'1, ht'0] at hplus hminus
  exact ⟨hplus, hminus⟩

private lemma one_add_sq_div_b_sq_add_sq_le {b : ℝ} (hb : 0 < b) (y : ℝ) :
    1 + y ^ 2 ≤ max 1 (b⁻¹ ^ 2) * (b ^ 2 + y ^ 2) := by
  have h1 : (1 : ℝ) ≤ max 1 (b⁻¹ ^ 2) * b ^ 2 := by
    calc (1 : ℝ) = b⁻¹ ^ 2 * b ^ 2 := by field_simp [hb.ne']
      _ ≤ max 1 (b⁻¹ ^ 2) * b ^ 2 := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg b)
  have hy : y ^ 2 ≤ max 1 (b⁻¹ ^ 2) * y ^ 2 :=
    le_mul_of_one_le_left (sq_nonneg y) (le_max_left _ _)
  linarith

private lemma saddle_imaginary_axis_lower_bound {K13 : ℝ} (hK13 : 1 < K13) (y : ℝ) :
    min (K13 - 1) (7 / 4) ≤ ‖((Complex.I * (y : ℂ) + 1) ^ 4 - (K13 : ℂ))‖ := by
  set u : ℝ := y ^ 2
  have hu : 0 ≤ u := sq_nonneg y
  have hz4 : (Complex.I * (y : ℂ) + 1) ^ 4 - (K13 : ℂ) =
      ((u ^ 2 - 6 * u + 1 - K13 : ℝ) : ℂ) +
        ((4 * y * (1 - u) : ℝ) : ℂ) * Complex.I := by
    have hi2 : Complex.I ^ 2 = -1 := Complex.I_sq
    have hi3 : Complex.I ^ 3 = -Complex.I := by
      calc Complex.I ^ 3 = Complex.I ^ 2 * Complex.I := by ring
        _ = -Complex.I := by rw [hi2]; ring
    have hi4 : Complex.I ^ 4 = 1 := by
      calc Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
        _ = 1 := by rw [hi2]; ring
    dsimp [u]
    push_cast
    calc (Complex.I * (y : ℂ) + 1) ^ 4 - (K13 : ℂ)
        = (y : ℂ) ^ 4 * Complex.I ^ 4 + 4 * (y : ℂ) ^ 3 * Complex.I ^ 3 +
            6 * (y : ℂ) ^ 2 * Complex.I ^ 2 + 4 * (y : ℂ) * Complex.I + 1 - (K13 : ℂ) := by
          ring
      _ = (y : ℂ) ^ 4 * 1 + 4 * (y : ℂ) ^ 3 * (-Complex.I) +
            6 * (y : ℂ) ^ 2 * (-1) + 4 * (y : ℂ) * Complex.I + 1 - (K13 : ℂ) := by
          rw [hi4, hi3, hi2]
      _ = (((y : ℂ) ^ 2) ^ 2 - 6 * (y : ℂ) ^ 2 + 1 - (K13 : ℂ)) +
            (4 * (y : ℂ) * (1 - (y : ℂ) ^ 2)) * Complex.I := by ring
  have hre : (((Complex.I * (y : ℂ) + 1) ^ 4 - (K13 : ℂ))).re =
      u ^ 2 - 6 * u + 1 - K13 := by
    rw [hz4]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im]
    ring
  have him : (((Complex.I * (y : ℂ) + 1) ^ 4 - (K13 : ℂ))).im =
      4 * y * (1 - u) := by
    rw [hz4]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_re,
      Complex.I_im]
    ring
  rcases le_or_gt u (1 / 2) with hu1 | hu1
  · have hneg : min (K13 - 1) (7 / 4) ≤ -(((Complex.I * (y : ℂ) + 1) ^ 4 - (K13 : ℂ))).re := by
      rw [hre]
      have hpoly : u ^ 2 - 6 * u ≤ 0 := by nlinarith
      have hmin : min (K13 - 1) (7 / 4) ≤ K13 - 1 := min_le_left _ _
      linarith
    exact hneg.trans ((neg_le_abs _).trans (Complex.abs_re_le_norm _))
  · rcases le_or_gt u (3 / 2) with hu2 | hu2
    · have hneg : min (K13 - 1) (7 / 4) ≤
          -(((Complex.I * (y : ℂ) + 1) ^ 4 - (K13 : ℂ))).re := by
        rw [hre]
        have hpoly : u ^ 2 - 6 * u + 1 ≤ -(7 / 4) := by nlinarith
        have hmin : min (K13 - 1) (7 / 4) ≤ 7 / 4 := min_le_right _ _
        linarith
      exact hneg.trans ((neg_le_abs _).trans (Complex.abs_re_le_norm _))
    · have him_sq : (7 / 4 : ℝ) ^ 2 ≤
          (((Complex.I * (y : ℂ) + 1) ^ 4 - (K13 : ℂ))).im ^ 2 := by
        rw [him]
        have h1 : 4 * y * (1 - u) * (4 * y * (1 - u)) = 16 * u * (u - 1) ^ 2 := by
          dsimp [u]
          ring
        have h2 : (7 / 4 : ℝ) ^ 2 ≤ 16 * u * (u - 1) ^ 2 := by nlinarith
        linarith
      have him_abs : (7 / 4 : ℝ) ≤ |(((Complex.I * (y : ℂ) + 1) ^ 4 - (K13 : ℂ))).im| :=
        (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 4)).symm.trans_le
          ((Real.sqrt_le_sqrt him_sq).trans_eq (Real.sqrt_sq_eq_abs _))
      exact (min_le_right _ _).trans (him_abs.trans (Complex.abs_im_le_norm _))

/-- **Perturbed Index `1` (`y_{eq₂}` saddle pseudo-equilibrium)**: for `b* > 0`, `K₁₃ > 1`, and
sufficiently small `K₁₂ ≥ 0` (`K₁₂ max(1, (b*)⁻²) < min(K₁₃ - 1, 7/4)`), the `6 × 6`
characteristic polynomial retains strictly `1` eigenvalue with `Re(λ) > 0` and `5` eigenvalues with
`Re(λ) < 0`. -/
theorem unstableRootCount_saddle_perturbed {b K12 K13 : ℝ} (hb : 0 < b) (hK13 : 1 < K13)
    (hK12_0 : 0 ≤ K12) (hK12_lt : K12 * max 1 (b⁻¹ ^ 2) < min (K13 - 1) (7 / 4)) :
    ((jacobianCharpolyPoly b K12 K13).map (algebraMap ℝ ℂ)).roots.countP
        (fun z : ℂ ↦ 0 < z.re) = 1 ∧
    ((jacobianCharpolyPoly b K12 K13).map (algebraMap ℝ ℂ)).roots.countP
        (fun z : ℂ ↦ z.re < 0) = 5 := by
  have hhom := jacobianCharpolyPoly_homotopy_rootCount (b := b)
    (K12 := fun t ↦ t * K12) (K13 := fun _ ↦ K13)
    (continuous_id.mul continuous_const) continuous_const fun t ht y hroot ↦ ?_
  · simp only [one_mul, zero_mul] at hhom
    rw [hhom.1, hhom.2]
    exact unstableRootCount_saddle_limit hb hK13
  · rw [jacobianCharpolyPoly_def] at hroot
    set z : ℂ := Complex.I * (y : ℂ)
    have hbal : (z + (b : ℂ)) ^ 2 * ((z + 1) ^ 4 - (K13 : ℂ)) =
        -(((t * K12 : ℝ) : ℂ) * (z + 1) ^ 2) := by
      simp only [map_sub, map_add, map_mul, map_pow, map_one,
        Polynomial.aeval_X, Polynomial.aeval_C, Complex.coe_algebraMap,
        Complex.ofReal_mul] at hroot ⊢
      linear_combination hroot
    have hnorm := congrArg norm hbal
    have hnb : ‖z + (b : ℂ)‖ ^ 2 = b ^ 2 + y ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [z]
      ring
    have hn1 : ‖z + 1‖ ^ 2 = 1 + y ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [z]
      ring
    have hnt : ‖-(((t * K12 : ℝ) : ℂ) * (z + 1) ^ 2)‖ = t * K12 * (1 + y ^ 2) := by
      rw [norm_neg, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg ht.1 hK12_0), hn1]
    have hlt_norm : t * K12 * (1 + y ^ 2) <
        (b ^ 2 + y ^ 2) * ‖(z + 1) ^ 4 - (K13 : ℂ)‖ := by
      have h1 : t * K12 * (1 + y ^ 2) ≤ K12 * (1 + y ^ 2) :=
        mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hK12_0 ht.2) (by positivity)
      have h2 : K12 * (1 + y ^ 2) ≤ (K12 * max 1 (b⁻¹ ^ 2)) * (b ^ 2 + y ^ 2) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (one_add_sq_div_b_sq_add_sq_le hb y) hK12_0
      have h3 : (K12 * max 1 (b⁻¹ ^ 2)) * (b ^ 2 + y ^ 2) <
          min (K13 - 1) (7 / 4) * (b ^ 2 + y ^ 2) :=
        mul_lt_mul_of_pos_right hK12_lt (by positivity)
      have h4 : min (K13 - 1) (7 / 4) * (b ^ 2 + y ^ 2) ≤
          (b ^ 2 + y ^ 2) * ‖(z + 1) ^ 4 - (K13 : ℂ)‖ := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (saddle_imaginary_axis_lower_bound hK13 y) (by positivity)
      linarith
    rw [norm_mul, norm_pow, hnb, hnt] at hnorm
    linarith

private lemma hopf_imaginary_axis_lower_bound {b K12 : ℝ} (hb : 0 < b)
    (hK12 : b * (1 + b) ^ 2 < K12) (y : ℝ) :
    let Δ : ℝ := K12 - b * (1 + b) ^ 2
    let c : ℝ := min (b / 2) (Δ / (2 * (1 + b) ^ 2))
    min (Δ / 2) (2 * (1 + b) * Real.sqrt b * c) ≤
      ‖((Complex.I * (y : ℂ) + 1) ^ 2 * (Complex.I * (y : ℂ) + (b : ℂ)) ^ 2 + (K12 : ℂ))‖ := by
  intro Δ c
  set z : ℂ := Complex.I * (y : ℂ)
  set w : ℝ := b - y ^ 2
  have hz_eq : (z + 1) ^ 2 * (z + (b : ℂ)) ^ 2 + (K12 : ℂ) =
      ((w * (w + (1 + b) ^ 2) + Δ : ℝ) : ℂ) +
        ((2 * (1 + b) * y * w : ℝ) : ℂ) * Complex.I := by
    have hiy2 : (Complex.I * (y : ℂ)) ^ 2 = -((y : ℂ) ^ 2) := by
      rw [mul_pow, Complex.I_sq]
      ring
    dsimp [z, w, Δ]
    push_cast
    have hprod : (Complex.I * (y : ℂ) + 1) * (Complex.I * (y : ℂ) + (b : ℂ)) =
        ((b : ℂ) - (y : ℂ) ^ 2) + ((1 + (b : ℂ)) * (y : ℂ)) * Complex.I := by
      calc (Complex.I * (y : ℂ) + 1) * (Complex.I * (y : ℂ) + (b : ℂ))
          = (Complex.I * (y : ℂ)) ^ 2 + (1 + (b : ℂ)) * (Complex.I * (y : ℂ)) + (b : ℂ) := by
            ring
        _ = -((y : ℂ) ^ 2) + (1 + (b : ℂ)) * (Complex.I * (y : ℂ)) + (b : ℂ) := by
            rw [hiy2]
        _ = ((b : ℂ) - (y : ℂ) ^ 2) + ((1 + (b : ℂ)) * (y : ℂ)) * Complex.I := by ring
    calc (Complex.I * (y : ℂ) + 1) ^ 2 * (Complex.I * (y : ℂ) + (b : ℂ)) ^ 2 + (K12 : ℂ)
        = ((Complex.I * (y : ℂ) + 1) * (Complex.I * (y : ℂ) + (b : ℂ))) ^ 2 + (K12 : ℂ) := by
          ring
      _ = (((b : ℂ) - (y : ℂ) ^ 2) + ((1 + (b : ℂ)) * (y : ℂ)) * Complex.I) ^ 2 + (K12 : ℂ) := by
          rw [hprod]
      _ = (((b : ℂ) - (y : ℂ) ^ 2) ^ 2 + ((1 + (b : ℂ)) * (y : ℂ)) ^ 2 * Complex.I ^ 2 +
            (K12 : ℂ)) +
          (2 * (1 + (b : ℂ)) * (y : ℂ) * ((b : ℂ) - (y : ℂ) ^ 2)) * Complex.I := by ring
      _ = (((b : ℂ) - (y : ℂ) ^ 2) ^ 2 + ((1 + (b : ℂ)) * (y : ℂ)) ^ 2 * (-1) + (K12 : ℂ)) +
          (2 * (1 + (b : ℂ)) * (y : ℂ) * ((b : ℂ) - (y : ℂ) ^ 2)) * Complex.I := by
          rw [Complex.I_sq]
      _ = (((b : ℂ) - (y : ℂ) ^ 2) * (((b : ℂ) - (y : ℂ) ^ 2) + (1 + (b : ℂ)) ^ 2) +
            ((K12 : ℂ) - (b : ℂ) * (1 + (b : ℂ)) ^ 2)) +
          (2 * (1 + (b : ℂ)) * (y : ℂ) * ((b : ℂ) - (y : ℂ) ^ 2)) * Complex.I := by ring
  have hre : (((z + 1) ^ 2 * (z + (b : ℂ)) ^ 2 + (K12 : ℂ))).re =
      w * (w + (1 + b) ^ 2) + Δ := by
    rw [hz_eq]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im]
    ring
  have him : (((z + 1) ^ 2 * (z + (b : ℂ)) ^ 2 + (K12 : ℂ))).im =
      2 * (1 + b) * y * w := by
    rw [hz_eq]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_re,
      Complex.I_im]
    ring
  rcases le_or_gt (-c) w with hge | hlt
  · have hpos_re : Δ / 2 ≤ (((z + 1) ^ 2 * (z + (b : ℂ)) ^ 2 + (K12 : ℂ))).re := by
      rw [hre]
      rcases le_or_gt 0 w with hw0 | hw0
      · have hmul : 0 ≤ w * (w + (1 + b) ^ 2) := mul_nonneg hw0 (by positivity)
        linarith
      · have hc_le : c ≤ Δ / (2 * (1 + b) ^ 2) := min_le_right _ _
        have hw_gt : -(Δ / (2 * (1 + b) ^ 2)) ≤ w := by linarith
        have hsum_pos : 0 ≤ w + (1 + b) ^ 2 := by
          have hc_b : c ≤ b / 2 := min_le_left _ _
          have h1 : b / 2 < (1 + b) ^ 2 := by nlinarith
          linarith
        have hsum_le : w + (1 + b) ^ 2 ≤ (1 + b) ^ 2 := by linarith
        have hmul : -(Δ / 2) ≤ w * (w + (1 + b) ^ 2) := by
          have h1 : w * (1 + b) ^ 2 ≤ w * (w + (1 + b) ^ 2) :=
            mul_le_mul_of_nonpos_left hsum_le hw0.le
          have h2 : -(Δ / 2) ≤ w * (1 + b) ^ 2 := by
            have h3 := mul_le_mul_of_nonneg_right hw_gt (by positivity : 0 ≤ (1 + b) ^ 2)
            have h4 : -(Δ / (2 * (1 + b) ^ 2)) * (1 + b) ^ 2 = -(Δ / 2) := by
              field_simp [(by positivity : (1 + b) ≠ 0)]
            linarith
          linarith
        linarith
    exact (min_le_left _ _).trans (hpos_re.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _)))
  · have hc_pos : 0 < c := lt_min (half_pos hb) (div_pos (sub_pos.mpr hK12) (by positivity))
    have hy2 : b < y ^ 2 := by linarith [show w < 0 by linarith]
    have hsq : (2 * (1 + b) * Real.sqrt b * c) ^ 2 ≤
        (((z + 1) ^ 2 * (z + (b : ℂ)) ^ 2 + (K12 : ℂ))).im ^ 2 := by
      rw [him]
      have hL : (2 * (1 + b) * Real.sqrt b * c) ^ 2 = 4 * (1 + b) ^ 2 * b * c ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hb.le]
        ring
      have hR : (2 * (1 + b) * y * w) ^ 2 = 4 * (1 + b) ^ 2 * y ^ 2 * w ^ 2 := by ring
      have hwc : c ^ 2 ≤ w ^ 2 := by nlinarith
      have hbw : b * c ^ 2 ≤ y ^ 2 * w ^ 2 :=
        mul_le_mul hy2.le hwc (sq_nonneg c) (sq_nonneg y)
      rw [hL, hR, mul_assoc (4 * (1 + b) ^ 2), mul_assoc (4 * (1 + b) ^ 2)]
      exact mul_le_mul_of_nonneg_left hbw (by positivity)
    have habs : 2 * (1 + b) * Real.sqrt b * c ≤
        |(((z + 1) ^ 2 * (z + (b : ℂ)) ^ 2 + (K12 : ℂ))).im| :=
      (Real.sqrt_sq (by positivity)).symm.trans_le
        ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq_eq_abs _))
    exact (min_le_right _ _).trans (habs.trans (Complex.abs_im_le_norm _))

/-- **Perturbed Index `2` (`y_{eq₄}^{(I₂)}` Hopf pseudo-equilibrium)**: for `b* > 0`,
`K₁₂ > b* (1 + b*)^2`, and sufficiently small `K₁₃ ≥ 0`, the `6 × 6` characteristic polynomial
retains strictly `2` eigenvalues with `Re(λ) > 0` and `4` eigenvalues with `Re(λ) < 0`. -/
theorem unstableRootCount_hopfPseudo_perturbed {b K12 K13 : ℝ} (hb : 0 < b)
    (hK12 : b * (1 + b) ^ 2 < K12) (hK13_0 : 0 ≤ K13)
    (hK13_lt : K13 * max 1 (b ^ 2) <
      min ((K12 - b * (1 + b) ^ 2) / 2)
        (2 * (1 + b) * Real.sqrt b *
          min (b / 2) ((K12 - b * (1 + b) ^ 2) / (2 * (1 + b) ^ 2)))) :
    ((jacobianCharpolyPoly b K12 K13).map (algebraMap ℝ ℂ)).roots.countP
        (fun z : ℂ ↦ 0 < z.re) = 2 ∧
    ((jacobianCharpolyPoly b K12 K13).map (algebraMap ℝ ℂ)).roots.countP
        (fun z : ℂ ↦ z.re < 0) = 4 := by
  have hhom := jacobianCharpolyPoly_homotopy_rootCount (b := b)
    (K12 := fun _ ↦ K12) (K13 := fun t ↦ t * K13)
    continuous_const (continuous_id.mul continuous_const) fun t ht y hroot ↦ ?_
  · simp only [one_mul, zero_mul] at hhom
    rw [hhom.1, hhom.2]
    exact unstableRootCount_hopfPseudo_limit hb hK12
  · rw [jacobianCharpolyPoly_def] at hroot
    set z : ℂ := Complex.I * (y : ℂ)
    have hbal : (z + 1) ^ 2 * ((z + 1) ^ 2 * (z + (b : ℂ)) ^ 2 + (K12 : ℂ)) =
        ((t * K13 : ℝ) : ℂ) * (z + (b : ℂ)) ^ 2 := by
      simp only [map_sub, map_add, map_mul, map_pow, map_one,
        Polynomial.aeval_X, Polynomial.aeval_C, Complex.coe_algebraMap,
        Complex.ofReal_mul] at hroot ⊢
      linear_combination hroot
    have hnorm := congrArg norm hbal
    have hnb : ‖z + (b : ℂ)‖ ^ 2 = b ^ 2 + y ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [z]
      ring
    have hn1 : ‖z + 1‖ ^ 2 = 1 + y ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [z]
      ring
    have hnt : ‖((t * K13 : ℝ) : ℂ) * (z + (b : ℂ)) ^ 2‖ = t * K13 * (b ^ 2 + y ^ 2) := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg ht.1 hK13_0), hnb]
    have hb_le : b ^ 2 + y ^ 2 ≤ max 1 (b ^ 2) * (1 + y ^ 2) := by
      have h1 : b ^ 2 ≤ max 1 (b ^ 2) * 1 := by simp
      have hy : y ^ 2 ≤ max 1 (b ^ 2) * y ^ 2 :=
        le_mul_of_one_le_left (sq_nonneg y) (le_max_left _ _)
      linarith
    have hlt_norm : t * K13 * (b ^ 2 + y ^ 2) <
        (1 + y ^ 2) * ‖(z + 1) ^ 2 * (z + (b : ℂ)) ^ 2 + (K12 : ℂ)‖ := by
      have h1 : t * K13 * (b ^ 2 + y ^ 2) ≤ K13 * (b ^ 2 + y ^ 2) :=
        mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hK13_0 ht.2) (by positivity)
      have h2 : K13 * (b ^ 2 + y ^ 2) ≤ (K13 * max 1 (b ^ 2)) * (1 + y ^ 2) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hb_le hK13_0
      have h3 : (K13 * max 1 (b ^ 2)) * (1 + y ^ 2) < _ * (1 + y ^ 2) :=
        mul_lt_mul_of_pos_right hK13_lt (by positivity)
      have h4 := mul_le_mul_of_nonneg_left
        (hopf_imaginary_axis_lower_bound hb hK12 y) (by positivity : 0 ≤ 1 + y ^ 2)
      rw [mul_comm (1 + y ^ 2) _]
      linarith
    rw [norm_mul, norm_pow, hn1, hnt] at hnorm
    linarith

/-! ### 2. Finite-`ε` Table 3 Eigenvalue Indices Along Smooth Equilibrium Branches -/

private lemma tendsto_zero_of_tendsto_dimlessSigm_Ioo {a p : ℝ} {w : ℝ → ℝ}
    (ha : 0 < a) (hp0 : 0 < p) (hp1 : p < 1)
    (ht : Tendsto (fun ε : ℝ ↦ dimlessSigm (ε / a) (w ε)) (𝓝[>] 0) (𝓝 p)) :
    Tendsto w (𝓝[>] 0) (𝓝 0) := by
  have hlo : ∀ᶠ ε : ℝ in 𝓝[>] 0, p / 2 < dimlessSigm (ε / a) (w ε) :=
    ht.eventually (Ioi_mem_nhds (half_lt_self hp0))
  have hhi : ∀ᶠ ε : ℝ in 𝓝[>] 0, dimlessSigm (ε / a) (w ε) < (1 + p) / 2 :=
    ht.eventually (Iio_mem_nhds (by linarith))
  have hpos_eps : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  set M : ℝ := max ((2 - p) / p) ((1 + p) / (1 - p))
  have hbound : ∀ᶠ ε : ℝ in 𝓝[>] 0, |w ε| ≤ (M / a) * ε := by
    refine (hpos_eps.and (hlo.and hhi)).mono fun ε ⟨hε, h1, h2⟩ ↦ ?_
    rw [dimlessSigm_def] at h1 h2
    set u : ℝ := -(w ε) / (ε / a)
    have hden_pos : 0 < 1 + Real.exp u := by positivity
    have hexp_lt : Real.exp u < (2 - p) / p := by
      have hmul : (p / 2) * (1 + Real.exp u) < 1 := (lt_div_iff₀ hden_pos).mp h1
      have hsub : (p / 2) * Real.exp u < (2 - p) / 2 := by linarith
      rw [lt_div_iff₀ hp0]
      linarith
    have hexp_gt : (1 - p) / (1 + p) < Real.exp u := by
      have hmul : 1 < ((1 + p) / 2) * (1 + Real.exp u) := (div_lt_iff₀ hden_pos).mp h2
      have hsub : (1 - p) / 2 < ((1 + p) / 2) * Real.exp u := by linarith
      rw [div_lt_iff₀ (by positivity : 0 < 1 + p)]
      linarith
    have hu_le : u ≤ M := by
      have h1' : u + 1 ≤ Real.exp u := Real.add_one_le_exp u
      exact (by linarith : u ≤ Real.exp u).trans (hexp_lt.le.trans (le_max_left _ _))
    have hneg_u_le : -u ≤ M := by
      have h1' : -u + 1 ≤ Real.exp (-u) := Real.add_one_le_exp (-u)
      have h2' : Real.exp (-u) ≤ (1 + p) / (1 - p) := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos u) (by positivity)]
        have hinv : ((1 + p) / (1 - p))⁻¹ = (1 - p) / (1 + p) := inv_div (1 + p) (1 - p)
        rw [hinv]
        exact hexp_gt.le
      exact (by linarith : -u ≤ Real.exp (-u)).trans (h2'.trans (le_max_right _ _))
    have habs_u : |u| ≤ M := abs_le.mpr ⟨by linarith, hu_le⟩
    have hw_eq : |w ε| = |u| * (ε / a) := by
      have hεa : 0 < ε / a := div_pos hε ha
      calc |w ε| = |-(w ε)| := (abs_neg _).symm
        _ = |u * (ε / a)| := by
              congr 1
              dsimp [u]
              field_simp [hε.ne', ha.ne']
        _ = |u| * |ε / a| := abs_mul u (ε / a)
        _ = |u| * (ε / a) := by rw [abs_of_pos hεa]
    rw [hw_eq]
    calc |u| * (ε / a) ≤ M * (ε / a) :=
          mul_le_mul_of_nonneg_right habs_u (div_pos hε ha).le
      _ = (M / a) * ε := by ring
  have hlim_r : Tendsto (fun ε : ℝ ↦ (M / a) * ε) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun ε : ℝ ↦ (M / a) * ε) (𝓝 0) (𝓝 ((M / a) * 0)) :=
      (continuous_const.mul continuous_id).continuousAt.tendsto
    simpa using h1.mono_left nhdsWithin_le_nhds
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_r
      (Eventually.of_forall fun ε ↦ norm_nonneg _) hbound)

private lemma tendsto_dimlessSigm_along_lt {a yStar : ℝ} {y : ℝ → ℝ}
    (hy : Tendsto y (𝓝[>] 0) (𝓝 yStar)) (hlt : yStar < 0) (ha : 0 < a) :
    Tendsto (fun ε : ℝ ↦ dimlessSigm (ε / a) (y ε)) (𝓝[>] 0) (𝓝 0) := by
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, y ε ≤ yStar / 2 :=
    hy.eventually (Iic_mem_nhds (by linarith))
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  have hcomp : Tendsto (fun ε : ℝ ↦ dimlessSigm (ε / a) (yStar / 2)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [sub_zero] using
      tendsto_dimlessSigm_lt (y := yStar / 2) (y0 := 0) (by linarith) ha
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hcomp
    (Eventually.of_forall fun ε ↦ (dimlessSigm_pos _ _).le)
    ((hev.and hpos).mono fun ε ⟨hyε, hε⟩ ↦ ?_)
  rw [dimlessSigm_def, dimlessSigm_def]
  refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
  have hexp : Real.exp (-(yStar / 2) / (ε / a)) ≤ Real.exp (-(y ε) / (ε / a)) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith) (div_pos hε ha).le)
  linarith

private lemma tendsto_dimlessSigm_along_gt {a yStar : ℝ} {y : ℝ → ℝ}
    (hy : Tendsto y (𝓝[>] 0) (𝓝 yStar)) (hgt : 0 < yStar) (ha : 0 < a) :
    Tendsto (fun ε : ℝ ↦ dimlessSigm (ε / a) (y ε)) (𝓝[>] 0) (𝓝 1) := by
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, yStar / 2 ≤ y ε :=
    hy.eventually (Ici_mem_nhds (half_lt_self hgt))
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  have hcomp : Tendsto (fun ε : ℝ ↦ dimlessSigm (ε / a) (yStar / 2)) (𝓝[>] 0) (𝓝 1) := by
    simpa only [sub_zero] using
      tendsto_dimlessSigm_gt (y := yStar / 2) (y0 := 0) (half_pos hgt) ha
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hcomp tendsto_const_nhds
    ((hev.and hpos).mono fun ε ⟨hyε, hε⟩ ↦ ?_)
    (Eventually.of_forall fun ε ↦ (dimlessSigm_lt_one _ _).le)
  rw [dimlessSigm_def, dimlessSigm_def]
  refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
  have hexp : Real.exp (-(y ε) / (ε / a)) ≤ Real.exp (-(yStar / 2) / (ε / a)) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith) (div_pos hε ha).le)
  linarith

private lemma tendsto_mul_atTop_of_atTop {f g : ℝ → ℝ}
    (hf : Tendsto f (𝓝[>] 0) atTop) (hg : Tendsto g (𝓝[>] 0) atTop) :
    Tendsto (fun ε : ℝ ↦ f ε * g ε) (𝓝[>] 0) atTop := by
  rw [tendsto_atTop] at hf hg ⊢
  intro B
  refine ((hf (max B 1)).and (hg 1)).mono fun ε ⟨h1, h2⟩ ↦ ?_
  have hB : B ≤ f ε := (le_max_left B 1).trans h1
  have hf1 : 1 ≤ f ε := (le_max_right B 1).trans h1
  nlinarith

private lemma smoothEquilibrium_gainK1_eq {Q : NondimParams} (hQ : Q.IsValid)
    {ε y1 y2 y3 : ℝ} (hε : ε ≠ 0) (heq : IsSmoothEquilibrium Q ε y1 y2 y3) :
    gainK1 Q ε y2 y3 = (Q.a1 / ε) * y1 * (1 - (Q.G / 2) * y1) := by
  have ha1 := hQ.a1_pos.ne'; have hG := hQ.G_pos.ne'
  rw [gainK1_def, (hasDerivAt_dimlessSigm (div_ne_zero hε ha1) _).deriv]
  set E : ℝ := Real.exp (-(y3 - y2 - Q.y01) / (ε / Q.a1))
  have hE : 1 + E ≠ 0 := by positivity
  have hy1 : y1 = (2 / Q.G) * (1 / (1 + E)) := by simpa [E, dimlessSigm_def] using heq.1
  rw [hy1]
  field_simp [hε, ha1, hG, hE]
  ring

private lemma smoothEquilibrium_gainK2_eq {Q : NondimParams} (hQ : Q.IsValid)
    {ε y1 y2 y3 : ℝ} (hε : ε ≠ 0) (heq : IsSmoothEquilibrium Q ε y1 y2 y3) :
    gainK2 Q ε y1 = (Q.a2 * Q.bStar ^ 2 / ε) * y2 * (1 - (Q.bStar / (2 * Q.alpha4)) * y2) := by
  have ha2 := hQ.a2_pos.ne'; have hb := hQ.bStar_pos.ne'; have hα4 := hQ.alpha4_pos.ne'
  rw [gainK2_def, (hasDerivAt_dimlessSigm (div_ne_zero hε ha2) _).deriv]
  set E : ℝ := Real.exp (-(y1 - Q.y02) / (ε / Q.a2))
  have hE : 1 + E ≠ 0 := by positivity
  have hy2 : y2 = (2 * Q.alpha4 / Q.bStar) * (1 / (1 + E)) := by
    simpa [E, dimlessSigm_def] using heq.2.1
  rw [hy2]
  field_simp [hε, ha2, hb, hα4, hE]
  ring

private lemma smoothEquilibrium_gainK3_eq {Q : NondimParams} (hQ : Q.IsValid)
    {ε y1 y2 y3 : ℝ} (hε : ε ≠ 0) (heq : IsSmoothEquilibrium Q ε y1 y2 y3) :
    gainK3 Q ε y1 = (Q.a3 / ε) * y3 * (1 - (Q.G / (2 * Q.alpha2)) * y3) := by
  have ha3 := hQ.a3_pos.ne'; have hG := hQ.G_pos.ne'; have hα2 := hQ.alpha2_pos.ne'
  rw [gainK3_def, (hasDerivAt_dimlessSigm (div_ne_zero hε ha3) _).deriv]
  set E : ℝ := Real.exp (-(y1 - Q.y03) / (ε / Q.a3))
  have hE : 1 + E ≠ 0 := by positivity
  have hy3 : y3 = (2 * Q.alpha2 / Q.G) * (1 / (1 + E)) := by
    simpa [E, dimlessSigm_def] using heq.2.2
  rw [hy3]
  field_simp [hε, ha3, hG, hα2, hE]
  ring

private lemma smoothEquilibrium_tendsto_y2_y3_of_tendsto_y1_off {Q : NondimParams} (hQ : Q.IsValid)
    {y1 y2 y3 : ℝ → ℝ} {y1Star : ℝ}
    (heq : ∀ᶠ ε : ℝ in 𝓝[>] 0, IsSmoothEquilibrium Q ε (y1 ε) (y2 ε) (y3 ε))
    (ht1 : Tendsto y1 (𝓝[>] 0) (𝓝 y1Star))
    (h2 : y1Star ≠ Q.y02) (h3 : y1Star ≠ Q.y03) :
    Tendsto y2 (𝓝[>] 0) (𝓝 (limEqY2 Q y1Star)) ∧
    Tendsto y3 (𝓝[>] 0) (𝓝 (limEqY3 Q y1Star)) := by
  have ha2 := hQ.a2_pos; have ha3 := hQ.a3_pos
  have hts2 : Tendsto (fun ε : ℝ ↦ dimlessSigm (ε / Q.a2) (y1 ε - Q.y02))
      (𝓝[>] 0) (𝓝 (heaviside (y1Star - Q.y02))) := by
    rcases lt_or_gt_of_ne h2 with hlt | hgt
    · rw [heaviside_of_nonpos (sub_nonpos.mpr hlt.le)]
      exact tendsto_dimlessSigm_along_lt (ht1.sub_const Q.y02) (sub_neg.mpr hlt) ha2
    · rw [heaviside_of_pos (sub_pos.mpr hgt)]
      exact tendsto_dimlessSigm_along_gt (ht1.sub_const Q.y02) (sub_pos.mpr hgt) ha2
  have hts3 : Tendsto (fun ε : ℝ ↦ dimlessSigm (ε / Q.a3) (y1 ε - Q.y03))
      (𝓝[>] 0) (𝓝 (heaviside (y1Star - Q.y03))) := by
    rcases lt_or_gt_of_ne h3 with hlt | hgt
    · rw [heaviside_of_nonpos (sub_nonpos.mpr hlt.le)]
      exact tendsto_dimlessSigm_along_lt (ht1.sub_const Q.y03) (sub_neg.mpr hlt) ha3
    · rw [heaviside_of_pos (sub_pos.mpr hgt)]
      exact tendsto_dimlessSigm_along_gt (ht1.sub_const Q.y03) (sub_pos.mpr hgt) ha3
  have hy2 : Tendsto y2 (𝓝[>] 0) (𝓝 (limEqY2 Q y1Star)) := by
    rw [limEqY2_def]
    refine Tendsto.congr' (heq.mono fun ε h ↦ h.2.1.symm)
      (hts2.const_mul (2 * Q.alpha4 / Q.bStar))
  have hy3 : Tendsto y3 (𝓝[>] 0) (𝓝 (limEqY3 Q y1Star)) := by
    rw [limEqY3_def]
    refine Tendsto.congr' (heq.mono fun ε h ↦ h.2.2.symm)
      (hts3.const_mul (2 * Q.alpha2 / Q.G))
  exact ⟨hy2, hy3⟩

/-- **Finite-`ε` Index `0` stability on `y_{eq₁}`, `y_{eq₃}` (`I₁`), and `y_{eq₄}^{(I₃)}` (`I₃`)**:
for any smooth equilibrium family `(y₁(ε), y₂(ε), y₃(ε))` converging as `ε → 0⁺` to a singular-limit
branch `(y₁*, y₂*, y₃*)` strictly off all three switching surfaces, all six eigenvalues of
`jacobian6D Q ε (y₁ ε) (y₂ ε) (y₃ ε)` have strictly negative real part for sufficiently small
`ε > 0`. -/
theorem isHurwitzStable_smoothEquilibrium_along_off_threshold {Q : NondimParams} (hQ : Q.IsValid)
    {y1 y2 y3 : ℝ → ℝ} {y1Star : ℝ}
    (heq : ∀ᶠ ε : ℝ in 𝓝[>] 0, IsSmoothEquilibrium Q ε (y1 ε) (y2 ε) (y3 ε))
    (ht1 : Tendsto y1 (𝓝[>] 0) (𝓝 y1Star))
    (h1 : limEqY3 Q y1Star - limEqY2 Q y1Star ≠ Q.y01)
    (h2 : y1Star ≠ Q.y02) (h3 : y1Star ≠ Q.y03) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      (jacobian6D Q ε (y1 ε) (y2 ε) (y3 ε)).IsHurwitzStable := by
  obtain ⟨ht2, ht3⟩ := smoothEquilibrium_tendsto_y2_y3_of_tendsto_y1_off hQ heq ht1 h2 h3
  exact (eventually_isHurwitzStable_jacobian6D_along hQ ht1 ht2 ht3 h1 h2 h3).mono
    fun _ h ↦ h.2

/-- **Finite-`ε` Index `1` (`y_{eq₂}` saddle pseudo-equilibrium)**: whenever `Q.IsValid` and
`G < min(G₃, G₄)`, any smooth equilibrium family `(y₁(ε), y₂(ε), y₃(ε))` approaching `y_{0,3}` as
`ε → 0⁺` has `jacobian6D Q ε (y₁ ε) (y₂ ε) (y₃ ε)` with strictly `1` eigenvalue in `{Re(z) > 0}`
and `5` eigenvalues in `{Re(z) < 0}` for all sufficiently small `ε > 0` (and such a smooth
equilibrium family exists by `exists_isSmoothEquilibrium_near_eqSaddle`). -/
theorem unstableRootCount_smoothEquilibrium_near_eqSaddle {Q : NondimParams} (hQ : Q.IsValid)
    (hG : Q.G < min (critG3 Q) (critG4 Q)) {y1 y2 y3 : ℝ → ℝ}
    (heq : ∀ᶠ ε : ℝ in 𝓝[>] 0, IsSmoothEquilibrium Q ε (y1 ε) (y2 ε) (y3 ε))
    (ht1 : Tendsto y1 (𝓝[>] 0) (𝓝 Q.y03)) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ((jacobian6D Q ε (y1 ε) (y2 ε) (y3 ε)).charpoly.map (algebraMap ℝ ℂ)).roots.countP
          (fun z : ℂ ↦ 0 < z.re) = 1 ∧
      ((jacobian6D Q ε (y1 ε) (y2 ε) (y3 ε)).charpoly.map (algebraMap ℝ ℂ)).roots.countP
          (fun z : ℂ ↦ z.re < 0) = 5 := by
  have hGpos := hQ.G_pos; have hb := hQ.bStar_pos; have hα4 := hQ.alpha4_pos
  have ha1 := hQ.a1_pos; have ha2 := hQ.a2_pos; have ha3 := hQ.a3_pos
  have hy01 := hQ.y01_pos; have hy03 := hQ.y03_pos; have hlt := hQ.y03_lt_y02
  have hG3 : Q.y01 < 2 * Q.alpha2 / Q.G := by
    have h := lt_of_lt_of_le hG (min_le_left _ _)
    rw [critG3_def, lt_div_iff₀ hy01, mul_comm Q.G Q.y01, ← lt_div_iff₀ hGpos] at h
    exact h
  have hG4 : Q.y03 < 2 / Q.G := by
    have h := lt_of_lt_of_le hG (min_le_right _ _)
    rw [critG4_def, lt_div_iff₀ hy03, mul_comm Q.G Q.y03, ← lt_div_iff₀ hGpos] at h
    exact h
  have ht2 : Tendsto y2 (𝓝[>] 0) (𝓝 0) := by
    have hs2 : Tendsto (fun ε : ℝ ↦ dimlessSigm (ε / Q.a2) (y1 ε - Q.y02)) (𝓝[>] 0) (𝓝 0) :=
      tendsto_dimlessSigm_along_lt (ht1.sub_const Q.y02) (sub_neg.mpr hlt) ha2
    simpa using Tendsto.congr' (heq.mono fun ε h ↦ h.2.1.symm)
      (hs2.const_mul (2 * Q.alpha4 / Q.bStar))
  have hs1 : Tendsto (fun ε : ℝ ↦ dimlessSigm (ε / Q.a1) (y3 ε - y2 ε - Q.y01))
      (𝓝[>] 0) (𝓝 ((Q.G / 2) * Q.y03)) := by
    refine Tendsto.congr' (heq.mono fun ε h ↦ ?_) (ht1.const_mul (Q.G / 2))
    rw [h.1]
    field_simp [hGpos.ne']
  have hw1 : Tendsto (fun ε : ℝ ↦ y3 ε - y2 ε - Q.y01) (𝓝[>] 0) (𝓝 0) :=
    tendsto_zero_of_tendsto_dimlessSigm_Ioo ha1 (mul_pos (half_pos hGpos) hy03)
      (by rw [← lt_div_iff₀' (half_pos hGpos)]; simpa [div_eq_mul_inv] using hG4) hs1
  have ht3 : Tendsto y3 (𝓝[>] 0) (𝓝 Q.y01) := by
    have hadd : (fun ε : ℝ ↦ (y3 ε - y2 ε - Q.y01) + y2 ε + Q.y01) = y3 := by
      ext ε
      ring
    simpa [hadd] using (hw1.add ht2).add_const Q.y01
  have hc1_pos : 0 < Q.a1 * Q.y03 * (1 - (Q.G / 2) * Q.y03) := by
    have hsub : 0 < 1 - (Q.G / 2) * Q.y03 := by
      have : (Q.G / 2) * Q.y03 < 1 := by
        rw [← lt_div_iff₀' (half_pos hGpos)]
        simpa [div_eq_mul_inv] using hG4
      linarith
    positivity
  have hc3_pos : 0 < Q.a3 * Q.y01 * (1 - (Q.G / (2 * Q.alpha2)) * Q.y01) := by
    have hα2 := hQ.alpha2_pos
    have hsub : 0 < 1 - (Q.G / (2 * Q.alpha2)) * Q.y01 := by
      have : (Q.G / (2 * Q.alpha2)) * Q.y01 < 1 := by
        rw [← lt_div_iff₀' (div_pos hGpos (mul_pos zero_lt_two hα2))]
        simpa [div_eq_mul_inv] using hG3
      linarith
    positivity
  have hpos_eps : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  have hk1_tend : Tendsto (fun ε : ℝ ↦ gainK1 Q ε (y2 ε) (y3 ε)) (𝓝[>] 0) atTop := by
    have hprod : Tendsto (fun ε : ℝ ↦
        (Q.a1 * y1 ε * (1 - (Q.G / 2) * y1 ε)) * ε⁻¹) (𝓝[>] 0) atTop :=
      Tendsto.pos_mul_atTop hc1_pos
        (((ht1.const_mul Q.a1).mul (tendsto_const_nhds.sub (ht1.const_mul (Q.G / 2)))))
        tendsto_inv_nhdsGT_zero
    refine hprod.congr' ((heq.and hpos_eps).mono fun ε ⟨h, hε⟩ ↦ ?_)
    dsimp only
    rw [smoothEquilibrium_gainK1_eq hQ hε.ne' h]
    ring
  have hk3_tend : Tendsto (fun ε : ℝ ↦ gainK3 Q ε (y1 ε)) (𝓝[>] 0) atTop := by
    have hprod : Tendsto (fun ε : ℝ ↦
        (Q.a3 * y3 ε * (1 - (Q.G / (2 * Q.alpha2)) * y3 ε)) * ε⁻¹) (𝓝[>] 0) atTop :=
      Tendsto.pos_mul_atTop hc3_pos
        (((ht3.const_mul Q.a3).mul
          (tendsto_const_nhds.sub (ht3.const_mul (Q.G / (2 * Q.alpha2))))))
        tendsto_inv_nhdsGT_zero
    refine hprod.congr' ((heq.and hpos_eps).mono fun ε ⟨h, hε⟩ ↦ ?_)
    dsimp only
    rw [smoothEquilibrium_gainK3_eq hQ hε.ne' h]
    ring
  have hk13_tend : Tendsto (fun ε : ℝ ↦ gainK1 Q ε (y2 ε) (y3 ε) * gainK3 Q ε (y1 ε))
      (𝓝[>] 0) atTop :=
    tendsto_mul_atTop_of_atTop hk1_tend hk3_tend
  have hK13_gt2 : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      2 < gainK1 Q ε (y2 ε) (y3 ε) * gainK3 Q ε (y1 ε) :=
    hk13_tend.eventually (Ioi_mem_atTop 2)
  have hc2 : ∀ᶠ ε : ℝ in 𝓝[>] 0, (Q.y02 - Q.y03) / 2 ≤ |y1 ε - Q.y02| := by
    have hlim : (Q.y02 - Q.y03) / 2 < ‖Q.y03 - Q.y02‖ := by
      rw [Real.norm_eq_abs, abs_sub_comm, abs_of_pos (sub_pos.mpr hlt)]
      exact half_lt_self (sub_pos.mpr hlt)
    simpa [Real.norm_eq_abs] using (ht1.sub_const Q.y02).norm.eventually (Ici_mem_nhds hlim)
  have hk1_poly_le : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      gainK1 Q ε (y2 ε) (y3 ε) ≤ Q.a1 / (2 * Q.G) * ε⁻¹ := by
    refine (heq.and hpos_eps).mono fun ε ⟨h, hε⟩ ↦ ?_
    rw [smoothEquilibrium_gainK1_eq hQ hε.ne' h]
    have hs_nonneg : 0 ≤ (Q.G / 2) * y1 ε := by
      rw [h.1]
      exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (dimlessSigm_pos _ _).le)
    have hquad : ((Q.G / 2) * y1 ε) * (1 - (Q.G / 2) * y1 ε) ≤ 1 / 4 := by
      nlinarith [sq_nonneg ((Q.G / 2) * y1 ε - 1 / 2)]
    have hcalc : (Q.a1 / ε) * y1 ε * (1 - (Q.G / 2) * y1 ε) =
        (2 * Q.a1 / Q.G) * (((Q.G / 2) * y1 ε) * (1 - (Q.G / 2) * y1 ε)) * ε⁻¹ := by
      field_simp [hGpos.ne', hε.ne']
    rw [hcalc]
    calc (2 * Q.a1 / Q.G) * (((Q.G / 2) * y1 ε) * (1 - (Q.G / 2) * y1 ε)) * ε⁻¹
        ≤ (2 * Q.a1 / Q.G) * (1 / 4) * ε⁻¹ := by
          gcongr
      _ = Q.a1 / (2 * Q.G) * ε⁻¹ := by ring
  have hk12_tend : Tendsto (fun ε : ℝ ↦ gainK1 Q ε (y2 ε) (y3 ε) * gainK2 Q ε (y1 ε))
      (𝓝[>] 0) (𝓝 0) := by
    set d2 : ℝ := (Q.y02 - Q.y03) / 2
    have hd2 : 0 < d2 := half_pos (sub_pos.mpr hlt)
    have h_le : ∀ᶠ ε : ℝ in 𝓝[>] 0,
        gainK1 Q ε (y2 ε) (y3 ε) * gainK2 Q ε (y1 ε) ≤
          (Q.a1 * Q.bStar * Q.alpha4 / (Q.G * d2 ^ 2 * Q.a2)) *
            ((d2 * Q.a2 / ε) ^ 2 * Real.exp (-(d2 * Q.a2 / ε))) := by
      refine (hk1_poly_le.and (hc2.and hpos_eps)).mono fun ε ⟨hk1b, hcd, hε⟩ ↦ ?_
      have hk2_nonneg : 0 ≤ gainK2 Q ε (y1 ε) := by
        rw [gainK2_def, (hasDerivAt_dimlessSigm (div_pos hε ha2).ne' _).deriv]
        positivity
      have hk2_le : gainK2 Q ε (y1 ε) ≤
          (2 * Q.bStar * Q.alpha4 / d2) *
            ((d2 * Q.a2 / ε) ^ 1 * Real.exp (-(d2 * Q.a2 / ε))) := by
        rw [gainK2_def]
        have h := mul_le_mul_of_nonneg_left
          (deriv_dimlessSigm_le_of_le_abs ha2 hd2 hε hcd)
          (by positivity : 0 ≤ 2 * Q.bStar * Q.alpha4)
        exact h.trans_eq (by ring)
      calc gainK1 Q ε (y2 ε) (y3 ε) * gainK2 Q ε (y1 ε)
          ≤ (Q.a1 / (2 * Q.G) * ε⁻¹) *
              ((2 * Q.bStar * Q.alpha4 / d2) *
                ((d2 * Q.a2 / ε) ^ 1 * Real.exp (-(d2 * Q.a2 / ε)))) :=
            mul_le_mul hk1b hk2_le hk2_nonneg (by positivity)
        _ = (Q.a1 * Q.bStar * Q.alpha4 / (Q.G * d2 ^ 2 * Q.a2)) *
              ((d2 * Q.a2 / ε) ^ 2 * Real.exp (-(d2 * Q.a2 / ε))) := by
            field_simp [hGpos.ne', hd2.ne', ha2.ne', hε.ne']
    have hu : Tendsto (fun ε : ℝ ↦ d2 * Q.a2 / ε) (𝓝[>] 0) atTop := by
      simpa [div_eq_mul_inv] using
        (tendsto_inv_nhdsGT_zero.const_mul_atTop (by positivity : 0 < d2 * Q.a2))
    have hlim : Tendsto (fun ε : ℝ ↦
        (Q.a1 * Q.bStar * Q.alpha4 / (Q.G * d2 ^ 2 * Q.a2)) *
          ((d2 * Q.a2 / ε) ^ 2 * Real.exp (-(d2 * Q.a2 / ε)))) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp hu).const_mul _
    have hnonneg : ∀ᶠ ε : ℝ in 𝓝[>] 0,
        0 ≤ gainK1 Q ε (y2 ε) (y3 ε) * gainK2 Q ε (y1 ε) := by
      refine hpos_eps.mono fun ε hε ↦ ?_
      rw [gainK1_def, gainK2_def, (hasDerivAt_dimlessSigm (div_pos hε ha1).ne' _).deriv,
        (hasDerivAt_dimlessSigm (div_pos hε ha2).ne' _).deriv]
      positivity
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim hnonneg h_le
  have hk12_small : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      gainK1 Q ε (y2 ε) (y3 ε) * gainK2 Q ε (y1 ε) * max 1 (Q.bStar⁻¹ ^ 2) < 1 := by
    have hlim : Tendsto (fun ε : ℝ ↦
        gainK1 Q ε (y2 ε) (y3 ε) * gainK2 Q ε (y1 ε) * max 1 (Q.bStar⁻¹ ^ 2))
        (𝓝[>] 0) (𝓝 0) := by
      simpa only [zero_mul] using hk12_tend.mul_const (max 1 (Q.bStar⁻¹ ^ 2))
    exact hlim.eventually (Iio_mem_nhds zero_lt_one)
  refine (hpos_eps.and (hK13_gt2.and hk12_small)).mono fun ε ⟨hε, hK13, hK12⟩ ↦ ?_
  rw [jacobian6D_def, charpoly_secondOrderJacMatrix]
  have hk1_0 : 0 ≤ gainK1 Q ε (y2 ε) (y3 ε) := by
    rw [gainK1_def, (hasDerivAt_dimlessSigm (div_pos hε ha1).ne' _).deriv]
    positivity
  have hk2_0 : 0 ≤ gainK2 Q ε (y1 ε) := by
    rw [gainK2_def, (hasDerivAt_dimlessSigm (div_pos hε ha2).ne' _).deriv]
    positivity
  exact unstableRootCount_saddle_perturbed hb (by linarith) (mul_nonneg hk1_0 hk2_0)
    (hK12.trans_le (le_min (by linarith) (by norm_num)))

/-- **Finite-`ε` Index `2` (`y_{eq₄}^{(I₂)}` Hopf pseudo-equilibrium)**: whenever `Q.IsValid` and
`G₁ < G < min(G₂, G₃)`, any smooth equilibrium family `(y₁(ε), y₂(ε), y₃(ε))` approaching
`y_{0,2}` as `ε → 0⁺` has `jacobian6D Q ε (y₁ ε) (y₂ ε) (y₃ ε)` with strictly `2` eigenvalues in
`{Re(z) > 0}` and `4` eigenvalues in `{Re(z) < 0}` for all sufficiently small `ε > 0` (and such a
smooth equilibrium family exists by `exists_isSmoothEquilibrium_near_eqHopfPseudo`). -/
theorem unstableRootCount_smoothEquilibrium_near_eqHopfPseudo {Q : NondimParams} (hQ : Q.IsValid)
    (hG1 : critG1 Q < Q.G) (hG23 : Q.G < min (critG2 Q) (critG3 Q)) {y1 y2 y3 : ℝ → ℝ}
    (heq : ∀ᶠ ε : ℝ in 𝓝[>] 0, IsSmoothEquilibrium Q ε (y1 ε) (y2 ε) (y3 ε))
    (ht1 : Tendsto y1 (𝓝[>] 0) (𝓝 Q.y02)) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ((jacobian6D Q ε (y1 ε) (y2 ε) (y3 ε)).charpoly.map (algebraMap ℝ ℂ)).roots.countP
          (fun z : ℂ ↦ 0 < z.re) = 2 ∧
      ((jacobian6D Q ε (y1 ε) (y2 ε) (y3 ε)).charpoly.map (algebraMap ℝ ℂ)).roots.countP
          (fun z : ℂ ↦ z.re < 0) = 4 := by
  have hGpos := hQ.G_pos; have hb := hQ.bStar_pos
  have hα2 := hQ.alpha2_pos; have hα4 := hQ.alpha4_pos
  have ha1 := hQ.a1_pos; have ha2 := hQ.a2_pos; have ha3 := hQ.a3_pos
  have hy01 := hQ.y01_pos; have hy02 := hQ.y02_pos; have hlt := hQ.y03_lt_y02
  have hG2 : Q.y02 < 2 / Q.G := by
    have h := lt_of_lt_of_le hG23 (min_le_left _ _)
    rw [critG2_def, lt_div_iff₀ hy02, mul_comm Q.G Q.y02, ← lt_div_iff₀ hGpos] at h
    exact h
  have hG3 : Q.y01 < 2 * Q.alpha2 / Q.G := by
    have h := lt_of_lt_of_le hG23 (min_le_right _ _)
    rw [critG3_def, lt_div_iff₀ hy01, mul_comm Q.G Q.y01, ← lt_div_iff₀ hGpos] at h
    exact h
  have hdiff_neg : 2 * Q.alpha2 / Q.G - Q.y01 < 2 * Q.alpha4 / Q.bStar := by
    have hden : 0 < Q.alpha4 + Q.y01 * Q.bStar / 2 := by positivity
    rw [critG1_def, div_lt_iff₀ hden] at hG1
    have h1 : 2 * Q.alpha2 < Q.G * (2 * Q.alpha4 / Q.bStar + Q.y01) := by
      calc 2 * Q.alpha2
          = (2 / Q.bStar) * (Q.alpha2 * Q.bStar) := by field_simp [hb.ne']
        _ < (2 / Q.bStar) * (Q.G * (Q.alpha4 + Q.y01 * Q.bStar / 2)) :=
            mul_lt_mul_of_pos_left hG1 (by positivity)
        _ = Q.G * (2 * Q.alpha4 / Q.bStar + Q.y01) := by field_simp [hb.ne']
    have h2 : 2 * Q.alpha2 / Q.G - Q.y01 = (2 * Q.alpha2 - Q.G * Q.y01) / Q.G := by
      field_simp [hGpos.ne']
    rw [h2, div_lt_iff₀ hGpos]
    linarith
  have ht3 : Tendsto y3 (𝓝[>] 0) (𝓝 (2 * Q.alpha2 / Q.G)) := by
    have hs3 : Tendsto (fun ε : ℝ ↦ dimlessSigm (ε / Q.a3) (y1 ε - Q.y03)) (𝓝[>] 0) (𝓝 1) :=
      tendsto_dimlessSigm_along_gt (ht1.sub_const Q.y03) (sub_pos.mpr hlt) ha3
    simpa using Tendsto.congr' (heq.mono fun ε h ↦ h.2.2.symm)
      (hs3.const_mul (2 * Q.alpha2 / Q.G))
  have hs1 : Tendsto (fun ε : ℝ ↦ dimlessSigm (ε / Q.a1) (y3 ε - y2 ε - Q.y01))
      (𝓝[>] 0) (𝓝 ((Q.G / 2) * Q.y02)) := by
    refine Tendsto.congr' (heq.mono fun ε h ↦ ?_) (ht1.const_mul (Q.G / 2))
    rw [h.1]
    field_simp [hGpos.ne']
  have hw1 : Tendsto (fun ε : ℝ ↦ y3 ε - y2 ε - Q.y01) (𝓝[>] 0) (𝓝 0) :=
    tendsto_zero_of_tendsto_dimlessSigm_Ioo ha1 (mul_pos (half_pos hGpos) hy02)
      (by rw [← lt_div_iff₀' (half_pos hGpos)]; simpa [div_eq_mul_inv] using hG2) hs1
  have ht2 : Tendsto y2 (𝓝[>] 0) (𝓝 (2 * Q.alpha2 / Q.G - Q.y01)) := by
    have hsub : (fun ε : ℝ ↦ y3 ε - (y3 ε - y2 ε - Q.y01) - Q.y01) = y2 := by
      ext ε
      ring
    simpa [hsub] using (ht3.sub hw1).sub_const Q.y01
  set y2Star : ℝ := 2 * Q.alpha2 / Q.G - Q.y01
  have hc1_pos : 0 < Q.a1 * Q.y02 * (1 - (Q.G / 2) * Q.y02) := by
    have hsub : 0 < 1 - (Q.G / 2) * Q.y02 := by
      have : (Q.G / 2) * Q.y02 < 1 := by
        rw [← lt_div_iff₀' (half_pos hGpos)]
        simpa [div_eq_mul_inv] using hG2
      linarith
    positivity
  have hc2_pos : 0 < Q.a2 * Q.bStar ^ 2 * y2Star * (1 - (Q.bStar / (2 * Q.alpha4)) * y2Star) := by
    have hy2s_pos : 0 < y2Star := sub_pos.mpr hG3
    have hsub : 0 < 1 - (Q.bStar / (2 * Q.alpha4)) * y2Star := by
      have : (Q.bStar / (2 * Q.alpha4)) * y2Star < 1 := by
        rw [← lt_div_iff₀' (div_pos hb (mul_pos zero_lt_two hα4))]
        simpa [div_eq_mul_inv] using hdiff_neg
      linarith
    positivity
  have hpos_eps : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  have hk1_tend : Tendsto (fun ε : ℝ ↦ gainK1 Q ε (y2 ε) (y3 ε)) (𝓝[>] 0) atTop := by
    have hprod : Tendsto (fun ε : ℝ ↦
        (Q.a1 * y1 ε * (1 - (Q.G / 2) * y1 ε)) * ε⁻¹) (𝓝[>] 0) atTop :=
      Tendsto.pos_mul_atTop hc1_pos
        (((ht1.const_mul Q.a1).mul (tendsto_const_nhds.sub (ht1.const_mul (Q.G / 2)))))
        tendsto_inv_nhdsGT_zero
    refine hprod.congr' ((heq.and hpos_eps).mono fun ε ⟨h, hε⟩ ↦ ?_)
    dsimp only
    rw [smoothEquilibrium_gainK1_eq hQ hε.ne' h]
    ring
  have hk2_tend : Tendsto (fun ε : ℝ ↦ gainK2 Q ε (y1 ε)) (𝓝[>] 0) atTop := by
    have hprod : Tendsto (fun ε : ℝ ↦
        (Q.a2 * Q.bStar ^ 2 * y2 ε * (1 - (Q.bStar / (2 * Q.alpha4)) * y2 ε)) * ε⁻¹)
        (𝓝[>] 0) atTop :=
      Tendsto.pos_mul_atTop hc2_pos
        (((ht2.const_mul (Q.a2 * Q.bStar ^ 2)).mul
          (tendsto_const_nhds.sub (ht2.const_mul (Q.bStar / (2 * Q.alpha4))))))
        tendsto_inv_nhdsGT_zero
    refine hprod.congr' ((heq.and hpos_eps).mono fun ε ⟨h, hε⟩ ↦ ?_)
    dsimp only
    rw [smoothEquilibrium_gainK2_eq hQ hε.ne' h]
    ring
  have hk12_tend : Tendsto (fun ε : ℝ ↦ gainK1 Q ε (y2 ε) (y3 ε) * gainK2 Q ε (y1 ε))
      (𝓝[>] 0) atTop :=
    tendsto_mul_atTop_of_atTop hk1_tend hk2_tend
  set K12Target : ℝ := Q.bStar * (1 + Q.bStar) ^ 2 + 2
  have hK12_gt : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      K12Target < gainK1 Q ε (y2 ε) (y3 ε) * gainK2 Q ε (y1 ε) :=
    hk12_tend.eventually (Ioi_mem_atTop K12Target)
  have hc3 : ∀ᶠ ε : ℝ in 𝓝[>] 0, (Q.y02 - Q.y03) / 2 ≤ |y1 ε - Q.y03| := by
    have hlim : (Q.y02 - Q.y03) / 2 < ‖Q.y02 - Q.y03‖ := by
      rw [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hlt)]
      exact half_lt_self (sub_pos.mpr hlt)
    simpa [Real.norm_eq_abs] using (ht1.sub_const Q.y03).norm.eventually (Ici_mem_nhds hlim)
  have hk1_poly_le : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      gainK1 Q ε (y2 ε) (y3 ε) ≤ Q.a1 / (2 * Q.G) * ε⁻¹ := by
    refine (heq.and hpos_eps).mono fun ε ⟨h, hε⟩ ↦ ?_
    rw [smoothEquilibrium_gainK1_eq hQ hε.ne' h]
    have hs_nonneg : 0 ≤ (Q.G / 2) * y1 ε := by
      rw [h.1]
      exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (dimlessSigm_pos _ _).le)
    have hquad : ((Q.G / 2) * y1 ε) * (1 - (Q.G / 2) * y1 ε) ≤ 1 / 4 := by
      nlinarith [sq_nonneg ((Q.G / 2) * y1 ε - 1 / 2)]
    have hcalc : (Q.a1 / ε) * y1 ε * (1 - (Q.G / 2) * y1 ε) =
        (2 * Q.a1 / Q.G) * (((Q.G / 2) * y1 ε) * (1 - (Q.G / 2) * y1 ε)) * ε⁻¹ := by
      field_simp [hGpos.ne', hε.ne']
    rw [hcalc]
    calc (2 * Q.a1 / Q.G) * (((Q.G / 2) * y1 ε) * (1 - (Q.G / 2) * y1 ε)) * ε⁻¹
        ≤ (2 * Q.a1 / Q.G) * (1 / 4) * ε⁻¹ := by
          gcongr
      _ = Q.a1 / (2 * Q.G) * ε⁻¹ := by ring
  have hk13_tend : Tendsto (fun ε : ℝ ↦ gainK1 Q ε (y2 ε) (y3 ε) * gainK3 Q ε (y1 ε))
      (𝓝[>] 0) (𝓝 0) := by
    set d3 : ℝ := (Q.y02 - Q.y03) / 2
    have hd3 : 0 < d3 := half_pos (sub_pos.mpr hlt)
    have h_le : ∀ᶠ ε : ℝ in 𝓝[>] 0,
        gainK1 Q ε (y2 ε) (y3 ε) * gainK3 Q ε (y1 ε) ≤
          (Q.a1 * Q.alpha2 / (Q.G ^ 2 * d3 ^ 2 * Q.a3)) *
            ((d3 * Q.a3 / ε) ^ 2 * Real.exp (-(d3 * Q.a3 / ε))) := by
      refine (hk1_poly_le.and (hc3.and hpos_eps)).mono fun ε ⟨hk1b, hcd, hε⟩ ↦ ?_
      have hk3_nonneg : 0 ≤ gainK3 Q ε (y1 ε) := by
        rw [gainK3_def, (hasDerivAt_dimlessSigm (div_pos hε ha3).ne' _).deriv]
        positivity
      have hk3_le : gainK3 Q ε (y1 ε) ≤
          (2 * Q.alpha2 / (Q.G * d3)) *
            ((d3 * Q.a3 / ε) ^ 1 * Real.exp (-(d3 * Q.a3 / ε))) := by
        rw [gainK3_def]
        have h := mul_le_mul_of_nonneg_left
          (deriv_dimlessSigm_le_of_le_abs ha3 hd3 hε hcd)
          (by positivity : 0 ≤ 2 * Q.alpha2 / Q.G)
        exact h.trans_eq (by field_simp [hGpos.ne', hd3.ne'])
      calc gainK1 Q ε (y2 ε) (y3 ε) * gainK3 Q ε (y1 ε)
          ≤ (Q.a1 / (2 * Q.G) * ε⁻¹) *
              ((2 * Q.alpha2 / (Q.G * d3)) *
                ((d3 * Q.a3 / ε) ^ 1 * Real.exp (-(d3 * Q.a3 / ε)))) :=
            mul_le_mul hk1b hk3_le hk3_nonneg (by positivity)
        _ = (Q.a1 * Q.alpha2 / (Q.G ^ 2 * d3 ^ 2 * Q.a3)) *
              ((d3 * Q.a3 / ε) ^ 2 * Real.exp (-(d3 * Q.a3 / ε))) := by
            field_simp [hGpos.ne', hd3.ne', ha3.ne', hε.ne']
    have hu : Tendsto (fun ε : ℝ ↦ d3 * Q.a3 / ε) (𝓝[>] 0) atTop := by
      simpa [div_eq_mul_inv] using
        (tendsto_inv_nhdsGT_zero.const_mul_atTop (by positivity : 0 < d3 * Q.a3))
    have hlim : Tendsto (fun ε : ℝ ↦
        (Q.a1 * Q.alpha2 / (Q.G ^ 2 * d3 ^ 2 * Q.a3)) *
          ((d3 * Q.a3 / ε) ^ 2 * Real.exp (-(d3 * Q.a3 / ε)))) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp hu).const_mul _
    have hnonneg : ∀ᶠ ε : ℝ in 𝓝[>] 0,
        0 ≤ gainK1 Q ε (y2 ε) (y3 ε) * gainK3 Q ε (y1 ε) := by
      refine hpos_eps.mono fun ε hε ↦ ?_
      rw [gainK1_def, gainK3_def, (hasDerivAt_dimlessSigm (div_pos hε ha1).ne' _).deriv,
        (hasDerivAt_dimlessSigm (div_pos hε ha3).ne' _).deriv]
      positivity
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim hnonneg h_le
  set mTarget : ℝ :=
    min 1 (2 * (1 + Q.bStar) * Real.sqrt Q.bStar *
      min (Q.bStar / 2) (1 / (1 + Q.bStar) ^ 2))
  have hmTarget_pos : 0 < mTarget :=
    lt_min zero_lt_one (mul_pos (mul_pos (mul_pos zero_lt_two (by positivity))
      (Real.sqrt_pos.mpr hb)) (lt_min (half_pos hb) (by positivity)))
  have hk13_small : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      gainK1 Q ε (y2 ε) (y3 ε) * gainK3 Q ε (y1 ε) * max 1 (Q.bStar ^ 2) < mTarget := by
    have hlim : Tendsto (fun ε : ℝ ↦
        gainK1 Q ε (y2 ε) (y3 ε) * gainK3 Q ε (y1 ε) * max 1 (Q.bStar ^ 2))
        (𝓝[>] 0) (𝓝 0) := by
      simpa only [zero_mul] using hk13_tend.mul_const (max 1 (Q.bStar ^ 2))
    exact hlim.eventually (Iio_mem_nhds hmTarget_pos)
  refine (hpos_eps.and (hK12_gt.and hk13_small)).mono fun ε ⟨hε, hK12, hK13⟩ ↦ ?_
  rw [jacobian6D_def, charpoly_secondOrderJacMatrix]
  have hk1_0 : 0 ≤ gainK1 Q ε (y2 ε) (y3 ε) := by
    rw [gainK1_def, (hasDerivAt_dimlessSigm (div_pos hε ha1).ne' _).deriv]
    positivity
  have hk3_0 : 0 ≤ gainK3 Q ε (y1 ε) := by
    rw [gainK3_def, (hasDerivAt_dimlessSigm (div_pos hε ha3).ne' _).deriv]
    positivity
  have hK12_b : Q.bStar * (1 + Q.bStar) ^ 2 <
      gainK1 Q ε (y2 ε) (y3 ε) * gainK2 Q ε (y1 ε) := by
    dsimp [K12Target] at hK12
    linarith
  have hm_le : mTarget ≤
      min ((gainK1 Q ε (y2 ε) (y3 ε) * gainK2 Q ε (y1 ε) - Q.bStar * (1 + Q.bStar) ^ 2) / 2)
        (2 * (1 + Q.bStar) * Real.sqrt Q.bStar *
          min (Q.bStar / 2)
            ((gainK1 Q ε (y2 ε) (y3 ε) * gainK2 Q ε (y1 ε) - Q.bStar * (1 + Q.bStar) ^ 2) /
              (2 * (1 + Q.bStar) ^ 2))) := by
    have hdiff2 : 2 <
        gainK1 Q ε (y2 ε) (y3 ε) * gainK2 Q ε (y1 ε) - Q.bStar * (1 + Q.bStar) ^ 2 := by
      dsimp [K12Target] at hK12
      linarith
    refine le_min ((min_le_left _ _).trans (by linarith)) ((min_le_right _ _).trans ?_)
    refine mul_le_mul_of_nonneg_left
      (le_min (min_le_left _ _) ((min_le_right _ _).trans ?_)) (by positivity)
    exact (by field_simp [(by positivity : (1 + Q.bStar) ≠ 0)] :
      1 / (1 + Q.bStar) ^ 2 = 2 / (2 * (1 + Q.bStar) ^ 2)).trans_le
      (div_le_div_of_nonneg_right hdiff2.le (by positivity : 0 ≤ 2 * (1 + Q.bStar) ^ 2))
  exact unstableRootCount_hopfPseudo_perturbed hb hK12_b (mul_nonneg hk1_0 hk3_0)
    (hK13.trans_le hm_le)

end Papers.arxiv_2411_16449
