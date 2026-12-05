module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Alexeev, Dustin G. Mixon, "The nerd
   snipers problem", arXiv:2409.06068, https://arxiv.org/abs/2409.06068. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_06068.DiskUnionAreaProof
public import Papers.arxiv_2409_06068.IntegrationBounds
public import Papers.arxiv_2409_06068.PoissonModel

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Change of Variables, Jacobian Determinant, and Reduced Integral for `c_n`

Rigorizes Section 3's change of variables for the nerd snipers problem:

- **Bijection `F : X_n → Y_n`**: `paramTuplePair`, `paramInverse`,
  `paramTuple_bijOn_XDomain_YSet`, and explicit inverse/recovery lemmas on `XDomain n` and
  `YSet n` for `2 ≤ n`.
- **Open domain and lower bound on `W_n`**: `XDomainOpen`, `isOpen_isValidAngleRatio`,
  `isOpen_XDomainOpen`, nullity of the `θ = 0` boundary (`image_paramTuple_XDomain_sdiff_eq_null`),
  and the one-disk lower bound `Real.pi ≤ closedFormW n θs ts`.
- **Jacobian determinant and integral transformation**: branch-cut-free factorization into the
  lower-triangular cumulative radial/angular map and the componentwise polar map `polarCoord.symm`,
  yielding the Jacobian determinant `r ^ (2 * n - 1) * ∏ j, ts j ^ (2 * (n - 1 - j.1) - 1)`.
- **Integrating out `θ` and `r`**: `integral_theta_r_exp_neg_mul_sq`, integrability
  (`integrableOn_angleRatio_diskUnionUnitArea`, `integrableOn_angleRatio_closedFormW`), and the
  reduced integral formulas `cCoeff_eq_integral_diskUnionUnitArea` and
  `cCoeff_eq_integral_closedFormW` for all `2 ≤ n`.

## Main declarations

* `Papers.«arxiv-2409.06068».paramTuplePair`,
  `Papers.«arxiv-2409.06068».paramInverse`,
  `Papers.«arxiv-2409.06068».paramTuple_mem_YSet_of_mem_XDomain`,
  `Papers.«arxiv-2409.06068».paramTuple_bijOn_XDomain_YSet`.
* `Papers.«arxiv-2409.06068».XDomainOpen`,
  `Papers.«arxiv-2409.06068».isOpen_isValidAngleRatio`,
  `Papers.«arxiv-2409.06068».isOpen_XDomainOpen`,
  `Papers.«arxiv-2409.06068».XDomainOpen_subset_XDomain`,
  `Papers.«arxiv-2409.06068».image_paramTuple_XDomain_sdiff_eq_null`,
  `Papers.«arxiv-2409.06068».pi_le_diskUnionUnitArea`,
  `Papers.«arxiv-2409.06068».pi_le_closedFormW_of_isValidAngleRatio`.
* `Papers.«arxiv-2409.06068».integral_theta_r_exp_neg_mul_sq`,
  `Papers.«arxiv-2409.06068».integrableOn_angleRatio_diskUnionUnitArea`,
  `Papers.«arxiv-2409.06068».integrableOn_angleRatio_closedFormW`,
  `Papers.«arxiv-2409.06068».cCoeff_eq_integral_diskUnionUnitArea`,
  `Papers.«arxiv-2409.06068».cCoeff_eq_integral_closedFormW`.

## Source correspondence

* `main.tex`, Section 3 (`\label{lem.change of variables}` and
  the Jacobian and `(θ, r)` integration preceding the quadrant decomposition).

-/

@[expose] public section

namespace Papers.arxiv_2409_06068

open EuclideanGeometry MeasureTheory Metric Set
open scoped BigOperators ENNReal InnerProductSpace Real

noncomputable section

/-! ### Section 1: Parametrization Bijection `F : X_n → Y_n` and Inverse Recovery -/

section Bijection

/-- Uncurried parametrization map on `(ℝ × (Fin (n - 1) → ℝ)) × (ℝ × (Fin (n - 1) → ℝ))`. -/
def paramTuplePair {n : ℕ}
    (p : (ℝ × (Fin (n - 1) → ℝ)) × (ℝ × (Fin (n - 1) → ℝ))) :
    Fin n → EuclideanSpace ℝ (Fin 2) :=
  paramTuple p.1.1 p.2.1 p.1.2 p.2.2

/-- Definitional unfolding of `paramTuplePair`. -/
theorem paramTuplePair_def {n : ℕ}
    (p : (ℝ × (Fin (n - 1) → ℝ)) × (ℝ × (Fin (n - 1) → ℝ))) :
    paramTuplePair p = paramTuple p.1.1 p.2.1 p.1.2 p.2.2 := rfl

/-- Evaluation of `paramTuplePair`. -/
@[simp]
theorem paramTuplePair_apply {n : ℕ}
    (p : (ℝ × (Fin (n - 1) → ℝ)) × (ℝ × (Fin (n - 1) → ℝ))) :
    paramTuplePair p = paramTuple p.1.1 p.2.1 p.1.2 p.2.2 := rfl

/-- Explicit inverse of `paramTuplePair` on `YSet n` for `2 ≤ n`. -/
def paramInverse {n : ℕ} (hn : 2 ≤ n) (y : Fin n → EuclideanSpace ℝ (Fin 2)) :
    (ℝ × (Fin (n - 1) → ℝ)) × (ℝ × (Fin (n - 1) → ℝ)) :=
  let h0 : 0 < n := by omega
  let a0 : ℝ := arg02pi (y ⟨0, h0⟩)
  let lift (i : Fin n) : ℝ :=
    let ai := arg02pi (y i)
    if ai < a0 then ai + 2 * Real.pi else ai
  let θs : Fin (n - 1) → ℝ := fun k ↦ lift ⟨k.1 + 1, by omega⟩ - lift ⟨k.1, by omega⟩
  let ts : Fin (n - 1) → ℝ := fun k ↦ ‖y ⟨k.1 + 1, by omega⟩‖ / ‖y ⟨k.1, by omega⟩‖
  ((a0, θs), (‖y ⟨0, h0⟩‖, ts))

private def liftAngle0 {n : ℕ} (hn : 0 < n) (y : Fin n → EuclideanSpace ℝ (Fin 2))
    (i : Fin n) : ℝ :=
  let a0 := arg02pi (y ⟨0, hn⟩)
  let ai := arg02pi (y i)
  if ai < a0 then ai + 2 * Real.pi else ai

private lemma theta_pos_of_Ioo {n : ℕ} (hn : 1 ≤ n) {θs : Fin (n - 1) → ℝ}
    (hθ : ∀ i : Fin n, totalTheta θs i ∈ Set.Ioo (Real.pi / 3) (5 * Real.pi / 3))
    (k : Fin (n - 1)) : 0 < θs k := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  have hk : totalTheta (n := m + 1) θs (Fin.castSucc k) ∈
      Set.Ioo (Real.pi / 3) (5 * Real.pi / 3) := hθ (Fin.castSucc k)
  rw [totalTheta_castSucc] at hk
  linarith [hk.1, Real.pi_pos]

private lemma cumAngle_nonneg_of_pos {n : ℕ} {θs : Fin (n - 1) → ℝ}
    (hθ : ∀ k : Fin (n - 1), 0 < θs k) (i : Fin n) : 0 ≤ cumAngle θs i :=
  Finset.sum_nonneg fun k _ ↦ (hθ k).le

private lemma cumAngle_lt_two_pi_of_valid {n : ℕ} {θs : Fin (n - 1) → ℝ}
    (hθ : ∀ i : Fin n, totalTheta θs i ∈ Set.Ioo (Real.pi / 3) (5 * Real.pi / 3))
    (hn : 1 ≤ n) (i : Fin n) : cumAngle θs i < 2 * Real.pi := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  have hlast := (hθ (Fin.last m)).1
  have hlast_eq : totalTheta (n := m + 1) θs (Fin.last m) =
      2 * Real.pi - ∑ k : Fin m, θs k := totalTheta_last (m := m) θs
  have hle : cumAngle θs i ≤ ∑ k : Fin m, θs k := by
    rw [cumAngle_def]; exact Finset.sum_le_univ_sum_of_nonneg fun k ↦ (theta_pos_of_Ioo hn hθ k).le
  linarith [hlast_eq ▸ hlast, Real.pi_pos]

private lemma cumAngle_strictMono_of_pos {n : ℕ} {θs : Fin (n - 1) → ℝ}
    (hθ : ∀ k : Fin (n - 1), 0 < θs k) : StrictMono (cumAngle θs) := by
  intro i j hij
  have hsub : Finset.univ.filter (fun k : Fin (n - 1) ↦ k.1 < i.1) ⊆
      Finset.univ.filter (fun k : Fin (n - 1) ↦ k.1 < j.1) := fun k hk ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; exact hk.trans hij
  have ha : (⟨i.1, by omega⟩ : Fin (n - 1)) ∈
      Finset.univ.filter (fun k : Fin (n - 1) ↦ k.1 < j.1) \
        Finset.univ.filter (fun k : Fin (n - 1) ↦ k.1 < i.1) := by
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, le_rfl,
      and_true]; exact hij
  rw [cumAngle_def, cumAngle_def, ← Finset.sum_sdiff hsub]
  linarith [lt_of_lt_of_le (hθ ⟨i.1, by omega⟩) (Finset.single_le_sum (fun k _ ↦ (hθ k).le) ha)]

private lemma cumAngle_step {n : ℕ} (k : Fin (n - 1)) (θs : Fin (n - 1) → ℝ) :
    cumAngle θs ⟨k.1 + 1, by omega⟩ - cumAngle θs ⟨k.1, by omega⟩ = θs k := by
  have hsub : Finset.univ.filter (fun j : Fin (n - 1) ↦ j.1 < k.1) ⊆
      Finset.univ.filter (fun j : Fin (n - 1) ↦ j.1 < k.1 + 1) := fun j hj ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; omega
  have hsdiff : Finset.univ.filter (fun j : Fin (n - 1) ↦ j.1 < k.1 + 1) \
      Finset.univ.filter (fun j : Fin (n - 1) ↦ j.1 < k.1) = {k} := by
    ext j; simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton, Fin.ext_iff]; omega
  rw [cumAngle_def, cumAngle_def, ← Finset.sum_sdiff hsub, hsdiff, Finset.sum_singleton]; ring

private lemma cumRad_step {n : ℕ} (k : Fin (n - 1)) (ts : Fin (n - 1) → ℝ) :
    cumRad ts ⟨k.1 + 1, by omega⟩ = ts k * cumRad ts ⟨k.1, by omega⟩ := by
  have hfilt : Finset.univ.filter (fun j : Fin (n - 1) ↦ j.1 < k.1 + 1) =
      insert k (Finset.univ.filter (fun j : Fin (n - 1) ↦ j.1 < k.1)) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.ext_iff]; omega
  rw [cumRad_def, cumRad_def, hfilt, Finset.prod_insert (by simp)]

/-- Norm of `paramTuple θ r θs ts i` for `0 ≤ r` and `0 < ts k`. -/
theorem norm_paramTuple {n : ℕ} {θ r : ℝ} (hr : 0 ≤ r) {θs ts : Fin (n - 1) → ℝ}
    (ht : ∀ k, 0 < ts k) (i : Fin n) :
    ‖paramTuple θ r θs ts i‖ = r * cumRad ts i := by
  rw [paramTuple_def, norm_smul, Real.norm_of_nonneg (mul_nonneg hr (cumRad_pos ht i).le),
    norm_unitDir, mul_one]

/-- Recovery of `θ` from `arg02pi` at index `0`. -/
theorem arg02pi_paramTuple_zero {n : ℕ} (hn : 1 ≤ n) {θ r : ℝ}
    (hθ : θ ∈ Set.Ico 0 (2 * Real.pi)) (hr : 0 < r) (θs ts : Fin (n - 1) → ℝ) :
    arg02pi (paramTuple θ r θs ts ⟨0, hn⟩) = θ := by
  apply arg02pi_of_polar hr hθ <;> simp [paramTuple_def, cumRad_mk_zero, cumAngle_mk_zero]

/-- Recovery of `r` from the norm at index `0`. -/
theorem norm_paramTuple_zero {n : ℕ} (hn : 1 ≤ n) (θ : ℝ) {r : ℝ} (hr : 0 ≤ r)
    (θs ts : Fin (n - 1) → ℝ) :
    ‖paramTuple θ r θs ts ⟨0, hn⟩‖ = r := by
  rw [paramTuple_def, cumRad_mk_zero, mul_one, norm_smul, Real.norm_of_nonneg hr,
    norm_unitDir, mul_one]

private lemma arg02pi_paramTuple_of_mem {n : ℕ} (hn : 1 ≤ n) {θ r : ℝ}
    (hθ0 : θ ∈ Set.Ico 0 (2 * Real.pi)) (hr : 0 < r) {θs ts : Fin (n - 1) → ℝ}
    (hθ_pos : ∀ k, 0 < θs k) (hca_lt : ∀ i, cumAngle θs i < 2 * Real.pi)
    (ht : ∀ k, 0 < ts k) (i : Fin n) :
    liftAngle0 hn (paramTuple θ r θs ts) i = θ + cumAngle θs i := by
  have hca_nn := cumAngle_nonneg_of_pos hθ_pos i
  have hca_lt_i := hca_lt i
  have hpos := mul_pos hr (cumRad_pos ht i)
  have ha0 := arg02pi_paramTuple_zero hn hθ0 hr θs ts
  dsimp only [liftAngle0]
  by_cases hsum : θ + cumAngle θs i < 2 * Real.pi
  · have hai : arg02pi (paramTuple θ r θs ts i) = θ + cumAngle θs i :=
      arg02pi_of_polar hpos ⟨by linarith [hθ0.1], hsum⟩
        (by rw [paramTuple_def, PiLp.smul_apply, smul_eq_mul, unitDir_apply_zero])
        (by rw [paramTuple_def, PiLp.smul_apply, smul_eq_mul, unitDir_apply_one])
    rw [ha0, hai]; split_ifs <;> first | rfl | linarith
  · push Not at hsum
    have hai : arg02pi (paramTuple θ r θs ts i) = θ + cumAngle θs i - 2 * Real.pi :=
      arg02pi_of_polar hpos ⟨by linarith, by linarith [hθ0.2]⟩
        (by rw [paramTuple_def, PiLp.smul_apply, smul_eq_mul, unitDir_apply_zero,
          Real.cos_sub_two_pi])
        (by rw [paramTuple_def, PiLp.smul_apply, smul_eq_mul, unitDir_apply_one,
          Real.sin_sub_two_pi])
    rw [ha0, hai]; split_ifs <;> linarith

/-- Forward inclusion `paramTuple θ r θs ts ∈ YSet n` for every point in `XDomain n` (`2 ≤ n`). -/
theorem paramTuple_mem_YSet_of_mem_XDomain {n : ℕ} (hn : 2 ≤ n)
    {p : (ℝ × (Fin (n - 1) → ℝ)) × (ℝ × (Fin (n - 1) → ℝ))} (hp : p ∈ XDomain n) :
    paramTuple p.1.1 p.2.1 p.1.2 p.2.2 ∈ YSet n := by
  rcases hp with ⟨hθ0, hr, hval⟩
  have hn1 : 1 ≤ n := by omega
  have ht_pos := (totalT_pos_iff hn1 p.2.2).mp fun i ↦ (hval i).2.1
  have hsnipe_unit := sniping_of_mem_domain hn (fun i ↦ (hval i).1) ht_pos
    (fun i hi ↦ (hval i).2.2 hi)
  have hθ_pos := theta_pos_of_Ioo hn1 (fun i ↦ (hval i).1)
  have hca_lt := cumAngle_lt_two_pi_of_valid (fun i ↦ (hval i).1) hn1
  refine ⟨⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩, fun h0 i j hij ↦ ?_⟩
  · rw [← norm_pos_iff, norm_paramTuple hr.le ht_pos i]; exact mul_pos hr (cumRad_pos ht_pos i)
  · have hnorm_eq : ‖paramTuple p.1.1 p.2.1 p.1.2 p.2.2 i‖ =
        p.2.1 * ‖unitTuple p.1.2 p.2.2 i‖ := by
      rw [norm_paramTuple hr.le ht_pos i, norm_unitTuple ht_pos i]
    have hdist_eq : dist (paramTuple p.1.1 p.2.1 p.1.2 p.2.2 i)
        (paramTuple p.1.1 p.2.1 p.1.2 p.2.2 j) =
        p.2.1 * dist (unitTuple p.1.2 p.2.2 i) (unitTuple p.1.2 p.2.2 j) := by
      rw [paramTuple_eq_smul_planarRot, paramTuple_eq_smul_planarRot, dist_eq_norm, ← smul_sub,
        ← map_sub, norm_smul, Real.norm_of_nonneg hr.le, (planarRot p.1.1).norm_map, dist_eq_norm]
    rw [hnorm_eq, hdist_eq]
    exact mul_lt_mul_of_pos_left ((le_max_left _ _).trans_lt (hsnipe_unit i j hij)) hr
  · change liftAngle0 h0 (paramTuple p.1.1 p.2.1 p.1.2 p.2.2) i <
      liftAngle0 h0 (paramTuple p.1.1 p.2.1 p.1.2 p.2.2) j
    rw [arg02pi_paramTuple_of_mem h0 hθ0 hr hθ_pos hca_lt ht_pos i,
      arg02pi_paramTuple_of_mem h0 hθ0 hr hθ_pos hca_lt ht_pos j]
    linarith [cumAngle_strictMono_of_pos hθ_pos hij]

/-- Left inverse: `paramInverse` recovers any point of `XDomain n` from its image under
`paramTuplePair`. -/
theorem paramInverse_paramTuplePair {n : ℕ} (hn : 2 ≤ n)
    {p : (ℝ × (Fin (n - 1) → ℝ)) × (ℝ × (Fin (n - 1) → ℝ))} (hp : p ∈ XDomain n) :
    paramInverse hn (paramTuplePair p) = p := by
  rcases p with ⟨⟨θ, θs⟩, ⟨r, ts⟩⟩; rcases hp with ⟨hθ0, hr, hval⟩
  have ht_pos := (totalT_pos_iff (by omega : 1 ≤ n) ts).mp fun i ↦ (hval i).2.1
  have hθ_pos := theta_pos_of_Ioo (by omega) (fun i ↦ (hval i).1)
  have hca_lt := cumAngle_lt_two_pi_of_valid (fun i ↦ (hval i).1) (by omega)
  ext <;> simp only [paramTuplePair_apply]
  · exact arg02pi_paramTuple_zero (by omega) hθ0 hr θs ts
  · rename_i k
    change liftAngle0 (by omega) (paramTuple θ r θs ts) ⟨k.1 + 1, by omega⟩ -
        liftAngle0 (by omega) (paramTuple θ r θs ts) ⟨k.1, by omega⟩ = θs k
    rw [arg02pi_paramTuple_of_mem (by omega) hθ0 hr hθ_pos hca_lt ht_pos ⟨k.1 + 1, by omega⟩,
      arg02pi_paramTuple_of_mem (by omega) hθ0 hr hθ_pos hca_lt ht_pos ⟨k.1, by omega⟩]
    linarith [cumAngle_step k θs]
  · exact norm_paramTuple_zero (by omega) θ hr.le θs ts
  · rename_i k
    change ‖paramTuple θ r θs ts ⟨k.1 + 1, by omega⟩‖ /
        ‖paramTuple θ r θs ts ⟨k.1, by omega⟩‖ = ts k
    rw [norm_paramTuple hr.le ht_pos ⟨k.1 + 1, by omega⟩,
      norm_paramTuple hr.le ht_pos ⟨k.1, by omega⟩, cumRad_step k ts]
    have h2 : cumRad ts ⟨k.1, by omega⟩ ≠ 0 := (cumRad_pos ht_pos _).ne'
    field_simp [hr.ne', h2]

private lemma cumAngle_paramInverse {n : ℕ} (hn : 2 ≤ n)
    (y : Fin n → EuclideanSpace ℝ (Fin 2)) (i : Fin n) :
    cumAngle (paramInverse hn y).1.2 i =
      liftAngle0 (by omega) y i - liftAngle0 (by omega) y ⟨0, by omega⟩ := by
  have h0 : 0 < n := by omega
  rcases i with ⟨i, hi⟩; induction i with
  | zero => rw [show (⟨0, hi⟩ : Fin n) = ⟨0, h0⟩ from rfl, cumAngle_mk_zero, sub_self]
  | succ m ih =>
    have hstep := cumAngle_step ⟨m, by omega⟩ (paramInverse hn y).1.2; dsimp only at hstep
    have hinv : (paramInverse hn y).1.2 ⟨m, by omega⟩ =
        liftAngle0 h0 y ⟨m + 1, hi⟩ - liftAngle0 h0 y ⟨m, by omega⟩ := rfl
    rw [sub_eq_iff_eq_add.mp hstep, hinv, ih (by omega)]; ring

private lemma cumRad_paramInverse {n : ℕ} (hn : 2 ≤ n)
    {y : Fin n → EuclideanSpace ℝ (Fin 2)} (hy0 : ∀ i : Fin n, y i ≠ 0) (i : Fin n) :
    cumRad (paramInverse hn y).2.2 i = ‖y i‖ / ‖y ⟨0, by omega⟩‖ := by
  rcases i with ⟨i, hi⟩; induction i with
  | zero => rw [cumRad_mk_zero, div_self (norm_ne_zero_iff.mpr (hy0 _))]
  | succ m ih =>
    have hstep := cumRad_step ⟨m, by omega⟩ (paramInverse hn y).2.2; dsimp only at hstep
    have hinv : (paramInverse hn y).2.2 ⟨m, by omega⟩ =
        ‖y ⟨m + 1, hi⟩‖ / ‖y ⟨m, by omega⟩‖ := rfl
    have hne : ‖y ⟨m, by omega⟩‖ ≠ 0 := norm_ne_zero_iff.mpr (hy0 _)
    rw [hstep, hinv, ih (by omega)]; field_simp [hne]

private lemma liftAngle0_zero {n : ℕ} (hn : 0 < n) (y : Fin n → EuclideanSpace ℝ (Fin 2)) :
    liftAngle0 hn y ⟨0, hn⟩ = arg02pi (y ⟨0, hn⟩) := by
  dsimp only [liftAngle0]; split_ifs with h <;> first | exact absurd h (lt_irrefl _) | rfl

private lemma unitDir_liftAngle0 {n : ℕ} (hn : 0 < n) (y : Fin n → EuclideanSpace ℝ (Fin 2))
    (i : Fin n) : unitDir (liftAngle0 hn y i) = unitDir (arg02pi (y i)) := by
  dsimp only [liftAngle0]; split_ifs <;> first | exact unitDir_add_two_pi _ | rfl

private lemma liftAngle0_mem_Ico {n : ℕ} (hn : 0 < n) (y : Fin n → EuclideanSpace ℝ (Fin 2))
    (i : Fin n) :
    liftAngle0 hn y i ∈ Set.Ico (arg02pi (y ⟨0, hn⟩)) (arg02pi (y ⟨0, hn⟩) + 2 * Real.pi) := by
  dsimp only [liftAngle0]; have ha0 := arg02pi_mem_Ico (y ⟨0, hn⟩)
  have hai := arg02pi_mem_Ico (y i)
  split_ifs with h
  · exact ⟨by linarith [hai.1, ha0.2], by linarith⟩
  · exact ⟨not_lt.mp h, by linarith [hai.2, ha0.1]⟩

/-- Right inverse: `paramTuplePair (paramInverse hn y) = y` for every `y ∈ YSet n`. -/
theorem paramTuplePair_paramInverse {n : ℕ} (hn : 2 ≤ n)
    {y : Fin n → EuclideanSpace ℝ (Fin 2)} (hy : y ∈ YSet n) :
    paramTuplePair (paramInverse hn y) = y := by
  rcases hy with ⟨hpair, _⟩
  ext i j
  change (paramTuple (arg02pi (y ⟨0, by omega⟩)) ‖y ⟨0, by omega⟩‖
      (paramInverse hn y).1.2 (paramInverse hn y).2.2 i) j = y i j
  rw [paramTuple_def, cumRad_paramInverse hn hpair.ne_zero i,
    cumAngle_paramInverse hn y i, liftAngle0_zero (by omega) y,
    add_sub_cancel, unitDir_liftAngle0 (by omega) y i]
  have hne : ‖y ⟨0, by omega⟩‖ ≠ 0 := norm_ne_zero_iff.mpr (hpair.ne_zero _)
  have hmul : ‖y ⟨0, by omega⟩‖ * (‖y i‖ / ‖y ⟨0, by omega⟩‖) = ‖y i‖ := by field_simp [hne]
  rw [hmul, PiLp.smul_apply, smul_eq_mul]
  have hcoord := eq_norm_mul_cos_sin_arg02pi (y i)
  fin_cases j
  · change ‖y i‖ * unitDir (arg02pi (y i)) 0 = y i 0; rw [unitDir_apply_zero, hcoord.1]
  · change ‖y i‖ * unitDir (arg02pi (y i)) 1 = y i 1; rw [unitDir_apply_one, hcoord.2]

private lemma totalTheta_paramInverse_eq {n : ℕ} (hn : 2 ≤ n)
    (y : Fin n → EuclideanSpace ℝ (Fin 2)) (i : Fin n) :
    totalTheta (paramInverse hn y).1.2 i =
      if h : i.1 < n - 1 then liftAngle0 (by omega) y ⟨i.1 + 1, by omega⟩ -
          liftAngle0 (by omega) y i
      else liftAngle0 (by omega) y ⟨0, by omega⟩ + 2 * Real.pi -
          liftAngle0 (by omega) y ⟨n - 1, by omega⟩ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · have htl := totalTheta_last (m := m) (paramInverse hn y).1.2
    rw [htl, dite_eq_right (by simp)]
    have hsum : ∑ k : Fin m, (paramInverse hn y).1.2 k =
        cumAngle (paramInverse hn y).1.2 ⟨m, by omega⟩ := by
      rw [cumAngle_def]; congr 1; ext k; simp
    rw [hsum, cumAngle_paramInverse hn y ⟨m, by omega⟩,
      show (⟨m + 1 - 1, by omega⟩ : Fin (m + 1)) = ⟨m, by omega⟩ from
        Fin.ext (by simp)]
    ring
  · rw [totalTheta_castSucc, dite_eq_left (by simp)]
    change liftAngle0 (by omega) y ⟨j.1 + 1, by omega⟩ -
      liftAngle0 (by omega) y ⟨j.1, by omega⟩ = _; rfl

private lemma totalT_paramInverse_eq {n : ℕ} (hn : 2 ≤ n)
    {y : Fin n → EuclideanSpace ℝ (Fin 2)} (hy0 : ∀ i : Fin n, y i ≠ 0) (i : Fin n) :
    totalT (paramInverse hn y).2.2 i = ‖y (cyclicNext i)‖ / ‖y i‖ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · have htl := totalT_last (m := m) (paramInverse hn y).2.2
    have hcn : cyclicNext (Fin.last m) = ⟨0, by omega⟩ := by
      ext; rw [cyclicNext_val]; simp
    have hprod : ∏ k : Fin m, (paramInverse hn y).2.2 k =
        cumRad (paramInverse hn y).2.2 ⟨m, by omega⟩ := by
      rw [cumRad_def]; congr 1; ext k; simp
    rw [htl, hprod, cumRad_paramInverse hn hy0 ⟨m, by omega⟩, inv_div, hcn]
    rfl
  · rw [totalT_castSucc]
    have hcn : cyclicNext (Fin.castSucc j) = ⟨j.1 + 1, by omega⟩ := by
      ext; rw [cyclicNext_val]; simp [show j.1 + 1 < m + 1 by omega]
    rw [hcn]; change ‖y ⟨j.1 + 1, by omega⟩‖ / ‖y ⟨j.1, by omega⟩‖ = _; rfl

private lemma cos_totalTheta_paramInverse {n : ℕ} (hn : 2 ≤ n)
    (y : Fin n → EuclideanSpace ℝ (Fin 2)) (i : Fin n) :
    Real.cos (totalTheta (paramInverse hn y).1.2 i) =
      Real.cos (arg02pi (y i) - arg02pi (y (cyclicNext i))) := by
  rw [totalTheta_paramInverse_eq hn y i]
  split_ifs with h
  · have hcn : cyclicNext i = ⟨i.1 + 1, by omega⟩ := by
      ext; rw [cyclicNext_val]; simp [show i.1 + 1 < n by omega]
    rw [hcn, ← Real.cos_neg, neg_sub, ← inner_unitDir_unitDir,
      unitDir_liftAngle0 (by omega) y i, unitDir_liftAngle0 (by omega) y ⟨i.1 + 1, by omega⟩,
      inner_unitDir_unitDir]
  · have hi : i = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    have hcn : cyclicNext i = ⟨0, by omega⟩ := by
      ext; rw [cyclicNext_val]; simp [show ¬ (i.1 + 1 < n) by omega]
    rw [hcn, show (liftAngle0 (by omega) y ⟨0, by omega⟩ + 2 * Real.pi -
        liftAngle0 (by omega) y ⟨n - 1, by omega⟩) =
        (liftAngle0 (by omega) y ⟨0, by omega⟩ -
          liftAngle0 (by omega) y ⟨n - 1, by omega⟩) + 2 * Real.pi by ring,
      Real.cos_add_two_pi, ← Real.cos_neg, neg_sub, ← inner_unitDir_unitDir,
      unitDir_liftAngle0 (by omega) y ⟨n - 1, by omega⟩,
      unitDir_liftAngle0 (by omega) y ⟨0, by omega⟩, inner_unitDir_unitDir, ← hi]

private lemma cos_lt_half_implies_mem_Ioo {θ : ℝ} (hθ0 : 0 < θ) (hθ2 : θ < 2 * Real.pi)
    (hcos : Real.cos θ < 1 / 2) :
    θ ∈ Set.Ioo (Real.pi / 3) (5 * Real.pi / 3) := by
  constructor <;> by_contra hle <;> push Not at hle
  · have hge : 1 / 2 ≤ Real.cos θ := by
      rw [← Real.cos_pi_div_three]
      exact Real.strictAntiOn_cos.antitoneOn ⟨hθ0.le, hle.trans (by linarith [Real.pi_pos])⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hle
    linarith
  · have hge : 1 / 2 ≤ Real.cos θ := by
      rw [← Real.cos_two_pi_sub, ← Real.cos_pi_div_three]
      exact Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith)
    linarith

/-- Any `y ∈ YSet n` (`2 ≤ n`) maps under `paramInverse hn` into `XDomain n`. -/
theorem paramInverse_mem_XDomain {n : ℕ} (hn : 2 ≤ n)
    {y : Fin n → EuclideanSpace ℝ (Fin 2)} (hy : y ∈ YSet n) :
    paramInverse hn y ∈ XDomain n := by
  rcases hy with ⟨hpair, hccw⟩
  have h0 : 0 < n := by omega
  refine ⟨arg02pi_mem_Ico (y ⟨0, h0⟩), norm_pos_iff.mpr (hpair.ne_zero ⟨0, h0⟩), fun i ↦ ?_⟩
  have hmono : StrictMono (liftAngle0 h0 y) := hccw h0
  have hi_ne : i ≠ cyclicNext i := (cyclicNext_ne hn i).symm
  have hti_pos : 0 < totalT (paramInverse hn y).2.2 i := by
    rw [totalT_paramInverse_eq hn hpair.ne_zero i]
    exact div_pos (norm_pos_iff.mpr (hpair.ne_zero _)) (norm_pos_iff.mpr (hpair.ne_zero _))
  have hθi_bounds : totalTheta (paramInverse hn y).1.2 i ∈ Set.Ioo 0 (2 * Real.pi) := by
    rw [totalTheta_paramInverse_eq hn y i]; split_ifs with h
    · have h1 := hmono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.1) : i < ⟨i.1 + 1, by omega⟩)
      have hm1 := liftAngle0_mem_Ico h0 y i
      have hm2 := liftAngle0_mem_Ico h0 y ⟨i.1 + 1, by omega⟩
      exact ⟨by linarith, by linarith [hm1.1, hm2.2]⟩
    · have h1 := hmono (Fin.mk_lt_mk.mpr (by omega) : (⟨0, h0⟩ : Fin n) < ⟨n - 1, by omega⟩)
      have hm0 := liftAngle0_zero h0 y
      have hm_last := liftAngle0_mem_Ico h0 y ⟨n - 1, by omega⟩
      exact ⟨by linarith [hm0, hm_last.2], by linarith [hm0, h1]⟩
  have hcos_lt : Real.cos (totalTheta (paramInverse hn y).1.2 i) < 1 / 2 := by
    rw [cos_totalTheta_paramInverse hn y i, Real.cos_sub, cos_arg02pi, cos_arg02pi,
      sin_arg02pi, sin_arg02pi, ← Real.cos_sub]
    exact cos_arg_sub_lt_half_of_closerToOrigin (hpair.closerToOrigin hi_ne)
      (hpair.closerToOrigin hi_ne.symm)
  refine ⟨cos_lt_half_implies_mem_Ioo hθi_bounds.1 hθi_bounds.2 hcos_lt, hti_pos, fun hac ↦ ?_⟩
  have hcos_pos : 0 < 2 * Real.cos (totalTheta (paramInverse hn y).1.2 i) := by
    rcases hac with hI | hIV
    · exact (two_cos_bounds_I hI).1
    · exact (two_cos_bounds_IV hIV).1
  have hp0 : 0 < ‖y i‖ := norm_pos_iff.mpr (hpair.ne_zero i)
  have hq0 : 0 < ‖y (cyclicNext i)‖ := norm_pos_iff.mpr (hpair.ne_zero (cyclicNext i))
  have hin : ⟪y i, y (cyclicNext i)⟫_ℝ =
      ‖y i‖ * ‖y (cyclicNext i)‖ * Real.cos (totalTheta (paramInverse hn y).1.2 i) := by
    have hvec (z : EuclideanSpace ℝ (Fin 2)) : z = ‖z‖ • unitDir (arg02pi z) := by
      ext j; have hc := eq_norm_mul_cos_sin_arg02pi z
      rw [PiLp.smul_apply, smul_eq_mul]; fin_cases j
      · change z 0 = ‖z‖ * unitDir (arg02pi z) 0; rw [unitDir_apply_zero, hc.1]
      · change z 1 = ‖z‖ * unitDir (arg02pi z) 1; rw [unitDir_apply_one, hc.2]
    conv_lhs => rw [hvec (y i), hvec (y (cyclicNext i))]
    rw [inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
      inner_unitDir_unitDir, ← cos_totalTheta_paramInverse hn y i]; ring
  have hsn := hpair.max_norm_lt_dist hi_ne
  have h1 : 2 * ⟪y i, y (cyclicNext i)⟫_ℝ < ‖y i‖ ^ 2 :=
    two_mul_inner_lt_norm_sq_of_dist_gt ((le_max_right _ _).trans_lt hsn)
  have h2 : 2 * ⟪y i, y (cyclicNext i)⟫_ℝ < ‖y (cyclicNext i)‖ ^ 2 := by
    rw [real_inner_comm]
    exact two_mul_inner_lt_norm_sq_of_dist_gt
      (by rw [dist_comm]; exact (le_max_left _ _).trans_lt hsn)
  rw [hin] at h1 h2; rw [totalT_paramInverse_eq hn hpair.ne_zero i]
  exact ⟨(lt_div_iff₀ hp0).mpr (lt_of_mul_lt_mul_left (by nlinarith) hq0.le),
    (div_lt_div_iff₀ hp0 hcos_pos).mpr
      (by rw [one_mul]; exact lt_of_mul_lt_mul_left (by nlinarith) hp0.le)⟩

/-- `paramTuplePair` restricts to a bijection from `XDomain n` onto `YSet n` for every
`2 ≤ n`. -/
theorem paramTuple_bijOn_XDomain_YSet {n : ℕ} (hn : 2 ≤ n) :
    Set.BijOn (fun p ↦ paramTuple p.1.1 p.2.1 p.1.2 p.2.2) (XDomain n) (YSet n) := by
  refine ⟨fun p hp ↦ paramTuple_mem_YSet_of_mem_XDomain hn hp,
    fun p₁ hp₁ p₂ hp₂ heq ↦ ?_, fun y hy ↦ ?_⟩
  · have h1 := paramInverse_paramTuplePair hn hp₁
    have h2 := paramInverse_paramTuplePair hn hp₂
    change paramInverse hn (paramTuplePair p₁) = p₁ at h1
    change paramInverse hn (paramTuplePair p₂) = p₂ at h2
    rw [← h1, ← h2]; exact congrArg (paramInverse hn) heq
  · exact ⟨paramInverse hn y, paramInverse_mem_XDomain hn hy, paramTuplePair_paramInverse hn hy⟩

end Bijection

/-! ### Section 2: Open Domain `XDomainOpen`, Null Boundary, and Lower Bound `π ≤ W_n` -/

section OpenDomainAndPositivity

/-- Open subset of `XDomain n` obtained by requiring `0 < θ` (i.e. `θ ∈ (0, 2π)`). -/
def XDomainOpen (n : ℕ) : Set ((ℝ × (Fin (n - 1) → ℝ)) × (ℝ × (Fin (n - 1) → ℝ))) :=
  {p ∈ XDomain n | 0 < p.1.1}

/-- Definitional unfolding of `XDomainOpen`. -/
theorem XDomainOpen_def (n : ℕ) :
    XDomainOpen n = {p ∈ XDomain n | 0 < p.1.1} := rfl

/-- Membership characterization for `XDomainOpen`. -/
@[simp, grind =]
theorem mem_XDomainOpen_iff {n : ℕ}
    (p : (ℝ × (Fin (n - 1) → ℝ)) × (ℝ × (Fin (n - 1) → ℝ))) :
    p ∈ XDomainOpen n ↔
      p.1.1 ∈ Set.Ioo 0 (2 * Real.pi) ∧ 0 < p.2.1 ∧ isValidAngleRatio p.1.2 p.2.2 := by
  rw [XDomainOpen_def, Set.mem_ofPred_eq, mem_XDomain_iff, Set.mem_Ioo, Set.mem_Ico]
  exact ⟨fun ⟨⟨⟨_, hhi⟩, hr, hv⟩, h0⟩ ↦ ⟨⟨h0, hhi⟩, hr, hv⟩,
    fun ⟨⟨h0, hhi⟩, hr, hv⟩ ↦ ⟨⟨⟨h0.le, hhi⟩, hr, hv⟩, h0⟩⟩

/-- Inclusion `XDomainOpen n ⊆ XDomain n`. -/
theorem XDomainOpen_subset_XDomain (n : ℕ) : XDomainOpen n ⊆ XDomain n :=
  fun _ hp ↦ hp.1

private lemma isValidAngleRatio_open_iff {n : ℕ} (θs ts : Fin (n - 1) → ℝ) :
    isValidAngleRatio θs ts ↔
      ∀ i : Fin n,
        totalTheta θs i ∈ Set.Ioo (Real.pi / 3) (5 * Real.pi / 3) ∧
        0 < totalT ts i ∧
        max 1 (totalT ts i ^ 2) <
          1 + totalT ts i ^ 2 - 2 * totalT ts i * Real.cos (totalTheta θs i) := by
  constructor
  · intro hv i; rcases hv i with ⟨hθ, ht, hac⟩; refine ⟨hθ, ht, ?_⟩
    by_cases hcos : Real.cos (totalTheta θs i) ≤ 0
    · have h2 : 0 ≤ -(2 * totalT ts i * Real.cos (totalTheta θs i)) :=
        neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg zero_le_two ht.le) hcos)
      exact max_lt (by linarith [sq_pos_of_pos ht]) (by linarith)
    · push Not at hcos
      have hm : totalTheta θs i ∈ Set.Ioo (Real.pi / 3) (Real.pi / 2) ∪
          Set.Ioo (3 * Real.pi / 2) (5 * Real.pi / 3) := by
        by_cases h1 : totalTheta θs i < Real.pi / 2
        · exact Or.inl ⟨hθ.1, h1⟩
        · push Not at h1
          by_cases h2 : totalTheta θs i ≤ 3 * Real.pi / 2
          · exfalso; linarith [Real.cos_nonpos_of_pi_div_two_le_of_le h1 (by linarith)]
          · push Not at h2; exact Or.inr ⟨h2, hθ.2⟩
      have ht_mem := hac hm
      have hlt1 : 2 * totalT ts i * Real.cos (totalTheta θs i) < 1 := by
        have := (lt_div_iff₀ (mul_pos zero_lt_two hcos)).mp ht_mem.2; linarith
      have hlt2 : 2 * totalT ts i * Real.cos (totalTheta θs i) < totalT ts i ^ 2 := by
        have := ht_mem.1; nlinarith [ht]
      exact max_lt (by linarith) (by linarith)
  · intro hv i; rcases hv i with ⟨hθ, ht, hmax⟩; refine ⟨hθ, ht, fun hac ↦ ?_⟩
    have hcos : 0 < 2 * Real.cos (totalTheta θs i) := by
      rcases hac with hI | hIV
      · exact (two_cos_bounds_I hI).1
      · exact (two_cos_bounds_IV hIV).1
    have h1 := (le_max_left 1 (totalT ts i ^ 2)).trans_lt hmax
    have h2 := (le_max_right 1 (totalT ts i ^ 2)).trans_lt hmax
    exact ⟨lt_of_mul_lt_mul_left (by linarith) ht.le, (lt_div_iff₀ hcos).mpr (by linarith)⟩

/-- The valid angle-ratio region `{p | isValidAngleRatio p.1 p.2}` is open in
`(Fin (n - 1) → ℝ) × (Fin (n - 1) → ℝ)`. -/
theorem isOpen_isValidAngleRatio (n : ℕ) :
    IsOpen {p : (Fin (n - 1) → ℝ) × (Fin (n - 1) → ℝ) | isValidAngleRatio p.1 p.2} := by
  cases n with
  | zero =>
    have heq : {p : (Fin (0 - 1) → ℝ) × (Fin (0 - 1) → ℝ) | isValidAngleRatio p.1 p.2} =
        Set.univ := by ext p; simp [isValidAngleRatio_def]
    rw [heq]; exact isOpen_univ
  | succ m =>
    have heq : {p : (Fin m → ℝ) × (Fin m → ℝ) | isValidAngleRatio (n := m + 1) p.1 p.2} =
        (⋂ j : Fin m, {p | p.1 j ∈ Set.Ioo (Real.pi / 3) (5 * Real.pi / 3)}) ∩
        {p | (2 * Real.pi - ∑ j : Fin m, p.1 j) ∈ Set.Ioo (Real.pi / 3) (5 * Real.pi / 3)} ∩
        (⋂ j : Fin m, {p | 0 < p.2 j}) ∩
        (⋂ j : Fin m, {p | max 1 (p.2 j ^ 2) <
          1 + p.2 j ^ 2 - 2 * p.2 j * Real.cos (p.1 j)}) ∩
        {p | max ((∏ j : Fin m, p.2 j) ^ 2) 1 <
          (∏ j : Fin m, p.2 j) ^ 2 + 1 -
            2 * (∏ j : Fin m, p.2 j) * Real.cos (2 * Real.pi - ∑ j : Fin m, p.1 j)} := by
      ext ⟨θs, ts⟩
      simp only [Set.mem_ofPred_eq, isValidAngleRatio_open_iff, Set.mem_inter_iff, Set.mem_iInter]
      have hP_eq (P : ℝ) (hP : 0 < P) :
          P ^ 2 * max 1 (P⁻¹ ^ 2) = max (P ^ 2) 1 ∧
          P ^ 2 * (1 + P⁻¹ ^ 2 - 2 * P⁻¹ * Real.cos (2 * Real.pi - ∑ j : Fin m, θs j)) =
            P ^ 2 + 1 - 2 * P * Real.cos (2 * Real.pi - ∑ j : Fin m, θs j) := by
        refine ⟨?_, by field_simp [hP.ne']⟩
        rw [mul_max_of_nonneg _ _ (sq_nonneg P)]
        exact congrArg₂ max (by ring) (by field_simp [hP.ne'])
      constructor
      · intro hv
        have hpos := (totalT_pos_iff (Nat.succ_pos m) ts).mp fun i ↦ (hv i).2.1
        have hP : 0 < ∏ j : Fin m, ts j := Finset.prod_pos fun j _ ↦ hpos j
        have hlast := hv (Fin.last m); rw [totalTheta_last, totalT_last] at hlast
        obtain ⟨hl, hr⟩ := hP_eq (∏ j : Fin m, ts j) hP
        have hmul := mul_lt_mul_of_pos_left hlast.2.2 (sq_pos_of_pos hP)
        refine ⟨⟨⟨⟨fun j ↦ ?_, hlast.1⟩, hpos⟩, fun j ↦ ?_⟩, by rwa [hl, hr] at hmul⟩
        · simpa [totalTheta_castSucc] using (hv (Fin.castSucc j)).1
        · simpa [totalTheta_castSucc, totalT_castSucc] using (hv (Fin.castSucc j)).2.2
      · rintro ⟨⟨⟨⟨hθj, hθl⟩, htj⟩, hqj⟩, hql⟩
        have hP : 0 < ∏ j : Fin m, ts j := Finset.prod_pos fun j _ ↦ htj j
        obtain ⟨hl, hr⟩ := hP_eq (∏ j : Fin m, ts j) hP
        refine Fin.lastCases ?_ (fun j ↦ ?_)
        · rw [totalTheta_last, totalT_last]
          exact ⟨hθl, inv_pos.mpr hP, lt_of_mul_lt_mul_left (by rwa [hl, hr]) (sq_nonneg _)⟩
        · exact ⟨by simpa [totalTheta_castSucc] using hθj j,
            by simpa [totalT_castSucc] using htj j,
            by simpa [totalTheta_castSucc, totalT_castSucc] using hqj j⟩
    change IsOpen {p : (Fin m → ℝ) × (Fin m → ℝ) | isValidAngleRatio (n := m + 1) p.1 p.2}
    rw [heq]
    have hc1 (j : Fin m) : Continuous (fun p : (Fin m → ℝ) × (Fin m → ℝ) ↦ p.1 j) := by fun_prop
    have hc2 (j : Fin m) : Continuous (fun p : (Fin m → ℝ) × (Fin m → ℝ) ↦ p.2 j) := by fun_prop
    have hcsum : Continuous (fun p : (Fin m → ℝ) × (Fin m → ℝ) ↦
        2 * Real.pi - ∑ j : Fin m, p.1 j) := by fun_prop
    have hcprod : Continuous (fun p : (Fin m → ℝ) × (Fin m → ℝ) ↦ ∏ j : Fin m, p.2 j) := by
      fun_prop
    refine (((((isOpen_iInter_of_finite fun j ↦ isOpen_Ioo.preimage (hc1 j)).inter
      (isOpen_Ioo.preimage hcsum)).inter
      (isOpen_iInter_of_finite fun j ↦ isOpen_Ioi.preimage (hc2 j))).inter
      (isOpen_iInter_of_finite fun j ↦ isOpen_lt
        (continuous_const.max ((hc2 j).pow 2))
        ((continuous_const.add ((hc2 j).pow 2)).sub
          ((continuous_const.mul (hc2 j)).mul (Real.continuous_cos.comp (hc1 j)))))).inter
      (isOpen_lt ((hcprod.pow 2).max continuous_const)
        (((hcprod.pow 2).add continuous_const).sub
          ((continuous_const.mul hcprod).mul (Real.continuous_cos.comp hcsum)))))

/-- Measurability of `{p | isValidAngleRatio p.1 p.2}`. -/
theorem measurableSet_isValidAngleRatio (n : ℕ) :
    MeasurableSet {p : (Fin (n - 1) → ℝ) × (Fin (n - 1) → ℝ) | isValidAngleRatio p.1 p.2} :=
  (isOpen_isValidAngleRatio n).measurableSet

/-- `XDomainOpen n` is open in `(ℝ × (Fin (n - 1) → ℝ)) × (ℝ × (Fin (n - 1) → ℝ))`. -/
theorem isOpen_XDomainOpen (n : ℕ) : IsOpen (XDomainOpen n) := by
  have heq : XDomainOpen n =
      {p | p.1.1 ∈ Set.Ioo 0 (2 * Real.pi)} ∩ {p | 0 < p.2.1} ∩
        {p | isValidAngleRatio p.1.2 p.2.2} := by
    ext p; simp [mem_XDomainOpen_iff, and_assoc]
  rw [heq]
  exact ((isOpen_Ioo.preimage (continuous_fst.comp continuous_fst)).inter
    (isOpen_Ioi.preimage (continuous_fst.comp continuous_snd))).inter
    ((isOpen_isValidAngleRatio n).preimage
      ((continuous_snd.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd)))

/-- Measurability of `XDomainOpen n`. -/
theorem measurableSet_XDomainOpen (n : ℕ) : MeasurableSet (XDomainOpen n) :=
  (isOpen_XDomainOpen n).measurableSet

private lemma volume_coord_zero_one_eq_zero {n : ℕ} (hn : 1 ≤ n) :
    (volume : Measure (Fin n → EuclideanSpace ℝ (Fin 2)))
      {y : Fin n → EuclideanSpace ℝ (Fin 2) | y ⟨0, hn⟩ 1 = 0} = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  let e1 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ EuclideanSpace ℝ (Fin 2)) 0
  let e2 := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm
  have hmp1 := volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ EuclideanSpace ℝ (Fin 2)) 0
  have hmp2 := (PiLp.volume_preserving_toLp (Fin 2)).symm (e := MeasurableEquiv.toLp 2 (Fin 2 → ℝ))
  have hpre : {y : Fin (m + 1) → EuclideanSpace ℝ (Fin 2) | y ⟨0, hn⟩ 1 = 0} =
      e1 ⁻¹' ((e2 ⁻¹' {v : Fin 2 → ℝ | v 1 = 0}) ×ˢ Set.univ) := by ext y; simp [e1, e2]
  have hv_null : (volume : Measure (Fin 2 → ℝ)) {v : Fin 2 → ℝ | v 1 = 0} = 0 := by
    let proj1 : (Fin 2 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj 1
    have hker : LinearMap.ker proj1 ≠ ⊤ := fun htop ↦ by
      have := LinearMap.mem_ker.mp (by rw [htop]; trivial : Pi.single (1 : Fin 2) (1 : ℝ) ∈ _)
      simp [proj1] at this
    rw [show {v : Fin 2 → ℝ | v 1 = 0} = (LinearMap.ker proj1 : Set (Fin 2 → ℝ)) by
      ext v; simp [proj1]]
    exact Measure.addHaar_submodule volume (LinearMap.ker proj1) hker
  have hm2 : MeasurableSet ({v : Fin 2 → ℝ | v 1 = 0}) :=
    (measurableSet_singleton (0 : ℝ)).preimage (measurable_pi_apply 1)
  have hm3 : MeasurableSet
      ((e2 ⁻¹' {v : Fin 2 → ℝ | v 1 = 0}) ×ˢ (Set.univ : Set (Fin m → EuclideanSpace ℝ (Fin 2)))) :=
    (hm2.preimage e2.measurable).prod MeasurableSet.univ
  rw [hpre, hmp1.measure_preimage hm3.nullMeasurableSet, Measure.volume_eq_prod,
    Measure.prod_prod, hmp2.measure_preimage hm2.nullMeasurableSet, hv_null, zero_mul]

/-- The `θ = 0` boundary image `paramTuplePair '' (XDomain n \ XDomainOpen n)` has measure zero. -/
theorem image_paramTuple_XDomain_sdiff_eq_null {n : ℕ} (hn : 2 ≤ n) :
    (volume : Measure (Fin n → EuclideanSpace ℝ (Fin 2)))
      ((fun p ↦ paramTuple p.1.1 p.2.1 p.1.2 p.2.2) '' (XDomain n \ XDomainOpen n)) = 0 := by
  have hsub : (fun p ↦ paramTuple p.1.1 p.2.1 p.1.2 p.2.2) '' (XDomain n \ XDomainOpen n) ⊆
      {y : Fin n → EuclideanSpace ℝ (Fin 2) | y ⟨0, by omega⟩ 1 = 0} := by
    rintro y ⟨p, ⟨hpX, hpO⟩, rfl⟩
    have hp0 : p.1.1 = 0 := by linarith [hpX.1.1, show ¬ (0 < p.1.1) from fun h ↦ hpO ⟨hpX, h⟩]
    simp [Set.mem_ofPred_eq, paramTuple_def, hp0, cumAngle_mk_zero, unitDir_apply_one]
  exact measure_mono_null hsub (volume_coord_zero_one_eq_zero (by omega))

/-- Almost everywhere equality between `paramTuplePair '' XDomainOpen n` and `YSet n`. -/
theorem image_paramTuple_XDomainOpen_ae_eq_YSet {n : ℕ} (hn : 2 ≤ n) :
    (fun p ↦ paramTuple p.1.1 p.2.1 p.1.2 p.2.2) '' XDomainOpen n =ᵐ[volume] YSet n := by
  have hbij := paramTuple_bijOn_XDomain_YSet hn
  have hdiff : YSet n \ ((fun p ↦ paramTuple p.1.1 p.2.1 p.1.2 p.2.2) '' XDomainOpen n) =
      (fun p ↦ paramTuple p.1.1 p.2.1 p.1.2 p.2.2) '' (XDomain n \ XDomainOpen n) := by
    ext y; simp only [Set.mem_sdiff, Set.mem_image]; constructor
    · rintro ⟨hy, hnot⟩; obtain ⟨p, hpX, rfl⟩ := hbij.surjOn hy
      exact ⟨p, ⟨hpX, fun hpO ↦ hnot ⟨p, hpO, rfl⟩⟩, rfl⟩
    · rintro ⟨p, ⟨hpX, hpO⟩, rfl⟩
      exact ⟨hbij.mapsTo hpX, fun ⟨q, hqO, heq⟩ ↦
        hpO ((hbij.injOn (XDomainOpen_subset_XDomain n hqO) hpX heq) ▸ hqO)⟩
  have hsub : (fun p ↦ paramTuple p.1.1 p.2.1 p.1.2 p.2.2) '' XDomainOpen n ⊆ YSet n :=
    Set.image_subset_iff.mpr fun p hp ↦ hbij.mapsTo (XDomainOpen_subset_XDomain n hp)
  refine ae_eq_set.mpr ⟨by rw [Set.sdiff_eq_empty.mpr hsub, measure_empty], ?_⟩
  rw [hdiff]; exact image_paramTuple_XDomain_sdiff_eq_null hn

/-- One-disk lower bound `π ≤ W_n(θs, ts)` for `1 ≤ n`. -/
theorem pi_le_diskUnionUnitArea {n : ℕ} (hn : 1 ≤ n) (θs ts : Fin (n - 1) → ℝ) :
    Real.pi ≤ diskUnionUnitArea θs ts := by
  have hfin : (volume : Measure (EuclideanSpace ℝ (Fin 2)))
      (sniperDiskUnion (unitTuple θs ts)) ≠ ∞ := (isCompact_sniperDiskUnion _).measure_lt_top.ne
  have hvol0 : (volume : Measure (EuclideanSpace ℝ (Fin 2))).real
      (sniperDisk (unitTuple θs ts ⟨0, hn⟩)) = Real.pi := by
    rw [sniperDisk_def, show ‖unitTuple θs ts ⟨0, hn⟩‖ = 1 by
      rw [unitTuple_def, cumRad_mk_zero, one_smul, norm_unitDir],
      measureReal_def, EuclideanSpace.volume_closedBall_fin_two]
    simp [ENNReal.toReal_ofReal Real.pi_pos.le]
  rw [diskUnionUnitArea_def, diskUnionVol_def, ← hvol0]
  exact measureReal_mono (Set.subset_iUnion (fun i ↦ sniperDisk (unitTuple θs ts i)) ⟨0, hn⟩) hfin

/-- One-disk lower bound `π ≤ closedFormW n θs ts` on the valid angle-ratio domain (`2 ≤ n`). -/
theorem pi_le_closedFormW_of_isValidAngleRatio {n : ℕ} (hn : 2 ≤ n)
    {θs ts : Fin (n - 1) → ℝ} (h : isValidAngleRatio θs ts) :
    Real.pi ≤ closedFormW n θs ts := by
  have ht := (totalT_pos_iff (by omega : 1 ≤ n) ts).mp fun i ↦ (h i).2.1
  rw [← diskUnionUnitArea_eq_closedFormW_of_mem_domain hn (fun i ↦ (h i).1) ht
    (fun i hi ↦ (h i).2.2 hi)]
  exact pi_le_diskUnionUnitArea (by omega) θs ts

end OpenDomainAndPositivity

/-! ### Section 3: Jacobian Determinant and Branch-Cut-Free Integral Transformation -/

section JacobianAndIntegral

private def cumProdMap (m : ℕ) (r_vec : Fin (m + 1) → ℝ) : Fin (m + 1) → ℝ :=
  fun i ↦ ∏ k ∈ Finset.Iic i, r_vec k

private def cumSumCLM (m : ℕ) : (Fin (m + 1) → ℝ) →L[ℝ] (Fin (m + 1) → ℝ) :=
  ContinuousLinearMap.pi fun i ↦ ∑ k ∈ Finset.Iic i, ContinuousLinearMap.proj k

private def cumStepAMap (m : ℕ) (p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :
    (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) :=
  (cumProdMap m p.1, cumSumCLM m p.2)

private def cumProdFDeriv (m : ℕ) (r_vec : Fin (m + 1) → ℝ) :
    (Fin (m + 1) → ℝ) →L[ℝ] (Fin (m + 1) → ℝ) :=
  ContinuousLinearMap.pi fun i ↦
    ∑ j ∈ Finset.Iic i, (∏ k ∈ (Finset.Iic i).erase j, r_vec k) • ContinuousLinearMap.proj j

private lemma hasFDerivAt_cumProdMap (m : ℕ) (r_vec : Fin (m + 1) → ℝ) :
    HasFDerivAt (cumProdMap m) (cumProdFDeriv m r_vec) r_vec := by
  rw [cumProdFDeriv, hasFDerivAt_pi]; intro i
  exact HasFDerivAt.finsetProd fun j _ ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) j).hasFDerivAt

private lemma det_cumProdFDeriv (m : ℕ) (r_vec : Fin (m + 1) → ℝ) :
    (cumProdFDeriv m r_vec).det = ∏ i : Fin (m + 1), ∏ k ∈ Finset.Iio i, r_vec k := by
  let M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    Matrix.of fun i j ↦ if j ≤ i then ∏ k ∈ (Finset.Iic i).erase j, r_vec k else 0
  have hlin : (cumProdFDeriv m r_vec : (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ)) =
      Matrix.toLin' M := LinearMap.ext fun v ↦ funext fun i ↦ by
    simp only [ContinuousLinearMap.coe_coe, cumProdFDeriv, ContinuousLinearMap.pi_apply,
      FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, Matrix.toLin'_apply, Matrix.mulVec,
      dotProduct, M, Matrix.of_apply, ite_mul, zero_mul]
    rw [← Finset.sum_filter]; congr 1; ext j; simp [Finset.mem_Iic]
  have hlt : M.IsLowerTriangular := fun i j hij ↦ by
    dsimp [M, Matrix.of_apply]; split_ifs with h <;> [exact absurd h (not_le_of_gt hij); rfl]
  rw [ContinuousLinearMap.det, hlin, LinearMap.det_toLin', Matrix.det_of_isLowerTriangular M hlt]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  dsimp [M]; split_ifs with h
  · congr 1; ext k; simp [Finset.mem_Iio, lt_iff_le_and_ne, and_comm]
  · exact absurd le_rfl h
private lemma det_cumSumCLM (m : ℕ) : (cumSumCLM m).det = 1 := by
  let M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.of fun i j ↦ if j ≤ i then 1 else 0
  have hlin : (cumSumCLM m : (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ)) =
      Matrix.toLin' M := LinearMap.ext fun v ↦ funext fun i ↦ by
    simp only [ContinuousLinearMap.coe_coe, cumSumCLM, ContinuousLinearMap.pi_apply,
      FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.proj_apply, Matrix.toLin'_apply,
      Matrix.mulVec, dotProduct, M, Matrix.of_apply, ite_mul, one_mul, zero_mul]
    rw [← Finset.sum_filter]; congr 1; ext j; simp [Finset.mem_Iic]
  have hlt : M.IsLowerTriangular := fun i j hij ↦ by
    dsimp [M, Matrix.of_apply]; split_ifs with h <;> [exact absurd h (not_le_of_gt hij); rfl]
  rw [ContinuousLinearMap.det, hlin, LinearMap.det_toLin', Matrix.det_of_isLowerTriangular M hlt]
  simp [M]
private def cumStepAFDeriv (m : ℕ) (p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :
    (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) →L[ℝ] (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) :=
  (cumProdFDeriv m p.1).prodMap (cumSumCLM m)
private lemma hasFDerivAt_cumStepAMap (m : ℕ) (p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :
    HasFDerivAt (cumStepAMap m) (cumStepAFDeriv m p) p :=
  ((hasFDerivAt_cumProdMap m p.1).comp p hasFDerivAt_fst).prodMk
    ((cumSumCLM m).hasFDerivAt.comp p hasFDerivAt_snd)
private lemma det_cumStepAFDeriv (m : ℕ) (p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :
    (cumStepAFDeriv m p).det = ∏ i : Fin (m + 1), ∏ k ∈ Finset.Iio i, p.1 k := by
  rw [cumStepAFDeriv, ContinuousLinearMap.det, ContinuousLinearMap.coe_prodMap,
    LinearMap.det_prodMap]
  change (cumProdFDeriv m p.1).det * (cumSumCLM m).det = _
  rw [det_cumProdFDeriv, det_cumSumCLM, mul_one]

private lemma injOn_cumStepAMap (m : ℕ) :
    Set.InjOn (cumStepAMap m) {p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) | ∀ i, 0 < p.1 i} := by
  rintro ⟨r₁, θ₁⟩ _ ⟨r₂, θ₂⟩ hr₂ heq
  simp only [cumStepAMap, Prod.mk.injEq] at heq; rcases heq with ⟨hr_eq, hθ_eq⟩
  have hIic0 : Finset.Iic (0 : Fin (m + 1)) = {0} := by ext a; simp
  have hstep_set (k : ℕ) (hk : k + 1 < m + 1) :
      Finset.Iic (⟨k + 1, hk⟩ : Fin (m + 1)) = insert ⟨k + 1, hk⟩ (Finset.Iic ⟨k, by omega⟩) ∧
      (⟨k + 1, hk⟩ : Fin (m + 1)) ∉ Finset.Iic (⟨k, by omega⟩ : Fin (m + 1)) := by
    refine ⟨?_, by simp [Finset.mem_Iic]⟩
    ext a; simp only [Finset.mem_Iic, Finset.mem_insert, Fin.ext_iff, Fin.le_def]; omega
  refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
  · rcases i with ⟨i, hi⟩; induction i with
    | zero => simpa [cumProdMap, hIic0] using congrFun hr_eq 0
    | succ k _ =>
      rcases hstep_set k hi with ⟨hIic, hnot⟩
      have hsk := congrFun hr_eq ⟨k + 1, hi⟩; have hk := congrFun hr_eq ⟨k, by omega⟩
      dsimp only [cumProdMap] at hsk hk
      rw [hIic, Finset.prod_insert hnot, Finset.prod_insert hnot, hk] at hsk
      exact mul_right_cancel₀ (Finset.prod_pos fun x _ ↦ hr₂ x).ne' hsk
  · rcases i with ⟨i, hi⟩; induction i with
    | zero => simpa [cumSumCLM, hIic0] using congrFun hθ_eq 0
    | succ k _ =>
      rcases hstep_set k hi with ⟨hIic, hnot⟩
      have hsk := congrFun hθ_eq ⟨k + 1, hi⟩; have hk := congrFun hθ_eq ⟨k, by omega⟩
      simp only [cumSumCLM, ContinuousLinearMap.pi_apply, FunLike.coe_sum, Finset.sum_apply,
        ContinuousLinearMap.proj_apply] at hsk hk
      rw [hIic, Finset.sum_insert hnot, Finset.sum_insert hnot, hk] at hsk; linarith

private lemma filter_lt_eq_erase_zero_map (m : ℕ) (i : Fin (m + 1)) :
    (Finset.univ.filter (fun k : Fin m ↦ k.1 < i.1)).map
        ⟨Fin.succ, Fin.succ_injective m⟩ = (Finset.Iic i).erase 0 := by
  ext x; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.Embedding.coeFn_mk, Finset.mem_erase, Finset.mem_Iic]; constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨Fin.succ_ne_zero k, Fin.le_def.mpr (by simpa [Fin.val_succ] using hk)⟩
  · rintro ⟨hx0, hle⟩; obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr hx0
    exact ⟨k, by simpa [Fin.le_def, Fin.val_succ] using hle, rfl⟩

private lemma cumProdMap_cons (m : ℕ) (r : ℝ) (ts : Fin m → ℝ) (i : Fin (m + 1)) :
    cumProdMap m (Fin.cons r ts) i = r * cumRad (n := m + 1) ts i := by
  have h0 : (0 : Fin (m + 1)) ∈ Finset.Iic i := Finset.mem_Iic.mpr (Fin.zero_le i)
  rw [cumProdMap, ← Finset.mul_prod_erase _ _ h0, Fin.cons_zero, cumRad_def,
    ← filter_lt_eq_erase_zero_map, Finset.prod_map]
  simp

private lemma cumSumCLM_cons (m : ℕ) (θ : ℝ) (θs : Fin m → ℝ) (i : Fin (m + 1)) :
    cumSumCLM m (Fin.cons θ θs) i = θ + cumAngle (n := m + 1) θs i := by
  have h0 : (0 : Fin (m + 1)) ∈ Finset.Iic i := Finset.mem_Iic.mpr (Fin.zero_le i)
  rw [cumSumCLM, ContinuousLinearMap.pi_apply, FunLike.coe_sum, Finset.sum_apply]
  simp only [ContinuousLinearMap.proj_apply]
  rw [← Finset.add_sum_erase _ _ h0, Fin.cons_zero, cumAngle_def,
    ← filter_lt_eq_erase_zero_map, Finset.sum_map]
  simp

private lemma prod_detA_cons (m : ℕ) (r : ℝ) (ts : Fin m → ℝ) :
    (∏ i : Fin (m + 1), ∏ k ∈ Finset.Iio i, Fin.cons r ts k) =
      r ^ m * ∏ j : Fin m, ts j ^ (m - 1 - j.1) := by
  rw [Fin.prod_univ_succ]
  have h0 : ∏ k ∈ Finset.Iio (0 : Fin (m + 1)), Fin.cons r ts k = 1 := by
    rw [show Finset.Iio (0 : Fin (m + 1)) = ∅ by ext x; simp, Finset.prod_empty]
  have hsucc (a : Fin m) :
      ∏ k ∈ Finset.Iio a.succ, Fin.cons r ts k = r * ∏ j ∈ Finset.Iio a, ts j := by
    have hmem0 : (0 : Fin (m + 1)) ∈ Finset.Iio a.succ := Finset.mem_Iio.mpr (Fin.succ_pos a)
    rw [← Finset.mul_prod_erase _ _ hmem0, Fin.cons_zero]; congr 1
    refine (Finset.prod_bij (fun (j : Fin m) _ ↦ j.succ)
      (fun j hj ↦ Finset.mem_erase.mpr ⟨Fin.succ_ne_zero j,
        Finset.mem_Iio.mpr (Fin.succ_lt_succ_iff.mpr (Finset.mem_Iio.mp hj))⟩)
      (fun _ _ _ _ h ↦ Fin.succ_injective _ h) (fun x hx ↦ ?_) fun _ _ ↦ rfl).symm
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr (Finset.mem_erase.mp hx).1
    exact ⟨j, Finset.mem_Iio.mpr
      (Fin.succ_lt_succ_iff.mp (Finset.mem_Iio.mp (Finset.mem_erase.mp hx).2)), rfl⟩
  simp_rw [h0, one_mul, hsucc, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  congr 1
  have hcomm : (∏ a : Fin m, ∏ j ∈ Finset.Iio a, ts j) =
      ∏ a : Fin m, ∏ j : Fin m, if j < a then ts j else 1 :=
    Finset.prod_congr rfl fun a _ ↦ by
      rw [← Finset.prod_filter]; congr 1; ext j; simp [Finset.mem_Iio]
  rw [hcomm, Finset.prod_comm]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
    show Finset.univ.filter (fun a : Fin m ↦ j < a) = Finset.Ioi j by ext; simp, Fin.card_Ioi]

private lemma prod_detB_cons (m : ℕ) (r : ℝ) (ts : Fin m → ℝ) :
    (∏ i : Fin (m + 1), r * cumRad (n := m + 1) ts i) =
      r ^ (m + 1) * ∏ j : Fin m, ts j ^ (m - j.1) := by
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1; rw [Fin.prod_univ_succ, cumRad_zero, one_mul]
  have hsucc (a : Fin m) : cumRad (n := m + 1) ts a.succ = ∏ j ∈ Finset.Iic a, ts j := by
    rw [cumRad_def]; congr 1; ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic, Fin.val_succ,
      Fin.le_def]; omega
  simp_rw [hsucc]
  have hcomm : (∏ a : Fin m, ∏ j ∈ Finset.Iic a, ts j) =
      ∏ a : Fin m, ∏ j : Fin m, if j ≤ a then ts j else 1 :=
    Finset.prod_congr rfl fun a _ ↦ by
      rw [← Finset.prod_filter]; congr 1; ext j; simp [Finset.mem_Iic]
  rw [hcomm, Finset.prod_comm]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
    show Finset.univ.filter (fun a : Fin m ↦ j ≤ a) = Finset.Ici j by ext; simp, Fin.card_Ici]

private lemma jacobian_prod_simplify {m : ℕ} (hm : 1 ≤ m) (r : ℝ) (ts : Fin m → ℝ) :
    (r ^ m * ∏ j : Fin m, ts j ^ (m - 1 - j.1)) *
        (r ^ (m + 1) * ∏ j : Fin m, ts j ^ (m - j.1)) =
      r ^ (2 * (m + 1) - 1) * ∏ j : Fin m, ts j ^ (2 * (m - j.1) - 1) := by
  have hexp_r : m + (m + 1) = 2 * (m + 1) - 1 := by omega
  have hexp_t (j : Fin m) : (m - 1 - j.1) + (m - j.1) = 2 * (m - j.1) - 1 := by omega
  calc (r ^ m * ∏ j : Fin m, ts j ^ (m - 1 - j.1)) *
          (r ^ (m + 1) * ∏ j : Fin m, ts j ^ (m - j.1))
      = (r ^ m * r ^ (m + 1)) *
          ((∏ j : Fin m, ts j ^ (m - 1 - j.1)) * ∏ j : Fin m, ts j ^ (m - j.1)) := by ring
    _ = r ^ (m + (m + 1)) * ∏ j : Fin m, (ts j ^ (m - 1 - j.1) * ts j ^ (m - j.1)) := by
        rw [← pow_add, ← Finset.prod_mul_distrib]
    _ = r ^ (2 * (m + 1) - 1) * ∏ j : Fin m, ts j ^ (2 * (m - j.1) - 1) := by
        rw [hexp_r]; congr 1; refine Finset.prod_congr rfl fun j _ ↦ by rw [← pow_add, hexp_t j]

private lemma injOn_unitDir_Ico : Set.InjOn unitDir (Set.Ico 0 (2 * Real.pi)) := by
  intro θ₁ h₁ θ₂ h₂ heq
  have ha (θ : ℝ) (hθ : θ ∈ Set.Ico 0 (2 * Real.pi)) : arg02pi (unitDir θ) = θ :=
    arg02pi_of_polar zero_lt_one hθ (by simp) (by simp)
  simpa [ha θ₁ h₁, ha θ₂ h₂] using congrArg arg02pi heq

private lemma injOn_piPolarCoordSymm (m : ℕ) :
    Set.InjOn (fun (y : Fin (m + 1) → ℝ × ℝ) (i : Fin (m + 1)) ↦ polarCoord.symm (y i))
      {y : Fin (m + 1) → ℝ × ℝ |
        ∃ p ∈ XDomainOpen (m + 1),
          y = fun i ↦ (p.2.1 * cumRad (n := m + 1) p.2.2 i,
            p.1.1 + cumAngle (n := m + 1) p.1.2 i)} := by
  rintro y₁ ⟨⟨⟨θ₁, θs₁⟩, ⟨r₁, ts₁⟩⟩, hp₁, rfl⟩ y₂ ⟨⟨⟨θ₂, θs₂⟩, ⟨r₂, ts₂⟩⟩, hp₂, rfl⟩ heq
  rw [mem_XDomainOpen_iff] at hp₁ hp₂
  rcases hp₁ with ⟨hθ₁, hr₁, hv₁⟩; rcases hp₂ with ⟨hθ₂, hr₂, hv₂⟩
  have ht₁ := (totalT_pos_iff (Nat.succ_pos m) ts₁).mp fun i ↦ (hv₁ i).2.1
  have ht₂ := (totalT_pos_iff (Nat.succ_pos m) ts₂).mp fun i ↦ (hv₂ i).2.1
  have hθ₁_pos := theta_pos_of_Ioo (Nat.succ_pos m) (fun i ↦ (hv₁ i).1)
  have hθ₂_pos := theta_pos_of_Ioo (Nat.succ_pos m) (fun i ↦ (hv₂ i).1)
  have hca₁_lt := cumAngle_lt_two_pi_of_valid (fun i ↦ (hv₁ i).1) (Nat.succ_pos m)
  have hca₂_lt := cumAngle_lt_two_pi_of_valid (fun i ↦ (hv₂ i).1) (Nat.succ_pos m)
  have hfst (i : Fin (m + 1)) :
      r₁ * cumRad (n := m + 1) ts₁ i * Real.cos (θ₁ + cumAngle (n := m + 1) θs₁ i) =
      r₂ * cumRad (n := m + 1) ts₂ i * Real.cos (θ₂ + cumAngle (n := m + 1) θs₂ i) := by
    simpa [polarCoord_symm_apply] using congrArg Prod.fst (congrFun heq i)
  have hsnd (i : Fin (m + 1)) :
      r₁ * cumRad (n := m + 1) ts₁ i * Real.sin (θ₁ + cumAngle (n := m + 1) θs₁ i) =
      r₂ * cumRad (n := m + 1) ts₂ i * Real.sin (θ₂ + cumAngle (n := m + 1) θs₂ i) := by
    simpa [polarCoord_symm_apply] using congrArg Prod.snd (congrFun heq i)
  have hrad_eq (i : Fin (m + 1)) :
      r₁ * cumRad (n := m + 1) ts₁ i = r₂ * cumRad (n := m + 1) ts₂ i := by
    have h1 := Real.cos_sq_add_sin_sq (θ₁ + cumAngle (n := m + 1) θs₁ i)
    have h2 := Real.cos_sq_add_sin_sq (θ₂ + cumAngle (n := m + 1) θs₂ i)
    have hsq : (r₁ * cumRad (n := m + 1) ts₁ i) ^ 2 = (r₂ * cumRad (n := m + 1) ts₂ i) ^ 2 := by
      have hsub1 : (r₁ * cumRad (n := m + 1) ts₁ i) ^ 2 =
          (r₁ * cumRad (n := m + 1) ts₁ i * Real.cos (θ₁ + cumAngle (n := m + 1) θs₁ i)) ^ 2 +
          (r₁ * cumRad (n := m + 1) ts₁ i * Real.sin (θ₁ + cumAngle (n := m + 1) θs₁ i)) ^ 2 := by
        nlinarith
      rw [hsub1, hfst i, hsnd i]; nlinarith
    have hpos₁ := mul_pos hr₁ (cumRad_pos (n := m + 1) ht₁ i)
    have hpos₂ := mul_pos hr₂ (cumRad_pos (n := m + 1) ht₂ i)
    nlinarith
  have hdir_eq (i : Fin (m + 1)) :
      unitDir (θ₁ + cumAngle (n := m + 1) θs₁ i) = unitDir (θ₂ + cumAngle (n := m + 1) θs₂ i) := by
    have hne := (mul_pos hr₂ (cumRad_pos (n := m + 1) ht₂ i)).ne'
    ext j; fin_cases j
    · change (unitDir _).ofLp 0 = (unitDir _).ofLp 0
      rw [unitDir_apply_zero, unitDir_apply_zero]; exact mul_left_cancel₀ hne (hrad_eq i ▸ hfst i)
    · change (unitDir _).ofLp 1 = (unitDir _).ofLp 1
      rw [unitDir_apply_one, unitDir_apply_one]; exact mul_left_cancel₀ hne (hrad_eq i ▸ hsnd i)
  have hθ_eq : θ₁ = θ₂ := by
    have hdir0 := hdir_eq 0; simp only [cumAngle_zero, add_zero] at hdir0
    exact injOn_unitDir_Ico ⟨hθ₁.1.le, hθ₁.2⟩ ⟨hθ₂.1.le, hθ₂.2⟩ hdir0
  funext i; refine Prod.ext (hrad_eq i) ?_
  have hrot : unitDir (cumAngle (n := m + 1) θs₁ i) = unitDir (cumAngle (n := m + 1) θs₂ i) := by
    have h1 := congrArg (planarRot (-θ₁)) (hdir_eq i)
    rw [planarRot_unitDir, planarRot_unitDir, ← hθ_eq] at h1
    simpa [neg_add_cancel_left] using h1
  rw [hθ_eq, injOn_unitDir_Ico ⟨cumAngle_nonneg_of_pos (n := m + 1) hθ₁_pos i, hca₁_lt i⟩
    ⟨cumAngle_nonneg_of_pos (n := m + 1) hθ₂_pos i, hca₂_lt i⟩ hrot]

private noncomputable def eParam (m : ℕ) :
    (ℝ × (Fin m → ℝ)) × (ℝ × (Fin m → ℝ)) ≃ᵐ (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) :=
  let e0 := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm
  MeasurableEquiv.prodComm.trans (MeasurableEquiv.prodCongr e0 e0)
private lemma volume_preserving_eParam (m : ℕ) : MeasurePreserving (eParam m) volume volume := by
  have he0 := (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm
  exact (by rw [Measure.volume_eq_prod]; exact he0.prod he0 : MeasurePreserving
    (MeasurableEquiv.prodCongr _ _) volume volume).comp
    ⟨MeasurableEquiv.prodComm.measurable,
      by simp_rw [Measure.volume_eq_prod]; exact Measure.prod_swap⟩
private lemma eParam_apply (m : ℕ) (p : (ℝ × (Fin m → ℝ)) × (ℝ × (Fin m → ℝ))) :
    eParam m p = (Fin.cons p.2.1 p.2.2, Fin.cons p.1.1 p.1.2) :=
  Prod.ext (funext fun i ↦ congrFun (Fin.insertNth_zero (α := fun _ ↦ ℝ) p.2.1 p.2.2) i)
    (funext fun i ↦ congrFun (Fin.insertNth_zero (α := fun _ ↦ ℝ) p.1.1 p.1.2) i)
private noncomputable def eR2n (m : ℕ) :
    (Fin (m + 1) → ℝ × ℝ) ≃ᵐ (Fin (m + 1) → EuclideanSpace ℝ (Fin 2)) :=
  MeasurableEquiv.piCongrRight fun _ ↦
    (MeasurableEquiv.finTwoArrow).symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))
private lemma volume_preserving_eR2n (m : ℕ) : MeasurePreserving (eR2n m) volume volume :=
  volume_preserving_pi fun _ ↦
    (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm
private lemma eR2n_polarCoord_symm (m : ℕ) (y : Fin (m + 1) → ℝ × ℝ) (i : Fin (m + 1)) :
    eR2n m (fun k ↦ polarCoord.symm (y k)) i = (y i).1 • unitDir (y i).2 := by
  ext j
  change (![(polarCoord.symm (y i)).1, (polarCoord.symm (y i)).2] j) =
    (y i).1 * (unitDir (y i).2).ofLp j
  rw [polarCoord_symm_apply]; fin_cases j <;> simp
private noncomputable def eSwapMid (m : ℕ) :
    (Fin m → ℝ) × (ℝ × (Fin m → ℝ)) ≃ᵐ ℝ × ((Fin m → ℝ) × (Fin m → ℝ)) :=
  (MeasurableEquiv.prodAssoc.symm.trans
    (MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl (Fin m → ℝ)))).trans
    MeasurableEquiv.prodAssoc
private noncomputable def eReassoc (m : ℕ) :
    (ℝ × (Fin m → ℝ)) × (ℝ × (Fin m → ℝ)) ≃ᵐ (ℝ × ℝ) × ((Fin m → ℝ) × (Fin m → ℝ)) :=
  MeasurableEquiv.prodAssoc.trans
    (((MeasurableEquiv.refl ℝ).prodCongr (eSwapMid m)).trans MeasurableEquiv.prodAssoc.symm)
private lemma mp_prodAssoc {A B C : Type*} [MeasureSpace A] [MeasureSpace B] [MeasureSpace C]
    [SigmaFinite (volume : Measure A)] [SigmaFinite (volume : Measure B)]
    [SigmaFinite (volume : Measure C)] :
    MeasurePreserving (MeasurableEquiv.prodAssoc : (A × B) × C ≃ᵐ A × (B × C)) volume volume :=
  ⟨MeasurableEquiv.prodAssoc.measurable,
    by simp_rw [Measure.volume_eq_prod]; exact Measure.prodAssoc_prod⟩
private lemma mp_prodComm {A B : Type*} [MeasureSpace A] [MeasureSpace B]
    [SigmaFinite (volume : Measure A)] [SigmaFinite (volume : Measure B)] :
    MeasurePreserving (MeasurableEquiv.prodComm : A × B ≃ᵐ B × A) volume volume :=
  ⟨MeasurableEquiv.prodComm.measurable,
    by simp_rw [Measure.volume_eq_prod]; exact Measure.prod_swap⟩
private lemma volume_preserving_eReassoc (m : ℕ) :
    MeasurePreserving (eReassoc m) volume volume := by
  have h3 : MeasurePreserving
      ((MeasurableEquiv.prodComm : (Fin m → ℝ) × ℝ ≃ᵐ ℝ × (Fin m → ℝ)).prodCongr
        (MeasurableEquiv.refl (Fin m → ℝ))) volume volume := by
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
    exact mp_prodComm.prod (MeasurePreserving.id volume)
  have hmid : MeasurePreserving (eSwapMid m) volume volume :=
    (mp_prodAssoc (A := ℝ) (B := Fin m → ℝ) (C := Fin m → ℝ)).comp
      (h3.comp (mp_prodAssoc (A := Fin m → ℝ) (B := ℝ) (C := Fin m → ℝ)).symm)
  have h5 : MeasurePreserving ((MeasurableEquiv.refl ℝ).prodCongr (eSwapMid m)) volume volume := by
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
    exact (MeasurePreserving.id volume).prod hmid
  exact ((mp_prodAssoc (A := ℝ) (B := ℝ) (C := (Fin m → ℝ) × (Fin m → ℝ))).symm.comp h5).comp
    (mp_prodAssoc (A := ℝ) (B := Fin m → ℝ) (C := ℝ × (Fin m → ℝ)))

private lemma integrableOn_exp_neg_sniperDiskVol (n : ℕ) (hn : 1 ≤ n) :
    IntegrableOn (fun y : Fin n → EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-sniperDiskVol y))
      (YSet n) volume := by
  have hmeas : AEStronglyMeasurable
      (fun y : Fin n → EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-sniperDiskVol y))
      (volume.restrict (YSet n)) :=
    (measurable_sniperDiskVol n).neg.exp.aestronglyMeasurable.restrict
  let c : ℝ := Real.pi / n; have hc : 0 < c := div_pos Real.pi_pos (Nat.cast_pos.mpr hn)
  have hfactor : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      Real.exp (-c * ‖x‖ ^ 2)) volume := by
    rw [← (PiLp.volume_preserving_toLp (Fin 2)).integrable_comp_emb
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurableEmbedding]
    have heq : (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-c * ‖x‖ ^ 2)) ∘
        WithLp.toLp 2 = fun v : Fin 2 → ℝ ↦ ∏ j : Fin 2, Real.exp (-c * v j ^ 2) := by
      ext v; simp only [Function.comp_apply]
      have hnorm : ‖WithLp.toLp 2 v‖ ^ 2 = ∑ j : Fin 2, v j ^ 2 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        simp [Real.norm_eq_abs, sq_abs]
      rw [hnorm, Finset.mul_sum, Real.exp_sum]
    rw [heq, MeasureTheory.volume_pi]
    exact Integrable.fintype_prod (f := fun _ (t : ℝ) ↦ Real.exp (-c * t ^ 2))
      (fun _ ↦ integrable_exp_neg_mul_sq hc)
  have hbound_int : Integrable (fun y : Fin n → EuclideanSpace ℝ (Fin 2) ↦
      ∏ i : Fin n, Real.exp (-c * ‖y i‖ ^ 2)) volume := by
    rw [MeasureTheory.volume_pi]
    exact Integrable.fintype_prod (f := fun _ (x : EuclideanSpace ℝ (Fin 2)) ↦
      Real.exp (-c * ‖x‖ ^ 2)) (fun _ ↦ hfactor)
  refine hbound_int.integrableOn.mono' hmeas (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  have hle_i (i : Fin n) : Real.pi * ‖y i‖ ^ 2 ≤ sniperDiskVol y := by
    have hfin : (volume : Measure (EuclideanSpace ℝ (Fin 2)))
        (⋃ k : Fin n, Metric.closedBall (y k) ‖y k‖) ≠ ∞ :=
      (isCompact_iUnion fun k ↦ isCompact_closedBall (y k) ‖y k‖).measure_lt_top.ne
    have hball : (volume : Measure (EuclideanSpace ℝ (Fin 2))).real
        (Metric.closedBall (y i) ‖y i‖) = Real.pi * ‖y i‖ ^ 2 := by
      rw [measureReal_def, EuclideanSpace.volume_closedBall_fin_two, ENNReal.toReal_mul,
        ENNReal.toReal_pow, ENNReal.toReal_ofReal (norm_nonneg _),
        ENNReal.toReal_ofReal Real.pi_pos.le, mul_comm]
    rw [sniperDiskVol_def, ← hball]
    exact measureReal_mono
      (Set.subset_iUnion (fun k : Fin n ↦ Metric.closedBall (y k) ‖y k‖) i) hfin
  have hsum : Real.pi * ∑ i : Fin n, ‖y i‖ ^ 2 ≤ (n : ℝ) * sniperDiskVol y := by
    rw [Finset.mul_sum]; exact (Finset.sum_le_sum fun i _ ↦ hle_i i).trans_eq (by simp)
  have hlow : c * ∑ i : Fin n, ‖y i‖ ^ 2 ≤ sniperDiskVol y := by
    dsimp only [c]; rw [div_mul_eq_mul_div, div_le_iff₀ (Nat.cast_pos.mpr hn)]; linarith
  calc Real.exp (-sniperDiskVol y)
      ≤ Real.exp (-(c * ∑ i : Fin n, ‖y i‖ ^ 2)) := Real.exp_le_exp.mpr (neg_le_neg hlow)
    _ = ∏ i : Fin n, Real.exp (-c * ‖y i‖ ^ 2) := by
        rw [neg_mul_eq_neg_mul, Finset.mul_sum, Real.exp_sum]

private lemma integral_theta_r_exp_neg_mul_sq_aux {n : ℕ} (hn : 1 ≤ n) {W : ℝ} (hW : 0 < W) :
    (∫ _θ in Set.Ioo 0 (2 * Real.pi),
      ∫ r in Set.Ioi (0 : ℝ), r ^ (2 * n - 1) * Real.exp (-r ^ 2 * W)) =
    (Nat.factorial (n - 1) : ℝ) * Real.pi * W ^ (-(n : ℤ)) := by
  have hinner : (∫ r in Set.Ioi (0 : ℝ), r ^ (2 * n - 1) * Real.exp (-r ^ 2 * W)) =
      W ^ (-(n : ℤ)) * (1 / 2) * (Nat.factorial (n - 1) : ℝ) := by
    have hr_congr : (∫ r in Set.Ioi (0 : ℝ), r ^ (2 * n - 1) * Real.exp (-r ^ 2 * W)) =
        ∫ r in Set.Ioi (0 : ℝ), r ^ ((2 * n - 1 : ℕ) : ℝ) * Real.exp (-W * r ^ (2 : ℝ)) :=
      setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ by
        rw [Real.rpow_natCast, Real.rpow_two]; congr 2; ring
    have hq : (-1 : ℝ) < ((2 * n - 1 : ℕ) : ℝ) := by
      linarith [show (0 : ℝ) ≤ ((2 * n - 1 : ℕ) : ℝ) from Nat.cast_nonneg _]
    have hgamma := integral_rpow_mul_exp_neg_mul_rpow two_pos hq hW
    have hcast : ((2 * n - 1 : ℕ) : ℝ) = (2 : ℝ) * n - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_mul]; norm_num
    have hexp1 : (((2 * n - 1 : ℕ) : ℝ) + 1) / 2 = (n : ℝ) := by rw [hcast]; ring
    have hexp2 : -(((2 * n - 1 : ℕ) : ℝ) + 1) / 2 = -(n : ℝ) := by rw [hcast]; ring
    have hgam_eq : Real.Gamma (n : ℝ) = (Nat.factorial (n - 1) : ℝ) := by
      rw [show (n : ℝ) = ((n - 1 : ℕ) : ℝ) + 1 by rw [Nat.cast_sub hn]; norm_num,
        Real.Gamma_nat_eq_factorial]
    have hzpow : W ^ (-(n : ℝ)) = W ^ (-(n : ℤ)) := by
      rw [← Real.rpow_intCast W (-(n : ℤ)), Int.cast_neg, Int.cast_natCast]
    rw [hr_congr, hgamma, hexp1, hexp2, hgam_eq, hzpow]
  rw [hinner, setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioo,
    sub_zero, ENNReal.toReal_ofReal (by positivity)]; ring

private theorem reduced_integrability_and_integral_on {n : ℕ} (hn : 2 ≤ n)
    {U : Set ((Fin (n - 1) → ℝ) × (Fin (n - 1) → ℝ))} (hU : MeasurableSet U)
    (hUV : U ⊆ {p | isValidAngleRatio p.1 p.2}) :
    IntegrableOn
      (fun p : (Fin (n - 1) → ℝ) × (Fin (n - 1) → ℝ) ↦
        (∏ j : Fin (n - 1), p.2 j ^ (2 * (n - 1 - j.1) - 1)) *
          (diskUnionUnitArea p.1 p.2) ^ (-(n : ℤ)))
      U volume ∧
    (∫ y in {y ∈ YSet n | ((paramInverse hn y).1.2, (paramInverse hn y).2.2) ∈ U},
        Real.exp (-sniperDiskVol y)) =
      ((Nat.factorial (n - 1) : ℝ) * Real.pi) *
        ∫ p in U,
          (∏ j : Fin (n - 1), p.2 j ^ (2 * (n - 1 - j.1) - 1)) *
            (diskUnionUnitArea p.1 p.2) ^ (-(n : ℤ)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel (by omega : 1 ≤ n)).symm⟩
  have hm : 1 ≤ m := by omega
  have : Measure.IsAddHaarMeasure (volume : Measure ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ))) :=
    Measure.prod.instIsAddHaarMeasure volume volume
  let S₀ : Set ((ℝ × (Fin m → ℝ)) × (ℝ × (Fin m → ℝ))) :=
    {p ∈ XDomainOpen (m + 1) | (p.1.2, p.2.2) ∈ U}
  let SA := eParam m '' S₀
  let SB := cumStepAMap m '' SA
  let eArrow := (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin (m + 1))).symm
  let SB' := eArrow '' SB
  let ΦB : (Fin (m + 1) → ℝ × ℝ) → (Fin (m + 1) → ℝ × ℝ) := fun y i ↦ polarCoord.symm (y i)
  have hS₀_meas : MeasurableSet S₀ := (measurableSet_XDomainOpen (m + 1)).inter
    (hU.preimage ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)))
  have hSA_meas : MeasurableSet SA := (eParam m).measurableEmbedding.measurableSet_image' hS₀_meas
  have hSA_sub : SA ⊆ {p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) | ∀ i, 0 < p.1 i} := by
    rintro _ ⟨⟨⟨θ, θs⟩, ⟨r, ts⟩⟩, hp, rfl⟩ i
    have hp' := (mem_XDomainOpen_iff _).mp hp.1
    have ht := (totalT_pos_iff (Nat.succ_pos m) ts).mp fun k ↦ (hp'.2.2 k).2.1
    rw [eParam_apply]; exact Fin.cases hp'.2.1 ht i
  have hinjA : Set.InjOn (cumStepAMap m) SA := (injOn_cumStepAMap m).mono hSA_sub
  have hSB_meas := measurable_image_of_fderivWithin hSA_meas
    (fun w _ ↦ (hasFDerivAt_cumStepAMap m w).hasFDerivWithinAt) hinjA
  have hSB'_meas := eArrow.measurableEmbedding.measurableSet_image' hSB_meas
  have heArrow_pt : ∀ r θ ts θs i,
      eArrow (cumStepAMap m (eParam m ((θ, θs), (r, ts)))) i =
        (r * cumRad (n := m + 1) ts i, θ + cumAngle (n := m + 1) θs i) := fun r θ ts θs i ↦ by
    simp only [eArrow, MeasurableEquiv.arrowProdEquivProdArrow, Equiv.arrowProdEquivProdArrow,
      eParam_apply, cumStepAMap]
    exact Prod.ext (cumProdMap_cons m r ts i) (cumSumCLM_cons m θ θs i)
  have hSB'_eq : SB' = {y : Fin (m + 1) → ℝ × ℝ |
      ∃ p ∈ S₀, y = fun i ↦ (p.2.1 * cumRad (n := m + 1) p.2.2 i,
        p.1.1 + cumAngle (n := m + 1) p.1.2 i)} := by
    ext y; simp only [SB', SB, SA, Set.mem_image, Set.mem_ofPred_eq]; constructor
    · rintro ⟨_, ⟨_, ⟨⟨⟨θ, θs⟩, ⟨r, ts⟩⟩, hp, rfl⟩, rfl⟩, rfl⟩
      exact ⟨((θ, θs), (r, ts)), hp, funext fun i ↦ heArrow_pt r θ ts θs i⟩
    · rintro ⟨⟨⟨θ, θs⟩, ⟨r, ts⟩⟩, hp, rfl⟩
      exact ⟨cumStepAMap m (eParam m ((θ, θs), (r, ts))),
        ⟨eParam m ((θ, θs), (r, ts)), ⟨((θ, θs), (r, ts)), hp, rfl⟩, rfl⟩,
        funext fun i ↦ heArrow_pt r θ ts θs i⟩
  have hinjB : Set.InjOn ΦB SB' := (injOn_piPolarCoordSymm m).mono (by
    rw [hSB'_eq]; rintro y ⟨p, hp, rfl⟩; exact ⟨p, hp.1, rfl⟩)
  have himg_eq : eR2n m '' (ΦB '' SB') = paramTuplePair (n := m + 1) '' S₀ := by
    ext z; simp only [Set.mem_image, hSB'_eq, Set.mem_ofPred_eq]; constructor
    · rintro ⟨_, ⟨y, ⟨p, hp, rfl⟩, rfl⟩, rfl⟩
      refine ⟨p, hp, funext fun i ↦ ?_⟩; rw [eR2n_polarCoord_symm]; rfl
    · rintro ⟨p, hp, rfl⟩
      refine ⟨ΦB (fun i ↦ (p.2.1 * cumRad (n := m + 1) p.2.2 i,
          p.1.1 + cumAngle (n := m + 1) p.1.2 i)), ⟨_, ⟨p, hp, rfl⟩, rfl⟩, funext fun i ↦ ?_⟩
      rw [eR2n_polarCoord_symm]; rfl
  let YU : Set (Fin (m + 1) → EuclideanSpace ℝ (Fin 2)) :=
    {y ∈ YSet (m + 1) | ((paramInverse hn y).1.2, (paramInverse hn y).2.2) ∈ U}
  let g : (Fin (m + 1) → EuclideanSpace ℝ (Fin 2)) → ℝ := fun y ↦ Real.exp (-sniperDiskVol y)
  have hae_img : paramTuplePair (n := m + 1) '' S₀ =ᵐ[volume] YU := by
    have hbij := paramTuple_bijOn_XDomain_YSet hn
    have hsub : paramTuplePair (n := m + 1) '' S₀ ⊆ YU := by
      rintro _ ⟨p, hp, rfl⟩
      have hpX := XDomainOpen_subset_XDomain (m + 1) hp.1
      refine ⟨hbij.mapsTo hpX, ?_⟩
      rw [paramInverse_paramTuplePair hn hpX]; exact hp.2
    have hdiff : YU \ paramTuplePair (n := m + 1) '' S₀ ⊆
        YSet (m + 1) \ paramTuplePair (n := m + 1) '' XDomainOpen (m + 1) := by
      rintro y ⟨hy, hnot⟩; refine ⟨hy.1, ?_⟩
      rintro ⟨p, hpO, rfl⟩; apply hnot; refine ⟨p, ⟨hpO, ?_⟩, rfl⟩
      have hy2 := hy.2
      rwa [paramInverse_paramTuplePair hn (XDomainOpen_subset_XDomain (m + 1) hpO)] at hy2
    exact ae_eq_set.mpr ⟨by rw [Set.sdiff_eq_empty.mpr hsub, measure_empty],
      measure_mono_null hdiff (ae_eq_set.mp (image_paramTuple_XDomainOpen_ae_eq_YSet hn)).2⟩
  have hg_img : IntegrableOn g (eR2n m '' (ΦB '' SB')) volume := by
    rw [himg_eq]
    exact ((integrableOn_exp_neg_sniperDiskVol (m + 1) (Nat.succ_pos m)).mono_set
      (show YU ⊆ YSet (m + 1) from fun _ hy ↦ hy.1)).congr_set_ae hae_img
  have mp_R2n := volume_preserving_eR2n m
  have mp_arrow : MeasurePreserving eArrow volume volume :=
    (volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin (m + 1))).symm
  have mp_param := volume_preserving_eParam m
  have hg_B' := (mp_R2n.integrableOn_image (eR2n m).measurableEmbedding).mp hg_img
  have hfderivB : ∀ y ∈ SB', HasFDerivWithinAt ΦB (fderivPiPolarCoordSymm y) SB' y :=
    fun y _ ↦ (hasFDerivAt_pi_polarCoord_symm y).hasFDerivWithinAt
  have hg_SB' := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hSB'_meas
    hfderivB hinjB (fun x ↦ g (eR2n m x))).mp hg_B'
  let hB : (Fin (m + 1) → ℝ × ℝ) → ℝ :=
    fun y ↦ |(fderivPiPolarCoordSymm y).det| • g (eR2n m (ΦB y))
  have hg_SB := (mp_arrow.integrableOn_image eArrow.measurableEmbedding).mp hg_SB'
  have hfderivA : ∀ w ∈ SA, HasFDerivWithinAt (cumStepAMap m) (cumStepAFDeriv m w) SA w :=
    fun w _ ↦ (hasFDerivAt_cumStepAMap m w).hasFDerivWithinAt
  have hg_SA := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hSA_meas
    hfderivA hinjA (fun z ↦ hB (eArrow z))).mp hg_SB
  let hA : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) → ℝ :=
    fun w ↦ |(cumStepAFDeriv m w).det| • hB (eArrow (cumStepAMap m w))
  have hg_S₀ := (mp_param.integrableOn_image (eParam m).measurableEmbedding).mp hg_SA
  let F₀ : (ℝ × (Fin m → ℝ)) × (ℝ × (Fin m → ℝ)) → ℝ := fun p ↦
    (p.2.1 ^ (2 * (m + 1) - 1) * ∏ j : Fin m, p.2.2 j ^ (2 * (m - j.1) - 1)) *
      Real.exp (-p.2.1 ^ 2 * diskUnionUnitArea (n := m + 1) p.1.2 p.2.2)
  have hcongr_S₀ : ∀ p ∈ S₀, hA (eParam m p) = F₀ p := by
    rintro ⟨⟨θ, θs⟩, ⟨r, ts⟩⟩ hp
    have hp' := (mem_XDomainOpen_iff _).mp hp.1; rcases hp' with ⟨_, hr, hv⟩
    have ht := (totalT_pos_iff (Nat.succ_pos m) ts).mp fun k ↦ (hv k).2.1
    have hdetA : (cumStepAFDeriv m (eParam m ((θ, θs), (r, ts)))).det =
        r ^ m * ∏ j : Fin m, ts j ^ (m - 1 - j.1) := by
      rw [det_cumStepAFDeriv, eParam_apply]; exact prod_detA_cons m r ts
    have hdetA_pos : 0 < (cumStepAFDeriv m (eParam m ((θ, θs), (r, ts)))).det :=
      hdetA ▸ mul_pos (pow_pos hr m) (Finset.prod_pos fun j _ ↦ pow_pos (ht j) _)
    have hdetB : (fderivPiPolarCoordSymm
        (eArrow (cumStepAMap m (eParam m ((θ, θs), (r, ts)))))).det =
        r ^ (m + 1) * ∏ j : Fin m, ts j ^ (m - j.1) := by
      rw [det_fderivPiPolarCoordSymm]; simp_rw [heArrow_pt]; exact prod_detB_cons m r ts
    have hdetB_pos : 0 < (fderivPiPolarCoordSymm
        (eArrow (cumStepAMap m (eParam m ((θ, θs), (r, ts)))))).det :=
      hdetB ▸ mul_pos (pow_pos hr (m + 1)) (Finset.prod_pos fun j _ ↦ pow_pos (ht j) _)
    have hparam_eq : eR2n m (ΦB (eArrow (cumStepAMap m (eParam m ((θ, θs), (r, ts)))))) =
        paramTuple (n := m + 1) θ r θs ts := by ext i j; rw [eR2n_polarCoord_symm, heArrow_pt]; rfl
    have hg_val : g (paramTuple (n := m + 1) θ r θs ts) =
        Real.exp (-r ^ 2 * diskUnionUnitArea (n := m + 1) θs ts) := by
      dsimp only [g]
      change Real.exp (-diskUnionVol (paramTuple (n := m + 1) θ r θs ts)) = _
      rw [diskUnionVol_paramTuple (n := m + 1) θ hr.le θs ts, neg_mul]
    dsimp only [hA, hB, F₀]
    rw [smul_eq_mul, smul_eq_mul, abs_of_pos hdetA_pos, abs_of_pos hdetB_pos, hdetA, hdetB,
      hparam_eq, hg_val, ← mul_assoc, jacobian_prod_simplify hm r ts]
  have hF₀_int : IntegrableOn F₀ S₀ volume := hg_S₀.congr_fun hcongr_S₀ hS₀_meas
  let B : Set (ℝ × ℝ) := Set.Ioo 0 (2 * Real.pi) ×ˢ Set.Ioi (0 : ℝ)
  let F₁ : (ℝ × ℝ) × ((Fin m → ℝ) × (Fin m → ℝ)) → ℝ := fun z ↦
    (z.1.2 ^ (2 * (m + 1) - 1) * ∏ j : Fin m, z.2.2 j ^ (2 * (m - j.1) - 1)) *
      Real.exp (-z.1.2 ^ 2 * diskUnionUnitArea (n := m + 1) z.2.1 z.2.2)
  have himg_reassoc : eReassoc m '' S₀ = B ×ˢ U := by
    ext ⟨⟨θ, r⟩, ⟨θs, ts⟩⟩; simp only [Set.mem_image, B, Set.mem_prod]; constructor
    · rintro ⟨⟨⟨θ', θs'⟩, ⟨r', ts'⟩⟩, hp, heq⟩
      have hp' := (mem_XDomainOpen_iff _).mp hp.1
      change ((θ', r'), (θs', ts')) = ((θ, r), (θs, ts)) at heq
      rcases Prod.mk.inj heq with ⟨h1, h2⟩
      rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩; rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
      exact ⟨⟨hp'.1, hp'.2.1⟩, hp.2⟩
    · rintro ⟨⟨hθ, hr⟩, hmem⟩
      exact ⟨((θ, θs), (r, ts)), ⟨(mem_XDomainOpen_iff _).mpr ⟨hθ, hr, hUV hmem⟩, hmem⟩, rfl⟩
  have mp_reassoc := volume_preserving_eReassoc m
  have hF₁_eq : ∀ z, F₀ ((eReassoc m).symm z) = F₁ z := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
  have hBU_meas : MeasurableSet (B ×ˢ U) := (measurableSet_Ioo.prod measurableSet_Ioi).prod hU
  have hF₁_int : IntegrableOn F₁ (B ×ˢ U) volume := by
    have h1 := (mp_reassoc.integrableOn_image (eReassoc m).measurableEmbedding).mpr
      (hF₀_int.congr_fun (fun p _ ↦ by simp) hS₀_meas :
        IntegrableOn ((fun z ↦ F₀ ((eReassoc m).symm z)) ∘ eReassoc m) S₀ volume)
    rw [himg_reassoc] at h1; exact h1.congr_fun (fun z _ ↦ hF₁_eq z) hBU_meas
  have hF₁_integral : ∫ p in S₀, F₀ p = ∫ z in B ×ˢ U, F₁ z := by
    have h1 := mp_reassoc.setIntegral_image_emb (eReassoc m).measurableEmbedding
      (fun z ↦ F₀ ((eReassoc m).symm z)) S₀
    have h2 : ∫ p in S₀, F₀ ((eReassoc m).symm (eReassoc m p)) = ∫ p in S₀, F₀ p :=
      setIntegral_congr_fun hS₀_meas fun p _ ↦ by simp
    rw [h2, himg_reassoc] at h1; rw [← h1]
    exact setIntegral_congr_fun hBU_meas fun z _ ↦ hF₁_eq z
  have hF₁_prod : Integrable F₁ ((volume.restrict B).prod (volume.restrict U)) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; exact hF₁_int
  have hinner_val : ∀ q ∈ U, (∫ x in B, F₁ (x, q)) =
      ((Nat.factorial m : ℝ) * Real.pi) *
        ((∏ j : Fin m, q.2 j ^ (2 * (m - j.1) - 1)) *
          (diskUnionUnitArea (n := m + 1) q.1 q.2) ^ (-((m + 1 : ℕ) : ℤ))) := by
    intro ⟨θs, ts⟩ _
    have hW_pos := lt_of_lt_of_le Real.pi_pos (pi_le_diskUnionUnitArea (Nat.succ_pos m) θs ts)
    have hG_eq (x : ℝ × ℝ) : F₁ (x, (θs, ts)) = (∏ j : Fin m, ts j ^ (2 * (m - j.1) - 1)) *
        (x.2 ^ (2 * (m + 1) - 1) * Real.exp (-x.2 ^ 2 * diskUnionUnitArea (n := m + 1) θs ts)) :=
      by dsimp only [F₁]; ring
    simp_rw [hG_eq, integral_const_mul]
    have hr_int : IntegrableOn (fun r : ℝ ↦ r ^ (2 * (m + 1) - 1) *
        Real.exp (-r ^ 2 * diskUnionUnitArea (n := m + 1) θs ts)) (Set.Ioi 0) volume :=
      (integrableOn_rpow_mul_exp_neg_mul_sq hW_pos (s := ((2 * (m + 1) - 1 : ℕ) : ℝ)) (by
          linarith [show (0 : ℝ) ≤ ((2 * (m + 1) - 1 : ℕ) : ℝ) from Nat.cast_nonneg _])).congr_fun
        (fun r _ ↦ by dsimp only; rw [Real.rpow_natCast]; congr 2; ring) measurableSet_Ioi
    have hprod_int : IntegrableOn (fun x : ℝ × ℝ ↦ (1 : ℝ) * (x.2 ^ (2 * (m + 1) - 1) *
        Real.exp (-x.2 ^ 2 * diskUnionUnitArea (n := m + 1) θs ts))) B volume := by
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
      exact (integrableOn_const measure_Ioo_lt_top.ne).integrable.mul_prod hr_int.integrable
    rw [show (∫ x in B, x.2 ^ (2 * (m + 1) - 1) *
          Real.exp (-x.2 ^ 2 * diskUnionUnitArea (n := m + 1) θs ts)) =
        ∫ _θ in Set.Ioo 0 (2 * Real.pi), ∫ r in Set.Ioi (0 : ℝ), r ^ (2 * (m + 1) - 1) *
          Real.exp (-r ^ 2 * diskUnionUnitArea (n := m + 1) θs ts) by
      rw [Measure.volume_eq_prod,
        setIntegral_prod _ (by simpa [Measure.volume_eq_prod] using hprod_int)]]
    have heval := integral_theta_r_exp_neg_mul_sq_aux (Nat.succ_pos m) hW_pos
    rw [Nat.add_one_sub_one] at heval; rw [heval]; ring
  have hfinal_int : IntegrableOn
      (fun q : (Fin m → ℝ) × (Fin m → ℝ) ↦
        (∏ j : Fin m, q.2 j ^ (2 * (m - j.1) - 1)) *
          (diskUnionUnitArea (n := m + 1) q.1 q.2) ^ (-((m + 1 : ℕ) : ℤ))) U volume := by
    have hc_pos := mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos m)) Real.pi_pos
    exact IntegrableOn.congr_fun
      (hF₁_prod.integral_prod_right.const_mul (((Nat.factorial m : ℝ) * Real.pi)⁻¹))
      (fun q hq ↦ by rw [hinner_val q hq, ← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul]) hU
  refine ⟨hfinal_int, ?_⟩
  calc ∫ y in YU, g y
      = ∫ y in eR2n m '' (ΦB '' SB'), g y := by rw [← setIntegral_congr_set hae_img, himg_eq]
    _ = ∫ x in ΦB '' SB', g (eR2n m x) :=
        mp_R2n.setIntegral_image_emb (eR2n m).measurableEmbedding g (ΦB '' SB')
    _ = ∫ y in SB', hB y := integral_image_eq_integral_abs_det_fderiv_smul volume hSB'_meas
        hfderivB hinjB (fun x ↦ g (eR2n m x))
    _ = ∫ z in SB, hB (eArrow z) := mp_arrow.setIntegral_image_emb eArrow.measurableEmbedding hB SB
    _ = ∫ w in SA, hA w := integral_image_eq_integral_abs_det_fderiv_smul volume hSA_meas
        hfderivA hinjA (fun z ↦ hB (eArrow z))
    _ = ∫ p in S₀, hA (eParam m p) :=
        mp_param.setIntegral_image_emb (eParam m).measurableEmbedding hA S₀
    _ = ∫ p in S₀, F₀ p := setIntegral_congr_fun hS₀_meas hcongr_S₀
    _ = ∫ z in B ×ˢ U, F₁ z := hF₁_integral
    _ = ∫ q in U, ∫ x in B, F₁ (x, q) := by
        rw [Measure.volume_eq_prod]
        exact integral_prod_symm F₁ hF₁_prod ▸
          congrArg (fun ν ↦ ∫ z, F₁ z ∂ν) (Measure.prod_restrict B U).symm
    _ = ((Nat.factorial m : ℝ) * Real.pi) *
          ∫ q in U, (∏ j : Fin m, q.2 j ^ (2 * (m - j.1) - 1)) *
            (diskUnionUnitArea (n := m + 1) q.1 q.2) ^ (-((m + 1 : ℕ) : ℤ)) := by
        rw [setIntegral_congr_fun hU hinner_val, integral_const_mul]

private theorem reduced_integrability_and_integral {n : ℕ} (hn : 2 ≤ n) :
    IntegrableOn
      (fun p : (Fin (n - 1) → ℝ) × (Fin (n - 1) → ℝ) ↦
        (∏ j : Fin (n - 1), p.2 j ^ (2 * (n - 1 - j.1) - 1)) *
          (diskUnionUnitArea p.1 p.2) ^ (-(n : ℤ)))
      {p | isValidAngleRatio p.1 p.2} volume ∧
    (∫ y in YSet n, Real.exp (-sniperDiskVol y)) =
      ((Nat.factorial (n - 1) : ℝ) * Real.pi) *
        ∫ p in {p : (Fin (n - 1) → ℝ) × (Fin (n - 1) → ℝ) | isValidAngleRatio p.1 p.2},
          (∏ j : Fin (n - 1), p.2 j ^ (2 * (n - 1 - j.1) - 1)) *
            (diskUnionUnitArea p.1 p.2) ^ (-(n : ℤ)) := by
  have h := reduced_integrability_and_integral_on hn (measurableSet_isValidAngleRatio n) Subset.rfl
  have hY : {y ∈ YSet n | ((paramInverse hn y).1.2, (paramInverse hn y).2.2) ∈
      {p | isValidAngleRatio p.1 p.2}} = YSet n := by
    ext y; simp only [Set.mem_ofPred_eq, and_iff_left_iff_imp]
    intro hy; exact (paramInverse_mem_XDomain hn hy).2.2
  rw [hY] at h; exact h

end JacobianAndIntegral

/-! ### Section 4: Integrating Out `θ` and `r`, and Reduced Integral for `c_n` -/

section ThetaRAndReducedIntegral

private lemma integrand_diskUnion_eqOn_valid {n : ℕ} (hn : 2 ≤ n) :
    Set.EqOn
      (fun p : (Fin (n - 1) → ℝ) × (Fin (n - 1) → ℝ) ↦
        (∏ j : Fin (n - 1), p.2 j ^ (2 * (n - 1 - j.1) - 1)) *
          (diskUnionUnitArea p.1 p.2) ^ (-(n : ℤ)))
      (fun p : (Fin (n - 1) → ℝ) × (Fin (n - 1) → ℝ) ↦
        (∏ j : Fin (n - 1), p.2 j ^ (2 * (n - 1 - j.1) - 1)) *
          (closedFormW n p.1 p.2) ^ (-(n : ℤ)))
      {p | isValidAngleRatio p.1 p.2} := fun p hp ↦ by
  have ht := (totalT_pos_iff (by omega) p.2).mp fun i ↦ (hp i).2.1
  dsimp only
  rw [diskUnionUnitArea_eq_closedFormW_of_mem_domain hn (fun i ↦ (hp i).1) ht
    (fun i hi ↦ (hp i).2.2 hi)]

/-- Evaluating the `(θ, r)` double integral `(∫_0^{2π} ∫_0^∞ r^{2n-1} e^{-r² W} dr dθ)`:
equals `(n - 1)! * π * W^{-n}` for every `1 ≤ n` and `0 < W`. -/
theorem integral_theta_r_exp_neg_mul_sq {n : ℕ} (hn : 1 ≤ n) {W : ℝ} (hW : 0 < W) :
    (∫ _θ in Set.Ioo 0 (2 * Real.pi),
      ∫ r in Set.Ioi (0 : ℝ), r ^ (2 * n - 1) * Real.exp (-r ^ 2 * W)) =
    (Nat.factorial (n - 1) : ℝ) * Real.pi * W ^ (-(n : ℤ)) :=
  integral_theta_r_exp_neg_mul_sq_aux hn hW

/-- Integrability on `{p | isValidAngleRatio p.1 p.2}` for `diskUnionUnitArea` (`2 ≤ n`). -/
theorem integrableOn_angleRatio_diskUnionUnitArea {n : ℕ} (hn : 2 ≤ n) :
    IntegrableOn
      (fun p : (Fin (n - 1) → ℝ) × (Fin (n - 1) → ℝ) ↦
        (∏ j : Fin (n - 1), p.2 j ^ (2 * (n - 1 - j.1) - 1)) *
          (diskUnionUnitArea p.1 p.2) ^ (-(n : ℤ)))
      {p | isValidAngleRatio p.1 p.2} volume :=
  (reduced_integrability_and_integral hn).1

/-- Subset integrability on measurable `U ⊆ {p | isValidAngleRatio p.1 p.2}` for
`diskUnionUnitArea` (`2 ≤ n`). -/
theorem integrableOn_angleRatio_diskUnionUnitArea_on {n : ℕ} (hn : 2 ≤ n)
    {U : Set ((Fin (n - 1) → ℝ) × (Fin (n - 1) → ℝ))}
    (hUV : U ⊆ {p | isValidAngleRatio p.1 p.2}) :
    IntegrableOn
      (fun p : (Fin (n - 1) → ℝ) × (Fin (n - 1) → ℝ) ↦
        (∏ j : Fin (n - 1), p.2 j ^ (2 * (n - 1 - j.1) - 1)) *
          (diskUnionUnitArea p.1 p.2) ^ (-(n : ℤ)))
      U volume :=
  (integrableOn_angleRatio_diskUnionUnitArea hn).mono_set hUV

/-- Integrability on `{p | isValidAngleRatio p.1 p.2}` for `closedFormW` (`2 ≤ n`). -/
theorem integrableOn_angleRatio_closedFormW {n : ℕ} (hn : 2 ≤ n) :
    IntegrableOn
      (fun p : (Fin (n - 1) → ℝ) × (Fin (n - 1) → ℝ) ↦
        (∏ j : Fin (n - 1), p.2 j ^ (2 * (n - 1 - j.1) - 1)) *
          (closedFormW n p.1 p.2) ^ (-(n : ℤ)))
      {p | isValidAngleRatio p.1 p.2} volume :=
  (integrableOn_angleRatio_diskUnionUnitArea hn).congr_fun
    (integrand_diskUnion_eqOn_valid hn) (measurableSet_isValidAngleRatio n)

/-- Subset integrability on `U ⊆ {p | isValidAngleRatio p.1 p.2}` for `closedFormW` (`2 ≤ n`). -/
theorem integrableOn_angleRatio_closedFormW_on {n : ℕ} (hn : 2 ≤ n)
    {U : Set ((Fin (n - 1) → ℝ) × (Fin (n - 1) → ℝ))}
    (hUV : U ⊆ {p | isValidAngleRatio p.1 p.2}) :
    IntegrableOn
      (fun p : (Fin (n - 1) → ℝ) × (Fin (n - 1) → ℝ) ↦
        (∏ j : Fin (n - 1), p.2 j ^ (2 * (n - 1 - j.1) - 1)) *
          (closedFormW n p.1 p.2) ^ (-(n : ℤ)))
      U volume :=
  (integrableOn_angleRatio_closedFormW hn).mono_set hUV

/-- Subset change-of-variables integral on `YSet n` preimage of measurable
`U ⊆ {p | isValidAngleRatio p.1 p.2}` in terms of `diskUnionUnitArea` (`2 ≤ n`). -/
theorem integral_YPreimage_eq_diskUnionUnitArea {n : ℕ} (hn : 2 ≤ n)
    {U : Set ((Fin (n - 1) → ℝ) × (Fin (n - 1) → ℝ))} (hU : MeasurableSet U)
    (hUV : U ⊆ {p | isValidAngleRatio p.1 p.2}) :
    (n : ℝ)⁻¹ *
        ∫ y in {y ∈ YSet n | ((paramInverse hn y).1.2, (paramInverse hn y).2.2) ∈ U},
          Real.exp (-sniperDiskVol y) =
      ((Nat.factorial (n - 1) : ℝ) * Real.pi / n) *
        ∫ p in U,
          (∏ j : Fin (n - 1), p.2 j ^ (2 * (n - 1 - j.1) - 1)) *
            (diskUnionUnitArea p.1 p.2) ^ (-(n : ℤ)) := by
  rw [(reduced_integrability_and_integral_on hn hU hUV).2]; ring

/-- Subset change-of-variables integral on `YSet n` preimage of measurable
`U ⊆ {p | isValidAngleRatio p.1 p.2}` in terms of `closedFormW` (`2 ≤ n`). -/
theorem integral_YPreimage_eq_closedFormW {n : ℕ} (hn : 2 ≤ n)
    {U : Set ((Fin (n - 1) → ℝ) × (Fin (n - 1) → ℝ))} (hU : MeasurableSet U)
    (hUV : U ⊆ {p | isValidAngleRatio p.1 p.2}) :
    (n : ℝ)⁻¹ *
        ∫ y in {y ∈ YSet n | ((paramInverse hn y).1.2, (paramInverse hn y).2.2) ∈ U},
          Real.exp (-sniperDiskVol y) =
      ((Nat.factorial (n - 1) : ℝ) * Real.pi / n) *
        ∫ p in U,
          (∏ j : Fin (n - 1), p.2 j ^ (2 * (n - 1 - j.1) - 1)) *
            (closedFormW n p.1 p.2) ^ (-(n : ℤ)) := by
  rw [integral_YPreimage_eq_diskUnionUnitArea hn hU hUV,
    setIntegral_congr_fun hU ((integrand_diskUnion_eqOn_valid hn).mono hUV)]

/-- Reduced integral formula for `c_n` in terms of `diskUnionUnitArea` (`2 ≤ n`). -/
theorem cCoeff_eq_integral_diskUnionUnitArea {n : ℕ} (hn : 2 ≤ n) :
    cCoeff n =
      ((Nat.factorial (n - 1) : ℝ) * Real.pi / n) *
        ∫ p in {p : (Fin (n - 1) → ℝ) × (Fin (n - 1) → ℝ) | isValidAngleRatio p.1 p.2},
          (∏ j : Fin (n - 1), p.2 j ^ (2 * (n - 1 - j.1) - 1)) *
            (diskUnionUnitArea p.1 p.2) ^ (-(n : ℤ)) := by
  rw [cCoeff_eq_counterclockwise_integral (by omega : 1 ≤ n),
    (reduced_integrability_and_integral hn).2]
  ring

/-- **Reduced integral formula for `c_n`** in terms of `closedFormW` (`2 ≤ n`). -/
theorem cCoeff_eq_integral_closedFormW {n : ℕ} (hn : 2 ≤ n) :
    cCoeff n =
      ((Nat.factorial (n - 1) : ℝ) * Real.pi / n) *
        ∫ p in {p : (Fin (n - 1) → ℝ) × (Fin (n - 1) → ℝ) | isValidAngleRatio p.1 p.2},
          (∏ j : Fin (n - 1), p.2 j ^ (2 * (n - 1 - j.1) - 1)) *
            (closedFormW n p.1 p.2) ^ (-(n : ℤ)) := by
  rw [cCoeff_eq_integral_diskUnionUnitArea hn,
    setIntegral_congr_fun (measurableSet_isValidAngleRatio n) (integrand_diskUnion_eqOn_valid hn)]

end ThetaRAndReducedIntegral

end

end Papers.arxiv_2409_06068
