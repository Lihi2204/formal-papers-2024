module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantinos Konstantos, Pavlos Motakis,
   "Orthogonal factors of operators on the Rosenthal X, spaces and the
   Bourgain-Rosenthal-Schechtman Rωp space", arXiv:2401.09583, https://arxiv.org/abs/2401.09583,
   DOI: https://doi.org/10.1016/j.jfa.2024.110802. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.BanachLocalTheory.StrategicReproducibility
public import Papers.arxiv_2401_09583.XpwSpace

import Mathlib.Topology.Algebra.Module.Equiv.Prod

/-!
# Strategic Reproducibility, Factorization Property, and Isomorphism of `X_{p,w}` Spaces

This module proves the main results of Section 2 of arXiv:2401.09583 on Rosenthal's `X_{p,w}`,
`X_p`, and dual `X_{q,w}` Banach spaces:
1. Strategic reproducibility (`RosenthalXpw.isStrategicallyReproducible_unitVectorBasis`) and the
   factorization property (`RosenthalXpw.hasFactorizationProperty_unitVectorBasis`) of the unit
   vector basis of `X_{p,w}` for every `2 < p < ∞` and every `(∗)` weight `w`, together with the
   concrete specialization to `RosenthalXp p`.
2. The dual space `RosenthalXqw q w = StrongDual ℝ (RosenthalXpw (q / (q - 1)) w)` for `1 < q < 2`
   and the factorization property of its biorthogonal dual basis
   (`RosenthalXpw.hasFactorizationProperty_dualBasis`,
   `RosenthalXqw.hasFactorizationProperty_dualUnitVectorBasis`).
3. Rosenthal's isomorphism theorem (`RosenthalXpw.equivOfRosenthalWeight`,
   `RosenthalXpw.nonempty_continuousLinearEquiv`): for `2 < p < ∞`, any two `(∗)` weights `w, w'`
   yield isomorphic Banach spaces `X_{p,w} ≃L[ℝ] X_{p,w'}`.

## Main declarations

* `RosenthalXpw.weightChangeCLM`, `RosenthalXpw.equivOfWeightBounds`: bounded coordinate-identity
  operators and topological linear equivalences between `X_{p,u}` and `X_{p,v}` under pointwise
  weight domination.
* `RosenthalXpw.isStrategicallyReproducible_unitVectorBasis`,
  `RosenthalXpw.hasFactorizationProperty_unitVectorBasis`,
  `RosenthalXp.hasFactorizationProperty_unitVectorBasis`: strategic reproducibility and the
  factorization property of the unit vector basis of `X_{p,w}` and `X_p` (`2 < p < ∞`).
* `RosenthalXqw`, `RosenthalXqw.dualUnitVectorBasis`,
  `RosenthalXpw.hasFactorizationProperty_dualBasis`,
  `RosenthalXqw.hasFactorizationProperty_dualUnitVectorBasis`: the dual Rosenthal space `X_{q,w}`
  (`1 < q < 2`) and the factorization property of its biorthogonal basis.
* `RosenthalXpw.equivOfRosenthalWeight`, `RosenthalXpw.nonempty_continuousLinearEquiv`: mutual
  Banach-space isomorphism of `X_{p,w}` and `X_{p,w'}` for all `(∗)` weights `w, w'` (`2 < p < ∞`).

## Source correspondence

Formalizes Theorem 2.2 (lines 410–411), Theorem 2.9 (`\label{big theorem for Xp}`, lines 495–560),
and Theorem 2.10 (lines 563–565) of arXiv:2401.09583.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_09583

open Filter Finset Function Set Topology
open scoped BigOperators ENNReal NNReal lp RosenthalXpw

namespace RosenthalXpw

/-! ### Part 1: Greedy disjoint block selection for `(∗)` weights -/

section GreedyBlockSelection

private theorem exists_Ico_blockWeight_bounds {p : ℝ} (hp : 2 < p) {w : ℕ → ℝ}
    (hw : IsRosenthalWeight p w) {u : ℝ} (hu : 0 < u) {η : ℝ} (hη : 1 < η) (N_min : ℕ) :
    ∃ N M : ℕ, N_min ≤ N ∧ N < M ∧
      u ≤ (∑ n ∈ Finset.Ico N M, (w n) ^ (2 * p / (p - 2))) ^ ((p - 2) / (2 * p)) ∧
      (∑ n ∈ Finset.Ico N M, (w n) ^ (2 * p / (p - 2))) ^ ((p - 2) / (2 * p)) ≤ η * u := by
  classical
  have hp0 : 0 < p := by linarith
  have hp2 : 0 < p - 2 := sub_pos.mpr hp
  let r : ℝ := 2 * p / (p - 2)
  have hr_pos : 0 < r := div_pos (by positivity) hp2
  have hη_pos : 0 < η := zero_lt_one.trans hη
  have hηr : 1 < η ^ r := Real.one_lt_rpow hη hr_pos
  have hur_pos : 0 < u ^ r := Real.rpow_pos_of_pos hu r
  let δ : ℝ := (η ^ r - 1) * u ^ r
  have hδ_pos : 0 < δ := mul_pos (sub_pos.mpr hηr) hur_pos
  have hwr_zero : Tendsto (fun n ↦ (w n) ^ r) atTop (𝓝 0) := by
    have hc : Continuous fun t : ℝ ↦ t ^ r := Real.continuous_rpow_const hr_pos.le
    simpa only [Function.comp_def, Real.zero_rpow hr_pos.ne'] using
      (hc.tendsto 0).comp hw.tendsto_zero
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hwr_zero.eventually (ge_mem_nhds hδ_pos))
  let N : ℕ := max N_min N₀
  have hN_min : N_min ≤ N := le_max_left _ _
  have hN_small : ∀ n, N ≤ n → (w n) ^ r ≤ δ := fun n hn ↦
    hN₀ n ((le_max_right N_min N₀).trans hn)
  have hex : ∃ M : ℕ, N < M ∧ u ^ r ≤ ∑ n ∈ Finset.Ico N M, (w n) ^ r := by
    by_contra hnot
    push Not at hnot
    apply hw.not_summable
    let B₀ : ℝ := (∑ n ∈ Finset.range N, (w n) ^ r) + u ^ r
    refine summable_of_sum_range_le (fun n ↦ Real.rpow_nonneg (hw.nonneg n) r) (c := B₀) fun K ↦ ?_
    by_cases hNK : K ≤ N
    · have hsub : ∑ n ∈ Finset.range K, (w n) ^ r ≤ ∑ n ∈ Finset.range N, (w n) ^ r :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hNK)
          fun n _ _ ↦ Real.rpow_nonneg (hw.nonneg n) r
      linarith
    · have hlt : N < K := not_le.mp hNK
      rw [← Finset.sum_range_add_sum_Ico _ hlt.le]
      linarith [(hnot K hlt).le]
  let M : ℕ := Nat.find hex
  obtain ⟨hNM, hlow⟩ := Nat.find_spec hex
  let M' : ℕ := M - 1
  have hNM' : N ≤ M' := by omega
  have hM_succ : M = M' + 1 := by omega
  have hprev_le : ∑ n ∈ Finset.Ico N M', (w n) ^ r ≤ u ^ r := by
    rcases eq_or_lt_of_le hNM' with h_eq | h_lt
    · rw [← h_eq, Finset.Ico_self, Finset.sum_empty]; exact hur_pos.le
    · have hmin := Nat.find_min hex (show M' < M by omega)
      push Not at hmin
      exact (hmin h_lt).le
  have hupp_r : ∑ n ∈ Finset.Ico N M, (w n) ^ r ≤ (η * u) ^ r := by
    rw [hM_succ, Finset.sum_Ico_succ_top hNM', Real.mul_rpow hη_pos.le hu.le]
    have hlast : (w M') ^ r ≤ (η ^ r - 1) * u ^ r := hN_small M' hNM'
    linarith
  have hS_nn : 0 ≤ ∑ n ∈ Finset.Ico N M, (w n) ^ r :=
    Finset.sum_nonneg fun n _ ↦ Real.rpow_nonneg (hw.nonneg n) r
  have hexp_inv : r * ((p - 2) / (2 * p)) = 1 := by
    have h1 : p - 2 ≠ 0 := hp2.ne'
    have h2 : 2 * p ≠ 0 := by positivity
    simp only [r]; field_simp
  have hexp_pos : 0 ≤ (p - 2) / (2 * p) := div_nonneg hp2.le (by positivity)
  refine ⟨N, M, hN_min, hNM, ?_, ?_⟩
  · calc u = (u ^ r) ^ ((p - 2) / (2 * p)) := by
          rw [← Real.rpow_mul hu.le, hexp_inv, Real.rpow_one]
      _ ≤ (∑ n ∈ Finset.Ico N M, (w n) ^ r) ^ ((p - 2) / (2 * p)) :=
          Real.rpow_le_rpow hur_pos.le hlow hexp_pos
  · calc (∑ n ∈ Finset.Ico N M, (w n) ^ r) ^ ((p - 2) / (2 * p))
        ≤ ((η * u) ^ r) ^ ((p - 2) / (2 * p)) :=
          Real.rpow_le_rpow hS_nn hupp_r hexp_pos
      _ = η * u := by
          rw [← Real.rpow_mul (mul_nonneg hη_pos.le hu.le), hexp_inv, Real.rpow_one]

private def nextBlock (p : ℝ) (hp : 2 < p) (w : ℕ → ℝ) (hw : IsRosenthalWeight p w)
    (u : ℝ) (hu : 0 < u) (η : ℝ) (hη : 1 < η) (N_min : ℕ) : ℕ × ℕ :=
  let h := exists_Ico_blockWeight_bounds hp hw hu hη N_min
  (h.choose, h.choose_spec.choose)

private theorem nextBlock_spec {p : ℝ} (hp : 2 < p) {w : ℕ → ℝ} (hw : IsRosenthalWeight p w)
    {u : ℝ} (hu : 0 < u) {η : ℝ} (hη : 1 < η) (N_min : ℕ) :
    let iv := nextBlock p hp w hw u hu η hη N_min
    N_min ≤ iv.1 ∧ iv.1 < iv.2 ∧
      u ≤ (∑ n ∈ Finset.Ico iv.1 iv.2, (w n) ^ (2 * p / (p - 2))) ^ ((p - 2) / (2 * p)) ∧
      (∑ n ∈ Finset.Ico iv.1 iv.2, (w n) ^ (2 * p / (p - 2))) ^ ((p - 2) / (2 * p)) ≤ η * u :=
  (exists_Ico_blockWeight_bounds hp hw hu hη N_min).choose_spec.choose_spec

end GreedyBlockSelection

/-! ### Part 2: Coordinate-identity operators under weight comparison -/

section WeightComparison

private theorem sum_weighted_sq_le_of_abs_le {u v : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (huv : ∀ n, |v n| ≤ C * |u n|) {p : ℝ}
    (x : RosenthalXpw p u) (s : Finset ℕ) :
    ∑ n ∈ s, ‖x n * v n‖ ^ (2 : ℝ≥0∞).toReal ≤
      (C * ‖x.toWeightedL2‖) ^ (2 : ℝ≥0∞).toReal := by
  have h2r : (2 : ℝ≥0∞).toReal = 2 := rfl
  rw [h2r, Real.mul_rpow hC (norm_nonneg _)]
  calc ∑ n ∈ s, ‖x n * v n‖ ^ (2 : ℝ)
      ≤ ∑ n ∈ s, (C * ‖(x.toWeightedL2 : ℕ → ℝ) n‖) ^ (2 : ℝ) := by
        gcongr with n _
        simp only [toWeightedL2_apply, Real.norm_eq_abs, abs_mul]
        calc |x n| * |v n| ≤ |x n| * (C * |u n|) :=
              mul_le_mul_of_nonneg_left (huv n) (abs_nonneg _)
          _ = C * (|x n| * |u n|) := by ring
    _ = C ^ (2 : ℝ) * ∑ n ∈ s, ‖(x.toWeightedL2 : ℕ → ℝ) n‖ ^ (2 : ℝ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun n _ ↦ Real.mul_rpow hC (norm_nonneg _)
    _ ≤ C ^ (2 : ℝ) * ‖x.toWeightedL2‖ ^ (2 : ℝ) :=
        mul_le_mul_of_nonneg_left
          (lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) x.toWeightedL2 s) (by positivity)

/-- Bounded coordinate-identity operator `X_{p,u} →L[ℝ] X_{p,v}` when `|v_n| ≤ C |u_n|` (`C ≥ 0`),
with operator norm at most `max 1 C`. -/
def weightChangeCLM (p : ℝ) [Fact (1 ≤ p)] {u v : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (huv : ∀ n, |v n| ≤ C * |u n|) : RosenthalXpw p u →L[ℝ] RosenthalXpw p v :=
  LinearMap.mkContinuous
    { toFun x := ⟨x, x.memℓp_p,
        memℓp_gen (summable_of_sum_le (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
          (sum_weighted_sq_le_of_abs_le hC huv x))⟩
      map_add' _ _ := by ext n; rfl
      map_smul' _ _ := by ext n; rfl }
    (max 1 C)
    (fun x ↦ by
      let z : RosenthalXpw p v := ⟨x, x.memℓp_p,
        memℓp_gen (summable_of_sum_le (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
          (sum_weighted_sq_le_of_abs_le hC huv x))⟩
      change ‖z‖ ≤ max 1 C * ‖x‖
      rw [norm_le_iff]
      refine ⟨?_, ?_⟩
      · calc ‖z.toLp‖ = ‖x.toLp‖ := rfl
          _ ≤ 1 * ‖x‖ := by rw [one_mul]; exact x.norm_toLp_le
          _ ≤ max 1 C * ‖x‖ := mul_le_mul_of_nonneg_right (le_max_left 1 C) (norm_nonneg x)
      · calc ‖z.toWeightedL2‖ ≤ C * ‖x.toWeightedL2‖ :=
              lp.norm_le_of_forall_sum_le (p := 2) (by norm_num)
                (mul_nonneg hC (norm_nonneg _)) (sum_weighted_sq_le_of_abs_le hC huv x)
          _ ≤ C * ‖x‖ := mul_le_mul_of_nonneg_left x.norm_toWeightedL2_le hC
          _ ≤ max 1 C * ‖x‖ := mul_le_mul_of_nonneg_right (le_max_right 1 C) (norm_nonneg x))

@[simp, grind =]
theorem weightChangeCLM_apply (p : ℝ) [Fact (1 ≤ p)] {u v : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (huv : ∀ n, |v n| ≤ C * |u n|) (x : RosenthalXpw p u) (n : ℕ) :
    weightChangeCLM p hC huv x n = x n := by rfl

/-- The operator norm of `weightChangeCLM` is at most `max 1 C`. -/
theorem norm_weightChangeCLM_le (p : ℝ) [Fact (1 ≤ p)] {u v : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (huv : ∀ n, |v n| ≤ C * |u n|) :
    ‖weightChangeCLM p hC huv‖ ≤ max 1 C :=
  LinearMap.mkContinuous_norm_le _ (le_trans zero_le_one (le_max_left 1 C)) _

/-- Topological linear equivalence `X_{p,u} ≃L[ℝ] X_{p,v}` induced by two-sided pointwise weight
bounds `c₁ |u_n| ≤ |v_n| ≤ c₂ |u_n|` (`0 < c₁`, `0 ≤ c₂`). -/
def equivOfWeightBounds (p : ℝ) [Fact (1 ≤ p)] {u v : ℕ → ℝ} {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂)
    (h1 : ∀ n, c₁ * |u n| ≤ |v n|) (h2 : ∀ n, |v n| ≤ c₂ * |u n|) :
    RosenthalXpw p u ≃L[ℝ] RosenthalXpw p v :=
  ContinuousLinearEquiv.equivOfInverse
    (weightChangeCLM p hc₂ h2)
    (weightChangeCLM p (inv_nonneg.mpr hc₁.le) fun n ↦
      (le_inv_mul_iff₀ hc₁).mpr (h1 n))
    (fun x ↦ by ext n; rfl)
    (fun y ↦ by ext n; rfl)

@[simp, grind =]
theorem equivOfWeightBounds_apply (p : ℝ) [Fact (1 ≤ p)] {u v : ℕ → ℝ} {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂)
    (h1 : ∀ n, c₁ * |u n| ≤ |v n|) (h2 : ∀ n, |v n| ≤ c₂ * |u n|)
    (x : RosenthalXpw p u) (n : ℕ) :
    equivOfWeightBounds p hc₁ hc₂ h1 h2 x n = x n := by rfl

end WeightComparison

/-! ### Part 3: Strategic reproducibility and factorization property of `X_{p,w}` -/

section StrategicReproducibility

private def strategyInterval (p : ℝ) (hp : 2 < p) (w : ℕ → ℝ) (hw : IsRosenthalWeight p w)
    (η : ℝ) (hη : 1 < η) : (k : ℕ) → (Fin (k + 1) → ℕ) → ℕ × ℕ
  | 0, p_seq => nextBlock p hp w hw (w 0) (hw.pos 0) η hη (p_seq 0)
  | k + 1, p_seq =>
    let prev := strategyInterval p hp w hw η hη k (Fin.init p_seq)
    nextBlock p hp w hw (w (k + 1)) (hw.pos (k + 1)) η hη (max (p_seq (Fin.last (k + 1))) prev.2)

private def stratPlay (p : ℝ) (hp : 2 < p) (w : ℕ → ℝ) (hw : IsRosenthalWeight p w)
    (η : ℝ) (hη : 1 < η) (n : ℕ → ℕ) (k : ℕ) : ℕ × ℕ :=
  strategyInterval p hp w hw η hη k (fun i : Fin (k + 1) ↦ n i.1)

private def reproStrategy (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (w : ℕ → ℝ)
    (hw : IsRosenthalWeight p w) (η : ℝ) (hη : 1 < η) (k : ℕ) (p_seq : Fin (k + 1) → ℕ) :
    RosenthalXpw p w × StrongDual ℝ (RosenthalXpw p w) :=
  let iv := strategyInterval p hp w hw η hη k p_seq
  let B := Finset.Ico iv.1 iv.2
  let S := ∑ m ∈ B, (w m) ^ (2 * p / (p - 2))
  (S ^ (-1 / p) • ∑ m ∈ B, (w m) ^ (2 / (p - 2)) • unitVectorBasis p w m,
   S ^ (1 / p - 1) • ∑ m ∈ B, (w m) ^ ((2 * p - 2) / (p - 2)) • (unitVectorBasis p w).coord m)

private theorem stratPlay_coherent {p : ℝ} (hp : 2 < p) {w : ℕ → ℝ}
    (hw : IsRosenthalWeight p w) {η : ℝ} (hη : 1 < η) (n : ℕ → ℕ) :
    (∀ k, n k ≤ (stratPlay p hp w hw η hη n k).1 ∧
      (stratPlay p hp w hw η hη n k).1 < (stratPlay p hp w hw η hη n k).2 ∧
      w k ≤ (∑ m ∈ Finset.Ico (stratPlay p hp w hw η hη n k).1
          (stratPlay p hp w hw η hη n k).2, (w m) ^ (2 * p / (p - 2))) ^
        ((p - 2) / (2 * p)) ∧
      (∑ m ∈ Finset.Ico (stratPlay p hp w hw η hη n k).1
          (stratPlay p hp w hw η hη n k).2, (w m) ^ (2 * p / (p - 2))) ^
        ((p - 2) / (2 * p)) ≤ η * w k) ∧
    ∀ j k, j < k → (stratPlay p hp w hw η hη n j).2 ≤ (stratPlay p hp w hw η hη n k).1 := by
  have hinit : ∀ k, Fin.init (fun i : Fin (k + 2) ↦ n i.1) = fun i : Fin (k + 1) ↦ n i.1 :=
    fun _ ↦ by ext i; rfl
  have hsucc : ∀ k, stratPlay p hp w hw η hη n (k + 1) =
      nextBlock p hp w hw (w (k + 1)) (hw.pos (k + 1)) η hη
        (max (n (k + 1)) (stratPlay p hp w hw η hη n k).2) := fun k ↦ by
    simp only [stratPlay, strategyInterval, hinit k, Fin.val_last]
  have hspec : ∀ k, n k ≤ (stratPlay p hp w hw η hη n k).1 ∧
      (stratPlay p hp w hw η hη n k).1 < (stratPlay p hp w hw η hη n k).2 ∧
      w k ≤ (∑ m ∈ Finset.Ico (stratPlay p hp w hw η hη n k).1
          (stratPlay p hp w hw η hη n k).2, (w m) ^ (2 * p / (p - 2))) ^
        ((p - 2) / (2 * p)) ∧
      (∑ m ∈ Finset.Ico (stratPlay p hp w hw η hη n k).1
          (stratPlay p hp w hw η hη n k).2, (w m) ^ (2 * p / (p - 2))) ^
        ((p - 2) / (2 * p)) ≤ η * w k := fun k ↦ by
    cases k with
    | zero =>
      simpa only [stratPlay, strategyInterval, Fin.val_zero] using
        nextBlock_spec hp hw (hw.pos 0) hη (n 0)
    | succ k =>
      have hsp := nextBlock_spec hp hw (hw.pos (k + 1)) hη
        (max (n (k + 1)) (stratPlay p hp w hw η hη n k).2)
      rw [hsucc k]
      exact ⟨(le_max_left _ _).trans hsp.1, hsp.2⟩
  have hstep : ∀ k, (stratPlay p hp w hw η hη n k).2 ≤
      (stratPlay p hp w hw η hη n (k + 1)).1 := fun k ↦ by
    have hsp := nextBlock_spec hp hw (hw.pos (k + 1)) hη
      (max (n (k + 1)) (stratPlay p hp w hw η hη n k).2)
    rw [hsucc k]
    exact (le_max_right _ _).trans hsp.1
  refine ⟨hspec, fun j k hjk ↦ ?_⟩
  induction hjk with
  | refl => exact hstep j
  | @step m _ ih => exact ih.trans ((le_of_lt (hspec m).2.1).trans (hstep m))

/-- Quantitative strategic reproducibility of the unit vector basis of `RosenthalXpw p w`: for
every `2 < p < ∞`, every `(∗)` weight `w`, and every `ε > 0`, Player (II) has a winning strategy
with impartial equivalence constant `1 + ε`. -/
theorem isStrategicallyReproducible_unitVectorBasis_of_pos {p : ℝ} (hp : 2 < p)
    [Fact (1 ≤ p)] {w : ℕ → ℝ} (hw : IsRosenthalWeight p w) {ε : ℝ} (hε : 0 < ε) :
    ∃ σ : (k : ℕ) → (Fin (k + 1) → ℕ) → RosenthalXpw p w × StrongDual ℝ (RosenthalXpw p w),
      ∀ n : ℕ → ℕ,
        let b := unitVectorBasis p w
        let v : ℕ → RosenthalXpw p w := fun k ↦ (σ k fun i : Fin (k + 1) ↦ n i.1).1
        let vDual : ℕ → StrongDual ℝ (RosenthalXpw p w) :=
          fun k ↦ (σ k fun i : Fin (k + 1) ↦ n i.1).2
        (∀ k, v k ∈ Submodule.span ℝ (b '' Set.Ici (n k))) ∧
        (∀ k, vDual k ∈ Submodule.span ℝ (b.coord '' Set.Ici (n k))) ∧
        NormedSpace.AreImpartiallyEquivalent ℝ (1 + ε) v b ∧
        NormedSpace.AreImpartiallyEquivalent ℝ (1 + ε) vDual b.coord ∧
        ∀ k l, vDual k (v l) = if k = l then 1 else 0 := by
  have hp0 : 0 < p := by linarith
  let η : ℝ := Real.sqrt (1 + ε)
  have h1ε : 1 < 1 + ε := by linarith
  have hη : 1 < η := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_lt_sqrt zero_le_one h1ε
  refine ⟨reproStrategy p hp w hw η hη, fun n ↦ ?_⟩
  dsimp only
  let b := unitVectorBasis p w
  obtain ⟨hspec, hord⟩ := stratPlay_coherent hp hw hη n
  let E : ℕ → Finset ℕ :=
    fun k ↦ Finset.Ico (stratPlay p hp w hw η hη n k).1 (stratPlay p hp w hw η hη n k).2
  have hne : ∀ k, (E k).Nonempty := fun k ↦ Finset.nonempty_Ico.mpr (hspec k).2.1
  have hdisj : Pairwise (Disjoint on E) := fun j k hjk ↦
    Finset.disjoint_left.mpr fun m hmj hmk ↦ by
      rcases Finset.mem_Ico.mp hmj with ⟨hmj1, hmj2⟩
      rcases Finset.mem_Ico.mp hmk with ⟨hmk1, hmk2⟩
      rcases lt_or_gt_of_ne hjk with hlt | hgt
      · have := hord j k hlt; omega
      · have := hord k j hgt; omega
  let β : ℕ → ℝ := blockWeight p w E
  have hw_le_β : ∀ k, |w k| ≤ 1 * |β k| := fun k ↦ by
    rw [one_mul, abs_of_pos (hw.pos k), abs_of_pos (blockWeight_pos hw.pos (hne k))]
    exact (hspec k).2.2.1
  have hβ_le_w : ∀ k, |β k| ≤ η * |w k| := fun k ↦ by
    rw [abs_of_pos (blockWeight_pos hw.pos (hne k)), abs_of_pos (hw.pos k)]
    exact (hspec k).2.2.2
  let I_wβ : RosenthalXpw p β →L[ℝ] RosenthalXpw p w := weightChangeCLM p zero_le_one hw_le_β
  let I_βw : RosenthalXpw p w →L[ℝ] RosenthalXpw p β :=
    weightChangeCLM p (zero_le_one.trans hη.le) hβ_le_w
  let Φ := blockEmbed p hp w hw.pos E hdisj hne
  let Ψ := blockCoeffCLM p hp w hw.pos E hdisj hne
  let V : RosenthalXpw p w →L[ℝ] RosenthalXpw p w := Φ.toContinuousLinearMap.comp I_βw
  let U : RosenthalXpw p w →L[ℝ] RosenthalXpw p w := I_wβ.comp Ψ
  have hU_norm : ‖U‖ ≤ 1 := by
    calc ‖U‖ ≤ ‖I_wβ‖ * ‖Ψ‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ max 1 1 * 1 := mul_le_mul (norm_weightChangeCLM_le p zero_le_one hw_le_β)
          (norm_blockCoeffCLM_le p hp w hw.pos E hdisj hne) (norm_nonneg _) (by positivity)
      _ = 1 := by norm_num
  have hV_norm : ‖V‖ ≤ η := by
    calc ‖V‖ ≤ ‖Φ.toContinuousLinearMap‖ * ‖I_βw‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * max 1 η := mul_le_mul (LinearIsometry.norm_toContinuousLinearMap_le _)
          (norm_weightChangeCLM_le p (zero_le_one.trans hη.le) hβ_le_w)
          (norm_nonneg _) zero_le_one
      _ = η := by rw [one_mul, max_eq_right hη.le]
  have hUV : ∀ x, U (V x) = x := fun x ↦ by
    change I_wβ (Ψ (Φ (I_βw x))) = x
    rw [blockCoeffCLM_blockEmbed]
    ext m; rfl
  let v : ℕ → RosenthalXpw p w :=
    fun k ↦ (reproStrategy p hp w hw η hη k fun i : Fin (k + 1) ↦ n i.1).1
  let vDual : ℕ → StrongDual ℝ (RosenthalXpw p w) :=
    fun k ↦ (reproStrategy p hp w hw η hη k fun i : Fin (k + 1) ↦ n i.1).2
  have hv_eq : ∀ k, v k = blockVec p w E k := fun k ↦ by
    have hS_pos : 0 < blockSum p w E k := blockSum_pos (p := p) hw.pos (hne k)
    change (blockSum p w E k) ^ (-1 / p) • blockRaw p w E k =
      (blockNormLp p w E k)⁻¹ • blockRaw p w E k
    congr 1
    rw [blockNormLp_eq hp hw.pos k, ← Real.rpow_neg hS_pos.le, neg_div]
  have hv_Vb : ∀ k, V (b k) = v k := fun k ↦ by
    have hI : I_βw (b k) = single p β k 1 := by ext m; rfl
    change Φ (I_βw (b k)) = v k
    rw [hI, blockEmbed_single_one, hv_eq]
  have hvd_Ub : ∀ k, (b.coord k).comp U = vDual k := fun k ↦ by
    ext x
    rw [ContinuousLinearMap.comp_apply]
    change evalCLM p w k (I_wβ (Ψ x)) =
      ((blockSum p w E k) ^ (1 / p - 1) •
        ∑ m ∈ E k, (w m) ^ ((2 * p - 2) / (p - 2)) • (unitVectorBasis p w).coord m) x
    rw [evalCLM_apply, weightChangeCLM_apply, blockCoeffCLM_apply, blockCoeff_eq hp hw.pos (hne k)]
    simp [smul_eq_mul]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k
    change (blockSum p w E k) ^ (-1 / p) • ∑ m ∈ E k, (w m) ^ (2 / (p - 2)) • b m ∈ _
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun m hm ↦ Submodule.smul_mem _ _ ?_)
    exact Submodule.subset_span ⟨m, (hspec k).1.trans (Finset.mem_Ico.mp hm).1, rfl⟩
  · intro k
    change (blockSum p w E k) ^ (1 / p - 1) •
      ∑ m ∈ E k, (w m) ^ ((2 * p - 2) / (p - 2)) • b.coord m ∈ _
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun m hm ↦ Submodule.smul_mem _ _ ?_)
    exact Submodule.subset_span ⟨m, (hspec k).1.trans (Finset.mem_Ico.mp hm).1, rfl⟩
  · rw [NormedSpace.areImpartiallyEquivalent_iff]
    refine ⟨h1ε.le, fun a ↦ ?_⟩
    have hmap : a.sum (fun k c ↦ c • v k) = V (a.sum fun k c ↦ c • b k) := by
      simp only [Finsupp.sum, map_sum, map_smul, hv_Vb]
    have hinv : a.sum (fun k c ↦ c • b k) = U (a.sum fun k c ↦ c • v k) := by
      rw [hmap, hUV]
    have hη_pos : 0 < η := zero_lt_one.trans hη
    refine ⟨?_, ?_⟩
    · rw [inv_mul_le_iff₀ hη_pos]
      calc ‖a.sum fun k c ↦ c • b k‖
          = ‖U (a.sum fun k c ↦ c • v k)‖ := congrArg norm hinv
        _ ≤ ‖U‖ * ‖a.sum fun k c ↦ c • v k‖ := U.le_opNorm _
        _ ≤ 1 * ‖a.sum fun k c ↦ c • v k‖ :=
            mul_le_mul_of_nonneg_right hU_norm (norm_nonneg _)
        _ ≤ η * ‖a.sum fun k c ↦ c • v k‖ :=
            mul_le_mul_of_nonneg_right hη.le (norm_nonneg _)
    · calc ‖a.sum fun k c ↦ c • v k‖
          = ‖V (a.sum fun k c ↦ c • b k)‖ := congrArg norm hmap
        _ ≤ ‖V‖ * ‖a.sum fun k c ↦ c • b k‖ := V.le_opNorm _
        _ ≤ η * ‖a.sum fun k c ↦ c • b k‖ :=
            mul_le_mul_of_nonneg_right hV_norm (norm_nonneg _)
  · rw [NormedSpace.areImpartiallyEquivalent_iff]
    refine ⟨h1ε.le, fun a ↦ ?_⟩
    let fb : StrongDual ℝ (RosenthalXpw p w) := a.sum fun k c ↦ c • b.coord k
    let fv : StrongDual ℝ (RosenthalXpw p w) := a.sum fun k c ↦ c • vDual k
    have hfv : fv = fb.comp U := by
      ext x
      simp only [fv, fb, Finsupp.sum, _root_.sum_apply,
        ContinuousLinearMap.comp_apply, _root_.smul_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← hvd_Ub k, ContinuousLinearMap.comp_apply]
    have hfb : fb = fv.comp V := by
      ext x; rw [hfv]; simp only [ContinuousLinearMap.comp_apply, hUV]
    have hη_pos : 0 < η := zero_lt_one.trans hη
    change η⁻¹ * ‖fb‖ ≤ ‖fv‖ ∧ ‖fv‖ ≤ η * ‖fb‖
    refine ⟨?_, ?_⟩
    · rw [inv_mul_le_iff₀ hη_pos]
      calc ‖fb‖ = ‖fv.comp V‖ := congrArg norm hfb
        _ ≤ ‖fv‖ * ‖V‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖fv‖ * η := mul_le_mul_of_nonneg_left hV_norm (norm_nonneg _)
        _ = η * ‖fv‖ := mul_comm _ _
    · calc ‖fv‖ = ‖fb.comp U‖ := congrArg norm hfv
        _ ≤ ‖fb‖ * ‖U‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖fb‖ * 1 := mul_le_mul_of_nonneg_left hU_norm (norm_nonneg _)
        _ ≤ η * ‖fb‖ := by rw [mul_one]; exact le_mul_of_one_le_left (norm_nonneg _) hη.le
  · intro k l
    change vDual k (v l) = if k = l then 1 else 0
    rw [← hvd_Ub k, ← hv_Vb l, ContinuousLinearMap.comp_apply, hUV]
    simp only [b, unitVectorBasis_coord, unitVectorBasis_apply, evalCLM_apply, single_apply,
      Pi.single_apply]

/-- For every `2 < p < ∞` and every weight `w` satisfying `(∗)`, the unit vector basis of
`RosenthalXpw p w` is strategically reproducible. -/
theorem isStrategicallyReproducible_unitVectorBasis {p : ℝ} (hp : 2 < p) [Fact (1 ≤ p)]
    {w : ℕ → ℝ} (hw : IsRosenthalWeight p w) :
    (unitVectorBasis p w).IsStrategicallyReproducible := by
  rw [UnconditionalSchauderBasis.isStrategicallyReproducible_iff]
  obtain ⟨σ, hσ⟩ := isStrategicallyReproducible_unitVectorBasis_of_pos hp hw zero_lt_one
  exact ⟨2, σ, by norm_num, fun n ↦ by simpa only [show (1 : ℝ) + 1 = 2 by norm_num] using hσ n⟩

/-- For every `2 < p < ∞` and every weight `w` satisfying `(∗)`, the unit vector basis of
`RosenthalXpw p w` has the factorization property. -/
theorem hasFactorizationProperty_unitVectorBasis {p : ℝ} (hp : 2 < p) [Fact (1 ≤ p)]
    {w : ℕ → ℝ} (hw : IsRosenthalWeight p w) :
    (unitVectorBasis p w).HasFactorizationProperty :=
  UnconditionalSchauderBasis.hasFactorizationProperty_of_isStrategicallyReproducible
    (unitVectorBasis p w)
    (isShrinking_unitVectorBasis (by linarith) w)
    (isStrategicallyReproducible_unitVectorBasis hp hw)

/-- Classical Schauder-basis form of the factorization property for `RosenthalXpw p w` (`2 < p`). -/
theorem hasFactorizationProperty_toSchauderBasis_unitVectorBasis {p : ℝ} (hp : 2 < p)
    [Fact (1 ≤ p)] {w : ℕ → ℝ} (hw : IsRosenthalWeight p w) :
    (unitVectorBasis p w).toSchauderBasis.HasFactorizationProperty :=
  (UnconditionalSchauderBasis.hasFactorizationProperty_toSchauderBasis_iff _).mpr
    (hasFactorizationProperty_unitVectorBasis hp hw)

/-- For every `2 < p < ∞` and every weight `w` satisfying `(∗)`, the biorthogonal dual basis of
`StrongDual ℝ (RosenthalXpw p w)` has the factorization property. -/
theorem hasFactorizationProperty_dualBasis {p : ℝ} (hp : 2 < p) [Fact (1 ≤ p)]
    {w : ℕ → ℝ} (hw : IsRosenthalWeight p w) :
    GeneralSchauderBasis.HasFactorizationProperty
      (((unitVectorBasis p w).toSchauderBasis.isShrinking_of_surjective_inclusionInDoubleDual
        (surjective_inclusionInDoubleDual (by linarith) w)).dualBasis) :=
  (SchauderBasis.hasFactorizationProperty_dualBasis_iff _
    (surjective_inclusionInDoubleDual (by linarith) w)).mp
    (hasFactorizationProperty_toSchauderBasis_unitVectorBasis hp hw)

end StrategicReproducibility

end RosenthalXpw

namespace RosenthalXp

/-- For every `2 < p < ∞`, the unit vector basis of `RosenthalXp p` has the factorization
property. -/
theorem hasFactorizationProperty_unitVectorBasis {p : ℝ} (hp : 2 < p) [Fact (1 ≤ p)] :
    (RosenthalXpw.unitVectorBasis p (canonicalRosenthalWeight p)).HasFactorizationProperty :=
  RosenthalXpw.hasFactorizationProperty_unitVectorBasis hp
    (isRosenthalWeight_canonicalRosenthalWeight hp)

end RosenthalXp

/-! ### Part 4: The dual Rosenthal space `X_{q,w}` (`1 < q < 2`) and its biorthogonal basis -/

/-- For `1 < q < 2` and a sequence `w : ℕ → ℝ`, the **Rosenthal space `X_{q,w}`** is defined as the
continuous dual `StrongDual ℝ (RosenthalXpw (q / (q - 1)) w)` of `X_{p,w}` for the conjugate
exponent `p = q / (q - 1) > 2`. -/
abbrev RosenthalXqw (q : ℝ) (w : ℕ → ℝ) [Fact (1 ≤ q / (q - 1))] : Type :=
  StrongDual ℝ (RosenthalXpw (q / (q - 1)) w)

namespace RosenthalXqw

/-- For `1 < q < 2`, the Hölder conjugate exponent `p = q / (q - 1)` satisfies `2 < p`. -/
theorem two_lt_conjExponent {q : ℝ} (hq₁ : 1 < q) (hq₂ : q < 2) : 2 < q / (q - 1) := by
  rw [lt_div_iff₀ (sub_pos.mpr hq₁)]
  linarith

/-- For `1 < q < 2`, the Hölder conjugate exponent `p = q / (q - 1)` satisfies `Fact (1 ≤ p)`. -/
theorem fact_one_le_conjExponent {q : ℝ} (hq₁ : 1 < q) (hq₂ : q < 2) :
    Fact (1 ≤ q / (q - 1)) :=
  ⟨by linarith [two_lt_conjExponent hq₁ hq₂]⟩

/-- The biorthogonal basis `(e_n^*)` of `RosenthalXqw q w` (`1 < q < 2`) dual to the unit vector
basis of `RosenthalXpw (q / (q - 1)) w`. -/
def dualUnitVectorBasis (q : ℝ) (hq₁ : 1 < q) (hq₂ : q < 2) [Fact (1 ≤ q / (q - 1))]
    (w : ℕ → ℝ) : SchauderBasis ℝ (RosenthalXqw q w) :=
  ((RosenthalXpw.unitVectorBasis (q / (q - 1))
      w).toSchauderBasis.isShrinking_of_surjective_inclusionInDoubleDual
    (RosenthalXpw.surjective_inclusionInDoubleDual
      (by linarith [two_lt_conjExponent hq₁ hq₂]) w)).dualBasis

@[simp, grind =]
theorem dualUnitVectorBasis_apply (q : ℝ) (hq₁ : 1 < q) (hq₂ : q < 2)
    [Fact (1 ≤ q / (q - 1))] (w : ℕ → ℝ) (n : ℕ) :
    dualUnitVectorBasis q hq₁ hq₂ w n = RosenthalXpw.evalCLM (q / (q - 1)) w n := by
  simp [dualUnitVectorBasis]

/-- For `1 < q < 2` and every weight `w` satisfying Rosenthal's `(∗)` condition with respect to
`p = q / (q - 1)`, the biorthogonal basis of `RosenthalXqw q w` has the factorization property. -/
theorem hasFactorizationProperty_dualUnitVectorBasis {q : ℝ} (hq₁ : 1 < q) (hq₂ : q < 2)
    [Fact (1 ≤ q / (q - 1))] {w : ℕ → ℝ} (hw : IsRosenthalWeight (q / (q - 1)) w) :
    (dualUnitVectorBasis q hq₁ hq₂ w).HasFactorizationProperty :=
  RosenthalXpw.hasFactorizationProperty_dualBasis (two_lt_conjExponent hq₁ hq₂) hw

end RosenthalXqw

/-! ### Part 5: Rosenthal's isomorphism theorem (`X_{p,w} ≃L[ℝ] X_{p,w'}`) -/

namespace RosenthalXpw

section IsomorphismTheorem

private def equivRangeProdKer {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (P : X →L[ℝ] X) (hP : ∀ x, P (P x) = P x) :
    X ≃L[ℝ] LinearMap.range P.toLinearMap × LinearMap.ker P.toLinearMap :=
  let R := LinearMap.range P.toLinearMap
  let K := LinearMap.ker P.toLinearMap
  let toR : X →L[ℝ] R := P.codRestrict R fun x ↦ ⟨x, rfl⟩
  let toK : X →L[ℝ] K := (ContinuousLinearMap.id ℝ X - P).codRestrict K fun x ↦ by
    change P (x - P x) = 0
    rw [map_sub, hP x, sub_self]
  let inv : R × K →L[ℝ] X :=
    R.subtypeL.comp (ContinuousLinearMap.fst ℝ R K) +
      K.subtypeL.comp (ContinuousLinearMap.snd ℝ R K)
  ContinuousLinearEquiv.equivOfInverse (toR.prod toK) inv
    (fun x ↦ by
      change P x + (x - P x) = x
      abel)
    (fun rk ↦ by
      apply Prod.ext
      · apply Subtype.ext
        obtain ⟨x, hx⟩ := rk.1.2
        have hPr : P rk.1.1 = rk.1.1 := by rw [← hx]; exact hP x
        have hPk : P rk.2.1 = 0 := rk.2.2
        change P (rk.1.1 + rk.2.1) = rk.1.1
        rw [map_add, hPr, hPk, add_zero]
      · apply Subtype.ext
        obtain ⟨x, hx⟩ := rk.1.2
        have hPr : P rk.1.1 = rk.1.1 := by rw [← hx]; exact hP x
        have hPk : P rk.2.1 = 0 := rk.2.2
        change (rk.1.1 + rk.2.1) - P (rk.1.1 + rk.2.1) = rk.2.1
        rw [map_add, hPr, hPk, add_zero, add_sub_cancel_left])

private def coordRes {p : ℝ} [Fact (1 ≤ p)] {u : ℕ → ℝ} {φ : ℕ → ℕ} (hφ : Injective φ) :
    RosenthalXpw p u →L[ℝ] RosenthalXpw p (u ∘ φ) :=
  have hp_pos : 0 < (ENNReal.ofReal p).toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ ENNReal.ofReal p)).ne'
      ENNReal.ofReal_ne_top
  have h1 : ∀ (x : RosenthalXpw p u) (A : Finset ℕ),
      ∑ k ∈ A, ‖x (φ k)‖ ^ (ENNReal.ofReal p).toReal ≤
        ‖x.toLp‖ ^ (ENNReal.ofReal p).toReal := fun x A ↦ by
    have himg : ∑ k ∈ A, ‖x (φ k)‖ ^ (ENNReal.ofReal p).toReal =
        ∑ n ∈ A.image φ, ‖(x.toLp : ℕ → ℝ) n‖ ^ (ENNReal.ofReal p).toReal :=
      (Finset.sum_image (f := fun n ↦ ‖(x.toLp : ℕ → ℝ) n‖ ^ (ENNReal.ofReal p).toReal)
        fun _ _ _ _ h ↦ hφ h).symm
    exact himg.le.trans (lp.sum_rpow_le_norm_rpow hp_pos x.toLp (A.image φ))
  have h2 : ∀ (x : RosenthalXpw p u) (A : Finset ℕ),
      ∑ k ∈ A, ‖x (φ k) * u (φ k)‖ ^ (2 : ℝ≥0∞).toReal ≤
        ‖x.toWeightedL2‖ ^ (2 : ℝ≥0∞).toReal := fun x A ↦ by
    have himg : ∑ k ∈ A, ‖x (φ k) * u (φ k)‖ ^ (2 : ℝ≥0∞).toReal =
        ∑ n ∈ A.image φ, ‖(x.toWeightedL2 : ℕ → ℝ) n‖ ^ (2 : ℝ≥0∞).toReal :=
      (Finset.sum_image (f := fun n ↦ ‖(x.toWeightedL2 : ℕ → ℝ) n‖ ^ (2 : ℝ≥0∞).toReal)
        fun _ _ _ _ h ↦ hφ h).symm
    exact himg.le.trans (lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) x.toWeightedL2 (A.image φ))
  LinearMap.mkContinuous
    { toFun x := ⟨fun k ↦ x (φ k),
        memℓp_gen (summable_of_sum_le (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (h1 x)),
        memℓp_gen (summable_of_sum_le (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (h2 x))⟩
      map_add' _ _ := by ext k; rfl
      map_smul' _ _ := by ext k; rfl }
    1
    (fun x ↦ by
      rw [one_mul, norm_le_iff]
      exact ⟨(lp.norm_le_of_forall_sum_le hp_pos (norm_nonneg _) (h1 x)).trans x.norm_toLp_le,
        (lp.norm_le_of_forall_sum_le (p := 2) (by norm_num) (norm_nonneg _) (h2 x)).trans
          x.norm_toWeightedL2_le⟩)

private def coordExtFun (φ : ℕ → ℕ) (y : ℕ → ℝ) (n : ℕ) : ℝ := by
  classical
  exact if h : ∃ k, φ k = n then y h.choose else 0

private theorem coordExtFun_apply {φ : ℕ → ℕ} (hφ : Injective φ) (y : ℕ → ℝ) (k : ℕ) :
    coordExtFun φ y (φ k) = y k := by
  classical
  have hex : ∃ j, φ j = φ k := ⟨k, rfl⟩
  simp only [coordExtFun, hex, ↓reduceDIte, hφ hex.choose_spec]

private theorem coordExtFun_of_not_mem {φ : ℕ → ℕ} (y : ℕ → ℝ) {n : ℕ} (hn : ¬ ∃ k, φ k = n) :
    coordExtFun φ y n = 0 := by
  classical
  simp [coordExtFun, hn]

private theorem finset_sum_coordExt_le {φ : ℕ → ℕ} {g : ℕ → ℝ} (hg0 : ∀ n, 0 ≤ g n)
    (hg_out : ∀ n, (¬ ∃ k, φ k = n) → g n = 0) (s : Finset ℕ) :
    ∃ A : Finset ℕ, ∑ n ∈ s, g n ≤ ∑ n ∈ A.image φ, g n := by
  classical
  let A : Finset ℕ := (s.subtype fun n ↦ ∃ k, φ k = n).image fun x ↦ x.2.choose
  refine ⟨A, ?_⟩
  have h1 : ∑ n ∈ s, g n = ∑ n ∈ s ∩ A.image φ, g n := by
    refine (Finset.sum_subset Finset.inter_subset_left fun n hns hnot ↦ ?_).symm
    by_cases hex : ∃ k, φ k = n
    · exfalso; apply hnot
      refine Finset.mem_inter.mpr ⟨hns, Finset.mem_image.mpr ⟨hex.choose, ?_, hex.choose_spec⟩⟩
      exact Finset.mem_image.mpr ⟨⟨n, hex⟩, Finset.mem_subtype.mpr hns, rfl⟩
    · exact hg_out n hex
  rw [h1]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun n _ _ ↦ hg0 n

private def coordExt {p : ℝ} [Fact (1 ≤ p)] {u : ℕ → ℝ} {φ : ℕ → ℕ} (hφ : Injective φ) :
    RosenthalXpw p (u ∘ φ) →L[ℝ] RosenthalXpw p u :=
  have hp_pos : 0 < (ENNReal.ofReal p).toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ ENNReal.ofReal p)).ne'
      ENNReal.ofReal_ne_top
  have h2_pos : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have h1 : ∀ (y : RosenthalXpw p (u ∘ φ)) (s : Finset ℕ),
      ∑ n ∈ s, ‖coordExtFun φ y n‖ ^ (ENNReal.ofReal p).toReal ≤
        ‖y.toLp‖ ^ (ENNReal.ofReal p).toReal := fun y s ↦ by
    obtain ⟨A, hA⟩ := finset_sum_coordExt_le (φ := φ)
      (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      (fun n hn ↦ by
        change ‖coordExtFun φ y n‖ ^ (ENNReal.ofReal p).toReal = 0
        rw [coordExtFun_of_not_mem y hn, norm_zero, Real.zero_rpow hp_pos.ne']) s
    refine hA.trans ?_
    rw [Finset.sum_image fun _ _ _ _ h ↦ hφ h]
    have heq : ∑ k ∈ A, ‖coordExtFun φ y (φ k)‖ ^ (ENNReal.ofReal p).toReal =
        ∑ k ∈ A, ‖(y.toLp : ℕ → ℝ) k‖ ^ (ENNReal.ofReal p).toReal :=
      Finset.sum_congr rfl fun k _ ↦ by rw [coordExtFun_apply hφ]; rfl
    rw [heq]
    exact lp.sum_rpow_le_norm_rpow hp_pos y.toLp A
  have h2 : ∀ (y : RosenthalXpw p (u ∘ φ)) (s : Finset ℕ),
      ∑ n ∈ s, ‖coordExtFun φ y n * u n‖ ^ (2 : ℝ≥0∞).toReal ≤
        ‖y.toWeightedL2‖ ^ (2 : ℝ≥0∞).toReal := fun y s ↦ by
    obtain ⟨A, hA⟩ := finset_sum_coordExt_le (φ := φ)
      (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      (fun n hn ↦ by
        change ‖coordExtFun φ y n * u n‖ ^ (2 : ℝ≥0∞).toReal = 0
        rw [coordExtFun_of_not_mem y hn, zero_mul, norm_zero, Real.zero_rpow h2_pos.ne']) s
    refine hA.trans ?_
    rw [Finset.sum_image fun _ _ _ _ h ↦ hφ h]
    have heq : ∑ k ∈ A, ‖coordExtFun φ y (φ k) * u (φ k)‖ ^ (2 : ℝ≥0∞).toReal =
        ∑ k ∈ A, ‖(y.toWeightedL2 : ℕ → ℝ) k‖ ^ (2 : ℝ≥0∞).toReal :=
      Finset.sum_congr rfl fun k _ ↦ by rw [coordExtFun_apply hφ]; rfl
    rw [heq]
    exact lp.sum_rpow_le_norm_rpow h2_pos y.toWeightedL2 A
  LinearMap.mkContinuous
    { toFun y := ⟨coordExtFun φ y,
        memℓp_gen (summable_of_sum_le (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (h1 y)),
        memℓp_gen (summable_of_sum_le (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (h2 y))⟩
      map_add' x y := by
        classical
        ext n; change coordExtFun φ (x + y) n = coordExtFun φ x n + coordExtFun φ y n
        simp only [coordExtFun]; split_ifs with h <;> simp
      map_smul' c x := by
        classical
        ext n; change coordExtFun φ (c • x) n = c * coordExtFun φ x n
        simp only [coordExtFun]; split_ifs with h <;> simp }
    1
    (fun y ↦ by
      rw [one_mul, norm_le_iff]
      exact ⟨(lp.norm_le_of_forall_sum_le hp_pos (norm_nonneg _) (h1 y)).trans y.norm_toLp_le,
        (lp.norm_le_of_forall_sum_le h2_pos (norm_nonneg _) (h2 y)).trans
          y.norm_toWeightedL2_le⟩)

private theorem coordRes_coordExt {p : ℝ} [Fact (1 ≤ p)] {u : ℕ → ℝ} {φ : ℕ → ℕ}
    (hφ : Injective φ) (y : RosenthalXpw p (u ∘ φ)) :
    coordRes hφ (coordExt hφ y) = y := by
  ext k
  exact coordExtFun_apply hφ y k

private def coordSplitKer (p : ℝ) [Fact (1 ≤ p)] (u : ℕ → ℝ) {φ : ℕ → ℕ} (hφ : Injective φ) :
    Submodule ℝ (RosenthalXpw p u) :=
  LinearMap.ker ((coordExt (p := p) (u := u) hφ).comp (coordRes hφ)).toLinearMap

private instance (p : ℝ) [Fact (1 ≤ p)] (u : ℕ → ℝ) {φ : ℕ → ℕ} (hφ : Injective φ) :
    CompleteSpace (coordSplitKer p u hφ) :=
  (isClosed_singleton.preimage ((coordExt hφ).comp (coordRes hφ)).continuous).completeSpace_coe

private def coordSplitEquiv {p : ℝ} [Fact (1 ≤ p)] {u : ℕ → ℝ} {φ : ℕ → ℕ} (hφ : Injective φ) :
    RosenthalXpw p u ≃L[ℝ] RosenthalXpw p (u ∘ φ) × coordSplitKer p u hφ :=
  let P : RosenthalXpw p u →L[ℝ] RosenthalXpw p u := (coordExt hφ).comp (coordRes hφ)
  have hP : ∀ x, P (P x) = P x := fun x ↦ by
    change coordExt hφ (coordRes hφ (coordExt hφ (coordRes hφ x))) = _
    rw [coordRes_coordExt]
    rfl
  let R := LinearMap.range P.toLinearMap
  let eRange : RosenthalXpw p (u ∘ φ) ≃L[ℝ] R :=
    ContinuousLinearEquiv.equivOfInverse
      ((coordExt hφ).codRestrict R fun y ↦ ⟨coordExt hφ y, by
        change coordExt hφ (coordRes hφ (coordExt hφ y)) = coordExt hφ y
        rw [coordRes_coordExt]⟩)
      ((coordRes hφ).comp R.subtypeL)
      (fun y ↦ by
        ext k
        change coordRes hφ (coordExt hφ y) k = y k
        rw [coordRes_coordExt])
      (fun z ↦ by
        apply Subtype.ext
        obtain ⟨x, hx⟩ := z.2
        have hPz : P z.1 = z.1 := by rw [← hx]; exact hP x
        exact hPz)
  (equivRangeProdKer P hP).trans
    (ContinuousLinearEquiv.prodCongr eRange.symm
      (ContinuousLinearEquiv.refl ℝ (coordSplitKer p u hφ)))

private def partitionEquiv {p : ℝ} [Fact (1 ≤ p)] {u : ℕ → ℝ} {e₀ e₁ : ℕ → ℕ}
    (he₀ : Injective e₀) (he₁ : Injective e₁) (hdisj : ∀ a b, e₀ a ≠ e₁ b)
    (hcov : ∀ n, (∃ a, e₀ a = n) ∨ (∃ b, e₁ b = n)) :
    RosenthalXpw p u ≃L[ℝ] RosenthalXpw p (u ∘ e₀) × RosenthalXpw p (u ∘ e₁) :=
  ContinuousLinearEquiv.equivOfInverse
    ((coordRes he₀).prod (coordRes he₁))
    ((coordExt he₀).comp (ContinuousLinearMap.fst ℝ _ _) +
      (coordExt he₁).comp (ContinuousLinearMap.snd ℝ _ _))
    (fun x ↦ by
      ext n
      change coordExtFun e₀ (coordRes he₀ x) n + coordExtFun e₁ (coordRes he₁ x) n = x n
      rcases hcov n with ⟨a, rfl⟩ | ⟨b, rfl⟩
      · rw [coordExtFun_apply he₀,
          coordExtFun_of_not_mem _ (fun ⟨b, hb⟩ ↦ hdisj a b hb.symm), add_zero]
        rfl
      · rw [coordExtFun_apply he₁,
          coordExtFun_of_not_mem _ (fun ⟨a, ha⟩ ↦ hdisj a b ha), zero_add]
        rfl)
    (fun y ↦ by
      apply Prod.ext
      · ext k
        change coordExtFun e₀ y.1 (e₀ k) + coordExtFun e₁ y.2 (e₀ k) = y.1 k
        rw [coordExtFun_apply he₀,
          coordExtFun_of_not_mem y.2 (fun ⟨b, hb⟩ ↦ hdisj k b hb.symm), add_zero]
      · ext k
        change coordExtFun e₀ y.1 (e₁ k) + coordExtFun e₁ y.2 (e₁ k) = y.2 k
        rw [coordExtFun_apply he₁,
          coordExtFun_of_not_mem y.1 (fun ⟨a, ha⟩ ↦ hdisj a k ha), zero_add])

private def univWeight (m : ℕ) : ℝ :=
  (2 : ℝ) ^ (-((m.unpair.2 : ℝ) + 1))

private theorem univWeight_pos (m : ℕ) : 0 < univWeight m :=
  Real.rpow_pos_of_pos two_pos _

private def repWeight (w : ℕ → ℝ) (m : ℕ) : ℝ :=
  w m.unpair.2

private def univSplitEquiv (p : ℝ) [Fact (1 ≤ p)] :
    RosenthalXpw p univWeight ≃L[ℝ]
      RosenthalXpw p univWeight × RosenthalXpw p univWeight := by
  let e₀ : ℕ → ℕ := fun m ↦ Nat.pair (2 * m.unpair.1) m.unpair.2
  let e₁ : ℕ → ℕ := fun m ↦ Nat.pair (2 * m.unpair.1 + 1) m.unpair.2
  have he₀ : Injective e₀ := fun a b h ↦ by
    have h' := congrArg Nat.unpair h
    simp only [e₀, Nat.unpair_pair, Prod.mk.injEq] at h'
    have h1 : a.unpair.1 = b.unpair.1 := by omega
    rw [← Nat.pair_unpair a, ← Nat.pair_unpair b, h1, h'.2]
  have he₁ : Injective e₁ := fun a b h ↦ by
    have h' := congrArg Nat.unpair h
    simp only [e₁, Nat.unpair_pair, Prod.mk.injEq] at h'
    have h1 : a.unpair.1 = b.unpair.1 := by omega
    rw [← Nat.pair_unpair a, ← Nat.pair_unpair b, h1, h'.2]
  have hdisj : ∀ a b, e₀ a ≠ e₁ b := fun a b h ↦ by
    have h' := congrArg (fun x ↦ (Nat.unpair x).1) h
    simp only [e₀, e₁, Nat.unpair_pair] at h'
    omega
  have hcov : ∀ n, (∃ a, e₀ a = n) ∨ (∃ b, e₁ b = n) := fun n ↦ by
    rcases Nat.even_or_odd' n.unpair.1 with ⟨k, hk | hk⟩
    · left
      refine ⟨Nat.pair k n.unpair.2, ?_⟩
      simp only [e₀, Nat.unpair_pair, ← hk]
      exact Nat.pair_unpair n
    · right
      refine ⟨Nat.pair k n.unpair.2, ?_⟩
      simp only [e₁, Nat.unpair_pair, ← hk]
      exact Nat.pair_unpair n
  have hu₀ : ∀ n, (univWeight ∘ e₀) n = univWeight n := fun n ↦ by
    simp [univWeight, e₀, Nat.unpair_pair]
  have hu₁ : ∀ n, (univWeight ∘ e₁) n = univWeight n := fun n ↦ by
    simp [univWeight, e₁, Nat.unpair_pair]
  exact (partitionEquiv he₀ he₁ hdisj hcov).trans
    (ContinuousLinearEquiv.prodCongr
      (equivOfWeightBounds p (u := univWeight ∘ e₀) (v := univWeight) zero_lt_one zero_le_one
        (fun n ↦ by rw [one_mul, hu₀ n]) (fun n ↦ by rw [one_mul, hu₀ n]))
      (equivOfWeightBounds p (u := univWeight ∘ e₁) (v := univWeight) zero_lt_one zero_le_one
        (fun n ↦ by rw [one_mul, hu₁ n]) (fun n ↦ by rw [one_mul, hu₁ n])))

private def repSplitEquiv (p : ℝ) [Fact (1 ≤ p)] (w : ℕ → ℝ) :
    RosenthalXpw p (repWeight w) ≃L[ℝ]
      RosenthalXpw p w × RosenthalXpw p (repWeight w) := by
  let e₀ : ℕ → ℕ := fun n ↦ Nat.pair 0 n
  let e₁ : ℕ → ℕ := fun m ↦ Nat.pair (m.unpair.1 + 1) m.unpair.2
  have he₀ : Injective e₀ := fun a b h ↦ by
    have h' := congrArg (fun x ↦ (Nat.unpair x).2) h
    simpa only [e₀, Nat.unpair_pair] using h'
  have he₁ : Injective e₁ := fun a b h ↦ by
    have h' := congrArg Nat.unpair h
    simp only [e₁, Nat.unpair_pair, Prod.mk.injEq] at h'
    have h1 : a.unpair.1 = b.unpair.1 := by omega
    rw [← Nat.pair_unpair a, ← Nat.pair_unpair b, h1, h'.2]
  have hdisj : ∀ a b, e₀ a ≠ e₁ b := fun a b h ↦ by
    have h' := congrArg (fun x ↦ (Nat.unpair x).1) h
    simp only [e₀, e₁, Nat.unpair_pair] at h'
    omega
  have hcov : ∀ n, (∃ a, e₀ a = n) ∨ (∃ b, e₁ b = n) := fun n ↦ by
    rcases Nat.eq_zero_or_pos n.unpair.1 with h0 | hpos
    · left
      refine ⟨n.unpair.2, ?_⟩
      simpa only [e₀, ← h0] using Nat.pair_unpair n
    · right
      refine ⟨Nat.pair (n.unpair.1 - 1) n.unpair.2, ?_⟩
      simp only [e₁, Nat.unpair_pair, Nat.sub_add_cancel hpos, Nat.pair_unpair]
  have hu₀ : ∀ n, (repWeight w ∘ e₀) n = w n := fun n ↦ by
    simp [repWeight, e₀, Nat.unpair_pair]
  have hu₁ : ∀ m, (repWeight w ∘ e₁) m = repWeight w m := fun m ↦ by
    simp [repWeight, e₁, Nat.unpair_pair]
  exact (partitionEquiv he₀ he₁ hdisj hcov).trans
    (ContinuousLinearEquiv.prodCongr
      (equivOfWeightBounds p (u := repWeight w ∘ e₀) (v := w) zero_lt_one zero_le_one
        (fun n ↦ by rw [one_mul, hu₀ n]) (fun n ↦ by rw [one_mul, hu₀ n]))
      (equivOfWeightBounds p (u := repWeight w ∘ e₁) (v := repWeight w) zero_lt_one zero_le_one
        (fun m ↦ by rw [one_mul, hu₁ m]) (fun m ↦ by rw [one_mul, hu₁ m])))

private def univBlockInterval (p : ℝ) (hp : 2 < p) (w : ℕ → ℝ) (hw : IsRosenthalWeight p w) :
    ℕ → ℕ × ℕ
  | 0 => nextBlock p hp w hw (univWeight 0) (univWeight_pos 0) 2 one_lt_two 0
  | j + 1 =>
    let prev := univBlockInterval p hp w hw j
    nextBlock p hp w hw (univWeight (j + 1)) (univWeight_pos (j + 1)) 2 one_lt_two prev.2

private theorem exists_univ_block_complement {p : ℝ} [Fact (1 ≤ p)] (hp : 2 < p)
    {w : ℕ → ℝ} (hw : IsRosenthalWeight p w) :
    ∃ (B : Type) (_ : NormedAddCommGroup B) (_ : NormedSpace ℝ B),
      Nonempty (RosenthalXpw p w ≃L[ℝ] RosenthalXpw p univWeight × B) := by
  let iv := univBlockInterval p hp w hw
  have hspec : ∀ j, (iv j).1 < (iv j).2 ∧
      univWeight j ≤ (∑ n ∈ Finset.Ico (iv j).1 (iv j).2, (w n) ^ (2 * p / (p - 2))) ^
        ((p - 2) / (2 * p)) ∧
      (∑ n ∈ Finset.Ico (iv j).1 (iv j).2, (w n) ^ (2 * p / (p - 2))) ^
        ((p - 2) / (2 * p)) ≤ 2 * univWeight j := fun j ↦ by
    cases j with
    | zero => exact (nextBlock_spec hp hw (univWeight_pos 0) one_lt_two 0).2
    | succ k => exact (nextBlock_spec hp hw (univWeight_pos (k + 1)) one_lt_two (iv k).2).2
  have hstep : ∀ j, (iv j).2 ≤ (iv (j + 1)).1 := fun j ↦
    (nextBlock_spec hp hw (univWeight_pos (j + 1)) one_lt_two (iv j).2).1
  have hord : ∀ i j, i < j → (iv i).2 ≤ (iv j).1 := by
    intro i j hij
    induction hij with
    | refl => exact hstep i
    | @step m _ ih => exact ih.trans ((le_of_lt (hspec m).1).trans (hstep m))
  let E : ℕ → Finset ℕ := fun j ↦ Finset.Ico (iv j).1 (iv j).2
  have hne : ∀ j, (E j).Nonempty := fun j ↦ Finset.nonempty_Ico.mpr (hspec j).1
  have hdisj : Pairwise (Disjoint on E) := fun i j hij ↦
    Finset.disjoint_left.mpr fun n hni hnj ↦ by
      rcases Finset.mem_Ico.mp hni with ⟨hni1, hni2⟩
      rcases Finset.mem_Ico.mp hnj with ⟨hnj1, hnj2⟩
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have := hord i j hlt; omega
      · have := hord j i hgt; omega
  let P := blockProj p hp w hw.pos E hdisj hne
  have hP : ∀ x, P (P x) = P x := fun x ↦
    DFunLike.congr_fun (blockProj_comp_self p hp w hw.pos E hdisj hne) x
  let eSplit := equivRangeProdKer P hP
  let eRange : LinearMap.range P.toLinearMap ≃L[ℝ] blockSubspace p w E :=
    (LinearIsometryEquiv.ofEq _ _
      (range_blockProj_eq_blockSubspace p hp w hw.pos E hdisj hne)).toContinuousLinearEquiv
  let eIso := (blockIso p hp w hw.pos E hdisj hne).toContinuousLinearEquiv
  let eW : RosenthalXpw p univWeight ≃L[ℝ] RosenthalXpw p (blockWeight p w E) :=
    equivOfWeightBounds p zero_lt_one zero_le_two
      (fun j ↦ by
        rw [one_mul, abs_of_pos (univWeight_pos j), abs_of_pos (blockWeight_pos hw.pos (hne j))]
        exact (hspec j).2.1)
      (fun j ↦ by
        rw [abs_of_pos (blockWeight_pos hw.pos (hne j)), abs_of_pos (univWeight_pos j)]
        exact (hspec j).2.2)
  refine ⟨LinearMap.ker P.toLinearMap, inferInstance, inferInstance,
    ⟨eSplit.trans (ContinuousLinearEquiv.prodCongr
      ((eRange.trans eIso.symm).trans eW.symm)
      (ContinuousLinearEquiv.refl ℝ (LinearMap.ker P.toLinearMap)))⟩⟩

private theorem exists_dyadic_level_bounds {p : ℝ} {w : ℕ → ℝ} (hw : IsRosenthalWeight p w) :
    ∃ (c₁ : ℝ) (ψ : ℕ → ℕ), 0 < c₁ ∧ Injective ψ ∧
      ∀ n, c₁ * w n ≤ univWeight (ψ n) ∧ univWeight (ψ n) ≤ w n := by
  classical
  obtain ⟨M, hM1, hM⟩ := hw.exists_forall_le
  have hdyadic_zero : Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ (-((k : ℝ) + 1))) atTop (𝓝 0) := by
    have hnat : Tendsto (fun k : ℕ ↦ (k : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have hbase : Tendsto (fun t : ℝ ↦ (2 : ℝ) ^ (-t)) atTop (𝓝 0) := by
      have hexp : (fun t : ℝ ↦ (2 : ℝ) ^ (-t)) =
          fun t ↦ Real.exp (Real.log (2⁻¹) * t) := by
        ext t
        rw [Real.rpow_neg zero_le_two, ← Real.inv_rpow zero_le_two,
          Real.rpow_def_of_pos (by positivity)]
      rw [hexp]
      have hlog : Real.log ((2 : ℝ)⁻¹) < 0 := Real.log_neg (by positivity) (by norm_num)
      exact Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg hlog tendsto_id)
    exact hbase.comp hnat
  have hex_k : ∀ n, ∃ k : ℕ, (2 : ℝ) ^ (-((k : ℝ) + 1)) ≤ w n := fun n ↦
    (hdyadic_zero.eventually (ge_mem_nhds (hw.pos n))).exists
  let lvl : ℕ → ℕ := fun n ↦ if w n ≤ (2 : ℝ)⁻¹ then Nat.find (hex_k n) else 0
  let ψ : ℕ → ℕ := fun n ↦ Nat.pair n (lvl n)
  have hψ_inj : Injective ψ := fun a b h ↦ by
    have h' := congrArg (fun x ↦ (Nat.unpair x).1) h
    simpa only [ψ, Nat.unpair_pair] using h'
  have huniv_ψ : ∀ n, univWeight (ψ n) = (2 : ℝ) ^ (-((lvl n : ℝ) + 1)) := fun n ↦ by
    simp [univWeight, ψ, Nat.unpair_pair]
  let c₁ : ℝ := (2 * M)⁻¹
  have hc₁ : 0 < c₁ := by positivity
  refine ⟨c₁, ψ, hc₁, hψ_inj, fun n ↦ ?_⟩
  rw [huniv_ψ n]
  by_cases hle : w n ≤ (2 : ℝ)⁻¹
  · have hlvl : lvl n = Nat.find (hex_k n) := by simp [lvl, hle]
    rw [hlvl]
    have hupp : (2 : ℝ) ^ (-((Nat.find (hex_k n) : ℝ) + 1)) ≤ w n := Nat.find_spec (hex_k n)
    refine ⟨?_, hupp⟩
    rcases Nat.eq_zero_or_pos (Nat.find (hex_k n)) with h0 | hpos
    · rw [h0, Nat.cast_zero, zero_add, Real.rpow_neg_one]
      have hc₁_le : c₁ ≤ (2 : ℝ)⁻¹ := by
        simp only [c₁, mul_inv]
        have hM_inv : M⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hM1
        nlinarith
      calc c₁ * w n ≤ (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ :=
            mul_le_mul hc₁_le hle (hw.nonneg n) (by positivity)
        _ ≤ (2 : ℝ)⁻¹ := by norm_num
    · let k' := Nat.find (hex_k n) - 1
      have hk'_lt : k' < Nat.find (hex_k n) := by omega
      have hk'_succ : Nat.find (hex_k n) = k' + 1 := by omega
      have hgt : w n < (2 : ℝ) ^ (-((k' : ℝ) + 1)) := not_le.mp (Nat.find_min (hex_k n) hk'_lt)
      have hpow_step : (2 : ℝ) ^ (-((Nat.find (hex_k n) : ℝ) + 1)) =
          (2 : ℝ)⁻¹ * (2 : ℝ) ^ (-((k' : ℝ) + 1)) := by
        rw [hk'_succ, Nat.cast_add, Nat.cast_one,
          show -((k' : ℝ) + 1 + 1) = (-1 : ℝ) + -((k' : ℝ) + 1) by ring,
          Real.rpow_add two_pos, Real.rpow_neg_one]
      have hc₁_le : c₁ ≤ (2 : ℝ)⁻¹ := by
        simp only [c₁, mul_inv]
        have hM_inv : M⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hM1
        nlinarith
      rw [hpow_step]
      exact mul_le_mul hc₁_le hgt.le (hw.nonneg n) (by positivity)
  · have hgt : (2 : ℝ)⁻¹ < w n := not_le.mp hle
    have hlvl : lvl n = 0 := by simp [lvl, hle]
    rw [hlvl, Nat.cast_zero, zero_add, Real.rpow_neg_one]
    refine ⟨?_, hgt.le⟩
    calc c₁ * w n ≤ (2 * M)⁻¹ * M := mul_le_mul_of_nonneg_left (hM n) hc₁.le
      _ = (2 : ℝ)⁻¹ := by
          have hM0 : M ≠ 0 := by linarith
          field_simp

private theorem exists_rep_coord_complement {p : ℝ} [Fact (1 ≤ p)]
    {w : ℕ → ℝ} (hw : IsRosenthalWeight p w) :
    ∃ (C : Type) (_ : NormedAddCommGroup C) (_ : NormedSpace ℝ C),
      Nonempty (RosenthalXpw p univWeight ≃L[ℝ] RosenthalXpw p (repWeight w) × C) := by
  obtain ⟨c₁, ψ, hc₁, hψ_inj, hψ_bounds⟩ := exists_dyadic_level_bounds hw
  let Ψ : ℕ → ℕ := fun t ↦
    Nat.pair (Nat.pair t.unpair.1 (ψ t.unpair.2).unpair.1) (ψ t.unpair.2).unpair.2
  have hΨ_inj : Injective Ψ := fun a b h ↦ by
    have h1 := congrArg Nat.unpair h
    simp only [Ψ, Nat.unpair_pair, Prod.mk.injEq] at h1
    have h2 := congrArg Nat.unpair h1.1
    simp only [Nat.unpair_pair, Prod.mk.injEq] at h2
    have hψ_eq : ψ a.unpair.2 = ψ b.unpair.2 := by
      rw [← Nat.pair_unpair (ψ a.unpair.2), ← Nat.pair_unpair (ψ b.unpair.2), h2.2, h1.2]
    have ha2 : a.unpair.2 = b.unpair.2 := hψ_inj hψ_eq
    rw [← Nat.pair_unpair a, ← Nat.pair_unpair b, h2.1, ha2]
  have huΨ : ∀ t, (univWeight ∘ Ψ) t = univWeight (ψ t.unpair.2) := fun t ↦ by
    simp [univWeight, Ψ, Nat.unpair_pair]
  let eSplit := coordSplitEquiv (p := p) (u := univWeight) hΨ_inj
  let eW : RosenthalXpw p (repWeight w) ≃L[ℝ] RosenthalXpw p (univWeight ∘ Ψ) :=
    equivOfWeightBounds p (u := repWeight w) (v := univWeight ∘ Ψ) hc₁ zero_le_one
      (fun t ↦ by
        change c₁ * |w t.unpair.2| ≤ |(univWeight ∘ Ψ) t|
        rw [huΨ t, abs_of_pos (hw.pos t.unpair.2), abs_of_pos (univWeight_pos _)]
        exact (hψ_bounds t.unpair.2).1)
      (fun t ↦ by
        change |(univWeight ∘ Ψ) t| ≤ 1 * |w t.unpair.2|
        rw [one_mul, huΨ t, abs_of_pos (univWeight_pos _), abs_of_pos (hw.pos t.unpair.2)]
        exact (hψ_bounds t.unpair.2).2)
  exact ⟨coordSplitKer p univWeight hΨ_inj, inferInstance, inferInstance,
    ⟨eSplit.trans (ContinuousLinearEquiv.prodCongr eW.symm
      (ContinuousLinearEquiv.refl ℝ (coordSplitKer p univWeight hΨ_inj)))⟩⟩

private def equivUnivWeight {p : ℝ} [Fact (1 ≤ p)] (hp : 2 < p)
    {w : ℕ → ℝ} (hw : IsRosenthalWeight p w) :
    RosenthalXpw p w ≃L[ℝ] RosenthalXpw p univWeight := by
  let hb := exists_univ_block_complement hp hw
  let B := hb.choose
  let _ : NormedAddCommGroup B := hb.choose_spec.choose
  let _ : NormedSpace ℝ B := hb.choose_spec.choose_spec.choose
  let eXB : RosenthalXpw p w ≃L[ℝ] RosenthalXpw p univWeight × B :=
    Classical.choice hb.choose_spec.choose_spec.choose_spec
  let hc := exists_rep_coord_complement (p := p) hw
  let C := hc.choose
  let _ : NormedAddCommGroup C := hc.choose_spec.choose
  let _ : NormedSpace ℝ C := hc.choose_spec.choose_spec.choose
  let eZC : RosenthalXpw p univWeight ≃L[ℝ] RosenthalXpw p (repWeight w) × C :=
    Classical.choice hc.choose_spec.choose_spec.choose_spec
  let Z := RosenthalXpw p univWeight
  let X := RosenthalXpw p w
  -- Step 1: `X ≃L Z × B ≃L (Z × Z) × B ≃L Z × (Z × B) ≃L Z × X ≃L X × Z`.
  let eX1 := eXB.trans (ContinuousLinearEquiv.prodCongr (univSplitEquiv p)
    (ContinuousLinearEquiv.refl ℝ B))
  let eX2 := eX1.trans (ContinuousLinearEquiv.prodAssoc ℝ Z Z B)
  let eX3 := eX2.trans (ContinuousLinearEquiv.prodCongr (ContinuousLinearEquiv.refl ℝ Z) eXB.symm)
  let eX_XZ : X ≃L[ℝ] X × Z := eX3.trans (ContinuousLinearEquiv.prodComm ℝ Z X)
  -- Step 2: `Z ≃L ΣX × C ≃L (X × ΣX) × C ≃L X × (ΣX × C) ≃L X × Z`.
  let eZ1 := eZC.trans (ContinuousLinearEquiv.prodCongr (repSplitEquiv p w)
    (ContinuousLinearEquiv.refl ℝ C))
  let eZ2 := eZ1.trans (ContinuousLinearEquiv.prodAssoc ℝ X (RosenthalXpw p (repWeight w)) C)
  let eZ_XZ : Z ≃L[ℝ] X × Z := eZ2.trans (ContinuousLinearEquiv.prodCongr
    (ContinuousLinearEquiv.refl ℝ X) eZC.symm)
  exact eX_XZ.trans eZ_XZ.symm

/-- **Rosenthal's Isomorphism Theorem** (*Israel J. Math.* 8 (1970), Theorem 13).
For `2 < p < ∞` and any two sequences `w, w'` satisfying Rosenthal's `(∗)` weight condition,
`RosenthalXpw p w` is topologically linearly isomorphic to `RosenthalXpw p w'`. -/
def equivOfRosenthalWeight {p : ℝ} (hp : 2 < p) [Fact (1 ≤ p)]
    {w w' : ℕ → ℝ} (hw : IsRosenthalWeight p w) (hw' : IsRosenthalWeight p w') :
    RosenthalXpw p w ≃L[ℝ] RosenthalXpw p w' :=
  (equivUnivWeight hp hw).trans (equivUnivWeight hp hw').symm

/-- Existential isomorphism formulation: for `2 < p < ∞`, any two `(∗)` weights `w, w'` give
mutually isomorphic Banach spaces `X_{p,w}` and `X_{p,w'}`. -/
theorem nonempty_continuousLinearEquiv {p : ℝ} (hp : 2 < p) [Fact (1 ≤ p)]
    {w w' : ℕ → ℝ} (hw : IsRosenthalWeight p w) (hw' : IsRosenthalWeight p w') :
    Nonempty (RosenthalXpw p w ≃L[ℝ] RosenthalXpw p w') :=
  ⟨equivOfRosenthalWeight hp hw hw'⟩

end IsomorphismTheorem

end RosenthalXpw

end Papers.arxiv_2401_09583
