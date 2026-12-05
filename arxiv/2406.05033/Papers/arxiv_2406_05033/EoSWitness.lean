/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Si Yi Meng, Antonio Orvieto, Daniel Yiming
   Cao, Christopher De Sa, "Gradient Descent on Logistic Regression with Non-Separable Data and
   Large Step Sizes", arXiv:2406.05033 (v3), https://arxiv.org/abs/2406.05033v3. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_05033.Losses
public import Papers.arxiv_2406_05033.OneDimCycle
public import Papers.arxiv_2406_05033.OneDimPerturbed
public import Papers.arxiv_2406_05033.Setup

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2406_05033.CitedAnalysis
import Papers.arxiv_2406_05033.OneDim
import TauCeti.Analysis.SpecialFunctions.Sigmoid

/-!
# Explicit One-Dimensional EoS-Violating Logistic Regression Cycle

Constructs a concrete one-dimensional non-separable logistic regression cycle at `γ = 39 / 20`
whose peak second derivative strictly exceeds `(2 / γ) * L''(w*)`, serving as the 1D witness for
the cyclic-permutation Edge-of-Stability violation in `Papers.arxiv_2406_05033.HigherDim`.

## Main declarations

* `Papers.arxiv_2406_05033.exists_1d_cycle_from_crossover`: lifts any 1D crossing-over base
  configuration `(n, m, wstar_b, wbar)` satisfying `L_b''(w_neg) > (2 / γ) * L_b''(wstar_b)` to a
  converging perturbed 1D classification cycle preserving the peak sharpness inequality.
* `Papers.arxiv_2406_05033.exists_logistic_1d_eos_cycle`: unconditional existence of a 1D
  non-separable logistic regression dataset and stable `k`-cycle at `γ = 39 / 20 ∈ (1, 2)` with
  `∃ i : Fin k, (2 / γ) * L''(w*) < L''(cycle i)`.

## Source correspondence

Read against `sections/higher-dimensions.tex` (lines 169–194) and
`sections/appendix/app-discussion.tex` (lines 36–58, `arXiv:2406.05033v3`).
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped BigOperators

namespace Papers.arxiv_2406_05033

/-! ### 1. Perturbed 1D Cycle Lifting Preserving Peak Sharpness -/

private lemma exists_backward_orbit_1d {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    {n : ℕ} {x y : Fin n → ℝ} (hn : 0 < n) (hy : IsBinaryLabels y)
    (hx : ∃ i : Fin n, x i ≠ 0) {wstar wbar η : ℝ}
    (hmin : IsMinOn (classificationLoss1D ℓ x y) Set.univ wstar)
    (hwstar : 0 < wstar) (hwbar : wstar < wbar) (hη : 0 < η) (w_next : ℝ) :
    ∃ (r : ℕ) (b : ℕ → ℝ), 1 ≤ r ∧ b 0 = wbar ∧ w_next < b r ∧
      (∀ j : ℕ, wstar < b j) ∧ (∀ j : ℕ, b j < b (j + 1)) ∧
      (∀ j : ℕ, gdStep1D (classificationLoss1D ℓ x y) η (b (j + 1)) = b j) := by
  let L := classificationLoss1D ℓ x y
  let T := gdStep1D L η
  have hstep : ∀ w : ℝ, wstar < w → ∃ w' : ℝ, w < w' ∧ T w' = w := fun w hw ↦
    one_dim_extending_gd_trajectory hℓ hn hy hx hmin hwstar hw hη
  let next : {w : ℝ // wstar < w} → {w : ℝ // wstar < w} := fun ⟨w, hw⟩ ↦
    ⟨Classical.choose (hstep w hw), lt_trans hw (Classical.choose_spec (hstep w hw)).1⟩
  let seq : ℕ → {w : ℝ // wstar < w} := fun j ↦ Nat.rec ⟨wbar, hwbar⟩ (fun _ cur ↦ next cur) j
  let b : ℕ → ℝ := fun j ↦ (seq j).1
  have hb0 : b 0 = wbar := rfl
  have hb_gt : ∀ j : ℕ, wstar < b j := fun j ↦ (seq j).2
  have hb_inc : ∀ j : ℕ, b j < b (j + 1) := fun j ↦
    (Classical.choose_spec (hstep (seq j).1 (seq j).2)).1
  have hb_T : ∀ j : ℕ, T (b (j + 1)) = b j := fun j ↦
    (Classical.choose_spec (hstep (seq j).1 (seq j).2)).2
  have hL'_mono : StrictMono (deriv L) :=
    strictMono_of_deriv_pos (classificationLoss1D_deriv2_pos hℓ hn hy hx)
  have hwstar_zero : deriv L wstar = 0 :=
    (classificationLoss1D_isMinOn_iff_deriv_eq_zero hℓ x y wstar).1 hmin
  let δ₀ : ℝ := η * deriv L wbar
  have hδ₀_pos : 0 < δ₀ := mul_pos hη (by rw [← hwstar_zero]; exact hL'_mono hwbar)
  have hb_ge_wbar : ∀ j : ℕ, wbar ≤ b j := fun j ↦ by
    induction j with
    | zero => rw [hb0]
    | succ k ih => exact ih.trans (hb_inc k).le
  have hb_step : ∀ j : ℕ, b j + δ₀ ≤ b (j + 1) := fun j ↦ by
    have hT := hb_T j
    dsimp only [T] at hT; rw [gdStep1D_apply] at hT
    have h1 := hL'_mono.monotone (hb_ge_wbar (j + 1))
    linarith [mul_le_mul_of_nonneg_left h1 hη.le]
  have hb_lower : ∀ j : ℕ, wbar + (j : ℝ) * δ₀ ≤ b j := fun j ↦ by
    induction j with
    | zero => simp [hb0]
    | succ k ih =>
      calc wbar + ((k + 1 : ℕ) : ℝ) * δ₀ = (wbar + (k : ℝ) * δ₀) + δ₀ := by push_cast; ring
        _ ≤ b k + δ₀ := add_le_add ih le_rfl
        _ ≤ b (k + 1) := hb_step k
  obtain ⟨r₀, hr₀⟩ := exists_nat_gt ((w_next - wbar) / δ₀)
  let r : ℕ := r₀ + 1
  have hr_gt : w_next < b r := by
    have h1 : (w_next - wbar) / δ₀ < (r : ℝ) :=
      hr₀.trans (by push_cast [r]; linarith)
    linarith [(div_lt_iff₀ hδ₀_pos).1 h1, hb_lower r]
  exact ⟨r, b, Nat.le_add_left 1 r₀, hb0, hr_gt, hb_gt, hb_inc, hb_T⟩

private lemma exists_cycle_open_nhds_1d {ψ : ℝ → ℝ → ℝ} (k : ℕ) {w₀ : ℝ}
    (hψ_cont : ContinuousOn (fun p : ℝ × ℝ ↦ ψ p.1 p.2) {p : ℝ × ℝ | p ≠ (0, 0)})
    (h_nz : ∀ t : ℕ, t < k → (ψ 0)^[t] w₀ ≠ 0) :
    ∃ U : Set (ℝ × ℝ), IsOpen U ∧ (0, w₀) ∈ U ∧
      (∀ t : ℕ, t < k → ∀ p ∈ U, (p.1, (ψ p.1)^[t] p.2) ≠ (0, 0)) ∧
      (∀ t : ℕ, t ≤ k → ContinuousOn (fun p : ℝ × ℝ ↦ (ψ p.1)^[t] p.2) U) := by
  induction k with
  | zero =>
    refine ⟨Set.univ, isOpen_univ, mem_univ _, fun t ht ↦ (Nat.not_lt_zero t ht).elim,
      fun t ht ↦ ?_⟩
    simp only [Nat.le_zero.1 ht, Function.iterate_zero_apply]; exact continuousOn_snd
  | succ m ih =>
    obtain ⟨U, hU_open, hU_mem, hU_nz, hU_cont⟩ :=
      ih fun t ht ↦ h_nz t (lt_trans ht (Nat.lt_succ_self m))
    let fm : ℝ × ℝ → ℝ := fun p ↦ (ψ p.1)^[m] p.2
    have hfm_cont : ContinuousOn fm U := hU_cont m le_rfl
    let V : Set (ℝ × ℝ) := U ∩ fm ⁻¹' {z : ℝ | z ≠ 0}
    have hV_open : IsOpen V := by
      rw [isOpen_iff_mem_nhds]; intro p hp
      exact Filter.inter_mem (hU_open.mem_nhds hp.1)
        ((hfm_cont.continuousAt (hU_open.mem_nhds hp.1)).preimage_mem_nhds
          (isOpen_ne.mem_nhds hp.2))
    refine ⟨V, hV_open, ⟨hU_mem, h_nz m (Nat.lt_succ_self m)⟩, fun t ht p hp ↦ ?_,
      fun t ht ↦ ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 ht with ht' | rfl
      · exact hU_nz t ht' p hp.1
      · exact fun h0 ↦ hp.2 (Prod.ext_iff.1 h0).2
    · rcases Nat.lt_or_eq_of_le ht with ht' | rfl
      · exact (hU_cont t (Nat.lt_succ_iff.1 ht')).mono Set.inter_subset_left
      · have hpair : ContinuousOn (fun p : ℝ × ℝ ↦ (p.1, fm p)) V :=
          continuousOn_fst.prodMk (hfm_cont.mono Set.inter_subset_left)
        have hmaps : MapsTo (fun p : ℝ × ℝ ↦ (p.1, fm p)) V {q : ℝ × ℝ | q ≠ (0, 0)} :=
          fun _ hp h0 ↦ hp.2 (Prod.ext_iff.1 h0).2
        refine (hψ_cont.comp hpair hmaps).congr fun p _ ↦ ?_
        exact Function.iterate_succ_apply' (ψ p.1) m p.2

private lemma iterate_hasDerivAt_1d {ψ Dψ : ℝ → ℝ → ℝ}
    (hstep : ∀ p : ℝ × ℝ, p ≠ (0, 0) → HasDerivAt (fun w : ℝ ↦ ψ p.1 w) (Dψ p.1 p.2) p.2)
    (m : ℕ) {ε w : ℝ} (hnz : ∀ t : ℕ, t < m → (ε, (ψ ε)^[t] w) ≠ (0, 0)) :
    HasDerivAt (fun u : ℝ ↦ (ψ ε)^[m] u)
      (∏ t ∈ Finset.range m, Dψ ε ((ψ ε)^[t] w)) w := by
  induction m with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Finset.range_zero, Finset.prod_empty]
    exact hasDerivAt_id w
  | succ k ih =>
    have ihk := ih fun t ht ↦ hnz t (lt_trans ht (Nat.lt_succ_self k))
    have houter := hstep (ε, (ψ ε)^[k] w) (hnz k (Nat.lt_succ_self k))
    have heq : (fun u : ℝ ↦ (ψ ε)^[k + 1] u) = fun u : ℝ ↦ ψ ε ((ψ ε)^[k] u) :=
      funext fun u ↦ Function.iterate_succ_apply' (ψ ε) k u
    rw [heq, Finset.prod_range_succ]
    exact (houter.comp w ihk).congr_deriv (mul_comm _ _)

private lemma sum_tiled_counts_1d {ℓ : ℝ → ℝ} {n m : ℕ} (hnm : 0 < n + m) (q : ℕ) :
    ∀ w : ℝ, (∑ j : Fin (q * (n + m)),
        ℓ (-1 * (w * oneDimCountsDataset n m ⟨j.1 % (n + m), Nat.mod_lt j.1 hnm⟩))) =
      (q : ℝ) * ∑ r : Fin (n + m), ℓ (-1 * (w * oneDimCountsDataset n m r)) := by
  intro w
  induction q with
  | zero => simp
  | succ k ih =>
    let e : Fin ((k + 1) * (n + m)) ≃ Fin (k * (n + m) + (n + m)) :=
      finCongr (Nat.succ_mul k (n + m))
    rw [← Equiv.sum_comp e.symm, Fin.sum_univ_add]
    have hleft : ∀ i : Fin (k * (n + m)),
        ℓ (-1 * (w * oneDimCountsDataset n m
          ⟨(e.symm (Fin.castAdd (n + m) i)).1 % (n + m), Nat.mod_lt _ hnm⟩)) =
        ℓ (-1 * (w * oneDimCountsDataset n m ⟨i.1 % (n + m), Nat.mod_lt _ hnm⟩)) :=
      fun i ↦ by simp [e]
    have hright : ∀ j : Fin (n + m),
        ℓ (-1 * (w * oneDimCountsDataset n m
          ⟨(e.symm (Fin.natAdd (k * (n + m)) j)).1 % (n + m), Nat.mod_lt _ hnm⟩)) =
        ℓ (-1 * (w * oneDimCountsDataset n m j)) := fun j ↦ by
      have hmod : (k * (n + m) + j.1) % (n + m) = j.1 := by
        rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
      simp [e, hmod]
    simp_rw [hleft, hright, ih]; push_cast; ring

private lemma continuousOn_finset_prod_1d {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} {U : Set α} (hf : ∀ i ∈ s, ContinuousOn (f i) U) :
    ContinuousOn (fun x ↦ ∏ i ∈ s, f i x) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact (h1.mul h2).congr fun x _ ↦ by
      dsimp only [Pi.mul_apply]; rw [Finset.prod_insert ha]

private lemma eos_ellEpsDerivWW_nonneg {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    (ε w : ℝ) : 0 ≤ ellEpsDerivWW ℓ ε w := by
  by_cases hε : ε = 0
  · subst hε; rw [ellEpsDerivWW_zero]
  · rw [ellEpsDerivWW_of_ne_zero ℓ hε]
    exact mul_nonneg (inv_nonneg.2 (sq_nonneg ε)) (hℓ.deriv2_pos _).le

/-- Lifting any 1D crossing-over base configuration `(n, m, wstar_b, wbar)` whose negative step
satisfies `(2 / γ) * L_b''(wstar_b) < L_b''(gdStep1D L_b η_b wbar)` to an exact perturbed 1D
classification cycle preserving the strict peak-sharpness inequality. -/
theorem exists_1d_cycle_from_crossover {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {wstar_b wbar γ : ℝ}
    (hwstar_b : 0 < wstar_b) (hwbar : wstar_b < wbar) (hγ : γ ∈ Set.Ioc 1 2)
    (hmin_b : IsMinOn (classificationLoss1D ℓ (oneDimCountsDataset n m) (fun _ ↦ 1))
      Set.univ wstar_b)
    (hneg : gdStep1D (classificationLoss1D ℓ (oneDimCountsDataset n m) (fun _ ↦ 1))
      (γ / deriv (deriv (classificationLoss1D ℓ (oneDimCountsDataset n m) (fun _ ↦ 1))) wstar_b)
      wbar < 0)
    (hjac2 : let L := classificationLoss1D ℓ (oneDimCountsDataset n m) (fun _ ↦ 1)
      let η := γ / deriv (deriv L) wstar_b
      |1 - η * deriv (deriv L) wbar| * |1 - η * deriv (deriv L) (gdStep1D L η wbar)| < 1)
    (hpeak : let L := classificationLoss1D ℓ (oneDimCountsDataset n m) (fun _ ↦ 1)
      let η := γ / deriv (deriv L) wstar_b
      (2 / γ) * deriv (deriv L) wstar_b < deriv (deriv L) (gdStep1D L η wbar)) :
    ∃ (N : ℕ) (x y : Fin N → ℝ) (wstar w_init : ℝ) (k : ℕ) (cycle : Fin k → ℝ),
      0 < N ∧ IsBinaryLabels y ∧ IsNonSeparable1D x y ∧
        (∃ i : Fin N, x i ≠ 0) ∧
        IsMinOn (classificationLoss1D ℓ x y) Set.univ wstar ∧
        let L := classificationLoss1D ℓ x y
        let η := γ / deriv (deriv L) wstar
        ConvergesToCycle (gdStep1D L η) w_init cycle ∧
        ∃ i : Fin k, (2 / γ) * deriv (deriv L) wstar < deriv (deriv L) (cycle i) := by
  have hnm_pos : 0 < n + m := by omega
  let x_b := oneDimCountsDataset n m
  let y_b : Fin (n + m) → ℝ := fun _ ↦ 1
  have hy_b : IsBinaryLabels y_b := fun _ ↦ Or.inl rfl
  have hx_b : ∃ i : Fin (n + m), x_b i ≠ 0 := oneDimCountsDataset_exists_ne_zero hn
  let L_b := classificationLoss1D ℓ x_b y_b
  let η_b := γ / deriv (deriv L_b) wstar_b
  have hη_b_pos : 0 < η_b :=
    div_pos (by linarith [hγ.1]) (classificationLoss1D_deriv2_pos hℓ hnm_pos hy_b hx_b wstar_b)
  let w_neg := gdStep1D L_b η_b wbar
  let w_next := gdStep1D L_b η_b w_neg
  obtain ⟨r, b, _, hb0, hr_gt, hb_gt, hb_inc, hb_T⟩ :=
    exists_backward_orbit_1d hℓ hnm_pos hy_b hx_b hmin_b hwstar_b hwbar hη_b_pos w_next
  let k : ℕ := r + 2
  have hk_gt1 : 1 < k := by omega
  let w₀ : ℝ := b r
  let c : ℝ := (w₀ - w_next) / η_b
  have hc_pos : 0 < c := div_pos (sub_pos.2 hr_gt) hη_b_pos
  let ψ : ℝ → ℝ → ℝ := perturbedGDMap1D ℓ x_b y_b c γ
  let Dψ : ℝ → ℝ → ℝ := fun ε w ↦
    1 - perturbedStepSize1D ℓ x_b y_b c γ ε * (deriv (deriv L_b) w + c * ellEpsDerivWW ℓ ε w)
  obtain ⟨hψ_cont, _, hψ_hasDeriv, hDψ_cont⟩ :=
    perturbed_T_regularity hℓ hnm_pos hy_b hx_b hmin_b hwstar_b hc_pos.le γ
  have hη0 : perturbedStepSize1D ℓ x_b y_b c γ 0 = η_b :=
    perturbedStepSize1D_zero hℓ hnm_pos hy_b hx_b hmin_b hwstar_b hc_pos.le γ
  have hψ0_pos : ∀ w : ℝ, 0 < w → ψ 0 w = gdStep1D L_b η_b w := fun w hw ↦ by
    dsimp only [ψ, L_b]
    rw [perturbedGDMap1D_apply, hη0, ellEpsDerivW_zero,
      ite_eq_right_iff.mpr (fun h ↦ absurd hw h.not_gt), mul_zero, add_zero, gdStep1D_apply]
  have hψ0_neg : ∀ w : ℝ, w < 0 → ψ 0 w = gdStep1D L_b η_b w + (w₀ - w_next) := fun w hw ↦ by
    dsimp only [ψ, L_b]
    rw [perturbedGDMap1D_apply, hη0, ellEpsDerivW_zero,
      ite_eq_left_iff.mpr (fun h ↦ absurd hw h), gdStep1D_apply]
    have hmul : η_b * c = w₀ - w_next := mul_div_cancel₀ _ hη_b_pos.ne'
    linarith
  have h_orb_le_r : ∀ t : ℕ, t ≤ r → (ψ 0)^[t] w₀ = b (r - t) := by
    intro t ht
    induction t with
    | zero => simp [w₀]
    | succ s ih =>
      have hs : s ≤ r := Nat.le_of_succ_le ht
      have hpos_s : 0 < b (r - s) := lt_trans hwstar_b (hb_gt (r - s))
      have hsub : r - s = (r - (s + 1)) + 1 := by omega
      rw [Function.iterate_succ_apply', ih hs, hψ0_pos _ hpos_s, hsub, hb_T]
  have h_orb_r1 : (ψ 0)^[r + 1] w₀ = w_neg := by
    rw [Function.iterate_succ_apply', h_orb_le_r r le_rfl, Nat.sub_self, hb0,
      hψ0_pos _ (lt_trans hwstar_b hwbar)]
  have h_orb_k : (ψ 0)^[k] w₀ = w₀ := by
    rw [show k = (r + 1) + 1 from rfl, Function.iterate_succ_apply', h_orb_r1, hψ0_neg _ hneg]
    dsimp only [w_next]; ring
  have h_orb_nz : ∀ t : ℕ, t < k → (ψ 0)^[t] w₀ ≠ 0 := fun t ht ↦ by
    rcases Nat.lt_succ_iff_lt_or_eq.1 ht with htr | rfl
    · rw [h_orb_le_r t (Nat.lt_succ_iff.1 htr)]
      exact (lt_trans hwstar_b (hb_gt (r - t))).ne'
    · rw [h_orb_r1]; exact hneg.ne
  have h_orb_strictAnti : StrictAnti (fun t : Fin k ↦ (ψ 0)^[t.1] w₀) := by
    have hb_mono : StrictMono b := strictMono_nat_of_lt_succ hb_inc
    intro i j hij; dsimp only
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 j.isLt) with hj_r | hj_eq
    · have hj_le : j.1 ≤ r := Nat.lt_succ_iff.1 hj_r
      rw [h_orb_le_r i.1 (by omega), h_orb_le_r j.1 hj_le]
      exact hb_mono (by omega)
    · rw [hj_eq, h_orb_r1, h_orb_le_r i.1 (by omega)]
      exact hneg.trans (lt_trans hwstar_b (hb_gt (r - i.1)))
  have h_orb_inj : Function.Injective (fun t : Fin k ↦ (ψ 0)^[t.1] w₀) :=
    h_orb_strictAnti.injective
  have hjac_le_one : ∀ t : ℕ, t < r → |Dψ 0 ((ψ 0)^[t] w₀)| ≤ 1 := fun t ht ↦ by
    rw [h_orb_le_r t ht.le]
    simp only [Dψ, hη0, ellEpsDerivWW_zero, mul_zero, add_zero]
    have hge := (hb_gt (r - t)).le
    have hd2_le : deriv (deriv L_b) (b (r - t)) ≤ deriv (deriv L_b) wstar_b :=
      (classificationLoss1D_deriv2_antitoneOn_Ici hℓ x_b y_b) hwstar_b.le
        (hwstar_b.le.trans hge) hge
    have hd2_pos : 0 < deriv (deriv L_b) (b (r - t)) :=
      classificationLoss1D_deriv2_pos hℓ hnm_pos hy_b hx_b _
    have hmul : η_b * deriv (deriv L_b) wstar_b = γ :=
      div_mul_cancel₀ _ (classificationLoss1D_deriv2_pos hℓ hnm_pos hy_b hx_b wstar_b).ne'
    have hle_γ : η_b * deriv (deriv L_b) (b (r - t)) ≤ γ := by
      linarith [mul_le_mul_of_nonneg_left hd2_le hη_b_pos.le]
    exact abs_le.2 ⟨by linarith [hγ.2], by linarith [mul_pos hη_b_pos hd2_pos]⟩
  let Dk : ℝ × ℝ → ℝ := fun p ↦ ∏ t ∈ Finset.range k, Dψ p.1 ((ψ p.1)^[t] p.2)
  have hDk_lt_one : |Dk (0, w₀)| < 1 := by
    dsimp only [Dk]
    rw [Finset.abs_prod, show k = (r + 1) + 1 from rfl, Finset.prod_range_succ,
      Finset.prod_range_succ, h_orb_r1, h_orb_le_r r le_rfl, Nat.sub_self, hb0]
    have hprod_le : (∏ t ∈ Finset.range r, |Dψ 0 ((ψ 0)^[t] w₀)|) ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun t ht ↦
        hjac_le_one t (Finset.mem_range.1 ht)
    have htail_lt : |Dψ 0 wbar| * |Dψ 0 w_neg| < 1 := by
      simp only [Dψ, hη0, ellEpsDerivWW_zero, mul_zero, add_zero]; exact hjac2
    have hnn : 0 ≤ |Dψ 0 wbar| * |Dψ 0 w_neg| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
    calc (∏ t ∈ Finset.range r, |Dψ 0 ((ψ 0)^[t] w₀)|) * |Dψ 0 wbar| * |Dψ 0 w_neg|
        = (∏ t ∈ Finset.range r, |Dψ 0 ((ψ 0)^[t] w₀)|) *
            (|Dψ 0 wbar| * |Dψ 0 w_neg|) := by ring
      _ ≤ 1 * (|Dψ 0 wbar| * |Dψ 0 w_neg|) := mul_le_mul_of_nonneg_right hprod_le hnn
      _ < 1 := by linarith
  obtain ⟨U, hU_open, hU_mem, hU_nz, hU_cont⟩ := exists_cycle_open_nhds_1d k hψ_cont h_orb_nz
  let G : ℝ × ℝ → ℝ := fun p ↦ (ψ p.1)^[k] p.2 - p.2
  let J : ℝ × ℝ → (ℝ →L[ℝ] ℝ) := fun p ↦ (Dk p - 1) • ContinuousLinearMap.id ℝ ℝ
  have hG_cont : ContinuousOn G U := (hU_cont k le_rfl).sub continuousOn_snd
  have hG_fderiv : ∀ p ∈ U, HasFDerivAt (fun w : ℝ ↦ G (p.1, w)) (J p) p.2 := fun p hp ↦ by
    have hd := (iterate_hasDerivAt_1d (Dψ := Dψ) hψ_hasDeriv k
      (fun t ht ↦ hU_nz t ht p hp)).fun_sub (hasDerivAt_id p.2)
    refine hd.hasFDerivAt.congr_fderiv ?_
    ext; simp [J, Dk, ψ, smul_eq_mul]
  have hDk_cont : ContinuousOn Dk U :=
    continuousOn_finset_prod_1d (Finset.range k) fun t ht ↦ hDψ_cont.comp
      (continuousOn_fst.prodMk (hU_cont t (Finset.mem_range.1 ht).le))
      fun p hp ↦ hU_nz t (Finset.mem_range.1 ht) p hp
  have hJ_cont : ContinuousAt J (0, w₀) :=
    ((hDk_cont.continuousAt (hU_open.mem_nhds hU_mem)).sub continuousAt_const).smul
      continuousAt_const
  have ha₀_ne : Dk (0, w₀) - 1 ≠ 0 := by linarith [(abs_lt.1 hDk_lt_one).2]
  let A : ℝ ≃L[ℝ] ℝ :=
    { toFun := fun v ↦ (Dk (0, w₀) - 1) * v
      invFun := fun v ↦ (Dk (0, w₀) - 1)⁻¹ * v
      left_inv := fun v ↦ by field_simp [ha₀_ne]
      right_inv := fun v ↦ by field_simp [ha₀_ne]
      map_add' := fun u v ↦ mul_add _ u v
      map_smul' := fun a v ↦ by simp only [smul_eq_mul, RingHom.id_apply]; ring
      continuous_toFun := continuous_const.mul continuous_id
      continuous_invFun := continuous_const.mul continuous_id }
  have hJ0 : J (0, w₀) = A.toContinuousLinearMap := by ext; simp [J, A, smul_eq_mul]
  obtain ⟨I, _, ω, hI_open, h0I, _, hω0, hω_cont, hω_sol, _⟩ :=
    continuous_implicit_function_banach A hU_open hU_mem hG_cont hG_fderiv hJ_cont
      (by simp [G, h_orb_k]) hJ0
  let ρ : ℝ := (|Dk (0, w₀)| + 1) / 2
  have hρ_nn : 0 ≤ ρ := by positivity
  have hρ_lt1 : ρ < 1 := by dsimp only [ρ]; linarith
  have hDk_at : ContinuousAt (fun p : ℝ × ℝ ↦ |Dk p|) (0, w₀) :=
    (hDk_cont.continuousAt (hU_open.mem_nhds hU_mem)).abs
  have hev_contr : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, w₀), p ∈ U ∧ |Dk p| ≤ ρ :=
    Filter.inter_mem (hU_open.mem_nhds hU_mem)
      ((hDk_at.eventually (Iio_mem_nhds (by dsimp only [ρ]; linarith))).mono fun _ h ↦ h.le)
  have hev_inj : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, w₀),
      ∀ t₁ t₂ : Fin k, t₁ ≠ t₂ → (ψ p.1)^[t₁.1] p.2 ≠ (ψ p.1)^[t₂.1] p.2 := by
    rw [eventually_all]; intro t₁; rw [eventually_all]; intro t₂
    by_cases hne : t₁ = t₂
    · exact Eventually.of_forall fun _ h ↦ absurd hne h
    · have hdiff_at : ContinuousAt
          (fun p : ℝ × ℝ ↦ (ψ p.1)^[t₁.1] p.2 - (ψ p.1)^[t₂.1] p.2) (0, w₀) :=
        ((hU_cont t₁.1 t₁.isLt.le).continuousAt (hU_open.mem_nhds hU_mem)).sub
          ((hU_cont t₂.1 t₂.isLt.le).continuousAt (hU_open.mem_nhds hU_mem))
      have h0 : (ψ 0)^[t₁.1] w₀ - (ψ 0)^[t₂.1] w₀ ≠ 0 := sub_ne_zero.2 (h_orb_inj.ne hne)
      exact (hdiff_at.eventually_ne h0).mono fun _ hp _ ↦ sub_ne_zero.1 hp
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.eventually_nhds_iff.1 (hev_contr.and hev_inj)
  let δ_w : ℝ := r₁ / 2
  have hδ_w_pos : 0 < δ_w := half_pos hr₁_pos
  have hgap_cont : ContinuousAt (fun ε : ℝ ↦
      deriv (deriv L_b) ((ψ ε)^[r + 1] (ω ε)) -
        2 / perturbedStepSize1D ℓ x_b y_b c γ ε) 0 := by
    have hω_at : ContinuousAt ω 0 := hω_cont.continuousAt (hI_open.mem_nhds h0I)
    have hpair_at : ContinuousAt (fun ε : ℝ ↦ (ε, ω ε)) 0 := continuousAt_id.prodMk hω_at
    have houter_at : ContinuousAt (fun p : ℝ × ℝ ↦ (ψ p.1)^[r + 1] p.2) (0, ω 0) := by
      rw [hω0]
      exact (hU_cont (r + 1) (by omega)).continuousAt (hU_open.mem_nhds hU_mem)
    have hr1_at : ContinuousAt (fun ε : ℝ ↦ (ψ ε)^[r + 1] (ω ε)) 0 :=
      ContinuousAt.comp (f := fun ε : ℝ ↦ (ε, ω ε)) (x := (0 : ℝ)) houter_at hpair_at
    have hη_at : ContinuousAt (perturbedStepSize1D ℓ x_b y_b c γ) 0 :=
      (perturbedStepSize1D_continuous hℓ hnm_pos hy_b hx_b
        hmin_b hwstar_b hc_pos.le γ).continuousAt
    have hd2_at : ContinuousAt (fun ε : ℝ ↦ deriv (deriv L_b) ((ψ ε)^[r + 1] (ω ε))) 0 :=
      ContinuousAt.comp (f := fun ε : ℝ ↦ (ψ ε)^[r + 1] (ω ε)) (x := (0 : ℝ))
        (classificationLoss1D_continuous_deriv2 hℓ x_b y_b).continuousAt hr1_at
    exact hd2_at.sub (continuousAt_const.div hη_at (by rw [hη0]; exact hη_b_pos.ne'))
  have hgap_pos : 0 < deriv (deriv L_b) ((ψ 0)^[r + 1] (ω 0)) -
      2 / perturbedStepSize1D ℓ x_b y_b c γ 0 := by
    rw [hω0, h_orb_r1, hη0]
    have heq : 2 / η_b = (2 / γ) * deriv (deriv L_b) wstar_b := by
      dsimp only [η_b]
      field_simp [(by linarith [hγ.1] : γ ≠ 0),
        (classificationLoss1D_deriv2_pos hℓ hnm_pos hy_b hx_b wstar_b).ne']
    linarith
  have hev_ε : ∀ᶠ ε in 𝓝 (0 : ℝ), ε ∈ I ∧ |ε| < r₁ ∧ |ω ε - w₀| < δ_w ∧
      0 < deriv (deriv L_b) ((ψ ε)^[r + 1] (ω ε)) -
        2 / perturbedStepSize1D ℓ x_b y_b c γ ε := by
    have hω_at : ContinuousAt ω 0 := hω_cont.continuousAt (hI_open.mem_nhds h0I)
    have hev_ω : ∀ᶠ ε in 𝓝 (0 : ℝ), |ω ε - w₀| < δ_w := by
      simpa [Real.dist_eq, hω0] using Metric.tendsto_nhds.1 hω_at.tendsto δ_w hδ_w_pos
    exact Filter.inter_mem (hI_open.mem_nhds h0I) (Filter.inter_mem
      (Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℝ) hr₁_pos) fun _ h ↦ by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at h; exact h)
      (hev_ω.and (hgap_cont.eventually (Ioi_mem_nhds hgap_pos))))
  obtain ⟨δ_ε, hδ_ε_pos, hδ_ε⟩ := Metric.eventually_nhds_iff.1 hev_ε
  obtain ⟨q_pred, hq_lt⟩ := exists_nat_one_div_lt
    (mul_pos (mul_pos hc_pos (Nat.cast_pos.2 hnm_pos)) (sq_pos_of_pos hδ_ε_pos))
  let q_int : ℕ := q_pred + 1
  have hq_pos : 0 < q_int := Nat.succ_pos q_pred
  let ε₀ : ℝ := Real.sqrt (1 / (c * ((n + m : ℕ) : ℝ) * (q_int : ℝ)))
  have hε₀_sq : ε₀ ^ 2 = 1 / (c * ((n + m : ℕ) : ℝ) * (q_int : ℝ)) := Real.sq_sqrt (by positivity)
  have hε₀_pos : 0 < ε₀ := Real.sqrt_pos.2 (by positivity)
  have hε₀_lt : ε₀ < δ_ε := by
    rw [← Real.sqrt_sq hδ_ε_pos.le]
    refine Real.sqrt_lt_sqrt (by positivity) ?_
    have h1 : (1 : ℝ) / (q_int : ℝ) < c * ((n + m : ℕ) : ℝ) * δ_ε ^ 2 := by
      simpa [q_int] using hq_lt
    have hden : 0 < c * ((n + m : ℕ) : ℝ) := by positivity
    calc 1 / (c * ((n + m : ℕ) : ℝ) * (q_int : ℝ))
        = (1 / (q_int : ℝ)) / (c * ((n + m : ℕ) : ℝ)) := by
            rw [div_div, mul_comm (q_int : ℝ)]
      _ < δ_ε ^ 2 := (div_lt_iff₀ hden).2 (by linarith)
  obtain ⟨hε₀I, hε₀_r₁, hω_close, hgap_ε₀⟩ := hδ_ε (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε₀_pos]; exact hε₀_lt)
  have h_ball_sub : ∀ w ∈ Metric.closedBall (ω ε₀) δ_w, dist (ε₀, w) (0, w₀) < r₁ := fun w hw ↦ by
    rw [Metric.mem_closedBall, Real.dist_eq] at hw
    simp only [Prod.dist_eq, Real.dist_eq, sub_zero, max_lt_iff]
    refine ⟨hε₀_r₁, ?_⟩
    have htr : |w - w₀| ≤ |w - ω ε₀| + |ω ε₀ - w₀| := abs_sub_le _ _ _
    dsimp only [δ_w] at hw hω_close; linarith
  have hfp : (ψ ε₀)^[k] (ω ε₀) = ω ε₀ := by
    have hsol := (hω_sol ε₀ hε₀I).2; dsimp only [G] at hsol; linarith
  have hinj : Function.Injective (fun t : Fin k ↦ (ψ ε₀)^[t.1] (ω ε₀)) :=
    fun t₁ t₂ heq ↦ by_contra fun hne ↦
      (hr₁ (h_ball_sub (ω ε₀) (Metric.mem_closedBall_self hδ_w_pos.le))).2 t₁ t₂ hne heq
  have hcontr : ∀ w ∈ Metric.closedBall (ω ε₀) δ_w,
      dist ((ψ ε₀)^[k] w) (ω ε₀) ≤ ρ * dist w (ω ε₀) := fun w hw ↦ by
    have hdiff_on : ∀ u ∈ Metric.closedBall (ω ε₀) δ_w,
        DifferentiableAt ℝ (fun z : ℝ ↦ (ψ ε₀)^[k] z) u := fun u hu ↦
      (iterate_hasDerivAt_1d (Dψ := Dψ) hψ_hasDeriv k
        (fun t ht ↦ hU_nz t ht (ε₀, u) (hr₁ (h_ball_sub u hu)).1.1)).differentiableAt
    have hbound : ∀ u ∈ Metric.closedBall (ω ε₀) δ_w,
        ‖deriv (fun z : ℝ ↦ (ψ ε₀)^[k] z) u‖ ≤ ρ := fun u hu ↦ by
      have hd := iterate_hasDerivAt_1d (Dψ := Dψ) hψ_hasDeriv k
        (fun t ht ↦ hU_nz t ht (ε₀, u) (hr₁ (h_ball_sub u hu)).1.1)
      rw [hd.deriv, Real.norm_eq_abs]
      exact (hr₁ (h_ball_sub u hu)).1.2
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le hdiff_on hbound
      (convex_closedBall (ω ε₀) δ_w) (Metric.mem_closedBall_self hδ_w_pos.le) hw
    simpa [Real.dist_eq, Real.norm_eq_abs, hfp] using hmvt
  let N : ℕ := q_int * (n + m) + 1
  let x : Fin N → ℝ := fun i ↦
    if i.1 < q_int * (n + m) then x_b ⟨i.1 % (n + m), Nat.mod_lt i.1 hnm_pos⟩
    else (ε₀ ^ 2)⁻¹
  let y : Fin N → ℝ := fun _ ↦ 1
  have hN_pos : 0 < N := Nat.succ_pos _
  have hy_bin : IsBinaryLabels y := fun _ ↦ Or.inl rfl
  have hx_nonsep : IsNonSeparable1D x y := by
    rw [isNonSeparable1D_iff]; intro w
    have hlt0 : 0 < q_int * (n + m) := Nat.mul_pos hq_pos hnm_pos
    have hltn : n < q_int * (n + m) := by nlinarith
    rcases le_total 0 w with hw | hw
    · refine ⟨0, ?_⟩
      have hx0 : x 0 = -1 := by
        change x ⟨0, hN_pos⟩ = -1
        simp [x, hlt0, x_b, oneDimCountsDataset_apply, hn]
      simp only [y, hx0]; nlinarith
    · refine ⟨⟨n, by omega⟩, ?_⟩
      have hxn : x ⟨n, by omega⟩ = 1 := by
        have hmod : n % (n + m) = n := Nat.mod_eq_of_lt (by omega)
        simp [x, hltn, x_b, oneDimCountsDataset_apply, hmod]
      simp only [y, hxn]; nlinarith
  have hx_ne0 : ∃ i : Fin N, x i ≠ 0 := by
    have hlt0 : 0 < q_int * (n + m) := Nat.mul_pos hq_pos hnm_pos
    refine ⟨⟨0, hN_pos⟩, ?_⟩
    simp [x, hlt0, x_b, oneDimCountsDataset_apply, hn]
  let α : ℝ := ((q_int * (n + m) : ℕ) : ℝ) / (N : ℝ)
  have hα_pos : 0 < α := by positivity
  have hL_eq : classificationLoss1D ℓ x y =
      fun w : ℝ ↦ α * perturbedLoss1D ℓ x_b y_b c ε₀ w := by
    ext w
    rw [classificationLoss1D_apply, Fin.sum_univ_castSucc]
    have hfirst : ∀ j : Fin (q_int * (n + m)),
        ℓ (-y (Fin.castSucc j) * (w * x (Fin.castSucc j))) =
        ℓ (-1 * (w * x_b ⟨j.1 % (n + m), Nat.mod_lt j.1 hnm_pos⟩)) :=
      fun j ↦ by simp [x, y, j.isLt]
    have hlast : ℓ (-y (Fin.last (q_int * (n + m))) * (w * x (Fin.last (q_int * (n + m))))) =
        ℓ (-w / ε₀ ^ 2) := by
      simp [x, y, div_eq_mul_inv]
    simp_rw [hfirst]
    rw [hlast, sum_tiled_counts_1d hnm_pos q_int w,
      perturbedLoss1D_of_ne_zero ℓ x_b y_b c hε₀_pos.ne', classificationLoss1D_apply]
    have hsum_eq : (∑ r : Fin (n + m), ℓ (-y_b r * (w * x_b r))) =
        ∑ r : Fin (n + m), ℓ (-1 * (w * x_b r)) := rfl
    rw [hsum_eq]
    have hnm_ne : ((n + m : ℕ) : ℝ) ≠ 0 := by positivity
    have hq_ne : (q_int : ℝ) ≠ 0 := by positivity
    have hce : c * ε₀ ^ 2 = (((n + m : ℕ) : ℝ) * (q_int : ℝ))⁻¹ := by
      rw [hε₀_sq]; field_simp [hc_pos.ne', hnm_ne, hq_ne]
    calc (N : ℝ)⁻¹ * ((q_int : ℝ) * ∑ r : Fin (n + m), ℓ (-1 * (w * x_b r)) + ℓ (-w / ε₀ ^ 2))
        = (N : ℝ)⁻¹ * ((q_int : ℝ) * ((n + m : ℕ) : ℝ) *
            (((n + m : ℕ) : ℝ)⁻¹ * ∑ r : Fin (n + m), ℓ (-1 * (w * x_b r))) +
            ((q_int : ℝ) * ((n + m : ℕ) : ℝ) * (c * ε₀ ^ 2)) * ℓ (-w / ε₀ ^ 2)) := by
              rw [hce]; field_simp [hnm_ne, hq_ne]
      _ = α * (((n + m : ℕ) : ℝ)⁻¹ * ∑ r : Fin (n + m), ℓ (-1 * (w * x_b r)) +
            c * (ε₀ ^ 2 * ℓ (-w / ε₀ ^ 2))) := by dsimp only [α]; push_cast; ring
  have hL_deriv : ∀ w : ℝ, deriv (classificationLoss1D ℓ x y) w =
      α * deriv (perturbedLoss1D ℓ x_b y_b c ε₀) w := fun w ↦ by
    rw [hL_eq]
    have hd := (perturbedLoss1D_contDiff_of_ne_zero hℓ x_b y_b c hε₀_pos.ne').differentiable
      (by norm_num) w
    exact (hd.hasDerivAt.const_mul α).deriv
  have hL_deriv2 : ∀ w : ℝ, deriv (deriv (classificationLoss1D ℓ x y)) w =
      α * deriv (deriv (perturbedLoss1D ℓ x_b y_b c ε₀)) w := fun w ↦ by
    rw [show deriv (classificationLoss1D ℓ x y) =
      fun z : ℝ ↦ α * deriv (perturbedLoss1D ℓ x_b y_b c ε₀) z from funext hL_deriv]
    have hd := ((perturbedLoss1D_contDiff_of_ne_zero hℓ x_b y_b c hε₀_pos.ne').iterate_deriv'
      2 1).differentiable (by norm_num) w
    exact (hd.hasDerivAt.const_mul α).deriv
  let wstar := perturbedMinimizer1D ℓ x_b y_b c ε₀
  have hmin : IsMinOn (classificationLoss1D ℓ x y) Set.univ wstar := by
    have hmin_ε := perturbedMinimizer1D_isMinOn hℓ hnm_pos hy_b hx_b hmin_b hwstar_b hc_pos.le ε₀
    intro w _; rw [hL_eq]; exact mul_le_mul_of_nonneg_left (hmin_ε (mem_univ w)) hα_pos.le
  have hgd_eq : gdStep1D (classificationLoss1D ℓ x y)
      (γ / deriv (deriv (classificationLoss1D ℓ x y)) wstar) = ψ ε₀ := by
    ext w
    have hd2_ne : deriv (deriv (perturbedLoss1D ℓ x_b y_b c ε₀)) wstar ≠ 0 := by
      have hp : (ε₀, wstar) ≠ (0, 0) := fun h0 ↦ hε₀_pos.ne' (Prod.ext_iff.1 h0).1
      rw [perturbedLoss1D_deriv2 hℓ x_b y_b c hp]
      have h1 := classificationLoss1D_deriv2_pos hℓ hnm_pos hy_b hx_b wstar
      have h2 := mul_nonneg hc_pos.le (eos_ellEpsDerivWW_nonneg hℓ ε₀ wstar)
      linarith
    have hstep_eq : γ / (α * deriv (deriv (perturbedLoss1D ℓ x_b y_b c ε₀)) wstar) =
        α⁻¹ * (γ / deriv (deriv (perturbedLoss1D ℓ x_b y_b c ε₀)) wstar) := by
      field_simp [hα_pos.ne', hd2_ne]
    rw [gdStep1D_apply, hL_deriv2 wstar, hL_deriv w, hstep_eq,
      ← perturbedStepSize1D_eq_div_deriv2 hℓ hnm_pos hy_b hx_b hmin_b hwstar_b hc_pos.le γ ε₀]
    calc w - α⁻¹ * perturbedStepSize1D ℓ x_b y_b c γ ε₀ *
          (α * deriv (perturbedLoss1D ℓ x_b y_b c ε₀) w)
        = w - (α⁻¹ * α) * (perturbedStepSize1D ℓ x_b y_b c γ ε₀ *
            deriv (perturbedLoss1D ℓ x_b y_b c ε₀) w) := by ring
      _ = w - perturbedStepSize1D ℓ x_b y_b c γ ε₀ *
            deriv (perturbedLoss1D ℓ x_b y_b c ε₀) w := by
              rw [inv_mul_cancel₀ hα_pos.ne', one_mul]
      _ = ψ ε₀ w := by
            dsimp only [ψ]
            rw [perturbedGDMap1D_eq_gdStep1D_of_ne_zero hℓ x_b y_b c γ hε₀_pos.ne' w,
              gdStep1D_apply]
  have hψ_cont_ε₀ : Continuous (ψ ε₀) := by
    have heq : ψ ε₀ = fun w : ℝ ↦
        gdStep1D (perturbedLoss1D ℓ x_b y_b c ε₀) (perturbedStepSize1D ℓ x_b y_b c γ ε₀) w :=
      funext fun w ↦ perturbedGDMap1D_eq_gdStep1D_of_ne_zero hℓ x_b y_b c γ hε₀_pos.ne' w
    rw [heq]
    have hd1 := ((perturbedLoss1D_contDiff_of_ne_zero hℓ x_b y_b c hε₀_pos.ne').iterate_deriv'
      2 1).continuous
    exact continuous_id.sub (continuous_const.mul hd1)
  have hcyc : ConvergesToCycle (ψ ε₀) (ω ε₀ + δ_w / 2)
      (fun t : Fin k ↦ (ψ ε₀)^[t.1] (ω ε₀)) :=
    convergesToCycle_of_contracting_iterate hk_gt1 hfp hinj
      (fun t ↦ (hψ_cont_ε₀.iterate t.1).continuousAt)
      hδ_w_pos hρ_nn hρ_lt1 hcontr (by
        rw [Metric.mem_closedBall, Real.dist_eq, add_sub_cancel_left,
          abs_of_pos (half_pos hδ_w_pos)]
        exact (half_lt_self hδ_w_pos).le)
  have hpeak_ε₀ : (2 / γ) * deriv (deriv (classificationLoss1D ℓ x y)) wstar <
      deriv (deriv (classificationLoss1D ℓ x y)) ((ψ ε₀)^[r + 1] (ω ε₀)) := by
    rw [hL_deriv2 wstar, hL_deriv2 ((ψ ε₀)^[r + 1] (ω ε₀)), ← mul_assoc, mul_comm (2 / γ) α,
      mul_assoc]
    refine mul_lt_mul_of_pos_left ?_ hα_pos
    have hlhs : (2 / γ) * deriv (deriv (perturbedLoss1D ℓ x_b y_b c ε₀)) wstar =
        2 / perturbedStepSize1D ℓ x_b y_b c γ ε₀ := by
      dsimp only [wstar]
      rw [perturbedStepSize1D_eq_div_deriv2 hℓ hnm_pos hy_b hx_b hmin_b hwstar_b hc_pos.le γ ε₀]
      have hγ_ne : γ ≠ 0 := by linarith [hγ.1]
      have hd2_ne : deriv (deriv (perturbedLoss1D ℓ x_b y_b c ε₀)) wstar ≠ 0 := by
        have hp : (ε₀, wstar) ≠ (0, 0) := fun h0 ↦ hε₀_pos.ne' (Prod.ext_iff.1 h0).1
        rw [perturbedLoss1D_deriv2 hℓ x_b y_b c hp]
        have h1 := classificationLoss1D_deriv2_pos hℓ hnm_pos hy_b hx_b wstar
        have h2 := mul_nonneg hc_pos.le (eos_ellEpsDerivWW_nonneg hℓ ε₀ wstar)
        linarith
      field_simp [hγ_ne, hd2_ne]
    have hrhs : deriv (deriv L_b) ((ψ ε₀)^[r + 1] (ω ε₀)) ≤
        deriv (deriv (perturbedLoss1D ℓ x_b y_b c ε₀)) ((ψ ε₀)^[r + 1] (ω ε₀)) := by
      have hp : (ε₀, (ψ ε₀)^[r + 1] (ω ε₀)) ≠ (0, 0) :=
        fun h0 ↦ hε₀_pos.ne' (Prod.ext_iff.1 h0).1
      rw [perturbedLoss1D_deriv2 hℓ x_b y_b c hp]
      have h2 := mul_nonneg hc_pos.le
        (eos_ellEpsDerivWW_nonneg hℓ ε₀ ((ψ ε₀)^[r + 1] (ω ε₀)))
      linarith
    linarith
  refine ⟨N, x, y, wstar, ω ε₀ + δ_w / 2, k, fun t : Fin k ↦ (ψ ε₀)^[t.1] (ω ε₀),
    hN_pos, hy_bin, hx_nonsep, hx_ne0, hmin, ?_, ⟨⟨r + 1, by omega⟩, hpeak_ε₀⟩⟩
  rw [hgd_eq]; exact hcyc

/-! ### 2. Concrete Logistic Crossing-Over Witness at `n = 2, m = 3, γ = 39 / 20` -/

private lemma logistic_2_3_deriv (w : ℝ) :
    deriv (classificationLoss1D logisticLoss (oneDimCountsDataset 2 3) (fun _ ↦ 1)) w =
      Real.sigmoid w - 3 / 5 := by
  have hL_eq : classificationLoss1D logisticLoss (oneDimCountsDataset 2 3) (fun _ ↦ 1) =
      fun t : ℝ ↦ (5 : ℝ)⁻¹ * (2 * logisticLoss t + 3 * logisticLoss (-t)) := by
    ext t
    rw [classificationLoss1D_oneDimCountsDataset]
    norm_num
  rw [hL_eq]
  have hd1 := (logisticLoss_assumption.hasDerivAt w).const_mul (2 : ℝ)
  have hd2 : HasDerivAt (fun t : ℝ ↦ 3 * logisticLoss (-t))
      (3 * (deriv logisticLoss (-w) * -1)) w := by
    change HasDerivAt (fun t : ℝ ↦ 3 * (logisticLoss ∘ fun s : ℝ ↦ -s) t) _ w
    exact ((logisticLoss_assumption.hasDerivAt (-w)).comp w (hasDerivAt_id w).neg).const_mul 3
  have hd : HasDerivAt (fun t : ℝ ↦ (5 : ℝ)⁻¹ * (2 * logisticLoss t + 3 * logisticLoss (-t)))
      ((5 : ℝ)⁻¹ * (2 * deriv logisticLoss w + 3 * (deriv logisticLoss (-w) * -1))) w :=
    (hd1.fun_add hd2).const_mul (5 : ℝ)⁻¹
  rw [hd.deriv]
  simp only [logisticLoss_deriv_apply, Real.sigmoid_neg]
  ring

private lemma logistic_2_3_deriv2 (w : ℝ) :
    deriv (deriv (classificationLoss1D logisticLoss (oneDimCountsDataset 2 3) (fun _ ↦ 1))) w =
      Real.sigmoid w * (1 - Real.sigmoid w) := by
  rw [show deriv (classificationLoss1D logisticLoss (oneDimCountsDataset 2 3) (fun _ ↦ 1)) =
      fun t : ℝ ↦ Real.sigmoid t - 3 / 5 from funext logistic_2_3_deriv]
  exact ((Real.hasDerivAt_sigmoid w).sub_const (3 / 5 : ℝ)).deriv

private lemma sigmoid_one_bounds :
    (2718 / 3718 : ℝ) < Real.sigmoid 1 ∧ Real.sigmoid 1 < (2719 / 3719 : ℝ) := by
  have he_gt : (2718 / 1000 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he_lt : Real.exp 1 < (2719 / 1000 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have hsig_eq : Real.sigmoid 1 = 1 - (1 + Real.exp 1)⁻¹ := by
    rw [Real.sigmoid_def, Real.exp_neg]
    have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
    have h1 : (0 : ℝ) < 1 + (Real.exp 1)⁻¹ := by positivity
    have h2 : (0 : ℝ) < 1 + Real.exp 1 := by positivity
    field_simp [he_pos.ne', h1.ne', h2.ne']
    ring
  rw [hsig_eq]
  have hinv_lt : (1 + Real.exp 1)⁻¹ < (1 + 2718 / 1000 : ℝ)⁻¹ :=
    (inv_lt_inv₀ (by positivity) (by positivity)).2 (by linarith)
  have hinv_gt : (1 + 2719 / 1000 : ℝ)⁻¹ < (1 + Real.exp 1)⁻¹ :=
    (inv_lt_inv₀ (by positivity) (by positivity)).2 (by linarith)
  constructor <;> linarith

/-- Explicit 1D non-separable logistic regression cycle at `γ = 39 / 20` satisfying the strict
peak-sharpness inequality `(2 / γ) * L''(w*) < L''(cycle i)`. -/
theorem exists_logistic_1d_eos_cycle :
    ∃ (N : ℕ) (x y : Fin N → ℝ) (wstar w_init : ℝ) (k : ℕ) (cycle : Fin k → ℝ),
      0 < N ∧ IsBinaryLabels y ∧ IsNonSeparable1D x y ∧
        (∃ i : Fin N, x i ≠ 0) ∧
        IsMinOn (classificationLoss1D logisticLoss x y) Set.univ wstar ∧
        let L := classificationLoss1D logisticLoss x y
        let η := (39 / 20 : ℝ) / deriv (deriv L) wstar
        ConvergesToCycle (gdStep1D L η) w_init cycle ∧
        ∃ i : Fin k, (2 / (39 / 20 : ℝ)) * deriv (deriv L) wstar < deriv (deriv L) (cycle i) := by
  let x_b := oneDimCountsDataset 2 3
  let y_b : Fin 5 → ℝ := fun _ ↦ 1
  let L_b := classificationLoss1D logisticLoss x_b y_b
  let wstar_b : ℝ := Real.log (3 / 2)
  let γ : ℝ := 39 / 20
  have hγ : γ ∈ Set.Ioc 1 2 := ⟨by norm_num [γ], by norm_num [γ]⟩
  have hwstar_pos : 0 < wstar_b := Real.log_pos (by norm_num)
  have hwstar_lt_one : wstar_b < 1 := by
    rw [show wstar_b = Real.log (3 / 2) from rfl, Real.log_lt_iff_lt_exp (by norm_num)]
    linarith [Real.exp_one_gt_two]
  have hsig_wstar : Real.sigmoid wstar_b = 3 / 5 := by
    rw [Real.sigmoid_def, Real.exp_neg, show wstar_b = Real.log (3 / 2) from rfl,
      Real.exp_log (by norm_num)]
    norm_num
  have hd_wstar : deriv L_b wstar_b = 0 := by
    change deriv (classificationLoss1D logisticLoss (oneDimCountsDataset 2 3) (fun _ ↦ 1))
      wstar_b = 0
    rw [logistic_2_3_deriv, hsig_wstar]; norm_num
  have hmin_b : IsMinOn L_b Set.univ wstar_b :=
    (classificationLoss1D_isMinOn_iff_deriv_eq_zero logisticLoss_assumption x_b y_b wstar_b).2
      hd_wstar
  have hd2_wstar : deriv (deriv L_b) wstar_b = 6 / 25 := by
    change deriv (deriv (classificationLoss1D logisticLoss (oneDimCountsDataset 2 3)
      (fun _ ↦ 1))) wstar_b = 6 / 25
    rw [logistic_2_3_deriv2, hsig_wstar]; norm_num
  let η_b : ℝ := γ / deriv (deriv L_b) wstar_b
  have hη_b : η_b = 65 / 8 := by dsimp only [η_b, γ]; rw [hd2_wstar]; norm_num
  let w_neg : ℝ := gdStep1D L_b η_b 1
  have hw_neg_eq : w_neg = 1 - (65 / 8) * (Real.sigmoid 1 - 3 / 5) := by
    dsimp only [w_neg]; rw [gdStep1D_apply, hη_b]
    change 1 - (65 / 8) * deriv (classificationLoss1D logisticLoss (oneDimCountsDataset 2 3)
      (fun _ ↦ 1)) 1 = _
    rw [logistic_2_3_deriv]
  obtain ⟨hsig1_gt, hsig1_lt⟩ := sigmoid_one_bounds
  have hw_neg_lt : w_neg < 0 := by rw [hw_neg_eq]; linarith
  have hw_neg_gt : -(1 / 10 : ℝ) < w_neg := by rw [hw_neg_eq]; linarith
  have hsig_neg_lt : Real.sigmoid w_neg < 1 / 2 := by
    rw [Real.sigmoid_def]
    have hexp_gt : 1 < Real.exp (-w_neg) := Real.one_lt_exp_iff.2 (by linarith)
    rw [inv_lt_comm₀ (by positivity) (by norm_num)]; linarith
  have hsig_neg_gt : (9 / 19 : ℝ) < Real.sigmoid w_neg := by
    rw [Real.sigmoid_def]
    have hadd : (9 / 10 : ℝ) < Real.exp w_neg := by
      linarith [Real.add_one_lt_exp hw_neg_lt.ne]
    have hexp_lt : Real.exp (-w_neg) < 10 / 9 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]; linarith
    rw [lt_inv_comm₀ (by norm_num) (by positivity)]; linarith
  have hd2_neg : (90 / 361 : ℝ) < deriv (deriv L_b) w_neg := by
    change (90 / 361 : ℝ) < deriv (deriv (classificationLoss1D logisticLoss
      (oneDimCountsDataset 2 3) (fun _ ↦ 1))) w_neg
    rw [logistic_2_3_deriv2]
    nlinarith [hsig_neg_gt, hsig_neg_lt]
  have hpeak_b : (2 / γ) * deriv (deriv L_b) wstar_b < deriv (deriv L_b) w_neg := by
    rw [hd2_wstar]; dsimp only [γ]; linarith [hd2_neg]
  have hd2_1_gt : (19 / 100 : ℝ) < deriv (deriv L_b) 1 := by
    change (19 / 100 : ℝ) < deriv (deriv (classificationLoss1D logisticLoss
      (oneDimCountsDataset 2 3) (fun _ ↦ 1))) 1
    rw [logistic_2_3_deriv2]
    nlinarith [hsig1_gt, hsig1_lt]
  have hd2_1_lt : deriv (deriv L_b) 1 < (1 / 5 : ℝ) := by
    change deriv (deriv (classificationLoss1D logisticLoss
      (oneDimCountsDataset 2 3) (fun _ ↦ 1))) 1 < (1 / 5 : ℝ)
    rw [logistic_2_3_deriv2]
    nlinarith [hsig1_gt, hsig1_lt]
  have hj1 : |1 - η_b * deriv (deriv L_b) 1| < 5 / 8 := by
    rw [hη_b]; exact abs_lt.2 ⟨by linarith [hd2_1_lt], by linarith [hd2_1_gt]⟩
  have hj2 : |1 - η_b * deriv (deriv L_b) w_neg| ≤ 33 / 32 := by
    have hd2_pos : 0 < deriv (deriv L_b) w_neg := by
      change 0 < deriv (deriv (classificationLoss1D logisticLoss (oneDimCountsDataset 2 3)
        (fun _ ↦ 1))) w_neg
      rw [logistic_2_3_deriv2]
      exact mul_pos (Real.sigmoid_pos _) (sub_pos.2 (Real.sigmoid_lt_one _))
    have hd2_le : deriv (deriv L_b) w_neg ≤ 1 / 4 := by
      change deriv (deriv (classificationLoss1D logisticLoss (oneDimCountsDataset 2 3)
        (fun _ ↦ 1))) w_neg ≤ 1 / 4
      rw [logistic_2_3_deriv2]
      nlinarith [sq_nonneg (Real.sigmoid w_neg - 1 / 2)]
    rw [hη_b]; exact abs_le.2 ⟨by linarith [hd2_le], by linarith [hd2_pos]⟩
  have hjac2 : |1 - η_b * deriv (deriv L_b) 1| * |1 - η_b * deriv (deriv L_b) w_neg| < 1 := by
    have h1 := mul_le_mul_of_nonneg_left hj2 (abs_nonneg (1 - η_b * deriv (deriv L_b) 1))
    have h2 : |1 - η_b * deriv (deriv L_b) 1| * (33 / 32 : ℝ) < (5 / 8 : ℝ) * (33 / 32 : ℝ) :=
      mul_lt_mul_of_pos_right hj1 (by norm_num)
    linarith
  exact exists_1d_cycle_from_crossover logisticLoss_assumption (by decide) (by decide)
    hwstar_pos hwstar_lt_one hγ hmin_b hw_neg_lt hjac2 hpeak_b

end Papers.arxiv_2406_05033
