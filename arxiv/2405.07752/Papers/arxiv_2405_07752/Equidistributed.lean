module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bastien Fernandez, Matteo Tanzi,
   "Feedback-delay dependence of the stability of cluster periodic orbits in populations of
   degrade-and-fire oscillators with common activator", arXiv:2405.07752 (v1),
   https://arxiv.org/abs/2405.07752v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_07752.EquidistContraction
public import Papers.arxiv_2405_07752.PartSyncFiringMapJac
public import Papers.arxiv_2405_07752.PartSyncContinuation

/-!
# Equi-Distributed Periodic Orbits: Existence, Stability, and Continuation (Section 4.5)

This module formalizes Section 4.5 (`S-EQUIDIST`) of Bastien Fernandez and Matteo Tanzi,
*Feedback-delay dependence of the stability of cluster periodic orbits in populations of
degrade-and-fire oscillators with common activator* (`arXiv:2405.07752v1`), under standard Lean
axioms. It establishes:

* Lemma 4.5 (`TWOCLUST` (i) and (ii)) for both `N ∈ {2, 3, 4, 5}` and all `N ≥ 2` without
  assuming `(CONDORDER)`;
* Corollary 4.6 (`cor_equidist_stabpartsync` and `cor_equidist_stabpartsync_general`) combining
  Lemma 4.5 with Theorem 4.4 (`STABPARTSYNC`), including the equi-distributed continuation
  property for small positive delays `τ > 0` (Section 4.5, line 705);
* A joint non-vacuity witness verifying that all standing hypotheses of Corollary 4.6 hold
  simultaneously on a genuine `N = 2` system;
* Explicit Lean counterexample witnesses for the two arithmetic/indexing typos in the Section 4.5
  proof of Lemma 4.5 in `arXiv:2405.07752v1`.

## Main declarations

* `Papers.arxiv_2405_07752.uniformClusterDist`, `Papers.arxiv_2405_07752.IsEquidistCoords`:
  uniform `N`-cluster distribution and equi-distributed fixed-point equations (Eq. 685).
* `Papers.arxiv_2405_07752.lem_twoclust_i`, `Papers.arxiv_2405_07752.lem_twoclust_ii_general`,
  `Papers.arxiv_2405_07752.lem_twoclust`: Lemma 4.5 (`TWOCLUST`).
* `Papers.arxiv_2405_07752.cor_equidist_stabpartsync_general`,
  `Papers.arxiv_2405_07752.cor_equidist_stabpartsync`: Corollary 4.6 and equi-distributed
  continuation for `τ > 0`.
* `Papers.arxiv_2405_07752.equidist_corollary_joint_nonvacuity`: joint non-vacuity witness.
* `Papers.arxiv_2405_07752.counterexample_equidist_deriv2`,
  `Papers.arxiv_2405_07752.counterexample_equidist_W_sum_start`: Section 4.5 errata witnesses.

## Source correspondence

* Section 4.5 (`S-EQUIDIST`, Lemma `TWOCLUST`, Corollary, lines 682–794).

## Formalization Notes

* Lemma 4.5(i) display for `f''(A)` in `arXiv:2405.07752v1`: exact differentiation has
  `ν - 2 * β` rather than `2 * (ν - β)`. See `counterexample_equidist_deriv2`.
* Lemma 4.5(ii) display for `W_N` in `arXiv:2405.07752v1`: the perturbation sum starts at `k = 0`
  rather than `k = 1`. See `counterexample_equidist_W_sum_start`.
-/

public section

namespace Papers.arxiv_2405_07752

open MeasureTheory Filter Set intervalIntegral Topology
open scoped NNReal

/-! ### 1. Equi-Distributed Fixed-Point Equations and Lemma 4.5(i) -/

/-- Uniform singleton cluster distribution `{1}_{k=1}^N` on `N` oscillators. -/
def uniformClusterDist (N : ℕ) : ClusterDist N N where
  sizes := fun _ ↦ 1
  pos _ := Nat.one_pos
  sum_eq := by simp

@[simp]
theorem uniformClusterDist_sizes (N : ℕ) (k : Fin N) : (uniformClusterDist N).sizes k = 1 := by rfl

private theorem clusterPrefix_uniform_eq {N : ℕ} {k : ℕ} (hk : k ≤ N) :
    clusterPrefix (uniformClusterDist N) k = k := by
  induction k with
  | zero => simp
  | succ k ih => rw [clusterPrefix_succ _ hk, ih (by omega), uniformClusterDist_sizes]

private theorem clusterAssign_uniform_eq {N : ℕ} (i : Fin N) :
    clusterAssign (uniformClusterDist N) i = i := by
  rw [clusterAssign_eq_iff, clusterPrefix_uniform_eq i.isLt.le,
    clusterPrefix_uniform_eq i.isLt]
  exact ⟨le_rfl, Nat.lt_succ_self _⟩

private theorem clusterExpand_uniform_eq {N : ℕ} {y : Fin N → ℝ} :
    clusterExpand (uniformClusterDist N) y = y := by
  ext i; rw [clusterExpand_apply, clusterAssign_uniform_eq]

private theorem clusterRep_uniform_eq {N : ℕ} (k : Fin N) :
    clusterRep (uniformClusterDist N) k = k := by
  ext; rw [clusterRep_val, clusterPrefix_uniform_eq k.isLt.le]

private theorem clusterPrefixMean_uniform_eq_meanConc {N : ℕ} (hN_pos : 0 < N)
    (y : Fin N → ℝ) (hy_last : y ⟨N - 1, Nat.sub_lt hN_pos Nat.one_pos⟩ = 0) (A₀ : ℝ) :
    clusterPrefixMean hN_pos (uniformClusterDist N) (packClusterState hN_pos y A₀) =
      meanConc y := by
  rw [← meanConc_clusterExpand_unpackClusterY hN_pos,
    unpackClusterY_packClusterState hN_pos hy_last, clusterExpand_uniform_eq]

/-- Equi-distributed periodic-orbit fixed-point equations (Section 4.5, line 685) on `(y, A₀)`:
`y_{N-1} = 0`, uniform step gaps `y_i - y_{i+1} = (R + ν ϕ_m^{-τ}(A₀)) / N`, and forward return
condition `ϕ_{m_fwd}^{y_{N-2}}(A₀) = A₀` where `m_fwd(s) = m₀ + (R + ν ϕ_m^{-τ}(A₀)) / N - s`. -/
def IsEquidistCoords (N : ℕ) (hN : 2 ≤ N) (R β ν τ : ℝ) (y : Fin N → ℝ) (A₀ : ℝ) : Prop :=
  let m₀ := meanConc y
  let rVal := R + ν * bwdAffineEval β m₀ τ A₀
  y ⟨N - 1, by omega⟩ = 0 ∧
    (∀ i : Fin N, (hi : i.1 + 1 < N) → y i - y ⟨i.1 + 1, hi⟩ = rVal / (N : ℝ)) ∧
    phiFlow β (fun s ↦ m₀ + rVal / (N : ℝ) - s) (y ⟨N - 2, by omega⟩) A₀ = A₀

private theorem equidist_y_formula_of_gaps {N : ℕ} (hN : 2 ≤ N) {y : Fin N → ℝ} {Δ : ℝ}
    (hlast : y ⟨N - 1, by omega⟩ = 0)
    (hgap : ∀ i : Fin N, (hi : i.1 + 1 < N) → y i - y ⟨i.1 + 1, hi⟩ = Δ) :
    ∀ k : Fin N, y k = ((N : ℝ) - 1 - (k.1 : ℝ)) * Δ := by
  have hdown : ∀ d : ℕ, ∀ k : Fin N, k.1 + d = N - 1 → y k = (d : ℝ) * Δ := by
    intro d; induction d with
    | zero =>
      intro k hk
      have hkeq : k = ⟨N - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hkeq, hlast, Nat.cast_zero, zero_mul]
    | succ d ih =>
      intro k hk
      have hk1 : k.1 + 1 < N := by omega
      have hnext := ih ⟨k.1 + 1, hk1⟩ (by dsimp; omega)
      have hg := hgap k hk1
      rw [hnext] at hg
      rw [Nat.cast_add, Nat.cast_one]
      linarith
  intro k
  have hk_eq := hdown (N - 1 - k.1) k (by omega)
  have hle : k.1 ≤ N - 1 := by omega
  rw [Nat.cast_sub hle, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one] at hk_eq
  exact hk_eq

private theorem sum_fin_nat_sub (N : ℕ) (hN : 1 ≤ N) :
    (∑ k : Fin N, ((N : ℝ) - 1 - (k.1 : ℝ))) = ((N : ℝ) - 1) * (N : ℝ) / 2 := by
  have hnat : 2 * (∑ k : Fin N, (N - 1 - k.1)) = (N - 1) * N := by
    have h1 : ∑ k : Fin N, (N - 1 - k.1) = ∑ k ∈ Finset.range N, k := by
      rw [← Fin.sum_univ_eq_sum_range]
      let e : Fin N ≃ Fin N :=
        { toFun := fun k ↦ ⟨N - 1 - k.1, by omega⟩
          invFun := fun k ↦ ⟨N - 1 - k.1, by omega⟩
          left_inv := fun k ↦ Fin.ext (by dsimp; omega)
          right_inv := fun k ↦ Fin.ext (by dsimp; omega) }
      exact Equiv.sum_comp e (fun k : Fin N ↦ k.1)
    rw [h1, mul_comm, Finset.sum_range_id_mul_two, mul_comm]
  have hcast : (∑ k : Fin N, ((N : ℝ) - 1 - (k.1 : ℝ))) =
      ((∑ k : Fin N, (N - 1 - k.1) : ℕ) : ℝ) := by
    rw [Nat.cast_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Nat.cast_sub (by omega), Nat.cast_sub hN, Nat.cast_one]
  have hcast2 : (2 : ℝ) * ((∑ k : Fin N, (N - 1 - k.1) : ℕ) : ℝ) = ((N : ℝ) - 1) * (N : ℝ) := by
    have := congrArg (fun n : ℕ ↦ (n : ℝ)) hnat
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hN, Nat.cast_one] at this
    exact this
  linarith

private theorem equidist_meanConc_of_formula {N : ℕ} (hN : 2 ≤ N) {y : Fin N → ℝ} {rVal : ℝ}
    (hy : ∀ k : Fin N, y k = (((N : ℝ) - 1 - (k.1 : ℝ)) / (N : ℝ)) * rVal) :
    meanConc y = (((N : ℝ) - 1) / (2 * (N : ℝ))) * rVal ∧
      meanConc y + rVal / (N : ℝ) = (((N : ℝ) + 1) * rVal) / (2 * (N : ℝ)) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm : meanConc y = (((N : ℝ) - 1) / (2 * (N : ℝ))) * rVal := by
    rw [meanConc_def]
    have hsum : (∑ k : Fin N, y k) =
        (∑ k : Fin N, ((N : ℝ) - 1 - (k.1 : ℝ))) * (rVal / (N : ℝ)) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hy k]; ring
    rw [hsum, sum_fin_nat_sub N (by omega)]; field_simp [hN0]
  refine ⟨hm, ?_⟩
  rw [hm]; field_simp [hN0]; ring

/-- Equivalence between `IsEquidistCoords` and fixed-point invariance of `firingStepMap` for
`uniformClusterDist N` (assuming `β ≠ 0` and `y_{N-1} = 0`). -/
theorem isEquidistCoords_iff_firingStepMap_fixed {N : ℕ} (hN : 2 ≤ N) {R β ν τ : ℝ}
    (hβ : β ≠ 0) {y : Fin N → ℝ} (hy_last : y ⟨N - 1, by omega⟩ = 0) (A₀ : ℝ) :
    IsEquidistCoords N hN R β ν τ y A₀ ↔
      firingStepMap (by omega : 0 < N) (uniformClusterDist N) R β ν τ
          (packClusterState (by omega : 0 < N) y A₀) =
        packClusterState (by omega : 0 < N) y A₀ := by
  have hN_pos : 0 < N := by omega
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
  set c := uniformClusterDist N
  set u := packClusterState hN_pos y A₀
  have hm₀ : clusterPrefixMean hN_pos c u = meanConc y :=
    clusterPrefixMean_uniform_eq_meanConc hN_pos y hy_last A₀
  have hAu : unpackClusterA hN_pos u = A₀ := unpackClusterA_packClusterState hN_pos y A₀
  have hΔ : u ⟨N - 2, by omega⟩ = y ⟨N - 2, by omega⟩ := by
    simp [u, show N - 2 < N - 1 by omega]
  set rVal := R + ν * bwdAffineEval β (meanConc y) τ A₀
  have hmFwd : clusterPrefixMean hN_pos c u +
      (c.sizes ⟨N - 1, Nat.sub_lt hN_pos Nat.one_pos⟩ : ℝ) / (N : ℝ) * rVal =
      meanConc y + rVal / (N : ℝ) := by
    rw [hm₀, uniformClusterDist_sizes, Nat.cast_one]; ring
  constructor
  · rintro ⟨_, hgap, hfixA⟩
    have hy_form : ∀ k : Fin N, y k = (((N : ℝ) - 1 - (k.1 : ℝ)) / (N : ℝ)) * rVal := fun k ↦ by
      rw [equidist_y_formula_of_gaps hN hy_last hgap k]; ring
    ext r; rw [firingStepMap_apply]
    simp only [hN, ↓reduceDIte, hm₀, hAu, hΔ]
    change (if r.1 = 0 then rVal - y ⟨N - 2, by omega⟩
      else if hr : r.1 < N - 1 then u ⟨r.1 - 1, by omega⟩ - y ⟨N - 2, by omega⟩
      else fwdAffineEval β (meanConc y + (c.sizes ⟨N - 1, _⟩ : ℝ) / (N : ℝ) * rVal)
        (y ⟨N - 2, by omega⟩) A₀) = u r
    by_cases hr0 : r.1 = 0
    · simp only [hr0, ↓reduceIte, u, packClusterState_apply, show (0 : ℕ) < N - 1 by omega]
      rw [hy_form ⟨N - 2, by omega⟩, hy_form r, hr0]
      simp only [Nat.cast_sub hN, Nat.cast_ofNat, Nat.cast_zero, sub_zero]
      field_simp [hN0]; ring
    · by_cases hrl : r.1 < N - 1
      · simp only [hr0, hrl, ↓reduceIte, ↓reduceDIte, u, packClusterState_apply,
          show r.1 - 1 < N - 1 by omega]
        rw [hy_form ⟨r.1 - 1, by omega⟩, hy_form ⟨N - 2, by omega⟩, hy_form r]
        simp only [Nat.cast_sub (by omega : 1 ≤ r.1), Nat.cast_sub hN, Nat.cast_one, Nat.cast_ofNat]
        field_simp [hN0]; ring
      · simp only [hr0, hrl, ↓reduceIte, ↓reduceDIte, u, packClusterState_apply]
        rw [uniformClusterDist_sizes, Nat.cast_one, one_div_mul_eq_div,
          ← phiFlow_affine_eq_fwdAffineEval hβ]
        exact hfixA
  · intro hfix
    refine ⟨hy_last, ?_, ?_⟩
    · have hgap_eq : ∀ i : Fin N, (hi : i.1 + 1 < N) →
          y i - y ⟨i.1 + 1, hi⟩ = y ⟨N - 2, by omega⟩ := fun i hi ↦ by
        by_cases hlt : i.1 + 1 < N - 1
        · have he := congrFun hfix ⟨i.1 + 1, hi⟩
          rw [firingStepMap_apply] at he
          simp only [hN, ↓reduceDIte, hΔ, show i.1 + 1 ≠ 0 by omega, hlt, ↓reduceIte,
            u, packClusterState_apply, show i.1 + 1 - 1 < N - 1 by omega] at he
          change y ⟨i.1 + 1 - 1, by omega⟩ - y ⟨N - 2, by omega⟩ = y ⟨i.1 + 1, hi⟩ at he
          have hid : (⟨i.1 + 1 - 1, by omega⟩ : Fin N) = i := Fin.ext (by simp)
          rw [hid] at he; linarith
        · have heq : i = ⟨N - 2, by omega⟩ := Fin.ext (by dsimp; omega)
          have hne : (⟨i.1 + 1, hi⟩ : Fin N) = ⟨N - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [congrArg y heq, congrArg y hne, hy_last, sub_zero]
      have hy_form := equidist_y_formula_of_gaps hN hy_last (Δ := y ⟨N - 2, by omega⟩) hgap_eq
      have h0 := congrFun hfix ⟨0, hN_pos⟩
      rw [firingStepMap_apply] at h0
      simp only [hN, ↓reduceDIte, hm₀, hAu, hΔ, ↓reduceIte, u, packClusterState_apply,
        show (0 : ℕ) < N - 1 by omega] at h0
      have hΔ_eq : y ⟨N - 2, by omega⟩ = rVal / (N : ℝ) := by
        have hy0 := hy_form ⟨0, hN_pos⟩
        simp only [Nat.cast_zero, sub_zero] at hy0
        have hsum : rVal = (N : ℝ) * y ⟨N - 2, by omega⟩ := by linarith
        rw [hsum]; field_simp [hN0]
      intro i hi; exact (hgap_eq i hi).trans hΔ_eq
    · have hlast := congrFun hfix ⟨N - 1, by omega⟩
      rw [firingStepMap_apply] at hlast
      simp only [hN, ↓reduceDIte, hm₀, hAu, hΔ, show N - 1 ≠ 0 by omega, Nat.lt_irrefl, ↓reduceIte,
        u, packClusterState_apply] at hlast
      rwa [uniformClusterDist_sizes, Nat.cast_one, one_div_mul_eq_div,
        ← phiFlow_affine_eq_fwdAffineEval hβ] at hlast

/-- Uniqueness characterization of `equidistStateFP`: every nonnegative solution `(y, A₀)` of
`IsEquidistCoords` at `τ = 0` equals `(unpackClusterY (equidistStateFP ...), equidistActivatorFP)`.
-/
theorem equidistCoords_eq_equidistStateFP {N : ℕ} (hN : 2 ≤ N) {R β ν : ℝ}
    (hR : 0 < R) (hβ : 0 < β) (hν : 0 < ν) (hνβ : ν < β)
    {y : Fin N → ℝ} {A₀ : ℝ} (hA₀ : 0 ≤ A₀) (heq : IsEquidistCoords N hN R β ν 0 y A₀) :
    y = unpackClusterY (equidistStateFP N (by omega : 0 < N) R β ν) ∧
      A₀ = equidistActivatorFP N R β ν := by
  have hN_pos : 0 < N := by omega
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
  set uFP := equidistStateFP N hN_pos R β ν
  set A_FP := equidistActivatorFP N R β ν
  set yFP := unpackClusterY uFP
  have hyFP_last : yFP ⟨N - 1, by omega⟩ = 0 := unpackClusterY_last hN_pos uFP
  obtain ⟨hy_last, hgap, hfixA⟩ := heq
  simp only [bwdAffineEval_zero_tau] at hgap hfixA
  have hy_form : ∀ k : Fin N,
      y k = (((N : ℝ) - 1 - (k.1 : ℝ)) / (N : ℝ)) * (R + ν * A₀) := fun k ↦ by
    rw [equidist_y_formula_of_gaps hN hy_last hgap k]; ring
  obtain ⟨_, hmFwd⟩ := equidist_meanConc_of_formula hN hy_form
  rw [hmFwd, hy_form ⟨N - 2, by omega⟩, Nat.cast_sub hN, Nat.cast_ofNat] at hfixA
  have hΔ_eq : (((N : ℝ) - 1 - ((N : ℝ) - 2)) / (N : ℝ)) * (R + ν * A₀) =
      (R + ν * A₀) / (N : ℝ) := by field_simp [hN0]; ring
  rw [hΔ_eq, phiFlow_equidist_eq_self_iff (by omega) hβ.ne'] at hfixA
  have hA_eq : A₀ = A_FP := (equidistActivatorFP_eq_iff hN hR hν hνβ).mpr ⟨hA₀, hfixA⟩
  subst hA_eq
  refine ⟨?_, rfl⟩
  ext k; by_cases hk : k.1 < N - 1
  · dsimp [yFP, uFP]; rw [unpackClusterY_equidistStateFP]; simp [hk, hy_form k, A_FP]
  · have hk_eq : k = ⟨N - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hk_eq, hy_last, hyFP_last]

/-- **Equi-distributed uniqueness (`Eq. 685`)**: for every `N ≥ 2`, `R > 0`, `0 < ν < β`, and
`τ = 0`, there exists a unique nonnegative equi-distributed pair `(y, A₀)` satisfying
`IsEquidistCoords`. -/
theorem equidistCoords_existsUnique {N : ℕ} (hN : 2 ≤ N) {R β ν : ℝ}
    (hR : 0 < R) (hβ : 0 < β) (hν : 0 < ν) (hνβ : ν < β) :
    ∃! p : (Fin N → ℝ) × ℝ, 0 ≤ p.2 ∧ IsEquidistCoords N hN R β ν 0 p.1 p.2 := by
  have hN_pos : 0 < N := by omega
  set uFP := equidistStateFP N hN_pos R β ν
  set A_FP := equidistActivatorFP N R β ν
  set yFP := unpackClusterY uFP
  have hyFP_last : yFP ⟨N - 1, by omega⟩ = 0 := unpackClusterY_last hN_pos uFP
  have hFP_eq : IsEquidistCoords N hN R β ν 0 yFP A_FP := by
    rw [isEquidistCoords_iff_firingStepMap_fixed hN hβ.ne' hyFP_last A_FP]
    have hpack : packClusterState hN_pos yFP A_FP = uFP := by
      dsimp [A_FP, yFP]
      rw [← unpackClusterA_equidistStateFP N hN_pos R β ν, packClusterState_unpack hN_pos uFP]
    rw [hpack]
    exact firingStepMap_equidist_fixed hN hN_pos (uniformClusterDist_sizes N) hR hβ hν hνβ
  refine ⟨(yFP, A_FP), ⟨equidistActivatorFP_nonneg hN hR hν hνβ, hFP_eq⟩, ?_⟩
  rintro ⟨y, A₀⟩ ⟨hA₀_nn, heq⟩
  obtain ⟨hy, hA⟩ := equidistCoords_eq_equidistStateFP hN hR hβ hν hνβ hA₀_nn heq
  exact Prod.ext hy hA

/-- **Lemma 4.5(i) (`TWOCLUST` (i))**: for every `N ≥ 2`, `R > 0`, `0 < ν < β`, and `τ = 0`
(without requiring `(CONDORDER)`), there exists a unique equi-distributed fixed point, and it is a
partially synchronized fixed point `IsPartSyncFixedPoint` of `uniformClusterDist N` fixed by both
`firingStepMap` and `returnPhi`. -/
theorem lem_twoclust_i {N : ℕ} (hN : 2 ≤ N) {R β ν : ℝ}
    (hR : 0 < R) (hβ : 0 < β) (hν : 0 < ν) (hνβ : ν < β) :
    let hN_pos : 0 < N := by omega
    let c := uniformClusterDist N
    let uFP := equidistStateFP N hN_pos R β ν
    let yFP := unpackClusterY uFP
    let AFP : ℝ → ℝ := fun _ ↦ equidistActivatorFP N R β ν
    (∃! p : (Fin N → ℝ) × ℝ, 0 ≤ p.2 ∧ IsEquidistCoords N hN R β ν 0 p.1 p.2) ∧
      IsEquidistCoords N hN R β ν 0 yFP (AFP 0) ∧
      firingStepMap hN_pos c R β ν 0 uFP = uFP ∧
      returnPhi hN_pos c R β ν 0 uFP = uFP ∧
      IsPartSyncFixedPoint R β ν 0 hN_pos c yFP AFP := by
  intro hN_pos c uFP yFP AFP
  set A_FP := equidistActivatorFP N R β ν
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
  have hA_pos : 0 < A_FP := equidistActivatorFP_pos hN hR hν hνβ
  have hA_lt : A_FP < aMax R β ν := by
    rw [aMax_def]; exact equidistActivatorFP_lt_AMax hN hR hν hνβ
  have hAu : unpackClusterA hN_pos uFP = A_FP := unpackClusterA_equidistStateFP N hN_pos R β ν
  have hstep_fix : firingStepMap hN_pos c R β ν 0 uFP = uFP :=
    firingStepMap_equidist_fixed hN hN_pos (uniformClusterDist_sizes N) hR hβ hν hνβ
  have hret_fix : returnPhi hN_pos c R β ν 0 uFP = uFP := by
    rw [returnPhi_uniform_eq_iterate hN_pos (uniformClusterDist_sizes N)]
    exact Function.IsFixedPt.iterate hstep_fix N
  have hyFP_last : yFP ⟨N - 1, Nat.sub_lt hN_pos Nat.one_pos⟩ = 0 := unpackClusterY_last hN_pos uFP
  have hcoord_eq : IsEquidistCoords N hN R β ν 0 yFP (AFP 0) := by
    rw [isEquidistCoords_iff_firingStepMap_fixed hN hβ.ne' hyFP_last A_FP]
    have hpack : packClusterState hN_pos yFP A_FP = uFP := by
      rw [← hAu]; exact packClusterState_unpack hN_pos uFP
    rwa [hpack]
  have hyFP_val : ∀ k : Fin N,
      yFP k = (((N : ℝ) - 1 - (k.1 : ℝ)) / (N : ℝ)) * (R + ν * A_FP) := fun k ↦ by
    dsimp [yFP, uFP]; rw [unpackClusterY_equidistStateFP]
    by_cases hk : k.1 < N - 1
    · simp [hk, A_FP]
    · have hk_eq : k = ⟨N - 1, Nat.sub_lt hN_pos Nat.one_pos⟩ := Fin.ext (by dsimp; omega)
      rw [hk_eq]; simp [Nat.cast_sub (by omega : 1 ≤ N)]
  have hrVal_pos : 0 < R + ν * A_FP := by positivity
  have hyFP_anti : StrictAnti yFP := fun a b hab ↦ by
    rw [hyFP_val a, hyFP_val b]
    have hlt : ((N : ℝ) - 1 - (b.1 : ℝ)) < ((N : ℝ) - 1 - (a.1 : ℝ)) := by
      have : (a.1 : ℝ) < (b.1 : ℝ) := Nat.cast_lt.mpr hab
      linarith
    exact mul_lt_mul_of_pos_right (div_lt_div_of_pos_right hlt (Nat.cast_pos.mpr hN_pos)) hrVal_pos
  have hyFP_max_lt : yFP ⟨0, hN_pos⟩ < R + ν * A_FP := by
    rw [hyFP_val ⟨0, hN_pos⟩, Nat.cast_zero, sub_zero]
    have hfrac : ((N : ℝ) - 1) / (N : ℝ) < 1 :=
      (div_lt_one (Nat.cast_pos.mpr hN_pos)).mpr (by linarith)
    calc (((N : ℝ) - 1) / (N : ℝ)) * (R + ν * A_FP) < 1 * (R + ν * A_FP) :=
          mul_lt_mul_of_pos_right hfrac hrVal_pos
      _ = R + ν * A_FP := one_mul _
  have hvalid : ∀ m < N,
      let u_m := clusterReturnPhi hN_pos c R β ν m (0, uFP)
      let c_m := rotateDistPow hN_pos c m
      StrictAnti (unpackClusterY u_m) ∧
      (∀ s ∈ Icc (-(0 : ℝ)) 0,
        0 ≤ bwdLinearProfile β (clusterExpand c_m (unpackClusterY u_m)) (unpackClusterA hN_pos u_m)
          s) ∧
      unpackClusterY u_m ⟨0, hN_pos⟩ <
        R + ν * bwdAffineEval β (clusterPrefixMean hN_pos c_m u_m) 0 (unpackClusterA hN_pos u_m) ∧
      0 ≤ firingStepTime hN_pos c_m R β ν 0 u_m := fun m _ ↦ by
    have hum : clusterReturnPhi hN_pos c R β ν m (0, uFP) = uFP := by
      rw [clusterReturnPhi_uniform_eq_iterate hN_pos (uniformClusterDist_sizes N)]
      exact Function.IsFixedPt.iterate hstep_fix m
    have hcm : rotateDistPow hN_pos c m = c :=
      rotateDistPow_uniform hN_pos (uniformClusterDist_sizes N) m
    rw [hum, hcm]
    refine ⟨hyFP_anti, fun s hs ↦ ?_, ?_, ?_⟩
    · obtain rfl : s = 0 := le_antisymm hs.2 (by simpa using hs.1)
      rw [bwdLinearProfile_zero, hAu]; exact hA_pos.le
    · change yFP ⟨0, hN_pos⟩ < R + ν * bwdAffineEval β (clusterPrefixMean hN_pos c uFP) 0
        (unpackClusterA hN_pos uFP)
      rw [bwdAffineEval_zero_tau, hAu]; exact hyFP_max_lt
    · rw [firingStepTime_of_two_le hN_pos hN]
      have hlt := hyFP_anti (show (⟨N - 2, by omega⟩ : Fin N) < ⟨N - 1, by omega⟩ by
        change N - 2 < N - 1; omega)
      rw [hyFP_last] at hlt
      simpa [yFP, unpackClusterY_apply, show N - 2 < N - 1 by omega] using hlt.le
  have hret := returnPhi_eq_returnMapCluster hN_pos c hR hβ hν.le le_rfl (u := uFP) hvalid
  have h0mem : (0 : ℝ) ∈ Icc (-(0 : ℝ)) 0 := ⟨neg_zero.le, le_rfl⟩
  have hcong := returnMapCluster_congr_A hN_pos R β ν 0 hR hν.le le_rfl c
    (y₀ := yFP)
    (A₁ := bwdLinearProfile β (clusterExpand c yFP) (unpackClusterA hN_pos uFP))
    (A₂ := AFP)
    (fun k ↦ by
      have hle := hyFP_anti.antitone (show k ≤ ⟨N - 1, Nat.sub_lt hN_pos Nat.one_pos⟩ from by
        change k.1 ≤ N - 1; omega)
      simpa [hyFP_last] using hle)
    (fun s hs ↦ by
      obtain rfl : s = 0 := le_antisymm hs.2 (by simpa using hs.1)
      rw [bwdLinearProfile_zero, hAu]; exact hA_pos.le)
    (fun s hs ↦ by
      obtain rfl : s = 0 := le_antisymm hs.2 (by simpa using hs.1)
      rw [bwdLinearProfile_zero, hAu])
  have hFP_ps : IsPartSyncFixedPoint R β ν 0 hN_pos c yFP AFP :=
    { last_zero := hyFP_last
      strictAnti := hyFP_anti
      y_mem_box := fun k ↦ by
        have hy_nn : 0 ≤ yFP k := by
          have hle := hyFP_anti.antitone (show k ≤ ⟨N - 1, Nat.sub_lt hN_pos Nat.one_pos⟩ from by
            change k.1 ≤ N - 1; omega)
          simpa [hyFP_last] using hle
        have hy_le0 : yFP k ≤ yFP ⟨0, hN_pos⟩ := hyFP_anti.antitone (Nat.zero_le k.1)
        have hbox := mul_le_mul_of_nonneg_left hA_lt.le hν.le
        exact ⟨hy_nn, hy_le0.trans (hyFP_max_lt.le.trans (by linarith))⟩
      A_mem_box := fun _ _ ↦ ⟨hA_pos.le, hA_lt.le⟩
      A_lip := lipschitzOnWith_singleton_zero _ _
      max_lt_returnTime := by simpa [returnTime_def] using hyFP_max_lt
      fixed_y := by
        dsimp only [yFP] at hcong
        rw [← hcong.1, ← hret.1, hret_fix]
      fixed_A := fun s hs ↦ by
        obtain rfl : s = 0 := le_antisymm hs.2 (by simpa using hs.1)
        have h0 := hret.2 0 h0mem
        dsimp only [yFP] at hcong
        rw [hcong.2 0 h0mem, hret_fix, bwdLinearProfile_zero, hAu] at h0
        exact h0 }
  exact ⟨equidistCoords_existsUnique hN hR hβ hν hνβ, hcoord_eq, hstep_fix, hret_fix, hFP_ps⟩

/-- Any `IsPartSyncFixedPoint` of `uniformClusterDist N` at `τ = 0` whose repressor coordinates
have uniform equi-distributed spacing coincides with `equidistStateFP` under `(CONDORDER)`. -/
theorem lem_twoclust_i_partSyncFixedPoint_unique {N : ℕ} (hN : 2 ≤ N) {R β ν : ℝ}
    (hR : 0 < R) (hβ : 0 < β) (hν : 0 < ν) (hcond : condOrder R β ν)
    {y : Fin N → ℝ} {A : ℝ → ℝ}
    (hFP : IsPartSyncFixedPoint R β ν 0 (by omega : 0 < N) (uniformClusterDist N) y A)
    (hgap : ∀ i : Fin N, (hi : i.1 + 1 < N) → y i - y ⟨i.1 + 1, hi⟩ = (R + ν * A 0) / (N : ℝ)) :
    y = unpackClusterY (equidistStateFP N (by omega) R β ν) ∧
      A 0 = equidistActivatorFP N R β ν := by
  have hN_pos : 0 < N := by omega
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
  have hνβ := condOrder_lt_beta hR hβ hcond
  have h0mem : (0 : ℝ) ∈ Icc (-(0 : ℝ)) 0 := ⟨neg_zero.le, le_rfl⟩
  have hA0_pos : 0 < A 0 := hFP.A_pos hR hβ hν hνβ le_rfl hR 0 h0mem
  set Δ := (R + ν * A 0) / (N : ℝ)
  have hΔ_pos : 0 < Δ := div_pos (by positivity) (Nat.cast_pos.mpr hN_pos)
  have hy_form : ∀ k : Fin N, y k = (((N : ℝ) - 1 - (k.1 : ℝ)) / (N : ℝ)) * (R + ν * A 0) :=
    fun k ↦ by rw [equidist_y_formula_of_gaps hN hFP.last_zero hgap k]; ring
  have hy_last_2 : y ⟨N - 2, by omega⟩ = Δ := by
    rw [hy_form ⟨N - 2, by omega⟩, Nat.cast_sub hN, Nat.cast_ofNat]
    dsimp [Δ]; field_simp [hN0]; ring
  have hce : clusterExpand (uniformClusterDist N) y = y := clusterExpand_uniform_eq
  have htraj := isDFTrajectory_dfTraj (β := β) hN_pos hR hν.le le_rfl
    (x₀ := y) hFP.y_nonneg hFP.A_nonneg_init
  have hLipNN : Real.toNNReal (β * aMax R β ν) =
      ⟨β * aMax R β ν, mul_nonneg hβ.le (aMax_pos hR hνβ).le⟩ :=
    Real.toNNReal_of_nonneg (mul_nonneg hβ.le (aMax_pos hR hνβ).le)
  have hord := firingMap_order_preserved hN_pos hR hν hνβ hcond le_rfl htraj
    hFP.y_mem_box hFP.A_mem_box (hLipNN ▸ hFP.A_lip) hFP.last_zero
    (by rw [hFP.maxConc_eq]; simpa [returnTime_def] using hFP.max_lt_returnTime)
  have hA_Δ : dfTrajA R β ν 0 y A Δ = A 0 := by
    have hfixed := congrFun hFP.fixed_y ⟨N - 2, by omega⟩
    rw [returnMapClusterY_apply, returnMapTrajX_def, returnTime_def, clusterRep_uniform_eq, hce,
      neg_zero] at hfixed
    have h2 := hord.2.1 ⟨N - 2, by omega⟩
    rw [neg_zero, sub_zero, hy_last_2] at h2
    rw [h2] at hfixed
    have : ν * (dfTrajA R β ν 0 y A Δ - A 0) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hν.ne')
  have hΔ_le_rVal : Δ ≤ R + ν * A 0 := by
    dsimp [Δ]; exact div_le_self (by positivity) (by exact_mod_cast (by omega : 1 ≤ N))
  have hx_seg : ∀ t, 0 < t → t ≤ Δ → ∀ i : Fin N,
      dfTrajX R β ν 0 y A t i =
        if i.1 < N - 1 then y i - t else (R + ν * A 0) - t := fun t ht0 htΔ i ↦ by
    by_cases hi : i.1 < N - 1
    · have hle : t ≤ y i := by
        refine htΔ.trans ?_
        rw [← hy_last_2]
        exact hFP.strictAnti.antitone
          (show i ≤ ⟨N - 2, by omega⟩ from by change i.1 ≤ N - 2; omega)
      have hxb := htraj.x_before_first i t ht0.le hle
      simp only [hi, ↓reduceIte]; exact hxb
    · have hieq : i = ⟨N - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      have hF0 : firingSeq R ν 0 (y i) (dfTrajA R β ν 0 y A) 0 = 0 := by
        rw [firingSeq_zero, hieq, hFP.last_zero]
      have hF1 : firingSeq R ν 0 (y i) (dfTrajA R β ν 0 y A) 1 = R + ν * A 0 := by
        rw [firingSeq_succ, hF0, zero_add, sub_zero, htraj.init_A 0 h0mem]
      have hxb := htraj.x_between_firings i 0 t (by rwa [hF0])
        (by rw [hF1]; exact htΔ.trans hΔ_le_rVal)
      simp only [hi, ↓reduceIte]; rwa [hF1] at hxb
  have hmean_seg : ∀ t, 0 < t → t ≤ Δ →
      meanConc (dfTrajX R β ν 0 y A t) =
        meanConc y + (R + ν * A 0) / (N : ℝ) - t := fun t ht0 htΔ ↦ by
    rw [meanConc_def]
    have hsum : ∑ i : Fin N, dfTrajX R β ν 0 y A t i =
        (∑ i : Fin N, y i) + (R + ν * A 0) - (N : ℝ) * t := by
      have hterm : ∀ i : Fin N,
          dfTrajX R β ν 0 y A t i =
            (y i + if i = ⟨N - 1, by omega⟩ then R + ν * A 0 else 0) - t := fun i ↦ by
        rw [hx_seg t ht0 htΔ i]
        by_cases hi : i.1 < N - 1
        · have hne : i ≠ ⟨N - 1, by omega⟩ := fun h ↦ by
            have := congrArg Fin.val h; dsimp at this; omega
          simp [hi, hne]
        · have hieq : i = ⟨N - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          simp [hieq, hFP.last_zero]
      simp only [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    rw [hsum, meanConc_def]; field_simp [hN0]
  have hphi_eq : phiFlow β (fun s ↦ meanConc y + (R + ν * A 0) / (N : ℝ) - s) Δ (A 0) = A 0 := by
    have htraj_phi : dfTrajA R β ν 0 y A Δ =
        phiFlow β (fun s ↦ meanConc y + (R + ν * A 0) / (N : ℝ) - s) Δ (A 0) := by
      rw [htraj.evol_A Δ hΔ_pos.le, htraj.init_A 0 h0mem, phiFlow_def, phiFlow_def]
      congr 2; refine intervalIntegral.integral_congr_ae ?_
      have hae : ∀ᵐ (s : ℝ) ∂volume, s ≠ 0 :=
        ae_iff.mpr (by simp only [ne_eq, Decidable.not_not]; exact measure_singleton _)
      filter_upwards [hae] with s hs hsu
      rw [uIoc_of_le hΔ_pos.le] at hsu
      rw [hmean_seg s (lt_of_le_of_ne hsu.1.le (Ne.symm hs)) hsu.2]
    exact htraj_phi.symm.trans hA_Δ
  have heq_coords : IsEquidistCoords N hN R β ν 0 y (A 0) := by
    refine ⟨hFP.last_zero, ?_, ?_⟩
    · simpa [bwdAffineEval_zero_tau] using hgap
    · simpa [bwdAffineEval_zero_tau, hy_last_2, Δ] using hphi_eq
  exact equidistCoords_eq_equidistStateFP hN hR hβ hν hνβ hA0_pos.le heq_coords

/-! ### 2. Lemma 4.5(ii) (`TWOCLUST` (ii)) for General `N ≥ 2` Without `(CONDORDER)` -/

private theorem returnPhi_equidist_contraction_of_matrix {N : ℕ} (hN : 2 ≤ N)
    {R β ν : ℝ} (hR : 0 < R) (hβ : 0 < β) (hν : 0 < ν) (hνβ : ν < β)
    {P PInv : Matrix (Fin N) (Fin N) ℝ} {γ : ℝ}
    (hPPInv : P * PInv = 1) (hPInvP : PInv * P = 1) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hMbnd : ∀ v : Fin N → ℝ,
      ‖(PInv * (equidistJacobianM N hN R β ν ^ N) * P).mulVec v‖ ≤ γ * ‖v‖) :
    let hN_pos : 0 < N := by omega
    let c := uniformClusterDist N
    let uFP := equidistStateFP N hN_pos R β ν
    ∃ δ > 0, ∃ C > 0, ∃ θ ∈ Ioo (0 : ℝ) 1,
      ∀ u ∈ Metric.closedBall uFP δ, ∀ n : ℕ,
        ‖(returnPhi hN_pos c R β ν 0)^[n] u - uFP‖ ≤ C * θ ^ n * ‖u - uFP‖ := by
  intro hN_pos c uFP
  let Φ : (Fin N → ℝ) → (Fin N → ℝ) := returnPhi hN_pos c R β ν 0
  have hΦ_eq : Φ = (firingStepMap hN_pos c R β ν 0)^[N] :=
    funext fun u ↦ returnPhi_uniform_eq_iterate hN_pos (uniformClusterDist_sizes N) R β ν 0 u
  have hΦ_fd : HasFDerivAt Φ (matToCLM (equidistJacobianM N hN R β ν ^ N)) uFP := by
    rw [hΦ_eq]
    exact hasFDerivAt_iter_firingStepMap_equidist hN hN_pos (uniformClusterDist_sizes N)
      hR hβ hν hνβ N
  have hΦ_fix : Φ uFP = uFP := (lem_twoclust_i hN hR hβ hν hνβ).2.2.2.1
  let LP := matToCLM P
  let LPInv := matToCLM PInv
  have hLP_inv : ∀ w : Fin N → ℝ, LP (LPInv w) = w := fun w ↦ by
    simp [LP, LPInv, Matrix.mulVec_mulVec, hPPInv]
  have hInv_LP : ∀ w : Fin N → ℝ, LPInv (LP w) = w := fun w ↦ by
    simp [LP, LPInv, Matrix.mulVec_mulVec, hPInvP]
  let BP : ℝ := max ‖LP‖ 1
  let BInv : ℝ := max ‖LPInv‖ 1
  have hBP_pos : 0 < BP := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hBInv_pos : 0 < BInv := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hnorm_P : ∀ w : Fin N → ℝ, ‖LP w‖ ≤ BP * ‖w‖ := fun w ↦
    (LP.le_opNorm w).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg w))
  have hnorm_Inv : ∀ w : Fin N → ℝ, ‖LPInv w‖ ≤ BInv * ‖w‖ := fun w ↦
    (LPInv.le_opNorm w).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg w))
  have hnorm_sub_le : ∀ w : Fin N → ℝ, ‖w‖ ≤ BP * ‖LPInv w‖ := fun w ↦ by
    simpa [hLP_inv w] using hnorm_P (LPInv w)
  let LM := matToCLM (equidistJacobianM N hN R β ν ^ N)
  have hLM_conj : ∀ w : Fin N → ℝ,
      LPInv (LM w) = (PInv * (equidistJacobianM N hN R β ν ^ N) * P).mulVec (LPInv w) := fun w ↦ by
    simp only [LPInv, LM, matToCLM_apply]
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have heq : P.mulVec (PInv.mulVec w) = w := by
      rw [Matrix.mulVec_mulVec, hPPInv, Matrix.one_mulVec]
    rw [heq]
  let η : ℝ := (1 - γ) / (2 * BP * BInv)
  have hη_pos : 0 < η := div_pos (sub_pos.mpr hγ1) (by positivity)
  have hlo := hΦ_fd.isLittleO
  rw [Asymptotics.isLittleO_iff] at hlo
  obtain ⟨δ₁, hδ₁_pos, hball⟩ := Metric.mem_nhds_iff.mp (hlo hη_pos)
  let θ : ℝ := (1 + γ) / 2
  have hθ_mem : θ ∈ Ioo (0 : ℝ) 1 := ⟨by dsimp [θ]; linarith, by dsimp [θ]; linarith⟩
  let C : ℝ := BP * BInv
  have hC_ge : 1 ≤ C := one_le_mul_of_one_le_of_one_le (le_max_right _ _) (le_max_right _ _)
  let δ : ℝ := δ₁ / (2 * C)
  have hδ_pos : 0 < δ := div_pos hδ₁_pos (by positivity)
  have hstep : ∀ u : Fin N → ℝ, ‖u - uFP‖ < δ₁ →
      ‖LPInv (Φ u - uFP)‖ ≤ θ * ‖LPInv (u - uFP)‖ := fun u hu ↦ by
    have hu_ball : u ∈ Metric.ball uFP δ₁ := by rwa [Metric.mem_ball, dist_eq_norm]
    have hrem := hball hu_ball
    rw [hΦ_fix] at hrem
    have hdecomp : LPInv (Φ u - uFP) =
        LPInv (LM (u - uFP)) + LPInv ((Φ u - uFP) - LM (u - uFP)) := by
      rw [← map_add]; congr 1; abel
    have h1 : ‖LPInv (LM (u - uFP))‖ ≤ γ * ‖LPInv (u - uFP)‖ := by
      rw [hLM_conj (u - uFP)]; exact hMbnd (LPInv (u - uFP))
    have h2 : ‖LPInv ((Φ u - uFP) - LM (u - uFP))‖ ≤ ((1 - γ) / 2) * ‖LPInv (u - uFP)‖ := by
      calc ‖LPInv ((Φ u - uFP) - LM (u - uFP))‖
          ≤ BInv * ‖(Φ u - uFP) - LM (u - uFP)‖ := hnorm_Inv _
        _ ≤ BInv * (η * ‖u - uFP‖) := mul_le_mul_of_nonneg_left hrem hBInv_pos.le
        _ ≤ BInv * (η * (BP * ‖LPInv (u - uFP)‖)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hnorm_sub_le _) hη_pos.le)
              hBInv_pos.le
        _ = ((1 - γ) / 2) * ‖LPInv (u - uFP)‖ := by
            dsimp [η]; field_simp [hBP_pos.ne', hBInv_pos.ne']
    have htri := (norm_add_le _ _).trans (add_le_add h1 h2)
    rw [← hdecomp] at htri
    exact htri.trans_eq (by dsimp [θ]; ring)
  refine ⟨δ, hδ_pos, C, by positivity, θ, hθ_mem, fun u hu n ↦ ?_⟩
  have hu_le : ‖u - uFP‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu
  have hind : ∀ m : ℕ, ‖LPInv (Φ^[m] u - uFP)‖ ≤ θ ^ m * ‖LPInv (u - uFP)‖ ∧
      ‖Φ^[m] u - uFP‖ < δ₁ := by
    intro m; induction m with
    | zero =>
      refine ⟨by simp, hu_le.trans_lt ?_⟩
      dsimp [δ]
      exact (div_lt_self hδ₁_pos (by linarith))
    | succ m ih =>
      have h1 : ‖LPInv (Φ^[m + 1] u - uFP)‖ ≤ θ ^ (m + 1) * ‖LPInv (u - uFP)‖ := by
        rw [Function.iterate_succ_apply']
        calc ‖LPInv (Φ (Φ^[m] u) - uFP)‖
            ≤ θ * ‖LPInv (Φ^[m] u - uFP)‖ := hstep _ ih.2
          _ ≤ θ * (θ ^ m * ‖LPInv (u - uFP)‖) := mul_le_mul_of_nonneg_left ih.1 hθ_mem.1.le
          _ = θ ^ (m + 1) * ‖LPInv (u - uFP)‖ := by ring
      have h2 : ‖Φ^[m + 1] u - uFP‖ < δ₁ := by
        calc ‖Φ^[m + 1] u - uFP‖
            ≤ BP * ‖LPInv (Φ^[m + 1] u - uFP)‖ := hnorm_sub_le _
          _ ≤ BP * (θ ^ (m + 1) * ‖LPInv (u - uFP)‖) :=
              mul_le_mul_of_nonneg_left h1 hBP_pos.le
          _ ≤ BP * (1 * (BInv * ‖u - uFP‖)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul (pow_le_one₀ hθ_mem.1.le hθ_mem.2.le) (hnorm_Inv _)
                  (norm_nonneg _) zero_le_one)
                hBP_pos.le
          _ ≤ C * δ := by
              dsimp [C]; rw [one_mul, ← mul_assoc]
              exact mul_le_mul_of_nonneg_left hu_le (by positivity)
          _ < δ₁ := by
              have hdiv : C * (δ₁ / (2 * C)) = δ₁ / 2 := by
                field_simp [show C ≠ 0 by linarith]
              linarith
      exact ⟨h1, h2⟩
  calc ‖Φ^[n] u - uFP‖
      ≤ BP * ‖LPInv (Φ^[n] u - uFP)‖ := hnorm_sub_le _
    _ ≤ BP * (θ ^ n * ‖LPInv (u - uFP)‖) := mul_le_mul_of_nonneg_left (hind n).1 hBP_pos.le
    _ ≤ BP * (θ ^ n * (BInv * ‖u - uFP‖)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hnorm_Inv _) (pow_nonneg hθ_mem.1.le n)) hBP_pos.le
    _ = C * θ ^ n * ‖u - uFP‖ := by dsimp [C]; ring

private theorem equidist_eventually_returnPhi_eq_returnMapCluster {N : ℕ} (hN : 2 ≤ N)
    {R β ν : ℝ} (hR : 0 < R) (hβ : 0 < β) (hν : 0 < ν) (hνβ : ν < β) :
    let hN_pos : 0 < N := by omega
    let c := uniformClusterDist N
    let uFP := equidistStateFP N hN_pos R β ν
    ∃ δ₀ > 0, ∀ u ∈ Metric.ball uFP δ₀,
      StrictAnti (unpackClusterY u) ∧
      0 < unpackClusterA hN_pos u ∧
      (∀ k, 0 ≤ unpackClusterY u k) ∧
      unpackClusterY (returnPhi hN_pos c R β ν 0 u) =
        returnMapClusterY c R β ν 0 (unpackClusterY u)
          (bwdLinearProfile β (clusterExpand c (unpackClusterY u)) (unpackClusterA hN_pos u)) ∧
      returnMapClusterA c R β ν 0 (unpackClusterY u)
        (bwdLinearProfile β (clusterExpand c (unpackClusterY u)) (unpackClusterA hN_pos u)) 0 =
        unpackClusterA hN_pos (returnPhi hN_pos c R β ν 0 u) := by
  intro hN_pos c uFP
  obtain ⟨_, _, hstep_fix, _, hFP⟩ := lem_twoclust_i hN hR hβ hν hνβ
  have hA0_pos : 0 < equidistActivatorFP N R β ν := equidistActivatorFP_pos hN hR hν hνβ
  have hAu : unpackClusterA hN_pos uFP = equidistActivatorFP N R β ν :=
    unpackClusterA_equidistStateFP N hN_pos R β ν
  have hyu : unpackClusterY uFP = unpackClusterY uFP := rfl
  have hstep_ev : ∀ m : Fin N, ∀ᶠ u : Fin N → ℝ in 𝓝 uFP,
      let u_m := clusterReturnPhi hN_pos c R β ν m.1 (0, u)
      StrictAnti (unpackClusterY u_m) ∧
      0 < unpackClusterA hN_pos u_m ∧
      unpackClusterY u_m ⟨0, hN_pos⟩ < R + ν * unpackClusterA hN_pos u_m := by
    intro m
    have hum : clusterReturnPhi hN_pos c R β ν m.1 (0, uFP) = uFP := by
      rw [clusterReturnPhi_uniform_eq_iterate hN_pos (uniformClusterDist_sizes N)]
      exact Function.IsFixedPt.iterate hstep_fix m.1
    have hΦ_cont : Continuous (fun u : Fin N → ℝ ↦ clusterReturnPhi hN_pos c R β ν m.1 (0, u)) :=
      (contDiff_clusterReturnPhi hN_pos c R β ν m.1).continuous.comp
        (continuous_const.prodMk continuous_id)
    have hcoord_cont : ∀ k : Fin N,
        Continuous (fun u : Fin N → ℝ ↦ clusterReturnPhi hN_pos c R β ν m.1 (0, u) k) :=
      fun k ↦ (continuous_apply k).comp hΦ_cont
    have hy_cont : ∀ k : Fin N,
        Continuous (fun u : Fin N → ℝ ↦
          unpackClusterY (clusterReturnPhi hN_pos c R β ν m.1 (0, u)) k) := fun k ↦ by
      by_cases hk : k.1 < N - 1
      · simpa [unpackClusterY_apply, hk] using hcoord_cont k
      · simpa [unpackClusterY_apply, hk] using continuous_const
    have hA_cont : Continuous (fun u : Fin N → ℝ ↦
        unpackClusterA hN_pos (clusterReturnPhi hN_pos c R β ν m.1 (0, u))) := by
      simp_rw [unpackClusterA_def]
      exact hcoord_cont ⟨N - 1, Nat.sub_lt hN_pos Nat.one_pos⟩
    have hev_anti : ∀ᶠ u : Fin N → ℝ in 𝓝 uFP,
        StrictAnti (unpackClusterY (clusterReturnPhi hN_pos c R β ν m.1 (0, u))) := by
      have hpair : ∀ q : Fin N × Fin N, ∀ᶠ u : Fin N → ℝ in 𝓝 uFP,
          q.1 < q.2 →
            unpackClusterY (clusterReturnPhi hN_pos c R β ν m.1 (0, u)) q.2 <
              unpackClusterY (clusterReturnPhi hN_pos c R β ν m.1 (0, u)) q.1 := by
        intro q; by_cases hlt : q.1 < q.2
        · have h0 : unpackClusterY (clusterReturnPhi hN_pos c R β ν m.1 (0, uFP)) q.2 <
              unpackClusterY (clusterReturnPhi hN_pos c R β ν m.1 (0, uFP)) q.1 := by
            rw [hum]; exact hFP.strictAnti hlt
          filter_upwards [(hy_cont q.2).continuousAt.eventually_lt (hy_cont q.1).continuousAt h0]
            with u hu _ using hu
        · exact Eventually.of_forall fun _ h ↦ absurd h hlt
      filter_upwards [eventually_all.mpr hpair] with u hu a b hab using hu (a, b) hab
    have hev_A : ∀ᶠ u : Fin N → ℝ in 𝓝 uFP,
        0 < unpackClusterA hN_pos (clusterReturnPhi hN_pos c R β ν m.1 (0, u)) := by
      have h0 : 0 < unpackClusterA hN_pos (clusterReturnPhi hN_pos c R β ν m.1 (0, uFP)) := by
        rw [hum, hAu]; exact hA0_pos
      exact continuousAt_const.eventually_lt hA_cont.continuousAt h0
    have hev_max : ∀ᶠ u : Fin N → ℝ in 𝓝 uFP,
        unpackClusterY (clusterReturnPhi hN_pos c R β ν m.1 (0, u)) ⟨0, hN_pos⟩ <
          R + ν * unpackClusterA hN_pos (clusterReturnPhi hN_pos c R β ν m.1 (0, u)) := by
      have h0 : unpackClusterY (clusterReturnPhi hN_pos c R β ν m.1 (0, uFP)) ⟨0, hN_pos⟩ <
          R + ν * unpackClusterA hN_pos (clusterReturnPhi hN_pos c R β ν m.1 (0, uFP)) := by
        rw [hum, hAu]; have h := hFP.max_lt_returnTime; rw [returnTime_def] at h; exact h
      exact (hy_cont ⟨0, hN_pos⟩).continuousAt.eventually_lt
        (continuous_const.add (continuous_const.mul hA_cont)).continuousAt h0
    filter_upwards [hev_anti, hev_A, hev_max] with u h1 h2 h3 using ⟨h1, h2, h3⟩
  obtain ⟨δ₀, hδ₀_pos, hball⟩ := Metric.mem_nhds_iff.mp (eventually_all.mpr hstep_ev)
  refine ⟨δ₀, hδ₀_pos, fun u hu ↦ ?_⟩
  have hp := hball hu
  have hvalid : ∀ m < N,
      let u_m := clusterReturnPhi hN_pos c R β ν m (0, u)
      let c_m := rotateDistPow hN_pos c m
      StrictAnti (unpackClusterY u_m) ∧
      (∀ s ∈ Icc (-(0 : ℝ)) 0,
        0 ≤ bwdLinearProfile β (clusterExpand c_m (unpackClusterY u_m)) (unpackClusterA hN_pos u_m)
          s) ∧
      unpackClusterY u_m ⟨0, hN_pos⟩ <
        R + ν * bwdAffineEval β (clusterPrefixMean hN_pos c_m u_m) 0 (unpackClusterA hN_pos u_m) ∧
      0 ≤ firingStepTime hN_pos c_m R β ν 0 u_m := fun m hm ↦ by
    obtain ⟨hm_anti, hm_A, hm_max⟩ := hp ⟨m, hm⟩
    refine ⟨hm_anti, fun s hs ↦ ?_, ?_, ?_⟩
    · obtain rfl : s = 0 := le_antisymm hs.2 (by simpa using hs.1)
      rw [bwdLinearProfile_zero]; exact hm_A.le
    · simpa [bwdAffineEval_zero_tau] using hm_max
    · rw [firingStepTime_of_two_le hN_pos hN]
      have hlt := hm_anti (show (⟨N - 2, by omega⟩ : Fin N) < ⟨N - 1, by omega⟩ by
        change N - 2 < N - 1; omega)
      rw [unpackClusterY_last hN_pos] at hlt
      simpa [unpackClusterY_apply, show N - 2 < N - 1 by omega] using hlt.le
  have hret := returnPhi_eq_returnMapCluster hN_pos c hR hβ hν.le le_rfl (u := u) hvalid
  have h0mem : (0 : ℝ) ∈ Icc (-(0 : ℝ)) 0 := ⟨neg_zero.le, le_rfl⟩
  have hretA0 := hret.2 0 h0mem
  rw [bwdLinearProfile_zero] at hretA0
  have h0 := hp ⟨0, hN_pos⟩
  rw [clusterReturnPhi_zero] at h0
  refine ⟨h0.1, h0.2.1, fun k ↦ ?_, hret.1, hretA0⟩
  have hle := h0.1.antitone (show k ≤ ⟨N - 1, Nat.sub_lt hN_pos Nat.one_pos⟩ from by
    change k.1 ≤ N - 1; omega)
  simpa using hle

private theorem equidist_returnMapClusterIter_eq_returnPhi {N : ℕ} (hN_pos : 0 < N)
    (c : ClusterDist N N) {R β ν : ℝ} (hR : 0 < R) (hν : 0 < ν)
    {U : Set (Fin N → ℝ)} (hU : ∀ u ∈ U,
      unpackClusterY (returnPhi hN_pos c R β ν 0 u) =
        returnMapClusterY c R β ν 0 (unpackClusterY u)
          (bwdLinearProfile β (clusterExpand c (unpackClusterY u)) (unpackClusterA hN_pos u)) ∧
      returnMapClusterA c R β ν 0 (unpackClusterY u)
        (bwdLinearProfile β (clusterExpand c (unpackClusterY u)) (unpackClusterA hN_pos u)) 0 =
        unpackClusterA hN_pos (returnPhi hN_pos c R β ν 0 u))
    {u : Fin N → ℝ} {A_init : ℝ → ℝ} (hA0_eq : A_init 0 = unpackClusterA hN_pos u)
    {n : ℕ} (horb : ∀ j < n, (returnPhi hN_pos c R β ν 0)^[j] u ∈ U)
    (horb_A : ∀ j < n, 0 ≤ unpackClusterA hN_pos ((returnPhi hN_pos c R β ν 0)^[j] u))
    (horb_y : ∀ j < n, ∀ k, 0 ≤ unpackClusterY ((returnPhi hN_pos c R β ν 0)^[j] u) k) :
    (returnMapClusterIter c R β ν 0 n (unpackClusterY u, A_init)).1 =
        unpackClusterY ((returnPhi hN_pos c R β ν 0)^[n] u) ∧
      (returnMapClusterIter c R β ν 0 n (unpackClusterY u, A_init)).2 0 =
        unpackClusterA hN_pos ((returnPhi hN_pos c R β ν 0)^[n] u) := by
  induction n with
  | zero =>
    rw [returnMapClusterIter_zero, Function.iterate_zero_apply]; exact ⟨rfl, hA0_eq⟩
  | succ n ih =>
    obtain ⟨ihy, ihA⟩ := ih (fun j hj ↦ horb j (by omega)) (fun j hj ↦ horb_A j (by omega))
      (fun j hj ↦ horb_y j (by omega))
    let pₙ := returnMapClusterIter c R β ν 0 n (unpackClusterY u, A_init)
    let uₙ := (returnPhi hN_pos c R β ν 0)^[n] u
    let bₙ := bwdLinearProfile β (clusterExpand c (unpackClusterY uₙ)) (unpackClusterA hN_pos uₙ)
    have h0mem : (0 : ℝ) ∈ Icc (-(0 : ℝ)) 0 := ⟨neg_zero.le, le_rfl⟩
    have hbₙ_eq : ∀ s ∈ Icc (-(0 : ℝ)) 0, pₙ.2 s = bₙ s := fun s hs ↦ by
      obtain rfl : s = 0 := le_antisymm hs.2 (by simpa using hs.1)
      rw [ihA]; dsimp [bₙ, uₙ]; rw [bwdLinearProfile_zero]
    have hyn_nn : ∀ k, 0 ≤ pₙ.1 k := ihy ▸ horb_y n (Nat.lt_succ_self n)
    have hAn_nn : ∀ s ∈ Icc (-(0 : ℝ)) 0, 0 ≤ pₙ.2 s := fun s hs ↦ by
      obtain rfl : s = 0 := le_antisymm hs.2 (by simpa using hs.1)
      rw [ihA]; exact horb_A n (Nat.lt_succ_self n)
    have hcong := returnMapCluster_congr_A hN_pos R β ν 0 hR hν.le le_rfl c hyn_nn hAn_nn hbₙ_eq
    have hstep := hU uₙ (horb n (Nat.lt_succ_self n))
    rw [returnMapClusterIter_succ, Function.iterate_succ_apply']
    refine ⟨?_, ?_⟩
    · dsimp only; rw [hcong.1, ihy, ← hstep.1]
    · dsimp only; rw [hcong.2 0 h0mem, ihy, hstep.2]

private theorem isExpStableInSubspace_equidist_of_contraction {N : ℕ} (hN : 2 ≤ N)
    {R β ν : ℝ} (hR : 0 < R) (hβ : 0 < β) (hν : 0 < ν) (hνβ : ν < β)
    {P PInv : Matrix (Fin N) (Fin N) ℝ} {γ : ℝ}
    (hPPInv : P * PInv = 1) (hPInvP : PInv * P = 1) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hMbnd : ∀ v : Fin N → ℝ,
      ‖(PInv * (equidistJacobianM N hN R β ν ^ N) * P).mulVec v‖ ≤ γ * ‖v‖) :
    let hN_pos : 0 < N := by omega
    let c := uniformClusterDist N
    let uFP := equidistStateFP N hN_pos R β ν
    IsExpStableInSubspace R β ν 0 hN_pos c (unpackClusterY uFP)
      (fun _ ↦ equidistActivatorFP N R β ν) := by
  intro hN_pos c uFP
  set yFP := unpackClusterY uFP
  set A_FP := equidistActivatorFP N R β ν
  set AFP : ℝ → ℝ := fun _ ↦ A_FP
  have hAu : unpackClusterA hN_pos uFP = A_FP := unpackClusterA_equidistStateFP N hN_pos R β ν
  have hFP_pack : packClusterState hN_pos yFP (AFP 0) = uFP := by
    dsimp [AFP, yFP]; rw [← hAu, packClusterState_unpack]
  obtain ⟨δ, hδ_pos, C, hC_pos, θ, hθ, hcontr⟩ :=
    returnPhi_equidist_contraction_of_matrix hN hR hβ hν hνβ hPPInv hPInvP hγ0 hγ1 hMbnd
  obtain ⟨δ₀, hδ₀_pos, hball⟩ := equidist_eventually_returnPhi_eq_returnMapCluster hN hR hβ hν hνβ
  let C' := max C 1
  have hC'_pos : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let ε₀ : ℝ := min δ (δ₀ / (2 * C'))
  refine (isExpStableInSubspace_iff hN_pos c yFP AFP).mpr ⟨ε₀, by positivity, C, hC_pos, θ, hθ, ?_⟩
  intro ε hε y A_init hlast hy hA _ hdist n
  let u := packClusterState hN_pos y (A_init 0)
  have hnorm_u : ‖u - uFP‖ ≤ ε := by
    rw [← hFP_pack]; dsimp only [u]
    rw [norm_sub_packClusterState hN_pos y yFP, ← supNormShiftDiff_zero_tau A_init AFP]
    exact hdist
  have hu_mem : u ∈ Metric.closedBall uFP δ := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact hnorm_u.trans (hε.2.le.trans (min_le_left _ _))
  have hmem_all : ∀ j : ℕ, (returnPhi hN_pos c R β ν 0)^[j] u ∈ Metric.ball uFP δ₀ := fun j ↦ by
    rw [Metric.mem_ball, dist_eq_norm]
    have hj := hcontr u hu_mem j
    have hC' : C * θ ^ j * ‖u - uFP‖ ≤ C' * 1 * (δ₀ / (2 * C')) :=
      mul_le_mul (mul_le_mul (le_max_left _ _) (pow_le_one₀ hθ.1.le hθ.2.le)
          (pow_nonneg hθ.1.le j) hC'_pos.le)
        (hnorm_u.trans (hε.2.le.trans (min_le_right _ _))) (norm_nonneg _)
        (mul_nonneg hC'_pos.le zero_le_one)
    have h2 : C' * 1 * (δ₀ / (2 * C')) = δ₀ / 2 := by field_simp [hC'_pos.ne']
    linarith
  have heq := equidist_returnMapClusterIter_eq_returnPhi hN_pos c hR hν
    (U := Metric.ball uFP δ₀) (fun v hv ↦ (hball v hv).2.2.2) (A_init := A_init) (u := u) (n := n)
    (by dsimp [u]; rw [unpackClusterA_packClusterState])
    (fun j _ ↦ hmem_all j) (fun j _ ↦ (hball _ (hmem_all j)).2.1.le)
    (fun j _ ↦ (hball _ (hmem_all j)).2.2.1)
  have hyn : (returnMapClusterIter c R β ν 0 n (y, A_init)).1 =
      unpackClusterY ((returnPhi hN_pos c R β ν 0)^[n] u) := by
    have h1 := heq.1; dsimp only [u] at h1
    rwa [unpackClusterY_packClusterState hN_pos hlast] at h1
  have hAn : (returnMapClusterIter c R β ν 0 n (y, A_init)).2 0 =
      unpackClusterA hN_pos ((returnPhi hN_pos c R β ν 0)^[n] u) := by
    have h2 := heq.2; dsimp only [u] at h2
    rwa [unpackClusterY_packClusterState hN_pos hlast] at h2
  rw [supNormShiftDiff_zero_tau, hyn, hAn, ← norm_sub_pack_left hN_pos _ yFP (AFP 0), hFP_pack]
  exact (hcontr u hu_mem n).trans
    (mul_le_mul_of_nonneg_left hnorm_u (mul_nonneg hC_pos.le (pow_nonneg hθ.1.le n)))

/-- Canonical threshold `β_N > ν` above which the equi-distributed `N`-cluster fixed point is
exponentially stable in its proper partially synchronized subspace at `τ = 0` (Lemma 4.5(ii)). -/
noncomputable def equidistBetaThreshold (N : ℕ) (hN : 2 ≤ N) (R ν : ℝ) : ℝ :=
  Classical.epsilon fun β_N : ℝ ↦
    ν < β_N ∧
      ∀ β > β_N,
        let hN_pos : 0 < N := by omega
        let c := uniformClusterDist N
        let uFP := equidistStateFP N hN_pos R β ν
        IsExpStableInSubspace R β ν 0 hN_pos c (unpackClusterY uFP)
          (fun _ ↦ equidistActivatorFP N R β ν)

private theorem exists_beta_equidist_stable {N : ℕ} (hN : 2 ≤ N) {R ν : ℝ}
    (hR : 0 < R) (hν : 0 < ν) :
    ∃ β_N > ν, ∀ β > β_N,
      let hN_pos : 0 < N := by omega
      let c := uniformClusterDist N
      let uFP := equidistStateFP N hN_pos R β ν
      IsExpStableInSubspace R β ν 0 hN_pos c (unpackClusterY uFP)
        (fun _ ↦ equidistActivatorFP N R β ν) := by
  obtain ⟨β_N, hβ_N, hM⟩ := exists_beta_equidistJacobian_pow_contraction hN hR hν
  refine ⟨β_N, hβ_N, fun β hβ_gt ↦ ?_⟩
  obtain ⟨P, PInv, γ, hPPInv, hPInvP, hγ0, hγ1, hMbnd⟩ := hM β hβ_gt
  have hνβ : ν < β := hβ_N.trans hβ_gt
  exact isExpStableInSubspace_equidist_of_contraction hN hR (hν.trans hνβ) hν hνβ
    hPPInv hPInvP hγ0 hγ1 hMbnd

theorem equidistBetaThreshold_spec {N : ℕ} (hN : 2 ≤ N) {R ν : ℝ} (hR : 0 < R) (hν : 0 < ν) :
    ν < equidistBetaThreshold N hN R ν ∧
      ∀ β > equidistBetaThreshold N hN R ν,
        let hN_pos : 0 < N := by omega
        let c := uniformClusterDist N
        let uFP := equidistStateFP N hN_pos R β ν
        IsExpStableInSubspace R β ν 0 hN_pos c (unpackClusterY uFP)
          (fun _ ↦ equidistActivatorFP N R β ν) :=
  Classical.epsilon_spec (exists_beta_equidist_stable hN hR hν)

theorem equidistBetaThreshold_gt_nu {N : ℕ} (hN : 2 ≤ N) {R ν : ℝ} (hR : 0 < R) (hν : 0 < ν) :
    ν < equidistBetaThreshold N hN R ν := (equidistBetaThreshold_spec hN hR hν).1

theorem equidistBetaThreshold_pos {N : ℕ} (hN : 2 ≤ N) {R ν : ℝ} (hR : 0 < R) (hν : 0 < ν) :
    0 < equidistBetaThreshold N hN R ν :=
  hν.trans (equidistBetaThreshold_gt_nu hN hR hν)

/-- **Lemma 4.5(ii) (`TWOCLUST` (ii)), generalized to all `N ≥ 2`** (without requiring
`(CONDORDER)`): for every `N ≥ 2`, `R > 0`, `ν > 0`, and every `β > equidistBetaThreshold N hN R ν`,
the equi-distributed fixed point is exponentially stable inside its proper partially synchronized
subspace at `τ = 0`. -/
theorem lem_twoclust_ii_general {N : ℕ} (hN : 2 ≤ N) {R ν : ℝ} (hR : 0 < R) (hν : 0 < ν) :
    ∀ β > equidistBetaThreshold N hN R ν,
      let hN_pos : 0 < N := by omega
      let c := uniformClusterDist N
      let uFP := equidistStateFP N hN_pos R β ν
      IsExpStableInSubspace R β ν 0 hN_pos c (unpackClusterY uFP)
        (fun _ ↦ equidistActivatorFP N R β ν) :=
  (equidistBetaThreshold_spec hN hR hν).2

/-- **Lemma 4.5 (`TWOCLUST`)** for `N ∈ {2, 3, 4, 5}` (without requiring `(CONDORDER)`). -/
theorem lem_twoclust {N : ℕ} (hN_mem : N ∈ ({2, 3, 4, 5} : Set ℕ)) {R ν : ℝ}
    (hR : 0 < R) (hν : 0 < ν) :
    have hN : 2 ≤ N := by
      rcases hN_mem with rfl | rfl | rfl | rfl <;> omega
    let hN_pos : 0 < N := by omega
    let c := uniformClusterDist N
    (∀ β > ν,
      (∃! p : (Fin N → ℝ) × ℝ, 0 ≤ p.2 ∧ IsEquidistCoords N hN R β ν 0 p.1 p.2) ∧
        IsPartSyncFixedPoint R β ν 0 hN_pos c (unpackClusterY (equidistStateFP N hN_pos R β ν))
          (fun _ ↦ equidistActivatorFP N R β ν)) ∧
      (0 < equidistBetaThreshold N hN R ν ∧
        ∀ β > equidistBetaThreshold N hN R ν,
          IsExpStableInSubspace R β ν 0 hN_pos c (unpackClusterY (equidistStateFP N hN_pos R β ν))
            (fun _ ↦ equidistActivatorFP N R β ν)) := by
  have hN : 2 ≤ N := by rcases hN_mem with rfl | rfl | rfl | rfl <;> omega
  refine ⟨fun β hνβ ↦ ⟨(lem_twoclust_i hN hR (hν.trans hνβ) hν hνβ).1,
      (lem_twoclust_i hN hR (hν.trans hνβ) hν hνβ).2.2.2.2⟩,
    equidistBetaThreshold_pos hN hR hν, lem_twoclust_ii_general hN hR hν⟩

/-! ### 3. Corollary 4.6 and Equi-Distributed Continuation for `τ > 0` -/

/-- **Corollary 4.6 (generalized to all `N ≥ 2`)**, including the continuation equi-distribution
remark (Section 4.5, line 705): assuming `(CONDORDER)` and `β > equidistBetaThreshold N hN R ν`:
1. There exists `q_N ≥ 1` such that at `τ = 0`, for all `q > q_N`, the scaled equi-distributed
   fixed point is unstable under cluster-smearing perturbations at every firing phase `m : Fin N`.
2. There exist `τ_N ∈ (0, R]` and a smooth curve `uCont` (`uCont 0 = equidistStateFP`,
   `ContDiffAt ℝ ⊤ uCont 0`) such that for all `τ ∈ (0, τ_N)` and all `q ≥ 1`, `uCont τ` is the
   locally unique fixed point of `returnPhi`, satisfies `IsEquidistCoords` (`firingStepMap` fixed
   point with uniform repressor gaps `(R + ν * ACont (-τ)) / N`), and yields an
   `IsPartSyncFixedPoint`, `IsExpStableInSubspace`, and `IsExpStableSmearing` orbit for
   `clusterScale (uniformClusterDist N) q hq` at every firing phase `m : Fin N`. -/
theorem cor_equidist_stabpartsync_general {N : ℕ} (hN : 2 ≤ N) {R β ν : ℝ}
    (hR : 0 < R) (hν : 0 < ν) (hβ_gt : equidistBetaThreshold N hN R ν < β)
    (hcond : condOrder R β ν) :
    let hN_pos : 0 < N := by omega
    let c := uniformClusterDist N
    let uFP := equidistStateFP N hN_pos R β ν
    let yFP := unpackClusterY uFP
    let AFP : ℝ → ℝ := fun _ ↦ equidistActivatorFP N R β ν
    (∃ q_N : ℕ, 1 ≤ q_N ∧ ∀ q : ℕ, q_N < q → ∀ (hq : 0 < q),
      (IsLyapunovUnstableSmearing R β ν 0 hN_pos (clusterScale c q hq) yFP AFP ∧
        ¬ IsExpStableSmearing R β ν 0 hN_pos (clusterScale c q hq) yFP AFP) ∧
      ∀ m : Fin N,
        let u_m := clusterReturnPhi hN_pos c R β ν m.1 (0, uFP)
        IsLyapunovUnstableSmearing R β ν 0 hN_pos (clusterScale c q hq)
          (unpackClusterY u_m) (fun _ ↦ AFP 0) ∧
        ¬ IsExpStableSmearing R β ν 0 hN_pos (clusterScale c q hq)
          (unpackClusterY u_m) (fun _ ↦ AFP 0)) ∧
    (∃ (τ_N : ℝ) (uCont : ℝ → (Fin N → ℝ)),
      0 < τ_N ∧ τ_N ≤ R ∧ uCont 0 = uFP ∧ ContDiffAt ℝ ⊤ uCont 0 ∧
      ∃ r_uniq > 0, ∀ τ ∈ Ioo 0 τ_N,
        returnPhi hN_pos c R β ν τ (uCont τ) = uCont τ ∧
        firingStepMap hN_pos c R β ν τ (uCont τ) = uCont τ ∧
        (∀ w ∈ Metric.closedBall uFP r_uniq,
          returnPhi hN_pos c R β ν τ w = w ↔ w = uCont τ) ∧
        (let yCont := unpackClusterY (uCont τ)
         let ACont := bwdLinearProfile β (clusterExpand c yCont) (unpackClusterA hN_pos (uCont τ))
         IsEquidistCoords N hN R β ν τ yCont (ACont 0) ∧
         ∀ i : Fin N, (hi : i.1 + 1 < N) →
           yCont i - yCont ⟨i.1 + 1, hi⟩ = (R + ν * ACont (-τ)) / (N : ℝ)) ∧
        ∀ (q : ℕ) (hq : 0 < q),
          let yCont := unpackClusterY (uCont τ)
          let ACont := bwdLinearProfile β (clusterExpand c yCont) (unpackClusterA hN_pos (uCont τ))
          IsPartSyncFixedPoint R β ν τ hN_pos (clusterScale c q hq) yCont ACont ∧
          IsExpStableInSubspace R β ν τ hN_pos (clusterScale c q hq) yCont ACont ∧
          IsExpStableSmearing R β ν τ hN_pos (clusterScale c q hq) yCont ACont ∧
          ∀ m : Fin N,
            let u_m := clusterReturnPhi hN_pos c R β ν m.1 (τ, uCont τ)
            let y_m := unpackClusterY u_m
            let A_m := bwdLinearProfile β (clusterExpand c y_m) (unpackClusterA hN_pos u_m)
            returnPhi hN_pos c R β ν τ u_m = u_m ∧
            IsPartSyncFixedPoint R β ν τ hN_pos (clusterScale c q hq) y_m A_m ∧
            IsExpStableInSubspace R β ν τ hN_pos (clusterScale c q hq) y_m A_m ∧
            IsExpStableSmearing R β ν τ hN_pos (clusterScale c q hq) y_m A_m) := by
  intro hN_pos c uFP yFP AFP
  have hνβ : ν < β := (equidistBetaThreshold_gt_nu hN hR hν).trans hβ_gt
  have hβ_pos : 0 < β := hν.trans hνβ
  obtain ⟨_, _, hstep_fix, _, hFP⟩ := lem_twoclust_i hN hR hβ_pos hν hνβ
  have hexp := lem_twoclust_ii_general hN hR hν β hβ_gt
  have hAu : unpackClusterA hN_pos uFP = AFP 0 := unpackClusterA_equidistStateFP N hN_pos R β ν
  have hpack : packClusterState hN_pos yFP (AFP 0) = uFP := by
    dsimp [yFP]; rw [← hAu, packClusterState_unpack]
  have hthm := thm_stabpartsync hR hβ_pos hν hcond hN_pos c yFP AFP hFP hexp
  dsimp only at hthm
  rw [hpack] at hthm
  obtain ⟨⟨q_N, hq_N, hq_inst⟩, ⟨τ₀, uCont, hτ₀_pos, hτ₀_R, hu0, hu_cd, r_uniq, hr_pos, hcont⟩⟩ :=
    hthm
  refine ⟨⟨q_N, hq_N, fun q hq_gt hq ↦ ?_⟩, ?_⟩
  · refine ⟨(hq_inst q hq_gt hq).1, fun m ↦ ?_⟩
    have hm := (hq_inst q hq_gt hq).2 m
    rwa [rotateDistPow_uniform hN_pos (c := c) (uniformClusterDist_sizes N)] at hm
  · have hw_cont : ContinuousAt (fun τ : ℝ ↦ firingStepMap hN_pos c R β ν τ (uCont τ)) 0 :=
      (contDiff_firingStepMap hN_pos c R β ν).continuous.continuousAt.comp
        (continuousAt_id.prodMk hu_cd.continuousAt)
    have hev_ball : ∀ᶠ τ : ℝ in 𝓝 (0 : ℝ),
        firingStepMap hN_pos c R β ν τ (uCont τ) ∈ Metric.ball uFP r_uniq :=
      hw_cont.eventually (by dsimp only; rw [hu0, hstep_fix]; exact Metric.ball_mem_nhds uFP hr_pos)
    obtain ⟨τ_eq, hτeq_pos, hτeq_ball⟩ := Metric.mem_nhds_iff.mp hev_ball
    let τ_N := min τ₀ τ_eq
    have hτ_N_pos : 0 < τ_N := lt_min hτ₀_pos hτeq_pos
    refine ⟨τ_N, uCont, hτ_N_pos, (min_le_left _ _).trans hτ₀_R, hu0, hu_cd, r_uniq, hr_pos,
      fun τ hτ ↦ ?_⟩
    have hτ₀ : τ ∈ Ioo 0 τ₀ := ⟨hτ.1, hτ.2.trans_le (min_le_left _ _)⟩
    obtain ⟨hfix_ret, huniq, hq_all⟩ := hcont τ hτ₀
    have hw_mem : firingStepMap hN_pos c R β ν τ (uCont τ) ∈ Metric.closedBall uFP r_uniq :=
      Metric.ball_subset_closedBall (hτeq_ball (by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hτ.1]
        exact hτ.2.trans_le (min_le_right _ _)))
    have hw_fix_ret : returnPhi hN_pos c R β ν τ (firingStepMap hN_pos c R β ν τ (uCont τ)) =
        firingStepMap hN_pos c R β ν τ (uCont τ) := by
      rw [returnPhi_uniform_eq_iterate hN_pos (uniformClusterDist_sizes N)]
      rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']
      rw [← returnPhi_uniform_eq_iterate hN_pos (uniformClusterDist_sizes N), hfix_ret]
    have hstep_cont : firingStepMap hN_pos c R β ν τ (uCont τ) = uCont τ :=
      (huniq _ hw_mem).mp hw_fix_ret
    let yCont := unpackClusterY (uCont τ)
    let ACont := bwdLinearProfile β (clusterExpand c yCont) (unpackClusterA hN_pos (uCont τ))
    have hlast_y : yCont ⟨N - 1, Nat.sub_lt hN_pos Nat.one_pos⟩ = 0 :=
      unpackClusterY_last hN_pos (uCont τ)
    have hpack_cont : packClusterState hN_pos yCont (ACont 0) = uCont τ := by
      dsimp [ACont, yCont]; rw [bwdLinearProfile_zero, packClusterState_unpack]
    have hstep_yA : firingStepMap hN_pos c R β ν τ (packClusterState hN_pos yCont (ACont 0)) =
        packClusterState hN_pos yCont (ACont 0) := by
      rwa [hpack_cont]
    have heq_coords : IsEquidistCoords N hN R β ν τ yCont (ACont 0) :=
      (isEquidistCoords_iff_firingStepMap_fixed hN hβ_pos.ne' hlast_y (ACont 0)).mpr hstep_yA
    have hAmτ : ACont (-τ) = bwdAffineEval β (meanConc yCont) τ (ACont 0) := by
      dsimp [ACont]
      rw [bwdLinearProfile_def, phiFlow_bwd_affine hβ_pos.ne', bwdAffineEval_def,
        clusterExpand_uniform_eq, bwdLinearProfile_zero]
    refine ⟨hfix_ret, hstep_cont, huniq, ⟨heq_coords, fun i hi ↦ ?_⟩, fun q hq ↦ ?_⟩
    · have hgap := heq_coords.2.1 i hi
      rwa [← hAmτ] at hgap
    · obtain ⟨h1, h2, h3, h4⟩ := hq_all q hq
      refine ⟨h1, h2, h3, fun m ↦ ?_⟩
      have hm := h4 m
      rwa [rotateDistPow_uniform hN_pos (c := c) (uniformClusterDist_sizes N)] at hm

/-- **Corollary 4.6** specialized to `N ∈ {2, 3, 4, 5}`. -/
theorem cor_equidist_stabpartsync {N : ℕ} (hN_mem : N ∈ ({2, 3, 4, 5} : Set ℕ)) {R β ν : ℝ}
    (hR : 0 < R) (hν : 0 < ν)
    (hβ_gt : equidistBetaThreshold N
      (by rcases hN_mem with rfl | rfl | rfl | rfl <;> omega) R ν < β)
    (hcond : condOrder R β ν) :
    have hN : 2 ≤ N := by rcases hN_mem with rfl | rfl | rfl | rfl <;> omega
    let hN_pos : 0 < N := by omega
    let c := uniformClusterDist N
    let uFP := equidistStateFP N hN_pos R β ν
    let yFP := unpackClusterY uFP
    let AFP : ℝ → ℝ := fun _ ↦ equidistActivatorFP N R β ν
    (∃ q_N : ℕ, 1 ≤ q_N ∧ ∀ q : ℕ, q_N < q → ∀ (hq : 0 < q),
      (IsLyapunovUnstableSmearing R β ν 0 hN_pos (clusterScale c q hq) yFP AFP ∧
        ¬ IsExpStableSmearing R β ν 0 hN_pos (clusterScale c q hq) yFP AFP) ∧
      ∀ m : Fin N,
        let u_m := clusterReturnPhi hN_pos c R β ν m.1 (0, uFP)
        IsLyapunovUnstableSmearing R β ν 0 hN_pos (clusterScale c q hq)
          (unpackClusterY u_m) (fun _ ↦ AFP 0) ∧
        ¬ IsExpStableSmearing R β ν 0 hN_pos (clusterScale c q hq)
          (unpackClusterY u_m) (fun _ ↦ AFP 0)) ∧
    (∃ (τ_N : ℝ) (uCont : ℝ → (Fin N → ℝ)),
      0 < τ_N ∧ τ_N ≤ R ∧ uCont 0 = uFP ∧ ContDiffAt ℝ ⊤ uCont 0 ∧
      ∃ r_uniq > 0, ∀ τ ∈ Ioo 0 τ_N,
        returnPhi hN_pos c R β ν τ (uCont τ) = uCont τ ∧
        firingStepMap hN_pos c R β ν τ (uCont τ) = uCont τ ∧
        (∀ w ∈ Metric.closedBall uFP r_uniq,
          returnPhi hN_pos c R β ν τ w = w ↔ w = uCont τ) ∧
        (let yCont := unpackClusterY (uCont τ)
         let ACont := bwdLinearProfile β (clusterExpand c yCont) (unpackClusterA hN_pos (uCont τ))
         IsEquidistCoords N hN R β ν τ yCont (ACont 0) ∧
         ∀ i : Fin N, (hi : i.1 + 1 < N) →
           yCont i - yCont ⟨i.1 + 1, hi⟩ = (R + ν * ACont (-τ)) / (N : ℝ)) ∧
        ∀ (q : ℕ) (hq : 0 < q),
          let yCont := unpackClusterY (uCont τ)
          let ACont := bwdLinearProfile β (clusterExpand c yCont) (unpackClusterA hN_pos (uCont τ))
          IsPartSyncFixedPoint R β ν τ hN_pos (clusterScale c q hq) yCont ACont ∧
          IsExpStableInSubspace R β ν τ hN_pos (clusterScale c q hq) yCont ACont ∧
          IsExpStableSmearing R β ν τ hN_pos (clusterScale c q hq) yCont ACont ∧
          ∀ m : Fin N,
            let u_m := clusterReturnPhi hN_pos c R β ν m.1 (τ, uCont τ)
            let y_m := unpackClusterY u_m
            let A_m := bwdLinearProfile β (clusterExpand c y_m) (unpackClusterA hN_pos u_m)
            returnPhi hN_pos c R β ν τ u_m = u_m ∧
            IsPartSyncFixedPoint R β ν τ hN_pos (clusterScale c q hq) y_m A_m ∧
            IsExpStableInSubspace R β ν τ hN_pos (clusterScale c q hq) y_m A_m ∧
            IsExpStableSmearing R β ν τ hN_pos (clusterScale c q hq) y_m A_m) :=
  cor_equidist_stabpartsync_general _ hR hν hβ_gt hcond

/-- **Joint non-vacuity witness** for Corollary 4.6: for `N = 2`, `R = 1`, `ν = 1 / 4`, there
exists `β` satisfying simultaneously `(CONDORDER)` and `β > equidistBetaThreshold 2 _ 1 (1 / 4)`,
so the full conclusion of `cor_equidist_stabpartsync` holds non-vacuously. -/
theorem equidist_corollary_joint_nonvacuity :
    ∃ β : ℝ,
      let N : ℕ := 2
      let hN : 2 ≤ N := by decide
      let hN_pos : 0 < N := by decide
      let R : ℝ := 1
      let ν : ℝ := 1 / 4
      let c := uniformClusterDist N
      let uFP := equidistStateFP N hN_pos R β ν
      let yFP := unpackClusterY uFP
      let AFP : ℝ → ℝ := fun _ ↦ equidistActivatorFP N R β ν
      0 < R ∧ 0 < ν ∧ equidistBetaThreshold N hN R ν < β ∧ condOrder R β ν ∧
      (∃ q_N : ℕ, 1 ≤ q_N ∧ ∀ q : ℕ, q_N < q → ∀ (hq : 0 < q),
        IsLyapunovUnstableSmearing R β ν 0 hN_pos (clusterScale c q hq) yFP AFP ∧
        ¬ IsExpStableSmearing R β ν 0 hN_pos (clusterScale c q hq) yFP AFP) ∧
      (∃ (τ_N : ℝ) (uCont : ℝ → (Fin N → ℝ)),
        0 < τ_N ∧ τ_N ≤ R ∧ uCont 0 = uFP ∧
        ∀ τ ∈ Ioo 0 τ_N,
          returnPhi hN_pos c R β ν τ (uCont τ) = uCont τ ∧
          firingStepMap hN_pos c R β ν τ (uCont τ) = uCont τ ∧
          ∀ (q : ℕ) (hq : 0 < q),
            let yCont := unpackClusterY (uCont τ)
            let ACont :=
              bwdLinearProfile β (clusterExpand c yCont) (unpackClusterA hN_pos (uCont τ))
            IsEquidistCoords N hN R β ν τ yCont (ACont 0) ∧
            IsPartSyncFixedPoint R β ν τ hN_pos (clusterScale c q hq) yCont ACont ∧
            IsExpStableSmearing R β ν τ hN_pos (clusterScale c q hq) yCont ACont) := by
  let β_2 := equidistBetaThreshold 2 (by decide) 1 (1 / 4)
  let β : ℝ := max β_2 1 + 1
  have hβ_gt : β_2 < β := (le_max_left _ _).trans_lt (lt_add_one _)
  have hβ1 : 1 < β := (le_max_right _ _).trans_lt (lt_add_one _)
  have hcond : condOrder 1 β (1 / 4) := by
    rw [condOrder_def, lt_div_iff₀ (by linarith)]
    linarith
  have hcor := cor_equidist_stabpartsync (N := 2) (by simp) (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 1 / 4) hβ_gt hcond
  dsimp only at hcor
  obtain ⟨⟨q_N, hq_N, hq_inst⟩, ⟨τ_N, uCont, hτ_N_pos, hτ_N_R, hu0, _, _, _, hτ_props⟩⟩ := hcor
  refine ⟨β, by norm_num, by norm_num, hβ_gt, hcond,
    ⟨q_N, hq_N, fun q hq_gt hq ↦ (hq_inst q hq_gt hq).1⟩,
    ⟨τ_N, uCont, hτ_N_pos, hτ_N_R, hu0, fun τ hτ ↦ ?_⟩⟩
  obtain ⟨hfix, hstep, _, ⟨heq, _⟩, hq_fn⟩ := hτ_props τ hτ
  refine ⟨hfix, hstep, fun q hq ↦ ?_⟩
  obtain ⟨hFP_q, _, hsm_q, _⟩ := hq_fn q hq
  exact ⟨heq, hFP_q, hsm_q⟩

/-! ### 4. Section 4.5 Errata Counterexamples (`arXiv:2405.07752v1`) -/

/-- Exact second derivative formula for `equidistRootFun` for all `N ≥ 1`, `β ≠ 0`. -/
theorem deriv_deriv_equidistRootFun {N : ℕ} (hN : 1 ≤ N) {β : ℝ} (hβ : β ≠ 0) (R ν A : ℝ) :
    deriv (deriv (equidistRootFun N R β ν)) A = equidistRootDeriv2 N R β ν A := by
  have heq : deriv (equidistRootFun N R β ν) = equidistRootDeriv1 N R β ν :=
    funext fun x ↦ (hasDerivAt_equidistRootFun hN hβ R ν x).deriv
  rw [heq]
  exact (hasDerivAt_deriv_equidistRootFun hN R β ν A).deriv

/-- **Erratum witness (Lemma 4.5(i) `f''(A)`, Section 4.5, line 734)**: at `N = 2, R = 1, β = 2`,
`ν = 1 / 2` (satisfying all standing assumptions and `(CONDORDER)`), the actual second derivative
`(deriv (deriv (equidistRootFun 2 1 2 (1 / 2)))) 0` differs from the displayed formula in
`arXiv:2405.07752v1` having constant term `2 * (ν - β)` in place of `ν - 2 * β`. -/
theorem counterexample_equidist_deriv2 :
    let N : ℕ := 2
    let R : ℝ := 1
    let β : ℝ := 2
    let ν : ℝ := 1 / 2
    0 < R ∧ 0 < ν ∧ ν < β ∧ condOrder R β ν ∧
      deriv (deriv (equidistRootFun N R β ν)) 0 = equidistRootDeriv2 N R β ν 0 ∧
      deriv (deriv (equidistRootFun N R β ν)) 0 ≠
        (β * ν / (N : ℝ)) *
          (2 * (ν - β) -
            (β * ν / (N : ℝ)) * ((((N : ℝ) + 1) * (R + ν * 0)) / (2 * (N : ℝ)) - β * 0)) *
          Real.exp (-β * (R + ν * 0) / (N : ℝ)) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by rw [condOrder_def]; norm_num,
    deriv_deriv_equidistRootFun (by decide) (by norm_num) 1 (1 / 2) 0, ?_⟩
  rw [deriv_deriv_equidistRootFun (by decide) (by norm_num) 1 (1 / 2) 0, equidistRootDeriv2_def]
  intro heq
  have hexp : Real.exp (-(2 : ℝ) * (1 + 1 / 2 * 0) / 2) ≠ 0 := (Real.exp_pos _).ne'
  have h1 := mul_right_cancel₀ hexp heq
  norm_num at h1

/-- **Erratum witness (Lemma 4.5(ii) `W_N` perturbation sum start index, Section 4.5, line 778)**:
at `N = 2, β = 2, ν = 1 / 2` (satisfying all standing assumptions and `(CONDORDER)`), starting the
perturbation sum at `k = 1` omits the `k = 0` term `V_N U_N^{N-1}`, making row `N - 1` vanish and
differing strictly from the displayed matrix `equidistMatWFormula`, whereas starting at `k = 0`
gives exact equality (`equidistMatW_eq_formula`). -/
theorem counterexample_equidist_W_sum_start :
    let N : ℕ := 2
    let hN : 2 ≤ N := by decide
    let β : ℝ := 2
    let ν : ℝ := 1 / 2
    0 < ν ∧ ν < β ∧ condOrder 1 β ν ∧
      (equidistMatU N hN ν ^ N +
          (1 / β) • ∑ k ∈ Finset.Ico 1 N,
            equidistMatU N hN ν ^ k * equidistMatV N hN ν *
              equidistMatU N hN ν ^ (N - 1 - k)) ⟨1, by decide⟩ ⟨0, by decide⟩ = 0 ∧
      equidistMatWFormula N hN β ν ⟨1, by decide⟩ ⟨0, by decide⟩ = 1 / ((N : ℝ) * β) ∧
      equidistMatU N hN ν ^ N +
          (1 / β) • ∑ k ∈ Finset.Ico 1 N,
            equidistMatU N hN ν ^ k * equidistMatV N hN ν *
              equidistMatU N hN ν ^ (N - 1 - k) ≠
        equidistMatWFormula N hN β ν ∧
      equidistMatU N hN ν ^ N +
          (1 / β) • ∑ k ∈ Finset.range N,
            equidistMatU N hN ν ^ k * equidistMatV N hN ν *
              equidistMatU N hN ν ^ (N - 1 - k) =
        equidistMatWFormula N hN β ν := by
  have hN : 2 ≤ (2 : ℕ) := by decide
  let U := equidistMatU 2 hN (1 / 2)
  let V := equidistMatV 2 hN (1 / 2)
  have hU_row1 : ∀ c : Fin 2, U ⟨1, by decide⟩ c = 0 := fun c ↦ by simp [U, equidistMatU_apply]
  have hU_pow_row1 : ∀ k : ℕ, 1 ≤ k → ∀ c : Fin 2, (U ^ k) ⟨1, by decide⟩ c = 0 := fun k hk c ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [pow_succ', Matrix.mul_apply]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [hU_row1 j, zero_mul]
  have hrow1_zero : (U ^ 2 + (1 / (2 : ℝ)) • ∑ k ∈ Finset.Ico 1 2,
      U ^ k * V * U ^ (2 - 1 - k)) ⟨1, by decide⟩ ⟨0, by decide⟩ = 0 := by
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply]
    rw [hU_pow_row1 2 (by omega) ⟨0, by decide⟩, zero_add]
    have hsum0 :
        (∑ k ∈ Finset.Ico 1 2,
          (U ^ k * V * U ^ (2 - 1 - k)) ⟨1, by decide⟩ ⟨0, by decide⟩) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
        rw [Matrix.mul_assoc, Matrix.mul_apply]
        exact Finset.sum_eq_zero fun j _ ↦ by rw [hU_pow_row1 k hk1 j, zero_mul]
    rw [hsum0, mul_zero]
  have hW_val : equidistMatWFormula 2 hN 2 (1 / 2) ⟨1, by decide⟩ ⟨0, by decide⟩ =
      1 / ((2 : ℝ) * 2) := by
    simp [equidistMatWFormula_apply]
  refine ⟨by norm_num, by norm_num, by rw [condOrder_def]; norm_num, hrow1_zero, hW_val, ?_,
    equidistMatW_eq_formula hN 2 (1 / 2)⟩
  intro heq
  have hcell := congrFun (congrFun heq ⟨1, by decide⟩) ⟨0, by decide⟩
  rw [hrow1_zero, hW_val] at hcell
  norm_num at hcell

end Papers.arxiv_2405_07752
