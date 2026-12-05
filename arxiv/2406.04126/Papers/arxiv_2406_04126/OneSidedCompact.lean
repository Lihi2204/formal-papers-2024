

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Backes, Davor Dragicevic, "A
   characterization of $(μ,ν)$-dichotomies via admissibility", arXiv:2406.04126,
   https://arxiv.org/abs/2406.04126, DOI: https://doi.org/10.1002/mana.70005. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fredholm.SchafferPreimage
public import Papers.arxiv_2406_04126.OneSidedAdmissibility

/-!
# One-Sided $(\mu, \nu)$-Dichotomy with Compact Operators

Section 3.2 (`\label{new}`) of `mainFinal.tex`: weighted initial
stable subspaces $S_\beta(0)$, preimage and range-sum relations for the forward evolution
$\mathcal{A}(m, n)$, complementedness of $S(0)$ via Schäffer's compact-preimage theorem when some
$A_{n_0}$ is compact, the repaired compact-operator admissibility characterization of a one-sided
$(\mu, \nu)$-dichotomy, the forward remark justifying $S_0(0) = S_\beta(0)$ and
$S_{-\beta}(0) = S_0(0)$ under dichotomy, and the counterexample resolving Erratum 2.

## Main declarations

* `oneSidedWeightedStableZero`, `oneSidedWeightedStableZero_def`,
  `mem_oneSidedWeightedStableZero_iff`, `mem_oneSidedWeightedStableZero_iff_exists`,
  `oneSidedWeightedStableZero_zero_eq`, `oneSidedWeightedStableZero_le_zero`,
  `oneSidedStableSubmodule_zero_le_neg`.
* `oneSided_preimage_stable`, `oneSided_evol_preimage_stable`,
  `oneSided_evol_range_sup_stable_eq_top`, `oneSided_exists_isCompl_isClosed_stable_zero`,
  `oneSided_compact_admissibility_to_dichotomy`.
* `oneSidedWeightedStableZero_eq_of_dichotomy`.
* `not_oneSided_compact_posOnly_counterexample` (Erratum 2).

## Source correspondence

`mainFinal.tex`, Section 3.2:
* Lines 696–700: `oneSidedWeightedStableZero`, `oneSidedWeightedStableZero_zero_eq`,
  `oneSidedWeightedStableZero_le_zero`, `oneSidedStableSubmodule_zero_le_neg`.
* Lines 701–709 (`\label{new}`): `oneSided_compact_admissibility_to_dichotomy`
  (repaired with `S_{-β}(0) = S_0(0)`).
* Lines 713–720: `oneSided_preimage_stable`, `oneSided_evol_preimage_stable`.
* Lines 722–738: `oneSided_evol_range_sup_stable_eq_top`.
* Lines 740–754: `oneSided_exists_isCompl_isClosed_stable_zero`.
* Lines 762–767 (Remark): `oneSidedWeightedStableZero_eq_of_dichotomy`.

-/

@[expose] public noncomputable section

open Filter Set SequenceSpace
open scoped ENNReal Topology BigOperators

namespace Papers.arxiv_2406_04126

/-! ### Section 1: Weighted stable subspaces and evolution range-sum relations -/

section WeightedStable

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {X : Type*} [NormedAddCommGroup X]
  [NormedSpace 𝕜 X]

/-- Weighted initial stable subspace
`S_β(0) = {v ∈ X | sup_{n ∈ ℕ} μ_n^β ‖𝒜(n, 0) v‖ < +∞}` for `x_{n+1} = A_n x_n`. -/
def oneSidedWeightedStableZero (A : ℕ → X →L[𝕜] X) (μ : ℕ → ℝ) (β : ℝ) : Submodule 𝕜 X where
  carrier := {v : X | BddAbove (Set.range fun n : ℕ ↦ (μ n) ^ β * ‖oneSidedEvol A n 0 v‖)}
  zero_mem' := ⟨0, by rintro _ ⟨n, rfl⟩; simp⟩
  add_mem' := by
    rintro u v ⟨Cu, hCu⟩ ⟨Cv, hCv⟩
    refine ⟨max 0 (Cu + Cv), ?_⟩
    rintro _ ⟨n, rfl⟩
    dsimp only
    rw [map_add]
    by_cases hμn : 0 ≤ (μ n) ^ β
    · have htri : (μ n) ^ β * ‖oneSidedEvol A n 0 u + oneSidedEvol A n 0 v‖ ≤
          (μ n) ^ β * ‖oneSidedEvol A n 0 u‖ + (μ n) ^ β * ‖oneSidedEvol A n 0 v‖ := by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (norm_add_le _ _) hμn
      exact htri.trans ((add_le_add (hCu ⟨n, rfl⟩) (hCv ⟨n, rfl⟩)).trans (le_max_right _ _))
    · exact (mul_nonpos_of_nonpos_of_nonneg (not_le.mp hμn).le (norm_nonneg _)).trans
        (le_max_left _ _)
  smul_mem' := by
    rintro c v ⟨C, hC⟩
    refine ⟨‖c‖ * C, ?_⟩
    rintro _ ⟨n, rfl⟩
    dsimp only
    rw [map_smul, norm_smul, ← mul_assoc, mul_comm ((μ n) ^ β) ‖c‖, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC ⟨n, rfl⟩) (norm_nonneg c)

/-- Definitional carrier formula for `oneSidedWeightedStableZero`. -/
theorem oneSidedWeightedStableZero_def (A : ℕ → X →L[𝕜] X) (μ : ℕ → ℝ) (β : ℝ) :
    (oneSidedWeightedStableZero (𝕜 := 𝕜) A μ β : Set X) =
      {v : X | BddAbove (Set.range fun n : ℕ ↦ (μ n) ^ β * ‖oneSidedEvol A n 0 v‖)} := rfl

/-- Membership characterization for `oneSidedWeightedStableZero`. -/
@[simp, grind =]
theorem mem_oneSidedWeightedStableZero_iff (A : ℕ → X →L[𝕜] X) (μ : ℕ → ℝ) (β : ℝ) (v : X) :
    v ∈ oneSidedWeightedStableZero (𝕜 := 𝕜) A μ β ↔
      BddAbove (Set.range fun n : ℕ ↦ (μ n) ^ β * ‖oneSidedEvol A n 0 v‖) := Iff.rfl

/-- Explicit upper-bound characterization of `oneSidedWeightedStableZero`. -/
theorem mem_oneSidedWeightedStableZero_iff_exists (A : ℕ → X →L[𝕜] X) (μ : ℕ → ℝ) (β : ℝ)
    (v : X) :
    v ∈ oneSidedWeightedStableZero (𝕜 := 𝕜) A μ β ↔
      ∃ C : ℝ, ∀ n : ℕ, (μ n) ^ β * ‖oneSidedEvol A n 0 v‖ ≤ C := by
  rw [mem_oneSidedWeightedStableZero_iff]
  exact ⟨fun ⟨C, hC⟩ ↦ ⟨C, fun n ↦ hC ⟨n, rfl⟩⟩,
    fun ⟨C, hC⟩ ↦ ⟨C, by rintro _ ⟨n, rfl⟩; exact hC n⟩⟩

/-- At `β = 0`, `oneSidedWeightedStableZero` coincides with `oneSidedStableSubmodule A 0`. -/
theorem oneSidedWeightedStableZero_zero_eq (A : ℕ → X →L[𝕜] X) (μ : ℕ → ℝ) :
    oneSidedWeightedStableZero (𝕜 := 𝕜) A μ 0 = oneSidedStableSubmodule A 0 := by
  ext v
  simp [Real.rpow_zero]

/-- For a one-sided growth rate `μ` and `0 ≤ β`, `S_β(0) ≤ S_0(0)`. -/
theorem oneSidedWeightedStableZero_le_zero {A : ℕ → X →L[𝕜] X} {μ : ℕ → ℝ}
    (hμ : IsOneSidedGrowthRate μ) {β : ℝ} (hβ : 0 ≤ β) :
    oneSidedWeightedStableZero (𝕜 := 𝕜) A μ β ≤ oneSidedStableSubmodule A 0 := by
  intro v hv
  obtain ⟨C, hC⟩ := (mem_oneSidedWeightedStableZero_iff_exists A μ β v).mp hv
  have hμ0 : 0 < (μ 0) ^ β := Real.rpow_pos_of_pos (hμ.pos 0) β
  refine (mem_oneSidedStableSubmodule_iff_exists A 0 v).mpr ⟨C / (μ 0) ^ β, fun m _ ↦ ?_⟩
  have hμ_le : (μ 0) ^ β ≤ (μ m) ^ β :=
    Real.rpow_le_rpow (hμ.pos 0).le (hμ.le_of_le (Nat.zero_le m)) hβ
  have hmul : (μ 0) ^ β * ‖oneSidedEvol A m 0 v‖ ≤ C :=
    (mul_le_mul_of_nonneg_right hμ_le (norm_nonneg _)).trans (hC m)
  exact (le_div_iff₀' hμ0).mpr hmul

/-- For a one-sided growth rate `μ` and `0 ≤ β`, `S(0) ≤ S_{-β}(0)`. -/
theorem oneSidedStableSubmodule_zero_le_neg {A : ℕ → X →L[𝕜] X} {μ : ℕ → ℝ}
    (hμ : IsOneSidedGrowthRate μ) {β : ℝ} (hβ : 0 ≤ β) :
    oneSidedStableSubmodule (𝕜 := 𝕜) A 0 ≤ oneSidedWeightedStableZero A μ (-β) := by
  intro v hv
  obtain ⟨C, hC⟩ := (mem_oneSidedStableSubmodule_iff_exists A 0 v).mp hv
  refine (mem_oneSidedWeightedStableZero_iff_exists A μ (-β) v).mpr ⟨(μ 0) ^ (-β) * C, fun n ↦ ?_⟩
  have hμ_le : (μ n) ^ (-β) ≤ (μ 0) ^ (-β) :=
    Real.rpow_le_rpow_of_nonpos (hμ.pos 0) (hμ.le_of_le (Nat.zero_le n)) (neg_nonpos.mpr hβ)
  exact mul_le_mul hμ_le (hC n (Nat.zero_le n)) (norm_nonneg _)
    (Real.rpow_nonneg (hμ.pos 0).le _)

/-- Preimage invariance `A_n⁻¹(S(n + 1)) = S(n)` for every `n : ℕ`. -/
theorem oneSided_preimage_stable (A : ℕ → X →L[𝕜] X) (n : ℕ) :
    (oneSidedStableSubmodule (𝕜 := 𝕜) A (n + 1)).comap (A n : X →ₗ[𝕜] X) =
      oneSidedStableSubmodule (𝕜 := 𝕜) A n := by
  ext v
  rw [Submodule.mem_comap]
  change A n v ∈ oneSidedStableSubmodule (𝕜 := 𝕜) A (n + 1) ↔
    v ∈ oneSidedStableSubmodule (𝕜 := 𝕜) A n
  constructor
  · intro hv
    obtain ⟨C, hC⟩ := (mem_oneSidedStableSubmodule_iff_exists A (n + 1) (A n v)).mp hv
    refine (mem_oneSidedStableSubmodule_iff_exists A n v).mpr ⟨max C ‖v‖, fun m hm ↦ ?_⟩
    rcases eq_or_lt_of_le hm with rfl | hlt
    · rw [oneSidedEvol_self, ContinuousLinearMap.id_apply]
      exact le_max_right _ _
    · rw [← oneSidedEvol_succ_right A hlt, ContinuousLinearMap.comp_apply]
      exact (hC m hlt).trans (le_max_left _ _)
  · exact map_mem_oneSidedStableSubmodule

/-- Preimage invariance `𝒜(m, 0)⁻¹(S(m)) = S(0)` for every `m : ℕ`. -/
theorem oneSided_evol_preimage_stable (A : ℕ → X →L[𝕜] X) (m : ℕ) :
    (oneSidedStableSubmodule (𝕜 := 𝕜) A m).comap (oneSidedEvol A m 0 : X →ₗ[𝕜] X) =
      oneSidedStableSubmodule (𝕜 := 𝕜) A 0 := by
  induction m with
  | zero =>
    have hid : (oneSidedEvol A 0 0 : X →ₗ[𝕜] X) = LinearMap.id := by
      ext v
      simp [oneSidedEvol_self]
    rw [hid, Submodule.comap_id]
  | succ m ih =>
    have hcomp : (oneSidedEvol A (m + 1) 0 : X →ₗ[𝕜] X) =
        (A m : X →ₗ[𝕜] X).comp (oneSidedEvol A m 0 : X →ₗ[𝕜] X) := by
      ext v
      simp [oneSidedEvol_succ_left A (Nat.zero_le m)]
    rw [hcomp, Submodule.comap_comp, oneSided_preimage_stable, ih]

private lemma bdd_tail_mem_stable_of_infty {μ : ℕ → ℝ} (hμ : IsOneSidedGrowthRate μ)
    {β : ℝ} (hβ : 0 ≤ β) {A : ℕ → X →L[𝕜] X} (x : OneSidedLInfty hμ β X) (n : ℕ)
    (hsol : ∀ m : ℕ, n ≤ m → x (m + 1) = A m (x m)) :
    x n ∈ oneSidedStableSubmodule (𝕜 := 𝕜) A n := by
  have hw := oneSidedInftyWeight_def μ β
  refine (mem_oneSidedStableSubmodule_iff_exists A n _).mpr ⟨‖x‖ / (μ 0) ^ β, fun m hm ↦ ?_⟩
  rw [oneSidedEvol_eq_of_sol A hm fun k hk _ ↦ hsol k hk]
  have hle := WeightedLp.norm_mul_apply_le_norm ENNReal.top_ne_zero x m
  rw [hw m] at hle
  have hμ_le := Real.rpow_le_rpow (hμ.pos 0).le (hμ.le_of_le (Nat.zero_le m)) hβ
  exact (le_div_iff₀' (Real.rpow_pos_of_pos (hμ.pos 0) β)).mpr
    (le_trans (mul_le_mul_of_nonneg_right hμ_le (norm_nonneg _)) hle)

/-- Under existence-only admissibility in `(ℓ^1_{β, 0}, ℓ^∞_β)` with `0 ≤ β`,
`range 𝒜(m, n) ⊔ S(m) = ⊤` for all `n ≤ m`. -/
theorem oneSided_evol_range_sup_stable_eq_top {A : ℕ → X →L[𝕜] X} {μ ν : ℕ → ℝ}
    (hμ : IsOneSidedGrowthRate μ) (hν : ∀ n : ℕ, 1 ≤ ν n) {β : ℝ} (hβ : 0 ≤ β)
    (hAdmPosEx : ∀ y : OneSidedLOneZero 𝕜 hμ hν β X, ∃ x : OneSidedLInfty hμ β X,
      ∀ k : ℕ, x (k + 1) - A k (x k) = (y : OneSidedLOne hμ hν β X) (k + 1))
    {m n : ℕ} (hnm : n ≤ m) :
    LinearMap.range (oneSidedEvol A m n : X →ₗ[𝕜] X) ⊔
      oneSidedStableSubmodule (𝕜 := 𝕜) A m = ⊤ := by
  have hzero : LinearMap.range (oneSidedEvol A m 0 : X →ₗ[𝕜] X) ⊔
      oneSidedStableSubmodule (𝕜 := 𝕜) A m = ⊤ := by
    rcases m with _ | k
    · have hid : LinearMap.range (oneSidedEvol A 0 0 : X →ₗ[𝕜] X) = ⊤ :=
        LinearMap.range_eq_top.mpr fun v ↦ ⟨v, by simp⟩
      rw [hid, top_sup_eq]
    · rw [Submodule.eq_top_iff']
      intro v
      obtain ⟨x, hx⟩ := hAdmPosEx (oneSidedSingleOneZero 𝕜 hμ hν β (Nat.succ_ne_zero k) v)
      have hsol_tail : ∀ j : ℕ, k + 1 ≤ j → x (j + 1) = A j (x j) := fun j hj ↦
        sub_eq_zero.mp <| by
          have hyj : ((oneSidedSingleOneZero 𝕜 hμ hν β (Nat.succ_ne_zero k) v :
              OneSidedLOne hμ hν β X) (j + 1)) = 0 := by
            simp [oneSidedSingleOneZero_apply, show j ≠ k by omega]
          simpa [hyj] using hx j
      have hx_stable : x (k + 1) ∈ oneSidedStableSubmodule (𝕜 := 𝕜) A (k + 1) :=
        bdd_tail_mem_stable_of_infty hμ hβ x (k + 1) hsol_tail
      have hxk : oneSidedEvol A k 0 (x 0) = x k :=
        oneSidedEvol_eq_of_sol A (Nat.zero_le k) fun j _ hjk ↦ sub_eq_zero.mp <| by
          have hyj : ((oneSidedSingleOneZero 𝕜 hμ hν β (Nat.succ_ne_zero k) v :
              OneSidedLOne hμ hν β X) (j + 1)) = 0 := by
            simp [oneSidedSingleOneZero_apply, show j ≠ k by omega]
          simpa [hyj] using hx j
      have hdiff : x (k + 1) - A k (x k) = v := by
        simpa [oneSidedSingleOneZero_apply] using hx k
      have hrange : -(A k (x k)) ∈
          LinearMap.range (oneSidedEvol A (k + 1) 0 : X →ₗ[𝕜] X) := by
        refine ⟨-x 0, ?_⟩
        change oneSidedEvol A (k + 1) 0 (-x 0) = -(A k (x k))
        rw [oneSidedEvol_succ_left A (Nat.zero_le k), ContinuousLinearMap.comp_apply, map_neg,
          map_neg, hxk]
      have hv_eq : v = -(A k (x k)) + x (k + 1) := by
        rw [← hdiff]
        abel
      rw [hv_eq]
      exact Submodule.add_mem _ (Submodule.mem_sup_left hrange) (Submodule.mem_sup_right hx_stable)
  have hle : LinearMap.range (oneSidedEvol A m 0 : X →ₗ[𝕜] X) ≤
      LinearMap.range (oneSidedEvol A m n : X →ₗ[𝕜] X) := by
    rintro _ ⟨w, rfl⟩
    refine ⟨oneSidedEvol A n 0 w, ?_⟩
    change oneSidedEvol A m n (oneSidedEvol A n 0 w) = oneSidedEvol A m 0 w
    rw [← ContinuousLinearMap.comp_apply, oneSidedEvol_comp A (Nat.zero_le n) hnm]
  exact top_unique (hzero ▸ sup_le_sup_right hle _)

end WeightedStable

/-! ### Section 2: Compactness, Schäffer complementedness, and repaired dichotomy theorem -/

section CompactToDichotomy

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {X : Type*} [NormedAddCommGroup X]
  [NormedSpace 𝕜 X]

private def tailInftySubmodule (A : ℕ → X →L[𝕜] X) (m : ℕ) :
    Submodule 𝕜 (WeightedLp ∞ (fun _ : ℕ ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) X) where
  carrier := {x | ∀ k : ℕ, x (k + 1) = A (m + k) (x k)}
  zero_mem' k := by
    change (0 : X) = A (m + k) 0
    rw [map_zero]
  add_mem' hx hy k := by
    rw [WeightedLp.add_apply, WeightedLp.add_apply, (A (m + k)).map_add, hx k, hy k]
  smul_mem' c x hx k := by
    rw [WeightedLp.smul_apply, WeightedLp.smul_apply, (A (m + k)).map_smul, hx k]

private lemma isClosed_tailInftySubmodule (A : ℕ → X →L[𝕜] X) (m : ℕ) :
    IsClosed (tailInftySubmodule (𝕜 := 𝕜) A m :
      Set (WeightedLp ∞ (fun _ : ℕ ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) X)) := by
  let C := WeightedLp ∞ (fun _ : ℕ ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) X
  let T (k : ℕ) : C →L[𝕜] X :=
    WeightedLp.evalCLM (p := ∞) 𝕜 (k + 1) - (A (m + k)).comp (WeightedLp.evalCLM (p := ∞) 𝕜 k)
  have hset : (tailInftySubmodule (𝕜 := 𝕜) A m : Set C) =
      ⋂ k : ℕ, (T k) ⁻¹' {(0 : X)} := by
    ext x
    simp only [SetLike.mem_coe, mem_iInter, mem_preimage, mem_singleton_iff]
    change (∀ k : ℕ, x (k + 1) = A (m + k) (x k)) ↔
      ∀ k : ℕ, x (k + 1) - A (m + k) (x k) = 0
    simp only [sub_eq_zero]
  rw [hset]
  exact isClosed_iInter fun k ↦ isClosed_singleton.preimage (T k).continuous

private lemma evol_tailInftySubmodule_apply (A : ℕ → X →L[𝕜] X) (m : ℕ)
    {x : WeightedLp ∞ (fun _ : ℕ ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) X}
    (hx : x ∈ tailInftySubmodule (𝕜 := 𝕜) A m) (d : ℕ) :
    oneSidedEvol A (m + d) m (x 0) = x d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, oneSidedEvol_succ_left A (Nat.le_add_right m d),
      ContinuousLinearMap.comp_apply, ih, ← hx d]

/-- If `(A_n)` has existence-only `(ℓ^1_{β, 0}, ℓ^∞_β)` admissibility for some `β ≥ 0` and
some `A_{n₀}` is a compact operator on a Banach space `X` over a complete field `𝕜`, then the
stable subspace `S(0)` admits a closed complement `Z` in `X`. -/
theorem oneSided_exists_isCompl_isClosed_stable_zero [CompleteSpace 𝕜] [CompleteSpace X]
    {A : ℕ → X →L[𝕜] X} {μ ν : ℕ → ℝ}
    (hμ : IsOneSidedGrowthRate μ) (hν : ∀ n : ℕ, 1 ≤ ν n) {β : ℝ} (hβ : 0 ≤ β)
    (hAdmPosEx : ∀ y : OneSidedLOneZero 𝕜 hμ hν β X, ∃ x : OneSidedLInfty hμ β X,
      ∀ k : ℕ, x (k + 1) - A k (x k) = (y : OneSidedLOne hμ hν β X) (k + 1))
    (hCompact : ∃ n₀ : ℕ, IsCompactOperator (A n₀)) :
    ∃ Z : Submodule 𝕜 X,
      IsCompl (oneSidedStableSubmodule (𝕜 := 𝕜) A 0) Z ∧ IsClosed (Z : Set X) := by
  obtain ⟨n₀, hAn₀⟩ := hCompact
  let C := WeightedLp ∞ (fun _ : ℕ ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) X
  let Y := tailInftySubmodule (𝕜 := 𝕜) A (n₀ + 1)
  have hY_complete : CompleteSpace Y := (isClosed_tailInftySubmodule A (n₀ + 1)).completeSpace_coe
  let Φ : Y →L[𝕜] X := (WeightedLp.evalCLM (p := ∞) 𝕜 0).comp Y.subtypeL
  have hΦ_range : LinearMap.range (Φ : Y →ₗ[𝕜] X) =
      oneSidedStableSubmodule (𝕜 := 𝕜) A (n₀ + 1) := by
    ext v
    simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe]
    constructor
    · rintro ⟨⟨x, hx⟩, rfl⟩
      refine (mem_oneSidedStableSubmodule_iff_exists A (n₀ + 1) _).mpr ⟨‖x‖, fun m hm ↦ ?_⟩
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
      change ‖oneSidedEvol A (n₀ + 1 + d) (n₀ + 1) (x 0)‖ ≤ ‖x‖
      rw [evol_tailInftySubmodule_apply A (n₀ + 1) hx d]
      simpa using WeightedLp.norm_mul_apply_le_norm ENNReal.top_ne_zero x d
    · intro hv
      obtain ⟨M, hM⟩ := (mem_oneSidedStableSubmodule_iff_exists A (n₀ + 1) v).mp hv
      let x : C := WeightedLp.ofForallMulLe
        (fun k : ℕ ↦ oneSidedEvol A (n₀ + 1 + k) (n₀ + 1) v) (C := M) fun k ↦ by
          simpa using hM (n₀ + 1 + k) (Nat.le_add_right _ _)
      have hx_mem : x ∈ Y := fun k ↦ by
        simp only [x, WeightedLp.ofForallMulLe_apply]
        rw [← Nat.add_assoc, oneSidedEvol_succ_left A (Nat.le_add_right (n₀ + 1) k),
          ContinuousLinearMap.comp_apply]
      refine ⟨⟨x, hx_mem⟩, ?_⟩
      change x 0 = v
      dsimp only [x]
      rw [WeightedLp.ofForallMulLe_apply, Nat.add_zero, oneSidedEvol_self,
        ContinuousLinearMap.id_apply]
  let K : X →L[𝕜] X := oneSidedEvol A (n₀ + 1) 0
  have hK : IsCompactOperator K := by
    have hK_eq : K = (A n₀).comp (oneSidedEvol A n₀ 0) :=
      oneSidedEvol_succ_left A (Nat.zero_le n₀)
    rw [hK_eq]
    exact hAn₀.comp_clm (oneSidedEvol A n₀ 0)
  have hsup : LinearMap.range (K : X →ₗ[𝕜] X) ⊔ LinearMap.range (Φ : Y →ₗ[𝕜] X) = ⊤ := by
    rw [hΦ_range]
    exact oneSided_evol_range_sup_stable_eq_top hμ hν hβ hAdmPosEx (Nat.zero_le (n₀ + 1))
  obtain ⟨Z, hZ_compl, hZ_closed⟩ :=
    ContinuousLinearMap.exists_isCompl_isClosed_comap_of_sup_isCompactOperator K Φ hK hsup
  have hcomap : (LinearMap.range (Φ : Y →ₗ[𝕜] X)).comap (K : X →ₗ[𝕜] X) =
      oneSidedStableSubmodule (𝕜 := 𝕜) A 0 := by
    rw [hΦ_range]
    exact oneSided_evol_preimage_stable A (n₀ + 1)
  rw [hcomap] at hZ_compl
  exact ⟨Z, hZ_compl, hZ_closed⟩

private lemma unique_adm_of_compl_and_stable_eq
    {A : ℕ → X →L[𝕜] X} {μ ν : ℕ → ℝ} (hμ : IsOneSidedGrowthRate μ)
    (hν : ∀ n : ℕ, 1 ≤ ν n) {Z : Submodule 𝕜 X}
    (hCompl : IsCompl (oneSidedStableSubmodule (𝕜 := 𝕜) A 0) Z) {γ : ℝ}
    (hS_eq : oneSidedWeightedStableZero (𝕜 := 𝕜) A μ γ = oneSidedStableSubmodule (𝕜 := 𝕜) A 0)
    (hAdmEx : ∀ y : OneSidedLOneZero 𝕜 hμ hν γ X, ∃ x : OneSidedLInfty hμ γ X,
      ∀ n : ℕ, x (n + 1) - A n (x n) = (y : OneSidedLOne hμ hν γ X) (n + 1)) :
    ∀ y : OneSidedLOneZero 𝕜 hμ hν γ X, ∃! x : OneSidedLInftySub 𝕜 hμ γ Z,
      ∀ n : ℕ, (x : OneSidedLInfty hμ γ X) (n + 1) -
        A n ((x : OneSidedLInfty hμ γ X) n) = (y : OneSidedLOne hμ hν γ X) (n + 1) := by
  intro y
  have hw := oneSidedInftyWeight_def μ γ
  obtain ⟨x, hx⟩ := hAdmEx y
  obtain ⟨v₁, v₂, hv₁, hv₂, hsum⟩ :=
    Submodule.codisjoint_iff_exists_add_eq.mp hCompl.codisjoint (x 0)
  have hv₁_w : v₁ ∈ oneSidedWeightedStableZero (𝕜 := 𝕜) A μ γ := by
    rw [hS_eq]
    exact hv₁
  have hbdd : BddAbove (Set.range fun n : ℕ ↦ oneSidedInftyWeight μ γ n *
      ‖oneSidedEvol A n 0 v₁‖) := by
    simpa only [hw] using (mem_oneSidedWeightedStableZero_iff A μ γ v₁).mp hv₁_w
  let u : OneSidedLInfty hμ γ X := WeightedLp.ofBddAbove (fun n ↦ oneSidedEvol A n 0 v₁) hbdd
  let xTilde : OneSidedLInfty hμ γ X := x - u
  have hxTilde_mem : xTilde ∈ OneSidedLInftySub 𝕜 hμ γ Z := by
    rw [mem_oneSidedLInftySub_iff]
    change x 0 - u 0 ∈ Z
    have hu0 : u 0 = v₁ := by simp [u]
    rw [hu0, ← hsum, add_sub_cancel_left]
    exact hv₂
  have hxTilde_diff : ∀ n : ℕ, xTilde (n + 1) - A n (xTilde n) =
      (y : OneSidedLOne hμ hν γ X) (n + 1) := fun n ↦ by
    have hu_step : u (n + 1) - A n (u n) = 0 := by
      simp only [u, WeightedLp.ofBddAbove_apply]
      rw [oneSidedEvol_succ_left A (Nat.zero_le n), ContinuousLinearMap.comp_apply, sub_self]
    change (x (n + 1) - u (n + 1)) - A n (x n - u n) = _
    rw [map_sub, show (x (n + 1) - u (n + 1)) - (A n (x n) - A n (u n)) =
      (x (n + 1) - A n (x n)) - (u (n + 1) - A n (u n)) by abel, hx n, hu_step, sub_zero]
  refine ⟨⟨xTilde, hxTilde_mem⟩, hxTilde_diff, ?_⟩
  rintro ⟨x', hx'Mem⟩ hx'Diff
  apply Subtype.ext
  let w : OneSidedLInfty hμ γ X := x' - xTilde
  have hw_sol : ∀ n : ℕ, oneSidedEvol A n 0 (w 0) = w n := fun n ↦ by
    simpa only [w, WeightedLp.sub_apply] using oneSidedEvol_diff_eq A (Nat.zero_le n) fun k _ _ ↦
      (hx'Diff k).trans (hxTilde_diff k).symm
  have hw0_Z : w 0 ∈ Z := by
    change (x' : OneSidedLInfty hμ γ X) 0 - xTilde 0 ∈ Z
    exact Z.sub_mem ((mem_oneSidedLInftySub_iff hμ γ Z x').mp hx'Mem)
      ((mem_oneSidedLInftySub_iff hμ γ Z xTilde).mp hxTilde_mem)
  have hw0_S : w 0 ∈ oneSidedStableSubmodule (𝕜 := 𝕜) A 0 := by
    rw [← hS_eq, mem_oneSidedWeightedStableZero_iff]
    have hbd := WeightedLp.bddAbove_range_mul_norm w
    simpa only [hw, hw_sol] using hbd
  have hw0_zero : w 0 = 0 := (Submodule.disjoint_def.mp hCompl.disjoint) _ hw0_S hw0_Z
  ext n
  have hwn : w n = 0 := by
    rw [← hw_sol n, hw0_zero, map_zero]
  exact sub_eq_zero.mp hwn

/-- **Repaired compact-operator admissibility characterization (`\label{new}`)**: if `X` is a
Banach space over a complete nontrivially normed field `𝕜`, some `A_{n₀}` is compact, and for
some `β > 0` both `S_0(0) = S_β(0)` and `S_{-β}(0) = S_0(0)` hold together with existence-only
admissibility in `(ℓ^1_{β, 0}, ℓ^∞_β)` and `(ℓ^1_{-β, 0}, ℓ^∞_{-β})`, then `(A_n)_{n ∈ ℕ}`
admits a one-sided `(μ, ν)`-dichotomy. (Without `S_{-β}(0) = S_0(0)`, the claim is false; see
`not_oneSided_compact_posOnly_counterexample`.) -/
theorem oneSided_compact_admissibility_to_dichotomy [CompleteSpace 𝕜] [CompleteSpace X]
    {A : ℕ → X →L[𝕜] X} {μ ν : ℕ → ℝ}
    (hμ : IsOneSidedGrowthRate μ) (hν : ∀ n : ℕ, 1 ≤ ν n)
    (hCompact : ∃ n : ℕ, IsCompactOperator (A n)) {β : ℝ} (hβ : 0 < β)
    (hS_pos : oneSidedWeightedStableZero (𝕜 := 𝕜) A μ 0 =
      oneSidedWeightedStableZero (𝕜 := 𝕜) A μ β)
    (hS_neg : oneSidedWeightedStableZero (𝕜 := 𝕜) A μ (-β) =
      oneSidedWeightedStableZero (𝕜 := 𝕜) A μ 0)
    (hAdmPosEx : ∀ y : OneSidedLOneZero 𝕜 hμ hν β X, ∃ x : OneSidedLInfty hμ β X,
      ∀ n : ℕ, x (n + 1) - A n (x n) = (y : OneSidedLOne hμ hν β X) (n + 1))
    (hAdmNegEx : ∀ y : OneSidedLOneZero 𝕜 hμ hν (-β) X, ∃ x : OneSidedLInfty hμ (-β) X,
      ∀ n : ℕ, x (n + 1) - A n (x n) = (y : OneSidedLOne hμ hν (-β) X) (n + 1)) :
    AdmitsOneSidedMuNuDichotomy A μ ν := by
  obtain ⟨Z, hCompl, hZ⟩ :=
    oneSided_exists_isCompl_isClosed_stable_zero hμ hν hβ.le hAdmPosEx hCompact
  have hS_pos' : oneSidedWeightedStableZero (𝕜 := 𝕜) A μ β =
      oneSidedStableSubmodule (𝕜 := 𝕜) A 0 := by
    rw [← hS_pos, oneSidedWeightedStableZero_zero_eq]
  have hS_neg' : oneSidedWeightedStableZero (𝕜 := 𝕜) A μ (-β) =
      oneSidedStableSubmodule (𝕜 := 𝕜) A 0 := by
    rw [hS_neg, oneSidedWeightedStableZero_zero_eq]
  exact oneSided_admissibility_to_dichotomy hμ hν hZ hβ
    (unique_adm_of_compl_and_stable_eq hμ hν hCompl hS_pos' hAdmPosEx)
    (unique_adm_of_compl_and_stable_eq hμ hν hCompl hS_neg' hAdmNegEx)

end CompactToDichotomy

/-! ### Section 3: Dichotomy implies equality of weighted stable subspaces -/

section DichotomyToWeightedStable

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {X : Type*} [NormedAddCommGroup X]
  [NormedSpace 𝕜 X]

private lemma ker_proj_eq_zero_of_weighted_stable
    {A P : ℕ → X →L[𝕜] X} {μ ν : ℕ → ℝ} {D lam eps γ : ℝ}
    (hμ : IsOneSidedGrowthRate μ)
    (hDich : HasOneSidedMuNuDichotomyWith A P μ ν D lam)
    (hGrowth : BddAbove (Set.range fun n : ℕ ↦ (μ n) ^ (-eps) * ν n))
    (hgap : 0 < lam - eps - γ) {w : X}
    (hw_ker : w ∈ LinearMap.ker (P 0 : X →ₗ[𝕜] X))
    (hw_stable : w ∈ oneSidedWeightedStableZero (𝕜 := 𝕜) A μ (-γ)) :
    w = 0 := by
  obtain ⟨M, hM⟩ := hGrowth
  obtain ⟨C, hC⟩ := (mem_oneSidedWeightedStableZero_iff_exists A μ (-γ) w).mp hw_stable
  have hμ0 := hμ.pos 0
  have hbd : ∀ n : ℕ, ‖w‖ ≤ (D * max M 0 * (μ 0) ^ lam * max C 0) *
      (μ n) ^ (-(lam - eps - γ)) := fun n ↦ by
    have hμn := hμ.pos n
    have hback : oneSidedEvolBack A P 0 n (oneSidedEvol A n 0 w) = w :=
      oneSidedEvolBack_apply_oneSidedEvol (Nat.zero_le n) (hDich.proj_idem n)
        (hDich.evol_ker_isom (Nat.zero_le n)) hw_ker
    have h1 : ‖w‖ ≤ D * ν n * (μ n / μ 0) ^ (-lam) * ‖oneSidedEvol A n 0 w‖ := calc
      ‖w‖ = ‖oneSidedEvolBack A P 0 n (oneSidedEvol A n 0 w)‖ := by rw [hback]
      _ ≤ ‖oneSidedEvolBack A P 0 n‖ * ‖oneSidedEvol A n 0 w‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ D * ν n * (μ n / μ 0) ^ (-lam) * ‖oneSidedEvol A n 0 w‖ :=
          mul_le_mul_of_nonneg_right (hDich.unstable_bound (Nat.zero_le n)) (norm_nonneg _)
    have hνn : ν n ≤ max M 0 * (μ n) ^ eps := by
      calc ν n = (μ n) ^ eps * ((μ n) ^ (-eps) * ν n) := by
            rw [← mul_assoc, ← Real.rpow_add hμn, add_neg_cancel, Real.rpow_zero, one_mul]
        _ ≤ (μ n) ^ eps * max M 0 :=
            mul_le_mul_of_nonneg_left ((hM ⟨n, rfl⟩).trans (le_max_left _ _))
              (Real.rpow_nonneg hμn.le eps)
        _ = max M 0 * (μ n) ^ eps := mul_comm _ _
    have hev : ‖oneSidedEvol A n 0 w‖ ≤ max C 0 * (μ n) ^ γ := by
      calc ‖oneSidedEvol A n 0 w‖ = (μ n) ^ γ * ((μ n) ^ (-γ) * ‖oneSidedEvol A n 0 w‖) := by
            rw [← mul_assoc, ← Real.rpow_add hμn, add_neg_cancel, Real.rpow_zero, one_mul]
        _ ≤ (μ n) ^ γ * max C 0 :=
            mul_le_mul_of_nonneg_left ((hC n).trans (le_max_left _ _))
              (Real.rpow_nonneg hμn.le γ)
        _ = max C 0 * (μ n) ^ γ := mul_comm _ _
    have hpow : (μ n) ^ eps * (μ n / μ 0) ^ (-lam) * (μ n) ^ γ =
        (μ 0) ^ lam * (μ n) ^ (-(lam - eps - γ)) := by
      rw [Real.div_rpow hμn.le hμ0.le, Real.rpow_neg hμn.le, Real.rpow_neg hμ0.le,
        Real.rpow_neg hμn.le, Real.rpow_sub hμn, Real.rpow_sub hμn]
      field_simp
    have hD0 := hDich.D_pos.le
    have hM0 : 0 ≤ max M 0 := le_max_right _ _
    have hC0 : 0 ≤ max C 0 := le_max_right _ _
    have hdiv0 : 0 ≤ (μ n / μ 0) ^ (-lam) := Real.rpow_nonneg (div_pos hμn hμ0).le (-lam)
    have hν0 : 0 ≤ ν n := by
      by_contra hlt
      push Not at hlt
      have hneg : D * ν n * (μ n / μ 0) ^ (-lam) < 0 := by
        have hpos : 0 < D * (μ n / μ 0) ^ (-lam) :=
          mul_pos hDich.D_pos (Real.rpow_pos_of_pos (div_pos hμn hμ0) (-lam))
        linarith [mul_neg_of_pos_of_neg hpos hlt]
      have hnorm0 : 0 ≤ ‖oneSidedEvolBack A P 0 n‖ := norm_nonneg _
      linarith [hDich.unstable_bound (Nat.zero_le n)]
    have h2 : D * ν n * (μ n / μ 0) ^ (-lam) * ‖oneSidedEvol A n 0 w‖ ≤
        D * (max M 0 * (μ n) ^ eps) * (μ n / μ 0) ^ (-lam) * (max C 0 * (μ n) ^ γ) := by
      gcongr
    exact h1.trans (h2.trans_eq (by linear_combination (D * max M 0 * max C 0) * hpow))
  have htend : Tendsto (fun n : ℕ ↦ (D * max M 0 * (μ 0) ^ lam * max C 0) *
      (μ n) ^ (-(lam - eps - γ))) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop hgap).comp hμ.tendsto_atTop).const_mul _
  exact norm_eq_zero.mp (le_antisymm
    (le_of_tendsto_of_tendsto tendsto_const_nhds htend (Eventually.of_forall hbd)) (norm_nonneg _))

private lemma proj_mem_weightedStableZero_of_le
    {A P : ℕ → X →L[𝕜] X} {μ ν : ℕ → ℝ} {D lam : ℝ}
    (hμ : IsOneSidedGrowthRate μ)
    (hDich : HasOneSidedMuNuDichotomyWith A P μ ν D lam)
    {γ : ℝ} (hγ : γ ≤ lam) (v : X) :
    P 0 v ∈ oneSidedWeightedStableZero (𝕜 := 𝕜) A μ γ := by
  have hμ0 := hμ.pos 0
  refine (mem_oneSidedWeightedStableZero_iff_exists A μ γ (P 0 v)).mpr
    ⟨D * |ν 0| * (μ 0) ^ γ * ‖v‖, fun n ↦ ?_⟩
  have hμn := hμ.pos n
  have hst : ‖oneSidedEvol A n 0 (P 0 v)‖ ≤ D * ν 0 * (μ n / μ 0) ^ (-lam) * ‖v‖ := by
    change ‖((oneSidedEvol A n 0).comp (P 0)) v‖ ≤ _
    exact ((oneSidedEvol A n 0).comp (P 0)).le_opNorm v |>.trans
      (mul_le_mul_of_nonneg_right (hDich.stable_bound (Nat.zero_le n)) (norm_nonneg v))
  have hle_exp : (μ n) ^ γ * (μ n / μ 0) ^ (-lam) ≤ (μ 0) ^ γ := by
    have hpow : (μ n) ^ γ * (μ n / μ 0) ^ (-lam) = (μ 0) ^ lam * (μ n) ^ (γ - lam) := by
      rw [Real.div_rpow hμn.le hμ0.le, Real.rpow_neg hμn.le, Real.rpow_neg hμ0.le,
        Real.rpow_sub hμn]
      field_simp
    have hmon : (μ n) ^ (γ - lam) ≤ (μ 0) ^ (γ - lam) :=
      Real.rpow_le_rpow_of_nonpos hμ0 (hμ.le_of_le (Nat.zero_le n)) (sub_nonpos.mpr hγ)
    calc (μ n) ^ γ * (μ n / μ 0) ^ (-lam)
        = (μ 0) ^ lam * (μ n) ^ (γ - lam) := hpow
      _ ≤ (μ 0) ^ lam * (μ 0) ^ (γ - lam) :=
          mul_le_mul_of_nonneg_left hmon (Real.rpow_nonneg hμ0.le _)
      _ = (μ 0) ^ γ := by rw [← Real.rpow_add hμ0, add_sub_cancel]
  have hD0 := hDich.D_pos.le
  calc (μ n) ^ γ * ‖oneSidedEvol A n 0 (P 0 v)‖
      ≤ (μ n) ^ γ * (D * |ν 0| * (μ n / μ 0) ^ (-lam) * ‖v‖) := by
        refine mul_le_mul_of_nonneg_left (hst.trans ?_) (Real.rpow_nonneg hμn.le _)
        have hν0 : ν 0 ≤ |ν 0| := le_abs_self (ν 0)
        have hr0 : 0 ≤ (μ n / μ 0) ^ (-lam) := Real.rpow_nonneg (div_pos hμn hμ0).le (-lam)
        gcongr
    _ = D * |ν 0| * ((μ n) ^ γ * (μ n / μ 0) ^ (-lam)) * ‖v‖ := by ring
    _ ≤ D * |ν 0| * (μ 0) ^ γ * ‖v‖ := by gcongr

/-- **Forward remark on weighted stable subspaces**: under
`HasOneSidedMuNuDichotomyWith A P μ ν D lam` with growth bound `sup_n μ_n^{-eps} ν_n < +∞`
(`eps < lam`), we have `S_0(0) = S_β(0)` for all `0 ≤ β ≤ lam` and `S_{-β}(0) = S_0(0)` for all
`0 ≤ β < lam - eps`. -/
theorem oneSidedWeightedStableZero_eq_of_dichotomy
    {A P : ℕ → X →L[𝕜] X} {μ ν : ℕ → ℝ} {D lam eps : ℝ}
    (hμ : IsOneSidedGrowthRate μ)
    (hDich : HasOneSidedMuNuDichotomyWith A P μ ν D lam)
    (heps : eps < lam)
    (hGrowth : BddAbove (Set.range fun n : ℕ ↦ (μ n) ^ (-eps) * ν n)) :
    (∀ β : ℝ, 0 ≤ β → β ≤ lam →
      oneSidedWeightedStableZero (𝕜 := 𝕜) A μ 0 = oneSidedWeightedStableZero (𝕜 := 𝕜) A μ β) ∧
    (∀ β : ℝ, 0 ≤ β → β < lam - eps →
      oneSidedWeightedStableZero (𝕜 := 𝕜) A μ (-β) =
        oneSidedWeightedStableZero (𝕜 := 𝕜) A μ 0) := by
  have hker_sub : ∀ v : X, v - P 0 v ∈ LinearMap.ker (P 0 : X →ₗ[𝕜] X) := fun v ↦ by
    rw [LinearMap.mem_ker]
    change P 0 (v - P 0 v) = 0
    have hidem := DFunLike.congr_fun (hDich.proj_idem 0).eq v
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply] at hidem
    rw [map_sub, hidem, sub_self]
  constructor
  · intro β hβ0 hβlam
    apply le_antisymm
    · intro v hv
      have hv0 : v ∈ oneSidedStableSubmodule (𝕜 := 𝕜) A 0 := by
        rwa [← oneSidedWeightedStableZero_zero_eq A μ]
      have hPv : P 0 v ∈ oneSidedWeightedStableZero (𝕜 := 𝕜) A μ β :=
        proj_mem_weightedStableZero_of_le hμ hDich hβlam v
      have hPv0 : P 0 v ∈ oneSidedStableSubmodule (𝕜 := 𝕜) A 0 :=
        oneSidedWeightedStableZero_le_zero hμ hβ0 hPv
      have hw0 : v - P 0 v ∈ oneSidedWeightedStableZero (𝕜 := 𝕜) A μ (-0) := by
        rw [neg_zero, oneSidedWeightedStableZero_zero_eq]
        exact (oneSidedStableSubmodule A 0).sub_mem hv0 hPv0
      have hw_zero := ker_proj_eq_zero_of_weighted_stable hμ hDich hGrowth
        (by linarith [heps] : 0 < lam - eps - 0) (hker_sub v) hw0
      rw [sub_eq_zero.mp hw_zero]
      exact hPv
    · rw [oneSidedWeightedStableZero_zero_eq]
      exact oneSidedWeightedStableZero_le_zero hμ hβ0
  · intro β hβ0 hβgap
    apply le_antisymm
    · intro v hv
      have hPv0 : P 0 v ∈ oneSidedStableSubmodule (𝕜 := 𝕜) A 0 := by
        rw [← oneSidedWeightedStableZero_zero_eq A μ]
        exact proj_mem_weightedStableZero_of_le hμ hDich hDich.lam_pos.le v
      have hPv_neg : P 0 v ∈ oneSidedWeightedStableZero (𝕜 := 𝕜) A μ (-β) :=
        oneSidedStableSubmodule_zero_le_neg hμ hβ0 hPv0
      have hw_neg : v - P 0 v ∈ oneSidedWeightedStableZero (𝕜 := 𝕜) A μ (-β) :=
        (oneSidedWeightedStableZero A μ (-β)).sub_mem hv hPv_neg
      have hw_zero := ker_proj_eq_zero_of_weighted_stable hμ hDich hGrowth
        (by linarith : 0 < lam - eps - β) (hker_sub v) hw_neg
      rw [sub_eq_zero.mp hw_zero, oneSidedWeightedStableZero_zero_eq]
      exact hPv0
    · rw [oneSidedWeightedStableZero_zero_eq]
      exact oneSidedStableSubmodule_zero_le_neg hμ hβ0

end DichotomyToWeightedStable

/-! ### Section 4: Erratum 2 counterexample (`S_{-β}(0) = S_0(0)` cannot be omitted) -/

section Erratum2Counterexample

private def ce2A (n : ℕ) : ℝ →L[ℝ] ℝ :=
  ((n + 2 : ℝ) / (n + 1 : ℝ)) • ContinuousLinearMap.id ℝ ℝ

private lemma ce2A_apply (n : ℕ) (v : ℝ) :
    ce2A n v = ((n + 2 : ℝ) / (n + 1 : ℝ)) * v := by
  simp [ce2A]

private lemma ce2Evol_eq {m n : ℕ} (hnm : n ≤ m) (v : ℝ) :
    oneSidedEvol ce2A m n v = ((m + 1 : ℝ) / (n + 1 : ℝ)) * v := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
  induction d with
  | zero =>
    simp only [Nat.add_zero, oneSidedEvol_self, ContinuousLinearMap.id_apply]
    rw [div_self (by positivity : (n + 1 : ℝ) ≠ 0), one_mul]
  | succ d ih =>
    have hnd : n ≤ n + d := Nat.le_add_right n d
    rw [← Nat.add_assoc, oneSidedEvol_succ_left ce2A hnd, ContinuousLinearMap.comp_apply,
      ce2A_apply, ih hnd]
    have hne : ((n + d : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp
    ring

private lemma ce2_tail_norm_le {y : ℕ → ℝ} (hy : Summable fun k : ℕ ↦ (2 : ℝ) ^ k * |y k|)
    (n : ℕ) :
    Summable fun j : ℕ ↦ y (n + 1 + j) / ((n + j : ℝ) + 2) := by
  have hy_shift : Summable fun j : ℕ ↦ (2 : ℝ) ^ (n + 1 + j) * |y (n + 1 + j)| :=
    hy.comp_injective fun a b (h : n + 1 + a = n + 1 + b) ↦ by omega
  refine Summable.of_norm_bounded hy_shift fun j ↦ ?_
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n + j : ℝ) + 2)]
  have h1 : (1 : ℝ) ≤ (n + j : ℝ) + 2 :=
    by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n), (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (n + 1 + j) := one_le_pow₀ (by norm_num)
  calc |y (n + 1 + j)| / ((n + j : ℝ) + 2) ≤ |y (n + 1 + j)| := div_le_self (abs_nonneg _) h1
    _ ≤ (2 : ℝ) ^ (n + 1 + j) * |y (n + 1 + j)| := le_mul_of_one_le_left (abs_nonneg _) h2

private lemma ce2_inv_pow_mul_antitone {a b : ℕ} (hab : a ≤ b) :
    ((2 : ℝ) ^ b)⁻¹ * ((b : ℝ) + 1) ≤ ((2 : ℝ) ^ a)⁻¹ * ((a : ℝ) + 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => simp
  | succ d ih =>
    refine le_trans ?_ (ih (Nat.le_add_right a d))
    have hstep : ((2 : ℝ) ^ (a + d + 1))⁻¹ * ((↑(a + d + 1) : ℝ) + 1) ≤
        ((2 : ℝ) ^ (a + d))⁻¹ * ((↑(a + d) : ℝ) + 1) := by
      rw [pow_succ, mul_inv]
      push_cast
      have hn : (0 : ℝ) ≤ a + d := by positivity
      have hp : (0 : ℝ) ≤ ((2 : ℝ) ^ (a + d))⁻¹ := by positivity
      calc ((2 : ℝ) ^ (a + d))⁻¹ * (2 : ℝ)⁻¹ * (↑a + ↑d + 1 + 1)
          = ((2 : ℝ) ^ (a + d))⁻¹ * ((↑a + ↑d + 2) / 2) := by ring
        _ ≤ ((2 : ℝ) ^ (a + d))⁻¹ * (↑a + ↑d + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) hp
    simpa only [← Nat.add_assoc] using hstep

private def ce2Mu (n : ℕ) : ℝ := (2 : ℝ) ^ n

private def ce2Nu (_ : ℕ) : ℝ := 1

private lemma ce2_isOneSidedGrowthRate : IsOneSidedGrowthRate ce2Mu :=
  ⟨fun _ ↦ pow_pos zero_lt_two _, fun _ _ h ↦ pow_lt_pow_right₀ (by norm_num) h,
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)⟩

private lemma ce2_nu_ge_one (n : ℕ) : 1 ≤ ce2Nu n := le_rfl

private lemma ce2_adm_pos
    (y : OneSidedLOneZero ℝ ce2_isOneSidedGrowthRate ce2_nu_ge_one 1 ℝ) :
    ∃ x : OneSidedLInfty ce2_isOneSidedGrowthRate 1 ℝ,
      ∀ n : ℕ, x (n + 1) - ce2A n (x n) =
        (y : OneSidedLOne ce2_isOneSidedGrowthRate ce2_nu_ge_one 1 ℝ) (n + 1) := by
  let ySeq : OneSidedLOne ce2_isOneSidedGrowthRate ce2_nu_ge_one 1 ℝ := y
  have hy_sum : Summable fun k : ℕ ↦ (2 : ℝ) ^ k * |ySeq k| := by
    have hw := oneSidedOneWeight_def ce2Mu ce2Nu 1
    refine (WeightedLp.summable_mul_norm_one ySeq).congr fun k ↦ ?_
    rw [hw k]
    simp [ce2Mu, ce2Nu, Real.rpow_one, Real.norm_eq_abs]
  let g (n j : ℕ) : ℝ := ySeq (n + 1 + j) / ((n + j : ℝ) + 2)
  have hg_sum : ∀ n : ℕ, Summable (g n) := fun n ↦ ce2_tail_norm_le hy_sum n
  let xFun (n : ℕ) : ℝ := -((n : ℝ) + 1) * ∑' j : ℕ, g n j
  have hw_infty := oneSidedInftyWeight_def ce2Mu 1
  let xSeq : OneSidedLInfty ce2_isOneSidedGrowthRate 1 ℝ :=
    WeightedLp.ofForallMulLe xFun (C := ‖ySeq‖) fun n ↦ by
      rw [hw_infty n]
      simp only [ce2Mu, Real.rpow_one, Real.norm_eq_abs, xFun, abs_mul, abs_neg,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
      have hterm_sum : Summable fun j : ℕ ↦ (2 : ℝ) ^ n * ((n : ℝ) + 1) * |g n j| :=
        ((hg_sum n).abs).mul_left _
      have hy_shift : Summable fun j : ℕ ↦ (2 : ℝ) ^ (n + 1 + j) * |ySeq (n + 1 + j)| :=
        hy_sum.comp_injective fun a b (h : n + 1 + a = n + 1 + b) ↦ by omega
      have hle_sum : ∑' j : ℕ, (2 : ℝ) ^ n * ((n : ℝ) + 1) * |g n j| ≤
          ∑' j : ℕ, (2 : ℝ) ^ (n + 1 + j) * |ySeq (n + 1 + j)| := by
        refine hterm_sum.tsum_le_tsum (fun j ↦ ?_) hy_shift
        rw [abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n + j : ℝ) + 2)]
        have hfrac : ((n : ℝ) + 1) / ((n + j : ℝ) + 2) ≤ 1 :=
          (div_le_one (by positivity)).mpr (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])
        have hpow : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (n + 1 + j) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        calc (2 : ℝ) ^ n * ((n : ℝ) + 1) * (|ySeq (n + 1 + j)| / ((n + j : ℝ) + 2))
            = (2 : ℝ) ^ n * (((n : ℝ) + 1) / ((n + j : ℝ) + 2)) * |ySeq (n + 1 + j)| := by ring
          _ ≤ (2 : ℝ) ^ n * 1 * |ySeq (n + 1 + j)| := by gcongr
          _ ≤ (2 : ℝ) ^ (n + 1 + j) * |ySeq (n + 1 + j)| := by rw [mul_one]; gcongr
      have htail_le : ∑' j : ℕ, (2 : ℝ) ^ (n + 1 + j) * |ySeq (n + 1 + j)| ≤ ‖ySeq‖ := by
        have hsplit := hy_sum.sum_add_tsum_nat_add (n + 1)
        have hnonneg : 0 ≤ ∑ k ∈ Finset.range (n + 1), (2 : ℝ) ^ k * |ySeq k| :=
          Finset.sum_nonneg fun _ _ ↦ by positivity
        have hnorm : ‖ySeq‖ = ∑' k : ℕ, (2 : ℝ) ^ k * |ySeq k| := by
          have hw_one := oneSidedOneWeight_def ce2Mu ce2Nu 1
          rw [WeightedLp.norm_eq_tsum_mul_norm_one]
          refine tsum_congr fun k ↦ ?_
          rw [hw_one k]
          simp [ce2Mu, ce2Nu, Real.rpow_one, Real.norm_eq_abs]
        rw [hnorm, ← hsplit]
        have hshift_eq : (∑' j : ℕ, (2 : ℝ) ^ (n + 1 + j) * |ySeq (n + 1 + j)|) =
            ∑' j : ℕ, (2 : ℝ) ^ (j + (n + 1)) * |ySeq (j + (n + 1))| := by
          refine tsum_congr fun j ↦ ?_
          rw [add_comm (n + 1) j]
        linarith
      have hg_norm : Summable fun j : ℕ ↦ ‖g n j‖ := by
        simpa only [Real.norm_eq_abs] using (hg_sum n).abs
      have habs_le : |∑' j : ℕ, g n j| ≤ ∑' j : ℕ, |g n j| := by
        simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hg_norm
      calc (2 : ℝ) ^ n * (((n : ℝ) + 1) * |∑' j : ℕ, g n j|)
          ≤ (2 : ℝ) ^ n * ((n : ℝ) + 1) * ∑' j : ℕ, |g n j| := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left habs_le (by positivity)) (by positivity)
        _ = ∑' j : ℕ, (2 : ℝ) ^ n * ((n : ℝ) + 1) * |g n j| := by rw [← tsum_mul_left]
        _ ≤ ∑' j : ℕ, (2 : ℝ) ^ (n + 1 + j) * |ySeq (n + 1 + j)| := hle_sum
        _ ≤ ‖ySeq‖ := htail_le
  refine ⟨xSeq, fun n ↦ ?_⟩
  simp only [xSeq, WeightedLp.ofForallMulLe_apply]
  have htsum_step : ∑' j : ℕ, g n j = g n 0 + ∑' j : ℕ, g (n + 1) j := by
    rw [(hg_sum n).tsum_eq_zero_add]
    congr 1
    refine tsum_congr fun j ↦ ?_
    simp only [g, Nat.add_assoc]
    push_cast
    ring_nf
  have hAn : ce2A n (xFun n) = -((n : ℝ) + 2) * ∑' j : ℕ, g n j := by
    rw [ce2A_apply]
    dsimp only [xFun]
    have hne : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  have hgn0 : ((n : ℝ) + 2) * g n 0 = ySeq (n + 1) := by
    simp only [g, Nat.cast_zero, add_zero]
    have hne : (n : ℝ) + 2 ≠ 0 := by positivity
    field_simp
  rw [hAn, htsum_step]
  dsimp only [xFun]
  push_cast
  linear_combination hgn0

private lemma ce2_adm_neg
    (y : OneSidedLOneZero ℝ ce2_isOneSidedGrowthRate ce2_nu_ge_one (-1) ℝ) :
    ∃ x : OneSidedLInfty ce2_isOneSidedGrowthRate (-1) ℝ,
      ∀ n : ℕ, x (n + 1) - ce2A n (x n) =
        (y : OneSidedLOne ce2_isOneSidedGrowthRate ce2_nu_ge_one (-1) ℝ) (n + 1) := by
  let ySeq : OneSidedLOne ce2_isOneSidedGrowthRate ce2_nu_ge_one (-1) ℝ := y
  let xFun (n : ℕ) : ℝ :=
    ((n : ℝ) + 1) * ∑ j ∈ Finset.range n, ySeq (j + 1) / ((j : ℝ) + 2)
  have hw_infty := oneSidedInftyWeight_def ce2Mu (-1)
  have hw_one := oneSidedOneWeight_def ce2Mu ce2Nu (-1)
  let xSeq : OneSidedLInfty ce2_isOneSidedGrowthRate (-1) ℝ :=
    WeightedLp.ofForallMulLe xFun (C := ‖ySeq‖) fun n ↦ by
      rw [hw_infty n]
      simp only [ce2Mu, Real.rpow_neg_one, Real.norm_eq_abs, xFun, abs_mul,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
      have hle_sum : ((2 : ℝ) ^ n)⁻¹ * ((n : ℝ) + 1) *
          ∑ j ∈ Finset.range n, |ySeq (j + 1) / ((j : ℝ) + 2)| ≤
          ∑ j ∈ Finset.range n, ((2 : ℝ) ^ (j + 1))⁻¹ * |ySeq (j + 1)| := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hjn : j + 1 ≤ n := Finset.mem_range.mp hj
        rw [abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (j : ℝ) + 2)]
        have hmono := ce2_inv_pow_mul_antitone hjn
        have hj2 : (0 : ℝ) ≤ |ySeq (j + 1)| / ((j : ℝ) + 2) := by positivity
        calc ((2 : ℝ) ^ n)⁻¹ * ((n : ℝ) + 1) * (|ySeq (j + 1)| / ((j : ℝ) + 2))
            ≤ ((2 : ℝ) ^ (j + 1))⁻¹ * ((j + 1 : ℕ) + 1 : ℝ) *
                (|ySeq (j + 1)| / ((j : ℝ) + 2)) := mul_le_mul_of_nonneg_right hmono hj2
          _ = ((2 : ℝ) ^ (j + 1))⁻¹ * |ySeq (j + 1)| := by
              have hne : (j : ℝ) + 2 ≠ 0 := by positivity
              push_cast
              field_simp
              ring
      have hsum_y : ∑ j ∈ Finset.range n, ((2 : ℝ) ^ (j + 1))⁻¹ * |ySeq (j + 1)| ≤ ‖ySeq‖ := by
        have hs := WeightedLp.summable_mul_norm_one ySeq
        rw [WeightedLp.norm_eq_tsum_mul_norm_one]
        have h1 : ∑ j ∈ Finset.range n, ((2 : ℝ) ^ (j + 1))⁻¹ * |ySeq (j + 1)| ≤
            ∑ j ∈ Finset.range (n + 1), oneSidedOneWeight ce2Mu ce2Nu (-1) j * ‖ySeq j‖ := by
          have hfin : ∑ j ∈ Finset.range n, ((2 : ℝ) ^ (j + 1))⁻¹ * |ySeq (j + 1)| =
              ∑ j ∈ Finset.range n,
                oneSidedOneWeight ce2Mu ce2Nu (-1) (j + 1) * ‖ySeq (j + 1)‖ := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hw_one (j + 1)]
            simp [ce2Mu, ce2Nu, Real.rpow_neg_one, Real.norm_eq_abs]
          rw [hfin, Finset.sum_range_succ']
          exact le_add_of_nonneg_right
            (mul_nonneg (oneSidedOneWeight_pos ce2_isOneSidedGrowthRate ce2_nu_ge_one (-1) 0).le
              (norm_nonneg _))
        exact h1.trans (hs.sum_le_tsum (Finset.range (n + 1)) fun j _ ↦
          mul_nonneg (oneSidedOneWeight_pos ce2_isOneSidedGrowthRate ce2_nu_ge_one (-1) j).le
            (norm_nonneg _))
      calc ((2 : ℝ) ^ n)⁻¹ * (((n : ℝ) + 1) *
            |∑ j ∈ Finset.range n, ySeq (j + 1) / ((j : ℝ) + 2)|)
          ≤ ((2 : ℝ) ^ n)⁻¹ * ((n : ℝ) + 1) *
              ∑ j ∈ Finset.range n, |ySeq (j + 1) / ((j : ℝ) + 2)| := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity))
              (by positivity)
        _ ≤ ∑ j ∈ Finset.range n, ((2 : ℝ) ^ (j + 1))⁻¹ * |ySeq (j + 1)| := hle_sum
        _ ≤ ‖ySeq‖ := hsum_y
  refine ⟨xSeq, fun n ↦ ?_⟩
  simp only [xSeq, WeightedLp.ofForallMulLe_apply]
  have hAn : ce2A n (xFun n) =
      ((n : ℝ) + 2) * ∑ j ∈ Finset.range n, ySeq (j + 1) / ((j : ℝ) + 2) := by
    rw [ce2A_apply]
    dsimp only [xFun]
    have hne : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  rw [hAn]
  dsimp only [xFun]
  rw [Finset.sum_range_succ]
  have hne : (n : ℝ) + 2 ≠ 0 := by positivity
  push_cast
  field_simp
  ring

private lemma ce2_not_admits_dichotomy :
    ¬ AdmitsOneSidedMuNuDichotomy ce2A ce2Mu ce2Nu := by
  rintro ⟨P, D, lam, hDich⟩
  let p : ℝ := P 0 1
  have hP0_apply : ∀ v : ℝ, P 0 v = v * p := fun v ↦ by
    simpa [p, smul_eq_mul] using (P 0).map_smul v (1 : ℝ)
  have hp_idem : p * p = p := by
    have h1 : P 0 (P 0 1) = P 0 1 := DFunLike.congr_fun (hDich.proj_idem 0).eq 1
    rw [hP0_apply (P 0 1)] at h1
    simpa [p] using h1
  have hp_cases : p = 0 ∨ p = 1 := by
    have hmul : p * (p - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with hp0 | hp1
    · exact Or.inl hp0
    · exact Or.inr (sub_eq_zero.mp hp1)
  rcases hp_cases with hp0 | hp1
  · have hker0 : (1 : ℝ) ∈ LinearMap.ker (P 0 : ℝ →ₗ[ℝ] ℝ) := by
      rw [LinearMap.mem_ker]
      exact hp0
    have hbd : ∀ m : ℕ, (1 : ℝ) ≤ D * ((2 : ℝ) ^ (-lam)) ^ m * ((m : ℝ) + 1) := fun m ↦ by
      have hback : oneSidedEvolBack ce2A P 0 m (oneSidedEvol ce2A m 0 (1 : ℝ)) = 1 :=
        oneSidedEvolBack_apply_oneSidedEvol (Nat.zero_le m) (hDich.proj_idem m)
          (hDich.evol_ker_isom (Nat.zero_le m)) hker0
      have h1 : (1 : ℝ) ≤ ‖oneSidedEvolBack ce2A P 0 m‖ * ‖oneSidedEvol ce2A m 0 (1 : ℝ)‖ := by
        simpa [hback] using (oneSidedEvolBack ce2A P 0 m).le_opNorm (oneSidedEvol ce2A m 0 1)
      have hev : ‖oneSidedEvol ce2A m 0 (1 : ℝ)‖ = (m : ℝ) + 1 := by
        rw [ce2Evol_eq (Nat.zero_le m), Nat.cast_zero, zero_add, div_one, mul_one,
          Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have h2 := mul_le_mul_of_nonneg_right (hDich.unstable_bound (Nat.zero_le m))
        (norm_nonneg (oneSidedEvol ce2A m 0 1))
      have hpow : (ce2Mu m / ce2Mu 0) ^ (-lam) = ((2 : ℝ) ^ (-lam)) ^ m := by
        simp only [ce2Mu, pow_zero, div_one]
        rw [← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_mul zero_le_two,
          mul_comm (m : ℝ) (-lam), Real.rpow_mul zero_le_two, Real.rpow_natCast]
      rw [hev] at h1 h2
      rw [hpow, show ce2Nu m = 1 from rfl, mul_one] at h2
      exact h1.trans h2
    have hr_pos : 0 < (2 : ℝ) ^ (-lam) := Real.rpow_pos_of_pos zero_lt_two _
    have hr_lt : (2 : ℝ) ^ (-lam) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hDich.lam_pos)
    have ht1 : Tendsto (fun m : ℕ ↦ (m : ℝ) * ((2 : ℝ) ^ (-lam)) ^ m) atTop (𝓝 0) :=
      tendsto_self_mul_const_pow_of_lt_one hr_pos.le hr_lt
    have ht2 : Tendsto (fun m : ℕ ↦ ((2 : ℝ) ^ (-lam)) ^ m) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hr_pos.le hr_lt
    have htend : Tendsto (fun m : ℕ ↦ D * ((2 : ℝ) ^ (-lam)) ^ m * ((m : ℝ) + 1)) atTop (𝓝 0) := by
      have heq : (fun m : ℕ ↦ D * ((2 : ℝ) ^ (-lam)) ^ m * ((m : ℝ) + 1)) =
          fun m : ℕ ↦ D * ((m : ℝ) * ((2 : ℝ) ^ (-lam)) ^ m + ((2 : ℝ) ^ (-lam)) ^ m) := by
        ext m; ring
      rw [heq]
      simpa using (ht1.add ht2).const_mul D
    have hge : (1 : ℝ) ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds htend
      (Eventually.of_forall hbd)
    linarith
  · obtain ⟨m, hm⟩ := exists_nat_gt D
    have hst := hDich.stable_bound (Nat.zero_le m)
    have h1 := ((oneSidedEvol ce2A m 0).comp (P 0)).le_opNorm (1 : ℝ)
    have hev : ((oneSidedEvol ce2A m 0).comp (P 0)) (1 : ℝ) = (m : ℝ) + 1 := by
      rw [ContinuousLinearMap.comp_apply, show P 0 1 = 1 from hp1, ce2Evol_eq (Nat.zero_le m)]
      simp
    rw [hev, Real.norm_eq_abs, abs_of_nonneg (by positivity), norm_one, mul_one] at h1
    have hpow_le : (ce2Mu m / ce2Mu 0) ^ (-lam) ≤ 1 := by
      refine Real.rpow_le_one_of_one_le_of_nonpos ?_ (neg_nonpos.mpr hDich.lam_pos.le)
      simp [ce2Mu, one_le_pow₀]
    have hbd : D * ce2Nu 0 * (ce2Mu m / ce2Mu 0) ^ (-lam) ≤ D := by
      simpa [ce2Nu] using mul_le_mul_of_nonneg_left hpow_le hDich.D_pos.le
    have hlt : (m : ℝ) + 1 ≤ D := h1.trans (hst.trans hbd)
    linarith

/-- **Erratum 2 counterexample**: on `X = ℝ` with `μ_n = 2^n`, `ν_n = 1`, `A_n = (n+2)/(n+1) · Id`,
and `β = 1`, `A_0` is compact, `S_0(0) = S_1(0) = ⊥`, and both existence-only admissibility
conditions in `(ℓ^1_{1, 0}, ℓ^∞_1)` and `(ℓ^1_{-1, 0}, ℓ^∞_{-1})` hold, yet `(A_n)` admits no
`(2^n, 1)`-dichotomy (because `S_{-1}(0) = ℝ ≠ ⊥`). Thus Theorem `\label{new}` in the source
paper is false without the missing hypothesis `S_{-β}(0) = S_0(0)`. -/
theorem not_oneSided_compact_posOnly_counterexample :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : CompleteSpace X)
      (A : ℕ → X →L[ℝ] X) (μ ν : ℕ → ℝ) (hμ : IsOneSidedGrowthRate μ)
      (hν : ∀ n : ℕ, 1 ≤ ν n) (β : ℝ),
      0 < β ∧
      (∃ n : ℕ, IsCompactOperator (A n)) ∧
      oneSidedWeightedStableZero (𝕜 := ℝ) A μ 0 = oneSidedWeightedStableZero (𝕜 := ℝ) A μ β ∧
      (∀ y : OneSidedLOneZero ℝ hμ hν β X, ∃ x : OneSidedLInfty hμ β X,
        ∀ n : ℕ, x (n + 1) - A n (x n) = (y : OneSidedLOne hμ hν β X) (n + 1)) ∧
      (∀ y : OneSidedLOneZero ℝ hμ hν (-β) X, ∃ x : OneSidedLInfty hμ (-β) X,
        ∀ n : ℕ, x (n + 1) - A n (x n) = (y : OneSidedLOne hμ hν (-β) X) (n + 1)) ∧
      ¬ AdmitsOneSidedMuNuDichotomy A μ ν := by
  have hCompact : ∃ n : ℕ, IsCompactOperator (ce2A n) :=
    ⟨0, isCompactOperator_of_locallyCompactSpace_dom (ce2A 0)⟩
  have hS0 : oneSidedWeightedStableZero (𝕜 := ℝ) ce2A ce2Mu 0 = ⊥ := by
    rw [eq_bot_iff]
    intro v hv
    rw [oneSidedWeightedStableZero_zero_eq] at hv
    obtain ⟨C, hC⟩ := (mem_oneSidedStableSubmodule_iff_exists ce2A 0 v).mp hv
    by_contra hv0
    have hav : 0 < |v| := abs_pos.mpr hv0
    obtain ⟨n, hn⟩ := exists_nat_gt (C / |v|)
    have hbd := hC n (Nat.zero_le n)
    rw [ce2Evol_eq (Nat.zero_le n), Nat.cast_zero, zero_add, div_one, Real.norm_eq_abs,
      abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)] at hbd
    have hlt : C < ((n : ℝ) + 1) * |v| := by
      have hn1 : C / |v| < (n : ℝ) + 1 := lt_trans hn (by linarith)
      exact (div_lt_iff₀ hav).mp hn1
    linarith
  have hS_eq : oneSidedWeightedStableZero (𝕜 := ℝ) ce2A ce2Mu 0 =
      oneSidedWeightedStableZero (𝕜 := ℝ) ce2A ce2Mu 1 := by
    refine le_antisymm ?_ ?_
    · rw [hS0]
      exact bot_le
    · rw [oneSidedWeightedStableZero_zero_eq]
      exact oneSidedWeightedStableZero_le_zero ce2_isOneSidedGrowthRate (by norm_num)
  exact ⟨ℝ, inferInstance, inferInstance, inferInstance, ce2A, ce2Mu, ce2Nu,
    ce2_isOneSidedGrowthRate, ce2_nu_ge_one, 1, by norm_num, hCompact, hS_eq, ce2_adm_pos,
    ce2_adm_neg, ce2_not_admits_dichotomy⟩

end Erratum2Counterexample

end Papers.arxiv_2406_04126

end
