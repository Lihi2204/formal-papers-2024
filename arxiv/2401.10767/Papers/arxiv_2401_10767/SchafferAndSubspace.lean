module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Backes, Davor Dragicevic, Mihaly
   Pituk, "Shadowing and hyperbolicity for linear delay difference equations", arXiv:2401.10767v1,
   https://arxiv.org/abs/2401.10767v1, DOI: https://doi.org/10.1017/prm.2024.124. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_10767.Defs
public import Papers.arxiv_2401_10767.SchafferLemma
public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Topology.Algebra.Module.Complement

import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Perron Property and Stable Subspace Covariance

Formalization of Claims `LEM1`, `INV`, `ee`, `subcomplete`, `compcrit`, `covariance`, and the
finite-codimensional topological complement `\eqref{SPLIT}` in Section 2 of Backes, Dragičević,
and Pituk (`arXiv:2401.10767`), using Schäffer's lemma
(`Papers.«arxiv-2401.10767».schaeffers_lemma`) from `SchafferLemma.lean`.

## Main declarations

* `Papers.«arxiv-2401.10767».perron_exists`: existence of a bounded solution to the nonhomogeneous
  equation under shadowing (Claim `LEM1`).
* `Papers.«arxiv-2401.10767».delayEvolOp_preimage_stableSubspace`: backward invariance
  `[T(n, m)]⁻¹(𝒮(n)) = 𝒮(m)` (Claim `INV`).
* `Papers.«arxiv-2401.10767».algebraic_sum_stableSubspace`: algebraic sum decomposition
  `T(n, m) ℬ_r + 𝒮(n) = ℬ_r` (Claim `ee`).
* `Papers.«arxiv-2401.10767».isSubcomplete_stableSubspace`: subcompleteness of `𝒮(m)`
  (Claim `subcomplete`).
* `Papers.«arxiv-2401.10767».isCompactOperator_delayEvolOp`: eventual compactness of `T(n, m)`
  for `n ≥ m + r + 1` (Claim `compcrit`).
* `Papers.«arxiv-2401.10767».stableSubspace_zero_closed_finiteCodim`,
  `Papers.«arxiv-2401.10767».exists_stableSubspace_zero_complement`: closedness, finite
  codimension, and finite-dimensional complement of `𝒮(0)` (Claim `covariance` and `\eqref{SPLIT}`).

## Source correspondence

* `main.tex` (Section 2, lines 365–604):
  - Claim `\ref{LEM1}` (`\eqref{adm}`): `perron_exists`.
  - Claim `\ref{INV}`: `delayEvolOp_preimage_stableSubspace`.
  - Claim `\ref{ee}` (`\eqref{SPL}`): `algebraic_sum_stableSubspace`.
  - Claim `\ref{subcomplete}`: `isSubcomplete_stableSubspace`.
  - Claim `\ref{compcrit}`: `isCompactOperator_delayEvolOp`.
  - Claim `\ref{covariance}` (`\eqref{SPLIT}`): `stableSubspace_zero_closed_finiteCodim`,
    `exists_stableSubspace_zero_complement`.
-/

public section

open Filter Set Metric Topology

namespace Papers.arxiv_2401_10767

section DelayClaims

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Strong recursion for the zero-initial nonhomogeneous forward solution on `ℕ`. -/
private def solveNonhomZeroStep {r : ℕ} (A : Fin (r + 1) → ℕ → (X →L[𝕜] X)) (z : ℕ → X) :
    ℕ → X
  | 0 => 0
  | k + 1 =>
      delayFunctional A k
        (fun θ : DelayIndex r =>
          if (k : ℤ) + θ.1 ≤ 0 then 0
          else solveNonhomZeroStep A z (((k : ℤ) + θ.1).toNat)) + z k
termination_by k => k
decreasing_by
  have hθ := θ.2.2
  omega

/-- Zero-initial solution `y : ℤ → X` of `y(n + 1) = L_n(y_n) + z(n)` with `y(idx) = 0` for
`idx ≤ 0`. -/
private def solveNonhomZero {r : ℕ} (A : Fin (r + 1) → ℕ → (X →L[𝕜] X)) (z : ℕ → X)
    (idx : ℤ) : X :=
  if idx ≤ 0 then 0 else solveNonhomZeroStep A z idx.toNat

private lemma solveNonhomZero_of_nonpos {r : ℕ} (A : Fin (r + 1) → ℕ → (X →L[𝕜] X))
    (z : ℕ → X) {idx : ℤ} (hidx : idx ≤ 0) :
    solveNonhomZero A z idx = 0 :=
  ite_eq_left hidx

private lemma isNonhomDelaySol_solveNonhomZero {r : ℕ}
    (A : Fin (r + 1) → ℕ → (X →L[𝕜] X)) (z : ℕ → X) :
    IsNonhomDelaySol A z 0 (solveNonhomZero A z) := by
  rw [isNonhomDelaySol_iff]
  intro n _
  have hpos : ¬ ((n : ℤ) + 1 ≤ 0) := by omega
  have hnat : ((n : ℤ) + 1).toNat = n + 1 := by omega
  simp only [solveNonhomZero, hpos, ↓reduceIte, hnat, solveNonhomZeroStep]
  congr 2
  ext θ
  simp only [delaySegment_apply, solveNonhomZero]

/-- Perron-type property: under positive shadowing, every bounded forcing `z : ℕ → X` admits a
bounded solution `x : ℤ → X` on `ℤ⁺_{-r}` of `x(n + 1) = L_n(x_n) + z(n)`. -/
theorem perron_exists {r : ℕ} {A : Fin (r + 1) → ℕ → (X →L[𝕜] X)}
    (hshad : IsDelayShadowable A) {z : ℕ → X}
    (hz : BddAbove (Set.range fun n : ℕ => ‖z n‖)) :
    ∃ x : ℤ → X, IsNonhomDelaySol A z 0 x ∧
      BddAbove (Set.range fun k : ℕ => ‖x (-(r : ℤ) + (k : ℤ))‖) := by
  by_cases hz0 : ∀ n : ℕ, z n = 0
  · refine ⟨0, ?_, ⟨0, ?_⟩⟩
    · rw [isNonhomDelaySol_iff]
      intro n _
      simp [hz0 n]
    · rintro _ ⟨k, rfl⟩
      simp
  · push Not at hz0
    obtain ⟨n₀, hn₀⟩ := hz0
    set Mz : ℝ := sSup (Set.range fun n : ℕ => ‖z n‖)
    have hzn₀_pos : 0 < ‖z n₀‖ := norm_pos_iff.mpr hn₀
    have hMz_ge : ∀ n : ℕ, ‖z n‖ ≤ Mz := fun n => le_csSup hz ⟨n, rfl⟩
    have hMz_pos : 0 < Mz := lt_of_lt_of_le hzn₀_pos (hMz_ge n₀)
    obtain ⟨δ, hδ_pos, hδ⟩ := isDelayShadowable_iff.mp hshad 1 zero_lt_one
    let c : 𝕜 := algebraMap ℝ 𝕜 (δ / Mz)
    let cinv : 𝕜 := algebraMap ℝ 𝕜 (Mz / δ)
    have hc_norm : ‖c‖ = δ / Mz := by
      dsimp only [c]
      rw [norm_algebraMap', Real.norm_of_nonneg (div_pos hδ_pos hMz_pos).le]
    have hcinv_norm : ‖cinv‖ = Mz / δ := by
      dsimp only [cinv]
      rw [norm_algebraMap', Real.norm_of_nonneg (div_pos hMz_pos hδ_pos).le]
    have hcinv_c : cinv * c = 1 := by
      simp only [cinv, c, ← map_mul]
      have hmul : Mz / δ * (δ / Mz) = 1 := by field_simp
      rw [hmul, map_one]
    let y : ℤ → X := solveNonhomZero A (c • z)
    have hy_step : ∀ n : ℕ,
        ‖y ((n : ℤ) + 1) - delayFunctional A n (delaySegment r y n)‖ ≤ δ := by
      intro n
      dsimp only [y]
      rw [isNonhomDelaySol_iff.mp (isNonhomDelaySol_solveNonhomZero A (c • z)) n (Nat.zero_le n)]
      simp only [add_sub_cancel_left, Pi.smul_apply, norm_smul, hc_norm]
      calc (δ / Mz) * ‖z n‖ ≤ (δ / Mz) * Mz := by gcongr; exact hMz_ge n
        _ = δ := div_mul_cancel₀ δ hMz_pos.ne'
    obtain ⟨xtilde, hxtilde_sol, hxtilde_close⟩ := hδ y hy_step
    refine ⟨cinv • (y - xtilde), ?_, ?_⟩
    · rw [isNonhomDelaySol_iff]
      intro n hn
      have hy_eq : y ((n : ℤ) + 1) = delayFunctional A n (delaySegment r y n) + (c • z) n :=
        isNonhomDelaySol_iff.mp (isNonhomDelaySol_solveNonhomZero A (c • z)) n hn
      have hx_eq := isDelaySol_iff.mp hxtilde_sol n hn
      simp only [Pi.smul_apply, Pi.sub_apply, delaySegment_smul, delaySegment_sub,
        map_smul, map_sub, hy_eq, hx_eq, smul_sub, smul_add, smul_smul, hcinv_c, one_smul]
      abel
    · refine ⟨Mz / δ, ?_⟩
      rintro _ ⟨k, rfl⟩
      dsimp only
      simp only [Pi.smul_apply, Pi.sub_apply, norm_smul, hcinv_norm]
      have hdiff1 : ‖y (-(r : ℤ) + (k : ℤ)) - xtilde (-(r : ℤ) + (k : ℤ))‖ ≤ 1 := by
        by_cases hkr : (k : ℤ) ≤ (r : ℤ)
        · let θ : DelayIndex r := ⟨-(r : ℤ) + (k : ℤ), by omega, by omega⟩
          have hidx : -(r : ℤ) + (k : ℤ) = (0 : ℕ) + θ.1 := by simp [θ]
          rw [hidx, norm_sub_rev]
          calc ‖xtilde ((0 : ℕ) + θ.1) - y ((0 : ℕ) + θ.1)‖
              = ‖(delaySegment r xtilde 0 - delaySegment r y 0) θ‖ := by simp
            _ ≤ ‖delaySegment r xtilde 0 - delaySegment r y 0‖ := norm_le_pi_norm _ θ
            _ ≤ 1 := hxtilde_close 0
        · let m : ℕ := (k - r : ℕ)
          have hidx : -(r : ℤ) + (k : ℤ) = (m : ℤ) + (zeroDelayIdx r).1 := by
            simp only [m, zeroDelayIdx_coe]
            omega
          rw [hidx, norm_sub_rev]
          calc ‖xtilde ((m : ℤ) + (zeroDelayIdx r).1) - y ((m : ℤ) + (zeroDelayIdx r).1)‖
              = ‖(delaySegment r xtilde m - delaySegment r y m) (zeroDelayIdx r)‖ := by simp
            _ ≤ ‖delaySegment r xtilde m - delaySegment r y m‖ :=
                norm_le_pi_norm _ (zeroDelayIdx r)
            _ ≤ 1 := hxtilde_close m
      calc (Mz / δ) * ‖y (-(r : ℤ) + (k : ℤ)) - xtilde (-(r : ℤ) + (k : ℤ))‖
          ≤ (Mz / δ) * 1 := by gcongr
        _ = Mz / δ := mul_one _

/-- Backward invariance `[T(n, m)]⁻¹(𝒮(n)) = 𝒮(m)` for `m ≤ n`. -/
theorem delayEvolOp_preimage_stableSubspace {r : ℕ} {A : Fin (r + 1) → ℕ → (X →L[𝕜] X)}
    {m n : ℕ} (hmn : m ≤ n) :
    delayEvolOp A n m ⁻¹' (delayStableSubspace A n : Set (DelayPhaseSpace X r)) =
      (delayStableSubspace A m : Set (DelayPhaseSpace X r)) := by
  ext φ
  simp only [Set.mem_preimage, SetLike.mem_coe, mem_delayStableSubspace_iff]
  constructor
  · rintro ⟨C, hC⟩
    let s : Finset ℕ := Finset.Iio (n - m + 1)
    have hs : s.Nonempty := ⟨0, Finset.mem_Iio.mpr (by omega)⟩
    let C₀ : ℝ := s.sup' hs (fun i => ‖delayEvolOp A (m + i) m φ‖)
    refine ⟨max C₀ C, ?_⟩
    rintro _ ⟨j, rfl⟩
    dsimp only
    by_cases hj : j < n - m + 1
    · exact le_max_of_le_left
        (Finset.le_sup' (f := fun i => ‖delayEvolOp A (m + i) m φ‖) (Finset.mem_Iio.mpr hj))
    · have hmj : n ≤ m + j := by omega
      have hsplit : m + j = n + (j - (n - m)) := by omega
      rw [hsplit, ← delayEvolOp_comp_apply A hmn (Nat.le_add_right n _) φ]
      exact le_max_of_le_right (hC ⟨j - (n - m), rfl⟩)
  · rintro ⟨C, hC⟩
    refine ⟨C, ?_⟩
    rintro _ ⟨k, rfl⟩
    dsimp only
    rw [delayEvolOp_comp_apply A hmn (Nat.le_add_right n k) φ]
    have hsplit : n + k = m + ((n - m) + k) := by omega
    rw [hsplit]
    exact hC ⟨(n - m) + k, rfl⟩

/-- Auxiliary `m = 0` case of the algebraic sum decomposition `T(n, 0) ℬ_r + 𝒮(n) = ℬ_r`. -/
private theorem algebraic_sum_stableSubspace_zero {r : ℕ}
    {A : Fin (r + 1) → ℕ → (X →L[𝕜] X)} {K : ℝ} (hA : HasUniformCoeffBound A K)
    (hshad : IsDelayShadowable A) (n : ℕ) :
    LinearMap.range (delayEvolOp A n 0).toLinearMap ⊔ delayStableSubspace A n = ⊤ := by
  rw [eq_top_iff]
  intro φ _
  rcases eq_or_ne n 0 with rfl | hn
  · refine Submodule.mem_sup_left ⟨φ, ?_⟩
    simp
  · let v : ℤ → X := fun idx =>
      if h1 : (n : ℤ) - (r : ℤ) ≤ idx then
        if h2 : idx ≤ (n : ℤ) then φ ⟨idx - (n : ℤ), by omega, by omega⟩ else 0
      else 0
    have hv_seg : delaySegment r v n = φ := by
      ext θ
      simp only [delaySegment_apply, v]
      have hθ1 := θ.2.1
      have hθ2 := θ.2.2
      have h1 : (n : ℤ) - (r : ℤ) ≤ (n : ℤ) + θ.1 := by omega
      have h2 : (n : ℤ) + θ.1 ≤ (n : ℤ) := by omega
      rw [dite_eq_left h1, dite_eq_left h2]
      congr 1
      ext
      simp
    have hv_norm : ∀ idx : ℤ, ‖v idx‖ ≤ ‖φ‖ := by
      intro idx
      dsimp only [v]
      split_ifs with h1 h2
      · exact norm_le_pi_norm φ _
      · simp
      · simp
    have hv_seg_norm : ∀ k : ℕ, ‖delaySegment r v k‖ ≤ ‖φ‖ := fun k =>
      norm_delaySegment_le (norm_nonneg φ) fun θ => hv_norm _
    have hM_nonneg : 0 ≤ ((r + 1 : ℕ) : ℝ) * K :=
      (norm_nonneg _).trans (norm_delayFunctional_le hA 0)
    let z : ℕ → X := fun k =>
      if k < n then 0 else v ((k : ℤ) + 1) - delayFunctional A k (delaySegment r v k)
    have hz_bdd : BddAbove (Set.range fun k : ℕ => ‖z k‖) := by
      refine ⟨‖φ‖ + ((r + 1 : ℕ) : ℝ) * K * ‖φ‖, ?_⟩
      rintro _ ⟨k, rfl⟩
      dsimp only [z]
      split_ifs with hk
      · simp only [norm_zero]
        positivity
      · calc ‖v ((k : ℤ) + 1) - delayFunctional A k (delaySegment r v k)‖
            ≤ ‖v ((k : ℤ) + 1)‖ + ‖delayFunctional A k (delaySegment r v k)‖ := norm_sub_le _ _
          _ ≤ ‖φ‖ + ‖delayFunctional A k‖ * ‖delaySegment r v k‖ :=
              add_le_add (hv_norm _) (ContinuousLinearMap.le_opNorm _ _)
          _ ≤ ‖φ‖ + ((r + 1 : ℕ) : ℝ) * K * ‖φ‖ := by
              gcongr
              · exact norm_delayFunctional_le hA k
              · exact hv_seg_norm k
    obtain ⟨x, hx_nonhom, Cx, hCx⟩ := perron_exists hshad hz_bdd
    have hx_hom_pre : ∀ k : ℕ, k < n →
        x ((k : ℤ) + 1) = delayFunctional A k (delaySegment r x k) := by
      intro k hk
      have h1 := isNonhomDelaySol_iff.mp hx_nonhom k (Nat.zero_le k)
      simp only [z, hk, ↓reduceIte, add_zero] at h1
      exact h1
    have hx_init : ∀ idx : ℤ, -(r : ℤ) ≤ idx → idx ≤ (n : ℤ) →
        x idx = solveDelayFrom A 0 (delaySegment r x 0) idx := by
      intro idx hlo hhi
      by_cases hle0 : idx ≤ 0
      · have hθ : idx - 0 ∈ Set.Icc (-(r : ℤ)) 0 := ⟨by omega, by omega⟩
        have hidx : idx = (0 : ℕ) + (⟨idx - 0, hθ⟩ : DelayIndex r).1 := by simp
        rw [hidx, solveDelayFrom_initial, delaySegment_apply]
      · push Not at hle0
        obtain ⟨k, rfl⟩ : ∃ k : ℕ, idx = (k + 1 : ℕ) := ⟨(idx - 1).toNat, by omega⟩
        clear hle0
        induction k using Nat.strong_induction_on with
        | ind k ih =>
          have hk_lt : k < n := by omega
          have hk1 : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; ring
          rw [hk1, hx_hom_pre k hk_lt, solveDelayFrom_succ A 0 k (Nat.zero_le k)]
          congr 1
          ext θ
          simp only [delaySegment_apply]
          have hθ1 := θ.2.1
          have hθ2 := θ.2.2
          by_cases hle' : (k : ℤ) + θ.1 ≤ 0
          · have hθ' : (k : ℤ) + θ.1 - 0 ∈ Set.Icc (-(r : ℤ)) 0 := ⟨by omega, by omega⟩
            have hrew : (k : ℤ) + θ.1 =
                (0 : ℕ) + (⟨(k : ℤ) + θ.1 - 0, hθ'⟩ : DelayIndex r).1 := by simp
            rw [hrew, solveDelayFrom_initial, delaySegment_apply]
          · push Not at hle'
            obtain ⟨j, hjlt, hj⟩ :
                ∃ j : ℕ, j < k ∧ (k : ℤ) + θ.1 = (j + 1 : ℕ) :=
              ⟨((k : ℤ) + θ.1 - 1).toNat, by omega, by omega⟩
            rw [hj]
            exact ih j hjlt (by omega) (by omega)
    have hxn : delaySegment r x n = delayEvolOp A n 0 (delaySegment r x 0) := by
      ext θ
      have hθ1 := θ.2.1
      have hθ2 := θ.2.2
      simp only [delaySegment_apply, delayEvolOp_apply]
      exact hx_init ((n : ℤ) + θ.1) (by omega) (by omega)
    have hxv_sol : IsDelaySol A n (x - v) := by
      rw [isDelaySol_iff]
      intro k hk
      have hnotlt : ¬ k < n := not_lt.mpr hk
      have hx_k := isNonhomDelaySol_iff.mp hx_nonhom k (Nat.zero_le k)
      have hz_k : z k = v ((k : ℤ) + 1) - delayFunctional A k (delaySegment r v k) :=
        ite_eq_right hnotlt
      simp only [Pi.sub_apply, delaySegment_sub, map_sub, hx_k, hz_k]
      abel
    have hstable : φ - delaySegment r x n ∈ delayStableSubspace A n := by
      have hneg : delaySegment r x n - φ ∈ delayStableSubspace A n := by
        rw [mem_delayStableSubspace_iff]
        refine ⟨max Cx 0 + ‖φ‖, ?_⟩
        rintro _ ⟨j, rfl⟩
        dsimp only
        have hev := delayEvolOp_apply_of_isDelaySol (Nat.le_add_right n j) hxv_sol
        rw [delaySegment_sub, hv_seg] at hev
        rw [hev]
        refine norm_delaySegment_le (by positivity) fun θ => ?_
        have hθ1 := θ.2.1
        let idx_k : ℕ := ((n + j : ℕ) + (r : ℕ) + θ.1).toNat
        have hidx_eq : ((n + j : ℕ) : ℤ) + θ.1 = -(r : ℤ) + (idx_k : ℤ) := by
          simp only [idx_k]
          omega
        simp only [Pi.sub_apply]
        calc ‖x (((n + j : ℕ) : ℤ) + θ.1) - v (((n + j : ℕ) : ℤ) + θ.1)‖
            ≤ ‖x (((n + j : ℕ) : ℤ) + θ.1)‖ + ‖v (((n + j : ℕ) : ℤ) + θ.1)‖ := norm_sub_le _ _
          _ ≤ Cx + ‖φ‖ := by
              refine add_le_add ?_ (hv_norm _)
              rw [hidx_eq]
              exact hCx ⟨idx_k, rfl⟩
          _ ≤ max Cx 0 + ‖φ‖ := by gcongr; exact le_max_left Cx 0
      simpa using (delayStableSubspace A n).neg_mem hneg
    have hdecomp : φ = delayEvolOp A n 0 (delaySegment r x 0) + (φ - delaySegment r x n) := by
      rw [← hxn]
      abel
    rw [hdecomp]
    exact Submodule.add_mem_sup ⟨delaySegment r x 0, rfl⟩ hstable

/-- Algebraic sum decomposition `T(n, m) ℬ_r + 𝒮(n) = ℬ_r` for `m ≤ n`. -/
theorem algebraic_sum_stableSubspace {r : ℕ} {A : Fin (r + 1) → ℕ → (X →L[𝕜] X)} {K : ℝ}
    (hA : HasUniformCoeffBound A K) (hshad : IsDelayShadowable A) {m n : ℕ} (hmn : m ≤ n) :
    LinearMap.range (delayEvolOp A n m).toLinearMap ⊔ delayStableSubspace A n = ⊤ := by
  have h0 := algebraic_sum_stableSubspace_zero hA hshad n
  have hcomp : LinearMap.range (delayEvolOp A n 0).toLinearMap ≤
      LinearMap.range (delayEvolOp A n m).toLinearMap := by
    rintro _ ⟨φ, rfl⟩
    refine ⟨delayEvolOp A m 0 φ, ?_⟩
    exact delayEvolOp_comp_apply A (Nat.zero_le m) hmn φ
  exact top_unique (h0.symm.trans_le (sup_le_sup_right hcomp _))

/-- Interpret `f : BoundedContinuousFunction ℕ X` as a sequence `ℤ → X` supported on
`[m - r, ∞)`. -/
private def seqOfBcf {r : ℕ} (m : ℕ) (f : BoundedContinuousFunction ℕ X) (idx : ℤ) : X :=
  if (m : ℤ) - (r : ℤ) ≤ idx then f (idx - ((m : ℤ) - (r : ℤ))).toNat else 0

private lemma seqOfBcf_apply_ge {r : ℕ} (m : ℕ) (f : BoundedContinuousFunction ℕ X) {idx : ℤ}
    (h : (m : ℤ) - (r : ℤ) ≤ idx) :
    seqOfBcf (r := r) m f idx = f (idx - ((m : ℤ) - (r : ℤ))).toNat :=
  ite_eq_left h

private lemma seqOfBcf_add {r : ℕ} (m : ℕ) (f g : BoundedContinuousFunction ℕ X) (idx : ℤ) :
    seqOfBcf (r := r) m (f + g) idx = seqOfBcf (r := r) m f idx + seqOfBcf (r := r) m g idx := by
  dsimp only [seqOfBcf]
  split_ifs
  · exact congr_fun (FunLike.coe_add f g) _
  · simp

private lemma seqOfBcf_smul {r : ℕ} (m : ℕ) (c : 𝕜) (f : BoundedContinuousFunction ℕ X)
    (idx : ℤ) :
    seqOfBcf (r := r) m (c • f) idx = c • seqOfBcf (r := r) m f idx := by
  dsimp only [seqOfBcf]
  split_ifs
  · exact congr_fun (FunLike.coe_smul c f) _
  · simp

/-- Closed subspace of `BoundedContinuousFunction ℕ X` consisting of bounded solutions of
`x(n + 1) = L_n(x_n)` for `n ≥ m`. -/
private def stableSolSubmodule {r : ℕ} (A : Fin (r + 1) → ℕ → (X →L[𝕜] X)) (m : ℕ) :
    Submodule 𝕜 (BoundedContinuousFunction ℕ X) where
  carrier := { f | ∀ n : ℕ, m ≤ n →
    seqOfBcf (r := r) m f ((n : ℤ) + 1) =
      delayFunctional A n (delaySegment r (seqOfBcf (r := r) m f) n) }
  zero_mem' n _ := by
    simp [seqOfBcf, delaySegment_apply]
  add_mem' {f g} hf hg n hn := by
    have hseg : delaySegment r (seqOfBcf (r := r) m (f + g)) n =
        delaySegment r (seqOfBcf (r := r) m f) n +
          delaySegment r (seqOfBcf (r := r) m g) n := by
      ext θ
      simp only [delaySegment_apply, Pi.add_apply]
      exact seqOfBcf_add m f g _
    rw [seqOfBcf_add, hseg, map_add, hf n hn, hg n hn]
  smul_mem' c {f} hf n hn := by
    have hseg : delaySegment r (seqOfBcf (r := r) m (c • f)) n =
        c • delaySegment r (seqOfBcf (r := r) m f) n := by
      ext θ
      simp only [delaySegment_apply, Pi.smul_apply]
      exact seqOfBcf_smul m c f _
    rw [seqOfBcf_smul, hseg, map_smul, hf n hn]

private lemma isClosed_stableSolSubmodule {r : ℕ} (A : Fin (r + 1) → ℕ → (X →L[𝕜] X))
    (m : ℕ) :
    IsClosed (stableSolSubmodule A m : Set (BoundedContinuousFunction ℕ X)) := by
  have heq : (stableSolSubmodule A m : Set (BoundedContinuousFunction ℕ X)) =
      ⋂ (n : ℕ) (_ : m ≤ n),
        { f : BoundedContinuousFunction ℕ X |
          seqOfBcf (r := r) m f ((n : ℤ) + 1) =
            delayFunctional A n (delaySegment r (seqOfBcf (r := r) m f) n) } := by
    ext f
    simp only [Set.mem_iInter]
    rfl
  rw [heq]
  refine isClosed_iInter fun n => isClosed_iInter fun hn => ?_
  have hcont_eval : ∀ idx : ℤ, (m : ℤ) - (r : ℤ) ≤ idx →
      Continuous (fun f : BoundedContinuousFunction ℕ X => seqOfBcf (r := r) m f idx) := by
    intro idx hidx
    have hfun : (fun f : BoundedContinuousFunction ℕ X => seqOfBcf (r := r) m f idx) =
        fun f => BoundedContinuousFunction.evalCLM 𝕜
          (idx - ((m : ℤ) - (r : ℤ))).toNat f := by
      ext f
      exact seqOfBcf_apply_ge m f hidx
    rw [hfun]
    exact (BoundedContinuousFunction.evalCLM 𝕜 _).continuous
  refine isClosed_eq (hcont_eval ((n : ℤ) + 1) (by omega)) ?_
  refine (delayFunctional A n).continuous.comp ?_
  refine continuous_pi fun θ => ?_
  have hθ := θ.2.1
  have hseg_eval : (fun f : BoundedContinuousFunction ℕ X =>
      delaySegment r (seqOfBcf (r := r) m f) n θ) =
      fun f => seqOfBcf (r := r) m f ((n : ℤ) + θ.1) := by
    ext f
    exact delaySegment_apply r (seqOfBcf (r := r) m f) n θ
  rw [hseg_eval]
  exact hcont_eval ((n : ℤ) + θ.1) (by omega)

/-- Subcompleteness of the stable subspace `𝒮(m)` in `ℬ_r` for every `m : ℕ`. -/
theorem isSubcomplete_stableSubspace [CompleteSpace X] {r : ℕ}
    (A : Fin (r + 1) → ℕ → (X →L[𝕜] X)) (m : ℕ) :
    IsSubcompleteSubspace (delayStableSubspace A m) := by
  rw [isSubcompleteSubspace_iff]
  have : CompleteSpace (stableSolSubmodule A m) :=
    (isClosed_stableSolSubmodule A m).completeSpace_coe
  let evalSeg : BoundedContinuousFunction ℕ X →L[𝕜] DelayPhaseSpace X r :=
    ContinuousLinearMap.pi fun θ : DelayIndex r =>
      BoundedContinuousFunction.evalCLM 𝕜
        (((m : ℤ) + θ.1) - ((m : ℤ) - (r : ℤ))).toNat
  let Φ : stableSolSubmodule A m →L[𝕜] DelayPhaseSpace X r :=
    evalSeg.comp (stableSolSubmodule A m).subtypeL
  refine ⟨stableSolSubmodule A m, inferInstance, inferInstance, this, Φ, ?_⟩
  ext φ
  simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, Φ, evalSeg,
    ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
  constructor
  · rintro ⟨⟨f, hf⟩, rfl⟩
    rw [mem_delayStableSubspace_iff]
    have hseg : (ContinuousLinearMap.pi fun θ : DelayIndex r =>
        BoundedContinuousFunction.evalCLM 𝕜
          (((m : ℤ) + θ.1) - ((m : ℤ) - (r : ℤ))).toNat) f =
        delaySegment r (seqOfBcf (r := r) m f) m := by
      ext θ
      have hθ := θ.2.1
      simp only [ContinuousLinearMap.pi_apply, BoundedContinuousFunction.evalCLM_apply,
        delaySegment_apply]
      exact (seqOfBcf_apply_ge m f (by omega)).symm
    rw [hseg]
    have hagree : ∀ idx : ℤ, (m : ℤ) - (r : ℤ) ≤ idx →
        seqOfBcf (r := r) m f idx =
          solveDelayFrom A m (delaySegment r (seqOfBcf (r := r) m f) m) idx := by
      intro idx hlo
      by_cases hle : idx ≤ (m : ℤ)
      · have hθ : idx - (m : ℤ) ∈ Set.Icc (-(r : ℤ)) 0 := ⟨by omega, by omega⟩
        have hidx : idx = (m : ℤ) + (⟨idx - (m : ℤ), hθ⟩ : DelayIndex r).1 := by simp
        rw [hidx, solveDelayFrom_initial, delaySegment_apply]
      · push Not at hle
        obtain ⟨k, rfl⟩ : ∃ k : ℕ, idx = (m : ℤ) + (k + 1 : ℕ) :=
          ⟨(idx - (m : ℤ) - 1).toNat, by omega⟩
        induction k using Nat.strong_induction_on with
        | ind k ih =>
          have hk : (m : ℤ) + (k + 1 : ℕ) = ((m + k : ℕ) : ℤ) + 1 := by push_cast; ring
          rw [hk, hf (m + k) (Nat.le_add_right m k),
            solveDelayFrom_succ A m (m + k) (Nat.le_add_right m k)]
          congr 1
          ext θ
          simp only [delaySegment_apply]
          have hθ1 := θ.2.1
          have hθ2 := θ.2.2
          by_cases hle' : ((m + k : ℕ) : ℤ) + θ.1 ≤ (m : ℤ)
          · have hθ' : ((m + k : ℕ) : ℤ) + θ.1 - (m : ℤ) ∈ Set.Icc (-(r : ℤ)) 0 :=
              ⟨by omega, by omega⟩
            have hrew : ((m + k : ℕ) : ℤ) + θ.1 =
                (m : ℤ) + (⟨((m + k : ℕ) : ℤ) + θ.1 - (m : ℤ), hθ'⟩ : DelayIndex r).1 := by simp
            rw [hrew, solveDelayFrom_initial, delaySegment_apply]
          · push Not at hle'
            obtain ⟨j, hjlt, hj⟩ :
                ∃ j : ℕ, j < k ∧ ((m + k : ℕ) : ℤ) + θ.1 = (m : ℤ) + (j + 1 : ℕ) :=
              ⟨(((m + k : ℕ) : ℤ) + θ.1 - (m : ℤ) - 1).toNat, by omega, by omega⟩
            rw [hj]
            exact ih j hjlt (by omega) (by omega)
    refine ⟨‖f‖, ?_⟩
    rintro _ ⟨k, rfl⟩
    dsimp only
    have hev : delayEvolOp A (m + k) m (delaySegment r (seqOfBcf (r := r) m f) m) =
        delaySegment r (seqOfBcf (r := r) m f) (m + k) := by
      ext θ
      have hθ := θ.2.1
      simp only [delayEvolOp_apply, delaySegment_apply]
      exact (hagree (((m + k : ℕ) : ℤ) + θ.1) (by omega)).symm
    rw [hev]
    refine norm_delaySegment_le (norm_nonneg f) fun θ => ?_
    have hθ := θ.2.1
    rw [seqOfBcf_apply_ge m f (by omega)]
    exact f.norm_coe_le_norm _
  · intro hφ
    rw [mem_delayStableSubspace_iff] at hφ
    obtain ⟨C₀, hC₀⟩ := hφ
    let C : ℝ := max C₀ 0
    let g : ℕ → X := fun j => solveDelayFrom A m φ ((m : ℤ) - (r : ℤ) + (j : ℤ))
    have hg_bdd : ∀ j : ℕ, ‖g j‖ ≤ C := by
      intro j
      dsimp only [g]
      by_cases hjr : (j : ℤ) ≤ (r : ℤ)
      · let θ : DelayIndex r := ⟨-(r : ℤ) + (j : ℤ), by omega, by omega⟩
        have hidx : (m : ℤ) - (r : ℤ) + (j : ℤ) = ((m + 0 : ℕ) : ℤ) + θ.1 := by
          simp only [θ, Nat.add_zero]
          omega
        rw [hidx]
        calc ‖solveDelayFrom A m φ (((m + 0 : ℕ) : ℤ) + θ.1)‖
            ≤ ‖delayEvolOp A (m + 0) m φ‖ := by
              rw [delayEvolOp_apply]
              exact norm_apply_le_norm_delaySegment r _ _ θ
          _ ≤ C₀ := hC₀ ⟨0, rfl⟩
          _ ≤ C := le_max_left C₀ 0
      · let k : ℕ := j - r
        have hidx : (m : ℤ) - (r : ℤ) + (j : ℤ) = ((m + k : ℕ) : ℤ) + (zeroDelayIdx r).1 := by
          simp only [k, zeroDelayIdx_coe]
          omega
        rw [hidx]
        calc ‖solveDelayFrom A m φ (((m + k : ℕ) : ℤ) + (zeroDelayIdx r).1)‖
            ≤ ‖delayEvolOp A (m + k) m φ‖ := by
              rw [delayEvolOp_apply]
              exact norm_apply_le_norm_delaySegment r _ _ (zeroDelayIdx r)
          _ ≤ C₀ := hC₀ ⟨k, rfl⟩
          _ ≤ C := le_max_left C₀ 0
    let f : BoundedContinuousFunction ℕ X :=
      BoundedContinuousFunction.ofNormedAddCommGroup g continuous_of_discreteTopology C hg_bdd
    have hf_eq : ∀ idx : ℤ, (m : ℤ) - (r : ℤ) ≤ idx →
        seqOfBcf (r := r) m f idx = solveDelayFrom A m φ idx := by
      intro idx hidx
      rw [seqOfBcf_apply_ge m f hidx]
      simp only [f, BoundedContinuousFunction.coe_ofNormedAddCommGroup, g]
      congr 1
      omega
    have hf_sol : f ∈ stableSolSubmodule A m := by
      intro n hn
      have hseg : delaySegment r (seqOfBcf (r := r) m f) n =
          delaySegment r (solveDelayFrom A m φ) n := by
        ext θ
        have hθ := θ.2.1
        simp only [delaySegment_apply]
        exact hf_eq _ (by omega)
      rw [hf_eq ((n : ℤ) + 1) (by omega), hseg]
      exact solveDelayFrom_succ A m n hn φ
    refine ⟨⟨f, hf_sol⟩, ?_⟩
    ext θ
    have hθ := θ.2.1
    simp only [ContinuousLinearMap.pi_apply, BoundedContinuousFunction.evalCLM_apply]
    have h1 := hf_eq ((m : ℤ) + θ.1) (by omega)
    rw [seqOfBcf_apply_ge m f (by omega)] at h1
    rw [h1]
    exact solveDelayFrom_initial A m φ θ

/-- If every coefficient operator `A_j(n)` is compact, then `T(n, m)` is a compact operator
whenever `n ≥ m + r + 1`. -/
theorem isCompactOperator_delayEvolOp {r : ℕ} {A : Fin (r + 1) → ℕ → (X →L[𝕜] X)}
    (hcomp : ∀ (j : Fin (r + 1)) (n : ℕ), IsCompactOperator (A j n))
    {m n : ℕ} (hmn : m + r + 1 ≤ n) :
    IsCompactOperator (delayEvolOp A n m) := by
  have hL_comp : ∀ k : ℕ, IsCompactOperator (delayFunctional A k) := by
    intro k
    refine (isCompactOperator_iff_isCompact_closure_image_closedBall
      (delayFunctional A k).toLinearMap zero_lt_one).mpr ?_
    let Kj : Fin (r + 1) → Set X := fun j =>
      closure (A j k '' Metric.closedBall (0 : X) 1)
    have hKj_comp : ∀ j : Fin (r + 1), IsCompact (Kj j) := fun j =>
      (hcomp j k).isCompact_closure_image_closedBall 1
    have hcont_sum : ∀ s : Finset (Fin (r + 1)),
        Continuous (fun f : Fin (r + 1) → X => ∑ j ∈ s, f j) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (continuous_apply a).add ih
    let Ksum : Set X := (fun f : Fin (r + 1) → X => ∑ j : Fin (r + 1), f j) ''
      Set.pi Set.univ Kj
    have hKsum_comp : IsCompact Ksum :=
      (isCompact_univ_pi hKj_comp).image (hcont_sum Finset.univ)
    refine hKsum_comp.closure_of_subset ?_
    rintro _ ⟨φ, hφ, rfl⟩
    rw [mem_closedBall_zero_iff] at hφ
    refine ⟨fun j => A j k (φ (negDelayIdx j)), fun j _ => ?_, ?_⟩
    · refine subset_closure ⟨φ (negDelayIdx j), ?_, rfl⟩
      rw [mem_closedBall_zero_iff]
      exact (norm_le_pi_norm φ (negDelayIdx j)).trans hφ
    · exact (delayFunctional_apply A k φ).symm
  have hT1_comp : IsCompactOperator (delayEvolOp A (m + r + 1) m) := by
    refine (isCompactOperator_iff_isCompact_closure_image_closedBall
      (delayEvolOp A (m + r + 1) m).toLinearMap zero_lt_one).mpr ?_
    let kIdx : DelayIndex r → ℕ := fun θ => (r + θ.1).toNat
    let Kset : DelayIndex r → Set X := fun θ =>
      closure (delayFunctional A (m + kIdx θ) ''
        Metric.closedBall (0 : DelayPhaseSpace X r) ‖delayEvolOp A (m + kIdx θ) m‖)
    have hK_comp : IsCompact (Set.pi Set.univ Kset) :=
      isCompact_univ_pi fun θ =>
        (hL_comp (m + kIdx θ)).isCompact_closure_image_closedBall _
    refine hK_comp.closure_of_subset ?_
    rintro _ ⟨φ, hφ, rfl⟩ θ _
    rw [mem_closedBall_zero_iff] at hφ
    have hθ1 := θ.2.1
    have hθ2 := θ.2.2
    have hk_le : kIdx θ ≤ r := by simp only [kIdx]; omega
    have hidx : ((m + r + 1 : ℕ) : ℤ) + θ.1 = ((m + kIdx θ : ℕ) : ℤ) + 1 := by
      simp only [kIdx]
      omega
    change delayEvolOp A (m + r + 1) m φ θ ∈ Kset θ
    rw [delayEvolOp_apply, delaySegment_apply, hidx,
      solveDelayFrom_succ A m (m + kIdx θ) (Nat.le_add_right m _), ← delayEvolOp_apply]
    refine subset_closure ⟨delayEvolOp A (m + kIdx θ) m φ, ?_, rfl⟩
    rw [mem_closedBall_zero_iff]
    calc ‖delayEvolOp A (m + kIdx θ) m φ‖
        ≤ ‖delayEvolOp A (m + kIdx θ) m‖ * ‖φ‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖delayEvolOp A (m + kIdx θ) m‖ * 1 := by gcongr
      _ = ‖delayEvolOp A (m + kIdx θ) m‖ := mul_one _
  rw [← delayEvolOp_comp A (Nat.le_add_right m (r + 1)) hmn]
  exact hT1_comp.clm_comp (delayEvolOp A n (m + r + 1))

end DelayClaims

section Covariance

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private lemma transitionOp_delayEvolOp_eq {r : ℕ} (A : Fin (r + 1) → ℕ → (X →L[𝕜] X)) (n : ℕ) :
    transitionOp (fun k : ℕ => delayEvolOp A ((k + 1) * (r + 1)) (k * (r + 1))) n 0 =
      delayEvolOp A (n * (r + 1)) 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [transitionOp_succ_left _ (Nat.zero_le n), ih]
    exact delayEvolOp_comp A (Nat.zero_le _) (Nat.mul_le_mul_right (r + 1) (Nat.le_succ n))

/-- Under compactness, uniform coefficient bounds, and positive shadowing, the stable subspace
`𝒮(0)` is closed and has finite codimension in `ℬ_r`. -/
theorem stableSubspace_zero_closed_finiteCodim [CompleteSpace X] {r : ℕ}
    {A : Fin (r + 1) → ℕ → (X →L[𝕜] X)} {K : ℝ}
    (hcomp : ∀ (j : Fin (r + 1)) (n : ℕ), IsCompactOperator (A j n))
    (hA : HasUniformCoeffBound A K) (hshad : IsDelayShadowable A) :
    IsClosed (delayStableSubspace A 0 : Set (DelayPhaseSpace X r)) ∧
      FiniteDimensional 𝕜 (DelayPhaseSpace X r ⧸ delayStableSubspace A 0) := by
  let 𝒜 : ℕ → (DelayPhaseSpace X r →L[𝕜] DelayPhaseSpace X r) :=
    fun n => delayEvolOp A ((n + 1) * (r + 1)) (n * (r + 1))
  let Y : ℕ → Submodule 𝕜 (DelayPhaseSpace X r) :=
    fun n => delayStableSubspace A (n * (r + 1))
  have h10 : transitionOp 𝒜 1 0 = delayEvolOp A (r + 1) 0 := by
    rw [transitionOp_succ_left 𝒜 (Nat.zero_le 0)]
    simp [𝒜]
  have hcomp_10 : IsCompactOperator (transitionOp 𝒜 1 0) := by
    rw [h10]
    exact isCompactOperator_delayEvolOp hcomp (by omega)
  have h0_eq : Y 0 = delayStableSubspace A 0 := by simp [Y]
  rw [← h0_eq]
  have hres := schaeffers_lemma 𝒜 Y
    (fun n => isSubcomplete_stableSubspace A (n * (r + 1)))
    (fun n => delayEvolOp_preimage_stableSubspace (Nat.mul_le_mul_right (r + 1) (Nat.le_succ n)))
    (fun n => by
      have htr : transitionOp 𝒜 n 0 = delayEvolOp A (n * (r + 1)) 0 :=
        transitionOp_delayEvolOp_eq A n
      rw [htr]
      exact algebraic_sum_stableSubspace hA hshad (Nat.zero_le _))
    zero_lt_one hcomp_10 0
  exact ⟨hres.1, hres.2.1⟩

/-- Existence of a finite-dimensional topological complement `𝒰` of `𝒮(0)`. -/
theorem exists_stableSubspace_zero_complement [CompleteSpace X] {r : ℕ}
    {A : Fin (r + 1) → ℕ → (X →L[𝕜] X)} {K : ℝ}
    (hcomp : ∀ (j : Fin (r + 1)) (n : ℕ), IsCompactOperator (A j n))
    (hA : HasUniformCoeffBound A K) (hshad : IsDelayShadowable A) :
    ∃ U₀ : Submodule 𝕜 (DelayPhaseSpace X r),
      IsCompl (delayStableSubspace A 0) U₀ ∧ FiniteDimensional 𝕜 U₀ := by
  obtain ⟨_, hfd_quot⟩ := stableSubspace_zero_closed_finiteCodim hcomp hA hshad
  obtain ⟨U₀, hcompl⟩ := (delayStableSubspace A 0).exists_isCompl
  exact ⟨U₀, hcompl, ((delayStableSubspace A 0).quotientEquivOfIsCompl U₀ hcompl).finiteDimensional⟩

end Covariance

end Papers.arxiv_2401_10767
