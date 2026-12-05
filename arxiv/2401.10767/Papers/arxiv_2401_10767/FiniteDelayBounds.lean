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
public import Papers.arxiv_2401_10767.FiniteDelayDichotomy

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Exponential Bounds and Dichotomy from Shadowing for Finite-Delay Equations

Formalization of uniform boundedness and exponential estimates along the stable and unstable
subspaces, uniform boundedness of the dichotomy projections, and the implication `(i) ⇒ (ii)` of
Theorem `mainresult1` for nonautonomous linear difference equations with finite delays in Section 2
of Backes, Dragičević, and Pituk (`arXiv:2401.10767`).

## Main declarations

* `Papers.«arxiv-2401.10767».uniform_bound_stable`: uniform bound on `T(n, m)|_{𝒮(m)}` for
  `m ≤ n` (`Claim \ref{C}`).
* `Papers.«arxiv-2401.10767».exp_est_stable`: exponential decay of `T(n, m)|_{𝒮(m)}` for
  `m ≤ n` (`Claim \ref{exp est stable}`).
* `Papers.«arxiv-2401.10767».uniform_bound_unstable`: uniform bound on
  `T(n, m)|_{𝒰(m)}` for `n ≤ m` (`Claim \ref{C-U}`).
* `Papers.«arxiv-2401.10767».exp_est_unstable`: backward exponential decay of
  `T(n, m)|_{𝒰(m)}` for `n ≤ m` (`Claim \ref{exp est unstable}`).
* `Papers.«arxiv-2401.10767».uniform_bound_delayDichotomyProj`: uniform bound on the dichotomy
  projections `P_n` (`Claim \ref{Claim: projectionsbounded}`).
* `Papers.«arxiv-2401.10767».hasDelayExponentialDichotomy_of_isDelayShadowable`: shadowing implies
  exponential dichotomy under compact, uniformly bounded coefficients (`Theorem \ref{mainresult1}`,
  `(i) ⇒ (ii)`).

## Source correspondence

* `main.tex` (Section 2, lines 682–1121):
  - Claim `\ref{C}`: `uniform_bound_stable`.
  - Claim `\ref{exp est stable}`: `exp_est_stable`.
  - Claim `\ref{C-U}`: `uniform_bound_unstable`.
  - Claim `\ref{exp est unstable}`: `exp_est_unstable`.
  - Claim `\ref{Claim: projectionsbounded}`: `uniform_bound_delayDichotomyProj`.
  - Proof of Theorem `\ref{mainresult1}` (`(i) ⇒ (ii)`):
    `hasDelayExponentialDichotomy_of_isDelayShadowable`.
-/

public section

open Filter Set

namespace Papers.arxiv_2401_10767

section Bounds

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private lemma coeff_M_ge_one {r : ℕ} {A : Fin (r + 1) → ℕ → (X →L[𝕜] X)} {K : ℝ}
    (hA : HasUniformCoeffBound A K) : 1 ≤ ((r + 1 : ℕ) : ℝ) * K := by
  have hK : 1 ≤ K := (hasUniformCoeffBound_iff.mp hA).1
  have hr1 : (1 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos r
  nlinarith

private lemma omega_nonneg {r : ℕ} {A : Fin (r + 1) → ℕ → (X →L[𝕜] X)} {K : ℝ}
    (hA : HasUniformCoeffBound A K) :
    0 ≤ Real.log (((r + 1 : ℕ) : ℝ) * K * (1 + (r : ℝ))) := by
  have hM := coeff_M_ge_one hA
  have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  exact Real.log_nonneg (by nlinarith)

private lemma norm_delayEvolOp_le_exp_omega_r {r : ℕ} {A : Fin (r + 1) → ℕ → (X →L[𝕜] X)} {K : ℝ}
    (hA : HasUniformCoeffBound A K) {m k : ℕ} (hmk : m ≤ k) (hkr : k ≤ m + r)
    (φ : DelayPhaseSpace X r) :
    ‖delayEvolOp A k m φ‖ ≤
      Real.exp (Real.log (((r + 1 : ℕ) : ℝ) * K * (1 + (r : ℝ))) * (r : ℝ)) * ‖φ‖ := by
  calc ‖delayEvolOp A k m φ‖
      ≤ ‖delayEvolOp A k m‖ * ‖φ‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ Real.exp (Real.log (((r + 1 : ℕ) : ℝ) * K * (1 + (r : ℝ))) * ((k - m : ℕ) : ℝ)) *
          ‖φ‖ :=
        mul_le_mul_of_nonneg_right (norm_delayEvolOp_le hA hmk) (norm_nonneg φ)
    _ ≤ Real.exp (Real.log (((r + 1 : ℕ) : ℝ) * K * (1 + (r : ℝ))) * (r : ℝ)) * ‖φ‖ := by
        gcongr
        · exact omega_nonneg hA
        · exact_mod_cast (by omega : k - m ≤ r)

private lemma mul_norm_le_norm_of_pointwise {r : ℕ} {c : ℝ} (hc : 0 ≤ c)
    {ψ η : DelayPhaseSpace X r} (h : ∀ θ : DelayIndex r, c * ‖ψ θ‖ ≤ ‖η θ‖) :
    c * ‖ψ‖ ≤ ‖η‖ := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp [norm_nonneg η]
  · have hpi : ‖ψ‖ ≤ ‖η‖ / c :=
      (pi_norm_le_iff_of_nonneg (div_nonneg (norm_nonneg η) hc)).mpr fun θ =>
        (le_div_iff₀ hc_pos).mpr (by rw [mul_comm]; exact (h θ).trans (norm_le_pi_norm η θ))
    rw [mul_comm]
    exact (le_div_iff₀ hc_pos).mp hpi

private lemma bddAbove_of_support_lt {r N : ℕ} {x : ℤ → X}
    (hzero : ∀ k : ℕ, N ≤ k → x (-(r : ℤ) + (k : ℤ)) = 0) :
    BddAbove (Set.range fun k : ℕ => ‖x (-(r : ℤ) + (k : ℤ))‖) := by
  let s : Finset ℕ := Finset.range (N + 1)
  have hs : s.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
  refine ⟨s.sup' hs (fun k => ‖x (-(r : ℤ) + (k : ℤ))‖), ?_⟩
  rintro _ ⟨k, rfl⟩
  dsimp only
  by_cases hk : k < N + 1
  · exact Finset.le_sup' (fun j : ℕ => ‖x (-(r : ℤ) + (j : ℤ))‖) (Finset.mem_range.mpr hk)
  · rw [hzero k (by omega), norm_zero]
    exact le_trans (norm_nonneg _)
      (Finset.le_sup' (fun j : ℕ => ‖x (-(r : ℤ) + (j : ℤ))‖)
        (Finset.mem_range.mpr (Nat.succ_pos N)))

private lemma exp_neg_div_le {k N d : ℕ} (hN : 0 < N) (hd : d < (k + 1) * N) :
    Real.exp (-(k : ℝ)) ≤ Real.exp 1 * Real.exp (-(1 / (N : ℝ)) * (d : ℝ)) := by
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hN' : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hlt : (d : ℝ) < ((k : ℝ) + 1) * (N : ℝ) := by exact_mod_cast hd
  have hdiv : (d : ℝ) / (N : ℝ) < (k : ℝ) + 1 := (div_lt_iff₀ hN').mpr hlt
  linarith [show -(1 / (N : ℝ)) * (d : ℝ) = -((d : ℝ) / (N : ℝ)) by ring]

/-- Forward evolution along the stable subspace is uniformly bounded (`m ≤ n`). -/
theorem uniform_bound_stable [CompleteSpace X] {r : ℕ}
    {A : Fin (r + 1) → ℕ → (X →L[𝕜] X)} {K : ℝ}
    (hA : HasUniformCoeffBound A K) (hshad : IsDelayShadowable A)
    {U₀ : Submodule 𝕜 (DelayPhaseSpace X r)}
    (hcompl : IsCompl (delayStableSubspace A 0) U₀) (hU₀_fd : FiniteDimensional 𝕜 U₀) :
    ∃ Q : ℝ, 0 < Q ∧ ∀ (m n : ℕ), m ≤ n → ∀ φ ∈ delayStableSubspace A m,
      ‖delayEvolOp A n m φ‖ ≤ Q * ‖φ‖ := by
  obtain ⟨C, hC_pos, hC⟩ := (perron_unique_in_complement hshad hcompl hU₀_fd).2
  set M : ℝ := ((r + 1 : ℕ) : ℝ) * K
  set ω : ℝ := Real.log (M * (1 + (r : ℝ)))
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (coeff_M_ge_one hA)
  let Q : ℝ := max (Real.exp (ω * (r : ℝ))) (2 * C * M * Real.exp (ω * (r : ℝ)))
  have hQ_pos : 0 < Q := lt_of_lt_of_le (Real.exp_pos _) (le_max_left _ _)
  refine ⟨Q, hQ_pos, fun m n hmn φ hφ => ?_⟩
  by_cases hnr : n ≤ m + r
  · exact (norm_delayEvolOp_le_exp_omega_r hA hmn hnr φ).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg φ))
  · push Not at hnr
    let u : ℤ → X := solveDelayFrom A m φ
    let x : ℤ → X := fun idx => if (m : ℤ) + 1 ≤ idx then u idx else 0
    let z : ℕ → X := fun k => x ((k : ℤ) + 1) - delayFunctional A k (delaySegment r x k)
    have hx_sol : IsNonhomDelaySol A z 0 x :=
      isNonhomDelaySol_iff.mpr fun k _ => by dsimp only [z]; abel
    have hx_lt : ∀ idx : ℤ, idx < -(r : ℤ) → x idx = 0 := fun idx h => ite_eq_right (by omega)
    have hx_U₀ : delaySegment r x 0 ∈ U₀ := by
      have hseg0 : delaySegment r x 0 = 0 := by
        ext θ
        have hθ2 := θ.2.2
        simp only [delaySegment_apply, Pi.zero_apply, x]
        split_ifs <;> [omega; rfl]
      rw [hseg0]
      exact U₀.zero_mem
    have hx_bdd : BddAbove (Set.range fun k : ℕ => ‖x (-(r : ℤ) + (k : ℤ))‖) := by
      obtain ⟨Cu, hCu⟩ := mem_delayStableSubspace_iff.mp hφ
      refine ⟨max Cu 0, ?_⟩
      rintro _ ⟨k, rfl⟩
      dsimp only [x]
      split_ifs with hge
      · let j : ℕ := (-(r : ℤ) + (k : ℤ) - (m : ℤ)).toNat
        have hidx : -(r : ℤ) + (k : ℤ) = ((m + j : ℕ) : ℤ) + (zeroDelayIdx r).1 := by
          simp only [j, zeroDelayIdx_coe]; omega
        rw [hidx]
        calc ‖u (((m + j : ℕ) : ℤ) + (zeroDelayIdx r).1)‖
            ≤ ‖delaySegment r u (m + j)‖ :=
              norm_apply_le_norm_delaySegment r u (m + j) (zeroDelayIdx r)
          _ = ‖delayEvolOp A (m + j) m φ‖ := by rw [delayEvolOp_apply]
          _ ≤ Cu := hCu ⟨j, rfl⟩
          _ ≤ max Cu 0 := le_max_left Cu 0
      · simp
    have hx_seg_le : ∀ k : ℕ, ‖delaySegment r x k‖ ≤ ‖delaySegment r u k‖ := fun k =>
      norm_delaySegment_le (norm_nonneg _) fun θ => by
        have hle : ‖x ((k : ℤ) + θ.1)‖ ≤ ‖u ((k : ℤ) + θ.1)‖ := by
          dsimp only [x]; split_ifs
          · exact le_rfl
          · rw [norm_zero]; exact norm_nonneg _
        exact hle.trans (norm_apply_le_norm_delaySegment r u k θ)
    have hz_bound : ∀ k : ℕ, ‖z k‖ ≤ 2 * M * Real.exp (ω * (r : ℝ)) * ‖φ‖ := by
      intro k
      by_cases hkm : k < m
      · have hx_seg : delaySegment r x k = 0 := by
          ext θ; have hθ2 := θ.2.2
          simp only [delaySegment_apply, Pi.zero_apply, x]
          split_ifs <;> [omega; rfl]
        have hzk0 : z k = 0 := by
          simp only [z, x, hx_seg, map_zero, sub_zero]
          split_ifs <;> [omega; rfl]
        rw [hzk0, norm_zero]; positivity
      · push Not at hkm
        by_cases hkr : k ≤ m + r
        · have hu1 : ‖x ((k : ℤ) + 1)‖ ≤ M * ‖delayEvolOp A k m φ‖ := by
            have hx1 : x ((k : ℤ) + 1) = u ((k : ℤ) + 1) := ite_eq_left (by omega)
            rw [hx1]; dsimp only [u]
            rw [solveDelayFrom_succ A m k hkm φ, ← delayEvolOp_apply]
            exact (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right (norm_delayFunctional_le hA k) (norm_nonneg _))
          have hu2 : ‖delayFunctional A k (delaySegment r x k)‖ ≤ M * ‖delayEvolOp A k m φ‖ := by
            calc ‖delayFunctional A k (delaySegment r x k)‖
                ≤ ‖delayFunctional A k‖ * ‖delaySegment r x k‖ :=
                  ContinuousLinearMap.le_opNorm _ _
              _ ≤ M * ‖delaySegment r u k‖ :=
                  mul_le_mul (norm_delayFunctional_le hA k) (hx_seg_le k) (norm_nonneg _)
                    hM_pos.le
              _ = M * ‖delayEvolOp A k m φ‖ := by rw [delayEvolOp_apply]
          calc ‖z k‖
              ≤ ‖x ((k : ℤ) + 1)‖ + ‖delayFunctional A k (delaySegment r x k)‖ := norm_sub_le _ _
            _ ≤ 2 * M * ‖delayEvolOp A k m φ‖ := by linarith [hu1, hu2]
            _ ≤ 2 * M * (Real.exp (ω * (r : ℝ)) * ‖φ‖) :=
                mul_le_mul_of_nonneg_left (norm_delayEvolOp_le_exp_omega_r hA hkm hkr φ)
                  (by positivity)
            _ = 2 * M * Real.exp (ω * (r : ℝ)) * ‖φ‖ := by ring
        · push Not at hkr
          have hx_seg : delaySegment r x k = delaySegment r u k := by
            ext θ; have hθ1 := θ.2.1
            simp only [delaySegment_apply, x]
            split_ifs <;> [rfl; omega]
          have hzk0 : z k = 0 := by
            dsimp only [z]
            rw [show x ((k : ℤ) + 1) = u ((k : ℤ) + 1) from ite_eq_left (by omega), hx_seg]
            dsimp only [u]
            rw [solveDelayFrom_succ A m k hkm φ, sub_self]
          rw [hzk0, norm_zero]; positivity
    have hz_bdd : BddAbove (Set.range fun k : ℕ => ‖z k‖) :=
      ⟨2 * M * Real.exp (ω * (r : ℝ)) * ‖φ‖, by rintro _ ⟨k, rfl⟩; exact hz_bound k⟩
    have hx_le := hC hz_bdd hx_sol hx_lt hx_U₀ hx_bdd
    rw [delayEvolOp_apply]
    refine norm_delaySegment_le (mul_nonneg hQ_pos.le (norm_nonneg φ)) fun θ => ?_
    have hθ1 := θ.2.1
    change ‖u ((n : ℤ) + θ.1)‖ ≤ Q * ‖φ‖
    rw [show u ((n : ℤ) + θ.1) = x ((n : ℤ) + θ.1) from
      (ite_eq_left (by omega)).symm]
    calc ‖x ((n : ℤ) + θ.1)‖
        ≤ C * (⨆ k : ℕ, ‖z k‖) := hx_le ((n : ℤ) + θ.1) (by omega)
      _ ≤ C * (2 * M * Real.exp (ω * (r : ℝ)) * ‖φ‖) :=
          mul_le_mul_of_nonneg_left (ciSup_le hz_bound) hC_pos.le
      _ ≤ Q * ‖φ‖ := by
          have : (2 * C * M * Real.exp (ω * (r : ℝ))) * ‖φ‖ ≤ Q * ‖φ‖ :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg φ)
          linarith

/-- Forward evolution along the stable subspace decays exponentially (`m ≤ n`). -/
theorem exp_est_stable [CompleteSpace X] {r : ℕ}
    {A : Fin (r + 1) → ℕ → (X →L[𝕜] X)} {K : ℝ}
    (hA : HasUniformCoeffBound A K) (hshad : IsDelayShadowable A)
    {U₀ : Submodule 𝕜 (DelayPhaseSpace X r)}
    (hcompl : IsCompl (delayStableSubspace A 0) U₀) (hU₀_fd : FiniteDimensional 𝕜 U₀) :
    ∃ D lam : ℝ, 0 < D ∧ 0 < lam ∧ ∀ (m n : ℕ), m ≤ n → ∀ φ ∈ delayStableSubspace A m,
      ‖delayEvolOp A n m φ‖ ≤ D * Real.exp (-lam * ((n - m : ℕ) : ℝ)) * ‖φ‖ := by
  obtain ⟨Q, hQ_pos, hQ⟩ := uniform_bound_stable hA hshad hcompl hU₀_fd
  obtain ⟨C, hC_pos, hC⟩ := (perron_unique_in_complement hshad hcompl hU₀_fd).2
  set M : ℝ := ((r + 1 : ℕ) : ℝ) * K
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (coeff_M_ge_one hA)
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (Real.exp 1 * C * M * Q ^ 2 * ((r : ℝ) + 1) + (r : ℝ) + 1)
  have hN_r : r + 2 ≤ N := by
    have hr1_lt : ((r + 1 : ℕ) : ℝ) < (N : ℝ) := by
      have hpos : 0 < Real.exp 1 * C * M * Q ^ 2 * ((r : ℝ) + 1) := by positivity
      push_cast; linarith
    have : r + 1 < N := by exact_mod_cast hr1_lt
    omega
  have hN_pos : 0 < N := by omega
  have hstep : ∀ (m n : ℕ), m + N ≤ n → ∀ φ ∈ delayStableSubspace A m,
      ‖delayEvolOp A n m φ‖ ≤ Real.exp (-1) * ‖φ‖ := by
    intro m n hn_ge φ hφ
    by_contra! hgt
    have hn_r : m + r + 2 ≤ n := by omega
    have hT_pos : 0 < ‖delayEvolOp A n m φ‖ :=
      lt_of_le_of_lt (mul_nonneg (Real.exp_pos _).le (norm_nonneg φ)) hgt
    have hφ_pos : 0 < ‖φ‖ := by
      by_contra! h0
      have hφ0 : φ = 0 := norm_le_zero_iff.mp h0
      simp [hφ0] at hT_pos
    let u : ℤ → X := solveDelayFrom A m φ
    have hu_pos : ∀ j : ℕ, m ≤ j → j ≤ n → 0 < ‖delayEvolOp A j m φ‖ := by
      intro j hmj hjn
      have hbound : ‖delayEvolOp A n m φ‖ ≤ Q * ‖delayEvolOp A j m φ‖ := by
        rw [← delayEvolOp_comp_apply A hmj hjn φ]
        exact hQ j n hjn _ (delayEvolOp_mapsTo_stableSubspace hmj hφ)
      exact pos_of_mul_pos_right (lt_of_lt_of_le hT_pos hbound) hQ_pos.le
    let f : ℕ → ℝ := fun j => ‖delayEvolOp A j m φ‖⁻¹
    have hf_nonneg : ∀ j : ℕ, 0 ≤ f j := fun j => inv_nonneg.mpr (norm_nonneg _)
    let χ : ℤ → ℝ := fun idx => ∑ j ∈ Finset.Ico m (max m (min idx.toNat (n - r))), f j
    have hχ_nonneg : ∀ idx : ℤ, 0 ≤ χ idx := fun idx =>
      Finset.sum_nonneg fun j _ => hf_nonneg j
    have hχ_nonpos : ∀ idx : ℤ, idx ≤ (m : ℤ) → χ idx = 0 := fun idx hidx => by
      have hmax : max m (min idx.toNat (n - r)) = m := by omega
      simp [χ, hmax]
    have hχ_tail : ∀ idx : ℤ, ((n - r : ℕ) : ℤ) ≤ idx →
        χ idx = ∑ j ∈ Finset.Ico m (n - r), f j := fun idx hidx => by
      have hmax : max m (min idx.toNat (n - r)) = n - r := by omega
      simp [χ, hmax]
    let x : ℤ → X := fun idx => (algebraMap ℝ 𝕜 (χ idx)) • u idx
    let z : ℕ → X := fun k => x ((k : ℤ) + 1) - delayFunctional A k (delaySegment r x k)
    have hx_sol : IsNonhomDelaySol A z 0 x :=
      isNonhomDelaySol_iff.mpr fun k _ => by dsimp only [z]; abel
    have hx_lt : ∀ idx : ℤ, idx < -(r : ℤ) → x idx = 0 := fun idx hidx => by
      simp only [x, hχ_nonpos idx (by omega), map_zero, zero_smul]
    have hx_U₀ : delaySegment r x 0 ∈ U₀ := by
      have hseg0 : delaySegment r x 0 = 0 := by
        ext θ; have hθ2 := θ.2.2
        simp only [delaySegment_apply, Pi.zero_apply, x,
          hχ_nonpos ((0 : ℕ) + θ.1) (by omega), map_zero, zero_smul]
      rw [hseg0]; exact U₀.zero_mem
    have hx_bdd : BddAbove (Set.range fun k : ℕ => ‖x (-(r : ℤ) + (k : ℤ))‖) := by
      obtain ⟨Cu, hCu⟩ := mem_delayStableSubspace_iff.mp hφ
      let Bχ : ℝ := ∑ j ∈ Finset.Ico m (n - r), f j
      have hBχ_nonneg : 0 ≤ Bχ := Finset.sum_nonneg fun j _ => hf_nonneg j
      have hχ_le : ∀ idx : ℤ, χ idx ≤ Bχ := fun idx =>
        Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => by
          rw [Finset.mem_Ico] at hj ⊢; omega) (fun j _ _ => hf_nonneg j)
      refine ⟨Bχ * max Cu 0, ?_⟩
      rintro _ ⟨k, rfl⟩
      dsimp only [x]
      rw [norm_smul, norm_algebraMap', Real.norm_of_nonneg (hχ_nonneg _)]
      by_cases hge : (m : ℤ) ≤ -(r : ℤ) + (k : ℤ)
      · let j : ℕ := (-(r : ℤ) + (k : ℤ) - (m : ℤ)).toNat
        have hidx : -(r : ℤ) + (k : ℤ) = ((m + j : ℕ) : ℤ) + (zeroDelayIdx r).1 := by
          simp only [j, zeroDelayIdx_coe]; omega
        have hu_le : ‖u (-(r : ℤ) + (k : ℤ))‖ ≤ max Cu 0 := by
          rw [hidx]
          calc ‖u (((m + j : ℕ) : ℤ) + (zeroDelayIdx r).1)‖
              ≤ ‖delaySegment r u (m + j)‖ :=
                norm_apply_le_norm_delaySegment r u (m + j) (zeroDelayIdx r)
            _ = ‖delayEvolOp A (m + j) m φ‖ := by rw [delayEvolOp_apply]
            _ ≤ Cu := hCu ⟨j, rfl⟩
            _ ≤ max Cu 0 := le_max_left Cu 0
        exact mul_le_mul (hχ_le _) hu_le (norm_nonneg _) hBχ_nonneg
      · push Not at hge
        rw [hχ_nonpos _ hge.le, zero_mul]; positivity
    have hz_bound : ∀ k : ℕ, ‖z k‖ ≤ M * Q * ((r : ℝ) + 1) := by
      intro k
      by_cases hkm : k < m
      · have hseg0 : delaySegment r x k = 0 := by
          ext θ; have hθ2 := θ.2.2
          simp only [delaySegment_apply, Pi.zero_apply, x,
            hχ_nonpos ((k : ℤ) + θ.1) (by omega), map_zero, zero_smul]
        have hzk0 : z k = 0 := by
          simp only [z, x, hχ_nonpos ((k : ℤ) + 1) (by omega), map_zero, zero_smul, hseg0,
            map_zero, sub_zero]
        rw [hzk0, norm_zero]; positivity
      · push Not at hkm
        by_cases hkn : n ≤ k
        · have hx_seg : delaySegment r x k =
              (algebraMap ℝ 𝕜 (∑ j ∈ Finset.Ico m (n - r), f j)) • delaySegment r u k := by
            ext θ; have hθ1 := θ.2.1
            simp only [delaySegment_apply, Pi.smul_apply, x,
              hχ_tail ((k : ℤ) + θ.1) (by omega)]
          have hzk0 : z k = 0 := by
            dsimp only [z]
            rw [show x ((k : ℤ) + 1) =
                (algebraMap ℝ 𝕜 (∑ j ∈ Finset.Ico m (n - r), f j)) • u ((k : ℤ) + 1) from
              by simp only [x, hχ_tail ((k : ℤ) + 1) (by omega)], hx_seg, map_smul]
            dsimp only [u]
            rw [solveDelayFrom_succ A m k hkm φ, sub_self]
          rw [hzk0, norm_zero]; positivity
        · push Not at hkn
          have hzk_eq : z k = delayFunctional A k
              ((algebraMap ℝ 𝕜 (χ ((k : ℤ) + 1))) • delaySegment r u k -
                delaySegment r x k) := by
            dsimp only [z, x, u]
            rw [solveDelayFrom_succ A m k hkm φ, ← map_smul, ← map_sub]
          have hdiff_le :
              ‖(algebraMap ℝ 𝕜 (χ ((k : ℤ) + 1))) • delaySegment r u k - delaySegment r x k‖ ≤
                Q * ((r : ℝ) + 1) := by
            refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun θ => ?_
            have hθ1 := θ.2.1
            have hθ2 := θ.2.2
            simp only [Pi.sub_apply, Pi.smul_apply, delaySegment_apply]
            change ‖(algebraMap ℝ 𝕜 (χ ((k : ℤ) + 1))) • u ((k : ℤ) + θ.1) -
                (algebraMap ℝ 𝕜 (χ ((k : ℤ) + θ.1))) • u ((k : ℤ) + θ.1)‖ ≤
              Q * ((r : ℝ) + 1)
            rw [← sub_smul, ← map_sub]
            let a : ℕ := max m (min ((k : ℤ) + θ.1).toNat (n - r))
            let b : ℕ := max m (min ((k : ℤ) + 1).toNat (n - r))
            have hma : m ≤ a := le_max_left _ _
            have hab : a ≤ b := max_le_max_left m (min_le_min_right (n - r) (by omega))
            have hχ_diff : χ ((k : ℤ) + 1) - χ ((k : ℤ) + θ.1) = ∑ j ∈ Finset.Ico a b, f j := by
              dsimp only [χ, a, b]; linarith [Finset.sum_Ico_consecutive f hma hab]
            have hdiff_nonneg : 0 ≤ χ ((k : ℤ) + 1) - χ ((k : ℤ) + θ.1) := by
              rw [hχ_diff]; exact Finset.sum_nonneg fun j _ => hf_nonneg j
            rw [norm_smul, norm_algebraMap', Real.norm_of_nonneg hdiff_nonneg, hχ_diff,
              Finset.sum_mul]
            have hterm : ∀ j ∈ Finset.Ico a b, f j * ‖u ((k : ℤ) + θ.1)‖ ≤ Q := by
              intro j hj
              rw [Finset.mem_Ico] at hj
              have hmj : m ≤ j := hma.trans hj.1
              have hjk : j ≤ k := by omega
              have hu_le : ‖u ((k : ℤ) + θ.1)‖ ≤ Q * ‖delayEvolOp A j m φ‖ := by
                calc ‖u ((k : ℤ) + θ.1)‖
                    ≤ ‖delaySegment r u k‖ := norm_apply_le_norm_delaySegment r u k θ
                  _ = ‖delayEvolOp A k m φ‖ := by rw [delayEvolOp_apply]
                  _ = ‖delayEvolOp A k j (delayEvolOp A j m φ)‖ := by
                      rw [delayEvolOp_comp_apply A hmj hjk φ]
                  _ ≤ Q * ‖delayEvolOp A j m φ‖ :=
                      hQ j k hjk _ (delayEvolOp_mapsTo_stableSubspace hmj hφ)
              have hj_pos := hu_pos j hmj (hjk.trans hkn.le)
              calc f j * ‖u ((k : ℤ) + θ.1)‖
                  ≤ ‖delayEvolOp A j m φ‖⁻¹ * (Q * ‖delayEvolOp A j m φ‖) :=
                    mul_le_mul_of_nonneg_left hu_le (hf_nonneg j)
                _ = Q := by field_simp [hj_pos.ne']
            have hcard : b - a ≤ r + 1 := by dsimp only [a, b]; omega
            calc ∑ j ∈ Finset.Ico a b, f j * ‖u ((k : ℤ) + θ.1)‖
                ≤ ∑ _ ∈ Finset.Ico a b, Q := Finset.sum_le_sum hterm
              _ = ((b - a : ℕ) : ℝ) * Q := by simp [Nat.card_Ico, Finset.sum_const]
              _ ≤ ((r + 1 : ℕ) : ℝ) * Q := by gcongr
              _ = Q * ((r : ℝ) + 1) := by push_cast; ring
          rw [hzk_eq]
          calc ‖delayFunctional A k _‖
              ≤ ‖delayFunctional A k‖ * _ := ContinuousLinearMap.le_opNorm _ _
            _ ≤ M * (Q * ((r : ℝ) + 1)) :=
                mul_le_mul (norm_delayFunctional_le hA k) hdiff_le (norm_nonneg _) hM_pos.le
            _ = M * Q * ((r : ℝ) + 1) := by ring
    have hz_bdd : BddAbove (Set.range fun k : ℕ => ‖z k‖) :=
      ⟨M * Q * ((r : ℝ) + 1), by rintro _ ⟨k, rfl⟩; exact hz_bound k⟩
    have hx_le := hC hz_bdd hx_sol hx_lt hx_U₀ hx_bdd
    have hxn_upper : ‖delaySegment r x n‖ ≤ C * M * Q * ((r : ℝ) + 1) := by
      refine norm_delaySegment_le (by positivity) fun θ => ?_
      have hθ1 := θ.2.1
      calc ‖x ((n : ℤ) + θ.1)‖
          ≤ C * (⨆ k : ℕ, ‖z k‖) := hx_le _ (by omega)
        _ ≤ C * (M * Q * ((r : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left (ciSup_le hz_bound) hC_pos.le
        _ = C * M * Q * ((r : ℝ) + 1) := by ring
    let Bχ : ℝ := ∑ j ∈ Finset.Ico m (n - r), f j
    have hxn_eq : delaySegment r x n = (algebraMap ℝ 𝕜 Bχ) • delayEvolOp A n m φ := by
      ext θ; have hθ1 := θ.2.1
      simp only [delaySegment_apply, Pi.smul_apply, x,
        hχ_tail ((n : ℤ) + θ.1) (by omega), delayEvolOp_apply]
      rfl
    have hBχ_nonneg : 0 ≤ Bχ := Finset.sum_nonneg fun j _ => hf_nonneg j
    have hBχ_lower : ((n - m - r : ℕ) : ℝ) / (Q * ‖φ‖) ≤ Bχ := by
      have hterm : ∀ j ∈ Finset.Ico m (n - r), (Q * ‖φ‖)⁻¹ ≤ f j := fun j hj => by
        rw [Finset.mem_Ico] at hj
        exact inv_anti₀ (hu_pos j hj.1 (by omega)) (hQ m j hj.1 φ hφ)
      calc ((n - m - r : ℕ) : ℝ) / (Q * ‖φ‖)
          = (((n - r) - m : ℕ) : ℝ) * (Q * ‖φ‖)⁻¹ := by
            rw [show (n - r) - m = n - m - r by omega, div_eq_mul_inv]
        _ = ∑ _ ∈ Finset.Ico m (n - r), (Q * ‖φ‖)⁻¹ := by simp [Nat.card_Ico, Finset.sum_const]
        _ ≤ Bχ := Finset.sum_le_sum hterm
    have hQφ_pos : 0 < Q * ‖φ‖ := mul_pos hQ_pos hφ_pos
    have hN_sub : (N : ℝ) - (r : ℝ) ≤ ((n - m - r : ℕ) : ℝ) := by
      have h1 : ((N - r : ℕ) : ℝ) ≤ ((n - m - r : ℕ) : ℝ) := by
        exact_mod_cast (by omega : N - r ≤ n - m - r)
      have h2 : (N : ℝ) - (r : ℝ) = ((N - r : ℕ) : ℝ) := by rw [Nat.cast_sub (by omega : r ≤ N)]
      linarith
    have hxn_lower : ((N : ℝ) - (r : ℝ)) / (Real.exp 1 * Q) < ‖delaySegment r x n‖ := by
      rw [hxn_eq, norm_smul, norm_algebraMap', Real.norm_of_nonneg hBχ_nonneg]
      have h1 : ((N : ℝ) - (r : ℝ)) / (Q * ‖φ‖) ≤ Bχ :=
        ((div_le_div_iff_of_pos_right hQφ_pos).mpr hN_sub).trans hBχ_lower
      have hpos1 : 0 < (N : ℝ) - (r : ℝ) := by
        have : (r : ℝ) + 2 ≤ (N : ℝ) := by exact_mod_cast hN_r
        linarith
      have h2 : (((N : ℝ) - (r : ℝ)) / (Q * ‖φ‖)) * (Real.exp (-1) * ‖φ‖) <
          Bχ * ‖delayEvolOp A n m φ‖ :=
        lt_of_lt_of_le (mul_lt_mul_of_pos_left hgt (div_pos hpos1 hQφ_pos))
          (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
      have h3 : (((N : ℝ) - (r : ℝ)) / (Q * ‖φ‖)) * (Real.exp (-1) * ‖φ‖) =
          ((N : ℝ) - (r : ℝ)) / (Real.exp 1 * Q) := by
        rw [Real.exp_neg]; field_simp [hQ_pos.ne', hφ_pos.ne', (Real.exp_pos 1).ne']
      linarith
    have hcontra : (N : ℝ) - (r : ℝ) < Real.exp 1 * C * M * Q ^ 2 * ((r : ℝ) + 1) := by
      have h :=
        (div_lt_iff₀ (mul_pos (Real.exp_pos 1) hQ_pos)).mp (lt_of_lt_of_le hxn_lower hxn_upper)
      nlinarith
    linarith
  have hiter : ∀ (k m : ℕ), ∀ φ ∈ delayStableSubspace A m,
      ‖delayEvolOp A (m + k * N) m φ‖ ≤ Real.exp (-(k : ℝ)) * ‖φ‖ := by
    intro k
    induction k with
    | zero => intro m φ _; simp
    | succ k ih =>
      intro m φ hφ
      have hmk : m ≤ m + k * N := Nat.le_add_right m _
      rw [show m + (k + 1) * N = m + k * N + N by ring,
        ← delayEvolOp_comp_apply A hmk (Nat.le_add_right _ N) φ]
      have hmem := delayEvolOp_mapsTo_stableSubspace hmk hφ
      calc ‖delayEvolOp A (m + k * N + N) (m + k * N) (delayEvolOp A (m + k * N) m φ)‖
          ≤ Real.exp (-1) * ‖delayEvolOp A (m + k * N) m φ‖ := hstep _ _ le_rfl _ hmem
        _ ≤ Real.exp (-1) * (Real.exp (-(k : ℝ)) * ‖φ‖) :=
            mul_le_mul_of_nonneg_left (ih m φ hφ) (Real.exp_pos _).le
        _ = Real.exp (-((k + 1 : ℕ) : ℝ)) * ‖φ‖ := by
            rw [← mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring
  refine ⟨Real.exp 1 * Q, 1 / (N : ℝ), mul_pos (Real.exp_pos 1) hQ_pos,
    one_div_pos.mpr (Nat.cast_pos.mpr hN_pos), fun m n hmn φ hφ => ?_⟩
  let k : ℕ := (n - m) / N
  let h : ℕ := (n - m) % N
  have hkh : n - m = k * N + h := by dsimp only [k, h]; rw [Nat.mul_comm, Nat.div_add_mod]
  have hh_lt : h < N := Nat.mod_lt _ hN_pos
  have hmk : m ≤ m + k * N := Nat.le_add_right m _
  have hexp_le : Real.exp (-(k : ℝ)) ≤
      Real.exp 1 * Real.exp (-(1 / (N : ℝ)) * ((n - m : ℕ) : ℝ)) :=
    exp_neg_div_le hN_pos (by rw [hkh, add_mul, one_mul]; exact Nat.add_lt_add_left hh_lt (k * N))
  calc ‖delayEvolOp A n m φ‖
      = ‖delayEvolOp A (m + k * N + h) (m + k * N) (delayEvolOp A (m + k * N) m φ)‖ := by
        rw [show n = m + k * N + h by omega,
          delayEvolOp_comp_apply A hmk (Nat.le_add_right _ h) φ]
    _ ≤ Q * ‖delayEvolOp A (m + k * N) m φ‖ :=
        hQ _ _ (Nat.le_add_right _ h) _ (delayEvolOp_mapsTo_stableSubspace hmk hφ)
    _ ≤ Q * (Real.exp (-(k : ℝ)) * ‖φ‖) := mul_le_mul_of_nonneg_left (hiter k m φ hφ) hQ_pos.le
    _ ≤ Q * (Real.exp 1 * Real.exp (-(1 / (N : ℝ)) * ((n - m : ℕ) : ℝ)) * ‖φ‖) := by gcongr
    _ = Real.exp 1 * Q * Real.exp (-(1 / (N : ℝ)) * ((n - m : ℕ) : ℝ)) * ‖φ‖ := by ring

/-- Backward evolution along the unstable subspace is uniformly bounded (`n ≤ m`). -/
theorem uniform_bound_unstable [CompleteSpace X] {r : ℕ}
    {A : Fin (r + 1) → ℕ → (X →L[𝕜] X)} {K : ℝ}
    (hA : HasUniformCoeffBound A K) (hshad : IsDelayShadowable A)
    {U₀ : Submodule 𝕜 (DelayPhaseSpace X r)}
    (hcompl : IsCompl (delayStableSubspace A 0) U₀) (hU₀_fd : FiniteDimensional 𝕜 U₀) :
    ∃ Q' : ℝ, 0 < Q' ∧ ∀ (n m : ℕ), n ≤ m → ∀ φ ∈ delayUnstableSubspace A U₀ m,
      ‖unstableEvolInv hA hshad hcompl hU₀_fd n m φ‖ ≤ Q' * ‖φ‖ := by
  obtain ⟨C, hC_pos, hC⟩ := (perron_unique_in_complement hshad hcompl hU₀_fd).2
  set M : ℝ := ((r + 1 : ℕ) : ℝ) * K
  set ω : ℝ := Real.log (M * (1 + (r : ℝ)))
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (coeff_M_ge_one hA)
  let Q' : ℝ := 2 * C * M * Real.exp (ω * (r : ℝ))
  have hQ'_pos : 0 < Q' := by positivity
  refine ⟨Q', hQ'_pos, fun n m hnm φ hφ => ?_⟩
  obtain ⟨φ₀, hφ₀U, hφ₀_eq⟩ := mem_delayUnstableSubspace_iff.mp hφ
  let u : ℤ → X := solveDelayFrom A 0 φ₀
  have hu_seg : ∀ k : ℕ, delaySegment r u k = delayEvolOp A k 0 φ₀ := fun k =>
    (delayEvolOp_apply A k 0 φ₀).symm
  have hu_inv : unstableEvolInv hA hshad hcompl hU₀_fd n m φ = delaySegment r u n := by
    rw [hu_seg n]
    have hn_mem : delayEvolOp A n 0 φ₀ ∈ delayUnstableSubspace A U₀ n :=
      mem_delayUnstableSubspace_iff.mpr ⟨φ₀, hφ₀U, rfl⟩
    have hcomp : delayEvolOp A m n (delayEvolOp A n 0 φ₀) = φ := by
      rw [delayEvolOp_comp_apply A (Nat.zero_le n) hnm φ₀, hφ₀_eq]
    rw [← hcomp]
    exact unstableEvolInv_delayEvolOp hA hshad hcompl hU₀_fd hnm hn_mem
  let x : ℤ → X := fun idx => if -(r : ℤ) ≤ idx ∧ idx ≤ (m : ℤ) then u idx else 0
  let z : ℕ → X := fun k => x ((k : ℤ) + 1) - delayFunctional A k (delaySegment r x k)
  have hx_sol : IsNonhomDelaySol A z 0 x :=
    isNonhomDelaySol_iff.mpr fun k _ => by dsimp only [z]; abel
  have hx_lt : ∀ idx : ℤ, idx < -(r : ℤ) → x idx = 0 := fun idx h => ite_eq_right (by omega)
  have hx_U₀ : delaySegment r x 0 ∈ U₀ := by
    have hseg : delaySegment r x 0 = φ₀ := by
      ext θ; have hθ1 := θ.2.1; have hθ2 := θ.2.2
      simp only [delaySegment_apply, x, ite_eq_left (⟨by omega, by omega⟩ :
        -(r : ℤ) ≤ (0 : ℕ) + θ.1 ∧ (0 : ℕ) + θ.1 ≤ (m : ℤ))]
      exact solveDelayFrom_initial A 0 φ₀ θ
    rwa [hseg]
  have hx_bdd : BddAbove (Set.range fun k : ℕ => ‖x (-(r : ℤ) + (k : ℤ))‖) :=
    bddAbove_of_support_lt (N := m + r + 1) fun k hk => ite_eq_right (by omega)
  have hu_tail_eq : ∀ idx : ℤ, (m : ℤ) - (r : ℤ) ≤ idx → u idx = solveDelayFrom A m φ idx := by
    intro idx hidx
    have hu_sol_m : IsDelaySol A m u :=
      isDelaySol_iff.mpr fun k _ => solveDelayFrom_succ A 0 k (Nat.zero_le k) φ₀
    rw [eq_solveDelayFrom_of_isDelaySol hu_sol_m hidx, hu_seg m, hφ₀_eq]
  have hz_bound : ∀ k : ℕ, ‖z k‖ ≤ 2 * M * Real.exp (ω * (r : ℝ)) * ‖φ‖ := by
    intro k
    by_cases hkm : k < m
    · have hx_seg : delaySegment r x k = delaySegment r u k := by
        ext θ; have hθ1 := θ.2.1; have hθ2 := θ.2.2
        simp only [delaySegment_apply, x, ite_eq_left (⟨by omega, by omega⟩ :
          -(r : ℤ) ≤ (k : ℤ) + θ.1 ∧ (k : ℤ) + θ.1 ≤ (m : ℤ))]
      have hzk0 : z k = 0 := by
        dsimp only [z]
        rw [show x ((k : ℤ) + 1) = u ((k : ℤ) + 1) from
          ite_eq_left (⟨by omega, by omega⟩ : -(r : ℤ) ≤ (k : ℤ) + 1 ∧ (k : ℤ) + 1 ≤ (m : ℤ)),
          hx_seg]
        dsimp only [u]
        rw [solveDelayFrom_succ A 0 k (Nat.zero_le k) φ₀, sub_self]
      rw [hzk0, norm_zero]; positivity
    · push Not at hkm
      have hk1 : x ((k : ℤ) + 1) = 0 := by dsimp only [x]; exact ite_eq_right (by omega)
      by_cases hkr : k ≤ m + r
      · have hx_seg_le : ‖delaySegment r x k‖ ≤ ‖delayEvolOp A k m φ‖ := by
          rw [delayEvolOp_apply]
          refine norm_delaySegment_le (norm_nonneg _) fun θ => ?_
          have hθ1 := θ.2.1
          dsimp only [x]
          split_ifs
          · rw [hu_tail_eq ((k : ℤ) + θ.1) (by omega)]
            exact norm_apply_le_norm_delaySegment r (solveDelayFrom A m φ) k θ
          · rw [norm_zero]; exact norm_nonneg _
        have hzk_eq : z k = -delayFunctional A k (delaySegment r x k) := by
          dsimp only [z]; rw [hk1, zero_sub]
        rw [hzk_eq, norm_neg]
        calc ‖delayFunctional A k (delaySegment r x k)‖
            ≤ ‖delayFunctional A k‖ * ‖delaySegment r x k‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ M * ‖delayEvolOp A k m φ‖ :=
              mul_le_mul (norm_delayFunctional_le hA k) hx_seg_le (norm_nonneg _) hM_pos.le
          _ ≤ M * (Real.exp (ω * (r : ℝ)) * ‖φ‖) :=
              mul_le_mul_of_nonneg_left (norm_delayEvolOp_le_exp_omega_r hA hkm hkr φ) hM_pos.le
          _ ≤ 2 * M * Real.exp (ω * (r : ℝ)) * ‖φ‖ := by
              have : 0 ≤ M * Real.exp (ω * (r : ℝ)) * ‖φ‖ := by positivity
              linarith
      · push Not at hkr
        have hx_seg : delaySegment r x k = 0 := by
          ext θ; have hθ1 := θ.2.1
          simp only [delaySegment_apply, Pi.zero_apply, x]
          split_ifs <;> [omega; rfl]
        have hzk0 : z k = 0 := by dsimp only [z]; rw [hk1, hx_seg, map_zero, sub_zero]
        rw [hzk0, norm_zero]; positivity
  have hz_bdd : BddAbove (Set.range fun k : ℕ => ‖z k‖) :=
    ⟨2 * M * Real.exp (ω * (r : ℝ)) * ‖φ‖, by rintro _ ⟨k, rfl⟩; exact hz_bound k⟩
  have hx_le := hC hz_bdd hx_sol hx_lt hx_U₀ hx_bdd
  rw [hu_inv]
  refine norm_delaySegment_le (mul_nonneg hQ'_pos.le (norm_nonneg φ)) fun θ => ?_
  have hθ1 := θ.2.1; have hθ2 := θ.2.2
  have hcond : -(r : ℤ) ≤ (n : ℤ) + θ.1 ∧ (n : ℤ) + θ.1 ≤ (m : ℤ) := ⟨by omega, by omega⟩
  rw [show u ((n : ℤ) + θ.1) = x ((n : ℤ) + θ.1) from (ite_eq_left hcond).symm]
  calc ‖x ((n : ℤ) + θ.1)‖
      ≤ C * (⨆ k : ℕ, ‖z k‖) := hx_le ((n : ℤ) + θ.1) hcond.1
    _ ≤ C * (2 * M * Real.exp (ω * (r : ℝ)) * ‖φ‖) :=
        mul_le_mul_of_nonneg_left (ciSup_le hz_bound) hC_pos.le
    _ = Q' * ‖φ‖ := by dsimp only [Q']; ring

/-- Backward evolution along the unstable subspace decays exponentially (`n ≤ m`). -/
theorem exp_est_unstable [CompleteSpace X] {r : ℕ}
    {A : Fin (r + 1) → ℕ → (X →L[𝕜] X)} {K : ℝ}
    (hA : HasUniformCoeffBound A K) (hshad : IsDelayShadowable A)
    {U₀ : Submodule 𝕜 (DelayPhaseSpace X r)}
    (hcompl : IsCompl (delayStableSubspace A 0) U₀) (hU₀_fd : FiniteDimensional 𝕜 U₀) :
    ∃ D' lam' : ℝ, 0 < D' ∧ 0 < lam' ∧ ∀ (n m : ℕ), n ≤ m → ∀ φ ∈ delayUnstableSubspace A U₀ m,
      ‖unstableEvolInv hA hshad hcompl hU₀_fd n m φ‖ ≤
        D' * Real.exp (-lam' * ((m - n : ℕ) : ℝ)) * ‖φ‖ := by
  obtain ⟨Q', hQ'_pos, hQ'⟩ := uniform_bound_unstable hA hshad hcompl hU₀_fd
  obtain ⟨C, hC_pos, hC⟩ := (perron_unique_in_complement hshad hcompl hU₀_fd).2
  set M : ℝ := ((r + 1 : ℕ) : ℝ) * K
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (coeff_M_ge_one hA)
  obtain ⟨N', hN'_gt⟩ := exists_nat_gt (Real.exp 1 * C * M * Q' ^ 2 * ((r : ℝ) + 1))
  have hN'_pos : 0 < N' := Nat.cast_pos.mp (lt_trans (by positivity) hN'_gt)
  have hstep : ∀ (n m : ℕ), n + N' ≤ m → ∀ φ ∈ delayUnstableSubspace A U₀ m,
      ‖unstableEvolInv hA hshad hcompl hU₀_fd n m φ‖ ≤ Real.exp (-1) * ‖φ‖ := by
    intro n m hnm_ge φ hφ
    by_contra! hgt
    have hT_pos : 0 < ‖unstableEvolInv hA hshad hcompl hU₀_fd n m φ‖ :=
      lt_of_le_of_lt (mul_nonneg (Real.exp_pos _).le (norm_nonneg φ)) hgt
    have hφ_pos : 0 < ‖φ‖ := by
      by_contra! h0
      have hφ0 : φ = 0 := norm_le_zero_iff.mp h0
      simp [hφ0] at hT_pos
    obtain ⟨φ₀, hφ₀U, hφ₀_eq⟩ := mem_delayUnstableSubspace_iff.mp hφ
    have hφ₀_ne : φ₀ ≠ 0 := fun h0 => (norm_pos_iff.mp hφ_pos) (by rw [← hφ₀_eq, h0, map_zero])
    let u : ℤ → X := solveDelayFrom A 0 φ₀
    have hu_seg : ∀ j : ℕ, delaySegment r u j = delayEvolOp A j 0 φ₀ := fun j =>
      (delayEvolOp_apply A j 0 φ₀).symm
    have hu_mem : ∀ j : ℕ, delayEvolOp A j 0 φ₀ ∈ delayUnstableSubspace A U₀ j := fun j =>
      mem_delayUnstableSubspace_iff.mpr ⟨φ₀, hφ₀U, rfl⟩
    have hu_pos : ∀ j : ℕ, 0 < ‖delayEvolOp A j 0 φ₀‖ := fun j =>
      norm_pos_iff.mpr fun h0 => hφ₀_ne <|
        (delayEvolOp_bijOn_unstableSubspace (A := A) hcompl (Nat.zero_le j)).injOn
          (by simpa using hφ₀U) (delayUnstableSubspace A U₀ 0).zero_mem (by rw [h0, map_zero])
    have hu_inv : ∀ j : ℕ, j ≤ m →
        delayEvolOp A j 0 φ₀ = unstableEvolInv hA hshad hcompl hU₀_fd j m φ := fun j hjm => by
      have hcomp : delayEvolOp A m j (delayEvolOp A j 0 φ₀) = φ := by
        rw [delayEvolOp_comp_apply A (Nat.zero_le j) hjm φ₀, hφ₀_eq]
      rw [← hcomp]
      exact (unstableEvolInv_delayEvolOp hA hshad hcompl hU₀_fd hjm (hu_mem j)).symm
    let f : ℕ → ℝ := fun j => ‖delayEvolOp A j 0 φ₀‖⁻¹
    have hf_nonneg : ∀ j : ℕ, 0 ≤ f j := fun j => inv_nonneg.mpr (norm_nonneg _)
    let χ : ℤ → ℝ := fun idx => ∑ j ∈ Finset.Ico idx.toNat (m + 1), f j
    have hχ_nonneg : ∀ idx : ℤ, 0 ≤ χ idx := fun idx => Finset.sum_nonneg fun j _ => hf_nonneg j
    have hχ_nonpos : ∀ idx : ℤ, idx ≤ 0 → χ idx = χ 0 := fun idx hidx => by
      simp [χ, Int.toNat_of_nonpos hidx]
    let x : ℤ → X := fun idx => if idx < -(r : ℤ) then 0 else (algebraMap ℝ 𝕜 (χ idx)) • u idx
    let z : ℕ → X := fun k => x ((k : ℤ) + 1) - delayFunctional A k (delaySegment r x k)
    have hx_sol : IsNonhomDelaySol A z 0 x :=
      isNonhomDelaySol_iff.mpr fun k _ => by dsimp only [z]; abel
    have hx_lt : ∀ idx : ℤ, idx < -(r : ℤ) → x idx = 0 := fun _ h => ite_eq_left h
    have hx_U₀ : delaySegment r x 0 ∈ U₀ := by
      have hseg : delaySegment r x 0 = (algebraMap ℝ 𝕜 (χ 0)) • φ₀ := by
        ext θ; have hθ1 := θ.2.1; have hθ2 := θ.2.2
        simp only [delaySegment_apply, Pi.smul_apply, x,
          ite_eq_right (by omega : ¬ ((0 : ℕ) : ℤ) + θ.1 < -(r : ℤ)),
          hχ_nonpos ((0 : ℕ) + θ.1) (by omega)]
        congr 1; exact solveDelayFrom_initial A 0 φ₀ θ
      rw [hseg]; exact U₀.smul_mem _ hφ₀U
    have hx_bdd : BddAbove (Set.range fun k : ℕ => ‖x (-(r : ℤ) + (k : ℤ))‖) :=
      bddAbove_of_support_lt (N := m + r + 1) fun k hk => by
        dsimp only [x]; split_ifs
        · rfl
        · have hge : m + 1 ≤ (-(r : ℤ) + (k : ℤ)).toNat := by omega
          simp [χ, Finset.Ico_eq_empty_of_le hge]
    have hIco_min : ∀ p : ℕ, Finset.Ico p (m + 1) = Finset.Ico (min p (m + 1)) (m + 1) := by
      intro p; by_cases hp : p ≤ m + 1
      · rw [min_eq_left hp]
      · rw [min_eq_right (le_of_not_ge hp), Finset.Ico_self,
          Finset.Ico_eq_empty_of_le (le_of_not_ge hp)]
    have hz_bound : ∀ k : ℕ, ‖z k‖ ≤ M * Q' * ((r : ℝ) + 1) := by
      intro k
      have hx1 : x ((k : ℤ) + 1) =
          delayFunctional A k ((algebraMap ℝ 𝕜 (χ ((k : ℤ) + 1))) • delaySegment r u k) := by
        dsimp only [x, u]
        rw [ite_eq_right (by omega : ¬ (k : ℤ) + 1 < -(r : ℤ)),
          solveDelayFrom_succ A 0 k (Nat.zero_le k) φ₀, map_smul]
      have hzk_eq : z k = delayFunctional A k
          ((algebraMap ℝ 𝕜 (χ ((k : ℤ) + 1))) • delaySegment r u k - delaySegment r x k) := by
        dsimp only [z]; rw [hx1, map_sub]
      have hdiff_le :
          ‖(algebraMap ℝ 𝕜 (χ ((k : ℤ) + 1))) • delaySegment r u k - delaySegment r x k‖ ≤
            Q' * ((r : ℝ) + 1) := by
        refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun θ => ?_
        have hθ1 := θ.2.1; have hθ2 := θ.2.2
        simp only [Pi.sub_apply, Pi.smul_apply, delaySegment_apply]
        have hx_pt : x ((k : ℤ) + θ.1) =
            (algebraMap ℝ 𝕜 (χ ((k : ℤ) + θ.1))) • u ((k : ℤ) + θ.1) := by
          dsimp only [x]; exact ite_eq_right (by omega)
        rw [hx_pt, ← sub_smul, ← map_sub]
        let a : ℕ := min ((k : ℤ) + θ.1).toNat (m + 1)
        let b : ℕ := min ((k : ℤ) + 1).toNat (m + 1)
        have hab : a ≤ b := min_le_min_right (m + 1) (by omega)
        have hbm : b ≤ m + 1 := min_le_right _ _
        have hχ_diff : χ ((k : ℤ) + θ.1) - χ ((k : ℤ) + 1) = ∑ j ∈ Finset.Ico a b, f j := by
          dsimp only [χ, a, b]
          rw [hIco_min ((k : ℤ) + θ.1).toNat, hIco_min ((k : ℤ) + 1).toNat]
          linarith [Finset.sum_Ico_consecutive f hab hbm]
        have hdiff_nonneg : 0 ≤ χ ((k : ℤ) + θ.1) - χ ((k : ℤ) + 1) := by
          rw [hχ_diff]; exact Finset.sum_nonneg fun j _ => hf_nonneg j
        have hnorm_sub : ‖χ ((k : ℤ) + 1) - χ ((k : ℤ) + θ.1)‖ =
            χ ((k : ℤ) + θ.1) - χ ((k : ℤ) + 1) := by
          rw [Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg hdiff_nonneg]
        rw [norm_smul, norm_algebraMap', hnorm_sub, hχ_diff, Finset.sum_mul]
        have hterm : ∀ j ∈ Finset.Ico a b, f j * ‖u ((k : ℤ) + θ.1)‖ ≤ Q' := fun j hj => by
          rw [Finset.mem_Ico] at hj
          have hu_le : ‖u ((k : ℤ) + θ.1)‖ ≤ Q' * ‖delayEvolOp A j 0 φ₀‖ := by
            by_cases hneg : (k : ℤ) + θ.1 < 0
            · let θ' : DelayIndex r := ⟨(k : ℤ) + θ.1, by omega, by omega⟩
              have h0_eq : delayEvolOp A 0 0 φ₀ =
                  unstableEvolInv hA hshad hcompl hU₀_fd 0 j (delayEvolOp A j 0 φ₀) := by
                have hcomp : delayEvolOp A j 0 (delayEvolOp A 0 0 φ₀) = delayEvolOp A j 0 φ₀ := by
                  simp
                rw [← hcomp]
                exact (unstableEvolInv_delayEvolOp hA hshad hcompl hU₀_fd (Nat.zero_le j)
                  (hu_mem 0)).symm
              calc ‖u ((k : ℤ) + θ.1)‖
                  = ‖φ₀ θ'‖ := by
                    rw [show (k : ℤ) + θ.1 = ((0 : ℕ) : ℤ) + θ'.1 by simp [θ']]
                    exact congrArg norm (solveDelayFrom_initial A 0 φ₀ θ')
                _ ≤ ‖φ₀‖ := norm_le_pi_norm φ₀ θ'
                _ = ‖unstableEvolInv hA hshad hcompl hU₀_fd 0 j (delayEvolOp A j 0 φ₀)‖ := by
                    rw [← h0_eq]; simp
                _ ≤ Q' * ‖delayEvolOp A j 0 φ₀‖ := hQ' 0 j (Nat.zero_le j) _ (hu_mem j)
            · push Not at hneg
              let i : ℕ := ((k : ℤ) + θ.1).toNat
              have hij : i ≤ j := by
                have : a = i := by dsimp only [a, i]; omega
                omega
              have hi_eq : delayEvolOp A i 0 φ₀ =
                  unstableEvolInv hA hshad hcompl hU₀_fd i j (delayEvolOp A j 0 φ₀) := by
                rw [← delayEvolOp_comp_apply A (Nat.zero_le i) hij φ₀]
                exact (unstableEvolInv_delayEvolOp hA hshad hcompl hU₀_fd hij (hu_mem i)).symm
              calc ‖u ((k : ℤ) + θ.1)‖
                  ≤ ‖delaySegment r u i‖ := by
                    rw [show (k : ℤ) + θ.1 = (i : ℤ) + (zeroDelayIdx r).1 by
                      simp only [i, zeroDelayIdx_coe]; omega]
                    exact norm_apply_le_norm_delaySegment r u i (zeroDelayIdx r)
                _ = ‖unstableEvolInv hA hshad hcompl hU₀_fd i j (delayEvolOp A j 0 φ₀)‖ := by
                    rw [hu_seg i, hi_eq]
                _ ≤ Q' * ‖delayEvolOp A j 0 φ₀‖ := hQ' i j hij _ (hu_mem j)
          calc f j * ‖u ((k : ℤ) + θ.1)‖
              ≤ ‖delayEvolOp A j 0 φ₀‖⁻¹ * (Q' * ‖delayEvolOp A j 0 φ₀‖) :=
                mul_le_mul_of_nonneg_left hu_le (hf_nonneg j)
            _ = Q' := by field_simp [(hu_pos j).ne']
        have hcard : b - a ≤ r + 1 := by dsimp only [a, b]; omega
        calc ∑ j ∈ Finset.Ico a b, f j * ‖u ((k : ℤ) + θ.1)‖
            ≤ ∑ _ ∈ Finset.Ico a b, Q' := Finset.sum_le_sum hterm
          _ = ((b - a : ℕ) : ℝ) * Q' := by simp [Nat.card_Ico, Finset.sum_const]
          _ ≤ ((r + 1 : ℕ) : ℝ) * Q' := by gcongr
          _ = Q' * ((r : ℝ) + 1) := by push_cast; ring
      rw [hzk_eq]
      calc ‖delayFunctional A k _‖
          ≤ ‖delayFunctional A k‖ * _ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ M * (Q' * ((r : ℝ) + 1)) :=
            mul_le_mul (norm_delayFunctional_le hA k) hdiff_le (norm_nonneg _) hM_pos.le
        _ = M * Q' * ((r : ℝ) + 1) := by ring
    have hz_bdd : BddAbove (Set.range fun k : ℕ => ‖z k‖) :=
      ⟨M * Q' * ((r : ℝ) + 1), by rintro _ ⟨k, rfl⟩; exact hz_bound k⟩
    have hx_le := hC hz_bdd hx_sol hx_lt hx_U₀ hx_bdd
    have hxn_upper : ‖delaySegment r x n‖ ≤ C * M * Q' * ((r : ℝ) + 1) := by
      refine norm_delaySegment_le (by positivity) fun θ => ?_
      have hθ1 := θ.2.1
      calc ‖x ((n : ℤ) + θ.1)‖
          ≤ C * (⨆ k : ℕ, ‖z k‖) := hx_le _ (by omega)
        _ ≤ C * (M * Q' * ((r : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left (ciSup_le hz_bound) hC_pos.le
        _ = C * M * Q' * ((r : ℝ) + 1) := by ring
    let Bχ : ℝ := ∑ j ∈ Finset.Ico n (m + 1), f j
    have hBχ_nonneg : 0 ≤ Bχ := Finset.sum_nonneg fun j _ => hf_nonneg j
    have hxn_lower : Bχ * ‖unstableEvolInv hA hshad hcompl hU₀_fd n m φ‖ ≤ ‖delaySegment r x n‖ :=
      mul_norm_le_norm_of_pointwise hBχ_nonneg fun θ => by
        have hθ1 := θ.2.1; have hθ2 := θ.2.2
        have hχ_ge : Bχ ≤ χ ((n : ℤ) + θ.1) :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => by
            rw [Finset.mem_Ico] at hj ⊢; omega) (fun j _ _ => hf_nonneg j)
        have hu_eq : u ((n : ℤ) + θ.1) = unstableEvolInv hA hshad hcompl hU₀_fd n m φ θ := by
          rw [← hu_inv n (by omega), ← hu_seg n, delaySegment_apply]
        calc Bχ * ‖unstableEvolInv hA hshad hcompl hU₀_fd n m φ θ‖
            ≤ χ ((n : ℤ) + θ.1) * ‖u ((n : ℤ) + θ.1)‖ := by
              rw [hu_eq]; exact mul_le_mul_of_nonneg_right hχ_ge (norm_nonneg _)
          _ = ‖delaySegment r x n θ‖ := by
              have hnot : ¬ (n : ℤ) + θ.1 < -(r : ℤ) := by omega
              simp only [delaySegment_apply, x, ite_eq_right hnot,
                norm_smul, norm_algebraMap', Real.norm_of_nonneg (hχ_nonneg _)]
    have hBχ_lower : ((m - n + 1 : ℕ) : ℝ) / (Q' * ‖φ‖) ≤ Bχ := by
      have hterm : ∀ j ∈ Finset.Ico n (m + 1), (Q' * ‖φ‖)⁻¹ ≤ f j := fun j hj => by
        rw [Finset.mem_Ico] at hj
        have hjm : j ≤ m := by omega
        dsimp only [f]
        rw [hu_inv j hjm]
        exact inv_anti₀ (by rw [← hu_inv j hjm]; exact hu_pos j) (hQ' j m hjm φ hφ)
      calc ((m - n + 1 : ℕ) : ℝ) / (Q' * ‖φ‖)
          = (((m + 1) - n : ℕ) : ℝ) * (Q' * ‖φ‖)⁻¹ := by
            rw [show (m + 1) - n = m - n + 1 by omega, div_eq_mul_inv]
        _ = ∑ _ ∈ Finset.Ico n (m + 1), (Q' * ‖φ‖)⁻¹ := by simp [Nat.card_Ico, Finset.sum_const]
        _ ≤ Bχ := Finset.sum_le_sum hterm
    have hQ'φ_pos : 0 < Q' * ‖φ‖ := mul_pos hQ'_pos hφ_pos
    have hN'_le : (N' : ℝ) < ((m - n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : N' < m - n + 1)
    have hfinal : (N' : ℝ) / (Real.exp 1 * Q') < C * M * Q' * ((r : ℝ) + 1) := by
      have h1 : (N' : ℝ) / (Q' * ‖φ‖) < Bχ :=
        lt_of_lt_of_le ((div_lt_div_iff_of_pos_right hQ'φ_pos).mpr hN'_le) hBχ_lower
      have h2 : ((N' : ℝ) / (Q' * ‖φ‖)) * (Real.exp (-1) * ‖φ‖) <
          Bχ * ‖unstableEvolInv hA hshad hcompl hU₀_fd n m φ‖ :=
        lt_of_lt_of_le
          (mul_lt_mul_of_pos_left hgt (div_pos (Nat.cast_pos.mpr hN'_pos) hQ'φ_pos))
          (mul_le_mul_of_nonneg_right h1.le (norm_nonneg _))
      have h3 : ((N' : ℝ) / (Q' * ‖φ‖)) * (Real.exp (-1) * ‖φ‖) =
          (N' : ℝ) / (Real.exp 1 * Q') := by
        rw [Real.exp_neg]; field_simp [hQ'_pos.ne', hφ_pos.ne', (Real.exp_pos 1).ne']
      exact lt_of_lt_of_le (by linarith) (hxn_lower.trans hxn_upper)
    have hcontra : (N' : ℝ) < Real.exp 1 * C * M * Q' ^ 2 * ((r : ℝ) + 1) := by
      have h := (div_lt_iff₀ (mul_pos (Real.exp_pos 1) hQ'_pos)).mp hfinal
      nlinarith
    linarith
  have hiter : ∀ (k n : ℕ), ∀ φ ∈ delayUnstableSubspace A U₀ (n + k * N'),
      ‖unstableEvolInv hA hshad hcompl hU₀_fd n (n + k * N') φ‖ ≤
        Real.exp (-(k : ℝ)) * ‖φ‖ := by
    intro k
    induction k with
    | zero =>
      intro n φ hφ
      rw [Nat.zero_mul, Nat.add_zero] at hφ ⊢
      rw [unstableEvolInv_self_of_mem hA hshad hcompl hU₀_fd hφ]
      simp
    | succ k ih =>
      intro n φ hφ
      have hn_le : n ≤ n + k * N' := Nat.le_add_right n _
      rw [show n + (k + 1) * N' = n + k * N' + N' by ring] at hφ ⊢
      rw [← unstableEvolInv_comp hA hshad hcompl hU₀_fd hn_le (Nat.le_add_right _ N') φ]
      have hmem :=
        unstableEvolInv_mem_unstable hA hshad hcompl hU₀_fd (Nat.le_add_right (n + k * N') N') φ
      calc ‖unstableEvolInv hA hshad hcompl hU₀_fd n (n + k * N')
              (unstableEvolInv hA hshad hcompl hU₀_fd (n + k * N') (n + k * N' + N') φ)‖
          ≤ Real.exp (-(k : ℝ)) *
              ‖unstableEvolInv hA hshad hcompl hU₀_fd (n + k * N') (n + k * N' + N') φ‖ :=
            ih n _ hmem
        _ ≤ Real.exp (-(k : ℝ)) * (Real.exp (-1) * ‖φ‖) :=
            mul_le_mul_of_nonneg_left (hstep _ _ le_rfl φ hφ) (Real.exp_pos _).le
        _ = Real.exp (-((k + 1 : ℕ) : ℝ)) * ‖φ‖ := by
            rw [← mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring
  refine ⟨Real.exp 1 * Q', 1 / (N' : ℝ), mul_pos (Real.exp_pos 1) hQ'_pos,
    one_div_pos.mpr (Nat.cast_pos.mpr hN'_pos), fun n m hnm φ hφ => ?_⟩
  let k : ℕ := (m - n) / N'
  let h : ℕ := (m - n) % N'
  have hkh : m - n = k * N' + h := by dsimp only [k, h]; rw [Nat.mul_comm, Nat.div_add_mod]
  have hh_lt : h < N' := Nat.mod_lt _ hN'_pos
  have hnk : n ≤ n + k * N' := Nat.le_add_right n _
  have hkm : n + k * N' ≤ m := by omega
  have hmem := unstableEvolInv_mem_unstable hA hshad hcompl hU₀_fd hkm φ
  have hexp_le : Real.exp (-(k : ℝ)) ≤
      Real.exp 1 * Real.exp (-(1 / (N' : ℝ)) * ((m - n : ℕ) : ℝ)) :=
    exp_neg_div_le hN'_pos (by rw [hkh, add_mul, one_mul]; exact Nat.add_lt_add_left hh_lt (k * N'))
  calc ‖unstableEvolInv hA hshad hcompl hU₀_fd n m φ‖
      = ‖unstableEvolInv hA hshad hcompl hU₀_fd n (n + k * N')
          (unstableEvolInv hA hshad hcompl hU₀_fd (n + k * N') m φ)‖ := by
        rw [unstableEvolInv_comp hA hshad hcompl hU₀_fd hnk hkm φ]
    _ ≤ Real.exp (-(k : ℝ)) * ‖unstableEvolInv hA hshad hcompl hU₀_fd (n + k * N') m φ‖ :=
        hiter k n _ hmem
    _ ≤ Real.exp (-(k : ℝ)) * (Q' * ‖φ‖) :=
        mul_le_mul_of_nonneg_left (hQ' _ _ hkm φ hφ) (Real.exp_pos _).le
    _ ≤ (Real.exp 1 * Real.exp (-(1 / (N' : ℝ)) * ((m - n : ℕ) : ℝ))) * (Q' * ‖φ‖) :=
        mul_le_mul_of_nonneg_right hexp_le (mul_nonneg hQ'_pos.le (norm_nonneg φ))
    _ = Real.exp 1 * Q' * Real.exp (-(1 / (N' : ℝ)) * ((m - n : ℕ) : ℝ)) * ‖φ‖ := by ring

/-- The dichotomy projections `P_n` are uniformly bounded in operator norm. -/
theorem uniform_bound_delayDichotomyProj [CompleteSpace X] {r : ℕ}
    {A : Fin (r + 1) → ℕ → (X →L[𝕜] X)} {K : ℝ}
    (hA : HasUniformCoeffBound A K) (hshad : IsDelayShadowable A)
    {U₀ : Submodule 𝕜 (DelayPhaseSpace X r)}
    (hcompl : IsCompl (delayStableSubspace A 0) U₀) (hU₀_fd : FiniteDimensional 𝕜 U₀) :
    ∃ C_P : ℝ, 0 < C_P ∧ ∀ n : ℕ, ‖delayDichotomyProj hA hshad hcompl hU₀_fd n‖ ≤ C_P := by
  obtain ⟨D, lam, hD_pos, hlam_pos, hS⟩ := exp_est_stable hA hshad hcompl hU₀_fd
  obtain ⟨D', lam', hD'_pos, hlam'_pos, hU⟩ := exp_est_unstable hA hshad hcompl hU₀_fd
  obtain ⟨k, hk⟩ := exists_nat_ge (max (Real.log D / lam) (Real.log (2 * D') / lam'))
  have hS_k : D * Real.exp (-lam * (k : ℝ)) ≤ 1 := by
    have hk1 : Real.log D ≤ lam * (k : ℝ) := by
      rw [mul_comm]
      exact (div_le_iff₀ hlam_pos).mp ((le_max_left _ _).trans hk)
    calc D * Real.exp (-lam * (k : ℝ))
        ≤ D * Real.exp (-Real.log D) := by gcongr; linarith
      _ = D * D⁻¹ := by rw [Real.exp_neg, Real.exp_log hD_pos]
      _ = 1 := mul_inv_cancel₀ hD_pos.ne'
  have hU_k : D' * Real.exp (-lam' * (k : ℝ)) ≤ 1 / 2 := by
    have hk2 : Real.log (2 * D') ≤ lam' * (k : ℝ) := by
      rw [mul_comm lam' (k : ℝ)]
      exact (div_le_iff₀ hlam'_pos).mp ((le_max_right _ _).trans hk)
    have h2D' : 0 < 2 * D' := by linarith
    have h1 : 2 * D' * Real.exp (-lam' * (k : ℝ)) ≤ 1 := by
      calc 2 * D' * Real.exp (-lam' * (k : ℝ))
          ≤ 2 * D' * Real.exp (-Real.log (2 * D')) := by gcongr; linarith
        _ = 2 * D' * (2 * D')⁻¹ := by rw [Real.exp_neg, Real.exp_log h2D']
        _ = 1 := mul_inv_cancel₀ h2D'.ne'
    linarith
  set ω : ℝ := Real.log (((r + 1 : ℕ) : ℝ) * K * (1 + (r : ℝ)))
  let C_P : ℝ := Real.exp (ω * (k : ℝ)) + 2
  have hCP_pos : 0 < C_P := by positivity
  refine ⟨C_P, hCP_pos, fun m => ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ hCP_pos.le fun φ => ?_
  let Pm := delayDichotomyProj hA hshad hcompl hU₀_fd m
  let x : DelayPhaseSpace X r := Pm φ
  let y : DelayPhaseSpace X r := (1 - Pm) φ
  let z : DelayPhaseSpace X r := delayEvolOp A (m + k) m y
  have hx_mem := delayDichotomyProj_mem_stable hA hshad hcompl hU₀_fd m φ
  have hy_mem := sub_delayDichotomyProj_mem_unstable hA hshad hcompl hU₀_fd m φ
  have hz_mem : z ∈ delayUnstableSubspace A U₀ (m + k) :=
    (delayEvolOp_bijOn_unstableSubspace (A := A) hcompl (Nat.le_add_right m k)).mapsTo hy_mem
  have hy_eq : y = unstableEvolInv hA hshad hcompl hU₀_fd m (m + k) z :=
    (unstableEvolInv_delayEvolOp hA hshad hcompl hU₀_fd (Nat.le_add_right m k) hy_mem).symm
  have h2y_le_z : 2 * ‖y‖ ≤ ‖z‖ := by
    have hy_le : ‖y‖ ≤ (1 / 2) * ‖z‖ := by
      rw [hy_eq]
      calc ‖unstableEvolInv hA hshad hcompl hU₀_fd m (m + k) z‖
          ≤ D' * Real.exp (-lam' * ((m + k - m : ℕ) : ℝ)) * ‖z‖ :=
            hU m (m + k) (Nat.le_add_right m k) z hz_mem
        _ = (D' * Real.exp (-lam' * (k : ℝ))) * ‖z‖ := by rw [Nat.add_sub_cancel_left]
        _ ≤ (1 / 2) * ‖z‖ := mul_le_mul_of_nonneg_right hU_k (norm_nonneg z)
    linarith
  have hsplit : φ = x + y := by dsimp only [x, y]; simp only [sub_apply, one_apply_eq_self]; abel
  have hx_le : ‖x‖ ≤ ‖φ‖ + ‖y‖ := by
    have : x = φ - y := by rw [hsplit]; abel
    rw [this]; exact norm_sub_le φ y
  have hTφ : ‖delayEvolOp A (m + k) m φ‖ ≤ Real.exp (ω * (k : ℝ)) * ‖φ‖ := by
    calc ‖delayEvolOp A (m + k) m φ‖
        ≤ ‖delayEvolOp A (m + k) m‖ * ‖φ‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ Real.exp (ω * ((m + k - m : ℕ) : ℝ)) * ‖φ‖ :=
          mul_le_mul_of_nonneg_right (norm_delayEvolOp_le hA (Nat.le_add_right m k)) (norm_nonneg φ)
      _ = Real.exp (ω * (k : ℝ)) * ‖φ‖ := by rw [Nat.add_sub_cancel_left]
  have hTx : ‖delayEvolOp A (m + k) m x‖ ≤ ‖x‖ := by
    calc ‖delayEvolOp A (m + k) m x‖
        ≤ D * Real.exp (-lam * ((m + k - m : ℕ) : ℝ)) * ‖x‖ :=
          hS m (m + k) (Nat.le_add_right m k) x hx_mem
      _ = (D * Real.exp (-lam * (k : ℝ))) * ‖x‖ := by rw [Nat.add_sub_cancel_left]
      _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hS_k (norm_nonneg x)
      _ = ‖x‖ := one_mul _
  have hz_le : ‖z‖ ≤ Real.exp (ω * (k : ℝ)) * ‖φ‖ + (‖φ‖ + ‖y‖) := by
    have hz_sub : z = delayEvolOp A (m + k) m φ - delayEvolOp A (m + k) m x := by
      dsimp only [z]; rw [show y = φ - x by rw [hsplit]; abel, map_sub]
    rw [hz_sub]
    have := norm_sub_le (delayEvolOp A (m + k) m φ) (delayEvolOp A (m + k) m x)
    linarith [hTφ, hTx, hx_le]
  have hy_final : ‖y‖ ≤ (Real.exp (ω * (k : ℝ)) + 1) * ‖φ‖ := by linarith [h2y_le_z, hz_le]
  have hPm_eq : ‖Pm φ‖ = ‖x‖ := rfl
  rw [hPm_eq]
  have hCP_eq : C_P * ‖φ‖ = ‖φ‖ + (Real.exp (ω * (k : ℝ)) + 1) * ‖φ‖ := by dsimp only [C_P]; ring
  linarith [hx_le, hy_final, hCP_eq]

/-- If the linear delay equation with compact, uniformly bounded coefficients is shadowable on
`ℤ⁺₀`, then it admits an exponential dichotomy on `ℤ⁺₀`. -/
theorem hasDelayExponentialDichotomy_of_isDelayShadowable [CompleteSpace X] {r : ℕ}
    {A : Fin (r + 1) → ℕ → (X →L[𝕜] X)} {K : ℝ}
    (hcomp : ∀ (j : Fin (r + 1)) (n : ℕ), IsCompactOperator (A j n))
    (hA : HasUniformCoeffBound A K) (hshad : IsDelayShadowable A) :
    HasDelayExponentialDichotomy A := by
  obtain ⟨U₀, hcompl, hU₀_fd⟩ := exists_stableSubspace_zero_complement hcomp hA hshad
  let P := delayDichotomyProj hA hshad hcompl hU₀_fd
  let Uinv := unstableEvolInv hA hshad hcompl hU₀_fd
  obtain ⟨D₁, lam₁, hD₁, hlam₁, hS⟩ := exp_est_stable hA hshad hcompl hU₀_fd
  obtain ⟨D₂, lam₂, hD₂, hlam₂, hU⟩ := exp_est_unstable hA hshad hcompl hU₀_fd
  obtain ⟨C_P, hCP, hP_bdd⟩ := uniform_bound_delayDichotomyProj hA hshad hcompl hU₀_fd
  let D : ℝ := max (D₁ * C_P) (D₂ * (1 + C_P))
  let lam : ℝ := min lam₁ lam₂
  have hD_pos : 0 < D := lt_of_lt_of_le (mul_pos hD₁ hCP) (le_max_left _ _)
  have hlam_pos : 0 < lam := lt_min hlam₁ hlam₂
  have hker : ∀ k : ℕ,
      (LinearMap.ker (P k).toLinearMap : Set (DelayPhaseSpace X r)) =
        (delayUnstableSubspace A U₀ k : Set (DelayPhaseSpace X r)) := fun k => by
    ext φ; exact mem_ker_delayDichotomyProj_iff hA hshad hcompl hU₀_fd
  rw [hasDelayExponentialDichotomy_iff]
  refine ⟨P, Uinv, D, lam, hD_pos, hlam_pos,
    delayDichotomyProj_mul_self hA hshad hcompl hU₀_fd,
    fun _ _ hmn => delayDichotomyProj_comp_delayEvolOp hA hshad hcompl hU₀_fd hmn,
    fun n m hmn => by rw [hker m, hker n]; exact delayEvolOp_bijOn_unstableSubspace hcompl hmn,
    fun n m hnm φ => ⟨?_, ?_, ?_⟩,
    fun n m hmn => ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun φ => ?_,
    fun n m hnm => ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun φ => ?_⟩
  · rw [mem_ker_delayDichotomyProj_iff]
    exact unstableEvolInv_mem_unstable hA hshad hcompl hU₀_fd hnm φ
  · exact delayEvolOp_unstableEvolInv hA hshad hcompl hU₀_fd hnm φ
  · intro hφ
    rw [mem_ker_delayDichotomyProj_iff] at hφ
    exact unstableEvolInv_delayEvolOp hA hshad hcompl hU₀_fd hnm hφ
  · change ‖delayEvolOp A n m (P m φ)‖ ≤ D * Real.exp (-lam * ((n - m : ℕ) : ℝ)) * ‖φ‖
    have hmem := delayDichotomyProj_mem_stable hA hshad hcompl hU₀_fd m φ
    have hexp : Real.exp (-lam₁ * ((n - m : ℕ) : ℝ)) ≤ Real.exp (-lam * ((n - m : ℕ) : ℝ)) :=
      Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left lam₁ lam₂)) (Nat.cast_nonneg _))
    have hPφ : ‖P m φ‖ ≤ C_P * ‖φ‖ :=
      (ContinuousLinearMap.le_opNorm (P m) φ).trans
        (mul_le_mul_of_nonneg_right (hP_bdd m) (norm_nonneg φ))
    calc ‖delayEvolOp A n m (P m φ)‖
        ≤ D₁ * Real.exp (-lam₁ * ((n - m : ℕ) : ℝ)) * ‖P m φ‖ := hS m n hmn (P m φ) hmem
      _ ≤ D₁ * Real.exp (-lam * ((n - m : ℕ) : ℝ)) * (C_P * ‖φ‖) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hexp hD₁.le) hPφ (norm_nonneg _) (by positivity)
      _ = (D₁ * C_P) * Real.exp (-lam * ((n - m : ℕ) : ℝ)) * ‖φ‖ := by ring
      _ ≤ D * Real.exp (-lam * ((n - m : ℕ) : ℝ)) * ‖φ‖ := by gcongr; exact le_max_left _ _
  · change ‖Uinv n m ((1 - P m) φ)‖ ≤ D * Real.exp (-lam * ((m - n : ℕ) : ℝ)) * ‖φ‖
    have hmem := sub_delayDichotomyProj_mem_unstable hA hshad hcompl hU₀_fd m φ
    have hexp : Real.exp (-lam₂ * ((m - n : ℕ) : ℝ)) ≤ Real.exp (-lam * ((m - n : ℕ) : ℝ)) :=
      Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right lam₁ lam₂)) (Nat.cast_nonneg _))
    have hQφ : ‖(1 - P m) φ‖ ≤ (1 + C_P) * ‖φ‖ := by
      have hsub : (1 - P m) φ = φ - P m φ := by simp only [sub_apply, one_apply_eq_self]
      have h1 := norm_sub_le φ (P m φ)
      have h2 := ContinuousLinearMap.le_opNorm (P m) φ
      have h3 : ‖P m‖ * ‖φ‖ ≤ C_P * ‖φ‖ :=
        mul_le_mul_of_nonneg_right (hP_bdd m) (norm_nonneg φ)
      rw [hsub]
      linarith
    calc ‖Uinv n m ((1 - P m) φ)‖
        ≤ D₂ * Real.exp (-lam₂ * ((m - n : ℕ) : ℝ)) * ‖(1 - P m) φ‖ :=
          hU n m hnm ((1 - P m) φ) hmem
      _ ≤ D₂ * Real.exp (-lam * ((m - n : ℕ) : ℝ)) * ((1 + C_P) * ‖φ‖) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hexp hD₂.le) hQφ (norm_nonneg _) (by positivity)
      _ = (D₂ * (1 + C_P)) * Real.exp (-lam * ((m - n : ℕ) : ℝ)) * ‖φ‖ := by ring
      _ ≤ D * Real.exp (-lam * ((m - n : ℕ) : ℝ)) * ‖φ‖ := by gcongr; exact le_max_right _ _

end Bounds

end Papers.arxiv_2401_10767
