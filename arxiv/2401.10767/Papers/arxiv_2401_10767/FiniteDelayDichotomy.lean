module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Backes, Davor Dragicevic, Mihaly
   Pituk, "Shadowing and hyperbolicity for linear delay difference equations", arXiv:2401.10767v2,
   https://arxiv.org/abs/2401.10767v1, DOI: https://doi.org/10.1017/prm.2024.124. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_10767.Defs
public import Papers.arxiv_2401_10767.SchafferAndSubspace

import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import TauCeti.Analysis.Normed.Operator.Banach

/-!
# Stable/Unstable Splitting and Dichotomy Projections for Finite-Delay Equations

Formalization of Claims `LEM2`, `lem: invertibility`, `splitting`, and construction of the
dichotomy projections `delayDichotomyProj` (`P_n`) and backward unstable inverse evolution
`unstableEvolInv` (`T(n, m)|_{𝒰(m)}` for `n ≤ m`) in Section 2 of Backes, Dragičević, and Pituk
(`arXiv:2401.10767`).

## Main declarations

* `Papers.«arxiv-2401.10767».perron_unique_in_complement`: uniqueness and operator-norm bound
  for bounded nonhomogeneous solutions in a complement `𝒰` of `𝒮(0)` (`LEM2`, `\eqref{cgt}`).
* `Papers.«arxiv-2401.10767».delayUnstableSubspace`: propagated unstable subspaces
  `𝒰(n) = T(n, 0) 𝒰`.
* `Papers.«arxiv-2401.10767».delayEvolOp_mapsTo_stableSubspace`,
  `Papers.«arxiv-2401.10767».delayEvolOp_map_unstableSubspace`: forward invariance
  `\eqref{eq: invariance S U}`.
* `Papers.«arxiv-2401.10767».delayEvolOp_bijOn_unstableSubspace`: invertibility of
  `T(n, m)|_{𝒰(m)} : 𝒰(m) → 𝒰(n)` (Claim `lem: invertibility`).
* `Papers.«arxiv-2401.10767».isCompl_stable_unstable`: direct-sum splitting `ℬ_r = 𝒮(n) ⊕ 𝒰(n)`
  (Claim `splitting`).
* `Papers.«arxiv-2401.10767».delayDichotomyProj`: bounded projection `P_n` onto `𝒮(n)` along `𝒰(n)`.
* `Papers.«arxiv-2401.10767».unstableEvolInv`: backward evolution operator along `𝒰`.

## Source correspondence

* `main.tex` (Section 2, lines 605–676, 1089):
  - Claim `\ref{LEM2}` (`\eqref{cgt}`): `perron_unique_in_complement`.
  - Eq. `\eqref{eq: invariance S U}`: `delayEvolOp_mapsTo_stableSubspace`,
    `delayEvolOp_map_unstableSubspace`.
  - Claim `\ref{lem: invertibility}`: `delayEvolOp_bijOn_unstableSubspace`.
  - Claim `\ref{splitting}` (`\eqref{SPLImainresult1}`): `isCompl_stable_unstable`.
  - Dichotomy projections `P_n` and backward unstable inverse: `delayDichotomyProj`,
    `unstableEvolInv`.
-/

public section

open Filter Set Metric Topology

namespace Papers.arxiv_2401_10767

section DichotomyFromShadowing

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private lemma solveDelayFrom_zero {r : ℕ} (A : Fin (r + 1) → ℕ → (X →L[𝕜] X)) (m : ℕ)
    {idx : ℤ} (hidx : (m : ℤ) - (r : ℤ) ≤ idx) :
    solveDelayFrom A m (0 : DelayPhaseSpace X r) idx = 0 := by
  by_cases hle : idx ≤ (m : ℤ)
  · have hθ : idx - (m : ℤ) ∈ Set.Icc (-(r : ℤ)) 0 := ⟨by omega, by omega⟩
    have hidx' : idx = (m : ℤ) + (⟨idx - (m : ℤ), hθ⟩ : DelayIndex r).1 := by simp
    rw [hidx', solveDelayFrom_initial]
    rfl
  · push Not at hle
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, idx = (m : ℤ) + (k + 1 : ℕ) :=
      ⟨(idx - (m : ℤ) - 1).toNat, by omega⟩
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      have hk : (m : ℤ) + (k + 1 : ℕ) = ((m + k : ℕ) : ℤ) + 1 := by push_cast; ring
      rw [hk, solveDelayFrom_succ A m (m + k) (by omega)]
      have hseg : delaySegment r (solveDelayFrom A m (0 : DelayPhaseSpace X r)) (m + k) = 0 := by
        ext θ
        simp only [delaySegment_apply, Pi.zero_apply]
        have hθ1 := θ.2.1
        have hθ2 := θ.2.2
        by_cases hle' : ((m + k : ℕ) : ℤ) + θ.1 ≤ (m : ℤ)
        · have hθ' : ((m + k : ℕ) : ℤ) + θ.1 - (m : ℤ) ∈ Set.Icc (-(r : ℤ)) 0 :=
            ⟨by omega, by omega⟩
          have hrew : ((m + k : ℕ) : ℤ) + θ.1 =
              (m : ℤ) + (⟨((m + k : ℕ) : ℤ) + θ.1 - (m : ℤ), hθ'⟩ : DelayIndex r).1 := by simp
          rw [hrew, solveDelayFrom_initial]
          rfl
        · push Not at hle'
          obtain ⟨j, hjlt, hj⟩ :
              ∃ j : ℕ, j < k ∧ ((m + k : ℕ) : ℤ) + θ.1 = (m : ℤ) + (j + 1 : ℕ) :=
            ⟨(((m + k : ℕ) : ℤ) + θ.1 - (m : ℤ) - 1).toNat, by omega, by omega⟩
          rw [hj]
          exact ih j hjlt (by omega) (by omega)
      rw [hseg, map_zero]

private lemma eq_of_isNonhomDelaySol_of_delaySegment_eq {r : ℕ}
    {A : Fin (r + 1) → ℕ → (X →L[𝕜] X)} {z : ℕ → X} {m : ℕ} {x y : ℤ → X}
    (hx : IsNonhomDelaySol A z m x) (hy : IsNonhomDelaySol A z m y)
    (hseg : delaySegment r x m = delaySegment r y m) {idx : ℤ}
    (hidx : (m : ℤ) - (r : ℤ) ≤ idx) : x idx = y idx := by
  have hsol : IsDelaySol A m (x - y) := by
    rw [isDelaySol_iff]
    intro n hn
    simp only [Pi.sub_apply, delaySegment_sub, map_sub,
      isNonhomDelaySol_iff.mp hx n hn, isNonhomDelaySol_iff.mp hy n hn]
    abel
  have h0 : delaySegment r (x - y) m = 0 := by
    rw [delaySegment_sub, hseg, sub_self]
  have hdiff := eq_solveDelayFrom_of_isDelaySol hsol hidx
  rw [h0, solveDelayFrom_zero A m hidx] at hdiff
  exact sub_eq_zero.mp hdiff

private lemma isNonhomDelaySol_of_tendsto {r : ℕ}
    {A : Fin (r + 1) → ℕ → (X →L[𝕜] X)} {z_seq : ℕ → ℕ → X} {z : ℕ → X}
    {x_seq : ℕ → ℤ → X} {x : ℤ → X} {m : ℕ}
    (hsol : ∀ k : ℕ, IsNonhomDelaySol A (z_seq k) m (x_seq k))
    (hz : ∀ n : ℕ, Tendsto (fun k => z_seq k n) atTop (𝓝 (z n)))
    (hx : ∀ idx : ℤ, (m : ℤ) - (r : ℤ) ≤ idx → Tendsto (fun k => x_seq k idx) atTop (𝓝 (x idx))) :
    IsNonhomDelaySol A z m x := by
  rw [isNonhomDelaySol_iff]
  intro n hn
  have hlhs : Tendsto (fun k => x_seq k ((n : ℤ) + 1)) atTop (𝓝 (x ((n : ℤ) + 1))) :=
    hx ((n : ℤ) + 1) (by omega)
  have hseg : Tendsto (fun k => delaySegment r (x_seq k) n) atTop (𝓝 (delaySegment r x n)) := by
    rw [tendsto_pi_nhds]
    intro θ
    have hθ := θ.2.1
    simp only [delaySegment_apply]
    exact hx ((n : ℤ) + θ.1) (by omega)
  have hrhs : Tendsto (fun k => delayFunctional A n (delaySegment r (x_seq k) n) + z_seq k n)
      atTop (𝓝 (delayFunctional A n (delaySegment r x n) + z n)) :=
    ((delayFunctional A n).continuous.tendsto _ |>.comp hseg).add (hz n)
  have heq : (fun k => x_seq k ((n : ℤ) + 1)) =
      fun k => delayFunctional A n (delaySegment r (x_seq k) n) + z_seq k n := by
    ext k
    exact isNonhomDelaySol_iff.mp (hsol k) n hn
  rw [heq] at hlhs
  exact tendsto_nhds_unique hlhs hrhs

/-- Given a finite-dimensional complement `𝒰` of `𝒮(0)`, every bounded forcing `z : ℕ → X`
admits a unique bounded solution `x : ℤ → X` of `x(n + 1) = L_n(x_n) + z(n)` on `ℤ⁺_{-r}`
(extended by `0` below `-r`) with `x_0 ∈ 𝒰`, and `sup_{n ≥ -r} ‖x(n)‖ ≤ C sup_{n ≥ 0} ‖z(n)‖`. -/
theorem perron_unique_in_complement [CompleteSpace X] {r : ℕ}
    {A : Fin (r + 1) → ℕ → (X →L[𝕜] X)} (hshad : IsDelayShadowable A)
    {U₀ : Submodule 𝕜 (DelayPhaseSpace X r)}
    (hcompl : IsCompl (delayStableSubspace A 0) U₀) (hU₀_fd : FiniteDimensional 𝕜 U₀) :
    (∀ {z : ℕ → X}, BddAbove (Set.range fun n : ℕ => ‖z n‖) →
      ∃! x : ℤ → X,
        IsNonhomDelaySol A z 0 x ∧
        (∀ idx : ℤ, idx < -(r : ℤ) → x idx = 0) ∧
        delaySegment r x 0 ∈ U₀ ∧
        BddAbove (Set.range fun k : ℕ => ‖x (-(r : ℤ) + (k : ℤ))‖)) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ {z : ℕ → X}, BddAbove (Set.range fun n : ℕ => ‖z n‖) →
      ∀ {x : ℤ → X},
        IsNonhomDelaySol A z 0 x →
        (∀ idx : ℤ, idx < -(r : ℤ) → x idx = 0) →
        delaySegment r x 0 ∈ U₀ →
        BddAbove (Set.range fun k : ℕ => ‖x (-(r : ℤ) + (k : ℤ))‖) →
        ∀ idx : ℤ, -(r : ℤ) ≤ idx → ‖x idx‖ ≤ C * (⨆ n : ℕ, ‖z n‖) := by
  have huniq : ∀ {z : ℕ → X} {x y : ℤ → X},
      IsNonhomDelaySol A z 0 x → (∀ idx : ℤ, idx < -(r : ℤ) → x idx = 0) →
      delaySegment r x 0 ∈ U₀ → BddAbove (Set.range fun k : ℕ => ‖x (-(r : ℤ) + (k : ℤ))‖) →
      IsNonhomDelaySol A z 0 y → (∀ idx : ℤ, idx < -(r : ℤ) → y idx = 0) →
      delaySegment r y 0 ∈ U₀ → BddAbove (Set.range fun k : ℕ => ‖y (-(r : ℤ) + (k : ℤ))‖) →
      x = y := by
    intro z x y hx hx_lt hxU hx_bdd hy hy_lt hyU hy_bdd
    have hdiff_sol : IsDelaySol A 0 (x - y) := by
      rw [isDelaySol_iff]
      intro n hn
      simp only [Pi.sub_apply, delaySegment_sub, map_sub,
        isNonhomDelaySol_iff.mp hx n hn, isNonhomDelaySol_iff.mp hy n hn]
      abel
    have hdiff_U : delaySegment r (x - y) 0 ∈ U₀ := by
      rw [delaySegment_sub]
      exact U₀.sub_mem hxU hyU
    have hdiff_S : delaySegment r (x - y) 0 ∈ delayStableSubspace A 0 := by
      rw [mem_delayStableSubspace_iff]
      obtain ⟨Cx, hCx⟩ := hx_bdd
      obtain ⟨Cy, hCy⟩ := hy_bdd
      refine ⟨max Cx 0 + max Cy 0, ?_⟩
      rintro _ ⟨k, rfl⟩
      dsimp only
      rw [Nat.zero_add, delayEvolOp_apply_of_isDelaySol (Nat.zero_le k) hdiff_sol]
      refine norm_delaySegment_le (by positivity) fun θ => ?_
      have hθ := θ.2.1
      let idx_k : ℕ := ((k : ℕ) + (r : ℕ) + θ.1).toNat
      have hidx_eq : ((k : ℕ) : ℤ) + θ.1 = -(r : ℤ) + (idx_k : ℤ) := by
        simp only [idx_k]
        omega
      simp only [Pi.sub_apply]
      calc ‖x (((k : ℕ) : ℤ) + θ.1) - y (((k : ℕ) : ℤ) + θ.1)‖
          ≤ ‖x (((k : ℕ) : ℤ) + θ.1)‖ + ‖y (((k : ℕ) : ℤ) + θ.1)‖ := norm_sub_le _ _
        _ ≤ Cx + Cy := by
            rw [hidx_eq]
            exact add_le_add (hCx ⟨idx_k, rfl⟩) (hCy ⟨idx_k, rfl⟩)
        _ ≤ max Cx 0 + max Cy 0 := add_le_add (le_max_left _ _) (le_max_left _ _)
    have hseg0 : delaySegment r (x - y) 0 = 0 := by
      have hmem : delaySegment r (x - y) 0 ∈ delayStableSubspace A 0 ⊓ U₀ := ⟨hdiff_S, hdiff_U⟩
      rwa [hcompl.inf_eq_bot, Submodule.mem_bot] at hmem
    rw [delaySegment_sub, sub_eq_zero] at hseg0
    ext idx
    by_cases hlt : idx < -(r : ℤ)
    · rw [hx_lt idx hlt, hy_lt idx hlt]
    · push Not at hlt
      exact eq_of_isNonhomDelaySol_of_delaySegment_eq hx hy hseg0 (by omega)
  have hex : ∀ {z : ℕ → X}, BddAbove (Set.range fun n : ℕ => ‖z n‖) →
      ∃ x : ℤ → X,
        IsNonhomDelaySol A z 0 x ∧
        (∀ idx : ℤ, idx < -(r : ℤ) → x idx = 0) ∧
        delaySegment r x 0 ∈ U₀ ∧
        BddAbove (Set.range fun k : ℕ => ‖x (-(r : ℤ) + (k : ℤ))‖) := by
    intro z hz
    obtain ⟨xtilde, hxt_sol, Cxt, hCxt⟩ := perron_exists hshad hz
    have hsplit : delaySegment r xtilde 0 ∈ delayStableSubspace A 0 ⊔ U₀ := by
      rw [hcompl.sup_eq_top]
      trivial
    rw [Submodule.mem_sup] at hsplit
    obtain ⟨φ₁, hφ₁, φ₂, hφ₂, hφ_eq⟩ := hsplit
    let y : ℤ → X := solveDelayFrom A 0 φ₁
    let x : ℤ → X := fun idx => if idx < -(r : ℤ) then 0 else xtilde idx - y idx
    have hx_seg : ∀ n : ℕ, delaySegment r x n = delaySegment r xtilde n - delaySegment r y n := by
      intro n
      ext θ
      have hθ := θ.2.1
      have hge : ¬ ((n : ℤ) + θ.1 < -(r : ℤ)) := by omega
      simp only [delaySegment_apply, Pi.sub_apply, x, hge, ↓reduceIte]
    refine ⟨x, ?_, ?_, ?_, ?_⟩
    · rw [isNonhomDelaySol_iff]
      intro n hn
      have hge : ¬ ((n : ℤ) + 1 < -(r : ℤ)) := by omega
      have hxt_eq : xtilde ((n : ℤ) + 1) =
          delayFunctional A n (delaySegment r xtilde n) + z n :=
        isNonhomDelaySol_iff.mp hxt_sol n hn
      have hy_eq : y ((n : ℤ) + 1) = delayFunctional A n (delaySegment r y n) :=
        isDelaySol_iff.mp (isDelaySol_solveDelayFrom A 0 φ₁) n hn
      simp only [x, hge, ↓reduceIte, hx_seg n, map_sub, hxt_eq, hy_eq]
      abel
    · intro idx hlt
      exact ite_eq_left hlt
    · rw [hx_seg 0, delaySegment_solveDelayFrom_self, ← hφ_eq]
      simpa using hφ₂
    · rw [mem_delayStableSubspace_iff] at hφ₁
      obtain ⟨Cy, hCy⟩ := hφ₁
      refine ⟨max Cxt 0 + max Cy 0, ?_⟩
      rintro _ ⟨k, rfl⟩
      dsimp only
      have hge : ¬ (-(r : ℤ) + (k : ℤ) < -(r : ℤ)) := by omega
      simp only [x, hge, ↓reduceIte]
      have hy_le : ‖y (-(r : ℤ) + (k : ℤ))‖ ≤ max Cy 0 := by
        by_cases hkr : (k : ℤ) ≤ (r : ℤ)
        · let θ : DelayIndex r := ⟨-(r : ℤ) + (k : ℤ), by omega, by omega⟩
          have hidx : -(r : ℤ) + (k : ℤ) = ((0 : ℕ) : ℤ) + θ.1 := by simp [θ]
          rw [hidx]
          calc ‖y (((0 : ℕ) : ℤ) + θ.1)‖
              ≤ ‖delayEvolOp A (0 + 0) 0 φ₁‖ := by
                rw [delayEvolOp_apply]
                exact norm_apply_le_norm_delaySegment r _ _ θ
            _ ≤ Cy := hCy ⟨0, rfl⟩
            _ ≤ max Cy 0 := le_max_left _ _
        · let j : ℕ := k - r
          have hidx : -(r : ℤ) + (k : ℤ) = ((0 + j : ℕ) : ℤ) + (zeroDelayIdx r).1 := by
            simp only [j, zeroDelayIdx_coe]
            omega
          rw [hidx]
          calc ‖y (((0 + j : ℕ) : ℤ) + (zeroDelayIdx r).1)‖
              ≤ ‖delayEvolOp A (0 + j) 0 φ₁‖ := by
                rw [delayEvolOp_apply]
                exact norm_apply_le_norm_delaySegment r _ _ (zeroDelayIdx r)
            _ ≤ Cy := hCy ⟨j, rfl⟩
            _ ≤ max Cy 0 := le_max_left _ _
      calc ‖xtilde (-(r : ℤ) + (k : ℤ)) - y (-(r : ℤ) + (k : ℤ))‖
          ≤ ‖xtilde (-(r : ℤ) + (k : ℤ))‖ + ‖y (-(r : ℤ) + (k : ℤ))‖ := norm_sub_le _ _
        _ ≤ Cxt + max Cy 0 := add_le_add (hCxt ⟨k, rfl⟩) hy_le
        _ ≤ max Cxt 0 + max Cy 0 := add_le_add (le_max_left Cxt 0) (le_refl (max Cy 0))
  refine ⟨fun hz => ?_, ?_⟩
  · obtain ⟨x, hx1, hx2, hx3, hx4⟩ := hex hz
    exact ⟨x, ⟨hx1, hx2, hx3, hx4⟩, fun y ⟨hy1, hy2, hy3, hy4⟩ =>
      huniq hy1 hy2 hy3 hy4 hx1 hx2 hx3 hx4⟩
  · let 𝒳₀ := BoundedContinuousFunction ℕ X
    have hsol_of_bcf : ∀ g : 𝒳₀, ∃ x : ℤ → X,
        IsNonhomDelaySol A g 0 x ∧
        (∀ idx : ℤ, idx < -(r : ℤ) → x idx = 0) ∧
        delaySegment r x 0 ∈ U₀ ∧
        BddAbove (Set.range fun k : ℕ => ‖x (-(r : ℤ) + (k : ℤ))‖) :=
      fun g => hex ⟨‖g‖, by rintro _ ⟨n, rfl⟩; exact g.norm_coe_le_norm n⟩
    choose solOf hsolOf using hsol_of_bcf
    let F_map : 𝒳₀ → 𝒳₀ := fun g =>
      BoundedContinuousFunction.ofNormedAddCommGroup
        (fun k : ℕ => solOf g (-(r : ℤ) + (k : ℤ)))
        continuous_of_discreteTopology
        (max (sSup (Set.range fun k : ℕ => ‖solOf g (-(r : ℤ) + (k : ℤ))‖)) 0)
        (fun k => le_max_of_le_left (le_csSup (hsolOf g).2.2.2 ⟨k, rfl⟩))
    have hF_apply : ∀ (g : 𝒳₀) (k : ℕ), F_map g k = solOf g (-(r : ℤ) + (k : ℤ)) :=
      fun g k => rfl
    have hsol_add : ∀ g₁ g₂ : 𝒳₀, solOf (g₁ + g₂) = solOf g₁ + solOf g₂ := by
      intro g₁ g₂
      refine huniq (hsolOf (g₁ + g₂)).1 (hsolOf (g₁ + g₂)).2.1
        (hsolOf (g₁ + g₂)).2.2.1 (hsolOf (g₁ + g₂)).2.2.2 ?_ ?_ ?_ ?_
      · rw [isNonhomDelaySol_iff]
        intro n hn
        simp only [Pi.add_apply, delaySegment_add, map_add,
          isNonhomDelaySol_iff.mp (hsolOf g₁).1 n hn,
          isNonhomDelaySol_iff.mp (hsolOf g₂).1 n hn]
        have hg : (g₁ + g₂) n = g₁ n + g₂ n := congr_fun (FunLike.coe_add g₁ g₂) n
        rw [hg]
        abel
      · intro idx hlt
        simp [(hsolOf g₁).2.1 idx hlt, (hsolOf g₂).2.1 idx hlt]
      · rw [delaySegment_add]
        exact U₀.add_mem (hsolOf g₁).2.2.1 (hsolOf g₂).2.2.1
      · obtain ⟨C₁, hC₁⟩ := (hsolOf g₁).2.2.2
        obtain ⟨C₂, hC₂⟩ := (hsolOf g₂).2.2.2
        refine ⟨C₁ + C₂, ?_⟩
        rintro _ ⟨k, rfl⟩
        exact (norm_add_le _ _).trans (add_le_add (hC₁ ⟨k, rfl⟩) (hC₂ ⟨k, rfl⟩))
    have hsol_smul : ∀ (c : 𝕜) (g : 𝒳₀), solOf (c • g) = c • solOf g := by
      intro c g
      refine huniq (hsolOf (c • g)).1 (hsolOf (c • g)).2.1
        (hsolOf (c • g)).2.2.1 (hsolOf (c • g)).2.2.2 ?_ ?_ ?_ ?_
      · rw [isNonhomDelaySol_iff]
        intro n hn
        simp only [Pi.smul_apply, delaySegment_smul, map_smul,
          isNonhomDelaySol_iff.mp (hsolOf g).1 n hn]
        have hg : (c • g) n = c • g n := congr_fun (FunLike.coe_smul c g) n
        rw [hg, smul_add]
      · intro idx hlt
        simp [(hsolOf g).2.1 idx hlt]
      · rw [delaySegment_smul]
        exact U₀.smul_mem c (hsolOf g).2.2.1
      · obtain ⟨C₁, hC₁⟩ := (hsolOf g).2.2.2
        refine ⟨‖c‖ * C₁, ?_⟩
        rintro _ ⟨k, rfl⟩
        dsimp only
        rw [Pi.smul_apply, norm_smul]
        exact mul_le_mul_of_nonneg_left (hC₁ ⟨k, rfl⟩) (norm_nonneg c)
    let F_lin : 𝒳₀ →ₗ[𝕜] 𝒳₀ :=
      { toFun := F_map
        map_add' := fun g₁ g₂ => by ext k; simp [hF_apply, hsol_add]
        map_smul' := fun c g => by ext k; simp [hF_apply, hsol_smul] }
    have hU₀_closed : IsClosed (U₀ : Set (DelayPhaseSpace X r)) :=
      Submodule.isClosed_of_finiteDimensional U₀
    let F_clm : 𝒳₀ →L[𝕜] 𝒳₀ :=
      ContinuousLinearMap.ofSeqClosedGraph (g := F_lin) fun u g h hu hh => by
      let x : ℤ → X := fun idx =>
        if idx < -(r : ℤ) then 0 else h (idx + (r : ℤ)).toNat
      have hx_lim : ∀ idx : ℤ, -(r : ℤ) ≤ idx →
          Tendsto (fun k => solOf (u k) idx) atTop (𝓝 (x idx)) := by
        intro idx hidx
        have hnotlt : ¬ idx < -(r : ℤ) := not_lt.mpr hidx
        have hidx_eq : idx = -(r : ℤ) + ((idx + (r : ℤ)).toNat : ℤ) := by omega
        have heval : (fun k => solOf (u k) idx) =
            fun k => BoundedContinuousFunction.evalCLM 𝕜 (idx + (r : ℤ)).toNat (F_lin (u k)) := by
          ext k
          simp only [BoundedContinuousFunction.evalCLM_apply, F_lin, LinearMap.coe_mk,
            AddHom.coe_mk, hF_apply]
          rw [← hidx_eq]
        rw [heval]
        simpa [x, hnotlt, Function.comp_def, BoundedContinuousFunction.evalCLM_apply] using
          ((BoundedContinuousFunction.evalCLM 𝕜 (idx + (r : ℤ)).toNat).continuous.tendsto h).comp hh
      have hz_lim : ∀ n : ℕ, Tendsto (fun k => u k n) atTop (𝓝 (g n)) := fun n =>
        ((BoundedContinuousFunction.evalCLM 𝕜 n).continuous.tendsto g).comp hu
      have hx_sol : IsNonhomDelaySol A g 0 x :=
        isNonhomDelaySol_of_tendsto (fun k => (hsolOf (u k)).1) hz_lim
          (fun idx hidx => hx_lim idx (by omega))
      have hx_U₀ : delaySegment r x 0 ∈ U₀ := by
        have hseg_lim : Tendsto (fun k => delaySegment r (solOf (u k)) 0) atTop
            (𝓝 (delaySegment r x 0)) := by
          rw [tendsto_pi_nhds]
          intro θ
          have hθ := θ.2.1
          simp only [delaySegment_apply]
          exact hx_lim ((0 : ℕ) + θ.1) (by omega)
        exact hU₀_closed.mem_of_tendsto hseg_lim
          (Eventually.of_forall fun k => (hsolOf (u k)).2.2.1)
      have hx_eq : x = solOf g :=
        huniq hx_sol (fun idx hlt => ite_eq_left hlt) hx_U₀
          ⟨‖h‖, by
            rintro _ ⟨k, rfl⟩
            dsimp only
            have hnotlt : ¬ (-(r : ℤ) + (k : ℤ) < -(r : ℤ)) := by omega
            simp only [x, hnotlt, ↓reduceIte]
            exact h.norm_coe_le_norm _⟩
          (hsolOf g).1 (hsolOf g).2.1 (hsolOf g).2.2.1 (hsolOf g).2.2.2
      ext k
      have hnotlt : ¬ (-(r : ℤ) + (k : ℤ) < -(r : ℤ)) := by omega
      have hxk : x (-(r : ℤ) + (k : ℤ)) = h k := by
        simp [x, hnotlt]
      rw [← hxk, hx_eq]
      rfl
    refine ⟨‖F_clm‖ + 1, by positivity, ?_⟩
    intro z hz x hx1 hx2 hx3 hx4 idx hidx
    let Mz : ℝ := ⨆ n : ℕ, ‖z n‖
    have hMz_nonneg : 0 ≤ Mz :=
      (norm_nonneg (z 0)).trans (le_ciSup hz 0)
    let g : 𝒳₀ := BoundedContinuousFunction.ofNormedAddCommGroup z
      continuous_of_discreteTopology Mz (fun n => le_ciSup hz n)
    have hg_norm : ‖g‖ ≤ Mz :=
      BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ hMz_nonneg _
    have hx_eq : x = solOf g :=
      huniq hx1 hx2 hx3 hx4 (hsolOf g).1 (hsolOf g).2.1 (hsolOf g).2.2.1 (hsolOf g).2.2.2
    let k : ℕ := (idx + (r : ℤ)).toNat
    have hidx_eq : idx = -(r : ℤ) + (k : ℤ) := by simp only [k]; omega
    have hfk : F_clm g k = x idx := by
      simp only [F_clm, ContinuousLinearMap.coeFn_ofSeqClosedGraph]
      rw [hidx_eq, hx_eq]
      rfl
    calc ‖x idx‖ = ‖F_clm g k‖ := by rw [hfk]
      _ ≤ ‖F_clm g‖ := (F_clm g).norm_coe_le_norm k
      _ ≤ ‖F_clm‖ * ‖g‖ := ContinuousLinearMap.le_opNorm F_clm g
      _ ≤ (‖F_clm‖ + 1) * Mz := by
          nlinarith [norm_nonneg F_clm, norm_nonneg g]

/-- Propagated unstable subspace `𝒰(n) = T(n, 0) 𝒰` at time `n ∈ ℤ⁺₀`. -/
def delayUnstableSubspace {r : ℕ} (A : Fin (r + 1) → ℕ → (X →L[𝕜] X))
    (U₀ : Submodule 𝕜 (DelayPhaseSpace X r)) (n : ℕ) : Submodule 𝕜 (DelayPhaseSpace X r) :=
  Submodule.map (delayEvolOp A n 0).toLinearMap U₀

@[simp]
lemma delayUnstableSubspace_zero {r : ℕ} (A : Fin (r + 1) → ℕ → (X →L[𝕜] X))
    (U₀ : Submodule 𝕜 (DelayPhaseSpace X r)) :
    delayUnstableSubspace A U₀ 0 = U₀ := by
  simp [delayUnstableSubspace]

lemma mem_delayUnstableSubspace_iff {r : ℕ} {A : Fin (r + 1) → ℕ → (X →L[𝕜] X)}
    {U₀ : Submodule 𝕜 (DelayPhaseSpace X r)} {n : ℕ} {φ : DelayPhaseSpace X r} :
    φ ∈ delayUnstableSubspace A U₀ n ↔ ∃ φ₀ ∈ U₀, delayEvolOp A n 0 φ₀ = φ :=
  Iff.rfl

/-- Forward invariance of the stable subspace `𝒮(m)`. -/
theorem delayEvolOp_mapsTo_stableSubspace {r : ℕ} {A : Fin (r + 1) → ℕ → (X →L[𝕜] X)}
    {m n : ℕ} (hmn : m ≤ n) {φ : DelayPhaseSpace X r} (hφ : φ ∈ delayStableSubspace A m) :
    delayEvolOp A n m φ ∈ delayStableSubspace A n := by
  have hpre := delayEvolOp_preimage_stableSubspace (A := A) hmn
  change φ ∈ delayEvolOp A n m ⁻¹' (delayStableSubspace A n : Set (DelayPhaseSpace X r))
  rwa [hpre]

/-- Forward invariance `T(n, m) 𝒰(m) = 𝒰(n)` for `m ≤ n`. -/
theorem delayEvolOp_map_unstableSubspace {r : ℕ} (A : Fin (r + 1) → ℕ → (X →L[𝕜] X))
    (U₀ : Submodule 𝕜 (DelayPhaseSpace X r)) {m n : ℕ} (hmn : m ≤ n) :
    Submodule.map (delayEvolOp A n m).toLinearMap (delayUnstableSubspace A U₀ m) =
      delayUnstableSubspace A U₀ n := by
  simp only [delayUnstableSubspace, ← Submodule.map_comp]
  have hcomp : (delayEvolOp A n m).toLinearMap.comp (delayEvolOp A m 0).toLinearMap =
      (delayEvolOp A n 0).toLinearMap :=
    LinearMap.ext fun φ => delayEvolOp_comp_apply A (Nat.zero_le m) hmn φ
  rw [hcomp]

/-- Bijectivity of `T(n, m)|_{𝒰(m)} : 𝒰(m) → 𝒰(n)` for `m ≤ n`. -/
theorem delayEvolOp_bijOn_unstableSubspace {r : ℕ} {A : Fin (r + 1) → ℕ → (X →L[𝕜] X)}
    {U₀ : Submodule 𝕜 (DelayPhaseSpace X r)}
    (hcompl : IsCompl (delayStableSubspace A 0) U₀) {m n : ℕ} (hmn : m ≤ n) :
    Set.BijOn (delayEvolOp A n m)
      (delayUnstableSubspace A U₀ m : Set (DelayPhaseSpace X r))
      (delayUnstableSubspace A U₀ n : Set (DelayPhaseSpace X r)) := by
  have hmap := delayEvolOp_map_unstableSubspace A U₀ hmn
  refine ⟨?_, ?_, ?_⟩
  · intro φ hφ
    change delayEvolOp A n m φ ∈ delayUnstableSubspace A U₀ n
    rw [← hmap]
    exact ⟨φ, hφ, rfl⟩
  · intro φ₁ hφ₁ φ₂ hφ₂ heq
    rw [← sub_eq_zero]
    have hsub_mem : φ₁ - φ₂ ∈ delayUnstableSubspace A U₀ m :=
      (delayUnstableSubspace A U₀ m).sub_mem hφ₁ hφ₂
    obtain ⟨φ₀, hφ₀U, hφ₀_eq⟩ := mem_delayUnstableSubspace_iff.mp hsub_mem
    have h0 : delayEvolOp A n 0 φ₀ = 0 := by
      rw [← delayEvolOp_comp_apply A (Nat.zero_le m) hmn φ₀, hφ₀_eq, map_sub, heq, sub_self]
    have hφ₀S : φ₀ ∈ delayStableSubspace A 0 := by
      rw [← SetLike.mem_coe, ← delayEvolOp_preimage_stableSubspace (A := A) (Nat.zero_le n)]
      simp [h0]
    have hbot : φ₀ ∈ delayStableSubspace A 0 ⊓ U₀ := ⟨hφ₀S, hφ₀U⟩
    rw [hcompl.inf_eq_bot, Submodule.mem_bot] at hbot
    rw [← hφ₀_eq, hbot, map_zero]
  · intro ψ hψ
    change ψ ∈ delayUnstableSubspace A U₀ n at hψ
    rw [← hmap] at hψ
    obtain ⟨φ, hφ, rfl⟩ := hψ
    exact ⟨φ, hφ, rfl⟩

/-- Direct-sum decomposition `ℬ_r = 𝒮(n) ⊕ 𝒰(n)` for every `n ∈ ℤ⁺₀`. -/
theorem isCompl_stable_unstable {r : ℕ} {A : Fin (r + 1) → ℕ → (X →L[𝕜] X)} {K : ℝ}
    (hA : HasUniformCoeffBound A K) (hshad : IsDelayShadowable A)
    {U₀ : Submodule 𝕜 (DelayPhaseSpace X r)}
    (hcompl : IsCompl (delayStableSubspace A 0) U₀) (n : ℕ) :
    IsCompl (delayStableSubspace A n) (delayUnstableSubspace A U₀ n) := by
  rw [isCompl_iff, disjoint_iff, codisjoint_iff]
  refine ⟨?_, ?_⟩
  · rw [eq_bot_iff]
    rintro φ ⟨hφS, hφU⟩
    obtain ⟨φ₀, hφ₀U, rfl⟩ := mem_delayUnstableSubspace_iff.mp hφU
    have hφ₀S : φ₀ ∈ delayStableSubspace A 0 := by
      rw [← SetLike.mem_coe, ← delayEvolOp_preimage_stableSubspace (A := A) (Nat.zero_le n)]
      exact hφS
    have hbot : φ₀ ∈ delayStableSubspace A 0 ⊓ U₀ := ⟨hφ₀S, hφ₀U⟩
    rw [hcompl.inf_eq_bot, Submodule.mem_bot] at hbot
    simp [hbot]
  · rw [eq_top_iff]
    intro φ _
    have hreg : φ ∈ LinearMap.range (delayEvolOp A n 0).toLinearMap ⊔ delayStableSubspace A n := by
      rw [algebraic_sum_stableSubspace hA hshad (Nat.zero_le n)]
      trivial
    rw [Submodule.mem_sup] at hreg
    obtain ⟨_, ⟨ψ, rfl⟩, s, hsS, rfl⟩ := hreg
    have hψ : ψ ∈ delayStableSubspace A 0 ⊔ U₀ := by
      rw [hcompl.sup_eq_top]
      trivial
    rw [Submodule.mem_sup] at hψ
    obtain ⟨s₀, hs₀, u₀, hu₀, rfl⟩ := hψ
    rw [map_add]
    have h1 : delayEvolOp A n 0 s₀ + s ∈ delayStableSubspace A n :=
      (delayStableSubspace A n).add_mem (delayEvolOp_mapsTo_stableSubspace (Nat.zero_le n) hs₀) hsS
    have h2 : delayEvolOp A n 0 u₀ ∈ delayUnstableSubspace A U₀ n := ⟨u₀, hu₀, rfl⟩
    simp only [ContinuousLinearMap.coe_coe]
    have heq : delayEvolOp A n 0 s₀ + delayEvolOp A n 0 u₀ + s =
        (delayEvolOp A n 0 s₀ + s) + delayEvolOp A n 0 u₀ := by abel
    rw [heq]
    exact Submodule.add_mem_sup h1 h2

private lemma isClosed_delayStableSubspace [CompleteSpace X] {r : ℕ}
    {A : Fin (r + 1) → ℕ → (X →L[𝕜] X)} {K : ℝ}
    (hA : HasUniformCoeffBound A K) (hshad : IsDelayShadowable A)
    {U₀ : Submodule 𝕜 (DelayPhaseSpace X r)}
    (hcompl : IsCompl (delayStableSubspace A 0) U₀) (hU₀_fd : FiniteDimensional 𝕜 U₀)
    (n : ℕ) :
    IsClosed (delayStableSubspace A n : Set (DelayPhaseSpace X r)) := by
  have hsub := isSubcomplete_stableSubspace A n
  rw [isSubcompleteSubspace_iff] at hsub
  obtain ⟨Z, _, _, hZ_comp, Φ, hΦ⟩ := hsub
  have : CompleteSpace Z := hZ_comp
  have hUn_fd : FiniteDimensional 𝕜 (delayUnstableSubspace A U₀ n) :=
    Module.Finite.map U₀ (delayEvolOp A n 0).toLinearMap
  have : CompleteSpace (delayUnstableSubspace A U₀ n) :=
    FiniteDimensional.completeSpace 𝕜 (delayUnstableSubspace A U₀ n)
  have hsplit := isCompl_stable_unstable hA hshad hcompl n
  let Θ : Z × delayUnstableSubspace A U₀ n →L[𝕜] DelayPhaseSpace X r :=
    Φ.coprod (delayUnstableSubspace A U₀ n).subtypeL
  have hΘ_surj : Function.Surjective Θ := by
    intro b
    have hb : b ∈ delayStableSubspace A n ⊔ delayUnstableSubspace A U₀ n := by
      rw [hsplit.sup_eq_top]
      trivial
    rw [Submodule.mem_sup] at hb
    obtain ⟨s, hs, u, hu, rfl⟩ := hb
    rw [← hΦ] at hs
    obtain ⟨z, hz⟩ := hs
    refine ⟨(z, ⟨u, hu⟩), ?_⟩
    dsimp [Θ]
    rw [ContinuousLinearMap.coprod_apply]
    change (Φ : Z →ₗ[𝕜] DelayPhaseSpace X r) z + u = s + u
    rw [hz]
  have hΘ_open : IsOpenMap Θ := ContinuousLinearMap.isOpenMap Θ hΘ_surj
  have hcomp_eq : (delayStableSubspace A n : Set (DelayPhaseSpace X r))ᶜ =
      Θ '' (Set.univ ×ˢ {u : delayUnstableSubspace A U₀ n | u ≠ 0}) := by
    ext b
    simp only [Set.mem_compl_iff, SetLike.mem_coe, Set.mem_image, Set.mem_prod,
      Set.mem_univ, Set.mem_ofPred_eq, true_and, Prod.exists]
    constructor
    · intro hb
      obtain ⟨⟨z, u⟩, hzu⟩ := hΘ_surj b
      refine ⟨z, u, ?_, hzu⟩
      intro hu0
      subst hu0
      have hbS : b ∈ delayStableSubspace A n := by
        rw [← hzu]
        simp only [Θ, ContinuousLinearMap.coprod_apply, map_zero, add_zero]
        rw [← hΦ]
        exact LinearMap.mem_range_self _ z
      exact hb hbS
    · rintro ⟨z, u, hu, rfl⟩ hbS
      have hΦz : Φ z ∈ delayStableSubspace A n := by
        rw [← hΦ]
        exact LinearMap.mem_range_self _ z
      have hsub : Θ (z, u) - Φ z = (u : DelayPhaseSpace X r) := by
        dsimp [Θ]
        rw [ContinuousLinearMap.coprod_apply, Submodule.coe_subtypeL]
        simp [add_sub_cancel_left]
      have huS : (u : DelayPhaseSpace X r) ∈ delayStableSubspace A n := by
        rw [← hsub]
        exact (delayStableSubspace A n).sub_mem hbS hΦz
      have hbot : (u : DelayPhaseSpace X r) ∈
          delayStableSubspace A n ⊓ delayUnstableSubspace A U₀ n := ⟨huS, u.2⟩
      rw [hsplit.inf_eq_bot, Submodule.mem_bot] at hbot
      exact hu (Subtype.ext hbot)
  rw [← isOpen_compl_iff, hcomp_eq]
  exact hΘ_open _ (isOpen_univ.prod isOpen_ne)

private lemma isTopCompl_stable_unstable [CompleteSpace X] {r : ℕ}
    {A : Fin (r + 1) → ℕ → (X →L[𝕜] X)} {K : ℝ}
    (hA : HasUniformCoeffBound A K) (hshad : IsDelayShadowable A)
    {U₀ : Submodule 𝕜 (DelayPhaseSpace X r)}
    (hcompl : IsCompl (delayStableSubspace A 0) U₀) (hU₀_fd : FiniteDimensional 𝕜 U₀)
    (n : ℕ) :
    Submodule.IsTopCompl (delayStableSubspace A n) (delayUnstableSubspace A U₀ n) := by
  have hUn_fd : FiniteDimensional 𝕜 (delayUnstableSubspace A U₀ n) :=
    Module.Finite.map U₀ (delayEvolOp A n 0).toLinearMap
  have hsplit := isCompl_stable_unstable hA hshad hcompl n
  have hquot_fd : FiniteDimensional 𝕜 (DelayPhaseSpace X r ⧸ delayStableSubspace A n) :=
    ((delayStableSubspace A n).quotientEquivOfIsCompl (delayUnstableSubspace A U₀ n)
      hsplit).symm.finiteDimensional
  exact Submodule.IsCompl.isTopCompl_of_finiteDimensional_quotient hsplit
    (isClosed_delayStableSubspace hA hshad hcompl hU₀_fd n)

/-- Bounded projection `P_n : ℬ_r →L[𝕜] ℬ_r` onto `𝒮(n)` along `𝒰(n)`. -/
noncomputable def delayDichotomyProj [CompleteSpace X] {r : ℕ}
    {A : Fin (r + 1) → ℕ → (X →L[𝕜] X)} {K : ℝ}
    (hA : HasUniformCoeffBound A K) (hshad : IsDelayShadowable A)
    {U₀ : Submodule 𝕜 (DelayPhaseSpace X r)}
    (hcompl : IsCompl (delayStableSubspace A 0) U₀) (hU₀_fd : FiniteDimensional 𝕜 U₀)
    (n : ℕ) : DelayPhaseSpace X r →L[𝕜] DelayPhaseSpace X r :=
  let htop := isTopCompl_stable_unstable hA hshad hcompl hU₀_fd n
  (delayStableSubspace A n).subtypeL.comp
    ((delayStableSubspace A n).projectionOntoL (delayUnstableSubspace A U₀ n) htop)

theorem delayDichotomyProj_mem_stable [CompleteSpace X] {r : ℕ}
    {A : Fin (r + 1) → ℕ → (X →L[𝕜] X)} {K : ℝ}
    (hA : HasUniformCoeffBound A K) (hshad : IsDelayShadowable A)
    {U₀ : Submodule 𝕜 (DelayPhaseSpace X r)}
    (hcompl : IsCompl (delayStableSubspace A 0) U₀) (hU₀_fd : FiniteDimensional 𝕜 U₀)
    (n : ℕ) (φ : DelayPhaseSpace X r) :
    delayDichotomyProj hA hshad hcompl hU₀_fd n φ ∈ delayStableSubspace A n :=
  ((delayStableSubspace A n).projectionOntoL (delayUnstableSubspace A U₀ n)
    (isTopCompl_stable_unstable hA hshad hcompl hU₀_fd n) φ).2

theorem delayDichotomyProj_apply_of_mem_stable [CompleteSpace X] {r : ℕ}
    {A : Fin (r + 1) → ℕ → (X →L[𝕜] X)} {K : ℝ}
    (hA : HasUniformCoeffBound A K) (hshad : IsDelayShadowable A)
    {U₀ : Submodule 𝕜 (DelayPhaseSpace X r)}
    (hcompl : IsCompl (delayStableSubspace A 0) U₀) (hU₀_fd : FiniteDimensional 𝕜 U₀)
    {n : ℕ} {φ : DelayPhaseSpace X r} (hφ : φ ∈ delayStableSubspace A n) :
    delayDichotomyProj hA hshad hcompl hU₀_fd n φ = φ :=
  congr_arg Subtype.val
    (Submodule.projectionOntoL_apply_left
      (isTopCompl_stable_unstable hA hshad hcompl hU₀_fd n) ⟨φ, hφ⟩)

theorem delayDichotomyProj_apply_of_mem_unstable [CompleteSpace X] {r : ℕ}
    {A : Fin (r + 1) → ℕ → (X →L[𝕜] X)} {K : ℝ}
    (hA : HasUniformCoeffBound A K) (hshad : IsDelayShadowable A)
    {U₀ : Submodule 𝕜 (DelayPhaseSpace X r)}
    (hcompl : IsCompl (delayStableSubspace A 0) U₀) (hU₀_fd : FiniteDimensional 𝕜 U₀)
    {n : ℕ} {φ : DelayPhaseSpace X r} (hφ : φ ∈ delayUnstableSubspace A U₀ n) :
    delayDichotomyProj hA hshad hcompl hU₀_fd n φ = 0 :=
  congr_arg Subtype.val
    (Submodule.projectionOntoL_apply_right
      (isTopCompl_stable_unstable hA hshad hcompl hU₀_fd n) ⟨φ, hφ⟩)

theorem sub_delayDichotomyProj_mem_unstable [CompleteSpace X] {r : ℕ}
    {A : Fin (r + 1) → ℕ → (X →L[𝕜] X)} {K : ℝ}
    (hA : HasUniformCoeffBound A K) (hshad : IsDelayShadowable A)
    {U₀ : Submodule 𝕜 (DelayPhaseSpace X r)}
    (hcompl : IsCompl (delayStableSubspace A 0) U₀) (hU₀_fd : FiniteDimensional 𝕜 U₀)
    (n : ℕ) (φ : DelayPhaseSpace X r) :
    (1 - delayDichotomyProj hA hshad hcompl hU₀_fd n) φ ∈
      delayUnstableSubspace A U₀ n := by
  have htop := isTopCompl_stable_unstable hA hshad hcompl hU₀_fd n
  let q := (delayStableSubspace A n).projectionOntoL (delayUnstableSubspace A U₀ n) htop
  rw [← Submodule.ker_projectionOntoL htop, LinearMap.mem_ker]
  change q ((1 - delayDichotomyProj hA hshad hcompl hU₀_fd n) φ) = 0
  simp only [sub_apply, one_apply_eq_self, map_sub]
  have hq : q (delayDichotomyProj hA hshad hcompl hU₀_fd n φ) = q φ :=
    Submodule.projectionOntoL_apply_left htop (q φ)
  rw [hq, sub_self]

theorem delayDichotomyProj_mul_self [CompleteSpace X] {r : ℕ}
    {A : Fin (r + 1) → ℕ → (X →L[𝕜] X)} {K : ℝ}
    (hA : HasUniformCoeffBound A K) (hshad : IsDelayShadowable A)
    {U₀ : Submodule 𝕜 (DelayPhaseSpace X r)}
    (hcompl : IsCompl (delayStableSubspace A 0) U₀) (hU₀_fd : FiniteDimensional 𝕜 U₀)
    (n : ℕ) :
    delayDichotomyProj hA hshad hcompl hU₀_fd n *
      delayDichotomyProj hA hshad hcompl hU₀_fd n =
      delayDichotomyProj hA hshad hcompl hU₀_fd n := by
  ext1 φ
  exact delayDichotomyProj_apply_of_mem_stable hA hshad hcompl hU₀_fd
    (delayDichotomyProj_mem_stable hA hshad hcompl hU₀_fd n φ)

theorem mem_ker_delayDichotomyProj_iff [CompleteSpace X] {r : ℕ}
    {A : Fin (r + 1) → ℕ → (X →L[𝕜] X)} {K : ℝ}
    (hA : HasUniformCoeffBound A K) (hshad : IsDelayShadowable A)
    {U₀ : Submodule 𝕜 (DelayPhaseSpace X r)}
    (hcompl : IsCompl (delayStableSubspace A 0) U₀) (hU₀_fd : FiniteDimensional 𝕜 U₀)
    {n : ℕ} {φ : DelayPhaseSpace X r} :
    φ ∈ LinearMap.ker (delayDichotomyProj hA hshad hcompl hU₀_fd n).toLinearMap ↔
      φ ∈ delayUnstableSubspace A U₀ n := by
  have htop := isTopCompl_stable_unstable hA hshad hcompl hU₀_fd n
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  constructor
  · intro hφ
    rw [← Submodule.projectionOntoL_apply_eq_zero_iff htop]
    ext1
    exact hφ
  · exact delayDichotomyProj_apply_of_mem_unstable hA hshad hcompl hU₀_fd

theorem mem_range_delayDichotomyProj_iff [CompleteSpace X] {r : ℕ}
    {A : Fin (r + 1) → ℕ → (X →L[𝕜] X)} {K : ℝ}
    (hA : HasUniformCoeffBound A K) (hshad : IsDelayShadowable A)
    {U₀ : Submodule 𝕜 (DelayPhaseSpace X r)}
    (hcompl : IsCompl (delayStableSubspace A 0) U₀) (hU₀_fd : FiniteDimensional 𝕜 U₀)
    {n : ℕ} {φ : DelayPhaseSpace X r} :
    φ ∈ LinearMap.range (delayDichotomyProj hA hshad hcompl hU₀_fd n).toLinearMap ↔
      φ ∈ delayStableSubspace A n := by
  constructor
  · rintro ⟨ψ, rfl⟩
    exact delayDichotomyProj_mem_stable hA hshad hcompl hU₀_fd n ψ
  · intro hφ
    exact ⟨φ, delayDichotomyProj_apply_of_mem_stable hA hshad hcompl hU₀_fd hφ⟩

theorem delayDichotomyProj_comp_delayEvolOp [CompleteSpace X] {r : ℕ}
    {A : Fin (r + 1) → ℕ → (X →L[𝕜] X)} {K : ℝ}
    (hA : HasUniformCoeffBound A K) (hshad : IsDelayShadowable A)
    {U₀ : Submodule 𝕜 (DelayPhaseSpace X r)}
    (hcompl : IsCompl (delayStableSubspace A 0) U₀) (hU₀_fd : FiniteDimensional 𝕜 U₀)
    {n m : ℕ} (hmn : m ≤ n) :
    delayDichotomyProj hA hshad hcompl hU₀_fd n * delayEvolOp A n m =
      delayEvolOp A n m * delayDichotomyProj hA hshad hcompl hU₀_fd m := by
  ext1 φ
  let Pm := delayDichotomyProj hA hshad hcompl hU₀_fd m
  let Pn := delayDichotomyProj hA hshad hcompl hU₀_fd n
  have hS : delayEvolOp A n m (Pm φ) ∈ delayStableSubspace A n :=
    delayEvolOp_mapsTo_stableSubspace hmn
      (delayDichotomyProj_mem_stable hA hshad hcompl hU₀_fd m φ)
  have hU : delayEvolOp A n m ((1 - Pm) φ) ∈ delayUnstableSubspace A U₀ n := by
    rw [← delayEvolOp_map_unstableSubspace A U₀ hmn]
    exact ⟨(1 - Pm) φ, sub_delayDichotomyProj_mem_unstable hA hshad hcompl hU₀_fd m φ, rfl⟩
  have h1 : Pn (delayEvolOp A n m (Pm φ)) = delayEvolOp A n m (Pm φ) :=
    delayDichotomyProj_apply_of_mem_stable hA hshad hcompl hU₀_fd hS
  have h2 : Pn (delayEvolOp A n m ((1 - Pm) φ)) = 0 :=
    delayDichotomyProj_apply_of_mem_unstable hA hshad hcompl hU₀_fd hU
  have hsplit : φ = Pm φ + (1 - Pm) φ := by
    simp only [sub_apply, one_apply_eq_self]
    abel
  change Pn (delayEvolOp A n m φ) = delayEvolOp A n m (Pm φ)
  conv_lhs => rw [hsplit, map_add, map_add, h1, h2, add_zero]

/-- Backward evolution operator along `𝒰`: for `n ≤ m`, maps `φ ∈ ℬ_r` to the unique
`ψ ∈ 𝒰(n)` with `T(m, n) ψ = (1 - P_m) φ` (and `0` if `m < n`). -/
noncomputable def unstableEvolInv [CompleteSpace X] {r : ℕ}
    {A : Fin (r + 1) → ℕ → (X →L[𝕜] X)} {K : ℝ}
    (hA : HasUniformCoeffBound A K) (hshad : IsDelayShadowable A)
    {U₀ : Submodule 𝕜 (DelayPhaseSpace X r)}
    (hcompl : IsCompl (delayStableSubspace A 0) U₀) (hU₀_fd : FiniteDimensional 𝕜 U₀)
    (n m : ℕ) : DelayPhaseSpace X r →L[𝕜] DelayPhaseSpace X r :=
  if hnm : n ≤ m then
    have hUn_fd : FiniteDimensional 𝕜 (delayUnstableSubspace A U₀ n) :=
      Module.Finite.map U₀ (delayEvolOp A n 0).toLinearMap
    have hUm_fd : FiniteDimensional 𝕜 (delayUnstableSubspace A U₀ m) :=
      Module.Finite.map U₀ (delayEvolOp A m 0).toLinearMap
    have hbij := delayEvolOp_bijOn_unstableSubspace hcompl hnm
    let lin : delayUnstableSubspace A U₀ n →ₗ[𝕜] delayUnstableSubspace A U₀ m :=
      (delayEvolOp A m n).toLinearMap.restrict hbij.mapsTo
    have hlin_bij : Function.Bijective lin :=
      ⟨fun a b hab => Subtype.ext (hbij.injOn a.2 b.2 (congr_arg Subtype.val hab)),
       fun ⟨y, hy⟩ => by
         obtain ⟨x, hx, hxy⟩ := hbij.surjOn hy
         exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩
    let cle : delayUnstableSubspace A U₀ n ≃L[𝕜] delayUnstableSubspace A U₀ m :=
      (LinearEquiv.ofBijective lin hlin_bij).toContinuousLinearEquiv
    let Pm := delayDichotomyProj hA hshad hcompl hU₀_fd m
    let projU : DelayPhaseSpace X r →L[𝕜] delayUnstableSubspace A U₀ m :=
      (1 - Pm).codRestrict (delayUnstableSubspace A U₀ m)
        (sub_delayDichotomyProj_mem_unstable hA hshad hcompl hU₀_fd m)
    ((delayUnstableSubspace A U₀ n).subtypeL.comp cle.symm.toContinuousLinearMap).comp projU
  else
    0

theorem unstableEvolInv_mem_unstable [CompleteSpace X] {r : ℕ}
    {A : Fin (r + 1) → ℕ → (X →L[𝕜] X)} {K : ℝ}
    (hA : HasUniformCoeffBound A K) (hshad : IsDelayShadowable A)
    {U₀ : Submodule 𝕜 (DelayPhaseSpace X r)}
    (hcompl : IsCompl (delayStableSubspace A 0) U₀) (hU₀_fd : FiniteDimensional 𝕜 U₀)
    {n m : ℕ} (hnm : n ≤ m) (φ : DelayPhaseSpace X r) :
    unstableEvolInv hA hshad hcompl hU₀_fd n m φ ∈ delayUnstableSubspace A U₀ n := by
  unfold unstableEvolInv
  rw [dite_eq_left hnm]
  exact Submodule.coe_mem _

theorem delayEvolOp_unstableEvolInv [CompleteSpace X] {r : ℕ}
    {A : Fin (r + 1) → ℕ → (X →L[𝕜] X)} {K : ℝ}
    (hA : HasUniformCoeffBound A K) (hshad : IsDelayShadowable A)
    {U₀ : Submodule 𝕜 (DelayPhaseSpace X r)}
    (hcompl : IsCompl (delayStableSubspace A 0) U₀) (hU₀_fd : FiniteDimensional 𝕜 U₀)
    {n m : ℕ} (hnm : n ≤ m) (φ : DelayPhaseSpace X r) :
    delayEvolOp A m n (unstableEvolInv hA hshad hcompl hU₀_fd n m φ) =
      (1 - delayDichotomyProj hA hshad hcompl hU₀_fd m) φ := by
  unfold unstableEvolInv
  rw [dite_eq_left hnm]
  have hUn_fd : FiniteDimensional 𝕜 (delayUnstableSubspace A U₀ n) :=
    Module.Finite.map U₀ (delayEvolOp A n 0).toLinearMap
  have hUm_fd : FiniteDimensional 𝕜 (delayUnstableSubspace A U₀ m) :=
    Module.Finite.map U₀ (delayEvolOp A m 0).toLinearMap
  dsimp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
    ContinuousLinearEquiv.coe_coe]
  have hbij := delayEvolOp_bijOn_unstableSubspace (A := A) hcompl hnm
  have happ := ContinuousLinearEquiv.apply_symm_apply
    ((LinearEquiv.ofBijective
      ((delayEvolOp A m n).toLinearMap.restrict hbij.mapsTo)
      ⟨fun a b hab => Subtype.ext (hbij.injOn a.2 b.2 (congr_arg Subtype.val hab)),
       fun ⟨y, hy⟩ => by
         obtain ⟨x, hx, hxy⟩ := hbij.surjOn hy
         exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩).toContinuousLinearEquiv)
    ((1 - delayDichotomyProj hA hshad hcompl hU₀_fd m).codRestrict
      (delayUnstableSubspace A U₀ m)
      (sub_delayDichotomyProj_mem_unstable hA hshad hcompl hU₀_fd m) φ)
  exact congr_arg Subtype.val happ

theorem unstableEvolInv_delayEvolOp [CompleteSpace X] {r : ℕ}
    {A : Fin (r + 1) → ℕ → (X →L[𝕜] X)} {K : ℝ}
    (hA : HasUniformCoeffBound A K) (hshad : IsDelayShadowable A)
    {U₀ : Submodule 𝕜 (DelayPhaseSpace X r)}
    (hcompl : IsCompl (delayStableSubspace A 0) U₀) (hU₀_fd : FiniteDimensional 𝕜 U₀)
    {n m : ℕ} (hnm : n ≤ m) {φ : DelayPhaseSpace X r}
    (hφ : φ ∈ delayUnstableSubspace A U₀ n) :
    unstableEvolInv hA hshad hcompl hU₀_fd n m (delayEvolOp A m n φ) = φ := by
  have hbij := delayEvolOp_bijOn_unstableSubspace (A := A) hcompl hnm
  have hmem_m : delayEvolOp A m n φ ∈ delayUnstableSubspace A U₀ m := hbij.mapsTo hφ
  have h1m : (1 - delayDichotomyProj hA hshad hcompl hU₀_fd m) (delayEvolOp A m n φ) =
      delayEvolOp A m n φ := by
    simp [delayDichotomyProj_apply_of_mem_unstable hA hshad hcompl hU₀_fd hmem_m]
  have heq : delayEvolOp A m n
      (unstableEvolInv hA hshad hcompl hU₀_fd n m (delayEvolOp A m n φ)) =
      delayEvolOp A m n φ := by
    rw [delayEvolOp_unstableEvolInv hA hshad hcompl hU₀_fd hnm, h1m]
  exact hbij.injOn
    (unstableEvolInv_mem_unstable hA hshad hcompl hU₀_fd hnm _) hφ heq

theorem unstableEvolInv_one_sub_proj [CompleteSpace X] {r : ℕ}
    {A : Fin (r + 1) → ℕ → (X →L[𝕜] X)} {K : ℝ}
    (hA : HasUniformCoeffBound A K) (hshad : IsDelayShadowable A)
    {U₀ : Submodule 𝕜 (DelayPhaseSpace X r)}
    (hcompl : IsCompl (delayStableSubspace A 0) U₀) (hU₀_fd : FiniteDimensional 𝕜 U₀)
    {n m : ℕ} (hnm : n ≤ m) (φ : DelayPhaseSpace X r) :
    unstableEvolInv hA hshad hcompl hU₀_fd n m
      ((1 - delayDichotomyProj hA hshad hcompl hU₀_fd m) φ) =
      unstableEvolInv hA hshad hcompl hU₀_fd n m φ := by
  have hbij := delayEvolOp_bijOn_unstableSubspace (A := A) hcompl hnm
  refine hbij.injOn
    (unstableEvolInv_mem_unstable hA hshad hcompl hU₀_fd hnm _)
    (unstableEvolInv_mem_unstable hA hshad hcompl hU₀_fd hnm _) ?_
  rw [delayEvolOp_unstableEvolInv hA hshad hcompl hU₀_fd hnm,
    delayEvolOp_unstableEvolInv hA hshad hcompl hU₀_fd hnm]
  have hidem :=
    DFunLike.congr_fun (delayDichotomyProj_mul_self hA hshad hcompl hU₀_fd m) φ
  simp only [mul_apply_eq_comp] at hidem
  simp only [sub_apply, one_apply_eq_self, map_sub, hidem]
  abel

theorem delayEvolOp_unstableEvolInv_of_mem [CompleteSpace X] {r : ℕ}
    {A : Fin (r + 1) → ℕ → (X →L[𝕜] X)} {K : ℝ}
    (hA : HasUniformCoeffBound A K) (hshad : IsDelayShadowable A)
    {U₀ : Submodule 𝕜 (DelayPhaseSpace X r)}
    (hcompl : IsCompl (delayStableSubspace A 0) U₀) (hU₀_fd : FiniteDimensional 𝕜 U₀)
    {n m : ℕ} (hnm : n ≤ m) {φ : DelayPhaseSpace X r}
    (hφ : φ ∈ delayUnstableSubspace A U₀ m) :
    delayEvolOp A m n (unstableEvolInv hA hshad hcompl hU₀_fd n m φ) = φ := by
  rw [delayEvolOp_unstableEvolInv hA hshad hcompl hU₀_fd hnm]
  simp [delayDichotomyProj_apply_of_mem_unstable hA hshad hcompl hU₀_fd hφ]

theorem unstableEvolInv_self_of_mem [CompleteSpace X] {r : ℕ}
    {A : Fin (r + 1) → ℕ → (X →L[𝕜] X)} {K : ℝ}
    (hA : HasUniformCoeffBound A K) (hshad : IsDelayShadowable A)
    {U₀ : Submodule 𝕜 (DelayPhaseSpace X r)}
    (hcompl : IsCompl (delayStableSubspace A 0) U₀) (hU₀_fd : FiniteDimensional 𝕜 U₀)
    {n : ℕ} {φ : DelayPhaseSpace X r} (hφ : φ ∈ delayUnstableSubspace A U₀ n) :
    unstableEvolInv hA hshad hcompl hU₀_fd n n φ = φ := by
  have h := delayEvolOp_unstableEvolInv_of_mem hA hshad hcompl hU₀_fd le_rfl hφ
  simpa using h

theorem unstableEvolInv_comp [CompleteSpace X] {r : ℕ}
    {A : Fin (r + 1) → ℕ → (X →L[𝕜] X)} {K : ℝ}
    (hA : HasUniformCoeffBound A K) (hshad : IsDelayShadowable A)
    {U₀ : Submodule 𝕜 (DelayPhaseSpace X r)}
    (hcompl : IsCompl (delayStableSubspace A 0) U₀) (hU₀_fd : FiniteDimensional 𝕜 U₀)
    {n k m : ℕ} (hnk : n ≤ k) (hkm : k ≤ m) (φ : DelayPhaseSpace X r) :
    unstableEvolInv hA hshad hcompl hU₀_fd n k
      (unstableEvolInv hA hshad hcompl hU₀_fd k m φ) =
      unstableEvolInv hA hshad hcompl hU₀_fd n m φ := by
  have hnm : n ≤ m := hnk.trans hkm
  have hbij := delayEvolOp_bijOn_unstableSubspace (A := A) hcompl hnm
  refine hbij.injOn
    (unstableEvolInv_mem_unstable hA hshad hcompl hU₀_fd hnk _)
    (unstableEvolInv_mem_unstable hA hshad hcompl hU₀_fd hnm _) ?_
  rw [← delayEvolOp_comp_apply A hnk hkm,
    delayEvolOp_unstableEvolInv_of_mem hA hshad hcompl hU₀_fd hnk
      (unstableEvolInv_mem_unstable hA hshad hcompl hU₀_fd hkm φ),
    delayEvolOp_unstableEvolInv hA hshad hcompl hU₀_fd hkm,
    delayEvolOp_unstableEvolInv hA hshad hcompl hU₀_fd hnm]

end DichotomyFromShadowing

end Papers.arxiv_2401_10767
