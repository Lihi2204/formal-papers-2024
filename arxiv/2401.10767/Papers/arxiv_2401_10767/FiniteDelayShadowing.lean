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
public import Papers.arxiv_2401_10767.FiniteDelayBounds
public import Papers.arxiv_2401_10767.SpectralDichotomy
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.Normed.Operator.Compact.Spectrum

/-!
# Shadowing Equivalence for Finite-Delay and Autonomous Linear Equations

Completes the shadowing characterization for nonautonomous linear difference equations with finite
delays (`Theorem \ref{mainresult1}`), together with the motivating autonomous Banach-space and
finite-dimensional matrix characterizations (`Theorem \ref{motivthm1}`, `Remark \ref{rem1}`, and
`Theorem \ref{motivthm2}`) of Backes, Dragičević, and Pituk (`arXiv:2401.10767`).

## Main declarations

* `Papers.«arxiv-2401.10767».isDelayShadowable_of_hasDelayExponentialDichotomy`: exponential
  dichotomy implies positive shadowing via a discrete Green's function (`Theorem \ref{mainresult1}`,
  `(ii) ⇒ (i)`).
* `Papers.«arxiv-2401.10767».theorem_mainresult1`: full equivalence between positive shadowing
  and exponential dichotomy for compact, uniformly bounded finite-delay equations.
* `Papers.«arxiv-2401.10767».IsAutoShadowable`,
  `Papers.«arxiv-2401.10767».IsAutoHyperbolic`: positive shadowing and unit-circle spectral
  hyperbolicity for autonomous linear difference equations `x(n + 1) = A x(n)`.
* `Papers.«arxiv-2401.10767».isAutoShadowable_of_isAutoHyperbolic`: hyperbolicity implies
  positive shadowing without compactness (`Remark \ref{rem1}`).
* `Papers.«arxiv-2401.10767».isAutoHyperbolic_of_isAutoShadowable`,
  `Papers.«arxiv-2401.10767».theorem_motivthm1`: autonomous shadowing equivalence for compact
  operators on complex Banach spaces (`Theorem \ref{motivthm1}`).
* `Papers.«arxiv-2401.10767».theorem_motivthm2`: matrix characteristic-root criterion on `ℂ^d`
  (`Theorem \ref{motivthm2}`).

## Source correspondence

* `main.tex` (Introduction and Section 2, lines 133–326):
  - Eq. `\eqref{ade}`: `IsAutoShadowable`.
  - Theorem `\ref{motivthm1}`, Remark `\ref{rem1}`: `isAutoShadowable_of_isAutoHyperbolic`,
    `isAutoHyperbolic_of_isAutoShadowable`, `theorem_motivthm1`.
  - Eq. `\eqref{ache}`, Theorem `\ref{motivthm2}`: `theorem_motivthm2`.
  - Theorem `\ref{mainresult1}`, Remark `\ref{rem3}`:
    `isDelayShadowable_of_hasDelayExponentialDichotomy`, `theorem_mainresult1`.
-/

public section

open Filter Set

namespace Papers.arxiv_2401_10767

section DelayShadowing

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private def delayGamma (r : ℕ) (v : X) : DelayPhaseSpace X r :=
  fun θ => if θ = zeroDelayIdx r then v else 0

private lemma delayGamma_zero (r : ℕ) (v : X) :
    delayGamma r v (zeroDelayIdx r) = v := by
  simp [delayGamma]

private lemma delayGamma_ne {r : ℕ} {v : X} {θ : DelayIndex r}
    (hθ : θ ≠ zeroDelayIdx r) : delayGamma r v θ = 0 := by
  simp [delayGamma, hθ]

private lemma norm_delayGamma (r : ℕ) (v : X) : ‖delayGamma r v‖ = ‖v‖ := by
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr fun θ => ?_
    by_cases hθ : θ = zeroDelayIdx r
    · simp [delayGamma, hθ]
    · simp [delayGamma, hθ, norm_nonneg]
  · calc ‖v‖ = ‖delayGamma r v (zeroDelayIdx r)‖ := by rw [delayGamma_zero]
      _ ≤ ‖delayGamma r v‖ := norm_le_pi_norm (delayGamma r v) (zeroDelayIdx r)

private lemma delaySegment_succ_eq_evol_add_gamma {r : ℕ}
    (A : Fin (r + 1) → ℕ → (X →L[𝕜] X)) (y : ℤ → X) (n : ℕ) :
    delaySegment r y (n + 1) =
      delayEvolOp A (n + 1) n (delaySegment r y n) +
        delayGamma r (y ((n : ℤ) + 1) - delayFunctional A n (delaySegment r y n)) := by
  ext θ
  simp only [Pi.add_apply, delaySegment_apply, delayEvolOp_apply]
  by_cases hθ : θ = zeroDelayIdx r
  · subst hθ
    have hidx : ((n + 1 : ℕ) : ℤ) + (zeroDelayIdx r).1 = (n : ℤ) + 1 := by
      simp [zeroDelayIdx_coe]
    rw [hidx, solveDelayFrom_succ A n n le_rfl (delaySegment r y n),
      delaySegment_solveDelayFrom_self, delayGamma_zero]
    abel
  · have hθ1 := θ.2.1
    have hθ2 := θ.2.2
    have hθ_ne : θ.1 ≠ 0 := fun h => hθ (Subtype.ext (by simpa [zeroDelayIdx_coe] using h))
    have hθ' : θ.1 + 1 ∈ Set.Icc (-(r : ℤ)) 0 := ⟨by omega, by omega⟩
    let θ' : DelayIndex r := ⟨θ.1 + 1, hθ'⟩
    have hidx : ((n + 1 : ℕ) : ℤ) + θ.1 = (n : ℤ) + θ'.1 := by
      push_cast
      dsimp only [θ']
      ring
    rw [hidx, solveDelayFrom_initial A n (delaySegment r y n) θ', delaySegment_apply,
      delayGamma_ne hθ, add_zero]

/-- If a nonautonomous finite-delay linear difference equation admits an exponential dichotomy on
`ℤ⁺₀`, then it is shadowable on `ℤ⁺₀`. -/
theorem isDelayShadowable_of_hasDelayExponentialDichotomy [CompleteSpace X] {r : ℕ}
    {A : Fin (r + 1) → ℕ → (X →L[𝕜] X)} (hED : HasDelayExponentialDichotomy A) :
    IsDelayShadowable A := by
  obtain ⟨P, Uinv, D, lam, hD, hlam, hPP, hPT, hBij, hUinv_spec, hEst_s, hEst_u⟩ :=
    hasDelayExponentialDichotomy_iff.mp hED
  have hQ_idem : ∀ m : ℕ, (1 - P m) * (1 - P m) = 1 - P m := fun m => by
    calc (1 - P m) * (1 - P m)
        = 1 - P m - P m + P m * P m := by noncomm_ring
      _ = 1 - P m := by rw [hPP m]; abel
  have hUinv_step : ∀ n m : ℕ, n + 1 ≤ m → ∀ φ : DelayPhaseSpace X r,
      delayEvolOp A (n + 1) n (Uinv n m φ) = Uinv (n + 1) m φ := by
    intro n m hnm φ
    have hmem_lhs : delayEvolOp A (n + 1) n (Uinv n m φ) ∈ LinearMap.ker (P (n + 1)).toLinearMap :=
      (hBij (n + 1) n (Nat.le_succ n)).mapsTo (hUinv_spec n m (by omega) φ).1
    have hmem_rhs : Uinv (n + 1) m φ ∈ LinearMap.ker (P (n + 1)).toLinearMap :=
      (hUinv_spec (n + 1) m hnm φ).1
    refine (hBij m (n + 1) hnm).injOn hmem_lhs hmem_rhs ?_
    rw [delayEvolOp_comp_apply A (Nat.le_succ n) hnm,
      (hUinv_spec n m (by omega) φ).2.1, (hUinv_spec (n + 1) m hnm φ).2.1]
  rw [isDelayShadowable_iff]
  intro ε hε
  set q : ℝ := Real.exp (-lam)
  have hq_pos : 0 < q := Real.exp_pos (-lam)
  have hq_lt : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hlam)
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq_lt
  have hq_pow : ∀ k : ℕ, Real.exp (-lam * (k : ℝ)) = q ^ k := fun k => by
    dsimp only [q]
    rw [mul_comm, Real.exp_nat_mul]
  set C_tot : ℝ := D / (1 - q) + D * q / (1 - q) + 1
  have hC_tot : 0 < C_tot := by positivity
  set δ : ℝ := ε / C_tot
  have hδ : 0 < δ := div_pos hε hC_tot
  refine ⟨δ, hδ, fun y hy => ?_⟩
  let g (n : ℕ) : DelayPhaseSpace X r :=
    delayGamma r (y ((n : ℤ) + 1) - delayFunctional A n (delaySegment r y n))
  have hg : ∀ n : ℕ, ‖g n‖ ≤ δ := fun n => by
    dsimp only [g]
    rw [norm_delayGamma]
    exact hy n
  have hsum_norm : ∀ n : ℕ,
      Summable fun j : ℕ => ‖(Uinv n (n + j + 1) * (1 - P (n + j + 1))) (g (n + j))‖ := by
    intro n
    refine Summable.of_nonneg_of_le (fun j => norm_nonneg _) (fun j => ?_)
      ((summable_geometric_of_lt_one hq_pos.le hq_lt).mul_left (D * q * δ))
    calc ‖(Uinv n (n + j + 1) * (1 - P (n + j + 1))) (g (n + j))‖
        ≤ ‖Uinv n (n + j + 1) * (1 - P (n + j + 1))‖ * ‖g (n + j)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (D * Real.exp (-lam * ((n + j + 1 - n : ℕ) : ℝ))) * δ :=
          mul_le_mul (hEst_u n (n + j + 1) (by omega)) (hg (n + j)) (norm_nonneg _)
            (by positivity)
      _ = (D * q * δ) * q ^ j := by
          rw [show n + j + 1 - n = j + 1 by omega, hq_pow (j + 1), pow_succ']
          ring
  have hsum_u : ∀ n : ℕ,
      Summable fun j : ℕ => (Uinv n (n + j + 1) * (1 - P (n + j + 1))) (g (n + j)) := fun n =>
    (hsum_norm n).of_norm
  let w_s (n : ℕ) : DelayPhaseSpace X r :=
    ∑ k ∈ Finset.range n, (delayEvolOp A n (k + 1) * P (k + 1)) (g k)
  let w_u (n : ℕ) : DelayPhaseSpace X r :=
    - ∑' j : ℕ, (Uinv n (n + j + 1) * (1 - P (n + j + 1))) (g (n + j))
  let w (n : ℕ) : DelayPhaseSpace X r := w_s n + w_u n
  have hw_s_bound : ∀ n : ℕ, ‖w_s n‖ ≤ (D / (1 - q)) * δ := fun n => by
    calc ‖w_s n‖
        ≤ ∑ k ∈ Finset.range n, ‖(delayEvolOp A n (k + 1) * P (k + 1)) (g k)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range n, (D * δ) * q ^ (n - 1 - k) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hkn : k + 1 ≤ n := Finset.mem_range.mp hk
          calc ‖(delayEvolOp A n (k + 1) * P (k + 1)) (g k)‖
              ≤ ‖delayEvolOp A n (k + 1) * P (k + 1)‖ * ‖g k‖ :=
                ContinuousLinearMap.le_opNorm _ _
            _ ≤ (D * Real.exp (-lam * ((n - (k + 1) : ℕ) : ℝ))) * δ :=
                mul_le_mul (hEst_s n (k + 1) hkn) (hg k) (norm_nonneg _) (by positivity)
            _ = (D * δ) * q ^ (n - 1 - k) := by
                rw [show n - (k + 1) = n - 1 - k by omega, hq_pow]
                ring
      _ = (D * δ) * ∑ k ∈ Finset.range n, q ^ (n - 1 - k) := by rw [Finset.mul_sum]
      _ = (D * δ) * ∑ j ∈ Finset.range n, q ^ j := by
          rw [Finset.sum_range_reflect (fun j => q ^ j) n]
      _ ≤ (D * δ) * (1 / (1 - q)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [geom_sum_eq hq_lt.ne]
          have hqn : 0 ≤ q ^ n := pow_nonneg hq_pos.le n
          rw [← neg_div_neg_eq, neg_sub, neg_sub]
          exact div_le_div_of_nonneg_right (sub_le_self 1 hqn) h1q_pos.le
      _ = (D / (1 - q)) * δ := by ring
  have hw_u_bound : ∀ n : ℕ, ‖w_u n‖ ≤ (D * q / (1 - q)) * δ := fun n => by
    calc ‖w_u n‖
        = ‖∑' j : ℕ, (Uinv n (n + j + 1) * (1 - P (n + j + 1))) (g (n + j))‖ := norm_neg _
      _ ≤ ∑' j : ℕ, ‖(Uinv n (n + j + 1) * (1 - P (n + j + 1))) (g (n + j))‖ :=
          norm_tsum_le_tsum_norm (hsum_norm n)
      _ ≤ ∑' j : ℕ, (D * q * δ) * q ^ j := by
          refine (hsum_norm n).tsum_le_tsum (fun j => ?_)
            ((summable_geometric_of_lt_one hq_pos.le hq_lt).mul_left (D * q * δ))
          calc ‖(Uinv n (n + j + 1) * (1 - P (n + j + 1))) (g (n + j))‖
              ≤ ‖Uinv n (n + j + 1) * (1 - P (n + j + 1))‖ * ‖g (n + j)‖ :=
                ContinuousLinearMap.le_opNorm _ _
            _ ≤ (D * Real.exp (-lam * ((n + j + 1 - n : ℕ) : ℝ))) * δ :=
                mul_le_mul (hEst_u n (n + j + 1) (by omega)) (hg (n + j)) (norm_nonneg _)
                  (by positivity)
            _ = (D * q * δ) * q ^ j := by
                rw [show n + j + 1 - n = j + 1 by omega, hq_pow (j + 1), pow_succ']
                ring
      _ = (D * q * δ) * (1 - q)⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one hq_pos.le hq_lt]
      _ = (D * q / (1 - q)) * δ := by ring
  have hw_bound : ∀ n : ℕ, ‖w n‖ ≤ ε := fun n => by
    calc ‖w n‖ ≤ ‖w_s n‖ + ‖w_u n‖ := norm_add_le _ _
      _ ≤ (D / (1 - q)) * δ + (D * q / (1 - q)) * δ :=
          add_le_add (hw_s_bound n) (hw_u_bound n)
      _ = (D / (1 - q) + D * q / (1 - q)) * δ := by ring
      _ ≤ C_tot * δ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hδ.le
      _ = ε := mul_div_cancel₀ ε hC_tot.ne'
  have hw_s_rec : ∀ n : ℕ,
      w_s (n + 1) = delayEvolOp A (n + 1) n (w_s n) + P (n + 1) (g n) := fun n => by
    dsimp only [w_s]
    rw [Finset.sum_range_succ, delayEvolOp_self, mul_apply_eq_comp,
      ContinuousLinearMap.id_apply, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkn : k + 1 ≤ n := Finset.mem_range.mp hk
    simp only [mul_apply_eq_comp]
    exact (delayEvolOp_comp_apply A hkn (Nat.le_succ n) (P (k + 1) (g k))).symm
  have hw_u_rec : ∀ n : ℕ,
      w_u (n + 1) = delayEvolOp A (n + 1) n (w_u n) + (1 - P (n + 1)) (g n) := fun n => by
    have hT_wu : delayEvolOp A (n + 1) n (w_u n) =
        - ∑' j : ℕ, delayEvolOp A (n + 1) n
          ((Uinv n (n + j + 1) * (1 - P (n + j + 1))) (g (n + j))) := by
      dsimp only [w_u]
      rw [map_neg, (delayEvolOp A (n + 1) n).map_tsum (hsum_u n)]
    have hsum_shifted : Summable fun j : ℕ =>
        delayEvolOp A (n + 1) n ((Uinv n (n + j + 1) * (1 - P (n + j + 1))) (g (n + j))) :=
      (hsum_u n).map _ (delayEvolOp A (n + 1) n).continuous
    rw [hT_wu, hsum_shifted.tsum_eq_zero_add]
    have hj0 : delayEvolOp A (n + 1) n ((Uinv n (n + 0 + 1) * (1 - P (n + 0 + 1))) (g (n + 0))) =
        (1 - P (n + 1)) (g n) := by
      simp only [add_zero, mul_apply_eq_comp]
      rw [(hUinv_spec n (n + 1) (Nat.le_succ n) ((1 - P (n + 1)) (g n))).2.1]
      exact DFunLike.congr_fun (hQ_idem (n + 1)) (g n)
    have htail :
        (∑' j : ℕ, delayEvolOp A (n + 1) n
          ((Uinv n (n + (j + 1) + 1) * (1 - P (n + (j + 1) + 1))) (g (n + (j + 1))))) =
        ∑' j : ℕ, (Uinv (n + 1) ((n + 1) + j + 1) * (1 - P ((n + 1) + j + 1)))
          (g ((n + 1) + j)) := by
      refine tsum_congr fun j => ?_
      simp only [mul_apply_eq_comp]
      have hid1 : n + (j + 1) + 1 = (n + 1) + j + 1 := by omega
      have hid2 : n + (j + 1) = (n + 1) + j := by omega
      rw [hid1, hid2]
      exact hUinv_step n ((n + 1) + j + 1) (by omega) _
    rw [hj0, htail]
    dsimp only [w_u]
    abel
  have hw_rec : ∀ n : ℕ, w (n + 1) = delayEvolOp A (n + 1) n (w n) + g n := fun n => by
    dsimp only [w]
    rw [hw_s_rec n, hw_u_rec n, map_add, sub_apply, one_apply_eq_self]
    abel
  let x : ℤ → X := solveDelayFrom A 0 (delaySegment r y 0 - w 0)
  have hx_sol : IsDelaySol A 0 x := isDelaySol_solveDelayFrom A 0 _
  refine ⟨x, hx_sol, fun n => ?_⟩
  have hdiff : ∀ n : ℕ, delaySegment r x n = delaySegment r y n - w n := by
    intro n
    induction n with
    | zero =>
      change delaySegment r (solveDelayFrom A 0 (delaySegment r y 0 - w 0)) 0 =
        delaySegment r y 0 - w 0
      rw [delaySegment_solveDelayFrom_self]
    | succ n ih =>
      have hx_n : delaySegment r x (n + 1) = delayEvolOp A (n + 1) n (delaySegment r x n) :=
        (delayEvolOp_apply_of_isDelaySol (Nat.le_succ n)
          (isDelaySol_iff.mpr fun k _ => (isDelaySol_iff.mp hx_sol) k (Nat.zero_le k))).symm
      rw [hx_n, ih, map_sub, delaySegment_succ_eq_evol_add_gamma A y n, hw_rec n]
      abel
  rw [hdiff n, sub_sub_cancel_left, norm_neg]
  exact hw_bound n

/-- Positive shadowing on `ℤ⁺₀` is equivalent to exponential dichotomy on `ℤ⁺₀` for
nonautonomous linear delay difference equations with compact, uniformly bounded coefficients. -/
theorem theorem_mainresult1 [CompleteSpace X] {r : ℕ}
    {A : Fin (r + 1) → ℕ → (X →L[𝕜] X)} {K : ℝ}
    (hcomp : ∀ (j : Fin (r + 1)) (n : ℕ), IsCompactOperator (A j n))
    (hA : HasUniformCoeffBound A K) :
    IsDelayShadowable A ↔ HasDelayExponentialDichotomy A :=
  ⟨hasDelayExponentialDichotomy_of_isDelayShadowable hcomp hA,
    isDelayShadowable_of_hasDelayExponentialDichotomy⟩

end DelayShadowing

section Autonomous

/-- Positive shadowing property on `ℤ⁺₀` for the autonomous equation `x(n + 1) = A x(n)`. -/
def IsAutoShadowable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (A : X →L[𝕜] X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ y : ℕ → X, (∀ n : ℕ, ‖y (n + 1) - A (y n)‖ ≤ δ) →
      ∃ x : ℕ → X, (∀ n : ℕ, x (n + 1) = A (x n)) ∧ ∀ n : ℕ, ‖x n - y n‖ ≤ ε

lemma isAutoShadowable_def {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (A : X →L[𝕜] X) :
    IsAutoShadowable A =
      (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ y : ℕ → X, (∀ n : ℕ, ‖y (n + 1) - A (y n)‖ ≤ δ) →
          ∃ x : ℕ → X, (∀ n : ℕ, x (n + 1) = A (x n)) ∧ ∀ n : ℕ, ‖x n - y n‖ ≤ ε) := by
  unfold IsAutoShadowable
  rfl

lemma isAutoShadowable_iff {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {A : X →L[𝕜] X} :
    IsAutoShadowable A ↔
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ y : ℕ → X, (∀ n : ℕ, ‖y (n + 1) - A (y n)‖ ≤ δ) →
          ∃ x : ℕ → X, (∀ n : ℕ, x (n + 1) = A (x n)) ∧ ∀ n : ℕ, ‖x n - y n‖ ≤ ε :=
  Iff.rfl

/-- Hyperbolicity for `A : X →L[ℂ] X`: its spectrum is disjoint from the unit circle `‖z‖ = 1`. -/
def IsAutoHyperbolic {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (A : X →L[ℂ] X) : Prop :=
  ∀ z : ℂ, ‖z‖ = 1 → z ∉ spectrum ℂ A

lemma isAutoHyperbolic_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (A : X →L[ℂ] X) :
    IsAutoHyperbolic A = (∀ z : ℂ, ‖z‖ = 1 → z ∉ spectrum ℂ A) := by
  unfold IsAutoHyperbolic
  rfl

lemma isAutoHyperbolic_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {A : X →L[ℂ] X} :
    IsAutoHyperbolic A ↔ ∀ z : ℂ, ‖z‖ = 1 → z ∉ spectrum ℂ A :=
  Iff.rfl

/-- Hyperbolic bounded linear operators on a complex Banach space are positively shadowable without
requiring compactness. -/
theorem isAutoShadowable_of_isAutoHyperbolic {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] (A : X →L[ℂ] X) (hHyp : IsAutoHyperbolic A) :
    IsAutoShadowable A := by
  rw [isAutoShadowable_iff]
  intro ε hε
  obtain ⟨δ, hδ, hshad⟩ :=
    exists_orbit_shadowing_of_disjoint_sphere A (isAutoHyperbolic_iff.mp hHyp) 1 zero_le_one ε hε
  refine ⟨δ, hδ, fun y hy => ?_⟩
  let g (n : ℕ) : X := y (n + 1) - A (y n)
  have hg_eq : ∀ n : ℕ, y (n + 1) = A (y n) + g n := fun n => (add_sub_cancel (A (y n)) _).symm
  have hg_norm : ∀ n : ℕ, ‖g n‖ ≤ 1 * δ := fun n => by simpa only [one_mul] using hy n
  obtain ⟨x₀, hx₀⟩ := hshad y g hg_eq hg_norm
  refine ⟨fun n => (A ^ n) x₀, fun n => ?_, hx₀⟩
  dsimp only
  rw [pow_succ', mul_apply_eq_comp]

private lemma eq_zero_of_norm_le_mul_exp {E : Type*} [NormedAddCommGroup E] {C lam : ℝ}
    (hlam : 0 < lam) {x : E} (hx : ∀ n : ℕ, ‖x‖ ≤ C * Real.exp (-lam * (n : ℝ))) :
    x = 0 := by
  by_contra hx0
  have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  by_cases hC : C ≤ 0
  · have h0 := hx 0
    simp only [Nat.cast_zero, mul_zero, Real.exp_zero, mul_one] at h0
    linarith
  · push Not at hC
    obtain ⟨n, hn⟩ := exists_nat_gt (Real.log (C / ‖x‖) / lam)
    have hlog : Real.log (C / ‖x‖) < lam * (n : ℝ) := by
      rw [mul_comm]
      exact (div_lt_iff₀ hlam).mp hn
    have hexp : Real.exp (-lam * (n : ℝ)) < Real.exp (-Real.log (C / ‖x‖)) :=
      Real.exp_lt_exp.mpr (by linarith)
    have hbound : C * Real.exp (-lam * (n : ℝ)) < ‖x‖ := by
      calc C * Real.exp (-lam * (n : ℝ))
          < C * Real.exp (-Real.log (C / ‖x‖)) := mul_lt_mul_of_pos_left hexp hC
        _ = C * (C / ‖x‖)⁻¹ := by rw [Real.exp_neg, Real.exp_log (div_pos hC hnorm)]
        _ = ‖x‖ := by field_simp
    exact hbound.not_ge (hx n)

/-- Compact positively shadowable operators on a complex Banach space are hyperbolic. -/
theorem isAutoHyperbolic_of_isAutoShadowable {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] (A : X →L[ℂ] X) (hcomp : IsCompactOperator A)
    (hshad : IsAutoShadowable A) :
    IsAutoHyperbolic A := by
  let A_seq : Fin 1 → ℕ → (X →L[ℂ] X) := fun _ _ => A
  have hidx0 : negDelayIdx (0 : Fin 1) = zeroDelayIdx 0 :=
    Subtype.ext (by simp [negDelayIdx_coe, zeroDelayIdx_coe])
  have hfunc : ∀ (n : ℕ) (φ : DelayPhaseSpace X 0),
      delayFunctional A_seq n φ = A (φ (zeroDelayIdx 0)) := fun n φ => by
    rw [delayFunctional_apply, Finset.sum_fin_eq_sum_range, Finset.sum_range_one]
    simp [A_seq, hidx0]
  have hshad_delay : IsDelayShadowable A_seq := by
    rw [isDelayShadowable_iff]
    intro ε hε
    obtain ⟨δ, hδ, hδ_aut⟩ := isAutoShadowable_iff.mp hshad ε hε
    refine ⟨δ, hδ, fun y hy => ?_⟩
    let y_nat (n : ℕ) : X := y (n : ℤ)
    have hy_nat : ∀ n : ℕ, ‖y_nat (n + 1) - A (y_nat n)‖ ≤ δ := fun n => by
      have h1 : y_nat (n + 1) = y ((n : ℤ) + 1) := by dsimp only [y_nat]; push_cast; rfl
      have h2 : A (y_nat n) = delayFunctional A_seq n (delaySegment 0 y n) := by
        rw [hfunc, delaySegment_zero_idx]
      rw [h1, h2]
      exact hy n
    obtain ⟨x_nat, hx_rec, hx_bound⟩ := hδ_aut y_nat hy_nat
    let x (k : ℤ) : X := if 0 ≤ k then x_nat k.toNat else 0
    have hx_nat_eq : ∀ n : ℕ, x (n : ℤ) = x_nat n := fun n => by
      simp [x, Nat.cast_nonneg]
    refine ⟨x, isDelaySol_iff.mpr fun n _ => ?_, fun n => ?_⟩
    · have h1 : x ((n : ℤ) + 1) = x_nat (n + 1) := by
        simpa [Nat.cast_add, Nat.cast_one] using hx_nat_eq (n + 1)
      rw [h1, hx_rec n, hfunc, delaySegment_zero_idx, hx_nat_eq n]
    · rw [← delaySegment_sub]
      refine norm_delaySegment_le hε.le fun θ => ?_
      have hθ0 : θ.1 = 0 := by have := θ.2.1; have := θ.2.2; omega
      simp only [Pi.sub_apply, hθ0, add_zero]
      rw [hx_nat_eq n]
      exact hx_bound n
  have hA_comp : ∀ (j : Fin 1) (n : ℕ), IsCompactOperator (A_seq j n) := fun _ _ => hcomp
  have hA_bdd : HasUniformCoeffBound A_seq (max 1 ‖A‖) :=
    hasUniformCoeffBound_iff.mpr ⟨le_max_left _ _, fun _ _ => le_max_right _ _⟩
  obtain ⟨P, Uinv, D, lam, hD, hlam, hPP, _, hBij, hUinv_spec, hEst_s, hEst_u⟩ :=
    hasDelayExponentialDichotomy_iff.mp
      (hasDelayExponentialDichotomy_of_isDelayShadowable hA_comp hA_bdd hshad_delay)
  rw [isAutoHyperbolic_iff]
  intro z hz_norm hz_spec
  have hz0 : z ≠ 0 := by
    intro hz
    rw [hz, norm_zero] at hz_norm
    norm_num at hz_norm
  have heig : Module.End.HasEigenvalue (A : Module.End ℂ X) z :=
    (hcomp.hasEigenvalue_iff_mem_spectrum hz0).mpr hz_spec
  obtain ⟨v, hv⟩ := heig.exists_hasEigenvector
  have hv_ne : v ≠ 0 := hv.2
  have hv_eq : A v = z • v := hv.apply_eq_smul
  let φ₀ : DelayPhaseSpace X 0 := fun _ => v
  have hevol_pow : ∀ n : ℕ, delayEvolOp A_seq n 0 φ₀ = (z ^ n) • φ₀ := fun n => by
    induction n with
    | zero => simp [delayEvolOp_self]
    | succ n ih =>
      rw [← delayEvolOp_comp_apply A_seq (Nat.zero_le n) (Nat.le_succ n) φ₀, ih, map_smul]
      have hstep : delayEvolOp A_seq (n + 1) n φ₀ = z • φ₀ := by
        ext θ
        have hθ0 : θ.1 = 0 := by have := θ.2.1; have := θ.2.2; omega
        simp only [delayEvolOp_apply, delaySegment_apply, Pi.smul_apply, hθ0, add_zero]
        have hidx : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by push_cast; ring
        rw [hidx, solveDelayFrom_succ A_seq n n le_rfl φ₀, delaySegment_solveDelayFrom_self,
          hfunc]
        exact hv_eq
      rw [hstep, smul_smul, pow_succ]
  let ψ₀ : DelayPhaseSpace X 0 := (1 - P 0) φ₀
  have hψ₀_ker : ψ₀ ∈ LinearMap.ker (P 0).toLinearMap := by
    change P 0 (φ₀ - P 0 φ₀) = 0
    rw [map_sub, ← mul_apply_eq_comp, hPP 0, sub_self]
  have hψ₀_zero : ψ₀ = 0 := by
    refine eq_zero_of_norm_le_mul_exp (C := D * ((1 + D) * ‖φ₀‖)) hlam fun n => ?_
    have hev_ψ_ker : delayEvolOp A_seq n 0 ψ₀ ∈ LinearMap.ker (P n).toLinearMap :=
      (hBij n 0 (Nat.zero_le n)).mapsTo hψ₀_ker
    have hPn_zero : P n (delayEvolOp A_seq n 0 ψ₀) = 0 := hev_ψ_ker
    have hU_eq : ψ₀ = (Uinv 0 n * (1 - P n)) (delayEvolOp A_seq n 0 ψ₀) := by
      simp only [mul_apply_eq_comp, sub_apply, one_apply_eq_self, hPn_zero, sub_zero]
      exact ((hUinv_spec 0 n (Nat.zero_le n) ψ₀).2.2 hψ₀_ker).symm
    have hexp_le_one : Real.exp (-lam * (n : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam.le)
        (Nat.cast_nonneg n))
    have hPφ_norm : ‖delayEvolOp A_seq n 0 (P 0 φ₀)‖ ≤ D * ‖φ₀‖ := by
      calc ‖delayEvolOp A_seq n 0 (P 0 φ₀)‖
          = ‖(delayEvolOp A_seq n 0 * P 0) φ₀‖ := rfl
        _ ≤ ‖delayEvolOp A_seq n 0 * P 0‖ * ‖φ₀‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (D * Real.exp (-lam * ((n - 0 : ℕ) : ℝ))) * ‖φ₀‖ :=
            mul_le_mul_of_nonneg_right (hEst_s n 0 (Nat.zero_le n)) (norm_nonneg _)
        _ ≤ (D * 1) * ‖φ₀‖ := by
            rw [Nat.sub_zero]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hexp_le_one hD.le) (norm_nonneg _)
        _ = D * ‖φ₀‖ := by rw [mul_one]
    have hzn : ‖z ^ n‖ = 1 := by rw [norm_pow, hz_norm, one_pow]
    have hev_ψ_norm : ‖delayEvolOp A_seq n 0 ψ₀‖ ≤ (1 + D) * ‖φ₀‖ := by
      have hsplit : ψ₀ = φ₀ - P 0 φ₀ := rfl
      rw [hsplit, map_sub, hevol_pow n]
      calc ‖(z ^ n) • φ₀ - delayEvolOp A_seq n 0 (P 0 φ₀)‖
          ≤ ‖(z ^ n) • φ₀‖ + ‖delayEvolOp A_seq n 0 (P 0 φ₀)‖ := norm_sub_le _ _
        _ ≤ 1 * ‖φ₀‖ + D * ‖φ₀‖ := by
            rw [norm_smul, hzn]
            exact add_le_add le_rfl hPφ_norm
        _ = (1 + D) * ‖φ₀‖ := by ring
    calc ‖ψ₀‖
        = ‖(Uinv 0 n * (1 - P n)) (delayEvolOp A_seq n 0 ψ₀)‖ := by rw [← hU_eq]
      _ ≤ ‖Uinv 0 n * (1 - P n)‖ * ‖delayEvolOp A_seq n 0 ψ₀‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (D * Real.exp (-lam * ((n - 0 : ℕ) : ℝ))) * ((1 + D) * ‖φ₀‖) :=
          mul_le_mul (hEst_u 0 n (Nat.zero_le n)) hev_ψ_norm (norm_nonneg _) (by positivity)
      _ = (D * ((1 + D) * ‖φ₀‖)) * Real.exp (-lam * (n : ℝ)) := by
          rw [Nat.sub_zero]
          ring
  have hP0_eq : P 0 φ₀ = φ₀ := by
    have hsub : φ₀ - P 0 φ₀ = 0 := hψ₀_zero
    exact (sub_eq_zero.mp hsub).symm
  have hφ₀_zero : φ₀ = 0 := by
    refine eq_zero_of_norm_le_mul_exp (C := D * ‖φ₀‖) hlam fun n => ?_
    have hzn : ‖z ^ n‖ = 1 := by rw [norm_pow, hz_norm, one_pow]
    calc ‖φ₀‖ = ‖(z ^ n) • φ₀‖ := by rw [norm_smul, hzn, one_mul]
      _ = ‖delayEvolOp A_seq n 0 φ₀‖ := by rw [hevol_pow n]
      _ = ‖(delayEvolOp A_seq n 0 * P 0) φ₀‖ := by
          rw [mul_apply_eq_comp, hP0_eq]
      _ ≤ ‖delayEvolOp A_seq n 0 * P 0‖ * ‖φ₀‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (D * Real.exp (-lam * ((n - 0 : ℕ) : ℝ))) * ‖φ₀‖ :=
          mul_le_mul_of_nonneg_right (hEst_s n 0 (Nat.zero_le n)) (norm_nonneg _)
      _ = (D * ‖φ₀‖) * Real.exp (-lam * (n : ℝ)) := by rw [Nat.sub_zero]; ring
  exact hv_ne (congrFun hφ₀_zero (zeroDelayIdx 0))

/-- A compact bounded linear operator on a complex Banach space is positively shadowable if and
only if its spectrum is disjoint from the unit circle. -/
theorem theorem_motivthm1 {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] (A : X →L[ℂ] X) (hcomp : IsCompactOperator A) :
    IsAutoShadowable A ↔ IsAutoHyperbolic A :=
  ⟨isAutoHyperbolic_of_isAutoShadowable A hcomp, isAutoShadowable_of_isAutoHyperbolic A⟩

/-- A complex square matrix defines a positively shadowable autonomous linear system on `ℂ^d` if
and only if its characteristic equation has no root on the unit circle. -/
theorem theorem_motivthm2 {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    IsAutoShadowable (Matrix.toEuclideanLin A).toContinuousLinearMap ↔
      ∀ z : ℂ, ‖z‖ = 1 → (z • (1 : Matrix (Fin d) (Fin d) ℂ) - A).det ≠ 0 := by
  let T : EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d) :=
    (Matrix.toEuclideanLin A).toContinuousLinearMap
  have hcomp : IsCompactOperator T :=
    ((isCompactOperator_id_iff_finiteDimensional (𝕜 := ℂ)
      (E := EuclideanSpace ℂ (Fin d))).mpr inferInstance).clm_comp T
  rw [theorem_motivthm1 T hcomp, isAutoHyperbolic_iff]
  refine forall₂_congr fun z hz1 => ?_
  have hz0 : z ≠ 0 := by
    intro hz
    rw [hz, norm_zero] at hz1
    norm_num at hz1
  rw [not_iff_not, ← hcomp.hasEigenvalue_iff_mem_spectrum hz0]
  constructor
  · intro heig
    obtain ⟨v, hv⟩ := heig.exists_hasEigenvector
    have hv_ne : v ≠ 0 := hv.2
    have hv_eq : T v = z • v := hv.apply_eq_smul
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨v.ofLp, fun h => hv_ne (WithLp.ofLp_injective 2 h), ?_⟩
    have hmul : A.mulVec v.ofLp = z • v.ofLp := by
      have hTv : (T v).ofLp = A.mulVec v.ofLp := by
        change ((Matrix.toEuclideanLin A) v).ofLp = A.mulVec v.ofLp
        rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
      rw [← hTv, hv_eq]
      rfl
    simp [Matrix.sub_mulVec, Matrix.smul_mulVec, hmul]
  · intro hdet
    obtain ⟨v_raw, hv_ne, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    let v : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 v_raw
    have hv_ne' : v ≠ 0 := fun h => hv_ne (congrArg WithLp.ofLp h)
    have hv_eq : T v = z • v := by
      apply WithLp.ofLp_injective 2
      have hTv : (T v).ofLp = A.mulVec v_raw := by
        change ((Matrix.toEuclideanLin A) v).ofLp = A.mulVec v_raw
        rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
      rw [hTv]
      have hsub : z • v_raw - A.mulVec v_raw = 0 := by
        simpa [Matrix.sub_mulVec, Matrix.smul_mulVec] using hv_mul
      exact (sub_eq_zero.mp hsub).symm
    exact Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_genEigenspace_one.mpr hv_eq, hv_ne'⟩

end Autonomous

end Papers.arxiv_2401_10767
