module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ignacio del Amo, George Datseris, Mark
   Holland, "Limitations of the Generalized Pareto Distribution-based estimators for the local
   dimension", arXiv:2411.14297 (v2), https://arxiv.org/abs/2411.14297v2. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_14297.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Measure.Dirac.Def

/-!
# Hénon–Heiles Hamiltonian Conservation and Correlation-Based Local Dimension

Formalizes Section 4.4 (`Hénon-Heiles system`) and Appendix A (`Correlation-based estimation for
the local dimension`) of Ignacio del Amo, George Datseris, and Mark Holland, *"Limitations of the
Generalized Pareto Distribution-based estimators for the local dimension"* (`arXiv:2411.14297v2`).

## Main declarations
- Section 4.4: `henonHeilesVecField`, `henonHeilesInitCond`, `henonHeilesEnergy`,
  `contDiff_henonHeilesVecField`, exact energy derivative `hasDerivAt_henonHeilesEnergy`, exact
  Hamiltonian conservation `henonHeilesEnergy_eq_const` / `henonHeilesEnergy_eq_const_Ici`, and
  initial energy `henonHeilesEnergy_initCond`.
- Appendix A: `correlationSum`, `orbitCorrelationSum`, `correlationSum_comp_equiv`,
  `correlationSum_nonneg`, `correlationSum_le_one`, `correlationSum_eq_empiricalMeasure`,
  `tendsto_log_correlationSum_div_log`, `hasLocalDimensionAt_of_tendsto_correlationSum`, and
  `tendsto_log_div_log_iff_hasLocalDimensionAt`.

## Source correspondence
- `MAIN.tex` Section 4.4 (`Hénon-Heiles system`, lines 492–519), Eq. `(17)`.
- `MAIN.tex` Appendix A (`Correlation-based estimation for the local dimension`, lines 545–558),
  Eqs. `(A1)`–`(A2)`.

## Formalization Notes
None in Section 4.4 or Appendix A.
-/

namespace Papers.arxiv_2411_14297

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff

public section

/-! ### Section 4.4: Hénon–Heiles system -/

section HenonHeiles

/-- The Hénon–Heiles Hamiltonian vector field on $\mathbb{R}^4$ with coordinates
$(x, p_x, y, p_y) = (z_0, z_1, z_2, z_3)$:
$\dot{x} = p_x$, $\dot{p}_x = -x - 2xy$, $\dot{y} = p_y$, $\dot{p}_y = -y - (x^2 - y^2)$. -/
@[expose]
def henonHeilesVecField (z : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![z 1, -z 0 - 2 * z 0 * z 2, z 3, -z 2 - (z 0 ^ 2 - z 2 ^ 2)]

/-- Definitional unfolding of `henonHeilesVecField`. -/
lemma henonHeilesVecField_def (z : EuclideanSpace ℝ (Fin 4)) :
    henonHeilesVecField z =
      WithLp.toLp 2 ![z 1, -z 0 - 2 * z 0 * z 2, z 3, -z 2 - (z 0 ^ 2 - z 2 ^ 2)] :=
  rfl

@[simp]
lemma henonHeilesVecField_apply_zero (z : EuclideanSpace ℝ (Fin 4)) :
    henonHeilesVecField z 0 = z 1 :=
  rfl

@[simp]
lemma henonHeilesVecField_apply_one (z : EuclideanSpace ℝ (Fin 4)) :
    henonHeilesVecField z 1 = -z 0 - 2 * z 0 * z 2 :=
  rfl

@[simp]
lemma henonHeilesVecField_apply_two (z : EuclideanSpace ℝ (Fin 4)) :
    henonHeilesVecField z 2 = z 3 :=
  rfl

@[simp]
lemma henonHeilesVecField_apply_three (z : EuclideanSpace ℝ (Fin 4)) :
    henonHeilesVecField z 3 = -z 2 - (z 0 ^ 2 - z 2 ^ 2) :=
  rfl

/-- Initial condition `(0.0, -0.25, 0.42, 0.0)` used for the Hénon–Heiles simulations. -/
@[expose]
noncomputable def henonHeilesInitCond : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![0, (-1 : ℝ) / 4, (21 : ℝ) / 50, 0]

/-- The Hénon–Heiles total energy (Hamiltonian)
$H(x, p_x, y, p_y) = \frac{1}{2}(p_x^2 + p_y^2) + \frac{1}{2}(x^2 + y^2) + x^2 y -
\frac{1}{3} y^3$. -/
@[expose]
noncomputable def henonHeilesEnergy (z : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  (z 1 ^ 2 + z 3 ^ 2) / 2 + (z 0 ^ 2 + z 2 ^ 2) / 2 + z 0 ^ 2 * z 2 - z 2 ^ 3 / 3

/-- Definitional unfolding of `henonHeilesEnergy`. -/
lemma henonHeilesEnergy_def (z : EuclideanSpace ℝ (Fin 4)) :
    henonHeilesEnergy z =
      (z 1 ^ 2 + z 3 ^ 2) / 2 + (z 0 ^ 2 + z 2 ^ 2) / 2 + z 0 ^ 2 * z 2 - z 2 ^ 3 / 3 :=
  rfl

/-- The Hénon–Heiles vector field is $C^\infty$ on $\mathbb{R}^4$. -/
theorem contDiff_henonHeilesVecField :
    ContDiff ℝ (⊤ : ℕ∞) henonHeilesVecField := by
  rw [contDiff_euclidean]
  intro i
  have hp : ∀ k : Fin 4, ContDiff ℝ (⊤ : ℕ∞) (fun z : EuclideanSpace ℝ (Fin 4) ↦ z k) :=
    fun k ↦ (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.of_le le_top
  fin_cases i
  · exact hp 1
  · exact (hp 0).neg.sub ((contDiff_const.mul (hp 0)).mul (hp 2))
  · exact hp 3
  · exact (hp 2).neg.sub (((hp 0).pow 2).sub ((hp 2).pow 2))

private lemma hasDerivWithinAt_henonHeilesEnergy {γ : ℝ → EuclideanSpace ℝ (Fin 4)}
    {S : Set ℝ} {t : ℝ} (hγ : HasDerivWithinAt γ (henonHeilesVecField (γ t)) S t) :
    HasDerivWithinAt (fun s ↦ henonHeilesEnergy (γ s)) 0 S t := by
  have hc : ∀ i : Fin 4,
      HasDerivWithinAt (fun s ↦ γ s i) (henonHeilesVecField (γ t) i) S t := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivWithinAt t hγ
  have h0sq := (hc 0).fun_pow 2
  have h1sq := (hc 1).fun_pow 2
  have h2sq := (hc 2).fun_pow 2
  have h3sq := (hc 3).fun_pow 2
  have h2cube := (hc 2).fun_pow 3
  have hcross := h0sq.fun_mul (hc 2)
  have heq : (fun s ↦ henonHeilesEnergy (γ s)) = fun s ↦
      (γ s 1 ^ 2 + γ s 3 ^ 2) / 2 + (γ s 0 ^ 2 + γ s 2 ^ 2) / 2 +
        γ s 0 ^ 2 * γ s 2 - γ s 2 ^ 3 / 3 :=
    rfl
  rw [heq]
  have hd := (((h1sq.add h3sq).div_const 2).add ((h0sq.add h2sq).div_const 2)).add hcross |>.sub
    (h2cube.div_const 3)
  refine hd.congr_deriv ?_
  simp only [henonHeilesVecField_apply_zero, henonHeilesVecField_apply_one,
    henonHeilesVecField_apply_two, henonHeilesVecField_apply_three, Nat.cast_ofNat]
  ring

/-- Exact vanishing of the time derivative of `henonHeilesEnergy` along any solution `γ`
satisfying `HasDerivAt γ (henonHeilesVecField (γ t)) t`. -/
theorem hasDerivAt_henonHeilesEnergy {γ : ℝ → EuclideanSpace ℝ (Fin 4)} {t : ℝ}
    (hγ : HasDerivAt γ (henonHeilesVecField (γ t)) t) :
    HasDerivAt (fun s ↦ henonHeilesEnergy (γ s)) 0 t := by
  rw [← hasDerivWithinAt_univ]
  exact hasDerivWithinAt_henonHeilesEnergy hγ.hasDerivWithinAt

/-- Exact conservation of the Hénon–Heiles Hamiltonian energy along any global solution `γ`. -/
theorem henonHeilesEnergy_eq_const {γ : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hγ : ∀ t : ℝ, HasDerivAt γ (henonHeilesVecField (γ t)) t) (t : ℝ) :
    henonHeilesEnergy (γ t) = henonHeilesEnergy (γ 0) :=
  is_const_of_deriv_eq_zero (fun s ↦ (hasDerivAt_henonHeilesEnergy (hγ s)).differentiableAt)
    (fun s ↦ (hasDerivAt_henonHeilesEnergy (hγ s)).deriv) t 0

/-- Exact forward conservation of the Hénon–Heiles Hamiltonian energy along any solution on
`[0, ∞)`. -/
theorem henonHeilesEnergy_eq_const_Ici {γ : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hγ : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt γ (henonHeilesVecField (γ t)) (Ici 0) t)
    {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    henonHeilesEnergy (γ t) = henonHeilesEnergy (γ 0) := by
  have hconst := (convex_Ici (0 : ℝ)).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
    (f := fun s ↦ henonHeilesEnergy (γ s))
    (fun s hs ↦ (hasDerivWithinAt_henonHeilesEnergy (hγ s hs)).differentiableWithinAt)
    (fun s hs ↦ by
      have hd := (hasDerivWithinAt_henonHeilesEnergy (hγ s hs)).hasFDerivWithinAt
      have hf := hd.fderivWithin (uniqueDiffOn_Ici 0 s hs)
      simpa only [ContinuousLinearMap.toSpanSingleton_zero] using hf)
    ht (le_rfl : (0 : ℝ) ∈ Ici 0)
  exact hconst

/-- Exact rational energy `47377 / 500000` (`0.094754`) at `henonHeilesInitCond`. -/
theorem henonHeilesEnergy_initCond :
    henonHeilesEnergy henonHeilesInitCond = 47377 / 500000 := by
  rw [henonHeilesEnergy_def]
  change ((((-1 : ℝ) / 4) ^ 2 + 0 ^ 2) / 2 + (0 ^ 2 + ((21 : ℝ) / 50) ^ 2) / 2 +
    0 ^ 2 * ((21 : ℝ) / 50) - ((21 : ℝ) / 50) ^ 3 / 3) = 47377 / 500000
  norm_num

/-- The simulation initial condition `henonHeilesInitCond` lies strictly below the Hénon–Heiles
escape threshold `1 / 6`. -/
theorem henonHeilesEnergy_initCond_lt_one_sixth :
    henonHeilesEnergy henonHeilesInitCond < 1 / 6 := by
  rw [henonHeilesEnergy_initCond]
  norm_num

end HenonHeiles

/-! ### Appendix A: Correlation-based estimation for the local dimension -/

section CorrelationSum

/-- Order-2 empirical correlation sum around a reference point $\zeta$ at scale $\epsilon$:
$S_C(\zeta, \epsilon) = \frac{1}{N} \sum_{i=0}^{N-1} \mathbf{1}_{\{d(x_i, \zeta) < \epsilon\}}$.
-/
@[expose]
noncomputable def correlationSum {X : Type*} [PseudoMetricSpace X] (pts : ℕ → X) (N : ℕ)
    (ζ : X) (ε : ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, if dist (pts i) ζ < ε then (1 : ℝ) else 0

/-- Definitional unfolding of `correlationSum`. -/
lemma correlationSum_def {X : Type*} [PseudoMetricSpace X] (pts : ℕ → X) (N : ℕ) (ζ : X)
    (ε : ℝ) :
    correlationSum pts N ζ ε =
      (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, if dist (pts i) ζ < ε then (1 : ℝ) else 0 :=
  rfl

/-- Empirical correlation sum along an orbit $x_i = T^i x_0$. -/
@[expose]
noncomputable def orbitCorrelationSum {X : Type*} [PseudoMetricSpace X] (T : X → X) (x₀ : X)
    (N : ℕ) (ζ : X) (ε : ℝ) : ℝ :=
  correlationSum (fun i ↦ (T^[i]) x₀) N ζ ε

/-- Definitional unfolding of `orbitCorrelationSum`. -/
lemma orbitCorrelationSum_def {X : Type*} [PseudoMetricSpace X] (T : X → X) (x₀ : X) (N : ℕ)
    (ζ : X) (ε : ℝ) :
    orbitCorrelationSum T x₀ N ζ ε = correlationSum (fun i ↦ (T^[i]) x₀) N ζ ε :=
  rfl

/-- Permutation invariance of `correlationSum`: shuffling the first `N` sample points by any
bijection `σ : Equiv.Perm (Fin N)` leaves `correlationSum` unchanged. -/
theorem correlationSum_comp_equiv {X : Type*} [PseudoMetricSpace X] (pts : ℕ → X) {N : ℕ}
    (σ : Equiv.Perm (Fin N)) (ζ : X) (ε : ℝ) :
    correlationSum (fun i ↦ if h : i < N then pts (σ ⟨i, h⟩) else pts i) N ζ ε =
      correlationSum pts N ζ ε := by
  rw [correlationSum_def, correlationSum_def]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
  have hleft :
      (∑ i : Fin N,
          if dist ((fun k ↦ if h : k < N then pts (σ ⟨k, h⟩) else pts k) i) ζ < ε
          then (1 : ℝ) else 0) =
        ∑ i : Fin N, if dist (pts (σ i)) ζ < ε then (1 : ℝ) else 0 :=
    Finset.sum_congr rfl fun i _ ↦ by simp [i.2]
  rw [hleft]
  exact Equiv.sum_comp σ fun i ↦ if dist (pts i) ζ < ε then (1 : ℝ) else 0

/-- The empirical correlation sum is always nonnegative. -/
theorem correlationSum_nonneg {X : Type*} [PseudoMetricSpace X] (pts : ℕ → X) (N : ℕ) (ζ : X)
    (ε : ℝ) : 0 ≤ correlationSum pts N ζ ε := by
  rw [correlationSum_def]
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) ?_
  refine Finset.sum_nonneg fun i _ ↦ ?_
  split_ifs <;> norm_num

/-- The empirical correlation sum never exceeds `1`. -/
theorem correlationSum_le_one {X : Type*} [PseudoMetricSpace X] (pts : ℕ → X) (N : ℕ) (ζ : X)
    (ε : ℝ) : correlationSum pts N ζ ε ≤ 1 := by
  rw [correlationSum_def]
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · have hsum : (∑ i ∈ Finset.range N, if dist (pts i) ζ < ε then (1 : ℝ) else 0) ≤ (N : ℝ) := by
      calc ∑ i ∈ Finset.range N, (if dist (pts i) ζ < ε then (1 : ℝ) else 0)
          ≤ ∑ _i ∈ Finset.range N, (1 : ℝ) :=
            Finset.sum_le_sum fun i _ ↦ by split_ifs <;> norm_num
        _ = (N : ℝ) := by simp
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    calc (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, (if dist (pts i) ζ < ε then (1 : ℝ) else 0)
        ≤ (N : ℝ)⁻¹ * (N : ℝ) := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hN_pos.le)
      _ = 1 := inv_mul_cancel₀ hN_pos.ne'

/-- Expression of `correlationSum` as the average of real Dirac ball measures over the sample
points. -/
theorem correlationSum_eq_empiricalMeasure {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (pts : ℕ → X) (N : ℕ) (ζ : X) (ε : ℝ) :
    correlationSum pts N ζ ε =
      (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, (Measure.dirac (pts i)).real (Metric.ball ζ ε) := by
  rw [correlationSum_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Measure.real, Measure.dirac_apply (pts i) (Metric.ball ζ ε)]
  by_cases h : dist (pts i) ζ < ε
  · simp [h]
  · simp [h]

/-- When empirical correlation sums converge to the ball mass `μ.real (Metric.ball ζ ε)` and `μ`
has local dimension `d` at `ζ`, the log-ratio of `S_C` converges to `d` in the iterated limit
`N → ∞` followed by `ε → 0⁺`. -/
theorem tendsto_log_correlationSum_div_log {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {μ : Measure X} {pts : ℕ → X} {ζ : X} {d : ℝ}
    (hconv : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      Tendsto (fun N ↦ correlationSum pts N ζ ε) atTop (𝓝 (μ.real (Metric.ball ζ ε))))
    (hdim : HasLocalDimensionAt μ ζ d) :
    (∀ᶠ ε in 𝓝[>] (0 : ℝ),
      Tendsto (fun N ↦ Real.log (correlationSum pts N ζ ε) / Real.log ε) atTop
        (𝓝 (Real.log (μ.real (Metric.ball ζ ε)) / Real.log ε))) ∧
      Tendsto (fun ε ↦ Real.log (μ.real (Metric.ball ζ ε)) / Real.log ε)
        (𝓝[>] (0 : ℝ)) (𝓝 d) := by
  refine ⟨?_, hdim.2⟩
  filter_upwards [hdim.1, hconv] with ε hε_pos hε_conv
  exact ((Real.continuousAt_log hε_pos.ne').tendsto.comp hε_conv).div_const (Real.log ε)

/-- Conversely, if the log-ratio of empirical correlation sums converges as `N → ∞` to `L ε` with
`L ε → d` as `ε → 0⁺`, and `correlationSum pts N ζ ε → μ.real (Metric.ball ζ ε) > 0`, then `μ`
has local dimension `d` at `ζ`. -/
theorem hasLocalDimensionAt_of_tendsto_correlationSum {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] {μ : Measure X} {pts : ℕ → X} {ζ : X} {d : ℝ} {L : ℝ → ℝ}
    (hpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < μ.real (Metric.ball ζ ε))
    (hconv : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      Tendsto (fun N ↦ correlationSum pts N ζ ε) atTop (𝓝 (μ.real (Metric.ball ζ ε))))
    (hlog : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      Tendsto (fun N ↦ Real.log (correlationSum pts N ζ ε) / Real.log ε) atTop (𝓝 (L ε)))
    (hL : Tendsto L (𝓝[>] (0 : ℝ)) (𝓝 d)) :
    HasLocalDimensionAt μ ζ d := by
  rw [hasLocalDimensionAt_def]
  refine ⟨hpos, hL.congr' ?_⟩
  filter_upwards [hpos, hconv, hlog] with ε hε_pos hε_conv hε_log
  have h_eq := ((Real.continuousAt_log hε_pos.ne').tendsto.comp hε_conv).div_const (Real.log ε)
  exact tendsto_nhds_unique hε_log h_eq

/-- Scale-asymptotic equivalence: if `S ε / μ.real (Metric.ball ζ ε) → 1` as `ε → 0⁺` and `μ`
gives positive finite mass to small balls around `ζ`, then `log (S ε) / log ε → d` holds if and
only if `HasLocalDimensionAt μ ζ d`. -/
theorem tendsto_log_div_log_iff_hasLocalDimensionAt {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] {μ : Measure X} {S : ℝ → ℝ} {ζ : X} {d : ℝ}
    (hpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < μ.real (Metric.ball ζ ε))
    (hratio : Tendsto (fun ε ↦ S ε / μ.real (Metric.ball ζ ε)) (𝓝[>] (0 : ℝ)) (𝓝 1)) :
    Tendsto (fun ε ↦ Real.log (S ε) / Real.log ε) (𝓝[>] (0 : ℝ)) (𝓝 d) ↔
      HasLocalDimensionAt μ ζ d := by
  have hdiff : Tendsto
      (fun ε ↦ Real.log (S ε) / Real.log ε -
        Real.log (μ.real (Metric.ball ζ ε)) / Real.log ε)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hlog_ratio :
        Tendsto (fun ε ↦ Real.log (S ε / μ.real (Metric.ball ζ ε))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h := (Real.continuousAt_log one_ne_zero).tendsto.comp hratio
      rw [Real.log_one] at h
      exact h
    have hdiv_zero :
        Tendsto (fun ε ↦ Real.log (S ε / μ.real (Metric.ball ζ ε)) / Real.log ε)
          (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      hlog_ratio.div_atBot Real.tendsto_log_nhdsGT_zero
    refine hdiv_zero.congr' ?_
    filter_upwards [hpos, hratio.eventually (eventually_gt_nhds (by norm_num : (0 : ℝ) < 1)),
      Ioo_mem_nhdsGT zero_lt_one] with ε hμ_pos hr_pos _
    have hS_pos : 0 < S ε := by
      have : S ε = (S ε / μ.real (Metric.ball ζ ε)) * μ.real (Metric.ball ζ ε) := by
        field_simp [hμ_pos.ne']
      rw [this]
      exact mul_pos hr_pos hμ_pos
    rw [Real.log_div hS_pos.ne' hμ_pos.ne']
    ring
  rw [hasLocalDimensionAt_def]
  constructor
  · intro hS
    have h := hS.sub hdiff
    rw [sub_zero] at h
    exact ⟨hpos, h.congr (fun ε ↦ by ring)⟩
  · rintro ⟨_, hμ⟩
    have h := hμ.add hdiff
    rw [add_zero] at h
    exact h.congr (fun ε ↦ by ring)

end CorrelationSum

end

end Papers.arxiv_2411_14297
