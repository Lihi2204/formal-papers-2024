module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuzhen Qin, Ahmed El-Gazzar,
   Danielle S. Bassett, Fabio Pasqualetti, and Marcel van Gerven, "Analytical Characterization
   of Epileptic Dynamics in a Bistable System", arXiv:2404.03409 (v1),
   https://arxiv.org/abs/2404.03409v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2404_03409.NetworkOscillators
public import Papers.arxiv_2404_03409.BifurcationRegimes

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Coupled Bistable Networks: Linearization at Zero, Modal Instability, and Subcritical Stability

This module formalizes Theorem 3(ii) (`\label{RA_network}` part (ii)) from Section IV of Yuzhen Qin,
Ahmed El-Gazzar, Danielle S. Bassett, Fabio Pasqualetti, and Marcel van Gerven, *"Analytical
Characterization of Epileptic Dynamics in a Bistable System"* (`arXiv:2404.03409v1`):

1. **Exact Fréchet derivative at the origin $z = 0$** (`networkJacobianAtZero`,
   `hasFDerivAt_networkVectorField_zero`): linearization $D F(0)$ and global remainder estimate
   $\|F(z) - D F(0) z\| \le (2 |a||b| \|z\|^2 + |b| \|z\|^4) \|z\|$.
2. **Exact modal decomposition and sharp linear growth criterion**
   (`networkJacobianAtZero_syncState`, `inner_syncState_networkJacobianAtZero`,
   `networkJacobianAtZero_of_sum_eq_zero`, `inner_self_networkJacobianAtZero_of_sum_eq_zero`,
   `inner_self_networkJacobianAtZero`, `inner_self_networkJacobianAtZero_le_max`,
   `exists_pos_inner_networkJacobianAtZero_iff`): modal real growth rates
   $\sigma + \frac{n - 1}{n} C$ (synchronous) and $\sigma - \frac{C}{n}$ (anti-synchronous).
3. **Nonlinear Lyapunov instability in both synchronous and anti-synchronous modes**
   (`exists_networkTrajectory_escape_of_pos_sync_gain`,
   `exists_networkTrajectory_escape_of_pos_antiSync_gain`): whenever $\sigma + \frac{n-1}{n}C > 0$
   ($n \ge 1$) or $\sigma - \frac{C}{n} > 0$ ($n \ge 2$), trajectories starting arbitrarily close to
   $0$ escape to macroscopic norm.
4. **Subcritical local exponential stability and counterexample to literal Theorem 3(ii)**
   (`tendsto_zero_of_subcritical_coupling_band`, `isExpStableOn_of_subcritical_coupling_band`,
   `exists_locally_exponentially_stable_of_abs_C_gt_abs_sigma_div_b`): when both modal growth rates
   are strictly negative (including $|C| > |\sigma| / b$ inside
   $(-n|\sigma|, \frac{n}{n-1}|\sigma|)$), $z = 0$ is locally exponentially stable.

## Main declarations (in `Papers.arxiv_2404_03409`)

* `networkJacobianAtZero`, `networkVectorField_sub_networkJacobianAtZero_apply`,
  `norm_networkVectorField_sub_networkJacobianAtZero_le`, `hasFDerivAt_networkVectorField_zero`
* `networkJacobianAtZero_syncState`, `inner_syncState_networkJacobianAtZero`,
  `networkJacobianAtZero_of_sum_eq_zero`, `inner_self_networkJacobianAtZero_of_sum_eq_zero`,
  `inner_self_networkJacobianAtZero`, `inner_self_networkJacobianAtZero_le_max`,
  `exists_pos_inner_networkJacobianAtZero_iff`
* `exists_networkTrajectory_escape_of_pos_sync_gain`,
  `exists_networkTrajectory_escape_of_pos_antiSync_gain`
* `tendsto_zero_of_subcritical_coupling_band`, `isExpStableOn_of_subcritical_coupling_band`,
  `exists_locally_exponentially_stable_of_abs_C_gt_abs_sigma_div_b`

## Source correspondence (`main.tex`, `arXiv:2404.03409v1`)

* Section IV, Theorem 3(ii) (`\label{RA_network}`, lines 356, 389):
  `networkJacobianAtZero`, `hasFDerivAt_networkVectorField_zero`,
  `inner_self_networkJacobianAtZero`, `exists_pos_inner_networkJacobianAtZero_iff`,
  `exists_networkTrajectory_escape_of_pos_sync_gain`,
  `exists_networkTrajectory_escape_of_pos_antiSync_gain`.

## Formalization Notes

* **Theorem 3(ii) modal eigenvalue threshold discrepancy (`main.tex` lines 356 & 389)**: the
  Jacobian `networkJacobianAtZero ω σ C` at $z = 0$ is independent of $a, b$, with eigenvalue real
  parts $\sigma + \frac{n - 1}{n} C$ and $\sigma - \frac{C}{n}$. For $n \ge 2$ and $\sigma < 0$,
  positive real-part eigenvalues occur iff $C > \frac{n}{n - 1}|\sigma|$ or $C < -n|\sigma|$
  (`exists_pos_inner_networkJacobianAtZero_iff`), whereas inside the band
  $-n|\sigma| < C < \frac{n}{n - 1}|\sigma|$ (including parameters with $|C| > |\sigma| / b$, such
  as $(n, \omega, a, b, \sigma, C) = (2, 1, 1, 1, -1 / 2, 3 / 4)$), the equilibrium $z = 0$ is
  locally exponentially stable (`tendsto_zero_of_subcritical_coupling_band`,
  `exists_locally_exponentially_stable_of_abs_C_gt_abs_sigma_div_b`).
-/

@[expose] public section

namespace Papers.arxiv_2404_03409

open Filter Function Metric Real Set
open scoped NNReal Topology InnerProductSpace RealInnerProductSpace

/-! ## 1. Jacobian at Zero and Exact Modal Decomposition -/

/-- Continuous linear operator representing the Jacobian
$J = D(\mathrm{networkVectorField}(\omega, a, b, \sigma, C))(0)$ of the coupled network vector
field at the equilibrium `0 : NetworkState n`. -/
noncomputable def networkJacobianAtZero {n : ℕ} (ω σ C : ℝ) :
    NetworkState n →L[ℝ] NetworkState n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ (WithLp.equiv 2 _).symm fun k ↦
        ω • planarRot90 (z k) + σ • z k + (C / (n : ℝ)) • ∑ l ∈ Finset.univ.erase k, z l
      map_add' := fun z w ↦ by
        ext k i
        simp [Finset.sum_add_distrib, smul_add, PiLp.add_apply, PiLp.smul_apply]
        ring
      map_smul' := fun c z ↦ by
        ext k i
        simp [← Finset.smul_sum, smul_add, PiLp.add_apply, PiLp.smul_apply]
        ring }

@[simp, grind =]
theorem networkJacobianAtZero_apply {n : ℕ} (ω σ C : ℝ) (z : NetworkState n) (k : Fin n) :
    networkJacobianAtZero ω σ C z k =
      ω • planarRot90 (z k) + σ • z k + (C / (n : ℝ)) • ∑ l ∈ Finset.univ.erase k, z l := rfl

/-- Cubic-plus-quintic remainder between `networkVectorField ω a b σ C z` and its linearization
`networkJacobianAtZero ω σ C z` at node `k`: $(2 a b \|z_k\|^2 - b \|z_k\|^4) z_k$. -/
theorem networkVectorField_sub_networkJacobianAtZero_apply {n : ℕ} (ω a b σ C : ℝ)
    (z : NetworkState n) (k : Fin n) :
    (networkVectorField ω a b σ C z - networkJacobianAtZero ω σ C z) k =
      (2 * a * b * ‖z k‖ ^ 2 - b * ‖z k‖ ^ 4) • z k := by
  change networkVectorField ω a b σ C z k - networkJacobianAtZero ω σ C z k = _
  rw [networkVectorField_apply, bistableVectorField_eq_rot_add_radialGain,
    networkJacobianAtZero_apply, radialGain_def]
  ext i
  simp [PiLp.sub_apply, PiLp.smul_apply]
  ring

/-- Global cubic-plus-quintic remainder bound for `networkVectorField` around `0`:
$$\|\mathrm{networkVectorField}(\omega, a, b, \sigma, C, z) - J z\|
  \le (2 |a| |b| \|z\|^2 + |b| \|z\|^4) \|z\|.$$ -/
theorem norm_networkVectorField_sub_networkJacobianAtZero_le {n : ℕ} (ω a b σ C : ℝ)
    (z : NetworkState n) :
    ‖networkVectorField ω a b σ C z - networkJacobianAtZero ω σ C z‖ ≤
      (2 * |a| * |b| * ‖z‖ ^ 2 + |b| * ‖z‖ ^ 4) * ‖z‖ := by
  let R : NetworkState n := networkVectorField ω a b σ C z - networkJacobianAtZero ω σ C z
  let M : ℝ := 2 * |a| * |b| * ‖z‖ ^ 2 + |b| * ‖z‖ ^ 4
  have hM_nn : 0 ≤ M := by dsimp [M]; positivity
  have hcomp : ∀ k : Fin n, ‖R k‖ ^ 2 ≤ M ^ 2 * ‖z k‖ ^ 2 := fun k ↦ by
    have hRk : R k = (2 * a * b * ‖z k‖ ^ 2 - b * ‖z k‖ ^ 4) • z k :=
      networkVectorField_sub_networkJacobianAtZero_apply ω a b σ C z k
    have hzk2 : ‖z k‖ ^ 2 ≤ ‖z‖ ^ 2 := norm_component_sq_le_norm_sq z k
    have hzk4 : ‖z k‖ ^ 4 ≤ ‖z‖ ^ 4 := by
      calc ‖z k‖ ^ 4 = (‖z k‖ ^ 2) ^ 2 := by ring
        _ ≤ (‖z‖ ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hzk2 2
        _ = ‖z‖ ^ 4 := by ring
    have h1 : |2 * a * b * ‖z k‖ ^ 2| = 2 * |a| * |b| * ‖z k‖ ^ 2 := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_nonneg (sq_nonneg ‖z k‖)]
    have h2 : |b * ‖z k‖ ^ 4| = |b| * ‖z k‖ ^ 4 := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖z k‖ ^ 4)]
    have habs : |2 * a * b * ‖z k‖ ^ 2 - b * ‖z k‖ ^ 4| ≤ M := by
      calc |2 * a * b * ‖z k‖ ^ 2 - b * ‖z k‖ ^ 4|
          ≤ |2 * a * b * ‖z k‖ ^ 2| + |b * ‖z k‖ ^ 4| := abs_sub _ _
        _ = 2 * |a| * |b| * ‖z k‖ ^ 2 + |b| * ‖z k‖ ^ 4 := by rw [h1, h2]
        _ ≤ M := by dsimp [M]; nlinarith [mul_nonneg (abs_nonneg a) (abs_nonneg b), abs_nonneg b]
    have hnorm : ‖R k‖ ≤ M * ‖z k‖ := by
      rw [hRk, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right habs (norm_nonneg _)
    calc ‖R k‖ ^ 2 ≤ (M * ‖z k‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ = M ^ 2 * ‖z k‖ ^ 2 := by ring
  have hsum : ‖R‖ ^ 2 ≤ (M * ‖z‖) ^ 2 := by
    rw [networkState_norm_sq, mul_pow, networkState_norm_sq, Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ ↦ hcomp k
  rw [← Real.sqrt_sq (norm_nonneg R), ← Real.sqrt_sq (mul_nonneg hM_nn (norm_nonneg z))]
  exact Real.sqrt_le_sqrt hsum

/-- `networkJacobianAtZero ω σ C` is the exact Fréchet derivative of `networkVectorField ω a b σ C`
at `0 : NetworkState n`. -/
theorem hasFDerivAt_networkVectorField_zero {n : ℕ} (ω a b σ C : ℝ) :
    HasFDerivAt (networkVectorField ω a b σ C) (networkJacobianAtZero ω σ C)
      (0 : NetworkState n) := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  simp only [zero_add, networkVectorField_zero, sub_zero]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  let g : NetworkState n → ℝ := fun z ↦ 2 * |a| * |b| * ‖z‖ ^ 2 + |b| * ‖z‖ ^ 4
  have hg_cont : Continuous g := by dsimp [g]; fun_prop
  have hg0 : g 0 = 0 := by simp [g]
  have hev : ∀ᶠ z in 𝓝 (0 : NetworkState n), g z < c := by
    rw [← hg0] at hc
    exact hg_cont.tendsto 0 (Iio_mem_nhds hc)
  filter_upwards [hev] with z hz
  calc ‖networkVectorField ω a b σ C z - networkJacobianAtZero ω σ C z‖
      ≤ g z * ‖z‖ := norm_networkVectorField_sub_networkJacobianAtZero_le ω a b σ C z
    _ ≤ c * ‖z‖ := mul_le_mul_of_nonneg_right (le_of_lt hz) (norm_nonneg z)

/-- On the synchronous subspace (`1 ≤ n`), `networkJacobianAtZero ω σ C` acts with eigenvalue
real part $\sigma + \frac{n - 1}{n} C$ and rotational frequency $\omega$. -/
theorem networkJacobianAtZero_syncState {n : ℕ} (hn : 1 ≤ n) (ω σ C : ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) :
    networkJacobianAtZero ω σ C (syncState n v) =
      syncState n (ω • planarRot90 v + (σ + (((n : ℝ) - 1) / (n : ℝ)) * C) • v) := by
  refine PiLp.ext fun k ↦ ?_
  have hsum : (∑ l ∈ Finset.univ.erase k, syncState n v l) = ((n : ℝ) - 1) • v := by
    simp only [syncState_apply]
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ,
      Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_sub hn, Nat.cast_one]
  rw [networkJacobianAtZero_apply, syncState_apply, syncState_apply, hsum]
  ext i
  simp [PiLp.add_apply, PiLp.smul_apply]
  ring

/-- Quadratic form of `networkJacobianAtZero ω σ C` on any synchronous state `syncState n v`
(`1 ≤ n`):
$$\langle \mathrm{syncState}(n, v), J(\mathrm{syncState}(n, v)) \rangle
  = \left(\sigma + \frac{n - 1}{n} C\right) \|\mathrm{syncState}(n, v)\|^2.$$ -/
theorem inner_syncState_networkJacobianAtZero {n : ℕ} (hn : 1 ≤ n) (ω σ C : ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) :
    ⟪syncState n v, networkJacobianAtZero ω σ C (syncState n v)⟫_ℝ =
      (σ + (((n : ℝ) - 1) / (n : ℝ)) * C) * ‖syncState n v‖ ^ 2 := by
  rw [networkJacobianAtZero_syncState hn, inner_syncState, inner_add_right,
    inner_smul_right, inner_self_planarRot90, mul_zero, zero_add, inner_smul_right,
    real_inner_self_eq_norm_sq, norm_syncState_sq]
  ring

/-- On the zero-sum anti-synchronous subspace $\sum_{k=1}^n z_k = 0$, `networkJacobianAtZero ω σ C`
acts on each node with eigenvalue real part $\sigma - \frac{C}{n}$ and rotational frequency
$\omega$. -/
theorem networkJacobianAtZero_of_sum_eq_zero {n : ℕ} (ω σ C : ℝ) {z : NetworkState n}
    (hsum : ∑ k : Fin n, z k = 0) (k : Fin n) :
    networkJacobianAtZero ω σ C z k =
      ω • planarRot90 (z k) + (σ - C / (n : ℝ)) • z k := by
  have herase : (∑ l ∈ Finset.univ.erase k, z l) = -z k := by
    have hadd := Finset.add_sum_erase Finset.univ (fun l ↦ z l) (Finset.mem_univ k)
    rw [hsum] at hadd
    exact eq_neg_of_add_eq_zero_right hadd
  rw [networkJacobianAtZero_apply, herase]
  ext i
  simp [PiLp.add_apply, PiLp.smul_apply]
  ring

/-- Quadratic form of `networkJacobianAtZero ω σ C` on any zero-sum anti-synchronous state
$\sum_{k=1}^n z_k = 0$:
$$\langle z, J z \rangle = \left(\sigma - \frac{C}{n}\right) \|z\|^2.$$ -/
theorem inner_self_networkJacobianAtZero_of_sum_eq_zero {n : ℕ} (ω σ C : ℝ)
    {z : NetworkState n} (hsum : ∑ k : Fin n, z k = 0) :
    ⟪z, networkJacobianAtZero ω σ C z⟫_ℝ = (σ - C / (n : ℝ)) * ‖z‖ ^ 2 := by
  rw [networkState_inner]
  have hterm : ∀ k : Fin n,
      ⟪z k, networkJacobianAtZero ω σ C z k⟫_ℝ = (σ - C / (n : ℝ)) * ‖z k‖ ^ 2 := fun k ↦ by
    rw [networkJacobianAtZero_of_sum_eq_zero ω σ C hsum k, inner_add_right, inner_smul_right,
      inner_self_planarRot90, mul_zero, zero_add, inner_smul_right, real_inner_self_eq_norm_sq]
  simp_rw [hterm, ← Finset.mul_sum, ← networkState_norm_sq]

/-- Exact modal decomposition of the Jacobian quadratic form $\langle z, J z \rangle$ for all
`z : NetworkState n`:
$$\langle z, J z \rangle
  = \left(\sigma - \frac{C}{n}\right) \|z\|^2
    + \frac{C}{n} \left\|\sum_{k=1}^n z_k\right\|^2.$$ -/
theorem inner_self_networkJacobianAtZero {n : ℕ} (ω σ C : ℝ) (z : NetworkState n) :
    ⟪z, networkJacobianAtZero ω σ C z⟫_ℝ =
      (σ - C / (n : ℝ)) * ‖z‖ ^ 2 + (C / (n : ℝ)) * ‖∑ k : Fin n, z k‖ ^ 2 := by
  rw [networkState_inner]
  have hterm : ∀ k : Fin n,
      ⟪z k, networkJacobianAtZero ω σ C z k⟫_ℝ =
        σ * ‖z k‖ ^ 2 + (C / (n : ℝ)) * ∑ l ∈ Finset.univ.erase k, ⟪z k, z l⟫_ℝ := fun k ↦ by
    rw [networkJacobianAtZero_apply, inner_add_right, inner_add_right, inner_smul_right,
      inner_self_planarRot90, mul_zero, zero_add, inner_smul_right, real_inner_self_eq_norm_sq,
      inner_smul_right, inner_sum]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← networkState_norm_sq, ← Finset.mul_sum,
    sum_erase_inner_eq]
  ring

/-- Sharp modal upper bound on the Jacobian quadratic form for `1 ≤ n`:
$$\langle z, J z \rangle
  \le \max\!\left(\sigma + \frac{n - 1}{n} C,\, \sigma - \frac{C}{n}\right) \|z\|^2.$$ -/
theorem inner_self_networkJacobianAtZero_le_max {n : ℕ} (hn : 1 ≤ n) (ω σ C : ℝ)
    (z : NetworkState n) :
    ⟪z, networkJacobianAtZero ω σ C z⟫_ℝ ≤
      max (σ + (((n : ℝ) - 1) / (n : ℝ)) * C) (σ - C / (n : ℝ)) * ‖z‖ ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [inner_self_networkJacobianAtZero]
  rcases le_or_gt 0 C with hC | hC
  · have h1 : (C / (n : ℝ)) * ‖∑ k : Fin n, z k‖ ^ 2 ≤
        (C / (n : ℝ)) * ((n : ℝ) * ‖z‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (norm_sum_sq_le_card_mul_norm_sq z)
        (div_nonneg hC hn_pos.le)
    have h2 : (σ - C / (n : ℝ)) * ‖z‖ ^ 2 + (C / (n : ℝ)) * ((n : ℝ) * ‖z‖ ^ 2) =
        (σ + (((n : ℝ) - 1) / (n : ℝ)) * C) * ‖z‖ ^ 2 := by
      field_simp [hn_pos.ne']
      ring
    have h3 : (σ + (((n : ℝ) - 1) / (n : ℝ)) * C) * ‖z‖ ^ 2 ≤
        max (σ + (((n : ℝ) - 1) / (n : ℝ)) * C) (σ - C / (n : ℝ)) * ‖z‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
    linarith
  · have h1 : (C / (n : ℝ)) * ‖∑ k : Fin n, z k‖ ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (div_nonpos_of_nonpos_of_nonneg hC.le hn_pos.le) (sq_nonneg _)
    have h2 : (σ - C / (n : ℝ)) * ‖z‖ ^ 2 ≤
        max (σ + (((n : ℝ) - 1) / (n : ℝ)) * C) (σ - C / (n : ℝ)) * ‖z‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
    linarith

/-- Necessary and sufficient modal instability criterion for `networkJacobianAtZero ω σ C`
(`2 ≤ n`): there exists a nonzero state `z : NetworkState n` with `0 < ⟪z, J z⟫_ℝ` if and only
if $\sigma + \frac{n - 1}{n} C > 0$ or $\sigma - \frac{C}{n} > 0$. -/
theorem exists_pos_inner_networkJacobianAtZero_iff {n : ℕ} (hn : 2 ≤ n) (ω σ C : ℝ) :
    (∃ z : NetworkState n, z ≠ 0 ∧ 0 < ⟪z, networkJacobianAtZero ω σ C z⟫_ℝ) ↔
      0 < σ + (((n : ℝ) - 1) / (n : ℝ)) * C ∨ 0 < σ - C / (n : ℝ) := by
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  constructor
  · rintro ⟨z, hz_ne, hpos⟩
    have hz_norm : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz_ne)
    have hle := inner_self_networkJacobianAtZero_le_max hn1 ω σ C z
    have hmax_pos : 0 < max (σ + (((n : ℝ) - 1) / (n : ℝ)) * C) (σ - C / (n : ℝ)) := by
      by_contra hnot
      have hnonpos : max (σ + (((n : ℝ) - 1) / (n : ℝ)) * C) (σ - C / (n : ℝ)) * ‖z‖ ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hnot) hz_norm.le
      linarith
    exact lt_max_iff.mp hmax_pos
  · rintro (hsync | hanti)
    · let v : EuclideanSpace ℝ (Fin 2) := planarCol 1 0
      have hv_sq : ‖v‖ ^ 2 = 1 := by simp [v]
      let z : NetworkState n := syncState n v
      have hz_sq : ‖z‖ ^ 2 = (n : ℝ) := by dsimp [z]; rw [norm_syncState_sq, hv_sq, mul_one]
      have hz_ne : z ≠ 0 := fun h ↦ by
        rw [h, norm_zero, zero_pow two_ne_zero] at hz_sq
        linarith
      refine ⟨z, hz_ne, ?_⟩
      rw [inner_syncState_networkJacobianAtZero hn1, hz_sq]
      exact mul_pos hsync hn_pos
    · let v : EuclideanSpace ℝ (Fin 2) := planarCol 1 0
      have hv_sq : ‖v‖ ^ 2 = 1 := by simp [v]
      let z : NetworkState n := antiSyncState hn v
      have hz_sq : ‖z‖ ^ 2 = 2 := by dsimp [z]; rw [norm_antiSyncState_sq, hv_sq, mul_one]
      have hz_ne : z ≠ 0 := fun h ↦ by
        rw [h, norm_zero, zero_pow two_ne_zero] at hz_sq
        linarith
      refine ⟨z, hz_ne, ?_⟩
      rw [inner_self_networkJacobianAtZero_of_sum_eq_zero ω σ C (sum_antiSyncState hn v), hz_sq]
      linarith

/-! ## 2. Nonlinear Lyapunov Instability and Subcritical Exponential Stability -/

/-- Nonlinear Lyapunov instability of `0` along the synchronous mode: when `1 ≤ n`, `0 < a`,
`0 < b`, and `0 < σ + ((n - 1) / n) * C`, for every `δ > 0` there exists a synchronous global
forward network ODE solution `z` starting at `z₀ ≠ 0` with `‖z₀‖ < δ` that reaches
`(n : ℝ) * a ≤ ‖z t‖ ^ 2` at some `t ≥ 0`. -/
theorem exists_networkTrajectory_escape_of_pos_sync_gain {n : ℕ} (hn : 1 ≤ n)
    {ω a b σ C : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hgain : 0 < σ + (((n : ℝ) - 1) / (n : ℝ)) * C) {δ : ℝ} (hδ : 0 < δ) :
    ∃ z₀ : NetworkState n, ∃ z : ℝ → NetworkState n,
      ODE.IsGlobalForwardODESol (networkVectorField ω a b σ C) univ z₀ z ∧
      z₀ ≠ 0 ∧ ‖z₀‖ < δ ∧ ∃ t ≥ 0, (n : ℝ) * a ≤ ‖z t‖ ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsqrtn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  obtain ⟨w₀, hw₀_ne, hw₀_lt, t, ht, hw_esc⟩ :=
    exists_bistableFlow_escape_of_pos_sigma (ω := ω) ha hb hgain (div_pos hδ hsqrtn_pos)
  let σ_sync : ℝ := σ + (((n : ℝ) - 1) / (n : ℝ)) * C
  let z : ℝ → NetworkState n := fun s ↦ syncState n (bistableFlow ω a b σ_sync s w₀)
  have hz_traj :
      ODE.IsGlobalForwardODESol (networkVectorField ω a b σ C) univ (syncState n w₀) z :=
    isGlobalForwardODESol_syncState_bistableFlow hn ω σ C ha hb w₀
  have hz0_norm : ‖syncState n w₀‖ = √(n : ℝ) * ‖w₀‖ := norm_syncState n w₀
  have hz0_ne : syncState n w₀ ≠ 0 := by
    rw [← norm_pos_iff, hz0_norm]
    exact mul_pos hsqrtn_pos (norm_pos_iff.mpr hw₀_ne)
  have hz0_lt : ‖syncState n w₀‖ < δ := by
    rw [hz0_norm]
    calc √(n : ℝ) * ‖w₀‖ < √(n : ℝ) * (δ / √(n : ℝ)) :=
          mul_lt_mul_of_pos_left hw₀_lt hsqrtn_pos
      _ = δ := mul_div_cancel₀ δ hsqrtn_pos.ne'
  refine ⟨syncState n w₀, z, hz_traj, hz0_ne, hz0_lt, t, ht, ?_⟩
  dsimp [z]
  rw [norm_syncState_sq]
  exact mul_le_mul_of_nonneg_left hw_esc hn_pos.le

/-- Nonlinear Lyapunov instability of `0` along the anti-synchronous mode: when `2 ≤ n`, `0 < a`,
`0 < b`, and `0 < σ - C / n`, for every `δ > 0` there exists an anti-synchronous global forward
network ODE solution `z` starting at `z₀ ≠ 0` with `‖z₀‖ < δ` that reaches `2 * a ≤ ‖z t‖ ^ 2`
at some `t ≥ 0`. -/
theorem exists_networkTrajectory_escape_of_pos_antiSync_gain {n : ℕ} (hn : 2 ≤ n)
    {ω a b σ C : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hgain : 0 < σ - C / (n : ℝ)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ z₀ : NetworkState n, ∃ z : ℝ → NetworkState n,
      ODE.IsGlobalForwardODESol (networkVectorField ω a b σ C) univ z₀ z ∧
      z₀ ≠ 0 ∧ ‖z₀‖ < δ ∧ ∃ t ≥ 0, 2 * a ≤ ‖z t‖ ^ 2 := by
  have hsqrt2_pos : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  obtain ⟨w₀, hw₀_ne, hw₀_lt, t, ht, hw_esc⟩ :=
    exists_bistableFlow_escape_of_pos_sigma (ω := ω) ha hb hgain (div_pos hδ hsqrt2_pos)
  let σ_anti : ℝ := σ - C / (n : ℝ)
  let z : ℝ → NetworkState n := fun s ↦ antiSyncState hn (bistableFlow ω a b σ_anti s w₀)
  have hz_traj :
      ODE.IsGlobalForwardODESol (networkVectorField ω a b σ C) univ (antiSyncState hn w₀) z :=
    isGlobalForwardODESol_antiSyncState_bistableFlow hn ω σ C ha hb w₀
  have hz0_norm : ‖antiSyncState hn w₀‖ = √2 * ‖w₀‖ := norm_antiSyncState hn w₀
  have hz0_ne : antiSyncState hn w₀ ≠ 0 := by
    rw [← norm_pos_iff, hz0_norm]
    exact mul_pos hsqrt2_pos (norm_pos_iff.mpr hw₀_ne)
  have hz0_lt : ‖antiSyncState hn w₀‖ < δ := by
    rw [hz0_norm]
    calc √2 * ‖w₀‖ < √2 * (δ / √2) :=
          mul_lt_mul_of_pos_left hw₀_lt hsqrt2_pos
      _ = δ := mul_div_cancel₀ δ hsqrt2_pos.ne'
  refine ⟨antiSyncState hn w₀, z, hz_traj, hz0_ne, hz0_lt, t, ht, ?_⟩
  dsimp [z]
  rw [norm_antiSyncState_sq]
  linarith

/-- Nonlinear local exponential stability of `0` in the subcritical coupling band: whenever
`1 ≤ n`, `0 < a`, `0 < b`, and both modal eigenvalue real parts are strictly negative
(`σ + ((n - 1) / n) * C < 0` and `σ - C / n < 0`), setting
`lam = min (-(σ + ((n - 1) / n) * C)) (-(σ - C / n))`, every global forward trajectory `z` with
`‖z₀‖ ^ 2 ≤ lam / (4 * a * b)` satisfies `‖z t‖ ^ 2 ≤ ‖z₀‖ ^ 2 * Real.exp (-lam * t)` for all
`t ≥ 0` and converges to `0` as `t → ∞`. -/
theorem tendsto_zero_of_subcritical_coupling_band {n : ℕ} (hn : 1 ≤ n)
    {ω a b σ C : ℝ} {z₀ : NetworkState n} {z : ℝ → NetworkState n} (ha : 0 < a) (hb : 0 < b)
    (hsync : σ + (((n : ℝ) - 1) / (n : ℝ)) * C < 0)
    (hanti : σ - C / (n : ℝ) < 0)
    (hz : ODE.IsGlobalForwardODESol (networkVectorField ω a b σ C) univ z₀ z)
    (hz0 : ‖z₀‖ ^ 2 ≤
      min (-(σ + (((n : ℝ) - 1) / (n : ℝ)) * C)) (-(σ - C / (n : ℝ))) / (4 * a * b)) :
    let lam : ℝ := min (-(σ + (((n : ℝ) - 1) / (n : ℝ)) * C)) (-(σ - C / (n : ℝ)))
    (∀ t ≥ 0, ‖z t‖ ^ 2 ≤ lam / (4 * a * b)) ∧
      (∀ t ≥ 0, ‖z t‖ ^ 2 ≤ ‖z₀‖ ^ 2 * Real.exp (-lam * t)) ∧
      Tendsto z atTop (𝓝 0) := by
  dsimp only
  let lam : ℝ := min (-(σ + (((n : ℝ) - 1) / (n : ℝ)) * C)) (-(σ - C / (n : ℝ)))
  have hlam_pos : 0 < lam := lt_min (neg_pos.mpr hsync) (neg_pos.mpr hanti)
  have hmax_eq : max (σ + (((n : ℝ) - 1) / (n : ℝ)) * C) (σ - C / (n : ℝ)) ≤ -lam := by
    rw [max_le_iff]
    exact ⟨by linarith [min_le_left (-(σ + (((n : ℝ) - 1) / (n : ℝ)) * C)) (-(σ - C / (n : ℝ)))],
      by linarith [min_le_right (-(σ + (((n : ℝ) - 1) / (n : ℝ)) * C)) (-(σ - C / (n : ℝ)))]⟩
  let B : ℝ := lam / (4 * a * b)
  have hB_pos : 0 < B := by dsimp [B]; positivity
  exact norm_sq_decay_of_isGlobalForwardODESol hlam_pos hB_pos hz hz0 fun s _ hBs ↦ by
    have hsplit : ⟪z s, networkVectorField ω a b σ C (z s)⟫_ℝ =
        ⟪z s, networkJacobianAtZero ω σ C (z s)⟫_ℝ +
          ∑ k : Fin n, ‖z s k‖ ^ 2 * (2 * a * b * ‖z s k‖ ^ 2 - b * ‖z s k‖ ^ 4) := by
      rw [inner_self_networkVectorField, inner_self_networkJacobianAtZero,
        sum_erase_inner_eq]
      have hfg : (∑ k : Fin n, ‖z s k‖ ^ 2 * radialGain a b σ (‖z s k‖ ^ 2)) =
          σ * ‖z s‖ ^ 2 +
            ∑ k : Fin n, ‖z s k‖ ^ 2 * (2 * a * b * ‖z s k‖ ^ 2 - b * ‖z s k‖ ^ 4) := by
        simp_rw [radialGain_def]
        have hterm : ∀ k : Fin n,
            ‖z s k‖ ^ 2 * (σ + 2 * a * b * ‖z s k‖ ^ 2 - b * (‖z s k‖ ^ 2) ^ 2) =
              σ * ‖z s k‖ ^ 2 +
                ‖z s k‖ ^ 2 * (2 * a * b * ‖z s k‖ ^ 2 - b * ‖z s k‖ ^ 4) := fun k ↦ by ring
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← networkState_norm_sq]
      rw [hfg]
      ring
    have hJ : ⟪z s, networkJacobianAtZero ω σ C (z s)⟫_ℝ ≤ -lam * ‖z s‖ ^ 2 :=
      (inner_self_networkJacobianAtZero_le_max hn ω σ C (z s)).trans
        (mul_le_mul_of_nonneg_right hmax_eq (sq_nonneg _))
    have hrem : (∑ k : Fin n, ‖z s k‖ ^ 2 * (2 * a * b * ‖z s k‖ ^ 2 - b * ‖z s k‖ ^ 4)) ≤
        (lam / 2) * ‖z s‖ ^ 2 := by
      have hterm : ∀ k : Fin n,
          ‖z s k‖ ^ 2 * (2 * a * b * ‖z s k‖ ^ 2 - b * ‖z s k‖ ^ 4) ≤
            ‖z s k‖ ^ 2 * (lam / 2) := fun k ↦ by
        have hwk : ‖z s k‖ ^ 2 ≤ B := (norm_component_sq_le_norm_sq (z s) k).trans hBs
        have h1 : 2 * a * b * ‖z s k‖ ^ 2 ≤ 2 * a * b * B :=
          mul_le_mul_of_nonneg_left hwk (by positivity)
        have h2 : 2 * a * b * B = lam / 2 := by
          dsimp [B]
          have hab : a * b ≠ 0 := mul_ne_zero ha.ne' hb.ne'
          field_simp [hab]
          ring
        have h3 : 0 ≤ b * ‖z s k‖ ^ 4 := by positivity
        exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
      calc (∑ k : Fin n, ‖z s k‖ ^ 2 * (2 * a * b * ‖z s k‖ ^ 2 - b * ‖z s k‖ ^ 4))
          ≤ ∑ k : Fin n, ‖z s k‖ ^ 2 * (lam / 2) := Finset.sum_le_sum fun k _ ↦ hterm k
        _ = (lam / 2) * ‖z s‖ ^ 2 := by rw [← Finset.sum_mul, ← networkState_norm_sq, mul_comm]
    linarith

/-- Point exponential stability (`ODE.IsExpStableOn`) of the origin `0 : NetworkState n` in the
subcritical coupling band. -/
theorem isExpStableOn_of_subcritical_coupling_band {n : ℕ} (hn : 1 ≤ n)
    {ω a b σ C : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hsync : σ + (((n : ℝ) - 1) / (n : ℝ)) * C < 0)
    (hanti : σ - C / (n : ℝ) < 0) :
    ODE.IsExpStableOn (networkVectorField (n := n) ω a b σ C) univ (0 : NetworkState n) := by
  let lam : ℝ := min (-(σ + (((n : ℝ) - 1) / (n : ℝ)) * C)) (-(σ - C / (n : ℝ)))
  have hlam_pos : 0 < lam := lt_min (neg_pos.mpr hsync) (neg_pos.mpr hanti)
  have hB_pos : 0 < lam / (4 * a * b) := by positivity
  refine ⟨√(lam / (4 * a * b)), Real.sqrt_pos.mpr hB_pos, 1, one_pos, lam / 2, half_pos hlam_pos,
    fun z₀ _ hz₀ z hz t ht ↦ ?_⟩
  rw [dist_zero_right] at hz₀
  have hz₀_sq : ‖z₀‖ ^ 2 ≤ lam / (4 * a * b) := by
    have hlt := pow_lt_pow_left₀ hz₀ (norm_nonneg z₀) two_ne_zero
    rw [Real.sq_sqrt hB_pos.le] at hlt
    exact hlt.le
  have hsq := (tendsto_zero_of_subcritical_coupling_band hn ha hb hsync hanti hz hz₀_sq).2.1 t ht
  have hexp_eq :
      ‖z₀‖ ^ 2 * Real.exp (-lam * t) = (1 * ‖z₀‖ * Real.exp (-(lam / 2) * t)) ^ 2 := by
    rw [one_mul, mul_pow, ← Real.exp_nat_mul]
    congr 2
    ring
  rw [dist_zero_right, dist_zero_right, ← Real.sqrt_sq (norm_nonneg (z t)),
    ← Real.sqrt_sq (by positivity : 0 ≤ 1 * ‖z₀‖ * Real.exp (-(lam / 2) * t))]
  exact Real.sqrt_le_sqrt (hsq.trans_eq hexp_eq)

/-- Concrete counterexample showing local exponential stability above `|σ| / b`: at
`(n, ω, a, b, σ, C) = (2, 1, 1, 1, -1 / 2, 3 / 4)`, all standing hypotheses hold (`2 ≤ n`, `0 < ω`,
`0 < a`, `0 < b`, `-a ^ 2 * b < σ < 0`, `-a ^ 2 / b < σ`, and `|σ| / b < |C|`), yet the Jacobian
at `0` is strictly negative definite (`⟪z, J z⟫_ℝ < 0` for all `z ≠ 0`), `0` is exponentially
stable (`ODE.IsExpStableOn`), and every global forward trajectory with `‖z₀‖ ^ 2 ≤ 1 / 32`
satisfies `‖z t‖ ^ 2 ≤ ‖z₀‖ ^ 2 * Real.exp (-(1 / 8) * t)` and converges to `0`. -/
theorem exists_locally_exponentially_stable_of_abs_C_gt_abs_sigma_div_b :
    let n : ℕ := 2; let ω : ℝ := 1; let a : ℝ := 1; let b : ℝ := 1
    let σ : ℝ := -1 / 2; let C : ℝ := 3 / 4
    2 ≤ n ∧ 0 < ω ∧ 0 < a ∧ 0 < b ∧
      -a ^ 2 * b < σ ∧ -a ^ 2 / b < σ ∧ σ < 0 ∧ |σ| / b < |C| ∧
      (∀ z : NetworkState n, z ≠ 0 → ⟪z, networkJacobianAtZero ω σ C z⟫_ℝ < 0) ∧
      ODE.IsExpStableOn (networkVectorField (n := n) ω a b σ C) univ (0 : NetworkState n) ∧
      (∀ (z₀ : NetworkState n) (z : ℝ → NetworkState n),
        ODE.IsGlobalForwardODESol (networkVectorField ω a b σ C) univ z₀ z →
        ‖z₀‖ ^ 2 ≤ 1 / 32 →
        (∀ t ≥ 0, ‖z t‖ ^ 2 ≤ ‖z₀‖ ^ 2 * Real.exp (-(1 / 8) * t)) ∧
          Tendsto z atTop (𝓝 0)) := by
  dsimp only
  refine ⟨by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, ?_, ?_, ?_⟩
  · intro z hz_ne
    have hz_pos : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz_ne)
    have hle := inner_self_networkJacobianAtZero_le_max (by decide) 1 (-1 / 2) (3 / 4) z
    push_cast at hle
    have hmax : max ((-1 / 2 : ℝ) + ((2 : ℝ) - 1) / (2 : ℝ) * (3 / 4))
        ((-1 / 2 : ℝ) - (3 / 4) / (2 : ℝ)) = -1 / 8 := by norm_num
    rw [hmax] at hle
    nlinarith
  · exact isExpStableOn_of_subcritical_coupling_band (by decide)
      (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1) (by norm_num) (by norm_num)
  · intro z₀ z hz hz0
    have hmin : min (-((-1 / 2 : ℝ) + (((2 : ℕ) : ℝ) - 1) / ((2 : ℕ) : ℝ) * (3 / 4)))
        (-((-1 / 2 : ℝ) - (3 / 4) / ((2 : ℕ) : ℝ))) = 1 / 8 := by norm_num
    have hB : min (-((-1 / 2 : ℝ) + (((2 : ℕ) : ℝ) - 1) / ((2 : ℕ) : ℝ) * (3 / 4)))
        (-((-1 / 2 : ℝ) - (3 / 4) / ((2 : ℕ) : ℝ))) / (4 * 1 * 1) = 1 / 32 := by
      rw [hmin]
      norm_num
    have hres := tendsto_zero_of_subcritical_coupling_band (by decide)
      (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1)
      (by norm_num) (by norm_num) hz (by rw [hB]; exact hz0)
    dsimp only at hres
    rw [hmin] at hres
    exact ⟨hres.2.1, hres.2.2⟩

end Papers.arxiv_2404_03409
