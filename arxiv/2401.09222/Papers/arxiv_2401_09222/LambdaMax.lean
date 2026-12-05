module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunchen Tsai, Shingyu Leung, "Local
   Trajectory Variation Exponent (LTVE) for Visualizing Dynamical Systems", arXiv:2401.09222,
   https://arxiv.org/abs/2401.09222. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_09222.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact

/-!
# Variational Characterization and Continuity of $\Lambda_f$ (Lemma 1)

Formalizes Sections 2.2 and 3.2 (`content.tex:78-85, 123-148`) of Tsai and Leung,
*Local Trajectory Variation Exponent (LTVE) for Visualizing Dynamical Systems*
(`arXiv:2401.09222`):

1. **Variational characterization of $\Lambda_f(\mathbf{x})$** (`content.tex:78-85, 125, 135`):
   quadratic form identity $\langle \mathbf{u}, \Delta_0^T(\mathbf{x})\mathbf{u} \rangle =
   \|\nabla f(\mathbf{x})\mathbf{u}\|^2$, supremum representation over the unit sphere,
   attainment at a maximizing unit direction, and characterization as the greatest real
   eigenvalue of $\Delta_0^T(\mathbf{x})$.
2. **Continuity of $\Lambda_f$ (Lemma 1)** (`content.tex:128-144`, `\label{lem:1}`): quantitative
   two-sided bound $|\Lambda_f(\mathbf{y}) - \Lambda_f(\mathbf{x})| \le
   2L \|\nabla f(\mathbf{y}) - \nabla f(\mathbf{x})\|$ on any region with $\|\nabla f\| \le L$,
   yielding continuity of $\Lambda_f$ for $C^1$ flow maps, together with domain infimum
   $\lambda_* = \min_{\mathbf{x} \in \Omega} \Lambda_f(\mathbf{x})$.

## Source correspondence

- `content.tex`:
  Section 2.2 (`content.tex:73-86`), Section 3.2 (`content.tex:123-148`), and
  Lemma 1 (`\label{lem:1}`, `content.tex:128-144`).
-/

public section

open Set Filter Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2401_09222

/-! ### 1. Variational Characterization of the Maximum Cauchy-Green Eigenvalue -/

section VariationalLambdaMax

/-- The unit sphere in $\mathbb{R}^n$ ($n \ge 1$) is nonempty. -/
theorem unitSphere_nonempty (n : ℕ) [NeZero n] :
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1).Nonempty := by
  refine ⟨EuclideanSpace.single ⟨0, NeZero.pos n⟩ 1, ?_⟩
  rw [mem_sphere_zero_iff_norm]
  simp

/-- Quadratic form of the right Cauchy-Green deformation tensor:
$\langle \mathbf{u}, \Delta_0^T(\mathbf{x})\mathbf{u} \rangle =
\|\nabla f(\mathbf{x})\mathbf{u}\|^2$. -/
theorem inner_cauchyGreenTensor_eq {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x u : EuclideanSpace ℝ (Fin n)) :
    ⟪u, (cauchyGreenTensor f x).toEuclideanLin u⟫_ℝ = ‖fderiv ℝ f x u‖ ^ 2 := by
  rw [cauchyGreenTensor_def, Matrix.inner_rightCauchyGreen_toEuclideanLin,
    Matrix.deformationMatrix_mulVec]

/-- On unit vectors $\|\mathbf{u}\| = 1$, the Cauchy-Green quadratic form is bounded above by
$\Lambda_f(\mathbf{x})$. -/
theorem inner_cauchyGreenTensor_le_lambdaMax {n : ℕ} [NeZero n]
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) :
    ⟪u, (cauchyGreenTensor f x).toEuclideanLin u⟫_ℝ ≤ lambdaMax f x := by
  rw [inner_cauchyGreenTensor_eq, lambdaMax_eq_opNorm_sq]
  have hle : ‖fderiv ℝ f x u‖ ≤ ‖fderiv ℝ f x‖ := by
    simpa [hu] using ContinuousLinearMap.le_opNorm (fderiv ℝ f x) u
  exact pow_le_pow_left₀ (norm_nonneg _) hle 2

/-- Variational characterization
$\Lambda_f(\mathbf{x}) = \sup_{\|\mathbf{v}\| = 1} \|\nabla f(\mathbf{x})\mathbf{v}\|^2$
over the unit sphere in $\mathbb{R}^n$ ($n \ge 1$). -/
theorem lambdaMax_eq_sSup_unitSphere {n : ℕ} [NeZero n]
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    lambdaMax f x =
      sSup ((fun v ↦ ‖fderiv ℝ f x v‖ ^ 2) '' Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  rw [lambdaMax_eq_opNorm_sq]
  set S := (fun v ↦ ‖fderiv ℝ f x v‖ ^ 2) '' Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1
  obtain ⟨e₀, he₀⟩ := unitSphere_nonempty n
  have hS_ne : S.Nonempty := ⟨‖fderiv ℝ f x e₀‖ ^ 2, e₀, he₀, rfl⟩
  have hS_bdd : BddAbove S := by
    refine ⟨‖fderiv ℝ f x‖ ^ 2, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    rw [mem_sphere_zero_iff_norm] at hv
    have hle : ‖fderiv ℝ f x v‖ ≤ ‖fderiv ℝ f x‖ := by
      simpa [hv] using ContinuousLinearMap.le_opNorm (fderiv ℝ f x) v
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hsSup_nonneg : 0 ≤ sSup S :=
    le_trans (sq_nonneg _) (le_csSup hS_bdd ⟨e₀, he₀, rfl⟩)
  refine le_antisymm ?_ (csSup_le hS_ne ?_)
  · have hop : ‖fderiv ℝ f x‖ ≤ Real.sqrt (sSup S) := by
      refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun w ↦ ?_
      by_cases hw : w = 0
      · simp [hw]
      · have hwn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
        let v : EuclideanSpace ℝ (Fin n) := ‖w‖⁻¹ • w
        have hv : v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
          rw [mem_sphere_zero_iff_norm]
          simp [v, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w)),
            inv_mul_cancel₀ hwn]
        have hv_le : ‖fderiv ℝ f x v‖ ^ 2 ≤ sSup S := le_csSup hS_bdd ⟨v, hv, rfl⟩
        have hfv : ‖fderiv ℝ f x v‖ = ‖w‖⁻¹ * ‖fderiv ℝ f x w‖ := by
          simp [v, map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w))]
        rw [hfv, mul_pow] at hv_le
        have hsq : ‖fderiv ℝ f x w‖ ^ 2 ≤ (Real.sqrt (sSup S) * ‖w‖) ^ 2 := by
          calc ‖fderiv ℝ f x w‖ ^ 2
            _ = ‖w‖ ^ 2 * ((‖w‖⁻¹) ^ 2 * ‖fderiv ℝ f x w‖ ^ 2) := by
                field_simp [hwn]
            _ ≤ ‖w‖ ^ 2 * sSup S :=
                mul_le_mul_of_nonneg_left hv_le (sq_nonneg _)
            _ = (Real.sqrt (sSup S) * ‖w‖) ^ 2 := by
                rw [mul_pow, Real.sq_sqrt hsSup_nonneg, mul_comm]
        have habs : |‖fderiv ℝ f x w‖| ≤ |Real.sqrt (sSup S) * ‖w‖| := sq_le_sq.mp hsq
        rwa [abs_of_nonneg (norm_nonneg _),
          abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))] at habs
    calc ‖fderiv ℝ f x‖ ^ 2
      _ ≤ (Real.sqrt (sSup S)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hop 2
      _ = sSup S := Real.sq_sqrt hsSup_nonneg
  · rintro _ ⟨v, hv, rfl⟩
    rw [mem_sphere_zero_iff_norm] at hv
    have hle : ‖fderiv ℝ f x v‖ ≤ ‖fderiv ℝ f x‖ := by
      simpa [hv] using ContinuousLinearMap.le_opNorm (fderiv ℝ f x) v
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2

/-- Attainment of the variational supremum: there exists a unit vector
$\mathbf{v} \in S^{n-1}$ satisfying $\Lambda_f(\mathbf{x}) = \|\nabla f(\mathbf{x})\mathbf{v}\|^2$.
-/
theorem lambdaMax_attained {n : ℕ} [NeZero n]
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    ∃ v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      lambdaMax f x = ‖fderiv ℝ f x v‖ ^ 2 := by
  have hne := unitSphere_nonempty n
  have hcont : Continuous (fun v : EuclideanSpace ℝ (Fin n) ↦ ‖fderiv ℝ f x v‖ ^ 2) :=
    ((fderiv ℝ f x).continuous.norm).pow 2
  obtain ⟨v, hv, hv_max⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).exists_isMaxOn hne hcont.continuousOn
  refine ⟨v, hv, ?_⟩
  rw [lambdaMax_eq_sSup_unitSphere]
  refine le_antisymm ?_ (le_csSup ⟨‖fderiv ℝ f x v‖ ^ 2, forall_mem_image.mpr hv_max⟩ ⟨v, hv, rfl⟩)
  exact csSup_le (hne.image _) (forall_mem_image.mpr hv_max)

/-- Eigenvalue characterization matching `content.tex:125`: $\Lambda_f(\mathbf{x})$ is an
eigenvalue of $\Delta_0^T(\mathbf{x})$ with a nonzero eigenvector, and every real eigenvalue of
$\Delta_0^T(\mathbf{x})$ is at most $\Lambda_f(\mathbf{x})$. -/
theorem lambdaMax_isGreatest_eigenvalue {n : ℕ} [NeZero n]
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    (∃ u : EuclideanSpace ℝ (Fin n), u ≠ 0 ∧
        (cauchyGreenTensor f x).toEuclideanLin u = lambdaMax f x • u) ∧
      ∀ (μ : ℝ) (u : EuclideanSpace ℝ (Fin n)), u ≠ 0 →
        (cauchyGreenTensor f x).toEuclideanLin u = μ • u → μ ≤ lambdaMax f x := by
  let hH := (posSemidef_cauchyGreenTensor f x).isHermitian
  let idx0 : Fin (Fintype.card (Fin n)) := ⟨0, by rw [Fintype.card_fin]; exact NeZero.pos n⟩
  let i₀ : Fin n := Fintype.equivOfCardEq (by simp) idx0
  refine ⟨⟨hH.eigenvectorBasis i₀, ?_, ?_⟩, fun μ u hu heig ↦ ?_⟩
  · intro h0
    have h1 := hH.eigenvectorBasis.orthonormal.1 i₀
    simp [h0] at h1
  · rw [hH.toEuclideanLin_eigenvectorBasis i₀,
      hH.eigenvalues_apply_equivOfCardEq idx0, lambdaMax_def]
    simp [idx0]
  · have hinner : ⟪u, (cauchyGreenTensor f x).toEuclideanLin u⟫_ℝ = μ * ‖u‖ ^ 2 := by
      rw [heig, inner_smul_right, real_inner_self_eq_norm_sq]
    have hnorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have hle : μ * ‖u‖ ^ 2 ≤ lambdaMax f x * ‖u‖ ^ 2 := by
      rw [← hinner, inner_cauchyGreenTensor_eq, lambdaMax_eq_opNorm_sq]
      calc ‖fderiv ℝ f x u‖ ^ 2
        _ ≤ (‖fderiv ℝ f x‖ * ‖u‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (ContinuousLinearMap.le_opNorm _ u) 2
        _ = ‖fderiv ℝ f x‖ ^ 2 * ‖u‖ ^ 2 := by ring
    exact le_of_mul_le_mul_right hle (sq_pos_of_pos hnorm_pos)

end VariationalLambdaMax

/-! ### 2. Continuity of $\Lambda_f$ (Lemma 1) -/

section Lemma1

private theorem lambdaMax_sub_le_of_bound {n : ℕ} [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x y : EuclideanSpace ℝ (Fin n)} {L : ℝ} (hL : 0 ≤ L)
    (hxL : ‖fderiv ℝ f x‖ ≤ L) (hyL : ‖fderiv ℝ f y‖ ≤ L) :
    lambdaMax f y - lambdaMax f x ≤ 2 * L * ‖fderiv ℝ f y - fderiv ℝ f x‖ := by
  rw [sub_le_iff_le_add', lambdaMax_eq_sSup_unitSphere f y]
  refine csSup_le ((unitSphere_nonempty n).image _) ?_
  rintro _ ⟨v, hv, rfl⟩
  rw [mem_sphere_zero_iff_norm] at hv
  have hvy : ‖fderiv ℝ f y v‖ ≤ L := by
    calc ‖fderiv ℝ f y v‖ ≤ ‖fderiv ℝ f y‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ v
      _ = ‖fderiv ℝ f y‖ := by rw [hv, mul_one]
      _ ≤ L := hyL
  have hvx : ‖fderiv ℝ f x v‖ ≤ L := by
    calc ‖fderiv ℝ f x v‖ ≤ ‖fderiv ℝ f x‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ v
      _ = ‖fderiv ℝ f x‖ := by rw [hv, mul_one]
      _ ≤ L := hxL
  have hdiff : |‖fderiv ℝ f y v‖ - ‖fderiv ℝ f x v‖| ≤ ‖fderiv ℝ f y - fderiv ℝ f x‖ := by
    calc |‖fderiv ℝ f y v‖ - ‖fderiv ℝ f x v‖|
      _ ≤ ‖fderiv ℝ f y v - fderiv ℝ f x v‖ := abs_norm_sub_norm_le _ _
      _ = ‖(fderiv ℝ f y - fderiv ℝ f x) v‖ := rfl
      _ ≤ ‖fderiv ℝ f y - fderiv ℝ f x‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ v
      _ = ‖fderiv ℝ f y - fderiv ℝ f x‖ := by rw [hv, mul_one]
  have hprod : ‖fderiv ℝ f y v‖ ^ 2 - ‖fderiv ℝ f x v‖ ^ 2 ≤
      2 * L * ‖fderiv ℝ f y - fderiv ℝ f x‖ := by
    calc ‖fderiv ℝ f y v‖ ^ 2 - ‖fderiv ℝ f x v‖ ^ 2
      _ = (‖fderiv ℝ f y v‖ + ‖fderiv ℝ f x v‖) * (‖fderiv ℝ f y v‖ - ‖fderiv ℝ f x v‖) := by
          ring
      _ ≤ (‖fderiv ℝ f y v‖ + ‖fderiv ℝ f x v‖) * |‖fderiv ℝ f y v‖ - ‖fderiv ℝ f x v‖| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
      _ ≤ (2 * L) * ‖fderiv ℝ f y - fderiv ℝ f x‖ :=
          mul_le_mul (by linarith) hdiff (abs_nonneg _) (by positivity)
  have hx_le : ‖fderiv ℝ f x v‖ ^ 2 ≤ lambdaMax f x := by
    rw [lambdaMax_eq_sSup_unitSphere]
    refine le_csSup ⟨L ^ 2, ?_⟩ ⟨v, (mem_sphere_zero_iff_norm).mpr hv, rfl⟩
    rintro _ ⟨w, hw, rfl⟩
    rw [mem_sphere_zero_iff_norm] at hw
    have hwL : ‖fderiv ℝ f x w‖ ≤ L := by
      calc ‖fderiv ℝ f x w‖ ≤ ‖fderiv ℝ f x‖ * ‖w‖ := ContinuousLinearMap.le_opNorm _ w
        _ ≤ L := by rw [hw, mul_one]; exact hxL
    exact pow_le_pow_left₀ (norm_nonneg _) hwL 2
  linarith

/-- Quantitative two-sided Lipschitz-type bound from Lemma 1 (`content.tex:135-144`):
if $\|\nabla f(\mathbf{z})\| \le L$ for all $\mathbf{z} \in s$, then
$|\Lambda_f(\mathbf{y}) - \Lambda_f(\mathbf{x})| \le
2L \|\nabla f(\mathbf{y}) - \nabla f(\mathbf{x})\|$
for all $\mathbf{x}, \mathbf{y} \in s$. -/
theorem abs_lambdaMax_sub_le {n : ℕ} [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {s : Set (EuclideanSpace ℝ (Fin n))} {L : ℝ} (hL : 0 ≤ L)
    (hfL : ∀ z ∈ s, ‖fderiv ℝ f z‖ ≤ L)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ s) (hy : y ∈ s) :
    |lambdaMax f y - lambdaMax f x| ≤ 2 * L * ‖fderiv ℝ f y - fderiv ℝ f x‖ := by
  refine abs_le.mpr ⟨?_, ?_⟩
  · have hyx := lambdaMax_sub_le_of_bound hL (hfL y hy) (hfL x hx)
    rw [norm_sub_rev] at hyx
    linarith
  · exact lambdaMax_sub_le_of_bound hL (hfL x hx) (hfL y hy)

/-- **Lemma 1** (`\label{lem:1}`, `content.tex:128-144`): if $\nabla f$ is continuous on
$\Omega$, then $\Lambda_f$ is continuous on $\Omega$. -/
theorem continuousOn_lambdaMax {n : ℕ} [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hf : ContinuousOn (fderiv ℝ f) Ω) :
    ContinuousOn (lambdaMax f) Ω := by
  intro x hx
  have hwithin : ContinuousWithinAt (fderiv ℝ f) Ω x := hf x hx
  have hsub_tendsto :
      Tendsto (fun y ↦ fderiv ℝ f y - fderiv ℝ f x) (nhdsWithin x Ω) (nhds 0) := by
    simpa only [sub_self] using Filter.Tendsto.sub hwithin (tendsto_const_nhds (x := fderiv ℝ f x))
  have hnorm_tendsto :
      Tendsto (fun y ↦ ‖fderiv ℝ f y - fderiv ℝ f x‖) (nhdsWithin x Ω) (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp hsub_tendsto
  have hball : {y | ‖fderiv ℝ f y - fderiv ℝ f x‖ ≤ 1} ∈ nhdsWithin x Ω :=
    hnorm_tendsto (Iic_mem_nhds zero_lt_one)
  let U : Set (EuclideanSpace ℝ (Fin n)) := Ω ∩ {y | ‖fderiv ℝ f y - fderiv ℝ f x‖ ≤ 1}
  have hU_nhds : U ∈ nhdsWithin x Ω := inter_mem self_mem_nhdsWithin hball
  let L : ℝ := ‖fderiv ℝ f x‖ + 1
  have hL : 0 ≤ L := by positivity
  have hUL : ∀ z ∈ U, ‖fderiv ℝ f z‖ ≤ L := by
    intro z hz
    have h1 : ‖fderiv ℝ f z - fderiv ℝ f x‖ ≤ 1 := hz.2
    calc ‖fderiv ℝ f z‖
      _ = ‖(fderiv ℝ f z - fderiv ℝ f x) + fderiv ℝ f x‖ := by simp
      _ ≤ ‖fderiv ℝ f z - fderiv ℝ f x‖ + ‖fderiv ℝ f x‖ := norm_add_le _ _
      _ ≤ 1 + ‖fderiv ℝ f x‖ := add_le_add_left h1 _
      _ = L := add_comm _ _
  have hxU : x ∈ U := ⟨hx, by simp⟩
  have hmul_tendsto :
      Tendsto (fun y ↦ 2 * L * ‖fderiv ℝ f y - fderiv ℝ f x‖) (nhdsWithin x Ω) (nhds 0) := by
    simpa using hnorm_tendsto.const_mul (2 * L)
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hmul_tendsto
  filter_upwards [hU_nhds] with y hyU
  rw [Real.norm_eq_abs]
  exact abs_lambdaMax_sub_le hL hUL hxU hyU

/-- Corollary of Lemma 1: if $f \in C^1(\Omega)$ on an open set $\Omega$, then $\Lambda_f$ is
continuous on $\Omega$. -/
theorem continuousOn_lambdaMax_of_contDiffOn {n : ℕ} [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ 1 f Ω) :
    ContinuousOn (lambdaMax f) Ω :=
  continuousOn_lambdaMax (hf.continuousOn_fderiv_of_isOpen hΩ le_rfl)

/-- Domain minimum $\lambda_* = \inf_{\mathbf{x} \in \Omega} \Lambda_f(\mathbf{x})$
(`content.tex:148`). -/
@[expose] noncomputable def lambdaMin {n : ℕ} [NeZero n]
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Ω : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  sInf (lambdaMax f '' Ω)

/-- Definitional formula for `lambdaMin`. -/
theorem lambdaMin_def {n : ℕ} [NeZero n]
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    lambdaMin f Ω = sInf (lambdaMax f '' Ω) := rfl

/-- Nonnegativity $0 \le \lambda_*$ (`content.tex:148`). -/
theorem lambdaMin_nonneg {n : ℕ} [NeZero n]
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    0 ≤ lambdaMin f Ω := by
  refine Real.sInf_nonneg ?_
  rintro _ ⟨x, _, rfl⟩
  exact lambdaMax_nonneg f x

/-- On any nonempty compact domain $\Omega \subseteq \mathbb{R}^n$ where $\nabla f$ is continuous,
$\lambda_* = \min_{\mathbf{x} \in \Omega} \Lambda_f(\mathbf{x})$ is attained and satisfies
$0 \le \lambda_* \le \Lambda_f(\mathbf{x})$ for all $\mathbf{x} \in \Omega$
(`content.tex:148`). -/
theorem exists_eq_lambdaMin_and_le {n : ℕ} [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsCompact Ω) (hne : Ω.Nonempty)
    (hf : ContinuousOn (fderiv ℝ f) Ω) :
    (∃ x₀ ∈ Ω, lambdaMax f x₀ = lambdaMin f Ω) ∧
      ∀ x ∈ Ω, 0 ≤ lambdaMin f Ω ∧ lambdaMin f Ω ≤ lambdaMax f x := by
  obtain ⟨x₀, hx₀, hx₀_min⟩ := hΩ.exists_isMinOn hne (continuousOn_lambdaMax hf)
  have hmin_eq : lambdaMin f Ω = lambdaMax f x₀ := by
    rw [lambdaMin_def]
    refine le_antisymm (csInf_le ⟨0, ?_⟩ ⟨x₀, hx₀, rfl⟩) (le_csInf (hne.image _) ?_)
    · rintro _ ⟨y, _, rfl⟩; exact lambdaMax_nonneg f y
    · rintro _ ⟨y, hy, rfl⟩; exact hx₀_min hy
  refine ⟨⟨x₀, hx₀, hmin_eq.symm⟩, fun x hx ↦ ⟨lambdaMin_nonneg f Ω, ?_⟩⟩
  rw [hmin_eq]
  exact hx₀_min hx

/-- On a nonempty compact domain $\Omega \subseteq \mathbb{R}^n$ where $\nabla f$ is continuous
and $\Lambda_f(\mathbf{x}) > 0$ at every $\mathbf{x} \in \Omega$, the domain minimum satisfies
$0 < \lambda_* = \min_{\mathbf{x} \in \Omega} \Lambda_f(\mathbf{x})$ (`content.tex:148`). -/
theorem lambdaMin_pos_of_pos {n : ℕ} [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsCompact Ω) (hne : Ω.Nonempty)
    (hf : ContinuousOn (fderiv ℝ f) Ω) (hpos : ∀ x ∈ Ω, 0 < lambdaMax f x) :
    0 < lambdaMin f Ω := by
  obtain ⟨⟨x₀, hx₀, hx₀_eq⟩, _⟩ := exists_eq_lambdaMin_and_le hΩ hne hf
  rw [← hx₀_eq]
  exact hpos x₀ hx₀

end Lemma1

end Papers.arxiv_2401_09222
