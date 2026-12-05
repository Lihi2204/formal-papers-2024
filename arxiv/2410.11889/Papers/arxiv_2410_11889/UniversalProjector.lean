module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey V. Stasenko, Alexander N. Kirdin,
   "Preservation of dissipativity in dimensionality reduction", arXiv:2410.11889,
   https://arxiv.org/abs/2410.11889. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2410_11889.Defs
public import Papers.arxiv_2410_11889.LinearAndExtension

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Universal Thermodynamic Projector

This module formalizes Section 3.5 of Stasenko and Kirdin (`arXiv:2410.11889`):

## Main declarations

* `shahshahaniGrad`, `shahshahaniUnitNormal`, `shahshahaniSubspaceUnitNormal`: Shahshahani
  Riesz gradient $e_x = (\mathrm{Hes}_x H)^{-1} \nabla_x H$ and unit antigradient normals
  $\nu(x)$ and $\nu_W(x)$.
* `halfSpace_projection_eq` (**Lemma 1**, `\label{LemmaHalfSpaces}`, `\eqref{HalfSpaceProjection}`).
* `kernel_projection_eq` (**Lemma 2**, `\label{LemmaBorderProjection}`, `\eqref{BorderProjection}`).
* `universalThermodynamicProj`, `universalThermodynamicProj_on_orthSum`,
  `universal_thermodynamic_projector_preserves_dissipativity`,
  `universalThermodynamicProj_linear_unique`: **Theorem 5** (`\label{TheorFinalProjector}`,
  Eqs. `\eqref{Projector1}` and `\eqref{ProjectorFin}`).
* `lemma3_uniqueness_counterexample`: counterexample to Lemma 3 (`\label{Restriction}`) and
  unconditional uniqueness in Theorem 5.
-/

@[expose] public section

namespace Papers.arxiv_2410_11889

section UniversalProjector

open scoped Topology

variable {P E : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The Shahshahani gradient vector $e_x = (\mathrm{Hes}_x H)^{-1} \nabla_x H \in E$
(`Section 3.5`), the unique vector satisfying $\langle e_x \mid v \rangle_x = D_x H(v)$ for all
$v \in E$. -/
noncomputable def shahshahaniGrad {U : Set E} {H : E → ℝ}
    (hH : StronglyConvexLyapunov U H) {x : E} (hx : x ∈ U) : E :=
  (LinearEquiv.ofBijective (shahshahaniHessianOp H x)
    ⟨shahshahaniHessianOp_injective hH hx,
     LinearMap.injective_iff_surjective.mp (shahshahaniHessianOp_injective hH hx)⟩).symm
    ((InnerProductSpace.toDual ℝ E).symm (fderiv ℝ H x))

theorem shahshahaniHessianOp_shahshahaniGrad {U : Set E} {H : E → ℝ}
    (hH : StronglyConvexLyapunov U H) {x : E} (hx : x ∈ U) :
    shahshahaniHessianOp H x (shahshahaniGrad hH hx) =
      (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ H x) := by
  unfold shahshahaniGrad
  let e := LinearEquiv.ofBijective (shahshahaniHessianOp H x)
    ⟨shahshahaniHessianOp_injective hH hx,
     LinearMap.injective_iff_surjective.mp (shahshahaniHessianOp_injective hH hx)⟩
  exact e.apply_symm_apply _

theorem shahshahaniInner_shahshahaniGrad {U : Set E} {H : E → ℝ}
    (hH : StronglyConvexLyapunov U H) {x : E} (hx : x ∈ U) (v : E) :
    shahshahaniInner H x (shahshahaniGrad hH hx) v = fderiv ℝ H x v := by
  rw [← shahshahaniHessianOp_inner, shahshahaniHessianOp_shahshahaniGrad hH hx,
    InnerProductSpace.toDual_symm_apply]

theorem shahshahaniGrad_ne_zero_of_fderiv_ne_zero {U : Set E} {H : E → ℝ}
    (hH : StronglyConvexLyapunov U H) {x : E} (hx : x ∈ U)
    (hf : fderiv ℝ H x ≠ 0) :
    shahshahaniGrad hH hx ≠ 0 := by
  intro h0
  apply hf
  ext v
  rw [← shahshahaniInner_shahshahaniGrad hH hx v, h0, shahshahaniInner_zero_left]
  simp

/-- Unit normal vector $\nu(x) = -\frac{e_x}{\sqrt{\langle e_x \mid e_x \rangle_x}}$ to
$L_0 = \ker D_x H$ in the Shahshahani inner product with antigradient orientation
$D_x H(\nu(x)) < 0$ (`Section 3.5`). -/
noncomputable def shahshahaniUnitNormal {U : Set E} {H : E → ℝ}
    (hH : StronglyConvexLyapunov U H) {x : E} (hx : x ∈ U) : E :=
  let e_x := shahshahaniGrad hH hx
  (-(Real.sqrt (shahshahaniInner H x e_x e_x))⁻¹) • e_x

theorem shahshahaniUnitNormal_inner_self {U : Set E} {H : E → ℝ}
    (hH : StronglyConvexLyapunov U H) {x : E} (hx : x ∈ U) (hf : fderiv ℝ H x ≠ 0) :
    shahshahaniInner H x (shahshahaniUnitNormal hH hx) (shahshahaniUnitNormal hH hx) = 1 := by
  have he_ne := shahshahaniGrad_ne_zero_of_fderiv_ne_zero hH hx hf
  have he_pos : 0 < shahshahaniInner H x (shahshahaniGrad hH hx) (shahshahaniGrad hH hx) :=
    shahshahaniInner_self_pos hH hx he_ne
  set r := Real.sqrt (shahshahaniInner H x (shahshahaniGrad hH hx) (shahshahaniGrad hH hx))
  have hsq : r ^ 2 = shahshahaniInner H x (shahshahaniGrad hH hx) (shahshahaniGrad hH hx) :=
    Real.sq_sqrt he_pos.le
  dsimp [shahshahaniUnitNormal]
  rw [shahshahaniInner_smul_left, shahshahaniInner_smul_right]
  calc (-r⁻¹) * ((-r⁻¹) * shahshahaniInner H x (shahshahaniGrad hH hx) (shahshahaniGrad hH hx))
      = (r ^ 2)⁻¹ * shahshahaniInner H x (shahshahaniGrad hH hx) (shahshahaniGrad hH hx) := by ring
    _ = 1 := by rw [hsq, inv_mul_cancel₀ he_pos.ne']

theorem shahshahaniUnitNormal_orth_ker {U : Set E} {H : E → ℝ}
    (hH : StronglyConvexLyapunov U H) {x : E} (hx : x ∈ U) {y : E}
    (hy : fderiv ℝ H x y = 0) :
    shahshahaniInner H x (shahshahaniUnitNormal hH hx) y = 0 := by
  dsimp [shahshahaniUnitNormal]
  rw [shahshahaniInner_smul_left, shahshahaniInner_shahshahaniGrad hH hx y, hy, mul_zero]

theorem fderiv_shahshahaniUnitNormal_neg {U : Set E} {H : E → ℝ}
    (hH : StronglyConvexLyapunov U H) {x : E} (hx : x ∈ U) (hf : fderiv ℝ H x ≠ 0) :
    fderiv ℝ H x (shahshahaniUnitNormal hH hx) < 0 := by
  have he_ne := shahshahaniGrad_ne_zero_of_fderiv_ne_zero hH hx hf
  have he_pos : 0 < shahshahaniInner H x (shahshahaniGrad hH hx) (shahshahaniGrad hH hx) :=
    shahshahaniInner_self_pos hH hx he_ne
  dsimp [shahshahaniUnitNormal]
  rw [map_smul, smul_eq_mul, ← shahshahaniInner_shahshahaniGrad hH hx]
  have hsqrt_pos : 0 <
      Real.sqrt (shahshahaniInner H x (shahshahaniGrad hH hx) (shahshahaniGrad hH hx)) :=
    Real.sqrt_pos.mpr he_pos
  exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (inv_pos.mpr hsqrt_pos)) he_pos

/-- Unit normal vector $\nu_W(x) \in W$ to $W_0 = W \cap \ker D_x H$ inside $W$ in the
Shahshahani inner product, obtained by projecting $\nu(x)$ orthogonally onto $W$ and normalizing
so that $D_x H(\nu_W(x)) < 0$ (`Section 3.5`). -/
noncomputable def shahshahaniSubspaceUnitNormal {U : Set E} {H : E → ℝ}
    (hH : StronglyConvexLyapunov U H) {x : E} (hx : x ∈ U) (W : Submodule ℝ E) : E :=
  let e_W := shahshahaniOrthoProj hH hx W (shahshahaniGrad hH hx)
  (-(Real.sqrt (shahshahaniInner H x e_W e_W))⁻¹) • e_W

theorem shahshahaniSubspaceUnitNormal_mem {U : Set E} {H : E → ℝ}
    (hH : StronglyConvexLyapunov U H) {x : E} (hx : x ∈ U) (W : Submodule ℝ E) :
    shahshahaniSubspaceUnitNormal hH hx W ∈ W :=
  W.smul_mem _ (shahshahaniOrthoProj_apply_mem hH hx W _)

theorem shahshahaniInner_subspaceGrad_eq {U : Set E} {H : E → ℝ}
    (hH : StronglyConvexLyapunov U H) {x : E} (hx : x ∈ U) (W : Submodule ℝ E)
    {w : E} (hw : w ∈ W) :
    shahshahaniInner H x (shahshahaniOrthoProj hH hx W (shahshahaniGrad hH hx)) w =
      fderiv ℝ H x w := by
  rw [shahshahaniOrthoProj_isSelfAdjoint hH hx W,
    (shahshahaniOrthoProj_eq_self_iff hH hx W).mpr hw,
    shahshahaniInner_shahshahaniGrad hH hx w]

theorem shahshahaniSubspaceGrad_ne_zero {U : Set E} {H : E → ℝ}
    (hH : StronglyConvexLyapunov U H) {x : E} (hx : x ∈ U) {W : Submodule ℝ E}
    (htrans : ∃ w ∈ W, fderiv ℝ H x w ≠ 0) :
    shahshahaniOrthoProj hH hx W (shahshahaniGrad hH hx) ≠ 0 := by
  rcases htrans with ⟨w, hw, hw_ne⟩
  intro h0
  apply hw_ne
  rw [← shahshahaniInner_subspaceGrad_eq hH hx W hw, h0, shahshahaniInner_zero_left]

theorem shahshahaniSubspaceUnitNormal_inner_self {U : Set E} {H : E → ℝ}
    (hH : StronglyConvexLyapunov U H) {x : E} (hx : x ∈ U) {W : Submodule ℝ E}
    (htrans : ∃ w ∈ W, fderiv ℝ H x w ≠ 0) :
    shahshahaniInner H x (shahshahaniSubspaceUnitNormal hH hx W)
      (shahshahaniSubspaceUnitNormal hH hx W) = 1 := by
  have heW_ne := shahshahaniSubspaceGrad_ne_zero hH hx htrans
  set e_W := shahshahaniOrthoProj hH hx W (shahshahaniGrad hH hx)
  have heW_pos : 0 < shahshahaniInner H x e_W e_W :=
    shahshahaniInner_self_pos hH hx heW_ne
  set r := Real.sqrt (shahshahaniInner H x e_W e_W)
  have hsq : r ^ 2 = shahshahaniInner H x e_W e_W := Real.sq_sqrt heW_pos.le
  dsimp [shahshahaniSubspaceUnitNormal]
  rw [shahshahaniInner_smul_left, shahshahaniInner_smul_right]
  calc (-r⁻¹) * ((-r⁻¹) * shahshahaniInner H x e_W e_W)
      = (r ^ 2)⁻¹ * shahshahaniInner H x e_W e_W := by ring
    _ = 1 := by rw [hsq, inv_mul_cancel₀ heW_pos.ne']

theorem shahshahaniSubspaceUnitNormal_orth_ker {U : Set E} {H : E → ℝ}
    (hH : StronglyConvexLyapunov U H) {x : E} (hx : x ∈ U) (W : Submodule ℝ E)
    {w : E} (hw : w ∈ W) (hker : fderiv ℝ H x w = 0) :
    shahshahaniInner H x (shahshahaniSubspaceUnitNormal hH hx W) w = 0 := by
  dsimp [shahshahaniSubspaceUnitNormal]
  rw [shahshahaniInner_smul_left, shahshahaniInner_subspaceGrad_eq hH hx W hw, hker, mul_zero]

theorem fderiv_shahshahaniSubspaceUnitNormal_neg {U : Set E} {H : E → ℝ}
    (hH : StronglyConvexLyapunov U H) {x : E} (hx : x ∈ U) {W : Submodule ℝ E}
    (htrans : ∃ w ∈ W, fderiv ℝ H x w ≠ 0) :
    fderiv ℝ H x (shahshahaniSubspaceUnitNormal hH hx W) < 0 := by
  have heW_ne := shahshahaniSubspaceGrad_ne_zero hH hx htrans
  have heW_pos : 0 < shahshahaniInner H x
      (shahshahaniOrthoProj hH hx W (shahshahaniGrad hH hx))
      (shahshahaniOrthoProj hH hx W (shahshahaniGrad hH hx)) :=
    shahshahaniInner_self_pos hH hx heW_ne
  have heW_mem : shahshahaniOrthoProj hH hx W (shahshahaniGrad hH hx) ∈ W :=
    shahshahaniOrthoProj_apply_mem hH hx W _
  dsimp [shahshahaniSubspaceUnitNormal]
  rw [map_smul, smul_eq_mul, ← shahshahaniInner_subspaceGrad_eq hH hx W heW_mem]
  have hsqrt_pos : 0 < Real.sqrt _ := Real.sqrt_pos.mpr heW_pos
  exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (inv_pos.mpr hsqrt_pos)) heW_pos

omit [FiniteDimensional ℝ P] in
/-- **Lemma 1 (`\label{LemmaHalfSpaces}`, `\eqref{HalfSpaceProjection}`)**: Under the
transversality condition $T_{F(p_0)} M \not\subseteq \ker D_{F(p_0)} H$, any
dissipativity-preserving linear projector $\mathcal{P}_{p_0} : E \to T_{F(p_0)} M$ maps the
closed dissipative half-space $\{Q \in E \mid D_{F(p_0)} H(Q) \le 0\}$ onto
$\{V \in T_{F(p_0)} M \mid D_{F(p_0)} H(V) \le 0\}$. -/
theorem halfSpace_projection_eq {U : Set E} {H : E → ℝ}
    (hH : StronglyConvexLyapunov U H) (F : ImmersedAnsatzChart (P := P) U)
    {p₀ : P} (hp₀ : p₀ ∈ F.domain)
    (htrans : ∃ w ∈ chartTangentSpace F p₀, fderiv ℝ H (F.map p₀) w ≠ 0)
    {P_op : E →ₗ[ℝ] E} (hP_proj : IsLinearProjectorOnto (chartTangentSpace F p₀) P_op)
    (hP_pres : PreservesDissipativityAt U H P_op (F.map p₀)) :
    P_op '' {Q : E | fderiv ℝ H (F.map p₀) Q ≤ 0} =
      {V : E | V ∈ chartTangentSpace F p₀ ∧ fderiv ℝ H (F.map p₀) V ≤ 0} := by
  set x₀ : E := F.map p₀
  have hx₀ : x₀ ∈ U := F.mapsTo hp₀
  have hstrict_imp : ∀ Q : E, fderiv ℝ H x₀ Q < 0 → fderiv ℝ H x₀ (P_op Q) ≤ 0 := by
    intro Q hQ_neg
    have hH_c2 : ContDiffAt ℝ 2 H x₀ := hH.contDiffOn.contDiffAt (hH.isOpen.mem_nhds hx₀)
    have hFH_cont : ContinuousAt (fderiv ℝ H) x₀ :=
      (ContDiffAt.fderiv_right hH_c2 (m := (1 : WithTop ℕ∞)) le_rfl).continuousAt
    have hcont : ContinuousAt (fun y ↦ fderiv ℝ H y Q) x₀ := hFH_cont.clm_apply continuousAt_const
    have hx₀_nhds : U ∈ 𝓝 x₀ := hH.isOpen.mem_nhds hx₀
    have hev : ∀ᶠ y in 𝓝 x₀, fderiv ℝ H y Q < 0 ∧ y ∈ U :=
      (hcont.eventually_lt continuousAt_const hQ_neg).and hx₀_nhds
    rw [Metric.eventually_nhds_iff] at hev
    obtain ⟨r, hr_pos, hr_prop⟩ := hev
    obtain ⟨Q_ext, hQ_c1, hQ_diss, hQ_eq⟩ :=
      extend_dissipative_vectorField hH (isCompact_closedBall x₀ (r / 2)) Metric.isOpen_ball
        (Metric.closedBall_subset_ball (half_lt_self hr_pos))
        (fun y hy ↦ (hr_prop hy).2)
        contDiffOn_const
        (fun y hy ↦ (hr_prop hy).1.le)
    have hQx : Q_ext x₀ = Q := hQ_eq x₀ (Metric.mem_closedBall_self (half_pos hr_pos).le)
    have hd := hP_pres Q_ext hQ_c1 hQ_diss
    rwa [hQx] at hd
  rcases htrans with ⟨w_tr, _, hw_tr_ne⟩
  let Q_neg : E := if fderiv ℝ H x₀ w_tr < 0 then w_tr else -w_tr
  have hQ_neg : fderiv ℝ H x₀ Q_neg < 0 := by
    dsimp [Q_neg]
    split_ifs with hlt
    · exact hlt
    · rw [map_neg]
      have hgt : 0 < fderiv ℝ H x₀ w_tr := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hw_tr_ne)
      linarith
  ext V
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨Q, hQ_le, rfl⟩
    refine ⟨hP_proj.apply_mem Q, ?_⟩
    rcases lt_or_eq_of_le hQ_le with hQ_lt | hQ_eq0
    · exact hstrict_imp Q hQ_lt
    · by_contra hgt
      push Not at hgt
      have hlim : Filter.Tendsto
          (fun ε : ℝ ↦ fderiv ℝ H x₀ (P_op Q) + ε * fderiv ℝ H x₀ (P_op Q_neg))
          (𝓝 0) (𝓝 (fderiv ℝ H x₀ (P_op Q))) :=
        Continuous.tendsto'
          ((continuous_id.mul continuous_const).const_add (fderiv ℝ H x₀ (P_op Q))) 0
          (fderiv ℝ H x₀ (P_op Q)) (by simp)
      have hev_pos : ∀ᶠ ε : ℝ in 𝓝 0, 0 < fderiv ℝ H x₀ (P_op Q) + ε * fderiv ℝ H x₀ (P_op Q_neg) :=
        hlim.eventually (Ioi_mem_nhds hgt)
      rw [Metric.eventually_nhds_iff] at hev_pos
      obtain ⟨δ, hδ_pos, hδ_prop⟩ := hev_pos
      set ε : ℝ := δ / 2
      have hε_pos : 0 < ε := half_pos hδ_pos
      have hε_dist : dist ε 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]; exact half_lt_self hδ_pos
      have hlt_eps : fderiv ℝ H x₀ (Q + ε • Q_neg) < 0 := by
        rw [map_add, map_smul, smul_eq_mul, hQ_eq0, zero_add]
        exact mul_neg_of_pos_of_neg hε_pos hQ_neg
      have hle_eps := hstrict_imp (Q + ε • Q_neg) hlt_eps
      rw [map_add, map_add, map_smul, map_smul, smul_eq_mul] at hle_eps
      linarith [hδ_prop hε_dist]
  · rintro ⟨hV_mem, hV_le⟩
    exact ⟨V, hV_le, hP_proj.apply_eq_self hV_mem⟩

omit [FiniteDimensional ℝ P] in
/-- **Lemma 2 (`\label{LemmaBorderProjection}`, `\eqref{BorderProjection}`)**: Under the
transversality condition, $\mathcal{P}_{p_0}(\ker D_{F(p_0)} H) =
T_{F(p_0)} M \cap \ker D_{F(p_0)} H$. -/
theorem kernel_projection_eq {U : Set E} {H : E → ℝ}
    (hH : StronglyConvexLyapunov U H) (F : ImmersedAnsatzChart (P := P) U)
    {p₀ : P} (hp₀ : p₀ ∈ F.domain)
    (htrans : ∃ w ∈ chartTangentSpace F p₀, fderiv ℝ H (F.map p₀) w ≠ 0)
    {P_op : E →ₗ[ℝ] E} (hP_proj : IsLinearProjectorOnto (chartTangentSpace F p₀) P_op)
    (hP_pres : PreservesDissipativityAt U H P_op (F.map p₀)) :
    P_op '' {Q : E | fderiv ℝ H (F.map p₀) Q = 0} =
      {V : E | V ∈ chartTangentSpace F p₀ ∧ fderiv ℝ H (F.map p₀) V = 0} := by
  have hhalf := halfSpace_projection_eq hH F hp₀ htrans hP_proj hP_pres
  ext V
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨Q, hQ0, rfl⟩
    refine ⟨hP_proj.apply_mem Q, ?_⟩
    have h1 : P_op Q ∈ P_op '' {Q' : E | fderiv ℝ H (F.map p₀) Q' ≤ 0} :=
      ⟨Q, hQ0.le, rfl⟩
    have h2 : P_op (-Q) ∈ P_op '' {Q' : E | fderiv ℝ H (F.map p₀) Q' ≤ 0} :=
      ⟨-Q, by simp [hQ0], rfl⟩
    rw [hhalf] at h1 h2
    simp only [Set.mem_ofPred_eq, map_neg] at h1 h2
    linarith [h1.2, h2.2]
  · rintro ⟨hV_mem, hV0⟩
    exact ⟨V, hV0, hP_proj.apply_eq_self hV_mem⟩

omit [FiniteDimensional ℝ E] in
private lemma fderiv_ne_zero_of_transversal {H : E → ℝ} {x : E} {W : Submodule ℝ E}
    (htrans : ∃ w ∈ W, fderiv ℝ H x w ≠ 0) :
    fderiv ℝ H x ≠ 0 := by
  rcases htrans with ⟨w, _, hw⟩
  intro h0
  rw [h0] at hw
  exact hw rfl

private lemma shahshahaniOrthoProj_subspaceNormal_eq_zero {U : Set E} {H : E → ℝ}
    (hH : StronglyConvexLyapunov U H) {x : E} (hx : x ∈ U) (W : Submodule ℝ E) :
    shahshahaniOrthoProj hH hx (W ⊓ LinearMap.ker (fderiv ℝ H x).toLinearMap)
      (shahshahaniSubspaceUnitNormal hH hx W) = 0 := by
  set W₀ : Submodule ℝ E := W ⊓ LinearMap.ker (fderiv ℝ H x).toLinearMap
  have h1 := shahshahaniOrthoProj_inner_sub_eq_zero hH hx W₀
    (shahshahaniSubspaceUnitNormal hH hx W)
    (shahshahaniOrthoProj_apply_mem hH hx W₀ (shahshahaniSubspaceUnitNormal hH hx W))
  have horth : ∀ z ∈ W₀, shahshahaniInner H x (shahshahaniSubspaceUnitNormal hH hx W) z = 0 :=
    fun z hz ↦ shahshahaniSubspaceUnitNormal_orth_ker hH hx W hz.1 hz.2
  rw [shahshahaniInner_sub_left, horth _ (shahshahaniOrthoProj_apply_mem hH hx W₀ _),
    zero_sub, neg_eq_zero] at h1
  exact (shahshahaniInner_self_eq_zero_iff hH hx).mp h1

/-- **Universal thermodynamic projector (`Section 3.5`, Eqs. `\eqref{Projector1}` and
`\eqref{ProjectorFin}`)**: at a non-critical point $x \in U$ and a transversal subspace
$W \le E$,
$\mathcal{P}_x(Q) = \mathcal{P}_{W_0}^\perp(Q) +
  \frac{\langle Q \mid \nu \rangle_x}{\langle \nu_W \mid \nu \rangle_x} \nu_W$,
where $W_0 = W \cap \ker D_x H$, $\nu = \nu(x)$, and $\nu_W = \nu_W(x) \in W$. -/
noncomputable def universalThermodynamicProj {U : Set E} {H : E → ℝ}
    (hH : StronglyConvexLyapunov U H) {x : E} (hx : x ∈ U) (W : Submodule ℝ E) :
    E →ₗ[ℝ] E :=
  let L₀ : Submodule ℝ E := LinearMap.ker (fderiv ℝ H x).toLinearMap
  let W₀ : Submodule ℝ E := W ⊓ L₀
  let ν : E := shahshahaniUnitNormal hH hx
  let ν_W : E := shahshahaniSubspaceUnitNormal hH hx W
  { toFun := fun Q ↦
      shahshahaniOrthoProj hH hx W₀ Q +
        (shahshahaniInner H x Q ν / shahshahaniInner H x ν_W ν) • ν_W
    map_add' := fun Q₁ Q₂ ↦ by
      simp only [map_add, shahshahaniInner_add_left, add_div, add_smul]
      abel
    map_smul' := fun r Q ↦ by
      simp only [map_smul, shahshahaniInner_smul_left, mul_div_assoc, smul_add, RingHom.id_apply]
      rw [smul_smul] }

theorem shahshahaniInner_subspaceNormal_normal_pos {U : Set E} {H : E → ℝ}
    (hH : StronglyConvexLyapunov U H) {x : E} (hx : x ∈ U) {W : Submodule ℝ E}
    (htrans : ∃ w ∈ W, fderiv ℝ H x w ≠ 0) :
    0 < shahshahaniInner H x (shahshahaniSubspaceUnitNormal hH hx W)
      (shahshahaniUnitNormal hH hx) := by
  have hf_ne := fderiv_ne_zero_of_transversal htrans
  set ν := shahshahaniUnitNormal hH hx
  set ν_W := shahshahaniSubspaceUnitNormal hH hx W
  set e_x := shahshahaniGrad hH hx
  have hν_def : ν = (-(Real.sqrt (shahshahaniInner H x e_x e_x))⁻¹) • e_x := rfl
  conv_rhs =>
    rw [shahshahaniInner_symm hH hx ν_W ν, hν_def, shahshahaniInner_smul_left,
      shahshahaniInner_shahshahaniGrad hH hx ν_W]
  have he_ne := shahshahaniGrad_ne_zero_of_fderiv_ne_zero hH hx hf_ne
  have he_pos : 0 < shahshahaniInner H x e_x e_x := shahshahaniInner_self_pos hH hx he_ne
  have hsqrt_pos : 0 < Real.sqrt (shahshahaniInner H x e_x e_x) := Real.sqrt_pos.mpr he_pos
  have hf_νW_neg : fderiv ℝ H x ν_W < 0 := fderiv_shahshahaniSubspaceUnitNormal_neg hH hx htrans
  exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr (inv_pos.mpr hsqrt_pos)) hf_νW_neg

/-- **Orthogonal-sum action (`Eqs. \eqref{Projector1}` and `\eqref{ProjectorFin}`)**:
If $Q = Q_0 + Q_0^\perp + \zeta \nu$ with $Q_0 \in W_0$, $Q_0^\perp \in L_0 \cap W_0^{\perp_x}$,
and $\zeta \in \mathbb{R}$, then
$\mathcal{P}_x(Q_0 + Q_0^\perp + \zeta \nu) =
  Q_0 + \frac{\zeta \nu_W}{\langle \nu_W \mid \nu \rangle_x}$. -/
theorem universalThermodynamicProj_on_orthSum {U : Set E} {H : E → ℝ}
    (hH : StronglyConvexLyapunov U H) {x : E} (hx : x ∈ U) {W : Submodule ℝ E}
    (htrans : ∃ w ∈ W, fderiv ℝ H x w ≠ 0)
    {Q₀ Q₀_perp : E}
    (hQ₀ : Q₀ ∈ W ⊓ LinearMap.ker (fderiv ℝ H x).toLinearMap)
    (hQ₀_perp_ker : fderiv ℝ H x Q₀_perp = 0)
    (hQ₀_perp_orth : ∀ w ∈ W ⊓ LinearMap.ker (fderiv ℝ H x).toLinearMap,
      shahshahaniInner H x Q₀_perp w = 0)
    (ζ : ℝ) :
    universalThermodynamicProj hH hx W
        (Q₀ + Q₀_perp + ζ • shahshahaniUnitNormal hH hx) =
      Q₀ + (ζ / shahshahaniInner H x (shahshahaniSubspaceUnitNormal hH hx W)
        (shahshahaniUnitNormal hH hx)) • shahshahaniSubspaceUnitNormal hH hx W := by
  have hf_ne := fderiv_ne_zero_of_transversal htrans
  set W₀ : Submodule ℝ E := W ⊓ LinearMap.ker (fderiv ℝ H x).toLinearMap
  set ν : E := shahshahaniUnitNormal hH hx
  set ν_W : E := shahshahaniSubspaceUnitNormal hH hx W
  have hQ₀_ker : fderiv ℝ H x Q₀ = 0 := hQ₀.2
  have hν_orth_ker : ∀ y : E, fderiv ℝ H x y = 0 → shahshahaniInner H x y ν = 0 := by
    intro y hy
    rw [shahshahaniInner_symm hH hx y ν]
    exact shahshahaniUnitNormal_orth_ker hH hx hy
  have hν_orth_W₀ : ∀ w ∈ W₀, shahshahaniInner H x ν w = 0 := fun w hw ↦
    shahshahaniUnitNormal_orth_ker hH hx hw.2
  have hP_W₀_fix : shahshahaniOrthoProj hH hx W₀ Q₀ = Q₀ :=
    (shahshahaniOrthoProj_eq_self_iff hH hx W₀).mpr hQ₀
  have hP_W₀_perp : shahshahaniOrthoProj hH hx W₀ Q₀_perp = 0 := by
    have h1 := shahshahaniOrthoProj_inner_sub_eq_zero hH hx W₀ Q₀_perp
      (shahshahaniOrthoProj_apply_mem hH hx W₀ Q₀_perp)
    rw [shahshahaniInner_sub_left,
      hQ₀_perp_orth _ (shahshahaniOrthoProj_apply_mem hH hx W₀ Q₀_perp),
      zero_sub, neg_eq_zero] at h1
    exact (shahshahaniInner_self_eq_zero_iff hH hx).mp h1
  have hP_W₀_ν : shahshahaniOrthoProj hH hx W₀ ν = 0 := by
    have h1 := shahshahaniOrthoProj_inner_sub_eq_zero hH hx W₀ ν
      (shahshahaniOrthoProj_apply_mem hH hx W₀ ν)
    rw [shahshahaniInner_sub_left, hν_orth_W₀ _ (shahshahaniOrthoProj_apply_mem hH hx W₀ ν),
      zero_sub, neg_eq_zero] at h1
    exact (shahshahaniInner_self_eq_zero_iff hH hx).mp h1
  unfold universalThermodynamicProj
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [map_add, map_add, map_smul, hP_W₀_fix, hP_W₀_perp, hP_W₀_ν, smul_zero, add_zero, add_zero,
    shahshahaniInner_add_left, shahshahaniInner_add_left, shahshahaniInner_smul_left,
    hν_orth_ker Q₀ hQ₀_ker, hν_orth_ker Q₀_perp hQ₀_perp_ker,
    shahshahaniUnitNormal_inner_self hH hx hf_ne, mul_one, zero_add, zero_add]

theorem universalThermodynamicProj_isLinearProjectorOnto {U : Set E} {H : E → ℝ}
    (hH : StronglyConvexLyapunov U H) {x : E} (hx : x ∈ U) {W : Submodule ℝ E}
    (htrans : ∃ w ∈ W, fderiv ℝ H x w ≠ 0) :
    IsLinearProjectorOnto W (universalThermodynamicProj hH hx W) := by
  set W₀ : Submodule ℝ E := W ⊓ LinearMap.ker (fderiv ℝ H x).toLinearMap
  set ν : E := shahshahaniUnitNormal hH hx
  set ν_W : E := shahshahaniSubspaceUnitNormal hH hx W
  have hinner_pos := shahshahaniInner_subspaceNormal_normal_pos hH hx htrans
  rw [isLinearProjectorOnto_iff]
  refine ⟨fun Q ↦ ?_, fun w hw ↦ ?_⟩
  · dsimp [universalThermodynamicProj]
    exact W.add_mem (shahshahaniOrthoProj_apply_mem hH hx W₀ Q).1
      (W.smul_mem _ (shahshahaniSubspaceUnitNormal_mem hH hx W))
  · by_cases hw0 : fderiv ℝ H x w = 0
    · have hw_W₀ : w ∈ W₀ := ⟨hw, hw0⟩
      dsimp [universalThermodynamicProj]
      rw [(shahshahaniOrthoProj_eq_self_iff hH hx W₀).mpr hw_W₀,
        shahshahaniInner_symm hH hx w ν, shahshahaniUnitNormal_orth_ker hH hx hw0,
        zero_div, zero_smul, add_zero]
    · have hf_νW_ne : fderiv ℝ H x ν_W ≠ 0 :=
        (fderiv_shahshahaniSubspaceUnitNormal_neg hH hx htrans).ne
      let α : ℝ := fderiv ℝ H x w / fderiv ℝ H x ν_W
      let w₀ : E := w - α • ν_W
      have hw₀_ker : fderiv ℝ H x w₀ = 0 := by
        dsimp [w₀, α]
        rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hf_νW_ne, sub_self]
      have hw₀_W₀ : w₀ ∈ W₀ :=
        ⟨W.sub_mem hw (W.smul_mem _ (shahshahaniSubspaceUnitNormal_mem hH hx W)), hw₀_ker⟩
      have hw_eq : w = w₀ + α • ν_W := by dsimp [w₀]; module
      have hν_orth_w₀ : shahshahaniInner H x w₀ ν = 0 := by
        rw [shahshahaniInner_symm hH hx w₀ ν]
        exact shahshahaniUnitNormal_orth_ker hH hx hw₀_ker
      dsimp [universalThermodynamicProj]
      rw [hw_eq, map_add, map_smul,
        (shahshahaniOrthoProj_eq_self_iff hH hx W₀).mpr hw₀_W₀,
        shahshahaniInner_add_left, shahshahaniInner_smul_left, hν_orth_w₀, zero_add,
        mul_div_cancel_right₀ _ hinner_pos.ne',
        shahshahaniOrthoProj_subspaceNormal_eq_zero hH hx W, smul_zero, add_zero]

/-- `universalThermodynamicProj` preserves the exact dissipation value $D_x H(\mathcal{P}_x Q) =
D_x H(Q)$ (`Section 3.5`, line 425), hence preserves dissipativity (`PreservesDissipativityAt`). -/
theorem universalThermodynamicProj_preserves_fderiv {U : Set E} {H : E → ℝ}
    (hH : StronglyConvexLyapunov U H) {x : E} (hx : x ∈ U) {W : Submodule ℝ E}
    (htrans : ∃ w ∈ W, fderiv ℝ H x w ≠ 0) (Q : E) :
    fderiv ℝ H x (universalThermodynamicProj hH hx W Q) = fderiv ℝ H x Q := by
  have hf_ne := fderiv_ne_zero_of_transversal htrans
  set W₀ : Submodule ℝ E := W ⊓ LinearMap.ker (fderiv ℝ H x).toLinearMap
  set ν : E := shahshahaniUnitNormal hH hx
  set ν_W : E := shahshahaniSubspaceUnitNormal hH hx W
  have hinner_pos := shahshahaniInner_subspaceNormal_normal_pos hH hx htrans
  have hf_ν_ne : fderiv ℝ H x ν ≠ 0 := (fderiv_shahshahaniUnitNormal_neg hH hx hf_ne).ne
  have hf_W₀ : fderiv ℝ H x (shahshahaniOrthoProj hH hx W₀ Q) = 0 :=
    (shahshahaniOrthoProj_apply_mem hH hx W₀ Q).2
  have hν_W_decomp : fderiv ℝ H x ν_W = shahshahaniInner H x ν_W ν * fderiv ℝ H x ν := by
    let u : E := ν_W - shahshahaniInner H x ν_W ν • ν
    have hu_orth : shahshahaniInner H x u ν = 0 := by
      dsimp [u]
      rw [shahshahaniInner_sub_left, shahshahaniInner_smul_left,
        shahshahaniUnitNormal_inner_self hH hx hf_ne, mul_one, sub_self]
    have hu_ker : fderiv ℝ H x u = 0 := by
      set e_x := shahshahaniGrad hH hx
      have he_ne := shahshahaniGrad_ne_zero_of_fderiv_ne_zero hH hx hf_ne
      have he_pos : 0 < shahshahaniInner H x e_x e_x := shahshahaniInner_self_pos hH hx he_ne
      have hsqrt_ne : Real.sqrt (shahshahaniInner H x e_x e_x) ≠ 0 :=
        (Real.sqrt_pos.mpr he_pos).ne'
      rw [← shahshahaniInner_shahshahaniGrad hH hx u, shahshahaniInner_symm hH hx e_x u]
      have hν_eq : e_x = (-Real.sqrt (shahshahaniInner H x e_x e_x)) • ν := by
        dsimp [ν, shahshahaniUnitNormal]
        rw [smul_smul]
        have hmul : (-Real.sqrt (shahshahaniInner H x e_x e_x)) *
            (-(Real.sqrt (shahshahaniInner H x e_x e_x))⁻¹) = 1 := by
          field_simp [hsqrt_ne]
        rw [hmul, one_smul]
      conv_lhs => rw [hν_eq]
      rw [shahshahaniInner_smul_right, hu_orth, mul_zero]
    have hsub : fderiv ℝ H x ν_W - shahshahaniInner H x ν_W ν * fderiv ℝ H x ν = 0 := by
      simpa [u, map_sub, map_smul, smul_eq_mul] using hu_ker
    linarith
  have hQ_decomp : fderiv ℝ H x Q = shahshahaniInner H x Q ν * fderiv ℝ H x ν := by
    let u : E := Q - shahshahaniInner H x Q ν • ν
    have hu_orth : shahshahaniInner H x u ν = 0 := by
      dsimp [u]
      rw [shahshahaniInner_sub_left, shahshahaniInner_smul_left,
        shahshahaniUnitNormal_inner_self hH hx hf_ne, mul_one, sub_self]
    have hu_ker : fderiv ℝ H x u = 0 := by
      set e_x := shahshahaniGrad hH hx
      have he_ne := shahshahaniGrad_ne_zero_of_fderiv_ne_zero hH hx hf_ne
      have he_pos : 0 < shahshahaniInner H x e_x e_x := shahshahaniInner_self_pos hH hx he_ne
      have hsqrt_ne : Real.sqrt (shahshahaniInner H x e_x e_x) ≠ 0 :=
        (Real.sqrt_pos.mpr he_pos).ne'
      rw [← shahshahaniInner_shahshahaniGrad hH hx u, shahshahaniInner_symm hH hx e_x u]
      have hν_eq : e_x = (-Real.sqrt (shahshahaniInner H x e_x e_x)) • ν := by
        dsimp [ν, shahshahaniUnitNormal]
        rw [smul_smul]
        have hmul : (-Real.sqrt (shahshahaniInner H x e_x e_x)) *
            (-(Real.sqrt (shahshahaniInner H x e_x e_x))⁻¹) = 1 := by
          field_simp [hsqrt_ne]
        rw [hmul, one_smul]
      conv_lhs => rw [hν_eq]
      rw [shahshahaniInner_smul_right, hu_orth, mul_zero]
    have hsub : fderiv ℝ H x Q - shahshahaniInner H x Q ν * fderiv ℝ H x ν = 0 := by
      simpa [u, map_sub, map_smul, smul_eq_mul] using hu_ker
    linarith
  unfold universalThermodynamicProj
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [map_add, hf_W₀, zero_add, map_smul, smul_eq_mul, hν_W_decomp, hQ_decomp]
  field_simp [hinner_pos.ne']
  dsimp only [ν, ν_W]
  ring

theorem universalThermodynamicProj_preserves_dissipativity {U : Set E} {H : E → ℝ}
    (hH : StronglyConvexLyapunov U H) {x : E} (hx : x ∈ U) {W : Submodule ℝ E}
    (htrans : ∃ w ∈ W, fderiv ℝ H x w ≠ 0) :
    PreservesDissipativityAt U H (universalThermodynamicProj hH hx W) x := by
  intro Q _ hQ_diss
  rw [universalThermodynamicProj_preserves_fderiv hH hx htrans (Q x)]
  exact hQ_diss x hx

/-- **Linear uniqueness (`Section 3.5`, Eqs. `\eqref{Projector1}`–`\eqref{ProjectorFin}`)**:
Any linear projector $P : E \to W$ mapping $\ker D_x H$ into $\ker D_x H$ and acting on
$\ker D_x H$ as the Shahshahani orthogonal projector onto $W_0 = W \cap \ker D_x H$ coincides
identically with `universalThermodynamicProj`. -/
theorem universalThermodynamicProj_linear_unique {U : Set E} {H : E → ℝ}
    (hH : StronglyConvexLyapunov U H) {x : E} (hx : x ∈ U) {W : Submodule ℝ E}
    (htrans : ∃ w ∈ W, fderiv ℝ H x w ≠ 0)
    {P_op : E →ₗ[ℝ] E} (hP_proj : IsLinearProjectorOnto W P_op)
    (hP_ker : ∀ y : E, fderiv ℝ H x y = 0 →
      P_op y = shahshahaniOrthoProj hH hx (W ⊓ LinearMap.ker (fderiv ℝ H x).toLinearMap) y) :
    P_op = universalThermodynamicProj hH hx W := by
  set L₀ : Submodule ℝ E := LinearMap.ker (fderiv ℝ H x).toLinearMap
  set W₀ : Submodule ℝ E := W ⊓ L₀
  set ν : E := shahshahaniUnitNormal hH hx
  set ν_W : E := shahshahaniSubspaceUnitNormal hH hx W
  have hf_ne : fderiv ℝ H x ≠ 0 := by
    rcases htrans with ⟨w, _, hw⟩
    intro h0; rw [h0] at hw; exact hw rfl
  have hinner_pos := shahshahaniInner_subspaceNormal_normal_pos hH hx htrans
  have hν_W_parallel : ν_W - shahshahaniInner H x ν_W ν • ν ∈ L₀ := by
    change fderiv ℝ H x (ν_W - shahshahaniInner H x ν_W ν • ν) = 0
    set e_x := shahshahaniGrad hH hx
    have he_ne := shahshahaniGrad_ne_zero_of_fderiv_ne_zero hH hx hf_ne
    have he_pos : 0 < shahshahaniInner H x e_x e_x := shahshahaniInner_self_pos hH hx he_ne
    have hsqrt_ne : Real.sqrt (shahshahaniInner H x e_x e_x) ≠ 0 :=
      (Real.sqrt_pos.mpr he_pos).ne'
    have hν_eq : e_x = (-Real.sqrt (shahshahaniInner H x e_x e_x)) • ν := by
      dsimp [ν, shahshahaniUnitNormal]
      rw [smul_smul]
      have hmul : (-Real.sqrt (shahshahaniInner H x e_x e_x)) *
          (-(Real.sqrt (shahshahaniInner H x e_x e_x))⁻¹) = 1 := by
        field_simp [hsqrt_ne]
      rw [hmul, one_smul]
    have horth : shahshahaniInner H x (ν_W - shahshahaniInner H x ν_W ν • ν) ν = 0 := by
      rw [shahshahaniInner_sub_left, shahshahaniInner_smul_left,
        shahshahaniUnitNormal_inner_self hH hx hf_ne, mul_one, sub_self]
    rw [← shahshahaniInner_shahshahaniGrad hH hx, shahshahaniInner_symm hH hx e_x _]
    conv_lhs => rw [hν_eq]
    rw [shahshahaniInner_smul_right, horth, mul_zero]
  have hP_W₀_par : shahshahaniOrthoProj hH hx W₀ (ν_W - shahshahaniInner H x ν_W ν • ν) = 0 := by
    have h1 := shahshahaniOrthoProj_inner_sub_eq_zero hH hx W₀
      (ν_W - shahshahaniInner H x ν_W ν • ν)
      (shahshahaniOrthoProj_apply_mem hH hx W₀ (ν_W - shahshahaniInner H x ν_W ν • ν))
    have horth : ∀ z ∈ W₀, shahshahaniInner H x (ν_W - shahshahaniInner H x ν_W ν • ν) z = 0 := by
      intro z hz
      rw [shahshahaniInner_sub_left, shahshahaniInner_smul_left,
        shahshahaniSubspaceUnitNormal_orth_ker hH hx W hz.1 hz.2,
        shahshahaniUnitNormal_orth_ker hH hx hz.2, mul_zero, sub_zero]
    rw [shahshahaniInner_sub_left,
      horth _ (shahshahaniOrthoProj_apply_mem hH hx W₀ (ν_W - shahshahaniInner H x ν_W ν • ν)),
      zero_sub, neg_eq_zero] at h1
    exact (shahshahaniInner_self_eq_zero_iff hH hx).mp h1
  have hP_ν : P_op ν = (shahshahaniInner H x ν_W ν)⁻¹ • ν_W := by
    have hpar := hP_ker _ hν_W_parallel
    rw [hP_W₀_par, map_sub, map_smul,
      hP_proj.apply_eq_self (shahshahaniSubspaceUnitNormal_mem hH hx W), sub_eq_zero] at hpar
    have hsmul := congrArg (fun z : E ↦ (shahshahaniInner H x ν_W ν)⁻¹ • z) hpar.symm
    rw [smul_smul, inv_mul_cancel₀ hinner_pos.ne', one_smul] at hsmul
    exact hsmul
  ext Q
  let Q_ker : E := Q - shahshahaniInner H x Q ν • ν
  have hQ_ker : fderiv ℝ H x Q_ker = 0 := by
    change fderiv ℝ H x (Q - shahshahaniInner H x Q ν • ν) = 0
    set e_x := shahshahaniGrad hH hx
    have he_ne := shahshahaniGrad_ne_zero_of_fderiv_ne_zero hH hx hf_ne
    have he_pos : 0 < shahshahaniInner H x e_x e_x := shahshahaniInner_self_pos hH hx he_ne
    have hsqrt_ne : Real.sqrt (shahshahaniInner H x e_x e_x) ≠ 0 :=
      (Real.sqrt_pos.mpr he_pos).ne'
    have hν_eq : e_x = (-Real.sqrt (shahshahaniInner H x e_x e_x)) • ν := by
      dsimp [ν, shahshahaniUnitNormal]
      rw [smul_smul]
      have hmul : (-Real.sqrt (shahshahaniInner H x e_x e_x)) *
          (-(Real.sqrt (shahshahaniInner H x e_x e_x))⁻¹) = 1 := by
        field_simp [hsqrt_ne]
      rw [hmul, one_smul]
    have horth : shahshahaniInner H x (Q - shahshahaniInner H x Q ν • ν) ν = 0 := by
      rw [shahshahaniInner_sub_left, shahshahaniInner_smul_left,
        shahshahaniUnitNormal_inner_self hH hx hf_ne, mul_one, sub_self]
    rw [← shahshahaniInner_shahshahaniGrad hH hx, shahshahaniInner_symm hH hx e_x _]
    conv_lhs => rw [hν_eq]
    rw [shahshahaniInner_smul_right, horth, mul_zero]
  have hQ_eq : Q = Q_ker + shahshahaniInner H x Q ν • ν := by dsimp [Q_ker]; module
  have hP_W₀_ν : shahshahaniOrthoProj hH hx W₀ ν = 0 := by
    have h1 := shahshahaniOrthoProj_inner_sub_eq_zero hH hx W₀ ν
      (shahshahaniOrthoProj_apply_mem hH hx W₀ ν)
    have horth : ∀ z ∈ W₀, shahshahaniInner H x ν z = 0 := fun z hz ↦
      shahshahaniUnitNormal_orth_ker hH hx hz.2
    rw [shahshahaniInner_sub_left, horth _ (shahshahaniOrthoProj_apply_mem hH hx W₀ ν),
      zero_sub, neg_eq_zero] at h1
    exact (shahshahaniInner_self_eq_zero_iff hH hx).mp h1
  unfold universalThermodynamicProj
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  conv_lhs => rw [hQ_eq]
  conv_rhs => arg 1; rw [hQ_eq]
  rw [map_add, map_smul, hP_ker Q_ker hQ_ker, hP_ν,
    map_add, map_smul, hP_W₀_ν, smul_zero, add_zero, smul_smul, div_eq_mul_inv]

omit [FiniteDimensional ℝ P] in
/-- **Theorem 5 (`\label{TheorFinalProjector}`, existence & dissipativity preservation)**:
Along any immersed ansatz chart $F : B_m \to U$, at every transversal point $p_0 \in B_m$
($T_{F(p_0)} M \not\subseteq \ker D_{F(p_0)} H$), the universal thermodynamic projector
`universalThermodynamicProj` is a linear projector onto $T_{F(p_0)} M$ that preserves the
exact dissipation rate $D_{F(p_0)} H(\mathcal{P}_{p_0} Q) = D_{F(p_0)} H(Q)$ and preserves
dissipativity (`PreservesDissipativityAt`) for every $C^1$ dissipative vector field on $U$. -/
theorem universal_thermodynamic_projector_preserves_dissipativity {U : Set E} {H : E → ℝ}
    (hH : StronglyConvexLyapunov U H) (F : ImmersedAnsatzChart (P := P) U)
    {p₀ : P} (hp₀ : p₀ ∈ F.domain)
    (htrans : ∃ w ∈ chartTangentSpace F p₀, fderiv ℝ H (F.map p₀) w ≠ 0) :
    IsLinearProjectorOnto (chartTangentSpace F p₀)
      (universalThermodynamicProj hH (F.mapsTo hp₀) (chartTangentSpace F p₀)) ∧
    (∀ Q : E, fderiv ℝ H (F.map p₀)
      (universalThermodynamicProj hH (F.mapsTo hp₀) (chartTangentSpace F p₀) Q) =
      fderiv ℝ H (F.map p₀) Q) ∧
    PreservesDissipativityAt U H
      (universalThermodynamicProj hH (F.mapsTo hp₀) (chartTangentSpace F p₀)) (F.map p₀) :=
  ⟨universalThermodynamicProj_isLinearProjectorOnto hH (F.mapsTo hp₀) htrans,
   universalThermodynamicProj_preserves_fderiv hH (F.mapsTo hp₀) htrans,
   universalThermodynamicProj_preserves_dissipativity hH (F.mapsTo hp₀) htrans⟩

/-- **Counterexample to Lemma 3 (`\label{Restriction}`) and unconditional uniqueness in
Theorem 5 (`\label{TheorFinalProjector}`)**:
On $U = \{x \in \mathbb{R}^3 \mid x_0 > 0\}$ with $H(x) = \frac{1}{2}\|x\|^2$ and the
2-dimensional planar ansatz chart $F(p_1, p_2) = (p_1, p_2, 0)$ at $p_0 = (1, 0)$, the smooth
projector field $\mathcal{P}_{(p_1, p_2, 0)}(v_1, v_2, v_3) = (v_1 - (p_2/p_1) v_3, v_2 + v_3, 0)$
maps onto $T_{F(p)} M$ and preserves dissipativity of every $C^1$ dissipative vector field on $U$,
yet its restriction to $\ker D_{F(p_0)} H = \mathrm{span}\{e_1, e_2\}$ sends $e_2 \mapsto e_1$
rather than $0$ (not the Shahshahani orthogonal projector onto
$W_0 = T_{F(p_0)} M \cap \ker D_{F(p_0)} H = \mathrm{span}\{e_1\}$). -/
theorem lemma3_uniqueness_counterexample :
    ∃ (U : Set (EuclideanSpace ℝ (Fin 3))) (H : EuclideanSpace ℝ (Fin 3) → ℝ)
      (hH : StronglyConvexLyapunov U H)
      (F : ImmersedAnsatzChart (P := EuclideanSpace ℝ (Fin 2)) U)
      (p₀ : EuclideanSpace ℝ (Fin 2)) (hp₀ : p₀ ∈ F.domain)
      (proj : EuclideanSpace ℝ (Fin 2) →
        EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)),
      (∃ w ∈ chartTangentSpace F p₀, fderiv ℝ H (F.map p₀) w ≠ 0) ∧
      ContDiffOn ℝ 2 (fun p ↦ (proj p).toContinuousLinearMap) F.domain ∧
      PreservesDissipativityOnChart U H F proj ∧
      fderiv ℝ H (F.map p₀) (EuclideanSpace.single 2 1) = 0 ∧
      proj p₀ (EuclideanSpace.single 2 1) ≠
        shahshahaniOrthoProj hH (F.mapsTo hp₀)
          (chartTangentSpace F p₀ ⊓
            LinearMap.ker (fderiv ℝ H (F.map p₀)).toLinearMap)
          (EuclideanSpace.single 2 1) := by
  let E3 := EuclideanSpace ℝ (Fin 3)
  let E2 := EuclideanSpace ℝ (Fin 2)
  let U : Set E3 := {x : E3 | 0 < x 0}
  have hU_open : IsOpen U := isOpen_Ioi.preimage (EuclideanSpace.proj (0 : Fin 3)).continuous
  have hU_conv : Convex ℝ U := by
    intro x hx y hy u v hu hv huv
    have hx0 : 0 < x.ofLp 0 := hx
    have hy0 : 0 < y.ofLp 0 := hy
    change 0 < (u • x + v • y).ofLp 0
    have hcoord : (u • x + v • y).ofLp 0 = u * x.ofLp 0 + v * y.ofLp 0 := rfl
    rw [hcoord]
    by_cases hu0 : u = 0
    · subst hu0; rw [zero_add] at huv; subst huv; linarith
    · have hu_pos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
      nlinarith
  let H : E3 → ℝ := fun x ↦ (1 / 2 : ℝ) * inner ℝ x x
  have hH_fderiv : ∀ x v : E3, fderiv ℝ H x v = inner ℝ x v := by
    intro x v
    have hd : HasFDerivAt H
        ((1 / 2 : ℝ) • ((fderivInnerCLM ℝ (x, x)).comp
          ((ContinuousLinearMap.id ℝ E3).prod (ContinuousLinearMap.id ℝ E3)))) x :=
      (HasFDerivAt.inner ℝ (hasFDerivAt_id x) (hasFDerivAt_id x)).const_mul (1 / 2 : ℝ)
    rw [hd.fderiv]
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      fderivInnerCLM_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
      smul_eq_mul]
    rw [real_inner_comm v x]
    ring
  have hH_inner : ∀ x y z : E3, shahshahaniInner H x y z = inner ℝ y z := by
    intro x y z
    let Φ : E3 →L[ℝ] (E3 →L[ℝ] ℝ) := (InnerProductSpace.toDual ℝ E3).toContinuousLinearMap
    have heq : (fun w : E3 ↦ fderiv ℝ H w) = Φ := by
      ext w v
      rw [hH_fderiv w v]
      simp [Φ]
    rw [shahshahaniInner_def, heq, Φ.hasFDerivAt.fderiv]
    simp [Φ]
  have hH : StronglyConvexLyapunov U H := by
    refine ⟨hU_open, hU_conv, ?_, ⟨1, zero_lt_one, fun x _ y ↦ ?_⟩⟩
    · exact (contDiffOn_const : ContDiffOn ℝ 2 (fun _ : E3 ↦ (1 / 2 : ℝ)) U).mul
        (contDiff_id.inner ℝ contDiff_id).contDiffOn
    · rw [← shahshahaniInner_def, hH_inner, real_inner_self_eq_norm_sq, one_mul]
  let dom : Set E2 := {p : E2 | 0 < p 0}
  have hdom_open : IsOpen dom := isOpen_Ioi.preimage (EuclideanSpace.proj (0 : Fin 2)).continuous
  have hdom_conv : Convex ℝ dom := by
    intro p hp q hq u v hu hv huv
    have hp0 : 0 < p.ofLp 0 := hp
    have hq0 : 0 < q.ofLp 0 := hq
    change 0 < (u • p + v • q).ofLp 0
    have hcoord : (u • p + v • q).ofLp 0 = u * p.ofLp 0 + v * q.ofLp 0 := rfl
    rw [hcoord]
    by_cases hu0 : u = 0
    · subst hu0; rw [zero_add] at huv; subst huv; linarith
    · have hu_pos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
      nlinarith
  let e0 : E3 := EuclideanSpace.single 0 1
  let e1 : E3 := EuclideanSpace.single 1 1
  let fmap : E2 →L[ℝ] E3 :=
    (EuclideanSpace.proj (0 : Fin 2)).smulRight e0 +
      (EuclideanSpace.proj (1 : Fin 2)).smulRight e1
  have hfmap_coord : ∀ (p : E2),
      (fmap p).ofLp 0 = p.ofLp 0 ∧ (fmap p).ofLp 1 = p.ofLp 1 ∧ (fmap p).ofLp 2 = 0 := by
    intro p
    refine ⟨?_, ?_, ?_⟩
    · have h : (fmap p).ofLp 0 = p.ofLp 0 * 1 + p.ofLp 1 * 0 := rfl
      linarith
    · have h : (fmap p).ofLp 1 = p.ofLp 0 * 0 + p.ofLp 1 * 1 := rfl
      linarith
    · have h : (fmap p).ofLp 2 = p.ofLp 0 * 0 + p.ofLp 1 * 0 := rfl
      linarith
  have hfmap_inj : Function.Injective fmap := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    ext i
    fin_cases i <;> dsimp only
    · have h0 := congrArg (fun z : E3 ↦ z.ofLp 0) hp
      rw [(hfmap_coord p).1] at h0
      exact h0
    · have h1 := congrArg (fun z : E3 ↦ z.ofLp 1) hp
      rw [(hfmap_coord p).2.1] at h1
      exact h1
  let F : ImmersedAnsatzChart (P := E2) U :=
    { domain := dom
      domain_isOpen := hdom_open
      domain_convex := hdom_conv
      map := fmap
      contDiffOn := fmap.contDiff.contDiffOn
      mapsTo := fun p hp ↦ by
        change 0 < (fmap p).ofLp 0
        rw [(hfmap_coord p).1]
        exact hp
      injOn := hfmap_inj.injOn
      immersion := fun p _ ↦ by
        rw [fmap.fderiv]
        exact hfmap_inj }
  let p₀ : E2 := EuclideanSpace.single 0 1
  have hp₀ : p₀ ∈ F.domain := by
    change 0 < p₀.ofLp 0
    simp [p₀]
  let c0 : E3 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 3)
  let c1 : E3 →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 3)
  let c2 : E3 →L[ℝ] ℝ := EuclideanSpace.proj (2 : Fin 3)
  let projCLM : E2 → E3 →L[ℝ] E3 := fun p ↦
    c0.smulRight e0 - (p.ofLp 1 / p.ofLp 0) • (c2.smulRight e0) +
      c1.smulRight e1 + c2.smulRight e1
  let proj : E2 → E3 →ₗ[ℝ] E3 := fun p ↦ (projCLM p).toLinearMap
  have hproj_coord : ∀ (p : E2) (v : E3),
      (proj p v).ofLp 0 = v.ofLp 0 - (p.ofLp 1 / p.ofLp 0) * v.ofLp 2 ∧
      (proj p v).ofLp 1 = v.ofLp 1 + v.ofLp 2 ∧
      (proj p v).ofLp 2 = 0 := by
    intro p v
    refine ⟨?_, ?_, ?_⟩
    · have h : (proj p v).ofLp 0 =
          v.ofLp 0 * 1 - (p.ofLp 1 / p.ofLp 0) * (v.ofLp 2 * 1) + v.ofLp 1 * 0 + v.ofLp 2 * 0 := rfl
      linarith
    · have h : (proj p v).ofLp 1 =
          v.ofLp 0 * 0 - (p.ofLp 1 / p.ofLp 0) * (v.ofLp 2 * 0) + v.ofLp 1 * 1 + v.ofLp 2 * 1 := rfl
      linarith
    · have h : (proj p v).ofLp 2 =
          v.ofLp 0 * 0 - (p.ofLp 1 / p.ofLp 0) * (v.ofLp 2 * 0) + v.ofLp 1 * 0 + v.ofLp 2 * 0 := rfl
      linarith
  refine ⟨U, H, hH, F, p₀, hp₀, proj, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨F.map p₀, ⟨p₀, by simp [F, fmap.fderiv]⟩, ?_⟩
    rw [hH_fderiv, PiLp.inner_apply, Fin.sum_univ_three]
    have hc := hfmap_coord p₀
    simp [F, hc.1, hc.2.1, hc.2.2, p₀]
  · have heq_clm : (fun p : E2 ↦ (proj p).toContinuousLinearMap) = projCLM := rfl
    rw [heq_clm]
    have hdiv : ContDiffOn ℝ 2 (fun q : E2 ↦ q.ofLp 1 / q.ofLp 0) F.domain :=
      (EuclideanSpace.proj (1 : Fin 2) : E2 →L[ℝ] ℝ).contDiff.contDiffOn.div
        (EuclideanSpace.proj (0 : Fin 2) : E2 →L[ℝ] ℝ).contDiff.contDiffOn
        fun (q : E2) (hq : q ∈ F.domain) ↦ (show 0 < q.ofLp 0 from hq).ne'
    exact ((contDiffOn_const.sub (hdiv.smul contDiffOn_const)).add contDiffOn_const).add
      contDiffOn_const
  · intro p hp
    have hp0_ne : p.ofLp 0 ≠ 0 := (show 0 < p.ofLp 0 from hp).ne'
    refine ⟨?_, ?_⟩
    · rw [isLinearProjectorOnto_iff]
      refine ⟨fun v ↦ ?_, fun w hw ↦ ?_⟩
      · refine ⟨(v.ofLp 0 - (p.ofLp 1 / p.ofLp 0) * v.ofLp 2) • EuclideanSpace.single 0 1 +
            (v.ofLp 1 + v.ofLp 2) • EuclideanSpace.single 1 1, ?_⟩
        rw [fmap.fderiv]
        ext i
        have hc_f := hfmap_coord
          ((v.ofLp 0 - (p.ofLp 1 / p.ofLp 0) * v.ofLp 2) • EuclideanSpace.single 0 1 +
            (v.ofLp 1 + v.ofLp 2) • EuclideanSpace.single 1 1)
        have hc_p := hproj_coord p v
        fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          ContinuousLinearMap.coe_coe]
        · rw [hc_f.1, hc_p.1]
          change ((v.ofLp 0 - (p.ofLp 1 / p.ofLp 0) * v.ofLp 2) • (EuclideanSpace.single 0 1 : E3) +
            (v.ofLp 1 + v.ofLp 2) • (EuclideanSpace.single 1 1 : E3)) 0 =
            v.ofLp 0 - (p.ofLp 1 / p.ofLp 0) * v.ofLp 2
          simp
        · rw [hc_f.2.1, hc_p.2.1]
          change ((v.ofLp 0 - (p.ofLp 1 / p.ofLp 0) * v.ofLp 2) • (EuclideanSpace.single 0 1 : E3) +
            (v.ofLp 1 + v.ofLp 2) • (EuclideanSpace.single 1 1 : E3)) 1 =
            v.ofLp 1 + v.ofLp 2
          simp
        · rw [hc_f.2.2, hc_p.2.2]
      · rcases hw with ⟨q, rfl⟩
        rw [fmap.fderiv]
        ext i
        have hc_f := hfmap_coord q
        have hc_p := hproj_coord p (fmap q)
        fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          ContinuousLinearMap.coe_coe]
        · rw [hc_p.1, hc_f.1, hc_f.2.2]; ring
        · rw [hc_p.2.1, hc_f.2.1, hc_f.2.2]; ring
        · rw [hc_p.2.2, hc_f.2.2]
    · intro Q _ hQ_diss
      have hQ_p := hQ_diss (F.map p) (F.mapsTo hp)
      rw [hH_fderiv, PiLp.inner_apply, Fin.sum_univ_three] at hQ_p ⊢
      have hc_f := hfmap_coord p
      have hc_p := hproj_coord p (Q (fmap p))
      simp only [F, hc_f.1, hc_f.2.1, hc_f.2.2, hc_p.1, hc_p.2.1, hc_p.2.2,
        RCLike.inner_apply, conj_trivial, mul_zero, add_zero] at hQ_p ⊢
      have hid : ((Q (fmap p)).ofLp 0 - p.ofLp 1 / p.ofLp 0 * (Q (fmap p)).ofLp 2) * p.ofLp 0 +
          ((Q (fmap p)).ofLp 1 + (Q (fmap p)).ofLp 2) * p.ofLp 1 =
          (Q (fmap p)).ofLp 0 * p.ofLp 0 + (Q (fmap p)).ofLp 1 * p.ofLp 1 := by
        field_simp [hp0_ne]
        ring
      rw [hid]
      exact hQ_p
  · rw [hH_fderiv, PiLp.inner_apply, Fin.sum_univ_three]
    have hc := hfmap_coord p₀
    simp [F, hc.1, hc.2.1, hc.2.2]
  · intro hEq
    have h1 := congrArg (fun z : E3 ↦ z.ofLp 1) hEq
    have h_lhs : (proj p₀ (EuclideanSpace.single 2 1)).ofLp 1 = 1 := by
      rw [(hproj_coord p₀ (EuclideanSpace.single 2 1)).2.1]
      simp
    have h_orth : shahshahaniOrthoProj hH (F.mapsTo hp₀)
        (chartTangentSpace F p₀ ⊓
          LinearMap.ker (fderiv ℝ H (F.map p₀)).toLinearMap)
        (EuclideanSpace.single 2 1) = 0 := by
      set W₀ := chartTangentSpace F p₀ ⊓
        LinearMap.ker (fderiv ℝ H (F.map p₀)).toLinearMap
      have h1' := shahshahaniOrthoProj_inner_sub_eq_zero hH (F.mapsTo hp₀) W₀
        (EuclideanSpace.single 2 1)
        (shahshahaniOrthoProj_apply_mem hH (F.mapsTo hp₀) W₀ (EuclideanSpace.single 2 1))
      have horth_e2 :
          ∀ w ∈ W₀, shahshahaniInner H (F.map p₀) (EuclideanSpace.single 2 1) w = 0 := by
        intro w hw
        rcases hw.1 with ⟨q, rfl⟩
        rw [hH_inner, fmap.fderiv, PiLp.inner_apply, Fin.sum_univ_three]
        have hc := hfmap_coord q
        simp [hc.1, hc.2.1, hc.2.2]
      rw [shahshahaniInner_sub_left,
        horth_e2 _ (shahshahaniOrthoProj_apply_mem hH (F.mapsTo hp₀) W₀ _),
        zero_sub, neg_eq_zero] at h1'
      exact (shahshahaniInner_self_eq_zero_iff hH (F.mapsTo hp₀)).mp h1'
    rw [h_lhs, h_orth] at h1
    simp at h1

end UniversalProjector

end Papers.arxiv_2410_11889
