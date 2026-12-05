module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shu-Yu Hsu, "A note on the radially
   symmetry in the moving plane method", arXiv:2409.10834, https://arxiv.org/abs/2409.10834.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shu-Yu Hsu, "A note on the radially symmetry in
the moving plane method", arXiv:2409.10834 (v1), https://arxiv.org/abs/2409.10834. Original paper
copyright (c) 2024 Shu-Yu Hsu, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2409_10834/README.md.
-/

public import PaperLib.Analysis.EllipticBoundarySystems.DomainRegularity
public import Papers.arxiv_2409_10834.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Bounded-Domain Moving-Plane Symmetry: Annulus Counterexample, Dichotomy, and Sharp Repairs

Under standard Lean axioms, this module analyzes the bounded-domain moving-plane radial symmetry
statement from `arXiv:2409.10834v1`:

1. **Spherical-shell regularity, connectedness, and counterexample**:
   * `Papers.arxiv_2409_10834.sphericalShell`: the open spherical shell
     $B(x_0, R) \setminus \overline{B(x_0, r)}$ in $\mathbb{R}^n$.
   * `Papers.arxiv_2409_10834.isBoundedCkHolderDomain_sphericalShell` and
     `Papers.arxiv_2409_10834.isConnected_sphericalShell`: every concentric spherical shell with
     $0 < r < R$ in dimension $n \ge 2$ is a bounded connected $C^{k,\gamma}$ domain.
   * `Papers.arxiv_2409_10834.annulus_counterexample_bounded_domain`: for every $n \ge 2$, the
     shell $\Omega = B(0, 2) \setminus \overline{B(0, 1)}$ and $u(x) = -\|x\|^2 \in
     C^2(\overline{\Omega})$ satisfy all hypotheses of the bounded-domain theorem with
     $\lambda_\nu = 0$, yet $\Omega$ is not a ball and $u$ is not radially symmetric about any
     point $x_0 \in \Omega$ (refuting the unjustified assertion $(\lambda_1, \dots, \lambda_n) \in
     \Omega$ on line 195 of `arXiv:2409.10834v1`).
2. **Unconditional Lebesgue-centroid dichotomy**:
   * `Papers.arxiv_2409_10834.radially_symmetric_bounded_domain_dichotomy`: under the verbatim
     hypotheses of the bounded-domain theorem, all reflection hyperplanes $T_{\lambda_\nu}^\nu$
     intersect at the Lebesgue centroid $x_0$ of $\Omega$, $u$ is radially symmetric and strictly
     radially decreasing about $x_0$, and $\Omega$ is either an open ball $B(x_0, R)$ ($x_0 \in
     \Omega$) or an open spherical shell $B(x_0, R) \setminus \overline{B(x_0, r)}$ ($0 < r < R$,
     $x_0 \notin \Omega$).
3. **Sharp repaired ball theorems**:
   * `Papers.arxiv_2409_10834.radially_symmetric_bounded_domain_of_const_frontier`: if $u$ takes a
     constant value along $\partial\Omega$ (as in Serrin's overdetermined boundary value problem
     where $u = 0$ on $\partial\Omega$), the shell case is ruled out and $\Omega = B(x_0, R)$ with
     $x_0 \in \Omega$.
   * `Papers.arxiv_2409_10834.radially_symmetric_bounded_domain_of_coord_center_mem`: if the
     coordinate symmetry-plane intersection lies in $\Omega$, then $\Omega = B(x_0, R)$ with
     $x_0 \in \Omega$.
   * `Papers.arxiv_2409_10834.radially_symmetric_bounded_domain_of_convex`: if $\Omega$ is convex,
     then $\Omega = B(x_0, R)$ with $x_0 \in \Omega$.

## Main declarations

* `Papers.arxiv_2409_10834.sphericalShell`,
  `Papers.arxiv_2409_10834.isBoundedCkHolderDomain_sphericalShell`,
  `Papers.arxiv_2409_10834.isConnected_sphericalShell`.
* `Papers.arxiv_2409_10834.annulus_counterexample_bounded_domain`.
* `Papers.arxiv_2409_10834.interior_closure_eq_of_isBoundedCkHolderDomain`.
* `Papers.arxiv_2409_10834.radially_symmetric_bounded_domain_dichotomy`.
* `Papers.arxiv_2409_10834.radially_symmetric_bounded_domain_of_const_frontier`,
  `Papers.arxiv_2409_10834.radially_symmetric_bounded_domain_of_coord_center_mem`,
  `Papers.arxiv_2409_10834.radially_symmetric_bounded_domain_of_convex`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2409.10834v1`), Section 1 and
Section 2:
* `\label{radially-symmetric-bounded-domain-thm}` (`main.tex:149–151`, proof in
  `main.tex:194–226`) — `Papers.arxiv_2409_10834.annulus_counterexample_bounded_domain`,
  `Papers.arxiv_2409_10834.radially_symmetric_bounded_domain_dichotomy`,
  `Papers.arxiv_2409_10834.radially_symmetric_bounded_domain_of_const_frontier`,
  `Papers.arxiv_2409_10834.radially_symmetric_bounded_domain_of_coord_center_mem`, and
  `Papers.arxiv_2409_10834.radially_symmetric_bounded_domain_of_convex`.

## Formalization Notes

Line 195 of `main.tex` (`arXiv:2409.10834v1`) asserts without proof
that $(\lambda_1, \dots, \lambda_n) \in \Omega$ for a bounded connected $C^2$ domain symmetric
about $T_{\lambda_i}^{e_i}$. This fails on concentric spherical shells ($n \ge 2$), as witnessed by
`Papers.arxiv_2409_10834.annulus_counterexample_bounded_domain`; see
`README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2409_10834

open Filter MeasureTheory Metric Set TauCeti.PDE
open scoped ContDiff ENNReal RealInnerProductSpace Topology

section RegularOpenAndShell

variable {n k : ℕ} {γ : ℝ}

private lemma continuous_tangentialCoord_dim (m : ℕ) :
    Continuous (@tangentialCoord m) := by
  have hpi : Continuous (fun x : EuclideanSpace ℝ (Fin m) ↦
      fun i : Fin (m - 1) ↦ x ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le m 1)⟩) :=
    continuous_pi fun i ↦
      (EuclideanSpace.proj ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le m 1)⟩ :
        EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).continuous
  have heq : (@tangentialCoord m) = fun x ↦
      (EuclideanSpace.equiv (Fin (m - 1)) ℝ).symm
        (fun i : Fin (m - 1) ↦ x ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le m 1)⟩) := by
    ext x i
    simp
  rw [heq]
  exact (EuclideanSpace.equiv (Fin (m - 1)) ℝ).symm.continuous.comp hpi

private def verticalReflectEquiv (m : ℕ) :
    EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m) where
  toFun y := @euclideanSplitJoin m (tangentialCoord y) (-verticalCoord y)
  invFun y := @euclideanSplitJoin m (tangentialCoord y) (-verticalCoord y)
  left_inv y := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact Subsingleton.elim _ _
    · dsimp only
      rw [tangentialCoord_euclideanSplitJoin, verticalCoord_euclideanSplitJoin hm, neg_neg,
        euclideanSplitJoin_tangentialCoord_verticalCoord]
  right_inv y := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact Subsingleton.elim _ _
    · dsimp only
      rw [tangentialCoord_euclideanSplitJoin, verticalCoord_euclideanSplitJoin hm, neg_neg,
        euclideanSplitJoin_tangentialCoord_verticalCoord]
  map_add' x y := by
    ext i
    simp only [PiLp.add_apply, euclideanSplitJoin_apply, tangentialCoord_add, verticalCoord_add]
    split_ifs <;> ring
  map_smul' c x := by
    ext i
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact Fin.elim0 i
    · simp only [RingHom.id_apply, PiLp.smul_apply, smul_eq_mul, euclideanSplitJoin_apply,
        tangentialCoord_apply, verticalCoord_apply_of_pos hm]
      split_ifs <;> ring
  norm_map' y := by
    change ‖@euclideanSplitJoin m (tangentialCoord y) (-verticalCoord y)‖ = ‖y‖
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [Subsingleton.elim (@euclideanSplitJoin 0 _ _) y]
    · have hsq1 := norm_sq_euclideanSplitJoin hm (tangentialCoord y) (-verticalCoord y)
      have hsq2 := norm_sq_euclideanSplitJoin hm (tangentialCoord y) (verticalCoord y)
      rw [euclideanSplitJoin_tangentialCoord_verticalCoord] at hsq2
      rw [neg_sq, ← hsq2] at hsq1
      nlinarith [norm_nonneg (@euclideanSplitJoin m (tangentialCoord y) (-verticalCoord y)),
        norm_nonneg y]

@[simp]
private lemma verticalReflectEquiv_apply (m : ℕ) (y : EuclideanSpace ℝ (Fin m)) :
    verticalReflectEquiv m y = @euclideanSplitJoin m (tangentialCoord y) (-verticalCoord y) := by
  rfl

/-- Every bounded $C^{k,\gamma}$ domain $\Omega \subseteq \mathbb{R}^n$ is regular open, satisfying
`interior (closure Ω) = Ω`. -/
theorem interior_closure_eq_of_isBoundedCkHolderDomain {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBoundedCkHolderDomain k γ Ω) :
    interior (closure Ω) = Ω := by
  refine Subset.antisymm (fun z hz ↦ ?_) (interior_maximal subset_closure hΩ.isOpen)
  by_contra hz_not
  have hz_fr : z ∈ frontier Ω := ⟨interior_subset hz, by rwa [hΩ.isOpen.interior_eq]⟩
  rcases isBoundedCkHolderDomain_iff.mp hΩ with ⟨_, _, _, r₀, M, hck⟩
  rcases hasCkHolderBoundary_iff.mp hck with ⟨hn, _, _, _, hr₀, hM, _, hcharts⟩
  obtain ⟨C, hcent, h0, hcd, _, _, hmatch⟩ := hcharts z hz_fr
  let e_n : EuclideanSpace ℝ (Fin n) := @euclideanSplitJoin n 0 1
  let c : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ z - t • C.rotation.symm e_n
  have hc_cont : Continuous c :=
    continuous_const.sub (continuous_id.smul continuous_const)
  have hc0 : c 0 = z := by simp [c]
  obtain ⟨δ₁, hδ₁, hball⟩ := Metric.isOpen_iff.mp (isOpen_interior.preimage hc_cont) 0
    (by simpa [hc0] using hz)
  let δ : ℝ := min (δ₁ / 2) ((2 * M + 2) * r₀ / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₁) (half_pos (mul_pos (by positivity) hr₀))
  have hp_int : c δ ∈ interior (closure Ω) := hball (by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ₁))
  have hto_c : C.toCoord (c δ) = @euclideanSplitJoin n 0 (-δ) := by
    rw [BoundaryGraphChart.toCoord_apply, hcent]
    simp only [c, sub_sub_cancel_left, map_neg, map_smul, LinearIsometryEquiv.apply_symm_apply]
    ext i
    simp only [PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, e_n, euclideanSplitJoin_apply]
    split_ifs <;> simp
  have hto_cont : Continuous C.toCoord := by
    rw [BoundaryGraphChart.toCoord_def]
    exact C.rotation.continuous.comp (continuous_id.sub continuous_const)
  let W : Set (EuclideanSpace ℝ (Fin n)) :=
    {x | ‖tangentialCoord (C.toCoord x)‖ < r₀ ∧
      |verticalCoord (C.toCoord x)| < (2 * M + 2) * r₀ ∧
      verticalCoord (C.toCoord x) < C.profile (tangentialCoord (C.toCoord x))}
  have hW_open : IsOpen W := by
    have htc : Continuous (fun x ↦ tangentialCoord (C.toCoord x)) :=
      (continuous_tangentialCoord_dim n).comp hto_cont
    have hvc : Continuous (fun x ↦ verticalCoord (C.toCoord x)) :=
      (continuous_verticalCoord n).comp hto_cont
    exact (isOpen_lt htc.norm continuous_const).inter <|
      (isOpen_lt hvc.abs continuous_const).inter (isOpen_lt hvc (hcd.continuous.comp htc))
  have hpW : c δ ∈ W := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hto_c, tangentialCoord_euclideanSplitJoin, norm_zero]
      exact hr₀
    · rw [hto_c, verticalCoord_euclideanSplitJoin hn, abs_neg, abs_of_pos hδ_pos]
      exact (min_le_right _ _).trans_lt (half_lt_self (mul_pos (by positivity) hr₀))
    · rw [hto_c, verticalCoord_euclideanSplitJoin hn, tangentialCoord_euclideanSplitJoin, h0]
      linarith
  obtain ⟨x, hxW, hxΩ⟩ := mem_closure_iff.mp (interior_subset hp_int) W hW_open hpW
  have hcyl : C.toCoord x ∈ boundaryCylinder n r₀ M :=
    mem_boundaryCylinder.mpr ⟨hxW.1, hxW.2.1⟩
  have hmem : C.toCoord x ∈ C.toCoord '' Ω ∩ boundaryCylinder n r₀ M :=
    ⟨⟨x, hxΩ, rfl⟩, hcyl⟩
  rw [(BoundaryGraphChart.matchesCylinder_iff.mp hmatch).1] at hmem
  exact lt_asymm hxW.2.2 hmem.2

/-- Open concentric spherical shell $B(x_0, R) \setminus \overline{B(x_0, r)}$ in $\mathbb{R}^n$. -/
def sphericalShell (x₀ : EuclideanSpace ℝ (Fin n)) (r R : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  ball x₀ R \ closedBall x₀ r

/-- Definitional unfolding of `sphericalShell`. -/
theorem sphericalShell_def (x₀ : EuclideanSpace ℝ (Fin n)) (r R : ℝ) :
    sphericalShell x₀ r R = ball x₀ R \ closedBall x₀ r := by
  rfl

@[simp, grind =]
theorem mem_sphericalShell_iff {x₀ : EuclideanSpace ℝ (Fin n)} {r R : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ sphericalShell x₀ r R ↔ r < ‖x - x₀‖ ∧ ‖x - x₀‖ < R := by
  rw [sphericalShell_def, Set.mem_sdiff, mem_ball, mem_closedBall, dist_eq_norm, not_le]
  exact and_comm

/-- Every open spherical shell is open in $\mathbb{R}^n$. -/
theorem isOpen_sphericalShell (x₀ : EuclideanSpace ℝ (Fin n)) (r R : ℝ) :
    IsOpen (sphericalShell x₀ r R) :=
  isOpen_ball.sdiff isClosed_closedBall

/-- For $0 < r < R$, the topological frontier of `sphericalShell x₀ r R` is
`sphere x₀ R ∪ sphere x₀ r`. -/
theorem frontier_sphericalShell {x₀ : EuclideanSpace ℝ (Fin n)} {r R : ℝ}
    (hr : 0 < r) (hrR : r < R) :
    frontier (sphericalShell x₀ r R) = sphere x₀ R ∪ sphere x₀ r := by
  have hR : 0 < R := hr.trans hrR
  have hopen := isOpen_sphericalShell x₀ r R
  ext z
  rw [hopen.frontier_eq, Set.mem_sdiff, mem_union, mem_sphere, mem_sphere, dist_eq_norm,
    mem_sphericalShell_iff]
  refine ⟨fun ⟨hcl, hnot⟩ ↦ ?_, fun hsp ↦ ?_⟩
  · have hleR : ‖z - x₀‖ ≤ R := by
      have h1 : z ∈ closedBall x₀ R := by
        rw [← closure_ball x₀ hR.ne']
        exact closure_mono sdiff_subset hcl
      rwa [mem_closedBall, dist_eq_norm] at h1
    have hger : r ≤ ‖z - x₀‖ := by
      have hsub : sphericalShell x₀ r R ⊆ (ball x₀ r)ᶜ := fun x hx hbr ↦ by
        rw [mem_sphericalShell_iff] at hx
        rw [mem_ball, dist_eq_norm] at hbr
        linarith
      have h2 : z ∈ (ball x₀ r)ᶜ := closure_minimal hsub isOpen_ball.isClosed_compl hcl
      rwa [mem_compl_iff, mem_ball, dist_eq_norm, not_lt] at h2
    rcases eq_or_lt_of_le hger with heqr | hltr
    · exact Or.inr heqr.symm
    · rcases eq_or_lt_of_le hleR with heqR | hltR
      · exact Or.inl heqR
      · exact (hnot ⟨hltr, hltR⟩).elim
  · rcases hsp with hzR | hzr
    · refine ⟨Metric.mem_closure_iff.mpr fun ε hε ↦ ?_, fun h ↦ by linarith [h.2]⟩
      let t : ℝ := min (ε / (2 * R)) ((R - r) / (2 * R))
      have ht_pos : 0 < t :=
        lt_min (div_pos hε (by positivity)) (div_pos (sub_pos.mpr hrR) (by positivity))
      have ht_lt1 : t < 1 := by
        have hle : t ≤ (R - r) / (2 * R) := min_le_right _ _
        have h1 : (R - r) / (2 * R) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
        exact hle.trans_lt h1
      let y : EuclideanSpace ℝ (Fin n) := x₀ + (1 - t) • (z - x₀)
      have hy_sub : y - x₀ = (1 - t) • (z - x₀) := add_sub_cancel_left _ _
      have hy_norm : ‖y - x₀‖ = (1 - t) * R := by
        rw [hy_sub, norm_smul, Real.norm_of_nonneg (by linarith), hzR]
      refine ⟨y, mem_sphericalShell_iff.mpr ⟨?_, by rw [hy_norm]; nlinarith⟩, ?_⟩
      · rw [hy_norm]
        have hle : t ≤ (R - r) / (2 * R) := min_le_right _ _
        have hmul : t * R ≤ (R - r) / 2 := by
          have := mul_le_mul_of_nonneg_right hle hR.le
          have heq : (R - r) / (2 * R) * R = (R - r) / 2 := by field_simp [hR.ne']
          linarith
        linarith
      · have hzy : z - y = t • (z - x₀) := by
          dsimp only [y]
          rw [sub_smul, one_smul]
          abel
        rw [dist_eq_norm, hzy, norm_smul, Real.norm_of_nonneg ht_pos.le, hzR]
        have hle : t ≤ ε / (2 * R) := min_le_left _ _
        have hmul : t * R ≤ ε / 2 := by
          have := mul_le_mul_of_nonneg_right hle hR.le
          have heq : ε / (2 * R) * R = ε / 2 := by field_simp [hR.ne']
          linarith
        linarith
    · refine ⟨Metric.mem_closure_iff.mpr fun ε hε ↦ ?_, fun h ↦ by linarith [h.1]⟩
      let t : ℝ := min (ε / (2 * r)) ((R - r) / (2 * r))
      have ht_pos : 0 < t :=
        lt_min (div_pos hε (by positivity)) (div_pos (sub_pos.mpr hrR) (by positivity))
      let y : EuclideanSpace ℝ (Fin n) := x₀ + (1 + t) • (z - x₀)
      have hy_sub : y - x₀ = (1 + t) • (z - x₀) := add_sub_cancel_left _ _
      have hy_norm : ‖y - x₀‖ = (1 + t) * r := by
        rw [hy_sub, norm_smul, Real.norm_of_nonneg (by linarith), hzr]
      refine ⟨y, mem_sphericalShell_iff.mpr ⟨by rw [hy_norm]; nlinarith, ?_⟩, ?_⟩
      · rw [hy_norm]
        have hle : t ≤ (R - r) / (2 * r) := min_le_right _ _
        have hmul : t * r ≤ (R - r) / 2 := by
          have := mul_le_mul_of_nonneg_right hle hr.le
          have heq : (R - r) / (2 * r) * r = (R - r) / 2 := by field_simp [hr.ne']
          linarith
        linarith
      · have hzy : z - y = (-t) • (z - x₀) := by
          dsimp only [y]
          rw [add_smul, one_smul, neg_smul]
          abel
        rw [dist_eq_norm, hzy, norm_smul, norm_neg, Real.norm_of_nonneg ht_pos.le, hzr]
        have hle : t ≤ ε / (2 * r) := min_le_left _ _
        have hmul : t * r ≤ ε / 2 := by
          have := mul_le_mul_of_nonneg_right hle hr.le
          have heq : ε / (2 * r) * r = ε / 2 := by field_simp [hr.ne']
          linarith
        linarith

/-- Every open spherical shell `sphericalShell x₀ r R` in dimension $n \ge 2$ with $0 < r < R$ is
connected. -/
theorem isConnected_sphericalShell (hn : 2 ≤ n) (x₀ : EuclideanSpace ℝ (Fin n)) {r R : ℝ}
    (hr : 0 < r) (hrR : r < R) :
    IsConnected (sphericalShell x₀ r R) := by
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact Nat.cast_lt.mpr (by omega)
  let Φ : ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun p ↦ x₀ + p.1 • p.2
  have hΦ_cont : Continuous Φ :=
    continuous_const.add (continuous_fst.smul continuous_snd)
  have himg : Φ '' (Ioo r R ×ˢ sphere (0 : EuclideanSpace ℝ (Fin n)) 1) =
      sphericalShell x₀ r R := by
    ext x
    simp only [mem_image, mem_prod, mem_Ioo, mem_sphere_zero_iff_norm, Prod.exists,
      mem_sphericalShell_iff]
    refine ⟨?_, fun ⟨hxr, hxR⟩ ↦ ?_⟩
    · rintro ⟨ρ, v, ⟨⟨hρr, hρR⟩, hv⟩, rfl⟩
      have hpos : 0 < ρ := hr.trans hρr
      rw [show Φ (ρ, v) - x₀ = ρ • v from add_sub_cancel_left _ _, norm_smul,
        Real.norm_of_nonneg hpos.le, hv, mul_one]
      exact ⟨hρr, hρR⟩
    · have hx_pos : 0 < ‖x - x₀‖ := hr.trans hxr
      refine ⟨‖x - x₀‖, ‖x - x₀‖⁻¹ • (x - x₀), ⟨⟨hxr, hxR⟩, ?_⟩, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le), inv_mul_cancel₀ hx_pos.ne']
      · dsimp only [Φ]
        rw [smul_smul, mul_inv_cancel₀ hx_pos.ne', one_smul, add_sub_cancel]
  rw [← himg]
  exact ((isConnected_Ioo hrR).prod (isConnected_sphere hrank 0 zero_le_one)).image Φ
    hΦ_cont.continuousOn

/-- Every open spherical shell `sphericalShell x₀ r R` in dimension $n \ge 2$ with $0 < r < R$ is a
bounded $C^{k,\gamma}$ domain for all $k \ge 1$ and $\gamma \in [0, 1]$. -/
theorem isBoundedCkHolderDomain_sphericalShell (hn : 2 ≤ n) (hk : 1 ≤ k) (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ ≤ 1) (x₀ : EuclideanSpace ℝ (Fin n)) {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    IsBoundedCkHolderDomain k γ (sphericalShell x₀ r R) := by
  have hn_pos : 0 < n := by omega
  have hR : 0 < R := hr.trans hrR
  have hne : (sphericalShell x₀ r R).Nonempty := by
    let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn_pos⟩ 1
    refine ⟨x₀ + ((r + R) / 2) • e₀, mem_sphericalShell_iff.mpr ?_⟩
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by linarith),
      show ‖e₀‖ = 1 by simp [e₀], mul_one]
    exact ⟨by linarith, by linarith⟩
  obtain ⟨r₁, M₁, hck_R⟩ := exists_hasCkHolderBoundary_ball hn hk hγ₀ hγ₁ hR x₀
  obtain ⟨r₂, M₂, hck_r⟩ := exists_hasCkHolderBoundary_ball hn hk hγ₀ hγ₁ hr x₀
  rcases hasCkHolderBoundary_iff.mp hck_R with ⟨_, _, _, _, hr₁, hM₁, _, hcharts_R⟩
  rcases hasCkHolderBoundary_iff.mp hck_r with ⟨_, _, _, _, hr₂, hM₂, _, hcharts_r⟩
  let M : ℝ := max M₁ M₂
  have hM_pos : 0 < M := lt_of_lt_of_le hM₁ (le_max_left _ _)
  have hM₁_le : M₁ ≤ M := le_max_left _ _
  have hM₂_le : M₂ ≤ M := le_max_right _ _
  let r₀ : ℝ := min
    (min (r₁ * (2 * M₁ + 2) / (2 * M + 2)) (r₂ * (2 * M₂ + 2) / (2 * M + 2)))
    ((R - r) / (2 * (2 * M + 3)))
  have hr₀_pos : 0 < r₀ := lt_min
    (lt_min (div_pos (mul_pos hr₁ (by positivity)) (by positivity))
      (div_pos (mul_pos hr₂ (by positivity)) (by positivity)))
    (div_pos (sub_pos.mpr hrR) (by positivity))
  have hcyl_R : boundaryCylinder n r₀ M ⊆ boundaryCylinder n r₁ M₁ := fun y hy ↦ by
    rcases mem_boundaryCylinder.mp hy with ⟨hty, hvy⟩
    have hr₀_le : r₀ ≤ r₁ * (2 * M₁ + 2) / (2 * M + 2) :=
      (min_le_left _ _).trans (min_le_left _ _)
    have hmul : (2 * M + 2) * r₀ ≤ (2 * M₁ + 2) * r₁ := by
      have h := mul_le_mul_of_nonneg_left hr₀_le (by positivity : (0 : ℝ) ≤ 2 * M + 2)
      have heq : (2 * M + 2) * (r₁ * (2 * M₁ + 2) / (2 * M + 2)) = (2 * M₁ + 2) * r₁ := by
        field_simp [show (2 * M + 2 : ℝ) ≠ 0 by positivity]
      linarith
    have hr₀_r₁ : r₀ ≤ r₁ := by
      have hfrac : (2 * M₁ + 2) / (2 * M + 2) ≤ 1 :=
        (div_le_one (by positivity)).mpr (by linarith)
      calc r₀ ≤ r₁ * ((2 * M₁ + 2) / (2 * M + 2)) := by
            simpa only [mul_div_assoc] using hr₀_le
        _ ≤ r₁ * 1 := mul_le_mul_of_nonneg_left hfrac hr₁.le
        _ = r₁ := mul_one r₁
    exact mem_boundaryCylinder.mpr ⟨hty.trans_le hr₀_r₁, hvy.trans_le hmul⟩
  have hcyl_r : boundaryCylinder n r₀ M ⊆ boundaryCylinder n r₂ M₂ := fun y hy ↦ by
    rcases mem_boundaryCylinder.mp hy with ⟨hty, hvy⟩
    have hr₀_le : r₀ ≤ r₂ * (2 * M₂ + 2) / (2 * M + 2) :=
      (min_le_left _ _).trans (min_le_right _ _)
    have hmul : (2 * M + 2) * r₀ ≤ (2 * M₂ + 2) * r₂ := by
      have h := mul_le_mul_of_nonneg_left hr₀_le (by positivity : (0 : ℝ) ≤ 2 * M + 2)
      have heq : (2 * M + 2) * (r₂ * (2 * M₂ + 2) / (2 * M + 2)) = (2 * M₂ + 2) * r₂ := by
        field_simp [show (2 * M + 2 : ℝ) ≠ 0 by positivity]
      linarith
    have hr₀_r₂ : r₀ ≤ r₂ := by
      have hfrac : (2 * M₂ + 2) / (2 * M + 2) ≤ 1 :=
        (div_le_one (by positivity)).mpr (by linarith)
      calc r₀ ≤ r₂ * ((2 * M₂ + 2) / (2 * M + 2)) := by
            simpa only [mul_div_assoc] using hr₀_le
        _ ≤ r₂ * 1 := mul_le_mul_of_nonneg_left hfrac hr₂.le
        _ = r₂ := mul_one r₂
    exact mem_boundaryCylinder.mpr ⟨hty.trans_le hr₀_r₂, hvy.trans_le hmul⟩
  have hcyl_norm : ∀ y ∈ boundaryCylinder n r₀ M, ‖y‖ < (R - r) / 2 := fun y hy ↦ by
    rcases mem_boundaryCylinder.mp hy with ⟨hty, hvy⟩
    have hsq := norm_sq_euclideanSplitJoin hn_pos (tangentialCoord y) (verticalCoord y)
    rw [euclideanSplitJoin_tangentialCoord_verticalCoord] at hsq
    have hsum : ‖y‖ ≤ ‖tangentialCoord y‖ + |verticalCoord y| := by
      have hnn : 0 ≤ ‖tangentialCoord y‖ + |verticalCoord y| := by positivity
      have hle_sq : ‖y‖ ^ 2 ≤ (‖tangentialCoord y‖ + |verticalCoord y|) ^ 2 := by
        rw [hsq, ← sq_abs (verticalCoord y)]
        nlinarith [norm_nonneg (tangentialCoord y), abs_nonneg (verticalCoord y)]
      exact (sq_le_sq₀ (norm_nonneg y) hnn).mp hle_sq
    have hr₀_bd : r₀ ≤ (R - r) / (2 * (2 * M + 3)) := min_le_right _ _
    have hprod : (2 * M + 3) * r₀ ≤ (R - r) / 2 := by
      have h := mul_le_mul_of_nonneg_left hr₀_bd (by positivity : (0 : ℝ) ≤ 2 * M + 3)
      have heq : (2 * M + 3) * ((R - r) / (2 * (2 * M + 3))) = (R - r) / 2 := by
        field_simp [show (2 * M + 3 : ℝ) ≠ 0 by positivity]
      linarith
    linarith
  refine isBoundedCkHolderDomain_iff.mpr ⟨hn, isBounded_ball.subset sdiff_subset, hne, r₀, M,
    hasCkHolderBoundary_iff.mpr ⟨hn_pos, hk, hγ₀, hγ₁, hr₀_pos, hM_pos,
      isOpen_sphericalShell x₀ r R, fun z hz ↦ ?_⟩⟩
  rw [frontier_sphericalShell hr hrR] at hz
  rcases hz with hzR | hzr
  · have hz_frR : z ∈ frontier (ball x₀ R) := by rwa [frontier_ball x₀ hR.ne']
    obtain ⟨C, hcent, h0, hcd, hbd, hhold, hmatch⟩ := hcharts_R z hz_frR
    refine ⟨C, hcent, h0, hcd, fun m hm x ↦ (hbd m hm x).trans hM₁_le,
      fun hγpos a b ↦ (hhold hγpos a b).trans
        (mul_le_mul_of_nonneg_right hM₁_le (Real.rpow_nonneg (norm_nonneg _) _)), ?_⟩
    rcases BoundaryGraphChart.matchesCylinder_iff.mp hmatch with ⟨hm_in, hm_fr⟩
    have hfar : ∀ y ∈ boundaryCylinder n r₀ M, r < ‖C.fromCoord y - x₀‖ := fun y hy ↦ by
      have hny : ‖C.fromCoord y - z‖ < (R - r) / 2 := by
        rw [BoundaryGraphChart.fromCoord_apply, hcent, add_sub_cancel_left,
          C.rotation.symm.norm_map]
        exact hcyl_norm y hy
      have htri : ‖z - x₀‖ ≤ ‖z - C.fromCoord y‖ + ‖C.fromCoord y - x₀‖ :=
        norm_sub_le_norm_sub_add_norm_sub z (C.fromCoord y) x₀
      rw [mem_sphere_iff_norm.mp hzR, norm_sub_rev z (C.fromCoord y)] at htri
      linarith
    rw [BoundaryGraphChart.matchesCylinder_iff]
    refine ⟨Set.ext fun y ↦ ?_, Set.ext fun y ↦ ?_⟩
    · refine ⟨fun ⟨him, hy⟩ ↦ ?_, fun ⟨hy, hlt⟩ ↦ ⟨?_, hy⟩⟩
      · have hx : C.fromCoord y ∈ ball x₀ R := by
          rw [mem_ball, dist_eq_norm]
          exact (mem_sphericalShell_iff.mp (C.mem_image_toCoord.mp him)).2
        have hm1 : y ∈ C.toCoord '' ball x₀ R ∩ boundaryCylinder n r₁ M₁ :=
          ⟨C.mem_image_toCoord.mpr hx, hcyl_R hy⟩
        rw [hm_in] at hm1
        exact ⟨hy, hm1.2⟩
      · refine C.mem_image_toCoord.mpr (mem_sphericalShell_iff.mpr ⟨hfar y hy, ?_⟩)
        have hm1 : y ∈ {w | w ∈ boundaryCylinder n r₁ M₁ ∧
            C.profile (tangentialCoord w) < verticalCoord w} := ⟨hcyl_R hy, hlt⟩
        rw [← hm_in] at hm1
        simpa [mem_ball, dist_eq_norm] using C.mem_image_toCoord.mp hm1.1
    · refine ⟨fun ⟨him, hy⟩ ↦ ?_, fun ⟨hy, heq⟩ ↦ ⟨?_, hy⟩⟩
      · have hx_fr : C.fromCoord y ∈ frontier (sphericalShell x₀ r R) := C.mem_image_toCoord.mp him
        rw [frontier_sphericalShell hr hrR] at hx_fr
        have hx_spR : C.fromCoord y ∈ frontier (ball x₀ R) := by
          rw [frontier_ball x₀ hR.ne']
          exact hx_fr.resolve_right fun hsr ↦ (hfar y hy).ne' (mem_sphere_iff_norm.mp hsr)
        have hm2 : y ∈ C.toCoord '' frontier (ball x₀ R) ∩ boundaryCylinder n r₁ M₁ :=
          ⟨C.mem_image_toCoord.mpr hx_spR, hcyl_R hy⟩
        rw [hm_fr] at hm2
        exact ⟨hy, hm2.2⟩
      · refine C.mem_image_toCoord.mpr ?_
        rw [frontier_sphericalShell hr hrR]
        refine Or.inl ?_
        rw [← frontier_ball x₀ hR.ne']
        have hm2 : y ∈ {w | w ∈ boundaryCylinder n r₁ M₁ ∧
            verticalCoord w = C.profile (tangentialCoord w)} := ⟨hcyl_R hy, heq⟩
        rw [← hm_fr] at hm2
        exact C.mem_image_toCoord.mp hm2.1
  · have hz_frr : z ∈ frontier (ball x₀ r) := by rwa [frontier_ball x₀ hr.ne']
    obtain ⟨C, hcent, h0, hcd, hbd, hhold, hmatch⟩ := hcharts_r z hz_frr
    let J := verticalReflectEquiv n
    let C' : BoundaryGraphChart n :=
      { center := z, rotation := C.rotation.trans J, profile := fun y' ↦ -C.profile y' }
    have hto' : ∀ x, C'.toCoord x = J (C.toCoord x) := fun x ↦ by
      simp [C', BoundaryGraphChart.toCoord_apply, hcent]
    have hfrom' : ∀ w, C'.fromCoord w = C.fromCoord (J w) := fun w ↦ by
      have hJsymm : J.symm = J := LinearIsometryEquiv.ext fun u ↦
        J.symm_apply_eq.mpr (by
          simp only [J, verticalReflectEquiv_apply, tangentialCoord_euclideanSplitJoin,
            verticalCoord_euclideanSplitJoin hn_pos, neg_neg,
            euclideanSplitJoin_tangentialCoord_verticalCoord])
      simp [C', BoundaryGraphChart.fromCoord_apply, hcent, hJsymm]
    have hJ_tang : ∀ w, tangentialCoord (J w) = tangentialCoord w := fun w ↦ by
      simp [J]
    have hJ_vert : ∀ w, verticalCoord (J w) = -verticalCoord w := fun w ↦ by
      simp [J, hn_pos]
    have hJ_cyl : ∀ w ∈ boundaryCylinder n r₀ M, J w ∈ boundaryCylinder n r₂ M₂ := fun w hw ↦ by
      apply hcyl_r
      rcases mem_boundaryCylinder.mp hw with ⟨htw, hvw⟩
      exact mem_boundaryCylinder.mpr ⟨by rwa [hJ_tang], by rwa [hJ_vert, abs_neg]⟩
    have hnear : ∀ w ∈ boundaryCylinder n r₀ M, ‖C'.fromCoord w - x₀‖ < R := fun w hw ↦ by
      have hnw : ‖C'.fromCoord w - z‖ < (R - r) / 2 := by
        rw [BoundaryGraphChart.fromCoord_apply, add_sub_cancel_left, C'.rotation.symm.norm_map]
        exact hcyl_norm w hw
      have htri : ‖C'.fromCoord w - x₀‖ ≤ ‖C'.fromCoord w - z‖ + ‖z - x₀‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      rw [mem_sphere_iff_norm.mp hzr] at htri
      linarith
    refine ⟨C', rfl, by simp [C', h0], hcd.neg, fun m hm x ↦ ?_, fun hγpos a b ↦ ?_, ?_⟩
    · have hneg_fd : iteratedFDeriv ℝ m (-C.profile) x = -iteratedFDeriv ℝ m C.profile x :=
        iteratedFDeriv_neg_apply
      change ‖iteratedFDeriv ℝ m (-C.profile) x‖ ≤ M
      rw [hneg_fd, norm_neg]
      exact (hbd m hm x).trans hM₂_le
    · change ‖iteratedFDeriv ℝ k (-C.profile) a - iteratedFDeriv ℝ k (-C.profile) b‖ ≤
        M * ‖a - b‖ ^ γ
      rw [iteratedFDeriv_neg_apply, iteratedFDeriv_neg_apply, neg_sub_neg, norm_sub_rev]
      exact (hhold hγpos a b).trans
        (mul_le_mul_of_nonneg_right hM₂_le (Real.rpow_nonneg (norm_nonneg _) _))
    · rcases BoundaryGraphChart.matchesCylinder_iff.mp hmatch with ⟨hm_in, hm_fr⟩
      have hball_iff : ∀ w ∈ boundaryCylinder n r₀ M,
          (C.fromCoord (J w) ∈ ball x₀ r ↔ C.profile (tangentialCoord w) < -verticalCoord w) ∧
          (C.fromCoord (J w) ∈ sphere x₀ r ↔ -verticalCoord w = C.profile (tangentialCoord w)) :=
        fun w hw ↦ by
          have hJw := hJ_cyl w hw
          refine ⟨⟨fun hb ↦ ?_, fun hlt ↦ ?_⟩, ⟨fun hs ↦ ?_, fun heq ↦ ?_⟩⟩
          · have hm1 : J w ∈ C.toCoord '' ball x₀ r ∩ boundaryCylinder n r₂ M₂ :=
              ⟨C.mem_image_toCoord.mpr hb, hJw⟩
            rw [hm_in] at hm1
            simpa only [hJ_tang, hJ_vert] using hm1.2
          · have hm1 : J w ∈ {u | u ∈ boundaryCylinder n r₂ M₂ ∧
                C.profile (tangentialCoord u) < verticalCoord u} :=
              ⟨hJw, by simpa only [hJ_tang, hJ_vert] using hlt⟩
            rw [← hm_in] at hm1
            exact C.mem_image_toCoord.mp hm1.1
          · rw [← frontier_ball x₀ hr.ne'] at hs
            have hm2 : J w ∈ C.toCoord '' frontier (ball x₀ r) ∩ boundaryCylinder n r₂ M₂ :=
              ⟨C.mem_image_toCoord.mpr hs, hJw⟩
            rw [hm_fr] at hm2
            simpa only [hJ_tang, hJ_vert] using hm2.2
          · have hm2 : J w ∈ {u | u ∈ boundaryCylinder n r₂ M₂ ∧
                verticalCoord u = C.profile (tangentialCoord u)} :=
              ⟨hJw, by simpa only [hJ_tang, hJ_vert] using heq⟩
            rw [← hm_fr, frontier_ball x₀ hr.ne'] at hm2
            exact C.mem_image_toCoord.mp hm2.1
      rw [BoundaryGraphChart.matchesCylinder_iff]
      refine ⟨Set.ext fun w ↦ ?_, Set.ext fun w ↦ ?_⟩
      · refine ⟨fun ⟨him, hw⟩ ↦ ⟨hw, ?_⟩, fun ⟨hw, hlt⟩ ↦ ⟨?_, hw⟩⟩
        · have hx := mem_sphericalShell_iff.mp (C'.mem_image_toCoord.mp him)
          rw [hfrom'] at hx
          have hnb : C.fromCoord (J w) ∉ ball x₀ r := by
            rw [mem_ball, dist_eq_norm]
            linarith [hx.1]
          have hns : C.fromCoord (J w) ∉ sphere x₀ r := by
            rw [mem_sphere, dist_eq_norm]
            exact hx.1.ne'
          have h1 : ¬ C.profile (tangentialCoord w) < -verticalCoord w :=
            ((hball_iff w hw).1).not.mp hnb
          have h2 : ¬ -verticalCoord w = C.profile (tangentialCoord w) :=
            ((hball_iff w hw).2).not.mp hns
          change -C.profile (tangentialCoord w) < verticalCoord w
          have hle1 : -verticalCoord w ≤ C.profile (tangentialCoord w) := not_lt.mp h1
          have hlt2 : -verticalCoord w < C.profile (tangentialCoord w) :=
            lt_of_le_of_ne hle1 h2
          linarith
        · refine C'.mem_image_toCoord.mpr (mem_sphericalShell_iff.mpr ⟨?_, hnear w hw⟩)
          rw [hfrom']
          change -C.profile (tangentialCoord w) < verticalCoord w at hlt
          have hnb : C.fromCoord (J w) ∉ ball x₀ r :=
            ((hball_iff w hw).1).not.mpr (by linarith)
          have hns : C.fromCoord (J w) ∉ sphere x₀ r :=
            ((hball_iff w hw).2).not.mpr (by linarith)
          rw [mem_ball, dist_eq_norm, not_lt] at hnb
          rw [mem_sphere, dist_eq_norm] at hns
          exact lt_of_le_of_ne hnb (Ne.symm hns)
      · refine ⟨fun ⟨him, hw⟩ ↦ ⟨hw, ?_⟩, fun ⟨hw, heq⟩ ↦ ⟨?_, hw⟩⟩
        · have hx_fr : C'.fromCoord w ∈ frontier (sphericalShell x₀ r R) :=
            C'.mem_image_toCoord.mp him
          rw [frontier_sphericalShell hr hrR] at hx_fr
          have hxs : C.fromCoord (J w) ∈ sphere x₀ r := by
            rw [← hfrom']
            exact hx_fr.resolve_left fun hsR ↦ (hnear w hw).ne (mem_sphere_iff_norm.mp hsR)
          have heq' := ((hball_iff w hw).2).mp hxs
          change verticalCoord w = -C.profile (tangentialCoord w)
          linarith
        · refine C'.mem_image_toCoord.mpr ?_
          rw [frontier_sphericalShell hr hrR, hfrom']
          refine Or.inr (((hball_iff w hw).2).mpr ?_)
          change verticalCoord w = -C.profile (tangentialCoord w) at heq
          linarith

/-- Counterexample to the unrepaired bounded-domain statement in every dimension $n \ge 2$:
$\Omega = B(0, 2) \setminus \overline{B(0, 1)}$ and $u(x) = -\|x\|^2$ satisfy all hypotheses of
`\label{radially-symmetric-bounded-domain-thm}` with $\lambda_\nu = 0$, yet $\Omega$ is not a ball
and $u$ is not radially symmetric about any point $x_0 \in \Omega$. -/
theorem annulus_counterexample_bounded_domain {n : ℕ} (hn : 2 ≤ n) :
    let Ω : Set (EuclideanSpace ℝ (Fin n)) := sphericalShell 0 1 2
    let u : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ -‖x‖ ^ 2
    IsBoundedCkHolderDomain 2 0 Ω ∧
      IsConnected Ω ∧
      ContDiffOn ℝ 2 u (closure Ω) ∧
      (∀ ν ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        IsPlaneSymmetricSet ν 0 Ω ∧
        (∀ x ∈ movingCap ν 0 Ω, 0 < fderiv ℝ u x ν) ∧
        (∀ x ∈ reflectedCap ν 0 Ω, fderiv ℝ u x ν < 0) ∧
        IsPlaneSymmetricFunOn ν 0 Ω u) ∧
      (∀ (x₀ : EuclideanSpace ℝ (Fin n)) (R : ℝ), Ω ≠ ball x₀ R) ∧
      (∀ x₀ ∈ Ω, ¬ IsRadiallySymmetricOn x₀ Ω u) := by
  intro Ω u
  have hn_pos : 0 < n := by omega
  have hfderiv_u : ∀ x ν : EuclideanSpace ℝ (Fin n), fderiv ℝ u x ν = -2 * ⟪x, ν⟫ := fun x ν ↦ by
    have hfd : HasFDerivAt u (-(2 • innerSL ℝ x)) x := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.neg
    rw [hfd.fderiv]
    simp [two_smul]
    ring
  refine ⟨isBoundedCkHolderDomain_sphericalShell hn (by omega) le_rfl zero_le_one 0 zero_lt_one
      one_lt_two,
    isConnected_sphericalShell hn 0 zero_lt_one one_lt_two,
    (contDiff_norm_sq ℝ).neg.contDiffOn, fun ν hν ↦ ?_, fun x₀ R hEq ↦ ?_, fun x₀ hx₀ hrad ↦ ?_⟩
  · have hν1 : ‖ν‖ = 1 := mem_sphere_zero_iff_norm.mp hν
    have hsymΩ : IsPlaneSymmetricSet ν 0 Ω := by
      rw [isPlaneSymmetricSet_iff]
      intro x
      have hnorm : ‖movingPlaneReflect ν 0 x - 0‖ = ‖x - 0‖ :=
        norm_movingPlaneReflect_sub_of_mem_movingPlane hν1
          (mem_movingPlane_iff.mpr (inner_zero_left ν)) x
      simp only [Ω, mem_sphericalShell_iff, hnorm]
    refine ⟨hsymΩ, fun x hx ↦ ?_, fun x hx ↦ ?_, ?_⟩
    · have hlt := (mem_movingCap_iff.mp hx).2
      rw [hfderiv_u]
      linarith
    · have hgt := ((mem_reflectedCap_iff_inner_gt hν1 hsymΩ).mp hx).2
      rw [hfderiv_u]
      linarith
    · rw [isPlaneSymmetricFunOn_iff]
      intro x _
      have hnorm : ‖movingPlaneReflect ν 0 x - 0‖ = ‖x - 0‖ :=
        norm_movingPlaneReflect_sub_of_mem_movingPlane hν1
          (mem_movingPlane_iff.mpr (inner_zero_left ν)) x
      simp only [sub_zero] at hnorm
      dsimp only [u]
      rw [hnorm]
  · rcases le_or_gt R 0 with hR | hR
    · rw [ball_eq_empty.mpr hR] at hEq
      exact (isConnected_sphericalShell hn 0 zero_lt_one one_lt_two).nonempty.ne_empty hEq
    · have h0_not : (0 : EuclideanSpace ℝ (Fin n)) ∉ Ω := by
        simp [Ω, mem_sphericalShell_iff]
      let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn_pos⟩ 1
      have he₀ : ‖e₀‖ = 1 := by simp [e₀]
      have hp : ((3 : ℝ) / 2) • e₀ ∈ ball x₀ R := by
        rw [← hEq, mem_sphericalShell_iff, sub_zero, norm_smul,
          Real.norm_of_nonneg (by positivity), he₀, mul_one]
        exact ⟨by norm_num, by norm_num⟩
      have hq : -(((3 : ℝ) / 2) • e₀) ∈ ball x₀ R := by
        rw [← hEq, mem_sphericalShell_iff, sub_zero, norm_neg, norm_smul,
          Real.norm_of_nonneg (by positivity), he₀, mul_one]
        exact ⟨by norm_num, by norm_num⟩
      have hmid : (2 : ℝ)⁻¹ • (((3 : ℝ) / 2) • e₀) + (2 : ℝ)⁻¹ • (-(((3 : ℝ) / 2) • e₀)) ∈
          ball x₀ R :=
        convex_ball x₀ R hp hq (by positivity) (by positivity) (by norm_num)
      simp only [smul_neg, add_neg_cancel, ← hEq] at hmid
      exact h0_not hmid
  · rw [mem_sphericalShell_iff, sub_zero] at hx₀
    have hx₀_pos : 0 < ‖x₀‖ := zero_lt_one.trans hx₀.1
    let dir : EuclideanSpace ℝ (Fin n) := ‖x₀‖⁻¹ • x₀
    have hdir : ‖dir‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx₀_pos.le), inv_mul_cancel₀ hx₀_pos.ne']
    let ρ : ℝ := min (‖x₀‖ - 1) (2 - ‖x₀‖) / 2
    have hρ_pos : 0 < ρ := half_pos (lt_min (sub_pos.mpr hx₀.1) (sub_pos.mpr hx₀.2))
    have hρ1 : ρ < ‖x₀‖ - 1 :=
      (half_lt_self (lt_min (sub_pos.mpr hx₀.1) (sub_pos.mpr hx₀.2))).trans_le (min_le_left _ _)
    have hρ2 : ρ < 2 - ‖x₀‖ :=
      (half_lt_self (lt_min (sub_pos.mpr hx₀.1) (sub_pos.mpr hx₀.2))).trans_le (min_le_right _ _)
    let x₁ : EuclideanSpace ℝ (Fin n) := x₀ + ρ • dir
    let x₂ : EuclideanSpace ℝ (Fin n) := x₀ - ρ • dir
    have hx₀_eq : x₀ = ‖x₀‖ • dir := by
      dsimp only [dir]
      rw [smul_smul, mul_inv_cancel₀ hx₀_pos.ne', one_smul]
    have hx₁_norm : ‖x₁‖ = ‖x₀‖ + ρ := by
      calc ‖x₁‖ = ‖(‖x₀‖ + ρ) • dir‖ := by dsimp only [x₁]; rw [add_smul, ← hx₀_eq]
        _ = ‖x₀‖ + ρ := by rw [norm_smul, Real.norm_of_nonneg (by linarith), hdir, mul_one]
    have hx₂_norm : ‖x₂‖ = ‖x₀‖ - ρ := by
      calc ‖x₂‖ = ‖(‖x₀‖ - ρ) • dir‖ := by dsimp only [x₂]; rw [sub_smul, ← hx₀_eq]
        _ = ‖x₀‖ - ρ := by rw [norm_smul, Real.norm_of_nonneg (by linarith), hdir, mul_one]
    have hx₁_mem : x₁ ∈ Ω := by
      rw [mem_sphericalShell_iff, sub_zero, hx₁_norm]
      exact ⟨by linarith, by linarith⟩
    have hx₂_mem : x₂ ∈ Ω := by
      rw [mem_sphericalShell_iff, sub_zero, hx₂_norm]
      exact ⟨by linarith, by linarith⟩
    have hdist_eq : ‖x₁ - x₀‖ = ‖x₂ - x₀‖ := by
      simp [x₁, x₂, norm_smul]
    have hueq := (isRadiallySymmetricOn_iff.mp hrad) x₁ hx₁_mem x₂ hx₂_mem hdist_eq
    dsimp only [u] at hueq
    rw [hx₁_norm, hx₂_norm] at hueq
    nlinarith

end RegularOpenAndShell

section CentroidAndDichotomy

variable {n : ℕ}

/-- Lebesgue centroid of a bounded positive-measure domain $\Omega \subseteq \mathbb{R}^n$: if
$\Omega$ is symmetric about $T_{\lambda_\nu}^\nu$ ($\|\nu\| = 1$), then its centroid lies on
$T_{\lambda_\nu}^\nu$. -/
private lemma centroid_inner_eq_of_isPlaneSymmetricSet {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) (hne : Ω.Nonempty)
    {ν : EuclideanSpace ℝ (Fin n)} {l : ℝ} (hν : ‖ν‖ = 1) (hsym : IsPlaneSymmetricSet ν l Ω) :
    ⟪WithLp.toLp 2 fun i : Fin n ↦ (volume.real Ω)⁻¹ * ∫ x in Ω, x i, ν⟫ = l := by
  let x₀ : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 fun i : Fin n ↦ (volume.real Ω)⁻¹ * ∫ x in Ω, x i
  change ⟪x₀, ν⟫ = l
  obtain ⟨B, hB⟩ := hbdd.subset_closedBall 0
  have hint_cont : ∀ g : EuclideanSpace ℝ (Fin n) → ℝ, Continuous g → IntegrableOn g Ω volume :=
    fun g hg ↦ (hg.continuousOn.integrableOn_compact (isCompact_closedBall 0 B)).mono_set hB
  have hvol_pos : 0 < volume Ω := hopen.measure_pos volume hne
  have hvol_fin : volume Ω < ⊤ :=
    (measure_mono hB).trans_lt
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) B).measure_lt_top
  have hvreal_pos : 0 < volume.real Ω :=
    ENNReal.toReal_pos hvol_pos.ne' hvol_fin.ne
  have hx₀_inner : ⟪x₀, ν⟫ = (volume.real Ω)⁻¹ * ∫ x in Ω, ⟪x, ν⟫ := by
    have hsum_fn : (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪x, ν⟫) =
        fun x ↦ ∑ i : Fin n, ν i * x i := by
      ext x
      rw [PiLp.inner_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by simp
    have hint_sum : ∫ x in Ω, (∑ i : Fin n, ν i * x i) =
        ∑ i : Fin n, ∫ x in Ω, ν i * x i :=
      integral_finsetSum Finset.univ fun i _ ↦
        hint_cont _ (continuous_const.mul (EuclideanSpace.proj i).continuous)
    rw [PiLp.inner_apply, hsum_fn, hint_sum]
    simp only [x₀, RCLike.inner_apply, conj_trivial, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_const_mul]
    ring
  let R := movingPlaneReflectEquiv hν l
  have hR_mp : MeasurePreserving R volume volume := by
    have hfn : (R : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =
        (fun y ↦ y + (2 * l) • ν) ∘ movingPlaneLinearReflect hν := by
      ext x j
      simp only [Function.comp_apply, R, movingPlaneReflectEquiv_apply, movingPlaneReflect_def,
        movingPlaneLinearReflect_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
        smul_eq_mul]
      ring
    rw [hfn]
    exact (measurePreserving_add_right volume ((2 * l) • ν)).comp
      (movingPlaneLinearReflect hν).measurePreserving
  have hpre : R ⁻¹' Ω = Ω := by
    ext x
    simpa only [mem_preimage, R, movingPlaneReflectEquiv_apply] using
      (isPlaneSymmetricSet_iff.mp hsym x).symm
  have hint_eq : ∫ x in Ω, ⟪R x, ν⟫ = ∫ x in Ω, ⟪x, ν⟫ := by
    have h1 := hR_mp.setIntegral_preimage_emb R.toHomeomorph.measurableEmbedding
      (fun y ↦ ⟪y, ν⟫) Ω
    rwa [hpre] at h1
  have hint_refl : ∫ x in Ω, ⟪R x, ν⟫ = 2 * l * volume.real Ω - ∫ x in Ω, ⟪x, ν⟫ := by
    have hfn : (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪R x, ν⟫) =
        fun x ↦ (2 * l) - ⟪x, ν⟫ := by
      ext x
      rw [show R x = movingPlaneReflect ν l x from movingPlaneReflectEquiv_apply hν l x]
      exact inner_movingPlaneReflect hν l x
    have h_const_int : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin n) ↦ 2 * l) Ω volume :=
      integrableOn_const hvol_fin.ne
    have h_inn_int : IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪x, ν⟫) Ω volume :=
      hint_cont (fun x ↦ ⟪x, ν⟫) (Continuous.inner continuous_id continuous_const)
    rw [hfn]
    change ∫ x in Ω, (2 * l) - ⟪x, ν⟫ = 2 * l * volume.real Ω - ∫ x in Ω, ⟪x, ν⟫
    rw [integral_sub h_const_int h_inn_int, setIntegral_const, smul_eq_mul,
      mul_comm (volume.real Ω)]
  have hint_val : ∫ x in Ω, ⟪x, ν⟫ = l * volume.real Ω := by linarith
  rw [hx₀_inner, hint_val]
  field_simp [hvreal_pos.ne']

/-- Classification of bounded connected $C^{k,\gamma}$ domains that are radially symmetric about
$x_0$: $\Omega$ is either an open ball centered at $x_0$ ($x_0 \in \Omega$) or an open concentric
spherical shell ($x_0 \notin \Omega$). -/
private lemma eq_ball_or_sphericalShell_of_isRadiallySymmetricSet {k : ℕ} {γ : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hΩ : IsBoundedCkHolderDomain k γ Ω) (hconn : IsConnected Ω)
    (hrad : IsRadiallySymmetricSet x₀ Ω) :
    (x₀ ∈ Ω ∧ ∃ R > 0, Ω = ball x₀ R) ∨
      (x₀ ∉ Ω ∧ ∃ r R : ℝ, 0 < r ∧ r < R ∧ Ω = sphericalShell x₀ r R) := by
  have hn_pos : 0 < n := by have := hΩ.two_le_dim; omega
  let I : Set ℝ := (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x - x₀‖) '' Ω
  have hI_ne : I.Nonempty := hΩ.nonempty.image _
  have hI_conn : IsConnected I :=
    hconn.image _ (continuous_id.sub continuous_const).norm.continuousOn
  obtain ⟨B, hB⟩ := hΩ.isBounded.subset_closedBall x₀
  have hI_bdd : BddAbove I :=
    ⟨B, fun _ ⟨x, hx, hρ⟩ ↦ by subst hρ; simpa only [mem_closedBall, dist_eq_norm] using hB hx⟩
  have hI_nn : ∀ ρ ∈ I, 0 ≤ ρ := fun _ ⟨x, _, hρ⟩ ↦ hρ ▸ norm_nonneg _
  -- Every positive radius in `I` has an open interval neighborhood inside `I`.
  have hI_nhd : ∀ ρ ∈ I, 0 < ρ → ∃ δ > 0, Ioo (ρ - δ) (ρ + δ) ⊆ I := by
    rintro _ ⟨y, hyΩ, rfl⟩ hy_pos
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hΩ.isOpen y hyΩ
    let δ : ℝ := min (ε / 2) (‖y - x₀‖ / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hε) (half_pos hy_pos)
    refine ⟨δ, hδ_pos, fun s hs ↦ ?_⟩
    have hs_pos : 0 < s := by
      have : δ ≤ ‖y - x₀‖ / 2 := min_le_right _ _
      linarith [hs.1]
    let z : EuclideanSpace ℝ (Fin n) := x₀ + (s / ‖y - x₀‖) • (y - x₀)
    have hzy : ‖z - y‖ < ε := by
      have hsub : z - y = (s / ‖y - x₀‖ - 1) • (y - x₀) := by
        dsimp only [z]
        rw [sub_smul, one_smul]
        abel
      have heq : |s / ‖y - x₀‖ - 1| * ‖y - x₀‖ = |s - ‖y - x₀‖| := by
        rw [show s / ‖y - x₀‖ - 1 = (s - ‖y - x₀‖) / ‖y - x₀‖ by field_simp [hy_pos.ne'],
          abs_div, abs_of_pos hy_pos, div_mul_cancel₀ _ hy_pos.ne']
      rw [hsub, norm_smul, Real.norm_eq_abs, heq, abs_lt]
      have hδ_le : δ ≤ ε / 2 := min_le_left _ _
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    refine ⟨z, hball (by rwa [mem_ball, dist_eq_norm]), ?_⟩
    dsimp only
    rw [show z - x₀ = (s / ‖y - x₀‖) • (y - x₀) from add_sub_cancel_left _ _, norm_smul,
      Real.norm_of_nonneg (div_nonneg hs_pos.le hy_pos.le), div_mul_cancel₀ _ hy_pos.ne']
  let R : ℝ := sSup I
  have hR_pos : 0 < R := by
    obtain ⟨y, hy⟩ := hΩ.nonempty
    rcases eq_or_ne y x₀ with rfl | hne
    · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hΩ.isOpen y hy
      let z : EuclideanSpace ℝ (Fin n) := y + (ε / 2) • EuclideanSpace.single ⟨0, hn_pos⟩ 1
      have hz_norm : ‖z - y‖ = ε / 2 := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (half_pos hε).le]
        simp
      have hzΩ : z ∈ Ω := hball (by rw [mem_ball, dist_eq_norm, hz_norm]; exact half_lt_self hε)
      exact (half_pos hε).trans_le (le_csSup hI_bdd ⟨z, hzΩ, hz_norm⟩)
    · have hy_pos : 0 < ‖y - x₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      exact hy_pos.trans_le (le_csSup hI_bdd ⟨y, hy, rfl⟩)
  have hR_notMem : R ∉ I := fun hRI ↦ by
    obtain ⟨δ, hδ, hsub⟩ := hI_nhd R hRI hR_pos
    have hmem : R + δ / 2 ∈ I := hsub ⟨by linarith, by linarith⟩
    linarith [le_csSup hI_bdd hmem]
  have hlt_R : ∀ ρ ∈ I, ρ < R := fun ρ hρ ↦
    lt_of_le_of_ne (le_csSup hI_bdd hρ) fun heq ↦ hR_notMem (heq ▸ hρ)
  by_cases hx₀ : x₀ ∈ Ω
  · refine Or.inl ⟨hx₀, R, hR_pos, Set.ext fun x ↦ ?_⟩
    rw [mem_ball, dist_eq_norm]
    refine ⟨fun hx ↦ hlt_R ‖x - x₀‖ ⟨x, hx, rfl⟩, fun hlt ↦ ?_⟩
    rcases eq_or_lt_of_le (norm_nonneg (x - x₀)) with h0 | hpos
    · rw [sub_eq_zero.mp (norm_eq_zero.mp h0.symm)]
      exact hx₀
    · obtain ⟨ρ₁, hρ₁I, hρ₁_gt⟩ := (lt_csSup_iff hI_bdd hI_ne).mp hlt
      have h0I : (0 : ℝ) ∈ I := ⟨x₀, hx₀, by simp⟩
      have hmemI : ‖x - x₀‖ ∈ I :=
        hI_conn.isPreconnected.Icc_subset h0I hρ₁I ⟨hpos.le, hρ₁_gt.le⟩
      rcases hmemI with ⟨y, hyΩ, hy_eq⟩
      exact ((isRadiallySymmetricSet_iff.mp hrad) x y hy_eq.symm).mpr hyΩ
  · refine Or.inr ⟨hx₀, ?_⟩
    have h0_notMem : (0 : ℝ) ∉ I := by
      rintro ⟨y, hyΩ, hy0⟩
      exact hx₀ (sub_eq_zero.mp (norm_eq_zero.mp hy0) ▸ hyΩ)
    have hI_pos : ∀ ρ ∈ I, 0 < ρ := fun ρ hρ ↦
      lt_of_le_of_ne (hI_nn ρ hρ) fun h0 ↦ h0_notMem (h0 ▸ hρ)
    have hI_bddBelow : BddBelow I := ⟨0, hI_nn⟩
    let r : ℝ := sInf I
    have hr_nn : 0 ≤ r := le_csInf hI_ne hI_nn
    have hr_notMem : r ∉ I := fun hrI ↦ by
      obtain ⟨δ, hδ, hsub⟩ := hI_nhd r hrI (hI_pos r hrI)
      have hmem : r - δ / 2 ∈ I := hsub ⟨by linarith, by linarith⟩
      linarith [csInf_le hI_bddBelow hmem]
    have hgt_r : ∀ ρ ∈ I, r < ρ := fun ρ hρ ↦
      lt_of_le_of_ne (csInf_le hI_bddBelow hρ) fun heq ↦ hr_notMem (heq.symm ▸ hρ)
    have hrR : r < R := by
      obtain ⟨ρ₀, hρ₀⟩ := hI_ne
      exact (hgt_r ρ₀ hρ₀).trans (hlt_R ρ₀ hρ₀)
    have hshell_eq : Ω = sphericalShell x₀ r R := by
      ext x
      rw [mem_sphericalShell_iff]
      refine ⟨fun hx ↦ ⟨hgt_r _ ⟨x, hx, rfl⟩, hlt_R _ ⟨x, hx, rfl⟩⟩, fun ⟨hxr, hxR⟩ ↦ ?_⟩
      obtain ⟨ρ₁, hρ₁I, hρ₁_lt⟩ := (csInf_lt_iff hI_bddBelow hI_ne).mp hxr
      obtain ⟨ρ₂, hρ₂I, hρ₂_gt⟩ := (lt_csSup_iff hI_bdd hI_ne).mp hxR
      have hmemI : ‖x - x₀‖ ∈ I :=
        hI_conn.isPreconnected.Icc_subset hρ₁I hρ₂I ⟨hρ₁_lt.le, hρ₂_gt.le⟩
      rcases hmemI with ⟨y, hyΩ, hy_eq⟩
      exact ((isRadiallySymmetricSet_iff.mp hrad) x y hy_eq.symm).mpr hyΩ
    have hr_pos : 0 < r := by
      refine lt_of_le_of_ne hr_nn fun hr0 ↦ hx₀ ?_
      have hsub_cl : ball x₀ R ⊆ closure Ω := by
        intro z hz
        rcases eq_or_ne z x₀ with rfl | hne
        · rw [Metric.mem_closure_iff]
          intro ε hε
          let δ : ℝ := min (ε / 2) (R / 2)
          have hδ_pos : 0 < δ := lt_min (half_pos hε) (half_pos hR_pos)
          let w : EuclideanSpace ℝ (Fin n) := z + δ • EuclideanSpace.single ⟨0, hn_pos⟩ 1
          have hw_norm : ‖w - z‖ = δ := by
            rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ_pos.le]
            simp
          refine ⟨w, ?_, by rw [dist_eq_norm, norm_sub_rev, hw_norm]; exact
            (min_le_left _ _).trans_lt (half_lt_self hε)⟩
          rw [hshell_eq, mem_sphericalShell_iff, ← hr0, hw_norm]
          exact ⟨hδ_pos, (min_le_right _ _).trans_lt (half_lt_self hR_pos)⟩
        · refine subset_closure ?_
          rw [hshell_eq, mem_sphericalShell_iff, ← hr0]
          exact ⟨norm_pos_iff.mpr (sub_ne_zero.mpr hne),
            by simpa [mem_ball, dist_eq_norm] using hz⟩
      have hx₀_int : x₀ ∈ interior (closure Ω) :=
        interior_maximal hsub_cl isOpen_ball (mem_ball_self hR_pos)
      rwa [interior_closure_eq_of_isBoundedCkHolderDomain hΩ] at hx₀_int
    exact ⟨r, R, hr_pos, hrR, hshell_eq⟩

/-- Strict radial decrease of $u$ on a ball or concentric spherical shell $\Omega$ when
$\partial_\nu u < 0$ holds on $\widetilde{\Sigma}_{\langle x_0, \nu \rangle}^\nu$ for all
$\nu \in S^{n-1}$. -/
private lemma strict_radial_decrease_on_ball_or_shell {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hopen : IsOpen Ω) (hu : ContDiffOn ℝ 2 u (closure Ω))
    (hrad : IsRadiallySymmetricOn x₀ Ω u)
    (hray_mem : ∀ {a b : ℝ} {ν : EuclideanSpace ℝ (Fin n)}, ‖ν‖ = 1 → 0 ≤ a → a ≤ b →
      x₀ + a • ν ∈ Ω → x₀ + b • ν ∈ Ω → ∀ t ∈ Icc a b, x₀ + t • ν ∈ Ω)
    (hneg : ∀ ν ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      IsPlaneSymmetricSet ν ⟪x₀, ν⟫ Ω ∧
      ∀ z ∈ reflectedCap ν ⟪x₀, ν⟫ Ω, fderiv ℝ u z ν < 0) :
    ∀ x ∈ Ω, ∀ y ∈ Ω, ‖x - x₀‖ < ‖y - x₀‖ → u y < u x := by
  intro x hx y hy hlt
  have hy_pos : 0 < ‖y - x₀‖ := (norm_nonneg _).trans_lt hlt
  let ν : EuclideanSpace ℝ (Fin n) := ‖y - x₀‖⁻¹ • (y - x₀)
  have hν : ‖ν‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hy_pos.le), inv_mul_cancel₀ hy_pos.ne']
  have hν_sp : ν ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := mem_sphere_zero_iff_norm.mpr hν
  have hy_eq : x₀ + ‖y - x₀‖ • ν = y := by
    dsimp only [ν]
    rw [smul_smul, mul_inv_cancel₀ hy_pos.ne', one_smul, add_sub_cancel]
  let x' : EuclideanSpace ℝ (Fin n) := x₀ + ‖x - x₀‖ • ν
  have hx'_norm : ‖x' - x₀‖ = ‖x - x₀‖ := by
    rw [show x' - x₀ = ‖x - x₀‖ • ν from add_sub_cancel_left _ _, norm_smul, hν, mul_one,
      Real.norm_of_nonneg (norm_nonneg _)]
  have hx'_mem : x' ∈ Ω := by
    by_cases heq : x = x'
    · rwa [← heq]
    · obtain ⟨hμ_sp, href⟩ := movingPlaneReflect_bisector heq hx'_norm.symm
      rw [← href]
      exact (isPlaneSymmetricSet_iff.mp (hneg _ hμ_sp).1 x).mp hx
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ x₀ + t • ν
  have hγ_mem : ∀ t ∈ Icc ‖x - x₀‖ ‖y - x₀‖, γ t ∈ Ω :=
    hray_mem hν (norm_nonneg _) hlt.le hx'_mem (by rwa [hy_eq])
  have hγ_cont : ContinuousOn (u ∘ γ) (Icc ‖x - x₀‖ ‖y - x₀‖) :=
    hu.continuousOn.comp (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
      fun t ht ↦ subset_closure (hγ_mem t ht)
  have hanti : StrictAntiOn (u ∘ γ) (Icc ‖x - x₀‖ ‖y - x₀‖) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _) hγ_cont fun t ht ↦ by
      rw [interior_Icc] at ht
      have ht_pos : 0 < t := (norm_nonneg _).trans_lt ht.1
      have hγt_Ω : γ t ∈ Ω := hγ_mem t ⟨ht.1.le, ht.2.le⟩
      have hud : DifferentiableAt ℝ u (γ t) :=
        (hu.contDiffAt (Filter.mem_of_superset (hopen.mem_nhds hγt_Ω) subset_closure))
          |>.differentiableAt (by norm_num)
      have hlin : HasDerivAt γ ν t := by
        convert ((hasDerivAt_id' t).smul_const ν).const_add x₀ using 1
        simp
      rw [(hud.hasFDerivAt.comp_hasDerivAt t hlin).deriv]
      refine (hneg ν hν_sp).2 (γ t)
        ((mem_reflectedCap_iff_inner_gt hν (hneg ν hν_sp).1).mpr ⟨hγt_Ω, ?_⟩)
      simp only [γ, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hν, one_pow,
        mul_one]
      linarith
  have hlt_u : u (γ ‖y - x₀‖) < u (γ ‖x - x₀‖) :=
    hanti (left_mem_Icc.mpr hlt.le) (right_mem_Icc.mpr hlt.le) hlt
  have hux' : u x' = u x := (isRadiallySymmetricOn_iff.mp hrad) x' hx'_mem x hx hx'_norm
  rwa [show γ ‖y - x₀‖ = y from hy_eq, show γ ‖x - x₀‖ = x' from rfl, hux'] at hlt_u

/-- Complete dichotomy under the verbatim hypotheses of
`\label{radially-symmetric-bounded-domain-thm}`: all reflection hyperplanes $T_{\lambda_\nu}^\nu$
meet at a single point $x_0 \in \mathbb{R}^n$, $u$ is radially symmetric and strictly radially
decreasing on $\Omega$ about $x_0$, and $\Omega$ is either an open ball $B(x_0, R)$ ($x_0 \in
\Omega$) or an open spherical shell $B(x_0, R) \setminus \overline{B(x_0, r)}$ ($0 < r < R$,
$x_0 \notin \Omega$). -/
theorem radially_symmetric_bounded_domain_dichotomy {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ : IsBoundedCkHolderDomain 2 0 Ω)
    (hconn : IsConnected Ω)
    (hu : ContDiffOn ℝ 2 u (closure Ω))
    (hmp : ∀ ν ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ∃ l : ℝ,
      IsPlaneSymmetricSet ν l Ω ∧
      (∀ x ∈ movingCap ν l Ω, 0 < fderiv ℝ u x ν) ∧
      (∀ x ∈ reflectedCap ν l Ω, fderiv ℝ u x ν < 0) ∧
      IsPlaneSymmetricFunOn ν l Ω u) :
    ∃ x₀ : EuclideanSpace ℝ (Fin n),
      IsRadiallySymmetricSet x₀ Ω ∧
      IsRadiallySymmetricOn x₀ Ω u ∧
      (∀ x ∈ Ω, ∀ y ∈ Ω, ‖x - x₀‖ < ‖y - x₀‖ → u y < u x) ∧
      ((x₀ ∈ Ω ∧ ∃ R > 0, Ω = ball x₀ R) ∨
        (x₀ ∉ Ω ∧ ∃ r R : ℝ, 0 < r ∧ r < R ∧ Ω = sphericalShell x₀ r R)) := by
  let x₀ : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 fun i : Fin n ↦ (volume.real Ω)⁻¹ * ∫ x in Ω, x i
  have hall : ∀ ν ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      IsPlaneSymmetricSet ν ⟪x₀, ν⟫ Ω ∧
      (∀ x ∈ movingCap ν ⟪x₀, ν⟫ Ω, 0 < fderiv ℝ u x ν) ∧
      (∀ x ∈ reflectedCap ν ⟪x₀, ν⟫ Ω, fderiv ℝ u x ν < 0) ∧
      IsPlaneSymmetricFunOn ν ⟪x₀, ν⟫ Ω u := fun ν hν ↦ by
    obtain ⟨l, hsΩ, hpos, hneg, hsu⟩ := hmp ν hν
    have hl : ⟪x₀, ν⟫ = l :=
      centroid_inner_eq_of_isPlaneSymmetricSet hΩ.isOpen hΩ.isBounded hΩ.nonempty
        (mem_sphere_zero_iff_norm.mp hν) hsΩ
    rw [hl]
    exact ⟨hsΩ, hpos, hneg, hsu⟩
  have hrad_set : IsRadiallySymmetricSet x₀ Ω :=
    isRadiallySymmetricSet_of_forall_unit_plane fun ν hν ↦ (hall ν hν).1
  have hrad_u : IsRadiallySymmetricOn x₀ Ω u :=
    isRadiallySymmetricOn_of_forall_unit_plane (fun ν hν ↦ (hall ν hν).1)
      (fun ν hν ↦ (hall ν hν).2.2.2)
  have hdich := eq_ball_or_sphericalShell_of_isRadiallySymmetricSet hΩ hconn hrad_set
  have hray : ∀ {a b : ℝ} {ν : EuclideanSpace ℝ (Fin n)}, ‖ν‖ = 1 → 0 ≤ a → a ≤ b →
      x₀ + a • ν ∈ Ω → x₀ + b • ν ∈ Ω → ∀ t ∈ Icc a b, x₀ + t • ν ∈ Ω := by
    intro a b ν hν ha _ hxa hxb t ht
    have ht_nn : 0 ≤ t := ha.trans ht.1
    rcases hdich with ⟨_, R, _, hball⟩ | ⟨_, r, R, _, _, hshell⟩
    · rw [hball, mem_ball, dist_eq_norm] at hxb ⊢
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_nn, hν, mul_one]
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (ha.trans (ht.1.trans ht.2)), hν,
        mul_one] at hxb
      exact ht.2.trans_lt hxb
    · rw [hshell, mem_sphericalShell_iff] at hxa hxb ⊢
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ha, hν, mul_one] at hxa
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (ha.trans (ht.1.trans ht.2)), hν,
        mul_one] at hxb
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_nn, hν, mul_one]
      exact ⟨hxa.1.trans_le ht.1, ht.2.trans_lt hxb.2⟩
  refine ⟨x₀, hrad_set, hrad_u, strict_radial_decrease_on_ball_or_shell hΩ.isOpen hu hrad_u hray
    (fun ν hν ↦ ⟨(hall ν hν).1, (hall ν hν).2.2.1⟩), hdich⟩

end CentroidAndDichotomy

section RepairedTheorems

variable {n : ℕ}

/-- Repaired bounded-domain radial symmetry theorem under constant boundary values (including
Dirichlet boundary conditions $u = 0$ on $\partial\Omega$): if $u$ is constant along
$\partial\Omega$, the concentric-shell obstruction is excluded and $\Omega$ is an open ball
centered at $x_0 \in \Omega$. -/
theorem radially_symmetric_bounded_domain_of_const_frontier {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ : IsBoundedCkHolderDomain 2 0 Ω)
    (hconn : IsConnected Ω)
    (hu : ContDiffOn ℝ 2 u (closure Ω))
    (hconst : ∃ c₀ : ℝ, ∀ x ∈ frontier Ω, u x = c₀)
    (hmp : ∀ ν ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ∃ l : ℝ,
      IsPlaneSymmetricSet ν l Ω ∧
      (∀ x ∈ movingCap ν l Ω, 0 < fderiv ℝ u x ν) ∧
      (∀ x ∈ reflectedCap ν l Ω, fderiv ℝ u x ν < 0) ∧
      IsPlaneSymmetricFunOn ν l Ω u) :
    ∃ x₀ ∈ Ω, (∃ R > 0, Ω = ball x₀ R) ∧ IsRadiallySymmetricOn x₀ Ω u := by
  have hn_pos : 0 < n := by have := hΩ.two_le_dim; omega
  obtain ⟨x₀, _, hrad_u, _, hdich⟩ :=
    radially_symmetric_bounded_domain_dichotomy hΩ hconn hu hmp
  rcases hdich with ⟨hx₀, hball⟩ | ⟨_, r, R, hr, hrR, hshell⟩
  · exact ⟨x₀, hx₀, hball, hrad_u⟩
  · exfalso
    obtain ⟨c₀, hc₀⟩ := hconst
    let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn_pos⟩ 1
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    have he₀_sp : e₀ ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := mem_sphere_zero_iff_norm.mpr he₀
    obtain ⟨l, hsΩ, hpos, _, _⟩ := hmp e₀ he₀_sp
    have hl : l = ⟪x₀, e₀⟫ := by
      have hcent := centroid_inner_eq_of_isPlaneSymmetricSet hΩ.isOpen hΩ.isBounded hΩ.nonempty
        he₀ hsΩ
      have hx₀_eq : (WithLp.toLp 2 fun i : Fin n ↦ (volume.real Ω)⁻¹ * ∫ x in Ω, x i) = x₀ := by
        have hc_sym : ∀ i : Fin n, IsPlaneSymmetricSet (EuclideanSpace.single i 1) (x₀ i) Ω := by
          intro i
          rw [hshell, isPlaneSymmetricSet_iff]
          intro x
          have hxi : ⟪x₀, EuclideanSpace.single i (1 : ℝ)⟫ = x₀ i := by
            rw [EuclideanSpace.inner_single_right]
            simp
          have hnorm := norm_movingPlaneReflect_sub_of_mem_movingPlane
            (by simp : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1)
            (mem_movingPlane_iff.mpr hxi) x
          simp only [mem_sphericalShell_iff]
          rw [hnorm]
        ext i
        have hci := centroid_inner_eq_of_isPlaneSymmetricSet hΩ.isOpen hΩ.isBounded hΩ.nonempty
          (by simp : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1) (hc_sym i)
        rwa [EuclideanSpace.inner_single_right, one_mul, RCLike.conj_to_real] at hci
      rw [hx₀_eq] at hcent
      exact hcent.symm
    let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ x₀ + t • e₀
    have hγ_cl : ∀ t ∈ Icc (-R) (-r), γ t ∈ closure Ω := fun t ht ↦ by
      rcases eq_or_lt_of_le ht.1 with rfl | hgt_R
      · refine frontier_subset_closure ?_
        rw [hshell, frontier_sphericalShell hr hrR]
        refine Or.inl (mem_sphere_iff_norm.mpr ?_)
        rw [show γ (-R) - x₀ = (-R) • e₀ from add_sub_cancel_left _ _, norm_smul, norm_neg,
          Real.norm_of_nonneg (hr.trans hrR).le, he₀, mul_one]
      · rcases eq_or_lt_of_le ht.2 with rfl | hlt_r
        · refine frontier_subset_closure ?_
          rw [hshell, frontier_sphericalShell hr hrR]
          refine Or.inr (mem_sphere_iff_norm.mpr ?_)
          rw [show γ (-r) - x₀ = (-r) • e₀ from add_sub_cancel_left _ _, norm_smul, norm_neg,
            Real.norm_of_nonneg hr.le, he₀, mul_one]
        · refine subset_closure ?_
          rw [hshell, mem_sphericalShell_iff, show γ t - x₀ = t • e₀ from add_sub_cancel_left _ _,
            norm_smul, he₀, mul_one, Real.norm_eq_abs, abs_of_neg (by linarith)]
          exact ⟨by linarith, by linarith⟩
    have hγ_cont : ContinuousOn (u ∘ γ) (Icc (-R) (-r)) :=
      hu.continuousOn.comp (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
        hγ_cl
    have hmono : StrictMonoOn (u ∘ γ) (Icc (-R) (-r)) :=
      strictMonoOn_of_deriv_pos (convex_Icc _ _) hγ_cont fun t ht ↦ by
        rw [interior_Icc] at ht
        have hγt_Ω : γ t ∈ Ω := by
          rw [hshell, mem_sphericalShell_iff, show γ t - x₀ = t • e₀ from add_sub_cancel_left _ _,
            norm_smul, he₀, mul_one, Real.norm_eq_abs, abs_of_neg (by linarith [ht.2, hr])]
          exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
        have hud : DifferentiableAt ℝ u (γ t) :=
          (hu.contDiffAt (Filter.mem_of_superset (hΩ.isOpen.mem_nhds hγt_Ω) subset_closure))
            |>.differentiableAt (by norm_num)
        have hlin : HasDerivAt γ e₀ t := by
          convert ((hasDerivAt_id' t).smul_const e₀).const_add x₀ using 1
          simp
        rw [(hud.hasFDerivAt.comp_hasDerivAt t hlin).deriv]
        refine hpos (γ t) (mem_movingCap_iff.mpr ⟨hγt_Ω, ?_⟩)
        rw [hl]
        simp only [γ, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he₀,
          one_pow, mul_one]
        linarith [ht.2]
    have hlt_end : u (γ (-R)) < u (γ (-r)) :=
      hmono (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith)) (by linarith)
    have hfr_R : γ (-R) ∈ frontier Ω := by
      rw [hshell, frontier_sphericalShell hr hrR]
      refine Or.inl (mem_sphere_iff_norm.mpr ?_)
      rw [show γ (-R) - x₀ = (-R) • e₀ from add_sub_cancel_left _ _, norm_smul, norm_neg,
        Real.norm_of_nonneg (hr.trans hrR).le, he₀, mul_one]
    have hfr_r : γ (-r) ∈ frontier Ω := by
      rw [hshell, frontier_sphericalShell hr hrR]
      refine Or.inr (mem_sphere_iff_norm.mpr ?_)
      rw [show γ (-r) - x₀ = (-r) • e₀ from add_sub_cancel_left _ _, norm_smul, norm_neg,
        Real.norm_of_nonneg hr.le, he₀, mul_one]
    rw [hc₀ _ hfr_R, hc₀ _ hfr_r] at hlt_end
    exact lt_irrefl c₀ hlt_end

/-- Repaired bounded-domain radial symmetry theorem under explicit membership in $\Omega$ of the
coordinate symmetry-plane intersection $(\lambda_1, \dots, \lambda_n) \in \Omega$. -/
theorem radially_symmetric_bounded_domain_of_coord_center_mem {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ : IsBoundedCkHolderDomain 2 0 Ω)
    (hconn : IsConnected Ω)
    (hu : ContDiffOn ℝ 2 u (closure Ω))
    (hcenter : ∃ x₀ ∈ Ω, ∀ i : Fin n, IsPlaneSymmetricSet (EuclideanSpace.single i 1) (x₀ i) Ω)
    (hmp : ∀ ν ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ∃ l : ℝ,
      IsPlaneSymmetricSet ν l Ω ∧
      (∀ x ∈ movingCap ν l Ω, 0 < fderiv ℝ u x ν) ∧
      (∀ x ∈ reflectedCap ν l Ω, fderiv ℝ u x ν < 0) ∧
      IsPlaneSymmetricFunOn ν l Ω u) :
    ∃ x₀ ∈ Ω, (∃ R > 0, Ω = ball x₀ R) ∧ IsRadiallySymmetricOn x₀ Ω u := by
  obtain ⟨x₀, hx₀_mem, hx₀_sym⟩ := hcenter
  have hx₀_diff : DifferentiableAt ℝ u x₀ :=
    (hu.contDiffAt (Filter.mem_of_superset (hΩ.isOpen.mem_nhds hx₀_mem) subset_closure))
      |>.differentiableAt (by norm_num)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hΩ.isOpen x₀ hx₀_mem
  have hfderiv_zero : fderiv ℝ u x₀ = 0 := by
    have hcoord0 : ∀ i : Fin n, fderiv ℝ u x₀ (EuclideanSpace.single i 1) = 0 := fun i ↦ by
      let ei : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i 1
      have hei : ‖ei‖ = 1 := by simp [ei]
      obtain ⟨li, hsym_i, hpos_i, hneg_i, _⟩ := hmp ei (mem_sphere_zero_iff_norm.mpr hei)
      have hli_eq : li = x₀ i := by
        have h1 := centroid_inner_eq_of_isPlaneSymmetricSet hΩ.isOpen hΩ.isBounded hΩ.nonempty
          hei hsym_i
        have h2 := centroid_inner_eq_of_isPlaneSymmetricSet hΩ.isOpen hΩ.isBounded hΩ.nonempty
          hei (hx₀_sym i)
        linarith
      let φ : ℝ → ℝ := fun t ↦ u (x₀ + t • ei)
      have hφ_deriv0 : HasDerivAt φ (fderiv ℝ u x₀ ei) 0 := by
        have hlin : HasDerivAt (fun t : ℝ ↦ x₀ + t • ei) ei 0 := by
          convert ((hasDerivAt_id' (0 : ℝ)).smul_const ei).const_add x₀ using 1
          simp
        have hd0 : HasFDerivAt u (fderiv ℝ u x₀) (x₀ + (0 : ℝ) • ei) := by
          simpa only [zero_smul, add_zero] using hx₀_diff.hasFDerivAt
        exact hd0.comp_hasDerivAt 0 hlin
      have hloc_max : IsLocalMax φ 0 := by
        filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hε) hε] with t ht
        have hγ_mem : ∀ s ∈ Ioo (-ε) ε, x₀ + s • ei ∈ Ω := fun s hs ↦
          hball (by
            rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hei, mul_one,
              Real.norm_eq_abs, abs_lt]
            exact hs)
        have hφ_hd : ∀ s ∈ Ioo (-ε) ε,
            HasDerivAt φ (fderiv ℝ u (x₀ + s • ei) ei) s := fun s hs ↦ by
          have hsd : DifferentiableAt ℝ u (x₀ + s • ei) :=
            (hu.contDiffAt (Filter.mem_of_superset (hΩ.isOpen.mem_nhds (hγ_mem s hs))
              subset_closure)).differentiableAt (by norm_num)
          have hlin : HasDerivAt (fun r : ℝ ↦ x₀ + r • ei) ei s := by
            convert ((hasDerivAt_id' s).smul_const ei).const_add x₀ using 1
            simp
          exact hsd.hasFDerivAt.comp_hasDerivAt s hlin
        rcases lt_trichotomy t 0 with hlt | rfl | hgt
        · have hm := monotoneOn_of_deriv_nonneg (convex_Icc t 0)
            (fun s hs ↦ (hφ_hd s ⟨lt_of_lt_of_le ht.1 hs.1,
              lt_of_le_of_lt hs.2 hε⟩).continuousAt.continuousWithinAt)
            (fun s hs ↦ by
              rw [interior_Icc] at hs
              exact (hφ_hd s ⟨ht.1.trans hs.1,
                hs.2.trans hε⟩).differentiableAt.differentiableWithinAt)
            fun s hs ↦ by
              rw [interior_Icc] at hs
              have hsI : s ∈ Ioo (-ε) ε := ⟨ht.1.trans hs.1, hs.2.trans hε⟩
              rw [(hφ_hd s hsI).deriv]
              refine (hpos_i (x₀ + s • ei) (mem_movingCap_iff.mpr ⟨hγ_mem s hsI, ?_⟩)).le
              rw [hli_eq, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hei,
                one_pow, mul_one, EuclideanSpace.inner_single_right]
              simp only [RCLike.conj_to_real, one_mul]
              linarith [hs.2]
          exact hm (left_mem_Icc.mpr hlt.le) (right_mem_Icc.mpr hlt.le) hlt.le
        · exact le_rfl
        · have ha := antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
            (fun s hs ↦ (hφ_hd s ⟨lt_of_lt_of_le (neg_lt_zero.mpr hε) hs.1,
              lt_of_le_of_lt hs.2 ht.2⟩).continuousAt.continuousWithinAt)
            (fun s hs ↦ by
              rw [interior_Icc] at hs
              exact (hφ_hd s ⟨(neg_lt_zero.mpr hε).trans hs.1,
                hs.2.trans ht.2⟩).differentiableAt.differentiableWithinAt)
            fun s hs ↦ by
              rw [interior_Icc] at hs
              have hsI : s ∈ Ioo (-ε) ε := ⟨(neg_lt_zero.mpr hε).trans hs.1, hs.2.trans ht.2⟩
              rw [(hφ_hd s hsI).deriv]
              refine (hneg_i (x₀ + s • ei)
                ((mem_reflectedCap_iff_inner_gt hei hsym_i).mpr ⟨hγ_mem s hsI, ?_⟩)).le
              rw [hli_eq, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hei,
                one_pow, mul_one, EuclideanSpace.inner_single_right]
              simp only [RCLike.conj_to_real, one_mul]
              linarith [hs.1]
          exact ha (left_mem_Icc.mpr hgt.le) (right_mem_Icc.mpr hgt.le) hgt.le
      exact hloc_max.hasDerivAt_eq_zero hφ_deriv0
    ext v
    have hv_eq : v = ∑ i : Fin n, v i • EuclideanSpace.single i (1 : ℝ) := by
      ext j
      simp [Pi.single_apply]
    conv_lhs => rw [hv_eq]
    simp [map_sum, map_smul, hcoord0]
  have hall : ∀ ν ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      IsPlaneSymmetricSet ν ⟪x₀, ν⟫ Ω ∧ IsPlaneSymmetricFunOn ν ⟪x₀, ν⟫ Ω u := fun ν hν ↦ by
    obtain ⟨l, hsΩ, hpos, hneg, hsu⟩ := hmp ν hν
    have hν1 : ‖ν‖ = 1 := mem_sphere_zero_iff_norm.mp hν
    have hl : l = ⟪x₀, ν⟫ := by
      rcases lt_trichotomy ⟪x₀, ν⟫ l with hlt | heq | hgt
      · exfalso
        have h1 := hpos x₀ (mem_movingCap_iff.mpr ⟨hx₀_mem, hlt⟩)
        rw [hfderiv_zero, zero_apply] at h1
        exact lt_irrefl 0 h1
      · exact heq.symm
      · exfalso
        have h1 := hneg x₀ ((mem_reflectedCap_iff_inner_gt hν1 hsΩ).mpr ⟨hx₀_mem, hgt⟩)
        rw [hfderiv_zero, zero_apply] at h1
        exact lt_irrefl 0 h1
    rw [← hl]
    exact ⟨hsΩ, hsu⟩
  have hrad_set : IsRadiallySymmetricSet x₀ Ω :=
    isRadiallySymmetricSet_of_forall_unit_plane fun ν hν ↦ (hall ν hν).1
  have hrad_u : IsRadiallySymmetricOn x₀ Ω u :=
    isRadiallySymmetricOn_of_forall_unit_plane (fun ν hν ↦ (hall ν hν).1)
      (fun ν hν ↦ (hall ν hν).2)
  rcases eq_ball_or_sphericalShell_of_isRadiallySymmetricSet hΩ hconn hrad_set with
    ⟨_, hball⟩ | ⟨hx₀_not, _⟩
  · exact ⟨x₀, hx₀_mem, hball, hrad_u⟩
  · exact (hx₀_not hx₀_mem).elim

/-- Repaired bounded-domain radial symmetry theorem under convexity of $\Omega$: every bounded
convex $C^2$ domain satisfying the moving-plane hypotheses contains its coordinate symmetry-plane
intersection $x_0$ and is an open ball centered at $x_0$. -/
theorem radially_symmetric_bounded_domain_of_convex {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ : IsBoundedCkHolderDomain 2 0 Ω)
    (hconv : Convex ℝ Ω)
    (hu : ContDiffOn ℝ 2 u (closure Ω))
    (hmp : ∀ ν ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ∃ l : ℝ,
      IsPlaneSymmetricSet ν l Ω ∧
      (∀ x ∈ movingCap ν l Ω, 0 < fderiv ℝ u x ν) ∧
      (∀ x ∈ reflectedCap ν l Ω, fderiv ℝ u x ν < 0) ∧
      IsPlaneSymmetricFunOn ν l Ω u) :
    ∃ x₀ ∈ Ω, (∃ R > 0, Ω = ball x₀ R) ∧ IsRadiallySymmetricOn x₀ Ω u := by
  let ei : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦ EuclideanSpace.single i 1
  have hei : ∀ i : Fin n, ‖ei i‖ = 1 := fun i ↦ by simp [ei]
  choose li hli using fun i : Fin n ↦ hmp (ei i) (mem_sphere_zero_iff_norm.mpr (hei i))
  let x₀ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 li
  obtain ⟨z₀, hz₀⟩ := hΩ.nonempty
  have hmid_mem : ∀ k ≤ n,
      (WithLp.toLp 2 fun j : Fin n ↦ if j.1 < k then li j else z₀ j) ∈ Ω := by
    intro k hk
    induction k with
    | zero =>
      have heq : (WithLp.toLp 2 fun j : Fin n ↦ if j.1 < 0 then li j else z₀ j) = z₀ := by
        ext j
        simp
      rwa [heq]
    | succ k ih =>
      have hkn : k < n := Nat.lt_of_succ_le hk
      let i : Fin n := ⟨k, hkn⟩
      let zk : EuclideanSpace ℝ (Fin n) :=
        WithLp.toLp 2 fun j : Fin n ↦ if j.1 < k then li j else z₀ j
      have hzk : zk ∈ Ω := ih (Nat.le_of_succ_le hk)
      have href_zk : movingPlaneReflect (ei i) (li i) zk ∈ Ω :=
        ((isPlaneSymmetricSet_iff.mp (hli i).1) zk).mp hzk
      have hmid := hconv hzk href_zk (by positivity : (0 : ℝ) ≤ 2⁻¹)
        (by positivity : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
      have heq : (2 : ℝ)⁻¹ • zk + (2 : ℝ)⁻¹ • movingPlaneReflect (ei i) (li i) zk =
          WithLp.toLp 2 fun j : Fin n ↦ if j.1 < k + 1 then li j else z₀ j := by
        have hin : ⟪zk, ei i⟫ = z₀ i := by
          rw [EuclideanSpace.inner_single_right]
          simp [zk, i]
        ext j
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, movingPlaneReflect_def,
          PiLp.sub_apply, hin, ei, PiLp.single_apply, zk]
        by_cases hj : j.1 = k
        · have hj_eq : j = i := Fin.ext hj
          rw [hj_eq]
          simp only [i]
          split_ifs with h1 h2 h3 <;> first | omega | ring
        · have hne : j ≠ i := fun h ↦ hj (congrArg Fin.val h)
          have hlt_iff : j.1 < k + 1 ↔ j.1 < k := by omega
          simp only [hne, ↓reduceIte, mul_zero, sub_zero, hlt_iff]
          split_ifs <;> ring
      rwa [heq] at hmid
  have hx₀_mem : x₀ ∈ Ω := by
    have hall := hmid_mem n le_rfl
    have heq : (WithLp.toLp 2 fun j : Fin n ↦ if j.1 < n then li j else z₀ j) = x₀ := by
      ext j
      simp [x₀]
    rwa [heq] at hall
  exact radially_symmetric_bounded_domain_of_coord_center_mem hΩ ⟨hΩ.nonempty, hconv.isPreconnected⟩
    hu ⟨x₀, hx₀_mem, fun i ↦ (hli i).1⟩ hmp

end RepairedTheorems

end Papers.arxiv_2409_10834
