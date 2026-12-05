module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Václav Kryštof, "Functions on a convex set which are both ω-semiconvex and ω-semiconcave II",
arXiv:2403.14901 (v1), https://arxiv.org/abs/2403.14901v1. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Convex.Recession.Basic

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Affine.AsymptoticCone
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Recession Cones, Linear Projections, and Planar Reductions

This file develops the properties of recession cones of open convex sets in finite-dimensional
Euclidean spaces `EuclideanSpace ℝ (Fin n)`, including Rockafellar's closed-image and recession
cone preservation theorem under linear maps, inductive projection onto `ℝ²`, and planar normal
forms for open convex sets with one-dimensional recession cone span.

## Main declarations

* `recessionCone_eq_recessionCone_closure`: equality of the recession cones of a nonempty
  open convex set and its closure.
* `isClosed_recessionCone_of_isOpen_convex`: closedness of the recession cone of a nonempty
  open convex set.
* `mem_recessionCone_iff_exists_ray`: single-ray characterization of the recession cone of
  a nonempty open convex set.
* `one_le_finrank_span_recessionCone`: unbounded open convex sets have nontrivial recession
  cone.
* `finrank_span_recessionCone_eq_iff`: full-dimensionality of the recession cone span is
  equivalent to containing a translated cone with nonempty interior.
* `isClosed_image_and_recessionCone_of_isClosed_convex`: Rockafellar's theorem on closed
  linear images and recession cones of closed convex sets.
* `recessionCone_linear_image_eq`: recession cone of a surjective linear image of a nonempty
  open convex set under the lineality-kernel condition.
* `exists_linear_surj_recessionCone_eq`: existence of a linear surjection onto `ℝ²`
  preserving the recession cone and sending it into the first coordinate axis.
* `exists_concave_envelope_of_planar_ray_recession`: planar half-ray reduction to a concave
  sublinear envelope.
* `exists_linearEquiv_strip_of_planar_line_recession`: planar full-line reduction to the
  horizontal strip `ℝ × (0, 1)`.

## Source correspondence

* `le_rec` (arXiv:2403.14901v1, lines 212–221): `recessionCone_eq_recessionCone_closure`,
  `isClosed_recessionCone_of_isOpen_convex`, `mem_recessionCone_iff_exists_ray`,
  `one_le_finrank_span_recessionCone`, `finrank_span_recessionCone_eq_iff`.
* `le_rock` (arXiv:2403.14901v1, lines 233–243):
  `isClosed_image_and_recessionCone_of_isClosed_convex`, `recessionCone_linear_image_eq`.
* `le_projection` (arXiv:2403.14901v1, lines 830–877): `exists_linear_surj_recessionCone_eq`.
* `th_main` planar cases (a) and (b) (arXiv:2403.14901v1, lines 897–906):
  `exists_concave_envelope_of_planar_ray_recession`,
  `exists_linearEquiv_strip_of_planar_line_recession`.
-/

public section

open Filter Set
open scoped Pointwise Topology

namespace Papers.arxiv_2403_14901

section BasicProperties

private lemma mem_asymptoticCone_of_ray {n : ℕ}
    {G : Set (EuclideanSpace ℝ (Fin n))} {a v : EuclideanSpace ℝ (Fin n)}
    (hray : ∀ t : ℝ, 0 ≤ t → a + t • v ∈ G) :
    v ∈ asymptoticCone ℝ G := by
  rw [mem_asymptoticCone_iff]
  refine tendsto_id.atTop_smul_const_tendsto_asymptoticNhds v
    |>.asymptoticNhds_vadd_const a |>.frequently (Eventually.frequently ?_)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  simpa [vadd_eq_add, add_comm] using hray t ht

/-- For a nonempty open convex set `G` in `ℝ^n`, its recession cone equals the recession cone of
its closure. -/
theorem recessionCone_eq_recessionCone_closure {n : ℕ}
    {G : Set (EuclideanSpace ℝ (Fin n))}
    (hG_open : IsOpen G) (hG_conv : Convex ℝ G) (hG_ne : G.Nonempty) :
    Set.recessionCone ℝ G = Set.recessionCone ℝ (closure G) := by
  have hcl := hG_conv.closure.recessionCone_eq_asymptoticCone isClosed_closure hG_ne.closure
  rw [asymptoticCone_closure] at hcl
  ext v
  constructor
  · intro hv
    obtain ⟨p, hp⟩ := hG_ne
    have hasymp : v ∈ asymptoticCone ℝ G :=
      mem_asymptoticCone_of_ray fun t ht ↦ (Set.mem_recessionCone.mp hv) p hp t ht
    exact SetLike.mem_coe.mp (hcl.symm ▸ hasymp)
  · intro hv
    have hasymp : v ∈ asymptoticCone ℝ G := hcl ▸ SetLike.mem_coe.mpr hv
    rw [Set.mem_recessionCone]
    intro p hp t ht
    simpa [vadd_eq_add, add_comm] using
      hG_conv.smul_vadd_mem_of_mem_nhds_of_mem_asymptoticCone ht (hG_open.mem_nhds hp) hasymp

/-- The recession cone of a nonempty open convex set in `ℝ^n` is closed. -/
theorem isClosed_recessionCone_of_isOpen_convex {n : ℕ}
    {G : Set (EuclideanSpace ℝ (Fin n))}
    (hG_open : IsOpen G) (hG_conv : Convex ℝ G) (hG_ne : G.Nonempty) :
    IsClosed (Set.recessionCone ℝ G : Set (EuclideanSpace ℝ (Fin n))) := by
  rw [recessionCone_eq_recessionCone_closure hG_open hG_conv hG_ne]
  exact Set.isClosed_recessionCone isClosed_closure

/-- A vector `v` belongs to the recession cone of a nonempty open convex set `G` in `ℝ^n` if and
only if `G` contains a single nonnegative ray in direction `v`. -/
theorem mem_recessionCone_iff_exists_ray {n : ℕ}
    {G : Set (EuclideanSpace ℝ (Fin n))}
    (hG_open : IsOpen G) (hG_conv : Convex ℝ G) (hG_ne : G.Nonempty)
    {v : EuclideanSpace ℝ (Fin n)} :
    v ∈ Set.recessionCone ℝ G ↔ ∃ a ∈ G, ∀ t : ℝ, 0 ≤ t → a + t • v ∈ G := by
  constructor
  · intro hv
    obtain ⟨a, ha⟩ := hG_ne
    exact ⟨a, ha, fun t ht ↦ (Set.mem_recessionCone.mp hv) a ha t ht⟩
  · rintro ⟨a, _, hray⟩
    have hasymp : v ∈ asymptoticCone ℝ G := mem_asymptoticCone_of_ray hray
    rw [Set.mem_recessionCone]
    intro p hp t ht
    simpa [vadd_eq_add, add_comm] using
      hG_conv.smul_vadd_mem_of_mem_nhds_of_mem_asymptoticCone ht (hG_open.mem_nhds hp) hasymp

/-- If `G ⊆ ℝ^n` is an unbounded open convex set, then the linear span of its recession cone has
dimension at least `1`. -/
theorem one_le_finrank_span_recessionCone {n : ℕ}
    {G : Set (EuclideanSpace ℝ (Fin n))}
    (hG_open : IsOpen G) (hG_conv : Convex ℝ G) (hG_unb : ¬ Bornology.IsBounded G) :
    1 ≤ Module.finrank ℝ
      (Submodule.span ℝ (Set.recessionCone ℝ G : Set (EuclideanSpace ℝ (Fin n)))) := by
  have hG_ne : G.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    exact hG_unb (h ▸ Bornology.isBounded_empty)
  obtain ⟨v, hv_ne, hv_asymp⟩ := not_bounded_iff_exists_ne_zero_mem_asymptoticCone.mp hG_unb
  have hv_rec : v ∈ Set.recessionCone ℝ G := by
    rw [recessionCone_eq_recessionCone_closure hG_open hG_conv hG_ne]
    have hcl := hG_conv.closure.recessionCone_eq_asymptoticCone isClosed_closure hG_ne.closure
    rw [asymptoticCone_closure] at hcl
    exact SetLike.mem_coe.mp (hcl.symm ▸ hv_asymp)
  have hne : Submodule.span ℝ (Set.recessionCone ℝ G : Set (EuclideanSpace ℝ (Fin n))) ≠ ⊥ := by
    intro hbot
    have hmem : v ∈ (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :=
      hbot ▸ Submodule.subset_span (SetLike.mem_coe.mpr hv_rec)
    exact hv_ne hmem
  exact Nat.one_le_iff_ne_zero.mpr (mt Submodule.finrank_eq_zero.mp hne)

/-- For a nonempty open convex set `G ⊆ ℝ^n`, the span of its recession cone has full dimension
`n` if and only if `G` contains a translate of a positive cone with nonempty interior. -/
theorem finrank_span_recessionCone_eq_iff {n : ℕ}
    {G : Set (EuclideanSpace ℝ (Fin n))}
    (hG_open : IsOpen G) (hG_conv : Convex ℝ G) (hG_ne : G.Nonempty) :
    Module.finrank ℝ
        (Submodule.span ℝ (Set.recessionCone ℝ G : Set (EuclideanSpace ℝ (Fin n)))) = n ↔
      ∃ (C : Set (EuclideanSpace ℝ (Fin n))) (b : EuclideanSpace ℝ (Fin n)),
        (∀ x ∈ C, ∀ l : ℝ, 0 < l → l • x ∈ C) ∧
        (interior C).Nonempty ∧
        ∀ x ∈ C, b + x ∈ G := by
  constructor
  · intro hrank
    have htop : Submodule.span ℝ
        (Set.recessionCone ℝ G : Set (EuclideanSpace ℝ (Fin n))) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [hrank, finrank_euclideanSpace_fin])
    obtain ⟨B, hB_sub, hB_span, hB_ind⟩ := exists_linearIndependent ℝ
      (Set.recessionCone ℝ G : Set (EuclideanSpace ℝ (Fin n)))
    have hB_top :
        Submodule.span ℝ (Set.range (Subtype.val : B → EuclideanSpace ℝ (Fin n))) = ⊤ := by
      rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hB_span, htop]
    let eB := Module.Basis.mk hB_ind hB_top.ge
    have _ : Finite B := hB_ind.finite
    let _ : Fintype B := Fintype.ofFinite B
    let C : Set (EuclideanSpace ℝ (Fin n)) := {x | ∀ i : B, 0 < eB.repr x i}
    obtain ⟨b, hb⟩ := hG_ne
    refine ⟨C, b, ?_, ?_, ?_⟩
    · intro x hx l hl i
      rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
      exact mul_pos hl (hx i)
    · have hC_open : IsOpen C := by
        have hC_eq : C = ⋂ i : B, (fun x ↦ eB.repr x i) ⁻¹' Set.Ioi (0 : ℝ) := by
          ext x; simp [C]
        rw [hC_eq]
        refine isOpen_iInter_of_finite fun i ↦ isOpen_Ioi.preimage ?_
        exact ((Finsupp.lapply i).comp eB.repr.toLinearMap).continuous_of_finiteDimensional
      rw [hC_open.interior_eq]
      classical
      refine ⟨∑ i : B, eB i, fun i ↦ ?_⟩
      have hrepr : eB.repr (∑ j : B, eB j) i = ∑ j : B, eB.repr (eB j) i := by
        rw [map_sum]; exact Finset.sum_apply' i
      rw [hrepr, Finset.sum_eq_single i]
      · simp
      · intro j _ hji; rw [Module.Basis.repr_self]; exact Finsupp.single_eq_of_ne hji.symm
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · intro x hx
      have hx_rec : x ∈ Set.recessionCone ℝ G := by
        have hx_sum : x = ∑ i : B, eB.repr x i • (i : EuclideanSpace ℝ (Fin n)) := by
          simpa [eB, Module.Basis.coe_mk] using (eB.sum_repr x).symm
        rw [hx_sum]
        refine Submodule.sum_mem (Set.recessionCone ℝ G) fun i _ ↦ ?_
        exact PointedCone.smul_mem _ (hx i).le (SetLike.mem_coe.mp (hB_sub i.2))
      simpa using (Set.mem_recessionCone.mp hx_rec) b hb 1 zero_le_one
  · rintro ⟨C, b, hC_cone, ⟨x₀, hx₀⟩, hbC⟩
    have hsub : C ⊆ (Set.recessionCone ℝ G : Set (EuclideanSpace ℝ (Fin n))) := by
      intro x hx
      rw [SetLike.mem_coe, mem_recessionCone_iff_exists_ray hG_open hG_conv hG_ne]
      refine ⟨b + x, hbC x hx, fun t ht ↦ ?_⟩
      have heq : b + x + t • x = b + (1 + t) • x := by module
      rw [heq]
      exact hbC _ (hC_cone x hx (1 + t) (by linarith))
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
    have hball_sub : Metric.ball x₀ r ⊆ (Set.recessionCone ℝ G : Set (EuclideanSpace ℝ (Fin n))) :=
      (hr_ball.trans interior_subset).trans hsub
    have htop : Submodule.span ℝ
        (Set.recessionCone ℝ G : Set (EuclideanSpace ℝ (Fin n))) = ⊤ := by
      rw [eq_top_iff]
      intro v _
      by_cases hv : v = 0
      · rw [hv]; exact Submodule.zero_mem _
      · have hnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv
        let c : ℝ := r / (2 * ‖v‖)
        have hc : 0 < c := div_pos hr_pos (by positivity)
        have hmem1 : x₀ ∈ Set.recessionCone ℝ G :=
          SetLike.mem_coe.mp (hball_sub (Metric.mem_ball_self hr_pos))
        have hmem2 : x₀ + c • v ∈ Set.recessionCone ℝ G := by
          apply SetLike.mem_coe.mp; apply hball_sub
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg hc.le]
          have hcalc : c * ‖v‖ = r / 2 := by dsimp [c]; field_simp [hnorm.ne']
          linarith
        have hv_span : c • v ∈ Submodule.span ℝ
            (Set.recessionCone ℝ G : Set (EuclideanSpace ℝ (Fin n))) := by
          have hsub_mem := Submodule.sub_mem _
            (Submodule.subset_span (R := ℝ) (SetLike.mem_coe.mpr hmem2))
            (Submodule.subset_span (R := ℝ) (SetLike.mem_coe.mpr hmem1))
          simpa using hsub_mem
        have hsmul := Submodule.smul_mem _ c⁻¹ hv_span
        rwa [inv_smul_smul₀ hc.ne'] at hsmul
    rw [htop, finrank_top, finrank_euclideanSpace_fin]

end BasicProperties

section Rockafellar

private lemma image_recessionCone_subset_recessionCone_image {n m : ℕ}
    (L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (C : Set (EuclideanSpace ℝ (Fin n))) :
    L '' (Set.recessionCone ℝ C : Set (EuclideanSpace ℝ (Fin n))) ⊆
      (Set.recessionCone ℝ (L '' C) : Set (EuclideanSpace ℝ (Fin m))) := by
  rintro _ ⟨v, hv, rfl⟩
  rw [SetLike.mem_coe, Set.mem_recessionCone]
  rintro _ ⟨x, hx, rfl⟩ t ht
  exact ⟨x + t • v, (Set.mem_recessionCone.mp hv) x hx t ht, by rw [map_add, map_smul]⟩

private lemma mem_recessionCone_of_seq_div_norm {n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {v : EuclideanSpace ℝ (Fin n)}
    (hx_mem : ∀ k, x k ∈ C)
    (hx_norm : Tendsto (fun k ↦ ‖x k‖) atTop atTop)
    (hdir : Tendsto (fun k ↦ ‖x k‖⁻¹ • x k) atTop (𝓝 v)) :
    v ∈ Set.recessionCone ℝ C := by
  have hcl := hC_conv.recessionCone_eq_asymptoticCone hC_closed ⟨x 0, hx_mem 0⟩
  apply SetLike.mem_coe.mp
  rw [hcl, mem_asymptoticCone_iff]
  refine (hx_norm.atTop_smul_nhds_tendsto_asymptoticNhds hdir).frequently (Eventually.frequently ?_)
  filter_upwards [hx_norm.eventually_gt_atTop 0] with k hk
  rw [smul_inv_smul₀ hk.ne']
  exact hx_mem k

private lemma exists_subseq_norm_atTop {n : ℕ} {x : ℕ → EuclideanSpace ℝ (Fin n)}
    (hbdd : ¬ Bornology.IsBounded (Set.range x)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Tendsto (fun k ↦ ‖x (ψ k)‖) atTop atTop := by
  have hunb : ∀ M : ℝ, ∃ k, M < ‖x k‖ := by
    intro M; by_contra h; push Not at h; apply hbdd
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨max M 0, ?_⟩
    rintro _ ⟨k, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (h k).trans (le_max_left M 0)
  have hstep : ∀ (N : ℕ) (M : ℝ), ∃ k > N, M < ‖x k‖ := by
    intro N M
    let S : ℝ := max M ((Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
      fun i ↦ ‖x i‖)
    obtain ⟨k, hk⟩ := hunb S
    have hkN : N < k := by
      by_contra hle
      have hmem : k ∈ Finset.range (N + 1) :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le (not_lt.mp hle))
      have hleS : ‖x k‖ ≤ S := le_trans (Finset.le_sup' (fun i ↦ ‖x i‖) hmem) (le_max_right _ _)
      linarith
    exact ⟨k, hkN, lt_of_le_of_lt (le_max_left _ _) hk⟩
  choose next hnext_gt hnext_norm using hstep
  let ψ : ℕ → ℕ := Nat.rec (next 0 1) fun k prev ↦ next prev (k + 2 : ℝ)
  refine ⟨ψ, strictMono_nat_of_lt_succ fun k ↦ hnext_gt (ψ k) (k + 2 : ℝ), ?_⟩
  rw [tendsto_atTop_atTop]
  intro b
  refine ⟨Nat.ceil b + 1, fun k hk ↦ ?_⟩
  cases k with
  | zero => omega
  | succ m =>
    have h1 : ((m : ℝ) + 2) < ‖x (ψ (m + 1))‖ := hnext_norm (ψ m) (m + 2 : ℝ)
    have h2 : (Nat.ceil b : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : Nat.ceil b ≤ m)
    linarith [Nat.le_ceil b]

private lemma isClosed_image_and_recessionCone_of_ker_triv {n m : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (hC_ne : C.Nonempty)
    (L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (hker : ∀ v ∈ Set.recessionCone ℝ C, L v = 0 → v = 0) :
    IsClosed (L '' C) ∧
      (Set.recessionCone ℝ (L '' C) : Set (EuclideanSpace ℝ (Fin m))) =
        L '' (Set.recessionCone ℝ C : Set (EuclideanSpace ℝ (Fin n))) := by
  have hL_cont : Continuous L := L.continuous_of_finiteDimensional
  refine ⟨?_, Subset.antisymm ?_ (image_recessionCone_subset_recessionCone_image L C)⟩
  · rw [← isSeqClosed_iff_isClosed]
    intro y z hy_mem hy_lim
    choose x hx_mem hx_eq using hy_mem
    by_cases hbdd : Bornology.IsBounded (Set.range x)
    · obtain ⟨R, hR⟩ := hbdd.subset_closedBall 0
      obtain ⟨a, _, φ, hφ_mono, hφ_lim⟩ :=
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R).tendsto_subseq
          (fun k ↦ hR ⟨k, rfl⟩)
      have ha_mem : a ∈ C :=
        hC_closed.mem_of_tendsto hφ_lim (Eventually.of_forall fun k ↦ hx_mem _)
      have hLa : L a = z := tendsto_nhds_unique ((hL_cont.tendsto a).comp hφ_lim)
        ((hy_lim.comp hφ_mono.tendsto_atTop).congr fun k ↦ (hx_eq (φ k)).symm)
      exact ⟨a, ha_mem, hLa⟩
    · obtain ⟨ψ, hψ_mono, hψ_norm⟩ := exists_subseq_norm_atTop hbdd
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hψ_norm.eventually_gt_atTop 0)
      let u : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ ‖x (ψ (k + N))‖⁻¹ • x (ψ (k + N))
      have hu_sphere : ∀ k, u k ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := fun k ↦ by
        have hpos : 0 < ‖x (ψ (k + N))‖ := hN (k + N) (Nat.le_add_left N k)
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
      obtain ⟨v, hv_sphere, φ, hφ_mono, hφ_lim⟩ :=
        (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).tendsto_subseq hu_sphere
      have hshift : Tendsto (fun k ↦ φ k + N) atTop atTop :=
        (tendsto_add_atTop_nat N).comp hφ_mono.tendsto_atTop
      have hv_rec : v ∈ Set.recessionCone ℝ C :=
        mem_recessionCone_of_seq_div_norm hC_closed hC_conv (fun k ↦ hx_mem (ψ (φ k + N)))
          (hψ_norm.comp hshift) hφ_lim
      have hLu_zero : Tendsto (fun k ↦ L (u (φ k))) atTop (𝓝 0) := by
        have hinv := tendsto_inv_atTop_zero.comp (hψ_norm.comp hshift)
        have hLy : Tendsto (fun k ↦ L (x (ψ (φ k + N)))) atTop (𝓝 z) :=
          (hy_lim.comp (hψ_mono.tendsto_atTop.comp hshift)).congr fun k ↦ (hx_eq _).symm
        have hsm := hinv.smul hLy
        rw [zero_smul] at hsm
        exact hsm.congr fun k ↦ by simp [u, map_smul]
      have hLv : L v = 0 := tendsto_nhds_unique ((hL_cont.tendsto v).comp hφ_lim) hLu_zero
      have hv0 : v = 0 := hker v hv_rec hLv
      have hv1 : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp hv_sphere
      rw [hv0, norm_zero] at hv1
      exact absurd hv1 zero_ne_one
  · intro w hw
    by_cases hw0 : w = 0
    · exact ⟨0, (Set.recessionCone ℝ C).zero_mem, by simp [hw0]⟩
    · obtain ⟨x₀, hx₀⟩ := hC_ne
      have hray : ∀ k : ℕ, L x₀ + ((k : ℝ) + 1) • w ∈ L '' C := fun k ↦
        (Set.mem_recessionCone.mp hw) (L x₀) ⟨x₀, hx₀, rfl⟩ ((k : ℝ) + 1) (by positivity)
      choose x hx_mem hx_eq using hray
      have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      have hnorm_atTop : Tendsto (fun k : ℕ ↦ ‖x k‖) atTop atTop := by
        let M : ℝ := ‖L.toContinuousLinearMap‖ + 1
        have hM_pos : 0 < M := by positivity
        rw [tendsto_atTop_atTop]
        intro B
        obtain ⟨K, hK⟩ := exists_nat_gt ((M * max B 0 + ‖L x₀‖) / ‖w‖)
        refine ⟨K, fun k hk ↦ ?_⟩
        have hdiff : L (x k) - L x₀ = ((k : ℝ) + 1) • w := by rw [hx_eq k]; abel
        have htri := norm_sub_le (L (x k)) (L x₀)
        rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity)] at htri
        have h2 : ‖L (x k)‖ ≤ M * ‖x k‖ := (L.toContinuousLinearMap.le_opNorm (x k)).trans
          (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
        have hk' : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        have h4 : M * max B 0 + ‖L x₀‖ < ((k : ℝ) + 1) * ‖w‖ :=
          (div_lt_iff₀ hw_pos).mp (by linarith)
        have h6 : max B 0 < ‖x k‖ := (mul_lt_mul_iff_right₀ hM_pos).mp (by linarith)
        exact (le_max_left B 0).trans h6.le
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hnorm_atTop.eventually_gt_atTop 0)
      let u : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ ‖x (k + N)‖⁻¹ • x (k + N)
      have hu_sphere : ∀ k, u k ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := fun k ↦ by
        have hpos : 0 < ‖x (k + N)‖ := hN (k + N) (Nat.le_add_left N k)
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
      obtain ⟨v, hv_sphere, φ, hφ_mono, hφ_lim⟩ :=
        (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).tendsto_subseq hu_sphere
      have hshift : Tendsto (fun k ↦ φ k + N) atTop atTop :=
        (tendsto_add_atTop_nat N).comp hφ_mono.tendsto_atTop
      have hv_rec : v ∈ Set.recessionCone ℝ C :=
        mem_recessionCone_of_seq_div_norm hC_closed hC_conv (fun k ↦ hx_mem (φ k + N))
          (hnorm_atTop.comp hshift) hφ_lim
      have hLv_ne : L v ≠ 0 := by
        intro h0
        have hv1 : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp hv_sphere
        rw [hker v hv_rec h0, norm_zero] at hv1
        exact zero_ne_one hv1
      let t : ℕ → ℝ := fun k ↦ (((φ k + N : ℕ) : ℝ) + 1) / ‖x (φ k + N)‖
      have hterm1 : Tendsto (fun k ↦ t k • w) atTop (𝓝 (L v)) := by
        have hterm0 : Tendsto (fun k ↦ ‖x (φ k + N)‖⁻¹ • L x₀) atTop (𝓝 0) := by
          have h := (tendsto_inv_atTop_zero.comp (hnorm_atTop.comp hshift)).smul
            (tendsto_const_nhds (x := L x₀))
          simpa only [Function.comp_def, zero_smul] using h
        have hsub_lim := ((hL_cont.tendsto v).comp hφ_lim).sub hterm0
        rw [sub_zero] at hsub_lim
        refine hsub_lim.congr fun k ↦ ?_
        dsimp [u, t]
        rw [map_smul, hx_eq (φ k + N), smul_add, add_sub_cancel_left, smul_smul, div_eq_inv_mul]
      let c : ℝ := ‖L v‖ / ‖w‖
      have ht_lim : Tendsto t atTop (𝓝 c) := by
        refine (hterm1.norm.div_const ‖w‖).congr fun k ↦ ?_
        have ht_nn : 0 ≤ t k := div_nonneg (by positivity) (norm_nonneg _)
        rw [norm_smul, Real.norm_of_nonneg ht_nn, mul_div_cancel_right₀ _ hw_pos.ne']
      have hLv_eq : L v = c • w := tendsto_nhds_unique hterm1 (ht_lim.smul tendsto_const_nhds)
      have hc_pos : 0 < c := div_pos (norm_pos_iff.mpr hLv_ne) hw_pos
      refine ⟨c⁻¹ • v, PointedCone.smul_mem _ (inv_nonneg.mpr hc_pos.le) hv_rec, ?_⟩
      rw [map_smul, hLv_eq, inv_smul_smul₀ hc_pos.ne']

/-- **Rockafellar's Theorem 9.1**: Let `C ⊆ ℝ^n` be a nonempty closed convex set and `L : ℝ^n → ℝ^m`
a linear map such that every recession direction of `C` in `ker L` belongs to the lineality space
`rec(C) ∩ (-rec(C))`. Then `L(C)` is closed and `rec(L(C)) = L(rec(C))`. -/
theorem isClosed_image_and_recessionCone_of_isClosed_convex {n m : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (hC_ne : C.Nonempty)
    (L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (hker : ∀ v ∈ Set.recessionCone ℝ C, L v = 0 → -v ∈ Set.recessionCone ℝ C) :
    IsClosed (L '' C) ∧
      (Set.recessionCone ℝ (L '' C) : Set (EuclideanSpace ℝ (Fin m))) =
        L '' (Set.recessionCone ℝ C : Set (EuclideanSpace ℝ (Fin n))) := by
  let W₀ : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
    (Set.recessionCone ℝ C).lineal ⊓ LinearMap.ker L
  let C' : Set (EuclideanSpace ℝ (Fin n)) := C ∩ (W₀ᗮ : Set (EuclideanSpace ℝ (Fin n)))
  have hC'_closed : IsClosed C' := hC_closed.inter W₀ᗮ.isClosed_of_finiteDimensional
  have hC'_conv : Convex ℝ C' := hC_conv.inter W₀ᗮ.convex
  have hC'_img : L '' C' = L '' C := by
    refine Subset.antisymm (image_mono inter_subset_left) ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hyW, z, hzW, hxyz⟩ := Submodule.exists_add_mem_mem_orthogonal (K := W₀) x
    have hz_mem : z ∈ C := by
      have hz_eq : z = x + (1 : ℝ) • (-y) := by rw [hxyz]; module
      rw [hz_eq]
      exact (Set.mem_recessionCone.mp (PointedCone.mem_lineal.mp hyW.1).2) x hx 1 zero_le_one
    have hLz : L z = L x := by
      rw [hxyz, map_add, LinearMap.mem_ker.mp hyW.2, zero_add]
    exact ⟨z, ⟨hz_mem, hzW⟩, hLz⟩
  have hC'_ne : C'.Nonempty := by
    obtain ⟨x, hx⟩ := hC_ne
    have hmem : L x ∈ L '' C' := hC'_img.symm ▸ ⟨x, hx, rfl⟩
    obtain ⟨z, hz, _⟩ := hmem
    exact ⟨z, hz⟩
  have hrec'_sub : (Set.recessionCone ℝ C' : Set (EuclideanSpace ℝ (Fin n))) ⊆
      (Set.recessionCone ℝ C : Set (EuclideanSpace ℝ (Fin n))) ∩
        (W₀ᗮ : Set (EuclideanSpace ℝ (Fin n))) := by
    intro v hv
    refine ⟨?_, ?_⟩
    · rw [SetLike.mem_coe, Set.mem_recessionCone]
      intro x hx t ht
      obtain ⟨y, hyW, z, hzW, hxyz⟩ := Submodule.exists_add_mem_mem_orthogonal (K := W₀) x
      have hz_mem : z ∈ C' := by
        refine ⟨?_, hzW⟩
        have hz_eq : z = x + (1 : ℝ) • (-y) := by rw [hxyz]; module
        rw [hz_eq]
        exact (Set.mem_recessionCone.mp (PointedCone.mem_lineal.mp hyW.1).2) x hx 1 zero_le_one
      have hzv : z + t • v ∈ C := ((Set.mem_recessionCone.mp hv) z hz_mem t ht).1
      have hxeq : x + t • v = (z + t • v) + (1 : ℝ) • y := by rw [hxyz]; module
      rw [hxeq]
      exact (Set.mem_recessionCone.mp (PointedCone.mem_lineal.mp hyW.1).1) _ hzv 1 zero_le_one
    · obtain ⟨z, hz⟩ := hC'_ne
      have hz1 : z + (1 : ℝ) • v ∈ C' := (Set.mem_recessionCone.mp hv) z hz 1 zero_le_one
      have hv_eq : v = (z + (1 : ℝ) • v) - z := by module
      rw [hv_eq]
      exact W₀ᗮ.sub_mem hz1.2 hz.2
  have hker' : ∀ v ∈ Set.recessionCone ℝ C', L v = 0 → v = 0 := by
    intro v hv hLv
    obtain ⟨hvC, hv_orth⟩ := hrec'_sub hv
    exact inner_self_eq_zero.mp (hv_orth v ⟨PointedCone.mem_lineal.mpr ⟨hvC, hker v hvC hLv⟩, hLv⟩)
  have hmain := isClosed_image_and_recessionCone_of_ker_triv hC'_closed hC'_conv hC'_ne L hker'
  rw [hC'_img] at hmain
  refine ⟨hmain.1, Subset.antisymm ?_ (image_recessionCone_subset_recessionCone_image L C)⟩
  rw [hmain.2]
  exact image_mono (hrec'_sub.trans inter_subset_left)

/-- For a nonempty open convex set `G ⊆ ℝ^n` and a surjective linear map `L : ℝ^n → ℝ^m`
satisfying the lineality-kernel condition `rec(G) ∩ ker L ⊆ rec(G) ∩ (-rec(G))`, the recession
cone of the image `L(G)` equals the image of the recession cone `L(rec(G))`. -/
theorem recessionCone_linear_image_eq {n m : ℕ}
    {G : Set (EuclideanSpace ℝ (Fin n))}
    (hG_open : IsOpen G) (hG_conv : Convex ℝ G) (hG_ne : G.Nonempty)
    (L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (hL_surj : Function.Surjective L)
    (hker : ∀ v ∈ Set.recessionCone ℝ G, L v = 0 → -v ∈ Set.recessionCone ℝ G) :
    (Set.recessionCone ℝ (L '' G) : Set (EuclideanSpace ℝ (Fin m))) =
      L '' (Set.recessionCone ℝ G : Set (EuclideanSpace ℝ (Fin n))) := by
  have hrec_cl := recessionCone_eq_recessionCone_closure hG_open hG_conv hG_ne
  have hker_cl : ∀ v ∈ Set.recessionCone ℝ (closure G), L v = 0 →
      -v ∈ Set.recessionCone ℝ (closure G) := by
    rw [← hrec_cl]; exact hker
  have hrock := isClosed_image_and_recessionCone_of_isClosed_convex
    isClosed_closure hG_conv.closure hG_ne.closure L hker_cl
  have hLG_open : IsOpen (L '' G) := L.toContinuousLinearMap.isOpenMap hL_surj G hG_open
  have hLG_conv : Convex ℝ (L '' G) := hG_conv.linear_image L
  have hLG_ne : (L '' G).Nonempty := hG_ne.image L
  have hcl_eq : closure (L '' G) = L '' closure G :=
    Subset.antisymm (closure_minimal (image_mono subset_closure) hrock.1)
      (image_closure_subset_closure_image L.continuous_of_finiteDimensional)
  calc
    (Set.recessionCone ℝ (L '' G) : Set (EuclideanSpace ℝ (Fin m)))
        = (Set.recessionCone ℝ (closure (L '' G)) : Set (EuclideanSpace ℝ (Fin m))) := by
          rw [recessionCone_eq_recessionCone_closure hLG_open hLG_conv hLG_ne]
    _ = (Set.recessionCone ℝ (L '' closure G) : Set (EuclideanSpace ℝ (Fin m))) := by rw [hcl_eq]
    _ = L '' (Set.recessionCone ℝ (closure G) : Set (EuclideanSpace ℝ (Fin n))) := hrock.2
    _ = L '' (Set.recessionCone ℝ G : Set (EuclideanSpace ℝ (Fin n))) := by rw [hrec_cl]

end Rockafellar

section Projection

private lemma exists_surj_ker_eq_span_singleton {n : ℕ}
    (w : EuclideanSpace ℝ (Fin (n + 1))) (hw : w ≠ 0) :
    ∃ L : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin n),
      Function.Surjective L ∧ LinearMap.ker L = Submodule.span ℝ ({w} : Set _) := by
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin (n + 1))) := Submodule.span ℝ ({w} : Set _)
  have hS_orth_rank : Module.finrank ℝ (Sᗮ) = n := by
    have hsum := Submodule.finrank_add_finrank_orthogonal S
    rw [finrank_euclideanSpace_fin, finrank_span_singleton hw] at hsum
    omega
  let eOrth := (stdOrthonormalBasis ℝ (Sᗮ)).toBasis.reindex (finCongr hS_orth_rank)
  let equiv : Sᗮ ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    eOrth.equiv (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (Equiv.refl (Fin n))
  let L : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    equiv.toLinearMap.comp (Submodule.orthogonalProjectionOnto Sᗮ).toLinearMap
  refine ⟨L, ?_, ?_⟩
  · intro y
    let x : Sᗮ := equiv.symm y
    refine ⟨(x : EuclideanSpace ℝ (Fin (n + 1))), ?_⟩
    change equiv (Submodule.orthogonalProjectionOnto Sᗮ (x : EuclideanSpace ℝ (Fin (n + 1)))) = y
    rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self x]
    exact equiv.apply_symm_apply y
  · ext x
    simp only [LinearMap.mem_ker, L, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
      LinearEquiv.coe_coe, map_eq_zero_iff equiv equiv.injective]
    rw [Submodule.orthogonalProjectionOnto_eq_zero_iff, Submodule.orthogonal_orthogonal]

private lemma finrank_map_sub_one_of_ker_span {n m : ℕ}
    {S : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    {L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)}
    {w : EuclideanSpace ℝ (Fin n)} (hw_S : w ∈ S) (hw_ne : w ≠ 0)
    (hker : LinearMap.ker L = Submodule.span ℝ ({w} : Set _)) :
    Module.finrank ℝ (Submodule.map L S) = Module.finrank ℝ S - 1 := by
  have hrange : LinearMap.range (L.domRestrict S) = Submodule.map L S := by
    ext y; simp [Submodule.mem_map]
  have hker_eq : LinearMap.ker (L.domRestrict S) =
      Submodule.span ℝ ({(⟨w, hw_S⟩ : S)} : Set S) := by
    ext ⟨x, hxS⟩
    simp only [LinearMap.mem_ker, LinearMap.domRestrict_apply, Submodule.mem_span_singleton]
    constructor
    · intro hLx
      have hx_span : x ∈ Submodule.span ℝ ({w} : Set _) := by rw [← hker]; exact hLx
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx_span
      exact ⟨c, rfl⟩
    · rintro ⟨c, hc⟩
      have hx_eq : x = c • w := congrArg Subtype.val hc.symm
      have hLw : L w = 0 := by
        rw [← LinearMap.mem_ker, hker]
        exact Submodule.mem_span_singleton_self w
      rw [hx_eq, map_smul, hLw, smul_zero]
  have hnull := LinearMap.finrank_range_add_finrank_ker (L.domRestrict S)
  have hwS_ne : (⟨w, hw_S⟩ : S) ≠ 0 := fun h ↦ hw_ne (congrArg Subtype.val h)
  rw [hrange, hker_eq, finrank_span_singleton hwS_ne] at hnull
  omega

private lemma exists_line_disjoint_of_pointed_cone {n : ℕ}
    {K : PointedCone ℝ (EuclideanSpace ℝ (Fin n))}
    (hK_closed : IsClosed (K : Set (EuclideanSpace ℝ (Fin n))))
    (hK_pointed : ∀ v ∈ K, -v ∈ K → v = 0)
    {b₁ b₂ : EuclideanSpace ℝ (Fin n)} (hlin : LinearIndependent ℝ ![b₁, b₂]) :
    ∃ w ∈ Submodule.span ℝ ({b₁, b₂} : Set (EuclideanSpace ℝ (Fin n))),
      w ≠ 0 ∧ ∀ v ∈ K, v ∈ Submodule.span ℝ ({w} : Set (EuclideanSpace ℝ (Fin n))) → v = 0 := by
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ Real.cos t • b₁ + Real.sin t • b₂
  have hγ_cont : Continuous γ :=
    (Real.continuous_cos.smul continuous_const).add (Real.continuous_sin.smul continuous_const)
  have hγ_ne : ∀ t : ℝ, γ t ≠ 0 := by
    intro t h0
    have hcoeff : ∀ i : Fin 2, (![Real.cos t, Real.sin t] i) = 0 :=
      Fintype.linearIndependent_iff.mp hlin _ (by simpa [Fin.sum_univ_two, γ] using h0)
    have hcos : Real.cos t = 0 := hcoeff 0
    have hsin : Real.sin t = 0 := hcoeff 1
    have h1 := Real.sin_sq_add_cos_sq t
    rw [hsin, hcos] at h1
    norm_num at h1
  let U : Set ℝ := {t | γ t ∈ K}
  let V : Set ℝ := {t | -γ t ∈ K}
  have hU_closed : IsClosed U := hK_closed.preimage hγ_cont
  have hV_closed : IsClosed V := hK_closed.preimage hγ_cont.neg
  have hex : ∃ t ∈ Set.Icc (0 : ℝ) Real.pi, t ∉ U ∧ t ∉ V := by
    classical
    by_contra hall
    push Not at hall
    have hcov : Set.Icc (0 : ℝ) Real.pi ⊆ U ∪ V := fun t ht ↦
      if htU : t ∈ U then Or.inl htU else Or.inr (hall t ht htU)
    have hdisj : Set.Icc (0 : ℝ) Real.pi ∩ (U ∩ V) = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro t ⟨_, htU, htV⟩
      exact hγ_ne t (hK_pointed (γ t) htU htV)
    have hUV := isPreconnected_iff_subset_of_disjoint_closed.mp
      (isPreconnected_Icc (a := (0 : ℝ)) (b := Real.pi)) U V hU_closed hV_closed hcov hdisj
    have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) Real.pi := ⟨le_rfl, Real.pi_pos.le⟩
    have hpi_mem : Real.pi ∈ Set.Icc (0 : ℝ) Real.pi := ⟨Real.pi_pos.le, le_rfl⟩
    have hγ0 : γ 0 = b₁ := by simp [γ]
    have hγpi : γ Real.pi = -b₁ := by simp [γ]
    rcases hUV with hU_all | hV_all
    · exact hγ_ne 0 (hγ0.trans (hK_pointed b₁ (hγ0 ▸ hU_all h0_mem) (hγpi ▸ hU_all hpi_mem)))
    · have hnb1 : -b₁ ∈ K := hγ0 ▸ hV_all h0_mem
      have hb1 : b₁ ∈ K := by
        have h : -γ Real.pi ∈ K := hV_all hpi_mem
        rwa [hγpi, neg_neg] at h
      exact hγ_ne 0 (hγ0.trans (hK_pointed b₁ hb1 hnb1))
  obtain ⟨t, _, htU, htV⟩ := hex
  refine ⟨γ t, ?_, hγ_ne t, ?_⟩
  · exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert b₁ {b₂})))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem b₁ rfl)))
  · intro v hv hv_span
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv_span
    rcases lt_trichotomy c 0 with hc | rfl | hc
    · exfalso; apply htV
      have hmem := PointedCone.smul_mem K (inv_nonneg.mpr (neg_pos.mpr hc).le) hv
      have hsc : (-c)⁻¹ * c = -1 := by field_simp [hc.ne]
      rw [smul_smul, hsc, neg_one_smul] at hmem
      exact hmem
    · simp
    · exfalso; apply htU
      have hmem := PointedCone.smul_mem K (inv_nonneg.mpr hc.le) hv
      rwa [inv_smul_smul₀ hc.ne'] at hmem

private lemma exists_linear_surj_recessionCone_eq_two
    {G : Set (EuclideanSpace ℝ (Fin 2))}
    (hG_open : IsOpen G) (hG_conv : Convex ℝ G) (hG_ne : G.Nonempty)
    (hrank1 : Module.finrank ℝ
      (Submodule.span ℝ (Set.recessionCone ℝ G : Set (EuclideanSpace ℝ (Fin 2)))) = 1) :
    ∃ L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2),
      Function.Surjective L ∧
      EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈ Set.recessionCone ℝ (L '' G) ∧
      (Set.recessionCone ℝ (L '' G) : Set (EuclideanSpace ℝ (Fin 2))) =
        L '' (Set.recessionCone ℝ G : Set (EuclideanSpace ℝ (Fin 2))) ∧
      (Set.recessionCone ℝ (L '' G) : Set (EuclideanSpace ℝ (Fin 2))) ⊆
        (Submodule.span ℝ ({EuclideanSpace.single (0 : Fin 2) (1 : ℝ)} :
          Set (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))) := by
  have hspan_ne_bot :
      Submodule.span ℝ (Set.recessionCone ℝ G : Set (EuclideanSpace ℝ (Fin 2))) ≠ ⊥ :=
    mt Submodule.finrank_eq_zero.mpr (by omega)
  have hex_v : ∃ v ∈ Set.recessionCone ℝ G, v ≠ 0 := by
    by_contra h; push Not at h; apply hspan_ne_bot
    rw [Submodule.span_eq_bot]; exact fun v hv ↦ h v (SetLike.mem_coe.mp hv)
  obtain ⟨v, hv_rec, hv_ne⟩ := hex_v
  have hspan_eq : Submodule.span ℝ (Set.recessionCone ℝ G : Set (EuclideanSpace ℝ (Fin 2))) =
      Submodule.span ℝ ({v} : Set (EuclideanSpace ℝ (Fin 2))) := by
    symm
    apply Submodule.eq_of_le_of_finrank_eq
    · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
        (Submodule.subset_span (SetLike.mem_coe.mpr hv_rec)))
    · rw [finrank_span_singleton hv_ne, hrank1]
  have horth_ne : (Submodule.span ℝ ({v} : Set (EuclideanSpace ℝ (Fin 2))))ᗮ ≠ ⊥ := by
    have hsum := Submodule.finrank_add_finrank_orthogonal
      (Submodule.span ℝ ({v} : Set (EuclideanSpace ℝ (Fin 2))))
    rw [finrank_euclideanSpace_fin, finrank_span_singleton hv_ne] at hsum
    exact mt Submodule.finrank_eq_zero.mpr (by omega)
  obtain ⟨u, hu_orth, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_ne
  have hlin_vu : LinearIndependent ℝ ![v, u] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsum : g 0 • v + g 1 • u = 0 := by simpa [Fin.sum_univ_two] using hg
    have hvu : inner ℝ v u = 0 := hu_orth v (Submodule.mem_span_singleton_self v)
    have hg1 : g 1 = 0 := by
      have hin : inner ℝ (g 0 • v + g 1 • u) u = 0 := by rw [hsum, inner_zero_left]
      rw [inner_add_left, inner_smul_left, inner_smul_left, hvu, mul_zero, zero_add] at hin
      exact (mul_eq_zero.mp (by simpa using hin)).resolve_right (mt inner_self_eq_zero.mp hu_ne)
    have hg0 : g 0 = 0 := by
      rw [hg1, zero_smul, add_zero] at hsum
      exact (smul_eq_zero.mp hsum).resolve_right hv_ne
    intro i; fin_cases i <;> assumption
  let eB : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) := Module.Basis.mk hlin_vu (by
    have hcard : Module.finrank ℝ (Submodule.span ℝ (Set.range ![v, u])) = 2 := by
      rw [finrank_span_eq_card hlin_vu, Fintype.card_fin]
    exact (Submodule.eq_top_of_finrank_eq (by rw [hcard, finrank_euclideanSpace_fin])).ge)
  let eL : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    eB.equiv (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (Equiv.refl (Fin 2))
  let L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := eL.toLinearMap
  have hLv : L v = EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
    have hv_eq : eB 0 = v := by simp [eB]
    have h0 : eL (eB 0) = (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 0 := by
      simp [eL]
    rw [← hv_eq]
    change eL (eB 0) = EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    rw [h0]
    ext i; fin_cases i <;> simp [EuclideanSpace.basisFun_apply]
  have hrec_eq : (Set.recessionCone ℝ (L '' G) : Set (EuclideanSpace ℝ (Fin 2))) =
      L '' (Set.recessionCone ℝ G : Set (EuclideanSpace ℝ (Fin 2))) :=
    recessionCone_linear_image_eq hG_open hG_conv hG_ne L eL.surjective (fun w _ hLw ↦ by
      have hw0 : w = 0 := eL.injective (by
        have hLw' : eL w = 0 := hLw
        rw [hLw', map_zero])
      rw [hw0, neg_zero]; exact (Set.recessionCone ℝ G).zero_mem)
  refine ⟨L, eL.surjective, ?_, hrec_eq, ?_⟩
  · rw [← SetLike.mem_coe, hrec_eq]; exact ⟨v, hv_rec, hLv⟩
  · rw [hrec_eq]
    rintro _ ⟨w, hw, rfl⟩
    have hw_span : w ∈ Submodule.span ℝ ({v} : Set (EuclideanSpace ℝ (Fin 2))) :=
      hspan_eq ▸ Submodule.subset_span (SetLike.mem_coe.mpr hw)
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw_span
    rw [map_smul, hLv]
    exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _)

/-- **Lemma `le_projection`**: Let `G ⊆ ℝ^n` be an open convex set whose recession cone span has
dimension `k` satisfying `1 ≤ k < n`. Then there exists a linear surjection `L : ℝ^n → ℝ²` such
that `(1, 0) ∈ rec(L(G)) = L(rec(G)) ⊆ span {(1, 0)}`. -/
theorem exists_linear_surj_recessionCone_eq : ∀ {n : ℕ}
    {G : Set (EuclideanSpace ℝ (Fin n))},
    IsOpen G → Convex ℝ G →
    1 ≤ Module.finrank ℝ
      (Submodule.span ℝ (Set.recessionCone ℝ G : Set (EuclideanSpace ℝ (Fin n)))) →
    Module.finrank ℝ
      (Submodule.span ℝ (Set.recessionCone ℝ G : Set (EuclideanSpace ℝ (Fin n)))) < n →
    ∃ L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2),
      Function.Surjective L ∧
      EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈ Set.recessionCone ℝ (L '' G) ∧
      (Set.recessionCone ℝ (L '' G) : Set (EuclideanSpace ℝ (Fin 2))) =
        L '' (Set.recessionCone ℝ G : Set (EuclideanSpace ℝ (Fin n))) ∧
      (Set.recessionCone ℝ (L '' G) : Set (EuclideanSpace ℝ (Fin 2))) ⊆
        (Submodule.span ℝ ({EuclideanSpace.single (0 : Fin 2) (1 : ℝ)} :
          Set (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro n
  induction n with
  | zero => intro G _ _ _ hlt; omega
  | succ m ih =>
    intro G hG_open hG_conv hrank_ge hrank_lt
    have hG_ne : G.Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      have htop : (Set.recessionCone ℝ (∅ : Set (EuclideanSpace ℝ (Fin (m + 1)))) :
          Set (EuclideanSpace ℝ (Fin (m + 1)))) = Set.univ := by
        rw [Set.recessionCone_empty]; rfl
      rw [h, htop, Submodule.span_univ, finrank_top, finrank_euclideanSpace_fin] at hrank_lt
      exact lt_irrefl _ hrank_lt
    by_cases hm : m ≤ 1
    · have hm1 : m = 1 := by omega
      subst hm1
      have hrank1 : Module.finrank ℝ
          (Submodule.span ℝ (Set.recessionCone ℝ G : Set (EuclideanSpace ℝ (Fin 2)))) = 1 :=
        le_antisymm (Nat.lt_succ_iff.mp hrank_lt) hrank_ge
      exact exists_linear_surj_recessionCone_eq_two hG_open hG_conv hG_ne hrank1
    · let S : Submodule ℝ (EuclideanSpace ℝ (Fin (m + 1))) :=
        Submodule.span ℝ (Set.recessionCone ℝ G : Set (EuclideanSpace ℝ (Fin (m + 1))))
      have hS_ge : 1 ≤ Module.finrank ℝ S := hrank_ge
      have hS_lt : Module.finrank ℝ S < m + 1 := hrank_lt
      let W : Submodule ℝ (EuclideanSpace ℝ (Fin (m + 1))) := (Set.recessionCone ℝ G).lineal
      have hW_le_S : W ≤ S := fun x hx ↦
        Submodule.subset_span (SetLike.mem_coe.mpr (PointedCone.mem_lineal.mp hx).1)
      have hex_L1 : ∃ L₁ : EuclideanSpace ℝ (Fin (m + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin m),
          Function.Surjective L₁ ∧
          (∀ v ∈ Set.recessionCone ℝ G, L₁ v = 0 → -v ∈ Set.recessionCone ℝ G) ∧
          1 ≤ Module.finrank ℝ (Submodule.map L₁ S) ∧
          Module.finrank ℝ (Submodule.map L₁ S) < m := by
        by_cases hk_lt : Module.finrank ℝ S < m
        · have hS_orth_ne_bot : Sᗮ ≠ ⊥ := by
            have hsum := Submodule.finrank_add_finrank_orthogonal S
            rw [finrank_euclideanSpace_fin] at hsum
            exact mt Submodule.finrank_eq_zero.mpr (by omega)
          obtain ⟨w, hw_orth, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS_orth_ne_bot
          obtain ⟨L₁, hL₁_surj, hL₁_ker⟩ := exists_surj_ker_eq_span_singleton w hw_ne
          have hS_disj : S ⊓ LinearMap.ker L₁ = ⊥ := by
            rw [hL₁_ker, eq_bot_iff]
            intro x ⟨hxS, hxw⟩
            obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hxw
            have hcw : inner ℝ (c • w) w = 0 := hw_orth (c • w) hxS
            rw [inner_smul_left] at hcw
            have hc0 : c = 0 :=
              (mul_eq_zero.mp (by simpa using hcw)).resolve_right (mt inner_self_eq_zero.mp hw_ne)
            simp [hc0]
          have hmap_rank : Module.finrank ℝ (Submodule.map L₁ S) = Module.finrank ℝ S := by
            have hker_dom : LinearMap.ker (L₁.domRestrict S) = ⊥ := by
              rw [eq_bot_iff]
              rintro ⟨x, hxS⟩ hxker
              have hx_mem : x ∈ S ⊓ LinearMap.ker L₁ := ⟨hxS, hxker⟩
              rw [hS_disj] at hx_mem
              exact Subtype.ext hx_mem
            have hrange : LinearMap.range (L₁.domRestrict S) = Submodule.map L₁ S := by
              ext y; simp [Submodule.mem_map]
            have hnull := LinearMap.finrank_range_add_finrank_ker (L₁.domRestrict S)
            rw [hrange, hker_dom, finrank_bot, add_zero] at hnull
            exact hnull
          refine ⟨L₁, hL₁_surj, ?_, by omega, by omega⟩
          intro v hv hLv
          have hv_mem : v ∈ S ⊓ LinearMap.ker L₁ :=
            ⟨Submodule.subset_span (SetLike.mem_coe.mpr hv), hLv⟩
          rw [hS_disj] at hv_mem
          have hv0 : v = 0 := hv_mem
          rw [hv0, neg_zero]; exact (Set.recessionCone ℝ G).zero_mem
        · by_cases hr0 : Module.finrank ℝ W = 0
          · have hpointed : ∀ v ∈ Set.recessionCone ℝ G, -v ∈ Set.recessionCone ℝ G → v = 0 := by
              intro v hv hnv
              have hvW : v ∈ W := PointedCone.mem_lineal.mpr ⟨hv, hnv⟩
              rw [Submodule.finrank_eq_zero.mp hr0] at hvW
              exact hvW
            let eS := Module.finBasis ℝ S
            have h0_lt : 0 < Module.finrank ℝ S := by omega
            have h1_lt : 1 < Module.finrank ℝ S := by omega
            let b₁ : EuclideanSpace ℝ (Fin (m + 1)) := eS ⟨0, h0_lt⟩
            let b₂ : EuclideanSpace ℝ (Fin (m + 1)) := eS ⟨1, h1_lt⟩
            have hlin_b : LinearIndependent ℝ ![b₁, b₂] := by
              rw [Fintype.linearIndependent_iff]
              intro g hg
              have hsum_S : g 0 • eS ⟨0, h0_lt⟩ + g 1 • eS ⟨1, h1_lt⟩ = 0 :=
                Subtype.ext (by simpa [Fin.sum_univ_two, b₁, b₂] using hg)
              have hne01 : (⟨0, h0_lt⟩ : Fin (Module.finrank ℝ S)) ≠ ⟨1, h1_lt⟩ :=
                fun h ↦ absurd (congrArg Fin.val h) (by norm_num)
              have hsum_fin : ∑ i : Fin (Module.finrank ℝ S),
                  (if i = ⟨0, h0_lt⟩ then g 0
                    else if i = ⟨1, h1_lt⟩ then g 1 else 0) • eS i = 0 := by
                classical
                rw [Finset.sum_eq_add ⟨0, h0_lt⟩ ⟨1, h1_lt⟩ hne01]
                · simp [hne01.symm, hsum_S]
                · intro i _ hi; simp [hi.1, hi.2]
                · simp
                · simp
              have hzero := Fintype.linearIndependent_iff.mp eS.linearIndependent _ hsum_fin
              intro i; fin_cases i
              · simpa using hzero ⟨0, h0_lt⟩
              · simpa [hne01.symm] using hzero ⟨1, h1_lt⟩
            obtain ⟨w, hw_span, hw_ne, hw_disj⟩ := exists_line_disjoint_of_pointed_cone
              (isClosed_recessionCone_of_isOpen_convex hG_open hG_conv hG_ne) hpointed hlin_b
            have hw_S : w ∈ S := (Submodule.span_le.mpr (by
              rintro x (rfl | rfl)
              · exact (eS ⟨0, h0_lt⟩).2
              · exact (eS ⟨1, h1_lt⟩).2)) hw_span
            obtain ⟨L₁, hL₁_surj, hL₁_ker⟩ := exists_surj_ker_eq_span_singleton w hw_ne
            have hmap_rank := finrank_map_sub_one_of_ker_span hw_S hw_ne hL₁_ker
            refine ⟨L₁, hL₁_surj, ?_, by omega, by omega⟩
            intro v hv hLv
            rw [hw_disj v hv (hL₁_ker ▸ hLv), neg_zero]
            exact (Set.recessionCone ℝ G).zero_mem
          · obtain ⟨b₁, hb₁_W, hb₁_ne⟩ :=
              Submodule.exists_mem_ne_zero_of_ne_bot (mt Submodule.finrank_eq_zero.mpr hr0)
            obtain ⟨L₁, hL₁_surj, hL₁_ker⟩ := exists_surj_ker_eq_span_singleton b₁ hb₁_ne
            have hmap_rank := finrank_map_sub_one_of_ker_span (hW_le_S hb₁_W) hb₁_ne hL₁_ker
            refine ⟨L₁, hL₁_surj, ?_, by omega, by omega⟩
            intro v _ hLv
            have hvW : v ∈ W :=
              (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hb₁_W)) (hL₁_ker ▸ hLv)
            exact (PointedCone.mem_lineal.mp hvW).2
      obtain ⟨L₁, hL₁_surj, hL₁_ker, hL₁_ge, hL₁_lt⟩ := hex_L1
      have hL₁_open : IsOpen (L₁ '' G) := L₁.toContinuousLinearMap.isOpenMap hL₁_surj G hG_open
      have hL₁_conv : Convex ℝ (L₁ '' G) := hG_conv.linear_image L₁
      have hL₁_rec : (Set.recessionCone ℝ (L₁ '' G) : Set (EuclideanSpace ℝ (Fin m))) =
          L₁ '' (Set.recessionCone ℝ G : Set (EuclideanSpace ℝ (Fin (m + 1)))) :=
        recessionCone_linear_image_eq hG_open hG_conv hG_ne L₁ hL₁_surj hL₁_ker
      have hspan_eq :
          Submodule.span ℝ (Set.recessionCone ℝ (L₁ '' G) : Set (EuclideanSpace ℝ (Fin m))) =
            Submodule.map L₁ S := by rw [hL₁_rec, ← Submodule.map_span]
      rw [← hspan_eq] at hL₁_ge hL₁_lt
      obtain ⟨L₂, hL₂_surj, hL₂_mem, hL₂_rec, hL₂_sub⟩ := ih hL₁_open hL₁_conv hL₁_ge hL₁_lt
      refine ⟨L₂.comp L₁, hL₂_surj.comp hL₁_surj, ?_, ?_, ?_⟩
      · simpa only [LinearMap.coe_comp, Set.image_comp] using hL₂_mem
      · simpa only [LinearMap.coe_comp, Set.image_comp, hL₁_rec] using hL₂_rec
      · simpa only [LinearMap.coe_comp, Set.image_comp] using hL₂_sub

end Projection

section PlanarReductions

private lemma tendsto_div_atTop_zero_of_sublinear {f : ℝ → ℝ}
    (hnonneg : ∀ x > 0, 0 ≤ f x)
    (hsmall : ∀ ε > 0, ∀ᶠ x in atTop, f x / x ≤ ε) :
    Tendsto (fun x ↦ f x / x) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hsmall (ε / 2) (half_pos hε))
  refine ⟨max M 1, fun x hx ↦ ?_⟩
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right M 1) hx)
  have h1 : 0 ≤ f x / x := div_nonneg (hnonneg x hx_pos) hx_pos.le
  have h2 : f x / x ≤ ε / 2 := hM x (le_trans (le_max_left M 1) hx)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h1]
  linarith

private lemma isCompact_closure_inter_le_fst
    {H : Set (EuclideanSpace ℝ (Fin 2))}
    (hH_open : IsOpen H) (hH_conv : Convex ℝ H) (hH_ne : H.Nonempty)
    (hrec_coord : ∀ v ∈ Set.recessionCone ℝ H, 0 ≤ v 0 ∧ v 1 = 0)
    (R : ℝ) :
    IsCompact (closure H ∩ {p : EuclideanSpace ℝ (Fin 2) | p 0 ≤ R}) := by
  let S : Set (EuclideanSpace ℝ (Fin 2)) := closure H ∩ {p | p 0 ≤ R}
  have hS_closed : IsClosed S := isClosed_closure.inter
    (isClosed_le (EuclideanSpace.proj (0 : Fin 2)).continuous continuous_const)
  have hS_bdd : Bornology.IsBounded S := by
    rw [isBounded_iff_asymptoticCone_subset_singleton]
    intro v hv
    have hv_cl : v ∈ asymptoticCone ℝ (closure H) := asymptoticCone_mono inter_subset_left hv
    have hv_rec : v ∈ Set.recessionCone ℝ H := by
      rw [recessionCone_eq_recessionCone_closure hH_open hH_conv hH_ne]
      have hcl := hH_conv.closure.recessionCone_eq_asymptoticCone isClosed_closure hH_ne.closure
      exact SetLike.mem_coe.mp (hcl.symm ▸ hv_cl)
    have hv_le : v ∈ asymptoticCone ℝ {p : EuclideanSpace ℝ (Fin 2) | p 0 ≤ R} :=
      asymptoticCone_mono inter_subset_right hv
    have hv_0_nonpos : v 0 ≤ 0 := by
      have hconv_hs : Convex ℝ {p : EuclideanSpace ℝ (Fin 2) | p 0 ≤ R} := by
        intro x hx y hy a b ha hb hab
        have hx' : x 0 ≤ R := hx
        have hy' : y 0 ≤ R := hy
        change a * x 0 + b * y 0 ≤ R
        calc
          a * x 0 + b * y 0 ≤ a * R + b * R :=
            add_le_add (mul_le_mul_of_nonneg_left hx' ha) (mul_le_mul_of_nonneg_left hy' hb)
          _ = R := by rw [← add_mul, hab, one_mul]
      have hcl_hs : IsClosed {p : EuclideanSpace ℝ (Fin 2) | p 0 ≤ R} :=
        isClosed_le (EuclideanSpace.proj (0 : Fin 2)).continuous continuous_const
      have hne_hs : ({p : EuclideanSpace ℝ (Fin 2) | p 0 ≤ R}).Nonempty :=
        ⟨EuclideanSpace.single (0 : Fin 2) R, by simp⟩
      have hrec_hs := hconv_hs.recessionCone_eq_asymptoticCone hcl_hs hne_hs
      have hv_hs : v ∈ Set.recessionCone ℝ {p : EuclideanSpace ℝ (Fin 2) | p 0 ≤ R} :=
        SetLike.mem_coe.mp (hrec_hs.symm ▸ hv_le)
      have hmem := (Set.mem_recessionCone.mp hv_hs)
        (EuclideanSpace.single (0 : Fin 2) R) (by simp) 1 zero_le_one
      have hmem' : (EuclideanSpace.single (0 : Fin 2) R + (1 : ℝ) • v) 0 ≤ R := hmem
      have hsingle0 : (EuclideanSpace.single (0 : Fin 2) R) 0 = R := by simp
      rw [PiLp.add_apply, hsingle0, one_smul] at hmem'
      linarith
    have ⟨hv0_ge, hv1⟩ := hrec_coord v hv_rec
    rw [Set.mem_singleton_iff]
    ext i; fin_cases i
    · exact le_antisymm hv_0_nonpos hv0_ge
    · exact hv1
  exact Metric.isCompact_of_isClosed_isBounded hS_closed hS_bdd

private lemma concaveOn_slice_sup_and_convexOn_slice_inf
    {H' : Set (EuclideanSpace ℝ (Fin 2))} (hH'_conv : Convex ℝ H')
    (hslice_ne : ∀ x > 0, {y : ℝ | (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, y] ∈ H'}.Nonempty)
    (hslice_bddA : ∀ x > 0, BddAbove {y : ℝ | (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, y] ∈ H'})
    (hslice_bddB : ∀ x > 0, BddBelow {y : ℝ | (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, y] ∈ H'}) :
    ConcaveOn ℝ (Set.Ioi (0 : ℝ))
        (fun x ↦ sSup {y : ℝ | (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, y] ∈ H'}) ∧
      ConvexOn ℝ (Set.Ioi (0 : ℝ))
        (fun x ↦ sInf {y : ℝ | (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, y] ∈ H'}) := by
  let mkPt : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun x y ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, y]
  let slice : ℝ → Set ℝ := fun x ↦ {y : ℝ | mkPt x y ∈ H'}
  have hcomb_mem : ∀ {x y a b y₁ y₂ : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 →
      y₁ ∈ slice x → y₂ ∈ slice y → a * y₁ + b * y₂ ∈ slice (a * x + b * y) := by
    intro x y a b y₁ y₂ ha hb hab hy₁ hy₂
    have hcomb : a • mkPt x y₁ + b • mkPt y y₂ ∈ H' := hH'_conv hy₁ hy₂ ha hb hab
    have heq : a • mkPt x y₁ + b • mkPt y y₂ = mkPt (a * x + b * y) (a * y₁ + b * y₂) := by
      ext i; fin_cases i <;> rfl
    rwa [heq] at hcomb
  have hpos_comb : ∀ {x y a b : ℝ}, x ∈ Set.Ioi (0 : ℝ) → y ∈ Set.Ioi (0 : ℝ) →
      0 ≤ a → 0 ≤ b → a + b = 1 → 0 < a * x + b * y := by
    intro x y a b hx hy ha hb hab
    rcases eq_or_lt_of_le ha with rfl | ha'
    · simp only [zero_add] at hab; rw [hab]; simpa using hy
    · nlinarith [Set.mem_Ioi.mp hx, Set.mem_Ioi.mp hy]
  refine ⟨⟨convex_Ioi 0, ?_⟩, ⟨convex_Ioi 0, ?_⟩⟩
  · intro x hx y hy a b ha hb hab
    have hxy := hpos_comb hx hy ha hb hab
    have h1 : ∀ y₂ ∈ slice y, a * sSup (slice x) + b * y₂ ≤ sSup (slice (a * x + b * y)) := by
      intro y₂ hy₂
      rcases eq_or_lt_of_le ha with rfl | ha'
      · obtain ⟨y₁, hy₁⟩ := hslice_ne x hx
        have := le_csSup (hslice_bddA _ hxy) (hcomb_mem le_rfl hb hab hy₁ hy₂)
        linarith
      · have hle : sSup (slice x) ≤ (sSup (slice (a * x + b * y)) - b * y₂) / a :=
          csSup_le (hslice_ne x hx) fun y₁ hy₁ ↦ (le_div_iff₀ ha').mpr (by
            linarith [le_csSup (hslice_bddA _ hxy) (hcomb_mem ha hb hab hy₁ hy₂)])
        linarith [(le_div_iff₀ ha').mp hle]
    have hgoal : a * sSup (slice x) + b * sSup (slice y) ≤ sSup (slice (a * x + b * y)) := by
      rcases eq_or_lt_of_le hb with rfl | hb'
      · obtain ⟨y₂, hy₂⟩ := hslice_ne y hy
        linarith [h1 y₂ hy₂]
      · have hle : sSup (slice y) ≤ (sSup (slice (a * x + b * y)) - a * sSup (slice x)) / b :=
          csSup_le (hslice_ne y hy) fun y₂ hy₂ ↦ (le_div_iff₀ hb').mpr (by linarith [h1 y₂ hy₂])
        linarith [(le_div_iff₀ hb').mp hle]
    exact hgoal
  · intro x hx y hy a b ha hb hab
    have hxy := hpos_comb hx hy ha hb hab
    have h1 : ∀ y₂ ∈ slice y, sInf (slice (a * x + b * y)) ≤ a * sInf (slice x) + b * y₂ := by
      intro y₂ hy₂
      rcases eq_or_lt_of_le ha with rfl | ha'
      · obtain ⟨y₁, hy₁⟩ := hslice_ne x hx
        have := csInf_le (hslice_bddB _ hxy) (hcomb_mem le_rfl hb hab hy₁ hy₂)
        linarith
      · have hle : (sInf (slice (a * x + b * y)) - b * y₂) / a ≤ sInf (slice x) :=
          le_csInf (hslice_ne x hx) fun y₁ hy₁ ↦ (div_le_iff₀ ha').mpr (by
            linarith [csInf_le (hslice_bddB _ hxy) (hcomb_mem ha hb hab hy₁ hy₂)])
        linarith [(div_le_iff₀ ha').mp hle]
    have hgoal : sInf (slice (a * x + b * y)) ≤ a * sInf (slice x) + b * sInf (slice y) := by
      rcases eq_or_lt_of_le hb with rfl | hb'
      · obtain ⟨y₂, hy₂⟩ := hslice_ne y hy
        linarith [h1 y₂ hy₂]
      · have hle : (sInf (slice (a * x + b * y)) - a * sInf (slice x)) / b ≤ sInf (slice y) :=
          le_csInf (hslice_ne y hy) fun y₂ hy₂ ↦ (div_le_iff₀ hb').mpr (by linarith [h1 y₂ hy₂])
        linarith [(div_le_iff₀ hb').mp hle]
    exact hgoal

private lemma planar_envelope_sublinear_growth
    {H' : Set (EuclideanSpace ℝ (Fin 2))}
    (hH'_open : IsOpen H') (hH'_conv : Convex ℝ H') (hH'_ne : H'.Nonempty)
    (hrec_y0 : ∀ v ∈ Set.recessionCone ℝ H', v 1 = 0)
    (hslice_ne : ∀ x > 0, {y : ℝ | (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, y] ∈ H'}.Nonempty)
    {x₁ M : ℝ} :
    ∀ ε > 0, ∀ᶠ x in atTop,
      (sSup {y : ℝ | (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, y] ∈ H'} -
        sInf {y : ℝ | (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, y] ∈ H'} + M + 1) / x ≤ ε := by
  let mkPt : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun x y ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, y]
  let slice : ℝ → Set ℝ := fun x ↦ {y : ℝ | mkPt x y ∈ H'}
  let η : ℝ → ℝ := fun x ↦ sSup (slice x) - sInf (slice x) + M + 1
  intro ε hε
  by_contra hnot
  rw [Filter.not_eventually] at hnot
  have hex_seq : ∀ k : ℕ, ∃ x : ℝ, max ((k : ℝ) + 1) x₁ ≤ x ∧ ε < η x / x := fun k ↦ by
    obtain ⟨x, hx_ge, hx_not⟩ := Filter.frequently_atTop.mp hnot (max ((k : ℝ) + 1) x₁)
    exact ⟨x, hx_ge, lt_of_not_ge hx_not⟩
  choose x hx_ge hx_gt using hex_seq
  have hex_y : ∀ k : ℕ, ∃ y ∈ slice (x k), (M + 1) / x k < ε / 2 → ε / 8 < |y| / x k := by
    intro k
    have hxk_pos : 0 < x k :=
      lt_of_lt_of_le (by positivity) (le_trans (le_max_left _ _) (hx_ge k))
    by_cases hsmall : (M + 1) / x k < ε / 2
    · have hdiff_gt : ε / 2 < (sSup (slice (x k)) - sInf (slice (x k))) / x k := by
        have := hx_gt k; dsimp [η] at this
        have heq : (sSup (slice (x k)) - sInf (slice (x k)) + M + 1) / x k =
            (sSup (slice (x k)) - sInf (slice (x k))) / x k + (M + 1) / x k := by ring
        linarith
      have hgap : (ε / 2) * x k < sSup (slice (x k)) - sInf (slice (x k)) :=
        (lt_div_iff₀ hxk_pos).mp hdiff_gt
      have hpos_gap : 0 < (ε / 8) * x k := by positivity
      obtain ⟨y₁, hy₁_mem, hy₁_gt⟩ := exists_lt_of_lt_csSup (hslice_ne _ hxk_pos)
        (by linarith : sSup (slice (x k)) - (ε / 8) * x k < sSup (slice (x k)))
      obtain ⟨y₂, hy₂_mem, hy₂_lt⟩ := exists_lt_of_csInf_lt (hslice_ne _ hxk_pos)
        (by linarith : sInf (slice (x k)) < sInf (slice (x k)) + (ε / 8) * x k)
      by_cases hcase : (ε / 8) * x k < |y₁|
      · exact ⟨y₁, hy₁_mem, fun _ ↦ (lt_div_iff₀ hxk_pos).mpr hcase⟩
      · exact ⟨y₂, hy₂_mem, fun _ ↦ (lt_div_iff₀ hxk_pos).mpr (by
          linarith [le_abs_self y₁, neg_le_abs y₂])⟩
    · obtain ⟨y, hy⟩ := hslice_ne _ hxk_pos
      exact ⟨y, hy, fun h ↦ absurd h hsmall⟩
  choose y hy_mem hy_big using hex_y
  let p : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ mkPt (x k) (y k)
  have hp_norm_ge : ∀ k : ℕ, (k : ℝ) + 1 ≤ ‖p k‖ := fun k ↦ by
    have h1 : (k : ℝ) + 1 ≤ x k := le_trans (le_max_left _ _) (hx_ge k)
    have h2 : |(p k) 0| ≤ ‖p k‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p k) (0 : Fin 2)
    have h0 : (p k) 0 = x k := rfl
    rw [h0, abs_of_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k])] at h2; linarith
  have hp_norm : Tendsto (fun k ↦ ‖p k‖) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro B
    refine ⟨Nat.ceil B, fun k hk ↦ ?_⟩
    have h4 : (Nat.ceil B : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith [Nat.le_ceil B, hp_norm_ge k]
  have hp_norm_pos : ∀ k : ℕ, 0 < ‖p k‖ := fun k ↦ by
    linarith [hp_norm_ge k, Nat.cast_nonneg (α := ℝ) k]
  let u_seq : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ ‖p k‖⁻¹ • p k
  have hu_sphere : ∀ k, u_seq k ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun k ↦ by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (hp_norm_pos k).ne']
  obtain ⟨v, _, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin 2)) 1).tendsto_subseq hu_sphere
  have hv_rec : v ∈ Set.recessionCone ℝ H' := by
    rw [recessionCone_eq_recessionCone_closure hH'_open hH'_conv hH'_ne]
    exact mem_recessionCone_of_seq_div_norm isClosed_closure hH'_conv.closure
      (fun k ↦ subset_closure (hy_mem (φ k))) (hp_norm.comp hφ_mono.tendsto_atTop) hφ_lim
  have hcoord1_lim : Tendsto (fun k ↦ |(u_seq (φ k)) 1|) atTop (𝓝 0) := by
    have h : Tendsto (fun k ↦ |(u_seq (φ k)) 1|) atTop (𝓝 |v 1|) :=
      ((EuclideanSpace.proj (1 : Fin 2)).continuous.tendsto v |>.comp hφ_lim).abs
    rwa [hrec_y0 v hv_rec, abs_zero] at h
  let δ : ℝ := (ε / 8) / (1 + ε / 8)
  have hδ_pos : 0 < δ := by positivity
  have hge_ev : ∀ᶠ k in atTop, δ ≤ |(u_seq (φ k)) 1| := by
    obtain ⟨K, hK⟩ := exists_nat_gt ((M + 1) / (ε / 2))
    rw [eventually_atTop]
    refine ⟨K, fun k hk ↦ ?_⟩
    have hxk_ge : (K : ℝ) + 1 ≤ x (φ k) := by
      have h1 : ((φ k : ℝ) + 1) ≤ x (φ k) := le_trans (le_max_left _ _) (hx_ge (φ k))
      have h2 : (K : ℝ) ≤ (φ k : ℝ) := by exact_mod_cast le_trans hk (hφ_mono.id_le k)
      linarith
    have hxk_pos : 0 < x (φ k) := by linarith
    have hsmall_k : (M + 1) / x (φ k) < ε / 2 := by
      rw [div_lt_iff₀ hxk_pos]
      have h1 : M + 1 < (K : ℝ) * (ε / 2) := (div_lt_iff₀ (half_pos hε)).mp hK
      nlinarith
    have hy_gt : (ε / 8) * x (φ k) < |y (φ k)| :=
      (lt_div_iff₀ hxk_pos).mp (hy_big (φ k) hsmall_k)
    have hnorm_le : ‖p (φ k)‖ ≤ x (φ k) + |y (φ k)| := by
      have hsq : ‖p (φ k)‖ ^ 2 = (x (φ k)) ^ 2 + |y (φ k)| ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [p, mkPt, Real.norm_eq_abs, sq_abs]
      have hsq_le : ‖p (φ k)‖ ^ 2 ≤ (x (φ k) + |y (φ k)|) ^ 2 := by
        have : 0 ≤ 2 * x (φ k) * |y (φ k)| := by positivity
        linarith
      nlinarith [norm_nonneg (p (φ k)), abs_nonneg (y (φ k))]
    have hcoord_eq : |(u_seq (φ k)) 1| = |y (φ k)| / ‖p (φ k)‖ := by
      simp only [u_seq, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_inv,
        abs_of_pos (hp_norm_pos _), div_eq_inv_mul]
      rfl
    rw [hcoord_eq, le_div_iff₀ (hp_norm_pos _)]
    have h1 : δ * (x (φ k) + |y (φ k)|) ≤ |y (φ k)| := by
      dsimp [δ]; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith
    exact (mul_le_mul_of_nonneg_left hnorm_le hδ_pos.le).trans h1
  have hδ_le : δ ≤ 0 := ge_of_tendsto hcoord1_lim hge_ev
  linarith

/-- **Planar reduction, Case (a)**: Let `H ⊆ ℝ²` be a nonempty open convex set such that
`(1, 0) ∈ rec(H)`, `-(1, 0) ∉ rec(H)`, and `rec(H) ⊆ span {(1, 0)}`. Then there exist a shift
`b ∈ ℝ²`, a threshold `x₁ > 0`, and a positive concave function `η : ℝ → ℝ` on `(0, ∞)` with
`η(x) / x → 0` as `x → ∞`, such that `H + b` contains the ray `[x₁, ∞) × {0}` and is contained in
`{(x, y) | 0 < x ∧ |y| < η(x)}`. -/
theorem exists_concave_envelope_of_planar_ray_recession
    {H : Set (EuclideanSpace ℝ (Fin 2))}
    (hH_open : IsOpen H) (hH_conv : Convex ℝ H) (hH_ne : H.Nonempty)
    (hpos_rec : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈ Set.recessionCone ℝ H)
    (hneg_rec : -(EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) ∉ Set.recessionCone ℝ H)
    (hsub_rec : (Set.recessionCone ℝ H : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      (Submodule.span ℝ ({EuclideanSpace.single (0 : Fin 2) (1 : ℝ)} :
        Set (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∃ (b : EuclideanSpace ℝ (Fin 2)) (x₁ : ℝ) (η : ℝ → ℝ),
      0 < x₁ ∧
      (∀ x > 0, 0 < η x) ∧
      ConcaveOn ℝ (Set.Ioi (0 : ℝ)) η ∧
      Tendsto (fun x ↦ η x / x) atTop (𝓝 0) ∧
      (∀ x ≥ x₁, EuclideanSpace.single (0 : Fin 2) x ∈ (fun p ↦ p + b) '' H) ∧
      (∀ p ∈ (fun p ↦ p + b) '' H, 0 < p 0 ∧ |p 1| < η (p 0)) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have hrec_coord : ∀ v ∈ Set.recessionCone ℝ H, 0 ≤ v 0 ∧ v 1 = 0 := by
    intro v hv
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (hsub_rec (SetLike.mem_coe.mpr hv))
    refine ⟨?_, by simp⟩
    have h0 : (c • e₀) 0 = c := by simp [e₀]
    rw [h0]
    by_contra hc; push Not at hc
    have hmem :=
      PointedCone.smul_mem (Set.recessionCone ℝ H) (inv_nonneg.mpr (neg_pos.mpr hc).le) hv
    have hsc : (-c)⁻¹ * c = -1 := by field_simp [hc.ne]
    rw [smul_smul, hsc, neg_one_smul] at hmem
    exact hneg_rec hmem
  have hslice_compact := isCompact_closure_inter_le_fst hH_open hH_conv hH_ne hrec_coord
  obtain ⟨p₀, hp₀⟩ := hH_ne
  let X : Set ℝ := (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) '' H
  have hX_ne : X.Nonempty := ⟨p₀ 0, p₀, hp₀, rfl⟩
  have hX_bddBelow : BddBelow X := by
    obtain ⟨B, hB⟩ := (hslice_compact (p₀ 0)).isBounded.subset_closedBall 0
    refine ⟨-B, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    have hnorm_of : ∀ q ∈ closure H, q 0 ≤ p₀ 0 → -B ≤ q 0 := fun q hq hle ↦ by
      have hnorm : ‖q‖ ≤ B := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hB ⟨hq, hle⟩
      have habs : |q 0| ≤ ‖q‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le q (0 : Fin 2)
      linarith [(abs_le.mp (habs.trans hnorm)).1]
    by_cases hle : p 0 ≤ p₀ 0
    · exact hnorm_of p (subset_closure hp) hle
    · linarith [hnorm_of p₀ (subset_closure hp₀) le_rfl]
  let m : ℝ := sInf X
  let b : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-m, -p₀ 1]
  let H' : Set (EuclideanSpace ℝ (Fin 2)) := (fun p ↦ p + b) '' H
  have hH'_eq_vadd : H' = b +ᵥ H := by
    ext q; simp only [H', Set.mem_image, Set.mem_vadd_set, vadd_eq_add, add_comm]
  have hH'_open : IsOpen H' := hH'_eq_vadd ▸ hH_open.vadd b
  have hH'_conv : Convex ℝ H' := hH'_eq_vadd ▸ hH_conv.vadd b
  have hH'_ne : H'.Nonempty := ⟨p₀ + b, p₀, hp₀, rfl⟩
  have hH'_rec : Set.recessionCone ℝ H' = Set.recessionCone ℝ H := by
    rw [hH'_eq_vadd, Set.recessionCone_vadd]
  have hH'_x_pos : ∀ p ∈ H', 0 < p 0 := by
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hH_open q hq
    let q' : EuclideanSpace ℝ (Fin 2) := q - (r / 2) • e₀
    have hq'_mem : q' ∈ H := hr_ball (by
      rw [Metric.mem_ball, dist_eq_norm, show q' - q = -(r / 2) • e₀ by dsimp [q']; module,
        norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (half_pos hr_pos)]
      have he0 : ‖e₀‖ = 1 := by simp [e₀]
      rw [he0, mul_one]; linarith)
    have hq'_ge : m ≤ q' 0 := csInf_le hX_bddBelow ⟨q', hq'_mem, rfl⟩
    have hq'0 : q' 0 = q 0 - r / 2 := by simp [q', e₀]
    change q 0 + (-m) > 0
    linarith
  let x₁ : ℝ := p₀ 0 - m
  have hx₁_mem : EuclideanSpace.single (0 : Fin 2) x₁ ∈ H' := by
    refine ⟨p₀, hp₀, ?_⟩
    ext i; fin_cases i
    · change p₀ 0 + (-m) = x₁; dsimp [x₁]; ring
    · change p₀ 1 + (-p₀ 1) = 0; ring
  have hx₁_pos : 0 < x₁ := by simpa using hH'_x_pos _ hx₁_mem
  have hray_H' : ∀ x ≥ x₁, EuclideanSpace.single (0 : Fin 2) x ∈ H' := by
    intro x hx
    have hmem := (Set.mem_recessionCone.mp (hH'_rec.symm ▸ hpos_rec))
      (EuclideanSpace.single (0 : Fin 2) x₁) hx₁_mem (x - x₁) (sub_nonneg.mpr hx)
    convert hmem using 1
    ext i; fin_cases i <;> simp
  have hslice_H'_compact : ∀ R : ℝ,
      IsCompact (closure H' ∩ {p : EuclideanSpace ℝ (Fin 2) | p 0 ≤ R}) := by
    intro R
    have hcl_H' : closure H' = (fun p ↦ p + b) '' closure H := by
      rw [hH'_eq_vadd, closure_vadd]
      ext q
      simp only [Set.mem_image, Set.mem_vadd_set, vadd_eq_add, add_comm]
    have heq : closure H' ∩ {p : EuclideanSpace ℝ (Fin 2) | p 0 ≤ R} =
        (fun p ↦ p + b) '' (closure H ∩ {q : EuclideanSpace ℝ (Fin 2) | q 0 ≤ R - b 0}) := by
      rw [hcl_H']; ext q
      constructor
      · rintro ⟨⟨p, hp, rfl⟩, hle⟩
        have hle' : p 0 + b 0 ≤ R := hle
        exact ⟨p, ⟨hp, by change p 0 ≤ R - b 0; linarith⟩, rfl⟩
      · rintro ⟨p, ⟨hp, hle⟩, rfl⟩
        have hle' : p 0 ≤ R - b 0 := hle
        exact ⟨⟨p, hp, rfl⟩, by change p 0 + b 0 ≤ R; linarith⟩
    rw [heq]
    exact (hslice_compact (R - b 0)).image (continuous_id.add continuous_const)
  let mkPt : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun x y ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, y]
  let slice : ℝ → Set ℝ := fun x ↦ {y : ℝ | mkPt x y ∈ H'}
  have hslice_ne : ∀ x > 0, (slice x).Nonempty := by
    intro x hx
    by_cases hge : x₁ ≤ x
    · refine ⟨0, ?_⟩
      have hmk : mkPt x 0 = EuclideanSpace.single (0 : Fin 2) x := by
        ext i; fin_cases i <;> simp [mkPt]
      change mkPt x 0 ∈ H'
      rw [hmk]; exact hray_H' x hge
    · push Not at hge
      obtain ⟨_, ⟨q₀, hq₀, rfl⟩, hq₀_lt⟩ := exists_lt_of_csInf_lt hX_ne (by linarith : m < m + x)
      let q : EuclideanSpace ℝ (Fin 2) := q₀ + b
      have hq : q ∈ H' := ⟨q₀, hq₀, rfl⟩
      have hq_lt : q 0 < x := by change q₀ 0 + (-m) < x; linarith
      let t : ℝ := (x - q 0) / (x₁ - q 0)
      have hden : 0 < x₁ - q 0 := by linarith
      have ht_pos : 0 < t := div_pos (by linarith) hden
      have ht_lt : t < 1 := (div_lt_one hden).mpr (by linarith)
      have hcomb : (1 - t) • q + t • EuclideanSpace.single (0 : Fin 2) x₁ ∈ H' :=
        hH'_conv hq hx₁_mem (by linarith) ht_pos.le (by ring)
      have hmk : mkPt x ((1 - t) * q 1) =
          (1 - t) • q + t • EuclideanSpace.single (0 : Fin 2) x₁ := by
        ext i; fin_cases i
        · change x = (1 - t) * q 0 + t * x₁; dsimp [t]; field_simp [hden.ne']; ring
        · change (1 - t) * q 1 = (1 - t) * q 1 + t * 0; ring
      exact ⟨(1 - t) * q 1, by change mkPt x _ ∈ H'; rw [hmk]; exact hcomb⟩
  have hslice_bdd : ∀ x > 0, ∃ B : ℝ, ∀ y ∈ slice x, |y| ≤ B := by
    intro x _
    obtain ⟨B, hB⟩ := (hslice_H'_compact x).isBounded.subset_closedBall 0
    refine ⟨B, fun y hy ↦ ?_⟩
    have hnorm : ‖mkPt x y‖ ≤ B := by
      simpa [Metric.mem_closedBall, dist_zero_right] using
        hB ⟨subset_closure hy, (le_rfl : (mkPt x y) 0 ≤ x)⟩
    have habs : |y| ≤ ‖mkPt x y‖ := by
      have h1 : |(mkPt x y) 1| ≤ ‖mkPt x y‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (mkPt x y) (1 : Fin 2)
      exact h1
    exact habs.trans hnorm
  have hslice_bddA : ∀ x > 0, BddAbove (slice x) := fun x hx ↦
    let ⟨B, hB⟩ := hslice_bdd x hx; ⟨B, fun y hy ↦ (abs_le.mp (hB y hy)).2⟩
  have hslice_bddB : ∀ x > 0, BddBelow (slice x) := fun x hx ↦
    let ⟨B, hB⟩ := hslice_bdd x hx; ⟨-B, fun y hy ↦ (abs_le.mp (hB y hy)).1⟩
  let u : ℝ → ℝ := fun x ↦ sSup (slice x)
  let l : ℝ → ℝ := fun x ↦ sInf (slice x)
  obtain ⟨hu_conc, hl_conv⟩ :=
    concaveOn_slice_sup_and_convexOn_slice_inf hH'_conv hslice_ne hslice_bddA hslice_bddB
  have hzero_slice : ∀ x ≥ x₁, (0 : ℝ) ∈ slice x := fun x hx ↦ by
    have hmk : mkPt x 0 = EuclideanSpace.single (0 : Fin 2) x := by
      ext i; fin_cases i <;> simp [mkPt]
    change mkPt x 0 ∈ H'; rw [hmk]; exact hray_H' x hx
  obtain ⟨M, hM_pos, hM_bound⟩ : ∃ M : ℝ, 0 < M ∧ ∀ p ∈ H', p 0 ≤ x₁ → |p 1| ≤ M := by
    obtain ⟨B, hB⟩ := (hslice_H'_compact x₁).isBounded.subset_closedBall 0
    refine ⟨max B 0 + 1, by positivity, fun p hp hle ↦ ?_⟩
    have hnorm : ‖p‖ ≤ B := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hB ⟨subset_closure hp, hle⟩
    have habs : |p 1| ≤ ‖p‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le p (1 : Fin 2)
    linarith [le_max_left B 0]
  let η : ℝ → ℝ := fun x ↦ u x - l x + M + 1
  have hη_pos : ∀ x > 0, 0 < η x := fun x hx ↦ by
    obtain ⟨y, hy⟩ := hslice_ne x hx
    have hlu : l x ≤ u x := (csInf_le (hslice_bddB x hx) hy).trans (le_csSup (hslice_bddA x hx) hy)
    dsimp [η]; linarith
  have hη_conc : ConcaveOn ℝ (Set.Ioi (0 : ℝ)) η := by
    refine ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hu := hu_conc.2 hx hy ha hb hab
    have hl := hl_conv.2 hx hy ha hb hab
    simp only [smul_eq_mul, η] at hu hl ⊢
    nlinarith
  have hη_dom : ∀ p ∈ H', |p 1| < η (p 0) := fun p hp ↦ by
    have hx_pos : 0 < p 0 := hH'_x_pos p hp
    have hmk : mkPt (p 0) (p 1) = p := by ext i; fin_cases i <;> rfl
    have hp_slice : p 1 ∈ slice (p 0) := by change mkPt (p 0) (p 1) ∈ H'; rwa [hmk]
    have hlp : l (p 0) ≤ p 1 := csInf_le (hslice_bddB _ hx_pos) hp_slice
    have hpu : p 1 ≤ u (p 0) := le_csSup (hslice_bddA _ hx_pos) hp_slice
    by_cases hle : p 0 ≤ x₁
    · have hbd := hM_bound p hp hle; dsimp [η]; linarith
    · push Not at hle
      have h0_mem := hzero_slice (p 0) hle.le
      have hl0 : l (p 0) ≤ 0 := csInf_le (hslice_bddB _ hx_pos) h0_mem
      have h0u : 0 ≤ u (p 0) := le_csSup (hslice_bddA _ hx_pos) h0_mem
      rw [abs_lt]; dsimp [η]; constructor <;> linarith
  have hη_small : ∀ ε > 0, ∀ᶠ x in atTop, η x / x ≤ ε :=
    planar_envelope_sublinear_growth hH'_open hH'_conv hH'_ne
      (fun v hv ↦ (hrec_coord v (hH'_rec ▸ hv)).2) hslice_ne (x₁ := x₁) (M := M)
  refine ⟨b, x₁, η, hx₁_pos, hη_pos, hη_conc,
    tendsto_div_atTop_zero_of_sublinear (fun x hx ↦ (hη_pos x hx).le) hη_small,
    hray_H', fun p hp ↦ ⟨hH'_x_pos p hp, hη_dom p hp⟩⟩

/-- **Planar reduction, Case (b)**: Let `H ⊆ ℝ²` be a nonempty open convex set whose recession cone
equals the full horizontal line `span {(1, 0)}`. Then there exist a linear automorphism
`Q : ℝ² ≃ₗ[ℝ] ℝ²` and a translation `b ∈ ℝ²` such that `Q(H) + b = ℝ × (0, 1)`. -/
theorem exists_linearEquiv_strip_of_planar_line_recession
    {H : Set (EuclideanSpace ℝ (Fin 2))}
    (hH_open : IsOpen H) (hH_conv : Convex ℝ H) (hH_ne : H.Nonempty)
    (hrec_eq : (Set.recessionCone ℝ H : Set (EuclideanSpace ℝ (Fin 2))) =
      (Submodule.span ℝ ({EuclideanSpace.single (0 : Fin 2) (1 : ℝ)} :
        Set (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∃ (Q : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
      (b : EuclideanSpace ℝ (Fin 2)),
      (fun p ↦ Q p + b) '' H =
        {p : EuclideanSpace ℝ (Fin 2) | 0 < p 1 ∧ p 1 < 1} := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have he0_rec : e₀ ∈ Set.recessionCone ℝ H := by
    rw [← SetLike.mem_coe, hrec_eq]; exact Submodule.mem_span_singleton_self e₀
  have hne0_rec : -e₀ ∈ Set.recessionCone ℝ H := by
    rw [← SetLike.mem_coe, hrec_eq]
    exact Submodule.neg_mem _ (Submodule.mem_span_singleton_self e₀)
  have hhoriz : ∀ (p : EuclideanSpace ℝ (Fin 2)) (s : ℝ), p ∈ H → p + s • e₀ ∈ H := by
    intro p s hp
    rcases le_total 0 s with hs | hs
    · exact (Set.mem_recessionCone.mp he0_rec) p hp s hs
    · have heq : p + s • e₀ = p + (-s) • (-e₀) := by module
      rw [heq]; exact (Set.mem_recessionCone.mp hne0_rec) p hp (-s) (neg_nonneg.mpr hs)
  let I : Set ℝ := {y : ℝ | y • e₁ ∈ H}
  have hH_eq_I : ∀ p : EuclideanSpace ℝ (Fin 2), p ∈ H ↔ p 1 ∈ I := by
    intro p
    have hp_decomp : p = p 1 • e₁ + p 0 • e₀ := by
      ext i; fin_cases i <;> simp [e₀, e₁]
    constructor
    · intro hp
      have hmem := hhoriz p (-p 0) hp
      have heq : p + (-p 0) • e₀ = p 1 • e₁ := by
        nth_rw 1 [hp_decomp]; module
      rwa [heq] at hmem
    · intro hy; rw [hp_decomp]; exact hhoriz (p 1 • e₁) (p 0) hy
  have hI_open : IsOpen I := hH_open.preimage (continuous_id.smul continuous_const)
  have hI_conv : Convex ℝ I := by
    intro y₁ hy₁ y₂ hy₂ a b ha hb hab
    change (a * y₁ + b * y₂) • e₁ ∈ H
    rw [add_smul, mul_smul, mul_smul]
    exact hH_conv hy₁ hy₂ ha hb hab
  have hI_ne : I.Nonempty := let ⟨p, hp⟩ := hH_ne; ⟨p 1, (hH_eq_I p).mp hp⟩
  have he1_not_rec : e₁ ∉ Set.recessionCone ℝ H := fun hmem ↦ by
    rw [← SetLike.mem_coe, hrec_eq] at hmem
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hc
    simp [e₁] at h1
  have hne1_not_rec : -e₁ ∉ Set.recessionCone ℝ H := fun hmem ↦ by
    rw [← SetLike.mem_coe, hrec_eq] at hmem
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hc
    simp [e₁] at h1
  have hI_bddAbove : BddAbove I := by
    by_contra hnot; apply he1_not_rec
    rw [mem_recessionCone_iff_exists_ray hH_open hH_conv hH_ne]
    obtain ⟨y₀, hy₀⟩ := hI_ne
    refine ⟨y₀ • e₁, hy₀, fun t ht ↦ ?_⟩
    obtain ⟨y₁, hy₁, hy₁_gt⟩ := not_bddAbove_iff.mp hnot (y₀ + t)
    have hmem_I : y₀ + t ∈ I := hI_conv.ordConnected.out hy₀ hy₁ ⟨by linarith, hy₁_gt.le⟩
    rwa [show y₀ • e₁ + t • e₁ = (y₀ + t) • e₁ by module]
  have hI_bddBelow : BddBelow I := by
    by_contra hnot; apply hne1_not_rec
    rw [mem_recessionCone_iff_exists_ray hH_open hH_conv hH_ne]
    obtain ⟨y₀, hy₀⟩ := hI_ne
    refine ⟨y₀ • e₁, hy₀, fun t ht ↦ ?_⟩
    obtain ⟨y₁, hy₁, hy₁_lt⟩ := not_bddBelow_iff.mp hnot (y₀ - t)
    have hmem_I : y₀ - t ∈ I := hI_conv.ordConnected.out hy₁ hy₀ ⟨hy₁_lt.le, by linarith⟩
    rwa [show y₀ • e₁ + t • (-e₁) = (y₀ - t) • e₁ by module]
  let c : ℝ := sInf I
  let d : ℝ := sSup I
  have hI_eq_Ioo : I = Set.Ioo c d := by
    ext y
    constructor
    · intro hy
      obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hI_open y hy
      have hleft : y - r / 2 ∈ I := hr_ball (by
        rw [Metric.mem_ball, Real.dist_eq]; simp [abs_of_pos (half_pos hr_pos)]; linarith)
      have hright : y + r / 2 ∈ I := hr_ball (by
        rw [Metric.mem_ball, Real.dist_eq]; simp [abs_of_pos (half_pos hr_pos)]; linarith)
      exact ⟨by linarith [csInf_le hI_bddBelow hleft], by linarith [le_csSup hI_bddAbove hright]⟩
    · rintro ⟨hcy, hyd⟩
      obtain ⟨y₁, hy₁, hy₁_lt⟩ := exists_lt_of_csInf_lt hI_ne hcy
      obtain ⟨y₂, hy₂, hy₂_gt⟩ := exists_lt_of_lt_csSup hI_ne hyd
      exact hI_conv.ordConnected.out hy₁ hy₂ ⟨hy₁_lt.le, hy₂_gt.le⟩
  have hlen_pos : 0 < d - c := by
    obtain ⟨y, hy⟩ := hI_ne; rw [hI_eq_Ioo] at hy; linarith [hy.1, hy.2]
  let s : ℝ := (d - c)⁻¹
  have hs_ne : s ≠ 0 := inv_ne_zero hlen_pos.ne'
  let Q : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun p ↦ s • p
      map_add' := fun p q ↦ smul_add s p q
      map_smul' := fun r p ↦ smul_comm s r p
      invFun := fun p ↦ (d - c) • p
      left_inv := fun p ↦ by dsimp [s]; rw [smul_smul, mul_inv_cancel₀ hlen_pos.ne', one_smul]
      right_inv := fun p ↦ by dsimp [s]; rw [smul_smul, inv_mul_cancel₀ hlen_pos.ne', one_smul] }
  let b : EuclideanSpace ℝ (Fin 2) := (-c * s) • e₁
  refine ⟨Q, b, ?_⟩
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    have hpI : c < p 1 ∧ p 1 < d := by simpa [hI_eq_Ioo] using (hH_eq_I p).mp hp
    have he1_1 : e₁ 1 = 1 := by simp [e₁]
    have hq1 : (Q p + b) 1 = (p 1 - c) / (d - c) := by
      change s * p 1 + (-c * s) * e₁ 1 = (p 1 - c) / (d - c)
      rw [he1_1]; dsimp [s]; ring
    rw [Set.mem_ofPred_eq, hq1]
    exact ⟨div_pos (by linarith [hpI.1]) hlen_pos, (div_lt_one hlen_pos).mpr (by linarith [hpI.2])⟩
  · rintro ⟨hq0, hq1⟩
    let p : EuclideanSpace ℝ (Fin 2) :=
      (EuclideanSpace.equiv (Fin 2) ℝ).symm ![(d - c) * q 0, (d - c) * q 1 + c]
    refine ⟨p, ?_, ?_⟩
    · rw [hH_eq_I, hI_eq_Ioo]
      change c < (d - c) * q 1 + c ∧ (d - c) * q 1 + c < d
      constructor <;> nlinarith
    · have he1_0 : e₁ 0 = 0 := by simp [e₁]
      have he1_1 : e₁ 1 = 1 := by simp [e₁]
      ext i; fin_cases i
      · change s * ((d - c) * q 0) + (-c * s) * e₁ 0 = q 0
        rw [he1_0]; dsimp [s]; field_simp [hlen_pos.ne']; ring
      · change s * ((d - c) * q 1 + c) + (-c * s) * e₁ 1 = q 1
        rw [he1_1]; dsimp [s]; field_simp [hlen_pos.ne']; ring

end PlanarReductions

end Papers.arxiv_2403_14901
