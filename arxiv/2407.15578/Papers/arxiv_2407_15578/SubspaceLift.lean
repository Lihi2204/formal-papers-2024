module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charles Arnal,
   "The distance function to a finite set is a topological Morse function",
   arXiv:2407.15578 (v1), https://arxiv.org/abs/2407.15578. Original paper
   copyright (c) 2024 Charles Arnal, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized
   in Lean 4; no endorsement by the original author is implied.
   See README.md. -/

public import Papers.arxiv_2407_15578.DistanceGradient
public import Papers.arxiv_2407_15578.TopologicalMorse

/-!
# Orthogonal Subspace Reduction and Pythagorean Coordinate Lifting

This module formalizes the orthogonal subspace reduction of the distance function
$d_Y(p) = \mathrm{infDist}(p, Y)$ around an equidistant convex-hull point $z \in \mathrm{Conv}(Y)$
($z \notin Y$, $\Pi_Y(z) = Y$) and the local topological Morse coordinate-lifting theorems from
$\mathbb{R}^m$ to $\mathbb{R}^n$ (`arXiv:2407.15578v1`):

1. **Orthogonal subspace reduction**: For a finite nonempty set $Y \subseteq \mathbb{R}^n$ with
   $z \notin Y$, $\Pi_Y(z) = Y$, and $z \in \mathrm{Conv}(Y)$, the linear span
   $S = \mathrm{Span}(Y - z)$ has dimension $1 \le m \le n$, and an isometric coordinate change
   identifies $Y - z$ with an affinely spanning finite nonempty set $Y_m \subseteq \mathbb{R}^m$
   satisfying $\Pi_{Y_m}(0) = Y_m$, $0 \in \mathrm{Conv}(Y_m)$, preservation of the closed
   half-space separation condition, and the Pythagorean identity
   $d_Y(z + L(u, w)) = \sqrt{d_{Y_m}(u)^2 + \|w\|^2}$.
2. **Pythagorean coordinate lifting**: Given $g : \mathbb{R}^m \to \mathbb{R}$ with $g(0) > 0$,
   its Pythagorean lift $(u, v) \mapsto \sqrt{g(u)^2 + \|v\|^2}$ on $\mathbb{R}^n$ ($m \le n$)
   preserves both index-$m$ non-degenerate topological criticality at $0$ and topological
   regularity at $0$. Both lifts are proved directly via explicit closed-form local homeomorphisms
   with explicit continuous inverses, avoiding external appeals to Morse's Lemma or the Implicit
   Function Theorem.

## Main declarations

- `Papers.arxiv_2407_15578.TopologicalMorse.finrank_span_sub_pos`,
  `Papers.arxiv_2407_15578.TopologicalMorse.finrank_span_sub_le`: dimension bounds
  $1 \le \dim \mathrm{Span}(Y - z) \le n$ for $Y \neq \emptyset$ with $z \notin Y$.
- `Papers.arxiv_2407_15578.TopologicalMorse.exists_orthogonal_subspace_reduction`: isometric
  coordinate reduction from $(Y, z)$ in $\mathbb{R}^n$ to $(Y_m, 0)$ in $\mathbb{R}^m$ with
  $\mathrm{Aff}(Y_m) = \top$ and Pythagorean distance splitting.
- `Papers.arxiv_2407_15578.TopologicalMorse.pythagoreanLift`: the Pythagorean extension
  $q \mapsto \sqrt{g(u)^2 + \|v\|^2}$ of $g : \mathbb{R}^m \to \mathbb{R}$ to $\mathbb{R}^n$
  along `Papers.arxiv_2407_15578.TopologicalMorse.euclideanSplitEquiv`, together with
  `Papers.arxiv_2407_15578.TopologicalMorse.eq_pythagoreanLift_of_forall_euclideanSplitEquiv` and
  `Papers.arxiv_2407_15578.TopologicalMorse.continuous_pythagoreanLift`.
- `Papers.arxiv_2407_15578.TopologicalMorse.isNondegTopCriticalPoint_pythagoreanLift`: lifting an
  index-$m$ non-degenerate topological critical point at $0$ from $\mathbb{R}^m$ to $\mathbb{R}^n$
  when $g(0) > 0$.
- `Papers.arxiv_2407_15578.TopologicalMorse.isTopRegularPoint_pythagoreanLift`: lifting a
  topological regular point at $0$ from $\mathbb{R}^m$ to $\mathbb{R}^n$ when $g(0) > 0$.

## Source correspondence

- Proof of Theorem 1.2 (`main.tex`, lines 391–448):
  `Papers.arxiv_2407_15578.TopologicalMorse.finrank_span_sub_pos`,
  `Papers.arxiv_2407_15578.TopologicalMorse.finrank_span_sub_le`,
  `Papers.arxiv_2407_15578.TopologicalMorse.exists_orthogonal_subspace_reduction`,
  `Papers.arxiv_2407_15578.TopologicalMorse.pythagoreanLift`,
  `Papers.arxiv_2407_15578.TopologicalMorse.isNondegTopCriticalPoint_pythagoreanLift`,
  `Papers.arxiv_2407_15578.TopologicalMorse.isTopRegularPoint_pythagoreanLift`.
-/

public section

open Filter Topology Set Metric
open scoped InnerProductSpace

namespace Papers.arxiv_2407_15578.TopologicalMorse

/-! ### 1. Orthogonal subspace reduction of `Metric.infDist` -/

/-- If `Y ⊆ ℝ^n` is nonempty and `z ∉ Y`, then `Submodule.span ℝ ((· - z) '' Y)` has strictly
positive `ℝ`-dimension. -/
theorem finrank_span_sub_pos {n : ℕ} {Y : Set (EuclideanSpace ℝ (Fin n))} (hne : Y.Nonempty)
    {z : EuclideanSpace ℝ (Fin n)} (hzY : z ∉ Y) :
    0 < Module.finrank ℝ (Submodule.span ℝ ((· - z) '' Y)) := by
  obtain ⟨y₀, hy₀⟩ := hne
  have hy₀_ne : y₀ - z ≠ 0 := sub_ne_zero.mpr fun hEq ↦ hzY (hEq ▸ hy₀)
  have hy₀_mem : y₀ - z ∈ Submodule.span ℝ ((· - z) '' Y) :=
    Submodule.subset_span ⟨y₀, hy₀, rfl⟩
  refine Nat.pos_of_ne_zero fun hzero ↦ hy₀_ne ?_
  have hbot : Submodule.span ℝ ((· - z) '' Y) = ⊥ := Submodule.finrank_eq_zero.mp hzero
  rwa [hbot, Submodule.mem_bot] at hy₀_mem

/-- For any `Y ⊆ ℝ^n` and `z ∈ ℝ^n`, the dimension of `Submodule.span ℝ ((· - z) '' Y)` is at most
`n`. -/
theorem finrank_span_sub_le {n : ℕ} (Y : Set (EuclideanSpace ℝ (Fin n)))
    (z : EuclideanSpace ℝ (Fin n)) :
    Module.finrank ℝ (Submodule.span ℝ ((· - z) '' Y)) ≤ n :=
  (Submodule.finrank_le _).trans_eq (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n))

private noncomputable def orthogonalSubspaceSplitEquiv {n : ℕ}
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (bS : OrthonormalBasis (Fin (Module.finrank ℝ S)) ℝ S)
    (bOrt : OrthonormalBasis (Fin (n - Module.finrank ℝ S)) ℝ ↥Sᗮ) :
    WithLp 2
        (EuclideanSpace ℝ (Fin (Module.finrank ℝ S)) ×
          EuclideanSpace ℝ (Fin (n - Module.finrank ℝ S))) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin n) where
  toFun p := (bS.repr.symm p.fst : EuclideanSpace ℝ (Fin n)) +
    (bOrt.repr.symm p.snd : EuclideanSpace ℝ (Fin n))
  map_add' p q := by
    simp only [WithLp.add_fst, WithLp.add_snd, map_add, Submodule.coe_add]
    abel
  map_smul' r p := by
    simp only [WithLp.smul_fst, WithLp.smul_snd, map_smul, Submodule.coe_smul, smul_add,
      RingHom.id_apply]
  invFun x := WithLp.toLp 2
    (bS.repr (S.orthogonalProjectionOnto x), bOrt.repr (Sᗮ.orthogonalProjectionOnto x))
  left_inv p := by
    apply WithLp.ofLp_injective
    apply Prod.ext
    · dsimp only [WithLp.ofLp_toLp]
      have hproj : S.orthogonalProjectionOnto
          ((bS.repr.symm p.fst : EuclideanSpace ℝ (Fin n)) +
            (bOrt.repr.symm p.snd : EuclideanSpace ℝ (Fin n))) = bS.repr.symm p.fst := by
        apply Subtype.ext
        rw [Submodule.coe_orthogonalProjectionOnto_apply]
        exact S.eq_starProjection_of_mem_orthogonal'
          (bS.repr.symm p.fst).2 (bOrt.repr.symm p.snd).2 rfl
      rw [hproj, bS.repr.apply_symm_apply, WithLp.ofLp_fst]
    · dsimp only [WithLp.ofLp_toLp]
      have hproj : Sᗮ.orthogonalProjectionOnto
          ((bS.repr.symm p.fst : EuclideanSpace ℝ (Fin n)) +
            (bOrt.repr.symm p.snd : EuclideanSpace ℝ (Fin n))) = bOrt.repr.symm p.snd := by
        apply Subtype.ext
        rw [Submodule.coe_orthogonalProjectionOnto_apply, Submodule.starProjection_orthogonal_val,
          S.eq_starProjection_of_mem_orthogonal'
            (bS.repr.symm p.fst).2 (bOrt.repr.symm p.snd).2 rfl, add_sub_cancel_left]
      rw [hproj, bOrt.repr.apply_symm_apply, WithLp.ofLp_snd]
  right_inv x := by
    dsimp only [WithLp.toLp_fst, WithLp.toLp_snd]
    rw [bS.repr.symm_apply_apply, bOrt.repr.symm_apply_apply,
      Submodule.coe_orthogonalProjectionOnto_apply, Submodule.coe_orthogonalProjectionOnto_apply]
    exact S.starProjection_add_starProjection_orthogonal x
  norm_map' p := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    change ‖(bS.repr.symm p.fst : EuclideanSpace ℝ (Fin n)) +
        (bOrt.repr.symm p.snd : EuclideanSpace ℝ (Fin n))‖ ^ 2 = ‖p‖ ^ 2
    have horth :
        ⟪(bS.repr.symm p.fst : EuclideanSpace ℝ (Fin n)),
          (bOrt.repr.symm p.snd : EuclideanSpace ℝ (Fin n))⟫_ℝ = 0 :=
      Submodule.inner_right_of_mem_orthogonal (bS.repr.symm p.fst).2 (bOrt.repr.symm p.snd).2
    rw [norm_add_sq_real, horth, mul_zero, add_zero,
      Submodule.norm_coe, Submodule.norm_coe, LinearIsometryEquiv.norm_map,
      LinearIsometryEquiv.norm_map, WithLp.prod_norm_sq_eq_of_L2]

private lemma affineSpan_eq_top_of_zero_mem_of_span_eq_top {m : ℕ}
    {Y_m : Set (EuclideanSpace ℝ (Fin m))}
    (h0 : (0 : EuclideanSpace ℝ (Fin m)) ∈ affineSpan ℝ Y_m)
    (hspan : Submodule.span ℝ Y_m = ⊤) :
    affineSpan ℝ Y_m = ⊤ := by
  have hdir : (affineSpan ℝ Y_m).direction = ⊤ := by
    rw [direction_affineSpan, ← vectorSpan_insert_eq_vectorSpan h0,
      vectorSpan_eq_span_vsub_set_right ℝ (Set.mem_insert 0 Y_m)]
    have himg : ((· -ᵥ (0 : EuclideanSpace ℝ (Fin m))) '' insert 0 Y_m) = insert 0 Y_m := by
      ext x
      simp
    rw [himg, Submodule.span_insert_zero]
    exact hspan
  rw [eq_top_iff]
  intro u _
  simpa using AffineSubspace.vadd_mem_of_mem_direction (hdir.symm ▸ Submodule.mem_top) h0

private lemma infDist_add_orthogonal_eq_sqrt {n m k : ℕ}
    {S : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (ιS : EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (ιOrt : EuclideanSpace ℝ (Fin k) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (hιS_mem : ∀ u, ιS u ∈ S) (hιOrt_mem : ∀ w, ιOrt w ∈ Sᗮ)
    {z : EuclideanSpace ℝ (Fin n)} {Y : Set (EuclideanSpace ℝ (Fin n))} (hne : Y.Nonempty)
    {Y_m : Set (EuclideanSpace ℝ (Fin m))} (hYm_fin : Y_m.Finite) (hYm_ne : Y_m.Nonempty)
    (hsurj_Y : (fun u ↦ z + ιS u) '' Y_m = Y)
    (u : EuclideanSpace ℝ (Fin m)) (w : EuclideanSpace ℝ (Fin k)) :
    Metric.infDist (z + (ιS u + ιOrt w)) Y = Real.sqrt (Metric.infDist u Y_m ^ 2 + ‖w‖ ^ 2) := by
  have hpt_dist : ∀ x : EuclideanSpace ℝ (Fin m),
      dist (z + (ιS u + ιOrt w)) (z + ιS x) = Real.sqrt (dist u x ^ 2 + ‖w‖ ^ 2) := by
    intro x
    have hdiff : (z + (ιS u + ιOrt w)) - (z + ιS x) = ιS (u - x) + ιOrt w := by
      rw [map_sub]; abel
    have horth : ⟪ιS (u - x), ιOrt w⟫_ℝ = 0 :=
      Submodule.inner_right_of_mem_orthogonal (hιS_mem (u - x)) (hιOrt_mem w)
    have hsq : dist (z + (ιS u + ιOrt w)) (z + ιS x) ^ 2 = dist u x ^ 2 + ‖w‖ ^ 2 := by
      rw [dist_eq_norm, dist_eq_norm, hdiff, norm_add_sq_real, horth, mul_zero, add_zero,
        ιS.norm_map, ιOrt.norm_map]
    rw [← hsq, Real.sqrt_sq dist_nonneg]
  obtain ⟨x₀, hx₀_mem, hx₀_dist⟩ := hYm_fin.isCompact.exists_infDist_eq_dist hYm_ne u
  apply le_antisymm
  · have hfx₀ : z + ιS x₀ ∈ Y := hsurj_Y ▸ ⟨x₀, hx₀_mem, rfl⟩
    calc
      Metric.infDist (z + (ιS u + ιOrt w)) Y ≤ dist (z + (ιS u + ιOrt w)) (z + ιS x₀) :=
        Metric.infDist_le_dist_of_mem hfx₀
      _ = Real.sqrt (Metric.infDist u Y_m ^ 2 + ‖w‖ ^ 2) := by rw [hpt_dist x₀, hx₀_dist]
  · refine (Metric.le_infDist hne).mpr fun y hy ↦ ?_
    rw [← hsurj_Y] at hy
    rcases hy with ⟨x, hx, rfl⟩
    rw [hpt_dist x]
    exact Real.sqrt_le_sqrt (by gcongr; exacts [Metric.infDist_nonneg,
      Metric.infDist_le_dist_of_mem hx])

/-- Orthogonal subspace reduction of `Metric.infDist` around an equidistant convex-hull point:
if `Y ⊆ ℝ^n` is finite and nonempty with `z ∉ Y`, `nearestPoints Y z = Y`, and
`z ∈ convexHull ℝ Y`, then setting `S := Submodule.span ℝ ((· - z) '' Y)` and
`m := Module.finrank ℝ S`, there exist a linear isometric equivalence `L` of `ℝ^n` and a finite
nonempty affinely spanning subset `Y_m ⊆ ℝ^m` with `nearestPoints Y_m 0 = Y_m`,
`0 ∈ convexHull ℝ Y_m`, `Metric.infDist 0 Y_m = Metric.infDist z Y > 0`, equivalent closed
half-space separation on `S` and `ℝ^m`, and Pythagorean splitting
`Metric.infDist (z + L (euclideanSplitEquiv hm (u, w))) Y = √(Metric.infDist u Y_m ^ 2 + ‖w‖ ^ 2)`.
-/
theorem exists_orthogonal_subspace_reduction {n : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin n))} (hY : Y.Finite) (hne : Y.Nonempty)
    {z : EuclideanSpace ℝ (Fin n)} (hzY : z ∉ Y) (hproj : nearestPoints Y z = Y)
    (hconv : z ∈ convexHull ℝ Y) :
    let S : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := Submodule.span ℝ ((· - z) '' Y)
    let m : ℕ := Module.finrank ℝ S
    ∃ (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
      (Y_m : Set (EuclideanSpace ℝ (Fin m))),
      Y_m.Finite ∧
      Y_m.Nonempty ∧
      affineSpan ℝ Y_m = ⊤ ∧
      nearestPoints Y_m 0 = Y_m ∧
      (0 : EuclideanSpace ℝ (Fin m)) ∈ convexHull ℝ Y_m ∧
      Metric.infDist (0 : EuclideanSpace ℝ (Fin m)) Y_m = Metric.infDist z Y ∧
      0 < Metric.infDist z Y ∧
      ((∃ v ∈ S, v ≠ 0 ∧ ∀ y ∈ Y, ⟪v, y - z⟫_ℝ ≤ 0) ↔
        (∃ u : EuclideanSpace ℝ (Fin m), u ≠ 0 ∧ ∀ x ∈ Y_m, ⟪u, x⟫_ℝ ≤ 0)) ∧
      ∀ (u : EuclideanSpace ℝ (Fin m)) (w : EuclideanSpace ℝ (Fin (n - m))),
        Metric.infDist
            (z + L (euclideanSplitEquiv (finrank_span_sub_le Y z) (WithLp.toLp 2 (u, w)))) Y =
          Real.sqrt (Metric.infDist u Y_m ^ 2 + ‖w‖ ^ 2) := by
  intro S m
  let hm : m ≤ n := finrank_span_sub_le Y z
  have h_ort_dim : Module.finrank ℝ ↥Sᗮ = n - m := by
    have hsum := S.finrank_add_finrank_orthogonal
    have hfinE : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
    omega
  let bS : OrthonormalBasis (Fin m) ℝ S := stdOrthonormalBasis ℝ S
  let bOrt : OrthonormalBasis (Fin (n - m)) ℝ ↥Sᗮ :=
    (stdOrthonormalBasis ℝ ↥Sᗮ).reindex (finCongr h_ort_dim)
  let ιS : EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    S.subtypeₗᵢ.comp bS.repr.symm.toLinearIsometry
  let ιOrt : EuclideanSpace ℝ (Fin (n - m)) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    Sᗮ.subtypeₗᵢ.comp bOrt.repr.symm.toLinearIsometry
  let Φ := orthogonalSubspaceSplitEquiv S bS bOrt
  let L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (euclideanSplitEquiv hm).symm.trans Φ
  let f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) := fun u ↦ z + ιS u
  let Y_m : Set (EuclideanSpace ℝ (Fin m)) := f ⁻¹' Y
  have hιS_apply : ∀ u, ιS u = (bS.repr.symm u : EuclideanSpace ℝ (Fin n)) := fun u ↦ rfl
  have hιOrt_apply : ∀ w, ιOrt w = (bOrt.repr.symm w : EuclideanSpace ℝ (Fin n)) := fun w ↦ rfl
  have hf_inj : Function.Injective f := fun u₁ u₂ hEq ↦ ιS.injective (add_left_cancel hEq)
  have hf_dist : ∀ u₁ u₂, dist (f u₁) (f u₂) = dist u₁ u₂ := by
    intro u₁ u₂
    have hdiff : f u₁ - f u₂ = ιS (u₁ - u₂) := by
      simp only [f, map_sub]
      abel
    rw [dist_eq_norm, dist_eq_norm, hdiff, ιS.norm_map]
  have hf0 : f 0 = z := by simp [f]
  have hsurj_Y : f '' Y_m = Y := by
    ext y
    refine ⟨?_, fun hy ↦ ?_⟩
    · rintro ⟨u, hu, rfl⟩
      exact hu
    · have hyS : y - z ∈ S := Submodule.subset_span ⟨y, hy, rfl⟩
      refine ⟨bS.repr ⟨y - z, hyS⟩, ?_, ?_⟩
      · change z + ιS (bS.repr ⟨y - z, hyS⟩) ∈ Y
        rw [hιS_apply, bS.repr.symm_apply_apply]
        simpa using hy
      · simp only [f, hιS_apply, bS.repr.symm_apply_apply]
        exact add_sub_cancel z y
  have hYm_fin : Y_m.Finite := hY.preimage hf_inj.injOn
  have hYm_ne : Y_m.Nonempty := by
    obtain ⟨y₀, hy₀⟩ := hne
    rw [← hsurj_Y] at hy₀
    rcases hy₀ with ⟨u₀, hu₀, -⟩
    exact ⟨u₀, hu₀⟩
  have hconv_m : (0 : EuclideanSpace ℝ (Fin m)) ∈ convexHull ℝ Y_m := by
    let A : EuclideanSpace ℝ (Fin m) →ᵃ[ℝ] EuclideanSpace ℝ (Fin n) :=
      (AffineEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin n)) z).toAffineMap.comp
        ιS.toLinearMap.toAffineMap
    have hA_eq : (A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)) = f := by
      ext u
      simp [A, f, vadd_eq_add]
    have himg_conv : f '' convexHull ℝ Y_m = convexHull ℝ Y := by
      rw [← hA_eq, AffineMap.image_convexHull, hA_eq, hsurj_Y]
    have hz_img : f 0 ∈ f '' convexHull ℝ Y_m := by
      rw [hf0, himg_conv]
      exact hconv
    rcases hz_img with ⟨u, hu, hfu⟩
    exact hf_inj hfu ▸ hu
  have hspan_m : Submodule.span ℝ Y_m = ⊤ := by
    rw [eq_top_iff]
    intro u _
    have hsub_Y : ((· - z) '' Y) = ιS '' Y_m := by
      rw [← hsurj_Y, Set.image_image]
      ext v
      simp [f]
    have huS : ιS u ∈ Submodule.map ιS.toLinearMap (Submodule.span ℝ Y_m) := by
      rw [LinearMap.map_span]
      change ιS u ∈ Submodule.span ℝ (ιS '' Y_m)
      rw [← hsub_Y]
      exact (bS.repr.symm u).2
    rcases Submodule.mem_map.mp huS with ⟨u', hu', hEq⟩
    exact ιS.injective hEq ▸ hu'
  have haff_m : affineSpan ℝ Y_m = ⊤ :=
    affineSpan_eq_top_of_zero_mem_of_span_eq_top
      (convexHull_subset_affineSpan Y_m hconv_m) hspan_m
  have hdist0 : Metric.infDist (0 : EuclideanSpace ℝ (Fin m)) Y_m = Metric.infDist z Y := by
    apply le_antisymm
    · refine (Metric.le_infDist hne).mpr fun y hy ↦ ?_
      rw [← hsurj_Y] at hy
      rcases hy with ⟨x, hx, rfl⟩
      rw [← hf0, hf_dist]
      exact Metric.infDist_le_dist_of_mem hx
    · refine (Metric.le_infDist hYm_ne).mpr fun x hx ↦ ?_
      rw [← hf_dist, hf0]
      exact Metric.infDist_le_dist_of_mem hx
  have hdist_pos : 0 < Metric.infDist z Y :=
    (hY.isClosed.notMem_iff_infDist_pos hne).mp hzY
  have hproj_m : nearestPoints Y_m 0 = Y_m := by
    ext x
    rw [mem_nearestPoints_iff]
    refine ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, ?_⟩⟩
    have hfx : f x ∈ nearestPoints Y z := by
      rw [hproj]
      exact hx
    rw [mem_nearestPoints_iff] at hfx
    rw [← hf_dist, hf0, hfx.2, hdist0]
  have hcone :
      (∃ v ∈ S, v ≠ 0 ∧ ∀ y ∈ Y, ⟪v, y - z⟫_ℝ ≤ 0) ↔
        (∃ u : EuclideanSpace ℝ (Fin m), u ≠ 0 ∧ ∀ x ∈ Y_m, ⟪u, x⟫_ℝ ≤ 0) := by
    constructor
    · rintro ⟨v, hvS, hv0, hvy⟩
      refine ⟨bS.repr ⟨v, hvS⟩, ?_, fun x hx ↦ ?_⟩
      · intro hu0
        apply hv0
        have hsub : (⟨v, hvS⟩ : S) = 0 := bS.repr.injective (hu0.trans (map_zero _).symm)
        exact congrArg Subtype.val hsub
      · have hfx : f x ∈ Y := hx
        have hinner := hvy (f x) hfx
        have hsub : f x - z = ιS x := by simp [f]
        have hv_eq : ιS (bS.repr ⟨v, hvS⟩) = v := by
          rw [hιS_apply, bS.repr.symm_apply_apply]
        rw [← ιS.inner_map_map, hv_eq, ← hsub]
        exact hinner
    · rintro ⟨u, hu0, hux⟩
      refine ⟨ιS u, (bS.repr.symm u).2, ?_, fun y hy ↦ ?_⟩
      · intro hv0
        exact hu0 (ιS.injective (hv0.trans (map_zero _).symm))
      · rw [← hsurj_Y] at hy
        rcases hy with ⟨x, hx, rfl⟩
        have hsub : f x - z = ιS x := by simp [f]
        rw [hsub, ιS.inner_map_map]
        exact hux x hx
  have hpyth : ∀ (u : EuclideanSpace ℝ (Fin m)) (w : EuclideanSpace ℝ (Fin (n - m))),
      Metric.infDist (z + L (euclideanSplitEquiv hm (WithLp.toLp 2 (u, w)))) Y =
        Real.sqrt (Metric.infDist u Y_m ^ 2 + ‖w‖ ^ 2) := by
    intro u w
    have hL_split : L (euclideanSplitEquiv hm (WithLp.toLp 2 (u, w))) = ιS u + ιOrt w := by
      change Φ ((euclideanSplitEquiv hm).symm (euclideanSplitEquiv hm (WithLp.toLp 2 (u, w)))) =
        ιS u + ιOrt w
      rw [(euclideanSplitEquiv hm).symm_apply_apply]
      rfl
    rw [hL_split]
    exact infDist_add_orthogonal_eq_sqrt ιS ιOrt (fun x ↦ (bS.repr.symm x).2)
      (fun v ↦ (bOrt.repr.symm v).2) hne hYm_fin hYm_ne hsurj_Y u w
  exact ⟨L, Y_m, hYm_fin, hYm_ne, haff_m, hproj_m, hconv_m, hdist0, hdist_pos, hcone, hpyth⟩

/-! ### 2. Pythagorean lift definition and basic API -/

/-- The Pythagorean lift of `g : EuclideanSpace ℝ (Fin m) → ℝ` to `EuclideanSpace ℝ (Fin n)`
(`m ≤ n`), mapping `q` with `(u, v) = (euclideanSplitEquiv hm).symm q` to `√(g u ^ 2 + ‖v‖ ^ 2)`. -/
noncomputable def pythagoreanLift {n m : ℕ} (hm : m ≤ n)
    (g : EuclideanSpace ℝ (Fin m) → ℝ) (q : EuclideanSpace ℝ (Fin n)) : ℝ :=
  let uv := WithLp.ofLp ((euclideanSplitEquiv hm).symm q)
  Real.sqrt (g uv.1 ^ 2 + ‖uv.2‖ ^ 2)

theorem pythagoreanLift_def {n m : ℕ} (hm : m ≤ n)
    (g : EuclideanSpace ℝ (Fin m) → ℝ) (q : EuclideanSpace ℝ (Fin n)) :
    pythagoreanLift hm g q =
      let uv := WithLp.ofLp ((euclideanSplitEquiv hm).symm q)
      Real.sqrt (g uv.1 ^ 2 + ‖uv.2‖ ^ 2) := by
  rfl

@[simp, grind =]
theorem pythagoreanLift_euclideanSplitEquiv {n m : ℕ} (hm : m ≤ n)
    (g : EuclideanSpace ℝ (Fin m) → ℝ)
    (u : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin (n - m))) :
    pythagoreanLift hm g (euclideanSplitEquiv hm (WithLp.toLp 2 (u, v))) =
      Real.sqrt (g u ^ 2 + ‖v‖ ^ 2) := by
  simp only [pythagoreanLift, LinearIsometryEquiv.symm_apply_apply, WithLp.ofLp_toLp]

@[simp]
theorem pythagoreanLift_zero {n m : ℕ} (hm : m ≤ n)
    {g : EuclideanSpace ℝ (Fin m) → ℝ} (hg0 : 0 ≤ g 0) :
    pythagoreanLift hm g 0 = g 0 := by
  have h0 : (0 : EuclideanSpace ℝ (Fin n)) =
      euclideanSplitEquiv hm (WithLp.toLp 2 (0, 0)) := by
    rw [← map_zero (euclideanSplitEquiv hm)]
    congr 1
  rw [h0, pythagoreanLift_euclideanSplitEquiv, norm_zero, zero_pow two_ne_zero, add_zero,
    Real.sqrt_sq hg0]

/-- If `f : EuclideanSpace ℝ (Fin n) → ℝ` evaluates on `euclideanSplitEquiv hm (u, w)` to
`√(g u ^ 2 + ‖w‖ ^ 2)` for all `u` and `w`, then `f = pythagoreanLift hm g`. -/
theorem eq_pythagoreanLift_of_forall_euclideanSplitEquiv {n m : ℕ} (hm : m ≤ n)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {g : EuclideanSpace ℝ (Fin m) → ℝ}
    (h : ∀ (u : EuclideanSpace ℝ (Fin m)) (w : EuclideanSpace ℝ (Fin (n - m))),
      f (euclideanSplitEquiv hm (WithLp.toLp 2 (u, w))) = Real.sqrt (g u ^ 2 + ‖w‖ ^ 2)) :
    f = pythagoreanLift hm g := by
  ext q
  let uv := (euclideanSplitEquiv hm).symm q
  have hq : q = euclideanSplitEquiv hm (WithLp.toLp 2 (uv.fst, uv.snd)) :=
    ((euclideanSplitEquiv hm).apply_symm_apply q).symm
  rw [hq, h uv.fst uv.snd, pythagoreanLift_euclideanSplitEquiv]

/-- Continuity of `pythagoreanLift hm g` whenever `g` is continuous. -/
@[fun_prop]
theorem continuous_pythagoreanLift {n m : ℕ} (hm : m ≤ n)
    {g : EuclideanSpace ℝ (Fin m) → ℝ} (hg : Continuous g) :
    Continuous (pythagoreanLift hm g) := by
  have hfst : Continuous fun q : EuclideanSpace ℝ (Fin n) ↦
      (WithLp.ofLp ((euclideanSplitEquiv hm).symm q)).1 :=
    (WithLp.continuous_fst 2 _ _).comp (euclideanSplitEquiv hm).symm.continuous
  have hsnd : Continuous fun q : EuclideanSpace ℝ (Fin n) ↦
      (WithLp.ofLp ((euclideanSplitEquiv hm).symm q)).2 :=
    (WithLp.continuous_snd 2 _ _).comp (euclideanSplitEquiv hm).symm.continuous
  unfold pythagoreanLift
  exact Real.continuous_sqrt.comp
    (((continuous_pow 2).comp (hg.comp hfst)).add ((continuous_pow 2).comp hsnd.norm))

/-! ### 3. Local homeomorphism combinators and explicit coordinate lifts -/

private def restrictOpenHomeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {U : Set X} {V W : Set Y} (φ : ↥U ≃ₜ ↥V) :
    ↥{x : X | ∃ hx : x ∈ U, (φ ⟨x, hx⟩ : Y) ∈ W} ≃ₜ ↥(V ∩ W) where
  toFun p := ⟨(φ ⟨p.1, p.2.1⟩ : Y), ⟨(φ ⟨p.1, p.2.1⟩).2, p.2.2⟩⟩
  invFun q := ⟨(φ.symm ⟨q.1, q.2.1⟩ : X), ⟨(φ.symm ⟨q.1, q.2.1⟩).2, by simp [q.2.2]⟩⟩
  left_inv p := by ext; simp
  right_inv q := by ext; simp
  continuous_toFun :=
    Continuous.subtype_mk
      (continuous_subtype_val.comp
        (φ.continuous.comp (Continuous.subtype_mk continuous_subtype_val _))) _
  continuous_invFun :=
    Continuous.subtype_mk
      (continuous_subtype_val.comp
        (φ.symm.continuous.comp (Continuous.subtype_mk continuous_subtype_val _))) _

private lemma isOpen_restrictOpenHomeomorphDom {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    {U : Set X} {V W : Set Y} (hU : IsOpen U) (φ : ↥U ≃ₜ ↥V) (hW : IsOpen W) :
    IsOpen {x : X | ∃ hx : x ∈ U, (φ ⟨x, hx⟩ : Y) ∈ W} := by
  have heq : {x : X | ∃ hx : x ∈ U, (φ ⟨x, hx⟩ : Y) ∈ W} =
      Subtype.val '' {p : ↥U | (φ p : Y) ∈ W} := by
    ext x
    exact ⟨fun ⟨hx, hp⟩ ↦ ⟨⟨x, hx⟩, hp, rfl⟩, fun ⟨⟨_, hy⟩, hp, hEq⟩ ↦ hEq ▸ ⟨hy, hp⟩⟩
  rw [heq]
  exact hU.isOpenMap_subtype_val _ (hW.preimage (continuous_subtype_val.comp φ.continuous))

private def composeOpenHomeomorph {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {U : Set X} {V₁ V₂ : Set Y} {W : Set Z} (φ : ↥U ≃ₜ ↥V₁) (ψ : ↥V₂ ≃ₜ ↥W) :
    ↥{x : X | ∃ hx : x ∈ U, (φ ⟨x, hx⟩ : Y) ∈ V₂} ≃ₜ
      ↥{z : Z | ∃ hz : z ∈ W, (ψ.symm ⟨z, hz⟩ : Y) ∈ V₁} :=
  (restrictOpenHomeomorph (W := V₂) φ).trans
    ((Homeomorph.setCongr (Set.inter_comm V₁ V₂)).trans
      (restrictOpenHomeomorph (W := V₁) ψ.symm).symm)

private lemma composeOpenHomeomorph_apply_coe {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {U : Set X} {V₁ V₂ : Set Y} {W : Set Z} (φ : ↥U ≃ₜ ↥V₁) (ψ : ↥V₂ ≃ₜ ↥W)
    (p : ↥{x : X | ∃ hx : x ∈ U, (φ ⟨x, hx⟩ : Y) ∈ V₂}) :
    (composeOpenHomeomorph φ ψ p : Z) = (ψ ⟨(φ ⟨p.1, p.2.1⟩ : Y), p.2.2⟩ : Z) :=
  rfl

private noncomputable def liftFirstFactorHomeomorph {n m : ℕ} (hm : m ≤ n)
    {A₁ A₂ : Set (EuclideanSpace ℝ (Fin m))} (α : ↥A₁ ≃ₜ ↥A₂) :
    ↥{q : EuclideanSpace ℝ (Fin n) | ((euclideanSplitEquiv hm).symm q).fst ∈ A₁} ≃ₜ
      ↥{q : EuclideanSpace ℝ (Fin n) | ((euclideanSplitEquiv hm).symm q).fst ∈ A₂} where
  toFun q :=
    ⟨euclideanSplitEquiv hm (WithLp.toLp 2
      ((α ⟨((euclideanSplitEquiv hm).symm q.1).fst, q.2⟩ : EuclideanSpace ℝ (Fin m)),
        ((euclideanSplitEquiv hm).symm q.1).snd)), by simp⟩
  invFun r :=
    ⟨euclideanSplitEquiv hm (WithLp.toLp 2
      ((α.symm ⟨((euclideanSplitEquiv hm).symm r.1).fst, r.2⟩ : EuclideanSpace ℝ (Fin m)),
        ((euclideanSplitEquiv hm).symm r.1).snd)), by simp⟩
  left_inv q := by
    ext1
    simp only [LinearIsometryEquiv.symm_apply_apply, WithLp.toLp_fst, WithLp.toLp_snd,
      Subtype.coe_eta, Homeomorph.symm_apply_apply]
    exact (euclideanSplitEquiv hm).apply_symm_apply q.1
  right_inv r := by
    ext1
    simp only [LinearIsometryEquiv.symm_apply_apply, WithLp.toLp_fst, WithLp.toLp_snd,
      Subtype.coe_eta, Homeomorph.apply_symm_apply]
    exact (euclideanSplitEquiv hm).apply_symm_apply r.1
  continuous_toFun :=
    Continuous.subtype_mk ((euclideanSplitEquiv hm).continuous.comp
      ((WithLp.prod_continuous_toLp 2 _ _).comp ((continuous_subtype_val.comp
        (α.continuous.comp (Continuous.subtype_mk ((WithLp.continuous_fst 2 _ _).comp
          ((euclideanSplitEquiv hm).symm.continuous.comp continuous_subtype_val)) _))).prodMk
        ((WithLp.continuous_snd 2 _ _).comp
          ((euclideanSplitEquiv hm).symm.continuous.comp continuous_subtype_val))))) _
  continuous_invFun :=
    Continuous.subtype_mk ((euclideanSplitEquiv hm).continuous.comp
      ((WithLp.prod_continuous_toLp 2 _ _).comp ((continuous_subtype_val.comp
        (α.symm.continuous.comp (Continuous.subtype_mk ((WithLp.continuous_fst 2 _ _).comp
          ((euclideanSplitEquiv hm).symm.continuous.comp continuous_subtype_val)) _))).prodMk
        ((WithLp.continuous_snd 2 _ _).comp
          ((euclideanSplitEquiv hm).symm.continuous.comp continuous_subtype_val))))) _

private lemma liftFirstFactorHomeomorph_apply_split {n m : ℕ} (hm : m ≤ n)
    {A₁ A₂ : Set (EuclideanSpace ℝ (Fin m))} (α : ↥A₁ ≃ₜ ↥A₂)
    {u : EuclideanSpace ℝ (Fin m)} (hu : u ∈ A₁) (v : EuclideanSpace ℝ (Fin (n - m)))
    {q : EuclideanSpace ℝ (Fin n)} (hq : q = euclideanSplitEquiv hm (WithLp.toLp 2 (u, v)))
    (hmem : q ∈ {r : EuclideanSpace ℝ (Fin n) | ((euclideanSplitEquiv hm).symm r).fst ∈ A₁}) :
    (liftFirstFactorHomeomorph hm α ⟨q, hmem⟩ : EuclideanSpace ℝ (Fin n)) =
      euclideanSplitEquiv hm (WithLp.toLp 2 ((α ⟨u, hu⟩ : EuclideanSpace ℝ (Fin m)), v)) := by
  subst hq
  change euclideanSplitEquiv hm (WithLp.toLp 2
    ((α ⟨((euclideanSplitEquiv hm).symm (euclideanSplitEquiv hm (WithLp.toLp 2 (u, v)))).fst,
      hmem⟩ : EuclideanSpace ℝ (Fin m)),
      ((euclideanSplitEquiv hm).symm (euclideanSplitEquiv hm (WithLp.toLp 2 (u, v)))).snd)) = _
  have hfst : (⟨((euclideanSplitEquiv hm).symm
      (euclideanSplitEquiv hm (WithLp.toLp 2 (u, v)))).fst, hmem⟩ : ↥A₁) = ⟨u, hu⟩ := by
    ext1; simp
  have hsnd : ((euclideanSplitEquiv hm).symm
      (euclideanSplitEquiv hm (WithLp.toLp 2 (u, v)))).snd = v := by simp
  rw [hfst, hsnd]

private lemma liftFirstFactorHomeomorph_zero {n m : ℕ} (hm : m ≤ n)
    {A₁ A₂ : Set (EuclideanSpace ℝ (Fin m))} (α : ↥A₁ ≃ₜ ↥A₂)
    (h0A₁ : (0 : EuclideanSpace ℝ (Fin m)) ∈ A₁)
    (hα0 : (α ⟨0, h0A₁⟩ : EuclideanSpace ℝ (Fin m)) = 0)
    (h0B₁ : (0 : EuclideanSpace ℝ (Fin n)) ∈
      {q : EuclideanSpace ℝ (Fin n) | ((euclideanSplitEquiv hm).symm q).fst ∈ A₁}) :
    (liftFirstFactorHomeomorph hm α ⟨0, h0B₁⟩ : EuclideanSpace ℝ (Fin n)) = 0 := by
  have h0_eq : (0 : EuclideanSpace ℝ (Fin n)) = euclideanSplitEquiv hm (WithLp.toLp 2 (0, 0)) := by
    rw [← map_zero (euclideanSplitEquiv hm)]; congr 1
  rw [liftFirstFactorHomeomorph_apply_split hm α h0A₁ 0 h0_eq h0B₁, hα0, ← h0_eq]

private lemma quadForm_inv_sqrt_smul {n m : ℕ} {R : ℝ} (hR : 0 < R)
    {q : EuclideanSpace ℝ (Fin n)} (hq : 0 < R ^ 2 + quadForm n m q) :
    quadForm n m ((Real.sqrt (R + Real.sqrt (R ^ 2 + quadForm n m q)))⁻¹ • q) =
      Real.sqrt (R ^ 2 + quadForm n m q) - R := by
  set A := Real.sqrt (R ^ 2 + quadForm n m q)
  have hRA_pos : 0 < R + A := by linarith [Real.sqrt_pos.mpr hq]
  have hA_sq : quadForm n m q = (A - R) * (R + A) := by
    linarith [Real.sq_sqrt hq.le, show (A - R) * (R + A) = A ^ 2 - R ^ 2 by ring]
  rw [quadForm_smul, inv_pow, Real.sq_sqrt hRA_pos.le, hA_sq]
  field_simp [hRA_pos.ne']

private noncomputable def quadRescaleHomeomorph (n m : ℕ) {R : ℝ} (hR : 0 < R) :
    ↥{w : EuclideanSpace ℝ (Fin n) | -R < quadForm n m w} ≃ₜ
      ↥{q : EuclideanSpace ℝ (Fin n) | -(R ^ 2) < quadForm n m q} where
  toFun w :=
    ⟨Real.sqrt (2 * R + quadForm n m w.1) • w.1, by
      have hw : 0 < R + quadForm n m w.1 := by linarith [show -R < quadForm n m w.1 from w.2]
      have hsq : R ^ 2 + quadForm n m (Real.sqrt (2 * R + quadForm n m w.1) • w.1) =
          (R + quadForm n m w.1) ^ 2 := by
        rw [quadForm_smul, Real.sq_sqrt (by linarith)]; ring
      change -(R ^ 2) < quadForm n m (Real.sqrt (2 * R + quadForm n m w.1) • w.1)
      linarith [sq_pos_of_pos hw]⟩
  invFun q :=
    ⟨(Real.sqrt (R + Real.sqrt (R ^ 2 + quadForm n m q.1)))⁻¹ • q.1, by
      have hq : 0 < R ^ 2 + quadForm n m q.1 := by
        linarith [show -(R ^ 2) < quadForm n m q.1 from q.2]
      change -R < quadForm n m ((Real.sqrt (R + Real.sqrt (R ^ 2 + quadForm n m q.1)))⁻¹ • q.1)
      rw [quadForm_inv_sqrt_smul hR hq]
      linarith [Real.sqrt_pos.mpr hq]⟩
  left_inv w := by
    ext1; dsimp only
    have hw : 0 < R + quadForm n m w.1 := by linarith [show -R < quadForm n m w.1 from w.2]
    have h2R_pos : 0 < 2 * R + quadForm n m w.1 := by linarith
    set s := Real.sqrt (2 * R + quadForm n m w.1)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr h2R_pos
    have hsq : R ^ 2 + quadForm n m (s • w.1) = (R + quadForm n m w.1) ^ 2 := by
      rw [quadForm_smul, Real.sq_sqrt h2R_pos.le]; ring
    have hinner_sqrt : Real.sqrt (R + Real.sqrt (R ^ 2 + quadForm n m (s • w.1))) = s := by
      rw [hsq, Real.sqrt_sq hw.le, show R + (R + quadForm n m w.1) = 2 * R + quadForm n m w.1 by
        ring]
    rw [hinner_sqrt, smul_smul, inv_mul_cancel₀ hs_pos.ne', one_smul]
  right_inv q := by
    ext1; dsimp only
    have hq : 0 < R ^ 2 + quadForm n m q.1 := by
      linarith [show -(R ^ 2) < quadForm n m q.1 from q.2]
    set A := Real.sqrt (R ^ 2 + quadForm n m q.1)
    have hRA_pos : 0 < R + A := by linarith [Real.sqrt_pos.mpr hq]
    set t := Real.sqrt (R + A)
    have ht_pos : 0 < t := Real.sqrt_pos.mpr hRA_pos
    have hout_sqrt : Real.sqrt (2 * R + quadForm n m (t⁻¹ • q.1)) = t := by
      rw [quadForm_inv_sqrt_smul hR hq, show 2 * R + (A - R) = R + A by ring]
    rw [hout_sqrt, smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul]
  continuous_toFun :=
    Continuous.subtype_mk
      ((Real.continuous_sqrt.comp
        (continuous_const.add ((continuous_quadForm n m).comp continuous_subtype_val))).smul
        continuous_subtype_val) _
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    have hden : Continuous fun q :
        ↥{q : EuclideanSpace ℝ (Fin n) | -(R ^ 2) < quadForm n m q} ↦
        Real.sqrt (R + Real.sqrt (R ^ 2 + quadForm n m q.1)) :=
      Real.continuous_sqrt.comp
        (continuous_const.add
          (Real.continuous_sqrt.comp
            (continuous_const.add ((continuous_quadForm n m).comp continuous_subtype_val))))
    have hne : ∀ q : ↥{q : EuclideanSpace ℝ (Fin n) | -(R ^ 2) < quadForm n m q},
        Real.sqrt (R + Real.sqrt (R ^ 2 + quadForm n m q.1)) ≠ 0 := fun q ↦
      (Real.sqrt_pos.mpr (by linarith [Real.sqrt_nonneg (R ^ 2 + quadForm n m q.1)])).ne'
    exact (hden.inv₀ hne).smul continuous_subtype_val

/-- If `g : EuclideanSpace ℝ (Fin m) → ℝ` has `g 0 > 0` and `0` is a non-degenerate topological
critical point of `g` of index `m`, then `0` is a non-degenerate topological critical point of
`pythagoreanLift hm g` of index `m` on `EuclideanSpace ℝ (Fin n)`. -/
theorem isNondegTopCriticalPoint_pythagoreanLift {n m : ℕ} (hm : m ≤ n)
    {g : EuclideanSpace ℝ (Fin m) → ℝ} (hg0 : 0 < g 0)
    (hcrit : IsNondegTopCriticalPoint g m 0) :
    IsNondegTopCriticalPoint (pythagoreanLift hm g) m 0 := by
  set R := g 0
  obtain ⟨-, V₁, V₂, h0V₁, φ₁, hV₁, hV₂, -, hφ₁0, hgφ₁⟩ :=
    isNondegTopCriticalPoint_iff.mp hcrit
  let U_mm : Set (EuclideanSpace ℝ (Fin m)) := {p | -R < quadForm m m p}
  let V_mm : Set (EuclideanSpace ℝ (Fin m)) := {q | -(R ^ 2) < quadForm m m q}
  have hU_mm_open : IsOpen U_mm :=
    isOpen_lt continuous_const (continuous_quadForm m m)
  have hV_mm_open : IsOpen V_mm :=
    isOpen_lt continuous_const (continuous_quadForm m m)
  let Θ_mm := quadRescaleHomeomorph m m hg0
  let α := composeOpenHomeomorph Θ_mm.symm φ₁
  let A₁ : Set (EuclideanSpace ℝ (Fin m)) :=
    {q | ∃ hq : q ∈ V_mm, (Θ_mm.symm ⟨q, hq⟩ : EuclideanSpace ℝ (Fin m)) ∈ V₁}
  let A₂ : Set (EuclideanSpace ℝ (Fin m)) :=
    {y | ∃ hy : y ∈ V₂, (φ₁.symm ⟨y, hy⟩ : EuclideanSpace ℝ (Fin m)) ∈ U_mm}
  have hA₁_open : IsOpen A₁ := isOpen_restrictOpenHomeomorphDom hV_mm_open Θ_mm.symm hV₁
  have hA₂_open : IsOpen A₂ := isOpen_restrictOpenHomeomorphDom hV₂ φ₁.symm hU_mm_open
  have h0V_mm : (0 : EuclideanSpace ℝ (Fin m)) ∈ V_mm := by
    change -(R ^ 2) < quadForm m m 0
    rw [quadForm_zero_right]
    exact neg_lt_zero.mpr (sq_pos_of_pos hg0)
  have hΘ_mm_symm0 : (Θ_mm.symm ⟨0, h0V_mm⟩ : EuclideanSpace ℝ (Fin m)) = 0 := by
    simp [Θ_mm, quadRescaleHomeomorph]
  have h0A₁ : (0 : EuclideanSpace ℝ (Fin m)) ∈ A₁ := ⟨h0V_mm, hΘ_mm_symm0.symm ▸ h0V₁⟩
  have hα0 : (α ⟨0, h0A₁⟩ : EuclideanSpace ℝ (Fin m)) = 0 := by
    rw [composeOpenHomeomorph_apply_coe]
    have hsub : (⟨(Θ_mm.symm ⟨0, h0V_mm⟩ : EuclideanSpace ℝ (Fin m)), h0A₁.2⟩ : ↥V₁) =
        ⟨0, h0V₁⟩ := Subtype.ext hΘ_mm_symm0
    rw [hsub, hφ₁0]
  have hgα_sq : ∀ q : ↥A₁, g (α q) ^ 2 = R ^ 2 - ‖(q : EuclideanSpace ℝ (Fin m))‖ ^ 2 := by
    intro q
    rw [composeOpenHomeomorph_apply_coe, hgφ₁]
    set p_sub := Θ_mm.symm ⟨q.1, q.2.1⟩
    have hp_eq : Θ_mm p_sub = ⟨q.1, q.2.1⟩ := Θ_mm.apply_symm_apply ⟨q.1, q.2.1⟩
    have hq_eq : Real.sqrt (2 * R + quadForm m m p_sub.1) • p_sub.1 = q.1 :=
      congrArg Subtype.val hp_eq
    have hp_bound : 0 < R + quadForm m m p_sub.1 := by
      have hlt : -R < quadForm m m p_sub.1 := p_sub.2
      linarith
    have h2R : 0 ≤ 2 * R + quadForm m m p_sub.1 := by linarith
    have hquad_q : R ^ 2 + quadForm m m q.1 = (R + quadForm m m p_sub.1) ^ 2 := by
      rw [← hq_eq, quadForm_smul, Real.sq_sqrt h2R]
      ring
    change (R + quadForm m m p_sub.1) ^ 2 = R ^ 2 - ‖q.1‖ ^ 2
    rw [← hquad_q, quadForm_self_index]
    ring
  let α_lift := liftFirstFactorHomeomorph hm α
  let B₁ : Set (EuclideanSpace ℝ (Fin n)) :=
    {q | ((euclideanSplitEquiv hm).symm q).fst ∈ A₁}
  let B₂ : Set (EuclideanSpace ℝ (Fin n)) :=
    {q | ((euclideanSplitEquiv hm).symm q).fst ∈ A₂}
  have hB₁_open : IsOpen B₁ :=
    hA₁_open.preimage ((WithLp.continuous_fst 2 _ _).comp (euclideanSplitEquiv hm).symm.continuous)
  have hB₂_open : IsOpen B₂ :=
    hA₂_open.preimage ((WithLp.continuous_fst 2 _ _).comp (euclideanSplitEquiv hm).symm.continuous)
  let U_nm : Set (EuclideanSpace ℝ (Fin n)) := {w | -R < quadForm n m w}
  let V_nm : Set (EuclideanSpace ℝ (Fin n)) := {q | -(R ^ 2) < quadForm n m q}
  have hU_nm_open : IsOpen U_nm := isOpen_lt continuous_const (continuous_quadForm n m)
  have hV_nm_open : IsOpen V_nm := isOpen_lt continuous_const (continuous_quadForm n m)
  let Θ_nm := quadRescaleHomeomorph n m hg0
  let φ := composeOpenHomeomorph Θ_nm α_lift
  let W₁ : Set (EuclideanSpace ℝ (Fin n)) :=
    {w | ∃ hw : w ∈ U_nm, (Θ_nm ⟨w, hw⟩ : EuclideanSpace ℝ (Fin n)) ∈ B₁}
  let W₂ : Set (EuclideanSpace ℝ (Fin n)) :=
    {r | ∃ hr : r ∈ B₂, (α_lift.symm ⟨r, hr⟩ : EuclideanSpace ℝ (Fin n)) ∈ V_nm}
  have hW₁_open : IsOpen W₁ := isOpen_restrictOpenHomeomorphDom hU_nm_open Θ_nm hB₁_open
  have hW₂_open : IsOpen W₂ := isOpen_restrictOpenHomeomorphDom hB₂_open α_lift.symm hV_nm_open
  have h0U_nm : (0 : EuclideanSpace ℝ (Fin n)) ∈ U_nm := by
    change -R < quadForm n m 0
    rw [quadForm_zero_right]
    linarith
  have hΘ_nm0 : (Θ_nm ⟨0, h0U_nm⟩ : EuclideanSpace ℝ (Fin n)) = 0 := by
    simp [Θ_nm, quadRescaleHomeomorph]
  have h0B₁ : (0 : EuclideanSpace ℝ (Fin n)) ∈ B₁ := by
    simpa [B₁] using h0A₁
  have h0W₁ : (0 : EuclideanSpace ℝ (Fin n)) ∈ W₁ := ⟨h0U_nm, hΘ_nm0.symm ▸ h0B₁⟩
  have hφ0 : (φ ⟨0, h0W₁⟩ : EuclideanSpace ℝ (Fin n)) = 0 := by
    rw [composeOpenHomeomorph_apply_coe]
    have hsub : (⟨(Θ_nm ⟨0, h0U_nm⟩ : EuclideanSpace ℝ (Fin n)), h0W₁.2⟩ : ↥B₁) = ⟨0, h0B₁⟩ :=
      Subtype.ext hΘ_nm0
    rw [hsub]
    exact liftFirstFactorHomeomorph_zero hm α h0A₁ hα0 h0B₁
  refine isNondegTopCriticalPoint_iff.mpr
    ⟨hm, W₁, W₂, h0W₁, φ, hW₁_open, hW₂_open, hφ0 ▸ (φ ⟨0, h0W₁⟩).2, hφ0, fun w ↦ ?_⟩
  rw [pythagoreanLift_zero hm hg0.le, composeOpenHomeomorph_apply_coe]
  set q := (Θ_nm ⟨w.1, w.2.1⟩ : EuclideanSpace ℝ (Fin n))
  have hα_lift_val :
      (α_lift ⟨q, w.2.2⟩ : EuclideanSpace ℝ (Fin n)) =
        euclideanSplitEquiv hm
          (WithLp.toLp 2
            ((α ⟨((euclideanSplitEquiv hm).symm q).fst, w.2.2⟩ : EuclideanSpace ℝ (Fin m)),
              ((euclideanSplitEquiv hm).symm q).snd)) := rfl
  rw [hα_lift_val, pythagoreanLift_euclideanSplitEquiv, hgα_sq]
  have hquad_q : R ^ 2 - ‖((euclideanSplitEquiv hm).symm q).fst‖ ^ 2 +
      ‖((euclideanSplitEquiv hm).symm q).snd‖ ^ 2 = R ^ 2 + quadForm n m q := by
    rw [quadForm_eq_neg_norm_fst_sq_add_norm_snd_sq hm q]
    ring
  rw [hquad_q]
  have hw_pos : 0 < R + quadForm n m w.1 := by
    have hlt : -R < quadForm n m w.1 := w.2.1
    linarith
  have h2R : 0 ≤ 2 * R + quadForm n m w.1 := by linarith
  have hq_def : q = Real.sqrt (2 * R + quadForm n m w.1) • w.1 := rfl
  have hsq : R ^ 2 + quadForm n m q = (R + quadForm n m w.1) ^ 2 := by
    rw [hq_def, quadForm_smul, Real.sq_sqrt h2R]
    ring
  rw [hsq, Real.sqrt_sq hw_pos.le]

private noncomputable def updateFirstCoord {m : ℕ} (hm_pos : 0 < m)
    (u : EuclideanSpace ℝ (Fin m)) (t : ℝ) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (Function.update (WithLp.ofLp u) ⟨0, hm_pos⟩ t)

private lemma updateFirstCoord_zero_apply {m : ℕ} (hm_pos : 0 < m)
    (u : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    updateFirstCoord hm_pos u t ⟨0, hm_pos⟩ = t := by
  simp [updateFirstCoord]

private lemma updateFirstCoord_idem {m : ℕ} (hm_pos : 0 < m)
    (u : EuclideanSpace ℝ (Fin m)) (t₁ t₂ : ℝ) :
    updateFirstCoord hm_pos (updateFirstCoord hm_pos u t₁) t₂ = updateFirstCoord hm_pos u t₂ := by
  apply WithLp.ofLp_injective
  simp [updateFirstCoord]

private lemma updateFirstCoord_self {m : ℕ} (hm_pos : 0 < m)
    (u : EuclideanSpace ℝ (Fin m)) :
    updateFirstCoord hm_pos u (u ⟨0, hm_pos⟩) = u := by
  apply WithLp.ofLp_injective
  simp [updateFirstCoord]

private lemma continuous_updateFirstCoord {m : ℕ} {X : Type*} [TopologicalSpace X]
    (hm_pos : 0 < m) {u : X → EuclideanSpace ℝ (Fin m)} {t : X → ℝ}
    (hu : Continuous u) (ht : Continuous t) :
    Continuous fun x ↦ updateFirstCoord hm_pos (u x) (t x) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  by_cases hi : i = ⟨0, hm_pos⟩
  · subst hi
    simpa only [Function.update_self] using ht
  · have hi_cont : Continuous fun x ↦ (u x) i :=
      (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i).comp hu
    simpa only [Function.update_of_ne hi] using hi_cont

private abbrev regProdDom (n : ℕ) {m : ℕ} (hm_pos : 0 < m) (R : ℝ) :
    Set (WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin (n - m)))) :=
  {p | ‖p.snd‖ < R + p.fst ⟨0, hm_pos⟩}

private abbrev regProdCod (n : ℕ) {m : ℕ} (hm_pos : 0 < m) (R : ℝ) :
    Set (WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin (n - m)))) :=
  {q | 0 < R + q.fst ⟨0, hm_pos⟩}

private noncomputable def regPythagoreanRectifyProd {n m : ℕ} (hm_pos : 0 < m) (R : ℝ) :
    ↥(regProdDom n hm_pos R) ≃ₜ ↥(regProdCod n hm_pos R) where
  toFun p :=
    ⟨WithLp.toLp 2
      (updateFirstCoord hm_pos p.1.fst
        (Real.sqrt ((R + p.1.fst ⟨0, hm_pos⟩) ^ 2 - ‖p.1.snd‖ ^ 2) - R),
        p.1.snd), by
      change 0 < R + updateFirstCoord hm_pos p.1.fst
        (Real.sqrt ((R + p.1.fst ⟨0, hm_pos⟩) ^ 2 - ‖p.1.snd‖ ^ 2) - R) ⟨0, hm_pos⟩
      rw [updateFirstCoord_zero_apply]
      have hp : ‖p.1.snd‖ < R + p.1.fst ⟨0, hm_pos⟩ := p.2
      have hRp_nonneg : 0 ≤ R + p.1.fst ⟨0, hm_pos⟩ := (norm_nonneg _).trans hp.le
      have hsq_lt : ‖p.1.snd‖ ^ 2 < (R + p.1.fst ⟨0, hm_pos⟩) ^ 2 :=
        (sq_lt_sq₀ (norm_nonneg _) hRp_nonneg).mpr hp
      have hpos : 0 < Real.sqrt ((R + p.1.fst ⟨0, hm_pos⟩) ^ 2 - ‖p.1.snd‖ ^ 2) :=
        Real.sqrt_pos.mpr (sub_pos.mpr hsq_lt)
      linarith⟩
  invFun q :=
    ⟨WithLp.toLp 2
      (updateFirstCoord hm_pos q.1.fst
        (Real.sqrt ((R + q.1.fst ⟨0, hm_pos⟩) ^ 2 + ‖q.1.snd‖ ^ 2) - R),
        q.1.snd), by
      change ‖q.1.snd‖ < R + updateFirstCoord hm_pos q.1.fst
        (Real.sqrt ((R + q.1.fst ⟨0, hm_pos⟩) ^ 2 + ‖q.1.snd‖ ^ 2) - R) ⟨0, hm_pos⟩
      rw [updateFirstCoord_zero_apply]
      have hq : 0 < R + q.1.fst ⟨0, hm_pos⟩ := q.2
      have hsq_pos : 0 < (R + q.1.fst ⟨0, hm_pos⟩) ^ 2 := sq_pos_of_pos hq
      have hlt_sq : ‖q.1.snd‖ ^ 2 < (R + q.1.fst ⟨0, hm_pos⟩) ^ 2 + ‖q.1.snd‖ ^ 2 := by linarith
      have hlt : ‖q.1.snd‖ < Real.sqrt ((R + q.1.fst ⟨0, hm_pos⟩) ^ 2 + ‖q.1.snd‖ ^ 2) :=
        (Real.lt_sqrt (norm_nonneg _)).mpr hlt_sq
      linarith⟩
  left_inv p := by
    ext1
    apply WithLp.ofLp_injective
    apply Prod.ext
    · dsimp only [WithLp.ofLp_toLp, WithLp.toLp_fst, WithLp.toLp_snd]
      rw [updateFirstCoord_zero_apply, updateFirstCoord_idem]
      have hp : ‖p.1.snd‖ < R + p.1.fst ⟨0, hm_pos⟩ := p.2
      have hRp_nonneg : 0 ≤ R + p.1.fst ⟨0, hm_pos⟩ := (norm_nonneg _).trans hp.le
      have hsub_nonneg : 0 ≤ (R + p.1.fst ⟨0, hm_pos⟩) ^ 2 - ‖p.1.snd‖ ^ 2 :=
        sub_nonneg.mpr ((sq_le_sq₀ (norm_nonneg _) hRp_nonneg).mpr hp.le)
      have hval :
          Real.sqrt
              ((R + (Real.sqrt ((R + p.1.fst ⟨0, hm_pos⟩) ^ 2 - ‖p.1.snd‖ ^ 2) - R)) ^ 2 +
                ‖p.1.snd‖ ^ 2) - R = p.1.fst ⟨0, hm_pos⟩ := by
        rw [add_sub_cancel, Real.sq_sqrt hsub_nonneg, sub_add_cancel,
          Real.sqrt_sq hRp_nonneg, add_sub_cancel_left]
      rw [hval, updateFirstCoord_self, WithLp.ofLp_fst]
    · exact (WithLp.ofLp_snd _).symm
  right_inv q := by
    ext1
    apply WithLp.ofLp_injective
    apply Prod.ext
    · dsimp only [WithLp.ofLp_toLp, WithLp.toLp_fst, WithLp.toLp_snd]
      rw [updateFirstCoord_zero_apply, updateFirstCoord_idem]
      have hq : 0 < R + q.1.fst ⟨0, hm_pos⟩ := q.2
      have hsum_nonneg : 0 ≤ (R + q.1.fst ⟨0, hm_pos⟩) ^ 2 + ‖q.1.snd‖ ^ 2 := by positivity
      have hval :
          Real.sqrt
              ((R + (Real.sqrt ((R + q.1.fst ⟨0, hm_pos⟩) ^ 2 + ‖q.1.snd‖ ^ 2) - R)) ^ 2 -
                ‖q.1.snd‖ ^ 2) - R = q.1.fst ⟨0, hm_pos⟩ := by
        rw [add_sub_cancel, Real.sq_sqrt hsum_nonneg, add_sub_cancel_right,
          Real.sqrt_sq hq.le, add_sub_cancel_left]
      rw [hval, updateFirstCoord_self, WithLp.ofLp_fst]
    · exact (WithLp.ofLp_snd _).symm
  continuous_toFun := by
    have hfst : Continuous fun p : ↥(regProdDom n hm_pos R) ↦ p.1.fst :=
      (WithLp.continuous_fst 2 _ _).comp continuous_subtype_val
    have hsnd : Continuous fun p : ↥(regProdDom n hm_pos R) ↦ p.1.snd :=
      (WithLp.continuous_snd 2 _ _).comp continuous_subtype_val
    have h0 : Continuous fun p : ↥(regProdDom n hm_pos R) ↦ p.1.fst ⟨0, hm_pos⟩ :=
      (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) ⟨0, hm_pos⟩).comp hfst
    have hrad : Continuous fun p : ↥(regProdDom n hm_pos R) ↦
        (R + p.1.fst ⟨0, hm_pos⟩) ^ 2 - ‖p.1.snd‖ ^ 2 :=
      ((continuous_const.add h0).pow 2).sub (hsnd.norm.pow 2)
    have hcoord : Continuous fun p : ↥(regProdDom n hm_pos R) ↦
        Real.sqrt ((R + p.1.fst ⟨0, hm_pos⟩) ^ 2 - ‖p.1.snd‖ ^ 2) - R :=
      (Real.continuous_sqrt.comp hrad).sub continuous_const
    exact Continuous.subtype_mk
      ((WithLp.prod_continuous_toLp 2 _ _).comp
        ((continuous_updateFirstCoord hm_pos hfst hcoord).prodMk hsnd)) _
  continuous_invFun := by
    have hfst : Continuous fun q : ↥(regProdCod n hm_pos R) ↦ q.1.fst :=
      (WithLp.continuous_fst 2 _ _).comp continuous_subtype_val
    have hsnd : Continuous fun q : ↥(regProdCod n hm_pos R) ↦ q.1.snd :=
      (WithLp.continuous_snd 2 _ _).comp continuous_subtype_val
    have h0 : Continuous fun q : ↥(regProdCod n hm_pos R) ↦ q.1.fst ⟨0, hm_pos⟩ :=
      (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) ⟨0, hm_pos⟩).comp hfst
    have hrad : Continuous fun q : ↥(regProdCod n hm_pos R) ↦
        (R + q.1.fst ⟨0, hm_pos⟩) ^ 2 + ‖q.1.snd‖ ^ 2 :=
      ((continuous_const.add h0).pow 2).add (hsnd.norm.pow 2)
    have hcoord : Continuous fun q : ↥(regProdCod n hm_pos R) ↦
        Real.sqrt ((R + q.1.fst ⟨0, hm_pos⟩) ^ 2 + ‖q.1.snd‖ ^ 2) - R :=
      (Real.continuous_sqrt.comp hrad).sub continuous_const
    exact Continuous.subtype_mk
      ((WithLp.prod_continuous_toLp 2 _ _).comp
        ((continuous_updateFirstCoord hm_pos hfst hcoord).prodMk hsnd)) _

private noncomputable def preimageSplitHomeomorph {n m : ℕ} (hm : m ≤ n)
    (S : Set (WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin (n - m))))) :
    ↥((euclideanSplitEquiv hm).symm ⁻¹' S) ≃ₜ ↥S where
  toFun q := ⟨(euclideanSplitEquiv hm).symm q.1, q.2⟩
  invFun p := ⟨euclideanSplitEquiv hm p.1, by simp [p.2]⟩
  left_inv q := by
    ext1
    exact (euclideanSplitEquiv hm).apply_symm_apply q.1
  right_inv p := by
    ext1
    exact (euclideanSplitEquiv hm).symm_apply_apply p.1
  continuous_toFun :=
    Continuous.subtype_mk ((euclideanSplitEquiv hm).symm.continuous.comp continuous_subtype_val) _
  continuous_invFun :=
    Continuous.subtype_mk ((euclideanSplitEquiv hm).continuous.comp continuous_subtype_val) _

/-- If `g : EuclideanSpace ℝ (Fin m) → ℝ` has `g 0 > 0` and `0` is a topological regular point of
`g`, then `0` is a topological regular point of `pythagoreanLift hm g` on
`EuclideanSpace ℝ (Fin n)`. -/
theorem isTopRegularPoint_pythagoreanLift {n m : ℕ} (hm : m ≤ n)
    {g : EuclideanSpace ℝ (Fin m) → ℝ} (hg0 : 0 < g 0)
    (hreg : IsTopRegularPoint g 0) :
    IsTopRegularPoint (pythagoreanLift hm g) 0 := by
  set R := g 0
  obtain ⟨hm_pos, V₁, V₂, h0V₁, ψ₁, hV₁, hV₂, -, hψ₁0, hgψ₁⟩ :=
    isTopRegularPoint_iff.mp hreg
  have hn_pos : 0 < n := Nat.lt_of_lt_of_le hm_pos hm
  let U_P := regProdDom n hm_pos R
  let V_P := regProdCod n hm_pos R
  have hU_P_open : IsOpen U_P :=
    isOpen_lt (WithLp.continuous_snd 2 _ _).norm
      (continuous_const.add
        ((PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) ⟨0, hm_pos⟩).comp
          (WithLp.continuous_fst 2 _ _)))
  have hV_P_open : IsOpen V_P :=
    isOpen_lt continuous_const
      (continuous_const.add
        ((PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) ⟨0, hm_pos⟩).comp
          (WithLp.continuous_fst 2 _ _)))
  let U_reg : Set (EuclideanSpace ℝ (Fin n)) := (euclideanSplitEquiv hm).symm ⁻¹' U_P
  let V_reg : Set (EuclideanSpace ℝ (Fin n)) := (euclideanSplitEquiv hm).symm ⁻¹' V_P
  have hU_reg_open : IsOpen U_reg :=
    hU_P_open.preimage (euclideanSplitEquiv hm).symm.continuous
  have hV_reg_open : IsOpen V_reg :=
    hV_P_open.preimage (euclideanSplitEquiv hm).symm.continuous
  let Ξ : ↥U_reg ≃ₜ ↥V_reg :=
    (preimageSplitHomeomorph hm U_P).trans
      ((regPythagoreanRectifyProd hm_pos R).trans (preimageSplitHomeomorph hm V_P).symm)
  let B₁ : Set (EuclideanSpace ℝ (Fin n)) :=
    {q | ((euclideanSplitEquiv hm).symm q).fst ∈ V₁}
  let B₂ : Set (EuclideanSpace ℝ (Fin n)) :=
    {q | ((euclideanSplitEquiv hm).symm q).fst ∈ V₂}
  have hB₁_open : IsOpen B₁ :=
    hV₁.preimage ((WithLp.continuous_fst 2 _ _).comp (euclideanSplitEquiv hm).symm.continuous)
  have hB₂_open : IsOpen B₂ :=
    hV₂.preimage ((WithLp.continuous_fst 2 _ _).comp (euclideanSplitEquiv hm).symm.continuous)
  let ψ₁_lift := liftFirstFactorHomeomorph hm ψ₁
  let ψ := composeOpenHomeomorph Ξ ψ₁_lift
  let W₁ : Set (EuclideanSpace ℝ (Fin n)) :=
    {w | ∃ hw : w ∈ U_reg, (Ξ ⟨w, hw⟩ : EuclideanSpace ℝ (Fin n)) ∈ B₁}
  let W₂ : Set (EuclideanSpace ℝ (Fin n)) :=
    {r | ∃ hr : r ∈ B₂, (ψ₁_lift.symm ⟨r, hr⟩ : EuclideanSpace ℝ (Fin n)) ∈ V_reg}
  have hW₁_open : IsOpen W₁ := isOpen_restrictOpenHomeomorphDom hU_reg_open Ξ hB₁_open
  have hW₂_open : IsOpen W₂ := isOpen_restrictOpenHomeomorphDom hB₂_open ψ₁_lift.symm hV_reg_open
  have h0U_reg : (0 : EuclideanSpace ℝ (Fin n)) ∈ U_reg := by
    change ‖((euclideanSplitEquiv hm).symm 0).snd‖ <
      R + ((euclideanSplitEquiv hm).symm 0).fst ⟨0, hm_pos⟩
    simpa using hg0
  have hΞ0 : (Ξ ⟨0, h0U_reg⟩ : EuclideanSpace ℝ (Fin n)) = 0 := by
    change euclideanSplitEquiv hm
      (WithLp.toLp 2
        (updateFirstCoord hm_pos ((euclideanSplitEquiv hm).symm 0).fst
          (Real.sqrt
              ((R + ((euclideanSplitEquiv hm).symm 0).fst ⟨0, hm_pos⟩) ^ 2 -
                ‖((euclideanSplitEquiv hm).symm 0).snd‖ ^ 2) - R),
          ((euclideanSplitEquiv hm).symm 0).snd)) = 0
    simp only [map_zero, WithLp.zero_fst, WithLp.zero_snd, PiLp.zero_apply, add_zero, norm_zero,
      sq (0 : ℝ), mul_zero, sub_zero, Real.sqrt_sq hg0.le, sub_self]
    have hupd0 : updateFirstCoord hm_pos (0 : EuclideanSpace ℝ (Fin m)) 0 = 0 := by
      simpa using updateFirstCoord_self hm_pos 0
    rw [hupd0, ← map_zero (euclideanSplitEquiv hm)]
    congr 1
  have h0B₁ : (0 : EuclideanSpace ℝ (Fin n)) ∈ B₁ := by
    simpa [B₁] using h0V₁
  have h0W₁ : (0 : EuclideanSpace ℝ (Fin n)) ∈ W₁ := ⟨h0U_reg, hΞ0.symm ▸ h0B₁⟩
  have hψ0 : (ψ ⟨0, h0W₁⟩ : EuclideanSpace ℝ (Fin n)) = 0 := by
    rw [composeOpenHomeomorph_apply_coe]
    have hsub : (⟨(Ξ ⟨0, h0U_reg⟩ : EuclideanSpace ℝ (Fin n)), h0W₁.2⟩ : ↥B₁) = ⟨0, h0B₁⟩ :=
      Subtype.ext hΞ0
    rw [hsub]
    exact liftFirstFactorHomeomorph_zero hm ψ₁ h0V₁ hψ₁0 h0B₁
  refine isTopRegularPoint_iff.mpr
    ⟨hn_pos, W₁, W₂, h0W₁, ψ, hW₁_open, hW₂_open, hψ0 ▸ (ψ ⟨0, h0W₁⟩).2, hψ0, fun w ↦ ?_⟩
  rw [pythagoreanLift_zero hm hg0.le, composeOpenHomeomorph_apply_coe]
  set uv := (euclideanSplitEquiv hm).symm w.1
  set A := Real.sqrt ((R + uv.fst ⟨0, hm_pos⟩) ^ 2 - ‖uv.snd‖ ^ 2)
  set u' := updateFirstCoord hm_pos uv.fst (A - R)
  have hΞ_eq : (Ξ ⟨w.1, w.2.1⟩ : EuclideanSpace ℝ (Fin n)) =
      euclideanSplitEquiv hm (WithLp.toLp 2 (u', uv.snd)) := rfl
  have hu'_V₁ : u' ∈ V₁ := by
    have hmem : (Ξ ⟨w.1, w.2.1⟩ : EuclideanSpace ℝ (Fin n)) ∈ B₁ := w.2.2
    simpa [B₁, hΞ_eq] using hmem
  rw [liftFirstFactorHomeomorph_apply_split hm ψ₁ hu'_V₁ uv.snd hΞ_eq w.2.2,
    pythagoreanLift_euclideanSplitEquiv, hgψ₁]
  have hu'_0 : (⟨u', hu'_V₁⟩ : ↥V₁).1 ⟨0, hm_pos⟩ = A - R :=
    updateFirstCoord_zero_apply hm_pos uv.fst (A - R)
  change Real.sqrt ((R + (⟨u', hu'_V₁⟩ : ↥V₁).1 ⟨0, hm_pos⟩) ^ 2 + ‖uv.snd‖ ^ 2) =
    R + w.1 ⟨0, hn_pos⟩
  rw [hu'_0, add_sub_cancel]
  have hw_lt : ‖uv.snd‖ < R + uv.fst ⟨0, hm_pos⟩ := w.2.1
  have hRw_nonneg : 0 ≤ R + uv.fst ⟨0, hm_pos⟩ := (norm_nonneg _).trans hw_lt.le
  have hsub_nonneg : 0 ≤ (R + uv.fst ⟨0, hm_pos⟩) ^ 2 - ‖uv.snd‖ ^ 2 :=
    sub_nonneg.mpr ((sq_le_sq₀ (norm_nonneg _) hRw_nonneg).mpr hw_lt.le)
  have hA_sq : A ^ 2 + ‖uv.snd‖ ^ 2 = (R + uv.fst ⟨0, hm_pos⟩) ^ 2 := by
    rw [Real.sq_sqrt hsub_nonneg, sub_add_cancel]
  rw [hA_sq, Real.sqrt_sq hRw_nonneg]
  have hcoord0 : uv.fst ⟨0, hm_pos⟩ = w.1 ⟨0, hn_pos⟩ :=
    euclideanSplitEquiv_symm_fst_apply hm w.1 ⟨0, hm_pos⟩
  rw [hcoord0]

end Papers.arxiv_2407_15578.TopologicalMorse
