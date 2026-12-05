module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Paszkiewicz, "The Convex Peano Curve
   Does Exist", arXiv:2407.03016, https://arxiv.org/abs/2407.03016v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Papers.arxiv_2407_03016.StrictConvexity

import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.Convex.Topology

/-!
# Packs, Separated Intermediate Bodies, and Construction of Stations from Nets

Separated intermediate $\beta'$-convex bodies, six-tuple packs
$\mathbf{\Delta} = (r_0, r_1, r_2, s_0, s_1, s_2)$ in $\mathcal{F}_{\beta'}$, negative-boundary
identities, strict exterior convex-hull interiors around $\beta'$-convex boundary points, the pack
closure theorem $s_1 \in \mathcal{F}_{\beta'}$, and the reduction of stations
$\mathcal{S}_n^{t_1}$ to relative nets $\mathcal{N}_n^{(t, t_1)}$ under standard Lean axioms.

## Main declarations

* `mem_rhoConvexFamily_of_subset_of_separated`: separated intermediate body criterion for
  $\mathcal{F}_{\beta'}$ when $s_0 \subseteq s_1 \subseteq s_2$ and $s_1 \setminus s_0$,
  $s_2 \setminus s_1$ are separated.
* `IsPack`, `isClosed_iff_negFrontier_sdiff_eq`, `IsPack.negFrontier_sdiff_subset`,
  `IsPack.convex_and_isClosed`: pack predicate on six-tuples in $\mathcal{F}_{\beta'}$,
  negative-boundary characterization of closedness, monotonicity
  $\partial^-(r_1 \setminus r_0) \subseteq \partial^-(r_2 \setminus r_0)$, and closedness and
  convexity of $s_1$.
* `mem_interior_convexHull_closedBall_sdiff`: strict exterior convex-hull interior property
  $x \in \mathrm{int}(\mathrm{conv}(\overline{B}(x, \varepsilon) \setminus s_0))$ at
  $x \in (\partial s_0) \cap \mathrm{int}(T)$.
* `IsPack.isRhoConvexAt`, `IsPack.mem_rhoConvexFamily`: local $\beta'$-convexity of $s_1$ along
  $(\partial s_1) \cap \mathrm{int}(T)$ and membership $s_1 \in \mathcal{F}_{\beta'}$.
* `isStation_sdiff_of_isRelNet`, `exists_station_of_forall_exists_relNet`: conversion of a relative
  net $s \in \mathcal{N}_n^{(t, t_1)}$ into a station in $\mathcal{S}_n^{t_1}$ and implication
  $(\ast\ast) \Rightarrow (\ast)$.

## Source correspondence

* `mem_rhoConvexFamily_of_subset_of_separated`:  in
  `main.tex` lines 1701–1712 (`arXiv:2407.03016v1`).
* `exists_station_of_forall_exists_relNet`:  in
  `main.tex` lines 1821–1827 and 1937–1939.
* `isStation_sdiff_of_isRelNet`:  in `main.tex`
  lines 1831–1833 and 1932–1934.
* `IsPack`, `IsPack.mem_rhoConvexFamily`: lines 1835–1843 and  in
  `main.tex` lines 1845–1847 and 1927–1928.
* `isClosed_iff_negFrontier_sdiff_eq`, `IsPack.negFrontier_sdiff_subset`,
  `IsPack.convex_and_isClosed`:  A, B, C in
  `main.tex` lines 1857–1886.
* `mem_interior_convexHull_closedBall_sdiff`:  in
  `main.tex` lines 1888–1906.
* `IsPack.isRhoConvexAt`:  in `main.tex`
  lines 1908–1924.

## Formalization Notes

None.
-/

public section

open scoped RealInnerProductSpace

namespace Papers.arxiv_2407_03016

/-! ### 1. Local neighborhood coincidence and segment exit helpers -/

private theorem mem_closure_congr_ball {x : Plane} {δ : ℝ} (hδ : 0 < δ) {u v : Set Plane}
    (heq : Metric.ball x δ ∩ u = Metric.ball x δ ∩ v) : x ∈ closure u ↔ x ∈ closure v := by
  have himp : ∀ {a b : Set Plane},
      Metric.ball x δ ∩ a = Metric.ball x δ ∩ b → x ∈ closure a → x ∈ closure b := by
    intro a b hab hxa
    refine mem_closure_iff.mpr fun W hW hxW ↦ ?_
    obtain ⟨y, ⟨hyW, hyB⟩, hya⟩ := mem_closure_iff.mp hxa (W ∩ Metric.ball x δ)
      (hW.inter Metric.isOpen_ball) ⟨hxW, Metric.mem_ball_self hδ⟩
    have hyb : y ∈ Metric.ball x δ ∩ b := hab ▸ ⟨hyB, hya⟩
    exact ⟨y, hyW, hyb.2⟩
  exact ⟨himp heq, himp heq.symm⟩

private theorem mem_interior_congr_ball {x : Plane} {δ : ℝ} (hδ : 0 < δ) {u v : Set Plane}
    (heq : Metric.ball x δ ∩ u = Metric.ball x δ ∩ v) : x ∈ interior u ↔ x ∈ interior v := by
  have himp : ∀ {a b : Set Plane},
      Metric.ball x δ ∩ a = Metric.ball x δ ∩ b → x ∈ interior a → x ∈ interior b := by
    intro a b hab hxa
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hxa)
    have hsub : Metric.ball x (min δ ε) ⊆ b := fun y hy ↦ by
      have hy_ab : y ∈ Metric.ball x δ ∩ b := by
        rw [← hab]
        exact ⟨Metric.ball_subset_ball (min_le_left δ ε) hy,
          hball (Metric.ball_subset_ball (min_le_right δ ε) hy)⟩
      exact hy_ab.2
    exact interior_maximal hsub Metric.isOpen_ball (Metric.mem_ball_self (lt_min hδ hε))
  exact ⟨himp heq, himp heq.symm⟩

private theorem mem_frontier_congr_ball {x : Plane} {δ : ℝ} (hδ : 0 < δ) {u v : Set Plane}
    (heq : Metric.ball x δ ∩ u = Metric.ball x δ ∩ v) : x ∈ frontier u ↔ x ∈ frontier v := by
  simp only [frontier, Set.mem_sdiff, mem_closure_congr_ball hδ heq,
    mem_interior_congr_ball hδ heq]

private theorem isRhoConvexAt_congr_ball {ρ : ℝ} {x : Plane} {δ : ℝ} (hδ : 0 < δ)
    {u v : Set Plane} (heq : Metric.ball x δ ∩ u = Metric.ball x δ ∩ v)
    (hv : IsRhoConvexAt ρ v x) : IsRhoConvexAt ρ u x := by
  rcases isRhoConvexAt_iff.mp hv with ⟨hx_fr, B, hB, ε, hε, hx_frB, hsub⟩
  refine isRhoConvexAt_iff.mpr ⟨(mem_frontier_congr_ball hδ heq).mpr hx_fr, B, hB,
    min ε (δ / 2), lt_min hε (half_pos hδ), hx_frB, fun y ⟨hy_cb, hyu⟩ ↦ hsub ⟨?_, ?_⟩⟩
  · exact Metric.closedBall_subset_closedBall (min_le_left ε (δ / 2)) hy_cb
  · have hy_ball : y ∈ Metric.ball x δ := by
      rw [Metric.mem_ball]
      exact (Metric.mem_closedBall.mp hy_cb).trans_lt
        ((min_le_right ε (δ / 2)).trans_lt (half_lt_self hδ))
    have hy_bv : y ∈ Metric.ball x δ ∩ v := by rw [← heq]; exact ⟨hy_ball, hyu⟩
    exact hy_bv.2

private theorem exists_ball_inter_eq_of_notMem_closure_sdiff {a b : Set Plane} (hab : a ⊆ b)
    {x : Plane} (hx : x ∉ closure (b \ a)) :
    ∃ δ > 0, Metric.ball x δ ∩ b = Metric.ball x δ ∩ a := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl x hx
  refine ⟨δ, hδ, ?_⟩
  ext y; simp only [Set.mem_inter_iff]
  refine ⟨fun ⟨hyB, hyb⟩ ↦ ⟨hyB, by_contra fun hya ↦ ?_⟩, fun ⟨hyB, hya⟩ ↦ ⟨hyB, hab hya⟩⟩
  exact hball hyB (subset_closure ⟨hyb, hya⟩)

private theorem segment_subset_segment_union_segment {p u q : Plane} (hu : u ∈ segment ℝ p q) :
    segment ℝ p q ⊆ segment ℝ p u ∪ segment ℝ u q := by
  rcases hu with ⟨a₀, t₀, ha₀, ht₀, hat₀, rfl⟩
  rintro w ⟨a, t, ha, ht, hat, rfl⟩
  have ha₀_eq : a₀ = 1 - t₀ := by linarith
  have ha_eq : a = 1 - t := by linarith
  rcases le_or_gt t t₀ with hle | hgt
  · rcases eq_or_lt_of_le ht₀ with rfl | ht₀_pos
    · have ht_zero : t = 0 := le_antisymm hle ht
      subst ht_zero
      refine Or.inl ⟨1, 0, zero_le_one, le_rfl, add_zero 1, ?_⟩
      simp [ha_eq]
    · let s : ℝ := t / t₀
      have hs_nonneg : 0 ≤ s := div_nonneg ht ht₀_pos.le
      have hs_le : s ≤ 1 := (div_le_one ht₀_pos).mpr hle
      refine Or.inl ⟨1 - s, s, sub_nonneg.mpr hs_le, hs_nonneg, sub_add_cancel 1 s, ?_⟩
      have hst₀ : s * t₀ = t := div_mul_cancel₀ t ht₀_pos.ne'
      have hc1 : (1 - s) + s * a₀ = a := by rw [ha₀_eq, ha_eq]; linear_combination -hst₀
      rw [smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul, hc1, hst₀]
  · have ht₀_lt_one : t₀ < 1 := hgt.trans_le (by linarith)
    have hden : 0 < 1 - t₀ := sub_pos.mpr ht₀_lt_one
    let s : ℝ := (t - t₀) / (1 - t₀)
    have hs_nonneg : 0 ≤ s := div_nonneg (sub_nonneg.mpr hgt.le) hden.le
    have hs_le : s ≤ 1 := (div_le_one hden).mpr (by linarith)
    refine Or.inr ⟨1 - s, s, sub_nonneg.mpr hs_le, hs_nonneg, sub_add_cancel 1 s, ?_⟩
    have hc1 : (1 - s) * a₀ = a := by
      rw [ha₀_eq, ha_eq]; dsimp only [s]; field_simp; ring
    have hc2 : (1 - s) * t₀ + s = t := by
      dsimp only [s]; field_simp; ring
    rw [smul_add, smul_smul, smul_smul, add_assoc, ← add_smul, hc1, hc2]

private theorem segment_sdiff_left_eq_image_Ioc {z y : Plane} (hyz : y ≠ z) :
    segment ℝ z y \ {z} = (fun u : ℝ ↦ (1 - u) • z + u • y) '' Set.Ioc 0 1 := by
  ext w; simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_image, Set.mem_Ioc]
  constructor
  · rintro ⟨⟨a, u, ha, hu, hau, rfl⟩, hwz⟩
    have ha_eq : a = 1 - u := by linarith
    have hu_pos : 0 < u := lt_of_le_of_ne hu fun hu0 ↦ by
      subst hu0; simp [ha_eq] at hwz
    exact ⟨u, ⟨hu_pos, by linarith⟩, by rw [ha_eq]⟩
  · rintro ⟨u, ⟨hu_pos, hu_le⟩, rfl⟩
    refine ⟨⟨1 - u, u, sub_nonneg.mpr hu_le, hu_pos.le, sub_add_cancel 1 u, rfl⟩, fun hwz ↦ ?_⟩
    have hdiff : ((1 - u) • z + u • y) - z = u • (y - z) := by
      rw [sub_smul, one_smul, smul_sub]; abel
    have hzero : u • (y - z) = 0 := by rw [← hdiff, hwz, sub_self]
    rcases smul_eq_zero.mp hzero with hu0 | hyz0
    · exact hu_pos.ne' hu0
    · exact hyz (sub_eq_zero.mp hyz0)

private theorem exists_segment_exit_of_isClosed_convex {s₀ : Set Plane} (hs₀_cl : IsClosed s₀)
    (hs₀_cv : Convex ℝ s₀) {x y : Plane} (hx : x ∈ s₀) (hy : y ∉ s₀) :
    ∃ z ∈ s₀, segment ℝ x y ⊆ segment ℝ x z ∪ (segment ℝ z y \ {z}) ∧
      segment ℝ x z ⊆ s₀ ∧ Disjoint (segment ℝ z y \ {z}) s₀ ∧
      IsPreconnected (segment ℝ z y \ {z}) ∧ z ∈ closure (segment ℝ z y \ {z}) ∧
      y ∈ segment ℝ z y \ {z} := by
  let γ : ℝ → Plane := fun t ↦ (1 - t) • x + t • y
  have hγ_cont : Continuous γ :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  let I : Set ℝ := Set.Icc 0 1 ∩ γ ⁻¹' s₀
  have hI_cl : IsClosed I := isClosed_Icc.inter (hs₀_cl.preimage hγ_cont)
  have hI_ne : I.Nonempty := ⟨0, ⟨le_rfl, zero_le_one⟩, by simpa [γ] using hx⟩
  have hI_bdd : BddAbove I := ⟨1, fun _ ht ↦ ht.1.2⟩
  let t₀ : ℝ := sSup I
  have ht₀_mem : t₀ ∈ I := hI_cl.csSup_mem hI_ne hI_bdd
  have ht₀_nonneg : 0 ≤ t₀ := ht₀_mem.1.1
  have ht₀_le_one : t₀ ≤ 1 := ht₀_mem.1.2
  have hz_s₀ : γ t₀ ∈ s₀ := ht₀_mem.2
  have ht₀_lt_one : t₀ < 1 := lt_of_le_of_ne ht₀_le_one fun h1 ↦
    hy (by simpa [γ, h1] using hz_s₀)
  set z : Plane := γ t₀
  have hyz : y ≠ z := fun h ↦ hy (h ▸ hz_s₀)
  have hz_seg : z ∈ segment ℝ x y :=
    ⟨1 - t₀, t₀, sub_nonneg.mpr ht₀_le_one, ht₀_nonneg, sub_add_cancel 1 t₀, rfl⟩
  have himg := segment_sdiff_left_eq_image_Ioc hyz
  refine ⟨z, hz_s₀, ?_, fun w ⟨a, b, ha, hb, hab, hw⟩ ↦ hw ▸ hs₀_cv hx hz_s₀ ha hb hab,
    ?_, ?_, ?_, ⟨⟨0, 1, le_rfl, zero_le_one, zero_add 1, by simp⟩, hyz⟩⟩
  · rintro w hw
    rcases segment_subset_segment_union_segment hz_seg hw with hw_xz | hw_zy
    · exact Or.inl hw_xz
    · by_cases hwz : w = z
      · subst hwz; exact Or.inl (right_mem_segment ℝ x z)
      · exact Or.inr ⟨hw_zy, hwz⟩
  · refine Set.disjoint_left.mpr fun w hw_zy hw_s₀ ↦ ?_
    rw [himg] at hw_zy
    rcases hw_zy with ⟨u, ⟨hu_pos, hu_le⟩, rfl⟩
    let t₁ : ℝ := t₀ + u * (1 - t₀)
    have ht₁_gt : t₀ < t₁ := by
      dsimp only [t₁]; linarith [mul_pos hu_pos (sub_pos.mpr ht₀_lt_one)]
    have ht₁_le : t₁ ≤ 1 := by
      dsimp only [t₁]
      nlinarith [sub_pos.mpr ht₀_lt_one]
    have hγ_eq : γ t₁ = (1 - u) • z + u • y := by
      dsimp only [γ, z]
      rw [smul_add, smul_smul, smul_smul, add_assoc, ← add_smul]
      have hc1 : 1 - t₁ = (1 - u) * (1 - t₀) := by dsimp only [t₁]; ring
      have hc2 : t₁ = (1 - u) * t₀ + u := by dsimp only [t₁]; ring
      rw [hc1, hc2]
    have ht₁_I : t₁ ∈ I := ⟨⟨ht₀_nonneg.trans ht₁_gt.le, ht₁_le⟩,
      by change γ t₁ ∈ s₀; rwa [hγ_eq]⟩
    linarith [le_csSup hI_bdd ht₁_I]
  · rw [himg]
    exact isPreconnected_Ioc.image _
      (((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)).continuousOn
  · refine Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
    have hyz_pos : 0 < ‖y - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyz)
    let u : ℝ := min 1 (ε / (2 * ‖y - z‖))
    have hu_pos : 0 < u := by positivity
    have hu_le : u ≤ 1 := min_le_left 1 _
    refine ⟨(1 - u) • z + u • y, himg ▸ ⟨u, ⟨hu_pos, hu_le⟩, rfl⟩, ?_⟩
    rw [dist_eq_norm]
    have hsub : z - ((1 - u) • z + u • y) = -(u • (y - z)) := by
      rw [sub_smul, one_smul, smul_sub]; abel
    rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg hu_pos.le]
    have hmul : u * ‖y - z‖ ≤ ε / (2 * ‖y - z‖) * ‖y - z‖ :=
      mul_le_mul_of_nonneg_right (min_le_right 1 _) hyz_pos.le
    have hsimp : ε / (2 * ‖y - z‖) * ‖y - z‖ = ε / 2 := by field_simp
    linarith

private theorem preconnected_subset_left_of_areSeparated {S Δ₁ Δ₂ : Set Plane}
    (hS : IsPreconnected S) (hsub : S ⊆ Δ₁ ∪ Δ₂) (hne : (S ∩ Δ₁).Nonempty)
    (hsep : AreSeparated Δ₁ Δ₂) : S ⊆ Δ₁ := by
  obtain ⟨δ, hδ, hle⟩ := areSeparated_iff_exists_pos_le.mp hsep
  let U₁ : Set Plane := ⋃ q ∈ Δ₁, Metric.ball q (δ / 2)
  let U₂ : Set Plane := ⋃ p ∈ Δ₂, Metric.ball p (δ / 2)
  have hU₁ : IsOpen U₁ := isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball
  have hU₂ : IsOpen U₂ := isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball
  have hΔ₁ : Δ₁ ⊆ U₁ := fun q hq ↦ Set.mem_biUnion hq (Metric.mem_ball_self (half_pos hδ))
  have hΔ₂ : Δ₂ ⊆ U₂ := fun p hp ↦ Set.mem_biUnion hp (Metric.mem_ball_self (half_pos hδ))
  intro w hwS
  rcases hsub hwS with hw₁ | hw₂
  · exact hw₁
  · obtain ⟨z, _, hz₁, hz₂⟩ := hS U₁ U₂ hU₁ hU₂
      (hsub.trans (Set.union_subset_union hΔ₁ hΔ₂))
      (hne.mono (Set.inter_subset_inter_right S hΔ₁)) ⟨w, hwS, hΔ₂ hw₂⟩
    obtain ⟨q, hq, hzq⟩ := Set.mem_iUnion₂.mp hz₁
    obtain ⟨p, hp, hzp⟩ := Set.mem_iUnion₂.mp hz₂
    rw [Metric.mem_ball] at hzq hzp
    have hpq : δ ≤ dist p q := dist_eq_norm p q ▸ hle p hp q hq
    have htri : dist p q ≤ dist z p + dist z q := dist_triangle_left p q z
    linarith

/-! ### 2. Separated intermediate body lemma -/

/-- If $s_0 \subseteq s_1 \subseteq s_2$ satisfy $s_0, s_2 \in \mathcal{F}_{\beta'}$ and
$s_1 \setminus s_0$ and $s_2 \setminus s_1$ are separated, then $s_1 \in \mathcal{F}_{\beta'}$. -/
theorem mem_rhoConvexFamily_of_subset_of_separated {T : Set Plane} {β' : ℝ}
    {s₀ s₁ s₂ : Set Plane} (hs₀₁ : s₀ ⊆ s₁) (hs₁₂ : s₁ ⊆ s₂)
    (hs₀ : s₀ ∈ rhoConvexFamily T β') (hs₂ : s₂ ∈ rhoConvexFamily T β')
    (hsep : AreSeparated (s₁ \ s₀) (s₂ \ s₁)) :
    s₁ ∈ rhoConvexFamily T β' := by
  rcases mem_rhoConvexFamily_iff.mp hs₀ with ⟨hs₀_body, _, hs₀_rho⟩
  rcases mem_rhoConvexFamily_iff.mp hs₂ with ⟨hs₂_body, hs₂_sub, hs₂_rho⟩
  have hs₀_cl : IsClosed s₀ := isClosed_of_mem_compactConvexBodies hs₀_body
  have hs₂_cl : IsClosed s₂ := isClosed_of_mem_compactConvexBodies hs₂_body
  have hs₀_cv : Convex ℝ s₀ := convex_of_mem_compactConvexBodies hs₀_body
  have hs₂_cv : Convex ℝ s₂ := convex_of_mem_compactConvexBodies hs₂_body
  have hs₂_bdd : Bornology.IsBounded s₂ := isBounded_of_mem_compactConvexBodies hs₂_body
  set Δ₁ : Set Plane := s₁ \ s₀
  set Δ₂ : Set Plane := s₂ \ s₁
  have hdisj : Disjoint (closure Δ₁) (closure Δ₂) :=
    (areSeparated_iff_disjoint_closure
      (hs₂_bdd.subset (Set.sdiff_subset.trans hs₁₂)) (hs₂_bdd.subset Set.sdiff_subset)).mp hsep
  have hs₁_cl : IsClosed s₁ := by
    rw [← closure_subset_iff_isClosed]
    intro x hx_cl
    by_cases hx₁ : x ∈ closure Δ₁
    · have hx₂ : x ∉ closure Δ₂ := Set.disjoint_left.mp hdisj hx₁
      have hxs₂ : x ∈ s₂ := hs₂_cl.closure_eq ▸ closure_mono hs₁₂ hx_cl
      exact by_contra fun hxs₁ ↦ hx₂ (subset_closure ⟨hxs₂, hxs₁⟩)
    · obtain ⟨δ, hδ, heq⟩ := exists_ball_inter_eq_of_notMem_closure_sdiff hs₀₁ hx₁
      exact hs₀₁ (hs₀_cl.closure_eq ▸ (mem_closure_congr_ball hδ heq).mp hx_cl)
  have hseg_mixed : ∀ {p q : Plane}, p ∈ s₀ → q ∈ Δ₁ → segment ℝ p q ⊆ s₁ := by
    intro p q hp hq
    obtain ⟨z, hz_s₀, hseg_split, hxz_s₀, hzy_disj, hzy_pre, _, hy_zy⟩ :=
      exists_segment_exit_of_isClosed_convex hs₀_cl hs₀_cv hp hq.2
    have hzy_sub : segment ℝ z q \ {z} ⊆ Δ₁ ∪ Δ₂ := by
      intro w hw
      have hws₂ : w ∈ s₂ :=
        convex_iff_segment_subset.mp hs₂_cv (hs₁₂ (hs₀₁ hz_s₀)) (hs₁₂ hq.1) hw.1
      have hws₀ : w ∉ s₀ := Set.disjoint_left.mp hzy_disj hw
      exact (em (w ∈ s₁)).elim (fun hws₁ ↦ Or.inl ⟨hws₁, hws₀⟩) (fun hws₁ ↦ Or.inr ⟨hws₂, hws₁⟩)
    have hzy_Δ₁ : segment ℝ z q \ {z} ⊆ Δ₁ :=
      preconnected_subset_left_of_areSeparated hzy_pre hzy_sub ⟨q, hy_zy, hq⟩ hsep
    exact hseg_split.trans (Set.union_subset (hxz_s₀.trans hs₀₁) (hzy_Δ₁.trans Set.sdiff_subset))
  have hs₁_cv : Convex ℝ s₁ := convex_iff_segment_subset.mpr fun p hp q hq ↦ by
    by_cases hp₀ : p ∈ s₀
    · by_cases hq₀ : q ∈ s₀
      · exact (convex_iff_segment_subset.mp hs₀_cv hp₀ hq₀).trans hs₀₁
      · exact hseg_mixed hp₀ ⟨hq, hq₀⟩
    · by_cases hq₀ : q ∈ s₀
      · rw [segment_symm]; exact hseg_mixed hq₀ ⟨hp, hp₀⟩
      · rcases (segment ℝ p q ∩ s₀).eq_empty_or_nonempty with hemp | ⟨u, hu_seg, hu_s₀⟩
        · have hsub : segment ℝ p q ⊆ Δ₁ ∪ Δ₂ := fun w hw ↦ by
            have hws₂ : w ∈ s₂ := convex_iff_segment_subset.mp hs₂_cv (hs₁₂ hp) (hs₁₂ hq) hw
            have hws₀ : w ∉ s₀ := fun h0 ↦ Set.eq_empty_iff_forall_notMem.mp hemp w ⟨hw, h0⟩
            exact (em (w ∈ s₁)).elim (fun hws₁ ↦ Or.inl ⟨hws₁, hws₀⟩)
              (fun hws₁ ↦ Or.inr ⟨hws₂, hws₁⟩)
          exact (preconnected_subset_left_of_areSeparated (convex_segment p q).isPreconnected
            hsub ⟨p, left_mem_segment ℝ p q, hp, hp₀⟩ hsep).trans Set.sdiff_subset
        · refine (segment_subset_segment_union_segment hu_seg).trans (Set.union_subset ?_ ?_)
          · rw [segment_symm]; exact hseg_mixed hu_s₀ ⟨hp, hp₀⟩
          · exact hseg_mixed hu_s₀ ⟨hq, hq₀⟩
  refine mem_rhoConvexFamily_iff.mpr ⟨mem_compactConvexBodies_iff.mpr
    ⟨(isCompact_of_mem_compactConvexBodies hs₂_body).of_isClosed_subset hs₁_cl hs₁₂, hs₁_cv,
      (interior_nonempty_of_mem_compactConvexBodies hs₀_body).mono (interior_mono hs₀₁)⟩,
    hs₁₂.trans hs₂_sub, ?_⟩
  rintro x ⟨hx_fr, hx_intT⟩
  by_cases hx₁ : x ∈ closure Δ₁
  · have hx₂ : x ∉ closure Δ₂ := Set.disjoint_left.mp hdisj hx₁
    obtain ⟨δ, hδ, heq⟩ := exists_ball_inter_eq_of_notMem_closure_sdiff hs₁₂ hx₂
    exact isRhoConvexAt_congr_ball hδ heq.symm
      (hs₂_rho x ⟨(mem_frontier_congr_ball hδ heq.symm).mp hx_fr, hx_intT⟩)
  · obtain ⟨δ, hδ, heq⟩ := exists_ball_inter_eq_of_notMem_closure_sdiff hs₀₁ hx₁
    exact isRhoConvexAt_congr_ball hδ heq
      (hs₀_rho x ⟨(mem_frontier_congr_ball hδ heq).mp hx_fr, hx_intT⟩)

/-! ### 3. Six-tuple packs (`IsPack`), negative boundaries, and convexity of $s_1$ -/

/-- A six-tuple $(r_0, r_1, r_2, s_0, s_1, s_2)$ of planar sets is a pack in $\mathcal{F}_{\beta'}$
when $r_0, r_1, r_2, s_0, s_2 \in \mathcal{F}_{\beta'}$, $r_0 \subseteq r_1 \subseteq r_2$,
$s_0 \subseteq s_1 \subseteq s_2$, $r_1 \setminus r_0 = s_1 \setminus s_0$, and
$r_2 \setminus r_0 = s_2 \setminus s_0$. -/
def IsPack (T : Set Plane) (β' : ℝ) (r₀ r₁ r₂ s₀ s₁ s₂ : Set Plane) : Prop :=
  r₀ ∈ rhoConvexFamily T β' ∧ r₁ ∈ rhoConvexFamily T β' ∧ r₂ ∈ rhoConvexFamily T β' ∧
    s₀ ∈ rhoConvexFamily T β' ∧ s₂ ∈ rhoConvexFamily T β' ∧
    r₀ ⊆ r₁ ∧ r₁ ⊆ r₂ ∧ s₀ ⊆ s₁ ∧ s₁ ⊆ s₂ ∧ r₁ \ r₀ = s₁ \ s₀ ∧ r₂ \ r₀ = s₂ \ s₀

theorem isPack_def (T : Set Plane) (β' : ℝ) (r₀ r₁ r₂ s₀ s₁ s₂ : Set Plane) :
    IsPack T β' r₀ r₁ r₂ s₀ s₁ s₂ =
      (r₀ ∈ rhoConvexFamily T β' ∧ r₁ ∈ rhoConvexFamily T β' ∧ r₂ ∈ rhoConvexFamily T β' ∧
        s₀ ∈ rhoConvexFamily T β' ∧ s₂ ∈ rhoConvexFamily T β' ∧
        r₀ ⊆ r₁ ∧ r₁ ⊆ r₂ ∧ s₀ ⊆ s₁ ∧ s₁ ⊆ s₂ ∧ r₁ \ r₀ = s₁ \ s₀ ∧ r₂ \ r₀ = s₂ \ s₀) := by rfl

@[simp, grind =] theorem isPack_iff {T : Set Plane} {β' : ℝ} {r₀ r₁ r₂ s₀ s₁ s₂ : Set Plane} :
    IsPack T β' r₀ r₁ r₂ s₀ s₁ s₂ ↔
      r₀ ∈ rhoConvexFamily T β' ∧ r₁ ∈ rhoConvexFamily T β' ∧ r₂ ∈ rhoConvexFamily T β' ∧
        s₀ ∈ rhoConvexFamily T β' ∧ s₂ ∈ rhoConvexFamily T β' ∧
        r₀ ⊆ r₁ ∧ r₁ ⊆ r₂ ∧ s₀ ⊆ s₁ ∧ s₁ ⊆ s₂ ∧ r₁ \ r₀ = s₁ \ s₀ ∧ r₂ \ r₀ = s₂ \ s₀ := by rfl

private theorem negFrontier_sdiff_eq_union {p q : Set Plane} (hpq : p ⊆ q) (hp : IsClosed p) :
    negFrontier (q \ p) = (p ∩ closure (q \ p)) ∪ negFrontier q := by
  rw [negFrontier_eq_closure_sdiff, negFrontier_eq_closure_sdiff]
  ext x; simp only [Set.mem_sdiff, Set.mem_union, Set.mem_inter_iff]
  constructor
  · rintro ⟨hx_cl, hnot⟩
    by_cases hxp : x ∈ p
    · exact Or.inl ⟨hxp, hx_cl⟩
    · exact Or.inr ⟨closure_mono Set.sdiff_subset hx_cl, fun hxq ↦ hnot ⟨hxq, hxp⟩⟩
  · rintro (⟨hxp, hx_cl⟩ | ⟨hx_clq, hxq⟩)
    · exact ⟨hx_cl, fun h ↦ h.2 hxp⟩
    · have hxp : x ∉ p := fun h ↦ hxq (hpq h)
      have hqu : q = p ∪ (q \ p) := (Set.union_sdiff_cancel hpq).symm
      rw [hqu, closure_union, hp.closure_eq] at hx_clq
      exact ⟨hx_clq.resolve_left hxp, fun h ↦ hxq h.1⟩

/-- For $p \subseteq q$ in $\mathbb{R}^2$ with $p$ closed, $q$ is closed if and only if
$\partial^-(q \setminus p) = p \cap \overline{q \setminus p}$. -/
theorem isClosed_iff_negFrontier_sdiff_eq {p q : Set Plane} (hpq : p ⊆ q) (hp : IsClosed p) :
    IsClosed q ↔ negFrontier (q \ p) = p ∩ closure (q \ p) := by
  rw [negFrontier_sdiff_eq_union hpq hp, ← negFrontier_eq_empty_iff_isClosed]
  constructor
  · intro h; rw [h, Set.union_empty]
  · intro h
    refine Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
    have hmem : x ∈ p ∩ closure (q \ p) := h ▸ Or.inr hx
    exact (mem_negFrontier_iff.mp hx).2 (hpq hmem.1)

/-- In any pack, $\partial^-(r_1 \setminus r_0) \subseteq \partial^-(r_2 \setminus r_0)$. -/
theorem IsPack.negFrontier_sdiff_subset {T : Set Plane} {β' : ℝ}
    {r₀ r₁ r₂ s₀ s₁ s₂ : Set Plane} (h : IsPack T β' r₀ r₁ r₂ s₀ s₁ s₂) :
    negFrontier (r₁ \ r₀) ⊆ negFrontier (r₂ \ r₀) := by
  rcases isPack_iff.mp h with ⟨hr₀, hr₁, hr₂, _, _, hr₀₁, hr₁₂, _, _, _, _⟩
  have hr₀_cl := isClosed_of_mem_compactConvexBodies (mem_rhoConvexFamily_iff.mp hr₀).1
  have hr₁_cl := isClosed_of_mem_compactConvexBodies (mem_rhoConvexFamily_iff.mp hr₁).1
  have hr₂_cl := isClosed_of_mem_compactConvexBodies (mem_rhoConvexFamily_iff.mp hr₂).1
  rw [(isClosed_iff_negFrontier_sdiff_eq hr₀₁ hr₀_cl).mp hr₁_cl,
    (isClosed_iff_negFrontier_sdiff_eq (hr₀₁.trans hr₁₂) hr₀_cl).mp hr₂_cl]
  exact Set.inter_subset_inter_right r₀ (closure_mono (Set.sdiff_subset_sdiff hr₁₂ Set.Subset.rfl))

/-- For any pack $(r_0, r_1, r_2, s_0, s_1, s_2)$, the set $s_1$ is convex and closed. -/
theorem IsPack.convex_and_isClosed {T : Set Plane} {β' : ℝ}
    {r₀ r₁ r₂ s₀ s₁ s₂ : Set Plane} (h : IsPack T β' r₀ r₁ r₂ s₀ s₁ s₂) :
    Convex ℝ s₁ ∧ IsClosed s₁ := by
  have hneg_sub := h.negFrontier_sdiff_subset
  rcases isPack_iff.mp h with ⟨hr₀, hr₁, hr₂, hs₀, hs₂, hr₀₁, hr₁₂, hs₀₁, hs₁₂, hΔ₁, hΔ₂⟩
  have hr₀_cl := isClosed_of_mem_compactConvexBodies (mem_rhoConvexFamily_iff.mp hr₀).1
  have hr₂_cl := isClosed_of_mem_compactConvexBodies (mem_rhoConvexFamily_iff.mp hr₂).1
  have hs₀_cl := isClosed_of_mem_compactConvexBodies (mem_rhoConvexFamily_iff.mp hs₀).1
  have hs₂_cl := isClosed_of_mem_compactConvexBodies (mem_rhoConvexFamily_iff.mp hs₂).1
  have hr₁_cv := convex_of_mem_compactConvexBodies (mem_rhoConvexFamily_iff.mp hr₁).1
  have hs₀_cv := convex_of_mem_compactConvexBodies (mem_rhoConvexFamily_iff.mp hs₀).1
  have hs₂_cv := convex_of_mem_compactConvexBodies (mem_rhoConvexFamily_iff.mp hs₂).1
  have hs₁_cl : IsClosed s₁ := by
    rw [isClosed_iff_negFrontier_sdiff_eq hs₀₁ hs₀_cl]
    have hs₂_eq := (isClosed_iff_negFrontier_sdiff_eq (hs₀₁.trans hs₁₂) hs₀_cl).mp hs₂_cl
    have hsub : negFrontier (s₁ \ s₀) ⊆ s₀ := by
      rw [← hΔ₁]; exact hneg_sub.trans (hΔ₂ ▸ hs₂_eq ▸ Set.inter_subset_left)
    refine Set.Subset.antisymm ?_ ?_
    · intro x hx
      have hx_cl : x ∈ closure (s₁ \ s₀) \ (s₁ \ s₀) := by
        rwa [← negFrontier_eq_closure_sdiff]
      exact ⟨hsub hx, hx_cl.1⟩
    · rintro x ⟨hxs₀, hx_cl⟩
      rw [negFrontier_eq_closure_sdiff]; exact ⟨hx_cl, fun hd ↦ hd.2 hxs₀⟩
  have hseg_mixed : ∀ {x y : Plane}, x ∈ s₀ → y ∈ s₁ \ s₀ → segment ℝ x y ⊆ s₁ := by
    intro x y hx hy
    obtain ⟨z, hz_s₀, hseg_split, hxz_s₀, hzy_disj, _, hz_cl, _⟩ :=
      exists_segment_exit_of_isClosed_convex hs₀_cl hs₀_cv hx hy.2
    have hzy_s₂ : segment ℝ z y \ {z} ⊆ s₂ \ s₀ := fun w hw ↦
      ⟨convex_iff_segment_subset.mp hs₂_cv (hs₁₂ (hs₀₁ hz_s₀)) (hs₁₂ hy.1) hw.1,
        Set.disjoint_left.mp hzy_disj hw⟩
    have hz_neg : z ∈ negFrontier (r₂ \ r₀) := by
      rw [negFrontier_eq_closure_sdiff, hΔ₂]
      exact ⟨closure_mono hzy_s₂ hz_cl, fun hd ↦ hd.2 hz_s₀⟩
    have hz_r₀ : z ∈ r₀ := by
      rw [(isClosed_iff_negFrontier_sdiff_eq (hr₀₁.trans hr₁₂) hr₀_cl).mp hr₂_cl] at hz_neg
      exact hz_neg.1
    have hy_r₁₀ : y ∈ r₁ \ r₀ := by rw [hΔ₁]; exact hy
    have hzy_s₁ : segment ℝ z y \ {z} ⊆ s₁ := fun w hw ↦ by
      have hw_r₁ : w ∈ r₁ := convex_iff_segment_subset.mp hr₁_cv (hr₀₁ hz_r₀) hy_r₁₀.1 hw.1
      have hw_r₂₀ : w ∈ r₂ \ r₀ := by rw [hΔ₂]; exact hzy_s₂ hw
      have hw_s₁₀ : w ∈ s₁ \ s₀ := by rw [← hΔ₁]; exact ⟨hw_r₁, hw_r₂₀.2⟩
      exact hw_s₁₀.1
    exact hseg_split.trans (Set.union_subset (hxz_s₀.trans hs₀₁) hzy_s₁)
  refine ⟨convex_iff_segment_subset.mpr fun x hx y hy ↦ ?_, hs₁_cl⟩
  by_cases hx₀ : x ∈ s₀
  · by_cases hy₀ : y ∈ s₀
    · exact (convex_iff_segment_subset.mp hs₀_cv hx₀ hy₀).trans hs₀₁
    · exact hseg_mixed hx₀ ⟨hy, hy₀⟩
  · by_cases hy₀ : y ∈ s₀
    · rw [segment_symm]; exact hseg_mixed hy₀ ⟨hx, hx₀⟩
    · intro w hw
      have hxr₁₀ : x ∈ r₁ \ r₀ := by rw [hΔ₁]; exact ⟨hx, hx₀⟩
      have hyr₁₀ : y ∈ r₁ \ r₀ := by rw [hΔ₁]; exact ⟨hy, hy₀⟩
      have hwr₁ : w ∈ r₁ := convex_iff_segment_subset.mp hr₁_cv hxr₁₀.1 hyr₁₀.1 hw
      have hws₂ : w ∈ s₂ := convex_iff_segment_subset.mp hs₂_cv (hs₁₂ hx) (hs₁₂ hy) hw
      by_cases hws₀ : w ∈ s₀
      · exact hs₀₁ hws₀
      · have hwr₂₀ : w ∈ r₂ \ r₀ := by rw [hΔ₂]; exact ⟨hws₂, hws₀⟩
        have hws₁₀ : w ∈ s₁ \ s₀ := by rw [← hΔ₁]; exact ⟨hwr₁, hwr₂₀.2⟩
        exact hws₁₀.1

/-! ### 4. Strict exterior convex-hull interior lemma -/

private theorem mem_interior_convexHull_closedBall_sdiff_closedBall {β' ε₁ : ℝ} (hβ' : 0 < β')
    (hε₁ : 0 < ε₁) {c x : Plane} (hxc : ‖x - c‖ = β') :
    x ∈ interior (convexHull ℝ (Metric.closedBall x ε₁ \ Metric.closedBall c β')) := by
  let u : Plane := (β')⁻¹ • (x - c)
  have hxc_eq : x - c = β' • u := by
    dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hβ'.ne', one_smul]
  have hu_norm : ‖u‖ = 1 := by
    dsimp only [u]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hβ'.le), hxc, inv_mul_cancel₀ hβ'.ne']
  have hu_coord_sq : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    have hsq : ‖u‖ ^ 2 = 1 := by rw [hu_norm, one_pow]
    rwa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at hsq
  let v : Plane := pt (-u 1) (u 0)
  have hv_norm : ‖v‖ = 1 := (sq_eq_sq₀ (norm_nonneg v) zero_le_one).mp <| by
    dsimp only [v]; rw [norm_sq_pt]; linear_combination hu_coord_sq
  have huv_orth : ⟪u, v⟫ = 0 := by
    conv_lhs => rw [← pt_eta u]
    dsimp only [v]; rw [inner_pt]; ring
  have hbasis : ∀ w : Plane, w = ⟪w, u⟫ • u + ⟪w, v⟫ • v := fun w ↦ by
    have hwu : ⟪w, u⟫ = w 0 * u 0 + w 1 * u 1 := by
      conv_lhs => rw [← pt_eta w, ← pt_eta u]
      rw [inner_pt]
    have hwv : ⟪w, v⟫ = w 0 * (-u 1) + w 1 * u 0 := by
      conv_lhs => rw [← pt_eta w]
      dsimp only [v]; rw [inner_pt]
    ext i; fin_cases i
    · change w 0 = (⟪w, u⟫ • u + ⟪w, v⟫ • v) 0
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hwu, hwv, v, pt_zero]
      linear_combination -w 0 * hu_coord_sq
    · change w 1 = (⟪w, u⟫ • u + ⟪w, v⟫ • v) 1
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hwu, hwv, v, pt_one]
      linear_combination -w 1 * hu_coord_sq
  let η : ℝ := ε₁ / 2
  have hη : 0 < η := half_pos hε₁
  let δ : ℝ := min (ε₁ / 2) (η ^ 2 / (4 * β'))
  have hδ : 0 < δ := by positivity
  have hδ_le_η : δ ≤ η := min_le_left (ε₁ / 2) _
  have hδ_quad : 4 * β' * δ ≤ η ^ 2 := by
    have hle := mul_le_mul_of_nonneg_left (min_le_right (ε₁ / 2) (η ^ 2 / (4 * β')))
      (show 0 ≤ 4 * β' by positivity)
    have hsimp : 4 * β' * (η ^ 2 / (4 * β')) = η ^ 2 := by field_simp
    linarith
  let p₀ : Plane := x + δ • u
  have hp₀_mem : p₀ ∈ Metric.closedBall x ε₁ \ Metric.closedBall c β' := by
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul δ u,
        Real.norm_of_nonneg hδ.le, hu_norm, mul_one]
      exact hδ_le_η.trans (half_le_self hε₁.le)
    · rw [Metric.mem_closedBall, dist_eq_norm]
      have hsub : p₀ - c = (β' + δ) • u := by dsimp only [p₀]; rw [add_smul, ← hxc_eq]; abel
      rw [hsub, norm_smul (β' + δ) u, Real.norm_of_nonneg (by positivity), hu_norm, mul_one]
      linarith
  have hp_side : ∀ s : ℝ, s ^ 2 = η ^ 2 →
      x - δ • u + s • v ∈ Metric.closedBall x ε₁ \ Metric.closedBall c β' := by
    intro s hs_sq
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_eq_norm]
      have hsub : (x - δ • u + s • v) - x = (-δ) • u + s • v := by rw [neg_smul]; abel
      have horth : ⟪(-δ) • u, s • v⟫ = 0 := by
        rw [real_inner_smul_left, real_inner_smul_right, huv_orth, mul_zero, mul_zero]
      have hδ_sq : δ ^ 2 ≤ η ^ 2 := (sq_le_sq₀ hδ.le hη.le).mpr hδ_le_η
      have hη_sq : 2 * η ^ 2 ≤ ε₁ ^ 2 := by dsimp only [η]; nlinarith [sq_nonneg ε₁]
      have hsq : ‖(x - δ • u + s • v) - x‖ ^ 2 ≤ ε₁ ^ 2 := by
        rw [hsub, norm_add_sq_real, horth, norm_smul (-δ) u, norm_smul s v, Real.norm_eq_abs,
          Real.norm_eq_abs, hu_norm, hv_norm, mul_one, mul_one, sq_abs, neg_sq, sq_abs, hs_sq]
        linarith
      exact (sq_le_sq₀ (norm_nonneg _) hε₁.le).mp hsq
    · rw [Metric.mem_closedBall, dist_eq_norm]; push Not
      have hsub : (x - δ • u + s • v) - c = (β' - δ) • u + s • v := by
        rw [sub_smul, ← hxc_eq]; abel
      have horth : ⟪(β' - δ) • u, s • v⟫ = 0 := by
        rw [real_inner_smul_left, real_inner_smul_right, huv_orth, mul_zero, mul_zero]
      have hsq : β' ^ 2 < ‖(x - δ • u + s • v) - c‖ ^ 2 := by
        rw [hsub, norm_add_sq_real, horth, norm_smul (β' - δ) u, norm_smul s v,
          Real.norm_eq_abs, Real.norm_eq_abs, hu_norm, hv_norm, mul_one, mul_one, sq_abs,
          sq_abs, hs_sq]
        nlinarith [sq_pos_of_pos hη, sq_nonneg δ]
      exact (sq_lt_sq₀ hβ'.le (norm_nonneg _)).mp hsq
  let pPos : Plane := x - δ • u + η • v
  let pNeg : Plane := x - δ • u - η • v
  have hpPos_mem : pPos ∈ Metric.closedBall x ε₁ \ Metric.closedBall c β' := hp_side η rfl
  have hpNeg_mem : pNeg ∈ Metric.closedBall x ε₁ \ Metric.closedBall c β' := by
    have heq : pNeg = x - δ • u + (-η) • v := by dsimp only [pNeg]; rw [neg_smul]; abel
    exact heq ▸ hp_side (-η) (neg_sq η)
  let r : ℝ := min (δ / 3) (η / 3)
  have hr : 0 < r := by positivity
  have hball_sub : Metric.ball x r ⊆
      convexHull ℝ (Metric.closedBall x ε₁ \ Metric.closedBall c β') := fun q hq ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hq
    let α : ℝ := ⟪q - x, u⟫
    let τ : ℝ := ⟪q - x, v⟫
    have hα_abs : |α| < δ / 3 := by
      refine (abs_real_inner_le_norm (q - x) u).trans_lt ?_
      rw [hu_norm, mul_one]
      exact hq.trans_le (min_le_left (δ / 3) (η / 3))
    have hτ_abs : |τ| < η / 3 := by
      refine (abs_real_inner_le_norm (q - x) v).trans_lt ?_
      rw [hv_norm, mul_one]
      exact hq.trans_le (min_le_right (δ / 3) (η / 3))
    have hα_div : -(1 / 3) < α / δ ∧ α / δ < 1 / 3 := by
      rcases abs_lt.mp hα_abs with ⟨hlo, hhi⟩
      exact ⟨(lt_div_iff₀ hδ).mpr (by linarith), (div_lt_iff₀ hδ).mpr (by linarith)⟩
    have hτ_div : -(1 / 6) < τ / (2 * η) ∧ τ / (2 * η) < 1 / 6 := by
      rcases abs_lt.mp hτ_abs with ⟨hlo, hhi⟩
      have h2η : 0 < 2 * η := by positivity
      exact ⟨(lt_div_iff₀ h2η).mpr (by linarith), (div_lt_iff₀ h2η).mpr (by linarith)⟩
    let w₀ : ℝ := (1 + α / δ) / 2
    let wPos : ℝ := (1 - α / δ) / 4 + τ / (2 * η)
    let wNeg : ℝ := (1 - α / δ) / 4 - τ / (2 * η)
    have hw₀ : 0 ≤ w₀ := by dsimp only [w₀]; linarith [hα_div.1]
    have hwPos : 0 ≤ wPos := by dsimp only [wPos]; linarith [hα_div.2, hτ_div.1]
    have hwNeg : 0 ≤ wNeg := by dsimp only [wNeg]; linarith [hα_div.2, hτ_div.2]
    have hμ_pos : 0 < wPos + wNeg := by dsimp only [wPos, wNeg]; linarith [hα_div.2]
    have hsum : w₀ + (wPos + wNeg) = 1 := by dsimp only [w₀, wPos, wNeg]; ring
    have hq_comb :
        w₀ • p₀ + (wPos + wNeg) •
          ((wPos / (wPos + wNeg)) • pPos + (wNeg / (wPos + wNeg)) • pNeg) = q := by
      have hμ_comb : (wPos + wNeg) •
          ((wPos / (wPos + wNeg)) • pPos + (wNeg / (wPos + wNeg)) • pNeg) =
            wPos • pPos + wNeg • pNeg := by
        ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        have := hμ_pos.ne'; field_simp
      have hlin : w₀ • p₀ + (wPos • pPos + wNeg • pNeg) =
          (w₀ + (wPos + wNeg)) • x + ((w₀ - wPos - wNeg) * δ) • u +
            ((wPos - wNeg) * η) • v := by
        ext i
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, p₀, pPos, pNeg]
        ring
      have hc_u : (w₀ - wPos - wNeg) * δ = α := by dsimp only [w₀, wPos, wNeg]; field_simp; ring
      have hc_v : (wPos - wNeg) * η = τ := by dsimp only [wPos, wNeg]; field_simp; ring
      rw [hμ_comb, hlin, hsum, one_smul, hc_u, hc_v, add_assoc]
      have hqx := hbasis (q - x)
      dsimp only [α, τ]; rw [← hqx]; abel
    rw [mem_convexHull_iff]
    intro C hC_sub hC_cv
    rw [← hq_comb]
    exact hC_cv (hC_sub hp₀_mem)
      (hC_cv (hC_sub hpPos_mem) (hC_sub hpNeg_mem) (div_nonneg hwPos hμ_pos.le)
        (div_nonneg hwNeg hμ_pos.le) (by field_simp))
      hw₀ hμ_pos.le hsum
  exact interior_maximal hball_sub Metric.isOpen_ball (Metric.mem_ball_self hr)

/-- For $\beta' > 0$, $s_0 \in \mathcal{F}_{\beta'}$, $x \in (\partial s_0) \cap \mathrm{int}(T)$,
and $\varepsilon > 0$, $x \in \mathrm{int}(\mathrm{conv}(\overline{B}(x, \varepsilon) \setminus
s_0))$. -/
theorem mem_interior_convexHull_closedBall_sdiff {T : Set Plane} {β' : ℝ} (hβ' : 0 < β')
    {s₀ : Set Plane} (hs₀ : s₀ ∈ rhoConvexFamily T β') {x : Plane}
    (hx : x ∈ frontier s₀ ∩ interior T) {ε : ℝ} (hε : 0 < ε) :
    x ∈ interior (convexHull ℝ (Metric.closedBall x ε \ s₀)) := by
  rcases isRhoConvexAt_iff.mp ((mem_rhoConvexFamily_iff.mp hs₀).2.2 x hx) with
    ⟨_, B, hB_mem, ε₀, hε₀, hx_frB, hsub₀⟩
  rcases mem_discsOfRadius_iff.mp hB_mem with ⟨c, rfl⟩
  rw [frontier_closedBall_eq_sphere c hβ', Metric.mem_sphere, dist_eq_norm] at hx_frB
  let ε₁ : ℝ := min ε₀ ε
  have hdiff_sub : Metric.closedBall x ε₁ \ Metric.closedBall c β' ⊆
      Metric.closedBall x ε \ s₀ := fun p ⟨hp_cb, hp_notB⟩ ↦
    ⟨Metric.closedBall_subset_closedBall (min_le_right ε₀ ε) hp_cb, fun hps₀ ↦
      hp_notB (hsub₀ ⟨Metric.closedBall_subset_closedBall (min_le_left ε₀ ε) hp_cb, hps₀⟩)⟩
  exact interior_mono (convexHull_mono hdiff_sub)
    (mem_interior_convexHull_closedBall_sdiff_closedBall hβ' (lt_min hε₀ hε) hx_frB)

/-! ### 5. Local $\beta'$-convexity of $s_1$ and the pack theorem -/

/-- For $\beta' > 0$, any pack $(r_0, r_1, r_2, s_0, s_1, s_2)$ in $\mathcal{F}_{\beta'}$, and any
$x \in (\partial s_1) \cap \mathrm{int}(T)$, the set $s_1$ is $\beta'$-convex at $x$. -/
theorem IsPack.isRhoConvexAt {T : Set Plane} {β' : ℝ} (hβ' : 0 < β')
    {r₀ r₁ r₂ s₀ s₁ s₂ : Set Plane} (h : IsPack T β' r₀ r₁ r₂ s₀ s₁ s₂) {x : Plane}
    (hx : x ∈ frontier s₁ ∩ interior T) :
    IsRhoConvexAt β' s₁ x := by
  have hneg_sub := h.negFrontier_sdiff_subset
  rcases isPack_iff.mp h with ⟨hr₀, hr₁, hr₂, hs₀, hs₂, hr₀₁, hr₁₂, hs₀₁, hs₁₂, hΔ₁, hΔ₂⟩
  rcases mem_rhoConvexFamily_iff.mp hr₀ with ⟨hr₀_body, _, _⟩
  rcases mem_rhoConvexFamily_iff.mp hr₁ with ⟨_, _, hr₁_rho⟩
  rcases mem_rhoConvexFamily_iff.mp hr₂ with ⟨hr₂_body, _, _⟩
  rcases mem_rhoConvexFamily_iff.mp hs₀ with ⟨hs₀_body, _, hs₀_rho⟩
  rcases mem_rhoConvexFamily_iff.mp hs₂ with ⟨hs₂_body, _, hs₂_rho⟩
  rcases hx with ⟨hx_fr, hx_intT⟩
  by_cases hx_cl : x ∈ closure (r₁ \ r₀)
  · have hx_not_int : x ∉ interior (r₁ \ r₀) := fun hint ↦
      hx_fr.2 (interior_mono (hΔ₁ ▸ Set.sdiff_subset) hint)
    have hx_frΔ₁ : x ∈ frontier (r₁ \ r₀) := ⟨hx_cl, hx_not_int⟩
    rw [frontier_eq_posFrontier_union_negFrontier] at hx_frΔ₁
    rcases hx_frΔ₁ with hx_pos | hx_neg
    · have hx_Δ₁ : x ∈ r₁ \ r₀ := (mem_posFrontier_iff.mp hx_pos).2
      have hx_s₁s₀ : x ∈ s₁ \ s₀ := by rw [← hΔ₁]; exact hx_Δ₁
      have hopen : IsOpen (r₀ ∪ s₀)ᶜ :=
        ((isClosed_of_mem_compactConvexBodies hr₀_body).union
          (isClosed_of_mem_compactConvexBodies hs₀_body)).isOpen_compl
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen x
        (by simp [hx_Δ₁.2, hx_s₁s₀.2])
      have heq : Metric.ball x δ ∩ s₁ = Metric.ball x δ ∩ r₁ := by
        ext y; simp only [Set.mem_inter_iff]
        refine ⟨fun ⟨hyB, hys₁⟩ ↦ ⟨hyB, ?_⟩, fun ⟨hyB, hyr₁⟩ ↦ ⟨hyB, ?_⟩⟩
        · have hnot : y ∉ r₀ ∧ y ∉ s₀ := by simpa using hball hyB
          have hyr₁₀ : y ∈ r₁ \ r₀ := by rw [hΔ₁]; exact ⟨hys₁, hnot.2⟩
          exact hyr₁₀.1
        · have hnot : y ∉ r₀ ∧ y ∉ s₀ := by simpa using hball hyB
          have hys₁₀ : y ∈ s₁ \ s₀ := by rw [← hΔ₁]; exact ⟨hyr₁, hnot.1⟩
          exact hys₁₀.1
      exact isRhoConvexAt_congr_ball hδ heq
        (hr₁_rho x ⟨(mem_frontier_congr_ball hδ heq).mp hx_fr, hx_intT⟩)
    · have hx_neg₂ : x ∈ negFrontier (r₂ \ r₀) := hneg_sub hx_neg
      have hs₀_cl := isClosed_of_mem_compactConvexBodies hs₀_body
      have hs₂_cl := isClosed_of_mem_compactConvexBodies hs₂_body
      have hx_s₀cl : x ∈ s₀ ∧ x ∈ closure (s₂ \ s₀) := by
        have h_eq := (isClosed_iff_negFrontier_sdiff_eq (hs₀₁.trans hs₁₂) hs₀_cl).mp hs₂_cl
        rw [hΔ₂, h_eq] at hx_neg₂
        exact hx_neg₂
      by_cases hx_int_s₂ : x ∈ interior s₂
      · obtain ⟨ε₀, hε₀, hball_s₂⟩ :=
          Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx_int_s₂)
        have hx_frs₀ : x ∈ frontier s₀ := ⟨subset_closure hx_s₀cl.1, fun hint₀ ↦ by
          obtain ⟨y, hy_int₀, hy_diff⟩ :=
            mem_closure_iff.mp hx_s₀cl.2 (interior s₀) isOpen_interior hint₀
          exact hy_diff.2 (interior_subset hy_int₀)⟩
        have hx_conv := mem_interior_convexHull_closedBall_sdiff hβ' hs₀ ⟨hx_frs₀, hx_intT⟩
          (half_pos hε₀)
        have hcb_sub_Δ₂ : Metric.closedBall x (ε₀ / 2) \ s₀ ⊆ r₂ \ r₀ := by
          rw [hΔ₂]; refine Set.sdiff_subset_sdiff ?_ Set.Subset.rfl
          exact fun y hy ↦ hball_s₂ (Metric.mem_ball.mpr
            ((Metric.mem_closedBall.mp hy).trans_lt (half_lt_self hε₀)))
        have hx_int_conv : x ∈ interior (convexHull ℝ (r₂ \ r₀)) :=
          interior_mono (convexHull_mono hcb_sub_Δ₂) hx_conv
        obtain ⟨δ, hδ, hball_conv⟩ :=
          Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx_int_conv)
        have hconv_r₂ : convexHull ℝ (r₂ \ r₀) ⊆ r₂ :=
          convexHull_min Set.sdiff_subset (convex_of_mem_compactConvexBodies hr₂_body)
        have hconv_s₂ : convexHull ℝ (r₂ \ r₀) ⊆ s₂ :=
          convexHull_min (hΔ₂ ▸ Set.sdiff_subset) (convex_of_mem_compactConvexBodies hs₂_body)
        have heq : Metric.ball x δ ∩ s₁ = Metric.ball x δ ∩ r₁ := by
          ext y; simp only [Set.mem_inter_iff]
          refine ⟨fun ⟨hyB, hys₁⟩ ↦ ⟨hyB, ?_⟩, fun ⟨hyB, hyr₁⟩ ↦ ⟨hyB, ?_⟩⟩
          · by_cases hys₀ : y ∈ s₀
            · have hyr₂ : y ∈ r₂ := hconv_r₂ (hball_conv hyB)
              have hyr₀ : y ∈ r₀ := by_contra fun hyr₀ ↦ by
                have hys₂₀ : y ∈ s₂ \ s₀ := by rw [← hΔ₂]; exact ⟨hyr₂, hyr₀⟩
                exact hys₂₀.2 hys₀
              exact hr₀₁ hyr₀
            · have hyr₁₀ : y ∈ r₁ \ r₀ := by rw [hΔ₁]; exact ⟨hys₁, hys₀⟩
              exact hyr₁₀.1
          · by_cases hyr₀ : y ∈ r₀
            · have hys₂ : y ∈ s₂ := hconv_s₂ (hball_conv hyB)
              have hys₀ : y ∈ s₀ := by_contra fun hys₀ ↦ by
                have hyr₂₀ : y ∈ r₂ \ r₀ := by rw [hΔ₂]; exact ⟨hys₂, hys₀⟩
                exact hyr₂₀.2 hyr₀
              exact hs₀₁ hys₀
            · have hys₁₀ : y ∈ s₁ \ s₀ := by rw [← hΔ₁]; exact ⟨hyr₁, hyr₀⟩
              exact hys₁₀.1
        exact isRhoConvexAt_congr_ball hδ heq
          (hr₁_rho x ⟨(mem_frontier_congr_ball hδ heq).mp hx_fr, hx_intT⟩)
      · have hx_frs₂ : x ∈ frontier s₂ := ⟨subset_closure (hs₀₁.trans hs₁₂ hx_s₀cl.1), hx_int_s₂⟩
        rcases isRhoConvexAt_iff.mp (hs₂_rho x ⟨hx_frs₂, hx_intT⟩) with
          ⟨_, B, hB, ε, hε, hx_frB, hsub⟩
        exact isRhoConvexAt_iff.mpr ⟨hx_fr, B, hB, ε, hε, hx_frB,
          (Set.inter_subset_inter_right _ hs₁₂).trans hsub⟩
  · rw [hΔ₁] at hx_cl
    obtain ⟨δ, hδ, heq⟩ := exists_ball_inter_eq_of_notMem_closure_sdiff hs₀₁ hx_cl
    exact isRhoConvexAt_congr_ball hδ heq
      (hs₀_rho x ⟨(mem_frontier_congr_ball hδ heq).mp hx_fr, hx_intT⟩)

/-- For $\beta' > 0$ and any pack $(r_0, r_1, r_2, s_0, s_1, s_2)$ in $\mathcal{F}_{\beta'}$, the
intermediate set $s_1$ belongs to $\mathcal{F}_{\beta'}$. -/
theorem IsPack.mem_rhoConvexFamily {T : Set Plane} {β' : ℝ} (hβ' : 0 < β')
    {r₀ r₁ r₂ s₀ s₁ s₂ : Set Plane} (h : IsPack T β' r₀ r₁ r₂ s₀ s₁ s₂) :
    s₁ ∈ rhoConvexFamily T β' := by
  rcases h.convex_and_isClosed with ⟨hs₁_cv, hs₁_cl⟩
  have hrhs : ∀ x ∈ frontier s₁ ∩ interior T, IsRhoConvexAt β' s₁ x :=
    fun x hx ↦ h.isRhoConvexAt hβ' hx
  rcases isPack_iff.mp h with ⟨_, _, _, hs₀, hs₂, _, _, hs₀₁, hs₁₂, _, _⟩
  rcases mem_rhoConvexFamily_iff.mp hs₀ with ⟨hs₀_body, _, _⟩
  rcases mem_rhoConvexFamily_iff.mp hs₂ with ⟨hs₂_body, hs₂_sub, _⟩
  exact mem_rhoConvexFamily_iff.mpr ⟨mem_compactConvexBodies_iff.mpr
    ⟨(isCompact_of_mem_compactConvexBodies hs₂_body).of_isClosed_subset hs₁_cl hs₁₂, hs₁_cv,
      (interior_nonempty_of_mem_compactConvexBodies hs₀_body).mono (interior_mono hs₀₁)⟩,
    hs₁₂.trans hs₂_sub, hrhs⟩

/-! ### 6. Construction of stations from relative nets -/

/-- For $\beta' > 0$, any soul $(t, t_1) \in \tau_{\beta' / 2}$, and any relative net
$s \in \mathcal{N}_n^{(t, t_1)}$, the sequence $l \mapsto s(l) \setminus (t \setminus t_1)$ is a
station in $\mathcal{S}_n^{t_1}$. -/
theorem isStation_sdiff_of_isRelNet {T : Set Plane} {β' γ' : ℝ} (hβ' : 0 < β') {n : ℕ}
    {t t₁ : Set Plane} (ht : (t, t₁) ∈ soulFamilyRho T (β' / 2)) {s : Fin n → Set Plane}
    (hs : IsRelNet T β' γ' n (t, t₁) s) :
    IsStation T β' γ' n t₁ (fun l ↦ s l \ (t \ t₁)) := by
  have ht_β' : (t, t₁) ∈ soulFamilyRho T β' :=
    soulFamilyRho_mono (half_pos hβ') (half_le_self hβ'.le) ht
  rcases mem_soulFamilyRho_iff.mp ht_β' with ⟨ht_soul, ht_fam, htt₁_fam⟩
  dsimp only at ht_fam htt₁_fam
  have ht₁_sub_t : t₁ ⊆ t := (isSoul_iff.mp ht_soul).1
  obtain ⟨hn, hs_net, hs₀⟩ := isRelNet_iff.mp hs
  dsimp only at hs_net hs₀
  have hs_mem : ∀ k : Fin n, s k ∈ rhoConvexFamily T β' :=
    mem_rhoConvexFamily_of_isNet ht_fam hs_net
  obtain ⟨_, hs_mono, hs_last, hs_step⟩ := isNet_iff.mp hs_net
  have hs_lower : ∀ k : Fin n, t \ t₁ ⊆ s k := fun k ↦ by
    rw [← hs₀]; exact hs_mono ⟨0, hn⟩ k (Fin.le_def.mpr (Nat.zero_le k.val))
  have hs_upper : ∀ k : Fin n, s k ⊆ t := fun k ↦ by
    rw [← hs_last]
    exact hs_mono k ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
      (Fin.le_def.mpr (Nat.le_sub_one_of_lt k.isLt))
  have hs_diff_sub : ∀ k : Fin n, s k \ (t \ t₁) ⊆ t₁ := fun k x hx ↦
    by_contra fun hxt₁ ↦ hx.2 ⟨hs_upper k hx.1, hxt₁⟩
  refine isStation_iff.mpr ⟨hn, ?_, ?_, fun i j hij ↦
    Set.sdiff_subset_sdiff (hs_mono i j hij) Set.Subset.rfl, fun t' ht' ↦ ?_⟩
  · rw [hs₀, sdiff_self, Set.bot_eq_empty]
  · rw [hs_last, Set.sdiff_sdiff_right_self, Set.inter_eq_self_of_subset_right ht₁_sub_t]
  · have ht'_β' : (t', t₁) ∈ soulFamilyRho T β' :=
      soulFamilyRho_mono (half_pos hβ') (half_le_self hβ'.le) ht'
    rcases mem_soulFamilyRho_iff.mp ht'_β' with ⟨ht'_soul, ht'_fam, ht't₁_fam⟩
    dsimp only at ht'_fam ht't₁_fam
    have ht₁_sub_t' : t₁ ⊆ t' := (isSoul_iff.mp ht'_soul).1
    let u : Fin n → Set Plane := fun k ↦ (t' \ t₁) ∪ (s k \ (t \ t₁))
    have hu_mono : ∀ i j : Fin n, i ≤ j → u i ⊆ u j := fun i j hij ↦
      Set.union_subset_union_right (t' \ t₁)
        (Set.sdiff_subset_sdiff (hs_mono i j hij) Set.Subset.rfl)
    have hu_pack : ∀ k : Fin n, IsPack T β' (t \ t₁) (s k) t (t' \ t₁) (u k) t' := fun k ↦ by
      refine isPack_iff.mpr ⟨htt₁_fam, hs_mem k, ht_fam, ht't₁_fam, ht'_fam,
        hs_lower k, hs_upper k, Set.subset_union_left,
        Set.union_subset Set.sdiff_subset ((hs_diff_sub k).trans ht₁_sub_t'), ?_, ?_⟩
      · ext x; dsimp only [u]
        have hsub := @hs_diff_sub k x
        simp only [Set.mem_sdiff, Set.mem_union] at hsub ⊢; tauto
      · rw [Set.sdiff_sdiff_right_self, Set.inter_eq_self_of_subset_right ht₁_sub_t,
          Set.sdiff_sdiff_right_self, Set.inter_eq_self_of_subset_right ht₁_sub_t']
    have hu_fam : ∀ k : Fin n, u k ∈ rhoConvexFamily T β' :=
      fun k ↦ (hu_pack k).mem_rhoConvexFamily hβ'
    refine isNet_iff.mpr ⟨hn, hu_mono, ?_, fun l hl ↦ ?_⟩
    · rw [hs_last, Set.sdiff_sdiff_right_self, Set.inter_eq_self_of_subset_right ht₁_sub_t]
      ext x; have hsub := @ht₁_sub_t' x
      simp only [Set.mem_union, Set.mem_sdiff] at hsub ⊢; tauto
    · let l' : Fin n := ⟨l.val - 1, lt_trans (Nat.sub_lt hl zero_lt_one) l.isLt⟩
      have hl'_le : l' ≤ l := Fin.le_def.mpr (Nat.sub_le l.val 1)
      have hstep_l := hs_step l hl
      have hu_diff : u l \ u l' = s l \ s l' := by
        ext x; dsimp only [u]
        have hlo := @hs_lower l' x
        have hsub_l := @hs_diff_sub l x
        have hsub_l' := @hs_diff_sub l' x
        simp only [Set.mem_sdiff, Set.mem_union] at hlo hsub_l hsub_l' ⊢; tauto
      have hu_sdiff_self : u l \ (u l \ u l') = u l' := by
        rw [Set.sdiff_sdiff_right_self, Set.inter_eq_self_of_subset_right (hu_mono l' l hl'_le)]
      refine mem_soulFamilyRhoSigma_iff.mpr ⟨mem_soulFamilyRho_iff.mpr
        ⟨isSoul_iff.mpr ⟨Set.sdiff_subset, (mem_rhoConvexFamily_iff.mp (hu_fam l)).1,
          hu_sdiff_self ▸ (mem_rhoConvexFamily_iff.mp (hu_fam l')).1⟩,
          hu_fam l, hu_sdiff_self ▸ hu_fam l'⟩, ?_⟩
      rw [hu_diff]
      exact (mem_soulFamilyRhoSigma_iff.mp hstep_l).2

/-- If for every soul $(t, t_1) \in \tau_{\beta' / 2}$ there exists a relative net in
$\mathcal{N}_{n_\ast}^{(t, t_1)}$, then for every soul $(t, t_1) \in \tau_{\beta' / 2}$ there
exists a station in $\mathcal{S}_{n_\ast}^{t_1}$ ($\beta' > 0$). -/
theorem exists_station_of_forall_exists_relNet {T : Set Plane} {β' γ' : ℝ} (hβ' : 0 < β')
    {n_star : ℕ} (hrel : ∀ p ∈ soulFamilyRho T (β' / 2), ∃ s, IsRelNet T β' γ' n_star p s) :
    ∀ p ∈ soulFamilyRho T (β' / 2), ∃ s_star, IsStation T β' γ' n_star p.2 s_star := by
  intro p hp
  obtain ⟨s, hs⟩ := hrel p hp
  exact ⟨fun l ↦ s l \ (p.1 \ p.2), isStation_sdiff_of_isRelNet hβ' hp hs⟩

end Papers.arxiv_2407_03016
