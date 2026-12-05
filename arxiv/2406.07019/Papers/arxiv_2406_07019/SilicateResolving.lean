module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Prabhu, T. Jenifer Janany, "Edge Metric
   Dimension of Silicate Networks", arXiv:2406.07019 (v1), https://arxiv.org/abs/2406.07019.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_07019.SilicateNetwork

/-!
# Edge-Resolving Lower Bounds and Distance Profiles on Silicate Networks

Formalizes the Section 3 edge-resolving lower bounds and distance-vector profiles from
Prabhu--Janany (`arXiv:2406.07019v1`): twin-tetrahedron exclusion lower bounds, Type I and Type II
tetrahedron distance-vector profiles, and cubic-intersection lower bounds.

## Main declarations

* `ncard_cubicSet_sdiff_le_one_of_isTwinTetrahedron`: twin-tetrahedron cubic exclusion bound
  (`|C \ S| ≤ 1`).
* `typeITetrahedron_edgeEDist_profile`, `typeIITetrahedron_edgeEDist_profile`: explicit
  edge-distance vectors for Type I and Type II tetrahedra.
* `two_le_ncard_inter_cubicSet_of_isTypeITetrahedron`,
  `one_le_ncard_inter_cubicSet_of_isTypeIITetrahedron`: cubic-intersection lower bounds for
  Type I (`|S ∩ C| ≥ 2`) and Type II (`|S ∩ C| ≥ 1`) tetrahedra.

## Source correspondence

* `silicate_arxiv.tex` (`arXiv:2406.07019v1`):
  * Section 3, Lemma 1 (label `lbd`): `ncard_cubicSet_sdiff_le_one_of_isTwinTetrahedron`.
  * Section 3, Type I/II equations (lines 157--176): `typeITetrahedron_edgeEDist_profile`
    (with external landmark `s` outside the cubic set of `T`),
    `typeIITetrahedron_edgeEDist_profile` (with external landmarks `s, t` entering `T` via `u₀`
    and `u₁`, i.e., `G.edist s u₀ < G.edist s u₁` and `G.edist t u₁ < G.edist t u₀`).
  * Section 3, Remark 1 (label `k4lbd`): `two_le_ncard_inter_cubicSet_of_isTypeITetrahedron`,
    `one_le_ncard_inter_cubicSet_of_isTypeIITetrahedron`.
-/

namespace Papers.arxiv_2406_07019

open SimpleGraph

public section

/-! ### 1. Neighborhood and Distance Structure of Cubic Vertices in Tetrahedra -/

section CubicGeometry

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]

/-- All neighbors of a cubic vertex `p` inside a tetrahedron `T` belong to `T.erase p`. -/
theorem neighborFinset_eq_erase_of_isTetrahedron_of_isCubicVertex [DecidableEq V]
    {T : Finset V} (hT : IsTetrahedron G T) {p : V} (hpT : p ∈ T)
    (hpc : IsCubicVertex G p) : G.neighborFinset p = T.erase p := by
  rw [isTetrahedron_def] at hT
  rw [isCubicVertex_iff] at hpc
  refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
  · intro w hw
    rw [Finset.mem_erase] at hw
    exact (mem_neighborFinset G p w).mpr (hT.isClique hpT hw.2 hw.1.symm)
  · rw [Finset.card_erase_of_mem hpT, hT.card_eq, card_neighborFinset_eq_degree, hpc]

/-- Every neighbor `w` of a cubic vertex `p ∈ T` lies in `T` and differs from `p`. -/
theorem mem_of_adj_of_isTetrahedron_of_isCubicVertex {T : Finset V} (hT : IsTetrahedron G T)
    {p w : V} (hpT : p ∈ T) (hpc : IsCubicVertex G p) (hadj : G.Adj p w) : w ∈ T ∧ w ≠ p := by
  classical
  have hw := (neighborFinset_eq_erase_of_isTetrahedron_of_isCubicVertex hT hpT hpc) ▸
    (mem_neighborFinset G p w).mpr hadj
  exact ⟨(Finset.mem_erase.mp hw).2, (Finset.mem_erase.mp hw).1⟩

/-- Two distinct cubic vertices in the same tetrahedron are true twins in `G`. -/
theorem isTwin_of_isTetrahedron_of_isCubicVertex {T : Finset V} (hT : IsTetrahedron G T)
    {p q : V} (hpT : p ∈ T) (hqT : q ∈ T) (hpq : p ≠ q)
    (hpc : IsCubicVertex G p) (hqc : IsCubicVertex G q) : G.IsTwin p q := by
  have hTcl := (isTetrahedron_def G T).mp hT
  rw [isTwin_iff_forall_adj_of_ne]
  refine ⟨hpq, fun w hwp hwq ↦ ⟨fun hpw ↦ ?_, fun hqw ↦ ?_⟩⟩
  · have hwT := (mem_of_adj_of_isTetrahedron_of_isCubicVertex hT hpT hpc hpw).1
    exact hTcl.isClique hqT hwT hwq.symm
  · have hwT := (mem_of_adj_of_isTetrahedron_of_isCubicVertex hT hqT hqc hqw).1
    exact hTcl.isClique hpT hwT hwp.symm

/-- For any non-endpoint `v₀ ∈ T` (`v₀ ≠ p`) and cubic vertex `p ∈ T`, every vertex `u ≠ p`
satisfies `G.edist u v₀ ≤ G.edist u p`. -/
theorem edist_le_edist_of_isTetrahedron_of_isCubicVertex {T : Finset V} (hT : IsTetrahedron G T)
    {v₀ p u : V} (hv₀T : v₀ ∈ T) (hpT : p ∈ T) (hpc : IsCubicVertex G p) (hup : u ≠ p) :
    G.edist u v₀ ≤ G.edist u p := by
  have hTcl := (isTetrahedron_def G T).mp hT
  by_cases htop : G.edist u p = ⊤
  · rw [htop]; exact le_top
  · obtain ⟨q, hq⟩ := exists_walk_of_edist_ne_top htop
    rw [← hq, SimpleGraph.edist_comm]
    cases hqr : q.reverse with
    | nil =>
      have hnil : q.length = 0 := by simpa using congrArg Walk.length hqr
      cases q with
      | nil => exact absurd rfl hup
      | cons _ _ => simp at hnil
    | cons hadj r =>
      rename_i w
      have hw := (mem_of_adj_of_isTetrahedron_of_isCubicVertex hT hpT hpc hadj).1
      by_cases hwv : w = v₀
      · subst hwv
        have hlen : r.length ≤ q.length := by
          have := congrArg Walk.length hqr
          rw [Walk.length_reverse, Walk.length_cons] at this
          omega
        exact (edist_le r).trans (Nat.cast_le.mpr hlen)
      · have hadj' : G.Adj w v₀ := hTcl.isClique hw hv₀T hwv
        let hw' : G.Walk u v₀ := r.reverse.concat hadj'
        have hlen : hw'.length = q.length := by
          have := congrArg Walk.length hqr
          rw [Walk.length_reverse, Walk.length_cons] at this
          simp [hw', this]
        rw [SimpleGraph.edist_comm, ← hlen]
        exact edist_le hw'

/-- For any vertex `u ≠ p` where `p ∈ T` is cubic and `v₀ ∈ T`, the edge distance from `u`
to `s(v₀, p)` equals `G.edist u v₀`. -/
theorem edgeEDist_eq_edist_of_isTetrahedron_of_isCubicVertex {T : Finset V}
    (hT : IsTetrahedron G T) {v₀ p u : V} (hv₀T : v₀ ∈ T) (hpT : p ∈ T)
    (hpc : IsCubicVertex G p) (hup : u ≠ p) :
    G.edgeEDist u s(v₀, p) = G.edist u v₀ := by
  rw [edgeEDist_mk,
    min_eq_left (edist_le_edist_of_isTetrahedron_of_isCubicVertex hT hv₀T hpT hpc hup)]

omit [G.LocallyFinite] in
private lemma exists_edist_add_one_le_length_of_walk {P Q : V → Prop}
    (hstep : ∀ ⦃x z : V⦄, P x → G.Adj x z → P z ∨ Q z) :
    ∀ {b a : V} (q : G.Walk b a), P b → ¬ P a → ∃ v : V, Q v ∧ G.edist a v + 1 ≤ q.length
  | _, _, .nil, hb, ha => absurd hb ha
  | _, _, .cons hadj r, hb, ha => by
    rcases hstep hb hadj with hz | hz
    · obtain ⟨v, hvQ, hv⟩ := exists_edist_add_one_le_length_of_walk hstep r hz ha
      exact ⟨v, hvQ, hv.trans (by simp)⟩
    · refine ⟨_, hz, ?_⟩
      calc G.edist _ _ + 1 ≤ (r.reverse.length : ℕ∞) + 1 :=
            add_le_add (edist_le r.reverse) le_rfl
        _ = ((r.length + 1 : ℕ) : ℕ∞) := by simp [Walk.length_reverse]

/-- In a Type I tetrahedron `T` with unique non-cubic vertex `v₀`, any vertex `s` outside
`cubicSet G T` satisfies `G.edist s p = G.edist s v₀ + 1` for every cubic vertex `p ∈ T`. -/
theorem edist_eq_edist_add_one_of_isTypeITetrahedron {T : Finset V}
    (hT : IsTypeITetrahedron G T) {v₀ p s : V} (hv₀T : v₀ ∈ T) (hv₀nc : ¬ IsCubicVertex G v₀)
    (hpT : p ∈ T) (hpc : IsCubicVertex G p) (hs : s ∉ cubicSet G (T : Set V)) :
    G.edist s p = G.edist s v₀ + 1 := by
  classical
  obtain ⟨hT1, hT2⟩ := (isTypeITetrahedron_def G T).mp hT
  have hTcl := (isTetrahedron_def G T).mp hT1
  have hv₀p : v₀ ≠ p := fun h ↦ hv₀nc (h ▸ hpc)
  have hle : G.edist s p ≤ G.edist s v₀ + 1 := by
    have hadj : G.Adj v₀ p := hTcl.isClique hv₀T hpT hv₀p
    exact SimpleGraph.edist_triangle.trans
      (add_le_add le_rfl (by simpa using edist_le hadj.toWalk))
  refine le_antisymm hle ?_
  by_cases htop : G.edist s p = ⊤
  · rw [htop]; exact le_top
  · obtain ⟨q, hq⟩ := exists_walk_of_edist_ne_top htop
    have hstep : ∀ ⦃x z : V⦄, x ∈ cubicSet G (T : Set V) → G.Adj x z →
        z ∈ cubicSet G (T : Set V) ∨ z = v₀ := by
      intro x z hx hxz
      rw [mem_cubicSet] at hx
      have hzT := (mem_of_adj_of_isTetrahedron_of_isCubicVertex hT1 hx.1 hx.2 hxz).1
      by_cases hzc : IsCubicVertex G z
      · exact Or.inl ((mem_cubicSet G).mpr ⟨hzT, hzc⟩)
      · right
        by_contra hzv₀
        have hsub : cubicSet G (T : Set V) ⊆ ((T.erase v₀).erase z : Finset V) := by
          intro y hy
          rw [mem_cubicSet] at hy
          rw [Finset.mem_coe, Finset.mem_erase, Finset.mem_erase]
          exact ⟨fun h ↦ hzc (h ▸ hy.2), fun h ↦ hv₀nc (h ▸ hy.2), hy.1⟩
        have hcard := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
        rw [Set.ncard_coe_finset, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hzv₀, hzT⟩),
          Finset.card_erase_of_mem hv₀T, hTcl.card_eq] at hcard
        omega
    obtain ⟨v, rfl, hv⟩ := exists_edist_add_one_le_length_of_walk hstep q.reverse
      ((mem_cubicSet G).mpr ⟨hpT, hpc⟩) hs
    simpa [← hq, Walk.length_reverse] using hv

/-- In a Type II tetrahedron `T` with non-cubic vertices `u₀, u₁` and cubic vertices `u₂, u₃`,
any `s ∉ {u₂, u₃}` with `G.edist s u₀ < G.edist s u₁` satisfies
`G.edist s u₁ = G.edist s u₀ + 1` and `G.edist s u₂ = G.edist s u₀ + 1` and
`G.edist s u₃ = G.edist s u₀ + 1`. -/
theorem edist_eq_edist_add_one_of_isTypeIITetrahedron {T : Finset V}
    (hT : IsTypeIITetrahedron G T) {u₀ u₁ u₂ u₃ s : V}
    (hu₀T : u₀ ∈ T) (hu₁T : u₁ ∈ T) (hu₂T : u₂ ∈ T) (hu₃T : u₃ ∈ T)
    (hu₀₁ : u₀ ≠ u₁) (hu₂₃ : u₂ ≠ u₃)
    (hu₀nc : ¬ IsCubicVertex G u₀) (hu₁nc : ¬ IsCubicVertex G u₁)
    (hu₂c : IsCubicVertex G u₂) (hu₃c : IsCubicVertex G u₃)
    (hsu₂ : s ≠ u₂) (hsu₃ : s ≠ u₃) (hlt : G.edist s u₀ < G.edist s u₁) :
    G.edist s u₁ = G.edist s u₀ + 1 ∧
      G.edist s u₂ = G.edist s u₀ + 1 ∧
      G.edist s u₃ = G.edist s u₀ + 1 := by
  obtain ⟨hT1, _⟩ := (isTypeIITetrahedron_def G T).mp hT
  have hTcl := (isTetrahedron_def G T).mp hT1
  have hT_eq : ∀ w ∈ T, w = u₀ ∨ w = u₁ ∨ w = u₂ ∨ w = u₃ := by
    intro w hw
    by_contra hnot; push Not at hnot
    have hmem : ({u₀, u₁, u₂, u₃, w} : Set V) ⊆ (T : Set V) := by
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
    have hcard : ({u₀, u₁, u₂, u₃, w} : Set V).ncard ≤ 4 := by
      simpa [hTcl.card_eq] using Set.ncard_le_ncard hmem T.finite_toSet
    have h02 : u₀ ≠ u₂ := fun h ↦ hu₀nc (h ▸ hu₂c)
    have h03 : u₀ ≠ u₃ := fun h ↦ hu₀nc (h ▸ hu₃c)
    have h12 : u₁ ≠ u₂ := fun h ↦ hu₁nc (h ▸ hu₂c)
    have h13 : u₁ ≠ u₃ := fun h ↦ hu₁nc (h ▸ hu₃c)
    have h5 : ({u₀, u₁, u₂, u₃, w} : Set V).ncard = 5 := by
      rw [Set.ncard_insert_of_notMem (by simp [hu₀₁, h02, h03, Ne.symm hnot.1]),
        Set.ncard_insert_of_notMem (by simp [h12, h13, Ne.symm hnot.2.1]),
        Set.ncard_insert_of_notMem (by simp [hu₂₃, Ne.symm hnot.2.2.1]),
        Set.ncard_insert_of_notMem (by simp [Ne.symm hnot.2.2.2]),
        Set.ncard_singleton]
    omega
  have hu₁_eq : G.edist s u₁ = G.edist s u₀ + 1 := by
    have hle : G.edist s u₁ ≤ G.edist s u₀ + 1 :=
      SimpleGraph.edist_triangle.trans
        (add_le_add le_rfl (by simpa using edist_le (hTcl.isClique hu₀T hu₁T hu₀₁).toWalk))
    exact le_antisymm hle (Order.add_one_le_of_lt hlt)
  have hcubic_dist : ∀ p : V, p ∈ T → IsCubicVertex G p → p = u₂ ∨ p = u₃ →
      G.edist s p = G.edist s u₀ + 1 := by
    intro p hpT hpc hp23
    have hu₀p : u₀ ≠ p := fun h ↦ hu₀nc (h ▸ hpc)
    have hle : G.edist s p ≤ G.edist s u₀ + 1 :=
      SimpleGraph.edist_triangle.trans
        (add_le_add le_rfl (by simpa using edist_le (hTcl.isClique hu₀T hpT hu₀p).toWalk))
    refine le_antisymm hle ?_
    by_cases htop : G.edist s p = ⊤
    · rw [htop]; exact le_top
    · obtain ⟨q, hq⟩ := exists_walk_of_edist_ne_top htop
      have hstep : ∀ ⦃x z : V⦄, (x = u₂ ∨ x = u₃) → G.Adj x z →
          (z = u₂ ∨ z = u₃) ∨ (z = u₀ ∨ z = u₁) := by
        intro x z hx hxz
        have hxT : x ∈ T := hx.elim (fun h ↦ h ▸ hu₂T) (fun h ↦ h ▸ hu₃T)
        have hxc : IsCubicVertex G x := hx.elim (fun h ↦ h ▸ hu₂c) (fun h ↦ h ▸ hu₃c)
        rcases hT_eq z (mem_of_adj_of_isTetrahedron_of_isCubicVertex hT1 hxT hxc hxz).1 with
          rfl | rfl | rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr rfl)
      obtain ⟨v, hv, hvle⟩ := exists_edist_add_one_le_length_of_walk hstep q.reverse hp23
        (by rintro (rfl | rfl) <;> contradiction)
      have hvle' : G.edist s v + 1 ≤ G.edist s p := by
        simpa [← hq, Walk.length_reverse] using hvle
      rcases hv with rfl | rfl
      · exact hvle'
      · exact (add_le_add hlt.le le_rfl).trans hvle'
  exact ⟨hu₁_eq, hcubic_dist u₂ hu₂T hu₂c (Or.inl rfl), hcubic_dist u₃ hu₃T hu₃c (Or.inr rfl)⟩

end CubicGeometry

/-! ### 2. Twin-Tetrahedron Exclusion Lower Bound -/

section TwinTetrahedronLowerBound

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]

/-- The intersection vertex `v₀` of a twin tetrahedron has degree at least `6`, hence is not
cubic. -/
theorem not_isCubicVertex_intersection_of_isTwinTetrahedron {T₁ T₂ : Finset V} {v₀ : V}
    (hTwin : IsTwinTetrahedron G T₁ T₂ v₀) : ¬ IsCubicVertex G v₀ := by
  classical
  obtain ⟨hT1, hT2, hInter⟩ := (isTwinTetrahedron_def G T₁ T₂ v₀).mp hTwin
  have hcl1 := (isTetrahedron_def G T₁).mp hT1
  have hcl2 := (isTetrahedron_def G T₂).mp hT2
  have hv₀_mem : v₀ ∈ (T₁ : Set V) ∩ T₂ := hInter ▸ Set.mem_singleton v₀
  have hv₀1 : v₀ ∈ T₁ := hv₀_mem.1
  have hv₀2 : v₀ ∈ T₂ := hv₀_mem.2
  have hdisj : Disjoint (T₁.erase v₀) (T₂.erase v₀) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have hxv : x ≠ v₀ := (Finset.mem_erase.mp hx1).1
    have hx_inter : x ∈ (T₁ : Set V) ∩ T₂ :=
      ⟨(Finset.mem_erase.mp hx1).2, (Finset.mem_erase.mp hx2).2⟩
    rw [hInter, Set.mem_singleton_iff] at hx_inter
    exact hxv hx_inter
  have hsub : (T₁.erase v₀) ∪ (T₂.erase v₀) ⊆ G.neighborFinset v₀ := by
    intro x hx
    rw [mem_neighborFinset]
    rcases Finset.mem_union.mp hx with hx1 | hx2
    · exact hcl1.isClique hv₀1 (Finset.mem_erase.mp hx1).2 (Finset.mem_erase.mp hx1).1.symm
    · exact hcl2.isClique hv₀2 (Finset.mem_erase.mp hx2).2 (Finset.mem_erase.mp hx2).1.symm
  have hcard : 6 ≤ G.degree v₀ := by
    rw [← card_neighborFinset_eq_degree]
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem hv₀1,
      Finset.card_erase_of_mem hv₀2, hcl1.card_eq, hcl2.card_eq] at hle
    exact hle
  rw [isCubicVertex_iff]; omega

/-- At most one cubic vertex of a twin tetrahedron can be omitted from any edge resolving set. -/
theorem subsingleton_cubicSet_sdiff_of_isTwinTetrahedron {T₁ T₂ : Finset V} {v₀ : V}
    (hTwin : IsTwinTetrahedron G T₁ T₂ v₀) {S : Set V} (hS : G.IsEdgeMetricGenerator S) :
    (cubicSet G ((T₁ : Set V) ∪ T₂) \ S).Subsingleton := by
  obtain ⟨hT1, hT2, hInter⟩ := (isTwinTetrahedron_def G T₁ T₂ v₀).mp hTwin
  intro p hp q hq
  by_contra hpq
  have hpC := (mem_cubicSet G).mp hp.1
  have hqC := (mem_cubicSet G).mp hq.1
  have hv₀_mem : v₀ ∈ (T₁ : Set V) ∩ T₂ := hInter ▸ Set.mem_singleton v₀
  have hv₀nc : ¬ IsCubicVertex G v₀ := not_isCubicVertex_intersection_of_isTwinTetrahedron hTwin
  have hpv₀ : v₀ ≠ p := fun h ↦ hv₀nc (h ▸ hpC.2)
  have hqv₀ : v₀ ≠ q := fun h ↦ hv₀nc (h ▸ hqC.2)
  have hp_case : ∃ T : Finset V, IsTetrahedron G T ∧ v₀ ∈ T ∧ p ∈ T := by
    rcases hpC.1 with hp1 | hp2
    · exact ⟨T₁, hT1, hv₀_mem.1, hp1⟩
    · exact ⟨T₂, hT2, hv₀_mem.2, hp2⟩
  have hq_case : ∃ T : Finset V, IsTetrahedron G T ∧ v₀ ∈ T ∧ q ∈ T := by
    rcases hqC.1 with hq1 | hq2
    · exact ⟨T₁, hT1, hv₀_mem.1, hq1⟩
    · exact ⟨T₂, hT2, hv₀_mem.2, hq2⟩
  obtain ⟨Tp, hTp, hv₀Tp, hpTp⟩ := hp_case
  obtain ⟨Tq, hTq, hv₀Tq, hqTq⟩ := hq_case
  have he1 : G.Adj v₀ p := ((isTetrahedron_def G Tp).mp hTp).isClique hv₀Tp hpTp hpv₀
  have he2 : G.Adj v₀ q := ((isTetrahedron_def G Tq).mp hTq).isClique hv₀Tq hqTq hqv₀
  have hne : (⟨s(v₀, p), he1⟩ : G.edgeSet) ≠ ⟨s(v₀, q), he2⟩ := by
    intro h
    rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨_, h1⟩ | ⟨h1, _⟩
    · exact hpq h1
    · exact hqv₀ h1
  obtain ⟨u, huS, hdiff⟩ := hS hne
  have hup : u ≠ p := fun h ↦ hp.2 (h ▸ huS)
  have huq : u ≠ q := fun h ↦ hq.2 (h ▸ huS)
  have hd1 := edgeEDist_eq_edist_of_isTetrahedron_of_isCubicVertex hTp hv₀Tp hpTp hpC.2 hup
  have hd2 := edgeEDist_eq_edist_of_isTetrahedron_of_isCubicVertex hTq hv₀Tq hqTq hqC.2 huq
  exact hdiff (hd1.trans hd2.symm)

/-- Cardinality bound for twin tetrahedra: for every twin tetrahedron `(T₁, T₂, v₀)` and edge
resolving set `S`, at most one cubic vertex of `T₁ ∪ T₂` lies outside `S` (`|C \ S| ≤ 1`). -/
theorem ncard_cubicSet_sdiff_le_one_of_isTwinTetrahedron {T₁ T₂ : Finset V} {v₀ : V}
    (hTwin : IsTwinTetrahedron G T₁ T₂ v₀) {S : Set V} (hS : G.IsEdgeMetricGenerator S) :
    (cubicSet G ((T₁ : Set V) ∪ T₂) \ S).ncard ≤ 1 := by
  classical
  have hfin : (cubicSet G ((T₁ : Set V) ∪ T₂) \ S).Finite :=
    ((T₁ ∪ T₂).finite_toSet).subset fun _ hx ↦ by
      simpa using ((mem_cubicSet G).mp hx.1).1
  exact (Set.ncard_le_one hfin).mpr (subsingleton_cubicSet_sdiff_of_isTwinTetrahedron hTwin hS)

end TwinTetrahedronLowerBound

/-! ### 3. Type I and Type II Distance Profiles and Lower Bounds -/

section TypeProfilesAndRemark

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]

/-- Explicit edge-distance vectors for a Type I tetrahedron `T = {v₀, v₁, v₂, v₃}` with cubic
vertices `v₁, v₂, v₃` relative to `S₁ = {s, v₁, v₂}`, where `x = G.edist s v₀` and
`s ∉ {v₁, v₂, v₃}`. -/
theorem typeITetrahedron_edgeEDist_profile {T : Finset V} (hT : IsTypeITetrahedron G T)
    {v₀ v₁ v₂ v₃ s : V} (hv₀T : v₀ ∈ T) (hv₁T : v₁ ∈ T) (hv₂T : v₂ ∈ T) (hv₃T : v₃ ∈ T)
    (hv₀nc : ¬ IsCubicVertex G v₀) (hv₁c : IsCubicVertex G v₁) (hv₂c : IsCubicVertex G v₂)
    (hv₃c : IsCubicVertex G v₃) (hv₁₂ : v₁ ≠ v₂) (hv₁₃ : v₁ ≠ v₃) (hv₂₃ : v₂ ≠ v₃)
    (hs : s ∉ cubicSet G (T : Set V)) :
    let x := G.edist s v₀
    (G.edgeEDist s s(v₀, v₁), G.edgeEDist v₁ s(v₀, v₁), G.edgeEDist v₂ s(v₀, v₁)) = (x, 0, 1) ∧
    (G.edgeEDist s s(v₀, v₂), G.edgeEDist v₁ s(v₀, v₂), G.edgeEDist v₂ s(v₀, v₂)) = (x, 1, 0) ∧
    (G.edgeEDist s s(v₀, v₃), G.edgeEDist v₁ s(v₀, v₃), G.edgeEDist v₂ s(v₀, v₃)) = (x, 1, 1) ∧
    (G.edgeEDist s s(v₁, v₂), G.edgeEDist v₁ s(v₁, v₂), G.edgeEDist v₂ s(v₁, v₂)) = (x + 1, 0, 0) ∧
    (G.edgeEDist s s(v₁, v₃), G.edgeEDist v₁ s(v₁, v₃), G.edgeEDist v₂ s(v₁, v₃)) = (x + 1, 0, 1) ∧
    (G.edgeEDist s s(v₂, v₃), G.edgeEDist v₁ s(v₂, v₃), G.edgeEDist v₂ s(v₂, v₃)) =
      (x + 1, 1, 0) := by
  have hTcl := (isTetrahedron_def G T).mp ((isTypeITetrahedron_def G T).mp hT).1
  have hd1 : G.edist s v₁ = G.edist s v₀ + 1 :=
    edist_eq_edist_add_one_of_isTypeITetrahedron hT hv₀T hv₀nc hv₁T hv₁c hs
  have hd2 : G.edist s v₂ = G.edist s v₀ + 1 :=
    edist_eq_edist_add_one_of_isTypeITetrahedron hT hv₀T hv₀nc hv₂T hv₂c hs
  have hd3 : G.edist s v₃ = G.edist s v₀ + 1 :=
    edist_eq_edist_add_one_of_isTypeITetrahedron hT hv₀T hv₀nc hv₃T hv₃c hs
  have hv₀₁ : v₀ ≠ v₁ := fun h ↦ hv₀nc (h ▸ hv₁c)
  have hv₀₂ : v₀ ≠ v₂ := fun h ↦ hv₀nc (h ▸ hv₂c)
  have hv₀₃ : v₀ ≠ v₃ := fun h ↦ hv₀nc (h ▸ hv₃c)
  have a10 : G.edist v₁ v₀ = 1 := edist_eq_one_iff_adj.mpr (hTcl.isClique hv₁T hv₀T hv₀₁.symm)
  have a12 : G.edist v₁ v₂ = 1 := edist_eq_one_iff_adj.mpr (hTcl.isClique hv₁T hv₂T hv₁₂)
  have a13 : G.edist v₁ v₃ = 1 := edist_eq_one_iff_adj.mpr (hTcl.isClique hv₁T hv₃T hv₁₃)
  have a20 : G.edist v₂ v₀ = 1 := edist_eq_one_iff_adj.mpr (hTcl.isClique hv₂T hv₀T hv₀₂.symm)
  have a21 : G.edist v₂ v₁ = 1 := edist_eq_one_iff_adj.mpr (hTcl.isClique hv₂T hv₁T hv₁₂.symm)
  have a23 : G.edist v₂ v₃ = 1 := edist_eq_one_iff_adj.mpr (hTcl.isClique hv₂T hv₃T hv₂₃)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [edgeEDist_mk, hd1, a10, a20, a21]
  · simp [edgeEDist_mk, hd2, a10, a12, a20]
  · simp [edgeEDist_mk, hd3, a10, a13, a20, a23]
  · simp [edgeEDist_mk, hd1, hd2, a12, a21]
  · simp [edgeEDist_mk, hd1, hd3, a21, a23]
  · simp [edgeEDist_mk, hd2, hd3, a12, a13, a23]

/-- Explicit edge-distance vectors for a Type II tetrahedron `T = {u₀, u₁, u₂, u₃}` with cubic
vertices `u₂, u₃` relative to `S₂ = {s, t, u₂}`, where `x = G.edist s u₀ < G.edist s u₁` and
`y = G.edist t u₁ < G.edist t u₀`. -/
theorem typeIITetrahedron_edgeEDist_profile {T : Finset V} (hT : IsTypeIITetrahedron G T)
    {u₀ u₁ u₂ u₃ s t : V} (hu₀T : u₀ ∈ T) (hu₁T : u₁ ∈ T) (hu₂T : u₂ ∈ T) (hu₃T : u₃ ∈ T)
    (hu₀₁ : u₀ ≠ u₁) (hu₂₃ : u₂ ≠ u₃) (hu₀nc : ¬ IsCubicVertex G u₀)
    (hu₁nc : ¬ IsCubicVertex G u₁) (hu₂c : IsCubicVertex G u₂) (hu₃c : IsCubicVertex G u₃)
    (hsu₂ : s ≠ u₂) (hsu₃ : s ≠ u₃) (htu₂ : t ≠ u₂) (htu₃ : t ≠ u₃)
    (hls : G.edist s u₀ < G.edist s u₁) (hlt : G.edist t u₁ < G.edist t u₀) :
    let x := G.edist s u₀
    let y := G.edist t u₁
    (G.edgeEDist s s(u₀, u₁), G.edgeEDist t s(u₀, u₁), G.edgeEDist u₂ s(u₀, u₁)) = (x, y, 1) ∧
    (G.edgeEDist s s(u₀, u₂), G.edgeEDist t s(u₀, u₂), G.edgeEDist u₂ s(u₀, u₂)) =
      (x, y + 1, 0) ∧
    (G.edgeEDist s s(u₀, u₃), G.edgeEDist t s(u₀, u₃), G.edgeEDist u₂ s(u₀, u₃)) =
      (x, y + 1, 1) ∧
    (G.edgeEDist s s(u₁, u₂), G.edgeEDist t s(u₁, u₂), G.edgeEDist u₂ s(u₁, u₂)) =
      (x + 1, y, 0) ∧
    (G.edgeEDist s s(u₁, u₃), G.edgeEDist t s(u₁, u₃), G.edgeEDist u₂ s(u₁, u₃)) =
      (x + 1, y, 1) ∧
    (G.edgeEDist s s(u₂, u₃), G.edgeEDist t s(u₂, u₃), G.edgeEDist u₂ s(u₂, u₃)) =
      (x + 1, y + 1, 0) := by
  have hTcl := (isTetrahedron_def G T).mp ((isTypeIITetrahedron_def G T).mp hT).1
  obtain ⟨hs1, hs2, hs3⟩ := edist_eq_edist_add_one_of_isTypeIITetrahedron hT hu₀T hu₁T hu₂T hu₃T
    hu₀₁ hu₂₃ hu₀nc hu₁nc hu₂c hu₃c hsu₂ hsu₃ hls
  obtain ⟨ht0, ht3, ht2⟩ := edist_eq_edist_add_one_of_isTypeIITetrahedron hT hu₁T hu₀T hu₃T hu₂T
    hu₀₁.symm hu₂₃.symm hu₁nc hu₀nc hu₃c hu₂c htu₃ htu₂ hlt
  have hu₀₂ : u₀ ≠ u₂ := fun h ↦ hu₀nc (h ▸ hu₂c)
  have hu₀₃ : u₀ ≠ u₃ := fun h ↦ hu₀nc (h ▸ hu₃c)
  have hu₁₂ : u₁ ≠ u₂ := fun h ↦ hu₁nc (h ▸ hu₂c)
  have hu₁₃ : u₁ ≠ u₃ := fun h ↦ hu₁nc (h ▸ hu₃c)
  have a20 : G.edist u₂ u₀ = 1 := edist_eq_one_iff_adj.mpr (hTcl.isClique hu₂T hu₀T hu₀₂.symm)
  have a21 : G.edist u₂ u₁ = 1 := edist_eq_one_iff_adj.mpr (hTcl.isClique hu₂T hu₁T hu₁₂.symm)
  have a23 : G.edist u₂ u₃ = 1 := edist_eq_one_iff_adj.mpr (hTcl.isClique hu₂T hu₃T hu₂₃)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [edgeEDist_mk, hs1, ht0, a20, a21]
  · simp [edgeEDist_mk, hs2, ht0, ht2]
  · simp [edgeEDist_mk, hs3, ht0, ht3, a20, a23]
  · simp [edgeEDist_mk, hs1, hs2, ht2]
  · simp [edgeEDist_mk, hs1, hs3, ht3, a21, a23]
  · simp [edgeEDist_mk, hs2, hs3, ht2, ht3]

/-- Every edge resolving set contains at least `2` cubic vertices of each Type I tetrahedron. -/
theorem two_le_ncard_inter_cubicSet_of_isTypeITetrahedron {T : Finset V}
    (hT : IsTypeITetrahedron G T) {S : Set V} (hS : G.IsEdgeMetricGenerator S) :
    2 ≤ (S ∩ cubicSet G (T : Set V)).ncard := by
  classical
  obtain ⟨hT1, hT2⟩ := (isTypeITetrahedron_def G T).mp hT
  have hTcl := (isTetrahedron_def G T).mp hT1
  let C : Set V := cubicSet G (T : Set V)
  have hC_sub : C ⊆ (T : Set V) := fun _ hx ↦ ((mem_cubicSet G).mp hx).1
  have hC_fin : C.Finite := T.finite_toSet.subset hC_sub
  have hex_noncubic : ∃ v₀ ∈ T, ¬ IsCubicVertex G v₀ := by
    by_contra hnone; push Not at hnone
    have hCT : C = (T : Set V) :=
      Set.Subset.antisymm hC_sub fun x hx ↦ (mem_cubicSet G).mpr ⟨hx, hnone x hx⟩
    have hcard : C.ncard = 4 := by rw [hCT, Set.ncard_coe_finset, hTcl.card_eq]
    have hc3 : C.ncard = 3 := hT2
    omega
  obtain ⟨v₀, hv₀T, hv₀nc⟩ := hex_noncubic
  by_contra hlt
  have hle1 : (S ∩ C).ncard ≤ 1 := by simp only [C] at hlt ⊢; omega
  have hdiff_eq : (S ∩ C) ∪ (C \ S) = C := by
    ext x; constructor
    · rintro (⟨_, hx⟩ | ⟨hx, _⟩) <;> exact hx
    · intro hx; by_cases hxS : x ∈ S <;> [exact Or.inl ⟨hxS, hx⟩; exact Or.inr ⟨hx, hxS⟩]
  have hdisj : Disjoint (S ∩ C) (C \ S) := Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.1
  have hadd : (S ∩ C).ncard + (C \ S).ncard = C.ncard := by
    rw [← Set.ncard_union_eq hdisj (hC_fin.subset Set.inter_subset_right) hC_fin.sdiff, hdiff_eq]
  have h2 : 1 < (C \ S).ncard := by
    have hc3 : C.ncard = 3 := hT2
    omega
  obtain ⟨p, hp, q, hq, hpq⟩ := (Set.one_lt_ncard hC_fin.sdiff).mp h2
  have hpC := (mem_cubicSet G).mp hp.1
  have hqC := (mem_cubicSet G).mp hq.1
  have hpv₀ : v₀ ≠ p := fun h ↦ hv₀nc (h ▸ hpC.2)
  have hqv₀ : v₀ ≠ q := fun h ↦ hv₀nc (h ▸ hqC.2)
  have he1 : G.Adj v₀ p := hTcl.isClique hv₀T hpC.1 hpv₀
  have he2 : G.Adj v₀ q := hTcl.isClique hv₀T hqC.1 hqv₀
  have hne : (⟨s(v₀, p), he1⟩ : G.edgeSet) ≠ ⟨s(v₀, q), he2⟩ := by
    intro h
    rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨_, h1⟩ | ⟨h1, _⟩
    · exact hpq h1
    · exact hqv₀ h1
  obtain ⟨u, huS, hdiff⟩ := hS hne
  have hd1 := edgeEDist_eq_edist_of_isTetrahedron_of_isCubicVertex hT1 hv₀T hpC.1 hpC.2
    (fun h ↦ hp.2 (h ▸ huS))
  have hd2 := edgeEDist_eq_edist_of_isTetrahedron_of_isCubicVertex hT1 hv₀T hqC.1 hqC.2
    (fun h ↦ hq.2 (h ▸ huS))
  exact hdiff (hd1.trans hd2.symm)

/-- Every edge resolving set contains at least `1` cubic vertex of each Type II tetrahedron. -/
theorem one_le_ncard_inter_cubicSet_of_isTypeIITetrahedron {T : Finset V}
    (hT : IsTypeIITetrahedron G T) {S : Set V} (hS : G.IsEdgeMetricGenerator S) :
    1 ≤ (S ∩ cubicSet G (T : Set V)).ncard := by
  classical
  obtain ⟨hT1, hT2⟩ := (isTypeIITetrahedron_def G T).mp hT
  have hTcl := (isTetrahedron_def G T).mp hT1
  let C : Set V := cubicSet G (T : Set V)
  have hC_sub : C ⊆ (T : Set V) := fun _ hx ↦ ((mem_cubicSet G).mp hx).1
  have hC_fin : C.Finite := T.finite_toSet.subset hC_sub
  have hc2 : 1 < C.ncard := by have : C.ncard = 2 := hT2; omega
  obtain ⟨u₂, hu₂C, u₃, hu₃C, hu₂₃⟩ := (Set.one_lt_ncard hC_fin).mp hc2
  have hu₂p := (mem_cubicSet G).mp hu₂C
  have hu₃p := (mem_cubicSet G).mp hu₃C
  have hex_u₀ : ∃ u₀ ∈ T, u₀ ∉ C := by
    by_contra hnone; push Not at hnone
    have hCT : C = (T : Set V) := Set.Subset.antisymm hC_sub fun x hx ↦ hnone x hx
    have h4 : C.ncard = 4 := by rw [hCT, Set.ncard_coe_finset, hTcl.card_eq]
    have h2 : C.ncard = 2 := hT2
    omega
  obtain ⟨u₀, hu₀T, hu₀C⟩ := hex_u₀
  by_contra hlt
  have h0 : (S ∩ C).ncard = 0 := by simp only [C] at hlt ⊢; omega
  have hempty : S ∩ C = ∅ := (Set.ncard_eq_zero (hC_fin.subset Set.inter_subset_right)).mp h0
  have hu₂S : u₂ ∉ S := fun h ↦ by
    have : u₂ ∈ S ∩ C := ⟨h, hu₂C⟩
    rw [hempty] at this; exact this
  have hu₃S : u₃ ∉ S := fun h ↦ by
    have : u₃ ∈ S ∩ C := ⟨h, hu₃C⟩
    rw [hempty] at this; exact this
  have htwin : G.IsTwin u₂ u₃ :=
    isTwin_of_isTetrahedron_of_isCubicVertex hT1 hu₂p.1 hu₃p.1 hu₂₃ hu₂p.2 hu₃p.2
  let f := twinSwapIso (Or.inr htwin)
  have hu₀₂ : u₀ ≠ u₂ := fun h ↦ hu₀C (h ▸ hu₂C)
  have hu₀₃ : u₀ ≠ u₃ := fun h ↦ hu₀C (h ▸ hu₃C)
  have he1 : G.Adj u₀ u₂ := hTcl.isClique hu₀T hu₂p.1 hu₀₂
  have he2 : G.Adj u₀ u₃ := hTcl.isClique hu₀T hu₃p.1 hu₀₃
  have hne : (⟨s(u₀, u₂), he1⟩ : G.edgeSet) ≠ ⟨s(u₀, u₃), he2⟩ := by
    intro h
    rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨_, h1⟩ | ⟨h1, _⟩
    · exact hu₂₃ h1
    · exact hu₀₃ h1
  obtain ⟨w, hwS, hdiff⟩ := hS hne
  have hwu₂ : w ≠ u₂ := fun h ↦ hu₂S (h ▸ hwS)
  have hwu₃ : w ≠ u₃ := fun h ↦ hu₃S (h ▸ hwS)
  have hmap := f.edgeEDist_map w s(u₀, u₂)
  have hfw : f w = w := twinSwapIso_apply_of_ne (Or.inr htwin) hwu₂ hwu₃
  have hfu₀ : f u₀ = u₀ := twinSwapIso_apply_of_ne (Or.inr htwin) hu₀₂ hu₀₃
  have hfu₂ : f u₂ = u₃ := twinSwapIso_apply_left (Or.inr htwin)
  have hmap_edge : s(u₀, u₂).map f = s(u₀, u₃) := by
    simp [hfu₀, hfu₂]
  rw [hfw, hmap_edge] at hmap
  exact hdiff hmap.symm

end TypeProfilesAndRemark

end

end Papers.arxiv_2406_07019
