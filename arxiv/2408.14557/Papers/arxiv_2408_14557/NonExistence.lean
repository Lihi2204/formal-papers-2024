module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Jajcay, Jorik Jooken, István
   Porupsánszki, "On Vertex-Girth-Regular Graphs: (Non-)Existence, Bounds and Enumeration",
   arXiv:2408.14557 (v1), https://arxiv.org/abs/2408.14557, DOI: https://doi.org/10.37236/13333.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.EdgeGirthRegular
public import Papers.arxiv_2408_14557.Prop1

/-!
# Section 5 Non-Existence Theorems for Near-Extremal Vertex-Girth-Regular Graphs

Section 5 of `arXiv:2408.14557v1` under standard Lean axioms (`main.tex`, lines 608–720):
`eps_lt_nc_odd`, `eps_lt_nc_even`, Theorem 10 (`not_isVGRWith_odd_near_nc`, `thm10_nonexist_odd`,
`vgrMinOrder_eq_top_of_odd_near_nc`), Theorem 11 (`not_isVGRWith_even_near_nc`,
`thm11_nonexist_even`, `vgrMinOrder_eq_top_of_even_near_nc`), and edge-girth-regular corollaries.
In Theorem 10's source proof, `t` collides between dirty and clean branches (`q` vs `k - 1 - q`).
-/

public section

open scoped Finset

namespace Papers.arxiv_2408_14557

open SimpleGraph

private lemma eps_lt_nc_aux (g s : ℕ) {k eps : ℕ} (hk : 3 ≤ k) (hs : 2 ≤ s)
    (hdiv : g / 2 = s) (heps : 2 * eps < k * (k - 1)) : eps < nc k g := by
  have h2nc := two_mul_nc k (g := g) (by omega); rw [hdiv] at h2nc
  have hpow : k - 1 ≤ (k - 1) ^ s := by
    simpa [pow_one] using Nat.pow_le_pow_right (by omega : 0 < k - 1) (by omega : 1 ≤ s)
  have := Nat.mul_le_mul_left k hpow; omega

/-- For `k ≥ 3`, `s ≥ 3`, and `eps ≤ (k - 1) / 2`, we have `eps < nc k (2 * s + 1)`, so
`nc k (2 * s + 1) - eps` never truncates at zero. -/
theorem eps_lt_nc_odd {k s eps : ℕ} (hk : 3 ≤ k) (hs : 3 ≤ s) (heps : eps ≤ (k - 1) / 2) :
    eps < nc k (2 * s + 1) :=
  eps_lt_nc_aux (2 * s + 1) s hk (by omega) (by omega)
    (by have := Nat.mul_le_mul_right (k - 1) hk; omega)

/-- For `k ≥ 3`, `s ≥ 2`, and `eps < k - 1`, we have `eps < nc k (2 * s)`, so
`nc k (2 * s) - eps` never truncates at zero. -/
theorem eps_lt_nc_even {k s eps : ℕ} (hk : 3 ≤ k) (hs : 2 ≤ s) (heps : eps < k - 1) :
    eps < nc k (2 * s) :=
  eps_lt_nc_aux (2 * s) s hk hs (Nat.mul_div_right s (by decide : 0 < 2))
    (by have := Nat.mul_le_mul_right (k - 1) hk; omega)

private noncomputable def sphere {V : Type*} [Fintype V] (G : SimpleGraph V) (u : V) (m : ℕ) :
    Finset V := by classical exact Finset.univ.filter fun x : V ↦ G.edist u x = m

private lemma mem_sphere {V : Type*} [Fintype V] {G : SimpleGraph V} {u x : V} {m : ℕ} :
    x ∈ sphere G u m ↔ G.edist u x = m := by classical simp [sphere]

private lemma sphere_edist_eq {V : Type*} [Fintype V] {G : SimpleGraph V} {u x : V} {m₁ m₂ : ℕ}
    (h1 : x ∈ sphere G u m₁) (h2 : x ∈ sphere G u m₂) : m₁ = m₂ :=
  Nat.cast_injective ((mem_sphere.mp h1).symm.trans (mem_sphere.mp h2))

private noncomputable def parAt {V : Type*} (G : SimpleGraph V) (u z : V) : V := by
  classical
  exact if h : ∃ p : V, G.Adj z p ∧ G.edist u p + 1 = G.edist u z then Classical.choose h else z

private lemma parAt_spec {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k m g : ℕ} (hm : 1 ≤ m) (hmg : 2 * m + 1 ≤ g) (hreg : G.IsRegularOfDegree k)
    (hg : G.egirth = (g : ℕ∞)) {u z : V} (hz : z ∈ sphere G u m) :
    parAt G u z ∈ sphere G u (m - 1) ∧ G.Adj z (parAt G u z) ∧
      ∀ w, G.Adj z w → G.edist u w < (m : ℕ) → w = parAt G u z := by
  classical
  obtain ⟨p, hp, hadjp, hun⟩ := (sphere_structure hm hmg hreg hg u).2.2.2 z
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_sphere.mp hz⟩)
  have hped : G.edist u p = ((m - 1 : ℕ) : ℕ∞) := (Finset.mem_filter.mp hp).2
  have hex : ∃ q : V, G.Adj z q ∧ G.edist u q + 1 = G.edist u z :=
    ⟨p, hadjp, by rw [hped, mem_sphere.mp hz]; exact_mod_cast Nat.sub_add_cancel hm⟩
  obtain ⟨hadj, heq⟩ := Classical.choose_spec hex; have heq' := heq.trans (mem_sphere.mp hz)
  have hlt : G.edist u (Classical.choose hex) < (m : ℕ) := by
    cases h : G.edist u (Classical.choose hex) with
    | top => rw [h] at heq'; simp at heq'
    | coe d =>
      rw [h] at heq'
      have := Nat.cast_injective (by simpa [Nat.cast_add] using heq' : ((d + 1 : ℕ) : ℕ∞) = m)
      exact Nat.cast_lt.mpr (by omega)
  have hpeq : parAt G u z = p := by
    rw [show parAt G u z = Classical.choose hex by simp [parAt, hex], hun _ hadj hlt]
  rw [hpeq]; exact ⟨mem_sphere.mpr hped, hadjp, hun⟩

private lemma parAt_iter_mem {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k t g : ℕ} (htg : 2 * t + 1 ≤ g) (hreg : G.IsRegularOfDegree k) (hg : G.egirth = (g : ℕ∞))
    {u z : V} {m d : ℕ} (hmt : m ≤ t) (hz : z ∈ sphere G u m) (hd : d ≤ m) :
    (parAt G u)^[d] z ∈ sphere G u (m - d) := by
  induction d with
  | zero => simpa using hz
  | succ d ih =>
    rw [Function.iterate_succ_apply']
    simpa [Nat.sub_sub] using (parAt_spec (m := m - d) (by omega) (by omega) hreg hg
      (ih (by omega))).1

private lemma out_children_eq_erase_parAt {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k m g : ℕ} (hm : 1 ≤ m) (hmg : 2 * (m + 1) ≤ g)
    (hreg : G.IsRegularOfDegree k) (hg : G.egirth = (g : ℕ∞)) {u y : V} (hy : y ∈ sphere G u m) :
    G.neighborFinset y ∩ sphere G u (m + 1) = (G.neighborFinset y).erase (parAt G u y) := by
  have hy_spec := parAt_spec hm (by omega) hreg hg hy
  ext z; simp only [Finset.mem_inter, Finset.mem_erase, mem_neighborFinset]
  refine ⟨fun ⟨hadj, hz⟩ ↦ ⟨fun hzeq ↦ by have := sphere_edist_eq hz (hzeq ▸ hy_spec.1); omega,
    hadj⟩, fun ⟨hne, hadj⟩ ↦ ⟨hadj, ?_⟩⟩
  have htri : G.edist u z ≤ ((m + 1 : ℕ) : ℕ∞) := by
    simpa [mem_sphere.mp hy, edist_eq_one_iff_adj.mpr hadj] using
      G.edist_triangle (u := u) (v := y) (w := z)
  refine mem_sphere.mpr (le_antisymm htri ?_); by_contra! hlt
  have hle : G.edist u z ≤ (m : ℕ∞) := by
    cases h1 : G.edist u z with
    | top => rw [h1] at hlt; exact absurd hlt (not_lt_of_ge le_top)
    | coe d => rw [h1] at hlt; exact Nat.cast_le.mpr (by have := Nat.cast_lt.mp hlt; omega)
  rcases lt_or_eq_of_le hle with hlt' | heq'
  · exact hne (hy_spec.2.2 z hadj hlt')
  · obtain ⟨py, hpy, hpy_len⟩ := exists_path_of_edist_eq (mem_sphere.mp hy)
    obtain ⟨pz, hpz, hpz_len⟩ := exists_path_of_edist_eq heq'
    have hc := cycle_of_disjoint_adj_paths hpy hpz (hpy_len.trans hpz_len.symm) hadj hg
      (by rw [hpy_len]; omega) (by omega)
    exact not_lt_of_ge (Nat.cast_le.mp (hg ▸ hc.egirth_le_length)) (by
      simp [Walk.length_append, Walk.length_cons, Walk.length_reverse, hpy_len, hpz_len]; omega)

private noncomputable def desc {V : Type*} [Fintype V] (G : SimpleGraph V) (u : V) (m₀ : ℕ)
    (a : V) (m : ℕ) : Finset V := by
  classical exact (sphere G u m).filter fun z ↦ (parAt G u)^[m - m₀] z = a

private lemma mem_desc {V : Type*} [Fintype V] {G : SimpleGraph V} {u a z : V} {m₀ m : ℕ} :
    z ∈ desc G u m₀ a m ↔ z ∈ sphere G u m ∧ (parAt G u)^[m - m₀] z = a := by classical simp [desc]

private lemma exists_walk_of_mem_desc {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k t g : ℕ} (htg : 2 * t + 1 ≤ g) (hreg : G.IsRegularOfDegree k)
    (hg : G.egirth = (g : ℕ∞)) {u a z : V} {m₀ m : ℕ} (hm₀m : m₀ ≤ m) (hmt : m ≤ t)
    (hz : z ∈ desc G u m₀ a m) : ∃ p : G.Walk a z, p.length = m - m₀ ∧ p.IsPath ∧
      ∀ x ∈ p.support, ∃ j ≤ m - m₀, x = (parAt G u)^[j] z := by
  obtain ⟨d, rfl⟩ : ∃ d, m = m₀ + d := ⟨m - m₀, by omega⟩
  rw [Nat.add_sub_cancel_left]; induction d generalizing z with
  | zero =>
    obtain ⟨_, hza⟩ := mem_desc.mp hz; rw [Nat.add_zero, Nat.sub_self] at hza
    subst hza; exact ⟨.nil, rfl, .nil, fun _ hx ↦ ⟨0, le_rfl, by simpa using hx⟩⟩
  | succ d ih =>
    obtain ⟨hzS, hiter⟩ := mem_desc.mp hz
    have hp := parAt_spec (m := m₀ + d + 1) (by omega) (by omega) hreg hg
      (by simpa [Nat.add_assoc] using hzS)
    have hpm : parAt G u z ∈ desc G u m₀ a (m₀ + d) := mem_desc.mpr
      ⟨by simpa [Nat.add_sub_cancel] using hp.1, by
        rw [Nat.add_sub_cancel_left] at hiter ⊢; rwa [Function.iterate_succ_apply] at hiter⟩
    obtain ⟨p, hlen, hpath, hsupp⟩ := ih (by omega) (by omega) hpm
    refine ⟨p.concat hp.2.1.symm, by rw [Walk.length_concat, hlen], hpath.concat (fun hm' ↦ ?_) _,
      fun x hx ↦ ?_⟩
    · obtain ⟨j, hj, hxj⟩ := hsupp z hm'
      have hit := parAt_iter_mem htg hreg hg (by omega) (mem_desc.mp hpm).1 (by omega : j ≤ m₀ + d)
      rw [← hxj] at hit; have := sphere_edist_eq hzS hit; omega
    · rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hx
      exact hx.elim (fun hx' ↦ let ⟨j, hj, hxj⟩ := hsupp x hx'
        ⟨j + 1, by omega, by rwa [Function.iterate_succ_apply]⟩) fun h ↦ ⟨0, by omega, h⟩

private lemma card_desc {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k t g m₀ : ℕ} (hm₀ : 1 ≤ m₀) (htg : 2 * t + 1 ≤ g) (hreg : G.IsRegularOfDegree k)
    (hg : G.egirth = (g : ℕ∞)) {u a : V} (ha : a ∈ sphere G u m₀) :
    ∀ m, m₀ ≤ m → m ≤ t → #(desc G u m₀ a m) = (k - 1) ^ (m - m₀) := by
  classical
  intro m hm₀m hmt; obtain ⟨d, rfl⟩ : ∃ d, m = m₀ + d := ⟨m - m₀, by omega⟩
  rw [Nat.add_sub_cancel_left]; induction d with
  | zero =>
    rw [show desc G u m₀ a (m₀ + 0) = {a} by
      ext z; simp only [mem_desc, Nat.add_zero, Nat.sub_self, Function.iterate_zero, id_eq,
        Finset.mem_singleton]; exact ⟨And.right, fun h ↦ ⟨h ▸ ha, h⟩⟩,
      Finset.card_singleton, pow_zero]
  | succ d ih =>
    have hstep : desc G u m₀ a (m₀ + (d + 1)) = (desc G u m₀ a (m₀ + d)).biUnion
        fun y ↦ (sphere G u (m₀ + d + 1)).filter fun z ↦ parAt G u z = y := by
      ext z; simp only [mem_desc, Finset.mem_biUnion, Finset.mem_filter]
      refine ⟨fun ⟨hz, hiter⟩ ↦ ?_, fun ⟨y, ⟨hy, hyiter⟩, hz, hpar⟩ ↦
        ⟨by simpa [Nat.add_assoc] using hz, by
          rw [Nat.add_sub_cancel_left] at hyiter ⊢; rw [Function.iterate_succ_apply, hpar, hyiter]⟩⟩
      have hp := parAt_spec (m := m₀ + d + 1) (by omega) (by omega) hreg hg
        (by simpa [Nat.add_assoc] using hz)
      exact ⟨parAt G u z, ⟨by simpa [Nat.add_sub_cancel] using hp.1, by
        rw [Nat.add_sub_cancel_left] at hiter ⊢; rwa [Function.iterate_succ_apply] at hiter⟩,
        by simpa [Nat.add_assoc] using hz, rfl⟩
    rw [hstep, Finset.card_biUnion fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h1 h2 ↦
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2),
      Finset.sum_congr rfl fun y hy ↦ by
        have hyS := (mem_desc.mp hy).1
        rw [show (sphere G u (m₀ + d + 1)).filter (fun z ↦ parAt G u z = y) =
            G.neighborFinset y ∩ sphere G u ((m₀ + d) + 1) from Finset.ext fun z ↦ by
          simp only [Finset.mem_filter, Finset.mem_inter, mem_neighborFinset]
          exact ⟨fun ⟨hz, hp⟩ ↦ ⟨(hp ▸ (parAt_spec (by omega) (by omega) hreg hg hz).2.1).symm, hz⟩,
            fun ⟨hadj, hz⟩ ↦ ⟨hz, ((parAt_spec (by omega) (by omega) hreg hg hz).2.2 y hadj.symm
              (by rw [mem_sphere.mp hyS]; exact Nat.cast_lt.mpr (by omega))).symm⟩⟩,
          out_children_eq_erase_parAt (by omega) (by omega) hreg hg hyS,
          Finset.card_erase_of_mem ((mem_neighborFinset G y _).mpr
            (parAt_spec (by omega) (by omega) hreg hg hyS).2.1),
          card_neighborFinset_eq_degree, hreg y],
      Finset.sum_const, smul_eq_mul, ih (by omega) (by omega), pow_succ]

private lemma card_inter_desc_le_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k m g : ℕ} (hm : 1 ≤ m) (hmg : 2 * m < g)
    (hreg : G.IsRegularOfDegree k) (hg : G.egirth = (g : ℕ∞)) {u w x : V}
    (hx_not : ∀ j ≤ m - 1, ∀ y ∈ desc G u 1 w m, x ≠ (parAt G u)^[j] y) :
    #(G.neighborFinset x ∩ desc G u 1 w m) ≤ 1 := by
  rw [Finset.card_le_one]; intro y₁ hy₁ y₂ hy₂
  obtain ⟨hxy₁, hy₁B⟩ := Finset.mem_inter.mp hy₁; obtain ⟨hxy₂, hy₂B⟩ := Finset.mem_inter.mp hy₂
  obtain ⟨q₁, hl₁, hp₁, hs₁⟩ := exists_walk_of_mem_desc (t := m) (by omega) hreg hg hm le_rfl hy₁B
  obtain ⟨q₂, hl₂, hp₂, hs₂⟩ := exists_walk_of_mem_desc (t := m) (by omega) hreg hg hm le_rfl hy₂B
  have h1 := hp₁.concat (fun hm' ↦ let ⟨j, hj, hxj⟩ := hs₁ x hm'; hx_not j hj y₁ hy₁B hxj)
    ((mem_neighborFinset G x y₁).mp hxy₁).symm
  have h2 := hp₂.concat (fun hm' ↦ let ⟨j, hj, hxj⟩ := hs₂ x hm'; hx_not j hj y₂ hy₂B hxj)
    ((mem_neighborFinset G x y₂).mp hxy₂).symm
  have hpen := congrArg Walk.penultimate (eq_of_isPath_of_add_lt h1 h2 hg
    (by rw [Walk.length_concat, Walk.length_concat, hl₁, hl₂]; omega))
  rwa [Walk.penultimate_concat, Walk.penultimate_concat] at hpen

private noncomputable def cutEdges {V : Type*} [Fintype V] (G : SimpleGraph V)
    (A B : Finset V) : Finset (Sym2 V) := by
  classical exact G.edgeFinset.filter fun e : Sym2 V ↦ ∃ x ∈ A, ∃ y ∈ B, e = s(x, y)

private lemma mem_cutEdges {V : Type*} [Fintype V] {G : SimpleGraph V} {A B : Finset V}
    {e : Sym2 V} : e ∈ cutEdges G A B ↔ e ∈ G.edgeSet ∧ ∃ x ∈ A, ∃ y ∈ B, e = s(x, y) := by
  classical simp [cutEdges, mem_edgeFinset]

private lemma card_cutEdges {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {A B : Finset V} (hdisj : Disjoint A B) :
    #(cutEdges G A B) = ∑ x ∈ A, #(G.neighborFinset x ∩ B) := by
  rw [← Finset.card_sigma, eq_comm]; refine Finset.card_bij (fun p _ ↦ s(p.1, p.2))
    (fun p hp ↦ by rw [Finset.mem_sigma, Finset.mem_inter, mem_neighborFinset] at hp
                   exact mem_cutEdges.mpr ⟨hp.2.1, p.1, hp.1, p.2, hp.2.2, rfl⟩)
    (fun p₁ hp₁ p₂ hp₂ heq ↦ (Sym2.eq_iff.mp heq).elim (fun ⟨h1, h2⟩ ↦ Sigma.ext h1 (heq_of_eq h2))
      fun ⟨h1, _⟩ ↦ False.elim (Finset.disjoint_left.mp hdisj (Finset.mem_sigma.mp hp₁).1
        (h1 ▸ (Finset.mem_inter.mp (Finset.mem_sigma.mp hp₂).2).2)))
    fun e he ↦ by obtain ⟨hadj, x, hx, y, hy, rfl⟩ := mem_cutEdges.mp he
                  exact ⟨⟨x, y⟩, Finset.mem_sigma.mpr ⟨hx, Finset.mem_inter.mpr
                    ⟨(mem_neighborFinset G x y).mpr hadj, hy⟩⟩, rfl⟩

private lemma sum_sphere_deficit_eq_two_eps {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n k s eps : ℕ} (hs : 1 ≤ s)
    (heps_lt : eps < nc k (2 * s + 1)) (hG : IsVGRWith G n k (2 * s + 1) (nc k (2 * s + 1) - eps))
    (u : V) : (∀ z ∈ sphere G u s, #(G.neighborFinset z ∩ sphere G u s) ≤ k - 1) ∧
      ∑ z ∈ sphere G u s, ((k - 1) - #(G.neighborFinset z ∩ sphere G u s)) = 2 * eps := by
  have hreg := hG.isRegularOfDegree; have hg := hG.egirth_eq
  have hS_card : #(sphere G u s) = k * (k - 1) ^ (s - 1) := by
    simpa [sphere] using (sphere_structure hs le_rfl hreg hg u).2.1 s hs le_rfl
  have hle : ∀ z ∈ sphere G u s, #(G.neighborFinset z ∩ sphere G u s) ≤ k - 1 := fun z hz ↦ by
    have hpar := parAt_spec hs le_rfl hreg hg hz
    have hc := Finset.card_le_card (show G.neighborFinset z ∩ sphere G u s ⊆
        (G.neighborFinset z).erase (parAt G u z) from fun w hw ↦ Finset.mem_erase.mpr
      ⟨fun heq ↦ by have := sphere_edist_eq (Finset.mem_inter.mp hw).2 (heq ▸ hpar.1); omega,
        (Finset.mem_inter.mp hw).1⟩)
    rwa [Finset.card_erase_of_mem ((mem_neighborFinset G z _).mpr hpar.2.1),
      card_neighborFinset_eq_degree, hreg z] at hc
  let Et := (sphere G u s).sym2.filter fun e : Sym2 V ↦ ¬ e.IsDiag ∧ e ∈ G.edgeFinset
  have hcyc : vertexCycleCount G (2 * s + 1) u = #Et := by
    simpa [sphere, Et] using odd_vertexCycleCount_eq_card_midEdges hs hg u
  have hEt : 2 * #Et = ∑ z ∈ sphere G u s, #(G.neighborFinset z ∩ sphere G u s) := by
    rw [two_mul_card_sym2_filter, Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [← Finset.card_filter]; congr 1; ext b
    simp only [Finset.mem_filter, Finset.mem_inter, mem_neighborFinset, mem_edgeFinset, mem_edgeSet]
    exact ⟨fun ⟨hb, _, hadj⟩ ↦ ⟨hadj, hb⟩, fun ⟨hadj, hb⟩ ↦ ⟨hb, hadj.ne, hadj⟩⟩
  have h2nc : 2 * nc k (2 * s + 1) = (k - 1) * #(sphere G u s) := by
    rw [two_mul_nc k (by omega), show (2 * s + 1) / 2 = s by omega, hS_card]
    conv_lhs => rw [show s = (s - 1) + 1 by omega, pow_succ']
    ring
  have hsum : ∑ z ∈ sphere G u s, ((k - 1) - #(G.neighborFinset z ∩ sphere G u s)) +
      ∑ z ∈ sphere G u s, #(G.neighborFinset z ∩ sphere G u s) = (k - 1) * #(sphere G u s) := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun z hz ↦ Nat.sub_add_cancel (hle z hz),
      Finset.sum_const, smul_eq_mul, mul_comm]
  have hcnt := hG.vertexCycleCount_eq u; exact ⟨hle, by omega⟩

private lemma odd_bw_cut_card {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {n k s eps : ℕ} (hs : 1 ≤ s) (heps_lt : eps < nc k (2 * s + 1))
    (hG : IsVGRWith G n k (2 * s + 1) (nc k (2 * s + 1) - eps)) (u₀ : V) :
    let B := (Finset.range (s + 1)).biUnion (sphere G u₀)
    #(cutEdges G B (Finset.univ \ B)) = 2 * eps := by
  intro B; classical
  have hreg := hG.isRegularOfDegree; have heg := hG.egirth_eq
  rw [card_cutEdges G Finset.disjoint_sdiff, ← (sum_sphere_deficit_eq_two_eps hs heps_lt hG u₀).2]
  have hnb_in := (sphere_structure hs le_rfl hreg heg u₀).2.2.1
  have hsub : sphere G u₀ s ⊆ B :=
    Finset.subset_biUnion_of_mem (sphere G u₀) (Finset.mem_range.mpr (by omega))
  rw [← Finset.sum_subset hsub fun z hzB hzs ↦ by
    obtain ⟨m, hm, hzm⟩ := Finset.mem_biUnion.mp hzB
    have hms := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) fun h ↦ hzs (h ▸ hzm)
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro w hw
    obtain ⟨j, hj, hwj⟩ := Finset.mem_biUnion.mp (hnb_in m hms z
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_sphere.mp hzm⟩) (Finset.mem_inter.mp hw).1)
    exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hw).2).2
      (Finset.mem_biUnion.mpr ⟨j, hj, mem_sphere.mpr (Finset.mem_filter.mp hwj).2⟩)]
  refine Finset.sum_congr rfl fun z hz ↦ ?_; have hpar := parAt_spec hs le_rfl hreg heg hz
  have hnb_B : G.neighborFinset z ∩ B =
      insert (parAt G u₀ z) (G.neighborFinset z ∩ sphere G u₀ s) := by
    ext w; simp only [Finset.mem_inter, Finset.mem_insert]
    refine ⟨fun ⟨hw, hwB⟩ ↦ ?_, fun h ↦ h.elim (fun heq ↦ ⟨heq ▸ (mem_neighborFinset G z _).mpr
      hpar.2.1, heq ▸ Finset.mem_biUnion.mpr ⟨s - 1, Finset.mem_range.mpr (by omega), hpar.1⟩⟩)
      fun ⟨hw, hws⟩ ↦ ⟨hw, hsub hws⟩⟩
    obtain ⟨m, hm, hwm⟩ := Finset.mem_biUnion.mp hwB
    exact (eq_or_lt_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))).elim
      (fun h ↦ .inr ⟨hw, h ▸ hwm⟩) fun hlt ↦ .inl (hpar.2.2 w ((mem_neighborFinset G z w).mp hw)
        (by rw [mem_sphere.mp hwm]; exact Nat.cast_lt.mpr hlt))
  have hnot : parAt G u₀ z ∉ G.neighborFinset z ∩ sphere G u₀ s := fun h ↦ by
    have := sphere_edist_eq hpar.1 (Finset.mem_inter.mp h).2; omega
  have hpart : #(G.neighborFinset z ∩ B) + #(G.neighborFinset z ∩ (Finset.univ \ B)) = k := by
    rw [← Finset.card_union_of_disjoint (Disjoint.mono Finset.inter_subset_right
      Finset.inter_subset_right Finset.disjoint_sdiff), ← Finset.inter_union_distrib_left,
      Finset.union_sdiff_of_subset (Finset.subset_univ B), Finset.inter_univ,
      card_neighborFinset_eq_degree, hreg z]
  rw [hnb_B, Finset.card_insert_of_notMem hnot] at hpart; omega

private lemma clean_desc_subset_color {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k s m₀ : ℕ} (hm₀ : 1 ≤ m₀) (hm₀s : m₀ ≤ s) (hreg : G.IsRegularOfDegree k)
    (heg : G.egirth = ((2 * s + 1 : ℕ) : ℕ∞)) {v a : V} {B C : Finset V}
    (hC : C = Finset.univ \ B ∨ C = B) (hparC : parAt G v a ∈ C)
    (hclean : ∀ z ∈ (Finset.Icc m₀ s).biUnion (desc G v m₀ a),
      s(z, parAt G v z) ∉ cutEdges G B (Finset.univ \ B)) : desc G v m₀ a s ⊆ C := by
  have hstep {x y : V} (hadj : G.Adj x y) (hnot : s(x, y) ∉ cutEdges G B (Finset.univ \ B))
      (hyC : y ∈ C) : x ∈ C := by
    rcases hC with rfl | rfl <;> by_contra hxC
    · exact hnot (mem_cutEdges.mpr ⟨hadj, x,
        by by_contra hxB; exact hxC (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxB⟩), y, hyC, rfl⟩)
    · exact hnot (mem_cutEdges.mpr ⟨hadj, y, hyC, x,
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxC⟩, Sym2.eq_swap⟩)
  have hgo : ∀ d, m₀ + d ≤ s → ∀ z ∈ desc G v m₀ a (m₀ + d), z ∈ C := fun d ↦ by
    induction d with
    | zero =>
      intro _ z hz; obtain ⟨hzS, hiter⟩ := mem_desc.mp hz; have hza : z = a := by simpa using hiter
      subst hza; exact hstep (parAt_spec hm₀ (by omega) hreg heg hzS).2.1
        (hclean z (Finset.mem_biUnion.mpr ⟨m₀, Finset.mem_Icc.mpr ⟨le_rfl, hm₀s⟩, hz⟩)) hparC
    | succ d ih =>
      intro hds z hz; obtain ⟨hzS, hiter⟩ := mem_desc.mp hz
      have hp := parAt_spec (m := m₀ + (d + 1)) (by omega) (by omega) hreg heg hzS
      refine hstep hp.2.1 (hclean z (Finset.mem_biUnion.mpr
        ⟨m₀ + (d + 1), Finset.mem_Icc.mpr ⟨by omega, hds⟩, hz⟩)) (ih (by omega) _ (mem_desc.mpr
          ⟨by simpa [Nat.add_assoc] using hp.1, ?_⟩))
      rw [show m₀ + (d + 1) - m₀ = d + 1 by omega, Function.iterate_succ_apply] at hiter
      simpa [Nat.add_sub_cancel_left] using hiter
  exact fun z hz ↦ hgo (s - m₀) (by omega) z (by rwa [Nat.add_sub_cancel' hm₀s])

/-- Graph-level Theorem 10: for `k ≥ 3`, odd girth `2 * s + 1 ≥ 7`, and `0 < eps ≤ (k - 1) / 2`,
no finite graph is `vgr(n, k, 2 * s + 1, nc k (2 * s + 1) - eps)`. -/
theorem not_isVGRWith_odd_near_nc {V : Type*} [Fintype V] (G : SimpleGraph V) {n k s eps : ℕ}
    (hk : 3 ≤ k) (hg : 7 ≤ 2 * s + 1) (heps0 : 0 < eps) (heps : eps ≤ (k - 1) / 2) :
    ¬ IsVGRWith G n k (2 * s + 1) (nc k (2 * s + 1) - eps) := by
  intro hG; classical
  have hs3 : 3 ≤ s := (by omega); have heps_lt := eps_lt_nc_odd hk hs3 heps
  have hreg := hG.isRegularOfDegree; have heg := hG.egirth_eq; obtain ⟨u₀⟩ := hG.nonempty
  let B := (Finset.range (s + 1)).biUnion (sphere G u₀); let W := Finset.univ \ B
  let E_bw := cutEdges G B W
  have hE_bw_card : #E_bw = 2 * eps := odd_bw_cut_card (by omega) heps_lt hG u₀
  obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp (by omega : 0 < #E_bw)
  obtain ⟨hvw₁, v, hvB, w₁, hw₁W, rfl⟩ := mem_cutEdges.mp he₀
  let S := sphere G v; let e_par : V → Sym2 V := fun z ↦ s(z, parAt G v z)
  have hw₁S1 : w₁ ∈ S 1 := mem_sphere.mpr (edist_eq_one_iff_adj.mpr hvw₁)
  have hpar_w₁ : parAt G v w₁ = v :=
    ((parAt_spec (m := 1) le_rfl (by omega) hreg heg hw₁S1).2.2 v hvw₁.symm (by simp)).symm
  let U_all := (G.neighborFinset w₁).erase v; let B_all := (G.neighborFinset v).erase w₁
  have hU_child : ∀ u' ∈ U_all, u' ∈ S 2 ∧ parAt G v u' = w₁ := fun u' hu' ↦ by
    have hch := out_children_eq_erase_parAt (m := 1) le_rfl (by omega) hreg heg hw₁S1
    rw [hpar_w₁] at hch; rw [show U_all = (G.neighborFinset w₁).erase v from rfl, ← hch] at hu'
    obtain ⟨hadj, hu'S2⟩ := Finset.mem_inter.mp hu'
    exact ⟨hu'S2, ((parAt_spec (m := 2) (by omega) (by omega) hreg heg hu'S2).2.2 w₁
      ((mem_neighborFinset G w₁ u').mp hadj).symm
      (by rw [mem_sphere.mp hw₁S1]; exact Nat.cast_lt.mpr (by omega))).symm⟩
  let Sub := desc G v 2; let T_sub := fun u' ↦ (Finset.Icc 2 s).biUnion (Sub u')
  let Br := desc G v 1; let T_br := fun w ↦ (Finset.Icc 1 s).biUnion (Br w)
  have hSub_br : ∀ u' ∈ U_all, ∀ m, 2 ≤ m → m ≤ s → Sub u' m ⊆ Br w₁ m := fun u' hu' m hm2 _ z hz ↦
    mem_desc.mpr ⟨(mem_desc.mp hz).1, by
      rw [show m - 1 = (m - 2) + 1 by omega, Function.iterate_succ_apply', (mem_desc.mp hz).2,
        (hU_child u' hu').2]⟩
  let U_clean := U_all.filter fun u' ↦ ∀ z ∈ T_sub u', e_par z ∉ E_bw
  let B_clean := B_all.filter fun w ↦ ∀ z ∈ T_br w, e_par z ∉ E_bw
  let U_dirty := U_all \ U_clean; let B_dirty := B_all \ B_clean
  let r := #U_dirty; let q := #B_dirty; let b := #B_clean
  have hpart_nb {x y : V} (hxy : G.Adj x y) (P : V → Prop) [DecidablePred P] :
      #(((G.neighborFinset x).erase y).filter P) +
        #(((G.neighborFinset x).erase y) \ ((G.neighborFinset x).erase y).filter P) = k - 1 := by
    rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff,
      Finset.union_sdiff_of_subset (Finset.filter_subset _ _),
      Finset.card_erase_of_mem ((mem_neighborFinset G x y).mpr hxy),
      card_neighborFinset_eq_degree, hreg x]
  have hr_add : #U_clean + r = k - 1 := hpart_nb hvw₁.symm _
  have hq_add : b + q = k - 1 := hpart_nb hvw₁ _
  let W_leaves := U_clean.biUnion fun u' ↦ Sub u' s; let B_leaves := B_clean.biUnion fun w ↦ Br w s
  have hW_leaves_W : W_leaves ⊆ W := fun x hx ↦
    let ⟨u', hu', hxu'⟩ := Finset.mem_biUnion.mp hx; let ⟨hu'U, hcl⟩ := Finset.mem_filter.mp hu'
    clean_desc_subset_color (by omega) (by omega) hreg heg (.inl rfl)
      ((hU_child u' hu'U).2.symm ▸ hw₁W) hcl hxu'
  have hB_leaves_B : B_leaves ⊆ B := fun y hy ↦ by
    obtain ⟨w, hw, hyw⟩ := Finset.mem_biUnion.mp hy; obtain ⟨hwB, hcl⟩ := Finset.mem_filter.mp hw
    have hvw : G.Adj v w := (mem_neighborFinset G v w).mp (Finset.mem_erase.mp hwB).2
    have hwS1 : w ∈ S 1 := mem_sphere.mpr (edist_eq_one_iff_adj.mpr hvw)
    exact clean_desc_subset_color le_rfl (by omega) hreg heg (.inr rfl)
      (((parAt_spec (m := 1) le_rfl (by omega) hreg heg hwS1).2.2 v hvw.symm (by simp)) ▸ hvB)
      hcl hyw
  have hW_leaves_card : #W_leaves = #U_clean * (k - 1) ^ (s - 2) := by
    rw [Finset.card_biUnion fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h1 h2 ↦
        hne ((mem_desc.mp h1).2.symm.trans (mem_desc.mp h2).2),
      Finset.sum_congr rfl fun u' hu' ↦ card_desc (by omega) le_rfl hreg heg
        (hU_child u' (Finset.mem_filter.mp hu').1).1 s (by omega) le_rfl,
      Finset.sum_const, smul_eq_mul]
  let E_bw_cross := cutEdges G W_leaves B_leaves
  let Z_bw := ((Finset.Icc 1 s).biUnion S).filter fun z ↦ e_par z ∈ E_bw
  have hdirty_card {m₀ : ℕ} (hm₀ : 1 ≤ m₀) (A : Finset V) :
      let C := A.filter fun a ↦ ∀ z ∈ (Finset.Icc m₀ s).biUnion (desc G v m₀ a), e_par z ∉ E_bw
      #(A \ C) ≤ #(((A \ C).biUnion fun a ↦ (Finset.Icc m₀ s).biUnion (desc G v m₀ a)) ∩ Z_bw) := by
    intro C; rw [Finset.biUnion_inter, Finset.card_biUnion fun _ _ _ _ hne ↦
      Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left
        (Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
          obtain ⟨_, _, hz1⟩ := Finset.mem_biUnion.mp h1
          obtain ⟨_, _, hz2⟩ := Finset.mem_biUnion.mp h2
          obtain rfl := sphere_edist_eq (mem_desc.mp hz1).1 (mem_desc.mp hz2).1
          exact hne ((mem_desc.mp hz1).2.symm.trans (mem_desc.mp hz2).2))]
    refine (show #(A \ C) = ∑ _ ∈ A \ C, 1 by simp).trans_le (Finset.sum_le_sum fun a ha ↦ ?_)
    obtain ⟨ha1, ha2⟩ := Finset.mem_sdiff.mp ha
    have hex : ∃ z ∈ (Finset.Icc m₀ s).biUnion (desc G v m₀ a), e_par z ∈ E_bw := by
      by_contra h; push Not at h; exact ha2 (Finset.mem_filter.mpr ⟨ha1, h⟩)
    obtain ⟨z, hzT, hze⟩ := hex; obtain ⟨m, hm, hzm⟩ := Finset.mem_biUnion.mp hzT
    exact Finset.card_pos.mpr ⟨z, Finset.mem_inter.mpr ⟨hzT, Finset.mem_filter.mpr
      ⟨Finset.mem_biUnion.mpr ⟨m, Finset.mem_Icc.mpr
        ⟨by have := (Finset.mem_Icc.mp hm).1; omega, (Finset.mem_Icc.mp hm).2⟩,
        (mem_desc.mp hzm).1⟩, hze⟩⟩⟩
  have hZ_card : 1 + r + q ≤ #Z_bw := by
    let D_sub := U_dirty.biUnion T_sub; let D_br := B_dirty.biUnion T_br
    have hdisj_ub : Disjoint D_sub D_br := Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
      obtain ⟨u', hu', hzu'⟩ := Finset.mem_biUnion.mp h1
      obtain ⟨w, hw, hzw⟩ := Finset.mem_biUnion.mp h2
      obtain ⟨m₁, hm₁, hz1⟩ := Finset.mem_biUnion.mp hzu'
      obtain ⟨_, _, hz2⟩ := Finset.mem_biUnion.mp hzw
      obtain rfl := sphere_edist_eq (mem_desc.mp hz1).1 (mem_desc.mp hz2).1
      exact (Finset.mem_erase.mp (Finset.mem_sdiff.mp hw).1).1 ((mem_desc.mp hz2).2.symm.trans
        (mem_desc.mp (hSub_br u' (Finset.mem_sdiff.mp hu').1 m₁ (Finset.mem_Icc.mp hm₁).1
          (Finset.mem_Icc.mp hm₁).2 hz1)).2)
    have hw₁_not : w₁ ∉ (D_sub ∪ D_br) ∩ Z_bw := fun h ↦ by
      rcases Finset.mem_union.mp (Finset.mem_inter.mp h).1 with h1 | h2
      · obtain ⟨_, _, hzm⟩ := Finset.mem_biUnion.mp h1
        obtain ⟨m, hm, hz⟩ := Finset.mem_biUnion.mp hzm
        have := sphere_edist_eq hw₁S1 (mem_desc.mp hz).1; have := (Finset.mem_Icc.mp hm).1; omega
      · obtain ⟨w, hw, hzm⟩ := Finset.mem_biUnion.mp h2
        obtain ⟨_, _, hz⟩ := Finset.mem_biUnion.mp hzm
        obtain rfl := sphere_edist_eq hw₁S1 (mem_desc.mp hz).1
        exact (Finset.mem_erase.mp (Finset.mem_sdiff.mp hw).1).1
          (by simpa using (mem_desc.mp hz).2 : w₁ = w).symm
    have hc := Finset.card_le_card (show insert w₁ ((D_sub ∪ D_br) ∩ Z_bw) ⊆ Z_bw from
      Finset.insert_subset (Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr
        ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, hw₁S1⟩,
        by simpa [e_par, hpar_w₁, Sym2.eq_swap] using he₀⟩) Finset.inter_subset_right)
    rw [Finset.card_insert_of_notMem hw₁_not, Finset.union_inter_distrib_right,
      Finset.card_union_of_disjoint
        (Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left hdisj_ub)] at hc
    have hr_le : r ≤ #(D_sub ∩ Z_bw) := hdirty_card (by omega) U_all
    have hq_le : q ≤ #(D_br ∩ Z_bw) := hdirty_card le_rfl B_all
    omega
  have hbudget : 1 + r + q + #E_bw_cross ≤ 2 * eps := by
    have he_inj : Set.InjOn e_par Z_bw := fun z₁ hz₁ z₂ hz₂ heq ↦ by
      obtain ⟨m₁, hm₁, hz₁m⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hz₁).1
      obtain ⟨m₂, hm₂, hz₂m⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hz₂).1
      obtain ⟨hm₁1, hm₁s⟩ := Finset.mem_Icc.mp hm₁; obtain ⟨hm₂1, hm₂s⟩ := Finset.mem_Icc.mp hm₂
      refine (Sym2.eq_iff.mp heq).elim And.left fun ⟨h1, h2⟩ ↦ False.elim ?_
      have := sphere_edist_eq hz₁m (h1 ▸ (parAt_spec hm₂1 (by omega) hreg heg hz₂m).1)
      have := sphere_edist_eq (parAt_spec hm₁1 (by omega) hreg heg hz₁m).1 (h2 ▸ hz₂m); omega
    have hdisj_ec : Disjoint (Z_bw.image e_par) E_bw_cross :=
      Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
        obtain ⟨z, hzZ, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨m, hm, hzm⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hzZ).1
        obtain ⟨hm1, hms⟩ := Finset.mem_Icc.mp hm
        have hpar_ed := (parAt_spec hm1 (by omega) hreg heg hzm).1
        obtain ⟨_, x, hx, y, hy, heq⟩ := mem_cutEdges.mp h2
        have hxS : x ∈ S s := let ⟨_, _, h⟩ := Finset.mem_biUnion.mp hx; (mem_desc.mp h).1
        have hyS : y ∈ S s := let ⟨_, _, h⟩ := Finset.mem_biUnion.mp hy; (mem_desc.mp h).1
        have hmem_par : parAt G v z ∈ s(x, y) := by rw [← heq]; exact Sym2.mem_mk_right _ _
        rcases Sym2.mem_iff.mp hmem_par with hpx | hpy
        · have := sphere_edist_eq hpar_ed (hpx ▸ hxS); omega
        · have := sphere_edist_eq hpar_ed (hpy ▸ hyS); omega
    have hc := Finset.card_le_card (show Z_bw.image e_par ∪ E_bw_cross ⊆ E_bw from
      Finset.union_subset (fun _ he ↦ by
        obtain ⟨_, hz, rfl⟩ := Finset.mem_image.mp he; exact (Finset.mem_filter.mp hz).2)
      fun _ he ↦ by
        obtain ⟨hadj, x, hx, y, hy, rfl⟩ := mem_cutEdges.mp he
        exact mem_cutEdges.mpr ⟨hadj, y, hB_leaves_B hy, x, hW_leaves_W hx, Sym2.eq_swap⟩)
    rw [Finset.card_union_of_disjoint hdisj_ec, Finset.card_image_of_injOn he_inj,
      hE_bw_card] at hc
    omega
  have hx_bound : ∀ x ∈ W_leaves,
      #(G.neighborFinset x ∩ S s) ≤ q + #(G.neighborFinset x ∩ B_leaves) := by
    intro x hx; obtain ⟨u', hu', hxu'⟩ := Finset.mem_biUnion.mp hx
    have hxBr : x ∈ Br w₁ s := hSub_br u' (Finset.mem_filter.mp hu').1 s (by omega) le_rfl hxu'
    have hsub : G.neighborFinset x ∩ S s ⊆
        (B_dirty.biUnion fun w ↦ G.neighborFinset x ∩ Br w s) ∪
          (G.neighborFinset x ∩ B_leaves) := by
      intro y hy; obtain ⟨hxy, hyS⟩ := Finset.mem_inter.mp hy
      have hwS1 : (parAt G v)^[s - 1] y ∈ S 1 := by
        simpa [show s - (s - 1) = 1 by omega] using
          parAt_iter_mem le_rfl hreg heg le_rfl hyS (by omega : s - 1 ≤ s)
      have hyBr : y ∈ Br ((parAt G v)^[s - 1] y) s := mem_desc.mpr ⟨hyS, rfl⟩
      by_cases hw1 : (parAt G v)^[s - 1] y = w₁
      · exfalso
        obtain ⟨qx, hxl, _, _⟩ := exists_walk_of_mem_desc le_rfl hreg heg (by omega) le_rfl hxBr
        obtain ⟨qy, hyl, _, _⟩ :=
          exists_walk_of_mem_desc le_rfl hreg heg (by omega) le_rfl (hw1 ▸ hyBr)
        let c := qx.append (Walk.cons ((mem_neighborFinset G x y).mp hxy) qy.reverse)
        have hclen : c.length = 2 * s - 1 := by
          simp only [c, Walk.length_append, Walk.length_cons, Walk.length_reverse, hxl, hyl]; omega
        obtain ⟨_, c₀, hc₀, _, hcle, _⟩ := c.exists_isCycle_odd_length_le ⟨s - 1, by omega⟩
        exact not_lt_of_ge (Nat.cast_le.mp (heg ▸ hc₀.egirth_le_length)) (by omega)
      · have hwBall : (parAt G v)^[s - 1] y ∈ B_all := Finset.mem_erase.mpr
          ⟨hw1, (mem_neighborFinset G v _).mpr (edist_eq_one_iff_adj.mp (mem_sphere.mp hwS1))⟩
        by_cases hwc : (parAt G v)^[s - 1] y ∈ B_clean
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr
            ⟨hxy, Finset.mem_biUnion.mpr ⟨_, hwc, hyBr⟩⟩)
        · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
            ⟨_, Finset.mem_sdiff.mpr ⟨hwBall, hwc⟩, Finset.mem_inter.mpr ⟨hxy, hyBr⟩⟩)
    calc #(G.neighborFinset x ∩ S s)
        ≤ (∑ w ∈ B_dirty, #(G.neighborFinset x ∩ Br w s)) + #(G.neighborFinset x ∩ B_leaves) :=
          (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
            (Nat.add_le_add_right Finset.card_biUnion_le _))
      _ ≤ (∑ _ ∈ B_dirty, 1) + #(G.neighborFinset x ∩ B_leaves) :=
          Nat.add_le_add_right (Finset.sum_le_sum fun w hw ↦
            card_inter_desc_le_one (by omega) (by omega) hreg heg fun j hj y hy hxj ↦ by
              have hje := sphere_edist_eq (hxj ▸ (mem_desc.mp hxBr).1)
                (parAt_iter_mem le_rfl hreg heg le_rfl (mem_desc.mp hy).1 (by omega : j ≤ s))
              obtain rfl : j = 0 := by omega
              simp only [Function.iterate_zero, id_eq] at hxj
              exact (Finset.mem_erase.mp (Finset.mem_sdiff.mp hw).1).1
                ((mem_desc.mp hy).2.symm.trans (hxj ▸ (mem_desc.mp hxBr).2))) _
      _ = q + #(G.neighborFinset x ∩ B_leaves) := by simp [q]
  have hW_sub_S : W_leaves ⊆ S s := fun _ hx ↦
    let ⟨_, _, h⟩ := Finset.mem_biUnion.mp hx; (mem_desc.mp h).1
  have hdef_v := sum_sphere_deficit_eq_two_eps (by omega : 1 ≤ s) heps_lt hG v
  have hsum_ineq : b * #W_leaves ≤ 2 * eps + #E_bw_cross := by
    calc b * #W_leaves = ∑ _ ∈ W_leaves, b := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ x ∈ W_leaves,
            (((k - 1) - #(G.neighborFinset x ∩ S s)) + #(G.neighborFinset x ∩ B_leaves)) :=
          Finset.sum_le_sum fun x hx ↦ by
            have := hx_bound x hx; have := hdef_v.1 x (hW_sub_S hx); omega
      _ = (∑ x ∈ W_leaves, ((k - 1) - #(G.neighborFinset x ∩ S s))) + #E_bw_cross := by
          rw [Finset.sum_add_distrib,
            card_cutEdges G (Disjoint.mono hW_leaves_W hB_leaves_B Finset.disjoint_sdiff.symm)]
      _ ≤ 2 * eps + #E_bw_cross := Nat.add_le_add_right
          ((Finset.sum_le_sum_of_subset hW_sub_S).trans_eq hdef_v.2) _
  set c := #E_bw_cross; set Y := #U_clean
  have hbY : (k - 1) + c ≤ b * Y := by
    have : b * Y + 1 = (b - 1) * (Y - 1) + b + Y := by
      zify [show 1 ≤ b by omega, show 1 ≤ Y by omega]; ring
    omega
  have hpow2 : 2 ≤ (k - 1) ^ (s - 2) := (by omega : 2 ≤ k - 1).trans
    ((pow_one _).symm.trans_le (Nat.pow_le_pow_right (by omega) (by omega)))
  have hlow : 2 * ((k - 1) + c) ≤ b * #W_leaves := by
    rw [hW_leaves_card, ← mul_assoc, mul_comm 2]; exact Nat.mul_le_mul hbY hpow2
  omega

/-- Theorem 10: for `k ≥ 3`, odd girth `2 * s + 1 ≥ 7`, and
`0 < eps ≤ (k - 1) / 2`, no `vgr(n, k, 2 * s + 1, nc k (2 * s + 1) - eps)`-graph exists. -/
theorem thm10_nonexist_odd {k s eps : ℕ} (hk : 3 ≤ k) (hg : 7 ≤ 2 * s + 1) (heps0 : 0 < eps)
    (heps : eps ≤ (k - 1) / 2) (n : ℕ) : ¬ ExistsVGR n k (2 * s + 1) (nc k (2 * s + 1) - eps) :=
  fun ⟨G, hG⟩ ↦ not_isVGRWith_odd_near_nc G hk hg heps0 heps hG

/-- Minimum-order corollary of Theorem 10: `vgrMinOrder k (2 * s + 1) (nc k (2 * s + 1) - eps) = ⊤`
whenever `k ≥ 3`, `2 * s + 1 ≥ 7`, and `0 < eps ≤ (k - 1) / 2`. -/
theorem vgrMinOrder_eq_top_of_odd_near_nc {k s eps : ℕ} (hk : 3 ≤ k) (hg : 7 ≤ 2 * s + 1)
    (heps0 : 0 < eps) (heps : eps ≤ (k - 1) / 2) :
    vgrMinOrder k (2 * s + 1) (nc k (2 * s + 1) - eps) = ⊤ :=
  vgrMinOrder_eq_top_iff.mpr (thm10_nonexist_odd hk hg heps0 heps)

/-- Graph-level Theorem 11: for `k ≥ 3`, even girth `2 * s ≥ 4`, and `0 < eps < k - 1`,
no finite graph is `vgr(n, k, 2 * s, nc k (2 * s) - eps)`. -/
theorem not_isVGRWith_even_near_nc {V : Type*} [Fintype V] (G : SimpleGraph V) {n k s eps : ℕ}
    (hk : 3 ≤ k) (hg : 4 ≤ 2 * s) (heps0 : 0 < eps) (heps : eps < k - 1) :
    ¬ IsVGRWith G n k (2 * s) (nc k (2 * s) - eps) := by
  intro hG; classical
  have hs2 : 2 ≤ s := (by omega); have heps_lt := eps_lt_nc_even hk hs2 heps
  have hreg := hG.isRegularOfDegree; have heg := hG.egirth_eq; obtain ⟨u₁⟩ := hG.nonempty
  obtain ⟨u₂, hu₂_nb⟩ := Finset.card_pos.mp
    (by rw [card_neighborFinset_eq_degree, hreg u₁]; omega : 0 < #(G.neighborFinset u₁))
  let S := sphere G u₁; let Br : V → Finset V := fun u' ↦ desc G u₁ 1 u' (s - 1)
  have hout_deg : ∀ a ∈ S (s - 1), #(G.neighborFinset a ∩ S s) = k - 1 := fun a ha ↦ by
    have hch := out_children_eq_erase_parAt (m := s - 1) (by omega) (by omega) hreg heg ha
    rw [show s - 1 + 1 = s by omega] at hch
    rw [hch, Finset.card_erase_of_mem ((mem_neighborFinset G a _).mpr
      (parAt_spec (m := s - 1) (by omega) (by omega) hreg heg ha).2.1),
      card_neighborFinset_eq_degree, hreg a]
  have hbranch_le_one : ∀ w ∈ S s, ∀ u' : V, #(G.neighborFinset w ∩ Br u') ≤ 1 := fun w hw u' ↦
    card_inter_desc_le_one (by omega) (by omega) hreg heg fun j hj a ha hwj ↦ by
      have := sphere_edist_eq (hwj ▸ hw)
        (parAt_iter_mem (t := s - 1) (by omega) hreg heg le_rfl (mem_desc.mp ha).1 (by omega))
      omega
  let B₂ := Br u₂; let D₁ := S (s - 1) \ B₂
  let D₂ := B₂.biUnion fun a ↦ G.neighborFinset a ∩ S s; let M := S s \ D₂
  have hB₂_card : #B₂ = (k - 1) ^ (s - 2) := by
    simpa [B₂, Br, show s - 1 - 1 = s - 2 by omega] using card_desc (t := s - 1) le_rfl (by omega)
      hreg heg (mem_sphere.mpr (edist_eq_one_iff_adj.mpr ((mem_neighborFinset G u₁ u₂).mp hu₂_nb)))
      (s - 1) (by omega) le_rfl
  have hD₂_sub : D₂ ⊆ S s := fun _ hw ↦
    let ⟨_, _, h⟩ := Finset.mem_biUnion.mp hw; (Finset.mem_inter.mp h).2
  have hD₁₂_cards : #D₁ = (k - 1) ^ (s - 1) ∧ #D₂ = (k - 1) ^ (s - 1) := by
    have hS_card : #(S (s - 1)) = k * (k - 1) ^ (s - 2) := by
      simpa [S, sphere, show s - 1 - 1 = s - 2 by omega] using
        (sphere_structure (t := s - 1) (by omega) (by omega) hreg heg u₁).2.1 (s - 1)
          (by omega) le_rfl
    refine ⟨?_, ?_⟩
    · rw [Finset.card_sdiff_of_subset fun a ha ↦ (mem_desc.mp ha).1, hS_card, hB₂_card,
        show (k - 1) ^ (s - 1) = (k - 1) * (k - 1) ^ (s - 2) by
          rw [show s - 1 = (s - 2) + 1 by omega, pow_succ'], Nat.sub_mul, one_mul]
    · rw [Finset.card_biUnion fun a₁ ha₁ a₂ ha₂ hne ↦ Finset.disjoint_left.mpr fun w h1 h2 ↦
          hne (Finset.card_le_one.mp (hbranch_le_one w (Finset.mem_inter.mp h1).2 u₂) a₁
            (Finset.mem_inter.mpr ⟨(mem_neighborFinset G w a₁).mpr
              ((mem_neighborFinset G a₁ w).mp (Finset.mem_inter.mp h1).1).symm, ha₁⟩) a₂
            (Finset.mem_inter.mpr ⟨(mem_neighborFinset G w a₂).mpr
              ((mem_neighborFinset G a₂ w).mp (Finset.mem_inter.mp h2).1).symm, ha₂⟩)),
        Finset.sum_congr rfl fun a ha ↦ hout_deg a (mem_desc.mp ha).1,
        Finset.sum_const, smul_eq_mul, hB₂_card, mul_comm, ← pow_succ',
        show s - 2 + 1 = s - 1 by omega]
  let y : V → ℕ := fun w ↦ #(G.neighborFinset w ∩ D₁)
  have hy_le : ∀ w ∈ S s, y w ≤ k - 1 := fun w hw ↦ by
    have hsub : G.neighborFinset w ∩ D₁ ⊆
        ((G.neighborFinset u₁).erase u₂).biUnion fun u' ↦ G.neighborFinset w ∩ Br u' := by
      intro a ha; obtain ⟨hwa, haD₁⟩ := Finset.mem_inter.mp ha
      obtain ⟨haS, haNotB₂⟩ := Finset.mem_sdiff.mp haD₁
      have hu'S1 : (parAt G u₁)^[s - 2] a ∈ S 1 := by
        simpa [show s - 1 - (s - 2) = 1 by omega] using
          parAt_iter_mem (t := s - 1) (by omega) hreg heg le_rfl haS (by omega : s - 2 ≤ s - 1)
      refine Finset.mem_biUnion.mpr ⟨(parAt G u₁)^[s - 2] a, Finset.mem_erase.mpr ⟨fun heq ↦
        haNotB₂ (mem_desc.mpr ⟨haS, by simpa [show s - 1 - 1 = s - 2 by omega] using heq⟩),
        (mem_neighborFinset G u₁ _).mpr (edist_eq_one_iff_adj.mp (mem_sphere.mp hu'S1))⟩,
        Finset.mem_inter.mpr ⟨hwa, mem_desc.mpr ⟨haS, by simp [show s - 1 - 1 = s - 2 by omega]⟩⟩⟩
    calc y w ≤ ∑ u' ∈ (G.neighborFinset u₁).erase u₂, #(G.neighborFinset w ∩ Br u') :=
          (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ (G.neighborFinset u₁).erase u₂, 1 :=
          Finset.sum_le_sum fun u' _ ↦ hbranch_le_one w hw u'
      _ = k - 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem hu₂_nb,
                        card_neighborFinset_eq_degree, hreg u₁]
  have hdeg : ∀ w, (w ∈ D₂ → #(G.neighborFinset w ∩ S (s - 1)) = 1 + y w) ∧
      (w ∈ M → #(G.neighborFinset w ∩ S (s - 1)) = y w) := fun w ↦ by
    rw [← Finset.union_sdiff_of_subset (s := B₂) (t := S (s - 1)) fun a ha ↦ (mem_desc.mp ha).1,
      Finset.inter_union_distrib_left, Finset.card_union_of_disjoint
        (Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right Finset.disjoint_sdiff)]
    refine ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
    · obtain ⟨a, haB₂, hwa⟩ := Finset.mem_biUnion.mp hw
      rw [le_antisymm (hbranch_le_one w (hD₂_sub hw) u₂) (Finset.card_pos.mpr
        ⟨a, Finset.mem_inter.mpr ⟨(mem_neighborFinset G w a).mpr
          ((mem_neighborFinset G a w).mp (Finset.mem_inter.mp hwa).1).symm, haB₂⟩⟩)]
    · obtain ⟨hwS, hwNotD₂⟩ := Finset.mem_sdiff.mp hw
      rw [Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun a ha ↦
        hwNotD₂ (Finset.mem_biUnion.mpr ⟨a, (Finset.mem_inter.mp ha).2, Finset.mem_inter.mpr
          ⟨(mem_neighborFinset G a w).mpr
            ((mem_neighborFinset G w a).mp (Finset.mem_inter.mp ha).1).symm, hwS⟩⟩)), zero_add]
  have hS_split : S s = D₂ ∪ M := (Finset.union_sdiff_of_subset hD₂_sub).symm
  let d : V → ℕ := fun w ↦ (k - 1) - y w; let m : ℕ := ∑ w ∈ D₂, d w
  have hm_eq : m = ∑ w ∈ M, y w := by
    have h1 : m + ∑ w ∈ D₂, y w = (k - 1) ^ s := by
      rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun w hw ↦
        Nat.sub_add_cancel (hy_le w (hD₂_sub hw)), Finset.sum_const, smul_eq_mul, hD₁₂_cards.2,
        mul_comm, ← pow_succ', show s - 1 + 1 = s by omega]
    have h2 : ∑ w ∈ D₂, y w + ∑ w ∈ M, y w = (k - 1) ^ s := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, ← hS_split,
        show ∑ w ∈ S s, y w = ∑ a ∈ D₁, #(G.neighborFinset a ∩ S s) by
          simp only [y, Finset.inter_comm _ D₁, Finset.inter_comm _ (S s),
            ← Finset.filter_mem_eq_inter, Finset.card_filter, mem_neighborFinset]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by simp [adj_comm],
        Finset.sum_congr rfl fun a ha ↦ hout_deg a (Finset.mem_sdiff.mp ha).1,
        Finset.sum_const, smul_eq_mul, hD₁₂_cards.1, mul_comm, ← pow_succ',
        show s - 1 + 1 = s by omega]
    omega
  have hcyc : 2 * (nc k (2 * s) - eps) =
      ∑ w ∈ D₂, (1 + y w) * y w + ∑ w ∈ M, y w * (y w - 1) := by
    have hev := even_cycles_eq_sum_antipodal hs2 heg u₁; rw [hG.vertexCycleCount_eq u₁] at hev
    change 2 * (nc k (2 * s) - eps) = ∑ w ∈ S s,
      #(G.neighborFinset w ∩ S (s - 1)) * (#(G.neighborFinset w ∩ S (s - 1)) - 1) at hev
    rw [hev, hS_split, Finset.sum_union Finset.disjoint_sdiff]
    exact congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun w hw ↦ by rw [(hdeg w).1 hw, Nat.add_sub_cancel_left])
      (Finset.sum_congr rfl fun w hw ↦ by rw [(hdeg w).2 hw])
  have hsum_id : ∑ w ∈ D₂, (1 + y w) * y w +
      ∑ w ∈ D₂, d w * (2 * k - 1 - d w) = 2 * nc k (2 * s) := by
    rw [← Finset.sum_add_distrib, two_mul_nc k (by omega), Nat.mul_div_right s (by decide : 0 < 2),
      show k * (k - 1) ^ s = ∑ _ ∈ D₂, k * (k - 1) by
        rw [Finset.sum_const, smul_eq_mul, hD₁₂_cards.2, mul_left_comm, ← pow_succ,
          show s - 1 + 1 = s by omega]]
    refine Finset.sum_congr rfl fun w hw ↦ ?_; have hyl := hy_le w (hD₂_sub hw); dsimp [d]
    zify [hyl, show 1 ≤ k by omega, show 1 ≤ 2 * k by omega,
      show k - 1 - y w ≤ 2 * k - 1 by omega]; ring
  have hkey_d : 2 * eps + ∑ w ∈ M, y w * (y w - 1) = ∑ w ∈ D₂, d w * (2 * k - 1 - d w) := by
    have := Nat.mul_sub 2 (nc k (2 * s)) eps; omega
  by_cases hm0 : m = 0
  · have : ∑ w ∈ D₂, d w * (2 * k - 1 - d w) = 0 :=
      Finset.sum_eq_zero fun w hw ↦ by rw [Finset.sum_eq_zero_iff.mp hm0 w hw, zero_mul]
    omega
  · by_cases hmk : k - 1 ≤ m
    · have hrhs : m * k ≤ ∑ w ∈ D₂, d w * (2 * k - 1 - d w) := by
        rw [Finset.sum_mul]; exact Finset.sum_le_sum fun w hw ↦
          Nat.mul_le_mul_left _ (by have := hy_le w (hD₂_sub hw); dsimp [d]; omega)
      have hlhs : ∑ w ∈ M, y w * (y w - 1) ≤ m * (k - 2) := by
        rw [hm_eq, Finset.sum_mul]; exact Finset.sum_le_sum fun w hw ↦
          Nat.mul_le_mul_left _ (by have := hy_le w (Finset.mem_sdiff.mp hw).1; omega)
      have : m * k = m * (k - 2) + 2 * m := by zify [show 2 ≤ k by omega]; ring
      omega
    · have hrhs : m * (2 * k - 1 - m) ≤ ∑ w ∈ D₂, d w * (2 * k - 1 - d w) := by
        rw [Finset.sum_mul]; exact Finset.sum_le_sum fun w hw ↦ Nat.mul_le_mul_left _ (by
          have : d w ≤ m := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hw; omega)
      have hlhs : ∑ w ∈ M, y w * (y w - 1) ≤ m * (m - 1) := by
        rw [hm_eq, Finset.sum_mul]; exact Finset.sum_le_sum fun w hw ↦ Nat.mul_le_mul_left _ (by
          have : y w ≤ m := hm_eq ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hw; omega)
      have : m * (2 * k - 1 - m) = m * (m - 1) + 2 * (k - 1) + 2 * ((m - 1) * (k - 1 - m)) := by
        zify [show 1 ≤ m by omega, show m ≤ k - 1 by omega, show 1 ≤ k by omega,
          show 1 ≤ 2 * k by omega, show m ≤ 2 * k - 1 by omega]; ring
      omega

/-- Theorem 11: for `k ≥ 3`, even girth `2 * s ≥ 4`, and
`0 < eps < k - 1`, no `vgr(n, k, 2 * s, nc k (2 * s) - eps)`-graph exists. -/
theorem thm11_nonexist_even {k s eps : ℕ} (hk : 3 ≤ k) (hg : 4 ≤ 2 * s) (heps0 : 0 < eps)
    (heps : eps < k - 1) (n : ℕ) : ¬ ExistsVGR n k (2 * s) (nc k (2 * s) - eps) :=
  fun ⟨G, hG⟩ ↦ not_isVGRWith_even_near_nc G hk hg heps0 heps hG

/-- Minimum-order corollary of Theorem 11: `vgrMinOrder k (2 * s) (nc k (2 * s) - eps) = ⊤`
whenever `k ≥ 3`, `2 * s ≥ 4`, and `0 < eps < k - 1`. -/
theorem vgrMinOrder_eq_top_of_even_near_nc {k s eps : ℕ} (hk : 3 ≤ k) (hg : 4 ≤ 2 * s)
    (heps0 : 0 < eps) (heps : eps < k - 1) : vgrMinOrder k (2 * s) (nc k (2 * s) - eps) = ⊤ :=
  vgrMinOrder_eq_top_iff.mpr (thm11_nonexist_even hk hg heps0 heps)

/-- For an `egr(n, k, g, l)`-graph, every vertex satisfies `2 * vertexCycleCount G g u = k * l`. -/
theorem two_mul_vertexCycleCount_eq_of_isEdgeGirthRegular {V : Type*} [Fintype V]
    {G : SimpleGraph V} {n k g l : ℕ} (h : G.IsEdgeGirthRegular n k g l) (u : V) :
    2 * vertexCycleCount G g u = k * l := by
  classical
  have h1 : ∑ e ∈ G.incidenceFinset u, #((vertexCyclesOfLength G g u).filter fun γ ↦ e ∈ γ.edges) =
      ∑ γ ∈ vertexCyclesOfLength G g u, #((G.incidenceFinset u).filter fun e ↦ e ∈ γ.edges) := by
    simp only [Finset.card_filter]; exact Finset.sum_comm
  have hR : ∑ γ ∈ vertexCyclesOfLength G g u,
      #((G.incidenceFinset u).filter fun e ↦ e ∈ γ.edges) = 2 * vertexCycleCount G g u := by
    rw [Finset.sum_congr rfl fun γ hγ ↦ by
        rw [show (G.incidenceFinset u).filter (fun e ↦ e ∈ γ.edges) = γ.edges.filter (u ∈ ·) from
          Finset.ext fun e ↦ by
            simp only [Finset.mem_filter, mem_incidenceFinset]
            exact ⟨fun ⟨⟨_, hu⟩, heγ⟩ ↦ ⟨heγ, hu⟩,
              fun ⟨heγ, hu⟩ ↦ ⟨⟨γ.edges_subset_edgeSet heγ, hu⟩, heγ⟩⟩,
          γ.card_edges_incident_of_mem ((mem_vertexCyclesOfLength G g u γ).mp hγ).2],
      Finset.sum_const, smul_eq_mul, mul_comm, vertexCycleCount_def]
  rw [← hR, ← h1, Finset.sum_congr rfl fun e he ↦ by
      obtain ⟨he_edge, hue⟩ := mem_incidenceFinset.mp he
      rw [show (vertexCyclesOfLength G g u).filter (fun γ ↦ e ∈ γ.edges) =
          G.edgeCyclesOfLength g e from Finset.ext fun γ ↦ by
        simp only [Finset.mem_filter, mem_vertexCyclesOfLength, mem_edgeCyclesOfLength]
        exact ⟨fun ⟨⟨hl, _⟩, hm⟩ ↦ ⟨hl, hm⟩, fun ⟨hl, hm⟩ ↦ ⟨⟨hl, e, hm, hue⟩, hm⟩⟩,
        ← edgeCycleCountOfLength_def, h.edgeCycleCountOfLength_eq he_edge],
    Finset.sum_const, smul_eq_mul, card_incidenceFinset_eq_degree, h.degree_eq u]

/-- Every `egr(n, k, g, l)`-graph is a `vgr(n, k, g, (k * l) / 2)`-graph. -/
theorem isVGRWith_of_isEdgeGirthRegular {V : Type*} [Fintype V] {G : SimpleGraph V}
    {n k g l : ℕ} (h : G.IsEdgeGirthRegular n k g l) : IsVGRWith G n k g ((k * l) / 2) := by
  classical
  rw [isVGRWith_iff]; refine ⟨h.card_eq, h.isRegularOfDegree, h.egirth_eq, fun u ↦ ?_⟩
  have := two_mul_vertexCycleCount_eq_of_isEdgeGirthRegular h u; omega

/-- Edge-girth-regular corollary of Theorem 10: for `k ≥ 3`, odd girth `2 * s + 1 ≥ 7`,
`0 < eps ≤ (k - 1) / 2`, and `(k * l) / 2 = nc k (2 * s + 1) - eps`, no `egr(n, k, 2 * s + 1, l)`
graph exists. -/
theorem not_isEdgeGirthRegular_odd_near_nc {V : Type*} [Fintype V] (G : SimpleGraph V)
    {n k s l eps : ℕ} (hk : 3 ≤ k) (hg : 7 ≤ 2 * s + 1) (heps0 : 0 < eps)
    (heps : eps ≤ (k - 1) / 2) (hl : (k * l) / 2 = nc k (2 * s + 1) - eps) :
    ¬ G.IsEdgeGirthRegular n k (2 * s + 1) l := fun h ↦
  not_isVGRWith_odd_near_nc G hk hg heps0 heps (hl ▸ isVGRWith_of_isEdgeGirthRegular h)

/-- Edge-girth-regular corollary of Theorem 11: for `k ≥ 3`, even girth `2 * s ≥ 4`,
`0 < eps < k - 1`, and `(k * l) / 2 = nc k (2 * s) - eps`, no `egr(n, k, 2 * s, l)` graph exists. -/
theorem not_isEdgeGirthRegular_even_near_nc {V : Type*} [Fintype V] (G : SimpleGraph V)
    {n k s l eps : ℕ} (hk : 3 ≤ k) (hg : 4 ≤ 2 * s) (heps0 : 0 < eps)
    (heps : eps < k - 1) (hl : (k * l) / 2 = nc k (2 * s) - eps) :
    ¬ G.IsEdgeGirthRegular n k (2 * s) l := fun h ↦
  not_isVGRWith_even_near_nc G hk hg heps0 heps (hl ▸ isVGRWith_of_isEdgeGirthRegular h)

end Papers.arxiv_2408_14557
