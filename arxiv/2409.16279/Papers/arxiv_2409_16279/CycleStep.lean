module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prosenjit Bose, Jean-Lou De Carufel, Anil
   Maheshwari, Karthik Murali, "On 1-Planar Graphs with Bounded Cop-Number", arXiv:2409.16279,
   https://arxiv.org/abs/2409.16279, DOI: https://doi.org/10.1016/j.tcs.2025.115160. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_16279.Configurations
public import Papers.arxiv_2409_16279.CycleCase2
public import Papers.arxiv_2409_16279.CycleCrosscut
public import Papers.arxiv_2409_16279.Defs
public import Papers.arxiv_2409_16279.PathStep
public import Papers.arxiv_2409_16279.PlanarSeparation
public import Papers.arxiv_2409_16279.ShortestPathGuard
public import Papers.arxiv_2409_16279.Territory

/-!
# $\mathbb{C}$-Configuration Transitions (Case 3 and Master `cycle_config_step`)

Complete formalization of Section 4.2 Case 3 and the master $\mathbb{C}$-configuration transition
step of Prosenjit Bose, Jean-Lou De Carufel, Anil Maheshwari, and Karthik Murali,
*On 1-Planar Graphs with Bounded Cop-Number* (`arXiv:2409.16279`, `main.tex` lines 536–642),
proved under standard Lean axioms on `SimpleGraph`, `PlanarizedOnePlane`, `CycleDecomp`,
`CycleCrosscut`, and `IterationState`.

## Main declarations

- `claim_robber_in_DR_P3_plus` — Section 4.2, Case 3(b),
  `\label{claim: robber in D_R}` (`main.tex` lines 620–628): when the robber lies on the $D_R$
  side, $\mathcal{U}_3$ guards all crossing points of $P_3^+$ and $\mathcal{U}_3^*$ guards all
  $G$-vertices of $P_3^+$ in $G \setminus E(\mathcal{C}(P_2))$.
- `cycle_case3_step` — Section 4.2, Case 3, `\label{claim: invariants hold cycle-3}`
  (`main.tex` lines 581–642): when $P_1$ or $P_2$ has at least two vertices with neighbors in
  $\mathcal{R}(D)$, the cops transition to guarding $D_L$ or $D_R$ in $\mathbb{C}$-configuration
  with $L(\eta + 1) = L(\eta) \cup P_3 \supsetneq L(\eta)$ while preserving all four invariants.
- `cycle_config_step` — Master $\mathbb{C}$-configuration transition dispatching on the robber
  interface neighbors via `single_neighbor_step`, `cycle_case2_step`, or `cycle_case3_step`.
-/

public section

namespace Papers.arxiv_2409_16279

open Function Set SimpleGraph
open scoped unitInterval

universe u

/-! ### 1. Section 4.2 Case 3(b) and Sub-Cycle Transition -/

section CycleCase3

variable {V : Type u} {G : SimpleGraph V}

private lemma subsingleton_of_three_outside_quad {q : CrossingQuad V} {S : Set V}
    {x₁ x₂ x₃ : V} (hx₁ : x₁ ∈ q.endpoints) (hx₂ : x₂ ∈ q.endpoints) (hx₃ : x₃ ∈ q.endpoints)
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃)
    (h1S : x₁ ∉ S) (h2S : x₂ ∉ S) (h3S : x₃ ∉ S) :
    {y ∈ S | y ∈ q.endpoints}.Subsingleton := by
  rintro y₁ ⟨hy₁S, hy₁Q⟩ y₂ ⟨hy₂S, hy₂Q⟩
  by_contra hy_ne
  let u : Fin 4 → V := ![q.u₁, q.v₁, q.u₂, q.v₂]
  let v : Fin 5 → V := ![x₁, x₂, x₃, y₁, y₂]
  have hmem_u : ∀ z ∈ q.endpoints, ∃ j : Fin 4, z = u j := by
    intro z hz
    rw [CrossingQuad.mem_endpoints_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
  have hv_mem : ∀ i : Fin 5, ∃ j : Fin 4, v i = u j := by
    intro i
    fin_cases i
    · exact hmem_u x₁ hx₁
    · exact hmem_u x₂ hx₂
    · exact hmem_u x₃ hx₃
    · exact hmem_u y₁ hy₁Q
    · exact hmem_u y₂ hy₂Q
  let g : Fin 5 → Fin 4 := fun i ↦ (hv_mem i).choose
  have hg_eq : ∀ i : Fin 5, v i = u (g i) := fun i ↦ (hv_mem i).choose_spec
  have h1y1 : x₁ ≠ y₁ := fun h ↦ h1S (h ▸ hy₁S)
  have h1y2 : x₁ ≠ y₂ := fun h ↦ h1S (h ▸ hy₂S)
  have h2y1 : x₂ ≠ y₁ := fun h ↦ h2S (h ▸ hy₁S)
  have h2y2 : x₂ ≠ y₂ := fun h ↦ h2S (h ▸ hy₂S)
  have h3y1 : x₃ ≠ y₁ := fun h ↦ h3S (h ▸ hy₁S)
  have h3y2 : x₃ ≠ y₂ := fun h ↦ h3S (h ▸ hy₂S)
  have hv_inj : Injective v := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
      | rfl
      | exact absurd (by simpa [v] using hij) (by
          first
          | exact h12 | exact h12.symm | exact h13 | exact h13.symm
          | exact h1y1 | exact h1y1.symm | exact h1y2 | exact h1y2.symm
          | exact h23 | exact h23.symm | exact h2y1 | exact h2y1.symm
          | exact h2y2 | exact h2y2.symm | exact h3y1 | exact h3y1.symm
          | exact h3y2 | exact h3y2.symm | exact hy_ne | exact Ne.symm hy_ne)
  have hg_inj : Injective g := fun i j hij ↦
    hv_inj ((hg_eq i).trans ((congrArg u hij).trans (hg_eq j).symm))
  have hcard : Fintype.card (Fin 5) ≤ Fintype.card (Fin 4) :=
    Fintype.card_le_of_injective g hg_inj
  simp at hcard

private lemma subdomain_robberTerritory_subset {P : PlanarizedOnePlane G}
    {D D' : CycleDecomp P} {side_D side' : Bool}
    (hsub_side : jordanSide D'.curve side' ⊆ jordanSide D.curve side_D)
    {r_ref r' : V} (hr'_D : r' ∈ robberTerritoryVerts P D.verts r_ref)
    (hr'_side : P.ν (.inl r') ∈ jordanSide D'.curve side') :
    robberTerritoryVerts P D'.verts r' ⊆ robberTerritoryVerts P D.verts r_ref ∧
      robberTerritory P D'.verts r' ≤ robberTerritory P D.verts r_ref := by
  have hr'_notD' : (.inl r' : V ⊕ P.C) ∉ D'.verts := fun h ↦
    Set.disjoint_left.mp (disjoint_jordanSide_self D'.curve side')
      hr'_side (D'.nu_mem_curve_iff.mpr h)
  have hside'_eq : side' = D'.robberSide r' := D'.eq_robberSide_of_mem hr'_side
  have hedge_D : ∀ {a b : V}, P.ν (.inl a) ∈ jordanSide D'.curve side' →
      (robberAmbientGraph P D'.verts).Adj a b →
      (robberAmbientGraph P D.verts).Adj a b := by
    rintro a b ha_side ⟨e, he_disj', hp_e⟩
    have htrace_sub : kiteEdgeTrace P e ⊆ jordanSide D'.curve side' := by
      have hconn_e := (isConnected_kiteEdgeTrace P e).isPreconnected
      have hcompl := (D'.edge_disjoint_curve he_disj').subset_compl_right
      rw [KiteEdge.edgePair_def] at hp_e
      rcases Sym2.eq_iff.mp hp_e with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact subset_jordanSide_of_mem D'.isJordanCurve hconn_e hcompl
          (h1 ▸ fst_mem_kiteEdgeTrace P e) ha_side
      · exact subset_jordanSide_of_mem D'.isJordanCurve hconn_e hcompl
          (h2 ▸ snd_mem_kiteEdgeTrace P e) ha_side
    refine ⟨e, ?_, hp_e⟩
    rw [mem_nonCopEdges_iff, Set.disjoint_left]
    intro x hxe hxD
    exact Set.disjoint_left.mp (disjoint_jordanSide_self D.curve side_D)
      (hsub_side (htrace_sub (mem_kiteEdgeTrace_of_mem_traceVerts P e hxe)))
      (D.nu_mem_curve_iff.mpr hxD)
  have hverts : robberTerritoryVerts P D'.verts r' ⊆ robberTerritoryVerts P D.verts r_ref := by
    intro w hw
    obtain ⟨walk, hwalk⟩ :=
      robberTerritory_connected_on P D'.verts (mem_robberTerritoryVerts_self P D'.verts r') hw
    have hstep : ∀ {a b : V} (q : (robberTerritory P D'.verts r').Walk a b),
        (∀ x ∈ q.support, x ∈ robberTerritoryVerts P D'.verts r') →
        a ∈ robberTerritoryVerts P D.verts r_ref →
        b ∈ robberTerritoryVerts P D.verts r_ref := by
      intro a b q
      induction q with
      | nil => exact fun _ ha ↦ ha
      | @cons a m b hadj q' ih =>
        intro hsup haD
        have ha_mem' : a ∈ robberTerritoryVerts P D'.verts r' := hsup a (by simp)
        have ha_side : P.ν (.inl a) ∈ jordanSide D'.curve side' :=
          hside'_eq ▸ (D'.robberTerritory_subset_jordanSide hr'_notD').1 a ha_mem'
        have hamb' := ((robberTerritory_adj_iff P D'.verts).mp hadj).2.2
        exact ih (fun x hx ↦ hsup x (List.mem_cons_of_mem a hx))
          (mem_robberTerritoryVerts_of_adj P haD (hedge_D ha_side hamb'))
    exact hstep walk hwalk hr'_D
  refine ⟨hverts, fun a b hadj ↦ ?_⟩
  obtain ⟨ha', hb', hamb'⟩ := (robberTerritory_adj_iff P D'.verts).mp hadj
  have ha_side : P.ν (.inl a) ∈ jordanSide D'.curve side' :=
    hside'_eq ▸ (D'.robberTerritory_subset_jordanSide hr'_notD').1 a ha'
  exact (robberTerritory_adj_iff P D.verts).mpr
    ⟨hverts ha', hverts hb', hedge_D ha_side hamb'⟩

/-- When the robber lies on the `D_R` side of the crosscut (`side_R`), `cd.T₃` guards all dummy
crossing vertices on `cd.X.p₃_plus` and `cd.T₃`'s primary cop guards all original vertices on
`cd.X.p₃_plus` against kite edges avoiding `D.p₂Verts`. -/
theorem claim_robber_in_DR_P3_plus {P : PlanarizedOnePlane G} (hK : P.HasAllKiteEdges)
    {T₁ T₂ : TeamSpec G} {D : CycleDecomp P} {r_ref : V}
    (hcfg : IsCycleConfig P T₁ T₂ D r_ref) (cd : CrosscutData P T₁ T₂ D r_ref)
    {side_R : Bool}
    (hRsub : jordanSide cd.X.D_R.curve side_R ⊆ jordanSide D.curve (D.robberSide r_ref))
    (hmid : cd.X.midPath '' Ioo (0 : I) 1 ⊆ jordanSide cd.X.D_R.curve (!side_R))
    (hmid_opp : ∀ x ∈ cd.X.p₁_mid.support, x ≠ cd.X.u → x ≠ cd.X.v →
      P.ν x ∈ jordanSide cd.X.D_R.curve (!side_R))
    {r' : V} (hr'_D : r' ∈ robberTerritoryVerts P D.verts r_ref)
    (hr'_DR : P.ν (.inl r') ∈ jordanSide cd.X.D_R.curve side_R) :
    (∀ r_prev ∈ robberTerritoryVerts P cd.X.D_R.verts r',
      ∀ r : V, G.Adj r_prev r → ∀ c₇ : Fin 7 → V, cd.T₃.IsSyncedAt c₇ r_prev →
        (∃ d : P.C, .inr d ∈ walkVerts cd.X.p₃_plus ∧ (P.quad d).IsOpposite r_prev r) →
          CapturesImmediately G c₇ r) ∧
    (∀ r_prev ∈ robberTerritoryVerts P cd.X.D_R.verts r',
      ∀ r : V, G.Adj r_prev r → ∀ e : KiteEdge P, e.edgePair = s(r_prev, r) →
        .inl r ∈ walkVerts cd.X.p₃_plus → Disjoint e.traceVerts (walkVerts D.p₂) →
        (∀ d : P.C, .inr d ∈ walkVerts cd.X.p₃_plus → (P.quad d).IsOpposite r_prev r →
          (adjVertsDummy P cd.X.D_R.verts r' d).Nontrivial) →
          r = retractVert cd.T₃.H cd.T₃.p r_prev ∨
            G.Adj (retractVert cd.T₃.H cd.T₃.p r_prev) r) := by
  have hsub_R := (subdomain_robberTerritory_subset hRsub hr'_D hr'_DR).1
  have hr'_notDR : (.inl r' : V ⊕ P.C) ∉ cd.X.D_R.verts := fun h ↦
    Set.disjoint_left.mp (disjoint_jordanSide_self cd.X.D_R.curve side_R)
      hr'_DR (cd.X.D_R.nu_mem_curve_iff.mpr h)
  have hsideR_eq : side_R = cd.X.D_R.robberSide r' := cd.X.D_R.eq_robberSide_of_mem hr'_DR
  have hdummy_uv_guard : ∀ {d : P.C} {r_prev r : V} {c₇ : Fin 7 → V},
      r_prev ∈ robberTerritoryVerts P cd.X.D_R.verts r' →
      G.Adj r_prev r → cd.T₃.IsSyncedAt c₇ r_prev →
      (P.quad d).IsOpposite r_prev r →
      (cd.X.u = .inr d ∨ cd.X.v = .inr d) →
      CapturesImmediately G c₇ r := by
    intro d r_prev r c₇ hr_prev hadj hsync₃ hopp huv_eq
    have hr_prev_D : r_prev ∈ robberTerritoryVerts P D.verts r_ref := hsub_R hr_prev
    have hr_prev_side : P.ν (.inl r_prev) ∈ jordanSide cd.X.D_R.curve side_R :=
      hsideR_eq ▸ (cd.X.D_R.robberTerritory_subset_jordanSide hr'_notDR).1 r_prev hr_prev
    have hadj_dr : P.pGraph.Adj (.inr d) (.inl r_prev) :=
      (P.dummy_adj_iff d r_prev).mpr hopp.left_mem_endpoints
    have hex_opp_mid : ∃ w : V, .inl w ∈ cd.X.p₁_mid.support ∧
        (P.quad d).IsOpposite r_prev w ∧ (adjVertsDummy P D.verts r_ref d).Nontrivial := by
      rcases huv_eq with hu_eq | hv_eq
      · obtain ⟨w, hw_mid, hopp_w⟩ :=
          cd.X.dummy_u_opposite_on_P1_mid hmid hu_eq hr_prev_side hadj_dr
        obtain ⟨hs_adj, hw_u_eq⟩ := cd.hu_dummy d hu_eq
        have hs_DR : (.inl cd.s₀ : V ⊕ P.C) ∈ cd.X.D_R.verts :=
          .inl (cd.X.mem_p₃_plus_support_iff.mpr
            (.inr (.inl (hw_u_eq ▸ cd.X.p₃.start_mem_support))))
        have hne_prev : r_prev ≠ cd.s₀ := fun h ↦
          robberTerritoryVerts_disjoint_H P hr'_notDR r_prev hr_prev (h ▸ hs_DR)
        exact ⟨w, hw_mid, hopp_w,
          ⟨r_prev, ⟨hr_prev_D, hadj_dr⟩, cd.s₀, hs_adj, hne_prev⟩⟩
      · obtain ⟨w, hw_mid, hopp_w⟩ :=
          cd.X.dummy_v_opposite_on_P1_mid hmid hv_eq hr_prev_side hadj_dr
        obtain ⟨ht_adj, hw_v_eq⟩ := cd.hv_dummy d hv_eq
        have ht_DR : (.inl cd.t₀ : V ⊕ P.C) ∈ cd.X.D_R.verts :=
          .inl (cd.X.mem_p₃_plus_support_iff.mpr
            (.inr (.inl (hw_v_eq ▸ cd.X.p₃.end_mem_support))))
        have hne_prev : r_prev ≠ cd.t₀ := fun h ↦
          robberTerritoryVerts_disjoint_H P hr'_notDR r_prev hr_prev (h ▸ ht_DR)
        exact ⟨w, hw_mid, hopp_w,
          ⟨r_prev, ⟨hr_prev_D, hadj_dr⟩, cd.t₀, ht_adj, hne_prev⟩⟩
    obtain ⟨w, hw_mid, hopp_w, hnt⟩ := hex_opp_mid
    have hrw : r = w := isOpposite_unique_right hopp hopp_w
    subst hrw
    have hr_p₁ : (.inl r : V ⊕ P.C) ∈ walkVerts D.p₁ := cd.X.mem_p₁_support_of_mid hw_mid
    have hd_p₁ : (.inr d : V ⊕ P.C) ∈ walkVerts D.p₁ := by
      rcases huv_eq with hu_eq | hv_eq
      · exact hu_eq ▸ cd.X.mem_p₁_support_of_mid cd.X.p₁_mid.start_mem_support
      · exact hv_eq ▸ cd.X.mem_p₁_support_of_mid cd.X.p₁_mid.end_mem_support
    obtain ⟨e_r, hcr_r, hp_er, _⟩ := exists_kiteEdge_of_isOpposite hopp
    have hdisj₂ : Disjoint e_r.traceVerts (walkVerts D.p₂) := by
      rw [Set.disjoint_left]
      rintro (y | c') hy_tr hyp₂
      · have hy := (e_r.mem_traceVerts_inl_iff y).mp hy_tr
        rw [KiteEdge.edgePair_def] at hp_er
        rcases Sym2.eq_iff.mp hp_er with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rcases hy with rfl | rfl
          · exact robberTerritoryVerts_disjoint_H P hcfg.hr_not r_prev hr_prev_D
              (.inr (h1 ▸ hyp₂))
          · exact D.disjoint hr_p₁ (h2 ▸ hyp₂)
        · rcases hy with rfl | rfl
          · exact D.disjoint hr_p₁ (h1 ▸ hyp₂)
          · exact robberTerritoryVerts_disjoint_H P hcfg.hr_not r_prev hr_prev_D
              (.inr (h2 ▸ hyp₂))
      · have hc' : c' = d := Option.some.inj
          (((e_r.mem_traceVerts_inr_iff c').mp hy_tr).symm.trans hcr_r)
        exact D.disjoint (hc' ▸ hd_p₁) hyp₂
    have hguard := hcfg.primary₁_guards_G r_prev hr_prev_D r hadj e_r hp_er hr_p₁ hdisj₂
      fun d' _ hopp' ↦ P.crossed_edge_unique hopp' hopp ▸ hnt
    have hc5 : c₇ 5 = retractVert T₁.H T₁.p r_prev := hsync₃.aux5_synced
    exact ⟨5, hc5 ▸ hguard⟩
  have hsub_dummy_uv : ∀ {d : P.C}, cd.X.u = .inr d ∨ cd.X.v = .inr d →
      (adjVertsDummy P cd.X.D_R.verts r' d).Subsingleton := by
    intro d huv_eq
    have hd_D : (.inr d : V ⊕ P.C) ∈ D.verts := by
      rcases huv_eq with hu_eq | hv_eq
      · exact .inl (hu_eq ▸ cd.X.mem_p₁_support_of_mid cd.X.p₁_mid.start_mem_support)
      · exact .inl (hv_eq ▸ cd.X.mem_p₁_support_of_mid cd.X.p₁_mid.end_mem_support)
    obtain ⟨ya, yb, hyab, hca, hcb, haE, hbE, -⟩ := D.exists_two_adj_in_edges hd_D
    rcases ya with z₁ | ca
    swap; · exact (P.no_dummy_dummy d ca hca).elim
    rcases yb with z₂ | cb
    swap; · exact (P.no_dummy_dummy d cb hcb).elim
    have hz12 : z₁ ≠ z₂ := fun h ↦ hyab (congrArg Sum.inl h)
    have hz₁_D : (.inl z₁ : V ⊕ P.C) ∈ D.verts := (D.endpoints_mem_verts_of_mem_edges haE).2
    have hz₂_D : (.inl z₂ : V ⊕ P.C) ∈ D.verts := (D.endpoints_mem_verts_of_mem_edges hbE).2
    have hex_nb : ∃ a_nb : V, a_nb ∈ (P.quad d).endpoints ∧
        (.inl a_nb : V ⊕ P.C) ∈ cd.X.p₃.support := by
      rcases huv_eq with hu_eq | hv_eq
      · obtain ⟨hs_adj, hw_u_eq⟩ := cd.hu_dummy d hu_eq
        exact ⟨cd.s₀, (P.dummy_adj_iff d cd.s₀).mp hs_adj.2, hw_u_eq ▸ cd.X.p₃.start_mem_support⟩
      · obtain ⟨ht_adj, hw_v_eq⟩ := cd.hv_dummy d hv_eq
        exact ⟨cd.t₀, (P.dummy_adj_iff d cd.t₀).mp ht_adj.2, hw_v_eq ▸ cd.X.p₃.end_mem_support⟩
    obtain ⟨a_nb, ha_ep, ha_p₃⟩ := hex_nb
    have ha_notD : (.inl a_nb : V ⊕ P.C) ∉ D.verts := cd.X.hdisj₃ (.inl a_nb) ha_p₃
    have ha_DR : (.inl a_nb : V ⊕ P.C) ∈ cd.X.D_R.verts :=
      .inl (cd.X.mem_p₃_plus_support_iff.mpr (.inr (.inl ha_p₃)))
    have hsub := subsingleton_of_three_outside_quad
      (S := robberTerritoryVerts P cd.X.D_R.verts r')
      ((P.dummy_adj_iff d z₁).mp hca) ((P.dummy_adj_iff d z₂).mp hcb) ha_ep
      hz12 (fun h ↦ ha_notD (h ▸ hz₁_D)) (fun h ↦ ha_notD (h ▸ hz₂_D))
      (fun hz₁R ↦ robberTerritoryVerts_disjoint_H P hcfg.hr_not z₁ (hsub_R hz₁R) hz₁_D)
      (fun hz₂R ↦ robberTerritoryVerts_disjoint_H P hcfg.hr_not z₂ (hsub_R hz₂R) hz₂_D)
      (fun haR ↦ robberTerritoryVerts_disjoint_H P hr'_notDR a_nb haR ha_DR)
    intro y₁ hy₁ y₂ hy₂
    exact hsub ⟨hy₁.1, (P.dummy_adj_iff d y₁).mp hy₁.2⟩
      ⟨hy₂.1, (P.dummy_adj_iff d y₂).mp hy₂.2⟩
  refine ⟨fun r_prev hr_prev r hadj c₇ hsync₃ ⟨d, hd_plus, hopp⟩ ↦ ?_,
    fun r_prev hr_prev r hadj e hp_e hr_plus hdisj₂ hnd ↦ ?_⟩
  · have hr_prev_D : r_prev ∈ robberTerritoryVerts P D.verts r_ref := hsub_R hr_prev
    rcases cd.X.mem_p₃_plus_support_iff.mp hd_plus with hd_pre | hd_p₃ | hd_post
    · have hadj_dr : P.pGraph.Adj (.inr d) (.inl r_prev) :=
        (P.dummy_adj_iff d r_prev).mpr hopp.left_mem_endpoints
      have hd_D : (.inr d : V ⊕ P.C) ∈ D.verts := .inl (cd.X.mem_p₁_support_of_pre hd_pre)
      have hu_eq : (.inr d : V ⊕ P.C) = cd.X.u :=
        cd.hu_first (.inr d) hd_pre ⟨hd_D, r_prev, hr_prev_D, hadj_dr⟩
      exact hdummy_uv_guard hr_prev hadj hsync₃ hopp (.inl hu_eq.symm)
    · exact claim_lockstep_tertiary_cop_cycle_case hK hcfg cd hr_prev_D hadj hsync₃ hd_p₃ hopp
    · have hadj_dr : P.pGraph.Adj (.inr d) (.inl r_prev) :=
        (P.dummy_adj_iff d r_prev).mpr hopp.left_mem_endpoints
      have hd_D : (.inr d : V ⊕ P.C) ∈ D.verts := .inl (cd.X.mem_p₁_support_of_post hd_post)
      have hv_eq : (.inr d : V ⊕ P.C) = cd.X.v :=
        cd.hv_last (.inr d) hd_post ⟨hd_D, r_prev, hr_prev_D, hadj_dr⟩
      exact hdummy_uv_guard hr_prev hadj hsync₃ hopp (.inr hv_eq.symm)
  · have hr_prev_D : r_prev ∈ robberTerritoryVerts P D.verts r_ref := hsub_R hr_prev
    have hr_prev_side : P.ν (.inl r_prev) ∈ jordanSide cd.X.D_R.curve side_R :=
      hsideR_eq ▸ (cd.X.D_R.robberTerritory_subset_jordanSide hr'_notDR).1 r_prev hr_prev
    rcases cd.X.mem_p₃_plus_support_iff.mp hr_plus with hr_pre | hr_p₃ | hr_post
    · have hr_D : (.inl r : V ⊕ P.C) ∈ D.verts := .inl (cd.X.mem_p₁_support_of_pre hr_pre)
      have hno_dummy_D : ∀ d : P.C, (.inr d : V ⊕ P.C) ∈ e.traceVerts ∩ D.verts → False := by
        rintro d ⟨hd_tr, hd_D⟩
        have hcr := (e.mem_traceVerts_inr_iff d).mp hd_tr
        have hopp0 := isOpposite_of_crossing_eq_some hcr
        have hopp : (P.quad d).IsOpposite r_prev r := by
          rw [KiteEdge.edgePair_def] at hp_e
          rcases Sym2.eq_iff.mp hp_e with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact h1 ▸ h2 ▸ hopp0
          · exact (h1 ▸ h2 ▸ hopp0).symm
        have hadj_dr : P.pGraph.Adj (.inr d) (.inl r_prev) :=
          (P.dummy_adj_iff d r_prev).mpr hopp.left_mem_endpoints
        have hd_p₁ : (.inr d : V ⊕ P.C) ∈ D.p₁.support :=
          hd_D.resolve_right (Set.disjoint_left.mp hdisj₂ hd_tr)
        rw [cd.X.hp₁_eq, SimpleGraph.Walk.mem_support_append_iff,
          SimpleGraph.Walk.mem_support_append_iff] at hd_p₁
        rcases hd_p₁ with hd_pre | hd_mid | hd_post
        · have hu_eq := cd.hu_first (.inr d) hd_pre ⟨hd_D, r_prev, hr_prev_D, hadj_dr⟩
          have hd_plus : (.inr d : V ⊕ P.C) ∈ walkVerts cd.X.p₃_plus :=
            cd.X.mem_p₃_plus_support_iff.mpr (.inl hd_pre)
          exact (hsub_dummy_uv (.inl hu_eq.symm)).not_nontrivial (hnd d hd_plus hopp)
        · by_cases hdu : (.inr d : V ⊕ P.C) = cd.X.u
          · have hd_plus : (.inr d : V ⊕ P.C) ∈ walkVerts cd.X.p₃_plus := by
              refine cd.X.mem_p₃_plus_support_iff.mpr (.inl ?_)
              rw [hdu]
              exact cd.X.p₁_pre.end_mem_support
            exact (hsub_dummy_uv (.inl hdu.symm)).not_nontrivial (hnd d hd_plus hopp)
          · by_cases hdv : (.inr d : V ⊕ P.C) = cd.X.v
            · have hd_plus : (.inr d : V ⊕ P.C) ∈ walkVerts cd.X.p₃_plus := by
                refine cd.X.mem_p₃_plus_support_iff.mpr (.inr (.inr ?_))
                rw [hdv]
                exact cd.X.p₁_post.start_mem_support
              exact (hsub_dummy_uv (.inr hdv.symm)).not_nontrivial (hnd d hd_plus hopp)
            · have hd_opp := hmid_opp (.inr d) hd_mid hdu hdv
              have hd_notDR : (.inr d : V ⊕ P.C) ∉ cd.X.D_R.verts := fun hm ↦
                Set.disjoint_left.mp (disjoint_jordanSide_self cd.X.D_R.curve (!side_R))
                  hd_opp (cd.X.D_R.nu_mem_curve_iff.mpr hm)
              have hr_notDR : (.inl r_prev : V ⊕ P.C) ∉ cd.X.D_R.verts :=
                robberTerritoryVerts_disjoint_H P hr'_notDR r_prev hr_prev
              exact Set.disjoint_left.mp (disjoint_jordanSide_not cd.X.D_R.curve side_R)
                (subset_jordanSide_of_mem cd.X.D_R.isJordanCurve
                  (isConnected_range (P.γ hadj_dr).continuous).isPreconnected
                  (cd.X.D_R.disjoint_range_edge_curve hadj_dr hd_notDR
                    hr_notDR).subset_compl_right
                  (P.γ hadj_dr).target_mem_range hr_prev_side (P.γ hadj_dr).source_mem_range)
                hd_opp
        · have hv_eq := cd.hv_last (.inr d) hd_post ⟨hd_D, r_prev, hr_prev_D, hadj_dr⟩
          have hd_plus : (.inr d : V ⊕ P.C) ∈ walkVerts cd.X.p₃_plus :=
            cd.X.mem_p₃_plus_support_iff.mpr (.inr (.inr hd_post))
          exact (hsub_dummy_uv (.inr hv_eq.symm)).not_nontrivial (hnd d hd_plus hopp)
      have hinter : e.traceVerts ∩ D.verts = {.inl r} := by
        refine Set.ext fun y ↦ ⟨fun ⟨hy_tr, hyD⟩ ↦ ?_, fun hy ↦ ?_⟩
        · cases y with
          | inl w =>
            have hw := (e.mem_traceVerts_inl_iff w).mp hy_tr
            rw [KiteEdge.edgePair_def] at hp_e
            rcases Sym2.eq_iff.mp hp_e with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rcases hw with rfl | rfl
              · exact (robberTerritoryVerts_disjoint_H P hcfg.hr_not r_prev hr_prev_D
                  (h1 ▸ hyD)).elim
              · exact congrArg Sum.inl h2
            · rcases hw with rfl | rfl
              · exact congrArg Sum.inl h1
              · exact (robberTerritoryVerts_disjoint_H P hcfg.hr_not r_prev hr_prev_D
                  (h2 ▸ hyD)).elim
          | inr d => exact (hno_dummy_D d ⟨hy_tr, hyD⟩).elim
        · rw [Set.mem_singleton_iff] at hy
          subst hy
          have hr_tr : (.inl r : V ⊕ P.C) ∈ e.traceVerts := by
            rw [KiteEdge.edgePair_def] at hp_e
            rcases Sym2.eq_iff.mp hp_e with ⟨_, rfl⟩ | ⟨rfl, _⟩
            · exact e.inl_snd_mem_traceVerts
            · exact e.inl_fst_mem_traceVerts
          exact ⟨hr_tr, hr_D⟩
      have hep : (e.fst = r ∧ e.snd ∈ robberTerritoryVerts P D.verts r_ref) ∨
          (e.snd = r ∧ e.fst ∈ robberTerritoryVerts P D.verts r_ref) := by
        rw [KiteEdge.edgePair_def] at hp_e
        rcases Sym2.eq_iff.mp hp_e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact .inr ⟨rfl, hr_prev_D⟩
        · exact .inl ⟨rfl, hr_prev_D⟩
      have he_adj : e ∈ adjEdgesOrig P D.verts r_ref r :=
        (mem_adjEdgesOrig_iff P D.verts e).mpr ⟨hep, hinter⟩
      have hu_eq : (.inl r : V ⊕ P.C) = cd.X.u :=
        cd.hu_first (.inl r) hr_pre ⟨hr_D, e, he_adj⟩
      have hs_eq : cd.s₀ = r := cd.hs₀_orig r hu_eq.symm
      have he_in : e ∈ crosscutEdgeSet P D r_ref cd.X.u cd.X.v := by
        rw [crosscutEdgeSet_def, ← hu_eq]
        exact .inl (.inr he_adj)
      have hadj_H : cd.T₃.H.Adj r_prev r := ⟨e, he_in, hp_e⟩
      exact (primary_captures_of_mem_support cd.T₃.hp (cd.reachable_s₀ hr_prev_D)
        (.inr hadj_H) (by rw [← hs_eq]; exact cd.T₃.p.start_mem_support)).imp id
          fun h ↦ cd.T₃.hle h
    · exact claim_G_vertices_P3_guarded hcfg cd hr_prev_D hadj hr_p₃
    · have hr_D : (.inl r : V ⊕ P.C) ∈ D.verts := .inl (cd.X.mem_p₁_support_of_post hr_post)
      have hno_dummy_D : ∀ d : P.C, (.inr d : V ⊕ P.C) ∈ e.traceVerts ∩ D.verts → False := by
        rintro d ⟨hd_tr, hd_D⟩
        have hcr := (e.mem_traceVerts_inr_iff d).mp hd_tr
        have hopp0 := isOpposite_of_crossing_eq_some hcr
        have hopp : (P.quad d).IsOpposite r_prev r := by
          rw [KiteEdge.edgePair_def] at hp_e
          rcases Sym2.eq_iff.mp hp_e with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact h1 ▸ h2 ▸ hopp0
          · exact (h1 ▸ h2 ▸ hopp0).symm
        have hadj_dr : P.pGraph.Adj (.inr d) (.inl r_prev) :=
          (P.dummy_adj_iff d r_prev).mpr hopp.left_mem_endpoints
        have hd_p₁ : (.inr d : V ⊕ P.C) ∈ D.p₁.support :=
          hd_D.resolve_right (Set.disjoint_left.mp hdisj₂ hd_tr)
        rw [cd.X.hp₁_eq, SimpleGraph.Walk.mem_support_append_iff,
          SimpleGraph.Walk.mem_support_append_iff] at hd_p₁
        rcases hd_p₁ with hd_pre | hd_mid | hd_post
        · have hu_eq := cd.hu_first (.inr d) hd_pre ⟨hd_D, r_prev, hr_prev_D, hadj_dr⟩
          have hd_plus : (.inr d : V ⊕ P.C) ∈ walkVerts cd.X.p₃_plus :=
            cd.X.mem_p₃_plus_support_iff.mpr (.inl hd_pre)
          exact (hsub_dummy_uv (.inl hu_eq.symm)).not_nontrivial (hnd d hd_plus hopp)
        · by_cases hdu : (.inr d : V ⊕ P.C) = cd.X.u
          · have hd_plus : (.inr d : V ⊕ P.C) ∈ walkVerts cd.X.p₃_plus := by
              refine cd.X.mem_p₃_plus_support_iff.mpr (.inl ?_)
              rw [hdu]
              exact cd.X.p₁_pre.end_mem_support
            exact (hsub_dummy_uv (.inl hdu.symm)).not_nontrivial (hnd d hd_plus hopp)
          · by_cases hdv : (.inr d : V ⊕ P.C) = cd.X.v
            · have hd_plus : (.inr d : V ⊕ P.C) ∈ walkVerts cd.X.p₃_plus := by
                refine cd.X.mem_p₃_plus_support_iff.mpr (.inr (.inr ?_))
                rw [hdv]
                exact cd.X.p₁_post.start_mem_support
              exact (hsub_dummy_uv (.inr hdv.symm)).not_nontrivial (hnd d hd_plus hopp)
            · have hd_opp := hmid_opp (.inr d) hd_mid hdu hdv
              have hd_notDR : (.inr d : V ⊕ P.C) ∉ cd.X.D_R.verts := fun hm ↦
                Set.disjoint_left.mp (disjoint_jordanSide_self cd.X.D_R.curve (!side_R))
                  hd_opp (cd.X.D_R.nu_mem_curve_iff.mpr hm)
              have hr_notDR : (.inl r_prev : V ⊕ P.C) ∉ cd.X.D_R.verts :=
                robberTerritoryVerts_disjoint_H P hr'_notDR r_prev hr_prev
              exact Set.disjoint_left.mp (disjoint_jordanSide_not cd.X.D_R.curve side_R)
                (subset_jordanSide_of_mem cd.X.D_R.isJordanCurve
                  (isConnected_range (P.γ hadj_dr).continuous).isPreconnected
                  (cd.X.D_R.disjoint_range_edge_curve hadj_dr hd_notDR
                    hr_notDR).subset_compl_right
                  (P.γ hadj_dr).target_mem_range hr_prev_side (P.γ hadj_dr).source_mem_range)
                hd_opp
        · have hv_eq := cd.hv_last (.inr d) hd_post ⟨hd_D, r_prev, hr_prev_D, hadj_dr⟩
          have hd_plus : (.inr d : V ⊕ P.C) ∈ walkVerts cd.X.p₃_plus :=
            cd.X.mem_p₃_plus_support_iff.mpr (.inr (.inr hd_post))
          exact (hsub_dummy_uv (.inr hv_eq.symm)).not_nontrivial (hnd d hd_plus hopp)
      have hinter : e.traceVerts ∩ D.verts = {.inl r} := by
        refine Set.ext fun y ↦ ⟨fun ⟨hy_tr, hyD⟩ ↦ ?_, fun hy ↦ ?_⟩
        · cases y with
          | inl w =>
            have hw := (e.mem_traceVerts_inl_iff w).mp hy_tr
            rw [KiteEdge.edgePair_def] at hp_e
            rcases Sym2.eq_iff.mp hp_e with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rcases hw with rfl | rfl
              · exact (robberTerritoryVerts_disjoint_H P hcfg.hr_not r_prev hr_prev_D
                  (h1 ▸ hyD)).elim
              · exact congrArg Sum.inl h2
            · rcases hw with rfl | rfl
              · exact congrArg Sum.inl h1
              · exact (robberTerritoryVerts_disjoint_H P hcfg.hr_not r_prev hr_prev_D
                  (h2 ▸ hyD)).elim
          | inr d => exact (hno_dummy_D d ⟨hy_tr, hyD⟩).elim
        · rw [Set.mem_singleton_iff] at hy
          subst hy
          have hr_tr : (.inl r : V ⊕ P.C) ∈ e.traceVerts := by
            rw [KiteEdge.edgePair_def] at hp_e
            rcases Sym2.eq_iff.mp hp_e with ⟨_, rfl⟩ | ⟨rfl, _⟩
            · exact e.inl_snd_mem_traceVerts
            · exact e.inl_fst_mem_traceVerts
          exact ⟨hr_tr, hr_D⟩
      have hep : (e.fst = r ∧ e.snd ∈ robberTerritoryVerts P D.verts r_ref) ∨
          (e.snd = r ∧ e.fst ∈ robberTerritoryVerts P D.verts r_ref) := by
        rw [KiteEdge.edgePair_def] at hp_e
        rcases Sym2.eq_iff.mp hp_e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact .inr ⟨rfl, hr_prev_D⟩
        · exact .inl ⟨rfl, hr_prev_D⟩
      have he_adj : e ∈ adjEdgesOrig P D.verts r_ref r :=
        (mem_adjEdgesOrig_iff P D.verts e).mpr ⟨hep, hinter⟩
      have hv_eq : (.inl r : V ⊕ P.C) = cd.X.v :=
        cd.hv_last (.inl r) hr_post ⟨hr_D, e, he_adj⟩
      have ht_eq : cd.t₀ = r := cd.ht₀_orig r hv_eq.symm
      have he_in : e ∈ crosscutEdgeSet P D r_ref cd.X.u cd.X.v := by
        rw [crosscutEdgeSet_def, ← hv_eq]
        exact .inr he_adj
      have hadj_H : cd.T₃.H.Adj r_prev r := ⟨e, he_in, hp_e⟩
      exact (primary_captures_of_mem_support cd.T₃.hp (cd.reachable_s₀ hr_prev_D)
        (.inr hadj_H) (by rw [← ht_eq]; exact cd.T₃.p.end_mem_support)).imp id
          fun h ↦ cd.T₃.hle h

private lemma no_hasNeighborInRobber_of_opposite_side {P : PlanarizedOnePlane G}
    (D' : CycleDecomp P) {L_new : Set (V ⊕ P.C)} (hJ_sub : D'.verts ⊆ L_new)
    {side' : Bool} {r' : V} (hr'_side : P.ν (.inl r') ∈ jordanSide D'.curve side')
    {x : V ⊕ P.C} (hx_opp : P.ν x ∈ jordanSide D'.curve (!side')) :
    ¬ HasNeighborInRobber P L_new r' x := by
  have hr'_notD' : (.inl r' : V ⊕ P.C) ∉ D'.verts := fun h ↦
    Set.disjoint_left.mp (disjoint_jordanSide_self D'.curve side')
      hr'_side (D'.nu_mem_curve_iff.mpr h)
  have hside_eq : side' = D'.robberSide r' := D'.eq_robberSide_of_mem hr'_side
  have hx_notD' : x ∉ D'.verts := fun h ↦
    Set.disjoint_left.mp (disjoint_jordanSide_self D'.curve (!side'))
      hx_opp (D'.nu_mem_curve_iff.mpr h)
  intro hnb
  cases x with
  | inr c =>
    obtain ⟨_, w, hwL, hadj_cw⟩ := hnb
    have hwD' : w ∈ robberTerritoryVerts P D'.verts r' :=
      robberTerritoryVerts_anti P hJ_sub r' hwL
    have hw_side : P.ν (.inl w) ∈ jordanSide D'.curve side' :=
      hside_eq ▸ (D'.robberTerritory_subset_jordanSide hr'_notD').1 w hwD'
    have hw_notD' : (.inl w : V ⊕ P.C) ∉ D'.verts :=
      robberTerritoryVerts_disjoint_H P hr'_notD' w hwD'
    exact Set.disjoint_left.mp (disjoint_jordanSide_not D'.curve side')
      (subset_jordanSide_of_mem D'.isJordanCurve
        (isConnected_range (P.γ hadj_cw).continuous).isPreconnected
        (D'.disjoint_range_edge_curve hadj_cw hx_notD' hw_notD').subset_compl_right
        (P.γ hadj_cw).target_mem_range hw_side (P.γ hadj_cw).source_mem_range)
      hx_opp
  | inl z =>
    obtain ⟨_, e, he_adj⟩ := hnb
    obtain ⟨hep, hinter⟩ := (mem_adjEdgesOrig_iff P L_new e).mp he_adj
    have hdisj_D' : Disjoint e.traceVerts D'.verts := by
      rw [Set.disjoint_left]
      intro y hye hyD'
      have hy_eq : y = .inl z := by
        have : y ∈ e.traceVerts ∩ L_new := ⟨hye, hJ_sub hyD'⟩
        rwa [hinter, Set.mem_singleton_iff] at this
      exact hx_notD' (hy_eq ▸ hyD')
    have hconn_e := (isConnected_kiteEdgeTrace P e).isPreconnected
    have hcompl := (D'.edge_disjoint_curve hdisj_D').subset_compl_right
    rcases hep with ⟨hfst, hsndL⟩ | ⟨hsnd, hfstL⟩
    · have hsndD' := robberTerritoryVerts_anti P hJ_sub r' hsndL
      have hsnd_side : P.ν (.inl e.snd) ∈ jordanSide D'.curve side' :=
        hside_eq ▸ (D'.robberTerritory_subset_jordanSide hr'_notD').1 e.snd hsndD'
      have hz_side := subset_jordanSide_of_mem D'.isJordanCurve hconn_e hcompl
        (snd_mem_kiteEdgeTrace P e) hsnd_side (hfst ▸ fst_mem_kiteEdgeTrace P e)
      exact Set.disjoint_left.mp (disjoint_jordanSide_not D'.curve side') hz_side hx_opp
    · have hfstD' := robberTerritoryVerts_anti P hJ_sub r' hfstL
      have hfst_side : P.ν (.inl e.fst) ∈ jordanSide D'.curve side' :=
        hside_eq ▸ (D'.robberTerritory_subset_jordanSide hr'_notD').1 e.fst hfstD'
      have hz_side := subset_jordanSide_of_mem D'.isJordanCurve hconn_e hcompl
        (fst_mem_kiteEdgeTrace P e) hfst_side (hsnd ▸ snd_mem_kiteEdgeTrace P e)
      exact Set.disjoint_left.mp (disjoint_jordanSide_not D'.curve side') hz_side hx_opp

private lemma hasNeighborInRobber_old_of_new {P : PlanarizedOnePlane G} (st : IterationState P)
    {L_new : Set (V ⊕ P.C)} (hL_sub : st.L ⊆ L_new) {r' : V}
    (hr'_L : r' ∈ robberTerritoryVerts P st.L st.r_ref)
    {x : V ⊕ P.C} (hx_L : x ∈ st.L) (hnb_new : HasNeighborInRobber P L_new r' x) :
    x ∈ st.cfg.interface ∧ HasNeighborInRobber P st.cfg.interface st.r_ref x := by
  have hR_sub : robberTerritoryVerts P L_new r' ⊆ robberTerritoryVerts P st.L st.r_ref := by
    rw [← robberTerritoryVerts_eq_of_mem P hr'_L]
    exact robberTerritoryVerts_anti P hL_sub r'
  have hnb_L : HasNeighborInRobber P st.L st.r_ref x := by
    cases x with
    | inr c =>
      obtain ⟨_, w, hw, hadj⟩ := hnb_new
      exact ⟨hx_L, w, hR_sub hw, hadj⟩
    | inl v =>
      obtain ⟨_, e, he_new⟩ := hnb_new
      obtain ⟨hep_new, hinter_new⟩ := (mem_adjEdgesOrig_iff P L_new e).mp he_new
      have hep_L : (e.fst = v ∧ e.snd ∈ robberTerritoryVerts P st.L st.r_ref) ∨
          (e.snd = v ∧ e.fst ∈ robberTerritoryVerts P st.L st.r_ref) := by
        rcases hep_new with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact .inl ⟨h1, hR_sub h2⟩
        · exact .inr ⟨h1, hR_sub h2⟩
      have hv_tr : (.inl v : V ⊕ P.C) ∈ e.traceVerts := by
        rcases hep_L with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact e.inl_fst_mem_traceVerts
        · exact e.inl_snd_mem_traceVerts
      have hinter_L : e.traceVerts ∩ st.L = {.inl v} := by
        refine Set.ext fun y ↦ ⟨fun ⟨hy_tr, hyL⟩ ↦ ?_, fun hy ↦ ?_⟩
        · have : y ∈ e.traceVerts ∩ L_new := ⟨hy_tr, hL_sub hyL⟩
          rwa [hinter_new] at this
        · rw [Set.mem_singleton_iff] at hy
          subst hy
          exact ⟨hv_tr, hx_L⟩
      exact ⟨hx_L, e, (mem_adjEdgesOrig_iff P st.L e).mpr ⟨hep_L, hinter_L⟩⟩
  have hx_J : x ∈ st.cfg.interface := by_contra fun hx_notJ ↦ st.hI3_no x ⟨hx_L, hx_notJ⟩ hnb_L
  exact ⟨hx_J,
    (hasNeighborInRobber_iff_of_subset P st.hJ_sub st.hr_not st.hI3_no hx_J).mp hnb_L⟩

private lemma cycle_case3_p1_step (hconn : G.Connected)
    (P : PlanarizedOnePlane G) (hK : P.HasAllKiteEdges)
    (st : IterationState P)
    (t₁ t₂ : Fin 3) (hne : t₁ ≠ t₂) (T₁ T₂ : TeamSpec G)
    (D : CycleDecomp P) (hcfg : IsCycleConfig P T₁ T₂ D st.r_ref)
    (hst_cfg : st.cfg = .cycle t₁ t₂ hne T₁ T₂ D hcfg)
    (hmore₁ : ∃ u ∈ walkVerts D.p₁, ∃ v ∈ walkVerts D.p₁, u ≠ v ∧
      HasNeighborInRobber P D.verts st.r_ref u ∧ HasNeighborInRobber P D.verts st.r_ref v)
    {c₀ : Fin 21 → V} {r₀ : V} (hact₀ : st.Active c₀ r₀)
    (hcont : ∀ (st' : IterationState P) (c' : Fin 21 → V) (r' : V),
      st.L ⊂ st'.L → st'.Active c' r' → G.toDigraph.CopCapturesFrom 1 c' r') :
    G.toDigraph.CopCapturesFrom 1 c₀ r₀ := by
  have hJ_eq : st.cfg.interface = D.verts := by simp [hst_cfg]
  obtain ⟨cd⟩ := buildCrosscut P T₁ T₂ D hcfg.hr_not hmore₁
  let t₃ : Fin 3 := thirdTeam t₁ t₂
  have ht₃_ne₁ : t₃ ≠ t₁ := thirdTeam_ne_left t₁ t₂
  have ht₃_ne₂ : t₃ ≠ t₂ := thirdTeam_ne_right t₁ t₂
  have ht₃_free : t₃ ∉ st.cfg.activeTeams := by
    simp only [hst_cfg, GuardConfig.activeTeams_cycle, Set.mem_insert_iff, Set.mem_singleton_iff,
      not_or]
    exact ⟨ht₃_ne₁, ht₃_ne₂⟩
  have hval₃ : cd.T₃.ValidOnStep st.robberVerts st.robberStep := by
    simpa only [IterationState.robberVerts_def, IterationState.robberStep_def, hJ_eq] using
      cd.valid_on_D hcfg
  have hw_u_props : P.ν cd.X.w_u ∈ jordanSide D.curve (D.robberSide st.r_ref) ∧
      cd.X.w_u ∉ st.L := by
    have hwu_p₃ : cd.X.w_u ∈ walkVerts cd.X.p₃ := cd.X.p₃.start_mem_support
    have hwu_notD : cd.X.w_u ∉ D.verts := cd.X.hdisj₃ cd.X.w_u hwu_p₃
    cases hwu_eq : cd.X.w_u with
    | inl z =>
      have hzR := (cd.inl_mem_p₃_mem_R (by rw [← hwu_eq]; exact hwu_p₃)).1
      exact ⟨(D.robberTerritory_subset_jordanSide hcfg.hr_not).1 z hzR,
        notMem_L_of_inl_mem_robber st (st.robberVerts_def.symm ▸ hJ_eq.symm ▸ hzR)⟩
    | inr c =>
      obtain ⟨e, heE, hcr, -, -, -⟩ :=
        exists_crossed_edge_of_inr_mem_shortcutLiftWalk_support P cd.p'
          (cd.hp₃_sub (.inr c) (by rw [← hwu_eq]; exact hwu_p₃))
      have hex_adj : ∃ z₀ ∈ robberTerritoryVerts P D.verts st.r_ref,
          P.pGraph.Adj (.inr c) (.inl z₀) := by
        rcases cd.edge_has_R_endpoint heE with hfstR | hsndR
        · exact ⟨e.fst, hfstR, e.dummy_adj_fst hcr⟩
        · exact ⟨e.snd, hsndR, e.dummy_adj_snd hcr⟩
      obtain ⟨z₀, hz₀R, hadj_cz₀⟩ := hex_adj
      have hz₀_side := (D.robberTerritory_subset_jordanSide hcfg.hr_not).1 z₀ hz₀R
      have hz₀_notD := robberTerritoryVerts_disjoint_H P hcfg.hr_not z₀ hz₀R
      have hc_notD : (.inr c : V ⊕ P.C) ∉ D.verts := hwu_eq ▸ hwu_notD
      have hc_side : P.ν (.inr c) ∈ jordanSide D.curve (D.robberSide st.r_ref) :=
        subset_jordanSide_of_mem D.isJordanCurve
          (isConnected_range (P.γ hadj_cz₀).continuous).isPreconnected
          (D.disjoint_range_edge_curve hadj_cz₀ hc_notD hz₀_notD).subset_compl_right
          (P.γ hadj_cz₀).target_mem_range hz₀_side (P.γ hadj_cz₀).source_mem_range
      exact ⟨hc_side, notMem_L_of_inr_adj_robber st (hJ_eq.symm ▸ hc_notD)
        (st.robberVerts_def.symm ▸ hJ_eq.symm ▸ hz₀R) hadj_cz₀⟩
  obtain ⟨side_L, side_R, _, hsplit, hLsub, hRsub, _, hmid, hp₂_opp, hmid_opp⟩ :=
    cd.X.exists_sides_DL_DR hw_u_props.1
  let L_new : Set (V ⊕ P.C) := st.L ∪ walkVerts cd.X.p₃
  have hssub : st.L ⊂ L_new :=
    ⟨Set.subset_union_left, fun hsub ↦ hw_u_props.2 (hsub (.inr cd.X.p₃.start_mem_support))⟩
  refine st.sync_free_team hconn t₃ ht₃_free cd.T₃ hval₃ hact₀ ?_
  intro c' r_prev' r' hr_prev' hr' hstep' hnocap' hsync_cfg hsync₃
  have hr_prev'_D : r_prev' ∈ robberTerritoryVerts P D.verts st.r_ref := hJ_eq ▸ hr_prev'
  have hr'_D : r' ∈ robberTerritoryVerts P D.verts st.r_ref := hJ_eq ▸ hr'
  have hr'_L : r' ∈ robberTerritoryVerts P st.L st.r_ref := st.robberVerts_eq_L ▸ hr'
  rw [hst_cfg, GuardConfig.synced_cycle] at hsync_cfg
  obtain ⟨hsync₁, hsync₂⟩ := hsync_cfg
  have hnocap₃ : ¬ CapturesImmediately G (teamSub c' t₃) r' :=
    fun h ↦ hnocap' (capturesImmediately_of_teamSub h)
  have hr_prev'_notP3 : (.inl r_prev' : V ⊕ P.C) ∉ walkVerts cd.X.p₃ :=
    fun hm ↦ hsync₃.notMem_support (cd.inl_mem_p₃_mem_R hm).2
  have hr'_notP3 : (.inl r' : V ⊕ P.C) ∉ walkVerts cd.X.p₃ := by
    intro hm
    rcases hstep' with rfl | hst
    · exact hr_prev'_notP3 hm
    · exact hnocap₃ ⟨⟨2, by decide⟩, hsync₃.primary_eq ▸
        claim_G_vertices_P3_guarded hcfg cd hr_prev'_D (st.robberStep_le hst) hm⟩
  have hr'_notLnew : (.inl r' : V ⊕ P.C) ∉ L_new :=
    fun h ↦ h.elim (notMem_L_of_inl_mem_robber st hr') hr'_notP3
  have hstep_DP3 : r' = r_prev' ∨
      (robberAmbientGraph P (D.verts ∪ walkVerts cd.X.p₃)).Adj r_prev' r' := by
    rcases hstep' with rfl | hst
    · exact .inl rfl
    · rw [st.robberStep_def, hJ_eq] at hst
      obtain ⟨e, he_R, hp_e⟩ := (graphOfEdges_adj_iff P _).mp hst
      obtain ⟨he_disjD, _, _⟩ := (mem_robberTerritoryEdges_iff P D.verts e).mp he_R
      refine .inr ((graphOfEdges_adj_iff P _).mpr ⟨e, ?_, hp_e⟩)
      rw [mem_nonCopEdges_iff, Set.disjoint_left]
      rintro x hxe (hxD | hxP3)
      · exact Set.disjoint_left.mp he_disjD hxe hxD
      · cases x with
        | inl z =>
          have hz := (e.mem_traceVerts_inl_iff z).mp hxe
          rw [KiteEdge.edgePair_def] at hp_e
          rcases Sym2.eq_iff.mp hp_e with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rcases hz with rfl | rfl
            · exact hr_prev'_notP3 (h1 ▸ hxP3)
            · exact hr'_notP3 (h2 ▸ hxP3)
          · rcases hz with rfl | rfl
            · exact hr'_notP3 (h1 ▸ hxP3)
            · exact hr_prev'_notP3 (h2 ▸ hxP3)
        | inr d =>
          have hcr := (e.mem_traceVerts_inr_iff d).mp hxe
          have hopp0 := isOpposite_of_crossing_eq_some hcr
          have hopp : (P.quad d).IsOpposite r_prev' r' := by
            rw [KiteEdge.edgePair_def] at hp_e
            rcases Sym2.eq_iff.mp hp_e with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact h1 ▸ h2 ▸ hopp0
            · exact (h1 ▸ h2 ▸ hopp0).symm
          exact hnocap₃ (claim_lockstep_tertiary_cop_cycle_case hK hcfg cd hr_prev'_D
            (robberTerritory_le P D.verts st.r_ref hst) hsync₃ hxP3 hopp)
  have hr'_sideD : P.ν (.inl r') ∈ jordanSide D.curve (D.robberSide st.r_ref) :=
    (D.robberTerritory_subset_jordanSide hcfg.hr_not).1 r' hr'_D
  rcases cd.X.robber_in_DL_or_DR hsplit hr'_sideD hr'_notP3 with hr'_DL | hr'_DR
  · -- Case (a): robber lies in `jordanSide cd.X.D_L.curve side_L`.
    have hr'_notDL : (.inl r' : V ⊕ P.C) ∉ cd.X.D_L.verts := fun h ↦
      Set.disjoint_left.mp (disjoint_jordanSide_self cd.X.D_L.curve side_L)
        hr'_DL (cd.X.D_L.nu_mem_curve_iff.mpr h)
    obtain ⟨hR_sub_DL, hG_le_DL⟩ := subdomain_robberTerritory_subset hLsub hr'_D hr'_DL
    have hDL_sub_DP3 : cd.X.D_L.verts ⊆ D.verts ∪ walkVerts cd.X.p₃ := by
      rintro x (hx_mid | hx_p3)
      · exact .inl (.inl (cd.X.mem_p₁_support_of_mid hx_mid))
      · exact .inr hx_p3
    have hDL_sub_Lnew : cd.X.D_L.verts ⊆ L_new :=
      hDL_sub_DP3.trans (Set.union_subset_union_left _ (hJ_eq ▸ st.hJ_sub))
    have hcfg_L : IsCycleConfig P T₁ cd.T₃ cd.X.D_L r' :=
      { hr_not := hr'_notDL
        valid₁ := hcfg.valid₁.anti hR_sub_DL fun _ _ _ _ h ↦ hG_le_DL h
        valid₂ := (cd.valid_on_D hcfg).anti hR_sub_DL fun _ _ _ _ h ↦ hG_le_DL h
        primary₁_guards_G := fun r_p hr_p r hadj e hp_e hr_mid _ hnd ↦ by
          have hr_pD := hR_sub_DL hr_p
          have hdisj₂ := cd.X.case_a_no_cross_P2 hp₂_opp hr'_DL hr_p hr_mid hp_e
          refine hcfg.primary₁_guards_G r_p hr_pD r hadj e hp_e
            (cd.X.mem_p₁_support_of_mid hr_mid) hdisj₂ fun d hd_p₁ hopp ↦ ?_
          have hadj_dr : P.pGraph.Adj (.inr d) (.inl r_p) :=
            (P.dummy_adj_iff d r_p).mpr hopp.left_mem_endpoints
          have hnb_d : HasNeighborInRobber P D.verts st.r_ref (.inr d) :=
            ⟨.inl hd_p₁, r_p, hr_pD, hadj_dr⟩
          have hd_mid : (.inr d : V ⊕ P.C) ∈ cd.X.p₁_mid.support := by
            rw [mem_walkVerts_iff, cd.X.hp₁_eq, SimpleGraph.Walk.mem_support_append_iff,
              SimpleGraph.Walk.mem_support_append_iff] at hd_p₁
            rcases hd_p₁ with hd_pre | hm | hd_post
            · rw [cd.hu_first (.inr d) hd_pre hnb_d]
              exact cd.X.p₁_mid.start_mem_support
            · exact hm
            · rw [cd.hv_last (.inr d) hd_post hnb_d]
              exact cd.X.p₁_mid.end_mem_support
          exact (hnd d hd_mid hopp).mono fun w hw ↦ ⟨hR_sub_DL hw.1, hw.2⟩
        team₁_guards_dummy := fun r_p hr_p r hadj c₇ hs ⟨d, hd_mid, hopp⟩ ↦
          hcfg.team₁_guards_dummy r_p (hR_sub_DL hr_p) r hadj c₇ hs
            ⟨d, cd.X.mem_p₁_support_of_mid hd_mid, hopp⟩
        primary₂_guards_G := fun r_p hr_p r hadj _ _ hr_p3 _ _ ↦
          claim_G_vertices_P3_guarded hcfg cd (hR_sub_DL hr_p) hadj hr_p3
        team₂_guards_dummy := fun r_p hr_p r hadj c₇ hs ⟨d, hd_p3, hopp⟩ ↦
          claim_lockstep_tertiary_cop_cycle_case hK hcfg cd (hR_sub_DL hr_p) hadj hs hd_p3 hopp }
    have hI3_no_L : ∀ x ∈ L_new \ cd.X.D_L.verts, ¬ HasNeighborInRobber P L_new r' x := by
      rintro x ⟨hx_Lnew, hx_notDL⟩ hnb_new
      have hx_L : x ∈ st.L := hx_Lnew.resolve_right fun hx_p3 ↦ hx_notDL (.inr hx_p3)
      obtain ⟨hx_J, hnb_D⟩ :=
        hasNeighborInRobber_old_of_new st Set.subset_union_left hr'_L hx_L hnb_new
      rw [hJ_eq] at hx_J hnb_D
      rcases hx_J with hx_p₁ | hx_p₂
      · rw [cd.X.hp₁_eq, SimpleGraph.Walk.mem_support_append_iff,
          SimpleGraph.Walk.mem_support_append_iff] at hx_p₁
        rcases hx_p₁ with hx_pre | hx_mid | hx_post
        · exact hx_notDL (.inl (cd.hu_first x hx_pre hnb_D ▸ cd.X.p₁_mid.start_mem_support))
        · exact hx_notDL (.inl hx_mid)
        · exact hx_notDL (.inl (cd.hv_last x hx_post hnb_D ▸ cd.X.p₁_mid.end_mem_support))
      · exact no_hasNeighborInRobber_of_opposite_side cd.X.D_L hDL_sub_Lnew hr'_DL
          (hp₂_opp x hx_p₂) hnb_new
    let st' : IterationState P :=
      { L := L_new
        r_ref := r'
        cfg := .cycle t₁ t₃ ht₃_ne₁.symm T₁ cd.T₃ cd.X.D_L hcfg_L
        hJ_sub := hDL_sub_Lnew
        hr_not := hr'_notLnew
        hI3_eq := robberTerritoryVerts_eq_of_no_extra_neighbor P hDL_sub_Lnew hr'_notLnew hI3_no_L
        hI3_no := hI3_no_L }
    have hstep_DL : r_prev' ∈ st'.robberVerts ∧
        (r' = r_prev' ∨ st'.robberStep r_prev' r') := by
      rcases hstep_DP3 with rfl | hamb
      · exact ⟨mem_robberTerritoryVerts_self P _ r', .inl rfl⟩
      · have hamb_DL : (robberAmbientGraph P cd.X.D_L.verts).Adj r_prev' r' :=
          robberAmbientGraph_anti P hDL_sub_DP3 hamb
        have hr_prev_DL : r_prev' ∈ robberTerritoryVerts P cd.X.D_L.verts r' :=
          hamb_DL.symm.reachable
        exact ⟨hr_prev_DL, .inr ((robberTerritory_adj_iff P _).mpr
          ⟨hr_prev_DL, mem_robberTerritoryVerts_self P _ r', hamb_DL⟩)⟩
    exact hcont st' c' r' hssub ⟨r_prev', hstep_DL.1, hstep_DL.2, hsync₁, hsync₃⟩
  · -- Case (b): robber lies in `jordanSide cd.X.D_R.curve side_R`.
    have hr'_notDR : (.inl r' : V ⊕ P.C) ∉ cd.X.D_R.verts := fun h ↦
      Set.disjoint_left.mp (disjoint_jordanSide_self cd.X.D_R.curve side_R)
        hr'_DR (cd.X.D_R.nu_mem_curve_iff.mpr h)
    obtain ⟨hR_sub_DR, hG_le_DR⟩ := subdomain_robberTerritory_subset hRsub hr'_D hr'_DR
    obtain ⟨hdummy_plus, hprim_plus⟩ :=
      claim_robber_in_DR_P3_plus hK hcfg cd hRsub hmid hmid_opp hr'_D hr'_DR
    have hDR_sub_DP3 : cd.X.D_R.verts ⊆ D.verts ∪ walkVerts cd.X.p₃ := by
      rintro x (hx_plus | hx_p2)
      · rcases cd.X.mem_p₃_plus_support_iff.mp hx_plus with h1 | h2 | h3
        · exact .inl (.inl (cd.X.mem_p₁_support_of_pre h1))
        · exact .inr h2
        · exact .inl (.inl (cd.X.mem_p₁_support_of_post h3))
      · exact .inl (.inr hx_p2)
    have hDR_sub_Lnew : cd.X.D_R.verts ⊆ L_new :=
      hDR_sub_DP3.trans (Set.union_subset_union_left _ (hJ_eq ▸ st.hJ_sub))
    have hcfg_R : IsCycleConfig P cd.T₃ T₂ cd.X.D_R r' :=
      { hr_not := hr'_notDR
        valid₁ := (cd.valid_on_D hcfg).anti hR_sub_DR fun _ _ _ _ h ↦ hG_le_DR h
        valid₂ := hcfg.valid₂.anti hR_sub_DR fun _ _ _ _ h ↦ hG_le_DR h
        primary₁_guards_G := hprim_plus
        team₁_guards_dummy := hdummy_plus
        primary₂_guards_G := fun r_p hr_p r hadj e hp_e hr_p2 hdisj_plus hnd ↦
          hcfg.primary₂_guards_G r_p (hR_sub_DR hr_p) r hadj e hp_e hr_p2
            (cd.X.case_b_no_cross_P1 hmid_opp hr'_DR hr_p hr_p2 hp_e hdisj_plus)
            fun d hd_p2 hopp ↦ (hnd d hd_p2 hopp).mono fun w hw ↦ ⟨hR_sub_DR hw.1, hw.2⟩
        team₂_guards_dummy := fun r_p hr_p r hadj c₇ hs hd ↦
          hcfg.team₂_guards_dummy r_p (hR_sub_DR hr_p) r hadj c₇ hs hd }
    have hI3_no_R : ∀ x ∈ L_new \ cd.X.D_R.verts, ¬ HasNeighborInRobber P L_new r' x := by
      rintro x ⟨hx_Lnew, hx_notDR⟩ hnb_new
      have hx_L : x ∈ st.L := hx_Lnew.resolve_right fun hx_p3 ↦
        hx_notDR (.inl (cd.X.mem_p₃_plus_support_iff.mpr (.inr (.inl hx_p3))))
      obtain ⟨hx_J, _⟩ :=
        hasNeighborInRobber_old_of_new st Set.subset_union_left hr'_L hx_L hnb_new
      rw [hJ_eq] at hx_J
      rcases hx_J with hx_p₁ | hx_p₂
      · rw [cd.X.hp₁_eq, SimpleGraph.Walk.mem_support_append_iff,
          SimpleGraph.Walk.mem_support_append_iff] at hx_p₁
        rcases hx_p₁ with hx_pre | hx_mid | hx_post
        · exact hx_notDR (.inl (cd.X.mem_p₃_plus_support_iff.mpr (.inl hx_pre)))
        · have hxu : x ≠ cd.X.u := fun h ↦
            hx_notDR (.inl (cd.X.mem_p₃_plus_support_iff.mpr
              (.inl (h ▸ cd.X.p₁_pre.end_mem_support))))
          have hxv : x ≠ cd.X.v := fun h ↦
            hx_notDR (.inl (cd.X.mem_p₃_plus_support_iff.mpr
              (.inr (.inr (h ▸ cd.X.p₁_post.start_mem_support)))))
          exact no_hasNeighborInRobber_of_opposite_side cd.X.D_R hDR_sub_Lnew hr'_DR
            (hmid_opp x hx_mid hxu hxv) hnb_new
        · exact hx_notDR (.inl (cd.X.mem_p₃_plus_support_iff.mpr (.inr (.inr hx_post))))
      · exact hx_notDR (.inr hx_p₂)
    let st' : IterationState P :=
      { L := L_new
        r_ref := r'
        cfg := .cycle t₃ t₂ ht₃_ne₂ cd.T₃ T₂ cd.X.D_R hcfg_R
        hJ_sub := hDR_sub_Lnew
        hr_not := hr'_notLnew
        hI3_eq := robberTerritoryVerts_eq_of_no_extra_neighbor P hDR_sub_Lnew hr'_notLnew hI3_no_R
        hI3_no := hI3_no_R }
    have hstep_DR : r_prev' ∈ st'.robberVerts ∧
        (r' = r_prev' ∨ st'.robberStep r_prev' r') := by
      rcases hstep_DP3 with rfl | hamb
      · exact ⟨mem_robberTerritoryVerts_self P _ r', .inl rfl⟩
      · have hamb_DR : (robberAmbientGraph P cd.X.D_R.verts).Adj r_prev' r' :=
          robberAmbientGraph_anti P hDR_sub_DP3 hamb
        have hr_prev_DR : r_prev' ∈ robberTerritoryVerts P cd.X.D_R.verts r' :=
          hamb_DR.symm.reachable
        exact ⟨hr_prev_DR, .inr ((robberTerritory_adj_iff P _).mpr
          ⟨hr_prev_DR, mem_robberTerritoryVerts_self P _ r', hamb_DR⟩)⟩
    exact hcont st' c' r' hssub ⟨r_prev', hstep_DR.1, hstep_DR.2, hsync₃, hsync₂⟩

/-- Case 3 of $\mathbb{C}$-configuration: when either `D.p₁` or `D.p₂` contains at least two
distinct vertices with neighbors in the robber territory, the cops construct an interior crosscut,
transition to guarding either the left sub-cycle `D_L` or the right sub-cycle `D_R` in
$\mathbb{C}$-configuration, and strictly enlarge the cumulative guarded set `st.L`. -/
theorem cycle_case3_step {V : Type u} {G : SimpleGraph V} (hconn : G.Connected)
    (P : PlanarizedOnePlane G) (hK : P.HasAllKiteEdges)
    (st : IterationState P)
    (t₁ t₂ : Fin 3) (hne : t₁ ≠ t₂) (T₁ T₂ : TeamSpec G)
    (D : CycleDecomp P) (hcfg : IsCycleConfig P T₁ T₂ D st.r_ref)
    (hst_cfg : st.cfg = .cycle t₁ t₂ hne T₁ T₂ D hcfg)
    (hmore : (∃ u ∈ walkVerts D.p₁, ∃ v ∈ walkVerts D.p₁, u ≠ v ∧
        HasNeighborInRobber P D.verts st.r_ref u ∧ HasNeighborInRobber P D.verts st.r_ref v) ∨
      (∃ u ∈ walkVerts D.p₂, ∃ v ∈ walkVerts D.p₂, u ≠ v ∧
        HasNeighborInRobber P D.verts st.r_ref u ∧ HasNeighborInRobber P D.verts st.r_ref v))
    {c₀ : Fin 21 → V} {r₀ : V} (hact₀ : st.Active c₀ r₀)
    (hcont : ∀ (st' : IterationState P) (c' : Fin 21 → V) (r' : V),
      st.L ⊂ st'.L → st'.Active c' r' → G.toDigraph.CopCapturesFrom 1 c' r') :
    G.toDigraph.CopCapturesFrom 1 c₀ r₀ := by
  rcases hmore with hmore₁ | hmore₂
  · exact cycle_case3_p1_step hconn P hK st t₁ t₂ hne T₁ T₂ D hcfg hst_cfg hmore₁ hact₀ hcont
  · let st_swap : IterationState P :=
      { L := st.L
        r_ref := st.r_ref
        cfg := .cycle t₂ t₁ hne.symm T₂ T₁ D.swap hcfg.swap
        hJ_sub := by
          simpa only [GuardConfig.interface_cycle, D.swap_verts, hst_cfg] using st.hJ_sub
        hr_not := st.hr_not
        hI3_eq := by
          simpa only [GuardConfig.interface_cycle, D.swap_verts, hst_cfg] using st.hI3_eq
        hI3_no := by
          simpa only [GuardConfig.interface_cycle, D.swap_verts, hst_cfg] using st.hI3_no }
    have hact_swap : st_swap.Active c₀ r₀ := by
      obtain ⟨r_prev, hr_prev, hstep, hsync⟩ := hact₀
      rw [hst_cfg, GuardConfig.synced_cycle] at hsync
      refine ⟨r_prev, ?_, ?_, hsync.2, hsync.1⟩
      · dsimp only [st_swap]
        simpa only [IterationState.robberVerts_def, GuardConfig.interface_cycle,
          D.swap_verts, hst_cfg] using hr_prev
      · dsimp only [st_swap]
        simpa only [IterationState.robberStep_def, GuardConfig.interface_cycle,
          D.swap_verts, hst_cfg] using hstep
    obtain ⟨u, hu, v, hv, huv, hu_nb, hv_nb⟩ := hmore₂
    exact cycle_case3_p1_step hconn P hK st_swap t₂ t₁ hne.symm T₂ T₁ D.swap hcfg.swap rfl
      ⟨u, hu, v, hv, huv,
        by simpa only [D.swap_verts] using hu_nb,
        by simpa only [D.swap_verts] using hv_nb⟩
      hact_swap hcont

/-- **Master $\mathbb{C}$-Configuration Step**: from any active iteration state whose active
configuration is a $\mathbb{C}$-configuration `.cycle t₁ t₂ hne T₁ T₂ D hcfg`, either a single
vertex of `D` has a neighbor in the robber territory (`single_neighbor_step`), or a single
vertex on `D.p₁` and a single vertex on `D.p₂` have neighbors in the robber territory
(`cycle_case2_step`), or one of `D.p₁`, `D.p₂` has at least two vertices with neighbors in the
robber territory (`cycle_case3_step`), in every case strictly enlarging `st.L` and maintaining all
iteration invariants. -/
theorem cycle_config_step {V : Type u} {G : SimpleGraph V} (hconn : G.Connected)
    (P : PlanarizedOnePlane G) (hK : P.HasAllKiteEdges)
    (st : IterationState P) (t₁ t₂ : Fin 3) (hne : t₁ ≠ t₂) (T₁ T₂ : TeamSpec G)
    (D : CycleDecomp P) (hcfg : IsCycleConfig P T₁ T₂ D st.r_ref)
    (hst_cfg : st.cfg = .cycle t₁ t₂ hne T₁ T₂ D hcfg)
    {c₀ : Fin 21 → V} {r₀ : V} (hact₀ : st.Active c₀ r₀)
    (hcont : ∀ (st' : IterationState P) (c' : Fin 21 → V) (r' : V),
      st.L ⊂ st'.L → st'.Active c' r' → G.toDigraph.CopCapturesFrom 1 c' r') :
    G.toDigraph.CopCapturesFrom 1 c₀ r₀ := by
  have hJ_eq : st.cfg.interface = D.verts := by simp [hst_cfg]
  obtain ⟨a, ha_mem, ha_nb⟩ :=
    exists_hasNeighborInRobber P hconn st.cfg.interface_nonempty st.cfg.hr_not
  by_cases huniq₁ : ∀ x ∈ st.cfg.interface,
      HasNeighborInRobber P st.cfg.interface st.r_ref x → x = a
  · have ht₃_free : thirdTeam t₁ t₂ ∉ st.cfg.activeTeams := by
      simp only [hst_cfg, GuardConfig.activeTeams_cycle, Set.mem_insert_iff,
        Set.mem_singleton_iff, not_or]
      exact ⟨thirdTeam_ne_left t₁ t₂, thirdTeam_ne_right t₁ t₂⟩
    exact single_neighbor_step hconn P hK st (thirdTeam t₁ t₂) ht₃_free
      ha_mem ha_nb huniq₁ hact₀ hcont
  · push Not at huniq₁
    obtain ⟨b, hb_mem, hb_nb, hba⟩ := huniq₁
    rw [hJ_eq] at ha_mem ha_nb hb_mem hb_nb
    have hsplit_pair : ∀ {x₁ x₂ : V ⊕ P.C},
        x₁ ∈ walkVerts D.p₁ → x₂ ∈ walkVerts D.p₂ →
        HasNeighborInRobber P D.verts st.r_ref x₁ →
        HasNeighborInRobber P D.verts st.r_ref x₂ →
        G.toDigraph.CopCapturesFrom 1 c₀ r₀ := by
      intro x₁ x₂ hx₁ hx₂ hx₁_nb hx₂_nb
      by_cases huniq₂ : ∀ x ∈ D.verts,
          HasNeighborInRobber P D.verts st.r_ref x → x = x₁ ∨ x = x₂
      · exact cycle_case2_step hconn P hK st t₁ t₂ hne T₁ T₂ D hcfg hst_cfg
          hx₁ hx₂ hx₁_nb hx₂_nb huniq₂ hact₀ hcont
      · push Not at huniq₂
        obtain ⟨c, hc_mem, hc_nb, hcx₁, hcx₂⟩ := huniq₂
        rcases hc_mem with hc₁ | hc₂
        · exact cycle_case3_step hconn P hK st t₁ t₂ hne T₁ T₂ D hcfg hst_cfg
            (.inl ⟨x₁, hx₁, c, hc₁, hcx₁.symm, hx₁_nb, hc_nb⟩) hact₀ hcont
        · exact cycle_case3_step hconn P hK st t₁ t₂ hne T₁ T₂ D hcfg hst_cfg
            (.inr ⟨x₂, hx₂, c, hc₂, hcx₂.symm, hx₂_nb, hc_nb⟩) hact₀ hcont
    rcases ha_mem with ha₁ | ha₂ <;> rcases hb_mem with hb₁ | hb₂
    · exact cycle_case3_step hconn P hK st t₁ t₂ hne T₁ T₂ D hcfg hst_cfg
        (.inl ⟨a, ha₁, b, hb₁, hba.symm, ha_nb, hb_nb⟩) hact₀ hcont
    · exact hsplit_pair ha₁ hb₂ ha_nb hb_nb
    · exact hsplit_pair hb₁ ha₂ hb_nb ha_nb
    · exact cycle_case3_step hconn P hK st t₁ t₂ hne T₁ T₂ D hcfg hst_cfg
        (.inr ⟨a, ha₂, b, hb₂, hba.symm, ha_nb, hb_nb⟩) hact₀ hcont

end CycleCase3

end Papers.arxiv_2409_16279

end
