module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Hamann, Karl Heuer, "An End Degree
   for Digraphs", arXiv:2412.01514, https://arxiv.org/abs/2412.01514, DOI:
   https://doi.org/10.1002/jgt.70084. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_01514.EndSequenceLemmas

/-!
# End-Exhausting Sequences and Subordinate Ends (`\label{lem:sequence}`)

Formalization of Lemma `\label{lem:sequence}` (`End-degree_arx_v2.tex`, Section 5, lines 796–843)
of Matthias Hamann and Karl Heuer, *"An end degree for digraphs"* (`arXiv:2412.01514v2`).

## Main declarations

- `Papers.«arxiv-2412.01514».lem_sequence`:
  Lemma `\label{lem:sequence}`, showing that for any `ω`-exhausting sequence `(U_i)_{i ∈ ℕ}` of
  uniformly bounded cardinality, every `η ∈ ω⁻` either is separated from `ω` by a finite vertex
  set contained in cofinitely many `U_i` (`∀ᶠ i`) or admits `(U_i)_{i ∈ ℕ}` as an `η`-exhausting
  sequence, and `dominatingVertices ω` (`dom(ω)`) is separated from `ω` by a finite vertex set
  contained in cofinitely many `U_i` (`∀ᶠ i`).

## Source correspondence

- `End-degree_arx_v2.tex`, Section 5 (`\label{lem:sequence}`,
  lines 796–843): `lem_sequence`.

-/

@[expose] public section

namespace Papers.arxiv_2412_01514

open Digraph Finset Function Relation Set

section SequenceSeparation
variable {V : Type*}

private def shiftParamRay' {D : Digraph V} (r : ParamRay D) (k : ℕ) : ParamRay D where
  toFun n := r (k + n)
  injective' _ _ h := by have := r.injective' h; omega
  adj' n := by simpa [Nat.add_assoc] using r.adj' (k + n)

private lemma shiftParamRay'_toSubgraph {D : Digraph V} (r : ParamRay D) (k : ℕ) :
    (shiftParamRay' r k).toSubgraph = r.toSubgraph.rayTail (r k) := by
  rw [ParamRay.rayTail_eq]
  ext u v
  · simp only [ParamRay.toSubgraph_verts, Set.mem_range, shiftParamRay']
    exact ⟨by rintro ⟨n, rfl⟩; exact ⟨n, congrArg r.toFun (Nat.add_comm n k)⟩,
      by rintro ⟨n, rfl⟩; exact ⟨n, congrArg r.toFun (Nat.add_comm k n)⟩⟩
  · simp only [ParamRay.toSubgraph_adj, shiftParamRay']
    exact ⟨by rintro ⟨n, rfl, rfl⟩; exact ⟨n, congrArg r.toFun (Nat.add_comm n k),
        congrArg r.toFun (by omega)⟩,
      by rintro ⟨n, rfl, rfl⟩; exact ⟨n, congrArg r.toFun (Nat.add_comm k n),
        congrArg r.toFun (by omega)⟩⟩

private lemma paramRay_avoid_step_walk' {D : Digraph V} (r : ParamRay D) {S : Set V}
    {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) (hnotS : ∀ s, t₁ ≤ s → s ≤ t₂ → r s ∉ S) :
    TauCeti.ReachableAvoiding D.AdjHom S (r t₁) (r t₂) := by
  obtain ⟨δ, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction δ with
  | zero => exact TauCeti.ReachableAvoiding.refl (hnotS t₁ le_rfl le_rfl)
  | succ s ih =>
    have h1 : ∀ u, t₁ ≤ u → u ≤ t₁ + s → r u ∉ S := fun u h1 h2 ↦ hnotS u h1 (by omega)
    have h2 : r (t₁ + s + 1) ∉ S := hnotS (t₁ + s + 1) (by omega) (by omega)
    exact (ih h1).tail ⟨r.adj' (t₁ + s)⟩ h2

private lemma finite_eventually_mem_U {U : ℕ → Finset V}
    (hU_bdd : ∃ k : ℕ, ∀ i : ℕ, (U i).card ≤ k) :
    {v : V | ∀ᶠ i in Filter.atTop, v ∈ (U i : Set V)}.Finite := by
  classical
  obtain ⟨k, hk⟩ := hU_bdd
  by_contra hinf
  have hinf' : {v : V | ∀ᶠ i in Filter.atTop, v ∈ (U i : Set V)}.Infinite := hinf
  obtain ⟨F, hF_sub, hF_card⟩ := hinf'.exists_subset_card_eq (k + 1)
  have hev : ∀ᶠ i in Filter.atTop, ∀ v ∈ F, v ∈ (U i : Set V) := by
    rw [Filter.eventually_all_finset]
    intro v hv; exact hF_sub (Finset.mem_coe.mpr hv)
  obtain ⟨i, hi⟩ := hev.exists
  have hsub : F ⊆ U i := fun v hv ↦ Finset.mem_coe.mp (hi v hv)
  have hle := Finset.card_le_card hsub
  have := hk i; omega

private lemma exists_suffix_avoiding_U_of_walk {D : Digraph V}
    {U : ℕ → Finset V} {u₀ z : V} {n₀ : ℕ} (hu₀ : u₀ ∈ (U n₀ : Set V))
    (p : ParamDipath D) (hps : p.startVertex = u₀) (hpe : p.endVertex = z)
    (hp_not_cofin : ∀ i : Fin (p.len + 1), ¬ ∀ᶠ m in Filter.atTop, p.toFun i ∈ (U m : Set V)) :
    ∃ (j k : ℕ) (u_last : V) (q : ParamDipath D),
      n₀ ≤ j ∧ j < k ∧ u_last ∈ (U j : Set V) ∧
      q.startVertex = u_last ∧ q.endVertex = z ∧
      Disjoint q.toSubgraph.verts (U k : Set V) := by
  classical
  let idx_inf : Finset (Fin (p.len + 1)) :=
    Finset.univ.filter fun i ↦ ∃ᶠ m in Filter.atTop, p.toFun i ∈ (U m : Set V)
  by_cases hne : idx_inf.Nonempty
  · let i_last := idx_inf.max' hne
    have hi_freq : ∃ᶠ m in Filter.atTop, p.toFun i_last ∈ (U m : Set V) :=
      (Finset.mem_filter.mp (Finset.max'_mem idx_inf hne)).2
    obtain ⟨j, hj_mem, hj_ge⟩ := (hi_freq.and_eventually (Filter.eventually_ge_atTop n₀)).exists
    let q := paramDipathDrop p i_last
    have hq_after : ∀ᶠ k in Filter.atTop,
        ∀ a : Fin (q.len + 1), a ≠ 0 → q.toFun a ∉ (U k : Set V) := by
      rw [Filter.eventually_all]; intro a
      by_cases ha0 : a = 0
      · subst ha0; exact Filter.Eventually.of_forall fun _ h ↦ (h rfl).elim
      · have hlt_len : i_last.1 + a.1 < p.len + 1 := by
          have ha_lt := a.2; have hi_lt := i_last.2
          change a.1 < p.len - i_last.1 + 1 at ha_lt; omega
        let idx_a : Fin (p.len + 1) := ⟨i_last.1 + a.1, hlt_len⟩
        have hnot_inf : ¬ ∃ᶠ m in Filter.atTop, p.toFun idx_a ∈ (U m : Set V) := fun hfreq ↦ by
          have hle := Finset.le_max' idx_inf idx_a
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfreq⟩)
          have ha_pos : 0 < a.1 := Fin.pos_of_ne_zero ha0
          have hle_val : idx_a.1 ≤ i_last.1 := hle
          dsimp [idx_a] at hle_val; omega
        exact (Filter.not_frequently.mp hnot_inf).mono fun k hk _ ↦ hk
    have h0_freq : ∃ᶠ k in Filter.atTop, p.toFun i_last ∉ (U k : Set V) :=
      Filter.not_eventually.mp (hp_not_cofin i_last)
    obtain ⟨k, ⟨hk0, hka⟩, hk_gt⟩ :=
      ((h0_freq.and_eventually hq_after).and_eventually (Filter.eventually_gt_atTop j)).exists
    refine ⟨j, k, p.toFun i_last, q, hj_ge, hk_gt, hj_mem, ?_, ?_, ?_⟩
    · exact congrArg p.toFun (Fin.ext (Nat.add_zero i_last.1))
    · rw [← hpe]
      exact congrArg p.toFun (Fin.ext (Nat.add_sub_of_le (Nat.le_of_lt_succ i_last.2)))
    · rw [Set.disjoint_left]; rintro _ ⟨a, rfl⟩ haU
      by_cases ha0 : a = 0
      · subst ha0; exact hk0 haU
      · exact hka a ha0 haU
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hall_ev : ∀ᶠ k in Filter.atTop, ∀ i : Fin (p.len + 1), p.toFun i ∉ (U k : Set V) := by
      rw [Filter.eventually_all]; intro i
      have hnot_mem : i ∉ idx_inf := by rw [hne]; exact Finset.notMem_empty i
      exact Filter.not_frequently.mp fun h ↦ hnot_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    obtain ⟨k, hk_all, hk_gt⟩ := (hall_ev.and (Filter.eventually_gt_atTop n₀)).exists
    refine ⟨n₀, k, u₀, p, le_rfl, hk_gt, hu₀, hps, hpe, ?_⟩
    rw [Set.disjoint_left]; rintro _ ⟨i, rfl⟩ hiU; exact hk_all i hiU

private lemma walk_drop_avoiding_finset {D : Digraph V} (q : ParamDipath D) (F : Finset V)
    (hdisj : Disjoint q.toSubgraph.verts (F : Set V)) :
    ReflTransGen (Subgraph.deleteVertices D (F : Set V)).Adj q.startVertex q.endVertex := by
  have hall : ∀ (n : ℕ) (hn : n < q.len + 1),
      ReflTransGen (Subgraph.deleteVertices D (F : Set V)).Adj
        (q.toFun 0) (q.toFun ⟨n, hn⟩) := by
    intro n; induction n with
    | zero => intro _; exact .refl
    | succ s ih =>
      intro hs
      let idx : Fin q.len := ⟨s, Nat.lt_of_succ_lt_succ hs⟩
      exact (ih (Nat.lt_of_succ_lt hs)).tail
        ⟨Set.disjoint_left.mp hdisj ⟨idx.castSucc, rfl⟩,
         Set.disjoint_left.mp hdisj ⟨idx.succ, rfl⟩, q.adj' idx⟩
  exact hall q.len (Nat.lt_succ_self _)

private lemma not_walk_avoiding_Uk_to_end {D : Digraph V} {ω : D.End}
    {U : ℕ → Finset V} (hU_exh : IsExhaustingSequence ω U)
    {R : Subgraph D} (hR : R ∈ ω.rays) {j k : ℕ} (hjk : j < k)
    {u z : V} (hu : u ∈ (U j : Set V)) (hu_notUk : u ∉ (U k : Set V))
    (hwalk : ReflTransGen (Subgraph.deleteVertices D (U k : Set V)).Adj u z)
    (hz : ∃ m_Uk : ℕ, (∀ s ≥ m_Uk, ((paramRayEquiv D).symm ⟨R, hR.1⟩) s ∉ (U k : Set V)) ∧
      z ∈ (shiftParamRay' ((paramRayEquiv D).symm ⟨R, hR.1⟩) m_Uk).toSubgraph.verts) : False := by
  let r_R := (paramRayEquiv D).symm ⟨R, hR.1⟩
  have hr_R_eq : r_R.toSubgraph = R :=
    congrArg Subtype.val ((paramRayEquiv D).apply_symm_apply ⟨R, hR.1⟩)
  obtain ⟨m_Uk, hm_Uk, hz_tail⟩ := hz
  obtain ⟨ray_bad, m_tail, hray0, hray_sub, hray_end⟩ :=
    exists_ray_starting_at_of_walk_to_ray
      (H := Subgraph.deleteVertices D (U k : Set V))
      hu_notUk hwalk (shiftParamRay' r_R m_Uk) hz_tail
  have hray_in_ω : ray_bad.toSubgraph ∈ ω.rays := by
    refine ⟨ray_bad.isRay_toSubgraph, .inl ray_bad.isRay_toSubgraph, ?_⟩
    have htail_mem : (shiftParamRay' r_R m_Uk).toSubgraph ∈ ω.rays := by
      rw [shiftParamRay'_toSubgraph]; exact rayTail_mem_rays (hr_R_eq.symm ▸ hR) m_Uk
    rcases htail_mem with ⟨_, _, hmk_t⟩
    exact hray_end.trans hmk_t
  obtain ⟨w_Uk, hw_ray, hw_Uk⟩ := hU_exh.mem_of_le hray_in_ω ⟨u, ⟨0, hray0⟩, hu⟩ (le_of_lt hjk)
  rcases hray_sub hw_ray with hdel | htail
  · exact hdel hw_Uk
  · rw [ParamRay.rayTail_eq] at htail
    rcases htail with ⟨δ_r, rfl⟩
    have hw_Uk' : r_R (m_Uk + (m_tail + δ_r)) ∈ (U k : Set V) := by
      dsimp [shiftParamRay'] at hw_Uk
      have heq : m_Uk + (δ_r + m_tail) = m_Uk + (m_tail + δ_r) := by omega
      rwa [heq] at hw_Uk
    exact hm_Uk (m_Uk + (m_tail + δ_r)) (by omega) hw_Uk'

/-- Lemma `\label{lem:sequence}` (`arXiv:2412.01514v2`, lines 796–843): for any `ω`-exhausting
sequence `(U_i)_{i ∈ ℕ}` of uniformly bounded cardinality, every `η ∈ ω⁻` either is separated
from `ω` by a finite vertex set contained in cofinitely many `U_i` (`∀ᶠ i`) or admits `U` as an
`η`-exhausting sequence, and `dominatingVertices ω` is separated from `ω` by a finite vertex set
contained in cofinitely many `U_i` (`∀ᶠ i`). -/
theorem lem_sequence {D : Digraph V} {ω : D.End}
    {U : ℕ → Finset V} (hU_exh : IsExhaustingSequence ω U)
    (hU_bdd : ∃ k : ℕ, ∀ i : ℕ, (U i).card ≤ k) :
    (∀ η ∈ strictlyDominatedRayEnds ω,
      (∃ S : Finset V, SeparatesEnds D {η} {ω} (S : Set V) ∧
        (∀ᶠ i in Filter.atTop, (S : Set V) ⊆ (U i : Set V))) ∨
      IsExhaustingSequence η U) ∧
    (∃ S : Finset V, SeparatesSetFromEnds D (dominatingVertices ω) {ω} (S : Set V) ∧
      (∀ᶠ i in Filter.atTop, (S : Set V) ⊆ (U i : Set V))) := by
  classical
  have hS_cofin_fin := finite_eventually_mem_U hU_bdd
  let S_cofin : Finset V := hS_cofin_fin.toFinset
  have hS_cofin_ev : ∀ᶠ i in Filter.atTop, (S_cofin : Set V) ⊆ (U i : Set V) := by
    have hall : ∀ᶠ i in Filter.atTop, ∀ v ∈ S_cofin, v ∈ (U i : Set V) := by
      rw [Filter.eventually_all_finset]
      intro v hv; exact hS_cofin_fin.mem_toFinset.mp hv
    exact hall.mono fun i hi v hv ↦ hi v (Finset.mem_coe.mp hv)
  refine ⟨?_, ?_⟩
  · intro η hη
    by_cases hsep : ∃ S : Finset V, SeparatesEnds D {η} {ω} (S : Set V) ∧
        (∀ᶠ i in Filter.atTop, (S : Set V) ⊆ (U i : Set V))
    · exact Or.inl hsep
    · right
      have hnot_sep_cofin : ¬ SeparatesEnds D {η} {ω} (S_cofin : Set V) :=
        fun h ↦ hsep ⟨S_cofin, h, hS_cofin_ev⟩
      change ¬ ∀ ω' ∈ ({ω} : Set D.End), ∀ R ∈ ω'.rays, ∃ x ∈ R.verts,
        ∀ η' ∈ ({η} : Set D.End), ∀ P ∈ η'.rays,
          (∃ v₀ ∈ P.verts, P.inNeighborSet v₀ = ∅ ∧ v₀ ∈ (R.rayTail x).verts) →
          (P.verts ∩ (S_cofin : Set V)).Nonempty at hnot_sep_cofin
      push Not at hnot_sep_cofin
      simp only [Set.mem_singleton_iff, exists_eq_left] at hnot_sep_cofin
      obtain ⟨R, hR_mem, hR_tail⟩ := hnot_sep_cofin
      have hR_tail' : ∀ x ∈ R.verts, ∃ P ∈ η.rays,
          (∃ v₀ ∈ P.verts, P.inNeighborSet v₀ = ∅ ∧ v₀ ∈ (R.rayTail x).verts) ∧
          P.verts ∩ (S_cofin : Set V) = ∅ := fun x hx ↦ hR_tail x hx
      let r_R := (paramRayEquiv D).symm ⟨R, hR_mem.1⟩
      have hr_R_eq : r_R.toSubgraph = R :=
        congrArg Subtype.val ((paramRayEquiv D).apply_symm_apply ⟨R, hR_mem.1⟩)
      refine ⟨?_, ?_⟩
      · intro Q hQ_mem
        by_contra hQ_avoid; push Not at hQ_avoid
        have hQ_disj : ∀ i : ℕ, Disjoint Q.verts (U i : Set V) :=
          fun i ↦ Set.disjoint_iff_inter_eq_empty.mpr (hQ_avoid i)
        let r_Q := (paramRayEquiv D).symm ⟨Q, hQ_mem.1⟩
        have hr_Q_eq : r_Q.toSubgraph = Q :=
          congrArg Subtype.val ((paramRayEquiv D).apply_symm_apply ⟨Q, hQ_mem.1⟩)
        obtain ⟨m_S, _, hm_S⟩ := exists_paramRay_index_gt_finite r_R (S_cofin : Set V)
          S_cofin.finite_toSet 0
        have hR_tail_mem : (r_R.toSubgraph.rayTail (r_R m_S)) ∈ ω.rays :=
          rayTail_mem_rays (hr_R_eq.symm ▸ hR_mem) m_S
        obtain ⟨n₀, u₀, hu₀_tail, hu₀_Un⟩ := hU_exh.1 _ hR_tail_mem
        rw [ParamRay.rayTail_eq] at hu₀_tail
        rcases hu₀_tail with ⟨δ₀, hu₀_eq⟩
        let m₀ := m_S + δ₀
        have hu₀_rm₀ : r_R m₀ = u₀ := by
          dsimp [m₀] at *; rw [Nat.add_comm]; exact hu₀_eq
        obtain ⟨Q_R, hQR_mem, ⟨v₀, hv₀_QR, hv₀_in, hv₀_tail⟩, hQR_disj⟩ :=
          hR_tail' (r_R m₀) (hr_R_eq ▸ ⟨m₀, rfl⟩)
        have hQR_not_cofin : ∀ w ∈ Q_R.verts, w ∉ (S_cofin : Set V) := fun w hwQ hwS ↦
          Set.disjoint_left.mp (Set.disjoint_iff_inter_eq_empty.mpr hQR_disj) hwQ hwS
        have hdom_QR_Q : RayDominates D Q_R Q := end_rays_dominate hQR_mem hQ_mem
        rw [rayDominates_iff_forall_finite_reachableAvoiding] at hdom_QR_Q
        obtain ⟨q_R, hqR_mem, q, hq_mem, hwalk_QR_Q⟩ :=
          hdom_QR_Q (S_cofin : Set V) S_cofin.finite_toSet
        let r_QR := (paramRayEquiv D).symm ⟨Q_R, hQR_mem.1⟩
        have hr_QR_eq : r_QR.toSubgraph = Q_R :=
          congrArg Subtype.val ((paramRayEquiv D).apply_symm_apply ⟨Q_R, hQR_mem.1⟩)
        have hr_QR0 : r_QR 0 = v₀ := by
          by_contra hne
          have hmQR : v₀ ∈ r_QR.toSubgraph.verts := by rw [hr_QR_eq]; exact hv₀_QR
          rcases hmQR with ⟨s, hs⟩
          have hs_pos : 1 ≤ s := Nat.pos_of_ne_zero fun hs0 ↦ hne (hs0 ▸ hs)
          have hadj1 : Q_R.Adj (r_QR (s - 1)) v₀ := by
            rw [← hr_QR_eq, ← hs]; exact ⟨s - 1, rfl, congrArg r_QR.toFun (by omega)⟩
          have hmem_in : r_QR (s - 1) ∈ Q_R.inNeighborSet v₀ := by
            rw [Subgraph.inNeighborSet_def]; exact hadj1
          rw [hv₀_in] at hmem_in; exact hmem_in
        rw [← hr_R_eq, ParamRay.rayTail_eq] at hv₀_tail
        rcases hv₀_tail with ⟨δ₁, hv₀_eq⟩
        have hwalk_all : ReflTransGen (Subgraph.deleteVertices D (S_cofin : Set V)).Adj
            (r_R m₀) q := by
          have h1 : ReflTransGen (Subgraph.deleteVertices D (S_cofin : Set V)).Adj
              (r_R m₀) (r_R (m₀ + δ₁)) :=
            reachableAvoiding_to_reflTransGen_deleteVertices
              (paramRay_avoid_step_walk' r_R (Nat.le_add_right m₀ δ₁) fun s hs1 _ hS ↦ by
                have := hm_S s hS; dsimp [m₀] at hs1; omega)
          have h2 : ReflTransGen (Subgraph.deleteVertices D (S_cofin : Set V)).Adj
              (r_QR 0) q_R := by
            have hqR_r : q_R ∈ r_QR.toSubgraph.verts := by rw [hr_QR_eq]; exact hqR_mem.1
            rcases hqR_r with ⟨t_R, rfl⟩
            exact reachableAvoiding_to_reflTransGen_deleteVertices
              (paramRay_avoid_step_walk' r_QR (Nat.zero_le t_R) fun s _ _ ↦
                hQR_not_cofin (r_QR s) (hr_QR_eq ▸ ⟨s, rfl⟩))
          have h3 : ReflTransGen (Subgraph.deleteVertices D (S_cofin : Set V)).Adj q_R q :=
            reachableAvoiding_to_reflTransGen_deleteVertices hwalk_QR_Q
          have hv₀_eq' : r_R (m₀ + δ₁) = v₀ := by
            dsimp only at hv₀_eq; rw [Nat.add_comm] at hv₀_eq; exact hv₀_eq
          exact h1.trans ((hv₀_eq'.trans hr_QR0.symm) ▸ (h2.trans h3))
        obtain ⟨P_bridge, hPb_ab, hPb_le⟩ := exists_abDipath_of_walk
          (H := Subgraph.deleteVertices D (S_cofin : Set V))
          (A := {r_R m₀}) (B := {q}) rfl
          (fun hS ↦ by have := hm_S m₀ hS; dsimp [m₀] at this; omega) rfl hwalk_all
        rcases hPb_ab with ⟨p_b, hpb_eq, hpb_s, hpb_e, _⟩
        have hpb_not_cofin : ∀ i : Fin (p_b.len + 1),
            ¬ ∀ᶠ m in Filter.atTop, p_b.toFun i ∈ (U m : Set V) := fun i hfreq ↦
          (hPb_le.1 (by rw [← hpb_eq]; exact ⟨i, rfl⟩))
            (Finset.mem_coe.mpr (hS_cofin_fin.mem_toFinset.mpr hfreq))
        obtain ⟨j, k, u_last, q_suff, hj_ge, hk_gt, hu_Uj, hqs_u, hqe_q, hq_disj_Uk⟩ :=
          exists_suffix_avoiding_U_of_walk (hu₀_rm₀ ▸ hu₀_Un) p_b
            (Set.mem_singleton_iff.mp hpb_s) (Set.mem_singleton_iff.mp hpb_e)
            hpb_not_cofin
        have hq_r : q ∈ r_Q.toSubgraph.verts := by rw [hr_Q_eq]; exact hq_mem.1
        rcases hq_r with ⟨t_0, ht_0⟩
        have hdom_Q_R : RayDominates D (Q.rayTail q) R := by
          have htailQ : Q.rayTail q ∈ η.rays := by
            rw [← hr_Q_eq, ← ht_0]; exact rayTail_mem_rays (hr_Q_eq.symm ▸ hQ_mem) t_0
          exact (End.le_iff_forall η ω).mp (le_of_lt hη.1)
            (Q.rayTail q) (.inl htailQ) R (.inl hR_mem)
        rw [rayDominates_iff_forall_finite_reachableAvoiding] at hdom_Q_R
        obtain ⟨m_Uk, _, hm_Uk⟩ := exists_paramRay_index_gt_finite r_R (U k : Set V)
          (U k).finite_toSet 0
        let S_avoid : Set V := (U k : Set V) ∪ {r_R s | s < m_Uk}
        obtain ⟨q_1, hq1_mem, r_1, hr1_mem, hwalk_Q_R⟩ := hdom_Q_R S_avoid
          ((U k).finite_toSet.union ((Set.finite_lt_nat m_Uk).image r_R))
        have hq1_tail : q_1 ∈ (r_Q.toSubgraph.rayTail (r_Q t_0)).verts := by
          rw [hr_Q_eq, ht_0]; exact hq1_mem.1
        rw [ParamRay.rayTail_eq] at hq1_tail
        rcases hq1_tail with ⟨δ_q, ht_1⟩
        have hwalk_u_r1 : ReflTransGen (Subgraph.deleteVertices D (U k : Set V)).Adj
            u_last r_1 := by
          have h1 : ReflTransGen (Subgraph.deleteVertices D (U k : Set V)).Adj u_last q := by
            rw [← hqs_u, ← hqe_q]; exact walk_drop_avoiding_finset q_suff (U k) hq_disj_Uk
          have h2 : ReflTransGen (Subgraph.deleteVertices D (U k : Set V)).Adj q q_1 := by
            rw [← ht_0, ← ht_1]
            exact reachableAvoiding_to_reflTransGen_deleteVertices
              (paramRay_avoid_step_walk' r_Q (show t_0 ≤ δ_q + t_0 by omega) fun s _ _ ↦
                Set.disjoint_left.mp (hQ_disj k) (hr_Q_eq ▸ ⟨s, rfl⟩))
          have h3 : ReflTransGen (Subgraph.deleteVertices D (U k : Set V)).Adj q_1 r_1 :=
            reflTransGen_mono_rel
              (fun _ _ h ↦ ⟨fun hUk ↦ h.1 (Or.inl hUk), fun hUk ↦ h.2.1 (Or.inl hUk), h.2.2⟩)
              (reachableAvoiding_to_reflTransGen_deleteVertices hwalk_Q_R)
          exact h1.trans (h2.trans h3)
        have hr1_R : r_1 ∈ (shiftParamRay' r_R m_Uk).toSubgraph.verts := by
          have hmR : r_1 ∈ r_R.toSubgraph.verts := by rw [hr_R_eq]; exact hr1_mem.1
          rcases hmR with ⟨m_1, hm_1⟩
          have hm1_ge : m_Uk ≤ m_1 := by
            by_contra hlt; exact hr1_mem.2 (Or.inr ⟨m_1, not_le.mp hlt, hm_1⟩)
          exact ⟨m_1 - m_Uk, by
            dsimp [shiftParamRay']; rw [← hm_1]; exact congrArg r_R.toFun (by omega)⟩
        exact not_walk_avoiding_Uk_to_end hU_exh hR_mem hk_gt hu_Uj
          (Set.disjoint_left.mp hq_disj_Uk (hqs_u ▸ ⟨0, rfl⟩)) hwalk_u_r1
          ⟨m_Uk, fun s hs hUk ↦ by have := hm_Uk s hUk; omega, hr1_R⟩
      · intro Q hQ_mem i ⟨q₀, hq₀_Q, hq₀_Ui⟩
        by_contra hno_next; rw [Set.not_nonempty_iff_eq_empty] at hno_next
        have hQ_disj_next : Disjoint Q.verts (U (i + 1) : Set V) :=
          Set.disjoint_iff_inter_eq_empty.mpr hno_next
        let r_Q := (paramRayEquiv D).symm ⟨Q, hQ_mem.1⟩
        have hr_Q_eq : r_Q.toSubgraph = Q :=
          congrArg Subtype.val ((paramRayEquiv D).apply_symm_apply ⟨Q, hQ_mem.1⟩)
        have hq₀_r : q₀ ∈ r_Q.toSubgraph.verts := by rw [hr_Q_eq]; exact hq₀_Q
        rcases hq₀_r with ⟨t_0, ht_0⟩
        obtain ⟨m_next, _, hm_next⟩ := exists_paramRay_index_gt_finite r_R (U (i + 1) : Set V)
          (U (i + 1)).finite_toSet 0
        have hdom_Q_R : RayDominates D (Q.rayTail q₀) R := by
          have htailQ : Q.rayTail q₀ ∈ η.rays := by
            rw [← hr_Q_eq, ← ht_0]; exact rayTail_mem_rays (hr_Q_eq.symm ▸ hQ_mem) t_0
          exact (End.le_iff_forall η ω).mp (le_of_lt hη.1)
            (Q.rayTail q₀) (.inl htailQ) R (.inl hR_mem)
        rw [rayDominates_iff_forall_finite_reachableAvoiding] at hdom_Q_R
        let S_av : Set V := (U (i + 1) : Set V) ∪ {r_R s | s < m_next}
        obtain ⟨q_1, hq1_mem, r_1, hr1_mem, hwalk⟩ := hdom_Q_R S_av
          ((U (i + 1)).finite_toSet.union ((Set.finite_lt_nat m_next).image r_R))
        have hq1_tail : q_1 ∈ (r_Q.toSubgraph.rayTail (r_Q t_0)).verts := by
          rw [hr_Q_eq, ht_0]; exact hq1_mem.1
        rw [ParamRay.rayTail_eq] at hq1_tail
        rcases hq1_tail with ⟨δ_q, ht_1⟩
        have hr1_R : r_1 ∈ (shiftParamRay' r_R m_next).toSubgraph.verts := by
          have hmR : r_1 ∈ r_R.toSubgraph.verts := by rw [hr_R_eq]; exact hr1_mem.1
          rcases hmR with ⟨m_1, hm_1⟩
          have hm1_ge : m_next ≤ m_1 := by
            by_contra hlt; exact hr1_mem.2 (Or.inr ⟨m_1, not_le.mp hlt, hm_1⟩)
          exact ⟨m_1 - m_next, by
            dsimp [shiftParamRay']; rw [← hm_1]; exact congrArg r_R.toFun (by omega)⟩
        have hwalk_all : ReflTransGen (Subgraph.deleteVertices D (U (i + 1) : Set V)).Adj
            q₀ r_1 := by
          have h1 : ReflTransGen (Subgraph.deleteVertices D (U (i + 1) : Set V)).Adj q₀ q_1 := by
            rw [← ht_0, ← ht_1]
            exact reachableAvoiding_to_reflTransGen_deleteVertices
              (paramRay_avoid_step_walk' r_Q (show t_0 ≤ δ_q + t_0 by omega) fun s _ _ ↦
                Set.disjoint_left.mp hQ_disj_next (hr_Q_eq ▸ ⟨s, rfl⟩))
          have h2 : ReflTransGen (Subgraph.deleteVertices D (U (i + 1) : Set V)).Adj q_1 r_1 :=
            reflTransGen_mono_rel
              (fun _ _ h ↦ ⟨fun hU ↦ h.1 (Or.inl hU), fun hU ↦ h.2.1 (Or.inl hU), h.2.2⟩)
              (reachableAvoiding_to_reflTransGen_deleteVertices hwalk)
          exact h1.trans h2
        exact not_walk_avoiding_Uk_to_end hU_exh hR_mem (Nat.lt_succ_self i) hq₀_Ui
          (Set.disjoint_left.mp hQ_disj_next hq₀_Q) hwalk_all
          ⟨m_next, fun s hs hU ↦ by have := hm_next s hU; omega, hr1_R⟩
  · by_contra hno_dom
    have hnot_sep_cofin :
        ¬ SeparatesSetFromEnds D (dominatingVertices ω) {ω} (S_cofin : Set V) :=
      fun h ↦ hno_dom ⟨S_cofin, h, hS_cofin_ev⟩
    change ¬ ∀ ω' ∈ ({ω} : Set D.End), ∀ R ∈ ω'.rays, ∃ x ∈ R.verts,
      ∀ P : Subgraph D,
        P.IsABDipath (R.rayTail x).verts (dominatingVertices ω) →
        (P.verts ∩ (S_cofin : Set V)).Nonempty at hnot_sep_cofin
    push Not at hnot_sep_cofin
    simp only [Set.mem_singleton_iff, exists_eq_left] at hnot_sep_cofin
    obtain ⟨R, hR_mem, hR_tail⟩ := hnot_sep_cofin
    let r_R := (paramRayEquiv D).symm ⟨R, hR_mem.1⟩
    have hr_R_eq : r_R.toSubgraph = R :=
      congrArg Subtype.val ((paramRayEquiv D).apply_symm_apply ⟨R, hR_mem.1⟩)
    obtain ⟨m_S, _, hm_S⟩ := exists_paramRay_index_gt_finite r_R (S_cofin : Set V)
      S_cofin.finite_toSet 0
    have hR_tail_mem : (r_R.toSubgraph.rayTail (r_R m_S)) ∈ ω.rays :=
      rayTail_mem_rays (hr_R_eq.symm ▸ hR_mem) m_S
    obtain ⟨n₀, u₀, hu₀_tail, hu₀_Un⟩ := hU_exh.1 _ hR_tail_mem
    rw [ParamRay.rayTail_eq] at hu₀_tail
    rcases hu₀_tail with ⟨δ₀, hu₀_eq⟩
    let m₀ := m_S + δ₀
    have hu₀_rm₀ : r_R m₀ = u₀ := by
      dsimp [m₀] at *; rw [Nat.add_comm]; exact hu₀_eq
    obtain ⟨P_dom, hP_ab, hP_disj⟩ := hR_tail (r_R m₀) (hr_R_eq ▸ ⟨m₀, rfl⟩)
    rcases hP_ab with ⟨p_dom, hpd_eq, hpd_s, hpd_e, _⟩
    rw [← hr_R_eq, ParamRay.rayTail_eq] at hpd_s
    rcases hpd_s with ⟨δ₁, hpd_s_eq⟩
    have hpd_not_cofin : ∀ i : Fin (p_dom.len + 1), p_dom.toFun i ∉ (S_cofin : Set V) := fun i hi ↦
      Set.disjoint_left.mp (Set.disjoint_iff_inter_eq_empty.mpr hP_disj) (hpd_eq ▸ ⟨i, rfl⟩) hi
    have hwalk_all : ReflTransGen (Subgraph.deleteVertices D (S_cofin : Set V)).Adj
        (r_R m₀) p_dom.endVertex := by
      have h1 : ReflTransGen (Subgraph.deleteVertices D (S_cofin : Set V)).Adj
          (r_R m₀) (r_R (m₀ + δ₁)) :=
        reachableAvoiding_to_reflTransGen_deleteVertices
          (paramRay_avoid_step_walk' r_R (Nat.le_add_right m₀ δ₁) fun s hs1 _ hS ↦ by
            have := hm_S s hS; dsimp [m₀] at hs1; omega)
      have h2 : ReflTransGen (Subgraph.deleteVertices D (S_cofin : Set V)).Adj
          p_dom.startVertex p_dom.endVertex := by
        have hall : ∀ (n : ℕ) (hn : n < p_dom.len + 1),
            ReflTransGen (Subgraph.deleteVertices D (S_cofin : Set V)).Adj
              (p_dom.toFun 0) (p_dom.toFun ⟨n, hn⟩) := by
          intro n; induction n with
          | zero => intro _; exact .refl
          | succ s ih =>
            intro hs
            let idx : Fin p_dom.len := ⟨s, Nat.lt_of_succ_lt_succ hs⟩
            exact (ih (Nat.lt_of_succ_lt hs)).tail
              ⟨hpd_not_cofin idx.castSucc, hpd_not_cofin idx.succ, p_dom.adj' idx⟩
        exact hall p_dom.len (Nat.lt_succ_self _)
      have hpd_s_eq' : r_R (m₀ + δ₁) = p_dom.startVertex := by
        dsimp only at hpd_s_eq; rw [Nat.add_comm] at hpd_s_eq; exact hpd_s_eq
      exact h1.trans (hpd_s_eq' ▸ h2)
    obtain ⟨P_br, hPbr_ab, hPbr_le⟩ := exists_abDipath_of_walk
      (H := Subgraph.deleteVertices D (S_cofin : Set V))
      (A := {r_R m₀}) (B := {p_dom.endVertex}) rfl
      (fun hS ↦ by have := hm_S m₀ hS; dsimp [m₀] at this; omega) rfl hwalk_all
    rcases hPbr_ab with ⟨p_b, hpb_eq, hpb_s, hpb_e, _⟩
    have hpb_not_cofin : ∀ i : Fin (p_b.len + 1),
        ¬ ∀ᶠ m in Filter.atTop, p_b.toFun i ∈ (U m : Set V) := fun i hfreq ↦
      (hPbr_le.1 (by rw [← hpb_eq]; exact ⟨i, rfl⟩))
        (Finset.mem_coe.mpr (hS_cofin_fin.mem_toFinset.mpr hfreq))
    obtain ⟨j, k, u_last, q_suff, hj_ge, hk_gt, hu_Uj, hqs_u, hqe_v, hq_disj_Uk⟩ :=
      exists_suffix_avoiding_U_of_walk (U := U) (hu₀_rm₀ ▸ hu₀_Un) p_b
        (Set.mem_singleton_iff.mp hpb_s) (Set.mem_singleton_iff.mp hpb_e) hpb_not_cofin
    obtain ⟨_, hfan⟩ := hpd_e
    obtain ⟨ℱ, hℱ_fan⟩ := (hfan R hR_mem).1
    have hℱ_fan' := (Digraph.exists_infiniteFan_iff D p_dom.endVertex R.verts).mp ⟨ℱ, hℱ_fan⟩
    obtain ⟨m_Uk, _, hm_Uk⟩ := exists_paramRay_index_gt_finite r_R (U k : Set V)
      (U k).finite_toSet 0
    let S_av : Set V := ((U k : Set V) ∪ {r_R s | s < m_Uk}) \ {p_dom.endVertex}
    have hv_not_Sav : p_dom.endVertex ∉ S_av := fun h ↦ h.2 rfl
    obtain ⟨z_fan, hz_R, hwalk_vz⟩ := hℱ_fan' S_av
      (((U k).finite_toSet.union ((Set.finite_lt_nat m_Uk).image r_R)).sdiff) hv_not_Sav
    have hz_r : z_fan ∈ r_R.toSubgraph.verts := by rw [hr_R_eq]; exact hz_R.1
    rcases hz_r with ⟨m_2, hm_2⟩
    have hm2_ge : m_Uk ≤ m_2 := by
      by_contra hlt
      rcases TauCeti.reachableAvoiding_def.mp hwalk_vz with ⟨w, hw⟩
      exact hw z_fan (@Quiver.Path.end_mem_vertices V ⟨D.AdjHom⟩ _ _ w)
        ⟨Or.inr ⟨m_2, not_le.mp hlt, hm_2⟩, hz_R.2⟩
    have hz_tail : z_fan ∈ (shiftParamRay' r_R m_Uk).toSubgraph.verts :=
      ⟨m_2 - m_Uk, by dsimp [shiftParamRay']; rw [← hm_2]; exact congrArg r_R.toFun (by omega)⟩
    have hwalk_u_z : ReflTransGen (Subgraph.deleteVertices D (U k : Set V)).Adj
        u_last z_fan := by
      have h1 : ReflTransGen (Subgraph.deleteVertices D (U k : Set V)).Adj
          u_last p_dom.endVertex := by
        rw [← hqs_u, ← hqe_v]; exact walk_drop_avoiding_finset q_suff (U k) hq_disj_Uk
      have h2 : ReflTransGen (Subgraph.deleteVertices D (U k : Set V)).Adj
          p_dom.endVertex z_fan := by
        have hv_not_Uk : p_dom.endVertex ∉ (U k : Set V) :=
          Set.disjoint_left.mp hq_disj_Uk (hqe_v ▸ ⟨Fin.last q_suff.len, rfl⟩)
        exact reflTransGen_mono_rel
          (fun _ _ h ↦ ⟨fun hUk ↦ h.1 ⟨Or.inl hUk, fun heq ↦ hv_not_Uk (heq ▸ hUk)⟩,
            fun hUk ↦ h.2.1 ⟨Or.inl hUk, fun heq ↦ hv_not_Uk (heq ▸ hUk)⟩, h.2.2⟩)
          (reachableAvoiding_to_reflTransGen_deleteVertices hwalk_vz)
      exact h1.trans h2
    exact not_walk_avoiding_Uk_to_end hU_exh hR_mem hk_gt hu_Uj
      (Set.disjoint_left.mp hq_disj_Uk (hqs_u ▸ ⟨0, rfl⟩)) hwalk_u_z
      ⟨m_Uk, fun s hs hUk ↦ by have := hm_Uk s hUk; omega, hz_tail⟩

end SequenceSeparation

end Papers.arxiv_2412_01514
