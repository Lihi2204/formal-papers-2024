module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Jones, Lucas Pesenti, "Fourier
   Analysis of Iterative Algorithms", arXiv:2404.07881v2, https://arxiv.org/abs/2404.07881.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_07881.PolyIterationsBase

/-!
# Excess Bounds and Contracted Walk Structure for $\mathrm{poly}(n)$ Iterations

Formalizes degree identities, traversal excess bounds (`traversal_excess_ge_bar`,
`traversal_excess_ge`), the contracted walk size bound (`size_contracted_le`, Lemma
`lem:size-contracted`), and maximal pass-through segment pairing lemmas needed for
`walk_number_bound` (Lemma `lem:walk-number`).
-/

public section

noncomputable section

open Finset BigOperators

namespace Papers.arxiv_2404_07881

/-! ### Section 3: Degree Identities, Excess Lower Bound, and Contracted Walk Bound -/

/-- Incoming step count into vertex `v` in a traversal $\gamma$. -/
@[expose] def CanonicalTraversal.inDeg {q t : ℕ} (γ : CanonicalTraversal q t) (v : Fin γ.V) : ℕ :=
  ((Finset.univ : Finset (Fin q × Fin t)).filter fun p ↦ γ.walk p.1 p.2.succ = v).card

/-- Outgoing step count from vertex `v` in a traversal $\gamma$. -/
@[expose] def CanonicalTraversal.outDeg {q t : ℕ} (γ : CanonicalTraversal q t) (v : Fin γ.V) : ℕ :=
  ((Finset.univ : Finset (Fin q × Fin t)).filter fun p ↦ γ.walk p.1 p.2.castSucc = v).card

/-- Total incidence degree `inDeg v + outDeg v` of vertex `v` in $\gamma$. -/
@[expose] def CanonicalTraversal.deg {q t : ℕ} (γ : CanonicalTraversal q t) (v : Fin γ.V) : ℕ :=
  γ.inDeg v + γ.outDeg v

/-- Number of walks in $\gamma$ ending at vertex `v`. -/
@[expose] def CanonicalTraversal.endCount {q t : ℕ}
    (γ : CanonicalTraversal q t) (v : Fin γ.V) : ℕ :=
  ((Finset.univ : Finset (Fin q)).filter fun r ↦ γ.walk r (Fin.last t) = v).card

private theorem sum_inDeg {q t : ℕ} (γ : CanonicalTraversal q t) :
    ∑ v : Fin γ.V, γ.inDeg v = q * t := by
  dsimp only [CanonicalTraversal.inDeg]
  rw [← Finset.card_biUnion (by
    intro u _ v _ huv
    refine Finset.disjoint_left.mpr fun p hp1 hp2 ↦ huv ?_
    exact (Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)]
  have huniv : Finset.univ.biUnion (fun v : Fin γ.V ↦
      (Finset.univ : Finset (Fin q × Fin t)).filter fun p ↦ γ.walk p.1 p.2.succ = v) =
      Finset.univ := by
    ext p; simp
  rw [huniv]; simp

private theorem sum_outDeg {q t : ℕ} (γ : CanonicalTraversal q t) :
    ∑ v : Fin γ.V, γ.outDeg v = q * t := by
  dsimp only [CanonicalTraversal.outDeg]
  rw [← Finset.card_biUnion (by
    intro u _ v _ huv
    refine Finset.disjoint_left.mpr fun p hp1 hp2 ↦ huv ?_
    exact (Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)]
  have huniv : Finset.univ.biUnion (fun v : Fin γ.V ↦
      (Finset.univ : Finset (Fin q × Fin t)).filter fun p ↦ γ.walk p.1 p.2.castSucc = v) =
      Finset.univ := by
    ext p; simp
  rw [huniv]; simp

private theorem sum_deg {q t : ℕ} (γ : CanonicalTraversal q t) :
    ∑ v : Fin γ.V, γ.deg v = 2 * (q * t) := by
  simp only [CanonicalTraversal.deg, Finset.sum_add_distrib, sum_inDeg, sum_outDeg]; ring

private theorem inDeg_eq_outDeg_add_endCount {q t : ℕ} (γ : CanonicalTraversal q t)
    {v : Fin γ.V} (hv : v ≠ 0) :
    γ.inDeg v = γ.outDeg v + γ.endCount v := by
  have hwalk : ∀ r : Fin q,
      ((Finset.univ : Finset (Fin t)).filter fun s ↦ γ.walk r s.succ = v).card =
      ((Finset.univ : Finset (Fin t)).filter fun s ↦ γ.walk r s.castSucc = v).card +
      if γ.walk r (Fin.last t) = v then 1 else 0 := by
    intro r
    have h1 : ((Finset.univ : Finset (Fin (t + 1))).filter fun s ↦ γ.walk r s = v).card =
        ((Finset.univ : Finset (Fin t)).filter fun s ↦ γ.walk r s.succ = v).card := by
      refine Finset.card_bij (fun s hs ↦ s.pred (fun h0 ↦ hv (by
          rw [← γ.starts_root r, ← h0]; exact (Finset.mem_filter.mp hs).2.symm))) ?_ ?_ ?_
      · intro s hs
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.succ_pred]
        exact (Finset.mem_filter.mp hs).2
      · intro s₁ _ s₂ _ h
        have := congrArg Fin.succ h; simpa [Fin.succ_pred] using this
      · intro s hs
        exact ⟨s.succ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hs).2⟩,
          by simp⟩
    have h2 : ((Finset.univ : Finset (Fin (t + 1))).filter fun s ↦ γ.walk r s = v).card =
        ((Finset.univ : Finset (Fin t)).filter fun s ↦ γ.walk r s.castSucc = v).card +
        if γ.walk r (Fin.last t) = v then 1 else 0 := by
      let S := (Finset.univ : Finset (Fin (t + 1))).filter fun s ↦ γ.walk r s = v
      have hcast : ((Finset.univ : Finset (Fin t)).filter fun s ↦ γ.walk r s.castSucc = v).card =
          (S.erase (Fin.last t)).card := by
        refine Finset.card_bij (fun s _ ↦ s.castSucc) ?_ (fun _ _ _ _ h ↦ Fin.castSucc_inj.mp h) ?_
        · intro s hs
          exact Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last s,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hs).2⟩⟩
        · intro s hs
          obtain ⟨hne, hms⟩ := Finset.mem_erase.mp hs
          exact ⟨s.castPred hne,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              simpa [Fin.castSucc_castPred] using (Finset.mem_filter.mp hms).2⟩,
            Fin.castSucc_castPred s hne⟩
      rw [hcast]
      by_cases hl : γ.walk r (Fin.last t) = v
      · rw [ite_eq_left hl]
        have hm : Fin.last t ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩
        exact (Finset.card_erase_add_one hm).symm
      · rw [ite_eq_right hl, add_zero]
        have hm : Fin.last t ∉ S := fun h ↦ hl (Finset.mem_filter.mp h).2
        rw [Finset.erase_eq_of_notMem hm]
    omega
  have hin : γ.inDeg v =
      ∑ r : Fin q, ((Finset.univ : Finset (Fin t)).filter fun s ↦ γ.walk r s.succ = v).card := by
    dsimp only [CanonicalTraversal.inDeg]
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun p _ ↦ ⟨p.1, p.2⟩) ?_ ?_ ?_
    · intro p hp; simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and]
      exact (Finset.mem_filter.mp hp).2
    · intro p₁ _ p₂ _ h
      exact Prod.ext (congrArg Sigma.fst h) (eq_of_heq (Sigma.mk.inj h).2)
    · intro ⟨r, s⟩ hs
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hs
      exact ⟨(r, s), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩, rfl⟩
  have hout : γ.outDeg v =
      ∑ r : Fin q, ((Finset.univ : Finset (Fin t)).filter fun s ↦ γ.walk r s.castSucc =
        v).card := by
    dsimp only [CanonicalTraversal.outDeg]
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun p _ ↦ ⟨p.1, p.2⟩) ?_ ?_ ?_
    · intro p hp; simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and]
      exact (Finset.mem_filter.mp hp).2
    · intro p₁ _ p₂ _ h
      exact Prod.ext (congrArg Sigma.fst h) (eq_of_heq (Sigma.mk.inj h).2)
    · intro ⟨r, s⟩ hs
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hs
      exact ⟨(r, s), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩, rfl⟩
  have hend : γ.endCount v = ∑ r : Fin q, if γ.walk r (Fin.last t) = v then 1 else 0 := by
    simp [CanonicalTraversal.endCount]
  rw [hin, hout, hend, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun r _ ↦ hwalk r

private theorem deg_eq_sum_incident_edges {q t : ℕ} (γ : CanonicalTraversal q t)
    (hlf : γ.IsLoopFree) (v : Fin γ.V) :
    γ.deg v = ∑ u : Fin γ.V, γ.edgeMultiset.count s(v, u) := by
  have hcount : ∀ u : Fin γ.V,
      γ.edgeMultiset.count s(v, u) =
        ((Finset.univ : Finset (Fin q × Fin t)).filter fun p ↦
          γ.walk p.1 p.2.castSucc = v ∧ γ.walk p.1 p.2.succ = u).card +
        ((Finset.univ : Finset (Fin q × Fin t)).filter fun p ↦
          γ.walk p.1 p.2.castSucc = u ∧ γ.walk p.1 p.2.succ = v).card := by
    intro u
    dsimp only [CanonicalTraversal.edgeMultiset_eq]
    rw [Multiset.count_map]
    have hpart : (Finset.univ.val.filter fun p : Fin q × Fin t ↦
          s(v, u) = s(γ.walk p.1 p.2.castSucc, γ.walk p.1 p.2.succ)).card =
        ((Finset.univ : Finset (Fin q × Fin t)).filter fun p ↦
          s(v, u) = s(γ.walk p.1 p.2.castSucc, γ.walk p.1 p.2.succ)).card := rfl
    rw [hpart]
    have hdisj : Disjoint
        ((Finset.univ : Finset (Fin q × Fin t)).filter fun p ↦
          γ.walk p.1 p.2.castSucc = v ∧ γ.walk p.1 p.2.succ = u)
        ((Finset.univ : Finset (Fin q × Fin t)).filter fun p ↦
          γ.walk p.1 p.2.castSucc = u ∧ γ.walk p.1 p.2.succ = v) := by
      refine Finset.disjoint_left.mpr fun p hp1 hp2 ↦ ?_
      have h1 := (Finset.mem_filter.mp hp1).2
      have h2 := (Finset.mem_filter.mp hp2).2
      exact hlf p.1 p.2 (h1.1.trans h2.2.symm)
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1; ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Sym2.eq_iff]
    tauto
  simp_rw [hcount, Finset.sum_add_distrib]
  have h1 : ∑ u : Fin γ.V, ((Finset.univ : Finset (Fin q × Fin t)).filter fun p ↦
      γ.walk p.1 p.2.castSucc = v ∧ γ.walk p.1 p.2.succ = u).card = γ.outDeg v := by
    dsimp only [CanonicalTraversal.outDeg]
    rw [← Finset.card_biUnion (by
      intro u₁ _ u₂ _ hne
      refine Finset.disjoint_left.mpr fun p hp1 hp2 ↦ hne ?_
      exact (Finset.mem_filter.mp hp1).2.2.symm.trans (Finset.mem_filter.mp hp2).2.2)]
    congr 1; ext p; simp
  have h2 : ∑ u : Fin γ.V, ((Finset.univ : Finset (Fin q × Fin t)).filter fun p ↦
      γ.walk p.1 p.2.castSucc = u ∧ γ.walk p.1 p.2.succ = v).card = γ.inDeg v := by
    dsimp only [CanonicalTraversal.inDeg]
    rw [← Finset.card_biUnion (by
      intro u₁ _ u₂ _ hne
      refine Finset.disjoint_left.mpr fun p hp1 hp2 ↦ hne ?_
      exact (Finset.mem_filter.mp hp1).2.1.symm.trans (Finset.mem_filter.mp hp2).2.1)]
    congr 1; ext p; simp
  rw [h1, h2, CanonicalTraversal.deg, add_comm]

private theorem deg_even {q t : ℕ} (γ : CanonicalTraversal q t)
    (heven : γ.IsEven) (hlf : γ.IsLoopFree) (v : Fin γ.V) :
    Even (γ.deg v) := by
  rw [deg_eq_sum_incident_edges γ hlf v]
  exact Finset.even_sum _ fun u _ ↦ heven s(v, u)

/-- Every non-root vertex of an even, non-backtracking, loop-free traversal has `inDeg v ≥ 2`. -/
theorem inDeg_ge_two {q t : ℕ} (γ : CanonicalTraversal q t)
    (heven : γ.IsEven) (hnb : γ.IsNonBacktracking) (_hlf : γ.IsLoopFree)
    {v : Fin γ.V} (hv : v ≠ 0) : 2 ≤ γ.inDeg v := by
  -- First, v is visited somewhere since γ is canonical
  have hv_mem : v ∈ walkVertexList γ.walk := by
    rw [← mem_firstVisitList, γ.canonical]; exact List.mem_finRange v
  dsimp only [walkVertexList_eq] at hv_mem
  obtain ⟨k, hk⟩ := List.mem_ofFn.mp hv_mem
  let p := (travLexEquiv q t).symm k
  have hpv : γ.walk p.1 p.2 = v := hk
  have hs_ne : p.2 ≠ 0 := fun h0 ↦ hv (by rw [← hpv, h0, γ.starts_root p.1])
  obtain ⟨s₀, hs₀⟩ := Fin.exists_succ_eq.mpr hs_ne
  have hin_pos : 1 ≤ γ.inDeg v := by
    refine Finset.card_pos.mpr ⟨(p.1, s₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rw [hs₀]; exact hpv
  by_contra hlt
  have hin_eq1 : γ.inDeg v = 1 := by omega
  have hfilt_eq : (Finset.univ : Finset (Fin q × Fin t)).filter
      (fun x ↦ γ.walk x.1 x.2.succ = v) = {(p.1, s₀)} := by
    have hmem : (p.1, s₀) ∈ (Finset.univ : Finset (Fin q × Fin t)).filter
        (fun x ↦ γ.walk x.1 x.2.succ = v) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hs₀]; exact hpv⟩
    exact Finset.eq_singleton_iff_unique_mem.mpr ⟨hmem, fun x hx ↦ by
      by_contra hne
      have hcard : 2 ≤ ((Finset.univ : Finset (Fin q × Fin t)).filter
          (fun x ↦ γ.walk x.1 x.2.succ = v)).card :=
        Finset.one_lt_card.mpr ⟨x, hx, (p.1, s₀), hmem, hne⟩
      change 2 ≤ γ.inDeg v at hcard; omega⟩
  -- Let u be the unique predecessor of v
  let u := γ.walk p.1 s₀.castSucc
  -- Edge s(u, v) appears at least once, and since γ is even it appears at least twice
  have hc_pos : 1 ≤ γ.edgeMultiset.count s(u, v) := by
    refine Multiset.count_pos.mpr ?_
    dsimp only [CanonicalTraversal.edgeMultiset_eq]
    refine Multiset.mem_map.mpr ⟨(p.1, s₀), Finset.mem_univ _, ?_⟩
    rw [hs₀, hpv]
  have hc_ge2 : 2 ≤ γ.edgeMultiset.count s(u, v) := by
    obtain ⟨m, hm⟩ := heven s(u, v); omega
  -- So there is a step x ≠ (p.1, s₀) traversing s(u, v)
  have hex : ∃ x : Fin q × Fin t, x ≠ (p.1, s₀) ∧
      s(γ.walk x.1 x.2.castSucc, γ.walk x.1 x.2.succ) = s(u, v) := by
    by_contra hall
    push Not at hall
    have hle1 : γ.edgeMultiset.count s(u, v) ≤ 1 := by
      dsimp only [CanonicalTraversal.edgeMultiset_eq]
      rw [Multiset.count_map]
      have hsub : (Finset.univ : Finset (Fin q × Fin t)).filter (fun x ↦
          s(u, v) = s(γ.walk x.1 x.2.castSucc, γ.walk x.1 x.2.succ)) ⊆ {(p.1, s₀)} := by
        intro x hx
        by_contra hne
        exact hall x (Finset.notMem_singleton.mp hne) (Finset.mem_filter.mp hx).2.symm
      exact (Finset.card_le_card hsub).trans (by simp)
    omega
  obtain ⟨x, hxne, hxedge⟩ := hex
  rw [Sym2.eq_iff] at hxedge
  rcases hxedge with ⟨_, hxv⟩ | ⟨hxv, hxu⟩
  · -- x enters v, contradicting uniqueness of (p.1, s₀)
    have hxm : x ∈ (Finset.univ : Finset (Fin q × Fin t)).filter (fun y ↦ γ.walk y.1 y.2.succ =
      v) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxv⟩
    rw [hfilt_eq, Finset.mem_singleton] at hxm
    exact hxne hxm
  · -- x leaves v to u; since v ≠ 0, x.2.castSucc ≠ 0, so x.2 = s₁ + 1 and walk x.1 entered v at s₁
    have hx0 : x.2.castSucc ≠ 0 := fun h0 ↦ hv (by rw [← hxv, h0, γ.starts_root x.1])
    obtain ⟨s₁, hs₁⟩ := Fin.exists_succ_eq.mpr hx0
    have hxm : (x.1, s₁) ∈ (Finset.univ : Finset (Fin q × Fin t)).filter
        (fun y ↦ γ.walk y.1 y.2.succ = v) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hs₁]; exact hxv⟩
    rw [hfilt_eq, Finset.mem_singleton] at hxm
    have hxr : x.1 = p.1 := congrArg Prod.fst hxm
    have hxs : s₁ = s₀ := congrArg Prod.snd hxm
    -- Then walk p.1 goes u → v → u, contradicting non-backtracking!
    have hval : x.2.1 = s₀.1 + 1 := by
      have := congrArg Fin.val hs₁; simp only [Fin.val_succ, Fin.val_castSucc] at this; omega
    have hnb_eq := hnb p.1 s₀.1 (by omega)
    have hstep1 : γ.walk p.1 ⟨s₀.1 + 2, by omega⟩ = u := by
      have h1 : (⟨s₀.1 + 2, by omega⟩ : Fin (t + 1)) = x.2.succ := Fin.ext (by simp [hval])
      rw [h1, ← hxr]; exact hxu
    exact hnb_eq hstep1

/-- **Excess lower bound on $\overline{\mathcal{W}}_t^q$**: $2(V - 1) \le E = qt$. -/
theorem traversal_excess_ge_bar {q t : ℕ} {γ : CanonicalTraversal q t} (hγ : γ ∈ calWBar q t) :
    2 * (γ.V - 1) ≤ q * t := by
  obtain ⟨heven, hnb, hlf⟩ := (Finset.mem_filter.mp hγ).2
  have hsum := sum_inDeg γ
  have h1 : ∑ v ∈ (Finset.univ : Finset (Fin γ.V)).erase 0, 2 ≤
      ∑ v ∈ (Finset.univ : Finset (Fin γ.V)).erase 0, γ.inDeg v :=
    Finset.sum_le_sum fun v hv ↦ inDeg_ge_two γ heven hnb hlf (Finset.mem_erase.mp hv).1
  have h2 : ∑ v ∈ (Finset.univ : Finset (Fin γ.V)).erase 0, γ.inDeg v ≤ ∑ v : Fin γ.V, γ.inDeg v :=
    Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
  have hcard : ((Finset.univ : Finset (Fin γ.V)).erase 0).card = γ.V - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  simp only [Finset.sum_const, smul_eq_mul, hcard] at h1
  omega

/-- **Excess lower bound on $\mathcal{W}_t^q$** (`poly-iterations.tex`, Section 7.2):
for every $\gamma \in \mathcal{W}_t^q$, $2(V - 1) + q \le E =
  qt$, i.e. $\frac{E}{2} - V + 1 \ge \frac{q}{2}$. -/
theorem traversal_excess_ge {q t : ℕ} {γ : CanonicalTraversal q t} (hγ : γ ∈ calW q t) :
    2 * (γ.V - 1) + q ≤ q * t := by
  obtain ⟨heven, hnb, hlf, hnff⟩ := (Finset.mem_filter.mp hγ).2
  -- For each walk r, choose the minimal s₂ with ∃ s₁ < s₂, walk r s₁ = walk r s₂
  have hex_rep : ∀ r : Fin q, ∃ s₂ : Fin (t + 1), ∃ s₁ : Fin (t + 1),
      s₁ < s₂ ∧ γ.walk r s₁ = γ.walk r s₂ := by
    intro r
    have hnot := hnff r
    unfold Function.Injective at hnot; push Not at hnot
    obtain ⟨a, b, hab, hne⟩ := hnot
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨b, a, hlt, hab⟩
    · exact ⟨a, b, hgt, hab.symm⟩
  classical
  let s₂Of : Fin q → Fin (t + 1) := fun r ↦
    let P : ℕ → Prop := fun m ↦ ∃ hm : m < t + 1, ∃ s₁ : Fin (t + 1),
      s₁.1 < m ∧ γ.walk r s₁ = γ.walk r ⟨m, hm⟩
    have hP : ∃ m, P m := by
      obtain ⟨s₂, s₁, hlt, heq⟩ := hex_rep r
      exact ⟨s₂.1, s₂.isLt, s₁, hlt, heq⟩
    ⟨Nat.find hP, (Nat.find_spec hP).1⟩
  have hs₂_spec : ∀ r : Fin q,
      (∃ s₁ : Fin (t + 1), s₁ < s₂Of r ∧ γ.walk r s₁ = γ.walk r (s₂Of r)) ∧
      (∀ a b : Fin (t + 1), a < b → b < s₂Of r → γ.walk r a ≠ γ.walk r b) := by
    intro r
    let P : ℕ → Prop := fun m ↦ ∃ hm : m < t + 1, ∃ s₁ : Fin (t + 1),
      s₁.1 < m ∧ γ.walk r s₁ = γ.walk r ⟨m, hm⟩
    have hP : ∃ m, P m := by
      obtain ⟨s₂, s₁, hlt, heq⟩ := hex_rep r
      exact ⟨s₂.1, s₂.isLt, s₁, hlt, heq⟩
    obtain ⟨hm, s₁, hlt, heq⟩ := Nat.find_spec hP
    refine ⟨⟨s₁, hlt, heq⟩, fun a b hab hblt heq' ↦ ?_⟩
    exact Nat.find_min hP hblt ⟨b.isLt, a, hab, heq'⟩
  have hs₂_pos : ∀ r : Fin q, 1 ≤ (s₂Of r).1 := fun r ↦ by
    obtain ⟨s₁, hlt, _⟩ :=
      (hs₂_spec r).1; exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hlt)
  -- The first back step of walk r is (r, s₂Of r - 1) entering target(r) := walk r (s₂Of r)
  let backStep : Fin q → Fin q × Fin t := fun r ↦ (r, ⟨(s₂Of r).1 - 1, by
    have := (s₂Of r).isLt; have := hs₂_pos r; omega⟩)
  let target : Fin q → Fin γ.V := fun r ↦ γ.walk r (s₂Of r)
  have hback_target : ∀ r, γ.walk (backStep r).1 (backStep r).2.succ = target r := fun r ↦ by
    dsimp only [backStep, target]
    congr 1; exact Fin.ext (by simp only [Fin.val_succ]; have := hs₂_pos r; omega)
  let kCount : Fin γ.V → ℕ :=
    fun v ↦ ((Finset.univ : Finset (Fin q)).filter fun r ↦ target r = v).card
  have hsum_k : ∑ v : Fin γ.V, kCount v = q := by
    dsimp only [kCount]
    rw [← Finset.card_biUnion (by
      intro u _ v _ huv
      refine Finset.disjoint_left.mpr fun r hr1 hr2 ↦ huv ?_
      exact (Finset.mem_filter.mp hr1).2.symm.trans (Finset.mem_filter.mp hr2).2)]
    have huniv : Finset.univ.biUnion (fun v : Fin γ.V ↦
        (Finset.univ : Finset (Fin q)).filter fun r ↦ target r = v) = Finset.univ := by
      ext r; simp
    rw [huniv]; simp
  -- Every vertex v has kCount v ≤ inDeg v
  have hk_le_in : ∀ v : Fin γ.V, kCount v ≤ γ.inDeg v := fun v ↦ by
    refine Finset.card_le_card_of_injOn backStep ?_ (fun r₁ _ r₂ _ h ↦ congrArg Prod.fst h)
    intro r hr
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (hback_target r).trans (Finset.mem_filter.mp hr).2⟩
  -- Key 3-case bound: for every non-root v ≠ 0, kCount v + 2 ≤ inDeg v!
  have hnonroot_bound : ∀ v : Fin γ.V, v ≠ 0 → kCount v + 2 ≤ γ.inDeg v := by
    intro v hv
    by_cases hk0 : kCount v = 0
    · rw [hk0, zero_add]; exact inDeg_ge_two γ heven hnb hlf hv
    · by_cases hk1 : kCount v = 1
      · -- Exactly one walk r has target r = v: show deg v ≥ 6, hence inDeg v ≥ 3 = kCount v + 2
        obtain ⟨r, hr⟩ := Finset.card_pos.mp (by omega : 0 < kCount v)
        have hrv : γ.walk r (s₂Of r) = v := (Finset.mem_filter.mp hr).2
        obtain ⟨⟨s₁, hs₁lt, hs₁eq⟩, hdist⟩ := hs₂_spec r
        have hs₁_pos : 1 ≤ s₁.1 := by
          by_contra h0
          have hs1z : s₁ = 0 := Fin.ext (by change s₁.1 = 0; omega)
          rw [hs1z, γ.starts_root r, hrv] at hs₁eq
          exact hv hs₁eq.symm
        have hs₁_lt_pred : s₁.1 + 1 < (s₂Of r).1 - 1 := by
          by_contra hge
          have hcase : (s₂Of r).1 = s₁.1 + 1 ∨ (s₂Of r).1 = s₁.1 + 2 := by
            have := hs₁lt; omega
          rcases hcase with h1 | h2
          · have hlf_r := hlf r ⟨s₁.1, by have := (s₂Of r).isLt; omega⟩
            have heq_idx : (⟨s₁.1, by have := (s₂Of r).isLt; omega⟩ : Fin t).succ = s₂Of r :=
              Fin.ext (by simp [h1])
            rw [heq_idx] at hlf_r
            exact hlf_r hs₁eq
          · have hnb_r := hnb r s₁.1 (by have := (s₂Of r).isLt; omega)
            have heq_idx : (⟨s₁.1 + 2, by have := (s₂Of r).isLt; omega⟩ : Fin (t + 1)) = s₂Of r :=
              Fin.ext (by simp [h2])
            rw [heq_idx] at hnb_r
            exact hnb_r hs₁eq.symm
        -- Three distinct neighbors of v: walk r (s₁ - 1), walk r (s₁ + 1), walk r (s₂ - 1)
        let a₁ : Fin (t + 1) := ⟨s₁.1 - 1, by omega⟩
        let a₂ : Fin (t + 1) := ⟨s₁.1 + 1, by have := (s₂Of r).isLt; omega⟩
        let a₃ : Fin (t + 1) := ⟨(s₂Of r).1 - 1, by have := (s₂Of r).isLt; omega⟩
        have h12 : γ.walk r a₁ ≠ γ.walk r a₂ := hdist a₁ a₂ (by change s₁.1 - 1 < s₁.1 + 1; omega)
          (by change s₁.1 + 1 < (s₂Of r).1; omega)
        have h13 : γ.walk r a₁ ≠ γ.walk r a₃ :=
          hdist a₁ a₃ (by change s₁.1 - 1 < (s₂Of r).1 - 1; omega)
          (by change (s₂Of r).1 - 1 < (s₂Of r).1; omega)
        have h23 : γ.walk r a₂ ≠ γ.walk r a₃ :=
          hdist a₂ a₃ (by change s₁.1 + 1 < (s₂Of r).1 - 1; omega)
          (by change (s₂Of r).1 - 1 < (s₂Of r).1; omega)
        have hge2_edge : ∀ u : Fin γ.V, s(v, u) ∈ γ.edgeMultiset →
          2 ≤ γ.edgeMultiset.count s(v, u) := by
          intro u hu
          have hp : 1 ≤ γ.edgeMultiset.count s(v, u) := Multiset.count_pos.mpr hu
          obtain ⟨m, hm⟩ := heven s(v, u); omega
        have hm1 : s(v, γ.walk r a₁) ∈ γ.edgeMultiset := by
          dsimp only [CanonicalTraversal.edgeMultiset_eq]
          refine Multiset.mem_map.mpr ⟨(r, ⟨s₁.1 - 1, by have := (s₂Of r).isLt; omega⟩),
            Finset.mem_univ _, ?_⟩
          have hsucc : (⟨s₁.1 - 1, by have := (s₂Of r).isLt; omega⟩ : Fin t).succ = s₁ :=
            Fin.ext (by simp only [Fin.val_succ]; omega)
          rw [hsucc, hs₁eq, hrv, Sym2.eq_swap]; rfl
        have hm2 : s(v, γ.walk r a₂) ∈ γ.edgeMultiset := by
          dsimp only [CanonicalTraversal.edgeMultiset_eq]
          refine Multiset.mem_map.mpr ⟨(r, ⟨s₁.1, by have := (s₂Of r).isLt; omega⟩),
            Finset.mem_univ _, ?_⟩
          have hcast : (⟨s₁.1, by have := (s₂Of r).isLt; omega⟩ : Fin t).castSucc = s₁ :=
            Fin.ext rfl
          rw [hcast, hs₁eq, hrv]; rfl
        have hm3 : s(v, γ.walk r a₃) ∈ γ.edgeMultiset := by
          dsimp only [CanonicalTraversal.edgeMultiset_eq]
          refine Multiset.mem_map.mpr ⟨(r, ⟨(s₂Of r).1 - 1, by have := (s₂Of r).isLt; omega⟩),
            Finset.mem_univ _, ?_⟩
          have hsucc : (⟨(s₂Of r).1 - 1, by have := (s₂Of r).isLt; omega⟩ : Fin t).succ = s₂Of r :=
            Fin.ext (by simp only [Fin.val_succ]; have := hs₂_pos r; omega)
          rw [hsucc, hrv, Sym2.eq_swap]; rfl
        have hdeg_ge6 : 6 ≤ γ.deg v := by
          rw [deg_eq_sum_incident_edges γ hlf v]
          let S3 : Finset (Fin γ.V) := {γ.walk r a₁, γ.walk r a₂, γ.walk r a₃}
          have hsub : S3 ⊆ Finset.univ := Finset.subset_univ _
          have hsum3 : ∑ u ∈ S3, γ.edgeMultiset.count s(v, u) ≤
              ∑ u : Fin γ.V, γ.edgeMultiset.count s(v, u) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.zero_le _
          have hS3 : ∑ u ∈ S3, γ.edgeMultiset.count s(v, u) =
              γ.edgeMultiset.count s(v, γ.walk r a₁) +
              γ.edgeMultiset.count s(v, γ.walk r a₂) +
              γ.edgeMultiset.count s(v, γ.walk r a₃) := by
            dsimp only [S3]
            rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]),
              Finset.sum_singleton]
            ring
          have := hge2_edge _ hm1; have := hge2_edge _ hm2; have := hge2_edge _ hm3
          omega
        have hio := inDeg_eq_outDeg_add_endCount γ hv
        dsimp only [CanonicalTraversal.deg] at hdeg_ge6
        omega
      · -- kCount v ≥ 2: each walk r with target r = v also has an EARLIER entry into v (at s₁ < s₂)
        -- giving 2 distinct incoming steps per walk r, so 2 * kCount v ≤ inDeg v!
        have h2k : 2 * kCount v ≤ γ.inDeg v := by
          let R := (Finset.univ : Finset (Fin q)).filter fun r ↦ target r = v
          have hpre : ∀ r ∈ R, ∃ s₁ : Fin t, s₁.succ < s₂Of r ∧ γ.walk r s₁.succ = v := by
            intro r hr
            obtain ⟨s₁, hs₁lt, hs₁eq⟩ := (hs₂_spec r).1
            have hrv : γ.walk r (s₂Of r) = v := (Finset.mem_filter.mp hr).2
            have hs₁_ne0 : s₁ ≠ 0 := fun h0 ↦ hv (by rw [← hrv, ← hs₁eq, h0, γ.starts_root r])
            obtain ⟨s₁', rfl⟩ := Fin.exists_succ_eq.mpr hs₁_ne0
            exact ⟨s₁', hs₁lt, hs₁eq.trans hrv⟩
          choose s₁Of hs₁_lt hs₁_eq using hpre
          let f : (r : Fin q) → (hr : r ∈ R) → Bool → Fin q × Fin t := fun r hr b ↦
            if b then backStep r else (r, s₁Of r hr)
          have hcard : (R.attach ×ˢ (Finset.univ : Finset Bool)).card ≤ γ.inDeg v := by
            refine Finset.card_le_card_of_injOn (fun x ↦ f x.1.1 x.1.2 x.2) ?_ ?_
            · intro ⟨⟨r, hr⟩, b⟩ _
              cases b
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs₁_eq r hr⟩
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  (hback_target r).trans (Finset.mem_filter.mp hr).2⟩
            · intro ⟨⟨r₁, hr₁⟩, b₁⟩ _ ⟨⟨r₂, hr₂⟩, b₂⟩ _ heq
              have hr_eq : r₁ = r₂ := by
                have := congrArg Prod.fst heq
                cases b₁ <;> cases b₂ <;> simpa [f, backStep] using this
              subst hr_eq
              have hb_eq : b₁ = b₂ := by
                cases b₁ <;> cases b₂ <;> try rfl
                · exfalso
                  have hst := congrArg Prod.snd heq
                  dsimp only [f, backStep] at hst
                  have hv1 : (s₁Of r₁ hr₁).1 = (s₂Of r₁).1 - 1 := congrArg Fin.val hst
                  have hlt := hs₁_lt r₁ hr₁
                  have hlt' : (s₁Of r₁ hr₁).1 + 1 < (s₂Of r₁).1 := hlt
                  omega
                · exfalso
                  have hst := congrArg Prod.snd heq
                  dsimp only [f, backStep] at hst
                  have hv1 : (s₂Of r₁).1 - 1 = (s₁Of r₁ hr₁).1 := congrArg Fin.val hst
                  have hlt : (s₁Of r₁ hr₁).1 + 1 < (s₂Of r₁).1 := hs₁_lt r₁ hr₁
                  omega
              subst hb_eq; rfl
          simp only [Finset.card_product, Finset.card_attach, Finset.card_univ,
            Fintype.card_bool] at hcard
          dsimp only [kCount, R] at hcard ⊢; omega
        omega
  have hsum_all : ∑ v : Fin γ.V, (kCount v + if v =
    0 then 0 else 2) ≤ ∑ v : Fin γ.V, γ.inDeg v := by
    refine Finset.sum_le_sum fun v _ ↦ ?_
    by_cases hv : v = 0
    · simp only [hv, ↓reduceIte, add_zero]; exact hk_le_in 0
    · simp only [hv, ↓reduceIte]; exact hnonroot_bound v hv
  rw [Finset.sum_add_distrib, hsum_k, sum_inDeg] at hsum_all
  have hsum2 : ∑ v : Fin γ.V, (if v = 0 then 0 else 2) = 2 * (γ.V - 1) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin γ.V))]
    simp only [↓reduceIte, zero_add]
    have hcongr : ∑ v ∈ (Finset.univ : Finset (Fin γ.V)).erase 0, (if v = 0 then 0 else 2) =
        ∑ _v ∈ (Finset.univ : Finset (Fin γ.V)).erase 0, 2 :=
      Finset.sum_congr rfl fun v hv ↦ ite_eq_right (Finset.mem_erase.mp hv).1
    rw [hcongr, Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
    ring
  omega

/-- Pass-through degree-4 non-root vertices $V_4^{\text{pass}}(\gamma)$: non-root vertices of
degree $4$ at which no walk ends (`endCount v = 0`, equivalently `inDeg v = outDeg v = 2`). -/
@[expose] def CanonicalTraversal.passVerts {q t : ℕ} (γ : CanonicalTraversal q t) :
    Finset (Fin γ.V) :=
  Finset.univ.filter fun v ↦ v ≠ 0 ∧ γ.deg v = 4 ∧ γ.endCount v = 0

/-- Number of edges in the contracted traversal $\gamma_c$ (`def:contracted-walk`):
$|E(\gamma_c)| = |E(\gamma)| - 2 |V_4^{\text{pass}}(\gamma)|$. -/
@[expose] def CanonicalTraversal.contractedEdgeCount {q t : ℕ} (γ : CanonicalTraversal q t) : ℕ :=
  q * t - 2 * γ.passVerts.card

/-- **Lemma `lem:size-contracted`** (`poly-iterations.tex`): for every
$\gamma \in \overline{\mathcal{W}}_t^q$ (and in particular every $\gamma \in \mathcal{W}_t^q$),
$|E(\gamma_c)| \le 3 |E(\gamma)| - 6(|V(\gamma)| - 1) + 2q$. -/
theorem size_contracted_le {q t : ℕ} {γ : CanonicalTraversal q t} (hγ : γ ∈ calWBar q t) :
    γ.contractedEdgeCount + 6 * (γ.V - 1) ≤ 3 * (q * t) + 2 * q ∧
    2 * γ.passVerts.card ≤ q * t := by
  obtain ⟨heven, hnb, hlf⟩ := (Finset.mem_filter.mp hγ).2
  let NR := (Finset.univ : Finset (Fin γ.V)).erase 0
  let V2 := NR.filter fun v ↦ γ.deg v = 2
  let V4p := γ.passVerts
  let V4e := NR.filter fun v ↦ γ.deg v = 4 ∧ γ.endCount v ≠ 0
  let V6 := NR.filter fun v ↦ 6 ≤ γ.deg v
  -- Every non-root vertex has even degree ≥ 4 or = 2 (since inDeg v ≥ 2 and inDeg = outDeg +
  -- endCount)
  have hnr_deg : ∀ v ∈ NR, γ.deg v = 2 ∨ γ.deg v = 4 ∨ 6 ≤ γ.deg v := by
    intro v hv
    have hv0 : v ≠ 0 := (Finset.mem_erase.mp hv).1
    have hin := inDeg_ge_two γ heven hnb hlf hv0
    have hev := deg_even γ heven hlf v
    obtain ⟨m, hm⟩ := hev
    dsimp only [CanonicalTraversal.deg] at hm ⊢
    omega
  -- Sum of endCount over non-root vertices ≤ q
  have hsum_end : ∑ v ∈ NR, γ.endCount v ≤ q := by
    have hall : ∑ v : Fin γ.V, γ.endCount v = q := by
      dsimp only [CanonicalTraversal.endCount]
      rw [← Finset.card_biUnion (by
        intro u _ v _ huv
        refine Finset.disjoint_left.mpr fun r hr1 hr2 ↦ huv ?_
        exact (Finset.mem_filter.mp hr1).2.symm.trans (Finset.mem_filter.mp hr2).2)]
      have huniv : Finset.univ.biUnion (fun v : Fin γ.V ↦
          (Finset.univ : Finset (Fin q)).filter fun r ↦ γ.walk r (Fin.last t) = v) =
            Finset.univ := by
        ext r; simp
      rw [huniv]; simp
    exact (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _).trans_eq hall
  -- Every v ∈ V2 ∪ V4e has endCount v ≥ 2!
  have hend_ge2 : ∀ v ∈ V2 ∪ V4e, 2 ≤ γ.endCount v := by
    intro v hv
    have hmem : v ∈ V2 ∨ v ∈ V4e := Finset.mem_union.mp hv
    rcases hmem with h2 | h4
    · have hv0 : v ≠ 0 := (Finset.mem_erase.mp (Finset.mem_filter.mp h2).1).1
      have hd2 : γ.deg v = 2 := (Finset.mem_filter.mp h2).2
      have hin := inDeg_ge_two γ heven hnb hlf hv0
      have hio := inDeg_eq_outDeg_add_endCount γ hv0
      dsimp only [CanonicalTraversal.deg] at hd2; omega
    · have hv0 : v ≠ 0 := (Finset.mem_erase.mp (Finset.mem_filter.mp h4).1).1
      have hd4 : γ.deg v = 4 := (Finset.mem_filter.mp h4).2.1
      have hne0 : γ.endCount v ≠ 0 := (Finset.mem_filter.mp h4).2.2
      have hio := inDeg_eq_outDeg_add_endCount γ hv0
      dsimp only [CanonicalTraversal.deg] at hd4; omega
  have hdisj24 : Disjoint V2 V4e := Finset.disjoint_left.mpr fun v h1 h2 ↦ by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2.1; omega
  have h2_end : 2 * (V2.card + V4e.card) ≤ q := by
    have hsub : V2 ∪ V4e ⊆ NR :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    calc 2 * (V2.card + V4e.card) = 2 * (V2 ∪ V4e).card := by
            rw [Finset.card_union_of_disjoint hdisj24]
      _ = ∑ _v ∈ V2 ∪ V4e, 2 := by simp [mul_comm]
      _ ≤ ∑ v ∈ V2 ∪ V4e, γ.endCount v := Finset.sum_le_sum hend_ge2
      _ ≤ ∑ v ∈ NR, γ.endCount v :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.zero_le _
      _ ≤ q := hsum_end
  -- Partition NR into V2, V4p, V4e, V6
  have hV4p_eq : V4p = NR.filter (fun v ↦ γ.deg v = 4 ∧ γ.endCount v = 0) := by
    ext v; simp only [V4p, CanonicalTraversal.passVerts, NR, Finset.mem_filter, Finset.mem_erase,
      Finset.mem_univ, and_true, true_and]
  have hpart_sum : ∀ f : Fin γ.V → ℕ,
      ∑ v ∈ NR, f v = (∑ v ∈ V2, f v) + (∑ v ∈ V4p, f v) + (∑ v ∈ V4e, f v) + (∑ v ∈ V6, f v) := by
    intro f
    have hcov : NR = V2 ∪ V4p ∪ V4e ∪ V6 := by
      ext v
      simp only [Finset.mem_union, V2, V4p, V4e, V6, Finset.mem_filter,
        CanonicalTraversal.passVerts,
        NR, Finset.mem_erase, Finset.mem_univ, true_and, and_true]
      constructor
      · intro hv0
        rcases hnr_deg v (Finset.mem_erase.mpr ⟨hv0, Finset.mem_univ _⟩) with h2 | h4 | h6
        · left; left; left; exact ⟨hv0, h2⟩
        · by_cases he0 : γ.endCount v = 0
          · left; left; right; exact ⟨hv0, h4, he0⟩
          · left; right; exact ⟨hv0, h4, he0⟩
        · right; exact ⟨hv0, h6⟩
      · rintro (((⟨hv0, _⟩ | ⟨hv0, _⟩) | ⟨hv0, _⟩) | ⟨hv0, _⟩) <;> exact hv0
    have hd1 : Disjoint V2 V4p := Finset.disjoint_left.mpr fun v h1 h2 ↦ by
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2.2.1; omega
    have hd2 : Disjoint (V2 ∪ V4p) V4e := Finset.disjoint_left.mpr fun v h1 h2 ↦ by
      rcases Finset.mem_union.mp h1 with ha | hb
      · have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp h2).2.1; omega
      · have := (Finset.mem_filter.mp hb).2.2.2; have :=
        (Finset.mem_filter.mp h2).2.2; exact this ‹_›
    have hd3 : Disjoint (V2 ∪ V4p ∪ V4e) V6 := Finset.disjoint_left.mpr fun v h1 h2 ↦ by
      have h6 := (Finset.mem_filter.mp h2).2
      rcases Finset.mem_union.mp h1 with hab | hc
      · rcases Finset.mem_union.mp hab with ha | hb
        · have := (Finset.mem_filter.mp ha).2; omega
        · have := (Finset.mem_filter.mp hb).2.2.1; omega
      · have := (Finset.mem_filter.mp hc).2.1; omega
    conv_lhs => rw [hcov]
    rw [Finset.sum_union hd3, Finset.sum_union hd2, Finset.sum_union hd1]
  have hNR_card : γ.V - 1 = V2.card + V4p.card + V4e.card + V6.card := by
    have h1 := hpart_sum (fun _ ↦ 1)
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at h1
    have hnr : NR.card = γ.V - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  have hdeg_lb : 2 * V2.card + 4 * V4p.card + 4 * V4e.card + 6 * V6.card ≤ 2 * (q * t) := by
    have h1 := hpart_sum γ.deg
    have hsum_le : ∑ v ∈ NR, γ.deg v ≤ 2 * (q * t) :=
      (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _).trans_eq (sum_deg γ)
    have hs2 : ∑ v ∈ V2, γ.deg v = 2 * V2.card := by
      calc ∑ v ∈ V2, γ.deg v = ∑ _v ∈ V2, 2 :=
        Finset.sum_congr rfl fun v hv ↦ (Finset.mem_filter.mp hv).2
        _ = 2 * V2.card := by simp [mul_comm]
    have hs4p : ∑ v ∈ V4p, γ.deg v = 4 * V4p.card := by
      calc ∑ v ∈ V4p, γ.deg v = ∑ _v ∈ V4p, 4 :=
        Finset.sum_congr rfl fun v hv ↦ (Finset.mem_filter.mp hv).2.2.1
        _ = 4 * V4p.card := by simp [mul_comm]
    have hs4e : ∑ v ∈ V4e, γ.deg v = 4 * V4e.card := by
      calc ∑ v ∈ V4e, γ.deg v = ∑ _v ∈ V4e, 4 :=
        Finset.sum_congr rfl fun v hv ↦ (Finset.mem_filter.mp hv).2.1
        _ = 4 * V4e.card := by simp [mul_comm]
    have hs6 : 6 * V6.card ≤ ∑ v ∈ V6, γ.deg v := by
      calc 6 * V6.card = ∑ _v ∈ V6, 6 := by simp [mul_comm]
        _ ≤ ∑ v ∈ V6, γ.deg v := Finset.sum_le_sum fun v hv ↦ (Finset.mem_filter.mp hv).2
    omega
  have h2p_le : 2 * V4p.card ≤ q * t := by omega
  have hV4p_card : V4p.card = γ.passVerts.card := rfl
  dsimp only [CanonicalTraversal.contractedEdgeCount]
  refine ⟨by omega, h2p_le⟩

/-! ### Section 4: Compression Encoding and Traversal Counting (`lem:walk-number`) -/

/-- For a pass-through vertex `v ∈ γ.passVerts`, `inDeg v = 2` and `outDeg v = 2`. -/
theorem passVerts_inDeg_outDeg {q t : ℕ} {γ : CanonicalTraversal q t}
    (v : Fin γ.V) (hv : v ∈ γ.passVerts) :
    γ.inDeg v = 2 ∧ γ.outDeg v = 2 := by
  obtain ⟨hv0, hd4, he0⟩ := (Finset.mem_filter.mp hv).2
  have hio := inDeg_eq_outDeg_add_endCount γ hv0
  dsimp only [CanonicalTraversal.deg] at hd4
  omega

/-- Every pass-through vertex `v ∈ γ.passVerts` has **exactly 2 distinct neighbors**, each
incident with multiplicity 2 in `γ.edgeMultiset`. -/
private theorem passVerts_two_neighbors {q t : ℕ} {γ : CanonicalTraversal q t}
    (hγ : γ ∈ calWBar q t) {v : Fin γ.V} (hv : v ∈ γ.passVerts) :
    ∃ a b : Fin γ.V, a ≠ b ∧
      γ.edgeMultiset.count s(v, a) = 2 ∧ γ.edgeMultiset.count s(v, b) = 2 ∧
      ∀ u : Fin γ.V, γ.edgeMultiset.count s(v, u) ≠ 0 → u = a ∨ u = b := by
  obtain ⟨heven, hnb, hlf⟩ := (Finset.mem_filter.mp hγ).2
  obtain ⟨hv0, hd4, he0⟩ := (Finset.mem_filter.mp hv).2
  have hsum := deg_eq_sum_incident_edges γ hlf v
  rw [hd4] at hsum
  let N := Finset.univ.filter fun u : Fin γ.V ↦ γ.edgeMultiset.count s(v, u) ≠ 0
  have hN_ge2 : ∀ u ∈ N, 2 ≤ γ.edgeMultiset.count s(v, u) := fun u hu ↦ by
    have hne := (Finset.mem_filter.mp hu).2
    obtain ⟨m, hm⟩ := heven s(v, u); omega
  have hsumN : ∑ u ∈ N, γ.edgeMultiset.count s(v, u) = 4 := by
    rw [hsum]
    refine Finset.sum_subset (Finset.subset_univ _) fun u _ hu ↦ by
      simp only [N, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hu; exact hu
  have hN_card_le2 : N.card ≤ 2 := by
    have h2 : 2 * N.card ≤ 4 := by
      calc 2 * N.card = ∑ _u ∈ N, 2 := by simp [mul_comm]
        _ ≤ ∑ u ∈ N, γ.edgeMultiset.count s(v, u) := Finset.sum_le_sum hN_ge2
        _ = 4 := hsumN
    omega
  have hN_card_ne0 : N.card ≠ 0 := by
    intro h0; rw [Finset.card_eq_zero.mp h0, Finset.sum_empty] at hsumN; omega
  have hN_card_ne1 : N.card ≠ 1 := by
    intro h1
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
    -- If v has only ONE neighbor a, then every outgoing step from v goes to a, and every incoming
    -- step enters from a, contradicting non-backtracking since outDeg v = 2!
    have hout2 : γ.outDeg v = 2 := (passVerts_inDeg_outDeg v hv).2
    obtain ⟨⟨r, s⟩, hrs⟩ := Finset.card_pos.mp (by omega : 0 < γ.outDeg v)
    have hv_at : γ.walk r s.castSucc = v := (Finset.mem_filter.mp hrs).2
    have hs_ne0 : s.castSucc ≠ 0 := fun h0 ↦ hv0 (by rw [← hv_at, h0, γ.starts_root r])
    obtain ⟨s', hs'⟩ := Fin.exists_succ_eq.mpr hs_ne0
    have hprev_in : γ.walk r s'.castSucc ∈ N := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Multiset.count_pos.mpr ?_ |>.ne'⟩
      dsimp only [CanonicalTraversal.edgeMultiset_eq]
      refine Multiset.mem_map.mpr ⟨(r, s'), Finset.mem_univ _, ?_⟩
      rw [hs', hv_at, Sym2.eq_swap]
    have hnext_in : γ.walk r s.succ ∈ N := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Multiset.count_pos.mpr ?_ |>.ne'⟩
      dsimp only [CanonicalTraversal.edgeMultiset_eq]
      refine Multiset.mem_map.mpr ⟨(r, s), Finset.mem_univ _, ?_⟩
      rw [hv_at]
    rw [ha, Finset.mem_singleton] at hprev_in hnext_in
    have hval : s.1 = s'.1 + 1 := by
      have := congrArg Fin.val hs'; simp only [Fin.val_succ, Fin.val_castSucc] at this; omega
    have hnb_eq := hnb r s'.1 (by omega)
    have h1eq : (⟨s'.1 + 2, by omega⟩ : Fin (t + 1)) = s.succ := Fin.ext (by simp [hval])
    rw [h1eq, hnext_in] at hnb_eq
    exact hnb_eq hprev_in.symm
  have hN_card2 : N.card = 2 := by omega
  obtain ⟨a, b, hab, hNab⟩ := Finset.card_eq_two.mp hN_card2
  have ha2 := hN_ge2 a (by rw [hNab]; simp)
  have hb2 := hN_ge2 b (by rw [hNab]; simp)
  rw [hNab, Finset.sum_pair hab] at hsumN
  refine ⟨a, b, hab, by omega, by omega, fun u hu ↦ ?_⟩
  have huN : u ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
  rw [hNab, Finset.mem_insert, Finset.mem_singleton] at huN
  exact huN

/-- Helper: given any walk `w` of length `t` with `w 0 ∉ P` and `w t ∉ P`, the sequence of indices
`0 = s_0 < s_1 < ... < s_m = t` where `w s_j ∉ P` determines `m` maximal segments.
In fact, across all `q` walks of `γ ∈ calWBar q t`, the total number of non-pass-through
steps (steps starting at a vertex `∉ γ.passVerts`) is `M = γ.contractedEdgeCount`. -/
theorem nonPass_step_count {q t : ℕ} {γ : CanonicalTraversal q t}
    (_hγ : γ ∈ calWBar q t) :
    ((Finset.univ : Finset (Fin q × Fin t)).filter fun p ↦
      γ.walk p.1 p.2.castSucc ∉ γ.passVerts).card = γ.contractedEdgeCount := by
  have htot : ((Finset.univ : Finset (Fin q × Fin t)).filter fun p ↦
        γ.walk p.1 p.2.castSucc ∉ γ.passVerts).card +
      ((Finset.univ : Finset (Fin q × Fin t)).filter fun p ↦
        γ.walk p.1 p.2.castSucc ∈ γ.passVerts).card = q * t := by
    rw [add_comm, Finset.card_filter_add_card_filter_not]
    simp
  have hpass : ((Finset.univ : Finset (Fin q × Fin t)).filter fun p ↦
      γ.walk p.1 p.2.castSucc ∈ γ.passVerts).card = 2 * γ.passVerts.card := by
    have hbi : (Finset.univ : Finset (Fin q × Fin t)).filter (fun p ↦
        γ.walk p.1 p.2.castSucc ∈ γ.passVerts) =
      γ.passVerts.biUnion (fun v ↦ (Finset.univ : Finset (Fin q × Fin t)).filter fun p ↦
        γ.walk p.1 p.2.castSucc = v) := by
      ext p; simp
    rw [hbi, Finset.card_biUnion (by
      intro u _ v _ huv
      refine Finset.disjoint_left.mpr fun p hp1 hp2 ↦ huv ?_
      exact (Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)]
    calc ∑ v ∈ γ.passVerts, γ.outDeg v = ∑ _v ∈ γ.passVerts, 2 :=
          Finset.sum_congr rfl fun v hv ↦ (passVerts_inDeg_outDeg v hv).2
      _ = 2 * γ.passVerts.card := by simp [mul_comm]
  dsimp only [CanonicalTraversal.contractedEdgeCount]
  omega

/-- A single maximal $K$-to-$K$ segment inside a traversal $\gamma$, indexed by walk `r`,
start step `sStart < t`, and end step `sEnd ≤ t` (with `sStart < sEnd`), where `walk r sStart ∉ P`,
`walk r sEnd ∉ P`, and every strict interior vertex `walk r s` (`sStart < s < sEnd`) is in `P`. -/
private structure WalkSegment (q t : ℕ) where
  walkIdx : Fin q
  startStep : Fin t
  endStep : Fin (t + 1)
  lt_end : startStep.1 < endStep.1

theorem walk_step_unique_segment {q t : ℕ} (γ : CanonicalTraversal q t)
    (r : Fin q) (s₀ : Fin t) (_hstart : γ.walk r s₀.castSucc ∉ γ.passVerts) :
    ∃ s₁ : Fin (t + 1), s₀.1 < s₁.1 ∧ γ.walk r s₁ ∉ γ.passVerts ∧
      ∀ k : ℕ, (hk1 : s₀.1 < k) → (hk2 : k < s₁.1) →
        γ.walk r ⟨k, by omega⟩ ∈ γ.passVerts := by
  classical
  have hend_not : γ.walk r (Fin.last t) ∉ γ.passVerts := by
    intro hm
    have he0 : γ.endCount (γ.walk r (Fin.last t)) = 0 := (Finset.mem_filter.mp hm).2.2.2
    have hpos : 0 < γ.endCount (γ.walk r (Fin.last t)) :=
      Finset.card_pos.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    omega
  let P : ℕ → Prop := fun m ↦ ∃ hm : m < t + 1, s₀.1 < m ∧ γ.walk r ⟨m, hm⟩ ∉ γ.passVerts
  have hP : ∃ m, P m := ⟨t, by omega, s₀.isLt, hend_not⟩
  refine ⟨⟨Nat.find hP, (Nat.find_spec hP).1⟩, (Nat.find_spec hP).2.1, (Nat.find_spec hP).2.2, ?_⟩
  intro k hk1 hk2
  by_contra hnot
  exact Nat.find_min hP hk2 ⟨by have := (Nat.find_spec hP).1; omega, hk1, hnot⟩

/-- **Unique partner property of length-$\ge 2$ segments**:
if a segment `(r, s₀, s₁)` has length `s₁ - s₀ ≥ 2` (so `walk r (s₀ + 1) ∈ γ.passVerts`), then the
first edge `{walk r s₀, walk r (s₀ + 1)}` has multiplicity 2 in `γ`, and its unique OTHER traversal
belongs to a unique partner segment `(r', s₀', s₁') ≠ (r, s₀, s₁)` of the **exact same length**,
traversing the **exact same sequence of internal vertices** either forward or in reverse! -/
theorem segment_unique_partner {q t : ℕ} {γ : CanonicalTraversal q t}
    (hγ : γ ∈ calWBar q t)
    (r : Fin q) (s₀ : Fin t) (s₁ : Fin (t + 1)) (hlen : s₀.1 + 2 ≤ s₁.1)
    (hstart : γ.walk r s₀.castSucc ∉ γ.passVerts) (hend : γ.walk r s₁ ∉ γ.passVerts)
    (hint : ∀ k : ℕ, s₀.1 < k → (hk : k < s₁.1) → γ.walk r ⟨k, by omega⟩ ∈ γ.passVerts) :
    ∃ (r' : Fin q) (s₀' : Fin t) (s₁' : Fin (t + 1)) (isRev : Bool),
      (r', s₀') ≠ (r, s₀) ∧
      ∃ (_hlen : s₁'.1 - s₀'.1 = s₁.1 - s₀.1),
      γ.walk r' s₀'.castSucc ∉ γ.passVerts ∧ γ.walk r' s₁' ∉ γ.passVerts ∧
      (∀ k : ℕ, s₀'.1 < k → (hk : k < s₁'.1) → γ.walk r' ⟨k, by omega⟩ ∈ γ.passVerts) ∧
      (∀ j : ℕ, (hj : j ≤ s₁.1 - s₀.1) →
        γ.walk r' ⟨if isRev then s₁'.1 - j else s₀'.1 + j, by split_ifs <;> omega⟩ =
          γ.walk r ⟨s₀.1 + j, by have := s₁.isLt; omega⟩) := by
  obtain ⟨heven, hnb, hlf⟩ := (Finset.mem_filter.mp hγ).2
  -- First interior vertex p₁ = walk r (s₀ + 1) ∈ passVerts
  let p₁ := γ.walk r s₀.succ
  have hp₁ : p₁ ∈ γ.passVerts := hint (s₀.1 + 1) (by omega) (by omega)
  let x := γ.walk r s₀.castSucc
  -- Edge s(x, p₁) has count = 2 in γ.edgeMultiset!
  have hc_eq2 : γ.edgeMultiset.count s(p₁, x) = 2 := by
    obtain ⟨a, b, _, ha2, hb2, hall⟩ := passVerts_two_neighbors hγ hp₁
    have hpos : γ.edgeMultiset.count s(p₁, x) ≠ 0 := by
      refine (Multiset.count_pos.mpr ?_).ne'
      dsimp only [CanonicalTraversal.edgeMultiset_eq]
      refine Multiset.mem_map.mpr ⟨(r, s₀), Finset.mem_univ _, ?_⟩
      rw [Sym2.eq_swap]
    rcases hall x hpos with rfl | rfl <;> assumption
  -- Therefore there is a unique other step (r', step') ≠ (r, s₀) traversing s(x, p₁)
  have hex_other : ∃ e' : Fin q × Fin t, e' ≠ (r, s₀) ∧
      s(γ.walk e'.1 e'.2.castSucc, γ.walk e'.1 e'.2.succ) = s(x, p₁) := by
    by_contra hall
    push Not at hall
    have hle1 : γ.edgeMultiset.count s(p₁, x) ≤ 1 := by
      dsimp only [CanonicalTraversal.edgeMultiset_eq]
      rw [Multiset.count_map]
      have hsub : (Finset.univ : Finset (Fin q × Fin t)).filter (fun e ↦
          s(p₁, x) = s(γ.walk e.1 e.2.castSucc, γ.walk e.1 e.2.succ)) ⊆ {(r, s₀)} := by
        intro e he
        by_contra hne
        exact hall e (Finset.notMem_singleton.mp hne)
          ((Finset.mem_filter.mp he).2.symm.trans (Sym2.eq_swap))
      exact (Finset.card_le_card hsub).trans (by simp)
    omega
  obtain ⟨⟨r', step'⟩, hne_step, hedge'⟩ := hex_other
  -- Key deterministic continuation lemma for pass-through vertices:
  -- if two walks match on step (u, v) where v ∈ passVerts, their next vertex MUST agree!
  have hdet_fwd : ∀ {r₁ r₂ : Fin q} {a₁ a₂ : ℕ} (ha1 : a₁ + 2 ≤ t) (ha2 : a₂ + 2 ≤ t),
      γ.walk r₁ ⟨a₁, by omega⟩ = γ.walk r₂ ⟨a₂, by omega⟩ →
      γ.walk r₁ ⟨a₁ + 1, by omega⟩ = γ.walk r₂ ⟨a₂ + 1, by omega⟩ →
      γ.walk r₁ ⟨a₁ + 1, by omega⟩ ∈ γ.passVerts →
      γ.walk r₁ ⟨a₁ + 2, by omega⟩ = γ.walk r₂ ⟨a₂ + 2, by omega⟩ := by
    intro r₁ r₂ a₁ a₂ ha1 ha2 h0 h1 hv
    obtain ⟨a, b, hab, _, _, hall⟩ := passVerts_two_neighbors hγ hv
    have hnbr : ∀ (r0 : Fin q) (k : Fin t),
        γ.walk r0 k.castSucc = γ.walk r₁ ⟨a₁ + 1, by omega⟩ →
        γ.walk r0 k.succ = a ∨ γ.walk r0 k.succ = b := fun r0 k hk ↦ by
      refine hall _ (Multiset.count_pos.mpr ?_).ne'
      dsimp only [CanonicalTraversal.edgeMultiset_eq]
      exact Multiset.mem_map.mpr ⟨(r0, k), Finset.mem_univ _, by rw [hk]⟩
    have hnbr_in : ∀ (r0 : Fin q) (k : Fin t),
        γ.walk r0 k.succ = γ.walk r₁ ⟨a₁ + 1, by omega⟩ →
        γ.walk r0 k.castSucc = a ∨ γ.walk r0 k.castSucc = b := fun r0 k hk ↦ by
      refine hall _ (Multiset.count_pos.mpr ?_).ne'
      dsimp only [CanonicalTraversal.edgeMultiset_eq]
      exact Multiset.mem_map.mpr ⟨(r0, k), Finset.mem_univ _, by rw [hk, Sym2.eq_swap]⟩
    have hprev := hnbr_in r₁ ⟨a₁, by omega⟩ rfl
    have hn1 := hnbr r₁ ⟨a₁ + 1, by omega⟩ rfl
    have hn2 := hnbr r₂ ⟨a₂ + 1, by omega⟩ h1.symm
    have hnb1 : γ.walk r₁ ⟨a₁ + 2, by omega⟩ ≠ γ.walk r₁ ⟨a₁, by omega⟩ := hnb r₁ a₁ ha1
    have hnb2 : γ.walk r₂ ⟨a₂ + 2, by omega⟩ ≠ γ.walk r₂ ⟨a₂, by omega⟩ := hnb r₂ a₂ ha2
    rw [← h0] at hnb2
    rcases hprev with hp | hp <;> rcases hn1 with h1' | h1' <;> rcases hn2 with h2' | h2'
    · exact absurd (h1'.trans hp.symm) hnb1
    · exact absurd (h1'.trans hp.symm) hnb1
    · exact absurd (h2'.trans hp.symm) hnb2
    · exact h1'.trans h2'.symm
    · exact h1'.trans h2'.symm
    · exact absurd (h2'.trans hp.symm) hnb2
    · exact absurd (h1'.trans hp.symm) hnb1
    · exact absurd (h1'.trans hp.symm) hnb1
  have hdet_rev : ∀ {r₁ r₂ : Fin q} {a₁ a₂ : ℕ} (ha1 : a₁ + 2 ≤ t) (ha2 : a₂ + 2 ≤ t),
      γ.walk r₁ ⟨a₁, by omega⟩ = γ.walk r₂ ⟨a₂ + 2, by omega⟩ →
      γ.walk r₁ ⟨a₁ + 1, by omega⟩ = γ.walk r₂ ⟨a₂ + 1, by omega⟩ →
      γ.walk r₁ ⟨a₁ + 1, by omega⟩ ∈ γ.passVerts →
      γ.walk r₁ ⟨a₁ + 2, by omega⟩ = γ.walk r₂ ⟨a₂, by omega⟩ := by
    intro r₁ r₂ a₁ a₂ ha1 ha2 h0 h1 hv
    obtain ⟨a, b, hab, _, _, hall⟩ := passVerts_two_neighbors hγ hv
    have hnbr : ∀ (r0 : Fin q) (k : Fin t),
        γ.walk r0 k.castSucc = γ.walk r₁ ⟨a₁ + 1, by omega⟩ →
        γ.walk r0 k.succ = a ∨ γ.walk r0 k.succ = b := fun r0 k hk ↦ by
      refine hall _ (Multiset.count_pos.mpr ?_).ne'
      dsimp only [CanonicalTraversal.edgeMultiset_eq]
      exact Multiset.mem_map.mpr ⟨(r0, k), Finset.mem_univ _, by rw [hk]⟩
    have hnbr_in : ∀ (r0 : Fin q) (k : Fin t),
        γ.walk r0 k.succ = γ.walk r₁ ⟨a₁ + 1, by omega⟩ →
        γ.walk r0 k.castSucc = a ∨ γ.walk r0 k.castSucc = b := fun r0 k hk ↦ by
      refine hall _ (Multiset.count_pos.mpr ?_).ne'
      dsimp only [CanonicalTraversal.edgeMultiset_eq]
      exact Multiset.mem_map.mpr ⟨(r0, k), Finset.mem_univ _, by rw [hk, Sym2.eq_swap]⟩
    have hprev := hnbr_in r₁ ⟨a₁, by omega⟩ rfl
    have hn1 := hnbr r₁ ⟨a₁ + 1, by omega⟩ rfl
    have hn2 := hnbr_in r₂ ⟨a₂, by omega⟩ h1.symm
    have hnb1 : γ.walk r₁ ⟨a₁ + 2, by omega⟩ ≠ γ.walk r₁ ⟨a₁, by omega⟩ := hnb r₁ a₁ ha1
    have hnb2 : γ.walk r₂ ⟨a₂ + 2, by omega⟩ ≠ γ.walk r₂ ⟨a₂, by omega⟩ := hnb r₂ a₂ ha2
    rw [← h0] at hnb2
    rcases hprev with hp | hp <;> rcases hn1 with h1' | h1' <;> rcases hn2 with h2' | h2'
    · exact absurd (h1'.trans hp.symm) hnb1
    · exact absurd (h1'.trans hp.symm) hnb1
    · exact absurd (hp.trans h2'.symm) hnb2
    · exact h1'.trans h2'.symm
    · exact h1'.trans h2'.symm
    · exact absurd (hp.trans h2'.symm) hnb2
    · exact absurd (h1'.trans hp.symm) hnb1
    · exact absurd (h1'.trans hp.symm) hnb1
  -- Case split on orientation of step'
  rw [Sym2.eq_iff] at hedge'
  rcases hedge' with ⟨hfwd0, hfwd1⟩ | ⟨hrev0, hrev1⟩
  · -- Forward match: walk r' step' = x, walk r' (step' + 1) = p₁
    have hlen_le : step'.1 + (s₁.1 - s₀.1) ≤ t ∧
        ∀ j : ℕ, (hj : j ≤ s₁.1 - s₀.1) →
          ∃ hlt : step'.1 + j ≤ t,
            γ.walk r' ⟨step'.1 + j, by omega⟩ =
              γ.walk r ⟨s₀.1 + j, by have := s₁.isLt; omega⟩ := by
      have hind : ∀ (j : ℕ) (_hj : j ≤ s₁.1 - s₀.1),
          ∃ hlt : step'.1 + j ≤ t,
            γ.walk r' ⟨step'.1 + j, by omega⟩ =
              γ.walk r ⟨s₀.1 + j, by have := s₁.isLt; omega⟩ := by
        intro j hj
        induction j using Nat.strong_induction_on with
        | ind j ih =>
          match j with
          | 0 => exact ⟨by omega, hfwd0⟩
          | 1 => exact ⟨by omega, hfwd1⟩
          | j' + 2 =>
            obtain ⟨hlt1, heq1⟩ := ih (j' + 1) (by omega) (by omega)
            obtain ⟨hlt0, heq0⟩ := ih j' (by omega) (by omega)
            have hv_in : γ.walk r ⟨s₀.1 + (j' + 1), by have := s₁.isLt; omega⟩ ∈ γ.passVerts :=
              hint (s₀.1 + j' + 1) (by omega) (by omega)
            have hne_end : step'.1 + (j' + 1) < t := by
              by_contra hge
              have heq_t : (⟨step'.1 + (j' + 1), by omega⟩ : Fin (t + 1)) = Fin.last t :=
                Fin.ext (by simp only [Fin.val_last]; omega)
              have hend_v : γ.walk r' (Fin.last t) ∈ γ.passVerts := by
                rw [← heq_t, heq1]; exact hv_in
              have he0 := (Finset.mem_filter.mp hend_v).2.2.2
              have hpos : 0 < γ.endCount (γ.walk r' (Fin.last t)) :=
                Finset.card_pos.mpr ⟨r', Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
              omega
            refine ⟨by omega, ?_⟩
            exact (hdet_fwd (a₁ := s₀.1 + j') (a₂ := step'.1 + j') (by have := s₁.isLt; omega)
              (by omega) heq0.symm heq1.symm hv_in).symm
      exact ⟨(hind (s₁.1 - s₀.1) le_rfl).1, hind⟩
    refine ⟨r', step', ⟨step'.1 + (s₁.1 - s₀.1), by omega⟩, false, hne_step,
      ⟨by dsimp only; omega, by rwa [hfwd0], ?_, ?_, ?_⟩⟩
    · obtain ⟨_, heq⟩ := hlen_le.2 (s₁.1 - s₀.1) le_rfl
      have hs1_eq : (⟨s₀.1 + (s₁.1 - s₀.1), by have := s₁.isLt; omega⟩ : Fin (t + 1)) = s₁ :=
        Fin.ext (by dsimp only; omega)
      rw [hs1_eq] at heq; rwa [heq]
    · intro k hk1 hk2
      dsimp only at hk2
      obtain ⟨_, heq⟩ := hlen_le.2 (k - step'.1) (by omega)
      have hk_eq : (⟨step'.1 + (k - step'.1), by omega⟩ : Fin (t + 1)) = ⟨k, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hk_eq] at heq; rw [heq]
      exact hint (s₀.1 + (k - step'.1)) (by omega) (by omega)
    · intro j hj
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact (hlen_le.2 j hj).2
  · -- Reverse match: walk r' step' = p₁, walk r' (step' + 1) = x
    have hlen_le : s₁.1 - s₀.1 ≤ step'.1 + 1 ∧
        ∀ j : ℕ, (hj : j ≤ s₁.1 - s₀.1) →
          ∃ hge : j ≤ step'.1 + 1,
            γ.walk r' ⟨step'.1 + 1 - j, by omega⟩ =
              γ.walk r ⟨s₀.1 + j, by have := s₁.isLt; omega⟩ := by
      have hind : ∀ (j : ℕ) (_hj : j ≤ s₁.1 - s₀.1),
          ∃ hge : j ≤ step'.1 + 1,
            γ.walk r' ⟨step'.1 + 1 - j, by omega⟩ =
              γ.walk r ⟨s₀.1 + j, by have := s₁.isLt; omega⟩ := by
        intro j hj
        induction j using Nat.strong_induction_on with
        | ind j ih =>
          match j with
          | 0 => exact ⟨by omega, hrev1⟩
          | 1 => exact ⟨by omega, hrev0⟩
          | j' + 2 =>
            obtain ⟨hge1, heq1⟩ := ih (j' + 1) (by omega) (by omega)
            obtain ⟨hge0, heq0⟩ := ih j' (by omega) (by omega)
            have hv_in : γ.walk r ⟨s₀.1 + (j' + 1), by have := s₁.isLt; omega⟩ ∈ γ.passVerts :=
              hint (s₀.1 + j' + 1) (by omega) (by omega)
            have hpos_idx : 0 < step'.1 + 1 - (j' + 1) := by
              by_contra h0
              have hz : (⟨step'.1 + 1 - (j' + 1), by omega⟩ : Fin (t + 1)) = 0 :=
                Fin.ext (by simp only [Fin.val_zero]; omega)
              have hroot : (0 : Fin γ.V) ∈ γ.passVerts := by
                rw [← γ.starts_root r', ← hz, heq1]; exact hv_in
              exact (Finset.mem_filter.mp hroot).2.1 rfl
            refine ⟨by omega, ?_⟩
            have ha₂_eq : step'.1 + 1 - (j' + 2) + 2 = step'.1 + 1 - j' := by omega
            have ha₂_eq1 : step'.1 + 1 - (j' + 2) + 1 = step'.1 + 1 - (j' + 1) := by omega
            have h0' : γ.walk r ⟨s₀.1 + j', by have := s₁.isLt; omega⟩ =
                γ.walk r' ⟨step'.1 + 1 - (j' + 2) + 2, by omega⟩ := by
              have : (⟨step'.1 + 1 - (j' + 2) + 2, by omega⟩ : Fin (t + 1)) =
                  ⟨step'.1 + 1 - j', by omega⟩ := Fin.ext ha₂_eq
              rw [this]; exact heq0.symm
            have h1' : γ.walk r ⟨s₀.1 + j' + 1, by have := s₁.isLt; omega⟩ =
                γ.walk r' ⟨step'.1 + 1 - (j' + 2) + 1, by omega⟩ := by
              have : (⟨step'.1 + 1 - (j' + 2) + 1, by omega⟩ : Fin (t + 1)) =
                  ⟨step'.1 + 1 - (j' + 1), by omega⟩ := Fin.ext ha₂_eq1
              rw [this]; exact heq1.symm
            exact (hdet_rev (a₁ := s₀.1 + j') (a₂ := step'.1 + 1 - (j' + 2))
              (by have := s₁.isLt; omega) (by omega) h0' h1' hv_in).symm
      exact ⟨(hind (s₁.1 - s₀.1) le_rfl).1, hind⟩
    let s₀' : Fin t := ⟨step'.1 + 1 - (s₁.1 - s₀.1), by omega⟩
    let s₁' : Fin (t + 1) := step'.succ
    have hne' : (r', s₀') ≠ (r, s₀) := by
      intro heq
      have hr_eq : r' = r := congrArg Prod.fst heq
      have hs_eq : s₀'.1 = s₀.1 := congrArg (fun p ↦ p.2.1) heq
      subst hr_eq
      have hlen_eq : step'.1 + 1 - s₀.1 = s₁.1 - s₀.1 := by dsimp only [s₀'] at hs_eq; omega
      have hpal : ∀ (j : ℕ) (_hj : j ≤ s₁.1 - s₀.1),
          γ.walk r' ⟨s₁.1 - j, by have := s₁.isLt; omega⟩ =
            γ.walk r' ⟨s₀.1 + j, by have := s₁.isLt; omega⟩ := by
        intro j hj
        obtain ⟨_, heq_j⟩ := hlen_le.2 j hj
        have hidx : (⟨step'.1 + 1 - j, by omega⟩ : Fin (t + 1)) =
            ⟨s₁.1 - j, by have := s₁.isLt; omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [← hidx]; exact heq_j
      let half := (s₁.1 - s₀.1) / 2
      by_cases hev : Even (s₁.1 - s₀.1)
      · have h1 := hpal (half - 1) (by omega)
        have hidx1 : (⟨s₁.1 - (half - 1), by have := s₁.isLt; omega⟩ : Fin (t + 1)) =
            ⟨s₀.1 + (half - 1) + 2, by have := s₁.isLt; omega⟩ :=
          Fin.ext (by obtain ⟨m, hm⟩ := hev; dsimp only [half]; omega)
        rw [hidx1] at h1
        exact hnb r' (s₀.1 + (half - 1)) (by have := s₁.isLt; omega) h1
      · have h1 := hpal half (by omega)
        have hidx1 : (⟨s₁.1 - half, by have := s₁.isLt; omega⟩ : Fin (t + 1)) =
            (⟨s₀.1 + half, by have := s₁.isLt; omega⟩ : Fin t).succ := Fin.ext (by
          rw [Nat.not_even_iff_odd] at hev; obtain ⟨m, hm⟩ := hev
          dsimp only [half]; simp only [Fin.val_succ]; omega)
        rw [hidx1] at h1
        exact hlf r' ⟨s₀.1 + half, by have := s₁.isLt; omega⟩ h1.symm
    refine ⟨r', s₀', s₁', true, hne',
      ⟨by dsimp only [s₀', s₁']; simp only [Fin.val_succ]; omega, ?_, by rwa [hrev1], ?_, ?_⟩⟩
    · obtain ⟨_, heq⟩ := hlen_le.2 (s₁.1 - s₀.1) le_rfl
      have hs1_eq : (⟨s₀.1 + (s₁.1 - s₀.1), by have := s₁.isLt; omega⟩ : Fin (t + 1)) = s₁ :=
        Fin.ext (by dsimp only; omega)
      rw [hs1_eq] at heq
      have hs0'_eq : s₀'.castSucc = ⟨step'.1 + 1 - (s₁.1 - s₀.1), by omega⟩ := Fin.ext rfl
      rw [hs0'_eq, heq]; exact hend
    · intro k hk1 hk2
      dsimp only [s₀', s₁'] at hk1 hk2
      simp only [Fin.val_succ] at hk2
      obtain ⟨_, heq⟩ :=
        hlen_le.2 (s₁'.1 - k) (by dsimp only [s₁']; simp only [Fin.val_succ]; omega)
      have hk_eq : (⟨step'.1 + 1 - (s₁'.1 - k), by omega⟩ : Fin (t + 1)) = ⟨k, by omega⟩ :=
        Fin.ext (by dsimp only [s₁']; simp only [Fin.val_succ]; omega)
      rw [hk_eq] at heq; rw [heq]
      exact hint (s₀.1 + (s₁'.1 - k)) (by dsimp only [s₁']; simp only [Fin.val_succ]; omega)
        (by dsimp only [s₁']; simp only [Fin.val_succ]; omega)
    · intro j hj
      simp only [↓reduceIte]
      exact (hlen_le.2 j hj).2

/-- Elementary binomial-exponential bound: for $0 \le p \le M \le E$,
$M^M \binom{E}{p} \le (e \cdot E)^M$. -/
theorem pow_mul_choose_le_exp_mul_pow {p M E : ℕ} (hpM : p ≤ M) (hME : M ≤ E) :
    ((M : ℝ) ^ M) * (Nat.choose E p : ℝ) ≤ (Real.exp 1 * (E : ℝ)) ^ M := by
  by_cases hM0 : M = 0
  · subst hM0
    have hp0 : p = 0 := by omega
    subst hp0; simp
  · have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
    have hE_pos : (0 : ℝ) < (E : ℝ) := Nat.cast_pos.mpr (by omega)
    have hch : (Nat.choose E p : ℝ) ≤ (E : ℝ) ^ p / (p.factorial : ℝ) := by
      have hdesc : Nat.choose E p * p.factorial ≤ E ^ p := by
        rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
        exact Nat.descFactorial_le_pow E p
      have hfact_pos : (0 : ℝ) < (p.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos p)
      rw [le_div_iff₀ hfact_pos]
      exact_mod_cast hdesc
    have hsplit : (M : ℝ) ^ M * ((E : ℝ) ^ p / (p.factorial : ℝ)) =
        ((M : ℝ) / (E : ℝ)) ^ (M - p) * ((M : ℝ) ^ p / (p.factorial : ℝ)) * (E : ℝ) ^ M := by
      rw [div_pow]
      have hMsplit : (M : ℝ) ^ M = (M : ℝ) ^ (M - p) * (M : ℝ) ^ p := by
        rw [← pow_add, Nat.sub_add_cancel hpM]
      have hEsplit : (E : ℝ) ^ M = (E : ℝ) ^ (M - p) * (E : ℝ) ^ p := by
        rw [← pow_add, Nat.sub_add_cancel hpM]
      rw [hMsplit, hEsplit]
      have hEp : (E : ℝ) ^ (M - p) ≠ 0 := pow_ne_zero _ hE_pos.ne'
      field_simp [hEp]
    have hrat_le1 : ((M : ℝ) / (E : ℝ)) ^ (M - p) ≤ 1 :=
      pow_le_one₀ (by positivity) ((div_le_one hE_pos).mpr (by exact_mod_cast hME))
    have hexp_le : (M : ℝ) ^ p / (p.factorial : ℝ) ≤ Real.exp (M : ℝ) :=
      Real.pow_div_factorial_le_exp (M : ℝ) (by positivity) p
    have hexp_eq : Real.exp (M : ℝ) = (Real.exp 1) ^ M := by
      rw [← Real.exp_nat_mul, mul_one]
    calc (M : ℝ) ^ M * (Nat.choose E p : ℝ)
        ≤ (M : ℝ) ^ M * ((E : ℝ) ^ p / (p.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left hch (by positivity)
      _ = ((M : ℝ) / (E : ℝ)) ^ (M - p) * ((M : ℝ) ^ p / (p.factorial : ℝ)) * (E : ℝ) ^ M := hsplit
      _ ≤ 1 * Real.exp (M : ℝ) * (E : ℝ) ^ M := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul hrat_le1 hexp_le (by positivity) (by positivity)
      _ = (Real.exp 1 * (E : ℝ)) ^ M := by rw [one_mul, hexp_eq, mul_pow]

end Papers.arxiv_2404_07881

end
