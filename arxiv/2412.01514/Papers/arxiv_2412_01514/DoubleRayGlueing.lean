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

public import PaperLib.Combinatorics.Digraph.Ends
public import Papers.arxiv_2412_01514.Counterexample

/-!
# Glueing Rays and Anti-Rays into Disjoint Double Rays

Formalization of Proposition `\label{prop:rays+anti=double}` and its conditional corollary with
Problem `\label{prob:GKR1.3}` from Section 4 (`\label{sec:ex}`) of Matthias Hamann and Karl Heuer,
"An end degree for digraphs" (`arXiv:2412.01514v2`, `End-degree_arx_v2.tex`, lines 602–623):

- **`prop_rays_anti_eq_double` (`\label{prop:rays+anti=double}`)**: For every `n : ℕ`, if a digraph
  `D` contains `n` rays `R_0, …, R_{n-1}` and `n` anti-rays `Q_0, …, Q_{n-1}` that are all
  pairwise vertex-disjoint and lie in the same Zuther end `ω`, then there exist `n` pairwise
  vertex-disjoint double rays in `D` whose forward and backward tails lie in `ω`.
- **`exists_infinite_disjoint_doubleRays_of_doubleRayUbiquity`**: Combining
  `prop_rays_anti_eq_double` with `DoubleRayUbiquityProblem` (Gut–Krill–Reich Problem 1.3) yields
  infinitely many pairwise vertex-disjoint double rays whenever every `n : ℕ` admits `n` pairwise
  vertex-disjoint rays and anti-rays in the same end `ω`.

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2412_01514

open Digraph Set

section DoubleRayGlueing

private lemma paramDipath_startVertex_eq {V : Type*} {D : Digraph V} (p : ParamDipath D) :
    p.startVertex = p.toFun 0 := rfl

private lemma paramDipath_endVertex_eq {V : Type*} {D : Digraph V} (p : ParamDipath D) :
    p.endVertex = p.toFun (Fin.last p.len) := rfl

private lemma paramAntiRay_reverse_apply {V : Type*} {D : Digraph V} (q : ParamAntiRay D) (n : ℕ) :
    q.reverse n = q n := rfl

private def glueAntiRayDipathRay {V : Type*} {D : Digraph V}
    (q : ParamAntiRay D) (k : ℕ) (p : ParamDipath D) (r : ParamRay D) (m : ℕ)
    (hq0 : q k = p.startVertex) (hr0 : p.endVertex = r m)
    (hdisj_qr : Disjoint (range q.toFun) (range r.toFun))
    (hp_len : 1 ≤ p.len)
    (hp_int : ∀ i : Fin (p.len + 1), i ≠ 0 → i ≠ Fin.last p.len →
      p.toFun i ∉ range q.toFun ∧ p.toFun i ∉ range r.toFun) :
    ParamDoubleRay D where
  toFun
    | Int.ofNat n =>
      if h : n ≤ p.len then p.toFun ⟨n, Nat.lt_succ_of_le h⟩
      else r (m + (n - p.len))
    | Int.negSucc n => q (k + (n + 1))
  injective' := by
    have hq_not_int : ∀ u (i : Fin (p.len + 1)), q (k + (u + 1)) = p.toFun i → False := by
      intro u i heq
      by_cases hi0 : i = 0
      · subst hi0
        have : q (k + (u + 1)) = q k := heq.trans hq0.symm
        have := q.injective' this
        omega
      · by_cases hil : i = Fin.last p.len
        · subst hil
          have hmem_r : p.endVertex ∈ range r.toFun := ⟨m, hr0.symm⟩
          exact Set.disjoint_left.mp hdisj_qr ⟨k + (u + 1), rfl⟩ (heq ▸ hmem_r)
        · exact (hp_int i hi0 hil).1 ⟨k + (u + 1), heq⟩
    have hr_not_int : ∀ u (i : Fin (p.len + 1)), r (m + (u + 1)) = p.toFun i → False := by
      intro u i heq
      by_cases hil : i = Fin.last p.len
      · subst hil
        have : r (m + (u + 1)) = r m := heq.trans hr0
        have := r.injective' this
        omega
      · by_cases hi0 : i = 0
        · subst hi0
          have hmem_q : p.startVertex ∈ range q.toFun := ⟨k, hq0⟩
          exact Set.disjoint_left.mp hdisj_qr (heq ▸ hmem_q) ⟨m + (u + 1), rfl⟩
        · exact (hp_int i hi0 hil).2 ⟨m + (u + 1), heq⟩
    intro z₁ z₂ heq
    cases z₁ with
    | ofNat n₁ =>
      cases z₂ with
      | ofNat n₂ =>
        dsimp only at heq
        split_ifs at heq with h₁ h₂ h₂
        · have := Fin.val_eq_of_eq (p.injective' heq)
          exact congrArg Int.ofNat this
        · exfalso
          obtain ⟨u, rfl⟩ : ∃ u, n₂ = p.len + (u + 1) := ⟨n₂ - p.len - 1, by omega⟩
          have hsub : p.len + (u + 1) - p.len = u + 1 := by omega
          rw [hsub] at heq
          exact hr_not_int u ⟨n₁, Nat.lt_succ_of_le h₁⟩ heq.symm
        · exfalso
          obtain ⟨u, rfl⟩ : ∃ u, n₁ = p.len + (u + 1) := ⟨n₁ - p.len - 1, by omega⟩
          have hsub : p.len + (u + 1) - p.len = u + 1 := by omega
          rw [hsub] at heq
          exact hr_not_int u ⟨n₂, Nat.lt_succ_of_le h₂⟩ heq
        · have := r.injective' heq
          exact congrArg Int.ofNat (by omega)
      | negSucc n₂ =>
        dsimp only at heq
        split_ifs at heq with h₁
        · exact (hq_not_int n₂ ⟨n₁, Nat.lt_succ_of_le h₁⟩ heq.symm).elim
        · exact (Set.disjoint_left.mp hdisj_qr ⟨k + (n₂ + 1), rfl⟩
            ⟨m + (n₁ - p.len), heq⟩).elim
    | negSucc n₁ =>
      cases z₂ with
      | ofNat n₂ =>
        dsimp only at heq
        split_ifs at heq with h₂
        · exact (hq_not_int n₁ ⟨n₂, Nat.lt_succ_of_le h₂⟩ heq).elim
        · exact (Set.disjoint_left.mp hdisj_qr ⟨k + (n₁ + 1), rfl⟩
            ⟨m + (n₂ - p.len), heq.symm⟩).elim
      | negSucc n₂ =>
        dsimp only at heq
        have := q.injective' heq
        exact congrArg Int.negSucc (by omega)
  adj' z := by
    cases z with
    | ofNat n =>
      by_cases h1 : n < p.len
      · have h2 : n + 1 ≤ p.len := Nat.succ_le_of_lt h1
        have h3 : n ≤ p.len := le_of_lt h1
        change D.Adj (if h : n ≤ p.len then p.toFun ⟨n, Nat.lt_succ_of_le h⟩ else _)
          (if h : n + 1 ≤ p.len then p.toFun ⟨n + 1, Nat.lt_succ_of_le h⟩ else _)
        split_ifs
        exact p.adj' ⟨n, h1⟩
      · by_cases heq : n = p.len
        · subst heq
          change D.Adj (if h : p.len ≤ p.len then p.toFun ⟨p.len, Nat.lt_succ_of_le h⟩ else _)
            (if h : p.len + 1 ≤ p.len then _ else r (m + (p.len + 1 - p.len)))
          split_ifs
          · omega
          · have hlast : p.toFun ⟨p.len, Nat.lt_succ_self p.len⟩ = r m := hr0
            have hsub : p.len + 1 - p.len = 1 := by omega
            rw [hlast, hsub]
            exact r.adj' m
          · omega
          · omega
        · change D.Adj (if h : n ≤ p.len then _ else r (m + (n - p.len)))
            (if h : n + 1 ≤ p.len then _ else r (m + (n + 1 - p.len)))
          split_ifs
          · omega
          · omega
          · omega
          · have hidx : m + (n + 1 - p.len) = m + (n - p.len) + 1 := by omega
            rw [hidx]
            exact r.adj' (m + (n - p.len))
    | negSucc n =>
      cases n with
      | zero =>
        change D.Adj (q (k + 1)) (if h : 0 ≤ p.len then p.toFun ⟨0, Nat.lt_succ_of_le h⟩ else _)
        split_ifs
        · have h0 : p.toFun ⟨0, Nat.lt_succ_of_le (Nat.zero_le _)⟩ = q k := hq0.symm
          rw [h0]
          exact q.adj' k
        · omega
      | succ n =>
        change D.Adj (q (k + (n + 1 + 1))) (q (k + (n + 1)))
        exact q.adj' (k + (n + 1))

private lemma glueAntiRayDipathRay_verts_subset {V : Type*} {D : Digraph V}
    (q : ParamAntiRay D) (k : ℕ) (p : ParamDipath D) (r : ParamRay D) (m : ℕ)
    (hq0 : q k = p.startVertex) (hr0 : p.endVertex = r m)
    (hdisj_qr : Disjoint (range q.toFun) (range r.toFun))
    (hp_len : 1 ≤ p.len)
    (hp_int : ∀ i : Fin (p.len + 1), i ≠ 0 → i ≠ Fin.last p.len →
      p.toFun i ∉ range q.toFun ∧ p.toFun i ∉ range r.toFun) :
    (glueAntiRayDipathRay q k p r m hq0 hr0 hdisj_qr hp_len hp_int).toSubgraph.verts ⊆
      range q.toFun ∪ range p.toFun ∪ range r.toFun := by
  rintro _ ⟨z, rfl⟩
  cases z with
  | ofNat n =>
    dsimp only [glueAntiRayDipathRay]
    split_ifs with h
    · exact .inl (.inr ⟨⟨n, Nat.lt_succ_of_le h⟩, rfl⟩)
    · exact .inr ⟨m + (n - p.len), rfl⟩
  | negSucc n =>
    exact .inl (.inl ⟨k + (n + 1), rfl⟩)

private lemma glueAntiRayDipathRay_forward_end {V : Type*} {D : Digraph V}
    (q : ParamAntiRay D) (k : ℕ) (p : ParamDipath D) (r : ParamRay D) (m : ℕ)
    (hq0 : q k = p.startVertex) (hr0 : p.endVertex = r m)
    (hdisj_qr : Disjoint (range q.toFun) (range r.toFun))
    (hp_len : 1 ≤ p.len)
    (hp_int : ∀ i : Fin (p.len + 1), i ≠ 0 → i ≠ Fin.last p.len →
      p.toFun i ∉ range q.toFun ∧ p.toFun i ∉ range r.toFun)
    {ω : End D} (hω : r.toSubgraph ∈ ω.rays) :
    (ParamDoubleRay.forwardRay
      (glueAntiRayDipathRay q k p r m hq0 hr0 hdisj_qr hp_len hp_int)).toSubgraph ∈
      ω.rays := by
  let ℓ := glueAntiRayDipathRay q k p r m hq0 hr0 hdisj_qr hp_len hp_int
  have hshift : ∀ u : ℕ, ParamDoubleRay.forwardRay ℓ (u + p.len) = r (m + u) := by
    intro u
    change ℓ (Int.ofNat (u + p.len)) = r (m + u)
    dsimp only [ℓ, glueAntiRayDipathRay]
    split_ifs with h
    · have hu0 : u = 0 := by omega
      subst hu0
      have hr0' : p.toFun (Fin.last p.len) = r m := by
        rwa [paramDipath_endVertex_eq] at hr0
      simpa [Fin.last] using hr0'
    · congr 1; omega
  have htail_eq :
      (ParamDoubleRay.forwardRay ℓ).toSubgraph.rayTail (ParamDoubleRay.forwardRay ℓ p.len) =
      r.toSubgraph.rayTail (r m) := by
    rw [(ParamDoubleRay.forwardRay ℓ).rayTail_eq, r.rayTail_eq]
    ext x y
    · simp only [ParamRay.toSubgraph_verts, Set.mem_range]
      refine ⟨?_, ?_⟩
      · rintro ⟨u, rfl⟩
        exact ⟨u, by simpa [Nat.add_comm] using (hshift u).symm⟩
      · rintro ⟨u, rfl⟩
        exact ⟨u, by simpa [Nat.add_comm] using hshift u⟩
    · simp only [ParamRay.toSubgraph_adj]
      refine ⟨?_, ?_⟩
      · rintro ⟨u, rfl, rfl⟩
        refine ⟨u, by simpa [Nat.add_comm] using (hshift u).symm, ?_⟩
        simpa [Nat.add_comm, Nat.add_left_comm] using (hshift (u + 1)).symm
      · rintro ⟨u, rfl, rfl⟩
        refine ⟨u, by simpa [Nat.add_comm] using hshift u, ?_⟩
        simpa [Nat.add_comm, Nat.add_left_comm] using hshift (u + 1)
  have endMk_congr : ∀ {H₁ H₂ : Subgraph D}
      (h₁ : H₁.IsRay ∨ H₁.IsAntiRay) (h₂ : H₂.IsRay ∨ H₂.IsAntiRay),
      H₁ = H₂ → End.mk H₁ h₁ = End.mk H₂ h₂ := by
    rintro H _ h₁ h₂ rfl; rfl
  rcases hω with ⟨hr_ray, hr_ex, hmk_r⟩
  have hℓ_ray := (ParamDoubleRay.forwardRay ℓ).isRay_toSubgraph
  refine ⟨hℓ_ray, .inl hℓ_ray, ?_⟩
  rw [← End.rayTail_mk hℓ_ray ⟨p.len, rfl⟩]
  exact (endMk_congr _ (.inl (r.toSubgraph.isRay_rayTail hr_ray ⟨m, rfl⟩)) htail_eq).trans
    ((End.rayTail_mk hr_ray ⟨m, rfl⟩).trans hmk_r)

private lemma glueAntiRayDipathRay_backward_end {V : Type*} {D : Digraph V}
    (q : ParamAntiRay D) (k : ℕ) (p : ParamDipath D) (r : ParamRay D) (m : ℕ)
    (hq0 : q k = p.startVertex) (hr0 : p.endVertex = r m)
    (hdisj_qr : Disjoint (range q.toFun) (range r.toFun))
    (hp_len : 1 ≤ p.len)
    (hp_int : ∀ i : Fin (p.len + 1), i ≠ 0 → i ≠ Fin.last p.len →
      p.toFun i ∉ range q.toFun ∧ p.toFun i ∉ range r.toFun)
    {ω : End D} (hω : q.toSubgraph ∈ ω.antiRays) :
    (ParamDoubleRay.backwardAntiRay
      (glueAntiRayDipathRay q k p r m hq0 hr0 hdisj_qr hp_len hp_int)).toSubgraph ∈
      ω.antiRays := by
  let ℓ := glueAntiRayDipathRay q k p r m hq0 hr0 hdisj_qr hp_len hp_int
  have hshift : ∀ u : ℕ, ParamDoubleRay.backwardAntiRay ℓ u = q (k + u) := by
    intro u
    cases u with
    | zero =>
      change (if h : 0 ≤ p.len then p.toFun ⟨0, Nat.lt_succ_of_le h⟩ else r (m + (0 - p.len))) =
        q (k + 0)
      split_ifs
      · exact hq0.symm
      · omega
    | succ u =>
      change q (k + (u + 1)) = q (k + (u + 1))
      rfl
  have htail_eq :
      (ParamDoubleRay.backwardAntiRay ℓ).toSubgraph = q.toSubgraph.antiRayTail (q k) := by
    have hrev_tail : q.toSubgraph.antiRayTail (q k) =
        (q.reverse.toSubgraph.rayTail (q.reverse k)).reverse := rfl
    rw [hrev_tail, q.reverse.rayTail_eq]
    ext x y
    · simp only [Subgraph.reverse_verts, ParamRay.toSubgraph_verts, Set.mem_range]
      refine ⟨?_, ?_⟩
      · rintro ⟨u, rfl⟩
        exact ⟨u, by simpa [paramAntiRay_reverse_apply, Nat.add_comm] using (hshift u).symm⟩
      · rintro ⟨u, rfl⟩
        exact ⟨u, by simpa [paramAntiRay_reverse_apply, Nat.add_comm] using hshift u⟩
    · simp only [Subgraph.reverse_adj, ParamRay.toSubgraph_adj]
      refine ⟨?_, ?_⟩
      · rintro ⟨u, rfl, rfl⟩
        refine ⟨u, by simpa [paramAntiRay_reverse_apply, Nat.add_comm] using (hshift u).symm, ?_⟩
        simpa [paramAntiRay_reverse_apply, Nat.add_comm, Nat.add_left_comm] using
          (hshift (u + 1)).symm
      · rintro ⟨u, rfl, rfl⟩
        refine ⟨u, by simpa [paramAntiRay_reverse_apply, Nat.add_comm] using hshift u, ?_⟩
        simpa [paramAntiRay_reverse_apply, Nat.add_comm, Nat.add_left_comm] using
          (hshift (u + 1))
  have endMk_congr : ∀ {H₁ H₂ : Subgraph D}
      (h₁ : H₁.IsRay ∨ H₁.IsAntiRay) (h₂ : H₂.IsRay ∨ H₂.IsAntiRay),
      H₁ = H₂ → End.mk H₁ h₁ = End.mk H₂ h₂ := by
    rintro H _ h₁ h₂ rfl; rfl
  rcases hω with ⟨hq_anti, hq_ex, hmk_q⟩
  have hℓ_anti : (ParamDoubleRay.backwardAntiRay ℓ).toSubgraph.IsAntiRay :=
    (paramAntiRayEquiv D (ParamDoubleRay.backwardAntiRay ℓ)).2
  refine ⟨hℓ_anti, .inr hℓ_anti, ?_⟩
  have hq_tail_anti := q.toSubgraph.isAntiRay_antiRayTail hq_anti ⟨k, rfl⟩
  exact (endMk_congr _ (.inr hq_tail_anti) htail_eq).trans
    ((End.antiRayTail_mk hq_anti ⟨k, rfl⟩).trans hmk_q)

/-- **Proposition (`\label{prop:rays+anti=double}`)**: For every `n : ℕ`, if a digraph `D`
contains `n` rays and `n` anti-rays that are all pairwise vertex-disjoint and lie in the same
end `ω`, then there exist `n` pairwise vertex-disjoint double rays in `D` whose forward and
backward tails lie in `ω`. -/
theorem prop_rays_anti_eq_double {V : Type*} (D : Digraph V) (ω : End D) (n : ℕ)
    (R Q : Fin n → Subgraph D)
    (hR : ∀ i, R i ∈ ω.rays)
    (hQ : ∀ i, Q i ∈ ω.antiRays)
    (hR_disj : Pairwise fun i j ↦ (R i).VertexDisjoint (R j))
    (hQ_disj : Pairwise fun i j ↦ (Q i).VertexDisjoint (Q j))
    (hRQ_disj : ∀ i j, (R i).VertexDisjoint (Q j)) :
    ∃ L : Fin n → ParamDoubleRay D,
      (∀ i, (ParamDoubleRay.forwardRay (L i)).toSubgraph ∈ ω.rays ∧
            (ParamDoubleRay.backwardAntiRay (L i)).toSubgraph ∈ ω.antiRays) ∧
      Pairwise fun i j ↦ (L i).toSubgraph.VertexDisjoint (L j).toSubgraph := by
  classical
  by_cases hn0 : n = 0
  · subst hn0
    exact ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  have hdom_all : ∀ a b : Fin n, RayDominates D (Q a) (R b) := by
    intro a b
    rcases hQ a with ⟨_, hq_ex, hmk_q⟩
    rcases hR b with ⟨_, hr_ex, hmk_r⟩
    exact (End.mk_le_mk_iff hq_ex hr_ex).mp (le_of_eq (hmk_q.trans hmk_r.symm))
  choose Pab hPab_ab hPab_disj using fun a b : Fin n ↦
    (rayDominates_iff_forall_fin D (Q a) (R b)).mp (hdom_all a b) n
  let Uall : Set V := ⋃ (a : Fin n) (b : Fin n) (k : Fin n), (Pab a b k).verts
  have hUall_fin : Uall.Finite :=
    Set.finite_iUnion fun a ↦ Set.finite_iUnion fun b ↦ Set.finite_iUnion fun k ↦
      (hPab_ab a b k).isDipath.verts_finite
  let q : Fin n → ParamAntiRay D := fun a ↦ (paramAntiRayEquiv D).symm ⟨Q a, (hQ a).1⟩
  have hq_eq : ∀ a, (q a).toSubgraph = Q a := fun a ↦
    congrArg Subtype.val ((paramAntiRayEquiv D).apply_symm_apply ⟨Q a, (hQ a).1⟩)
  let r : Fin n → ParamRay D := fun b ↦ (paramRayEquiv D).symm ⟨R b, (hR b).1⟩
  have hr_eq : ∀ b, (r b).toSubgraph = R b := fun b ↦
    congrArg Subtype.val ((paramRayEquiv D).apply_symm_apply ⟨R b, (hR b).1⟩)
  have hKq_ex : ∀ a : Fin n, ∃ K : ℕ, ∀ u : ℕ, q a u ∈ Uall → u < K := by
    intro a
    have hpre : (Uall.preimage (q a).toFun).Finite := hUall_fin.preimage (q a).injective'.injOn
    obtain ⟨B₀, hB₀⟩ := hpre.bddAbove
    exact ⟨B₀ + 1, fun u hu ↦ Nat.lt_succ_of_le (hB₀ hu)⟩
  choose K hK using hKq_ex
  have hMr_ex : ∀ b : Fin n, ∃ M : ℕ, ∀ v : ℕ, r b v ∈ Uall → v < M := by
    intro b
    have hpre : (Uall.preimage (r b).toFun).Finite := hUall_fin.preimage (r b).injective'.injOn
    obtain ⟨B₀, hB₀⟩ := hpre.bddAbove
    exact ⟨B₀ + 1, fun v hv ↦ Nat.lt_succ_of_le (hB₀ hv)⟩
  choose M hM using hMr_ex
  let x : Fin n → V := fun a ↦ q a (K a)
  let y : Fin n → V := fun b ↦ r b (M b)
  have hx_mem_Q : ∀ a, x a ∈ (Q a).verts := fun a ↦ by rw [← hq_eq a]; exact ⟨K a, rfl⟩
  have hy_mem_R : ∀ b, y b ∈ (R b).verts := fun b ↦ by rw [← hr_eq b]; exact ⟨M b, rfl⟩
  have hx_inj : Function.Injective x := by
    intro a₁ a₂ heq
    by_contra hne
    exact Set.disjoint_left.mp (hQ_disj hne) (hx_mem_Q a₁) (heq ▸ hx_mem_Q a₂)
  have hy_inj : Function.Injective y := by
    intro b₁ b₂ heq
    by_contra hne
    exact Set.disjoint_left.mp (hR_disj hne) (hy_mem_R b₁) (heq ▸ hy_mem_R b₂)
  let SegQ : Fin n → Set V := fun a ↦ (q a).toFun '' {u | u ≤ K a}
  let SegR : Fin n → Set V := fun b ↦ (r b).toFun '' {v | v ≤ M b}
  have hSegQ_sub : ∀ a, SegQ a ⊆ (Q a).verts := by
    rintro a _ ⟨u, _, rfl⟩; rw [← hq_eq a]; exact ⟨u, rfl⟩
  have hSegR_sub : ∀ b, SegR b ⊆ (R b).verts := by
    rintro b _ ⟨v, _, rfl⟩; rw [← hr_eq b]; exact ⟨v, rfl⟩
  let VH : Set V := (⋃ a : Fin n, SegQ a) ∪ Uall ∪ (⋃ b : Fin n, SegR b)
  let DH : Digraph VH := (D.induceSubgraph VH).coe
  let XH : Set VH := {z : VH | z.1 ∈ range x}
  let YH : Set VH := {z : VH | z.1 ∈ range y}
  have hx_VH : ∀ a, x a ∈ VH := fun a ↦
    .inl (.inl (Set.mem_iUnion.mpr ⟨a, ⟨K a, show K a ≤ K a from le_rfl, rfl⟩⟩))
  have hy_VH : ∀ b, y b ∈ VH := fun b ↦
    .inr (Set.mem_iUnion.mpr ⟨b, ⟨M b, show M b ≤ M b from le_rfl, rfl⟩⟩)
  have hsepH : ∀ SH : Set VH, SeparatesVertices DH XH YH SH → (n : ℕ∞) ≤ SH.encard := by
    intro SH hsep
    by_contra hlt
    push Not at hlt
    have hSH_fin : SH.Finite := Set.encard_lt_top_iff.mp (lt_of_lt_of_le hlt le_top)
    obtain ⟨Sf, rfl⟩ := hSH_fin.exists_finset_coe
    rw [Set.encard_coe_eq_coe_finsetCard, Nat.cast_lt] at hlt
    let S : Set V := Subtype.val '' (Sf : Set VH)
    have exists_miss : ∀ (F : Fin n → Set V), Pairwise (fun i j ↦ Disjoint (F i) (F j)) →
        ∃ i₀ : Fin n, Disjoint (F i₀) S := by
      intro F hF_disj
      by_contra hall
      push Not at hall
      have hex_pt : ∀ i : Fin n, ∃ z ∈ (Sf : Set VH), z.1 ∈ F i := by
        intro i
        obtain ⟨v, hvF, z, hzS, rfl⟩ := Set.not_disjoint_iff.mp (hall i)
        exact ⟨z, hzS, hvF⟩
      choose z hzS hzF using hex_pt
      let φ : Fin n → Sf := fun i ↦ ⟨z i, hzS i⟩
      have hφ_inj : Function.Injective φ := by
        intro i j hij
        by_contra hne
        have hz_eq : z i = z j := congrArg Subtype.val hij
        exact Set.disjoint_left.mp (hF_disj hne) (hzF i) (hz_eq ▸ hzF j)
      have := Fintype.card_le_of_injective φ hφ_inj
      simp at this
      omega
    obtain ⟨a₀, ha₀_disj⟩ := exists_miss SegQ fun i j hne ↦
      (hQ_disj hne).mono (hSegQ_sub i) (hSegQ_sub j)
    obtain ⟨b₀, hb₀_disj⟩ := exists_miss SegR fun i j hne ↦
      (hR_disj hne).mono (hSegR_sub i) (hSegR_sub j)
    obtain ⟨k₀, hk₀_disj⟩ := exists_miss (fun k ↦ (Pab a₀ b₀ k).verts) (hPab_disj a₀ b₀)
    rcases hPab_ab a₀ b₀ k₀ with ⟨p0, hp0_eq, hp0_start, hp0_end, _⟩
    have hp0_start_Q : p0.startVertex ∈ (q a₀).toSubgraph.verts := by
      rw [hq_eq a₀]; exact hp0_start
    have hp0_end_R : p0.endVertex ∈ (r b₀).toSubgraph.verts := by
      rw [hr_eq b₀]; exact hp0_end
    rcases hp0_start_Q with ⟨u₀, hu₀_eq⟩
    rcases hp0_end_R with ⟨v₀, hv₀_eq⟩
    change (q a₀).toFun u₀ = p0.startVertex at hu₀_eq
    have hu₀_lt : u₀ < K a₀ := hK a₀ u₀ (Set.mem_iUnion.mpr ⟨a₀, Set.mem_iUnion.mpr ⟨b₀,
      Set.mem_iUnion.mpr ⟨k₀, by rw [← hp0_eq, hu₀_eq]; exact ⟨0, rfl⟩⟩⟩⟩)
    have hv₀_lt : v₀ < M b₀ := hM b₀ v₀ (Set.mem_iUnion.mpr ⟨a₀, Set.mem_iUnion.mpr ⟨b₀,
      Set.mem_iUnion.mpr ⟨k₀, by rw [← hp0_eq, hv₀_eq]; exact ⟨Fin.last p0.len, rfl⟩⟩⟩⟩)
    let ptQ (t : ℕ) (ht : t ≤ K a₀) : VH :=
      ⟨q a₀ t, .inl (.inl (Set.mem_iUnion.mpr ⟨a₀, ⟨t, ht, rfl⟩⟩))⟩
    have hwalkQ : ∀ d (hd : u₀ + d ≤ K a₀),
        TauCeti.ReachableAvoiding DH.AdjHom (Sf : Set VH)
          (ptQ (u₀ + d) hd) (ptQ u₀ (by omega)) := by
      intro d
      induction d with
      | zero =>
        intro hd
        refine TauCeti.ReachableAvoiding.refl fun hmem ↦ ?_
        exact Set.disjoint_left.mp ha₀_disj ⟨u₀, by omega, rfl⟩ ⟨ptQ u₀ (by omega), hmem, rfl⟩
      | succ d ih =>
        intro hd
        have hadjH : DH.AdjHom (ptQ (u₀ + (d + 1)) hd) (ptQ (u₀ + d) (by omega)) :=
          ⟨(ptQ (u₀ + (d + 1)) hd).2, (ptQ (u₀ + d) (by omega)).2, (q a₀).adj' (u₀ + d)⟩
        have hnotS : ptQ (u₀ + (d + 1)) hd ∉ (Sf : Set VH) := fun hmem ↦
          Set.disjoint_left.mp ha₀_disj ⟨u₀ + (d + 1), hd, rfl⟩
            ⟨ptQ (u₀ + (d + 1)) hd, hmem, rfl⟩
        exact ((TauCeti.ReachableAvoiding.refl hnotS).tail hadjH
          (fun hmem ↦ Set.disjoint_left.mp ha₀_disj ⟨u₀ + d, show u₀ + d ≤ K a₀ by omega, rfl⟩
            ⟨ptQ (u₀ + d) (by omega), hmem, rfl⟩)).trans (ih (by omega))
    let ptR (t : ℕ) (ht : t ≤ M b₀) : VH :=
      ⟨r b₀ t, .inr (Set.mem_iUnion.mpr ⟨b₀, ⟨t, ht, rfl⟩⟩)⟩
    have hwalkR : ∀ d (hd : v₀ + d ≤ M b₀),
        TauCeti.ReachableAvoiding DH.AdjHom (Sf : Set VH)
          (ptR v₀ (by omega)) (ptR (v₀ + d) hd) := by
      intro d
      induction d with
      | zero =>
        intro hd
        refine TauCeti.ReachableAvoiding.refl fun hmem ↦ ?_
        exact Set.disjoint_left.mp hb₀_disj ⟨v₀, by omega, rfl⟩ ⟨ptR v₀ (by omega), hmem, rfl⟩
      | succ d ih =>
        intro hd
        have hadjH : DH.AdjHom (ptR (v₀ + d) (by omega)) (ptR (v₀ + (d + 1)) hd) :=
          ⟨(ptR (v₀ + d) (by omega)).2, (ptR (v₀ + (d + 1)) hd).2, (r b₀).adj' (v₀ + d)⟩
        have hnotS : ptR (v₀ + (d + 1)) hd ∉ (Sf : Set VH) := fun hmem ↦
          Set.disjoint_left.mp hb₀_disj ⟨v₀ + (d + 1), hd, rfl⟩
            ⟨ptR (v₀ + (d + 1)) hd, hmem, rfl⟩
        exact (ih (by omega)).tail hadjH hnotS
    have hp0_VH : ∀ m : Fin (p0.len + 1), p0.toFun m ∈ VH := fun m ↦
      .inl (.inr (Set.mem_iUnion.mpr ⟨a₀, Set.mem_iUnion.mpr ⟨b₀,
        Set.mem_iUnion.mpr ⟨k₀, by rw [← hp0_eq]; exact ⟨m, rfl⟩⟩⟩⟩))
    have hp0_disj : Disjoint (range p0.toFun) S := by
      rwa [← hp0_eq] at hk₀_disj
    have hwalkP : ∀ (t : ℕ) (ht : t ≤ p0.len),
        TauCeti.ReachableAvoiding DH.AdjHom (Sf : Set VH)
          ⟨p0.toFun 0, hp0_VH 0⟩ ⟨p0.toFun ⟨t, Nat.lt_succ_of_le ht⟩, hp0_VH _⟩ := by
      intro t
      induction t with
      | zero =>
        intro _
        refine TauCeti.ReachableAvoiding.refl fun hmem ↦ ?_
        exact Set.disjoint_left.mp hp0_disj ⟨0, rfl⟩ ⟨⟨p0.toFun 0, hp0_VH 0⟩, hmem, rfl⟩
      | succ t ih =>
        intro ht
        have hadjH : DH.AdjHom
            ⟨p0.toFun ⟨t, Nat.lt_succ_of_le (by omega)⟩, hp0_VH _⟩
            ⟨p0.toFun ⟨t + 1, Nat.lt_succ_of_le ht⟩, hp0_VH _⟩ :=
          ⟨hp0_VH _, hp0_VH _, p0.adj' ⟨t, Nat.lt_of_succ_le ht⟩⟩
        have hnotS : ⟨p0.toFun ⟨t + 1, Nat.lt_succ_of_le ht⟩, hp0_VH _⟩ ∉ (Sf : Set VH) :=
          fun hmem ↦ Set.disjoint_left.mp hp0_disj ⟨⟨t + 1, Nat.lt_succ_of_le ht⟩, rfl⟩
            ⟨⟨p0.toFun ⟨t + 1, Nat.lt_succ_of_le ht⟩, hp0_VH _⟩, hmem, rfl⟩
        exact (ih (by omega)).tail hadjH hnotS
    have hQ_to_P : ptQ u₀ (by omega) = ⟨p0.toFun 0, hp0_VH 0⟩ := Subtype.ext hu₀_eq
    have hP_to_R : ⟨p0.toFun ⟨p0.len, Nat.lt_succ_self p0.len⟩, hp0_VH _⟩ = ptR v₀ (by omega) :=
      Subtype.ext hv₀_eq.symm
    have hQ_start : ptQ (u₀ + (K a₀ - u₀)) (by omega) = ⟨x a₀, hx_VH a₀⟩ := by
      apply Subtype.ext; dsimp [ptQ, x]; rw [Nat.add_sub_of_le (le_of_lt hu₀_lt)]
    have hR_end : ptR (v₀ + (M b₀ - v₀)) (by omega) = ⟨y b₀, hy_VH b₀⟩ := by
      apply Subtype.ext; dsimp [ptR, y]; rw [Nat.add_sub_of_le (le_of_lt hv₀_lt)]
    have hreach_total : TauCeti.ReachableAvoiding DH.AdjHom (Sf : Set VH)
        ⟨x a₀, hx_VH a₀⟩ ⟨y b₀, hy_VH b₀⟩ := by
      rw [← hQ_start, ← hR_end]
      refine (hwalkQ (K a₀ - u₀) (by omega)).trans ?_
      rw [hQ_to_P]
      refine (hwalkP p0.len le_rfl).trans ?_
      rw [hP_to_R]
      exact hwalkR (M b₀ - v₀) (by omega)
    exact (separatesVertices_iff_not_reachableAvoiding DH XH YH (Sf : Set VH)).mp hsep
      ⟨x a₀, hx_VH a₀⟩ ⟨a₀, rfl⟩ ⟨y b₀, hy_VH b₀⟩ ⟨b₀, rfl⟩ hreach_total
  obtain ⟨PH, hPH_ab, hPH_disj⟩ :=
    (exists_disjoint_abDipaths_iff_forall_le_encard_separator DH XH YH n).mpr hsepH
  choose pH hpH_eq hpH_start hpH_end hpH_int using fun i : Fin n ↦ hPH_ab i
  let p : Fin n → ParamDipath D := fun i ↦
    { len := (pH i).len
      toFun := fun m ↦ ((pH i).toFun m).1
      injective' := fun m₁ m₂ heq ↦ (pH i).injective' (Subtype.ext heq)
      adj' := fun m ↦ ((pH i).adj' m).2.2 }
  have hp_VH : ∀ i (m : Fin ((p i).len + 1)), (p i).toFun m ∈ VH := fun i m ↦
    ((pH i).toFun m).2
  have hp_disj : Pairwise fun i j ↦ Disjoint (range (p i).toFun) (range (p j).toFun) := by
    intro i j hne
    rw [Set.disjoint_left]
    rintro _ ⟨m₁, rfl⟩ ⟨m₂, heq⟩
    have hmem1 : (pH i).toFun m₁ ∈ (PH i).verts := by rw [← hpH_eq i]; exact ⟨m₁, rfl⟩
    have hmem2 : (pH j).toFun m₂ ∈ (PH j).verts := by rw [← hpH_eq j]; exact ⟨m₂, rfl⟩
    exact Set.disjoint_left.mp (hPH_disj hne) hmem1 ((Subtype.ext heq) ▸ hmem2)
  choose σA hσA using fun i : Fin n ↦ hpH_start i
  choose σB hσB using fun i : Fin n ↦ hpH_end i
  have hσA_inj : Function.Injective σA := by
    intro i j hij
    by_contra hne
    have hstart_eq : (p i).startVertex = (p j).startVertex :=
      (hσA i).symm.trans ((congrArg x hij).trans (hσA j))
    exact Set.disjoint_left.mp (hp_disj hne) ⟨0, rfl⟩ ⟨0, hstart_eq.symm⟩
  have hσB_inj : Function.Injective σB := by
    intro i j hij
    by_contra hne
    have hend_eq : (p i).endVertex = (p j).endVertex :=
      (hσB i).symm.trans ((congrArg y hij).trans (hσB j))
    exact Set.disjoint_left.mp (hp_disj hne) ⟨Fin.last (p i).len, rfl⟩
      ⟨Fin.last (p j).len, hend_eq.symm⟩
  have hq_tail_not_VH : ∀ a (u : ℕ), 1 ≤ u → q a (K a + u) ∉ VH := by
    intro a u hu hmem
    rcases hmem with (hQ_mem | hU_mem) | hR_mem
    · rcases Set.mem_iUnion.mp hQ_mem with ⟨a', u', hu'_le, heq⟩
      change u' ≤ K a' at hu'_le
      by_cases ha_eq : a' = a
      · subst ha_eq
        have hinv : u' = K a' + u := (q a').injective' heq
        omega
      · exact Set.disjoint_left.mp (hQ_disj ha_eq) (hSegQ_sub a' ⟨u', hu'_le, rfl⟩)
          (by rw [← hq_eq a, heq]; exact ⟨K a + u, rfl⟩)
    · have := hK a (K a + u) hU_mem
      omega
    · rcases Set.mem_iUnion.mp hR_mem with ⟨b', hR_mem'⟩
      exact Set.disjoint_left.mp (hRQ_disj b' a) (hSegR_sub b' hR_mem')
        (by rw [← hq_eq a]; exact ⟨K a + u, rfl⟩)
  have hr_tail_not_VH : ∀ b (v : ℕ), 1 ≤ v → r b (M b + v) ∉ VH := by
    intro b v hv hmem
    rcases hmem with (hQ_mem | hU_mem) | hR_mem
    · rcases Set.mem_iUnion.mp hQ_mem with ⟨a', hQ_mem'⟩
      exact Set.disjoint_left.mp (hRQ_disj b a') (by rw [← hr_eq b]; exact ⟨M b + v, rfl⟩)
        (hSegQ_sub a' hQ_mem')
    · have := hM b (M b + v) hU_mem
      omega
    · rcases Set.mem_iUnion.mp hR_mem with ⟨b', v', hv'_le, heq⟩
      change v' ≤ M b' at hv'_le
      by_cases hb_eq : b' = b
      · subst hb_eq
        have hinv : v' = M b' + v := (r b').injective' heq
        omega
      · exact Set.disjoint_left.mp (hR_disj hb_eq) (hSegR_sub b' ⟨v', hv'_le, rfl⟩)
          (by rw [← hr_eq b, heq]; exact ⟨M b + v, rfl⟩)
  let qTail : Fin n → ParamAntiRay D := fun i ↦
    { toFun := fun u ↦ q (σA i) (K (σA i) + u)
      injective' := fun u₁ u₂ heq ↦ by
        have := (q (σA i)).injective' heq; omega
      adj' := fun u ↦ by
        have hadj := (q (σA i)).adj' (K (σA i) + u)
        have hidx : K (σA i) + u + 1 = K (σA i) + (u + 1) := by omega
        rw [hidx] at hadj
        exact hadj }
  let rTail : Fin n → ParamRay D := fun i ↦
    { toFun := fun v ↦ r (σB i) (M (σB i) + v)
      injective' := fun v₁ v₂ heq ↦ by
        have := (r (σB i)).injective' heq; omega
      adj' := fun v ↦ by
        have hadj := (r (σB i)).adj' (M (σB i) + v)
        have hidx : M (σB i) + v + 1 = M (σB i) + (v + 1) := by omega
        rw [hidx] at hadj
        exact hadj }
  have hqTail_end : ∀ i, (qTail i).toSubgraph ∈ ω.antiRays := by
    intro i
    have htail_eq : (qTail i).toSubgraph = (Q (σA i)).antiRayTail (x (σA i)) := by
      have hq_rev : (Q (σA i)).reverse = (q (σA i)).reverse.toSubgraph :=
        congrArg Subgraph.reverse (hq_eq (σA i)).symm
      change (qTail i).toSubgraph =
        ((Q (σA i)).reverse.rayTail ((q (σA i)).reverse.toFun (K (σA i)))).reverse
      rw [hq_rev, (q (σA i)).reverse.rayTail_eq]
      ext u w
      · simp only [ParamAntiRay.toSubgraph_verts, Subgraph.reverse_verts,
          ParamRay.toSubgraph_verts, Set.mem_range, qTail, paramAntiRay_reverse_apply]
        exact ⟨by rintro ⟨t, rfl⟩; exact ⟨t, by ring_nf⟩, by rintro ⟨t, rfl⟩; exact ⟨t, by ring_nf⟩⟩
      · simp only [ParamAntiRay.toSubgraph_adj, Subgraph.reverse_adj,
          ParamRay.toSubgraph_adj, qTail, paramAntiRay_reverse_apply]
        exact ⟨by rintro ⟨t, rfl, rfl⟩; exact ⟨t, by ring_nf, by ring_nf⟩,
          by rintro ⟨t, rfl, rfl⟩; exact ⟨t, by ring_nf, by ring_nf⟩⟩
    rcases hQ (σA i) with ⟨hq_anti, _, hmk_q⟩
    have hqt_anti : (qTail i).toSubgraph.IsAntiRay := (paramAntiRayEquiv D (qTail i)).2
    have h_end_q : End.mk ((Q (σA i)).antiRayTail (x (σA i)))
        (.inr ((Q (σA i)).isAntiRay_antiRayTail hq_anti (hx_mem_Q (σA i)))) = ω := by
      rw [End.antiRayTail_mk hq_anti (hx_mem_Q (σA i)), hmk_q]
    refine ⟨hqt_anti, .inr hqt_anti, ?_⟩
    simp only [htail_eq]
    exact h_end_q
  have hrTail_end : ∀ i, (rTail i).toSubgraph ∈ ω.rays := by
    intro i
    have htail_eq : (rTail i).toSubgraph = (R (σB i)).rayTail (y (σB i)) := by
      rw [← hr_eq (σB i), (r (σB i)).rayTail_eq]
      ext u w
      · simp only [ParamRay.toSubgraph_verts, Set.mem_range, rTail]
        exact ⟨by rintro ⟨t, rfl⟩; exact ⟨t, by ring_nf⟩, by rintro ⟨t, rfl⟩; exact ⟨t, by ring_nf⟩⟩
      · simp only [ParamRay.toSubgraph_adj, rTail]
        exact ⟨by rintro ⟨t, rfl, rfl⟩; exact ⟨t, by ring_nf, by ring_nf⟩,
          by rintro ⟨t, rfl, rfl⟩; exact ⟨t, by ring_nf, by ring_nf⟩⟩
    rcases hR (σB i) with ⟨hr_ray, _, hmk_r⟩
    have hrt_ray : (rTail i).toSubgraph.IsRay := (rTail i).isRay_toSubgraph
    have h_end_r : End.mk ((R (σB i)).rayTail (y (σB i)))
        (.inl ((R (σB i)).isRay_rayTail hr_ray (hy_mem_R (σB i)))) = ω := by
      rw [End.rayTail_mk hr_ray (hy_mem_R (σB i)), hmk_r]
    refine ⟨hrt_ray, .inl hrt_ray, ?_⟩
    simp only [htail_eq]
    exact h_end_r
  have hq0 : ∀ i, qTail i 0 = (p i).startVertex := fun i ↦ hσA i
  have hr0 : ∀ i, (p i).endVertex = rTail i 0 := fun i ↦ (hσB i).symm
  have hdisj_qr : ∀ i, Disjoint (range (qTail i).toFun) (range (rTail i).toFun) := by
    intro i
    rw [Set.disjoint_left]
    rintro _ ⟨u, rfl⟩ ⟨v, heq⟩
    exact Set.disjoint_left.mp (hRQ_disj (σB i) (σA i))
      (by rw [← hr_eq (σB i)]; exact ⟨M (σB i) + v, rfl⟩)
      (by rw [← hq_eq (σA i), heq]; exact ⟨K (σA i) + u, rfl⟩)
  have hp_len : ∀ i, 1 ≤ (p i).len := by
    intro i
    by_contra h0
    have hlen0 : (p i).len = 0 := by omega
    have hstart_end : (p i).startVertex = (p i).endVertex := by
      rw [paramDipath_startVertex_eq, paramDipath_endVertex_eq]
      dsimp [Fin.last]
      congr 1; exact Fin.ext (by omega)
    have heq_xy : y (σB i) = x (σA i) := by
      calc
        y (σB i) = (p i).endVertex := hσB i
        _ = (p i).startVertex := hstart_end.symm
        _ = x (σA i) := (hσA i).symm
    exact Set.disjoint_left.mp (hRQ_disj (σB i) (σA i))
      (hy_mem_R (σB i)) (heq_xy ▸ hx_mem_Q (σA i))
  have hp_int_tails : ∀ i (m : Fin ((p i).len + 1)), m ≠ 0 → m ≠ Fin.last (p i).len →
      (p i).toFun m ∉ range (qTail i).toFun ∧ (p i).toFun m ∉ range (rTail i).toFun := by
    intro i m hm0 hml
    refine ⟨?_, ?_⟩
    · rintro ⟨u, heq⟩
      cases u with
      | zero =>
        have h0_eq : (p i).toFun m = (p i).toFun 0 := heq.symm.trans (hq0 i)
        exact hm0 ((p i).injective' h0_eq)
      | succ u =>
        exact hq_tail_not_VH (σA i) (u + 1) (by omega) (heq ▸ hp_VH i m)
    · rintro ⟨v, heq⟩
      cases v with
      | zero =>
        have hl_eq : (p i).toFun m = (p i).toFun (Fin.last (p i).len) :=
          heq.symm.trans (hr0 i).symm
        exact hml ((p i).injective' hl_eq)
      | succ v =>
        exact hr_tail_not_VH (σB i) (v + 1) (by omega) (heq ▸ hp_VH i m)
  let L : Fin n → ParamDoubleRay D := fun i ↦
    glueAntiRayDipathRay (qTail i) 0 (p i) (rTail i) 0
      (hq0 i) (hr0 i) (hdisj_qr i) (hp_len i) (hp_int_tails i)
  refine ⟨L, fun i ↦ ⟨?_, ?_⟩, fun i j hne ↦ ?_⟩
  · exact glueAntiRayDipathRay_forward_end (qTail i) 0 (p i) (rTail i) 0
      (hq0 i) (hr0 i) (hdisj_qr i) (hp_len i) (hp_int_tails i) (hrTail_end i)
  · exact glueAntiRayDipathRay_backward_end (qTail i) 0 (p i) (rTail i) 0
      (hq0 i) (hr0 i) (hdisj_qr i) (hp_len i) (hp_int_tails i) (hqTail_end i)
  · dsimp only
    rw [Subgraph.vertexDisjoint_def, Set.disjoint_left]
    intro v hvi hvj
    have hsub_i := glueAntiRayDipathRay_verts_subset (qTail i) 0 (p i) (rTail i) 0
      (hq0 i) (hr0 i) (hdisj_qr i) (hp_len i) (hp_int_tails i) hvi
    have hsub_j := glueAntiRayDipathRay_verts_subset (qTail j) 0 (p j) (rTail j) 0
      (hq0 j) (hr0 j) (hdisj_qr j) (hp_len j) (hp_int_tails j) hvj
    have hq_sub : ∀ k, range (qTail k).toFun ⊆ (Q (σA k)).verts := by
      rintro k _ ⟨u, rfl⟩; rw [← hq_eq (σA k)]; exact ⟨K (σA k) + u, rfl⟩
    have hr_sub : ∀ k, range (rTail k).toFun ⊆ (R (σB k)).verts := by
      rintro k _ ⟨u, rfl⟩; rw [← hr_eq (σB k)]; exact ⟨M (σB k) + u, rfl⟩
    have hp_sub : ∀ k, range (p k).toFun ⊆ VH := by
      rintro k _ ⟨m, rfl⟩; exact hp_VH k m
    rcases hsub_i with (hqi | hpi) | hri
    · rcases hsub_j with (hqj | hpj) | hrj
      · exact Set.disjoint_left.mp (hQ_disj (fun h ↦ hne (hσA_inj h))) (hq_sub i hqi) (hq_sub j hqj)
      · rcases hqi with ⟨u, rfl⟩
        cases u with
        | zero =>
          rcases hpj with ⟨m, heq⟩
          by_cases hm0 : m = 0
          · subst hm0
            exact Set.disjoint_left.mp (hp_disj hne) ⟨0, (hq0 i).symm⟩ ⟨0, heq⟩
          · by_cases hml : m = Fin.last (p j).len
            · subst hml
              exact Set.disjoint_left.mp (hRQ_disj (σB j) (σA i))
                ((heq.symm.trans (hσB j).symm) ▸ hy_mem_R (σB j)) (hq_sub i ⟨0, rfl⟩)
            · exact (hpH_int j m hm0 hml).1 ⟨σA i, heq.symm⟩
        | succ u =>
          exact hq_tail_not_VH (σA i) (u + 1) (by omega) (hp_sub j hpj)
      · exact Set.disjoint_left.mp (hRQ_disj (σB j) (σA i)) (hr_sub j hrj) (hq_sub i hqi)
    · rcases hsub_j with (hqj | hpj) | hrj
      · rcases hqj with ⟨u, rfl⟩
        cases u with
        | zero =>
          rcases hpi with ⟨m, heq⟩
          by_cases hm0 : m = 0
          · subst hm0
            exact Set.disjoint_left.mp (hp_disj hne) ⟨0, heq⟩ ⟨0, (hq0 j).symm⟩
          · by_cases hml : m = Fin.last (p i).len
            · subst hml
              exact Set.disjoint_left.mp (hRQ_disj (σB i) (σA j))
                ((heq.symm.trans (hσB i).symm) ▸ hy_mem_R (σB i)) (hq_sub j ⟨0, rfl⟩)
            · exact (hpH_int i m hm0 hml).1 ⟨σA j, heq.symm⟩
        | succ u =>
          exact hq_tail_not_VH (σA j) (u + 1) (by omega) (hp_sub i hpi)
      · exact Set.disjoint_left.mp (hp_disj hne) hpi hpj
      · rcases hrj with ⟨u, rfl⟩
        cases u with
        | zero =>
          rcases hpi with ⟨m, heq⟩
          by_cases hm0 : m = 0
          · subst hm0
            exact Set.disjoint_left.mp (hRQ_disj (σB j) (σA i))
              (hr_sub j ⟨0, rfl⟩) ((heq.symm.trans (hσA i).symm) ▸ hx_mem_Q (σA i))
          · by_cases hml : m = Fin.last (p i).len
            · subst hml
              exact Set.disjoint_left.mp (hp_disj hne) ⟨Fin.last (p i).len, heq⟩
                ⟨Fin.last (p j).len, hr0 j⟩
            · exact (hpH_int i m hm0 hml).2 ⟨σB j, heq.symm⟩
        | succ u =>
          exact hr_tail_not_VH (σB j) (u + 1) (by omega) (hp_sub i hpi)
    · rcases hsub_j with (hqj | hpj) | hrj
      · exact Set.disjoint_left.mp (hRQ_disj (σB i) (σA j)) (hr_sub i hri) (hq_sub j hqj)
      · rcases hri with ⟨u, rfl⟩
        cases u with
        | zero =>
          rcases hpj with ⟨m, heq⟩
          by_cases hm0 : m = 0
          · subst hm0
            exact Set.disjoint_left.mp (hRQ_disj (σB i) (σA j))
              (hr_sub i ⟨0, rfl⟩) ((heq.symm.trans (hσA j).symm) ▸ hx_mem_Q (σA j))
          · by_cases hml : m = Fin.last (p j).len
            · subst hml
              exact Set.disjoint_left.mp (hp_disj hne) ⟨Fin.last (p i).len, hr0 i⟩
                ⟨Fin.last (p j).len, heq⟩
            · exact (hpH_int j m hm0 hml).2 ⟨σB i, heq.symm⟩
        | succ u =>
          exact hr_tail_not_VH (σB i) (u + 1) (by omega) (hp_sub j hpj)
      · exact Set.disjoint_left.mp (hR_disj (fun h ↦ hne (hσB_inj h))) (hr_sub i hri) (hr_sub j hrj)

/-- **Conditional consequence (`\label{prop:rays+anti=double}` + `\label{prob:GKR1.3}`)**:
Assuming `DoubleRayUbiquityProblem` (Gut–Krill–Reich Problem 1.3), if `D` has an end `ω`
admitting `n` pairwise vertex-disjoint rays and anti-rays in `ω` for every `n : ℕ`, then `D`
contains infinitely many pairwise vertex-disjoint double rays. -/
theorem exists_infinite_disjoint_doubleRays_of_doubleRayUbiquity.{v₁}
    (hGKR : DoubleRayUbiquityProblem.{v₁}) {V : Type v₁} (D : Digraph V) (ω : End D)
    (hall : ∀ n : ℕ, ∃ (R Q : Fin n → Subgraph D),
      (∀ i, R i ∈ ω.rays) ∧
      (∀ i, Q i ∈ ω.antiRays) ∧
      (Pairwise fun i j ↦ (R i).VertexDisjoint (R j)) ∧
      (Pairwise fun i j ↦ (Q i).VertexDisjoint (Q j)) ∧
      (∀ i j, (R i).VertexDisjoint (Q j))) :
    ∃ L : ℕ → ParamDoubleRay D,
      Pairwise fun i j ↦ (L i).toSubgraph.VertexDisjoint (L j).toSubgraph := by
  have hfin : ∀ n : ℕ, ∃ f : Fin n → doubleRayDigraph.Copy D,
      Pairwise fun i j ↦ Disjoint (range (f i)) (range (f j)) := by
    intro n
    obtain ⟨R, Q, hR, hQ, hRd, hQd, hRQd⟩ := hall n
    obtain ⟨L, _, hLd⟩ := prop_rays_anti_eq_double D ω n R Q hR hQ hRd hQd hRQd
    refine ⟨fun i ↦ ⟨⟨fun z ↦ L i z, fun {u v} h ↦ ?_⟩, (L i).injective'⟩,
      fun i j hne ↦ hLd hne⟩
    subst h
    exact (L i).adj' u
  obtain ⟨f, hf_disj⟩ := hGKR D hfin
  refine ⟨fun k ↦ ⟨f k, (f k).injective, fun z ↦ (f k).map_adj rfl⟩,
    fun i j hne ↦ hf_disj hne⟩

end DoubleRayGlueing

end Papers.arxiv_2412_01514
