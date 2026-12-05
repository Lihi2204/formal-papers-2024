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
# Example 5.2: Combined In-Degree Without Dominating Vertices (`\label{ex:combDegree}`)

Formalization of Example 5.2 (`\label{ex:combDegree}`, `\label{fig:example_end-deg}`) of Matthias
Hamann and Karl Heuer, *"An end degree for digraphs"* (`arXiv:2412.01514v2`).

## Main declarations

- `Papers.«arxiv-2412.01514».exampleCombDegreeDigraph`,
  `Papers.«arxiv-2412.01514».exampleCombDegreeRay`,
  `Papers.«arxiv-2412.01514».exampleCombDegreeDownRay`,
  `Papers.«arxiv-2412.01514».exampleCombDegreeEnd`:
  The 3-ray ladder digraph and its end `ω` containing `R`.
- `Papers.«arxiv-2412.01514».ex_combDegree`:
  Proof that `ω.inDegree = 1`, `dominatingVertices ω = ∅`, `combinedInDegree ω = 2`, and
  `exhaustingLimitInf ω = 2`.

## Source correspondence

- `End-degree_arx_v2.tex`, Section 5 (`\label{ex:combDegree}`,
  lines 688–758): `exampleCombDegreeDigraph`, `exampleCombDegreeEnd`, `ex_combDegree`.

-/

@[expose] public section

namespace Papers.arxiv_2412_01514

open Digraph Finset Function Relation Set

section ExampleCombDegree

/-- The 3-ray ladder digraph from Example `\label{ex:combDegree}` (`\label{fig:example_end-deg}`).
Row `0` (`R^←`) is oriented backward `(0, n + 1) → (0, n)`, rows `1` (`R`) and `2` (`R^-`) are
oriented forward `(i, n) → (i, n + 1)`, rungs `(2, n) → (1, n)` connect row `2` to row `1`,
alternating rungs `(0, 2k) → (1, 2k)` and `(1, 2k + 1) → (0, 2k + 1)` connect rows `0` and `1`,
and a wrap-around arc `(0, 0) → (2, 0)` connects the bottom-left to the top-left vertex. -/
def exampleCombDegreeDigraph : Digraph (Fin 3 × ℕ) where
  Adj u v :=
    (u.1 = 0 ∧ v.1 = 0 ∧ u.2 = v.2 + 1) ∨
    (u.1 = 1 ∧ v.1 = 1 ∧ v.2 = u.2 + 1) ∨
    (u.1 = 2 ∧ v.1 = 2 ∧ v.2 = u.2 + 1) ∨
    (u.1 = 2 ∧ v.1 = 1 ∧ v.2 = u.2) ∨
    (u.1 = 0 ∧ v.1 = 1 ∧ v.2 = u.2 ∧ Even u.2) ∨
    (u.1 = 1 ∧ v.1 = 0 ∧ v.2 = u.2 ∧ Odd u.2) ∨
    (u = (0, 0) ∧ v = (2, 0))

/-- The forward ray `R` on row `1` of `exampleCombDegreeDigraph`. -/
def exampleCombDegreeRay : ParamRay exampleCombDegreeDigraph where
  toFun n := (1, n)
  injective' _ _ h := (Prod.mk.inj h).2
  adj' _ := Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)

/-- The forward ray `R^-` on row `2` of `exampleCombDegreeDigraph`. -/
def exampleCombDegreeDownRay : ParamRay exampleCombDegreeDigraph where
  toFun n := (2, n)
  injective' _ _ h := (Prod.mk.inj h).2
  adj' _ := Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))

/-- The end `ω` of `exampleCombDegreeDigraph` containing the forward ray `R`. -/
def exampleCombDegreeEnd : exampleCombDegreeDigraph.End :=
  End.mk exampleCombDegreeRay.toSubgraph (.inl exampleCombDegreeRay.isRay_toSubgraph)

private lemma example_adj_cases {u v : Fin 3 × ℕ} (h : exampleCombDegreeDigraph.Adj u v) :
    (u.1 = 0 ∧ v.1 = 0 ∧ u.2 = v.2 + 1) ∨
    (u.1 = 1 ∧ v.1 = 1 ∧ v.2 = u.2 + 1) ∨
    (u.1 = 2 ∧ v.1 = 2 ∧ v.2 = u.2 + 1) ∨
    (u.1 = 2 ∧ v.1 = 1 ∧ v.2 = u.2) ∨
    (u.1 = 0 ∧ v.1 = 1 ∧ v.2 = u.2 ∧ Even u.2) ∨
    (u.1 = 1 ∧ v.1 = 0 ∧ v.2 = u.2 ∧ Odd u.2) ∨
    (u = (0, 0) ∧ v = (2, 0)) := h

private lemma example_row2_escape_or_stay {u v : Fin 3 × ℕ}
    (h : exampleCombDegreeDigraph.Adj u v) (hu : u.1 = 2) :
    (v.1 = 2 ∧ v.2 = u.2 + 1) ∨ v = (1, u.2) := by
  rcases example_adj_cases h with
    ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, hv1, hv2⟩ | ⟨_, hv1, hv2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h00, _⟩
  · rw [hu] at h1; cases h1
  · rw [hu] at h1; cases h1
  · exact Or.inl ⟨hv1, hv2⟩
  · exact Or.inr (Prod.ext hv1 hv2)
  · rw [hu] at h1; cases h1
  · rw [hu] at h1; cases h1
  · rw [h00] at hu; cases hu

private lemma example_ne_row2_step {u v : Fin 3 × ℕ}
    (h : exampleCombDegreeDigraph.Adj u v) (hu : u.1 ≠ 2) (hne00 : u ≠ (0, 0)) :
    v.1 ≠ 2 ∧ (v.2 ≤ u.2 ∨ (u.1 = 1 ∧ v.1 = 1 ∧ v.2 = u.2 + 1)) := by
  rcases example_adj_cases h with
    ⟨_, hv1, hv2⟩ | ⟨hu1, hv1, hv2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ |
    ⟨_, hv1, hv2, _⟩ | ⟨_, hv1, hv2, _⟩ | ⟨rfl, _⟩
  · exact ⟨by rw [hv1]; decide, Or.inl (by omega)⟩
  · exact ⟨by rw [hv1]; decide, Or.inr ⟨hu1, hv1, hv2⟩⟩
  · exact (hu h1).elim
  · exact (hu h1).elim
  · exact ⟨by rw [hv1]; decide, Or.inl (by omega)⟩
  · exact ⟨by rw [hv1]; decide, Or.inl (by omega)⟩
  · exact (hne00 rfl).elim

private lemma example_walk_ne_row2_avoiding_00 {a b : Fin 3 × ℕ}
    (hrt : ReflTransGen (Subgraph.deleteVertices exampleCombDegreeDigraph {(0, 0)}).Adj a b)
    (ha : a.1 ≠ 2) : b.1 ≠ 2 := by
  induction hrt with
  | refl => exact ha
  | tail _ hstep ih => exact (example_ne_row2_step hstep.2.2 ih hstep.1).1

private lemma example_exists_snd_step (p : ParamRay exampleCombDegreeDigraph)
    (t₀ m : ℕ) (hstart : (p t₀).2 ≤ m) :
    ∃ s ≥ t₀, (p s).2 ≤ m ∧ m + 1 ≤ (p (s + 1)).2 := by
  classical
  have hex_gt : ∃ t ≥ t₀, m + 1 ≤ (p t).2 := by
    by_contra hno; push Not at hno
    let box : Finset (Fin 3 × ℕ) := (Finset.univ : Finset (Fin 3)) ×ˢ Finset.range (m + 1)
    have hsub : (Finset.range (box.card + 1)).image (fun k ↦ p (t₀ + k)) ⊆ box := by
      intro z hz
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hz
      exact Finset.mem_product.mpr
        ⟨Finset.mem_univ _, Finset.mem_range.mpr (hno (t₀ + k) (by omega))⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (fun a b hab ↦ by have := p.injective' hab; omega),
      Finset.card_range] at hcard
    omega
  let sSet : Finset ℕ :=
    (Finset.range (Classical.choose hex_gt + 1)).filter fun t ↦ t₀ ≤ t ∧ m + 1 ≤ (p t).2
  have hs_ne : sSet.Nonempty := by
    obtain ⟨ht1, hm1⟩ := Classical.choose_spec hex_gt
    exact ⟨Classical.choose hex_gt, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_self _), ht1, hm1⟩⟩
  let t := sSet.min' hs_ne
  have ht_prop : t ∈ Finset.range (Classical.choose hex_gt + 1) ∧ t₀ ≤ t ∧ m + 1 ≤ (p t).2 :=
    Finset.mem_filter.mp (Finset.min'_mem sSet hs_ne)
  have ht₀_le : t₀ ≤ t := ht_prop.2.1
  obtain ⟨s, hs_eq⟩ : ∃ s, t = s + 1 := by
    cases ht_eq : sSet.min' hs_ne with
    | zero =>
      have hm1 : m + 1 ≤ (p (sSet.min' hs_ne)).2 := ht_prop.2.2
      change t₀ ≤ sSet.min' hs_ne at ht₀_le
      rw [ht_eq] at hm1 ht₀_le
      have ht₀0 : t₀ = 0 := by omega
      subst ht₀0; omega
    | succ s => exact ⟨s, ht_eq⟩
  have hs_ge : t₀ ≤ s := by
    by_contra hlt
    have hm1 := ht_prop.2.2
    have hteq : t = t₀ := by omega
    rw [hteq] at hm1; omega
  have hs_le : (p s).2 ≤ m := by
    by_contra hgt_m
    have hle := Finset.min'_le sSet s (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
      have := Finset.mem_range.mp ht_prop.1; omega), hs_ge, by omega⟩)
    change sSet.min' hs_ne ≤ s at hle
    omega
  have hm1_succ : m + 1 ≤ (p (s + 1)).2 := by
    have hm1 := ht_prop.2.2; rwa [hs_eq] at hm1
  exact ⟨s, hs_ge, hs_le, hm1_succ⟩

private lemma example_end_mk_eq_of_rayTail_eq (p q : ParamRay exampleCombDegreeDigraph) (a b : ℕ)
    (htail : p.toSubgraph.rayTail (p a) = q.toSubgraph.rayTail (q b)) :
    End.mk p.toSubgraph (.inl p.isRay_toSubgraph) =
      End.mk q.toSubgraph (.inl q.isRay_toSubgraph) := by
  have h1 := End.rayTail_mk p.isRay_toSubgraph (⟨a, rfl⟩ : p a ∈ p.toSubgraph.verts)
  have h2 := End.rayTail_mk q.isRay_toSubgraph (⟨b, rfl⟩ : q b ∈ q.toSubgraph.verts)
  rw [← h1, ← h2]
  have hsub : (⟨p.toSubgraph.rayTail (p a),
      .inl (p.toSubgraph.isRay_rayTail p.isRay_toSubgraph ⟨a, rfl⟩)⟩ :
      {H : Subgraph exampleCombDegreeDigraph // H.IsRay ∨ H.IsAntiRay}) =
    ⟨q.toSubgraph.rayTail (q b),
      .inl (q.toSubgraph.isRay_rayTail q.isRay_toSubgraph ⟨b, rfl⟩)⟩ :=
    Subtype.ext htail
  exact congrArg (Quotient.mk (raySetoid exampleCombDegreeDigraph)) hsub

private lemma example_downRay_lt_end :
    End.mk exampleCombDegreeDownRay.toSubgraph
      (.inl exampleCombDegreeDownRay.isRay_toSubgraph) < exampleCombDegreeEnd := by
  rw [lt_iff_le_and_ne]
  refine ⟨?_, ?_⟩
  · rw [exampleCombDegreeEnd, End.mk_le_mk_iff]
    let rung : ℕ → ParamDipath exampleCombDegreeDigraph := fun n ↦
      { len := 1, toFun := ![exampleCombDegreeDownRay n, exampleCombDegreeRay n],
        injective' := fun a b hab ↦ by
          fin_cases a <;> fin_cases b <;>
            simp_all [exampleCombDegreeDownRay, exampleCombDegreeRay],
        adj' := fun i ↦ by
          fin_cases i; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) }
    refine ⟨fun n ↦ (rung n).toSubgraph, ⟨fun n ↦ ?_, fun i j hij ↦ ?_⟩⟩
    · refine ⟨rung n, rfl, ⟨n, rfl⟩, ⟨n, rfl⟩, fun i hi0 hil ↦ ?_⟩
      fin_cases i
      · exact (hi0 rfl).elim
      · exact (hil rfl).elim
    · dsimp
      rw [Subgraph.vertexDisjoint_def, Set.disjoint_left]
      rintro z ⟨a, ha⟩ ⟨b, hb⟩
      fin_cases a <;> fin_cases b <;>
        dsimp [exampleCombDegreeDownRay, exampleCombDegreeRay] at ha hb <;>
        rw [← ha] at hb <;> cases hb <;> exact (hij rfl).elim
  · intro heq
    have hdom : RayDominates exampleCombDegreeDigraph
        exampleCombDegreeRay.toSubgraph exampleCombDegreeDownRay.toSubgraph :=
      (End.mk_le_mk_iff (.inl exampleCombDegreeRay.isRay_toSubgraph)
        (.inl exampleCombDegreeDownRay.isRay_toSubgraph)).mp (le_of_eq heq.symm)
    rw [rayDominates_iff_not_finite_separator] at hdom
    apply hdom {(0, 0)} (Set.finite_singleton _)
    rw [separatesVertices_iff_not_reachableAvoiding]
    rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ hreach
    have hdel := reachableAvoiding_to_reflTransGen_deleteVertices hreach
    exact example_walk_ne_row2_avoiding_00 hdel (by decide : (1 : Fin 3) ≠ 2) rfl

private lemma example_ray_mem_end_contains_tail {P : Subgraph exampleCombDegreeDigraph}
    (hP : P ∈ exampleCombDegreeEnd.rays) :
    ∃ N : ℕ, ∀ m ≥ N, (1, m) ∈ P.verts := by
  classical
  let p := (paramRayEquiv exampleCombDegreeDigraph).symm ⟨P, hP.1⟩
  have hp_eq : p.toSubgraph = P :=
    congrArg Subtype.val ((paramRayEquiv exampleCombDegreeDigraph).apply_symm_apply ⟨P, hP.1⟩)
  have hnot_stay2 : ∀ K : ℕ, ∃ t ≥ K, (p t).1 ≠ 2 := by
    intro K; by_contra hall; push Not at hall
    have hstep2 : ∀ s : ℕ, p (K + s) = (2, (p K).2 + s) := by
      intro s; induction s with
      | zero => exact Prod.ext (hall K le_rfl) rfl
      | succ d ih =>
        rcases example_row2_escape_or_stay (p.adj' (K + d)) (hall (K + d) (by omega)) with
          ⟨h1, h2⟩ | h1
        · rw [ih] at h2; exact Prod.ext h1 (by omega)
        · have hne := hall (K + d + 1) (by omega)
          rw [h1] at hne; exact absurd hne (by decide : (1 : Fin 3) ≠ 2)
    have htail_eq : p.toSubgraph.rayTail (p K) =
        exampleCombDegreeDownRay.toSubgraph.rayTail (exampleCombDegreeDownRay (p K).2) := by
      rw [ParamRay.rayTail_eq, ParamRay.rayTail_eq]; congr 1
      refine ParamRay.ext (funext fun s ↦ ?_)
      change p (s + K) = exampleCombDegreeDownRay (s + (p K).2)
      rw [Nat.add_comm s K, hstep2 s]; dsimp [exampleCombDegreeDownRay]; congr 1; ring
    have hend_eq := example_end_mk_eq_of_rayTail_eq p exampleCombDegreeDownRay K (p K).2 htail_eq
    rcases hP with ⟨_, hp_or, hP_end⟩
    have hsub : (⟨p.toSubgraph, .inl p.isRay_toSubgraph⟩ :
        {H : Subgraph exampleCombDegreeDigraph // H.IsRay ∨ H.IsAntiRay}) = ⟨P, hp_or⟩ :=
      Subtype.ext hp_eq
    have hp_end_eq : End.mk p.toSubgraph (.inl p.isRay_toSubgraph) = End.mk P hp_or :=
      congrArg (Quotient.mk (raySetoid exampleCombDegreeDigraph)) hsub
    exact ne_of_lt example_downRay_lt_end (hend_eq.symm.trans (hp_end_eq.trans hP_end))
  obtain ⟨t₀, ht₀⟩ : ∃ t₀ : ℕ, ∀ t ≥ t₀, p t ≠ (0, 0) := by
    by_cases hex : ∃ t, p t = (0, 0)
    · rcases hex with ⟨t, ht⟩
      exact ⟨t + 1, fun s hs h00 ↦ by have := p.injective' (h00.trans ht.symm); omega⟩
    · push Not at hex; exact ⟨0, fun s _ ↦ hex s⟩
  obtain ⟨t₁, ht₁_ge, ht₁_ne2⟩ := hnot_stay2 t₀
  have hne2 : ∀ t ≥ t₁, (p t).1 ≠ 2 := by
    intro t ht; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
    induction d with
    | zero => exact ht₁_ne2
    | succ s ih =>
      exact (example_ne_row2_step (p.adj' (t₁ + s)) (ih (by omega)) (ht₀ (t₁ + s) (by omega))).1
  refine ⟨(p t₁).2, fun m hm ↦ ?_⟩
  obtain ⟨s, hs_ge, hs_le, hs_gt⟩ := example_exists_snd_step p t₁ m hm
  rcases (example_ne_row2_step (p.adj' s) (hne2 s hs_ge) (ht₀ s (by omega))).2 with
    hle_step | ⟨hs1, _, hs_succ⟩
  · omega
  · rw [← hp_eq]; exact ⟨s, Prod.ext hs1 (by omega)⟩

private def exampleDownPathRay (k : ℕ) : ParamRay exampleCombDegreeDigraph where
  toFun n :=
    if n = 0 then (1, 2 * k + 1)
    else if n ≤ 2 * k + 2 then (0, 2 * k + 2 - n)
    else (2, n - (2 * k + 3))
  injective' := by
    intro a b hab; dsimp at hab
    by_cases ha0 : a = 0 <;> by_cases hb0 : b = 0 <;> simp only [ha0, hb0, ↓reduceIte] at hab
    · exact ha0.trans hb0.symm
    · split_ifs at hab <;> cases hab
    · split_ifs at hab <;> cases hab
    · by_cases ha1 : a ≤ 2 * k + 2 <;> by_cases hb1 : b ≤ 2 * k + 2 <;>
        simp only [ha1, hb1, ↓reduceIte] at hab
      · have h2 := (Prod.mk.inj hab).2; omega
      · cases hab
      · cases hab
      · have h2 := (Prod.mk.inj hab).2; omega
  adj' := by
    intro n; dsimp
    by_cases h1 : n = 0
    · subst h1
      simp only [↓reduceIte, zero_add, show 1 ≤ 2 * k + 2 by omega, Nat.add_one_sub_one]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, ⟨k, by omega⟩⟩)))))
    · simp only [h1, ↓reduceIte]
      by_cases h2 : n ≤ 2 * k + 2
      · simp only [h2, ↓reduceIte]
        by_cases h3 : n + 1 ≤ 2 * k + 2
        · simp only [h3, ↓reduceIte]; exact Or.inl ⟨rfl, rfl, by omega⟩
        · have hn : n = 2 * k + 2 := by omega
          subst hn; simp only [show ¬(2 * k + 2 + 1 ≤ 2 * k + 2) by omega, ↓reduceIte]
          have h00 : ((0, 2 * k + 2 - (2 * k + 2)) : Fin 3 × ℕ) = (0, 0) := by congr 1; omega
          have h20 : ((2, 2 * k + 2 + 1 - (2 * k + 3)) : Fin 3 × ℕ) = (2, 0) := by congr 1; omega
          rw [h00, h20]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))))
      · have h3 : ¬(n + 1 ≤ 2 * k + 2) := by omega
        simp only [h2, h3, ↓reduceIte]; exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by omega⟩))

private def exampleBridgeRay (a b : ℕ) (hb : 2 * a + 2 ≤ b) :
    ParamRay exampleCombDegreeDigraph where
  toFun n :=
    if n ≤ 2 * a + 3 + b then exampleDownPathRay a n
    else (1, b + (n - (2 * a + 4 + b)))
  injective' := by
    intro x y hxy; dsimp at hxy
    by_cases hx : x ≤ 2 * a + 3 + b <;> by_cases hy : y ≤ 2 * a + 3 + b <;>
      simp only [hx, hy, ↓reduceIte] at hxy
    · exact (exampleDownPathRay a).injective' hxy
    · dsimp [exampleDownPathRay] at hxy; split_ifs at hxy with hx0 hx1
      · have h2 := (Prod.mk.inj hxy).2; omega
      · cases hxy
      · cases hxy
    · dsimp [exampleDownPathRay] at hxy; split_ifs at hxy with hy0 hy1
      · have h2 := (Prod.mk.inj hxy).2; omega
      · cases hxy
      · cases hxy
    · have h2 := (Prod.mk.inj hxy).2; omega
  adj' := by
    intro n
    by_cases h1 : n ≤ 2 * a + 3 + b
    · simp only [h1, ↓reduceIte]
      by_cases h2 : n + 1 ≤ 2 * a + 3 + b
      · simp only [h2, ↓reduceIte]; exact (exampleDownPathRay a).adj' n
      · have hn : n = 2 * a + 3 + b := by omega
        subst hn; simp only [show ¬(2 * a + 3 + b + 1 ≤ 2 * a + 3 + b) by omega, ↓reduceIte]
        have hleft : exampleDownPathRay a (2 * a + 3 + b) = (2, b) := by
          dsimp [exampleDownPathRay]; split_ifs <;> first | omega | (congr 1; omega)
        have hright : ((1, b + (2 * a + 3 + b + 1 - (2 * a + 4 + b))) : Fin 3 × ℕ) = (1, b) := by
          congr 1; omega
        rw [hleft, hright]; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
    · have h2 : ¬(n + 1 ≤ 2 * a + 3 + b) := by omega
      simp only [h1, h2, ↓reduceIte]; exact Or.inr (Or.inl ⟨rfl, rfl, by omega⟩)

private lemma exampleBridgeRay_mem_end (a b : ℕ) (hb : 2 * a + 2 ≤ b) :
    (exampleBridgeRay a b hb).toSubgraph ∈ exampleCombDegreeEnd.rays := by
  let q := exampleBridgeRay a b hb
  refine ⟨q.isRay_toSubgraph, .inl q.isRay_toSubgraph, ?_⟩
  refine example_end_mk_eq_of_rayTail_eq q exampleCombDegreeRay (2 * a + 4 + b) b ?_
  rw [ParamRay.rayTail_eq, ParamRay.rayTail_eq]; congr 1
  refine ParamRay.ext (funext fun d ↦ ?_)
  change q (d + (2 * a + 4 + b)) = exampleCombDegreeRay (d + b)
  dsimp [q, exampleBridgeRay, exampleCombDegreeRay]
  rw [ite_eq_right_iff.mpr (fun h ↦ by omega)]
  congr 1; omega

private lemma exampleBridgeRay_row1_mem (a b : ℕ) (hb : 2 * a + 2 ≤ b) (m : ℕ) :
    (1, m) ∈ (exampleBridgeRay a b hb).toSubgraph.verts ↔ m = 2 * a + 1 ∨ b ≤ m := by
  refine ⟨?_, ?_⟩
  · rintro ⟨n, hn⟩
    dsimp [exampleBridgeRay] at hn; split_ifs at hn with h
    · dsimp [exampleDownPathRay] at hn; split_ifs at hn with h0 h1
      · exact Or.inl (Prod.mk.inj hn).2.symm
      · cases hn
      · cases hn
    · right; have h2 := (Prod.mk.inj hn).2; omega
  · rintro (rfl | hbm)
    · refine ⟨0, ?_⟩; dsimp [exampleBridgeRay, exampleDownPathRay]
    · refine ⟨2 * a + 4 + b + (m - b), ?_⟩
      dsimp [exampleBridgeRay]; rw [ite_eq_right_iff.mpr (fun h ↦ by omega)]; congr 1; omega

private def exampleEvenBridgeRay (c b : ℕ) (hb : 2 * c + 2 ≤ b) :
    ParamRay exampleCombDegreeDigraph where
  toFun n :=
    if n = 0 then (1, 2 * c)
    else exampleBridgeRay c b hb (n - 1)
  injective' := by
    intro x y hxy; dsimp at hxy
    by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp only [hx, hy, ↓reduceIte] at hxy
    · exact hx.trans hy.symm
    · have hmem : (1, 2 * c) ∈ (exampleBridgeRay c b hb).toSubgraph.verts := ⟨y - 1, hxy.symm⟩
      rw [exampleBridgeRay_row1_mem] at hmem; omega
    · have hmem : (1, 2 * c) ∈ (exampleBridgeRay c b hb).toSubgraph.verts := ⟨x - 1, hxy⟩
      rw [exampleBridgeRay_row1_mem] at hmem; omega
    · have := (exampleBridgeRay c b hb).injective' hxy; omega
  adj' := by
    intro n
    by_cases h1 : n = 0
    · subst h1; dsimp
      have h0 : exampleBridgeRay c b hb 0 = (1, 2 * c + 1) := by
        dsimp [exampleBridgeRay, exampleDownPathRay]
      rw [h0]; exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
    · dsimp; simp only [h1, ↓reduceIte]
      have hstep := (exampleBridgeRay c b hb).adj' (n - 1)
      rwa [show n - 1 + 1 = n by omega] at hstep

private lemma exampleEvenBridgeRay_mem_end (c b : ℕ) (hb : 2 * c + 2 ≤ b) :
    (exampleEvenBridgeRay c b hb).toSubgraph ∈ exampleCombDegreeEnd.rays := by
  let q := exampleEvenBridgeRay c b hb
  refine ⟨q.isRay_toSubgraph, .inl q.isRay_toSubgraph, ?_⟩
  refine example_end_mk_eq_of_rayTail_eq q exampleCombDegreeRay (2 * c + 5 + b) b ?_
  rw [ParamRay.rayTail_eq, ParamRay.rayTail_eq]; congr 1
  refine ParamRay.ext (funext fun d ↦ ?_)
  change q (d + (2 * c + 5 + b)) = exampleCombDegreeRay (d + b)
  dsimp [q, exampleEvenBridgeRay, exampleBridgeRay, exampleCombDegreeRay]
  rw [ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_right_iff.mpr (fun h ↦ by omega)]
  congr 1; omega

private lemma exampleEvenBridgeRay_row1_mem (c b : ℕ) (hb : 2 * c + 2 ≤ b) (m : ℕ) :
    (1, m) ∈ (exampleEvenBridgeRay c b hb).toSubgraph.verts ↔
      m = 2 * c ∨ m = 2 * c + 1 ∨ b ≤ m := by
  refine ⟨?_, ?_⟩
  · rintro ⟨n, hn⟩
    dsimp [exampleEvenBridgeRay] at hn; split_ifs at hn with h0
    · exact Or.inl (Prod.mk.inj hn).2.symm
    · right
      have hmem : (1, m) ∈ (exampleBridgeRay c b hb).toSubgraph.verts := ⟨n - 1, hn⟩
      exact (exampleBridgeRay_row1_mem c b hb m).mp hmem
  · rintro (rfl | hm)
    · refine ⟨0, ?_⟩; dsimp [exampleEvenBridgeRay]
    · obtain ⟨k, hk⟩ := (exampleBridgeRay_row1_mem c b hb m).mpr hm
      refine ⟨k + 1, ?_⟩; dsimp [exampleEvenBridgeRay]; simp [hk]

/-- **Example 5.2 (`\label{ex:combDegree}`, `\label{fig:example_end-deg}`)**: In the 3-ray ladder
digraph `exampleCombDegreeDigraph`, the end `ω = exampleCombDegreeEnd` containing `R` satisfies:
1. `ω.inDegree = 1`,
2. `dominatingVertices ω = ∅`,
3. `combinedInDegree ω = 2`, and
4. `exhaustingLimitInf ω = 2`. -/
theorem ex_combDegree :
    exampleCombDegreeEnd.inDegree = 1 ∧
    dominatingVertices exampleCombDegreeEnd = ∅ ∧
    combinedInDegree exampleCombDegreeEnd = 2 ∧
    exhaustingLimitInf exampleCombDegreeEnd = 2 := by
  classical
  have hdeg1 : exampleCombDegreeEnd.inDegree = 1 := by
    refine le_antisymm ?_ ?_
    · refine iSup₂_le fun ℱ hℱ ↦ iSup_le fun hdisj ↦ ?_
      have hsub : ℱ.Subsingleton := by
        intro P₁ hP₁ P₂ hP₂
        by_contra hne
        obtain ⟨N₁, hN₁⟩ := example_ray_mem_end_contains_tail (hℱ hP₁)
        obtain ⟨N₂, hN₂⟩ := example_ray_mem_end_contains_tail (hℱ hP₂)
        exact Set.disjoint_left.mp (hdisj hP₁ hP₂ hne)
          (hN₁ (max N₁ N₂) (le_max_left _ _)) (hN₂ (max N₁ N₂) (le_max_right _ _))
      by_contra hgt; push Not at hgt
      obtain ⟨x, y, hx, hy, hne⟩ := Set.one_lt_encard_iff.mp hgt
      exact hne (hsub hx hy)
    · have hsub : ({exampleCombDegreeRay.toSubgraph} : Set _) ⊆ exampleCombDegreeEnd.rays := by
        rintro _ rfl; exact ⟨exampleCombDegreeRay.isRay_toSubgraph,
          .inl exampleCombDegreeRay.isRay_toSubgraph, rfl⟩
      refine le_iSup₂_of_le {exampleCombDegreeRay.toSubgraph} hsub ?_
      refine le_iSup_of_le (Set.pairwise_singleton _ _) ?_
      simp
  have hdom_empty : dominatingVertices exampleCombDegreeEnd = ∅ := by
    ext v
    simp only [dominatingVertices_def, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
    intro _ hall
    rcases v with ⟨rv, mv⟩
    have h1_mem : exampleCombDegreeRay (mv + 1) ∈ exampleCombDegreeRay.toSubgraph.verts :=
      ⟨mv + 1, rfl⟩
    let R' := exampleCombDegreeRay.toSubgraph.rayTail (exampleCombDegreeRay (mv + 1))
    have hR'_mem : R' ∈ exampleCombDegreeEnd.rays :=
      ⟨exampleCombDegreeRay.toSubgraph.isRay_rayTail
        exampleCombDegreeRay.isRay_toSubgraph h1_mem,
        .inl (exampleCombDegreeRay.toSubgraph.isRay_rayTail
          exampleCombDegreeRay.isRay_toSubgraph h1_mem),
        End.rayTail_mk exampleCombDegreeRay.isRay_toSubgraph h1_mem⟩
    obtain ⟨hfan, _⟩ := hall R' hR'_mem
    let F_block : Set (Fin 3 × ℕ) := ({(0, 0), (1, mv + 1), (2, mv + 1)} : Set _) \ {(rv, mv)}
    have hF_fin : F_block.Finite :=
      ((Set.finite_singleton _).insert _ |>.insert _).sdiff
    have hv_not_F : (rv, mv) ∉ F_block := fun h ↦ h.2 (mem_singleton _)
    obtain ⟨y, hyR', hreach⟩ := (exists_infiniteFan_iff _ (rv, mv) R'.verts).mp
      hfan F_block hF_fin hv_not_F
    let Trap : Set (Fin 3 × ℕ) :=
      {z | z = (rv, mv) ∨ (z.2 ≤ mv ∧ (z.1 = 0 ∨ z.1 = 1) ∧ z ≠ (0, 0)) ∨
        ((rv, mv) = (0, 0) ∧ z = (2, 0))}
    have htrap_step : ∀ {a b : Fin 3 × ℕ},
        exampleCombDegreeDigraph.Adj a b → b ∉ F_block → a ∈ Trap → b ∈ Trap := by
      intro a b hadj hbF haT
      rcases haT with rfl | ⟨ha2, ha1, ha00⟩ | ⟨hv00, rfl⟩
      · rcases example_adj_cases hadj with
          ⟨_, hb1, hb2⟩ | ⟨_, hb1, hb2⟩ | ⟨_, hb1, hb2⟩ | ⟨_, hb1, hb2⟩ |
          ⟨_, hb1, hb2, _⟩ | ⟨_, hb1, hb2, hodd⟩ | ⟨h00, rfl⟩
        · by_cases hb00 : b = (0, 0)
          · subst hb00; exfalso; apply hbF
            refine ⟨.inl rfl, fun heq ↦ ?_⟩; rw [heq] at hb2; omega
          · exact .inr (.inl ⟨by omega, .inl hb1, hb00⟩)
        · exfalso; apply hbF
          have hbeq : b = (1, mv + 1) := Prod.ext hb1 (by dsimp at hb2; omega)
          exact ⟨.inr (.inl hbeq), fun heq ↦ by rw [heq] at hb2; dsimp at hb2; omega⟩
        · exfalso; apply hbF
          have hbeq : b = (2, mv + 1) := Prod.ext hb1 (by dsimp at hb2; omega)
          exact ⟨.inr (.inr hbeq), fun heq ↦ by rw [heq] at hb2; dsimp at hb2; omega⟩
        · have hb00 : b ≠ (0, 0) := fun h ↦ by rw [h] at hb1; cases hb1
          exact .inr (.inl ⟨by omega, .inr hb1, hb00⟩)
        · have hb00 : b ≠ (0, 0) := fun h ↦ by rw [h] at hb1; cases hb1
          exact .inr (.inl ⟨by omega, .inr hb1, hb00⟩)
        · have hmv_pos : 0 < mv := Nat.pos_of_ne_zero fun h ↦ by
            dsimp at hodd; rw [h] at hodd; exact Nat.not_odd_zero hodd
          have hb00 : b ≠ (0, 0) := fun h ↦ by rw [h] at hb2; dsimp at hb2; omega
          exact .inr (.inl ⟨by dsimp at hb2; omega, .inl hb1, hb00⟩)
        · exact .inr (.inr ⟨h00, rfl⟩)
      · rcases example_adj_cases hadj with
          ⟨_, hb1, hb2⟩ | ⟨_, hb1, hb2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ |
          ⟨_, hb1, hb2, _⟩ | ⟨_, hb1, hb2, _⟩ | ⟨h00, _⟩
        · by_cases hb00 : b = (0, 0)
          · by_cases hv00 : (rv, mv) = (0, 0)
            · exact .inl (hb00.trans hv00.symm)
            · exact (hbF ⟨.inl hb00, fun h ↦ hv00 (h.symm.trans hb00)⟩).elim
          · exact .inr (.inl ⟨by omega, .inl hb1, hb00⟩)
        · by_cases hbmv : b.2 = mv + 1
          · have hb_eq : b = (1, mv + 1) := Prod.ext hb1 hbmv
            by_cases hveq : (rv, mv) = (1, mv + 1)
            · exact .inl (hb_eq.trans hveq.symm)
            · exact (hbF ⟨.inr (.inl hb_eq), fun h ↦ hveq (h.symm.trans hb_eq)⟩).elim
          · have hb00 : b ≠ (0, 0) := fun h ↦ by rw [h] at hb1; cases hb1
            exact .inr (.inl ⟨by omega, .inr hb1, hb00⟩)
        · rcases ha1 with h | h <;> (rw [h] at h1; cases h1)
        · rcases ha1 with h | h <;> (rw [h] at h1; cases h1)
        · have hb00 : b ≠ (0, 0) := fun h ↦ by rw [h] at hb1; cases hb1
          exact .inr (.inl ⟨by omega, .inr hb1, hb00⟩)
        · by_cases hb00 : b = (0, 0)
          · by_cases hv00 : (rv, mv) = (0, 0)
            · exact .inl (hb00.trans hv00.symm)
            · exact (hbF ⟨.inl hb00, fun h ↦ hv00 (h.symm.trans hb00)⟩).elim
          · exact .inr (.inl ⟨by omega, .inl hb1, hb00⟩)
        · exact (ha00 h00).elim
      · rcases example_adj_cases hadj with
          ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, hb1, hb2⟩ | ⟨_, hb1, hb2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h00, _⟩
        all_goals try cases h1
        · have hb_eq : b = (2, mv + 1) := Prod.ext hb1 (by
            have hmv0 : mv = 0 := (Prod.mk.inj hv00).2; dsimp at hb2; omega)
          exact (hbF ⟨.inr (.inr hb_eq), fun h ↦ by rw [h, hv00] at hb_eq; cases hb_eq⟩).elim
        · exact .inr (.inl ⟨by dsimp at hb2; omega, .inr hb1, fun h ↦ by rw [h] at hb1; cases hb1⟩)
        · cases h00
    have hy_r' : y ∈ (exampleCombDegreeRay.toSubgraph.rayTail
        (exampleCombDegreeRay (mv + 1))).verts := hyR'.1
    have hy_ne_rv : y ≠ (rv, mv) := hyR'.2
    have hy_trap : y ∈ Trap := by
      have hdel : ReflTransGen (Subgraph.deleteVertices exampleCombDegreeDigraph F_block).Adj
          (rv, mv) y := reachableAvoiding_to_reflTransGen_deleteVertices hreach
      clear hreach hyR' hy_r' hy_ne_rv
      generalize hst : (rv, mv) = st at hdel
      induction hdel with
      | refl => subst hst; exact .inl rfl
      | tail _ hstep ih => exact htrap_step hstep.2.2 hstep.2.1 ih
    rw [ParamRay.rayTail_eq] at hy_r'
    rcases hy_r' with ⟨d, hd⟩
    rcases hy_trap with heq | ⟨hy2, _, _⟩ | ⟨_, heq⟩
    · exact hy_ne_rv heq
    · rw [← hd] at hy2; dsimp [exampleCombDegreeRay] at hy2; omega
    · rw [← hd] at heq; dsimp [exampleCombDegreeRay] at heq; cases heq
  have hcomb2 : combinedInDegree exampleCombDegreeEnd = 2 := by
    rw [combinedInDegree_def, hdeg1]
    have hinf1 : (⨅ (S : Set (Fin 3 × ℕ))
        (_ : SeparatesEnds exampleCombDegreeDigraph
              (strictlyDominatedRayEnds exampleCombDegreeEnd) {exampleCombDegreeEnd} S ∧
            SeparatesSetFromEnds exampleCombDegreeDigraph
              (dominatingVertices exampleCombDegreeEnd) {exampleCombDegreeEnd} S),
        S.encard) = 1 := by
      refine le_antisymm ?_ ?_
      · have hsep1 : SeparatesEnds exampleCombDegreeDigraph
            (strictlyDominatedRayEnds exampleCombDegreeEnd) {exampleCombDegreeEnd} {(0, 0)} := by
          intro _ hmem R hR
          rw [mem_singleton_iff] at hmem; subst hmem
          let r := (paramRayEquiv exampleCombDegreeDigraph).symm ⟨R, hR.1⟩
          have hr_eq : r.toSubgraph = R :=
            congrArg Subtype.val
              ((paramRayEquiv exampleCombDegreeDigraph).apply_symm_apply ⟨R, hR.1⟩)
          obtain ⟨k0, _, hk0_disj⟩ :=
            exists_paramRay_tail_disjoint_finite r (Set.finite_singleton (0, 0)) 0
          obtain ⟨N, hN⟩ := example_ray_mem_end_contains_tail hR
          let M := max N ((Finset.range k0).sup (fun s ↦ (r s).2) + 1)
          have hmemR : (1, M) ∈ r.toSubgraph.verts := by rw [hr_eq]; exact hN M (le_max_left _ _)
          rcases hmemR with ⟨k1, hk1⟩
          have hk1_ge : k0 ≤ k1 := by
            by_contra hlt
            have hle_sup : (r k1).2 ≤ (Finset.range k0).sup (fun s ↦ (r s).2) :=
              Finset.le_sup (f := fun s ↦ (r s).2) (Finset.mem_range.mpr (not_le.mp hlt))
            rw [hk1] at hle_sup; dsimp [M] at hle_sup; omega
          have hk1_ne2 : (r k1).1 ≠ 2 := by rw [hk1]; exact (by decide : (1 : Fin 3) ≠ 2)
          refine ⟨r k1, by rw [← hr_eq]; exact ⟨k1, rfl⟩, fun η hη P hP hstart ↦ ?_⟩
          by_contra hempty
          rw [Set.not_nonempty_iff_eq_empty, ← Set.disjoint_iff_inter_eq_empty] at hempty
          obtain ⟨v₀, hv₀P, hv₀in, hv₀tail⟩ := hstart
          have hv₀_r : v₀ ∈ (r.toSubgraph.rayTail (r k1)).verts := by rwa [hr_eq]
          rw [ParamRay.rayTail_eq] at hv₀_r
          rcases hv₀_r with ⟨d, rfl⟩
          have hv₀_ne2 : (r (d + k1)).1 ≠ 2 := by
            have hwalk_all : ∀ s : ℕ, ReflTransGen
                (Subgraph.deleteVertices exampleCombDegreeDigraph {(0, 0)}).Adj
                (r k1) (r (s + k1)) := by
              intro s; induction s with
              | zero => simpa using ReflTransGen.refl
              | succ m ih =>
                refine ih.tail ⟨fun h00 ↦ Set.disjoint_left.mp hk0_disj
                  (by rw [ParamRay.rayTail_eq]; exact ⟨m + (k1 - k0),
                    congrArg r.toFun (by omega)⟩) h00,
                  fun h00 ↦ Set.disjoint_left.mp hk0_disj
                  (by rw [ParamRay.rayTail_eq]; exact ⟨m + 1 + (k1 - k0),
                    congrArg r.toFun (by omega)⟩) h00,
                  by simpa [Nat.succ_add] using r.adj' (m + k1)⟩
            exact example_walk_ne_row2_avoiding_00 (hwalk_all d) hk1_ne2
          let p := (paramRayEquiv exampleCombDegreeDigraph).symm ⟨P, hP.1⟩
          have hp_eq : p.toSubgraph = P :=
            congrArg Subtype.val
              ((paramRayEquiv exampleCombDegreeDigraph).apply_symm_apply ⟨P, hP.1⟩)
          have hp0_eq : r (d + k1) = p 0 :=
            (isRay_startVertex_iff p (r (d + k1))).mp (hp_eq ▸ ⟨hv₀P, hv₀in⟩)
          have hp_ne2 : ∀ t : ℕ, (p t).1 ≠ 2 := by
            intro t; induction t with
            | zero => rw [← hp0_eq]; exact hv₀_ne2
            | succ s ih =>
              exact (example_ne_row2_step (p.adj' s) ih (fun h00 ↦
                Set.disjoint_left.mp hempty (hp_eq ▸ ⟨s, rfl⟩) h00)).1
          have hP_end : End.mk P (.inl hP.1) = exampleCombDegreeEnd := by
            have hcontains : ∀ m ≥ (p 0).2, (1, m) ∈ P.verts := by
              intro m hm
              obtain ⟨s, _, hs_le, hs_gt⟩ := example_exists_snd_step p 0 m hm
              rcases (example_ne_row2_step (p.adj' s) (hp_ne2 s) (fun h00 ↦
                Set.disjoint_left.mp hempty (hp_eq ▸ ⟨s, rfl⟩) h00)).2 with
                hle_step | ⟨hs1, _, hs_succ⟩
              · omega
              · rw [← hp_eq]; exact ⟨s, Prod.ext hs1 (by omega)⟩
            apply Quotient.sound
            have hinf : (P.verts ∩ exampleCombDegreeRay.toSubgraph.verts).Infinite := by
              refine Set.infinite_of_injective_forall_mem
                (f := fun k : ℕ ↦ ((1, (p 0).2 + k) : Fin 3 × ℕ))
                (fun a b h ↦ by have := (Prod.mk.inj h).2; omega) fun k ↦ ?_
              exact ⟨hcontains ((p 0).2 + k) (by omega), ⟨(p 0).2 + k, rfl⟩⟩
            exact ⟨RayDominates.of_infinite_inter hinf,
              RayDominates.of_infinite_inter (by rwa [Set.inter_comm])⟩
          rcases hP with ⟨_, _, hP_η⟩
          exact ne_of_lt hη.1 (hP_η.symm.trans hP_end)
        have hsep2 : SeparatesSetFromEnds exampleCombDegreeDigraph
            (dominatingVertices exampleCombDegreeEnd) {exampleCombDegreeEnd} {(0, 0)} := by
          rw [hdom_empty]
          intro _ _ R hR
          have hR_ne : R.verts.Nonempty := hR.1.1.1
          obtain ⟨v, hv⟩ := hR_ne
          refine ⟨v, hv, fun P hP ↦ ?_⟩
          rcases hP with ⟨p, _, _, hp_end, _⟩
          exact (Set.notMem_empty _ hp_end).elim
        have hle : (⨅ (S : Set (Fin 3 × ℕ))
            (_ : SeparatesEnds exampleCombDegreeDigraph
                  (strictlyDominatedRayEnds exampleCombDegreeEnd) {exampleCombDegreeEnd} S ∧
                SeparatesSetFromEnds exampleCombDegreeDigraph
                  (dominatingVertices exampleCombDegreeEnd) {exampleCombDegreeEnd} S),
            S.encard) ≤ ({(0, 0)} : Set (Fin 3 × ℕ)).encard :=
          iInf₂_le ({(0, 0)} : Set (Fin 3 × ℕ)) ⟨hsep1, hsep2⟩
        simpa using hle
      · refine le_iInf₂ fun S ⟨hsep1, _⟩ ↦ ?_
        have hdown_mem : End.mk exampleCombDegreeDownRay.toSubgraph
            (.inl exampleCombDegreeDownRay.isRay_toSubgraph) ∈
            strictlyDominatedRayEnds exampleCombDegreeEnd := by
          refine ⟨example_downRay_lt_end, ?_⟩
          have hsub : ({exampleCombDegreeDownRay.toSubgraph} : Set _) ⊆
              (End.mk exampleCombDegreeDownRay.toSubgraph
                (.inl exampleCombDegreeDownRay.isRay_toSubgraph)).rays := by
            rintro _ rfl; exact ⟨exampleCombDegreeDownRay.isRay_toSubgraph,
              .inl exampleCombDegreeDownRay.isRay_toSubgraph, rfl⟩
          refine le_iSup₂_of_le {exampleCombDegreeDownRay.toSubgraph} hsub ?_
          refine le_iSup_of_le (Set.pairwise_singleton _ _) ?_
          simp
        obtain ⟨x, hxR, hx_sep⟩ := hsep1 exampleCombDegreeEnd rfl
          exampleCombDegreeRay.toSubgraph ⟨exampleCombDegreeRay.isRay_toSubgraph,
            .inl exampleCombDegreeRay.isRay_toSubgraph, rfl⟩
        rcases hxR with ⟨N, rfl⟩
        let P := (exampleDownPathRay N).toSubgraph
        have hP_mem : P ∈ (End.mk exampleCombDegreeDownRay.toSubgraph
            (.inl exampleCombDegreeDownRay.isRay_toSubgraph)).rays := by
          refine ⟨(exampleDownPathRay N).isRay_toSubgraph,
            .inl (exampleDownPathRay N).isRay_toSubgraph, ?_⟩
          refine example_end_mk_eq_of_rayTail_eq
            (exampleDownPathRay N) exampleCombDegreeDownRay (2 * N + 3) 0 ?_
          rw [ParamRay.rayTail_eq, ParamRay.rayTail_eq]; congr 1
          refine ParamRay.ext (funext fun d ↦ ?_)
          change exampleDownPathRay N (d + (2 * N + 3)) = exampleCombDegreeDownRay (d + 0)
          dsimp [exampleDownPathRay, exampleCombDegreeDownRay]
          split_ifs <;> congr 1 <;> omega
        have hstart : ∃ v₀ ∈ P.verts, P.inNeighborSet v₀ = ∅ ∧
            v₀ ∈ (exampleCombDegreeRay.toSubgraph.rayTail (exampleCombDegreeRay N)).verts := by
          have hv0_mem : ((1, 2 * N + 1) : Fin 3 × ℕ) ∈ P.verts := ⟨0, rfl⟩
          refine ⟨(1, 2 * N + 1), hv0_mem,
            ((isRay_startVertex_iff (exampleDownPathRay N) (1, 2 * N + 1)).mpr rfl).2, ?_⟩
          rw [ParamRay.rayTail_eq]; exact ⟨N + 1, by dsimp [exampleCombDegreeRay]; ring_nf⟩
        obtain ⟨s, _, hsS⟩ := hx_sep _ hdown_mem P hP_mem hstart
        exact Order.one_le_iff_pos.mpr (Set.encard_pos.mpr ⟨s, hsS⟩)
    rw [hinf1]; norm_num
  have hlim2 : exhaustingLimitInf exampleCombDegreeEnd = 2 := by
    refine le_antisymm ?_ ?_
    · let U : ℕ → Finset (Fin 3 × ℕ) := fun i ↦ {(1, i), (2, i)}
      have hU_card : ∀ i : ℕ, (U i).card = 2 := fun i ↦
        Finset.card_pair (by intro h; cases h)
      have hU_exh : IsExhaustingSequence exampleCombDegreeEnd U := by
        refine ⟨fun P hP ↦ ?_, fun P hP i ⟨v, hvP, hvU⟩ ↦ ?_⟩
        · obtain ⟨N, hN⟩ := example_ray_mem_end_contains_tail hP
          exact ⟨N, (1, N), hN N le_rfl, Finset.mem_coe.mpr (by simp [U])⟩
        · let p := (paramRayEquiv exampleCombDegreeDigraph).symm ⟨P, hP.1⟩
          have hp_eq : p.toSubgraph = P :=
            congrArg Subtype.val
              ((paramRayEquiv exampleCombDegreeDigraph).apply_symm_apply ⟨P, hP.1⟩)
          have hv_p : v ∈ p.toSubgraph.verts := by rw [hp_eq]; exact hvP
          rcases hv_p with ⟨t₀, rfl⟩
          have hvt₀_snd : (p t₀).2 = i := by
            have hvU' : p t₀ = (1, i) ∨ p t₀ = (2, i) := by
              simpa [U] using Finset.mem_coe.mp hvU
            rcases hvU' with h | h <;> rw [h]
          obtain ⟨s, _, hs_le, hs_gt⟩ := example_exists_snd_step p t₀ i (by omega)
          refine ⟨p (s + 1), by rw [← hp_eq]; exact ⟨s + 1, rfl⟩, Finset.mem_coe.mpr ?_⟩
          rcases example_adj_cases (p.adj' s) with
            ⟨_, _, h2⟩ | ⟨_, hp1, h2⟩ | ⟨_, hp1, h2⟩ | ⟨_, _, h2⟩ |
            ⟨_, _, h2, _⟩ | ⟨_, _, h2, _⟩ | ⟨_, h2⟩
          all_goals try (exfalso; first | (rw [h2] at hs_le; omega) | (rw [h2] at hs_gt; omega))
          · have hp_eq1 : p (s + 1) = (1, i + 1) := Prod.ext hp1 (by omega)
            simp [U, hp_eq1]
          · have hp_eq2 : p (s + 1) = (2, i + 1) := Prod.ext hp1 (by omega)
            simp [U, hp_eq2]
      have hle : exhaustingLimitInf exampleCombDegreeEnd ≤
          Filter.liminf (fun i ↦ ((U i).card : ℕ∞)) Filter.atTop :=
        iInf₂_le U hU_exh
      have hlim_eq : Filter.liminf (fun i ↦ ((U i).card : ℕ∞)) Filter.atTop = 2 := by
        simp_rw [hU_card]; exact Filter.liminf_const 2
      rwa [hlim_eq] at hle
    · refine le_iInf₂ fun U hU ↦ ?_
      refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
      by_contra hnot
      rw [Filter.not_eventually] at hnot
      obtain ⟨i₀, hi₀⟩ := hU.1 exampleCombDegreeRay.toSubgraph
        ⟨exampleCombDegreeRay.isRay_toSubgraph,
          .inl exampleCombDegreeRay.isRay_toSubgraph, rfl⟩
      have hex_le1 : ∀ N : ℕ, ∃ j ≥ N, ∃ m : ℕ, (U j : Set (Fin 3 × ℕ)) = {(1, m)} := by
        intro N
        obtain ⟨j, hj_ge, hj_lt⟩ := Filter.frequently_atTop.mp hnot (max N i₀)
        have hlt2 : (U j).card < 2 := by
          have : ¬((2 : ℕ∞) ≤ ((U j).card : ℕ∞)) := hj_lt
          exact Nat.lt_of_not_ge fun h2 ↦ this (Nat.cast_le.mpr h2)
        obtain ⟨v, hvR, hvU⟩ := hU.mem_of_le
          ⟨exampleCombDegreeRay.isRay_toSubgraph,
            .inl exampleCombDegreeRay.isRay_toSubgraph, rfl⟩
          hi₀ (le_trans (le_max_right _ _) hj_ge)
        rcases hvR with ⟨m, rfl⟩
        have hcard1 : (U j).card = 1 := le_antisymm (Nat.lt_succ_iff.mp hlt2)
          (Finset.card_pos.mpr ⟨(1, m), Finset.mem_coe.mp hvU⟩)
        obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard1
        have hw_eq : w = (1, m) :=
          (Finset.mem_singleton.mp (by rw [← hw]; exact Finset.mem_coe.mp hvU)).symm
        refine ⟨j, le_trans (le_max_left _ _) hj_ge, m, ?_⟩
        rw [hw, hw_eq, Finset.coe_singleton]
      obtain ⟨j₁, _, m₁, hU₁⟩ := hex_le1 i₀
      obtain ⟨j₂, hj₂_ge, m₂, hU₂⟩ := hex_le1 (j₁ + 1)
      have hj₁_lt_j₂ : j₁ < j₂ := by omega
      have hcontra_ne : ∀ {a b c mb : ℕ}, a ≤ b →
          (U a : Set (Fin 3 × ℕ)) = {(1, 2 * c + 1)} → (U b : Set (Fin 3 × ℕ)) = {(1, mb)} →
          mb ≠ 2 * c + 1 → False := by
        intro a b c mb hab hUa hUb hne_mb
        by_cases hlt_m : mb < 2 * c + 1
        · let q := exampleBridgeRay c (2 * c + 2) (by omega)
          have hqa : (q.toSubgraph.verts ∩ (U a : Set (Fin 3 × ℕ))).Nonempty := by
            refine ⟨(1, 2 * c + 1), (exampleBridgeRay_row1_mem _ _ _ _).mpr (.inl rfl), ?_⟩
            rw [hUa]; exact mem_singleton _
          obtain ⟨z, hzQ, hzUb⟩ := hU.mem_of_le (exampleBridgeRay_mem_end _ _ _) hqa hab
          rw [hUb, mem_singleton_iff] at hzUb; subst hzUb
          rcases (exampleBridgeRay_row1_mem c (2 * c + 2) _ mb).mp hzQ with h1 | h2 <;> omega
        · let q := exampleBridgeRay c (mb + 1) (by omega)
          have hqa : (q.toSubgraph.verts ∩ (U a : Set (Fin 3 × ℕ))).Nonempty := by
            refine ⟨(1, 2 * c + 1), (exampleBridgeRay_row1_mem _ _ _ _).mpr (.inl rfl), ?_⟩
            rw [hUa]; exact mem_singleton _
          obtain ⟨z, hzQ, hzUb⟩ := hU.mem_of_le (exampleBridgeRay_mem_end _ _ _) hqa hab
          rw [hUb, mem_singleton_iff] at hzUb; subst hzUb
          rcases (exampleBridgeRay_row1_mem c (mb + 1) _ mb).mp hzQ with h1 | h2 <;> omega
      have hcontra_pair : ∀ {a b ma mb : ℕ}, a ≤ b →
          (U a : Set (Fin 3 × ℕ)) = {(1, ma)} → (U b : Set (Fin 3 × ℕ)) = {(1, mb)} →
          Odd ma → False := by
        intro a b ma mb hab hUa hUb hodd
        rcases hodd with ⟨c, rfl⟩
        by_cases hmb : mb = 2 * c + 1
        · let q := exampleBridgeRay (2 * c + 2) (4 * c + 6) (by omega)
          obtain ⟨k, hk⟩ := hU.1 q.toSubgraph (exampleBridgeRay_mem_end _ _ _)
          obtain ⟨j₃, hj₃_ge, m₃, hU₃⟩ := hex_le1 (max b k)
          obtain ⟨z, hzQ, hzU₃⟩ := hU.mem_of_le
            (exampleBridgeRay_mem_end _ _ _) hk (le_trans (le_max_right _ _) hj₃_ge)
          rw [hU₃, mem_singleton_iff] at hzU₃; subst hzU₃
          have hm₃_ne : m₃ ≠ 2 * c + 1 := by
            rcases (exampleBridgeRay_row1_mem (2 * c + 2) (4 * c + 6) _ m₃).mp hzQ with h1 | h2
            · rw [show 2 * (2 * c + 2) + 1 = 4 * c + 5 by ring] at h1; omega
            · omega
          have hUb' : (U b : Set (Fin 3 × ℕ)) = {(1, 2 * c + 1)} := hmb ▸ hUb
          exact hcontra_ne (le_trans (le_max_left b k) hj₃_ge) hUb' hU₃ hm₃_ne
        · exact hcontra_ne hab hUa hUb hmb
      rcases Nat.even_or_odd m₁ with ⟨c, hc⟩ | hodd₁
      · have hc' : m₁ = 2 * c := by omega
        subst hc'
        by_cases hm₂_eq : m₂ = 2 * c + 1
        · obtain ⟨j₃, hj₃_ge, m₃, hU₃⟩ := hex_le1 (j₂ + 1)
          exact hcontra_pair (by omega) hU₂ hU₃ ⟨c, by omega⟩
        · by_cases hle_m : m₂ ≤ 2 * c
          · let q_skip := exampleBridgeRay (c + 1) (2 * c + 4) (by omega)
            obtain ⟨k, hk⟩ := hU.1 q_skip.toSubgraph (exampleBridgeRay_mem_end _ _ _)
            obtain ⟨j₃, hj₃_ge, m₃, hU₃⟩ := hex_le1 (max j₂ k)
            obtain ⟨z, hzQ, hzU₃⟩ := hU.mem_of_le
              (exampleBridgeRay_mem_end _ _ _) hk (le_trans (le_max_right _ _) hj₃_ge)
            rw [hU₃, mem_singleton_iff] at hzU₃; subst hzU₃
            have hm₃_ge : 2 * c + 3 ≤ m₃ := by
              rcases (exampleBridgeRay_row1_mem (c + 1) (2 * c + 4) _ m₃).mp hzQ with
                h1 | h2 <;> omega
            rcases Nat.even_or_odd m₂ with ⟨d, hd⟩ | hodd₂
            · have hd' : m₂ = 2 * d := by omega
              let q := exampleEvenBridgeRay d (m₃ + 1) (by omega)
              have hqa : (q.toSubgraph.verts ∩ (U j₂ : Set (Fin 3 × ℕ))).Nonempty := by
                refine ⟨(1, m₂), ?_, ?_⟩
                · rw [hd']
                  exact (exampleEvenBridgeRay_row1_mem d (m₃ + 1) _ (2 * d)).mpr (.inl rfl)
                · rw [hU₂]; exact mem_singleton _
              obtain ⟨z', hzQ', hzU₃'⟩ := hU.mem_of_le
                (exampleEvenBridgeRay_mem_end _ _ _) hqa (le_trans (le_max_left _ _) hj₃_ge)
              rw [hU₃, mem_singleton_iff] at hzU₃'; subst hzU₃'
              rcases (exampleEvenBridgeRay_row1_mem d (m₃ + 1) _ m₃).mp hzQ' with
                h1 | h2 | h3 <;> omega
            · exact hcontra_pair (le_trans (le_max_left _ _) hj₃_ge) hU₂ hU₃ hodd₂
          · let q := exampleEvenBridgeRay c (m₂ + 1) (by omega)
            have hqa : (q.toSubgraph.verts ∩ (U j₁ : Set (Fin 3 × ℕ))).Nonempty := by
              refine ⟨(1, 2 * c), (exampleEvenBridgeRay_row1_mem _ _ _ _).mpr (.inl rfl), ?_⟩
              rw [hU₁]; exact mem_singleton _
            obtain ⟨z, hzQ, hzUb⟩ := hU.mem_of_le
              (exampleEvenBridgeRay_mem_end _ _ _) hqa (le_of_lt hj₁_lt_j₂)
            rw [hU₂, mem_singleton_iff] at hzUb; subst hzUb
            rcases (exampleEvenBridgeRay_row1_mem c (m₂ + 1) _ m₂).mp hzQ with
              h1 | h2 | h3 <;> omega
      · exact hcontra_pair (le_of_lt hj₁_lt_j₂) hU₁ hU₂ hodd₁
  exact ⟨hdeg1, hdom_empty, hcomb2, hlim2⟩

end ExampleCombDegree

end Papers.arxiv_2412_01514
