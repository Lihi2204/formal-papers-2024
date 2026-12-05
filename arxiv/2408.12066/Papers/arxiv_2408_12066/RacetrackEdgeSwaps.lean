module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sri Tata, "Rank-$N$ Dimer Models on
   Surfaces", arXiv:2408.12066 (v1), https://arxiv.org/abs/2408.12066. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_12066.RacetrackLoops

/-!
# Two-Edge Blowup Swaps and Edge White-Endpoint Crossing Resolution

Extracts the two-edge replacement combinatorics, inversion-count invariance lemmas, single-swap
`CrossingResolutionStep` criterion, and adjacent edge white-endpoint swap of Section IV
(`\label{sec:proof_main_thm}`, Lemma `\ref{lem:resolving_intersection}`) in Sri Tata,
*Rank-$N$ Dimer Models on Surfaces* (`arXiv:2408.12066v1`):

1. **Two-edge replacement (`replaceTwoEdges`)**: replaces two matched blowup edges `x₁, x₂`
   with `y₁, y₂` swapping their white endpoints, proving `replaceTwoEdges_blackEdge_eq`,
   `replaceTwoEdges_whiteEdge_eq`, `replaceTwoEdges_toEquiv`, and
   `blowupLoopPerm_replaceTwoEdges`.
2. **Multiweb and inversion invariance**: characterizes `edgePairs` via `blackEdge`/`whiteEdge`
   and proves invariance of `toMultiweb`, `edgeInversions`, `blackVertexInversions`, and
   `whiteVertexInversions` under base-edge-preserving or adjacent-sheet swaps.
3. **Single-swap crossing resolution (`loopPointWeight`, `crossingResolutionStep_of_blowup_swap`)**:
   proves that right-multiplying `blowupLoopPerm` by a transposition while preserving
   `loopPointWeight` (up to that swap) induces a single `CrossingResolutionStep`.
4. **Edge white-endpoint swap (`swapEdgeWhiteEndpoints`)**: resolves one adjacent inversion above
   an edge `e`, preserving `toMultiweb`, reducing `totalInversions` by `1`, and inducing one
   `CrossingResolutionStep`.
-/

public section

namespace Papers.arxiv_2408_12066

open Equiv TauCeti
open scoped BigOperators

universe u

section Helpers

/-- Decreasing `f` by `1` at a single index `a` while leaving all other values unchanged reduces
`∑ x, f x` by `1`. -/
theorem sum_pred_of_erase {α : Type*} [Fintype α]
    (f' f : α → ℕ) (a : α) (ha : f' a + 1 = f a) (hne : ∀ x ≠ a, f' x = f x) :
    (∑ x, f' x) + 1 = ∑ x, f x := by
  classical
  have hs : (∑ x ∈ Finset.univ.erase a, f' x) = ∑ x ∈ Finset.univ.erase a, f x :=
    Finset.sum_congr rfl fun x hx ↦ hne x (Finset.mem_erase.mp hx).1
  rw [← Finset.add_sum_erase Finset.univ f' (Finset.mem_univ a),
    ← Finset.add_sum_erase Finset.univ f (Finset.mem_univ a), hs, ← ha]
  omega

end Helpers

/-! ### 1. Two-Edge Replacement in a Blowup Matching -/

section TwoEdgeReplacement

private lemma replaceTwoEdges_existsUnique {Γ : BipartiteRibbonGraph.{u}} {N : ℕ} {κ : Type*}
    (M : BlowupMatching Γ N) (proj : BlowupEdge Γ N → κ)
    (huniq : ∀ k : κ, ∃! z ∈ M.edges, proj z = k)
    {x₁ x₂ y₁ y₂ : BlowupEdge Γ N} (hx₁ : x₁ ∈ M.edges) (hx₂ : x₂ ∈ M.edges) (hx₁₂ : x₁ ≠ x₂)
    (hp₁ : proj y₁ = proj x₁) (hp₂ : proj y₂ = proj x₂) (k : κ) :
    ∃! z ∈ insert y₁ (insert y₂ ((M.edges.erase x₁).erase x₂)), proj z = k := by
  obtain ⟨x₀, ⟨hx₀m, hx₀k⟩, hx₀u⟩ := huniq k
  have hne : proj x₁ ≠ proj x₂ := fun h ↦ hx₁₂ (by
    obtain ⟨_, _, u⟩ := huniq (proj x₁)
    exact (u x₁ ⟨hx₁, rfl⟩).trans (u x₂ ⟨hx₂, h.symm⟩).symm)
  by_cases hx₀₁ : x₀ = x₁
  · refine ⟨y₁, ⟨Finset.mem_insert_self _ _, hp₁.trans (hx₀₁ ▸ hx₀k)⟩, fun z ⟨hz, hzk⟩ ↦ ?_⟩
    rcases Finset.mem_insert.mp hz with rfl | hz
    · rfl
    · rcases Finset.mem_insert.mp hz with rfl | hz
      · exact absurd ((hx₀₁ ▸ hx₀k).trans (hzk.symm.trans hp₂)) hne
      · have hm := Finset.mem_erase.mp (Finset.mem_erase.mp hz).2
        exact absurd ((hx₀u z ⟨hm.2, hzk⟩).trans hx₀₁) hm.1
  · by_cases hx₀₂ : x₀ = x₂
    · refine ⟨y₂, ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
        hp₂.trans (hx₀₂ ▸ hx₀k)⟩, fun z ⟨hz, hzk⟩ ↦ ?_⟩
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact absurd ((hp₁.symm.trans hzk).trans (hx₀₂ ▸ hx₀k).symm) hne
      · rcases Finset.mem_insert.mp hz with rfl | hz
        · rfl
        · have hm := Finset.mem_erase.mp hz
          exact absurd ((hx₀u z ⟨(Finset.mem_erase.mp hm.2).2, hzk⟩).trans hx₀₂) hm.1
    · refine ⟨x₀, ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_erase.mpr ⟨hx₀₂, Finset.mem_erase.mpr ⟨hx₀₁, hx₀m⟩⟩)), hx₀k⟩,
        fun z ⟨hz, hzk⟩ ↦ ?_⟩
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact absurd (hx₀u x₁ ⟨hx₁, hp₁.symm.trans hzk⟩) (Ne.symm hx₀₁)
      · rcases Finset.mem_insert.mp hz with rfl | hz
        · exact absurd (hx₀u x₂ ⟨hx₂, hp₂.symm.trans hzk⟩) (Ne.symm hx₀₂)
        · exact hx₀u z ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).2, hzk⟩

/-- Replaces two distinct matched blowup edges `x₁, x₂ ∈ M.edges` by `y₁, y₂` having the same
black endpoints `(Γ.blackEnd x₁.1, x₁.2.1)`, `(Γ.blackEnd x₂.1, x₂.2.1)` and swapped white
endpoints `(Γ.whiteEnd x₂.1, x₂.2.2)`, `(Γ.whiteEnd x₁.1, x₁.2.2)`. -/
noncomputable def replaceTwoEdges {Γ : BipartiteRibbonGraph.{u}} {N : ℕ}
    (M : BlowupMatching Γ N) (x₁ x₂ y₁ y₂ : BlowupEdge Γ N)
    (hx₁ : x₁ ∈ M.edges) (hx₂ : x₂ ∈ M.edges) (hx₁₂ : x₁ ≠ x₂)
    (hb₁ : (Γ.blackEnd y₁.1, y₁.2.1) = (Γ.blackEnd x₁.1, x₁.2.1))
    (hb₂ : (Γ.blackEnd y₂.1, y₂.2.1) = (Γ.blackEnd x₂.1, x₂.2.1))
    (hw₁ : (Γ.whiteEnd y₁.1, y₁.2.2) = (Γ.whiteEnd x₂.1, x₂.2.2))
    (hw₂ : (Γ.whiteEnd y₂.1, y₂.2.2) = (Γ.whiteEnd x₁.1, x₁.2.2)) :
    BlowupMatching Γ N where
  edges := insert y₁ (insert y₂ ((M.edges.erase x₁).erase x₂))
  existsUnique_black b i := by
    have huniq : ∀ k : Γ.B × Fin N, ∃! z ∈ M.edges, (Γ.blackEnd z.1, z.2.1) = k := fun k ↦ by
      obtain ⟨z, ⟨hz, h1, h2⟩, hzu⟩ := M.existsUnique_black k.1 k.2
      exact ⟨z, ⟨hz, Prod.ext h1 h2⟩, fun w ⟨hw, hw'⟩ ↦
        hzu w ⟨hw, (Prod.ext_iff.mp hw').1, (Prod.ext_iff.mp hw').2⟩⟩
    obtain ⟨z, ⟨hz, hzk⟩, hzu⟩ := replaceTwoEdges_existsUnique M (fun z ↦ (Γ.blackEnd z.1, z.2.1))
      huniq hx₁ hx₂ hx₁₂ hb₁ hb₂ (b, i)
    exact ⟨z, ⟨hz, (Prod.ext_iff.mp hzk).1, (Prod.ext_iff.mp hzk).2⟩,
      fun w ⟨hw, hwb, hwi⟩ ↦ hzu w ⟨hw, Prod.ext hwb hwi⟩⟩
  existsUnique_white w j := by
    have huniq : ∀ k : Γ.W × Fin N, ∃! z ∈ M.edges, (Γ.whiteEnd z.1, z.2.2) = k := fun k ↦ by
      obtain ⟨z, ⟨hz, h1, h2⟩, hzu⟩ := M.existsUnique_white k.1 k.2
      exact ⟨z, ⟨hz, Prod.ext h1 h2⟩, fun z' ⟨hz', h'⟩ ↦
        hzu z' ⟨hz', (Prod.ext_iff.mp h').1, (Prod.ext_iff.mp h').2⟩⟩
    have hres := replaceTwoEdges_existsUnique M (fun z ↦ (Γ.whiteEnd z.1, z.2.2))
      huniq hx₂ hx₁ hx₁₂.symm hw₁ hw₂ (w, j)
    have hset : insert y₁ (insert y₂ ((M.edges.erase x₂).erase x₁)) =
        insert y₁ (insert y₂ ((M.edges.erase x₁).erase x₂)) := by
      ext z; simp only [Finset.mem_insert, Finset.mem_erase]; tauto
    rw [hset] at hres; obtain ⟨z, ⟨hz, hzk⟩, hzu⟩ := hres
    exact ⟨z, ⟨hz, (Prod.ext_iff.mp hzk).1, (Prod.ext_iff.mp hzk).2⟩,
      fun z' ⟨hz', hzw, hzj⟩ ↦ hzu z' ⟨hz', Prod.ext hzw hzj⟩⟩

/-- Underlying edge set of `replaceTwoEdges`. -/
theorem replaceTwoEdges_edges {Γ : BipartiteRibbonGraph.{u}} {N : ℕ}
    (M : BlowupMatching Γ N) (x₁ x₂ y₁ y₂ : BlowupEdge Γ N)
    (hx₁ : x₁ ∈ M.edges) (hx₂ : x₂ ∈ M.edges) (hx₁₂ : x₁ ≠ x₂)
    (hb₁ : (Γ.blackEnd y₁.1, y₁.2.1) = (Γ.blackEnd x₁.1, x₁.2.1))
    (hb₂ : (Γ.blackEnd y₂.1, y₂.2.1) = (Γ.blackEnd x₂.1, x₂.2.1))
    (hw₁ : (Γ.whiteEnd y₁.1, y₁.2.2) = (Γ.whiteEnd x₂.1, x₂.2.2))
    (hw₂ : (Γ.whiteEnd y₂.1, y₂.2.2) = (Γ.whiteEnd x₁.1, x₁.2.2)) :
    (replaceTwoEdges M x₁ x₂ y₁ y₂ hx₁ hx₂ hx₁₂ hb₁ hb₂ hw₁ hw₂).edges =
      insert y₁ (insert y₂ ((M.edges.erase x₁).erase x₂)) := by
  rfl

/-- Membership characterization for `(replaceTwoEdges ...).edges`. -/
@[simp]
theorem mem_replaceTwoEdges {Γ : BipartiteRibbonGraph.{u}} {N : ℕ}
    {M : BlowupMatching Γ N} {x₁ x₂ y₁ y₂ : BlowupEdge Γ N}
    {hx₁ hx₂ hx₁₂ hb₁ hb₂ hw₁ hw₂} {z : BlowupEdge Γ N} :
    z ∈ (replaceTwoEdges M x₁ x₂ y₁ y₂ hx₁ hx₂ hx₁₂ hb₁ hb₂ hw₁ hw₂).edges ↔
      z = y₁ ∨ z = y₂ ∨ (z ∈ M.edges ∧ z ≠ x₁ ∧ z ≠ x₂) := by
  rw [replaceTwoEdges_edges]
  simp only [Finset.mem_insert, Finset.mem_erase, ne_eq]; tauto

/-- Edges `e'` distinct from the base projections of `x₁, x₂, y₁, y₂` have unchanged
`edgePairs` under `replaceTwoEdges`. -/
theorem edgePairs_replaceTwoEdges_of_ne {Γ : BipartiteRibbonGraph.{u}} {N : ℕ}
    (M : BlowupMatching Γ N) {x₁ x₂ y₁ y₂ : BlowupEdge Γ N}
    {hx₁ hx₂ hx₁₂ hb₁ hb₂ hw₁ hw₂} {e' : Γ.E}
    (hx : x₁.1 ≠ e' ∧ x₂.1 ≠ e' ∧ y₁.1 ≠ e' ∧ y₂.1 ≠ e') :
    (replaceTwoEdges M x₁ x₂ y₁ y₂ hx₁ hx₂ hx₁₂ hb₁ hb₂ hw₁ hw₂).edgePairs e' = M.edgePairs e' := by
  ext ⟨i, j⟩; simp only [BlowupMatching.mem_edgePairs, mem_replaceTwoEdges]
  refine ⟨fun hm ↦ ?_, fun hm ↦ Or.inr (Or.inr ⟨hm, fun h ↦ hx.1 (congrArg Prod.fst h).symm,
    fun h ↦ hx.2.1 (congrArg Prod.fst h).symm⟩)⟩
  rcases hm with h | h | ⟨hm, _⟩
  · exact absurd (congrArg Prod.fst h).symm hx.2.2.1
  · exact absurd (congrArg Prod.fst h).symm hx.2.2.2
  · exact hm

/-- Explicit `blackEdge` formula for `replaceTwoEdges`. -/
theorem replaceTwoEdges_blackEdge_eq {Γ : BipartiteRibbonGraph.{u}} {N : ℕ}
    (M : BlowupMatching Γ N) (x₁ x₂ y₁ y₂ : BlowupEdge Γ N)
    {hx₁ hx₂ hx₁₂ hb₁ hb₂ hw₁ hw₂} (b : Γ.B) (i : Fin N) :
    let M' := replaceTwoEdges M x₁ x₂ y₁ y₂ hx₁ hx₂ hx₁₂ hb₁ hb₂ hw₁ hw₂
    M'.blackEdge b i =
      if (b, i) = (Γ.blackEnd x₁.1, x₁.2.1) then y₁
      else if (b, i) = (Γ.blackEnd x₂.1, x₂.2.1) then y₂ else M.blackEdge b i := by
  intro M'; split_ifs with h₁ h₂
  · exact (M'.eq_blackEdge_of_mem (mem_replaceTwoEdges.mpr (Or.inl rfl))
      (Prod.ext_iff.mp (hb₁.trans h₁.symm)).1 (Prod.ext_iff.mp (hb₁.trans h₁.symm)).2).symm
  · exact (M'.eq_blackEdge_of_mem (mem_replaceTwoEdges.mpr (Or.inr (Or.inl rfl)))
      (Prod.ext_iff.mp (hb₂.trans h₂.symm)).1 (Prod.ext_iff.mp (hb₂.trans h₂.symm)).2).symm
  · have hne₁ : M.blackEdge b i ≠ x₁ := fun h ↦
      h₁ (Prod.ext ((M.blackEnd_blackEdge b i).symm.trans (congrArg (fun z ↦ Γ.blackEnd z.1) h))
        ((M.fst_blackEdge b i).symm.trans (congrArg (fun z ↦ z.2.1) h)))
    have hne₂ : M.blackEdge b i ≠ x₂ := fun h ↦
      h₂ (Prod.ext ((M.blackEnd_blackEdge b i).symm.trans (congrArg (fun z ↦ Γ.blackEnd z.1) h))
        ((M.fst_blackEdge b i).symm.trans (congrArg (fun z ↦ z.2.1) h)))
    exact (M'.eq_blackEdge_of_mem
      (mem_replaceTwoEdges.mpr (Or.inr (Or.inr ⟨M.blackEdge_mem b i, hne₁, hne₂⟩)))
      (M.blackEnd_blackEdge b i) (M.fst_blackEdge b i)).symm

/-- Explicit `whiteEdge` formula for `replaceTwoEdges`. -/
theorem replaceTwoEdges_whiteEdge_eq {Γ : BipartiteRibbonGraph.{u}} {N : ℕ}
    (M : BlowupMatching Γ N) (x₁ x₂ y₁ y₂ : BlowupEdge Γ N)
    {hx₁ hx₂ hx₁₂ hb₁ hb₂ hw₁ hw₂} (w : Γ.W) (j : Fin N) :
    let M' := replaceTwoEdges M x₁ x₂ y₁ y₂ hx₁ hx₂ hx₁₂ hb₁ hb₂ hw₁ hw₂
    M'.whiteEdge w j =
      if (w, j) = (Γ.whiteEnd x₂.1, x₂.2.2) then y₁
      else if (w, j) = (Γ.whiteEnd x₁.1, x₁.2.2) then y₂ else M.whiteEdge w j := by
  intro M'; split_ifs with h₁ h₂
  · exact (M'.eq_whiteEdge_of_mem (mem_replaceTwoEdges.mpr (Or.inl rfl))
      (Prod.ext_iff.mp (hw₁.trans h₁.symm)).1 (Prod.ext_iff.mp (hw₁.trans h₁.symm)).2).symm
  · exact (M'.eq_whiteEdge_of_mem (mem_replaceTwoEdges.mpr (Or.inr (Or.inl rfl)))
      (Prod.ext_iff.mp (hw₂.trans h₂.symm)).1 (Prod.ext_iff.mp (hw₂.trans h₂.symm)).2).symm
  · have hne₂ : M.whiteEdge w j ≠ x₂ := fun h ↦
      h₁ (Prod.ext ((M.whiteEnd_whiteEdge w j).symm.trans (congrArg (fun z ↦ Γ.whiteEnd z.1) h))
        ((M.snd_whiteEdge w j).symm.trans (congrArg (fun z ↦ z.2.2) h)))
    have hne₁ : M.whiteEdge w j ≠ x₁ := fun h ↦
      h₂ (Prod.ext ((M.whiteEnd_whiteEdge w j).symm.trans (congrArg (fun z ↦ Γ.whiteEnd z.1) h))
        ((M.snd_whiteEdge w j).symm.trans (congrArg (fun z ↦ z.2.2) h)))
    exact (M'.eq_whiteEdge_of_mem
      (mem_replaceTwoEdges.mpr (Or.inr (Or.inr ⟨M.whiteEdge_mem w j, hne₁, hne₂⟩)))
      (M.whiteEnd_whiteEdge w j) (M.snd_whiteEdge w j)).symm

/-- `toEquiv` of `replaceTwoEdges` precomposes `M.toEquiv` with the transposition swapping the
two black endpoints `(Γ.blackEnd x₁.1, x₁.2.1)` and `(Γ.blackEnd x₂.1, x₂.2.1)`. -/
theorem replaceTwoEdges_toEquiv {Γ : BipartiteRibbonGraph.{u}} {N : ℕ}
    (M : BlowupMatching Γ N) (x₁ x₂ y₁ y₂ : BlowupEdge Γ N)
    {hx₁ hx₂ hx₁₂ hb₁ hb₂ hw₁ hw₂} :
    let M' := replaceTwoEdges M x₁ x₂ y₁ y₂ hx₁ hx₂ hx₁₂ hb₁ hb₂ hw₁ hw₂
    let a₁ : Γ.B × Fin N := (Γ.blackEnd x₁.1, x₁.2.1)
    let a₂ : Γ.B × Fin N := (Γ.blackEnd x₂.1, x₂.2.1)
    M'.toEquiv = (Equiv.swap a₁ a₂).trans M.toEquiv := by
  intro M' a₁ a₂
  ext p : 1; simp only [BlowupMatching.toEquiv_apply, Equiv.trans_apply]
  rw [replaceTwoEdges_blackEdge_eq M x₁ x₂ y₁ y₂]
  by_cases hp₁ : p = a₁
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hp₁ h), hp₁, Equiv.swap_apply_left]
    exact hw₁.trans
      (congrArg (fun z ↦ (Γ.whiteEnd z.1, z.2.2)) (M.eq_blackEdge_of_mem hx₂ rfl rfl))
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hp₁)]
    by_cases hp₂ : p = a₂
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hp₂ h), hp₂, Equiv.swap_apply_right]
      exact hw₂.trans
        (congrArg (fun z ↦ (Γ.whiteEnd z.1, z.2.2)) (M.eq_blackEdge_of_mem hx₁ rfl rfl))
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hp₂), Equiv.swap_apply_of_ne_of_ne hp₁ hp₂]

/-- `replaceTwoEdges` multiplies `blowupLoopPerm M R` on the right by the transposition swapping
the black endpoints of `x₁` and `x₂`. -/
theorem blowupLoopPerm_replaceTwoEdges {Γ : BipartiteRibbonGraph.{u}} {N : ℕ}
    (M : BlowupMatching Γ N) (R : DimerCover Γ) (x₁ x₂ y₁ y₂ : BlowupEdge Γ N)
    {hx₁ hx₂ hx₁₂ hb₁ hb₂ hw₁ hw₂} :
    let M' := replaceTwoEdges M x₁ x₂ y₁ y₂ hx₁ hx₂ hx₁₂ hb₁ hb₂ hw₁ hw₂
    let a₁ : Γ.B × Fin N := (Γ.blackEnd x₁.1, x₁.2.1)
    let a₂ : Γ.B × Fin N := (Γ.blackEnd x₂.1, x₂.2.1)
    blowupLoopPerm M' R = blowupLoopPerm M R * Equiv.swap a₁ a₂ := by
  intro M' a₁ a₂
  have htoEquiv := replaceTwoEdges_toEquiv M x₁ x₂ y₁ y₂
    (hx₁ := hx₁) (hx₂ := hx₂) (hx₁₂ := hx₁₂) (hb₁ := hb₁) (hb₂ := hb₂) (hw₁ := hw₁) (hw₂ := hw₂)
  ext p : 1
  rw [blowupLoopPerm_def, blowupLoopPerm_def, Equiv.Perm.mul_apply, Equiv.trans_apply,
    Equiv.trans_apply, htoEquiv, Equiv.trans_apply]

end TwoEdgeReplacement

/-! ### 2. Multiweb and Inversion-Count Invariance Lemmas -/

section MultiwebAndInversions

private lemma mem_blackIndicesAbove_iff {Γ : BipartiteRibbonGraph.{u}} {N : ℕ}
    {M : BlowupMatching Γ N} {e : Γ.E} {i : Fin N} :
    i ∈ M.blackIndicesAbove e ↔ ∃ j, (e, i, j) ∈ M.edges := by
  rw [BlowupMatching.blackIndicesAbove_def, Finset.mem_image]
  exact ⟨fun ⟨p, hp, hpi⟩ ↦ ⟨p.2, hpi ▸ BlowupMatching.mem_edgePairs.mp hp⟩,
    fun ⟨j, hj⟩ ↦ ⟨(i, j), BlowupMatching.mem_edgePairs.mpr hj, rfl⟩⟩

/-- Characterizes `(i, j) ∈ M.edgePairs e` via `M.blackEdge b i` when `Γ.blackEnd e = b`. -/
theorem mem_edgePairs_iff_blackEdge {Γ : BipartiteRibbonGraph.{u}} {N : ℕ}
    (M : BlowupMatching Γ N) {e : Γ.E} {b : Γ.B} (he : Γ.blackEnd e = b) {i j : Fin N} :
    (i, j) ∈ M.edgePairs e ↔ (M.blackEdge b i).1 = e ∧ (M.blackEdge b i).2.2 = j := by
  rw [BlowupMatching.mem_edgePairs]
  refine ⟨fun hm ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
  · have h := (M.eq_blackEdge_of_mem hm he rfl).symm
    exact ⟨congrArg Prod.fst h, congrArg (fun z ↦ z.2.2) h⟩
  · have h : (e, i, j) = M.blackEdge b i :=
      Prod.ext h1.symm (Prod.ext (M.fst_blackEdge b i).symm h2.symm)
    exact h ▸ M.blackEdge_mem b i

/-- Characterizes `(i, j) ∈ M.edgePairs e` via `M.whiteEdge w j` when `Γ.whiteEnd e = w`. -/
theorem mem_edgePairs_iff_whiteEdge {Γ : BipartiteRibbonGraph.{u}} {N : ℕ}
    (M : BlowupMatching Γ N) {e : Γ.E} {w : Γ.W} (he : Γ.whiteEnd e = w) {i j : Fin N} :
    (i, j) ∈ M.edgePairs e ↔ (M.whiteEdge w j).1 = e ∧ (M.whiteEdge w j).2.1 = i := by
  rw [BlowupMatching.mem_edgePairs]
  refine ⟨fun hm ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
  · have h := (M.eq_whiteEdge_of_mem hm he rfl).symm
    exact ⟨congrArg Prod.fst h, congrArg (fun z ↦ z.2.1) h⟩
  · have h : (e, i, j) = M.whiteEdge w j :=
      Prod.ext h1.symm (Prod.ext h2.symm (M.snd_whiteEdge w j).symm)
    exact h ▸ M.whiteEdge_mem w j

/-- Fiberwise equivalences of `edgePairs` preserve `toMultiweb`. -/
theorem toMultiweb_eq_of_edgePairs_equiv {Γ : BipartiteRibbonGraph.{u}} {N : ℕ}
    {M M' : BlowupMatching Γ N}
    (h : ∀ e' : Γ.E, ∃ σ : (Fin N × Fin N) ≃ (Fin N × Fin N),
      ∀ p, p ∈ M'.edgePairs e' ↔ σ p ∈ M.edgePairs e') : M'.toMultiweb = M.toMultiweb := by
  ext e'; simp only [BlowupMatching.toMultiweb_mult, BlowupMatching.multiplicity_def]
  obtain ⟨σ, hσ⟩ := h e'
  exact Finset.card_bij (fun p _ ↦ σ p) (fun p hp ↦ (hσ p).mp hp) (fun _ _ _ _ h' ↦ σ.injective h')
    (fun q hq ↦ ⟨σ.symm q, (hσ _).mpr (by simpa using hq), σ.apply_symm_apply q⟩)

/-- Adjacent black-sheet swap leaves `edgeInversions e'` unchanged when no two pairs over `e'`
occupy `(i, i + 1)`. -/
theorem edgeInversions_eq_of_swap_fst {Γ : BipartiteRibbonGraph.{u}} {N : ℕ}
    {M M' : BlowupMatching Γ N} (e' : Γ.E) (i : Fin N) (hi : i.1 + 1 < N)
    (hpairs : ∀ p, p ∈ M'.edgePairs e' ↔ (Equiv.swap i ⟨i.1 + 1, hi⟩ p.1, p.2) ∈ M.edgePairs e')
    (hne' : ∀ p₁ p₂, p₁ ∈ M'.edgePairs e' → p₂ ∈ M'.edgePairs e' →
      (p₁.1, p₂.1) ≠ (i, ⟨i.1 + 1, hi⟩))
    (hne : ∀ q₁ q₂, q₁ ∈ M.edgePairs e' → q₂ ∈ M.edgePairs e' →
      (q₁.1, q₂.1) ≠ (i, ⟨i.1 + 1, hi⟩)) :
    M'.edgeInversions e' = M.edgeInversions e' := by
  let τ := Equiv.swap i ⟨i.1 + 1, hi⟩
  rw [BlowupMatching.edgeInversions_def, BlowupMatching.edgeInversions_def]
  refine Finset.card_bij (fun p _ ↦ ((τ p.1.1, p.1.2), (τ p.2.1, p.2.2)))
    (fun p hp ↦ ?_) (fun _ _ _ _ h ↦ ?_) (fun q hq ↦ ?_)
  · obtain ⟨hmem, h1, h2⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp₁, hp₂⟩ := Finset.mem_product.mp hmem
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(hpairs p.1).mp hp₁, (hpairs p.2).mp hp₂⟩,
      swap_adj_lt_of_ne i hi h1 (hne' p.1 p.2 hp₁ hp₂), h2⟩
  · rcases Prod.ext_iff.mp h with ⟨ha, hb⟩
    exact Prod.ext (Prod.ext (τ.injective (Prod.ext_iff.mp ha).1) (Prod.ext_iff.mp ha).2)
      (Prod.ext (τ.injective (Prod.ext_iff.mp hb).1) (Prod.ext_iff.mp hb).2)
  · obtain ⟨hmem, h1, h2⟩ := Finset.mem_filter.mp hq
    obtain ⟨hq₁, hq₂⟩ := Finset.mem_product.mp hmem
    refine ⟨((τ q.1.1, q.1.2), (τ q.2.1, q.2.2)), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨(hpairs _).mpr (by simpa [τ] using hq₁),
        (hpairs _).mpr (by simpa [τ] using hq₂)⟩,
        swap_adj_lt_of_ne i hi h1 (hne q.1 q.2 hq₁ hq₂), h2⟩, ?_⟩
    ext <;> simp [τ]

/-- Adjacent white-sheet swap leaves `edgeInversions e'` unchanged when no two pairs over `e'`
occupy `(j, j + 1)`. -/
theorem edgeInversions_eq_of_swap_snd {Γ : BipartiteRibbonGraph.{u}} {N : ℕ}
    {M M' : BlowupMatching Γ N} (e' : Γ.E) (j : Fin N) (hj : j.1 + 1 < N)
    (hpairs : ∀ p, p ∈ M'.edgePairs e' ↔ (p.1, Equiv.swap j ⟨j.1 + 1, hj⟩ p.2) ∈ M.edgePairs e')
    (hne' : ∀ p₁ p₂, p₁ ∈ M'.edgePairs e' → p₂ ∈ M'.edgePairs e' →
      (p₂.2, p₁.2) ≠ (j, ⟨j.1 + 1, hj⟩))
    (hne : ∀ q₁ q₂, q₁ ∈ M.edgePairs e' → q₂ ∈ M.edgePairs e' →
      (q₂.2, q₁.2) ≠ (j, ⟨j.1 + 1, hj⟩)) :
    M'.edgeInversions e' = M.edgeInversions e' := by
  let τ := Equiv.swap j ⟨j.1 + 1, hj⟩
  rw [BlowupMatching.edgeInversions_def, BlowupMatching.edgeInversions_def]
  refine Finset.card_bij (fun p _ ↦ ((p.1.1, τ p.1.2), (p.2.1, τ p.2.2)))
    (fun p hp ↦ ?_) (fun _ _ _ _ h ↦ ?_) (fun q hq ↦ ?_)
  · obtain ⟨hmem, h1, h2⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp₁, hp₂⟩ := Finset.mem_product.mp hmem
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(hpairs p.1).mp hp₁, (hpairs p.2).mp hp₂⟩,
      h1, swap_adj_lt_of_ne j hj h2 (hne' p.1 p.2 hp₁ hp₂)⟩
  · rcases Prod.ext_iff.mp h with ⟨ha, hb⟩
    exact Prod.ext (Prod.ext (Prod.ext_iff.mp ha).1 (τ.injective (Prod.ext_iff.mp ha).2))
      (Prod.ext (Prod.ext_iff.mp hb).1 (τ.injective (Prod.ext_iff.mp hb).2))
  · obtain ⟨hmem, h1, h2⟩ := Finset.mem_filter.mp hq
    obtain ⟨hq₁, hq₂⟩ := Finset.mem_product.mp hmem
    refine ⟨((q.1.1, τ q.1.2), (q.2.1, τ q.2.2)), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨(hpairs _).mpr (by simpa [τ] using hq₁),
        (hpairs _).mpr (by simpa [τ] using hq₂)⟩,
        h1, swap_adj_lt_of_ne j hj h2 (hne q.1 q.2 hq₁ hq₂)⟩, ?_⟩
    ext <;> simp [τ]

/-- Preserving the base edge of `blackEdge b i` for all `i` preserves `blackVertexInversions cil b`.
-/
theorem blackInversions_eq_of_fst {Γ : BipartiteRibbonGraph.{u}} {N : ℕ}
    {M M' : BlowupMatching Γ N} (cil : Ciliation Γ) (b : Γ.B)
    (h : ∀ i, (M'.blackEdge b i).1 = (M.blackEdge b i).1) :
    M'.blackVertexInversions cil b = M.blackVertexInversions cil b := by
  have hslot : M'.blackSlot cil b = M.blackSlot cil b := funext fun i ↦ by
    simp only [BlowupMatching.blackSlot_def]; exact congrArg ((cil.blackOrder b).symm)
      (Subtype.ext (h i))
  rw [BlowupMatching.blackVertexInversions_def, BlowupMatching.blackVertexInversions_def, hslot]

/-- Preserving the base edge of `whiteEdge w j` for all `j` preserves `whiteVertexInversions cil w`.
-/
theorem whiteInversions_eq_of_fst {Γ : BipartiteRibbonGraph.{u}} {N : ℕ}
    {M M' : BlowupMatching Γ N} (cil : Ciliation Γ) (w : Γ.W)
    (h : ∀ j, (M'.whiteEdge w j).1 = (M.whiteEdge w j).1) :
    M'.whiteVertexInversions cil w = M.whiteVertexInversions cil w := by
  have hslot : M'.whiteSlot cil w = M.whiteSlot cil w := funext fun j ↦ by
    simp only [BlowupMatching.whiteSlot_def]; exact congrArg ((cil.whiteOrder w).symm)
      (Subtype.ext (h j))
  rw [BlowupMatching.whiteVertexInversions_def, BlowupMatching.whiteVertexInversions_def, hslot]

/-- Computes `M'.edgeInversions e` as `invCount slot` whenever `M'.edgePairs e` is parametrized
in order by `(M.blackIndicesAbove e).orderIsoOfFin` and `slot`. -/
theorem edgeInversions_eq_invCount_of_bij {Γ : BipartiteRibbonGraph.{u}} {N : ℕ}
    (M M' : BlowupMatching Γ N) (e : Γ.E) (slot : Fin (M.multiplicity e) → Fin N)
    (hb : ∀ p : Fin N × Fin N, p ∈ M'.edgePairs e ↔
      ∃ r : Fin (M.multiplicity e),
        p = (((M.blackIndicesAbove e).orderIsoOfFin (M.card_blackIndicesAbove e) r).1, slot r)) :
    M'.edgeInversions e = invCount slot := by
  let isoB := (M.blackIndicesAbove e).orderIsoOfFin (M.card_blackIndicesAbove e)
  rw [BlowupMatching.edgeInversions_def, invCount_def]
  refine (Finset.card_bij (fun p _ ↦ (((isoB p.1).1, slot p.1), ((isoB p.2).1, slot p.2)))
    (fun p hp ↦ ?_) (fun _ _ _ _ h ↦ ?_) (fun q hq ↦ ?_)).symm
  · obtain ⟨_, hlt, hslot⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(hb _).mpr ⟨p.1, rfl⟩, (hb _).mpr ⟨p.2,
      rfl⟩⟩,
      Subtype.coe_lt_coe.mpr (isoB.strictMono hlt), hslot⟩
  · rcases Prod.ext_iff.mp h with ⟨ha, hb'⟩
    exact Prod.ext (isoB.injective (Subtype.ext (Prod.ext_iff.mp ha).1))
      (isoB.injective (Subtype.ext (Prod.ext_iff.mp hb').1))
  · obtain ⟨hmem, hi, hj⟩ := Finset.mem_filter.mp hq
    obtain ⟨hq₁, hq₂⟩ := Finset.mem_product.mp hmem
    obtain ⟨r₁, hr₁⟩ := (hb q.1).mp hq₁; obtain ⟨r₂, hr₂⟩ := (hb q.2).mp hq₂
    have hfst₁ : (isoB r₁).1 = q.1.1 := (congrArg Prod.fst hr₁).symm
    have hsnd₁ : slot r₁ = q.1.2 := (congrArg Prod.snd hr₁).symm
    have hfst₂ : (isoB r₂).1 = q.2.1 := (congrArg Prod.fst hr₂).symm
    have hsnd₂ : slot r₂ = q.2.2 := (congrArg Prod.snd hr₂).symm
    refine ⟨(r₁, r₂), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
        isoB.lt_iff_lt.mp (by change (isoB r₁).1 < (isoB r₂).1; rw [hfst₁, hfst₂]; exact hi),
        by change slot r₂ < slot r₁; rw [hsnd₁, hsnd₂]; exact hj⟩,
      Prod.ext hr₁.symm hr₂.symm⟩

end MultiwebAndInversions

/-! ### 3. Single-Swap `CrossingResolutionStep` Criterion -/

section BlowupSwapStep

/-- Pointwise contribution of a black blowup vertex `p : Γ.B × Fin N` to `racetrackLoopWinding`.
-/
noncomputable def loopPointWeight {Γ : BipartiteRibbonGraph.{u}} {N : ℕ}
    (ε : KasteleynSigning Γ) (M : BlowupMatching Γ N) (R : DimerCover Γ)
    (p : Γ.B × Fin N) : ℤ :=
  1 - (if ε.sign (M.blackEdge p.1 p.2).1 = -1 then 1 else 0) -
    (if ε.sign (R.blackEdge p.1).1 = -1 then 1 else 0)

/-- Definitional unfolding of `loopPointWeight`. -/
theorem loopPointWeight_def {Γ : BipartiteRibbonGraph.{u}} {N : ℕ}
    (ε : KasteleynSigning Γ) (M : BlowupMatching Γ N) (R : DimerCover Γ)
    (p : Γ.B × Fin N) :
    loopPointWeight ε M R p =
      1 - (if ε.sign (M.blackEdge p.1 p.2).1 = -1 then 1 else 0) -
        (if ε.sign (R.blackEdge p.1).1 = -1 then 1 else 0) := by
  rfl

/-- Expresses `racetrackLoopWinding ε M R C` as `∑ p ∈ C, loopPointWeight ε M R p`. -/
theorem racetrackLoopWinding_eq_sum {Γ : BipartiteRibbonGraph.{u}} {N : ℕ}
    (ε : KasteleynSigning Γ) (M : BlowupMatching Γ N) (R : DimerCover Γ)
    {C : Finset (Γ.B × Fin N)} (hC : C ∈ racetrackLoops M R) :
    racetrackLoopWinding ε M R C = ∑ p ∈ C, loopPointWeight ε M R p := by
  rw [racetrackLoopWinding_eq ε M R hC]
  simp only [loopPointWeight, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.sum_ite]
  simp

/-- Any blowup matching modification `M'` whose `blowupLoopPerm` right-multiplies `M`'s by a
transposition `Equiv.swap a₁ a₂` and preserves `loopPointWeight` (up to that swap) induces one
`CrossingResolutionStep`. -/
theorem crossingResolutionStep_of_blowup_swap {Γ : BipartiteRibbonGraph.{u}} {N : ℕ}
    (M M' : BlowupMatching Γ N) (R : DimerCover Γ) (ε : KasteleynSigning Γ)
    {a₁ a₂ : Γ.B × Fin N} (ha : a₁ ≠ a₂)
    (hperm : blowupLoopPerm M' R = blowupLoopPerm M R * Equiv.swap a₁ a₂)
    (hw : (∀ p, loopPointWeight ε M' R p = loopPointWeight ε M R p) ∨
      (∀ p, loopPointWeight ε M' R p = loopPointWeight ε M R (Equiv.swap a₁ a₂ p))) :
    CrossingResolutionStep (racetrackLoops M R, racetrackLoopWinding ε M R)
      (racetrackLoops M' R, racetrackLoopWinding ε M' R) := by
  let π := blowupLoopPerm M R
  have hsum_eq : ∀ {S : Finset (Γ.B × Fin N)}, (a₁ ∈ S ∧ a₂ ∈ S ∨ a₁ ∉ S ∧ a₂ ∉ S) →
      (∑ p ∈ S, loopPointWeight ε M' R p) = ∑ p ∈ S, loopPointWeight ε M R p := by
    intro S hS; rcases hw with hw_id | hw_swap
    · exact Finset.sum_congr rfl fun p _ ↦ hw_id p
    · refine (Finset.sum_congr rfl fun p _ ↦ hw_swap p).trans ?_
      rcases hS with ⟨ha₁, ha₂⟩ | ⟨ha₁, ha₂⟩
      · have hmem : ∀ {p}, p ∈ S → Equiv.swap a₁ a₂ p ∈ S := fun {p} hp ↦ by
          by_cases h1 : p = a₁
          · simpa [h1] using ha₂
          · by_cases h2 : p = a₂
            · simpa [h2] using ha₁
            · rwa [Equiv.swap_apply_of_ne_of_ne h1 h2]
        exact Finset.sum_bij (fun p _ ↦ Equiv.swap a₁ a₂ p) (fun _ hp ↦ hmem hp)
          (fun _ _ _ _ h ↦ (Equiv.swap a₁ a₂).injective h)
          (fun _ hq ↦ ⟨_, hmem hq, Equiv.swap_apply_self _ _ _⟩) (fun _ _ ↦ rfl)
      · refine Finset.sum_congr rfl fun p hp ↦ ?_
        rw [Equiv.swap_apply_of_ne_of_ne (fun h ↦ ha₁ (by rw [← h]; exact hp))
          (fun h ↦ ha₂ (by rw [← h]; exact hp))]
  by_cases hcyc : π.SameCycle a₁ a₂
  · obtain ⟨hC, K₁, K₂, hK₁₂, hK₁_not, hK₂_not, hdisj, hunion, haK₁, haK₂, hcycles, hrest⟩ :=
      permCycles_mul_swap_split π ha hcyc
    let C := cycleFinset π a₁
    have hC' : C ∈ racetrackLoops M R := by rw [racetrackLoops_def]; exact hC
    have hK₁_not' : K₁ ∉ (racetrackLoops M R).erase C := by
      rw [racetrackLoops_def]; exact hK₁_not
    have hK₂_not' : K₂ ∉ (racetrackLoops M R).erase C := by
      rw [racetrackLoops_def]; exact hK₂_not
    have hloops' : racetrackLoops M' R = insert K₁ (insert K₂ ((racetrackLoops M R).erase C)) := by
      rw [racetrackLoops_def, racetrackLoops_def, hperm, hcycles]
    have hK₁_mem' : K₁ ∈ racetrackLoops M' R := by rw [hloops']; simp
    have hK₂_mem' : K₂ ∈ racetrackLoops M' R := by rw [hloops']; simp
    rw [hloops']; refine CrossingResolutionStep.split hC' hK₁_not' hK₂_not' hK₁₂ ?_ ?_
    · rw [racetrackLoopWinding_eq_sum ε M R hC', racetrackLoopWinding_eq_sum ε M' R hK₁_mem',
        racetrackLoopWinding_eq_sum ε M' R hK₂_mem', ← Finset.sum_union hdisj, hunion]
      exact (hsum_eq (Or.inl ⟨by dsimp only [C]; rw [← hunion]; exact Finset.mem_union_left K₂ haK₁,
        by dsimp only [C]; rw [← hunion]; exact Finset.mem_union_right K₁ haK₂⟩)).symm
    · intro D hD
      have hD_mem' : D ∈ racetrackLoops M' R := by rw [hloops']; simp [hD]
      rw [racetrackLoopWinding_eq_sum ε M' R hD_mem',
        racetrackLoopWinding_eq_sum ε M R (Finset.mem_erase.mp hD).2]
      exact hsum_eq (Or.inr (hrest D (by rw [← racetrackLoops_def]; exact hD)))
  · obtain ⟨hC₁, hC₂, hne, hnotmem, hcycles, hrest⟩ := permCycles_mul_swap_merge π ha hcyc
    let C₁ := cycleFinset π a₁; let C₂ := cycleFinset π a₂
    have hC₁' : C₁ ∈ racetrackLoops M R := by rw [racetrackLoops_def]; exact hC₁
    have hC₂' : C₂ ∈ racetrackLoops M R := by rw [racetrackLoops_def]; exact hC₂
    have hnotmem' : C₁ ∪ C₂ ∉ ((racetrackLoops M R).erase C₁).erase C₂ := by
      rw [racetrackLoops_def]; exact hnotmem
    have hloops' : racetrackLoops M' R =
        insert (C₁ ∪ C₂) (((racetrackLoops M R).erase C₁).erase C₂) := by
      rw [racetrackLoops_def, racetrackLoops_def, hperm, hcycles]
    have hU_mem' : C₁ ∪ C₂ ∈ racetrackLoops M' R := by rw [hloops']; simp
    have hdisj : Disjoint C₁ C₂ :=
      permCycles_pairwiseDisjoint π (Finset.mem_coe.mpr hC₁) (Finset.mem_coe.mpr hC₂) hne
    rw [hloops']; refine CrossingResolutionStep.merge hC₁' hC₂' hne hnotmem' ?_ ?_
    · rw [racetrackLoopWinding_eq_sum ε M' R hU_mem', racetrackLoopWinding_eq_sum ε M R hC₁',
        racetrackLoopWinding_eq_sum ε M R hC₂', ← Finset.sum_union hdisj]
      exact hsum_eq (Or.inl ⟨Finset.mem_union_left C₂ (self_mem_cycleFinset π a₁),
        Finset.mem_union_right C₁ (self_mem_cycleFinset π a₂)⟩)
    · intro D hD
      have hD_mem' : D ∈ racetrackLoops M' R := by rw [hloops']; simp [hD]
      have hD_mem : D ∈ racetrackLoops M R := (Finset.mem_erase.mp (Finset.mem_erase.mp hD).2).2
      rw [racetrackLoopWinding_eq_sum ε M' R hD_mem', racetrackLoopWinding_eq_sum ε M R hD_mem]
      exact hsum_eq (Or.inr (hrest D (by rw [← racetrackLoops_def]; exact hD)))

end BlowupSwapStep

/-! ### 4. Adjacent Edge White-Endpoint Swap -/

section EdgeWhiteEndpointSwap

private noncomputable def edgeSlotOfBlack {Γ : BipartiteRibbonGraph.{u}} {N : ℕ}
    (M : BlowupMatching Γ N) (e : Γ.E) (r : Fin (M.multiplicity e)) : Fin N :=
  let isoB := (M.blackIndicesAbove e).orderIsoOfFin (M.card_blackIndicesAbove e)
  (M.blackEdge (Γ.blackEnd e) (isoB r).1).2.2

private lemma edgeSlotOfBlack_mem {Γ : BipartiteRibbonGraph.{u}} {N : ℕ}
    (M : BlowupMatching Γ N) (e : Γ.E) (r : Fin (M.multiplicity e)) :
    (e, ((M.blackIndicesAbove e).orderIsoOfFin (M.card_blackIndicesAbove e) r).1,
      edgeSlotOfBlack M e r) ∈ M.edges := by
  let isoB := (M.blackIndicesAbove e).orderIsoOfFin (M.card_blackIndicesAbove e)
  obtain ⟨j, hj⟩ := mem_blackIndicesAbove_iff.mp (isoB r).2
  have hb := M.eq_blackEdge_of_mem hj rfl rfl
  have hslot : edgeSlotOfBlack M e r = j := congrArg (fun z ↦ z.2.2) hb.symm
  rw [hslot]; exact hj

private lemma edgePairs_iff_edgeSlotOfBlack {Γ : BipartiteRibbonGraph.{u}} {N : ℕ}
    (M : BlowupMatching Γ N) (e : Γ.E) (p : Fin N × Fin N) :
    p ∈ M.edgePairs e ↔ ∃ r : Fin (M.multiplicity e),
      p = (((M.blackIndicesAbove e).orderIsoOfFin (M.card_blackIndicesAbove e) r).1,
        edgeSlotOfBlack M e r) := by
  let isoB := (M.blackIndicesAbove e).orderIsoOfFin (M.card_blackIndicesAbove e)
  refine ⟨fun hp ↦ ?_,
    fun ⟨r, hr⟩ ↦ hr ▸ BlowupMatching.mem_edgePairs.mpr (edgeSlotOfBlack_mem M e r)⟩
  have hm := BlowupMatching.mem_edgePairs.mp hp
  have hmem : p.1 ∈ M.blackIndicesAbove e := mem_blackIndicesAbove_iff.mpr ⟨p.2, hm⟩
  let r := isoB.symm ⟨p.1, hmem⟩
  have hiso : (isoB r).1 = p.1 := congrArg Subtype.val (isoB.apply_symm_apply _)
  refine ⟨r, Prod.ext hiso.symm ?_⟩
  change p.2 = (M.blackEdge (Γ.blackEnd e) (isoB r).1).2.2
  rw [hiso]; exact congrArg (fun z ↦ z.2.2) (M.eq_blackEdge_of_mem hm rfl rfl)

private lemma invCount_edgeSlotOfBlack {Γ : BipartiteRibbonGraph.{u}} {N : ℕ}
    (M : BlowupMatching Γ N) (e : Γ.E) : invCount (edgeSlotOfBlack M e) = M.edgeInversions e :=
  (edgeInversions_eq_invCount_of_bij M M e (edgeSlotOfBlack M e)
    (edgePairs_iff_edgeSlotOfBlack M e)).symm

private noncomputable def edgeAdjInvIdx {Γ : BipartiteRibbonGraph.{u}} {N : ℕ}
    (M : BlowupMatching Γ N) (e : Γ.E) (he : 0 < M.edgeInversions e) :
    {k : Fin (M.multiplicity e) // ∃ hk : k.1 + 1 < M.multiplicity e,
      edgeSlotOfBlack M e ⟨k.1 + 1, hk⟩ < edgeSlotOfBlack M e k} :=
  have hex := exists_adj_inversion (edgeSlotOfBlack M e)
    (by rw [invCount_edgeSlotOfBlack]; exact he)
  ⟨hex.choose, hex.choose_spec⟩

/-- Swapping the white sheets of an adjacent edge inversion above `e`. -/
noncomputable def swapEdgeWhiteEndpoints {Γ : BipartiteRibbonGraph.{u}} {N : ℕ}
    (M : BlowupMatching Γ N) (e : Γ.E) (he : 0 < M.edgeInversions e) : BlowupMatching Γ N :=
  let isoB := (M.blackIndicesAbove e).orderIsoOfFin (M.card_blackIndicesAbove e)
  let idx := edgeAdjInvIdx M e he; let k := idx.1
  let k' : Fin (M.multiplicity e) := ⟨k.1 + 1, idx.2.choose⟩
  let i₁ := (isoB k).1; let j₁ := edgeSlotOfBlack M e k
  let i₂ := (isoB k').1; let j₂ := edgeSlotOfBlack M e k'
  have hi_lt : i₁ < i₂ :=
    Subtype.coe_lt_coe.mpr (isoB.strictMono (Fin.lt_def.mpr (by dsimp [k']; omega)))
  replaceTwoEdges M (e, i₁, j₁) (e, i₂, j₂) (e, i₁, j₂) (e, i₂, j₁)
    (edgeSlotOfBlack_mem M e k) (edgeSlotOfBlack_mem M e k')
    (fun h ↦ ne_of_lt hi_lt (congrArg (fun z ↦ z.2.1) h)) rfl rfl rfl rfl

private lemma swapEdgeWhiteEndpoints_core {Γ : BipartiteRibbonGraph.{u}} {N : ℕ}
    (M : BlowupMatching Γ N) (e : Γ.E) (he : 0 < M.edgeInversions e) :
    let M' := swapEdgeWhiteEndpoints M e he
    (∀ b i, (M'.blackEdge b i).1 = (M.blackEdge b i).1) ∧
    (∀ w j, (M'.whiteEdge w j).1 = (M.whiteEdge w j).1) ∧
    M'.toMultiweb = M.toMultiweb ∧ M'.edgeInversions e + 1 = M.edgeInversions e ∧
    (∀ e' ≠ e, M'.edgeInversions e' = M.edgeInversions e') := by
  intro M'
  let isoB := (M.blackIndicesAbove e).orderIsoOfFin (M.card_blackIndicesAbove e)
  let idx := edgeAdjInvIdx M e he; let k := idx.1
  let hk : k.1 + 1 < M.multiplicity e := idx.2.choose
  let k' : Fin (M.multiplicity e) := ⟨k.1 + 1, hk⟩
  let i₁ := (isoB k).1; let j₁ := edgeSlotOfBlack M e k
  let i₂ := (isoB k').1; let j₂ := edgeSlotOfBlack M e k'
  have hj_lt : j₂ < j₁ := idx.2.choose_spec
  have hx₁ : (e, i₁, j₁) ∈ M.edges := edgeSlotOfBlack_mem M e k
  have hx₂ : (e, i₂, j₂) ∈ M.edges := edgeSlotOfBlack_mem M e k'
  have hb_base : ∀ b i, (M'.blackEdge b i).1 = (M.blackEdge b i).1 := fun b i ↦ by
    dsimp only [M', swapEdgeWhiteEndpoints]; rw [replaceTwoEdges_blackEdge_eq]
    split_ifs with h₁ h₂
    · dsimp only; exact congrArg Prod.fst (M.eq_blackEdge_of_mem hx₁
        (Prod.ext_iff.mp h₁).1.symm (Prod.ext_iff.mp h₁).2.symm)
    · dsimp only; exact congrArg Prod.fst (M.eq_blackEdge_of_mem hx₂
        (Prod.ext_iff.mp h₂).1.symm (Prod.ext_iff.mp h₂).2.symm)
    · rfl
  have hw_base : ∀ w j, (M'.whiteEdge w j).1 = (M.whiteEdge w j).1 := fun w j ↦ by
    dsimp only [M', swapEdgeWhiteEndpoints]; rw [replaceTwoEdges_whiteEdge_eq]
    split_ifs with h₁ h₂
    · dsimp only; exact congrArg Prod.fst (M.eq_whiteEdge_of_mem hx₂
        (Prod.ext_iff.mp h₁).1.symm (Prod.ext_iff.mp h₁).2.symm)
    · dsimp only; exact congrArg Prod.fst (M.eq_whiteEdge_of_mem hx₁
        (Prod.ext_iff.mp h₂).1.symm (Prod.ext_iff.mp h₂).2.symm)
    · rfl
  have hpairs_ne : ∀ e' ≠ e, M'.edgePairs e' = M.edgePairs e' := fun e' he' ↦ by
    dsimp only [M', swapEdgeWhiteEndpoints]
    exact edgePairs_replaceTwoEdges_of_ne M ⟨he'.symm, he'.symm, he'.symm, he'.symm⟩
  have hblack_snd : ∀ i : Fin N, (M.blackEdge (Γ.blackEnd e) i).1 = e →
      (M'.blackEdge (Γ.blackEnd e) i).2.2 =
        Equiv.swap j₁ j₂ (M.blackEdge (Γ.blackEnd e) i).2.2 := fun i hi_e ↦ by
    dsimp only [M', swapEdgeWhiteEndpoints]; rw [replaceTwoEdges_blackEdge_eq]
    by_cases hi1 : i = i₁
    · subst hi1; rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      have hm := M.eq_blackEdge_of_mem hx₁ rfl rfl
      rw [← hm]; dsimp only [j₁, j₂, k', k, idx]; simp
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (congrArg Prod.snd h) hi1)]
      by_cases hi2 : i = i₂
      · subst hi2; rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
        have hm := M.eq_blackEdge_of_mem hx₂ rfl rfl
        rw [← hm]; dsimp only [j₁, j₂, k', k, idx]; simp
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (congrArg Prod.snd h) hi2)]
        have hne1 : (M.blackEdge (Γ.blackEnd e) i).2.2 ≠ j₁ := fun h ↦ hi1 (by
          have hw := M.eq_whiteEdge_of_mem (M.blackEdge_mem (Γ.blackEnd e) i)
            (congrArg Γ.whiteEnd hi_e) h
          have hw1 := M.eq_whiteEdge_of_mem hx₁ rfl rfl
          exact (M.fst_blackEdge (Γ.blackEnd e) i).symm.trans
            (congrArg (fun z ↦ z.2.1) (hw.trans hw1.symm)))
        have hne2 : (M.blackEdge (Γ.blackEnd e) i).2.2 ≠ j₂ := fun h ↦ hi2 (by
          have hw := M.eq_whiteEdge_of_mem (M.blackEdge_mem (Γ.blackEnd e) i)
            (congrArg Γ.whiteEnd hi_e) h
          have hw2 := M.eq_whiteEdge_of_mem hx₂ rfl rfl
          exact (M.fst_blackEdge (Γ.blackEnd e) i).symm.trans
            (congrArg (fun z ↦ z.2.1) (hw.trans hw2.symm)))
        exact (Equiv.swap_apply_of_ne_of_ne hne1 hne2).symm
  have hpairs_e : ∀ p : Fin N × Fin N,
      p ∈ M'.edgePairs e ↔ (p.1, Equiv.swap j₁ j₂ p.2) ∈ M.edgePairs e := fun ⟨i, j⟩ ↦ by
    rw [mem_edgePairs_iff_blackEdge M' rfl, mem_edgePairs_iff_blackEdge M rfl,
      hb_base (Γ.blackEnd e) i]
    exact ⟨fun ⟨hi_e, hj⟩ ↦ ⟨hi_e, by rw [← hj, hblack_snd i hi_e, Equiv.swap_apply_self]⟩,
      fun ⟨hi_e, hj⟩ ↦ ⟨hi_e, by rw [hblack_snd i hi_e, hj, Equiv.swap_apply_self]⟩⟩
  have hmultiweb : M'.toMultiweb = M.toMultiweb := toMultiweb_eq_of_edgePairs_equiv fun e' ↦ by
    by_cases he' : e' = e
    · subst he'; exact ⟨Equiv.prodCongr (Equiv.refl _) (Equiv.swap j₁ j₂), hpairs_e⟩
    · exact ⟨Equiv.refl _, fun p ↦ by rw [hpairs_ne e' he']; rfl⟩
  have hedge_inv_e : M'.edgeInversions e + 1 = M.edgeInversions e := by
    let slot'' := edgeSlotOfBlack M e ∘ Equiv.swap k k'
    have hsw_id : ∀ r : Fin (M.multiplicity e),
        Equiv.swap j₁ j₂ (slot'' r) = edgeSlotOfBlack M e r := fun r ↦ by
      by_cases hr1 : r = k
      · subst hr1; simp [slot'', j₁, j₂]
      · by_cases hr2 : r = k'
        · subst hr2; simp [slot'', j₁, j₂]
        · have hne1 : edgeSlotOfBlack M e r ≠ j₁ := fun h ↦ hr1 (isoB.injective (Subtype.ext
            (congrArg (fun z ↦ z.2.1)
              ((M.eq_whiteEdge_of_mem (edgeSlotOfBlack_mem M e r) rfl rfl).trans
              (h ▸ (M.eq_whiteEdge_of_mem hx₁ rfl rfl).symm)))))
          have hne2 : edgeSlotOfBlack M e r ≠ j₂ := fun h ↦ hr2 (isoB.injective (Subtype.ext
            (congrArg (fun z ↦ z.2.1)
              ((M.eq_whiteEdge_of_mem (edgeSlotOfBlack_mem M e r) rfl rfl).trans
              (h ▸ (M.eq_whiteEdge_of_mem hx₂ rfl rfl).symm)))))
          simp only [slot'', Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hr1 hr2]
          exact Equiv.swap_apply_of_ne_of_ne hne1 hne2
    have hcard_inv : M'.edgeInversions e = invCount slot'' :=
      edgeInversions_eq_invCount_of_bij M M' e slot'' fun p ↦ by
        rw [hpairs_e, edgePairs_iff_edgeSlotOfBlack]
        refine ⟨fun ⟨r, hr⟩ ↦ ?_, fun ⟨r, hr⟩ ↦ ?_⟩
        · rcases Prod.ext_iff.mp hr with ⟨hf, hs⟩
          exact ⟨r, Prod.ext hf ((Equiv.swap j₁ j₂).injective (hs.trans (hsw_id r).symm))⟩
        · rcases Prod.ext_iff.mp hr with ⟨hf, hs⟩
          exact ⟨r, Prod.ext hf ((congrArg (Equiv.swap j₁ j₂) hs).trans (hsw_id r))⟩
    rw [hcard_inv, invCount_swap_adj (edgeSlotOfBlack M e) k hk hj_lt, invCount_edgeSlotOfBlack]
  refine ⟨hb_base, hw_base, hmultiweb, hedge_inv_e, fun e' he' ↦ ?_⟩
  rw [BlowupMatching.edgeInversions_def, BlowupMatching.edgeInversions_def, hpairs_ne e' he']

/-- `swapEdgeWhiteEndpoints` preserves `toMultiweb`. -/
theorem toMultiweb_swapEdgeWhiteEndpoints {Γ : BipartiteRibbonGraph.{u}} {N : ℕ}
    (M : BlowupMatching Γ N) (e : Γ.E) (he : 0 < M.edgeInversions e) :
    (swapEdgeWhiteEndpoints M e he).toMultiweb = M.toMultiweb :=
  (swapEdgeWhiteEndpoints_core M e he).2.2.1

/-- `swapEdgeWhiteEndpoints` reduces `totalInversions cil` by `1`. -/
theorem totalInversions_swapEdgeWhiteEndpoints {Γ : BipartiteRibbonGraph.{u}} {N : ℕ}
    (M : BlowupMatching Γ N) (cil : Ciliation Γ) (e : Γ.E) (he : 0 < M.edgeInversions e) :
    (swapEdgeWhiteEndpoints M e he).totalInversions cil + 1 = M.totalInversions cil := by
  obtain ⟨hb, hw, _, hedge_e, hedge_ne⟩ := swapEdgeWhiteEndpoints_core M e he
  have hE := sum_pred_of_erase (swapEdgeWhiteEndpoints M e he).edgeInversions M.edgeInversions e
    hedge_e hedge_ne
  have hB : (∑ b, (swapEdgeWhiteEndpoints M e he).blackVertexInversions cil b) =
      ∑ b, M.blackVertexInversions cil b :=
    Finset.sum_congr rfl fun b _ ↦ blackInversions_eq_of_fst cil b (hb b)
  have hW : (∑ w, (swapEdgeWhiteEndpoints M e he).whiteVertexInversions cil w) =
      ∑ w, M.whiteVertexInversions cil w :=
    Finset.sum_congr rfl fun w _ ↦ whiteInversions_eq_of_fst cil w (hw w)
  rw [BlowupMatching.totalInversions_def, BlowupMatching.totalInversions_def, hB, hW, ← hE]; omega

/-- `swapEdgeWhiteEndpoints` induces one `CrossingResolutionStep` on racetrack loops. -/
theorem crossingResolutionStep_swapEdgeWhiteEndpoints {Γ : BipartiteRibbonGraph.{u}} {N : ℕ}
    (M : BlowupMatching Γ N) (R : DimerCover Γ) (ε : KasteleynSigning Γ)
    (e : Γ.E) (he : 0 < M.edgeInversions e) :
    CrossingResolutionStep (racetrackLoops M R, racetrackLoopWinding ε M R)
      (racetrackLoops (swapEdgeWhiteEndpoints M e he) R,
        racetrackLoopWinding ε (swapEdgeWhiteEndpoints M e he) R) := by
  let isoB := (M.blackIndicesAbove e).orderIsoOfFin (M.card_blackIndicesAbove e)
  let idx := edgeAdjInvIdx M e he; let k := idx.1
  let k' : Fin (M.multiplicity e) := ⟨k.1 + 1, idx.2.choose⟩
  have hi_lt : (isoB k).1 < (isoB k').1 :=
    Subtype.coe_lt_coe.mpr (isoB.strictMono (Fin.lt_def.mpr (by dsimp [k']; omega)))
  have hperm : blowupLoopPerm (swapEdgeWhiteEndpoints M e he) R =
      blowupLoopPerm M R * Equiv.swap (Γ.blackEnd e, (isoB k).1) (Γ.blackEnd e, (isoB k').1) := by
    dsimp only [swapEdgeWhiteEndpoints]
    exact blowupLoopPerm_replaceTwoEdges M R (e, (isoB k).1, edgeSlotOfBlack M e k)
      (e, (isoB k').1, edgeSlotOfBlack M e k') (e, (isoB k).1, edgeSlotOfBlack M e k')
      (e, (isoB k').1, edgeSlotOfBlack M e k)
  have hb_base := (swapEdgeWhiteEndpoints_core M e he).1
  refine crossingResolutionStep_of_blowup_swap M _ R ε
    (fun h ↦ ne_of_lt hi_lt (Prod.ext_iff.mp h).2) hperm (Or.inl fun p ↦ ?_)
  simp only [loopPointWeight, hb_base p.1 p.2]

end EdgeWhiteEndpointSwap

end Papers.arxiv_2408_12066
end
