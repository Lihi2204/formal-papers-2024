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

public import Papers.arxiv_2408_12066.RacetrackEdgeSwaps

/-!
# Constructive Racetrack Crossing Resolution via Vertex Sheet Swaps

Formalizes the vertex black-sheet and white-sheet adjacent-crossing swaps and constructive
crossing-resolution trace of Section IV (`\label{sec:racetrack_construction}`, Lemma
`\ref{lem:resolving_intersection}`) in Sri Tata,
*Rank-$N$ Dimer Models on Surfaces* (`arXiv:2408.12066v1`), building on `PermCycles`,
`RacetrackLoops`, and `RacetrackEdgeSwaps`:

1. **Black-vertex sheet swaps (`swapBlackSheets`)**: swaps two adjacent black sheets witnessing a
   positive `blackVertexInversions cil b`, preserving `toMultiweb` (`toMultiweb_swapBlackSheets`),
   decreasing `totalInversions cil` by `1` (`totalInversions_swapBlackSheets`), and inducing a
   single `CrossingResolutionStep` (`crossingResolutionStep_swapBlackSheets`).
2. **White-vertex sheet swaps (`swapWhiteSheets`)**: swaps two adjacent white sheets witnessing a
   positive `whiteVertexInversions cil w`, preserving `toMultiweb` (`toMultiweb_swapWhiteSheets`),
   decreasing `totalInversions cil` by `1` (`totalInversions_swapWhiteSheets`), and inducing a
   single `CrossingResolutionStep` (`crossingResolutionStep_swapWhiteSheets`).
3. **Constructive crossing-resolution trace (`exists_racetrack_crossingResolutionTrace`)**:
   iterates `swapEdgeWhiteEndpoints`, `swapBlackSheets`, and `swapWhiteSheets` to produce an
   uncrossed blowup matching `M_res` with `M_res.toMultiweb = M.toMultiweb`,
   `M_res.totalInversions R.ciliation = 0`, and a `CrossingResolutionTrace` of length
   `M.totalInversions R.ciliation`.
-/

public section

namespace Papers.arxiv_2408_12066

open Equiv TauCeti
open scoped BigOperators

universe u

section Helpers

private lemma exists_pos_of_sum_pos {α : Type*} [Fintype α] (f : α → ℕ)
    (h : 0 < ∑ x, f x) : ∃ x, 0 < f x := by
  by_contra hnone; push Not at hnone
  have := Finset.sum_eq_zero (s := Finset.univ) fun x _ ↦ Nat.eq_zero_of_le_zero (hnone x)
  omega

end Helpers

/-! ### 1. Vertex Sheet Swaps & Constructive Crossing-Resolution Trace -/

section ConstructiveResolution

private noncomputable def blackAdjInvIdx {Γ : BipartiteRibbonGraph.{u}} {N : ℕ}
    (M : BlowupMatching Γ N) (cil : Ciliation Γ) (b : Γ.B)
    (hb : 0 < M.blackVertexInversions cil b) :
    {i : Fin N // ∃ hi : i.1 + 1 < N, M.blackSlot cil b ⟨i.1 + 1, hi⟩ < M.blackSlot cil b i} :=
  have hex := exists_adj_inversion (M.blackSlot cil b)
    (by rw [invCount_def, ← M.blackVertexInversions_def]; exact hb)
  ⟨hex.choose, hex.choose_spec⟩

/-- Swapping two adjacent black sheets `i ↔ i + 1` at `b` witnessing a black vertex inversion. -/
noncomputable def swapBlackSheets {Γ : BipartiteRibbonGraph.{u}} {N : ℕ}
    (M : BlowupMatching Γ N) (cil : Ciliation Γ) (b : Γ.B)
    (hb : 0 < M.blackVertexInversions cil b) : BlowupMatching Γ N :=
  let idx := blackAdjInvIdx M cil b hb; let i := idx.1; let i' : Fin N := ⟨i.1 + 1, idx.2.choose⟩
  let x₁ := M.blackEdge b i; let x₂ := M.blackEdge b i'
  have hbase_ne : x₁.1 ≠ x₂.1 := fun heq ↦ ne_of_gt idx.2.choose_spec (by
    simp only [BlowupMatching.blackSlot_def]; exact congrArg ((cil.blackOrder b).symm)
      (Subtype.ext heq))
  replaceTwoEdges M x₁ x₂ (x₂.1, i, x₂.2.2) (x₁.1, i', x₁.2.2)
    (M.blackEdge_mem b i) (M.blackEdge_mem b i') (fun h ↦ hbase_ne (Prod.ext_iff.mp h).1)
    (Prod.ext ((M.blackEnd_blackEdge b i').trans (M.blackEnd_blackEdge b i).symm)
      (M.fst_blackEdge b i).symm)
    (Prod.ext ((M.blackEnd_blackEdge b i).trans (M.blackEnd_blackEdge b i').symm)
      (M.fst_blackEdge b i').symm)
    rfl rfl

private lemma swapBlackSheets_core {Γ : BipartiteRibbonGraph.{u}} {N : ℕ}
    (M : BlowupMatching Γ N) (cil : Ciliation Γ) (b : Γ.B)
    (hb : 0 < M.blackVertexInversions cil b) :
    let M' := swapBlackSheets M cil b hb
    let idx := blackAdjInvIdx M cil b hb; let i := idx.1; let i' : Fin N := ⟨i.1 + 1, idx.2.choose⟩
    (∀ b₀ i₀, (M'.blackEdge b₀ i₀).1 =
      (M.blackEdge b₀ (if b₀ = b then Equiv.swap i i' i₀ else i₀)).1) ∧
    (∀ w j, (M'.whiteEdge w j).1 = (M.whiteEdge w j).1) ∧ M'.toMultiweb = M.toMultiweb ∧
    (∀ e', M'.edgeInversions e' = M.edgeInversions e') ∧
    M'.blackVertexInversions cil b + 1 = M.blackVertexInversions cil b ∧
    (∀ b₀ ≠ b, M'.blackVertexInversions cil b₀ = M.blackVertexInversions cil b₀) ∧
    (∀ w, M'.whiteVertexInversions cil w = M.whiteVertexInversions cil w) := by
  intro M' idx i i'; let x₁ := M.blackEdge b i; let x₂ := M.blackEdge b i'
  have hi : i.1 + 1 < N := idx.2.choose
  have hslot_lt : M.blackSlot cil b i' < M.blackSlot cil b i := idx.2.choose_spec
  have hbase_ne : x₁.1 ≠ x₂.1 := fun heq ↦ ne_of_gt hslot_lt (by
    simp only [BlowupMatching.blackSlot_def]; exact congrArg ((cil.blackOrder b).symm)
      (Subtype.ext heq))
  have hbi : (Γ.blackEnd x₁.1, x₁.2.1) = (b, i) :=
    Prod.ext (M.blackEnd_blackEdge b i) (M.fst_blackEdge b i)
  have hbi' : (Γ.blackEnd x₂.1, x₂.2.1) = (b, i') :=
    Prod.ext (M.blackEnd_blackEdge b i') (M.fst_blackEdge b i')
  have hblack_eq : ∀ i₀ : Fin N,
      (M'.blackEdge b i₀).1 = (M.blackEdge b (Equiv.swap i i' i₀)).1 ∧
      (M'.blackEdge b i₀).2.2 = (M.blackEdge b (Equiv.swap i i' i₀)).2.2 := fun i₀ ↦ by
    dsimp only [M', swapBlackSheets]; rw [replaceTwoEdges_blackEdge_eq, hbi,
      hbi']; split_ifs with h₁ h₂
    · rw [(Prod.mk.inj h₁).2, Equiv.swap_apply_left]; exact ⟨rfl, rfl⟩
    · rw [(Prod.mk.inj h₂).2, Equiv.swap_apply_right]; exact ⟨rfl, rfl⟩
    · rw [Equiv.swap_apply_of_ne_of_ne (fun h ↦ h₁ (Prod.ext rfl h))
        (fun h ↦ h₂ (Prod.ext rfl h))]; exact ⟨rfl, rfl⟩
  have hb_base : ∀ b₀ i₀, (M'.blackEdge b₀ i₀).1 =
      (M.blackEdge b₀ (if b₀ = b then Equiv.swap i i' i₀ else i₀)).1 := fun b₀ i₀ ↦ by
    by_cases hb0 : b₀ = b
    · subst hb0; simp [(hblack_eq i₀).1]
    · dsimp only [M', swapBlackSheets]; rw [replaceTwoEdges_blackEdge_eq, hbi, hbi']; simp [hb0]
  have hw_base : ∀ w j, (M'.whiteEdge w j).1 = (M.whiteEdge w j).1 := fun w j ↦ by
    dsimp only [M', swapBlackSheets]; rw [replaceTwoEdges_whiteEdge_eq]; split_ifs with h₁ h₂
    · dsimp only; exact congrArg Prod.fst (M.eq_whiteEdge_of_mem (M.blackEdge_mem b i')
        (Prod.ext_iff.mp h₁).1.symm (Prod.ext_iff.mp h₁).2.symm)
    · dsimp only; exact congrArg Prod.fst (M.eq_whiteEdge_of_mem (M.blackEdge_mem b i)
        (Prod.ext_iff.mp h₂).1.symm (Prod.ext_iff.mp h₂).2.symm)
    · rfl
  have hpairs_ne : ∀ e', Γ.blackEnd e' ≠ b → M'.edgePairs e' = M.edgePairs e' := fun e' he' ↦ by
    dsimp only [M', swapBlackSheets]
    exact edgePairs_replaceTwoEdges_of_ne M
      ⟨fun h ↦ he' (h ▸ M.blackEnd_blackEdge b i), fun h ↦ he' (h ▸ M.blackEnd_blackEdge b i'),
       fun h ↦ he' (h ▸ M.blackEnd_blackEdge b i'), fun h ↦ he' (h ▸ M.blackEnd_blackEdge b i)⟩
  have hpairs_eq : ∀ e', Γ.blackEnd e' = b → ∀ p : Fin N × Fin N,
      p ∈ M'.edgePairs e' ↔ (Equiv.swap i i' p.1, p.2) ∈ M.edgePairs e' := fun e' he' ⟨i₀, j₀⟩ ↦ by
    rw [mem_edgePairs_iff_blackEdge M' he', mem_edgePairs_iff_blackEdge M he',
      (hblack_eq i₀).1, (hblack_eq i₀).2]
  have hmultiweb : M'.toMultiweb = M.toMultiweb := toMultiweb_eq_of_edgePairs_equiv fun e' ↦ by
    by_cases he' : Γ.blackEnd e' = b
    · exact ⟨Equiv.prodCongr (Equiv.swap i i') (Equiv.refl _), fun p ↦ hpairs_eq e' he' p⟩
    · exact ⟨Equiv.refl _, fun p ↦ by rw [hpairs_ne e' he']; rfl⟩
  have hedge_inv : ∀ e', M'.edgeInversions e' = M.edgeInversions e' := fun e' ↦ by
    by_cases he' : Γ.blackEnd e' = b
    · refine edgeInversions_eq_of_swap_fst e' i hi (fun p ↦ hpairs_eq e' he' p) ?_ ?_
      · intro p₁ p₂ hp₁ hp₂ hpair
        have h1 : p₁.1 = i := (Prod.ext_iff.mp hpair).1
        have h2 : p₂.1 = i' := (Prod.ext_iff.mp hpair).2
        have hb1 := (mem_edgePairs_iff_blackEdge M' he').mp hp₁
        have hb2 := (mem_edgePairs_iff_blackEdge M' he').mp hp₂
        rw [h1] at hb1; rw [h2] at hb2
        have he1 := hb1.1.symm.trans (hblack_eq i).1
        have he2 := hb2.1.symm.trans (hblack_eq i').1
        simp only [Equiv.swap_apply_left, Equiv.swap_apply_right] at he1 he2
        exact hbase_ne (he2.symm.trans he1)
      · intro q₁ q₂ hq₁ hq₂ hpair
        have hb1 := (mem_edgePairs_iff_blackEdge M he').mp hq₁
        have hb2 := (mem_edgePairs_iff_blackEdge M he').mp hq₂
        have he1 :=
          hb1.1.symm.trans (congrArg (fun k ↦ (M.blackEdge b k).1) (Prod.ext_iff.mp hpair).1)
        have he2 :=
          hb2.1.symm.trans (congrArg (fun k ↦ (M.blackEdge b k).1) (Prod.ext_iff.mp hpair).2)
        exact hbase_ne (he1.symm.trans he2)
    · rw [BlowupMatching.edgeInversions_def, BlowupMatching.edgeInversions_def, hpairs_ne e' he']
  have hB_self : M'.blackVertexInversions cil b + 1 = M.blackVertexInversions cil b := by
    have hslot : M'.blackSlot cil b = M.blackSlot cil b ∘ Equiv.swap i i' := funext fun i₀ ↦ by
      simp only [BlowupMatching.blackSlot_def, Function.comp_apply]
      exact congrArg ((cil.blackOrder b).symm) (Subtype.ext (hblack_eq i₀).1)
    rw [M'.blackVertexInversions_def, M.blackVertexInversions_def, ← invCount_def, ← invCount_def,
      hslot]
    exact invCount_swap_adj (M.blackSlot cil b) i hi hslot_lt
  exact ⟨hb_base, hw_base, hmultiweb, hedge_inv, hB_self,
    fun b₀ hb₀ ↦ blackInversions_eq_of_fst cil b₀ fun i₀ ↦ (hb_base b₀ i₀).trans (by simp [hb₀]),
    fun w ↦ whiteInversions_eq_of_fst cil w (hw_base w)⟩

/-- `swapBlackSheets` preserves `toMultiweb`. -/
theorem toMultiweb_swapBlackSheets {Γ : BipartiteRibbonGraph.{u}} {N : ℕ}
    (M : BlowupMatching Γ N) (cil : Ciliation Γ) (b : Γ.B)
    (hb : 0 < M.blackVertexInversions cil b) :
    (swapBlackSheets M cil b hb).toMultiweb = M.toMultiweb :=
  (swapBlackSheets_core M cil b hb).2.2.1

/-- `swapBlackSheets` reduces `totalInversions cil` by `1`. -/
theorem totalInversions_swapBlackSheets {Γ : BipartiteRibbonGraph.{u}} {N : ℕ}
    (M : BlowupMatching Γ N) (cil : Ciliation Γ) (b : Γ.B)
    (hb : 0 < M.blackVertexInversions cil b) :
    (swapBlackSheets M cil b hb).totalInversions cil + 1 = M.totalInversions cil := by
  obtain ⟨_, _, _, hedge_inv, hB_self, hB_ne, hW⟩ := swapBlackSheets_core M cil b hb
  have hB := sum_pred_of_erase (fun b₀ ↦ (swapBlackSheets M cil b hb).blackVertexInversions cil b₀)
    (fun b₀ ↦ M.blackVertexInversions cil b₀) b hB_self hB_ne
  have hE : (∑ e, (swapBlackSheets M cil b hb).edgeInversions e) = ∑ e, M.edgeInversions e :=
    Finset.sum_congr rfl fun e _ ↦ hedge_inv e
  have hW' : (∑ w, (swapBlackSheets M cil b hb).whiteVertexInversions cil w) =
      ∑ w, M.whiteVertexInversions cil w := Finset.sum_congr rfl fun w _ ↦ hW w
  rw [BlowupMatching.totalInversions_def, BlowupMatching.totalInversions_def, hE, hW', ← hB]; omega

/-- `swapBlackSheets` induces one `CrossingResolutionStep` on racetrack loops. -/
theorem crossingResolutionStep_swapBlackSheets {Γ : BipartiteRibbonGraph.{u}} {N : ℕ}
    (M : BlowupMatching Γ N) (R : DimerCover Γ) (ε : KasteleynSigning Γ)
    (cil : Ciliation Γ) (b : Γ.B) (hb : 0 < M.blackVertexInversions cil b) :
    CrossingResolutionStep (racetrackLoops M R, racetrackLoopWinding ε M R)
      (racetrackLoops (swapBlackSheets M cil b hb) R,
        racetrackLoopWinding ε (swapBlackSheets M cil b hb) R) := by
  let idx := blackAdjInvIdx M cil b hb; let i := idx.1; let i' : Fin N := ⟨i.1 + 1, idx.2.choose⟩
  let a₁ : Γ.B × Fin N := (b, i); let a₂ : Γ.B × Fin N := (b, i')
  have hi_ne : i ≠ i' := fun h ↦ by
    have : i.1 = i'.1 := congrArg Fin.val h; dsimp [i'] at this; omega
  have ha₁₂ : a₁ ≠ a₂ := fun h ↦ hi_ne (congrArg Prod.snd h)
  have hperm : blowupLoopPerm (swapBlackSheets M cil b hb) R =
      blowupLoopPerm M R * Equiv.swap a₁ a₂ := by
    have ha₁_eq : (Γ.blackEnd (M.blackEdge b i).1, (M.blackEdge b i).2.1) = a₁ :=
      Prod.ext (M.blackEnd_blackEdge b i) (M.fst_blackEdge b i)
    have ha₂_eq : (Γ.blackEnd (M.blackEdge b i').1, (M.blackEdge b i').2.1) = a₂ :=
      Prod.ext (M.blackEnd_blackEdge b i') (M.fst_blackEdge b i')
    dsimp only [swapBlackSheets]; rw [blowupLoopPerm_replaceTwoEdges, ha₁_eq, ha₂_eq]
  have hb_base := (swapBlackSheets_core M cil b hb).1
  refine crossingResolutionStep_of_blowup_swap M _ R ε ha₁₂ hperm (Or.inr fun p ↦ ?_)
  have hsw : Equiv.swap a₁ a₂ p = (p.1, if p.1 = b then Equiv.swap i i' p.2 else p.2) := by
    by_cases hp1 : p.1 = b
    · by_cases hp2 : p.2 = i
      · have hp : p = a₁ := Prod.ext hp1 hp2
        rw [hp, Equiv.swap_apply_left]; exact Prod.ext rfl (by simp [a₁, a₂])
      · by_cases hp2' : p.2 = i'
        · have hp : p = a₂ := Prod.ext hp1 hp2'
          rw [hp, Equiv.swap_apply_right]; exact Prod.ext rfl (by simp [a₁, a₂])
        · rw [Equiv.swap_apply_of_ne_of_ne (fun h ↦ hp2 (congrArg Prod.snd h))
            (fun h ↦ hp2' (congrArg Prod.snd h)), ite_eq_left_iff.mpr (fun h ↦ absurd hp1 h),
            Equiv.swap_apply_of_ne_of_ne hp2 hp2']
    · rw [Equiv.swap_apply_of_ne_of_ne (fun h ↦ hp1 (congrArg Prod.fst h))
        (fun h ↦ hp1 (congrArg Prod.fst h)), ite_eq_right_iff.mpr (fun h ↦ absurd h hp1)]
  have hfst : ((Equiv.swap a₁ a₂) p).1 = p.1 := by rw [hsw]
  have hsnd : ((Equiv.swap a₁ a₂) p).2 = if p.1 = b then Equiv.swap i i' p.2 else p.2 := by
    rw [hsw]
  dsimp only [i, i', idx] at hsnd
  rw [loopPointWeight_def, loopPointWeight_def, hfst, hsnd, hb_base p.1 p.2]

private noncomputable def whiteAdjInvIdx {Γ : BipartiteRibbonGraph.{u}} {N : ℕ}
    (M : BlowupMatching Γ N) (cil : Ciliation Γ) (w : Γ.W)
    (hw : 0 < M.whiteVertexInversions cil w) :
    {j : Fin N // ∃ hj : j.1 + 1 < N, M.whiteSlot cil w ⟨j.1 + 1, hj⟩ < M.whiteSlot cil w j} :=
  have hex := exists_adj_inversion (M.whiteSlot cil w)
    (by rw [invCount_def, ← M.whiteVertexInversions_def]; exact hw)
  ⟨hex.choose, hex.choose_spec⟩

/-- Swapping two adjacent white sheets `j ↔ j + 1` at `w` witnessing a white vertex inversion. -/
noncomputable def swapWhiteSheets {Γ : BipartiteRibbonGraph.{u}} {N : ℕ}
    (M : BlowupMatching Γ N) (cil : Ciliation Γ) (w : Γ.W)
    (hw : 0 < M.whiteVertexInversions cil w) : BlowupMatching Γ N :=
  let idx := whiteAdjInvIdx M cil w hw; let j := idx.1; let j' : Fin N := ⟨j.1 + 1, idx.2.choose⟩
  let x₁ := M.whiteEdge w j; let x₂ := M.whiteEdge w j'
  have hbase_ne : x₁.1 ≠ x₂.1 := fun heq ↦ ne_of_gt idx.2.choose_spec (by
    simp only [BlowupMatching.whiteSlot_def]; exact congrArg ((cil.whiteOrder w).symm)
      (Subtype.ext heq))
  replaceTwoEdges M x₁ x₂ (x₁.1, x₁.2.1, j') (x₂.1, x₂.2.1, j)
    (M.whiteEdge_mem w j) (M.whiteEdge_mem w j') (fun h ↦ hbase_ne (Prod.ext_iff.mp h).1) rfl rfl
    (Prod.ext ((M.whiteEnd_whiteEdge w j).trans (M.whiteEnd_whiteEdge w j').symm)
      (M.snd_whiteEdge w j').symm)
    (Prod.ext ((M.whiteEnd_whiteEdge w j').trans (M.whiteEnd_whiteEdge w j).symm)
      (M.snd_whiteEdge w j).symm)

private lemma swapWhiteSheets_core {Γ : BipartiteRibbonGraph.{u}} {N : ℕ}
    (M : BlowupMatching Γ N) (cil : Ciliation Γ) (w : Γ.W)
    (hw : 0 < M.whiteVertexInversions cil w) :
    let M' := swapWhiteSheets M cil w hw
    let idx := whiteAdjInvIdx M cil w hw; let j := idx.1; let j' : Fin N := ⟨j.1 + 1, idx.2.choose⟩
    (∀ b i, (M'.blackEdge b i).1 = (M.blackEdge b i).1) ∧
    (∀ w₀ j₀, (M'.whiteEdge w₀ j₀).1 =
      (M.whiteEdge w₀ (if w₀ = w then Equiv.swap j j' j₀ else j₀)).1) ∧
    M'.toMultiweb = M.toMultiweb ∧ (∀ e', M'.edgeInversions e' = M.edgeInversions e') ∧
    M'.whiteVertexInversions cil w + 1 = M.whiteVertexInversions cil w ∧
    (∀ w₀ ≠ w, M'.whiteVertexInversions cil w₀ = M.whiteVertexInversions cil w₀) ∧
    (∀ b, M'.blackVertexInversions cil b = M.blackVertexInversions cil b) := by
  intro M' idx j j'; let x₁ := M.whiteEdge w j; let x₂ := M.whiteEdge w j'
  have hj : j.1 + 1 < N := idx.2.choose
  have hslot_lt : M.whiteSlot cil w j' < M.whiteSlot cil w j := idx.2.choose_spec
  have hbase_ne : x₁.1 ≠ x₂.1 := fun heq ↦ ne_of_gt hslot_lt (by
    simp only [BlowupMatching.whiteSlot_def]; exact congrArg ((cil.whiteOrder w).symm)
      (Subtype.ext heq))
  have hwj : (Γ.whiteEnd x₁.1, x₁.2.2) = (w, j) :=
    Prod.ext (M.whiteEnd_whiteEdge w j) (M.snd_whiteEdge w j)
  have hwj' : (Γ.whiteEnd x₂.1, x₂.2.2) = (w, j') :=
    Prod.ext (M.whiteEnd_whiteEdge w j') (M.snd_whiteEdge w j')
  have hb_base : ∀ b i, (M'.blackEdge b i).1 = (M.blackEdge b i).1 := fun b i ↦ by
    dsimp only [M', swapWhiteSheets]; rw [replaceTwoEdges_blackEdge_eq]; split_ifs with h₁ h₂
    · dsimp only; exact congrArg Prod.fst (M.eq_blackEdge_of_mem (M.whiteEdge_mem w j)
        (Prod.ext_iff.mp h₁).1.symm (Prod.ext_iff.mp h₁).2.symm)
    · dsimp only; exact congrArg Prod.fst (M.eq_blackEdge_of_mem (M.whiteEdge_mem w j')
        (Prod.ext_iff.mp h₂).1.symm (Prod.ext_iff.mp h₂).2.symm)
    · rfl
  have hwhite_eq : ∀ j₀ : Fin N,
      (M'.whiteEdge w j₀).1 = (M.whiteEdge w (Equiv.swap j j' j₀)).1 ∧
      (M'.whiteEdge w j₀).2.1 = (M.whiteEdge w (Equiv.swap j j' j₀)).2.1 := fun j₀ ↦ by
    dsimp only [M', swapWhiteSheets]; rw [replaceTwoEdges_whiteEdge_eq, hwj',
      hwj]; split_ifs with h₁ h₂
    · rw [(Prod.mk.inj h₁).2, Equiv.swap_apply_right]; exact ⟨rfl, rfl⟩
    · rw [(Prod.mk.inj h₂).2, Equiv.swap_apply_left]; exact ⟨rfl, rfl⟩
    · rw [Equiv.swap_apply_of_ne_of_ne (fun h ↦ h₂ (Prod.ext rfl h))
        (fun h ↦ h₁ (Prod.ext rfl h))]; exact ⟨rfl, rfl⟩
  have hw_base : ∀ w₀ j₀, (M'.whiteEdge w₀ j₀).1 =
      (M.whiteEdge w₀ (if w₀ = w then Equiv.swap j j' j₀ else j₀)).1 := fun w₀ j₀ ↦ by
    by_cases hw0 : w₀ = w
    · subst hw0; simp [(hwhite_eq j₀).1]
    · dsimp only [M', swapWhiteSheets]; rw [replaceTwoEdges_whiteEdge_eq, hwj', hwj]; simp [hw0]
  have hpairs_ne : ∀ e', Γ.whiteEnd e' ≠ w → M'.edgePairs e' = M.edgePairs e' := fun e' he' ↦ by
    dsimp only [M', swapWhiteSheets]
    exact edgePairs_replaceTwoEdges_of_ne M
      ⟨fun h ↦ he' (h ▸ M.whiteEnd_whiteEdge w j), fun h ↦ he' (h ▸ M.whiteEnd_whiteEdge w j'),
       fun h ↦ he' (h ▸ M.whiteEnd_whiteEdge w j), fun h ↦ he' (h ▸ M.whiteEnd_whiteEdge w j')⟩
  have hpairs_eq : ∀ e', Γ.whiteEnd e' = w → ∀ p : Fin N × Fin N,
      p ∈ M'.edgePairs e' ↔ (p.1, Equiv.swap j j' p.2) ∈ M.edgePairs e' := fun e' he' ⟨i₀, j₀⟩ ↦ by
    rw [mem_edgePairs_iff_whiteEdge M' he', mem_edgePairs_iff_whiteEdge M he',
      (hwhite_eq j₀).1, (hwhite_eq j₀).2]
  have hmultiweb : M'.toMultiweb = M.toMultiweb := toMultiweb_eq_of_edgePairs_equiv fun e' ↦ by
    by_cases he' : Γ.whiteEnd e' = w
    · exact ⟨Equiv.prodCongr (Equiv.refl _) (Equiv.swap j j'), fun p ↦ hpairs_eq e' he' p⟩
    · exact ⟨Equiv.refl _, fun p ↦ by rw [hpairs_ne e' he']; rfl⟩
  have hedge_inv : ∀ e', M'.edgeInversions e' = M.edgeInversions e' := fun e' ↦ by
    by_cases he' : Γ.whiteEnd e' = w
    · refine edgeInversions_eq_of_swap_snd e' j hj (fun p ↦ hpairs_eq e' he' p) ?_ ?_
      · intro p₁ p₂ hp₁ hp₂ hpair
        have h1 : p₂.2 = j := (Prod.ext_iff.mp hpair).1
        have h2 : p₁.2 = j' := (Prod.ext_iff.mp hpair).2
        have hw2 := (mem_edgePairs_iff_whiteEdge M' he').mp hp₂
        have hw1 := (mem_edgePairs_iff_whiteEdge M' he').mp hp₁
        rw [h1] at hw2; rw [h2] at hw1
        have he2 := hw2.1.symm.trans (hwhite_eq j).1
        have he1 := hw1.1.symm.trans (hwhite_eq j').1
        simp only [Equiv.swap_apply_left, Equiv.swap_apply_right] at he2 he1
        exact hbase_ne (he1.symm.trans he2)
      · intro q₁ q₂ hq₁ hq₂ hpair
        have hw2 := (mem_edgePairs_iff_whiteEdge M he').mp hq₂
        have hw1 := (mem_edgePairs_iff_whiteEdge M he').mp hq₁
        have he2 :=
          hw2.1.symm.trans (congrArg (fun k ↦ (M.whiteEdge w k).1) (Prod.ext_iff.mp hpair).1)
        have he1 :=
          hw1.1.symm.trans (congrArg (fun k ↦ (M.whiteEdge w k).1) (Prod.ext_iff.mp hpair).2)
        exact hbase_ne (he2.symm.trans he1)
    · rw [BlowupMatching.edgeInversions_def, BlowupMatching.edgeInversions_def, hpairs_ne e' he']
  have hW_self : M'.whiteVertexInversions cil w + 1 = M.whiteVertexInversions cil w := by
    have hslot : M'.whiteSlot cil w = M.whiteSlot cil w ∘ Equiv.swap j j' := funext fun j₀ ↦ by
      simp only [BlowupMatching.whiteSlot_def, Function.comp_apply]
      exact congrArg ((cil.whiteOrder w).symm) (Subtype.ext (hwhite_eq j₀).1)
    rw [M'.whiteVertexInversions_def, M.whiteVertexInversions_def, ← invCount_def, ← invCount_def,
      hslot]
    exact invCount_swap_adj (M.whiteSlot cil w) j hj hslot_lt
  exact ⟨hb_base, hw_base, hmultiweb, hedge_inv, hW_self,
    fun w₀ hw₀ ↦ whiteInversions_eq_of_fst cil w₀ fun j₀ ↦ (hw_base w₀ j₀).trans (by simp [hw₀]),
    fun b ↦ blackInversions_eq_of_fst cil b (hb_base b)⟩

/-- `swapWhiteSheets` preserves `toMultiweb`. -/
theorem toMultiweb_swapWhiteSheets {Γ : BipartiteRibbonGraph.{u}} {N : ℕ}
    (M : BlowupMatching Γ N) (cil : Ciliation Γ) (w : Γ.W)
    (hw : 0 < M.whiteVertexInversions cil w) :
    (swapWhiteSheets M cil w hw).toMultiweb = M.toMultiweb :=
  (swapWhiteSheets_core M cil w hw).2.2.1

/-- `swapWhiteSheets` reduces `totalInversions cil` by `1`. -/
theorem totalInversions_swapWhiteSheets {Γ : BipartiteRibbonGraph.{u}} {N : ℕ}
    (M : BlowupMatching Γ N) (cil : Ciliation Γ) (w : Γ.W)
    (hw : 0 < M.whiteVertexInversions cil w) :
    (swapWhiteSheets M cil w hw).totalInversions cil + 1 = M.totalInversions cil := by
  obtain ⟨_, _, _, hedge_inv, hW_self, hW_ne, hB⟩ := swapWhiteSheets_core M cil w hw
  have hW := sum_pred_of_erase (fun w₀ ↦ (swapWhiteSheets M cil w hw).whiteVertexInversions cil w₀)
    (fun w₀ ↦ M.whiteVertexInversions cil w₀) w hW_self hW_ne
  have hE : (∑ e, (swapWhiteSheets M cil w hw).edgeInversions e) = ∑ e, M.edgeInversions e :=
    Finset.sum_congr rfl fun e _ ↦ hedge_inv e
  have hB' : (∑ b, (swapWhiteSheets M cil w hw).blackVertexInversions cil b) =
      ∑ b, M.blackVertexInversions cil b := Finset.sum_congr rfl fun b _ ↦ hB b
  rw [BlowupMatching.totalInversions_def, BlowupMatching.totalInversions_def, hE, hB', ← hW]; omega

/-- `swapWhiteSheets` induces one `CrossingResolutionStep` on racetrack loops. -/
theorem crossingResolutionStep_swapWhiteSheets {Γ : BipartiteRibbonGraph.{u}} {N : ℕ}
    (M : BlowupMatching Γ N) (R : DimerCover Γ) (ε : KasteleynSigning Γ)
    (cil : Ciliation Γ) (w : Γ.W) (hw : 0 < M.whiteVertexInversions cil w) :
    CrossingResolutionStep (racetrackLoops M R, racetrackLoopWinding ε M R)
      (racetrackLoops (swapWhiteSheets M cil w hw) R,
        racetrackLoopWinding ε (swapWhiteSheets M cil w hw) R) := by
  let idx := whiteAdjInvIdx M cil w hw; let j := idx.1; let j' : Fin N := ⟨j.1 + 1, idx.2.choose⟩
  let x₁ := M.whiteEdge w j; let x₂ := M.whiteEdge w j'
  have hbase_ne : x₁.1 ≠ x₂.1 := fun heq ↦ ne_of_gt idx.2.choose_spec (by
    simp only [BlowupMatching.whiteSlot_def]; exact congrArg ((cil.whiteOrder w).symm)
      (Subtype.ext heq))
  have ha₁₂ : (Γ.blackEnd x₁.1, x₁.2.1) ≠ (Γ.blackEnd x₂.1, x₂.2.1) := fun h ↦ by
    have hb := (Prod.ext_iff.mp h).1; have hi := (Prod.ext_iff.mp h).2
    have hx₁ := M.eq_blackEdge_of_mem (M.whiteEdge_mem w j) rfl rfl
    have hx₂ := M.eq_blackEdge_of_mem (M.whiteEdge_mem w j') hb.symm hi.symm
    exact hbase_ne (congrArg Prod.fst (hx₁.trans hx₂.symm))
  have hperm : blowupLoopPerm (swapWhiteSheets M cil w hw) R =
      blowupLoopPerm M R * Equiv.swap (Γ.blackEnd x₁.1, x₁.2.1) (Γ.blackEnd x₂.1, x₂.2.1) := by
    dsimp only [swapWhiteSheets]
    exact blowupLoopPerm_replaceTwoEdges M R x₁ x₂ (x₁.1, x₁.2.1, j') (x₂.1, x₂.2.1, j)
  have hb_base := (swapWhiteSheets_core M cil w hw).1
  refine crossingResolutionStep_of_blowup_swap M _ R ε ha₁₂ hperm (Or.inl fun p ↦ ?_)
  simp only [loopPointWeight_def, hb_base p.1 p.2]

private lemma exists_racetrack_crossingResolutionTrace_aux {Γ : BipartiteRibbonGraph.{u}} {N : ℕ}
    (R : DimerCover Γ) (ε : KasteleynSigning Γ) :
    ∀ (k : ℕ) (M : BlowupMatching Γ N), M.totalInversions R.ciliation = k →
      ∃ M_res : BlowupMatching Γ N,
        M_res.toMultiweb = M.toMultiweb ∧ M_res.totalInversions R.ciliation = 0 ∧
        CrossingResolutionTrace k (racetrackLoops M R, racetrackLoopWinding ε M R)
          (racetrackLoops M_res R, racetrackLoopWinding ε M_res R) := by
  intro k; induction k with
  | zero => intro M hk; exact ⟨M, rfl, hk, CrossingResolutionTrace.refl _⟩
  | succ k' ih =>
    intro M hk
    have hpos : 0 < (∑ e : Γ.E, M.edgeInversions e) +
        (∑ b : Γ.B, M.blackVertexInversions R.ciliation b) +
        (∑ w : Γ.W, M.whiteVertexInversions R.ciliation w) := by
      rw [← M.totalInversions_def, hk]; omega
    by_cases hE : 0 < ∑ e : Γ.E, M.edgeInversions e
    · obtain ⟨e, he⟩ := exists_pos_of_sum_pos _ hE
      obtain ⟨M_res, hmw, hres0, htrace⟩ := ih (swapEdgeWhiteEndpoints M e he)
        (by have := totalInversions_swapEdgeWhiteEndpoints M R.ciliation e he; omega)
      exact ⟨M_res, hmw.trans (toMultiweb_swapEdgeWhiteEndpoints M e he), hres0,
        .step (crossingResolutionStep_swapEdgeWhiteEndpoints M R ε e he) htrace⟩
    · by_cases hB : 0 < ∑ b : Γ.B, M.blackVertexInversions R.ciliation b
      · obtain ⟨b, hb⟩ := exists_pos_of_sum_pos _ hB
        obtain ⟨M_res, hmw, hres0, htrace⟩ := ih (swapBlackSheets M R.ciliation b hb)
          (by have := totalInversions_swapBlackSheets M R.ciliation b hb; omega)
        exact ⟨M_res, hmw.trans (toMultiweb_swapBlackSheets M R.ciliation b hb), hres0,
          .step (crossingResolutionStep_swapBlackSheets M R ε R.ciliation b hb) htrace⟩
      · have hW : 0 < ∑ w : Γ.W, M.whiteVertexInversions R.ciliation w := by omega
        obtain ⟨w, hw⟩ := exists_pos_of_sum_pos _ hW
        obtain ⟨M_res, hmw, hres0, htrace⟩ := ih (swapWhiteSheets M R.ciliation w hw)
          (by have := totalInversions_swapWhiteSheets M R.ciliation w hw; omega)
        exact ⟨M_res, hmw.trans (toMultiweb_swapWhiteSheets M R.ciliation w hw), hres0,
          .step (crossingResolutionStep_swapWhiteSheets M R ε R.ciliation w hw) htrace⟩

/-- **Constructive racetrack crossing-resolution trace (`main.tex:919–958`)**: every blowup
matching `M` admits an uncrossed matching `M_res` with the same underlying multiweb, zero
racetrack inversions, and a `M.totalInversions R.ciliation`-step `CrossingResolutionTrace` from
`M`'s racetrack loops to `M_res`'s racetrack loops. -/
theorem exists_racetrack_crossingResolutionTrace
    {Γ : BipartiteRibbonGraph.{u}} {N : ℕ}
    (M : BlowupMatching Γ N) (R : DimerCover Γ) (ε : KasteleynSigning Γ) :
    ∃ M_res : BlowupMatching Γ N,
      M_res.toMultiweb = M.toMultiweb ∧ M_res.totalInversions R.ciliation = 0 ∧
      CrossingResolutionTrace (M.totalInversions R.ciliation)
        (racetrackLoops M R, racetrackLoopWinding ε M R)
        (racetrackLoops M_res R, racetrackLoopWinding ε M_res R) :=
  exists_racetrack_crossingResolutionTrace_aux R ε (M.totalInversions R.ciliation) M rfl

end ConstructiveResolution

end Papers.arxiv_2408_12066
end
