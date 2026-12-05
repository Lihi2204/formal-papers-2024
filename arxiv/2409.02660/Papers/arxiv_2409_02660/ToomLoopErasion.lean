module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Natalia Cardona-Tobón, Anja Sturm, Jan M. Swart, "A min-max random game on a graph that is not a
tree", arXiv:2409.02660v1, https://arxiv.org/abs/2409.02660v1. Original paper copyright (c) 2024 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2409_02660.ToomCycle

/-!
# Loop Erasion for Weak Toom Cycles

Formalizes the loop-erasion procedure from Section 2.4 of Cardona-Tobón–Sturm–Swart
(`arXiv:2409.02660`, `minmax.tex` L1105):

1. **Loop-erasion splice** (`eraseLoopList`, `eraseLoopList_isWeakToomCycle`): given a weak Toom
   cycle $\tilde\psi$ with a repeated boundary vertex $\tilde\psi_k = \tilde\psi_{k'} \in
   \partial G$ ($k < k'$), removing the segment $\tilde\psi_{k+1} \cdots \tilde\psi_{k'}$ produces
   a strictly shorter `IsWeakToomCycle` whenever edges entering the same boundary vertex share their
   origin turn.
2. **Full loop erasion** (`exists_toomCycle_of_weakToomCycle`): iterating loop erasion to minimal
   length turns any weak Toom cycle into a `ToomCycle` whose boundary outcomes form a subset of the
   original boundary outcomes.

## Main declarations

- `Papers.arxiv_2409_02660.eraseLoopList`
- `Papers.arxiv_2409_02660.eraseLoopList_isWeakToomCycle`
- `Papers.arxiv_2409_02660.exists_toomCycle_of_weakToomCycle`

## Source correspondence

- `minmax.tex` §2.4, proof of Theorem `T:Toom` (L1105).

## Formalization Notes

None in this module.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2409_02660

/-! ### Loop Erasion Preserving Weak Toom Cycles -/

section LoopErasion

/-- Splices out the cycle segment `ψ_{k+1} ... ψ_{k'}` from a walk `ψ` when `ψ_k = ψ_{k'}`. -/
def eraseLoopList {V : Type*} (ψ : List V) (k k' : ℕ) : List V :=
  ψ.take (k + 1) ++ ψ.drop (k' + 1)

lemma eraseLoopList_def {V : Type*} (ψ : List V) (k k' : ℕ) :
    eraseLoopList ψ k k' = ψ.take (k + 1) ++ ψ.drop (k' + 1) := rfl

private def eraseLoopIdx (k k' i : ℕ) : ℕ :=
  if i ≤ k then i else i + (k' - k)

lemma eraseLoopList_length {V : Type*} (ψ : List V) {k k' : ℕ}
    (hkk' : k < k') (hk' : k' + 1 < ψ.length) :
    (eraseLoopList ψ k k').length = ψ.length - (k' - k) := by
  simp only [eraseLoopList_def, List.length_append, List.length_take, List.length_drop]
  omega

private lemma eraseLoopIdx_lt {V : Type*} (ψ : List V) {k k' i : ℕ}
    (hkk' : k < k') (hk' : k' + 1 < ψ.length)
    (hi : i < (eraseLoopList ψ k k').length) :
    eraseLoopIdx k k' i < ψ.length := by
  have hLen := eraseLoopList_length ψ hkk' hk'
  dsimp only [eraseLoopIdx]
  split_ifs <;> omega

private lemma eraseLoopIdx_strictMono {k k' i j : ℕ} (hij : i < j) :
    eraseLoopIdx k k' i < eraseLoopIdx k k' j := by
  dsimp only [eraseLoopIdx]
  split_ifs <;> omega

private lemma eraseLoopList_getElem {V : Type*} (ψ : List V) {k k' i : ℕ}
    (hkk' : k < k') (hk' : k' + 1 < ψ.length)
    (hi : i < (eraseLoopList ψ k k').length) :
    (eraseLoopList ψ k k')[i] = ψ[eraseLoopIdx k k' i]'(eraseLoopIdx_lt ψ hkk' hk' hi) := by
  have hLen := eraseLoopList_length ψ hkk' hk'
  have hi' : i < (ψ.take (k + 1) ++ ψ.drop (k' + 1)).length := by
    simpa only [eraseLoopList_def] using hi
  change (ψ.take (k + 1) ++ ψ.drop (k' + 1))[i]'hi' = _
  dsimp only [eraseLoopIdx]
  split_ifs with hik
  · rw [List.getElem_append_left (by simp; omega), List.getElem_take]
  · rw [List.getElem_append_right (by simp; omega), List.getElem_drop]
    congr 1; simp; omega

private lemma eraseLoopList_walkStep {V : Type*} (G : GameGraph V) (bc : V → ℕ × ℕ)
    (ψ : List V) {k k' : ℕ} (hkk' : k < k') (hk' : k' + 1 < ψ.length)
    (hEq : ψ[k]'(by omega) = ψ[k']'(by omega)) {i : ℕ}
    (hi : i + 1 < (eraseLoopList ψ k k').length) :
    walkStep G bc (eraseLoopList ψ k k') i =
      walkStep G bc ψ (if i < k then i else if i = k then k' else i + (k' - k)) := by
  have hLen := eraseLoopList_length ψ hkk' hk'
  have hi0 : i < (eraseLoopList ψ k k').length := by omega
  have hEq1 := eraseLoopList_getElem ψ hkk' hk' hi0
  have hEq2 := eraseLoopList_getElem ψ hkk' hk' hi
  split_ifs with hlt heq
  · refine walkStep_eq_of_adj_eq hi (by omega) ?_
    rw [hEq1, hEq2]
    have h1 : eraseLoopIdx k k' i = i := by simp [eraseLoopIdx, show i ≤ k by omega]
    have h2 : eraseLoopIdx k k' (i + 1) = i + 1 := by simp [eraseLoopIdx, show i + 1 ≤ k by omega]
    simp only [h1, h2]
  · subst heq
    refine walkStep_eq_of_adj_eq hi hk' ?_
    rw [hEq1, hEq2]
    have h1 : eraseLoopIdx i k' i = i := by simp [eraseLoopIdx]
    have h2 : eraseLoopIdx i k' (i + 1) = k' + 1 := by
      simp only [eraseLoopIdx, show ¬ (i + 1 ≤ i) by omega, ↓reduceIte]
      omega
    simp only [h1, h2, hEq]
  · refine walkStep_eq_of_adj_eq hi (by omega) ?_
    rw [hEq1, hEq2]
    have h1 : eraseLoopIdx k k' i = i + (k' - k) := by
      simp [eraseLoopIdx, show ¬ (i ≤ k) by omega]
    have h2 : eraseLoopIdx k k' (i + 1) = i + (k' - k) + 1 := by
      simp only [eraseLoopIdx, show ¬ (i + 1 ≤ k) by omega, ↓reduceIte]
      omega
    simp only [h1, h2]

/-- Erasing a loop between two visits `k < k'` to the same boundary vertex preserves
`IsWeakToomCycle` whenever incoming edges at boundary vertices originate from the same turn. -/
theorem eraseLoopList_isWeakToomCycle {V : Type*} {G : GameGraph V} {bc : V → ℕ × ℕ}
    {ψ : List V} (hψ : IsWeakToomCycle G bc ψ)
    (hSameTurn : ∀ {u₁ u₂ v : V}, v ∈ G.boundary →
      G.graph.Adj u₁ v → G.graph.Adj u₂ v → G.turn u₁ = G.turn u₂)
    {k k' : ℕ} (hk0 : 0 < k) (hkk' : k < k') (hk' : k' + 1 < ψ.length)
    (hEq : ψ[k]'(by omega) = ψ[k']'(by omega))
    (hBnd : ψ[k]'(by omega) ∈ G.boundary) :
    IsWeakToomCycle G bc (eraseLoopList ψ k k') := by
  have hLen := eraseLoopList_length ψ hkk' hk'
  have hLenGe : 3 ≤ (eraseLoopList ψ k k').length := by omega
  have hBoundaryStep : (walkStep G bc ψ (k - 1)).ruleBoundary (walkStep G bc ψ k') = true := by
    have hRk := (hψ.rules k hk0 (by omega)).2 hBnd
    have hRk' := (hψ.rules k' (by omega) hk').2 (hEq ▸ hBnd)
    have hUp := (ToomStep.isUp_of_ruleBoundary hRk).1
    have hDown := (ToomStep.isUp_of_ruleBoundary hRk').2
    obtain ⟨s₁, hs₁⟩ := Option.isSome_iff_exists.mp (hψ.step_valid (k - 1) (by omega))
    obtain ⟨s₂, hs₂⟩ := Option.isSome_iff_exists.mp (hψ.step_valid k' hk')
    have hw₁ := walkStep_eq_of_toomStepOfEdge G bc (by omega) hs₁
    have hw₂ := walkStep_eq_of_toomStepOfEdge G bc hk' hs₂
    have hAdj1 := (isUp_iff_adj_of_toomStepOfEdge hs₁).1.mp (hw₁ ▸ hUp)
    have hAdj2 := (isUp_iff_adj_of_toomStepOfEdge hs₂).2.mp (hw₂ ▸ hDown)
    have hIdx1 : ψ[k - 1 + 1]'(by omega) = ψ[k]'(by omega) := by congr 1; omega
    rw [hIdx1] at hs₁ hAdj1
    have hTurn : G.turn (ψ[k - 1]'(by omega)) = G.turn (ψ[k' + 1]'(by omega)) :=
      hSameTurn hBnd hAdj1 (hEq ▸ hAdj2.2)
    rw [hw₁, hw₂]
    exact ruleBoundary_of_up_down hs₁ (hw₁ ▸ hUp) (hEq ▸ hs₂) (hw₂ ▸ hDown) hTurn
  have hVisitNone : visitKindAt G bc (eraseLoopList ψ k k') k = none := by
    rw [visitKindAt_interior_eq_none_iff G bc hk0 (by omega),
      eraseLoopList_walkStep G bc ψ hkk' hk' hEq (by omega),
      eraseLoopList_walkStep G bc ψ hkk' hk' hEq (by omega)]
    have hPrev : (if k - 1 < k then k - 1 else if k - 1 = k then k' else k - 1 + (k' - k)) =
        k - 1 := by simp [show k - 1 < k by omega]
    have hCurr : (if k < k then k else if k = k then k' else k + (k' - k)) = k' := by
      simp
    rw [hPrev, hCurr]
    exact ToomStep.isUp_of_ruleBoundary hBoundaryStep
  refine ⟨hLenGe, fun h0 ↦ ?_, fun hL ↦ ?_, fun i hi ↦ ?_, ?_, ?_, fun i hi0 hi ↦ ?_, ?_⟩
  · rw [eraseLoopList_getElem ψ hkk' hk' h0]
    have hIdx0 : eraseLoopIdx k k' 0 = 0 := by simp [eraseLoopIdx]
    simp only [hIdx0]; exact hψ.head_eq (by omega)
  · rw [eraseLoopList_getElem ψ hkk' hk' hL]
    have hIdxL : eraseLoopIdx k k' ((eraseLoopList ψ k k').length - 1) = ψ.length - 1 := by
      simp only [eraseLoopIdx, show ¬ ((eraseLoopList ψ k k').length - 1 ≤ k) by omega, ↓reduceIte]
      omega
    simp only [hIdxL]; exact hψ.last_eq (by omega)
  · rw [eraseLoopList_getElem ψ hkk' hk' (by omega), eraseLoopList_getElem ψ hkk' hk' hi]
    by_cases hik : i < k
    · have h1 : eraseLoopIdx k k' i = i := by simp [eraseLoopIdx, show i ≤ k by omega]
      have h2 : eraseLoopIdx k k' (i + 1) = i + 1 := by simp [eraseLoopIdx, show i + 1 ≤ k by omega]
      simp only [h1, h2]; exact hψ.step_valid i (by omega)
    · by_cases heq : i = k
      · subst heq
        have h1 : eraseLoopIdx i k' i = i := by simp [eraseLoopIdx]
        have h2 : eraseLoopIdx i k' (i + 1) = k' + 1 := by
          simp only [eraseLoopIdx, show ¬ (i + 1 ≤ i) by omega, ↓reduceIte]
          omega
        simp only [h1, h2, hEq]; exact hψ.step_valid k' hk'
      · have h1 : eraseLoopIdx k k' i = i + (k' - k) := by
          simp [eraseLoopIdx, show ¬ (i ≤ k) by omega]
        have h2 : eraseLoopIdx k k' (i + 1) = i + (k' - k) + 1 := by
          simp only [eraseLoopIdx, show ¬ (i + 1 ≤ k) by omega, ↓reduceIte]
          omega
        simp only [h1, h2]; exact hψ.step_valid (i + (k' - k)) (by omega)
  · rw [eraseLoopList_walkStep G bc ψ hkk' hk' hEq (by omega)]
    simp only [hk0, ↓reduceIte]
    exact hψ.first_step
  · have hLast2 : (eraseLoopList ψ k k').length - 2 + 1 < (eraseLoopList ψ k k').length := by
      omega
    rw [eraseLoopList_walkStep G bc ψ hkk' hk' hEq hLast2]
    split_ifs with hlt heq
    · omega
    · have hk'Eq : k' = ψ.length - 2 := by omega
      rw [hk'Eq]; exact hψ.last_step
    · have hIdxEq : (eraseLoopList ψ k k').length - 2 + (k' - k) = ψ.length - 2 := by omega
      rw [hIdxEq]; exact hψ.last_step
  · by_cases hik : i < k
    · have hWs1 : walkStep G bc (eraseLoopList ψ k k') (i - 1) = walkStep G bc ψ (i - 1) := by
        rw [eraseLoopList_walkStep G bc ψ hkk' hk' hEq (by omega)]
        simp [show i - 1 < k by omega]
      have hWs2 : walkStep G bc (eraseLoopList ψ k k') i = walkStep G bc ψ i := by
        rw [eraseLoopList_walkStep G bc ψ hkk' hk' hEq hi]
        simp [hik]
      rw [eraseLoopList_getElem ψ hkk' hk' (by omega), hWs1, hWs2]
      have h1 : eraseLoopIdx k k' i = i := by simp [eraseLoopIdx, show i ≤ k by omega]
      simp only [h1]; exact hψ.rules i hi0 (by omega)
    · by_cases heq : i = k
      · subst heq
        have hMemB : (eraseLoopList ψ i k')[i]'(by omega) ∈ G.boundary := by
          rw [eraseLoopList_getElem ψ hkk' hk' (by omega)]
          have h1 : eraseLoopIdx i k' i = i := by simp [eraseLoopIdx]
          simp only [h1]; exact hBnd
        refine ⟨fun hInt ↦ absurd hMemB (G.not_mem_boundary_iff_mem_interior.mpr hInt), fun _ ↦ ?_⟩
        rw [eraseLoopList_walkStep G bc ψ hkk' hk' hEq (by omega),
          eraseLoopList_walkStep G bc ψ hkk' hk' hEq hi]
        simp only [show i - 1 < i by omega, ↓reduceIte, lt_irrefl i]
        exact hBoundaryStep
      · have hWs1 : walkStep G bc (eraseLoopList ψ k k') (i - 1) =
            walkStep G bc ψ (i + (k' - k) - 1) := by
          rw [eraseLoopList_walkStep G bc ψ hkk' hk' hEq (by omega)]
          split_ifs with hlt heq'
          · omega
          · have hIdxEq : i + (k' - k) - 1 = k' := by omega
            rw [hIdxEq]
          · have hIdxEq : i - 1 + (k' - k) = i + (k' - k) - 1 := by omega
            rw [hIdxEq]
        have hWs2 : walkStep G bc (eraseLoopList ψ k k') i =
            walkStep G bc ψ (i + (k' - k)) := by
          rw [eraseLoopList_walkStep G bc ψ hkk' hk' hEq hi]
          simp only [hik, heq, ↓reduceIte]
        rw [eraseLoopList_getElem ψ hkk' hk' (by omega), hWs1, hWs2]
        have h1 : eraseLoopIdx k k' i = i + (k' - k) := by
          simp [eraseLoopIdx, show ¬ (i ≤ k) by omega]
        simp only [h1]; exact hψ.rules (i + (k' - k)) (by omega) (by omega)
  · intro i j hi hj si sj hvi hvj hle hVertEq
    have hVisitCon : ∀ {p : ℕ} (hp : p < (eraseLoopList ψ k k').length) {sp : VisitKind},
        visitKindAt G bc (eraseLoopList ψ k k') p = some sp →
        p ≠ k ∧ visitKindAt G bc ψ (eraseLoopIdx k k' p) = some sp := by
      intro p hp sp hvp
      have hNe : p ≠ k := fun hpk ↦ by rw [hpk, hVisitNone] at hvp; cases hvp
      refine ⟨hNe, ?_⟩
      rw [← hvp]
      symm
      by_cases hp0 : p = 0
      · subst hp0
        have hIdx0 : eraseLoopIdx k k' 0 = 0 := by simp [eraseLoopIdx]
        simp only [hIdx0, visitKindAt_zero]
      · by_cases hpL : p + 1 = (eraseLoopList ψ k k').length
        · have hpEq : p = (eraseLoopList ψ k k').length - 1 := by omega
          have hIdxL : eraseLoopIdx k k' p = ψ.length - 1 := by
            simp only [eraseLoopIdx, show ¬ (p ≤ k) by omega, ↓reduceIte]
            omega
          nth_rw 1 [hpEq]
          rw [hIdxL, visitKindAt_last G bc (by omega), visitKindAt_last G bc (by omega)]
        · have hpLt : p + 1 < (eraseLoopList ψ k k').length := by omega
          refine visitKindAt_eq_of_step_eq
            (by dsimp [eraseLoopIdx]; split_ifs <;> omega)
            (by dsimp [eraseLoopIdx]; split_ifs <;> omega) ?_ ?_
          · rw [eraseLoopList_walkStep G bc ψ hkk' hk' hEq (by omega)]
            by_cases hpK : p < k
            · have h1 : eraseLoopIdx k k' p = p := by
                simp [eraseLoopIdx, show p ≤ k by omega]
              simp only [h1, show p - 1 < k by omega, ↓reduceIte]
            · have h1 : eraseLoopIdx k k' p = p + (k' - k) := by
                simp [eraseLoopIdx, show ¬ (p ≤ k) by omega]
              rw [h1]
              by_cases hpK1 : p - 1 = k
              · have hIdxEq : p + (k' - k) - 1 = k' := by omega
                simp only [hpK1, lt_irrefl k, ↓reduceIte, hIdxEq]
              · have hIdxEq : p - 1 + (k' - k) = p + (k' - k) - 1 := by omega
                simp only [show ¬ (p - 1 < k) by omega, hpK1, ↓reduceIte, hIdxEq]
          · rw [eraseLoopList_walkStep G bc ψ hkk' hk' hEq hpLt]
            by_cases hpK : p < k
            · have h1 : eraseLoopIdx k k' p = p := by
                simp [eraseLoopIdx, show p ≤ k by omega]
              simp only [h1, hpK, ↓reduceIte]
            · have h1 : eraseLoopIdx k k' p = p + (k' - k) := by
                simp [eraseLoopIdx, show ¬ (p ≤ k) by omega]
              simp only [h1, hpK, hNe, ↓reduceIte]
    obtain ⟨_, hviOrig⟩ := hVisitCon hi hvi
    obtain ⟨_, hvjOrig⟩ := hVisitCon hj hvj
    rw [eraseLoopList_getElem ψ hkk' hk' hi, eraseLoopList_getElem ψ hkk' hk' hj] at hVertEq
    have hOrigLe := hψ.visit_order (eraseLoopIdx_lt ψ hkk' hk' hi)
      (eraseLoopIdx_lt ψ hkk' hk' hj) hviOrig hvjOrig hle hVertEq
    by_contra hGt
    push Not at hGt
    exact absurd hOrigLe (not_le_of_gt (eraseLoopIdx_strictMono hGt))

private lemma exists_toomCycle_of_weakToomCycle_aux {V : Type*} {G : GameGraph V}
    {bc : V → ℕ × ℕ}
    (hSameTurn : ∀ {u₁ u₂ v : V}, v ∈ G.boundary →
      G.graph.Adj u₁ v → G.graph.Adj u₂ v → G.turn u₁ = G.turn u₂) :
    ∀ (n : ℕ) (ψ : List V), ψ.length = n → IsWeakToomCycle G bc ψ →
      ∃ ψ' : ToomCycle G bc, ∀ v ∈ ψ'.vertices, v ∈ G.boundary → v ∈ ψ := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro ψ hn hψ
    classical
    by_cases hPeak : ∀ {k m : ℕ}, 0 < k → ∀ (hk : k + 1 < ψ.length),
        0 < m → ∀ (hm : m + 1 < ψ.length),
        visitKindAt G bc ψ k = none → visitKindAt G bc ψ m = none →
        ψ[k]'(Nat.lt_of_succ_lt hk) = ψ[m]'(Nat.lt_of_succ_lt hm) → k = m
    · exact ⟨⟨ψ, ⟨hψ, hPeak⟩⟩, fun _ hv _ ↦ hv⟩
    · push Not at hPeak
      obtain ⟨k, m, hk0, hk, hm0, hm, hvk, hvm, hEq, hNe⟩ := hPeak
      rcases lt_or_gt_of_ne hNe with hkm | hmk
      · have hBnd : ψ[k]'(by omega) ∈ G.boundary :=
          ((hψ.visitKindAt_eq_none_iff_mem_boundary (by omega)).mp hvk).2.2
        have hWeak' := eraseLoopList_isWeakToomCycle hψ hSameTurn hk0 hkm hm hEq hBnd
        have hLen' := eraseLoopList_length ψ hkm hm
        obtain ⟨ψ', hSub'⟩ := ih (eraseLoopList ψ k m).length (by omega)
          (eraseLoopList ψ k m) rfl hWeak'
        refine ⟨ψ', fun v hv hvb ↦ ?_⟩
        have hv' := hSub' v hv hvb
        rw [eraseLoopList_def] at hv'
        rcases List.mem_append.mp hv' with hT | hD
        · exact List.take_subset (k + 1) ψ hT
        · exact List.drop_subset (m + 1) ψ hD
      · have hBnd : ψ[m]'(by omega) ∈ G.boundary :=
          ((hψ.visitKindAt_eq_none_iff_mem_boundary (by omega)).mp hvm).2.2
        have hWeak' := eraseLoopList_isWeakToomCycle hψ hSameTurn hm0 hmk hk hEq.symm hBnd
        have hLen' := eraseLoopList_length ψ hmk hk
        obtain ⟨ψ', hSub'⟩ := ih (eraseLoopList ψ m k).length (by omega)
          (eraseLoopList ψ m k) rfl hWeak'
        refine ⟨ψ', fun v hv hvb ↦ ?_⟩
        have hv' := hSub' v hv hvb
        rw [eraseLoopList_def] at hv'
        rcases List.mem_append.mp hv' with hT | hD
        · exact List.take_subset (m + 1) ψ hT
        · exact List.drop_subset (k + 1) ψ hD

/-- **Loop erasion** (`minmax.tex` L1105): turns any `IsWeakToomCycle` into a `ToomCycle` whose
visited boundary outcomes form a subset of those of the original walk. -/
theorem exists_toomCycle_of_weakToomCycle {V : Type*} {G : GameGraph V} {bc : V → ℕ × ℕ}
    (hSameTurn : ∀ {u₁ u₂ v : V}, v ∈ G.boundary →
      G.graph.Adj u₁ v → G.graph.Adj u₂ v → G.turn u₁ = G.turn u₂)
    {ψ : List V} (hψ : IsWeakToomCycle G bc ψ) :
    ∃ ψ' : ToomCycle G bc, ∀ v ∈ ψ'.vertices, v ∈ G.boundary → v ∈ ψ :=
  exists_toomCycle_of_weakToomCycle_aux hSameTurn ψ.length ψ rfl hψ

end LoopErasion

end Papers.arxiv_2409_02660
