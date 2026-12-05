module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Schreier-Aigner, "Growth diagram
   proofs for the Littlewood identities", arXiv:2404.04014, https://arxiv.org/abs/2404.04014,
   DOI: https://doi.org/10.5070/c66165695. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_04014.GrowthDiagrams
public import Papers.arxiv_2404_04014.TriangularInsertion

/-!
# Insertion Algorithm (Lemma 2.10), Traceability, Biwords, and Pieri Bijections

Formalization of the translation from local (dual) growth rules to insertion algorithms
(`insertMultiset`, `dualInsertSet`, Lemma 2.10 `lemma_2_9_insertion_algorithm`), traceability and
reverse traceability (`IsTraceable`, `IsReverseTraceable`, `IsDualTraceable`,
`IsDualReverseTraceable`, `rowGrowthRules_isTraceable`), the biword construction (`biwordOfMatrix`,
`insertMatrixViaColumns`, `insertMatrixViaColumns_eq_rskEquiv`, Example 2.11), and the
combinatorial Pieri and dual Pieri bijections (`pieriBijection`, `dualPieriBijection`) for Florian
Schreier-Aigner, *Growth diagram proofs for the Littlewood identities*, `arXiv:2404.04014v1`
(`Littlewood_revisited.tex`, Sections 2.3 and 2.4). All declarations
in this module rely only on standard Lean axioms.
-/

public section
open scoped BigOperators
namespace Papers.arxiv_2404_04014

/-! ### 1. `F`-Insertion of a Multiset and Dual `F*`-Insertion of a Set -/

private def botHoriz1G : YoungDiagram.HorizontalStripChain 1 ⊥ ⊥ :=
  ⟨fun _ ↦ ⊥, rfl, rfl, fun _ ↦ YoungDiagram.interlacedBy_iff.mpr fun _ ↦ ⟨by simp, le_rfl⟩⟩

private def botVert1G : YoungDiagram.VerticalStripChain 1 ⊥ ⊥ :=
  ⟨fun _ ↦ ⊥, rfl, rfl, fun _ ↦ YoungDiagram.isVerticalStrip_iff.mpr fun _ ↦ ⟨le_rfl, by simp⟩⟩

/-- 1-column `F`-growth diagram for inserting multiset `I` into `T`. -/
@[expose] noncomputable def insertMultisetGrid (F : LocalGrowthRules) {n : ℕ} {μ : YoungDiagram}
    (T : TauCeti.BoundedSSYT n μ) (I : Multiset (Fin n)) :
    Fin (n + 1) → Fin 2 → YoungDiagram :=
  fillSkewGrowth F (fun i _ ↦ I.count i) (ssytToChain T)
    ⟨fun _ ↦ ⊥, rfl, rfl, fun _ ↦ YoungDiagram.interlacedBy_iff.mpr fun _ ↦ ⟨by simp, le_rfl⟩⟩

/-- `F`-insertion `T ←_F I` of a multiset `I : Multiset (Fin n)` into an SSYT `T`. -/
@[expose] noncomputable def insertMultiset (F : LocalGrowthRules) {n : ℕ} {μ : YoungDiagram}
    (T : TauCeti.BoundedSSYT n μ) (I : Multiset (Fin n)) :
    Σ ν : {ν // ν.InterlacedBy μ}, TauCeti.BoundedSSYT n ν.1 :=
  let Λ := insertMultisetGrid F T I
  let hsp := fillSkewGrowth_spec F (fun i _ ↦ I.count i) (ssytToChain T)
    ⟨fun _ ↦ ⊥, rfl, rfl, fun _ ↦ YoungDiagram.interlacedBy_iff.mpr fun _ ↦ ⟨by simp, le_rfl⟩⟩
  have hG := (isSkewGrowth_def _ _ _ _).mp ((isGrowthDiagram_def _ _ _).mp hsp.1).1
  ⟨⟨Λ (Fin.last n) (Fin.last 1), by
      have hH : (Λ (Fin.last n) (Fin.last 1)).InterlacedBy (Λ (Fin.last n) 0) :=
        hG.2.2.2.1 (Fin.last n) 0
      dsimp only [Λ, insertMultisetGrid] at hH
      rw [hsp.2.1 (Fin.last n), (ssytToChain T).2.2.1] at hH; exact hH⟩,
    chainToSSYT ⟨fun r ↦ Λ r (Fin.last 1), hsp.2.2 (Fin.last 1), rfl,
      fun r ↦ hG.2.2.1 r (Fin.last 1)⟩⟩

/-- `F`-insertion of a single entry `a : Fin n` into `T`. -/
@[expose] noncomputable def insertSingle (F : LocalGrowthRules) {n : ℕ} {μ : YoungDiagram}
    (T : TauCeti.BoundedSSYT n μ) (a : Fin n) :
    Σ ν : {ν // ν.InterlacedBy μ}, TauCeti.BoundedSSYT n ν.1 :=
  insertMultiset F T {a}

/-- 1-column dual `F*`-growth diagram for inserting a set `S : Finset (Fin n)` into `T`. -/
@[expose] noncomputable def dualInsertSetGrid (Fstar : LocalDualGrowthRules) {n : ℕ}
    {μ : YoungDiagram} (T : TauCeti.BoundedSSYT n μ) (S : Finset (Fin n)) :
    Fin (n + 1) → Fin 2 → YoungDiagram :=
  fillSkewDualGrowth Fstar (fun i _ ↦ if i ∈ S then 1 else 0)
    (fun i _ ↦ by split_ifs <;> omega) (ssytToChain T)
    ⟨fun _ ↦ ⊥, rfl, rfl, fun _ ↦ YoungDiagram.isVerticalStrip_iff.mpr fun _ ↦ ⟨le_rfl, by simp⟩⟩

/-- Dual `F*`-insertion `T ←_{F*} S` of a set `S : Finset (Fin n)` into an SSYT `T`. -/
@[expose] noncomputable def dualInsertSet (Fstar : LocalDualGrowthRules) {n : ℕ} {μ : YoungDiagram}
    (T : TauCeti.BoundedSSYT n μ) (S : Finset (Fin n)) :
    Σ ν : {ν // ν.IsVerticalStrip μ}, TauCeti.BoundedSSYT n ν.1 :=
  let Λ := dualInsertSetGrid Fstar T S
  let hsp := fillSkewDualGrowth_spec Fstar (fun i _ ↦ if i ∈ S then 1 else 0)
    (fun i _ ↦ by split_ifs <;> omega) (ssytToChain T)
    ⟨fun _ ↦ ⊥, rfl, rfl, fun _ ↦ YoungDiagram.isVerticalStrip_iff.mpr fun _ ↦ ⟨le_rfl, by simp⟩⟩
  have hG := (isSkewDualGrowth_def _ _ _ _).mp ((isDualGrowthDiagram_def _ _ _).mp hsp.1).1
  ⟨⟨Λ (Fin.last n) (Fin.last 1), by
      have hH : (Λ (Fin.last n) (Fin.last 1)).IsVerticalStrip (Λ (Fin.last n) 0) :=
        hG.2.2.2.2.1 (Fin.last n) 0
      dsimp only [Λ, dualInsertSetGrid] at hH
      rw [hsp.2.1 (Fin.last n), (ssytToChain T).2.2.1] at hH; exact hH⟩,
    chainToSSYT ⟨fun r ↦ Λ r (Fin.last 1), hsp.2.2 (Fin.last 1), rfl,
      fun r ↦ hG.2.2.2.1 r (Fin.last 1)⟩⟩

/-- Dual `F*`-insertion of a single entry `a : Fin n` into `T`. -/
@[expose] noncomputable def dualInsertSingle (Fstar : LocalDualGrowthRules) {n : ℕ}
    {μ : YoungDiagram} (T : TauCeti.BoundedSSYT n μ) (a : Fin n) :
    Σ ν : {ν // ν.IsVerticalStrip μ}, TauCeti.BoundedSSYT n ν.1 :=
  dualInsertSet Fstar T {a}

/-! ### 2. Lemma 2.10: Iterative Insertion Algorithm (`L1058–1068`) -/

/-- Partial state of the Lemma 2.10 iterative insertion algorithm after processing entries `< m`:
a cell filling `tab : ℕ → ℕ → ℕ`, the current filled shape `rho = T̂^{(m)}`, and the remaining
insertion multiset `rem : Multiset (Fin n)`. -/
structure InsertionAlgoState (n : ℕ) where
  /-- Current partial cell filling `(r, c) ↦ entry`. -/
  tab : ℕ → ℕ → ℕ
  /-- Current filled Young diagram shape `T̂^{(m)}`. -/
  rho : YoungDiagram
  /-- Remaining multiset of entries still to be inserted. -/
  rem : Multiset (Fin n)

/-- Initial state before processing any entry: tableau `T`, `rho = ⊥`, insertion set `I`. -/
def InsertionAlgoState.init {n : ℕ} {μ : YoungDiagram} (T : TauCeti.BoundedSSYT n μ)
    (I : Multiset (Fin n)) : InsertionAlgoState n where
  tab := fun r c ↦ T.1 r c
  rho := ⊥
  rem := I

/-- Single step `i : Fin n` of the Lemma 2.10 insertion algorithm: with `k = rem.count i`,
`μ_i = T^{(i)}`, `lam_i = T^{(i+1)}`, and `rho = st.rho`, compute `ν = F_{lam_i, rho, k}(μ_i)`,
place entry `i` into every cell of `C = ν \ (lam_i ∪ rho)`, remove all `i`'s from `rem`, and add
all entries of `T` bumped from cells in `C ∩ μ` to `rem`. -/
noncomputable def insertAlgoStep (F : LocalGrowthRules) {n : ℕ} {μ : YoungDiagram}
    (T : TauCeti.BoundedSSYT n μ) (i : Fin n) (st : InsertionAlgoState n) :
    InsertionAlgoState n :=
  let cT := ssytToChain T
  let μi := cT.1 i.castSucc
  let lami := cT.1 i.succ
  let rho := st.rho
  let k := st.rem.count i
  let ν := if h : μi ∈ downSetUpTo lami rho k then (F.rule lami rho k ⟨μi, h⟩).1 else lami ⊔ rho
  let C := ν.cells \ (lami ⊔ rho).cells
  let bumped : Multiset (Fin n) :=
    (C ∩ μ.cells).val.pmap (fun p hp ↦ ⟨T.1 p.1 p.2,
      TauCeti.BoundedSSYT.entry_lt T ((YoungDiagram.mem_cells _).mp (Finset.mem_inter.mp hp).2)⟩)
      (fun _ hp ↦ hp)
  { tab := fun r c ↦ if (r, c) ∈ C then i.1 else st.tab r c
    rho := ν
    rem := st.rem.filter (· ≠ i) + bumped }

/-- Run the Lemma 2.10 insertion algorithm through stages `0, 1, ..., m`. -/
noncomputable def insertAlgoRun (F : LocalGrowthRules) {n : ℕ} {μ : YoungDiagram}
    (T : TauCeti.BoundedSSYT n μ) (I : Multiset (Fin n)) :
    (m : ℕ) → m ≤ n → InsertionAlgoState n
  | 0, _ => InsertionAlgoState.init T I
  | m + 1, hm => insertAlgoStep F T ⟨m, hm⟩ (insertAlgoRun F T I m (Nat.le_of_succ_le hm))

private theorem ssytToChain_mem_iff {n : ℕ} {μ : YoungDiagram} (T : TauCeti.BoundedSSYT n μ)
    (m : Fin (n + 1)) (p : ℕ × ℕ) :
    p ∈ (ssytToChain T).1 m ↔ p ∈ μ ∧ T.1 p.1 p.2 < m.1 := by
  rw [ssytToChain_def, YoungDiagram.mem_horizontalChainEquivBoundedSkewSSYT_symm_apply]
  simp [TauCeti.BoundedSkewSSYT.botEquiv_symm_apply, YoungDiagram.notMem_bot]

private theorem lemma_2_9_invariant (F : LocalGrowthRules) {n : ℕ} {μ : YoungDiagram}
    (T : TauCeti.BoundedSSYT n μ) (I : Multiset (Fin n)) :
    let Λ := insertMultisetGrid F T I
    let That := (insertMultiset F T I).2
    ∀ (m : ℕ) (hm : m ≤ n),
      let st := insertAlgoRun F T I m hm
      let mF : Fin (n + 1) := ⟨m, Nat.lt_succ_of_le hm⟩
      st.rho = Λ mF (Fin.last 1) ∧
      (∀ p : ℕ × ℕ, st.tab p.1 p.2 =
        if p ∈ Λ mF (Fin.last 1) then That.1 p.1 p.2 else T.1 p.1 p.2) ∧
      (∀ j : Fin n, st.rem.count j =
        if m ≤ j.1 then I.count j +
          ((Λ mF (Fin.last 1)).cells.filter fun p ↦ p ∈ μ.cells ∧ T.1 p.1 p.2 = j.1).card
        else 0) := by
  intro Λ That m hm
  have hsp := fillSkewGrowth_spec F (fun i _ ↦ I.count i) (ssytToChain T) botHoriz1G
  have hG := (isGrowthDiagram_def _ _ _).mp hsp.1
  have hsk := (isSkewGrowth_def _ _ _ _).mp hG.1
  induction m with
  | zero =>
    have h0 : Λ 0 (Fin.last 1) = ⊥ := hsp.2.2 (Fin.last 1)
    refine ⟨?_, fun p ↦ ?_, fun j ↦ ?_⟩
    · rw [show (⟨0, Nat.lt_succ_of_le hm⟩ : Fin (n + 1)) = 0 from rfl, h0]; rfl
    · rw [show (⟨0, Nat.lt_succ_of_le hm⟩ : Fin (n + 1)) = 0 from rfl, h0]
      simp [insertAlgoRun, InsertionAlgoState.init]
    · rw [show (⟨0, Nat.lt_succ_of_le hm⟩ : Fin (n + 1)) = 0 from rfl, h0]
      simp [insertAlgoRun, InsertionAlgoState.init]
  | succ m ih =>
    obtain ⟨hrho, htab, hrem⟩ := ih (Nat.le_of_succ_le hm)
    let i : Fin n := ⟨m, hm⟩
    let st := insertAlgoRun F T I m (Nat.le_of_succ_le hm)
    have hic : (⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩ : Fin (n + 1)) = i.castSucc := rfl
    have his : (⟨m + 1, Nat.lt_succ_of_le hm⟩ : Fin (n + 1)) = i.succ := rfl
    rw [hic] at hrho htab hrem
    have hL0 : Λ i.castSucc 0 = (ssytToChain T).1 i.castSucc := hsp.2.1 i.castSucc
    have hL1 : Λ i.succ 0 = (ssytToChain T).1 i.succ := hsp.2.1 i.succ
    have hsq := hG.2 i 0
    change IsLocalGrowthSquare F (Λ i.castSucc 0) (Λ i.castSucc (Fin.last 1))
      (Λ i.succ 0) (Λ i.succ (Fin.last 1)) (I.count i) at hsq
    rw [isLocalGrowthSquare_def, hL0, hL1] at hsq
    obtain ⟨hmem_sq, hν_sq⟩ := hsq
    -- Check that st.rem.count i = ((lami ⊓ rho).card - μi.card) + I.count i
    have hfilt_eq :
        ((Λ i.castSucc (Fin.last 1)).cells.filter fun p ↦ p ∈ μ.cells ∧ T.1 p.1 p.2 = i.1) =
          (((ssytToChain T).1 i.succ ⊓ Λ i.castSucc (Fin.last 1)).cells \
            ((ssytToChain T).1 i.castSucc).cells) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_inf,
        ssytToChain_mem_iff, Fin.val_succ, Fin.val_castSucc]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨⟨⟨h2, by omega⟩, h1⟩, fun h ↦ by omega⟩
      · rintro ⟨⟨⟨h2, hlt⟩, h1⟩, hnot⟩
        refine ⟨h1, h2, ?_⟩
        by_contra hne; exact hnot ⟨h2, by omega⟩
    have hsub_inf : ((ssytToChain T).1 i.castSucc).cells ⊆
        ((ssytToChain T).1 i.succ ⊓ Λ i.castSucc (Fin.last 1)).cells := by
      have h1 : (ssytToChain T).1 i.castSucc ≤ (ssytToChain T).1 i.succ :=
        ((ssytToChain T).2.2.2 i).le
      have h2 : (ssytToChain T).1 i.castSucc ≤ Λ i.castSucc (Fin.last 1) := by
        rw [← hL0]; exact (hsk.2.2.2.1 i.castSucc 0).le
      exact YoungDiagram.cells_subset_iff.mpr (le_inf h1 h2)
    have hrem_i : st.rem.count i =
        (((ssytToChain T).1 i.succ ⊓ st.rho).card - ((ssytToChain T).1 i.castSucc).card) +
          I.count i := by
      rw [hrem i, ite_eq_left le_rfl, hrho, hfilt_eq, Finset.card_sdiff_of_subset hsub_inf,
        add_comm]
    have hmem_st : (ssytToChain T).1 i.castSucc ∈
        downSetUpTo ((ssytToChain T).1 i.succ) st.rho (st.rem.count i) := by
      rw [hrem_i, hrho]; exact hmem_sq
    have hν_eq : (insertAlgoStep F T i st).rho = Λ i.succ (Fin.last 1) := by
      dsimp only [insertAlgoStep]; rw [dite_eq_left hmem_st]
      have hcongr : ∀ {r₁ r₂ : YoungDiagram} (hr : r₁ = r₂) {k₁ k₂ : ℕ} (hk : k₁ = k₂)
          (h1 : (ssytToChain T).1 i.castSucc ∈ downSetUpTo ((ssytToChain T).1 i.succ) r₁ k₁)
          (h2 : (ssytToChain T).1 i.castSucc ∈ downSetUpTo ((ssytToChain T).1 i.succ) r₂ k₂),
          (F.rule ((ssytToChain T).1 i.succ) r₁ k₁ ⟨_, h1⟩).1 =
          (F.rule ((ssytToChain T).1 i.succ) r₂ k₂ ⟨_, h2⟩).1 := by
        rintro _ _ rfl _ _ rfl _ _; rfl
      exact (hcongr hrho (by rw [hrem_i, hrho]) hmem_st hmem_sq).trans hν_sq.symm
    have hThat_apply : ∀ (p : ℕ × ℕ), p ∈ Λ i.succ (Fin.last 1) →
        p ∉ Λ i.castSucc (Fin.last 1) → That.1 p.1 p.2 = i.1 := by
      intro p hp1 hp0
      have hThat_mem : ∀ k : Fin (n + 1), p ∈ Λ k (Fin.last 1) ↔
          p ∈ Λ (Fin.last n) (Fin.last 1) ∧ That.1 p.1 p.2 < k.1 := fun k ↦ by
        have hch := ssytToChain_mem_iff That k p
        have hchain_eq : (ssytToChain That).1 k = Λ k (Fin.last 1) := by
          dsimp only [That, insertMultiset]
          rw [ssytToChain_chainToSSYT]
        rwa [hchain_eq] at hch
      have hlt : That.1 p.1 p.2 < m + 1 := ((hThat_mem i.succ).mp hp1).2
      have hge : m ≤ That.1 p.1 p.2 := by
        by_contra h
        have hlt_c : That.1 p.1 p.2 < i.castSucc.1 := by simp only [i, Fin.val_castSucc]; omega
        exact hp0 ((hThat_mem i.castSucc).mpr ⟨((hThat_mem i.succ).mp hp1).1, hlt_c⟩)
      dsimp only [i]; omega
    have hmono_V : Λ i.castSucc (Fin.last 1) ≤ Λ i.succ (Fin.last 1) :=
      (hsk.2.2.1 i (Fin.last 1)).le
    have hmono_H : (ssytToChain T).1 i.succ ≤ Λ i.succ (Fin.last 1) := by
      rw [← hL1]; exact (hsk.2.2.2.1 i.succ 0).le
    rw [his]
    refine ⟨hν_eq, fun ⟨r, c⟩ ↦ ?_, fun j ↦ ?_⟩
    · dsimp only [insertAlgoRun, insertAlgoStep]
      rw [dite_eq_left hmem_st]
      have hν_eq' : (F.rule ((ssytToChain T).1 i.succ) st.rho (st.rem.count i) ⟨_, hmem_st⟩).1 =
          Λ i.succ (Fin.last 1) := by
        have := hν_eq; dsimp only [insertAlgoStep] at this; rwa [dite_eq_left hmem_st] at this
      rw [hν_eq', hrho]
      change (if (r, c) ∈ (Λ i.succ (Fin.last 1)).cells \
          ((ssytToChain T).1 i.succ ⊔ Λ i.castSucc (Fin.last 1)).cells then i.1
        else st.tab r c) = _
      by_cases hC : (r, c) ∈ (Λ i.succ (Fin.last 1)).cells \
          ((ssytToChain T).1 i.succ ⊔ Λ i.castSucc (Fin.last 1)).cells
      · rw [ite_eq_left hC]
        simp only [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_sup, not_or] at hC
        rw [ite_eq_left hC.1, hThat_apply (r, c) hC.1 hC.2.2]
      · rw [ite_eq_right hC, htab (r, c)]
        by_cases hp1 : (r, c) ∈ Λ i.succ (Fin.last 1)
        · rw [ite_eq_left hp1]
          by_cases hp0 : (r, c) ∈ Λ i.castSucc (Fin.last 1)
          · rw [ite_eq_left hp0]
          · rw [ite_eq_right hp0]
            have hlam_p : (r, c) ∈ (ssytToChain T).1 i.succ := by
              by_contra hn
              exact hC (Finset.mem_sdiff.mpr ⟨(YoungDiagram.mem_cells _).mpr hp1, by
                rw [YoungDiagram.mem_cells, YoungDiagram.mem_sup]; tauto⟩)
            have hnot_μ : (r, c) ∉ (ssytToChain T).1 i.castSucc := fun hm' ↦ hp0 <| by
              have hle : (ssytToChain T).1 i.castSucc ≤ Λ i.castSucc (Fin.last 1) := by
                rw [← hL0]; exact (hsk.2.2.2.1 i.castSucc 0).le
              exact hle hm'
            have hlt1 := (ssytToChain_mem_iff T i.succ (r, c)).mp hlam_p
            have hge0 : m ≤ T.1 r c := by
              by_contra h
              exact hnot_μ ((ssytToChain_mem_iff T i.castSucc (r, c)).mpr
                ⟨hlt1.1, by simp only [i, Fin.val_castSucc]; omega⟩)
            rw [hThat_apply (r, c) hp1 hp0]; simp only [i, Fin.val_succ] at hlt1 ⊢; omega
        · rw [ite_eq_right hp1, ite_eq_right (fun hp0 ↦ hp1 (hmono_V hp0))]
    · dsimp only [insertAlgoRun, insertAlgoStep]
      rw [Multiset.count_add, Multiset.count_filter]
      have hpmap_m : ∀ (m : Multiset (ℕ × ℕ)) (P : ℕ × ℕ → Prop)
          (hμ : ∀ p, P p → p ∈ μ.cells) (hP : ∀ p ∈ m, P p),
          (m.pmap (fun p hp ↦ (⟨T.1 p.1 p.2,
            TauCeti.BoundedSSYT.entry_lt T ((YoungDiagram.mem_cells _).mp (hμ p hp))⟩ : Fin n))
            hP).count j = (m.filter fun p ↦ T.1 p.1 p.2 = j.1).card := by
        intro m P hμ hP; induction m using Multiset.induction_on with
        | empty => simp
        | @cons a m ihm =>
          simp only [Multiset.pmap_cons, Multiset.count_cons, Multiset.filter_cons]
          by_cases hTa : T.1 a.1 a.2 = j.1
          · rw [ite_eq_left (Fin.ext hTa).symm, ite_eq_left hTa, Multiset.card_add,
              Multiset.card_singleton, add_comm 1 _]
            exact congrArg (· + 1) (ihm fun p hp ↦ hP p (Multiset.mem_cons_of_mem hp))
          · rw [ite_eq_right (fun h ↦ hTa (congrArg Fin.val h).symm), ite_eq_right hTa,
              add_zero, zero_add]
            exact ihm fun p hp ↦ hP p (Multiset.mem_cons_of_mem hp)
      have hpmap : ∀ (s : Finset (ℕ × ℕ)) (hs : ∀ p ∈ s, p ∈ μ.cells),
          (s.val.pmap (fun p hp ↦ (⟨T.1 p.1 p.2,
            TauCeti.BoundedSSYT.entry_lt T ((YoungDiagram.mem_cells _).mp (hs p hp))⟩ : Fin n))
            (fun _ hp ↦ hp)).count j = (s.filter fun p ↦ T.1 p.1 p.2 = j.1).card :=
        fun s hs ↦ (hpmap_m s.val (fun p ↦ p ∈ s) hs (fun _ hp ↦ hp)).trans
          (by rw [← Finset.filter_val, ← Finset.card_def])
      rw [hpmap _ (fun _ hp ↦ (Finset.mem_inter.mp hp).2)]
      have hν_step : (if h : (ssytToChain T).1 i.castSucc ∈
            downSetUpTo ((ssytToChain T).1 i.succ) st.rho (st.rem.count i) then
          (F.rule ((ssytToChain T).1 i.succ) st.rho (st.rem.count i) ⟨_, h⟩).1
        else (ssytToChain T).1 i.succ ⊔ st.rho) = Λ i.succ (Fin.last 1) := by
        rw [dite_eq_left hmem_st]
        have := hν_eq; dsimp only [insertAlgoStep] at this; rwa [dite_eq_left hmem_st] at this
      change (if j ≠ i then st.rem.count j else 0) + _ = _
      rw [hν_step, hrho]
      set C := (Λ i.succ (Fin.last 1)).cells \
        ((ssytToChain T).1 i.succ ⊔ Λ i.castSucc (Fin.last 1)).cells
      by_cases hjm : m + 1 ≤ j.1
      · have hne : j ≠ i := fun h ↦ by have := congrArg Fin.val h; dsimp [i] at this; omega
        rw [ite_eq_left hne, ite_eq_left hjm, hrem j, ite_eq_left (by omega)]
        have hdisj : Disjoint
            ((Λ i.castSucc (Fin.last 1)).cells.filter fun p ↦ p ∈ μ.cells ∧ T.1 p.1 p.2 = j.1)
            ((C ∩ μ.cells).filter fun p ↦ T.1 p.1 p.2 = j.1) := by
          rw [Finset.disjoint_left]; intro p hp1 hp2
          have h1 := (Finset.mem_filter.mp hp1).1
          have h2 := (Finset.mem_inter.mp (Finset.mem_filter.mp hp2).1).1
          simp only [C, Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_sup,
            not_or] at h2
          exact h2.2.2 ((YoungDiagram.mem_cells _).mp h1)
        have hunion :
            ((Λ i.castSucc (Fin.last 1)).cells.filter fun p ↦ p ∈ μ.cells ∧ T.1 p.1 p.2 = j.1) ∪
              ((C ∩ μ.cells).filter fun p ↦ T.1 p.1 p.2 = j.1) =
            ((Λ i.succ (Fin.last 1)).cells.filter fun p ↦ p ∈ μ.cells ∧ T.1 p.1 p.2 = j.1) := by
          ext p
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_inter, C, Finset.mem_sdiff,
            YoungDiagram.mem_cells, YoungDiagram.mem_sup, not_or, ssytToChain_mem_iff,
            Fin.val_succ]
          constructor
          · rintro (⟨h1, h2, h3⟩ | ⟨⟨⟨h1, _⟩, h2⟩, h3⟩)
            · exact ⟨hmono_V h1, h2, h3⟩
            · exact ⟨h1, h2, h3⟩
          · rintro ⟨h1, h2, h3⟩
            by_cases hp0 : p ∈ Λ i.castSucc (Fin.last 1)
            · exact Or.inl ⟨hp0, h2, h3⟩
            · exact Or.inr ⟨⟨⟨h1, fun ⟨_, hlt⟩ ↦ by
                simp only [i] at hlt; omega, hp0⟩, h2⟩, h3⟩
        rw [add_assoc, ← Finset.card_union_of_disjoint hdisj, hunion]
      · rw [ite_eq_right hjm]
        have h1 : (if j ≠ i then st.rem.count j else 0) = 0 := by
          by_cases hji : j = i
          · simp [hji]
          · rw [ite_eq_left hji, hrem j, ite_eq_right (by
              have : j.1 ≠ m := fun h ↦ hji (Fin.ext h); omega)]
        have h2 : ((C ∩ μ.cells).filter fun p ↦ T.1 p.1 p.2 = j.1) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]; intro p hp
          obtain ⟨hp1, hTj⟩ := Finset.mem_filter.mp hp
          obtain ⟨hC, hμp⟩ := Finset.mem_inter.mp hp1
          simp only [C, Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_sup,
            not_or] at hC
          exact hC.2.1 ((ssytToChain_mem_iff T i.succ p).mpr
            ⟨(YoungDiagram.mem_cells _).mp hμp, by simp only [i, Fin.val_succ]; omega⟩)
        rw [h1, h2, Finset.card_empty]

/-- **Lemma 2.10 (`\label{lem:insertion algorithm}`, `L1058–1068`)**: running the iterative
insertion algorithm `insertAlgoRun F T I n le_rfl` terminates with an empty insertion set `rem = 0`,
final shape `(insertMultiset F T I).1.1`, and exact tableau `(insertMultiset F T I).2`. -/
theorem lemma_2_9_insertion_algorithm (F : LocalGrowthRules) {n : ℕ} {μ : YoungDiagram}
    (T : TauCeti.BoundedSSYT n μ) (I : Multiset (Fin n)) :
    let st := insertAlgoRun F T I n le_rfl
    let res := insertMultiset F T I
    st.rho = res.1.1 ∧ st.rem = 0 ∧
      ∀ r c, (r, c) ∈ res.1.1 → st.tab r c = res.2.1 r c := by
  intro st res
  obtain ⟨hrho, htab, hrem⟩ := lemma_2_9_invariant F T I n le_rfl
  refine ⟨hrho, Multiset.ext.mpr fun j ↦ ?_, fun r c hrc ↦ ?_⟩
  · rw [hrem j, ite_eq_right (not_le.mpr j.isLt), Multiset.count_zero]
  · rw [htab (r, c), show (⟨n, Nat.lt_succ_of_le le_rfl⟩ : Fin (n + 1)) = Fin.last n from rfl]
    change (if (r, c) ∈ res.1.1 then res.2.1 r c else T.1 r c) = res.2.1 r c
    rw [ite_eq_left hrc]

/-! ### 3. Traceability, Reverse Traceability, and `rowGrowthRules_isTraceable` (`L1072–1083`) -/

/-- Sequential `F`-insertion of a list of entries from left to right. -/
@[expose] noncomputable def insertListSeq (F : LocalGrowthRules) {n : ℕ} :
    (Σ μ : YoungDiagram, TauCeti.BoundedSSYT n μ) → List (Fin n) →
      (Σ μ : YoungDiagram, TauCeti.BoundedSSYT n μ)
  | x, [] => x
  | ⟨_, T⟩, a :: l =>
      let next := insertSingle F T a
      insertListSeq F ⟨next.1.1, next.2⟩ l

/-- Sequential dual `F*`-insertion of a list of entries from left to right. -/
@[expose] noncomputable def dualInsertListSeq (Fstar : LocalDualGrowthRules) {n : ℕ} :
    (Σ μ : YoungDiagram, TauCeti.BoundedSSYT n μ) → List (Fin n) →
      (Σ μ : YoungDiagram, TauCeti.BoundedSSYT n μ)
  | x, [] => x
  | ⟨_, T⟩, a :: l =>
      let next := dualInsertSingle Fstar T a
      dualInsertListSeq Fstar ⟨next.1.1, next.2⟩ l

/-- `F` is traceable (`L1072`) if inserting a weakly increasing multiset `I` equals sequential
insertion of its elements in nondecreasing order. -/
@[expose] def IsTraceable (F : LocalGrowthRules) : Prop :=
  ∀ {n : ℕ} {μ : YoungDiagram} (T : TauCeti.BoundedSSYT n μ) (l : List (Fin n)),
    l.Pairwise (· ≤ ·) →
    (⟨(insertMultiset F T (↑l)).1.1, (insertMultiset F T (↑l)).2⟩ :
      Σ ν : YoungDiagram, TauCeti.BoundedSSYT n ν) = insertListSeq F ⟨μ, T⟩ l

/-- `F` is reverse traceable (`L1077`) if inserting `I` equals sequential insertion in
nonincreasing order. -/
@[expose] def IsReverseTraceable (F : LocalGrowthRules) : Prop :=
  ∀ {n : ℕ} {μ : YoungDiagram} (T : TauCeti.BoundedSSYT n μ) (l : List (Fin n)),
    l.Pairwise (· ≤ ·) →
    (⟨(insertMultiset F T (↑l)).1.1, (insertMultiset F T (↑l)).2⟩ :
      Σ ν : YoungDiagram, TauCeti.BoundedSSYT n ν) = insertListSeq F ⟨μ, T⟩ l.reverse

/-- `F*` is dual traceable (`L1072`) if dual insertion of a strictly increasing set `S` equals
sequential dual insertion in increasing order. -/
@[expose] def IsDualTraceable (Fstar : LocalDualGrowthRules) : Prop :=
  ∀ {n : ℕ} {μ : YoungDiagram} (T : TauCeti.BoundedSSYT n μ) (l : List (Fin n)),
    l.Pairwise (· < ·) →
    (⟨(dualInsertSet Fstar T l.toFinset).1.1, (dualInsertSet Fstar T l.toFinset).2⟩ :
      Σ ν : YoungDiagram, TauCeti.BoundedSSYT n ν) = dualInsertListSeq Fstar ⟨μ, T⟩ l

/-- `F*` is dual reverse traceable (`L1077`) if dual insertion of a strictly increasing set `S`
equals sequential dual insertion in decreasing order. -/
@[expose] def IsDualReverseTraceable (Fstar : LocalDualGrowthRules) : Prop :=
  ∀ {n : ℕ} {μ : YoungDiagram} (T : TauCeti.BoundedSSYT n μ) (l : List (Fin n)),
    l.Pairwise (· < ·) →
    (⟨(dualInsertSet Fstar T l.toFinset).1.1, (dualInsertSet Fstar T l.toFinset).2⟩ :
      Σ ν : YoungDiagram, TauCeti.BoundedSSYT n ν) = dualInsertListSeq Fstar ⟨μ, T⟩ l.reverse

-- 1-dimensional row operator powering `rowGrowthRules_isTraceable`
private def rowOpS {n : ℕ} (t : Fin (n + 1) → ℕ) (c : Fin n → ℕ) : Fin (n + 1) → ℕ :=
  Fin.induction 0 (fun i prev ↦ max (t i.succ) prev + c i)

private def rowOpB {n : ℕ} (t : Fin (n + 1) → ℕ) (c : Fin n → ℕ) (i : Fin n) : ℕ :=
  min (t i.succ) (rowOpS t c i.castSucc) - t i.castSucc

@[simp] private theorem rowOpS_zero {n : ℕ} (t : Fin (n + 1) → ℕ) (c : Fin n → ℕ) :
    rowOpS t c 0 = 0 := rfl

@[simp] private theorem rowOpS_succ {n : ℕ} (t : Fin (n + 1) → ℕ) (c : Fin n → ℕ) (i : Fin n) :
    rowOpS t c i.succ = max (t i.succ) (rowOpS t c i.castSucc) + c i := by
  simp [rowOpS]

private theorem rowOpS_zero_input {n : ℕ} {t : Fin (n + 1) → ℕ} (ht0 : t 0 = 0)
    (ht : Monotone t) :
    (∀ i, rowOpS t (fun _ ↦ 0) i = t i) ∧ (∀ i, rowOpB t (fun _ ↦ 0) i = 0) := by
  have hS : ∀ i, rowOpS t (fun _ ↦ 0) i = t i := fun i ↦ by
    induction i using Fin.induction with
    | zero => exact ht0.symm
    | succ i ih =>
      rw [rowOpS_succ, ih, add_zero, max_eq_left (ht (Fin.castSucc_lt_succ (i := i)).le)]
  refine ⟨hS, fun i ↦ ?_⟩
  rw [rowOpB, hS, min_eq_right (ht (Fin.castSucc_lt_succ (i := i)).le), Nat.sub_self]

private theorem rowOpS_ge {n : ℕ} {t : Fin (n + 1) → ℕ} (ht0 : t 0 = 0) (c : Fin n → ℕ) :
    ∀ i, t i ≤ rowOpS t c i := fun i ↦ by
  induction i using Fin.induction with
  | zero => simp [ht0]
  | succ i _ => rw [rowOpS_succ]; exact le_trans (le_max_left _ _) (Nat.le_add_right _ _)

private theorem rowOpS_mono {n : ℕ} (t : Fin (n + 1) → ℕ) (c : Fin n → ℕ) :
    Monotone (rowOpS t c) := by
  refine Fin.monotone_iff_le_succ.mpr fun i ↦ ?_
  rw [rowOpS_succ]; exact le_trans (le_max_right _ _) (Nat.le_add_right _ _)

private theorem rowOp_split_single {n : ℕ} {t : Fin (n + 1) → ℕ} (ht0 : t 0 = 0) (ht : Monotone t)
    (a : Fin n) (c' : Fin n → ℕ) (hc' : ∀ i : Fin n, i < a → c' i = 0) :
    let e : Fin n → ℕ := fun i ↦ if i = a then 1 else 0
    let s1 := rowOpS t e
    let b1 := rowOpB t e
    let s2 := rowOpS s1 c'
    let b2 := rowOpB s1 c'
    (∀ i, s2 i = rowOpS t (fun j ↦ e j + c' j) i) ∧
    (∀ i, b1 i + b2 i = rowOpB t (fun j ↦ e j + c' j) i) ∧
    ((∀ i, b1 i = 0) ∨ ∃ a' : Fin n, a < a' ∧
      (∀ i, b1 i = if i = a' then 1 else 0) ∧ (∀ i, i < a' → b2 i = 0)) := by
  intro e s1 b1 s2 b2
  -- Characterize s1 and b1 explicitly!
  have hs1_le : ∀ i : Fin (n + 1), i.1 ≤ a.1 → s1 i = t i := fun i hi ↦ by
    induction i using Fin.induction with
    | zero => exact ht0.symm
    | succ i ih =>
      have hia : i.1 < a.1 := by simp only [Fin.val_succ] at hi; omega
      have hne : i ≠ a := fun h ↦ by subst i; exact lt_irrefl _ hia
      rw [show s1 i.succ = max (t i.succ) (s1 i.castSucc) + e i from rowOpS_succ t e i,
        ih (by simp; omega), show e i = 0 from ite_eq_right hne, add_zero,
        max_eq_left (ht (Fin.castSucc_lt_succ (i := i)).le)]
  have hs1_succ_a : s1 a.succ = t a.succ + 1 := by
    rw [show s1 a.succ = max (t a.succ) (s1 a.castSucc) + e a from rowOpS_succ t e a,
      hs1_le a.castSucc le_rfl, show e a = 1 from ite_eq_left rfl,
      max_eq_left (ht (Fin.castSucc_lt_succ (i := a)).le)]
  -- Does there exist i > a with t i.succ > t i.castSucc?
  by_cases hex : ∃ i : Fin n, a < i ∧ t i.castSucc < t i.succ
  · classical
    let P := Finset.univ.filter fun i : Fin n ↦ a < i ∧ t i.castSucc < t i.succ
    have hPne : P.Nonempty := by
      obtain ⟨i, hi⟩ := hex; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    let a' := P.min' hPne
    have ha'_mem := Finset.mem_filter.mp (Finset.min'_mem P hPne)
    have ha_lt : a < a' := ha'_mem.2.1
    have ht_lt : t a'.castSucc < t a'.succ := ha'_mem.2.2
    have ht_flat : ∀ i : Fin n, a < i → i < a' → t i.succ = t i.castSucc := fun i h1 h2 ↦ by
      have hle := ht (Fin.castSucc_lt_succ (i := i)).le
      by_contra hne
      have hmem : i ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, by omega⟩
      exact not_lt.mpr (Finset.min'_le P i hmem) h2
    have hs1_mid : ∀ i : Fin (n + 1), a.1 < i.1 → i.1 ≤ a'.1 → s1 i = t i + 1 := fun i h1 h2 ↦ by
      induction i using Fin.induction with
      | zero => simp at h1
      | succ i ih =>
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h1) with heq | hgt
        · have hia : i = a := Fin.ext heq.symm; subst i; exact hs1_succ_a
        · have hia : a < i := hgt
          have hia' : i < a' := by simp only [Fin.val_succ] at h2; omega
          have hne : i ≠ a := hia.ne'
          rw [show s1 i.succ = max (t i.succ) (s1 i.castSucc) + e i from rowOpS_succ t e i,
            ih hgt (by simp; omega), ht_flat i hia hia', show e i = 0 from ite_eq_right hne,
            add_zero]
          omega
    have hs1_hi : ∀ i : Fin (n + 1), a'.1 < i.1 → s1 i = t i := fun i h1 ↦ by
      induction i using Fin.induction with
      | zero => simp at h1
      | succ i ih =>
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h1) with heq | hgt
        · have hia' : i = a' := Fin.ext heq.symm; subst i
          rw [show s1 a'.succ = max (t a'.succ) (s1 a'.castSucc) + e a' from rowOpS_succ t e a',
            hs1_mid a'.castSucc ha_lt le_rfl, show e a' = 0 from ite_eq_right ha_lt.ne', add_zero]
          omega
        · have hne : i ≠ a := fun h ↦ by subst i; exact lt_asymm ha_lt hgt
          rw [show s1 i.succ = max (t i.succ) (s1 i.castSucc) + e i from rowOpS_succ t e i,
            ih hgt, show e i = 0 from ite_eq_right hne, add_zero,
            max_eq_left (ht (Fin.castSucc_lt_succ (i := i)).le)]
    have hb1_eq : ∀ i : Fin n, b1 i = if i = a' then 1 else 0 := fun i ↦ by
      dsimp only [b1, rowOpB]
      change min (t i.succ) (s1 i.castSucc) - t i.castSucc = if i = a' then 1 else 0
      by_cases hi : i.1 ≤ a.1
      · rw [hs1_le i.castSucc hi, min_eq_right (ht (Fin.castSucc_lt_succ (i := i)).le),
          Nat.sub_self, ite_eq_right (fun h ↦ by subst i; exact not_le.mpr ha_lt hi)]
      · by_cases hi' : i.1 < a'.1
        · rw [hs1_mid i.castSucc (by simp; omega) (by simp; omega),
            ht_flat i (Fin.lt_def.mpr (by omega)) hi',
            ite_eq_right (fun h ↦ by subst i; exact lt_irrefl _ hi')]
          omega
        · by_cases heq : i = a'
          · subst i; rw [hs1_mid a'.castSucc ha_lt le_rfl, ite_eq_left rfl]; omega
          · have hgt : a'.1 < i.1 := by
              have : i.1 ≠ a'.1 := fun h ↦ heq (Fin.ext h); omega
            rw [hs1_hi i.castSucc hgt, min_eq_right (ht (Fin.castSucc_lt_succ (i := i)).le),
              Nat.sub_self, ite_eq_right heq]
    have hs2_eq : ∀ i, s2 i = rowOpS t (fun j ↦ e j + c' j) i := fun i ↦ by
      induction i using Fin.induction with
      | zero => rfl
      | succ i ih =>
        rw [show s2 i.succ = max (s1 i.succ) (s2 i.castSucc) + c' i from rowOpS_succ s1 c' i,
          rowOpS_succ, ih]
        by_cases h1 : i.1 < a.1
        · have hne : i ≠ a := fun h ↦ by subst i; exact lt_irrefl _ h1
          rw [hs1_le i.succ (by simp; omega), show e i = 0 from ite_eq_right hne, zero_add]
        · by_cases h2 : i = a
          · subst i
            have hs_le : rowOpS t (fun j ↦ e j + c' j) a.castSucc = t a.castSucc := by
              have hzero : ∀ j : Fin (n + 1), j.1 ≤ a.1 →
                  rowOpS t (fun k ↦ e k + c' k) j = t j := fun j hj ↦ by
                induction j using Fin.induction with
                | zero => exact ht0.symm
                | succ j ihj =>
                  have hja : j < a := by simp only [Fin.val_succ] at hj; exact hj
                  rw [rowOpS_succ, ihj (by simp; omega), show e j = 0 from ite_eq_right hja.ne,
                    hc' j hja, add_zero, add_zero,
                    max_eq_left (ht (Fin.castSucc_lt_succ (i := j)).le)]
              exact hzero a.castSucc le_rfl
            rw [hs1_succ_a, hs_le, show e a = 1 from ite_eq_left rfl]
            have := ht (Fin.castSucc_lt_succ (i := a)).le; omega
          · have hgt_a : a < i := by
              have : i.1 ≠ a.1 := fun h ↦ h2 (Fin.ext h); exact Fin.lt_def.mpr (by omega)
            rw [show e i = 0 from ite_eq_right h2, zero_add]
            by_cases h3 : i < a'
            · have hs_ge : s1 i.castSucc ≤ s2 i.castSucc :=
                rowOpS_ge ((hs1_le 0 (Nat.zero_le _)).trans ht0) c' i.castSucc
              rw [ih] at hs_ge
              rw [hs1_mid i.succ (by simp; omega) (by simp; omega),
                ht_flat i hgt_a h3]
              rw [hs1_mid i.castSucc hgt_a (le_of_lt h3)] at hs_ge
              omega
            · rw [hs1_hi i.succ (by simp; omega)]
    have hb2_lt : ∀ i, i < a' → b2 i = 0 := fun i hi ↦ by
      dsimp only [b2, rowOpB]
      change min (s1 i.succ) (s2 i.castSucc) - s1 i.castSucc = 0
      by_cases h1 : i.1 ≤ a.1
      · have hs2_le : s2 i.castSucc = s1 i.castSucc := by
          have hzero : ∀ j : Fin (n + 1), j.1 ≤ a.1 → s2 j = s1 j := fun j hj ↦ by
            induction j using Fin.induction with
            | zero => exact ((hs1_le 0 (Nat.zero_le _)).trans ht0).symm
            | succ j ihj =>
              have hja : j < a := by simp only [Fin.val_succ] at hj; exact hj
              rw [show s2 j.succ = max (s1 j.succ) (s2 j.castSucc) + c' j from rowOpS_succ s1 c' j,
                ihj (by simp; omega), hc' j hja, add_zero,
                max_eq_left (rowOpS_mono t e (Fin.castSucc_lt_succ (i := j)).le)]
          exact hzero i.castSucc h1
        rw [hs2_le, min_eq_right (rowOpS_mono t e (Fin.castSucc_lt_succ (i := i)).le),
          Nat.sub_self]
      · have hgt_a : a < i := Fin.lt_def.mpr (by omega)
        rw [hs1_mid i.succ (by simp; omega) (by simp; omega),
          hs1_mid i.castSucc hgt_a (le_of_lt hi), ht_flat i hgt_a hi]
        have := rowOpS_ge ((hs1_le 0 (Nat.zero_le _)).trans ht0) c' i.castSucc
        rw [hs1_mid i.castSucc hgt_a (le_of_lt hi)] at this; omega
    refine ⟨hs2_eq, fun i ↦ ?_, Or.inr ⟨a', ha_lt, hb1_eq, hb2_lt⟩⟩
    rw [hb1_eq i]; dsimp only [b2, rowOpB]
    change (if i = a' then 1 else 0) + (min (s1 i.succ) (s2 i.castSucc) - s1 i.castSucc) = _
    rw [hs2_eq i.castSucc]
    by_cases h1 : i.1 ≤ a.1
    · rw [ite_eq_right (fun h ↦ by subst i; exact not_le.mpr ha_lt h1), zero_add,
        hs1_le i.castSucc h1]
      by_cases h2 : i = a
      · subst i; rw [hs1_succ_a]
        have hs_le : rowOpS t (fun j ↦ e j + c' j) a.castSucc = t a.castSucc := by
          rw [← hs2_eq]
          have hzero : ∀ j : Fin (n + 1), j.1 ≤ a.1 → s2 j = t j := fun j hj ↦ by
            induction j using Fin.induction with
            | zero => exact ht0.symm
            | succ j ihj =>
              have hja : j < a := by simp only [Fin.val_succ] at hj; exact hj
              rw [show s2 j.succ = max (s1 j.succ) (s2 j.castSucc) + c' j from rowOpS_succ s1 c' j,
                ihj (by simp; omega), hs1_le j.succ (by simp; omega), hc' j hja, add_zero,
                max_eq_left (ht (Fin.castSucc_lt_succ (i := j)).le)]
          exact hzero a.castSucc le_rfl
        rw [hs_le]; have := ht (Fin.castSucc_lt_succ (i := a)).le; omega
      · rw [hs1_le i.succ (by have : i.1 ≠ a.1 := fun h ↦ h2 (Fin.ext h); simp; omega)]
    · by_cases h2 : i < a'
      · have hgt_a : a < i := Fin.lt_def.mpr (by omega)
        rw [ite_eq_right h2.ne, zero_add, hs1_mid i.succ (by simp; omega) (by simp; omega),
          hs1_mid i.castSucc hgt_a (le_of_lt h2), ht_flat i hgt_a h2]
        have := rowOpS_ge ((hs1_le 0 (Nat.zero_le _)).trans ht0) c' i.castSucc
        change s1 i.castSucc ≤ s2 i.castSucc at this
        rw [hs2_eq, hs1_mid i.castSucc hgt_a (le_of_lt h2)] at this; omega
      · by_cases heq : i = a'
        · subst i; rw [ite_eq_left rfl, hs1_hi a'.succ (by simp), hs1_mid a'.castSucc ha_lt le_rfl]
          have := rowOpS_ge ((hs1_le 0 (Nat.zero_le _)).trans ht0) c' a'.castSucc
          change s1 a'.castSucc ≤ s2 a'.castSucc at this
          rw [hs2_eq, hs1_mid a'.castSucc ha_lt le_rfl] at this; omega
        · have hgt : a'.1 < i.1 := by
            have : i.1 ≠ a'.1 := fun h ↦ heq (Fin.ext h); omega
          rw [ite_eq_right heq, zero_add, hs1_hi i.succ (by simp; omega), hs1_hi i.castSucc hgt]
  · -- No i > a has t i.succ > t i.castSucc: b1 = 0 everywhere!
    have ht_flat : ∀ i : Fin n, a < i → t i.succ = t i.castSucc := fun i h1 ↦ by
      have hle := ht (Fin.castSucc_lt_succ (i := i)).le
      by_contra hne; exact hex ⟨i, h1, by omega⟩
    have hs1_gt : ∀ i : Fin (n + 1), a.1 < i.1 → s1 i = t i + 1 := fun i h1 ↦ by
      induction i using Fin.induction with
      | zero => simp at h1
      | succ i ih =>
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h1) with heq | hgt
        · have hia : i = a := Fin.ext heq.symm; subst i; exact hs1_succ_a
        · have hne : i ≠ a := (show a < i from hgt).ne'
          rw [show s1 i.succ = max (t i.succ) (s1 i.castSucc) + e i from rowOpS_succ t e i,
            ih hgt, ht_flat i hgt, show e i = 0 from ite_eq_right hne, add_zero]
          omega
    have hb1_zero : ∀ i : Fin n, b1 i = 0 := fun i ↦ by
      dsimp only [b1, rowOpB]
      change min (t i.succ) (s1 i.castSucc) - t i.castSucc = 0
      by_cases hi : i.1 ≤ a.1
      · rw [hs1_le i.castSucc hi, min_eq_right (ht (Fin.castSucc_lt_succ (i := i)).le),
          Nat.sub_self]
      · rw [hs1_gt i.castSucc (by simp; omega), ht_flat i (Fin.lt_def.mpr (by omega))]; omega
    have hs2_eq : ∀ i, s2 i = rowOpS t (fun j ↦ e j + c' j) i := fun i ↦ by
      induction i using Fin.induction with
      | zero => rfl
      | succ i ih =>
        rw [show s2 i.succ = max (s1 i.succ) (s2 i.castSucc) + c' i from rowOpS_succ s1 c' i,
          rowOpS_succ, ih]
        by_cases h1 : i.1 < a.1
        · rw [hs1_le i.succ (by simp; omega), show e i = 0 from ite_eq_right (by
            intro h; subst i; exact lt_irrefl _ h1), zero_add]
        · by_cases h2 : i = a
          · subst i
            have hs_le : rowOpS t (fun j ↦ e j + c' j) a.castSucc = t a.castSucc := by
              have hzero : ∀ j : Fin (n + 1), j.1 ≤ a.1 →
                  rowOpS t (fun k ↦ e k + c' k) j = t j := fun j hj ↦ by
                induction j using Fin.induction with
                | zero => exact ht0.symm
                | succ j ihj =>
                  have hja : j < a := by simp only [Fin.val_succ] at hj; exact hj
                  rw [rowOpS_succ, ihj (by simp; omega), show e j = 0 from ite_eq_right hja.ne,
                    hc' j hja, add_zero, add_zero,
                    max_eq_left (ht (Fin.castSucc_lt_succ (i := j)).le)]
              exact hzero a.castSucc le_rfl
            rw [hs1_succ_a, hs_le, show e a = 1 from ite_eq_left rfl]
            have := ht (Fin.castSucc_lt_succ (i := a)).le; omega
          · have hgt_a : a < i := by
              have : i.1 ≠ a.1 := fun h ↦ h2 (Fin.ext h); exact Fin.lt_def.mpr (by omega)
            rw [show e i = 0 from ite_eq_right h2, zero_add, hs1_gt i.succ (by simp; omega),
              ht_flat i hgt_a]
            have hs_ge := rowOpS_ge ((hs1_le 0 (Nat.zero_le _)).trans ht0) c' i.castSucc
            change s1 i.castSucc ≤ s2 i.castSucc at hs_ge
            rw [ih, hs1_gt i.castSucc hgt_a] at hs_ge; omega
    refine ⟨hs2_eq, fun i ↦ ?_, Or.inl hb1_zero⟩
    rw [hb1_zero i, zero_add]; dsimp only [b2, rowOpB]
    change min (s1 i.succ) (s2 i.castSucc) - s1 i.castSucc = _
    rw [hs2_eq i.castSucc]
    by_cases h1 : i.1 < a.1
    · rw [hs1_le i.succ (by simp; omega), hs1_le i.castSucc (by simp; omega)]
    · by_cases h2 : i = a
      · subst i; rw [hs1_succ_a, hs1_le a.castSucc le_rfl]
        have hs_le : rowOpS t (fun j ↦ e j + c' j) a.castSucc = t a.castSucc := by
          rw [← hs2_eq]
          have hzero : ∀ j : Fin (n + 1), j.1 ≤ a.1 → s2 j = t j := fun j hj ↦ by
            induction j using Fin.induction with
            | zero => exact ht0.symm
            | succ j ihj =>
              have hja : j < a := by simp only [Fin.val_succ] at hj; exact hj
              rw [show s2 j.succ = max (s1 j.succ) (s2 j.castSucc) + c' j from rowOpS_succ s1 c' j,
                ihj (by simp; omega), hs1_le j.succ (by simp; omega), hc' j hja, add_zero,
                max_eq_left (ht (Fin.castSucc_lt_succ (i := j)).le)]
          exact hzero a.castSucc le_rfl
        rw [hs_le]; have := ht (Fin.castSucc_lt_succ (i := a)).le; omega
      · have hgt_a : a < i := by
          have : i.1 ≠ a.1 := fun h ↦ h2 (Fin.ext h); exact Fin.lt_def.mpr (by omega)
        rw [hs1_gt i.succ (by simp; omega), hs1_gt i.castSucc hgt_a, ht_flat i hgt_a]
        have := rowOpS_ge ((hs1_le 0 (Nat.zero_le _)).trans ht0) c' i.castSucc
        change s1 i.castSucc ≤ s2 i.castSucc at this
        rw [hs2_eq, hs1_gt i.castSucc hgt_a] at this; omega

private def rowInput {n : ℕ} (T : Fin (n + 1) → YoungDiagram) (c : Fin n → ℕ) :
    ℕ → (Fin n → ℕ)
  | 0 => c
  | r + 1 => rowOpB (fun i ↦ (T i).rowLen r) (rowInput T c r)

private theorem rowLen_insertMultisetGrid_rowGrowthRules {n : ℕ} {μ : YoungDiagram}
    (T : TauCeti.BoundedSSYT n μ) (I : Multiset (Fin n)) (r : ℕ) (i : Fin (n + 1)) :
    (insertMultisetGrid rowGrowthRules T I i (Fin.last 1)).rowLen r =
      rowOpS (fun k ↦ ((ssytToChain T).1 k).rowLen r)
        (rowInput (ssytToChain T).1 (fun j ↦ I.count j) r) i := by
  have hsp := fillSkewGrowth_spec rowGrowthRules (fun j _ ↦ I.count j) (ssytToChain T) botHoriz1G
  have hG := (isGrowthDiagram_def _ _ _).mp hsp.1
  induction r generalizing i with
  | zero =>
    induction i using Fin.induction with
    | zero => dsimp only [insertMultisetGrid]; erw [hsp.2.2 (Fin.last 1)]; simp [botHoriz1G]
    | succ i ih =>
      have hsq := hG.2 i 0
      dsimp only [insertMultisetGrid] at hsp hG hsq
      rw [isLocalGrowthSquare_def, show (0 : Fin 1).castSucc = 0 from rfl,
        show (0 : Fin 1).succ = Fin.last 1 from rfl,
        hsp.2.1 i.castSucc, hsp.2.1 i.succ] at hsq
      obtain ⟨hmem, hν⟩ := hsq
      change (fillSkewGrowth rowGrowthRules (fun j _ ↦ I.count j)
        (ssytToChain T) botHoriz1G i.succ (Fin.last 1)).rowLen 0 = _
      have ih' : (fillSkewGrowth rowGrowthRules (fun j _ ↦ I.count j)
          (ssytToChain T) botHoriz1G i.castSucc (Fin.last 1)).rowLen 0 = _ := ih
      rw [hν, rowLen_rowGrowthRules_zero hmem, rowOpS_succ, ← ih']
      change max (((ssytToChain T).1 i.succ).rowLen 0) _ + (_ - _) = _
      have hle : ((ssytToChain T).1 i.castSucc).card ≤
          ((ssytToChain T).1 i.succ ⊓
            fillSkewGrowth rowGrowthRules (fun j _ ↦ I.count j)
              (ssytToChain T) botHoriz1G i.castSucc (Fin.last 1)).card :=
        Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr
          (le_inf ((ssytToChain T).2.2.2 i).le (by
            have hsk := (isSkewGrowth_def _ _ _ _).mp hG.1
            rw [← hsp.2.1 i.castSucc]; exact (hsk.2.2.2.1 i.castSucc 0).le)))
      have hsub : ((ssytToChain T).1 i.succ ⊓
          fillSkewGrowth rowGrowthRules (fun j _ ↦ I.count j)
            (ssytToChain T) botHoriz1G i.castSucc (Fin.last 1)).card -
          ((ssytToChain T).1 i.castSucc).card + I.count i -
          (((ssytToChain T).1 i.succ ⊓
          fillSkewGrowth rowGrowthRules (fun j _ ↦ I.count j)
            (ssytToChain T) botHoriz1G i.castSucc (Fin.last 1)).card -
          ((ssytToChain T).1 i.castSucc).card) = I.count i := Nat.add_sub_cancel_left _ _
      rw [hsub]; rfl
  | succ r ihr =>
    induction i using Fin.induction with
    | zero => dsimp only [insertMultisetGrid]; erw [hsp.2.2 (Fin.last 1)]; simp [botHoriz1G]
    | succ i ih =>
      have hsq := hG.2 i 0
      dsimp only [insertMultisetGrid] at hsp hG hsq
      rw [isLocalGrowthSquare_def, show (0 : Fin 1).castSucc = 0 from rfl,
        show (0 : Fin 1).succ = Fin.last 1 from rfl,
        hsp.2.1 i.castSucc, hsp.2.1 i.succ] at hsq
      obtain ⟨hmem, hν⟩ := hsq
      change (fillSkewGrowth rowGrowthRules (fun j _ ↦ I.count j)
        (ssytToChain T) botHoriz1G i.succ (Fin.last 1)).rowLen (r + 1) = _
      have ih' : (fillSkewGrowth rowGrowthRules (fun j _ ↦ I.count j)
          (ssytToChain T) botHoriz1G i.castSucc (Fin.last 1)).rowLen (r + 1) = _ := ih
      have ihr' : (fillSkewGrowth rowGrowthRules (fun j _ ↦ I.count j)
          (ssytToChain T) botHoriz1G i.castSucc (Fin.last 1)).rowLen r = _ := ihr i.castSucc
      rw [hν, rowLen_rowGrowthRules_succ hmem r, rowOpS_succ, ← ih', ihr']
      rfl

private theorem insertMultiset_rowGrowthRules_cons {n : ℕ} {μ : YoungDiagram}
    (T : TauCeti.BoundedSSYT n μ) (a : Fin n) (I : Multiset (Fin n))
    (hI : ∀ b ∈ I, a ≤ b) :
    let step1 := insertSingle rowGrowthRules T a
    let step2 := insertMultiset rowGrowthRules step1.2 I
    let direct := insertMultiset rowGrowthRules T (a ::ₘ I)
    step2.1.1 = direct.1.1 ∧ HEq step2.2 direct.2 := by
  intro step1 step2 direct
  let cT := (ssytToChain T).1
  let c1 := (ssytToChain step1.2).1
  let c2 := (ssytToChain step2.2).1
  let cD := (ssytToChain direct.2).1
  have hc1_eq : ∀ i, c1 i = insertMultisetGrid rowGrowthRules T {a} i (Fin.last 1) := fun i ↦ by
    dsimp only [c1, step1, insertSingle, insertMultiset]
    rw [ssytToChain_chainToSSYT]
  have hc2_eq : ∀ i, c2 i = insertMultisetGrid rowGrowthRules step1.2 I i (Fin.last 1) := fun i ↦ by
    dsimp only [c2, step2, insertMultiset]
    rw [ssytToChain_chainToSSYT]
  have hcD_eq :
      ∀ i, cD i = insertMultisetGrid rowGrowthRules T (a ::ₘ I) i (Fin.last 1) := fun i ↦ by
    dsimp only [cD, direct, insertMultiset]
    rw [ssytToChain_chainToSSYT]
  let e0 : Fin n → ℕ := fun j ↦ ({a} : Multiset (Fin n)).count j
  let c0 : Fin n → ℕ := fun j ↦ I.count j
  have hsum_cnt : (fun j ↦ (a ::ₘ I).count j) = fun j ↦ e0 j + c0 j := funext fun j ↦ by
    simp only [e0, c0, Multiset.count_cons, Multiset.count_singleton]; split_ifs <;> omega
  have hinv : ∀ r : ℕ,
      (∀ i, (c2 i).rowLen r = (cD i).rowLen r) ∧
      (∀ i, rowInput cT e0 (r + 1) i + rowInput c1 c0 (r + 1) i =
        rowInput cT (fun j ↦ e0 j + c0 j) (r + 1) i) ∧
      ((∀ i, rowInput cT e0 (r + 1) i = 0) ∨
        ∃ a' : Fin n, (∀ i, rowInput cT e0 (r + 1) i = if i = a' then 1 else 0) ∧
          (∀ i, i < a' → rowInput c1 c0 (r + 1) i = 0)) := by
    have hmain : ∀ r : ℕ,
        ((∀ i, rowInput cT e0 r i = 0) ∧
          (∀ i, rowInput c1 c0 r i = rowInput cT (fun j ↦ e0 j + c0 j) r i)) ∨
        (∃ ar : Fin n,
          (∀ i, rowInput cT e0 r i = if i = ar then 1 else 0) ∧
          (∀ i, i < ar → rowInput c1 c0 r i = 0) ∧
          (∀ i, rowInput cT e0 r i + rowInput c1 c0 r i =
            rowInput cT (fun j ↦ e0 j + c0 j) r i)) := by
      intro r; induction r with
      | zero =>
        right; refine ⟨a, fun i ↦ ?_, fun i hi ↦ ?_, fun _ ↦ rfl⟩
        · dsimp only [rowInput, e0]; rw [Multiset.count_singleton]
        · dsimp only [rowInput, c0]; exact Multiset.count_eq_zero.mpr fun hm ↦
            not_le.mpr hi (hI i hm)
      | succ r ih =>
        have ht0 : (cT 0).rowLen r = 0 := by dsimp only [cT]; rw [(ssytToChain T).2.1]; simp
        have ht_mono : Monotone (fun k ↦ (cT k).rowLen r) :=
          Fin.monotone_iff_le_succ.mpr fun i ↦
            YoungDiagram.rowLen_le_of_le ((ssytToChain T).2.2.2 i).le r
        have hc1_r : ∀ k, (c1 k).rowLen r =
            rowOpS (fun j ↦ (cT j).rowLen r) (rowInput cT e0 r) k := fun k ↦ by
          rw [hc1_eq, rowLen_insertMultisetGrid_rowGrowthRules]
        rcases ih with ⟨hz, heq⟩ | ⟨ar, ha, hlt, hadd⟩
        · left
          have h0 := rowOpS_zero_input ht0 ht_mono
          have he0 : rowInput cT e0 r = fun _ ↦ 0 := funext hz
          have hc1_eq_cT : (fun k ↦ (c1 k).rowLen r) = fun k ↦ (cT k).rowLen r := funext fun k ↦ by
            rw [hc1_r, he0, h0.1]
          have hadd' : rowInput c1 c0 r = rowInput cT (fun j ↦ e0 j + c0 j) r := funext heq
          refine ⟨fun i ↦ by dsimp only [rowInput]; rw [he0]; exact h0.2 i, fun i ↦ ?_⟩
          dsimp only [rowInput]; rw [hc1_eq_cT, hadd']
        · have hsp := rowOp_split_single ht0 ht_mono ar (rowInput c1 c0 r) hlt
          have he_eq : rowInput cT e0 r = fun i ↦ if i = ar then 1 else 0 := funext ha
          have hsum_eq : (fun j ↦ (if j = ar then 1 else 0) + rowInput c1 c0 r j) =
              rowInput cT (fun j ↦ e0 j + c0 j) r := funext fun j ↦ by rw [← ha j, hadd j]
          have hc1_eq' : (fun k ↦ (c1 k).rowLen r) =
              rowOpS (fun j ↦ (cT j).rowLen r) (fun i ↦ if i = ar then 1 else 0) :=
            funext fun k ↦ by rw [hc1_r, he_eq]
          rcases hsp.2.2 with hzero | ⟨a', _, hb1, hb2⟩
          · left
            refine ⟨fun i ↦ by dsimp only [rowInput]; rw [he_eq]; exact hzero i, fun i ↦ ?_⟩
            have h1 := hsp.2.1 i
            rw [hzero i, zero_add, hsum_eq] at h1
            dsimp only [rowInput]; rw [hc1_eq']; exact h1
          · right
            refine ⟨a', fun i ↦ by dsimp only [rowInput]; rw [he_eq]; exact hb1 i,
              fun i hi ↦ by dsimp only [rowInput]; rw [hc1_eq']; exact hb2 i hi,
              fun i ↦ by
                dsimp only [rowInput]; rw [he_eq, hc1_eq', ← hsum_eq]; exact hsp.2.1 i⟩
    intro r
    have ht0 : (cT 0).rowLen r = 0 := by dsimp only [cT]; rw [(ssytToChain T).2.1]; simp
    have ht_mono : Monotone (fun k ↦ (cT k).rowLen r) :=
      Fin.monotone_iff_le_succ.mpr fun i ↦
        YoungDiagram.rowLen_le_of_le ((ssytToChain T).2.2.2 i).le r
    have hc1_r : ∀ k, (c1 k).rowLen r =
        rowOpS (fun j ↦ (cT j).rowLen r) (rowInput cT e0 r) k := fun k ↦ by
      rw [hc1_eq, rowLen_insertMultisetGrid_rowGrowthRules]
    rcases hmain r with ⟨hz, heq⟩ | ⟨ar, ha, hlt, hadd⟩
    · have h0 := rowOpS_zero_input ht0 ht_mono
      have he0 : rowInput cT e0 r = fun _ ↦ 0 := funext hz
      have hc1_eq_cT : (fun k ↦ (c1 k).rowLen r) = fun k ↦ (cT k).rowLen r := funext fun k ↦ by
        rw [hc1_r, he0, h0.1]
      have hadd' : rowInput c1 c0 r = rowInput cT (fun j ↦ e0 j + c0 j) r := funext heq
      refine ⟨fun i ↦ ?_, fun i ↦ ?_,
        Or.inl fun i ↦ by dsimp only [rowInput]; rw [he0]; exact h0.2 i⟩
      · rw [hc2_eq, hcD_eq, rowLen_insertMultisetGrid_rowGrowthRules,
          rowLen_insertMultisetGrid_rowGrowthRules, hsum_cnt]
        change rowOpS (fun k ↦ (c1 k).rowLen r) (rowInput c1 c0 r) i = _
        rw [hc1_eq_cT, hadd']
      · dsimp only [rowInput]; rw [he0, h0.2 i, zero_add, hc1_eq_cT, hadd']
    · have hsp := rowOp_split_single ht0 ht_mono ar (rowInput c1 c0 r) hlt
      have he_eq : rowInput cT e0 r = fun i ↦ if i = ar then 1 else 0 := funext ha
      have hsum_eq : (fun j ↦ (if j = ar then 1 else 0) + rowInput c1 c0 r j) =
          rowInput cT (fun j ↦ e0 j + c0 j) r := funext fun j ↦ by rw [← ha j, hadd j]
      have hc1_eq' : (fun k ↦ (c1 k).rowLen r) =
          rowOpS (fun j ↦ (cT j).rowLen r) (fun i ↦ if i = ar then 1 else 0) :=
        funext fun k ↦ by rw [hc1_r, he_eq]
      refine ⟨fun i ↦ ?_, fun i ↦ ?_, ?_⟩
      · rw [hc2_eq, hcD_eq, rowLen_insertMultisetGrid_rowGrowthRules,
          rowLen_insertMultisetGrid_rowGrowthRules, hsum_cnt]
        change rowOpS (fun k ↦ (c1 k).rowLen r) (rowInput c1 c0 r) i = _
        rw [hc1_eq', ← hsum_eq]; exact hsp.1 i
      · dsimp only [rowInput]; rw [he_eq, hc1_eq', ← hsum_eq]; exact hsp.2.1 i
      · rcases hsp.2.2 with hzero | ⟨a', _, hb1, hb2⟩
        · exact Or.inl fun i ↦ by dsimp only [rowInput]; rw [he_eq]; exact hzero i
        · exact Or.inr ⟨a', fun i ↦ by dsimp only [rowInput]; rw [he_eq]; exact hb1 i,
            fun i hi ↦ by dsimp only [rowInput]; rw [hc1_eq']; exact hb2 i hi⟩
  have hchain_eq : ∀ i, c2 i = cD i := fun i ↦ YoungDiagram.rowLen_injective <| funext fun r ↦
    (hinv r).1 i
  have hsh : step2.1.1 = direct.1.1 := by
    have := hchain_eq (Fin.last n)
    dsimp only [c2, cD] at this
    rwa [(ssytToChain step2.2).2.2.1, (ssytToChain direct.2).2.2.1] at this
  refine ⟨hsh, ?_⟩
  have hcongr : ∀ {μ₁ μ₂ : YoungDiagram} (hμ : μ₁ = μ₂)
      (T₁ : TauCeti.BoundedSSYT n μ₁) (T₂ : TauCeti.BoundedSSYT n μ₂),
      (∀ i, (ssytToChain T₁).1 i = (ssytToChain T₂).1 i) → HEq T₁ T₂ := by
    rintro _ _ rfl T₁ T₂ hc
    refine heq_of_eq ?_
    have hch : ssytToChain T₁ = ssytToChain T₂ := Subtype.ext (funext hc)
    have h1 := congrArg chainToSSYT hch
    simpa only [chainToSSYT_ssytToChain] using h1
  exact hcongr hsh step2.2 direct.2 hchain_eq

/-- Row insertion `F^row` (`rowGrowthRules`) is traceable (`L1083`): inserting a weakly increasing
multiset `l` equals sequential single-element insertion in nondecreasing order. -/
theorem rowGrowthRules_isTraceable : IsTraceable rowGrowthRules := by
  intro n μ T l hpw
  induction l generalizing μ T with
  | nil =>
    have hsp := fillSkewGrowth_spec rowGrowthRules (fun i _ ↦ (0 : Multiset (Fin n)).count i)
      (ssytToChain T) botHoriz1G
    let constGrid : Fin (n + 1) → Fin 2 → YoungDiagram := fun i _ ↦ (ssytToChain T).1 i
    have hconst : IsGrowthDiagram rowGrowthRules (fun i _ ↦ (0 : Multiset (Fin n)).count i)
        constGrid := by
      rw [isGrowthDiagram_def, isSkewGrowth_def]
      refine ⟨⟨fun _ ↦ rfl, fun _ ↦ rfl, fun i _ ↦ (ssytToChain T).2.2.2 i,
          fun _ _ ↦ YoungDiagram.interlacedBy_iff.mpr fun r ↦
            ⟨YoungDiagram.rowLen_anti _ r (r + 1) (Nat.le_succ r), le_rfl⟩, fun i j ↦ ?_⟩,
        fun i j ↦ ?_⟩
      · simp [constGrid, (ssytToChain T).2.1]
      · rcases Fin.eq_zero j with rfl
        change IsLocalGrowthSquare rowGrowthRules ((ssytToChain T).1 i.castSucc)
          ((ssytToChain T).1 i.castSucc) ((ssytToChain T).1 i.succ) ((ssytToChain T).1 i.succ)
          (Multiset.count i 0)
        rw [Multiset.count_zero, isLocalGrowthSquare_def, add_zero]
        have hmem : (ssytToChain T).1 i.castSucc ∈
            downSetUpTo ((ssytToChain T).1 i.succ) ((ssytToChain T).1 i.castSucc)
              (((ssytToChain T).1 i.succ ⊓ (ssytToChain T).1 i.castSucc).card -
                ((ssytToChain T).1 i.castSucc).card) := by
          rw [mem_downSetUpTo_iff_card]
          exact ⟨(ssytToChain T).2.2.2 i,
            YoungDiagram.interlacedBy_iff.mpr fun r ↦
              ⟨YoungDiagram.rowLen_anti _ r (r + 1) (Nat.le_succ r), le_rfl⟩, by omega⟩
        refine ⟨hmem, YoungDiagram.rowLen_injective <| funext fun r ↦ ?_⟩
        rcases r with _ | r
        · rw [rowLen_rowGrowthRules_zero hmem, Nat.sub_self, add_zero,
            max_eq_left (YoungDiagram.rowLen_le_of_le ((ssytToChain T).2.2.2 i).le 0)]
        · rw [rowLen_rowGrowthRules_succ hmem r,
            min_eq_right (YoungDiagram.rowLen_le_of_le ((ssytToChain T).2.2.2 i).le r),
            Nat.sub_self, add_zero,
            max_eq_left (YoungDiagram.rowLen_le_of_le ((ssytToChain T).2.2.2 i).le (r + 1))]
    have hgrid : insertMultisetGrid rowGrowthRules T 0 = constGrid :=
      isGrowthDiagram_unique_of_top_left hsp.1 hconst hsp.2.1
        (fun b ↦ (hsp.2.2 b).trans (ssytToChain T).2.1.symm)
    have hsh : (insertMultiset rowGrowthRules T 0).1.1 = μ := by
      change insertMultisetGrid rowGrowthRules T 0 (Fin.last n) (Fin.last 1) = μ
      rw [hgrid]; exact (ssytToChain T).2.2.1
    refine Sigma.ext hsh ?_
    have hcongr : ∀ {μ₁ μ₂ : YoungDiagram} (hμ : μ₁ = μ₂)
        (T₁ : TauCeti.BoundedSSYT n μ₁) (T₂ : TauCeti.BoundedSSYT n μ₂),
        (∀ i, (ssytToChain T₁).1 i = (ssytToChain T₂).1 i) → HEq T₁ T₂ := by
      rintro _ _ rfl T₁ T₂ hc
      have hch : ssytToChain T₁ = ssytToChain T₂ := Subtype.ext (funext hc)
      exact heq_of_eq (by simpa only [chainToSSYT_ssytToChain] using congrArg chainToSSYT hch)
    exact hcongr hsh _ T fun i ↦ by
      change (ssytToChain (insertMultiset rowGrowthRules T 0).2).1 i = _
      dsimp only [insertMultiset]
      rw [ssytToChain_chainToSSYT]; exact congrFun (congrFun hgrid i) _
  | cons a l ih =>
    obtain ⟨ha, hpwl⟩ := List.pairwise_cons.mp hpw
    have hsplit := insertMultiset_rowGrowthRules_cons T a (↑l) (fun b hb ↦ ha b hb)
    have hih := ih (insertSingle rowGrowthRules T a).2 hpwl
    exact (Sigma.ext hsplit.1 hsplit.2).symm.trans hih

/-! ### 4. Biword Construction, Column-by-Column RSK, and Example 2.11 (`L1086–1127`) -/

/-- Biword `ω_A` of an `n × m` nonnegative integer matrix `A`, read column-by-column left to right
and top to bottom within each column, appending `A i j` copies of `(j, i)` (`L1086–1094`). -/
def biwordOfMatrix {n m : ℕ} (A : Fin n → Fin m → ℕ) : List (Fin m × Fin n) :=
  (List.finRange m).flatMap fun j ↦
    (List.finRange n).flatMap fun i ↦ List.replicate (A i j) (j, i)

/-- Multiset of row indices appearing in column `j` of `A`. -/
def matrixColMultiset {n m : ℕ} (A : Fin n → Fin m → ℕ) (j : Fin m) : Multiset (Fin n) :=
  ∑ i : Fin n, Multiset.replicate (A i j) i

@[simp] theorem count_matrixColMultiset {n m : ℕ} (A : Fin n → Fin m → ℕ) (j : Fin m) (i : Fin n) :
    (matrixColMultiset A j).count i = A i j := by
  classical
  rw [matrixColMultiset, Multiset.count_sum']
  rw [Finset.sum_eq_single i (fun k _ hne ↦ by
      rw [Multiset.count_replicate, ite_eq_right hne]) (fun hn ↦ absurd (Finset.mem_univ i) hn)]
  simp

/-- Iteratively insert the first `k ≤ m` columns of `A` into `⊥` using `F`, returning the final
shape `ν`, insertion tableau `P`, and recording horizontal-strip chain `Q_chain` (`L1095–1099`). -/
noncomputable def insertMatrixPrefix (F : LocalGrowthRules) {n m : ℕ} (A : Fin n → Fin m → ℕ) :
    (k : ℕ) → k ≤ m →
      Σ ν : YoungDiagram, TauCeti.BoundedSSYT n ν × YoungDiagram.HorizontalStripChain k ⊥ ν
  | 0, _ => ⟨⊥, default, ⟨fun _ ↦ ⊥, rfl, rfl, fun i ↦ Fin.elim0 i⟩⟩
  | k + 1, hk =>
      let prev := insertMatrixPrefix F A k (Nat.le_of_succ_le hk)
      let step := insertMultiset F prev.2.1 (matrixColMultiset A ⟨k, hk⟩)
      ⟨step.1.1, step.2,
        ⟨Fin.lastCases step.1.1 prev.2.2.1,
          by
            dsimp only
            rw [show (0 : Fin (k + 2)) = (0 : Fin (k + 1)).castSucc from rfl,
              Fin.lastCases_castSucc]
            exact prev.2.2.2.1,
          Fin.lastCases_last,
          by
            intro r
            refine Fin.lastCases ?_ (fun j ↦ ?_) r
            · dsimp only
              change (Fin.lastCases (motive := fun _ ↦ YoungDiagram)
                  step.1.1 prev.2.2.1 (Fin.last k).succ).InterlacedBy
                (Fin.lastCases (motive := fun _ ↦ YoungDiagram)
                  step.1.1 prev.2.2.1 (Fin.last k).castSucc)
              rw [Fin.succ_last, Fin.lastCases_last, Fin.lastCases_castSucc, prev.2.2.2.2.1]
              exact step.1.2
            · dsimp only
              change (Fin.lastCases (motive := fun _ ↦ YoungDiagram)
                  step.1.1 prev.2.2.1 j.castSucc.succ).InterlacedBy
                (Fin.lastCases (motive := fun _ ↦ YoungDiagram)
                  step.1.1 prev.2.2.1 j.castSucc.castSucc)
              rw [← Fin.castSucc_succ, Fin.lastCases_castSucc, Fin.lastCases_castSucc]
              exact prev.2.2.2.2.2 j⟩⟩

/-- Column-by-column insertion construction of `(P, Q)` for `A` (`L1095–1099`). -/
noncomputable def insertMatrixViaColumns (F : LocalGrowthRules) {n m : ℕ} (A : Fin n → Fin m → ℕ) :
    Σ ν : YoungDiagram, TauCeti.BoundedSSYT n ν × TauCeti.BoundedSSYT m ν :=
  let res := insertMatrixPrefix F A m le_rfl
  ⟨res.1, res.2.1, chainToSSYT res.2.2⟩

private theorem insertMatrixPrefix_eq_diagram (F : LocalGrowthRules) {n m : ℕ}
    (A : Fin n → Fin m → ℕ) :
    let Λ := skewRSKDiagram F A
      (default : TauCeti.BoundedSkewSSYT n ⊥ ⊥) (default : TauCeti.BoundedSkewSSYT m ⊥ ⊥)
    ∀ (k : ℕ) (hk : k ≤ m),
      let res := insertMatrixPrefix F A k hk
      let kF : Fin (m + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
      res.1 = Λ (Fin.last n) kF ∧
      (∀ i : Fin (n + 1), (ssytToChain res.2.1).1 i = Λ i kF) ∧
      (∀ j : Fin (k + 1), res.2.2.1 j = Λ (Fin.last n) ⟨j.1, by omega⟩) := by
  intro Λ k hk
  obtain ⟨hG, hL, hT, _⟩ := skewRSKDiagram_spec F A
    (default : TauCeti.BoundedSkewSSYT n ⊥ ⊥) (default : TauCeti.BoundedSkewSSYT m ⊥ ⊥)
  have hG' := (isGrowthDiagram_def F A Λ).mp hG
  have hsk := (isSkewGrowth_def A _ _ Λ).mp hG'.1
  have hL0 : ∀ i, Λ i 0 = ⊥ := fun i ↦ (hL i).trans <| by
    ext ⟨r, c⟩; simp [YoungDiagram.mem_horizontalChainEquivBoundedSkewSSYT_symm_apply]
  have hT0 : ∀ j, Λ 0 j = ⊥ := fun j ↦ (hT j).trans <| by
    ext ⟨r, c⟩; simp [YoungDiagram.mem_horizontalChainEquivBoundedSkewSSYT_symm_apply]
  induction k with
  | zero =>
    refine ⟨(hL0 (Fin.last n)).symm, fun i ↦ ?_, fun j ↦ ?_⟩
    · rw [show (⟨0, Nat.lt_succ_of_le hk⟩ : Fin (m + 1)) = 0 from rfl, hL0 i]
      dsimp only [insertMatrixPrefix]
      ext ⟨r, c⟩; simp [ssytToChain_def,
        YoungDiagram.mem_horizontalChainEquivBoundedSkewSSYT_symm_apply]
    · rcases Fin.eq_zero j with rfl; exact (hL0 (Fin.last n)).symm
  | succ k ih =>
    obtain ⟨hsh, hP, hQ⟩ := ih (Nat.le_of_succ_le hk)
    let jF : Fin m := ⟨k, hk⟩
    let prev := insertMatrixPrefix F A k (Nat.le_of_succ_le hk)
    let col : Fin n → ℕ := fun i ↦ (matrixColMultiset A jF).count i
    set sub : Fin (n + 1) → Fin 2 → YoungDiagram := fun i b ↦
      if b.1 = 0 then Λ i jF.castSucc else Λ i jF.succ
    have hsub_grid : IsGrowthDiagram F (fun i _ ↦ col i) sub := by
      rw [isGrowthDiagram_def, isSkewGrowth_def]
      refine ⟨⟨fun _ ↦ rfl, fun _ ↦ rfl, fun i b ↦ ?_, fun i b ↦ ?_, fun i b ↦ ?_⟩,
        fun i b ↦ ?_⟩
      · rcases b with ⟨_ | _ | b, hb⟩
        · exact hsk.2.2.1 i jF.castSucc
        · exact hsk.2.2.1 i jF.succ
        · omega
      · rcases Fin.eq_zero b with rfl; exact hsk.2.2.2.1 i jF
      · rcases b with ⟨_ | _ | b, hb⟩
        · simp [sub]
        · have hc1 := hsk.2.2.2.2 i jF.succ
          have hc0 := hsk.2.2.2.2 i jF.castSucc
          dsimp only [sub] at hc1 hc0 ⊢
          simp only [Fin.val_zero, Nat.succ_ne_zero, ite_true, ite_false, hL0, hT0, zero_add]
            at hc1 hc0 ⊢
          have hsum_diff :
              (∑ a : Fin n, ∑ b : Fin m, if a.1 < i.1 ∧ b.1 < jF.1 + 1 then A a b else 0) =
              (∑ a : Fin n, ∑ b : Fin m, if a.1 < i.1 ∧ b.1 < jF.1 then A a b else 0) +
                ∑ a : Fin n, ∑ c : Fin 1, if a.1 < i.1 ∧ c.1 < 1 then col a else 0 := by
            have hcol_s : (∑ a : Fin n, ∑ c : Fin 1, if a.1 < i.1 ∧ c.1 < 1 then col a else 0) =
                ∑ a : Fin n, if a.1 < i.1 then A a jF else 0 :=
              Finset.sum_congr rfl fun a _ ↦ by
                rw [Fin.sum_univ_one]; simp [col, count_matrixColMultiset]
            rw [hcol_s, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            by_cases ha : a.1 < i.1
            · simp only [ha, true_and, ite_true]
              have h1 : ∀ b : Fin m, (if b.1 < jF.1 + 1 then A a b else 0) =
                  (if b.1 < jF.1 then A a b else 0) + (if b = jF then A a b else 0) := fun b ↦ by
                by_cases hb : b = jF
                · subst hb; simp
                · have : b.1 ≠ jF.1 := fun h ↦ hb (Fin.ext h); split_ifs <;> omega
              simp_rw [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
            · simp [ha]
          simp only [Fin.val_succ, Fin.val_castSucc] at hc1 hc0
          rw [hsum_diff] at hc1; omega
        · omega
      · rcases Fin.eq_zero b with rfl
        simp only [sub, col, count_matrixColMultiset, Fin.val_castSucc, Fin.val_succ,
          Fin.val_zero, ite_true]
        exact hG'.2 i jF
    have hsp := fillSkewGrowth_spec F (fun i _ ↦ col i) (ssytToChain prev.2.1) botHoriz1G
    have hgrid_eq : insertMultisetGrid F prev.2.1 (matrixColMultiset A jF) = sub :=
      isGrowthDiagram_unique_of_top_left hsp.1 hsub_grid
        (fun i ↦ (hsp.2.1 i).trans (hP i))
        (fun b ↦ (hsp.2.2 b).trans (by
          rcases b with ⟨_ | _ | b, hb⟩
          · exact (hT0 _).symm
          · exact (hT0 _).symm
          · omega))
    have hcol_eq : ∀ i, insertMultisetGrid F prev.2.1 (matrixColMultiset A jF) i (Fin.last 1) =
        Λ i jF.succ := fun i ↦ by rw [hgrid_eq]; rfl
    refine ⟨hcol_eq (Fin.last n), fun i ↦ ?_, fun j ↦ ?_⟩
    · change (ssytToChain (insertMultiset F prev.2.1 (matrixColMultiset A jF)).2).1 i = _
      dsimp only [insertMultiset]
      rw [ssytToChain_chainToSSYT]; exact hcol_eq i
    · refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · dsimp only [insertMatrixPrefix]; rw [Fin.lastCases_last]; exact hcol_eq (Fin.last n)
      · dsimp only [insertMatrixPrefix]; rw [Fin.lastCases_castSucc]; exact hQ j'

/-- Column-by-column insertion `insertMatrixViaColumns F A` reproduces `rskEquiv F n m A`
(`L1095–1099`). -/
theorem insertMatrixViaColumns_eq_rskEquiv (F : LocalGrowthRules) {n m : ℕ}
    (A : Fin n → Fin m → ℕ) :
    insertMatrixViaColumns F A = rskEquiv F n m A := by
  obtain ⟨hsh, hP, hQ⟩ := insertMatrixPrefix_eq_diagram F A m le_rfl
  obtain ⟨hG, _, hT, hν, hPR, hQR⟩ := skewRSKDiagram_spec F A
    (default : TauCeti.BoundedSkewSSYT n ⊥ ⊥) (default : TauCeti.BoundedSkewSSYT m ⊥ ⊥)
  have hsk := (isSkewGrowth_def A _ _ _).mp ((isGrowthDiagram_def F A _).mp hG).1
  have hT0 : ∀ j, skewRSKDiagram F A (default : TauCeti.BoundedSkewSSYT n ⊥ ⊥)
      (default : TauCeti.BoundedSkewSSYT m ⊥ ⊥) 0 j = ⊥ := fun j ↦ (hT j).trans <| by
    ext ⟨r, c⟩; simp [YoungDiagram.mem_horizontalChainEquivBoundedSkewSSYT_symm_apply]
  have hν_eq : skewRSKDiagram F A (default : TauCeti.BoundedSkewSSYT n ⊥ ⊥)
      (default : TauCeti.BoundedSkewSSYT m ⊥ ⊥) (Fin.last n) (Fin.last m) =
      (rskEquiv F n m A).1 := by
    rw [rskEquiv_def]; exact hν.symm
  have hshape : (insertMatrixViaColumns F A).1 = (rskEquiv F n m A).1 := hsh.trans hν_eq
  dsimp only [insertMatrixViaColumns] at hshape ⊢
  refine Sigma.ext hshape ?_
  have hprod : ∀ {ν₁ ν₂ : YoungDiagram} (h : ν₁ = ν₂)
      (P₁ : TauCeti.BoundedSSYT n ν₁) (Q₁ : TauCeti.BoundedSSYT m ν₁)
      (P₂ : TauCeti.BoundedSSYT n ν₂) (Q₂ : TauCeti.BoundedSSYT m ν₂),
      (∀ r c, P₁.1 r c = P₂.1 r c) → (∀ r c, Q₁.1 r c = Q₂.1 r c) →
      HEq (P₁, Q₁) (P₂, Q₂) := by
    rintro _ _ rfl P₁ Q₁ P₂ Q₂ h1 h2
    exact heq_of_eq (Prod.ext (Subtype.ext (DFunLike.ext _ _ fun r ↦ funext fun c ↦ h1 r c))
      (Subtype.ext (DFunLike.ext _ _ fun r ↦ funext fun c ↦ h2 r c)))
  have hmem_sh : ∀ r c, (r, c) ∈ (insertMatrixPrefix F A m le_rfl).1 ↔
      (r, c) ∈ skewRSKDiagram F A (default : TauCeti.BoundedSkewSSYT n ⊥ ⊥)
        (default : TauCeti.BoundedSkewSSYT m ⊥ ⊥) (Fin.last n) (Fin.last m) := fun r c ↦ by
    rw [show (Fin.last m : Fin (m + 1)) = ⟨m, Nat.lt_succ_of_le le_rfl⟩ from rfl, ← hsh]
  refine hprod hshape (insertMatrixPrefix F A m le_rfl).2.1
    (chainToSSYT (insertMatrixPrefix F A m le_rfl).2.2) _ _ (fun r c ↦ ?_) (fun r c ↦ ?_)
  · have hPspec := hPR (fun i ↦ hsk.2.2.1 i (Fin.last m))
    have hP' : ∀ i, (ssytToChain (insertMatrixPrefix F A m le_rfl).2.1).1 i =
        skewRSKDiagram F A default default i (Fin.last m) := fun i ↦
      (hP i).trans (congrArg (skewRSKDiagram F A default default i) (Fin.ext rfl))
    have hrskP : (rskEquiv F n m A).2.1.1 r c = (TauCeti.BoundedSkewSSYT.botEquiv n _
        (skewRSKEquiv F n m ⊥ ⊥ ⟨⊥, A, default, default⟩).2.1).1 r c :=
      congrArg
        (fun x : Σ ν, TauCeti.BoundedSSYT n ν × TauCeti.BoundedSSYT m ν ↦ x.2.1.1 r c)
        (rskEquiv_def F n m A)
    rw [← chainToSSYT_ssytToChain (insertMatrixPrefix F A m le_rfl).2.1, chainToSSYT_apply,
      hrskP, TauCeti.BoundedSkewSSYT.botEquiv_apply, hPspec.1 r c,
      readP_apply, hT0 (Fin.last m)]
    simp only [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.notMem_bot,
      not_false_eq_true, and_true, hmem_sh r c, hP']
  · have hQspec := hQR (fun j ↦ hsk.2.2.2.1 (Fin.last n) j)
    have hQ' : ∀ j : Fin (m + 1), (insertMatrixPrefix F A m le_rfl).2.2.1 j =
        skewRSKDiagram F A default default (Fin.last n) j := fun j ↦
      (hQ j).trans (congrArg (skewRSKDiagram F A default default (Fin.last n)) (Fin.ext rfl))
    have hrskQ : (rskEquiv F n m A).2.2.1 r c = (TauCeti.BoundedSkewSSYT.botEquiv m _
        (skewRSKEquiv F n m ⊥ ⊥ ⟨⊥, A, default, default⟩).2.2).1 r c :=
      congrArg
        (fun x : Σ ν, TauCeti.BoundedSSYT n ν × TauCeti.BoundedSSYT m ν ↦ x.2.2.1 r c)
        (rskEquiv_def F n m A)
    rw [chainToSSYT_apply, hrskQ, TauCeti.BoundedSkewSSYT.botEquiv_apply, hQspec.1 r c,
      readQ_apply]
    have hL0 : skewRSKDiagram F A (default : TauCeti.BoundedSkewSSYT n ⊥ ⊥)
        (default : TauCeti.BoundedSkewSSYT m ⊥ ⊥) (Fin.last n) 0 = ⊥ := by
      rw [← hQ' 0]; exact (insertMatrixPrefix F A m le_rfl).2.2.2.1
    rw [hL0]
    simp only [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.notMem_bot,
      not_false_eq_true, and_true, hmem_sh r c, hQ']

/-- **Example 2.11 (`L1103–1127`)**: for the `3 × 3` matrix `A = [[0, 2, 1], [1, 1, 0], [2, 0, 0]]`
of Example 2.9, its biword is `[(0,1),(0,2),(0,2),(1,0),(1,0),(1,1),(2,0)]` (0-indexed), and
stepwise traceable `F^row` insertion produces the exact same `(P, Q)` pair as
`rskEquiv rowGrowthRules`. -/
theorem example_2_10_summary :
    let A : Fin 3 → Fin 3 → ℕ := fun i j ↦
      match i.1, j.1 with
      | 0, 1 => 2 | 0, 2 => 1 | 1, 0 => 1 | 1, 1 => 1 | 2, 0 => 2 | _, _ => 0
    biwordOfMatrix A = [(0, 1), (0, 2), (0, 2), (1, 0), (1, 0), (1, 1), (2, 0)] ∧
    insertListSeq rowGrowthRules ⟨⊥, (default : TauCeti.BoundedSSYT 3 ⊥)⟩
        (biwordOfMatrix A |>.map Prod.snd) =
      ⟨(rskEquiv rowGrowthRules 3 3 A).1, (rskEquiv rowGrowthRules 3 3 A).2.1⟩ := by
  intro A
  have hbw : biwordOfMatrix A = [(0, 1), (0, 2), (0, 2), (1, 0), (1, 0), (1, 1), (2, 0)] := by
    decide
  refine ⟨hbw, ?_⟩
  have hcol0 : matrixColMultiset A 0 = ↑([1, 2, 2] : List (Fin 3)) := by decide
  have hcol1 : matrixColMultiset A 1 = ↑([0, 0, 1] : List (Fin 3)) := by decide
  have hcol2 : matrixColMultiset A 2 = ↑([0] : List (Fin 3)) := by decide
  have hseq_append : ∀ (x : Σ ν : YoungDiagram, TauCeti.BoundedSSYT 3 ν) (l₁ l₂ : List (Fin 3)),
      insertListSeq rowGrowthRules x (l₁ ++ l₂) =
        insertListSeq rowGrowthRules (insertListSeq rowGrowthRules x l₁) l₂ := by
    intro x l₁ l₂; induction l₁ generalizing x with
    | nil => rfl
    | cons a l₁ ih => exact ih _
  have htr0 := (rowGrowthRules_isTraceable (default : TauCeti.BoundedSSYT 3 ⊥)
    ([1, 2, 2] : List (Fin 3)) (by decide)).symm
  have h1 := insertMatrixViaColumns_eq_rskEquiv rowGrowthRules A
  rw [hbw]
  change insertListSeq rowGrowthRules ⟨⊥, default⟩ ([1, 2, 2] ++ ([0, 0, 1] ++ [0])) = _
  rw [hseq_append, hseq_append, htr0]
  have hstep1 := (rowGrowthRules_isTraceable (insertMultiset rowGrowthRules
      (default : TauCeti.BoundedSSYT 3 ⊥) ↑([1, 2, 2] : List (Fin 3))).2
    ([0, 0, 1] : List (Fin 3)) (by decide)).symm
  rw [hstep1]
  have hstep2 := (rowGrowthRules_isTraceable (insertMultiset rowGrowthRules
      (insertMultiset rowGrowthRules (default : TauCeti.BoundedSSYT 3 ⊥)
        ↑([1, 2, 2] : List (Fin 3))).2 ↑([0, 0, 1] : List (Fin 3))).2
    ([0] : List (Fin 3)) (by decide)).symm
  rw [hstep2, ← hcol0, ← hcol1, ← hcol2]
  have hEq : (⟨(insertMatrixViaColumns rowGrowthRules A).1,
      (insertMatrixViaColumns rowGrowthRules A).2.1⟩ :
      Σ ν : YoungDiagram, TauCeti.BoundedSSYT 3 ν) =
      ⟨(rskEquiv rowGrowthRules 3 3 A).1, (rskEquiv rowGrowthRules 3 3 A).2.1⟩ := by
    rw [h1]
  exact hEq

/-! ### 5. Combinatorial Pieri and Dual Pieri Bijections (`Section 2.4`, `L1314`) -/

/-- Combinatorial Pieri bijection (`L1314`): for any local growth rules `F`, `F`-insertion yields a
bijection between pairs `(T, a)` with `T ∈ SSYT_lam(n)` and `∑ i, a i = k`, and `T̂ ∈ SSYT_ν(n)`
with `ν ≻ lam` and `|ν / lam| = k`. -/
noncomputable def pieriBijection (F : LocalGrowthRules) (n : ℕ) (lam : YoungDiagram) (k : ℕ) :
    TauCeti.BoundedSSYT n lam × {a : Fin n → ℕ // ∑ i : Fin n, a i = k} ≃
      Σ ν : {ν // ν.InterlacedBy lam ∧ ν.card = lam.card + k}, TauCeti.BoundedSSYT n ν.1 := by
  let e1 : TauCeti.BoundedSSYT n lam × {a : Fin n → ℕ // ∑ i : Fin n, a i = k} ≃
      {x : Σ μ : YoungDiagram, (Fin n → Fin 1 → ℕ) ×
        TauCeti.BoundedSkewSSYT n μ lam × TauCeti.BoundedSkewSSYT 1 μ ⊥ //
          ∑ i : Fin n, x.2.1 i 0 = k} :=
    { toFun := fun ⟨T, a⟩ ↦ ⟨⟨⊥, fun i _ ↦ a.1 i,
        (TauCeti.BoundedSkewSSYT.botEquiv n lam).symm T, default⟩, a.2⟩
      invFun := fun ⟨⟨μ, A, S, T0⟩, hsum⟩ ↦
        have hμ : μ = ⊥ := YoungDiagram.ext (Finset.eq_empty_iff_forall_notMem.mpr fun p hp ↦
          YoungDiagram.notMem_bot p (T0.1.le ((YoungDiagram.mem_cells _).mp hp)))
        ⟨TauCeti.BoundedSkewSSYT.botEquiv n lam (hμ ▸ S), ⟨fun i ↦ A i 0, hsum⟩⟩
      left_inv := fun ⟨T, a⟩ ↦ Prod.ext (by simp) rfl
      right_inv := by
        rintro ⟨⟨μ, A, S, T0⟩, hsum⟩
        have hμ : μ = ⊥ := YoungDiagram.ext (Finset.eq_empty_iff_forall_notMem.mpr fun p hp ↦
          YoungDiagram.notMem_bot p (T0.1.le ((YoungDiagram.mem_cells _).mp hp)))
        subst hμ
        refine Subtype.ext (Sigma.ext rfl (heq_of_eq (Prod.ext (funext fun i ↦ funext fun j ↦ by
          rcases Fin.eq_zero j with rfl; rfl) (Prod.ext (by simp) (Subsingleton.elim _ _))))) }
  let e2 : {x : Σ μ : YoungDiagram, (Fin n → Fin 1 → ℕ) ×
        TauCeti.BoundedSkewSSYT n μ lam × TauCeti.BoundedSkewSSYT 1 μ ⊥ //
          ∑ i : Fin n, x.2.1 i 0 = k} ≃
      {y : Σ ν : YoungDiagram, TauCeti.BoundedSkewSSYT n ⊥ ν × TauCeti.BoundedSkewSSYT 1 lam ν //
          y.1.card = lam.card + k} :=
    Equiv.subtypeEquiv (skewRSKEquiv F n 1 lam ⊥) fun ⟨μ, A, S, T0⟩ ↦ by
      have hμ : μ = ⊥ := YoungDiagram.ext (Finset.eq_empty_iff_forall_notMem.mpr fun p hp ↦
        YoungDiagram.notMem_bot p (T0.1.le ((YoungDiagram.mem_cells _).mp hp)))
      subst hμ
      have hwt := weight_skewRSKEquiv_snd F A S T0 0
      have hQ0 : (skewRSKEquiv F n 1 lam ⊥ ⟨⊥, A, S, T0⟩).2.2.weight 0 =
          (skewRSKEquiv F n 1 lam ⊥ ⟨⊥, A, S, T0⟩).1.card - lam.card := by
        have hsum := TauCeti.BoundedSkewSSYT.sum_weight
          (skewRSKEquiv F n 1 lam ⊥ ⟨⊥, A, S, T0⟩).2.2
        rw [Fin.sum_univ_one] at hsum; exact hsum
      have hT0c : T0.weight 0 = 0 := by
        have hsum := TauCeti.BoundedSkewSSYT.sum_weight T0
        rw [Fin.sum_univ_one] at hsum; rw [hsum]; simp [YoungDiagram.card]
      have hle : lam.card ≤ (skewRSKEquiv F n 1 lam ⊥ ⟨⊥, A, S, T0⟩).1.card :=
        Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr
          (skewRSKEquiv F n 1 lam ⊥ ⟨⊥, A, S, T0⟩).2.2.1.le)
      rw [hQ0, hT0c, zero_add] at hwt; rw [← hwt]; omega
  let e3 : {y : Σ ν : YoungDiagram,
        TauCeti.BoundedSkewSSYT n ⊥ ν × TauCeti.BoundedSkewSSYT 1 lam ν //
          y.1.card = lam.card + k} ≃
      Σ ν : {ν // ν.InterlacedBy lam ∧ ν.card = lam.card + k}, TauCeti.BoundedSSYT n ν.1 :=
    { toFun := fun ⟨⟨ν, P, Q⟩, hcard⟩ ↦
        ⟨⟨ν, by
            have ch := (YoungDiagram.horizontalChainEquivBoundedSkewSSYT 1 lam ν).symm Q
            have h := ch.2.2.2 0
            rw [Fin.succ_zero_eq_one, show (1 : Fin 2) = Fin.last 1 from rfl,
              Fin.castSucc_zero, ch.2.1, ch.2.2.1] at h
            exact h, hcard⟩,
          TauCeti.BoundedSkewSSYT.botEquiv n ν P⟩
      invFun := fun ⟨⟨ν, hint, hcard⟩, P⟩ ↦
        ⟨⟨ν, (TauCeti.BoundedSkewSSYT.botEquiv n ν).symm P,
          YoungDiagram.horizontalChainEquivBoundedSkewSSYT 1 lam ν
            ⟨Fin.cases lam (fun _ ↦ ν), rfl, rfl, fun i ↦ by
              rcases Fin.eq_zero i with rfl; exact hint⟩⟩, hcard⟩
      left_inv := by
        rintro ⟨⟨ν, P, Q⟩, hcard⟩
        refine Subtype.ext (Sigma.ext rfl (heq_of_eq (Prod.ext (by simp) ?_)))
        let ch := (YoungDiagram.horizontalChainEquivBoundedSkewSSYT 1 lam ν).symm Q
        have hch : (⟨Fin.cases lam (fun _ ↦ ν), rfl, rfl, fun i ↦ by
            rcases Fin.eq_zero i with rfl
            have h := ch.2.2.2 0
            rw [Fin.succ_zero_eq_one, show (1 : Fin 2) = Fin.last 1 from rfl,
              Fin.castSucc_zero, ch.2.1, ch.2.2.1] at h
            exact h⟩ :
            YoungDiagram.HorizontalStripChain 1 lam ν) = ch :=
          Subtype.ext (funext fun k ↦ by
            rcases k with ⟨_ | _ | k, hk⟩
            · exact ch.2.1.symm
            · exact ch.2.2.1.symm
            · omega)
        apply (YoungDiagram.horizontalChainEquivBoundedSkewSSYT 1 lam ν).symm.injective
        rw [Equiv.symm_apply_apply]; exact hch
      right_inv := fun ⟨⟨ν, hint, hcard⟩, P⟩ ↦ Sigma.ext rfl (heq_of_eq (by simp)) }
  exact e1.trans (e2.trans e3)

/-- Weight preservation of `pieriBijection`: for every `i : Fin n`, the count of `i` in the output
tableau equals `T.weight i + a i`. -/
theorem weight_pieriBijection (F : LocalGrowthRules) (n : ℕ) (lam : YoungDiagram) (k : ℕ)
    (T : TauCeti.BoundedSSYT n lam) (a : {a : Fin n → ℕ // ∑ i : Fin n, a i = k}) (i : Fin n) :
    (pieriBijection F n lam k (T, a)).2.weight i = T.weight i + a.1 i := by
  let x := skewRSKEquiv F n 1 lam ⊥
    ⟨⊥, fun r _ ↦ a.1 r, (TauCeti.BoundedSkewSSYT.botEquiv n lam).symm T, default⟩
  change (TauCeti.BoundedSkewSSYT.botEquiv n x.1 x.2.1).weight i = _
  have hwt := weight_skewRSKEquiv_fst F (fun r (_ : Fin 1) ↦ a.1 r)
    ((TauCeti.BoundedSkewSSYT.botEquiv n lam).symm T)
    (default : TauCeti.BoundedSkewSSYT 1 ⊥ ⊥) i
  rw [Fin.sum_univ_one] at hwt
  have hS : ((TauCeti.BoundedSkewSSYT.botEquiv n lam).symm T).weight i = T.weight i := by
    have h := DFunLike.congr_fun
      (TauCeti.BoundedSkewSSYT.weight_botEquiv ((TauCeti.BoundedSkewSSYT.botEquiv n lam).symm T))
      i
    rw [Equiv.apply_symm_apply] at h; exact h.symm
  rw [DFunLike.congr_fun (TauCeti.BoundedSkewSSYT.weight_botEquiv x.2.1) i, hwt, hS]

/-- Combinatorial dual Pieri bijection (`L1314`): for any local dual growth rules `F*`, dual
`F*`-insertion yields a bijection between pairs `(T, S)` with `T ∈ SSYT_lam(n)` and `S.card = k`,
and `T̂ ∈ SSYT_ν(n)` with `ν ≻' lam` and `|ν / lam| = k`. -/
noncomputable def dualPieriBijection (Fstar : LocalDualGrowthRules) (n : ℕ) (lam : YoungDiagram)
    (k : ℕ) :
    TauCeti.BoundedSSYT n lam × {S : Finset (Fin n) // S.card = k} ≃
      Σ ν : {ν // ν.IsVerticalStrip lam ∧ ν.card = lam.card + k}, TauCeti.BoundedSSYT n ν.1 := by
  let e1 : TauCeti.BoundedSSYT n lam × {S : Finset (Fin n) // S.card = k} ≃
      {x : Σ μ : YoungDiagram, {B : Fin n → Fin 1 → ℕ // ∀ i j, B i j ≤ 1} ×
        TauCeti.BoundedSkewSSYT n μ lam × YoungDiagram.BoundedSkewDualSSYT 1 μ ⊥ //
          ∑ i : Fin n, x.2.1.1 i 0 = k} :=
    { toFun := fun ⟨T, S⟩ ↦ ⟨⟨⊥, ⟨fun i _ ↦ if i ∈ S.1 then 1 else 0,
        fun i _ ↦ by dsimp only; split_ifs <;> omega⟩,
        (TauCeti.BoundedSkewSSYT.botEquiv n lam).symm T, default⟩, by
        simpa [Finset.sum_boole] using S.2⟩
      invFun := fun ⟨⟨μ, B, S, T0⟩, hsum⟩ ↦
        have hμ : μ = ⊥ := YoungDiagram.ext (Finset.eq_empty_iff_forall_notMem.mpr fun p hp ↦
          YoungDiagram.notMem_bot p (T0.1.le ((YoungDiagram.mem_cells _).mp hp)))
        ⟨TauCeti.BoundedSkewSSYT.botEquiv n lam (hμ ▸ S),
          ⟨Finset.univ.filter fun i : Fin n ↦ B.1 i 0 = 1, by
            have h1 : ∀ i : Fin n, (if B.1 i 0 = 1 then 1 else 0) = B.1 i 0 := fun i ↦ by
              have := B.2 i 0; split_ifs <;> omega
            rw [Finset.card_filter]; simpa only [h1] using hsum⟩⟩
      left_inv := fun ⟨T, S⟩ ↦ Prod.ext (by simp) (Subtype.ext (by ext i; simp))
      right_inv := by
        rintro ⟨⟨μ, B, S, T0⟩, hsum⟩
        have hμ : μ = ⊥ := YoungDiagram.ext (Finset.eq_empty_iff_forall_notMem.mpr fun p hp ↦
          YoungDiagram.notMem_bot p (T0.1.le ((YoungDiagram.mem_cells _).mp hp)))
        subst hμ
        refine Subtype.ext (Sigma.ext rfl (heq_of_eq (Prod.ext (Subtype.ext (funext fun i ↦
          funext fun j ↦ by
            rcases Fin.eq_zero j with rfl; have := B.2 i 0; simp; split_ifs <;> omega))
          (Prod.ext (by simp) (Subsingleton.elim _ _))))) }
  let e2 : {x : Σ μ : YoungDiagram, {B : Fin n → Fin 1 → ℕ // ∀ i j, B i j ≤ 1} ×
        TauCeti.BoundedSkewSSYT n μ lam × YoungDiagram.BoundedSkewDualSSYT 1 μ ⊥ //
          ∑ i : Fin n, x.2.1.1 i 0 = k} ≃
      {y : Σ ν : YoungDiagram,
        TauCeti.BoundedSkewSSYT n ⊥ ν × YoungDiagram.BoundedSkewDualSSYT 1 lam ν //
          y.1.card = lam.card + k} :=
    Equiv.subtypeEquiv (skewDualRSKEquiv Fstar n 1 lam ⊥) fun ⟨μ, B, S, T0⟩ ↦ by
      have hμ : μ = ⊥ := YoungDiagram.ext (Finset.eq_empty_iff_forall_notMem.mpr fun p hp ↦
        YoungDiagram.notMem_bot p (T0.1.le ((YoungDiagram.mem_cells _).mp hp)))
      subst hμ
      have hwt := weight_skewDualRSKEquiv_snd Fstar B S T0 0
      have hQ0 : (skewDualRSKEquiv Fstar n 1 lam ⊥ ⟨⊥, B, S, T0⟩).2.2.weight 0 =
          (skewDualRSKEquiv Fstar n 1 lam ⊥ ⟨⊥, B, S, T0⟩).1.card - lam.card := by
        have hsum := YoungDiagram.BoundedSkewDualSSYT.sum_weight
          (skewDualRSKEquiv Fstar n 1 lam ⊥ ⟨⊥, B, S, T0⟩).2.2
        rw [Fin.sum_univ_one] at hsum; exact hsum
      have hT0c : T0.weight 0 = 0 := by
        have hsum := YoungDiagram.BoundedSkewDualSSYT.sum_weight T0
        rw [Fin.sum_univ_one] at hsum; rw [hsum]; simp [YoungDiagram.card]
      have hle : lam.card ≤ (skewDualRSKEquiv Fstar n 1 lam ⊥ ⟨⊥, B, S, T0⟩).1.card :=
        Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr
          (skewDualRSKEquiv Fstar n 1 lam ⊥ ⟨⊥, B, S, T0⟩).2.2.1.le)
      rw [hQ0, hT0c, zero_add] at hwt; rw [← hwt]; omega
  let e3 : {y : Σ ν : YoungDiagram,
        TauCeti.BoundedSkewSSYT n ⊥ ν × YoungDiagram.BoundedSkewDualSSYT 1 lam ν //
          y.1.card = lam.card + k} ≃
      Σ ν : {ν // ν.IsVerticalStrip lam ∧ ν.card = lam.card + k}, TauCeti.BoundedSSYT n ν.1 :=
    { toFun := fun ⟨⟨ν, P, Q⟩, hcard⟩ ↦
        ⟨⟨ν, by
            have ch := (YoungDiagram.verticalChainEquivBoundedSkewDualSSYT 1 lam ν).symm Q
            have h := ch.2.2.2 0
            rw [Fin.succ_zero_eq_one, show (1 : Fin 2) = Fin.last 1 from rfl,
              Fin.castSucc_zero, ch.2.1, ch.2.2.1] at h
            exact h, hcard⟩,
          TauCeti.BoundedSkewSSYT.botEquiv n ν P⟩
      invFun := fun ⟨⟨ν, hvert, hcard⟩, P⟩ ↦
        ⟨⟨ν, (TauCeti.BoundedSkewSSYT.botEquiv n ν).symm P,
          YoungDiagram.verticalChainEquivBoundedSkewDualSSYT 1 lam ν
            ⟨Fin.cases lam (fun _ ↦ ν), rfl, rfl, fun i ↦ by
              rcases Fin.eq_zero i with rfl; exact hvert⟩⟩, hcard⟩
      left_inv := by
        rintro ⟨⟨ν, P, Q⟩, hcard⟩
        refine Subtype.ext (Sigma.ext rfl (heq_of_eq (Prod.ext (by simp) ?_)))
        let ch := (YoungDiagram.verticalChainEquivBoundedSkewDualSSYT 1 lam ν).symm Q
        have hch : (⟨Fin.cases lam (fun _ ↦ ν), rfl, rfl, fun i ↦ by
            rcases Fin.eq_zero i with rfl
            have h := ch.2.2.2 0
            rw [Fin.succ_zero_eq_one, show (1 : Fin 2) = Fin.last 1 from rfl,
              Fin.castSucc_zero, ch.2.1, ch.2.2.1] at h
            exact h⟩ :
            YoungDiagram.VerticalStripChain 1 lam ν) = ch :=
          Subtype.ext (funext fun k ↦ by
            rcases k with ⟨_ | _ | k, hk⟩
            · exact ch.2.1.symm
            · exact ch.2.2.1.symm
            · omega)
        apply (YoungDiagram.verticalChainEquivBoundedSkewDualSSYT 1 lam ν).symm.injective
        rw [Equiv.symm_apply_apply]; exact hch
      right_inv := fun ⟨⟨ν, hvert, hcard⟩, P⟩ ↦ Sigma.ext rfl (heq_of_eq (by simp)) }
  exact e1.trans (e2.trans e3)

/-- Weight preservation of `dualPieriBijection`: for every `i : Fin n`, the count of `i` in the
output tableau equals `T.weight i + (if i ∈ S then 1 else 0)`. -/
theorem weight_dualPieriBijection (Fstar : LocalDualGrowthRules) (n : ℕ) (lam : YoungDiagram)
    (k : ℕ) (T : TauCeti.BoundedSSYT n lam) (S : {S : Finset (Fin n) // S.card = k}) (i : Fin n) :
    (dualPieriBijection Fstar n lam k (T, S)).2.weight i =
      T.weight i + if i ∈ S.1 then 1 else 0 := by
  let x := skewDualRSKEquiv Fstar n 1 lam ⊥
    ⟨⊥, ⟨fun r (_ : Fin 1) ↦ if r ∈ S.1 then 1 else 0,
      fun r _ ↦ by dsimp only; split_ifs <;> omega⟩,
      (TauCeti.BoundedSkewSSYT.botEquiv n lam).symm T, default⟩
  change (TauCeti.BoundedSkewSSYT.botEquiv n x.1 x.2.1).weight i = _
  have hwt := weight_skewDualRSKEquiv_fst Fstar
    ⟨fun r (_ : Fin 1) ↦ if r ∈ S.1 then 1 else 0, fun r _ ↦ by dsimp only; split_ifs <;> omega⟩
    ((TauCeti.BoundedSkewSSYT.botEquiv n lam).symm T)
    (default : YoungDiagram.BoundedSkewDualSSYT 1 ⊥ ⊥) i
  rw [Fin.sum_univ_one] at hwt
  have hS : ((TauCeti.BoundedSkewSSYT.botEquiv n lam).symm T).weight i = T.weight i := by
    have h := DFunLike.congr_fun
      (TauCeti.BoundedSkewSSYT.weight_botEquiv ((TauCeti.BoundedSkewSSYT.botEquiv n lam).symm T))
      i
    rw [Equiv.apply_symm_apply] at h; exact h.symm
  rw [DFunLike.congr_fun (TauCeti.BoundedSkewSSYT.weight_botEquiv x.2.1) i, hwt, hS]

end Papers.arxiv_2404_04014
