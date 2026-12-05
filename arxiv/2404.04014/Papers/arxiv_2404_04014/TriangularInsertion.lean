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
public import Papers.arxiv_2404_04014.TriangularChainEquiv
public import Papers.arxiv_2404_04014.PartitionFamilies
public import Papers.arxiv_2404_04014.AsymOnePartitions
public import Papers.arxiv_2404_04014.AsymNegOneDown

/-!
# Two-Step Triangular Insertion, Erratum 3, and Remark 3.5 Item (2)

Formalization of the two-step triangular (dual) column insertion algorithms (`triInsertColumn`,
`triDualInsertColumn`, `triInsertAll`, `triDualInsertAll`), their exact agreement with triangular
(dual) growth diagrams (`triInsertColumn_eq_step`, `triDualInsertColumn_eq_step`,
`triInsertAll_eq_diagram`, `triDualInsertAll_eq_diagram`), the Erratum 3 counterexample and sharp
repair for Step 2 (`erratum3_triangular_insertion_step2`), and Remark 3.5 Item (2) relating
symmetric-matrix RSK to triangular growth diagrams for `X = ℙ` in Florian Schreier-Aigner, *Growth
diagram proofs for the Littlewood identities*, `arXiv:2404.04014v1`
(`Littlewood_revisited.tex`, Section 3.2). All declarations in this
module rely only on standard Lean axioms.
-/

public section
open scoped BigOperators
namespace Papers.arxiv_2404_04014

/-! ### Tableau–Chain Helpers and Two-Step Triangular (Dual) Insertion -/

/-- Convert a `BoundedSSYT m μ` into a straight horizontal-strip chain `⊥ = c₀ ≺ ⋯ ≺ c_m = μ`. -/
def ssytToChain {m : ℕ} {μ : YoungDiagram} (T : TauCeti.BoundedSSYT m μ) :
    YoungDiagram.HorizontalStripChain m ⊥ μ :=
  (YoungDiagram.horizontalChainEquivBoundedSkewSSYT m ⊥ μ).symm
    ((TauCeti.BoundedSkewSSYT.botEquiv m μ).symm T)

theorem ssytToChain_def {m : ℕ} {μ : YoungDiagram} (T : TauCeti.BoundedSSYT m μ) :
    ssytToChain T = (YoungDiagram.horizontalChainEquivBoundedSkewSSYT m ⊥ μ).symm
      ((TauCeti.BoundedSkewSSYT.botEquiv m μ).symm T) := by rfl

/-- Convert a straight horizontal-strip chain `⊥ = c₀ ≺ ⋯ ≺ c_m = μ` into a `BoundedSSYT m μ`. -/
def chainToSSYT {m : ℕ} {μ : YoungDiagram}
    (c : YoungDiagram.HorizontalStripChain m ⊥ μ) : TauCeti.BoundedSSYT m μ :=
  TauCeti.BoundedSkewSSYT.botEquiv m μ (YoungDiagram.horizontalChainEquivBoundedSkewSSYT m ⊥ μ c)

theorem chainToSSYT_def {m : ℕ} {μ : YoungDiagram}
    (c : YoungDiagram.HorizontalStripChain m ⊥ μ) :
    chainToSSYT c = TauCeti.BoundedSkewSSYT.botEquiv m μ
      (YoungDiagram.horizontalChainEquivBoundedSkewSSYT m ⊥ μ c) := by rfl

@[simp] theorem chainToSSYT_ssytToChain {m : ℕ} {μ : YoungDiagram}
    (T : TauCeti.BoundedSSYT m μ) : chainToSSYT (ssytToChain T) = T := by
  simp [chainToSSYT, ssytToChain]

@[simp] theorem ssytToChain_chainToSSYT {m : ℕ} {μ : YoungDiagram}
    (c : YoungDiagram.HorizontalStripChain m ⊥ μ) : ssytToChain (chainToSSYT c) = c := by
  simp [chainToSSYT, ssytToChain]

theorem chainToSSYT_apply {m : ℕ} {μ : YoungDiagram}
    (c : YoungDiagram.HorizontalStripChain m ⊥ μ) (r k : ℕ) :
    (chainToSSYT c).1 r k = if (r, k) ∈ μ then
      (Finset.univ.filter fun t : Fin m ↦ (r, k) ∉ c.1 t.succ).card else 0 := by
  rw [chainToSSYT, TauCeti.BoundedSkewSSYT.botEquiv_apply,
    YoungDiagram.horizontalChainEquivBoundedSkewSSYT_apply]
  simp [YoungDiagram.mem_cells]

private theorem card_mono_yd {μ ν : YoungDiagram} (h : μ ≤ ν) : μ.card ≤ ν.card :=
  Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr h)

private def botHoriz1 : YoungDiagram.HorizontalStripChain 1 ⊥ ⊥ :=
  ⟨fun _ ↦ ⊥, rfl, rfl, fun _ ↦ YoungDiagram.interlacedBy_iff.mpr fun _ ↦ ⟨by simp, le_rfl⟩⟩

private def botVert1 : YoungDiagram.VerticalStripChain 1 ⊥ ⊥ :=
  ⟨fun _ ↦ ⊥, rfl, rfl, fun _ ↦ YoungDiagram.isVerticalStrip_iff.mpr fun _ ↦ ⟨le_rfl, by simp⟩⟩

private theorem boundedSSYT_ext {n : ℕ} {μ : YoungDiagram} {T₁ T₂ : TauCeti.BoundedSSYT n μ}
    (h : ∀ r c, T₁.1 r c = T₂.1 r c) : T₁ = T₂ :=
  Subtype.ext (DFunLike.ext _ _ fun r ↦ funext fun c ↦ h r c)

private theorem boundedSSYT_heq {n : ℕ} {μ₁ μ₂ : YoungDiagram} (hμ : μ₁ = μ₂)
    {T₁ : TauCeti.BoundedSSYT n μ₁} {T₂ : TauCeti.BoundedSSYT n μ₂}
    (h : ∀ r c, T₁.1 r c = T₂.1 r c) : HEq T₁ T₂ := by
  subst hμ; exact heq_of_eq (boundedSSYT_ext h)

private theorem chainToSSYT_extend_eq {m : ℕ} {lam ν : YoungDiagram}
    (c : YoungDiagram.HorizontalStripChain (m + 1) ⊥ ν) (hlam : c.1 (Fin.last m).castSucc = lam) :
    let hν : ν.InterlacedBy lam := by
      have h := c.2.2.2 (Fin.last m); rwa [Fin.succ_last, c.2.2.1, hlam] at h
    let c₀ : YoungDiagram.HorizontalStripChain m ⊥ lam :=
      ⟨fun r ↦ c.1 r.castSucc, c.2.1, hlam, fun r ↦ c.2.2.2 r.castSucc⟩
    chainToSSYT c = TauCeti.BoundedSSYT.extend hν (chainToSSYT c₀) := by
  intro hν c₀
  refine boundedSSYT_ext fun r k ↦ ?_
  rw [chainToSSYT_apply, TauCeti.BoundedSSYT.extend_apply, chainToSSYT_apply]
  have hmono : ∀ a b : Fin (m + 2), a ≤ b → c.1 a ≤ c.1 b := by
    intro a b hab
    have hstep : ∀ d (hd : a.1 + d ≤ m + 1),
        c.1 a ≤ c.1 ⟨a.1 + d, Nat.lt_succ_of_le hd⟩ := by
      intro d; induction d with
      | zero => intro _; exact le_rfl
      | succ d ih =>
        intro hd
        let idx : Fin (m + 1) := ⟨a.1 + d, by omega⟩
        exact (ih (by omega)).trans (c.2.2.2 idx).le
    have := hstep (b.1 - a.1) (by omega)
    have hb : (⟨a.1 + (b.1 - a.1), by omega⟩ : Fin (m + 2)) = b := Fin.ext (by dsimp; omega)
    rwa [hb] at this
  by_cases hmem : (r, k) ∈ lam
  · have hνm : (r, k) ∈ ν := hν.le hmem
    simp only [hνm, hmem, ite_true]
    have hlast : (r, k) ∈ c.1 (Fin.last m).succ := by
      rw [Fin.succ_last, c.2.2.1]; exact hνm
    have hfilt : (Finset.univ.filter fun t : Fin (m + 1) ↦ (r, k) ∉ c.1 t.succ) =
        (Finset.univ.filter fun t : Fin m ↦ (r, k) ∉ c₀.1 t.succ).map Fin.castSuccEmb := by
      ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Fin.coe_castSuccEmb]
      refine Fin.lastCases ?_ (fun t' ↦ ?_) t
      · simp only [hlast, not_true_eq_false, false_iff]
        rintro ⟨a, _, ha⟩; exact (Fin.castSucc_lt_last a).ne ha
      · simp only [Fin.castSucc_inj]
        exact ⟨fun h ↦ ⟨t', by simpa [c₀, Fin.castSucc_succ] using h, rfl⟩,
          fun ⟨a, ha, hEq⟩ ↦ by subst hEq; simpa [c₀, Fin.castSucc_succ] using ha⟩
    rw [hfilt, Finset.card_map]
  · simp only [hmem, ite_false]
    by_cases hνm : (r, k) ∈ ν
    · simp only [hνm, ite_true]
      have hnot : ∀ t : Fin m, (r, k) ∉ c.1 t.castSucc.succ := fun t hm ↦ hmem <| by
        rw [← hlam]; exact hmono t.castSucc.succ (Fin.last m).castSucc (by simp [Fin.le_def]) hm
      have hlast : (r, k) ∈ c.1 (Fin.last m).succ := by rw [Fin.succ_last, c.2.2.1]; exact hνm
      have hfilt : (Finset.univ.filter fun t : Fin (m + 1) ↦ (r, k) ∉ c.1 t.succ) =
          Finset.univ.map Fin.castSuccEmb := by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Fin.coe_castSuccEmb]
        refine Fin.lastCases ?_ (fun t' ↦ ?_) t
        · simp only [hlast, not_true_eq_false, false_iff]
          rintro ⟨a, ha⟩; exact (Fin.castSucc_lt_last a).ne ha
        · exact ⟨fun _ ↦ ⟨t', rfl⟩, fun _ ↦ hnot t'⟩
      rw [hfilt, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    · simp only [hνm, ite_false]

private theorem card_last_fillSkewGrowth_col (F : LocalGrowthRules) {m : ℕ} {μ : YoungDiagram}
    (T_chain : YoungDiagram.HorizontalStripChain m ⊥ μ) (col : Fin m → ℕ) :
    (fillSkewGrowth F (fun r _ ↦ col r) T_chain botHoriz1 (Fin.last m) (Fin.last 1)).card =
      μ.card + ∑ r : Fin m, col r := by
  obtain ⟨hG, hL, hT⟩ := fillSkewGrowth_spec F (fun r _ ↦ col r) T_chain botHoriz1
  have hsk := (isSkewGrowth_def _ _ _ _).mp ((isGrowthDiagram_def _ _ _).mp hG).1
  have hc := hsk.2.2.2.2 (Fin.last m) (Fin.last 1)
  have hb1 : botHoriz1.1 (Fin.last 1) = ⊥ := rfl
  rw [hL (Fin.last m), hL 0, hT (Fin.last 1), hb1, T_chain.2.1, T_chain.2.2.1] at hc
  have hbot : (⊥ : YoungDiagram).card = 0 := by simp [YoungDiagram.card]
  have hsum : (∑ a : Fin m, ∑ b : Fin 1,
      if a.1 < (Fin.last m).1 ∧ b.1 < (Fin.last 1).1 then col a else 0) = ∑ r : Fin m, col r := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Fin.sum_univ_one]; simp [a.isLt]
  rw [hbot, hsum] at hc; omega

private theorem card_last_fillSkewDualGrowth_col (Fstar : LocalDualGrowthRules) {m : ℕ}
    {μ : YoungDiagram} (T_chain : YoungDiagram.HorizontalStripChain m ⊥ μ)
    (col : Fin m → ℕ) (hcol : ∀ r, col r ≤ 1) :
    (fillSkewDualGrowth Fstar (fun r _ ↦ col r) (fun r _ ↦ hcol r) T_chain botVert1
        (Fin.last m) (Fin.last 1)).card =
      μ.card + ∑ r : Fin m, col r := by
  obtain ⟨hG, hL, hT⟩ := fillSkewDualGrowth_spec Fstar (fun r _ ↦ col r) (fun r _ ↦ hcol r)
    T_chain botVert1
  have hsk := (isSkewDualGrowth_def _ _ _ _).mp ((isDualGrowthDiagram_def _ _ _).mp hG).1
  have hc := hsk.2.2.2.2.2 (Fin.last m) (Fin.last 1)
  have hb1 : botVert1.1 (Fin.last 1) = ⊥ := rfl
  rw [hL (Fin.last m), hL 0, hT (Fin.last 1), hb1, T_chain.2.1, T_chain.2.2.1] at hc
  have hbot : (⊥ : YoungDiagram).card = 0 := by simp [YoungDiagram.card]
  have hsum : (∑ a : Fin m, ∑ b : Fin 1,
      if a.1 < (Fin.last m).1 ∧ b.1 < (Fin.last 1).1 then col a else 0) = ∑ r : Fin m, col r := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Fin.sum_univ_one]; simp [a.isLt]
  rw [hbot, hsum] at hc; omega

/-- Step 1 of two-step triangular `F`-insertion: 1-column `F`-growth diagram for column `col`. -/
noncomputable def triInsertStep1Grid (F : LocalGrowthRules) {m : ℕ} {μ : YoungDiagram}
    (T : TauCeti.BoundedSSYT m μ) (col : Fin m → ℕ) : Fin (m + 1) → Fin 2 → YoungDiagram :=
  fillSkewGrowth F (fun r _ ↦ col r) (ssytToChain T) botHoriz1

/-- Restricted tableau `T̂` on entries `< m` produced by Step 1 of triangular `F`-insertion. -/
noncomputable def triInsertStep1 (F : LocalGrowthRules) {m : ℕ} {μ : YoungDiagram}
    (T : TauCeti.BoundedSSYT m μ) (col : Fin m → ℕ) :
    Σ lam : {lam // lam.InterlacedBy μ}, TauCeti.BoundedSSYT m lam.1 :=
  let Λ := triInsertStep1Grid F T col
  let hsp := fillSkewGrowth_spec F (fun r _ ↦ col r) (ssytToChain T) botHoriz1
  let hsk := (isSkewGrowth_def _ _ _ _).mp ((isGrowthDiagram_def _ _ _).mp hsp.1).1
  ⟨⟨Λ (Fin.last m) (Fin.last 1), by
      have hH : (fillSkewGrowth F (fun r _ ↦ col r) (ssytToChain T) botHoriz1
          (Fin.last m) (Fin.last 1)).InterlacedBy
          (fillSkewGrowth F (fun r _ ↦ col r) (ssytToChain T) botHoriz1 (Fin.last m) 0) :=
        hsk.2.2.2.1 (Fin.last m) 0
      rwa [hsp.2.1 (Fin.last m), (ssytToChain T).2.2.1] at hH⟩,
    chainToSSYT ⟨fun r ↦ Λ r (Fin.last 1), hsp.2.2 (Fin.last 1), rfl,
      fun r ↦ hsk.2.2.1 r (Fin.last 1)⟩⟩

theorem card_triInsertStep1 (F : LocalGrowthRules) {m : ℕ} {μ : YoungDiagram}
    (T : TauCeti.BoundedSSYT m μ) (col : Fin m → ℕ) :
    (triInsertStep1 F T col).1.1.card = μ.card + ∑ r : Fin m, col r :=
  card_last_fillSkewGrowth_col F (ssytToChain T) col

/-- Growth-diagram specification for the Step 1 grid `triInsertStep1Grid`. -/
theorem triInsertStep1Grid_spec (F : LocalGrowthRules) {m : ℕ} {μ : YoungDiagram}
    (T : TauCeti.BoundedSSYT m μ) (col : Fin m → ℕ) :
    IsGrowthDiagram F (fun r _ ↦ col r) (triInsertStep1Grid F T col) ∧
      (∀ r : Fin (m + 1), triInsertStep1Grid F T col r 0 = (ssytToChain T).1 r) ∧
      (∀ b : Fin 2, triInsertStep1Grid F T col 0 b = ⊥) :=
  fillSkewGrowth_spec F (fun r _ ↦ col r) (ssytToChain T) botHoriz1

/-- Chain characterization of `triInsertStep1` along the rightmost column of its grid. -/
theorem ssytToChain_triInsertStep1 (F : LocalGrowthRules) {m : ℕ} {μ : YoungDiagram}
    (T : TauCeti.BoundedSSYT m μ) (col : Fin m → ℕ) (r : Fin (m + 1)) :
    (ssytToChain (triInsertStep1 F T col).2).1 r = triInsertStep1Grid F T col r (Fin.last 1) := by
  dsimp only [triInsertStep1]; rw [ssytToChain_chainToSSYT]

/-- Two-step triangular column `F`-insertion (`Section 3.2`, Steps 1–2): Step 1 performs 1-column
`F`-insertion of `col`, and Step 2 applies `F.projRule` with `k = |lam / μ| + diag` and places
entry `m` in the horizontal strip `ν \ lam`. -/
noncomputable def triInsertColumn {X : Set YoungDiagram}
    {indexSet : YoungDiagram → ℕ → Finset ℕ} (F : LocalTriangularGrowthRules X indexSet)
    {m : ℕ} {μ : YoungDiagram} (hμ : μ ∈ X) (T : TauCeti.BoundedSSYT m μ)
    (col : Fin m → ℕ) (diag : ℕ) (hdiag : ∀ lam d, d ∈ indexSet lam (d + diag)) :
    Σ ν : {ν // ν ∈ X}, TauCeti.BoundedSSYT (m + 1) ν.1 :=
  let s1 := triInsertStep1 F.toLocalGrowthRules T col
  let lam := s1.1.1
  let hlam : lam.InterlacedBy μ := s1.1.2
  let k := (lam.card - μ.card) + diag
  have hmem : μ ∈ projDownUnion X indexSet lam k := mem_projDownUnion_iff_card.mpr
    ⟨hμ, hlam, lam.card - μ.card, hdiag lam (lam.card - μ.card),
      by have := card_mono_yd hlam.le; omega⟩
  let ν := F.projRule lam k ⟨μ, hmem⟩
  ⟨⟨ν.1, (mem_projUpSet.mp ν.2).1⟩, TauCeti.BoundedSSYT.extend (mem_projUpSet.mp ν.2).2.1 s1.2⟩

private theorem triInsertColumn_apply {X : Set YoungDiagram}
    {indexSet : YoungDiagram → ℕ → Finset ℕ} (F : LocalTriangularGrowthRules X indexSet)
    {m : ℕ} {μ : YoungDiagram} (hμ : μ ∈ X) (T : TauCeti.BoundedSSYT m μ)
    (col : Fin m → ℕ) (diag : ℕ) (hdiag : ∀ lam d, d ∈ indexSet lam (d + diag))
    (r k : ℕ) :
    (triInsertColumn F hμ T col diag hdiag).2.1 r k =
      if (r, k) ∈ (triInsertStep1 F.toLocalGrowthRules T col).1.1 then
        (triInsertStep1 F.toLocalGrowthRules T col).2.1 r k
      else if (r, k) ∈ (triInsertColumn F hμ T col diag hdiag).1.1 then m else 0 := by
  dsimp only [triInsertColumn]
  exact TauCeti.BoundedSSYT.extend_apply _ _ r k

/-- Explicit Step 2 cell characterization for `triInsertColumn`: entries on `lam` equal Step 1,
entries on `ν \ lam` equal `m`, `|ν \ lam| = k = |lam / μ| + diag = (∑ r, col r) + diag`, and
`restrictShape` recovers `lam`. -/
theorem triInsertColumn_step2_spec {X : Set YoungDiagram}
    {indexSet : YoungDiagram → ℕ → Finset ℕ} (F : LocalTriangularGrowthRules X indexSet)
    {m : ℕ} {μ : YoungDiagram} (hμ : μ ∈ X) (T : TauCeti.BoundedSSYT m μ)
    (col : Fin m → ℕ) (diag : ℕ) (hdiag : ∀ lam d, d ∈ indexSet lam (d + diag)) :
    let s1 := triInsertStep1 F.toLocalGrowthRules T col
    let res := triInsertColumn F hμ T col diag hdiag
    let k := (s1.1.1.card - μ.card) + diag
    k = (∑ r : Fin m, col r) + diag ∧
    res.1.1.InterlacedBy s1.1.1 ∧
    (res.1.1.cells \ s1.1.1.cells).card = k ∧
    TauCeti.BoundedSSYT.restrictShape res.2 = s1.1.1 ∧
    (∀ r c, (r, c) ∈ s1.1.1 → res.2.1 r c = s1.2.1 r c) ∧
    (∀ r c, (r, c) ∈ res.1.1.cells \ s1.1.1.cells → res.2.1 r c = m) := by
  intro s1 res k
  have hk_card := card_triInsertStep1 F.toLocalGrowthRules T col
  have hle1 := card_mono_yd s1.1.2.le
  have hmem : μ ∈ projDownUnion X indexSet s1.1.1 k := mem_projDownUnion_iff_card.mpr
    ⟨hμ, s1.1.2, s1.1.1.card - μ.card, hdiag s1.1.1 (s1.1.1.card - μ.card), by omega⟩
  have hν := mem_projUpSet.mp (F.projRule s1.1.1 k ⟨μ, hmem⟩).2
  have hsub : s1.1.1.cells ⊆ res.1.1.cells := YoungDiagram.cells_subset_iff.mpr hν.2.1.le
  dsimp only [s1, res, k] at hk_card hle1 hν ⊢
  refine ⟨by omega, hν.2.1, ?_, TauCeti.BoundedSSYT.restrictShape_extend _ _,
    fun r c hrc ↦ ?_, fun r c hrc ↦ ?_⟩
  · rw [Finset.card_sdiff_of_subset hsub]
    have hle := card_mono_yd hν.2.1.le
    have := hν.2.2
    change (triInsertColumn F hμ T col diag hdiag).1.1.card -
      (triInsertStep1 F.toLocalGrowthRules T col).1.1.card = _
    change (triInsertColumn F hμ T col diag hdiag).1.1.card = _ at this
    omega
  · rw [triInsertColumn_apply]; simp only [hrc, ite_true]
  · rw [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells] at hrc
    rw [triInsertColumn_apply]; simp only [hrc.1, hrc.2, ite_true, ite_false]

/-- Step 1 of two-step triangular dual `F*`-insertion: 1-column dual growth diagram for `col`. -/
noncomputable def triDualInsertStep1Grid (Fstar : LocalDualGrowthRules) {m : ℕ} {μ : YoungDiagram}
    (T : TauCeti.BoundedSSYT m μ) (col : Fin m → ℕ) (hcol : ∀ r, col r ≤ 1) :
    Fin (m + 1) → Fin 2 → YoungDiagram :=
  fillSkewDualGrowth Fstar (fun r _ ↦ col r) (fun r _ ↦ hcol r) (ssytToChain T) botVert1

/-- Restricted tableau `T̂` on entries `< m` produced by Step 1 of triangular dual insertion. -/
noncomputable def triDualInsertStep1 (Fstar : LocalDualGrowthRules) {m : ℕ} {μ : YoungDiagram}
    (T : TauCeti.BoundedSSYT m μ) (col : Fin m → ℕ) (hcol : ∀ r, col r ≤ 1) :
    Σ lam : {lam // lam.IsVerticalStrip μ}, TauCeti.BoundedSSYT m lam.1 :=
  let Λ := triDualInsertStep1Grid Fstar T col hcol
  let hsp := fillSkewDualGrowth_spec Fstar (fun r _ ↦ col r) (fun r _ ↦ hcol r)
    (ssytToChain T) botVert1
  let hsk := (isSkewDualGrowth_def _ _ _ _).mp ((isDualGrowthDiagram_def _ _ _).mp hsp.1).1
  ⟨⟨Λ (Fin.last m) (Fin.last 1), by
      have hH : (fillSkewDualGrowth Fstar (fun r _ ↦ col r) (fun r _ ↦ hcol r) (ssytToChain T)
          botVert1 (Fin.last m) (Fin.last 1)).IsVerticalStrip
          (fillSkewDualGrowth Fstar (fun r _ ↦ col r) (fun r _ ↦ hcol r) (ssytToChain T)
            botVert1 (Fin.last m) 0) :=
        hsk.2.2.2.2.1 (Fin.last m) 0
      rwa [hsp.2.1 (Fin.last m), (ssytToChain T).2.2.1] at hH⟩,
    chainToSSYT ⟨fun r ↦ Λ r (Fin.last 1), hsp.2.2 (Fin.last 1), rfl,
      fun r ↦ hsk.2.2.2.1 r (Fin.last 1)⟩⟩

theorem card_triDualInsertStep1 (Fstar : LocalDualGrowthRules) {m : ℕ} {μ : YoungDiagram}
    (T : TauCeti.BoundedSSYT m μ) (col : Fin m → ℕ) (hcol : ∀ r, col r ≤ 1) :
    (triDualInsertStep1 Fstar T col hcol).1.1.card = μ.card + ∑ r : Fin m, col r :=
  card_last_fillSkewDualGrowth_col Fstar (ssytToChain T) col hcol

/-- Dual growth-diagram specification for the Step 1 grid `triDualInsertStep1Grid`. -/
theorem triDualInsertStep1Grid_spec (Fstar : LocalDualGrowthRules) {m : ℕ} {μ : YoungDiagram}
    (T : TauCeti.BoundedSSYT m μ) (col : Fin m → ℕ) (hcol : ∀ r, col r ≤ 1) :
    IsDualGrowthDiagram Fstar (fun r _ ↦ col r) (triDualInsertStep1Grid Fstar T col hcol) ∧
      (∀ r : Fin (m + 1), triDualInsertStep1Grid Fstar T col hcol r 0 = (ssytToChain T).1 r) ∧
      (∀ b : Fin 2, triDualInsertStep1Grid Fstar T col hcol 0 b = ⊥) :=
  fillSkewDualGrowth_spec Fstar (fun r _ ↦ col r) (fun r _ ↦ hcol r) (ssytToChain T) botVert1

/-- Chain characterization of `triDualInsertStep1` along the rightmost column of its grid. -/
theorem ssytToChain_triDualInsertStep1 (Fstar : LocalDualGrowthRules) {m : ℕ} {μ : YoungDiagram}
    (T : TauCeti.BoundedSSYT m μ) (col : Fin m → ℕ) (hcol : ∀ r, col r ≤ 1)
    (r : Fin (m + 1)) :
    (ssytToChain (triDualInsertStep1 Fstar T col hcol).2).1 r =
      triDualInsertStep1Grid Fstar T col hcol r (Fin.last 1) := by
  dsimp only [triDualInsertStep1]; rw [ssytToChain_chainToSSYT]

/-- Two-step triangular dual column `F*`-insertion (`Section 3.2`, Steps 1–2): Step 1 performs
1-column dual `F*`-insertion of `{0, 1}` column `col`, and Step 2 applies `Fstar.projRule` with
`k = |lam / μ| + diag` and places entry `m` in the horizontal strip `ν \ lam`. -/
noncomputable def triDualInsertColumn {X : Set YoungDiagram}
    {indexSet : YoungDiagram → ℕ → Finset ℕ} (Fstar : LocalTriangularDualGrowthRules X indexSet)
    {m : ℕ} {μ : YoungDiagram} (hμ : μ ∈ X) (T : TauCeti.BoundedSSYT m μ)
    (col : Fin m → ℕ) (hcol : ∀ r, col r ≤ 1) (diag : ℕ)
    (hdiag : ∀ lam d, d ∈ indexSet lam (d + diag)) :
    Σ ν : {ν // ν ∈ X}, TauCeti.BoundedSSYT (m + 1) ν.1 :=
  let s1 := triDualInsertStep1 Fstar.toLocalDualGrowthRules T col hcol
  let lam := s1.1.1
  let hlam : lam.IsVerticalStrip μ := s1.1.2
  let k := (lam.card - μ.card) + diag
  have hmem : μ ∈ projDualDownUnion X indexSet lam k := mem_projDualDownUnion_iff_card.mpr
    ⟨hμ, hlam, lam.card - μ.card, hdiag lam (lam.card - μ.card),
      by have := card_mono_yd hlam.le; omega⟩
  let ν := Fstar.projRule lam k ⟨μ, hmem⟩
  ⟨⟨ν.1, (mem_projUpSet.mp ν.2).1⟩, TauCeti.BoundedSSYT.extend (mem_projUpSet.mp ν.2).2.1 s1.2⟩

private theorem triDualInsertColumn_apply {X : Set YoungDiagram}
    {indexSet : YoungDiagram → ℕ → Finset ℕ} (Fstar : LocalTriangularDualGrowthRules X indexSet)
    {m : ℕ} {μ : YoungDiagram} (hμ : μ ∈ X) (T : TauCeti.BoundedSSYT m μ)
    (col : Fin m → ℕ) (hcol : ∀ r, col r ≤ 1) (diag : ℕ)
    (hdiag : ∀ lam d, d ∈ indexSet lam (d + diag)) (r k : ℕ) :
    (triDualInsertColumn Fstar hμ T col hcol diag hdiag).2.1 r k =
      if (r, k) ∈ (triDualInsertStep1 Fstar.toLocalDualGrowthRules T col hcol).1.1 then
        (triDualInsertStep1 Fstar.toLocalDualGrowthRules T col hcol).2.1 r k
      else if (r, k) ∈ (triDualInsertColumn Fstar hμ T col hcol diag hdiag).1.1 then m else 0 := by
  dsimp only [triDualInsertColumn]
  exact TauCeti.BoundedSSYT.extend_apply _ _ r k

/-- Explicit Step 2 cell characterization for `triDualInsertColumn`. -/
theorem triDualInsertColumn_step2_spec {X : Set YoungDiagram}
    {indexSet : YoungDiagram → ℕ → Finset ℕ} (Fstar : LocalTriangularDualGrowthRules X indexSet)
    {m : ℕ} {μ : YoungDiagram} (hμ : μ ∈ X) (T : TauCeti.BoundedSSYT m μ)
    (col : Fin m → ℕ) (hcol : ∀ r, col r ≤ 1) (diag : ℕ)
    (hdiag : ∀ lam d, d ∈ indexSet lam (d + diag)) :
    let s1 := triDualInsertStep1 Fstar.toLocalDualGrowthRules T col hcol
    let res := triDualInsertColumn Fstar hμ T col hcol diag hdiag
    let k := (s1.1.1.card - μ.card) + diag
    k = (∑ r : Fin m, col r) + diag ∧
    res.1.1.InterlacedBy s1.1.1 ∧
    (res.1.1.cells \ s1.1.1.cells).card = k ∧
    TauCeti.BoundedSSYT.restrictShape res.2 = s1.1.1 ∧
    (∀ r c, (r, c) ∈ s1.1.1 → res.2.1 r c = s1.2.1 r c) ∧
    (∀ r c, (r, c) ∈ res.1.1.cells \ s1.1.1.cells → res.2.1 r c = m) := by
  intro s1 res k
  have hk_card := card_triDualInsertStep1 Fstar.toLocalDualGrowthRules T col hcol
  have hle1 := card_mono_yd s1.1.2.le
  have hmem : μ ∈ projDualDownUnion X indexSet s1.1.1 k := mem_projDualDownUnion_iff_card.mpr
    ⟨hμ, s1.1.2, s1.1.1.card - μ.card, hdiag s1.1.1 (s1.1.1.card - μ.card), by omega⟩
  have hν := mem_projUpSet.mp (Fstar.projRule s1.1.1 k ⟨μ, hmem⟩).2
  have hsub : s1.1.1.cells ⊆ res.1.1.cells := YoungDiagram.cells_subset_iff.mpr hν.2.1.le
  dsimp only [s1, res, k] at hk_card hle1 hν ⊢
  refine ⟨by omega, hν.2.1, ?_, TauCeti.BoundedSSYT.restrictShape_extend _ _,
    fun r c hrc ↦ ?_, fun r c hrc ↦ ?_⟩
  · rw [Finset.card_sdiff_of_subset hsub]
    have hle := card_mono_yd hν.2.1.le
    have := hν.2.2
    change (triDualInsertColumn Fstar hμ T col hcol diag hdiag).1.1.card -
      (triDualInsertStep1 Fstar.toLocalDualGrowthRules T col hcol).1.1.card = _
    change (triDualInsertColumn Fstar hμ T col hcol diag hdiag).1.1.card = _ at this
    omega
  · rw [triDualInsertColumn_apply]; simp only [hrc, ite_true]
  · rw [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells] at hrc
    rw [triDualInsertColumn_apply]; simp only [hrc.1, hrc.2, ite_true, ite_false]

/-- Iterated prefix of `triInsertColumn` after inserting the first `k ≤ n` columns of `C`. -/
noncomputable def triInsertPrefix {X : Set YoungDiagram}
    {indexSet : YoungDiagram → ℕ → Finset ℕ} (F : LocalTriangularGrowthRules X indexSet)
    (hbot : (⊥ : YoungDiagram) ∈ X) {n : ℕ} (C : Fin n → Fin n → ℕ)
    (hdiag : IsValidTriDiag indexSet C) :
    (k : ℕ) → (hk : k ≤ n) → Σ ν : {ν // ν ∈ X}, TauCeti.BoundedSSYT k ν.1
  | 0, _ => ⟨⟨⊥, hbot⟩, default⟩
  | k + 1, hk =>
    let prev := triInsertPrefix F hbot C hdiag k (Nat.le_of_succ_le hk)
    let jF : Fin n := ⟨k, hk⟩
    triInsertColumn F prev.1.2 prev.2 (fun r : Fin k ↦ C ⟨r.1, by omega⟩ jF) (C jF jF)
      (isValidTriDiag_iff.mp hdiag jF)

/-- Full triangular `F`-insertion of all `n` columns of `C`. -/
noncomputable def triInsertAll {X : Set YoungDiagram}
    {indexSet : YoungDiagram → ℕ → Finset ℕ} (F : LocalTriangularGrowthRules X indexSet)
    (hbot : (⊥ : YoungDiagram) ∈ X) {n : ℕ} (C : Fin n → Fin n → ℕ)
    (hdiag : IsValidTriDiag indexSet C) :
    Σ ν : {ν // ν ∈ X}, TauCeti.BoundedSSYT n ν.1 :=
  triInsertPrefix F hbot C hdiag n le_rfl

/-- Iterated prefix of `triDualInsertColumn` after inserting the first `k ≤ n` columns of `C`. -/
noncomputable def triDualInsertPrefix {X : Set YoungDiagram}
    {indexSet : YoungDiagram → ℕ → Finset ℕ} (Fstar : LocalTriangularDualGrowthRules X indexSet)
    (hbot : (⊥ : YoungDiagram) ∈ X) {n : ℕ} (C : Fin n → Fin n → ℕ)
    (hoff : ∀ i j : Fin n, i.1 < j.1 → C i j ≤ 1) (hdiag : IsValidTriDiag indexSet C) :
    (k : ℕ) → (hk : k ≤ n) → Σ ν : {ν // ν ∈ X}, TauCeti.BoundedSSYT k ν.1
  | 0, _ => ⟨⟨⊥, hbot⟩, default⟩
  | k + 1, hk =>
    let prev := triDualInsertPrefix Fstar hbot C hoff hdiag k (Nat.le_of_succ_le hk)
    let jF : Fin n := ⟨k, hk⟩
    triDualInsertColumn Fstar prev.1.2 prev.2 (fun r : Fin k ↦ C ⟨r.1, by omega⟩ jF)
      (fun r ↦ hoff ⟨r.1, by omega⟩ jF r.2) (C jF jF) (isValidTriDiag_iff.mp hdiag jF)

/-- Full triangular dual `F*`-insertion of all `n` columns of `C`. -/
noncomputable def triDualInsertAll {X : Set YoungDiagram}
    {indexSet : YoungDiagram → ℕ → Finset ℕ} (Fstar : LocalTriangularDualGrowthRules X indexSet)
    (hbot : (⊥ : YoungDiagram) ∈ X) {n : ℕ} (C : Fin n → Fin n → ℕ)
    (hoff : ∀ i j : Fin n, i.1 < j.1 → C i j ≤ 1) (hdiag : IsValidTriDiag indexSet C) :
    Σ ν : {ν // ν ∈ X}, TauCeti.BoundedSSYT n ν.1 :=
  triDualInsertPrefix Fstar hbot C hoff hdiag n le_rfl

/-! ### Agreement of Two-Step Column Insertion with Triangular (Dual) Growth Diagrams -/

/-- Extract the `k`-th column horizontal-strip chain from a straight triangular diagram `Λ`. -/
def colChain {n : ℕ} (Λ : Fin (n + 1) → Fin (n + 1) → YoungDiagram)
    (h0 : ∀ j, Λ 0 j = ⊥)
    (hV : ∀ (i : Fin n) (j : Fin (n + 1)), i.1 < j.1 → (Λ i.succ j).InterlacedBy (Λ i.castSucc j))
    (k : ℕ) (hk : k ≤ n) :
    YoungDiagram.HorizontalStripChain k ⊥ (Λ ⟨k, Nat.lt_succ_of_le hk⟩ ⟨k, Nat.lt_succ_of_le hk⟩) :=
  ⟨fun r ↦ Λ ⟨r.1, by omega⟩ ⟨k, Nat.lt_succ_of_le hk⟩, h0 _, rfl,
    fun r ↦ hV ⟨r.1, by omega⟩ ⟨k, Nat.lt_succ_of_le hk⟩ r.2⟩

/-- Single-column agreement (`triInsertColumn_eq_step`): applying `triInsertColumn` to column `j`
of any straight triangular `F`-growth diagram `Λ` reproduces the exact intermediate shapes
`r ↦ Λ r j.succ`, outer shape `Λ j.succ j.succ`, and column tableau of `Λ`. -/
theorem triInsertColumn_eq_step {X : Set YoungDiagram}
    {indexSet : YoungDiagram → ℕ → Finset ℕ} {F : LocalTriangularGrowthRules X indexSet}
    {n : ℕ} {C : Fin n → Fin n → ℕ} {Λ : Fin (n + 1) → Fin (n + 1) → YoungDiagram}
    (hΛ : IsTriangularGrowthDiagram F C Λ) (h0 : ∀ j, Λ 0 j = ⊥)
    (j : Fin n) (hμ : Λ j.castSucc j.castSucc ∈ X)
    (hdiag : ∀ lam d, d ∈ indexSet lam (d + C j j)) :
    let hsk := (isSkewTriangularGrowth_def _ _ _).mp hΛ.isSkewTriangularGrowth
    let Tj : TauCeti.BoundedSSYT j.1 (Λ j.castSucc j.castSucc) :=
      chainToSSYT (colChain Λ h0 hsk.2.1 j.1 (Nat.le_of_lt j.2))
    let col : Fin j.1 → ℕ := fun r ↦ C ⟨r.1, by omega⟩ j
    let s1grid := triInsertStep1Grid F.toLocalGrowthRules Tj col
    let res := triInsertColumn F hμ Tj col (C j j) hdiag
    (∀ r : Fin (j.1 + 1), s1grid r (Fin.last 1) = Λ ⟨r.1, by omega⟩ j.succ) ∧
    res.1.1 = Λ j.succ j.succ ∧
    HEq res.2 (chainToSSYT (colChain Λ h0 hsk.2.1 (j.1 + 1) j.2)) := by
  intro hsk Tj col s1grid res
  have hΛ' := (isTriangularGrowthDiagram_def F C Λ).mp hΛ
  set sub : Fin (j.1 + 1) → Fin 2 → YoungDiagram := fun r b ↦
    if b.1 = 0 then Λ ⟨r.1, by omega⟩ j.castSucc else Λ ⟨r.1, by omega⟩ j.succ
  have hsub_L : ∀ r : Fin (j.1 + 1), sub r 0 = (ssytToChain Tj).1 r := fun r ↦ by
    simp only [sub, Fin.val_zero, ite_true, Tj, ssytToChain_chainToSSYT, colChain]; rfl
  have hsub_T : ∀ b : Fin 2, sub 0 b = botHoriz1.1 b := fun b ↦ by
    fin_cases b <;> simp [sub, botHoriz1, h0]
  have hsub_grid : IsGrowthDiagram F.toLocalGrowthRules (fun r _ ↦ col r) sub := by
    have hV : ∀ (r : Fin j.1) (b : Fin 2), (sub r.succ b).InterlacedBy (sub r.castSucc b) := by
      rintro r ⟨_ | _ | b, hb⟩
      · exact hsk.2.1 ⟨r.1, by omega⟩ j.castSucc (by dsimp; omega)
      · exact hsk.2.1 ⟨r.1, by omega⟩ j.succ (by dsimp; omega)
      · omega
    have hH : ∀ (r : Fin (j.1 + 1)) (b : Fin 1), (sub r b.succ).InterlacedBy (sub r b.castSucc) :=
      fun r ⟨b, hb⟩ ↦ by
        obtain rfl : b = 0 := by omega
        exact hsk.2.2.1 ⟨r.1, by omega⟩ j (by dsimp; omega)
    have hsq : ∀ (r : Fin j.1) (b : Fin 1), IsLocalGrowthSquare F.toLocalGrowthRules
        (sub r.castSucc b.castSucc) (sub r.castSucc b.succ)
        (sub r.succ b.castSucc) (sub r.succ b.succ) (col r) := fun r ⟨b, hb⟩ ↦ by
      obtain rfl : b = 0 := by omega
      rw [isLocalGrowthSquare_def]
      exact hΛ'.2.1 ⟨r.1, by omega⟩ j r.2
    have hcard : ∀ (r : Fin (j.1 + 1)) (b : Fin 2), (sub r b).card + (sub 0 0).card =
        (sub r 0).card + (sub 0 b).card +
          ∑ a : Fin j.1, ∑ c : Fin 1, if a.1 < r.1 ∧ c.1 < b.1 then col a else 0 := by
      intro r b; fin_cases b
      · simp [sub]
      · have hc1 := hsk.2.2.2 ⟨r.1, by omega⟩ j.succ (by change r.1 ≤ j.1 + 1; omega)
        have hc0 := hsk.2.2.2 ⟨r.1, by omega⟩ j.castSucc (by change r.1 ≤ j.1; omega)
        have htr := triArraySum_succ_right C (i := ⟨r.1, by omega⟩) (j := j)
          (by change r.1 ≤ j.1; omega)
        dsimp only at htr
        have h0mk : ∀ (h : 0 < n + 1) x, Λ ⟨0, h⟩ x = ⊥ := fun _ x ↦ h0 x
        have hbot : (⊥ : YoungDiagram).card = 0 := by simp [YoungDiagram.card]
        simp only [sub, Nat.one_ne_zero, ite_false, Fin.val_zero, ite_true, h0, h0mk, hbot]
          at hc1 hc0 ⊢
        have hsum1 : (∑ a : Fin j.1, ∑ c : Fin 1, if a.1 < r.1 ∧ c.1 < 1 then col a else 0) =
            ∑ k : Fin n, if k.1 < r.1 then C k j else 0 := by
          have hL1 : (∑ a : Fin j.1, ∑ c : Fin 1, if a.1 < r.1 ∧ c.1 < 1 then col a else 0) =
              ∑ a : Fin j.1, if a.1 < r.1 then C ⟨a.1, by omega⟩ j else 0 :=
            Finset.sum_congr rfl fun a _ ↦ by rw [Fin.sum_univ_one]; simp [col]
          rw [hL1, ← Finset.sum_filter, ← Finset.sum_filter]
          refine Finset.sum_bij (fun a _ ↦ ⟨a.1, by omega⟩) ?_ ?_ ?_ (fun _ _ ↦ rfl)
          · intro a ha; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢; exact ha
          · intro a₁ _ a₂ _ h; exact Fin.ext (Fin.mk.inj h)
          · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
            exact ⟨⟨k.1, by omega⟩, by simp [hk], Fin.ext rfl⟩
        rw [hsum1]; omega
    rw [isGrowthDiagram_def, isSkewGrowth_def]
    exact ⟨⟨fun _ ↦ rfl, fun _ ↦ rfl, hV, hH, hcard⟩, hsq⟩
  have hsp := fillSkewGrowth_spec F.toLocalGrowthRules (fun r _ ↦ col r) (ssytToChain Tj) botHoriz1
  have hgrid_eq : s1grid = sub := isGrowthDiagram_unique_of_top_left hsp.1 hsub_grid
    (fun r ↦ (hsp.2.1 r).trans (hsub_L r).symm) (fun b ↦ (hsp.2.2 b).trans (hsub_T b).symm)
  have hcol_eq : ∀ r : Fin (j.1 + 1), s1grid r (Fin.last 1) = Λ ⟨r.1, by omega⟩ j.succ := fun r ↦ by
    rw [hgrid_eq]; rfl
  have hlam_eq : (triInsertStep1 F.toLocalGrowthRules Tj col).1.1 = Λ j.castSucc j.succ :=
    hcol_eq (Fin.last j.1)
  obtain ⟨hmem_diag, hdiag_eq⟩ := hΛ'.2.2 j
  have hproj_congr : ∀ {lam₁ lam₂ : YoungDiagram} (hl : lam₁ = lam₂)
      (h1 : Λ j.castSucc j.castSucc ∈ projDownUnion X indexSet lam₁
        (lam₁.card - (Λ j.castSucc j.castSucc).card + C j j))
      (h2 : Λ j.castSucc j.castSucc ∈ projDownUnion X indexSet lam₂
        (lam₂.card - (Λ j.castSucc j.castSucc).card + C j j)),
      (F.projRule lam₁ _ ⟨Λ j.castSucc j.castSucc, h1⟩).1 =
        (F.projRule lam₂ _ ⟨Λ j.castSucc j.castSucc, h2⟩).1 := by
    rintro _ _ rfl _ _; rfl
  have hres_shape : res.1.1 = Λ j.succ j.succ :=
    (hproj_congr hlam_eq _ hmem_diag).trans hdiag_eq.symm
  refine ⟨hcol_eq, hres_shape, ?_⟩
  have hExt := chainToSSYT_extend_eq (colChain Λ h0 hsk.2.1 (j.1 + 1) j.2)
    (lam := Λ j.castSucc j.succ) rfl
  refine boundedSSYT_heq hres_shape fun r k ↦ ?_
  rw [hExt, TauCeti.BoundedSSYT.extend_apply]
  change (triInsertColumn F hμ Tj col (C j j) hdiag).2.1 r k = _
  rw [triInsertColumn_apply]
  have hs1_eq : ∀ r k, (triInsertStep1 F.toLocalGrowthRules Tj col).2.1 r k =
      (chainToSSYT ⟨fun t : Fin (j.1 + 1) ↦ (colChain Λ h0 hsk.2.1 (j.1 + 1) j.2).1 t.castSucc,
        (colChain Λ h0 hsk.2.1 (j.1 + 1) j.2).2.1, rfl,
        fun t ↦ (colChain Λ h0 hsk.2.1 (j.1 + 1) j.2).2.2.2 t.castSucc⟩).1 r k :=
    fun r k ↦ by
      rw [triInsertStep1, chainToSSYT_apply, chainToSSYT_apply]
      have hsh1 : triInsertStep1Grid F.toLocalGrowthRules Tj col (Fin.last j.1) (Fin.last 1) =
          Λ j.castSucc j.succ := hcol_eq (Fin.last j.1)
      by_cases hm : (r, k) ∈ Λ j.castSucc j.succ
      · have hm' : (r, k) ∈ triInsertStep1Grid F.toLocalGrowthRules Tj col
            (Fin.last j.1) (Fin.last 1) := hsh1.symm ▸ hm
        have hm'' : (r, k) ∈ (fun t : Fin (j.1 + 1) ↦
            (colChain Λ h0 hsk.2.1 (j.1 + 1) j.2).1 t.castSucc) (Fin.last j.1) := hm
        simp only [hm', hm'', ↓reduceIte]
        congr 1; ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have ht := hcol_eq t.succ
        change s1grid t.succ (Fin.last 1) = _ at ht
        change (r, k) ∉ s1grid t.succ (Fin.last 1) ↔
          (r, k) ∉ (colChain Λ h0 hsk.2.1 (j.1 + 1) j.2).1 t.castSucc.succ
        rw [ht]; rfl
      · have hm' : (r, k) ∉ triInsertStep1Grid F.toLocalGrowthRules Tj col
            (Fin.last j.1) (Fin.last 1) := hsh1.symm ▸ hm
        have hm'' : (r, k) ∉ (fun t : Fin (j.1 + 1) ↦
            (colChain Λ h0 hsk.2.1 (j.1 + 1) j.2).1 t.castSucc) (Fin.last j.1) := hm
        simp only [hm', hm'', ↓reduceIte]
  by_cases h1 : (r, k) ∈ (triInsertStep1 F.toLocalGrowthRules Tj col).1.1
  · have h1' : (r, k) ∈ Λ j.castSucc j.succ := hlam_eq ▸ h1
    simp only [h1, h1', ↓reduceIte]; exact hs1_eq r k
  · have h1' : (r, k) ∉ Λ j.castSucc j.succ := hlam_eq ▸ h1
    simp only [h1, h1', ↓reduceIte]
    by_cases h2 : (r, k) ∈ (triInsertColumn F hμ Tj col (C j j) hdiag).1.1
    · have h2' : (r, k) ∈ Λ ⟨j.1 + 1, Nat.lt_succ_of_le j.2⟩
          ⟨j.1 + 1, Nat.lt_succ_of_le j.2⟩ := hres_shape ▸ h2
      simp only [h2, h2', ↓reduceIte]
    · have h2' : (r, k) ∉ Λ ⟨j.1 + 1, Nat.lt_succ_of_le j.2⟩
          ⟨j.1 + 1, Nat.lt_succ_of_le j.2⟩ := hres_shape ▸ h2
      simp only [h2, h2', ↓reduceIte]

/-- Single-column dual agreement (`triDualInsertColumn_eq_step`): applying `triDualInsertColumn`
to column `j` of any straight triangular dual `F*`-growth diagram `Λ` reproduces the exact
intermediate shapes `r ↦ Λ r j.succ`, outer shape `Λ j.succ j.succ`, and column tableau of `Λ`. -/
theorem triDualInsertColumn_eq_step {X : Set YoungDiagram}
    {indexSet : YoungDiagram → ℕ → Finset ℕ} {Fstar : LocalTriangularDualGrowthRules X indexSet}
    {n : ℕ} {C : Fin n → Fin n → ℕ} {Λ : Fin (n + 1) → Fin (n + 1) → YoungDiagram}
    (hΛ : IsTriangularDualGrowthDiagram Fstar C Λ) (h0 : ∀ j, Λ 0 j = ⊥)
    (hoff : ∀ i j : Fin n, i.1 < j.1 → C i j ≤ 1)
    (j : Fin n) (hμ : Λ j.castSucc j.castSucc ∈ X)
    (hdiag : ∀ lam d, d ∈ indexSet lam (d + C j j)) :
    let hsk := (isSkewTriangularDualGrowth_def _ _ _).mp hΛ.isSkewTriangularDualGrowth
    let Tj : TauCeti.BoundedSSYT j.1 (Λ j.castSucc j.castSucc) :=
      chainToSSYT (colChain Λ h0 hsk.2.1 j.1 (Nat.le_of_lt j.2))
    let col : Fin j.1 → ℕ := fun r ↦ C ⟨r.1, by omega⟩ j
    let hcol : ∀ r : Fin j.1, col r ≤ 1 := fun r ↦ hoff ⟨r.1, by omega⟩ j r.2
    let s1grid := triDualInsertStep1Grid Fstar.toLocalDualGrowthRules Tj col hcol
    let res := triDualInsertColumn Fstar hμ Tj col hcol (C j j) hdiag
    (∀ r : Fin (j.1 + 1), s1grid r (Fin.last 1) = Λ ⟨r.1, by omega⟩ j.succ) ∧
    res.1.1 = Λ j.succ j.succ ∧
    HEq res.2 (chainToSSYT (colChain Λ h0 hsk.2.1 (j.1 + 1) j.2)) := by
  intro hsk Tj col hcol s1grid res
  have hΛ' := (isTriangularDualGrowthDiagram_def Fstar C Λ).mp hΛ
  set sub : Fin (j.1 + 1) → Fin 2 → YoungDiagram := fun r b ↦
    if b.1 = 0 then Λ ⟨r.1, by omega⟩ j.castSucc else Λ ⟨r.1, by omega⟩ j.succ
  have hsub_L : ∀ r : Fin (j.1 + 1), sub r 0 = (ssytToChain Tj).1 r := fun r ↦ by
    simp only [sub, Fin.val_zero, ite_true, Tj, ssytToChain_chainToSSYT, colChain]; rfl
  have hsub_T : ∀ b : Fin 2, sub 0 b = botVert1.1 b := fun b ↦ by
    fin_cases b <;> simp [sub, botVert1, h0]
  have hsub_grid : IsDualGrowthDiagram Fstar.toLocalDualGrowthRules (fun r _ ↦ col r) sub := by
    have hV : ∀ (r : Fin j.1) (b : Fin 2), (sub r.succ b).InterlacedBy (sub r.castSucc b) := by
      rintro r ⟨_ | _ | b, hb⟩
      · exact hsk.2.1 ⟨r.1, by omega⟩ j.castSucc (by dsimp; omega)
      · exact hsk.2.1 ⟨r.1, by omega⟩ j.succ (by dsimp; omega)
      · omega
    have hH : ∀ (r : Fin (j.1 + 1)) (b : Fin 1),
        (sub r b.succ).IsVerticalStrip (sub r b.castSucc) := fun r ⟨b, hb⟩ ↦ by
      obtain rfl : b = 0 := by omega
      exact hsk.2.2.1 ⟨r.1, by omega⟩ j (by dsimp; omega)
    have hsq : ∀ (r : Fin j.1) (b : Fin 1), IsLocalDualGrowthSquare Fstar.toLocalDualGrowthRules
        (sub r.castSucc b.castSucc) (sub r.castSucc b.succ)
        (sub r.succ b.castSucc) (sub r.succ b.succ) (col r) := fun r ⟨b, hb⟩ ↦ by
      obtain rfl : b = 0 := by omega
      rw [isLocalDualGrowthSquare_def]
      refine ⟨hcol r, ?_⟩
      exact hΛ'.2.1 ⟨r.1, by omega⟩ j r.2
    have hcard : ∀ (r : Fin (j.1 + 1)) (b : Fin 2), (sub r b).card + (sub 0 0).card =
        (sub r 0).card + (sub 0 b).card +
          ∑ a : Fin j.1, ∑ c : Fin 1, if a.1 < r.1 ∧ c.1 < b.1 then col a else 0 := by
      intro r b; fin_cases b
      · simp [sub]
      · have hc1 := hsk.2.2.2 ⟨r.1, by omega⟩ j.succ (by change r.1 ≤ j.1 + 1; omega)
        have hc0 := hsk.2.2.2 ⟨r.1, by omega⟩ j.castSucc (by change r.1 ≤ j.1; omega)
        have htr := triArraySum_succ_right C (i := ⟨r.1, by omega⟩) (j := j)
          (by change r.1 ≤ j.1; omega)
        dsimp only at htr
        have h0mk : ∀ (h : 0 < n + 1) x, Λ ⟨0, h⟩ x = ⊥ := fun _ x ↦ h0 x
        have hbot : (⊥ : YoungDiagram).card = 0 := by simp [YoungDiagram.card]
        simp only [sub, Nat.one_ne_zero, ite_false, Fin.val_zero, ite_true, h0, h0mk, hbot]
          at hc1 hc0 ⊢
        have hsum1 : (∑ a : Fin j.1, ∑ c : Fin 1, if a.1 < r.1 ∧ c.1 < 1 then col a else 0) =
            ∑ k : Fin n, if k.1 < r.1 then C k j else 0 := by
          have hL1 : (∑ a : Fin j.1, ∑ c : Fin 1, if a.1 < r.1 ∧ c.1 < 1 then col a else 0) =
              ∑ a : Fin j.1, if a.1 < r.1 then C ⟨a.1, by omega⟩ j else 0 :=
            Finset.sum_congr rfl fun a _ ↦ by rw [Fin.sum_univ_one]; simp [col]
          rw [hL1, ← Finset.sum_filter, ← Finset.sum_filter]
          refine Finset.sum_bij (fun a _ ↦ ⟨a.1, by omega⟩) ?_ ?_ ?_ (fun _ _ ↦ rfl)
          · intro a ha; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢; exact ha
          · intro a₁ _ a₂ _ h; exact Fin.ext (Fin.mk.inj h)
          · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
            exact ⟨⟨k.1, by omega⟩, by simp [hk], Fin.ext rfl⟩
        rw [hsum1]; omega
    rw [isDualGrowthDiagram_def, isSkewDualGrowth_def]
    exact ⟨⟨fun r _ ↦ hcol r, fun _ ↦ rfl, fun _ ↦ rfl, hV, hH, hcard⟩, hsq⟩
  have hsp := fillSkewDualGrowth_spec Fstar.toLocalDualGrowthRules (fun r _ ↦ col r)
    (fun r _ ↦ hcol r) (ssytToChain Tj) botVert1
  have hgrid_eq : s1grid = sub := isDualGrowthDiagram_unique_of_top_left hsp.1 hsub_grid
    (fun r ↦ (hsp.2.1 r).trans (hsub_L r).symm) (fun b ↦ (hsp.2.2 b).trans (hsub_T b).symm)
  have hcol_eq : ∀ r : Fin (j.1 + 1), s1grid r (Fin.last 1) = Λ ⟨r.1, by omega⟩ j.succ := fun r ↦ by
    rw [hgrid_eq]; rfl
  have hlam_eq : (triDualInsertStep1 Fstar.toLocalDualGrowthRules Tj col hcol).1.1 =
      Λ j.castSucc j.succ := hcol_eq (Fin.last j.1)
  obtain ⟨hmem_diag, hdiag_eq⟩ := hΛ'.2.2 j
  have hproj_congr : ∀ {lam₁ lam₂ : YoungDiagram} (hl : lam₁ = lam₂)
      (h1 : Λ j.castSucc j.castSucc ∈ projDualDownUnion X indexSet lam₁
        (lam₁.card - (Λ j.castSucc j.castSucc).card + C j j))
      (h2 : Λ j.castSucc j.castSucc ∈ projDualDownUnion X indexSet lam₂
        (lam₂.card - (Λ j.castSucc j.castSucc).card + C j j)),
      (Fstar.projRule lam₁ _ ⟨Λ j.castSucc j.castSucc, h1⟩).1 =
        (Fstar.projRule lam₂ _ ⟨Λ j.castSucc j.castSucc, h2⟩).1 := by
    rintro _ _ rfl _ _; rfl
  have hres_shape : res.1.1 = Λ j.succ j.succ :=
    (hproj_congr hlam_eq _ hmem_diag).trans hdiag_eq.symm
  refine ⟨hcol_eq, hres_shape, ?_⟩
  have hExt := chainToSSYT_extend_eq (colChain Λ h0 hsk.2.1 (j.1 + 1) j.2)
    (lam := Λ j.castSucc j.succ) rfl
  refine boundedSSYT_heq hres_shape fun r k ↦ ?_
  rw [hExt, TauCeti.BoundedSSYT.extend_apply]
  change (triDualInsertColumn Fstar hμ Tj col hcol (C j j) hdiag).2.1 r k = _
  rw [triDualInsertColumn_apply]
  have hs1_eq : ∀ r k, (triDualInsertStep1 Fstar.toLocalDualGrowthRules Tj col hcol).2.1 r k =
      (chainToSSYT ⟨fun t : Fin (j.1 + 1) ↦ (colChain Λ h0 hsk.2.1 (j.1 + 1) j.2).1 t.castSucc,
        (colChain Λ h0 hsk.2.1 (j.1 + 1) j.2).2.1, rfl,
        fun t ↦ (colChain Λ h0 hsk.2.1 (j.1 + 1) j.2).2.2.2 t.castSucc⟩).1 r k :=
    fun r k ↦ by
      rw [triDualInsertStep1, chainToSSYT_apply, chainToSSYT_apply]
      have hsh1 : triDualInsertStep1Grid Fstar.toLocalDualGrowthRules Tj col hcol
          (Fin.last j.1) (Fin.last 1) = Λ j.castSucc j.succ := hcol_eq (Fin.last j.1)
      by_cases hm : (r, k) ∈ Λ j.castSucc j.succ
      · have hm' : (r, k) ∈ triDualInsertStep1Grid Fstar.toLocalDualGrowthRules Tj col hcol
            (Fin.last j.1) (Fin.last 1) := hsh1.symm ▸ hm
        have hm'' : (r, k) ∈ (fun t : Fin (j.1 + 1) ↦
            (colChain Λ h0 hsk.2.1 (j.1 + 1) j.2).1 t.castSucc) (Fin.last j.1) := hm
        simp only [hm', hm'', ↓reduceIte]
        congr 1; ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have ht := hcol_eq t.succ
        change s1grid t.succ (Fin.last 1) = _ at ht
        change (r, k) ∉ s1grid t.succ (Fin.last 1) ↔
          (r, k) ∉ (colChain Λ h0 hsk.2.1 (j.1 + 1) j.2).1 t.castSucc.succ
        rw [ht]; rfl
      · have hm' : (r, k) ∉ triDualInsertStep1Grid Fstar.toLocalDualGrowthRules Tj col hcol
            (Fin.last j.1) (Fin.last 1) := hsh1.symm ▸ hm
        have hm'' : (r, k) ∉ (fun t : Fin (j.1 + 1) ↦
            (colChain Λ h0 hsk.2.1 (j.1 + 1) j.2).1 t.castSucc) (Fin.last j.1) := hm
        simp only [hm', hm'', ↓reduceIte]
  by_cases h1 : (r, k) ∈ (triDualInsertStep1 Fstar.toLocalDualGrowthRules Tj col hcol).1.1
  · have h1' : (r, k) ∈ Λ j.castSucc j.succ := hlam_eq ▸ h1
    simp only [h1, h1', ↓reduceIte]; exact hs1_eq r k
  · have h1' : (r, k) ∉ Λ j.castSucc j.succ := hlam_eq ▸ h1
    simp only [h1, h1', ↓reduceIte]
    by_cases h2 : (r, k) ∈ (triDualInsertColumn Fstar hμ Tj col hcol (C j j) hdiag).1.1
    · have h2' : (r, k) ∈ Λ ⟨j.1 + 1, Nat.lt_succ_of_le j.2⟩
          ⟨j.1 + 1, Nat.lt_succ_of_le j.2⟩ := hres_shape ▸ h2
      simp only [h2, h2', ↓reduceIte]
    · have h2' : (r, k) ∉ Λ ⟨j.1 + 1, Nat.lt_succ_of_le j.2⟩
          ⟨j.1 + 1, Nat.lt_succ_of_le j.2⟩ := hres_shape ▸ h2
      simp only [h2, h2', ↓reduceIte]

/-- Iterated prefix agreement: after `k ≤ n` column insertions, `triInsertPrefix` produces the
exact `k`-th column shape and tableau of any straight triangular `F`-growth diagram `Λ`. -/
theorem triInsertPrefix_eq_diagram {X : Set YoungDiagram}
    {indexSet : YoungDiagram → ℕ → Finset ℕ} {F : LocalTriangularGrowthRules X indexSet}
    (hbot : (⊥ : YoungDiagram) ∈ X) {n : ℕ} {C : Fin n → Fin n → ℕ}
    (hdiag : IsValidTriDiag indexSet C) {Λ : Fin (n + 1) → Fin (n + 1) → YoungDiagram}
    (hΛ : IsTriangularGrowthDiagram F C Λ) (h0 : ∀ j, Λ 0 j = ⊥) :
    ∀ (k : ℕ) (hk : k ≤ n),
      (triInsertPrefix F hbot C hdiag k hk).1.1 =
        Λ ⟨k, Nat.lt_succ_of_le hk⟩ ⟨k, Nat.lt_succ_of_le hk⟩ ∧
      HEq (triInsertPrefix F hbot C hdiag k hk).2
        (chainToSSYT (colChain Λ h0
          ((isSkewTriangularGrowth_def _ _ _).mp hΛ.isSkewTriangularGrowth).2.1 k hk))
  | 0, hk => by
      dsimp only [triInsertPrefix]
      have h00 : (⊥ : YoungDiagram) =
          Λ ⟨0, Nat.lt_succ_of_le hk⟩ ⟨0, Nat.lt_succ_of_le hk⟩ := (h0 0).symm
      refine ⟨h00, boundedSSYT_heq h00 fun r c ↦ ?_⟩
      have hc := chainToSSYT_apply (colChain Λ h0
        ((isSkewTriangularGrowth_def _ _ _).mp hΛ.isSkewTriangularGrowth).2.1 0 hk) r c
      have hnot : (r, c) ∉ Λ ⟨0, Nat.lt_succ_of_le hk⟩ ⟨0, Nat.lt_succ_of_le hk⟩ := by
        rw [← h00]; simp
      simp only [hnot, ↓reduceIte] at hc
      exact (show (default : TauCeti.BoundedSSYT 0 ⊥).1 r c = 0 from rfl).trans hc.symm
  | k + 1, hk => by
    have ⟨hsh, hT⟩ := triInsertPrefix_eq_diagram hbot hdiag hΛ h0 k (Nat.le_of_succ_le hk)
    let jF : Fin n := ⟨k, hk⟩
    have hμ : Λ jF.castSucc jF.castSucc ∈ X := hsh ▸ (triInsertPrefix F hbot C hdiag k _).1.2
    have hstep := triInsertColumn_eq_step hΛ h0 jF hμ (isValidTriDiag_iff.mp hdiag jF)
    have hcongr : ∀ {μ₁ μ₂ : YoungDiagram} (hμe : μ₁ = μ₂) (h1 : μ₁ ∈ X) (h2 : μ₂ ∈ X)
        (T₁ : TauCeti.BoundedSSYT k μ₁) (T₂ : TauCeti.BoundedSSYT k μ₂) (_ : HEq T₁ T₂),
        triInsertColumn F h1 T₁ (fun r : Fin k ↦ C ⟨r.1, by omega⟩ jF) (C jF jF)
          (isValidTriDiag_iff.mp hdiag jF) =
        triInsertColumn F h2 T₂ (fun r : Fin k ↦ C ⟨r.1, by omega⟩ jF) (C jF jF)
          (isValidTriDiag_iff.mp hdiag jF) := by
      rintro _ _ rfl _ _ _ _ rfl; rfl
    have heq := hcongr hsh (triInsertPrefix F hbot C hdiag k _).1.2 hμ _ _ hT
    dsimp only [triInsertPrefix]
    change (triInsertColumn F _ _ _ _ _).1.1 = _ ∧ HEq (triInsertColumn F _ _ _ _ _).2 _
    rw [heq]; exact ⟨hstep.2.1, hstep.2.2⟩

/-- Full agreement: iterating `triInsertColumn` across all `n` columns produces the exact final
shape and `P`-tableau of any straight triangular `F`-growth diagram `Λ`. -/
theorem triInsertAll_eq_diagram {X : Set YoungDiagram}
    {indexSet : YoungDiagram → ℕ → Finset ℕ} {F : LocalTriangularGrowthRules X indexSet}
    (hbot : (⊥ : YoungDiagram) ∈ X) {n : ℕ} {C : Fin n → Fin n → ℕ}
    (hdiag : IsValidTriDiag indexSet C) {Λ : Fin (n + 1) → Fin (n + 1) → YoungDiagram}
    (hΛ : IsTriangularGrowthDiagram F C Λ) (h0 : ∀ j, Λ 0 j = ⊥) :
    (triInsertAll F hbot C hdiag).1.1 = Λ (Fin.last n) (Fin.last n) ∧
    HEq (triInsertAll F hbot C hdiag).2
      (readStraightP Λ (h0 (Fin.last n)) fun i ↦
        ((isSkewTriangularGrowth_def _ _ _).mp hΛ.isSkewTriangularGrowth).2.1 i
          (Fin.last n) i.isLt) := by
  have ⟨hsh, hT⟩ := triInsertPrefix_eq_diagram hbot hdiag hΛ h0 n le_rfl
  refine ⟨hsh, hT.trans (boundedSSYT_heq rfl fun r c ↦ ?_)⟩
  rw [chainToSSYT_apply, readStraightP_apply]; rfl

/-- Iterated dual prefix agreement: after `k ≤ n` column insertions, `triDualInsertPrefix`
produces the exact `k`-th column shape and tableau of any straight triangular dual `F*`-growth
diagram `Λ`. -/
theorem triDualInsertPrefix_eq_diagram {X : Set YoungDiagram}
    {indexSet : YoungDiagram → ℕ → Finset ℕ} {Fstar : LocalTriangularDualGrowthRules X indexSet}
    (hbot : (⊥ : YoungDiagram) ∈ X) {n : ℕ} {C : Fin n → Fin n → ℕ}
    (hoff : ∀ i j : Fin n, i.1 < j.1 → C i j ≤ 1) (hdiag : IsValidTriDiag indexSet C)
    {Λ : Fin (n + 1) → Fin (n + 1) → YoungDiagram}
    (hΛ : IsTriangularDualGrowthDiagram Fstar C Λ) (h0 : ∀ j, Λ 0 j = ⊥) :
    ∀ (k : ℕ) (hk : k ≤ n),
      (triDualInsertPrefix Fstar hbot C hoff hdiag k hk).1.1 =
        Λ ⟨k, Nat.lt_succ_of_le hk⟩ ⟨k, Nat.lt_succ_of_le hk⟩ ∧
      HEq (triDualInsertPrefix Fstar hbot C hoff hdiag k hk).2
        (chainToSSYT (colChain Λ h0
          ((isSkewTriangularDualGrowth_def _ _ _).mp hΛ.isSkewTriangularDualGrowth).2.1 k hk))
  | 0, hk => by
      dsimp only [triDualInsertPrefix]
      have h00 : (⊥ : YoungDiagram) =
          Λ ⟨0, Nat.lt_succ_of_le hk⟩ ⟨0, Nat.lt_succ_of_le hk⟩ := (h0 0).symm
      refine ⟨h00, boundedSSYT_heq h00 fun r c ↦ ?_⟩
      have hc := chainToSSYT_apply (colChain Λ h0
        ((isSkewTriangularDualGrowth_def _ _ _).mp hΛ.isSkewTriangularDualGrowth).2.1 0 hk) r c
      have hnot : (r, c) ∉ Λ ⟨0, Nat.lt_succ_of_le hk⟩ ⟨0, Nat.lt_succ_of_le hk⟩ := by
        rw [← h00]; simp
      simp only [hnot, ↓reduceIte] at hc
      exact (show (default : TauCeti.BoundedSSYT 0 ⊥).1 r c = 0 from rfl).trans hc.symm
  | k + 1, hk => by
    have ⟨hsh, hT⟩ := triDualInsertPrefix_eq_diagram hbot hoff hdiag hΛ h0 k (Nat.le_of_succ_le hk)
    let jF : Fin n := ⟨k, hk⟩
    have hμ : Λ jF.castSucc jF.castSucc ∈ X :=
      hsh ▸ (triDualInsertPrefix Fstar hbot C hoff hdiag k _).1.2
    have hstep := triDualInsertColumn_eq_step hΛ h0 hoff jF hμ (isValidTriDiag_iff.mp hdiag jF)
    have hcongr : ∀ {μ₁ μ₂ : YoungDiagram} (hμe : μ₁ = μ₂) (h1 : μ₁ ∈ X) (h2 : μ₂ ∈ X)
        (T₁ : TauCeti.BoundedSSYT k μ₁) (T₂ : TauCeti.BoundedSSYT k μ₂) (_ : HEq T₁ T₂),
        triDualInsertColumn Fstar h1 T₁ (fun r : Fin k ↦ C ⟨r.1, by omega⟩ jF)
          (fun r ↦ hoff ⟨r.1, by omega⟩ jF r.2) (C jF jF) (isValidTriDiag_iff.mp hdiag jF) =
        triDualInsertColumn Fstar h2 T₂ (fun r : Fin k ↦ C ⟨r.1, by omega⟩ jF)
          (fun r ↦ hoff ⟨r.1, by omega⟩ jF r.2) (C jF jF) (isValidTriDiag_iff.mp hdiag jF) := by
      rintro _ _ rfl _ _ _ _ rfl; rfl
    have heq := hcongr hsh (triDualInsertPrefix Fstar hbot C hoff hdiag k _).1.2 hμ _ _ hT
    dsimp only [triDualInsertPrefix]
    change (triDualInsertColumn Fstar _ _ _ _ _ _).1.1 = _ ∧
      HEq (triDualInsertColumn Fstar _ _ _ _ _ _).2 _
    rw [heq]; exact ⟨hstep.2.1, hstep.2.2⟩

/-- Full dual agreement: iterating `triDualInsertColumn` across all `n` columns produces the exact
final shape and `P`-tableau of any straight triangular dual `F*`-growth diagram `Λ`. -/
theorem triDualInsertAll_eq_diagram {X : Set YoungDiagram}
    {indexSet : YoungDiagram → ℕ → Finset ℕ} {Fstar : LocalTriangularDualGrowthRules X indexSet}
    (hbot : (⊥ : YoungDiagram) ∈ X) {n : ℕ} {C : Fin n → Fin n → ℕ}
    (hoff : ∀ i j : Fin n, i.1 < j.1 → C i j ≤ 1) (hdiag : IsValidTriDiag indexSet C)
    {Λ : Fin (n + 1) → Fin (n + 1) → YoungDiagram}
    (hΛ : IsTriangularDualGrowthDiagram Fstar C Λ) (h0 : ∀ j, Λ 0 j = ⊥) :
    (triDualInsertAll Fstar hbot C hoff hdiag).1.1 = Λ (Fin.last n) (Fin.last n) ∧
    HEq (triDualInsertAll Fstar hbot C hoff hdiag).2
      (readStraightP Λ (h0 (Fin.last n)) fun i ↦
        ((isSkewTriangularDualGrowth_def _ _ _).mp hΛ.isSkewTriangularDualGrowth).2.1 i
          (Fin.last n) i.isLt) := by
  have ⟨hsh, hT⟩ := triDualInsertPrefix_eq_diagram hbot hoff hdiag hΛ h0 n le_rfl
  refine ⟨hsh, hT.trans (boundedSSYT_heq rfl fun r c ↦ ?_)⟩
  rw [chainToSSYT_apply, readStraightP_apply]; rfl

/-- Uniqueness of straight triangular `F`-growth diagrams on the upper triangle `i ≤ j`. -/
theorem isTriangularGrowthDiagram_unique_upper {X : Set YoungDiagram}
    {indexSet : YoungDiagram → ℕ → Finset ℕ} {F : LocalTriangularGrowthRules X indexSet}
    {n : ℕ} {C : Fin n → Fin n → ℕ} {Λ₁ Λ₂ : Fin (n + 1) → Fin (n + 1) → YoungDiagram}
    (h1 : IsTriangularGrowthDiagram F C Λ₁) (h2 : IsTriangularGrowthDiagram F C Λ₂)
    (h01 : ∀ j, Λ₁ 0 j = ⊥) (h02 : ∀ j, Λ₂ 0 j = ⊥)
    (hdiag : IsValidTriDiag indexSet C) :
    ∀ i j : Fin (n + 1), i.1 ≤ j.1 → Λ₁ i j = Λ₂ i j := by
  have hbot : (⊥ : YoungDiagram) ∈ X := h01 0 ▸ ((isTriangularGrowthDiagram_def F C Λ₁).mp h1).1
  intro i j hij
  have heq : ∀ (k : ℕ) (hk : k ≤ n) (r : Fin (k + 1)),
      Λ₁ ⟨r.1, by omega⟩ ⟨k, Nat.lt_succ_of_le hk⟩ =
      Λ₂ ⟨r.1, by omega⟩ ⟨k, Nat.lt_succ_of_le hk⟩ := fun k hk r ↦ by
    have ⟨hsh1, hT1⟩ := triInsertPrefix_eq_diagram hbot hdiag h1 h01 k hk
    have ⟨hsh2, hT2⟩ := triInsertPrefix_eq_diagram hbot hdiag h2 h02 k hk
    have hch : ∀ {μ₁ μ₂ : YoungDiagram} (hμ : μ₁ = μ₂)
        {c₁ : YoungDiagram.HorizontalStripChain k ⊥ μ₁}
        {c₂ : YoungDiagram.HorizontalStripChain k ⊥ μ₂},
        HEq (chainToSSYT c₁) (chainToSSYT c₂) → c₁.1 r = c₂.1 r := by
      rintro _ _ rfl c₁ c₂ hHeq
      have hc : c₁ = c₂ := by
        rw [← ssytToChain_chainToSSYT c₁, ← ssytToChain_chainToSSYT c₂, eq_of_heq hHeq]
      rw [hc]
    exact hch (hsh1.symm.trans hsh2) (hT1.symm.trans hT2)
  exact heq j.1 (Nat.le_of_lt_succ j.2) ⟨i.1, Nat.lt_succ_of_le hij⟩

/-! ### Erratum 3: Step 2 Skew-Shape and Size-Formula Counterexample (`L1985–1987`) -/

/-- General obstruction behind Erratum 3: whenever Step 1 adds at least one cell (`μ < lam`),
the literal paper expressions `|μ \ lam| + diag` and `ν \ μ` fail (`|μ \ lam| + diag < k`,
`|ν \ μ| = k + |lam \ μ| > k`, and `lam \ μ ⊆ ν \ μ` already carries entries `< m`). -/
theorem triInsert_step2_erratum_obstruction {X : Set YoungDiagram}
    {indexSet : YoungDiagram → ℕ → Finset ℕ} (F : LocalTriangularGrowthRules X indexSet)
    {m : ℕ} {μ : YoungDiagram} (hμ : μ ∈ X) (T : TauCeti.BoundedSSYT m μ)
    (col : Fin m → ℕ) (hpos : 0 < ∑ r : Fin m, col r) (diag : ℕ)
    (hdiag : ∀ lam d, d ∈ indexSet lam (d + diag)) :
    let s1 := triInsertStep1 F.toLocalGrowthRules T col
    let res := triInsertColumn F hμ T col diag hdiag
    let k := (s1.1.1.card - μ.card) + diag
    (μ.cells \ s1.1.1.cells).card + diag < k ∧
    k < (res.1.1.cells \ μ.cells).card ∧
    (s1.1.1.cells \ μ.cells).Nonempty ∧
    s1.1.1.cells \ μ.cells ⊆ res.1.1.cells \ μ.cells ∧
    ∀ c ∈ s1.1.1.cells \ μ.cells, res.2.1 c.1 c.2 < m := by
  intro s1 res k
  have hspec := triInsertColumn_step2_spec F hμ T col diag hdiag
  have hcard1 := card_triInsertStep1 F.toLocalGrowthRules T col
  dsimp only [s1, res, k] at *
  have hsub1 : μ.cells ⊆ (triInsertStep1 F.toLocalGrowthRules T col).1.1.cells :=
    YoungDiagram.cells_subset_iff.mpr (triInsertStep1 F.toLocalGrowthRules T col).1.2.le
  have hsub2 : (triInsertStep1 F.toLocalGrowthRules T col).1.1.cells ⊆
      (triInsertColumn F hμ T col diag hdiag).1.1.cells :=
    YoungDiagram.cells_subset_iff.mpr hspec.2.1.le
  have hle1 := card_mono_yd (triInsertStep1 F.toLocalGrowthRules T col).1.2.le
  have hle2 := card_mono_yd hspec.2.1.le
  have hdiff1 : ((triInsertStep1 F.toLocalGrowthRules T col).1.1.cells \ μ.cells).card =
      ∑ r : Fin m, col r := by
    rw [Finset.card_sdiff_of_subset hsub1]
    change (triInsertStep1 F.toLocalGrowthRules T col).1.1.card - μ.card = _; omega
  have hempty : μ.cells \ (triInsertStep1 F.toLocalGrowthRules T col).1.1.cells = ∅ :=
    Finset.sdiff_eq_empty_iff_subset.mpr hsub1
  have hcard_res :
      ((triInsertColumn F hμ T col diag hdiag).1.1.cells \ μ.cells).card =
        ((triInsertStep1 F.toLocalGrowthRules T col).1.1.card - μ.card) + diag +
          ∑ r : Fin m, col r := by
    rw [Finset.card_sdiff_of_subset (hsub1.trans hsub2)]
    have h2 := hspec.2.2.1
    rw [Finset.card_sdiff_of_subset hsub2] at h2
    change (triInsertColumn F hμ T col diag hdiag).1.1.card - μ.card = _
    change (triInsertColumn F hμ T col diag hdiag).1.1.card -
      (triInsertStep1 F.toLocalGrowthRules T col).1.1.card = _ at h2
    change (triInsertStep1 F.toLocalGrowthRules T col).1.1.card = _ at hcard1; omega
  refine ⟨by rw [hempty, Finset.card_empty]; omega,
    by rw [hcard_res]; omega,
    Finset.card_pos.mp (by rw [hdiff1]; exact hpos),
    Finset.sdiff_subset_sdiff hsub2 (Finset.Subset.refl _),
    fun c hc ↦ ?_⟩
  have hcm : (c.1, c.2) ∈ (triInsertStep1 F.toLocalGrowthRules T col).1.1 := by
    have := (Finset.mem_sdiff.mp hc).1; simpa [YoungDiagram.mem_cells] using this
  rw [hspec.2.2.2.2.1 c.1 c.2 hcm]
  exact TauCeti.BoundedSSYT.entry_lt (triInsertStep1 F.toLocalGrowthRules T col).2 hcm

/-- Concrete Erratum 3 witness (`L1985–1987`) on `2 × 2` array `C = [[0, 1], [0, 0]]` under
`allPartTriangularRules rowGrowthRules`: `T^{(1)} = ⊥`, `T̂^{(1)} = (1)`, `ν = (2)`, so the
literal `|T^{(1)} \ T̂^{(1)}| + C_{1,1} = 0 ≠ 1` and `|ν \ T^{(1)}| = 2 > 1 = k` includes cell
`(0, 0)` carrying entry `0`, while the repaired `|T̂^{(1)} \ T^{(1)}| + C_{1,1} = 1` and
`ν \ T̂^{(1)}` has exact size `1` and receives entry `1`. -/
theorem erratum3_triangular_insertion_step2 :
    let F := allPartTriangularRules rowGrowthRules
    let C : Fin 2 → Fin 2 → ℕ := fun i j ↦ if i.1 = 0 ∧ j.1 = 1 then 1 else 0
    let T1 : TauCeti.BoundedSSYT 1 (⊥ : YoungDiagram) := default
    let s1 := triInsertStep1 rowGrowthRules T1 (fun r : Fin 1 ↦ C ⟨r.1, by omega⟩ 1)
    let res := triInsertColumn F (mem_allPartitions _) T1
      (fun r : Fin 1 ↦ C ⟨r.1, by omega⟩ 1) (C 1 1)
      (isValidTriDiag_iff.mp (isValidTriDiag_allPart C) 1)
    let k := (s1.1.1.card - (⊥ : YoungDiagram).card) + C 1 1
    k = 1 ∧
    ((⊥ : YoungDiagram).cells \ s1.1.1.cells).card + C 1 1 = 0 ∧
    (res.1.1.cells \ (⊥ : YoungDiagram).cells).card = 2 ∧
    (res.1.1.cells \ s1.1.1.cells).card = 1 ∧
    (0, 0) ∈ s1.1.1 ∧ (0, 0) ∈ res.1.1.cells \ (⊥ : YoungDiagram).cells ∧
    res.2.1 0 0 = 0 := by
  intro F C T1 s1 res k
  have hspec := triInsertColumn_step2_spec F (mem_allPartitions _) T1
    (fun r : Fin 1 ↦ C ⟨r.1, by omega⟩ 1) (C 1 1)
    (isValidTriDiag_iff.mp (isValidTriDiag_allPart C) 1)
  dsimp only [F, s1, res, k] at *
  have hsum : (∑ r : Fin 1, C ⟨r.1, by omega⟩ 1) = 1 := by rw [Fin.sum_univ_one]; rfl
  have hk : ((triInsertStep1 rowGrowthRules T1 fun r : Fin 1 ↦ C ⟨r.1, by omega⟩ 1).1.1.card -
      (⊥ : YoungDiagram).card) + C 1 1 = 1 := by
    have h1 := hspec.1; rw [hsum] at h1
    have hc11 : C 1 1 = 0 := rfl
    rw [allPartTriangularRules_toLocalGrowthRules] at h1
    omega
  have hcard1 : (triInsertStep1 rowGrowthRules T1
      (fun r : Fin 1 ↦ C ⟨r.1, by omega⟩ 1)).1.1.card = 1 := by
    have h1 := card_triInsertStep1 rowGrowthRules T1 (fun r : Fin 1 ↦ C ⟨r.1, by omega⟩ 1)
    have hbot : (⊥ : YoungDiagram).card = 0 := by simp [YoungDiagram.card]
    rw [hsum, hbot] at h1; omega
  have h00 : (0, 0) ∈ (triInsertStep1 rowGrowthRules T1
      (fun r : Fin 1 ↦ C ⟨r.1, by omega⟩ 1)).1.1 := by
    have hpos : 0 < (triInsertStep1 rowGrowthRules T1
        (fun r : Fin 1 ↦ C ⟨r.1, by omega⟩ 1)).1.1.cells.card := by
      change 0 < (triInsertStep1 rowGrowthRules T1
        (fun r : Fin 1 ↦ C ⟨r.1, by omega⟩ 1)).1.1.card
      omega
    obtain ⟨⟨a, b⟩, hab⟩ := Finset.card_pos.mp hpos
    rw [YoungDiagram.mem_cells] at hab
    exact (triInsertStep1 rowGrowthRules T1
      (fun r : Fin 1 ↦ C ⟨r.1, by omega⟩ 1)).1.1.isLowerSet
      (Prod.mk_le_mk.mpr ⟨Nat.zero_le a, Nat.zero_le b⟩) hab
  have hdiff1 : ((triInsertColumn (allPartTriangularRules rowGrowthRules) (mem_allPartitions _)
      T1 (fun r : Fin 1 ↦ C ⟨r.1, by omega⟩ 1) (C 1 1)
      (isValidTriDiag_iff.mp (isValidTriDiag_allPart C) 1)).1.1.cells \
        (triInsertStep1 rowGrowthRules T1 (fun r : Fin 1 ↦ C ⟨r.1, by omega⟩ 1)).1.1.cells).card =
      1 := by
    have h2 := hspec.2.2.1
    simp only [allPartTriangularRules_toLocalGrowthRules] at h2
    rw [h2, hk]
  have hres_card : (triInsertColumn (allPartTriangularRules rowGrowthRules) (mem_allPartitions _)
      T1 (fun r : Fin 1 ↦ C ⟨r.1, by omega⟩ 1) (C 1 1)
      (isValidTriDiag_iff.mp (isValidTriDiag_allPart C) 1)).1.1.card = 2 := by
    have h2 := hdiff1
    have hsub := hspec.2.1.le
    simp only [allPartTriangularRules_toLocalGrowthRules] at hsub
    rw [Finset.card_sdiff_of_subset (YoungDiagram.cells_subset_iff.mpr hsub)] at h2
    have hle := card_mono_yd hsub
    change (triInsertColumn _ _ _ _ _ _).1.1.card -
      (triInsertStep1 _ _ _).1.1.card = 1 at h2
    omega
  have h00_lt : (triInsertColumn (allPartTriangularRules rowGrowthRules) (mem_allPartitions _) T1
      (fun r : Fin 1 ↦ C ⟨r.1, by omega⟩ 1) (C 1 1)
      (isValidTriDiag_iff.mp (isValidTriDiag_allPart C) 1)).2.1 0 0 < 1 := by
    have h00' : (0, 0) ∈ (triInsertStep1 (allPartTriangularRules rowGrowthRules).toLocalGrowthRules
        T1 (fun r : Fin 1 ↦ C ⟨r.1, by omega⟩ 1)).1.1 := by
      simpa only [allPartTriangularRules_toLocalGrowthRules] using h00
    rw [hspec.2.2.2.2.1 0 0 h00']
    exact TauCeti.BoundedSSYT.entry_lt _ h00'
  have h00_res : (0, 0) ∈ (triInsertColumn (allPartTriangularRules rowGrowthRules)
      (mem_allPartitions _) T1 (fun r : Fin 1 ↦ C ⟨r.1, by omega⟩ 1) (C 1 1)
      (isValidTriDiag_iff.mp (isValidTriDiag_allPart C) 1)).1.1 := by
    have hsub := hspec.2.1.le
    simp only [allPartTriangularRules_toLocalGrowthRules] at hsub
    exact hsub h00
  refine ⟨hk, by simp [C], by simpa [YoungDiagram.card] using hres_card, hdiff1, h00,
    by rw [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells]
       exact ⟨h00_res, by simp⟩, Nat.lt_one_iff.mp h00_lt⟩

/-! ### Remark 3.5 Item (2): Symmetric Matrices, Symmetric `F`, and `X = ℙ` -/

/-- Symmetrization of an upper-triangular array `C`: `(symMatrix C) i j = C (min i j) (max i j)`. -/
def symMatrix {n : ℕ} (C : Fin n → Fin n → ℕ) (i j : Fin n) : ℕ :=
  if i.1 ≤ j.1 then C i j else C j i

theorem symMatrix_def {n : ℕ} (C : Fin n → Fin n → ℕ) (i j : Fin n) :
    symMatrix C i j = if i.1 ≤ j.1 then C i j else C j i := by rfl

@[simp, grind =] theorem symMatrix_of_le {n : ℕ} (C : Fin n → Fin n → ℕ) {i j : Fin n}
    (hij : i.1 ≤ j.1) : symMatrix C i j = C i j := by
  rw [symMatrix_def, ite_eq_left_iff.mpr fun hn ↦ absurd hij hn]

@[grind =] theorem symMatrix_diag {n : ℕ} (C : Fin n → Fin n → ℕ) (i : Fin n) :
    symMatrix C i i = C i i := symMatrix_of_le C le_rfl

theorem symMatrix_transpose {n : ℕ} (C : Fin n → Fin n → ℕ) :
    (fun j i ↦ symMatrix C i j) = symMatrix C := by
  funext j i; simp only [symMatrix_def]
  by_cases h1 : i.1 ≤ j.1
  · by_cases h2 : j.1 ≤ i.1
    · have hij : i = j := Fin.ext (le_antisymm h1 h2); subst hij; simp
    · simp [h1, h2]
  · have h2 : j.1 ≤ i.1 := by omega
    simp [h1, h2]

private theorem skewRSKDiagram_symMatrix_symm {F : LocalGrowthRules} (hF : F.IsSymmetric)
    {n : ℕ} (C : Fin n → Fin n → ℕ) :
    let Λ := skewRSKDiagram F (symMatrix C)
      (default : TauCeti.BoundedSkewSSYT n ⊥ ⊥) (default : TauCeti.BoundedSkewSSYT n ⊥ ⊥)
    ∀ i j : Fin (n + 1), Λ j i = Λ i j := by
  intro Λ
  obtain ⟨hG, hL, hT, _⟩ := skewRSKDiagram_spec F (symMatrix C)
    (default : TauCeti.BoundedSkewSSYT n ⊥ ⊥) (default : TauCeti.BoundedSkewSSYT n ⊥ ⊥)
  have hGt : IsGrowthDiagram F (symMatrix C) (fun i j ↦ Λ j i) := by
    have h := (isGrowthDiagram_transpose_iff hF).mpr hG
    rwa [symMatrix_transpose] at h
  have hbotL : ∀ i, Λ i 0 = ⊥ := fun i ↦ (hL i).trans <| by
    ext ⟨r, c⟩; simp [YoungDiagram.mem_horizontalChainEquivBoundedSkewSSYT_symm_apply]
  have hbotT : ∀ j, Λ 0 j = ⊥ := fun j ↦ (hT j).trans <| by
    ext ⟨r, c⟩; simp [YoungDiagram.mem_horizontalChainEquivBoundedSkewSSYT_symm_apply]
  have heq := isGrowthDiagram_unique_of_top_left hGt hG
    (fun i ↦ (hbotT i).trans (hbotL i).symm) (fun j ↦ (hbotL j).trans (hbotT j).symm)
  exact fun i j ↦ congrFun (congrFun heq i) j

/-- For symmetric `F`, the rectangular `F`-growth diagram of `symMatrix C` is a straight
triangular `(allPartTriangularRules F)`-growth diagram of `C`. -/
theorem isTriangularGrowthDiagram_allPart_symMatrix {F : LocalGrowthRules} (hF : F.IsSymmetric)
    {n : ℕ} (C : Fin n → Fin n → ℕ) :
    let Λ := skewRSKDiagram F (symMatrix C)
      (default : TauCeti.BoundedSkewSSYT n ⊥ ⊥) (default : TauCeti.BoundedSkewSSYT n ⊥ ⊥)
    IsTriangularGrowthDiagram (allPartTriangularRules F) C Λ ∧ ∀ j, Λ 0 j = ⊥ := by
  intro Λ
  obtain ⟨hG, _, hT, _⟩ := skewRSKDiagram_spec F (symMatrix C)
    (default : TauCeti.BoundedSkewSSYT n ⊥ ⊥) (default : TauCeti.BoundedSkewSSYT n ⊥ ⊥)
  have hG' := (isGrowthDiagram_def F (symMatrix C) Λ).mp hG
  have hsym := skewRSKDiagram_symMatrix_symm hF C
  have h0 : ∀ j, Λ 0 j = ⊥ := fun j ↦ (hT j).trans <| by
    ext ⟨r, c⟩; simp [YoungDiagram.mem_horizontalChainEquivBoundedSkewSSYT_symm_apply]
  rw [isTriangularGrowthDiagram_def]
  refine ⟨⟨mem_allPartitions _, fun i j hij ↦ ?_, fun i ↦ ?_⟩, h0⟩
  · have hsq := hG'.2 i j; rw [isLocalGrowthSquare_def, symMatrix_of_le C (le_of_lt hij)] at hsq
    simpa only [allPartTriangularRules_toLocalGrowthRules] using hsq
  · have hsq := hG'.2 i i
    dsimp only [Λ] at hsq
    rw [isLocalGrowthSquare_def, symMatrix_diag, hsym i.castSucc i.succ, inf_idem] at hsq
    obtain ⟨hμ, hν⟩ := hsq
    refine ⟨by simpa using hμ, ?_⟩
    simpa only [allPartTriangularRules_projRule_apply, allPartTriangularRules_toLocalGrowthRules]
      using hν

/-- **Remark 3.5, Item (2) (`L1997–1998`)**: for any symmetric local growth rules `F`, every
straight triangular `(allPartTriangularRules F)`-growth diagram `Λ_tri` of `C` coincides on the
upper triangle `i ≤ j` with the rectangular `F`-growth diagram `Λ_rect` of `symMatrix C`, and
`triInsertAll (allPartTriangularRules F)` produces the exact `P`-tableau of
`rskEquiv F n n (symMatrix C)` (which equals its `Q`-tableau by symmetry). -/
theorem remark_3_5_item2 {F : LocalGrowthRules} (hF : F.IsSymmetric) {n : ℕ}
    (C : Fin n → Fin n → ℕ) {Λ_tri : Fin (n + 1) → Fin (n + 1) → YoungDiagram}
    (hΛ : IsTriangularGrowthDiagram (allPartTriangularRules F) C Λ_tri)
    (h0 : ∀ j, Λ_tri 0 j = ⊥) :
    let Λ_rect := skewRSKDiagram F (symMatrix C)
      (default : TauCeti.BoundedSkewSSYT n ⊥ ⊥) (default : TauCeti.BoundedSkewSSYT n ⊥ ⊥)
    let rsk := rskEquiv F n n (symMatrix C)
    let tri := triInsertAll (allPartTriangularRules F) (mem_allPartitions _) C
      (isValidTriDiag_allPart C)
    (∀ i j : Fin (n + 1), i.1 ≤ j.1 → Λ_tri i j = Λ_rect i j) ∧
    tri.1.1 = rsk.1 ∧ HEq tri.2 rsk.2.1 ∧ rsk.2.1 = rsk.2.2 := by
  intro Λ_rect rsk tri
  have ⟨hRectTri, h0Rect⟩ := isTriangularGrowthDiagram_allPart_symMatrix hF C
  have hupper := isTriangularGrowthDiagram_unique_upper hΛ hRectTri h0 h0Rect
    (isValidTriDiag_allPart C)
  have ⟨hsh, hT⟩ := triInsertAll_eq_diagram (mem_allPartitions _)
    (isValidTriDiag_allPart C) hRectTri h0Rect
  have ⟨hGR, _, _, hνR, hPR, _⟩ := skewRSKDiagram_spec F (symMatrix C)
    (default : TauCeti.BoundedSkewSSYT n ⊥ ⊥) (default : TauCeti.BoundedSkewSSYT n ⊥ ⊥)
  have hGR' := (isSkewGrowth_def _ _ _ _).mp ((isGrowthDiagram_def _ _ _).mp hGR).1
  have hPQ : rsk.2.1 = rsk.2.2 := by
    have ht := rskEquiv_transpose hF n n (symMatrix C)
    rw [symMatrix_transpose] at ht
    exact congrArg Prod.fst (eq_of_heq (Sigma.mk.inj_iff.mp ht).2)
  have hν_eq : Λ_rect (Fin.last n) (Fin.last n) = rsk.1 := by
    dsimp only [rsk]; rw [rskEquiv_def]; exact hνR.symm
  have hPeq : HEq tri.2 rsk.2.1 := by
    refine hT.trans (boundedSSYT_heq hν_eq fun r c ↦ ?_)
    have hPspec := hPR (fun i ↦ hGR'.2.2.1 i (Fin.last n))
    have hrskP : rsk.2.1.1 r c = (TauCeti.BoundedSkewSSYT.botEquiv n _
        (skewRSKEquiv F n n ⊥ ⊥ ⟨⊥, symMatrix C, default, default⟩).2.1).1 r c :=
      congrArg
        (fun x : Σ ν, TauCeti.BoundedSSYT n ν × TauCeti.BoundedSSYT n ν ↦ x.2.1.1 r c)
        (rskEquiv_def F n n (symMatrix C))
    rw [readStraightP_apply, hrskP, TauCeti.BoundedSkewSSYT.botEquiv_apply, hPspec.1 r c,
      readP_apply, h0Rect (Fin.last n)]
    simp [YoungDiagram.mem_cells]
  exact ⟨hupper, hsh.trans hν_eq, hPeq, hPQ⟩

/-- Classical row- and column-insertion specializations of Remark 3.5, Item (2). -/
theorem remark_3_5_item2_row_col {n : ℕ} (C : Fin n → Fin n → ℕ) :
    (triInsertAll (allPartTriangularRules rowGrowthRules) (mem_allPartitions _) C
      (isValidTriDiag_allPart C)).1.1 = (rskEquiv rowGrowthRules n n (symMatrix C)).1 ∧
    (triInsertAll (allPartTriangularRules colGrowthRules) (mem_allPartitions _) C
      (isValidTriDiag_allPart C)).1.1 = (rskEquiv colGrowthRules n n (symMatrix C)).1 :=
  ⟨(remark_3_5_item2 rowGrowthRules_isSymmetric C
      (isTriangularGrowthDiagram_allPart_symMatrix rowGrowthRules_isSymmetric C).1
      (isTriangularGrowthDiagram_allPart_symMatrix rowGrowthRules_isSymmetric C).2).2.1,
   (remark_3_5_item2 colGrowthRules_isSymmetric C
      (isTriangularGrowthDiagram_allPart_symMatrix colGrowthRules_isSymmetric C).1
      (isTriangularGrowthDiagram_allPart_symMatrix colGrowthRules_isSymmetric C).2).2.1⟩

end Papers.arxiv_2404_04014
