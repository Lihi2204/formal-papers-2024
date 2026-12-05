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

public import Papers.arxiv_2404_04014.GrowthInsertion

/-!
# Reverse Traceability of Dual Row Insertion `F^{row*}`

Formalization of the reverse traceability of dual row insertion
(`dualRowGrowthRules_isDualReverseTraceable`, `L1083`) and the local row-carry characterization
`rowLen_dualRowGrowthRules_carry` for Florian Schreier-Aigner, *Growth diagram proofs for the
Littlewood identities*, `arXiv:2404.04014v1`
(`Littlewood_revisited.tex`, Section 2.3). All declarations in this
module rely only on standard Lean axioms.
-/

public section
open scoped BigOperators
namespace Papers.arxiv_2404_04014

/-! ### Shared Chain, Diagram, and Order-Embedding Helpers -/

/-- Heterogeneous equality of `BoundedSSYT`s from equality of their underlying horizontal-strip
chains. -/
theorem boundedSSYT_heq_of_chain {n : ℕ} {μ₁ μ₂ : YoungDiagram} (hμ : μ₁ = μ₂)
    (T₁ : TauCeti.BoundedSSYT n μ₁) (T₂ : TauCeti.BoundedSSYT n μ₂)
    (hc : ∀ i, (ssytToChain T₁).1 i = (ssytToChain T₂).1 i) : HEq T₁ T₂ := by
  subst hμ
  have hch : ssytToChain T₁ = ssytToChain T₂ := Subtype.ext (funext hc)
  exact heq_of_eq (by simpa only [chainToSSYT_ssytToChain] using congrArg chainToSSYT hch)

/-- Column-length injectivity for `YoungDiagram`. -/
theorem youngDiagram_colLen_injective {μ ν : YoungDiagram}
    (h : ∀ c, μ.colLen c = ν.colLen c) : μ = ν := by
  have htr : μ.transpose = ν.transpose := YoungDiagram.rowLen_injective <| funext fun c ↦ by
    simpa only [YoungDiagram.rowLen_transpose] using h c
  simpa only [YoungDiagram.transpose_transpose] using congrArg YoungDiagram.transpose htr

/-- Dual growth-diagram specification for the 1-column grid `dualInsertSetGrid`. -/
theorem dualInsertSetGrid_spec (Fstar : LocalDualGrowthRules) {n : ℕ} {μ : YoungDiagram}
    (T : TauCeti.BoundedSSYT n μ) (S : Finset (Fin n)) :
    IsDualGrowthDiagram Fstar (fun i _ ↦ if i ∈ S then 1 else 0) (dualInsertSetGrid Fstar T S) ∧
      (∀ i : Fin (n + 1), dualInsertSetGrid Fstar T S i 0 = (ssytToChain T).1 i) ∧
      (∀ b : Fin 2, dualInsertSetGrid Fstar T S 0 b = ⊥) :=
  fillSkewDualGrowth_spec Fstar (fun i _ ↦ if i ∈ S then 1 else 0)
    (fun i _ ↦ by split_ifs <;> omega) (ssytToChain T)
    ⟨fun _ ↦ ⊥, rfl, rfl, fun _ ↦ YoungDiagram.isVerticalStrip_iff.mpr fun _ ↦ ⟨le_rfl, by simp⟩⟩

/-- Growth-diagram specification for the 1-column grid `insertMultisetGrid`. -/
theorem insertMultisetGrid_spec (F : LocalGrowthRules) {n : ℕ} {μ : YoungDiagram}
    (T : TauCeti.BoundedSSYT n μ) (I : Multiset (Fin n)) :
    IsGrowthDiagram F (fun i _ ↦ I.count i) (insertMultisetGrid F T I) ∧
      (∀ i : Fin (n + 1), insertMultisetGrid F T I i 0 = (ssytToChain T).1 i) ∧
      (∀ b : Fin 2, insertMultisetGrid F T I 0 b = ⊥) :=
  fillSkewGrowth_spec F (fun i _ ↦ I.count i) (ssytToChain T)
    ⟨fun _ ↦ ⊥, rfl, rfl, fun _ ↦ YoungDiagram.interlacedBy_iff.mpr fun _ ↦ ⟨by simp, le_rfl⟩⟩

/-- Chain characterization of `dualInsertSet` along the rightmost column of its grid. -/
theorem ssytToChain_dualInsertSet (Fstar : LocalDualGrowthRules) {n : ℕ} {μ : YoungDiagram}
    (T : TauCeti.BoundedSSYT n μ) (S : Finset (Fin n)) (i : Fin (n + 1)) :
    (ssytToChain (dualInsertSet Fstar T S).2).1 i = dualInsertSetGrid Fstar T S i (Fin.last 1) :=
  congrFun (congrArg Subtype.val (ssytToChain_chainToSSYT _)) i

/-- Chain characterization of `dualInsertSingle` along the rightmost column of its grid. -/
theorem ssytToChain_dualInsertSingle (Fstar : LocalDualGrowthRules) {n : ℕ} {μ : YoungDiagram}
    (T : TauCeti.BoundedSSYT n μ) (a : Fin n) (i : Fin (n + 1)) :
    (ssytToChain (dualInsertSingle Fstar T a).2).1 i =
      dualInsertSetGrid Fstar T {a} i (Fin.last 1) :=
  ssytToChain_dualInsertSet Fstar T {a} i

/-- Chain characterization of `insertMultiset` along the rightmost column of its grid. -/
theorem ssytToChain_insertMultiset (F : LocalGrowthRules) {n : ℕ} {μ : YoungDiagram}
    (T : TauCeti.BoundedSSYT n μ) (I : Multiset (Fin n)) (i : Fin (n + 1)) :
    (ssytToChain (insertMultiset F T I).2).1 i = insertMultisetGrid F T I i (Fin.last 1) :=
  congrFun (congrArg Subtype.val (ssytToChain_chainToSSYT _)) i

/-- Chain characterization of `insertSingle` along the rightmost column of its grid. -/
theorem ssytToChain_insertSingle (F : LocalGrowthRules) {n : ℕ} {μ : YoungDiagram}
    (T : TauCeti.BoundedSSYT n μ) (a : Fin n) (i : Fin (n + 1)) :
    (ssytToChain (insertSingle F T a).2).1 i = insertMultisetGrid F T {a} i (Fin.last 1) :=
  ssytToChain_insertMultiset F T {a} i

/-- Empty-list evaluation of `dualInsertListSeq`. -/
theorem dualInsertListSeq_nil (Fstar : LocalDualGrowthRules) {n : ℕ}
    (x : Σ μ : YoungDiagram, TauCeti.BoundedSSYT n μ) : dualInsertListSeq Fstar x [] = x := rfl

/-- Empty-list evaluation of `insertListSeq`. -/
theorem insertListSeq_nil (F : LocalGrowthRules) {n : ℕ}
    (x : Σ μ : YoungDiagram, TauCeti.BoundedSSYT n μ) : insertListSeq F x [] = x := rfl

private theorem card_filter_lt_succ (S : Finset ℕ) (m : ℕ) :
    (S.filter (· < m + 1)).card = (S.filter (· < m)).card + if m ∈ S then 1 else 0 := by
  by_cases hm : m ∈ S
  · have hsub : S.filter (· < m + 1) = insert m (S.filter (· < m)) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_insert]
      exact ⟨fun ⟨h1, h2⟩ ↦ (Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h2)).elim Or.inl
          fun hlt ↦ Or.inr ⟨h1, hlt⟩,
        fun h ↦ h.elim (fun hr ↦ by subst hr; exact ⟨hm, Nat.lt_succ_self _⟩)
          fun ⟨h1, h2⟩ ↦ ⟨h1, by omega⟩⟩
    rw [hsub, Finset.card_insert_of_notMem (by simp), ite_eq_left_iff.mpr fun h ↦ (h hm).elim]
  · have hsub : S.filter (· < m + 1) = S.filter (· < m) := by
      ext r; simp only [Finset.mem_filter]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, (Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h2)).elim
          (fun hr ↦ (hm (hr ▸ h1)).elim) id⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by omega⟩⟩
    rw [hsub, ite_eq_right_iff.mpr fun h ↦ (hm h).elim, add_zero]

private theorem card_filter_le_eq (S : Finset ℕ) (m : ℕ) :
    (S.filter (· ≤ m)).card = (S.filter (· < m)).card + if m ∈ S then 1 else 0 := by
  have h : S.filter (· ≤ m) = S.filter (· < m + 1) := by ext r; simp
  rw [h, card_filter_lt_succ]

/-- Identify the `k`-th element of `S.orderEmbOfFin rfl` by counting elements strictly below `m`. -/
theorem orderEmbOfFin_eq_of_card_filter_lt {S : Finset ℕ} {m : ℕ} (hm : m ∈ S)
    {k : ℕ} (hk : (S.filter (· < m)).card = k) (hlt : k < S.card) :
    S.orderEmbOfFin rfl ⟨k, hlt⟩ = m := by
  obtain ⟨t, ht⟩ := (S.orderIsoOfFin rfl).surjective ⟨m, hm⟩
  have htm : S.orderEmbOfFin rfl t = m := congrArg Subtype.val ht
  have hcard : (S.filter (· < m)).card = t.1 := by
    have hbij : (S.filter (· < m)) = (Finset.Iio t).image (fun u ↦ S.orderEmbOfFin rfl u) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_Iio]
      refine ⟨fun ⟨hrS, hrlt⟩ ↦ ?_, fun ⟨u, hut, hu⟩ ↦
        ⟨hu ▸ Finset.orderEmbOfFin_mem S rfl u,
          hu ▸ htm ▸ (S.orderEmbOfFin rfl).lt_iff_lt.mpr hut⟩⟩
      obtain ⟨u, hu⟩ := (S.orderIsoOfFin rfl).surjective ⟨r, hrS⟩
      have hur : S.orderEmbOfFin rfl u = r := congrArg Subtype.val hu
      exact ⟨u, (S.orderEmbOfFin rfl).lt_iff_lt.mp (by rw [hur, htm]; exact hrlt), hur⟩
    rw [hbij, Finset.card_image_of_injective _ (S.orderEmbOfFin rfl).injective, Fin.card_Iio]
  rw [show (⟨k, hlt⟩ : Fin S.card) = t from Fin.ext (by dsimp; omega), htm]

/-! ### Row-Carry Characterization of `dualRowGrowthRules` -/

/-- Row-by-row carry propagation for a local dual row square `(μ, rho, lam, ν, b)`. -/
def dualRowCarry (μ rho lam : YoungDiagram) (b : ℕ) : ℕ → ℕ
  | 0 => b
  | r + 1 =>
    if rho.rowLen r ≤ lam.rowLen r then rho.rowLen r - μ.rowLen r
    else dualRowCarry μ rho lam b r

@[simp] theorem dualRowCarry_zero (μ rho lam : YoungDiagram) (b : ℕ) :
    dualRowCarry μ rho lam b 0 = b := by rfl

@[simp] theorem dualRowCarry_succ (μ rho lam : YoungDiagram) (b r : ℕ) :
    dualRowCarry μ rho lam b (r + 1) =
      if rho.rowLen r ≤ lam.rowLen r then rho.rowLen r - μ.rowLen r
      else dualRowCarry μ rho lam b r := by rfl

private theorem dualRow_addLe_eq_remLt {lam rho : YoungDiagram} (h : DualCompatible lam rho)
    (m : ℕ) :
    ((dualAddRows lam rho).filter (· ≤ m)).card =
      ((dualRemRows lam rho).filter (· < m)).card +
        (if rho.rowLen m ≤ lam.rowLen m then 1 else 0) := by
  induction m with
  | zero =>
    rw [card_filter_le_eq]
    have h1 : (dualAddRows lam rho).filter (· < 0) = ∅ := by ext r; simp
    have h2 : (dualRemRows lam rho).filter (· < 0) = ∅ := by ext r; simp
    rw [h1, h2, Finset.card_empty, zero_add, zero_add]
    have h0 : 0 ∈ dualAddRows lam rho ↔ rho.rowLen 0 ≤ lam.rowLen 0 := by
      rw [mem_dualAddRows]; simp
    simp [h0]
  | succ m ih =>
    have hadd_step : ((dualAddRows lam rho).filter (· ≤ m + 1)).card =
        ((dualAddRows lam rho).filter (· ≤ m)).card +
          if m + 1 ∈ dualAddRows lam rho then 1 else 0 := by
      rw [card_filter_le_eq, show (dualAddRows lam rho).filter (· < m + 1) =
        (dualAddRows lam rho).filter (· ≤ m) by ext r; simp]
    rw [hadd_step, card_filter_lt_succ, ih]
    have hm := dualCompatible_iff.mp h m; have hm1 := dualCompatible_iff.mp h (m + 1)
    have hlam := lam.rowLen_anti m (m + 1) (by omega)
    have hrho := rho.rowLen_anti m (m + 1) (by omega)
    have hA : m + 1 ∈ dualAddRows lam rho ↔
        rho.rowLen (m + 1) ≤ lam.rowLen (m + 1) ∧ lam.rowLen (m + 1) < rho.rowLen m := by
      rw [mem_dualAddRows]; exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2 m rfl⟩,
        fun ⟨h1, h2⟩ ↦ ⟨h1, fun r' hr' ↦ by rw [show r' = m by omega]; exact h2⟩⟩
    by_cases h1 : rho.rowLen m ≤ lam.rowLen m <;>
      by_cases h2 : lam.rowLen (m + 1) < rho.rowLen m <;>
      by_cases h3 : rho.rowLen (m + 1) ≤ lam.rowLen (m + 1) <;>
      simp [hA, mem_dualRemRows, h1, h2, h3] <;> omega

/-- Exact row-by-row formula for `dualRowGrowthRules` in terms of `dualRowCarry`. -/
theorem rowLen_dualRowGrowthRules_carry {lam rho μ : YoungDiagram} {b : ℕ}
    (hb : b ≤ 1) (hμ : μ ∈ downDualSetPair lam rho ((lam ⊓ rho).card - μ.card + b)) :
    let ν := (dualRowGrowthRules.rule lam rho ((lam ⊓ rho).card - μ.card + b) ⟨μ, hμ⟩).1
    ∀ r : ℕ,
      ν.rowLen r =
        (if rho.rowLen r ≤ lam.rowLen r then lam.rowLen r + dualRowCarry μ rho lam b r
         else rho.rowLen r) := by
  intro ν
  set k := (lam ⊓ rho).card - μ.card + b
  have hcompat : DualCompatible lam rho := by
    by_contra hnc; simp [downDualSetPair_eq_empty_of_not_dualCompatible hnc] at hμ
  obtain ⟨hlamμ, hrhoμ, _⟩ := mem_downDualSetPair_iff_card.mp hμ
  have hle_inf : μ.card ≤ (lam ⊓ rho).card :=
    Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr (le_inf hlamμ.le hrhoμ.le))
  set d := (dualRemRows lam rho).card
  set R := (downDualSetPairEquiv hcompat k ⟨μ, hμ⟩).1
  set S := (dualRowInsertBij d k (downDualSetPairEquiv hcompat k ⟨μ, hμ⟩)).1
  have hμ_bounds : ∀ r, max (lam.rowLen (r + 1)) (rho.rowLen r - 1) ≤ μ.rowLen r ∧
      μ.rowLen r ≤ min (lam.rowLen r) (rho.rowLen r) := fun r ↦ by
    have h1 := YoungDiagram.interlacedBy_iff.mp hlamμ r
    have h2 := YoungDiagram.isVerticalStrip_iff.mp hrhoμ r
    exact ⟨max_le h1.1 (by omega), le_min h1.2 h2.1⟩
  have hRcard : R.card = (lam ⊓ rho).card - μ.card := by
    have hcol := YoungDiagram.colLen_le_of_le (le_inf hlamμ.le hrhoμ.le) 0
    have hsub_sum : ∑ r ∈ Finset.range ((lam ⊓ rho).colLen 0),
        ((lam ⊓ rho).rowLen r - μ.rowLen r) = (lam ⊓ rho).card - μ.card := by
      rw [YoungDiagram.card_eq_sum_range_rowLen (lam ⊓ rho) le_rfl,
        YoungDiagram.card_eq_sum_range_rowLen μ hcol,
        ← sum_sub_of_le _ fun r _ ↦ (hμ_bounds r).2.trans (by rw [rowLen_inf])]
    rw [← hsub_sum]
    have hsum_rem : ∑ r ∈ Finset.range ((lam ⊓ rho).colLen 0),
        ((lam ⊓ rho).rowLen r - μ.rowLen r) =
        ∑ r ∈ dualRemRows lam rho, ((lam ⊓ rho).rowLen r - μ.rowLen r) := by
      symm; rw [dualRemRows_def]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun r hr hnot ↦ ?_
      rw [Finset.mem_filter] at hnot; have := not_and.mp hnot hr
      have := hμ_bounds r; have := dualCompatible_iff.mp hcompat r; rw [rowLen_inf] at *; omega
    rw [hsum_rem]
    have hRsum : R.card = ∑ t : Fin d, if t ∈ R then 1 else 0 := by
      rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
      exact congrArg (fun s ↦ ∑ _ ∈ s, 1) (by ext t; simp)
    rw [hRsum]
    refine Finset.sum_bij (fun t _ ↦ dualRemRowAt lam rho t)
      (fun t _ ↦ by
        rw [dualRemRowAt_def]
        exact Finset.orderEmbOfFin_mem (dualRemRows lam rho) rfl t)
      (fun _ _ _ _ h ↦ (dualRemRowAt lam rho).injective h)
      (fun r hr ↦ by
        obtain ⟨t, ht⟩ := ((dualRemRows lam rho).orderIsoOfFin rfl).surjective ⟨r, hr⟩
        exact ⟨t, Finset.mem_univ t, by rw [dualRemRowAt_def]; exact congrArg Subtype.val ht⟩)
      fun t _ ↦ ?_
    have hm := Finset.orderEmbOfFin_mem (dualRemRows lam rho) rfl t
    rw [← dualRemRowAt_def, mem_dualRemRows] at hm
    have hbm := hμ_bounds (dualRemRowAt lam rho t)
    have htR : t ∈ R ↔ μ.rowLen (dualRemRowAt lam rho t) <
        (lam ⊓ rho).rowLen (dualRemRowAt lam rho t) :=
      mem_downDualSetPairEquiv_iff hcompat k ⟨μ, hμ⟩ t
    simp only [htR, rowLen_inf]
    have := le_trans (le_max_right _ _) hbm.1
    split_ifs <;> omega
  have hS_zero : (0 : Fin (d + 1)) ∈ S ↔ b = 1 := by
    have hSdef : S = if R.card = k then R.map (Fin.succEmb d)
        else insert 0 (R.map (Fin.succEmb d)) := dualRowInsertBij_apply d k _
    rw [hSdef]; split_ifs with hRk
    · simp only [Finset.mem_map, Fin.coe_succEmb, Fin.succ_ne_zero, and_false, exists_false,
        false_iff]; omega
    · simp only [Finset.mem_insert, true_or, true_iff]; omega
  have hS_succ : ∀ t : Fin d, t.succ ∈ S ↔ t ∈ R := fun t ↦ by
    have hSdef : S = if R.card = k then R.map (Fin.succEmb d)
        else insert 0 (R.map (Fin.succEmb d)) := dualRowInsertBij_apply d k _
    rw [hSdef]; split_ifs <;> simp
  have hrem_lt_le : ∀ m, ((dualRemRows lam rho).filter (· < m)).card ≤ d := fun m ↦
    Finset.card_le_card (Finset.filter_subset _ _)
  have hcarry_inv : ∀ m : ℕ,
      dualRowCarry μ rho lam b m =
        if ((dualAddRows lam rho).filter (· < m)).card =
            ((dualRemRows lam rho).filter (· < m)).card then
          if ⟨((dualRemRows lam rho).filter (· < m)).card,
              Nat.lt_succ_of_le (hrem_lt_le m)⟩ ∈ S then 1 else 0
        else 0 := by
    intro m; induction m with
    | zero =>
      have h1 : (dualAddRows lam rho).filter (· < 0) = ∅ := by ext r; simp
      have h2 : (dualRemRows lam rho).filter (· < 0) = ∅ := by ext r; simp
      simp only [dualRowCarry_zero, h1, h2, Finset.card_empty, ite_true]
      change b = if (0 : Fin (d + 1)) ∈ S then 1 else 0
      by_cases hb1 : b = 1
      · rw [hb1, ite_eq_left_iff.mpr fun hn ↦ (hn (hS_zero.mpr hb1)).elim]
      · rw [show b = 0 by omega, ite_eq_right_iff.mpr fun hm ↦ (hb1 (hS_zero.mp hm)).elim]
    | succ m ih =>
      have hadd_succ : ((dualAddRows lam rho).filter (· < m + 1)).card =
          ((dualAddRows lam rho).filter (· ≤ m)).card :=
        congrArg Finset.card (by ext r; simp)
      have hrem_step := card_filter_lt_succ (dualRemRows lam rho) m
      have htel := dualRow_addLe_eq_remLt hcompat m
      rw [dualRowCarry_succ]
      by_cases hPm : rho.rowLen m ≤ lam.rowLen m
      · rw [ite_eq_left_iff.mpr fun hn ↦ (hn hPm).elim, hadd_succ, htel,
          ite_eq_left_iff.mpr fun hn ↦ (hn hPm).elim]
        by_cases hmR : m ∈ dualRemRows lam rho
        · rw [ite_eq_left_iff.mpr fun hn ↦ (hn hmR).elim] at hrem_step
          rw [ite_eq_left_iff.mpr fun hn ↦ (hn hrem_step.symm).elim]
          have hlt_d : ((dualRemRows lam rho).filter (· < m)).card < d :=
            Finset.card_lt_card <| Finset.ssubset_iff_subset_ne.mpr
              ⟨Finset.filter_subset _ _, fun heq ↦ by
                have := Finset.mem_filter.mp (heq ▸ hmR); omega⟩
          let t : Fin d := ⟨((dualRemRows lam rho).filter (· < m)).card, hlt_d⟩
          have ht_eq : dualRemRowAt lam rho t = m := by
            rw [dualRemRowAt_def]; exact orderEmbOfFin_eq_of_card_filter_lt hmR rfl hlt_d
          have hfin_eq : (⟨((dualRemRows lam rho).filter (· < m + 1)).card,
              Nat.lt_succ_of_le (hrem_lt_le (m + 1))⟩ : Fin (d + 1)) = t.succ := Fin.ext hrem_step
          rw [hfin_eq]; simp only [hS_succ t]
          have htR : t ∈ R ↔ μ.rowLen m < rho.rowLen m := by
            rw [mem_downDualSetPairEquiv_iff hcompat k ⟨μ, hμ⟩ t, ht_eq, rowLen_inf,
              min_eq_right hPm]
          have hbm := hμ_bounds m
          by_cases hlt : μ.rowLen m < rho.rowLen m
          · rw [ite_eq_left_iff.mpr fun hn ↦ (hn (htR.mpr hlt)).elim]
            have := le_trans (le_max_right _ _) hbm.1; omega
          · rw [ite_eq_right_iff.mpr fun hm ↦ (hlt (htR.mp hm)).elim]
            have := le_trans hbm.2 (min_le_right _ _); omega
        · rw [ite_eq_right_iff.mpr fun hn ↦ (hmR hn).elim, add_zero] at hrem_step
          rw [ite_eq_right_iff.mpr (by omega)]
          rw [mem_dualRemRows] at hmR
          have hbm := hμ_bounds m
          have := le_trans (le_max_left _ _) hbm.1; have := le_trans hbm.2 (min_le_right _ _); omega
      · rw [ite_eq_right_iff.mpr fun hm ↦ (hPm hm).elim, ih]
        have hmA : m ∉ dualAddRows lam rho := fun hm ↦ hPm (mem_dualAddRows.mp hm).1
        have hmR : m ∉ dualRemRows lam rho := fun hm ↦ hPm (mem_dualRemRows.mp hm).1
        have hadd_eq : ((dualAddRows lam rho).filter (· < m + 1)).card =
            ((dualAddRows lam rho).filter (· < m)).card := by
          rw [card_filter_lt_succ, ite_eq_right_iff.mpr fun hm ↦ (hmA hm).elim, add_zero]
        have hrem_eq : ((dualRemRows lam rho).filter (· < m + 1)).card =
            ((dualRemRows lam rho).filter (· < m)).card := by
          rw [card_filter_lt_succ, ite_eq_right_iff.mpr fun hm ↦ (hmR hm).elim, add_zero]
        have hfin_eq : (⟨((dualRemRows lam rho).filter (· < m + 1)).card,
            Nat.lt_succ_of_le (hrem_lt_le (m + 1))⟩ : Fin (d + 1)) =
            ⟨((dualRemRows lam rho).filter (· < m)).card, Nat.lt_succ_of_le (hrem_lt_le m)⟩ :=
          Fin.ext hrem_eq
        rw [hadd_eq, hfin_eq]
        by_cases heq : ((dualAddRows lam rho).filter (· < m)).card =
            ((dualRemRows lam rho).filter (· < m)).card
        · rw [ite_eq_left_iff.mpr fun hn ↦ (hn heq).elim,
            ite_eq_left_iff.mpr fun hn ↦ (hn (heq.trans hrem_eq.symm)).elim]
        · rw [ite_eq_right_iff.mpr fun hm ↦ (heq hm).elim,
            ite_eq_right_iff.mpr fun hm ↦ (heq (hm.trans hrem_eq)).elim]
  intro r
  obtain ⟨hν1, hν2, _⟩ := mem_upDualSet.mp (dualRowGrowthRules.rule lam rho k ⟨μ, hμ⟩).2
  change ν.IsVerticalStrip lam at hν1; change ν.InterlacedBy rho at hν2
  have hν_v := YoungDiagram.isVerticalStrip_iff.mp hν1 r
  have hν_h := YoungDiagram.interlacedBy_iff.mp hν2
  by_cases hPr : rho.rowLen r ≤ lam.rowLen r
  · rw [ite_eq_left_iff.mpr fun hn ↦ (hn hPr).elim]
    have htel := dualRow_addLe_eq_remLt hcompat r
    rw [card_filter_le_eq, ite_eq_left_iff.mpr fun hn ↦ (hn hPr).elim] at htel
    by_cases hrA : r ∈ dualAddRows lam rho
    · rw [ite_eq_left_iff.mpr fun hn ↦ (hn hrA).elim] at htel
      have hcard_eq : ((dualAddRows lam rho).filter (· < r)).card =
          ((dualRemRows lam rho).filter (· < r)).card := by omega
      have hlt_A : ((dualRemRows lam rho).filter (· < r)).card < (dualAddRows lam rho).card := by
        rw [card_dualAddRows hcompat]; exact Nat.lt_succ_of_le (hrem_lt_le r)
      let s : Fin (dualAddRows lam rho).card :=
        ⟨((dualRemRows lam rho).filter (· < r)).card, hlt_A⟩
      have hs_eq : dualAddRowAt lam rho s = r := by
        rw [dualAddRowAt_def]; exact orderEmbOfFin_eq_of_card_filter_lt hrA hcard_eq hlt_A
      have hlt_iff := lt_rowLen_dualRowGrowthRules_iff hcompat k ⟨μ, hμ⟩ s
      change (lam ⊔ rho).rowLen (dualAddRowAt lam rho s) < ν.rowLen (dualAddRowAt lam rho s) ↔
        _ at hlt_iff
      rw [hs_eq, rowLen_sup, max_eq_left hPr] at hlt_iff
      have hfin : finCongr (card_dualAddRows hcompat) s =
          ⟨((dualRemRows lam rho).filter (· < r)).card, Nat.lt_succ_of_le (hrem_lt_le r)⟩ :=
        Fin.ext rfl
      rw [hcarry_inv r, ite_eq_left_iff.mpr fun hn ↦ (hn hcard_eq).elim, ← hfin]
      by_cases hmem : finCongr (card_dualAddRows hcompat) s ∈ S
      · rw [ite_eq_left_iff.mpr fun hn ↦ (hn hmem).elim]; have := hlt_iff.mpr hmem; omega
      · rw [ite_eq_right_iff.mpr fun hm ↦ (hmem hm).elim, add_zero]
        have : ¬ lam.rowLen r < ν.rowLen r := fun hgt ↦ hmem (hlt_iff.mp hgt)
        omega
    · rw [ite_eq_right_iff.mpr fun hm ↦ (hrA hm).elim, add_zero] at htel
      rw [hcarry_inv r, ite_eq_right_iff.mpr (by omega), add_zero]
      rcases r with _ | r'
      · exact (hrA (mem_dualAddRows.mpr ⟨hPr, fun _ he ↦ by omega⟩)).elim
      · have hle_prev : rho.rowLen r' ≤ lam.rowLen (r' + 1) := by
          by_contra hlt; rw [not_le] at hlt
          exact hrA (mem_dualAddRows.mpr ⟨hPr, fun r'' hr'' ↦ by
            rw [show r'' = r' by omega]; exact hlt⟩)
        have := (hν_h r').1; omega
  · rw [ite_eq_right_iff.mpr fun hm ↦ (hPr hm).elim]
    have := (dualCompatible_iff.mp hcompat r).2; have := (hν_h r).2; omega

/-! ### 1-Dimensional Dual Row Automaton and Reverse Traceability -/

private def dualRowOpS {n : ℕ} (t : Fin (n + 1) → ℕ) (c : Fin n → ℕ) : Fin (n + 1) → ℕ :=
  Fin.induction 0 (fun i prev ↦ if prev ≤ t i.succ then t i.succ + c i else prev)

private def dualRowOpB {n : ℕ} (t : Fin (n + 1) → ℕ) (c : Fin n → ℕ) (i : Fin n) : ℕ :=
  if dualRowOpS t c i.castSucc ≤ t i.succ then
    dualRowOpS t c i.castSucc - t i.castSucc
  else c i

@[simp] private theorem dualRowOpS_succ {n : ℕ} (t : Fin (n + 1) → ℕ) (c : Fin n → ℕ) (i : Fin n) :
    dualRowOpS t c i.succ =
      if dualRowOpS t c i.castSucc ≤ t i.succ then t i.succ + c i
      else dualRowOpS t c i.castSucc := by
  simp only [dualRowOpS, Fin.induction_succ]; rfl

private theorem dualRowOpS_bounds {n : ℕ} {t : Fin (n + 1) → ℕ} (ht0 : t 0 = 0)
    (ht : Monotone t) {c : Fin n → ℕ} (hc : ∀ i, c i ≤ 1) :
    ∀ i, t i ≤ dualRowOpS t c i ∧ dualRowOpS t c i ≤ t i + 1 := fun i ↦ by
  induction i using Fin.induction with
  | zero => simp [dualRowOpS, ht0]
  | succ i ih =>
    rw [dualRowOpS_succ]; have := ht (Fin.castSucc_lt_succ (i := i)).le; have := hc i
    split_ifs <;> omega

private theorem dualRowOpB_le_one {n : ℕ} {t : Fin (n + 1) → ℕ} (ht0 : t 0 = 0)
    (ht : Monotone t) {c : Fin n → ℕ} (hc : ∀ i, c i ≤ 1) (i : Fin n) :
    dualRowOpB t c i ≤ 1 := by
  rw [dualRowOpB]; have := dualRowOpS_bounds ht0 ht hc i.castSucc; have := hc i
  split_ifs <;> omega

private theorem dualRowOpS_mono {n : ℕ} (t : Fin (n + 1) → ℕ) (c : Fin n → ℕ) :
    Monotone (dualRowOpS t c) :=
  Fin.monotone_iff_le_succ.mpr fun i ↦ by rw [dualRowOpS_succ]; split_ifs <;> omega

private theorem dualRowOp_zero_input {n : ℕ} {t : Fin (n + 1) → ℕ} (ht0 : t 0 = 0)
    (ht : Monotone t) :
    (∀ i, dualRowOpS t (fun _ ↦ 0) i = t i) ∧ (∀ i, dualRowOpB t (fun _ ↦ 0) i = 0) := by
  have hS : ∀ i, dualRowOpS t (fun _ ↦ 0) i = t i := fun i ↦ by
    induction i using Fin.induction with
    | zero => exact ht0.symm
    | succ i ih =>
      rw [dualRowOpS_succ, ih, add_zero,
        ite_eq_left_iff.mpr fun hn ↦ (hn (ht (Fin.castSucc_lt_succ (i := i)).le)).elim]
  exact ⟨hS, fun i ↦ by
    rw [dualRowOpB, hS,
      ite_eq_left_iff.mpr fun hn ↦ (hn (ht (Fin.castSucc_lt_succ (i := i)).le)).elim, Nat.sub_self]⟩

private theorem dualRowOp_split_single {n : ℕ} {t : Fin (n + 1) → ℕ} (ht0 : t 0 = 0)
    (ht : Monotone t) (a : Fin n) (c' : Fin n → ℕ) (hc'1 : ∀ i, c' i ≤ 1)
    (hc' : ∀ i : Fin n, a ≤ i → c' i = 0) :
    let e : Fin n → ℕ := fun i ↦ if i = a then 1 else 0
    let s1 := dualRowOpS t e
    let b1 := dualRowOpB t e
    let s2 := dualRowOpS s1 c'
    let b2 := dualRowOpB s1 c'
    (∀ i, s2 i = dualRowOpS t (fun j ↦ e j + c' j) i) ∧
    (∀ i, b1 i + b2 i = dualRowOpB t (fun j ↦ e j + c' j) i) ∧
    (∀ i, b2 i ≤ 1) ∧
    ((∀ i, b1 i = 0) ∨ ∃ a' : Fin n, a < a' ∧
      (∀ i, b1 i = if i = a' then 1 else 0) ∧ (∀ i, a' ≤ i → b2 i = 0)) := by
  intro e s1 b1 s2 b2
  have hsum1 : ∀ i, e i + c' i ≤ 1 := fun i ↦ by
    dsimp only [e]; split_ifs with h
    · rw [h, hc' a le_rfl]
    · have := hc'1 i; omega
  have hs1_0 : s1 0 = 0 := rfl
  have hs1_mono : Monotone s1 := dualRowOpS_mono t e
  have hs1_le : ∀ i : Fin (n + 1), i.1 ≤ a.1 → s1 i = t i := fun i hi ↦ by
    induction i using Fin.induction with
    | zero => exact ht0.symm
    | succ i ih =>
      have hne : i ≠ a := fun h ↦ by subst i; simp only [Fin.val_succ] at hi; omega
      rw [show s1 i.succ = if s1 i.castSucc ≤ t i.succ then t i.succ + e i else s1 i.castSucc
            from dualRowOpS_succ t e i,
        ih (by simp only [Fin.val_succ] at hi; simp; omega),
        show e i = 0 from ite_eq_right_iff.mpr fun h ↦ (hne h).elim, add_zero,
        ite_eq_left_iff.mpr fun hn ↦ (hn (ht (Fin.castSucc_lt_succ (i := i)).le)).elim]
  have hs1_succ_a : s1 a.succ = t a.succ + 1 := by
    rw [show s1 a.succ = if s1 a.castSucc ≤ t a.succ then t a.succ + e a else s1 a.castSucc
          from dualRowOpS_succ t e a,
      hs1_le a.castSucc le_rfl, show e a = 1 from ite_eq_left_iff.mpr fun h ↦ (h rfl).elim,
      ite_eq_left_iff.mpr fun hn ↦ (hn (ht (Fin.castSucc_lt_succ (i := a)).le)).elim]
  set sD := dualRowOpS t (fun j ↦ e j + c' j)
  set bD := dualRowOpB t (fun j ↦ e j + c' j)
  have hs2_eq_sD_le : ∀ i : Fin (n + 1), i.1 ≤ a.1 → s2 i = sD i := fun i hi ↦ by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih =>
      have hne : i ≠ a := fun h ↦ by subst i; simp only [Fin.val_succ] at hi; omega
      rw [show s2 i.succ = if s2 i.castSucc ≤ s1 i.succ then s1 i.succ + c' i else s2 i.castSucc
            from dualRowOpS_succ s1 c' i,
        show sD i.succ = if sD i.castSucc ≤ t i.succ then t i.succ + (e i + c' i) else sD i.castSucc
            from dualRowOpS_succ t _ i,
        ih (by simp only [Fin.val_succ] at hi; simp; omega),
        hs1_le i.succ (by simp only [Fin.val_succ] at hi ⊢; omega),
        show e i = 0 from ite_eq_right_iff.mpr fun h ↦ (hne h).elim, zero_add]
  have hs2_succ_a : s2 a.succ = s1 a.succ := by
    rw [show s2 a.succ = if s2 a.castSucc ≤ s1 a.succ then s1 a.succ + c' a else s2 a.castSucc
          from dualRowOpS_succ s1 c' a, hc' a le_rfl, add_zero, hs1_succ_a]
    have hb2 : s1 a.castSucc ≤ s2 a.castSucc ∧ s2 a.castSucc ≤ s1 a.castSucc + 1 :=
      dualRowOpS_bounds hs1_0 hs1_mono hc'1 a.castSucc
    rw [hs1_le a.castSucc le_rfl] at hb2
    have := ht (Fin.castSucc_lt_succ (i := a)).le; rw [ite_eq_left_iff.mpr (by omega)]
  have hsD_succ_a : sD a.succ = s1 a.succ := by
    rw [show sD a.succ = if sD a.castSucc ≤ t a.succ then t a.succ + (e a + c' a) else sD a.castSucc
          from dualRowOpS_succ t _ a,
      show e a = 1 from ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, hc' a le_rfl, add_zero,
        hs1_succ_a]
    have hbD : t a.castSucc ≤ sD a.castSucc ∧ sD a.castSucc ≤ t a.castSucc + 1 :=
      dualRowOpS_bounds ht0 ht hsum1 a.castSucc
    have := ht (Fin.castSucc_lt_succ (i := a)).le; split_ifs <;> omega
  have hs2_eq_s1_gt : ∀ i : Fin (n + 1), a.1 < i.1 → s2 i = s1 i := fun i hi ↦ by
    induction i using Fin.induction with
    | zero => simp at hi
    | succ i ih =>
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with heq | hgt
      · have hia : i = a := Fin.ext heq.symm; subst i; exact hs2_succ_a
      · rw [show s2 i.succ = if s2 i.castSucc ≤ s1 i.succ then s1 i.succ + c' i else s2 i.castSucc
              from dualRowOpS_succ s1 c' i,
          ih hgt, hc' i (le_of_lt (show a < i from hgt)), add_zero,
          ite_eq_left_iff.mpr fun hn ↦ (hn (hs1_mono (Fin.castSucc_lt_succ (i := i)).le)).elim]
  have hsD_eq_s1_gt : ∀ i : Fin (n + 1), a.1 < i.1 → sD i = s1 i := fun i hi ↦ by
    induction i using Fin.induction with
    | zero => simp at hi
    | succ i ih =>
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with heq | hgt
      · have hia : i = a := Fin.ext heq.symm; subst i; exact hsD_succ_a
      · rw [show sD i.succ = if sD i.castSucc ≤ t i.succ then t i.succ + (e i + c' i)
              else sD i.castSucc from dualRowOpS_succ t _ i,
          show s1 i.succ = if s1 i.castSucc ≤ t i.succ then t i.succ + e i else s1 i.castSucc
              from dualRowOpS_succ t e i, ih hgt, hc' i (le_of_lt (show a < i from hgt)), add_zero]
  have hb1_le_a : ∀ i : Fin n, i.1 ≤ a.1 → b1 i = 0 := fun i hi ↦ by
    change (if s1 i.castSucc ≤ t i.succ then s1 i.castSucc - t i.castSucc else e i) = 0
    rw [hs1_le i.castSucc hi,
      ite_eq_left_iff.mpr fun hn ↦ (hn (ht (Fin.castSucc_lt_succ (i := i)).le)).elim, Nat.sub_self]
  have hb2_gt_a : ∀ i : Fin n, a < i → b2 i = 0 := fun i hi ↦ by
    change (if s2 i.castSucc ≤ s1 i.succ then s2 i.castSucc - s1 i.castSucc else c' i) = 0
    rw [hs2_eq_s1_gt i.castSucc hi,
      ite_eq_left_iff.mpr fun hn ↦ (hn (hs1_mono (Fin.castSucc_lt_succ (i := i)).le)).elim,
      Nat.sub_self]
  refine ⟨fun i ↦ by
      by_cases hi : i.1 ≤ a.1
      · exact hs2_eq_sD_le i hi
      · rw [hs2_eq_s1_gt i (by omega), hsD_eq_s1_gt i (by omega)],
    fun i ↦ ?_, dualRowOpB_le_one hs1_0 hs1_mono hc'1, ?_⟩
  · by_cases h1 : i.1 < a.1
    · have hne : i ≠ a := fun h ↦ by subst i; exact lt_irrefl _ h1
      rw [hb1_le_a i (le_of_lt h1), zero_add]
      change (if s2 i.castSucc ≤ s1 i.succ then s2 i.castSucc - s1 i.castSucc else c' i) =
        if sD i.castSucc ≤ t i.succ then sD i.castSucc - t i.castSucc else e i + c' i
      rw [hs2_eq_sD_le i.castSucc (le_of_lt h1), hs1_le i.succ (by simp; omega),
        hs1_le i.castSucc (le_of_lt h1),
        show e i = 0 from ite_eq_right_iff.mpr fun h ↦ (hne h).elim, zero_add]
    · by_cases h2 : i = a
      · subst i; rw [hb1_le_a a le_rfl, zero_add]
        change (if s2 a.castSucc ≤ s1 a.succ then s2 a.castSucc - s1 a.castSucc else c' a) =
          if sD a.castSucc ≤ t a.succ then sD a.castSucc - t a.castSucc else e a + c' a
        rw [hs2_eq_sD_le a.castSucc le_rfl, hs1_le a.castSucc le_rfl, hs1_succ_a,
          show e a = 1 from ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, hc' a le_rfl, add_zero]
        have hbD : t a.castSucc ≤ sD a.castSucc ∧ sD a.castSucc ≤ t a.castSucc + 1 :=
          dualRowOpS_bounds ht0 ht hsum1 a.castSucc
        have := ht (Fin.castSucc_lt_succ (i := a)).le; split_ifs <;> omega
      · have hgt : a < i := Fin.lt_def.mpr (by have : i.1 ≠ a.1 := fun h ↦ h2 (Fin.ext h); omega)
        rw [hb2_gt_a i hgt, add_zero]
        change (if s1 i.castSucc ≤ t i.succ then s1 i.castSucc - t i.castSucc else e i) =
          if sD i.castSucc ≤ t i.succ then sD i.castSucc - t i.castSucc else e i + c' i
        rw [hsD_eq_s1_gt i.castSucc hgt, hc' i (le_of_lt hgt), add_zero]
  · by_cases hex : ∃ i : Fin n, a < i ∧ t i.castSucc < t i.succ
    · classical
      let P := Finset.univ.filter fun i : Fin n ↦ a < i ∧ t i.castSucc < t i.succ
      have hPne : P.Nonempty := let ⟨i, hi⟩ :=
        hex; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
      let a' := P.min' hPne
      have ha'_mem := Finset.mem_filter.mp (Finset.min'_mem P hPne)
      have ha_lt : a < a' := ha'_mem.2.1; have ht_lt : t a'.castSucc < t a'.succ := ha'_mem.2.2
      have ht_flat : ∀ i : Fin n, a < i → i < a' → t i.succ = t i.castSucc := fun i h1 h2 ↦ by
        have := ht (Fin.castSucc_lt_succ (i := i)).le; by_contra hne
        exact not_lt.mpr (Finset.min'_le P i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1,
          by omega⟩)) h2
      have hs1_mid : ∀ i : Fin (n + 1), a.1 < i.1 → i.1 ≤ a'.1 → s1 i = t i + 1 := fun i h1 h2 ↦ by
        induction i using Fin.induction with
        | zero => simp at h1
        | succ i ih =>
          rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h1) with heq | hgt
          · have hia : i = a := Fin.ext heq.symm; subst i; exact hs1_succ_a
          · have hia' : i < a' := Fin.lt_def.mpr (by simp only [Fin.val_succ] at h2; omega)
            rw [show s1 i.succ = if s1 i.castSucc ≤ t i.succ then t i.succ + e i else s1 i.castSucc
                  from dualRowOpS_succ t e i, ih hgt (by simp; omega), ht_flat i hgt hia']
            split_ifs <;> omega
      have hs1_hi : ∀ i : Fin (n + 1), a'.1 < i.1 → s1 i = t i := fun i h1 ↦ by
        induction i using Fin.induction with
        | zero => simp at h1
        | succ i ih =>
          rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h1) with heq | hgt
          · have hia' : i = a' := Fin.ext heq.symm; subst i
            rw [show s1 a'.succ = if s1 a'.castSucc ≤ t a'.succ then t a'.succ + e a'
                  else s1 a'.castSucc from dualRowOpS_succ t e a',
              hs1_mid a'.castSucc ha_lt le_rfl,
              show e a' = 0 from ite_eq_right_iff.mpr fun h ↦ (ha_lt.ne' h).elim, add_zero,
              ite_eq_left_iff.mpr (by omega)]
          · have hne : i ≠ a := fun h ↦ by subst i; exact lt_asymm ha_lt hgt
            rw [show s1 i.succ = if s1 i.castSucc ≤ t i.succ then t i.succ + e i else s1 i.castSucc
                  from dualRowOpS_succ t e i, ih hgt,
              show e i = 0 from ite_eq_right_iff.mpr fun h ↦ (hne h).elim, add_zero,
              ite_eq_left_iff.mpr fun hn ↦ (hn (ht (Fin.castSucc_lt_succ (i := i)).le)).elim]
      right; refine ⟨a', ha_lt, fun i ↦ ?_, fun i hi ↦ hb2_gt_a i (lt_of_lt_of_le ha_lt hi)⟩
      by_cases h1 : i.1 ≤ a.1
      · rw [hb1_le_a i h1, ite_eq_right_iff.mpr fun (h : i = a') ↦ (not_le.mpr ha_lt (h ▸ h1)).elim]
      · by_cases h2 : i < a'
        · have hgt : a < i := Fin.lt_def.mpr (by omega)
          change (if s1 i.castSucc ≤ t i.succ then s1 i.castSucc - t i.castSucc else e i) = _
          rw [hs1_mid i.castSucc hgt (le_of_lt h2), ht_flat i hgt h2,
            show e i = 0 from ite_eq_right_iff.mpr fun h ↦ (hgt.ne' h).elim,
            ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr fun h ↦ (h2.ne h).elim]
        · by_cases heq : i = a'
          · subst i
            change (if s1 a'.castSucc ≤ t a'.succ then s1 a'.castSucc - t a'.castSucc else e a') = _
            rw [hs1_mid a'.castSucc ha_lt le_rfl, ite_eq_left_iff.mpr (by omega),
              ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]; omega
          · have hgt : a'.1 < i.1 := by have : i.1 ≠ a'.1 := fun h ↦ heq (Fin.ext h); omega
            change (if s1 i.castSucc ≤ t i.succ then s1 i.castSucc - t i.castSucc else e i) = _
            rw [hs1_hi i.castSucc hgt,
              ite_eq_left_iff.mpr fun hn ↦ (hn (ht (Fin.castSucc_lt_succ (i := i)).le)).elim,
              Nat.sub_self, ite_eq_right_iff.mpr fun h ↦ (heq h).elim]
    · have ht_flat : ∀ i : Fin n, a < i → t i.succ = t i.castSucc := fun i h1 ↦ by
        have := ht (Fin.castSucc_lt_succ (i := i)).le; by_contra hne; exact hex ⟨i, h1, by omega⟩
      have hs1_gt : ∀ i : Fin (n + 1), a.1 < i.1 → s1 i = t i + 1 := fun i h1 ↦ by
        induction i using Fin.induction with
        | zero => simp at h1
        | succ i ih =>
          rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h1) with heq | hgt
          · have hia : i = a := Fin.ext heq.symm; subst i; exact hs1_succ_a
          · rw [show s1 i.succ = if s1 i.castSucc ≤ t i.succ then t i.succ + e i else s1 i.castSucc
                  from dualRowOpS_succ t e i, ih hgt, ht_flat i hgt]; split_ifs <;> omega
      left; intro i; by_cases h1 : i.1 ≤ a.1
      · exact hb1_le_a i h1
      · have hgt : a < i := Fin.lt_def.mpr (by omega)
        change (if s1 i.castSucc ≤ t i.succ then s1 i.castSucc - t i.castSucc else e i) = 0
        rw [hs1_gt i.castSucc hgt, ht_flat i hgt,
          show e i = 0 from ite_eq_right_iff.mpr fun h ↦ (hgt.ne' h).elim,
          ite_eq_right_iff.mpr (by omega)]

private def dualRowInput {n : ℕ} (T : Fin (n + 1) → YoungDiagram) (c : Fin n → ℕ) :
    ℕ → (Fin n → ℕ)
  | 0 => c
  | r + 1 => dualRowOpB (fun i ↦ (T i).rowLen r) (dualRowInput T c r)

private theorem rowLen_dualInsertSetGrid_dualRowGrowthRules {n : ℕ} {μ : YoungDiagram}
    (T : TauCeti.BoundedSSYT n μ) (S : Finset (Fin n)) (r : ℕ) :
    (∀ i : Fin (n + 1),
      (dualInsertSetGrid dualRowGrowthRules T S i (Fin.last 1)).rowLen r =
        dualRowOpS (fun k ↦ ((ssytToChain T).1 k).rowLen r)
          (dualRowInput (ssytToChain T).1 (fun j ↦ if j ∈ S then 1 else 0) r) i) ∧
    (∀ i : Fin n,
      dualRowCarry ((ssytToChain T).1 i.castSucc)
        (dualInsertSetGrid dualRowGrowthRules T S i.castSucc (Fin.last 1))
        ((ssytToChain T).1 i.succ) (if i ∈ S then 1 else 0) r =
        dualRowInput (ssytToChain T).1 (fun j ↦ if j ∈ S then 1 else 0) r i) := by
  have hsp := dualInsertSetGrid_spec dualRowGrowthRules T S
  have hG := (isDualGrowthDiagram_def _ _ _).mp hsp.1
  induction r with
  | zero =>
    refine ⟨fun i ↦ ?_, fun _ ↦ rfl⟩
    induction i using Fin.induction with
    | zero => rw [hsp.2.2 (Fin.last 1)]; simp [dualRowOpS]
    | succ i ih =>
      have hsq := hG.2 i 0
      rw [isLocalDualGrowthSquare_def, show (0 : Fin 1).castSucc = 0 from rfl,
        show (0 : Fin 1).succ = Fin.last 1 from rfl, hsp.2.1 i.castSucc, hsp.2.1 i.succ] at hsq
      obtain ⟨hb, hmem, hν⟩ := hsq
      have hrl := rowLen_dualRowGrowthRules_carry hb hmem 0
      rw [← hν] at hrl; rw [hrl, dualRowOpS_succ, ← ih]; rfl
  | succ r ihr =>
    have hcarry : ∀ i : Fin n,
        dualRowCarry ((ssytToChain T).1 i.castSucc)
          (dualInsertSetGrid dualRowGrowthRules T S i.castSucc (Fin.last 1))
          ((ssytToChain T).1 i.succ) (if i ∈ S then 1 else 0) (r + 1) =
          dualRowInput (ssytToChain T).1 (fun j ↦ if j ∈ S then 1 else 0) (r + 1) i := fun i ↦ by
      rw [dualRowCarry_succ, dualRowInput, dualRowOpB, ihr.1 i.castSucc, ihr.2 i]
    refine ⟨fun i ↦ ?_, hcarry⟩
    induction i using Fin.induction with
    | zero => rw [hsp.2.2 (Fin.last 1)]; simp [dualRowOpS]
    | succ i ih =>
      have hsq := hG.2 i 0
      rw [isLocalDualGrowthSquare_def, show (0 : Fin 1).castSucc = 0 from rfl,
        show (0 : Fin 1).succ = Fin.last 1 from rfl, hsp.2.1 i.castSucc, hsp.2.1 i.succ] at hsq
      obtain ⟨hb, hmem, hν⟩ := hsq
      have hrl := rowLen_dualRowGrowthRules_carry hb hmem (r + 1)
      rw [← hν] at hrl; rw [hrl, dualRowOpS_succ, ← ih, hcarry i]

private theorem dualInsertSet_dualRowGrowthRules_snoc {n : ℕ} {μ : YoungDiagram}
    (T : TauCeti.BoundedSSYT n μ) (a : Fin n) (S : Finset (Fin n))
    (hS : ∀ b ∈ S, b < a) :
    let step1 := dualInsertSingle dualRowGrowthRules T a
    let step2 := dualInsertSet dualRowGrowthRules step1.2 S
    let direct := dualInsertSet dualRowGrowthRules T (insert a S)
    step2.1.1 = direct.1.1 ∧ HEq step2.2 direct.2 := by
  intro step1 step2 direct
  let cT := (ssytToChain T).1; let c1 := (ssytToChain step1.2).1
  let c2 := (ssytToChain step2.2).1; let cD := (ssytToChain direct.2).1
  have hc1_eq : ∀ i, c1 i = dualInsertSetGrid dualRowGrowthRules T {a} i (Fin.last 1) :=
    ssytToChain_dualInsertSingle dualRowGrowthRules T a
  have hc2_eq : ∀ i, c2 i = dualInsertSetGrid dualRowGrowthRules step1.2 S i (Fin.last 1) :=
    ssytToChain_dualInsertSet dualRowGrowthRules step1.2 S
  have hcD_eq : ∀ i, cD i = dualInsertSetGrid dualRowGrowthRules T (insert a S) i (Fin.last 1) :=
    ssytToChain_dualInsertSet dualRowGrowthRules T (insert a S)
  let e0 : Fin n → ℕ := fun j ↦ if j ∈ ({a} : Finset (Fin n)) then 1 else 0
  let c0 : Fin n → ℕ := fun j ↦ if j ∈ S then 1 else 0
  have hsum_ind : (fun j ↦ if j ∈ insert a S then 1 else 0) = fun j ↦ e0 j + c0 j :=
    funext fun j ↦ by
      simp only [e0, c0, Finset.mem_insert, Finset.mem_singleton]
      by_cases hja : j = a
      · subst hja; simp [show j ∉ S from fun hm ↦ lt_irrefl _ (hS j hm)]
      · simp [hja]
  have hmain : ∀ r : ℕ,
      ((∀ i, dualRowInput cT e0 r i = 0) ∧
        (∀ i, dualRowInput c1 c0 r i = dualRowInput cT (fun j ↦ e0 j + c0 j) r i)) ∨
      (∃ ar : Fin n,
        (∀ i, dualRowInput cT e0 r i = if i = ar then 1 else 0) ∧
        (∀ i, dualRowInput c1 c0 r i ≤ 1) ∧
        (∀ i, ar ≤ i → dualRowInput c1 c0 r i = 0) ∧
        (∀ i, dualRowInput cT e0 r i + dualRowInput c1 c0 r i =
          dualRowInput cT (fun j ↦ e0 j + c0 j) r i)) := by
    intro r; induction r with
    | zero =>
      right; refine ⟨a, fun i ↦ by simp [dualRowInput, e0],
        fun i ↦ by dsimp only [dualRowInput, c0]; split_ifs <;> omega,
        fun i hi ↦ ite_eq_right_iff.mpr fun hm ↦ (not_lt.mpr hi (hS i hm)).elim, fun _ ↦ rfl⟩
    | succ r ih =>
      have ht0 : (cT 0).rowLen r = 0 := by dsimp only [cT]; rw [(ssytToChain T).2.1]; simp
      have ht_mono : Monotone (fun k ↦ (cT k).rowLen r) := Fin.monotone_iff_le_succ.mpr fun i ↦
        YoungDiagram.rowLen_le_of_le ((ssytToChain T).2.2.2 i).le r
      have hc1_r : ∀ k, (c1 k).rowLen r =
          dualRowOpS (fun j ↦ (cT j).rowLen r) (dualRowInput cT e0 r) k := fun k ↦ by
        rw [hc1_eq, (rowLen_dualInsertSetGrid_dualRowGrowthRules T {a} r).1]
      rcases ih with ⟨hz, heq⟩ | ⟨ar, ha, hle1, hge, hadd⟩
      · left
        have h0 := dualRowOp_zero_input ht0 ht_mono
        have he0 : dualRowInput cT e0 r = fun _ ↦ 0 := funext hz
        have hc1_cT : (fun k ↦ (c1 k).rowLen r) = fun k ↦ (cT k).rowLen r := funext fun k ↦ by
          rw [hc1_r, he0, h0.1]
        exact ⟨fun i ↦ by dsimp only [dualRowInput]; rw [he0]; exact h0.2 i,
          fun i ↦ by dsimp only [dualRowInput]; rw [hc1_cT, funext heq]⟩
      · have hsp := dualRowOp_split_single ht0 ht_mono ar (dualRowInput c1 c0 r) hle1 hge
        have he_eq : dualRowInput cT e0 r = fun i ↦ if i = ar then 1 else 0 := funext ha
        have hsum_eq : (fun j ↦ (if j = ar then 1 else 0) + dualRowInput c1 c0 r j) =
            dualRowInput cT (fun j ↦ e0 j + c0 j) r := funext fun j ↦ by rw [← ha j, hadd j]
        have hc1_eq' : (fun k ↦ (c1 k).rowLen r) =
            dualRowOpS (fun j ↦ (cT j).rowLen r) (fun i ↦ if i = ar then 1 else 0) :=
          funext fun k ↦ by rw [hc1_r, he_eq]
        rcases hsp.2.2.2 with hzero | ⟨a', _, hb1, hb2⟩
        · left
          refine ⟨fun i ↦ by dsimp only [dualRowInput]; rw [he_eq]; exact hzero i, fun i ↦ ?_⟩
          have h1 := hsp.2.1 i; rw [hzero i, zero_add, hsum_eq] at h1
          dsimp only [dualRowInput]; rw [hc1_eq']; exact h1
        · right
          refine ⟨a', fun i ↦ by dsimp only [dualRowInput]; rw [he_eq]; exact hb1 i,
            fun i ↦ by dsimp only [dualRowInput]; rw [hc1_eq']; exact hsp.2.2.1 i,
            fun i hi ↦ by dsimp only [dualRowInput]; rw [hc1_eq']; exact hb2 i hi,
            fun i ↦ by dsimp only [dualRowInput]; rw [he_eq, hc1_eq', ← hsum_eq]; exact hsp.2.1 i⟩
  have hchain_eq : ∀ i, c2 i = cD i := fun i ↦ YoungDiagram.rowLen_injective <| funext fun r ↦ by
    have ht0 : (cT 0).rowLen r = 0 := by dsimp only [cT]; rw [(ssytToChain T).2.1]; simp
    have ht_mono : Monotone (fun k ↦ (cT k).rowLen r) := Fin.monotone_iff_le_succ.mpr fun j ↦
      YoungDiagram.rowLen_le_of_le ((ssytToChain T).2.2.2 j).le r
    have hc1_r : ∀ k, (c1 k).rowLen r =
        dualRowOpS (fun j ↦ (cT j).rowLen r) (dualRowInput cT e0 r) k := fun k ↦ by
      rw [hc1_eq, (rowLen_dualInsertSetGrid_dualRowGrowthRules T {a} r).1]
    rw [hc2_eq, hcD_eq, (rowLen_dualInsertSetGrid_dualRowGrowthRules step1.2 S r).1,
      (rowLen_dualInsertSetGrid_dualRowGrowthRules T (insert a S) r).1, hsum_ind]
    change dualRowOpS (fun k ↦ (c1 k).rowLen r) (dualRowInput c1 c0 r) i = _
    rcases hmain r with ⟨hz, heq⟩ | ⟨ar, ha, hle1, hge, hadd⟩
    · have h0 := dualRowOp_zero_input ht0 ht_mono
      have he0 : dualRowInput cT e0 r = fun _ ↦ 0 := funext hz
      rw [show (fun k ↦ (c1 k).rowLen r) = fun k ↦ (cT k).rowLen r from
        funext fun k ↦ by rw [hc1_r, he0, h0.1], funext heq]
    · have hsp := dualRowOp_split_single ht0 ht_mono ar (dualRowInput c1 c0 r) hle1 hge
      have he_eq : dualRowInput cT e0 r = fun j ↦ if j = ar then 1 else 0 := funext ha
      have hsum_eq : (fun j ↦ (if j = ar then 1 else 0) + dualRowInput c1 c0 r j) =
          dualRowInput cT (fun j ↦ e0 j + c0 j) r := funext fun j ↦ by rw [← ha j, hadd j]
      rw [show (fun k ↦ (c1 k).rowLen r) =
          dualRowOpS (fun j ↦ (cT j).rowLen r) (fun j ↦ if j = ar then 1 else 0) from
        funext fun k ↦ by rw [hc1_r, he_eq], ← hsum_eq]
      exact hsp.1 i
  have hsh : step2.1.1 = direct.1.1 := by
    have := hchain_eq (Fin.last n); dsimp only [c2, cD] at this
    rwa [(ssytToChain step2.2).2.2.1, (ssytToChain direct.2).2.2.1] at this
  exact ⟨hsh, boundedSSYT_heq_of_chain hsh step2.2 direct.2 hchain_eq⟩

private theorem dualInsertSet_dualRowGrowthRules_empty {n : ℕ} {μ : YoungDiagram}
    (T : TauCeti.BoundedSSYT n μ) :
    (⟨(dualInsertSet dualRowGrowthRules T ∅).1.1,
      (dualInsertSet dualRowGrowthRules T ∅).2⟩ :
      Σ ν : YoungDiagram, TauCeti.BoundedSSYT n ν) = ⟨μ, T⟩ := by
  have hzero_in : ∀ r i,
      dualRowInput (ssytToChain T).1 (fun j ↦ if j ∈ (∅ : Finset (Fin n)) then 1 else 0) r i =
        0 := by
    intro r; induction r with
    | zero => intro i; simp [dualRowInput]
    | succ r ih =>
      intro i
      have ht0 : ((ssytToChain T).1 0).rowLen r = 0 := by rw [(ssytToChain T).2.1]; simp
      have ht_mono : Monotone (fun k ↦ ((ssytToChain T).1 k).rowLen r) :=
        Fin.monotone_iff_le_succ.mpr fun j ↦
          YoungDiagram.rowLen_le_of_le ((ssytToChain T).2.2.2 j).le r
      dsimp only [dualRowInput]; rw [show dualRowInput _ _ r = fun _ ↦ 0 from funext ih]
      exact (dualRowOp_zero_input ht0 ht_mono).2 i
  have hchain : ∀ i,
      (ssytToChain (dualInsertSet dualRowGrowthRules T ∅).2).1 i = (ssytToChain T).1 i := by
    intro i; apply YoungDiagram.rowLen_injective; ext r
    rw [ssytToChain_dualInsertSet, (rowLen_dualInsertSetGrid_dualRowGrowthRules T ∅ r).1]
    have ht0 : ((ssytToChain T).1 0).rowLen r = 0 := by rw [(ssytToChain T).2.1]; simp
    have ht_mono : Monotone (fun k ↦ ((ssytToChain T).1 k).rowLen r) :=
      Fin.monotone_iff_le_succ.mpr fun j ↦
        YoungDiagram.rowLen_le_of_le ((ssytToChain T).2.2.2 j).le r
    rw [show dualRowInput _ _ r = fun _ ↦ 0 from funext (hzero_in r)]
    exact (dualRowOp_zero_input ht0 ht_mono).1 i
  have hsh : (dualInsertSet dualRowGrowthRules T ∅).1.1 = μ := by
    have := hchain (Fin.last n)
    rwa [(ssytToChain (dualInsertSet dualRowGrowthRules T ∅).2).2.2.1,
      (ssytToChain T).2.2.1] at this
  exact Sigma.ext hsh (boundedSSYT_heq_of_chain hsh _ T hchain)

/-- Dual row insertion `F^{row*}` (`dualRowGrowthRules`) is reverse traceable (`L1083`):
dual-inserting a strictly increasing set `l.toFinset` equals sequential single-element dual
insertion in decreasing order `l.reverse`. -/
theorem dualRowGrowthRules_isDualReverseTraceable : IsDualReverseTraceable dualRowGrowthRules := by
  intro n μ T l hpw
  induction l using List.reverseRecOn generalizing μ T with
  | nil =>
    rw [List.toFinset_nil, List.reverse_nil, dualInsertListSeq_nil]
    exact dualInsertSet_dualRowGrowthRules_empty T
  | append_singleton l' a ih =>
    have hpw' := List.pairwise_append.mp hpw
    have hlt : ∀ b ∈ l'.toFinset, b < a := fun b hb ↦
      hpw'.2.2 b (List.mem_toFinset.mp hb) a List.mem_cons_self
    have hfin : (l' ++ [a]).toFinset = insert a l'.toFinset := by ext x; simp
    rw [hfin, List.reverse_append, List.reverse_singleton, List.singleton_append]
    have hsplit := dualInsertSet_dualRowGrowthRules_snoc T a l'.toFinset hlt
    exact (Sigma.ext hsplit.1 hsplit.2).symm.trans
      (ih (dualInsertSingle dualRowGrowthRules T a).2 hpw'.1)

end Papers.arxiv_2404_04014
