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

public import Papers.arxiv_2404_04014.DualRowTraceability

/-!
# Transpose Duality and Traceability of Dual Column Insertion `F^{col*}`

Formalization of transpose duality (`transpose_dualColGrowthRules_rule`) between
`dualColGrowthRules` (`F^{col*}`) and `dualRowGrowthRules` (`F^{row*}`) and the traceability of
dual column insertion (`dualColGrowthRules_isDualTraceable`, `L1083`) for Florian Schreier-Aigner,
*Growth diagram proofs for the Littlewood identities*, `arXiv:2404.04014v1`
(`Littlewood_revisited.tex`, Section 2.3). All declarations in this
module rely only on standard Lean axioms.
-/

public section
open scoped BigOperators
namespace Papers.arxiv_2404_04014

/-! ### Transpose Duality Between `F^{col*}` and `F^{row*}` -/

private theorem card_transpose_yd (μ : YoungDiagram) : μ.transpose.card = μ.card := by
  have hcells : μ.transpose.cells = μ.cells.image Prod.swap := by
    ext ⟨i, j⟩
    simp only [YoungDiagram.mem_cells, YoungDiagram.mem_transpose, Finset.mem_image,
      Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
    exact ⟨fun h ↦ ⟨j, i, h, rfl, rfl⟩, by rintro ⟨a, b, h, rfl, rfl⟩; exact h⟩
  exact (congrArg Finset.card hcells).trans
    (Finset.card_image_of_injective _ Prod.swap_injective)

private theorem transpose_inf_yd (lam rho : YoungDiagram) :
    (lam ⊓ rho).transpose = rho.transpose ⊓ lam.transpose := by
  ext ⟨i, j⟩; simp [YoungDiagram.mem_transpose, and_comm]

private theorem transpose_sup_yd (lam rho : YoungDiagram) :
    (lam ⊔ rho).transpose = rho.transpose ⊔ lam.transpose := by
  ext ⟨i, j⟩; simp [YoungDiagram.mem_transpose, or_comm]

/-- Transposing a diagram in `downDualSetPair lam rho k` lands in
`downDualSetPair rho.transpose lam.transpose k`. -/
theorem mem_downDualSetPair_transpose {lam rho μ : YoungDiagram} {k : ℕ}
    (hμ : μ ∈ downDualSetPair lam rho k) :
    μ.transpose ∈ downDualSetPair rho.transpose lam.transpose k := by
  obtain ⟨h1, h2, hc⟩ := mem_downDualSetPair_iff_card.mp hμ
  refine mem_downDualSetPair_iff_card.mpr
    ⟨YoungDiagram.isVerticalStrip_iff_interlacedBy_transpose.mp h2,
      YoungDiagram.isVerticalStrip_iff_interlacedBy_transpose.mpr
        (by simpa only [YoungDiagram.transpose_transpose] using h1), ?_⟩
  rw [← transpose_inf_yd, card_transpose_yd, card_transpose_yd]; exact hc

private theorem dualCompatible_transpose {lam rho : YoungDiagram} (h : DualCompatible lam rho) :
    DualCompatible rho.transpose lam.transpose := by
  obtain ⟨μ, hμ⟩ := downDualSet_zero_nonempty_iff.mpr h
  have htr := mem_downDualSetPair_transpose (mem_downDualSetPair.mpr (Or.inl hμ))
  by_contra hnc; simp [downDualSetPair_eq_empty_of_not_dualCompatible hnc] at htr

private theorem orderEmbOfFin_rev_of_strictAnti {S₁ S₂ : Finset ℕ} {f : ℕ → ℕ}
    (hcard : S₁.card = S₂.card) (hmap : ∀ r ∈ S₁, f r ∈ S₂)
    (hanti : ∀ r₁ ∈ S₁, ∀ r₂ ∈ S₁, r₁ < r₂ → f r₂ < f r₁) (t : Fin S₁.card) :
    S₂.orderEmbOfFin rfl (t.rev.cast hcard) = f (S₁.orderEmbOfFin rfl t) := by
  set m := f (S₁.orderEmbOfFin rfl t)
  have hm : m ∈ S₂ := hmap _ (Finset.orderEmbOfFin_mem S₁ rfl t)
  have hfilt : S₂.filter (· < m) =
      (Finset.Ioi t).image (fun u ↦ f (S₁.orderEmbOfFin rfl u)) := by
    ext c; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_Ioi]
    refine ⟨fun ⟨hcS2, hclt⟩ ↦ ?_, fun ⟨u, htu, hfu⟩ ↦
      ⟨hfu ▸ hmap _ (Finset.orderEmbOfFin_mem S₁ rfl u),
        hfu ▸ hanti _ (Finset.orderEmbOfFin_mem S₁ rfl t) _
          (Finset.orderEmbOfFin_mem S₁ rfl u) ((S₁.orderEmbOfFin rfl).lt_iff_lt.mpr htu)⟩⟩
    have hinj : Set.InjOn f S₁ := fun x hx y hy hxy ↦ by
      rcases lt_trichotomy x y with hlt | rfl | hgt
      · exact (lt_irrefl _ (hxy ▸ hanti x hx y hy hlt)).elim
      · rfl
      · exact (lt_irrefl _ (hxy ▸ hanti y hy x hx hgt)).elim
    have himg : S₁.image f = S₂ := Finset.eq_of_subset_of_card_le
      (Finset.image_subset_iff.mpr hmap) (by rw [Finset.card_image_of_injOn hinj, hcard])
    obtain ⟨r, hrS1, rfl⟩ := Finset.mem_image.mp (himg ▸ hcS2)
    obtain ⟨u, hu⟩ := (S₁.orderIsoOfFin rfl).surjective ⟨r, hrS1⟩
    have hur : S₁.orderEmbOfFin rfl u = r := congrArg Subtype.val hu
    refine ⟨u, ?_, by rw [hur]⟩
    by_contra hle; rw [not_lt] at hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact lt_irrefl _ (hur ▸ hclt)
    · have := hanti _ (Finset.orderEmbOfFin_mem S₁ rfl u) _
        (Finset.orderEmbOfFin_mem S₁ rfl t) ((S₁.orderEmbOfFin rfl).lt_iff_lt.mpr hlt)
      rw [hur] at this; exact lt_asymm hclt this
  have hinj_fin : Function.Injective (fun u : Fin S₁.card ↦ f (S₁.orderEmbOfFin rfl u)) :=
    fun u₁ u₂ h ↦ by
      dsimp only at h
      rcases lt_trichotomy u₁ u₂ with hlt | rfl | hgt
      · exact (lt_irrefl _ (h ▸ hanti _ (Finset.orderEmbOfFin_mem S₁ rfl u₁) _
          (Finset.orderEmbOfFin_mem S₁ rfl u₂) ((S₁.orderEmbOfFin rfl).lt_iff_lt.mpr hlt))).elim
      · rfl
      · exact (lt_irrefl _ (h ▸ hanti _ (Finset.orderEmbOfFin_mem S₁ rfl u₂) _
          (Finset.orderEmbOfFin_mem S₁ rfl u₁) ((S₁.orderEmbOfFin rfl).lt_iff_lt.mpr hgt))).elim
  have hcnt : (S₂.filter (· < m)).card = t.rev.1 := by
    rw [hfilt, Finset.card_image_of_injective _ hinj_fin, Fin.card_Ioi, Fin.val_rev]; omega
  have hlt : t.rev.1 < S₂.card := by omega
  have hcast : (⟨t.rev.1, hlt⟩ : Fin S₂.card) = t.rev.cast hcard := Fin.ext rfl
  rw [← hcast]
  exact orderEmbOfFin_eq_of_card_filter_lt hm hcnt hlt

/-- Transpose duality between `dualColGrowthRules` (`F^{col*}`) and `dualRowGrowthRules`
(`F^{row*}`): transposing a local dual column square yields the corresponding dual row square
with `lam` and `rho` swapped. -/
theorem transpose_dualColGrowthRules_rule {lam rho μ : YoungDiagram} {k : ℕ}
    (hμ : μ ∈ downDualSetPair lam rho k) :
    (dualColGrowthRules.rule lam rho k ⟨μ, hμ⟩).1.transpose =
      (dualRowGrowthRules.rule rho.transpose lam.transpose k
        ⟨μ.transpose, mem_downDualSetPair_transpose hμ⟩).1 := by
  have hcompat : DualCompatible lam rho := by
    by_contra hnc; simp [downDualSetPair_eq_empty_of_not_dualCompatible hnc] at hμ
  have hcompatT : DualCompatible rho.transpose lam.transpose := dualCompatible_transpose hcompat
  have hrem_map : ∀ {A B : YoungDiagram}, DualCompatible A B →
      ∀ r ∈ dualRemRows A B, B.rowLen r - 1 ∈ dualRemRows B.transpose A.transpose := by
    intro A B _ r hr
    rw [mem_dualRemRows] at hr ⊢
    set c := B.rowLen r - 1
    have hmemA : (r, c) ∈ A := YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
    have hnotA : (r + 1, c) ∉ A := fun hm ↦ by have := YoungDiagram.mem_iff_lt_rowLen.mp hm; omega
    have hcolA : A.colLen c = r + 1 := by
      have hge : r + 1 ≤ A.colLen c := YoungDiagram.mem_iff_lt_colLen.mp hmemA
      have hle : A.colLen c ≤ r + 1 := by
        by_contra hgt; exact hnotA (YoungDiagram.mem_iff_lt_colLen.mpr (by omega))
      omega
    have hcolB_ge : r + 1 ≤ B.colLen c :=
      YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega))
    have hcolB_lt : B.colLen (c + 1) ≤ r := by
      by_contra hgt; have := YoungDiagram.mem_iff_lt_rowLen.mp
        (YoungDiagram.mem_iff_lt_colLen.mpr (by omega : r < B.colLen (c + 1))); omega
    simp only [YoungDiagram.rowLen_transpose]; omega
  have hrem_anti : ∀ {A B : YoungDiagram},
      ∀ r₁ ∈ dualRemRows A B, ∀ r₂ ∈ dualRemRows A B, r₁ < r₂ →
        B.rowLen r₂ - 1 < B.rowLen r₁ - 1 := by
    intro A B r₁ hr₁ r₂ hr₂ hlt
    rw [mem_dualRemRows] at hr₁ hr₂
    have := A.rowLen_anti (r₁ + 1) r₂ (by omega); omega
  have hrem_card : (dualRemRows lam rho).card = (dualRemRows rho.transpose lam.transpose).card := by
    have hle1 : (dualRemRows lam rho).card ≤ (dualRemRows rho.transpose lam.transpose).card := by
      have hinj : Set.InjOn (fun r ↦ rho.rowLen r - 1) (dualRemRows lam rho) :=
        fun x hx y hy hxy ↦ by
        dsimp only at hxy
        rcases lt_trichotomy x y with hlt | rfl | hgt
        · exact (lt_irrefl _ (hxy ▸ hrem_anti x hx y hy hlt)).elim
        · rfl
        · exact (lt_irrefl _ (hxy ▸ hrem_anti y hy x hx hgt)).elim
      rw [← Finset.card_image_of_injOn hinj]
      exact Finset.card_le_card (Finset.image_subset_iff.mpr (hrem_map hcompat))
    have hle2 : (dualRemRows rho.transpose lam.transpose).card ≤ (dualRemRows lam rho).card := by
      have hinj : Set.InjOn (fun c ↦ lam.transpose.rowLen c - 1)
          (dualRemRows rho.transpose lam.transpose) := fun x hx y hy hxy ↦ by
        dsimp only at hxy
        rcases lt_trichotomy x y with hlt | rfl | hgt
        · exact (lt_irrefl _ (hxy ▸ hrem_anti x hx y hy hlt)).elim
        · rfl
        · exact (lt_irrefl _ (hxy ▸ hrem_anti y hy x hx hgt)).elim
      rw [← Finset.card_image_of_injOn hinj]
      have hsub := Finset.image_subset_iff.mpr (hrem_map hcompatT)
      rw [YoungDiagram.transpose_transpose, YoungDiagram.transpose_transpose] at hsub
      exact Finset.card_le_card hsub
    omega
  have hadd_map : ∀ {A B : YoungDiagram}, DualCompatible A B →
      ∀ r ∈ dualAddRows A B, A.rowLen r ∈ dualAddRows B.transpose A.transpose ∧
        B.colLen (A.rowLen r) = r := by
    intro A B _ r hr
    rw [mem_dualAddRows] at hr
    set c := A.rowLen r
    have hcolA : A.colLen c ≤ r := by
      by_contra hgt; have := YoungDiagram.mem_iff_lt_rowLen.mp
        (YoungDiagram.mem_iff_lt_colLen.mpr (by omega : r < A.colLen c)); omega
    have hcolB_le : B.colLen c ≤ r := by
      by_contra hgt; have := YoungDiagram.mem_iff_lt_rowLen.mp
        (YoungDiagram.mem_iff_lt_colLen.mpr (by omega : r < B.colLen c)); omega
    have hcolB_eq : B.colLen c = r := by
      rcases r with _ | r'
      · omega
      · have hge : r' + 1 ≤ B.colLen c :=
          YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr (hr.2 r' rfl))
        omega
    refine ⟨mem_dualAddRows.mpr ⟨by simp only [YoungDiagram.rowLen_transpose]; omega,
      fun c' hc' ↦ ?_⟩, hcolB_eq⟩
    simp only [YoungDiagram.rowLen_transpose]
    have hge : r + 1 ≤ A.colLen c' :=
      YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega))
    omega
  have hadd_anti : ∀ r₁ ∈ dualAddRows lam rho, ∀ r₂ ∈ dualAddRows lam rho, r₁ < r₂ →
      lam.rowLen r₂ < lam.rowLen r₁ := by
    intro r₁ hr₁ r₂ hr₂ hlt
    rw [mem_dualAddRows] at hr₁ hr₂
    rcases r₂ with _ | r'
    · omega
    · have h1 := hr₂.2 r' rfl; have h2 := rho.rowLen_anti r₁ r' (by omega); omega
  have hadd_card : (dualAddRows lam rho).card = (dualAddRows rho.transpose lam.transpose).card := by
    rw [card_dualAddRows hcompat, card_dualAddRows hcompatT, hrem_card]
  have hremAt_rev : ∀ t : Fin (dualRemRows lam rho).card,
      dualRemRowAt rho.transpose lam.transpose (t.rev.cast hrem_card) =
        rho.rowLen (dualRemRowAt lam rho t) - 1 := fun t ↦ by
    rw [dualRemRowAt_def, dualRemRowAt_def]
    exact orderEmbOfFin_rev_of_strictAnti hrem_card (hrem_map hcompat) hrem_anti t
  have haddAt_rev : ∀ s : Fin (dualAddRows lam rho).card,
      dualAddRowAt rho.transpose lam.transpose (s.rev.cast hadd_card) =
        lam.rowLen (dualAddRowAt lam rho s) := fun s ↦ by
    rw [dualAddRowAt_def, dualAddRowAt_def]
    exact orderEmbOfFin_rev_of_strictAnti hadd_card (fun r hr ↦ (hadd_map hcompat r hr).1)
      hadd_anti s
  set d := (dualRemRows lam rho).card
  set dT := (dualRemRows rho.transpose lam.transpose).card
  set R := (downDualSetPairEquiv hcompat k ⟨μ, hμ⟩).1
  set RT := (downDualSetPairEquiv hcompatT k ⟨μ.transpose, mem_downDualSetPair_transpose hμ⟩).1
  have hR_rev : ∀ t : Fin d, t.rev.cast hrem_card ∈ RT ↔ t ∈ R := fun t ↦ by
    rw [mem_downDualSetPairEquiv_iff hcompat k ⟨μ, hμ⟩ t,
      mem_downDualSetPairEquiv_iff hcompatT k _ (t.rev.cast hrem_card), hremAt_rev t]
    have hr := Finset.orderEmbOfFin_mem (dualRemRows lam rho) rfl t
    rw [← dualRemRowAt_def, mem_dualRemRows] at hr
    set r := dualRemRowAt lam rho t
    set c := rho.rowLen r - 1
    have hmemL : (r, c) ∈ lam := YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
    have hnotL : (r + 1, c) ∉ lam := fun hm ↦ by have := YoungDiagram.mem_iff_lt_rowLen.mp hm; omega
    have hcolL : lam.colLen c = r + 1 := by
      have hge : r + 1 ≤ lam.colLen c := YoungDiagram.mem_iff_lt_colLen.mp hmemL
      have hle : lam.colLen c ≤ r + 1 := by
        by_contra hgt; exact hnotL (YoungDiagram.mem_iff_lt_colLen.mpr (by omega))
      omega
    have hcolR : r + 1 ≤ rho.colLen c :=
      YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega))
    rw [rowLen_inf, rowLen_inf, YoungDiagram.rowLen_transpose, YoungDiagram.rowLen_transpose,
      YoungDiagram.rowLen_transpose, min_eq_right hr.1,
      min_eq_right (by omega : lam.colLen c ≤ rho.colLen c), hcolL]
    have h1 : μ.rowLen r < rho.rowLen r ↔ (r, c) ∉ μ := by
      rw [YoungDiagram.mem_iff_lt_rowLen]; omega
    have h2 : μ.colLen c < r + 1 ↔ (r, c) ∉ μ := by
      rw [YoungDiagram.mem_iff_lt_colLen]; omega
    rw [h1, h2]
  have hR_card_eq : RT.card = R.card := by
    have hbij : RT = R.map ⟨fun t : Fin d ↦ t.rev.cast hrem_card, fun x y h ↦ by
        have hv := congrArg Fin.val h; simp only [Fin.val_cast, Fin.val_rev] at hv
        exact Fin.ext (by omega)⟩ := by
      ext u; simp only [Finset.mem_map]
      refine ⟨fun hu ↦ ⟨(u.cast hrem_card.symm).rev, ?_, by
          change ((u.cast hrem_card.symm).rev.rev.cast hrem_card) = u
          ext; simp⟩,
        fun ⟨t, ht, htu⟩ ↦ htu ▸ (hR_rev t).mpr ht⟩
      have h1 : ((u.cast hrem_card.symm).rev.rev.cast hrem_card) = u := by ext; simp
      exact (hR_rev _).mp (h1.symm ▸ hu)
    rw [hbij, Finset.card_map]
  set νC := (dualColGrowthRules.rule lam rho k ⟨μ, hμ⟩).1
  set νR := (dualRowGrowthRules.rule rho.transpose lam.transpose k
    ⟨μ.transpose, mem_downDualSetPair_transpose hμ⟩).1
  have hνCT_mem : νC.transpose ∈ upDualSet rho.transpose lam.transpose k := by
    obtain ⟨h1, h2, hc⟩ := mem_upDualSet.mp (dualColGrowthRules.rule lam rho k ⟨μ, hμ⟩).2
    refine mem_upDualSet.mpr
      ⟨YoungDiagram.isVerticalStrip_iff_interlacedBy_transpose.mpr
          (by simpa only [YoungDiagram.transpose_transpose] using h2),
        YoungDiagram.isVerticalStrip_iff_interlacedBy_transpose.mp h1, ?_⟩
    rw [← transpose_sup_yd, card_transpose_yd, card_transpose_yd]; exact hc
  have heq_sub : upDualSetEquiv hcompatT k ⟨νC.transpose, hνCT_mem⟩ =
      upDualSetEquiv hcompatT k ⟨νR,
        (dualRowGrowthRules.rule rho.transpose lam.transpose k _).2⟩ := by
    apply Subtype.ext; ext x
    obtain ⟨sT, rfl⟩ : ∃ sT : Fin (dualAddRows rho.transpose lam.transpose).card,
        finCongr (card_dualAddRows hcompatT) sT = x :=
      ⟨(finCongr (card_dualAddRows hcompatT)).symm x,
        (finCongr (card_dualAddRows hcompatT)).apply_symm_apply x⟩
    let s : Fin (dualAddRows lam rho).card := (sT.cast hadd_card.symm).rev
    have hsT_eq : sT = s.rev.cast hadd_card := by ext; simp [s]
    rw [mem_upDualSetEquiv_iff hcompatT k, mem_upDualSetEquiv_iff hcompatT k, hsT_eq]
    have hlt_R := lt_rowLen_dualRowGrowthRules_iff hcompatT k
      ⟨μ.transpose, mem_downDualSetPair_transpose hμ⟩ (s.rev.cast hadd_card)
    have hlt_C := lt_rowLen_dualColGrowthRules_iff hcompat k ⟨μ, hμ⟩ s
    have hlt_tr : (rho.transpose ⊔ lam.transpose).rowLen
        (dualAddRowAt rho.transpose lam.transpose (s.rev.cast hadd_card)) <
        νC.transpose.rowLen (dualAddRowAt rho.transpose lam.transpose (s.rev.cast hadd_card)) ↔
        (lam ⊔ rho).rowLen (dualAddRowAt lam rho s) < νC.rowLen (dualAddRowAt lam rho s) := by
      rw [haddAt_rev s]
      have hr := Finset.orderEmbOfFin_mem (dualAddRows lam rho) rfl s
      rw [← dualAddRowAt_def] at hr
      set r := dualAddRowAt lam rho s
      have hcolR := (hadd_map hcompat r hr).2
      have hr' := mem_dualAddRows.mp hr
      have hcolL : lam.colLen (lam.rowLen r) ≤ r := by
        by_contra hgt; have := YoungDiagram.mem_iff_lt_rowLen.mp
          (YoungDiagram.mem_iff_lt_colLen.mpr (by omega : r < lam.colLen (lam.rowLen r))); omega
      rw [rowLen_sup, rowLen_sup, YoungDiagram.rowLen_transpose, YoungDiagram.rowLen_transpose,
        YoungDiagram.rowLen_transpose, max_eq_left hr'.1,
        max_eq_left (by omega : lam.colLen (lam.rowLen r) ≤ rho.colLen (lam.rowLen r)), hcolR,
        ← YoungDiagram.mem_iff_lt_colLen, ← YoungDiagram.mem_iff_lt_rowLen]
    rw [hlt_tr, hlt_C, hlt_R]
    set yC := finCongr (card_dualAddRows hcompat) s
    set yR := finCongr (card_dualAddRows hcompatT) (s.rev.cast hadd_card)
    have hy_sum : yC.1 + yR.1 = d := by
      have : yC.1 = s.1 := rfl
      have : yR.1 = d - s.1 := by
        change (s.rev.cast hadd_card).1 = d - s.1
        have hca := card_dualAddRows hcompat
        simp only [Fin.val_cast, Fin.val_rev]; omega
      omega
    have hcol_def : (dualColInsertBij d k (downDualSetPairEquiv hcompat k ⟨μ, hμ⟩)).1 =
        if R.card = k then R.map Fin.castSuccEmb
        else insert (Fin.last d) (R.map Fin.castSuccEmb) := dualColInsertBij_apply d k _
    have hrow_def : (dualRowInsertBij dT k (downDualSetPairEquiv hcompatT k _)).1 =
        if RT.card = k then RT.map (Fin.succEmb dT)
        else insert 0 (RT.map (Fin.succEmb dT)) := dualRowInsertBij_apply dT k _
    rw [hcol_def, hrow_def, hR_card_eq]
    by_cases hlast : yC = Fin.last d
    · have hyR0 : yR = 0 := Fin.ext (by
        have := congrArg Fin.val hlast; simp only [Fin.val_last, Fin.val_zero] at this ⊢; omega)
      rw [hlast, hyR0]; split_ifs
      · simp only [Finset.mem_map, Fin.coe_castSuccEmb, Fin.coe_succEmb, Fin.succ_ne_zero,
          and_false, exists_false, iff_false, not_exists, not_and]
        intro x _; exact (Fin.castSucc_lt_last x).ne
      · simp
    · have hlt_d : yC.1 < d := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ yC.isLt)
        (fun h ↦ hlast (Fin.ext h))
      let t : Fin d := ⟨yC.1, hlt_d⟩
      have hyC_eq : yC = t.castSucc := Fin.ext rfl
      have hyR_eq : yR = (t.rev.cast hrem_card).succ := Fin.ext (by
        simp only [Fin.val_succ, Fin.val_cast, Fin.val_rev, t]; omega)
      rw [hyC_eq, hyR_eq]
      split_ifs <;> simp [Fin.succ_ne_zero, (Fin.castSucc_lt_last _).ne, hR_rev t]
  exact congrArg Subtype.val ((upDualSetEquiv hcompatT k).injective heq_sub)

/-! ### 1-Dimensional Dual Column Automaton and Traceability -/

private def dualColCarry (μ rho lam : YoungDiagram) (b : ℕ) : ℕ → ℕ
  | 0 => b
  | c + 1 =>
    if lam.colLen c ≤ rho.colLen c then lam.colLen c - μ.colLen c
    else dualColCarry μ rho lam b c

private theorem dualColCarry_eq_dualRowCarry_transpose (μ rho lam : YoungDiagram) (b c : ℕ) :
    dualColCarry μ rho lam b c = dualRowCarry μ.transpose lam.transpose rho.transpose b c := by
  induction c with
  | zero => rw [dualColCarry, dualRowCarry_zero]
  | succ c ih =>
    simp only [dualColCarry, dualRowCarry_succ, YoungDiagram.rowLen_transpose, ih]

private theorem colLen_dualColGrowthRules_carry {lam rho μ : YoungDiagram} {b : ℕ}
    (hb : b ≤ 1) (hμ : μ ∈ downDualSetPair lam rho ((lam ⊓ rho).card - μ.card + b)) :
    let ν := (dualColGrowthRules.rule lam rho ((lam ⊓ rho).card - μ.card + b) ⟨μ, hμ⟩).1
    ∀ c : ℕ,
      ν.colLen c =
        if lam.colLen c ≤ rho.colLen c then rho.colLen c + dualColCarry μ rho lam b c
        else lam.colLen c := by
  intro ν c
  have htr := transpose_dualColGrowthRules_rule hμ
  have hμT := mem_downDualSetPair_transpose hμ
  have hk_eq : (lam ⊓ rho).card - μ.card + b =
      (rho.transpose ⊓ lam.transpose).card - μ.transpose.card + b := by
    rw [← transpose_inf_yd, card_transpose_yd, card_transpose_yd]
  have hμT' : μ.transpose ∈ downDualSetPair rho.transpose lam.transpose
      ((rho.transpose ⊓ lam.transpose).card - μ.transpose.card + b) := hk_eq ▸ hμT
  have hrl := rowLen_dualRowGrowthRules_carry hb hμT' c
  have hcongr : (dualRowGrowthRules.rule rho.transpose lam.transpose
      ((lam ⊓ rho).card - μ.card + b) ⟨μ.transpose, hμT⟩).1 =
      (dualRowGrowthRules.rule rho.transpose lam.transpose
        ((rho.transpose ⊓ lam.transpose).card - μ.transpose.card + b) ⟨μ.transpose, hμT'⟩).1 := by
    have : ∀ {k₁ k₂ : ℕ} (hk : k₁ = k₂)
        (h1 : μ.transpose ∈ downDualSetPair rho.transpose lam.transpose k₁)
        (h2 : μ.transpose ∈ downDualSetPair rho.transpose lam.transpose k₂),
        (dualRowGrowthRules.rule rho.transpose lam.transpose k₁ ⟨μ.transpose, h1⟩).1 =
        (dualRowGrowthRules.rule rho.transpose lam.transpose k₂ ⟨μ.transpose, h2⟩).1 := by
      rintro _ _ rfl _ _; rfl
    exact this hk_eq hμT hμT'
  have hcol : ν.colLen c = ν.transpose.rowLen c := (YoungDiagram.rowLen_transpose ν c).symm
  rw [hcol, htr, hcongr, hrl, ← dualColCarry_eq_dualRowCarry_transpose]
  simp only [YoungDiagram.rowLen_transpose]

private def dualColOpS {n : ℕ} (t : Fin (n + 1) → ℕ) (c : Fin n → ℕ) : Fin (n + 1) → ℕ :=
  Fin.induction 0 (fun i prev ↦ if t i.succ ≤ prev then prev + c i else t i.succ)

private def dualColOpB {n : ℕ} (t : Fin (n + 1) → ℕ) (c : Fin n → ℕ) (i : Fin n) : ℕ :=
  if t i.succ ≤ dualColOpS t c i.castSucc then t i.succ - t i.castSucc else c i

@[simp] private theorem dualColOpS_succ {n : ℕ} (t : Fin (n + 1) → ℕ) (c : Fin n → ℕ) (i : Fin n) :
    dualColOpS t c i.succ =
      if t i.succ ≤ dualColOpS t c i.castSucc then dualColOpS t c i.castSucc + c i
      else t i.succ := by
  simp only [dualColOpS, Fin.induction_succ]; rfl

private theorem dualColOpS_ge {n : ℕ} {t : Fin (n + 1) → ℕ} (ht0 : t 0 = 0) (c : Fin n → ℕ) :
    ∀ i, t i ≤ dualColOpS t c i := fun i ↦ by
  induction i using Fin.induction with
  | zero => simp [dualColOpS, ht0]
  | succ i _ => rw [dualColOpS_succ]; split_ifs <;> omega

private theorem dualColOpS_step {n : ℕ} {t : Fin (n + 1) → ℕ} (ht0 : t 0 = 0)
    (ht : ∀ i : Fin n, t i.castSucc ≤ t i.succ ∧ t i.succ ≤ t i.castSucc + 1)
    {c : Fin n → ℕ} (hc : ∀ i, c i ≤ 1) (i : Fin n) :
    dualColOpS t c i.castSucc ≤ dualColOpS t c i.succ ∧
      dualColOpS t c i.succ ≤ dualColOpS t c i.castSucc + 1 := by
  rw [dualColOpS_succ]; have := dualColOpS_ge ht0 c i.castSucc; have := ht i; have := hc i
  split_ifs <;> omega

private theorem dualColOpB_le_one {n : ℕ} {t : Fin (n + 1) → ℕ}
    (ht : ∀ i : Fin n, t i.castSucc ≤ t i.succ ∧ t i.succ ≤ t i.castSucc + 1)
    {c : Fin n → ℕ} (hc : ∀ i, c i ≤ 1) (i : Fin n) : dualColOpB t c i ≤ 1 := by
  rw [dualColOpB]; have := ht i; have := hc i; split_ifs <;> omega

private theorem dualColOp_zero_input {n : ℕ} {t : Fin (n + 1) → ℕ} (ht0 : t 0 = 0)
    (ht : ∀ i : Fin n, t i.castSucc ≤ t i.succ ∧ t i.succ ≤ t i.castSucc + 1) :
    (∀ i, dualColOpS t (fun _ ↦ 0) i = t i) ∧ (∀ i, dualColOpB t (fun _ ↦ 0) i = 0) := by
  have hS : ∀ i, dualColOpS t (fun _ ↦ 0) i = t i := fun i ↦ by
    induction i using Fin.induction with
    | zero => exact ht0.symm
    | succ i ih =>
      rw [dualColOpS_succ, ih, add_zero]; have := ht i; split_ifs <;> omega
  exact ⟨hS, fun i ↦ by rw [dualColOpB, hS]; have := ht i; split_ifs <;> omega⟩

private theorem dualColOp_split_single {n : ℕ} {t : Fin (n + 1) → ℕ} (ht0 : t 0 = 0)
    (ht : ∀ i : Fin n, t i.castSucc ≤ t i.succ ∧ t i.succ ≤ t i.castSucc + 1)
    (a : Fin n) (c' : Fin n → ℕ) (hc'1 : ∀ i, c' i ≤ 1)
    (hc' : ∀ i : Fin n, i ≤ a → c' i = 0) :
    let e : Fin n → ℕ := fun i ↦ if i = a then 1 else 0
    let s1 := dualColOpS t e
    let b1 := dualColOpB t e
    let s2 := dualColOpS s1 c'
    let b2 := dualColOpB s1 c'
    (∀ i, s2 i = dualColOpS t (fun j ↦ e j + c' j) i) ∧
    (∀ i, b1 i + b2 i = dualColOpB t (fun j ↦ e j + c' j) i) ∧
    (∀ i, b2 i ≤ 1) ∧
    ((∀ i, b1 i = 0) ∨ ∃ a' : Fin n, a ≤ a' ∧
      (∀ i, b1 i = if i = a' then 1 else 0) ∧ (∀ i, i ≤ a' → b2 i = 0)) := by
  intro e s1 b1 s2 b2
  have he1 : ∀ i, e i ≤ 1 := fun i ↦ by dsimp only [e]; split_ifs <;> omega
  have hs1_0 : s1 0 = 0 := rfl
  have hs1_step : ∀ i : Fin n, s1 i.castSucc ≤ s1 i.succ ∧ s1 i.succ ≤ s1 i.castSucc + 1 :=
    dualColOpS_step ht0 ht he1
  set sD := dualColOpS t (fun j ↦ e j + c' j)
  set bD := dualColOpB t (fun j ↦ e j + c' j)
  have hs1_le : ∀ i : Fin (n + 1), i.1 ≤ a.1 → s1 i = t i := fun i hi ↦ by
    induction i using Fin.induction with
    | zero => exact ht0.symm
    | succ i ih =>
      have hne : i ≠ a := fun h ↦ by subst i; simp only [Fin.val_succ] at hi; omega
      rw [show s1 i.succ = if t i.succ ≤ s1 i.castSucc then s1 i.castSucc + e i else t i.succ
            from dualColOpS_succ t e i, ih (by simp only [Fin.val_succ] at hi; simp; omega),
        show e i = 0 from ite_eq_right_iff.mpr fun h ↦ (hne h).elim, add_zero]
      have := ht i; split_ifs <;> omega
  have hs2_le : ∀ i : Fin (n + 1), i.1 ≤ a.1 → s2 i = t i := fun i hi ↦ by
    induction i using Fin.induction with
    | zero => exact ht0.symm
    | succ i ih =>
      have hia : i ≤ a := Fin.le_def.mpr (by simp only [Fin.val_succ] at hi; omega)
      rw [show s2 i.succ = if s1 i.succ ≤ s2 i.castSucc then s2 i.castSucc + c' i else s1 i.succ
            from dualColOpS_succ s1 c' i, ih (by simp only [Fin.val_succ] at hi; simp; omega),
        hs1_le i.succ (by simp only [Fin.val_succ] at hi ⊢; omega), hc' i hia, add_zero]
      have := ht i; split_ifs <;> omega
  have hsD_le : ∀ i : Fin (n + 1), i.1 ≤ a.1 → sD i = t i := fun i hi ↦ by
    induction i using Fin.induction with
    | zero => exact ht0.symm
    | succ i ih =>
      have hia : i < a := Fin.lt_def.mpr (by simp only [Fin.val_succ] at hi; omega)
      rw [show sD i.succ = if t i.succ ≤ sD i.castSucc then sD i.castSucc + (e i + c' i)
            else t i.succ from dualColOpS_succ t _ i,
        ih (by simp only [Fin.val_succ] at hi; simp; omega),
        show e i = 0 from ite_eq_right_iff.mpr fun h ↦ (hia.ne h).elim, hc' i (le_of_lt hia),
        add_zero, add_zero]
      have := ht i; split_ifs <;> omega
  have hb_lt_a : ∀ i : Fin n, i < a → b1 i = 0 ∧ b2 i = 0 ∧ bD i = 0 := fun i hi ↦ by
    have hei : e i = 0 := ite_eq_right_iff.mpr fun h ↦ (hi.ne h).elim
    have hci : c' i = 0 := hc' i (le_of_lt hi)
    have hti := ht i
    refine ⟨?_, ?_, ?_⟩
    · change (if t i.succ ≤ s1 i.castSucc then t i.succ - t i.castSucc else e i) = 0
      rw [hs1_le i.castSucc (le_of_lt hi), hei]; split_ifs <;> omega
    · change (if s1 i.succ ≤ s2 i.castSucc then s1 i.succ - s1 i.castSucc else c' i) = 0
      rw [hs2_le i.castSucc (le_of_lt hi), hs1_le i.castSucc (le_of_lt hi),
        hs1_le i.succ (by simp; omega), hci]; split_ifs <;> omega
    · change (if t i.succ ≤ sD i.castSucc then t i.succ - t i.castSucc else e i + c' i) = 0
      rw [hsD_le i.castSucc (le_of_lt hi), hei, hci, add_zero]; split_ifs <;> omega
  by_cases hex : ∃ i : Fin n, a ≤ i ∧ t i.castSucc < t i.succ
  · classical
    let P := Finset.univ.filter fun i : Fin n ↦ a ≤ i ∧ t i.castSucc < t i.succ
    have hPne : P.Nonempty := let ⟨i, hi⟩ := hex; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    let a' := P.min' hPne
    have ha'_mem := Finset.mem_filter.mp (Finset.min'_mem P hPne)
    have ha_le : a ≤ a' := ha'_mem.2.1; have ht_lt : t a'.castSucc < t a'.succ := ha'_mem.2.2
    have ht_flat : ∀ i : Fin n, a ≤ i → i < a' → t i.succ = t i.castSucc := fun i h1 h2 ↦ by
      have := (ht i).1; by_contra hne
      exact not_lt.mpr (Finset.min'_le P i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1,
        by omega⟩)) h2
    have hs1_mid : ∀ i : Fin (n + 1), a.1 < i.1 → i.1 ≤ a'.1 → s1 i = t i + 1 := fun i h1 h2 ↦ by
      induction i using Fin.induction with
      | zero => simp at h1
      | succ i ih =>
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h1) with heq | hgt
        · have hia : i = a := Fin.ext heq.symm; subst i
          have hlt' : a < a' := Fin.lt_def.mpr (by simp only [Fin.val_succ] at h2; omega)
          rw [show s1 a.succ = if t a.succ ≤ s1 a.castSucc then s1 a.castSucc + e a else t a.succ
                from dualColOpS_succ t e a, hs1_le a.castSucc le_rfl, ht_flat a le_rfl hlt',
            show e a = 1 from ite_eq_left_iff.mpr fun h ↦ (h rfl).elim,
            ite_eq_left_iff.mpr fun hn ↦ (hn le_rfl).elim]
        · have hia' : i < a' := Fin.lt_def.mpr (by simp only [Fin.val_succ] at h2; omega)
          rw [show s1 i.succ = if t i.succ ≤ s1 i.castSucc then s1 i.castSucc + e i else t i.succ
                from dualColOpS_succ t e i, ih hgt (by simp; omega),
            ht_flat i (le_of_lt hgt) hia',
            show e i = 0 from ite_eq_right_iff.mpr fun h ↦ ((show a < i from hgt).ne' h).elim,
            add_zero, ite_eq_left_iff.mpr (by omega)]
    have hs1_hi : ∀ i : Fin (n + 1), a'.1 < i.1 → s1 i = t i := fun i h1 ↦ by
      induction i using Fin.induction with
      | zero => simp at h1
      | succ i ih =>
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h1) with heq | hgt
        · have hia' : i = a' := Fin.ext heq.symm; subst i
          rw [show s1 a'.succ = if t a'.succ ≤ s1 a'.castSucc then s1 a'.castSucc + e a'
                else t a'.succ from dualColOpS_succ t e a']
          rcases eq_or_lt_of_le ha_le with haa | hlt
          · rw [hs1_le a'.castSucc (by rw [haa]; exact le_rfl), ite_eq_right_iff.mpr (by omega)]
          · rw [hs1_mid a'.castSucc hlt le_rfl,
              show e a' = 0 from ite_eq_right_iff.mpr fun h ↦ (hlt.ne' h).elim, add_zero]
            have := ht a'; split_ifs <;> omega
        · have hne : i ≠ a := fun h ↦ by subst i; exact not_lt.mpr ha_le hgt
          rw [show s1 i.succ = if t i.succ ≤ s1 i.castSucc then s1 i.castSucc + e i else t i.succ
                from dualColOpS_succ t e i, ih hgt,
            show e i = 0 from ite_eq_right_iff.mpr fun h ↦ (hne h).elim, add_zero]
          have := ht i; split_ifs <;> omega
    have hs2_eq_sD_mid : ∀ i : Fin (n + 1), i.1 ≤ a'.1 → s2 i = sD i := fun i hi ↦ by
      induction i using Fin.induction with
      | zero => rfl
      | succ i ih =>
        by_cases h1 : i.1 < a.1
        · rw [hs2_le i.succ (by simp; omega), hsD_le i.succ (by simp; omega)]
        · by_cases h2 : i = a
          · subst i
            have hlt' : a < a' := Fin.lt_def.mpr (by simp only [Fin.val_succ] at hi; omega)
            rw [show s2 a.succ = if s1 a.succ ≤ s2 a.castSucc then s2 a.castSucc + c' a
                  else s1 a.succ from dualColOpS_succ s1 c' a,
              show sD a.succ = if t a.succ ≤ sD a.castSucc then sD a.castSucc + (e a + c' a)
                  else t a.succ from dualColOpS_succ t _ a,
              hs2_le a.castSucc le_rfl, hsD_le a.castSucc le_rfl,
              hs1_mid a.succ (by simp) (by simp only [Fin.val_succ] at hi ⊢; omega),
              ht_flat a le_rfl hlt', show e a = 1 from ite_eq_left_iff.mpr fun h ↦ (h rfl).elim,
              hc' a le_rfl, add_zero]
            split_ifs <;> omega
          · have hgt : a < i := Fin.lt_def.mpr (by
              have : i.1 ≠ a.1 := fun h ↦ h2 (Fin.ext h); omega)
            have hia' : i < a' := Fin.lt_def.mpr (by simp only [Fin.val_succ] at hi; omega)
            rw [show s2 i.succ = if s1 i.succ ≤ s2 i.castSucc then s2 i.castSucc + c' i
                  else s1 i.succ from dualColOpS_succ s1 c' i,
              show sD i.succ = if t i.succ ≤ sD i.castSucc then sD i.castSucc + (e i + c' i)
                  else t i.succ from dualColOpS_succ t _ i,
              ih (by simp only [Fin.val_succ] at hi; simp; omega),
              hs1_mid i.succ (by simp; omega) (by simp only [Fin.val_succ] at hi ⊢; omega),
              ht_flat i (le_of_lt hgt) hia',
              show e i = 0 from ite_eq_right_iff.mpr fun h ↦ (hgt.ne' h).elim, zero_add]
            have hge := dualColOpS_ge hs1_0 c' i.castSucc
            change s1 i.castSucc ≤ s2 i.castSucc at hge
            rw [ih (by simp only [Fin.val_succ] at hi; simp; omega),
              hs1_mid i.castSucc hgt (le_of_lt hia')] at hge
            split_ifs <;> omega
    have hs2_eq_sD_hi : ∀ i : Fin (n + 1), a'.1 < i.1 → s2 i = sD i := fun i hi ↦ by
      induction i using Fin.induction with
      | zero => simp at hi
      | succ i ih =>
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with heq | hgt
        · have hia' : i = a' := Fin.ext heq.symm; subst i
          rw [show s2 a'.succ = if s1 a'.succ ≤ s2 a'.castSucc then s2 a'.castSucc + c' a'
                else s1 a'.succ from dualColOpS_succ s1 c' a',
            show sD a'.succ = if t a'.succ ≤ sD a'.castSucc then sD a'.castSucc + (e a' + c' a')
                else t a'.succ from dualColOpS_succ t _ a',
            hs2_eq_sD_mid a'.castSucc le_rfl, hs1_hi a'.succ (by simp)]
          rcases eq_or_lt_of_le ha_le with haa | hlt
          · rw [hsD_le a'.castSucc (by rw [haa]; exact le_rfl), hc' a' (by rw [haa])]
            split_ifs <;> omega
          · rw [show e a' = 0 from ite_eq_right_iff.mpr fun h ↦ (hlt.ne' h).elim, zero_add]
        · have hne : i ≠ a := fun h ↦ by subst i; exact not_lt.mpr ha_le hgt
          rw [show s2 i.succ = if s1 i.succ ≤ s2 i.castSucc then s2 i.castSucc + c' i
                else s1 i.succ from dualColOpS_succ s1 c' i,
            show sD i.succ = if t i.succ ≤ sD i.castSucc then sD i.castSucc + (e i + c' i)
                else t i.succ from dualColOpS_succ t _ i,
            ih hgt, hs1_hi i.succ (by simp; omega),
            show e i = 0 from ite_eq_right_iff.mpr fun h ↦ (hne h).elim, zero_add]
    have hs2_eq_sD : ∀ i, s2 i = sD i := fun i ↦ by
      by_cases hi : i.1 ≤ a'.1
      · exact hs2_eq_sD_mid i hi
      · exact hs2_eq_sD_hi i (by omega)
    have hb1_eq : ∀ i : Fin n, b1 i = if i = a' then 1 else 0 := fun i ↦ by
      by_cases h1 : i < a
      · rw [(hb_lt_a i h1).1,
          ite_eq_right_iff.mpr fun (h : i = a') ↦ (not_le.mpr (h ▸ h1) ha_le).elim]
      · by_cases h2 : i < a'
        · have hge : a ≤ i := not_lt.mp h1
          change (if t i.succ ≤ s1 i.castSucc then t i.succ - t i.castSucc else e i) = _
          rw [ht_flat i hge h2, ite_eq_right_iff.mpr fun h ↦ (h2.ne h).elim]
          have hle := dualColOpS_ge ht0 e i.castSucc
          change t i.castSucc ≤ s1 i.castSucc at hle
          rw [ite_eq_left_iff.mpr fun hn ↦ (hn hle).elim, Nat.sub_self]
        · by_cases heq : i = a'
          · subst i
            change (if t a'.succ ≤ s1 a'.castSucc then t a'.succ - t a'.castSucc else e a') = _
            rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
            rcases eq_or_lt_of_le ha_le with haa | hlt
            · rw [hs1_le a'.castSucc (by rw [haa]; exact le_rfl), ite_eq_right_iff.mpr (by omega),
                show e a' = 1 from ite_eq_left_iff.mpr fun h ↦ (h haa.symm).elim]
            · rw [hs1_mid a'.castSucc hlt le_rfl]
              have := ht a'; split_ifs <;> omega
          · have hgt : a'.1 < i.1 := by have : i.1 ≠ a'.1 := fun h ↦ heq (Fin.ext h); omega
            have hne : i ≠ a := fun h ↦ by subst i; exact not_lt.mpr ha_le (Fin.lt_def.mpr hgt)
            change (if t i.succ ≤ s1 i.castSucc then t i.succ - t i.castSucc else e i) = _
            rw [hs1_hi i.castSucc hgt, show e i = 0 from ite_eq_right_iff.mpr fun h ↦ (hne h).elim,
              ite_eq_right_iff.mpr fun h ↦ (heq h).elim]
            have := ht i; split_ifs <;> omega
    have hb2_le : ∀ i : Fin n, i ≤ a' → b2 i = 0 := fun i hi ↦ by
      by_cases h1 : i < a
      · exact (hb_lt_a i h1).2.1
      · have hge : a ≤ i := not_lt.mp h1
        change (if s1 i.succ ≤ s2 i.castSucc then s1 i.succ - s1 i.castSucc else c' i) = 0
        rcases eq_or_lt_of_le hi with rfl | hlt
        · rcases eq_or_lt_of_le ha_le with haa | hlt'
          · rw [hs2_le a'.castSucc (by rw [haa]; exact le_rfl), hs1_hi a'.succ (by simp),
              hc' a' (by rw [haa]), ite_eq_right_iff.mpr (by omega)]
          · rw [hs1_hi a'.succ (by simp), hs1_mid a'.castSucc hlt' le_rfl]
            have hge2 := dualColOpS_ge hs1_0 c' a'.castSucc
            change s1 a'.castSucc ≤ s2 a'.castSucc at hge2
            rw [hs1_mid a'.castSucc hlt' le_rfl] at hge2
            have := ht a'; split_ifs <;> omega
        · rcases eq_or_lt_of_le hge with haa | hgt
          · rw [← haa, hs2_le a.castSucc le_rfl,
              hs1_mid a.succ (by simp) (by
                simp only [Fin.val_succ, Order.add_one_le_iff, Fin.val_fin_lt]
                have := hlt; rw [← haa] at this; exact this),
              ht_flat a le_rfl (by rwa [haa]), hc' a le_rfl, ite_eq_right_iff.mpr (by omega)]
          · rw [hs1_mid i.succ (by simp; omega) (by simp; omega),
              hs1_mid i.castSucc hgt (le_of_lt hlt), ht_flat i hge hlt]
            have hge2 := dualColOpS_ge hs1_0 c' i.castSucc
            change s1 i.castSucc ≤ s2 i.castSucc at hge2
            rw [hs1_mid i.castSucc hgt (le_of_lt hlt)] at hge2
            rw [ite_eq_left_iff.mpr (by omega), Nat.sub_self]
    refine ⟨hs2_eq_sD, fun i ↦ ?_, dualColOpB_le_one hs1_step hc'1,
      Or.inr ⟨a', ha_le, hb1_eq, hb2_le⟩⟩
    by_cases h1 : i < a
    · rw [(hb_lt_a i h1).1, (hb_lt_a i h1).2.1, (hb_lt_a i h1).2.2]
    · by_cases h2 : i < a'
      · have hge : a ≤ i := not_lt.mp h1
        rw [hb1_eq i, ite_eq_right_iff.mpr fun h ↦ (h2.ne h).elim, hb2_le i (le_of_lt h2), add_zero]
        change 0 = if t i.succ ≤ sD i.castSucc then t i.succ - t i.castSucc else e i + c' i
        rw [ht_flat i hge h2]
        have hle := dualColOpS_ge ht0 (fun j ↦ e j + c' j) i.castSucc
        change t i.castSucc ≤ sD i.castSucc at hle
        rw [ite_eq_left_iff.mpr fun hn ↦ (hn hle).elim, Nat.sub_self]
      · by_cases heq : i = a'
        · subst i
          rw [hb1_eq a', ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, hb2_le a' le_rfl, add_zero]
          change 1 = if t a'.succ ≤ sD a'.castSucc then t a'.succ - t a'.castSucc else e a' + c' a'
          rcases eq_or_lt_of_le ha_le with haa | hlt
          · rw [hsD_le a'.castSucc (by rw [haa]; exact le_rfl), ite_eq_right_iff.mpr (by omega),
              show e a' = 1 from ite_eq_left_iff.mpr fun h ↦ (h haa.symm).elim,
              hc' a' (by rw [haa])]
          · have hge2 := dualColOpS_ge hs1_0 c' a'.castSucc
            change s1 a'.castSucc ≤ s2 a'.castSucc at hge2
            rw [hs2_eq_sD a'.castSucc, hs1_mid a'.castSucc hlt le_rfl] at hge2
            have := ht a'; rw [ite_eq_left_iff.mpr (by omega)]; omega
        · have hgt : a'.1 < i.1 := by have : i.1 ≠ a'.1 := fun h ↦ heq (Fin.ext h); omega
          have hne : i ≠ a := fun h ↦ by subst i; exact not_lt.mpr ha_le (Fin.lt_def.mpr hgt)
          rw [hb1_eq i, ite_eq_right_iff.mpr fun h ↦ (heq h).elim, zero_add]
          change (if s1 i.succ ≤ s2 i.castSucc then s1 i.succ - s1 i.castSucc else c' i) =
            if t i.succ ≤ sD i.castSucc then t i.succ - t i.castSucc else e i + c' i
          rw [hs2_eq_sD i.castSucc, hs1_hi i.castSucc hgt, hs1_hi i.succ (by simp; omega),
            show e i = 0 from ite_eq_right_iff.mpr fun h ↦ (hne h).elim, zero_add]
  · have ht_flat : ∀ i : Fin n, a ≤ i → t i.succ = t i.castSucc := fun i h1 ↦ by
      have := (ht i).1; by_contra hne; exact hex ⟨i, h1, by omega⟩
    have hs1_gt : ∀ i : Fin (n + 1), a.1 < i.1 → s1 i = t i + 1 := fun i h1 ↦ by
      induction i using Fin.induction with
      | zero => simp at h1
      | succ i ih =>
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h1) with heq | hgt
        · have hia : i = a := Fin.ext heq.symm; subst i
          rw [show s1 a.succ = if t a.succ ≤ s1 a.castSucc then s1 a.castSucc + e a else t a.succ
                from dualColOpS_succ t e a, hs1_le a.castSucc le_rfl, ht_flat a le_rfl,
            show e a = 1 from ite_eq_left_iff.mpr fun h ↦ (h rfl).elim,
            ite_eq_left_iff.mpr fun hn ↦ (hn le_rfl).elim]
        · rw [show s1 i.succ = if t i.succ ≤ s1 i.castSucc then s1 i.castSucc + e i else t i.succ
                from dualColOpS_succ t e i, ih hgt, ht_flat i (le_of_lt hgt),
            show e i = 0 from ite_eq_right_iff.mpr fun h ↦ ((show a < i from hgt).ne' h).elim,
            add_zero, ite_eq_left_iff.mpr (by omega)]
    have hs2_eq_sD : ∀ i, s2 i = sD i := fun i ↦ by
      induction i using Fin.induction with
      | zero => rfl
      | succ i ih =>
        by_cases h1 : i.1 < a.1
        · rw [hs2_le i.succ (by simp; omega), hsD_le i.succ (by simp; omega)]
        · by_cases h2 : i = a
          · subst i
            rw [show s2 a.succ = if s1 a.succ ≤ s2 a.castSucc then s2 a.castSucc + c' a
                  else s1 a.succ from dualColOpS_succ s1 c' a,
              show sD a.succ = if t a.succ ≤ sD a.castSucc then sD a.castSucc + (e a + c' a)
                  else t a.succ from dualColOpS_succ t _ a,
              hs2_le a.castSucc le_rfl, hsD_le a.castSucc le_rfl, hs1_gt a.succ (by simp),
              ht_flat a le_rfl, show e a = 1 from ite_eq_left_iff.mpr fun h ↦ (h rfl).elim,
              hc' a le_rfl, add_zero]
            split_ifs <;> omega
          · have hgt : a < i := Fin.lt_def.mpr (by
              have : i.1 ≠ a.1 := fun h ↦ h2 (Fin.ext h); omega)
            rw [show s2 i.succ = if s1 i.succ ≤ s2 i.castSucc then s2 i.castSucc + c' i
                  else s1 i.succ from dualColOpS_succ s1 c' i,
              show sD i.succ = if t i.succ ≤ sD i.castSucc then sD i.castSucc + (e i + c' i)
                  else t i.succ from dualColOpS_succ t _ i,
              ih, hs1_gt i.succ (by simp; omega), ht_flat i (le_of_lt hgt),
              show e i = 0 from ite_eq_right_iff.mpr fun h ↦ (hgt.ne' h).elim, zero_add]
            have hge := dualColOpS_ge hs1_0 c' i.castSucc
            change s1 i.castSucc ≤ s2 i.castSucc at hge
            rw [ih, hs1_gt i.castSucc hgt] at hge
            split_ifs <;> omega
    have hb1_zero : ∀ i : Fin n, b1 i = 0 := fun i ↦ by
      by_cases h1 : i < a
      · exact (hb_lt_a i h1).1
      · change (if t i.succ ≤ s1 i.castSucc then t i.succ - t i.castSucc else e i) = 0
        rw [ht_flat i (not_lt.mp h1)]
        have hle := dualColOpS_ge ht0 e i.castSucc; change t i.castSucc ≤ s1 i.castSucc at hle
        rw [ite_eq_left_iff.mpr fun hn ↦ (hn hle).elim, Nat.sub_self]
    refine ⟨hs2_eq_sD, fun i ↦ ?_, dualColOpB_le_one hs1_step hc'1, Or.inl hb1_zero⟩
    rw [hb1_zero i, zero_add]
    by_cases h1 : i < a
    · rw [(hb_lt_a i h1).2.1, (hb_lt_a i h1).2.2]
    · have hge : a ≤ i := not_lt.mp h1
      change (if s1 i.succ ≤ s2 i.castSucc then s1 i.succ - s1 i.castSucc else c' i) =
        if t i.succ ≤ sD i.castSucc then t i.succ - t i.castSucc else e i + c' i
      rw [ht_flat i hge]
      have hleD := dualColOpS_ge ht0 (fun j ↦ e j + c' j) i.castSucc
      change t i.castSucc ≤ sD i.castSucc at hleD
      rw [ite_eq_left_iff.mpr fun hn ↦ (hn hleD).elim, Nat.sub_self]
      rcases eq_or_lt_of_le hge with haa | hgt
      · rw [← haa, hs2_le a.castSucc le_rfl, hs1_gt a.succ (by simp), ht_flat a le_rfl,
        hc' a le_rfl,
          ite_eq_right_iff.mpr (by omega)]
      · rw [hs1_gt i.succ (by simp; omega), hs1_gt i.castSucc hgt, ht_flat i hge]
        have hle2 := dualColOpS_ge hs1_0 c' i.castSucc; change s1 i.castSucc ≤ s2 i.castSucc at hle2
        rw [hs1_gt i.castSucc hgt] at hle2
        rw [ite_eq_left_iff.mpr (by omega), Nat.sub_self]

private def dualColInput {n : ℕ} (T : Fin (n + 1) → YoungDiagram) (c : Fin n → ℕ) :
    ℕ → (Fin n → ℕ)
  | 0 => c
  | k + 1 => dualColOpB (fun i ↦ (T i).colLen k) (dualColInput T c k)

private theorem colLen_dualInsertSetGrid_dualColGrowthRules {n : ℕ} {μ : YoungDiagram}
    (T : TauCeti.BoundedSSYT n μ) (S : Finset (Fin n)) (c : ℕ) :
    (∀ i : Fin (n + 1),
      (dualInsertSetGrid dualColGrowthRules T S i (Fin.last 1)).colLen c =
        dualColOpS (fun k ↦ ((ssytToChain T).1 k).colLen c)
          (dualColInput (ssytToChain T).1 (fun j ↦ if j ∈ S then 1 else 0) c) i) ∧
    (∀ i : Fin n,
      dualColCarry ((ssytToChain T).1 i.castSucc)
        (dualInsertSetGrid dualColGrowthRules T S i.castSucc (Fin.last 1))
        ((ssytToChain T).1 i.succ) (if i ∈ S then 1 else 0) c =
        dualColInput (ssytToChain T).1 (fun j ↦ if j ∈ S then 1 else 0) c i) := by
  have hsp := dualInsertSetGrid_spec dualColGrowthRules T S
  have hG := (isDualGrowthDiagram_def _ _ _).mp hsp.1
  induction c with
  | zero =>
    refine ⟨fun i ↦ ?_, fun _ ↦ rfl⟩
    induction i using Fin.induction with
    | zero => rw [hsp.2.2 (Fin.last 1)]; simp [dualColOpS]
    | succ i ih =>
      have hsq := hG.2 i 0
      rw [isLocalDualGrowthSquare_def, show (0 : Fin 1).castSucc = 0 from rfl,
        show (0 : Fin 1).succ = Fin.last 1 from rfl, hsp.2.1 i.castSucc, hsp.2.1 i.succ] at hsq
      obtain ⟨hb, hmem, hν⟩ := hsq
      have hcl := colLen_dualColGrowthRules_carry hb hmem 0
      rw [← hν] at hcl; rw [hcl, dualColOpS_succ, ← ih]; rfl
  | succ c ihc =>
    have hcarry : ∀ i : Fin n,
        dualColCarry ((ssytToChain T).1 i.castSucc)
          (dualInsertSetGrid dualColGrowthRules T S i.castSucc (Fin.last 1))
          ((ssytToChain T).1 i.succ) (if i ∈ S then 1 else 0) (c + 1) =
          dualColInput (ssytToChain T).1 (fun j ↦ if j ∈ S then 1 else 0) (c + 1) i := fun i ↦ by
      rw [dualColCarry, dualColInput, dualColOpB, ihc.1 i.castSucc, ihc.2 i]
    refine ⟨fun i ↦ ?_, hcarry⟩
    induction i using Fin.induction with
    | zero => rw [hsp.2.2 (Fin.last 1)]; simp [dualColOpS]
    | succ i ih =>
      have hsq := hG.2 i 0
      rw [isLocalDualGrowthSquare_def, show (0 : Fin 1).castSucc = 0 from rfl,
        show (0 : Fin 1).succ = Fin.last 1 from rfl, hsp.2.1 i.castSucc, hsp.2.1 i.succ] at hsq
      obtain ⟨hb, hmem, hν⟩ := hsq
      have hcl := colLen_dualColGrowthRules_carry hb hmem (c + 1)
      rw [← hν] at hcl; rw [hcl, dualColOpS_succ, ← ih, hcarry i]

/-- Column lengths along a horizontal-strip chain step by at most `1`. -/
theorem ssytToChain_colLen_step {n : ℕ} {μ : YoungDiagram} (T : TauCeti.BoundedSSYT n μ)
    (c : ℕ) (i : Fin n) :
    ((ssytToChain T).1 i.castSucc).colLen c ≤ ((ssytToChain T).1 i.succ).colLen c ∧
      ((ssytToChain T).1 i.succ).colLen c ≤ ((ssytToChain T).1 i.castSucc).colLen c + 1 := by
  have hv : (((ssytToChain T).1 i.succ).transpose).IsVerticalStrip
      (((ssytToChain T).1 i.castSucc).transpose) :=
    YoungDiagram.isVerticalStrip_iff_interlacedBy_transpose.mpr
      (by simpa only [YoungDiagram.transpose_transpose] using (ssytToChain T).2.2.2 i)
  simpa only [YoungDiagram.rowLen_transpose] using YoungDiagram.isVerticalStrip_iff.mp hv c

private theorem dualInsertSet_dualColGrowthRules_cons {n : ℕ} {μ : YoungDiagram}
    (T : TauCeti.BoundedSSYT n μ) (a : Fin n) (S : Finset (Fin n))
    (hS : ∀ b ∈ S, a < b) :
    let step1 := dualInsertSingle dualColGrowthRules T a
    let step2 := dualInsertSet dualColGrowthRules step1.2 S
    let direct := dualInsertSet dualColGrowthRules T (insert a S)
    step2.1.1 = direct.1.1 ∧ HEq step2.2 direct.2 := by
  intro step1 step2 direct
  let cT := (ssytToChain T).1; let c1 := (ssytToChain step1.2).1
  let c2 := (ssytToChain step2.2).1; let cD := (ssytToChain direct.2).1
  have hc1_eq : ∀ i, c1 i = dualInsertSetGrid dualColGrowthRules T {a} i (Fin.last 1) :=
    ssytToChain_dualInsertSingle dualColGrowthRules T a
  have hc2_eq : ∀ i, c2 i = dualInsertSetGrid dualColGrowthRules step1.2 S i (Fin.last 1) :=
    ssytToChain_dualInsertSet dualColGrowthRules step1.2 S
  have hcD_eq : ∀ i, cD i = dualInsertSetGrid dualColGrowthRules T (insert a S) i (Fin.last 1) :=
    ssytToChain_dualInsertSet dualColGrowthRules T (insert a S)
  let e0 : Fin n → ℕ := fun j ↦ if j ∈ ({a} : Finset (Fin n)) then 1 else 0
  let c0 : Fin n → ℕ := fun j ↦ if j ∈ S then 1 else 0
  have hsum_ind : (fun j ↦ if j ∈ insert a S then 1 else 0) = fun j ↦ e0 j + c0 j :=
    funext fun j ↦ by
      simp only [e0, c0, Finset.mem_insert, Finset.mem_singleton]
      by_cases hja : j = a
      · subst hja; simp [show j ∉ S from fun hm ↦ lt_irrefl _ (hS j hm)]
      · simp [hja]
  have hmain : ∀ c : ℕ,
      ((∀ i, dualColInput cT e0 c i = 0) ∧
        (∀ i, dualColInput c1 c0 c i = dualColInput cT (fun j ↦ e0 j + c0 j) c i)) ∨
      (∃ ac : Fin n,
        (∀ i, dualColInput cT e0 c i = if i = ac then 1 else 0) ∧
        (∀ i, dualColInput c1 c0 c i ≤ 1) ∧
        (∀ i, i ≤ ac → dualColInput c1 c0 c i = 0) ∧
        (∀ i, dualColInput cT e0 c i + dualColInput c1 c0 c i =
          dualColInput cT (fun j ↦ e0 j + c0 j) c i)) := by
    intro c; induction c with
    | zero =>
      right; refine ⟨a, fun i ↦ by simp [dualColInput, e0],
        fun i ↦ by dsimp only [dualColInput, c0]; split_ifs <;> omega,
        fun i hi ↦ ite_eq_right_iff.mpr fun hm ↦ (not_lt.mpr hi (hS i hm)).elim, fun _ ↦ rfl⟩
    | succ c ih =>
      have ht0 : (cT 0).colLen c = 0 := by dsimp only [cT]; rw [(ssytToChain T).2.1]; simp
      have ht_step : ∀ i : Fin n, (cT i.castSucc).colLen c ≤ (cT i.succ).colLen c ∧
          (cT i.succ).colLen c ≤ (cT i.castSucc).colLen c + 1 := ssytToChain_colLen_step T c
      have hc1_c : ∀ k, (c1 k).colLen c =
          dualColOpS (fun j ↦ (cT j).colLen c) (dualColInput cT e0 c) k := fun k ↦ by
        rw [hc1_eq, (colLen_dualInsertSetGrid_dualColGrowthRules T {a} c).1]
      rcases ih with ⟨hz, heq⟩ | ⟨ac, ha, hle1, hle, hadd⟩
      · left
        have h0 := dualColOp_zero_input (t := fun j ↦ (cT j).colLen c) ht0 ht_step
        have he0 : dualColInput cT e0 c = fun _ ↦ 0 := funext hz
        have hc1_cT : (fun k ↦ (c1 k).colLen c) = fun k ↦ (cT k).colLen c := funext fun k ↦ by
          rw [hc1_c, he0, h0.1]
        exact ⟨fun i ↦ by dsimp only [dualColInput]; rw [he0]; exact h0.2 i,
          fun i ↦ by dsimp only [dualColInput]; rw [hc1_cT, funext heq]⟩
      · have hsp := dualColOp_split_single (t := fun j ↦ (cT j).colLen c) ht0 ht_step ac
          (dualColInput c1 c0 c) hle1 hle
        have he_eq : dualColInput cT e0 c = fun i ↦ if i = ac then 1 else 0 := funext ha
        have hsum_eq : (fun j ↦ (if j = ac then 1 else 0) + dualColInput c1 c0 c j) =
            dualColInput cT (fun j ↦ e0 j + c0 j) c := funext fun j ↦ by rw [← ha j, hadd j]
        have hc1_eq' : (fun k ↦ (c1 k).colLen c) =
            dualColOpS (fun j ↦ (cT j).colLen c) (fun i ↦ if i = ac then 1 else 0) :=
          funext fun k ↦ by rw [hc1_c, he_eq]
        rcases hsp.2.2.2 with hzero | ⟨a', _, hb1, hb2⟩
        · left
          refine ⟨fun i ↦ by dsimp only [dualColInput]; rw [he_eq]; exact hzero i, fun i ↦ ?_⟩
          have h1 := hsp.2.1 i; rw [hzero i, zero_add, hsum_eq] at h1
          dsimp only [dualColInput]; rw [hc1_eq']; exact h1
        · right
          refine ⟨a', fun i ↦ by dsimp only [dualColInput]; rw [he_eq]; exact hb1 i,
            fun i ↦ by dsimp only [dualColInput]; rw [hc1_eq']; exact hsp.2.2.1 i,
            fun i hi ↦ by dsimp only [dualColInput]; rw [hc1_eq']; exact hb2 i hi,
            fun i ↦ by dsimp only [dualColInput]; rw [he_eq, hc1_eq', ← hsum_eq]; exact hsp.2.1 i⟩
  have hchain_eq : ∀ i, c2 i = cD i := fun i ↦ youngDiagram_colLen_injective fun c ↦ by
    have ht0 : (cT 0).colLen c = 0 := by dsimp only [cT]; rw [(ssytToChain T).2.1]; simp
    have ht_step : ∀ j : Fin n, (cT j.castSucc).colLen c ≤ (cT j.succ).colLen c ∧
        (cT j.succ).colLen c ≤ (cT j.castSucc).colLen c + 1 := ssytToChain_colLen_step T c
    have hc1_c : ∀ k, (c1 k).colLen c =
        dualColOpS (fun j ↦ (cT j).colLen c) (dualColInput cT e0 c) k := fun k ↦ by
      rw [hc1_eq, (colLen_dualInsertSetGrid_dualColGrowthRules T {a} c).1]
    rw [hc2_eq, hcD_eq, (colLen_dualInsertSetGrid_dualColGrowthRules step1.2 S c).1,
      (colLen_dualInsertSetGrid_dualColGrowthRules T (insert a S) c).1, hsum_ind]
    change dualColOpS (fun k ↦ (c1 k).colLen c) (dualColInput c1 c0 c) i = _
    rcases hmain c with ⟨hz, heq⟩ | ⟨ac, ha, hle1, hle, hadd⟩
    · have h0 := dualColOp_zero_input (t := fun j ↦ (cT j).colLen c) ht0 ht_step
      have he0 : dualColInput cT e0 c = fun _ ↦ 0 := funext hz
      rw [show (fun k ↦ (c1 k).colLen c) = fun k ↦ (cT k).colLen c from
        funext fun k ↦ by rw [hc1_c, he0, h0.1], funext heq]
    · have hsp := dualColOp_split_single (t := fun j ↦ (cT j).colLen c) ht0 ht_step ac
        (dualColInput c1 c0 c) hle1 hle
      have he_eq : dualColInput cT e0 c = fun j ↦ if j = ac then 1 else 0 := funext ha
      have hsum_eq : (fun j ↦ (if j = ac then 1 else 0) + dualColInput c1 c0 c j) =
          dualColInput cT (fun j ↦ e0 j + c0 j) c := funext fun j ↦ by rw [← ha j, hadd j]
      rw [show (fun k ↦ (c1 k).colLen c) =
          dualColOpS (fun j ↦ (cT j).colLen c) (fun j ↦ if j = ac then 1 else 0) from
        funext fun k ↦ by rw [hc1_c, he_eq], ← hsum_eq]
      exact hsp.1 i
  have hsh : step2.1.1 = direct.1.1 := by
    have := hchain_eq (Fin.last n); dsimp only [c2, cD] at this
    rwa [(ssytToChain step2.2).2.2.1, (ssytToChain direct.2).2.2.1] at this
  exact ⟨hsh, boundedSSYT_heq_of_chain hsh step2.2 direct.2 hchain_eq⟩

private theorem dualInsertSet_dualColGrowthRules_empty {n : ℕ} {μ : YoungDiagram}
    (T : TauCeti.BoundedSSYT n μ) :
    (⟨(dualInsertSet dualColGrowthRules T ∅).1.1,
      (dualInsertSet dualColGrowthRules T ∅).2⟩ :
      Σ ν : YoungDiagram, TauCeti.BoundedSSYT n ν) = ⟨μ, T⟩ := by
  have hzero_in : ∀ c i,
      dualColInput (ssytToChain T).1 (fun j ↦ if j ∈ (∅ : Finset (Fin n)) then 1 else 0) c i =
        0 := by
    intro c; induction c with
    | zero => intro i; simp [dualColInput]
    | succ c ih =>
      intro i
      have ht0 : ((ssytToChain T).1 0).colLen c = 0 := by rw [(ssytToChain T).2.1]; simp
      dsimp only [dualColInput]; rw [show dualColInput _ _ c = fun _ ↦ 0 from funext ih]
      exact (dualColOp_zero_input (t := fun k ↦ ((ssytToChain T).1 k).colLen c) ht0
        (ssytToChain_colLen_step T c)).2 i
  have hchain : ∀ i,
      (ssytToChain (dualInsertSet dualColGrowthRules T ∅).2).1 i = (ssytToChain T).1 i := by
    intro i; apply youngDiagram_colLen_injective; intro c
    rw [ssytToChain_dualInsertSet, (colLen_dualInsertSetGrid_dualColGrowthRules T ∅ c).1]
    have ht0 : ((ssytToChain T).1 0).colLen c = 0 := by rw [(ssytToChain T).2.1]; simp
    rw [show dualColInput _ _ c = fun _ ↦ 0 from funext (hzero_in c)]
    exact (dualColOp_zero_input (t := fun k ↦ ((ssytToChain T).1 k).colLen c) ht0
      (ssytToChain_colLen_step T c)).1 i
  have hsh : (dualInsertSet dualColGrowthRules T ∅).1.1 = μ := by
    have := hchain (Fin.last n)
    rwa [(ssytToChain (dualInsertSet dualColGrowthRules T ∅).2).2.2.1,
      (ssytToChain T).2.2.1] at this
  exact Sigma.ext hsh (boundedSSYT_heq_of_chain hsh _ T hchain)

/-- Dual column insertion `F^{col*}` (`dualColGrowthRules`) is traceable (`L1083`): dual-inserting
a strictly increasing set `l.toFinset` equals sequential single-element dual insertion in
increasing order `l`. -/
theorem dualColGrowthRules_isDualTraceable : IsDualTraceable dualColGrowthRules := by
  intro n μ T l hpw
  induction l generalizing μ T with
  | nil =>
    rw [List.toFinset_nil, dualInsertListSeq_nil]
    exact dualInsertSet_dualColGrowthRules_empty T
  | cons a l ih =>
    obtain ⟨ha, hpwl⟩ := List.pairwise_cons.mp hpw
    have hlt : ∀ b ∈ l.toFinset, a < b := fun b hb ↦ ha b (List.mem_toFinset.mp hb)
    have hfin : (a :: l).toFinset = insert a l.toFinset := by ext x; simp
    rw [hfin]
    have hsplit := dualInsertSet_dualColGrowthRules_cons T a l.toFinset hlt
    exact (Sigma.ext hsplit.1 hsplit.2).symm.trans
      (ih (dualInsertSingle dualColGrowthRules T a).2 hpwl)

end Papers.arxiv_2404_04014
