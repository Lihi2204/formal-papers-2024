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

public import Papers.arxiv_2404_04014.Defs

/-!
# Frobenius Coordinate and Strip Helpers for Young Diagrams

Shared finite-equivalence, Durfee-square, and Frobenius arm/leg interlacing helpers for the
partition-family bijections in Florian Schreier-Aigner, *Growth diagram proofs for the
Littlewood identities*, `arXiv:2404.04014v1`
(`Littlewood_revisited.tex`). All declarations in this module rely
only on standard Lean axioms.
-/

public section
open scoped BigOperators
namespace Papers.arxiv_2404_04014
/-- Equivalence between subtypes of two empty finite sets. -/
def emptyFinsetEquiv {α β : Type*} {s : Finset α} {t : Finset β}
    (hs : s = ∅) (ht : t = ∅) : {x // x ∈ s} ≃ {y // y ∈ t} where
  toFun := fun ⟨_, hx⟩ ↦ False.elim (Finset.notMem_empty _ (hs ▸ hx))
  invFun := fun ⟨_, hy⟩ ↦ False.elim (Finset.notMem_empty _ (ht ▸ hy))
  left_inv := fun ⟨_, hx⟩ ↦ False.elim (Finset.notMem_empty _ (hs ▸ hx))
  right_inv := fun ⟨_, hy⟩ ↦ False.elim (Finset.notMem_empty _ (ht ▸ hy))

/-- Exact Durfee square size of `YoungDiagram.ofRowLensFin f hf` from boundary row lengths. -/
theorem durfee_ofRowLensFin {n : ℕ} (f : Fin n → ℕ) (hf : Antitone f) {d : ℕ}
    (hd : d ≤ n) (hlt : ∀ h : 0 < d, d ≤ f ⟨d - 1, by omega⟩)
    (hge : ∀ h : d < n, f ⟨d, h⟩ ≤ d) : (YoungDiagram.ofRowLensFin f hf).durfee = d := by
  rcases Nat.eq_zero_or_pos d with rfl | hp
  · by_contra! hne
    obtain ⟨hn, h0⟩ := (YoungDiagram.mem_ofRowLensFin_iff f hf).mp
      (YoungDiagram.lt_durfee_iff.mp (Nat.pos_of_ne_zero hne))
    have := hge hn; omega
  · have ha : d - 1 < (YoungDiagram.ofRowLensFin f hf).durfee :=
      YoungDiagram.lt_durfee_iff.mpr
        ((YoungDiagram.mem_ofRowLensFin_iff f hf).mpr ⟨by omega, by have := hlt hp; omega⟩)
    have hb : ¬ d < (YoungDiagram.ofRowLensFin f hf).durfee := fun h ↦ by
      obtain ⟨hn, hh⟩ := (YoungDiagram.mem_ofRowLensFin_iff f hf).mp
        (YoungDiagram.lt_durfee_iff.mp h)
      have := hge hn; omega
    omega

/-- Frobenius arm and leg lengths of `YoungDiagram.ofRowLensFin f hf` at diagonal index `i`. -/
theorem frob_rowLensFin {n : ℕ} {f : Fin n → ℕ} {hf : Antitone f} {i : ℕ} (hl : i < n)
    (a b : ℕ) (hrow : f ⟨i, hl⟩ = i + 1 + a)
    (hcol : (YoungDiagram.ofRowLensFin f hf).colLen i = i + 1 + b) :
    (YoungDiagram.ofRowLensFin f hf).frobeniusArm i = a ∧
      (YoungDiagram.ofRowLensFin f hf).frobeniusLeg i = b := by
  have hr : (YoungDiagram.ofRowLensFin f hf).rowLen i = f ⟨i, hl⟩ :=
    YoungDiagram.rowLen_ofRowLensFin f hf ⟨i, hl⟩
  rw [YoungDiagram.frobeniusArm_eq_rowLen_sub, YoungDiagram.frobeniusLeg_eq_colLen_sub, hr, hrow,
    hcol]; omega

/-- Horizontal interlacing `μ.InterlacedBy ν` is equivalent to vertical strip on transposes. -/
theorem interlacedBy_iff_isVerticalStrip_transpose {μ ν : YoungDiagram} :
    μ.InterlacedBy ν ↔ μ.transpose.IsVerticalStrip ν.transpose := by
  rw [YoungDiagram.isVerticalStrip_iff_interlacedBy_transpose,
    YoungDiagram.transpose_transpose, YoungDiagram.transpose_transpose]

/-! ### Universal Frobenius Strip Helpers -/

private theorem rowLen_eq_add_frobeniusArm {μ : YoungDiagram} {i : ℕ} (hi : i < μ.durfee) :
    μ.rowLen i = i + 1 + μ.frobeniusArm i := by
  have hle := YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.lt_durfee_iff.mp hi)
  rw [YoungDiagram.frobeniusArm_eq_rowLen_sub]; omega

private theorem colLen_eq_add_frobeniusLeg {μ : YoungDiagram} {j : ℕ} (hj : j < μ.durfee) :
    μ.colLen j = j + 1 + μ.frobeniusLeg j := by
  rw [← YoungDiagram.rowLen_transpose, ← YoungDiagram.frobeniusArm_transpose]
  exact rowLen_eq_add_frobeniusArm (by simpa using hj)

private theorem rowLen_le_durfee_of_ge {μ : YoungDiagram} {i : ℕ} (hi : μ.durfee ≤ i) :
    μ.rowLen i ≤ μ.durfee := by
  by_contra! hlt
  exact lt_irrefl _ (YoungDiagram.lt_durfee_iff.mpr
    (μ.up_left_mem hi le_rfl (YoungDiagram.mem_iff_lt_rowLen.mpr hlt)))

private theorem colLen_le_durfee_of_ge {μ : YoungDiagram} {j : ℕ} (hj : μ.durfee ≤ j) :
    μ.colLen j ≤ μ.durfee := by
  rw [← YoungDiagram.rowLen_transpose, ← YoungDiagram.durfee_transpose]
  exact rowLen_le_durfee_of_ge (by simpa using hj)

/-- Durfee square bounds `lam.durfee ≤ ν.durfee ≤ lam.durfee + 1` when `lam ≺ ν`. -/
theorem interlacedBy_durfee_bounds {lam ν : YoungDiagram} (h : ν.InterlacedBy lam) :
    lam.durfee ≤ ν.durfee ∧ ν.durfee ≤ lam.durfee + 1 := by
  refine ⟨YoungDiagram.durfee_mono h.le, ?_⟩; by_contra! hgt
  have hrow := YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.lt_durfee_iff.mp hgt)
  have hinter := (YoungDiagram.interlacedBy_iff.mp h lam.durfee).1
  have hle := rowLen_le_durfee_of_ge (le_rfl : lam.durfee ≤ lam.durfee); omega

private theorem rowLen_le_and_interlace_of_col_strip {lam ν : YoungDiagram} {d i : ℕ}
    (hlam : lam.rowLen i ≤ d) (hν : ν.rowLen (i + 1) ≤ d)
    (hcol : ∀ j < d, lam.colLen j ≤ ν.colLen j ∧ ν.colLen j ≤ lam.colLen j + 1) :
    ν.rowLen (i + 1) ≤ lam.rowLen i ∧ lam.rowLen i ≤ ν.rowLen i := by
  refine ⟨?_, ?_⟩
  · rcases Nat.eq_zero_or_pos (ν.rowLen (i + 1)) with _ | hpos
    · omega
    · have hc1 := YoungDiagram.mem_iff_lt_colLen.mp
        (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega : ν.rowLen (i + 1) - 1 < ν.rowLen (i + 1)))
      have hc2 := (hcol (ν.rowLen (i + 1) - 1) (by omega)).2
      have hr := YoungDiagram.mem_iff_lt_rowLen.mp
        (YoungDiagram.mem_iff_lt_colLen.mpr (by omega : i < lam.colLen (ν.rowLen (i + 1) - 1)))
      omega
  · rcases Nat.eq_zero_or_pos (lam.rowLen i) with _ | hpos
    · omega
    · have hc1 := YoungDiagram.mem_iff_lt_colLen.mp
        (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega : lam.rowLen i - 1 < lam.rowLen i))
      have hc2 := (hcol (lam.rowLen i - 1) (by omega)).1
      have hr := YoungDiagram.mem_iff_lt_rowLen.mp
        (YoungDiagram.mem_iff_lt_colLen.mpr (by omega : i < ν.colLen (lam.rowLen i - 1)))
      omega

/-- Frobenius characterization of `lam ≺ ν` when `ν.durfee = lam.durfee`. -/
theorem interlacedBy_iff_frobenius_eq {lam ν : YoungDiagram} (hd : ν.durfee = lam.durfee) :
    ν.InterlacedBy lam ↔
      (∀ i < lam.durfee, lam.frobeniusArm i ≤ ν.frobeniusArm i ∧
        (i + 1 < lam.durfee → ν.frobeniusArm (i + 1) + 1 ≤ lam.frobeniusArm i)) ∧
      (∀ j < lam.durfee,
        lam.frobeniusLeg j ≤ ν.frobeniusLeg j ∧ ν.frobeniusLeg j ≤ lam.frobeniusLeg j + 1) := by
  refine ⟨fun h ↦ ⟨fun i hi ↦ ?_, fun j hj ↦ ?_⟩, fun ⟨harm, hleg⟩ ↦ ?_⟩
  · have hrow := YoungDiagram.interlacedBy_iff.mp h i
    rw [rowLen_eq_add_frobeniusArm hi, rowLen_eq_add_frobeniusArm (by omega : i < ν.durfee)] at hrow
    refine ⟨by omega, fun hi1 ↦ ?_⟩
    rw [rowLen_eq_add_frobeniusArm (by omega : i + 1 < ν.durfee)] at hrow; omega
  · have hcol := YoungDiagram.isVerticalStrip_iff.mp
      (interlacedBy_iff_isVerticalStrip_transpose.mp h) j
    simp only [YoungDiagram.rowLen_transpose] at hcol
    rw [colLen_eq_add_frobeniusLeg hj, colLen_eq_add_frobeniusLeg (by omega : j < ν.durfee)] at hcol
    omega
  · rw [YoungDiagram.interlacedBy_iff]; intro i
    have hcol : ∀ j < lam.durfee, lam.colLen j ≤ ν.colLen j ∧ ν.colLen j ≤ lam.colLen j + 1 :=
      fun j hj ↦ by
        rw [colLen_eq_add_frobeniusLeg hj, colLen_eq_add_frobeniusLeg (by omega : j < ν.durfee)]
        have := hleg j hj; omega
    by_cases hi : i < lam.durfee
    · rw [rowLen_eq_add_frobeniusArm hi, rowLen_eq_add_frobeniusArm (by omega : i < ν.durfee)]
      have ha := harm i hi
      by_cases hi1 : i + 1 < lam.durfee
      · rw [rowLen_eq_add_frobeniusArm (by omega : i + 1 < ν.durfee)]; have := ha.2 hi1; omega
      · have hle : ν.rowLen (i + 1) ≤ ν.durfee := rowLen_le_durfee_of_ge (by omega)
        have := ha.1; omega
    · exact rowLen_le_and_interlace_of_col_strip (rowLen_le_durfee_of_ge (not_lt.mp hi))
        (hd ▸ rowLen_le_durfee_of_ge (by omega)) hcol

/-- Frobenius characterization of `lam ≺ ν` when `ν.durfee = lam.durfee + 1`. -/
theorem interlacedBy_iff_frobenius_succ {lam ν : YoungDiagram}
    (hd : ν.durfee = lam.durfee + 1) :
    ν.InterlacedBy lam ↔ ν.frobeniusLeg lam.durfee = 0 ∧
      (∀ i < lam.durfee, lam.frobeniusArm i ≤ ν.frobeniusArm i ∧
        ν.frobeniusArm (i + 1) + 1 ≤ lam.frobeniusArm i) ∧
      (∀ j < lam.durfee,
        lam.frobeniusLeg j ≤ ν.frobeniusLeg j ∧ ν.frobeniusLeg j ≤ lam.frobeniusLeg j + 1) := by
  refine ⟨fun h ↦ ⟨?_, fun i hi ↦ ?_, fun j hj ↦ ?_⟩, fun ⟨hleg0, harm, hleg⟩ ↦ ?_⟩
  · have hcol := YoungDiagram.isVerticalStrip_iff.mp
      (interlacedBy_iff_isVerticalStrip_transpose.mp h) lam.durfee
    simp only [YoungDiagram.rowLen_transpose] at hcol
    have hle := colLen_le_durfee_of_ge (le_rfl : lam.durfee ≤ lam.durfee)
    rw [colLen_eq_add_frobeniusLeg (by omega : lam.durfee < ν.durfee)] at hcol; omega
  · have hrow := YoungDiagram.interlacedBy_iff.mp h i
    rw [rowLen_eq_add_frobeniusArm hi, rowLen_eq_add_frobeniusArm (by omega : i < ν.durfee),
      rowLen_eq_add_frobeniusArm (by omega : i + 1 < ν.durfee)] at hrow; omega
  · have hcol := YoungDiagram.isVerticalStrip_iff.mp
      (interlacedBy_iff_isVerticalStrip_transpose.mp h) j
    simp only [YoungDiagram.rowLen_transpose] at hcol
    rw [colLen_eq_add_frobeniusLeg hj, colLen_eq_add_frobeniusLeg (by omega : j < ν.durfee)] at hcol
    omega
  · rw [YoungDiagram.interlacedBy_iff]; intro i
    have hcol : ∀ j < lam.durfee, lam.colLen j ≤ ν.colLen j ∧ ν.colLen j ≤ lam.colLen j + 1 :=
      fun j hj ↦ by
        rw [colLen_eq_add_frobeniusLeg hj, colLen_eq_add_frobeniusLeg (by omega : j < ν.durfee)]
        have := hleg j hj; omega
    have hν_row_succ : ∀ r, lam.durfee + 1 ≤ r → ν.rowLen r ≤ lam.durfee := fun r hr ↦ by
      by_contra! hgt
      have hc := YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr hgt)
      rw [colLen_eq_add_frobeniusLeg (by omega : lam.durfee < ν.durfee), hleg0] at hc; omega
    by_cases hi : i < lam.durfee
    · rw [rowLen_eq_add_frobeniusArm hi, rowLen_eq_add_frobeniusArm (by omega : i < ν.durfee),
        rowLen_eq_add_frobeniusArm (by omega : i + 1 < ν.durfee)]
      have := harm i hi; omega
    · by_cases hid : i = lam.durfee
      · subst hid
        refine ⟨(rowLen_le_and_interlace_of_col_strip (rowLen_le_durfee_of_ge le_rfl)
          (hν_row_succ _ le_rfl) hcol).1, ?_⟩
        have := rowLen_le_durfee_of_ge (le_rfl : lam.durfee ≤ lam.durfee)
        rw [rowLen_eq_add_frobeniusArm (by omega : lam.durfee < ν.durfee)]; omega
      · exact rowLen_le_and_interlace_of_col_strip
          (rowLen_le_durfee_of_ge (by omega)) (hν_row_succ _ (by omega)) hcol

/-- Stepwise strict decrease on `Fin m` implies `StrictAntiOn f (Set.Iio m)`. -/
theorem strictAntiOn_Iio_of_lt_succ {m : ℕ} {f : ℕ → ℕ}
    (h : ∀ i, i + 1 < m → f (i + 1) < f i) : StrictAntiOn f (Set.Iio m) := by
  have hd : ∀ d a, a + d + 1 < m → f (a + d + 1) < f a := fun d ↦ by
    induction d with
    | zero => intro a ha; exact h a ha
    | succ d ih => intro a ha; exact (h _ ha).trans (ih a (by omega))
  intro a _ b hb hab
  have hlt : a + (b - a - 1) + 1 < m := by
    have : a + (b - a - 1) + 1 = b := by omega
    rw [this]; exact hb
  have heq : b = a + (b - a - 1) + 1 := by omega
  rw [heq]; exact hd (b - a - 1) a hlt

private theorem strictAntiOn_eq_of_image_range_eq {m : ℕ} {f g : ℕ → ℕ}
    (hf : StrictAntiOn f (Set.Iio m)) (hg : StrictAntiOn g (Set.Iio m))
    (himg : (Finset.range m).image f = (Finset.range m).image g) : ∀ i < m, f i = g i := by
  let S := (Finset.range m).image f
  have hS : S.card = m := by
    rw [Finset.card_image_of_injOn
      (fun _ ha _ hb ↦ hf.injOn (Finset.mem_range.mp ha) (Finset.mem_range.mp hb)),
      Finset.card_range]
  have hf_emb : (fun k : Fin m ↦ f (Fin.rev k)) = ⇑(S.orderEmbOfFin hS) :=
    Finset.orderEmbOfFin_unique hS
      (fun k ↦ Finset.mem_image_of_mem f (Finset.mem_range.mpr (Fin.rev k).2))
      (fun k₁ k₂ hlt ↦ hf (Fin.rev k₂).2 (Fin.rev k₁).2 (Fin.rev_lt_rev.mpr hlt))
  have hg_emb : (fun k : Fin m ↦ g (Fin.rev k)) = ⇑(S.orderEmbOfFin hS) :=
    Finset.orderEmbOfFin_unique hS (fun k ↦ by
        dsimp [S]; rw [himg]
        exact Finset.mem_image_of_mem g (Finset.mem_range.mpr (Fin.rev k).2))
      (fun k₁ k₂ hlt ↦ hg (Fin.rev k₂).2 (Fin.rev k₁).2 (Fin.rev_lt_rev.mpr hlt))
  intro i hi; simpa using congrFun (hf_emb.trans hg_emb.symm) (Fin.rev ⟨i, hi⟩)

/-- Young diagram built from strictly decreasing arm/leg functions on `Set.Iio m`. -/
def ofFrobeniusRange (m : ℕ) (f g : ℕ → ℕ)
    (hf : StrictAntiOn f (Set.Iio m)) (hg : StrictAntiOn g (Set.Iio m)) : YoungDiagram :=
  YoungDiagram.ofFrobeniusSets ((Finset.range m).image f) ((Finset.range m).image g) (by
    rw [Finset.card_image_of_injOn (fun _ ha _ hb ↦ hf.injOn (Finset.mem_range.mp ha)
      (Finset.mem_range.mp hb)), Finset.card_image_of_injOn (fun _ ha _ hb ↦
      hg.injOn (Finset.mem_range.mp ha) (Finset.mem_range.mp hb))])

/-- Durfee square size of `ofFrobeniusRange m f g hf hg` equals `m`. -/
theorem durfee_ofFrobeniusRange (m : ℕ) (f g : ℕ → ℕ)
    (hf : StrictAntiOn f (Set.Iio m)) (hg : StrictAntiOn g (Set.Iio m)) :
    (ofFrobeniusRange m f g hf hg).durfee = m := by
  rw [ofFrobeniusRange, YoungDiagram.durfee_ofFrobeniusSets, Finset.card_image_of_injOn
    (fun _ ha _ hb ↦ hf.injOn (Finset.mem_range.mp ha) (Finset.mem_range.mp hb)), Finset.card_range]

/-- `i`-th Frobenius arm length of `ofFrobeniusRange m f g hf hg` for `i < m`. -/
theorem frobeniusArm_ofFrobeniusRange (m : ℕ) (f g : ℕ → ℕ)
    (hf : StrictAntiOn f (Set.Iio m)) (hg : StrictAntiOn g (Set.Iio m)) {i : ℕ} (hi : i < m) :
    (ofFrobeniusRange m f g hf hg).frobeniusArm i = f i := by
  let μ := ofFrobeniusRange m f g hf hg
  have hd := durfee_ofFrobeniusRange m f g hf hg
  have htop : (Finset.range m).image μ.frobeniusArm = (Finset.range m).image f := by
    calc (Finset.range m).image μ.frobeniusArm = μ.frobeniusTop := by rw [← hd]; rfl
      _ = (Finset.range m).image f := YoungDiagram.frobeniusTop_ofFrobeniusSets _ _ _
  exact strictAntiOn_eq_of_image_range_eq (hd ▸ μ.strictAntiOn_frobeniusArm) hf htop i hi

/-- `i`-th Frobenius leg length of `ofFrobeniusRange m f g hf hg` for `i < m`. -/
theorem frobeniusLeg_ofFrobeniusRange (m : ℕ) (f g : ℕ → ℕ)
    (hf : StrictAntiOn f (Set.Iio m)) (hg : StrictAntiOn g (Set.Iio m)) {i : ℕ} (hi : i < m) :
    (ofFrobeniusRange m f g hf hg).frobeniusLeg i = g i := by
  let μ := ofFrobeniusRange m f g hf hg
  have hd := durfee_ofFrobeniusRange m f g hf hg
  have hbot : (Finset.range m).image μ.frobeniusLeg = (Finset.range m).image g := by
    calc (Finset.range m).image μ.frobeniusLeg = μ.frobeniusBot := by rw [← hd]; rfl
      _ = (Finset.range m).image g := YoungDiagram.frobeniusBot_ofFrobeniusSets _ _ _
  exact strictAntiOn_eq_of_image_range_eq (hd ▸ μ.strictAntiOn_frobeniusLeg) hg hbot i hi

/-- Cell count of `ofFrobeniusRange m f g hf hg` as `m + ∑ f + ∑ g`. -/
theorem card_ofFrobeniusRange (m : ℕ) (f g : ℕ → ℕ)
    (hf : StrictAntiOn f (Set.Iio m)) (hg : StrictAntiOn g (Set.Iio m)) :
    (ofFrobeniusRange m f g hf hg).card =
      m + (∑ i ∈ Finset.range m, f i) + ∑ i ∈ Finset.range m, g i := by
  rw [ofFrobeniusRange, YoungDiagram.card_ofFrobeniusSets, Finset.card_image_of_injOn
    (fun _ ha _ hb ↦ hf.injOn (Finset.mem_range.mp ha) (Finset.mem_range.mp hb)),
    Finset.card_range, Finset.sum_image (fun _ ha _ hb ↦ hf.injOn (Finset.mem_range.mp ha)
      (Finset.mem_range.mp hb)),
    Finset.sum_image (fun _ ha _ hb ↦ hg.injOn (Finset.mem_range.mp ha) (Finset.mem_range.mp hb))]

/-- Uniqueness of a Young diagram matching `ofFrobeniusRange m f g hf hg` on Frobenius data. -/
theorem eq_ofFrobeniusRange {m : ℕ} {μ : YoungDiagram} (hd : μ.durfee = m)
    {f g : ℕ → ℕ} (hf : StrictAntiOn f (Set.Iio m)) (hg : StrictAntiOn g (Set.Iio m))
    (harm : ∀ i < m, μ.frobeniusArm i = f i) (hleg : ∀ i < m, μ.frobeniusLeg i = g i) :
    μ = ofFrobeniusRange m f g hf hg := by
  apply YoungDiagram.eq_of_frobeniusTop_eq_and_frobeniusBot_eq
  · rw [ofFrobeniusRange, YoungDiagram.frobeniusTop_ofFrobeniusSets,
      YoungDiagram.frobeniusTop_def, hd]
    exact Finset.image_congr fun i hi ↦ harm i (Finset.mem_range.mp hi)
  · rw [ofFrobeniusRange, YoungDiagram.frobeniusBot_ofFrobeniusSets,
      YoungDiagram.frobeniusBot_def, hd]
    exact Finset.image_congr fun i hi ↦ hleg i (Finset.mem_range.mp hi)

private theorem interlacedBy_frobenius_bounds {lam ν : YoungDiagram} (h : ν.InterlacedBy lam) :
    lam.durfee ≤ ν.durfee ∧ ν.durfee ≤ lam.durfee + 1 ∧
      (ν.durfee = lam.durfee + 1 → ν.frobeniusLeg lam.durfee = 0 ∧
        (0 < lam.durfee → ν.frobeniusArm lam.durfee + 1 ≤ lam.frobeniusArm (lam.durfee - 1))) ∧
      (∀ i < lam.durfee, lam.frobeniusArm i ≤ ν.frobeniusArm i ∧
        (i + 1 < ν.durfee → ν.frobeniusArm (i + 1) + 1 ≤ lam.frobeniusArm i) ∧
        lam.frobeniusLeg i ≤ ν.frobeniusLeg i ∧ ν.frobeniusLeg i ≤ lam.frobeniusLeg i + 1) := by
  obtain ⟨hd1, hd2⟩ := interlacedBy_durfee_bounds h
  refine ⟨hd1, hd2, fun hs ↦ ?_, fun i hil ↦ ?_⟩
  · obtain ⟨h0, harm, _⟩ := (interlacedBy_iff_frobenius_succ hs).mp h
    refine ⟨h0, fun hpos ↦ ?_⟩
    have := (harm (lam.durfee - 1) (Nat.sub_lt hpos Nat.one_pos)).2
    rwa [Nat.sub_add_cancel hpos] at this
  · by_cases hdeq : ν.durfee = lam.durfee
    · obtain ⟨ha, hl⟩ := (interlacedBy_iff_frobenius_eq hdeq).mp h
      exact ⟨(ha i hil).1, fun hi1 ↦ (ha i hil).2 (by omega), hl i hil⟩
    · obtain ⟨_, ha, hl⟩ := (interlacedBy_iff_frobenius_succ (by omega)).mp h
      exact ⟨(ha i hil).1, fun _ ↦ (ha i hil).2, hl i hil⟩

/-- Frobenius arm, leg, and Durfee bounds for a vertical strip `μ ≺' lam`. -/
theorem isVerticalStrip_frobenius_bounds {lam μ : YoungDiagram}
    (hvert : lam.IsVerticalStrip μ) :
    μ.durfee ≤ lam.durfee ∧ lam.durfee ≤ μ.durfee + 1 ∧
      (lam.durfee = μ.durfee + 1 → lam.frobeniusArm μ.durfee = 0) ∧
      (∀ i < μ.durfee, μ.frobeniusLeg i ≤ lam.frobeniusLeg i ∧
        (i + 1 < lam.durfee → lam.frobeniusLeg (i + 1) + 1 ≤ μ.frobeniusLeg i) ∧
        μ.frobeniusArm i ≤ lam.frobeniusArm i ∧ lam.frobeniusArm i ≤ μ.frobeniusArm i + 1) := by
  obtain ⟨hd1, hd2, hsucc, hrow⟩ :=
    interlacedBy_frobenius_bounds (YoungDiagram.isVerticalStrip_iff_interlacedBy_transpose.mp hvert)
  simp only [YoungDiagram.durfee_transpose, YoungDiagram.frobeniusArm_transpose,
    YoungDiagram.frobeniusLeg_transpose] at hd1 hd2 hsucc hrow
  exact ⟨hd1, hd2, fun hs ↦ (hsucc hs).1, hrow⟩

/-- Order-preserving equivalence between `Finset (Fin n)` and subsets of an `n`-element
`Finset`. -/
def powersetFinEquiv {α : Type*} [LinearOrder α] (s : Finset α) {n : ℕ} (hn : s.card = n) :
    Finset (Fin n) ≃ ↥s.powerset where
  toFun I := ⟨I.map (s.orderEmbOfFin hn).toEmbedding, Finset.mem_powerset.mpr fun _ hx ↦ by
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hx; exact Finset.orderEmbOfFin_mem s hn j⟩
  invFun T := Finset.univ.filter fun j : Fin n ↦ s.orderEmbOfFin hn j ∈ T.1
  left_inv I := by ext j; simp
  right_inv T := Subtype.ext (by
    have hmap : Finset.univ.map (s.orderEmbOfFin hn).toEmbedding = s :=
      Finset.eq_of_subset_of_card_le (fun _ hx ↦ by
          obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hx; exact Finset.orderEmbOfFin_mem s hn j)
        (by rw [Finset.card_map, Finset.card_univ, Fintype.card_fin, hn])
    ext x; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      RelEmbedding.coe_toEmbedding]
    refine ⟨by rintro ⟨j, hj, rfl⟩; exact hj, fun hx ↦ ?_⟩
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp (hmap.symm ▸ Finset.mem_powerset.mp T.2 hx)
    exact ⟨j, hx, rfl⟩)

/-- `powersetFinEquiv` preserves subset cardinality. -/
theorem card_powersetFinEquiv {α : Type*} [LinearOrder α] (s : Finset α) {n : ℕ}
    (hn : s.card = n) (I : Finset (Fin n)) :
    (powersetFinEquiv s hn I).1.card = I.card := Finset.card_map _

/-- Inverse of `powersetFinEquiv` preserves subset cardinality. -/
theorem card_powersetFinEquiv_symm {α : Type*} [LinearOrder α] (s : Finset α) {n : ℕ}
    (hn : s.card = n) (T : ↥s.powerset) :
    ((powersetFinEquiv s hn).symm T).card = T.1.card := by
  conv_rhs => rw [← (powersetFinEquiv s hn).apply_symm_apply T, card_powersetFinEquiv]

/-- Membership characterization for the inverse of `powersetFinEquiv`. -/
theorem mem_powersetFinEquiv_symm_iff {α : Type*} [LinearOrder α] (s : Finset α) {n : ℕ}
    (hn : s.card = n) (T : ↥s.powerset) (j : Fin n) :
    j ∈ (powersetFinEquiv s hn).symm T ↔ s.orderEmbOfFin hn j ∈ T.1 := by
  simp [powersetFinEquiv]

/-- Twice the cardinality of `T : Finset (Fin d)` written as a `Finset.range d` sum. -/
theorem two_mul_card_finset_fin {d : ℕ} (T : Finset (Fin d)) :
    2 * T.card = ∑ i ∈ Finset.range d, if ∃ hi : i < d, ⟨i, hi⟩ ∈ T then 2 else 0 := by
  rw [← Fin.sum_univ_eq_sum_range (fun i ↦ if ∃ hi : i < d, ⟨i, hi⟩ ∈ T then 2 else 0) d,
    Finset.card_eq_sum_ones T, Finset.mul_sum, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext ⟨i, hi⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun hm ↦ ⟨hi, hm⟩, fun ⟨_, hm⟩ ↦ hm⟩

/-- Equicardinality fiber bijection when downward and upward strip sizes match via
`base + 2|I|`. -/
def fiberEquivEq {P Q : YoungDiagram → Prop} {sD sU : Finset YoungDiagram}
    {n base k lamCard : ℕ}
    (eD : {μ // P μ} ≃ Finset (Fin n)) (eU : Finset (Fin n) ≃ {ν // Q ν})
    (hD_mem : ∀ μ, μ ∈ sD ↔ P μ ∧ μ.card + k = lamCard)
    (hU_mem : ∀ ν, ν ∈ sU ↔ Q ν ∧ ν.card = lamCard + k)
    (hD_card : ∀ x : {μ // P μ}, x.1.card + (base + 2 * (eD x).card) = lamCard)
    (hU_card : ∀ I : Finset (Fin n), (eU I).1.card = lamCard + base + 2 * I.card) :
    {μ // μ ∈ sD} ≃ {ν // ν ∈ sU} where
  toFun := fun ⟨μ, hμ⟩ ↦ let hP := (hD_mem μ).mp hμ; let I := eD ⟨μ, hP.1⟩
    ⟨(eU I).1, (hU_mem _).mpr ⟨(eU I).2, by
      have h1 : μ.card + (base + 2 * I.card) = lamCard := hD_card ⟨μ, hP.1⟩
      have h2 := hU_card I; have h3 := hP.2; omega⟩⟩
  invFun := fun ⟨ν, hν⟩ ↦ let hQ := (hU_mem ν).mp hν; let I := eU.symm ⟨ν, hQ.1⟩
    ⟨(eD.symm I).1, (hD_mem _).mpr ⟨(eD.symm I).2, by
      have h1 := hD_card (eD.symm I); rw [eD.apply_symm_apply] at h1
      have h2 := hU_card I; rw [eU.apply_symm_apply] at h2
      change ν.card = lamCard + base + 2 * I.card at h2; have h3 := hQ.2; omega⟩⟩
  left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (by dsimp; rw [eU.symm_apply_apply, eD.symm_apply_apply])
  right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (by dsimp; rw [eD.apply_symm_apply, eU.apply_symm_apply])

/-- General zigzag equality of strict-gap index counts for interlaced decreasing sequences. -/
theorem zigzag_card_eq {l c : ℕ} {a b : ℕ → ℕ}
    (ha : StrictAntiOn a (Set.Iio l)) (hb : StrictAntiOn b (Set.Iio l))
    (hab : ∀ i < l, a i ≤ b i + c) (hba : ∀ i, i + 1 < l → b (i + 1) + c ≤ a i) :
    (Finset.univ.filter fun i : Fin l ↦ a i.1 < b i.1 + c ∧
      ∀ _ : 0 < i.1, b i.1 + c < a (i.1 - 1)).card =
    (Finset.univ.filter fun i : Fin l ↦ a i.1 < b i.1 + c ∧
      ∀ _ : i.1 + 1 < l, b (i.1 + 1) + c < a i.1).card := by
  let eqAB : Finset (Fin l) := Finset.univ.filter fun i ↦ a i.1 = b i.1 + c
  let eqBAS : Finset (Fin l) := Finset.univ.filter fun i ↦ 0 < i.1 ∧ b i.1 + c = a (i.1 - 1)
  let eqBAR : Finset (Fin l) := Finset.univ.filter fun i ↦ i.1 + 1 < l ∧ b (i.1 + 1) + c = a i.1
  have hdisjS : Disjoint eqAB eqBAS := Finset.disjoint_left.mpr fun i h1 h2 ↦ by
    simp only [eqAB, eqBAS, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    have := ha (by omega : i.1 - 1 < l) i.2 (by omega); omega
  have hdisjR : Disjoint eqAB eqBAR := Finset.disjoint_left.mpr fun i h1 h2 ↦ by
    simp only [eqAB, eqBAR, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    have := hb i.2 h2.1 (Nat.lt_add_one i.1); omega
  have hcardBA : eqBAS.card = eqBAR.card := Finset.card_bij (fun i _ ↦ ⟨i.1 - 1, by omega⟩)
    (fun i hi ↦ by
      simp only [eqBAS, eqBAR, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact ⟨by omega, by simpa [Nat.sub_add_cancel hi.1] using hi.2⟩)
    (fun i₁ hi₁ i₂ hi₂ heq ↦ by
      simp only [eqBAS, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
      ext; have := congrArg Fin.val heq; dsimp at this; omega)
    (fun j hj ↦ by
      simp only [eqBAR, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact ⟨⟨j.1 + 1, hj.1⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; exact hj.2⟩, by ext; rfl⟩)
  have hS : (Finset.univ.filter fun i : Fin l ↦ a i.1 < b i.1 + c ∧
      ∀ _ : 0 < i.1, b i.1 + c < a (i.1 - 1)) = Finset.univ \ (eqAB ∪ eqBAS) := by
    ext i; simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, Finset.mem_filter,
      true_and, eqAB, eqBAS]; have := hab i.1 i.2
    refine ⟨fun ⟨ha', hb'⟩ ↦ ?_, fun hn ↦ ⟨by omega, fun hp ↦ ?_⟩⟩
    · rintro (heq | ⟨hp, heq⟩) <;> [omega; exact absurd heq (ne_of_lt (hb' hp))]
    · have := hba (i.1 - 1) (by omega); rw [Nat.sub_add_cancel hp] at this; omega
  have hR : (Finset.univ.filter fun i : Fin l ↦ a i.1 < b i.1 + c ∧
      ∀ _ : i.1 + 1 < l, b (i.1 + 1) + c < a i.1) = Finset.univ \ (eqAB ∪ eqBAR) := by
    ext i; simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, Finset.mem_filter,
      true_and, eqAB, eqBAR]; have := hab i.1 i.2
    refine ⟨fun ⟨ha', hb'⟩ ↦ ?_, fun hn ↦ ⟨by omega, fun hp ↦ ?_⟩⟩
    · rintro (heq | ⟨hp, heq⟩) <;> [omega; exact absurd heq (ne_of_lt (hb' hp))]
    · have := hba i.1 hp; omega
  rw [hS, hR, Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_union_of_disjoint hdisjS,
    Finset.card_union_of_disjoint hdisjR, hcardBA]
end Papers.arxiv_2404_04014
