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
public import TauCeti.Combinatorics.Young.Addable
public import TauCeti.Combinatorics.Young.Corner

/-!
# Ribbon Predicates, Corner Bridges, and Row-Length Diagram Constructors

Horizontal and vertical inner/outer ribbons, corner/addable-cell bridges, removable and addable
ribbons, and dual removable/addable corners for Florian Schreier-Aigner, *Growth diagram proofs for
the Littlewood identities*, `arXiv:2404.04014v1`
(`Littlewood_revisited.tex`, Section 2.2). All declarations in this
module rely only on standard Lean axioms.

## Main declarations

- Diagram constructors and finite-sum helper: `ofRowLensNat`, `rowLen_ofRowLensNat`,
  `colLen_zero_ofRowLensNat_le`, `sum_sub_of_le`.
- Ribbon predicates: `IsHorizInnerRibbon`, `IsVertInnerRibbon`, `IsHorizOuterRibbon`,
  `IsVertOuterRibbon`, and row/column length characterizations.
- Corner bridges: `isHorizAndVertInnerRibbon_iff_isCorner`,
  `isHorizAndVertOuterRibbon_iff_isAddable`.
- Joint ribbon/corner predicates: `IsRemovableRibbon`, `IsAddableRibbon`, `IsDualRemovableCorner`,
  `IsDualAddableCorner`.
-/

public section
open scoped BigOperators
namespace Papers.arxiv_2404_04014

/-! ### Row-Length Diagram Constructor and Ribbon Predicates -/

/-- Construct a `YoungDiagram` from an antitone row-length sequence vanishing from index `N`. -/
def ofRowLensNat (N : ℕ) (f : ℕ → ℕ) (_h0 : ∀ i, N ≤ i → f i = 0)
    (hf : Antitone f) : YoungDiagram :=
  YoungDiagram.ofRowLensFin (fun i : Fin N ↦ f i) (hf.comp_monotone Fin.val_strictMono.monotone)

/-- Row lengths of `ofRowLensNat N f h0 hf` agree pointwise with `f`. -/
@[simp] theorem rowLen_ofRowLensNat (N : ℕ) (f : ℕ → ℕ) (h0 : ∀ i, N ≤ i → f i = 0)
    (hf : Antitone f) (i : ℕ) : (ofRowLensNat N f h0 hf).rowLen i = f i := by
  rw [ofRowLensNat]; by_cases hi : i < N
  · exact YoungDiagram.rowLen_ofRowLensFin _ _ ⟨i, hi⟩
  · rw [YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (not_lt.mp hi), h0 i (not_lt.mp hi)]

/-- The height (`colLen 0`) of `ofRowLensNat N f h0 hf` is at most `N`. -/
theorem colLen_zero_ofRowLensNat_le (N : ℕ) (f : ℕ → ℕ) (h0 : ∀ i, N ≤ i → f i = 0)
    (hf : Antitone f) : (ofRowLensNat N f h0 hf).colLen 0 ≤ N :=
  YoungDiagram.colLen_zero_ofRowLensFin_le _ _

private theorem mem_rowRibbon_iff {r c len i j : ℕ} :
    (i, j) ∈ (Finset.Ico c (c + len + 1)).image (fun x ↦ (r, x)) ↔
      i = r ∧ c ≤ j ∧ j < c + len + 1 := by
  simp only [Finset.mem_image, Finset.mem_Ico, Prod.mk.injEq]
  exact ⟨by rintro ⟨x, h, rfl, rfl⟩; exact ⟨rfl, h⟩, fun h ↦ ⟨j, h.2, h.1.symm, rfl⟩⟩

private theorem mem_colRibbon_iff {r c len i j : ℕ} :
    (i, j) ∈ (Finset.Ico r (r + len + 1)).image (fun x ↦ (x, c)) ↔
      j = c ∧ r ≤ i ∧ i < r + len + 1 := by
  simp only [Finset.mem_image, Finset.mem_Ico, Prod.mk.injEq]
  exact ⟨by rintro ⟨x, h, rfl, rfl⟩; exact ⟨rfl, h⟩, fun h ↦ ⟨i, h.2, rfl, h.1.symm⟩⟩

private theorem sdiff_transpose_cells (μ ν : YoungDiagram) :
    (μ.transpose.cells \ ν.transpose.cells) = (μ.cells \ ν.cells).image Prod.swap := by
  ext ⟨i, j⟩; simp only [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_transpose,
    Finset.mem_image, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
  exact ⟨fun h ↦ ⟨j, i, h, rfl, rfl⟩, by rintro ⟨a, b, h, rfl, rfl⟩; exact h⟩

/-- Finite sum of pointwise natural-number differences `f x - g x` when `g ≤ f` on `s`. -/
theorem sum_sub_of_le {ι : Type*} (s : Finset ι) {f g : ι → ℕ}
    (h : ∀ x ∈ s, g x ≤ f x) : ∑ x ∈ s, (f x - g x) = ∑ x ∈ s, f x - ∑ x ∈ s, g x := by
  have hadd : ∑ x ∈ s, (f x - g x) + ∑ x ∈ s, g x = ∑ x ∈ s, f x := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun x hx ↦ Nat.sub_add_cancel (h x hx)
  omega

/-- Horizontal inner ribbon of `lam`: nonempty single-row skew shape `lam / μ` (`μ ≺ lam`). -/
def IsHorizInnerRibbon (lam : YoungDiagram) (R : Finset (ℕ × ℕ)) : Prop :=
  ∃ μ : YoungDiagram, lam.InterlacedBy μ ∧ lam.cells \ μ.cells = R ∧
    ∃ r c len : ℕ, R = (Finset.Ico c (c + len + 1)).image (fun j ↦ (r, j))
theorem isHorizInnerRibbon_def (lam : YoungDiagram) (R : Finset (ℕ × ℕ)) :
    IsHorizInnerRibbon lam R = (∃ μ : YoungDiagram, lam.InterlacedBy μ ∧ lam.cells \ μ.cells = R ∧
      ∃ r c len : ℕ, R = (Finset.Ico c (c + len + 1)).image (fun j ↦ (r, j))) := by rfl

/-- Vertical inner ribbon of `lam`: nonempty single-column skew shape `lam / μ` (`μ ≺' lam`). -/
def IsVertInnerRibbon (lam : YoungDiagram) (R : Finset (ℕ × ℕ)) : Prop :=
  ∃ μ : YoungDiagram, lam.IsVerticalStrip μ ∧ lam.cells \ μ.cells = R ∧
    ∃ r c len : ℕ, R = (Finset.Ico r (r + len + 1)).image (fun i ↦ (i, c))
theorem isVertInnerRibbon_def (lam : YoungDiagram) (R : Finset (ℕ × ℕ)) :
    IsVertInnerRibbon lam R = (∃ μ : YoungDiagram, lam.IsVerticalStrip μ ∧
      lam.cells \ μ.cells = R ∧
      ∃ r c len : ℕ, R = (Finset.Ico r (r + len + 1)).image (fun i ↦ (i, c))) := by rfl

/-- Horizontal outer ribbon of `lam`: nonempty single-row skew shape `ν / lam` (`lam ≺ ν`). -/
def IsHorizOuterRibbon (lam : YoungDiagram) (S : Finset (ℕ × ℕ)) : Prop :=
  ∃ ν : YoungDiagram, ν.InterlacedBy lam ∧ ν.cells \ lam.cells = S ∧
    ∃ r c len : ℕ, S = (Finset.Ico c (c + len + 1)).image (fun j ↦ (r, j))
theorem isHorizOuterRibbon_def (lam : YoungDiagram) (S : Finset (ℕ × ℕ)) :
    IsHorizOuterRibbon lam S = (∃ ν : YoungDiagram, ν.InterlacedBy lam ∧ ν.cells \ lam.cells = S ∧
      ∃ r c len : ℕ, S = (Finset.Ico c (c + len + 1)).image (fun j ↦ (r, j))) := by rfl

/-- Vertical outer ribbon of `lam`: nonempty single-column skew shape `ν / lam` (`lam ≺' ν`). -/
def IsVertOuterRibbon (lam : YoungDiagram) (S : Finset (ℕ × ℕ)) : Prop :=
  ∃ ν : YoungDiagram, ν.IsVerticalStrip lam ∧ ν.cells \ lam.cells = S ∧
    ∃ r c len : ℕ, S = (Finset.Ico r (r + len + 1)).image (fun i ↦ (i, c))
theorem isVertOuterRibbon_def (lam : YoungDiagram) (S : Finset (ℕ × ℕ)) :
    IsVertOuterRibbon lam S = (∃ ν : YoungDiagram, ν.IsVerticalStrip lam ∧
      ν.cells \ lam.cells = S ∧
      ∃ r c len : ℕ, S = (Finset.Ico r (r + len + 1)).image (fun i ↦ (i, c))) := by rfl

private theorem rowRibbon_mem_endpoints {μ ν : YoungDiagram} {r c len : ℕ}
    (hs : μ.cells \ ν.cells = (Finset.Ico c (c + len + 1)).image (fun j ↦ (r, j))) :
    ∀ i j, (j < μ.rowLen i ∧ ν.rowLen i ≤ j) ↔ i = r ∧ c ≤ j ∧ j < c + len + 1 := fun i j ↦ by
  simpa only [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen, not_lt,
    mem_rowRibbon_iff] using Finset.ext_iff.mp hs (i, j)

/-- Row-length characterization of horizontal inner ribbons. -/
@[simp, grind =] theorem isHorizInnerRibbon_iff_rowLen {lam : YoungDiagram}
    {R : Finset (ℕ × ℕ)} : IsHorizInnerRibbon lam R ↔
      ∃ r c len : ℕ, R = (Finset.Ico c (c + len + 1)).image (fun j ↦ (r, j)) ∧
        lam.rowLen (r + 1) ≤ c ∧ c + len + 1 = lam.rowLen r := by
  rw [isHorizInnerRibbon_def]; refine ⟨?_, ?_⟩
  · rintro ⟨μ, hμ, hs, r, c, len, rfl⟩; have hm := rowRibbon_mem_endpoints hs
    have := (hm r c).mpr ⟨rfl, le_rfl, by omega⟩; have := (hm r (c + len)).mpr ⟨rfl, by omega⟩
    have hμr : μ.rowLen r = c := by have := (hm r (μ.rowLen r)).mp ⟨by omega, le_rfl⟩; omega
    have hlr : c + len + 1 = lam.rowLen r := by
      have := (hm r (lam.rowLen r - 1)).mp ⟨by omega, by omega⟩; omega
    exact ⟨r, c, len, rfl, hμr ▸ hμ.rowLen_succ_le r, hlr⟩
  · rintro ⟨r, c, len, rfl, hle, heq⟩
    let f : ℕ → ℕ := fun i ↦ if i = r then c else lam.rowLen i
    have h0 : ∀ i, lam.colLen 0 ≤ i → f i = 0 := fun i hi ↦ by
      have hz := YoungDiagram.rowLen_eq_zero_of_colLen_le hi
      dsimp [f]; split_ifs with hir; · subst hir; omega
      · exact hz
    have hf : Antitone f := antitone_nat_of_succ_le fun i ↦ by
      dsimp [f]; have := lam.rowLen_anti i (i + 1) (by omega); split_ifs <;> subst_vars <;> omega
    refine ⟨ofRowLensNat (lam.colLen 0) f h0 hf, YoungDiagram.interlacedBy_iff.mpr fun i ↦ ?_,
      ?_, r, c, len, rfl⟩
    · simp only [rowLen_ofRowLensNat, f]; have ha := lam.rowLen_anti i (i + 1) (by omega)
      split_ifs <;> subst_vars <;> omega
    · ext ⟨i, j⟩; simp only [Finset.mem_sdiff, YoungDiagram.mem_cells,
        YoungDiagram.mem_iff_lt_rowLen, rowLen_ofRowLensNat, f, not_lt, mem_rowRibbon_iff]
      by_cases hi : i = r
      · subst hi; simp; omega
      · simp [hi]

/-- Row-length characterization of horizontal outer ribbons. -/
@[simp, grind =] theorem isHorizOuterRibbon_iff_rowLen {lam : YoungDiagram}
    {S : Finset (ℕ × ℕ)} : IsHorizOuterRibbon lam S ↔
      ∃ r c len : ℕ, S = (Finset.Ico c (c + len + 1)).image (fun j ↦ (r, j)) ∧
        c = lam.rowLen r ∧ ∀ r', r = r' + 1 → c + len + 1 ≤ lam.rowLen r' := by
  rw [isHorizOuterRibbon_def]; refine ⟨?_, ?_⟩
  · rintro ⟨ν, hν, hs, r, c, len, rfl⟩; have hm := rowRibbon_mem_endpoints hs
    have := (hm r c).mpr ⟨rfl, le_rfl, by omega⟩; have := (hm r (c + len)).mpr ⟨rfl, by omega⟩
    have hlr : c = lam.rowLen r := by have := (hm r (lam.rowLen r)).mp ⟨by omega, le_rfl⟩; omega
    have hνr : ν.rowLen r = c + len + 1 := by
      have := (hm r (ν.rowLen r - 1)).mp ⟨by omega, by omega⟩; omega
    exact ⟨r, c, len, rfl, hlr, fun r' hr' ↦ by subst hr'; rw [← hνr]; exact hν.rowLen_succ_le _⟩
  · rintro ⟨r, c, len, rfl, rfl, hprev⟩
    let f : ℕ → ℕ := fun i ↦ if i = r then lam.rowLen r + len + 1 else lam.rowLen i
    have h0 : ∀ i, max (lam.colLen 0) (r + 1) ≤ i → f i = 0 := fun i hi ↦ by
      dsimp [f]; rw [ite_eq_right_iff.mpr (by omega)]
      exact YoungDiagram.rowLen_eq_zero_of_colLen_le (le_trans (le_max_left _ _) hi)
    have hf : Antitone f := antitone_nat_of_succ_le fun i ↦ by
      dsimp [f]; have ha := lam.rowLen_anti i (i + 1) (by omega)
      split_ifs with h1 hi1 hi2
      · omega
      · exact hprev i h1.symm
      · subst hi2; omega
      · exact ha
    refine ⟨ofRowLensNat _ f h0 hf, YoungDiagram.interlacedBy_iff.mpr fun i ↦ ?_,
      ?_, r, lam.rowLen r, len, rfl⟩
    · simp only [rowLen_ofRowLensNat, f]; have ha := lam.rowLen_anti i (i + 1) (by omega)
      split_ifs with h1 hi1 hi2
      · omega
      · exact ⟨hprev i h1.symm, le_rfl⟩
      · subst hi2; exact ⟨ha, by omega⟩
      · exact ⟨ha, le_rfl⟩
    · ext ⟨i, j⟩; simp only [Finset.mem_sdiff, YoungDiagram.mem_cells,
        YoungDiagram.mem_iff_lt_rowLen, rowLen_ofRowLensNat, f, not_lt, mem_rowRibbon_iff]
      by_cases hi : i = r
      · subst hi; simp; omega
      · simp [hi]

private theorem image_swap_swap (s : Finset (ℕ × ℕ)) :
    (s.image Prod.swap).image Prod.swap = s := by
  rw [Finset.image_image]; simp

theorem isVertInnerRibbon_iff_transpose {lam : YoungDiagram} {R : Finset (ℕ × ℕ)} :
    IsVertInnerRibbon lam R ↔ IsHorizInnerRibbon lam.transpose (R.image Prod.swap) := by
  rw [isVertInnerRibbon_def, isHorizInnerRibbon_def]; refine ⟨?_, ?_⟩
  · rintro ⟨μ, hμ, hs, r, c, len, rfl⟩
    exact ⟨μ.transpose, YoungDiagram.isVerticalStrip_iff_interlacedBy_transpose.mp hμ,
      by rw [sdiff_transpose_cells, hs], c, r, len, by rw [Finset.image_image]; rfl⟩
  · rintro ⟨μ, hμ, hs, c, r, len, hsw⟩
    have htr := sdiff_transpose_cells lam μ.transpose; rw [YoungDiagram.transpose_transpose] at htr
    refine ⟨μ.transpose, by rwa [YoungDiagram.isVerticalStrip_iff_interlacedBy_transpose,
        YoungDiagram.transpose_transpose], ?_, r, c, len, ?_⟩
    · rw [← image_swap_swap (lam.cells \ μ.transpose.cells), ← htr, hs, image_swap_swap]
    · rw [← image_swap_swap R, hsw, Finset.image_image]; rfl

@[simp, grind =] theorem isVertInnerRibbon_iff_colLen {lam : YoungDiagram}
    {R : Finset (ℕ × ℕ)} : IsVertInnerRibbon lam R ↔
      ∃ r c len : ℕ, R = (Finset.Ico r (r + len + 1)).image (fun i ↦ (i, c)) ∧
        lam.colLen (c + 1) ≤ r ∧ r + len + 1 = lam.colLen c := by
  rw [isVertInnerRibbon_iff_transpose, isHorizInnerRibbon_iff_rowLen]; refine ⟨?_, ?_⟩
  · rintro ⟨c, r, len, hsw, h1, h2⟩
    refine ⟨r, c, len, ?_, by simpa [YoungDiagram.rowLen_transpose] using h1,
      by simpa [YoungDiagram.rowLen_transpose] using h2⟩
    rw [← image_swap_swap R, hsw, Finset.image_image]; rfl
  · rintro ⟨r, c, len, rfl, h1, h2⟩
    exact ⟨c, r, len, by rw [Finset.image_image]; rfl,
      by simpa [YoungDiagram.rowLen_transpose] using h1,
      by simpa [YoungDiagram.rowLen_transpose] using h2⟩

theorem isVertOuterRibbon_iff_transpose {lam : YoungDiagram} {S : Finset (ℕ × ℕ)} :
    IsVertOuterRibbon lam S ↔ IsHorizOuterRibbon lam.transpose (S.image Prod.swap) := by
  rw [isVertOuterRibbon_def, isHorizOuterRibbon_def]; refine ⟨?_, ?_⟩
  · rintro ⟨ν, hν, hs, r, c, len, rfl⟩
    exact ⟨ν.transpose, YoungDiagram.isVerticalStrip_iff_interlacedBy_transpose.mp hν,
      by rw [sdiff_transpose_cells, hs], c, r, len, by rw [Finset.image_image]; rfl⟩
  · rintro ⟨ν, hν, hs, c, r, len, hsw⟩
    have htr := sdiff_transpose_cells ν.transpose lam; rw [YoungDiagram.transpose_transpose] at htr
    refine ⟨ν.transpose, by rwa [YoungDiagram.isVerticalStrip_iff_interlacedBy_transpose,
        YoungDiagram.transpose_transpose], ?_, r, c, len, ?_⟩
    · rw [← image_swap_swap (ν.transpose.cells \ lam.cells), ← htr, hs, image_swap_swap]
    · rw [← image_swap_swap S, hsw, Finset.image_image]; rfl

@[simp, grind =] theorem isVertOuterRibbon_iff_colLen {lam : YoungDiagram}
    {S : Finset (ℕ × ℕ)} : IsVertOuterRibbon lam S ↔
      ∃ r c len : ℕ, S = (Finset.Ico r (r + len + 1)).image (fun i ↦ (i, c)) ∧
        r = lam.colLen c ∧ ∀ c', c = c' + 1 → r + len + 1 ≤ lam.colLen c' := by
  rw [isVertOuterRibbon_iff_transpose, isHorizOuterRibbon_iff_rowLen]; refine ⟨?_, ?_⟩
  · rintro ⟨c, r, len, hsw, h1, h2⟩
    refine ⟨r, c, len, ?_, by simpa [YoungDiagram.rowLen_transpose] using h1,
      fun c' hc' ↦ by simpa [YoungDiagram.rowLen_transpose] using h2 c' hc'⟩
    rw [← image_swap_swap S, hsw, Finset.image_image]; rfl
  · rintro ⟨r, c, len, rfl, h1, h2⟩
    exact ⟨c, r, len, by rw [Finset.image_image]; rfl,
      by simpa [YoungDiagram.rowLen_transpose] using h1,
      fun c' hc' ↦ by simpa [YoungDiagram.rowLen_transpose] using h2 c' hc'⟩

/-! ### Corner Bridges and Removable/Addable Ribbons -/

private theorem eq_singleton_of_row_col {R : Finset (ℕ × ℕ)} {p : ℕ × ℕ} (hp : p ∈ R)
    (hr : ∀ q ∈ R, q.1 = p.1) (hc : ∀ q ∈ R, q.2 = p.2) : R = {p} :=
  Finset.ext fun q ↦ ⟨fun h ↦ Finset.mem_singleton.mpr (Prod.ext (hr q h) (hc q h)),
    fun h ↦ by simpa [Finset.mem_singleton.mp h] using hp⟩

private theorem rowRibbon_eq_singleton_iff {r c len a b : ℕ} :
    (Finset.Ico c (c + len + 1)).image (fun j ↦ (r, j)) = {(a, b)} ↔
      r = a ∧ c = b ∧ len = 0 := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl, rfl⟩; simp⟩
  have hc : ((Finset.Ico c (c + len + 1)).image (fun j ↦ (r, j))).card = 1 :=
    h ▸ Finset.card_singleton _
  rw [Finset.card_image_of_injective _ fun _ _ h' ↦ (Prod.mk.inj h').2, Nat.card_Ico] at hc
  have hm := h ▸ mem_rowRibbon_iff.mpr ⟨rfl, le_rfl, by omega⟩
  rw [Finset.mem_singleton, Prod.mk.injEq] at hm; exact ⟨hm.1, hm.2, by omega⟩

theorem isHorizInnerRibbon_singleton_iff {lam : YoungDiagram} {p : ℕ × ℕ} :
    IsHorizInnerRibbon lam {p} ↔ lam.IsCorner p := by
  rcases p with ⟨r, c⟩; rw [isHorizInnerRibbon_iff_rowLen, YoungDiagram.isCorner_def]
  simp only [YoungDiagram.mem_iff_lt_rowLen, not_lt, eq_comm (a := {(r, c)}),
    rowRibbon_eq_singleton_iff]
  exact ⟨by rintro ⟨_, _, _, ⟨rfl, rfl, rfl⟩, h1, h2⟩; omega,
    fun ⟨h1, h2, h3⟩ ↦ ⟨r, c, 0, ⟨rfl, rfl, rfl⟩, h3, by omega⟩⟩

theorem isVertInnerRibbon_singleton_iff {lam : YoungDiagram} {p : ℕ × ℕ} :
    IsVertInnerRibbon lam {p} ↔ lam.IsCorner p := by
  rw [isVertInnerRibbon_iff_transpose, Finset.image_singleton,
    isHorizInnerRibbon_singleton_iff, YoungDiagram.isCorner_transpose, Prod.swap_swap]

theorem isHorizAndVertInnerRibbon_singleton_iff {lam : YoungDiagram}
    {c : ℕ × ℕ} : IsHorizInnerRibbon lam {c} ∧ IsVertInnerRibbon lam {c} ↔ lam.IsCorner c := by
  rw [isHorizInnerRibbon_singleton_iff, isVertInnerRibbon_singleton_iff, and_self]

theorem isHorizAndVertInnerRibbon_iff_isCorner {lam : YoungDiagram} {R : Finset (ℕ × ℕ)} :
    IsHorizInnerRibbon lam R ∧ IsVertInnerRibbon lam R ↔ ∃ c, lam.IsCorner c ∧ R = {c} := by
  refine ⟨fun ⟨hh, hv⟩ ↦ ?_, ?_⟩
  · obtain ⟨r₁, c₁, _, hR₁, _, _⟩ := isHorizInnerRibbon_iff_rowLen.mp hh
    obtain ⟨_, _, _, hR₂, _, _⟩ := isVertInnerRibbon_iff_colLen.mp hv
    have hm : (r₁, c₁) ∈ R := by rw [hR₁, mem_rowRibbon_iff]; exact ⟨rfl, le_rfl, by omega⟩
    have hsub := eq_singleton_of_row_col hm (fun q h ↦ (mem_rowRibbon_iff.mp (hR₁ ▸ h)).1)
      (fun q h ↦ (mem_colRibbon_iff.mp (hR₂ ▸ h)).1.trans (mem_colRibbon_iff.mp (hR₂ ▸ hm)).1.symm)
    exact ⟨(r₁, c₁), isHorizInnerRibbon_singleton_iff.mp (hsub ▸ hh), hsub⟩
  · rintro ⟨c, hc, rfl⟩; rw [isHorizAndVertInnerRibbon_singleton_iff]; exact hc

theorem isHorizOuterRibbon_singleton_iff {lam : YoungDiagram} {p : ℕ × ℕ} :
    IsHorizOuterRibbon lam {p} ↔ lam.IsAddable p := by
  rcases p with ⟨r, c⟩; rw [isHorizOuterRibbon_iff_rowLen, YoungDiagram.isAddable_iff_rowLen]
  simp only [eq_comm (a := {(r, c)}), rowRibbon_eq_singleton_iff]
  exact ⟨by rintro ⟨_, _, _, ⟨rfl, rfl, rfl⟩, hc, hp⟩; exact ⟨hc, hp⟩,
    fun ⟨hc, hp⟩ ↦ ⟨r, c, 0, ⟨rfl, rfl, rfl⟩, hc, hp⟩⟩

theorem isVertOuterRibbon_singleton_iff {lam : YoungDiagram} {p : ℕ × ℕ} :
    IsVertOuterRibbon lam {p} ↔ lam.IsAddable p := by
  rw [isVertOuterRibbon_iff_transpose, Finset.image_singleton,
    isHorizOuterRibbon_singleton_iff, YoungDiagram.isAddable_transpose, Prod.swap_swap]

theorem isHorizAndVertOuterRibbon_singleton_iff {lam : YoungDiagram}
    {c : ℕ × ℕ} : IsHorizOuterRibbon lam {c} ∧ IsVertOuterRibbon lam {c} ↔ lam.IsAddable c := by
  rw [isHorizOuterRibbon_singleton_iff, isVertOuterRibbon_singleton_iff, and_self]

theorem isHorizAndVertOuterRibbon_iff_isAddable {lam : YoungDiagram} {S : Finset (ℕ × ℕ)} :
    IsHorizOuterRibbon lam S ∧ IsVertOuterRibbon lam S ↔ ∃ c, lam.IsAddable c ∧ S = {c} := by
  refine ⟨fun ⟨hh, hv⟩ ↦ ?_, ?_⟩
  · obtain ⟨r₁, c₁, _, hS₁, _, _⟩ := isHorizOuterRibbon_iff_rowLen.mp hh
    obtain ⟨_, _, _, hS₂, _, _⟩ := isVertOuterRibbon_iff_colLen.mp hv
    have hm : (r₁, c₁) ∈ S := by rw [hS₁, mem_rowRibbon_iff]; exact ⟨rfl, le_rfl, by omega⟩
    have hsub := eq_singleton_of_row_col hm (fun q h ↦ (mem_rowRibbon_iff.mp (hS₁ ▸ h)).1)
      (fun q h ↦ (mem_colRibbon_iff.mp (hS₂ ▸ h)).1.trans (mem_colRibbon_iff.mp (hS₂ ▸ hm)).1.symm)
    exact ⟨(r₁, c₁), isHorizOuterRibbon_singleton_iff.mp (hsub ▸ hh), hsub⟩
  · rintro ⟨c, hc, rfl⟩; rw [isHorizAndVertOuterRibbon_singleton_iff]; exact hc

/-- Removable horizontal inner ribbon of `lam ⊓ rho` with respect to `(lam, rho)`. -/
def IsRemovableRibbon (lam rho : YoungDiagram) (R : Finset (ℕ × ℕ)) : Prop :=
  IsHorizInnerRibbon (lam ⊓ rho) R ∧ ∃ R₁ R₂ : Finset (ℕ × ℕ),
    IsHorizInnerRibbon lam R₁ ∧ IsHorizInnerRibbon rho R₂ ∧ R = R₁ ∩ R₂
theorem isRemovableRibbon_def (lam rho : YoungDiagram) (R : Finset (ℕ × ℕ)) :
    IsRemovableRibbon lam rho R = (IsHorizInnerRibbon (lam ⊓ rho) R ∧ ∃ R₁ R₂ : Finset (ℕ × ℕ),
      IsHorizInnerRibbon lam R₁ ∧ IsHorizInnerRibbon rho R₂ ∧ R = R₁ ∩ R₂) := by rfl

@[simp, grind =] theorem isRemovableRibbon_iff_rowLen {lam rho : YoungDiagram}
    {R : Finset (ℕ × ℕ)} : IsRemovableRibbon lam rho R ↔
      ∃ r c len : ℕ, R = (Finset.Ico c (c + len + 1)).image (fun j ↦ (r, j)) ∧
        max (lam.rowLen (r + 1)) (rho.rowLen (r + 1)) ≤ c ∧
        c + len + 1 = min (lam.rowLen r) (rho.rowLen r) := by
  rw [isRemovableRibbon_def]; refine ⟨?_, ?_⟩
  · rintro ⟨hinf, R₁, R₂, h₁, h₂, hcap⟩
    obtain ⟨r, c, len, hR, _, heq⟩ := isHorizInnerRibbon_iff_rowLen.mp hinf; rw [rowLen_inf] at heq
    obtain ⟨_, _, _, hR₁, hle₁, _⟩ := isHorizInnerRibbon_iff_rowLen.mp h₁
    obtain ⟨_, _, _, hR₂, hle₂, _⟩ := isHorizInnerRibbon_iff_rowLen.mp h₂
    have hm : (r, c) ∈ R₁ ∩ R₂ := by
      rw [← hcap, hR, mem_rowRibbon_iff]; exact ⟨rfl, le_rfl, by omega⟩
    rw [Finset.mem_inter, hR₁, hR₂, mem_rowRibbon_iff, mem_rowRibbon_iff] at hm
    rcases hm with ⟨⟨rfl, hc₁, _⟩, ⟨rfl, hc₂, _⟩⟩
    exact ⟨r, c, len, hR, max_le (le_trans hle₁ hc₁) (le_trans hle₂ hc₂), heq⟩
  · rintro ⟨r, c, len, rfl, hmax, hmin⟩; rw [max_le_iff] at hmax
    refine ⟨isHorizInnerRibbon_iff_rowLen.mpr ⟨r, c, len, rfl, by rw [rowLen_inf]; omega,
        by rw [rowLen_inf]; exact hmin⟩,
      (Finset.Ico c (c + (lam.rowLen r - c - 1) + 1)).image (r, ·),
      (Finset.Ico c (c + (rho.rowLen r - c - 1) + 1)).image (r, ·),
      isHorizInnerRibbon_iff_rowLen.mpr ⟨r, c, _, rfl, hmax.1, by omega⟩,
      isHorizInnerRibbon_iff_rowLen.mpr ⟨r, c, _, rfl, hmax.2, by omega⟩, ?_⟩
    ext ⟨i, j⟩; simp only [Finset.mem_inter, mem_rowRibbon_iff]; omega

theorem card_bounds_of_isRemovableRibbon {lam rho : YoungDiagram} {R : Finset (ℕ × ℕ)}
    (hR : IsRemovableRibbon lam rho R) : ∃ r : ℕ, (∀ p ∈ R, p.1 = r) ∧ 1 ≤ R.card ∧
      R.card ≤
        min (lam.rowLen r) (rho.rowLen r) - max (lam.rowLen (r + 1)) (rho.rowLen (r + 1)) := by
  obtain ⟨r, c, len, rfl, hmax, hmin⟩ := isRemovableRibbon_iff_rowLen.mp hR
  have hcard : ((Finset.Ico c (c + len + 1)).image (fun j ↦ (r, j))).card = len + 1 := by
    rw [Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2, Nat.card_Ico]; omega
  exact ⟨r, by rintro ⟨i, j⟩ h; exact (mem_rowRibbon_iff.mp h).1, by omega, by omega⟩

/-- Addable horizontal outer ribbon of `lam ⊔ rho` with respect to `(lam, rho)`. -/
def IsAddableRibbon (lam rho : YoungDiagram) (S : Finset (ℕ × ℕ)) : Prop :=
  IsHorizOuterRibbon (lam ⊔ rho) S ∧ ∃ S₁ S₂ : Finset (ℕ × ℕ),
    IsHorizOuterRibbon lam S₁ ∧ IsHorizOuterRibbon rho S₂ ∧ S = S₁ ∩ S₂
theorem isAddableRibbon_def (lam rho : YoungDiagram) (S : Finset (ℕ × ℕ)) :
    IsAddableRibbon lam rho S = (IsHorizOuterRibbon (lam ⊔ rho) S ∧ ∃ S₁ S₂ : Finset (ℕ × ℕ),
      IsHorizOuterRibbon lam S₁ ∧ IsHorizOuterRibbon rho S₂ ∧ S = S₁ ∩ S₂) := by rfl

@[simp, grind =] theorem isAddableRibbon_iff_rowLen {lam rho : YoungDiagram}
    {S : Finset (ℕ × ℕ)} : IsAddableRibbon lam rho S ↔
      ∃ r c len : ℕ, S = (Finset.Ico c (c + len + 1)).image (fun j ↦ (r, j)) ∧
        c = max (lam.rowLen r) (rho.rowLen r) ∧
        ∀ r', r = r' + 1 → c + len + 1 ≤ min (lam.rowLen r') (rho.rowLen r') := by
  rw [isAddableRibbon_def]; refine ⟨?_, ?_⟩
  · rintro ⟨hsup, S₁, S₂, h₁, h₂, hcap⟩
    obtain ⟨r, c, len, hS, hc, _⟩ := isHorizOuterRibbon_iff_rowLen.mp hsup; rw [rowLen_sup] at hc
    obtain ⟨_, _, _, hS₁, _, hp₁⟩ := isHorizOuterRibbon_iff_rowLen.mp h₁
    obtain ⟨_, _, _, hS₂, _, hp₂⟩ := isHorizOuterRibbon_iff_rowLen.mp h₂
    have hlast : (r, c + len) ∈ S₁ ∩ S₂ := by
      rw [← hcap, hS, mem_rowRibbon_iff]; exact ⟨rfl, by omega, by omega⟩
    rw [Finset.mem_inter, hS₁, hS₂, mem_rowRibbon_iff, mem_rowRibbon_iff] at hlast
    rcases hlast with ⟨⟨rfl, _, hlt₁⟩, ⟨rfl, _, hlt₂⟩⟩
    exact ⟨r, c, len, hS, hc, fun r' hr' ↦ le_min (by have := hp₁ r' hr'; omega)
      (by have := hp₂ r' hr'; omega)⟩
  · rintro ⟨r, c, len, rfl, hc, hprev⟩
    have hc₁ : lam.rowLen r ≤ c := hc ▸ le_max_left _ _
    have hc₂ : rho.rowLen r ≤ c := hc ▸ le_max_right _ _
    refine ⟨isHorizOuterRibbon_iff_rowLen.mpr ⟨r, c, len, rfl, by rw [rowLen_sup, hc],
        fun r' hr' ↦ by rw [rowLen_sup]; exact le_trans (hprev r' hr') (by omega)⟩,
      (Finset.Ico (lam.rowLen r) (lam.rowLen r + (c - lam.rowLen r + len) + 1)).image (r, ·),
      (Finset.Ico (rho.rowLen r) (rho.rowLen r + (c - rho.rowLen r + len) + 1)).image (r, ·),
      isHorizOuterRibbon_iff_rowLen.mpr ⟨r, _, _, rfl, rfl, fun r' hr' ↦ by
        have := le_trans (hprev r' hr') (min_le_left _ _); omega⟩,
      isHorizOuterRibbon_iff_rowLen.mpr ⟨r, _, _, rfl, rfl, fun r' hr' ↦ by
        have := le_trans (hprev r' hr') (min_le_right _ _); omega⟩, ?_⟩
    ext ⟨i, j⟩; simp only [Finset.mem_inter, mem_rowRibbon_iff]; omega

/-- Dual removable inner corner of `lam ⊓ rho` with respect to `(lam, rho)`. -/
def IsDualRemovableCorner (lam rho : YoungDiagram) (c : ℕ × ℕ) : Prop :=
  (lam ⊓ rho).IsCorner c ∧ ∃ R₁ R₂ : Finset (ℕ × ℕ),
    IsHorizInnerRibbon lam R₁ ∧ IsVertInnerRibbon rho R₂ ∧ {c} = R₁ ∩ R₂
theorem isDualRemovableCorner_def (lam rho : YoungDiagram) (c : ℕ × ℕ) :
    IsDualRemovableCorner lam rho c = ((lam ⊓ rho).IsCorner c ∧ ∃ R₁ R₂ : Finset (ℕ × ℕ),
      IsHorizInnerRibbon lam R₁ ∧ IsVertInnerRibbon rho R₂ ∧ {c} = R₁ ∩ R₂) := by rfl

@[simp, grind =] theorem isDualRemovableCorner_iff_rowLen {lam rho : YoungDiagram}
    {p : ℕ × ℕ} : IsDualRemovableCorner lam rho p ↔
      rho.rowLen p.1 ≤ lam.rowLen p.1 ∧ lam.rowLen (p.1 + 1) < rho.rowLen p.1 ∧
        p.2 + 1 = rho.rowLen p.1 := by
  rcases p with ⟨r, j⟩; rw [isDualRemovableCorner_def, YoungDiagram.isCorner_def]
  simp only [YoungDiagram.mem_iff_lt_rowLen, rowLen_inf, not_lt]; refine ⟨?_, ?_⟩
  · rintro ⟨⟨_, _, _⟩, R₁, R₂, h₁, h₂, hcap⟩
    obtain ⟨_, _, _, hR₁, _, _⟩ := isHorizInnerRibbon_iff_rowLen.mp h₁
    obtain ⟨_, _, _, hR₂, _, _⟩ := isVertInnerRibbon_iff_colLen.mp h₂
    have hm : (r, j) ∈ R₁ ∩ R₂ := hcap ▸ Finset.mem_singleton_self _
    rw [Finset.mem_inter, hR₁, hR₂, mem_rowRibbon_iff, mem_colRibbon_iff] at hm
    rcases hm with ⟨⟨rfl, _, _⟩, ⟨rfl, _, _⟩⟩
    have hmρ : (r, j) ∈ rho := YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
    have hnρ : (r, j + 1) ∉ rho := by rw [YoungDiagram.mem_iff_lt_colLen]; omega
    rw [YoungDiagram.mem_iff_lt_rowLen] at hmρ hnρ; omega
  · rintro ⟨hle, hlt, hj⟩
    have hnot : rho.colLen (j + 1) ≤ r := by
      rw [← not_lt, ← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen]; omega
    have hmem : r < rho.colLen j := by
      rw [← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen]; omega
    refine ⟨⟨by omega, by omega, by omega⟩,
      (Finset.Ico j (j + (lam.rowLen r - j - 1) + 1)).image (r, ·),
      (Finset.Ico r (r + (rho.colLen j - r - 1) + 1)).image (·, j),
      isHorizInnerRibbon_iff_rowLen.mpr ⟨r, j, _, rfl, by omega, by omega⟩,
      isVertInnerRibbon_iff_colLen.mpr ⟨r, j, _, rfl, hnot, by omega⟩, ?_⟩
    ext ⟨a, b⟩; simp only [Finset.mem_singleton, Prod.mk.injEq, Finset.mem_inter,
      mem_rowRibbon_iff, mem_colRibbon_iff]; omega

/-- Dual addable outer corner of `lam ⊔ rho` with respect to `(lam, rho)`. -/
def IsDualAddableCorner (lam rho : YoungDiagram) (c : ℕ × ℕ) : Prop :=
  (lam ⊔ rho).IsAddable c ∧ ∃ S₁ S₂ : Finset (ℕ × ℕ),
    IsVertOuterRibbon lam S₁ ∧ IsHorizOuterRibbon rho S₂ ∧ {c} = S₁ ∩ S₂
theorem isDualAddableCorner_def (lam rho : YoungDiagram) (c : ℕ × ℕ) :
    IsDualAddableCorner lam rho c = ((lam ⊔ rho).IsAddable c ∧ ∃ S₁ S₂ : Finset (ℕ × ℕ),
      IsVertOuterRibbon lam S₁ ∧ IsHorizOuterRibbon rho S₂ ∧ {c} = S₁ ∩ S₂) := by rfl

@[simp, grind =] theorem isDualAddableCorner_iff_rowLen {lam rho : YoungDiagram}
    {p : ℕ × ℕ} : IsDualAddableCorner lam rho p ↔
      p.2 = lam.rowLen p.1 ∧ rho.rowLen p.1 ≤ lam.rowLen p.1 ∧
        ∀ r', p.1 = r' + 1 → lam.rowLen p.1 < rho.rowLen r' := by
  rcases p with ⟨r, j⟩; rw [isDualAddableCorner_def, YoungDiagram.isAddable_iff_rowLen]
  simp only [rowLen_sup]; refine ⟨?_, ?_⟩
  · rintro ⟨⟨hj, _⟩, S₁, S₂, h₁, h₂, hcap⟩
    obtain ⟨_, _, _, hS₁, _, hp₁⟩ := isVertOuterRibbon_iff_colLen.mp h₁
    obtain ⟨_, _, _, hS₂, _, hp₂⟩ := isHorizOuterRibbon_iff_rowLen.mp h₂
    have hm : (r, j) ∈ S₁ ∩ S₂ := hcap ▸ Finset.mem_singleton_self _
    rw [Finset.mem_inter, hS₁, hS₂, mem_colRibbon_iff, mem_rowRibbon_iff] at hm
    rcases hm with ⟨⟨rfl, _, hlt₁⟩, ⟨rfl, _, _⟩⟩
    have hj_le : j ≤ lam.rowLen r := by
      rcases j with _ | j'; · exact Nat.zero_le _
      have hm_lam : (r, j') ∈ lam :=
        YoungDiagram.mem_iff_lt_colLen.mpr (lt_of_lt_of_le hlt₁ (hp₁ j' rfl))
      rw [YoungDiagram.mem_iff_lt_rowLen] at hm_lam; omega
    exact ⟨by omega, by omega, fun r' hr' ↦ by have := hp₂ r' hr'; omega⟩
  · rintro ⟨rfl, hle, hprev⟩
    have hnot : lam.colLen (lam.rowLen r) ≤ r := by
      rw [← not_lt, ← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen]; omega
    refine ⟨⟨by omega, fun r' hr' ↦ lt_of_lt_of_le (hprev r' hr') (le_max_right _ _)⟩,
      (Finset.Ico (lam.colLen (lam.rowLen r))
        (lam.colLen (lam.rowLen r) + (r - lam.colLen (lam.rowLen r)) + 1)).image
        (·, lam.rowLen r),
      (Finset.Ico (rho.rowLen r) (rho.rowLen r + (lam.rowLen r - rho.rowLen r) + 1)).image (r, ·),
      isVertOuterRibbon_iff_colLen.mpr ⟨_, _, _, rfl, rfl, fun c' hc' ↦ ?_⟩,
      isHorizOuterRibbon_iff_rowLen.mpr ⟨_, _, _, rfl, rfl, fun r' hr' ↦ ?_⟩, ?_⟩
    · have hm_lam : (r, c') ∈ lam := YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
      rw [YoungDiagram.mem_iff_lt_colLen] at hm_lam; omega
    · have := hprev r' hr'; omega
    · ext ⟨a, b⟩; simp only [Finset.mem_singleton, Prod.mk.injEq, Finset.mem_inter,
        mem_colRibbon_iff, mem_rowRibbon_iff]; omega

end Papers.arxiv_2404_04014
