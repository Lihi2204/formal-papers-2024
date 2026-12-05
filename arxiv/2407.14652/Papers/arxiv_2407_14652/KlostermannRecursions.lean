module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aritra Bhattacharya, "The monomial
   expansion formula for Hall-Littlewood $P$-polynomials", arXiv:2407.14652,
   https://arxiv.org/abs/2407.14652. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Papers.arxiv_2407_14652.Tableaux

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Macdonald's Formula Factors, Box-by-Box Product, and Klostermann Recursions

This module formalizes Macdonald's polynomial factors $\psi_T \in \mathbb{Z}[t]$ for semistandard
Young tableaux, their box-by-box and column-by-column product decompositions, and Klostermann's
two-column recursions (`arXiv:2407.14652`, §4.3--§4.5).

Working in `Polynomial ℤ` (where `Polynomial.X` represents the indeterminate $t$), we define
horizontal strips, part multiplicities $m_j(\mu)$, skew column lengths, the strip factor
$\psi_{\lambda/\mu}$, the Gelfand--Tsetlin flag of a `TauCeti.BoundedSSYT`, and the tableau factor
`psiBoundedSSYT` and filling factor `psiFilling`. We then prove the box-by-box formula
$\psi_T = \prod_{b \in \lambda} \psi_T(b)$, deduce the adjacent-column product decomposition
$\psi_T = \prod_{j=1}^{r-1} \psi_{C_{j+1} \otimes C_j}$, prove all cases of Klostermann's
recursions together with uniqueness by descent induction on `colSum`, and verify the three-variable
examples from the paper.

## Main declarations

* `Papers.arxiv_2407_14652.IsHorizontalStrip`, `partMult`, `skewColLen`, `psiStripSet`,
  `psiStrip`: horizontal strips $\lambda - \mu$, part multiplicities $m_j(\mu)$, skew column
  lengths, and Macdonald's horizontal-strip polynomial $\psi_{\lambda/\mu} \in \mathbb{Z}[t]$.
* `Papers.arxiv_2407_14652.gtShape`, `isHorizontalStrip_gtShape`, `psiStrip_gtShape_zero`,
  `psiBoundedSSYT`, `psiFilling`: Gelfand--Tsetlin flag shapes of a `BoundedSSYT`, horizontal-strip
  property of consecutive shapes, and Macdonald's polynomial $\psi_T$ on `BoundedSSYT` and on
  column-strict fillings.
* `Papers.arxiv_2407_14652.tableauLegCountLt`, `inTableauLegOrSelf`, `psiTableauBox`,
  `psiBoundedSSYT_eq_prod_box`: box-level leg counts and the box-by-box formula
  $\psi_T = \prod_{b \in \lambda} \psi_T(b)$.
* `Papers.arxiv_2407_14652.legCountLt`, `inLegOrSelf`, `psiBox`, `psiColPair`,
  `psiFilling_eq_prod_psiColPair`, `psiFilling_twoCol_eq_psiColPair`: column-pair box factors and
  the column-by-column factorization of `psiFilling`.
* `Papers.arxiv_2407_14652.psiFilling_eq_prod_twoCol`, `psiFilling_twoCol_of_not_ssyt`,
  `psiFilling_twoCol_hwCol`, `psiFilling_twoCol_rec`, `psiFilling_twoCol_unique`:
  Klostermann's product decomposition, two-column recursions, and uniqueness theorem.

## Source correspondence

Compiled source: `Klostermann_arxiv.tex` (`arXiv:2407.14652`):

* `\label{sec:Macformula}` (§4.3): `IsHorizontalStrip`, `partMult`, `skewColLen`, `psiStripSet`,
  `psiStrip`, `gtShape`, `isHorizontalStrip_gtShape`, `psiBoundedSSYT`, `psiFilling`.
* §4.4: `tableauLegCountLt`, `inTableauLegOrSelf`, `psiTableauBox`, `psiBoundedSSYT_eq_prod_box`,
  `legCountLt`, `inLegOrSelf`, `psiBox`, `psiColPair`, `psiFilling_eq_prod_psiColPair`.
* `\label{prop:klostermannrecs}`, `\label{eq:psiTproduct}` (§4.5): `psiFilling_eq_prod_twoCol`,
  `psiFilling_twoCol_of_not_ssyt`, `psiFilling_twoCol_hwCol`, `psiFilling_twoCol_rec`,
  `psiFilling_twoCol_unique`, `psiFilling_example_12_3`, `psiFilling_example_12_2`,
  `psiFilling_example_13_2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_14652

open TauCeti TauCeti.BraidGroup

/-! ### Horizontal strips, Gelfand--Tsetlin flags, and Macdonald's $\psi_T$ -/

section HorizontalStrips

variable {n : ℕ}

/-- Two nonnegative weights `lam, mu : Fin n → ℕ` form a horizontal strip `lam - mu` if
`mu i ≤ lam i` for all `i` and `lam (i + 1) ≤ mu i` for all `i < n - 1`
(interlacing $\lambda_1 \ge \mu_1 \ge \lambda_2 \ge \mu_2 \ge \dots$). -/
def IsHorizontalStrip (lam mu : Fin n → ℕ) : Prop :=
  (∀ i : Fin n, mu i ≤ lam i) ∧ ∀ i : Fin (n - 1), lam (strandSucc i) ≤ mu (strand i)

@[simp]
theorem isHorizontalStrip_iff (lam mu : Fin n → ℕ) :
    IsHorizontalStrip lam mu ↔
      (∀ i : Fin n, mu i ≤ lam i) ∧ ∀ i : Fin (n - 1), lam (strandSucc i) ≤ mu (strand i) :=
  Iff.rfl

private theorem antitone_of_strand_le {f : Fin n → ℕ}
    (h : ∀ i : Fin (n - 1), f (strandSucc i) ≤ f (strand i)) : Antitone f := by
  intro a b hab
  obtain ⟨d, hd⟩ : ∃ d : ℕ, b.1 - a.1 = d := ⟨_, rfl⟩
  induction d generalizing b with
  | zero => exact (Fin.ext (by have : a.1 ≤ b.1 := hab; omega) : a = b) ▸ le_rfl
  | succ d ih =>
    let j : Fin (n - 1) := ⟨b.1 - 1, by have := b.isLt; have : a.1 ≤ b.1 := hab; omega⟩
    have hb : strandSucc j = b := Fin.ext (by simp only [val_strandSucc, j]; omega)
    exact (hb ▸ h j).trans (ih (Fin.le_def.mpr (by simp only [val_strand, j]; omega))
      (by simp only [val_strand, j]; omega))

/-- The outer weight `lam` of a horizontal strip `lam - mu` is weakly decreasing. -/
theorem IsHorizontalStrip.antitone_left {lam mu : Fin n → ℕ} (h : IsHorizontalStrip lam mu) :
    Antitone lam :=
  antitone_of_strand_le fun i ↦ (h.2 i).trans (h.1 (strand i))

/-- The inner weight `mu` of a horizontal strip `lam - mu` is weakly decreasing. -/
theorem IsHorizontalStrip.antitone_right {lam mu : Fin n → ℕ} (h : IsHorizontalStrip lam mu) :
    Antitone mu :=
  antitone_of_strand_le fun i ↦ (h.1 (strandSucc i)).trans (h.2 i)

/-- Every weakly decreasing weight forms an empty horizontal strip over itself. -/
theorem isHorizontalStrip_self {lam : Fin n → ℕ} (hlam : Antitone lam) :
    IsHorizontalStrip lam lam :=
  ⟨fun _ ↦ le_rfl, fun i ↦ hlam (Fin.le_def.mpr (by simp [val_strand, val_strandSucc]))⟩

/-- Multiplicity $m_j(\mu) = \#\{i \in [n] \mid \mu_i = j\}$ of a part size `j` in `mu`. -/
def partMult (mu : Fin n → ℕ) (j : ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ mu i = j).card

theorem partMult_def (mu : Fin n → ℕ) (j : ℕ) :
    partMult mu j = (Finset.univ.filter fun i : Fin n ↦ mu i = j).card := (rfl)

/-- Length of the `(c + 1)`-st column (`0`-indexed column `c`) of the skew diagram `lam - mu`,
counting rows `i` with `mu i ≤ c < lam i`. -/
def skewColLen (lam mu : Fin n → ℕ) (c : ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ mu i ≤ c ∧ c < lam i).card

theorem skewColLen_def (lam mu : Fin n → ℕ) (c : ℕ) :
    skewColLen lam mu c = (Finset.univ.filter fun i : Fin n ↦ mu i ≤ c ∧ c < lam i).card := (rfl)

@[simp]
theorem skewColLen_self (lam : Fin n → ℕ) (c : ℕ) : skewColLen lam lam c = 0 := by
  rw [skewColLen_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro i _; omega

/-- Every column of a horizontal strip has length at most `1`. -/
theorem IsHorizontalStrip.skewColLen_le_one {lam mu : Fin n → ℕ} (h : IsHorizontalStrip lam mu)
    (c : ℕ) : skewColLen lam mu c ≤ 1 := by
  rw [skewColLen_def, Finset.card_le_one]
  have aux {a b : Fin n} (hlt : a < b) (hmu : mu a ≤ c) (hlam : c < lam b) : False := by
    let j : Fin (n - 1) := ⟨a.1, by have := b.isLt; have : a.1 < b.1 := hlt; omega⟩
    have hj1 : strand j = a := Fin.ext (by simp [val_strand, j])
    have hj2 : strandSucc j ≤ b :=
      Fin.le_def.mpr (by simp only [val_strandSucc, j]; have : a.1 < b.1 := hlt; omega)
    have := (h.antitone_left hj2).trans ((h.2 j).trans (hj1.symm ▸ hmu)); omega
  intro i₁ hi₁ i₂ hi₂
  obtain ⟨hmu₁, hlam₁⟩ := (Finset.mem_filter.mp hi₁).2
  obtain ⟨hmu₂, hlam₂⟩ := (Finset.mem_filter.mp hi₂).2
  rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
  · exact (aux hlt hmu₁ hlam₂).elim
  · rfl
  · exact (aux hgt hmu₂ hlam₁).elim

/-- For a horizontal strip, $\theta'_j < \theta'_{j+1}$ is equivalent to
$\theta'_j = 0 \land \theta'_{j+1} = 1$. -/
theorem IsHorizontalStrip.skewColLen_lt_iff {lam mu : Fin n → ℕ} (h : IsHorizontalStrip lam mu)
    (c : ℕ) :
    skewColLen lam mu c < skewColLen lam mu (c + 1) ↔
      skewColLen lam mu c = 0 ∧ skewColLen lam mu (c + 1) = 1 := by
  have := h.skewColLen_le_one c; have := h.skewColLen_le_one (c + 1); omega

/-- The finite index set $J = \{j \ge 1 \mid \theta'_j = 0 \land \theta'_{j+1} = 1\}$ appearing in
Macdonald's horizontal-strip polynomial $\psi_{\lambda/\mu}$ (with $1$-indexed $j$ corresponding
to `0`-indexed columns `j - 1` and `j`). -/
def psiStripSet (lam mu : Fin n → ℕ) : Finset ℕ :=
  (Finset.range (Finset.univ.sup lam)).filter fun j ↦
    1 ≤ j ∧ skewColLen lam mu (j - 1) = 0 ∧ skewColLen lam mu j = 1

theorem psiStripSet_def (lam mu : Fin n → ℕ) :
    psiStripSet lam mu =
      (Finset.range (Finset.univ.sup lam)).filter fun j ↦
        1 ≤ j ∧ skewColLen lam mu (j - 1) = 0 ∧ skewColLen lam mu j = 1 := (rfl)

@[simp]
theorem mem_psiStripSet {lam mu : Fin n → ℕ} {j : ℕ} :
    j ∈ psiStripSet lam mu ↔
      1 ≤ j ∧ skewColLen lam mu (j - 1) = 0 ∧ skewColLen lam mu j = 1 := by
  rw [psiStripSet_def, Finset.mem_filter, Finset.mem_range]
  refine ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨?_, h⟩⟩
  have hpos : 0 < skewColLen lam mu j := by omega
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (skewColLen_def lam mu j ▸ hpos)
  exact lt_of_lt_of_le (Finset.mem_filter.mp hi).2.2 (Finset.le_sup (Finset.mem_univ i))

/-- For a weakly decreasing weight `lam`, `psiStripSet lam mu` filters `Finset.range (lam 0)`. -/
theorem psiStripSet_eq_filter_range {lam : Fin n → ℕ} (hlam : Antitone lam) (mu : Fin n → ℕ) :
    psiStripSet lam mu =
      (Finset.range (if h : 0 < n then lam ⟨0, h⟩ else 0)).filter fun j ↦
        1 ≤ j ∧ skewColLen lam mu (j - 1) = 0 ∧ skewColLen lam mu j = 1 := by
  have hsup : Finset.univ.sup lam = if h : 0 < n then lam ⟨0, h⟩ else 0 := by
    split_ifs with hn
    · exact le_antisymm
        (Finset.sup_le fun (i : Fin n) _ ↦ hlam (Fin.le_def.mpr (Nat.zero_le _)))
        (Finset.le_sup (f := lam) (Finset.mem_univ (⟨0, hn⟩ : Fin n)))
    · have hn0 : n = 0 := by omega
      subst hn0; simp
  rw [psiStripSet_def, hsup]

@[simp]
theorem psiStripSet_self (lam : Fin n → ℕ) : psiStripSet lam lam = ∅ := by ext j; simp

/-- Macdonald's polynomial factor $\psi_{\lambda/\mu} = \prod_{j \in J} (1 - t^{m_j(\mu)})$ in
`Polynomial ℤ` (with `Polynomial.X` representing $t$). -/
noncomputable def psiStrip (lam mu : Fin n → ℕ) : Polynomial ℤ :=
  ∏ j ∈ psiStripSet lam mu, (1 - Polynomial.X ^ partMult mu j)

theorem psiStrip_def (lam mu : Fin n → ℕ) :
    psiStrip lam mu = ∏ j ∈ psiStripSet lam mu, (1 - Polynomial.X ^ partMult mu j) := (rfl)

@[simp]
theorem psiStrip_self (lam : Fin n → ℕ) : psiStrip lam lam = 1 := by simp [psiStrip_def]

/-- The `k`-th shape in the Gelfand--Tsetlin flag of `T : TauCeti.BoundedSSYT n μ`, counting in
each row `i : Fin n` the boxes of `μ` whose entry is `< k` (corresponding to entries $\le k$ in
$1$-indexed alphabet notation). -/
def gtShape {μ : YoungDiagram} (T : TauCeti.BoundedSSYT n μ) (k : ℕ) : Fin n → ℕ :=
  fun i ↦ ((Finset.range (μ.rowLen i.1)).filter fun c ↦ T.1 i.1 c < k).card

theorem gtShape_def {μ : YoungDiagram} (T : TauCeti.BoundedSSYT n μ) (k : ℕ) :
    gtShape T k = fun i ↦ ((Finset.range (μ.rowLen i.1)).filter fun c ↦ T.1 i.1 c < k).card :=
  (rfl)

@[simp]
theorem gtShape_apply {μ : YoungDiagram} (T : TauCeti.BoundedSSYT n μ) (k : ℕ) (i : Fin n) :
    gtShape T k i = ((Finset.range (μ.rowLen i.1)).filter fun c ↦ T.1 i.1 c < k).card := (rfl)

private theorem row_entry_mono {μ : YoungDiagram} (T : SemistandardYoungTableau μ)
    {r c₁ c₂ : ℕ} (hle : c₁ ≤ c₂) (hc₂ : (r, c₂) ∈ μ) : T r c₁ ≤ T r c₂ :=
  (eq_or_lt_of_le hle).elim (fun h ↦ h ▸ le_rfl) fun hlt ↦ T.row_weak hlt hc₂

/-- A column index `c` is `< gtShape T k i` if and only if `(i, c) ∈ μ` and `T i c < k`. -/
theorem lt_gtShape_iff {μ : YoungDiagram} (T : TauCeti.BoundedSSYT n μ) (k : ℕ) (i : Fin n)
    (c : ℕ) :
    c < gtShape T k i ↔ (i.1, c) ∈ μ ∧ T.1 i.1 c < k := by
  rw [gtShape_apply, YoungDiagram.mem_iff_lt_rowLen]
  set L := μ.rowLen i.1
  set S := (Finset.range L).filter fun d ↦ T.1 i.1 d < k
  have hSle : S.card ≤ L := (Finset.card_filter_le _ _).trans (by rw [Finset.card_range])
  constructor
  · intro hc
    refine ⟨lt_of_lt_of_le hc hSle, ?_⟩
    by_contra hge
    have hsub : S ⊆ Finset.range c := fun d hd ↦ by
      obtain ⟨hdL, hdk⟩ := Finset.mem_filter.mp hd
      rw [Finset.mem_range] at hdL ⊢
      by_contra hcd
      have := row_entry_mono T.1 (not_lt.mp hcd) (YoungDiagram.mem_iff_lt_rowLen.mpr hdL); omega
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_range] at hcard; omega
  · rintro ⟨hcL, hck⟩
    have hsub : Finset.range (c + 1) ⊆ S := fun d hd ↦ by
      have hdc : d ≤ c := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_of_le_of_lt hdc hcL),
        lt_of_le_of_lt (row_entry_mono T.1 hdc (YoungDiagram.mem_iff_lt_rowLen.mpr hcL)) hck⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_range] at hcard; omega

/-- A cell `(i, c)` belongs to the skew step `gtShape T (k + 1) - gtShape T k` if and only if
`(i, c) ∈ μ` and `T i c = k`. -/
theorem mem_gtShape_strip_iff {μ : YoungDiagram} (T : TauCeti.BoundedSSYT n μ) (k : ℕ)
    (i : Fin n) (c : ℕ) :
    (gtShape T k i ≤ c ∧ c < gtShape T (k + 1) i) ↔ (i.1, c) ∈ μ ∧ T.1 i.1 c = k := by
  rw [← not_lt, lt_gtShape_iff, lt_gtShape_iff]
  refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h2, ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨fun ⟨_, h⟩ ↦ by omega, h1, by omega⟩⟩
  have : ¬ T.1 i.1 c < k := fun h ↦ h1 ⟨h2, h⟩; omega

@[simp]
theorem gtShape_zero {μ : YoungDiagram} (T : TauCeti.BoundedSSYT n μ) : gtShape T 0 = 0 := by
  funext i; simp [gtShape_apply]

/-- For `k ≥ n`, `gtShape T k` recovers the row lengths of `μ` on `Fin n`. -/
theorem gtShape_of_le {μ : YoungDiagram} (T : TauCeti.BoundedSSYT n μ) {k : ℕ} (hk : n ≤ k)
    (i : Fin n) : gtShape T k i = μ.rowLen i.1 := by
  rw [gtShape_apply, Finset.filter_true_of_mem fun c hc ↦
    lt_of_lt_of_le (T.2 i.1 c (YoungDiagram.mem_iff_lt_rowLen.mpr (Finset.mem_range.mp hc))) hk,
    Finset.card_range]

/-- At `k = n`, the Gelfand--Tsetlin shape of `T : BoundedSSYT n (youngDiagramOfWeight lam hlam)`
equals `lam`. -/
theorem gtShape_youngDiagramOfWeight_self (lam : Fin n → ℕ) (hlam : Antitone lam)
    (T : TauCeti.BoundedSSYT n (youngDiagramOfWeight lam hlam)) :
    gtShape T n = lam := by
  funext i; rw [gtShape_of_le T le_rfl, rowLen_youngDiagramOfWeight hlam i.1]; simp [i.isLt]

/-- Consecutive shapes `gtShape T (k + 1)` and `gtShape T k` in the Gelfand--Tsetlin flag of a
semistandard tableau form a horizontal strip. -/
theorem isHorizontalStrip_gtShape {μ : YoungDiagram} (T : TauCeti.BoundedSSYT n μ) (k : ℕ) :
    IsHorizontalStrip (gtShape T (k + 1)) (gtShape T k) := by
  rw [isHorizontalStrip_iff]
  refine ⟨fun i ↦ Finset.card_le_card (Finset.monotone_filter_right _ fun c hc ↦ by omega),
    fun j ↦ ?_⟩
  by_contra hlt; push Not at hlt
  obtain ⟨hmem, hval⟩ := (lt_gtShape_iff T (k + 1) (strandSucc j) (gtShape T k (strand j))).mp hlt
  have hlt_row : (strand j).1 < (strandSucc j).1 := by simp [val_strand, val_strandSucc]
  have hmem' : ((strand j).1, gtShape T k (strand j)) ∈ μ := μ.up_left_mem hlt_row.le le_rfl hmem
  have hstrict := T.1.col_strict hlt_row hmem
  exact lt_irrefl _ ((lt_gtShape_iff T k (strand j) _).mpr ⟨hmem', by omega⟩)

/-- Every Gelfand--Tsetlin shape `gtShape T k` is weakly decreasing. -/
theorem antitone_gtShape {μ : YoungDiagram} (T : TauCeti.BoundedSSYT n μ) (k : ℕ) :
    Antitone (gtShape T k) :=
  (isHorizontalStrip_gtShape T k).antitone_right

/-- The initial strip `gtShape T 1 / gtShape T 0` always has `psiStripSet = ∅` (since entries `0`
occupy an initial segment of row `0`), so `psiStrip (gtShape T 1) (gtShape T 0) = 1`. -/
theorem psiStrip_gtShape_zero {μ : YoungDiagram} (T : TauCeti.BoundedSSYT n μ) :
    psiStrip (gtShape T 1) (gtShape T 0) = 1 := by
  have hemp : psiStripSet (gtShape T 1) (gtShape T 0) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro j hj
    obtain ⟨hj1, hcol0, hcol1⟩ := mem_psiStripSet.mp hj
    have hpos : 0 < skewColLen (gtShape T 1) (gtShape T 0) j := by omega
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (skewColLen_def _ _ _ ▸ hpos)
    obtain ⟨hmem, hval⟩ := (mem_gtShape_strip_iff T 0 i j).mp (Finset.mem_filter.mp hi).2
    have hmem' : (i.1, j - 1) ∈ μ := μ.up_left_mem le_rfl (by omega) hmem
    have hle := row_entry_mono T.1 (c₁ := j - 1) (c₂ := j) (by omega) hmem
    have hmem0 : i ∈ Finset.univ.filter
        fun q : Fin n ↦ gtShape T 0 q ≤ j - 1 ∧ j - 1 < gtShape T 1 q :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i,
        (mem_gtShape_strip_iff T 0 i (j - 1)).mpr ⟨hmem', by omega⟩⟩
    have hpos0 : 0 < skewColLen (gtShape T 1) (gtShape T 0) (j - 1) :=
      skewColLen_def _ _ _ ▸ Finset.card_pos.mpr ⟨i, hmem0⟩
    omega
  rw [psiStrip_def, hemp, Finset.prod_empty]

/-- Macdonald's polynomial $\psi_T \in \mathbb{Z}[t]$ for a bounded semistandard Young tableau
`T : TauCeti.BoundedSSYT n μ`. -/
noncomputable def psiBoundedSSYT {μ : YoungDiagram} (T : TauCeti.BoundedSSYT n μ) :
    Polynomial ℤ :=
  ∏ k ∈ Finset.range n, psiStrip (gtShape T (k + 1)) (gtShape T k)

theorem psiBoundedSSYT_def {μ : YoungDiagram} (T : TauCeti.BoundedSSYT n μ) :
    psiBoundedSSYT T = ∏ k ∈ Finset.range n, psiStrip (gtShape T (k + 1)) (gtShape T k) := (rfl)

/-- Since `psiStrip (gtShape T 1) (gtShape T 0) = 1`, `psiBoundedSSYT T` equals the product over
`1 ≤ k < n`, matching $\prod_{i=1}^{n-1} \psi_{T_{\le i+1} / T_{\le i}}$. -/
theorem psiBoundedSSYT_eq_prod_Ico {μ : YoungDiagram} (T : TauCeti.BoundedSSYT n μ) :
    psiBoundedSSYT T = ∏ k ∈ Finset.Ico 1 n, psiStrip (gtShape T (k + 1)) (gtShape T k) := by
  rw [psiBoundedSSYT_def]
  cases n with
  | zero => simp
  | succ m =>
    have hsplit : Finset.range (m + 1) = insert 0 (Finset.Ico 1 (m + 1)) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hsplit, Finset.prod_insert (by simp), psiStrip_gtShape_zero, one_mul]

@[simp]
theorem psiBoundedSSYT_bot (T : TauCeti.BoundedSSYT n (⊥ : YoungDiagram)) :
    psiBoundedSSYT T = 1 := by
  rw [psiBoundedSSYT_def]
  refine Finset.prod_eq_one fun k _ ↦ ?_
  have h0 : ∀ m, gtShape T m = 0 := fun m ↦ by funext i; simp [gtShape_apply]
  rw [h0 (k + 1), h0 k, psiStrip_self]

/-- Decidability of `ColPairSSYT F E` via its rowwise characterization. -/
instance instDecidableColPairSSYT (F E : Finset (Fin n)) : Decidable (ColPairSSYT F E) :=
  decidable_of_iff _ (colPairSSYT_def F E).symm

/-- Decidability of `IsPartitionShape T`. -/
instance instDecidableIsPartitionShape (T : List (Finset (Fin n))) :
    Decidable (IsPartitionShape T) :=
  decidable_of_iff _ (isPartitionShape_def T).symm

/-- Decidability of `IsSemistandard T`. -/
instance instDecidableIsSemistandard (T : List (Finset (Fin n))) :
    Decidable (IsSemistandard T) :=
  decidable_of_iff _ (isSemistandard_def T).symm

private theorem colLensOfWeight_congr {lam₁ lam₂ : Fin n → ℕ} (h : lam₁ = lam₂)
    (h₁ : Antitone lam₁) (h₂ : Antitone lam₂) :
    colLensOfWeight lam₁ h₁ = colLensOfWeight lam₂ h₂ := by subst h; rfl

/-- Every partition-shape filling `T` has column lengths equal to the column lengths of
`fillingShape T`. -/
theorem map_card_eq_colLensOfWeight_fillingShape {T : List (Finset (Fin n))}
    (hT : IsPartitionShape T) :
    T.map Finset.card = colLensOfWeight (fillingShape T) (antitone_fillingShape T) := by
  induction T with
  | nil =>
    rw [List.map_nil, colLensOfWeight_congr fillingShape_nil _ antitone_const,
      colLensOfWeight_zero]
  | cons C S ih =>
    obtain ⟨hC1, hEC, hS⟩ := (isPartitionShape_cons C S).mp hT
    have hCn : C.card ≤ n := by simpa using Finset.card_le_univ C
    have hSmap := ih hS
    have hlen : weightLen (fillingShape S) ≤ C.card := by
      cases S with
      | nil => simp
      | cons E S' =>
        have hpos : 0 < (colLensOfWeight (fillingShape (E :: S'))
            (antitone_fillingShape (E :: S'))).length := by rw [← hSmap]; simp
        have h0 := getElem_colLensOfWeight (fillingShape (E :: S'))
          (antitone_fillingShape (E :: S')) hpos
        rw [colLen_zero_youngDiagramOfWeight] at h0
        have h0eq := congrArg (fun L ↦ L[0]?) hSmap
        rw [List.map_cons, List.getElem?_cons_zero, List.getElem?_eq_getElem hpos] at h0eq
        rw [← h0, (Option.some.inj h0eq).symm]
        exact hEC E List.mem_cons_self
    have hsum : Antitone (fundWeightNat n C.card + fillingShape S) :=
      (antitone_fundWeightNat n C.card).add (antitone_fillingShape S)
    rw [List.map_cons, colLensOfWeight_congr (fillingShape_cons C S) _ hsum,
      colLensOfWeight_add_fundWeight hC1 hCn (antitone_fillingShape S) hlen hsum, hSmap]

/-- A column-strict filling has partition shape if and only if its column lengths match
`colLensOfWeight (fillingShape T)`. -/
theorem isPartitionShape_iff_map_card_eq_colLens {T : List (Finset (Fin n))} :
    IsPartitionShape T ↔
      T.map Finset.card = colLensOfWeight (fillingShape T) (antitone_fillingShape T) :=
  ⟨map_card_eq_colLensOfWeight_fillingShape,
   isPartitionShape_of_map_card_eq_colLens (antitone_fillingShape T)⟩

/-- Macdonald's polynomial $\psi_T \in \mathbb{Z}[t]$ on a column-strict filling
`T : List (Finset (Fin n))`, equal to `psiBoundedSSYT` of the associated `BoundedSSYT` when `T`
has partition shape and is semistandard, and `0` otherwise. -/
noncomputable def psiFilling (T : List (Finset (Fin n))) : Polynomial ℤ :=
  if h : IsPartitionShape T ∧ IsSemistandard T then
    psiBoundedSSYT (ssytEquivBoundedSSYT (fillingShape T) (antitone_fillingShape T)
      ⟨T, map_card_eq_colLensOfWeight_fillingShape h.1, h.2⟩)
  else 0

theorem psiFilling_def (T : List (Finset (Fin n))) :
    psiFilling T =
      if h : IsPartitionShape T ∧ IsSemistandard T then
        psiBoundedSSYT (ssytEquivBoundedSSYT (fillingShape T) (antitone_fillingShape T)
          ⟨T, map_card_eq_colLensOfWeight_fillingShape h.1, h.2⟩)
      else 0 := (rfl)

/-- If `T` does not have partition shape, then `psiFilling T = 0`. -/
theorem psiFilling_of_not_isPartitionShape {T : List (Finset (Fin n))} (h : ¬ IsPartitionShape T) :
    psiFilling T = 0 := by simp [psiFilling_def, h]

/-- If `T` is not semistandard, then `psiFilling T = 0`. -/
theorem psiFilling_of_not_isSemistandard {T : List (Finset (Fin n))} (h : ¬ IsSemistandard T) :
    psiFilling T = 0 := by simp [psiFilling_def, h]

/-- On a semistandard filling `T` of dominant shape `lam`, `psiFilling T` agrees with
`psiBoundedSSYT` under `ssytEquivBoundedSSYT`. -/
theorem psiFilling_eq_psiBoundedSSYT {lam : Fin n → ℕ} (hlam : Antitone lam)
    (T : {T : List (Finset (Fin n)) //
      T.map Finset.card = colLensOfWeight lam hlam ∧ IsSemistandard T}) :
    psiFilling T.1 = psiBoundedSSYT (ssytEquivBoundedSSYT lam hlam T) := by
  obtain ⟨L, hLcard, hLss⟩ := T
  have hpart : IsPartitionShape L := isPartitionShape_of_map_card_eq_colLens hlam hLcard
  simp only [psiFilling_def, hpart, hLss, and_self, ↓reduceDIte]
  have hshape : fillingShape L = lam := fillingShape_eq_of_map_card hlam hLcard
  subst hshape
  have hanti : antitone_fillingShape L = hlam := Subsingleton.elim _ _
  subst hanti; rfl

@[simp]
theorem psiFilling_nil : psiFilling ([] : List (Finset (Fin n))) = 1 := by
  simp only [psiFilling_def, isPartitionShape_nil, isSemistandard_nil, and_self, ↓reduceDIte]
  rw [psiBoundedSSYT_def]
  refine Finset.prod_eq_one fun k _ ↦ ?_
  have h0 : ∀ m, gtShape (ssytEquivBoundedSSYT (fillingShape ([] : List (Finset (Fin n))))
      (antitone_fillingShape []) ⟨[], map_card_eq_colLensOfWeight_fillingShape isPartitionShape_nil,
        isSemistandard_nil⟩) m = 0 := fun m ↦ by
    funext i; rw [gtShape_apply, rowLen_youngDiagramOfWeight _ i.1]; simp [i.isLt]
  rw [h0 (k + 1), h0 k, psiStrip_self]

end HorizontalStrips

/-! ### Box-by-box and column-by-column product formulas -/

section BoxByBox

variable {n : ℕ}

/-- Number of boxes strictly below `b = (r, c)` in column `c` of `μ` whose entry in `T` is `< k`
($\mathrm{leg}_T(b, < k)$). -/
def tableauLegCountLt {μ : YoungDiagram} (T : SemistandardYoungTableau μ) (b : ℕ × ℕ) (k : ℕ) : ℕ :=
  ((Finset.Ioo b.1 (μ.colLen b.2)).filter fun q ↦ T q b.2 < k).card

theorem tableauLegCountLt_def {μ : YoungDiagram} (T : SemistandardYoungTableau μ) (b : ℕ × ℕ)
    (k : ℕ) :
    tableauLegCountLt T b k = ((Finset.Ioo b.1 (μ.colLen b.2)).filter fun q ↦ T q b.2 < k).card :=
  (rfl)

/-- Predicate stating that `k` appears in `T` at `b = (r, c)` or in the leg strictly below `b` in
column `c` ($k \in T(\mathrm{Leg}_\mu(b)) \cup \{T(b)\}$). -/
def inTableauLegOrSelf {μ : YoungDiagram} (T : SemistandardYoungTableau μ) (b : ℕ × ℕ)
    (k : ℕ) : Prop :=
  ∃ q ∈ Finset.Ico b.1 (μ.colLen b.2), T q b.2 = k

@[simp]
theorem inTableauLegOrSelf_iff {μ : YoungDiagram} (T : SemistandardYoungTableau μ) (b : ℕ × ℕ)
    (k : ℕ) :
    inTableauLegOrSelf T b k ↔ ∃ q ∈ Finset.Ico b.1 (μ.colLen b.2), T q b.2 = k := Iff.rfl

/-- Decidability of `inTableauLegOrSelf`. -/
instance instDecidableInTableauLegOrSelf {μ : YoungDiagram} (T : SemistandardYoungTableau μ)
    (b : ℕ × ℕ) (k : ℕ) : Decidable (inTableauLegOrSelf T b k) :=
  decidable_of_iff _ (inTableauLegOrSelf_iff T b k).symm

/-- The single-box factor $\psi_T(b) \in \mathbb{Z}[t]$ of a bounded semistandard Young tableau
`T` at `b = (r, c)`. -/
noncomputable def psiTableauBox {μ : YoungDiagram} (T : TauCeti.BoundedSSYT n μ) (b : ℕ × ℕ) :
    Polynomial ℤ :=
  if (b.1, b.2 + 1) ∈ μ ∧ ¬ inTableauLegOrSelf T.1 b (T.1 b.1 (b.2 + 1)) then
    1 - Polynomial.X ^ (tableauLegCountLt T.1 b (T.1 b.1 (b.2 + 1)) + 1)
  else 1

theorem psiTableauBox_def {μ : YoungDiagram} (T : TauCeti.BoundedSSYT n μ) (b : ℕ × ℕ) :
    psiTableauBox T b =
      if (b.1, b.2 + 1) ∈ μ ∧ ¬ inTableauLegOrSelf T.1 b (T.1 b.1 (b.2 + 1)) then
        1 - Polynomial.X ^ (tableauLegCountLt T.1 b (T.1 b.1 (b.2 + 1)) + 1)
      else 1 := (rfl)

private theorem psiTableauBox_of_pos {μ : YoungDiagram} {T : TauCeti.BoundedSSYT n μ} {b : ℕ × ℕ}
    (h1 : (b.1, b.2 + 1) ∈ μ) (h2 : ¬ inTableauLegOrSelf T.1 b (T.1 b.1 (b.2 + 1))) :
    psiTableauBox T b = 1 - Polynomial.X ^ (tableauLegCountLt T.1 b (T.1 b.1 (b.2 + 1)) + 1) := by
  rw [psiTableauBox_def]; split_ifs with h; exacts [rfl, absurd ⟨h1, h2⟩ h]

private theorem psiTableauBox_of_neg {μ : YoungDiagram} {T : TauCeti.BoundedSSYT n μ} {b : ℕ × ℕ}
    (h : ¬ ((b.1, b.2 + 1) ∈ μ ∧ ¬ inTableauLegOrSelf T.1 b (T.1 b.1 (b.2 + 1)))) :
    psiTableauBox T b = 1 := by
  rw [psiTableauBox_def]; split_ifs; rfl

private theorem prod_cells_psiTableauBox {μ : YoungDiagram} (T : TauCeti.BoundedSSYT n μ) :
    ∏ b ∈ μ.cells, psiTableauBox T b =
      ∏ b ∈ μ.cells.filter (fun b ↦ (b.1, b.2 + 1) ∈ μ), psiTableauBox T b := by
  rw [← Finset.prod_filter_mul_prod_filter_not μ.cells (fun b ↦ (b.1, b.2 + 1) ∈ μ)]
  have hone : (∏ b ∈ μ.cells.filter (fun b ↦ ¬ (b.1, b.2 + 1) ∈ μ), psiTableauBox T b) = 1 :=
    Finset.prod_eq_one fun b hb ↦ psiTableauBox_of_neg fun h ↦ (Finset.mem_filter.mp hb).2 h.1
  rw [hone, mul_one]

private theorem row_lt_of_boundedSSYT {μ : YoungDiagram} (T : TauCeti.BoundedSSYT n μ)
    {r c : ℕ} (hrc : (r, c) ∈ μ) : r < n := by
  have hcol0 : μ.colLen 0 ≤ n := by
    by_contra hlt; exact (TauCeti.BoundedSSYT.isEmpty_of_lt_colLen (not_le.mp hlt)).false T
  exact lt_of_lt_of_le (YoungDiagram.mem_iff_lt_colLen.mp hrc)
    ((μ.colLen_anti 0 c (Nat.zero_le c)).trans hcol0)

private theorem col_entry_eq_unique {μ : YoungDiagram} (T : SemistandardYoungTableau μ)
    {r₁ r₂ c : ℕ} (h₁ : (r₁, c) ∈ μ) (h₂ : (r₂, c) ∈ μ) (heq : T r₁ c = T r₂ c) : r₁ = r₂ := by
  rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
  · exact absurd heq (ne_of_lt (T.col_strict hlt h₂))
  · rfl
  · exact absurd heq (ne_of_gt (T.col_strict hgt h₁))

private theorem partMult_gtShape_eq_tableauLegCountLt_add_one {μ : YoungDiagram}
    (T : TauCeti.BoundedSSYT n μ) {r c k : ℕ} (hrc1 : (r, c + 1) ∈ μ) (hTk : T.1 r (c + 1) = k)
    (hnoleg : ¬ inTableauLegOrSelf T.1 (r, c) k) :
    partMult (gtShape T k) (c + 1) = tableauLegCountLt T.1 (r, c) k + 1 := by
  have hrc : (r, c) ∈ μ := μ.up_left_mem le_rfl (Nat.le_succ c) hrc1
  let rFin : Fin n := ⟨r, row_lt_of_boundedSSYT T hrc⟩
  have hTrc_lt : T.1 r c < k := by
    have hle : T.1 r c ≤ T.1 r (c + 1) := T.1.row_weak (Nat.lt_succ_self c) hrc1
    have hne : T.1 r c ≠ k := fun heq ↦ hnoleg ⟨r, Finset.mem_Ico.mpr
      ⟨le_rfl, YoungDiagram.mem_iff_lt_colLen.mp hrc⟩, heq⟩
    omega
  have hset : (Finset.univ.filter fun q : Fin n ↦ gtShape T k q = c + 1) =
      insert rFin (Finset.univ.filter fun q : Fin n ↦
        r < q.1 ∧ q.1 < μ.colLen c ∧ T.1 q.1 c < k) := by
    ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    rw [show (gtShape T k q = c + 1) ↔ c < gtShape T k q ∧ ¬ (c + 1 < gtShape T k q) by omega,
      lt_gtShape_iff, lt_gtShape_iff]
    rcases lt_trichotomy q.1 r with hlt | heq | hgt
    · have hq1 : (q.1, c + 1) ∈ μ := μ.up_left_mem hlt.le le_rfl hrc1
      have hqlt : T.1 q.1 (c + 1) < k := hTk ▸ T.1.col_strict hlt hrc1
      have hne : q ≠ rFin := fun h ↦ by have := congrArg Fin.val h; dsimp [rFin] at this; omega
      exact ⟨fun ⟨_, h2⟩ ↦ absurd ⟨hq1, hqlt⟩ h2,
        fun h ↦ h.elim (fun e ↦ absurd e hne) fun ⟨h1, _⟩ ↦ by omega⟩
    · have hqr : q = rFin := Fin.ext heq; subst hqr; simp [rFin, hrc, hTrc_lt, hrc1, hTk]
    · have hne : q ≠ rFin := fun h ↦ by have := congrArg Fin.val h; dsimp [rFin] at this; omega
      have hnot1 : ¬ ((q.1, c + 1) ∈ μ ∧ T.1 q.1 (c + 1) < k) := fun ⟨hq1, hqlt⟩ ↦ by
        have := T.1.col_strict hgt hq1; omega
      rw [YoungDiagram.mem_iff_lt_colLen]; tauto
  rw [partMult_def, hset, Finset.card_insert_of_notMem (by simp [rFin])]
  congr 1; rw [tableauLegCountLt_def]
  refine Finset.card_bij (fun (q : Fin n) _ ↦ q.1)
    (fun q hq ↦ by
      obtain ⟨h1, h2, h3⟩ := (Finset.mem_filter.mp hq).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨h1, h2⟩, h3⟩)
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun m hm ↦ by
      obtain ⟨hmI, hmk⟩ := Finset.mem_filter.mp hm
      obtain ⟨hm1, hm2⟩ := Finset.mem_Ioo.mp hmI
      exact ⟨⟨m, row_lt_of_boundedSSYT T (YoungDiagram.mem_iff_lt_colLen.mpr hm2)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm1, hm2, hmk⟩, rfl⟩)

private theorem psiStrip_gtShape_eq_prod_fiber {μ : YoungDiagram} (T : TauCeti.BoundedSSYT n μ)
    (k : ℕ) :
    psiStrip (gtShape T (k + 1)) (gtShape T k) =
      ∏ b ∈ μ.cells.filter (fun b ↦ (b.1, b.2 + 1) ∈ μ ∧ T.1 b.1 (b.2 + 1) = k),
        psiTableauBox T b := by
  set S := μ.cells.filter fun b ↦ (b.1, b.2 + 1) ∈ μ ∧ T.1 b.1 (b.2 + 1) = k
  set F := S.filter fun b ↦ ¬ inTableauLegOrSelf T.1 b k
  have hprodF : (∏ b ∈ S, psiTableauBox T b) = ∏ b ∈ F, psiTableauBox T b := by
    rw [← Finset.prod_filter_mul_prod_filter_not S (fun b ↦ ¬ inTableauLegOrSelf T.1 b k)]
    have hone : (∏ b ∈ S.filter (fun b ↦ ¬ ¬ inTableauLegOrSelf T.1 b k),
        psiTableauBox T b) = 1 := Finset.prod_eq_one fun b hb ↦ by
      obtain ⟨hb1, hb2⟩ := Finset.mem_filter.mp hb
      obtain ⟨_, _, hbk⟩ := Finset.mem_filter.mp hb1
      exact psiTableauBox_of_neg fun h ↦ hb2 (hbk ▸ h.2)
    rw [hone, mul_one]
  rw [hprodF, psiStrip_def]; symm
  refine Finset.prod_bij (fun b _ ↦ b.2 + 1) ?_ ?_ ?_ ?_
  · intro ⟨r, c⟩ hb
    obtain ⟨hb1, hnoleg⟩ := Finset.mem_filter.mp hb
    obtain ⟨hrc_cell, hrc1, hTk⟩ := Finset.mem_filter.mp hb1
    dsimp only at hrc1 hTk; rw [YoungDiagram.mem_cells] at hrc_cell
    have hrn : r < n := row_lt_of_boundedSSYT T hrc_cell
    rw [mem_psiStripSet]; refine ⟨Nat.le_add_left 1 c, ?_, ?_⟩
    · rw [Nat.add_sub_cancel, skewColLen_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro q _ hstrip
      obtain ⟨hqc, hTqc⟩ := (mem_gtShape_strip_iff T k q c).mp hstrip
      rcases lt_or_ge q.1 r with hlt | hge
      · have := T.1.col_strict hlt hrc_cell
        have : T.1 r c ≤ T.1 r (c + 1) := T.1.row_weak (Nat.lt_succ_self c) hrc1; omega
      · exact hnoleg ⟨q.1, Finset.mem_Ico.mpr ⟨hge, YoungDiagram.mem_iff_lt_colLen.mp hqc⟩, hTqc⟩
    · rw [skewColLen_def]
      have hsing : (Finset.univ.filter fun q : Fin n ↦
          gtShape T k q ≤ c + 1 ∧ c + 1 < gtShape T (k + 1) q) = {⟨r, hrn⟩} := by
        ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        rw [mem_gtShape_strip_iff]
        exact ⟨fun ⟨hq1, hq2⟩ ↦ Fin.ext (col_entry_eq_unique T.1 hq1 hrc1 (hq2.trans hTk.symm)),
          fun h ↦ by subst h; exact ⟨hrc1, hTk⟩⟩
      rw [hsing, Finset.card_singleton]
  · intro ⟨r₁, c₁⟩ hb₁ ⟨r₂, c₂⟩ hb₂ heq
    dsimp only at heq; have hc : c₁ = c₂ := by omega
    subst hc
    obtain ⟨_, h1, hT1⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hb₁).1
    obtain ⟨_, h2, hT2⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hb₂).1
    exact Prod.ext (col_entry_eq_unique T.1 h1 h2 (hT1.trans hT2.symm)) rfl
  · intro j hj
    obtain ⟨hj1, hcol0, hcol1⟩ := mem_psiStripSet.mp hj
    set c := j - 1
    have hjc : j = c + 1 := (Nat.sub_add_cancel hj1).symm
    rw [hjc] at hcol1
    have hpos : 0 < skewColLen (gtShape T (k + 1)) (gtShape T k) (c + 1) := by omega
    obtain ⟨r, hr⟩ := Finset.card_pos.mp (skewColLen_def _ _ _ ▸ hpos)
    obtain ⟨hrc1, hTk⟩ := (mem_gtShape_strip_iff T k r (c + 1)).mp (Finset.mem_filter.mp hr).2
    have hrc : (r.1, c) ∈ μ := μ.up_left_mem le_rfl (Nat.le_succ c) hrc1
    have hnoleg : ¬ inTableauLegOrSelf T.1 (r.1, c) k := by
      rintro ⟨q, hqI, hTq⟩
      have hqc : (q, c) ∈ μ := YoungDiagram.mem_iff_lt_colLen.mpr (Finset.mem_Ico.mp hqI).2
      have hpos0 : 0 < skewColLen (gtShape T (k + 1)) (gtShape T k) c :=
        skewColLen_def _ _ _ ▸ Finset.card_pos.mpr ⟨⟨q, row_lt_of_boundedSSYT T hqc⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (mem_gtShape_strip_iff T k _ c).mpr ⟨hqc, hTq⟩⟩⟩
      omega
    have hmemF : (r.1, c) ∈ F := Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨by rwa [YoungDiagram.mem_cells], hrc1, hTk⟩, hnoleg⟩
    exact ⟨(r.1, c), hmemF, hjc.symm⟩
  · intro ⟨r, c⟩ hb
    obtain ⟨hb1, hnoleg⟩ := Finset.mem_filter.mp hb
    obtain ⟨_, hrc1, hTk⟩ := Finset.mem_filter.mp hb1
    dsimp only at hrc1 hTk ⊢
    rw [psiTableauBox_of_pos hrc1 (hTk.symm ▸ hnoleg), hTk,
      partMult_gtShape_eq_tableauLegCountLt_add_one T hrc1 hTk hnoleg]

/-- **Box-by-box formula for Macdonald's $\psi_T$**: for every bounded semistandard Young tableau
`T : TauCeti.BoundedSSYT n μ`, $\psi_T = \prod_{b \in \mu} \psi_T(b)$. -/
theorem psiBoundedSSYT_eq_prod_box {μ : YoungDiagram} (T : TauCeti.BoundedSSYT n μ) :
    psiBoundedSSYT T = ∏ b ∈ μ.cells, psiTableauBox T b := by
  rw [psiBoundedSSYT_def, prod_cells_psiTableauBox]
  have hmaps : ∀ b ∈ μ.cells.filter (fun b ↦ (b.1, b.2 + 1) ∈ μ),
      T.1 b.1 (b.2 + 1) ∈ Finset.range n := fun b hb ↦
    Finset.mem_range.mpr (T.2 b.1 (b.2 + 1) (Finset.mem_filter.mp hb).2)
  rw [← Finset.prod_fiberwise_of_maps_to hmaps]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [psiStrip_gtShape_eq_prod_fiber T k, Finset.filter_filter]

/-- Number of entries in column `F` at rows strictly below `r` that are `< i`
($\mathrm{leg}_T(b, < i)$). -/
def legCountLt (F : Finset (Fin n)) (r : ℕ) (i : Fin n) : ℕ :=
  (Finset.univ.filter fun q : Fin F.card ↦ r < q.1 ∧ Equiv.Perm.sortedGet F q < i).card

theorem legCountLt_def (F : Finset (Fin n)) (r : ℕ) (i : Fin n) :
    legCountLt F r i =
      (Finset.univ.filter fun q : Fin F.card ↦ r < q.1 ∧ Equiv.Perm.sortedGet F q < i).card := (rfl)

/-- Predicate stating that `i` appears in column `F` at row `r` or strictly below row `r`
($i \in T(\mathrm{Leg}_\lambda(b)) \cup \{T(b)\}$). -/
def inLegOrSelf (F : Finset (Fin n)) (r : ℕ) (i : Fin n) : Prop :=
  ∃ q : Fin F.card, r ≤ q.1 ∧ Equiv.Perm.sortedGet F q = i

@[simp]
theorem inLegOrSelf_iff (F : Finset (Fin n)) (r : ℕ) (i : Fin n) :
    inLegOrSelf F r i ↔ ∃ q : Fin F.card, r ≤ q.1 ∧ Equiv.Perm.sortedGet F q = i := Iff.rfl

/-- Decidability of `inLegOrSelf`. -/
instance instDecidableInLegOrSelf (F : Finset (Fin n)) (r : ℕ) (i : Fin n) :
    Decidable (inLegOrSelf F r i) :=
  decidable_of_iff _ (inLegOrSelf_iff F r i).symm

/-- The single-box factor $\psi_{F \otimes E}(\leftarrow E_r) \in \mathbb{Z}[t]$ for row `r` of an
adjacent column pair `(F, E)`. -/
noncomputable def psiBox (F E : Finset (Fin n)) (r : Fin E.card) : Polynomial ℤ :=
  if inLegOrSelf F r.1 (Equiv.Perm.sortedGet E r) then 1
  else 1 - Polynomial.X ^ (legCountLt F r.1 (Equiv.Perm.sortedGet E r) + 1)

theorem psiBox_def (F E : Finset (Fin n)) (r : Fin E.card) :
    psiBox F E r =
      if inLegOrSelf F r.1 (Equiv.Perm.sortedGet E r) then 1
      else 1 - Polynomial.X ^ (legCountLt F r.1 (Equiv.Perm.sortedGet E r) + 1) := (rfl)

/-- When `E_r` appears in `F` at or below row `r`, `psiBox F E r = 1`. -/
theorem psiBox_of_inLegOrSelf {F E : Finset (Fin n)} {r : Fin E.card}
    (h : inLegOrSelf F r.1 (Equiv.Perm.sortedGet E r)) : psiBox F E r = 1 := by
  rw [psiBox_def]; split_ifs; rfl

/-- When `E_r` does not appear in `F` at or below row `r`,
`psiBox F E r = 1 - X ^ (legCountLt + 1)`. -/
theorem psiBox_of_not_inLegOrSelf {F E : Finset (Fin n)} {r : Fin E.card}
    (h : ¬ inLegOrSelf F r.1 (Equiv.Perm.sortedGet E r)) :
    psiBox F E r = 1 - Polynomial.X ^ (legCountLt F r.1 (Equiv.Perm.sortedGet E r) + 1) := by
  rw [psiBox_def]; split_ifs; rfl

/-- The column-pair polynomial $\psi_{F \otimes E} \in \mathbb{Z}[t]$: the product of `psiBox F E r`
over all rows `r` of `E` when `ColPairSSYT F E`, and `0` otherwise. -/
noncomputable def psiColPair (F E : Finset (Fin n)) : Polynomial ℤ :=
  if ColPairSSYT F E then ∏ r : Fin E.card, psiBox F E r else 0

theorem psiColPair_def (F E : Finset (Fin n)) :
    psiColPair F E = if ColPairSSYT F E then ∏ r : Fin E.card, psiBox F E r else 0 := (rfl)

/-- Evaluation of `psiColPair` on a semistandard column pair. -/
theorem psiColPair_of_ssyt {F E : Finset (Fin n)} (h : ColPairSSYT F E) :
    psiColPair F E = ∏ r : Fin E.card, psiBox F E r := by simp [psiColPair_def, h]

/-- Evaluation of `psiColPair` on a non-semistandard column pair. -/
theorem psiColPair_of_not_ssyt {F E : Finset (Fin n)} (h : ¬ ColPairSSYT F E) :
    psiColPair F E = 0 := by simp [psiColPair_def, h]

private theorem isChain_iff_getElem {α : Type*} {R : α → α → Prop} {L : List α} :
    L.IsChain R ↔ ∀ j : Fin (L.length - 1), R L[j.1] L[j.1 + 1] := by
  induction L with
  | nil => simp
  | cons a L ih =>
    cases L with
    | nil => simp
    | cons b L' =>
      rw [List.isChain_cons_cons, ih]
      exact ⟨fun ⟨hab, hrest⟩ ⟨j, hj⟩ ↦ by
        cases j with | zero => exact hab | succ j => exact hrest ⟨j, by simp at hj ⊢; omega⟩,
        fun h ↦ ⟨h ⟨0, by simp⟩, fun ⟨j, hj⟩ ↦ h ⟨j + 1, by simp at hj ⊢; omega⟩⟩⟩

private theorem length_eq_rowLen_of_map_card {lam : Fin n → ℕ} {hlam : Antitone lam}
    {T : List (Finset (Fin n))} (hT : T.map Finset.card = colLensOfWeight lam hlam) :
    T.length = (youngDiagramOfWeight lam hlam).rowLen 0 := by
  have h := congrArg List.length hT
  rwa [List.length_map, length_colLensOfWeight_eq_rowLen] at h

private theorem card_getElem_eq_colLen {lam : Fin n → ℕ} {hlam : Antitone lam}
    {T : List (Finset (Fin n))} (hT : T.map Finset.card = colLensOfWeight lam hlam)
    {c : ℕ} (hc : c < T.length) :
    T[c].card = (youngDiagramOfWeight lam hlam).colLen c := by
  have hc' : c < (colLensOfWeight lam hlam).length := by
    rw [length_colLensOfWeight_eq_rowLen, ← length_eq_rowLen_of_map_card hT]; exact hc
  have h := congrArg (fun L ↦ L[c]?) hT
  rw [List.getElem?_eq_getElem (by simpa using hc), List.getElem_map,
    List.getElem?_eq_getElem hc', getElem_colLensOfWeight lam hlam hc'] at h
  exact Option.some.inj h

/-- **Column-by-column product formula**: for every filling `T` of partition shape,
`psiFilling T` is the product of `psiColPair T[j] T[j + 1]` over adjacent columns. -/
theorem psiFilling_eq_prod_psiColPair {T : List (Finset (Fin n))} (hpart : IsPartitionShape T) :
    psiFilling T =
      ∏ j : Fin (T.length - 1),
        psiColPair (T[j.1]'(by omega)) (T[j.1 + 1]'(by omega)) := by
  by_cases hss : IsSemistandard T
  · simp only [psiFilling_def, hpart, hss, and_self, ↓reduceDIte]
    set lam := fillingShape T
    set hlam := antitone_fillingShape T
    set μ := youngDiagramOfWeight lam hlam
    have hmap := map_card_eq_colLensOfWeight_fillingShape hpart
    set B : TauCeti.BoundedSSYT n μ := ssytEquivBoundedSSYT lam hlam ⟨T, hmap, hss⟩
    have hTlen : T.length = μ.rowLen 0 := length_eq_rowLen_of_map_card hmap
    rw [psiBoundedSSYT_eq_prod_box B, prod_cells_psiTableauBox]
    have hpair : ∀ j : Fin (T.length - 1),
        ColPairSSYT (T[j.1]'(by omega)) (T[j.1 + 1]'(by omega)) :=
      isChain_iff_getElem.mp ((isSemistandard_def T).mp hss)
    have hcol : ∀ j : Fin (T.length - 1),
        psiColPair (T[j.1]'(by omega)) (T[j.1 + 1]'(by omega)) =
          ∏ r : Fin (T[j.1 + 1]'(by omega)).card,
            psiBox (T[j.1]'(by omega)) (T[j.1 + 1]'(by omega)) r :=
      fun j ↦ psiColPair_of_ssyt (hpair j)
    simp_rw [hcol]
    rw [← Fintype.prod_sigma fun (p : Σ j : Fin (T.length - 1), Fin (T[j.1 + 1]'(by omega)).card) ↦
      psiBox (T[p.1.1]'(by omega)) (T[p.1.1 + 1]'(by omega)) p.2]
    symm
    refine Finset.prod_bij
      (fun (p : Σ j : Fin (T.length - 1), Fin (T[j.1 + 1]'(by omega)).card) _ ↦ (p.2.1, p.1.1))
      ?_ ?_ ?_ ?_
    · intro ⟨j, r⟩ _
      have hc1 : j.1 + 1 < T.length := by omega
      have hmem1 : (r.1, j.1 + 1) ∈ μ :=
        YoungDiagram.mem_iff_lt_colLen.mpr (card_getElem_eq_colLen hmap hc1 ▸ r.2)
      have hmem0 : (r.1, j.1) ∈ μ := μ.up_left_mem le_rfl (Nat.le_succ _) hmem1
      exact Finset.mem_filter.mpr ⟨by rwa [YoungDiagram.mem_cells], hmem1⟩
    · intro ⟨j₁, r₁⟩ _ ⟨j₂, r₂⟩ _ heq
      obtain ⟨hr, hj⟩ := Prod.mk.inj heq
      have hj' : j₁ = j₂ := Fin.ext hj; subst hj'
      exact Sigma.ext rfl (heq_of_eq (Fin.ext hr))
    · intro ⟨r, c⟩ hb
      obtain ⟨_, hrc1⟩ := Finset.mem_filter.mp hb
      have hc1_lt : c + 1 < T.length := hTlen ▸ lt_of_lt_of_le
        (YoungDiagram.mem_iff_lt_rowLen.mp hrc1) (μ.rowLen_anti 0 r (Nat.zero_le r))
      have hr_lt : r < (T[c + 1]'hc1_lt).card :=
        (card_getElem_eq_colLen hmap hc1_lt).symm ▸ YoungDiagram.mem_iff_lt_colLen.mp hrc1
      exact ⟨⟨⟨c, by omega⟩, ⟨r, hr_lt⟩⟩, Finset.mem_univ _, rfl⟩
    · intro ⟨j, r⟩ _
      have hc0 : j.1 < T.length := by omega
      have hc1 : j.1 + 1 < T.length := by omega
      have hcard0 := card_getElem_eq_colLen hmap hc0
      have hcard1 := card_getElem_eq_colLen hmap hc1
      have hrc1 : (r.1, j.1 + 1) ∈ μ := YoungDiagram.mem_iff_lt_colLen.mpr (hcard1 ▸ r.2)
      have hB1 : B.1 r.1 (j.1 + 1) = (Equiv.Perm.sortedGet (T[j.1 + 1]'hc1) r).1 :=
        ssytEquivBoundedSSYT_apply_mem lam hlam ⟨T, hmap, hss⟩ hrc1 hc1 r.2
      have hin : inTableauLegOrSelf B.1 (r.1, j.1) (B.1 r.1 (j.1 + 1)) ↔
          inLegOrSelf (T[j.1]'hc0) r.1 (Equiv.Perm.sortedGet (T[j.1 + 1]'hc1) r) := by
        rw [inTableauLegOrSelf_iff, inLegOrSelf_iff, hB1, ← hcard0]
        constructor
        · rintro ⟨q, hqI, hBq⟩
          obtain ⟨hq1, hq2⟩ := Finset.mem_Ico.mp hqI
          have hqc : (q, j.1) ∈ μ := YoungDiagram.mem_iff_lt_colLen.mpr (hcard0 ▸ hq2)
          rw [ssytEquivBoundedSSYT_apply_mem lam hlam ⟨T, hmap, hss⟩ hqc hc0 hq2] at hBq
          exact ⟨⟨q, hq2⟩, hq1, Fin.ext hBq⟩
        · rintro ⟨q, hq1, hqeq⟩
          have hqc : (q.1, j.1) ∈ μ := YoungDiagram.mem_iff_lt_colLen.mpr (hcard0 ▸ q.2)
          refine ⟨q.1, Finset.mem_Ico.mpr ⟨hq1, q.2⟩, ?_⟩
          rw [ssytEquivBoundedSSYT_apply_mem lam hlam ⟨T, hmap, hss⟩ hqc hc0 q.2]
          exact congrArg Fin.val hqeq
      have hleg : tableauLegCountLt B.1 (r.1, j.1) (B.1 r.1 (j.1 + 1)) =
          legCountLt (T[j.1]'hc0) r.1 (Equiv.Perm.sortedGet (T[j.1 + 1]'hc1) r) := by
        rw [tableauLegCountLt_def, legCountLt_def, hB1, ← hcard0]
        refine Finset.card_bij (fun q hq ↦ ⟨q, (Finset.mem_Ioo.mp (Finset.mem_filter.mp hq).1).2⟩)
          (fun q hq ↦ by
            obtain ⟨hqI, hBq⟩ := Finset.mem_filter.mp hq
            obtain ⟨hq1, hq2⟩ := Finset.mem_Ioo.mp hqI
            have hqc : (q, j.1) ∈ μ := YoungDiagram.mem_iff_lt_colLen.mpr (hcard0 ▸ hq2)
            rw [ssytEquivBoundedSSYT_apply_mem lam hlam ⟨T, hmap, hss⟩ hqc hc0 hq2] at hBq
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq1, Fin.lt_def.mpr hBq⟩)
          (fun _ _ _ _ h ↦ congrArg Fin.val h)
          (fun q hq ↦ by
            obtain ⟨hq1, hqlt⟩ := (Finset.mem_filter.mp hq).2
            have hqc : (q.1, j.1) ∈ μ := YoungDiagram.mem_iff_lt_colLen.mpr (hcard0 ▸ q.2)
            refine ⟨q.1, Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hq1, q.2⟩, ?_⟩, rfl⟩
            rw [ssytEquivBoundedSSYT_apply_mem lam hlam ⟨T, hmap, hss⟩ hqc hc0 q.2]
            exact Fin.lt_def.mp hqlt)
      dsimp only
      by_cases hL : inLegOrSelf (T[j.1]'hc0) r.1 (Equiv.Perm.sortedGet (T[j.1 + 1]'hc1) r)
      · rw [psiBox_of_inLegOrSelf hL, psiTableauBox_of_neg (fun h ↦ h.2 (hin.mpr hL))]
      · rw [psiBox_of_not_inLegOrSelf hL, psiTableauBox_of_pos hrc1 (mt hin.mp hL), hleg]
  · rw [psiFilling_of_not_isSemistandard hss]
    rw [isSemistandard_def, isChain_iff_getElem] at hss; push Not at hss
    obtain ⟨j₀, hj₀⟩ := hss
    exact (Finset.prod_eq_zero (Finset.mem_univ j₀) (psiColPair_of_not_ssyt hj₀)).symm

/-- On a two-column filling `[F, E]` with `1 ≤ E.card`, `psiFilling [F, E]` agrees with
`psiColPair F E`. -/
theorem psiFilling_twoCol_eq_psiColPair (F E : Finset (Fin n)) (hE : 1 ≤ E.card) :
    psiFilling [F, E] = psiColPair F E := by
  by_cases hFE : ColPairSSYT F E
  · have hpart : IsPartitionShape [F, E] := by
      rw [isPartitionShape_cons, isPartitionShape_singleton]
      exact ⟨hE.trans hFE.card_le,
        fun C hC ↦ by rw [List.mem_singleton] at hC; subst hC; exact hFE.card_le, hE⟩
    rw [psiFilling_eq_prod_psiColPair hpart]; simp
  · rw [psiColPair_of_not_ssyt hFE, psiFilling_of_not_isSemistandard]; simpa using hFE

@[simp]
theorem psiFilling_singleton {C : Finset (Fin n)} (hC : 1 ≤ C.card) : psiFilling [C] = 1 := by
  rw [psiFilling_eq_prod_psiColPair ((isPartitionShape_singleton C).mpr hC)]; simp

end BoxByBox

/-! ### Klostermann recursions and uniqueness -/

section KlostermannRecursions

variable {n : ℕ}

private theorem prod_fin_cast {M : Type*} [CommMonoid M] {a b : ℕ} (hab : a = b) (f : Fin a → M) :
    ∏ r : Fin a, f r = ∏ r : Fin b, f (r.cast hab.symm) := by subst hab; rfl

private theorem prod_erase_fin_cast {M : Type*} [CommMonoid M] {a b : ℕ} (hab : a = b)
    (r₀ : Fin b) (f : Fin a → M) :
    ∏ r ∈ Finset.univ.erase (r₀.cast hab.symm), f r =
      ∏ r ∈ Finset.univ.erase r₀, f (r.cast hab.symm) := by subst hab; rfl

private theorem card_filter_fin_cast {a b : ℕ} (hab : a = b) (P : Fin a → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card =
      (Finset.univ.filter fun q : Fin b ↦ P (q.cast hab.symm)).card := by subst hab; rfl

private theorem exists_fin_cast {a b : ℕ} (hab : a = b) (P : Fin a → Prop) :
    (∃ q : Fin a, P q) ↔ ∃ q : Fin b, P (q.cast hab.symm) := by subst hab; rfl

/-- **Klostermann product formula**: for a partition-shape filling `T = [C_r, …, C_1]`,
$\psi_T = \prod_{j=1}^{r-1} \psi_{C_{j+1} \otimes C_j}$. -/
theorem psiFilling_eq_prod_twoCol {T : List (Finset (Fin n))} (hpart : IsPartitionShape T) :
    psiFilling T =
      ∏ j : Fin (T.length - 1), psiFilling [T[j.1]'(by omega), T[j.1 + 1]'(by omega)] := by
  rw [psiFilling_eq_prod_psiColPair hpart]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hmem : T[j.1 + 1]'(by omega) ∈ T := List.getElem_mem _
  exact (psiFilling_twoCol_eq_psiColPair _ _ (((isPartitionShape_def T).mp hpart).1 _ hmem)).symm

/-- Recursive splitting off the leftmost column of a partition-shape filling `F :: E :: S`. -/
theorem psiFilling_cons_cons {F E : Finset (Fin n)} {S : List (Finset (Fin n))}
    (hpart : IsPartitionShape (F :: E :: S)) :
    psiFilling (F :: E :: S) = psiFilling [F, E] * psiFilling (E :: S) := by
  have hpart' : IsPartitionShape (E :: S) := ((isPartitionShape_cons F (E :: S)).mp hpart).2.2
  rw [psiFilling_eq_prod_twoCol hpart, psiFilling_eq_prod_twoCol hpart',
    prod_fin_cast (show (F :: E :: S).length - 1 = S.length + 1 by simp), Fin.prod_univ_succ,
    prod_fin_cast (show (E :: S).length - 1 = S.length by simp)]
  congr 1

/-- Vanishing of `psiFilling [F, E]` when `F ⊗ E` is not semistandard. -/
theorem psiFilling_twoCol_of_not_ssyt {F E : Finset (Fin n)} (h : ¬ ColPairSSYT F E) :
    psiFilling [F, E] = 0 :=
  psiFilling_of_not_isSemistandard (by simpa using h)

/-- For `a ≤ n` and a semistandard pair `F ⊗ hwCol n a`, `psiColPair F (hwCol n a) = 1`. -/
theorem psiColPair_hwCol {F : Finset (Fin n)} {a : ℕ} (ha : a ≤ n)
    (hFE : ColPairSSYT F (hwCol n a)) :
    psiColPair F (hwCol n a) = 1 := by
  rw [psiColPair_of_ssyt hFE]
  refine Finset.prod_eq_one fun r _ ↦ psiBox_of_inLegOrSelf ?_
  obtain ⟨hle, hrow⟩ := (colPairSSYT_def F (hwCol n a)).mp hFE
  let q : Fin F.card := ⟨r.1, lt_of_lt_of_le r.2 hle⟩
  have h1 : (Equiv.Perm.sortedGet F q).1 ≤ r.1 := by
    have := hrow r; rwa [Fin.le_def, sortedGet_hwCol ha r] at this
  have h2 : r.1 ≤ (Equiv.Perm.sortedGet F q).1 := le_val_sortedGet F q
  exact ⟨q, le_rfl, Fin.ext (by rw [sortedGet_hwCol ha r]; omega)⟩

/-- Normalization of `psiFilling [F, hwCol n a]` on a semistandard pair with highest-weight right
column (`1 ≤ a ≤ n`). -/
theorem psiFilling_twoCol_hwCol {F : Finset (Fin n)} {a : ℕ} (ha1 : 1 ≤ a) (han : a ≤ n)
    (hFE : ColPairSSYT F (hwCol n a)) :
    psiFilling [F, hwCol n a] = 1 := by
  rw [psiFilling_twoCol_eq_psiColPair F (hwCol n a) (by have := card_hwCol han; omega),
    psiColPair_hwCol han hFE]

/-- The highest-weight tableau `T^0_λ` has `psiFilling (hwTableau lam hlam) = 1`. -/
theorem psiFilling_hwTableau (lam : Fin n → ℕ) (hlam : Antitone lam) :
    psiFilling (hwTableau lam hlam) = 1 := by
  rw [psiFilling_eq_prod_psiColPair (isPartitionShape_hwTableau lam hlam)]
  refine Finset.prod_eq_one fun j _ ↦ ?_
  have hj1 : j.1 + 1 < (hwTableau lam hlam).length := by omega
  have hj1' : j.1 + 1 < (colLensOfWeight lam hlam).length := by simpa [hwTableau_def] using hj1
  have hget1 : (hwTableau lam hlam)[j.1 + 1] =
      hwCol n ((colLensOfWeight lam hlam)[j.1 + 1]) := by simp [hwTableau_def]
  have hkn : (colLensOfWeight lam hlam)[j.1 + 1] ≤ n :=
    (mem_colLensOfWeight_bounds hlam (List.getElem_mem hj1')).2
  have hss : ColPairSSYT ((hwTableau lam hlam)[j.1]'(by omega))
      ((hwTableau lam hlam)[j.1 + 1]'hj1) :=
    isChain_iff_getElem.mp ((isSemistandard_def _).mp (isSemistandard_hwTableau lam hlam)) j
  rw [hget1] at hss ⊢; exact psiColPair_hwCol hkn hss

/-! #### Sorted entries under adjacent transpositions -/

private theorem sortedGet_colAct_transposition {j : Fin (n - 1)} {C : Finset (Fin n)}
    (h : ¬ (strand j ∈ C ∧ strandSucc j ∈ C)) (r : Fin (colAct (transposition j) C).card) :
    Equiv.Perm.sortedGet (colAct (transposition j) C) r =
      transposition j (Equiv.Perm.sortedGet C (r.cast (card_colAct (transposition j) C))) := by
  have hcard := card_colAct (transposition j) C
  let f : Fin (colAct (transposition j) C).card → Fin n :=
    fun x ↦ transposition j (Equiv.Perm.sortedGet C (x.cast hcard))
  have hf_mem : ∀ x, f x ∈ colAct (transposition j) C := fun x ↦ by
    rw [mem_colAct_transposition, ← Equiv.Perm.mul_apply, transposition_mul_self,
      Equiv.Perm.one_apply]
    exact Equiv.Perm.sortedGet_mem C _
  have hf_mono : StrictMono f := fun x y hxy ↦ by
    have hxy' : (x.cast hcard).1 < (y.cast hcard).1 := by
      simp only [Fin.val_cast]; exact Fin.lt_def.mp hxy
    have hlt := Equiv.Perm.sortedGet_strictMono C (Fin.lt_def.mpr hxy')
    by_contra hge
    rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hgt
    · exact absurd ((transposition j).injective heq) (ne_of_gt hlt)
    · obtain ⟨h1, h2⟩ := eq_strand_of_transposition_lt hlt hgt
      exact h ⟨h1 ▸ Equiv.Perm.sortedGet_mem C _, h2 ▸ Equiv.Perm.sortedGet_mem C _⟩
  rw [Equiv.Perm.sortedGet_def, ← Finset.orderEmbOfFin_unique rfl hf_mem hf_mono]

private theorem sortedGet_colAct_transposition_cast {j : Fin (n - 1)} {C : Finset (Fin n)}
    (h : ¬ (strand j ∈ C ∧ strandSucc j ∈ C)) (r : Fin C.card) :
    Equiv.Perm.sortedGet (colAct (transposition j) C)
        (r.cast (card_colAct (transposition j) C).symm) =
      transposition j (Equiv.Perm.sortedGet C r) := by
  rw [sortedGet_colAct_transposition h, Fin.cast_cast, Fin.cast_eq_self]

private theorem exists_sortedGet_eq {C : Finset (Fin n)} {x : Fin n} (hx : x ∈ C) :
    ∃ r : Fin C.card, Equiv.Perm.sortedGet C r = x := by
  have hmem : x ∈ Finset.univ.map (C.orderEmbOfFin rfl).toEmbedding := by
    rwa [Finset.map_orderEmbOfFin_univ]
  obtain ⟨r, -, rfl⟩ := Finset.mem_map.mp hmem
  exact ⟨r, by rw [Equiv.Perm.sortedGet_def]; rfl⟩

private theorem transposition_apply_of_ne {j : Fin (n - 1)} {x : Fin n}
    (h1 : x ≠ strand j) (h2 : x ≠ strandSucc j) : transposition j x = x := by
  rw [transposition_eq_swap, Equiv.swap_apply_of_ne_of_ne h1 h2]

private theorem sortedGet_colAct_eq_of_ne {j : Fin (n - 1)} {E : Finset (Fin n)}
    (hE1 : strand j ∉ E) {r r₀ : Fin E.card} (hr₀ : Equiv.Perm.sortedGet E r₀ = strandSucc j)
    (hr : r ≠ r₀) :
    Equiv.Perm.sortedGet (colAct (transposition j) E)
        (r.cast (card_colAct (transposition j) E).symm) = Equiv.Perm.sortedGet E r := by
  rw [sortedGet_colAct_transposition_cast (fun h ↦ hE1 h.1)]
  exact transposition_apply_of_ne (fun h ↦ hE1 (h ▸ Equiv.Perm.sortedGet_mem E r))
    (fun h ↦ hr ((Equiv.Perm.sortedGet_strictMono E).injective (h.trans hr₀.symm)))

private theorem colPairSSYT_right_transposition {j : Fin (n - 1)} {F E : Finset (Fin n)}
    (hFE : ColPairSSYT F E) (hE1 : strand j ∉ E)
    {r₀ : Fin E.card} (hr₀ : Equiv.Perm.sortedGet E r₀ = strandSucc j)
    {q₀ : Fin F.card} (hq₀ : Equiv.Perm.sortedGet F q₀ = strand j) (hrq : r₀.1 ≤ q₀.1) :
    ColPairSSYT F (colAct (transposition j) E) := by
  obtain ⟨hcard, hrow⟩ := (colPairSSYT_def F E).mp hFE
  rw [colPairSSYT_def]
  refine ⟨by simpa using hcard, fun r ↦ ?_⟩
  set r' := r.cast (card_colAct (transposition j) E)
  rw [show r = r'.cast (card_colAct (transposition j) E).symm by simp [r']]
  rcases eq_or_ne r' r₀ with rfl | hr
  · rw [sortedGet_colAct_transposition_cast (fun h ↦ hE1 h.1), hr₀,
      transposition_apply_strandSucc, ← hq₀, Equiv.Perm.sortedGet_le_iff]
    exact hrq
  · rw [sortedGet_colAct_eq_of_ne hE1 hr₀ hr]; exact hrow r'

private theorem transposition_lt_iff_of_ne_strand {j : Fin (n - 1)} {x y : Fin n}
    (hx : x ≠ strand j) (hy : y ≠ strand j) :
    transposition j x < transposition j y ↔ x < y := by
  refine ⟨fun hlt ↦ ?_, fun hlt ↦ ?_⟩
  · rcases lt_trichotomy x y with h | rfl | h
    · exact h
    · exact absurd rfl (ne_of_lt hlt)
    · exact absurd (eq_strand_of_transposition_lt h hlt).1 hy
  · by_contra hge
    rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hgt
    · exact absurd ((transposition j).injective heq) (ne_of_gt hlt)
    · exact hx (eq_strand_of_transposition_lt hlt hgt).1

private theorem transposition_lt_iff_of_target_notMem {j : Fin (n - 1)} (x : Fin n) {k : Fin n}
    (hk1 : k ≠ strand j) (hk2 : k ≠ strandSucc j) :
    transposition j x < k ↔ x < k := by
  have hjk : k.1 ≠ j.1 ∧ k.1 ≠ j.1 + 1 :=
    ⟨fun h ↦ hk1 (Fin.ext (by simpa [val_strand] using h)),
     fun h ↦ hk2 (Fin.ext (by simpa [val_strandSucc] using h))⟩
  simp only [Fin.lt_def, val_transposition_apply]; split_ifs <;> omega

private theorem psiBox_colAct_of_ne {j : Fin (n - 1)} {F E : Finset (Fin n)}
    (hF : ¬ (strand j ∈ F ∧ strandSucc j ∈ F)) (hE1 : strand j ∉ E)
    {r : Fin E.card} (hr : Equiv.Perm.sortedGet E r ≠ strandSucc j) :
    psiBox (colAct (transposition j) F) (colAct (transposition j) E)
        (r.cast (card_colAct (transposition j) E).symm) = psiBox F E r := by
  set k := Equiv.Perm.sortedGet E r
  have hk1 : k ≠ strand j := fun h ↦ hE1 (h ▸ Equiv.Perm.sortedGet_mem E r)
  have htk : transposition j k = k := transposition_apply_of_ne hk1 hr
  have hEk : Equiv.Perm.sortedGet (colAct (transposition j) E)
      (r.cast (card_colAct (transposition j) E).symm) = k := by
    rw [sortedGet_colAct_transposition_cast (fun h ↦ hE1 h.1), htk]
  have hin : inLegOrSelf (colAct (transposition j) F) r.1 k ↔ inLegOrSelf F r.1 k := by
    rw [inLegOrSelf_iff, inLegOrSelf_iff, exists_fin_cast (card_colAct (transposition j) F)]
    refine exists_congr fun q ↦ and_congr (by simp [Fin.val_cast]) ?_
    rw [sortedGet_colAct_transposition_cast hF, ← htk, (transposition j).injective.eq_iff, htk]
  have hleg : legCountLt (colAct (transposition j) F) r.1 k = legCountLt F r.1 k := by
    rw [legCountLt_def, legCountLt_def, card_filter_fin_cast (card_colAct (transposition j) F)]
    congr 1; ext q
    rw [Finset.mem_filter, Finset.mem_filter, Fin.val_cast,
      sortedGet_colAct_transposition_cast hF,
      transposition_lt_iff_of_target_notMem (Equiv.Perm.sortedGet F q) hk1 hr]
  by_cases hL : inLegOrSelf F r.1 k
  · rw [psiBox_of_inLegOrSelf hL,
      psiBox_of_inLegOrSelf (by simpa [Fin.val_cast, hEk] using hin.mpr hL)]
  · rw [psiBox_of_not_inLegOrSelf hL,
      psiBox_of_not_inLegOrSelf (by simpa [Fin.val_cast, hEk] using mt hin.mp hL),
      Fin.val_cast, hEk, hleg]

/-! #### Case analysis for Klostermann's two-column recursion -/

private theorem psiColPair_rec_of_notMem {j : Fin (n - 1)} {F E : Finset (Fin n)}
    (hFE : ColPairSSYT F E) (hE1 : strand j ∉ E) (hF1 : strand j ∉ F) :
    psiColPair F E = psiColPair (colAct (transposition j) F) (colAct (transposition j) E) := by
  have hF_not : ¬ (strand j ∈ F ∧ strandSucc j ∈ F) := fun h ↦ hF1 h.1
  have hE_not : ¬ (strand j ∈ E ∧ strandSucc j ∈ E) := fun h ↦ hE1 h.1
  obtain ⟨hcard, hrow⟩ := (colPairSSYT_def F E).mp hFE
  have hFE' : ColPairSSYT (colAct (transposition j) F) (colAct (transposition j) E) := by
    rw [colPairSSYT_def]
    refine ⟨by simpa using hcard, fun r ↦ ?_⟩
    rw [sortedGet_colAct_transposition hF_not, sortedGet_colAct_transposition hE_not]
    rcases eq_or_lt_of_le (hrow (r.cast (card_colAct (transposition j) E))) with heq | hlt
    · exact le_of_eq (congrArg (transposition j) heq)
    · exact le_of_lt ((transposition_lt_iff_of_ne_strand
        (fun h ↦ hF1 (h ▸ Equiv.Perm.sortedGet_mem F _))
        (fun h ↦ hE1 (h ▸ Equiv.Perm.sortedGet_mem E _))).mpr hlt)
  rw [psiColPair_of_ssyt hFE, psiColPair_of_ssyt hFE',
    prod_fin_cast (card_colAct (transposition j) E)]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  set y := Equiv.Perm.sortedGet E r
  have hy_ne : y ≠ strand j := fun h ↦ hE1 (h ▸ Equiv.Perm.sortedGet_mem E r)
  have hEy := sortedGet_colAct_transposition_cast hE_not r
  have hin : inLegOrSelf F r.1 y ↔
      inLegOrSelf (colAct (transposition j) F) r.1 (transposition j y) := by
    rw [inLegOrSelf_iff, inLegOrSelf_iff, exists_fin_cast (card_colAct (transposition j) F)]
    refine exists_congr fun q ↦ and_congr (by simp [Fin.val_cast]) ?_
    rw [sortedGet_colAct_transposition_cast hF_not, (transposition j).injective.eq_iff]
  have hleg : legCountLt F r.1 y =
      legCountLt (colAct (transposition j) F) r.1 (transposition j y) := by
    rw [legCountLt_def, legCountLt_def, card_filter_fin_cast (card_colAct (transposition j) F)]
    congr 1; ext q
    have hq_ne : Equiv.Perm.sortedGet F q ≠ strand j :=
      fun h ↦ hF1 (h ▸ Equiv.Perm.sortedGet_mem F q)
    rw [Finset.mem_filter, Finset.mem_filter, Fin.val_cast,
      sortedGet_colAct_transposition_cast hF_not, transposition_lt_iff_of_ne_strand hq_ne hy_ne]
  by_cases hL : inLegOrSelf F r.1 y
  · rw [psiBox_of_inLegOrSelf hL,
      psiBox_of_inLegOrSelf (by simpa [Fin.val_cast, hEy] using hin.mp hL)]
  · rw [psiBox_of_not_inLegOrSelf hL,
      psiBox_of_not_inLegOrSelf (by simpa [Fin.val_cast, hEy] using mt hin.mpr hL),
      Fin.val_cast, hEy, hleg]

private theorem psiColPair_rec_of_mem_mem {j : Fin (n - 1)} {F E : Finset (Fin n)}
    (hFE : ColPairSSYT F E) (hE1 : strand j ∉ E) (hE2 : strandSucc j ∈ E)
    (hF1 : strand j ∈ F) (hF2 : strandSucc j ∈ F) :
    psiColPair F E = psiColPair (colAct (transposition j) F) (colAct (transposition j) E) := by
  rw [colAct_transposition_eq_self_of_mem hF1 hF2]
  have hE_not : ¬ (strand j ∈ E ∧ strandSucc j ∈ E) := fun h ↦ hE1 h.1
  obtain ⟨r₀, hr₀⟩ := exists_sortedGet_eq hE2
  obtain ⟨q₀, hq₀⟩ := exists_sortedGet_eq hF1
  obtain ⟨q₁, hq₁⟩ := exists_sortedGet_eq hF2
  obtain ⟨hcard, hrow⟩ := (colPairSSYT_def F E).mp hFE
  have hq₀_lt_q₁ : q₀ < q₁ := (Equiv.Perm.sortedGet_lt_iff F q₀ q₁).mp
    (by rw [hq₀, hq₁, Fin.lt_def, val_strand, val_strandSucc]; omega)
  have hq₁_eq : q₁.1 = q₀.1 + 1 := by
    let q' : Fin F.card := ⟨q₀.1 + 1, lt_of_le_of_lt hq₀_lt_q₁ q₁.2⟩
    have hstep := Equiv.Perm.sortedGet_strictMono F
      (Fin.lt_def.mpr (Nat.lt_succ_self q₀.1) : q₀ < q')
    have hle : Equiv.Perm.sortedGet F q' ≤ Equiv.Perm.sortedGet F q₁ :=
      (Equiv.Perm.sortedGet_le_iff F q' q₁).mpr (Fin.le_def.mpr hq₀_lt_q₁)
    rw [hq₀, Fin.lt_def, val_strand] at hstep
    rw [hq₁, Fin.le_def, val_strandSucc] at hle
    have hq₁v : (Equiv.Perm.sortedGet F q₁).1 = j.1 + 1 := by rw [hq₁, val_strandSucc]
    exact (congrArg Fin.val ((Equiv.Perm.sortedGet_strictMono F).injective
      (Fin.ext (by omega) : Equiv.Perm.sortedGet F q' = Equiv.Perm.sortedGet F q₁))).symm
  have hr₀_le_q₁ : r₀.1 ≤ q₁.1 := by
    have h := hrow r₀; rwa [hr₀, ← hq₁, Equiv.Perm.sortedGet_le_iff] at h
  have hr₀_ne_q₁ : r₀.1 ≠ q₁.1 := by
    intro heq
    let p : Fin E.card := ⟨q₀.1, by omega⟩
    have hp_hi : Equiv.Perm.sortedGet E p < strandSucc j :=
      hr₀ ▸ Equiv.Perm.sortedGet_strictMono E (Fin.lt_def.mpr (by dsimp [p]; omega))
    have hp_lo : strand j ≤ Equiv.Perm.sortedGet E p := by
      have h := hrow p
      rwa [show (⟨p.1, lt_of_lt_of_le p.2 hcard⟩ : Fin F.card) = q₀ from Fin.ext rfl, hq₀] at h
    have hp_eq : Equiv.Perm.sortedGet E p = strand j := Fin.ext (by
      rw [Fin.lt_def, val_strandSucc] at hp_hi
      rw [Fin.le_def, val_strand] at hp_lo; rw [val_strand]; omega)
    exact hE1 (hp_eq ▸ Equiv.Perm.sortedGet_mem E p)
  have hr₀_le_q₀ : r₀.1 ≤ q₀.1 := by omega
  rw [psiColPair_of_ssyt hFE,
    psiColPair_of_ssyt (colPairSSYT_right_transposition hFE hE1 hr₀ hq₀ hr₀_le_q₀),
    prod_fin_cast (card_colAct (transposition j) E)]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  rcases eq_or_ne r r₀ with rfl | hr
  · rw [psiBox_of_inLegOrSelf ⟨q₁, by omega, hq₁.trans hr₀.symm⟩,
      psiBox_of_inLegOrSelf (by
        rw [Fin.val_cast, sortedGet_colAct_transposition_cast hE_not, hr₀,
          transposition_apply_strandSucc]
        exact ⟨q₀, hr₀_le_q₀, hq₀⟩)]
  · simp only [psiBox_def, Fin.val_cast, sortedGet_colAct_eq_of_ne hE1 hr₀ hr]

private theorem psiColPair_rec_of_mem_notMem {j : Fin (n - 1)} {F E : Finset (Fin n)}
    (hFE : ColPairSSYT F E) (hE1 : strand j ∉ E) (hE2 : strandSucc j ∈ E)
    (hF1 : strand j ∈ F) (hF2 : strandSucc j ∉ F) :
    psiColPair F E =
      Polynomial.X * psiColPair (colAct (transposition j) F) (colAct (transposition j) E) +
        (1 - Polynomial.X) * psiColPair F (colAct (transposition j) E) := by
  have hF_not : ¬ (strand j ∈ F ∧ strandSucc j ∈ F) := fun h ↦ hF2 h.2
  have hE_not : ¬ (strand j ∈ E ∧ strandSucc j ∈ E) := fun h ↦ hE1 h.1
  obtain ⟨r₀, hr₀⟩ := exists_sortedGet_eq hE2
  obtain ⟨q₀, hq₀⟩ := exists_sortedGet_eq hF1
  obtain ⟨hcard, hrow⟩ := (colPairSSYT_def F E).mp hFE
  have hr₀_le_q₀ : r₀.1 ≤ q₀.1 := by
    have hlt : Equiv.Perm.sortedGet F ⟨r₀.1, lt_of_lt_of_le r₀.2 hcard⟩ < strandSucc j :=
      lt_of_le_of_ne (hr₀ ▸ hrow r₀) (fun h ↦ hF2 (h ▸ Equiv.Perm.sortedGet_mem F _))
    have hle' : Equiv.Perm.sortedGet F ⟨r₀.1, lt_of_lt_of_le r₀.2 hcard⟩ ≤ strand j := by
      rw [Fin.lt_def, val_strandSucc] at hlt; rw [Fin.le_def, val_strand]; omega
    rwa [← hq₀, Equiv.Perm.sortedGet_le_iff] at hle'
  let r₀' : Fin (colAct (transposition j) E).card :=
    r₀.cast (card_colAct (transposition j) E).symm
  set P := ∏ r ∈ Finset.univ.erase r₀, psiBox F E r
  have hP_FsjE : ∏ r ∈ Finset.univ.erase r₀', psiBox F (colAct (transposition j) E) r = P := by
    rw [prod_erase_fin_cast (card_colAct (transposition j) E) r₀]
    refine Finset.prod_congr rfl fun r hr ↦ ?_
    simp only [psiBox_def, Fin.val_cast,
      sortedGet_colAct_eq_of_ne hE1 hr₀ (Finset.mem_erase.mp hr).1]
  have hbox_FsjE : psiBox F (colAct (transposition j) E) r₀' = 1 :=
    psiBox_of_inLegOrSelf (by
      simp only [r₀', Fin.val_cast, sortedGet_colAct_transposition_cast hE_not, hr₀,
        transposition_apply_strandSucc]
      exact ⟨q₀, hr₀_le_q₀, hq₀⟩)
  have hval_FsjE : psiColPair F (colAct (transposition j) E) = P := by
    rw [psiColPair_of_ssyt (colPairSSYT_right_transposition hFE hE1 hr₀ hq₀ hr₀_le_q₀),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀'), hbox_FsjE, one_mul, hP_FsjE]
  have hnoleg_FE : ¬ inLegOrSelf F r₀.1 (strandSucc j) := by
    rintro ⟨q, -, hq⟩; exact hF2 (hq ▸ Equiv.Perm.sortedGet_mem F q)
  have hval_FE : psiColPair F E =
      (1 - Polynomial.X ^ (legCountLt F r₀.1 (strandSucc j) + 1)) * P := by
    rw [psiColPair_of_ssyt hFE, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀),
      psiBox_of_not_inLegOrSelf (hr₀.symm ▸ hnoleg_FE), hr₀]
  rcases eq_or_lt_of_le hr₀_le_q₀ with heq | hlt
  · have hnot_ssyt : ¬ ColPairSSYT (colAct (transposition j) F) (colAct (transposition j) E) := by
      intro hss
      obtain ⟨hcard', hrow'⟩ := (colPairSSYT_def _ _).mp hss
      have h := hrow' r₀'
      rw [sortedGet_colAct_transposition hF_not,
        show r₀' = r₀.cast (card_colAct (transposition j) E).symm from rfl,
        sortedGet_colAct_transposition_cast hE_not, hr₀, transposition_apply_strandSucc] at h
      have hqeq : (⟨r₀'.1, lt_of_lt_of_le r₀'.2 hcard'⟩ :
          Fin (colAct (transposition j) F).card).cast (card_colAct (transposition j) F) = q₀ :=
        Fin.ext (by simpa [r₀', Fin.val_cast] using heq)
      rw [hqeq, hq₀, transposition_apply_strand, Fin.le_def, val_strandSucc, val_strand] at h
      omega
    have hleg0 : legCountLt F r₀.1 (strandSucc j) = 0 := by
      rw [legCountLt_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro q _ ⟨hq1, hq2⟩
      have hgt := hq₀ ▸ Equiv.Perm.sortedGet_strictMono F (Fin.lt_def.mpr (by omega) : q₀ < q)
      rw [Fin.lt_def, val_strand] at hgt; rw [Fin.lt_def, val_strandSucc] at hq2; omega
    rw [hval_FE, hleg0, psiColPair_of_not_ssyt hnot_ssyt, hval_FsjE]; ring
  · have hssyt' : ColPairSSYT (colAct (transposition j) F) (colAct (transposition j) E) := by
      rw [colPairSSYT_def]
      refine ⟨by simpa using hcard, fun r ↦ ?_⟩
      rw [sortedGet_colAct_transposition hF_not, sortedGet_colAct_transposition hE_not]
      set r₁ := r.cast (card_colAct (transposition j) E)
      set q₁ : Fin F.card := ⟨r.1, lt_of_lt_of_le (by simpa using r.2) hcard⟩
      change transposition j (Equiv.Perm.sortedGet F q₁) ≤
        transposition j (Equiv.Perm.sortedGet E r₁)
      rcases eq_or_ne r₁ r₀ with rfl | hr
      · have hltF : Equiv.Perm.sortedGet F q₁ < strand j :=
          hq₀ ▸ Equiv.Perm.sortedGet_strictMono F (Fin.lt_def.mpr hlt)
        rw [transposition_apply_of_ne (ne_of_lt hltF)
          (fun h ↦ hF2 (h ▸ Equiv.Perm.sortedGet_mem F _)), hr₀, transposition_apply_strandSucc]
        exact le_of_lt hltF
      · rw [transposition_apply_of_ne (fun h ↦ hE1 (h ▸ Equiv.Perm.sortedGet_mem E r₁))
          (fun h ↦ hr ((Equiv.Perm.sortedGet_strictMono E).injective (h.trans hr₀.symm)))]
        by_cases hq : q₁ = q₀
        · have hr_gt : r₀ < r₁ := Fin.lt_def.mpr (by
            have : q₁.1 = q₀.1 := congrArg Fin.val hq
            have : r₁.1 = q₁.1 := rfl; omega)
          rw [hq, hq₀, transposition_apply_strand]
          exact le_of_lt (hr₀ ▸ Equiv.Perm.sortedGet_strictMono E hr_gt)
        · rw [transposition_apply_of_ne
            (fun h ↦ hq ((Equiv.Perm.sortedGet_strictMono F).injective (h.trans hq₀.symm)))
            (fun h ↦ hF2 (h ▸ Equiv.Perm.sortedGet_mem F _))]
          exact hrow r₁
    have hP_sj : ∏ r ∈ Finset.univ.erase r₀',
        psiBox (colAct (transposition j) F) (colAct (transposition j) E) r = P := by
      rw [prod_erase_fin_cast (card_colAct (transposition j) E) r₀]
      refine Finset.prod_congr rfl fun r hr ↦ psiBox_colAct_of_ne hF_not hE1 fun h ↦
        (Finset.mem_erase.mp hr).1
          ((Equiv.Perm.sortedGet_strictMono E).injective (h.trans hr₀.symm))
    have hnoleg_sj : ¬ inLegOrSelf (colAct (transposition j) F) r₀.1 (strand j) := by
      rintro ⟨q, -, hq⟩
      have hmem := hq ▸ Equiv.Perm.sortedGet_mem (colAct (transposition j) F) q
      rw [mem_colAct_transposition, transposition_apply_strand] at hmem; exact hF2 hmem
    have hleg_sj : legCountLt (colAct (transposition j) F) r₀.1 (strand j) + 1 =
        legCountLt F r₀.1 (strandSucc j) := by
      rw [legCountLt_def, legCountLt_def, card_filter_fin_cast (card_colAct (transposition j) F)]
      set S₁ := Finset.univ.filter fun q : Fin F.card ↦
        r₀.1 < q.1 ∧ Equiv.Perm.sortedGet F q < strandSucc j
      have hq₀_mem : q₀ ∈ S₁ := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hlt, by rw [hq₀, Fin.lt_def, val_strand, val_strandSucc]; omega⟩
      rw [← Finset.card_erase_add_one hq₀_mem]
      congr 2; ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, Fin.val_cast,
        sortedGet_colAct_transposition_cast hF_not, S₁]
      rcases eq_or_ne q q₀ with rfl | hq
      · simp only [hq₀, transposition_apply_strand, Fin.lt_def, val_strand, val_strandSucc]; omega
      · have hne1 : Equiv.Perm.sortedGet F q ≠ strand j :=
          fun h ↦ hq ((Equiv.Perm.sortedGet_strictMono F).injective (h.trans hq₀.symm))
        rw [transposition_apply_of_ne hne1 (fun h ↦ hF2 (h ▸ Equiv.Perm.sortedGet_mem F q))]
        have : (Equiv.Perm.sortedGet F q).1 ≠ j.1 :=
          fun h ↦ hne1 (Fin.ext (by simpa [val_strand] using h))
        simp only [Fin.lt_def, val_strand, val_strandSucc]; omega
    have hE_r₀ : Equiv.Perm.sortedGet (colAct (transposition j) E) r₀' = strand j := by
      simp only [r₀', sortedGet_colAct_transposition_cast hE_not, hr₀,
        transposition_apply_strandSucc]
    have hbox_sj : psiBox (colAct (transposition j) F) (colAct (transposition j) E) r₀' =
        1 - Polynomial.X ^ (legCountLt (colAct (transposition j) F) r₀.1 (strand j) + 1) := by
      rw [psiBox_of_not_inLegOrSelf (by simpa [r₀', Fin.val_cast, hE_r₀] using hnoleg_sj), hE_r₀]
      rfl
    have hval_sj : psiColPair (colAct (transposition j) F) (colAct (transposition j) E) =
        (1 - Polynomial.X ^ (legCountLt (colAct (transposition j) F) r₀.1 (strand j) + 1)) * P := by
      rw [psiColPair_of_ssyt hssyt', ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀'),
        hbox_sj, hP_sj]
    rw [hval_FE, hval_sj, hval_FsjE, ← hleg_sj]
    set m := legCountLt (colAct (transposition j) F) r₀.1 (strand j)
    rw [show Polynomial.X ^ (m + 1 + 1) =
      (Polynomial.X : Polynomial ℤ) * Polynomial.X ^ (m + 1) by ring]; ring

/-- **Klostermann recursion for `psiColPair`**: if `ColPairSSYT F E` and `j ∉ E, j + 1 ∈ E`, then
`psiColPair F E` satisfies the two-branch recursion under `transposition j`. -/
theorem psiColPair_rec {j : Fin (n - 1)} {F E : Finset (Fin n)} (hFE : ColPairSSYT F E)
    (hE1 : strand j ∉ E) (hE2 : strandSucc j ∈ E) :
    psiColPair F E =
      if strand j ∈ F ∧ strandSucc j ∉ F then
        Polynomial.X * psiColPair (colAct (transposition j) F) (colAct (transposition j) E) +
          (1 - Polynomial.X) * psiColPair F (colAct (transposition j) E)
      else psiColPair (colAct (transposition j) F) (colAct (transposition j) E) := by
  split_ifs with h
  · exact psiColPair_rec_of_mem_notMem hFE hE1 hE2 h.1 h.2
  · by_cases hF1 : strand j ∈ F
    · exact psiColPair_rec_of_mem_mem hFE hE1 hE2 hF1 (by by_contra hnot; exact h ⟨hF1, hnot⟩)
    · exact psiColPair_rec_of_notMem hFE hE1 hF1

/-- **Klostermann's two-column recursion**: if `ColPairSSYT F E` and `strand j ∉ E`,
`strandSucc j ∈ E`, then `psiFilling [F, E]` satisfies Klostermann's two-branch recursion. -/
theorem psiFilling_twoCol_rec {j : Fin (n - 1)} {F E : Finset (Fin n)}
    (hFE : ColPairSSYT F E) (hE1 : strand j ∉ E) (hE2 : strandSucc j ∈ E) :
    psiFilling [F, E] =
      if strand j ∈ F ∧ strandSucc j ∉ F then
        Polynomial.X * psiFilling [colAct (transposition j) F, colAct (transposition j) E] +
          (1 - Polynomial.X) * psiFilling [F, colAct (transposition j) E]
      else psiFilling [colAct (transposition j) F, colAct (transposition j) E] := by
  have hE_pos : 1 ≤ E.card := Finset.card_pos.mpr ⟨strandSucc j, hE2⟩
  have hE'_pos : 1 ≤ (colAct (transposition j) E).card := by simpa using hE_pos
  rw [psiFilling_twoCol_eq_psiColPair F E hE_pos, psiFilling_twoCol_eq_psiColPair _ _ hE'_pos,
    psiFilling_twoCol_eq_psiColPair F _ hE'_pos, psiColPair_rec hFE hE1 hE2]

/-- First branch of Klostermann's recursion (`strand j ∈ F ∧ strandSucc j ∉ F`). -/
theorem psiFilling_twoCol_rec_of_mem_notMem {j : Fin (n - 1)} {F E : Finset (Fin n)}
    (hFE : ColPairSSYT F E) (hE1 : strand j ∉ E) (hE2 : strandSucc j ∈ E)
    (hF1 : strand j ∈ F) (hF2 : strandSucc j ∉ F) :
    psiFilling [F, E] =
      Polynomial.X * psiFilling [colAct (transposition j) F, colAct (transposition j) E] +
        (1 - Polynomial.X) * psiFilling [F, colAct (transposition j) E] := by
  rw [psiFilling_twoCol_rec hFE hE1 hE2]; simp [hF1, hF2]

/-- Second ("otherwise") branch of Klostermann's recursion
(`¬ (strand j ∈ F ∧ strandSucc j ∉ F)`). -/
theorem psiFilling_twoCol_rec_of_not_mem_notMem {j : Fin (n - 1)} {F E : Finset (Fin n)}
    (hFE : ColPairSSYT F E) (hE1 : strand j ∉ E) (hE2 : strandSucc j ∈ E)
    (hF : ¬ (strand j ∈ F ∧ strandSucc j ∉ F)) :
    psiFilling [F, E] = psiFilling [colAct (transposition j) F, colAct (transposition j) E] := by
  rw [psiFilling_twoCol_rec hFE hE1 hE2]; simp [hF]

/-- **Uniqueness of Klostermann recursions along any ring homomorphism**: for fixed
`1 ≤ a ≤ b ≤ n` and any ring homomorphism `φ : Polynomial ℤ →+* R`, any function `f` vanishing off
semistandard pairs, normalized to `1` on `hwCol n a`, and satisfying the two-branch recursion with
parameter `φ Polynomial.X` agrees with `φ (psiFilling [F, E])` on columns of lengths `b, a`. -/
theorem psiFilling_twoCol_unique_hom {R : Type*} [Ring R] (φ : Polynomial ℤ →+* R)
    {a b : ℕ} (ha1 : 1 ≤ a) (hab : a ≤ b) (hbn : b ≤ n) (f : Finset (Fin n) → Finset (Fin n) → R)
    (hnot : ∀ F E, F.card = b → E.card = a → ¬ ColPairSSYT F E → f F E = 0)
    (hhw : ∀ F, F.card = b → ColPairSSYT F (hwCol n a) → f F (hwCol n a) = 1)
    (hrec : ∀ F E (j : Fin (n - 1)), F.card = b → E.card = a → ColPairSSYT F E →
      strand j ∉ E → strandSucc j ∈ E →
      f F E =
        if strand j ∈ F ∧ strandSucc j ∉ F then
          φ Polynomial.X * f (colAct (transposition j) F) (colAct (transposition j) E) +
            (1 - φ Polynomial.X) * f F (colAct (transposition j) E)
        else f (colAct (transposition j) F) (colAct (transposition j) E))
    {F E : Finset (Fin n)} (hF : F.card = b) (hE : E.card = a) :
    f F E = φ (psiFilling [F, E]) := by
  suffices ∀ m (F E : Finset (Fin n)), colSum E = m → F.card = b → E.card = a →
      f F E = φ (psiFilling [F, E]) from this (colSum E) F E rfl hF hE
  intro m; refine Nat.strongRecOn m fun m ih F E hm hFb hEa ↦ ?_
  by_cases hFE : ColPairSSYT F E
  · by_cases hEhw : E = hwCol n a
    · subst hEhw; rw [hhw F hFb hFE, psiFilling_twoCol_hwCol ha1 (hab.trans hbn) hFE, map_one]
    · obtain ⟨j, hj1, hj2⟩ := exists_descent_of_ne_hwCol (hEa.symm ▸ hEhw)
      have hlt : colSum (colAct (transposition j) E) < m := hm ▸ colSum_transposition_lt hj1 hj2
      have ih1 := ih _ hlt (colAct (transposition j) F) (colAct (transposition j) E) rfl
        (by simp [hFb]) (by simp [hEa])
      have ih2 := ih _ hlt F (colAct (transposition j) E) rfl hFb (by simp [hEa])
      rw [hrec F E j hFb hEa hFE hj1 hj2, psiFilling_twoCol_rec hFE hj1 hj2, ih1, ih2]
      split_ifs <;> simp [map_add, map_mul, map_sub, map_one]
  · rw [hnot F E hFb hEa hFE, psiFilling_twoCol_of_not_ssyt hFE, map_zero]

/-- **Uniqueness of Klostermann recursions**: over any `Polynomial ℤ`-algebra `R`, any function
`f` vanishing off semistandard pairs, normalized to `1` on `hwCol n a`, and satisfying
Klostermann's two-branch recursion for `1 ≤ a ≤ b ≤ n` equals
`algebraMap (Polynomial ℤ) R (psiFilling [F, E])` on all columns `F, E` of lengths `b, a`. -/
theorem psiFilling_twoCol_unique {R : Type*} [CommRing R] [Algebra (Polynomial ℤ) R]
    {a b : ℕ} (ha1 : 1 ≤ a) (hab : a ≤ b) (hbn : b ≤ n) (f : Finset (Fin n) → Finset (Fin n) → R)
    (hnot : ∀ F E, F.card = b → E.card = a → ¬ ColPairSSYT F E → f F E = 0)
    (hhw : ∀ F, F.card = b → ColPairSSYT F (hwCol n a) → f F (hwCol n a) = 1)
    (hrec : ∀ F E (j : Fin (n - 1)), F.card = b → E.card = a → ColPairSSYT F E →
      strand j ∉ E → strandSucc j ∈ E →
      f F E =
        if strand j ∈ F ∧ strandSucc j ∉ F then
          algebraMap (Polynomial ℤ) R Polynomial.X *
              f (colAct (transposition j) F) (colAct (transposition j) E) +
            (1 - algebraMap (Polynomial ℤ) R Polynomial.X) * f F (colAct (transposition j) E)
        else f (colAct (transposition j) F) (colAct (transposition j) E))
    {F E : Finset (Fin n)} (hF : F.card = b) (hE : E.card = a) :
    f F E = algebraMap (Polynomial ℤ) R (psiFilling [F, E]) :=
  psiFilling_twoCol_unique_hom (algebraMap (Polynomial ℤ) R) ha1 hab hbn f hnot hhw hrec hF hE

/-! ### Three-variable example evaluations -/

private theorem colPairSSYT_singleton_iff {F : Finset (Fin n)} {k : Fin n} :
    ColPairSSYT F {k} ↔ ∃ x ∈ F, x ≤ k := by
  rw [colPairSSYT_def]
  refine ⟨fun ⟨hle, hrow⟩ ↦ ?_, fun ⟨x, hxF, hxk⟩ ↦ ?_⟩
  · let r : Fin ({k} : Finset (Fin n)).card := ⟨0, by simp⟩
    exact ⟨Equiv.Perm.sortedGet F ⟨0, lt_of_lt_of_le r.2 hle⟩, Equiv.Perm.sortedGet_mem F _,
      Finset.mem_singleton.mp (Equiv.Perm.sortedGet_mem {k} r) ▸ hrow r⟩
  · have hpos : ({k} : Finset (Fin n)).card ≤ F.card := by simpa using Finset.card_pos.mpr ⟨x, hxF⟩
    refine ⟨hpos, fun r ↦ ?_⟩
    have hr0 : r.1 = 0 := by have := r.2; simp at this; omega
    obtain ⟨q, hq⟩ := exists_sortedGet_eq hxF
    have hle : Equiv.Perm.sortedGet F ⟨r.1, lt_of_lt_of_le r.2 hpos⟩ ≤ Equiv.Perm.sortedGet F q :=
      (Equiv.Perm.sortedGet_le_iff F _ _).mpr (Fin.le_def.mpr (by dsimp only; omega))
    rw [Finset.mem_singleton.mp (Equiv.Perm.sortedGet_mem {k} r)]; exact hle.trans (hq ▸ hxk)

private theorem strand_fin3_zero : strand (n := 3) 0 = 0 := Fin.ext (val_strand 0)
private theorem strandSucc_fin3_zero : strandSucc (n := 3) 0 = 1 := Fin.ext (val_strandSucc 0)
private theorem strand_fin3_one : strand (n := 3) 1 = 1 := Fin.ext (val_strand 1)
private theorem strandSucc_fin3_one : strandSucc (n := 3) 1 = 2 := Fin.ext (val_strandSucc 1)

private theorem hwCol_three_one : hwCol 3 1 = ({0} : Finset (Fin 3)) := by
  ext x; rw [mem_hwCol]; fin_cases x <;> decide

/-- Non-semistandard filling $\ytableaushort{21,3}$ (`[{1, 2}, {0}]` in `Fin 3`) evaluates to
`0`. -/
theorem psiFilling_example_not_ssyt :
    psiFilling ([({1, 2} : Finset (Fin 3)), {0}] : List (Finset (Fin 3))) = 0 :=
  psiFilling_twoCol_of_not_ssyt (mt colPairSSYT_singleton_iff.mp (by decide))

/-- Example evaluation $\psi_{\ytableaushort{12,3}} = 1 - t$ (`[{0, 2}, {1}]` in `Fin 3`). -/
theorem psiFilling_example_12_3 :
    psiFilling ([({0, 2} : Finset (Fin 3)), {1}] : List (Finset (Fin 3))) = 1 - Polynomial.X := by
  have hFE : ColPairSSYT ({0, 2} : Finset (Fin 3)) {1} :=
    colPairSSYT_singleton_iff.mpr ⟨0, by decide, by decide⟩
  have hrec := psiFilling_twoCol_rec_of_mem_notMem (j := (0 : Fin 2)) hFE
    (by rw [strand_fin3_zero]; decide) (by rw [strandSucc_fin3_zero]; decide)
    (by rw [strand_fin3_zero]; decide) (by rw [strandSucc_fin3_zero]; decide)
  have hFAct : colAct (transposition (0 : Fin 2)) ({0, 2} : Finset (Fin 3)) = {1, 2} := by
    rw [colAct_transposition_of_mem_notMem (by rw [strand_fin3_zero]; decide)
      (by rw [strandSucc_fin3_zero]; decide), strand_fin3_zero, strandSucc_fin3_zero]; decide
  have hEAct : colAct (transposition (0 : Fin 2)) ({1} : Finset (Fin 3)) = {0} := by
    rw [colAct_transposition_of_notMem_mem (by rw [strand_fin3_zero]; decide)
      (by rw [strandSucc_fin3_zero]; decide), strand_fin3_zero, strandSucc_fin3_zero]; decide
  have hhw : psiFilling ([({0, 2} : Finset (Fin 3)), {0}] : List (Finset (Fin 3))) = 1 :=
    hwCol_three_one ▸ psiFilling_twoCol_hwCol (by decide) (by decide)
      (hwCol_three_one.symm ▸ colPairSSYT_singleton_iff.mpr ⟨0, by decide, by decide⟩)
  rw [hrec, hFAct, hEAct, psiFilling_example_not_ssyt, hhw]; ring

/-- Example evaluation $\psi_{\ytableaushort{12,2}} = 1$ (`[{0, 1}, {1}]` in `Fin 3`). -/
theorem psiFilling_example_12_2 :
    psiFilling ([({0, 1} : Finset (Fin 3)), {1}] : List (Finset (Fin 3))) = 1 := by
  have hFE : ColPairSSYT ({0, 1} : Finset (Fin 3)) {1} :=
    colPairSSYT_singleton_iff.mpr ⟨0, by decide, by decide⟩
  have hrec := psiFilling_twoCol_rec_of_not_mem_notMem (j := (0 : Fin 2)) hFE
    (by rw [strand_fin3_zero]; decide) (by rw [strandSucc_fin3_zero]; decide)
    (by rw [strand_fin3_zero, strandSucc_fin3_zero]; decide)
  have hFAct : colAct (transposition (0 : Fin 2)) ({0, 1} : Finset (Fin 3)) = {0, 1} :=
    colAct_transposition_eq_self_of_mem (by rw [strand_fin3_zero]; decide)
      (by rw [strandSucc_fin3_zero]; decide)
  have hEAct : colAct (transposition (0 : Fin 2)) ({1} : Finset (Fin 3)) = {0} := by
    rw [colAct_transposition_of_notMem_mem (by rw [strand_fin3_zero]; decide)
      (by rw [strandSucc_fin3_zero]; decide), strand_fin3_zero, strandSucc_fin3_zero]; decide
  rw [hrec, hFAct, hEAct, ← hwCol_three_one]
  exact psiFilling_twoCol_hwCol (by decide) (by decide)
    (hwCol_three_one.symm ▸ colPairSSYT_singleton_iff.mpr ⟨0, by decide, by decide⟩)

/-- Example evaluation $\psi_{\ytableaushort{13,2}} = 1 - t^2$ (`[{0, 1}, {2}]` in `Fin 3`). -/
theorem psiFilling_example_13_2 :
    psiFilling ([({0, 1} : Finset (Fin 3)), {2}] : List (Finset (Fin 3))) =
      1 - Polynomial.X ^ 2 := by
  have hFE : ColPairSSYT ({0, 1} : Finset (Fin 3)) {2} :=
    colPairSSYT_singleton_iff.mpr ⟨0, by decide, by decide⟩
  have hrec := psiFilling_twoCol_rec_of_mem_notMem (j := (1 : Fin 2)) hFE
    (by rw [strand_fin3_one]; decide) (by rw [strandSucc_fin3_one]; decide)
    (by rw [strand_fin3_one]; decide) (by rw [strandSucc_fin3_one]; decide)
  have hFAct : colAct (transposition (1 : Fin 2)) ({0, 1} : Finset (Fin 3)) = {0, 2} := by
    rw [colAct_transposition_of_mem_notMem (by rw [strand_fin3_one]; decide)
      (by rw [strandSucc_fin3_one]; decide), strand_fin3_one, strandSucc_fin3_one]; decide
  have hEAct : colAct (transposition (1 : Fin 2)) ({2} : Finset (Fin 3)) = {1} := by
    rw [colAct_transposition_of_notMem_mem (by rw [strand_fin3_one]; decide)
      (by rw [strandSucc_fin3_one]; decide), strand_fin3_one, strandSucc_fin3_one]; decide
  rw [hrec, hFAct, hEAct, psiFilling_example_12_3, psiFilling_example_12_2]; ring

end KlostermannRecursions

end Papers.arxiv_2407_14652
