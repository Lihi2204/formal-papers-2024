module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taichiro Takagi, "A polynomial bosonic form
   of statistical configuration sums and the odd/even minimal excludant in integer partitions",
   arXiv:2412.19503 (v4), https://arxiv.org/abs/2412.19503, DOI:
   https://doi.org/10.1007/s00026-025-00792-9. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_19503.RimHookStrip
public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Mathlib.RingTheory.PowerSeries.Inverse

import Mathlib.Combinatorics.Enumerative.Partition.Glaisher

/-!
# Energy-Preserving Rim-Hook Bijections on Partition Families

Formalization of Section 6 of Taichiro Takagi, *A polynomial bosonic form of statistical
configuration sums and the odd/even minimal excludant in integer partitions* (`arXiv:2412.19503v4`,
`takagi2024_2_revised_eps.tex`): the iterative longest-rightmost rim-hook bijections $\Psi^{(a)}$,
$\Xi^{(a)}$ (Proposition 12), the literal set-difference counterexample at $(n, a) = (1, 0)$, the
generating power series identity chain (Section 6 Remark), the worked example at
$(n, a, M) = (2, 1, 10)$, and the composite bijection $\Phi^{(a)}$ via `joinParts` (Corollary 13).

## Main declarations

- `Papers.arxiv_2412_19503.stripPsi`, `Papers.arxiv_2412_19503.stripPsi₁`,
  `Papers.arxiv_2412_19503.stripPsi₂`, `Papers.arxiv_2412_19503.stickXi`,
  `Papers.arxiv_2412_19503.psiEquiv`, `Papers.arxiv_2412_19503.psiCardEquiv`:
  Proposition 12 energy-preserving bijection
  $\Psi^{(a)} : \mathscr{P}^{(n)} \simeq \mathscr{P}^{(n)}_{n+a} \times \mathscr{P}_{(n+a, 2n+a]}$
  and its energy-`M` slice restriction.
- `Papers.arxiv_2412_19503.prop12_literal_sdiff_counterexample`: genuine-carrier counterexample
  showing why the literal set difference $\mathscr{P}_{2n+a} \setminus \mathscr{P}_{n+a}$ fails at
  $(n, a) = (1, 0)$ for $M = 0$ and $M = 3$.
- `Papers.arxiv_2412_19503.card_atMostParts_eq_sum_antidiagonal`,
  `Papers.arxiv_2412_19503.boundedPartsSeries_eq_qBinom`,
  `Papers.arxiv_2412_19503.partsInIocSeries_mul_qPochhammer`,
  `Papers.arxiv_2412_19503.atMostPartsSeries_mul_qPochhammer`,
  `Papers.arxiv_2412_19503.remark_generating_series`: Section 6 Remark formal power series
  factorization over any commutative ring $R$.
- `Papers.arxiv_2412_19503.example_n2_a1_M10`: worked example at $n = 2, a = 1, M = 10$
  evaluating $\Psi^{(1)}$ on all 6 partitions in $[\mathscr{P}^{(2)}]_{10}$.
- `Papers.arxiv_2412_19503.partsInIocProdPartsLeEquivPartsLe`,
  `Papers.arxiv_2412_19503.phiEquiv`, `Papers.arxiv_2412_19503.phiCardEquiv`,
  `Papers.arxiv_2412_19503.card_atMostParts_prod_partsLe_eq`: Corollary 13 energy-preserving
  bijection
  $\Phi^{(a)} : \mathscr{P}^{(n)} \times \mathscr{P}_{n+a} \simeq
  \mathscr{P}^{(n)}_{n+a} \times \mathscr{P}_{2n+a}$.

## Source correspondence

- `takagi2024_2_revised_eps.tex` (`arXiv:2412.19503v4`):
  - Section 6, Proposition 12: `Papers.arxiv_2412_19503.stripPsi`,
    `Papers.arxiv_2412_19503.stickXi`, `Papers.arxiv_2412_19503.psiEquiv`,
    `Papers.arxiv_2412_19503.psiCardEquiv`,
    `Papers.arxiv_2412_19503.prop12_literal_sdiff_counterexample`.
  - Section 6, Remark (lines 1428–1448):
    `Papers.arxiv_2412_19503.card_atMostParts_eq_sum_antidiagonal`,
    `Papers.arxiv_2412_19503.boundedPartsSeries_eq_qBinom`,
    `Papers.arxiv_2412_19503.partsInIocSeries_mul_qPochhammer`,
    `Papers.arxiv_2412_19503.atMostPartsSeries_mul_qPochhammer`,
    `Papers.arxiv_2412_19503.remark_generating_series`.
  - Section 6, Example (`\label{fig6}`, lines 1450–1470):
    `Papers.arxiv_2412_19503.example_n2_a1_M10`.
  - Section 6, Corollary 13: `Papers.arxiv_2412_19503.stripPsi₁`,
    `Papers.arxiv_2412_19503.stripPsi₂`, `Papers.arxiv_2412_19503.phiEquiv`,
    `Papers.arxiv_2412_19503.phiCardEquiv`,
    `Papers.arxiv_2412_19503.card_atMostParts_prod_partsLe_eq`.
  - Section 7 (`\label{sec7}`, line 1534):
    `Papers.arxiv_2412_19503.stripPsi₁_val_eq_stripRightmostLoop`.

## Formalization Notes

- Proposition 12 (`\label{prop:12}`, lines 1354–1358 of `takagi2024_2_revised_eps.tex`) writes the
  second factor as $\mathscr{P}_{2n+a} \setminus \mathscr{P}_{n+a}$. Taken as literal set
  difference, this excludes the empty partition ($M = 0$) and includes partitions mixing parts
  $> n + a$ with parts $\le n + a$ (such as $(2, 1)$ at $(n, a) = (1, 0), M = 3$), as witnessed by
  `Papers.arxiv_2412_19503.prop12_literal_sdiff_counterexample`. As confirmed by the paper's proof
  (every stripped rim hook has size in $(n + a, 2n + a]$), Remark generating function
  $\prod_{j=n+a+1}^{2n+a} (1 - q^j)^{-1}$, and Corollary 13 disjoint part-splitting, the intended
  second factor is `PartsInIoc (n + a) (2 * n + a)` (partitions whose parts all lie in
  $(n + a, 2n + a]$). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2412_19503

open YoungDiagram
open scoped BigOperators Finset PowerSeries PowerSeries.WithPiTopology

/-! ### 1. Bijections $\Psi^{(a)}$, $\Xi^{(a)}$, and Proposition 12 -/

private def stripList (n a : ℕ) (ν : YoungDiagram) : YoungDiagram × List ℕ :=
  if h : n + a < ν.rowLen 0 then
    have _hlt := rowLen_stripRightmostHookStep_zero_lt h
    let res := stripList n a (stripRightmostHookStep n a ν)
    (res.1, (n + a + ν.colLen (ν.rowLen 0 - (n + a + 1))) :: res.2)
  else (ν, [])
termination_by ν.rowLen 0
decreasing_by exact _hlt

private theorem stripList_spec (n a : ℕ) (ν : YoungDiagram) (hν : ν.colLen 0 ≤ n) :
    let res := stripList n a ν
    res.1.colLen 0 ≤ n ∧ res.1.rowLen 0 ≤ n + a ∧ res.2.Pairwise (· ≤ ·) ∧
      (∀ m ∈ res.2, n + a < m ∧ m ≤ 2 * n + a) ∧ ν.card = res.1.card + res.2.sum := by
  rw [stripList]; split_ifs with h
  · have hstep_lt := rowLen_stripRightmostHookStep_zero_lt h
    have hstep_col := (colLen_zero_stripRightmostHookStep_le n a ν).trans hν
    have ih := stripList_spec n a (stripRightmostHookStep n a ν) hstep_col
    dsimp only at ih ⊢; set c := ν.rowLen 0 - (n + a + 1)
    have hcol_pos : 0 < ν.colLen c := mem_iff_lt_colLen.mp (mem_stripTopCell h)
    have hcol_le : ν.colLen c ≤ n := (ν.colLen_anti 0 c c.zero_le).trans hν
    have hcard_step := card_stripRightmostHookStep_add h
    refine ⟨ih.1, ih.2.1, List.pairwise_cons.mpr ⟨fun y hy ↦ ?_, ih.2.2.1⟩, fun m hm ↦ ?_, ?_⟩
    · have hstep_gt : n + a < (stripRightmostHookStep n a ν).rowLen 0 := by
        by_contra hle; rw [stripList, dite_eq_right hle] at hy; simp at hy
      set ν' := stripRightmostHookStep n a ν; set c' := ν'.rowLen 0 - (n + a + 1)
      have hc' : c' < c := by dsimp only [c', c]; omega
      have hcol_eq : ν'.colLen c' = ν.colLen c' := colLen_stripRightmostHookStep_of_lt h hc'
      have hcol_mono : ν.colLen c ≤ ν.colLen c' := ν.colLen_anti c' c hc'.le
      rw [stripList, dite_eq_left hstep_gt] at hy ih; rcases List.mem_cons.mp hy with rfl | hy'
      · change n + a + ν.colLen c ≤ n + a + ν'.colLen c'; omega
      · have hhead := (List.pairwise_cons.mp ih.2.2.1).1 y hy'
        change n + a + ν'.colLen c' ≤ y at hhead; omega
    · rcases List.mem_cons.mp hm with rfl | hm <;> [exact ⟨by omega, by omega⟩;
        exact ih.2.2.2.1 m hm]
    · rw [List.sum_cons]; dsimp only [c] at *; omega
  · exact ⟨hν, not_lt.mp h, List.Pairwise.nil, fun _ hm ↦ by simp at hm, by simp⟩
termination_by ν.rowLen 0
decreasing_by exact rowLen_stripRightmostHookStep_zero_lt h

private def stickList (n a : ℕ) (lam : YoungDiagram) : List ℕ → YoungDiagram
  | [] => lam
  | m :: xs => stickRimHookStep (m - (n + a)) m (stickList n a lam xs)

private theorem stickList_spec {n a : ℕ} {lam : YoungDiagram}
    (hcol : lam.colLen 0 ≤ n) (hrow : lam.rowLen 0 ≤ n + a) :
    ∀ xs : List ℕ, xs.Pairwise (· ≤ ·) → (∀ m ∈ xs, n + a < m ∧ m ≤ 2 * n + a) →
      let cur := stickList n a lam xs
      cur.colLen 0 ≤ n ∧ cur.card = lam.card + xs.sum ∧
        (∀ r, (xs = [] → cur.rowLen 0 ≤ n + a) ∧
          (∀ m' ∈ xs.head?, r < m' - (n + a) → cur.rowLen 0 ≤ cur.rowLen r + (n + a))) ∧
        stripList n a cur = (lam, xs) := by
  intro xs hpair hmem; induction xs with
  | nil => refine ⟨hcol, by simp [stickList], fun _ ↦ ⟨fun _ ↦ hrow, fun _ hm ↦ by simp at hm⟩,
      ?_⟩; change stripList n a lam = (lam, []); rw [stripList, dite_eq_right (not_lt.mpr hrow)]
  | cons m xs ih =>
    have hpair_xs := (List.pairwise_cons.mp hpair).2
    have hmem_xs : ∀ y ∈ xs, n + a < y ∧ y ≤ 2 * n + a :=
      fun y hy ↦ hmem y (List.mem_cons_of_mem m hy)
    obtain ⟨hm_lo, hm_hi⟩ := hmem m List.mem_cons_self
    have hl : 1 ≤ m - (n + a) := by omega
    have hlen : m - (n + a) ≤ m := Nat.sub_le _ _
    obtain ⟨ih_col, ih_card, ih_gap, ih_strip⟩ := ih hpair_xs hmem_xs
    set cur' := stickList n a lam xs
    have hgap_na : cur'.rowLen 0 ≤ cur'.rowLen (m - (n + a) - 1) + (n + a) := by
      cases xs with
      | nil => have := (ih_gap 0).1 rfl; omega
      | cons m' xs' =>
        have := (List.pairwise_cons.mp hpair).1 m' List.mem_cons_self
        have := (hmem_xs m' List.mem_cons_self).1
        exact (ih_gap (m - (n + a) - 1)).2 m' rfl (by omega)
    have hgap' : cur'.rowLen 0 ≤ cur'.rowLen (m - (n + a) - 1) + (m - (m - (n + a))) := by
      rwa [show m - (m - (n + a)) = n + a by omega]
    have hm_eq : m = n + a + (m - (n + a)) := by omega
    set cur := stickRimHookStep (m - (n + a)) m cur'
    refine ⟨(colLen_zero_stickRimHookStep_le hl hlen hgap').trans (max_le ih_col (by omega)), ?_,
      ?_, ?_⟩
    · change cur.card = lam.card + (m :: xs).sum
      rw [card_stickRimHookStep hl hlen hgap', ih_card, List.sum_cons]; omega
    · intro r; change ((m :: xs) = [] → cur.rowLen 0 ≤ n + a) ∧
        (∀ m' ∈ (m :: xs).head?, r < m' - (n + a) → cur.rowLen 0 ≤ cur.rowLen r + (n + a))
      refine ⟨fun hnil ↦ by simp at hnil, fun m' hm' hr ↦ ?_⟩
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hm'; subst hm'
      rw [rowLen_stickRimHookStep hl hlen hgap' 0, rowLen_stickRimHookStep hl hlen hgap' r,
        stickRimHookRowLen_def, stickRimHookRowLen_def, ite_eq_left rfl]
      rcases eq_or_ne r 0 with rfl | hr0
      · rw [ite_eq_left rfl]; omega
      · rw [ite_eq_right hr0, ite_eq_left hr]
        have := cur'.rowLen_anti (r - 1) (m - (n + a) - 1) (by omega); omega
    · have hcur_row0 : n + a < cur.rowLen 0 := by
        rw [rowLen_stickRimHookStep hl hlen hgap' 0, stickRimHookRowLen_def, ite_eq_left rfl]; omega
      have hcur_colc : cur.colLen (cur.rowLen 0 - (n + a + 1)) = m - (n + a) := by
        have h0 : cur.rowLen 0 - (n + a + 1) = cur'.rowLen (m - (n + a) - 1) := by
          rw [rowLen_stickRimHookStep hl hlen hgap' 0, stickRimHookRowLen_def, ite_eq_left rfl]
          omega
        rw [h0]; exact colLen_stickRimHookStep_rowLen hl hlen hgap'
      have hcur_strip : stripRightmostHookStep n a cur = cur' := by
        change stripRightmostHookStep n a (stickRimHookStep (m - (n + a)) m cur') = cur'
        rw [show stickRimHookStep (m - (n + a)) m cur' =
          stickRimHookStep (m - (n + a)) (n + a + (m - (n + a))) cur' by congr 1]
        exact stripRightmostHookStep_stickRimHookStep hl hgap_na
      change stripList n a cur = (lam, m :: xs)
      rw [stripList, dite_eq_left hcur_row0]; dsimp only
      rw [hcur_colc, hcur_strip, ih_strip]; dsimp only; congr 2; exact hm_eq.symm

private theorem stickList_stripList (n a : ℕ) (ν : YoungDiagram) :
    let res := stripList n a ν; stickList n a res.1 res.2 = ν := by
  rw [stripList]; split_ifs with h
  · have hlt := rowLen_stripRightmostHookStep_zero_lt h
    have ih := stickList_stripList n a (stripRightmostHookStep n a ν)
    dsimp only at ih ⊢; rw [stickList, ih]
    set l := ν.colLen (ν.rowLen 0 - (n + a + 1))
    rw [show n + a + l - (n + a) = l by omega]; exact stickRimHookStep_stripRightmostHookStep h
  · rfl
termination_by ν.rowLen 0
decreasing_by exact rowLen_stripRightmostHookStep_zero_lt h

private def ofIncreasingList (xs : List ℕ) (hpair : xs.Pairwise (· ≤ ·)) : YoungDiagram :=
  ofRowLens xs.reverse (List.pairwise_reverse.mpr hpair).sortedGE

private theorem rowLens_ofIncreasingList {xs : List ℕ} (hpair : xs.Pairwise (· ≤ ·))
    (hpos : ∀ m ∈ xs, 0 < m) : (ofIncreasingList xs hpair).rowLens = xs.reverse :=
  rowLens_ofRowLens_eq_self fun x hx ↦ hpos x (List.mem_reverse.mp hx)

/-- Forward bijection $\Psi^{(a)} : \mathscr{P}^{(n)} \to \mathscr{P}^{(n)}_{n+a} \times
\mathscr{P}_{(n+a, 2n+a]}$ stripping longest rightmost rim hooks of arm length $n + a$. -/
def stripPsi (n a : ℕ) (ν : AtMostParts n) :
    BoundedParts n (n + a) × PartsInIoc (n + a) (2 * n + a) :=
  let res := stripList n a ν.1; have hspec := stripList_spec n a ν.1 ν.2
  (⟨res.1, ⟨hspec.1, hspec.2.1⟩⟩, ⟨ofIncreasingList res.2 hspec.2.2.1, fun p hp ↦ by
    rw [rowLens_ofIncreasingList _ fun m hm ↦ lt_of_le_of_lt (Nat.zero_le _)
      (hspec.2.2.2.1 m hm).1] at hp
    exact hspec.2.2.2.1 p (List.mem_reverse.mp hp)⟩)

/-- First projection of `stripPsi`. -/
def stripPsi₁ (n a : ℕ) (ν : AtMostParts n) : BoundedParts n (n + a) := (stripPsi n a ν).1

/-- Second projection of `stripPsi`. -/
def stripPsi₂ (n a : ℕ) (ν : AtMostParts n) : PartsInIoc (n + a) (2 * n + a) := (stripPsi n a ν).2

private theorem stripList_fst_eq_stripRightmostLoop (n a : ℕ) (ν : YoungDiagram) :
    (stripList n a ν).1 = stripRightmostLoop n a ν := by
  rw [stripList]; split_ifs with h
  · have _hlt := rowLen_stripRightmostHookStep_zero_lt h
    rw [stripRightmostLoop_step h]
    exact stripList_fst_eq_stripRightmostLoop n a (stripRightmostHookStep n a ν)
  · exact (stripRightmostLoop_of_le (not_lt.mp h)).symm
termination_by ν.rowLen 0
decreasing_by exact _hlt

/-- The first projection $\Psi^{(a)}_1(\nu)$ agrees with the Section 2 iterative stripping loop
`stripRightmostLoop n a ν.1` (Section 7, line 1534). -/
theorem stripPsi₁_val_eq_stripRightmostLoop (n a : ℕ) (ν : AtMostParts n) :
    (stripPsi₁ n a ν).1 = stripRightmostLoop n a ν.1 :=
  stripList_fst_eq_stripRightmostLoop n a ν.1

/-- `stripPsi` preserves total cell count (`ν.1.card = lam.1.card + mu.1.card`). -/
theorem card_stripPsi (n a : ℕ) (ν : AtMostParts n) :
    ν.1.card = (stripPsi n a ν).1.1.card + (stripPsi n a ν).2.1.card := by
  have hspec := stripList_spec n a ν.1 ν.2; dsimp only [stripPsi]
  conv_rhs => rhs; rw [← sum_rowLens_eq_card]
  rw [rowLens_ofIncreasingList _ fun m hm ↦ lt_of_le_of_lt (Nat.zero_le _)
      (hspec.2.2.2.1 m hm).1, List.sum_reverse]
  exact hspec.2.2.2.2

/-- Inverse bijection $\Xi^{(a)} : \mathscr{P}^{(n)}_{n+a} \times \mathscr{P}_{(n+a, 2n+a]} \to
\mathscr{P}^{(n)}$ sequentially sticking rim hooks of arm length $n + a$. -/
def stickXi (n a : ℕ) (p : BoundedParts n (n + a) × PartsInIoc (n + a) (2 * n + a)) :
    AtMostParts n :=
  let xs := p.2.1.rowLens.reverse
  have hpair : xs.Pairwise (· ≤ ·) := List.pairwise_reverse.mpr p.2.1.rowLens_sorted.pairwise
  have hmem : ∀ m ∈ xs, n + a < m ∧ m ≤ 2 * n + a := fun m hm ↦ p.2.2 m (List.mem_reverse.mp hm)
  ⟨stickList n a p.1.1 xs, (stickList_spec p.1.2.1 p.1.2.2 xs hpair hmem).1⟩

/-- `stickXi` preserves total cell count. -/
theorem card_stickXi (n a : ℕ) (p : BoundedParts n (n + a) × PartsInIoc (n + a) (2 * n + a)) :
    (stickXi n a p).1.card = p.1.1.card + p.2.1.card := by
  let xs := p.2.1.rowLens.reverse
  have hpair : xs.Pairwise (· ≤ ·) := List.pairwise_reverse.mpr p.2.1.rowLens_sorted.pairwise
  have hmem : ∀ m ∈ xs, n + a < m ∧ m ≤ 2 * n + a := fun m hm ↦ p.2.2 m (List.mem_reverse.mp hm)
  dsimp only [stickXi]
  rw [(stickList_spec p.1.2.1 p.1.2.2 xs hpair hmem).2.1, List.sum_reverse, sum_rowLens_eq_card]

/-- Left-inverse identity for `stripPsi` and `stickXi`. -/
theorem stickXi_stripPsi (n a : ℕ) (ν : AtMostParts n) : stickXi n a (stripPsi n a ν) = ν := by
  apply Subtype.ext; dsimp only [stickXi, stripPsi]
  have hspec := stripList_spec n a ν.1 ν.2
  rw [rowLens_ofIncreasingList _ fun m hm ↦ lt_of_le_of_lt (Nat.zero_le _)
      (hspec.2.2.2.1 m hm).1, List.reverse_reverse]
  exact stickList_stripList n a ν.1

/-- Right-inverse identity for `stripPsi` and `stickXi`. -/
theorem stripPsi_stickXi (n a : ℕ)
    (p : BoundedParts n (n + a) × PartsInIoc (n + a) (2 * n + a)) :
    stripPsi n a (stickXi n a p) = p := by
  let xs := p.2.1.rowLens.reverse
  have hpair : xs.Pairwise (· ≤ ·) := List.pairwise_reverse.mpr p.2.1.rowLens_sorted.pairwise
  have hmem : ∀ m ∈ xs, n + a < m ∧ m ≤ 2 * n + a := fun m hm ↦ p.2.2 m (List.mem_reverse.mp hm)
  have hspec := stickList_spec p.1.2.1 p.1.2.2 xs hpair hmem
  ext1 <;> apply Subtype.ext <;> dsimp only [stripPsi, stickXi]
  · rw [hspec.2.2.2]
  · refine rowLen_injective (funext fun i ↦ ?_)
    rw [← getD_rowLens, ← getD_rowLens, rowLens_ofIncreasingList _ fun m hm ↦
        by rw [hspec.2.2.2] at hm; exact lt_of_le_of_lt (Nat.zero_le _) (hmem m hm).1,
      hspec.2.2.2]; simp [xs]

/-- Bundled energy-preserving equivalence $\Psi^{(a)} : \mathscr{P}^{(n)} \simeq
\mathscr{P}^{(n)}_{n+a} \times \mathscr{P}_{(n+a, 2n+a]}$ (Proposition 12). -/
def psiEquiv (n a : ℕ) :
    AtMostParts n ≃ BoundedParts n (n + a) × PartsInIoc (n + a) (2 * n + a) where
  toFun := stripPsi n a
  invFun := stickXi n a
  left_inv := stickXi_stripPsi n a
  right_inv := stripPsi_stickXi n a

@[simp] theorem psiEquiv_apply (n a : ℕ) (ν : AtMostParts n) :
    psiEquiv n a ν = stripPsi n a ν := by rfl

@[simp] theorem psiEquiv_symm_apply (n a : ℕ)
    (p : BoundedParts n (n + a) × PartsInIoc (n + a) (2 * n + a)) :
    (psiEquiv n a).symm p = stickXi n a p := by rfl

/-- Energy-`M` restriction of `psiEquiv`. -/
def psiCardEquiv (n a M : ℕ) :
    {ν : AtMostParts n // ν.1.card = M} ≃
      {p : BoundedParts n (n + a) × PartsInIoc (n + a) (2 * n + a) //
        p.1.1.card + p.2.1.card = M} where
  toFun ν := ⟨stripPsi n a ν.1, by rw [← card_stripPsi, ν.2]⟩
  invFun p := ⟨stickXi n a p.1, by rw [card_stickXi, p.2]⟩
  left_inv ν := Subtype.ext (stickXi_stripPsi n a ν.1)
  right_inv p := Subtype.ext (stripPsi_stickXi n a p.1)

@[simp] theorem psiCardEquiv_apply (n a M : ℕ) (ν : {ν : AtMostParts n // ν.1.card = M}) :
    (psiCardEquiv n a M ν : BoundedParts n (n + a) × PartsInIoc (n + a) (2 * n + a)) =
      stripPsi n a ν.1 := by rfl

@[simp] theorem psiCardEquiv_symm_apply (n a M : ℕ)
    (p : {p : BoundedParts n (n + a) × PartsInIoc (n + a) (2 * n + a) //
      p.1.1.card + p.2.1.card = M}) :
    ((psiCardEquiv n a M).symm p : AtMostParts n) = stickXi n a p.1 := by rfl

/-! ### 2. Literal Set-Difference Counterexample -/

private theorem eq_ofRowLensFin_one {μ : YoungDiagram} {k : ℕ} (hk : μ.rowLen 0 = k)
    (hcol : μ.colLen 0 ≤ 1) :
    μ = ofRowLensFin ![k] (Fin.antitone_iff_succ_le.mpr fun i ↦ Fin.elim0 i) := by
  refine rowLen_injective (funext fun i ↦ ?_); rcases i with _ | i
  · rw [hk, rowLen_ofRowLensFin _ _ ⟨0, by decide⟩]; rfl
  · rw [rowLen_eq_zero_of_colLen_le (hcol.trans (Nat.le_add_left 1 i)),
      rowLen_ofRowLensFin_eq_zero_of_le _ _ (by omega)]

private theorem eq_ofRowLensFin_two {μ : YoungDiagram} {a b : ℕ} (hab : b ≤ a)
    (h0 : μ.rowLen 0 = a) (h1 : μ.rowLen 1 = b) (hcol : μ.colLen 0 ≤ 2) :
    μ = ofRowLensFin ![a, b]
      (Fin.antitone_iff_succ_le.mpr fun i ↦ by fin_cases i; exact hab) := by
  refine rowLen_injective (funext fun i ↦ ?_); rcases i with _ | _ | i
  · rw [h0, rowLen_ofRowLensFin _ _ ⟨0, by decide⟩]; rfl
  · rw [h1, rowLen_ofRowLensFin _ _ ⟨1, by decide⟩]; rfl
  · rw [rowLen_eq_zero_of_colLen_le (hcol.trans (by omega)),
      rowLen_ofRowLensFin_eq_zero_of_le _ _ (by omega)]

/-- Discrepancy witness for the literal set difference `P_2 \ P_1` at `(n, a) = (1, 0)`:
at energy `M = 0`, `1 ≠ 0`; at energy `M = 3`, `1 ≠ 2`. -/
theorem prop12_literal_sdiff_counterexample :
    (Nat.card {μ : YoungDiagram // μ.colLen 0 ≤ 1 ∧ μ.card = 0} = 1 ∧
      Nat.card {p : BoundedParts 1 1 × {μ : YoungDiagram // μ.rowLen 0 ≤ 2 ∧ ¬ (μ.rowLen 0 ≤ 1)} //
        p.1.1.card + p.2.1.card = 0} = 0) ∧
    (Nat.card {μ : YoungDiagram // μ.colLen 0 ≤ 1 ∧ μ.card = 3} = 1 ∧
      Nat.card {p : BoundedParts 1 1 × {μ : YoungDiagram // μ.rowLen 0 ≤ 2 ∧ ¬ (μ.rowLen 0 ≤ 1)} //
        p.1.1.card + p.2.1.card = 3} = 2) := by
  have eq_bot : ∀ μ : YoungDiagram, μ.card = 0 → μ = ⊥ := fun μ hc ↦ by
    ext c; rw [Finset.card_eq_zero] at hc; simp [hc]
  have hA0 : Nat.card {μ : YoungDiagram // μ.colLen 0 ≤ 1 ∧ μ.card = 0} = 1 := by
    have : Unique {μ : YoungDiagram // μ.colLen 0 ≤ 1 ∧ μ.card = 0} :=
      ⟨⟨⊥, by simp⟩, fun μ ↦ Subtype.ext (eq_bot μ.1 μ.2.2)⟩; exact Nat.card_unique
  have hB0 : Nat.card {p : BoundedParts 1 1 ×
      {μ : YoungDiagram // μ.rowLen 0 ≤ 2 ∧ ¬ (μ.rowLen 0 ≤ 1)} //
      p.1.1.card + p.2.1.card = 0} = 0 :=
    Nat.card_eq_zero.mpr (Or.inl ⟨fun p ↦ by
      have hbot := eq_bot p.1.2.1 (by have := p.2; omega)
      exact p.1.2.2.2 (by rw [hbot, rowLen_bot]; exact Nat.zero_le 1)⟩)
  have hA3 : Nat.card {μ : YoungDiagram // μ.colLen 0 ≤ 1 ∧ μ.card = 3} = 1 := by
    let d3 := ofRowLensFin ![3] (Fin.antitone_iff_succ_le.mpr fun i ↦ Fin.elim0 i)
    have : Unique {μ : YoungDiagram // μ.colLen 0 ≤ 1 ∧ μ.card = 3} :=
      ⟨⟨d3, colLen_zero_ofRowLensFin_le _ _, by simp [d3]⟩, fun μ ↦ Subtype.ext
        (eq_ofRowLensFin_one (by rw [← card_eq_rowLen_of_colLen_le_one μ.2.1, μ.2.2]) μ.2.1)⟩
    exact Nat.card_unique
  have hB3 : Nat.card {p : BoundedParts 1 1 ×
      {μ : YoungDiagram // μ.rowLen 0 ≤ 2 ∧ ¬ (μ.rowLen 0 ≤ 1)} //
      p.1.1.card + p.2.1.card = 3} = 2 := by
    let d1 := ofRowLensFin ![1] (Fin.antitone_iff_succ_le.mpr fun i ↦ Fin.elim0 i)
    let d2 := ofRowLensFin ![2] (Fin.antitone_iff_succ_le.mpr fun i ↦ Fin.elim0 i)
    let d21 := ofRowLensFin ![2, 1] (Fin.antitone_iff_succ_le.mpr (by decide))
    let p0 : {p : BoundedParts 1 1 ×
        {μ : YoungDiagram // μ.rowLen 0 ≤ 2 ∧ ¬ (μ.rowLen 0 ≤ 1)} //
        p.1.1.card + p.2.1.card = 3} :=
      ⟨(⟨⊥, by simp⟩, ⟨d21, by rw [rowLen_ofRowLensFin _ _ ⟨0, by decide⟩]; decide⟩),
        by simp [d21]⟩
    let p1 : {p : BoundedParts 1 1 ×
        {μ : YoungDiagram // μ.rowLen 0 ≤ 2 ∧ ¬ (μ.rowLen 0 ≤ 1)} //
        p.1.1.card + p.2.1.card = 3} :=
      ⟨(⟨d1, ⟨colLen_zero_ofRowLensFin_le _ _, by
          rw [rowLen_ofRowLensFin _ _ ⟨0, by decide⟩]; decide⟩⟩,
        ⟨d2, by rw [rowLen_ofRowLensFin _ _ ⟨0, by decide⟩]; decide⟩), by simp [d1, d2]⟩
    have e : {p : BoundedParts 1 1 ×
        {μ : YoungDiagram // μ.rowLen 0 ≤ 2 ∧ ¬ (μ.rowLen 0 ≤ 1)} //
        p.1.1.card + p.2.1.card = 3} ≃ Bool :=
      { toFun := fun p ↦ decide (p.1.1.1.card = 1), invFun := fun b ↦ if b then p1 else p0
        left_inv := fun p ↦ by
          have hlam : p.1.1.1.card ≤ 1 := by
            have := card_eq_rowLen_of_colLen_le_one p.1.1.2.1; have := p.1.1.2.2; omega
          have hmu0 : p.1.2.1.rowLen 0 = 2 := by have := p.1.2.2.1; have := p.1.2.2.2; omega
          have hsum := p.2; have hcol : p.1.2.1.colLen 0 ≤ 2 := by
            have := rowLen_zero_add_colLen_zero_le p.1.2.1; omega
          have hcol1 : 1 ≤ p.1.2.1.colLen 0 :=
            mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr (by omega))
          have hsr := card_eq_sum_range_rowLen p.1.2.1 hcol
          rw [Finset.sum_range_succ, Finset.sum_range_one] at hsr
          have hmu2 : 2 ≤ p.1.2.1.card := by omega
          dsimp only; rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hlam with hc0 | hc1
          · rw [decide_eq_false (by omega)]; change p0 = p; apply Subtype.ext; apply Prod.ext <;>
              apply Subtype.ext
            · exact (eq_bot p.1.1.1 hc0).symm
            · exact (eq_ofRowLensFin_two (by decide : 1 ≤ 2) hmu0 (by omega) hcol).symm
          · rw [decide_eq_true hc1]; change p1 = p; apply Subtype.ext; apply Prod.ext <;>
              apply Subtype.ext
            · exact (eq_ofRowLensFin_one
                (by rw [← card_eq_rowLen_of_colLen_le_one p.1.1.2.1, hc1]) p.1.1.2.1).symm
            · have := p.1.2.1.rowLen_anti 0 1 (by decide)
              have hcol_le1 : p.1.2.1.colLen 0 ≤ 1 := by
                by_contra! hgt; have := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr hgt); omega
              exact (eq_ofRowLensFin_one hmu0 hcol_le1).symm
        right_inv := fun b ↦ by cases b <;> simp [p0, p1, d1, YoungDiagram.card] }
    rw [Nat.card_congr e]; simp
  exact ⟨⟨hA0, hB0⟩, ⟨hA3, hB3⟩⟩

/-! ### 3. Remark: Cardinality Identity and Generating Power Series -/

/-- Antidiagonal cardinality identity:
`# [P^{(n)}]_M = ∑_{M_1 + M_2 = M} # [P^{(n)}_{n+a}]_{M_1} * # [P_{(n+a, 2n+a]}]_{M_2}`. -/
theorem card_atMostParts_eq_sum_antidiagonal (n a M : ℕ) :
    Fintype.card {ν : AtMostParts n // ν.1.card = M} =
      ∑ ab ∈ Finset.antidiagonal M,
        Fintype.card {lam : BoundedParts n (n + a) // lam.1.card = ab.1} *
          Fintype.card {mu : PartsInIoc (n + a) (2 * n + a) // mu.1.card = ab.2} := by
  classical
  rw [Fintype.card_congr (psiCardEquiv n a M), Fintype.card_congr (prodAntidiagSliceEquiv
      (fun lam : BoundedParts n (n + a) ↦ lam.1.card)
      (fun mu : PartsInIoc (n + a) (2 * n + a) ↦ mu.1.card) M), Fintype.card_sigma]
  simp_rw [Fintype.card_prod]
  exact Finset.sum_coe_sort (Finset.antidiagonal M) fun ab ↦
    Fintype.card {lam : BoundedParts n (n + a) // lam.1.card = ab.1} *
      Fintype.card {mu : PartsInIoc (n + a) (2 * n + a) // mu.1.card = ab.2}

private def shiftRows (n : ℕ) (d : ℤ) (μ : YoungDiagram) : YoungDiagram :=
  ofRowLensFin (fun i : Fin n ↦ if d = 1 then μ.rowLen i + 1 else μ.rowLen i - 1)
    (fun _ _ h ↦ by split_ifs <;> [exact Nat.add_le_add_right (μ.rowLen_anti _ _ h) 1;
      exact Nat.sub_le_sub_right (μ.rowLen_anti _ _ h) 1])

private theorem rowLen_shiftRows (n : ℕ) (d : ℤ) (μ : YoungDiagram) (i : ℕ) :
    (shiftRows n d μ).rowLen i =
      if i < n then (if d = 1 then μ.rowLen i + 1 else μ.rowLen i - 1) else 0 := by
  dsimp only [shiftRows]; by_cases hi : i < n
  · rw [ite_eq_left hi]; exact rowLen_ofRowLensFin _ _ ⟨i, hi⟩
  · rw [ite_eq_right hi]; exact rowLen_ofRowLensFin_eq_zero_of_le _ _ (Nat.not_lt.mp hi)

private def boundedPartsSplitEquiv (n l : ℕ) :
    BoundedParts (n + 1) (l + 1) ≃ BoundedParts n (l + 1) ⊕ BoundedParts (n + 1) l where
  toFun μ := if h : μ.1.colLen 0 ≤ n then Sum.inl ⟨μ.1, ⟨h, μ.2.2⟩⟩
    else Sum.inr ⟨shiftRows (n + 1) (-1) μ.1, ⟨colLen_zero_ofRowLensFin_le _ _, by
      rw [rowLen_shiftRows, ite_eq_left (Nat.succ_pos n)]; dsimp; have := μ.2.2; omega⟩⟩
  invFun s := match s with
    | Sum.inl μ => ⟨μ.1, ⟨μ.2.1.trans (Nat.le_succ n), μ.2.2⟩⟩
    | Sum.inr ν => ⟨shiftRows (n + 1) 1 ν.1, ⟨colLen_zero_ofRowLensFin_le _ _, by
        rw [rowLen_shiftRows, ite_eq_left (Nat.succ_pos n)]; dsimp; have := ν.2.2; omega⟩⟩
  left_inv μ := by
    dsimp only; by_cases h : μ.1.colLen 0 ≤ n
    · rw [dite_eq_left h]
    · rw [dite_eq_right h]; apply Subtype.ext; refine rowLen_injective (funext fun i ↦ ?_)
      have hcol : μ.1.colLen 0 = n + 1 := by have := μ.2.1; omega
      rw [rowLen_shiftRows]; by_cases hi : i < n + 1
      · rw [ite_eq_left hi, rowLen_shiftRows, ite_eq_left hi]; dsimp
        have hn : 0 < μ.1.rowLen n := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (by omega))
        have := μ.1.rowLen_anti i n (Nat.le_of_lt_succ hi); omega
      · rw [ite_eq_right hi]
        exact (rowLen_eq_zero_of_colLen_le (μ.2.1.trans (Nat.not_lt.mp hi))).symm
  right_inv s := by
    rcases s with μ | ν
    · dsimp only; rw [dite_eq_left μ.2.1]
    · have hcol : (shiftRows (n + 1) 1 ν.1).colLen 0 = n + 1 :=
        le_antisymm (colLen_zero_ofRowLensFin_le _ _) (mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr
          (by rw [rowLen_shiftRows, ite_eq_left (Nat.lt_succ_self n)]; dsimp; omega)))
      dsimp only; rw [dite_eq_right (by omega : ¬ (shiftRows (n + 1) 1 ν.1).colLen 0 ≤ n)]
      congr 1; apply Subtype.ext; refine rowLen_injective (funext fun i ↦ ?_)
      rw [rowLen_shiftRows]; by_cases hi : i < n + 1
      · rw [ite_eq_left hi, rowLen_shiftRows, ite_eq_left hi]; simp
      · rw [ite_eq_right hi]
        exact (rowLen_eq_zero_of_colLen_le (ν.2.1.trans (Nat.not_lt.mp hi))).symm

private theorem sum_pow_card_boundedParts {R : Type*} [CommSemiring R] (q : R) (n l : ℕ) :
    ∑ μ : BoundedParts n l, q ^ μ.1.card = QAnalogue.qBinom q (n + l) n := by
  induction n generalizing l with
  | zero =>
    have : Subsingleton (BoundedParts 0 l) := ⟨fun a b ↦ Subtype.ext (rowLen_injective
      (funext fun i ↦ by rw [rowLen_eq_zero_of_colLen_le (a.2.1.trans i.zero_le),
        rowLen_eq_zero_of_colLen_le (b.2.1.trans i.zero_le)]))⟩
    rw [Finset.sum_eq_single (⟨⊥, by simp⟩ : BoundedParts 0 l)
      (fun b _ hb ↦ absurd (Subsingleton.elim b _) hb) (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp [YoungDiagram.card, QAnalogue.qBinom_zero_right]
  | succ n ih_n =>
    induction l with
    | zero =>
      have : Subsingleton (BoundedParts (n + 1) 0) := ⟨fun a b ↦ Subtype.ext
        (rowLen_injective (funext fun i ↦ by
          have := a.1.rowLen_anti 0 i i.zero_le; have := a.2.2
          have := b.1.rowLen_anti 0 i i.zero_le; have := b.2.2; omega))⟩
      rw [Finset.sum_eq_single (⟨⊥, by simp⟩ : BoundedParts (n + 1) 0)
        (fun b _ hb ↦ absurd (Subsingleton.elim b _) hb) (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp [YoungDiagram.card, QAnalogue.qBinom_self]
    | succ l ih_l =>
      have hsplit := Fintype.sum_equiv (boundedPartsSplitEquiv n l) (fun μ ↦ q ^ μ.1.card)
        (fun s ↦ match s with | Sum.inl μ => q ^ μ.1.card | Sum.inr ν => q ^ (ν.1.card + (n + 1)))
        (fun μ ↦ by
          dsimp only [boundedPartsSplitEquiv, Equiv.coe_fn_mk]; by_cases h : μ.1.colLen 0 ≤ n
          · rw [dite_eq_left h]
          · rw [dite_eq_right h]; congr 1
            rw [card_eq_sum_range_rowLen μ.1 μ.2.1, show (shiftRows (n + 1) (-1) μ.1).card =
                ∑ i : Fin (n + 1), if (-1 : ℤ) = 1 then μ.1.rowLen i + 1
                  else μ.1.rowLen i - 1 from card_ofRowLensFin _ _,
              ← Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ μ.1.rowLen i) (n + 1)]
            have hcol : μ.1.colLen 0 = n + 1 := by have := μ.2.1; omega
            have hpos : ∀ i : Fin (n + 1), 1 ≤ μ.1.rowLen i := fun i ↦ by
              have hn : 0 < μ.1.rowLen n := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (by omega))
              have := μ.1.rowLen_anti i n (Nat.le_of_lt_succ i.2); omega
            have hite : ∀ x y : ℕ, (if (-1 : ℤ) = 1 then x else y) = y :=
              fun _ _ ↦ ite_eq_right (by decide)
            simp_rw [hite]
            calc ∑ i : Fin (n + 1), μ.1.rowLen i
                = ∑ i : Fin (n + 1), ((μ.1.rowLen i - 1) + 1) :=
                  Finset.sum_congr rfl fun i _ ↦ (Nat.sub_add_cancel (hpos i)).symm
              _ = (∑ i : Fin (n + 1), (μ.1.rowLen i - 1)) + (n + 1) := by
                  rw [Finset.sum_add_distrib]; simp)
      rw [hsplit, Fintype.sum_sum_type, ih_n (l + 1)]
      have hmul : ∑ ν : BoundedParts (n + 1) l, q ^ (ν.1.card + (n + 1)) =
          q ^ (n + 1) * QAnalogue.qBinom q (n + 1 + l) (n + 1) := by
        simp_rw [pow_add]; rw [← Finset.sum_mul, ih_l, mul_comm]
      rw [hmul, show n + 1 + (l + 1) = (n + l + 1) + 1 by omega, QAnalogue.qBinom_succ_succ,
        show n + (l + 1) = n + l + 1 by omega, show n + 1 + l = n + l + 1 by omega, add_comm]

/-- Generating series of `BoundedParts n l` equals `QAnalogue.qBinom PowerSeries.X (n + l) n`. -/
theorem boundedPartsSeries_eq_qBinom (R : Type*) [CommSemiring R] (n l : ℕ) :
    PowerSeries.mk (fun M ↦ (Fintype.card {lam : BoundedParts n l // lam.1.card = M} : R)) =
      QAnalogue.qBinom (PowerSeries.X : R⟦X⟧) (n + l) n := by
  classical
  rw [← sum_pow_card_boundedParts (PowerSeries.X : R⟦X⟧) n l]
  ext M; rw [PowerSeries.coeff_mk, map_sum]; simp only [PowerSeries.coeff_X_pow]
  rw [Finset.sum_boole, Fintype.card_subtype]
  congr 2; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, eq_comm]

private theorem powerSeriesMk_card_restricted_mul_prod_eq_one {R : Type*} [CommRing R]
    (p : ℕ → Prop) [DecidablePred p] (b : ℕ) (hb : ∀ k, p k → k ≤ b) :
    PowerSeries.mk (fun M ↦ (#(Nat.Partition.restricted M p) : R)) *
        (∏ k ∈ Finset.range b, if p (k + 1) then (1 - (PowerSeries.X : R⟦X⟧) ^ (k + 1)) else 1) =
      1 := by
  let _ : TopologicalSpace R := ⊥; have _ : DiscreteTopology R := ⟨rfl⟩
  rw [Nat.Partition.powerSeriesMk_card_restricted_eq_tprod R p]
  have hf : ∀ i ∉ Finset.range b,
      (if p (i + 1) then ∑' j : ℕ, (PowerSeries.X : R⟦X⟧) ^ ((i + 1) * j) else 1) = 1 :=
    fun i hi ↦ ite_eq_right fun hp ↦ (Finset.mem_range.not.mp hi) (by have := hb (i + 1) hp; omega)
  rw [tprod_eq_prod hf, ← Finset.prod_mul_distrib]; refine Finset.prod_eq_one fun i _ ↦ ?_
  split_ifs <;> [simp_rw [pow_mul]; simp]
  exact PowerSeries.WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (by simp)

/-- Clearing the denominator of the generating series of `PartsInIoc a b`: multiplying by
`(X; X)_b` gives `(X; X)_a` for `a ≤ b`. -/
theorem partsInIocSeries_mul_qPochhammer (R : Type*) [CommRing R] {a b : ℕ} (hab : a ≤ b) :
    PowerSeries.mk (fun M ↦ (Fintype.card {mu : PartsInIoc a b // mu.1.card = M} : R)) *
        QAnalogue.qPochhammer (PowerSeries.X : R⟦X⟧) PowerSeries.X b =
      QAnalogue.qPochhammer (PowerSeries.X : R⟦X⟧) PowerSeries.X a := by
  classical
  have hcard : ∀ M, Fintype.card {mu : PartsInIoc a b // mu.1.card = M} =
      #(Nat.Partition.restricted M (fun k ↦ a < k ∧ k ≤ b)) := fun M ↦ by
    rw [Fintype.card_congr (partsInIocCardEquivRestricted a b M), Fintype.card_coe]
  simp_rw [hcard]
  have hmul := powerSeriesMk_card_restricted_mul_prod_eq_one (R := R)
    (fun k ↦ a < k ∧ k ≤ b) b fun _ hk ↦ hk.2
  have hsplit : QAnalogue.qPochhammer (PowerSeries.X : R⟦X⟧) PowerSeries.X b =
      (∏ k ∈ Finset.range b,
        if a < k + 1 ∧ k + 1 ≤ b then (1 - (PowerSeries.X : R⟦X⟧) ^ (k + 1)) else 1) *
        QAnalogue.qPochhammer (PowerSeries.X : R⟦X⟧) PowerSeries.X a := by
    rw [QAnalogue.qPochhammer_self_eq_prod_range, QAnalogue.qPochhammer_self_eq_prod_range]
    have h1 : ∏ k ∈ Finset.range b,
        (if a < k + 1 ∧ k + 1 ≤ b then 1 - (PowerSeries.X : R⟦X⟧) ^ (k + 1) else 1) =
        ∏ k ∈ Finset.Ico a b, (1 - (PowerSeries.X : R⟦X⟧) ^ (k + 1)) := by
      rw [← Finset.prod_filter]; congr 1; ext k
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
    have h2 : ∏ k ∈ Finset.range (b - a), (1 - (PowerSeries.X : R⟦X⟧) ^ (a + k + 1)) =
        ∏ k ∈ Finset.Ico a b, (1 - (PowerSeries.X : R⟦X⟧) ^ (k + 1)) := by
      rw [← Nat.Ico_zero_eq_range,
        Finset.prod_Ico_add (fun k ↦ 1 - (PowerSeries.X : R⟦X⟧) ^ (k + 1)) 0 (b - a) a,
        zero_add, Nat.sub_add_cancel hab]
    rw [h1, ← h2, mul_comm]; conv_lhs => rw [show b = a + (b - a) by omega, Finset.prod_range_add]
  rw [hsplit, ← mul_assoc, hmul, one_mul]

/-- Clearing the denominator of the generating series of `AtMostParts n` yields `1`. -/
theorem atMostPartsSeries_mul_qPochhammer (R : Type*) [CommRing R] (n : ℕ) :
    PowerSeries.mk (fun M ↦ (Fintype.card {ν : AtMostParts n // ν.1.card = M} : R)) *
        QAnalogue.qPochhammer (PowerSeries.X : R⟦X⟧) PowerSeries.X n = 1 := by
  classical
  have hcard : ∀ M, Fintype.card {ν : AtMostParts n // ν.1.card = M} =
      #(Nat.Partition.restricted M (· ≤ n)) := fun M ↦ by
    rw [Fintype.card_congr (atMostPartsCardEquivPartsLe n M),
      Fintype.card_congr (partsLeCardEquivRestricted n M), Fintype.card_coe]
  simp_rw [hcard]
  have hmul := powerSeriesMk_card_restricted_mul_prod_eq_one (R := R) (· ≤ n) n fun _ h ↦ h
  rw [QAnalogue.qPochhammer_self_eq_prod_range]; convert hmul using 2
  exact Finset.prod_congr rfl fun k hk ↦ by simp [Finset.mem_range.mp hk]

private theorem qBinom_mul_qPochhammer_mul {A : Type*} [CommRing A] (q : A)
    {m k : ℕ} (hk : k ≤ m) :
    QAnalogue.qBinom q m k * (QAnalogue.qPochhammer q q k * QAnalogue.qPochhammer q q (m - k)) =
      QAnalogue.qPochhammer q q m := by
  simp_rw [QAnalogue.qPochhammer_self_eq_one_sub_pow_mul_qFactorial]
  calc QAnalogue.qBinom q m k * ((1 - q) ^ k * QAnalogue.qFactorial q k *
        ((1 - q) ^ (m - k) * QAnalogue.qFactorial q (m - k)))
      = ((1 - q) ^ k * (1 - q) ^ (m - k)) *
          (QAnalogue.qBinom q m k *
            (QAnalogue.qFactorial q k * QAnalogue.qFactorial q (m - k))) := by ring
    _ = (1 - q) ^ m * QAnalogue.qFactorial q m := by
        rw [← pow_add, Nat.add_sub_of_le hk, QAnalogue.qBinom_mul_qFactorial q hk]

private theorem constantCoeff_qPochhammer_X {R : Type*} [CommRing R] (k : ℕ) :
    PowerSeries.constantCoeff (QAnalogue.qPochhammer (PowerSeries.X : R⟦X⟧) PowerSeries.X k) =
      1 := by
  rw [QAnalogue.qPochhammer_self_eq_prod_range, map_prod]
  exact Finset.prod_eq_one fun i _ ↦ by simp

/-- Formal power series identity chain in $R\llbracket X \rrbracket$ matching the generating
functions of $\mathscr{P}^{(n)}_{n+a} \times \mathscr{P}_{(n+a, 2n+a]}$ and
$\mathscr{P}^{(n)}$ over any commutative ring `R`. -/
theorem remark_generating_series (R : Type*) [CommRing R] (n a : ℕ) :
    let Sprod : R⟦X⟧ := PowerSeries.mk fun M ↦
      (Fintype.card {p : BoundedParts n (n + a) × PartsInIoc (n + a) (2 * n + a) //
        p.1.1.card + p.2.1.card = M} : R)
    let Sbounded : R⟦X⟧ := PowerSeries.mk fun M₁ ↦
      (Fintype.card {lam : BoundedParts n (n + a) // lam.1.card = M₁} : R)
    let Sioc : R⟦X⟧ := PowerSeries.mk fun M₂ ↦
      (Fintype.card {mu : PartsInIoc (n + a) (2 * n + a) // mu.1.card = M₂} : R)
    let SatMost : R⟦X⟧ := PowerSeries.mk fun M ↦
      (Fintype.card {ν : AtMostParts n // ν.1.card = M} : R)
    let P : ℕ → R⟦X⟧ := fun k ↦ QAnalogue.qPochhammer (PowerSeries.X : R⟦X⟧) PowerSeries.X k
    Sprod = Sbounded * Sioc ∧
      Sbounded = QAnalogue.qBinom (PowerSeries.X : R⟦X⟧) (2 * n + a) n ∧
      Sioc = P (n + a) * (P (2 * n + a)).invOfUnit 1 ∧
      QAnalogue.qBinom (PowerSeries.X : R⟦X⟧) (2 * n + a) n *
        (P (n + a) * (P (2 * n + a)).invOfUnit 1) = (P n).invOfUnit 1 ∧
      (P n).invOfUnit 1 = SatMost := by
  intro Sprod Sbounded Sioc SatMost P
  have hprod_mul : Sprod = Sbounded * Sioc := by
    ext M; rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul,
      ← Fintype.card_congr (psiCardEquiv n a M), card_atMostParts_eq_sum_antidiagonal n a M,
      Nat.cast_sum]
    exact Finset.sum_congr rfl fun ab _ ↦ by simp [Sbounded, Sioc]
  have hbounded : Sbounded = QAnalogue.qBinom (PowerSeries.X : R⟦X⟧) (2 * n + a) n := by
    simpa [show n + (n + a) = 2 * n + a by omega] using boundedPartsSeries_eq_qBinom R n (n + a)
  have hioc : Sioc = P (n + a) * (P (2 * n + a)).invOfUnit 1 := by
    have h1 := congrArg (· * (P (2 * n + a)).invOfUnit 1)
      (partsInIocSeries_mul_qPochhammer R (by omega : n + a ≤ 2 * n + a))
    change (Sioc * P (2 * n + a)) * (P (2 * n + a)).invOfUnit 1 = _ at h1
    rwa [mul_assoc, PowerSeries.mul_invOfUnit _ 1 (by simpa using constantCoeff_qPochhammer_X _),
      mul_one] at h1
  have hqbin : QAnalogue.qBinom (PowerSeries.X : R⟦X⟧) (2 * n + a) n *
      (P (n + a) * (P (2 * n + a)).invOfUnit 1) = (P n).invOfUnit 1 := by
    have hclear := qBinom_mul_qPochhammer_mul (PowerSeries.X : R⟦X⟧) (by omega : n ≤ 2 * n + a)
    rw [show 2 * n + a - n = n + a by omega] at hclear
    have hinv1 := PowerSeries.mul_invOfUnit (P n) 1 (by simpa using constantCoeff_qPochhammer_X n)
    have hinv2 := PowerSeries.invOfUnit_mul (P (2 * n + a)) 1
      (by simpa using constantCoeff_qPochhammer_X (2 * n + a))
    calc QAnalogue.qBinom (PowerSeries.X : R⟦X⟧) (2 * n + a) n *
          (P (n + a) * (P (2 * n + a)).invOfUnit 1)
        = (QAnalogue.qBinom (PowerSeries.X : R⟦X⟧) (2 * n + a) n * (P n * P (n + a))) *
            (P (2 * n + a)).invOfUnit 1 * (P n).invOfUnit 1 := by
          calc _ = _ * (P n * (P n).invOfUnit 1) := by rw [hinv1, mul_one]
            _ = _ := by ring
      _ = (P (2 * n + a) * (P (2 * n + a)).invOfUnit 1) * (P n).invOfUnit 1 := by
          change (QAnalogue.qBinom (PowerSeries.X : R⟦X⟧) (2 * n + a) n * (P n * P (n + a))) =
            P (2 * n + a) at hclear; rw [hclear]
      _ = (P n).invOfUnit 1 := by rw [mul_comm (P (2 * n + a)), hinv2, one_mul]
  have hatMost : (P n).invOfUnit 1 = SatMost := by
    have h1 := congrArg ((P n).invOfUnit 1 * ·) (atMostPartsSeries_mul_qPochhammer R n)
    change (P n).invOfUnit 1 * (SatMost * P n) = (P n).invOfUnit 1 * 1 at h1
    rw [mul_one, mul_comm SatMost (P n), ← mul_assoc,
      PowerSeries.invOfUnit_mul (P n) 1 (by simpa using constantCoeff_qPochhammer_X n),
      one_mul] at h1
    exact h1.symm
  exact ⟨hprod_mul, hbounded, hioc, hqbin, hatMost⟩

/-! ### 4. Worked Example (`n = 2, a = 1, M = 10`) -/

private theorem twoDiag_anti (a b : ℕ) (h : b ≤ a) : Antitone ![a, b] :=
  Fin.antitone_iff_succ_le.mpr fun i ↦ by fin_cases i; exact h

private def twoDiag (a b : ℕ) (h : b ≤ a) : YoungDiagram :=
  ofRowLensFin ![a, b] (twoDiag_anti a b h)

private theorem rowLen_twoDiag (a b : ℕ) (h : b ≤ a) :
    (twoDiag a b h).rowLen 0 = a ∧ (twoDiag a b h).rowLen 1 = b ∧
      ∀ i ≥ 2, (twoDiag a b h).rowLen i = 0 :=
  ⟨by simpa [twoDiag] using rowLen_ofRowLensFin ![a, b] (twoDiag_anti a b h) 0,
   by simpa [twoDiag] using rowLen_ofRowLensFin ![a, b] (twoDiag_anti a b h) 1,
   fun _ hi ↦ rowLen_ofRowLensFin_eq_zero_of_le _ _ hi⟩

private theorem rowLens_twoDiag_pos (a b : ℕ) (hb : 0 < b) (h : b ≤ a) :
    (twoDiag a b h).rowLens = [a, b] := by
  have hr := rowLen_twoDiag a b h
  have hcol : (twoDiag a b h).colLen 0 = 2 := le_antisymm (colLen_zero_ofRowLensFin_le _ _)
    (mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr (by rw [hr.2.1]; exact hb)))
  rw [rowLens, hcol, List.range_succ, List.range_one]
  simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, hr.1, hr.2.1]

private theorem rowLens_twoDiag_zero (a : ℕ) (ha : 0 < a) :
    (twoDiag a 0 (Nat.zero_le a)).rowLens = [a] := by
  have hr := rowLen_twoDiag a 0 (Nat.zero_le a)
  have hcol : (twoDiag a 0 (Nat.zero_le a)).colLen 0 = 1 := le_antisymm (by
      by_contra! hgt; have := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr hgt); omega)
    (mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr (by rw [hr.1]; exact ha)))
  rw [rowLens, hcol, List.range_one]; simp only [List.map_cons, List.map_nil, hr.1]

private theorem stickRimHookStep_twoDiag_one {a b : ℕ} (h : b ≤ a) :
    stickRimHookStep 1 4 (twoDiag a b h) = twoDiag (a + 4) b (by omega) := by
  have hr := rowLen_twoDiag a b h; have hr2 := rowLen_twoDiag (a + 4) b (by omega)
  refine rowLen_injective (funext fun i ↦ ?_)
  rw [rowLen_stickRimHookStep le_rfl (by decide) (by simp [hr.1]), stickRimHookRowLen_def]
  rcases i with _ | _ | i
  · rw [ite_eq_left rfl, hr.1, hr2.1]
  · rw [ite_eq_right (Nat.succ_ne_zero 0), ite_eq_right (by decide : ¬ 1 < 1), hr.2.1, hr2.2.1]
  · rw [ite_eq_right (Nat.succ_ne_zero _), ite_eq_right (by omega : ¬ i + 2 < 1),
      hr.2.2 (i + 2) (by omega), hr2.2.2 (i + 2) (by omega)]

private theorem stickRimHookStep_twoDiag_two {a b : ℕ} (h : b ≤ a) (hgap : a ≤ b + 3) :
    stickRimHookStep 2 5 (twoDiag a b h) = twoDiag (b + 4) (a + 1) (by omega) := by
  have hr := rowLen_twoDiag a b h; have hr2 := rowLen_twoDiag (b + 4) (a + 1) (by omega)
  refine rowLen_injective (funext fun i ↦ ?_)
  rw [rowLen_stickRimHookStep (by decide) (by decide) (by rw [hr.1, hr.2.1]; omega),
    stickRimHookRowLen_def]
  rcases i with _ | _ | i
  · rw [ite_eq_left rfl, hr.2.1, hr2.1]
  · rw [ite_eq_right (Nat.succ_ne_zero 0), ite_eq_left (by decide : 1 < 2), hr.1, hr2.2.1]
  · rw [ite_eq_right (Nat.succ_ne_zero _), ite_eq_right (by omega : ¬ i + 2 < 2),
      hr.2.2 (i + 2) (by omega), hr2.2.2 (i + 2) (by omega)]

/-- Explicit evaluation at `n = 2, a = 1, M = 10`: `[P^{(2)}]_{10}` has cardinality `6` and
`stripPsi 2 1` maps `(10), (9, 1), (8, 2), (7, 3), (6, 4), (5, 5)` to `((2), (4, 4))`,
`((1, 1), (4, 4))`, `((1), (5, 4))`, `((3, 3), (4))`, `((3, 2), (5))`, and `(∅, (5, 5))`
respectively. -/
theorem example_n2_a1_M10 :
    Fintype.card {ν : AtMostParts 2 // ν.1.card = 10} = 6 ∧
      (let mk (a b : ℕ) (h : b ≤ a) :=
        ofRowLensFin ![a, b] (Fin.antitone_iff_succ_le.mpr fun i ↦ by fin_cases i; exact h)
      let p (a b : ℕ) (h : b ≤ a) : AtMostParts 2 := ⟨mk a b h, colLen_zero_ofRowLensFin_le _ _⟩
      ((stripPsi 2 1 (p 10 0 (by decide))).1.1 = mk 2 0 (by decide) ∧
       (stripPsi 2 1 (p 10 0 (by decide))).2.1 = mk 4 4 (by decide)) ∧
      ((stripPsi 2 1 (p 9 1 (by decide))).1.1 = mk 1 1 (by decide) ∧
       (stripPsi 2 1 (p 9 1 (by decide))).2.1 = mk 4 4 (by decide)) ∧
      ((stripPsi 2 1 (p 8 2 (by decide))).1.1 = mk 1 0 (by decide) ∧
       (stripPsi 2 1 (p 8 2 (by decide))).2.1 = mk 5 4 (by decide)) ∧
      ((stripPsi 2 1 (p 7 3 (by decide))).1.1 = mk 3 3 (by decide) ∧
       (stripPsi 2 1 (p 7 3 (by decide))).2.1 = mk 4 0 (by decide)) ∧
      ((stripPsi 2 1 (p 6 4 (by decide))).1.1 = mk 3 2 (by decide) ∧
       (stripPsi 2 1 (p 6 4 (by decide))).2.1 = mk 5 0 (by decide)) ∧
      ((stripPsi 2 1 (p 5 5 (by decide))).1.1 = ⊥ ∧
       (stripPsi 2 1 (p 5 5 (by decide))).2.1 = mk 5 5 (by decide))) := by
  have hcard : Fintype.card {ν : AtMostParts 2 // ν.1.card = 10} = 6 := by
    let e : {ν : AtMostParts 2 // ν.1.card = 10} ≃ Finset.Icc 5 10 :=
      { toFun := fun ν ↦ ⟨ν.1.1.rowLen 0, Finset.mem_Icc.mpr (by
          have hsum := card_eq_sum_range_rowLen ν.1.1 ν.1.2
          rw [ν.2, Finset.sum_range_succ, Finset.sum_range_one] at hsum
          have := ν.1.1.rowLen_anti 0 1 (Nat.zero_le 1); exact ⟨by omega, by omega⟩)⟩
        invFun := fun k ↦ ⟨⟨twoDiag k.1 (10 - k.1) (by have := Finset.mem_Icc.mp k.2; omega),
          colLen_zero_ofRowLensFin_le _ _⟩, by
          simp only [twoDiag, card_ofRowLensFin, Fin.sum_univ_two, Matrix.cons_val_zero,
            Matrix.cons_val_one]; have := Finset.mem_Icc.mp k.2; omega⟩
        left_inv := fun ν ↦ by
          apply Subtype.ext; apply Subtype.ext
          have hsum := card_eq_sum_range_rowLen ν.1.1 ν.1.2
          rw [ν.2, Finset.sum_range_succ, Finset.sum_range_one] at hsum
          have := ν.1.1.rowLen_anti 0 1 (Nat.zero_le 1)
          exact (eq_ofRowLensFin_two (b := 10 - ν.1.1.rowLen 0) (by omega) rfl (by omega)
            ν.1.2).symm
        right_inv := fun k ↦ Subtype.ext (by
          have := Finset.mem_Icc.mp k.2; exact (rowLen_twoDiag k.1 (10 - k.1) (by omega)).1) }
    rw [Fintype.card_congr e, Fintype.card_coe, Nat.card_Icc]
  have hbot : twoDiag 0 0 (by decide) = ⊥ := rowLen_injective (funext fun i ↦ by
    have hr := rowLen_twoDiag 0 0 (by decide); rcases i with _ | _ | k
    · exact hr.1.trans (rowLen_bot 0).symm
    · exact hr.2.1.trans (rowLen_bot 1).symm
    · exact (hr.2.2 (k + 2) (by omega)).trans (rowLen_bot (k + 2)).symm)
  have hcheck : ∀ (a₁ b₁ a₂ b₂ c₁ c₂ : ℕ) (h₁ : b₁ ≤ a₁) (h₂ : b₂ ≤ a₂) (h₃ : c₂ ≤ c₁),
      a₂ ≤ 3 → (∀ p ∈ (twoDiag c₁ c₂ h₃).rowLens, 3 < p ∧ p ≤ 5) →
      stickList 2 1 (twoDiag a₂ b₂ h₂) (twoDiag c₁ c₂ h₃).rowLens.reverse = twoDiag a₁ b₁ h₁ →
      (stripPsi 2 1 ⟨twoDiag a₁ b₁ h₁, colLen_zero_ofRowLensFin_le _ _⟩).1.1 = twoDiag a₂ b₂ h₂ ∧
      (stripPsi 2 1 ⟨twoDiag a₁ b₁ h₁, colLen_zero_ofRowLensFin_le _ _⟩).2.1 =
        twoDiag c₁ c₂ h₃ := by
    intro a₁ b₁ a₂ b₂ c₁ c₂ h₁ h₂ h₃ ha₂ hc hstick
    let q : BoundedParts 2 3 × PartsInIoc 3 5 :=
      (⟨twoDiag a₂ b₂ h₂, ⟨colLen_zero_ofRowLensFin_le _ _,
        by rw [(rowLen_twoDiag a₂ b₂ h₂).1]; exact ha₂⟩⟩, ⟨twoDiag c₁ c₂ h₃, hc⟩)
    have hxi : stickXi 2 1 q = ⟨twoDiag a₁ b₁ h₁, colLen_zero_ofRowLensFin_le _ _⟩ :=
      Subtype.ext hstick
    have hpsi := congrArg (stripPsi 2 1) hxi; rw [stripPsi_stickXi] at hpsi
    exact ⟨congrArg (fun x ↦ x.1.1) hpsi.symm, congrArg (fun x ↦ x.2.1) hpsi.symm⟩
  refine ⟨hcard, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hcheck 10 0 2 0 4 4 (by decide) (by decide) (by decide) (by decide)
      (by rw [rowLens_twoDiag_pos 4 4 (by decide) (by decide)]; decide) (by
        rw [rowLens_twoDiag_pos 4 4 (by decide) (by decide)]
        simp [stickList, stickRimHookStep_twoDiag_one])
  · exact hcheck 9 1 1 1 4 4 (by decide) (by decide) (by decide) (by decide)
      (by rw [rowLens_twoDiag_pos 4 4 (by decide) (by decide)]; decide) (by
        rw [rowLens_twoDiag_pos 4 4 (by decide) (by decide)]
        simp [stickList, stickRimHookStep_twoDiag_one])
  · exact hcheck 8 2 1 0 5 4 (by decide) (by decide) (by decide) (by decide)
      (by rw [rowLens_twoDiag_pos 5 4 (by decide) (by decide)]; decide) (by
        rw [rowLens_twoDiag_pos 5 4 (by decide) (by decide)]
        simp [stickList, stickRimHookStep_twoDiag_two, stickRimHookStep_twoDiag_one])
  · exact hcheck 7 3 3 3 4 0 (by decide) (by decide) (by decide) (by decide)
      (by rw [rowLens_twoDiag_zero 4 (by decide)]; decide)
      (by rw [rowLens_twoDiag_zero 4 (by decide)]; simp [stickList, stickRimHookStep_twoDiag_one])
  · exact hcheck 6 4 3 2 5 0 (by decide) (by decide) (by decide) (by decide)
      (by rw [rowLens_twoDiag_zero 5 (by decide)]; decide)
      (by rw [rowLens_twoDiag_zero 5 (by decide)]; simp [stickList, stickRimHookStep_twoDiag_two])
  · have h55 := hcheck 5 5 0 0 5 5 (by decide) (by decide) (by decide) (by decide)
      (by rw [rowLens_twoDiag_pos 5 5 (by decide) (by decide)]; decide) (by
        rw [rowLens_twoDiag_pos 5 5 (by decide) (by decide)]
        simp [stickList, stickRimHookStep_twoDiag_two])
    dsimp only
    change (stripPsi 2 1 ⟨twoDiag 5 5 (by decide), colLen_zero_ofRowLensFin_le _ _⟩).1.1 = ⊥ ∧
      (stripPsi 2 1 ⟨twoDiag 5 5 (by decide), colLen_zero_ofRowLensFin_le _ _⟩).2.1 =
        twoDiag 5 5 (by decide)
    rw [← hbot]; exact h55

/-! ### 5. Corollary 13: Bijection $\Phi^{(a)}$ via `joinParts` -/

private def filterParts (P : ℕ → Prop) [DecidablePred P] (ρ : YoungDiagram) : YoungDiagram :=
  ofRowLens (ρ.rowLens.filter fun x ↦ decide (P x)) (ρ.rowLens_sorted.pairwise.filter _).sortedGE

private theorem rowLens_filterParts (P : ℕ → Prop) [DecidablePred P] (ρ : YoungDiagram) :
    (filterParts P ρ).rowLens = ρ.rowLens.filter fun x ↦ decide (P x) :=
  rowLens_ofRowLens_eq_self fun x hx ↦ ρ.pos_of_mem_rowLens x (List.mem_filter.mp hx).1

private theorem rowMult_filterParts (P : ℕ → Prop) [DecidablePred P] (ρ : YoungDiagram) (k : ℕ) :
    (filterParts P ρ).rowMult k = if P k then ρ.rowMult k else 0 := by
  rw [rowMult_eq_count_rowLens, rowMult_eq_count_rowLens, rowLens_filterParts,
    ← Multiset.filter_coe, Multiset.count_filter]

/-- Splitting equivalence `PartsInIoc c b × PartsLe c ≃ PartsLe b` (for `c ≤ b`) via
`YoungDiagram.joinParts`. -/
def partsInIocProdPartsLeEquivPartsLe {c b : ℕ} (hcb : c ≤ b) :
    PartsInIoc c b × PartsLe c ≃ PartsLe b where
  toFun p := ⟨p.1.1.joinParts p.2.1, by
    rw [rowLen_zero_le_iff_forall_mem_rowLens]; intro x hx
    have hmx : x ∈ (p.1.1.joinParts p.2.1).rowLens := hx
    rw [← Multiset.mem_coe, rowLens_joinParts, Multiset.mem_add, Multiset.mem_coe,
      Multiset.mem_coe] at hmx
    rcases hmx with hx1 | hx2
    · exact (p.1.2 x hx1).2
    · exact (rowLen_zero_le_iff_forall_mem_rowLens.mp p.2.2 x hx2).trans hcb⟩
  invFun ρ :=
    (⟨filterParts (c < ·) ρ.1, fun x hx ↦ by
      rw [rowLens_filterParts, List.mem_filter, decide_eq_true_iff] at hx
      exact ⟨hx.2, rowLen_zero_le_iff_forall_mem_rowLens.mp ρ.2 x hx.1⟩⟩,
     ⟨filterParts (· ≤ c) ρ.1, by
      rw [rowLen_zero_le_iff_forall_mem_rowLens, rowLens_filterParts]
      intro x hx; exact decide_eq_true_iff.mp (List.mem_filter.mp hx).2⟩)
  left_inv p := by
    ext1 <;> apply Subtype.ext <;> refine eq_iff_forall_rowMult.mpr fun k ↦ ?_
    · rw [rowMult_filterParts, rowMult_joinParts]; split_ifs with hk
      · have h0 : p.2.1.rowMult k = 0 := by
          rw [rowMult_eq_count_rowLens, Multiset.coe_count, List.count_eq_zero]
          intro hmem; have := rowLen_zero_le_iff_forall_mem_rowLens.mp p.2.2 k hmem; omega
        omega
      · exact (rowMult_eq_zero_of_partsInIoc p.1.2 (Or.inl (Nat.not_lt.mp hk))).symm
    · rw [rowMult_filterParts, rowMult_joinParts]; split_ifs with hk
      · have := rowMult_eq_zero_of_partsInIoc p.1.2 (Or.inl hk); omega
      · rw [rowMult_eq_count_rowLens, Multiset.coe_count, eq_comm, List.count_eq_zero]
        exact fun hmem ↦ hk (rowLen_zero_le_iff_forall_mem_rowLens.mp p.2.2 k hmem)
  right_inv ρ := by
    apply Subtype.ext; refine eq_iff_forall_rowMult.mpr fun k ↦ ?_
    rw [rowMult_joinParts, rowMult_filterParts, rowMult_filterParts]; split_ifs <;> omega

/-- Energy-preserving bijection $\Phi^{(a)} : \mathscr{P}^{(n)} \times \mathscr{P}_{n+a} \simeq
\mathscr{P}^{(n)}_{n+a} \times \mathscr{P}_{2n+a}$ given by
$\Phi^{(a)}(\nu, \pi) = (\Psi^{(a)}_1(\nu), \Psi^{(a)}_2(\nu) \cup \pi)$ (Corollary 13). -/
def phiEquiv (n a : ℕ) :
    AtMostParts n × PartsLe (n + a) ≃ BoundedParts n (n + a) × PartsLe (2 * n + a) :=
  ((psiEquiv n a).prodCongr (Equiv.refl (PartsLe (n + a)))).trans
    ((Equiv.prodAssoc _ _ _).trans
      ((Equiv.refl (BoundedParts n (n + a))).prodCongr
        (partsInIocProdPartsLeEquivPartsLe (by omega : n + a ≤ 2 * n + a))))

@[simp] theorem phiEquiv_fst (n a : ℕ) (ν : AtMostParts n) (pi : PartsLe (n + a)) :
    (phiEquiv n a (ν, pi)).1 = stripPsi₁ n a ν := by rfl

@[simp] theorem phiEquiv_snd_val (n a : ℕ) (ν : AtMostParts n) (pi : PartsLe (n + a)) :
    (phiEquiv n a (ν, pi)).2.1 = (stripPsi₂ n a ν).1.joinParts pi.1 := by rfl

/-- `phiEquiv` preserves total cell count (`ν.1.card + pi.1.card`). -/
theorem card_phiEquiv (n a : ℕ) (ν : AtMostParts n) (pi : PartsLe (n + a)) :
    ν.1.card + pi.1.card =
      (phiEquiv n a (ν, pi)).1.1.card + (phiEquiv n a (ν, pi)).2.1.card := by
  rw [phiEquiv_fst, phiEquiv_snd_val, card_joinParts]
  dsimp only [stripPsi₁, stripPsi₂]; rw [← add_assoc, ← card_stripPsi n a ν]

/-- Energy-`M` restriction of `phiEquiv`. -/
def phiCardEquiv (n a M : ℕ) :
    {p : AtMostParts n × PartsLe (n + a) // p.1.1.card + p.2.1.card = M} ≃
      {q : BoundedParts n (n + a) × PartsLe (2 * n + a) // q.1.1.card + q.2.1.card = M} where
  toFun p := ⟨phiEquiv n a p.1, by rw [← card_phiEquiv n a p.1.1 p.1.2, p.2]⟩
  invFun q := ⟨(phiEquiv n a).symm q.1, by
    have h := card_phiEquiv n a ((phiEquiv n a).symm q.1).1 ((phiEquiv n a).symm q.1).2
    rw [(phiEquiv n a).apply_symm_apply q.1] at h; rw [h, q.2]⟩
  left_inv p := Subtype.ext ((phiEquiv n a).left_inv p.1)
  right_inv q := Subtype.ext ((phiEquiv n a).right_inv q.1)

/-- Equality of energy-`M` slice cardinalities induced by `phiCardEquiv`. -/
theorem card_atMostParts_prod_partsLe_eq (n a M : ℕ) :
    Fintype.card {p : AtMostParts n × PartsLe (n + a) // p.1.1.card + p.2.1.card = M} =
      Fintype.card {q : BoundedParts n (n + a) × PartsLe (2 * n + a) //
        q.1.1.card + q.2.1.card = M} :=
  Fintype.card_congr (phiCardEquiv n a M)

end Papers.arxiv_2412_19503
