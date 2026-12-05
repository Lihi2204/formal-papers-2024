module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. E. Calderón, E. Villar-Sepúlveda,
   "Unifying topological entropy notions for piecewise continuous maps on the interval",
   arXiv:2404.10867, https://arxiv.org/abs/2404.10867. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Order.Interval.Subdivision
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2404_10867.Defs

import Mathlib.Analysis.Real.Cardinality
import Mathlib.Data.Set.Countable
import Mathlib.Topology.Order.Compact

/-!
# Boundary Finiteness, Iterates, Density of Regular Points, and Semiconjugacy Images

Structural theory of boundaries $\Delta_f$, iterated boundaries $\Delta_f^m$, regular-orbit sets
$\widetilde X_f$, finite fibers, and semiconjugacy boundary/regular-point preservation for
piecewise continuous interval maps (`arXiv:2404.10867`, `main.tex:86-133, 207-212`).

## Main declarations

- `Papers.arxiv_2404_10867.iterBoundary`, `Papers.arxiv_2404_10867.regularPointsOf`:
  iterated boundary sets and regular-orbit sets for arbitrary `(f, Δ)`.
- `Papers.arxiv_2404_10867.PcMap.regularPoints_iterate`: $\widetilde X_f = \widetilde X_{f^k}$
  for `k ≥ 1` (`Lemma \ref{Xtilde.F}`, `main.tex:99-101`).
- `Papers.arxiv_2404_10867.PcMap.exists_strictIntervalSubdivision_pieces`: canonical strict
  subdivision of `[a, b]` whose interior nodes form `f.boundarySet` and whose open cells match
  `f.pieces` (`Remark \ref{CRITICAL}(b)`).
- `Papers.arxiv_2404_10867.PcMap.finite_boundarySet`,
  `Papers.arxiv_2404_10867.PcMap.ncard_boundarySet`: finiteness and `#Δ_f = N - 1`.
- `Papers.arxiv_2404_10867.strictMonoOn_or_strictAntiOn_Ioo_of_no_crit`: local injectivity on an
  open interval without critical points implies strict monotonicity or strict antitonicity.
- `Papers.arxiv_2404_10867.PcMap.finite_preimage`,
  `Papers.arxiv_2404_10867.PcMap.finite_iterBoundarySet`,
  `Papers.arxiv_2404_10867.PcMap.isClosed_iterBoundarySet`: finiteness and closedness of
  preimages and $\Delta_f^m$ (`Remark \ref{CRITICAL}(a)`).
- `Papers.arxiv_2404_10867.PcMap.dense_regularPoints`,
  `Papers.arxiv_2404_10867.PcMap.nonempty_regularPoints`: non-emptiness and density of
  $\widetilde X_f$ (`main.tex:111`).
- `Papers.arxiv_2404_10867.IsTopSemiConj.image_boundarySet`,
  `Papers.arxiv_2404_10867.IsTopSemiConj.ncard_boundarySet_le`,
  `Papers.arxiv_2404_10867.IsTopSemiConj.preimage_regularPoints`,
  `Papers.arxiv_2404_10867.IsTopSemiConj.image_regularPoints`: `Remark \ref{REMARK.CONJUGATE}`
  (`main.tex:131`).

## Source correspondence

- `main.tex:86-96`: `iterBoundary`, `regularPointsOf`.
- `main.tex:99-101`: `PcMap.regularPoints_iterate`.
- `main.tex:111`: `PcMap.dense_regularPoints`, `PcMap.nonempty_regularPoints`.
- `main.tex:131`: `IsTopSemiConj.image_boundarySet`,
  `IsTopSemiConj.ncard_boundarySet_le`, `IsTopSemiConj.image_regularPoints`.
- `main.tex:207-212`: `PcMap.ncard_boundarySet`, `PcMap.finite_preimage`,
  `PcMap.finite_iterBoundarySet`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2404_10867

open Filter Function Set Topology
open scoped Topology

section GenericBoundary

/-- Iterated boundary set `Δ^m := ⋃ j < m, f^{-j}(Δ)` for an arbitrary self-map and boundary
set (`main.tex:88`). -/
def iterBoundary {α : Type*} (f : α → α) (Δ : Set α) (m : ℕ) : Set α :=
  ⋃ j ∈ Finset.range m, (f^[j]) ⁻¹' Δ

/-- Definitional expansion of `iterBoundary`. -/
theorem iterBoundary_def {α : Type*} (f : α → α) (Δ : Set α) (m : ℕ) :
    iterBoundary f Δ m = ⋃ j ∈ Finset.range m, (f^[j]) ⁻¹' Δ := by rfl

/-- Membership characterization for `iterBoundary`. -/
@[simp, grind =]
theorem mem_iterBoundary_iff {α : Type*} {f : α → α} {Δ : Set α} {m : ℕ} {x : α} :
    x ∈ iterBoundary f Δ m ↔ ∃ j < m, f^[j] x ∈ Δ := by
  rw [iterBoundary_def]
  simp only [Set.mem_iUnion, Set.mem_preimage, Finset.mem_range, exists_prop]

/-- At `m = 0`, `iterBoundary f Δ 0 = ∅`. -/
@[simp]
theorem iterBoundary_zero {α : Type*} (f : α → α) (Δ : Set α) :
    iterBoundary f Δ 0 = ∅ := by
  ext x
  simp

/-- At `m = 1`, `iterBoundary f Δ 1 = Δ`. -/
@[simp]
theorem iterBoundary_one {α : Type*} (f : α → α) (Δ : Set α) :
    iterBoundary f Δ 1 = Δ := by
  ext x
  simp

/-- `iterBoundary f ∅ m = ∅`. -/
@[simp]
theorem iterBoundary_empty {α : Type*} (f : α → α) (m : ℕ) :
    iterBoundary f ∅ m = ∅ := by
  ext x
  simp

/-- Monotonicity of `m ↦ iterBoundary f Δ m`. -/
theorem iterBoundary_mono {α : Type*} {f : α → α} {Δ : Set α} {m n : ℕ} (hmn : m ≤ n) :
    iterBoundary f Δ m ⊆ iterBoundary f Δ n := by
  intro x hx
  rcases mem_iterBoundary_iff.mp hx with ⟨j, hj, hmem⟩
  exact mem_iterBoundary_iff.mpr ⟨j, lt_of_lt_of_le hj hmn, hmem⟩

/-- Recurrence `iterBoundary f Δ (m + 1) = iterBoundary f Δ m ∪ f^[m] ⁻¹' Δ`. -/
theorem iterBoundary_succ {α : Type*} (f : α → α) (Δ : Set α) (m : ℕ) :
    iterBoundary f Δ (m + 1) = iterBoundary f Δ m ∪ (f^[m]) ⁻¹' Δ := by
  ext x
  simp only [mem_iterBoundary_iff, Set.mem_union, Set.mem_preimage]
  constructor
  · rintro ⟨j, hj, hmem⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
    · exact Or.inl ⟨j, hlt, hmem⟩
    · exact Or.inr hmem
  · rintro (⟨j, hj, hmem⟩ | hmem)
    · exact ⟨j, Nat.lt_succ_of_lt hj, hmem⟩
    · exact ⟨m, Nat.lt_succ_self m, hmem⟩

/-- Iterated boundary of the iterate `f^[k]` equals `iterBoundary f Δ (n * k)`. -/
theorem iterBoundary_iterate {α : Type*} (f : α → α) (Δ : Set α) (k n : ℕ) :
    iterBoundary (f^[k]) (iterBoundary f Δ k) n = iterBoundary f Δ (n * k) := by
  ext x
  simp only [mem_iterBoundary_iff]
  constructor
  · rintro ⟨q, hqn, r, hrk, hmem⟩
    refine ⟨q * k + r, ?_, ?_⟩
    · calc
        q * k + r < q * k + k := Nat.add_lt_add_left hrk (q * k)
        _ = (q + 1) * k := by ring
        _ ≤ n * k := Nat.mul_le_mul_right k hqn
    · rw [add_comm, Function.iterate_add_apply, mul_comm q k, Function.iterate_mul]
      exact hmem
  · rintro ⟨j, hj, hmem⟩
    rcases eq_or_ne k 0 with rfl | hk0
    · simp at hj
    · refine ⟨j / k, Nat.div_lt_of_lt_mul (by rwa [mul_comm]), j % k,
        Nat.mod_lt j (Nat.pos_of_ne_zero hk0), ?_⟩
      rw [← Function.iterate_mul, ← Function.iterate_add_apply, add_comm,
        Nat.div_add_mod j k]
      exact hmem

/-- Regular-orbit set `⋂ n : ℕ, f^{-n}(Δᶜ)` for an arbitrary pair `(f, Δ)` (`main.tex:95`). -/
def regularPointsOf {α : Type*} (f : α → α) (Δ : Set α) : Set α :=
  ⋂ n : ℕ, (f^[n]) ⁻¹' Δᶜ

/-- Definitional expansion of `regularPointsOf`. -/
theorem regularPointsOf_def {α : Type*} (f : α → α) (Δ : Set α) :
    regularPointsOf f Δ = ⋂ n : ℕ, (f^[n]) ⁻¹' Δᶜ := by rfl

/-- Membership characterization for `regularPointsOf`. -/
@[simp, grind =]
theorem mem_regularPointsOf_iff {α : Type*} {f : α → α} {Δ : Set α} {x : α} :
    x ∈ regularPointsOf f Δ ↔ ∀ n : ℕ, f^[n] x ∉ Δ := by
  rw [regularPointsOf_def]
  simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_compl_iff]

/-- `regularPointsOf f Δ` is `f`-invariant. -/
theorem mapsTo_regularPointsOf {α : Type*} (f : α → α) (Δ : Set α) :
    MapsTo f (regularPointsOf f Δ) (regularPointsOf f Δ) := by
  intro x hx
  rw [mem_regularPointsOf_iff] at hx ⊢
  intro n
  rw [← Function.iterate_succ_apply]
  exact hx (n + 1)

/-- For every `k ≥ 1`, `regularPointsOf (f^[k]) (iterBoundary f Δ k) = regularPointsOf f Δ`
(`Lemma \ref{Xtilde.F}`, `main.tex:99-101`). -/
theorem regularPointsOf_iterate {α : Type*} (f : α → α) (Δ : Set α) {k : ℕ} (hk : 1 ≤ k) :
    regularPointsOf (f^[k]) (iterBoundary f Δ k) = regularPointsOf f Δ := by
  ext x
  simp only [mem_regularPointsOf_iff, mem_iterBoundary_iff, not_exists, not_and]
  constructor
  · intro h m
    have hkpos : 0 < k := hk
    have hq := h (m / k) (m % k) (Nat.mod_lt m hkpos)
    rw [← Function.iterate_mul, ← Function.iterate_add_apply, add_comm,
      Nat.div_add_mod m k] at hq
    exact hq
  · intro h q r _
    rw [← Function.iterate_mul, ← Function.iterate_add_apply, add_comm, mul_comm k q]
    exact h (q * k + r)

/-- `PcMap.iterBoundarySet` coincides with `iterBoundary f f.boundarySet`. -/
theorem PcMap.iterBoundarySet_eq {a b : ℝ} {hab : a < b} (f : PcMap hab) (m : ℕ) :
    f.iterBoundarySet m = iterBoundary f f.boundarySet m := by
  ext x
  simp

/-- `PcMap.regularPoints` coincides with `regularPointsOf f f.boundarySet`. -/
theorem PcMap.regularPoints_eq {a b : ℝ} {hab : a < b} (f : PcMap hab) :
    f.regularPoints = regularPointsOf f f.boundarySet := by
  ext x
  simp

/-- For every `PcMap` `f` and integer `k ≥ 1`, `widetilde X_f = widetilde X_{f^k}`
(`Lemma \ref{Xtilde.F}`, `main.tex:99-101`). -/
theorem PcMap.regularPoints_iterate {a b : ℝ} {hab : a < b} (f : PcMap hab) {k : ℕ}
    (hk : 1 ≤ k) :
    regularPointsOf (f^[k]) (f.iterBoundarySet k) = f.regularPoints := by
  rw [f.iterBoundarySet_eq, regularPointsOf_iterate f f.boundarySet hk, f.regularPoints_eq]

end GenericBoundary

section BoundaryStructure

variable {a b : ℝ} {hab : a < b} (f : PcMap hab)

private noncomputable def pieceInf (i : Fin f.numPieces) : ℝ :=
  sInf (Subtype.val '' f.pieces i)

private noncomputable def pieceSup (i : Fin f.numPieces) : ℝ :=
  sSup (Subtype.val '' f.pieces i)

private lemma bddBelow_piece (i : Fin f.numPieces) : BddBelow (Subtype.val '' f.pieces i) :=
  ⟨a, by rintro _ ⟨x, _, rfl⟩; exact x.2.1⟩

private lemma bddAbove_piece (i : Fin f.numPieces) : BddAbove (Subtype.val '' f.pieces i) :=
  ⟨b, by rintro _ ⟨x, _, rfl⟩; exact x.2.2⟩

private lemma nonempty_val_piece (i : Fin f.numPieces) : (Subtype.val '' f.pieces i).Nonempty :=
  (f.nonempty_piece i).image Subtype.val

private lemma a_le_pieceInf (i : Fin f.numPieces) : a ≤ pieceInf f i :=
  le_csInf (nonempty_val_piece f i) (by rintro _ ⟨x, _, rfl⟩; exact x.2.1)

private lemma pieceSup_le_b (i : Fin f.numPieces) : pieceSup f i ≤ b :=
  csSup_le (nonempty_val_piece f i) (by rintro _ ⟨x, _, rfl⟩; exact x.2.2)

private lemma pieceInf_le_val {i : Fin f.numPieces} {x : Set.Icc a b} (hx : x ∈ f.pieces i) :
    pieceInf f i ≤ (x : ℝ) :=
  csInf_le (bddBelow_piece f i) ⟨x, hx, rfl⟩

private lemma val_le_pieceSup {i : Fin f.numPieces} {x : Set.Icc a b} (hx : x ∈ f.pieces i) :
    (x : ℝ) ≤ pieceSup f i :=
  le_csSup (bddAbove_piece f i) ⟨x, hx, rfl⟩

private lemma pieceInf_le_pieceSup (i : Fin f.numPieces) : pieceInf f i ≤ pieceSup f i := by
  obtain ⟨x, hx⟩ := f.nonempty_piece i
  exact (pieceInf_le_val f hx).trans (val_le_pieceSup f hx)

private lemma mem_piece_of_Ioo {i : Fin f.numPieces} {x : Set.Icc a b}
    (h1 : pieceInf f i < (x : ℝ)) (h2 : (x : ℝ) < pieceSup f i) :
    x ∈ f.pieces i := by
  obtain ⟨_, ⟨y, hy, rfl⟩, hyx⟩ :=
    (csInf_lt_iff (bddBelow_piece f i) (nonempty_val_piece f i)).mp h1
  obtain ⟨_, ⟨z, hz, rfl⟩, hxz⟩ :=
    (lt_csSup_iff (bddAbove_piece f i) (nonempty_val_piece f i)).mp h2
  exact (f.ordConnected_piece i).out hy hz ⟨Subtype.coe_le_coe.mp hyx.le,
    Subtype.coe_le_coe.mp hxz.le⟩

private lemma pieceInf_lt_val_of_ne_leftEnd {i : Fin f.numPieces} {x : Set.Icc a b}
    (hx : x ∈ f.pieces i) (hne : x ≠ PcMap.leftEnd (hab := hab)) :
    pieceInf f i < (x : ℝ) := by
  rcases eq_or_lt_of_le (pieceInf_le_val f hx) with heq | hlt
  · exfalso
    rcases Metric.isOpen_iff.mp (f.isOpen_piece i) x hx with ⟨ε, hε, hball⟩
    have hax : a < (x : ℝ) :=
      lt_of_le_of_ne x.2.1 (fun h ↦ hne (Subtype.ext (by simp [h])))
    let y : Set.Icc a b := ⟨max a ((x : ℝ) - ε / 2),
      ⟨le_max_left _ _, max_le hab.le (by linarith [x.2.2])⟩⟩
    have hyx : (y : ℝ) < (x : ℝ) := max_lt hax (by linarith)
    have hyball : y ∈ Metric.ball x ε := by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      have h1 : (x : ℝ) - ε / 2 ≤ (y : ℝ) := le_max_right _ _
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    have hy_mem : y ∈ f.pieces i := hball hyball
    have := pieceInf_le_val f hy_mem
    linarith
  · exact hlt

private lemma val_lt_pieceSup_of_ne_rightEnd {i : Fin f.numPieces} {x : Set.Icc a b}
    (hx : x ∈ f.pieces i) (hne : x ≠ PcMap.rightEnd (hab := hab)) :
    (x : ℝ) < pieceSup f i := by
  rcases eq_or_lt_of_le (val_le_pieceSup f hx) with heq | hlt
  · exfalso
    rcases Metric.isOpen_iff.mp (f.isOpen_piece i) x hx with ⟨ε, hε, hball⟩
    have hxb : (x : ℝ) < b :=
      lt_of_le_of_ne x.2.2 (fun h ↦ hne (Subtype.ext (by simp [h])))
    let y : Set.Icc a b := ⟨min b ((x : ℝ) + ε / 2),
      ⟨le_min hab.le (by linarith [x.2.1]), min_le_left _ _⟩⟩
    have hxy : (x : ℝ) < (y : ℝ) := lt_min hxb (by linarith)
    have hyball : y ∈ Metric.ball x ε := by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      have h1 : (y : ℝ) ≤ (x : ℝ) + ε / 2 := min_le_right _ _
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    have hy_mem : y ∈ f.pieces i := hball hyball
    have := val_le_pieceSup f hy_mem
    linarith
  · exact hlt

private lemma pieceInf_lt_pieceSup (i : Fin f.numPieces) : pieceInf f i < pieceSup f i := by
  obtain ⟨x, hx⟩ := f.nonempty_piece i
  by_cases hxa : x = PcMap.leftEnd (hab := hab)
  · subst hxa
    exact (pieceInf_le_val f hx).trans_lt
      (val_lt_pieceSup_of_ne_rightEnd f hx (PcMap.leftEnd_lt_rightEnd (hab := hab)).ne)
  · exact (pieceInf_lt_val_of_ne_leftEnd f hx hxa).trans_le (val_le_pieceSup f hx)

private lemma pieceInf_zero : pieceInf f ⟨0, f.one_le_numPieces⟩ = a :=
  le_antisymm (by simpa using pieceInf_le_val f f.leftEnd_mem_piece_zero) (a_le_pieceInf f _)

private lemma pieceSup_last :
    pieceSup f ⟨f.numPieces - 1, Nat.sub_lt f.one_le_numPieces zero_lt_one⟩ = b :=
  le_antisymm (pieceSup_le_b f _) (by simpa using val_le_pieceSup f f.rightEnd_mem_piece_last)

private lemma pieceSup_le_pieceInf_of_lt {i j : Fin f.numPieces} (hij : i < j) :
    pieceSup f i ≤ pieceInf f j := by
  refine csSup_le (nonempty_val_piece f i) ?_
  rintro _ ⟨x, hx, rfl⟩
  refine le_csInf (nonempty_val_piece f j) ?_
  rintro _ ⟨y, hy, rfl⟩
  exact (Subtype.coe_lt_coe.mpr (f.sorted hij x hx y hy)).le

private lemma closure_piece_subset (i : Fin f.numPieces) :
    closure (f.pieces i) ⊆
      {x : Set.Icc a b | pieceInf f i ≤ (x : ℝ) ∧ (x : ℝ) ≤ pieceSup f i} := by
  have hcl : IsClosed {x : Set.Icc a b | pieceInf f i ≤ (x : ℝ) ∧ (x : ℝ) ≤ pieceSup f i} :=
    (isClosed_le continuous_const continuous_subtype_val).inter
      (isClosed_le continuous_subtype_val continuous_const)
  refine (hcl.closure_subset_iff).mpr fun x hx ↦ ?_
  exact ⟨pieceInf_le_val f hx, val_le_pieceSup f hx⟩

private lemma Icc_subset_closure_piece (i : Fin f.numPieces) :
    {x : Set.Icc a b | pieceInf f i ≤ (x : ℝ) ∧ (x : ℝ) ≤ pieceSup f i} ⊆
      closure (f.pieces i) := by
  intro x ⟨h1, h2⟩
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hlt : pieceInf f i < pieceSup f i := pieceInf_lt_pieceSup f i
  let lo : ℝ := max (pieceInf f i) ((x : ℝ) - ε / 2)
  let hi : ℝ := min (pieceSup f i) ((x : ℝ) + ε / 2)
  have hlohi : lo < hi := by
    simp only [lo, hi, lt_min_iff, max_lt_iff]
    exact ⟨⟨hlt, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  let m : ℝ := (lo + hi) / 2
  have hm_lo : lo < m := by dsimp [m]; linarith
  have hm_hi : m < hi := by dsimp [m]; linarith
  have hmIcc : m ∈ Set.Icc a b :=
    ⟨(a_le_pieceInf f i).trans ((le_max_left _ _).trans hm_lo.le),
      (hm_hi.le.trans (min_le_left _ _)).trans (pieceSup_le_b f i)⟩
  let y : Set.Icc a b := ⟨m, hmIcc⟩
  refine ⟨y, mem_piece_of_Ioo f ((le_max_left _ _).trans_lt hm_lo)
    (hm_hi.trans_le (min_le_left _ _)), ?_⟩
  rw [Subtype.dist_eq, Real.dist_eq]
  have hy1 : (x : ℝ) - ε / 2 < (y : ℝ) := (le_max_right _ _).trans_lt hm_lo
  have hy2 : (y : ℝ) < (x : ℝ) + ε / 2 := hm_hi.trans_le (min_le_right _ _)
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

private lemma closure_piece_eq (i : Fin f.numPieces) :
    closure (f.pieces i) =
      {x : Set.Icc a b | pieceInf f i ≤ (x : ℝ) ∧ (x : ℝ) ≤ pieceSup f i} :=
  Set.Subset.antisymm (closure_piece_subset f i) (Icc_subset_closure_piece f i)

private lemma pieceSup_castSucc_eq_pieceInf_succ {i : Fin f.numPieces}
    (hi : i.1 + 1 < f.numPieces) :
    pieceSup f i = pieceInf f ⟨i.1 + 1, hi⟩ := by
  let j : Fin f.numPieces := ⟨i.1 + 1, hi⟩
  have hij : i < j := Fin.lt_def.mpr (Nat.lt_succ_self i.1)
  refine le_antisymm (pieceSup_le_pieceInf_of_lt f hij) ?_
  by_contra! hlt
  let mVal : ℝ := (pieceSup f i + pieceInf f j) / 2
  have hmIcc : mVal ∈ Set.Icc a b :=
    ⟨(a_le_pieceInf f i).trans (by dsimp [mVal]; linarith [pieceInf_le_pieceSup f i, hlt]),
      le_trans (by dsimp [mVal]; linarith [pieceInf_le_pieceSup f j, hlt])
        (pieceSup_le_b f j)⟩
  let m : Set.Icc a b := ⟨mVal, hmIcc⟩
  have hm_cov : m ∈ ⋃ k, closure (f.pieces k) := f.iUnion_closure_eq_univ.symm ▸ Set.mem_univ m
  rcases Set.mem_iUnion.mp hm_cov with ⟨k, hk⟩
  rw [closure_piece_eq f k] at hk
  rcases le_or_gt k i with hki | hik
  · have hsup : pieceSup f k ≤ pieceSup f i := by
      rcases eq_or_lt_of_le hki with rfl | hklt
      · exact le_rfl
      · exact (pieceSup_le_pieceInf_of_lt f hklt).trans (pieceInf_le_pieceSup f i)
    have : mVal ≤ pieceSup f i := hk.2.trans hsup
    dsimp [mVal] at this
    linarith
  · have hjk : j ≤ k := Fin.le_iff_val_le_val.mpr (Fin.lt_def.mp hik)
    have hinf : pieceInf f j ≤ pieceInf f k := by
      rcases eq_or_lt_of_le hjk with rfl | hjlt
      · exact le_rfl
      · exact (pieceInf_le_pieceSup f j).trans (pieceSup_le_pieceInf_of_lt f hjlt)
    have : pieceInf f j ≤ mVal := hinf.trans hk.1
    dsimp [mVal] at this
    linarith

/-- Every `PcMap` admits a canonical strict interval subdivision `s : Fin (N + 1) → Set.Icc a b`
from `leftEnd` to `rightEnd` whose interior nodes form `f.boundarySet` and whose open cells match
the interior of `f.pieces` (`Remark \ref{CRITICAL}(b)`, `main.tex:210`). -/
theorem PcMap.exists_strictIntervalSubdivision_pieces :
    ∃ s : Fin (f.numPieces + 1) → Set.Icc a b,
      Order.IsStrictIntervalSubdivision s (PcMap.leftEnd (hab := hab))
        (PcMap.rightEnd (hab := hab)) ∧
      (∀ i : Fin f.numPieces, Set.Ioo (s i.castSucc) (s i.succ) ⊆ f.pieces i ∧
        f.pieces i ⊆ Set.Icc (s i.castSucc) (s i.succ) ∧
        (s i.castSucc < s i.succ) ∧
        (0 < i.1 → s i.castSucc ∉ f.pieces i) ∧
        (i.1 + 1 < f.numPieces → s i.succ ∉ f.pieces i)) ∧
      f.boundarySet = Set.image s {k : Fin (f.numPieces + 1) | 0 < k.1 ∧ k.1 < f.numPieces} := by
  let sVal : Fin (f.numPieces + 1) → ℝ := fun k ↦
    if hk : k.1 = 0 then a
    else if hk' : k.1 < f.numPieces then pieceInf f ⟨k.1, hk'⟩
    else b
  have hsVal_Icc : ∀ k : Fin (f.numPieces + 1), sVal k ∈ Set.Icc a b := fun k ↦ by
    dsimp only [sVal]
    split_ifs with h0 hk'
    · exact Set.left_mem_Icc.mpr hab.le
    · exact ⟨a_le_pieceInf f _, (pieceInf_le_pieceSup f _).trans (pieceSup_le_b f _)⟩
    · exact Set.right_mem_Icc.mpr hab.le
  let s : Fin (f.numPieces + 1) → Set.Icc a b := fun k ↦ ⟨sVal k, hsVal_Icc k⟩
  have hsVal_castSucc : ∀ i : Fin f.numPieces, sVal i.castSucc = pieceInf f i := fun i ↦ by
    dsimp only [sVal, Fin.val_castSucc]
    split_ifs with h0 hi
    · have hi0 : i = ⟨0, f.one_le_numPieces⟩ := Fin.ext h0
      subst hi0
      exact (pieceInf_zero f).symm
    · rfl
    · exact absurd i.isLt hi
  have hsVal_succ : ∀ i : Fin f.numPieces, sVal i.succ = pieceSup f i := fun i ↦ by
    dsimp only [sVal, Fin.val_succ]
    rw [dite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero _))]
    split_ifs with hi
    · exact (pieceSup_castSucc_eq_pieceInf_succ f hi).symm
    · have hilast : i = ⟨f.numPieces - 1, Nat.sub_lt f.one_le_numPieces zero_lt_one⟩ :=
        Fin.ext (by dsimp; have := i.isLt; omega)
      subst hilast
      exact (pieceSup_last f).symm
  have hstep : ∀ i : Fin f.numPieces, s i.castSucc < s i.succ := fun i ↦ by
    change sVal i.castSucc < sVal i.succ
    rw [hsVal_castSucc, hsVal_succ]
    exact pieceInf_lt_pieceSup f i
  have hsMono : StrictMono s := by
    intro k₁ k₂ hlt
    rw [Fin.lt_def] at hlt
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hlt
    clear hlt
    induction d generalizing k₁ k₂ with
    | zero =>
      have hk1 : k₁.1 < f.numPieces := by have := k₂.isLt; omega
      have hk1_eq : k₁ = (⟨k₁.1, hk1⟩ : Fin f.numPieces).castSucc := Fin.ext rfl
      have hk2_eq : k₂ = (⟨k₁.1, hk1⟩ : Fin f.numPieces).succ := Fin.ext (by simp; omega)
      rw [hk1_eq, hk2_eq]
      exact hstep ⟨k₁.1, hk1⟩
    | succ d ih =>
      let mid : Fin (f.numPieces + 1) := ⟨k₁.1 + d + 1, by have := k₂.isLt; omega⟩
      have h1 : s k₁ < s mid := ih (k₁ := k₁) (k₂ := mid) rfl
      have h2 : s mid < s k₂ := by
        have hmid_lt : mid.1 < f.numPieces := by
          have := k₂.isLt; dsimp [mid] at *; omega
        have hmid : mid = (⟨mid.1, hmid_lt⟩ : Fin f.numPieces).castSucc := Fin.ext rfl
        have hk2 : k₂ = (⟨mid.1, hmid_lt⟩ : Fin f.numPieces).succ :=
          Fin.ext (by dsimp [mid]; omega)
        rw [hmid, hk2]
        exact hstep ⟨mid.1, hmid_lt⟩
      exact h1.trans h2
  have hs0 : s 0 = PcMap.leftEnd (hab := hab) := Subtype.ext (by simp [s, sVal])
  have hslast : s (Fin.last f.numPieces) = PcMap.rightEnd (hab := hab) := Subtype.ext (by
    dsimp [s, sVal]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.ne_of_gt f.one_le_numPieces)),
      dite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl _)), PcMap.coe_rightEnd])
  have hsSub : Order.IsStrictIntervalSubdivision s (PcMap.leftEnd (hab := hab))
      (PcMap.rightEnd (hab := hab)) :=
    Order.isStrictIntervalSubdivision_iff.mpr ⟨hsMono, hs0, hslast⟩
  have hpieces : ∀ i : Fin f.numPieces, Set.Ioo (s i.castSucc) (s i.succ) ⊆ f.pieces i ∧
      f.pieces i ⊆ Set.Icc (s i.castSucc) (s i.succ) ∧
      (s i.castSucc < s i.succ) ∧
      (0 < i.1 → s i.castSucc ∉ f.pieces i) ∧
      (i.1 + 1 < f.numPieces → s i.succ ∉ f.pieces i) := fun i ↦ by
    refine ⟨?_, ?_, hstep i, ?_, ?_⟩
    · intro x hx
      have hx1 : pieceInf f i < (x : ℝ) := by
        simpa [s, hsVal_castSucc] using Subtype.coe_lt_coe.mpr hx.1
      have hx2 : (x : ℝ) < pieceSup f i := by
        simpa [s, hsVal_succ] using Subtype.coe_lt_coe.mpr hx.2
      exact mem_piece_of_Ioo f hx1 hx2
    · intro x hx
      refine ⟨Subtype.coe_le_coe.mp ?_, Subtype.coe_le_coe.mp ?_⟩
      · simpa [s, hsVal_castSucc] using pieceInf_le_val f hx
      · simpa [s, hsVal_succ] using val_le_pieceSup f hx
    · intro hi0 hmem
      have hne : s i.castSucc ≠ PcMap.leftEnd (hab := hab) := by
        rw [← hs0]
        exact (hsMono (Fin.lt_def.mpr (by simpa [Fin.val_castSucc] using hi0))).ne'
      have hlt := pieceInf_lt_val_of_ne_leftEnd f hmem hne
      have heq : (s i.castSucc : ℝ) = pieceInf f i := hsVal_castSucc i
      linarith
    · intro hin hmem
      have hne : s i.succ ≠ PcMap.rightEnd (hab := hab) := by
        rw [← hslast]
        refine (hsMono (Fin.lt_def.mpr ?_)).ne
        simpa [Fin.val_succ] using hin
      have hlt := val_lt_pieceSup_of_ne_rightEnd f hmem hne
      have heq : (s i.succ : ℝ) = pieceSup f i := hsVal_succ i
      linarith
  have hfrontier : ∀ i : Fin f.numPieces,
      frontier (f.pieces i) =
        (if 0 < i.1 then {s i.castSucc} else ∅) ∪
          (if i.1 + 1 < f.numPieces then {s i.succ} else ∅) := fun i ↦ by
    have hclo : closure (f.pieces i) = Set.Icc (s i.castSucc) (s i.succ) := by
      ext x
      rw [closure_piece_eq f i]
      simp only [Set.mem_ofPred_eq, Set.mem_Icc, ← hsVal_castSucc i, ← hsVal_succ i]
      rfl
    have hint : interior (f.pieces i) = f.pieces i := (f.isOpen_piece i).interior_eq
    ext x
    rw [frontier, Set.mem_sdiff, hclo, hint]
    constructor
    · rintro ⟨hxIcc, hxnot⟩
      rcases eq_or_lt_of_le hxIcc.1 with hxa | hxa
      · left
        have hi0 : 0 < i.1 := by
          by_contra hle
          have := f.one_le_numPieces
          have hi_eq : i = ⟨0, f.one_le_numPieces⟩ := Fin.ext (by dsimp; omega)
          subst hi_eq
          have h0 : s (0 : Fin (f.numPieces + 1)) = PcMap.leftEnd (hab := hab) := hs0
          exact hxnot (hxa ▸ h0.symm ▸ f.leftEnd_mem_piece_zero)
        simp [hi0, hxa]
      · rcases eq_or_lt_of_le hxIcc.2 with hxb | hxb
        · right
          have hin : i.1 + 1 < f.numPieces := by
            by_contra hge
            have := i.isLt
            have := f.one_le_numPieces
            have hi_eq : i = ⟨f.numPieces - 1, Nat.sub_lt f.one_le_numPieces zero_lt_one⟩ :=
              Fin.ext (by dsimp; omega)
            subst hi_eq
            have hlast : (⟨f.numPieces - 1, Nat.sub_lt f.one_le_numPieces zero_lt_one⟩ :
                Fin f.numPieces).succ = Fin.last f.numPieces :=
              Fin.ext (by simp; omega)
            rw [hxb, hlast, hslast] at hxnot
            exact hxnot f.rightEnd_mem_piece_last
          simp [hin, hxb]
        · exact absurd ((hpieces i).1 ⟨hxa, hxb⟩) hxnot
    · rintro (hleft | hright)
      · split_ifs at hleft with hi0
        · rcases Set.mem_singleton_iff.mp hleft with rfl
          exact ⟨⟨le_rfl, (hstep i).le⟩, (hpieces i).2.2.2.1 hi0⟩
        · simp at hleft
      · split_ifs at hright with hin
        · rcases Set.mem_singleton_iff.mp hright with rfl
          exact ⟨⟨(hstep i).le, le_rfl⟩, (hpieces i).2.2.2.2 hin⟩
        · simp at hright
  refine ⟨s, hsSub, hpieces, ?_⟩
  ext x
  rw [f.mem_boundarySet_iff]
  constructor
  · rintro ⟨i, hi⟩
    rw [hfrontier i] at hi
    rcases hi with hleft | hright
    · split_ifs at hleft with hi0
      · rcases Set.mem_singleton_iff.mp hleft with rfl
        exact ⟨i.castSucc, ⟨hi0, i.isLt⟩, rfl⟩
      · simp at hleft
    · split_ifs at hright with hin
      · rcases Set.mem_singleton_iff.mp hright with rfl
        exact ⟨i.succ, ⟨Nat.succ_pos _, hin⟩, rfl⟩
      · simp at hright
  · rintro ⟨k, ⟨hk0, hkn⟩, rfl⟩
    refine ⟨⟨k.1, hkn⟩, ?_⟩
    rw [hfrontier ⟨k.1, hkn⟩]
    left
    simp only [hk0, ↓reduceIte]
    rfl

/-- `f.boundarySet` (`Δ_f`) is finite (`Remark \ref{CRITICAL}(a)`, `main.tex:209`). -/
theorem PcMap.finite_boundarySet : f.boundarySet.Finite := by
  obtain ⟨s, _, _, hbd⟩ := f.exists_strictIntervalSubdivision_pieces
  rw [hbd]
  exact Set.toFinite _

/-- `#Δ_f = N - 1` (`Remark \ref{CRITICAL}(b)`, `main.tex:210`). -/
theorem PcMap.ncard_boundarySet : f.boundarySet.ncard = f.numPieces - 1 := by
  obtain ⟨s, hs, _, hbd⟩ := f.exists_strictIntervalSubdivision_pieces
  rw [hbd, Set.ncard_image_of_injective _ hs.strictMono.injective]
  have heq : {k : Fin (f.numPieces + 1) | 0 < k.1 ∧ k.1 < f.numPieces} =
      Set.range (fun i : Fin (f.numPieces - 1) ↦
        (⟨i.1 + 1, by omega⟩ : Fin (f.numPieces + 1))) := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_range]
    constructor
    · rintro ⟨hk0, hkn⟩
      exact ⟨⟨k.1 - 1, by omega⟩, Fin.ext (by dsimp; omega)⟩
    · rintro ⟨i, rfl⟩
      exact ⟨Nat.succ_pos _, by dsimp; have := i.isLt; omega⟩
  rw [heq, Set.ncard_range_of_injective]
  · simp
  · intro i j hij
    exact Fin.ext (Nat.succ.inj (congrArg Fin.val hij))

end BoundaryStructure

section LocalInjectivityAndPreimages

private lemma isPreconnected_Icc_sub {a b : ℝ} (x y : Set.Icc a b) :
    IsPreconnected (Set.Icc x y) := by
  have hab : a ≤ b := x.2.1.trans x.2.2
  let φ : ℝ → Set.Icc a b := fun t ↦ ⟨min b (max a t),
    ⟨le_min hab (le_max_left _ _), min_le_left _ _⟩⟩
  have hφcont : Continuous φ :=
    (continuous_const.min (continuous_const.max continuous_id)).subtype_mk _
  have himg : φ '' Set.Icc (x : ℝ) y = Set.Icc x y := by
    ext z
    simp only [Set.mem_image, Set.mem_Icc]
    constructor
    · rintro ⟨t, ⟨hxt, hty⟩, rfl⟩
      have hmin : min b (max a t) = t := by
        rw [max_eq_right (x.2.1.trans hxt), min_eq_right (hty.trans y.2.2)]
      exact ⟨Subtype.coe_le_coe.mp (by dsimp [φ]; rw [hmin]; exact hxt),
        Subtype.coe_le_coe.mp (by dsimp [φ]; rw [hmin]; exact hty)⟩
    · rintro ⟨hxz, hzy⟩
      refine ⟨(z : ℝ), ⟨Subtype.coe_le_coe.mpr hxz, Subtype.coe_le_coe.mpr hzy⟩, Subtype.ext ?_⟩
      dsimp [φ]
      rw [max_eq_right z.2.1, min_eq_right z.2.2]
  rw [← himg]
  exact isPreconnected_Icc.image φ hφcont.continuousOn

private lemma injOn_Ioo_of_local_injOn {a b : ℝ} {g : Set.Icc a b → Set.Icc a b}
    {u v : Set.Icc a b} (hcont : ContinuousOn g (Set.Ioo u v))
    (hloc : ∀ x ∈ Set.Ioo u v, ∃ V ∈ 𝓝 x, Set.InjOn g (V ∩ Set.Ioo u v)) :
    Set.InjOn g (Set.Ioo u v) := by
  intro x hx y hy hxy
  by_contra hne
  wlog hlt : x < y generalizing x y
  · exact this hy hx hxy.symm (Ne.symm hne) (lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hne))
  have hsub : Set.Icc x y ⊆ Set.Ioo u v := fun z hz ↦
    ⟨hx.1.trans_le hz.1, hz.2.trans_lt hy.2⟩
  have hcontIcc : ContinuousOn g (Set.Icc x y) := hcont.mono hsub
  obtain ⟨pMax, hpMax_mem, hpMax⟩ :=
    (isClosed_Icc : IsClosed (Set.Icc x y)).isCompact.exists_isMaxOn
      ⟨x, Set.left_mem_Icc.mpr hlt.le⟩ hcontIcc
  obtain ⟨pMin, hpMin_mem, hpMin⟩ :=
    (isClosed_Icc : IsClosed (Set.Icc x y)).isCompact.exists_isMinOn
      ⟨x, Set.left_mem_Icc.mpr hlt.le⟩ hcontIcc
  by_cases hconst : g pMax = g pMin
  · let c : Set.Icc a b := ⟨((x : ℝ) + y) / 2,
      ⟨by linarith [x.2.1, y.2.1], by linarith [x.2.2, y.2.2]⟩⟩
    have hxc : x < c := Subtype.coe_lt_coe.mp (by dsimp [c]; linarith [Subtype.coe_lt_coe.mpr hlt])
    have hcy : c < y := Subtype.coe_lt_coe.mp (by dsimp [c]; linarith [Subtype.coe_lt_coe.mpr hlt])
    have hc_mem : c ∈ Set.Ioo u v := hsub ⟨hxc.le, hcy.le⟩
    obtain ⟨V, hVnhds, hVinj⟩ := hloc c hc_mem
    rcases Metric.mem_nhds_iff.mp hVnhds with ⟨ε, hε, hball⟩
    let δ : ℝ := min (ε / 2) (((y : ℝ) - c) / 2)
    have hδ : 0 < δ := lt_min (half_pos hε) (by
      have := Subtype.coe_lt_coe.mpr hcy; linarith)
    let c' : Set.Icc a b := ⟨(c : ℝ) + δ,
      ⟨by linarith [c.2.1, hδ], by linarith [y.2.2, min_le_right (ε / 2) (((y : ℝ) - c) / 2)]⟩⟩
    have hcc' : c < c' := Subtype.coe_lt_coe.mp (by dsimp [c']; linarith)
    have hc'y : c' < y := Subtype.coe_lt_coe.mp (by
      dsimp [c']; linarith [min_le_right (ε / 2) (((y : ℝ) - c) / 2), Subtype.coe_lt_coe.mpr hcy])
    have hc'ball : c' ∈ Metric.ball c ε := by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      have h1 : (c' : ℝ) - c = δ := by dsimp [c']; ring
      rw [h1, abs_of_pos hδ]
      exact (min_le_left _ _).trans_lt (half_lt_self hε)
    have hgc : g c = g c' := by
      have h1 : g pMin ≤ g c := hpMin ⟨hxc.le, hcy.le⟩
      have h2 : g c ≤ g pMax := hpMax ⟨hxc.le, hcy.le⟩
      have h3 : g pMin ≤ g c' := hpMin ⟨(hxc.trans hcc').le, hc'y.le⟩
      have h4 : g c' ≤ g pMax := hpMax ⟨(hxc.trans hcc').le, hc'y.le⟩
      exact le_antisymm (h2.trans (hconst.symm ▸ h3)) (h4.trans (hconst ▸ h1))
    have hceq : c = c' := hVinj ⟨mem_of_mem_nhds hVnhds, hc_mem⟩
      ⟨hball hc'ball, hsub ⟨(hxc.trans hcc').le, hc'y.le⟩⟩ hgc
    exact hcc'.ne hceq
  · have hltMinMax : g pMin < g pMax := lt_of_le_of_ne (hpMin hpMax_mem) (Ne.symm hconst)
    rcases lt_or_eq_of_le (hpMax (Set.left_mem_Icc.mpr hlt.le)) with hgxMax | hgxMax
    · have hpMax_Ioo : pMax ∈ Set.Ioo x y :=
        ⟨lt_of_le_of_ne hpMax_mem.1 (fun h ↦ (h ▸ hgxMax).ne rfl),
         lt_of_le_of_ne hpMax_mem.2 (fun h ↦ (h ▸ hxy ▸ hgxMax).ne rfl)⟩
      obtain ⟨V, hVnhds, hVinj⟩ := hloc pMax (hsub hpMax_mem)
      rcases Metric.mem_nhds_iff.mp hVnhds with ⟨ε, hε, hball⟩
      let δ : ℝ := min (ε / 2) (min ((pMax : ℝ) - x) ((y : ℝ) - pMax))
      have hδ : 0 < δ := lt_min (half_pos hε) (lt_min
        (by linarith [Subtype.coe_lt_coe.mpr hpMax_Ioo.1])
        (by linarith [Subtype.coe_lt_coe.mpr hpMax_Ioo.2]))
      let p₁ : Set.Icc a b := ⟨(pMax : ℝ) - δ / 2,
        ⟨by linarith [x.2.1, min_le_right (ε / 2) (min ((pMax : ℝ) - x) ((y : ℝ) - pMax)),
          min_le_left ((pMax : ℝ) - x) ((y : ℝ) - pMax)],
         by linarith [pMax.2.2, hδ]⟩⟩
      let p₂ : Set.Icc a b := ⟨(pMax : ℝ) + δ / 2,
        ⟨by linarith [pMax.2.1, hδ],
         by linarith [y.2.2, min_le_right (ε / 2) (min ((pMax : ℝ) - x) ((y : ℝ) - pMax)),
          min_le_right ((pMax : ℝ) - x) ((y : ℝ) - pMax)]⟩⟩
      have hp1_lt : p₁ < pMax := Subtype.coe_lt_coe.mp (by dsimp [p₁]; linarith)
      have hp2_gt : pMax < p₂ := Subtype.coe_lt_coe.mp (by dsimp [p₂]; linarith)
      have hxp1 : x ≤ p₁ := Subtype.coe_le_coe.mp (by
        dsimp [p₁]; linarith [min_le_right (ε / 2) (min ((pMax : ℝ) - x) ((y : ℝ) - pMax)),
          min_le_left ((pMax : ℝ) - x) ((y : ℝ) - pMax)])
      have hp2y : p₂ ≤ y := Subtype.coe_le_coe.mp (by
        dsimp [p₂]; linarith [min_le_right (ε / 2) (min ((pMax : ℝ) - x) ((y : ℝ) - pMax)),
          min_le_right ((pMax : ℝ) - x) ((y : ℝ) - pMax)])
      have hp1_ball : p₁ ∈ Metric.ball pMax ε := by
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
        have : (p₁ : ℝ) - pMax = - (δ / 2) := by dsimp [p₁]; ring
        rw [this, abs_neg, abs_of_pos (half_pos hδ)]
        exact lt_of_le_of_lt (half_le_self hδ.le)
          ((min_le_left _ _).trans_lt (half_lt_self hε))
      have hp2_ball : p₂ ∈ Metric.ball pMax ε := by
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
        have : (p₂ : ℝ) - pMax = δ / 2 := by dsimp [p₂]; ring
        rw [this, abs_of_pos (half_pos hδ)]
        exact lt_of_le_of_lt (half_le_self hδ.le)
          ((min_le_left _ _).trans_lt (half_lt_self hε))
      have hp1_ne : g p₁ ≠ g pMax := fun h ↦ hp1_lt.ne (hVinj ⟨hball hp1_ball,
        hsub ⟨hxp1, hp1_lt.le.trans hpMax_mem.2⟩⟩ ⟨mem_of_mem_nhds hVnhds, hsub hpMax_mem⟩ h)
      have hp2_ne : g p₂ ≠ g pMax := fun h ↦ hp2_gt.ne' (hVinj ⟨hball hp2_ball,
        hsub ⟨hpMax_mem.1.trans hp2_gt.le, hp2y⟩⟩ ⟨mem_of_mem_nhds hVnhds, hsub hpMax_mem⟩ h)
      have hp1_lt_g : g p₁ < g pMax :=
        lt_of_le_of_ne (hpMax ⟨hxp1, hp1_lt.le.trans hpMax_mem.2⟩) hp1_ne
      have hp2_lt_g : g p₂ < g pMax :=
        lt_of_le_of_ne (hpMax ⟨hpMax_mem.1.trans hp2_gt.le, hp2y⟩) hp2_ne
      let w : Set.Icc a b := max (g p₁) (g p₂)
      have hw_lt : w < g pMax := max_lt hp1_lt_g hp2_lt_g
      let midVal : ℝ := ((w : ℝ) + g pMax) / 2
      have hmidIcc : midVal ∈ Set.Icc a b := by
        dsimp [midVal]
        exact ⟨by linarith [w.2.1, (g pMax).2.1], by linarith [w.2.2, (g pMax).2.2]⟩
      let mid : Set.Icc a b := ⟨midVal, hmidIcc⟩
      have hw_mid : w < mid := Subtype.coe_lt_coe.mp (by
        dsimp [mid, midVal]; linarith [Subtype.coe_lt_coe.mpr hw_lt])
      have hmid_max : mid < g pMax := Subtype.coe_lt_coe.mp (by
        dsimp [mid, midVal]; linarith [Subtype.coe_lt_coe.mpr hw_lt])
      have h1 : mid ∈ Set.Icc (g p₁) (g pMax) := ⟨(le_max_left _ _).trans hw_mid.le, hmid_max.le⟩
      have h2 : mid ∈ Set.Icc (g p₂) (g pMax) := ⟨(le_max_right _ _).trans hw_mid.le, hmid_max.le⟩
      have hc1 : ContinuousOn g (Set.Icc p₁ pMax) :=
        hcontIcc.mono (Set.Icc_subset_Icc hxp1 hpMax_mem.2)
      have hc2 : ContinuousOn g (Set.Icc pMax p₂) :=
        hcontIcc.mono (Set.Icc_subset_Icc hpMax_mem.1 hp2y)
      obtain ⟨q₁, hq1_mem, hq1_eq⟩ := (isPreconnected_Icc_sub p₁ pMax).intermediate_value
        (Set.left_mem_Icc.mpr hp1_lt.le) (Set.right_mem_Icc.mpr hp1_lt.le) hc1 h1
      obtain ⟨q₂, hq2_mem, hq2_eq⟩ := (isPreconnected_Icc_sub pMax p₂).intermediate_value
        (Set.right_mem_Icc.mpr hp2_gt.le) (Set.left_mem_Icc.mpr hp2_gt.le) hc2 h2
      have hq1_lt : q₁ < pMax := lt_of_le_of_ne hq1_mem.2 (fun h ↦ by
        rw [h] at hq1_eq; rw [hq1_eq] at hmid_max; exact lt_irrefl _ hmid_max)
      have hq2_gt : pMax < q₂ := lt_of_le_of_ne hq2_mem.1 (fun h ↦ by
        rw [← h] at hq2_eq; rw [hq2_eq] at hmid_max; exact lt_irrefl _ hmid_max)
      have hq1_ball : q₁ ∈ Metric.ball pMax ε := by
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
        have hdist : |(q₁ : ℝ) - pMax| ≤ |(p₁ : ℝ) - pMax| := by
          rw [abs_of_nonpos (by linarith [Subtype.coe_le_coe.mpr hq1_mem.2]),
            abs_of_nonpos (by linarith [Subtype.coe_le_coe.mpr hp1_lt.le])]
          linarith [Subtype.coe_le_coe.mpr hq1_mem.1]
        exact hdist.trans_lt (by simpa [Subtype.dist_eq, Real.dist_eq] using hp1_ball)
      have hq2_ball : q₂ ∈ Metric.ball pMax ε := by
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
        have hdist : |(q₂ : ℝ) - pMax| ≤ |(p₂ : ℝ) - pMax| := by
          rw [abs_of_nonneg (by linarith [Subtype.coe_le_coe.mpr hq2_mem.1]),
            abs_of_nonneg (by linarith [Subtype.coe_le_coe.mpr hp2_gt.le])]
          linarith [Subtype.coe_le_coe.mpr hq2_mem.2]
        exact hdist.trans_lt (by simpa [Subtype.dist_eq, Real.dist_eq] using hp2_ball)
      have hqeq : q₁ = q₂ := hVinj
        ⟨hball hq1_ball, hsub ⟨hxp1.trans hq1_mem.1, hq1_mem.2.trans hpMax_mem.2⟩⟩
        ⟨hball hq2_ball, hsub ⟨hpMax_mem.1.trans hq2_mem.1, hq2_mem.2.trans hp2y⟩⟩
        (hq1_eq.trans hq2_eq.symm)
      exact (hq1_lt.trans hq2_gt).ne hqeq
    · have hgxMax' : g x = g pMax := Subtype.ext hgxMax
      have hmin_lt_gx : g pMin < g x := hgxMax'.symm ▸ hltMinMax
      have hpMin_Ioo : pMin ∈ Set.Ioo x y :=
        ⟨lt_of_le_of_ne hpMin_mem.1 (fun h ↦ (h ▸ hmin_lt_gx).ne rfl),
         lt_of_le_of_ne hpMin_mem.2 (fun h ↦ (h ▸ hxy ▸ hmin_lt_gx).ne rfl)⟩
      obtain ⟨V, hVnhds, hVinj⟩ := hloc pMin (hsub hpMin_mem)
      rcases Metric.mem_nhds_iff.mp hVnhds with ⟨ε, hε, hball⟩
      let δ : ℝ := min (ε / 2) (min ((pMin : ℝ) - x) ((y : ℝ) - pMin))
      have hδ : 0 < δ := lt_min (half_pos hε) (lt_min
        (by linarith [Subtype.coe_lt_coe.mpr hpMin_Ioo.1])
        (by linarith [Subtype.coe_lt_coe.mpr hpMin_Ioo.2]))
      let p₁ : Set.Icc a b := ⟨(pMin : ℝ) - δ / 2,
        ⟨by linarith [x.2.1, min_le_right (ε / 2) (min ((pMin : ℝ) - x) ((y : ℝ) - pMin)),
          min_le_left ((pMin : ℝ) - x) ((y : ℝ) - pMin)],
         by linarith [pMin.2.2, hδ]⟩⟩
      let p₂ : Set.Icc a b := ⟨(pMin : ℝ) + δ / 2,
        ⟨by linarith [pMin.2.1, hδ],
         by linarith [y.2.2, min_le_right (ε / 2) (min ((pMin : ℝ) - x) ((y : ℝ) - pMin)),
          min_le_right ((pMin : ℝ) - x) ((y : ℝ) - pMin)]⟩⟩
      have hp1_lt : p₁ < pMin := Subtype.coe_lt_coe.mp (by dsimp [p₁]; linarith)
      have hp2_gt : pMin < p₂ := Subtype.coe_lt_coe.mp (by dsimp [p₂]; linarith)
      have hxp1 : x ≤ p₁ := Subtype.coe_le_coe.mp (by
        dsimp [p₁]; linarith [min_le_right (ε / 2) (min ((pMin : ℝ) - x) ((y : ℝ) - pMin)),
          min_le_left ((pMin : ℝ) - x) ((y : ℝ) - pMin)])
      have hp2y : p₂ ≤ y := Subtype.coe_le_coe.mp (by
        dsimp [p₂]; linarith [min_le_right (ε / 2) (min ((pMin : ℝ) - x) ((y : ℝ) - pMin)),
          min_le_right ((pMin : ℝ) - x) ((y : ℝ) - pMin)])
      have hp1_ball : p₁ ∈ Metric.ball pMin ε := by
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
        have : (p₁ : ℝ) - pMin = - (δ / 2) := by dsimp [p₁]; ring
        rw [this, abs_neg, abs_of_pos (half_pos hδ)]
        exact lt_of_le_of_lt (half_le_self hδ.le)
          ((min_le_left _ _).trans_lt (half_lt_self hε))
      have hp2_ball : p₂ ∈ Metric.ball pMin ε := by
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
        have : (p₂ : ℝ) - pMin = δ / 2 := by dsimp [p₂]; ring
        rw [this, abs_of_pos (half_pos hδ)]
        exact lt_of_le_of_lt (half_le_self hδ.le)
          ((min_le_left _ _).trans_lt (half_lt_self hε))
      have hp1_ne : g p₁ ≠ g pMin := fun h ↦ hp1_lt.ne (hVinj ⟨hball hp1_ball,
        hsub ⟨hxp1, hp1_lt.le.trans hpMin_mem.2⟩⟩ ⟨mem_of_mem_nhds hVnhds, hsub hpMin_mem⟩ h)
      have hp2_ne : g p₂ ≠ g pMin := fun h ↦ hp2_gt.ne' (hVinj ⟨hball hp2_ball,
        hsub ⟨hpMin_mem.1.trans hp2_gt.le, hp2y⟩⟩ ⟨mem_of_mem_nhds hVnhds, hsub hpMin_mem⟩ h)
      have hp1_gt_g : g pMin < g p₁ :=
        lt_of_le_of_ne (hpMin ⟨hxp1, hp1_lt.le.trans hpMin_mem.2⟩) hp1_ne.symm
      have hp2_gt_g : g pMin < g p₂ :=
        lt_of_le_of_ne (hpMin ⟨hpMin_mem.1.trans hp2_gt.le, hp2y⟩) hp2_ne.symm
      let w : Set.Icc a b := min (g p₁) (g p₂)
      have hw_gt : g pMin < w := lt_min hp1_gt_g hp2_gt_g
      let midVal : ℝ := ((g pMin : ℝ) + w) / 2
      have hmidIcc : midVal ∈ Set.Icc a b := by
        dsimp [midVal]
        exact ⟨by linarith [(g pMin).2.1, w.2.1], by linarith [(g pMin).2.2, w.2.2]⟩
      let mid : Set.Icc a b := ⟨midVal, hmidIcc⟩
      have hmin_mid : g pMin < mid := Subtype.coe_lt_coe.mp (by
        dsimp [mid, midVal]; linarith [Subtype.coe_lt_coe.mpr hw_gt])
      have hmid_w : mid < w := Subtype.coe_lt_coe.mp (by
        dsimp [mid, midVal]; linarith [Subtype.coe_lt_coe.mpr hw_gt])
      have h1 : mid ∈ Set.Icc (g pMin) (g p₁) := ⟨hmin_mid.le, hmid_w.le.trans (min_le_left _ _)⟩
      have h2 : mid ∈ Set.Icc (g pMin) (g p₂) := ⟨hmin_mid.le, hmid_w.le.trans (min_le_right _ _)⟩
      have hc1 : ContinuousOn g (Set.Icc p₁ pMin) :=
        hcontIcc.mono (Set.Icc_subset_Icc hxp1 hpMin_mem.2)
      have hc2 : ContinuousOn g (Set.Icc pMin p₂) :=
        hcontIcc.mono (Set.Icc_subset_Icc hpMin_mem.1 hp2y)
      obtain ⟨q₁, hq1_mem, hq1_eq⟩ := (isPreconnected_Icc_sub p₁ pMin).intermediate_value
        (Set.right_mem_Icc.mpr hp1_lt.le) (Set.left_mem_Icc.mpr hp1_lt.le) hc1 h1
      obtain ⟨q₂, hq2_mem, hq2_eq⟩ := (isPreconnected_Icc_sub pMin p₂).intermediate_value
        (Set.left_mem_Icc.mpr hp2_gt.le) (Set.right_mem_Icc.mpr hp2_gt.le) hc2 h2
      have hq1_lt : q₁ < pMin := lt_of_le_of_ne hq1_mem.2 (fun h ↦ by
        rw [h] at hq1_eq; rw [hq1_eq] at hmin_mid; exact lt_irrefl _ hmin_mid)
      have hq2_gt : pMin < q₂ := lt_of_le_of_ne hq2_mem.1 (fun h ↦ by
        rw [← h] at hq2_eq; rw [hq2_eq] at hmin_mid; exact lt_irrefl _ hmin_mid)
      have hq1_ball : q₁ ∈ Metric.ball pMin ε := by
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
        have hdist : |(q₁ : ℝ) - pMin| ≤ |(p₁ : ℝ) - pMin| := by
          rw [abs_of_nonpos (by linarith [Subtype.coe_le_coe.mpr hq1_mem.2]),
            abs_of_nonpos (by linarith [Subtype.coe_le_coe.mpr hp1_lt.le])]
          linarith [Subtype.coe_le_coe.mpr hq1_mem.1]
        exact hdist.trans_lt (by simpa [Subtype.dist_eq, Real.dist_eq] using hp1_ball)
      have hq2_ball : q₂ ∈ Metric.ball pMin ε := by
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
        have hdist : |(q₂ : ℝ) - pMin| ≤ |(p₂ : ℝ) - pMin| := by
          rw [abs_of_nonneg (by linarith [Subtype.coe_le_coe.mpr hq2_mem.1]),
            abs_of_nonneg (by linarith [Subtype.coe_le_coe.mpr hp2_gt.le])]
          linarith [Subtype.coe_le_coe.mpr hq2_mem.2]
        exact hdist.trans_lt (by simpa [Subtype.dist_eq, Real.dist_eq] using hp2_ball)
      have hqeq : q₁ = q₂ := hVinj
        ⟨hball hq1_ball, hsub ⟨hxp1.trans hq1_mem.1, hq1_mem.2.trans hpMin_mem.2⟩⟩
        ⟨hball hq2_ball, hsub ⟨hpMin_mem.1.trans hq2_mem.1, hq2_mem.2.trans hp2y⟩⟩
        (hq1_eq.trans hq2_eq.symm)
      exact (hq1_lt.trans hq2_gt).ne hqeq

/-- A continuous map on an open interval `(u, v) ⊆ U ⊆ [a, b]` with no critical points inside
`U` on `(u, v)` is either strictly monotone or strictly antitone on `(u, v)`. -/
theorem strictMonoOn_or_strictAntiOn_Ioo_of_no_crit {a b : ℝ} {g : Set.Icc a b → Set.Icc a b}
    {U : Set (Set.Icc a b)} {u v : Set.Icc a b} (huv : u < v) (hsub : Set.Ioo u v ⊆ U)
    (hcont : ContinuousOn g (Set.Ioo u v))
    (hcrit : ∀ x ∈ Set.Ioo u v, ¬ IsCriticalPoint g U x) :
    StrictMonoOn g (Set.Ioo u v) ∨ StrictAntiOn g (Set.Ioo u v) := by
  have hab : a ≤ b := u.2.1.trans u.2.2
  have hloc : ∀ x ∈ Set.Ioo u v, ∃ V ∈ 𝓝 x, Set.InjOn g (V ∩ Set.Ioo u v) := fun x hx ↦ by
    have hnot := hcrit x hx
    rw [isCriticalPoint_iff, not_and, not_not] at hnot
    obtain ⟨_, V, hVnhds, hVinj⟩ := hnot (hsub hx)
    exact ⟨V, hVnhds, hVinj.mono (Set.inter_subset_inter_right V hsub)⟩
  have hinj : Set.InjOn g (Set.Ioo u v) := injOn_Ioo_of_local_injOn hcont hloc
  have hcontR : ContinuousOn
      (fun t : ℝ ↦ if ht : t ∈ Set.Icc a b then (g ⟨t, ht⟩ : ℝ) else 0)
      (Set.Ioo (u : ℝ) v) := by
    let φ : ℝ → Set.Icc a b := fun t ↦ ⟨min b (max a t),
      ⟨le_min hab (le_max_left _ _), min_le_left _ _⟩⟩
    have hφcont : Continuous φ :=
      (continuous_const.min (continuous_const.max continuous_id)).subtype_mk
        fun _ ↦ ⟨le_min hab (le_max_left _ _), min_le_left _ _⟩
    have hcomp : ContinuousOn (fun t : ℝ ↦ (g (φ t) : ℝ)) (Set.Ioo (u : ℝ) v) := by
      refine continuous_subtype_val.comp_continuousOn
        (hcont.comp hφcont.continuousOn fun t ht ↦ ?_)
      have ht_eq : φ t = ⟨t, ⟨u.2.1.trans ht.1.le, ht.2.le.trans v.2.2⟩⟩ := Subtype.ext (by
        dsimp [φ]
        rw [max_eq_right (u.2.1.trans ht.1.le), min_eq_right (ht.2.le.trans v.2.2)])
      rw [ht_eq]
      exact ⟨Subtype.coe_lt_coe.mp ht.1, Subtype.coe_lt_coe.mp ht.2⟩
    refine hcomp.congr fun t ht ↦ ?_
    have htIcc : t ∈ Set.Icc a b := ⟨u.2.1.trans ht.1.le, ht.2.le.trans v.2.2⟩
    simp only [htIcc, ↓reduceDIte]
    congr 2
    exact Subtype.ext (by dsimp [φ]; rw [max_eq_right htIcc.1, min_eq_right htIcc.2])
  have hinjR : Set.InjOn
      (fun t : ℝ ↦ if ht : t ∈ Set.Icc a b then (g ⟨t, ht⟩ : ℝ) else 0)
      (Set.Ioo (u : ℝ) v) := fun s hs t ht hst ↦ by
    have hsIcc : s ∈ Set.Icc a b := ⟨u.2.1.trans hs.1.le, hs.2.le.trans v.2.2⟩
    have htIcc : t ∈ Set.Icc a b := ⟨u.2.1.trans ht.1.le, ht.2.le.trans v.2.2⟩
    simp only [hsIcc, htIcc, ↓reduceDIte] at hst
    have hgt : g ⟨s, hsIcc⟩ = g ⟨t, htIcc⟩ := Subtype.ext hst
    have heq := hinj ⟨Subtype.coe_lt_coe.mp hs.1, Subtype.coe_lt_coe.mp hs.2⟩
      ⟨Subtype.coe_lt_coe.mp ht.1, Subtype.coe_lt_coe.mp ht.2⟩ hgt
    exact congrArg Subtype.val heq
  rcases ContinuousOn.strictMonoOn_of_injOn_Ioo (Subtype.coe_lt_coe.mpr huv) hcontR hinjR with
      hmono | hanti
  · left
    intro x hx y hy hxy
    have h := hmono ⟨Subtype.coe_lt_coe.mpr hx.1, Subtype.coe_lt_coe.mpr hx.2⟩
      ⟨Subtype.coe_lt_coe.mpr hy.1, Subtype.coe_lt_coe.mpr hy.2⟩ (Subtype.coe_lt_coe.mpr hxy)
    simp only [x.2, y.2, ↓reduceDIte] at h
    exact Subtype.coe_lt_coe.mp h
  · right
    intro x hx y hy hxy
    have h := hanti ⟨Subtype.coe_lt_coe.mpr hx.1, Subtype.coe_lt_coe.mpr hx.2⟩
      ⟨Subtype.coe_lt_coe.mpr hy.1, Subtype.coe_lt_coe.mpr hy.2⟩ (Subtype.coe_lt_coe.mpr hxy)
    simp only [x.2, y.2, ↓reduceDIte] at h
    exact Subtype.coe_lt_coe.mp h

/-- Every fiber `f ⁻¹' {y}` of a `PcMap` is finite (`Remark \ref{CRITICAL}(a)`,
`main.tex:209`). -/
theorem PcMap.finite_preimage {a b : ℝ} {hab : a < b} (f : PcMap hab) (y : Set.Icc a b) :
    (f ⁻¹' {y}).Finite := by
  classical
  obtain ⟨s, _, hpieces, _⟩ := f.exists_strictIntervalSubdivision_pieces
  have hsub : f ⁻¹' {y} ⊆ f.boundarySet ∪ ⋃ i : Fin f.numPieces, (f.pieces i ∩ f ⁻¹' {y}) := by
    intro x hx
    by_cases hbd : x ∈ f.boundarySet
    · exact Or.inl hbd
    · obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp (f.mem_iUnion_pieces_iff.mpr hbd)
      exact Or.inr (Set.mem_iUnion.mpr ⟨i, hxi, hx⟩)
  refine (f.finite_boundarySet.union (Set.finite_iUnion fun i ↦ ?_)).subset hsub
  let P : Finset (Set.Icc a b) := (f.finite_crit i).toFinset
  obtain ⟨M, t, hM, ht, _, hdisj⟩ :=
    Order.exists_strictIntervalSubdivision_disjoint_finset (hpieces i).2.2.1 P
  have hpiece_sub : f.pieces i ∩ f ⁻¹' {y} ⊆
      Set.range t ∪ ⋃ j : Fin M, (Set.Ioo (t j.castSucc) (t j.succ) ∩ f ⁻¹' {y}) := by
    intro x ⟨hxi, hxy⟩
    have hxIcc : x ∈ Set.Icc (s i.castSucc) (s i.succ) := (hpieces i).2.1 hxi
    rw [← ht.isIntervalSubdivision.iUnion_Icc_castSucc_succ hM, Set.mem_iUnion] at hxIcc
    obtain ⟨j, hxj⟩ := hxIcc
    rcases eq_or_lt_of_le hxj.1 with rfl | hlt1
    · exact Or.inl ⟨j.castSucc, rfl⟩
    · rcases eq_or_lt_of_le hxj.2 with rfl | hlt2
      · exact Or.inl ⟨j.succ, rfl⟩
      · exact Or.inr (Set.mem_iUnion.mpr ⟨j, ⟨hlt1, hlt2⟩, hxy⟩)
  refine ((Set.finite_range t).union (Set.finite_iUnion fun j ↦ ?_)).subset hpiece_sub
  have hj_Ioo : Set.Ioo (t j.castSucc) (t j.succ) ⊆ Set.Ioo (s i.castSucc) (s i.succ) :=
    fun z hz ↦ ⟨(ht.isIntervalSubdivision.mem_Icc j.castSucc).1.trans_lt hz.1,
      hz.2.trans_le (ht.isIntervalSubdivision.mem_Icc j.succ).2⟩
  have hj_sub : Set.Ioo (t j.castSucc) (t j.succ) ⊆ f.pieces i :=
    hj_Ioo.trans (hpieces i).1
  have hj_nocrit : ∀ x ∈ Set.Ioo (t j.castSucc) (t j.succ),
      ¬ IsCriticalPoint f (f.pieces i) x := fun x hx hc ↦
    Set.disjoint_left.mp (hdisj j) (Finset.mem_coe.mpr ((f.finite_crit i).mem_toFinset.mpr hc)) hx
  have hj_mono := strictMonoOn_or_strictAntiOn_Ioo_of_no_crit
    (ht.apply_castSucc_lt_succ j) hj_sub ((f.continuousOn_piece i).mono hj_sub) hj_nocrit
  have hj_inj : Set.InjOn f (Set.Ioo (t j.castSucc) (t j.succ)) :=
    hj_mono.elim StrictMonoOn.injOn StrictAntiOn.injOn
  have hj_subsing : (Set.Ioo (t j.castSucc) (t j.succ) ∩ f ⁻¹' {y}).Subsingleton :=
    fun u hu v hv ↦ hj_inj hu.1 hv.1 (hu.2.trans hv.2.symm)
  exact hj_subsing.finite

/-- The preimage under `f` of any finite set is finite. -/
theorem PcMap.finite_preimage_set {a b : ℝ} {hab : a < b} (f : PcMap hab)
    {S : Set (Set.Icc a b)} (hS : S.Finite) : (f ⁻¹' S).Finite := by
  have heq : f ⁻¹' S = ⋃ y ∈ S, f ⁻¹' {y} := by
    ext x
    simp
  rw [heq]
  exact hS.biUnion fun y _ ↦ f.finite_preimage y

/-- The preimage under `f^[k]` of any finite set is finite. -/
theorem PcMap.finite_preimage_iterate_set {a b : ℝ} {hab : a < b} (f : PcMap hab)
    {S : Set (Set.Icc a b)} (hS : S.Finite) (k : ℕ) : ((f^[k]) ⁻¹' S).Finite := by
  induction k with
  | zero => simpa using hS
  | succ k ih =>
    rw [Function.iterate_succ, Set.preimage_comp]
    exact f.finite_preimage_set ih

/-- Every fiber `(f^[k]) ⁻¹' {y}` of an iterate of a `PcMap` is finite. -/
theorem PcMap.finite_preimage_iterate {a b : ℝ} {hab : a < b} (f : PcMap hab)
    (k : ℕ) (y : Set.Icc a b) : ((f^[k]) ⁻¹' {y}).Finite :=
  f.finite_preimage_iterate_set (Set.finite_singleton y) k

/-- Every iterated boundary set `Δ_f^m` is finite (`main.tex:90`, `Remark \ref{CRITICAL}(a)`). -/
theorem PcMap.finite_iterBoundarySet {a b : ℝ} {hab : a < b} (f : PcMap hab) (m : ℕ) :
    (f.iterBoundarySet m).Finite := by
  rw [f.iterBoundarySet_def]
  exact (Finset.finite_toSet (Finset.range m)).biUnion fun j _ ↦
    f.finite_preimage_iterate_set f.finite_boundarySet j

/-- Every iterated boundary set `Δ_f^m` is closed in `Set.Icc a b` (`main.tex:90`). -/
theorem PcMap.isClosed_iterBoundarySet {a b : ℝ} {hab : a < b} (f : PcMap hab) (m : ℕ) :
    IsClosed (f.iterBoundarySet m) :=
  (f.finite_iterBoundarySet m).isClosed

/-- The complement `(f.regularPoints)ᶜ` is countable. -/
theorem PcMap.countable_compl_regularPoints {a b : ℝ} {hab : a < b} (f : PcMap hab) :
    (f.regularPointsᶜ).Countable := by
  have heq : f.regularPointsᶜ = ⋃ n : ℕ, (f^[n]) ⁻¹' f.boundarySet := by
    ext x
    simp only [Set.mem_compl_iff, PcMap.mem_regularPoints_iff, not_forall, not_not,
      Set.mem_iUnion, Set.mem_preimage]
  rw [heq]
  exact Set.countable_iUnion fun n ↦
    (f.finite_preimage_iterate_set f.finite_boundarySet n).countable

/-- `f.regularPoints` (`widetilde X_f`) is dense in `Set.Icc a b` (`main.tex:111`). -/
theorem PcMap.dense_regularPoints {a b : ℝ} {hab : a < b} (f : PcMap hab) :
    Dense f.regularPoints := by
  rw [dense_iff_inter_open]
  intro U hUo ⟨x, hxU⟩
  rcases Metric.isOpen_iff.mp hUo x hxU with ⟨ε, hε, hball⟩
  by_contra hne
  have hsub : ∀ z ∈ U, z ∈ f.regularPointsᶜ := by
    intro z hz hreg
    exact hne ⟨z, hz, hreg⟩
  obtain ⟨u, v, huv, hIoo⟩ : ∃ u v : ℝ, u < v ∧
      ∀ t ∈ Set.Ioo u v, ∃ ht : t ∈ Set.Icc a b, (⟨t, ht⟩ : Set.Icc a b) ∈ U := by
    by_cases hax : a < (x : ℝ)
    · refine ⟨max a ((x : ℝ) - ε / 2), (x : ℝ), max_lt hax (by linarith), fun t ht ↦ ?_⟩
      have htIcc : t ∈ Set.Icc a b :=
        ⟨(le_max_left _ _).trans ht.1.le, ht.2.le.trans x.2.2⟩
      refine ⟨htIcc, hball ?_⟩
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      have h1 : (x : ℝ) - ε / 2 < t := (le_max_right _ _).trans_lt ht.1
      exact abs_lt.mpr ⟨by linarith, by linarith [ht.2]⟩
    · have hxa : (x : ℝ) = a := le_antisymm (le_of_not_gt hax) x.2.1
      refine ⟨a, min b (a + ε / 2), lt_min hab (by linarith), fun t ht ↦ ?_⟩
      have htIcc : t ∈ Set.Icc a b :=
        ⟨ht.1.le, ht.2.le.trans (min_le_left _ _)⟩
      refine ⟨htIcc, hball ?_⟩
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, hxa]
      have h2 : t < a + ε / 2 := ht.2.trans_le (min_le_right _ _)
      exact abs_lt.mpr ⟨by linarith [ht.1], by linarith⟩
  have hcountIoo : (Set.Ioo u v).Countable := by
    let φ : Set.Ioo u v → ↥(f.regularPointsᶜ) := fun t ↦
      ⟨⟨t.1, (hIoo t.1 t.2).1⟩, hsub _ (hIoo t.1 t.2).2⟩
    have hφinj : Function.Injective φ := fun s t hst ↦
      Subtype.ext (congrArg (fun p : ↥(f.regularPointsᶜ) ↦ (p.1 : ℝ)) hst)
    have : Countable ↥(f.regularPointsᶜ) :=
      Set.countable_coe_iff.mp f.countable_compl_regularPoints
    exact Set.countable_coe_iff.mpr hφinj.countable
  have hle : Cardinal.mk (Set.Ioo u v) ≤ Cardinal.aleph0 :=
    Cardinal.le_aleph0_iff_set_countable.mpr hcountIoo
  rw [Cardinal.mk_Ioo_real huv] at hle
  exact (Cardinal.aleph0_lt_continuum.trans_le hle).false

/-- `f.regularPoints` (`widetilde X_f`) is non-empty (`main.tex:111`,
`Remark \ref{CRITICAL}(a)`). -/
theorem PcMap.nonempty_regularPoints {a b : ℝ} {hab : a < b} (f : PcMap hab) :
    f.regularPoints.Nonempty :=
  f.dense_regularPoints.inter_open_nonempty Set.univ isOpen_univ
    ⟨PcMap.leftEnd (hab := hab), Set.mem_univ _⟩ |>.imp fun _ h ↦ h.2

/-- Every non-empty open interval `(u, v)` in `Set.Icc a b` contains a regular point. -/
theorem PcMap.exists_mem_regularPoints_Ioo {a b : ℝ} {hab : a < b} (f : PcMap hab)
    {u v : Set.Icc a b} (huv : u < v) :
    ∃ x ∈ Set.Ioo u v, x ∈ f.regularPoints := by
  let m : Set.Icc a b := ⟨((u : ℝ) + v) / 2,
    ⟨by linarith [u.2.1, v.2.1], by linarith [u.2.2, v.2.2]⟩⟩
  have hm : m ∈ Set.Ioo u v :=
    ⟨Subtype.coe_lt_coe.mp (by dsimp [m]; linarith [Subtype.coe_lt_coe.mpr huv]),
     Subtype.coe_lt_coe.mp (by dsimp [m]; linarith [Subtype.coe_lt_coe.mpr huv])⟩
  obtain ⟨x, hxIoo, hxreg⟩ :=
    f.dense_regularPoints.inter_open_nonempty (Set.Ioo u v) isOpen_Ioo ⟨m, hm⟩
  exact ⟨x, hxIoo, hxreg⟩

end LocalInjectivityAndPreimages

section SemiConjugacyRemarks

/-- If `f` is topologically semi-conjugate to `g` via `φ`, then `φ '' Δ_f = Δ_g`
(`Remark \ref{REMARK.CONJUGATE}`, `main.tex:131`). -/
theorem IsTopSemiConj.image_boundarySet {a b c d : ℝ} {hab : a < b} {hcd : c < d}
    {f : PcMap hab} {g : PcMap hcd} {φ : Set.Icc a b → Set.Icc c d}
    (hφ : IsTopSemiConj f g φ) :
    φ '' f.boundarySet = g.boundarySet := by
  rw [isTopSemiConj_iff] at hφ
  rw [← hφ.2.2.1]
  exact Set.image_preimage_eq g.boundarySet hφ.2.1

/-- If `f` is topologically semi-conjugate to `g`, then `#Δ_g ≤ #Δ_f`
(`Remark \ref{REMARK.CONJUGATE}`, `main.tex:131`). -/
theorem IsTopSemiConj.ncard_boundarySet_le {a b c d : ℝ} {hab : a < b} {hcd : c < d}
    {f : PcMap hab} {g : PcMap hcd} {φ : Set.Icc a b → Set.Icc c d}
    (hφ : IsTopSemiConj f g φ) :
    g.boundarySet.ncard ≤ f.boundarySet.ncard := by
  rw [← hφ.image_boundarySet]
  exact Set.ncard_image_le f.finite_boundarySet

/-- On regular orbits, `φ (f^[n] x) = g^[n] (φ x)` for every `n : ℕ`. -/
theorem IsTopSemiConj.iterate_apply_of_regularPoints {a b c d : ℝ} {hab : a < b} {hcd : c < d}
    {f : PcMap hab} {g : PcMap hcd} {φ : Set.Icc a b → Set.Icc c d}
    (hφ : IsTopSemiConj f g φ) {x : Set.Icc a b} (hx : x ∈ f.regularPoints) (n : ℕ) :
    φ (f^[n] x) = g^[n] (φ x) := by
  rw [isTopSemiConj_iff] at hφ
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      hφ.2.2.2 (f^[n] x) (f.mem_regularPoints_iff.mp hx n), ih]

/-- If `f` is topologically semi-conjugate to `g` via `φ`, then
`φ⁻¹(widetilde Y_g) = widetilde X_f`. -/
theorem IsTopSemiConj.preimage_regularPoints {a b c d : ℝ} {hab : a < b} {hcd : c < d}
    {f : PcMap hab} {g : PcMap hcd} {φ : Set.Icc a b → Set.Icc c d}
    (hφ : IsTopSemiConj f g φ) :
    φ ⁻¹' g.regularPoints = f.regularPoints := by
  have hφ' := hφ
  rw [isTopSemiConj_iff] at hφ
  ext x
  simp only [Set.mem_preimage, PcMap.mem_regularPoints_iff]
  constructor
  · intro hg
    by_contra hnot
    push Not at hnot
    classical
    let m : ℕ := Nat.find hnot
    have hm : f^[m] x ∈ f.boundarySet := Nat.find_spec hnot
    have hlt : ∀ k < m, f^[k] x ∉ f.boundarySet := fun k hk ↦ Nat.find_min hnot hk
    have heq : ∀ k ≤ m, φ (f^[k] x) = g^[k] (φ x) := by
      intro k hk
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
          hφ.2.2.2 (f^[k] x) (hlt k hk), ih (Nat.le_of_lt hk)]
    have hbd : g^[m] (φ x) ∈ g.boundarySet := by
      rw [← heq m le_rfl]
      change f^[m] x ∈ φ ⁻¹' g.boundarySet
      rwa [hφ.2.2.1]
    exact hg m hbd
  · intro hf n hbd
    rw [← hφ'.iterate_apply_of_regularPoints (f.mem_regularPoints_iff.mpr hf) n] at hbd
    have hmem : f^[n] x ∈ φ ⁻¹' g.boundarySet := hbd
    rw [hφ.2.2.1] at hmem
    exact hf n hmem

/-- If `f` is topologically semi-conjugate to `g` via `φ`, then `φ '' widetilde X_f = widetilde Y_g`
(`Remark \ref{REMARK.CONJUGATE}`, `main.tex:131`). -/
theorem IsTopSemiConj.image_regularPoints {a b c d : ℝ} {hab : a < b} {hcd : c < d}
    {f : PcMap hab} {g : PcMap hcd} {φ : Set.Icc a b → Set.Icc c d}
    (hφ : IsTopSemiConj f g φ) :
    φ '' f.regularPoints = g.regularPoints := by
  rw [← hφ.preimage_regularPoints]
  rw [isTopSemiConj_iff] at hφ
  exact Set.image_preimage_eq g.regularPoints hφ.2.1

end SemiConjugacyRemarks

end Papers.arxiv_2404_10867
