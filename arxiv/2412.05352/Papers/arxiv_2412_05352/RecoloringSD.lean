module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuping Gao, Songling Shan, Guanghui Wang,
   "Vertex‐Distinguishing and Sum‐Distinguishing Edge Coloring of Regular Graphs",
   arXiv:2412.05352v1, https://arxiv.org/abs/2412.05352, DOI: https://doi.org/10.1002/jgt.70049.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.EdgeColoring.Distinguishing
public import PaperLib.Combinatorics.EdgeColoring.MultigraphEquitable
public import Papers.arxiv_2412_05352.BipartiteParity
public import Papers.arxiv_2412_05352.SpanningSubgraphSD

/-!
# Sum-Distinguishing Precoloring of `Q` and Final Recoloring (`arXiv:2412.05352v1`)

Formalization under standard Lean axioms of the Theorem 1.2(ii) (`\label{thm}`(ii)) initial setup
(`C₀`, palette `P = [1, d + 2] \ C₀`, precoloring `φ₀` of the spanning star/subdivided-star forest
`Q ≤ G`) and the Step 6(ii) final recoloring (`φ₀' → ψ`, proving `G.IsSDEdgeKColoring (d + 2) ψ`)
of Gao, Shan, and Wang (`arXiv:2412.05352v1`, Section 3, lines 478–486, 626–748, and 1052–1197).

## Main declarations

- `Papers.«arxiv-2412.05352».sdTopColor`, `Papers.«arxiv-2412.05352».sdReservedColors`,
  `Papers.«arxiv-2412.05352».sdPalette`: reserved two-color set `C₀` and `d`-color palette
  `P = Finset.Icc 1 (d + 2) \ C₀`.
- `Papers.«arxiv-2412.05352».sdPrecolor`, `Papers.«arxiv-2412.05352».sdRecolor`,
  `Papers.«arxiv-2412.05352».sdDeltaWeight`: precoloring `φ₀`, replacement coloring `φ₀'`, and
  exact vertex-weight shift `ω_ψ(w) - s` across all `(Odd q / Even q, r ∈ {0, 1, 2})` regimes.
- `Papers.«arxiv-2412.05352».injective_sdDeltaWeight`: pairwise distinctness of net vertex-weight
  shifts (`arxiv.tex:1100–1197`).
- `Papers.«arxiv-2412.05352».sdGraphEdgeEmb`, `Papers.«arxiv-2412.05352».exists_sd_recoloring`:
  embedding of model edges into `E(Graph.ofSimpleGraph G)` and Step 6(ii) theorem turning any
  `P`-valued proper extension `φ` of `φ₀` on `G` into a sum-distinguishing `(d + 2)`-edge-coloring
  `ψ` of `G`.
- `Papers.«arxiv-2412.05352».exists_sd_precoloring_setup`: complete precoloring and recoloring
  continuation package for the sum-distinguishing branch.

## Source correspondence

- `arxiv.tex`, Section 3, lines 478–485 (`C₀`), lines 626–636 (`C₁`
  and `φ₀`), Figure 1 (`\label{figure2}`, lines 638–748), and Step 6(ii) (lines 1052–1197).
-/

public section

namespace Papers.arxiv_2412_05352

universe u

open Finset Set SimpleGraph
open scoped Graph

/-! ### 1. Reserved Color Set `C₀`, Palette `P`, and Model Precoloring `φ₀` -/

/-- Upper reserved even color: `2 * q + 2` when `q` is odd, `2 * q` when `q` is even and `r ≤ 1`,
and `2 * q + 4` when `q` is even and `2 ≤ r`. -/
def sdTopColor (q r : ℕ) : ℕ :=
  if Odd q then 2 * q + 2 else if r ≤ 1 then 2 * q else 2 * q + 4

theorem sdTopColor_def (q r : ℕ) :
    sdTopColor q r = if Odd q then 2 * q + 2 else if r ≤ 1 then 2 * q else 2 * q + 4 := (rfl)

/-- Two-element finset `{2, sdTopColor q r}` of reserved even colors. -/
def sdReservedColors (q r : ℕ) : Finset ℕ :=
  {2, sdTopColor q r}

theorem sdReservedColors_def (q r : ℕ) : sdReservedColors q r = {2, sdTopColor q r} := (rfl)

/-- Palette finset `Finset.Icc 1 (d + 2) \ sdReservedColors q r` obtained by removing the two
reserved even colors from `[1, d + 2]`. -/
def sdPalette (d q r : ℕ) : Finset ℕ :=
  Finset.Icc 1 (d + 2) \ sdReservedColors q r

theorem sdPalette_def (d q r : ℕ) :
    sdPalette d q r = Finset.Icc 1 (d + 2) \ sdReservedColors q r := (rfl)

private lemma sdTopColor_mod_two (q r : ℕ) : sdTopColor q r % 2 = 0 := by
  simp only [sdTopColor_def]; split_ifs <;> omega

private lemma even_of_mem_sdReservedColors {q r c : ℕ} (hc : c ∈ sdReservedColors q r) :
    c % 2 = 0 := by
  rw [sdReservedColors_def] at hc
  rcases Finset.mem_insert.mp hc with rfl | hc'
  · rfl
  · rw [Finset.mem_singleton.mp hc']; exact sdTopColor_mod_two q r

private lemma two_lt_sdTopColor {q r : ℕ} (hq : 6 ≤ q) : 2 < sdTopColor q r := by
  simp only [sdTopColor_def]; split_ifs <;> omega

private lemma card_sdReservedColors {q r : ℕ} (hq : 6 ≤ q) : (sdReservedColors q r).card = 2 := by
  rw [sdReservedColors_def]
  exact Finset.card_pair (ne_of_lt (two_lt_sdTopColor hq))

private lemma sdReservedColors_subset_Icc {d q r : ℕ} (hq : 6 ≤ q) (hd : 2 * q + r ≤ d) :
    sdReservedColors q r ⊆ Finset.Icc 1 (d + 2) := by
  intro c hc
  rw [sdReservedColors_def] at hc
  rw [Finset.mem_Icc]
  rcases Finset.mem_insert.mp hc with rfl | hc'
  · omega
  · rw [Finset.mem_singleton.mp hc']; simp only [sdTopColor_def]; split_ifs <;> omega

private lemma card_sdPalette {d q r : ℕ} (hq : 6 ≤ q) (hd : 2 * q + r ≤ d) :
    (sdPalette d q r).card = d := by
  rw [sdPalette_def, Finset.card_sdiff_of_subset (sdReservedColors_subset_Icc hq hd),
    Nat.card_Icc, card_sdReservedColors hq]
  omega

/-- Initial precoloring on the model edge type `SDEdge q r` assigning `2 * (i + 1) - 1` to `.vu i`,
`2 * (i + 1) + 1` to `.vx i`, and the boundary colors (`1`, `2 * q - 2` or `2 * q`, and `2 * q + 1`)
to `.extra t`. -/
def sdPrecolor (q r : ℕ) : SDEdge q r → ℕ
  | .vu i => 2 * (i.1 + 1) - 1
  | .vx i => 2 * (i.1 + 1) + 1
  | .extra t =>
      if r = 1 then 1
      else if t.1 = 0 then (if Odd q then 2 * q - 2 else 2 * q)
      else 2 * q + 1

@[simp] theorem sdPrecolor_vu (q r : ℕ) (i : Fin q) :
    sdPrecolor q r (.vu i) = 2 * (i.1 + 1) - 1 := (rfl)
@[simp] theorem sdPrecolor_vx (q r : ℕ) (i : Fin q) :
    sdPrecolor q r (.vx i) = 2 * (i.1 + 1) + 1 := (rfl)
@[simp] theorem sdPrecolor_extra (q r : ℕ) (t : Fin r) :
    sdPrecolor q r (.extra t) =
      if r = 1 then 1
      else if t.1 = 0 then (if Odd q then 2 * q - 2 else 2 * q)
      else 2 * q + 1 := (rfl)

private lemma sdPrecolor_mem_sdPalette {d q r : ℕ} (hq : 6 ≤ q) (hr : r < 3) (hd : 2 * q + r ≤ d)
    (a : SDEdge q r) : sdPrecolor q r a ∈ sdPalette d q r := by
  rw [sdPalette_def, Finset.mem_sdiff, Finset.mem_Icc]
  have hnot_of_odd {c : ℕ} (hodd : c % 2 = 1) : c ∉ sdReservedColors q r :=
    fun hm ↦ by have := even_of_mem_sdReservedColors hm; omega
  rcases a with i | i | t
  · have hi := i.isLt
    simp only [sdPrecolor_vu]
    exact ⟨⟨by omega, by omega⟩, hnot_of_odd (by omega)⟩
  · have hi := i.isLt
    simp only [sdPrecolor_vx]
    exact ⟨⟨by omega, by omega⟩, hnot_of_odd (by omega)⟩
  · have ht := t.isLt
    simp only [sdPrecolor_extra]
    by_cases hr1 : r = 1
    · subst hr1
      simp only [↓reduceIte]
      exact ⟨⟨by omega, by omega⟩, hnot_of_odd (c := 1) rfl⟩
    · have hr2 : r = 2 := by omega
      simp only [hr1, ↓reduceIte]
      split_ifs with ht0 hodd
      · have ⟨k, hk⟩ := hodd
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        simp only [sdReservedColors_def, sdTopColor_def, hodd, ↓reduceIte, Finset.mem_insert,
          Finset.mem_singleton]
        omega
      · refine ⟨⟨by omega, by omega⟩, ?_⟩
        simp only [sdReservedColors_def, sdTopColor_def, hodd, ↓reduceIte,
          show ¬ r ≤ 1 by omega, Finset.mem_insert, Finset.mem_singleton]
        omega
      · exact ⟨⟨by omega, by omega⟩, hnot_of_odd (by omega)⟩

private lemma sdPrecolor_ne_of_mem_sdIncFinset {q r : ℕ} (hq : 6 ≤ q) (hr : r < 3)
    {p : SDVertex q r} {a b : SDEdge q r} (hab : a ≠ b)
    (ha : a ∈ sdIncFinset p) (hb : b ∈ sdIncFinset p) :
    sdPrecolor q r a ≠ sdPrecolor q r b := by
  rcases p with i | i | i | t
  · simp only [sdIncFinset_v] at ha hb
    split_ifs at ha hb with hcond
    · rcases Finset.mem_insert.mp ha with rfl | ha' <;>
        rcases Finset.mem_insert.mp hb with rfl | hb'
      · exact False.elim (hab rfl)
      · rcases Finset.mem_insert.mp hb' with rfl | hb''
        · simp only [sdPrecolor_vu, sdPrecolor_vx]; omega
        · rw [Finset.mem_singleton.mp hb'']; simp only [sdPrecolor_vu, sdPrecolor_extra]
          have := hcond.2; split_ifs <;> omega
      · rcases Finset.mem_insert.mp ha' with rfl | ha''
        · simp only [sdPrecolor_vu, sdPrecolor_vx]; omega
        · rw [Finset.mem_singleton.mp ha'']; simp only [sdPrecolor_vu, sdPrecolor_extra]
          have := hcond.2; split_ifs <;> omega
      · rcases Finset.mem_insert.mp ha' with rfl | ha'' <;>
          rcases Finset.mem_insert.mp hb' with rfl | hb''
        · exact False.elim (hab rfl)
        · rw [Finset.mem_singleton.mp hb'']; simp only [sdPrecolor_vx, sdPrecolor_extra]
          have := hcond.2; split_ifs <;> omega
        · rw [Finset.mem_singleton.mp ha'']; simp only [sdPrecolor_vx, sdPrecolor_extra]
          have := hcond.2; split_ifs <;> omega
        · rw [Finset.mem_singleton.mp ha'', Finset.mem_singleton.mp hb''] at hab
          exact False.elim (hab rfl)
    · rcases Finset.mem_insert.mp ha with rfl | ha' <;>
        rcases Finset.mem_insert.mp hb with rfl | hb'
      · exact False.elim (hab rfl)
      · rw [Finset.mem_singleton.mp hb']; simp only [sdPrecolor_vu, sdPrecolor_vx]; omega
      · rw [Finset.mem_singleton.mp ha']; simp only [sdPrecolor_vu, sdPrecolor_vx]; omega
      · rw [Finset.mem_singleton.mp ha', Finset.mem_singleton.mp hb'] at hab
        exact False.elim (hab rfl)
  · rw [sdIncFinset_u, Finset.mem_singleton] at ha hb; exact False.elim (hab (ha.trans hb.symm))
  · rw [sdIncFinset_x, Finset.mem_singleton] at ha hb; exact False.elim (hab (ha.trans hb.symm))
  · simp only [sdIncFinset_extra] at ha hb
    split_ifs at ha hb with hcond
    · have hr2 : r = 2 := by omega
      rcases Finset.mem_insert.mp ha with rfl | ha' <;>
        rcases Finset.mem_insert.mp hb with rfl | hb'
      · exact False.elim (hab rfl)
      · rw [Finset.mem_singleton.mp hb']
        simp only [sdPrecolor_extra, hr2, reduceCtorEq, ↓reduceIte]
        split_ifs <;> omega
      · rw [Finset.mem_singleton.mp ha']
        simp only [sdPrecolor_extra, hr2, reduceCtorEq, ↓reduceIte]
        split_ifs <;> omega
      · rw [Finset.mem_singleton.mp ha', Finset.mem_singleton.mp hb'] at hab
        exact False.elim (hab rfl)
    · rw [Finset.mem_singleton] at ha hb; exact False.elim (hab (ha.trans hb.symm))

private lemma card_filter_sdPrecolor_le_four {q r : ℕ} (hr : r < 3) (c : ℕ) :
    (Finset.univ.filter fun a : SDEdge q r ↦ sdPrecolor q r a = c).card ≤ 4 := by
  let S_vu : Finset (SDEdge q r) :=
    (Finset.univ.image SDEdge.vu).filter fun a ↦ sdPrecolor q r a = c
  let S_vx : Finset (SDEdge q r) :=
    (Finset.univ.image SDEdge.vx).filter fun a ↦ sdPrecolor q r a = c
  let S_ex : Finset (SDEdge q r) :=
    (Finset.univ.image SDEdge.extra).filter fun a ↦ sdPrecolor q r a = c
  have hsub : (Finset.univ.filter fun a : SDEdge q r ↦ sdPrecolor q r a = c) ⊆
      S_vu ∪ S_vx ∪ S_ex := by
    intro a ha
    have hc : sdPrecolor q r a = c := (Finset.mem_filter.mp ha).2
    rcases a with i | i | t
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i), hc⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i), hc⟩))
    · exact Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ t), hc⟩)
  have hvu_le : S_vu.card ≤ 1 := Finset.card_le_one_iff.mpr fun {a b} ha hb ↦ by
    obtain ⟨⟨i, _, rfl⟩, hca⟩ := Finset.mem_image.mp (Finset.mem_filter.mp ha).1,
      (Finset.mem_filter.mp ha).2
    obtain ⟨⟨j, _, rfl⟩, hcb⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hb).1,
      (Finset.mem_filter.mp hb).2
    simp only [sdPrecolor_vu] at hca hcb
    exact congrArg SDEdge.vu (Fin.ext (by omega))
  have hvx_le : S_vx.card ≤ 1 := Finset.card_le_one_iff.mpr fun {a b} ha hb ↦ by
    obtain ⟨⟨i, _, rfl⟩, hca⟩ := Finset.mem_image.mp (Finset.mem_filter.mp ha).1,
      (Finset.mem_filter.mp ha).2
    obtain ⟨⟨j, _, rfl⟩, hcb⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hb).1,
      (Finset.mem_filter.mp hb).2
    simp only [sdPrecolor_vx] at hca hcb
    exact congrArg SDEdge.vx (Fin.ext (by omega))
  have hex_le : S_ex.card ≤ 2 := by
    calc S_ex.card ≤ (Finset.univ.image (SDEdge.extra (q := q) (r := r))).card :=
          Finset.card_filter_le _ _
      _ ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_image_le
      _ = r := by simp
      _ ≤ 2 := by omega
  calc (Finset.univ.filter fun a : SDEdge q r ↦ sdPrecolor q r a = c).card
      ≤ (S_vu ∪ S_vx ∪ S_ex).card := Finset.card_le_card hsub
    _ ≤ (S_vu ∪ S_vx).card + S_ex.card := Finset.card_union_le _ _
    _ ≤ S_vu.card + S_vx.card + S_ex.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ 1 + 1 + 2 := by omega

private lemma card_image_sdPrecolor_le {d q r : ℕ} (hr : r < 3) (hd : 2 * q + r ≤ d) :
    (Finset.univ.image (sdPrecolor q r)).card ≤ d / 2 + 20 := by
  let qStar : ℕ := if Odd q then 2 * q - 2 else 2 * q
  let C₁ : Finset ℕ := insert qStar ((Finset.range (q + 1)).image fun k ↦ 2 * k + 1)
  have hsub : Finset.univ.image (sdPrecolor q r) ⊆ C₁ := by
    intro c hc
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hc
    rcases a with i | i | t
    · refine Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨i.1, ?_, by simp only [sdPrecolor_vu]; omega⟩)
      exact Finset.mem_range.mpr (by have := i.isLt; omega)
    · refine Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨i.1 + 1, ?_, by simp only [sdPrecolor_vx]⟩)
      exact Finset.mem_range.mpr (by have := i.isLt; omega)
    · simp only [sdPrecolor_extra]
      by_cases hr1 : r = 1
      · simp only [hr1, ↓reduceIte]
        exact Finset.mem_insert_of_mem
          (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩)
      · simp only [hr1, ↓reduceIte]
        by_cases ht0 : t.1 = 0
        · simp only [ht0, ↓reduceIte]; exact Finset.mem_insert_self qStar _
        · simp only [ht0, ↓reduceIte]
          exact Finset.mem_insert_of_mem
            (Finset.mem_image.mpr ⟨q, Finset.mem_range.mpr (by omega), rfl⟩)
  have hC₁ : C₁.card ≤ q + 2 := by
    calc C₁.card
        ≤ ((Finset.range (q + 1)).image fun k ↦ 2 * k + 1).card + 1 := Finset.card_insert_le _ _
      _ ≤ (Finset.range (q + 1)).card + 1 := Nat.add_le_add_right Finset.card_image_le 1
      _ = q + 2 := by rw [Finset.card_range]
  have hcard := (Finset.card_le_card hsub).trans hC₁
  omega

/-! ### 2. Model Recoloring `φ₀'` and Weight-Shift Injectivity -/

/-- Replacement edge coloring on `SDEdge q r` using the reserved even colors `2` and
`sdTopColor q r` together with the boundary odd colors `1`, `2 * q - 1`, and `2 * q + 1`. -/
def sdRecolor (q r : ℕ) : SDEdge q r → ℕ
  | .vu i => if r = 2 ∧ i.1 = q - 1 then 2 * q - 1 else sdTopColor q r
  | .vx _ => 2
  | .extra t =>
      if r = 1 then 1
      else if t.1 = 0 then 2 * q + 1
      else sdTopColor q r

@[simp] theorem sdRecolor_vu (q r : ℕ) (i : Fin q) :
    sdRecolor q r (.vu i) = if r = 2 ∧ i.1 = q - 1 then 2 * q - 1 else sdTopColor q r := (rfl)
@[simp] theorem sdRecolor_vx (q r : ℕ) (i : Fin q) : sdRecolor q r (.vx i) = 2 := (rfl)
@[simp] theorem sdRecolor_extra (q r : ℕ) (t : Fin r) :
    sdRecolor q r (.extra t) =
      if r = 1 then 1 else if t.1 = 0 then 2 * q + 1 else sdTopColor q r := (rfl)

private lemma sdRecolor_mem_Icc {d q r : ℕ} (hq : 6 ≤ q) (hd : 2 * q + r ≤ d) (a : SDEdge q r) :
    sdRecolor q r a ∈ Set.Icc 1 (d + 2) := by
  have htop : sdTopColor q r ∈ Set.Icc 1 (d + 2) :=
    Finset.mem_Icc.mp (sdReservedColors_subset_Icc hq hd (by simp [sdReservedColors_def]))
  obtain ⟨ht1, ht2⟩ := htop
  rcases a with i | i | t
  · simp only [sdRecolor_vu]; split_ifs <;> exact ⟨by omega, by omega⟩
  · simp only [sdRecolor_vx]; exact ⟨by omega, by omega⟩
  · simp only [sdRecolor_extra]; split_ifs <;> exact ⟨by omega, by omega⟩

private lemma sdRecolor_ne_of_mem_sdIncFinset {q r : ℕ} (hq : 6 ≤ q) (hr : r < 3)
    {p : SDVertex q r} {a b : SDEdge q r} (hab : a ≠ b)
    (ha : a ∈ sdIncFinset p) (hb : b ∈ sdIncFinset p) :
    sdRecolor q r a ≠ sdRecolor q r b := by
  have htop2 := two_lt_sdTopColor (r := r) hq
  have htop_even := sdTopColor_mod_two q r
  rcases p with i | i | i | t
  · simp only [sdIncFinset_v] at ha hb
    split_ifs at ha hb with hcond
    · rcases Finset.mem_insert.mp ha with rfl | ha' <;>
        rcases Finset.mem_insert.mp hb with rfl | hb'
      · exact False.elim (hab rfl)
      · rcases Finset.mem_insert.mp hb' with rfl | hb''
        · simp only [sdRecolor_vu, sdRecolor_vx]; split_ifs <;> omega
        · rw [Finset.mem_singleton.mp hb'']; simp only [sdRecolor_vu, sdRecolor_extra]
          split_ifs <;> omega
      · rcases Finset.mem_insert.mp ha' with rfl | ha''
        · simp only [sdRecolor_vu, sdRecolor_vx]; split_ifs <;> omega
        · rw [Finset.mem_singleton.mp ha'']; simp only [sdRecolor_vu, sdRecolor_extra]
          split_ifs <;> omega
      · rcases Finset.mem_insert.mp ha' with rfl | ha'' <;>
          rcases Finset.mem_insert.mp hb' with rfl | hb''
        · exact False.elim (hab rfl)
        · rw [Finset.mem_singleton.mp hb'']; simp only [sdRecolor_vx, sdRecolor_extra]
          split_ifs <;> omega
        · rw [Finset.mem_singleton.mp ha'']; simp only [sdRecolor_vx, sdRecolor_extra]
          split_ifs <;> omega
        · rw [Finset.mem_singleton.mp ha'', Finset.mem_singleton.mp hb''] at hab
          exact False.elim (hab rfl)
    · rcases Finset.mem_insert.mp ha with rfl | ha' <;>
        rcases Finset.mem_insert.mp hb with rfl | hb'
      · exact False.elim (hab rfl)
      · rw [Finset.mem_singleton.mp hb']; simp only [sdRecolor_vu, sdRecolor_vx]
        split_ifs <;> omega
      · rw [Finset.mem_singleton.mp ha']; simp only [sdRecolor_vu, sdRecolor_vx]
        split_ifs <;> omega
      · rw [Finset.mem_singleton.mp ha', Finset.mem_singleton.mp hb'] at hab
        exact False.elim (hab rfl)
  · rw [sdIncFinset_u, Finset.mem_singleton] at ha hb; exact False.elim (hab (ha.trans hb.symm))
  · rw [sdIncFinset_x, Finset.mem_singleton] at ha hb; exact False.elim (hab (ha.trans hb.symm))
  · simp only [sdIncFinset_extra] at ha hb
    split_ifs at ha hb with hcond
    · have hr2 : r = 2 := by omega
      subst hr2
      rcases Finset.mem_insert.mp ha with rfl | ha' <;>
        rcases Finset.mem_insert.mp hb with rfl | hb'
      · exact False.elim (hab rfl)
      · rw [Finset.mem_singleton.mp hb']
        simp only [sdRecolor_extra, show (2 : ℕ) ≠ 1 by decide, one_ne_zero, ↓reduceIte]
        omega
      · rw [Finset.mem_singleton.mp ha']
        simp only [sdRecolor_extra, show (2 : ℕ) ≠ 1 by decide, one_ne_zero, ↓reduceIte]
        omega
      · rw [Finset.mem_singleton.mp ha', Finset.mem_singleton.mp hb'] at hab
        exact False.elim (hab rfl)
    · rw [Finset.mem_singleton] at ha hb; exact False.elim (hab (ha.trans hb.symm))

private lemma sdRecolor_cases {q r : ℕ} (hq : 6 ≤ q) (hr : r < 3) (a : SDEdge q r) :
    sdRecolor q r a ∈ sdReservedColors q r ∨
      sdRecolor q r a = sdPrecolor q r a ∨
      (r = 2 ∧ ∃ hr1 : 1 ≤ r, a = .extra ⟨0, hr1⟩ ∧ sdRecolor q r a = 2 * q + 1) := by
  have h2_mem : 2 ∈ sdReservedColors q r := by simp [sdReservedColors_def]
  have htop_mem : sdTopColor q r ∈ sdReservedColors q r := by simp [sdReservedColors_def]
  rcases a with i | i | t
  · simp only [sdRecolor_vu, sdPrecolor_vu]
    split_ifs with h
    · right; left; have := h.2; omega
    · exact Or.inl htop_mem
  · simp only [sdRecolor_vx]; exact Or.inl h2_mem
  · simp only [sdRecolor_extra, sdPrecolor_extra]
    by_cases hr1 : r = 1
    · simp [hr1]
    · have hr_eq : r = 2 := by have := t.isLt; omega
      by_cases ht0 : t.1 = 0
      · right; right
        refine ⟨hr_eq, by omega, congrArg SDEdge.extra (Fin.ext ht0), ?_⟩
        simp [hr1, ht0]
      · left; simpa [hr1, ht0] using htop_mem

/-- Net integer vertex-weight shift `∑ a ∈ sdIncFinset p, (sdRecolor q r a - sdPrecolor q r a)`
at a model vertex `p : SDVertex q r`. -/
def sdDeltaWeight (q r : ℕ) (p : SDVertex q r) : ℤ :=
  ∑ a ∈ sdIncFinset p, ((sdRecolor q r a : ℤ) - (sdPrecolor q r a : ℤ))

private lemma sdDeltaWeight_u (q r : ℕ) (i : Fin q) :
    sdDeltaWeight q r (.u i) =
      if r = 2 ∧ i.1 = q - 1 then 0 else (sdTopColor q r : ℤ) + 1 - 2 * (i.1 + 1 : ℤ) := by
  have hi := i.isLt
  rw [sdDeltaWeight, sdIncFinset_u, Finset.sum_singleton, sdRecolor_vu, sdPrecolor_vu]
  split_ifs with h
  · have := h.2; omega
  · omega

private lemma sdDeltaWeight_x (q r : ℕ) (i : Fin q) :
    sdDeltaWeight q r (.x i) = 1 - 2 * (i.1 + 1 : ℤ) := by
  rw [sdDeltaWeight, sdIncFinset_x, Finset.sum_singleton, sdRecolor_vx, sdPrecolor_vx]
  omega

private lemma sdDeltaWeight_v_generic {q r : ℕ} (hq : 6 ≤ q) (hr : r < 3) (i : Fin q)
    (hnot : ¬ (r = 2 ∧ i.1 = q - 1)) :
    sdDeltaWeight q r (.v i) = (sdTopColor q r : ℤ) + 2 - 4 * (i.1 + 1 : ℤ) := by
  have hi := i.isLt
  rw [sdDeltaWeight, sdIncFinset_v]
  split_ifs with hcond
  · have hr1 : r = 1 := by omega
    subst hr1
    have hne1 : (.vu i : SDEdge q 1) ∉ ({.vx i, .extra ⟨0, hcond.1⟩} : Finset (SDEdge q 1)) := by
      simp
    have hne2 : (.vx i : SDEdge q 1) ∉ ({.extra ⟨0, hcond.1⟩} : Finset (SDEdge q 1)) := by simp
    rw [Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_singleton]
    simp only [sdRecolor_vu, show (1 : ℕ) ≠ 2 by decide, false_and, ↓reduceIte, sdPrecolor_vu,
      sdRecolor_vx, sdPrecolor_vx, sdRecolor_extra, sdPrecolor_extra]
    omega
  · have hne : (.vu i : SDEdge q r) ∉ ({.vx i} : Finset (SDEdge q r)) := by simp
    rw [Finset.sum_insert hne, Finset.sum_singleton]
    simp only [sdRecolor_vu, hnot, ↓reduceIte, sdPrecolor_vu, sdRecolor_vx, sdPrecolor_vx]
    omega

private lemma sdDeltaWeight_v_last_r2 {q r : ℕ} (hq : 6 ≤ q) (hr2 : r = 2) (i : Fin q)
    (hi : i.1 = q - 1) :
    sdDeltaWeight q r (.v i) = if Odd q then 4 - 2 * (q : ℤ) else 2 - 2 * (q : ℤ) := by
  subst hr2
  have hcond : 1 ≤ 2 ∧ i.1 = q - 1 := ⟨by decide, hi⟩
  rw [sdDeltaWeight, sdIncFinset_v, dite_eq_left_of_eq_true (eq_true hcond)]
  have hne1 : (.vu i : SDEdge q 2) ∉ ({.vx i, .extra ⟨0, hcond.1⟩} : Finset (SDEdge q 2)) := by
    simp
  have hne2 : (.vx i : SDEdge q 2) ∉ ({.extra ⟨0, hcond.1⟩} : Finset (SDEdge q 2)) := by simp
  rw [Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_singleton]
  simp only [sdRecolor_vu, hi, and_self, ↓reduceIte, sdPrecolor_vu, sdRecolor_vx, sdPrecolor_vx,
    sdRecolor_extra, sdPrecolor_extra, show (2 : ℕ) ≠ 1 by decide]
  split_ifs <;> omega

private lemma sdDeltaWeight_extra {q r : ℕ} (hq : 6 ≤ q) (hr : r < 3) (t : Fin r) :
    sdDeltaWeight q r (.extra t) =
      if r = 1 then 0
      else if t.1 = 0 then 4
      else if Odd q then 1 else 3 := by
  have ht := t.isLt
  rw [sdDeltaWeight, sdIncFinset_extra]
  by_cases hcond : t.1 = 0 ∧ 2 ≤ r
  · rw [dite_eq_left_of_eq_true (eq_true hcond)]
    have hr2 : r = 2 := by omega
    subst hr2
    have hne : (.extra ⟨0, by omega⟩ : SDEdge q 2) ∉
        ({.extra ⟨1, hcond.2⟩} : Finset (SDEdge q 2)) := by simp
    rw [Finset.sum_insert hne, Finset.sum_singleton]
    simp only [sdRecolor_extra, sdPrecolor_extra, show (2 : ℕ) ≠ 1 by decide, one_ne_zero,
      hcond.1, ↓reduceIte, sdTopColor_def, show ¬ (2 : ℕ) ≤ 1 by decide]
    split_ifs <;> omega
  · rw [dite_eq_right_of_eq_false (eq_false hcond), Finset.sum_singleton, sdRecolor_extra,
      sdPrecolor_extra]
    by_cases hr1 : r = 1
    · simp only [hr1, ↓reduceIte, sub_self]
    · have ht_ne : t.1 ≠ 0 := fun h0 ↦ hcond ⟨h0, by omega⟩
      simp only [hr1, ht_ne, ↓reduceIte, sdTopColor_def, show ¬ r ≤ 1 by omega]
      split_ifs <;> omega

private lemma injective_sdDeltaWeight_of_odd {q r : ℕ} (hq : 6 ≤ q) (hr : r < 3) (hodd : Odd q) :
    Function.Injective (sdDeltaWeight q r) := by
  intro p₁ p₂ heq
  have ⟨k, hqk⟩ := hodd
  have htop : (sdTopColor q r : ℤ) = 2 * (q : ℤ) + 2 := by
    simp only [sdTopColor_def, hodd, ↓reduceIte]; omega
  rcases p₁ with i | i | i | t₁ <;> rcases p₂ with j | j | j | t₂
  all_goals
    try have hi := i.isLt
    try have hj := j.isLt
    try have ht₁ := t₁.isLt
    try have ht₂ := t₂.isLt
  · by_cases h1 : r = 2 ∧ i.1 = q - 1 <;> by_cases h2 : r = 2 ∧ j.1 = q - 1
    · exact congrArg SDVertex.v (Fin.ext (by omega))
    · rw [sdDeltaWeight_v_last_r2 hq h1.1 i h1.2, sdDeltaWeight_v_generic hq hr j h2, htop] at heq
      simp only [hodd, ↓reduceIte] at heq; omega
    · rw [sdDeltaWeight_v_generic hq hr i h1, sdDeltaWeight_v_last_r2 hq h2.1 j h2.2, htop] at heq
      simp only [hodd, ↓reduceIte] at heq; omega
    · rw [sdDeltaWeight_v_generic hq hr i h1, sdDeltaWeight_v_generic hq hr j h2, htop] at heq
      exact congrArg SDVertex.v (Fin.ext (by omega))
  · by_cases h1 : r = 2 ∧ i.1 = q - 1
    · rw [sdDeltaWeight_v_last_r2 hq h1.1 i h1.2, sdDeltaWeight_u, htop] at heq
      simp only [hodd, ↓reduceIte] at heq; split_ifs at heq <;> omega
    · rw [sdDeltaWeight_v_generic hq hr i h1, sdDeltaWeight_u, htop] at heq
      split_ifs at heq <;> omega
  · by_cases h1 : r = 2 ∧ i.1 = q - 1
    · rw [sdDeltaWeight_v_last_r2 hq h1.1 i h1.2, sdDeltaWeight_x] at heq
      simp only [hodd, ↓reduceIte] at heq; omega
    · rw [sdDeltaWeight_v_generic hq hr i h1, sdDeltaWeight_x, htop] at heq; omega
  · by_cases h1 : r = 2 ∧ i.1 = q - 1
    · rw [sdDeltaWeight_v_last_r2 hq h1.1 i h1.2, sdDeltaWeight_extra hq hr] at heq
      simp only [hodd, ↓reduceIte] at heq; split_ifs at heq <;> omega
    · rw [sdDeltaWeight_v_generic hq hr i h1, sdDeltaWeight_extra hq hr, htop] at heq
      simp only [hodd, ↓reduceIte] at heq; split_ifs at heq <;> omega
  · by_cases h2 : r = 2 ∧ j.1 = q - 1
    · rw [sdDeltaWeight_u, sdDeltaWeight_v_last_r2 hq h2.1 j h2.2, htop] at heq
      simp only [hodd, ↓reduceIte] at heq; split_ifs at heq <;> omega
    · rw [sdDeltaWeight_u, sdDeltaWeight_v_generic hq hr j h2, htop] at heq
      split_ifs at heq <;> omega
  · rw [sdDeltaWeight_u, sdDeltaWeight_u, htop] at heq
    split_ifs at heq with h1 h2 h2
    · exact congrArg SDVertex.u (Fin.ext (by omega))
    · omega
    · omega
    · exact congrArg SDVertex.u (Fin.ext (by omega))
  · rw [sdDeltaWeight_u, sdDeltaWeight_x, htop] at heq; split_ifs at heq <;> omega
  · rw [sdDeltaWeight_u, sdDeltaWeight_extra hq hr, htop] at heq
    simp only [hodd, ↓reduceIte] at heq; split_ifs at heq <;> omega
  · by_cases h2 : r = 2 ∧ j.1 = q - 1
    · rw [sdDeltaWeight_x, sdDeltaWeight_v_last_r2 hq h2.1 j h2.2] at heq
      simp only [hodd, ↓reduceIte] at heq; omega
    · rw [sdDeltaWeight_x, sdDeltaWeight_v_generic hq hr j h2, htop] at heq; omega
  · rw [sdDeltaWeight_x, sdDeltaWeight_u, htop] at heq; split_ifs at heq <;> omega
  · rw [sdDeltaWeight_x, sdDeltaWeight_x] at heq
    exact congrArg SDVertex.x (Fin.ext (by omega))
  · rw [sdDeltaWeight_x, sdDeltaWeight_extra hq hr] at heq
    simp only [hodd, ↓reduceIte] at heq; split_ifs at heq <;> omega
  · by_cases h2 : r = 2 ∧ j.1 = q - 1
    · rw [sdDeltaWeight_extra hq hr, sdDeltaWeight_v_last_r2 hq h2.1 j h2.2] at heq
      simp only [hodd, ↓reduceIte] at heq; split_ifs at heq <;> omega
    · rw [sdDeltaWeight_extra hq hr, sdDeltaWeight_v_generic hq hr j h2, htop] at heq
      simp only [hodd, ↓reduceIte] at heq; split_ifs at heq <;> omega
  · rw [sdDeltaWeight_extra hq hr, sdDeltaWeight_u, htop] at heq
    simp only [hodd, ↓reduceIte] at heq; split_ifs at heq <;> omega
  · rw [sdDeltaWeight_extra hq hr, sdDeltaWeight_x] at heq
    simp only [hodd, ↓reduceIte] at heq; split_ifs at heq <;> omega
  · rw [sdDeltaWeight_extra hq hr, sdDeltaWeight_extra hq hr] at heq
    simp only [hodd, ↓reduceIte] at heq
    by_cases hr1 : r = 1
    · exact congrArg SDVertex.extra (Fin.ext (by omega))
    · simp only [hr1, ↓reduceIte] at heq
      by_cases ha0 : t₁.1 = 0 <;> by_cases hb0 : t₂.1 = 0
      · exact congrArg SDVertex.extra (Fin.ext (by omega))
      · simp [ha0, hb0] at heq
      · simp [ha0, hb0] at heq
      · exact congrArg SDVertex.extra (Fin.ext (by omega))

private lemma injective_sdDeltaWeight_of_not_odd {q r : ℕ} (hq : 6 ≤ q) (hr : r < 3)
    (hodd : ¬ Odd q) : Function.Injective (sdDeltaWeight q r) := by
  intro p₁ p₂ heq
  obtain ⟨k, hqk⟩ := Nat.not_odd_iff_even.mp hodd
  have hqk' : q = 2 * k := by omega
  have htop : (sdTopColor q r : ℤ) = if r ≤ 1 then 2 * (q : ℤ) else 2 * (q : ℤ) + 4 := by
    simp only [sdTopColor_def, hodd, ↓reduceIte]; split_ifs <;> omega
  rcases p₁ with i | i | i | t₁ <;> rcases p₂ with j | j | j | t₂
  all_goals
    try have hi := i.isLt
    try have hj := j.isLt
    try have ht₁ := t₁.isLt
    try have ht₂ := t₂.isLt
  · by_cases h1 : r = 2 ∧ i.1 = q - 1 <;> by_cases h2 : r = 2 ∧ j.1 = q - 1
    · exact congrArg SDVertex.v (Fin.ext (by omega))
    · rw [sdDeltaWeight_v_last_r2 hq h1.1 i h1.2, sdDeltaWeight_v_generic hq hr j h2, htop] at heq
      simp only [hodd, ↓reduceIte] at heq; split_ifs at heq <;> omega
    · rw [sdDeltaWeight_v_generic hq hr i h1, sdDeltaWeight_v_last_r2 hq h2.1 j h2.2, htop] at heq
      simp only [hodd, ↓reduceIte] at heq; split_ifs at heq <;> omega
    · rw [sdDeltaWeight_v_generic hq hr i h1, sdDeltaWeight_v_generic hq hr j h2, htop] at heq
      exact congrArg SDVertex.v (Fin.ext (by split_ifs at heq <;> omega))
  · by_cases h1 : r = 2 ∧ i.1 = q - 1
    · rw [sdDeltaWeight_v_last_r2 hq h1.1 i h1.2, sdDeltaWeight_u, htop] at heq
      simp only [hodd, ↓reduceIte] at heq; split_ifs at heq <;> omega
    · rw [sdDeltaWeight_v_generic hq hr i h1, sdDeltaWeight_u, htop] at heq
      split_ifs at heq <;> omega
  · by_cases h1 : r = 2 ∧ i.1 = q - 1
    · rw [sdDeltaWeight_v_last_r2 hq h1.1 i h1.2, sdDeltaWeight_x] at heq
      simp only [hodd, ↓reduceIte] at heq; omega
    · rw [sdDeltaWeight_v_generic hq hr i h1, sdDeltaWeight_x, htop] at heq
      split_ifs at heq <;> omega
  · by_cases h1 : r = 2 ∧ i.1 = q - 1
    · rw [sdDeltaWeight_v_last_r2 hq h1.1 i h1.2, sdDeltaWeight_extra hq hr] at heq
      simp only [hodd, ↓reduceIte] at heq; split_ifs at heq <;> omega
    · rw [sdDeltaWeight_v_generic hq hr i h1, sdDeltaWeight_extra hq hr, htop] at heq
      simp only [hodd, ↓reduceIte] at heq; split_ifs at heq <;> omega
  · by_cases h2 : r = 2 ∧ j.1 = q - 1
    · rw [sdDeltaWeight_u, sdDeltaWeight_v_last_r2 hq h2.1 j h2.2, htop] at heq
      simp only [hodd, ↓reduceIte] at heq; split_ifs at heq <;> omega
    · rw [sdDeltaWeight_u, sdDeltaWeight_v_generic hq hr j h2, htop] at heq
      split_ifs at heq <;> omega
  · rw [sdDeltaWeight_u, sdDeltaWeight_u, htop] at heq
    split_ifs at heq <;> exact congrArg SDVertex.u (Fin.ext (by omega))
  · rw [sdDeltaWeight_u, sdDeltaWeight_x, htop] at heq; split_ifs at heq <;> omega
  · rw [sdDeltaWeight_u, sdDeltaWeight_extra hq hr, htop] at heq
    simp only [hodd, ↓reduceIte] at heq; split_ifs at heq <;> omega
  · by_cases h2 : r = 2 ∧ j.1 = q - 1
    · rw [sdDeltaWeight_x, sdDeltaWeight_v_last_r2 hq h2.1 j h2.2] at heq
      simp only [hodd, ↓reduceIte] at heq; omega
    · rw [sdDeltaWeight_x, sdDeltaWeight_v_generic hq hr j h2, htop] at heq
      split_ifs at heq <;> omega
  · rw [sdDeltaWeight_x, sdDeltaWeight_u, htop] at heq; split_ifs at heq <;> omega
  · rw [sdDeltaWeight_x, sdDeltaWeight_x] at heq
    exact congrArg SDVertex.x (Fin.ext (by omega))
  · rw [sdDeltaWeight_x, sdDeltaWeight_extra hq hr] at heq
    simp only [hodd, ↓reduceIte] at heq; split_ifs at heq <;> omega
  · by_cases h2 : r = 2 ∧ j.1 = q - 1
    · rw [sdDeltaWeight_extra hq hr, sdDeltaWeight_v_last_r2 hq h2.1 j h2.2] at heq
      simp only [hodd, ↓reduceIte] at heq; split_ifs at heq <;> omega
    · rw [sdDeltaWeight_extra hq hr, sdDeltaWeight_v_generic hq hr j h2, htop] at heq
      simp only [hodd, ↓reduceIte] at heq; split_ifs at heq <;> omega
  · rw [sdDeltaWeight_extra hq hr, sdDeltaWeight_u, htop] at heq
    simp only [hodd, ↓reduceIte] at heq; split_ifs at heq <;> omega
  · rw [sdDeltaWeight_extra hq hr, sdDeltaWeight_x] at heq
    simp only [hodd, ↓reduceIte] at heq; split_ifs at heq <;> omega
  · rw [sdDeltaWeight_extra hq hr, sdDeltaWeight_extra hq hr] at heq
    simp only [hodd, ↓reduceIte] at heq
    by_cases hr1 : r = 1
    · exact congrArg SDVertex.extra (Fin.ext (by omega))
    · simp only [hr1, ↓reduceIte] at heq
      by_cases ha0 : t₁.1 = 0 <;> by_cases hb0 : t₂.1 = 0
      · exact congrArg SDVertex.extra (Fin.ext (by omega))
      · simp [ha0, hb0] at heq
      · simp [ha0, hb0] at heq
      · exact congrArg SDVertex.extra (Fin.ext (by omega))

/-- For `6 ≤ q` and `r < 3`, the net vertex-weight shifts `sdDeltaWeight q r p` are pairwise
distinct across all `p : SDVertex q r`. -/
theorem injective_sdDeltaWeight {q r : ℕ} (hq : 6 ≤ q) (hr : r < 3) :
    Function.Injective (sdDeltaWeight q r) := by
  by_cases hodd : Odd q
  · exact injective_sdDeltaWeight_of_odd hq hr hodd
  · exact injective_sdDeltaWeight_of_not_odd hq hr hodd

/-! ### 3. Graph-Level Recoloring and `exists_sd_precoloring_setup` -/

/-- Embedding of the model edge type `SDEdge q r` into `E(Graph.ofSimpleGraph G)` induced by
`D : SDSpanningForest G q r`. -/
def sdGraphEdgeEmb {V : Type u} {G : SimpleGraph V} {q r : ℕ}
    (D : SDSpanningForest G q r) : SDEdge q r ↪ E(Graph.ofSimpleGraph G) where
  toFun a := ⟨s(D.equiv (sdEnd₁ D.hq a), D.equiv (sdEnd₂ a)), by
    rw [Graph.edgeSet_ofSimpleGraph]; exact D.adj_G_of_edge a⟩
  inj' a b hab := by
    have hsym : Sym2.map D.equiv (sdEdgeSym2 D.hq a) = Sym2.map D.equiv (sdEdgeSym2 D.hq b) := by
      simpa using Subtype.mk.inj hab
    exact injective_sdEdgeSym2 D.hq ((Sym2.map.injective D.equiv.injective) hsym)

@[simp]
theorem coe_sdGraphEdgeEmb_apply {V : Type u} {G : SimpleGraph V} {q r : ℕ}
    (D : SDSpanningForest G q r) (a : SDEdge q r) :
    (sdGraphEdgeEmb D a).1 = s(D.equiv (sdEnd₁ D.hq a), D.equiv (sdEnd₂ a)) := (rfl)

private lemma inc_sdGraphEdgeEmb_iff {V : Type u} {G : SimpleGraph V} {q r : ℕ}
    (D : SDSpanningForest G q r) (a : SDEdge q r) (v : V) :
    (Graph.ofSimpleGraph G).Inc (sdGraphEdgeEmb D a).1 v ↔
      a ∈ sdIncFinset (D.equiv.symm v) := by
  rw [Graph.inc_ofSimpleGraph G, ← filter_mem_sdEdgeSym2_eq_sdIncFinset D.hq D.hr,
    Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, coe_sdGraphEdgeEmb_apply, sdEdgeSym2_apply, Sym2.mem_iff]
  constructor
  · rintro ⟨_, rfl | rfl⟩
    · left; exact D.equiv.symm_apply_apply _
    · right; exact D.equiv.symm_apply_apply _
  · rintro (h | h)
    · exact ⟨G.mem_edgeSet.mpr (D.adj_G_of_edge a),
        Or.inl (by rw [← h, D.equiv.apply_symm_apply])⟩
    · exact ⟨G.mem_edgeSet.mpr (D.adj_G_of_edge a),
        Or.inr (by rw [← h, D.equiv.apply_symm_apply])⟩

private lemma sdRecolor_ne_outside_of_inc {V : Type u}
    {d q r : ℕ} (hq : 6 ≤ q)
    {G : SimpleGraph V}
    (D : SDSpanningForest G q r)
    (φ : (Graph.ofSimpleGraph G).EdgeColoring ℕ)
    (hφP : ∀ e : E(Graph.ofSimpleGraph G), φ e ∈ sdPalette d q r)
    (hφQ : ∀ a : SDEdge q r, φ (sdGraphEdgeEmb D a) = sdPrecolor q r a)
    (hφG_proper : G.IsProperEdgeColoring
      (fun e ↦ φ ((Graph.ofSimpleGraphEdgeSetEquiv G).symm e)))
    {a : SDEdge q r} {e₂ : G.edgeSet}
    (he₂ : (Graph.ofSimpleGraphEdgeSetEquiv G).symm e₂ ∉ Finset.univ.map (sdGraphEdgeEmb D))
    {w : V} (hw₁ : w ∈ ((Graph.ofSimpleGraphEdgeSetEquiv G) (sdGraphEdgeEmb D a)).1)
    (hw₂ : w ∈ e₂.1) :
    sdRecolor q r a ≠ φ ((Graph.ofSimpleGraphEdgeSetEquiv G).symm e₂) := by
  let eqvE := Graph.ofSimpleGraphEdgeSetEquiv G
  let φG : G.EdgeLabeling ℕ := fun e ↦ φ (eqvE.symm e)
  have ha_inc : a ∈ sdIncFinset (D.equiv.symm w) := by
    rw [← inc_sdGraphEdgeEmb_iff, Graph.inc_ofSimpleGraph G]
    rw [Graph.coe_ofSimpleGraphEdgeSetEquiv_apply] at hw₁
    exact ⟨(sdGraphEdgeEmb D a).2, hw₁⟩
  rcases sdRecolor_cases hq D.hr a with hC₀ | hsame | ⟨hr2, hr1, rfl, hval⟩
  · intro hcol
    have hnotP : φ (eqvE.symm e₂) ∉ sdReservedColors q r :=
      (Finset.mem_sdiff.mp (by simpa only [sdPalette_def] using hφP (eqvE.symm e₂))).2
    exact hnotP (hcol ▸ hC₀)
  · intro hcol
    have he₁_ne : eqvE (sdGraphEdgeEmb D a) ≠ e₂ := fun h ↦ by
      apply he₂; rw [← h, eqvE.symm_apply_apply]; exact Finset.mem_map_of_mem _ (Finset.mem_univ a)
    have hadj : G.lineGraph.Adj (eqvE (sdGraphEdgeEmb D a)) e₂ :=
      SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨he₁_ne, w, hw₁, hw₂⟩
    have hφG_a : φG (eqvE (sdGraphEdgeEmb D a)) = sdPrecolor q r a := by
      dsimp [φG]; rw [eqvE.symm_apply_apply]; exact hφQ a
    exact hφG_proper hadj (hφG_a.trans (hsame.symm.trans hcol))
  · intro hcol
    have hw_end : D.equiv.symm w = .v ⟨q - 1, by omega⟩ ∨ D.equiv.symm w = .extra ⟨0, hr1⟩ := by
      have hm : D.equiv.symm w ∈ sdEdgeSym2 D.hq (.extra ⟨0, hr1⟩) := by
        have hmf : (.extra ⟨0, hr1⟩ : SDEdge q r) ∈
            Finset.univ.filter (fun x ↦ D.equiv.symm w ∈ sdEdgeSym2 D.hq x) := by
          rwa [filter_mem_sdEdgeSym2_eq_sdIncFinset D.hq D.hr]
        exact (Finset.mem_filter.mp hmf).2
      rw [sdEdgeSym2_apply] at hm
      simpa using Sym2.mem_iff.mp hm
    let b : SDEdge q r :=
      if D.equiv.symm w = .v ⟨q - 1, by omega⟩ then .vx ⟨q - 1, by omega⟩
      else .extra ⟨1, by omega⟩
    have hb_col : sdPrecolor q r b = 2 * q + 1 := by
      dsimp only [b]; split_ifs
      · simp only [sdPrecolor_vx]; omega
      · simp only [sdPrecolor_extra, show r ≠ 1 by omega, one_ne_zero, ↓reduceIte]
    have hb_inc : w ∈ (eqvE (sdGraphEdgeEmb D b)).1 := by
      rw [Graph.coe_ofSimpleGraphEdgeSetEquiv_apply]
      have hinc_b : b ∈ sdIncFinset (D.equiv.symm w) := by
        dsimp only [b]; rcases hw_end with hv | hy
        · simp [hv, show 1 ≤ r ∧ q - 1 = q - 1 from ⟨hr1, rfl⟩]
        · have hne_vy : (.extra ⟨0, hr1⟩ : SDVertex q r) ≠ .v ⟨q - 1, by omega⟩ := by simp
          rw [hy]; simp [hne_vy, show 2 ≤ r by omega]
      exact ((Graph.inc_ofSimpleGraph G).mp ((inc_sdGraphEdgeEmb_iff D b w).mpr hinc_b)).2
    have heb_ne : eqvE (sdGraphEdgeEmb D b) ≠ e₂ := fun h ↦ by
      apply he₂; rw [← h, eqvE.symm_apply_apply]; exact Finset.mem_map_of_mem _ (Finset.mem_univ b)
    have hadj : G.lineGraph.Adj (eqvE (sdGraphEdgeEmb D b)) e₂ :=
      SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨heb_ne, w, hb_inc, hw₂⟩
    have hφG_b : φG (eqvE (sdGraphEdgeEmb D b)) = 2 * q + 1 := by
      dsimp [φG]; rw [eqvE.symm_apply_apply, hφQ b, hb_col]
    exact hφG_proper hadj (hφG_b.trans (hval.symm.trans hcol))

/-- Given a `d`-regular graph `G` equipped with `D : SDSpanningForest G q r` (`6 ≤ q`,
`2 * q + r ≤ d`), any proper edge coloring `φ : (Graph.ofSimpleGraph G).EdgeColoring ℕ` taking
values in `sdPalette d q r` and agreeing with `sdPrecolor q r` on the image of `sdGraphEdgeEmb D`
yields a sum-distinguishing `(d + 2)`-edge-coloring `ψ` of `G`. -/
theorem exists_sd_recoloring {V : Type u} [Fintype V]
    {d q r : ℕ} (hq : 6 ≤ q) (hd : 2 * q + r ≤ d)
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree d)
    (D : SDSpanningForest G q r)
    (φ : (Graph.ofSimpleGraph G).EdgeColoring ℕ)
    (hφP : ∀ e : E(Graph.ofSimpleGraph G), φ e ∈ sdPalette d q r)
    (hφQ : ∀ a : SDEdge q r, φ (sdGraphEdgeEmb D a) = sdPrecolor q r a) :
    ∃ ψ : G.EdgeLabeling ℕ, G.IsSDEdgeKColoring (d + 2) ψ := by
  classical
  let E_Q : Finset E(Graph.ofSimpleGraph G) := Finset.univ.map (sdGraphEdgeEmb D)
  have hmem_EQ (e : E(Graph.ofSimpleGraph G)) : e ∈ E_Q ↔ ∃ a, sdGraphEdgeEmb D a = e := by
    simp [E_Q]
  let eqvE := Graph.ofSimpleGraphEdgeSetEquiv G
  let φG : G.EdgeLabeling ℕ := fun e ↦ φ (eqvE.symm e)
  have hφG_proper : G.IsProperEdgeColoring φG := fun e₁ e₂ hadj hcol ↦ by
    obtain ⟨hne, x, hx₁, hx₂⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp hadj
    have hi₁ : (Graph.ofSimpleGraph G).Inc (eqvE.symm e₁).1 x :=
      (Graph.inc_ofSimpleGraph G).mpr ⟨by
        rw [Graph.coe_ofSimpleGraphEdgeSetEquiv_symm_apply]; exact e₁.2, by
        rw [Graph.coe_ofSimpleGraphEdgeSetEquiv_symm_apply]; exact hx₁⟩
    have hi₂ : (Graph.ofSimpleGraph G).Inc (eqvE.symm e₂).1 x :=
      (Graph.inc_ofSimpleGraph G).mpr ⟨by
        rw [Graph.coe_ofSimpleGraphEdgeSetEquiv_symm_apply]; exact e₂.2, by
        rw [Graph.coe_ofSimpleGraphEdgeSetEquiv_symm_apply]; exact hx₂⟩
    exact φ.ne_of_inc (fun h ↦ hne (eqvE.symm.injective h)) hi₁ hi₂ hcol
  let P := sdPalette d q r
  let s : ℕ := ∑ c ∈ P, c
  have hweight_φG (w : V) : G.inducedWeight φG w = s := by
    rw [hφG_proper.inducedWeight_eq_sum_incidentColorSet w]
    have hsub : (φG.finite_incidentColorSet w).toFinset ⊆ P := by
      intro c hc
      rw [Set.Finite.mem_toFinset, EdgeLabeling.mem_incidentColorSet_iff] at hc
      obtain ⟨u, hadj, rfl⟩ := hc
      rw [EdgeLabeling.get_eq]
      exact hφP (eqvE.symm ⟨s(w, u), hadj⟩)
    have hcard : (φG.finite_incidentColorSet w).toFinset.card = P.card := by
      rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset,
        hφG_proper.ncard_incidentColorSet_eq_degree w, hreg w, card_sdPalette hq hd]
    rw [Finset.eq_of_subset_of_card_le hsub hcard.ge]
  let ψ : G.EdgeLabeling ℕ := fun e ↦
    if he : eqvE.symm e ∈ E_Q then
      sdRecolor q r ((hmem_EQ (eqvE.symm e)).mp he).choose
    else φG e
  have hψ_on_Q (a : SDEdge q r) : ψ (eqvE (sdGraphEdgeEmb D a)) = sdRecolor q r a := by
    have hsym : eqvE.symm (eqvE (sdGraphEdgeEmb D a)) = sdGraphEdgeEmb D a :=
      eqvE.symm_apply_apply _
    have he : eqvE.symm (eqvE (sdGraphEdgeEmb D a)) ∈ E_Q := by
      rw [hsym, hmem_EQ]; exact ⟨a, rfl⟩
    have hch : sdGraphEdgeEmb D ((hmem_EQ _).mp he).choose = sdGraphEdgeEmb D a :=
      ((hmem_EQ _).mp he).choose_spec.trans hsym
    dsimp only [ψ]; simp only [he, ↓reduceDIte]
    exact congrArg (sdRecolor q r) ((sdGraphEdgeEmb D).injective hch)
  have hψ_Icc (e : G.edgeSet) : ψ e ∈ Set.Icc 1 (d + 2) := by
    dsimp only [ψ]
    split_ifs with he
    · exact sdRecolor_mem_Icc hq hd _
    · exact Finset.mem_Icc.mp (Finset.sdiff_subset (hφP (eqvE.symm e)))
  have hψ_proper : G.IsProperEdgeColoring ψ := fun e₁ e₂ hadj hcol ↦ by
    obtain ⟨hne, w, hw₁, hw₂⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp hadj
    by_cases he₁ : eqvE.symm e₁ ∈ E_Q <;> by_cases he₂ : eqvE.symm e₂ ∈ E_Q
    · obtain ⟨a, ha⟩ := (hmem_EQ _).mp he₁
      obtain ⟨b, hb⟩ := (hmem_EQ _).mp he₂
      have he₁_eq : e₁ = eqvE (sdGraphEdgeEmb D a) := by rw [ha, eqvE.apply_symm_apply]
      have he₂_eq : e₂ = eqvE (sdGraphEdgeEmb D b) := by rw [hb, eqvE.apply_symm_apply]
      have hab : a ≠ b := fun h ↦ hne
        (he₁_eq.trans ((congrArg (fun x ↦ eqvE (sdGraphEdgeEmb D x)) h).trans he₂_eq.symm))
      rw [he₁_eq, he₂_eq, hψ_on_Q a, hψ_on_Q b] at hcol
      have ha_inc : a ∈ sdIncFinset (D.equiv.symm w) := by
        rw [← inc_sdGraphEdgeEmb_iff, Graph.inc_ofSimpleGraph G]
        rw [he₁_eq, Graph.coe_ofSimpleGraphEdgeSetEquiv_apply] at hw₁
        exact ⟨(sdGraphEdgeEmb D a).2, hw₁⟩
      have hb_inc : b ∈ sdIncFinset (D.equiv.symm w) := by
        rw [← inc_sdGraphEdgeEmb_iff, Graph.inc_ofSimpleGraph G]
        rw [he₂_eq, Graph.coe_ofSimpleGraphEdgeSetEquiv_apply] at hw₂
        exact ⟨(sdGraphEdgeEmb D b).2, hw₂⟩
      exact sdRecolor_ne_of_mem_sdIncFinset hq D.hr hab ha_inc hb_inc hcol
    · obtain ⟨a, ha⟩ := (hmem_EQ _).mp he₁
      have he₁_eq : e₁ = eqvE (sdGraphEdgeEmb D a) := by rw [ha, eqvE.apply_symm_apply]
      have hψ₂ : ψ e₂ = φG e₂ := by dsimp [ψ]; simp [he₂]
      rw [he₁_eq, hψ_on_Q a, hψ₂] at hcol
      exact sdRecolor_ne_outside_of_inc hq D φ hφP hφQ hφG_proper he₂ (he₁_eq ▸ hw₁) hw₂ hcol
    · obtain ⟨b, hb⟩ := (hmem_EQ _).mp he₂
      have he₂_eq : e₂ = eqvE (sdGraphEdgeEmb D b) := by rw [hb, eqvE.apply_symm_apply]
      have hψ₁ : ψ e₁ = φG e₁ := by dsimp [ψ]; simp [he₁]
      rw [he₂_eq, hψ_on_Q b, hψ₁] at hcol
      exact sdRecolor_ne_outside_of_inc hq D φ hφP hφQ hφG_proper he₁ (he₂_eq ▸ hw₂) hw₁ hcol.symm
    · have hψ₁ : ψ e₁ = φG e₁ := by dsimp [ψ]; simp [he₁]
      have hψ₂ : ψ e₂ = φG e₂ := by dsimp [ψ]; simp [he₂]
      exact hφG_proper hadj (hψ₁.symm.trans (hcol.trans hψ₂))
  have hweight_ψ (p : SDVertex q r) :
      ((G.inducedWeight ψ (D.equiv p) : ℕ) : ℤ) = (s : ℤ) + sdDeltaWeight q r p := by
    let w := D.equiv p
    let incSet := (Set.toFinite {e : G.edgeSet | e.1 ∈ G.incidenceSet w}).toFinset
    have hcast_ψ : ((G.inducedWeight ψ w : ℕ) : ℤ) = ∑ e ∈ incSet, (ψ e : ℤ) := by
      rw [SimpleGraph.inducedWeight_def, Nat.cast_sum]
    have hcast_φG : ((G.inducedWeight φG w : ℕ) : ℤ) = ∑ e ∈ incSet, (φG e : ℤ) := by
      rw [SimpleGraph.inducedWeight_def, Nat.cast_sum]
    have hdiff : ∑ e ∈ incSet, ((ψ e : ℤ) - (φG e : ℤ)) = sdDeltaWeight q r p := by
      let embG : SDEdge q r ↪ G.edgeSet := (sdGraphEdgeEmb D).trans eqvE.toEmbedding
      have hsupp : ∀ e ∈ incSet, e ∉ Finset.image embG (sdIncFinset p) →
          (ψ e : ℤ) - (φG e : ℤ) = 0 := by
        intro e he hnot
        by_cases heQ : eqvE.symm e ∈ E_Q
        · obtain ⟨a, ha⟩ := (hmem_EQ _).mp heQ
          have he_eq : e = embG a := by dsimp [embG]; rw [ha, eqvE.apply_symm_apply]
          have hw_mem : w ∈ e.1 := ((Set.Finite.mem_toFinset _).mp he).2
          have ha_inc : a ∈ sdIncFinset p := by
            have h1 : (Graph.ofSimpleGraph G).Inc (sdGraphEdgeEmb D a).1 w := by
              rw [Graph.inc_ofSimpleGraph G]
              rw [he_eq] at hw_mem; dsimp [embG] at hw_mem
              rw [Graph.coe_ofSimpleGraphEdgeSetEquiv_apply] at hw_mem
              exact ⟨(sdGraphEdgeEmb D a).2, hw_mem⟩
            have h2 := (inc_sdGraphEdgeEmb_iff D a w).mp h1
            rwa [D.equiv.symm_apply_apply] at h2
          exact False.elim (hnot (Finset.mem_image.mpr ⟨a, ha_inc, he_eq.symm⟩))
        · have hψe : ψ e = φG e := by dsimp [ψ]; simp [heQ]
          simp [hψe]
      have himg_sub : Finset.image embG (sdIncFinset p) ⊆ incSet := by
        intro e he
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp he
        rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
        have hinc_w : (Graph.ofSimpleGraph G).Inc (sdGraphEdgeEmb D a).1 w := by
          rw [inc_sdGraphEdgeEmb_iff, D.equiv.symm_apply_apply]; exact ha
        rw [Graph.inc_ofSimpleGraph G] at hinc_w
        dsimp [embG]
        have hm : w ∈ (eqvE (sdGraphEdgeEmb D a)).1 := by
          rw [Graph.coe_ofSimpleGraphEdgeSetEquiv_apply]; exact hinc_w.2
        exact ⟨(eqvE (sdGraphEdgeEmb D a)).2, hm⟩
      rw [← Finset.sum_subset himg_sub hsupp, Finset.sum_image (fun a _ b _ h ↦ embG.injective h),
        sdDeltaWeight]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      dsimp [embG]
      rw [hψ_on_Q a]
      have hφG_a : φG (eqvE (sdGraphEdgeEmb D a)) = sdPrecolor q r a := by
        dsimp [φG]; rw [eqvE.symm_apply_apply]; exact hφQ a
      rw [hφG_a]
    have hsum_eq : ∑ e ∈ incSet, (ψ e : ℤ) =
        ∑ e ∈ incSet, (φG e : ℤ) + ∑ e ∈ incSet, ((ψ e : ℤ) - (φG e : ℤ)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by omega
    rw [hcast_ψ, hsum_eq, ← hcast_φG, hweight_φG w, hdiff]
  refine ⟨ψ, isSDEdgeKColoring_iff.mpr ⟨isEdgeKColoring_iff.mpr ⟨hψ_proper, hψ_Icc⟩, ?_⟩⟩
  intro w₁ w₂ hw
  have hwZ : ((G.inducedWeight ψ (D.equiv (D.equiv.symm w₁)) : ℕ) : ℤ) =
      ((G.inducedWeight ψ (D.equiv (D.equiv.symm w₂)) : ℕ) : ℤ) := by
    rw [D.equiv.apply_symm_apply, D.equiv.apply_symm_apply, hw]
  rw [hweight_ψ, hweight_ψ, add_left_cancel_iff] at hwZ
  have hp := injective_sdDeltaWeight hq D.hr hwZ
  simpa using congrArg D.equiv hp

/-- For any `d`-regular simple graph `G` on `2 * m` vertices with `20 ≤ m` and
`2 * (2 * m) / 3 ≤ d`, constructs a spanning edge finset `E_Q` of `Graph.ofSimpleGraph G` of
maximum vertex degree at most `3`, a `d`-element palette `P ⊆ [1, d + 2]`, and a proper `P`-valued
precoloring `φ₀` on `E_Q` of color multiplicity at most `4` and image size at most `d / 2 + 20`,
such that any proper `P`-valued edge coloring of `Graph.ofSimpleGraph G` extending `φ₀` yields a
sum-distinguishing `(d + 2)`-edge-coloring of `G`. -/
theorem exists_sd_precoloring_setup {V : Type u} [Fintype V]
    {m d : ℕ} (hcardV : Fintype.card V = 2 * m) (hm : 20 ≤ m)
    (hd : (2 : ℝ) * (2 * m : ℝ) / 3 ≤ (d : ℝ))
    (G : SimpleGraph V) [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree d) :
    ∃ (_ : (Graph.ofSimpleGraph G).Loopless)
      (_ : Fintype E(Graph.ofSimpleGraph G)) (_ : DecidableEq E(Graph.ofSimpleGraph G))
      (E_Q : Finset E(Graph.ofSimpleGraph G)) (P : Finset ℕ) (φ₀ : E_Q → ℕ),
      V(Graph.ofSimpleGraph G) = Set.univ ∧
      (∀ v : V, (Graph.ofSimpleGraph G).incidenceCount v = d) ∧
      (∀ e₁ e₂ : E(Graph.ofSimpleGraph G), e₁ ∉ E_Q → e₂ ∉ E_Q →
        ∀ x y : V, (Graph.ofSimpleGraph G).IsLink e₁.1 x y →
          (Graph.ofSimpleGraph G).IsLink e₂.1 x y → e₁ = e₂) ∧
      (∀ v : V,
        (by classical exact (E_Q.filter fun e ↦ (Graph.ofSimpleGraph G).Inc e.1 v).card) ≤ 3) ∧
      P.card = d ∧
      (∀ e : E_Q, φ₀ e ∈ P) ∧
      (∀ e₁ e₂ : E_Q, ∀ v : V, e₁ ≠ e₂ →
        (Graph.ofSimpleGraph G).Inc e₁.1.1 v →
        (Graph.ofSimpleGraph G).Inc e₂.1.1 v → φ₀ e₁ ≠ φ₀ e₂) ∧
      (∀ c : ℕ, (Finset.univ.filter fun e : E_Q ↦ φ₀ e = c).card ≤ 4) ∧
      (Finset.univ.image φ₀).card ≤ d / 2 + 20 ∧
      ∀ φ : (Graph.ofSimpleGraph G).EdgeColoring ℕ,
        (∀ e : E(Graph.ofSimpleGraph G), φ e ∈ P) →
        (∀ e : E_Q, φ e.1 = φ₀ e) →
        ∃ ψ : G.EdgeLabeling ℕ, G.IsSDEdgeKColoring (d + 2) ψ := by
  classical
  let q : ℕ := (2 * m) / 3
  let r : ℕ := (2 * m) % 3
  have hq : 6 ≤ q := by omega
  have hr : r < 3 := Nat.mod_lt (2 * m) (by decide)
  have hd_lb : 2 * q + r ≤ d := two_mul_div_three_add_mod_le_degree hd
  obtain ⟨D⟩ := exists_sd_spanning_subgraph hcardV (by omega) hd G hreg
  have hLoop : (Graph.ofSimpleGraph G).Loopless :=
    Graph.loopless_iff_forall_ne_of_adj.mpr fun u v huv ↦
      G.ne_of_adj ((Graph.ofSimpleGraph_adj_iff u v).mp huv)
  let instFin : Fintype E(Graph.ofSimpleGraph G) :=
    Fintype.ofEquiv G.edgeSet (Graph.ofSimpleGraphEdgeSetEquiv G).symm
  let instDec : DecidableEq E(Graph.ofSimpleGraph G) := inferInstance
  let E_Q : Finset E(Graph.ofSimpleGraph G) := Finset.univ.map (sdGraphEdgeEmb D)
  have hmem_EQ (e : E(Graph.ofSimpleGraph G)) : e ∈ E_Q ↔ ∃ a, sdGraphEdgeEmb D a = e := by
    simp [E_Q]
  let eqvQ : SDEdge q r ≃ E_Q :=
    { toFun := fun a ↦ ⟨sdGraphEdgeEmb D a, (hmem_EQ _).mpr ⟨a, rfl⟩⟩
      invFun := fun e ↦ ((hmem_EQ e.1).mp e.2).choose
      left_inv := fun a ↦ (sdGraphEdgeEmb D).injective
        (((hmem_EQ _).mp ((hmem_EQ _).mpr ⟨a, rfl⟩)).choose_spec)
      right_inv := fun e ↦ Subtype.ext (((hmem_EQ e.1).mp e.2).choose_spec) }
  let P : Finset ℕ := sdPalette d q r
  let φ₀ : E_Q → ℕ := fun e ↦ sdPrecolor q r (eqvQ.symm e)
  refine ⟨hLoop, instFin, instDec, E_Q, P, φ₀, Graph.vertexSet_ofSimpleGraph G,
    fun v ↦ (Graph.incidenceCount_ofSimpleGraph G v).trans (hreg v),
    fun e₁ e₂ _ _ x y h₁ h₂ ↦ Subtype.ext
      (((Graph.ofSimpleGraph_isLink G _ x y).mp h₁).1.trans
        ((Graph.ofSimpleGraph_isLink G _ x y).mp h₂).1.symm),
    fun v ↦ ?_, card_sdPalette hq hd_lb,
    fun e ↦ sdPrecolor_mem_sdPalette hq hr hd_lb (eqvQ.symm e),
    fun e₁ e₂ v hne h₁ h₂ ↦ ?_, fun c ↦ ?_, ?_, fun φ hφP hφQ ↦ ?_⟩
  · have hbij : (E_Q.filter fun e ↦ (Graph.ofSimpleGraph G).Inc e.1 v).card =
        (Finset.univ.filter fun a : SDEdge q r ↦ D.equiv.symm v ∈ sdEdgeSym2 D.hq a).card := by
      refine Finset.card_bij (fun e he ↦ eqvQ.symm ⟨e, (Finset.mem_filter.mp he).1⟩)
        (fun e he ↦ ?_) (fun e₁ he₁ e₂ he₂ h ↦ ?_) (fun a ha ↦ ?_)
      · obtain ⟨heQ, hinc⟩ := Finset.mem_filter.mp he
        have ha : sdGraphEdgeEmb D (eqvQ.symm ⟨e, heQ⟩) = e :=
          congrArg Subtype.val (eqvQ.apply_symm_apply ⟨e, heQ⟩)
        rw [← ha, inc_sdGraphEdgeEmb_iff, ← filter_mem_sdEdgeSym2_eq_sdIncFinset D.hq D.hr] at hinc
        exact hinc
      · have hsub := eqvQ.symm.injective h
        exact congrArg Subtype.val hsub
      · have hinc : (Graph.ofSimpleGraph G).Inc (sdGraphEdgeEmb D a).1 v := by
          rw [inc_sdGraphEdgeEmb_iff, ← filter_mem_sdEdgeSym2_eq_sdIncFinset D.hq D.hr]
          exact ha
        refine ⟨sdGraphEdgeEmb D a, Finset.mem_filter.mpr ⟨(eqvQ a).2, hinc⟩, ?_⟩
        exact eqvQ.symm_apply_apply a
    rw [hbij]
    exact card_filter_mem_sdEdgeSym2_le_three D.hq D.hr (D.equiv.symm v)
  · have ha : sdGraphEdgeEmb D (eqvQ.symm e₁) = e₁.1 :=
      congrArg Subtype.val (eqvQ.apply_symm_apply e₁)
    have hb : sdGraphEdgeEmb D (eqvQ.symm e₂) = e₂.1 :=
      congrArg Subtype.val (eqvQ.apply_symm_apply e₂)
    rw [← ha, inc_sdGraphEdgeEmb_iff] at h₁
    rw [← hb, inc_sdGraphEdgeEmb_iff] at h₂
    exact sdPrecolor_ne_of_mem_sdIncFinset hq hr (eqvQ.symm.injective.ne hne) h₁ h₂
  · have hbij : (Finset.univ.filter fun e : E_Q ↦ φ₀ e = c).card =
        (Finset.univ.filter fun a : SDEdge q r ↦ sdPrecolor q r a = c).card :=
      Finset.card_bij (fun e _ ↦ eqvQ.symm e)
        (fun e he ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩)
        (fun _ _ _ _ h ↦ eqvQ.symm.injective h)
        (fun a ha ↦ ⟨eqvQ a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          dsimp [φ₀]; rw [eqvQ.symm_apply_apply]; exact (Finset.mem_filter.mp ha).2⟩,
          eqvQ.symm_apply_apply a⟩)
    rw [hbij]
    exact card_filter_sdPrecolor_le_four hr c
  · have himg : Finset.univ.image φ₀ = Finset.univ.image (sdPrecolor q r) := by
      ext c; simp only [Finset.mem_image, Finset.mem_univ, true_and, φ₀]
      exact ⟨fun ⟨e, hc⟩ ↦ ⟨eqvQ.symm e, hc⟩,
        fun ⟨a, hc⟩ ↦ ⟨eqvQ a, by rw [eqvQ.symm_apply_apply]; exact hc⟩⟩
    rw [himg]
    exact card_image_sdPrecolor_le hr hd_lb
  · refine exists_sd_recoloring hq hd_lb hreg D φ hφP fun a ↦ ?_
    have h : φ (sdGraphEdgeEmb D a) = sdPrecolor q r (eqvQ.symm (eqvQ a)) := hφQ (eqvQ a)
    rwa [eqvQ.symm_apply_apply] at h

end Papers.arxiv_2412_05352
