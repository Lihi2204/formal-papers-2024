module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erwin Glazenburg, Thijs van der Horst, Tom
   Peters, Bettina Speckmann, Frank Staals, "Robust Bichromatic Classification using Two Lines",
   arXiv:2401.02897, https://arxiv.org/abs/2401.02897. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_02897.Defs
public import Papers.arxiv_2401_02897.Envelopes

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# The Zone Theorem for Line Arrangements in `ℝ²`

This module proves the **Zone Theorem** (Edelsbrunner–O'Rourke–Seidel / de Berg et al., Theorem
8.5), used to bound the incremental `O(N²)` construction of line arrangements `A(B* ∪ R*)` and
`A(R*)` in Section 7 (`main.tex:885, 953`) of *Robust Bichromatic Classification using Two Lines*
(`arXiv:2401.02897`).

After shearing the query line `ℓ : y = a x + c` to the `x`-axis `y' = 0`, every line `ℓ_i ∈ L`
non-parallel to `ℓ` takes the form `x = α_i y' + β_i` ordered by `x`-intercept `β_0 < … < β_{n-1}`.
We prove by induction on `n` (removing the rightmost line `ℓ_{n-1}`) that the total number of
left-bounding edges across all `n + 1` zone cells `Z_0, …, Z_n` is at most `3n`. By horizontal
reflection `x ↦ -x`, the number of right-bounding edges is also at most `3n`, yielding the exact
bound `≤ 6n` on line-arrangement edges (and `≤ 10n + 4` including bounding-box walls) in the zone
of any non-parallel general-position line `ℓ`.

## Main definitions

- `xAt`: evaluates a sheared line `x = α y + β`.
- `IsLeftZoneEdge`, `IsRightZoneEdge`: left- and right-bounding edges of sheared zone cell `Z_k`.
- `InCell`, `CellInZone`, `LineBoundsCell`: arrangement cells and zone-bounding incidences for
  general non-vertical lines `y = m x + q`.

## Main results

- `card_leftZoneEdges_le`: at most `3n` left-bounding edges in the zone of the `x`-axis.
- `zone_theorem`: **Zone Theorem** — at most `6n` arrangement-line edges bound the cells in the
  zone of a non-parallel line `ℓ` crossing `L` at distinct points.
-/

public section

namespace Papers.arxiv_2401_02897

/-! ### Section 1: Sheared Coordinates and Left-Bounding Zone Edges -/

/-- Evaluates a line `x = l.1 * y + l.2` at ordinate `y`. -/
@[expose]
def xAt (l : ℝ × ℝ) (y : ℝ) : ℝ :=
  l.1 * y + l.2

/-- Line `L[r]` (`r < k`) is a left-bounding edge of the `k`-th zone cell `Z_k` of the `x`-axis
when there exists `y : ℝ` where `L[r]` lies strictly to the right of all other `L[i]` (`i < k`)
and strictly to the left of all `L[j]` (`k ≤ j`). -/
def IsLeftZoneEdge (L : List (ℝ × ℝ)) (k r : ℕ) : Prop :=
  ∃ (hr : r < L.length), r < k ∧ k ≤ L.length ∧
    ∃ y : ℝ,
      (∀ (i : ℕ) (hi : i < L.length), i < k → i ≠ r → xAt L[i] y < xAt L[r] y) ∧
      (∀ (j : ℕ) (hj : j < L.length), k ≤ j → xAt L[r] y < xAt L[j] y)

/-- Line `L[r]` (`k ≤ r`) is a right-bounding edge of the `k`-th zone cell `Z_k` of the `x`-axis
when there exists `y : ℝ` where `L[r]` lies strictly to the right of all `L[i]` (`i < k`) and
strictly to the left of all other `L[j]` (`k ≤ j`). -/
def IsRightZoneEdge (L : List (ℝ × ℝ)) (k r : ℕ) : Prop :=
  ∃ (hr : r < L.length), k ≤ r ∧
    ∃ y : ℝ,
      (∀ (i : ℕ) (hi : i < L.length), i < k → xAt L[i] y < xAt L[r] y) ∧
      (∀ (j : ℕ) (hj : j < L.length), k ≤ j → j ≠ r → xAt L[r] y < xAt L[j] y)

/-- The finite set of all `(k, r)` pairs where `L[r]` is a left-bounding edge of zone cell `Z_k`. -/
noncomputable def leftZoneEdges (L : List (ℝ × ℝ)) : Finset (ℕ × ℕ) :=
  ((Finset.range (L.length + 1)) ×ˢ (Finset.range L.length)).filter
    (fun kr ↦ decProp (IsLeftZoneEdge L kr.1 kr.2))

/-- The finite set of all `(k, r)` pairs where `L[r]` is a right-bounding edge of zone cell
`Z_k`. -/
noncomputable def rightZoneEdges (L : List (ℝ × ℝ)) : Finset (ℕ × ℕ) :=
  ((Finset.range (L.length + 1)) ×ˢ (Finset.range L.length)).filter
    (fun kr ↦ decProp (IsRightZoneEdge L kr.1 kr.2))

/-- Key convexity lemma for the Zone Theorem: given two affine functions `h₁, h₂` negative at `0`
and positive at some positive points `y₁, y₂ > 0`, they cannot both strictly dominate the other on
both sides of their respective positive roots. -/
private lemma not_both_split_pos {a₁ b₁ a₂ b₂ : ℝ}
    (hb₁ : b₁ < 0) (hb₂ : b₂ < 0)
    {yi₁ yo₁ yi₂ yo₂ : ℝ} (hyo₁ : 0 < yo₁) (hyo₂ : 0 < yo₂)
    (h1_in : a₁ * yi₁ + b₁ < 0) (h1_out : 0 < a₁ * yo₁ + b₁)
    (hd1_in : a₂ * yi₁ + b₂ < a₁ * yi₁ + b₁) (hd1_out : a₂ * yo₁ + b₂ < a₁ * yo₁ + b₁)
    (h2_in : a₂ * yi₂ + b₂ < 0) (h2_out : 0 < a₂ * yo₂ + b₂)
    (hd2_in : a₁ * yi₂ + b₁ < a₂ * yi₂ + b₂) (hd2_out : a₁ * yo₂ + b₁ < a₂ * yo₂ + b₂) :
    False := by
  have ha₁ : 0 < a₁ := by nlinarith
  have ha₂ : 0 < a₂ := by nlinarith
  let t₁ := -b₁ / a₁
  let t₂ := -b₂ / a₂
  have ht₁_eq : a₁ * t₁ + b₁ = 0 := by dsimp only [t₁]; field_simp [ne_of_gt ha₁]; ring
  have ht₂_eq : a₂ * t₂ + b₂ = 0 := by dsimp only [t₂]; field_simp [ne_of_gt ha₂]; ring
  have hyi₁_lt : yi₁ < t₁ := by nlinarith
  have ht₁_lt : t₁ < yo₁ := by nlinarith
  have hyi₂_lt : yi₂ < t₂ := by nlinarith
  have ht₂_lt : t₂ < yo₂ := by nlinarith
  -- Convex combination on `d(y) = (a₁ - a₂) y + (b₁ - b₂)`:
  have hd_t1 : a₂ * t₁ + b₂ < a₁ * t₁ + b₁ := by
    have h1 : 0 < yo₁ - t₁ := by linarith
    have h2 : 0 < t₁ - yi₁ := by linarith
    have hcomb : (yo₁ - t₁) * ((a₁ * yi₁ + b₁) - (a₂ * yi₁ + b₂)) +
        (t₁ - yi₁) * ((a₁ * yo₁ + b₁) - (a₂ * yo₁ + b₂)) =
        (yo₁ - yi₁) * ((a₁ * t₁ + b₁) - (a₂ * t₁ + b₂)) := by ring
    nlinarith
  have hd_t2 : a₁ * t₂ + b₁ < a₂ * t₂ + b₂ := by
    have h1 : 0 < yo₂ - t₂ := by linarith
    have h2 : 0 < t₂ - yi₂ := by linarith
    have hcomb : (yo₂ - t₂) * ((a₂ * yi₂ + b₂) - (a₁ * yi₂ + b₁)) +
        (t₂ - yi₂) * ((a₂ * yo₂ + b₂) - (a₁ * yo₂ + b₁)) =
        (yo₂ - yi₂) * ((a₂ * t₂ + b₂) - (a₁ * t₂ + b₁)) := by ring
    nlinarith
  have ht₁_lt_t₂ : t₁ < t₂ := by nlinarith
  have ht₂_lt_t₁ : t₂ < t₁ := by nlinarith
  linarith

/-- Symmetric negative-side convexity lemma (by reflecting `y ↦ -y`). -/
private lemma not_both_split_neg {a₁ b₁ a₂ b₂ : ℝ}
    (hb₁ : b₁ < 0) (hb₂ : b₂ < 0)
    {yi₁ yo₁ yi₂ yo₂ : ℝ} (hyo₁ : yo₁ < 0) (hyo₂ : yo₂ < 0)
    (h1_in : a₁ * yi₁ + b₁ < 0) (h1_out : 0 < a₁ * yo₁ + b₁)
    (hd1_in : a₂ * yi₁ + b₂ < a₁ * yi₁ + b₁) (hd1_out : a₂ * yo₁ + b₂ < a₁ * yo₁ + b₁)
    (h2_in : a₂ * yi₂ + b₂ < 0) (h2_out : 0 < a₂ * yo₂ + b₂)
    (hd2_in : a₁ * yi₂ + b₁ < a₂ * yi₂ + b₂) (hd2_out : a₁ * yo₂ + b₁ < a₂ * yo₂ + b₂) :
    False :=
  not_both_split_pos (a₁ := -a₁) (b₁ := b₁) (a₂ := -a₂) (b₂ := b₂) hb₁ hb₂
    (yi₁ := -yi₁) (yo₁ := -yo₁) (yi₂ := -yi₂) (yo₂ := -yo₂) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith)

/-- **Left-bounding Zone Theorem**: for any list `L` of sheared lines `x = α_i y + β_i` ordered
strictly by `x`-intercept `β_0 < β_1 < … < β_{n-1}`, at most `3n` left-bounding edges appear
across all `n + 1` zone cells `Z_0, …, Z_n` of the `x`-axis. -/
theorem card_leftZoneEdges_le (L : List (ℝ × ℝ))
    (hsorted : L.Pairwise (fun u v ↦ u.2 < v.2)) :
    (leftZoneEdges L).card ≤ 3 * L.length := by
  induction L using List.reverseRecOn with
  | nil =>
    have hempty : leftZoneEdges [] = ∅ := by
      ext kr; simp [leftZoneEdges]
    rw [hempty]; simp
  | append_singleton L₀ last ih =>
    have hsorted₀ : L₀.Pairwise (fun u v ↦ u.2 < v.2) := (List.pairwise_append.mp hsorted).1
    have hlt_last : ∀ (i : ℕ) (hi : i < L₀.length), L₀[i].2 < last.2 := by
      intro i hi
      exact (List.pairwise_append.mp hsorted).2.2 L₀[i] (List.getElem_mem hi)
        last List.mem_cons_self
    have hih := ih hsorted₀
    set m := L₀.length
    set L := L₀ ++ [last]
    have hlen : L.length = m + 1 := by simp [L, m]
    have hget_lt : ∀ (i : ℕ) (hi : i < m), L[i]'(by omega) = L₀[i] := fun i hi ↦
      List.getElem_append_left hi
    have hget_last : L[m]'(by omega) = last := by simp [L, m]
    -- Helper: any `(k, r) ∈ leftZoneEdges L` with `k ≤ m` belongs to `leftZoneEdges L₀`.
    have hmem_le_m : ∀ kr ∈ leftZoneEdges L, kr.1 ≤ m → kr ∈ leftZoneEdges L₀ := by
      intro ⟨k, r⟩ hkr hkm
      simp only [leftZoneEdges, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
        decProp_eq_true] at hkr ⊢
      obtain ⟨hrL, hrk, _, y, hleft, hright⟩ := hkr.2
      have hrm : r < m := by omega
      refine ⟨⟨by omega, hrm⟩, hrm, hrk, hkm, y, ?_, ?_⟩
      · intro i hi hik hir
        have h := hleft i (by omega) hik hir
        rwa [hget_lt i hi, hget_lt r hrm] at h
      · intro j hj hkj
        have h := hright j (by omega) hkj
        rwa [hget_lt r hrm, hget_lt j hj] at h
    -- Helper: any `(m + 1, r)` with `r < m` projects to `(m, r) ∈ leftZoneEdges L₀`.
    have hmem_top : ∀ r < m, IsLeftZoneEdge L (m + 1) r → (m, r) ∈ leftZoneEdges L₀ := by
      intro r hrm ⟨_, _, _, y, hleft, _⟩
      simp only [leftZoneEdges, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
        decProp_eq_true]
      refine ⟨⟨by omega, hrm⟩, hrm, hrm, le_rfl, y, ?_, fun j hj hmj ↦ by omega⟩
      intro i hi him hir
      have h := hleft i (by omega) (by omega) hir
      rwa [hget_lt i hi, hget_lt r hrm] at h
    -- Partition `leftZoneEdges L` into `A1` (`k ≤ m`), `A2` (`k = m + 1`, `r < m`, not in `m`),
    -- `A3` (`k = m + 1`, `r < m`, ALSO in `m` — the split edges!), and `A4` (`(m + 1, m)`).
    let A1 := (leftZoneEdges L).filter (fun kr ↦ decProp (kr.1 ≤ m))
    let A2 := (leftZoneEdges L).filter
      (fun kr ↦ decProp (kr.1 = m + 1 ∧ kr.2 < m ∧ (m, kr.2) ∉ leftZoneEdges L))
    let A3 := (leftZoneEdges L).filter
      (fun kr ↦ decProp (kr.1 = m + 1 ∧ kr.2 < m ∧ (m, kr.2) ∈ leftZoneEdges L))
    let A4 := (leftZoneEdges L).filter (fun kr ↦ decProp (kr.1 = m + 1 ∧ kr.2 = m))
    have hcov : leftZoneEdges L ⊆ A1 ∪ (A2 ∪ (A3 ∪ A4)) := by
      intro ⟨k, r⟩ hkr
      have hk_le : k ≤ m + 1 := by
        simp only [leftZoneEdges, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hkr
        omega
      have hr_le : r ≤ m := by
        simp only [leftZoneEdges, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hkr
        omega
      simp only [Finset.mem_union, A1, A2, A3, A4, Finset.mem_filter, decProp_eq_true]
      by_cases hkm : k ≤ m
      · exact Or.inl ⟨hkr, hkm⟩
      · have hkeq : k = m + 1 := by omega
        by_cases hrm : r < m
        · by_cases hm : (m, r) ∈ leftZoneEdges L
          · exact Or.inr (Or.inr (Or.inl ⟨hkr, hkeq, hrm, hm⟩))
          · exact Or.inr (Or.inl ⟨hkr, hkeq, hrm, hm⟩)
        · exact Or.inr (Or.inr (Or.inr ⟨hkr, hkeq, by omega⟩))
    -- `A1` and `A2.image (fun kr ↦ (m, kr.2))` are disjoint subsets of `leftZoneEdges L₀`!
    let A2img := A2.image (fun kr ↦ (m, kr.2))
    have hA1_sub : A1 ⊆ leftZoneEdges L₀ := fun kr hkr ↦ by
      simp only [A1, Finset.mem_filter, decProp_eq_true] at hkr
      exact hmem_le_m kr hkr.1 hkr.2
    have hA2_sub : A2img ⊆ leftZoneEdges L₀ := fun p hp ↦ by
      obtain ⟨kr, hkr, rfl⟩ := Finset.mem_image.mp hp
      simp only [A2, Finset.mem_filter, decProp_eq_true] at hkr
      have his : IsLeftZoneEdge L (m + 1) kr.2 := by
        simp only [leftZoneEdges, Finset.mem_filter, decProp_eq_true] at hkr
        exact hkr.2.1 ▸ hkr.1.2
      exact hmem_top kr.2 hkr.2.2.1 his
    have hA1_A2_disj : Disjoint A1 A2img := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      obtain ⟨kr, hkr, rfl⟩ := Finset.mem_image.mp hp2
      simp only [A1, Finset.mem_filter, decProp_eq_true] at hp1
      simp only [A2, Finset.mem_filter, decProp_eq_true] at hkr
      exact hkr.2.2.2 hp1.1
    have hA2_card : A2img.card = A2.card := by
      apply Finset.card_image_of_injOn
      intro x hx y hy hxy
      simp only [Finset.mem_coe, A2, Finset.mem_filter, decProp_eq_true] at hx hy
      exact Prod.ext (hx.2.1.trans hy.2.1.symm) ((Prod.mk.inj hxy).2)
    have hA1A2_le : A1.card + A2.card ≤ (leftZoneEdges L₀).card := by
      rw [← hA2_card, ← Finset.card_union_of_disjoint hA1_A2_disj]
      exact Finset.card_le_card (Finset.union_subset hA1_sub hA2_sub)
    -- `A4.card ≤ 1` since `A4 ⊆ {(m + 1, m)}`.
    have hA4_le : A4.card ≤ 1 := by
      have hsub : A4 ⊆ {(m + 1, m)} := fun ⟨k, r⟩ hkr ↦ by
        simp only [A4, Finset.mem_filter, decProp_eq_true, Finset.mem_singleton,
          Prod.mk.injEq] at hkr ⊢
        exact hkr.2
      exact le_trans (Finset.card_le_card hsub) (by simp)
    -- `A3.card ≤ 2` via `not_both_split_pos` and `not_both_split_neg`!
    have hA3_props : ∀ kr ∈ A3,
        kr.1 = m + 1 ∧ ∃ (hrm : kr.2 < m),
          (∃ yi : ℝ, (∀ (i : ℕ) (hi : i < m), i ≠ kr.2 → xAt L₀[i] yi < xAt L₀[kr.2] yi) ∧
            xAt L₀[kr.2] yi < xAt last yi) ∧
          (∃ yo : ℝ, yo ≠ 0 ∧
            (∀ (i : ℕ) (hi : i < m), i ≠ kr.2 → xAt L₀[i] yo < xAt L₀[kr.2] yo) ∧
            xAt last yo < xAt L₀[kr.2] yo) := by
      intro ⟨k, r⟩ hkr
      simp only [A3, Finset.mem_filter, decProp_eq_true] at hkr
      obtain ⟨hkrL, hkeq, hrm, hmL⟩ := hkr
      refine ⟨hkeq, hrm, ?_, ?_⟩
      · simp only [leftZoneEdges, Finset.mem_filter, decProp_eq_true] at hmL
        obtain ⟨_, _, _, yi, hli, hri⟩ := hmL.2
        refine ⟨yi, fun i hi hir ↦ ?_, ?_⟩
        · have h := hli i (by omega) hi hir
          rwa [hget_lt i hi, hget_lt r hrm] at h
        · have h := hri m (by omega) le_rfl
          rwa [hget_lt r hrm, hget_last] at h
      · simp only [leftZoneEdges, Finset.mem_filter, decProp_eq_true] at hkrL
        have his : IsLeftZoneEdge L (m + 1) r := hkeq ▸ hkrL.2
        obtain ⟨_, _, _, yo, hlo, _⟩ := his
        have hlast_lt : xAt last yo < xAt L₀[r] yo := by
          have h := hlo m (by omega) (by omega) (by omega)
          rwa [hget_last, hget_lt r hrm] at h
        have hyo_ne : yo ≠ 0 := by
          intro h0; subst h0
          simp only [xAt, mul_zero, zero_add] at hlast_lt
          linarith [hlt_last r hrm]
        refine ⟨yo, hyo_ne, fun i hi hir ↦ ?_, hlast_lt⟩
        have h := hlo i (by omega) (by omega) hir
        rwa [hget_lt i hi, hget_lt r hrm] at h
    let A3pos := A3.filter (fun kr ↦ decProp (∃ (hrm : kr.2 < m) (yo : ℝ), 0 < yo ∧
      (∀ (i : ℕ) (hi : i < m), i ≠ kr.2 → xAt L₀[i] yo < xAt L₀[kr.2] yo) ∧
      xAt last yo < xAt L₀[kr.2] yo))
    let A3neg := A3.filter (fun kr ↦ decProp (∃ (hrm : kr.2 < m) (yo : ℝ), yo < 0 ∧
      (∀ (i : ℕ) (hi : i < m), i ≠ kr.2 → xAt L₀[i] yo < xAt L₀[kr.2] yo) ∧
      xAt last yo < xAt L₀[kr.2] yo))
    have hA3_cov : A3 ⊆ A3pos ∪ A3neg := by
      intro kr hkr
      obtain ⟨_, hrm, _, yo, hyo_ne, hlo, hlast⟩ := hA3_props kr hkr
      simp only [Finset.mem_union, A3pos, A3neg, Finset.mem_filter, decProp_eq_true]
      rcases lt_or_gt_of_ne hyo_ne with hneg | hpos
      · exact Or.inr ⟨hkr, hrm, yo, hneg, hlo, hlast⟩
      · exact Or.inl ⟨hkr, hrm, yo, hpos, hlo, hlast⟩
    have hA3pos_le : A3pos.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro x hx y hy
      by_contra hxy
      have hx3 : x ∈ A3 := (Finset.mem_filter.mp hx).1
      have hy3 : y ∈ A3 := (Finset.mem_filter.mp hy).1
      obtain ⟨hx1, hxm, ⟨yi₁, hli₁, hri₁⟩, _⟩ := hA3_props x hx3
      obtain ⟨hy1, hym, ⟨yi₂, hli₂, hri₂⟩, _⟩ := hA3_props y hy3
      have hrne : x.2 ≠ y.2 := fun h ↦ hxy (Prod.ext (hx1.trans hy1.symm) h)
      obtain ⟨_, yo₁, hyo₁, hlo₁, hlast₁⟩ := (decProp_eq_true _).mp (Finset.mem_filter.mp hx).2
      obtain ⟨_, yo₂, hyo₂, hlo₂, hlast₂⟩ := (decProp_eq_true _).mp (Finset.mem_filter.mp hy).2
      have h1_in_r2 := hli₁ y.2 hym hrne.symm
      have h1_out_r2 := hlo₁ y.2 hym hrne.symm
      have h2_in_r1 := hli₂ x.2 hxm hrne
      have h2_out_r1 := hlo₂ x.2 hxm hrne
      simp only [xAt] at hri₁ hlast₁ hri₂ hlast₂ h1_in_r2 h1_out_r2 h2_in_r1 h2_out_r1
      exact not_both_split_pos
        (a₁ := L₀[x.2].1 - last.1) (b₁ := L₀[x.2].2 - last.2)
        (a₂ := L₀[y.2].1 - last.1) (b₂ := L₀[y.2].2 - last.2)
        (by linarith [hlt_last x.2 hxm]) (by linarith [hlt_last y.2 hym])
        (yi₁ := yi₁) (yo₁ := yo₁) (yi₂ := yi₂) (yo₂ := yo₂) hyo₁ hyo₂
        (by linarith) (by linarith) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith)
    have hA3neg_le : A3neg.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro x hx y hy
      by_contra hxy
      have hx3 : x ∈ A3 := (Finset.mem_filter.mp hx).1
      have hy3 : y ∈ A3 := (Finset.mem_filter.mp hy).1
      obtain ⟨hx1, hxm, ⟨yi₁, hli₁, hri₁⟩, _⟩ := hA3_props x hx3
      obtain ⟨hy1, hym, ⟨yi₂, hli₂, hri₂⟩, _⟩ := hA3_props y hy3
      have hrne : x.2 ≠ y.2 := fun h ↦ hxy (Prod.ext (hx1.trans hy1.symm) h)
      obtain ⟨_, yo₁, hyo₁, hlo₁, hlast₁⟩ := (decProp_eq_true _).mp (Finset.mem_filter.mp hx).2
      obtain ⟨_, yo₂, hyo₂, hlo₂, hlast₂⟩ := (decProp_eq_true _).mp (Finset.mem_filter.mp hy).2
      have h1_in_r2 := hli₁ y.2 hym hrne.symm
      have h1_out_r2 := hlo₁ y.2 hym hrne.symm
      have h2_in_r1 := hli₂ x.2 hxm hrne
      have h2_out_r1 := hlo₂ x.2 hxm hrne
      simp only [xAt] at hri₁ hlast₁ hri₂ hlast₂ h1_in_r2 h1_out_r2 h2_in_r1 h2_out_r1
      exact not_both_split_neg
        (a₁ := L₀[x.2].1 - last.1) (b₁ := L₀[x.2].2 - last.2)
        (a₂ := L₀[y.2].1 - last.1) (b₂ := L₀[y.2].2 - last.2)
        (by linarith [hlt_last x.2 hxm]) (by linarith [hlt_last y.2 hym])
        (yi₁ := yi₁) (yo₁ := yo₁) (yi₂ := yi₂) (yo₂ := yo₂) hyo₁ hyo₂
        (by linarith) (by linarith) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith)
    have hA3_le : A3.card ≤ 2 :=
      le_trans (Finset.card_le_card hA3_cov) (le_trans (Finset.card_union_le _ _) (by omega))
    have htot := Finset.card_le_card hcov
    have hu1 := Finset.card_union_le A1 (A2 ∪ (A3 ∪ A4))
    have hu2 := Finset.card_union_le A2 (A3 ∪ A4)
    have hu3 := Finset.card_union_le A3 A4
    rw [hlen]; omega

/-- **Right-bounding Zone Theorem** (symmetric to `card_leftZoneEdges_le` by reflecting `x ↦ -x`
and reversing `L`). -/
theorem card_rightZoneEdges_le (L : List (ℝ × ℝ))
    (hsorted : L.Pairwise (fun u v ↦ u.2 < v.2)) :
    (rightZoneEdges L).card ≤ 3 * L.length := by
  let Lr : List (ℝ × ℝ) := (L.map (fun l ↦ (-l.1, -l.2))).reverse
  have hlen : Lr.length = L.length := by simp [Lr]
  have hsorted_r : Lr.Pairwise (fun u v ↦ u.2 < v.2) := by
    rw [List.pairwise_reverse, List.pairwise_map]
    exact hsorted.imp (fun {u v} h ↦ by dsimp only; linarith)
  have hget_r : ∀ (i : ℕ) (hi : i < L.length),
      Lr[L.length - 1 - i]'(by omega) = (-L[i].1, -L[i].2) := by
    intro i hi
    simp only [Lr, List.getElem_reverse, List.length_map, List.getElem_map]
    have hidx : L.length - 1 - (L.length - 1 - i) = i := by omega
    simp [hidx]
  -- Bijection `(k, r) ↦ (L.length - k, L.length - 1 - r)` from `rightZoneEdges L` into
  -- `leftZoneEdges Lr`!
  let f : ℕ × ℕ → ℕ × ℕ := fun kr ↦ (L.length - kr.1, L.length - 1 - kr.2)
  have hf_maps : ∀ kr ∈ rightZoneEdges L, f kr ∈ leftZoneEdges Lr := by
    intro ⟨k, r⟩ hkr
    simp only [rightZoneEdges, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
      decProp_eq_true] at hkr
    obtain ⟨hr, hkr_le, y, hleft, hright⟩ := hkr.2
    simp only [leftZoneEdges, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
      decProp_eq_true, f, hlen]
    refine ⟨⟨by omega, by omega⟩, by omega, by omega, by omega, y, ?_, ?_⟩
    · intro i hi hik hir
      have hj : L.length - 1 - i < L.length := by omega
      have hidx : L.length - 1 - (L.length - 1 - i) = i := by omega
      have h1 : Lr[i]'hi = (-L[L.length - 1 - i].1, -L[L.length - 1 - i].2) := by
        simpa [hidx] using hget_r (L.length - 1 - i) hj
      have h2 := hget_r r hr
      have hlt := hright (L.length - 1 - i) hj (by omega) (by omega)
      rw [h1, h2]; simp only [xAt] at hlt ⊢; linarith
    · intro j hj hkj
      have hi : L.length - 1 - j < L.length := by omega
      have hidx : L.length - 1 - (L.length - 1 - j) = j := by omega
      have h1 : Lr[j]'hj = (-L[L.length - 1 - j].1, -L[L.length - 1 - j].2) := by
        simpa [hidx] using hget_r (L.length - 1 - j) hi
      have h2 := hget_r r hr
      have hlt := hleft (L.length - 1 - j) hi (by omega)
      rw [h1, h2]; simp only [xAt] at hlt ⊢; linarith
  have hf_inj : Set.InjOn f (rightZoneEdges L : Set (ℕ × ℕ)) := by
    intro x hx y hy hxy
    simp only [Finset.mem_coe, rightZoneEdges, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range] at hx hy
    simp only [f, Prod.mk.injEq] at hxy
    exact Prod.ext (by omega) (by omega)
  have hcard := Finset.card_le_card_of_injOn f (fun x hx ↦ hf_maps x hx) hf_inj
  exact le_trans hcard (by rw [← hlen]; exact card_leftZoneEdges_le Lr hsorted_r)

/-! ### Section 2: General Non-Vertical Arrangement Cells and the Zone Theorem -/

/-- A point `p` lies in the open arrangement cell of `L` with sign vector `σ : Fin L.length → Bool`
(`true` = strictly above `L[i]`, `false` = strictly below `L[i]`). -/
@[expose]
def InCell (L : List (ℝ × ℝ)) (σ : Fin L.length → Bool) (p : ℝ × ℝ) : Prop :=
  ∀ i : Fin L.length, if σ i then affEval L[i] p.1 < p.2 else p.2 < affEval L[i] p.1

/-- The open cell `C(σ)` of `A(L)` belongs to the **zone** of line `ℓ : y = ℓ.1 * x + ℓ.2` if
`C(σ)` intersects `ℓ`. -/
@[expose]
def CellInZone (L : List (ℝ × ℝ)) (ℓ : ℝ × ℝ) (σ : Fin L.length → Bool) : Prop :=
  ∃ x : ℝ, InCell L σ (x, affEval ℓ x)

/-- Line `L[r]` bounds cell `C(σ)` if there exists a point on `L[r]` satisfying all strict
inequalities of `σ` for `i ≠ r`. -/
@[expose]
def LineBoundsCell (L : List (ℝ × ℝ)) (σ : Fin L.length → Bool) (r : Fin L.length) : Prop :=
  ∃ x : ℝ, ∀ i : Fin L.length, i ≠ r →
    if σ i then affEval L[i] x < affEval L[r] x else affEval L[r] x < affEval L[i] x

/-- **Zone Theorem (general non-vertical lines)**: Given `L` of `n` non-vertical lines
`y = m_i x + q_i` and a query line `ℓ : y = a x + c` not parallel to any line in `L` and meeting
`L` at pairwise distinct `x`-coordinates, the total number of zone-bounding edge incidences
`(σ, r)` (pairs of a zone cell `C(σ)` of `ℓ` in `A(L)` and a line `L[r]` bounding `C(σ)`) is at
most `6 * L.length`. -/
theorem zone_theorem (L : List (ℝ × ℝ)) (ℓ : ℝ × ℝ)
    (hnonpar : ∀ l ∈ L, l.1 ≠ ℓ.1)
    (hdist : ∀ (i j : Fin L.length), i ≠ j →
      (ℓ.2 - L[i].2) / (L[i].1 - ℓ.1) ≠ (ℓ.2 - L[j].2) / (L[j].1 - ℓ.1)) :
    (Finset.univ.filter (fun p : (Fin L.length → Bool) × Fin L.length ↦
      decProp (CellInZone L ℓ p.1 ∧ LineBoundsCell L p.1 p.2))).card ≤ 6 * L.length := by
  -- For each `i : Fin L.length`, compute its sheared representation `(α_i, β_i)` where
  -- `x = α_i * y' + β_i` with `y' = y - affEval ℓ x`, `α_i = 1 / (m_i - a)`,
  -- `β_i = (c - q_i) / (m_i - a)`.
  let xInt : Fin L.length → ℝ := fun i ↦ (ℓ.2 - L[i].2) / (L[i].1 - ℓ.1)
  have hxInt_inj : Function.Injective xInt := by
    intro i j h; by_contra hne; exact hdist i j hne h
  -- Sort `Fin L.length` strictly by `xInt` via `List.mergeSort`.
  let idxs : List (Fin L.length) :=
    (List.finRange L.length).mergeSort (fun i j ↦ decProp (xInt i ≤ xInt j))
  have hidxs_perm : idxs.Perm (List.finRange L.length) := List.mergeSort_perm _ _
  have hidxs_len : idxs.length = L.length := by rw [hidxs_perm.length_eq, List.length_finRange]
  have hidxs_nd : idxs.Nodup := hidxs_perm.nodup_iff.mpr (List.nodup_finRange L.length)
  have hidxs_sorted_le : idxs.Pairwise (fun i j ↦ xInt i ≤ xInt j) := by
    have hpw := List.pairwise_mergeSort (le := fun i j : Fin L.length ↦ decProp (xInt i ≤ xInt j))
      (fun a b c hab hbc ↦
        (decProp_eq_true _).mpr
          (le_trans ((decProp_eq_true _).mp hab) ((decProp_eq_true _).mp hbc)))
      (fun a b ↦ by
        rcases le_total (xInt a) (xInt b) with h | h
        · exact Bool.or_eq_true_iff.mpr (Or.inl ((decProp_eq_true _).mpr h))
        · exact Bool.or_eq_true_iff.mpr (Or.inr ((decProp_eq_true _).mpr h)))
      (List.finRange L.length)
    exact hpw.imp (fun h ↦ (decProp_eq_true _).mp h)
  have hidxs_sorted : idxs.Pairwise (fun i j ↦ xInt i < xInt j) := by
    have h1 := List.pairwise_and_iff.mpr ⟨hidxs_sorted_le, List.nodup_iff_pairwise_ne.mp hidxs_nd⟩
    exact h1.imp (fun {i j} ⟨hle, hne⟩ ↦ lt_of_le_of_ne hle (fun h ↦ hne (hxInt_inj h)))
  let shear : Fin L.length → ℝ × ℝ := fun i ↦ (1 / (L[i].1 - ℓ.1), xInt i)
  let Ls : List (ℝ × ℝ) := idxs.map shear
  have hLs_len : Ls.length = L.length := by rw [List.length_map, hidxs_len]
  have hLs_sorted : Ls.Pairwise (fun u v ↦ u.2 < v.2) := by
    rw [List.pairwise_map]; exact hidxs_sorted
  -- Position `pos i : ℕ` of `i` in `idxs` (a bijection `Fin L.length ≃ Fin Ls.length`).
  have hmem_idxs : ∀ i : Fin L.length, i ∈ idxs := fun i ↦
    hidxs_perm.mem_iff.mpr (List.mem_finRange i)
  let pos : Fin L.length → ℕ := fun i ↦ idxs.idxOf i
  have hpos_lt : ∀ i : Fin L.length, pos i < L.length := fun i ↦ by
    dsimp only [pos]; have := List.idxOf_lt_length_iff.mpr (hmem_idxs i); omega
  have hidxs_pos : ∀ i : Fin L.length, idxs[pos i]'(by rw [hidxs_len]; exact hpos_lt i) = i :=
    fun i ↦ List.getElem_idxOf (by rw [hidxs_len]; exact hpos_lt i)
  have hpos_inj : Function.Injective pos := fun i j h ↦ by
    have h1 := hidxs_pos i; have h2 := hidxs_pos j
    rw [← h1, ← h2]; congr 1
  -- Fundamental algebraic bridge between `affEval L[i]` and `xAt (shear i)`:
  -- `(p.2 - affEval L[i] p.1)` vs `(xAt (shear i) (p.2 - affEval ℓ p.1) - p.1)`!
  have hshear_id : ∀ (i : Fin L.length) (x y : ℝ),
      let y' := y - affEval ℓ x
      (L[i].1 - ℓ.1) * (x - xAt (shear i) y') = affEval L[i] x - y := by
    intro i x y y'
    have hne : L[i].1 - ℓ.1 ≠ 0 := sub_ne_zero.mpr (hnonpar L[i] (List.getElem_mem i.2))
    dsimp only [y', xAt, shear, xInt]
    simp only [affEval_eq_mul_add, affEval_eq_mul_add]
    field_simp [hne]; ring
  -- For any cell `σ` in the zone of `ℓ`, define its zone index `k(σ) : ℕ`:
  -- the number of indices `i` with `xInt i < x` for any witness `(x, affEval ℓ x) ∈ C(σ)`.
  -- Equivalently, `∀ u < k, xInt idxs[u] < x` and `∀ u ≥ k, x < xInt idxs[u]`!
  have hzone_idx : ∀ (σ : Fin L.length → Bool), CellInZone L ℓ σ →
      ∃ k ≤ L.length,
        (∀ (u : ℕ) (hu : u < L.length),
          let i := idxs[u]'(by omega)
          if u < k then (if σ i then L[i].1 < ℓ.1 else ℓ.1 < L[i].1)
          else (if σ i then ℓ.1 < L[i].1 else L[i].1 < ℓ.1)) := by
    intro σ ⟨x, hx⟩
    have hneq_x : ∀ (u : ℕ) (hu : u < L.length), xInt (idxs[u]'(by omega)) ≠ x := by
      intro u hu heq
      set i := idxs[u]'(by omega)
      have hhi := hx i
      have hid := hshear_id i x (affEval ℓ x)
      simp only [sub_self, xAt, mul_zero, zero_add, shear] at hid
      have h0 : affEval L[i] x - affEval ℓ x = 0 := by
        rw [← hid, heq, sub_self, mul_zero]
      cases hσ : σ i <;> simp only [hσ, Bool.false_eq_true, ↓reduceIte] at hhi <;> linarith
    have hmono : ∀ u v (hu : u < L.length) (hv : v < L.length), u < v →
        xInt (idxs[u]'(by omega)) < xInt (idxs[v]'(by omega)) := by
      intro u v hu hv huv
      exact List.pairwise_iff_getElem.mp hidxs_sorted u v (by omega) (by omega) huv
    -- Take `k` = smallest `u ≤ L.length` such that `∀ v, u ≤ v → v < L.length → x < xInt idxs[v]`!
    have hex_k : ∃ k ≤ L.length,
        (∀ u (hu : u < L.length), u < k → xInt (idxs[u]'(by omega)) < x) ∧
        (∀ u (hu : u < L.length), k ≤ u → x < xInt (idxs[u]'(by omega))) := by
      by_cases hall : ∃ u, ∃ hu : u < L.length, x < xInt (idxs[u]'(by omega))
      · classical
        let k := Nat.find hall
        have hk_spec := Nat.find_spec hall
        obtain ⟨hk_lt, hxk⟩ := hk_spec
        refine ⟨k, le_of_lt hk_lt, ?_, ?_⟩
        · intro u hu huk
          have hnot : ¬ (∃ h : u < L.length, x < xInt (idxs[u]'(by omega))) :=
            Nat.find_min hall huk
          push Not at hnot
          exact lt_of_le_of_ne (hnot hu) (hneq_x u hu)
        · intro u hu hku
          rcases eq_or_lt_of_le hku with rfl | hlt
          · exact hxk
          · exact lt_trans hxk (hmono k u hk_lt hu hlt)
      · push Not at hall
        refine ⟨L.length, le_rfl, fun u hu _ ↦ lt_of_le_of_ne (hall u hu) (hneq_x u hu),
          fun u hu hge ↦ by omega⟩
    obtain ⟨k, hk_le, hlt_x, hgt_x⟩ := hex_k
    refine ⟨k, hk_le, fun u hu ↦ ?_⟩
    set i := idxs[u]'(by omega)
    have hhi := hx i
    have hid := hshear_id i x (affEval ℓ x)
    simp only [sub_self, xAt, mul_zero, zero_add, shear] at hid
    by_cases huk : u < k
    · simp only [huk, ↓reduceIte]
      have hpos : 0 < x - xInt i := sub_pos.mpr (hlt_x u hu huk)
      cases hσ : σ i <;> simp only [hσ, Bool.false_eq_true, ↓reduceIte] at hhi ⊢
      · by_contra hle; push Not at hle
        have := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (le_of_lt hpos)
        linarith
      · by_contra hle; push Not at hle
        have := mul_nonneg (sub_nonneg.mpr hle) (le_of_lt hpos)
        linarith
    · simp only [huk, ↓reduceIte]
      have hneg : x - xInt i < 0 := sub_neg.mpr (hgt_x u hu (by omega))
      cases hσ : σ i <;> simp only [hσ, Bool.false_eq_true, ↓reduceIte] at hhi ⊢
      · by_contra hle; push Not at hle
        have := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hle) (le_of_lt hneg)
        linarith
      · by_contra hle; push Not at hle
        have := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hle) (le_of_lt hneg)
        linarith
  -- Key consequence: `σ` is UNIQUELY determined by `k` (via `hzone_idx`)!
  let σOf (k : ℕ) : Fin L.length → Bool :=
    fun i ↦ decProp (if pos i < k then L[i].1 < ℓ.1 else ℓ.1 < L[i].1)
  have hσ_eq : ∀ (σ : Fin L.length → Bool) (k : ℕ), k ≤ L.length →
      (∀ (u : ℕ) (hu : u < L.length),
        let i := idxs[u]'(by omega)
        if u < k then (if σ i then L[i].1 < ℓ.1 else ℓ.1 < L[i].1)
        else (if σ i then ℓ.1 < L[i].1 else L[i].1 < ℓ.1)) →
      σ = σOf k := by
    intro σ k _ hk
    funext i
    have h1 := hk (pos i) (hpos_lt i)
    simp only [hidxs_pos i] at h1
    dsimp only [σOf]
    by_cases hp : pos i < k <;> simp only [hp, ↓reduceIte] at h1 ⊢
    · cases hσ : σ i <;> simp only [hσ, Bool.false_eq_true, ↓reduceIte] at h1
      · exact ((decProp_eq_false _).mpr (not_lt.mpr (le_of_lt h1))).symm
      · exact ((decProp_eq_true _).mpr h1).symm
    · cases hσ : σ i <;> simp only [hσ, Bool.false_eq_true, ↓reduceIte] at h1
      · exact ((decProp_eq_false _).mpr (not_lt.mpr (le_of_lt h1))).symm
      · exact ((decProp_eq_true _).mpr h1).symm
  -- Now map every valid `(σ, r)` to `(k, pos r) ∈ leftZoneEdges Ls ∪ rightZoneEdges Ls`!
  let S := Finset.univ.filter (fun p : (Fin L.length → Bool) × Fin L.length ↦
    decProp (CellInZone L ℓ p.1 ∧ LineBoundsCell L p.1 p.2))
  have hmap_valid : ∀ p ∈ S, ∃ k ≤ L.length, p.1 = σOf k ∧
      ((k, pos p.2) ∈ leftZoneEdges Ls ∨ (k, pos p.2) ∈ rightZoneEdges Ls) := by
    intro ⟨σ, r⟩ hp
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, decProp_eq_true] at hp
    obtain ⟨hzone, ⟨x, hbd⟩⟩ := hp
    obtain ⟨k, hk_le, hk_sign⟩ := hzone_idx σ hzone
    have hσ : σ = σOf k := hσ_eq σ k hk_le hk_sign
    refine ⟨k, hk_le, hσ, ?_⟩
    set y' := affEval L[r] x - affEval ℓ x
    have hx_eq : x = xAt (shear r) y' := by
      have hid := hshear_id r x (affEval L[r] x)
      have hne : L[r].1 - ℓ.1 ≠ 0 := sub_ne_zero.mpr (hnonpar L[r] (List.getElem_mem r.2))
      have h0 : (L[r].1 - ℓ.1) * (x - xAt (shear r) y') = 0 := by
        dsimp only [y']; rw [hid]; ring
      linarith [(mul_eq_zero.mp h0).resolve_left hne]
    -- Check strict sheared inequalities for EVERY `u < L.length` with `u ≠ pos r`:
    have hineq : ∀ (u : ℕ) (hu : u < L.length), u ≠ pos r →
        if u < k then xAt (Ls[u]'(by rw [hLs_len]; exact hu)) y' < xAt (Ls[pos r]'(by
          rw [hLs_len]; exact hpos_lt r)) y'
        else xAt (Ls[pos r]'(by rw [hLs_len]; exact hpos_lt r)) y' <
          xAt (Ls[u]'(by rw [hLs_len]; exact hu)) y' := by
      intro u hu hune
      set i := idxs[u]'(by omega)
      have hir : i ≠ r := fun h ↦ hune (by
        have h1 : pos i = pos r := congrArg pos h
        have h2 : pos i = u :=
          (List.Nodup.getElem_inj_iff hidxs_nd).mp (hidxs_pos i)
        omega)
      have hLs_u : Ls[u]'(by rw [hLs_len]; exact hu) = shear i := by simp [Ls, i]
      have hLs_r : Ls[pos r]'(by rw [hLs_len]; exact hpos_lt r) = shear r := by
        simp [Ls, hidxs_pos r]
      rw [hLs_u, hLs_r, ← hx_eq]
      have hid := hshear_id i x (affEval L[r] x)
      have hbi := hbd i hir
      have hsi := hk_sign u hu
      dsimp only [i] at hbi hsi ⊢
      by_cases huk : u < k <;> simp only [huk, ↓reduceIte] at hsi ⊢
      · cases hσi : σ idxs[u] <;> simp only [hσi, Bool.false_eq_true, ↓reduceIte] at hbi hsi
        · by_contra hle; push Not at hle
          have := mul_nonpos_of_nonneg_of_nonpos (le_of_lt (sub_pos.mpr hsi)) (sub_nonpos.mpr hle)
          linarith
        · by_contra hle; push Not at hle
          have := mul_nonneg_of_nonpos_of_nonpos (le_of_lt (sub_neg.mpr hsi)) (sub_nonpos.mpr hle)
          linarith
      · cases hσi : σ idxs[u] <;> simp only [hσi, Bool.false_eq_true, ↓reduceIte] at hbi hsi
        · by_contra hle; push Not at hle
          have := mul_nonpos_of_nonpos_of_nonneg (le_of_lt (sub_neg.mpr hsi)) (sub_nonneg.mpr hle)
          linarith
        · by_contra hle; push Not at hle
          have := mul_nonneg (le_of_lt (sub_pos.mpr hsi)) (sub_nonneg.mpr hle)
          linarith
    by_cases hpr : pos r < k
    · left
      simp only [leftZoneEdges, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
        decProp_eq_true, hLs_len]
      refine ⟨⟨by omega, hpos_lt r⟩, by rw [hLs_len]; exact hpos_lt r, hpr, by omega, y',
        ?_, ?_⟩
      · intro u hu huk hune
        have h := hineq u (by omega) hune
        simp only [huk, ↓reduceIte] at h; exact h
      · intro v hv hkv
        have h := hineq v (by omega) (by omega)
        have hnot : ¬ v < k := by omega
        simp only [hnot, ↓reduceIte] at h; exact h
    · right
      simp only [rightZoneEdges, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
        decProp_eq_true, hLs_len]
      refine ⟨⟨by omega, hpos_lt r⟩, by rw [hLs_len]; exact hpos_lt r, by omega, y',
        ?_, ?_⟩
      · intro u hu huk
        have h := hineq u (by omega) (by omega)
        simp only [huk, ↓reduceIte] at h; exact h
      · intro v hv hkv hvne
        have h := hineq v (by omega) hvne
        have hnot : ¬ v < k := by omega
        simp only [hnot, ↓reduceIte] at h; exact h
  -- Inject `S` directly into `leftZoneEdges Ls ∪ rightZoneEdges Ls`!
  classical
  have hS_le : S.card ≤ (leftZoneEdges Ls ∪ rightZoneEdges Ls).card := by
    let g : (Fin L.length → Bool) × Fin L.length → ℕ × ℕ :=
      fun p ↦ if h : p ∈ S then (Classical.choose (hmap_valid p h), pos p.2) else (0, 0)
    apply Finset.card_le_card_of_injOn g
    · intro p hp
      simp only [Finset.mem_coe] at hp ⊢
      dsimp only [g]; simp only [hp, ↓reduceDIte]
      have hspec := Classical.choose_spec (hmap_valid p hp)
      exact Finset.mem_union.mpr hspec.2.2
    · intro p hp q hq hpq
      simp only [Finset.mem_coe] at hp hq
      dsimp only [g] at hpq
      simp only [hp, hq, ↓reduceDIte] at hpq
      have hp_sp := Classical.choose_spec (hmap_valid p hp)
      have hq_sp := Classical.choose_spec (hmap_valid q hq)
      have hk_eq : Classical.choose (hmap_valid p hp) = Classical.choose (hmap_valid q hq) :=
        congrArg Prod.fst hpq
      have hr_eq : p.2 = q.2 := hpos_inj (congrArg Prod.snd hpq)
      exact Prod.ext (hp_sp.2.1.trans (hk_eq ▸ hq_sp.2.1.symm)) hr_eq
  have hL_le := card_leftZoneEdges_le Ls hLs_sorted
  have hR_le := card_rightZoneEdges_le Ls hLs_sorted
  have hu := Finset.card_union_le (leftZoneEdges Ls) (rightZoneEdges Ls)
  rw [hLs_len] at hL_le hR_le
  exact le_trans hS_le (le_trans hu (by omega))

end Papers.arxiv_2401_02897
