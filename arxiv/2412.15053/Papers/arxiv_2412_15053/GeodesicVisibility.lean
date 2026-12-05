module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Biniaz, Anil Maheshwari, Joseph S. B.
   Mitchell, Saeed Odak, Valentin Polishchuk, Thomas Shermer, "Contiguous Boundary Guarding",
   arXiv:2412.15053, https://arxiv.org/abs/2412.15053. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_15053.JordanCorner

import Mathlib.Analysis.Convex.Segment
import Mathlib.Data.List.Chain
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Topology.JordanCurve.Path

/-!
# Geodesic convexity and path-connectedness of covering regions

Constructs a canonical shortest visibility path `γ : Path p q` in `polyRegion poly` between any
two points `p, q ∈ polyRegion poly`, shows it is simple and shortcut-free via triangle pulling and
Jordan corners, and proves via Jordan-curve ray shooting that `γ` remains inside `V(P, y)` for
every `y ∈ polyRegion poly` seeing both `p` and `q`. Consequently, every covering region
`coveringRegion poly S` is path-connected.

## Main results

* `Papers.arxiv_2412_15053.exists_geodesic_path_in_visibility`
* `Papers.arxiv_2412_15053.isPathConnected_coveringRegion`
-/

public section

namespace Papers.arxiv_2412_15053

open Set Topology

/-- Extracts a shortest, minimal-vertex-count, duplicate-free visibility chain `L` between `p` and
`q` with no collinear triples and no open triangle corner inside `polyRegion poly`. -/
private theorem exists_shortest_visChain {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {poly : Polygon ℂ n} (hs : poly.IsSimple ℝ) (hccw : IsCCW poly)
    {p q : ℂ} (hp : p ∈ polyRegion poly) (hq : q ∈ polyRegion poly)
    (hpq : p ≠ q) :
    ∃ L : List ℂ, L.Nodup ∧ 2 ≤ L.length ∧ L.head? = some p ∧ L.getLast? = some q ∧
      L.IsChain (Sees poly) ∧
      (∀ (j : ℕ) (hj : j + 2 < L.length),
        orient (L[j]'(by omega)) (L[j + 1]'(by omega)) (L[j + 2]'hj) ≠ 0) ∧
      (∀ (j : ℕ) (hj : j + 2 < L.length),
        ¬ ∃ ε > 0, Metric.ball (L[j + 1]'(by omega)) ε ∩
          interior (convexHull ℝ ({L[j]'(by omega), L[j + 1]'(by omega), L[j + 2]'hj} : Set ℂ)) ⊆
          polyRegion poly) := by
  -- Finite vertex pool `W = {p, q} ∪ range poly` and finite set of `Nodup` visibility paths.
  classical
  let W : Finset ℂ := insert p (insert q (Finset.univ.image poly))
  let Valid : List ℂ → Prop := fun L =>
    L.Nodup ∧ (∀ x ∈ L, x ∈ W) ∧ L.head? = some p ∧ L.getLast? = some q ∧ L.IsChain (Sees poly)
  -- Build a `Finset (List ℂ)` containing every `Valid` list (`L.length ≤ W.card`).
  have hfin_lists : ∀ k : ℕ, ∃ S : Finset (List ℂ),
      ∀ L : List ℂ, L.length ≤ k → (∀ x ∈ L, x ∈ W) → L ∈ S := by
    intro k
    induction k with
    | zero =>
      exact ⟨{[]}, fun L hlen _ => Finset.mem_singleton.mpr
        (List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen))⟩
    | succ k ih =>
      obtain ⟨S, hS⟩ := ih
      refine ⟨S ∪ (W ×ˢ S).image (fun pair => pair.1 :: pair.2), fun L hlen hmem => ?_⟩
      cases L with
      | nil => exact Finset.mem_union_left _ (hS [] (by simp) (by simp))
      | cons x xs =>
        apply Finset.mem_union_right
        refine Finset.mem_image.mpr ⟨(x, xs), Finset.mem_product.mpr ⟨hmem x (by simp),
          hS xs (by simp at hlen; omega) fun y hy => hmem y (by simp [hy])⟩, rfl⟩
  obtain ⟨AllL, hAllL⟩ := hfin_lists W.card
  let ValidFin : Finset (List ℂ) := AllL.filter Valid
  have hValid_mem : ∀ L : List ℂ, Valid L → L ∈ ValidFin := fun L hL => by
    refine Finset.mem_filter.mpr ⟨hAllL L ?_ hL.2.1, hL⟩
    have hsub : L.toFinset ⊆ W := fun x hx => hL.2.1 x (List.mem_toFinset.mp hx)
    have hcard := Finset.card_le_card hsub
    rwa [List.toFinset_card_of_nodup hL.1] at hcard
  have hValidFin_ne : ValidFin.Nonempty := by
    obtain ⟨L₀, hnd, hW₀, hhd, hlast, hch⟩ := exists_visPath_in_vertices hn hs hccw hp hq
    refine ⟨L₀, hValid_mem L₀ ⟨hnd, fun x hx => ?_, hhd, hlast, hch⟩⟩
    rcases hW₀ x hx with rfl | rfl | ⟨i, rfl⟩
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    · exact Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  -- Pick `L*` minimizing `pathLength`, and among minimizers, minimizing `L.length`.
  obtain ⟨L_min0, hL_min0, hmin_len⟩ := ValidFin.exists_min_image pathLength hValidFin_ne
  let MinLenFin : Finset (List ℂ) := ValidFin.filter fun L => pathLength L = pathLength L_min0
  have hMinLen_ne : MinLenFin.Nonempty := ⟨L_min0, Finset.mem_filter.mpr ⟨hL_min0, rfl⟩⟩
  obtain ⟨L, hL_Min, hL_card_min⟩ := MinLenFin.exists_min_image List.length hMinLen_ne
  have hL_Valid : Valid L := (Finset.mem_filter.mp (Finset.mem_filter.mp hL_Min).1).2
  have hL_opt : ∀ L' : List ℂ, Valid L' → pathLength L ≤ pathLength L' := fun L' hL' => by
    rw [(Finset.mem_filter.mp hL_Min).2]
    exact hmin_len L' (hValid_mem L' hL')
  have hL_tie : ∀ L' : List ℂ, Valid L' → pathLength L' = pathLength L → L.length ≤ L'.length :=
    fun L' hL' heq => hL_card_min L' (Finset.mem_filter.mpr ⟨hValid_mem L' hL',
      heq.trans (Finset.mem_filter.mp hL_Min).2⟩)
  -- Helper: loop-erasure of any chain in `W` from `p` to `q` produces a `Valid` list with `≤
  -- pathLength`
  -- and `≤ length`.
  have hloop_erase : ∀ (M : List ℂ),
      (∀ x ∈ M, x ∈ W) → M.head? = some p → M.getLast? = some q → M.IsChain (Sees poly) →
      ∃ M' : List ℂ, Valid M' ∧ pathLength M' ≤ pathLength M ∧ M'.length ≤ M.length := by
    have hrec : ∀ k : ℕ, ∀ M : List ℂ, M.length ≤ k →
        (∀ x ∈ M, x ∈ W) → M.head? = some p → M.getLast? = some q → M.IsChain (Sees poly) →
        ∃ M' : List ℂ, Valid M' ∧ pathLength M' ≤ pathLength M ∧ M'.length ≤ M.length := by
      intro k
      induction k with
      | zero =>
        intro M hlen _ hhd _ _
        have : M = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
        simp [this] at hhd
      | succ k ih =>
        intro M hlen hMW hhd hlast hch
        by_cases hnd : M.Nodup
        · exact ⟨M, ⟨hnd, hMW, hhd, hlast, hch⟩, le_rfl, le_rfl⟩
        · have hex : ∃ (a : ℂ) (l₁ l₂ l₃ : List ℂ), M = l₁ ++ a :: l₂ ++ a :: l₃ := by
            clear hMW hhd hlast hch hlen
            induction M with
            | nil => exact absurd List.nodup_nil hnd
            | cons x xs ihxs =>
              rw [List.nodup_cons] at hnd
              by_cases hx : x ∈ xs
              · obtain ⟨l₂, l₃, rfl⟩ := List.append_of_mem hx
                exact ⟨x, [], l₂, l₃, by simp⟩
              · push Not at hnd
                obtain ⟨a, l₁, l₂, l₃, rfl⟩ := ihxs (hnd hx)
                exact ⟨a, x :: l₁, l₂, l₃, by simp⟩
          obtain ⟨a, l₁, l₂, l₃, rfl⟩ := hex
          set M₁ := l₁ ++ a :: l₃
          have hpl_nn : ∀ xs : List ℂ, 0 ≤ pathLength xs := fun xs => by
            induction xs with
            | nil => simp
            | cons x xs ihx =>
              cases xs with
              | nil => simp
              | cons y ys => rw [pathLength_cons_cons]; exact add_nonneg (norm_nonneg _) ihx
          have hpl_split : ∀ (u : ℂ) (xs ys : List ℂ),
              pathLength (xs ++ u :: ys) = pathLength (xs ++ [u]) + pathLength (u :: ys) := by
            intro u xs ys
            induction xs with
            | nil => simp
            | cons x xs ihx =>
              cases xs with
              | nil => simp
              | cons y ys' =>
                simp only [List.cons_append, pathLength_cons_cons] at ihx ⊢
                rw [ihx, add_assoc]
          have hpl_le : pathLength M₁ ≤ pathLength (l₁ ++ a :: l₂ ++ a :: l₃) := by
            have h1 : pathLength M₁ = pathLength (l₁ ++ [a]) + pathLength (a :: l₃) :=
              hpl_split a l₁ l₃
            have h2 : pathLength (l₁ ++ a :: l₂ ++ a :: l₃) =
                pathLength (l₁ ++ [a]) + pathLength (a :: l₂ ++ [a]) + pathLength (a :: l₃) := by
              rw [show l₁ ++ a :: l₂ ++ a :: l₃ = l₁ ++ a :: (l₂ ++ a :: l₃) by simp,
                hpl_split a l₁ (l₂ ++ a :: l₃)]
              have h3 : pathLength (a :: (l₂ ++ a :: l₃)) =
                  pathLength (a :: l₂ ++ [a]) + pathLength (a :: l₃) := by
                simpa using hpl_split a (a :: l₂) l₃
              rw [h3]; ring
            linarith [hpl_nn (a :: l₂ ++ [a])]
          have hlen_lt : M₁.length ≤ k := by
            have : (l₁ ++ a :: l₂ ++ a :: l₃).length = l₁.length + l₂.length + l₃.length + 2 := by
              simp; omega
            have : M₁.length = l₁.length + l₃.length + 1 := by simp [M₁]; omega
            omega
          have hMW' : ∀ x ∈ M₁, x ∈ W := fun x hx => hMW x (by
            simp only [M₁, List.mem_append, List.mem_cons] at hx ⊢
            rcases hx with h | rfl | h
            · exact Or.inl (Or.inl h)
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr h))
          have hhd' : M₁.head? = some p := by
            cases l₁ with
            | nil => simpa [M₁] using hhd
            | cons x xs => simpa [M₁] using hhd
          have hlast' : M₁.getLast? = some q := by
            have h1 : (l₁ ++ a :: l₂ ++ a :: l₃).getLast? = (a :: l₃).getLast? := by
              rw [show l₁ ++ a :: l₂ ++ a :: l₃ = (l₁ ++ a :: l₂) ++ (a :: l₃) by simp,
                List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
            have h2 : M₁.getLast? = (a :: l₃).getLast? :=
              List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)
            rw [h2, ← h1]; exact hlast
          have hch' : M₁.IsChain (Sees poly) := by
            have hch1 : (l₁ ++ [a]).IsChain (Sees poly) := hch.prefix ⟨l₂ ++ a :: l₃, by simp⟩
            have hch2 : (a :: l₃).IsChain (Sees poly) := hch.infix ⟨l₁ ++ a :: l₂, [], by simp⟩
            cases l₃ with
            | nil => simpa [M₁] using hch1
            | cons b bs =>
              have heq : M₁ = (l₁ ++ [a]) ++ (b :: bs) := by simp [M₁]
              rw [heq]
              refine hch1.append hch2.tail fun x hx y hy => ?_
              have hx' : x = a := by simpa [eq_comm] using hx
              have hy' : y = b := by simpa [eq_comm] using hy
              rw [hx', hy']; exact List.IsChain.rel hch2
          obtain ⟨M', hM'V, hM'pl, hM'len⟩ := ih M₁ hlen_lt hMW' hhd' hlast' hch'
          exact ⟨M', hM'V, hM'pl.trans hpl_le, hM'len.trans (by simp [M₁]; omega)⟩
    exact fun M => hrec M.length M le_rfl
  -- Basic facts about `L`: `L.length ≥ 3` (since `¬ Sees poly p q`), no collinear triples, no
  -- corner in `P`.
  have hL_ge2 : 2 ≤ L.length := by
    cases L with
    | nil => exact absurd hL_Valid.2.2.1 (by simp)
    | cons x xs =>
      cases xs with
      | nil =>
        have h1 : x = p := by simpa using hL_Valid.2.2.1
        have h2 : x = q := by simpa using hL_Valid.2.2.2.1
        exact absurd (h1.symm.trans h2) hpq
      | cons y ys => simp
  have hL_chain_idx : ∀ (j : ℕ) (hj : j + 1 < L.length), Sees poly (L[j]'(by omega)) (L[j +
    1]'hj) :=
    fun j hj => (List.isChain_iff_getElem.mp hL_Valid.2.2.2.2) j hj
  -- Property (a): No three consecutive vertices of `L` are collinear.
  have hL_noncol : ∀ (j : ℕ) (hj : j + 2 < L.length),
      orient (L[j]'(by omega)) (L[j + 1]'(by omega)) (L[j + 2]'hj) ≠ 0 := by
    intro j hj hcol
    -- Split `L = l₁ ++ u :: v :: w :: l₂` at index `j`.
    set u := L[j]'(by omega)
    set v := L[j + 1]'(by omega)
    set w := L[j + 2]'hj
    have hsplit : L = L.take j ++ u :: v :: w :: L.drop (j + 3) := by
      have h1 : L = L.take j ++ L.drop j := (List.take_append_drop j L).symm
      have h2 : L.drop j = u :: v :: w :: L.drop (j + 3) := by
        rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega),
          List.drop_eq_getElem_cons (by omega)]
      rw [← h2]; exact h1
    have huv : Sees poly u v := hL_chain_idx j (by omega)
    have hvw : Sees poly v w := hL_chain_idx (j + 1) hj
    have huv_ne : u ≠ v := fun h => by
      have := hL_Valid.1
      rw [List.nodup_iff_injective_getElem] at this
      have hfin := congrArg Fin.val (this (a₁ := ⟨j, by omega⟩) (a₂ := ⟨j + 1, by omega⟩) h)
      dsimp at hfin; omega
    -- Since `u, v, w` are collinear, `[u, w] ⊆ [u, v] ∪ [v, w] ⊆ polyRegion poly`, so `Sees poly u
    -- w`!
    have huw : Sees poly u w := by
      have hpar : ∃ lam : ℝ, w - u = lam • (v - u) := by
        simp only [orient_eq_cross, cross_eq_re_im] at hcol
        by_cases hre : (v - u).re ≠ 0
        · refine ⟨(w - u).re / (v - u).re, Complex.ext ?_ ?_⟩
          · simp only [Complex.smul_re, smul_eq_mul]; exact (div_mul_cancel₀ _ hre).symm
          · simp only [Complex.smul_im, smul_eq_mul]; field_simp [hre]; linarith
        · push Not at hre
          have him : (v - u).im ≠ 0 := fun h => sub_ne_zero.mpr huv_ne.symm (Complex.ext hre h)
          refine ⟨(w - u).im / (v - u).im, Complex.ext ?_ ?_⟩
          · simp only [Complex.smul_re, smul_eq_mul, hre, mul_zero]
            rw [hre, zero_mul, zero_sub, neg_eq_zero] at hcol
            exact (mul_eq_zero.mp hcol).resolve_left him
          · simp only [Complex.smul_im, smul_eq_mul]; exact (div_mul_cancel₀ _ him).symm
      obtain ⟨lam, hlam⟩ := hpar
      have hwu : w = u + lam • (v - u) := by rw [← hlam]; abel
      rw [sees_iff]; intro z hz
      rw [segment_eq_image'] at hz; obtain ⟨s, hsI, rfl⟩ := hz
      dsimp only; rw [hwu, add_sub_cancel_left, smul_smul]
      by_cases h1 : 0 ≤ s * lam ∧ s * lam ≤ 1
      · exact huv.segment_subset (segment_eq_image' ℝ u v ▸ ⟨s * lam, h1, rfl⟩)
      · refine hvw.segment_subset ?_
        rw [hwu]
        by_cases hlam1 : 1 ≤ lam
        · have hgt1 : 1 < s * lam := by
            by_contra hle; exact h1 ⟨mul_nonneg hsI.1 (by linarith), not_lt.mp hle⟩
          have hden : 0 < lam - 1 := by
            by_contra hle; push Not at hle
            have : s * lam ≤ 1 := by nlinarith [hsI.2]
            linarith
          rw [segment_eq_image']
          refine ⟨(s * lam - 1) / (lam - 1), ⟨div_nonneg (by linarith) hden.le,
            (div_le_one hden).mpr (by nlinarith [hsI.2])⟩, ?_⟩
          dsimp only
          have : u + lam • (v - u) - v = (lam - 1) • (v - u) := by module
          rw [this, smul_smul, div_mul_cancel₀ _ hden.ne']; module
        · have hlam0 : lam < 0 := by
            by_contra hnn; push Not at hnn
            exact h1 ⟨mul_nonneg hsI.1 hnn, by nlinarith [hsI.1, hsI.2]⟩
          have hden : 0 < 1 - lam := by linarith
          rw [segment_eq_image']
          refine ⟨(1 - s * lam) / (1 - lam), ⟨div_nonneg (by nlinarith [hsI.1]) hden.le,
            (div_le_one hden).mpr (by nlinarith [hsI.1, hsI.2])⟩, ?_⟩
          dsimp only
          have : u + lam • (v - u) - v = (-(1 - lam)) • (v - u) := by module
          rw [this, smul_smul, mul_neg, div_mul_cancel₀ _ hden.ne']; module
    -- Delete `v` to get a strictly shorter-length (and `≤ pathLength`) valid path `L'`.
    set L' := L.take j ++ u :: w :: L.drop (j + 3)
    have hL'W : ∀ x ∈ L', x ∈ W := fun x hx => hL_Valid.2.1 x (by
      rw [hsplit]; simp only [L', List.mem_append, List.mem_cons] at hx ⊢
      rcases hx with h | rfl | rfl | h
      · exact Or.inl h
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h))))
    have hL'hd : L'.head? = some p := by
      have h1 := hL_Valid.2.2.1; rw [hsplit] at h1
      cases htk : L.take j with
      | nil => simpa [L', htk] using h1
      | cons a as => simpa [L', htk] using h1
    have hL'last : L'.getLast? = some q := by
      have h1 := hL_Valid.2.2.2.1; rw [hsplit] at h1
      have h2 : (L.take j ++ u :: v :: w :: L.drop (j + 3)).getLast? =
          (w :: L.drop (j + 3)).getLast? := by
        rw [show L.take j ++ u :: v :: w :: L.drop (j + 3) =
          (L.take j ++ [u, v]) ++ (w :: L.drop (j + 3)) by simp,
          List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
      have h3 : L'.getLast? = (w :: L.drop (j + 3)).getLast? := by
        rw [show L' = (L.take j ++ [u]) ++ (w :: L.drop (j + 3)) by simp [L'],
          List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
      rw [h3, ← h2]; exact h1
    have hL'ch : L'.IsChain (Sees poly) := by
      have hch := hL_Valid.2.2.2.2; rw [hsplit] at hch
      have hch1 : (L.take j ++ [u]).IsChain (Sees poly) :=
        hch.prefix ⟨v :: w :: L.drop (j + 3), by simp⟩
      have hch2 : (w :: L.drop (j + 3)).IsChain (Sees poly) :=
        hch.infix ⟨L.take j ++ [u, v], [], by simp⟩
      rw [show L' = (L.take j ++ [u]) ++ (w :: L.drop (j + 3)) by simp [L']]
      refine hch1.append hch2 fun x hx y hy => ?_
      have hx' : x = u := by simpa [eq_comm] using hx
      have hy' : y = w := by simpa [eq_comm] using hy
      rw [hx', hy']; exact huw
    have hpl_le : pathLength L' ≤ pathLength L := by
      have h1 : pathLength L = pathLength (L.take j ++ [u]) + ‖v - u‖ +
          (‖w - v‖ + pathLength (w :: L.drop (j + 3))) := by
        conv_lhs => rw [hsplit]
        rw [pathLength_append, pathLength_cons_cons]
      have h2 : pathLength L' = pathLength (L.take j ++ [u]) + ‖w - u‖ +
          pathLength (w :: L.drop (j + 3)) := pathLength_append _ _
      have htri : ‖w - u‖ ≤ ‖v - u‖ + ‖w - v‖ := by
        have h := norm_add_le (w - v) (v - u)
        rw [sub_add_sub_cancel] at h
        linarith
      linarith
    obtain ⟨M', hM'V, hM'pl, hM'len⟩ := hloop_erase L' hL'W hL'hd hL'last hL'ch
    have heq_pl : pathLength M' = pathLength L :=
      le_antisymm (hM'pl.trans hpl_le) (hL_opt M' hM'V)
    have hle_len := hL_tie M' hM'V heq_pl
    have hL'_lt : L'.length < L.length := by
      have h1 : L.length = (L.take j).length + (L.drop (j + 3)).length + 3 := by
        conv_lhs => rw [hsplit]
        simp; omega
      have h2 : L'.length = (L.take j).length + (L.drop (j + 3)).length + 2 := by
        simp [L']; omega
      omega
    omega
  -- Property (b): No consecutive triple `(L[j], L[j+1], L[j+2])` has an open corner in
  -- `polyRegion`.
  have hL_no_corner : ∀ (j : ℕ) (hj : j + 2 < L.length),
      ¬ ∃ ε > 0, Metric.ball (L[j + 1]'(by omega)) ε ∩
        interior (convexHull ℝ ({L[j]'(by omega), L[j + 1]'(by omega), L[j + 2]'hj} : Set ℂ)) ⊆
        polyRegion poly := by
    intro j hj hcorner
    set u := L[j]'(by omega)
    set v := L[j + 1]'(by omega)
    set w := L[j + 2]'hj
    obtain ⟨M, hM, hMch, hMlen⟩ := shortcut_visPath_of_corner_in_polyRegion hs hccw _ u v w
      (hL_chain_idx j (by omega)) (hL_chain_idx (j + 1) hj) (hL_noncol j hj) hcorner le_rfl
    have hsplit : L = L.take j ++ u :: v :: w :: L.drop (j + 3) := by
      have h1 : L = L.take j ++ L.drop j := (List.take_append_drop j L).symm
      have h2 : L.drop j = u :: v :: w :: L.drop (j + 3) := by
        rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega),
          List.drop_eq_getElem_cons (by omega)]
      rw [← h2]; exact h1
    set L' := L.take j ++ (u :: M) ++ (w :: L.drop (j + 3))
    have hL'W : ∀ x ∈ L', x ∈ W := fun x hx => by
      simp only [L', List.mem_append, List.mem_cons] at hx
      rcases hx with (h | rfl | hM') | (rfl | h)
      · exact hL_Valid.2.1 x (List.mem_of_mem_take h)
      · exact hL_Valid.2.1 u (by simp [u])
      · obtain ⟨i, rfl⟩ := hM x hM'
        exact Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
      · exact hL_Valid.2.1 w (by simp [w])
      · exact hL_Valid.2.1 x (List.mem_of_mem_drop h)
    have hL'hd : L'.head? = some p := by
      have h1 := hL_Valid.2.2.1; rw [hsplit] at h1
      cases htk : L.take j with
      | nil => simpa [L', htk] using h1
      | cons a as => simpa [L', htk] using h1
    have hL'last : L'.getLast? = some q := by
      have h1 := hL_Valid.2.2.2.1; rw [hsplit] at h1
      have h2 : (L.take j ++ u :: v :: w :: L.drop (j + 3)).getLast? =
          (w :: L.drop (j + 3)).getLast? := by
        rw [show L.take j ++ u :: v :: w :: L.drop (j + 3) =
          (L.take j ++ [u, v]) ++ (w :: L.drop (j + 3)) by simp,
          List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
      have h3 : L'.getLast? = (w :: L.drop (j + 3)).getLast? :=
        List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)
      rw [h3, ← h2]; exact h1
    have hL'ch : L'.IsChain (Sees poly) := by
      have hch := hL_Valid.2.2.2.2; rw [hsplit] at hch
      have hch1 : (L.take j ++ [u]).IsChain (Sees poly) :=
        hch.prefix ⟨v :: w :: L.drop (j + 3), by simp⟩
      have hch2 : (w :: L.drop (j + 3)).IsChain (Sees poly) :=
        hch.infix ⟨L.take j ++ [u, v], [], by simp⟩
      have hch_mid : (L.take j ++ u :: M ++ [w]).IsChain (Sees poly) := by
        have hMch' : (u :: (M ++ [w])).IsChain (Sees poly) := by
          simpa [List.cons_append] using hMch
        have h1 : (L.take j ++ [u] ++ (M ++ [w])).IsChain (Sees poly) := by
          refine hch1.append hMch'.tail fun x hx y hy => ?_
          have hx' : x = u := by simpa [eq_comm] using hx
          rw [hx']
          cases hmw : M ++ [w] with
          | nil => simp [hmw] at hy
          | cons b bs =>
            rw [hmw] at hMch' hy
            have hy' : y = b := by simpa [eq_comm] using hy
            rw [hy']; exact List.IsChain.rel hMch'
        simpa [List.append_assoc] using h1
      have hlist : L' = (L.take j ++ u :: M ++ [w]) ++ L.drop (j + 3) := by
        simp [L', List.append_assoc]
      rw [hlist]
      cases hdr : L.drop (j + 3) with
      | nil => simpa using hch_mid
      | cons z zs =>
        rw [hdr] at hch2
        refine hch_mid.append hch2.tail fun x hx y hy => ?_
        have hlast_mid : (L.take j ++ u :: M ++ [w]).getLast? = some w := by
          rw [show L.take j ++ u :: M ++ [w] = (L.take j ++ u :: M) ++ [w] by
            simp [List.append_assoc]]
          exact List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)
        rw [hlast_mid] at hx
        have hx' : x = w := by simpa [eq_comm] using hx
        have hy' : y = z := by simpa [eq_comm] using hy
        rw [hx', hy']; exact List.IsChain.rel hch2
    have hpl_split : ∀ (a : ℂ) (xs ys : List ℂ),
        pathLength (xs ++ a :: ys) = pathLength (xs ++ [a]) + pathLength (a :: ys) := by
      intro a xs ys
      induction xs with
      | nil => simp
      | cons x xs ihx =>
        cases xs with
        | nil => simp
        | cons y ys' =>
          simp only [List.cons_append, pathLength_cons_cons] at ihx ⊢
          rw [ihx, add_assoc]
    have hpl_lt : pathLength L' < pathLength L := by
      have h1 : pathLength L = pathLength (L.take j ++ [u]) + ‖v - u‖ + ‖w - v‖ +
          pathLength (w :: L.drop (j + 3)) := by
        conv_lhs => rw [hsplit]
        rw [pathLength_append, pathLength_cons_cons]; ring
      have h2 : pathLength L' = pathLength (L.take j ++ [u]) + pathLength (u :: M ++ [w]) +
          pathLength (w :: L.drop (j + 3)) := by
        have ha : L' = L.take j ++ u :: (M ++ w :: L.drop (j + 3)) := by
          simp [L', List.append_assoc]
        rw [ha, hpl_split u]
        have hb : pathLength (u :: (M ++ w :: L.drop (j + 3))) =
            pathLength (u :: M ++ [w]) + pathLength (w :: L.drop (j + 3)) := by
          simpa using hpl_split w (u :: M) (L.drop (j + 3))
        rw [hb]; ring
      linarith
    obtain ⟨M', hM'V, hM'pl, _⟩ := hloop_erase L' hL'W hL'hd hL'last hL'ch
    linarith [hL_opt M' hM'V]
  exact ⟨L, hL_Valid.1, hL_ge2, hL_Valid.2.2.1, hL_Valid.2.2.2.1, hL_Valid.2.2.2.2,
    hL_noncol, hL_no_corner⟩

/-- A duplicate-free, non-collinear, corner-free visibility chain `L` has an injective
parametrization `polyChainMap L` on `[0, 1]`. -/
private theorem polyChainMap_injOn_of_no_corner {n : ℕ} {poly : Polygon ℂ n}
    {L : List ℂ} (hL_nodup : L.Nodup) (hL_ge2 : 2 ≤ L.length)
    (hL_chain_idx : ∀ (j : ℕ) (hj : j + 1 < L.length), Sees poly (L[j]'(by omega)) (L[j + 1]'hj))
    (hL_noncol : ∀ (j : ℕ) (hj : j + 2 < L.length),
      orient (L[j]'(by omega)) (L[j + 1]'(by omega)) (L[j + 2]'hj) ≠ 0)
    (hL_no_corner : ∀ (j : ℕ) (hj : j + 2 < L.length),
      ¬ ∃ ε > 0, Metric.ball (L[j + 1]'(by omega)) ε ∩
        interior (convexHull ℝ ({L[j]'(by omega), L[j + 1]'(by omega), L[j + 2]'hj} : Set ℂ)) ⊆
        polyRegion poly) :
    InjOn (polyChainMap L) (Icc (0 : ℝ) 1) := by
  have hγ_mem : ∀ u ∈ Icc (0 : ℝ) 1, polyChainMap L u ∈ polyRegion poly := fun u hu => by
    obtain ⟨j, hj, hmem⟩ := polyChainMap_mem_segments hu hL_ge2
    exact (hL_chain_idx j hj).segment_subset hmem
  set m : ℕ := L.length - 1
  have hm_pos : 1 ≤ m := by omega
  have hm_rpos : (0 : ℝ) < (m : ℝ) := by positivity
  have hγ_seg : ∀ (j : ℕ) (hj : j < m) (t : ℝ),
      t ∈ Icc ((j : ℝ) / (m : ℝ)) (((j + 1 : ℕ) : ℝ) / (m : ℝ)) →
      polyChainMap L t =
        (1 - (t * (m : ℝ) - (j : ℝ))) • L[j]'(by omega) +
        (t * (m : ℝ) - (j : ℝ)) • L[j + 1]'(by omega) :=
    fun j hj t ht => polyChainMap_on_segment L hL_ge2 j hj t ht
  -- Segment-local injectivity: `polyChainMap L` is injective on any interval of length `≤ 1 / m`,
  -- and consecutive segments intersect ONLY at their shared vertex `L[j + 1]`.
  have hγ_adj_inj : ∀ {s t : ℝ}, s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 → s < t →
      polyChainMap L s = polyChainMap L t → (1 : ℝ) / (m : ℝ) ≤ t - s := by
    intro s t hs ht hst heq
    by_contra hlt
    push Not at hlt
    -- Since `t - s < 1 / m`, `⌊s * m⌋₊` and `⌊t * m⌋₊` differ by at most `1`.
    set js := min ⌊s * (m : ℝ)⌋₊ (m - 1)
    set jt := min ⌊t * (m : ℝ)⌋₊ (m - 1)
    have hjs_lt : js < m := by omega
    have hjt_lt : jt < m := by omega
    have hmem_idx : ∀ u : ℝ, u ∈ Icc (0 : ℝ) 1 →
        u ∈ Icc (((min ⌊u * (m : ℝ)⌋₊ (m - 1) : ℕ) : ℝ) / (m : ℝ))
          (((min ⌊u * (m : ℝ)⌋₊ (m - 1) + 1 : ℕ) : ℝ) / (m : ℝ)) := by
      intro u hu
      by_cases hu1 : u = 1
      · subst hu1
        have hfl : ⌊(1 : ℝ) * (m : ℝ)⌋₊ = m := by rw [one_mul, Nat.floor_natCast]
        have hmin : min ⌊(1 : ℝ) * (m : ℝ)⌋₊ (m - 1) = m - 1 := by rw [hfl]; omega
        rw [hmin]
        refine ⟨(div_le_one hm_rpos).mpr (by exact_mod_cast (show m - 1 ≤ m by omega)), ?_⟩
        rw [show m - 1 + 1 = m by omega, div_self hm_rpos.ne']
      · have hult : u < 1 := lt_of_le_of_ne hu.2 hu1
        have hfl_lt : ⌊u * (m : ℝ)⌋₊ < m :=
          (Nat.floor_lt (mul_nonneg hu.1 hm_rpos.le)).mpr (by nlinarith)
        have hmin : min ⌊u * (m : ℝ)⌋₊ (m - 1) = ⌊u * (m : ℝ)⌋₊ := by omega
        rw [hmin]
        exact ⟨(div_le_iff₀ hm_rpos).mpr (Nat.floor_le (mul_nonneg hu.1 hm_rpos.le)),
          (le_div_iff₀ hm_rpos).mpr (by push_cast; exact (Nat.lt_floor_add_one _).le)⟩
    have hs_in := hmem_idx s hs
    have ht_in := hmem_idx t ht
    have hjs_le_jt : js ≤ jt := min_le_min_right _ (Nat.floor_mono (by nlinarith))
    have hjt_le : jt ≤ js + 1 := by
      have hdiff : t * (m : ℝ) < s * (m : ℝ) + 1 := by
        have : (t - s) * (m : ℝ) < 1 := (lt_div_iff₀ hm_rpos).mp hlt
        linarith
      by_cases hs1 : s = 1
      · linarith [ht.2]
      · have hslt : s < 1 := lt_of_le_of_ne hs.2 hs1
        have hfls : ⌊s * (m : ℝ)⌋₊ < m :=
          (Nat.floor_lt (mul_nonneg hs.1 hm_rpos.le)).mpr (by nlinarith)
        have hjs_eq : js = ⌊s * (m : ℝ)⌋₊ := by dsimp only [js]; omega
        have hflt_le : ⌊t * (m : ℝ)⌋₊ ≤ ⌊s * (m : ℝ)⌋₊ + 1 := by
          have : t * (m : ℝ) < ((⌊s * (m : ℝ)⌋₊ + 2 : ℕ) : ℝ) := by
            push_cast; linarith [Nat.lt_floor_add_one (s * (m : ℝ))]
          have hlt2 := (Nat.floor_lt (mul_nonneg ht.1 hm_rpos.le)).mpr this
          omega
        dsimp only [jt]; omega
    rcases eq_or_lt_of_le hjs_le_jt with hjeq | hjlt
    · have ht_in' : t ∈ Icc ((js : ℝ) / (m : ℝ)) (((js + 1 : ℕ) : ℝ) / (m : ℝ)) := by
        rwa [hjeq]
      rw [hγ_seg js hjs_lt s hs_in, hγ_seg js hjs_lt t ht_in'] at heq
      have hne : L[js + 1]'(by omega) - L[js]'(by omega) ≠ 0 := by
        apply sub_ne_zero.mpr; intro h
        have hnd := (List.nodup_iff_injective_getElem.mp hL_nodup)
          (a₁ := ⟨js + 1, by omega⟩) (a₂ := ⟨js, by omega⟩) h
        have hfin := congrArg Fin.val hnd; dsimp at hfin; omega
      have hsub : ((t * (m : ℝ) - (js : ℝ)) - (s * (m : ℝ) - (js : ℝ))) •
          (L[js + 1]'(by omega) - L[js]'(by omega)) = 0 := by
        have h0 := congrArg (fun z => z - ((1 - (s * (m : ℝ) - (js : ℝ))) • L[js]'(by omega) +
            (s * (m : ℝ) - (js : ℝ)) • L[js + 1]'(by omega))) heq.symm
        rw [sub_self] at h0
        convert h0 using 1; module
      rcases smul_eq_zero.mp hsub with hcoeff | hvec
      · nlinarith
      · exact hne hvec
    · have hjteq : jt = js + 1 := by omega
      have hj2 : js + 2 < L.length := by omega
      have hdet := hL_noncol js hj2
      have ht_in' : t ∈ Icc (((js + 1 : ℕ) : ℝ) / (m : ℝ))
          ((((js + 1) + 1 : ℕ) : ℝ) / (m : ℝ)) := by rwa [← hjteq]
      rw [hγ_seg js hjs_lt s hs_in, hγ_seg (js + 1) (by omega) t ht_in'] at heq
      set α := s * (m : ℝ) - (js : ℝ)
      set β := t * (m : ℝ) - ((js + 1 : ℕ) : ℝ)
      have hα_le : α ≤ 1 := by
        have h1 : s * (m : ℝ) ≤ ((js + 1 : ℕ) : ℝ) := (le_div_iff₀ hm_rpos).mp hs_in.2
        push_cast at h1; dsimp only [α]; linarith
      have hβ_nn : 0 ≤ β := by
        have h1 : ((js + 1 : ℕ) : ℝ) ≤ t * (m : ℝ) := (div_le_iff₀ hm_rpos).mp ht_in'.1
        dsimp only [β]; linarith
      have hcross := congrArg (fun z => orient (L[js]'(by omega)) (L[js + 1]'(by omega)) z) heq
      have hL0 : orient (L[js]'(by omega)) (L[js + 1]'(by omega))
          ((1 - α) • L[js]'(by omega) + α • L[js + 1]'(by omega)) = 0 := by
        simp only [orient_eq_cross, cross_eq_re_im]
        simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
          Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, add_zero]; ring
      have hR0 : orient (L[js]'(by omega)) (L[js + 1]'(by omega))
          ((1 - β) • L[js + 1]'(by omega) + β • L[js + 2]'hj2) =
          β * orient (L[js]'(by omega)) (L[js + 1]'(by omega)) (L[js + 2]'hj2) := by
        simp only [orient_eq_cross, cross_eq_re_im]
        simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
          Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, add_zero]; ring
      rw [hL0, hR0] at hcross
      have hβ0 : β = 0 := (mul_eq_zero.mp hcross.symm).resolve_right hdet
      have ht_eq : t = ((js + 1 : ℕ) : ℝ) / (m : ℝ) := by
        dsimp only [β] at hβ0; exact (eq_div_iff hm_rpos.ne').mpr (by linarith)
      rw [hβ0, sub_zero, one_smul, zero_smul, add_zero] at heq
      have hα1 : α = 1 := by
        have hsub : (1 - α) • (L[js]'(by omega) - L[js + 1]'(by omega)) = 0 := by
          have h0 := congrArg (· - L[js + 1]'(by omega)) heq
          rw [sub_self] at h0; convert h0 using 1; module
        rcases smul_eq_zero.mp hsub with h0 | hvec
        · linarith
        · exfalso; apply sub_ne_zero.mpr (fun h => by
            have hnd := (List.nodup_iff_injective_getElem.mp hL_nodup)
              (a₁ := ⟨js, by omega⟩) (a₂ := ⟨js + 1, by omega⟩) h
            have hfin := congrArg Fin.val hnd; dsimp at hfin; omega) hvec
      have hs_eq : s = ((js + 1 : ℕ) : ℝ) / (m : ℝ) := by
        dsimp only [α] at hα1; exact (eq_div_iff hm_rpos.ne').mpr (by push_cast; linarith)
      linarith
  intro s₀ hs₀ t₀ ht₀ hst_eq
  by_contra hst_ne
  have hex_pair : ∃ s t : ℝ, s ∈ Icc (0 : ℝ) 1 ∧ t ∈ Icc (0 : ℝ) 1 ∧
      s + 1 / (m : ℝ) ≤ t ∧ polyChainMap L s = polyChainMap L t := by
    rcases lt_or_gt_of_ne hst_ne with hlt | hgt
    · exact ⟨s₀, t₀, hs₀, ht₀, by linarith [hγ_adj_inj hs₀ ht₀ hlt hst_eq], hst_eq⟩
    · exact ⟨t₀, s₀, ht₀, hs₀, by linarith [hγ_adj_inj ht₀ hs₀ hgt hst_eq.symm], hst_eq.symm⟩
  let K_self : Set (ℝ × ℝ) :=
    {z | z.1 ∈ Icc (0 : ℝ) 1 ∧ z.2 ∈ Icc (0 : ℝ) 1 ∧
      z.1 + 1 / (m : ℝ) ≤ z.2 ∧ polyChainMap L z.1 = polyChainMap L z.2}
  have hK_ne : K_self.Nonempty := by
    obtain ⟨s, t, hs, ht, hle, heq⟩ := hex_pair
    exact ⟨(s, t), hs, ht, hle, heq⟩
  have hK_closed : IsClosed K_self := by
    have h1 : IsClosed {z : ℝ × ℝ | z.1 ∈ Icc (0 : ℝ) 1} := isClosed_Icc.preimage continuous_fst
    have h2 : IsClosed {z : ℝ × ℝ | z.2 ∈ Icc (0 : ℝ) 1} := isClosed_Icc.preimage continuous_snd
    have h3 : IsClosed {z : ℝ × ℝ | z.1 + 1 / (m : ℝ) ≤ z.2} :=
      isClosed_le (continuous_fst.add continuous_const) continuous_snd
    have h4 : IsClosed {z : ℝ × ℝ | polyChainMap L z.1 = polyChainMap L z.2} :=
      isClosed_eq ((continuous_polyChainMap L).comp continuous_fst)
        ((continuous_polyChainMap L).comp continuous_snd)
    exact h1.inter (h2.inter (h3.inter h4))
  have hK_compact : IsCompact K_self :=
    (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hK_closed fun z hz => ⟨hz.1, hz.2.1⟩
  obtain ⟨⟨s, t⟩, ⟨hs, ht, hle, hst_eq⟩, hmin⟩ :=
    hK_compact.exists_isMinOn hK_ne (continuous_snd.sub continuous_fst).continuousOn
  have hst : s < t := by
    have : (0 : ℝ) < 1 / (m : ℝ) := by positivity
    linarith
  have hinj_st : InjOn (polyChainMap L) (Ico s t) := by
    intro u hu v hv huv
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hu01 : u ∈ Icc (0 : ℝ) 1 := ⟨le_trans hs.1 hu.1, le_trans hu.2.le ht.2⟩
      have hv01 : v ∈ Icc (0 : ℝ) 1 := ⟨le_trans hs.1 hv.1, le_trans hv.2.le ht.2⟩
      have hgap := hγ_adj_inj hu01 hv01 hlt huv
      have hmemK : (u, v) ∈ K_self := ⟨hu01, hv01, by linarith, huv⟩
      have hle_min : t - s ≤ v - u := hmin hmemK
      linarith [hu.1, hv.2]
    · have hu01 : u ∈ Icc (0 : ℝ) 1 := ⟨le_trans hs.1 hu.1, le_trans hu.2.le ht.2⟩
      have hv01 : v ∈ Icc (0 : ℝ) 1 := ⟨le_trans hs.1 hv.1, le_trans hv.2.le ht.2⟩
      have hgap := hγ_adj_inj hv01 hu01 hgt huv.symm
      have hmemK : (v, u) ∈ K_self := ⟨hv01, hu01, by linarith, huv.symm⟩
      have hle_min : t - s ≤ u - v := hmin hmemK
      linarith [hv.1, hu.2]
  let loop : Path (polyChainMap L s) (polyChainMap L s) :=
    { toFun := fun u => polyChainMap L (s + (u : ℝ) * (t - s))
      continuous_toFun := (continuous_polyChainMap L).comp (by fun_prop)
      source' := by simp
      target' := by simp [hst_eq] }
  have hloop_inj : ∀ ⦃u v : unitInterval⦄, loop u = loop v →
      u = v ∨ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) := by
    intro u v huv
    by_cases hu1 : u = 1
    · by_cases hv1 : v = 1
      · exact Or.inl (hu1.trans hv1.symm)
      · right; right
        have hvlt : (v : ℝ) < 1 := lt_of_le_of_ne v.2.2 (fun h => hv1 (Subtype.ext h))
        have hv_in : s + (v : ℝ) * (t - s) ∈ Ico s t :=
          ⟨by nlinarith [v.2.1], by nlinarith⟩
        have hveq := hinj_st ⟨le_rfl, hst⟩ hv_in (by
          have h1 : loop u = polyChainMap L s := by rw [hu1]; exact loop.target
          exact h1.symm.trans huv)
        have hv0 : (v : ℝ) = 0 := by nlinarith
        exact ⟨hu1, Subtype.ext hv0⟩
    · by_cases hv1 : v = 1
      · right; left
        have hult : (u : ℝ) < 1 := lt_of_le_of_ne u.2.2 (fun h => hu1 (Subtype.ext h))
        have hu_in : s + (u : ℝ) * (t - s) ∈ Ico s t :=
          ⟨by nlinarith [u.2.1], by nlinarith⟩
        have hueq := hinj_st ⟨le_rfl, hst⟩ hu_in (by
          have h1 : loop v = polyChainMap L s := by rw [hv1]; exact loop.target
          exact h1.symm.trans huv.symm)
        have hu0 : (u : ℝ) = 0 := by nlinarith
        exact ⟨Subtype.ext hu0, hv1⟩
      · left
        have hult : (u : ℝ) < 1 := lt_of_le_of_ne u.2.2 (fun h => hu1 (Subtype.ext h))
        have hvlt : (v : ℝ) < 1 := lt_of_le_of_ne v.2.2 (fun h => hv1 (Subtype.ext h))
        have heq := hinj_st ⟨by nlinarith [u.2.1], by nlinarith⟩
          ⟨by nlinarith [v.2.1], by nlinarith⟩ huv
        exact Subtype.ext (by nlinarith)
  have hJ : TauCeti.IsJordanCurve (range loop) :=
    TauCeti.isJordanCurve_range_of_eq_or_eq_endpoints loop hloop_inj
  have hrange_eq : range loop = polyChainMap L '' Icc s t := by
    ext z; constructor
    · rintro ⟨u, rfl⟩
      exact ⟨s + (u : ℝ) * (t - s), ⟨by nlinarith [u.2.1], by nlinarith [u.2.2]⟩, rfl⟩
    · rintro ⟨r, hr, rfl⟩
      refine ⟨⟨(r - s) / (t - s), div_nonneg (by linarith [hr.1]) (by linarith),
        (div_le_one (by linarith)).mpr (by linarith [hr.2])⟩, ?_⟩
      change polyChainMap L (s + (r - s) / (t - s) * (t - s)) = polyChainMap L r
      rw [div_mul_cancel₀ _ (by linarith), add_sub_cancel]
  have hsub_P : range loop ⊆ polyRegion poly := by
    rw [hrange_eq]
    rintro _ ⟨r, hr, rfl⟩
    exact hγ_mem r ⟨le_trans hs.1 hr.1, le_trans hr.2 ht.2⟩
  exact no_jordan_subpath_of_no_corner hL_ge2 hL_noncol hL_no_corner hs ht hst hJ
    (filledHull_subset_polyRegion hsub_P) (Or.inl hrange_eq) hinj_st (Or.inl hrange_eq)
/-- An injective corner-free visibility chain admits no strict visibility shortcuts. -/
private theorem polyChainMap_no_shortcut_of_no_corner {n : ℕ} {poly : Polygon ℂ n}
    {L : List ℂ} (hL_ge2 : 2 ≤ L.length)
    (hL_chain_idx : ∀ (j : ℕ) (hj : j + 1 < L.length), Sees poly (L[j]'(by omega)) (L[j + 1]'hj))
    (hL_noncol : ∀ (j : ℕ) (hj : j + 2 < L.length),
      orient (L[j]'(by omega)) (L[j + 1]'(by omega)) (L[j + 2]'hj) ≠ 0)
    (hL_no_corner : ∀ (j : ℕ) (hj : j + 2 < L.length),
      ¬ ∃ ε > 0, Metric.ball (L[j + 1]'(by omega)) ε ∩
        interior (convexHull ℝ ({L[j]'(by omega), L[j + 1]'(by omega), L[j + 2]'hj} : Set ℂ)) ⊆
        polyRegion poly)
    (hγ_inj : InjOn (polyChainMap L) (Icc (0 : ℝ) 1)) :
    ∀ {s t : ℝ}, s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 → s < t →
      Sees poly (polyChainMap L s) (polyChainMap L t) →
      ∀ u ∈ Icc s t, polyChainMap L u ∈ segment ℝ (polyChainMap L s) (polyChainMap L t) := by
  have hγ_mem : ∀ u ∈ Icc (0 : ℝ) 1, polyChainMap L u ∈ polyRegion poly := fun u hu => by
    obtain ⟨j, hj, hmem⟩ := polyChainMap_mem_segments hu hL_ge2
    exact (hL_chain_idx j hj).segment_subset hmem
  intro s t hs ht hst hsees u₀ hu₀
  by_contra hnot
  let seg := segment ℝ (polyChainMap L s) (polyChainMap L t)
  have hseg_cl : IsClosed seg := by
    rw [show seg = segment ℝ (polyChainMap L s) (polyChainMap L t) from rfl, segment_eq_image]
    exact (isCompact_Icc.image (by fun_prop)).isClosed
  let A₁ := {r : ℝ | s ≤ r ∧ r ≤ u₀ ∧ polyChainMap L r ∈ seg}
  let A₂ := {r : ℝ | u₀ ≤ r ∧ r ≤ t ∧ polyChainMap L r ∈ seg}
  have hA₁_ne : A₁.Nonempty := ⟨s, le_rfl, hu₀.1, left_mem_segment ℝ _ _⟩
  have hA₂_ne : A₂.Nonempty := ⟨t, hu₀.2, le_rfl, right_mem_segment ℝ _ _⟩
  have hA₁_cl : IsClosed A₁ :=
    isClosed_Ici.inter (isClosed_Iic.inter (hseg_cl.preimage (continuous_polyChainMap L)))
  have hA₂_cl : IsClosed A₂ :=
    isClosed_Ici.inter (isClosed_Iic.inter (hseg_cl.preimage (continuous_polyChainMap L)))
  set s₁ := sSup A₁
  set t₁ := sInf A₂
  have hs₁_mem : s₁ ∈ A₁ := hA₁_cl.csSup_mem hA₁_ne ⟨u₀, fun _ h => h.2.1⟩
  have ht₁_mem : t₁ ∈ A₂ := hA₂_cl.csInf_mem hA₂_ne ⟨u₀, fun _ h => h.1⟩
  have hs₁_lt : s₁ < u₀ := lt_of_le_of_ne hs₁_mem.2.1 fun heq =>
    hnot (by rw [← heq]; exact hs₁_mem.2.2)
  have ht₁_gt : u₀ < t₁ := lt_of_le_of_ne ht₁_mem.1 fun heq =>
    hnot (by rw [heq]; exact ht₁_mem.2.2)
  have hs₁_01 : s₁ ∈ Icc (0 : ℝ) 1 :=
    ⟨le_trans hs.1 hs₁_mem.1, le_trans hs₁_mem.2.1 (le_trans hu₀.2 ht.2)⟩
  have ht₁_01 : t₁ ∈ Icc (0 : ℝ) 1 :=
    ⟨le_trans hs.1 (le_trans hu₀.1 ht₁_mem.1), le_trans ht₁_mem.2.1 ht.2⟩
  have hst₁ : s₁ < t₁ := lt_trans hs₁_lt ht₁_gt
  have hdisj_Ioo : ∀ r ∈ Ioo s₁ t₁, polyChainMap L r ∉ seg := by
    intro r hr hmem
    rcases le_total r u₀ with hle | hge
    · have hrA : r ∈ A₁ := ⟨le_trans hs₁_mem.1 hr.1.le, hle, hmem⟩
      have := le_csSup (⟨u₀, fun _ h => h.2.1⟩ : BddAbove A₁) hrA
      linarith [hr.1]
    · have hrA : r ∈ A₂ := ⟨hge, le_trans hr.2.le ht₁_mem.2.1, hmem⟩
      have := csInf_le (⟨u₀, fun _ h => h.1⟩ : BddBelow A₂) hrA
      linarith [hr.2]
  have hseg_sub : segment ℝ (polyChainMap L s₁) (polyChainMap L t₁) ⊆ seg :=
    (convex_segment (polyChainMap L s) (polyChainMap L t)).segment_subset hs₁_mem.2.2 ht₁_mem.2.2
  have hne_end : polyChainMap L s₁ ≠ polyChainMap L t₁ := fun h => by
    have := hγ_inj hs₁_01 ht₁_01 h; linarith
  let α : Path (polyChainMap L s₁) (polyChainMap L t₁) :=
    { toFun := fun r => polyChainMap L (s₁ + (r : ℝ) * (t₁ - s₁))
      continuous_toFun := (continuous_polyChainMap L).comp (by fun_prop)
      source' := by simp
      target' := by simp }
  let β : Path (polyChainMap L s₁) (polyChainMap L t₁) :=
    { toFun := fun r => (1 - (r : ℝ)) • polyChainMap L s₁ + (r : ℝ) • polyChainMap L t₁
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  have hα_inj : Function.Injective α := by
    intro r₁ r₂ heq
    have h1 : s₁ + (r₁ : ℝ) * (t₁ - s₁) ∈ Icc (0 : ℝ) 1 :=
      ⟨le_trans hs₁_01.1 (by nlinarith [r₁.2.1]), le_trans (by nlinarith [r₁.2.2]) ht₁_01.2⟩
    have h2 : s₁ + (r₂ : ℝ) * (t₁ - s₁) ∈ Icc (0 : ℝ) 1 :=
      ⟨le_trans hs₁_01.1 (by nlinarith [r₂.2.1]), le_trans (by nlinarith [r₂.2.2]) ht₁_01.2⟩
    have hval := hγ_inj h1 h2 heq
    exact Subtype.ext (by nlinarith)
  have hβ_inj : Function.Injective β := by
    intro r₁ r₂ heq
    have heq' : (1 - (r₁ : ℝ)) • polyChainMap L s₁ + (r₁ : ℝ) • polyChainMap L t₁ =
        (1 - (r₂ : ℝ)) • polyChainMap L s₁ + (r₂ : ℝ) • polyChainMap L t₁ := heq
    have hsub : ((r₁ : ℝ) - (r₂ : ℝ)) • (polyChainMap L t₁ - polyChainMap L s₁) = 0 := by
      have h0 := congrArg (fun z => z - ((1 - (r₂ : ℝ)) • polyChainMap L s₁ +
          (r₂ : ℝ) • polyChainMap L t₁)) heq'
      rw [sub_self] at h0; convert h0 using 1; module
    rcases smul_eq_zero.mp hsub with h0 | hvec
    · exact Subtype.ext (by linarith)
    · exact absurd (sub_eq_zero.mp hvec).symm hne_end
  have hα_range : range α = polyChainMap L '' Icc s₁ t₁ := by
    ext z; constructor
    · rintro ⟨r, rfl⟩
      exact ⟨s₁ + (r : ℝ) * (t₁ - s₁), ⟨by nlinarith [r.2.1], by nlinarith [r.2.2]⟩, rfl⟩
    · rintro ⟨r, hr, rfl⟩
      refine ⟨⟨(r - s₁) / (t₁ - s₁), div_nonneg (by linarith [hr.1]) (by linarith),
        (div_le_one (by linarith)).mpr (by linarith [hr.2])⟩, ?_⟩
      change polyChainMap L (s₁ + (r - s₁) / (t₁ - s₁) * (t₁ - s₁)) = polyChainMap L r
      rw [div_mul_cancel₀ _ (by linarith), add_sub_cancel]
  have hβ_range : range β = segment ℝ (polyChainMap L s₁) (polyChainMap L t₁) := by
    ext z; constructor
    · rintro ⟨r, rfl⟩; exact ⟨1 - (r : ℝ), (r : ℝ), sub_nonneg.mpr r.2.2, r.2.1, by ring, rfl⟩
    · intro hz; rw [segment_eq_image] at hz; obtain ⟨r, hr, rfl⟩ := hz; exact ⟨⟨r, hr⟩, rfl⟩
  have hmeet : range α ∩ range β = {polyChainMap L s₁, polyChainMap L t₁} := by
    rw [hα_range, hβ_range]; ext z; constructor
    · rintro ⟨⟨r, hr, rfl⟩, hzb⟩
      rcases eq_or_lt_of_le hr.1 with rfl | hlt1
      · exact Or.inl rfl
      · rcases eq_or_lt_of_le hr.2 with rfl | hlt2
        · exact Or.inr rfl
        · exact False.elim (hdisj_Ioo r ⟨hlt1, hlt2⟩ (hseg_sub hzb))
    · rintro (rfl | rfl)
      · exact ⟨⟨s₁, ⟨le_rfl, hst₁.le⟩, rfl⟩, left_mem_segment ℝ _ _⟩
      · exact ⟨⟨t₁, ⟨hst₁.le, le_rfl⟩, rfl⟩, right_mem_segment ℝ _ _⟩
  have hJ : TauCeti.IsJordanCurve (range α ∪ range β) :=
    TauCeti.isJordanCurve_range_union_range_of_inter_eq_pair hα_inj hβ_inj hmeet
  have hC_eq : range α ∪ range β =
      polyChainMap L '' Icc s₁ t₁ ∪ segment ℝ (polyChainMap L s₁) (polyChainMap L t₁) := by
    rw [hα_range, hβ_range]
  have hC_sub : range α ∪ range β ⊆ polyRegion poly := by
    rw [hC_eq]
    refine union_subset ?_ (hseg_sub.trans hsees.segment_subset)
    rintro _ ⟨r, hr, rfl⟩
    exact hγ_mem r ⟨le_trans hs₁_01.1 hr.1, le_trans hr.2 ht₁_01.2⟩
  have hinj_Ico : InjOn (polyChainMap L) (Ico s₁ t₁) :=
    hγ_inj.mono (show Ico s₁ t₁ ⊆ Icc (0 : ℝ) 1 from
      fun _ hr => ⟨le_trans hs₁_01.1 hr.1, le_trans hr.2.le ht₁_01.2⟩)
  have hdisj_eq : polyChainMap L '' Ioo s₁ t₁ ∩
      segment ℝ (polyChainMap L s₁) (polyChainMap L t₁) = ∅ := by
    ext z; simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
    rintro ⟨r, hr, rfl⟩ hzb
    exact hdisj_Ioo r hr (hseg_sub hzb)
  exact no_jordan_subpath_of_no_corner hL_ge2 hL_noncol hL_no_corner hs₁_01 ht₁_01 hst₁ hJ
    (filledHull_subset_polyRegion hC_sub) (Or.inr hC_eq) hinj_Ico (Or.inr hdisj_eq)
/-- Every point `y` seeing both endpoints of an injective shortcut-free visibility chain sees the
entire chain. -/
private theorem polyChainMap_sees_of_no_shortcut {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) {L : List ℂ} (hL_ge2 : 2 ≤ L.length)
    (hL_chain_idx : ∀ (j : ℕ) (hj : j + 1 < L.length), Sees poly (L[j]'(by omega)) (L[j + 1]'hj))
    (hγ_inj : InjOn (polyChainMap L) (Icc (0 : ℝ) 1))
    (hγ_no_shortcut : ∀ {s t : ℝ}, s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 → s < t →
      Sees poly (polyChainMap L s) (polyChainMap L t) →
      ∀ u ∈ Icc s t, polyChainMap L u ∈ segment ℝ (polyChainMap L s) (polyChainMap L t))
    {y : ℂ} (hy : y ∈ polyRegion poly)
    (hpy : Sees poly (polyChainMap L 0) y) (hqy : Sees poly (polyChainMap L 1) y)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) :
    Sees poly y (polyChainMap L t₀) := by
  have hγ_mem : ∀ u ∈ Icc (0 : ℝ) 1, polyChainMap L u ∈ polyRegion poly := fun u hu => by
    obtain ⟨j, hj, hmem⟩ := polyChainMap_mem_segments hu hL_ge2
    exact (hL_chain_idx j hj).segment_subset hmem
  by_contra hnot
  have hVy_cl : IsClosed (visibilityRegion poly y) := isClosed_visibilityRegion hs y
  let A₁ := {r : ℝ | 0 ≤ r ∧ r ≤ t₀ ∧ polyChainMap L r ∈ visibilityRegion poly y}
  let A₂ := {r : ℝ | t₀ ≤ r ∧ r ≤ 1 ∧ polyChainMap L r ∈ visibilityRegion poly y}
  have hA₁_ne : A₁.Nonempty := ⟨0, le_rfl, ht₀.1, mem_visibilityRegion_iff.mpr hpy.symm⟩
  have hA₂_ne : A₂.Nonempty := ⟨1, ht₀.2, le_rfl, mem_visibilityRegion_iff.mpr hqy.symm⟩
  have hA₁_cl : IsClosed A₁ :=
    isClosed_Ici.inter (isClosed_Iic.inter (hVy_cl.preimage (continuous_polyChainMap L)))
  have hA₂_cl : IsClosed A₂ :=
    isClosed_Ici.inter (isClosed_Iic.inter (hVy_cl.preimage (continuous_polyChainMap L)))
  set s₁ := sSup A₁
  set s₂ := sInf A₂
  have hs₁_mem : s₁ ∈ A₁ := hA₁_cl.csSup_mem hA₁_ne ⟨t₀, fun _ h => h.2.1⟩
  have hs₂_mem : s₂ ∈ A₂ := hA₂_cl.csInf_mem hA₂_ne ⟨t₀, fun _ h => h.1⟩
  have hs₁_lt : s₁ < t₀ := lt_of_le_of_ne hs₁_mem.2.1 fun heq =>
    hnot (mem_visibilityRegion_iff.mp (by rw [← heq]; exact hs₁_mem.2.2))
  have hs₂_gt : t₀ < s₂ := lt_of_le_of_ne hs₂_mem.1 fun heq =>
    hnot (mem_visibilityRegion_iff.mp (by rw [heq]; exact hs₂_mem.2.2))
  have hs₁_01 : s₁ ∈ Icc (0 : ℝ) 1 := ⟨hs₁_mem.1, le_trans hs₁_mem.2.1 ht₀.2⟩
  have hs₂_01 : s₂ ∈ Icc (0 : ℝ) 1 := ⟨le_trans ht₀.1 hs₂_mem.1, hs₂_mem.2.1⟩
  have hs₁₂ : s₁ < s₂ := lt_trans hs₁_lt hs₂_gt
  have hdisj_V : ∀ r ∈ Ioo s₁ s₂, ¬ Sees poly y (polyChainMap L r) := by
    intro r hr hsees
    rcases le_total r t₀ with hle | hge
    · have := le_csSup (⟨t₀, fun _ h => h.2.1⟩ : BddAbove A₁)
        ⟨le_trans hs₁_mem.1 hr.1.le, hle, mem_visibilityRegion_iff.mpr hsees⟩
      linarith [hr.1]
    · have := csInf_le (⟨t₀, fun _ h => h.1⟩ : BddBelow A₂)
        ⟨hge, le_trans hr.2.le hs₂_mem.2.1, mem_visibilityRegion_iff.mpr hsees⟩
      linarith [hr.2]
  set a := polyChainMap L s₁
  set b := polyChainMap L s₂
  have hya : Sees poly y a := mem_visibilityRegion_iff.mp hs₁_mem.2.2
  have hyb : Sees poly y b := mem_visibilityRegion_iff.mp hs₂_mem.2.2
  have hnot_ab : ¬ Sees poly a b := by
    intro hab
    have ht₀_seg : polyChainMap L t₀ ∈ segment ℝ a b :=
      hγ_no_shortcut hs₁_01 hs₂_01 hs₁₂ hab t₀ ⟨hs₁_lt.le, hs₂_gt.le⟩
    have hsub := segment_subset_coveringRegion_of_sees (S := {y})
      (mem_coveringRegion_iff.mpr ⟨hya.right_mem,
        fun _ hx => by rw [mem_singleton_iff.mp hx]; exact hya.symm⟩)
      (mem_coveringRegion_iff.mpr ⟨hyb.right_mem,
        fun _ hx => by rw [mem_singleton_iff.mp hx]; exact hyb.symm⟩)
      hab
    exact hnot ((mem_coveringRegion_iff.mp (hsub ht₀_seg)).2 y (mem_singleton y)).symm
  have hdet_yab : orient y a b ≠ 0 := by
    intro hcol
    apply hnot_ab
    by_cases hya_eq : a = y
    · exact hya_eq.symm ▸ hyb
    have hpar : ∃ lam : ℝ, b - y = lam • (a - y) := by
      simp only [orient_eq_cross, cross_eq_re_im] at hcol
      by_cases hre : (a - y).re ≠ 0
      · refine ⟨(b - y).re / (a - y).re, Complex.ext ?_ ?_⟩
        · simp only [Complex.smul_re, smul_eq_mul]; exact (div_mul_cancel₀ _ hre).symm
        · simp only [Complex.smul_im, smul_eq_mul]; field_simp [hre]; linarith
      · push Not at hre
        have him : (a - y).im ≠ 0 := fun h => sub_ne_zero.mpr hya_eq (Complex.ext hre h)
        refine ⟨(b - y).im / (a - y).im, Complex.ext ?_ ?_⟩
        · simp only [Complex.smul_re, smul_eq_mul, hre, mul_zero]
          rw [hre, zero_mul, zero_sub, neg_eq_zero] at hcol
          exact (mul_eq_zero.mp hcol).resolve_left him
        · simp only [Complex.smul_im, smul_eq_mul]; exact (div_mul_cancel₀ _ him).symm
    obtain ⟨lam, hlam⟩ := hpar
    have hby : b = y + lam • (a - y) := by rw [← hlam]; abel
    rw [sees_iff]; intro z hz
    rw [segment_eq_image'] at hz; obtain ⟨r, hr, rfl⟩ := hz
    dsimp only
    have hz_eq : a + r • (b - a) = y + (1 + r * (lam - 1)) • (a - y) := by rw [hby]; module
    rw [hz_eq]
    by_cases h1 : 0 ≤ 1 + r * (lam - 1) ∧ 1 + r * (lam - 1) ≤ 1
    · exact hya.segment_subset (by rw [segment_eq_image']; exact ⟨1 + r * (lam - 1), h1, rfl⟩)
    · refine hyb.segment_subset ?_
      rw [hby]
      by_cases hlam1 : 1 ≤ lam
      · have hgt : 1 < 1 + r * (lam - 1) := by
          by_contra hle; exact h1 ⟨by nlinarith [hr.1], not_lt.mp hle⟩
        have hlampos : 0 < lam := by linarith
        rw [segment_eq_image']
        refine ⟨(1 + r * (lam - 1)) / lam, ⟨div_nonneg (by linarith) hlampos.le,
          (div_le_one hlampos).mpr (by nlinarith [hr.2])⟩, ?_⟩
        dsimp only; rw [add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ hlampos.ne']
      · have hlam0 : lam < 0 := by
          by_contra hnn; push Not at hnn
          exact h1 ⟨by nlinarith [hr.1, hr.2], by nlinarith [hr.1]⟩
        have hneg : 1 + r * (lam - 1) < 0 := by
          by_contra hnn; exact h1 ⟨not_lt.mp hnn, by nlinarith [hr.1]⟩
        rw [segment_eq_image']
        refine ⟨(1 + r * (lam - 1)) / lam, ⟨div_nonneg_of_nonpos (le_of_lt hneg) hlam0.le,
          by rw [div_le_one_of_neg hlam0]; nlinarith [hr.2]⟩, ?_⟩
        dsimp only; rw [add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ hlam0.ne]
  let α : Path a b :=
    { toFun := fun r => polyChainMap L (s₁ + (r : ℝ) * (s₂ - s₁))
      continuous_toFun := (continuous_polyChainMap L).comp (by fun_prop)
      source' := by simp [a]
      target' := by simp [b] }
  let β₁ : Path a y :=
    { toFun := fun r => (1 - (r : ℝ)) • a + (r : ℝ) • y
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  let β₂ : Path y b :=
    { toFun := fun r => (1 - (r : ℝ)) • y + (r : ℝ) • b
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  let β : Path a b := β₁.trans β₂
  have hα_inj : Function.Injective α := by
    intro r₁ r₂ heq
    have h1 : s₁ + (r₁ : ℝ) * (s₂ - s₁) ∈ Icc (0 : ℝ) 1 :=
      ⟨le_trans hs₁_01.1 (by nlinarith [r₁.2.1]), le_trans (by nlinarith [r₁.2.2]) hs₂_01.2⟩
    have h2 : s₁ + (r₂ : ℝ) * (s₂ - s₁) ∈ Icc (0 : ℝ) 1 :=
      ⟨le_trans hs₁_01.1 (by nlinarith [r₂.2.1]), le_trans (by nlinarith [r₂.2.2]) hs₂_01.2⟩
    have hval := hγ_inj h1 h2 heq
    exact Subtype.ext (by nlinarith)
  have hya_ne : a ≠ y := fun h => hdet_yab (by rw [h]; simp only [orient_eq_cross]; simp)
  have hyb_ne : b ≠ y := fun h => hdet_yab (by rw [h]; simp only [orient_eq_cross]; simp)
  have hβ_inj : Function.Injective β := by
    intro r₁ r₂ heq
    have htrans : ∀ r : unitInterval, β r =
        if (r : ℝ) ≤ 1 / 2 then (1 - 2 * (r : ℝ)) • a + (2 * (r : ℝ)) • y
        else (2 - 2 * (r : ℝ)) • y + (2 * (r : ℝ) - 1) • b := fun r => by
      dsimp only [β]
      rw [Path.trans_apply]
      split_ifs with h
      · rfl
      · change (1 - (2 * (r : ℝ) - 1)) • y + (2 * (r : ℝ) - 1) • b = _
        congr 2; ring
    rw [htrans r₁, htrans r₂] at heq
    split_ifs at heq with h1 h2 h2
    · have hsub : (2 * ((r₁ : ℝ) - (r₂ : ℝ))) • (y - a) = 0 := by
        have h0 := congrArg (fun z => z - ((1 - 2 * (r₂ : ℝ)) • a + (2 * (r₂ : ℝ)) • y)) heq
        rw [sub_self] at h0; convert h0 using 1; module
      rcases smul_eq_zero.mp hsub with h0 | hvec
      · exact Subtype.ext (by linarith)
      · exact absurd (sub_eq_zero.mp hvec).symm hya_ne
    · have hcross := congrArg (fun z => orient y a z) heq
      have hL : orient y a ((1 - 2 * (r₁ : ℝ)) • a + (2 * (r₁ : ℝ)) • y) = 0 := by
        simp only [orient_eq_cross, cross_eq_re_im]
        simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
          Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, add_zero]; ring
      have hR : orient y a ((2 - 2 * (r₂ : ℝ)) • y + (2 * (r₂ : ℝ) - 1) • b) =
          (2 * (r₂ : ℝ) - 1) * orient y a b := by
        simp only [orient_eq_cross, cross_eq_re_im]
        simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
          Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, add_zero]; ring
      rw [hL, hR] at hcross
      have hr2_0 : 2 * (r₂ : ℝ) - 1 = 0 := (mul_eq_zero.mp hcross.symm).resolve_right hdet_yab
      linarith
    · have hcross := congrArg (fun z => orient y a z) heq
      have hL : orient y a ((2 - 2 * (r₁ : ℝ)) • y + (2 * (r₁ : ℝ) - 1) • b) =
          (2 * (r₁ : ℝ) - 1) * orient y a b := by
        simp only [orient_eq_cross, cross_eq_re_im]
        simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
          Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, add_zero]; ring
      have hR : orient y a ((1 - 2 * (r₂ : ℝ)) • a + (2 * (r₂ : ℝ)) • y) = 0 := by
        simp only [orient_eq_cross, cross_eq_re_im]
        simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
          Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, add_zero]; ring
      rw [hL, hR] at hcross
      have hr1_0 : 2 * (r₁ : ℝ) - 1 = 0 := (mul_eq_zero.mp hcross).resolve_right hdet_yab
      linarith
    · have hsub : (2 * ((r₁ : ℝ) - (r₂ : ℝ))) • (b - y) = 0 := by
        have h0 := congrArg (fun z => z - ((2 - 2 * (r₂ : ℝ)) • y + (2 * (r₂ : ℝ) - 1) • b)) heq
        rw [sub_self] at h0; convert h0 using 1; module
      rcases smul_eq_zero.mp hsub with h0 | hvec
      · exact Subtype.ext (by linarith)
      · exact absurd (sub_eq_zero.mp hvec) hyb_ne
  have hα_range : range α = polyChainMap L '' Icc s₁ s₂ := by
    ext z; constructor
    · rintro ⟨r, rfl⟩
      exact ⟨s₁ + (r : ℝ) * (s₂ - s₁), ⟨by nlinarith [r.2.1], by nlinarith [r.2.2]⟩, rfl⟩
    · rintro ⟨r, hr, rfl⟩
      refine ⟨⟨(r - s₁) / (s₂ - s₁), div_nonneg (by linarith [hr.1]) (by linarith),
        (div_le_one (by linarith)).mpr (by linarith [hr.2])⟩, ?_⟩
      change polyChainMap L (s₁ + (r - s₁) / (s₂ - s₁) * (s₂ - s₁)) = polyChainMap L r
      rw [div_mul_cancel₀ _ (by linarith), add_sub_cancel]
  have hβ_range : range β = segment ℝ y a ∪ segment ℝ y b := by
    rw [Path.trans_range]
    have hr1 : range β₁ = segment ℝ y a := by
      rw [segment_symm]; ext z; constructor
      · rintro ⟨r, rfl⟩; exact ⟨1 - (r : ℝ), (r : ℝ), sub_nonneg.mpr r.2.2, r.2.1, by ring, rfl⟩
      · intro hz; rw [segment_eq_image] at hz; obtain ⟨r, hr, rfl⟩ := hz; exact ⟨⟨r, hr⟩, rfl⟩
    have hr2 : range β₂ = segment ℝ y b := by
      ext z; constructor
      · rintro ⟨r, rfl⟩; exact ⟨1 - (r : ℝ), (r : ℝ), sub_nonneg.mpr r.2.2, r.2.1, by ring, rfl⟩
      · intro hz; rw [segment_eq_image] at hz; obtain ⟨r, hr, rfl⟩ := hz; exact ⟨⟨r, hr⟩, rfl⟩
    rw [hr1, hr2]
  have hβ_in_Vy : range β ⊆ visibilityRegion poly y := by
    rw [hβ_range]; intro z hz
    rcases hz with hz | hz
    · exact mem_visibilityRegion_iff.mpr (sees_iff.mpr (((convex_segment y a).segment_subset
        (left_mem_segment ℝ y a) hz).trans hya.segment_subset))
    · exact mem_visibilityRegion_iff.mpr (sees_iff.mpr (((convex_segment y b).segment_subset
        (left_mem_segment ℝ y b) hz).trans hyb.segment_subset))
  have hmeet : range α ∩ range β = {a, b} := by
    rw [hα_range]; ext z; constructor
    · rintro ⟨⟨r, hr, rfl⟩, hzb⟩
      rcases eq_or_lt_of_le hr.1 with rfl | hlt1
      · exact Or.inl rfl
      · rcases eq_or_lt_of_le hr.2 with rfl | hlt2
        · exact Or.inr rfl
        · exact False.elim (hdisj_V r ⟨hlt1, hlt2⟩ (mem_visibilityRegion_iff.mp (hβ_in_Vy hzb)))
    · rintro (rfl | rfl)
      · exact ⟨⟨s₁, ⟨le_rfl, hs₁₂.le⟩, rfl⟩, hβ_range ▸ Or.inl (right_mem_segment ℝ y a)⟩
      · exact ⟨⟨s₂, ⟨hs₁₂.le, le_rfl⟩, rfl⟩, hβ_range ▸ Or.inr (right_mem_segment ℝ y b)⟩
  set LJ : Set ℂ := range α ∪ range β
  have hJ : TauCeti.IsJordanCurve LJ :=
    TauCeti.isJordanCurve_range_union_range_of_inter_eq_pair hα_inj hβ_inj hmeet
  have hLJ_sub : LJ ⊆ polyRegion poly := union_subset (by
    rw [hα_range]; rintro _ ⟨r, hr, rfl⟩
    exact hγ_mem r ⟨le_trans hs₁_01.1 hr.1, le_trans hr.2 hs₂_01.2⟩)
    (hβ_in_Vy.trans (visibilityRegion_subset_polyRegion poly y))
  -- Shoot a ray from `y ∈ LJ` into `filledHull LJ \ LJ` until hitting `LJ` at `v ∈ α((0, 1))`!
  have hy_not_α : y ∉ range α := fun hyα => by
    have : y ∈ range α ∩ range β := ⟨hyα, hβ_range ▸ Or.inl (left_mem_segment ℝ y a)⟩
    rw [hmeet] at this
    rcases this with h | h
    · exact hya_ne h.symm
    · exact hyb_ne h.symm
  have hα_closed : IsClosed (range α) := (isCompact_range α.continuous).isClosed
  obtain ⟨r₁, hr₁, hball_r₁⟩ := Metric.isOpen_iff.mp hα_closed.isOpen_compl y hy_not_α
  set ε := min r₁ (min ‖a - y‖ ‖b - y‖)
  have hε : 0 < ε := lt_min hr₁ (lt_min (norm_pos_iff.mpr (sub_ne_zero.mpr hya_ne))
    (norm_pos_iff.mpr (sub_ne_zero.mpr hyb_ne)))
  have hy_LJ : y ∈ LJ := Or.inr (hβ_range ▸ Or.inl (left_mem_segment ℝ y a))
  have hy_cl : y ∈ closure (TauCeti.filledHull LJ \ LJ) := by
    rw [hJ.closure_filledHull_sdiff]; exact TauCeti.subset_filledHull hy_LJ
  obtain ⟨z, hz_in, hz_dist⟩ := Metric.mem_closure_iff.mp hy_cl ε hε
  have hz_ball : z ∈ Metric.ball y ε := Metric.mem_ball.mpr (by rwa [dist_comm])
  have hzy : z ≠ y := fun h => hz_in.2 (h ▸ hy_LJ)
  have hray_miss_β : ∀ τ : ℝ, 0 < τ → y + τ • (z - y) ∉ range β := by
    intro τ hτ hmem
    rw [hβ_range] at hmem
    rcases hmem with hseg | hseg
    · rw [segment_eq_image'] at hseg
      obtain ⟨s', hs', heq⟩ := hseg
      have hvec : τ • (z - y) = s' • (a - y) := by
        have := congrArg (· - y) heq.symm; simpa only [add_sub_cancel_left] using this
      have hzy_eq : z - y = (s' / τ) • (a - y) := by
        rw [div_eq_inv_mul, mul_smul, ← hvec, inv_smul_smul₀ hτ.ne']
      have hdist_z : ‖z - y‖ < ε := by simpa [dist_eq_norm] using hz_ball
      have hεa : ε ≤ ‖a - y‖ := le_trans (min_le_right _ _) (min_le_left _ _)
      have hs'τ_le1 : s' / τ ≤ 1 := by
        have hna : 0 < ‖a - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hya_ne)
        have hnorm : ‖z - y‖ = (s' / τ) * ‖a - y‖ := by
          rw [hzy_eq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hs'.1 hτ.le)]
        nlinarith
      have hz_seg : z ∈ segment ℝ y a := by
        rw [segment_eq_image']
        exact ⟨s' / τ, ⟨div_nonneg hs'.1 hτ.le, hs'τ_le1⟩, by dsimp only; rw [← hzy_eq]; abel⟩
      exact hz_in.2 (Or.inr (hβ_range ▸ Or.inl hz_seg))
    · rw [segment_eq_image'] at hseg
      obtain ⟨s', hs', heq⟩ := hseg
      have hvec : τ • (z - y) = s' • (b - y) := by
        have := congrArg (· - y) heq.symm; simpa only [add_sub_cancel_left] using this
      have hzy_eq : z - y = (s' / τ) • (b - y) := by
        rw [div_eq_inv_mul, mul_smul, ← hvec, inv_smul_smul₀ hτ.ne']
      have hdist_z : ‖z - y‖ < ε := by simpa [dist_eq_norm] using hz_ball
      have hεb : ε ≤ ‖b - y‖ := le_trans (min_le_right _ _) (min_le_right _ _)
      have hs'τ_le1 : s' / τ ≤ 1 := by
        have hnb : 0 < ‖b - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyb_ne)
        have hnorm : ‖z - y‖ = (s' / τ) * ‖b - y‖ := by
          rw [hzy_eq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hs'.1 hτ.le)]
        nlinarith
      have hz_seg : z ∈ segment ℝ y b := by
        rw [segment_eq_image']
        exact ⟨s' / τ, ⟨div_nonneg hs'.1 hτ.le, hs'τ_le1⟩, by dsimp only; rw [← hzy_eq]; abel⟩
      exact hz_in.2 (Or.inr (hβ_range ▸ Or.inr hz_seg))
  -- The half-open segment `(y, z]` lies entirely in `filledHull LJ \ LJ`.
  have hseg_yz_in : ∀ τ ∈ Ioc (0 : ℝ) 1, y + τ • (z - y) ∈ TauCeti.filledHull LJ \ LJ := by
    have hIoc_miss : (fun τ : ℝ => y + τ • (z - y)) '' Ioc (0 : ℝ) 1 ⊆ LJᶜ := by
      rintro _ ⟨τ, hτ, rfl⟩ hmem
      rcases hmem with hαm | hβm
      · have hball : y + τ • (z - y) ∈ Metric.ball y r₁ := by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
            abs_of_pos hτ.1]
          have h1 : ‖z - y‖ < ε := by simpa [dist_eq_norm] using hz_ball
          have h2 : ε ≤ r₁ := min_le_left _ _
          nlinarith [hτ.1, hτ.2, norm_nonneg (z - y)]
        exact hball_r₁ hball hαm
      · exact hray_miss_β τ hτ.1 hβm
    have hIoc_conn : IsPreconnected ((fun τ : ℝ => y + τ • (z - y)) '' Ioc (0 : ℝ) 1) :=
      (convex_Ioc (0 : ℝ) 1).isPreconnected.image _ (by fun_prop)
    have hsub := hIoc_conn.subset_filledHull (Set.disjoint_left.mpr hIoc_miss)
      ⟨z, ⟨1, ⟨zero_lt_one, le_rfl⟩, by simp⟩, hz_in.1⟩
    intro τ hτ
    exact ⟨hsub ⟨τ, hτ, rfl⟩, hIoc_miss ⟨τ, hτ, rfl⟩⟩
  -- Shoot outward from `z` (`τ ≥ 1`) until first leaving `filledHull LJ \ LJ`.
  let Exit := {τ : ℝ | 1 ≤ τ ∧ y + τ • (z - y) ∉ TauCeti.filledHull LJ \ LJ}
  have hExit_ne : Exit.Nonempty := by
    obtain ⟨M, hM⟩ := (TauCeti.isBounded_filledHull.mpr hJ.isCompact.isBounded).subset_closedBall y
    have hnz : 0 < ‖z - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzy)
    set τ₀ := max 1 (M / ‖z - y‖ + 1)
    refine ⟨τ₀, le_max_left _ _, fun hmem => ?_⟩
    have hdist := Metric.mem_closedBall.mp (hM hmem.1)
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (le_trans zero_le_one (le_max_left _ _))] at hdist
    have : (M / ‖z - y‖ + 1) * ‖z - y‖ ≤ τ₀ * ‖z - y‖ :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hnz.le
    rw [add_mul, div_mul_cancel₀ _ hnz.ne', one_mul] at this
    linarith
  have hExit_cl : IsClosed Exit :=
    isClosed_Ici.inter ((hJ.isClosed.isOpen_filledHull_sdiff.isClosed_compl).preimage (by fun_prop))
  set τStar := sInf Exit
  have hτStar_mem : τStar ∈ Exit := hExit_cl.csInf_mem hExit_ne ⟨1, fun _ h => h.1⟩
  have hτStar_gt1 : 1 < τStar := by
    refine lt_of_le_of_ne hτStar_mem.1 fun heq => hτStar_mem.2 ?_
    rw [← heq, one_smul, add_sub_cancel]; exact hz_in
  have hlt_in : ∀ τ ∈ Ioo (0 : ℝ) τStar, y + τ • (z - y) ∈ TauCeti.filledHull LJ \ LJ := by
    intro τ hτ
    rcases le_or_gt τ 1 with hle | hgt
    · exact hseg_yz_in τ ⟨hτ.1, hle⟩
    · by_contra hnot_in
      have := csInf_le (⟨1, fun _ h => h.1⟩ : BddBelow Exit) ⟨hgt.le, hnot_in⟩
      linarith [hτ.2]
  set v := y + τStar • (z - y)
  have hv_cl : v ∈ closure (TauCeti.filledHull LJ \ LJ) := by
    rw [Metric.mem_closure_iff]
    intro ρ hρ
    have hnz : 0 < ‖z - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzy)
    set δ := min (τStar / 2) (ρ / (2 * ‖z - y‖))
    have hδpos : 0 < δ := lt_min (by linarith) (div_pos hρ (mul_pos two_pos hnz))
    refine ⟨y + (τStar - δ) • (z - y), hlt_in (τStar -
      δ) ⟨by linarith [min_le_left (τStar / 2) (ρ / (2 * ‖z - y‖))], by linarith⟩, ?_⟩
    rw [dist_eq_norm]
    have hsub : v - (y + (τStar - δ) • (z - y)) = δ • (z - y) := by dsimp only [v]; module
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hδpos]
    have h1 : δ ≤ ρ / (2 * ‖z - y‖) := min_le_right _ _
    have hmul : ρ / (2 * ‖z - y‖) * ‖z - y‖ = ρ / 2 := by
      rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hnz.ne']
    have h2 : δ * ‖z - y‖ ≤ ρ / 2 :=
      (mul_le_mul_of_nonneg_right h1 hnz.le).trans hmul.le
    linarith
  have hv_LJ : v ∈ LJ := by
    rw [← hJ.frontier_filledHull_sdiff]
    exact ⟨hv_cl, fun hint => hτStar_mem.2 (interior_subset hint)⟩
  have hv_α : v ∈ range α := hv_LJ.resolve_right (hray_miss_β τStar (by linarith))
  rw [hα_range] at hv_α
  obtain ⟨r, hr, hrv⟩ := hv_α
  have hr_Ioo : r ∈ Ioo s₁ s₂ := by
    refine ⟨lt_of_le_of_ne hr.1 fun h0 => ?_, lt_of_le_of_ne hr.2 fun h1 => ?_⟩
    · refine hray_miss_β τStar (by linarith) ?_
      change v ∈ range β
      rw [← hrv, ← h0, hβ_range]
      exact Or.inl (right_mem_segment ℝ y a)
    · refine hray_miss_β τStar (by linarith) ?_
      change v ∈ range β
      rw [← hrv, h1, hβ_range]
      exact Or.inr (right_mem_segment ℝ y b)
  have hyv : Sees poly y v := by
    rw [sees_iff]; intro w hw
    rw [segment_eq_image'] at hw; obtain ⟨s, hsI, rfl⟩ := hw
    dsimp only
    have hw_eq : y + s • (v - y) = y + (s * τStar) • (z - y) := by
      dsimp only [v]; rw [add_sub_cancel_left, smul_smul]
    rw [hw_eq]
    rcases eq_or_lt_of_le hsI.1 with rfl | hs_pos
    · simpa using hy
    · rcases eq_or_lt_of_le hsI.2 with rfl | hs_lt1
      · rw [one_mul]; exact hLJ_sub hv_LJ
      · exact filledHull_subset_polyRegion hLJ_sub
          (hlt_in (s * τStar) ⟨mul_pos hs_pos (by linarith), by nlinarith⟩).1
  exact hdisj_V r hr_Ioo (hrv.symm ▸ hyv)

/-- **Geodesic visibility path theorem**: for any simple CCW polygon `poly` (`n ≥ 3`) and any
`p, q ∈ polyRegion poly`, there is a continuous path `γ : Path p q` inside `polyRegion poly` such
that for **every** point `y ∈ polyRegion poly` seeing both `p` and `q`, the entire path `γ` lies
in `visibilityRegion poly y`. -/
theorem exists_geodesic_path_in_visibility {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {poly : Polygon ℂ n} (hs : poly.IsSimple ℝ) (hccw : IsCCW poly)
    {p q : ℂ} (hp : p ∈ polyRegion poly) (hq : q ∈ polyRegion poly) :
    ∃ γ : Path p q, (∀ t, γ t ∈ polyRegion poly) ∧
      ∀ y ∈ polyRegion poly, Sees poly p y → Sees poly q y →
        ∀ t, Sees poly y (γ t) := by
  by_cases hpq_sees : Sees poly p q
  · let γ : Path p q :=
      { toFun := fun t => (1 - (t : ℝ)) • p + (t : ℝ) • q
        continuous_toFun := by fun_prop
        source' := by simp
        target' := by simp }
    refine ⟨γ, fun t => hpq_sees.segment_subset ⟨1 - (t : ℝ), (t : ℝ),
      sub_nonneg.mpr t.2.2, t.2.1, by ring, rfl⟩, fun y _ hpy hqy t => ?_⟩
    have hsub := segment_subset_coveringRegion_of_sees (S := {y})
      (mem_coveringRegion_iff.mpr ⟨hp, fun _ hx => by rw [mem_singleton_iff.mp hx]; exact hpy⟩)
      (mem_coveringRegion_iff.mpr ⟨hq, fun _ hx => by rw [mem_singleton_iff.mp hx]; exact hqy⟩)
      hpq_sees
    have hz := hsub ⟨1 - (t : ℝ), (t : ℝ), sub_nonneg.mpr t.2.2, t.2.1, by ring, rfl⟩
    exact ((mem_coveringRegion_iff.mp hz).2 y (mem_singleton y)).symm
  have hpq : p ≠ q := fun heq => hpq_sees (heq ▸ sees_self_iff.mpr hp)
  obtain ⟨L, hL_nodup, hL_ge2, hL_hd, hL_last, hL_ch, hL_noncol, hL_no_corner⟩ :=
    exists_shortest_visChain hn hs hccw hp hq hpq
  have hL_chain_idx : ∀ (j : ℕ) (hj : j + 1 < L.length),
      Sees poly (L[j]'(by omega)) (L[j + 1]'hj) :=
    fun j hj => (List.isChain_iff_getElem.mp hL_ch) j hj
  have hγ_inj :=
    polyChainMap_injOn_of_no_corner hL_nodup hL_ge2 hL_chain_idx hL_noncol hL_no_corner
  have hγ_no_shortcut : ∀ {s t : ℝ}, s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 → s < t →
      Sees poly (polyChainMap L s) (polyChainMap L t) →
      ∀ u ∈ Icc s t, polyChainMap L u ∈ segment ℝ (polyChainMap L s) (polyChainMap L t) :=
    fun {s t} hs0 ht0 hst hsees u hu =>
      polyChainMap_no_shortcut_of_no_corner hL_ge2 hL_chain_idx hL_noncol hL_no_corner hγ_inj
        hs0 ht0 hst hsees u hu
  let γ : Path p q :=
    { toFun := fun t => polyChainMap L (t : ℝ)
      continuous_toFun := (continuous_polyChainMap L).comp continuous_subtype_val
      source' := by
        cases hL : L with
        | nil => exact absurd hL_hd (by simp [hL])
        | cons x xs =>
          have hx : x = p := by simpa [hL] using hL_hd
          rw [Set.Icc.coe_zero, polyChainMap_zero, hx]
      target' := by
        rw [Set.Icc.coe_one]; exact polyChainMap_one hL_last }
  refine ⟨γ, fun t => ?_, fun y hy hpy hqy t => ?_⟩
  · obtain ⟨j, hj, hmem⟩ := polyChainMap_mem_segments t.2 hL_ge2
    exact (hL_chain_idx j hj).segment_subset hmem
  · exact polyChainMap_sees_of_no_shortcut hs hL_ge2 hL_chain_idx hγ_inj hγ_no_shortcut hy
      (by convert hpy using 1; exact γ.source) (by convert hqy using 1; exact γ.target) t.2

/-- **Path-connectedness of every covering region**: in a simple CCW polygon `poly` (`n ≥ 3`),
for any subset `S ⊆ polyRegion poly`, any two points `p, q ∈ coveringRegion poly S` are joined
by a continuous path inside `coveringRegion poly S`, and hence `coveringRegion poly S` is
preconnected. -/
theorem isPathConnected_coveringRegion {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {poly : Polygon ℂ n} (hs : poly.IsSimple ℝ) (hccw : IsCCW poly)
    {S : Set ℂ} (hS : S ⊆ polyRegion poly) :
    IsPreconnected (coveringRegion poly S) ∧
      ∀ p ∈ coveringRegion poly S, ∀ q ∈ coveringRegion poly S,
        JoinedIn (coveringRegion poly S) p q := by
  have hjoined : ∀ p ∈ coveringRegion poly S, ∀ q ∈ coveringRegion poly S,
      JoinedIn (coveringRegion poly S) p q := by
    intro p hp q hq
    obtain ⟨hpP, hpS⟩ := mem_coveringRegion_iff.mp hp
    obtain ⟨hqP, hqS⟩ := mem_coveringRegion_iff.mp hq
    obtain ⟨γ, hγP, hγV⟩ := exists_geodesic_path_in_visibility hn hs hccw hpP hqP
    refine ⟨γ, fun t => mem_coveringRegion_iff.mpr ⟨hγP t, fun y hy => ?_⟩⟩
    exact (hγV y (hS hy) (hpS y hy) (hqS y hy) t).symm
  refine ⟨?_, hjoined⟩
  by_cases hne : (coveringRegion poly S).Nonempty
  · obtain ⟨p₀, hp₀⟩ := hne
    have hpc : IsPathConnected (coveringRegion poly S) :=
      ⟨p₀, hp₀, fun {y} hy => hjoined p₀ hp₀ y hy⟩
    exact hpc.isConnected.isPreconnected
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact isPreconnected_empty

end Papers.arxiv_2412_15053

