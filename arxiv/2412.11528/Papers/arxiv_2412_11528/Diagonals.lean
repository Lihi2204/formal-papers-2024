module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Hopkins, Aram Tangboonduangjit,
   "Water Cells in Compositions of 1s and 2s", arXiv:2412.11528,
   https://arxiv.org/abs/2412.11528, DOI: https://doi.org/10.1080/00150517.2025.2513335.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_11528.NormalForms
public import PaperLib.Combinatorics.Enumerative.Composition

/-!
# Water-Cell Diagonals and Internal-Even Compositions

This module formalizes Section 2.2 ("Water cell diagonals") of Hopkins and Tangboonduangjit
(`arXiv:2412.11528`), connecting diagonal sums `d(n)` of the water-cell array `W(n, k)` with
compositions `C_ie(n)` whose internal parts are all even.

## Main declarations

- `Papers.arxiv_2412_11528.DSet`, `Papers.arxiv_2412_11528.d`,
  `Papers.arxiv_2412_11528.d_eq_card_DSet`: diagonal union `D(n) = ⋃ k, W(n - k, k)` and sum
  `d(n)`.
- `Papers.arxiv_2412_11528.CieSet`, `Papers.arxiv_2412_11528.cie`: compositions of `n` whose
  internal parts are even, with parity characterizations `cie_even_parity` and `cie_odd_parity`.
- `Papers.arxiv_2412_11528.dEquivCie`, `Papers.arxiv_2412_11528.d_eq_cie`,
  `Papers.arxiv_2412_11528.table_dbij`: explicit bijection `D(n) ≃ C_ie(n)` obtained by
  doubling internal `1`s and taking MacMahon's conjugate, plus Table `dbij` (`n = 8`).
- Remaining Section 2.2 results (`C_ie(2m-1)`, `C_ie(2m)`, `\eqref{df}`, Table `dfbij`, and
  recurrences) live in `Papers.arxiv_2412_11528.DiagonalClosedForm`.

## Source correspondence

- `HopTang25.tex`, Section 2.2 (`lines 436–512`), Theorem `dp`
  first bijection (`D(n) ≃ C_ie(n)`) and Table `dbij`.

## Formalization Notes

None for the definitions and bijection in this module (bound errata on lines 546 and 547 are
formalized in `DiagonalClosedForm` and `RiordanAndBivariate`).
-/

public section

namespace Papers.arxiv_2412_11528

open Combinatorics

/-! ### 1. Diagonal Sets, Internal-Even Compositions, and Parity Remarks -/

/-- The diagonal union `D(n) = ⋃_{k=0}^n W(n - k, k)` of water-cell sets. -/
@[expose] def DSet (n : ℕ) : Type :=
  Σ k : Fin (n + 1), WSet (n - k.1) k.1

/-- Unfolding formula for `DSet`. -/
theorem DSet_def (n : ℕ) : DSet n = Σ k : Fin (n + 1), WSet (n - k.1) k.1 :=
  rfl

/-- Decidable equality instance on `DSet n`. -/
instance instDecidableEqDSet (n : ℕ) : DecidableEq (DSet n) :=
  inferInstanceAs (DecidableEq (Σ k : Fin (n + 1), WSet (n - k.1) k.1))

/-- Finite type instance on `DSet n`. -/
instance instFintypeDSet (n : ℕ) : Fintype (DSet n) :=
  inferInstanceAs (Fintype (Σ k : Fin (n + 1), WSet (n - k.1) k.1))

/-- The diagonal sum `d(n) = ∑_{k=0}^n w(n - k, k)`. -/
@[expose] def d (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), w (n - k) k

/-- Unfolding formula for `d`. -/
theorem d_def (n : ℕ) : d n = ∑ k ∈ Finset.range (n + 1), w (n - k) k :=
  rfl

/-- `d(n)` equals the cardinality of the diagonal set `DSet n`. -/
theorem d_eq_card_DSet (n : ℕ) : d n = Fintype.card (DSet n) := by
  rw [d_def]
  change ∑ k ∈ Finset.range (n + 1), w (n - k) k =
    Fintype.card (Σ k : Fin (n + 1), WSet (n - k.1) k.1)
  rw [Fintype.card_sigma,
    Fin.sum_univ_eq_sum_range (fun k ↦ Fintype.card (WSet (n - k) k))]
  simp [w_def]

/-- The set `C_ie(n)` of compositions of `n` whose internal parts (`c_2, ..., c_{t-1}`) are all
even. -/
@[expose] def CieSet (n : ℕ) : Type :=
  {c : Composition n //
    ∀ i : Fin c.blocks.length, 0 < i.1 → i.1 + 1 < c.blocks.length → Even c.blocks[i]}

/-- Unfolding formula for `CieSet`. -/
theorem CieSet_def (n : ℕ) :
    CieSet n = {c : Composition n //
      ∀ i : Fin c.blocks.length, 0 < i.1 → i.1 + 1 < c.blocks.length → Even c.blocks[i]} :=
  rfl

/-- Decidable equality instance on `CieSet n`. -/
instance instDecidableEqCieSet (n : ℕ) : DecidableEq (CieSet n) :=
  inferInstanceAs (DecidableEq {c : Composition n //
    ∀ i : Fin c.blocks.length, 0 < i.1 → i.1 + 1 < c.blocks.length → Even c.blocks[i]})

/-- Finite type instance on `CieSet n`. -/
instance instFintypeCieSet (n : ℕ) : Fintype (CieSet n) :=
  inferInstanceAs (Fintype {c : Composition n //
    ∀ i : Fin c.blocks.length, 0 < i.1 → i.1 + 1 < c.blocks.length → Even c.blocks[i]})

/-- Constructor for elements of `CieSet n` from a list of positive integers with even internal
entries. -/
@[expose] def mkCie {n : ℕ} (l : List ℕ) (hpos : ∀ b ∈ l, 0 < b) (hsum : l.sum = n)
    (heven : ∀ i : Fin l.length, 0 < i.1 → i.1 + 1 < l.length → Even l[i]) : CieSet n :=
  ⟨⟨l, fun {_} hb ↦ hpos _ hb, hsum⟩, heven⟩

/-- Block list of an element constructed via `mkCie`. -/
@[simp]
theorem blocks_mkCie {n : ℕ} (l : List ℕ) (hpos : ∀ b ∈ l, 0 < b) (hsum : l.sum = n)
    (heven : ∀ i : Fin l.length, 0 < i.1 → i.1 + 1 < l.length → Even l[i]) :
    (mkCie l hpos hsum heven).1.blocks = l :=
  rfl

/-- The count `c_ie(n) = |C_ie(n)|` of internal-even compositions of `n`. -/
@[expose] def cie (n : ℕ) : ℕ :=
  Fintype.card (CieSet n)

/-- Unfolding formula for `cie`. -/
theorem cie_def (n : ℕ) : cie n = Fintype.card (CieSet n) :=
  rfl

private lemma list_sum_even_of_forall {l : List ℕ} (hl : ∀ x ∈ l, Even x) : Even l.sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.sum_cons]
    exact (hl x (by simp)).add (ih fun y hy ↦ hl y (by simp [hy]))

private lemma list_split_first_last {l : List ℕ} (hl : 2 ≤ l.length) :
    ∃ (a b : ℕ) (mid : List ℕ), l = a :: mid ++ [b] ∧ l[0] = a ∧ l[l.length - 1] = b ∧
      ((∀ i : Fin l.length, 0 < i.1 → i.1 + 1 < l.length → Even l[i]) ↔
        ∀ x ∈ mid, Even x) := by
  rcases l with _ | ⟨a, xs⟩
  · simp at hl
  · have hxs : xs ≠ [] := by
      intro h
      simp [h] at hl
    have hpos_xs : 0 < xs.length := List.length_pos_iff.mpr hxs
    have hlen_xs : xs.length = xs.dropLast.length + 1 := by
      have h := congrArg List.length (List.dropLast_append_getLast hxs)
      simp only [List.length_append, List.length_singleton] at h
      exact h.symm
    have hlen : (a :: xs).length = xs.dropLast.length + 2 := by
      rw [List.length_cons, hlen_xs]
    have hget (j : ℕ) (hj : j < xs.dropLast.length) (hj1 : j + 1 < (a :: xs).length) :
        (a :: xs)[j + 1]'hj1 = xs.dropLast[j] := by
      apply Option.some.inj
      rw [← List.getElem?_eq_getElem hj1, List.getElem?_cons_succ]
      conv_lhs => rw [← List.dropLast_append_getLast hxs]
      rw [List.getElem?_append_left hj, List.getElem?_eq_getElem hj]
    refine ⟨a, xs.getLast hxs, xs.dropLast, ?_, rfl, ?_, ?_⟩
    · rw [List.cons_append, List.dropLast_append_getLast hxs]
    · apply Option.some.inj
      rw [← List.getElem?_eq_getElem, List.length_cons, Nat.add_sub_cancel,
        ← Nat.sub_add_cancel hpos_xs, List.getElem?_cons_succ, List.getElem?_eq_getElem,
        List.getLast_eq_getElem hxs]
    · constructor
      · intro hev x hx
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
        have hj' : j + 1 < (a :: xs).length := by omega
        rw [← hget j hj hj']
        exact hev ⟨j + 1, hj'⟩ (by simp) (by dsimp; omega)
      · intro hmid i hi0 hil
        rcases i with ⟨i, hi⟩
        obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0.ne'
        have hj : j < xs.dropLast.length := by dsimp at hil; omega
        change Even ((a :: xs)[j + 1]'hi)
        rw [hget j hj hi]
        exact hmid _ (List.getElem_mem hj)

private lemma even_iff_forall_internal_of_append {a b : ℕ} {mid : List ℕ} :
    (∀ i : Fin (a :: mid ++ [b]).length,
      0 < i.1 → i.1 + 1 < (a :: mid ++ [b]).length → Even (a :: mid ++ [b])[i]) ↔
      ∀ x ∈ mid, Even x := by
  have hlen : (a :: mid ++ [b]).length = mid.length + 2 := by simp
  have hget (j : ℕ) (hj : j < mid.length) (hj' : j + 1 < (a :: mid ++ [b]).length) :
      (a :: mid ++ [b])[j + 1]'hj' = mid[j] := by
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem hj', List.cons_append, List.getElem?_cons_succ,
      List.getElem?_append_left hj, List.getElem?_eq_getElem hj]
  constructor
  · intro hev x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
    have hj' : j + 1 < (a :: mid ++ [b]).length := by simp; omega
    rw [← hget j hj hj']
    exact hev ⟨j + 1, hj'⟩ (by simp) (by dsimp; simp; omega)
  · intro hmid ⟨i, hi⟩ hi0 hil
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0.ne'
    have hj : j < mid.length := by dsimp at hil; simp at hil; omega
    change Even ((a :: mid ++ [b])[j + 1]'hi)
    rw [hget j hj hi]
    exact hmid _ (List.getElem_mem hj)

/-- Parity remark for even `n = 2m`: every composition in `C_ie(2m)` of length at least `2`
either has all parts even, or has both its first and last parts odd. -/
theorem cie_even_parity {m : ℕ} (c : CieSet (2 * m)) (hlen : 2 ≤ c.1.blocks.length) :
    (∀ b ∈ c.1.blocks, Even b) ∨
      (Odd c.1.blocks[0] ∧ Odd c.1.blocks[c.1.blocks.length - 1]) := by
  obtain ⟨a, b, mid, hblocks, ha, hb, heq⟩ := list_split_first_last hlen
  have hmid : ∀ x ∈ mid, Even x := heq.mp c.2
  have hsum_mid : Even mid.sum := list_sum_even_of_forall hmid
  have hsum : a + mid.sum + b = 2 * m := by
    have hs := c.1.blocks_sum
    rw [hblocks] at hs
    simpa [List.sum_cons, List.sum_append, add_assoc] using hs
  have hpar : Even (a + b) := by
    rcases hsum_mid with ⟨r, hr⟩
    refine ⟨m - r, ?_⟩
    omega
  rw [Nat.even_add] at hpar
  by_cases hae : Even a
  · left
    have hbe : Even b := hpar.mp hae
    intro x hx
    rw [hblocks] at hx
    simp only [List.mem_cons, List.mem_append, List.mem_nil_iff, or_false] at hx
    rcases hx with (rfl | hx) | rfl
    · exact hae
    · exact hmid x hx
    · exact hbe
  · right
    have hao : Odd a := Nat.not_even_iff_odd.mp hae
    have hbo : Odd b := Nat.not_even_iff_odd.mp fun hbe ↦ hae (hpar.mpr hbe)
    rw [ha, hb]
    exact ⟨hao, hbo⟩

/-- Every composition in `C_ie(2m + 1)` has at least one part. -/
theorem cie_odd_length_pos {m : ℕ} (c : CieSet (2 * m + 1)) : 1 ≤ c.1.blocks.length :=
  c.1.length_pos_of_pos (Nat.succ_pos _)

/-- Parity remark for odd `n = 2m + 1`: every composition in `C_ie(2m + 1)` of length at least `2`
has exactly one odd part among its first and last parts. -/
theorem cie_odd_parity {m : ℕ} (c : CieSet (2 * m + 1)) (hlen : 2 ≤ c.1.blocks.length) :
    Xor (Odd c.1.blocks[0]) (Odd c.1.blocks[c.1.blocks.length - 1]) := by
  obtain ⟨a, b, mid, hblocks, ha, hb, heq⟩ := list_split_first_last hlen
  have hmid : ∀ x ∈ mid, Even x := heq.mp c.2
  have hsum_mid : Even mid.sum := list_sum_even_of_forall hmid
  have hsum : a + mid.sum + b = 2 * m + 1 := by
    have hs := c.1.blocks_sum
    rw [hblocks] at hs
    simpa [List.sum_cons, List.sum_append, add_assoc] using hs
  have hpar : Odd (a + b) := by
    rcases hsum_mid with ⟨r, hr⟩
    refine ⟨m - r, ?_⟩
    omega
  rw [Nat.odd_add] at hpar
  rw [ha, hb]
  by_cases hao : Odd a
  · left
    refine ⟨hao, ?_⟩
    intro hbo
    exact (Nat.not_even_iff_odd.mpr hbo) (hpar.mp hao)
  · right
    have hbo : Odd b := Nat.not_even_iff_odd.mp fun hbe ↦ hao (hpar.mpr hbe)
    exact ⟨hbo, hao⟩

/-! ### 2. MacMahon Conjugation Formula, Doubling/Halving Internal 1s, and `D(n) ≃ C_ie(n)` -/

private def conjBlocks : List ℕ → List ℕ
  | [] => []
  | [x] => List.replicate x 1
  | x :: y :: ys =>
    match conjBlocks (y :: ys) with
    | [] => []
    | z :: zs => List.replicate (x - 1) 1 ++ (z + 1) :: zs

private lemma conjBlocks_ne_nil {l : List ℕ} (hl : l ≠ []) (hpos : ∀ x ∈ l, 0 < x) :
    conjBlocks l ≠ [] := by
  match l with
  | [] => exact absurd rfl hl
  | [x] =>
    have hx : 0 < x := hpos x (by simp)
    simp [conjBlocks, Nat.ne_of_gt hx]
  | x :: y :: ys =>
    have hrec : conjBlocks (y :: ys) ≠ [] :=
      conjBlocks_ne_nil (by simp) (fun z hz ↦ hpos z (by simp [hz]))
    cases h : conjBlocks (y :: ys) with
    | nil => exact absurd h hrec
    | cons z zs => simp [conjBlocks, h]

private lemma conjBlocks_pos {l : List ℕ} (hpos : ∀ x ∈ l, 0 < x) :
    ∀ z ∈ conjBlocks l, 0 < z := by
  match l with
  | [] => simp [conjBlocks]
  | [x] =>
    intro z hz
    simp only [conjBlocks, List.mem_replicate] at hz
    omega
  | x :: y :: ys =>
    have hrec : ∀ w ∈ conjBlocks (y :: ys), 0 < w :=
      conjBlocks_pos (fun w hw ↦ hpos w (by simp [hw]))
    cases h : conjBlocks (y :: ys) with
    | nil =>
      intro z hz
      simp [conjBlocks, h] at hz
    | cons z₀ zs =>
      intro w hw
      simp only [conjBlocks, h, List.mem_append, List.mem_replicate, List.mem_cons] at hw
      rcases hw with ⟨_, rfl⟩ | rfl | hw
      · omega
      · exact Nat.succ_pos z₀
      · exact hrec w (by simp [h, hw])

private lemma conjBlocks_sum {l : List ℕ} (hpos : ∀ x ∈ l, 0 < x) :
    (conjBlocks l).sum = l.sum := by
  match l with
  | [] => simp [conjBlocks]
  | [x] => simp [conjBlocks]
  | x :: y :: ys =>
    have hx : 0 < x := hpos x (by simp)
    have hrec : (conjBlocks (y :: ys)).sum = (y :: ys).sum :=
      conjBlocks_sum (fun w hw ↦ hpos w (by simp [hw]))
    have hne : conjBlocks (y :: ys) ≠ [] :=
      conjBlocks_ne_nil (by simp) (fun w hw ↦ hpos w (by simp [hw]))
    cases h : conjBlocks (y :: ys) with
    | nil => exact absurd h hne
    | cons z zs =>
      simp only [conjBlocks, h, List.sum_append, List.sum_replicate, smul_eq_mul, mul_one,
        List.sum_cons] at hrec ⊢
      omega

private lemma mem_boundaries_iff_exists_take_sum {n : ℕ} (c : Composition n) (k : Fin (n + 1)) :
    k ∈ c.boundaries ↔ ∃ i ≤ c.blocks.length, (c.blocks.take i).sum = k.1 := by
  simp only [Composition.boundaries, Finset.mem_map, Finset.mem_univ, true_and, Fin.ext_iff,
    Composition.boundary]
  constructor
  · rintro ⟨⟨i, hi⟩, hik⟩
    exact ⟨i, Nat.lt_succ_iff.mp hi, hik⟩
  · rintro ⟨i, hi, hik⟩
    exact ⟨⟨i, Nat.lt_succ_of_le hi⟩, hik⟩

private lemma blocks_compl_aux :
    ∀ (l : List ℕ) (n : ℕ) (hpos : ∀ x ∈ l, 0 < x) (hsum : l.sum = n),
      ((⟨l, fun {_} h ↦ hpos _ h, hsum⟩ : Composition n)ᶜ).blocks = conjBlocks l := by
  intro l
  induction l with
  | nil =>
    intro n _ hsum
    subst hsum
    let c₀ : Composition 0 := ⟨[], fun {_} h ↦ by simp at h, rfl⟩
    have hsum0 := (c₀ᶜ).blocks_sum
    have heq : (c₀ᶜ).blocks = [] := by
      rcases h : (c₀ᶜ).blocks with _ | ⟨x, xs⟩
      · rfl
      · have hx := (c₀ᶜ).blocks_pos (by rw [h]; simp : x ∈ (c₀ᶜ).blocks)
        rw [h, List.sum_cons] at hsum0
        omega
    exact heq
  | cons x ls ih =>
    intro n hpos hsum
    cases ls with
    | nil =>
      have hx : 0 < x := hpos x (by simp)
      have hn : x = n := by simpa using hsum
      subst hn
      have hc : (⟨[x], fun {_} h ↦ hpos _ h, hsum⟩ : Composition x) =
          Composition.single x hx := by
        ext1; rfl
      rw [hc]
      have hbd : ((Composition.single x hx)ᶜ).boundaries = (Composition.ones x).boundaries := by
        rw [Composition.boundaries_compl, Composition.boundaries_single hx,
          Composition.boundaries_ones]
        ext k
        simp only [Finset.mem_union, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton,
          Finset.mem_univ, iff_true]
        by_cases h0 : k = 0 <;> by_cases hl : k = Fin.last x <;> simp [h0, hl]
      have heq : (Composition.single x hx)ᶜ = Composition.ones x :=
        (Composition.boundaries_inj).mp hbd
      rw [heq, Composition.ones_blocks, conjBlocks]
    | cons y ys =>
      let ls := y :: ys
      let m := ls.sum
      have hx : 0 < x := hpos x (by simp)
      have hm_pos : 0 < m := by
        have hy : 0 < y := hpos y (by simp)
        change 0 < (y :: ys).sum
        rw [List.sum_cons]
        omega
      have hpos_ls : ∀ w ∈ ls, 0 < w := fun w hw ↦ hpos w (by simp [ls, hw])
      let d : Composition m := ⟨ls, fun {_} h ↦ hpos_ls _ h, rfl⟩
      have hd_compl := ih m hpos_ls rfl
      have hne_d : conjBlocks ls ≠ [] := conjBlocks_ne_nil (by simp) hpos_ls
      rcases hcb : conjBlocks ls with _ | ⟨z, zs⟩
      · exact absurd hcb hne_d
      · have hz : 0 < z := conjBlocks_pos hpos_ls z (by simp [hcb])
        have hd_blocks : (dᶜ).blocks = z :: zs := by rw [hd_compl, hcb]
        have hd_sum : z + zs.sum = m := by
          have := (dᶜ).blocks_sum
          rw [hd_blocks, List.sum_cons] at this
          exact this
        let c : Composition n := ⟨x :: ls, fun {_} h ↦ hpos _ h, hsum⟩
        have hnm : n = x + m := by
          rw [← hsum, List.sum_cons]
        subst hnm
        let c' : Composition (x + m) :=
          ⟨List.replicate (x - 1) 1 ++ (z + 1) :: zs,
            fun {_} hw ↦ by
              simp only [List.mem_append, List.mem_replicate, List.mem_cons] at hw
              rcases hw with ⟨_, rfl⟩ | rfl | hw
              · omega
              · omega
              · exact (dᶜ).blocks_pos (by rw [hd_blocks]; exact List.mem_cons_of_mem z hw),
            by
              simp only [List.sum_append, List.sum_replicate, smul_eq_mul, mul_one, List.sum_cons]
              omega⟩
        have hc'_bd : c'.boundaries = (cᶜ).boundaries := by
          ext k
          rw [Composition.boundaries_compl, Finset.mem_union, Finset.mem_compl,
            Finset.mem_insert, Finset.mem_singleton, mem_boundaries_iff_exists_take_sum c',
            mem_boundaries_iff_exists_take_sum c]
          rcases Nat.eq_zero_or_pos k.1 with hk0 | hkpos
          · have hk_fin : k = 0 := Fin.ext hk0
            subst hk_fin
            simp only [Fin.val_zero, true_or, or_true, iff_true]
            exact ⟨0, Nat.zero_le _, by simp⟩
          · by_cases hk_last : k.1 = x + m
            · have hk_fin : k = Fin.last (x + m) := Fin.ext hk_last
              subst hk_fin
              have hlen_c' : c'.blocks.length ≤ c'.blocks.length := le_rfl
              simp only [Fin.val_last, or_true, iff_true]
              refine ⟨c'.blocks.length, hlen_c', ?_⟩
              rw [List.take_length]
              exact c'.blocks_sum
            · have hk_lt : k.1 < x + m := by omega
              have hne0 : k ≠ 0 := fun h ↦ by simp [h] at hkpos
              have hnel : k ≠ Fin.last (x + m) := fun h ↦ hk_last (congrArg Fin.val h)
              simp only [hne0, hnel, or_self, or_false]
              by_cases hk_le_pred : k.1 ≤ x - 1
              · constructor
                · intro _
                  rintro ⟨i, _, hi⟩
                  rcases i with _ | i
                  · simp at hi; omega
                  · simp only [c, List.take_succ_cons, List.sum_cons] at hi
                    omega
                · intro _
                  refine ⟨k.1, ?_, ?_⟩
                  · simp only [c', List.length_append, List.length_replicate, List.length_cons]
                    omega
                  · rw [show c'.blocks = List.replicate (x - 1) 1 ++ (z + 1) :: zs from rfl,
                      List.take_append_of_le_length (by simp [hk_le_pred]),
                      List.take_replicate, Nat.min_eq_left hk_le_pred, List.sum_replicate,
                      smul_eq_mul, mul_one]
              · have hk_ge_x : x ≤ k.1 := by omega
                by_cases hkx : k.1 = x
                · constructor
                  · rintro ⟨i, hi_len, hi⟩
                    exfalso
                    by_cases hi1 : i ≤ x - 1
                    · rw [show c'.blocks = List.replicate (x - 1) 1 ++ (z + 1) :: zs from rfl,
                        List.take_append_of_le_length (by simp [hi1]), List.take_replicate,
                        Nat.min_eq_left hi1, List.sum_replicate, smul_eq_mul, mul_one] at hi
                      omega
                    · obtain ⟨j, hj⟩ : ∃ j, i = (x - 1) + (j + 1) := ⟨i - x, by omega⟩
                      rw [hj, show c'.blocks = List.replicate (x - 1) 1 ++ (z + 1) :: zs from rfl,
                        List.take_append, List.take_of_length_le (by simp),
                        List.length_replicate, Nat.add_sub_cancel_left,
                        List.sum_append, List.sum_replicate, smul_eq_mul, mul_one,
                        List.take_succ_cons, List.sum_cons] at hi
                      omega
                  · intro hnot
                    exfalso
                    apply hnot
                    refine ⟨1, by simp [c], ?_⟩
                    simp [c, hkx]
                · have hk_gt_x : x < k.1 := by omega
                  let r : Fin (m + 1) := ⟨k.1 - x, by omega⟩
                  have hr_pos : 0 < r.1 := by dsimp [r]; omega
                  have hr_lt : r.1 < m := by dsimp [r]; omega
                  have hr_ne0 : r ≠ 0 := fun h ↦ by simp [r, Fin.ext_iff] at h; omega
                  have hr_nel : r ≠ Fin.last m := fun h ↦ by simp [r, Fin.ext_iff] at h; omega
                  have hc'_iff : (∃ i ≤ c'.blocks.length, (c'.blocks.take i).sum = k.1) ↔
                      r ∈ (dᶜ).boundaries := by
                    rw [mem_boundaries_iff_exists_take_sum (dᶜ) r]
                    constructor
                    · rintro ⟨i, hi_len, hi⟩
                      have hi_gt : x - 1 < i := by
                        by_contra hle
                        have hle' : i ≤ x - 1 := Nat.le_of_not_gt hle
                        rw [show c'.blocks = List.replicate (x - 1) 1 ++ (z + 1) :: zs from rfl,
                          List.take_append_of_le_length (by simp [hle']), List.take_replicate,
                          Nat.min_eq_left hle', List.sum_replicate, smul_eq_mul, mul_one] at hi
                        omega
                      obtain ⟨j, hj⟩ : ∃ j, i = (x - 1) + (j + 1) := ⟨i - x, by omega⟩
                      rw [hj, show c'.blocks = List.replicate (x - 1) 1 ++ (z + 1) :: zs from rfl,
                        List.take_append, List.take_of_length_le (by simp),
                        List.length_replicate, Nat.add_sub_cancel_left,
                        List.sum_append, List.sum_replicate, smul_eq_mul, mul_one,
                        List.take_succ_cons, List.sum_cons] at hi
                      refine ⟨j + 1, ?_, ?_⟩
                      · rw [hd_blocks, List.length_cons]
                        simp only [c', List.length_append, List.length_replicate,
                          List.length_cons] at hi_len
                        omega
                      · rw [hd_blocks, List.take_succ_cons, List.sum_cons]
                        dsimp [r]
                        omega
                    · rintro ⟨i, hi_len, hi⟩
                      rcases i with _ | j
                      · simp at hi
                        omega
                      · refine ⟨(x - 1) + (j + 1), ?_, ?_⟩
                        · simp only [c', List.length_append, List.length_replicate,
                            List.length_cons]
                          rw [hd_blocks, List.length_cons] at hi_len
                          omega
                        · rw [show c'.blocks = List.replicate (x - 1) 1 ++ (z + 1) :: zs from rfl,
                            List.take_append, List.take_of_length_le (by simp),
                            List.length_replicate, Nat.add_sub_cancel_left,
                            List.sum_append, List.sum_replicate, smul_eq_mul, mul_one,
                            List.take_succ_cons, List.sum_cons]
                          rw [hd_blocks, List.take_succ_cons, List.sum_cons] at hi
                          dsimp [r] at hi
                          omega
                  have hc_iff : (∃ i ≤ c.blocks.length, (c.blocks.take i).sum = k.1) ↔
                      r ∈ d.boundaries := by
                    rw [mem_boundaries_iff_exists_take_sum d r]
                    constructor
                    · rintro ⟨i, hi_len, hi⟩
                      rcases i with _ | j
                      · simp at hi; omega
                      · refine ⟨j, ?_, ?_⟩
                        · simp only [c, List.length_cons] at hi_len
                          exact Nat.succ_le_succ_iff.mp hi_len
                        · simp only [c, List.take_succ_cons, List.sum_cons] at hi
                          dsimp [r, d]
                          omega
                    · rintro ⟨j, hj_len, hj⟩
                      refine ⟨j + 1, ?_, ?_⟩
                      · simp only [c, List.length_cons]
                        exact Nat.succ_le_succ hj_len
                      · simp only [c, List.take_succ_cons, List.sum_cons]
                        dsimp [r, d] at hj
                        omega
                  rw [hc'_iff, hc_iff, Composition.boundaries_compl, Finset.mem_union,
                    Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton]
                  simp [hr_ne0, hr_nel]
        have heq_c : c' = cᶜ := Composition.boundaries_inj.mp hc'_bd
        rw [← heq_c]
        change List.replicate (x - 1) 1 ++ (z + 1) :: zs = conjBlocks (x :: y :: ys)
        simp [conjBlocks, ls, hcb]

/-- Explicit recursive block formula for MacMahon's conjugate `cᶜ`. -/
private lemma blocks_compl {n : ℕ} (c : Composition n) :
    (cᶜ).blocks = conjBlocks c.blocks :=
  blocks_compl_aux c.blocks n (fun _ h ↦ c.blocks_pos h) c.blocks_sum

private def doubleOnes : List ℕ → List ℕ
  | [] => []
  | 1 :: xs => 1 :: 1 :: doubleOnes xs
  | x :: xs => x :: doubleOnes xs

private def halveOnes : List ℕ → List ℕ
  | [] => []
  | 1 :: 1 :: xs => 1 :: halveOnes xs
  | x :: xs => x :: halveOnes xs

private lemma doubleOnes_mem {l : List ℕ} (hl : ∀ x ∈ l, x = 1 ∨ x = 2) :
    ∀ x ∈ doubleOnes l, x = 1 ∨ x = 2 := by
  induction l with
  | nil => simp [doubleOnes]
  | cons x xs ih =>
    rcases hl x (by simp) with rfl | rfl
    · intro y hy
      simp only [doubleOnes, List.mem_cons] at hy
      rcases hy with rfl | rfl | hy
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact ih (fun z hz ↦ hl z (by simp [hz])) y hy
    · intro y hy
      simp only [doubleOnes, List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact Or.inr rfl
      · exact ih (fun z hz ↦ hl z (by simp [hz])) y hy

private lemma doubleOnes_count_one {l : List ℕ} (hl : ∀ x ∈ l, x = 1 ∨ x = 2) :
    (doubleOnes l).count 1 = 2 * l.count 1 := by
  induction l with
  | nil => simp [doubleOnes]
  | cons x xs ih =>
    rcases hl x (by simp) with rfl | rfl
    · simp only [doubleOnes, List.count_cons, beq_self_eq_true, ↓reduceIte]
      rw [ih (fun z hz ↦ hl z (by simp [hz]))]
      omega
    · simp only [doubleOnes, List.count_cons]
      rw [ih (fun z hz ↦ hl z (by simp [hz]))]
      norm_num

private lemma doubleOnes_sum {l : List ℕ} (hl : ∀ x ∈ l, x = 1 ∨ x = 2) :
    (doubleOnes l).sum = l.sum + l.count 1 := by
  induction l with
  | nil => simp [doubleOnes]
  | cons x xs ih =>
    rcases hl x (by simp) with rfl | rfl
    · simp only [doubleOnes, List.sum_cons, List.count_cons, beq_self_eq_true, ↓reduceIte]
      rw [ih (fun z hz ↦ hl z (by simp [hz]))]
      omega
    · simp only [doubleOnes, List.sum_cons, List.count_cons_of_ne (by decide : (2 : ℕ) ≠ 1)]
      rw [ih (fun z hz ↦ hl z (by simp [hz]))]
      omega

private lemma halveOnes_doubleOnes {l : List ℕ} (hl : ∀ x ∈ l, x = 1 ∨ x = 2) :
    halveOnes (doubleOnes l) = l := by
  induction l with
  | nil => simp [doubleOnes, halveOnes]
  | cons x xs ih =>
    rcases hl x (by simp) with rfl | rfl
    · simp [doubleOnes, halveOnes, ih (fun z hz ↦ hl z (by simp [hz]))]
    · simp [doubleOnes, halveOnes, ih (fun z hz ↦ hl z (by simp [hz]))]

private lemma doubleOnes_replicate_one (r : ℕ) :
    doubleOnes (List.replicate r 1) = List.replicate (2 * r) 1 := by
  induction r with
  | zero => simp [doubleOnes]
  | succ r ih =>
    rw [List.replicate_succ, doubleOnes, ih, show 2 * (r + 1) = 2 * r + 1 + 1 by omega,
      List.replicate_succ, List.replicate_succ]

private lemma doubleOnes_append {l₁ l₂ : List ℕ} (hl₁ : ∀ x ∈ l₁, x = 1 ∨ x = 2) :
    doubleOnes (l₁ ++ l₂) = doubleOnes l₁ ++ doubleOnes l₂ := by
  induction l₁ with
  | nil => simp [doubleOnes]
  | cons x xs ih =>
    rcases hl₁ x (by simp) with rfl | rfl
    · simp [doubleOnes, ih (fun z hz ↦ hl₁ z (by simp [hz]))]
    · simp [doubleOnes, ih (fun z hz ↦ hl₁ z (by simp [hz]))]

private def splitPrefixOnes : List ℕ → ℕ × List ℕ
  | 1 :: xs =>
    let p := splitPrefixOnes xs
    (p.1 + 1, p.2)
  | xs => (0, xs)

private lemma splitPrefixOnes_spec (l : List ℕ) :
    l = List.replicate (splitPrefixOnes l).1 1 ++ (splitPrefixOnes l).2 ∧
      (splitPrefixOnes l).2.head? ≠ some 1 := by
  induction l with
  | nil => simp [splitPrefixOnes]
  | cons x xs ih =>
    rcases ih with ⟨h1, h2⟩
    cases x with
    | zero => simp [splitPrefixOnes]
    | succ x =>
      cases x with
      | zero =>
        change (1 :: xs = List.replicate ((splitPrefixOnes xs).1 + 1) 1 ++
            (splitPrefixOnes xs).2) ∧ (splitPrefixOnes xs).2.head? ≠ some 1
        refine ⟨?_, h2⟩
        rw [List.replicate_succ, List.cons_append]
        exact congrArg (1 :: ·) h1
      | succ x =>
        simp [splitPrefixOnes]

private lemma splitPrefixOnes_replicate_one_append {a : ℕ} {r : List ℕ}
    (hr : r.head? ≠ some 1) : splitPrefixOnes (List.replicate a 1 ++ r) = (a, r) := by
  induction a with
  | zero =>
    cases r with
    | nil => simp [splitPrefixOnes]
    | cons x xs =>
      have hx : x ≠ 1 := by
        intro h
        subst h
        simp at hr
      rcases x with _ | _ | x
      · simp [splitPrefixOnes]
      · exact absurd rfl hx
      · simp [splitPrefixOnes]
  | succ a ih =>
    rw [List.replicate_succ, List.cons_append]
    simp [splitPrefixOnes, ih]

private def doubleInternalOnesList (l : List ℕ) : List ℕ :=
  let (a, r) := splitPrefixOnes l
  match r with
  | [] => l
  | 2 :: rest =>
    let (t, revMid) := splitPrefixOnes rest.reverse
    match revMid with
    | [] => l
    | 2 :: revMidInner =>
      List.replicate a 1 ++ [2] ++ doubleOnes revMidInner.reverse ++ [2] ++ List.replicate t 1
    | _ => l
  | _ => l

private def halveInternalOnesList (l : List ℕ) : List ℕ :=
  let (a, r) := splitPrefixOnes l
  match r with
  | [] => l
  | 2 :: rest =>
    let (t, revMid) := splitPrefixOnes rest.reverse
    match revMid with
    | [] => l
    | 2 :: revMidInner =>
      List.replicate a 1 ++ [2] ++ halveOnes revMidInner.reverse ++ [2] ++ List.replicate t 1
    | _ => l
  | _ => l

private lemma split_bracket_of_mem_one_two {l : List ℕ} (hl : ∀ x ∈ l, x = 1 ∨ x = 2) :
    (l = List.replicate l.length 1) ∨
      (∃ a t, l = List.replicate a 1 ++ [2] ++ List.replicate t 1) ∨
      (∃ (a t : ℕ) (mid : List ℕ), (∀ x ∈ mid, x = 1 ∨ x = 2) ∧
        l = List.replicate a 1 ++ [2] ++ mid ++ [2] ++ List.replicate t 1) := by
  obtain ⟨h1, h2⟩ := splitPrefixOnes_spec l
  set p := splitPrefixOnes l
  rcases hr : p.2 with _ | ⟨x, rest⟩
  · left
    rw [hr, List.append_nil] at h1
    rw [h1]
    simp
  · have hx : x = 2 := by
      have hmem : x ∈ l := by
        rw [h1, hr]
        simp
      rcases hl x hmem with rfl | rfl
      · exfalso
        apply h2
        simp [hr]
      · rfl
    subst hx
    have hrest_mem : ∀ w ∈ rest, w = 1 ∨ w = 2 := fun w hw ↦ by
      apply hl w
      rw [h1, hr]
      simp [hw]
    obtain ⟨hr1, hr2⟩ := splitPrefixOnes_spec rest.reverse
    set q := splitPrefixOnes rest.reverse
    rcases hq : q.2 with _ | ⟨y, revMid⟩
    · right; left
      rw [hq, List.append_nil] at hr1
      have hrest_eq : rest = List.replicate q.1 1 := by
        have := congrArg List.reverse hr1
        simpa using this
      refine ⟨p.1, q.1, ?_⟩
      rw [h1, hr, hrest_eq, List.append_assoc]
      rfl
    · have hy : y = 2 := by
        have hmem : y ∈ rest := by
          rw [← List.mem_reverse, hr1, hq]
          simp
        rcases hrest_mem y hmem with rfl | rfl
        · exfalso
          apply hr2
          simp [hq]
        · rfl
      subst hy
      right; right
      have hrevMid_mem : ∀ w ∈ revMid.reverse, w = 1 ∨ w = 2 := fun w hw ↦ by
        apply hrest_mem w
        rw [← List.mem_reverse, hr1, hq]
        simp [List.mem_reverse.mp hw]
      have hrest_eq : rest = revMid.reverse ++ [2] ++ List.replicate q.1 1 := by
        rw [hq] at hr1
        have := congrArg List.reverse hr1
        simpa [List.reverse_append, List.append_assoc] using this
      refine ⟨p.1, q.1, revMid.reverse, hrevMid_mem, ?_⟩
      rw [h1, hr, hrest_eq]
      simp [List.append_assoc]

private lemma doubleInternalOnesList_replicate_one (n : ℕ) :
    doubleInternalOnesList (List.replicate n 1) = List.replicate n 1 := by
  have hsp := splitPrefixOnes_replicate_one_append (a := n) (r := []) (by simp)
  rw [List.append_nil] at hsp
  simp [doubleInternalOnesList, hsp]

private lemma halveInternalOnesList_replicate_one (n : ℕ) :
    halveInternalOnesList (List.replicate n 1) = List.replicate n 1 := by
  have hsp := splitPrefixOnes_replicate_one_append (a := n) (r := []) (by simp)
  rw [List.append_nil] at hsp
  simp [halveInternalOnesList, hsp]

private lemma doubleInternalOnesList_single_two (a t : ℕ) :
    doubleInternalOnesList (List.replicate a 1 ++ [2] ++ List.replicate t 1) =
      List.replicate a 1 ++ [2] ++ List.replicate t 1 := by
  have hsp1 := splitPrefixOnes_replicate_one_append (a := a)
    (r := 2 :: List.replicate t 1) (by simp)
  have hsp2 := splitPrefixOnes_replicate_one_append (a := t) (r := []) (by simp)
  rw [List.append_nil] at hsp2
  dsimp [doubleInternalOnesList]
  rw [show List.replicate a 1 ++ [2] ++ List.replicate t 1 =
    List.replicate a 1 ++ (2 :: List.replicate t 1) from by simp [List.append_assoc]]
  rw [hsp1]
  dsimp only
  simp [hsp2]

private lemma halveInternalOnesList_single_two (a t : ℕ) :
    halveInternalOnesList (List.replicate a 1 ++ [2] ++ List.replicate t 1) =
      List.replicate a 1 ++ [2] ++ List.replicate t 1 := by
  have hsp1 := splitPrefixOnes_replicate_one_append (a := a)
    (r := 2 :: List.replicate t 1) (by simp)
  have hsp2 := splitPrefixOnes_replicate_one_append (a := t) (r := []) (by simp)
  rw [List.append_nil] at hsp2
  dsimp [halveInternalOnesList]
  rw [show List.replicate a 1 ++ [2] ++ List.replicate t 1 =
    List.replicate a 1 ++ (2 :: List.replicate t 1) from by simp [List.append_assoc]]
  rw [hsp1]
  dsimp only
  simp [hsp2]

private lemma doubleInternalOnesList_bracket (a t : ℕ) (mid : List ℕ) :
    doubleInternalOnesList (List.replicate a 1 ++ [2] ++ mid ++ [2] ++ List.replicate t 1) =
      List.replicate a 1 ++ [2] ++ doubleOnes mid ++ [2] ++ List.replicate t 1 := by
  have hsp1 := splitPrefixOnes_replicate_one_append (a := a)
    (r := 2 :: (mid ++ [2] ++ List.replicate t 1)) (by simp)
  have hsp2 := splitPrefixOnes_replicate_one_append (a := t)
    (r := 2 :: mid.reverse) (by simp)
  dsimp [doubleInternalOnesList]
  rw [show List.replicate a 1 ++ [2] ++ mid ++ [2] ++ List.replicate t 1 =
    List.replicate a 1 ++ (2 :: (mid ++ [2] ++ List.replicate t 1)) from by
      simp [List.append_assoc]]
  rw [hsp1]
  have hrev : (mid ++ [2] ++ List.replicate t 1).reverse =
      List.replicate t 1 ++ (2 :: mid.reverse) := by
    simp [List.append_assoc]
  simp only [hrev, hsp2, List.reverse_reverse]

private lemma halveInternalOnesList_bracket (a t : ℕ) (mid : List ℕ) :
    halveInternalOnesList (List.replicate a 1 ++ [2] ++ mid ++ [2] ++ List.replicate t 1) =
      List.replicate a 1 ++ [2] ++ halveOnes mid ++ [2] ++ List.replicate t 1 := by
  have hsp1 := splitPrefixOnes_replicate_one_append (a := a)
    (r := 2 :: (mid ++ [2] ++ List.replicate t 1)) (by simp)
  have hsp2 := splitPrefixOnes_replicate_one_append (a := t)
    (r := 2 :: mid.reverse) (by simp)
  dsimp [halveInternalOnesList]
  rw [show List.replicate a 1 ++ [2] ++ mid ++ [2] ++ List.replicate t 1 =
    List.replicate a 1 ++ (2 :: (mid ++ [2] ++ List.replicate t 1)) from by
      simp [List.append_assoc]]
  rw [hsp1]
  have hrev : (mid ++ [2] ++ List.replicate t 1).reverse =
      List.replicate t 1 ++ (2 :: mid.reverse) := by
    simp [List.append_assoc]
  simp only [hrev, hsp2, List.reverse_reverse]

private lemma doubleInternalOnesList_mem {l : List ℕ} (hl : ∀ x ∈ l, x = 1 ∨ x = 2) :
    ∀ x ∈ doubleInternalOnesList l, x = 1 ∨ x = 2 := by
  rcases split_bracket_of_mem_one_two hl with h1 | ⟨a, t, h2⟩ | ⟨a, t, mid, hmid, h3⟩
  · rw [h1, doubleInternalOnesList_replicate_one]
    intro x hx
    exact hl x (h1 ▸ hx)
  · rw [h2, doubleInternalOnesList_single_two]
    intro x hx
    exact hl x (h2 ▸ hx)
  · rw [h3, doubleInternalOnesList_bracket]
    intro x hx
    simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hx
    rcases hx with (((⟨_, rfl⟩ | rfl) | hx) | rfl) | ⟨_, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact doubleOnes_mem hmid x hx
    · exact Or.inr rfl
    · exact Or.inl rfl

private lemma doubleInternalOnesList_sum_and_water {l : List ℕ}
    (hl : ∀ x ∈ l, x = 1 ∨ x = 2) :
    (doubleInternalOnesList l).sum = l.sum + waterCellsList l ∧
      waterCellsList (doubleInternalOnesList l) = 2 * waterCellsList l := by
  rcases split_bracket_of_mem_one_two hl with h1 | ⟨a, t, h2⟩ | ⟨a, t, mid, hmid, h3⟩
  · rw [h1, doubleInternalOnesList_replicate_one, waterCellsList_replicate_one]
    simp
  · rw [h2, doubleInternalOnesList_single_two, waterCellsList_single_two]
    simp
  · rw [h3, doubleInternalOnesList_bracket, waterCellsList_bracket_two hmid,
      waterCellsList_bracket_two (doubleOnes_mem hmid), doubleOnes_count_one hmid]
    have hs := doubleOnes_sum hmid
    refine ⟨?_, rfl⟩
    simp only [List.sum_append, List.sum_replicate, smul_eq_mul, List.sum_singleton, hs]
    omega

private lemma halveInternalOnesList_doubleInternalOnesList {l : List ℕ}
    (hl : ∀ x ∈ l, x = 1 ∨ x = 2) :
    halveInternalOnesList (doubleInternalOnesList l) = l := by
  rcases split_bracket_of_mem_one_two hl with h1 | ⟨a, t, h2⟩ | ⟨a, t, mid, hmid, h3⟩
  · rw [h1, doubleInternalOnesList_replicate_one, halveInternalOnesList_replicate_one]
  · rw [h2, doubleInternalOnesList_single_two, halveInternalOnesList_single_two]
  · rw [h3, doubleInternalOnesList_bracket, halveInternalOnesList_bracket,
      halveOnes_doubleOnes hmid]

private lemma conjBlocks_replicate_one (n : ℕ) :
    conjBlocks (List.replicate n 1) = if n = 0 then [] else [n] := by
  induction n with
  | zero => simp [conjBlocks]
  | succ n ih =>
    cases n with
    | zero => simp [conjBlocks]
    | succ n =>
      rw [List.replicate_succ]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at ih ⊢
      have htail : List.replicate (n + 1) 1 = 1 :: List.replicate n 1 := List.replicate_succ
      rw [htail]
      change (match conjBlocks (1 :: List.replicate n 1) with
          | [] => []
          | z :: zs => List.replicate (1 - 1) 1 ++ (z + 1) :: zs) = [n + 2]
      rw [← htail, ih]
      simp

private lemma conjBlocks_single_two (a t : ℕ) :
    conjBlocks (List.replicate a 1 ++ [2] ++ List.replicate t 1) = [a + 1, t + 1] := by
  have hbase : conjBlocks ([2] ++ List.replicate t 1) = [1, t + 1] := by
    cases t with
    | zero => simp [conjBlocks]
    | succ t =>
      have hrep : List.replicate (t + 1) 1 = 1 :: List.replicate t 1 := List.replicate_succ
      rw [List.singleton_append, hrep]
      change (match conjBlocks (1 :: List.replicate t 1) with
          | [] => []
          | z :: zs => List.replicate (2 - 1) 1 ++ (z + 1) :: zs) = [1, t + 2]
      rw [← hrep, conjBlocks_replicate_one (t + 1)]
      simp
  induction a with
  | zero => simpa using hbase
  | succ a ih =>
    have heq : List.replicate (a + 1) 1 ++ [2] ++ List.replicate t 1 =
        1 :: (List.replicate a 1 ++ [2] ++ List.replicate t 1) := by
      simp [List.replicate_succ, List.append_assoc]
    rw [heq]
    have hnon : ∃ y ys, List.replicate a 1 ++ [2] ++ List.replicate t 1 = y :: ys := by
      cases a with
      | zero => exact ⟨2, List.replicate t 1, rfl⟩
      | succ a => exact ⟨1, List.replicate a 1 ++ [2] ++ List.replicate t 1, by
        simp [List.replicate_succ, List.append_assoc]⟩
    rcases hnon with ⟨y, ys, hy⟩
    rw [hy] at ih ⊢
    simp [conjBlocks, ih]

private lemma conjBlocks_doubleOnes_aux (t : ℕ) :
    ∀ mid : List ℕ, (∀ x ∈ mid, x = 1 ∨ x = 2) →
      ∃ (y : ℕ) (mid_even : List ℕ), Odd y ∧ (∀ z ∈ mid_even, Even z ∧ 0 < z) ∧
        conjBlocks (doubleOnes mid ++ [2] ++ List.replicate t 1) = y :: mid_even ++ [t + 1] := by
  intro mid hmid
  induction mid with
  | nil =>
    refine ⟨1, [], by simp, fun _ h ↦ by simp at h, ?_⟩
    simpa [doubleOnes] using conjBlocks_single_two 0 t
  | cons x xs ih =>
    obtain ⟨y, mid_even, hy, heven, heq⟩ := ih (fun w hw ↦ hmid w (by simp [hw]))
    have hne : doubleOnes xs ++ [2] ++ List.replicate t 1 ≠ [] := by simp
    rcases hx_list : doubleOnes xs ++ [2] ++ List.replicate t 1 with _ | ⟨u, us⟩
    · exact absurd hx_list hne
    · rw [hx_list] at heq
      rcases hmid x (by simp) with rfl | rfl
      · refine ⟨y + 2, mid_even, ?_, heven, ?_⟩
        · rcases hy with ⟨r, hr⟩
          exact ⟨r + 1, by omega⟩
        · have hstep1 : conjBlocks (1 :: u :: us) = (y + 1) :: mid_even ++ [t + 1] := by
            simp [conjBlocks, heq]
          simp only [doubleOnes, List.cons_append]
          change (match conjBlocks (1 :: (doubleOnes xs ++ [2] ++ List.replicate t 1)) with
              | [] => []
              | z :: zs => List.replicate (1 - 1) 1 ++ (z + 1) :: zs) =
            (y + 2) :: mid_even ++ [t + 1]
          rw [hx_list, hstep1]
          simp
      · refine ⟨1, (y + 1) :: mid_even, by simp, ?_, ?_⟩
        · intro z hz
          simp only [List.mem_cons] at hz
          rcases hz with rfl | hz
          · rcases hy with ⟨r, hr⟩
            exact ⟨⟨r + 1, by omega⟩, by omega⟩
          · exact heven z hz
        · simp only [doubleOnes, List.cons_append]
          rw [hx_list]
          simp [conjBlocks, heq]

private lemma conjBlocks_prepend_ones {a : ℕ} {l : List ℕ} (hl : l ≠ []) {y : ℕ} {ys : List ℕ}
    (hc : conjBlocks l = y :: ys) :
    conjBlocks (List.replicate a 1 ++ l) = (y + a) :: ys := by
  induction a generalizing y ys with
  | zero => simpa using hc
  | succ a ih =>
    rw [List.replicate_succ, List.cons_append]
    rcases hl_eq : List.replicate a 1 ++ l with _ | ⟨u, us⟩
    · simp only [List.append_eq_nil_iff] at hl_eq
      exact absurd hl_eq.2 hl
    · have hrec := ih hc
      rw [hl_eq] at hrec
      change (match conjBlocks (u :: us) with
          | [] => []
          | z :: zs => List.replicate (1 - 1) 1 ++ (z + 1) :: zs) = (y + (a + 1)) :: ys
      rw [hrec]
      simp [add_assoc]

private lemma conjBlocks_doubleOnes_bracket (a t : ℕ) (mid : List ℕ)
    (hmid : ∀ x ∈ mid, x = 1 ∨ x = 2) :
    ∃ (mid_even : List ℕ), (∀ z ∈ mid_even, Even z) ∧
      conjBlocks (List.replicate a 1 ++ [2] ++ doubleOnes mid ++ [2] ++ List.replicate t 1) =
        (a + 1) :: mid_even ++ [t + 1] := by
  obtain ⟨y, mid_even, hy, heven, heq⟩ := conjBlocks_doubleOnes_aux t mid hmid
  have hne : doubleOnes mid ++ [2] ++ List.replicate t 1 ≠ [] := by simp
  rcases hx_list : doubleOnes mid ++ [2] ++ List.replicate t 1 with _ | ⟨u, us⟩
  · exact absurd hx_list hne
  · rw [hx_list] at heq
    have htwo : conjBlocks (2 :: doubleOnes mid ++ [2] ++ List.replicate t 1) =
        1 :: (y + 1) :: mid_even ++ [t + 1] := by
      have harg : (2 :: doubleOnes mid ++ [2] ++ List.replicate t 1) = 2 :: u :: us := by
        simpa [List.cons_append, List.append_assoc] using congrArg (2 :: ·) hx_list
      rw [harg]
      simp [conjBlocks, heq]
    have hpre := conjBlocks_prepend_ones (a := a)
      (l := 2 :: doubleOnes mid ++ [2] ++ List.replicate t 1) (by simp) htwo
    refine ⟨(y + 1) :: mid_even, ?_, ?_⟩
    · intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl | hz
      · rcases hy with ⟨r, hr⟩
        exact ⟨r + 1, by omega⟩
      · exact (heven z hz).1
    · rw [show List.replicate a 1 ++ [2] ++ doubleOnes mid ++ [2] ++ List.replicate t 1 =
        List.replicate a 1 ++ (2 :: doubleOnes mid ++ [2] ++ List.replicate t 1) from by
          simp [List.append_assoc]]
      rw [hpre]
      simp [add_comm]

private lemma conjBlocks_even_mid_aux (b : ℕ) (hb : 0 < b) :
    ∀ mid : List ℕ, mid ≠ [] → (∀ z ∈ mid, Even z ∧ 0 < z) →
      ∃ mid₀ : List ℕ, (∀ x ∈ mid₀, x = 1 ∨ x = 2) ∧
        conjBlocks (mid ++ [b]) = 1 :: doubleOnes mid₀ ++ [2] ++ List.replicate (b - 1) 1 := by
  intro mid hne hmid
  induction mid with
  | nil => exact absurd rfl hne
  | cons z zs ih =>
    have hz := hmid z (by simp)
    rcases hz.1 with ⟨r', hr'⟩
    have hr_pos : 1 ≤ r' := by omega
    let r := r' - 1
    have hz_eq : z = 2 * r + 2 := by omega
    cases zs with
    | nil =>
      refine ⟨List.replicate r 1, fun x hx ↦ Or.inl (List.mem_replicate.mp hx).2, ?_⟩
      have hcb : conjBlocks [z, b] =
          List.replicate (z - 1) 1 ++ [2] ++ List.replicate (b - 1) 1 := by
        change (match conjBlocks [b] with
            | [] => []
            | w :: ws => List.replicate (z - 1) 1 ++ (w + 1) :: ws) =
          List.replicate (z - 1) 1 ++ [2] ++ List.replicate (b - 1) 1
        rw [conjBlocks]
        have hrep : List.replicate b 1 = 1 :: List.replicate (b - 1) 1 := by
          obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
          exact List.replicate_succ
        rw [hrep]
        simp [List.append_assoc]
      rw [List.singleton_append, hcb, doubleOnes_replicate_one,
        show z - 1 = 2 * r + 1 by omega, List.replicate_succ (n := 2 * r)]
    | cons z' zs' =>
      obtain ⟨mid₀', hmid₀', heq⟩ := ih (by simp) (fun w hw ↦ hmid w (by simp [hw]))
      refine ⟨List.replicate r 1 ++ 2 :: mid₀', ?_, ?_⟩
      · intro x hx
        simp only [List.mem_append, List.mem_replicate, List.mem_cons] at hx
        rcases hx with ⟨_, rfl⟩ | rfl | hx
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact hmid₀' x hx
      · have hstep : conjBlocks (z :: ((z' :: zs') ++ [b])) =
            List.replicate (z - 1) 1 ++ 2 :: doubleOnes mid₀' ++ [2] ++
              List.replicate (b - 1) 1 := by
          change (match conjBlocks ((z' :: zs') ++ [b]) with
              | [] => []
              | w :: ws => List.replicate (z - 1) 1 ++ (w + 1) :: ws) =
            List.replicate (z - 1) 1 ++ 2 :: doubleOnes mid₀' ++ [2] ++ List.replicate (b - 1) 1
          rw [heq]
          simp [List.append_assoc]
        have hd2 : doubleOnes (2 :: mid₀') = 2 :: doubleOnes mid₀' := rfl
        rw [List.cons_append, hstep,
          doubleOnes_append (fun _ h ↦ (List.mem_replicate.mp h).2 ▸ Or.inl rfl),
          doubleOnes_replicate_one, hd2, show z - 1 = 2 * r + 1 by omega,
          List.replicate_succ (n := 2 * r)]
        simp [List.append_assoc]

private lemma conjBlocks_cie_decomp {n : ℕ} (d : CieSet n) :
    (conjBlocks d.1.blocks = List.replicate n 1) ∨
      (∃ a t, conjBlocks d.1.blocks = List.replicate a 1 ++ [2] ++ List.replicate t 1) ∨
      (∃ (a t : ℕ) (mid₀ : List ℕ), (∀ x ∈ mid₀, x = 1 ∨ x = 2) ∧
        conjBlocks d.1.blocks =
          List.replicate a 1 ++ [2] ++ doubleOnes mid₀ ++ [2] ++ List.replicate t 1) := by
  by_cases hlen : d.1.blocks.length ≤ 1
  · left
    rcases hl : d.1.blocks with _ | ⟨x, xs⟩
    · have hn0 : n = 0 := by simpa [hl] using d.1.blocks_sum.symm
      subst hn0
      simp [conjBlocks]
    · have hxs : xs = [] := by
        rw [hl, List.length_cons] at hlen
        exact List.length_eq_zero_iff.mp (by omega)
      subst hxs
      have hxn : x = n := by simpa [hl] using d.1.blocks_sum
      subst hxn
      simp [conjBlocks]
  · have hlen2 : 2 ≤ d.1.blocks.length := Nat.lt_of_not_ge hlen
    obtain ⟨a, b, mid, hblocks, _, _, heq⟩ := list_split_first_last hlen2
    have ha : 0 < a := d.1.blocks_pos (by rw [hblocks]; simp)
    have hb : 0 < b := d.1.blocks_pos (by rw [hblocks]; simp)
    have hmid_even : ∀ z ∈ mid, Even z ∧ 0 < z := fun z hz ↦
      ⟨heq.mp d.2 z hz, d.1.blocks_pos (by rw [hblocks]; simp [hz])⟩
    cases mid with
    | nil =>
      right; left
      refine ⟨a - 1, b - 1, ?_⟩
      have hcb : conjBlocks [a, b] =
          List.replicate (a - 1) 1 ++ [2] ++ List.replicate (b - 1) 1 := by
        change (match conjBlocks [b] with
            | [] => []
            | w :: ws => List.replicate (a - 1) 1 ++ (w + 1) :: ws) =
          List.replicate (a - 1) 1 ++ [2] ++ List.replicate (b - 1) 1
        rw [conjBlocks]
        obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
        rw [List.replicate_succ]
        simp [List.append_assoc]
      rw [hblocks]
      simpa using hcb
    | cons z zs =>
      right; right
      obtain ⟨mid₀, hmid₀, hcb⟩ := conjBlocks_even_mid_aux b hb (z :: zs) (by simp) hmid_even
      refine ⟨a - 1, b - 1, mid₀, hmid₀, ?_⟩
      have hstep : conjBlocks (a :: ((z :: zs) ++ [b])) =
          List.replicate (a - 1) 1 ++ 2 :: doubleOnes mid₀ ++ [2] ++ List.replicate (b - 1) 1 := by
        change (match conjBlocks ((z :: zs) ++ [b]) with
            | [] => []
            | w :: ws => List.replicate (a - 1) 1 ++ (w + 1) :: ws) =
          List.replicate (a - 1) 1 ++ 2 :: doubleOnes mid₀ ++ [2] ++ List.replicate (b - 1) 1
        rw [hcb]
        simp [List.append_assoc]
      rw [hblocks]
      simpa [List.append_assoc] using hstep

private lemma forall_internal_even_of_eq {l₁ l₂ : List ℕ} (h : l₁ = l₂)
    (h2 : ∀ i : Fin l₂.length, 0 < i.1 → i.1 + 1 < l₂.length → Even l₂[i]) :
    ∀ i : Fin l₁.length, 0 < i.1 → i.1 + 1 < l₁.length → Even l₁[i] := by
  subst h
  exact h2

private lemma doubleInternalOnesList_toCie {n : ℕ} (x : DSet n) :
    ∀ i : Fin (conjBlocks (doubleInternalOnesList x.2.1.toComposition.blocks)).length,
      0 < i.1 →
      i.1 + 1 < (conjBlocks (doubleInternalOnesList x.2.1.toComposition.blocks)).length →
      Even (conjBlocks (doubleInternalOnesList x.2.1.toComposition.blocks))[i] := by
  have hl : ∀ y ∈ x.2.1.toComposition.blocks, y = 1 ∨ y = 2 :=
    fun _ h ↦ boundedTwo_mem_one_or_two x.2.1 h
  rcases split_bracket_of_mem_one_two hl with h1 | ⟨a, t, h2⟩ | ⟨a, t, mid, hmid, h3⟩
  · refine forall_internal_even_of_eq
      (by rw [h1, doubleInternalOnesList_replicate_one, conjBlocks_replicate_one]) ?_
    intro i hi0 hil
    split_ifs at hil with hlen
    · simp at hil
    · simp at hil
  · refine forall_internal_even_of_eq
      (by rw [h2, doubleInternalOnesList_single_two, conjBlocks_single_two]) ?_
    intro i hi0 hil
    simp at hil; omega
  · obtain ⟨mid_even, heven, hcb⟩ := conjBlocks_doubleOnes_bracket a t mid hmid
    refine forall_internal_even_of_eq
      (by rw [h3, doubleInternalOnesList_bracket, hcb]) ?_
    exact even_iff_forall_internal_of_append.mpr heven

private lemma cie_compl_halve_sum_water {n : ℕ} (d : CieSet n) :
    let e := (d.1)ᶜ
    let l := halveInternalOnesList e.blocks
    (∀ x ∈ l, x = 1 ∨ x = 2) ∧
      waterCellsList l ≤ n ∧
      l.sum = n - waterCellsList l := by
  intro e l
  have he : e.blocks = conjBlocks d.1.blocks := blocks_compl d.1
  rcases conjBlocks_cie_decomp d with h1 | ⟨a, t, h2⟩ | ⟨a, t, mid₀, hmid₀, h3⟩
  · have hl : l = List.replicate n 1 := by
      dsimp [l]
      rw [he, h1, halveInternalOnesList_replicate_one]
    rw [hl, waterCellsList_replicate_one]
    exact ⟨fun _ h ↦ Or.inl (List.mem_replicate.mp h).2, Nat.zero_le n, by simp⟩
  · have hl : l = List.replicate a 1 ++ [2] ++ List.replicate t 1 := by
      dsimp [l]
      rw [he, h2, halveInternalOnesList_single_two]
    have hsum : (List.replicate a 1 ++ [2] ++ List.replicate t 1).sum = n := by
      rw [← h2, ← he]
      exact e.blocks_sum
    rw [hl, waterCellsList_single_two]
    refine ⟨fun x hx ↦ ?_, Nat.zero_le n, by simpa using hsum⟩
    simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hx
    rcases hx with (⟨_, rfl⟩ | rfl) | ⟨_, rfl⟩ <;> simp
  · have hl : l = List.replicate a 1 ++ [2] ++ mid₀ ++ [2] ++ List.replicate t 1 := by
      dsimp [l]
      rw [he, h3, halveInternalOnesList_bracket, halveOnes_doubleOnes hmid₀]
    have hsum_e :
        (List.replicate a 1 ++ [2] ++ doubleOnes mid₀ ++ [2] ++ List.replicate t 1).sum = n := by
      rw [← h3, ← he]
      exact e.blocks_sum
    have hw : waterCellsList l = mid₀.count 1 := by
      rw [hl]
      exact waterCellsList_bracket_two hmid₀
    have hsum_mid : (doubleOnes mid₀).sum = mid₀.sum + mid₀.count 1 := doubleOnes_sum hmid₀
    have hmem : ∀ x ∈ l, x = 1 ∨ x = 2 := by
      rw [hl]
      intro x hx
      simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hx
      rcases hx with (((⟨_, rfl⟩ | rfl) | hx) | rfl) | ⟨_, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact hmid₀ x hx
      · exact Or.inr rfl
      · exact Or.inl rfl
    have hsum_l : l.sum + mid₀.count 1 = n := by
      rw [hl]
      simp only [List.sum_append, List.sum_replicate, smul_eq_mul, List.sum_singleton] at hsum_e ⊢
      omega
    rw [hw]
    refine ⟨hmem, by omega, by omega⟩

private lemma doubleInternalOnesList_halve_cie {n : ℕ} (d : CieSet n) :
    doubleInternalOnesList (halveInternalOnesList ((d.1)ᶜ).blocks) = ((d.1)ᶜ).blocks := by
  have he : ((d.1)ᶜ).blocks = conjBlocks d.1.blocks := blocks_compl d.1
  rcases conjBlocks_cie_decomp d with h1 | ⟨a, t, h2⟩ | ⟨a, t, mid₀, hmid₀, h3⟩
  · rw [he, h1, halveInternalOnesList_replicate_one, doubleInternalOnesList_replicate_one]
  · rw [he, h2, halveInternalOnesList_single_two, doubleInternalOnesList_single_two]
  · rw [he, h3, halveInternalOnesList_bracket, halveOnes_doubleOnes hmid₀,
      doubleInternalOnesList_bracket]

private lemma dSet_ext {n : ℕ} {x y : DSet n} (h1 : x.1 = y.1)
    (h2 : x.2.1.toComposition.blocks = y.2.1.toComposition.blocks) : x = y := by
  rcases x with ⟨k1, ⟨c1, hc1⟩⟩
  rcases y with ⟨k2, ⟨c2, hc2⟩⟩
  dsimp at h1 h2
  subst h1
  congr 1
  exact Subtype.ext (BoundedComposition.ext_blocks h2)

/-- Explicit bijection `D(n) ≃ C_ie(n)` establishing `d(n) = c_ie(n)` (`Theorem dp`).
Given `⟨k, c⟩ ∈ D(n)`, each internal `1` beneath a water cell is doubled to obtain a composition
in `W(n, 2k)` whose MacMahon conjugate lies in `C_ie(n)`. -/
def dEquivCie (n : ℕ) : DSet n ≃ CieSet n where
  toFun x :=
    let l := doubleInternalOnesList x.2.1.toComposition.blocks
    have hl_mem : ∀ y ∈ x.2.1.toComposition.blocks, y = 1 ∨ y = 2 :=
      fun _ h ↦ boundedTwo_mem_one_or_two x.2.1 h
    have hsw := doubleInternalOnesList_sum_and_water hl_mem
    have hsum_l : l.sum = n := by
      rw [hsw.1, x.2.1.toComposition.blocks_sum, ← waterCells_def, x.2.2]
      have hk : x.1.1 ≤ n := Nat.le_of_lt_succ x.1.isLt
      omega
    let c' : Composition n :=
      ⟨l, fun {_} hb ↦ (doubleInternalOnesList_mem hl_mem _ hb).elim
        (fun h ↦ h ▸ by omega) (fun h ↦ h ▸ by omega), hsum_l⟩
    ⟨c'ᶜ, forall_internal_even_of_eq (blocks_compl c') (doubleInternalOnesList_toCie x)⟩
  invFun d :=
    let l := halveInternalOnesList ((d.1)ᶜ).blocks
    have hsw := cie_compl_halve_sum_water d
    let k := waterCellsList l
    have hk_lt : k < n + 1 := Nat.lt_succ_of_le hsw.2.1
    let c : WSet (n - k) k :=
      ⟨mkBoundedTwo l hsw.1 hsw.2.2, by rw [waterCells_def, blocks_mkBoundedTwo]⟩
    ⟨⟨k, hk_lt⟩, c⟩
  left_inv x := by
    rcases x with ⟨⟨k, hk⟩, ⟨c, hc⟩⟩
    have hl_mem : ∀ y ∈ c.toComposition.blocks, y = 1 ∨ y = 2 :=
      fun _ h ↦ boundedTwo_mem_one_or_two c h
    have hk_eq : waterCellsList (halveInternalOnesList
        (doubleInternalOnesList c.toComposition.blocks)) = k := by
      rw [halveInternalOnesList_doubleInternalOnesList hl_mem, ← waterCells_def, hc]
    have hblocks_eq : halveInternalOnesList (doubleInternalOnesList c.toComposition.blocks) =
        c.toComposition.blocks := halveInternalOnesList_doubleInternalOnesList hl_mem
    dsimp only
    refine dSet_ext (Fin.ext ?_) ?_
    · simpa [compl_compl] using hk_eq
    · simpa [compl_compl] using hblocks_eq
  right_inv d := by
    dsimp only
    apply Subtype.ext
    have hsw := cie_compl_halve_sum_water d
    have he_mem : ∀ x ∈ halveInternalOnesList ((d.1)ᶜ).blocks, x = 1 ∨ x = 2 := hsw.1
    have hsum_dbl :
        (doubleInternalOnesList (halveInternalOnesList ((d.1)ᶜ).blocks)).sum = n := by
      rw [doubleInternalOnesList_halve_cie d]
      exact (d.1)ᶜ.blocks_sum
    have hpos_dbl : ∀ {b}, b ∈ doubleInternalOnesList (halveInternalOnesList ((d.1)ᶜ).blocks) →
        0 < b := fun hb ↦ (doubleInternalOnesList_mem he_mem _ hb).elim
      (fun h ↦ h ▸ by omega) (fun h ↦ h ▸ by omega)
    have hgoal_c : ∀ h1 h2, (⟨doubleInternalOnesList (halveInternalOnesList ((d.1)ᶜ).blocks),
        h1, h2⟩ : Composition n)ᶜ = d.1 := by
      intro h1 h2
      have hc' : (⟨doubleInternalOnesList (halveInternalOnesList ((d.1)ᶜ).blocks),
          h1, h2⟩ : Composition n) = (d.1)ᶜ := by
        ext1
        exact doubleInternalOnesList_halve_cie d
      rw [hc', compl_compl]
    exact hgoal_c _ _

/-- Equality `d(n) = c_ie(n)` between water-cell diagonal sums and internal-even compositions
(`Theorem dp`). -/
theorem d_eq_cie (n : ℕ) : d n = cie n := by
  rw [d_eq_card_DSet, cie_def]
  exact Fintype.card_congr (dEquivCie n)

private lemma dEquivCie_blocks {n : ℕ} (x : DSet n) :
    (dEquivCie n x).1.blocks =
      conjBlocks (doubleInternalOnesList x.2.1.toComposition.blocks) := by
  dsimp [dEquivCie]
  exact blocks_compl _

/-- Helper constructor for elements of `DSet n`. -/
@[expose] def mkDSet {n : ℕ} (k : ℕ) (hk : k < n + 1) (l : List ℕ) (hl : ∀ b ∈ l, b = 1 ∨ b = 2)
    (hsum : l.sum = n - k) (hw : waterCellsList l = k) : DSet n :=
  ⟨⟨k, hk⟩, ⟨mkBoundedTwo l hl hsum, by rw [waterCells_def, blocks_mkBoundedTwo]; exact hw⟩⟩

private lemma dEquivCie_mkDSet_blocks {n k : ℕ} (hk : k < n + 1) (l : List ℕ)
    (hl : ∀ b ∈ l, b = 1 ∨ b = 2) (hsum : l.sum = n - k) (hw : waterCellsList l = k) :
    (dEquivCie n (mkDSet k hk l hl hsum hw)).1.blocks =
      conjBlocks (doubleInternalOnesList l) := by
  rw [dEquivCie_blocks]
  rfl

/-- Concrete verification of all `11` correspondences shown in `Table dbij` (`n = 8`). -/
theorem table_dbij :
    (dEquivCie 8 (mkDSet 0 (by decide) [2, 2, 2, 2] (by decide) (by decide) (by decide))).1.blocks =
      [1, 2, 2, 2, 1] ∧
    (dEquivCie 8 (mkDSet 0 (by decide) [1, 2, 2, 1, 1, 1] (by decide) (by decide)
      (by decide))).1.blocks = [2, 2, 4] ∧
    (dEquivCie 8 (mkDSet 0 (by decide) [1, 1, 2, 1, 1, 1, 1] (by decide) (by decide)
      (by decide))).1.blocks = [3, 5] ∧
    (dEquivCie 8 (mkDSet 0 (by decide) [1, 1, 1, 1, 2, 2] (by decide) (by decide)
      (by decide))).1.blocks = [5, 2, 1] ∧
    (dEquivCie 8 (mkDSet 0 (by decide) [1, 1, 1, 1, 1, 1, 1, 1] (by decide) (by decide)
      (by decide))).1.blocks = [8] ∧
    (dEquivCie 8 (mkDSet 1 (by decide) [2, 2, 1, 2] (by decide) (by decide) (by decide))).1.blocks =
      [1, 2, 4, 1] ∧
    (dEquivCie 8 (mkDSet 1 (by decide) [2, 1, 2, 2] (by decide) (by decide) (by decide))).1.blocks =
      [1, 4, 2, 1] ∧
    (dEquivCie 8 (mkDSet 1 (by decide) [2, 1, 2, 1, 1] (by decide) (by decide)
      (by decide))).1.blocks = [1, 4, 3] ∧
    (dEquivCie 8 (mkDSet 1 (by decide) [1, 2, 1, 2, 1] (by decide) (by decide)
      (by decide))).1.blocks = [2, 4, 2] ∧
    (dEquivCie 8 (mkDSet 1 (by decide) [1, 1, 2, 1, 2] (by decide) (by decide)
      (by decide))).1.blocks = [3, 4, 1] ∧
    (dEquivCie 8 (mkDSet 2 (by decide) [2, 1, 1, 2] (by decide) (by decide) (by decide))).1.blocks =
      [1, 6, 1] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    rw [dEquivCie_mkDSet_blocks]
    decide

end Papers.arxiv_2412_11528
