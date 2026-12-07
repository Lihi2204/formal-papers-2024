module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deepak Bal, Louis DeBiasio, Ella
   Oren-Dahan, "On the multicolor Ramsey numbers of balanced double stars", arXiv:2403.05677 (v1),
   https://arxiv.org/abs/2403.05677v1, DOI: https://doi.org/10.1016/j.disc.2025.114748. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Configuration.AffinePlane
public import PaperLib.Combinatorics.GirthRamseyTheory.RamseyArrows

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Divisibility-Free Weighted Affine-Plane Blowup Lower Bounds

Supplementary divisibility-free weighted affine-plane blowup constructions for Section 4
(`main.tex:709–727`) of Bal, DeBiasio, and Oren-Dahan, *On the multicolor Ramsey numbers of
balanced double stars* (`arXiv:2403.05677v1`), proved strictly under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2403_05677.affinePlane_weighted_blowup_ramsey_lower`: general weighted affine-plane
  blowup Ramsey lower bound.
- `Papers.arxiv_2403_05677.affinePlane_blowup_mod_pred_ramsey_lower`: complement-of-a-line blowup
  for `k % (r - 1) = r - 2`.
- `Papers.arxiv_2403_05677.affinePlane_blowup_mod_sub_two_ramsey_lower`: complement-of-two-lines
  blowup for `k % (r - 1) = r - 3` (`r ≥ 4`).
- `Papers.arxiv_2403_05677.affinePlane_blowup_mod_sub_three_ramsey_lower`: three-non-concurrent-line
  and blocking complement blowup for `k % (r - 1) = r - 4` (`r ≥ 5`, no lower bound on `k`).
- `Papers.arxiv_2403_05677.affinePlane_blowup_general_position_ramsey_lower`,
  `Papers.arxiv_2403_05677.affinePlane_blowup_general_position_mul_ramsey_lower`: general-position
  multi-line subtraction blowup when `((r - 1) - k % (r - 1) - 1) * ((r - 1) - k % (r - 1) - 2)
  < (k / (r - 1) + 1) * (k / (r - 1)) * (r - 1)` and `r - 1 ≤ k`.
- `Papers.arxiv_2403_05677.affinePlane_blowup_large_ramsey_lower`: multi-line subtraction blowup
  for all `k % (r - 1) ≠ 0` with `r - 1 ≤ k / (r - 1) + k % (r - 1) + 1` (including all
  `(r - 1) * (r - 2) ≤ k`).
- `Papers.arxiv_2403_05677.affinePlane_order3_mod1_ramsey_lower`,
  `Papers.arxiv_2403_05677.affinePlane_order4_mod1_ramsey_lower`,
  `Papers.arxiv_2403_05677.affinePlane_order5_mod1_ramsey_lower`,
  `Papers.arxiv_2403_05677.affinePlane_order5_mod2_ramsey_lower`: small-order arc and blocking
  constructions eliminating divisibility completely for `r ∈ {4, 5, 6}`.
-/

public section

namespace Papers.arxiv_2403_05677

open SimpleGraph

section WeightedAffinePlane

private lemma affinePlane_line_finset_card {P L : Type*} [Membership P L] [Finite P] [Finite L]
    [Configuration.AffinePlane P L] {q : ℕ}
    (hord : Configuration.AffinePlane.order P L = q) (l : L)
    (S : Finset P) (hS : ∀ p : P, p ∈ S ↔ p ∈ l) :
    S.card = q := by
  classical
  let _ : Fintype P := Fintype.ofFinite P
  have hpc := Configuration.AffinePlane.pointCount_eq (P := P) l
  rw [hord] at hpc
  have hnat : Nat.card {p : P // p ∈ l} = q := hpc
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hnat
  have hSeq : S = Finset.univ.filter fun p : P ↦ p ∈ l := by ext p; simp [hS]
  rw [hSeq]
  convert hnat

private noncomputable def affinePlane_dirEquivFin {P L : Type*} [Membership P L] [Finite L]
    [Configuration.AffinePlane P L] {r : ℕ}
    (hord : Configuration.AffinePlane.order P L = r - 1) :
    Configuration.Direction P L ≃ Fin r := by
  classical
  have hq2 : 2 ≤ Configuration.AffinePlane.order P L := Configuration.AffinePlane.two_le_order
  have hdir_card : Nat.card (Configuration.Direction P L) = r := by
    rw [Configuration.AffinePlane.card_direction_eq, hord]; omega
  let _ : Fintype (Configuration.Direction P L) := Fintype.ofFinite _
  have hdir_fcard : Fintype.card (Configuration.Direction P L) = r := by
    rw [← Nat.card_eq_fintype_card]; exact hdir_card
  exact Fintype.equivFinOfCardEq hdir_fcard

/-- General weighted affine-plane blowup lower bound: if `w : P → ℕ` assigns a blowup weight to
every point of an affine plane of order `r - 1` such that every line has total weight at most
`k + 1`, then every connected graph `G` on `k + 2` vertices satisfies
`R_r(G) ≥ (∑ p, w p) + 1`. -/
theorem affinePlane_weighted_blowup_ramsey_lower {r k : ℕ}
    {P L : Type*} [Membership P L] [Fintype P] [Finite L] [Configuration.AffinePlane P L]
    (hord : Configuration.AffinePlane.order P L = r - 1)
    (w : P → ℕ)
    (hline : ∀ S : Finset P, (∃ l : L, ∀ p : P, p ∈ S ↔ p ∈ l) → (∑ p ∈ S, w p) ≤ k + 1)
    {W : Type*} [Fintype W] {G : SimpleGraph W} (hG : G.Connected)
    (hW : Fintype.card W = k + 2) :
    (∑ p : P, w p) + 1 ≤ edgeRamseyNumber (fun _ : Fin r ↦ G) := by
  classical
  have hq2 : 2 ≤ Configuration.AffinePlane.order P L := Configuration.AffinePlane.two_le_order
  have hr3 : 3 ≤ r := by omega
  let eDir : Configuration.Direction P L ≃ Fin r := affinePlane_dirEquivFin hord
  let d₀ : Configuration.Direction P L := eDir.symm ⟨0, by omega⟩
  let V := Σ p : P, Fin (w p)
  have hVcard : Fintype.card V = ∑ p : P, w p := by
    simp [V, Fintype.card_sigma, Fintype.card_fin]
  let colorFn : V → V → Fin r := fun u v ↦
    if h : u.1 = v.1 then eDir d₀
    else eDir (Configuration.directionOf P
      (Configuration.AffinePlane.existsUnique_line (L := L) h).choose)
  have hcolor_symm : ∀ u v : V, colorFn u v = colorFn v u := by
    intro u v
    by_cases h : u.1 = v.1
    · have h' : v.1 = u.1 := h.symm
      dsimp only [colorFn]
      rw [dite_eq_left_of_eq_true (eq_true h), dite_eq_left_of_eq_true (eq_true h')]
    · have h' : v.1 ≠ u.1 := Ne.symm h
      dsimp only [colorFn]
      rw [dite_eq_right_of_eq_false (eq_false h), dite_eq_right_of_eq_false (eq_false h')]
      congr 2
      have hu := (Configuration.AffinePlane.existsUnique_line (L := L) h).choose_spec.1
      have hv := (Configuration.AffinePlane.existsUnique_line (L := L) h').choose_spec.1
      exact (Configuration.AffinePlane.existsUnique_line (L := L) h).unique hu ⟨hv.2, hv.1⟩
  let C : TopEdgeLabeling V (Fin r) :=
    EdgeLabeling.mk (fun u v _ ↦ colorFn u v) (fun u v _ ↦ (hcolor_symm u v).symm)
  by_contra hlt
  push Not at hlt
  have hle : edgeRamseyNumber (fun _ : Fin r ↦ G) ≤ Fintype.card V := by omega
  have hram : (⊤ : SimpleGraph (Fin (Fintype.card V))).IsEdgeRamsey (fun _ : Fin r ↦ G) :=
    edgeRamseyNumber_le_iff.mp hle
  let eV : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let C' : TopEdgeLabeling (Fin (Fintype.card V)) (Fin r) := C.pullback eV.toEmbedding
  obtain ⟨c, hc⟩ := isEdgeRamsey_iff.mp hram C'
  have hcV : G ⊑ C.labelGraph c := by
    have hpull : C'.labelGraph c ⊑ C.labelGraph c :=
      Copy.isContained_labelGraph_pullback
        ⟨⟨eV, fun {a b} hab ↦ by simpa [top_adj] using eV.injective.ne hab⟩, eV.injective⟩ C c
    exact hc.trans hpull
  obtain ⟨f⟩ := hcV
  have hneW : Nonempty W := hG.nonempty
  obtain ⟨w₀⟩ := hneW
  let d : Configuration.Direction P L := eDir.symm c
  let l₀ : L := Configuration.parallelThrough (f w₀).1 d
  have hstep : ∀ {u v : V}, (C.labelGraph c).Adj u v → u.1 ∈ l₀ → v.1 ∈ l₀ := by
    intro u v huv hu
    obtain ⟨_, hcol⟩ := (TopEdgeLabeling.labelGraph_adj u v).mp huv
    have hc_eq : colorFn u v = c := hcol
    by_cases hEq : u.1 = v.1
    · exact hEq ▸ hu
    · dsimp only [colorFn] at hc_eq
      rw [dite_eq_right_of_eq_false (eq_false hEq)] at hc_eq
      set l := (Configuration.AffinePlane.existsUnique_line (L := L) hEq).choose
      have hl_spec :=
        (Configuration.AffinePlane.existsUnique_line (L := L) hEq).choose_spec.1
      have hdir_l : Configuration.directionOf P l = d := eDir.injective (by simpa [d] using hc_eq)
      have hl_eq : l = Configuration.parallelThrough u.1 d :=
        (Configuration.eq_parallelThrough_iff).mpr ⟨hl_spec.1, hdir_l⟩
      have hl₀_eq : l₀ = Configuration.parallelThrough u.1 d :=
        (Configuration.eq_parallelThrough_iff).mpr
          ⟨hu, Configuration.directionOf_parallelThrough _ _⟩
      rw [hl₀_eq, ← hl_eq]
      exact hl_spec.2
  have hmem : ∀ w : W, (f w).1 ∈ l₀ := by
    intro w
    have hreach : (C.labelGraph c).Reachable (f w₀) (f w) := (hG w₀ w).map f.toHom
    obtain ⟨p⟩ := hreach
    have hwalk : ∀ {a b : V}, (C.labelGraph c).Walk a b → a.1 ∈ l₀ → b.1 ∈ l₀ := by
      intro a b p
      induction p with
      | nil => exact fun h ↦ h
      | cons hadj _ ih => exact fun ha ↦ ih (hstep hadj ha)
    exact hwalk p (Configuration.mem_parallelThrough (f w₀).1 d)
  let S : Finset V := Finset.univ.filter fun v : V ↦ v.1 ∈ l₀
  have hsub : Finset.univ.image (f : W → V) ⊆ S := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨w, -, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem w⟩
  let Sl₀ : Finset P := Finset.univ.filter fun p : P ↦ p ∈ l₀
  have hScard : S.card = ∑ p ∈ Sl₀, w p := by
    calc S.card = ∑ v : V, (if v.1 ∈ l₀ then 1 else 0) := by
          rw [Finset.card_filter]
      _ = ∑ p : P, ∑ _i : Fin (w p), (if p ∈ l₀ then 1 else 0) := by
          exact Fintype.sum_sigma _
      _ = ∑ p : P, (if p ∈ l₀ then w p else 0) := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          simp [Finset.sum_const]
      _ = ∑ p ∈ Sl₀, w p := by
          rw [← Finset.sum_filter]
  have himg_card : (Finset.univ.image (f : W → V)).card = Fintype.card W := by
    rw [Finset.card_image_of_injective Finset.univ (show Function.Injective (f : W → V) from
      f.injective), Finset.card_univ]
  have hle_card : k + 2 ≤ k + 1 := by
    calc k + 2 = Fintype.card W := hW.symm
      _ = (Finset.univ.image (f : W → V)).card := himg_card.symm
      _ ≤ S.card := Finset.card_le_card hsub
      _ = ∑ p ∈ Sl₀, w p := hScard
      _ ≤ k + 1 := hline Sl₀ ⟨l₀, fun p ↦ by simp [Sl₀]⟩
  omega

/-- Complement-of-a-line affine-plane blowup: when `k % (r - 1) = r - 2` and an affine plane of
order `r - 1` exists, every connected graph `G` on `k + 2` vertices satisfies
`(r - 1) * k + 1 ≤ R_r(G)`. -/
theorem affinePlane_blowup_mod_pred_ramsey_lower {r k : ℕ}
    {P L : Type*} [Membership P L] [Finite P] [Finite L] [Configuration.AffinePlane P L]
    (hord : Configuration.AffinePlane.order P L = r - 1)
    (hmod : k % (r - 1) = r - 2)
    {W : Type*} [Fintype W] {G : SimpleGraph W} (hG : G.Connected)
    (hW : Fintype.card W = k + 2) :
    (r - 1) * k + 1 ≤ edgeRamseyNumber (fun _ : Fin r ↦ G) := by
  classical
  let _ : Fintype P := Fintype.ofFinite P
  let _ : Fintype L := Fintype.ofFinite L
  have hq2 : 2 ≤ Configuration.AffinePlane.order P L := Configuration.AffinePlane.two_le_order
  set q := r - 1
  have hq_eq : Configuration.AffinePlane.order P L = q := hord
  have hq_ge2 : 2 ≤ q := by omega
  set a := k / q
  have hdiv : q * a + k % q = k := Nat.div_add_mod k q
  have hk_eq : k = q * a + (q - 1) := by
    have hq_mod : k % q = q - 1 := by
      have hq_sub : r - 2 = q - 1 := by omega
      simpa [q, hq_sub] using hmod
    rw [hq_mod] at hdiv
    omega
  obtain ⟨l₀⟩ : Nonempty L := (Configuration.AffinePlane.nontrivial_lines P L).to_nonempty
  let w : P → ℕ := fun p ↦ if p ∈ l₀ then a else a + 1
  have hPcard : (Finset.univ : Finset P).card = q ^ 2 := by
    rw [Finset.card_univ, Configuration.AffinePlane.fintypeCard_points_eq P L, hq_eq]
  have hline_card : ∀ l : L, (Finset.univ.filter fun p : P ↦ p ∈ l).card = q :=
    fun l ↦ affinePlane_line_finset_card hq_eq l _ fun p ↦ by simp
  have hsum_w : (∑ p : P, w p) = q * k := by
    have hsplit : (∑ p : P, w p) =
        (∑ p ∈ Finset.univ.filter (fun p : P ↦ p ∈ l₀), a) +
        (∑ p ∈ Finset.univ.filter (fun p : P ↦ p ∉ l₀), (a + 1)) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : P ↦ p ∈ l₀)]
      congr 1
      · refine Finset.sum_congr rfl fun p hp ↦ ?_
        simp [w, (Finset.mem_filter.mp hp).2]
      · refine Finset.sum_congr rfl fun p hp ↦ ?_
        simp [w, (Finset.mem_filter.mp hp).2]
    rw [hsplit, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
    have h1 := hline_card l₀
    have h2 : (Finset.univ.filter fun p : P ↦ p ∉ l₀).card = q ^ 2 - q := by
      have htot := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset P)
        (fun p : P ↦ p ∈ l₀) (fun _ ↦ (1 : ℕ))
      simp only [Finset.sum_const, smul_eq_mul, mul_one, hPcard, h1] at htot
      omega
    rw [h1, h2, hk_eq]
    zify [show q ≤ q ^ 2 by nlinarith, show 1 ≤ q by omega]
    ring
  have hline : ∀ S : Finset P, (∃ l : L, ∀ p : P, p ∈ S ↔ p ∈ l) → (∑ p ∈ S, w p) ≤ k + 1 := by
    rintro S ⟨l, hl⟩
    have hScard : S.card = q := affinePlane_line_finset_card hq_eq l S hl
    calc ∑ p ∈ S, w p
        ≤ ∑ _ ∈ S, (a + 1) := by
          refine Finset.sum_le_sum fun p _ ↦ ?_
          dsimp only [w]; split_ifs <;> omega
      _ = q * (a + 1) := by rw [Finset.sum_const, smul_eq_mul, hScard]
      _ = k + 1 := by
          have hmul : q * (a + 1) = q * a + q := by ring
          omega
  have hmain := affinePlane_weighted_blowup_ramsey_lower hord w hline hG hW
  rwa [hsum_w] at hmain

/-- Subset-arc weighted affine-plane blowup bound: if `T` has size `q * b` and intersects every
line in at most `b + 1` points, then `(r - 1) * k + 1 ≤ R_r(G)` for `k = q * (k / q) + b`. -/
theorem affinePlane_weighted_subset_bound {r k q : ℕ}
    {P L : Type*} [Membership P L] [Finite P] [Finite L] [DecidableEq P]
    [Configuration.AffinePlane P L]
    (hord : Configuration.AffinePlane.order P L = q) (hq : q = r - 1)
    {W : Type*} [Fintype W] {G : SimpleGraph W} (hG : G.Connected)
    (hW : Fintype.card W = k + 2)
    (T : Finset P) (b : ℕ) (hk : k = q * (k / q) + b) (hTcard : T.card = q * b)
    (hTline : ∀ S : Finset P, (∃ l : L, ∀ p : P, p ∈ S ↔ p ∈ l) → (S ∩ T).card ≤ b + 1) :
    (r - 1) * k + 1 ≤ edgeRamseyNumber (fun _ : Fin r ↦ G) := by
  classical
  let _ : Fintype P := Fintype.ofFinite P
  set a := k / q
  let w : P → ℕ := fun p ↦ if p ∈ T then a + 1 else a
  have hPcard : (Finset.univ : Finset P).card = q ^ 2 := by
    rw [Finset.card_univ, Configuration.AffinePlane.fintypeCard_points_eq P L, hord]
  have hsum_w : (∑ p : P, w p) = q * k := by
    have hsplit : (∑ p : P, w p) =
        (∑ p ∈ Finset.univ.filter (fun p : P ↦ p ∈ T), (a + 1)) +
        (∑ p ∈ Finset.univ.filter (fun p : P ↦ p ∉ T), a) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : P ↦ p ∈ T)]
      congr 1
      · refine Finset.sum_congr rfl fun p hp ↦ ?_
        simp [w, (Finset.mem_filter.mp hp).2]
      · refine Finset.sum_congr rfl fun p hp ↦ ?_
        simp [w, (Finset.mem_filter.mp hp).2]
    rw [hsplit, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
    have h1 : (Finset.univ.filter fun p : P ↦ p ∈ T).card = q * b := by
      have hfeq : (Finset.univ.filter fun p : P ↦ p ∈ T) = T := by ext p; simp
      rw [hfeq, hTcard]
    have h2 : (Finset.univ.filter fun p : P ↦ p ∉ T).card = q ^ 2 - q * b := by
      have htot := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset P)
        (fun p : P ↦ p ∈ T) (fun _ ↦ (1 : ℕ))
      simp only [Finset.sum_const, smul_eq_mul, mul_one, hPcard, h1] at htot
      omega
    have hqb : q * b ≤ q ^ 2 := by
      have : T.card ≤ (Finset.univ : Finset P).card := Finset.card_le_univ T
      omega
    rw [h1, h2, hk]
    zify [hqb]
    ring
  have hline : ∀ S : Finset P, (∃ l : L, ∀ p : P, p ∈ S ↔ p ∈ l) → (∑ p ∈ S, w p) ≤ k + 1 := by
    rintro S ⟨l, hl⟩
    have hScard : S.card = q := affinePlane_line_finset_card hord l S hl
    have hsplit : ∑ p ∈ S, w p =
        (∑ _ ∈ S.filter (fun p : P ↦ p ∈ T), (a + 1)) +
        (∑ _ ∈ S.filter (fun p : P ↦ p ∉ T), a) := by
      rw [← Finset.sum_filter_add_sum_filter_not S (fun p : P ↦ p ∈ T)]
      congr 1
      · refine Finset.sum_congr rfl fun p hp ↦ ?_
        simp [w, (Finset.mem_filter.mp hp).2]
      · refine Finset.sum_congr rfl fun p hp ↦ ?_
        simp [w, (Finset.mem_filter.mp hp).2]
    rw [hsplit, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
    have hf1 : (S.filter fun p : P ↦ p ∈ T) = S ∩ T := by ext p; simp [Finset.mem_inter]
    have htot := Finset.sum_filter_add_sum_filter_not S (fun p : P ↦ p ∈ T) (fun _ ↦ (1 : ℕ))
    simp only [Finset.sum_const, smul_eq_mul, mul_one, hf1] at htot ⊢
    have hle : (S ∩ T).card ≤ b + 1 := hTline S ⟨l, hl⟩
    have hsum_eq : (S ∩ T).card * (a + 1) + (S.filter fun p : P ↦ p ∉ T).card * a =
        S.card * a + (S ∩ T).card := by
      zify; nlinarith
    rw [hsum_eq, hScard, hk]
    omega
  have hmain := affinePlane_weighted_blowup_ramsey_lower (r := r) (k := k)
    (hq ▸ hord) w hline hG hW
  rw [hsum_w, hq] at hmain
  exact hmain

/-- Complement-of-two-lines affine-plane blowup: when `r ≥ 4`, `k % (r - 1) = r - 3`, and an
affine plane of order `r - 1` exists, every connected graph `G` on `k + 2` vertices satisfies
`(r - 1) * k + 1 ≤ R_r(G)`. -/
theorem affinePlane_blowup_mod_sub_two_ramsey_lower {r k : ℕ} (hr : 4 ≤ r)
    {P L : Type*} [Membership P L] [Finite P] [Finite L] [Configuration.AffinePlane P L]
    (hord : Configuration.AffinePlane.order P L = r - 1)
    (hmod : k % (r - 1) = r - 3)
    {W : Type*} [Fintype W] {G : SimpleGraph W} (hG : G.Connected)
    (hW : Fintype.card W = k + 2) :
    (r - 1) * k + 1 ≤ edgeRamseyNumber (fun _ : Fin r ↦ G) := by
  classical
  let _ : Fintype P := Fintype.ofFinite P
  let _ : Fintype L := Fintype.ofFinite L
  set q := r - 1
  have hq3 : 3 ≤ q := by omega
  have hPcard : (Finset.univ : Finset P).card = q ^ 2 := by
    rw [Finset.card_univ, Configuration.AffinePlane.fintypeCard_points_eq P L, hord]
  obtain ⟨p₀⟩ : Nonempty P := (Configuration.AffinePlane.nontrivial_points P L).to_nonempty
  obtain ⟨d₁, d₂, _, hd12, -, -⟩ :=
    Configuration.AffinePlane.exists_three_directions (P := P) (L := L)
  let l₁ : L := Configuration.parallelThrough p₀ d₁
  let l₂ : L := Configuration.parallelThrough p₀ d₂
  let S₁ : Finset P := Finset.univ.filter fun p : P ↦ p ∈ l₁
  let S₂ : Finset P := Finset.univ.filter fun p : P ↦ p ∈ l₂
  let U : Finset P := S₁ ∪ S₂
  have hU_le : U.card ≤ 2 * q := by
    have hcard1 : S₁.card = q := affinePlane_line_finset_card hord l₁ S₁ fun p ↦ by simp [S₁]
    have hcard2 : S₂.card = q := affinePlane_line_finset_card hord l₂ S₂ fun p ↦ by simp [S₂]
    have hcu := Finset.card_union_le S₁ S₂
    dsimp only [U]
    omega
  have h2q_le : 2 * q ≤ (Finset.univ : Finset P).card := by rw [hPcard]; nlinarith
  obtain ⟨B, hUB, hBcard⟩ := Finset.exists_superset_card_eq hU_le h2q_le
  let T : Finset P := Finset.univ \ B
  have hTcard : T.card = q * (q - 2) := by
    have hsub : B ⊆ Finset.univ := Finset.subset_univ B
    rw [Finset.card_sdiff_of_subset hsub, hPcard, hBcard]
    zify [show 2 * q ≤ q ^ 2 by nlinarith, show 2 ≤ q by omega]
    ring
  have hk_eq : k = q * (k / q) + (q - 2) := by
    have hdiv := Nat.div_add_mod k q
    have hqmod : k % q = q - 2 := by simpa [q, show r - 3 = q - 2 by omega] using hmod
    omega
  have hTline : ∀ S : Finset P, (∃ l : L, ∀ p : P, p ∈ S ↔ p ∈ l) → (S ∩ T).card ≤ (q - 2) + 1 := by
    rintro S ⟨l, hl⟩
    have hS_card : S.card = q := affinePlane_line_finset_card hord l S hl
    have hhit : ∃ p : P, p ∈ l ∧ p ∈ B := by
      have hnp : ¬ Configuration.Parallel P l₁ l ∨ ¬ Configuration.Parallel P l₂ l := by
        by_contra hboth
        push Not at hboth
        have h1 : Configuration.directionOf P l₁ = Configuration.directionOf P l :=
          Configuration.directionOf_eq_iff.mpr hboth.1
        have h2 : Configuration.directionOf P l₂ = Configuration.directionOf P l :=
          Configuration.directionOf_eq_iff.mpr hboth.2
        have hd : d₁ = d₂ := by
          simpa [l₁, l₂, Configuration.directionOf_parallelThrough] using h1.trans h2.symm
        exact hd12 hd
      rcases hnp with hnp1 | hnp2
      · obtain ⟨p, ⟨hp1, hpl⟩, -⟩ :=
          Configuration.AffinePlane.existsUnique_inter_of_not_parallel hnp1
        exact ⟨p, hpl, hUB (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp1⟩))⟩
      · obtain ⟨p, ⟨hp2, hpl⟩, -⟩ :=
          Configuration.AffinePlane.existsUnique_inter_of_not_parallel hnp2
        exact ⟨p, hpl, hUB (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp2⟩))⟩
    obtain ⟨p, hpl, hpB⟩ := hhit
    have hssub : S ∩ T ⊂ S := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, ?_⟩
      intro heq
      have hpT : p ∈ T := (Finset.mem_inter.mp (heq ▸ (hl p).mpr hpl)).2
      exact (Finset.mem_sdiff.mp hpT).2 hpB
    have hlt : (S ∩ T).card < S.card := Finset.card_lt_card hssub
    omega
  exact affinePlane_weighted_subset_bound hord rfl hG hW T (q - 2) hk_eq hTcard hTline

/-- Multi-line subtraction weighted affine-plane blowup: subtracting `c` lines of distinct
directions where every point lies on at most `k / (r - 1) + 1` of the lines yields
`(r - 1) * k + 1 ≤ R_r(G)` for `k = (r - 1) * (k / (r - 1)) + ((r - 1) - c)`. -/
theorem affinePlane_lines_sub_ramsey_lower {r k c : ℕ}
    {P L : Type*} [Membership P L] [Finite P] [Finite L] [Configuration.AffinePlane P L]
    (hord : Configuration.AffinePlane.order P L = r - 1)
    (hc_pos : 1 ≤ c) (hc_lt : c < r - 1)
    (hk_eq : k = (r - 1) * (k / (r - 1)) + ((r - 1) - c))
    (l : Fin c → L) (hdir_inj : Function.Injective fun i ↦ Configuration.directionOf P (l i))
    (hcap : ∀ p : P, Nat.card {i : Fin c // p ∈ l i} ≤ k / (r - 1) + 1)
    {W : Type*} [Fintype W] {G : SimpleGraph W} (hG : G.Connected)
    (hW : Fintype.card W = k + 2) :
    (r - 1) * k + 1 ≤ edgeRamseyNumber (fun _ : Fin r ↦ G) := by
  classical
  let _ : Fintype P := Fintype.ofFinite P
  set q := r - 1
  set a := k / q
  have hPcard : (Finset.univ : Finset P).card = q ^ 2 := by
    rw [Finset.card_univ, Configuration.AffinePlane.fintypeCard_points_eq P L, hord]
  let x : P → ℕ := fun p ↦ (Finset.univ.filter fun i : Fin c ↦ p ∈ l i).card
  let w : P → ℕ := fun p ↦ (a + 1) - x p
  have hx_le : ∀ p : P, x p ≤ a + 1 := by
    intro p
    have hnat : x p = Nat.card {i : Fin c // p ∈ l i} := by
      dsimp only [x]
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [hnat]
    exact hcap p
  have hsum_x : (∑ p : P, x p) = c * q := by
    calc ∑ p : P, x p
        = ∑ p : P, ∑ i : Fin c, (if p ∈ l i then 1 else 0) := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          dsimp only [x]
          rw [Finset.card_filter]
      _ = ∑ i : Fin c, ∑ p : P, (if p ∈ l i then 1 else 0) := Finset.sum_comm
      _ = ∑ i : Fin c, (Finset.univ.filter fun p : P ↦ p ∈ l i).card := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.card_filter]
      _ = ∑ _i : Fin c, q := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          exact affinePlane_line_finset_card hord (l i) _ fun p ↦ by simp
      _ = c * q := by rw [Finset.sum_const, smul_eq_mul, Finset.card_fin]
  have hsum_wx : (∑ p : P, w p) + ∑ p : P, x p = q ^ 2 * (a + 1) := by
    calc (∑ p : P, w p) + ∑ p : P, x p
        = ∑ p : P, (w p + x p) := Finset.sum_add_distrib.symm
      _ = ∑ _p : P, (a + 1) := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          have := hx_le p
          dsimp only [w]
          omega
      _ = q ^ 2 * (a + 1) := by rw [Finset.sum_const, smul_eq_mul, hPcard]
  have hsum_w : (∑ p : P, w p) = q * k := by
    have h1 : q * (q * a + (q - c)) + c * q = q ^ 2 * (a + 1) := by
      zify [hc_lt.le]
      ring
    have h2 : q * k + c * q = q ^ 2 * (a + 1) := by
      simpa [← hk_eq] using h1
    omega
  have hline : ∀ S : Finset P, (∃ m : L, ∀ p : P, p ∈ S ↔ p ∈ m) → (∑ p ∈ S, w p) ≤ k + 1 := by
    rintro S ⟨m, hm⟩
    have hScard : S.card = q := affinePlane_line_finset_card hord m S hm
    have hsum_Sx : (∑ p ∈ S, w p) + ∑ p ∈ S, x p = q * (a + 1) := by
      calc (∑ p ∈ S, w p) + ∑ p ∈ S, x p
          = ∑ p ∈ S, (w p + x p) := Finset.sum_add_distrib.symm
        _ = ∑ _p ∈ S, (a + 1) := by
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            have := hx_le p
            dsimp only [w]
            omega
        _ = q * (a + 1) := by rw [Finset.sum_const, smul_eq_mul, hScard]
    have hSx_ge : c - 1 ≤ ∑ p ∈ S, x p := by
      have hswap : ∑ p ∈ S, x p =
          ∑ i : Fin c, (S.filter fun p : P ↦ p ∈ l i).card := by
        calc ∑ p ∈ S, x p
            = ∑ p ∈ S, ∑ i : Fin c, (if p ∈ l i then 1 else 0) := by
              refine Finset.sum_congr rfl fun p _ ↦ ?_
              dsimp only [x]
              rw [Finset.card_filter]
          _ = ∑ i : Fin c, ∑ p ∈ S, (if p ∈ l i then 1 else 0) := Finset.sum_comm
          _ = ∑ i : Fin c, (S.filter fun p : P ↦ p ∈ l i).card := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [← Finset.card_filter]
      rw [hswap]
      let par := Finset.univ.filter fun i : Fin c ↦ Configuration.Parallel P (l i) m
      have hpar_le : par.card ≤ 1 := by
        refine Finset.card_le_one.mpr fun i hi j hj ↦ ?_
        have hpi : Configuration.Parallel P (l i) m := (Finset.mem_filter.mp hi).2
        have hpj : Configuration.Parallel P (l j) m := (Finset.mem_filter.mp hj).2
        exact hdir_inj ((Configuration.directionOf_eq_iff.mpr hpi).trans
          (Configuration.directionOf_eq_iff.mpr hpj).symm)
      have hnonpar : (Finset.univ \ par).card ≤
          ∑ i : Fin c, (S.filter fun p : P ↦ p ∈ l i).card := by
        calc (Finset.univ \ par).card
            = ∑ _i ∈ Finset.univ \ par, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one]
          _ ≤ ∑ i ∈ Finset.univ \ par, (S.filter fun p : P ↦ p ∈ l i).card := by
              refine Finset.sum_le_sum fun i hi ↦ ?_
              have hnp : ¬ Configuration.Parallel P (l i) m :=
                fun hp ↦ (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)
              obtain ⟨p, ⟨hpl, hpm⟩, -⟩ :=
                Configuration.AffinePlane.existsUnique_inter_of_not_parallel hnp
              exact Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨(hm p).mpr hpm, hpl⟩⟩
          _ ≤ ∑ i : Fin c, (S.filter fun p : P ↦ p ∈ l i).card :=
              Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      have hsdiff : (Finset.univ \ par).card = c - par.card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    have hmul : q * (a + 1) = q * a + q := by ring
    have hle_q : c ≤ q := hc_lt.le
    omega
  have hmain := affinePlane_weighted_blowup_ramsey_lower hord w hline hG hW
  rwa [hsum_w] at hmain

/-- General multi-line subtraction blowup: when `k % (r - 1) ≠ 0`,
`r - 1 ≤ k / (r - 1) + k % (r - 1) + 1` (in particular, whenever `(r - 1) * (r - 2) ≤ k`),
and an affine plane of order `r - 1` exists, every connected graph `G` on `k + 2` vertices
satisfies `(r - 1) * k + 1 ≤ R_r(G)`. -/
theorem affinePlane_blowup_large_ramsey_lower {r k : ℕ}
    {P L : Type*} [Membership P L] [Finite P] [Finite L] [Configuration.AffinePlane P L]
    (hord : Configuration.AffinePlane.order P L = r - 1)
    (hmod : k % (r - 1) ≠ 0)
    (hlarge : r - 1 ≤ k / (r - 1) + k % (r - 1) + 1)
    {W : Type*} [Fintype W] {G : SimpleGraph W} (hG : G.Connected)
    (hW : Fintype.card W = k + 2) :
    (r - 1) * k + 1 ≤ edgeRamseyNumber (fun _ : Fin r ↦ G) := by
  classical
  have hq2 : 2 ≤ Configuration.AffinePlane.order P L := Configuration.AffinePlane.two_le_order
  set q := r - 1
  have hq_ge2 : 2 ≤ q := by omega
  have hlt_q : k % q < q := Nat.mod_lt k (by omega)
  set c := q - k % q
  have hc_pos : 1 ≤ c := by omega
  have hc_lt : c < q := by omega
  let eDir : Configuration.Direction P L ≃ Fin r := affinePlane_dirEquivFin hord
  have hc_le_r : c ≤ r := by omega
  let d : Fin c → Configuration.Direction P L := fun i ↦ eDir.symm (Fin.castLE hc_le_r i)
  obtain ⟨p₀⟩ : Nonempty P := (Configuration.AffinePlane.nontrivial_points P L).to_nonempty
  let l : Fin c → L := fun i ↦ Configuration.parallelThrough p₀ (d i)
  have hdir_inj : Function.Injective fun i ↦ Configuration.directionOf P (l i) := by
    intro i j hij
    have hd : d i = d j := by
      simpa [l, Configuration.directionOf_parallelThrough] using hij
    exact Fin.castLE_injective hc_le_r (eDir.symm.injective hd)
  have hcap : ∀ p : P, Nat.card {i : Fin c // p ∈ l i} ≤ k / q + 1 := by
    intro p
    have h1 : Nat.card {i : Fin c // p ∈ l i} ≤ c := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      have hle := Finset.card_le_univ (Finset.univ.filter fun i : Fin c ↦ p ∈ l i)
      simpa [Fintype.card_fin] using hle
    omega
  have hk_eq : k = q * (k / q) + (q - c) := by
    have hdiv := Nat.div_add_mod k q
    omega
  exact affinePlane_lines_sub_ramsey_lower hord hc_pos hc_lt hk_eq l hdir_inj hcap hG hW

private lemma card_sq_sub_eq_two_mul_lt_pairs {t : ℕ} (S : Finset (Fin t)) :
    2 * ((Finset.univ.filter fun ij : Fin t × Fin t ↦ ij.1 < ij.2).filter
        fun ij ↦ ij.1 ∈ S ∧ ij.2 ∈ S).card = S.card * (S.card - 1) := by
  let P := (S ×ˢ S).filter fun ij : Fin t × Fin t ↦ ij.1 < ij.2
  let P' := (S ×ˢ S).filter fun ij : Fin t × Fin t ↦ ij.2 < ij.1
  let D := (S ×ˢ S).filter fun ij : Fin t × Fin t ↦ ij.1 = ij.2
  have hPeq : P = (Finset.univ.filter fun ij : Fin t × Fin t ↦ ij.1 < ij.2).filter
      fun ij ↦ ij.1 ∈ S ∧ ij.2 ∈ S := by
    ext ij; simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]; tauto
  have hP'eq : P'.card = P.card := by
    refine Finset.card_bij (fun ij _ ↦ (ij.2, ij.1)) ?_ ?_ ?_
    · intro ij hij
      simp only [P', P, Finset.mem_filter, Finset.mem_product] at hij ⊢; tauto
    · intro _ _ _ _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro ij hij
      refine ⟨(ij.2, ij.1), ?_, rfl⟩
      simp only [P, P', Finset.mem_filter, Finset.mem_product] at hij ⊢; tauto
  have hDeq : D.card = S.card := by
    have hsub : D = S.image fun i : Fin t ↦ (i, i) := by
      ext ij
      simp only [D, Finset.mem_filter, Finset.mem_product, Finset.mem_image]
      exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨ij.1, h1, Prod.ext rfl h3⟩,
        fun ⟨i, hi, h⟩ ↦ h ▸ ⟨⟨hi, hi⟩, rfl⟩⟩
    rw [hsub, Finset.card_image_of_injective _ fun _ _ h ↦ congrArg Prod.fst h]
  have hd1 : Disjoint P P' := by
    rw [Finset.disjoint_left]; intro ij h1 h2
    simp only [P, P', Finset.mem_filter] at h1 h2; exact lt_asymm h1.2 h2.2
  have hd2 : Disjoint (P ∪ P') D := by
    rw [Finset.disjoint_left]; intro ij h1 h2
    simp only [Finset.mem_union, P, P', D, Finset.mem_filter] at h1 h2
    rcases h1 with h | h <;> [exact ne_of_lt h.2 h2.2; exact ne_of_gt h.2 h2.2]
  have hcov : P ∪ P' ∪ D = S ×ˢ S := by
    ext ij
    simp only [Finset.mem_union, P, P', D, Finset.mem_filter, Finset.mem_product]
    rcases lt_trichotomy ij.1 ij.2 with h | h | h <;> tauto
  have hsum : P.card + P'.card + D.card = (S ×ˢ S).card := by
    rw [← Finset.card_union_of_disjoint hd1, ← Finset.card_union_of_disjoint hd2, hcov]
  rw [Finset.card_product, hP'eq, hDeq] at hsum
  have hsq : S.card * S.card = S.card * (S.card - 1) + S.card := by
    cases h : S.card with
    | zero => rfl
    | succ m => simp only [Nat.add_sub_cancel]; ring
  rw [← hPeq]
  omega

/-- General-position multi-line subtraction blowup with multiplicity cap `s = k / (r - 1) + 1`:
when `r - 1 ≤ k`, `k % (r - 1) ≠ 0`, and
`(c - 1) * (c - 2) < (k / (r - 1) + 1) * (k / (r - 1)) * (r - 1)` where
`c = (r - 1) - k % (r - 1)`, every connected graph `G` on `k + 2` vertices satisfies
`(r - 1) * k + 1 ≤ R_r(G)`. -/
theorem affinePlane_blowup_general_position_mul_ramsey_lower {r k : ℕ}
    {P L : Type*} [Membership P L] [Finite P] [Finite L] [Configuration.AffinePlane P L]
    (hord : Configuration.AffinePlane.order P L = r - 1)
    (hk_ge : r - 1 ≤ k) (hmod : k % (r - 1) ≠ 0)
    (hgp : (((r - 1) - k % (r - 1)) - 1) * (((r - 1) - k % (r - 1)) - 2) <
      (k / (r - 1) + 1) * (k / (r - 1)) * (r - 1))
    {W : Type*} [Fintype W] {G : SimpleGraph W} (hG : G.Connected)
    (hW : Fintype.card W = k + 2) :
    (r - 1) * k + 1 ≤ edgeRamseyNumber (fun _ : Fin r ↦ G) := by
  classical
  let _ : Fintype P := Fintype.ofFinite P
  have hq2 : 2 ≤ Configuration.AffinePlane.order P L := Configuration.AffinePlane.two_le_order
  set q := r - 1
  have hq_ge2 : 2 ≤ q := by omega
  have hlt_q : k % q < q := Nat.mod_lt k (by omega)
  set c := q - k % q
  have hc_pos : 1 ≤ c := by omega
  have hc_lt : c < q := by omega
  set s := k / q + 1
  have ha_pos : 1 ≤ k / q := (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa using hk_ge)
  have hs_ge2 : 2 ≤ s := by omega
  let eDir : Configuration.Direction P L ≃ Fin r := affinePlane_dirEquivFin hord
  have hc_le_r : c ≤ r := by omega
  let d : Fin c → Configuration.Direction P L := fun i ↦ eDir.symm (Fin.castLE hc_le_r i)
  have hd_inj : Function.Injective d :=
    fun i j hij ↦ Fin.castLE_injective hc_le_r (eDir.symm.injective hij)
  let dBase : Configuration.Direction P L := eDir.symm ⟨q, by omega⟩
  have hd_ne_base : ∀ i : Fin c, d i ≠ dBase := by
    intro i h
    have hi := congrArg Fin.val (eDir.symm.injective h)
    have hlt := i.isLt
    simp only [Fin.val_castLE] at hi
    omega
  obtain ⟨p₀⟩ : Nonempty P := (Configuration.AffinePlane.nontrivial_points P L).to_nonempty
  let mBase : L := Configuration.parallelThrough p₀ dBase
  let Mset : Finset P := Finset.univ.filter fun p : P ↦ p ∈ mBase
  have hMcard : Mset.card = q :=
    affinePlane_line_finset_card hord mBase Mset fun p ↦ by simp [Mset]
  have hind : ∀ (t : ℕ) (ht : t ≤ c),
      ∃ g : Fin t → L,
        (∀ i : Fin t, Configuration.directionOf P (g i) = d ⟨i.1, Nat.lt_of_lt_of_le i.isLt ht⟩) ∧
        (∀ p : P, (Finset.univ.filter fun i : Fin t ↦ p ∈ g i).card ≤ s) := by
    intro t
    induction t with
    | zero =>
      intro _
      exact ⟨Fin.elim0, fun i ↦ i.elim0, fun _ ↦ by simp⟩
    | succ t ih =>
      intro ht
      obtain ⟨g, hg_dir, hg_cap⟩ := ih (by omega)
      let B : Finset P :=
        Finset.univ.filter fun p : P ↦ s ≤ (Finset.univ.filter fun i : Fin t ↦ p ∈ g i).card
      let pairs : Finset (Fin t × Fin t) :=
        Finset.univ.filter fun ij : Fin t × Fin t ↦ ij.1 < ij.2
      have hpairs_le : 2 * pairs.card ≤ t * (t - 1) := by
        have h := card_sq_sub_eq_two_mul_lt_pairs (Finset.univ : Finset (Fin t))
        have h2 : (pairs.filter fun ij : Fin t × Fin t ↦ ij.1 ∈ (Finset.univ : Finset (Fin t)) ∧
            ij.2 ∈ (Finset.univ : Finset (Fin t))) = pairs := by
          ext ij; simp [pairs]
        rw [h2, Finset.card_univ, Fintype.card_fin] at h
        omega
      have hnp_pairs : ∀ i j : Fin t, i < j → ¬ Configuration.Parallel P (g i) (g j) := by
        intro i j hij hpar
        have hdi : Configuration.directionOf P (g i) = Configuration.directionOf P (g j) :=
          Configuration.directionOf_eq_iff.mpr hpar
        rw [hg_dir i, hg_dir j] at hdi
        have hi := congrArg Fin.val (hd_inj hdi)
        simp only at hi
        exact absurd hi (ne_of_lt hij)
      let pairsOn : P → Finset (Fin t × Fin t) :=
        fun p ↦ pairs.filter fun ij ↦ p ∈ g ij.1 ∧ p ∈ g ij.2
      have hdisj_on : (B : Set P).PairwiseDisjoint pairsOn := by
        intro p₁ _ p₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro ij h1 h2
        simp only [pairsOn, pairs, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        have huniq := (Configuration.AffinePlane.existsUnique_line (L := L) hne).unique
          ⟨h1.2.1, h2.2.1⟩ ⟨h1.2.2, h2.2.2⟩
        exact hnp_pairs ij.1 ij.2 h1.1 (huniq ▸ Configuration.Parallel.refl _)
      have hpair_sum : B.card * (s * (s - 1)) ≤ 2 * pairs.card := by
        have hterm : ∀ p ∈ B, s * (s - 1) ≤ 2 * (pairsOn p).card := by
          intro p hp
          let Ip := Finset.univ.filter fun i : Fin t ↦ p ∈ g i
          have hsI : s ≤ Ip.card := (Finset.mem_filter.mp hp).2
          have hle1 : s * (s - 1) ≤ Ip.card * (Ip.card - 1) :=
            Nat.mul_le_mul hsI (Nat.sub_le_sub_right hsI 1)
          have heq2 := card_sq_sub_eq_two_mul_lt_pairs Ip
          have hpeq : pairsOn p =
              (Finset.univ.filter fun ij : Fin t × Fin t ↦ ij.1 < ij.2).filter
                fun ij ↦ ij.1 ∈ Ip ∧ ij.2 ∈ Ip := by
            ext ij; simp [pairsOn, pairs, Ip]
          rw [← hpeq] at heq2
          omega
        calc B.card * (s * (s - 1))
            = ∑ _p ∈ B, s * (s - 1) := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ p ∈ B, 2 * (pairsOn p).card := Finset.sum_le_sum hterm
          _ = 2 * ∑ p ∈ B, (pairsOn p).card := (Finset.mul_sum _ _ _).symm
          _ = 2 * (B.biUnion pairsOn).card := by rw [Finset.card_biUnion hdisj_on]
          _ ≤ 2 * pairs.card := Nat.mul_le_mul_left 2 (Finset.card_le_card
              (Finset.biUnion_subset.mpr fun p _ ↦ Finset.filter_subset _ _))
      have hB_lt : B.card < q := by
        have ht_le : t ≤ c - 1 := by omega
        have hprod : t * (t - 1) ≤ (c - 1) * (c - 2) :=
          Nat.mul_le_mul ht_le (Nat.sub_le_sub_right ht_le 1)
        have hgp' : (c - 1) * (c - 2) < s * (s - 1) * q := by
          have hss : s * (s - 1) = (k / q + 1) * (k / q) := by
            dsimp only [s]; simp only [Nat.add_sub_cancel]
          rw [hss]
          simpa [c, q] using hgp
        have hmul_lt : B.card * (s * (s - 1)) < q * (s * (s - 1)) := by
          calc B.card * (s * (s - 1)) ≤ 2 * pairs.card := hpair_sum
            _ ≤ t * (t - 1) := hpairs_le
            _ ≤ (c - 1) * (c - 2) := hprod
            _ < s * (s - 1) * q := hgp'
            _ = q * (s * (s - 1)) := by ring
        have hpos : 0 < s * (s - 1) := Nat.mul_pos (by omega) (by omega)
        exact Nat.lt_of_mul_lt_mul_right hmul_lt
      let dNext : Configuration.Direction P L := d ⟨t, by omega⟩
      have hnp_base : ∀ b : P, ¬ Configuration.Parallel P (Configuration.parallelThrough b dNext)
          mBase := fun b ↦
        Configuration.not_parallel_parallelThrough
          (by simpa [mBase, Configuration.directionOf_parallelThrough] using
            hd_ne_base ⟨t, by omega⟩)
          b
      let proj : P → P := fun b ↦ Configuration.AffinePlane.interPoint (hnp_base b)
      have hpNew_ex : ∃ pNew ∈ Mset, pNew ∉ B.image proj := by
        by_contra hnone; push Not at hnone
        have hsub : Mset ⊆ B.image proj := fun p hp ↦ hnone p hp
        have hle := (Finset.card_le_card hsub).trans Finset.card_image_le
        omega
      obtain ⟨pNew, hpNew_mem, hpNew_not⟩ := hpNew_ex
      let lNew : L := Configuration.parallelThrough pNew dNext
      have hlNew_avoid : ∀ b ∈ B, b ∉ lNew := by
        intro b hb hmem
        have hl_eq : lNew = Configuration.parallelThrough b dNext :=
          Configuration.eq_parallelThrough_iff.mpr
            ⟨hmem, Configuration.directionOf_parallelThrough pNew dNext⟩
        have hp_on_b : pNew ∈ Configuration.parallelThrough b dNext :=
          hl_eq ▸ Configuration.mem_parallelThrough pNew dNext
        have hm_on_base : pNew ∈ mBase := (Finset.mem_filter.mp hpNew_mem).2
        have hproj_eq : pNew = proj b :=
          (Configuration.AffinePlane.eq_interPoint_iff (hnp_base b)).mpr ⟨hp_on_b, hm_on_base⟩
        exact hpNew_not (Finset.mem_image.mpr ⟨b, hb, hproj_eq.symm⟩)
      let g' : Fin (t + 1) → L := Fin.snoc g lNew
      refine ⟨g', ?_, ?_⟩
      · intro i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simp [g', Fin.snoc_last, lNew, dNext, Configuration.directionOf_parallelThrough]
        · simpa [g', Fin.snoc_castSucc] using hg_dir j
      · intro p
        have hcard_eq : (Finset.univ.filter fun i : Fin (t + 1) ↦ p ∈ g' i).card =
            (Finset.univ.filter fun i : Fin t ↦ p ∈ g i).card + (if p ∈ lNew then 1 else 0) := by
          rw [Finset.card_filter, Fin.sum_univ_castSucc, ← Finset.card_filter]
          simp [g', Fin.snoc_castSucc, Fin.snoc_last]
        rw [hcard_eq]
        by_cases hmem : p ∈ lNew
        · have hp_not_B : p ∉ B := fun hb ↦ hlNew_avoid p hb hmem
          have hp_lt : (Finset.univ.filter fun i : Fin t ↦ p ∈ g i).card < s := by
            by_contra hge; push Not at hge
            exact hp_not_B (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩)
          simp [hmem]; omega
        · have := hg_cap p
          simp [hmem]; omega
  obtain ⟨l, hl_dir, hl_cap⟩ := hind c le_rfl
  have hdir_inj : Function.Injective fun i ↦ Configuration.directionOf P (l i) := by
    intro i j hij
    dsimp only at hij
    rw [hl_dir i, hl_dir j] at hij
    exact Fin.ext (congrArg Fin.val (hd_inj hij))
  have hcap : ∀ p : P, Nat.card {i : Fin c // p ∈ l i} ≤ k / q + 1 := by
    intro p
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact hl_cap p
  have hk_eq : k = q * (k / q) + (q - c) := by
    have hdiv := Nat.div_add_mod k q
    omega
  exact affinePlane_lines_sub_ramsey_lower hord hc_pos hc_lt hk_eq l hdir_inj hcap hG hW

/-- General-position multi-line subtraction blowup: when `r - 1 ≤ k`, `k % (r - 1) ≠ 0`, and
`(c - 1) * (c - 2) < 2 * (r - 1)` where `c = (r - 1) - k % (r - 1)` (covering `c = 3` for
`r ≥ 5`, `c = 4` for `r ≥ 6`, `c = 5` for `r ≥ 8`, `c = 6` for `r ≥ 12`, etc.), every connected
graph `G` on `k + 2` vertices satisfies `(r - 1) * k + 1 ≤ R_r(G)`. -/
theorem affinePlane_blowup_general_position_ramsey_lower {r k : ℕ}
    {P L : Type*} [Membership P L] [Finite P] [Finite L] [Configuration.AffinePlane P L]
    (hord : Configuration.AffinePlane.order P L = r - 1)
    (hk_ge : r - 1 ≤ k) (hmod : k % (r - 1) ≠ 0)
    (hgp : (((r - 1) - k % (r - 1)) - 1) * (((r - 1) - k % (r - 1)) - 2) < 2 * (r - 1))
    {W : Type*} [Fintype W] {G : SimpleGraph W} (hG : G.Connected)
    (hW : Fintype.card W = k + 2) :
    (r - 1) * k + 1 ≤ edgeRamseyNumber (fun _ : Fin r ↦ G) := by
  have hq2 : 2 ≤ Configuration.AffinePlane.order P L := Configuration.AffinePlane.two_le_order
  have ha_pos : 1 ≤ k / (r - 1) := (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa using hk_ge)
  have hle : 2 * (r - 1) ≤ (k / (r - 1) + 1) * (k / (r - 1)) * (r - 1) := by
    refine Nat.mul_le_mul_right _ ?_
    nlinarith
  exact affinePlane_blowup_general_position_mul_ramsey_lower hord hk_ge hmod (hgp.trans_le hle)
    hG hW

private lemma exists_three_blocking {P L : Type*} [Membership P L] [Finite P] [Finite L]
    [DecidableEq P] [Configuration.AffinePlane P L] {q : ℕ} (hq : 4 ≤ q)
    (hord : Configuration.AffinePlane.order P L = q) :
    ∃ T : Finset P, T.card = q * (q - 3) ∧
      ∀ S : Finset P, (∃ l : L, ∀ p : P, p ∈ S ↔ p ∈ l) → (S ∩ T).card ≤ (q - 3) + 1 := by
  classical
  let _ : Fintype P := Fintype.ofFinite P
  let _ : Fintype L := Fintype.ofFinite L
  obtain ⟨d₁, d₂, d₃, hd12, hd13, hd23⟩ :=
    Configuration.AffinePlane.exists_three_directions (P := P) (L := L)
  obtain ⟨p₁₂⟩ : Nonempty P := (Configuration.AffinePlane.nontrivial_points P L).to_nonempty
  let l₁ := Configuration.parallelThrough p₁₂ d₁
  let l₂ := Configuration.parallelThrough p₁₂ d₂
  let S₁ := Finset.univ.filter fun p : P ↦ p ∈ l₁
  let S₂ := Finset.univ.filter fun p : P ↦ p ∈ l₂
  have hS1_card : S₁.card = q := affinePlane_line_finset_card hord l₁ S₁ fun p ↦ by simp [S₁]
  have hS2_card : S₂.card = q := affinePlane_line_finset_card hord l₂ S₂ fun p ↦ by simp [S₂]
  have hp12_l1 : p₁₂ ∈ l₁ := Configuration.mem_parallelThrough p₁₂ d₁
  have hp12_l2 : p₁₂ ∈ l₂ := Configuration.mem_parallelThrough p₁₂ d₂
  obtain ⟨p₁₃, hp13_S1, hp13_ne⟩ : ∃ q ∈ S₁, q ≠ p₁₂ := by
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < S₁.card)
    by_cases ha12 : a = p₁₂
    · exact ⟨b, hb, ha12 ▸ hab.symm⟩
    · exact ⟨a, ha, ha12⟩
  have hp13_l1 : p₁₃ ∈ l₁ := (Finset.mem_filter.mp hp13_S1).2
  let l₃ := Configuration.parallelThrough p₁₃ d₃
  let S₃ := Finset.univ.filter fun p : P ↦ p ∈ l₃
  have hS3_card : S₃.card = q := affinePlane_line_finset_card hord l₃ S₃ fun p ↦ by simp [S₃]
  have hp13_l3 : p₁₃ ∈ l₃ := Configuration.mem_parallelThrough p₁₃ d₃
  have hnp12 : ¬ Configuration.Parallel P l₁ l₂ := by
    simpa [l₁, l₂] using Configuration.not_parallel_parallelThrough_parallelThrough hd12 p₁₂ p₁₂
  have hnp13 : ¬ Configuration.Parallel P l₁ l₃ := by
    simpa [l₁, l₃] using Configuration.not_parallel_parallelThrough_parallelThrough hd13 p₁₂ p₁₃
  have hnp23 : ¬ Configuration.Parallel P l₂ l₃ := by
    simpa [l₂, l₃] using Configuration.not_parallel_parallelThrough_parallelThrough hd23 p₁₂ p₁₃
  let p₂₃ := Configuration.AffinePlane.interPoint hnp23
  have hp23_l2 : p₂₃ ∈ l₂ := Configuration.AffinePlane.interPoint_mem_left hnp23
  have hp23_l3 : p₂₃ ∈ l₃ := Configuration.AffinePlane.interPoint_mem_right hnp23
  have hp12_not_l3 : p₁₂ ∉ l₃ := by
    intro hmem
    have hl_eq : l₁ = l₃ :=
      (Configuration.AffinePlane.existsUnique_line (L := L) hp13_ne.symm).unique
        ⟨hp12_l1, hp13_l1⟩ ⟨hmem, hp13_l3⟩
    have hd_eq := congrArg (Configuration.directionOf P) hl_eq
    exact hd13 (by simpa [l₁, l₃, Configuration.directionOf_parallelThrough] using hd_eq)
  have hp23_ne_p12 : p₂₃ ≠ p₁₂ := fun e ↦ hp12_not_l3 (e ▸ hp23_l3)
  have hp23_not_l1 : p₂₃ ∉ l₁ := by
    intro hmem
    have hl_eq : l₁ = l₂ :=
      (Configuration.AffinePlane.existsUnique_line (L := L) hp23_ne_p12.symm).unique
        ⟨hp12_l1, hmem⟩ ⟨hp12_l2, hp23_l2⟩
    have hd_eq := congrArg (Configuration.directionOf P) hl_eq
    exact hd12 (by simpa [l₁, l₂, Configuration.directionOf_parallelThrough] using hd_eq)
  have hp23_ne_p13 : p₂₃ ≠ p₁₃ := fun e ↦ hp23_not_l1 (e ▸ hp13_l1)
  have hp13_not_l2 : p₁₃ ∉ l₂ := by
    intro hmem
    have hl_eq : l₁ = l₂ :=
      (Configuration.AffinePlane.existsUnique_line (L := L) hp13_ne.symm).unique
        ⟨hp12_l1, hp13_l1⟩ ⟨hp12_l2, hmem⟩
    have hd_eq := congrArg (Configuration.directionOf P) hl_eq
    exact hd12 (by simpa [l₁, l₂, Configuration.directionOf_parallelThrough] using hd_eq)
  let U : Finset P := S₁ ∪ S₂ ∪ S₃
  have h12_inter : S₁ ∩ S₂ = {p₁₂} := by
    ext p
    simp only [Finset.mem_inter, S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    constructor
    · intro hp
      exact ((Configuration.AffinePlane.eq_interPoint_iff hnp12).mpr hp).trans
        ((Configuration.AffinePlane.eq_interPoint_iff hnp12).mpr ⟨hp12_l1, hp12_l2⟩).symm
    · rintro rfl; exact ⟨hp12_l1, hp12_l2⟩
  have h12_3_inter : (S₁ ∪ S₂) ∩ S₃ = {p₁₃, p₂₃} := by
    ext p
    simp only [Finset.mem_inter, Finset.mem_union, S₁, S₂, S₃, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hp1 | hp2, hp3⟩
      · left
        exact ((Configuration.AffinePlane.eq_interPoint_iff hnp13).mpr ⟨hp1, hp3⟩).trans
          ((Configuration.AffinePlane.eq_interPoint_iff hnp13).mpr ⟨hp13_l1, hp13_l3⟩).symm
      · right
        exact ((Configuration.AffinePlane.eq_interPoint_iff hnp23).mpr ⟨hp2, hp3⟩).trans
          ((Configuration.AffinePlane.eq_interPoint_iff hnp23).mpr ⟨hp23_l2, hp23_l3⟩).symm
    · rintro (rfl | rfl)
      · exact ⟨Or.inl hp13_l1, hp13_l3⟩
      · exact ⟨Or.inr hp23_l2, hp23_l3⟩
  have hU_card : U.card = 3 * q - 3 := by
    have cu1 := Finset.card_union_add_card_inter S₁ S₂
    have cu2 := Finset.card_union_add_card_inter (S₁ ∪ S₂) S₃
    have hi1 : (S₁ ∩ S₂).card = 1 := by rw [h12_inter, Finset.card_singleton]
    have hi2 : ((S₁ ∪ S₂) ∩ S₃).card = 2 := by
      rw [h12_3_inter, Finset.card_insert_of_notMem (by simp [hp23_ne_p13.symm]),
        Finset.card_singleton]
    dsimp only [U]
    omega
  let m₁ := Configuration.parallelThrough p₂₃ d₁
  let m₂ := Configuration.parallelThrough p₁₃ d₂
  let m₃ := Configuration.parallelThrough p₁₂ d₃
  let M₁ := Finset.univ.filter fun p : P ↦ p ∈ m₁
  let M₂ := Finset.univ.filter fun p : P ↦ p ∈ m₂
  let M₃ := Finset.univ.filter fun p : P ↦ p ∈ m₃
  have hM1_card : M₁.card = q := affinePlane_line_finset_card hord m₁ M₁ fun p ↦ by simp [M₁]
  have hM2_card : M₂.card = q := affinePlane_line_finset_card hord m₂ M₂ fun p ↦ by simp [M₂]
  have hM3_card : M₃.card = q := affinePlane_line_finset_card hord m₃ M₃ fun p ↦ by simp [M₃]
  have hm1_U : ∀ p ∈ M₁, p ∈ U → p = p₂₃ := by
    intro p hpM hpU
    have hpm1 : p ∈ m₁ := (Finset.mem_filter.mp hpM).2
    simp only [U, Finset.mem_union, S₁, S₂, S₃, Finset.mem_filter, Finset.mem_univ, true_and] at hpU
    rcases hpU with (h1 | h2) | h3
    · have hpar : Configuration.Parallel P l₁ m₁ := Configuration.directionOf_eq_iff.mp (by
        simp [l₁, m₁, Configuration.directionOf_parallelThrough])
      exact absurd (hpar.eq_of_mem h1 hpm1 ▸ Configuration.mem_parallelThrough p₂₃ d₁) hp23_not_l1
    · have hnp : ¬ Configuration.Parallel P l₂ m₁ := by
        simpa [l₂, m₁] using
          Configuration.not_parallel_parallelThrough_parallelThrough hd12.symm p₁₂ p₂₃
      exact ((Configuration.AffinePlane.eq_interPoint_iff hnp).mpr ⟨h2, hpm1⟩).trans
        ((Configuration.AffinePlane.eq_interPoint_iff hnp).mpr
          ⟨hp23_l2, Configuration.mem_parallelThrough p₂₃ d₁⟩).symm
    · have hnp : ¬ Configuration.Parallel P l₃ m₁ := by
        simpa [l₃, m₁] using
          Configuration.not_parallel_parallelThrough_parallelThrough hd13.symm p₁₃ p₂₃
      exact ((Configuration.AffinePlane.eq_interPoint_iff hnp).mpr ⟨h3, hpm1⟩).trans
        ((Configuration.AffinePlane.eq_interPoint_iff hnp).mpr
          ⟨hp23_l3, Configuration.mem_parallelThrough p₂₃ d₁⟩).symm
  have hm2_U : ∀ p ∈ M₂, p ∈ U → p = p₁₃ := by
    intro p hpM hpU
    have hpm2 : p ∈ m₂ := (Finset.mem_filter.mp hpM).2
    simp only [U, Finset.mem_union, S₁, S₂, S₃, Finset.mem_filter, Finset.mem_univ, true_and] at hpU
    rcases hpU with (h1 | h2) | h3
    · have hnp : ¬ Configuration.Parallel P l₁ m₂ := by
        simpa [l₁, m₂] using
          Configuration.not_parallel_parallelThrough_parallelThrough hd12 p₁₂ p₁₃
      exact ((Configuration.AffinePlane.eq_interPoint_iff hnp).mpr ⟨h1, hpm2⟩).trans
        ((Configuration.AffinePlane.eq_interPoint_iff hnp).mpr
          ⟨hp13_l1, Configuration.mem_parallelThrough p₁₃ d₂⟩).symm
    · have hpar : Configuration.Parallel P l₂ m₂ := Configuration.directionOf_eq_iff.mp (by
        simp [l₂, m₂, Configuration.directionOf_parallelThrough])
      exact absurd (hpar.eq_of_mem h2 hpm2 ▸ Configuration.mem_parallelThrough p₁₃ d₂) hp13_not_l2
    · have hnp : ¬ Configuration.Parallel P l₃ m₂ := by
        simpa [l₃, m₂] using
          Configuration.not_parallel_parallelThrough_parallelThrough hd23.symm p₁₃ p₁₃
      exact ((Configuration.AffinePlane.eq_interPoint_iff hnp).mpr ⟨h3, hpm2⟩).trans
        ((Configuration.AffinePlane.eq_interPoint_iff hnp).mpr
          ⟨hp13_l3, Configuration.mem_parallelThrough p₁₃ d₂⟩).symm
  have hm3_U : ∀ p ∈ M₃, p ∈ U → p = p₁₂ := by
    intro p hpM hpU
    have hpm3 : p ∈ m₃ := (Finset.mem_filter.mp hpM).2
    simp only [U, Finset.mem_union, S₁, S₂, S₃, Finset.mem_filter, Finset.mem_univ, true_and] at hpU
    rcases hpU with (h1 | h2) | h3
    · have hnp : ¬ Configuration.Parallel P l₁ m₃ := by
        simpa [l₁, m₃] using
          Configuration.not_parallel_parallelThrough_parallelThrough hd13 p₁₂ p₁₂
      exact ((Configuration.AffinePlane.eq_interPoint_iff hnp).mpr ⟨h1, hpm3⟩).trans
        ((Configuration.AffinePlane.eq_interPoint_iff hnp).mpr
          ⟨hp12_l1, Configuration.mem_parallelThrough p₁₂ d₃⟩).symm
    · have hnp : ¬ Configuration.Parallel P l₂ m₃ := by
        simpa [l₂, m₃] using
          Configuration.not_parallel_parallelThrough_parallelThrough hd23 p₁₂ p₁₂
      exact ((Configuration.AffinePlane.eq_interPoint_iff hnp).mpr ⟨h2, hpm3⟩).trans
        ((Configuration.AffinePlane.eq_interPoint_iff hnp).mpr
          ⟨hp12_l2, Configuration.mem_parallelThrough p₁₂ d₃⟩).symm
    · have hpar : Configuration.Parallel P l₃ m₃ := Configuration.directionOf_eq_iff.mp (by
        simp [l₃, m₃, Configuration.directionOf_parallelThrough])
      exact absurd (hpar.eq_of_mem h3 hpm3 ▸ Configuration.mem_parallelThrough p₁₂ d₃) hp12_not_l3
  have hx1_ex : (M₁ \ {p₂₃}).Nonempty := by
    rw [← Finset.card_pos]
    have := Finset.card_sdiff_add_card_inter M₁ {p₂₃}
    have hi : (M₁ ∩ {p₂₃}).card ≤ 1 :=
      (Finset.card_le_card Finset.inter_subset_right).trans (by simp)
    omega
  obtain ⟨x₁, hx1_mem⟩ := hx1_ex
  rw [Finset.mem_sdiff, Finset.mem_singleton] at hx1_mem
  have hx1_U : x₁ ∉ U := fun h ↦ hx1_mem.2 (hm1_U x₁ hx1_mem.1 h)
  have hx1_m1 : x₁ ∈ m₁ := (Finset.mem_filter.mp hx1_mem.1).2
  have hx2_ex : (M₂ \ {p₁₃, x₁}).Nonempty := by
    rw [← Finset.card_pos]
    have := Finset.card_sdiff_add_card_inter M₂ {p₁₃, x₁}
    have hc : ({p₁₃, x₁} : Finset P).card ≤ 2 := Finset.card_le_two
    have hi : (M₂ ∩ {p₁₃, x₁}).card ≤ 2 :=
      (Finset.card_le_card Finset.inter_subset_right).trans hc
    omega
  obtain ⟨x₂, hx2_mem⟩ := hx2_ex
  rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hx2_mem
  have hx2_ne13 : x₂ ≠ p₁₃ := fun e ↦ hx2_mem.2 (Or.inl e)
  have hx2_ne1 : x₂ ≠ x₁ := fun e ↦ hx2_mem.2 (Or.inr e)
  have hx2_U : x₂ ∉ U := fun h ↦ hx2_ne13 (hm2_U x₂ hx2_mem.1 h)
  have hx2_m2 : x₂ ∈ m₂ := (Finset.mem_filter.mp hx2_mem.1).2
  have hx3_ex : (M₃ \ {p₁₂, x₁, x₂}).Nonempty := by
    rw [← Finset.card_pos]
    have := Finset.card_sdiff_add_card_inter M₃ {p₁₂, x₁, x₂}
    have hc : ({p₁₂, x₁, x₂} : Finset P).card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)
    have hi : (M₃ ∩ {p₁₂, x₁, x₂}).card ≤ 3 :=
      (Finset.card_le_card Finset.inter_subset_right).trans hc
    omega
  obtain ⟨x₃, hx3_mem⟩ := hx3_ex
  rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hx3_mem
  have hx3_ne12 : x₃ ≠ p₁₂ := fun e ↦ hx3_mem.2 (Or.inl e)
  have hx3_ne1 : x₃ ≠ x₁ := fun e ↦ hx3_mem.2 (Or.inr (Or.inl e))
  have hx3_ne2 : x₃ ≠ x₂ := fun e ↦ hx3_mem.2 (Or.inr (Or.inr e))
  have hx3_U : x₃ ∉ U := fun h ↦ hx3_ne12 (hm3_U x₃ hx3_mem.1 h)
  have hx3_m3 : x₃ ∈ m₃ := (Finset.mem_filter.mp hx3_mem.1).2
  let B : Finset P := insert x₃ (insert x₂ (insert x₁ U))
  have hB_card : B.card = 3 * q := by
    dsimp only [B]
    rw [Finset.card_insert_of_notMem (by simp [hx3_U, hx3_ne1, hx3_ne2]),
      Finset.card_insert_of_notMem (by simp [hx2_U, hx2_ne1]),
      Finset.card_insert_of_notMem hx1_U, hU_card]
    omega
  have hPcard : (Finset.univ : Finset P).card = q ^ 2 := by
    rw [Finset.card_univ, Configuration.AffinePlane.fintypeCard_points_eq P L, hord]
  refine ⟨Finset.univ \ B, ?_, ?_⟩
  · rw [Finset.card_sdiff_of_subset (Finset.subset_univ B), hPcard, hB_card]
    zify [show 3 * q ≤ q ^ 2 by nlinarith, show 3 ≤ q by omega]
    ring
  · rintro S ⟨l, hl⟩
    have hS_card : S.card = q := affinePlane_line_finset_card hord l S hl
    have hm1_B : ∀ p, p ∈ l₁ → p ∈ B := fun p hp ↦ Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)))))
    have hm2_B : ∀ p, p ∈ l₂ → p ∈ B := fun p hp ↦ Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)))))
    have hm3_B : ∀ p, p ∈ l₃ → p ∈ B := fun p hp ↦ Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩))))
    have htwo_pair : ∀ {l_a l_b : L} {q₀ : P},
        ¬ Configuration.Parallel P l_a l → ¬ Configuration.Parallel P l_b l →
        ¬ Configuration.Parallel P l_a l_b → q₀ ∈ l_a → q₀ ∈ l_b →
        (∀ p, p ∈ l_a → p ∈ B) → (∀ p, p ∈ l_b → p ∈ B) → q₀ ∉ l →
        2 ≤ (S ∩ B).card := by
      intro l_a l_b q₀ hna hnb hnab hqa hqb hBa hBb hq0
      obtain ⟨xa, ⟨hxa1, hxa2⟩, -⟩ :=
        Configuration.AffinePlane.existsUnique_inter_of_not_parallel hna
      obtain ⟨xb, ⟨hxb1, hxb2⟩, -⟩ :=
        Configuration.AffinePlane.existsUnique_inter_of_not_parallel hnb
      have hne : xa ≠ xb := by
        intro e
        have hq_eq : xa = q₀ :=
          ((Configuration.AffinePlane.eq_interPoint_iff hnab).mpr ⟨hxa1, e ▸ hxb1⟩).trans
            ((Configuration.AffinePlane.eq_interPoint_iff hnab).mpr ⟨hqa, hqb⟩).symm
        exact hq0 (hq_eq ▸ hxa2)
      exact Finset.one_lt_card.mpr ⟨xa, Finset.mem_inter.mpr ⟨(hl xa).mpr hxa2, hBa xa hxa1⟩,
        xb, Finset.mem_inter.mpr ⟨(hl xb).mpr hxb2, hBb xb hxb1⟩, hne⟩
    have hdir_case : ∀ {d : Configuration.Direction P L} {l_self m_opp l_a l_b : L} {q₀ x₀ : P},
        Configuration.directionOf P l = d →
        Configuration.directionOf P l_self = d →
        m_opp = Configuration.parallelThrough q₀ d →
        ¬ Configuration.Parallel P l_a l → ¬ Configuration.Parallel P l_b l →
        ¬ Configuration.Parallel P l_a l_b → q₀ ∈ l_a → q₀ ∈ l_b →
        (∀ p, p ∈ l_self → p ∈ B) → (∀ p, p ∈ l_a → p ∈ B) → (∀ p, p ∈ l_b → p ∈ B) →
        q₀ ∈ B → x₀ ∈ B → x₀ ∈ m_opp → x₀ ≠ q₀ →
        2 ≤ (S ∩ B).card := by
      intro d l_self m_opp l_a l_b q₀ x₀ hdl hds hmo hna hnb hnab hqa hqb hBs hBa hBb
        hqB hxB hxm hxq
      by_cases hsl : l = l_self
      · have hsub : Finset.univ.filter (fun p : P ↦ p ∈ l_self) ⊆ S ∩ B := fun p hp ↦
          Finset.mem_inter.mpr ⟨(hl p).mpr (hsl ▸ (Finset.mem_filter.mp hp).2),
            hBs p (Finset.mem_filter.mp hp).2⟩
        have hc := affinePlane_line_finset_card hord l_self
          (Finset.univ.filter fun p : P ↦ p ∈ l_self) fun p ↦ by simp
        have hle := Finset.card_le_card hsub
        omega
      · by_cases hml : l = m_opp
        · subst hml
          exact Finset.one_lt_card.mpr
            ⟨x₀, Finset.mem_inter.mpr ⟨(hl x₀).mpr hxm, hxB⟩,
             q₀, Finset.mem_inter.mpr ⟨(hl q₀).mpr (hmo ▸ Configuration.mem_parallelThrough q₀ d),
               hqB⟩, hxq⟩
        · have hq0 : q₀ ∉ l := fun hmem ↦ hml (hmo ▸ Configuration.eq_parallelThrough_iff.mpr
            ⟨hmem, hdl⟩)
          exact htwo_pair hna hnb hnab hqa hqb hBa hBb hq0
    have hhit2 : 2 ≤ (S ∩ B).card := by
      have hx1B : x₁ ∈ B := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_insert_self x₁ U))
      have hx2B : x₂ ∈ B := Finset.mem_insert_of_mem (Finset.mem_insert_self x₂ _)
      have hx3B : x₃ ∈ B := Finset.mem_insert_self x₃ _
      by_cases e1 : Configuration.directionOf P l = d₁
      · exact hdir_case e1 (Configuration.directionOf_parallelThrough p₁₂ d₁) rfl
          (fun h ↦ hd12 (by simpa [l₂, e1, Configuration.directionOf_parallelThrough] using
            (Configuration.directionOf_eq_iff.mpr h).symm))
          (fun h ↦ hd13 (by simpa [l₃, e1, Configuration.directionOf_parallelThrough] using
            (Configuration.directionOf_eq_iff.mpr h).symm))
          hnp23 hp23_l2 hp23_l3 hm1_B hm2_B hm3_B (hm2_B p₂₃ hp23_l2) hx1B hx1_m1 hx1_mem.2
      · by_cases e2 : Configuration.directionOf P l = d₂
        · exact hdir_case e2 (Configuration.directionOf_parallelThrough p₁₂ d₂) rfl
            (fun h ↦ hd12 (by simpa [l₁, e2, Configuration.directionOf_parallelThrough] using
              (Configuration.directionOf_eq_iff.mpr h)))
            (fun h ↦ hd23 (by simpa [l₃, e2, Configuration.directionOf_parallelThrough] using
              (Configuration.directionOf_eq_iff.mpr h).symm))
            hnp13 hp13_l1 hp13_l3 hm2_B hm1_B hm3_B (hm1_B p₁₃ hp13_l1) hx2B hx2_m2 hx2_ne13
        · by_cases e3 : Configuration.directionOf P l = d₃
          · exact hdir_case e3 (Configuration.directionOf_parallelThrough p₁₃ d₃) rfl
              (fun h ↦ hd13 (by simpa [l₁, e3, Configuration.directionOf_parallelThrough] using
                (Configuration.directionOf_eq_iff.mpr h)))
              (fun h ↦ hd23 (by simpa [l₂, e3, Configuration.directionOf_parallelThrough] using
                (Configuration.directionOf_eq_iff.mpr h)))
              hnp12 hp12_l1 hp12_l2 hm3_B hm1_B hm2_B (hm1_B p₁₂ hp12_l1) hx3B hx3_m3 hx3_ne12
          · have hnp_l1 : ¬ Configuration.Parallel P l₁ l := fun h ↦
              e1 (by simpa [l₁, Configuration.directionOf_parallelThrough] using
                (Configuration.directionOf_eq_iff.mpr h).symm)
            have hnp_l2 : ¬ Configuration.Parallel P l₂ l := fun h ↦
              e2 (by simpa [l₂, Configuration.directionOf_parallelThrough] using
                (Configuration.directionOf_eq_iff.mpr h).symm)
            have hnp_l3 : ¬ Configuration.Parallel P l₃ l := fun h ↦
              e3 (by simpa [l₃, Configuration.directionOf_parallelThrough] using
                (Configuration.directionOf_eq_iff.mpr h).symm)
            obtain ⟨xa, ⟨hxa1, hxal⟩, -⟩ :=
              Configuration.AffinePlane.existsUnique_inter_of_not_parallel hnp_l1
            obtain ⟨xb, ⟨hxb2, hxbl⟩, -⟩ :=
              Configuration.AffinePlane.existsUnique_inter_of_not_parallel hnp_l2
            obtain ⟨xc, ⟨hxc3, hxcl⟩, -⟩ :=
              Configuration.AffinePlane.existsUnique_inter_of_not_parallel hnp_l3
            by_cases hab : xa = xb
            · have hxa_12 : xa = p₁₂ :=
                ((Configuration.AffinePlane.eq_interPoint_iff hnp12).mpr ⟨hxa1, hab ▸ hxb2⟩).trans
                  ((Configuration.AffinePlane.eq_interPoint_iff hnp12).mpr ⟨hp12_l1, hp12_l2⟩).symm
              have hac : xa ≠ xc := fun e ↦ hp12_not_l3 (hxa_12 ▸ e ▸ hxc3)
              exact Finset.one_lt_card.mpr
                ⟨xa, Finset.mem_inter.mpr ⟨(hl xa).mpr hxal, hm1_B xa hxa1⟩,
                 xc, Finset.mem_inter.mpr ⟨(hl xc).mpr hxcl, hm3_B xc hxc3⟩, hac⟩
            · exact Finset.one_lt_card.mpr
                ⟨xa, Finset.mem_inter.mpr ⟨(hl xa).mpr hxal, hm1_B xa hxa1⟩,
                 xb, Finset.mem_inter.mpr ⟨(hl xb).mpr hxbl, hm2_B xb hxb2⟩, hab⟩
    have hdisj : Disjoint (S ∩ B) (S ∩ (Finset.univ \ B)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx2).2).2 (Finset.mem_inter.mp hx1).2
    have hle := Finset.card_le_card (Finset.union_subset Finset.inter_subset_left
      Finset.inter_subset_left : (S ∩ B) ∪ (S ∩ (Finset.univ \ B)) ⊆ S)
    rw [Finset.card_union_of_disjoint hdisj, hS_card] at hle
    omega

/-- Three-non-concurrent-lines blowup: when `r ≥ 5`, `k % (r - 1) = r - 4`, and an
affine plane of order `r - 1` exists, every connected graph `G` on `k + 2` vertices satisfies
`(r - 1) * k + 1 ≤ R_r(G)`. -/
theorem affinePlane_blowup_mod_sub_three_ramsey_lower {r k : ℕ} (hr : 5 ≤ r)
    {P L : Type*} [Membership P L] [Finite P] [Finite L] [Configuration.AffinePlane P L]
    (hord : Configuration.AffinePlane.order P L = r - 1)
    (hmod : k % (r - 1) = r - 4)
    {W : Type*} [Fintype W] {G : SimpleGraph W} (hG : G.Connected)
    (hW : Fintype.card W = k + 2) :
    (r - 1) * k + 1 ≤ edgeRamseyNumber (fun _ : Fin r ↦ G) := by
  by_cases hlarge : r - 1 ≤ k
  · have hmod0 : k % (r - 1) ≠ 0 := by omega
    have hgp : (((r - 1) - k % (r - 1)) - 1) * (((r - 1) - k % (r - 1)) - 2) < 2 * (r - 1) := by
      rw [hmod]
      have hsub : (r - 1) - (r - 4) = 3 := by omega
      rw [hsub]
      omega
    exact affinePlane_blowup_general_position_ramsey_lower hord hlarge hmod0 hgp hG hW
  · classical
    set q := r - 1
    have hq4 : 4 ≤ q := by omega
    have hk_eq : k = q - 3 := by
      have hk_mod : k % q = k := Nat.mod_eq_of_lt (by omega)
      omega
    obtain ⟨T, hTcard, hTline⟩ := exists_three_blocking hq4 (by simpa [q] using hord)
    exact affinePlane_weighted_subset_bound hord rfl hG hW T (q - 3)
      (by rw [Nat.div_eq_of_lt (by omega), mul_zero, zero_add, hk_eq])
      hTcard hTline

/-- Small-order construction for `r = 4` and `k % 3 = 1`: using three noncollinear points in an
affine plane of order `3`, `3 * k + 1 ≤ R_4(G)` for every connected graph `G` on `k + 2`
vertices. -/
theorem affinePlane_order3_mod1_ramsey_lower {k : ℕ}
    {P L : Type*} [Membership P L] [Finite P] [Finite L] [Configuration.AffinePlane P L]
    (hord : Configuration.AffinePlane.order P L = 3)
    (hmod : k % 3 = 1)
    {W : Type*} [Fintype W] {G : SimpleGraph W} (hG : G.Connected)
    (hW : Fintype.card W = k + 2) :
    (4 - 1) * k + 1 ≤ edgeRamseyNumber (fun _ : Fin 4 ↦ G) := by
  classical
  let _ : Fintype P := Fintype.ofFinite P
  obtain ⟨p₁, p₂, p₃, h12, h13, h23, hnc⟩ :=
    Configuration.AffinePlane.exists_noncollinear (P := P) (L := L)
  let T : Finset P := {p₁, p₂, p₃}
  have hTcard : T.card = 3 * 1 := by
    rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
      Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
  have hk_eq : k = 3 * (k / 3) + 1 := by
    have hdiv := Nat.div_add_mod k 3
    omega
  refine affinePlane_weighted_subset_bound hord (by omega) hG hW T 1 hk_eq hTcard ?_
  rintro S ⟨l, hl⟩
  have hnot_sub : ¬ T ⊆ S := by
    intro hsub
    exact hnc ⟨l, (hl p₁).mp (hsub (by simp [T])), (hl p₂).mp (hsub (by simp [T])),
      (hl p₃).mp (hsub (by simp [T]))⟩
  by_contra hgt
  push Not at hgt
  have heq : S ∩ T = T := Finset.eq_of_subset_of_card_le Finset.inter_subset_right
    (by rw [hTcard]; omega)
  exact hnot_sub (heq ▸ Finset.inter_subset_left)

private lemma card_inter_le_two_of_no_triple {P L : Type*} [Membership P L] [DecidableEq P]
    (T : Finset P) (l : L)
    (hno : ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, a ≠ b → a ≠ c → b ≠ c → ¬ (a ∈ l ∧ b ∈ l ∧ c ∈ l))
    (S : Finset P) (hS : ∀ p : P, p ∈ S → p ∈ l) :
    (S ∩ T).card ≤ 2 := by
  by_contra hgt; push Not at hgt
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (S ∩ T).card)
  have hne3 : ((S ∩ T).erase a |>.erase b).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, hb⟩),
      Finset.card_erase_of_mem ha]
    omega
  obtain ⟨c, hc'⟩ := hne3
  have hbc : b ≠ c := (Finset.ne_of_mem_erase hc').symm
  have hc'' := Finset.mem_of_mem_erase hc'
  have hac : a ≠ c := (Finset.ne_of_mem_erase hc'').symm
  have hc := Finset.mem_of_mem_erase hc''
  exact hno a (Finset.mem_inter.mp ha).2 b (Finset.mem_inter.mp hb).2 c (Finset.mem_inter.mp hc).2
    hab hac hbc ⟨hS a (Finset.mem_inter.mp ha).1, hS b (Finset.mem_inter.mp hb).1,
      hS c (Finset.mem_inter.mp hc).1⟩

private lemma exists_four_arc {P L : Type*} [Membership P L] [Finite P] [Finite L] [DecidableEq P]
    [Configuration.AffinePlane P L] {q : ℕ} (hq : 4 ≤ q)
    (hord : Configuration.AffinePlane.order P L = q) :
    ∃ p₁ p₂ p₃ p₄ : P, p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₁ ≠ p₄ ∧ p₂ ≠ p₃ ∧ p₂ ≠ p₄ ∧ p₃ ≠ p₄ ∧
      ∀ a ∈ ({p₁, p₂, p₃, p₄} : Finset P), ∀ b ∈ ({p₁, p₂, p₃, p₄} : Finset P),
        ∀ c ∈ ({p₁, p₂, p₃, p₄} : Finset P), a ≠ b → a ≠ c → b ≠ c →
        ∀ l : L, ¬ (a ∈ l ∧ b ∈ l ∧ c ∈ l) := by
  classical
  let _ : Fintype P := Fintype.ofFinite P
  let _ : Fintype L := Fintype.ofFinite L
  obtain ⟨p₁, p₂, p₃, h12, h13, h23, hnc⟩ :=
    Configuration.AffinePlane.exists_noncollinear (P := P) (L := L)
  obtain ⟨l₁₂, ⟨hp1_12, hp2_12⟩, huniq12⟩ :=
    Configuration.AffinePlane.existsUnique_line (L := L) h12
  obtain ⟨l₁₃, ⟨hp1_13, hp3_13⟩, huniq13⟩ :=
    Configuration.AffinePlane.existsUnique_line (L := L) h13
  obtain ⟨l₂₃, ⟨hp2_23, hp3_23⟩, huniq23⟩ :=
    Configuration.AffinePlane.existsUnique_line (L := L) h23
  let S₁₂ := Finset.univ.filter fun p : P ↦ p ∈ l₁₂
  let S₁₃ := Finset.univ.filter fun p : P ↦ p ∈ l₁₃
  let S₂₃ := Finset.univ.filter fun p : P ↦ p ∈ l₂₃
  have hPcard : (Finset.univ : Finset P).card = q ^ 2 := by
    rw [Finset.card_univ, Configuration.AffinePlane.fintypeCard_points_eq P L, hord]
  have hU_lt : (S₁₂ ∪ S₁₃ ∪ S₂₃).card < q ^ 2 := by
    have c1 : S₁₂.card = q := affinePlane_line_finset_card hord l₁₂ S₁₂ fun p ↦ by simp [S₁₂]
    have c2 : S₁₃.card = q := affinePlane_line_finset_card hord l₁₃ S₁₃ fun p ↦ by simp [S₁₃]
    have c3 : S₂₃.card = q := affinePlane_line_finset_card hord l₂₃ S₂₃ fun p ↦ by simp [S₂₃]
    have hle1 := Finset.card_union_le (S₁₂ ∪ S₁₃) S₂₃
    have hle2 := Finset.card_union_le S₁₂ S₁₃
    nlinarith
  obtain ⟨p₄, hp4⟩ : ∃ p₄ : P, p₄ ∉ S₁₂ ∪ S₁₃ ∪ S₂₃ := by
    by_contra hnone; push Not at hnone
    have heq : S₁₂ ∪ S₁₃ ∪ S₂₃ = Finset.univ := Finset.eq_univ_iff_forall.mpr fun p ↦ hnone p
    rw [heq, hPcard] at hU_lt; omega
  have hp4_12 : p₄ ∉ l₁₂ := fun h ↦ hp4 (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)))
  have hp4_13 : p₄ ∉ l₁₃ := fun h ↦ hp4 (Finset.mem_union_left _ (Finset.mem_union_right _
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)))
  have hp4_23 : p₄ ∉ l₂₃ := fun h ↦ hp4 (Finset.mem_union_right _
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
  have h14 : p₁ ≠ p₄ := fun e ↦ hp4_12 (e ▸ hp1_12)
  have h24 : p₂ ≠ p₄ := fun e ↦ hp4_12 (e ▸ hp2_12)
  have h34 : p₃ ≠ p₄ := fun e ↦ hp4_13 (e ▸ hp3_13)
  refine ⟨p₁, p₂, p₃, p₄, h12, h13, h14, h23, h24, h34, ?_⟩
  intro a ha b hb c hc hab hac hbc l ⟨hal, hbl, hcl⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc
  rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl | rfl
  all_goals first
    | exact hab rfl | exact hac rfl | exact hbc rfl
    | exact hnc ⟨l, hal, hbl, hcl⟩ | exact hnc ⟨l, hal, hcl, hbl⟩
    | exact hnc ⟨l, hbl, hal, hcl⟩ | exact hnc ⟨l, hbl, hcl, hal⟩
    | exact hnc ⟨l, hcl, hal, hbl⟩ | exact hnc ⟨l, hcl, hbl, hal⟩
    | exact hp4_12 (huniq12 l ⟨hal, hbl⟩ ▸ hcl) | exact hp4_12 (huniq12 l ⟨hbl, hal⟩ ▸ hcl)
    | exact hp4_12 (huniq12 l ⟨hal, hcl⟩ ▸ hbl) | exact hp4_12 (huniq12 l ⟨hcl, hal⟩ ▸ hbl)
    | exact hp4_12 (huniq12 l ⟨hbl, hcl⟩ ▸ hal) | exact hp4_12 (huniq12 l ⟨hcl, hbl⟩ ▸ hal)
    | exact hp4_13 (huniq13 l ⟨hal, hbl⟩ ▸ hcl) | exact hp4_13 (huniq13 l ⟨hbl, hal⟩ ▸ hcl)
    | exact hp4_13 (huniq13 l ⟨hal, hcl⟩ ▸ hbl) | exact hp4_13 (huniq13 l ⟨hcl, hal⟩ ▸ hbl)
    | exact hp4_13 (huniq13 l ⟨hbl, hcl⟩ ▸ hal) | exact hp4_13 (huniq13 l ⟨hcl, hbl⟩ ▸ hal)
    | exact hp4_23 (huniq23 l ⟨hal, hbl⟩ ▸ hcl) | exact hp4_23 (huniq23 l ⟨hbl, hal⟩ ▸ hcl)
    | exact hp4_23 (huniq23 l ⟨hal, hcl⟩ ▸ hbl) | exact hp4_23 (huniq23 l ⟨hcl, hal⟩ ▸ hbl)
    | exact hp4_23 (huniq23 l ⟨hbl, hcl⟩ ▸ hal) | exact hp4_23 (huniq23 l ⟨hcl, hbl⟩ ▸ hal)

/-- Small-order `4`-arc construction for `r = 5` and `k % 4 = 1`: in any affine plane of order
`4`, `4 * k + 1 ≤ R_5(G)` for every connected graph `G` on `k + 2` vertices. -/
theorem affinePlane_order4_mod1_ramsey_lower {k : ℕ}
    {P L : Type*} [Membership P L] [Finite P] [Finite L] [Configuration.AffinePlane P L]
    (hord : Configuration.AffinePlane.order P L = 4)
    (hmod : k % 4 = 1)
    {W : Type*} [Fintype W] {G : SimpleGraph W} (hG : G.Connected)
    (hW : Fintype.card W = k + 2) :
    (5 - 1) * k + 1 ≤ edgeRamseyNumber (fun _ : Fin 5 ↦ G) := by
  classical
  obtain ⟨p₁, p₂, p₃, p₄, h12, h13, h14, h23, h24, h34, hno3⟩ := exists_four_arc (by omega) hord
  let T : Finset P := {p₁, p₂, p₃, p₄}
  have hTcard : T.card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
      Finset.card_insert_of_notMem (by simp [h23, h24]),
      Finset.card_insert_of_notMem (by simp [h34]), Finset.card_singleton]
  have hk_eq : k = 4 * (k / 4) + 1 := by have := Nat.div_add_mod k 4; omega
  refine affinePlane_weighted_subset_bound hord (by omega) hG hW T 1 hk_eq hTcard ?_
  rintro S ⟨l, hl⟩
  exact card_inter_le_two_of_no_triple T l (fun a ha b hb c hc hab hac hbc ↦
    hno3 a ha b hb c hc hab hac hbc l) S (fun p hp ↦ (hl p).mp hp)

private lemma exists_five_arc_order5 {P L : Type*} [Membership P L] [Finite P] [Finite L]
    [DecidableEq P] [Configuration.AffinePlane P L]
    (hord : Configuration.AffinePlane.order P L = 5) :
    ∃ T : Finset P, T.card = 5 ∧
      ∀ S : Finset P, (∃ l : L, ∀ p : P, p ∈ S ↔ p ∈ l) → (S ∩ T).card ≤ 2 := by
  classical
  let _ : Fintype P := Fintype.ofFinite P
  obtain ⟨p₁, p₂, p₃, p₄, h12, h13, h14, h23, h24, h34, hno3⟩ := exists_four_arc (by omega) hord
  obtain ⟨l₁₂, ⟨hp1_12, hp2_12⟩, huniq12⟩ :=
    Configuration.AffinePlane.existsUnique_line (L := L) h12
  obtain ⟨l₁₃, ⟨hp1_13, hp3_13⟩, huniq13⟩ :=
    Configuration.AffinePlane.existsUnique_line (L := L) h13
  obtain ⟨l₁₄, ⟨hp1_14, hp4_14⟩, huniq14⟩ :=
    Configuration.AffinePlane.existsUnique_line (L := L) h14
  obtain ⟨l₂₃, ⟨hp2_23, hp3_23⟩, huniq23⟩ :=
    Configuration.AffinePlane.existsUnique_line (L := L) h23
  obtain ⟨l₂₄, ⟨hp2_24, hp4_24⟩, huniq24⟩ :=
    Configuration.AffinePlane.existsUnique_line (L := L) h24
  obtain ⟨l₃₄, ⟨hp3_34, hp4_34⟩, huniq34⟩ :=
    Configuration.AffinePlane.existsUnique_line (L := L) h34
  let S₁₂ := Finset.univ.filter fun p : P ↦ p ∈ l₁₂
  let S₁₃ := Finset.univ.filter fun p : P ↦ p ∈ l₁₃
  let S₁₄ := Finset.univ.filter fun p : P ↦ p ∈ l₁₄
  let S₂₃ := Finset.univ.filter fun p : P ↦ p ∈ l₂₃
  let S₂₄ := Finset.univ.filter fun p : P ↦ p ∈ l₂₄
  let S₃₄ := Finset.univ.filter fun p : P ↦ p ∈ l₃₄
  let U := S₁₂ ∪ S₁₃ ∪ S₁₄ ∪ S₂₃ ∪ S₂₄ ∪ S₃₄
  have c12 : S₁₂.card = 5 := affinePlane_line_finset_card hord l₁₂ S₁₂ fun p ↦ by simp [S₁₂]
  have c13 : S₁₃.card = 5 := affinePlane_line_finset_card hord l₁₃ S₁₃ fun p ↦ by simp [S₁₃]
  have c14 : S₁₄.card = 5 := affinePlane_line_finset_card hord l₁₄ S₁₄ fun p ↦ by simp [S₁₄]
  have c23 : S₂₃.card = 5 := affinePlane_line_finset_card hord l₂₃ S₂₃ fun p ↦ by simp [S₂₃]
  have c24 : S₂₄.card = 5 := affinePlane_line_finset_card hord l₂₄ S₂₄ fun p ↦ by simp [S₂₄]
  have c34 : S₃₄.card = 5 := affinePlane_line_finset_card hord l₃₄ S₃₄ fun p ↦ by simp [S₃₄]
  have hi13 : 1 ≤ (S₁₂ ∩ S₁₃).card := Finset.card_pos.mpr ⟨p₁, Finset.mem_inter.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp1_12⟩,
     Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp1_13⟩⟩⟩
  have hi14 : 1 ≤ ((S₁₂ ∪ S₁₃) ∩ S₁₄).card := Finset.card_pos.mpr ⟨p₁, Finset.mem_inter.mpr
    ⟨Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp1_12⟩),
     Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp1_14⟩⟩⟩
  have hi23 : 2 ≤ ((S₁₂ ∪ S₁₃ ∪ S₁₄) ∩ S₂₃).card := Finset.one_lt_card.mpr
    ⟨p₂, Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp2_12⟩)),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp2_23⟩⟩,
     p₃, Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp3_13⟩)),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp3_23⟩⟩, h23⟩
  have hi24 : 2 ≤ ((S₁₂ ∪ S₁₃ ∪ S₁₄ ∪ S₂₃) ∩ S₂₄).card := Finset.one_lt_card.mpr
    ⟨p₂, Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp2_12⟩))),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp2_24⟩⟩,
     p₄, Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp4_14⟩)),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp4_24⟩⟩, h24⟩
  have hi34 : 2 ≤ ((S₁₂ ∪ S₁₃ ∪ S₁₄ ∪ S₂₃ ∪ S₂₄) ∩ S₃₄).card := Finset.one_lt_card.mpr
    ⟨p₃, Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp3_13⟩)))),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp3_34⟩⟩,
     p₄, Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp4_14⟩))),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp4_34⟩⟩, h34⟩
  have cu1 := Finset.card_union_add_card_inter S₁₂ S₁₃
  have cu2 := Finset.card_union_add_card_inter (S₁₂ ∪ S₁₃) S₁₄
  have cu3 := Finset.card_union_add_card_inter (S₁₂ ∪ S₁₃ ∪ S₁₄) S₂₃
  have cu4 := Finset.card_union_add_card_inter (S₁₂ ∪ S₁₃ ∪ S₁₄ ∪ S₂₃) S₂₄
  have cu5 := Finset.card_union_add_card_inter (S₁₂ ∪ S₁₃ ∪ S₁₄ ∪ S₂₃ ∪ S₂₄) S₃₄
  have hPcard : (Finset.univ : Finset P).card = 25 := by
    rw [Finset.card_univ, Configuration.AffinePlane.fintypeCard_points_eq P L, hord]; norm_num
  have hU_lt : U.card < 25 := by dsimp only [U]; omega
  obtain ⟨p₅, hp5⟩ : ∃ p₅ : P, p₅ ∉ U := by
    by_contra hnone; push Not at hnone
    have heq : U = Finset.univ := Finset.eq_univ_iff_forall.mpr fun p ↦ hnone p
    rw [heq, hPcard] at hU_lt; omega
  have hp5_12 : p₅ ∉ l₁₂ := fun h ↦ hp5 (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))))))
  have hp5_13 : p₅ ∉ l₁₃ := fun h ↦ hp5 (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))))))
  have hp5_14 : p₅ ∉ l₁₄ := fun h ↦ hp5 (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)))))
  have hp5_23 : p₅ ∉ l₂₃ := fun h ↦ hp5 (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))))
  have hp5_24 : p₅ ∉ l₂₄ := fun h ↦ hp5 (Finset.mem_union_left _ (Finset.mem_union_right _
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)))
  have hp5_34 : p₅ ∉ l₃₄ := fun h ↦ hp5 (Finset.mem_union_right _
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
  have h15 : p₁ ≠ p₅ := fun e ↦ hp5_12 (e ▸ hp1_12)
  have h25 : p₂ ≠ p₅ := fun e ↦ hp5_12 (e ▸ hp2_12)
  have h35 : p₃ ≠ p₅ := fun e ↦ hp5_13 (e ▸ hp3_13)
  have h45 : p₄ ≠ p₅ := fun e ↦ hp5_14 (e ▸ hp4_14)
  refine ⟨{p₁, p₂, p₃, p₄, p₅}, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14, h15]),
      Finset.card_insert_of_notMem (by simp [h23, h24, h25]),
      Finset.card_insert_of_notMem (by simp [h34, h35]),
      Finset.card_insert_of_notMem (by simp [h45]), Finset.card_singleton]
  · rintro S ⟨l, hl⟩
    refine card_inter_le_two_of_no_triple {p₁, p₂, p₃, p₄, p₅} l
      (fun a ha b hb c hc hab hac hbc ↦ ?_) S (fun p hp ↦ (hl p).mp hp)
    intro ⟨hal, hbl, hcl⟩
    by_cases h5 : a = p₅ ∨ b = p₅ ∨ c = p₅
    · simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc
      rcases h5 with rfl | rfl | rfl
      · rcases hb with rfl | rfl | rfl | rfl | rfl <;>
          rcases hc with rfl | rfl | rfl | rfl | rfl
        all_goals first
          | exact hab rfl | exact hac rfl | exact hbc rfl
          | exact hp5_12 (huniq12 l ⟨hbl, hcl⟩ ▸ hal) | exact hp5_12 (huniq12 l ⟨hcl, hbl⟩ ▸ hal)
          | exact hp5_13 (huniq13 l ⟨hbl, hcl⟩ ▸ hal) | exact hp5_13 (huniq13 l ⟨hcl, hbl⟩ ▸ hal)
          | exact hp5_14 (huniq14 l ⟨hbl, hcl⟩ ▸ hal) | exact hp5_14 (huniq14 l ⟨hcl, hbl⟩ ▸ hal)
          | exact hp5_23 (huniq23 l ⟨hbl, hcl⟩ ▸ hal) | exact hp5_23 (huniq23 l ⟨hcl, hbl⟩ ▸ hal)
          | exact hp5_24 (huniq24 l ⟨hbl, hcl⟩ ▸ hal) | exact hp5_24 (huniq24 l ⟨hcl, hbl⟩ ▸ hal)
          | exact hp5_34 (huniq34 l ⟨hbl, hcl⟩ ▸ hal) | exact hp5_34 (huniq34 l ⟨hcl, hbl⟩ ▸ hal)
      · rcases ha with rfl | rfl | rfl | rfl | rfl <;>
          rcases hc with rfl | rfl | rfl | rfl | rfl
        all_goals first
          | exact hab rfl | exact hac rfl | exact hbc rfl
          | exact hp5_12 (huniq12 l ⟨hal, hcl⟩ ▸ hbl) | exact hp5_12 (huniq12 l ⟨hcl, hal⟩ ▸ hbl)
          | exact hp5_13 (huniq13 l ⟨hal, hcl⟩ ▸ hbl) | exact hp5_13 (huniq13 l ⟨hcl, hal⟩ ▸ hbl)
          | exact hp5_14 (huniq14 l ⟨hal, hcl⟩ ▸ hbl) | exact hp5_14 (huniq14 l ⟨hcl, hal⟩ ▸ hbl)
          | exact hp5_23 (huniq23 l ⟨hal, hcl⟩ ▸ hbl) | exact hp5_23 (huniq23 l ⟨hcl, hal⟩ ▸ hbl)
          | exact hp5_24 (huniq24 l ⟨hal, hcl⟩ ▸ hbl) | exact hp5_24 (huniq24 l ⟨hcl, hal⟩ ▸ hbl)
          | exact hp5_34 (huniq34 l ⟨hal, hcl⟩ ▸ hbl) | exact hp5_34 (huniq34 l ⟨hcl, hal⟩ ▸ hbl)
      · rcases ha with rfl | rfl | rfl | rfl | rfl <;>
          rcases hb with rfl | rfl | rfl | rfl | rfl
        all_goals first
          | exact hab rfl | exact hac rfl | exact hbc rfl
          | exact hp5_12 (huniq12 l ⟨hal, hbl⟩ ▸ hcl) | exact hp5_12 (huniq12 l ⟨hbl, hal⟩ ▸ hcl)
          | exact hp5_13 (huniq13 l ⟨hal, hbl⟩ ▸ hcl) | exact hp5_13 (huniq13 l ⟨hbl, hal⟩ ▸ hcl)
          | exact hp5_14 (huniq14 l ⟨hal, hbl⟩ ▸ hcl) | exact hp5_14 (huniq14 l ⟨hbl, hal⟩ ▸ hcl)
          | exact hp5_23 (huniq23 l ⟨hal, hbl⟩ ▸ hcl) | exact hp5_23 (huniq23 l ⟨hbl, hal⟩ ▸ hcl)
          | exact hp5_24 (huniq24 l ⟨hal, hbl⟩ ▸ hcl) | exact hp5_24 (huniq24 l ⟨hbl, hal⟩ ▸ hcl)
          | exact hp5_34 (huniq34 l ⟨hal, hbl⟩ ▸ hcl) | exact hp5_34 (huniq34 l ⟨hbl, hal⟩ ▸ hcl)
    · push Not at h5
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc
      have hsub4 : ∀ {x : P}, x = p₁ ∨ x = p₂ ∨ x = p₃ ∨ x = p₄ ∨ x = p₅ → x ≠ p₅ →
          x ∈ ({p₁, p₂, p₃, p₄} : Finset P) := by
        intro x hx hne
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hx with rfl | rfl | rfl | rfl | rfl <;>
          [simp; simp; simp; simp; exact absurd rfl hne]
      exact hno3 a (hsub4 ha h5.1) b (hsub4 hb h5.2.1) c (hsub4 hc h5.2.2) hab hac hbc l
        ⟨hal, hbl, hcl⟩

/-- Small-order `5`-arc construction for `r = 6` and `k % 5 = 1`: in any affine plane of order
`5`, `5 * k + 1 ≤ R_6(G)` for every connected graph `G` on `k + 2` vertices. -/
theorem affinePlane_order5_mod1_ramsey_lower {k : ℕ}
    {P L : Type*} [Membership P L] [Finite P] [Finite L] [Configuration.AffinePlane P L]
    (hord : Configuration.AffinePlane.order P L = 5)
    (hmod : k % 5 = 1)
    {W : Type*} [Fintype W] {G : SimpleGraph W} (hG : G.Connected)
    (hW : Fintype.card W = k + 2) :
    (6 - 1) * k + 1 ≤ edgeRamseyNumber (fun _ : Fin 6 ↦ G) := by
  classical
  obtain ⟨T, hTcard, hTline⟩ := exists_five_arc_order5 hord
  have hk_eq : k = 5 * (k / 5) + 1 := by have := Nat.div_add_mod k 5; omega
  exact affinePlane_weighted_subset_bound hord (by omega) hG hW T 1 hk_eq (by simpa using hTcard)
    hTline

/-- Small-order `2`-blocking complement construction for `r = 6` and `k % 5 = 2`: in any affine
plane of order `5`, `5 * k + 1 ≤ R_6(G)` for every connected graph `G` on `k + 2` vertices. -/
theorem affinePlane_order5_mod2_ramsey_lower {k : ℕ}
    {P L : Type*} [Membership P L] [Finite P] [Finite L] [Configuration.AffinePlane P L]
    (hord : Configuration.AffinePlane.order P L = 5)
    (hmod : k % 5 = 2)
    {W : Type*} [Fintype W] {G : SimpleGraph W} (hG : G.Connected)
    (hW : Fintype.card W = k + 2) :
    (6 - 1) * k + 1 ≤ edgeRamseyNumber (fun _ : Fin 6 ↦ G) :=
  affinePlane_blowup_mod_sub_three_ramsey_lower (r := 6) (k := k) (by omega)
    (by simpa using hord) (by simpa using hmod) hG hW

end WeightedAffinePlane

end Papers.arxiv_2403_05677
