module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Alexeev, Paul Ellis, Michael Richter,
   and Thotsaporn Aek Thanatipanonda, "The Penults of Tak: Adventures in impartial, normal-play,
   positional games", arXiv:2408.01837 (v1), https://arxiv.org/abs/2408.01837v1. Original paper
   copyright (c) 2024 Boris Alexeev, Paul Ellis, Michael Richter, and Thotsaporn Aek
   Thanatipanonda, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See Papers/arxiv_2408_01837/README.md. -/

public import Papers.arxiv_2408_01837.GridGames

/-! # Penult Size Classification for Impartial Tic
Formalization of Section 2 (`main.tex`, lines 158–299,
`arXiv:2408.01837v1`), classifying penult token counts for **Impartial Tic** (`ticDigraph n`) and
dual **Impartial Tic** (`dualTicDigraph n`): `rowTokens`, `colTokens`, `dualTicPenultSizes`,
`ticPenultSizes`, `ticFamilyA`–`ticFamilyC`, `ticBlockSum`, `ticFamilyD9`–`ticFamilyD13`. -/

public section
namespace Papers.arxiv_2408_01837

/-- Tokens of `S` lying in row `r` (`p.2 = r`). -/
def rowTokens {n : ℕ} (S : Finset (Fin n × Fin n)) (r : Fin n) := S.filter (·.2 = r)
/-- Definitional unfolding of `rowTokens`. -/
lemma rowTokens_def {n : ℕ} (S : Finset (Fin n × Fin n)) (r : Fin n) :
    rowTokens S r = S.filter (·.2 = r) := by rfl
/-- Membership characterization for `rowTokens`. -/
@[simp, grind =] theorem mem_rowTokens_iff {n : ℕ} {S : Finset (Fin n × Fin n)} {r : Fin n}
    {p : Fin n × Fin n} : p ∈ rowTokens S r ↔ p ∈ S ∧ p.2 = r := by
  rw [rowTokens_def, Finset.mem_filter]
/-- Every row of `Fin n × Fin n` contains at most `n` tokens. -/
theorem card_rowTokens_le {n : ℕ} (S : Finset (Fin n × Fin n)) (r : Fin n) :
    (rowTokens S r).card ≤ n := by
  simpa only [Finset.card_univ, Fintype.card_fin] using Finset.card_le_card_of_injOn Prod.fst
    (fun _ _ ↦ Finset.mem_univ _) fun _ hp _ hq h ↦
      Prod.ext h ((mem_rowTokens_iff.mp hp).2.trans (mem_rowTokens_iff.mp hq).2.symm)
/-- Summing row token counts over all rows equals `S.card`. -/
theorem sum_card_rowTokens {n : ℕ} (S : Finset (Fin n × Fin n)) :
    ∑ r : Fin n, (rowTokens S r).card = S.card := by
  simpa only [rowTokens_def] using (Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (s := S)
    (t := Finset.univ) fun _ _ ↦ Finset.mem_univ _).symm
/-- Tokens of `S` lying in column `c` (`p.1 = c`). -/
def colTokens {n : ℕ} (S : Finset (Fin n × Fin n)) (c : Fin n) := S.filter (·.1 = c)
/-- Definitional unfolding of `colTokens`. -/
lemma colTokens_def {n : ℕ} (S : Finset (Fin n × Fin n)) (c : Fin n) :
    colTokens S c = S.filter (·.1 = c) := by rfl
/-- Membership characterization for `colTokens`. -/
@[simp, grind =] theorem mem_colTokens_iff {n : ℕ} {S : Finset (Fin n × Fin n)} {c : Fin n}
    {p : Fin n × Fin n} : p ∈ colTokens S c ↔ p ∈ S ∧ p.1 = c := by
  rw [colTokens_def, Finset.mem_filter]
/-- Transposing the board via `gridSwap` exchanges row and column token counts. -/
theorem card_rowTokens_map_gridSwap {n : ℕ} (S : Finset (Fin n × Fin n)) (r : Fin n) :
    (rowTokens (S.map (gridSwap n).toEmbedding) r).card = (colTokens S r).card := by
  refine Finset.card_bij (fun p _ ↦ p.swap) (fun p hp ↦ ?_) (fun _ _ _ _ h ↦ Prod.swap_inj.mp h)
    (fun q hq ↦ ⟨q.swap, ?_, Prod.swap_swap q⟩)
  · rw [mem_rowTokens_iff, Finset.mem_map] at hp; obtain ⟨⟨q, hq, hqp⟩, hpr⟩ := hp
    have heq : p.swap = q := by rw [← hqp, Equiv.coe_toEmbedding, gridSwap_apply, Prod.swap_swap]
    exact mem_colTokens_iff.mpr ⟨heq ▸ hq, by rw [Prod.fst_swap, hpr]⟩
  · rw [mem_colTokens_iff] at hq; exact mem_rowTokens_iff.mpr
      ⟨Finset.mem_map.mpr ⟨q, hq.1, by simp [gridSwap_apply]⟩, by simp [hq.2]⟩
/-- Every column of `Fin n × Fin n` contains at most `n` tokens. -/
theorem card_colTokens_le {n : ℕ} (S : Finset (Fin n × Fin n)) (c : Fin n) :
    (colTokens S c).card ≤ n := by
  rw [← card_rowTokens_map_gridSwap]; exact card_rowTokens_le _ c
/-- Summing column token counts over all columns equals `S.card`. -/
theorem sum_card_colTokens {n : ℕ} (S : Finset (Fin n × Fin n)) :
    ∑ c : Fin n, (colTokens S c).card = S.card := by
  simp_rw [← card_rowTokens_map_gridSwap]; rw [sum_card_rowTokens, Finset.card_map]
/-- Set of token counts of penults in `dualTicDigraph n`. -/
def dualTicPenultSizes (n : ℕ) :=
  Finset.card '' {S : Finset (Fin n × Fin n) | IsPenult (dualTicDigraph n) S}
/-- Definitional unfolding of `dualTicPenultSizes`. -/
lemma dualTicPenultSizes_def (n : ℕ) : dualTicPenultSizes n =
    Finset.card '' {S : Finset (Fin n × Fin n) | IsPenult (dualTicDigraph n) S} := by rfl
/-- Membership characterization for `dualTicPenultSizes`. -/
@[simp, grind =] theorem mem_dualTicPenultSizes_iff {n k : ℕ} : k ∈ dualTicPenultSizes n ↔
    ∃ S : Finset (Fin n × Fin n), IsPenult (dualTicDigraph n) S ∧ S.card = k := .rfl
/-- Set of token counts of penults in `ticDigraph n`. -/
def ticPenultSizes (n : ℕ) :=
  Finset.card '' {S : Finset (Fin n × Fin n) | IsPenult (ticDigraph n) S}
/-- Definitional unfolding of `ticPenultSizes`. -/
lemma ticPenultSizes_def (n : ℕ) : ticPenultSizes n =
    Finset.card '' {S : Finset (Fin n × Fin n) | IsPenult (ticDigraph n) S} := by rfl
/-- Membership characterization for `ticPenultSizes`. -/
@[simp, grind =] theorem mem_ticPenultSizes_iff {n k : ℕ} : k ∈ ticPenultSizes n ↔
    ∃ S : Finset (Fin n × Fin n), IsPenult (ticDigraph n) S ∧ S.card = k := .rfl
/-- Primal **Impartial Tic** penult sizes are complements `n ^ 2 - m` of dual penult sizes. -/
theorem ticPenultSizes_eq_image_dualTicPenultSizes (n : ℕ) :
    ticPenultSizes n = (fun m ↦ n ^ 2 - m) '' dualTicPenultSizes n := by
  have hcard (U : Finset (Fin n × Fin n)) : (Finset.univ \ U).card = n ^ 2 - U.card := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ U)
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, ← sq] at h; omega
  ext k; simp only [mem_ticPenultSizes_iff, Set.mem_image, mem_dualTicPenultSizes_iff]
  refine ⟨fun ⟨T, hT, e⟩ ↦ ⟨_, ⟨Finset.univ \ T, ?_, rfl⟩, ?_⟩, fun ⟨_, ⟨S, hS, rfl⟩, e⟩ ↦
    ⟨Finset.univ \ S, (isPenult_dualTicDigraph_iff S).mp hS, e ▸ hcard S⟩⟩
  · rwa [isPenult_dualTicDigraph_iff, Finset.sdiff_sdiff_eq_self (Finset.subset_univ T)]
  · rw [← e, hcard T, Nat.sub_sub_self (by
      simpa only [Fintype.card_prod, Fintype.card_fin, ← sq] using T.card_le_univ)]
/-- `IsDualTicEmpty` holds iff some row or some column has `0` tokens. -/
theorem isDualTicEmpty_iff_row_col {n : ℕ} {S : Finset (Fin n × Fin n)} : IsDualTicEmpty n S ↔
    (∃ r : Fin n, (rowTokens S r).card = 0) ∨ (∃ c : Fin n, (colTokens S c).card = 0) := by
  rw [isDualTicEmpty_iff]; simp only [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem,
    mem_rowTokens_iff, mem_colTokens_iff, not_and]
  exact ⟨fun h ↦ h.elim (fun ⟨r, hr⟩ ↦ .inl ⟨r, fun p hp e ↦ hr p.1 (e ▸ hp)⟩)
      (fun ⟨c, hc⟩ ↦ .inr ⟨c, fun p hp e ↦ hc p.2 (e ▸ hp)⟩),
    fun h ↦ h.elim (fun ⟨r, hr⟩ ↦ .inl ⟨r, fun x hx ↦ hr (x, r) hx rfl⟩)
      (fun ⟨c, hc⟩ ↦ .inr ⟨c, fun y hy ↦ hc (c, y) hy rfl⟩)⟩
private lemma mem_and_card_le_two_of_erase_two {α : Type*} [DecidableEq α] {A : Finset α}
    {p q : α} (h2 : 2 ≤ A.card) (h0 : ((A.erase p).erase q).card = 0) : p ∈ A ∧ A.card ≤ 2 := by
  have hsub : A ⊆ {p, q} := fun z hz ↦ by
    by_contra hnot; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    exact Finset.notMem_empty _ (Finset.card_eq_zero.mp h0 ▸
      Finset.mem_erase.mpr ⟨hnot.2, Finset.mem_erase.mpr ⟨hnot.1, hz⟩⟩)
  refine ⟨?_, (Finset.card_le_card hsub).trans Finset.card_le_two⟩; by_contra hp
  have hsub' : A ⊆ {q} := fun z hz ↦
    (Finset.mem_insert.mp (hsub hz)).elim (fun e ↦ (hp (e ▸ hz)).elim) id
  have := (Finset.card_le_card hsub').trans_eq (Finset.card_singleton q); omega
private lemma exists_erase_two_card_zero {α : Type*} [DecidableEq α] {A : Finset α} {p : α}
    (hp : p ∈ A) (h2 : A.card = 2) : ∃ q ∈ A.erase p, ((A.erase p).erase q).card = 0 := by
  obtain ⟨q, hq⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hp, h2])
  exact ⟨q, hq.symm ▸ Finset.mem_singleton_self q,
    by rw [hq, Finset.erase_singleton, Finset.card_empty]⟩
private lemma fiber_card_two_le {n : ℕ} {S : Finset (Fin n × Fin n)} {f : Fin n × Fin n → Fin n}
    (hne : ∀ i, (S.filter (f · = i)).card ≠ 0)
    (her : ∀ p ∈ S, ∀ i, ((S.erase p).filter (f · = i)).card ≠ 0) (i : Fin n) :
    2 ≤ (S.filter (f · = i)).card := by
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero (hne i))
  have h1 := her p (Finset.mem_filter.mp hp).1 i
  rw [show (S.erase p).filter (f · = i) = (S.filter (f · = i)).erase p from by
    ext; simp only [Finset.mem_filter, Finset.mem_erase]; tauto, Finset.card_erase_of_mem hp] at h1
  omega
/-- Dual **Impartial Tic** penult characterization (`1 ≤ n`): every row and every column has at
least `2` tokens, and no token lies in both a column and a row with at least `3` tokens. -/
theorem isPenult_dualTicDigraph_iff_row_col {n : ℕ} (hn : 1 ≤ n) {S : Finset (Fin n × Fin n)} :
    IsPenult (dualTicDigraph n) S ↔ (∀ r : Fin n, 2 ≤ (rowTokens S r).card) ∧
      (∀ c : Fin n, 2 ≤ (colTokens S c).card) ∧
      ∀ p ∈ S, ¬ (3 ≤ (colTokens S p.1).card ∧ 3 ≤ (rowTokens S p.2).card) := by
  have hre (T p) (r : Fin n) : rowTokens (T.erase p) r = (rowTokens T r).erase p := by
    ext; simp only [mem_rowTokens_iff, Finset.mem_erase]; tauto
  have hce (T p) (c : Fin n) : colTokens (T.erase p) c = (colTokens T c).erase p := by
    ext; simp only [mem_colTokens_iff, Finset.mem_erase]; tauto
  rw [isPenult_dualTicDigraph_iff_of_one_le hn, isDualTicEmpty_iff_row_col]; constructor
  · rintro ⟨hnempty, hall⟩; push Not at hnempty
    have hne (p) (hp : p ∈ S) := by
      have h := (hall p hp).1; rw [isDualTicEmpty_iff_row_col] at h; push Not at h; exact h
    have hr2 : ∀ r, 2 ≤ (rowTokens S r).card :=
      fiber_card_two_le hnempty.1 fun p hp r ↦ (hne p hp).1 r
    have hc2 : ∀ c, 2 ≤ (colTokens S c).card :=
      fiber_card_two_le hnempty.2 fun p hp c ↦ (hne p hp).2 c
    refine ⟨hr2, hc2, fun p hp ⟨hc3, hr3⟩ ↦ ?_⟩
    obtain ⟨q, -, hqe⟩ := (hall p hp).2; rw [isDualTicEmpty_iff_row_col] at hqe
    rcases hqe with ⟨r, hr0⟩ | ⟨c, hc0⟩
    · rw [hre, hre] at hr0; have ⟨hm, hle⟩ := mem_and_card_le_two_of_erase_two (hr2 r) hr0
      rw [(mem_rowTokens_iff.mp hm).2] at hr3; omega
    · rw [hce, hce] at hc0; have ⟨hm, hle⟩ := mem_and_card_le_two_of_erase_two (hc2 c) hc0
      rw [(mem_colTokens_iff.mp hm).2] at hc3; omega
  · rintro ⟨hr2, hc2, hno3⟩; refine ⟨fun h ↦ h.elim (fun ⟨r, _⟩ ↦ by have := hr2 r; omega)
      (fun ⟨c, _⟩ ↦ by have := hc2 c; omega), fun p hp ↦ ⟨?_, ?_⟩⟩
    · rw [isDualTicEmpty_iff_row_col]; rintro (⟨r, hr0⟩ | ⟨c, hc0⟩)
      · rw [hre] at hr0; have := Finset.pred_card_le_card_erase (a := p) (s := rowTokens S r)
        have := hr2 r; omega
      · rw [hce] at hc0; have := Finset.pred_card_le_card_erase (a := p) (s := colTokens S c)
        have := hc2 c; omega
    · rcases (by have := hno3 p hp; have := hc2 p.1; have := hr2 p.2; omega :
          (colTokens S p.1).card = 2 ∨ (rowTokens S p.2).card = 2) with h_eq | h_eq
      · obtain ⟨q, hq, h0⟩ := exists_erase_two_card_zero (mem_colTokens_iff.mpr ⟨hp, rfl⟩) h_eq
        rw [Finset.mem_erase, mem_colTokens_iff] at hq; exact ⟨q, Finset.mem_erase.mpr
          ⟨hq.1, hq.2.1⟩, isDualTicEmpty_iff_row_col.mpr (.inr ⟨p.1, by rwa [hce, hce]⟩)⟩
      · obtain ⟨q, hq, h0⟩ := exists_erase_two_card_zero (mem_rowTokens_iff.mpr ⟨hp, rfl⟩) h_eq
        rw [Finset.mem_erase, mem_rowTokens_iff] at hq; exact ⟨q, Finset.mem_erase.mpr
          ⟨hq.1, hq.2.1⟩, isDualTicEmpty_iff_row_col.mpr (.inl ⟨p.2, by rwa [hre, hre]⟩)⟩
/-- On the $1 \times 1$ board, `dualTicDigraph 1` admits no penults. -/
theorem not_isPenult_dualTicDigraph_one (S : Finset (Fin 1 × Fin 1)) :
    ¬ IsPenult (dualTicDigraph 1) S := by
  rw [isPenult_dualTicDigraph_iff_row_col (le_refl 1)]
  rintro ⟨hr, -⟩; have := card_rowTokens_le S 0; have := hr 0; omega
/-- On the $1 \times 1$ board, `dualTicPenultSizes 1` is empty. -/
theorem dualTicPenultSizes_one : dualTicPenultSizes 1 = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ ⟨S, hS, _⟩ ↦ not_isPenult_dualTicDigraph_one S hS
/-- On the $1 \times 1$ board, `ticPenultSizes 1` is empty. -/
theorem ticPenultSizes_one : ticPenultSizes 1 = ∅ := by
  rw [ticPenultSizes_eq_image_dualTicPenultSizes, dualTicPenultSizes_one, Set.image_empty]
private lemma exists_three_le_of_sum_gt {n : ℕ} (f : Fin n → ℕ) (h : 2 * n < ∑ i : Fin n, f i) :
    ∃ i : Fin n, 3 ≤ f i := by
  by_contra hnot; push Not at hnot
  have hsum : ∑ i : Fin n, f i ≤ ∑ _i : Fin n, 2 :=
    Finset.sum_le_sum fun i _ ↦ by have := hnot i; omega
  rw [Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_comm] at hsum; omega
private lemma mem_of_card_rowTokens_eq {n : ℕ} {S : Finset (Fin n × Fin n)} {r : Fin n}
    (h : (rowTokens S r).card = n) (c : Fin n) : (c, r) ∈ S := by
  have hu := Finset.eq_of_subset_of_card_le (fun p hp ↦ mem_rowTokens_iff.mpr
    ⟨Finset.mem_univ _, (mem_rowTokens_iff.mp hp).2⟩) ((card_rowTokens_le _ r).trans h.symm.le)
  exact (mem_rowTokens_iff.mp (show (c, r) ∈ rowTokens S r by
    rw [hu, mem_rowTokens_iff]; exact ⟨Finset.mem_univ _, rfl⟩)).1
/-- Lower bound: every penult of `dualTicDigraph n` (`1 ≤ n`) has at least `2 * n` tokens. -/
theorem two_mul_le_card_of_isPenult_dualTic {n : ℕ} (hn : 1 ≤ n) {S : Finset (Fin n × Fin n)}
    (hS : IsPenult (dualTicDigraph n) S) : 2 * n ≤ S.card := by
  rw [isPenult_dualTicDigraph_iff_row_col hn] at hS
  calc 2 * n = ∑ _r : Fin n, 2 := by simp [mul_comm]
    _ ≤ ∑ r : Fin n, (rowTokens S r).card := Finset.sum_le_sum fun r _ ↦ hS.1 r
    _ = S.card := sum_card_rowTokens S
/-- Every penult of `dualTicDigraph 2` has exactly `4` tokens. -/
theorem card_eq_four_of_isPenult_dualTic_two {S : Finset (Fin 2 × Fin 2)}
    (hS : IsPenult (dualTicDigraph 2) S) : S.card = 4 := by
  have := two_mul_le_card_of_isPenult_dualTic (by omega) hS
  have : S.card ≤ 4 := by simpa only [Fintype.card_prod, Fintype.card_fin] using S.card_le_univ
  omega
/-- Every penult of `dualTicDigraph 3` has exactly `6` tokens. -/
theorem card_eq_six_of_isPenult_dualTic_three {S : Finset (Fin 3 × Fin 3)}
    (hS : IsPenult (dualTicDigraph 3) S) : S.card = 6 := by
  have := two_mul_le_card_of_isPenult_dualTic (by omega) hS; by_contra hne
  obtain ⟨c₀, hc₀⟩ := exists_three_le_of_sum_gt (fun c ↦ (colTokens S c).card)
    (by rw [sum_card_colTokens]; omega)
  obtain ⟨r₀, hr₀⟩ := exists_three_le_of_sum_gt (fun r ↦ (rowTokens S r).card)
    (by rw [sum_card_rowTokens]; omega)
  have := card_rowTokens_le S r₀
  exact ((isPenult_dualTicDigraph_iff_row_col (by omega)).mp hS).2.2 (c₀, r₀)
    (mem_of_card_rowTokens_eq (by omega) c₀) ⟨hc₀, hr₀⟩
private def rowRichTokens {n : ℕ} (S : Finset (Fin n × Fin n)) :=
  S.filter fun p ↦ 3 ≤ (rowTokens S p.2).card
private def colRichTokens {n : ℕ} (S : Finset (Fin n × Fin n)) :=
  S.filter fun p ↦ 3 ≤ (colTokens S p.1).card
private lemma half_lt_card_rowRichTokens {n : ℕ} {S : Finset (Fin n × Fin n)} (hn : 4 ≤ n)
    (hbig : (n = 4 ∧ 10 ≤ S.card) ∨ (5 ≤ n ∧ 4 * n - 7 ≤ S.card))
    (hS : IsPenult (dualTicDigraph n) S) : S.card < 2 * (rowRichTokens S).card := by
  have hpen := (isPenult_dualTicDigraph_iff_row_col (by omega)).mp hS; by_contra hle
  rw [not_lt] at hle; let lightRows := Finset.univ.filter fun r : Fin n ↦ (rowTokens S r).card = 2
  have hsdiff : (S \ rowRichTokens S).card = 2 * lightRows.card := by
    rw [show S \ rowRichTokens S = lightRows.biUnion (rowTokens S) from by
      ext p; simp only [Finset.mem_sdiff, rowRichTokens, lightRows, Finset.mem_filter,
        Finset.mem_biUnion, Finset.mem_univ, true_and, mem_rowTokens_iff, not_and, not_le]
      exact ⟨fun ⟨hp, hlt⟩ ↦ ⟨p.2, by have := hpen.1 p.2; have := hlt hp; omega, hp, rfl⟩,
        fun ⟨_, hr, hp, e⟩ ↦ ⟨hp, fun _ ↦ by rw [e]; omega⟩⟩,
      Finset.card_biUnion (fun r₁ _ r₂ _ hne ↦ Finset.disjoint_left.mpr fun p h1 h2 ↦
        hne ((mem_rowTokens_iff.mp h1).2.symm.trans (mem_rowTokens_iff.mp h2).2)),
      Finset.sum_congr rfl fun r hr ↦ (Finset.mem_filter.mp hr).2, Finset.sum_const, smul_eq_mul,
      mul_comm]
  have hpart : (S \ rowRichTokens S).card + (rowRichTokens S).card = S.card :=
    Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  have hlight_big : n - 1 ≤ lightRows.card := by rcases hbig with ⟨rfl, _⟩ | ⟨_, _⟩ <;> omega
  have hlight_ne : lightRows.card ≠ n := fun hfull ↦ by
    have hu := Finset.eq_univ_of_card lightRows (by rw [hfull, Fintype.card_fin])
    have hall (r : Fin n) : (rowTokens S r).card = 2 :=
      (Finset.mem_filter.mp (show r ∈ lightRows by rw [hu]; exact Finset.mem_univ r)).2
    have hsum : S.card = 2 * n := by rw [← sum_card_rowTokens]; simp [hall, mul_comm]
    rcases hbig with ⟨rfl, _⟩ | ⟨_, _⟩ <;> omega
  obtain ⟨r₀, hr₀_eq⟩ := Finset.card_eq_one.mp (by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ lightRows)
    rw [Finset.card_univ, Fintype.card_fin] at h; omega : (Finset.univ \ lightRows).card = 1)
  have hother (r : Fin n) (hr : r ≠ r₀) : (rowTokens S r).card = 2 := by
    by_contra hne; exact hr (Finset.mem_singleton.mp (hr₀_eq ▸ Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ r, fun h ↦ hne (Finset.mem_filter.mp h).2⟩))
  have hsplit : S.card = (rowTokens S r₀).card + 2 * (n - 1) := by
    rw [← sum_card_rowTokens, ← Finset.add_sum_erase _ _ (Finset.mem_univ r₀),
      Finset.sum_congr rfl fun r hr ↦ hother r (Finset.mem_erase.mp hr).1, Finset.sum_const,
      smul_eq_mul, mul_comm, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin]
  have hr₀_le := card_rowTokens_le S r₀
  have hr₀_full : (rowTokens S r₀).card = n := by rcases hbig with ⟨rfl, _⟩ | ⟨_, _⟩ <;> omega
  obtain ⟨c₀, hc₀⟩ := exists_three_le_of_sum_gt (fun c ↦ (colTokens S c).card) (by
    rw [sum_card_colTokens]; rcases hbig with ⟨rfl, _⟩ | ⟨_, _⟩ <;> omega)
  exact hpen.2.2 (c₀, r₀) (mem_of_card_rowTokens_eq hr₀_full c₀) ⟨hc₀, by dsimp only; omega⟩
private lemma not_isPenult_of_half_bound {n : ℕ} {S : Finset (Fin n × Fin n)} (hn : 4 ≤ n)
    (hbig : (n = 4 ∧ 10 ≤ S.card) ∨ (5 ≤ n ∧ 4 * n - 7 ≤ S.card))
    (hS : IsPenult (dualTicDigraph n) S) : False := by
  have hR := half_lt_card_rowRichTokens hn hbig hS
  have hswap : (colRichTokens S).card = (rowRichTokens (S.map (gridSwap n).toEmbedding)).card := by
    refine Finset.card_bij (fun p _ ↦ gridSwap n p) (fun p hp ↦ ?_)
      (fun _ _ _ _ h ↦ (gridSwap n).injective h) (fun q hq ↦ ?_)
    · rw [colRichTokens, Finset.mem_filter] at hp
      rw [rowRichTokens, Finset.mem_filter, gridSwap_apply, card_rowTokens_map_gridSwap]
      exact ⟨Finset.mem_map.mpr ⟨p, hp.1, by simp [gridSwap_apply]⟩, hp.2⟩
    · rw [rowRichTokens, Finset.mem_filter, Finset.mem_map] at hq; obtain ⟨⟨p, hpS, rfl⟩, hr⟩ := hq
      rw [Equiv.coe_toEmbedding, gridSwap_apply, card_rowTokens_map_gridSwap] at hr
      exact ⟨p, Finset.mem_filter.mpr ⟨hpS, hr⟩, by simp⟩
  have hC : S.card < 2 * (colRichTokens S).card := by
    rw [hswap, ← Finset.card_map (gridSwap n).toEmbedding]
    exact half_lt_card_rowRichTokens hn (by simpa only [Finset.card_map] using hbig)
      ((isPenult_dualTicDigraph_map_gridSwap S).mpr hS)
  have hinter : 0 < (rowRichTokens S ∩ colRichTokens S).card := by
    have hunion : (rowRichTokens S ∪ colRichTokens S).card ≤ S.card := Finset.card_le_card
      (Finset.union_subset (Finset.filter_subset _ S) (Finset.filter_subset _ S))
    have hadd := Finset.card_union_add_card_inter (rowRichTokens S) (colRichTokens S); omega
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hinter
  rw [Finset.mem_inter, rowRichTokens, colRichTokens, Finset.mem_filter, Finset.mem_filter] at hp
  exact ((isPenult_dualTicDigraph_iff_row_col (by omega)).mp hS).2.2 p hp.1.1 ⟨hp.2.2, hp.1.2⟩
/-- Upper bound for `n = 4`: every penult of `dualTicDigraph 4` has at most `9` tokens. -/
theorem card_le_nine_of_isPenult_dualTic_four {S : Finset (Fin 4 × Fin 4)}
    (hS : IsPenult (dualTicDigraph 4) S) : S.card ≤ 9 := by
  by_contra hgt; exact not_isPenult_of_half_bound (le_refl 4) (.inl ⟨rfl, by omega⟩) hS
/-- Upper bound for `5 ≤ n`: every penult of `dualTicDigraph n` has at most `4 * (n - 2)`. -/
theorem card_le_four_mul_sub_two_of_isPenult_dualTic {n : ℕ} (hn : 5 ≤ n)
    {S : Finset (Fin n × Fin n)} (hS : IsPenult (dualTicDigraph n) S) : S.card ≤ 4 * (n - 2) := by
  by_contra hgt; exact not_isPenult_of_half_bound (by omega) (.inr ⟨hn, by omega⟩) hS
private lemma crf {n : ℕ} (P : Fin n × Fin n → Prop) [DecidablePred P] (r : Fin n) :
    (rowTokens (Finset.univ.filter P) r).card = (Finset.univ.filter fun x ↦ P (x, r)).card := by
  refine Finset.card_bij (fun p _ ↦ p.1) (fun p hp ↦ ?_) (fun _ hp _ hq h ↦
    Prod.ext h ((mem_rowTokens_iff.mp hp).2.trans (mem_rowTokens_iff.mp hq).2.symm))
    (fun x hx ↦ ⟨(x, r), mem_rowTokens_iff.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩, rfl⟩, rfl⟩)
  rw [mem_rowTokens_iff, Finset.mem_filter] at hp
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Prod.ext rfl hp.2.symm : (p.1, r) = p) ▸ hp.1.2⟩
private lemma ccf {n : ℕ} (P : Fin n × Fin n → Prop) [DecidablePred P] (c : Fin n) :
    (colTokens (Finset.univ.filter P) c).card = (Finset.univ.filter fun y ↦ P (c, y)).card := by
  rw [← card_rowTokens_map_gridSwap, show (Finset.univ.filter P).map (gridSwap n).toEmbedding =
    Finset.univ.filter (fun p ↦ P p.swap) from by
      ext p; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Equiv.coe_toEmbedding, gridSwap_apply]
      exact ⟨fun ⟨q, hq, e⟩ ↦ e ▸ (Prod.swap_swap q).symm ▸ hq,
        fun hp ↦ ⟨p.swap, hp, Prod.swap_swap p⟩⟩, crf]; rfl
private lemma cfLt {n : ℕ} (k : ℕ) {Q : Fin n → Prop} [DecidablePred Q] (hk : k ≤ n)
    (h : ∀ x : Fin n, Q x ↔ x.val < k) : (Finset.univ.filter Q).card = k := by
  conv_rhs => rw [← Finset.card_range k]
  refine Finset.card_bij (fun (x : Fin n) _ ↦ x.val)
    (fun x hx ↦ Finset.mem_range.mpr ((h x).mp (Finset.mem_filter.mp hx).2))
    (fun _ _ _ _ h ↦ Fin.ext h) (fun a ha ↦ ⟨⟨a, lt_of_lt_of_le (Finset.mem_range.mp ha) hk⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (h _).mpr (Finset.mem_range.mp ha)⟩, rfl⟩)
private lemma cfLe {n : ℕ} (k : ℕ) {Q : Fin n → Prop} [DecidablePred Q] (hk : k ≤ n)
    (h : ∀ x : Fin n, Q x ↔ k ≤ x.val) : (Finset.univ.filter Q).card = n - k := by
  have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (p := fun x : Fin n ↦ x.val < k)
  rw [cfLt k hk (fun _ ↦ .rfl), Finset.card_univ, Fintype.card_fin] at hsum
  rw [show Finset.univ.filter Q = Finset.univ.filter fun x : Fin n ↦ ¬ x.val < k from by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]; exact h x]; omega
private lemma cfEq {n : ℕ} (a : ℕ) {Q : Fin n → Prop} [DecidablePred Q] (ha : a < n)
    (h : ∀ x : Fin n, Q x ↔ x.val = a) : (Finset.univ.filter Q).card = 1 := by
  rw [show Finset.univ.filter Q = {⟨a, ha⟩} from by
    ext x; simp [Fin.ext_iff, h], Finset.card_singleton]
private lemma cfPair {n : ℕ} (a b : ℕ) {Q : Fin n → Prop} [DecidablePred Q] (ha : a < n)
    (hb : b < n) (hab : a ≠ b) (h : ∀ x : Fin n, Q x ↔ x.val = a ∨ x.val = b) :
    (Finset.univ.filter Q).card = 2 := by
  rw [show Finset.univ.filter Q = {⟨a, ha⟩, ⟨b, hb⟩} from by
    ext x; simp [Fin.ext_iff, h], Finset.card_pair fun e ↦ hab (congrArg Fin.val e)]
private lemma cfDisj {n : ℕ} (P₁ P₂ : Fin n → Prop) {Q : Fin n → Prop} [DecidablePred P₁]
    [DecidablePred P₂] [DecidablePred Q] (hd : ∀ x, ¬ (P₁ x ∧ P₂ x))
    (h : ∀ x, Q x ↔ P₁ x ∨ P₂ x) :
    (Finset.univ.filter Q).card = (Finset.univ.filter P₁).card + (Finset.univ.filter P₂).card := by
  rw [show Finset.univ.filter Q = Finset.univ.filter P₁ ∪ Finset.univ.filter P₂ from by
    ext x; simp [h], Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun x h1 h2 ↦
      hd x ⟨(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩)]
private lemma cfEqLe {n : ℕ} (a k : ℕ) {Q : Fin n → Prop} [DecidablePred Q] (ha : a < k)
    (hk : k ≤ n) (h : ∀ x : Fin n, Q x ↔ x.val = a ∨ k ≤ x.val) :
    (Finset.univ.filter Q).card = 1 + (n - k) := by
  rw [cfDisj (fun x : Fin n ↦ x.val = a) (fun x : Fin n ↦ k ≤ x.val) (fun _ _ ↦ by omega) h,
    cfEq a (by omega) fun _ ↦ .rfl, cfLe k hk fun _ ↦ .rfl]
private lemma cfLtEq {n : ℕ} (k b : ℕ) {Q : Fin n → Prop} [DecidablePred Q] (hk : k ≤ b)
    (hb : b < n) (h : ∀ x : Fin n, Q x ↔ x.val < k ∨ x.val = b) :
    (Finset.univ.filter Q).card = k + 1 := by
  rw [cfDisj (fun x : Fin n ↦ x.val < k) (fun x : Fin n ↦ x.val = b) (fun _ _ ↦ by omega) h,
    cfLt k (by omega) fun _ ↦ .rfl, cfEq b hb fun _ ↦ .rfl]
private lemma sum_ite_fin {n : ℕ} (P : Fin n → Prop) [DecidablePred P] (a : ℕ) :
    ∑ x : Fin n, (if P x then a else 0) = (Finset.univ.filter P).card * a := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
private lemma card_pw2 {n : ℕ} {S : Finset (Fin n × Fin n)} (k a b : ℕ) (hk : k ≤ n)
    (hf : ∀ r : Fin n, (rowTokens S r).card = if r.val < k then a else b) :
    S.card = k * a + (n - k) * b := by
  rw [← sum_card_rowTokens]; simp_rw [show ∀ r : Fin n, (rowTokens S r).card =
    (if r.val < k then a else 0) + (if k ≤ r.val then b else 0) from fun r ↦ by
      rw [hf]; split_ifs <;> omega, Finset.sum_add_distrib]
  rw [sum_ite_fin (·.val < k), cfLt k hk fun _ ↦ .rfl,
    sum_ite_fin (k ≤ ·.val), cfLe k hk fun _ ↦ .rfl]
private lemma card_pw4 {n : ℕ} {S : Finset (Fin n × Fin n)} (k k₁ a b c d : ℕ)
    (hk : k + 2 < n) (hk₁ : k₁ = k + 1) (hf : ∀ r : Fin n, (rowTokens S r).card =
      if r.val < k then a else if r.val = k then b else if r.val = k₁ then c else d) :
    S.card = k * a + b + c + (n - (k + 2)) * d := by
  rw [← sum_card_rowTokens]; simp_rw [show ∀ r : Fin n, (rowTokens S r).card =
    (if r.val < k then a else 0) + (if r.val = k then b else 0) + (if r.val = k₁ then c else 0) +
      (if k + 2 ≤ r.val then d else 0) from fun r ↦ by rw [hf]; split_ifs <;> omega,
    Finset.sum_add_distrib]
  rw [sum_ite_fin (·.val < k), cfLt k (by omega) fun _ ↦ .rfl, sum_ite_fin (·.val = k),
    cfEq k (by omega) fun _ ↦ .rfl, sum_ite_fin (·.val = k₁), cfEq k₁ (by omega) fun _ ↦ .rfl,
    sum_ite_fin (k + 2 ≤ ·.val), cfLe (k + 2) (by omega) fun _ ↦ .rfl]; omega
private lemma isPenult_filter {n : ℕ} (hn : 1 ≤ n) {S : Finset (Fin n × Fin n)}
    {P : Fin n × Fin n → Prop} [DecidablePred P] (hS : S = Finset.univ.filter P) {rc cc : Fin n → ℕ}
    (hrc : ∀ r, (rowTokens S r).card = rc r)
    (hcc : ∀ c, (Finset.univ.filter fun y ↦ P (c, y)).card = cc c)
    (hr2 : ∀ r, 2 ≤ rc r) (hc2 : ∀ c, 2 ≤ cc c)
    (hno : ∀ p, P p → 3 ≤ cc p.1 → 3 ≤ rc p.2 → False) : IsPenult (dualTicDigraph n) S := by
  subst hS; exact (isPenult_dualTicDigraph_iff_row_col hn).mpr ⟨fun r ↦ hrc r ▸ hr2 r,
    fun c ↦ ((ccf P c).trans (hcc c)) ▸ hc2 c, fun p hp ⟨hc, hr⟩ ↦
      hno p (Finset.mem_filter.mp hp).2 (((ccf P p.1).trans (hcc p.1)) ▸ hc) (hrc p.2 ▸ hr)⟩
/-- Canonical dual-Tic penult family $\mathcal{A}_n$ (`2 * n` tokens for `2 ≤ n`). -/
def ticFamilyA (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p ↦ p.2 = p.1 ∨ p.2.val = (p.1.val + 1) % n
/-- Definitional unfolding of `ticFamilyA`. -/
lemma ticFamilyA_def (n : ℕ) :
    ticFamilyA n = Finset.univ.filter fun p ↦ p.2 = p.1 ∨ p.2.val = (p.1.val + 1) % n := by rfl
private lemma rcA {n : ℕ} (hn : 2 ≤ n) (r : Fin n) : (rowTokens (ticFamilyA n) r).card = 2 := by
  rw [ticFamilyA_def, crf]; refine cfPair r.val (if r.val = 0 then n - 1 else r.val - 1) r.isLt
    (by split_ifs <;> omega) (by split_ifs <;> omega) fun x ↦ ?_
  dsimp only; rw [Fin.ext_iff, eq_comm (a := r.val), eq_comm (a := r.val)]
  by_cases h1 : x.val + 1 < n
  · rw [Nat.mod_eq_of_lt h1]; split_ifs <;> omega
  · rw [show x.val + 1 = n by omega, Nat.mod_self]; split_ifs <;> omega
/-- Whenever `2 ≤ n`, `ticFamilyA n` has `2 * n` tokens. -/
theorem card_ticFamilyA {n : ℕ} (hn : 2 ≤ n) : (ticFamilyA n).card = 2 * n := by
  rw [← sum_card_rowTokens]; simp [rcA hn, mul_comm]
/-- Whenever `2 ≤ n`, `ticFamilyA n` is a penult of `dualTicDigraph n`. -/
theorem isPenult_dualTicDigraph_ticFamilyA {n : ℕ} (hn : 2 ≤ n) :
    IsPenult (dualTicDigraph n) (ticFamilyA n) := by
  have hmod (c : Fin n) : c.val ≠ (c.val + 1) % n := by
    by_cases h1 : c.val + 1 < n
    · rw [Nat.mod_eq_of_lt h1]; omega
    · rw [show c.val + 1 = n by omega, Nat.mod_self]; omega
  exact isPenult_filter (by omega) (ticFamilyA_def n) (rcA hn)
    (fun c ↦ cfPair c.val ((c.val + 1) % n) c.isLt (Nat.mod_lt _ (by omega)) (hmod c)
      fun _ ↦ by dsimp; rw [Fin.ext_iff]) (fun _ ↦ le_refl 2) (fun _ ↦ le_refl 2)
    fun _ _ h _ ↦ by omega
/-- Canonical dual-Tic penult family $\mathcal{B}_n$ (`3 * (n - 1)` tokens for `3 ≤ n`). -/
def ticFamilyB (n : ℕ) : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦
  (p.1.val = 0 ∧ p.2.val < n - 1) ∨ (0 < p.1.val ∧ (p.2.val = n - 1 ∨ p.1.val + p.2.val = n - 1))
/-- Definitional unfolding of `ticFamilyB`. -/
lemma ticFamilyB_def (n : ℕ) : ticFamilyB n = Finset.univ.filter fun p ↦
    (p.1.val = 0 ∧ p.2.val < n - 1) ∨
      (0 < p.1.val ∧ (p.2.val = n - 1 ∨ p.1.val + p.2.val = n - 1)) := by rfl
private lemma rcB {n : ℕ} (hn : 3 ≤ n) (r : Fin n) :
    (rowTokens (ticFamilyB n) r).card = if r.val < n - 1 then 2 else n - 1 := by
  rw [ticFamilyB_def, crf]; split_ifs
  · exact cfPair 0 (n - 1 - r.val) (by omega) (by omega) (by omega) fun _ ↦ by dsimp; omega
  · exact cfLe 1 (by omega) fun _ ↦ by dsimp; omega
/-- Whenever `3 ≤ n`, `ticFamilyB n` has `3 * (n - 1)` tokens. -/
theorem card_ticFamilyB {n : ℕ} (hn : 3 ≤ n) : (ticFamilyB n).card = 3 * (n - 1) := by
  rw [card_pw2 (n - 1) 2 (n - 1) (by omega) (rcB hn), show n - (n - 1) = 1 by omega]; omega
/-- Whenever `3 ≤ n`, `ticFamilyB n` is a penult of `dualTicDigraph n`. -/
theorem isPenult_dualTicDigraph_ticFamilyB {n : ℕ} (hn : 3 ≤ n) :
    IsPenult (dualTicDigraph n) (ticFamilyB n) := by
  refine isPenult_filter (by omega) (ticFamilyB_def n) (rcB hn)
    (cc := fun c ↦ if c.val = 0 then n - 1 else 2) (fun c ↦ ?_) (fun _ ↦ by split_ifs <;> omega)
    (fun _ ↦ by split_ifs <;> omega) fun _ _ hc hr ↦ by split_ifs at hc hr <;> omega
  split_ifs
  · exact cfLt (n - 1) (by omega) fun _ ↦ by dsimp; omega
  · exact cfPair (n - 1 - c.val) (n - 1) (by omega) (by omega) (by omega) fun _ ↦ by dsimp; omega
/-- Canonical dual-Tic penult family $\mathcal{C}_n$ (`4 * (n - 2)` tokens for `4 ≤ n`). -/
def ticFamilyC (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p ↦ (p.1.val < 2 ∧ p.2.val < n - 2) ∨ (2 ≤ p.1.val ∧ n - 2 ≤ p.2.val)
/-- Definitional unfolding of `ticFamilyC`. -/
lemma ticFamilyC_def (n : ℕ) : ticFamilyC n = Finset.univ.filter fun p ↦
    (p.1.val < 2 ∧ p.2.val < n - 2) ∨ (2 ≤ p.1.val ∧ n - 2 ≤ p.2.val) := by rfl
private lemma rcC {n : ℕ} (hn : 4 ≤ n) (r : Fin n) :
    (rowTokens (ticFamilyC n) r).card = if r.val < n - 2 then 2 else n - 2 := by
  rw [ticFamilyC_def, crf]; split_ifs
  · exact cfLt 2 (by omega) fun _ ↦ by dsimp; omega
  · exact cfLe 2 (by omega) fun _ ↦ by dsimp; omega
/-- Whenever `4 ≤ n`, `ticFamilyC n` has `4 * (n - 2)` tokens. -/
theorem card_ticFamilyC {n : ℕ} (hn : 4 ≤ n) : (ticFamilyC n).card = 4 * (n - 2) := by
  rw [card_pw2 (n - 2) 2 (n - 2) (by omega) (rcC hn), show n - (n - 2) = 2 by omega]; omega
/-- Whenever `4 ≤ n`, `ticFamilyC n` is a penult of `dualTicDigraph n`. -/
theorem isPenult_dualTicDigraph_ticFamilyC {n : ℕ} (hn : 4 ≤ n) :
    IsPenult (dualTicDigraph n) (ticFamilyC n) := by
  refine isPenult_filter (by omega) (ticFamilyC_def n) (rcC hn)
    (cc := fun c ↦ if c.val < 2 then n - 2 else 2) (fun c ↦ ?_) (fun _ ↦ by split_ifs <;> omega)
    (fun _ ↦ by split_ifs <;> omega) fun _ _ hc hr ↦ by split_ifs at hc hr <;> omega
  split_ifs
  · exact cfLt (n - 2) (by omega) fun _ ↦ by dsimp; omega
  · rw [cfLe (n - 2) (by omega) fun _ ↦ by dsimp; omega]; omega
/-- Disjoint diagonal block sum placing `S₁` in `[0..k-1]^2` and `S₂` in `[k..k+m-1]^2`. -/
def ticBlockSum {k m : ℕ} (S₁ : Finset (Fin k × Fin k)) (S₂ : Finset (Fin m × Fin m)) :
    Finset (Fin (k + m) × Fin (k + m)) :=
  S₁.image (fun p ↦ (p.1.castAdd m, p.2.castAdd m)) ∪
    S₂.image (fun p ↦ (p.1.natAdd k, p.2.natAdd k))
/-- Definitional unfolding of `ticBlockSum`. -/
lemma ticBlockSum_def {k m : ℕ} (S₁ : Finset (Fin k × Fin k)) (S₂ : Finset (Fin m × Fin m)) :
    ticBlockSum S₁ S₂ = S₁.image (fun p ↦ (p.1.castAdd m, p.2.castAdd m)) ∪
      S₂.image (fun p ↦ (p.1.natAdd k, p.2.natAdd k)) := by rfl
private lemma castAdd_prod_inj (k m : ℕ) :
    Function.Injective (fun p : Fin k × Fin k ↦ (p.1.castAdd m, p.2.castAdd m)) :=
  fun _ _ h ↦ Prod.ext (Fin.castAdd_injective k m (congrArg Prod.fst h))
    (Fin.castAdd_injective k m (congrArg Prod.snd h))
private lemma natAdd_prod_inj (k m : ℕ) :
    Function.Injective (fun p : Fin m × Fin m ↦ (p.1.natAdd k, p.2.natAdd k)) :=
  fun _ _ h ↦ Prod.ext (Fin.natAdd_injective m k (congrArg Prod.fst h))
    (Fin.natAdd_injective m k (congrArg Prod.snd h))
/-- Token count of `ticBlockSum S₁ S₂` equals `S₁.card + S₂.card`. -/
theorem card_ticBlockSum {k m : ℕ} (S₁ : Finset (Fin k × Fin k)) (S₂ : Finset (Fin m × Fin m)) :
    (ticBlockSum S₁ S₂).card = S₁.card + S₂.card := by
  have hdisj : Disjoint (S₁.image fun p ↦ (p.1.castAdd m, p.2.castAdd m))
      (S₂.image fun p ↦ (p.1.natAdd k, p.2.natAdd k)) := Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
    obtain ⟨q₁, -, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨q₂, -, hq⟩ := Finset.mem_image.mp h2
    have := congrArg (·.1.val) hq; simp only [Fin.val_natAdd, Fin.val_castAdd] at this; omega
  rw [ticBlockSum_def, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (castAdd_prod_inj k m),
    Finset.card_image_of_injective _ (natAdd_prod_inj k m)]
private lemma rcBS_left {k m : ℕ} (S₁ : Finset (Fin k × Fin k)) (S₂ : Finset (Fin m × Fin m))
    (r : Fin k) : (rowTokens (ticBlockSum S₁ S₂) (r.castAdd m)).card = (rowTokens S₁ r).card := by
  rw [← Finset.card_image_of_injective (rowTokens S₁ r) (castAdd_prod_inj k m)]
  congr 1; ext p; simp only [mem_rowTokens_iff, ticBlockSum_def, Finset.mem_union, Finset.mem_image]
  refine ⟨?_, fun ⟨q, ⟨hq, e⟩, hp⟩ ↦ ⟨.inl ⟨q, hq, hp⟩, hp ▸ e ▸ rfl⟩⟩
  rintro ⟨⟨q, hq, rfl⟩ | ⟨q, -, rfl⟩, hpr⟩
  · exact ⟨q, ⟨hq, Fin.castAdd_injective k m hpr⟩, rfl⟩
  · have := congrArg Fin.val hpr; simp only [Fin.val_natAdd, Fin.val_castAdd] at this; omega
private lemma rcBS_right {k m : ℕ} (S₁ : Finset (Fin k × Fin k)) (S₂ : Finset (Fin m × Fin m))
    (r : Fin m) : (rowTokens (ticBlockSum S₁ S₂) (r.natAdd k)).card = (rowTokens S₂ r).card := by
  rw [← Finset.card_image_of_injective (rowTokens S₂ r) (natAdd_prod_inj k m)]
  congr 1; ext p; simp only [mem_rowTokens_iff, ticBlockSum_def, Finset.mem_union, Finset.mem_image]
  refine ⟨?_, fun ⟨q, ⟨hq, e⟩, hp⟩ ↦ ⟨.inr ⟨q, hq, hp⟩, hp ▸ e ▸ rfl⟩⟩
  rintro ⟨⟨q, -, rfl⟩ | ⟨q, hq, rfl⟩, hpr⟩
  · have := congrArg Fin.val hpr; simp only [Fin.val_castAdd, Fin.val_natAdd] at this; omega
  · exact ⟨q, ⟨hq, Fin.natAdd_injective m k hpr⟩, rfl⟩
/-- The diagonal block sum of two dual-Tic penults is again a dual-Tic penult. -/
theorem isPenult_dualTicDigraph_ticBlockSum {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m)
    {S₁ : Finset (Fin k × Fin k)} {S₂ : Finset (Fin m × Fin m)}
    (h1 : IsPenult (dualTicDigraph k) S₁) (h2 : IsPenult (dualTicDigraph m) S₂) :
    IsPenult (dualTicDigraph (k + m)) (ticBlockSum S₁ S₂) := by
  have hsw : (ticBlockSum S₁ S₂).map (gridSwap (k + m)).toEmbedding =
      ticBlockSum (S₁.map (gridSwap k).toEmbedding) (S₂.map (gridSwap m).toEmbedding) := by
    ext p; simp only [Finset.mem_map, ticBlockSum_def, Finset.mem_union, Finset.mem_image,
      Equiv.coe_toEmbedding, gridSwap_apply]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩, rfl⟩
      · exact .inl ⟨a.swap, ⟨a, ha, rfl⟩, rfl⟩
      · exact .inr ⟨a.swap, ⟨a, ha, rfl⟩, rfl⟩
    · rintro (⟨_, ⟨a, ha, rfl⟩, rfl⟩ | ⟨_, ⟨a, ha, rfl⟩, rfl⟩)
      · exact ⟨_, .inl ⟨a, ha, rfl⟩, rfl⟩
      · exact ⟨_, .inr ⟨a, ha, rfl⟩, rfl⟩
  have hcL (c₁ : Fin k) : (colTokens (ticBlockSum S₁ S₂) (c₁.castAdd m)).card =
      (colTokens S₁ c₁).card := by
    rw [← card_rowTokens_map_gridSwap, hsw, rcBS_left, card_rowTokens_map_gridSwap]
  have hcR (c₂ : Fin m) : (colTokens (ticBlockSum S₁ S₂) (c₂.natAdd k)).card =
      (colTokens S₂ c₂).card := by
    rw [← card_rowTokens_map_gridSwap, hsw, rcBS_right, card_rowTokens_map_gridSwap]
  rw [isPenult_dualTicDigraph_iff_row_col hk] at h1
  rw [isPenult_dualTicDigraph_iff_row_col hm] at h2
  rw [isPenult_dualTicDigraph_iff_row_col (by omega)]
  have hsplit (x : Fin (k + m)) :
      (∃ x₁ : Fin k, x = x₁.castAdd m) ∨ (∃ x₂ : Fin m, x = x₂.natAdd k) :=
    (lt_or_ge x.val k).elim (fun hx ↦ .inl ⟨⟨x.val, hx⟩, Fin.ext rfl⟩)
      fun hx ↦ .inr ⟨⟨x.val - k, by omega⟩, Fin.ext (by simp; omega)⟩
  refine ⟨fun r ↦ (hsplit r).elim (fun ⟨r₁, e⟩ ↦ e ▸ rcBS_left S₁ S₂ r₁ ▸ h1.1 r₁)
      (fun ⟨r₂, e⟩ ↦ e ▸ rcBS_right S₁ S₂ r₂ ▸ h2.1 r₂),
    fun c ↦ (hsplit c).elim (fun ⟨c₁, e⟩ ↦ e ▸ hcL c₁ ▸ h1.2.1 c₁)
      (fun ⟨c₂, e⟩ ↦ e ▸ hcR c₂ ▸ h2.2.1 c₂), fun p hp ↦ ?_⟩
  rw [ticBlockSum_def, Finset.mem_union, Finset.mem_image, Finset.mem_image] at hp
  rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
  · rw [hcL, rcBS_left]; exact h1.2.2 q hq
  · rw [hcR, rcBS_right]; exact h2.2.2 q hq
/-- Sporadic dual-Tic penult family $\mathcal{D}_{n,9}$ (`4 * n - 9` tokens for `5 ≤ n`). -/
def ticFamilyD9 (n : ℕ) : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦
  ((p.1.val = 1 ∨ p.1.val = 2) ∧ p.2.val < n - 3) ∨
    (3 ≤ p.1.val ∧ (p.2.val = n - 3 ∨ p.2.val = n - 2)) ∨
    (p.1.val = 0 ∧ (p.2.val = n - 2 ∨ p.2.val = n - 1)) ∨ (p.1.val = 1 ∧ p.2.val = n - 1)
/-- Definitional unfolding of `ticFamilyD9`. -/
lemma ticFamilyD9_def (n : ℕ) : ticFamilyD9 n = Finset.univ.filter fun p ↦
    ((p.1.val = 1 ∨ p.1.val = 2) ∧ p.2.val < n - 3) ∨
      (3 ≤ p.1.val ∧ (p.2.val = n - 3 ∨ p.2.val = n - 2)) ∨
      (p.1.val = 0 ∧ (p.2.val = n - 2 ∨ p.2.val = n - 1)) ∨
      (p.1.val = 1 ∧ p.2.val = n - 1) := by rfl
private lemma rcD9 {n : ℕ} (hn : 5 ≤ n) (r : Fin n) : (rowTokens (ticFamilyD9 n) r).card =
    if r.val < n - 3 then 2 else if r.val = n - 3 then n - 3
    else if r.val = n - 2 then n - 2 else 2 := by
  rw [ticFamilyD9_def, crf]; split_ifs
  · exact cfPair 1 2 (by omega) (by omega) (by omega) fun _ ↦ by dsimp; omega
  · exact cfLe 3 (by omega) fun _ ↦ by dsimp; omega
  · rw [cfEqLe 0 3 (by omega) (by omega) fun _ ↦ by dsimp; omega]; omega
  · exact cfPair 0 1 (by omega) (by omega) (by omega) fun _ ↦ by dsimp; omega
/-- Whenever `5 ≤ n`, `ticFamilyD9 n` has `4 * n - 9` tokens. -/
theorem card_ticFamilyD9 {n : ℕ} (hn : 5 ≤ n) : (ticFamilyD9 n).card = 4 * n - 9 := by
  rw [card_pw4 (n - 3) (n - 2) _ _ _ _ (by omega) (by omega) (rcD9 hn)]; omega
/-- Whenever `5 ≤ n`, `ticFamilyD9 n` is a penult of `dualTicDigraph n`. -/
theorem isPenult_dualTicDigraph_ticFamilyD9 {n : ℕ} (hn : 5 ≤ n) :
    IsPenult (dualTicDigraph n) (ticFamilyD9 n) := by
  refine isPenult_filter (by omega) (ticFamilyD9_def n) (rcD9 hn)
    (cc := fun c ↦ if c.val = 0 then 2 else if c.val = 1 then n - 2 else if c.val = 2 then n - 3
      else 2) (fun c ↦ ?_) (fun _ ↦ by split_ifs <;> omega) (fun _ ↦ by split_ifs <;> omega)
    fun _ _ hc hr ↦ by split_ifs at hc <;> split_ifs at hr <;> omega
  split_ifs
  · exact cfPair (n - 2) (n - 1) (by omega) (by omega) (by omega) fun _ ↦ by dsimp; omega
  · rw [cfLtEq (n - 3) (n - 1) (by omega) (by omega) fun _ ↦ by dsimp; omega]; omega
  · exact cfLt (n - 3) (by omega) fun _ ↦ by dsimp; omega
  · exact cfPair (n - 3) (n - 2) (by omega) (by omega) (by omega) fun _ ↦ by dsimp; omega
/-- Sporadic dual-Tic penult family $\mathcal{D}_{n,10}$ (`4 * n - 10` tokens for `6 ≤ n`). -/
def ticFamilyD10 (n : ℕ) : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦
  ((p.1.val = 2 ∨ p.1.val = 3) ∧ p.2.val < n - 3) ∨
    (4 ≤ p.1.val ∧ (p.2.val = n - 3 ∨ p.2.val = n - 2)) ∨
    (p.1.val < 2 ∧ (p.2.val = n - 2 ∨ p.2.val = n - 1))
/-- Definitional unfolding of `ticFamilyD10`. -/
lemma ticFamilyD10_def (n : ℕ) : ticFamilyD10 n = Finset.univ.filter fun p ↦
    ((p.1.val = 2 ∨ p.1.val = 3) ∧ p.2.val < n - 3) ∨
      (4 ≤ p.1.val ∧ (p.2.val = n - 3 ∨ p.2.val = n - 2)) ∨
      (p.1.val < 2 ∧ (p.2.val = n - 2 ∨ p.2.val = n - 1)) := by rfl
private lemma rcD10 {n : ℕ} (hn : 6 ≤ n) (r : Fin n) : (rowTokens (ticFamilyD10 n) r).card =
    if r.val < n - 3 then 2 else if r.val = n - 3 then n - 4
    else if r.val = n - 2 then n - 2 else 2 := by
  rw [ticFamilyD10_def, crf]; split_ifs
  · exact cfPair 2 3 (by omega) (by omega) (by omega) fun _ ↦ by dsimp; omega
  · exact cfLe 4 (by omega) fun _ ↦ by dsimp; omega
  · rw [cfDisj (·.val < 2) (4 ≤ ·.val) (fun _ _ ↦ by omega) (fun _ ↦ by dsimp; omega),
      cfLt 2 (by omega) fun _ ↦ .rfl, cfLe 4 (by omega) fun _ ↦ .rfl]; omega
  · exact cfPair 0 1 (by omega) (by omega) (by omega) fun _ ↦ by dsimp; omega
/-- Whenever `6 ≤ n`, `ticFamilyD10 n` has `4 * n - 10` tokens. -/
theorem card_ticFamilyD10 {n : ℕ} (hn : 6 ≤ n) : (ticFamilyD10 n).card = 4 * n - 10 := by
  rw [card_pw4 (n - 3) (n - 2) _ _ _ _ (by omega) (by omega) (rcD10 hn)]; omega
/-- Whenever `6 ≤ n`, `ticFamilyD10 n` is a penult of `dualTicDigraph n`. -/
theorem isPenult_dualTicDigraph_ticFamilyD10 {n : ℕ} (hn : 6 ≤ n) :
    IsPenult (dualTicDigraph n) (ticFamilyD10 n) := by
  refine isPenult_filter (by omega) (ticFamilyD10_def n) (rcD10 hn)
    (cc := fun c ↦ if c.val < 2 then 2 else if c.val = 2 ∨ c.val = 3 then n - 3 else 2)
    (fun c ↦ ?_) (fun _ ↦ by split_ifs <;> omega) (fun _ ↦ by split_ifs <;> omega)
    fun _ _ hc hr ↦ by split_ifs at hc <;> split_ifs at hr <;> omega
  split_ifs
  · exact cfPair (n - 2) (n - 1) (by omega) (by omega) (by omega) fun _ ↦ by dsimp; omega
  · exact cfLt (n - 3) (by omega) fun _ ↦ by dsimp; omega
  · exact cfPair (n - 3) (n - 2) (by omega) (by omega) (by omega) fun _ ↦ by dsimp; omega
/-- Sporadic dual-Tic penult family $\mathcal{D}_{n,11}$ (`4 * n - 11` tokens for `6 ≤ n`). -/
def ticFamilyD11 (n : ℕ) : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦
  ((p.1.val = 2 ∨ p.1.val = 3) ∧ p.2.val < n - 4) ∨
    (4 ≤ p.1.val ∧ (p.2.val = n - 4 ∨ p.2.val = n - 3)) ∨
    (p.1.val = 0 ∧ (p.2.val = n - 2 ∨ p.2.val = n - 1)) ∨
    (p.1.val = 1 ∧ (p.2.val = n - 1 ∨ p.2.val = n - 3)) ∨ (p.1.val = 2 ∧ p.2.val = n - 2)
/-- Definitional unfolding of `ticFamilyD11`. -/
lemma ticFamilyD11_def (n : ℕ) : ticFamilyD11 n = Finset.univ.filter fun p ↦
    ((p.1.val = 2 ∨ p.1.val = 3) ∧ p.2.val < n - 4) ∨
      (4 ≤ p.1.val ∧ (p.2.val = n - 4 ∨ p.2.val = n - 3)) ∨
      (p.1.val = 0 ∧ (p.2.val = n - 2 ∨ p.2.val = n - 1)) ∨
      (p.1.val = 1 ∧ (p.2.val = n - 1 ∨ p.2.val = n - 3)) ∨
      (p.1.val = 2 ∧ p.2.val = n - 2) := by rfl
private lemma rcD11 {n : ℕ} (hn : 6 ≤ n) (r : Fin n) : (rowTokens (ticFamilyD11 n) r).card =
    if r.val < n - 4 then 2 else if r.val = n - 4 then n - 4
    else if r.val = n - 3 then n - 3 else 2 := by
  rw [ticFamilyD11_def, crf]; split_ifs
  · exact cfPair 2 3 (by omega) (by omega) (by omega) fun _ ↦ by dsimp; omega
  · exact cfLe 4 (by omega) fun _ ↦ by dsimp; omega
  · rw [cfEqLe 1 4 (by omega) (by omega) fun _ ↦ by dsimp; omega]; omega
  · refine cfPair 0 (if r.val = n - 2 then 2 else 1) (by omega) (by split_ifs <;> omega)
      (by split_ifs <;> omega) fun _ ↦ by dsimp; split_ifs <;> omega
/-- Whenever `6 ≤ n`, `ticFamilyD11 n` has `4 * n - 11` tokens. -/
theorem card_ticFamilyD11 {n : ℕ} (hn : 6 ≤ n) : (ticFamilyD11 n).card = 4 * n - 11 := by
  rw [card_pw4 (n - 4) (n - 3) _ _ _ _ (by omega) (by omega) (rcD11 hn)]; omega
/-- Whenever `6 ≤ n`, `ticFamilyD11 n` is a penult of `dualTicDigraph n`. -/
theorem isPenult_dualTicDigraph_ticFamilyD11 {n : ℕ} (hn : 6 ≤ n) :
    IsPenult (dualTicDigraph n) (ticFamilyD11 n) := by
  refine isPenult_filter (by omega) (ticFamilyD11_def n) (rcD11 hn)
    (cc := fun c ↦ if c.val < 2 then 2 else if c.val = 2 then n - 3 else if c.val = 3 then n - 4
      else 2) (fun c ↦ ?_) (fun _ ↦ by split_ifs <;> omega) (fun _ ↦ by split_ifs <;> omega)
    fun _ _ hc hr ↦ by split_ifs at hc <;> split_ifs at hr <;> omega
  split_ifs
  · refine cfPair (if c.val = 0 then n - 2 else n - 3) (n - 1) (by split_ifs <;> omega)
      (by omega) (by split_ifs <;> omega) fun _ ↦ by dsimp; split_ifs <;> omega
  · rw [cfLtEq (n - 4) (n - 2) (by omega) (by omega) fun _ ↦ by dsimp; omega]; omega
  · exact cfLt (n - 4) (by omega) fun _ ↦ by dsimp; omega
  · exact cfPair (n - 4) (n - 3) (by omega) (by omega) (by omega) fun _ ↦ by dsimp; omega
/-- Sporadic dual-Tic penult family $\mathcal{D}_{n,12}$ (`4 * n - 12` tokens for `6 ≤ n`). -/
def ticFamilyD12 (n : ℕ) : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦
  ((p.1.val = 2 ∨ p.1.val = 3) ∧ p.2.val < n - 4) ∨
    (4 ≤ p.1.val ∧ (p.2.val = n - 4 ∨ p.2.val = n - 3)) ∨
    (p.1.val < 2 ∧ (p.2.val = n - 2 ∨ p.2.val = n - 1))
/-- Definitional unfolding of `ticFamilyD12`. -/
lemma ticFamilyD12_def (n : ℕ) : ticFamilyD12 n = Finset.univ.filter fun p ↦
    ((p.1.val = 2 ∨ p.1.val = 3) ∧ p.2.val < n - 4) ∨
      (4 ≤ p.1.val ∧ (p.2.val = n - 4 ∨ p.2.val = n - 3)) ∨
      (p.1.val < 2 ∧ (p.2.val = n - 2 ∨ p.2.val = n - 1)) := by rfl
private lemma rcD12 {n : ℕ} (hn : 6 ≤ n) (r : Fin n) : (rowTokens (ticFamilyD12 n) r).card =
    if r.val < n - 4 then 2 else if r.val = n - 4 then n - 4
    else if r.val = n - 3 then n - 4 else 2 := by
  rw [ticFamilyD12_def, crf]; split_ifs
  · exact cfPair 2 3 (by omega) (by omega) (by omega) fun _ ↦ by dsimp; omega
  · exact cfLe 4 (by omega) fun _ ↦ by dsimp; omega
  · exact cfLe 4 (by omega) fun _ ↦ by dsimp; omega
  · exact cfPair 0 1 (by omega) (by omega) (by omega) fun _ ↦ by dsimp; omega
/-- Whenever `6 ≤ n`, `ticFamilyD12 n` has `4 * n - 12` tokens. -/
theorem card_ticFamilyD12 {n : ℕ} (hn : 6 ≤ n) : (ticFamilyD12 n).card = 4 * n - 12 := by
  rw [card_pw4 (n - 4) (n - 3) _ _ _ _ (by omega) (by omega) (rcD12 hn)]; omega
/-- Whenever `6 ≤ n`, `ticFamilyD12 n` is a penult of `dualTicDigraph n`. -/
theorem isPenult_dualTicDigraph_ticFamilyD12 {n : ℕ} (hn : 6 ≤ n) :
    IsPenult (dualTicDigraph n) (ticFamilyD12 n) := by
  refine isPenult_filter (by omega) (ticFamilyD12_def n) (rcD12 hn)
    (cc := fun c ↦ if c.val < 2 then 2 else if c.val = 2 ∨ c.val = 3 then n - 4 else 2)
    (fun c ↦ ?_) (fun _ ↦ by split_ifs <;> omega) (fun _ ↦ by split_ifs <;> omega)
    fun _ _ hc hr ↦ by split_ifs at hc <;> split_ifs at hr <;> omega
  split_ifs
  · exact cfPair (n - 2) (n - 1) (by omega) (by omega) (by omega) fun _ ↦ by dsimp; omega
  · exact cfLt (n - 4) (by omega) fun _ ↦ by dsimp; omega
  · exact cfPair (n - 4) (n - 3) (by omega) (by omega) (by omega) fun _ ↦ by dsimp; omega
/-- Sporadic dual-Tic penult family $\mathcal{D}_{n,13}$ (`4 * n - 13` tokens for `7 ≤ n`). -/
def ticFamilyD13 (n : ℕ) : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦
  ((p.1.val = 3 ∨ p.1.val = 4) ∧ p.2.val < n - 5) ∨
    (5 ≤ p.1.val ∧ (p.2.val = n - 5 ∨ p.2.val = n - 4)) ∨
    (p.1.val < 2 ∧ (p.2.val = n - 2 ∨ p.2.val = n - 1)) ∨
    (p.1.val = 2 ∧ (p.2.val = n - 4 ∨ p.2.val = n - 3)) ∨ (p.1.val = 3 ∧ p.2.val = n - 3)
/-- Definitional unfolding of `ticFamilyD13`. -/
lemma ticFamilyD13_def (n : ℕ) : ticFamilyD13 n = Finset.univ.filter fun p ↦
    ((p.1.val = 3 ∨ p.1.val = 4) ∧ p.2.val < n - 5) ∨
      (5 ≤ p.1.val ∧ (p.2.val = n - 5 ∨ p.2.val = n - 4)) ∨
      (p.1.val < 2 ∧ (p.2.val = n - 2 ∨ p.2.val = n - 1)) ∨
      (p.1.val = 2 ∧ (p.2.val = n - 4 ∨ p.2.val = n - 3)) ∨
      (p.1.val = 3 ∧ p.2.val = n - 3) := by rfl
private lemma rcD13 {n : ℕ} (hn : 7 ≤ n) (r : Fin n) : (rowTokens (ticFamilyD13 n) r).card =
    if r.val < n - 5 then 2 else if r.val = n - 5 then n - 5
    else if r.val = n - 4 then n - 4 else 2 := by
  rw [ticFamilyD13_def, crf]; split_ifs
  · exact cfPair 3 4 (by omega) (by omega) (by omega) fun _ ↦ by dsimp; omega
  · exact cfLe 5 (by omega) fun _ ↦ by dsimp; omega
  · rw [cfEqLe 2 5 (by omega) (by omega) fun _ ↦ by dsimp; omega]; omega
  · refine cfPair (if r.val = n - 3 then 2 else 0) (if r.val = n - 3 then 3 else 1)
      (by split_ifs <;> omega) (by split_ifs <;> omega) (by split_ifs <;> omega) fun _ ↦ by
        dsimp; split_ifs <;> omega
/-- Whenever `7 ≤ n`, `ticFamilyD13 n` has `4 * n - 13` tokens. -/
theorem card_ticFamilyD13 {n : ℕ} (hn : 7 ≤ n) : (ticFamilyD13 n).card = 4 * n - 13 := by
  rw [card_pw4 (n - 5) (n - 4) _ _ _ _ (by omega) (by omega) (rcD13 hn)]; omega
/-- Whenever `7 ≤ n`, `ticFamilyD13 n` is a penult of `dualTicDigraph n`. -/
theorem isPenult_dualTicDigraph_ticFamilyD13 {n : ℕ} (hn : 7 ≤ n) :
    IsPenult (dualTicDigraph n) (ticFamilyD13 n) := by
  refine isPenult_filter (by omega) (ticFamilyD13_def n) (rcD13 hn)
    (cc := fun c ↦ if c.val < 3 then 2 else if c.val = 3 then n - 4 else if c.val = 4 then n - 5
      else 2) (fun c ↦ ?_) (fun _ ↦ by split_ifs <;> omega) (fun _ ↦ by split_ifs <;> omega)
    fun _ _ hc hr ↦ by split_ifs at hc <;> split_ifs at hr <;> omega
  split_ifs
  · refine cfPair (if c.val < 2 then n - 2 else n - 4) (if c.val < 2 then n - 1 else n - 3)
      (by split_ifs <;> omega) (by split_ifs <;> omega) (by split_ifs <;> omega) fun _ ↦ by
        dsimp; split_ifs <;> omega
  · rw [cfLtEq (n - 5) (n - 3) (by omega) (by omega) fun _ ↦ by dsimp; omega]; omega
  · exact cfLt (n - 5) (by omega) fun _ ↦ by dsimp; omega
  · exact cfPair (n - 5) (n - 4) (by omega) (by omega) (by omega) fun _ ↦ by dsimp; omega
/-- Existence of dual-Tic penults of every size `x ∈ [2 * n, 4 * (n - 2)]` for `5 ≤ n`. -/
theorem exists_dualTic_isPenult_card_eq {n x : ℕ} (hn : 5 ≤ n) (hx_lo : 2 * n ≤ x)
    (hx_hi : x ≤ 4 * (n - 2)) :
    ∃ S : Finset (Fin n × Fin n), IsPenult (dualTicDigraph n) S ∧ S.card = x := by
  have hblk {k m : ℕ} (hkm : k + m = n) {S₁ : Finset (Fin k × Fin k)}
      {S₂ : Finset (Fin m × Fin m)} (hk : 1 ≤ k) (hm : 1 ≤ m) (h1 : IsPenult (dualTicDigraph k) S₁)
      (h2 : IsPenult (dualTicDigraph m) S₂) (hc : S₁.card + S₂.card = x) :
      ∃ S : Finset (Fin n × Fin n), IsPenult (dualTicDigraph n) S ∧ S.card = x := by
    subst hkm; exact ⟨_, isPenult_dualTicDigraph_ticBlockSum hk hm h1 h2,
      (card_ticBlockSum _ _).trans hc⟩
  if h : x = 2 * n then exact ⟨_, isPenult_dualTicDigraph_ticFamilyA (by omega),
    (card_ticFamilyA (by omega)).trans h.symm⟩
  else if h : x = 4 * (n - 2) then exact ⟨_, isPenult_dualTicDigraph_ticFamilyC (by omega),
    (card_ticFamilyC (by omega)).trans h.symm⟩
  else if h : x = 4 * n - 9 then
    exact ⟨_, isPenult_dualTicDigraph_ticFamilyD9 hn, (card_ticFamilyD9 hn).trans h.symm⟩
  else if h : x = 4 * n - 10 then exact ⟨_, isPenult_dualTicDigraph_ticFamilyD10 (by omega),
    (card_ticFamilyD10 (by omega)).trans h.symm⟩
  else if h : x = 4 * n - 11 then exact ⟨_, isPenult_dualTicDigraph_ticFamilyD11 (by omega),
    (card_ticFamilyD11 (by omega)).trans h.symm⟩
  else if hn6 : n = 6 then omega
  else if h : x = 4 * n - 12 then exact ⟨_, isPenult_dualTicDigraph_ticFamilyD12 (by omega),
    (card_ticFamilyD12 (by omega)).trans h.symm⟩
  else if h : x = 4 * n - 13 then exact ⟨_, isPenult_dualTicDigraph_ticFamilyD13 (by omega),
    (card_ticFamilyD13 (by omega)).trans h.symm⟩
  else if h : x ≤ 3 * n - 6 then
    exact hblk (by omega : (3 * n - 3 - x) + (n - (3 * n - 3 - x)) = n) (by omega) (by omega)
      (isPenult_dualTicDigraph_ticFamilyA (by omega))
      (isPenult_dualTicDigraph_ticFamilyB (by omega))
      (by rw [card_ticFamilyA (by omega), card_ticFamilyB (by omega)]; omega)
  else
    exact hblk (by omega : (4 * n - 11 - x) + (n - (4 * n - 11 - x)) = n) (by omega) (by omega)
      (isPenult_dualTicDigraph_ticFamilyB (by omega))
      (isPenult_dualTicDigraph_ticFamilyC (by omega))
      (by rw [card_ticFamilyB (by omega), card_ticFamilyC (by omega)]; omega)
/-- Classification for `n = 2`: `dualTicPenultSizes 2 = {4}`. -/
theorem dualTicPenultSizes_two : dualTicPenultSizes 2 = {4} :=
  Set.ext fun _ ↦ ⟨fun ⟨_, hS, hc⟩ ↦ hc ▸ card_eq_four_of_isPenult_dualTic_two hS,
    fun e ↦ e ▸ ⟨_, isPenult_dualTicDigraph_ticFamilyA (le_refl 2), card_ticFamilyA (le_refl 2)⟩⟩
/-- Classification for `n = 3`: `dualTicPenultSizes 3 = {6}`. -/
theorem dualTicPenultSizes_three : dualTicPenultSizes 3 = {6} :=
  Set.ext fun _ ↦ ⟨fun ⟨_, hS, hc⟩ ↦ hc ▸ card_eq_six_of_isPenult_dualTic_three hS,
    fun e ↦ e ▸ ⟨_, isPenult_dualTicDigraph_ticFamilyA (by omega), card_ticFamilyA (by omega)⟩⟩
/-- Classification for `n = 4`: `dualTicPenultSizes 4 = {8, 9}`. -/
theorem dualTicPenultSizes_four : dualTicPenultSizes 4 = {8, 9} := by
  ext k; simp only [mem_dualTicPenultSizes_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨_, hS, hc⟩ ↦ ?_, fun h ↦ h.elim
    (fun e ↦ e ▸ ⟨_, isPenult_dualTicDigraph_ticFamilyA (by omega), card_ticFamilyA (by omega)⟩)
    (fun e ↦ e ▸ ⟨_, isPenult_dualTicDigraph_ticFamilyB (by omega), card_ticFamilyB (by omega)⟩)⟩
  have := two_mul_le_card_of_isPenult_dualTic (by omega) hS
  have := card_le_nine_of_isPenult_dualTic_four hS; omega
/-- Classification for `5 ≤ n`: `dualTicPenultSizes n = Set.Icc (2 * n) (4 * (n - 2))`. -/
theorem dualTicPenultSizes_of_five_le {n : ℕ} (hn : 5 ≤ n) :
    dualTicPenultSizes n = Set.Icc (2 * n) (4 * (n - 2)) :=
  Set.ext fun _ ↦ ⟨fun ⟨_, hS, hc⟩ ↦ hc ▸ ⟨two_mul_le_card_of_isPenult_dualTic (by omega) hS,
    card_le_four_mul_sub_two_of_isPenult_dualTic hn hS⟩,
    fun ⟨hlo, hhi⟩ ↦ exists_dualTic_isPenult_card_eq hn hlo hhi⟩
/-- Primal **Impartial Tic** classification for `n = 2`: `ticPenultSizes 2 = {0}`. -/
theorem ticPenultSizes_two : ticPenultSizes 2 = {0} := by
  rw [ticPenultSizes_eq_image_dualTicPenultSizes, dualTicPenultSizes_two]; norm_num
/-- Primal **Impartial Tic** classification for `n = 3`: `ticPenultSizes 3 = {3}`. -/
theorem ticPenultSizes_three : ticPenultSizes 3 = {3} := by
  rw [ticPenultSizes_eq_image_dualTicPenultSizes, dualTicPenultSizes_three]; norm_num
/-- Primal **Impartial Tic** classification for `n = 4`: `ticPenultSizes 4 = {7, 8}`. -/
theorem ticPenultSizes_four : ticPenultSizes 4 = {7, 8} := by
  rw [ticPenultSizes_eq_image_dualTicPenultSizes, dualTicPenultSizes_four]
  ext k; simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨_, hm, e⟩ ↦ by rcases hm with rfl | rfl <;> omega, fun h ↦ h.elim
    (fun e ↦ ⟨9, .inr rfl, by omega⟩) (fun e ↦ ⟨8, .inl rfl, by omega⟩)⟩
/-- Primal **Impartial Tic** classification for `5 ≤ n`:
`ticPenultSizes n = Set.Icc (n ^ 2 - 4 * (n - 2)) (n ^ 2 - 2 * n)`. -/
theorem ticPenultSizes_of_five_le {n : ℕ} (hn : 5 ≤ n) :
    ticPenultSizes n = Set.Icc (n ^ 2 - 4 * (n - 2)) (n ^ 2 - 2 * n) := by
  rw [ticPenultSizes_eq_image_dualTicPenultSizes, dualTicPenultSizes_of_five_le hn]
  have : 4 * n ≤ n * n := by nlinarith
  have : 4 * (n - 2) ≤ n ^ 2 := by rw [sq]; omega
  ext k; simp only [Set.mem_image, Set.mem_Icc]
  exact ⟨fun ⟨_, ⟨_, _⟩, hm⟩ ↦ ⟨by omega, by omega⟩,
    fun ⟨_, _⟩ ↦ ⟨n ^ 2 - k, ⟨by omega, by omega⟩, by omega⟩⟩

end Papers.arxiv_2408_01837
