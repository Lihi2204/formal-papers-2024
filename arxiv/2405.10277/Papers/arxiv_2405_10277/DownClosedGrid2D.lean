module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Golovnev, Zeyu Guo, Pooya Hatami,
   Satyajeet Nagargoje, Chao Yan, "Hilbert Functions and Low-Degree Randomness Extractors",
   arXiv:2405.10277, https://arxiv.org/abs/2405.10277. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2405_10277.Defs

/-!
# Down-Closed Grid Structural Lemmas and 2D Base Case

Formalizes Lemma 4.7 (`lem:delta`), Lemma 4.8 (`lem:DeltaM`), and the 2-dimensional base case
of the Clements–Lindström compression theorem for finite grids (`arXiv:2405.10277`, Section 4.2).

## Main results

* `downCompl_spec`: `Δ(S)` is the unique inclusion-maximal down-closed subset with given
  degree-`≤ d` slice (`lem:delta`).
* `downCompl_lexFinalWeightLe_eq_lexInit`: `Δ(L_{≤ d}(m)) = M_F(|Δ(L_{≤ d}(m))|)` (`lem:DeltaM`).
* `rectInitCount_le_card_downClosed`: 2-dimensional Clements–Lindström lower bound for down-closed
  subsets of `Fin r₁ × Fin r₂` with `1 ≤ r₁ ≤ r₂`.
-/

public section

namespace Papers.arxiv_2405_10277

open Finset

/-! ### Section 4.2 Structural Lemmas: `lem:delta` and `lem:DeltaM` -/

/-- **Lemma 4.7** (`lem:delta`): for down-closed `T ⊆ F_{≤ d}` and `S = F_{≤ d} \ T`, `Δ(S)` is
the unique inclusion-maximal down-closed subset `U ⊆ F` with `U_{≤ d} = T`. -/
theorem downCompl_spec {n : ℕ} {r : Fin n → ℕ} {d : ℕ} {T : Finset (GridFin r)}
    (hT_sub : T ⊆ gridWeightLe r d) (hT_down : IsDownClosed T) :
    let S := gridWeightLe r d \ T
    IsDownClosed (downCompl S) ∧
    weightLe (downCompl S) d = T ∧
    ∀ U : Finset (GridFin r), IsDownClosed U → weightLe U d = T → U ⊆ downCompl S := by
  intro S
  have hdisj : ∀ U : Finset (GridFin r), IsDownClosed U → Disjoint S U →
      Disjoint (upClosure S) U := by
    intro U hU hSU
    rw [Finset.disjoint_left]
    intro a ha haU
    obtain ⟨b, hbS, hba⟩ := mem_upClosure.mp ha
    exact Finset.disjoint_left.mp hSU hbS (isDownClosed_iff.mp hU hba haU)
  have hdisj_T : Disjoint (upClosure S) T :=
    hdisj T hT_down (Finset.disjoint_left.mpr fun _ hS hT => (Finset.mem_sdiff.mp hS).2 hT)
  have hdown : IsDownClosed (downCompl S) := by
    rw [isDownClosed_iff]
    intro a b hab hb
    rw [mem_downCompl] at hb ⊢
    intro ha
    obtain ⟨c, hcS, hca⟩ := mem_upClosure.mp ha
    exact hb (mem_upClosure.mpr ⟨c, hcS, hca.trans hab⟩)
  have hwt : weightLe (downCompl S) d = T := by
    ext a
    simp only [mem_weightLe, mem_downCompl]
    constructor
    · rintro ⟨ha_not, ha_wt⟩
      by_contra ha_notT
      have haS : a ∈ S := Finset.mem_sdiff.mpr ⟨mem_gridWeightLe.mpr ha_wt, ha_notT⟩
      exact ha_not (mem_upClosure.mpr ⟨a, haS, le_rfl⟩)
    · intro haT
      exact ⟨Finset.disjoint_right.mp hdisj_T haT, mem_gridWeightLe.mp (hT_sub haT)⟩
  refine ⟨hdown, hwt, fun U hU hU_wt => ?_⟩
  have hSU : Disjoint S U := by
    rw [Finset.disjoint_left]
    intro a haS haU
    have ha' := Finset.mem_sdiff.mp haS
    have ha_in : a ∈ weightLe U d := mem_weightLe.mpr ⟨haU, mem_gridWeightLe.mp ha'.1⟩
    exact ha'.2 (hU_wt ▸ ha_in)
  intro a haU
  rw [mem_downCompl]
  exact Finset.disjoint_right.mp (hdisj U hU hSU) haU

private theorem lexFinalWeightLe_isUpper {n : ℕ} {r : Fin n → ℕ} {d m : ℕ}
    {x y : GridFin r} (hx : x ∈ lexFinalWeightLe r d m) (hy : y ∈ gridWeightLe r d)
    (hxy : toLex x ≤ toLex y) : y ∈ lexFinalWeightLe r d m := by
  obtain ⟨hx', hrank⟩ := mem_lexFinalWeightLe.mp hx
  refine mem_lexFinalWeightLe.mpr ⟨hy, ?_⟩
  have hle : (gridWeightLeOrderIso r d ⟨toLex x, hx'⟩).val ≤
      (gridWeightLeOrderIso r d ⟨toLex y, hy⟩).val :=
    (gridWeightLeOrderIso r d).monotone hxy
  exact le_trans hrank hle

/-- **Lemma 4.8** (`lem:DeltaM`): for `0 ≤ m ≤ |F_{≤ d}|` and `k = |Δ(L_{≤ d}(m))|`,
`Δ(L_{≤ d}(m)) = M_F(k)`. -/
theorem downCompl_lexFinalWeightLe_eq_lexInit {n : ℕ} (r : Fin n → ℕ) (d : ℕ) {m : ℕ}
    (hm : m ≤ (gridWeightLe r d).card) :
    downCompl (lexFinalWeightLe r d m) = lexInit r (downCompl (lexFinalWeightLe r d m)).card := by
  classical
  set L := lexFinalWeightLe r d m
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · have hL : L = ∅ := Finset.card_eq_zero.mp (card_lexFinalWeightLe r d hm)
    have hD : downCompl L = Finset.univ := by
      ext x
      simp [hL]
    rw [hD, Finset.card_univ]
    ext x
    simp only [Finset.mem_univ, mem_lexInit, true_iff]
    exact gridLexRank_lt_card r x
  · have hL_ne : L.Nonempty :=
      Finset.card_pos.mp (by rw [card_lexFinalWeightLe r d hm]; exact hm_pos)
    obtain ⟨x, hxL, hx_min⟩ := Finset.exists_min_image L (fun z => gridLexRank r z) hL_ne
    have hD_eq : downCompl L = lexInit r (gridLexRank r x) := by
      ext y
      simp only [mem_downCompl, mem_lexInit, mem_upClosure, not_exists, not_and]
      constructor
      · intro hy
        by_contra hge
        rw [not_lt, gridLexRank_le_iff] at hge
        rcases eq_or_lt_of_le hge with heq | hlt
        · have hxy : x = y := toLex.injective heq
          exact hy x hxL (hxy ▸ le_rfl)
        · obtain ⟨i, hpre, hxi⟩ := hlt
          by_cases htail : ∀ j : Fin n, i < j → (x j).val = 0
          · apply hy x hxL
            intro j
            rcases lt_trichotomy j i with hji | rfl | hij
            · exact le_of_eq (hpre j hji)
            · exact le_of_lt hxi
            · exact Fin.le_def.mpr (by rw [htail j hij]; exact Nat.zero_le _)
          · push Not at htail
            obtain ⟨j₀, hj₀_gt, hj₀_ne⟩ := htail
            have hj₀_pos : 1 ≤ (x j₀).val := Nat.pos_of_ne_zero hj₀_ne
            let x' : GridFin r := fun j =>
              if hji : j < i then x j
              else if hjeq : j = i then
                hjeq.symm ▸ (⟨(x i).val + 1,
                  lt_of_le_of_lt (Nat.succ_le_of_lt (Fin.lt_def.mp hxi)) (y i).isLt⟩ : Fin (r i))
              else ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) (x j).isLt⟩
            have hx'_wt : gridWeight x' ≤ gridWeight x := by
              have hsum : gridWeight x' + (x j₀).val ≤ gridWeight x + 1 := by
                have hx'_eq : gridWeight x' = (∑ j ∈ Finset.univ.filter (· < i), (x j).val) +
                    ((x i).val + 1) := by
                  rw [gridWeight_eq_sum,
                    ← Finset.sum_filter_add_sum_filter_not Finset.univ (· < i)]
                  congr 1
                  · refine Finset.sum_congr rfl fun j hj => ?_
                    have hltj : j < i := (Finset.mem_filter.mp hj).2
                    simp [x', hltj]
                  · rw [Finset.sum_eq_single i]
                    · simp [x']
                    · intro j hj hne
                      have hnotlt : ¬ j < i := (Finset.mem_filter.mp hj).2
                      simp [x', hnotlt, hne]
                    · intro hi
                      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, lt_irrefl i⟩) hi
                have hx_ge : (∑ j ∈ Finset.univ.filter (· < i), (x j).val) + (x i).val +
                    (x j₀).val ≤ gridWeight x := by
                  rw [gridWeight_eq_sum,
                    ← Finset.sum_filter_add_sum_filter_not Finset.univ (· < i)]
                  have hi_mem : i ∈ Finset.univ.filter (fun j => ¬ j < i) :=
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_irrefl i⟩
                  have hj₀_mem : j₀ ∈ (Finset.univ.filter (fun j => ¬ j < i)).erase i :=
                    Finset.mem_erase.mpr ⟨ne_of_gt hj₀_gt,
                      Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt_of_gt hj₀_gt⟩⟩
                  have hrest : (x i).val + (x j₀).val ≤
                      ∑ j ∈ Finset.univ.filter (fun j => ¬ j < i), (x j).val := by
                    rw [← Finset.add_sum_erase _ _ hi_mem]
                    exact Nat.add_le_add_left (Finset.single_le_sum (f := fun j => (x j).val)
                      (fun _ _ => Nat.zero_le _) hj₀_mem) _
                  omega
                omega
              omega
            have hx'_mem_wd : x' ∈ gridWeightLe r d :=
              mem_gridWeightLe.mpr (hx'_wt.trans (mem_gridWeightLe.mp
                (lexFinalWeightLe_subset r d m hxL)))
            have hx_lt_x' : toLex x < toLex x' := by
              refine ⟨i, fun j hji => ?_, ?_⟩
              · simp [x', hji]
              · change (x i).val < (x' i).val
                simp [x']
            have hx'_L : x' ∈ L := lexFinalWeightLe_isUpper hxL hx'_mem_wd (le_of_lt hx_lt_x')
            have hx'_le_y : x' ≤ y := by
              intro j
              by_cases hji : j < i
              · simp only [x', hji, ↓reduceDIte]
                exact le_of_eq (hpre j hji)
              · by_cases hjeq : j = i
                · subst hjeq
                  simp only [x', lt_irrefl, ↓reduceDIte, Fin.le_def]
                  exact Nat.succ_le_of_lt (Fin.lt_def.mp hxi)
                · simp only [x', hji, hjeq, ↓reduceDIte, Fin.le_def]
                  exact Nat.zero_le _
            exact hy x' hx'_L hx'_le_y
      · intro hy b hbL hby
        have hxb : gridLexRank r x ≤ gridLexRank r b := hx_min b hbL
        have hby' : gridLexRank r b ≤ gridLexRank r y := gridLexRank_le_iff.mpr (toLex_le_of_le hby)
        omega
    rw [hD_eq, card_lexInit r (le_of_lt (gridLexRank_lt_card r x))]

/-- Helper companion to Lemma 4.8: when `0 < m ≤ |F_{≤ d}|` and `k = |Δ(L_{≤ d}(m))|`, the `k`-th
element in lex order has weight `≤ d`, so `|M_F(k + 1)_{≤ d}| = |M_F(k)_{≤ d}| + 1`. -/
theorem card_weightLe_lexInit_succ_of_downCompl {n : ℕ} (r : Fin n → ℕ) (d : ℕ) {m : ℕ}
    (hm_pos : 0 < m) (hm : m ≤ (gridWeightLe r d).card) :
    let k := (downCompl (lexFinalWeightLe r d m)).card
    (weightLe (lexInit r (k + 1)) d).card = (weightLe (lexInit r k) d).card + 1 := by
  classical
  intro k
  set L := lexFinalWeightLe r d m
  have hL_ne : L.Nonempty := Finset.card_pos.mp (by rw [card_lexFinalWeightLe r d hm]; exact hm_pos)
  obtain ⟨x, hxL, hx_min⟩ := Finset.exists_min_image L (fun z => gridLexRank r z) hL_ne
  have hD_eq := downCompl_lexFinalWeightLe_eq_lexInit r d hm
  have hx_notD : x ∉ downCompl L := by
    rw [mem_downCompl, not_not]
    exact mem_upClosure.mpr ⟨x, hxL, le_rfl⟩
  have hkx : k ≤ gridLexRank r x := by
    by_contra hlt
    rw [not_le] at hlt
    exact hx_notD (hD_eq ▸ mem_lexInit.mpr hlt)
  have hxk : gridLexRank r x ≤ k := by
    by_contra hgt
    rw [not_le] at hgt
    have hk_lt : k < Fintype.card (GridFin r) :=
      lt_of_lt_of_le hgt (le_of_lt (gridLexRank_lt_card r x))
    let y : GridFin r := ofLex ((gridLexOrderIso r).symm ⟨k, hk_lt⟩)
    have hy_rank : gridLexRank r y = k := gridLexRank_orderIso_symm r ⟨k, hk_lt⟩
    have hy_lt : toLex y < toLex x := gridLexRank_lt_iff.mp (by omega)
    have hy_inD : y ∈ downCompl L := by
      rw [mem_downCompl]
      intro hyU
      obtain ⟨b, hbL, hby⟩ := mem_upClosure.mp hyU
      have hxb := hx_min b hbL
      have hby' := gridLexRank_le_iff.mpr (toLex_le_of_le hby)
      omega
    have hy_lt_k : gridLexRank r y < k := mem_lexInit.mp (hD_eq ▸ hy_inD)
    omega
  have hrank_x : gridLexRank r x = k := le_antisymm hxk hkx
  have hx_wt : gridWeight x ≤ d := mem_gridWeightLe.mp (lexFinalWeightLe_subset r d m hxL)
  have hins : weightLe (lexInit r (k + 1)) d = insert x (weightLe (lexInit r k) d) := by
    ext z
    simp only [mem_weightLe, mem_lexInit, Finset.mem_insert]
    constructor
    · rintro ⟨hz, hzw⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hz with hlt | heq
      · exact Or.inr ⟨hlt, hzw⟩
      · exact Or.inl (gridLexRank_injective r (heq.trans hrank_x.symm))
    · rintro (rfl | ⟨hlt, hzw⟩)
      · exact ⟨by omega, hx_wt⟩
      · exact ⟨Nat.lt_succ_of_lt hlt, hzw⟩
  rw [hins, Finset.card_insert_of_notMem]
  simp [mem_weightLe, mem_lexInit, hrank_x]

/-! ### Clements–Lindström Compression Proof of Theorem 4.5 (`thm:general-BD`) -/

section DimensionTwo

/-- Count of points `(i, j) ∈ Fin r₁ × Fin r₂` among the first `k` in lex order with `i + j ≤ d`. -/
def rectInitCount (r₁ r₂ k d : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin r₁ × Fin r₂)).filter fun p =>
    p.1.val * r₂ + p.2.val < k ∧ p.1.val + p.2.val ≤ d).card

/-- Definitional formula for `rectInitCount`. -/
theorem rectInitCount_eq (r₁ r₂ k d : ℕ) :
    rectInitCount r₁ r₂ k d =
      ((Finset.univ : Finset (Fin r₁ × Fin r₂)).filter fun p =>
        p.1.val * r₂ + p.2.val < k ∧ p.1.val + p.2.val ≤ d).card := by
  rfl

/-- Row-wise formula for `rectInitCount r₁ r₂ k d` when `k = q * r₂ + rem` (`k ≤ r₁ * r₂`). -/
private theorem rectInitCount_eq_sum {r₁ r₂ k d : ℕ} (hr₂ : 0 < r₂) (hk : k ≤ r₁ * r₂) :
    rectInitCount r₁ r₂ k d =
      (∑ i ∈ Finset.range (k / r₂), min r₂ (d + 1 - i)) +
        min (k % r₂) (d + 1 - k / r₂) := by
  set q := k / r₂
  set rem := k % r₂
  have hk_eq : k = q * r₂ + rem := by rw [mul_comm]; exact (Nat.div_add_mod k r₂).symm
  have hrem : rem < r₂ := Nat.mod_lt k hr₂
  have hq_le : q ≤ r₁ := Nat.div_le_of_le_mul (by rwa [mul_comm])
  have hrow : ∀ i : Fin r₁,
      ((Finset.univ : Finset (Fin r₂)).filter fun j =>
        i.val * r₂ + j.val < k ∧ i.val + j.val ≤ d).card =
        if i.val < q then min r₂ (d + 1 - i.val)
        else if i.val = q then min rem (d + 1 - q)
        else 0 := by
    intro i
    split_ifs with hlt heq
    · have hcond : ∀ j : Fin r₂, (i.val * r₂ + j.val < k ∧ i.val + j.val ≤ d) ↔
          j.val < min r₂ (d + 1 - i.val) := by
        intro j
        have hi : i.val * r₂ + j.val < k := by
          have : (i.val + 1) * r₂ ≤ q * r₂ := Nat.mul_le_mul_right r₂ hlt
          nlinarith [j.isLt]
        constructor
        · intro h; exact lt_min j.isLt (by omega)
        · intro h; exact ⟨hi, by have := lt_of_lt_of_le h (min_le_right _ _); omega⟩
      simp_rw [hcond]
      refine (Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_).trans (Finset.card_range _)
      · intro j hj; exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
      · intro _ _ _ _ h; exact Fin.ext h
      · intro t ht
        have ht' := Finset.mem_range.mp ht
        exact ⟨⟨t, lt_of_lt_of_le ht' (min_le_left _ _)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht'⟩, rfl⟩
    · have hcond : ∀ j : Fin r₂, (i.val * r₂ + j.val < k ∧ i.val + j.val ≤ d) ↔
          j.val < min rem (d + 1 - q) := by
        intro j
        rw [heq, hk_eq]
        constructor
        · intro h; exact lt_min (by omega) (by omega)
        · intro h
          have h1 := lt_of_lt_of_le h (min_le_left _ _)
          have h2 := lt_of_lt_of_le h (min_le_right _ _)
          exact ⟨by omega, by omega⟩
      simp_rw [hcond]
      refine (Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_).trans (Finset.card_range _)
      · intro j hj; exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
      · intro _ _ _ _ h; exact Fin.ext h
      · intro t ht
        have ht' := Finset.mem_range.mp ht
        exact ⟨⟨t, lt_trans (lt_of_lt_of_le ht' (min_le_left _ _)) hrem⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht'⟩, rfl⟩
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j _ h
      have hgt : q + 1 ≤ i.val := by omega
      have : (q + 1) * r₂ ≤ i.val * r₂ := Nat.mul_le_mul_right r₂ hgt
      nlinarith
  have hprod : rectInitCount r₁ r₂ k d =
      ∑ i : Fin r₁, ((Finset.univ : Finset (Fin r₂)).filter fun j =>
        i.val * r₂ + j.val < k ∧ i.val + j.val ≤ d).card := by
    rw [rectInitCount, Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.card_filter]
  rw [hprod]
  simp_rw [hrow]
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < q then min r₂ (d + 1 - i)
    else if i = q then min rem (d + 1 - q) else 0) r₁]
  rcases eq_or_lt_of_le hq_le with hqr | hqlt
  · have hrem0 : rem = 0 := by nlinarith
    rw [hqr, hrem0, Nat.zero_min, add_zero]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp [Finset.mem_range.mp hi]
  · have hsplit : Finset.range r₁ = Finset.range q ∪ {q} ∪
        ((Finset.range r₁).filter fun i => q < i) := by
      ext i
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_singleton, Finset.mem_filter]
      omega
    have h1 : Disjoint (Finset.range q) {q} := by
      rw [Finset.disjoint_singleton_right, Finset.mem_range]
      exact lt_irrefl q
    have h2 : Disjoint (Finset.range q ∪ {q}) ((Finset.range r₁).filter fun i => q < i) := by
      rw [Finset.disjoint_left]
      intro i hi hgt
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_singleton] at hi
      have := (Finset.mem_filter.mp hgt).2
      omega
    rw [hsplit, Finset.sum_union h2, Finset.sum_union h1, Finset.sum_singleton]
    have hleft : ∑ i ∈ Finset.range q, (if i < q then min r₂ (d + 1 - i)
        else if i = q then min rem (d + 1 - q) else 0) =
        ∑ i ∈ Finset.range q, min r₂ (d + 1 - i) :=
      Finset.sum_congr rfl fun i hi => by simp [Finset.mem_range.mp hi]
    have hmid : (if q < q then min r₂ (d + 1 - q)
        else if q = q then min rem (d + 1 - q) else 0) = min rem (d + 1 - q) := by simp
    have hright : ∑ i ∈ (Finset.range r₁).filter (fun i => q < i),
        (if i < q then min r₂ (d + 1 - i)
        else if i = q then min rem (d + 1 - q) else 0) = 0 :=
      Finset.sum_eq_zero fun i hi => by
        have hgt := (Finset.mem_filter.mp hi).2
        have h1' : ¬ i < q := by omega
        have h2' : i ≠ q := by omega
        simp [h1', h2']
    rw [hleft, hmid, hright, add_zero]

/-- Monotonicity in grid width for 2D lexicographic initial segments: increasing `m` to `m + 1`
when `r₁ ≤ m` and `k ≤ r₁ * m` never increases the number of points of weight `≤ d`. -/
private theorem rectInitCount_antitone_right {r₁ m k d : ℕ} (hr₁ : 1 ≤ r₁) (hrm : r₁ ≤ m)
    (hk : k ≤ r₁ * m) :
    rectInitCount r₁ (m + 1) k d ≤ rectInitCount r₁ m k d := by
  have hm_pos : 0 < m := lt_of_lt_of_le hr₁ hrm
  have hk' : k ≤ r₁ * (m + 1) := hk.trans (Nat.mul_le_mul_left r₁ (Nat.le_succ m))
  rw [rectInitCount_eq_sum hm_pos hk, rectInitCount_eq_sum (Nat.succ_pos m) hk']
  set q := k / m
  set r := k % m
  set t := d + 1
  have hk_eq : k = q * m + r := by rw [mul_comm]; exact (Nat.div_add_mod k m).symm
  have hr_lt : r < m := Nat.mod_lt k hm_pos
  have hq_le_r₁ : q ≤ r₁ := Nat.div_le_of_le_mul (by rwa [mul_comm])
  have hq_le_m : q ≤ m := hq_le_r₁.trans hrm
  by_cases htq : t ≤ q
  · -- When `d + 1 ≤ q`, the `m`-sum saturates at `∑_{i < t} (t - i)`.
    have hle_sum : ∀ (M Q R : ℕ),
        (∑ i ∈ Finset.range Q, min M (t - i)) + min R (t - Q) ≤
          ∑ i ∈ Finset.range t, (t - i) := by
      intro M Q R
      have hterm : ∀ i, min M (t - i) ≤ t - i := fun i => min_le_right _ _
      by_cases hQt : Q ≤ t
      · have hsplit : Finset.range t = Finset.range Q ∪
            ((Finset.range t).filter fun i => Q ≤ i) := by
          ext i; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_filter]; omega
        have hdisj : Disjoint (Finset.range Q) ((Finset.range t).filter fun i => Q ≤ i) := by
          rw [Finset.disjoint_left]; intro i h1 h2
          have := Finset.mem_range.mp h1; have := (Finset.mem_filter.mp h2).2; omega
        rw [hsplit, Finset.sum_union hdisj]
        refine Nat.add_le_add (Finset.sum_le_sum fun i _ => hterm i) ?_
        rcases eq_or_lt_of_le hQt with rfl | hQlt
        · simp
        · exact (min_le_right _ _).trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
            (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hQlt, le_rfl⟩))
      · have htQ : t ≤ Q := le_of_not_ge hQt
        have hR0 : min R (t - Q) = 0 := by
          have : t - Q = 0 := Nat.sub_eq_zero_of_le htQ
          simp [this]
        rw [hR0, add_zero]
        have hsplit : Finset.range Q = Finset.range t ∪
            ((Finset.range Q).filter fun i => t ≤ i) := by
          ext i; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_filter]; omega
        have hdisj : Disjoint (Finset.range t) ((Finset.range Q).filter fun i => t ≤ i) := by
          rw [Finset.disjoint_left]; intro i h1 h2
          have := Finset.mem_range.mp h1; have := (Finset.mem_filter.mp h2).2; omega
        rw [hsplit, Finset.sum_union hdisj]
        have hzero : ∑ i ∈ (Finset.range Q).filter (fun i => t ≤ i), min M (t - i) = 0 :=
          Finset.sum_eq_zero fun i hi => by
            have := (Finset.mem_filter.mp hi).2
            have : t - i = 0 := Nat.sub_eq_zero_of_le this
            simp [this]
        rw [hzero, add_zero]
        exact Finset.sum_le_sum fun i _ => hterm i
    have heq_m : (∑ i ∈ Finset.range q, min m (t - i)) + min r (t - q) =
        ∑ i ∈ Finset.range t, (t - i) := by
      have h1 : min r (t - q) = 0 := by simp [Nat.sub_eq_zero_of_le htq]
      rw [h1, add_zero]
      have hsplit : Finset.range q = Finset.range t ∪
          ((Finset.range q).filter fun i => t ≤ i) := by
        ext i; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_filter]; omega
      have hdisj : Disjoint (Finset.range t) ((Finset.range q).filter fun i => t ≤ i) := by
        rw [Finset.disjoint_left]; intro i h1 h2
        have := Finset.mem_range.mp h1; have := (Finset.mem_filter.mp h2).2; omega
      rw [hsplit, Finset.sum_union hdisj]
      have hzero : ∑ i ∈ (Finset.range q).filter (fun i => t ≤ i), min m (t - i) = 0 :=
        Finset.sum_eq_zero fun i hi => by
          have := (Finset.mem_filter.mp hi).2
          simp [Nat.sub_eq_zero_of_le this]
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_range.mp hi
      exact min_eq_right (by omega)
    rw [heq_m]
    exact hle_sum (m + 1) (k / (m + 1)) (k % (m + 1))
  · -- When `q < t`, every row `i ≤ q` has `t - i > 0`, so we compare complements `k - S`.
    have hqt : q < t := lt_of_not_ge htq
    have hcomp : ∀ (M Q R : ℕ), Q * M + R = k → Q < t →
        ((∑ i ∈ Finset.range Q, min M (t - i)) + min R (t - Q)) +
          ((∑ i ∈ Finset.range Q, (M + i - t)) + (R + Q - t)) = k := by
      intro M Q R hQR hQt
      have hrow_add : ∀ i ∈ Finset.range Q, min M (t - i) + (M + i - t) = M := by
        intro i hi
        have hi' := Finset.mem_range.mp hi
        omega
      have hsum_add : (∑ i ∈ Finset.range Q, min M (t - i)) +
          (∑ i ∈ Finset.range Q, (M + i - t)) = Q * M := by
        rw [← Finset.sum_add_distrib]
        calc ∑ i ∈ Finset.range Q, (min M (t - i) + (M + i - t))
            = ∑ _i ∈ Finset.range Q, M := Finset.sum_congr rfl hrow_add
          _ = Q * M := by simp
      have hlast : min R (t - Q) + (R + Q - t) = R := by omega
      omega
    have hsum_step : ∀ (Q : ℕ),
        (∑ i ∈ Finset.range Q, (m + 1 + i - t)) =
          (∑ i ∈ Finset.range Q, (m + i - t)) + min Q (m + Q - t) := by
      intro Q
      induction Q with
      | zero => simp
      | succ Q ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
        omega
    by_cases hrq : q ≤ r
    · have hk2 : k = (m + 1) * q + (r - q) := by
        have hmul : (m + 1) * q = q * m + q := by ring
        omega
      have hrq_lt : r - q < m + 1 := lt_of_le_of_lt (Nat.sub_le r q) (Nat.lt_succ_of_lt hr_lt)
      have hq' : k / (m + 1) = q := by
        conv_lhs => rw [hk2]
        rw [Nat.mul_add_div (Nat.succ_pos m), Nat.div_eq_of_lt hrq_lt, add_zero]
      have hr' : k % (m + 1) = r - q := by
        conv_lhs => rw [hk2]
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrq_lt]
      rw [hq', hr']
      have hc1 := hcomp m q r (by omega) hqt
      have hc2 := hcomp (m + 1) q (r - q) (by rw [mul_comm]; exact hk2.symm) hqt
      have hst := hsum_step q
      have hrqq : r - q + q = r := Nat.sub_add_cancel hrq
      rw [hrqq] at hc2
      have hkey : r + q - t ≤ min q (m + q - t) + (r - t) := by
        rcases le_total q (m + q - t) with hmin | hmin
        · rw [min_eq_left hmin]
          exact (fun a b c : ℕ => (by omega : a + b - c ≤ b + (a - c))) r q t
        · rw [min_eq_right hmin]
          exact le_trans (Nat.sub_le_sub_right (Nat.add_le_add_right (le_of_lt hr_lt) q) t)
            (Nat.le_add_right _ _)
      simp only [Nat.succ_eq_add_one] at *
      clear hcomp hsum_step
      omega
    · have hq_pos : 1 ≤ q := by omega
      have hk2 : k = (m + 1) * (q - 1) + (m + 1 + r - q) := by
        have h1 : (m + 1) * (q - 1) + (m + 1) = (m + 1) * q := by
          rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hq_pos]
        have h2 : (m + 1) * q = q * m + q := by ring
        omega
      have hq' : k / (m + 1) = q - 1 := by
        conv_lhs => rw [hk2]
        rw [Nat.mul_add_div (Nat.succ_pos m), Nat.div_eq_of_lt (by omega), add_zero]
      have hr' : k % (m + 1) = m + 1 + r - q := by
        conv_lhs => rw [hk2]
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      rw [hq', hr']
      have hc1 := hcomp m q r (by omega) hqt
      have hc2 := hcomp (m + 1) (q - 1) (m + 1 + r - q) (by rw [mul_comm]; exact hk2.symm)
        (by omega)
      have hst := hsum_step (q - 1)
      have hsplit_q : ∑ i ∈ Finset.range q, (m + i - t) =
          (∑ i ∈ Finset.range (q - 1), (m + i - t)) + (m + (q - 1) - t) := by
        conv_lhs => rw [← Nat.sub_add_cancel hq_pos]
        exact Finset.sum_range_succ _ _
      have hsub_eq : m + 1 + r - q + (q - 1) = m + r := by omega
      rw [hsub_eq] at hc2
      simp only [Nat.succ_eq_add_one] at *
      omega

/-- 2D Clements–Lindström theorem: for `1 ≤ r₁ ≤ r₂`, any down-closed subset `T` of
`Fin r₁ × Fin r₂` satisfies `rectInitCount r₁ r₂ |T| d ≤ |{(i, j) ∈ T | i + j ≤ d}|`. -/
theorem rectInitCount_le_card_downClosed :
    ∀ s r₁ r₂ : ℕ, r₁ + r₂ = s → 1 ≤ r₁ → r₁ ≤ r₂ →
      ∀ (d : ℕ) (T : Finset (Fin r₁ × Fin r₂)),
        (∀ ⦃a b : Fin r₁ × Fin r₂⦄, a.1 ≤ b.1 → a.2 ≤ b.2 → b ∈ T → a ∈ T) →
        rectInitCount r₁ r₂ T.card d ≤ (T.filter fun p => p.1.val + p.2.val ≤ d).card := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro r₁ r₂ hs hr₁ hle d T hT
    have hr₂ : 1 ≤ r₂ := le_trans hr₁ hle
    have hT_le : T.card ≤ r₁ * r₂ := by
      have := Finset.card_le_univ T
      simpa [Fintype.card_prod] using this
    by_cases hr1_eq : r₁ = 1
    · -- Base case `r₁ = 1`: `T` is necessarily the first `|T|` elements of row 0.
      subst hr1_eq
      have hT_eq : T =
        Finset.univ.filter fun p : Fin 1 × Fin r₂ => p.1.val * r₂ + p.2.val < T.card := by
        have hsub : T ⊆ Finset.univ.filter fun p : Fin 1 × Fin r₂ => p.2.val < T.card := by
          intro p hp
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          by_contra hge
          rw [not_lt] at hge
          have hlow : (Finset.univ.filter fun q : Fin 1 × Fin r₂ => q.2.val ≤ p.2.val) ⊆ T := by
            intro q hq
            have hq2 := (Finset.mem_filter.mp hq).2
            exact hT (le_of_eq (Subsingleton.elim q.1 p.1)) (Fin.le_def.mpr hq2) hp
          have hcard_low : p.2.val + 1 ≤ T.card := by
            have hbij : (Finset.univ.filter fun q : Fin 1 × Fin r₂ => q.2.val ≤ p.2.val).card =
                p.2.val + 1 := by
              refine (Finset.card_bij (fun q _ => q.2.val) ?_ ?_ ?_).trans (Finset.card_range _)
              · intro q hq
                exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hq).2)
              · intro q₁ _ q₂ _ h; exact Prod.ext (Subsingleton.elim _ _) (Fin.ext h)
              · intro t ht
                have ht' := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
                exact ⟨(⟨0, Nat.one_pos⟩, ⟨t, lt_of_le_of_lt ht' p.2.isLt⟩),
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht'⟩, rfl⟩
            exact hbij ▸ Finset.card_le_card hlow
          omega
        have hcard_rhs : (Finset.univ.filter fun p : Fin 1 × Fin r₂ => p.2.val < T.card).card =
            T.card := by
          refine (Finset.card_bij (fun p _ => p.2.val) ?_ ?_ ?_).trans (Finset.card_range _)
          · intro p hp; exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
          · intro p₁ _ p₂ _ h; exact Prod.ext (Subsingleton.elim _ _) (Fin.ext h)
          · intro t ht
            have ht' := Finset.mem_range.mp ht
            exact ⟨(⟨0, Nat.one_pos⟩, ⟨t, lt_of_lt_of_le ht' (by simpa using hT_le)⟩),
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht'⟩, rfl⟩
        have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hcard_rhs])
        conv_lhs => rw [heq]
        ext p
        simp
      rw [rectInitCount, ← Finset.filter_filter, ← hT_eq]
    · have hr1_ge2 : 2 ≤ r₁ := by omega
      -- Helper for Case A (row 0 is full)
      have hCaseA : ∀ (U : Finset (Fin r₁ × Fin r₂)),
          (∀ ⦃a b : Fin r₁ × Fin r₂⦄, a.1 ≤ b.1 → a.2 ≤ b.2 → b ∈ U → a ∈ U) →
          (∀ j : Fin r₂, (⟨0, hr₁⟩, j) ∈ U) →
          rectInitCount r₁ r₂ U.card d ≤ (U.filter fun p => p.1.val + p.2.val ≤ d).card := by
        intro U hU hrow0
        have hU_ge : r₂ ≤ U.card := by
          have : (Finset.univ.image fun j : Fin r₂ => (⟨0, hr₁⟩, j)) ⊆ U := by
            intro p hp
            obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp
            exact hrow0 j
          calc r₂ = (Finset.univ.image fun j : Fin r₂ => ((⟨0, hr₁⟩ : Fin r₁), j)).card := by
                rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
                  Finset.card_univ, Fintype.card_fin]
            _ ≤ U.card := Finset.card_le_card this
        have hU_le : U.card ≤ r₁ * r₂ := by
          have := Finset.card_le_univ U; simpa [Fintype.card_prod] using this
        -- Split `U` into row 0 and shifted rows `U'` on `Fin (r₁ - 1) × Fin r₂`.
        let lift : Fin (r₁ - 1) × Fin r₂ ↪ Fin r₁ × Fin r₂ :=
          ⟨fun p => (⟨p.1.val + 1, by omega⟩, p.2),
            fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h => by
              simp only [Prod.mk.injEq, Fin.mk.injEq, Nat.add_right_cancel_iff] at h
              exact Prod.ext (Fin.ext h.1) h.2⟩
        have hlift : ∀ p : Fin (r₁ - 1) × Fin r₂,
            lift p = (⟨p.1.val + 1, by omega⟩, p.2) := fun _ => rfl
        let U' : Finset (Fin (r₁ - 1) × Fin r₂) := Finset.univ.filter fun p => lift p ∈ U
        have hU'_down : ∀ ⦃a b : Fin (r₁ - 1) × Fin r₂⦄, a.1 ≤ b.1 → a.2 ≤ b.2 →
            b ∈ U' → a ∈ U' := by
          intro a b h1 h2 hb
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU ?_ h2 (Finset.mem_filter.mp hb).2⟩
          rw [hlift, hlift]
          exact Fin.le_def.mpr (by dsimp; omega)
        have hU_split : U.card = r₂ + U'.card := by
          have hdisj : Disjoint (Finset.univ.image fun j : Fin r₂ => ((⟨0, hr₁⟩ : Fin r₁), j))
              (U'.map lift) := by
            rw [Finset.disjoint_left]
            intro p hp1 hp2
            obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp1
            obtain ⟨q, _, hq⟩ := Finset.mem_map.mp hp2
            have := congrArg (fun z => z.1.val) hq
            simp [hlift] at this
          have hunion : U = (Finset.univ.image fun j : Fin r₂ => ((⟨0, hr₁⟩ : Fin r₁), j)) ∪
              U'.map lift := by
            ext ⟨i, j⟩
            simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
              Finset.mem_map, U', Finset.mem_filter]
            rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
            · have hi_eq : i = ⟨0, hr₁⟩ := Fin.ext hi0
              subst hi_eq
              exact ⟨fun _ => Or.inl ⟨j, rfl⟩, fun _ => hrow0 j⟩
            · constructor
              · intro hmem
                right
                have hcast : lift (⟨i.val - 1, by omega⟩, j) = (i, j) := by
                  rw [hlift]
                  exact Prod.ext (Fin.ext (by dsimp; omega)) rfl
                exact ⟨(⟨i.val - 1, by omega⟩, j), hcast.symm ▸ hmem, hcast⟩
              · rintro (⟨j', hj'⟩ | ⟨⟨i', j'⟩, hmem, hpair⟩)
                · have := congrArg (fun z => z.1.val) hj'; simp at this; omega
                · exact hpair ▸ hmem
          rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_map,
            Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), Finset.card_univ,
            Fintype.card_fin]
        rcases Nat.eq_zero_or_pos d with rfl | hd_pos
        · have h0_in : (⟨0, hr₁⟩, ⟨0, hr₂⟩) ∈ U.filter (fun p => p.1.val + p.2.val ≤ 0) :=
            Finset.mem_filter.mpr ⟨hrow0 ⟨0, hr₂⟩, by simp⟩
          have h1_le : 1 ≤ (U.filter fun p => p.1.val + p.2.val ≤ 0).card :=
            Finset.card_pos.mpr ⟨_, h0_in⟩
          have hrect1 : rectInitCount r₁ r₂ U.card 0 ≤ 1 := by
            rw [rectInitCount, Finset.card_le_one]
            intro p hp q hq
            have hp0 := (Finset.mem_filter.mp hp).2.2
            have hq0 := (Finset.mem_filter.mp hq).2.2
            exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
          exact hrect1.trans h1_le
        · have hd' : d = (d - 1) + 1 := by omega
          have hU_wt : (U.filter fun p => p.1.val + p.2.val ≤ d).card =
              min r₂ (d + 1) + (U'.filter fun p => p.1.val + p.2.val ≤ d - 1).card := by
            have hdisj : Disjoint
                ((Finset.univ.filter fun j : Fin r₂ => j.val ≤ d).image
                  fun j => ((⟨0, hr₁⟩ : Fin r₁), j))
                ((U'.filter fun p => p.1.val + p.2.val ≤ d - 1).map lift) := by
              rw [Finset.disjoint_left]
              intro p hp1 hp2
              obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp1
              obtain ⟨q, _, hq⟩ := Finset.mem_map.mp hp2
              have := congrArg (fun z => z.1.val) hq; simp [lift] at this
            have hunion : U.filter (fun p => p.1.val + p.2.val ≤ d) =
                ((Finset.univ.filter fun j : Fin r₂ => j.val ≤ d).image
                  fun j => ((⟨0, hr₁⟩ : Fin r₁), j)) ∪
                ((U'.filter fun p => p.1.val + p.2.val ≤ d - 1).map lift) := by
              ext ⟨i, j⟩
              simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
                true_and, Finset.mem_map, U']
              rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
              · have hi_eq : i = ⟨0, hr₁⟩ := Fin.ext hi0
                subst hi_eq
                constructor
                · rintro ⟨_, hle'⟩; left; exact ⟨j, by simpa using hle', rfl⟩
                · rintro (⟨j', hj', hpair⟩ | ⟨⟨i', j'⟩, _, hpair⟩)
                  · have := (Prod.mk.inj hpair).2; subst this; exact ⟨hrow0 j', by simpa using hj'⟩
                  · have := congrArg (fun z => z.1.val) hpair; simp [hlift] at this
              · constructor
                · rintro ⟨hmem, hle'⟩
                  right
                  have hcast : lift (⟨i.val - 1, by omega⟩, j) = (i, j) := by
                    rw [hlift]
                    exact Prod.ext (Fin.ext (by dsimp; omega)) rfl
                  exact ⟨(⟨i.val - 1, by omega⟩, j), ⟨hcast.symm ▸ hmem, by dsimp; omega⟩, hcast⟩
                · rintro (⟨j', _, hpair⟩ | ⟨⟨i', j'⟩, ⟨hmem, hle'⟩, hpair⟩)
                  · have := congrArg (fun z => z.1.val) hpair; simp at this; omega
                  · rw [hlift] at hpair hmem
                    have h1 : i'.val + 1 = i.val := congrArg (fun z => z.1.val) hpair
                    have h2 : j' = j := (Prod.mk.inj hpair).2
                    exact ⟨hpair ▸ hmem, by dsimp at hle'; omega⟩
            have hrow0_card : (Finset.univ.filter fun j : Fin r₂ => j.val ≤ d).card =
                min r₂ (d + 1) := by
              refine (Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_).trans (Finset.card_range _)
              · intro j hj
                exact Finset.mem_range.mpr
                  (lt_min j.isLt (Nat.lt_succ_of_le (Finset.mem_filter.mp hj).2))
              · intro _ _ _ _ h; exact Fin.ext h
              · intro t ht
                have ht' := Finset.mem_range.mp ht
                exact ⟨⟨t, lt_of_lt_of_le ht' (min_le_left _ _)⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                    Nat.lt_succ_iff.mp (lt_of_lt_of_le ht' (min_le_right _ _))⟩, rfl⟩
            rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_map,
              Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), hrow0_card]
          have hrect_split : rectInitCount r₁ r₂ U.card d =
              min r₂ (d + 1) + rectInitCount (r₁ - 1) r₂ U'.card (d - 1) := by
            have hU'_le : U'.card ≤ (r₁ - 1) * r₂ := by
              have := Finset.card_le_univ U'; simpa [Fintype.card_prod] using this
            rw [rectInitCount_eq_sum hr₂ hU_le, rectInitCount_eq_sum hr₂ hU'_le, hU_split]
            have hdiv : (r₂ + U'.card) / r₂ = U'.card / r₂ + 1 := by
              rw [add_comm, Nat.add_div_right _ hr₂]
            have hmod : (r₂ + U'.card) % r₂ = U'.card % r₂ := by
              rw [Nat.add_mod_left]
            rw [hdiv, hmod, Finset.sum_range_succ']
            have hshift : ∀ i, d + 1 - (i + 1) = (d - 1) + 1 - i := fun i => by omega
            simp_rw [hshift]
            simp only [Nat.sub_zero]
            omega
          rw [hrect_split, hU_wt]
          exact Nat.add_le_add_left (ih (r₁ - 1 + r₂) (by omega) (r₁ - 1) r₂ rfl
            (by omega) (by omega) (d - 1) U' hU'_down) _
      -- Now split into Case A, Case B, Case C1, Case C2
      by_cases hA : ∀ j : Fin r₂, (⟨0, hr₁⟩, j) ∈ T
      · exact hCaseA T hT hA
      · by_cases hB : ∀ j : Fin r₂, (⟨r₁ - 1, by omega⟩, j) ∉ T
        · -- Case B: last row is empty → embed into `Fin (r₁ - 1) × Fin r₂`.
          let emb : Fin (r₁ - 1) × Fin r₂ ↪ Fin r₁ × Fin r₂ :=
            ⟨fun p => (⟨p.1.val, by omega⟩, p.2),
              fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h => by
                simp only [Prod.mk.injEq, Fin.mk.injEq] at h
                exact Prod.ext (Fin.ext h.1) h.2⟩
          let T' : Finset (Fin (r₁ - 1) × Fin r₂) := Finset.univ.filter fun p => emb p ∈ T
          have hT'_down : ∀ ⦃a b : Fin (r₁ - 1) × Fin r₂⦄, a.1 ≤ b.1 → a.2 ≤ b.2 →
              b ∈ T' → a ∈ T' := fun a b h1 h2 hb =>
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT h1 h2 (Finset.mem_filter.mp hb).2⟩
          have hmap : T'.map emb = T := by
            ext ⟨i, j⟩
            simp only [Finset.mem_map, T', Finset.mem_filter, Finset.mem_univ, true_and, emb]
            constructor
            · rintro ⟨_, hmem, heq⟩; exact heq ▸ hmem
            · intro hmem
              have hi_lt : i.val < r₁ - 1 := by
                by_contra hge
                have hi_eq : i = ⟨r₁ - 1, by omega⟩ := Fin.ext (by dsimp; omega)
                exact hB j (hi_eq ▸ hmem)
              exact ⟨(⟨i.val, hi_lt⟩, j), hmem, rfl⟩
          have hcard_eq : T'.card = T.card := by rw [← hmap, Finset.card_map]
          have hwt_eq : (T'.filter fun p => p.1.val + p.2.val ≤ d).card =
              (T.filter fun p => p.1.val + p.2.val ≤ d).card := by
            rw [← hmap]
            refine Finset.card_bij (fun p _ => emb p) ?_ ?_ ?_
            · intro p hp
              have hp' := Finset.mem_filter.mp hp
              exact Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨p, hp'.1, rfl⟩, hp'.2⟩
            · intro _ _ _ _ h; exact emb.injective h
            · intro p hp
              have hp' := Finset.mem_filter.mp hp
              obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hp'.1
              exact ⟨q, Finset.mem_filter.mpr ⟨hq, hp'.2⟩, rfl⟩
          have hT'_le : T'.card ≤ (r₁ - 1) * r₂ := by
            have := Finset.card_le_univ T'; simpa [Fintype.card_prod] using this
          have hrect_eq : rectInitCount r₁ r₂ T.card d = rectInitCount (r₁ - 1) r₂ T'.card d := by
            rw [rectInitCount_eq_sum hr₂ hT_le, rectInitCount_eq_sum hr₂ hT'_le, hcard_eq]
          rw [hrect_eq, ← hwt_eq]
          exact ih (r₁ - 1 + r₂) (by omega) (r₁ - 1) r₂ rfl (by omega) (by omega) d T' hT'_down
        · -- Case C: row 0 not full and last row nonempty
          rcases lt_or_eq_of_le hle with hlt | heq
          · -- Subcase C1: `r₁ < r₂`, so last column is empty (`r₁ ≤ r₂ - 1`).
            have hlastCol : ∀ i : Fin r₁, (i, ⟨r₂ - 1, by omega⟩) ∉ T := by
              intro i hi
              apply hA
              intro j
              exact hT (a := (⟨0, hr₁⟩, j)) (b := (i, ⟨r₂ - 1, by omega⟩))
                (Fin.le_def.mpr (Nat.zero_le _)) (Fin.le_def.mpr (by dsimp; omega)) hi
            let emb : Fin r₁ × Fin (r₂ - 1) ↪ Fin r₁ × Fin r₂ :=
              ⟨fun p => (p.1, ⟨p.2.val, by omega⟩),
                fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h => by
                  simp only [Prod.mk.injEq, Fin.mk.injEq] at h
                  exact Prod.ext h.1 (Fin.ext h.2)⟩
            let T' : Finset (Fin r₁ × Fin (r₂ - 1)) := Finset.univ.filter fun p => emb p ∈ T
            have hT'_down : ∀ ⦃a b : Fin r₁ × Fin (r₂ - 1)⦄, a.1 ≤ b.1 → a.2 ≤ b.2 →
                b ∈ T' → a ∈ T' := fun a b h1 h2 hb =>
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT h1 h2 (Finset.mem_filter.mp hb).2⟩
            have hmap : T'.map emb = T := by
              ext ⟨i, j⟩
              simp only [Finset.mem_map, T', Finset.mem_filter, Finset.mem_univ, true_and, emb]
              constructor
              · rintro ⟨_, hmem, heq⟩; exact heq ▸ hmem
              · intro hmem
                have hj_lt : j.val < r₂ - 1 := by
                  by_contra hge
                  have hj_eq : j = ⟨r₂ - 1, by omega⟩ := Fin.ext (by dsimp; omega)
                  exact hlastCol i (hj_eq ▸ hmem)
                exact ⟨(i, ⟨j.val, hj_lt⟩), hmem, rfl⟩
            have hcard_eq : T'.card = T.card := by rw [← hmap, Finset.card_map]
            have hwt_eq : (T'.filter fun p => p.1.val + p.2.val ≤ d).card =
                (T.filter fun p => p.1.val + p.2.val ≤ d).card := by
              rw [← hmap]
              refine Finset.card_bij (fun p _ => emb p) ?_ ?_ ?_
              · intro p hp
                have hp' := Finset.mem_filter.mp hp
                exact Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨p, hp'.1, rfl⟩, hp'.2⟩
              · intro _ _ _ _ h; exact emb.injective h
              · intro p hp
                have hp' := Finset.mem_filter.mp hp
                obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hp'.1
                exact ⟨q, Finset.mem_filter.mpr ⟨hq, hp'.2⟩, rfl⟩
            have hT'_le : T'.card ≤ r₁ * (r₂ - 1) := by
              have := Finset.card_le_univ T'; simpa [Fintype.card_prod] using this
            have hmono := rectInitCount_antitone_right (d := d) hr₁ (by omega : r₁ ≤ r₂ - 1) hT'_le
            have hr2_eq : r₂ - 1 + 1 = r₂ := by omega
            rw [hr2_eq] at hmono
            rw [← hcard_eq, ← hwt_eq]
            exact hmono.trans (ih (r₁ + (r₂ - 1)) (by omega) r₁ (r₂ - 1) rfl hr₁
              (by omega) d T' hT'_down)
          · -- Subcase C2: `r₁ = r₂`, transpose `T` so row 0 becomes full → Case A!
            subst heq
            push Not at hB
            obtain ⟨j₀, hj₀⟩ := hB
            let swap : Fin r₁ × Fin r₁ ↪ Fin r₁ × Fin r₁ :=
              ⟨Prod.swap, Prod.swap_injective⟩
            let T' := T.map swap
            have hT'_down : ∀ ⦃a b : Fin r₁ × Fin r₁⦄, a.1 ≤ b.1 → a.2 ≤ b.2 →
                b ∈ T' → a ∈ T' := by
              intro a b h1 h2 hb
              obtain ⟨b', hb'T, rfl⟩ := Finset.mem_map.mp hb
              exact Finset.mem_map.mpr ⟨(a.2, a.1), hT h2 h1 hb'T, rfl⟩
            have hT'_row0 : ∀ j : Fin r₁, (⟨0, hr₁⟩, j) ∈ T' := by
              intro j
              have h0_in : (⟨r₁ - 1, by omega⟩, ⟨0, hr₁⟩) ∈ T :=
                hT (a := (⟨r₁ - 1, by omega⟩, ⟨0, hr₁⟩)) (b := (⟨r₁ - 1, by omega⟩, j₀))
                  le_rfl (Fin.le_def.mpr (Nat.zero_le _)) hj₀
              have hcol_in : (j, ⟨0, hr₁⟩) ∈ T :=
                hT (a := (j, ⟨0, hr₁⟩)) (b := (⟨r₁ - 1, by omega⟩, ⟨0, hr₁⟩))
                  (Fin.le_def.mpr (by dsimp; omega)) le_rfl h0_in
              exact Finset.mem_map.mpr ⟨(j, ⟨0, hr₁⟩), hcol_in, rfl⟩
            have hcard_eq : T'.card = T.card := Finset.card_map _
            have hwt_eq : (T'.filter fun p => p.1.val + p.2.val ≤ d).card =
                (T.filter fun p => p.1.val + p.2.val ≤ d).card := by
              refine Finset.card_bij (fun p _ => Prod.swap p) ?_ ?_ ?_
              · intro p hp
                have hp' := Finset.mem_filter.mp hp
                obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hp'.1
                exact Finset.mem_filter.mpr ⟨by simpa [swap] using hq,
                  by dsimp [swap] at hp' ⊢; omega⟩
              · intro _ _ _ _ h; exact Prod.swap_injective h
              · intro p hp
                have hp' := Finset.mem_filter.mp hp
                exact ⟨Prod.swap p, Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨p, hp'.1, rfl⟩,
                  by dsimp; omega⟩, Prod.swap_swap p⟩
            rw [← hcard_eq, ← hwt_eq]
            exact hCaseA T' hT'_down hT'_row0

end DimensionTwo

end Papers.arxiv_2405_10277
