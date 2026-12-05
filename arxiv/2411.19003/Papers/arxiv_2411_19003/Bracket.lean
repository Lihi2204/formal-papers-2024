module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Mackenzie, Abdallah Saffidine,
   "Refuting the Direct Sum Conjecture for Total Functions in Deterministic Communication
   Complexity", arXiv:2411.19003, https://arxiv.org/abs/2411.19003. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_19003.Projection
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bracket Families and Core Lower-Bound Lemmas

This module formalizes Section 4.1 (and Definition `def:bracket`) of `arXiv:2411.19003`:

- Bracket families `bracketSet` (`M[p, x, y]`, Definition `def:bracket`) and their deterministic
  communication complexity `bracketComplexity`.
- Monotonicity Lemma (`bracketComplexity_mono`, Lemma `lem:mono`).
- Extended Product of Projection Lemma (`extended_product_of_projections`, Lemma `lem:tuple`).
- Extended Maximum Projection Lemma (`bracketComplexity_max_projection`,
  Lemma `lem:TupleCorollary`).
- Extended Balancing Lemma (`bracketComplexity_balancing`, Lemma `lem:swap`).
- Transposition invariance of `M[1, x, y]` (`bracketComplexity_transpose`,
  Lemma `lem:transposeComp`).
- One-step partition lemma (`bracketComplexity_one_step_cases` and `bracketComplexity_one_step`,
  Lemma `lem:old-partition`).
-/

public section

namespace Papers.arxiv_2411_19003

open Cslib.Communication Finset

/-! ### Bracket Notation (Definition `def:bracket`) -/

/-- The bracket family `M[p, x, y]` (Definition `def:bracket`, `main.tex:2364-2379`): all extracted
submatrices `ε(M⟨p⟩, R, C)` where `R` is `m, ⌈mx⌉, p`-equipartitioned and `|C| = ⌈n^p y⌉`. -/
@[expose] def bracketSet (M : BoolGame) (p : ℕ) (x y : ℝ) : Set BoolGame :=
  { g | ∃ (R : Finset (Fin (M.rows * p))) (C : Finset (Fin (M.cols ^ p))),
    IsEquipartition M.rows ((M.rows : ℝ) * x) p R ∧
    #C = ⌈((M.cols : ℝ) ^ p) * y⌉₊ ∧
    g = (M.interlace p).extract R C }

/-- Deterministic communication complexity `D(M[p, x, y])` of a bracket family. -/
@[expose] noncomputable def bracketComplexity (M : BoolGame) (p : ℕ) (x y : ℝ) : ℕ :=
  setCommComplexity (bracketSet M p x y)

/-- The bracket family `M[p, x, y]` is nonempty whenever `0 < x ≤ 1` and `0 < y ≤ 1`. -/
theorem bracketSet_nonempty (M : BoolGame) (p : ℕ) {x y : ℝ}
    (_hx0 : 0 < x) (hx1 : x ≤ 1) (_hy0 : 0 < y) (hy1 : y ≤ 1) :
    (bracketSet M p x y).Nonempty := by
  have hT_le : ⌈(M.rows : ℝ) * x⌉₊ ≤ M.rows :=
    Nat.ceil_le.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) M.rows])
  obtain ⟨R, -, hR⟩ := exists_subset_isEquipartition
    (R := (Finset.univ : Finset (Fin (M.rows * p))))
    (T := (M.rows : ℝ) * x) fun γ ↦ by
      rw [univ_inter, card_rowBlock]
      exact hT_le
  have hC_le : ⌈((M.cols : ℝ) ^ p) * y⌉₊ ≤ M.cols ^ p := by
    refine Nat.ceil_le.mpr ?_
    have hpow : (0 : ℝ) ≤ (M.cols : ℝ) ^ p := by positivity
    have hcast : ((M.cols ^ p : ℕ) : ℝ) = (M.cols : ℝ) ^ p := by push_cast; rfl
    rw [hcast]
    nlinarith
  obtain ⟨C, -, hC⟩ :=
    Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin (M.cols ^ p))))
      (hC_le.trans_eq (by simp))
  exact ⟨(M.interlace p).extract R C, R, C, hR, hC, rfl⟩

/-- Lower-bound characterization of `bracketComplexity`. -/
theorem le_bracketComplexity_iff (M : BoolGame) (p : ℕ) {x y : ℝ} {k : ℕ}
    (hx0 : 0 < x) (hx1 : x ≤ 1) (hy0 : 0 < y) (hy1 : y ≤ 1) :
    k ≤ bracketComplexity M p x y ↔ ∀ g ∈ bracketSet M p x y, k ≤ g.commComplexity :=
  le_setCommComplexity_iff (bracketSet_nonempty M p hx0 hx1 hy0 hy1)

/-- If `M` has `0` rows, then `D(M[p, x, y]) = 0`. -/
theorem bracketComplexity_eq_zero_of_rows_zero {M : BoolGame} (hr : M.rows = 0)
    (p : ℕ) {x y : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) (hy0 : 0 < y) (hy1 : y ≤ 1) :
    bracketComplexity M p x y = 0 := by
  obtain ⟨g, hg⟩ := bracketSet_nonempty M p hx0 hx1 hy0 hy1
  have h0 : g.commComplexity = 0 := by
    rcases hg with ⟨R, C, -, -, rfl⟩
    have : IsEmpty (Fin (M.rows * p)) := by rw [hr, zero_mul]; infer_instance
    have hR0 : R.card = 0 := by rw [Finset.eq_empty_of_isEmpty R]; rfl
    exact BoolGame.commComplexity_eq_zero_of_rows_zero hR0
  exact Nat.eq_zero_of_le_zero (h0 ▸ setCommComplexity_le hg)

/-- If `M` has `0` columns and `1 ≤ p`, then `D(M[p, x, y]) = 0`. -/
theorem bracketComplexity_eq_zero_of_cols_zero {M : BoolGame} (hc : M.cols = 0)
    {p : ℕ} (hp : 1 ≤ p) {x y : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) (hy0 : 0 < y) (hy1 : y ≤ 1) :
    bracketComplexity M p x y = 0 := by
  obtain ⟨g, hg⟩ := bracketSet_nonempty M p hx0 hx1 hy0 hy1
  have h0 : g.commComplexity = 0 := by
    rcases hg with ⟨R, C, -, -, rfl⟩
    have hpow : M.cols ^ p = 0 := by rw [hc, zero_pow (by omega)]
    have hC0 : C.card = 0 := by
      have : IsEmpty (Fin (M.cols ^ p)) := by rw [hpow]; infer_instance
      rw [Finset.eq_empty_of_isEmpty C]; rfl
    exact BoolGame.commComplexity_eq_zero_of_cols_zero hC0
  exact Nat.eq_zero_of_le_zero (h0 ▸ setCommComplexity_le hg)

/-- `D(M[1, 1, 1]) = D(M)` (since `M[1, 1, 1]` consists solely of `ε(M⟨1⟩, univ, univ)`). -/
theorem bracketComplexity_one_one_one (M : BoolGame) :
    bracketComplexity M 1 1 1 = M.commComplexity := by
  have hne := bracketSet_nonempty M 1 (by norm_num) le_rfl (by norm_num) le_rfl
  obtain ⟨g, hg, hmin⟩ := exists_mem_commComplexity_eq hne
  rw [bracketComplexity, ← hmin]
  rcases hg with ⟨R, C, hR, hC, rfl⟩
  have hRuniv : R = Finset.univ := by
    apply Finset.eq_univ_of_card
    have hcard := hR.card
    simp at hcard
    simpa [Nat.mul_one] using hcard
  have hCuniv : C = Finset.univ := by
    apply Finset.eq_univ_of_card
    simpa using hC
  rw [hRuniv, hCuniv]
  have h1 := BoolGame.extract_subgame (M.interlace 1) Finset.univ Finset.univ
  have h2 := BoolGame.extract_univ_subgame (M.interlace 1)
  have h3 := BoolGame.interlace_one_equiv M
  exact le_antisymm ((h1.trans h3.1).commComplexity_le) ((h3.2.trans h2).commComplexity_le)

/-- Iterated ceiling identity `⌈⌈u⌉₊ / 2⌉₊ = ⌈u / 2⌉₊`. -/
theorem ceil_natCast_ceil_div_two (u : ℝ) : ⌈(⌈u⌉₊ : ℝ) / 2⌉₊ = ⌈u / 2⌉₊ := by
  refine le_antisymm ?_ ?_
  · apply Nat.ceil_le.mpr
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    have h1 : u / 2 ≤ (⌈u / 2⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : u ≤ ((2 * ⌈u / 2⌉₊ : ℕ) : ℝ) := by push_cast; linarith
    have h3 : ⌈u⌉₊ ≤ 2 * ⌈u / 2⌉₊ := Nat.ceil_le.mpr h2
    have h4 : (⌈u⌉₊ : ℝ) ≤ ((2 * ⌈u / 2⌉₊ : ℕ) : ℝ) := by exact_mod_cast h3
    push_cast at h4
    linarith
  · apply Nat.ceil_le.mpr
    have h1 : u ≤ (⌈u⌉₊ : ℝ) := Nat.le_ceil u
    have h2 : (⌈u⌉₊ : ℝ) / 2 ≤ (⌈(⌈u⌉₊ : ℝ) / 2⌉₊ : ℝ) := Nat.le_ceil _
    linarith

/-! ### Monotonicity Lemma (Lemma `lem:mono`, `main.tex:2493-2615`) -/

/-- Monotonicity of `bracketComplexity` in the copy count `p`. -/
private theorem bracketComplexity_mono_p (M : BoolGame) {p' p : ℕ}
    (hp' : 1 ≤ p') (hpp : p' ≤ p) {x y : ℝ}
    (hx0 : 0 < x) (hx1 : x ≤ 1) (hy0 : 0 < y) (hy1 : y ≤ 1) :
    bracketComplexity M p' x y ≤ bracketComplexity M p x y := by
  classical
  by_cases hn0 : M.cols = 0
  · rw [bracketComplexity_eq_zero_of_cols_zero hn0 hp' hx0 hx1 hy0 hy1]
    exact Nat.zero_le _
  have hn : 0 < M.cols := Nat.pos_of_ne_zero hn0
  have hne := bracketSet_nonempty M p hx0 hx1 hy0 hy1
  refine setCommComplexity_le_of_setSubgame hne ?_
  rintro g ⟨R, C, hR, hC, rfl⟩
  set Q : Finset (Fin p) := Finset.univ.filter fun γ : Fin p ↦ γ.val < p'
  have hQ_card : Q.card = p' := by
    let f : Fin p' → Fin p := fun i ↦ ⟨i.val, lt_of_lt_of_le i.isLt hpp⟩
    have hf_inj : Function.Injective f := fun i j h ↦
      Fin.ext (congrArg (fun x : Fin p ↦ x.val) h)
    have hQ_eq : Q = Finset.univ.image f := by
      ext γ
      simp only [Q, mem_filter, mem_univ, true_and, mem_image]
      exact ⟨fun h ↦ ⟨⟨γ.val, h⟩, Fin.ext rfl⟩, fun ⟨i, hi⟩ ↦ by rw [← hi]; exact i.isLt⟩
    rw [hQ_eq, card_image_of_injective _ hf_inj, card_univ, Fintype.card_fin]
  have hQ_ne : Q.Nonempty := Finset.card_pos.mp (hQ_card ▸ hp')
  set Qc : Finset (Fin p) := Qᶜ
  have hQc_card : Qc.card = p - p' := by
    simp [Qc, Finset.card_compl, hQ_card]
  -- Partition C into fibers by discarded coordinates Qc
  let projOut : Fin (M.cols ^ p) → (↥Qc → Fin M.cols) := fun c γ ↦ baseNEquiv M.cols p c γ.1
  have hC_sum : #C = ∑ t : ↥Qc → Fin M.cols, #(C.filter fun c ↦ projOut c = t) := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext c
      simp
    · intro t₁ _ t₂ _ hne_t
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro c h1 h2
      exact hne_t ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  have hne_out : (Finset.univ : Finset (↥Qc → Fin M.cols)).Nonempty :=
    ⟨fun _ ↦ ⟨0, hn⟩, mem_univ _⟩
  obtain ⟨tStar, -, htStar⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (↥Qc → Fin M.cols))
      (fun t ↦ #(C.filter fun c ↦ projOut c = t)) hne_out
  set Cstar := C.filter fun c ↦ projOut c = tStar
  have hCstar_mul : #C ≤ M.cols ^ (p - p') * #Cstar := by
    calc #C = ∑ t : ↥Qc → Fin M.cols, #(C.filter fun c ↦ projOut c = t) := hC_sum
      _ ≤ ∑ _t : ↥Qc → Fin M.cols, #Cstar := Finset.sum_le_sum fun t _ ↦ htStar t (mem_univ t)
      _ = Fintype.card (↥Qc → Fin M.cols) * #Cstar := by
          rw [Finset.sum_const, card_univ, smul_eq_mul]
      _ = M.cols ^ (p - p') * #Cstar := by simp [hQc_card]
  have hCstar_ge : ⌈((M.cols : ℝ) ^ p') * y⌉₊ ≤ #Cstar := by
    apply Nat.ceil_le.mpr
    have hpow_pos : (0 : ℝ) < (M.cols : ℝ) ^ (p - p') := pow_pos (by exact_mod_cast hn) _
    have hC_ge : (M.cols : ℝ) ^ p * y ≤ (#C : ℝ) := by
      rw [hC]; exact Nat.le_ceil _
    have hCstar_R : (#C : ℝ) ≤ (M.cols : ℝ) ^ (p - p') * (#Cstar : ℝ) := by
      exact_mod_cast hCstar_mul
    have hpow_split : (M.cols : ℝ) ^ p = (M.cols : ℝ) ^ (p - p') * (M.cols : ℝ) ^ p' := by
      rw [← pow_add, Nat.sub_add_cancel hpp]
    rw [hpow_split] at hC_ge
    nlinarith
  obtain ⟨C', hC'_sub, hC'_card⟩ := Finset.exists_subset_card_eq hCstar_ge
  have hC'_sub_C : C' ⊆ C := hC'_sub.trans (filter_subset _ C)
  -- qProjColMap on Q is injective on C' because all elements of C' agree on Qc
  have hinj : Set.InjOn (qProjColMap M.cols p Q) C' := by
    intro c₁ hc₁ c₂ hc₂ hq
    apply (baseNEquiv M.cols p).injective
    funext γ
    by_cases hγ : γ ∈ Q
    · let j := (Q.orderIsoOfFin rfl).symm ⟨γ, hγ⟩
      have hj : Q.orderEmbOfFin rfl j = γ := by
        change ((Q.orderIsoOfFin rfl) j).1 = γ; simp [j]
      have h1 := congrArg (fun u ↦ baseNEquiv M.cols Q.card u j) hq
      rw [baseNEquiv_qProjColMap, baseNEquiv_qProjColMap, hj] at h1
      exact h1
    · have h1 := (mem_filter.mp (hC'_sub hc₁)).2
      have h2 := (mem_filter.mp (hC'_sub hc₂)).2
      exact congrFun (h1.trans h2.symm) ⟨γ, mem_compl.mpr hγ⟩
  set S_Q := qProjRows M.rows p Q R
  set D_Q := qProjCols M.cols p Q C'
  have hD_card : #D_Q = ⌈((M.cols : ℝ) ^ p') * y⌉₊ := by
    rw [show D_Q = C'.image (qProjColMap M.cols p Q) from qProjCols_of_nonempty M.cols p hQ_ne C']
    rw [card_image_of_injOn hinj, hC'_card]
  have hsub := (extract_qProj_subgame M R C' hQ_ne).trans
    (BoolGame.extract_subgame_of_subset _ Subset.rfl hC'_sub_C)
  -- Cast along Q.card = p'
  let eR : Fin (M.rows * Q.card) ≃ Fin (M.rows * p') := finCongr (by rw [hQ_card])
  let eC : Fin (M.cols ^ Q.card) ≃ Fin (M.cols ^ p') := finCongr (by rw [hQ_card])
  refine ⟨(M.interlace p').extract (S_Q.map eR.toEmbedding) (D_Q.map eC.toEmbedding),
    ⟨S_Q.map eR.toEmbedding, D_Q.map eC.toEmbedding, ?_, ?_, rfl⟩, ?_⟩
  · intro γ
    have hEq : (S_Q.map eR.toEmbedding ∩ rowBlock M.rows p' γ).card =
        (S_Q ∩ rowBlock M.rows Q.card (finCongr hQ_card.symm γ)).card := by
      refine Finset.card_bij (fun a _ ↦ eR.symm a) ?_ (fun _ _ _ _ h ↦ eR.symm.injective h) ?_
      · intro a ha
        rcases mem_inter.mp ha with ⟨haS, haB⟩
        rcases mem_map.mp haS with ⟨b, hbS, rfl⟩
        refine mem_inter.mpr ⟨by simpa using hbS, ?_⟩
        simp only [Equiv.toEmbedding_apply, Equiv.symm_apply_apply]
        rw [mem_rowBlock_iff] at haB ⊢
        have h1 := congrArg Fin.val haB
        rw [rowBlockEquiv_apply_fst_val] at h1
        exact Fin.ext (by rw [rowBlockEquiv_apply_fst_val]; simpa [eR] using h1)
      · intro b hb
        rcases mem_inter.mp hb with ⟨hbS, hbB⟩
        refine ⟨eR b, mem_inter.mpr ⟨mem_map.mpr ⟨b, hbS, rfl⟩, ?_⟩, by simp⟩
        rw [mem_rowBlock_iff] at hbB ⊢
        have h1 := congrArg Fin.val hbB
        rw [rowBlockEquiv_apply_fst_val] at h1
        exact Fin.ext (by rw [rowBlockEquiv_apply_fst_val]; simpa [eR] using h1)
    rw [hEq]
    exact hR.qProjRows Q _
  · rw [card_map, hD_card]
  · exact (extract_interlace_congr M hQ_card S_Q D_Q).trans hsub

/-- Monotonicity of `bracketComplexity` in the row density `x`. -/
private theorem bracketComplexity_mono_x (M : BoolGame) (p : ℕ) {x' x y : ℝ}
    (hx'0 : 0 < x') (hxx : x' ≤ x) (hx1 : x ≤ 1) (hy0 : 0 < y) (hy1 : y ≤ 1) :
    bracketComplexity M p x' y ≤ bracketComplexity M p x y := by
  have hne := bracketSet_nonempty M p (lt_of_lt_of_le hx'0 hxx) hx1 hy0 hy1
  refine setCommComplexity_le_of_setSubgame hne ?_
  rintro g ⟨R, C, hR, hC, rfl⟩
  have hT_le : ⌈(M.rows : ℝ) * x'⌉₊ ≤ ⌈(M.rows : ℝ) * x⌉₊ :=
    Nat.ceil_mono (mul_le_mul_of_nonneg_left hxx (Nat.cast_nonneg _))
  obtain ⟨R', hR'_sub, hR'_eq⟩ := exists_subset_isEquipartition (R := R)
    (T := (M.rows : ℝ) * x') fun γ ↦ (hT_le.trans_eq (hR γ).symm)
  exact ⟨(M.interlace p).extract R' C, ⟨R', C, hR'_eq, hC, rfl⟩,
    BoolGame.extract_subgame_of_subset _ hR'_sub Subset.rfl⟩

/-- Monotonicity of `bracketComplexity` in the column density `y`. -/
private theorem bracketComplexity_mono_y (M : BoolGame) (p : ℕ) {x y' y : ℝ}
    (hx0 : 0 < x) (hx1 : x ≤ 1) (hy'0 : 0 < y') (hyy : y' ≤ y) (hy1 : y ≤ 1) :
    bracketComplexity M p x y' ≤ bracketComplexity M p x y := by
  have hne := bracketSet_nonempty M p hx0 hx1 (lt_of_lt_of_le hy'0 hyy) hy1
  refine setCommComplexity_le_of_setSubgame hne ?_
  rintro g ⟨R, C, hR, hC, rfl⟩
  have hC_le : ⌈((M.cols : ℝ) ^ p) * y'⌉₊ ≤ #C := by
    rw [hC]
    exact Nat.ceil_mono (mul_le_mul_of_nonneg_left hyy (by positivity))
  obtain ⟨C', hC'_sub, hC'_card⟩ := Finset.exists_subset_card_eq hC_le
  exact ⟨(M.interlace p).extract R C', ⟨R, C', hR, hC'_card, rfl⟩,
    BoolGame.extract_subgame_of_subset _ Subset.rfl hC'_sub⟩

/-- Monotonicity Lemma (Lemma `lem:mono`, `main.tex:2493-2615`):
`D(M[p', x', y']) ≤ D(M[p, x, y])` whenever `1 ≤ p' ≤ p`, `0 < x' ≤ x ≤ 1`, and `0 < y' ≤ y ≤ 1`. -/
theorem bracketComplexity_mono (M : BoolGame) {p' p : ℕ} {x' x y' y : ℝ}
    (hp' : 1 ≤ p') (hpp : p' ≤ p)
    (hx'0 : 0 < x') (hxx : x' ≤ x) (hx1 : x ≤ 1)
    (hy'0 : 0 < y') (hyy : y' ≤ y) (hy1 : y ≤ 1) :
    bracketComplexity M p' x' y' ≤ bracketComplexity M p x y :=
  (bracketComplexity_mono_p M hp' hpp hx'0 (hxx.trans hx1) hy'0 (hyy.trans hy1)).trans
    ((bracketComplexity_mono_x M p hx'0 hxx hx1 hy'0 (hyy.trans hy1)).trans
      (bracketComplexity_mono_y M p (lt_of_lt_of_le hx'0 hxx) hx1 hy'0 hyy hy1))

/-! ### Extended Projection and Balancing Lemmas (`lem:tuple`, `lem:TupleCorollary`, `lem:swap`) -/

/-- Extended Product of Projection Lemma (Lemma `lem:tuple`, `main.tex:2622-2698`). -/
theorem extended_product_of_projections (M : BoolGame) (hn : 0 < M.cols)
    {p : ℕ} {x y : ℝ} (hy0 : 0 < y)
    {R R₁ R₂ : Finset (Fin (M.rows * p))} {C : Finset (Fin (M.cols ^ p))}
    (hR : IsEquipartition M.rows ((M.rows : ℝ) * x) p R)
    (hC : #C = ⌈((M.cols : ℝ) ^ p) * y⌉₊) (hunion : R = R₁ ∪ R₂) :
    ∃ (l₁ l₂ : ℕ) (y₁ y₂ : ℝ)
      (S₁ : Finset (Fin (M.rows * l₁))) (D₁ : Finset (Fin (M.cols ^ l₁)))
      (S₂ : Finset (Fin (M.rows * l₂))) (D₂ : Finset (Fin (M.cols ^ l₂))),
      l₁ + l₂ = p ∧
      y ≤ y₁ * y₂ ∧
      y₁ = (#D₁ : ℝ) / ((M.cols : ℝ) ^ l₁) ∧
      y₂ = (#D₂ : ℝ) / ((M.cols : ℝ) ^ l₂) ∧
      0 < y₁ ∧ y₁ ≤ 1 ∧ 0 < y₂ ∧ y₂ ≤ 1 ∧
      (l₁ = 0 → y₁ = 1) ∧
      (l₂ = 0 → y₂ = 1) ∧
      (1 ≤ l₁ →
        ((M.interlace l₁).extract S₁ D₁).Subgame ((M.interlace p).extract R₁ C) ∧
        (M.interlace l₁).extract S₁ D₁ ∈ bracketSet M l₁ (x / 2) y₁) ∧
      (1 ≤ l₂ →
        ((M.interlace l₂).extract S₂ D₂).Subgame ((M.interlace p).extract R₂ C) ∧
        (M.interlace l₂).extract S₂ D₂ ∈ bracketSet M l₂ (x / 2) y₂) := by
  obtain ⟨l₁, l₂, S₁, D₁, S₂, D₂, hl_sum, hC_le, h1, h2, h01, h02⟩ :=
    product_of_projections M hR hunion C
  set y₁ : ℝ := (#D₁ : ℝ) / ((M.cols : ℝ) ^ l₁)
  set y₂ : ℝ := (#D₂ : ℝ) / ((M.cols : ℝ) ^ l₂)
  have hnR : (0 : ℝ) < (M.cols : ℝ) := by exact_mod_cast hn
  have hpow1 : (0 : ℝ) < (M.cols : ℝ) ^ l₁ := pow_pos hnR l₁
  have hpow2 : (0 : ℝ) < (M.cols : ℝ) ^ l₂ := pow_pos hnR l₂
  have hpowp : (0 : ℝ) < (M.cols : ℝ) ^ p := pow_pos hnR p
  have hC_ge : (M.cols : ℝ) ^ p * y ≤ (#C : ℝ) := by rw [hC]; exact Nat.le_ceil _
  have hC_pos : 0 < #C := by
    have : (0 : ℝ) < (#C : ℝ) := lt_of_lt_of_le (mul_pos hpowp hy0) hC_ge
    exact_mod_cast this
  have hD1_pos : 0 < #D₁ :=
    Nat.pos_of_ne_zero fun h ↦ by rw [h, zero_mul] at hC_le; omega
  have hD2_pos : 0 < #D₂ :=
    Nat.pos_of_ne_zero fun h ↦ by rw [h, mul_zero] at hC_le; omega
  have hy1_pos : 0 < y₁ := div_pos (by exact_mod_cast hD1_pos) hpow1
  have hy2_pos : 0 < y₂ := div_pos (by exact_mod_cast hD2_pos) hpow2
  have hy1_le : y₁ ≤ 1 := by
    rw [div_le_one hpow1]
    exact_mod_cast (card_le_univ D₁).trans_eq (by simp)
  have hy2_le : y₂ ≤ 1 := by
    rw [div_le_one hpow2]
    exact_mod_cast (card_le_univ D₂).trans_eq (by simp)
  have hy_prod : y ≤ y₁ * y₂ := by
    have hmul : y₁ * y₂ = ((#D₁ : ℝ) * (#D₂ : ℝ)) / ((M.cols : ℝ) ^ p) := by
      dsimp [y₁, y₂]
      rw [div_mul_div_comm, ← pow_add, hl_sum]
    rw [hmul, le_div_iff₀ hpowp]
    have hC_leR : (#C : ℝ) ≤ (#D₁ : ℝ) * (#D₂ : ℝ) := by exact_mod_cast hC_le
    linarith
  have hceil_half : ⌈(⌈(M.rows : ℝ) * x / 2⌉₊ : ℝ)⌉₊ = ⌈(M.rows : ℝ) * (x / 2)⌉₊ := by
    rw [Nat.ceil_natCast, mul_div_assoc]
  refine ⟨l₁, l₂, y₁, y₂, S₁, D₁, S₂, D₂, hl_sum, hy_prod, rfl, rfl,
    hy1_pos, hy1_le, hy2_pos, hy2_le, ?_, ?_, ?_, ?_⟩
  · intro hl0
    dsimp [y₁]
    rw [h01 hl0]
    simp [hl0]
  · intro hl0
    dsimp [y₂]
    rw [h02 hl0]
    simp [hl0]
  · intro hl1
    rcases h1 hl1 with ⟨hS1, hsub1⟩
    refine ⟨hsub1, S₁, D₁, ?_, ?_, rfl⟩
    · intro γ
      rw [hS1 γ, hceil_half]
    · have hval : (M.cols : ℝ) ^ l₁ * y₁ = (#D₁ : ℝ) := by
        dsimp [y₁]; field_simp [hpow1.ne']
      rw [hval, Nat.ceil_natCast]
  · intro hl2
    rcases h2 hl2 with ⟨hS2, hsub2⟩
    refine ⟨hsub2, S₂, D₂, ?_, ?_, rfl⟩
    · intro γ
      rw [hS2 γ, hceil_half]
    · have hval : (M.cols : ℝ) ^ l₂ * y₂ = (#D₂ : ℝ) := by
        dsimp [y₂]; field_simp [hpow2.ne']
      rw [hval, Nat.ceil_natCast]

/-- Extended Maximum Projection Lemma (Lemma `lem:TupleCorollary`, `main.tex:2704-2768`):
for `1 ≤ l ≤ p` and `0 < x, y ≤ 1`, `D(M[l, x, y^{l/p}]) ≤ D(M[p, x, y])`. -/
theorem bracketComplexity_max_projection (M : BoolGame) {l p : ℕ} {x y : ℝ}
    (hl1 : 1 ≤ l) (hlp : l ≤ p) (hx0 : 0 < x) (hx1 : x ≤ 1) (hy0 : 0 < y) (hy1 : y ≤ 1) :
    bracketComplexity M l x (y ^ ((l : ℝ) / (p : ℝ))) ≤ bracketComplexity M p x y := by
  by_cases hn0 : M.cols = 0
  · have hp1 : 1 ≤ p := le_trans hl1 hlp
    have hylp_pos : 0 < y ^ ((l : ℝ) / (p : ℝ)) := Real.rpow_pos_of_pos hy0 _
    have hylp_le : y ^ ((l : ℝ) / (p : ℝ)) ≤ 1 := Real.rpow_le_one hy0.le hy1 (by positivity)
    rw [bracketComplexity_eq_zero_of_cols_zero hn0 hl1 hx0 hx1 hylp_pos hylp_le]
    exact Nat.zero_le _
  have hn : 0 < M.cols := Nat.pos_of_ne_zero hn0
  have hp : 0 < p := lt_of_lt_of_le hl1 hlp
  have hne := bracketSet_nonempty M p hx0 hx1 hy0 hy1
  refine setCommComplexity_le_of_setSubgame hne ?_
  rintro g ⟨R, C, hR, hC, rfl⟩
  obtain ⟨S, D, hS, hD_ge, hsub⟩ := max_projection M hl1 hlp hR C
  have hD_ceil : ⌈((M.cols : ℝ) ^ l) * (y ^ ((l : ℝ) / (p : ℝ)))⌉₊ ≤ #D := by
    apply Nat.ceil_le.mpr
    have hC_ge : ((M.cols : ℝ) ^ p) * y ≤ (#C : ℝ) := by rw [hC]; exact Nat.le_ceil _
    have hnR : (0 : ℝ) < (M.cols : ℝ) := by exact_mod_cast hn
    have hexp : 0 ≤ (l : ℝ) / (p : ℝ) := by positivity
    have hr := Real.rpow_le_rpow (by positivity) hC_ge hexp
    rw [Real.mul_rpow (by positivity) hy0.le, ← Real.rpow_natCast,
      ← Real.rpow_mul hnR.le] at hr
    have hmul : (p : ℝ) * ((l : ℝ) / (p : ℝ)) = (l : ℝ) := by
      have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
      field_simp [hpR]
    rw [hmul, Real.rpow_natCast] at hr
    exact hr.trans hD_ge
  obtain ⟨D', hD'_sub, hD'_card⟩ := Finset.exists_subset_card_eq hD_ceil
  exact ⟨(M.interlace l).extract S D', ⟨S, D', hS, hD'_card, rfl⟩,
    (BoolGame.extract_subgame_of_subset _ Subset.rfl hD'_sub).trans hsub⟩

/-- Extended Balancing Lemma (Lemma `lem:swap`, `main.tex:2774-2881`):
if `pStar = ⌊p (α - 1) x / (1 - x)⌋₊ ≥ 1`, then
`D(M[pStar, x, y]) ≤ D(M⟨p⟩[1, α x, y])`. -/
theorem bracketComplexity_balancing (M : BoolGame) {p : ℕ} {α x y : ℝ}
    (hα : 1 < α) (hx0 : 0 < x) (hx1 : x < 1) (hαx : α * x ≤ 1)
    (hy0 : 0 < y) (hy1 : y ≤ 1)
    (hpStar : 1 ≤ ⌊(p : ℝ) * (α - 1) * x / (1 - x)⌋₊) :
    bracketComplexity M ⌊(p : ℝ) * (α - 1) * x / (1 - x)⌋₊ x y ≤
      bracketComplexity (M.interlace p) 1 (α * x) y := by
  set pStar := ⌊(p : ℝ) * (α - 1) * x / (1 - x)⌋₊
  have hp : 1 ≤ p := by
    by_contra hp0
    have hpz : p = 0 := by omega
    simp [pStar, hpz] at hpStar
  have hαx_pos : 0 < α * x := mul_pos (by linarith) hx0
  by_cases hm0 : M.rows = 0
  · rw [bracketComplexity_eq_zero_of_rows_zero hm0 pStar hx0 hx1.le hy0 hy1]
    exact Nat.zero_le _
  by_cases hn0 : M.cols = 0
  · rw [bracketComplexity_eq_zero_of_cols_zero hn0 hpStar hx0 hx1.le hy0 hy1]
    exact Nat.zero_le _
  have hm : 0 < M.rows := Nat.pos_of_ne_zero hm0
  have hn : 0 < M.cols := Nat.pos_of_ne_zero hn0
  have hmR : (0 : ℝ) < (M.rows : ℝ) := by exact_mod_cast hm
  have hnR : (0 : ℝ) < (M.cols : ℝ) := by exact_mod_cast hn
  set T : ℝ := (M.rows : ℝ) * x
  have hT0 : 0 ≤ T := by positivity
  have hTm : T < (M.rows : ℝ) := by dsimp [T]; nlinarith
  have hne := bracketSet_nonempty (M.interlace p) 1 hαx_pos hαx hy0 hy1
  -- Show every g ∈ M⟨p⟩[1, α x, y] contains a subgame in M[l, x, y] for some l ≥ pStar
  rw [bracketComplexity, bracketComplexity, le_setCommComplexity_iff hne]
  rintro g ⟨R₁, C₁, hR₁, hC₁, rfl⟩
  -- Transport R₁, C₁ from (M.interlace p).interlace 1 to M.interlace p
  have hr1 : (M.interlace p).rows * 1 = M.rows * p := Nat.mul_one _
  have hc1 : (M.interlace p).cols ^ 1 = M.cols ^ p := pow_one _
  let eR : Fin ((M.interlace p).rows * 1) ≃ Fin (M.rows * p) := finCongr hr1
  let eC : Fin ((M.interlace p).cols ^ 1) ≃ Fin (M.cols ^ p) := finCongr hc1
  set R : Finset (Fin (M.rows * p)) := R₁.map eR.toEmbedding
  set C : Finset (Fin (M.cols ^ p)) := C₁.map eC.toEmbedding
  have hR_card : #R = ⌈((M.rows * p : ℕ) : ℝ) * (α * x)⌉₊ := by
    rw [card_map, hR₁.card, one_mul, BoolGame.interlace_rows]
  have hC_card : #C = ⌈((M.cols : ℝ) ^ p) * y⌉₊ := by
    rw [card_map, hC₁]
    simp [BoolGame.interlace_cols]
  set l : ℕ :=
    ⌈(p : ℝ) * (1 - (1 - (#R : ℝ) / ((p : ℝ) * (M.rows : ℝ))) / (1 - T / (M.rows : ℝ)))⌉₊
  obtain ⟨S, D, hS_eq, hD_ge, hsub_bal⟩ := balancing_lemma M hp R C hT0 hTm
  have h1mx : (0 : ℝ) < 1 - x := sub_pos.mpr hx1
  have hl_ge_pStar : pStar ≤ l := by
    have hfrac : (p : ℝ) * (α - 1) * x / (1 - x) ≤
        (p : ℝ) * (1 - (1 - (#R : ℝ) / ((p : ℝ) * (M.rows : ℝ))) / (1 - T / (M.rows : ℝ))) := by
      have hR_dens : α * x ≤ (#R : ℝ) / ((p : ℝ) * (M.rows : ℝ)) := by
        have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
        rw [le_div_iff₀ (mul_pos hpR hmR)]
        have h1 : ((M.rows * p : ℕ) : ℝ) * (α * x) ≤ (#R : ℝ) := by
          rw [hR_card]; exact Nat.le_ceil _
        push_cast at h1
        linarith
      have hT_div : T / (M.rows : ℝ) = x := by dsimp [T]; field_simp [hmR.ne']
      rw [hT_div]
      have hnum : 1 - (#R : ℝ) / ((p : ℝ) * (M.rows : ℝ)) ≤ 1 - α * x := by linarith
      have hdiv : (1 - (#R : ℝ) / ((p : ℝ) * (M.rows : ℝ))) / (1 - x) ≤ (1 - α * x) / (1 - x) :=
        div_le_div_of_nonneg_right hnum h1mx.le
      have halg : (p : ℝ) * (1 - (1 - α * x) / (1 - x)) = (p : ℝ) * (α - 1) * x / (1 - x) := by
        field_simp [h1mx.ne']
        ring
      rw [← halg]
      have hpR : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
      exact mul_le_mul_of_nonneg_left (by linarith) hpR
    exact (Nat.floor_le_ceil _).trans (Nat.ceil_mono hfrac)
  have hl_pos : 1 ≤ l := le_trans hpStar hl_ge_pStar
  have hS_eq' : IsEquipartition M.rows ((M.rows : ℝ) * x) l S := hS_eq hl_pos
  -- Bound |D| ≥ ⌈n^l y⌉
  have hD_ceil : ⌈((M.cols : ℝ) ^ l) * y⌉₊ ≤ #D := by
    apply Nat.ceil_le.mpr
    have hC_ge : (M.cols : ℝ) ^ p * y ≤ (#C : ℝ) := by rw [hC_card]; exact Nat.le_ceil _
    have hl_le_p : l ≤ p := by
      apply Nat.ceil_le.mpr
      have hR_le : (#R : ℝ) ≤ (p : ℝ) * (M.rows : ℝ) := by
        have hRnat : #R ≤ M.rows * p := (card_le_univ R).trans_eq (by simp)
        have hR' : (#R : ℝ) ≤ ((M.rows * p : ℕ) : ℝ) := by exact_mod_cast hRnat
        push_cast at hR'; linarith
      have hT_div : T / (M.rows : ℝ) = x := by dsimp [T]; field_simp [hmR.ne']
      rw [hT_div]
      have h1 : 0 ≤ 1 - (#R : ℝ) / ((p : ℝ) * (M.rows : ℝ)) := by
        have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
        rw [sub_nonneg, div_le_one (mul_pos hpR hmR)]
        exact hR_le
      have h2 : 0 ≤ (1 - (#R : ℝ) / ((p : ℝ) * (M.rows : ℝ))) / (1 - x) :=
        div_nonneg h1 h1mx.le
      nlinarith [Nat.cast_nonneg (α := ℝ) p]
    have hpow_pos : (0 : ℝ) < (M.cols : ℝ) ^ (p - l) := pow_pos hnR _
    have hpow_split : (M.cols : ℝ) ^ p = (M.cols : ℝ) ^ (p - l) * (M.cols : ℝ) ^ l := by
      rw [← pow_add, Nat.sub_add_cancel hl_le_p]
    have hstep : (M.cols : ℝ) ^ l * y ≤ (#C : ℝ) / ((M.cols : ℝ) ^ (p - l)) := by
      rw [le_div_iff₀ hpow_pos]
      rw [hpow_split] at hC_ge
      linarith
    exact hstep.trans hD_ge
  obtain ⟨D', hD'_sub, hD'_card⟩ := Finset.exists_subset_card_eq hD_ceil
  -- Relate extract (M.interlace p) R C to extract ((M.interlace p).interlace 1) R₁ C₁
  have hsub_one : ((M.interlace p).extract R C).Subgame
      (((M.interlace p).interlace 1).extract R₁ C₁) := by
    have hcardR : R.card = R₁.card := card_map _
    have hcardC : C.card = C₁.card := card_map _
    refine ⟨(finCongr hcardR).toEmbedding, (finCongr hcardC).toEmbedding, fun i j ↦ ?_⟩
    change (M.interlace p).val (R.orderEmbOfFin rfl i) (C.orderEmbOfFin rfl j) =
      ((M.interlace p).interlace 1).val (R₁.orderEmbOfFin rfl (finCongr hcardR i))
        (C₁.orderEmbOfFin rfl (finCongr hcardC j))
    have hR_emb : R.orderEmbOfFin rfl i = eR (R₁.orderEmbOfFin rfl (finCongr hcardR i)) :=
      orderEmbOfFin_map_finCongr hr1 R₁ i
    have hC_emb : C.orderEmbOfFin rfl j = eC (C₁.orderEmbOfFin rfl (finCongr hcardC j)) :=
      orderEmbOfFin_map_finCongr hc1 C₁ j
    rw [hR_emb, hC_emb]
    have hm1 : 0 < (M.interlace p).rows := Nat.mul_pos hm (by omega)
    have hn1 : 0 < (M.interlace p).cols := pow_pos hn p
    have hval := BoolGame.interlace_val hm1 hn1 1
      (R₁.orderEmbOfFin rfl (finCongr hcardR i)) (C₁.orderEmbOfFin rfl (finCongr hcardC j))
    rw [hval]
    have hi_lt : (R₁.orderEmbOfFin rfl (finCongr hcardR i)).val < (M.interlace p).rows := by
      have := (R₁.orderEmbOfFin rfl (finCongr hcardR i)).isLt
      simpa [Nat.mul_one] using this
    have hj_lt : (C₁.orderEmbOfFin rfl (finCongr hcardC j)).val < (M.interlace p).cols := by
      have := (C₁.orderEmbOfFin rfl (finCongr hcardC j)).isLt
      simpa [pow_one] using this
    have hdiv : (R₁.orderEmbOfFin rfl (finCongr hcardR i)).val / (M.interlace p).rows = 0 :=
      Nat.div_eq_of_lt hi_lt
    simp only [hdiv, pow_zero, Nat.div_one, Nat.mod_eq_of_lt hi_lt, Nat.mod_eq_of_lt hj_lt]
    rfl
  have hsub_all : ((M.interlace l).extract S D').Subgame
      (((M.interlace p).interlace 1).extract R₁ C₁) :=
    ((BoolGame.extract_subgame_of_subset _ Subset.rfl hD'_sub).trans hsub_bal).trans hsub_one
  have hmem : (M.interlace l).extract S D' ∈ bracketSet M l x y :=
    ⟨S, D', hS_eq', hD'_card, rfl⟩
  calc bracketComplexity M pStar x y
      ≤ bracketComplexity M l x y :=
        bracketComplexity_mono M hpStar hl_ge_pStar hx0 le_rfl hx1.le hy0 le_rfl hy1
    _ ≤ ((M.interlace l).extract S D').commComplexity := setCommComplexity_le hmem
    _ ≤ (((M.interlace p).interlace 1).extract R₁ C₁).commComplexity := hsub_all.commComplexity_le

/-! ### Transposition Invariance of `M[1, x, y]` (Lemma `lem:transposeComp`) -/

/-- One-sided helper for transposition of `M[1, x, y]`. -/
private theorem bracketComplexity_transpose_le (M : BoolGame) {x y : ℝ}
    (hx0 : 0 < x) (hx1 : x ≤ 1) (hy0 : 0 < y) (hy1 : y ≤ 1) :
    bracketComplexity M.transpose 1 y x ≤ bracketComplexity M 1 x y := by
  have hne := bracketSet_nonempty M 1 hx0 hx1 hy0 hy1
  rw [bracketComplexity, bracketComplexity, le_setCommComplexity_iff hne]
  rintro g ⟨R, C, hR, hC, rfl⟩
  have hr1 : M.rows * 1 = M.rows := Nat.mul_one _
  have hc1 : M.cols ^ 1 = M.cols := pow_one _
  have htr1 : M.transpose.rows * 1 = M.cols := Nat.mul_one _
  have htc1 : M.transpose.cols ^ 1 = M.rows := pow_one _
  let eR : Fin (M.rows * 1) ≃ Fin (M.transpose.cols ^ 1) := finCongr (hr1.trans htc1.symm)
  let eC : Fin (M.cols ^ 1) ≃ Fin (M.transpose.rows * 1) := finCongr (hc1.trans htr1.symm)
  set R' : Finset (Fin (M.transpose.rows * 1)) := C.map eC.toEmbedding
  set C' : Finset (Fin (M.transpose.cols ^ 1)) := R.map eR.toEmbedding
  have hR'_eq : IsEquipartition M.transpose.rows ((M.transpose.rows : ℝ) * y) 1 R' := by
    intro γ
    have hγ : γ = 0 := Subsingleton.elim γ 0
    subst hγ
    have hblk : rowBlock M.transpose.rows 1 0 = Finset.univ := by
      ext i
      simp only [mem_rowBlock_iff, mem_univ, iff_true]
      exact Subsingleton.elim _ _
    rw [hblk, inter_univ, card_map, hC]
    simp
  have hC'_card : #C' = ⌈((M.transpose.cols : ℝ) ^ 1) * x⌉₊ := by
    rw [card_map]
    have hcard := hR.card
    simpa [one_mul, pow_one] using hcard
  have hsub : ((M.transpose.interlace 1).extract R' C').Subgame
      (((M.interlace 1).extract R C).transpose) := by
    have hcardR : R'.card = C.card := card_map _
    have hcardC : C'.card = R.card := card_map _
    refine ⟨(finCongr hcardR).toEmbedding, (finCongr hcardC).toEmbedding, fun i j ↦ ?_⟩
    change (M.transpose.interlace 1).val (R'.orderEmbOfFin rfl i) (C'.orderEmbOfFin rfl j) =
      (M.interlace 1).val (R.orderEmbOfFin rfl (finCongr hcardC j))
        (C.orderEmbOfFin rfl (finCongr hcardR i))
    have hR'_emb : R'.orderEmbOfFin rfl i = eC (C.orderEmbOfFin rfl (finCongr hcardR i)) :=
      orderEmbOfFin_map_finCongr (hc1.trans htr1.symm) C i
    have hC'_emb : C'.orderEmbOfFin rfl j = eR (R.orderEmbOfFin rfl (finCongr hcardC j)) :=
      orderEmbOfFin_map_finCongr (hr1.trans htc1.symm) R j
    rw [hR'_emb, hC'_emb]
    have hm : 0 < M.rows := Nat.pos_of_ne_zero fun h ↦ by
      have := (R.orderEmbOfFin rfl (finCongr hcardC j)).isLt
      simp [h] at this
    have hn : 0 < M.cols := Nat.pos_of_ne_zero fun h ↦ by
      have := (C.orderEmbOfFin rfl (finCongr hcardR i)).isLt
      simp [h] at this
    rw [BoolGame.interlace_val hn hm, BoolGame.interlace_val hm hn]
    have hi_lt : (C.orderEmbOfFin rfl (finCongr hcardR i)).val < M.cols := by
      simpa [pow_one] using (C.orderEmbOfFin rfl (finCongr hcardR i)).isLt
    have hj_lt : (R.orderEmbOfFin rfl (finCongr hcardC j)).val < M.rows := by
      simpa [Nat.mul_one] using (R.orderEmbOfFin rfl (finCongr hcardC j)).isLt
    have hdiv1 : (C.orderEmbOfFin rfl (finCongr hcardR i)).val / M.cols = 0 :=
      Nat.div_eq_of_lt hi_lt
    have hdiv2 : (R.orderEmbOfFin rfl (finCongr hcardC j)).val / M.rows = 0 :=
      Nat.div_eq_of_lt hj_lt
    simp only [BoolGame.transpose_val, BoolGame.transpose_rows, BoolGame.transpose_cols]
    congr 1
    · ext
      change (R.orderEmbOfFin rfl (finCongr hcardC j)).val /
          M.rows ^ ((C.orderEmbOfFin rfl (finCongr hcardR i)).val / M.cols) % M.rows =
        (R.orderEmbOfFin rfl (finCongr hcardC j)).val % M.rows
      rw [hdiv1, pow_zero, Nat.div_one]
    · ext
      change (C.orderEmbOfFin rfl (finCongr hcardR i)).val % M.cols =
        (C.orderEmbOfFin rfl (finCongr hcardR i)).val /
          M.cols ^ ((R.orderEmbOfFin rfl (finCongr hcardC j)).val / M.rows) % M.cols
      rw [hdiv2, pow_zero, Nat.div_one]
  have hmem : (M.transpose.interlace 1).extract R' C' ∈ bracketSet M.transpose 1 y x :=
    ⟨R', C', hR'_eq, hC'_card, rfl⟩
  calc bracketComplexity M.transpose 1 y x
      ≤ ((M.transpose.interlace 1).extract R' C').commComplexity := setCommComplexity_le hmem
    _ ≤ (((M.interlace 1).extract R C).transpose).commComplexity := hsub.commComplexity_le
    _ = ((M.interlace 1).extract R C).commComplexity := BoolGame.commComplexity_transpose _

/-- Lemma `lem:transposeComp` (`main.tex:2888-2924`):
`D(M[1, x, y]) = D(Mᵀ[1, y, x])`. -/
theorem bracketComplexity_transpose (M : BoolGame) {x y : ℝ}
    (hx0 : 0 < x) (hx1 : x ≤ 1) (hy0 : 0 < y) (hy1 : y ≤ 1) :
    bracketComplexity M 1 x y = bracketComplexity M.transpose 1 y x :=
  le_antisymm
    (by simpa [BoolGame.transpose_transpose] using
      bracketComplexity_transpose_le M.transpose hy0 hy1 hx0 hx1)
    (bracketComplexity_transpose_le M hx0 hx1 hy0 hy1)

/-! ### One-Step Partition Lemma (Lemma `lem:old-partition`, `main.tex:2933-3073`) -/

/-- Helper: splitting Alice's first message on an extracted game `A.extract R C` partitions
`R = R₁ ∪ R₂` with child complexities bounded by `p₀.depth` and `p₁.depth`. -/
private theorem alice_split_complexity {A : BoolGame}
    {R : Finset (Fin A.rows)} {C : Finset (Fin A.cols)}
    {send : Fin (A.extract R C).rows → Bool}
    {p₀ p₁ : Protocol (Fin (A.extract R C).rows) (Fin (A.extract R C).cols) Bool}
    (hproto_run : (Protocol.alice send p₀ p₁).run = (A.extract R C).val) :
    ∃ R₁ R₂ : Finset (Fin A.rows),
      R = R₁ ∪ R₂ ∧
      (A.extract R₁ C).commComplexity ≤ p₀.depth ∧
      (A.extract R₂ C).commComplexity ≤ p₁.depth := by
  classical
  let R₁ : Finset (Fin A.rows) :=
    (Finset.univ.filter fun i : Fin R.card ↦ send i = false).image (R.orderEmbOfFin rfl)
  let R₂ : Finset (Fin A.rows) :=
    (Finset.univ.filter fun i : Fin R.card ↦ send i = true).image (R.orderEmbOfFin rfl)
  have hR₁_sub : R₁ ⊆ R := fun r hr ↦ by
    rcases mem_image.mp hr with ⟨i, -, rfl⟩; exact Finset.orderEmbOfFin_mem R rfl i
  have hR₂_sub : R₂ ⊆ R := fun r hr ↦ by
    rcases mem_image.mp hr with ⟨i, -, rfl⟩; exact Finset.orderEmbOfFin_mem R rfl i
  have hunion : R = R₁ ∪ R₂ := by
    ext r
    constructor
    · intro hr
      let i := (R.orderIsoOfFin rfl).symm ⟨r, hr⟩
      have hi : R.orderEmbOfFin rfl i = r := by
        change ((R.orderIsoOfFin rfl) i).1 = r; simp [i]
      cases hs : send i
      · exact mem_union_left _ (mem_image.mpr ⟨i, by simp [hs], hi⟩)
      · exact mem_union_right _ (mem_image.mpr ⟨i, by simp [hs], hi⟩)
    · intro hr
      rcases mem_union.mp hr with h1 | h2
      · exact hR₁_sub h1
      · exact hR₂_sub h2
  refine ⟨R₁, R₂, hunion, ?_, ?_⟩
  · rw [BoolGame.commComplexity_le_iff]
    let emb : Fin (A.extract R₁ C).rows → Fin (A.extract R C).rows := fun i ↦
      (R.orderIsoOfFin rfl).symm
        ⟨R₁.orderEmbOfFin rfl i, hR₁_sub (Finset.orderEmbOfFin_mem R₁ rfl i)⟩
    let idC : Fin (A.extract R₁ C).cols → Fin (A.extract R C).cols := fun j ↦ j
    refine ⟨p₀.comap emb idC, funext fun i ↦ funext fun j ↦ ?_, by rw [Protocol.depth_comap]⟩
    have hmem : R₁.orderEmbOfFin rfl i ∈ R₁ := Finset.orderEmbOfFin_mem R₁ rfl i
    rcases mem_image.mp hmem with ⟨k, hk, hkeq⟩
    have hemb_eq : emb i = k := by
      apply (R.orderEmbOfFin rfl).injective
      change ((R.orderIsoOfFin rfl) (emb i)).1 = R.orderEmbOfFin rfl k
      simp only [emb, OrderIso.apply_symm_apply]
      exact hkeq.symm
    have hsend : send (emb i) = false := by rw [hemb_eq]; exact (mem_filter.mp hk).2
    have hrun := congrFun (congrFun hproto_run (emb i)) (idC j)
    simp only [Protocol.run_alice, hsend, Bool.cond_false] at hrun
    rw [Protocol.run_comap, hrun]
    change A.val (R.orderEmbOfFin rfl (emb i)) (C.orderEmbOfFin rfl j) =
      A.val (R₁.orderEmbOfFin rfl i) (C.orderEmbOfFin rfl j)
    congr 1
    rw [hemb_eq, hkeq]
  · rw [BoolGame.commComplexity_le_iff]
    let emb : Fin (A.extract R₂ C).rows → Fin (A.extract R C).rows := fun i ↦
      (R.orderIsoOfFin rfl).symm
        ⟨R₂.orderEmbOfFin rfl i, hR₂_sub (Finset.orderEmbOfFin_mem R₂ rfl i)⟩
    let idC : Fin (A.extract R₂ C).cols → Fin (A.extract R C).cols := fun j ↦ j
    refine ⟨p₁.comap emb idC, funext fun i ↦ funext fun j ↦ ?_, by rw [Protocol.depth_comap]⟩
    have hmem : R₂.orderEmbOfFin rfl i ∈ R₂ := Finset.orderEmbOfFin_mem R₂ rfl i
    rcases mem_image.mp hmem with ⟨k, hk, hkeq⟩
    have hemb_eq : emb i = k := by
      apply (R.orderEmbOfFin rfl).injective
      change ((R.orderIsoOfFin rfl) (emb i)).1 = R.orderEmbOfFin rfl k
      simp only [emb, OrderIso.apply_symm_apply]
      exact hkeq.symm
    have hsend : send (emb i) = true := by rw [hemb_eq]; exact (mem_filter.mp hk).2
    have hrun := congrFun (congrFun hproto_run (emb i)) (idC j)
    simp only [Protocol.run_alice, hsend, Bool.cond_true] at hrun
    rw [Protocol.run_comap, hrun]
    change A.val (R.orderEmbOfFin rfl (emb i)) (C.orderEmbOfFin rfl j) =
      A.val (R₂.orderEmbOfFin rfl i) (C.orderEmbOfFin rfl j)
    congr 1
    rw [hemb_eq, hkeq]

/-- Helper: splitting Bob's first message on an extracted game `A.extract R C` partitions
`C = C₁ ∪ C₂` with child complexities bounded by `p₀.depth` and `p₁.depth`. -/
private theorem bob_split_complexity {A : BoolGame}
    {R : Finset (Fin A.rows)} {C : Finset (Fin A.cols)}
    {send : Fin (A.extract R C).cols → Bool}
    {p₀ p₁ : Protocol (Fin (A.extract R C).rows) (Fin (A.extract R C).cols) Bool}
    (hproto_run : (Protocol.bob send p₀ p₁).run = (A.extract R C).val) :
    ∃ C₁ C₂ : Finset (Fin A.cols),
      C = C₁ ∪ C₂ ∧
      (A.extract R C₁).commComplexity ≤ p₀.depth ∧
      (A.extract R C₂).commComplexity ≤ p₁.depth := by
  classical
  let C₁ : Finset (Fin A.cols) :=
    (Finset.univ.filter fun j : Fin C.card ↦ send j = false).image (C.orderEmbOfFin rfl)
  let C₂ : Finset (Fin A.cols) :=
    (Finset.univ.filter fun j : Fin C.card ↦ send j = true).image (C.orderEmbOfFin rfl)
  have hC₁_sub : C₁ ⊆ C := fun c hc ↦ by
    rcases mem_image.mp hc with ⟨j, -, rfl⟩; exact Finset.orderEmbOfFin_mem C rfl j
  have hC₂_sub : C₂ ⊆ C := fun c hc ↦ by
    rcases mem_image.mp hc with ⟨j, -, rfl⟩; exact Finset.orderEmbOfFin_mem C rfl j
  have hunion : C = C₁ ∪ C₂ := by
    ext c
    constructor
    · intro hc
      let j := (C.orderIsoOfFin rfl).symm ⟨c, hc⟩
      have hj : C.orderEmbOfFin rfl j = c := by
        change ((C.orderIsoOfFin rfl) j).1 = c; simp [j]
      cases hs : send j
      · exact mem_union_left _ (mem_image.mpr ⟨j, by simp [hs], hj⟩)
      · exact mem_union_right _ (mem_image.mpr ⟨j, by simp [hs], hj⟩)
    · intro hc
      rcases mem_union.mp hc with h1 | h2
      · exact hC₁_sub h1
      · exact hC₂_sub h2
  refine ⟨C₁, C₂, hunion, ?_, ?_⟩
  · rw [BoolGame.commComplexity_le_iff]
    let emb : Fin (A.extract R C₁).cols → Fin (A.extract R C).cols := fun j ↦
      (C.orderIsoOfFin rfl).symm
        ⟨C₁.orderEmbOfFin rfl j, hC₁_sub (Finset.orderEmbOfFin_mem C₁ rfl j)⟩
    let idR : Fin (A.extract R C₁).rows → Fin (A.extract R C).rows := fun i ↦ i
    refine ⟨p₀.comap idR emb, funext fun i ↦ funext fun j ↦ ?_, by rw [Protocol.depth_comap]⟩
    have hmem : C₁.orderEmbOfFin rfl j ∈ C₁ := Finset.orderEmbOfFin_mem C₁ rfl j
    rcases mem_image.mp hmem with ⟨k, hk, hkeq⟩
    have hemb_eq : emb j = k := by
      apply (C.orderEmbOfFin rfl).injective
      change ((C.orderIsoOfFin rfl) (emb j)).1 = C.orderEmbOfFin rfl k
      simp only [emb, OrderIso.apply_symm_apply]
      exact hkeq.symm
    have hsend : send (emb j) = false := by rw [hemb_eq]; exact (mem_filter.mp hk).2
    have hrun := congrFun (congrFun hproto_run (idR i)) (emb j)
    simp only [Protocol.run_bob, hsend, Bool.cond_false] at hrun
    rw [Protocol.run_comap, hrun]
    change A.val (R.orderEmbOfFin rfl i) (C.orderEmbOfFin rfl (emb j)) =
      A.val (R.orderEmbOfFin rfl i) (C₁.orderEmbOfFin rfl j)
    congr 1
    rw [hemb_eq, hkeq]
  · rw [BoolGame.commComplexity_le_iff]
    let emb : Fin (A.extract R C₂).cols → Fin (A.extract R C).cols := fun j ↦
      (C.orderIsoOfFin rfl).symm
        ⟨C₂.orderEmbOfFin rfl j, hC₂_sub (Finset.orderEmbOfFin_mem C₂ rfl j)⟩
    let idR : Fin (A.extract R C₂).rows → Fin (A.extract R C).rows := fun i ↦ i
    refine ⟨p₁.comap idR emb, funext fun i ↦ funext fun j ↦ ?_, by rw [Protocol.depth_comap]⟩
    have hmem : C₂.orderEmbOfFin rfl j ∈ C₂ := Finset.orderEmbOfFin_mem C₂ rfl j
    rcases mem_image.mp hmem with ⟨k, hk, hkeq⟩
    have hemb_eq : emb j = k := by
      apply (C.orderEmbOfFin rfl).injective
      change ((C.orderIsoOfFin rfl) (emb j)).1 = C.orderEmbOfFin rfl k
      simp only [emb, OrderIso.apply_symm_apply]
      exact hkeq.symm
    have hsend : send (emb j) = true := by rw [hemb_eq]; exact (mem_filter.mp hk).2
    have hrun := congrFun (congrFun hproto_run (idR i)) (emb j)
    simp only [Protocol.run_bob, hsend, Bool.cond_true] at hrun
    rw [Protocol.run_comap, hrun]
    change A.val (R.orderEmbOfFin rfl i) (C.orderEmbOfFin rfl (emb j)) =
      A.val (R.orderEmbOfFin rfl i) (C₂.orderEmbOfFin rfl j)
    congr 1
    rw [hemb_eq, hkeq]

/-- One-step partition lemma in case-split form (Lemma `lem:old-partition`, `main.tex:2933-3073`).
For any matrix `M`, `p ≥ 1`, `δ ∈ {0, 1}`, `0 < x ≤ 1/2`, `0 < y ≤ 1`, if
`D(M[2p + δ, 2x, y]) ≥ 1`, then `D(M[2p + δ, 2x, y])` is at least `1` plus one of:
1. `D(M[2p + δ, x, y])`,
2. `max(D(M[p + δ + l, x, y^a]), D(M[p - l, x, y^{1-a}]))` for some `l < p` and `a ∈ [0, 1]`, or
3. `D(M[2p + δ, 2x, y/2])`. -/
theorem bracketComplexity_one_step_cases (M : BoolGame) {p δ : ℕ} {x y : ℝ}
    (hp : 1 ≤ p) (hδ : δ = 0 ∨ δ = 1)
    (hx0 : 0 < x) (hx1 : x ≤ 1 / 2) (hy0 : 0 < y) (hy1 : y ≤ 1)
    (hpos : 1 ≤ bracketComplexity M (2 * p + δ) (2 * x) y) :
    1 + bracketComplexity M (2 * p + δ) x y ≤
      bracketComplexity M (2 * p + δ) (2 * x) y ∨
    (∃ (l : ℕ) (a : ℝ), l < p ∧ 0 ≤ a ∧ a ≤ 1 ∧
      1 + max (bracketComplexity M (p + δ + l) x (y ^ a))
              (bracketComplexity M (p - l) x (y ^ (1 - a))) ≤
        bracketComplexity M (2 * p + δ) (2 * x) y) ∨
    1 + bracketComplexity M (2 * p + δ) (2 * x) (y / 2) ≤
      bracketComplexity M (2 * p + δ) (2 * x) y := by
  classical
  have h2x0 : 0 < 2 * x := by linarith
  have h2x1 : 2 * x ≤ 1 := by linarith
  have hx1' : x ≤ 1 := by linarith
  have hne := bracketSet_nonempty M (2 * p + δ) h2x0 h2x1 hy0 hy1
  have hn : 0 < M.cols := by
    by_contra hc
    have hc0 : M.cols = 0 := by omega
    have h0 := bracketComplexity_eq_zero_of_cols_zero hc0
      (by omega : 1 ≤ 2 * p + δ) h2x0 h2x1 hy0 hy1
    omega
  obtain ⟨g, hg, hmin⟩ := exists_mem_commComplexity_eq hne
  change g.commComplexity = bracketComplexity M (2 * p + δ) (2 * x) y at hmin
  obtain ⟨proto, hproto_run, hproto_depth⟩ := g.exists_optimal_protocol
  have hd_pos : 1 ≤ proto.depth := by omega
  rcases hg with ⟨R, C, hR, hC, rfl⟩
  cases proto with
  | output z =>
    simp [Protocol.depth] at hd_pos
  | alice send p₀ p₁ =>
    obtain ⟨R₁, R₂, hunion, hchild1, hchild2⟩ :=
      alice_split_complexity (A := M.interlace (2 * p + δ)) hproto_run
    have hdepth_eq : max p₀.depth p₁.depth + 1 = bracketComplexity M (2 * p + δ) (2 * x) y := by
      simpa [Protocol.depth] using hproto_depth.trans hmin
    have hchild_max : 1 + max ((M.interlace (2 * p + δ)).extract R₁ C).commComplexity
        ((M.interlace (2 * p + δ)).extract R₂ C).commComplexity ≤
        bracketComplexity M (2 * p + δ) (2 * x) y := by omega
    obtain ⟨l₁, l₂, y₁, y₂, S₁, D₁, S₂, D₂, hl_sum, hy_prod, _, _,
      hy1_pos, hy1_le, hy2_pos, hy2_le, h01, h02, hpos1, hpos2⟩ :=
      extended_product_of_projections M hn hy0 hR hC hunion
    have hx_half : (2 * x) / 2 = x := by ring
    -- Handle both orientations l₁ ≥ l₂ and l₂ > l₁ symmetrically via helper
    have hsym : ∀ (q₁ q₂ : ℕ) (z₁ z₂ : ℝ)
        (U₁ : Finset (Fin (M.rows * q₁))) (V₁ : Finset (Fin (M.cols ^ q₁)))
        (U₂ : Finset (Fin (M.rows * q₂))) (V₂ : Finset (Fin (M.cols ^ q₂))),
        q₁ + q₂ = 2 * p + δ → q₂ ≤ q₁ → y ≤ z₁ * z₂ →
        0 < z₁ → z₁ ≤ 1 → 0 < z₂ → z₂ ≤ 1 →
        (q₂ = 0 → z₂ = 1) →
        (1 ≤ q₁ → (M.interlace q₁).extract U₁ V₁ ∈ bracketSet M q₁ x z₁ ∧
          1 + ((M.interlace q₁).extract U₁ V₁).commComplexity ≤
            bracketComplexity M (2 * p + δ) (2 * x) y) →
        (1 ≤ q₂ → (M.interlace q₂).extract U₂ V₂ ∈ bracketSet M q₂ x z₂ ∧
          1 + ((M.interlace q₂).extract U₂ V₂).commComplexity ≤
            bracketComplexity M (2 * p + δ) (2 * x) y) →
        1 + bracketComplexity M (2 * p + δ) x y ≤
          bracketComplexity M (2 * p + δ) (2 * x) y ∨
        (∃ (l : ℕ) (a : ℝ), l < p ∧ 0 ≤ a ∧ a ≤ 1 ∧
          1 + max (bracketComplexity M (p + δ + l) x (y ^ a))
                  (bracketComplexity M (p - l) x (y ^ (1 - a))) ≤
            bracketComplexity M (2 * p + δ) (2 * x) y) := by
      intro q₁ q₂ z₁ z₂ U₁ V₁ U₂ V₂ hq_sum hq_ge hz_prod hz1_pos hz1_le hz2_pos hz2_le hz2_zero
        hq1_info hq2_info
      rcases Nat.eq_zero_or_pos q₂ with rfl | hq2_pos
      · left
        have hq1_eq : q₁ = 2 * p + δ := by omega
        subst hq1_eq
        have hz2_one : z₂ = 1 := hz2_zero rfl
        have hz1_ge : y ≤ z₁ := by rw [hz2_one, mul_one] at hz_prod; exact hz_prod
        obtain ⟨hmem1, hbd1⟩ := hq1_info (by omega)
        have hmono : bracketComplexity M (2 * p + δ) x y ≤
            bracketComplexity M (2 * p + δ) x z₁ :=
          bracketComplexity_mono M (by omega) le_rfl hx0 le_rfl hx1' hy0 hz1_ge hz1_le
        have hle1 : bracketComplexity M (2 * p + δ) x z₁ ≤
            ((M.interlace (2 * p + δ)).extract U₁ V₁).commComplexity :=
          setCommComplexity_le hmem1
        omega
      · right
        have hq1_pos : 1 ≤ q₁ := le_trans hq2_pos hq_ge
        obtain ⟨hmem1, hbd1⟩ := hq1_info hq1_pos
        obtain ⟨hmem2, hbd2⟩ := hq2_info hq2_pos
        have hq2_le_p : q₂ ≤ p := by omega
        set l : ℕ := p - q₂
        have hl_lt : l < p := by omega
        have hq1_eq : q₁ = p + δ + l := by omega
        have hq2_eq : q₂ = p - l := by omega
        -- Choose a ∈ [0, 1] with y^a ≤ z₁ and y^(1-a) ≤ z₂
        have hex_a : ∃ a : ℝ, 0 ≤ a ∧ a ≤ 1 ∧ y ^ a ≤ z₁ ∧ y ^ (1 - a) ≤ z₂ := by
          by_cases hy_eq : y = 1
          · refine ⟨0, le_rfl, zero_le_one, ?_, ?_⟩
            · rw [hy_eq, Real.one_rpow]; nlinarith
            · rw [hy_eq, Real.one_rpow]; nlinarith
          · have hy_lt : y < 1 := lt_of_le_of_ne hy1 hy_eq
            have hlog_neg : Real.log y < 0 := Real.log_neg hy0 hy_lt
            have hz1_ge_y : y ≤ z₁ := by nlinarith
            have hlog_z1_le : Real.log z₁ ≤ 0 := Real.log_nonpos hz1_pos.le hz1_le
            have hlog_y_le : Real.log y ≤ Real.log z₁ := Real.log_le_log hy0 hz1_ge_y
            set a : ℝ := Real.log z₁ / Real.log y
            have ha0 : 0 ≤ a := div_nonneg_of_nonpos hlog_z1_le hlog_neg.le
            have ha1 : a ≤ 1 := by
              rw [div_le_one_of_neg hlog_neg]
              exact hlog_y_le
            have hya : y ^ a = z₁ := by
              rw [Real.rpow_def_of_pos hy0]
              have : Real.log y * a = Real.log z₁ := by dsimp [a]; field_simp [hlog_neg.ne]
              rw [this, Real.exp_log hz1_pos]
            have hy1a : y ^ (1 - a) ≤ z₂ := by
              have hprod_eq : y ^ a * y ^ (1 - a) = y := by
                rw [← Real.rpow_add hy0, add_sub_cancel, Real.rpow_one]
              rw [hya] at hprod_eq
              nlinarith
            exact ⟨a, ha0, ha1, hya.le, hy1a⟩
        obtain ⟨a, ha0, ha1, hya, hy1a⟩ := hex_a
        refine ⟨l, a, hl_lt, ha0, ha1, ?_⟩
        have hya_pos : 0 < y ^ a := Real.rpow_pos_of_pos hy0 a
        have hy1a_pos : 0 < y ^ (1 - a) := Real.rpow_pos_of_pos hy0 (1 - a)
        have hm1 : bracketComplexity M (p + δ + l) x (y ^ a) ≤
            bracketComplexity M q₁ x z₁ := by
          rw [← hq1_eq]
          exact bracketComplexity_mono M hq1_pos le_rfl hx0 le_rfl hx1' hya_pos hya hz1_le
        have hm2 : bracketComplexity M (p - l) x (y ^ (1 - a)) ≤
            bracketComplexity M q₂ x z₂ := by
          rw [← hq2_eq]
          exact bracketComplexity_mono M hq2_pos le_rfl hx0 le_rfl hx1' hy1a_pos hy1a hz2_le
        have hle1 : bracketComplexity M q₁ x z₁ ≤ ((M.interlace q₁).extract U₁ V₁).commComplexity :=
          setCommComplexity_le hmem1
        have hle2 : bracketComplexity M q₂ x z₂ ≤ ((M.interlace q₂).extract U₂ V₂).commComplexity :=
          setCommComplexity_le hmem2
        omega
    rcases le_total l₂ l₁ with hle | hle
    · rcases hsym l₁ l₂ y₁ y₂ S₁ D₁ S₂ D₂ hl_sum hle hy_prod
          hy1_pos hy1_le hy2_pos hy2_le h02
          (fun h ↦ let ⟨hsub, hmem⟩ := hpos1 h; ⟨hx_half ▸ hmem, by
            have := hsub.commComplexity_le; omega⟩)
          (fun h ↦ let ⟨hsub, hmem⟩ := hpos2 h; ⟨hx_half ▸ hmem, by
            have := hsub.commComplexity_le; omega⟩) with hL | hR'
      · exact Or.inl hL
      · exact Or.inr (Or.inl hR')
    · rcases hsym l₂ l₁ y₂ y₁ S₂ D₂ S₁ D₁ (by omega) hle (by linarith)
          hy2_pos hy2_le hy1_pos hy1_le h01
          (fun h ↦ let ⟨hsub, hmem⟩ := hpos2 h; ⟨hx_half ▸ hmem, by
            have := hsub.commComplexity_le; omega⟩)
          (fun h ↦ let ⟨hsub, hmem⟩ := hpos1 h; ⟨hx_half ▸ hmem, by
            have := hsub.commComplexity_le; omega⟩) with hL | hR'
      · exact Or.inl hL
      · exact Or.inr (Or.inl hR')
  | bob send p₀ p₁ =>
    right; right
    obtain ⟨C₁, C₂, hunion, hchild1, hchild2⟩ :=
      bob_split_complexity (A := M.interlace (2 * p + δ)) hproto_run
    have hsum : #C ≤ #C₁ + #C₂ := by rw [hunion]; exact card_union_le _ _
    have hceil_half : ⌈((M.cols : ℝ) ^ (2 * p + δ)) * (y / 2)⌉₊ ≤ #C₁ ∨
        ⌈((M.cols : ℝ) ^ (2 * p + δ)) * (y / 2)⌉₊ ≤ #C₂ := by
      have hceil_eq : ⌈((M.cols : ℝ) ^ (2 * p + δ)) * (y / 2)⌉₊ = ⌈(#C : ℝ) / 2⌉₊ := by
        rw [hC, ceil_natCast_ceil_div_two, mul_div_assoc]
      rw [hceil_eq]
      rcases le_total #C₁ #C₂ with hle | hle
      · right; apply Nat.ceil_le.mpr
        have : (#C : ℝ) ≤ (#C₁ : ℝ) + (#C₂ : ℝ) := by exact_mod_cast hsum
        have : (#C₁ : ℝ) ≤ (#C₂ : ℝ) := by exact_mod_cast hle
        linarith
      · left; apply Nat.ceil_le.mpr
        have : (#C : ℝ) ≤ (#C₁ : ℝ) + (#C₂ : ℝ) := by exact_mod_cast hsum
        have : (#C₂ : ℝ) ≤ (#C₁ : ℝ) := by exact_mod_cast hle
        linarith
    have hdepth_eq : max p₀.depth p₁.depth + 1 = bracketComplexity M (2 * p + δ) (2 * x) y := by
      simpa [Protocol.depth] using hproto_depth.trans hmin
    rcases hceil_half with hge1 | hge2
    · obtain ⟨C', hC'_sub, hC'_card⟩ := Finset.exists_subset_card_eq hge1
      have hsub := (BoolGame.extract_subgame_of_subset (M.interlace (2 * p + δ))
        (R' := R) (R := R) (C' := C') (C := C₁) Subset.rfl hC'_sub).commComplexity_le
      have hmem : (M.interlace (2 * p + δ)).extract R C' ∈
          bracketSet M (2 * p + δ) (2 * x) (y / 2) := ⟨R, C', hR, hC'_card, rfl⟩
      have hle : bracketComplexity M (2 * p + δ) (2 * x) (y / 2) ≤
          ((M.interlace (2 * p + δ)).extract R C').commComplexity := setCommComplexity_le hmem
      omega
    · obtain ⟨C', hC'_sub, hC'_card⟩ := Finset.exists_subset_card_eq hge2
      have hsub := (BoolGame.extract_subgame_of_subset (M.interlace (2 * p + δ))
        (R' := R) (R := R) (C' := C') (C := C₂) Subset.rfl hC'_sub).commComplexity_le
      have hmem : (M.interlace (2 * p + δ)).extract R C' ∈
          bracketSet M (2 * p + δ) (2 * x) (y / 2) := ⟨R, C', hR, hC'_card, rfl⟩
      have hle : bracketComplexity M (2 * p + δ) (2 * x) (y / 2) ≤
          ((M.interlace (2 * p + δ)).extract R C').commComplexity := setCommComplexity_le hmem
      omega

/-- One-step partition lemma in the infimum form of Equation `eq:old-partition`
(Lemma `lem:old-partition`, `main.tex:2933-2956`). -/
theorem bracketComplexity_one_step (M : BoolGame) {p δ : ℕ} {x y : ℝ}
    (hp : 1 ≤ p) (hδ : δ = 0 ∨ δ = 1)
    (hx0 : 0 < x) (hx1 : x ≤ 1 / 2) (hy0 : 0 < y) (hy1 : y ≤ 1)
    (hpos : 1 ≤ bracketComplexity M (2 * p + δ) (2 * x) y) :
    1 + min (bracketComplexity M (2 * p + δ) x y)
      (min (⨅ (l : Fin p) (a : Set.Icc (0 : ℝ) 1),
            max (bracketComplexity M (p + δ + l.val) x (y ^ (a : ℝ)))
                (bracketComplexity M (p - l.val) x (y ^ (1 - (a : ℝ)))))
        (bracketComplexity M (2 * p + δ) (2 * x) (y / 2))) ≤
      bracketComplexity M (2 * p + δ) (2 * x) y := by
  rcases bracketComplexity_one_step_cases M hp hδ hx0 hx1 hy0 hy1 hpos with
    h1 | ⟨l, a, hl, ha0, ha1, h2⟩ | h3
  · omega
  · have hinf : (⨅ (l' : Fin p) (a' : Set.Icc (0 : ℝ) 1),
        max (bracketComplexity M (p + δ + l'.val) x (y ^ (a' : ℝ)))
            (bracketComplexity M (p - l'.val) x (y ^ (1 - (a' : ℝ))))) ≤
        max (bracketComplexity M (p + δ + l) x (y ^ a))
            (bracketComplexity M (p - l) x (y ^ (1 - a))) := by
      have hbdd₁ : BddBelow (Set.range fun l' : Fin p ↦
          ⨅ a' : Set.Icc (0 : ℝ) 1,
            max (bracketComplexity M (p + δ + l'.val) x (y ^ (a' : ℝ)))
                (bracketComplexity M (p - l'.val) x (y ^ (1 - (a' : ℝ))))) :=
        OrderBot.bddBelow _
      have hbdd₂ : BddBelow (Set.range fun a' : Set.Icc (0 : ℝ) 1 ↦
          max (bracketComplexity M (p + δ + l) x (y ^ (a' : ℝ)))
              (bracketComplexity M (p - l) x (y ^ (1 - (a' : ℝ))))) :=
        OrderBot.bddBelow _
      exact (ciInf_le hbdd₁ ⟨l, hl⟩).trans (ciInf_le hbdd₂ ⟨a, ha0, ha1⟩)
    omega
  · omega

end Papers.arxiv_2411_19003
