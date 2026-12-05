module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lidija Stanovnik, "Codes with restricted
   overlaps: expandability, constructions, and bounds", arXiv:2411.02899 (v1),
   https://arxiv.org/abs/2411.02899, DOI: https://doi.org/10.1007/s12190-025-02441-z. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Papers.arxiv_2411_02899.UpperBounds
public import Papers.arxiv_2411_02899.OneKConstructions
public import Papers.arxiv_2411_02899.GeneralConstructions
public import Papers.arxiv_2411_02899.OneKMaximality

/-!
# Lower Bounds on the Size of Codes with Restricted Overlaps

This module formalizes Section 5 (*Lower bounds*, lines 374--635) of Lidija Stanovnik,
*"Codes with restricted overlaps: expandability, constructions, and bounds"*
(`arXiv:2411.02899v1`), under standard Lean axioms, building on `OneKConstructions`,
`OneKMaximality`, and `GeneralConstructions`.

## Main declarations

- `compositionSuccEquiv`, `sum_composition_prod_pow_mul`, `sum_composition_split_prod`:
  inductive bijection $\mathrm{Bool} \times \mathrm{Composition}(m) \simeq
  \mathrm{Composition}(m + 1)$ and the closed-form composition sum identities underlying the size
  evaluations of the right-empty and left-empty code families.
- `rightEmptyLRFamily`, `card_L_rightEmptyLRFamily`, `card_R_rightEmptyLRFamily`,
  `card_oneKCode_rightEmptyLRFamily`, `lower_bound_one_k_of_split`, `proposition_lower_bound`,
  `proposition_lower_bound_real`, `lower_bound_one_k_small_q`, `lower_bound_one_k_small_q_real`,
  `counterexample_lower_bound_k_two_eq_five`,
  `proposition_lower_bound_k_two_eq_five_of_mod_three_ne_one`, `lower_bound_one_k_two_eq_five`,
  `round_natCast_div_three`, `counterexample_lower_bound_k_two_eq_five_round`,
  `proposition_lower_bound_k_two_eq_five_of_mod_three_ne_one_round`,
  `lower_bound_one_k_two_eq_five_round`: explicit right-empty Fimmel--Stanovnik partition
  family ($R_i = \emptyset$ for $i \ge 2$), exact cardinality $|C| = (q - x) x^k q^{n - k - 1}$,
  Proposition 9, the small-$q$ lower bound, and the exact $k = 2$ comparison with Eq. (5)
  (including the explicit $q = 4$ counterexample and literal `round` forms).
- `proposition_lower_bound_of_dvd`, `proposition_lower_bound_exp_of_dvd`,
  `proposition_lower_bound_exp_general_sharp`, `proposition_lower_bound_exp_general`:
  Proposition 10 ($S_1^k(q, n) \ge \frac{q^n}{e n}$ when $(k + 1) \mid q$) and the general
  large-$q$ asymptotic lower bounds $\frac{q^n}{e n} - q^{n - 1} \le S_1^k(q, n)$ and
  $\frac{q^n}{e n} - k q^{n - 1} \le S_1^k(q, n)$.
- `card_fimmelCode`, `oneKCode_succ_eq_fimmelCode`, `card_oneKCode_add_two`,
  `card_oneKCode_add_three`, `proposition_lower_combinatorial_sub_two`,
  `proposition_lower_combinatorial_sub_three`, `proposition_lower_combinatorial`,
  `strict_ineq_table1_q2_n5`: cardinality expansions of $(1, k)$-overlap-free codes of lengths
  $k + 2$ and $k + 3$, Proposition 11, and the Table 1 strict inequality witness at $q = 2, n = 5$.
- `maxOverlapFreeSize_ge_pow_mul_one_k`, `corollary_lower_bound_t1_t2`,
  `corollary_lower_bound_t1_t2_literal`, `lower_bound_t1_t2_of_dvd`,
  `lower_bound_t1_t2_exp_of_dvd`, `lower_bound_t1_t2_small_q`, `lower_bound_t1_t2_small_q_real`,
  `lower_bound_t1_t2_exp_general`: Corollary 2 and its divisibility, small-$q$, and large-$q$
  asymptotic specializations for $(t_1, t_2)$-overlap-free codes.
- `leftEmptyLRFamily`, `card_L_leftEmptyLRFamily`, `card_R_leftEmptyLRFamily`,
  `card_fimmelCode_leftEmptyLRFamily`, `card_simultaneousCode_leftEmptyLRFamily`,
  `lower_bound_simultaneous_of_split`, `proposition_lower_bound_simultaneous`,
  `floor_mul_div_add_two_eq_div`, `proposition_lower_bound_simultaneous_real`,
  `lower_bound_simultaneous_one`: explicit left-empty Fimmel--Stanovnik partition family
  ($L_i = \emptyset$ for $i \ge 2$), exact cardinality of the resulting simultaneously $(1, k)$-
  and $(n - k, n - 1)$-overlap-free code, Proposition 12 (including real-floor form), and the
  $k = 1$ lower bound.

## Source correspondence

- Section 5, lines 376--427 (Proposition 9, and Eq. (5) remark):
  `rightEmptyLRFamily`, `card_oneKCode_rightEmptyLRFamily`, `lower_bound_one_k_of_split`,
  `proposition_lower_bound`, `proposition_lower_bound_real`,
  `counterexample_lower_bound_k_two_eq_five`,
  `proposition_lower_bound_k_two_eq_five_of_mod_three_ne_one`, `lower_bound_one_k_two_eq_five`,
  `round_natCast_div_three`, `counterexample_lower_bound_k_two_eq_five_round`,
  `proposition_lower_bound_k_two_eq_five_of_mod_three_ne_one_round`,
  `lower_bound_one_k_two_eq_five_round`.
- Section 5, lines 429--449 (Proposition 10 and asymptotic large-$q$ remark):
  `proposition_lower_bound_of_dvd`, `proposition_lower_bound_exp_of_dvd`,
  `proposition_lower_bound_exp_general_sharp`, `proposition_lower_bound_exp_general`.
- Section 5, lines 450--455: `lower_bound_one_k_small_q`, `lower_bound_one_k_small_q_real`.
- Section 5, lines 457--480, 506--553 (Table 1 strict inequality and Proposition 11):
  `card_fimmelCode`, `card_oneKCode_add_two`,
  `card_oneKCode_add_three`, `proposition_lower_combinatorial_sub_two`,
  `proposition_lower_combinatorial_sub_three`, `proposition_lower_combinatorial`,
  `strict_ineq_table1_q2_n5`.
- Section 5, lines 556--597 (Corollary 2): `maxOverlapFreeSize_ge_pow_mul_one_k`,
  `corollary_lower_bound_t1_t2`, `corollary_lower_bound_t1_t2_literal`,
  `lower_bound_t1_t2_of_dvd`, `lower_bound_t1_t2_exp_of_dvd`, `lower_bound_t1_t2_small_q`,
  `lower_bound_t1_t2_small_q_real`, `lower_bound_t1_t2_exp_general`.
- Section 5, lines 600--634 (Proposition 12): `leftEmptyLRFamily`, `sum_composition_prod_pow_mul`,
  `card_simultaneousCode_leftEmptyLRFamily`, `lower_bound_simultaneous_of_split`,
  `proposition_lower_bound_simultaneous`, `floor_mul_div_add_two_eq_div`,
  `proposition_lower_bound_simultaneous_real`, `lower_bound_simultaneous_one`.
-/

public section

namespace Papers.arxiv_2411_02899

/-! ### 1. Composition recurrence and closed-form composition sum identities -/

section CompositionSums

/-- Increments the head of a block list by `1` (leaving `[]` unchanged). -/
def incHeadBlocks : List ℕ → List ℕ
  | [] => []
  | a :: rest => (a + 1) :: rest

/-- Drops a leading `1` from a block list or decrements a leading block `a > 1` by `1`. -/
def decOrTailBlocks : List ℕ → List ℕ
  | [] => []
  | a :: rest => if a = 1 then rest else (a - 1) :: rest

/-- Boolean flag testing whether the first block of a block list is not `1`. -/
def isHeadGtOne : List ℕ → Bool
  | [] => false
  | a :: _ => decide (a ≠ 1)

private lemma exists_cons_of_composition_pos {m : ℕ} (hm : 1 ≤ m) (c : Composition m) :
    ∃ a rest, c.blocks = a :: rest ∧ 1 ≤ a ∧ a + rest.sum = m := by
  rcases h : c.blocks with _ | ⟨a, rest⟩
  · have hsum := c.blocks_sum; rw [h, List.sum_nil] at hsum; omega
  · refine ⟨a, rest, rfl, c.one_le_blocks (h ▸ List.mem_cons_self), ?_⟩
    have hsum := c.blocks_sum; rwa [h, List.sum_cons] at hsum

/-- Prepending a block of size `1` to a composition of `m` produces a composition of `m + 1`. -/
def compositionPrependOne {m : ℕ} (c : Composition m) : Composition (m + 1) where
  blocks := 1 :: c.blocks
  blocks_pos {i} hi := (List.mem_cons.mp hi).elim (fun h ↦ h ▸ Nat.one_pos) c.blocks_pos
  blocks_sum := by rw [List.sum_cons, c.blocks_sum, Nat.add_comm]

/-- Incrementing the first block of a composition of `m` (`1 ≤ m`) by `1` produces a composition of
`m + 1`. -/
def compositionIncFirst {m : ℕ} (hm : 1 ≤ m) (c : Composition m) : Composition (m + 1) where
  blocks := incHeadBlocks c.blocks
  blocks_pos {i} hi := by
    obtain ⟨a, rest, hblk, _, _⟩ := exists_cons_of_composition_pos hm c
    rw [hblk, incHeadBlocks] at hi
    exact (List.mem_cons.mp hi).elim (fun h ↦ h ▸ Nat.succ_pos a)
      (fun hmem ↦ c.blocks_pos (hblk ▸ List.mem_cons_of_mem a hmem))
  blocks_sum := by
    obtain ⟨a, rest, hblk, _, hsum⟩ := exists_cons_of_composition_pos hm c
    rw [hblk, incHeadBlocks, List.sum_cons]; omega

/-- Inverse operation splitting a composition of `m + 1` (`1 ≤ m`) into a boolean flag indicating
whether the first block exceeds `1` and the corresponding composition of `m`. -/
def compositionSplitFirst {m : ℕ} (hm : 1 ≤ m) (d : Composition (m + 1)) :
    Bool × Composition m :=
  (isHeadGtOne d.blocks,
    { blocks := decOrTailBlocks d.blocks
      blocks_pos := by
        obtain ⟨a, rest, hblk, ha, _⟩ := exists_cons_of_composition_pos (by omega : 1 ≤ m + 1) d
        intro i hi; rw [hblk, decOrTailBlocks] at hi
        split_ifs at hi with ha1
        · exact d.blocks_pos (hblk ▸ List.mem_cons_of_mem a hi)
        · rcases List.mem_cons.mp hi with rfl | hmem; · omega
          exact d.blocks_pos (hblk ▸ List.mem_cons_of_mem a hmem)
      blocks_sum := by
        obtain ⟨a, rest, hblk, ha, hsum⟩ := exists_cons_of_composition_pos (by omega : 1 ≤ m + 1) d
        rw [hblk, decOrTailBlocks]; split_ifs with ha1; · omega
        rw [List.sum_cons]; omega })

/-- Explicit bijection `Bool × Composition m ≃ Composition (m + 1)` for `1 ≤ m`: `(false, c)`
prepends `1` to `c.blocks`, while `(true, c)` increments the first block of `c.blocks` by `1`. -/
def compositionSuccEquiv {m : ℕ} (hm : 1 ≤ m) : Bool × Composition m ≃ Composition (m + 1) where
  toFun p := if p.1 then compositionIncFirst hm p.2 else compositionPrependOne p.2
  invFun d := compositionSplitFirst hm d
  left_inv := by
    rintro ⟨b, c⟩
    obtain ⟨a, rest, hblk, ha, _⟩ := exists_cons_of_composition_pos hm c
    ext1
    · cases b; · rfl
      dsimp [compositionSplitFirst, compositionIncFirst]
      rw [hblk, incHeadBlocks, isHeadGtOne]; simp; omega
    · ext1; cases b; · rfl
      have hne : a + 1 ≠ 1 := by omega
      dsimp [compositionSplitFirst, compositionIncFirst]
      rw [hblk, incHeadBlocks, decOrTailBlocks, ite_eq_right_iff.mpr (fun h ↦ False.elim (hne h))]
      simp
  right_inv d := by
    obtain ⟨a, rest, hblk, ha, _⟩ := exists_cons_of_composition_pos (by omega : 1 ≤ m + 1) d
    dsimp only [compositionSplitFirst]
    split_ifs with hgt
    · ext1; change incHeadBlocks (decOrTailBlocks d.blocks) = d.blocks
      rw [hblk, isHeadGtOne, decide_eq_true_iff] at hgt
      simp [hblk, decOrTailBlocks, hgt, incHeadBlocks, Nat.sub_add_cancel ha]
    · ext1; change 1 :: decOrTailBlocks d.blocks = d.blocks
      rw [hblk, isHeadGtOne, decide_eq_true_iff, not_not] at hgt
      simp [hblk, decOrTailBlocks, hgt]

/-- On `(true, c)`, `compositionSuccEquiv` increments the first block of `c.blocks`. -/
@[simp] lemma compositionSuccEquiv_true_blocks {m : ℕ} (hm : 1 ≤ m) (c : Composition m) :
    (compositionSuccEquiv hm (true, c)).blocks = incHeadBlocks c.blocks := by rfl

/-- On `(false, c)`, `compositionSuccEquiv` prepends `1` to `c.blocks`. -/
@[simp] lemma compositionSuccEquiv_false_blocks {m : ℕ} (hm : 1 ≤ m) (c : Composition m) :
    (compositionSuccEquiv hm (false, c)).blocks = 1 :: c.blocks := by rfl

/-- The unique composition of `0` is `Composition.ones 0`. -/
lemma composition_zero_eq_ones (c : Composition 0) : c = Composition.ones 0 := by
  ext1; simp [c.blocks_eq_nil.mpr rfl]

/-- The unique composition of `1` is `Composition.ones 1`. -/
lemma composition_one_eq_ones (c : Composition 1) : c = Composition.ones 1 := by
  have h1 : 1 ≤ c.length := c.length_pos_of_pos Nat.one_pos
  have h2 : c.length ≤ 1 := c.length_le
  exact c.eq_ones_iff_length.mpr (by omega)

/-- Closed-form identity for the sum of $\prod_{a \in c.\mathrm{blocks}} x^{a - 1} y$ over all
compositions `c : Composition k` (`1 ≤ k`):
$\sum_{c \models k} \prod_{a \in c} x^{a - 1} y = y (x + y)^{k - 1}$. -/
theorem sum_composition_prod_pow_mul (x y : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (∑ c : Composition k, (c.blocks.map (fun a ↦ x ^ (a - 1) * y)).prod) =
      y * (x + y) ^ (k - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_sub_cancel_left]
  induction m with
  | zero =>
    have huniv : (Finset.univ : Finset (Composition (1 + 0))) = {Composition.ones 1} := by
      ext c; simp [composition_one_eq_ones c]
    rw [huniv, Finset.sum_singleton]; simp
  | succ m ih =>
    have hm1 : 1 ≤ 1 + m := by omega
    rw [show 1 + (m + 1) = (1 + m) + 1 by omega,
      ← Equiv.sum_comp (compositionSuccEquiv hm1), Fintype.sum_prod_type, Fintype.sum_bool]
    have htrue :
        (∑ c : Composition (1 + m),
          ((compositionSuccEquiv hm1 (true, c)).blocks.map (fun a ↦ x ^ (a - 1) * y)).prod) =
        x * ∑ c : Composition (1 + m), (c.blocks.map (fun a ↦ x ^ (a - 1) * y)).prod := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun c _ ↦ ?_)
      obtain ⟨a, rest, hblk, ha, _⟩ := exists_cons_of_composition_pos hm1 c
      rw [compositionSuccEquiv_true_blocks, hblk, incHeadBlocks, List.map_cons, List.prod_cons,
        List.map_cons, List.prod_cons, Nat.add_sub_cancel, show a = a - 1 + 1 by omega, pow_succ',
        Nat.add_sub_cancel]; ring
    have hfalse :
        (∑ c : Composition (1 + m),
          ((compositionSuccEquiv hm1 (false, c)).blocks.map (fun a ↦ x ^ (a - 1) * y)).prod) =
        y * ∑ c : Composition (1 + m), (c.blocks.map (fun a ↦ x ^ (a - 1) * y)).prod := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun c _ ↦ ?_)
      rw [compositionSuccEquiv_false_blocks]; simp
    rw [htrue, hfalse, ih (by omega), pow_succ]; ring

private def compSplitTerm (x y : ℕ) (blks : List ℕ) (i : ℕ) : ℕ :=
  ((blks.take i).map (fun a ↦ y * x ^ (a - 1))).prod *
    ((blks.drop i).map (fun a ↦ if a = 1 then x else 0)).prod

private def compSplitSum (x y : ℕ) (blks : List ℕ) : ℕ :=
  ∑ i ∈ Finset.Icc 0 blks.length, compSplitTerm x y blks i

private def compSplitPosSum (x y : ℕ) (blks : List ℕ) : ℕ :=
  ∑ i ∈ Finset.Icc 1 blks.length, compSplitTerm x y blks i

private lemma compSplitSum_eq_zero_add_pos (x y : ℕ) (blks : List ℕ) :
    compSplitSum x y blks = compSplitTerm x y blks 0 + compSplitPosSum x y blks := by
  unfold compSplitSum compSplitPosSum
  have hdisj : Disjoint ({0} : Finset ℕ) (Finset.Icc 1 blks.length) := by simp
  have hunion : ({0} : Finset ℕ) ∪ Finset.Icc 1 blks.length = Finset.Icc 0 blks.length := by
    ext i; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc]; omega
  rw [← hunion, Finset.sum_union hdisj, Finset.sum_singleton]

private lemma compSplitPosSum_cons (x y a : ℕ) (rest : List ℕ) :
    compSplitPosSum x y (a :: rest) = (y * x ^ (a - 1)) * compSplitSum x y rest := by
  unfold compSplitPosSum compSplitSum
  rw [List.length_cons, Finset.mul_sum]
  have hbij : (Finset.Icc 0 rest.length).map ⟨(· + 1), add_left_injective 1⟩ =
      Finset.Icc 1 (rest.length + 1) := by
    ext i; simp only [Finset.mem_map, Finset.mem_Icc, Function.Embedding.coeFn_mk]
    refine ⟨by rintro ⟨j, hj, rfl⟩; omega, fun hi ↦ ⟨i - 1, by omega, by omega⟩⟩
  rw [← hbij, Finset.sum_map]
  exact Finset.sum_congr rfl (fun i _ ↦ by simp [compSplitTerm, mul_assoc])

private lemma sum_compSplitTerm_zero (x y m : ℕ) :
    (∑ c : Composition m, compSplitTerm x y c.blocks 0) = x ^ m := by
  rw [Finset.sum_eq_single (Composition.ones m)]
  · simp [compSplitTerm, Composition.ones_blocks, List.map_replicate, List.prod_replicate]
  · intro c _ hne
    obtain ⟨a, ha, ha_gt⟩ := Composition.ne_ones_iff.mp hne
    have hzero : 0 ∈ c.blocks.map (fun b ↦ if b = 1 then x else 0) :=
      List.mem_map.mpr ⟨a, ha, by simp [show a ≠ 1 by omega]⟩
    simp [compSplitTerm, List.prod_eq_zero hzero]
  · intro h; exact False.elim (h (Finset.mem_univ _))

/-- Closed-form identity for the double sum over `c : Composition m` and split position
`0 ≤ i ≤ c.length` of
$(\prod_{a \in c.\mathrm{blocks.take}(i)} y x^{a - 1})
 (\prod_{a \in c.\mathrm{blocks.drop}(i)} (\text{if } a = 1 \text{ then } x \text{ else } 0))$:
for all `m : ℕ`, the sum equals $(y + x)^m$. -/
theorem sum_composition_split_prod (x y m : ℕ) :
    (∑ c : Composition m,
      ∑ i ∈ Finset.Icc 0 c.length,
        (((c.blocks.take i).map (fun a ↦ y * x ^ (a - 1))).prod *
          ((c.blocks.drop i).map (fun a ↦ if a = 1 then x else 0)).prod)) =
      (y + x) ^ m := by
  change (∑ c : Composition m, compSplitSum x y c.blocks) = (y + x) ^ m
  induction m with
  | zero =>
    have huniv : (Finset.univ : Finset (Composition 0)) = {Composition.ones 0} := by
      ext c; simp [composition_zero_eq_ones c]
    rw [huniv, Finset.sum_singleton]; simp [compSplitSum, compSplitTerm]
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · have huniv : (Finset.univ : Finset (Composition 1)) = {Composition.ones 1} := by
        ext c; simp [composition_one_eq_ones c]
      have hIcc : Finset.Icc 0 1 = {0, 1} := by decide
      rw [huniv, Finset.sum_singleton]; simp [compSplitSum, hIcc, compSplitTerm, add_comm]
    · have hm1 : 1 ≤ m := hm_pos
      simp_rw [compSplitSum_eq_zero_add_pos] at ih ⊢
      rw [Finset.sum_add_distrib, sum_compSplitTerm_zero,
        ← Equiv.sum_comp (compositionSuccEquiv hm1), Fintype.sum_prod_type, Fintype.sum_bool]
      have htrue :
          (∑ c : Composition m, compSplitPosSum x y (compositionSuccEquiv hm1 (true, c)).blocks) =
            x * ∑ c : Composition m, compSplitPosSum x y c.blocks := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun c _ ↦ ?_)
        obtain ⟨a, rest, hblk, ha, _⟩ := exists_cons_of_composition_pos hm1 c
        rw [compositionSuccEquiv_true_blocks, hblk, incHeadBlocks, compSplitPosSum_cons,
          compSplitPosSum_cons, Nat.add_sub_cancel, show a = a - 1 + 1 by omega, pow_succ',
          Nat.add_sub_cancel]; ring
      have hfalse :
          (∑ c : Composition m, compSplitPosSum x y (compositionSuccEquiv hm1 (false, c)).blocks) =
            y * ∑ c : Composition m, (compSplitTerm x y c.blocks 0 +
              compSplitPosSum x y c.blocks) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun c _ ↦ ?_)
        rw [compositionSuccEquiv_false_blocks, compSplitPosSum_cons, compSplitSum_eq_zero_add_pos]
        simp
      rw [htrue, hfalse, Finset.sum_add_distrib, sum_compSplitTerm_zero] at *
      calc x ^ (m + 1) + (x * ∑ c : Composition m, compSplitPosSum x y c.blocks +
            y * (x ^ m + ∑ c : Composition m, compSplitPosSum x y c.blocks))
          = (y + x) * (x ^ m + ∑ c : Composition m, compSplitPosSum x y c.blocks) := by
            rw [pow_succ']; ring
        _ = (y + x) ^ (m + 1) := by rw [ih, pow_succ']

end CompositionSums

/-! ### 2. Right-empty partition family, Proposition 9, and small-`q` lower bound -/

section Proposition9

private lemma biUnion_eq_of_eq_empty {ι β : Type*} [DecidableEq β] {s : Finset ι}
    {f : ι → Finset β} {a : ι} (ha : a ∈ s) (hempty : ∀ j ∈ s, j ≠ a → f j = ∅) :
    s.biUnion f = f a := by
  ext x; simp only [Finset.mem_biUnion]
  refine ⟨fun ⟨j, hj, hx⟩ ↦ ?_, fun hx ↦ ⟨a, ha, hx⟩⟩
  by_cases hja : j = a; · subst hja; exact hx
  rw [hempty j hj hja] at hx; exact False.elim (Finset.notMem_empty x hx)

/-- The subset of `1`-letter words `{[a] | a.val < x}` over `Fin q` of size `x` (`x < q`). -/
def finFirstWords (q x : ℕ) : Finset (List (Fin q)) :=
  (Finset.univ.filter (fun a : Fin q ↦ a.val < x)).image (fun a ↦ [a])

/-- The complementary subset of `1`-letter words `{[a] | x ≤ a.val}` over `Fin q` of size
`q - x`. -/
def finRestWords (q x : ℕ) : Finset (List (Fin q)) :=
  (Finset.univ.filter (fun a : Fin q ↦ ¬ a.val < x)).image (fun a ↦ [a])

private lemma singleton_list_inj (q : ℕ) :
    Function.Injective (fun a : Fin q ↦ ([a] : List (Fin q))) :=
  fun _ _ h ↦ List.singleton_injective h

/-- `finFirstWords q x` and `finRestWords q x` are disjoint. -/
lemma disjoint_finRestWords_finFirstWords (q x : ℕ) :
    Disjoint (finRestWords q x) (finFirstWords q x) := by
  rw [Finset.disjoint_left]; intro w hw₁ hw₂
  rcases Finset.mem_image.mp hw₁ with ⟨a₁, ha₁, rfl⟩
  rcases Finset.mem_image.mp hw₂ with ⟨a₂, ha₂, heq⟩
  cases List.singleton_injective heq
  rw [Finset.mem_filter] at ha₁ ha₂; exact ha₁.2 ha₂.2

/-- `finRestWords q x ∪ finFirstWords q x = List.wordsOfLength (Fin q) 1`. -/
lemma union_finRestWords_finFirstWords (q x : ℕ) :
    finRestWords q x ∪ finFirstWords q x = List.wordsOfLength (Fin q) 1 := by
  ext w
  simp only [finRestWords, finFirstWords, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and, List.mem_wordsOfLength, List.length_eq_one_iff]
  refine ⟨by rintro (⟨a, _, rfl⟩ | ⟨a, _, rfl⟩) <;> exact ⟨a, rfl⟩, ?_⟩
  rintro ⟨a, rfl⟩
  by_cases h : a.val < x; · exact Or.inr ⟨a, h, rfl⟩
  exact Or.inl ⟨a, h, rfl⟩

/-- Every word in `finFirstWords q x` has length `1`. -/
lemma length_of_mem_finFirstWords {q x : ℕ} {w : List (Fin q)} (hw : w ∈ finFirstWords q x) :
    w.length = 1 := by rcases Finset.mem_image.mp hw with ⟨a, _, rfl⟩; rfl

/-- Every word in `finRestWords q x` has length `1`. -/
lemma length_of_mem_finRestWords {q x : ℕ} {w : List (Fin q)} (hw : w ∈ finRestWords q x) :
    w.length = 1 := by rcases Finset.mem_image.mp hw with ⟨a, _, rfl⟩; rfl

/-- When `1 ≤ x` and `x < q`, `finFirstWords q x` is nonempty. -/
lemma nonempty_finFirstWords {q x : ℕ} (hx1 : 1 ≤ x) (hxq : x < q) :
    (finFirstWords q x).Nonempty :=
  ⟨[⟨0, by omega⟩], Finset.mem_image.mpr ⟨⟨0, by omega⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, rfl⟩⟩

/-- When `x < q`, `finRestWords q x` is nonempty. -/
lemma nonempty_finRestWords {q x : ℕ} (hxq : x < q) :
    (finRestWords q x).Nonempty :=
  ⟨[⟨x, hxq⟩], Finset.mem_image.mpr ⟨⟨x, hxq⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, rfl⟩⟩

/-- For `x < q`, `(finFirstWords q x).card = x`. -/
lemma card_finFirstWords {q x : ℕ} (hxq : x < q) : (finFirstWords q x).card = x := by
  rw [finFirstWords, Finset.card_image_of_injective _ (singleton_list_inj q)]
  have hIio : Finset.univ.filter (fun a : Fin q ↦ a.val < x) = Finset.Iio (⟨x, hxq⟩ : Fin q) := by
    ext a; simp [Fin.lt_def]
  rw [hIio, Fin.card_Iio]

/-- For `x < q`, `(finRestWords q x).card = q - x`. -/
lemma card_finRestWords {q x : ℕ} (hxq : x < q) : (finRestWords q x).card = q - x := by
  have hsum := Finset.card_union_of_disjoint (disjoint_finRestWords_finFirstWords q x)
  rw [union_finRestWords_finFirstWords, List.card_wordsOfLength, Fintype.card_fin, pow_one,
    card_finFirstWords hxq] at hsum; omega

/-- The explicit right-empty Fimmel--Stanovnik partition family `LRFamily (Fin q) k` for
`1 ≤ x < q`, where `R 1 = finFirstWords q x` has size `x`, `L 1 = finRestWords q x` has size
`q - x`, and for `i ≥ 2`, `R i = ∅` and `L i = L_1 R_1^{i - 1}`. -/
def rightEmptyLRFamily (q k x : ℕ) (hx1 : 1 ≤ x) (hxq : x < q) : LRFamily (Fin q) k where
  L i := wordSetMul (finRestWords q x) (wordSetPow (finFirstWords q x) (i - 1))
  R i := if i = 1 then finFirstWords q x else ∅
  L_one_nonempty _ := by simpa using nonempty_finRestWords hxq
  R_one_nonempty _ := by simpa using nonempty_finFirstWords hx1 hxq
  union_one _ := by simpa using union_finRestWords_finFirstWords q x
  disjoint_L_R i hi₁ _ := by
    split_ifs with h1; · subst h1; simpa using disjoint_finRestWords_finFirstWords q x
    exact Finset.disjoint_empty_right _
  union_succ i hi₁ _ := by
    have hne1 : i ≠ 1 := by omega
    simp only [hne1, ↓reduceIte, Finset.union_empty]; symm
    rw [biUnion_eq_of_eq_empty (a := i - 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)]
    · have hsub1 : i - (i - 1) = 1 := by omega
      have hsub2 : i - 1 - 1 + 1 = i - 1 := by omega
      simp only [hsub1, ↓reduceIte]; rw [wordSetMul_assoc, ← wordSetPow_succ, hsub2]
    · intro j hj hj_ne; rw [Finset.mem_Icc] at hj
      have hne : i - j ≠ 1 := by omega
      simp [hne]

/-- For `1 ≤ i`, `(rightEmptyLRFamily q k x hx1 hxq).L i` has cardinality
`(q - x) * x ^ (i - 1)`. -/
lemma card_L_rightEmptyLRFamily {q k x : ℕ} (hx1 : 1 ≤ x) (hxq : x < q) (i : ℕ) :
    ((rightEmptyLRFamily q k x hx1 hxq).L i).card = (q - x) * x ^ (i - 1) := by
  change (wordSetMul (finRestWords q x) (wordSetPow (finFirstWords q x) (i - 1))).card = _
  rw [card_wordSetMul_of_length (fun _ hu ↦ length_of_mem_finRestWords hu),
    card_wordSetPow_of_length (fun _ hv ↦ length_of_mem_finFirstWords hv),
    card_finRestWords hxq, card_finFirstWords hxq]

/-- `(rightEmptyLRFamily q k x hx1 hxq).R i` has cardinality `x` if `i = 1` and `0` otherwise. -/
lemma card_R_rightEmptyLRFamily {q k x : ℕ} (hx1 : 1 ≤ x) (hxq : x < q) (i : ℕ) :
    ((rightEmptyLRFamily q k x hx1 hxq).R i).card = if i = 1 then x else 0 := by
  change (if i = 1 then finFirstWords q x else ∅).card = _
  split_ifs; · exact card_finFirstWords hxq
  rfl

private lemma card_R_rightEmptyLRFamily_one {q k x : ℕ} (hx1 : 1 ≤ x) (hxq : x < q) :
    ((rightEmptyLRFamily q k x hx1 hxq).R 1).card = x := by
  simp [card_R_rightEmptyLRFamily]

private lemma card_R_rightEmptyLRFamily_of_ne_one {q k x : ℕ} (hx1 : 1 ≤ x) (hxq : x < q)
    {i : ℕ} (hi : i ≠ 1) : ((rightEmptyLRFamily q k x hx1 hxq).R i).card = 0 := by
  simp [card_R_rightEmptyLRFamily, hi]

/-- Exact cardinality of the `(1, k)`-overlap-free code `oneKCode n k` generated by
`rightEmptyLRFamily q k x hx1 hxq` for `1 ≤ k`, `k < n`, and `n ≤ 2 * k + 1`:
$|C| = (q - x) x^k q^{n - k - 1}$. -/
theorem card_oneKCode_rightEmptyLRFamily {q k n x : ℕ} (hk : 1 ≤ k) (hkn : k < n)
    (hn : n ≤ 2 * k + 1) (hx1 : 1 ≤ x) (hxq : x < q) :
    (oneKCode n k (rightEmptyLRFamily q k x hx1 hxq)).card =
      (q - x) * x ^ k * q ^ (n - k - 1) := by
  set F := rightEmptyLRFamily q k x hx1 hxq
  rw [card_oneKCode hn F, Finset.sum_eq_single (k + 1)]
  · rw [Nat.add_sub_cancel_left, Finset.sum_eq_single k]
    · have hsub1 : k + 1 - k = 1 := by omega
      have hFk : (F.L k).card * (F.R (k + 1 - k)).card = (q - x) * x ^ k := by
        rw [hsub1, card_L_rightEmptyLRFamily, card_R_rightEmptyLRFamily_one,
          mul_assoc, ← pow_succ, Nat.sub_add_cancel hk]
      have hfactor :
          (∑ c : Composition (n - (k + 1)),
            ∑ i ∈ Finset.Icc 0 c.length,
              (((c.blocks.take i).map (fun a ↦ (F.L a).card)).prod *
                (F.L k).card * (F.R (k + 1 - k)).card *
                ((c.blocks.drop i).map (fun a ↦ (F.R a).card)).prod)) =
          ((q - x) * x ^ k) *
            ∑ c : Composition (n - (k + 1)),
              ∑ i ∈ Finset.Icc 0 c.length,
                (((c.blocks.take i).map (fun a ↦ (q - x) * x ^ (a - 1))).prod *
                  ((c.blocks.drop i).map (fun a ↦ if a = 1 then x else 0)).prod) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun c _ ↦ ?_)
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun i _ ↦ ?_)
        simp only [mul_assoc] at hFk ⊢
        rw [show (F.L k).card * ((F.R (k + 1 - k)).card *
            ((c.blocks.drop i).map (fun a ↦ (F.R a).card)).prod) =
          ((F.L k).card * (F.R (k + 1 - k)).card) *
            ((c.blocks.drop i).map (fun a ↦ (F.R a).card)).prod by ring, hFk]
        simp_rw [F, card_L_rightEmptyLRFamily hx1 hxq, card_R_rightEmptyLRFamily hx1 hxq]; ring
      rw [hfactor, sum_composition_split_prod x (q - x) (n - (k + 1)),
        Nat.sub_add_cancel (le_of_lt hxq), show n - (k + 1) = n - k - 1 by omega]
    · intro j hj hj_ne; rw [Finset.mem_Icc] at hj
      have hR0 : (F.R (k + 1 - j)).card = 0 :=
        card_R_rightEmptyLRFamily_of_ne_one hx1 hxq (by omega)
      simp [hR0]
    · intro hk_notMem; exact False.elim (hk_notMem (Finset.mem_Icc.mpr ⟨hk, le_rfl⟩))
  · intro s hs hs_ne; rw [Finset.mem_Icc] at hs
    refine Finset.sum_eq_zero (fun j hj ↦ ?_); rw [Finset.mem_Icc] at hj
    have hR0 : (F.R (s - j)).card = 0 := card_R_rightEmptyLRFamily_of_ne_one hx1 hxq (by omega)
    simp [hR0]
  · intro hs_notMem; exact False.elim (hs_notMem (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩))

/-- For any integer `1 ≤ x < q`, `1 ≤ k < n`, the maximum `(1, k)`-overlap-free code size satisfies
$(q - x) x^k q^{n - k - 1} \le S_1^k(q, n)$. -/
theorem lower_bound_one_k_of_split {q k n x : ℕ} (hk : 1 ≤ k) (hkn : k < n)
    (hx1 : 1 ≤ x) (hxq : x < q) :
    (q - x) * x ^ k * q ^ (n - k - 1) ≤ maxOverlapFreeSize 1 k q n := by
  by_cases hle : n ≤ 2 * k
  · rw [← card_oneKCode_rightEmptyLRFamily hk hkn (by omega) hx1 hxq]
    exact card_le_maxOverlapFreeSize (Fintype.card_fin q)
      (isOverlapFreeCode_oneKCode (by omega) (rightEmptyLRFamily q k x hx1 hxq))
  · push Not at hle
    rw [proposition_generalise_cai 1 q hle]
    have h2k : (q - x) * x ^ k * q ^ (2 * k - k - 1) ≤ maxOverlapFreeSize 1 k q (2 * k) := by
      rw [← card_oneKCode_rightEmptyLRFamily hk (by omega) (by omega) hx1 hxq]
      exact card_le_maxOverlapFreeSize (Fintype.card_fin q)
        (isOverlapFreeCode_oneKCode (by omega) (rightEmptyLRFamily q k x hx1 hxq))
    have hpow : (q - x) * x ^ k * q ^ (n - k - 1) =
        q ^ (n - 2 * k) * ((q - x) * x ^ k * q ^ (2 * k - k - 1)) := by
      rw [show q ^ (n - 2 * k) * ((q - x) * x ^ k * q ^ (2 * k - k - 1)) =
        (q - x) * x ^ k * (q ^ (n - 2 * k) * q ^ (2 * k - k - 1)) by ring,
        ← pow_add, show n - 2 * k + (2 * k - k - 1) = n - k - 1 by omega]
    rw [hpow]; exact Nat.mul_le_mul_left (q ^ (n - 2 * k)) h2k

private lemma one_le_mul_div_add_one {q k : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) :
    1 ≤ k * q / (k + 1) :=
  Nat.div_pos ((by omega : k + 1 ≤ k * 2).trans (Nat.mul_le_mul_left k hq)) (by omega)

private lemma mul_div_add_one_lt {q k : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) :
    k * q / (k + 1) < q := by rw [Nat.div_lt_iff_lt_mul (by omega)]; nlinarith

/-- Lower bound on the maximum size of a `(1, k)`-overlap-free block code: for `2 ≤ q`, `1 ≤ k`,
and `k < n`,
$S_1^k(q, n) \ge \left(q - \left\lfloor \frac{k q}{k + 1} \right\rfloor\right)
  \left\lfloor \frac{k q}{k + 1} \right\rfloor^k q^{n - k - 1}$. -/
theorem proposition_lower_bound {q k n : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) (hkn : k < n) :
    (q - k * q / (k + 1)) * (k * q / (k + 1)) ^ k * q ^ (n - k - 1) ≤
      maxOverlapFreeSize 1 k q n :=
  lower_bound_one_k_of_split hk hkn (one_le_mul_div_add_one hq hk) (mul_div_add_one_lt hq hk)

/-- The real floor $\lfloor \frac{k}{k + 1} q \rfloor$ coincides with natural division
`k * q / (k + 1)`. -/
lemma floor_div_add_one_mul_eq_div (q k : ℕ) :
    ⌊(k : ℝ) / ((k : ℝ) + 1) * (q : ℝ)⌋₊ = k * q / (k + 1) := by
  have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  rw [div_mul_eq_mul_div, Nat.floor_eq_iff (by positivity), le_div_iff₀ hpos, div_lt_iff₀ hpos]
  have h1 : (k * q / (k + 1)) * (k + 1) ≤ k * q := Nat.div_mul_le_self (k * q) (k + 1)
  have hdiv := Nat.div_add_mod (k * q) (k + 1)
  have hmod := Nat.mod_lt (k * q) (by omega : 0 < k + 1)
  have h2 : k * q < (k * q / (k + 1) + 1) * (k + 1) := by nlinarith
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

/-- Real-floor formulation of the lower bound on $S_1^k(q, n)$ for `2 ≤ q`, `1 ≤ k`, `k < n`. -/
theorem proposition_lower_bound_real {q k n : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) (hkn : k < n) :
    (q - ⌊(k : ℝ) / ((k : ℝ) + 1) * (q : ℝ)⌋₊) *
      ⌊(k : ℝ) / ((k : ℝ) + 1) * (q : ℝ)⌋₊ ^ k * q ^ (n - k - 1) ≤
      maxOverlapFreeSize 1 k q n := by
  rw [floor_div_add_one_mul_eq_div]; exact proposition_lower_bound hq hk hkn

/-- Small-`q` lower bound on $S_1^k(q, n)$ obtained by taking $x = q - 1$: for `2 ≤ q`, `1 ≤ k`,
`k < n`, $(q - 1)^k q^{n - k - 1} \le S_1^k(q, n)$. -/
theorem lower_bound_one_k_small_q {q k n : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) (hkn : k < n) :
    (q - 1) ^ k * q ^ (n - k - 1) ≤ maxOverlapFreeSize 1 k q n := by
  have h := lower_bound_one_k_of_split (q := q) (x := q - 1) hk hkn (by omega) (by omega)
  rwa [show q - (q - 1) = 1 by omega, one_mul] at h

/-- Real-valued small-`q` lower bound on $S_1^k(q, n)$: for `2 ≤ q`, `1 ≤ k`, `q < k + 1`, and
`k < n`, $\left(\frac{q - 1}{q}\right)^k \frac{q^n}{n} \le S_1^k(q, n)$. -/
theorem lower_bound_one_k_small_q_real {q k n : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k)
    (hqk : q < k + 1) (hkn : k < n) :
    (((q : ℝ) - 1) / (q : ℝ)) ^ k * ((q : ℝ) ^ n / (n : ℝ)) ≤
      (maxOverlapFreeSize 1 k q n : ℝ) := by
  have hnat : (((q - 1) ^ k * q ^ (n - k - 1) : ℕ) : ℝ) ≤ (maxOverlapFreeSize 1 k q n : ℝ) :=
    Nat.cast_le.mpr (lower_bound_one_k_small_q hq hk hkn)
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_sub (by omega), Nat.cast_one] at hnat
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt hq_pos
  have hqn : (q : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : q ≤ n)
  have hpow_split : (q : ℝ) ^ n = (q : ℝ) ^ (n - k - 1) * (q : ℝ) ^ k * (q : ℝ) := by
    rw [← pow_add, ← pow_succ, show n - k - 1 + k + 1 = n by omega]
  calc (((q : ℝ) - 1) / (q : ℝ)) ^ k * ((q : ℝ) ^ n / (n : ℝ))
      ≤ (((q : ℝ) - 1) / (q : ℝ)) ^ k * ((q : ℝ) ^ n / (q : ℝ)) := by
        refine mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left (by positivity) hq_pos hqn) ?_
        exact pow_nonneg (div_nonneg (by linarith) (le_of_lt hq_pos)) k
    _ = ((q : ℝ) - 1) ^ k * (q : ℝ) ^ (n - k - 1) := by rw [div_pow, hpow_split]; field_simp [hq_ne]
    _ ≤ (maxOverlapFreeSize 1 k q n : ℝ) := hnat

/-- Explicit disproof of the Section 5 remark (`main.tex` line 427) claiming that Proposition 9 at
`k = 2` gives the same expression as Eq. (5) (`main.tex` line 73): at `q = 4`, Proposition 9 yields
$(4 - \lfloor 8/3 \rfloor)\lfloor 8/3 \rfloor^2 4^{n-3} = 8 \cdot 4^{n-3}$, whereas Eq. (5) gives
$\lfloor 4/3 \rceil (4 - \lfloor 4/3 \rceil)^2 4^{n-3} = 9 \cdot 4^{n-3}$ (here `n = 4` gives
`32 ≠ 36`). -/
theorem counterexample_lower_bound_k_two_eq_five :
    (4 - 2 * 4 / 3) * (2 * 4 / 3) ^ 2 * 4 ^ (4 - 2 - 1) ≠
      ((4 + 1) / 3) * (4 - (4 + 1) / 3) ^ 2 * 4 ^ (4 - 3) := by
  decide

/-- For all `q` with `q % 3 ≠ 1`, Proposition 9 at `k = 2` matches Eq. (5) exactly
(where `(q + 1) / 3` equals the nearest integer $\lfloor q / 3 \rceil$). -/
theorem proposition_lower_bound_k_two_eq_five_of_mod_three_ne_one {q n : ℕ}
    (hq : q % 3 ≠ 1) :
    (q - 2 * q / 3) * (2 * q / 3) ^ 2 * q ^ (n - 2 - 1) =
      ((q + 1) / 3) * (q - (q + 1) / 3) ^ 2 * q ^ (n - 3) := by
  have hmod : q % 3 = 0 ∨ q % 3 = 2 := by omega
  rcases hmod with hm | hm
  · obtain ⟨m, rfl⟩ : ∃ m, q = 3 * m := ⟨q / 3, by omega⟩
    have h1 : 2 * (3 * m) / 3 = 2 * m := by omega
    have h2 : (3 * m + 1) / 3 = m := by omega
    rw [h1, h2]
    have hsub1 : 3 * m - 2 * m = m := by omega
    have hsub2 : 3 * m - m = 2 * m := by omega
    rw [hsub1, hsub2, show n - 2 - 1 = n - 3 by omega]
  · obtain ⟨m, rfl⟩ : ∃ m, q = 3 * m + 2 := ⟨q / 3, by omega⟩
    have h1 : 2 * (3 * m + 2) / 3 = 2 * m + 1 := by omega
    have h2 : (3 * m + 2 + 1) / 3 = m + 1 := by omega
    rw [h1, h2]
    have hsub1 : 3 * m + 2 - (2 * m + 1) = m + 1 := by omega
    have hsub2 : 3 * m + 2 - (m + 1) = 2 * m + 1 := by omega
    rw [hsub1, hsub2, show n - 2 - 1 = n - 3 by omega]

/-- For every `q ≥ 2` and `n ≥ 3`, the right-hand side of Eq. (5) (with $\lfloor q/3 \rceil =
(q + 1) / 3$) is a valid lower bound on $S_1^2(q, n)$ via `lower_bound_one_k_of_split` with split
parameter $x = (2 q + 1) / 3 = q - \lfloor q / 3 \rceil$. -/
theorem lower_bound_one_k_two_eq_five {q n : ℕ} (hq : 2 ≤ q) (hn : 2 < n) :
    ((q + 1) / 3) * (q - (q + 1) / 3) ^ 2 * q ^ (n - 3) ≤ maxOverlapFreeSize 1 2 q n := by
  have hx1 : 1 ≤ (2 * q + 1) / 3 := by omega
  have hxq : (2 * q + 1) / 3 < q := by omega
  have hsub : q - (2 * q + 1) / 3 = (q + 1) / 3 := by omega
  have hsub2 : q - (q + 1) / 3 = (2 * q + 1) / 3 := by omega
  have hbound := lower_bound_one_k_of_split (q := q) (k := 2) (n := n) (x := (2 * q + 1) / 3)
    (by omega) hn hx1 hxq
  rwa [hsub, ← hsub2, show n - 2 - 1 = n - 3 by omega] at hbound

/-- For any `q : ℕ`, the nearest integer to `(q : ℝ) / 3` equals `((q + 1) / 3 : ℤ)`. -/
lemma round_natCast_div_three (q : ℕ) :
    round ((q : ℝ) / 3) = (((q + 1) / 3 : ℕ) : ℤ) := by
  rw [round_eq, Int.floor_eq_iff, Int.cast_natCast]
  have hdiv : q + 1 = 3 * ((q + 1) / 3) + (q + 1) % 3 := (Nat.div_add_mod (q + 1) 3).symm
  have hmod : (q + 1) % 3 ≤ 2 := by omega
  have hr1 : (3 : ℝ) * (((q + 1) / 3 : ℕ) : ℝ) ≤ (q : ℝ) + 1 := by
    exact_mod_cast (by omega : 3 * ((q + 1) / 3) ≤ q + 1)
  have hr2 : (q : ℝ) ≤ (3 : ℝ) * (((q + 1) / 3 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (by omega : q ≤ 3 * ((q + 1) / 3) + 1)
  constructor <;> linarith

/-- Literal `round ((4 : ℝ) / 3)` formulation of the `q = 4`, `n = 4` counterexample comparing
Proposition 9 at `k = 2` against Eq. (5). -/
theorem counterexample_lower_bound_k_two_eq_five_round :
    (((4 - 2 * 4 / 3) * (2 * 4 / 3) ^ 2 * 4 ^ (4 - 2 - 1) : ℕ) : ℝ) ≠
      (round ((4 : ℝ) / 3) : ℝ) * ((4 : ℝ) - (round ((4 : ℝ) / 3) : ℝ)) ^ 2 *
        (4 : ℝ) ^ (4 - 3) := by
  rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, round_natCast_div_three, Int.cast_natCast,
    ← Nat.cast_sub (by omega)]
  exact_mod_cast counterexample_lower_bound_k_two_eq_five

/-- Literal `round ((q : ℝ) / 3)` formulation showing Proposition 9 at `k = 2` matches Eq. (5)
whenever `q % 3 ≠ 1`. -/
theorem proposition_lower_bound_k_two_eq_five_of_mod_three_ne_one_round {q n : ℕ}
    (hq : q % 3 ≠ 1) :
    (((q - 2 * q / 3) * (2 * q / 3) ^ 2 * q ^ (n - 2 - 1) : ℕ) : ℝ) =
      (round ((q : ℝ) / 3) : ℝ) * ((q : ℝ) - (round ((q : ℝ) / 3) : ℝ)) ^ 2 *
        (q : ℝ) ^ (n - 3) := by
  rw [round_natCast_div_three, Int.cast_natCast, ← Nat.cast_sub (by omega)]
  exact_mod_cast proposition_lower_bound_k_two_eq_five_of_mod_three_ne_one (n := n) hq

/-- Literal `round ((q : ℝ) / 3)` lower bound on $S_1^2(q, n)$ corresponding to Eq. (5) for all
`2 ≤ q` and `2 < n`. -/
theorem lower_bound_one_k_two_eq_five_round {q n : ℕ} (hq : 2 ≤ q) (hn : 2 < n) :
    (round ((q : ℝ) / 3) : ℝ) * ((q : ℝ) - (round ((q : ℝ) / 3) : ℝ)) ^ 2 *
        (q : ℝ) ^ (n - 3) ≤
      (maxOverlapFreeSize 1 2 q n : ℝ) := by
  rw [round_natCast_div_three, Int.cast_natCast, ← Nat.cast_sub (by omega)]
  exact_mod_cast lower_bound_one_k_two_eq_five hq hn

end Proposition9

/-! ### 3. Proposition 10: Lower bound when `k + 1` divides `q` -/

section Proposition10

/-- When `k + 1` divides `q` (`2 ≤ q`, `1 ≤ k`, `k < n`),
$\left(\frac{k}{k + 1}\right)^k \frac{q^n}{k + 1} \le S_1^k(q, n)$. -/
theorem proposition_lower_bound_of_dvd {q k n : ℕ} (hdvd : (k + 1) ∣ q)
    (hq : 2 ≤ q) (hk : 1 ≤ k) (hkn : k < n) :
    ((k : ℝ) / ((k : ℝ) + 1)) ^ k * ((q : ℝ) ^ n / ((k : ℝ) + 1)) ≤
      (maxOverlapFreeSize 1 k q n : ℝ) := by
  rcases hdvd with ⟨m, rfl⟩
  have hdiv : k * ((k + 1) * m) / (k + 1) = k * m := by
    rw [show k * ((k + 1) * m) = (k + 1) * (k * m) by ring,
      Nat.mul_div_right _ (by omega : 0 < k + 1)]
  have hsub : (k + 1) * m - k * m = m := by rw [Nat.add_mul, one_mul, Nat.add_sub_cancel_left]
  have hbound := proposition_lower_bound hq hk hkn; rw [hdiv, hsub] at hbound
  have hcast : ((m * (k * m) ^ k * ((k + 1) * m) ^ (n - k - 1) : ℕ) : ℝ) ≤
      (maxOverlapFreeSize 1 k ((k + 1) * m) n : ℝ) := Nat.cast_le.mpr hbound
  refine le_trans (le_of_eq ?_) hcast
  push_cast
  have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
  have hpow_split :
      (((k : ℝ) + 1) * (m : ℝ)) ^ n =
        (((k : ℝ) + 1) * (m : ℝ)) ^ (n - k - 1) * (((k : ℝ) + 1) * (m : ℝ)) ^ k *
          (((k : ℝ) + 1) * (m : ℝ)) := by
    rw [← pow_add, ← pow_succ, show n - k - 1 + k + 1 = n by omega]
  rw [hpow_split, mul_pow, mul_pow, div_pow]; field_simp [hk1_ne]; ring

/-- For every `1 ≤ k`, $e^{-1} \le \left(\frac{k}{k + 1}\right)^k$. -/
lemma inv_exp_one_le_div_add_one_pow {k : ℕ} (hk : 1 ≤ k) :
    (Real.exp 1)⁻¹ ≤ ((k : ℝ) / ((k : ℝ) + 1)) ^ k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hk1_ne : (k : ℝ) + 1 ≠ 0 := ne_of_gt hk1_pos
  have hexp_le : (((k : ℝ) + 1) / (k : ℝ)) ^ k ≤ Real.exp 1 := by
    calc (((k : ℝ) + 1) / (k : ℝ)) ^ k
        = (1 / (k : ℝ) + 1) ^ k := by congr 1; field_simp [hk_ne]; ring
      _ ≤ (Real.exp (1 / (k : ℝ))) ^ k :=
          pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp (1 / (k : ℝ))) k
      _ = Real.exp ((k : ℝ) * (1 / (k : ℝ))) := (Real.exp_nat_mul (1 / (k : ℝ)) k).symm
      _ = Real.exp 1 := by rw [mul_one_div_cancel hk_ne]
  rw [inv_eq_one_div, div_le_iff₀ (Real.exp_pos 1)]
  have hmul : (k : ℝ) / ((k : ℝ) + 1) * (((k : ℝ) + 1) / (k : ℝ)) = 1 := by
    field_simp [hk_ne, hk1_ne]
  calc 1 = ((k : ℝ) / ((k : ℝ) + 1)) ^ k * (((k : ℝ) + 1) / (k : ℝ)) ^ k := by
        rw [← mul_pow, hmul, one_pow]
    _ ≤ ((k : ℝ) / ((k : ℝ) + 1)) ^ k * Real.exp 1 :=
        mul_le_mul_of_nonneg_left hexp_le (by positivity)

/-- If `k + 1` divides `q` (`2 ≤ q`, `1 ≤ k`, `k < n`), then
$S_1^k(q, n) \ge \frac{q^n}{e n}$. -/
theorem proposition_lower_bound_exp_of_dvd {q k n : ℕ} (hdvd : (k + 1) ∣ q)
    (hq : 2 ≤ q) (hk : 1 ≤ k) (hkn : k < n) :
    (q : ℝ) ^ n / (Real.exp 1 * (n : ℝ)) ≤ (maxOverlapFreeSize 1 k q n : ℝ) := by
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hkn_real : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ n)
  calc (q : ℝ) ^ n / (Real.exp 1 * (n : ℝ))
      = (Real.exp 1)⁻¹ * ((q : ℝ) ^ n / (n : ℝ)) := by
        rw [inv_eq_one_div, div_mul_div_comm, one_mul]
    _ ≤ ((k : ℝ) / ((k : ℝ) + 1)) ^ k * ((q : ℝ) ^ n / ((k : ℝ) + 1)) :=
        mul_le_mul (inv_exp_one_le_div_add_one_pow hk)
          (div_le_div_of_nonneg_left (by positivity) hk1_pos hkn_real)
          (by positivity) (by positivity)
    _ ≤ (maxOverlapFreeSize 1 k q n : ℝ) := proposition_lower_bound_of_dvd hdvd hq hk hkn

private lemma pow_sub_pow_le_nat_mul_pow {a x q : ℝ} (m : ℕ)
    (hx : 0 ≤ x) (hxa : x ≤ a) (haq : a ≤ q) (hdiff : a - x ≤ 1) :
    a ^ m - x ^ m ≤ (m : ℝ) * q ^ (m - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have ha_nonneg : 0 ≤ a := hx.trans hxa
    have hq_nonneg : 0 ≤ q := ha_nonneg.trans haq
    have hid : a ^ (m + 1) - x ^ (m + 1) = (a - x) * a ^ m + x * (a ^ m - x ^ m) := by
      rw [pow_succ', pow_succ']; ring
    rw [hid]
    have h1 : (a - x) * a ^ m ≤ 1 * q ^ m :=
      mul_le_mul hdiff (pow_le_pow_left₀ ha_nonneg haq m) (pow_nonneg ha_nonneg m) zero_le_one
    have h2 : x * (a ^ m - x ^ m) ≤ q * ((m : ℝ) * q ^ (m - 1)) :=
      mul_le_mul (hxa.trans haq) ih (sub_nonneg.mpr (pow_le_pow_left₀ hx hxa m)) hq_nonneg
    have hqm : q * ((m : ℝ) * q ^ (m - 1)) = (m : ℝ) * q ^ m := by
      rcases m with _ | m
      · simp
      · rw [Nat.succ_sub_one, show q * (((m + 1 : ℕ) : ℝ) * q ^ m) =
            ((m + 1 : ℕ) : ℝ) * (q ^ m * q) by ring, ← pow_succ]
    calc (a - x) * a ^ m + x * (a ^ m - x ^ m)
        ≤ 1 * q ^ m + q * ((m : ℝ) * q ^ (m - 1)) := add_le_add h1 h2
      _ = ((m + 1 : ℕ) : ℝ) * q ^ ((m + 1) - 1) := by
        rw [Nat.succ_sub_one, hqm]; push_cast; ring

/-- Sharp quantitative large-`q` lower bound (`main.tex` lines 446--449): for all `2 ≤ q`, `1 ≤ k`,
and `k < n` (without assuming `(k + 1) ∣ q`),
$\frac{q^n}{e n} - q^{n - 1} \le S_1^k(q, n)$. -/
theorem proposition_lower_bound_exp_general_sharp {q k n : ℕ}
    (hq : 2 ≤ q) (hk : 1 ≤ k) (hkn : k < n) :
    (q : ℝ) ^ n / (Real.exp 1 * (n : ℝ)) - (q : ℝ) ^ (n - 1) ≤
      (maxOverlapFreeSize 1 k q n : ℝ) := by
  let x : ℕ := k * q / (k + 1)
  have hxq_lt : x < q := mul_div_add_one_lt hq hk
  let a : ℝ := (k : ℝ) * (q : ℝ) / ((k : ℝ) + 1)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hx_nonneg : (0 : ℝ) ≤ (x : ℝ) := Nat.cast_nonneg x
  have hxa : (x : ℝ) ≤ a := by
    rw [le_div_iff₀ hk1_pos]
    exact_mod_cast Nat.div_mul_le_self (k * q) (k + 1)
  have haq : a ≤ (q : ℝ) := by
    rw [div_le_iff₀ hk1_pos]; nlinarith
  have hdiff : a - (x : ℝ) ≤ 1 := by
    rw [sub_le_iff_le_add, div_le_iff₀ hk1_pos]
    have hdiv := Nat.div_add_mod (k * q) (k + 1)
    have hmod := Nat.mod_lt (k * q) (by omega : 0 < k + 1)
    have hlt : k * q < (x + 1) * (k + 1) := by dsimp [x]; nlinarith
    have hle : (k : ℝ) * (q : ℝ) ≤ ((x : ℝ) + 1) * ((k : ℝ) + 1) := by exact_mod_cast hlt.le
    linarith
  have hpow_diff : a ^ k - (x : ℝ) ^ k ≤ (k : ℝ) * (q : ℝ) ^ (k - 1) :=
    pow_sub_pow_le_nat_mul_pow k hx_nonneg hxa haq hdiff
  have hnat : ((q - x : ℕ) : ℝ) * (x : ℝ) ^ k * (q : ℝ) ^ (n - k - 1) ≤
      (maxOverlapFreeSize 1 k q n : ℝ) := by
    exact_mod_cast proposition_lower_bound hq hk hkn
  have hqx_ge : (q : ℝ) / ((k : ℝ) + 1) ≤ ((q - x : ℕ) : ℝ) := by
    rw [Nat.cast_sub hxq_lt.le]
    have hq_sub : (q : ℝ) - a = (q : ℝ) / ((k : ℝ) + 1) := by
      dsimp [a]; field_simp [hk1_pos.ne']; ring
    linarith
  have hmid : (q : ℝ) / ((k : ℝ) + 1) * (x : ℝ) ^ k * (q : ℝ) ^ (n - k - 1) ≤
      (maxOverlapFreeSize 1 k q n : ℝ) := by
    refine le_trans ?_ hnat
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hqx_ge (pow_nonneg hx_nonneg k))
      (pow_nonneg hq_pos.le (n - k - 1))
  have hmain_term : (q : ℝ) ^ n / (Real.exp 1 * (n : ℝ)) ≤
      (q : ℝ) / ((k : ℝ) + 1) * a ^ k * (q : ℝ) ^ (n - k - 1) := by
    have hkn_real : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ n)
    have hpow_split : (q : ℝ) ^ n = (q : ℝ) ^ (n - k - 1) * (q : ℝ) ^ k * (q : ℝ) := by
      rw [← pow_add, ← pow_succ, show n - k - 1 + k + 1 = n by omega]
    calc (q : ℝ) ^ n / (Real.exp 1 * (n : ℝ))
        = (Real.exp 1)⁻¹ * ((q : ℝ) ^ n / (n : ℝ)) := by
          rw [inv_eq_one_div, div_mul_div_comm, one_mul]
      _ ≤ ((k : ℝ) / ((k : ℝ) + 1)) ^ k * ((q : ℝ) ^ n / ((k : ℝ) + 1)) :=
          mul_le_mul (inv_exp_one_le_div_add_one_pow hk)
            (div_le_div_of_nonneg_left (by positivity) hk1_pos hkn_real)
            (by positivity) (by positivity)
      _ = (q : ℝ) / ((k : ℝ) + 1) * a ^ k * (q : ℝ) ^ (n - k - 1) := by
          dsimp [a]; rw [hpow_split, div_pow, div_pow, mul_pow]; field_simp [hk1_pos.ne']
  have herr_term : (q : ℝ) / ((k : ℝ) + 1) * (a ^ k - (x : ℝ) ^ k) * (q : ℝ) ^ (n - k - 1) ≤
      (q : ℝ) ^ (n - 1) := by
    have hpow_n1 : (q : ℝ) * (q : ℝ) ^ (k - 1) * (q : ℝ) ^ (n - k - 1) = (q : ℝ) ^ (n - 1) := by
      rw [mul_assoc, ← pow_add, ← pow_succ', show k - 1 + (n - k - 1) + 1 = n - 1 by omega]
    have hkk1 : (k : ℝ) / ((k : ℝ) + 1) ≤ 1 := by rw [div_le_one hk1_pos]; linarith
    calc (q : ℝ) / ((k : ℝ) + 1) * (a ^ k - (x : ℝ) ^ k) * (q : ℝ) ^ (n - k - 1)
        ≤ (q : ℝ) / ((k : ℝ) + 1) * ((k : ℝ) * (q : ℝ) ^ (k - 1)) * (q : ℝ) ^ (n - k - 1) := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpow_diff (by positivity))
            (pow_nonneg hq_pos.le (n - k - 1))
      _ = ((k : ℝ) / ((k : ℝ) + 1)) *
            ((q : ℝ) * (q : ℝ) ^ (k - 1) * (q : ℝ) ^ (n - k - 1)) := by ring
      _ = ((k : ℝ) / ((k : ℝ) + 1)) * (q : ℝ) ^ (n - 1) := by rw [hpow_n1]
      _ ≤ 1 * (q : ℝ) ^ (n - 1) := mul_le_mul_of_nonneg_right hkk1 (by positivity)
      _ = (q : ℝ) ^ (n - 1) := one_mul _
  linarith

/-- Large-`q` asymptotic lower bound (`main.tex` lines 446--449): for all `2 ≤ q`, `1 ≤ k`, and
`k < n`, $S_1^k(q, n) \ge \frac{q^n}{e n} - k q^{n - 1}$. -/
theorem proposition_lower_bound_exp_general {q k n : ℕ}
    (hq : 2 ≤ q) (hk : 1 ≤ k) (hkn : k < n) :
    (q : ℝ) ^ n / (Real.exp 1 * (n : ℝ)) - (k : ℝ) * (q : ℝ) ^ (n - 1) ≤
      (maxOverlapFreeSize 1 k q n : ℝ) := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hle : (q : ℝ) ^ (n - 1) ≤ (k : ℝ) * (q : ℝ) ^ (n - 1) := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hk1 (pow_nonneg (Nat.cast_nonneg q) _)
  linarith [proposition_lower_bound_exp_general_sharp hq hk hkn]

end Proposition10

/-! ### 4. Proposition 11: Combinatorial lower bounds for `k ∈ {n - 2, n - 3}` -/

section Proposition11
variable {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}

/-- Exact cardinality of the Fimmel--Stanovnik non-overlapping code `fimmelCode (k + 1) F` of
length `k + 1`: $|C| = \sum_{i = 1}^k |L_i| |R_{k + 1 - i}|$. -/
theorem card_fimmelCode (F : LRFamily α k) :
    (fimmelCode (k + 1) F).card =
      ∑ i ∈ Finset.Icc 1 k, (F.L i).card * (F.R (k + 1 - i)).card := by
  rw [fimmelCode_def, Finset.card_biUnion]
  · refine Finset.sum_congr rfl (fun i hi ↦ ?_)
    rw [Finset.mem_Icc] at hi
    exact card_wordSetMul_of_length (fun _ hu ↦ F.length_of_mem_L hi.1 hi.2 hu)
  · intro i₁ hi₁ i₂ hi₂ hne
    rw [Finset.mem_coe, Finset.mem_Icc] at hi₁ hi₂
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    rcases mem_wordSetMul.mp hw₁ with ⟨l₁, hl₁, r₁, hr₁, rfl⟩
    rcases mem_wordSetMul.mp hw₂ with ⟨l₂, hl₂, r₂, hr₂, heq⟩
    exact hne (F.unique_split hi₁.1 hi₁.2 (by omega) (by omega)
      hi₂.1 hi₂.2 (by omega) (by omega) hl₁ hr₁ hl₂ hr₂ heq.symm).1

/-- For `n = k + 1`, `oneKCode (k + 1) k F` coincides with `fimmelCode (k + 1) F`. -/
lemma oneKCode_succ_eq_fimmelCode (F : LRFamily α k) :
    oneKCode (k + 1) k F = fimmelCode (k + 1) F := by
  rw [oneKCode_def, fimmelCode_def, Finset.Icc_self, Finset.singleton_biUnion,
    Nat.add_sub_cancel_left]
  refine Finset.biUnion_congr rfl (fun j _ ↦ ?_)
  have huniv : (Finset.univ : Finset (Composition (k + 1 - (k + 1)))) =
      {Composition.ones (k + 1 - (k + 1))} := by
    ext c; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Composition.ext ((c.blocks_eq_nil.mpr (Nat.sub_self (k + 1))).trans
      ((Composition.ones (k + 1 - (k + 1))).blocks_eq_nil.mpr (Nat.sub_self (k + 1))).symm)
  rw [huniv, Finset.singleton_biUnion]
  have hlen : (Composition.ones (k + 1 - (k + 1))).length = 0 := by simp [Composition.ones_length]
  rw [hlen, Finset.Icc_self, Finset.singleton_biUnion]
  simp [oneKTerm_def, oneKBlockList_def]

/-- For `1 ≤ k`, `(F.L 1).card + (F.R 1).card = Fintype.card α`. -/
lemma LRFamily.card_L_one_add_card_R_one (F : LRFamily α k) (hk : 1 ≤ k) :
    (F.L 1).card + (F.R 1).card = Fintype.card α := by
  rw [← Finset.card_union_of_disjoint (F.disjoint_L_R 1 le_rfl hk), F.union_one hk,
    List.card_wordsOfLength, pow_one]

/-- For `2 ≤ k`, `(F.L 2).card + (F.R 2).card = (F.L 1).card * (F.R 1).card`. -/
lemma LRFamily.card_L_two_add_card_R_two (F : LRFamily α k) (hk : 2 ≤ k) :
    (F.L 2).card + (F.R 2).card = (F.L 1).card * (F.R 1).card := by
  rw [← Finset.card_union_of_disjoint (F.disjoint_L_R 2 (by omega) hk), F.union_succ 2 le_rfl hk]
  change ((Finset.Icc 1 1).biUnion (fun j ↦ wordSetMul (F.L j) (F.R (2 - j)))).card = _
  rw [Finset.Icc_self, Finset.singleton_biUnion]
  exact card_wordSetMul_of_length (fun _ hu ↦ F.length_of_mem_L le_rfl (by omega) hu)

private lemma sum_composition_zero_oneK (F : LRFamily α k) (A B : ℕ) :
    (∑ c : Composition 0,
      ∑ i ∈ Finset.Icc 0 c.length,
        (((c.blocks.take i).map (fun a ↦ (F.L a).card)).prod * A * B *
          ((c.blocks.drop i).map (fun a ↦ (F.R a).card)).prod)) = A * B := by
  have huniv : (Finset.univ : Finset (Composition 0)) = {Composition.ones 0} := by
    ext c; simp [composition_zero_eq_ones c]
  rw [huniv, Finset.sum_singleton]; simp

private lemma sum_composition_one_oneK (F : LRFamily α k) (hk : 1 ≤ k) (A B : ℕ) :
    (∑ c : Composition 1,
      ∑ i ∈ Finset.Icc 0 c.length,
        (((c.blocks.take i).map (fun a ↦ (F.L a).card)).prod * A * B *
          ((c.blocks.drop i).map (fun a ↦ (F.R a).card)).prod)) =
      Fintype.card α * (A * B) := by
  have huniv : (Finset.univ : Finset (Composition 1)) = {Composition.ones 1} := by
    ext c; simp [composition_one_eq_ones c]
  rw [huniv, Finset.sum_singleton, Composition.ones_length,
    Finset.sum_Icc_succ_top (Nat.zero_le 1), Finset.Icc_self, Finset.sum_singleton]
  change (([1].take 0).map (fun a ↦ (F.L a).card)).prod * A * B *
      (([1].drop 0).map (fun a ↦ (F.R a).card)).prod +
    (([1].take 1).map (fun a ↦ (F.L a).card)).prod * A * B *
      (([1].drop 1).map (fun a ↦ (F.R a).card)).prod = _
  simp only [List.take, List.drop, List.map, List.prod_cons, List.prod_nil, mul_one, one_mul]
  rw [← F.card_L_one_add_card_R_one hk]; ring

private lemma composition_two_eq_ones_or_single (c : Composition 2) :
    c = Composition.ones 2 ∨ c = Composition.single 2 (by decide) := by
  have h1 : 1 ≤ c.length := c.length_pos_of_pos (by decide)
  have h2 : c.length ≤ 2 := c.length_le
  rcases (by omega : c.length = 2 ∨ c.length = 1) with hlen2 | hlen1
  · exact Or.inl (c.eq_ones_iff_length.mpr hlen2)
  · exact Or.inr ((c.eq_single_iff_length (by decide)).mpr hlen1)

private lemma sum_composition_two_oneK (F : LRFamily α k) (hk : 2 ≤ k) (A B : ℕ) :
    (∑ c : Composition 2,
      ∑ i ∈ Finset.Icc 0 c.length,
        (((c.blocks.take i).map (fun a ↦ (F.L a).card)).prod * A * B *
          ((c.blocks.drop i).map (fun a ↦ (F.R a).card)).prod)) =
      Fintype.card α ^ 2 * (A * B) := by
  let c₁ := Composition.ones 2
  let c₂ := Composition.single 2 (by decide)
  have hne : c₁ ≠ c₂ := by intro h; have := congrArg Composition.length h; simp [c₁, c₂] at this
  have huniv : (Finset.univ : Finset (Composition 2)) = {c₁, c₂} := by
    ext c; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact composition_two_eq_ones_or_single c
  rw [huniv, Finset.sum_insert (by simp [hne]), Finset.sum_singleton]
  change (∑ i ∈ Finset.Icc 0 2,
      ((([1, 1].take i).map (fun a ↦ (F.L a).card)).prod * A * B *
        (([1, 1].drop i).map (fun a ↦ (F.R a).card)).prod)) +
    (∑ i ∈ Finset.Icc 0 1,
      ((([2].take i).map (fun a ↦ (F.L a).card)).prod * A * B *
        (([2].drop i).map (fun a ↦ (F.R a).card)).prod)) = _
  simp only [Finset.sum_Icc_succ_top (Nat.zero_le 2), Finset.sum_Icc_succ_top (Nat.zero_le 1),
    Finset.Icc_self, Finset.sum_singleton, List.take, List.drop, List.map, List.prod_cons,
    List.prod_nil, mul_one, one_mul]
  have h1 := F.card_L_one_add_card_R_one (by omega)
  have h2 := F.card_L_two_add_card_R_two hk
  calc (A * B * ((F.R 1).card * (F.R 1).card) + (F.L 1).card * A * B * (F.R 1).card +
          (F.L 1).card * (F.L 1).card * A * B) +
        (A * B * (F.R 2).card + (F.L 2).card * A * B)
      = ((F.L 1).card ^ 2 + (F.L 1).card * (F.R 1).card + (F.R 1).card ^ 2 +
          ((F.L 2).card + (F.R 2).card)) * (A * B) := by ring
    _ = ((F.L 1).card + (F.R 1).card) ^ 2 * (A * B) := by rw [h2]; ring
    _ = Fintype.card α ^ 2 * (A * B) := by rw [h1]

/-- Exact cardinality expansion of `oneKCode (k + 2) k F` for `1 ≤ k` in terms of
`(fimmelCode (k + 1) F).card`:
$|D_1| = q |C| + \sum_{i = 2}^k |L_i| |R_{k + 2 - i}|$. -/
theorem card_oneKCode_add_two (hk : 1 ≤ k) (F : LRFamily α k) :
    (oneKCode (k + 2) k F).card =
      Fintype.card α * (fimmelCode (k + 1) F).card +
        ∑ i ∈ Finset.Icc 2 k, (F.L i).card * (F.R (k + 2 - i)).card := by
  rw [card_oneKCode (by omega) F,
    show k + 2 = (k + 1) + 1 by omega, Finset.sum_Icc_succ_top (Nat.le_succ (k + 1)),
    Finset.Icc_self, Finset.sum_singleton]
  have hs1 : (k + 1 + 1) - (k + 1) = 1 := by omega
  have hs1' : k + 1 - k = 1 := by omega
  have hs2 : (k + 1 + 1) - (k + 1 + 1) = 0 := by omega
  have hs2' : (k + 1 + 1) - k = 2 := by omega
  rw [hs1, hs1', hs2, hs2']
  simp_rw [sum_composition_one_oneK F hk, sum_composition_zero_oneK F]
  rw [← Finset.mul_sum, card_fimmelCode]

/-- Exact cardinality expansion of `oneKCode (k + 3) k F` for `2 ≤ k` in terms of
`(fimmelCode (k + 1) F).card`:
$|D_2| = q^2 |C| + q \sum_{i = 2}^k |L_i| |R_{k + 2 - i}| +
  \sum_{i = 3}^k |L_i| |R_{k + 3 - i}|$. -/
theorem card_oneKCode_add_three (hk : 2 ≤ k) (F : LRFamily α k) :
    (oneKCode (k + 3) k F).card =
      Fintype.card α ^ 2 * (fimmelCode (k + 1) F).card +
        Fintype.card α * (∑ i ∈ Finset.Icc 2 k, (F.L i).card * (F.R (k + 2 - i)).card) +
        ∑ i ∈ Finset.Icc 3 k, (F.L i).card * (F.R (k + 3 - i)).card := by
  rw [card_oneKCode (by omega) F, show k + 3 = (k + 1 + 1) + 1 by omega,
    Finset.sum_Icc_succ_top (by omega : k + 1 ≤ (k + 1 + 1) + 1),
    Finset.sum_Icc_succ_top (Nat.le_succ (k + 1)), Finset.Icc_self, Finset.sum_singleton]
  have hs1 : (k + 1 + 1 + 1) - (k + 1) = 2 := by omega
  have hs1' : k + 1 - k = 1 := by omega
  have hs2 : (k + 1 + 1 + 1) - (k + 1 + 1) = 1 := by omega
  have hs2' : (k + 1 + 1) - k = 2 := by omega
  have hs3 : (k + 1 + 1 + 1) - (k + 1 + 1 + 1) = 0 := by omega
  have hs3' : (k + 1 + 1 + 1) - k = 3 := by omega
  rw [hs1, hs1', hs2, hs2', hs3, hs3']
  simp_rw [sum_composition_two_oneK F hk, sum_composition_one_oneK F (by omega),
    sum_composition_zero_oneK F]
  rw [← Finset.mul_sum, ← Finset.mul_sum, card_fimmelCode]

/-- For `2 ≤ q` and `1 ≤ k`, there exists a Fimmel--Stanovnik partition family
`F : LRFamily (Fin q) k` whose non-overlapping code `fimmelCode (k + 1) F` attains the maximum size
`maxOverlapFreeSize 1 k q (k + 1)`. -/
lemma exists_lrFamily_card_fimmelCode_eq_maxOverlapFreeSize {q k : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) :
    ∃ F : LRFamily (Fin q) k,
      (fimmelCode (k + 1) F).card = maxOverlapFreeSize 1 k q (k + 1) := by
  obtain ⟨C, hC, hcard⟩ :=
    exists_isOverlapFreeCode_card_eq_maxOverlapFreeSize (α := Fin q) (k + 1) 1 k
      (Fintype.card_fin q)
  have hmax : IsMaximalOverlapFreeCode (k + 1) 1 k C :=
    isMaximalOverlapFreeCode_of_card_eq_maxOverlapFreeSize hC (by rwa [Fintype.card_fin])
  obtain ⟨F, rfl⟩ :=
    exists_lrFamily_oneKCode_of_isMaximalOverlapFreeCode
      (by rw [Fintype.card_fin]; exact hq) (by omega) hk (by omega) (by omega) hmax
  rw [oneKCode_succ_eq_fimmelCode] at hcard; exact ⟨F, hcard⟩

/-- Combinatorial lower bound for `(1, n - 2)`-overlap-free codes: for `2 ≤ q` and `4 ≤ n`,
$q \cdot S_1^{n - 2}(q, n - 1) \le S_1^{n - 2}(q, n)$. -/
theorem proposition_lower_combinatorial_sub_two {q n : ℕ} (hq : 2 ≤ q) (hn : 4 ≤ n) :
    q * maxOverlapFreeSize 1 (n - 2) q (n - 1) ≤ maxOverlapFreeSize 1 (n - 2) q n := by
  set k := n - 2
  obtain ⟨F, hF⟩ := exists_lrFamily_card_fimmelCode_eq_maxOverlapFreeSize (k := k) hq (by omega)
  have h1 : k + 1 = n - 1 := by omega
  have h2 : k + 2 = n := by omega
  have hcard := card_oneKCode_add_two (by omega) F
  rw [Fintype.card_fin, hF, h1, h2] at hcard
  have hle : (oneKCode n k F).card ≤ maxOverlapFreeSize 1 k q n :=
    card_le_maxOverlapFreeSize (Fintype.card_fin q) (h2 ▸ isOverlapFreeCode_oneKCode (by omega) F)
  omega

/-- Combinatorial lower bound for `(1, n - 3)`-overlap-free codes: for `2 ≤ q` and `6 ≤ n`,
$q^2 \cdot S_1^{n - 3}(q, n - 2) \le S_1^{n - 3}(q, n)$. -/
theorem proposition_lower_combinatorial_sub_three {q n : ℕ} (hq : 2 ≤ q) (hn : 6 ≤ n) :
    q ^ 2 * maxOverlapFreeSize 1 (n - 3) q (n - 2) ≤ maxOverlapFreeSize 1 (n - 3) q n := by
  set k := n - 3
  obtain ⟨F, hF⟩ := exists_lrFamily_card_fimmelCode_eq_maxOverlapFreeSize (k := k) hq (by omega)
  have h1 : k + 1 = n - 2 := by omega
  have h3 : k + 3 = n := by omega
  have hcard := card_oneKCode_add_three (by omega) F
  rw [Fintype.card_fin, hF, h1, h3] at hcard
  have hle : (oneKCode n k F).card ≤ maxOverlapFreeSize 1 k q n :=
    card_le_maxOverlapFreeSize (Fintype.card_fin q) (h3 ▸ isOverlapFreeCode_oneKCode (by omega) F)
  omega

/-- Combined combinatorial lower bounds for `(1, n - 2)`- and `(1, n - 3)`-overlap-free codes:
for `2 ≤ q`, $S_1^{n - 2}(q, n) \ge q S_1^{n - 2}(q, n - 1)$ for all `n ≥ 4`, and
$S_1^{n - 3}(q, n) \ge q^2 S_1^{n - 3}(q, n - 2)$ for all `n ≥ 6`. -/
theorem proposition_lower_combinatorial {q : ℕ} (hq : 2 ≤ q) :
    (∀ n, 4 ≤ n →
      q * maxOverlapFreeSize 1 (n - 2) q (n - 1) ≤ maxOverlapFreeSize 1 (n - 2) q n) ∧
    (∀ n, 6 ≤ n →
      q ^ 2 * maxOverlapFreeSize 1 (n - 3) q (n - 2) ≤ maxOverlapFreeSize 1 (n - 3) q n) :=
  ⟨fun _ hn ↦ proposition_lower_combinatorial_sub_two hq hn,
    fun _ hn ↦ proposition_lower_combinatorial_sub_three hq hn⟩

/-- Strict inequality in Table 1 for `q = 2` and `n = 5`:
$2 \cdot S_1^3(2, 4) < S_1^3(2, 5)$ (in fact $S_1^3(2, 4) \le 1$ and $3 \le S_1^3(2, 5)$). -/
theorem strict_ineq_table1_q2_n5 :
    2 * maxOverlapFreeSize 1 3 2 4 < maxOverlapFreeSize 1 3 2 5 := by
  have hno : ∀ u ∈ List.wordsOfLength (Fin 2) 4, ∀ v ∈ List.wordsOfLength (Fin 2) 4,
      u ≠ v → ¬ IsOverlapFreeCode 4 1 3 {u, v} := by decide
  have hle : maxOverlapFreeSize 1 3 2 4 ≤ 1 := by
    obtain ⟨C, hC, hcard⟩ :=
      exists_isOverlapFreeCode_card_eq_maxOverlapFreeSize (α := Fin 2) 4 1 3
        (Fintype.card_fin 2)
    rw [← hcard]; by_contra hgt; push Not at hgt
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hgt
    exact hno u (List.mem_wordsOfLength.mpr (hC.1 u hu)) v
      (List.mem_wordsOfLength.mpr (hC.1 v hv)) huv
      (hC.mono_subset (Finset.insert_subset_iff.mpr ⟨hu, Finset.singleton_subset_iff.mpr hv⟩))
  let C : Finset (List (Fin 2)) := {[0, 0, 0, 1, 1], [0, 0, 1, 0, 1], [0, 0, 1, 1, 1]}
  have hC : IsOverlapFreeCode 5 1 3 C := by decide
  have hC_card : C.card = 3 := by decide
  have hge : 3 ≤ maxOverlapFreeSize 1 3 2 5 :=
    hC_card ▸ card_le_maxOverlapFreeSize (Fintype.card_fin 2) hC
  omega

end Proposition11

/-! ### 5. Corollary 2: Lower bounds on `(t₁, t₂)`-overlap-free code sizes -/

section Corollary2

/-- By suffix padding via `t1t2Code`, for `1 ≤ t₁ ≤ t₂ < n`,
$q^{t_1 - 1} S_1^k(q, n - t_1 + 1) \le S_{t_1}^{t_2}(q, n)$ where
`k = if t₁ + t₂ ≤ n then t₂ else n - t₁`. -/
theorem maxOverlapFreeSize_ge_pow_mul_one_k {t₁ t₂ q n : ℕ}
    (ht₁ : 1 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂ : t₂ < n) :
    q ^ (t₁ - 1) *
        maxOverlapFreeSize 1 (if t₁ + t₂ ≤ n then t₂ else n - t₁) q (n - t₁ + 1) ≤
      maxOverlapFreeSize t₁ t₂ q n := by
  set k := if t₁ + t₂ ≤ n then t₂ else n - t₁
  obtain ⟨X, hX, hcard⟩ :=
    exists_isOverlapFreeCode_card_eq_maxOverlapFreeSize (α := Fin q) (n - t₁ + 1) 1 k
      (Fintype.card_fin q)
  have hcode : IsOverlapFreeCode n t₁ t₂ (t1t2Code (Fin q) t₁ X) :=
    isOverlapFreeCode_t1t2Code ht₁ ht₁₂ ht₂ hX
  have hcard_t1t2 : (t1t2Code (Fin q) t₁ X).card = q ^ (t₁ - 1) * X.card := by
    rw [card_t1t2Code hX.1, Fintype.card_fin, Nat.mul_comm]
  rw [← hcard, ← hcard_t1t2]
  exact card_le_maxOverlapFreeSize (Fintype.card_fin q) hcode

/-- Lower bound on $S_{t_1}^{t_2}(q, n)$ from suffix padding of `(1, k)`-overlap-free codes: for
`2 ≤ q` and `1 ≤ t₁ ≤ t₂ < n`, with `k = if t₁ + t₂ ≤ n then t₂ else n - t₁`,
$q^{n - k - 1} \left(q - \left\lfloor \frac{k q}{k + 1} \right\rfloor\right)
  \left\lfloor \frac{k q}{k + 1} \right\rfloor^k \le S_{t_1}^{t_2}(q, n)$. -/
theorem corollary_lower_bound_t1_t2 {t₁ t₂ q n : ℕ}
    (hq : 2 ≤ q) (ht₁ : 1 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂ : t₂ < n) :
    let k := if t₁ + t₂ ≤ n then t₂ else n - t₁
    q ^ (n - k - 1) * (q - k * q / (k + 1)) * (k * q / (k + 1)) ^ k ≤
      maxOverlapFreeSize t₁ t₂ q n := by
  dsimp only
  set k := if t₁ + t₂ ≤ n then t₂ else n - t₁
  have hk1 : 1 ≤ k := by dsimp [k]; split_ifs <;> omega
  have hkn : k < n - t₁ + 1 := by dsimp [k]; split_ifs <;> omega
  have hstep1 := maxOverlapFreeSize_ge_pow_mul_one_k (q := q) ht₁ ht₁₂ ht₂
  have hstep2 := proposition_lower_bound (q := q) (k := k) (n := n - t₁ + 1) hq hk1 hkn
  calc q ^ (n - k - 1) * (q - k * q / (k + 1)) * (k * q / (k + 1)) ^ k
      = q ^ (t₁ - 1) *
          ((q - k * q / (k + 1)) * (k * q / (k + 1)) ^ k * q ^ (n - t₁ + 1 - k - 1)) := by
        rw [show q ^ (n - k - 1) * (q - k * q / (k + 1)) * (k * q / (k + 1)) ^ k =
          (q - k * q / (k + 1)) * (k * q / (k + 1)) ^ k * q ^ (n - k - 1) by ring,
          show q ^ (t₁ - 1) *
            ((q - k * q / (k + 1)) * (k * q / (k + 1)) ^ k * q ^ (n - t₁ + 1 - k - 1)) =
          (q - k * q / (k + 1)) * (k * q / (k + 1)) ^ k *
            (q ^ (t₁ - 1) * q ^ (n - t₁ + 1 - k - 1)) by ring,
          ← pow_add, show t₁ - 1 + (n - t₁ + 1 - k - 1) = n - k - 1 by omega]
    _ ≤ q ^ (t₁ - 1) * maxOverlapFreeSize 1 k q (n - t₁ + 1) :=
        Nat.mul_le_mul_left (q ^ (t₁ - 1)) hstep2
    _ ≤ maxOverlapFreeSize t₁ t₂ q n := hstep1

/-- Direct `t₂`-indexed lower bound on $S_{t_1}^{t_2}(q, n)$: for `2 ≤ q` and `1 ≤ t₁ ≤ t₂ < n`,
$q^{n - t_2 - 1} \left(q - \left\lfloor \frac{t_2 q}{t_2 + 1} \right\rfloor\right)
  \left\lfloor \frac{t_2 q}{t_2 + 1} \right\rfloor^{t_2} \le S_{t_1}^{t_2}(q, n)$. -/
theorem corollary_lower_bound_t1_t2_literal {t₁ t₂ q n : ℕ}
    (hq : 2 ≤ q) (ht₁ : 1 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂ : t₂ < n) :
    q ^ (n - t₂ - 1) * (q - t₂ * q / (t₂ + 1)) * (t₂ * q / (t₂ + 1)) ^ t₂ ≤
      maxOverlapFreeSize t₁ t₂ q n := by
  calc q ^ (n - t₂ - 1) * (q - t₂ * q / (t₂ + 1)) * (t₂ * q / (t₂ + 1)) ^ t₂
      = (q - t₂ * q / (t₂ + 1)) * (t₂ * q / (t₂ + 1)) ^ t₂ * q ^ (n - t₂ - 1) := by ring
    _ ≤ maxOverlapFreeSize 1 t₂ q n := proposition_lower_bound hq (ht₁.trans ht₁₂) ht₂
    _ ≤ maxOverlapFreeSize t₁ t₂ q n := maxOverlapFreeSize_anti_interval ht₁ le_rfl q n

/-- When `(t₂ + 1) ∣ q` (`2 ≤ q`, `1 ≤ t₁ ≤ t₂ < n`),
$\left(\frac{t_2}{t_2 + 1}\right)^{t_2} \frac{q^n}{t_2 + 1} \le S_{t_1}^{t_2}(q, n)$. -/
theorem lower_bound_t1_t2_of_dvd {t₁ t₂ q n : ℕ} (hdvd : (t₂ + 1) ∣ q)
    (hq : 2 ≤ q) (ht₁ : 1 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂ : t₂ < n) :
    ((t₂ : ℝ) / ((t₂ : ℝ) + 1)) ^ t₂ * ((q : ℝ) ^ n / ((t₂ : ℝ) + 1)) ≤
      (maxOverlapFreeSize t₁ t₂ q n : ℝ) :=
  (proposition_lower_bound_of_dvd hdvd hq (ht₁.trans ht₁₂) ht₂).trans
    (Nat.cast_le.mpr (maxOverlapFreeSize_anti_interval ht₁ le_rfl q n))

/-- When `t₁ + t₂ ≤ n` and `(t₂ + 1) ∣ q` (`2 ≤ q`, `1 ≤ t₁ ≤ t₂`),
$e^{-1} \frac{q^n}{t_2 + 1} \le S_{t_1}^{t_2}(q, n)$. -/
theorem lower_bound_t1_t2_exp_of_dvd {t₁ t₂ q n : ℕ} (hdvd : (t₂ + 1) ∣ q)
    (hq : 2 ≤ q) (ht₁ : 1 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ht_sum : t₁ + t₂ ≤ n) :
    (Real.exp 1)⁻¹ * ((q : ℝ) ^ n / ((t₂ : ℝ) + 1)) ≤
      (maxOverlapFreeSize t₁ t₂ q n : ℝ) := by
  have ht₂_lt : t₂ < n := by omega
  calc (Real.exp 1)⁻¹ * ((q : ℝ) ^ n / ((t₂ : ℝ) + 1))
      ≤ ((t₂ : ℝ) / ((t₂ : ℝ) + 1)) ^ t₂ * ((q : ℝ) ^ n / ((t₂ : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_right (inv_exp_one_le_div_add_one_pow (ht₁.trans ht₁₂))
          (by positivity)
    _ ≤ (maxOverlapFreeSize t₁ t₂ q n : ℝ) :=
        lower_bound_t1_t2_of_dvd hdvd hq ht₁ ht₁₂ ht₂_lt

/-- Small-`q` lower bound on $S_{t_1}^{t_2}(q, n)$: for `2 ≤ q` and `1 ≤ t₁ ≤ t₂ < n`,
$q^{n - t_2 - 1} (q - 1)^{t_2} \le S_{t_1}^{t_2}(q, n)$. -/
theorem lower_bound_t1_t2_small_q {t₁ t₂ q n : ℕ}
    (hq : 2 ≤ q) (ht₁ : 1 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂ : t₂ < n) :
    q ^ (n - t₂ - 1) * (q - 1) ^ t₂ ≤ maxOverlapFreeSize t₁ t₂ q n := by
  rw [Nat.mul_comm]
  exact (lower_bound_one_k_small_q hq (ht₁.trans ht₁₂) ht₂).trans
    (maxOverlapFreeSize_anti_interval ht₁ le_rfl q n)

/-- Real-valued small-`q` lower bound on $S_{t_1}^{t_2}(q, n)$: for `2 ≤ q`, `1 ≤ t₁ ≤ t₂ < n`,
and `q < t₂ + 1`,
$\left(\frac{q - 1}{q}\right)^{t_2} \frac{q^n}{t_2 + 1} \le S_{t_1}^{t_2}(q, n)$. -/
theorem lower_bound_t1_t2_small_q_real {t₁ t₂ q n : ℕ}
    (hq : 2 ≤ q) (ht₁ : 1 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂ : t₂ < n) (hqt₂ : q < t₂ + 1) :
    (((q : ℝ) - 1) / (q : ℝ)) ^ t₂ * ((q : ℝ) ^ n / ((t₂ : ℝ) + 1)) ≤
      (maxOverlapFreeSize t₁ t₂ q n : ℝ) := by
  have hnat : ((q ^ (n - t₂ - 1) * (q - 1) ^ t₂ : ℕ) : ℝ) ≤
      (maxOverlapFreeSize t₁ t₂ q n : ℝ) :=
    Nat.cast_le.mpr (lower_bound_t1_t2_small_q hq ht₁ ht₁₂ ht₂)
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_sub (by omega), Nat.cast_one] at hnat
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt hq_pos
  have hqt_real : (q : ℝ) ≤ (t₂ : ℝ) + 1 := by exact_mod_cast (by omega : q ≤ t₂ + 1)
  have hpow_split : (q : ℝ) ^ n = (q : ℝ) ^ (n - t₂ - 1) * (q : ℝ) ^ t₂ * (q : ℝ) := by
    rw [← pow_add, ← pow_succ, show n - t₂ - 1 + t₂ + 1 = n by omega]
  calc (((q : ℝ) - 1) / (q : ℝ)) ^ t₂ * ((q : ℝ) ^ n / ((t₂ : ℝ) + 1))
      ≤ (((q : ℝ) - 1) / (q : ℝ)) ^ t₂ * ((q : ℝ) ^ n / (q : ℝ)) := by
        refine mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left (by positivity) hq_pos hqt_real) ?_
        exact pow_nonneg (div_nonneg (by linarith) (le_of_lt hq_pos)) t₂
    _ = (q : ℝ) ^ (n - t₂ - 1) * ((q : ℝ) - 1) ^ t₂ := by
        rw [div_pow, hpow_split]; field_simp [hq_ne]
    _ ≤ (maxOverlapFreeSize t₁ t₂ q n : ℝ) := hnat

/-- Large-`q` asymptotic lower bound for `(t₁, t₂)`-overlap-free codes: for `2 ≤ q`, `1 ≤ t₁ ≤ t₂`,
and `t₁ + t₂ ≤ n`, $\frac{q^n}{e n} - q^{n - 1} \le S_{t_1}^{t_2}(q, n)$. -/
theorem lower_bound_t1_t2_exp_general {t₁ t₂ q n : ℕ}
    (hq : 2 ≤ q) (ht₁ : 1 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ht_sum : t₁ + t₂ ≤ n) :
    (q : ℝ) ^ n / (Real.exp 1 * (n : ℝ)) - (q : ℝ) ^ (n - 1) ≤
      (maxOverlapFreeSize t₁ t₂ q n : ℝ) :=
  (proposition_lower_bound_exp_general_sharp hq (ht₁.trans ht₁₂) (by omega)).trans
    (Nat.cast_le.mpr (maxOverlapFreeSize_anti_interval ht₁ le_rfl q n))

end Corollary2

/-! ### 6. Left-empty partition family and Proposition 12 (simultaneous overlap-free codes) -/

section Proposition12

private lemma wordSetMul_wordSetPow_comm {α : Type*} [DecidableEq α]
    (L : Finset (List α)) (m : ℕ) :
    wordSetMul L (wordSetPow L m) = wordSetPow L (m + 1) := by
  induction m with
  | zero => rw [wordSetPow_zero, wordSetMul_singleton_nil, wordSetPow_one]
  | succ m ih => rw [wordSetPow_succ, ← wordSetMul_assoc, ih, ← wordSetPow_succ]

/-- The explicit left-empty Fimmel--Stanovnik partition family `LRFamily (Fin q) k` for
`1 ≤ x < q`, where `L 1 = finFirstWords q x` has size `x`, `R 1 = finRestWords q x` has size
`q - x`, and for `i ≥ 2`, `L i = ∅` and `R i = L_1^{i - 1} R_1`. -/
def leftEmptyLRFamily (q k x : ℕ) (hx1 : 1 ≤ x) (hxq : x < q) : LRFamily (Fin q) k where
  L i := if i = 1 then finFirstWords q x else ∅
  R i := wordSetMul (wordSetPow (finFirstWords q x) (i - 1)) (finRestWords q x)
  L_one_nonempty _ := by simpa using nonempty_finFirstWords hx1 hxq
  R_one_nonempty _ := by simpa using nonempty_finRestWords hxq
  union_one _ := by simpa [Finset.union_comm] using union_finRestWords_finFirstWords q x
  disjoint_L_R i _ _ := by
    split_ifs with h1; · subst h1; simpa using (disjoint_finRestWords_finFirstWords q x).symm
    exact Finset.disjoint_empty_left _
  union_succ i hi₁ _ := by
    have hne1 : i ≠ 1 := by omega
    simp only [hne1, ↓reduceIte, Finset.empty_union]; symm
    rw [biUnion_eq_of_eq_empty (a := 1) (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)]
    · have hsub : i - 1 - 1 + 1 = i - 1 := by omega
      simp only [↓reduceIte, ← wordSetMul_assoc, wordSetMul_wordSetPow_comm, hsub]
    · intro j _ hj_ne; simp [hj_ne]

/-- `(leftEmptyLRFamily q k x hx1 hxq).L i` has cardinality `x` if `i = 1` and `0` otherwise. -/
lemma card_L_leftEmptyLRFamily {q k x : ℕ} (hx1 : 1 ≤ x) (hxq : x < q) (i : ℕ) :
    ((leftEmptyLRFamily q k x hx1 hxq).L i).card = if i = 1 then x else 0 := by
  change (if i = 1 then finFirstWords q x else ∅).card = _
  split_ifs; · exact card_finFirstWords hxq
  rfl

private lemma card_L_leftEmptyLRFamily_one {q k x : ℕ} (hx1 : 1 ≤ x) (hxq : x < q) :
    ((leftEmptyLRFamily q k x hx1 hxq).L 1).card = x := by
  simp [card_L_leftEmptyLRFamily]

private lemma card_L_leftEmptyLRFamily_of_ne_one {q k x : ℕ} (hx1 : 1 ≤ x) (hxq : x < q)
    {i : ℕ} (hi : i ≠ 1) : ((leftEmptyLRFamily q k x hx1 hxq).L i).card = 0 := by
  simp [card_L_leftEmptyLRFamily, hi]

/-- For `1 ≤ i`, `(leftEmptyLRFamily q k x hx1 hxq).R i` has cardinality `x ^ (i - 1) * (q - x)`. -/
lemma card_R_leftEmptyLRFamily {q k x : ℕ} (hx1 : 1 ≤ x) (hxq : x < q) (i : ℕ) :
    ((leftEmptyLRFamily q k x hx1 hxq).R i).card = x ^ (i - 1) * (q - x) := by
  change (wordSetMul (wordSetPow (finFirstWords q x) (i - 1)) (finRestWords q x)).card = _
  rw [card_wordSetMul_of_length
      (fun _ hu ↦ length_of_mem_wordSetPow (fun _ hv ↦ length_of_mem_finFirstWords hv) (i - 1) hu),
    card_wordSetPow_of_length (fun _ hv ↦ length_of_mem_finFirstWords hv),
    card_finFirstWords hxq, card_finRestWords hxq]

/-- For `1 ≤ k`, the Fimmel--Stanovnik non-overlapping code `fimmelCode (k + 1)` of
`leftEmptyLRFamily q k x hx1 hxq` equals $X = L_1^k R_1$ and has cardinality $x^k (q - x)$. -/
lemma card_fimmelCode_leftEmptyLRFamily {q k x : ℕ} (hk : 1 ≤ k) (hx1 : 1 ≤ x) (hxq : x < q) :
    (fimmelCode (k + 1) (leftEmptyLRFamily q k x hx1 hxq)).card = x ^ k * (q - x) := by
  rw [card_fimmelCode, Finset.sum_eq_single 1]
  · rw [card_L_leftEmptyLRFamily_one, Nat.add_sub_cancel, card_R_leftEmptyLRFamily,
      ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hk]
  · intro i _ hi_ne; rw [card_L_leftEmptyLRFamily_of_ne_one hx1 hxq hi_ne, zero_mul]
  · intro h1_notMem; exact False.elim (h1_notMem (Finset.mem_Icc.mpr ⟨le_rfl, hk⟩))

/-- Exact cardinality of the simultaneously `(1, k)`- and `(n - k, n - 1)`-overlap-free code
`simultaneousCode n k (leftEmptyLRFamily q k x hx1 hxq)` for `1 ≤ k`, `2 * k < n`, `1 ≤ x < q`:
$|C| = x^k (q - x)^2 q^{n - k - 2}$. -/
theorem card_simultaneousCode_leftEmptyLRFamily {q k n x : ℕ} (hk : 1 ≤ k) (hn : 2 * k < n)
    (hx1 : 1 ≤ x) (hxq : x < q) :
    (simultaneousCode n k (leftEmptyLRFamily q k x hx1 hxq)).card =
      x ^ k * (q - x) ^ 2 * q ^ (n - k - 2) := by
  rw [card_simultaneousCode hk hn, Fintype.card_fin, card_fimmelCode_leftEmptyLRFamily hk hx1 hxq]
  simp_rw [card_R_leftEmptyLRFamily hx1 hxq]
  rw [sum_composition_prod_pow_mul x (q - x) hk, Nat.add_sub_cancel' (le_of_lt hxq)]
  calc x ^ k * (q - x) * q ^ (n - 2 * k - 1) * ((q - x) * q ^ (k - 1))
      = x ^ k * (q - x) ^ 2 * (q ^ (n - 2 * k - 1) * q ^ (k - 1)) := by ring
    _ = x ^ k * (q - x) ^ 2 * q ^ (n - k - 2) := by
        rw [← pow_add, show n - 2 * k - 1 + (k - 1) = n - k - 2 by omega]

/-- For `1 ≤ k`, `2 * k < n`, and any integer `1 ≤ x < q`, the maximum size of a simultaneously
`(1, k)`- and `(n - k, n - 1)`-overlap-free code of length `n` over a `q`-letter alphabet is at
least $x^k (q - x)^2 q^{n - k - 2}$. -/
theorem lower_bound_simultaneous_of_split {q k n x : ℕ} (hk : 1 ≤ k) (hn : 2 * k < n)
    (hx1 : 1 ≤ x) (hxq : x < q) :
    x ^ k * (q - x) ^ 2 * q ^ (n - k - 2) ≤ maxSimultaneousOverlapFreeSize k q n := by
  rw [← card_simultaneousCode_leftEmptyLRFamily hk hn hx1 hxq]
  exact card_le_maxSimultaneousOverlapFreeSize (Fintype.card_fin q)
    (isSimultaneousOverlapFreeCode_simultaneousCode hk hn (leftEmptyLRFamily q k x hx1 hxq))

private lemma one_le_mul_div_add_two {q k : ℕ} (hq : 2 ≤ q) (hk : 1 < k) :
    1 ≤ q * k / (k + 2) :=
  Nat.div_pos ((by omega : k + 2 ≤ 2 * k).trans (Nat.mul_le_mul_right k hq)) (by omega)

private lemma mul_div_add_two_lt {q k : ℕ} (hq : 2 ≤ q) :
    q * k / (k + 2) < q := by rw [Nat.div_lt_iff_lt_mul (by omega)]; nlinarith

/-- Lower bound on the maximum size of a simultaneously `(1, k)`-overlap-free and
`(n - k, n - 1)`-overlap-free block code: for `2 ≤ q`, `1 < k`, and `2 * k < n`,
$\left\lfloor \frac{q k}{k + 2} \right\rfloor^k
  \left(q - \left\lfloor \frac{q k}{k + 2} \right\rfloor\right)^2 q^{n - k - 2} \le
  \mathrm{maxSimultaneousOverlapFreeSize}(k, q, n)$. -/
theorem proposition_lower_bound_simultaneous {q k n : ℕ}
    (hq : 2 ≤ q) (hk : 1 < k) (hn : 2 * k < n) :
    (q * k / (k + 2)) ^ k * (q - q * k / (k + 2)) ^ 2 * q ^ (n - k - 2) ≤
      maxSimultaneousOverlapFreeSize k q n :=
  lower_bound_simultaneous_of_split (by omega) hn
    (one_le_mul_div_add_two hq hk) (mul_div_add_two_lt hq)

/-- The real floor $\lfloor \frac{q k}{k + 2} \rfloor$ coincides with natural division
`q * k / (k + 2)`. -/
lemma floor_mul_div_add_two_eq_div (q k : ℕ) :
    ⌊(q : ℝ) * (k : ℝ) / ((k : ℝ) + 2)⌋₊ = q * k / (k + 2) := by
  have hpos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  rw [Nat.floor_eq_iff (by positivity), le_div_iff₀ hpos, div_lt_iff₀ hpos]
  have h1 : (q * k / (k + 2)) * (k + 2) ≤ q * k := Nat.div_mul_le_self (q * k) (k + 2)
  have hdiv := Nat.div_add_mod (q * k) (k + 2)
  have hmod := Nat.mod_lt (q * k) (by omega : 0 < k + 2)
  have h2 : q * k < (q * k / (k + 2) + 1) * (k + 2) := by nlinarith
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

/-- Real-floor formulation of the lower bound on `maxSimultaneousOverlapFreeSize k q n` for
`2 ≤ q`, `1 < k`, and `2 * k < n`. -/
theorem proposition_lower_bound_simultaneous_real {q k n : ℕ}
    (hq : 2 ≤ q) (hk : 1 < k) (hn : 2 * k < n) :
    ⌊(q : ℝ) * (k : ℝ) / ((k : ℝ) + 2)⌋₊ ^ k *
        (q - ⌊(q : ℝ) * (k : ℝ) / ((k : ℝ) + 2)⌋₊) ^ 2 * q ^ (n - k - 2) ≤
      maxSimultaneousOverlapFreeSize k q n := by
  rw [floor_mul_div_add_two_eq_div]
  exact proposition_lower_bound_simultaneous hq hk hn

/-- For `k = 1`, `2 ≤ q`, and `2 < n`, the maximum number of words in a simultaneously
`(1, 1)`-overlap-free and `(n - 1, n - 1)`-overlap-free code of length `n` over a `q`-letter
alphabet is at least $(q - 1)^2 q^{n - 3}$. -/
theorem lower_bound_simultaneous_one {q n : ℕ} (hq : 2 ≤ q) (hn : 2 < n) :
    (q - 1) ^ 2 * q ^ (n - 3) ≤ maxSimultaneousOverlapFreeSize 1 q n := by
  have h := lower_bound_simultaneous_of_split (q := q) (k := 1) (n := n) (x := 1)
    le_rfl (by omega) le_rfl hq
  rw [show n - 1 - 2 = n - 3 by omega] at h; simpa using h

end Proposition12

end Papers.arxiv_2411_02899
