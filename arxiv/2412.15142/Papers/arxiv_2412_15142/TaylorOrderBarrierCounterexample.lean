module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sigal Gottlieb, Zachary J. Grant, "A review
   of high order strong stability preserving two-derivative explicit, implicit, and IMEX
   methods", arXiv:2412.15142 (arXiv:2412.15142v1), https://arxiv.org/abs/2412.15142. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2412_15142.TaylorExplicit

/-!
# Implicit 7-Stage 7th-Order Counterexample to Unconstrained Theorem 3

Formalizes an explicit rational counterexample showing that Theorem 3 (`SSP_MDRKreview.tex`,
lines 861–864, citing Grant, Gottlieb, and Seal (2019)) requires explicitness (`M.IsExplicit`):
for general (possibly implicit) `MDRKMethod s`, the Theorem 2 matrix conditions
`SatisfiesTSMatrixConds M κ r` with `κ > 0, r > 0` do NOT exclude B-series order `7`.

## Main declarations

- `hasBSeriesOrder_seven_of_colZeroAdot`: general order-7 B-series criterion for methods whose
  first row is zero and whose second-derivative coefficients are supported in column `0`.
- `satisfiesTSMatrixConds_one_of_pos_bound`: general `κ = 1` criterion for `SatisfiesTSMatrixConds`
  via `L∞` Neumann perturbation bounds when interior entries are strictly bounded below by `eps`.
- `implicit7Order7TSWitness`: 7-stage implicit `MDRKMethod 7` with exact rational coefficients.
- `implicit7Order7TSWitness_not_isExplicit`, `implicit7Order7TSWitness_hasBSeriesOrder_seven`,
  `implicit7Order7TSWitness_satisfiesTSMatrixConds`, `not_ts_order_barrier_without_explicit`:
  formal verification that `implicit7Order7TSWitness` is non-explicit, has `HasBSeriesOrder 7`,
  and satisfies `SatisfiesTSMatrixConds _ 1 (1 / 1000000)`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2412_15142

section GeneralCriteria

private lemma prod_smul_pow {s : ℕ} (M : MDRKMethod s) :
    ∀ (ts : List ButcherTree),
      (∀ ch ∈ ts, M.stageTreeWeight ch = (1 / (ch.density : ℝ)) • M.c ^ ch.order) →
      (fun j ↦ (ts.map (fun ch ↦ M.stageTreeWeight ch j)).prod) =
        (1 / ((ts.map ButcherTree.density).prod : ℝ)) •
          M.c ^ (ts.map ButcherTree.order).sum
  | [], _ => by ext j; simp
  | ch :: rest, h => by
      have hch := h ch List.mem_cons_self
      have hrest := prod_smul_pow M rest fun c hc ↦ h c (List.mem_cons_of_mem ch hc)
      ext j
      have hch_j : M.stageTreeWeight ch j = (1 / (ch.density : ℝ)) * M.c j ^ ch.order := by
        simpa using congrFun hch j
      have hrest_j := congrFun hrest j
      simp only [List.map_cons, List.prod_cons, List.sum_cons, Pi.smul_apply, Pi.pow_apply,
        smul_eq_mul, Nat.cast_mul] at hrest_j ⊢
      rw [hch_j, hrest_j, pow_add]
      ring

private lemma stageTreeWeight_zero_of_rowZero {s : ℕ} [NeZero s] {M : MDRKMethod s}
    (hA0 : ∀ j : Fin s, M.A 0 j = 0) (hAd0 : ∀ j : Fin s, M.Adot 0 j = 0) :
    ∀ t : ButcherTree, M.stageTreeWeight t 0 = 0
  | .node ts => by
      rw [M.stageTreeWeight_node ts]
      simp [Matrix.mulVec, dotProduct, hA0, hAd0]

private lemma derivProdSum_zero_of_order_ge_two {s : ℕ} [NeZero s] {M : MDRKMethod s}
    (hA0 : ∀ j : Fin s, M.A 0 j = 0) (hAd0 : ∀ j : Fin s, M.Adot 0 j = 0) :
    ∀ {ts : List ButcherTree}, 2 ≤ (ts.map ButcherTree.order).sum →
      ButcherTreeOps.derivProdSum (fun d ↦ M.stageTreeWeight d 0) ts = 0
  | [], hts => by simp at hts
  | .node us :: rest, hts => by
      rw [ButcherTreeOps.derivProdSum_cons]
      have h0 : M.stageTreeWeight (.node us) 0 = 0 :=
        stageTreeWeight_zero_of_rowZero hA0 hAd0 (.node us)
      rw [h0, zero_mul, add_zero]
      cases rest with
      | nil =>
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
            ButcherTree.order_node] at hts
          cases us with
          | nil => simp at hts
          | cons u us' =>
              have hu : M.stageTreeWeight u 0 = 0 := stageTreeWeight_zero_of_rowZero hA0 hAd0 u
              simp [hu]
      | cons a as =>
          have ha : M.stageTreeWeight a 0 = 0 := stageTreeWeight_zero_of_rowZero hA0 hAd0 a
          simp [ha]

private lemma stageTreeWeight_of_order_ge_three {s : ℕ} [NeZero s] {M : MDRKMethod s}
    (hA0 : ∀ j : Fin s, M.A 0 j = 0) (hAd0 : ∀ j : Fin s, M.Adot 0 j = 0)
    (hAdcol : ∀ i (j : Fin s), j ≠ 0 → M.Adot i j = 0)
    {ts : List ButcherTree} (hts : 2 ≤ (ts.map ButcherTree.order).sum) :
    M.stageTreeWeight (.node ts) =
      M.A *ᵥ (fun j ↦ (ts.map (fun c ↦ M.stageTreeWeight c j)).prod) := by
  rw [M.stageTreeWeight_node ts]
  have hzero : M.Adot *ᵥ (fun j ↦
      ButcherTreeOps.derivProdSum (fun d ↦ M.stageTreeWeight d j) ts) = 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hj : j = 0
    · subst hj
      rw [derivProdSum_zero_of_order_ge_two hA0 hAd0 hts, mul_zero]
    · rw [hAdcol i j hj, zero_mul]
  rw [hzero, add_zero]

private lemma treeWeight_of_order_ge_three {s : ℕ} [NeZero s] {M : MDRKMethod s}
    (hA0 : ∀ j : Fin s, M.A 0 j = 0) (hAd0 : ∀ j : Fin s, M.Adot 0 j = 0)
    (hbdcol : ∀ j : Fin s, j ≠ 0 → M.bdot j = 0)
    {ts : List ButcherTree} (hts : 2 ≤ (ts.map ButcherTree.order).sum) :
    M.treeWeight (.node ts) =
      M.b ⬝ᵥ (fun j ↦ (ts.map (fun c ↦ M.stageTreeWeight c j)).prod) := by
  rw [M.treeWeight_node ts]
  have hzero : M.bdot ⬝ᵥ (fun j ↦
      ButcherTreeOps.derivProdSum (fun d ↦ M.stageTreeWeight d j) ts) = 0 := by
    simp only [dotProduct]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hj : j = 0
    · subst hj
      rw [derivProdSum_zero_of_order_ge_two hA0 hAd0 hts, mul_zero]
    · rw [hbdcol j hj, zero_mul]
  rw [hzero, add_zero]

private lemma child_order_le_of_mem {ts : List ButcherTree} {ch : ButcherTree}
    (hch : ch ∈ ts) : ch.order ≤ (ts.map ButcherTree.order).sum :=
  List.single_le_sum (fun x _ ↦ Nat.zero_le x) ch.order (List.mem_map.mpr ⟨ch, hch, rfl⟩)

private lemma exists_unique_heavy_child {ts : List ButcherTree} {n k : ℕ}
    (hsum : (ts.map ButcherTree.order).sum = n) (hk : 2 * k > n)
    (hex : ∃ ch ∈ ts, k ≤ ch.order) :
    ∃ ch rest, ts.Perm (ch :: rest) ∧ k ≤ ch.order ∧ ∀ r ∈ rest, r.order < k := by
  obtain ⟨ch, hch, hchk⟩ := hex
  have hperm := List.perm_cons_erase hch
  refine ⟨ch, ts.erase ch, hperm, hchk, fun r hr ↦ ?_⟩
  by_contra hrk
  have hrge : k ≤ r.order := Nat.le_of_not_lt hrk
  have hperm_sum : (ts.map ButcherTree.order).sum =
      ch.order + ((ts.erase ch).map ButcherTree.order).sum := by
    rw [(hperm.map ButcherTree.order).sum_eq, List.map_cons, List.sum_cons]
  have hrle : r.order ≤ ((ts.erase ch).map ButcherTree.order).sum := child_order_le_of_mem hr
  omega

private lemma stageTreeWeight_le_three {s : ℕ} [NeZero s] {M : MDRKMethod s}
    (hA0 : ∀ j : Fin s, M.A 0 j = 0) (hAd0 : ∀ j : Fin s, M.Adot 0 j = 0)
    (hAdcol : ∀ i (j : Fin s), j ≠ 0 → M.Adot i j = 0)
    (hC2 : M.A *ᵥ M.c + M.cdot = (1 / 2 : ℝ) • M.c ^ 2)
    (hC3 : M.A *ᵥ (M.c ^ 2) = (1 / 3 : ℝ) • M.c ^ 3) :
    ∀ t : ButcherTree, t.order ≤ 3 →
      M.stageTreeWeight t = (1 / (t.density : ℝ)) • M.c ^ t.order
  | .node ts, hord => by
      rw [ButcherTree.order_node] at hord
      have hsum_le : (ts.map ButcherTree.order).sum ≤ 2 := by omega
      rcases Nat.eq_zero_or_pos (ts.map ButcherTree.order).sum with h0 | hpos
      · have hts_nil : ts = [] := by
          cases ts with
          | nil => rfl
          | cons x xs =>
              have hx := ButcherTree.order_pos x
              simp at h0; omega
        subst hts_nil
        rw [← ButcherTree.leaf_def, M.stageTreeWeight_leaf, ButcherTree.order_leaf,
          ButcherTree.density_leaf]
        ext j; simp
      · rcases Nat.eq_or_lt_of_le hsum_le with h2 | hlt2
        · have hch_le : ∀ ch ∈ ts, ch.order ≤ 2 := fun ch hch ↦ by
            have := child_order_le_of_mem hch; omega
          have hrec : ∀ ch ∈ ts,
              M.stageTreeWeight ch = (1 / (ch.density : ℝ)) • M.c ^ ch.order :=
            fun ch hch ↦ stageTreeWeight_le_three hA0 hAd0 hAdcol hC2 hC3 ch
              (le_trans (hch_le ch hch) (by decide))
          rw [stageTreeWeight_of_order_ge_three hA0 hAd0 hAdcol (by omega),
            prod_smul_pow M ts hrec, h2, Matrix.mulVec_smul, hC3, smul_smul,
            ButcherTree.order_node, h2, ButcherTree.density_node, ButcherTree.order_node, h2]
          congr 1
          have hd_pos : (0 : ℝ) < (ts.map ButcherTree.density).prod := by
            have := ButcherTree.density_pos (.node ts)
            rw [ButcherTree.density_node] at this
            have hne : ((ts.map ButcherTree.density).prod : ℝ) ≠ 0 := by
              intro hz
              have hz0 : (ts.map ButcherTree.density).prod = 0 := Nat.cast_eq_zero.mp hz
              rw [hz0, mul_zero] at this; exact lt_irrefl 0 this
            exact lt_of_le_of_ne (Nat.cast_nonneg _) hne.symm
          push_cast; field_simp
        · have h1 : (ts.map ButcherTree.order).sum = 1 := by omega
          have hts_leaf : ts = [ButcherTree.leaf] := by
            cases ts with
            | nil => simp at h1
            | cons x xs =>
                have hx := ButcherTree.order_pos x
                cases xs with
                | nil =>
                    have hx1 : x.order = 1 := by simpa using h1
                    have hx_leaf : x = ButcherTree.leaf := by
                      cases x with
                      | node us =>
                          rw [ButcherTree.order_node] at hx1
                          cases us with
                          | nil => rfl
                          | cons u us' => have := ButcherTree.order_pos u; simp at hx1; omega
                    subst hx_leaf; rfl
                | cons y ys => have hy := ButcherTree.order_pos y; simp at h1; omega
          subst hts_leaf
          have h_eq : M.stageTreeWeight (.node [ButcherTree.leaf]) =
              M.A *ᵥ M.c + M.cdot := by
            rw [M.stageTreeWeight_node [ButcherTree.leaf]]
            have hp1 : (fun j ↦ ([ButcherTree.leaf].map (fun c ↦ M.stageTreeWeight c j)).prod) =
                M.c := by
              ext j
              simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
                M.stageTreeWeight_leaf]
            have hp2 : (fun j ↦ ButcherTreeOps.derivProdSum
                (fun d ↦ M.stageTreeWeight d j) [ButcherTree.leaf]) = 1 := by
              ext j
              simp only [ButcherTreeOps.derivProdSum_leaf_cons, List.map_nil, List.prod_nil,
                ButcherTreeOps.derivProdSum_nil, mul_zero, add_zero, Pi.one_apply]
            rw [hp1, hp2, ← M.cdot_eq_mulVec_one]
          rw [h_eq, hC2, ButcherTree.order_node, ButcherTree.density_node]
          norm_num [ButcherTree.order_leaf, ButcherTree.density_leaf]

/-- General order-7 B-series theorem for methods with zero first row and `Adot, bdot` supported
in column `0`. -/
theorem hasBSeriesOrder_seven_of_colZeroAdot {s : ℕ} [NeZero s] {M : MDRKMethod s}
    (hA0 : ∀ j : Fin s, M.A 0 j = 0)
    (hAd0 : ∀ j : Fin s, M.Adot 0 j = 0)
    (hAdcol : ∀ i (j : Fin s), j ≠ 0 → M.Adot i j = 0)
    (hbdcol : ∀ j : Fin s, j ≠ 0 → M.bdot j = 0)
    (hC2 : M.A *ᵥ M.c + M.cdot = (1 / 2 : ℝ) • M.c ^ 2)
    (hC3 : M.A *ᵥ (M.c ^ 2) = (1 / 3 : ℝ) • M.c ^ 3)
    (hB1 : M.b ⬝ᵥ 1 = 1)
    (hB2 : M.b ⬝ᵥ M.c + M.bdot ⬝ᵥ 1 = 1 / 2)
    (hBk : ∀ k ∈ ({2, 3, 4, 5, 6} : Finset ℕ), M.b ⬝ᵥ M.c ^ k = 1 / (k + 1 : ℝ))
    (ht4_0 : M.b ⬝ᵥ (M.A *ᵥ M.c ^ 3 - (1 / 4 : ℝ) • M.c ^ 4) = 0)
    (ht4_1 : M.b ⬝ᵥ (M.c * (M.A *ᵥ M.c ^ 3 - (1 / 4 : ℝ) • M.c ^ 4)) = 0)
    (ht4_2 : M.b ⬝ᵥ (M.c ^ 2 * (M.A *ᵥ M.c ^ 3 - (1 / 4 : ℝ) • M.c ^ 4)) = 0)
    (ht5_0 : M.b ⬝ᵥ (M.A *ᵥ M.c ^ 4 - (1 / 5 : ℝ) • M.c ^ 5) = 0)
    (ht5_1 : M.b ⬝ᵥ (M.c * (M.A *ᵥ M.c ^ 4 - (1 / 5 : ℝ) • M.c ^ 5)) = 0)
    (ht6_0 : M.b ⬝ᵥ (M.A *ᵥ M.c ^ 5 - (1 / 6 : ℝ) • M.c ^ 6) = 0)
    (hAt4_0 : M.b ⬝ᵥ (M.A *ᵥ (M.A *ᵥ M.c ^ 3 - (1 / 4 : ℝ) • M.c ^ 4)) = 0)
    (hAt4_1 : M.b ⬝ᵥ (M.c * (M.A *ᵥ (M.A *ᵥ M.c ^ 3 - (1 / 4 : ℝ) • M.c ^ 4))) = 0)
    (hAct4 : M.b ⬝ᵥ (M.A *ᵥ (M.c * (M.A *ᵥ M.c ^ 3 - (1 / 4 : ℝ) • M.c ^ 4))) = 0)
    (hAAt4 : M.b ⬝ᵥ (M.A *ᵥ (M.A *ᵥ (M.A *ᵥ M.c ^ 3 - (1 / 4 : ℝ) • M.c ^ 4))) = 0)
    (hAt5 : M.b ⬝ᵥ (M.A *ᵥ (M.A *ᵥ M.c ^ 4 - (1 / 5 : ℝ) • M.c ^ 5)) = 0) :
    M.HasBSeriesOrder 7 := by
  let t4 := M.A *ᵥ M.c ^ 3 - (1 / 4 : ℝ) • M.c ^ 4
  let t5 := M.A *ᵥ M.c ^ 4 - (1 / 5 : ℝ) • M.c ^ 5
  let t6 := M.A *ᵥ M.c ^ 5 - (1 / 6 : ℝ) • M.c ^ 6
  have hsw13 := stageTreeWeight_le_three hA0 hAd0 hAdcol hC2 hC3
  have hsw4 : ∀ t : ButcherTree, t.order = 4 →
      M.stageTreeWeight t = (1 / (t.density : ℝ)) • M.c ^ 4 + (4 / (t.density : ℝ)) • t4 := by
    intro t ht
    cases t with
    | node ts =>
        rw [ButcherTree.order_node] at ht
        have hsum3 : (ts.map ButcherTree.order).sum = 3 := by omega
        have hrec : ∀ ch ∈ ts,
            M.stageTreeWeight ch = (1 / (ch.density : ℝ)) • M.c ^ ch.order :=
          fun ch hch ↦ hsw13 ch (by have := child_order_le_of_mem hch; omega)
        rw [stageTreeWeight_of_order_ge_three hA0 hAd0 hAdcol (by omega),
          prod_smul_pow M ts hrec, hsum3, Matrix.mulVec_smul]
        have hAc3 : M.A *ᵥ M.c ^ 3 = (1 / 4 : ℝ) • M.c ^ 4 + t4 := by
          dsimp [t4]; abel
        rw [hAc3, smul_add, smul_smul, ButcherTree.density_node]
        have hord_eq : (ButcherTree.node ts).order = 4 := by
          rw [ButcherTree.order_node, hsum3]
        rw [hord_eq]
        have hdp : ((ts.map ButcherTree.density).prod : ℝ) ≠ 0 := by
          have := ButcherTree.density_pos (.node ts)
          rw [ButcherTree.density_node] at this
          exact Nat.cast_ne_zero.mpr (by intro hz; rw [hz, mul_zero] at this; omega)
        congr 1 <;> push_cast <;> field_simp
  have hsw5 : ∀ t : ButcherTree, t.order = 5 → ∃ α : ℝ,
      M.stageTreeWeight t =
        (1 / (t.density : ℝ)) • M.c ^ 5 + (5 / (t.density : ℝ)) • t5 + α • (M.A *ᵥ t4) := by
    intro t ht
    cases t with
    | node ts =>
        rw [ButcherTree.order_node] at ht
        have hsum4 : (ts.map ButcherTree.order).sum = 4 := by omega
        by_cases hex : ∃ ch ∈ ts, 4 ≤ ch.order
        · obtain ⟨ch, rest, hperm, hch4, hrest⟩ := exists_unique_heavy_child hsum4 (by omega) hex
          have hch_eq4 : ch.order = 4 := by
            have := child_order_le_of_mem (hperm.symm.subset List.mem_cons_self); omega
          have hrest_nil : rest = [] := by
            cases rest with
            | nil => rfl
            | cons r rs =>
                have hr1 := ButcherTree.order_pos r
                have hps : (ts.map ButcherTree.order).sum =
                    ch.order + (r.order + (rs.map ButcherTree.order).sum) := by
                  rw [(hperm.map ButcherTree.order).sum_eq]; simp
                omega
          subst hrest_nil
          have hts_eq : ts = [ch] := List.perm_singleton.mp hperm
          subst hts_eq
          rw [stageTreeWeight_of_order_ge_three hA0 hAd0 hAdcol (by omega)]
          have hch_w := hsw4 ch hch_eq4
          have hprod : (fun j ↦ ([ch].map (fun c ↦ M.stageTreeWeight c j)).prod) =
              M.stageTreeWeight ch := by ext j; simp
          rw [hprod, hch_w, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
          have hAc4 : M.A *ᵥ M.c ^ 4 = (1 / 5 : ℝ) • M.c ^ 5 + t5 := by
            dsimp [t5]; abel
          rw [hAc4, smul_add, smul_smul]
          have hd_eq : (ButcherTree.node [ch]).density = 5 * ch.density := by
            rw [ButcherTree.density_node, ButcherTree.order_node]; simp [hch_eq4]
          refine ⟨4 / (ch.density : ℝ), ?_⟩
          rw [hd_eq]
          have hcd_ne : (ch.density : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (ButcherTree.density_pos ch))
          congr 1
          rw [show (1 / ((5 * ch.density : ℕ) : ℝ)) = (1 / (ch.density : ℝ)) * (1 / 5) by
            push_cast; field_simp]
          rw [show (5 / ((5 * ch.density : ℕ) : ℝ)) = (1 / (ch.density : ℝ)) by
            push_cast; field_simp]
        · push Not at hex
          have hrec : ∀ ch ∈ ts,
              M.stageTreeWeight ch = (1 / (ch.density : ℝ)) • M.c ^ ch.order :=
            fun ch hch ↦ hsw13 ch (Nat.le_of_lt_succ (hex ch hch))
          rw [stageTreeWeight_of_order_ge_three hA0 hAd0 hAdcol (by omega),
            prod_smul_pow M ts hrec, hsum4, Matrix.mulVec_smul]
          have hAc4 : M.A *ᵥ M.c ^ 4 = (1 / 5 : ℝ) • M.c ^ 5 + t5 := by
            dsimp [t5]; abel
          rw [hAc4, smul_add, smul_smul, ButcherTree.density_node, ButcherTree.order_node, hsum4]
          have hdp : ((ts.map ButcherTree.density).prod : ℝ) ≠ 0 := by
            have := ButcherTree.density_pos (.node ts)
            rw [ButcherTree.density_node] at this
            exact Nat.cast_ne_zero.mpr (by intro hz; rw [hz, mul_zero] at this; omega)
          refine ⟨0, ?_⟩
          simp only [zero_smul, add_zero]
          congr 1 <;> push_cast <;> field_simp
  have hsw6 : ∀ t : ButcherTree, t.order = 6 → ∃ α₁ α₂ α₃ : ℝ,
      M.stageTreeWeight t =
        (1 / (t.density : ℝ)) • M.c ^ 6 + (6 / (t.density : ℝ)) • t6 +
          α₁ • (M.A *ᵥ (M.c * t4)) + α₂ • (M.A *ᵥ t5) + α₃ • (M.A *ᵥ (M.A *ᵥ t4)) := by
    intro t ht
    cases t with
    | node ts =>
        rw [ButcherTree.order_node] at ht
        have hsum5 : (ts.map ButcherTree.order).sum = 5 := by omega
        by_cases hex4 : ∃ ch ∈ ts, 4 ≤ ch.order
        · obtain ⟨ch, rest, hperm, hch4, hrest⟩ := exists_unique_heavy_child hsum5 (by omega) hex4
          have hperm_sum : (ts.map ButcherTree.order).sum =
              ch.order + (rest.map ButcherTree.order).sum := by
            rw [(hperm.map ButcherTree.order).sum_eq]; simp
          rcases Nat.eq_or_lt_of_le hch4 with hch4_eq | hch5_ge
          · have hch4_eq' : ch.order = 4 := hch4_eq.symm
            have hrest1 : (rest.map ButcherTree.order).sum = 1 := by omega
            have hrest_leaf : rest = [ButcherTree.leaf] := by
              cases rest with
              | nil => simp at hrest1
              | cons r rs =>
                  have hr := ButcherTree.order_pos r
                  cases rs with
                  | nil =>
                      have hr1 : r.order = 1 := by simpa using hrest1
                      cases r with
                      | node us =>
                          rw [ButcherTree.order_node] at hr1
                          cases us with
                          | nil => rfl
                          | cons u us' => have := ButcherTree.order_pos u; simp at hr1; omega
                  | cons y ys => have hy := ButcherTree.order_pos y; simp at hrest1; omega
            subst hrest_leaf
            have hsw_perm := M.stageTreeWeight_perm hperm
            rw [hsw_perm, stageTreeWeight_of_order_ge_three hA0 hAd0 hAdcol (by
              rw [(hperm.map ButcherTree.order).sum_eq] at hsum5; omega)]
            have hprod : (fun j ↦ ([ch, ButcherTree.leaf].map
                (fun c ↦ M.stageTreeWeight c j)).prod) =
                (1 / (ch.density : ℝ)) • M.c ^ 5 + (4 / (ch.density : ℝ)) • (M.c * t4) := by
              ext j
              have hchj := congrFun (hsw4 ch hch4_eq') j
              simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
                M.stageTreeWeight_leaf, hchj, Pi.add_apply, Pi.smul_apply, Pi.pow_apply,
                Pi.mul_apply, smul_eq_mul]
              ring
            rw [hprod, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
            have hAc5 : M.A *ᵥ M.c ^ 5 = (1 / 6 : ℝ) • M.c ^ 6 + t6 := by
              dsimp [t6]; abel
            rw [hAc5, smul_add, smul_smul]
            have hd_eq : (ButcherTree.node ts).density = 6 * ch.density := by
              rw [ButcherTree.density_node, ButcherTree.order_node, hsum5,
                (hperm.map ButcherTree.density).prod_eq]
              simp [ButcherTree.density_leaf]
            refine ⟨4 / (ch.density : ℝ), 0, 0, ?_⟩
            rw [hd_eq]
            have hcd_ne : (ch.density : ℝ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (ButcherTree.density_pos ch))
            simp only [zero_smul, add_zero]
            congr 1
            rw [show (1 / ((6 * ch.density : ℕ) : ℝ)) = (1 / (ch.density : ℝ)) * (1 / 6) by
              push_cast; field_simp]
            rw [show (6 / ((6 * ch.density : ℕ) : ℝ)) = (1 / (ch.density : ℝ)) by
              push_cast; field_simp]
          · have hch5_eq : ch.order = 5 := by omega
            have hrest_nil : rest = [] := by
              cases rest with
              | nil => rfl
              | cons r rs =>
                  have hr := ButcherTree.order_pos r
                  simp only [List.map_cons, List.sum_cons] at hperm_sum
                  omega
            subst hrest_nil
            have hts_eq : ts = [ch] := List.perm_singleton.mp hperm
            subst hts_eq
            rw [stageTreeWeight_of_order_ge_three hA0 hAd0 hAdcol (by omega)]
            obtain ⟨α, hch_w⟩ := hsw5 ch hch5_eq
            have hprod : (fun j ↦ ([ch].map (fun c ↦ M.stageTreeWeight c j)).prod) =
                M.stageTreeWeight ch := by ext j; simp
            rw [hprod, hch_w, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul,
              Matrix.mulVec_smul, Matrix.mulVec_smul]
            have hAc5 : M.A *ᵥ M.c ^ 5 = (1 / 6 : ℝ) • M.c ^ 6 + t6 := by
              dsimp [t6]; abel
            rw [hAc5, smul_add, smul_smul]
            have hd_eq : (ButcherTree.node [ch]).density = 6 * ch.density := by
              rw [ButcherTree.density_node, ButcherTree.order_node]; simp [hch5_eq]
            refine ⟨0, 5 / (ch.density : ℝ), α, ?_⟩
            rw [hd_eq]
            have hcd_ne : (ch.density : ℝ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (ButcherTree.density_pos ch))
            simp only [zero_smul, add_zero]
            rw [show (1 / ((6 * ch.density : ℕ) : ℝ)) = (1 / (ch.density : ℝ)) * (1 / 6) by
              push_cast; field_simp]
            rw [show (6 / ((6 * ch.density : ℕ) : ℝ)) = (1 / (ch.density : ℝ)) by
              push_cast; field_simp]
        · push Not at hex4
          have hrec : ∀ ch ∈ ts,
              M.stageTreeWeight ch = (1 / (ch.density : ℝ)) • M.c ^ ch.order :=
            fun ch hch ↦ hsw13 ch (Nat.le_of_lt_succ (hex4 ch hch))
          rw [stageTreeWeight_of_order_ge_three hA0 hAd0 hAdcol (by omega),
            prod_smul_pow M ts hrec, hsum5, Matrix.mulVec_smul]
          have hAc5 : M.A *ᵥ M.c ^ 5 = (1 / 6 : ℝ) • M.c ^ 6 + t6 := by
            dsimp [t6]; abel
          rw [hAc5, smul_add, smul_smul, ButcherTree.density_node, ButcherTree.order_node, hsum5]
          have hdp : ((ts.map ButcherTree.density).prod : ℝ) ≠ 0 := by
            have := ButcherTree.density_pos (.node ts)
            rw [ButcherTree.density_node] at this
            exact Nat.cast_ne_zero.mpr (by intro hz; rw [hz, mul_zero] at this; omega)
          refine ⟨0, 0, 0, ?_⟩
          simp only [zero_smul, add_zero]
          congr 1 <;> push_cast <;> field_simp
  -- Prove HasBSeriesOrder 7 using the stageTreeWeight forms for orders 1..6.
  rw [MDRKMethod.hasBSeriesOrder_iff]
  intro t ht
  cases t with
  | node ts =>
      rw [ButcherTree.order_node] at ht
      have hsum_le : (ts.map ButcherTree.order).sum ≤ 6 := by omega
      have hBk' : ∀ k : ℕ, 2 ≤ k → k ≤ 6 → M.b ⬝ᵥ M.c ^ k = 1 / (k + 1 : ℝ) := by
        intro k hk2 hk6
        apply hBk k
        interval_cases k <;> decide
      by_cases hsum2 : (ts.map ButcherTree.order).sum < 2
      · rcases Nat.eq_zero_or_pos (ts.map ButcherTree.order).sum with h0 | h1
        · have hts_nil : ts = [] := by
            cases ts with
            | nil => rfl
            | cons x xs => have := ButcherTree.order_pos x; simp at h0; omega
          subst hts_nil
          rw [M.treeWeight_node [], ButcherTree.density_node, ButcherTree.order_node]
          simp only [List.map_nil, List.prod_nil, List.sum_nil, add_zero,
            ButcherTreeOps.derivProdSum_nil]
          have hbd0 : M.bdot ⬝ᵥ (fun _ ↦ (0 : ℝ)) = 0 := by simp [dotProduct]
          rw [hbd0, add_zero, show (fun _ : Fin s ↦ (1 : ℝ)) = (1 : Fin s → ℝ) from rfl, hB1]
          norm_num
        · have h1' : (ts.map ButcherTree.order).sum = 1 := by omega
          have hts_leaf : ts = [ButcherTree.leaf] := by
            cases ts with
            | nil => simp at h1'
            | cons x xs =>
                have hx := ButcherTree.order_pos x
                cases xs with
                | nil =>
                    have hx1 : x.order = 1 := by simpa using h1'
                    cases x with
                    | node us =>
                        rw [ButcherTree.order_node] at hx1
                        cases us with
                        | nil => rfl
                        | cons u us' => have := ButcherTree.order_pos u; simp at hx1; omega
                | cons y ys => have hy := ButcherTree.order_pos y; simp at h1'; omega
          subst hts_leaf
          rw [M.treeWeight_node [ButcherTree.leaf], ButcherTree.density_node,
            ButcherTree.order_node]
          simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
            M.stageTreeWeight_leaf, ButcherTreeOps.derivProdSum_leaf_cons,
            ButcherTreeOps.derivProdSum_nil, mul_zero, add_zero, List.sum_cons, List.sum_nil,
            ButcherTree.order_leaf, ButcherTree.density_leaf]
          rw [show (fun j ↦ M.c j) = M.c from rfl,
            show (fun _ : Fin s ↦ (1 : ℝ)) = (1 : Fin s → ℝ) from rfl, hB2]
          norm_num
      · have hsum_ge2 : 2 ≤ (ts.map ButcherTree.order).sum := not_lt.mp hsum2
        have hbdot_prod : ∀ {p : ℕ} (hp2 : 2 ≤ p) (hp6 : p ≤ 6) (d : ℝ) (hd : d ≠ 0),
            M.b ⬝ᵥ ((1 / d) • M.c ^ p) = 1 / ((p + 1 : ℕ) * d) := by
          intro p hp2 hp6 d hd
          rw [dotProduct_smul, hBk' p hp2 hp6, smul_eq_mul]
          push_cast; field_simp
        by_cases hex4 : ∃ ch ∈ ts, 4 ≤ ch.order
        · obtain ⟨ch, rest, hperm, hch4, hrest⟩ := exists_unique_heavy_child rfl (by omega) hex4
          have hperm_sum : (ts.map ButcherTree.order).sum =
              ch.order + (rest.map ButcherTree.order).sum := by
            rw [(hperm.map ButcherTree.order).sum_eq]; simp
          have hprod_perm : (fun j ↦ (ts.map (fun c ↦ M.stageTreeWeight c j)).prod) =
              (fun j ↦ M.stageTreeWeight ch j *
                (rest.map (fun c ↦ M.stageTreeWeight c j)).prod) := by
            ext j
            rw [(hperm.map (fun c ↦ M.stageTreeWeight c j)).prod_eq, List.map_cons, List.prod_cons]
          have hrest_w : (fun j ↦ (rest.map (fun c ↦ M.stageTreeWeight c j)).prod) =
              (1 / ((rest.map ButcherTree.density).prod : ℝ)) •
                M.c ^ (rest.map ButcherTree.order).sum :=
            prod_smul_pow M rest fun r hr ↦ hsw13 r (by have := hrest r hr; omega)
          rw [treeWeight_of_order_ge_three hA0 hAd0 hbdcol hsum_ge2, hprod_perm]
          have hdot_split :
              M.b ⬝ᵥ (fun j ↦ M.stageTreeWeight ch j *
                (rest.map (fun c ↦ M.stageTreeWeight c j)).prod) =
                (1 / ((rest.map ButcherTree.density).prod : ℝ)) *
                  (M.b ⬝ᵥ (M.c ^ (rest.map ButcherTree.order).sum * M.stageTreeWeight ch)) := by
            have : (fun j ↦ M.stageTreeWeight ch j *
                (rest.map (fun c ↦ M.stageTreeWeight c j)).prod) =
                (1 / ((rest.map ButcherTree.density).prod : ℝ)) •
                  (M.c ^ (rest.map ButcherTree.order).sum * M.stageTreeWeight ch) := by
              ext j
              have hj := congrFun hrest_w j
              simp only [Pi.smul_apply, Pi.pow_apply, smul_eq_mul] at hj
              simp only [Pi.smul_apply, Pi.mul_apply, Pi.pow_apply, smul_eq_mul]
              rw [hj]; ring
            rw [this, dotProduct_smul, smul_eq_mul]
          rw [hdot_split]
          have hrd_ne : ((rest.map ButcherTree.density).prod : ℝ) ≠ 0 := by
            have := ButcherTree.density_pos (.node ts)
            rw [ButcherTree.density_node, (hperm.map ButcherTree.density).prod_eq,
              List.map_cons, List.prod_cons] at this
            exact Nat.cast_ne_zero.mpr (by intro hz; rw [hz, mul_zero] at this; omega)
          have hchd_ne : (ch.density : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (ButcherTree.density_pos ch))
          have hdens_eq : ((ButcherTree.node ts).density : ℝ) =
              ((ts.map ButcherTree.order).sum + 1 : ℕ) *
                ((ch.density : ℝ) * ((rest.map ButcherTree.density).prod : ℝ)) := by
            rw [ButcherTree.density_node, ButcherTree.order_node,
              (hperm.map ButcherTree.density).prod_eq, List.map_cons, List.prod_cons]
            push_cast; ring
          rcases Nat.eq_or_lt_of_le hch4 with hch4_eq | hch5_ge
          · have hch4_eq' : ch.order = 4 := hch4_eq.symm
            have hrest_le2 : (rest.map ButcherTree.order).sum ≤ 2 := by omega
            rw [hsw4 ch hch4_eq']
            have hm4 : M.b ⬝ᵥ (M.c ^ (rest.map ButcherTree.order).sum *
                ((1 / (ch.density : ℝ)) • M.c ^ 4 + (4 / (ch.density : ℝ)) • t4)) =
                1 / (((ts.map ButcherTree.order).sum + 1 : ℕ) * (ch.density : ℝ)) := by
              have hsplit : M.c ^ (rest.map ButcherTree.order).sum *
                  ((1 / (ch.density : ℝ)) • M.c ^ 4 + (4 / (ch.density : ℝ)) • t4) =
                  (1 / (ch.density : ℝ)) • M.c ^ ((rest.map ButcherTree.order).sum + 4) +
                    (4 / (ch.density : ℝ)) • (M.c ^ (rest.map ButcherTree.order).sum * t4) := by
                ext j; simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, Pi.pow_apply,
                  smul_eq_mul]; rw [pow_add]; ring
              have ht4_zero : M.b ⬝ᵥ (M.c ^ (rest.map ButcherTree.order).sum * t4) = 0 := by
                rcases Nat.lt_trichotomy (rest.map ButcherTree.order).sum 1 with h0 | h1 | h2
                · have h0' : (rest.map ButcherTree.order).sum = 0 := by omega
                  rw [h0', pow_zero, one_mul]; exact ht4_0
                · rw [h1, pow_one]; exact ht4_1
                · have h2' : (rest.map ButcherTree.order).sum = 2 := by omega
                  rw [h2']; exact ht4_2
              rw [hsplit, dotProduct_add, dotProduct_smul, dotProduct_smul, ht4_zero]
              simp only [smul_eq_mul, mul_zero, add_zero]
              rw [hBk' ((rest.map ButcherTree.order).sum + 4) (by omega) (by omega)]
              have hsum_eq : (rest.map ButcherTree.order).sum + 4 =
                  (ts.map ButcherTree.order).sum := by omega
              rw [hsum_eq]; push_cast; field_simp
            rw [hm4, hdens_eq]; field_simp
          · rcases Nat.eq_or_lt_of_le hch5_ge with hch5_eq | hch6_ge
            · have hch5_eq' : ch.order = 5 := hch5_eq.symm
              have hrest_le1 : (rest.map ButcherTree.order).sum ≤ 1 := by omega
              obtain ⟨α, hch_w⟩ := hsw5 ch hch5_eq'
              rw [hch_w]
              have hm5 : M.b ⬝ᵥ (M.c ^ (rest.map ButcherTree.order).sum *
                  ((1 / (ch.density : ℝ)) • M.c ^ 5 + (5 / (ch.density : ℝ)) • t5 +
                    α • (M.A *ᵥ t4))) =
                  1 / (((ts.map ButcherTree.order).sum + 1 : ℕ) * (ch.density : ℝ)) := by
                have hsplit : M.c ^ (rest.map ButcherTree.order).sum *
                    ((1 / (ch.density : ℝ)) • M.c ^ 5 + (5 / (ch.density : ℝ)) • t5 +
                      α • (M.A *ᵥ t4)) =
                    (1 / (ch.density : ℝ)) • M.c ^ ((rest.map ButcherTree.order).sum + 5) +
                      ((5 / (ch.density : ℝ)) • (M.c ^ (rest.map ButcherTree.order).sum * t5) +
                        α • (M.c ^ (rest.map ButcherTree.order).sum * (M.A *ᵥ t4))) := by
                  ext j; simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, Pi.pow_apply,
                    smul_eq_mul]; rw [pow_add]; ring
                have ht5_zero : M.b ⬝ᵥ (M.c ^ (rest.map ButcherTree.order).sum * t5) = 0 := by
                  rcases Nat.eq_zero_or_pos (rest.map ButcherTree.order).sum with h0 | h1
                  · rw [h0, pow_zero, one_mul]; exact ht5_0
                  · have h1' : (rest.map ButcherTree.order).sum = 1 := by omega
                    rw [h1', pow_one]; exact ht5_1
                have hAt4_zero :
                    M.b ⬝ᵥ (M.c ^ (rest.map ButcherTree.order).sum * (M.A *ᵥ t4)) = 0 := by
                  rcases Nat.eq_zero_or_pos (rest.map ButcherTree.order).sum with h0 | h1
                  · rw [h0, pow_zero, one_mul]; exact hAt4_0
                  · have h1' : (rest.map ButcherTree.order).sum = 1 := by omega
                    rw [h1', pow_one]; exact hAt4_1
                rw [hsplit, dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul,
                  dotProduct_smul, ht5_zero, hAt4_zero]
                simp only [smul_eq_mul, mul_zero, add_zero]
                rw [hBk' ((rest.map ButcherTree.order).sum + 5) (by omega) (by omega)]
                have hsum_eq : (rest.map ButcherTree.order).sum + 5 =
                    (ts.map ButcherTree.order).sum := by omega
                rw [hsum_eq]; push_cast; field_simp
              rw [hm5, hdens_eq]; field_simp
            · have hch6_eq : ch.order = 6 := by omega
              have hrest0 : (rest.map ButcherTree.order).sum = 0 := by omega
              obtain ⟨α₁, α₂, α₃, hch_w⟩ := hsw6 ch hch6_eq
              rw [hch_w, hrest0]
              have hm6 : M.b ⬝ᵥ (M.c ^ 0 *
                  ((1 / (ch.density : ℝ)) • M.c ^ 6 + (6 / (ch.density : ℝ)) • t6 +
                    α₁ • (M.A *ᵥ (M.c * t4)) + α₂ • (M.A *ᵥ t5) +
                      α₃ • (M.A *ᵥ (M.A *ᵥ t4)))) =
                  1 / (((ts.map ButcherTree.order).sum + 1 : ℕ) * (ch.density : ℝ)) := by
                have hsplit : M.c ^ 0 *
                    ((1 / (ch.density : ℝ)) • M.c ^ 6 + (6 / (ch.density : ℝ)) • t6 +
                      α₁ • (M.A *ᵥ (M.c * t4)) + α₂ • (M.A *ᵥ t5) +
                        α₃ • (M.A *ᵥ (M.A *ᵥ t4))) =
                    (1 / (ch.density : ℝ)) • M.c ^ 6 +
                      ((6 / (ch.density : ℝ)) • t6 +
                        (α₁ • (M.A *ᵥ (M.c * t4)) +
                          (α₂ • (M.A *ᵥ t5) + α₃ • (M.A *ᵥ (M.A *ᵥ t4))))) := by
                  rw [pow_zero, one_mul]
                  ext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
                rw [hsplit, dotProduct_add, dotProduct_add, dotProduct_add, dotProduct_add,
                  dotProduct_smul, dotProduct_smul, dotProduct_smul, dotProduct_smul,
                  dotProduct_smul, ht6_0, hAct4, hAt5, hAAt4]
                simp only [smul_eq_mul, mul_zero, add_zero]
                rw [hBk' 6 (by decide) (by decide)]
                have hsum6 : (ts.map ButcherTree.order).sum = 6 := by omega
                rw [hsum6]; push_cast; field_simp; norm_num
              rw [hm6, hdens_eq]; field_simp
        · push Not at hex4
          have hrec : ∀ ch ∈ ts,
              M.stageTreeWeight ch = (1 / (ch.density : ℝ)) • M.c ^ ch.order :=
            fun ch hch ↦ hsw13 ch (Nat.le_of_lt_succ (hex4 ch hch))
          rw [treeWeight_of_order_ge_three hA0 hAd0 hbdcol hsum_ge2, prod_smul_pow M ts hrec]
          have hdp_ne : ((ts.map ButcherTree.density).prod : ℝ) ≠ 0 := by
            have := ButcherTree.density_pos (.node ts)
            rw [ButcherTree.density_node] at this
            exact Nat.cast_ne_zero.mpr (by intro hz; rw [hz, mul_zero] at this; omega)
          rw [hbdot_prod hsum_ge2 hsum_le _ hdp_ne, ButcherTree.density_node,
            ButcherTree.order_node]
          push_cast; ring_nf


private lemma isUnit_one_add_of_row_sum_lt {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hAnn : ∀ i j : Fin n, 0 ≤ A i j) (hrow : ∀ i : Fin n, (∑ j : Fin n, A i j) < 1) :
    IsUnit (1 + A) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv_ne, hv_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨0, Finset.mem_univ 0⟩
  obtain ⟨iMax, _, hiMax⟩ := Finset.univ.exists_max_image (fun i ↦ |v i|) hne
  have hv_pos : 0 < |v iMax| := by
    by_contra hle
    have h0 : |v iMax| = 0 := le_antisymm (not_lt.mp hle) (abs_nonneg _)
    apply hv_ne; ext i
    exact abs_eq_zero.mp (le_antisymm ((hiMax i (Finset.mem_univ i)).trans h0.le) (abs_nonneg _))
  have hmul : v iMax = -(A *ᵥ v) iMax := by
    have h0 := congrFun hv_zero iMax
    simp only [Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply, Pi.zero_apply] at h0
    linarith
  have hbound : |v iMax| ≤ (∑ j : Fin n, A iMax j) * |v iMax| := by
    calc |v iMax| = |∑ j : Fin n, A iMax j * v j| := by
          simpa [Matrix.mulVec, dotProduct, abs_neg] using congrArg abs hmul
      _ ≤ ∑ j : Fin n, |A iMax j * v j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin n, A iMax j * |v j| := Finset.sum_congr rfl fun j _ ↦ by
          rw [abs_mul, abs_of_nonneg (hAnn iMax j)]
      _ ≤ ∑ j : Fin n, A iMax j * |v iMax| := Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (hiMax j (Finset.mem_univ j)) (hAnn iMax j)
      _ = (∑ j : Fin n, A iMax j) * |v iMax| := (Finset.sum_mul _ _ _).symm
  have hlt : (∑ j : Fin n, A iMax j) * |v iMax| < 1 * |v iMax| :=
    mul_lt_mul_of_pos_right (hrow iMax) hv_pos
  linarith

private lemma inv_one_add_mulVec_bound {n : ℕ} [NeZero n] {S : Matrix (Fin n) (Fin n) ℝ}
    (hSnn : ∀ i j : Fin n, 0 ≤ S i j) (hSrow : ∀ i : Fin n, (∑ j : Fin n, S i j) ≤ 1)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hUnit : IsUnit (1 + r • S))
    (v : Fin n → ℝ) {B : ℝ} (hvB : ∀ i : Fin n, |v i| ≤ B) :
    ∀ i : Fin n,
      v i - (r / (1 - r)) * B ≤ ((1 + r • S)⁻¹ *ᵥ v) i := by
  let w := (1 + r • S)⁻¹ *ᵥ v
  have hw_eq : w + r • (S *ᵥ w) = v := by
    have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hUnit
    have hmul : (1 + r • S) *ᵥ w = v := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
    simpa [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec] using hmul
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨0, Finset.mem_univ 0⟩
  obtain ⟨iMax, _, hiMax⟩ := Finset.univ.exists_max_image (fun i ↦ |w i|) hne
  have hS_bound : ∀ i : Fin n, |(S *ᵥ w) i| ≤ |w iMax| := fun i ↦ by
    calc |(S *ᵥ w) i| = |∑ j : Fin n, S i j * w j| := rfl
      _ ≤ ∑ j : Fin n, |S i j * w j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin n, S i j * |w j| := Finset.sum_congr rfl fun j _ ↦ by
          rw [abs_mul, abs_of_nonneg (hSnn i j)]
      _ ≤ ∑ j : Fin n, S i j * |w iMax| := Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (hiMax j (Finset.mem_univ j)) (hSnn i j)
      _ = (∑ j : Fin n, S i j) * |w iMax| := (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * |w iMax| := mul_le_mul_of_nonneg_right (hSrow i) (abs_nonneg _)
      _ = |w iMax| := one_mul _
  have hwMax : |w iMax| ≤ B / (1 - r) := by
    have h1 : w iMax = v iMax - r * (S *ᵥ w) iMax := by
      have h0 := congrFun hw_eq iMax
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h0
      linarith
    have h2 : |w iMax| ≤ |v iMax| + r * |(S *ᵥ w) iMax| := by
      rw [h1]
      exact (abs_sub _ _).trans (by rw [abs_mul, abs_of_pos hr0])
    have h3 : (1 - r) * |w iMax| ≤ B := by
      nlinarith [hvB iMax, hS_bound iMax]
    exact (le_div_iff₀ (sub_pos.mpr hr1)).mpr (by linarith)
  intro i
  have hi_eq : w i = v i - r * (S *ᵥ w) i := by
    have h0 := congrFun hw_eq i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h0
    linarith
  have hSw_le : (S *ᵥ w) i ≤ B / (1 - r) :=
    (le_abs_self _).trans ((hS_bound i).trans hwMax)
  have hrSw : r * (S *ᵥ w) i ≤ (r / (1 - r)) * B := by
    have : r * (B / (1 - r)) = (r / (1 - r)) * B := by ring
    nlinarith
  linarith

/-- General `κ = 1` criterion for `SatisfiesTSMatrixConds`: if row `0` of `A, Adot` is zero,
`Adot, bdot` vanish outside column `0`, all remaining entries of `A, b` and column `0` of
`Adot, bdot` are at least `eps`, and `2 * r + r / (1 - r) < eps` with `0 < r < 1 / 2`, then
`SatisfiesTSMatrixConds M 1 r`. -/
theorem satisfiesTSMatrixConds_one_of_pos_bound {s : ℕ} [NeZero s] {M : MDRKMethod s}
    {eps r : ℝ} (hr0 : 0 < r) (hr_half : r < 1 / 2)
    (heps : 2 * r + r / (1 - r) < eps)
    (hA_row0 : ∀ j : Fin s, M.A 0 j = 0)
    (hAd_row0 : ∀ j : Fin s, M.Adot 0 j = 0)
    (hAd_col : ∀ i (j : Fin s), j ≠ 0 → M.Adot i j = 0)
    (hbd_col : ∀ j : Fin s, j ≠ 0 → M.bdot j = 0)
    (hAlb : ∀ i (j : Fin s), i ≠ 0 → eps ≤ M.A i j)
    (hblb : ∀ j : Fin s, eps ≤ M.b j)
    (hAdlb : ∀ i : Fin s, i ≠ 0 → eps ≤ M.Adot i 0)
    (hbdlb : eps ≤ M.bdot 0)
    (hAdle1 : ∀ i : Fin s, M.Adot i 0 ≤ 1)
    (hbdle1 : M.bdot 0 ≤ 1)
    (hArow : ∀ i : Fin s, (∑ j : Fin s, M.A i j) ≤ 1)
    (hbsum : (∑ j : Fin s, M.b j) = 1) :
    SatisfiesTSMatrixConds M 1 r := by
  have hr1 : r < 1 := by linarith
  have hr_div_pos : 0 < r / (1 - r) := div_pos hr0 (sub_pos.mpr hr1)
  have hr_div_lt1 : r / (1 - r) < 1 := (div_lt_one (sub_pos.mpr hr1)).mpr (by linarith)
  have heps_pos : 0 < eps := by linarith
  have hSnn : ∀ i j : Fin (s + 1), 0 ≤ M.augS i j := fun i j ↦ by
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · rw [M.augS_last_right]
    · rw [M.augS_last_castSucc]
      exact heps_pos.le.trans (hblb j')
    · rw [M.augS_last_right]
    · rw [M.augS_castSucc_castSucc]
      by_cases hi0 : i' = 0
      · subst hi0; rw [hA_row0]
      · exact heps_pos.le.trans (hAlb i' j' hi0)
  have hSrow : ∀ i : Fin (s + 1), (∑ j : Fin (s + 1), M.augS i j) ≤ 1 := fun i ↦ by
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i
    · rw [Fin.sum_univ_castSucc, M.augS_last_right]
      have hsub : ∑ j : Fin s, M.augS (Fin.last s) (Fin.castSucc j) = ∑ j : Fin s, M.b j :=
        Finset.sum_congr rfl fun j _ ↦ M.augS_last_castSucc j
      rw [hsub, hbsum, add_zero]
    · rw [Fin.sum_univ_castSucc, M.augS_last_right]
      have hsub : ∑ j : Fin s, M.augS (Fin.castSucc i') (Fin.castSucc j) =
          ∑ j : Fin s, M.A i' j :=
        Finset.sum_congr rfl fun j _ ↦ M.augS_castSucc_castSucc i' j
      rw [hsub, add_zero]
      exact hArow i'
  have hS_row0 : ∀ j : Fin (s + 1), M.augS 0 j = 0 := fun j ↦ by
    refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · rw [M.augS_last_right]
    · rw [← Fin.castSucc_zero, M.augS_castSucc_castSucc, hA_row0]
  have hSd_row0 : ∀ j : Fin (s + 1), M.augSdot 0 j = 0 := fun j ↦ by
    refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · rw [M.augSdot_last_right]
    · rw [← Fin.castSucc_zero, M.augSdot_castSucc_castSucc, hAd_row0]
  have hSd_nn : ∀ i j : Fin (s + 1), 0 ≤ M.augSdot i j := fun i j ↦ by
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · rw [M.augSdot_last_right]
    · rw [M.augSdot_last_castSucc]
      by_cases hj0 : j' = 0
      · subst hj0; exact heps_pos.le.trans hbdlb
      · rw [hbd_col j' hj0]
    · rw [M.augSdot_last_right]
    · rw [M.augSdot_castSucc_castSucc]
      by_cases hi0 : i' = 0
      · subst hi0; rw [hAd_row0]
      · by_cases hj0 : j' = 0
        · subst hj0; exact heps_pos.le.trans (hAdlb i' hi0)
        · rw [hAd_col i' j' hj0]
  have hSd_le1 : ∀ i j : Fin (s + 1), M.augSdot i j ≤ 1 := fun i j ↦ by
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · rw [M.augSdot_last_right]; norm_num
    · rw [M.augSdot_last_castSucc]
      by_cases hj0 : j' = 0
      · subst hj0; exact hbdle1
      · rw [hbd_col j' hj0]; norm_num
    · rw [M.augSdot_last_right]; norm_num
    · rw [M.augSdot_castSucc_castSucc]
      by_cases hj0 : j' = 0
      · subst hj0; exact hAdle1 i'
      · rw [hAd_col i' j' hj0]; norm_num
  have hS_le1 : ∀ i j : Fin (s + 1), M.augS i j ≤ 1 := fun i j ↦
    (Finset.single_le_sum (fun k _ ↦ hSnn i k) (Finset.mem_univ j)).trans (hSrow i)
  have hUnit : IsUnit (1 + r • M.augS) :=
    isUnit_one_add_of_row_sum_lt (fun i j ↦ mul_nonneg hr0.le (hSnn i j)) fun i ↦ by
      simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left (hSrow i) hr0.le).trans_lt (by linarith)
  have hinv_row0 : ∀ (v : Fin (s + 1) → ℝ), ((1 + r • M.augS)⁻¹ *ᵥ v) 0 = v 0 := fun v ↦ by
    have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hUnit
    have hmul : ((1 + r • M.augS) *ᵥ ((1 + r • M.augS)⁻¹ *ᵥ v)) 0 = v 0 := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec] at hmul
    have hS0 : (M.augS *ᵥ ((1 + r • M.augS)⁻¹ *ᵥ v)) 0 = 0 := by
      simp [Matrix.mulVec, dotProduct, hS_row0]
    dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hmul
    rw [hS0, mul_zero, add_zero] at hmul
    exact hmul
  rw [satisfiesTSMatrixConds_iff]
  have hL_eq : (1 + r • M.augS + ((2 * r ^ 2 / (1 : ℝ) ^ 2) * (1 - 1)) • M.augSdot) =
      1 + r • M.augS := by
    simp
  rw [hL_eq]
  refine ⟨one_pos, hr0, hUnit, ?_, ?_, ?_⟩
  · intro i
    have hb := inv_one_add_mulVec_bound hSnn hSrow hr0 hr1 hUnit (1 : Fin (s + 1) → ℝ)
      (B := 1) (fun k ↦ by norm_num) i
    simp only [Pi.one_apply, mul_one] at hb
    linarith
  · intro i j
    refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · have hcol : (M.augS - (2 * r / 1) • M.augSdot) *ᵥ Pi.single (Fin.last s) (1 : ℝ) = 0 := by
        ext k
        simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
          Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte, Pi.zero_apply]
        rw [M.augS_last_right, M.augSdot_last_right, mul_zero, sub_zero]
      have hmul_col :
          ((r • ((1 + r • M.augS)⁻¹ * (M.augS - (2 * r / 1) • M.augSdot))) *ᵥ
            Pi.single (Fin.last s) (1 : ℝ)) i = 0 := by
        rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hcol, Matrix.mulVec_zero, smul_zero]; rfl
      simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hmul_col
      rw [hmul_col]
    · let col : Fin (s + 1) → ℝ := fun k ↦ (M.augS - (2 * r / 1) • M.augSdot) k (Fin.castSucc j')
      have hcol_eq : ((1 + r • M.augS)⁻¹ * (M.augS - (2 * r / 1) • M.augSdot)) i
          (Fin.castSucc j') = ((1 + r • M.augS)⁻¹ *ᵥ col) i := by
        simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, col]
      simp only [Matrix.smul_apply, smul_eq_mul, hcol_eq]
      refine mul_nonneg hr0.le ?_
      by_cases hi0 : i = 0
      · subst hi0
        rw [hinv_row0 col]
        simp [col, hS_row0, hSd_row0]
      · have hcol_abs : ∀ k : Fin (s + 1), |col k| ≤ 1 := fun k ↦ by
          dsimp [col]
          rw [div_one]
          have h1 := hSnn k (Fin.castSucc j')
          have h2 := hS_le1 k (Fin.castSucc j')
          have h3 := hSd_nn k (Fin.castSucc j')
          have h4 := hSd_le1 k (Fin.castSucc j')
          rw [abs_le]
          constructor <;> nlinarith
        have hcol_lb : eps - 2 * r ≤ col i := by
          dsimp [col]
          rw [div_one]
          have hS_lb_i : eps ≤ M.augS i (Fin.castSucc j') := by
            rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl
            · have hi'0 : i' ≠ 0 := fun h ↦ hi0 (by rw [h, Fin.castSucc_zero])
              rw [M.augS_castSucc_castSucc]
              exact hAlb i' j' hi'0
            · rw [M.augS_last_castSucc]
              exact hblb j'
          have hSd_ub_i : M.augSdot i (Fin.castSucc j') ≤ 1 := hSd_le1 i (Fin.castSucc j')
          nlinarith
        have hb := inv_one_add_mulVec_bound hSnn hSrow hr0 hr1 hUnit col hcol_abs i
        linarith
  · intro i j
    have hcoeff : 0 ≤ 2 * r ^ 2 / (1 : ℝ) ^ 2 := by positivity
    simp only [Matrix.smul_apply, smul_eq_mul]
    refine mul_nonneg hcoeff ?_
    by_cases hj0 : j = 0
    · subst hj0
      let col0 : Fin (s + 1) → ℝ := fun k ↦ M.augSdot k 0
      have hcol0_eq : ((1 + r • M.augS)⁻¹ * M.augSdot) i 0 = ((1 + r • M.augS)⁻¹ *ᵥ col0) i := by
        simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, col0]
      rw [hcol0_eq]
      by_cases hi0 : i = 0
      · subst hi0
        rw [hinv_row0 col0]
        simp [col0, hSd_row0]
      · have hcol0_abs : ∀ k : Fin (s + 1), |col0 k| ≤ 1 := fun k ↦ by
          dsimp [col0]
          rw [abs_of_nonneg (hSd_nn k 0)]
          exact hSd_le1 k 0
        have hcol0_lb : eps ≤ col0 i := by
          dsimp [col0]
          rw [← Fin.castSucc_zero]
          rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl
          · have hi'0 : i' ≠ 0 := fun h ↦ hi0 (by rw [h, Fin.castSucc_zero])
            rw [M.augSdot_castSucc_castSucc]
            exact hAdlb i' hi'0
          · rw [M.augSdot_last_castSucc]
            exact hbdlb
        have hb := inv_one_add_mulVec_bound hSnn hSrow hr0 hr1 hUnit col0 hcol0_abs i
        linarith
    · have hcol_zero : M.augSdot *ᵥ Pi.single j (1 : ℝ) = 0 := by
        ext k
        simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.zero_apply]
        rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
        · have hj'0 : j' ≠ 0 := fun h ↦ hj0 (by rw [h, Fin.castSucc_zero])
          refine Fin.lastCases ?_ (fun k' ↦ ?_) k
          · rw [M.augSdot_last_castSucc, hbd_col j' hj'0]
          · rw [M.augSdot_castSucc_castSucc, hAd_col k' j' hj'0]
        · rw [M.augSdot_last_right]
      have hmul : (((1 + r • M.augS)⁻¹ * M.augSdot) *ᵥ Pi.single j (1 : ℝ)) i = 0 := by
        rw [← Matrix.mulVec_mulVec, hcol_zero, Matrix.mulVec_zero]; rfl
      simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hmul
      rw [hmul]

end GeneralCriteria

section Witness

private def witnessAq1 : Fin 7 → ℚ :=
  ![(1117723 : ℚ) / 9000000,
    (21571 : ℚ) / 562500,
    (36781 : ℚ) / 9000000,
    (1 : ℚ) / 100000,
    (1 : ℚ) / 100000,
    (1 : ℚ) / 100000,
    (1 : ℚ) / 100000]

private def witnessAq2 : Fin 7 → ℚ :=
  ![(463201580340718453307 : ℚ) / 8352335349570987000000,
    (232389100078723744903 : ℚ) / 1044041918696373375000,
    (461463308805837747989 : ℚ) / 8352335349570987000000,
    (1 : ℚ) / 100000,
    (1 : ℚ) / 100000,
    (1 : ℚ) / 100000,
    (1 : ℚ) / 100000]

private def witnessAq3 : Fin 7 → ℚ :=
  ![(87326380860603211164448311941728712262963473955839 : ℚ) /
      536168932277866451586917891530821635122752000000000,
    (1 : ℚ) / 100000,
    (13815445695699097081437224888909441008136573402191 : ℚ) /
      44680744356488870965576490960901802926896000000000,
    (439852006724685170803817358859535901552334964603 : ℚ) /
      16755279133683326612091184110338176097586000000000,
    (293795882260862730831390712172579900681747930191 : ℚ) /
      178722977425955483862305963843607211707584000000000,
    (1 : ℚ) / 100000,
    (1 : ℚ) / 100000]

private def witnessAq4 : Fin 7 → ℚ :=
  ![(279740644231325075474111344644282647163985777074027182243659 : ℚ) /
      1389057331270296583540498367768953357741573673576424000000000,
    (1 : ℚ) / 100000,
    (19500906304796588625170684593163813631071777154109798705627 : ℚ) /
      115754777605858048628374863980746113145131139464702000000000,
    (12178009760924977477015759064150950105601704836843279747991 : ℚ) /
      43408041602196768235640573992779792429424177299263250000000,
    (2556257049993042852367415818022648248135347841436111259227 : ℚ) /
      463019110423432194513499455922984452580524557858808000000000,
    (27039334011076527838415525771427640943 : ℚ) /
      2521793871942474680742144756575812500000,
    (1 : ℚ) / 100000]

private def witnessAq5 : Fin 7 → ℚ :=
  ![(377371816451385082561275674317365750128386614275674509953243 : ℚ) /
      3704152883387457556107995647383875620644196462870464000000000,
    (2027910262118808193583902184275598183730712071138661 : ℚ) /
      24824598951749898173135019384261931739487822528000000,
    (12394347423313644794010946536863392355975202161923440238871 : ℚ) /
      37041528833874575561079956473838756206441964628704640000000,
    (1 : ℚ) / 100000,
    (12921161247913391760465938269365879319053603127493713563419 : ℚ) /
      49388705111832767414773275298451674941922619504939520000000,
    (8259823338087189303569043808825884996408876242858438159593 : ℚ) /
      154339703474477398171166485307661484193508185952936000000000,
    (1 : ℚ) / 100000]

private def witnessAq6 : Fin 7 → ℚ :=
  ![(17723006097068116012618100084459283902612850951700698557469401 : ℚ) /
      261219948130552996404699276383217061997512604725344180000000000,
    (474086794275443282736441999509112446490148432875194041 : ℚ) /
      2334201873657594592112834461547962192726841090480000000,
    (849680274294264781047160492837683155004073383987071280152233 : ℚ) /
      8707331604351766546823309212773902066583753490844806000000000,
    (1870990408567857654660818647895997884217849952073158411640663 : ℚ) /
      6530498703263824910117481909580426549937815118133604500000000,
    (114682203771757191383751080989486799145936461473226139671999 : ℚ) /
      17414663208703533093646618425547804133167506981689612000000000,
    (13690309970199878956771796834821277312761203686818965075279559 : ℚ) /
      43536658021758832734116546063869510332918767454224030000000000,
    (48593251 : ℚ) / 2031000000]

private def witnessAq : Matrix (Fin 7) (Fin 7) ℚ :=
  Matrix.of ![0, witnessAq1, witnessAq2, witnessAq3, witnessAq4, witnessAq5, witnessAq6]

private def witnessAdotCol0 : Fin 7 → ℚ :=
  ![0,
    (54947 : ℚ) / 9000000,
    (10536010850754947 : ℚ) / 928037261063443000000,
    (2061693250587336299530119680893294849447198028603 : ℚ) /
      268084466138933225793458945765410817561376000000000,
    (9143687763152099731610139629013802596584409671477182915831 : ℚ) /
      694528665635148291770249183884476678870786836788212000000000,
    (375914257864567261215465021727479792224189221769521880533 : ℚ) /
      123471762779581918536933188246129187354806548762348800000000,
    (1 : ℚ) / 100000]

private def witnessAdotq : Matrix (Fin 7) (Fin 7) ℚ :=
  Matrix.of fun i j ↦ if j = 0 then witnessAdotCol0 i else 0

private def witnessBq : Fin 7 → ℚ :=
  ![(9647 : ℚ) / 134400,
    (45 : ℚ) / 224,
    (459 : ℚ) / 4480,
    (439 : ℚ) / 1680,
    (603 : ℚ) / 8960,
    (1377 : ℚ) / 5600,
    (677 : ℚ) / 13440]

private def witnessBdotq : Fin 7 → ℚ :=
  ![(1 : ℚ) / 640, 0, 0, 0, 0, 0, 0]

private def qVec7 (f : Fin 7 → ℚ) : ℚ :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6

private lemma sum_fin7_eq (f : Fin 7 → ℚ) : (∑ j : Fin 7, f j) = qVec7 f := by
  rw [Fin.sum_univ_seven]; rfl

private def qMulVec7 (M : Matrix (Fin 7) (Fin 7) ℚ) (v : Fin 7 → ℚ) (i : Fin 7) : ℚ :=
  qVec7 (fun j ↦ M i j * v j)

private def qDot7 (u v : Fin 7 → ℚ) : ℚ :=
  qVec7 (fun i ↦ u i * v i)

private lemma mulVec_eq_qMulVec7 (M : Matrix (Fin 7) (Fin 7) ℚ) (v : Fin 7 → ℚ) :
    M *ᵥ v = qMulVec7 M v := by
  ext i
  rw [Matrix.mulVec, dotProduct]
  exact sum_fin7_eq _

private lemma dotProduct_eq_qDot7 (u v : Fin 7 → ℚ) :
    u ⬝ᵥ v = qDot7 u v :=
  sum_fin7_eq _

private def witnessCq : Fin 7 → ℚ := qMulVec7 witnessAq 1
private def witnessCdotq : Fin 7 → ℚ := qMulVec7 witnessAdotq 1
private def witnessT4q : Fin 7 → ℚ :=
  fun i ↦ qMulVec7 witnessAq (witnessCq ^ 3) i - (1 / 4 : ℚ) * witnessCq i ^ 4
private def witnessT5q : Fin 7 → ℚ :=
  fun i ↦ qMulVec7 witnessAq (witnessCq ^ 4) i - (1 / 5 : ℚ) * witnessCq i ^ 5
private def witnessT6q : Fin 7 → ℚ :=
  fun i ↦ qMulVec7 witnessAq (witnessCq ^ 5) i - (1 / 6 : ℚ) * witnessCq i ^ 6

private lemma witnessAq_props :
    (∀ j : Fin 7, witnessAq 0 j = 0) ∧
    (∀ j : Fin 7, witnessAdotq 0 j = 0) ∧
    (∀ i j : Fin 7, j ≠ 0 → witnessAdotq i j = 0) ∧
    (∀ j : Fin 7, j ≠ 0 → witnessBdotq j = 0) ∧
    (∀ i j : Fin 7, i ≠ 0 → (1 / 100000 : ℚ) ≤ witnessAq i j) ∧
    (∀ j : Fin 7, (1 / 100000 : ℚ) ≤ witnessBq j) ∧
    (∀ i : Fin 7, i ≠ 0 → (1 / 100000 : ℚ) ≤ witnessAdotq i 0) ∧
    ((1 / 100000 : ℚ) ≤ witnessBdotq 0) ∧
    (∀ i : Fin 7, witnessAdotq i 0 ≤ 1) ∧
    (witnessBdotq 0 ≤ 1) ∧
    (∀ i : Fin 7, (∑ j : Fin 7, witnessAq i j) ≤ 1) ∧
    ((∑ j : Fin 7, witnessBq j) = 1) := by
  simp only [sum_fin7_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j; simp [witnessAq]
  · intro j; simp [witnessAdotq, witnessAdotCol0]
  · intro i j hj; simp [witnessAdotq, hj]
  · intro j hj; fin_cases j
    · exact absurd rfl hj
    all_goals norm_num [witnessBdotq]
  · intro i j hi; fin_cases i
    · exact absurd rfl hi
    · fin_cases j <;> norm_num [witnessAq, witnessAq1]
    · fin_cases j <;> norm_num [witnessAq, witnessAq2]
    · fin_cases j <;> norm_num [witnessAq, witnessAq3]
    · fin_cases j <;> norm_num [witnessAq, witnessAq4]
    · fin_cases j <;> norm_num [witnessAq, witnessAq5]
    · fin_cases j <;> norm_num [witnessAq, witnessAq6]
  · intro j; fin_cases j <;> norm_num [witnessBq]
  · intro i hi; fin_cases i
    · exact absurd rfl hi
    all_goals norm_num [witnessAdotq, witnessAdotCol0]
  · norm_num [witnessBdotq]
  · intro i; fin_cases i <;> norm_num [witnessAdotq, witnessAdotCol0]
  · norm_num [witnessBdotq]
  · intro i; fin_cases i
    · norm_num [qVec7, witnessAq]
    · norm_num [qVec7, witnessAq, witnessAq1]
    · norm_num [qVec7, witnessAq, witnessAq2]
    · norm_num [qVec7, witnessAq, witnessAq3]
    · norm_num [qVec7, witnessAq, witnessAq4]
    · norm_num [qVec7, witnessAq, witnessAq5]
    · norm_num [qVec7, witnessAq, witnessAq6]
  · norm_num [qVec7, witnessBq]

private lemma witnessCq_eq : witnessCq = fun i : Fin 7 ↦ (i.1 : ℚ) / 6 := by
  ext i; fin_cases i
  · norm_num [witnessCq, qMulVec7, qVec7, witnessAq]
  · norm_num [witnessCq, qMulVec7, qVec7, witnessAq, witnessAq1]
  · norm_num [witnessCq, qMulVec7, qVec7, witnessAq, witnessAq2]
  · norm_num [witnessCq, qMulVec7, qVec7, witnessAq, witnessAq3]
  · norm_num [witnessCq, qMulVec7, qVec7, witnessAq, witnessAq4]
  · norm_num [witnessCq, qMulVec7, qVec7, witnessAq, witnessAq5]
  · norm_num [witnessCq, qMulVec7, qVec7, witnessAq, witnessAq6]

private lemma qDot7_qMulVec7 (u : Fin 7 → ℚ) (M : Matrix (Fin 7) (Fin 7) ℚ) (v : Fin 7 → ℚ) :
    qDot7 u (qMulVec7 M v) = qDot7 (fun j ↦ qVec7 (fun i ↦ u i * M i j)) v := by
  simp only [qDot7, qMulVec7, qVec7]
  ring

private lemma qDot7_mul_left (u w v : Fin 7 → ℚ) :
    qDot7 u (w * v) = qDot7 (u * w) v := by
  simp only [qDot7, qVec7, Pi.mul_apply]; ring

private lemma witnessCond_C2 :
    (fun i ↦ qMulVec7 witnessAq witnessCq i + witnessCdotq i) =
      (fun i ↦ (1 / 2 : ℚ) * witnessCq i ^ 2) := by
  rw [witnessCq_eq]
  ext i; fin_cases i
  · norm_num [qMulVec7, witnessCdotq, qVec7, witnessAq, witnessAdotq, witnessAdotCol0]
  · norm_num [qMulVec7, witnessCdotq, qVec7, witnessAq, witnessAq1, witnessAdotq, witnessAdotCol0]
  · norm_num [qMulVec7, witnessCdotq, qVec7, witnessAq, witnessAq2, witnessAdotq, witnessAdotCol0]
  · norm_num [qMulVec7, witnessCdotq, qVec7, witnessAq, witnessAq3, witnessAdotq, witnessAdotCol0]
  · norm_num [qMulVec7, witnessCdotq, qVec7, witnessAq, witnessAq4, witnessAdotq, witnessAdotCol0]
  · norm_num [qMulVec7, witnessCdotq, qVec7, witnessAq, witnessAq5, witnessAdotq, witnessAdotCol0]
  · norm_num [qMulVec7, witnessCdotq, qVec7, witnessAq, witnessAq6, witnessAdotq, witnessAdotCol0]

private lemma witnessCond_C3 :
    qMulVec7 witnessAq (witnessCq ^ 2) = (fun i ↦ (1 / 3 : ℚ) * witnessCq i ^ 3) := by
  rw [witnessCq_eq]
  ext i; fin_cases i
  · norm_num [qMulVec7, qVec7, witnessAq]
  · norm_num [qMulVec7, qVec7, witnessAq, witnessAq1]
  · norm_num [qMulVec7, qVec7, witnessAq, witnessAq2]
  · norm_num [qMulVec7, qVec7, witnessAq, witnessAq3]
  · norm_num [qMulVec7, qVec7, witnessAq, witnessAq4]
  · norm_num [qMulVec7, qVec7, witnessAq, witnessAq5]
  · norm_num [qMulVec7, qVec7, witnessAq, witnessAq6]

private lemma witnessCond_B :
    qDot7 witnessBq 1 = 1 ∧
    qDot7 witnessBq witnessCq + qDot7 witnessBdotq 1 = 1 / 2 ∧
    qDot7 witnessBq (witnessCq ^ 2) = 1 / 3 ∧
    qDot7 witnessBq (witnessCq ^ 3) = 1 / 4 ∧
    qDot7 witnessBq (witnessCq ^ 4) = 1 / 5 ∧
    qDot7 witnessBq (witnessCq ^ 5) = 1 / 6 ∧
    qDot7 witnessBq (witnessCq ^ 6) = 1 / 7 := by
  rw [witnessCq_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [qDot7, qVec7, witnessBq, witnessBdotq]

private lemma witnessT4q_eq :
    witnessT4q = fun i ↦ qMulVec7 witnessAq (witnessCq ^ 3) i - (1 / 4 : ℚ) * witnessCq i ^ 4 :=
  rfl

private lemma witnessT5q_eq :
    witnessT5q = fun i ↦ qMulVec7 witnessAq (witnessCq ^ 4) i - (1 / 5 : ℚ) * witnessCq i ^ 5 :=
  rfl

private lemma witnessT6q_eq :
    witnessT6q = fun i ↦ qMulVec7 witnessAq (witnessCq ^ 5) i - (1 / 6 : ℚ) * witnessCq i ^ 6 :=
  rfl

private lemma witnessCond_t4_0 : qDot7 witnessBq witnessT4q = 0 := by
  rw [witnessT4q_eq, witnessCq_eq]
  norm_num [qDot7, qMulVec7, qVec7, witnessBq, witnessAq, witnessAq1, witnessAq2, witnessAq3,
    witnessAq4, witnessAq5, witnessAq6]

private lemma witnessCond_t4_1 : qDot7 witnessBq (witnessCq * witnessT4q) = 0 := by
  rw [witnessT4q_eq, witnessCq_eq]
  norm_num [qDot7, qMulVec7, qVec7, witnessBq, witnessAq, witnessAq1, witnessAq2, witnessAq3,
    witnessAq4, witnessAq5, witnessAq6]

private lemma witnessCond_t4_2 : qDot7 witnessBq (witnessCq ^ 2 * witnessT4q) = 0 := by
  rw [witnessT4q_eq, witnessCq_eq]
  norm_num [qDot7, qMulVec7, qVec7, witnessBq, witnessAq, witnessAq1, witnessAq2, witnessAq3,
    witnessAq4, witnessAq5, witnessAq6]

private lemma witnessCond_t5_0 : qDot7 witnessBq witnessT5q = 0 := by
  rw [witnessT5q_eq, witnessCq_eq]
  norm_num [qDot7, qMulVec7, qVec7, witnessBq, witnessAq, witnessAq1, witnessAq2, witnessAq3,
    witnessAq4, witnessAq5, witnessAq6]

private lemma witnessCond_t5_1 : qDot7 witnessBq (witnessCq * witnessT5q) = 0 := by
  rw [witnessT5q_eq, witnessCq_eq]
  norm_num [qDot7, qMulVec7, qVec7, witnessBq, witnessAq, witnessAq1, witnessAq2, witnessAq3,
    witnessAq4, witnessAq5, witnessAq6]

private lemma witnessCond_t6_0 : qDot7 witnessBq witnessT6q = 0 := by
  rw [witnessT6q_eq, witnessCq_eq]
  norm_num [qDot7, qMulVec7, qVec7, witnessBq, witnessAq, witnessAq1, witnessAq2, witnessAq3,
    witnessAq4, witnessAq5, witnessAq6]

private lemma witnessCond_At4_0 : qDot7 witnessBq (qMulVec7 witnessAq witnessT4q) = 0 := by
  rw [qDot7_qMulVec7, witnessT4q_eq, witnessCq_eq]
  norm_num [qDot7, qMulVec7, qVec7, witnessBq, witnessAq, witnessAq1, witnessAq2, witnessAq3,
    witnessAq4, witnessAq5, witnessAq6]

private lemma witnessCond_At4_1 :
    qDot7 witnessBq (witnessCq * qMulVec7 witnessAq witnessT4q) = 0 := by
  rw [qDot7_mul_left, qDot7_qMulVec7, witnessT4q_eq, witnessCq_eq]
  norm_num [qDot7, qMulVec7, qVec7, witnessBq, witnessAq, witnessAq1, witnessAq2, witnessAq3,
    witnessAq4, witnessAq5, witnessAq6]

private lemma witnessCond_Act4 :
    qDot7 witnessBq (qMulVec7 witnessAq (witnessCq * witnessT4q)) = 0 := by
  rw [qDot7_qMulVec7, witnessT4q_eq, witnessCq_eq]
  norm_num [qDot7, qMulVec7, qVec7, witnessBq, witnessAq, witnessAq1, witnessAq2, witnessAq3,
    witnessAq4, witnessAq5, witnessAq6]

private lemma witnessCond_AAt4 :
    qDot7 witnessBq (qMulVec7 witnessAq (qMulVec7 witnessAq witnessT4q)) = 0 := by
  rw [qDot7_qMulVec7, qDot7_qMulVec7, witnessT4q_eq, witnessCq_eq]
  norm_num [qDot7, qMulVec7, qVec7, witnessBq, witnessAq, witnessAq1, witnessAq2, witnessAq3,
    witnessAq4, witnessAq5, witnessAq6]

private lemma witnessCond_At5 : qDot7 witnessBq (qMulVec7 witnessAq witnessT5q) = 0 := by
  rw [qDot7_qMulVec7, witnessT5q_eq, witnessCq_eq]
  norm_num [qDot7, qMulVec7, qVec7, witnessBq, witnessAq, witnessAq1, witnessAq2, witnessAq3,
    witnessAq4, witnessAq5, witnessAq6]

private lemma witnessAq_order_conds :
    (fun i ↦ qMulVec7 witnessAq witnessCq i + witnessCdotq i) =
      (fun i ↦ (1 / 2 : ℚ) * witnessCq i ^ 2) ∧
    qMulVec7 witnessAq (witnessCq ^ 2) = (fun i ↦ (1 / 3 : ℚ) * witnessCq i ^ 3) ∧
    qDot7 witnessBq 1 = 1 ∧
    qDot7 witnessBq witnessCq + qDot7 witnessBdotq 1 = 1 / 2 ∧
    qDot7 witnessBq (witnessCq ^ 2) = 1 / 3 ∧
    qDot7 witnessBq (witnessCq ^ 3) = 1 / 4 ∧
    qDot7 witnessBq (witnessCq ^ 4) = 1 / 5 ∧
    qDot7 witnessBq (witnessCq ^ 5) = 1 / 6 ∧
    qDot7 witnessBq (witnessCq ^ 6) = 1 / 7 ∧
    qDot7 witnessBq witnessT4q = 0 ∧
    qDot7 witnessBq (witnessCq * witnessT4q) = 0 ∧
    qDot7 witnessBq (witnessCq ^ 2 * witnessT4q) = 0 ∧
    qDot7 witnessBq witnessT5q = 0 ∧
    qDot7 witnessBq (witnessCq * witnessT5q) = 0 ∧
    qDot7 witnessBq witnessT6q = 0 ∧
    qDot7 witnessBq (qMulVec7 witnessAq witnessT4q) = 0 ∧
    qDot7 witnessBq (witnessCq * qMulVec7 witnessAq witnessT4q) = 0 ∧
    qDot7 witnessBq (qMulVec7 witnessAq (witnessCq * witnessT4q)) = 0 ∧
    qDot7 witnessBq (qMulVec7 witnessAq (qMulVec7 witnessAq witnessT4q)) = 0 ∧
    qDot7 witnessBq (qMulVec7 witnessAq witnessT5q) = 0 :=
  ⟨witnessCond_C2, witnessCond_C3, witnessCond_B.1, witnessCond_B.2.1, witnessCond_B.2.2.1,
    witnessCond_B.2.2.2.1, witnessCond_B.2.2.2.2.1, witnessCond_B.2.2.2.2.2.1,
    witnessCond_B.2.2.2.2.2.2, witnessCond_t4_0, witnessCond_t4_1, witnessCond_t4_2,
    witnessCond_t5_0, witnessCond_t5_1, witnessCond_t6_0, witnessCond_At4_0, witnessCond_At4_1,
    witnessCond_Act4, witnessCond_AAt4, witnessCond_At5⟩

/-- Seven-stage implicit two-derivative Runge–Kutta method with exact rational coefficients
providing a counterexample to extending Theorem 3's order barrier (`p ≤ 6`) without `IsExplicit`. -/
noncomputable def implicit7Order7TSWitness : MDRKMethod 7 where
  A := witnessAq.map ((↑) : ℚ → ℝ)
  Adot := witnessAdotq.map ((↑) : ℚ → ℝ)
  b := fun i ↦ (witnessBq i : ℝ)
  bdot := fun i ↦ (witnessBdotq i : ℝ)

private lemma cast_mulVec {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) (v : Fin n → ℚ) :
    (M.map ((↑) : ℚ → ℝ)) *ᵥ (fun j ↦ (v j : ℝ)) = fun i ↦ ((M *ᵥ v) i : ℝ) := by
  ext i; simp [Matrix.mulVec, dotProduct]

private lemma cast_dotProduct {n : ℕ} (u v : Fin n → ℚ) :
    (fun i ↦ (u i : ℝ)) ⬝ᵥ (fun i ↦ (v i : ℝ)) = ((u ⬝ᵥ v : ℚ) : ℝ) := by
  simp [dotProduct]

private lemma implicit7_c_eq :
    implicit7Order7TSWitness.c = fun i ↦ (witnessCq i : ℝ) := by
  rw [MDRKMethod.c_eq_mulVec_one]
  have h1 : (1 : Fin 7 → ℝ) = fun j ↦ ((1 : Fin 7 → ℚ) j : ℝ) := by ext j; simp
  rw [h1, show implicit7Order7TSWitness.A = witnessAq.map ((↑) : ℚ → ℝ) from rfl, cast_mulVec,
    mulVec_eq_qMulVec7]
  rfl

private lemma implicit7_cdot_eq :
    implicit7Order7TSWitness.cdot = fun i ↦ (witnessCdotq i : ℝ) := by
  rw [MDRKMethod.cdot_eq_mulVec_one]
  have h1 : (1 : Fin 7 → ℝ) = fun j ↦ ((1 : Fin 7 → ℚ) j : ℝ) := by ext j; simp
  rw [h1, show implicit7Order7TSWitness.Adot = witnessAdotq.map ((↑) : ℚ → ℝ) from rfl,
    cast_mulVec, mulVec_eq_qMulVec7]
  rfl

private lemma implicit7_t4_eq :
    implicit7Order7TSWitness.A *ᵥ implicit7Order7TSWitness.c ^ 3 -
      (1 / 4 : ℝ) • implicit7Order7TSWitness.c ^ 4 = fun i ↦ (witnessT4q i : ℝ) := by
  ext i
  have h1 : implicit7Order7TSWitness.c ^ 3 = fun j ↦ ((witnessCq ^ 3) j : ℝ) := by
    ext j; simp [implicit7_c_eq]
  have h2 : implicit7Order7TSWitness.c ^ 4 = fun j ↦ ((witnessCq ^ 4) j : ℝ) := by
    ext j; simp [implicit7_c_eq]
  rw [h1, h2, show implicit7Order7TSWitness.A = witnessAq.map ((↑) : ℚ → ℝ) from rfl,
    cast_mulVec, mulVec_eq_qMulVec7]
  simp [witnessT4q]

private lemma implicit7_t5_eq :
    implicit7Order7TSWitness.A *ᵥ implicit7Order7TSWitness.c ^ 4 -
      (1 / 5 : ℝ) • implicit7Order7TSWitness.c ^ 5 = fun i ↦ (witnessT5q i : ℝ) := by
  ext i
  have h1 : implicit7Order7TSWitness.c ^ 4 = fun j ↦ ((witnessCq ^ 4) j : ℝ) := by
    ext j; simp [implicit7_c_eq]
  have h2 : implicit7Order7TSWitness.c ^ 5 = fun j ↦ ((witnessCq ^ 5) j : ℝ) := by
    ext j; simp [implicit7_c_eq]
  rw [h1, h2, show implicit7Order7TSWitness.A = witnessAq.map ((↑) : ℚ → ℝ) from rfl,
    cast_mulVec, mulVec_eq_qMulVec7]
  simp [witnessT5q]

private lemma implicit7_t6_eq :
    implicit7Order7TSWitness.A *ᵥ implicit7Order7TSWitness.c ^ 5 -
      (1 / 6 : ℝ) • implicit7Order7TSWitness.c ^ 6 = fun i ↦ (witnessT6q i : ℝ) := by
  ext i
  have h1 : implicit7Order7TSWitness.c ^ 5 = fun j ↦ ((witnessCq ^ 5) j : ℝ) := by
    ext j; simp [implicit7_c_eq]
  have h2 : implicit7Order7TSWitness.c ^ 6 = fun j ↦ ((witnessCq ^ 6) j : ℝ) := by
    ext j; simp [implicit7_c_eq]
  rw [h1, h2, show implicit7Order7TSWitness.A = witnessAq.map ((↑) : ℚ → ℝ) from rfl,
    cast_mulVec, mulVec_eq_qMulVec7]
  simp [witnessT6q]

/-- `implicit7Order7TSWitness` is genuinely implicit (`A 1 1 = 21571 / 562500 ≠ 0`). -/
theorem implicit7Order7TSWitness_not_isExplicit : ¬ implicit7Order7TSWitness.IsExplicit := by
  intro hExp
  have h0 := (MDRKMethod.isExplicit_iff.mp hExp 1 1 le_rfl).1
  have hne : ((21571 : ℚ) / 562500 : ℝ) ≠ 0 := by norm_num
  apply hne
  simp [implicit7Order7TSWitness, witnessAq, witnessAq1] at h0

/-- `implicit7Order7TSWitness` has exact B-series order `7` (`HasBSeriesOrder 7`). -/
theorem implicit7Order7TSWitness_hasBSeriesOrder_seven :
    implicit7Order7TSWitness.HasBSeriesOrder 7 := by
  have hp := witnessAq_props
  have hc := witnessAq_order_conds
  refine hasBSeriesOrder_seven_of_colZeroAdot
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro j; simp [implicit7Order7TSWitness, hp.1 j]
  · intro j; simp [implicit7Order7TSWitness, hp.2.1 j]
  · intro i j hj; simp [implicit7Order7TSWitness, hp.2.2.1 i j hj]
  · intro j hj; simp [implicit7Order7TSWitness, hp.2.2.2.1 j hj]
  · ext i
    rw [Pi.add_apply, implicit7_c_eq, implicit7_cdot_eq,
      show implicit7Order7TSWitness.A = witnessAq.map ((↑) : ℚ → ℝ) from rfl, cast_mulVec,
      mulVec_eq_qMulVec7]
    have hq := congrArg ((↑) : ℚ → ℝ) (congrFun hc.1 i)
    push_cast at hq
    simp only [Pi.smul_apply, Pi.pow_apply, smul_eq_mul]
    exact hq
  · ext i
    have hpow : implicit7Order7TSWitness.c ^ 2 = fun j ↦ ((witnessCq ^ 2) j : ℝ) := by
      ext j; simp [implicit7_c_eq]
    rw [hpow, show implicit7Order7TSWitness.A = witnessAq.map ((↑) : ℚ → ℝ) from rfl,
      cast_mulVec, mulVec_eq_qMulVec7]
    have hq := congrArg ((↑) : ℚ → ℝ) (congrFun hc.2.1 i)
    push_cast at hq
    rw [Pi.smul_apply, Pi.pow_apply, implicit7_c_eq, smul_eq_mul]
    exact hq
  · have h1 : (1 : Fin 7 → ℝ) = fun j ↦ ((1 : Fin 7 → ℚ) j : ℝ) := by ext j; simp
    rw [h1, show implicit7Order7TSWitness.b = fun i ↦ (witnessBq i : ℝ) from rfl,
      cast_dotProduct, dotProduct_eq_qDot7]
    exact_mod_cast hc.2.2.1
  · have h1 : (1 : Fin 7 → ℝ) = fun j ↦ ((1 : Fin 7 → ℚ) j : ℝ) := by ext j; simp
    rw [implicit7_c_eq, h1,
      show implicit7Order7TSWitness.b = fun i ↦ (witnessBq i : ℝ) from rfl,
      show implicit7Order7TSWitness.bdot = fun i ↦ (witnessBdotq i : ℝ) from rfl,
      cast_dotProduct, cast_dotProduct, dotProduct_eq_qDot7, dotProduct_eq_qDot7]
    have hq := congrArg ((↑) : ℚ → ℝ) hc.2.2.2.1
    push_cast at hq
    exact hq
  · intro k hk
    have hpow : implicit7Order7TSWitness.c ^ k = fun j ↦ ((witnessCq ^ k) j : ℝ) := by
      ext j; simp [implicit7_c_eq]
    rw [hpow, show implicit7Order7TSWitness.b = fun i ↦ (witnessBq i : ℝ) from rfl,
      cast_dotProduct, dotProduct_eq_qDot7]
    fin_cases hk
    · rw [hc.2.2.2.2.1]; norm_num
    · rw [hc.2.2.2.2.2.1]; norm_num
    · rw [hc.2.2.2.2.2.2.1]; norm_num
    · rw [hc.2.2.2.2.2.2.2.1]; norm_num
    · rw [hc.2.2.2.2.2.2.2.2.1]; norm_num
  · rw [implicit7_t4_eq,
      show implicit7Order7TSWitness.b = fun i ↦ (witnessBq i : ℝ) from rfl,
      cast_dotProduct, dotProduct_eq_qDot7]
    exact_mod_cast hc.2.2.2.2.2.2.2.2.2.1
  · rw [implicit7_t4_eq, implicit7_c_eq]
    have hmul : (fun i ↦ (witnessCq i : ℝ)) * (fun i ↦ (witnessT4q i : ℝ)) =
        fun i ↦ ((witnessCq * witnessT4q) i : ℝ) := by ext i; simp
    rw [hmul, show implicit7Order7TSWitness.b = fun i ↦ (witnessBq i : ℝ) from rfl,
      cast_dotProduct, dotProduct_eq_qDot7]
    exact_mod_cast hc.2.2.2.2.2.2.2.2.2.2.1
  · rw [implicit7_t4_eq, implicit7_c_eq]
    have hmul : (fun i ↦ (witnessCq i : ℝ)) ^ 2 * (fun i ↦ (witnessT4q i : ℝ)) =
        fun i ↦ ((witnessCq ^ 2 * witnessT4q) i : ℝ) := by ext i; simp
    rw [hmul, show implicit7Order7TSWitness.b = fun i ↦ (witnessBq i : ℝ) from rfl,
      cast_dotProduct, dotProduct_eq_qDot7]
    exact_mod_cast hc.2.2.2.2.2.2.2.2.2.2.2.1
  · rw [implicit7_t5_eq,
      show implicit7Order7TSWitness.b = fun i ↦ (witnessBq i : ℝ) from rfl,
      cast_dotProduct, dotProduct_eq_qDot7]
    exact_mod_cast hc.2.2.2.2.2.2.2.2.2.2.2.2.1
  · rw [implicit7_t5_eq, implicit7_c_eq]
    have hmul : (fun i ↦ (witnessCq i : ℝ)) * (fun i ↦ (witnessT5q i : ℝ)) =
        fun i ↦ ((witnessCq * witnessT5q) i : ℝ) := by ext i; simp
    rw [hmul, show implicit7Order7TSWitness.b = fun i ↦ (witnessBq i : ℝ) from rfl,
      cast_dotProduct, dotProduct_eq_qDot7]
    exact_mod_cast hc.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · rw [implicit7_t6_eq,
      show implicit7Order7TSWitness.b = fun i ↦ (witnessBq i : ℝ) from rfl,
      cast_dotProduct, dotProduct_eq_qDot7]
    exact_mod_cast hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · rw [implicit7_t4_eq,
      show implicit7Order7TSWitness.A = witnessAq.map ((↑) : ℚ → ℝ) from rfl,
      show implicit7Order7TSWitness.b = fun i ↦ (witnessBq i : ℝ) from rfl,
      cast_mulVec, mulVec_eq_qMulVec7, cast_dotProduct, dotProduct_eq_qDot7]
    exact_mod_cast hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · rw [implicit7_t4_eq, implicit7_c_eq,
      show implicit7Order7TSWitness.A = witnessAq.map ((↑) : ℚ → ℝ) from rfl,
      cast_mulVec, mulVec_eq_qMulVec7]
    have hmul : (fun i ↦ (witnessCq i : ℝ)) *
        (fun i ↦ (qMulVec7 witnessAq witnessT4q i : ℝ)) =
        fun i ↦ ((witnessCq * qMulVec7 witnessAq witnessT4q) i : ℝ) := by ext i; simp
    rw [hmul, show implicit7Order7TSWitness.b = fun i ↦ (witnessBq i : ℝ) from rfl,
      cast_dotProduct, dotProduct_eq_qDot7]
    exact_mod_cast hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · rw [implicit7_t4_eq, implicit7_c_eq]
    have hmul : (fun i ↦ (witnessCq i : ℝ)) * (fun i ↦ (witnessT4q i : ℝ)) =
        fun i ↦ ((witnessCq * witnessT4q) i : ℝ) := by ext i; simp
    rw [hmul, show implicit7Order7TSWitness.A = witnessAq.map ((↑) : ℚ → ℝ) from rfl,
      show implicit7Order7TSWitness.b = fun i ↦ (witnessBq i : ℝ) from rfl,
      cast_mulVec, mulVec_eq_qMulVec7, cast_dotProduct, dotProduct_eq_qDot7]
    exact_mod_cast hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · rw [implicit7_t4_eq,
      show implicit7Order7TSWitness.A = witnessAq.map ((↑) : ℚ → ℝ) from rfl,
      show implicit7Order7TSWitness.b = fun i ↦ (witnessBq i : ℝ) from rfl,
      cast_mulVec, mulVec_eq_qMulVec7, cast_mulVec, mulVec_eq_qMulVec7,
      cast_dotProduct, dotProduct_eq_qDot7]
    exact_mod_cast hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · rw [implicit7_t5_eq,
      show implicit7Order7TSWitness.A = witnessAq.map ((↑) : ℚ → ℝ) from rfl,
      show implicit7Order7TSWitness.b = fun i ↦ (witnessBq i : ℝ) from rfl,
      cast_mulVec, mulVec_eq_qMulVec7, cast_dotProduct, dotProduct_eq_qDot7]
    exact_mod_cast hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

/-- `implicit7Order7TSWitness` satisfies the Theorem 2 matrix conditions (`SatisfiesTSMatrixConds`)
at `κ = 1` and `r = 1 / 1000000`. -/
theorem implicit7Order7TSWitness_satisfiesTSMatrixConds :
    SatisfiesTSMatrixConds implicit7Order7TSWitness 1 (1 / 1000000) := by
  have hp := witnessAq_props
  refine satisfiesTSMatrixConds_one_of_pos_bound (eps := 1 / 100000) (r := 1 / 1000000)
    (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro j; simp [implicit7Order7TSWitness, hp.1 j]
  · intro j; simp [implicit7Order7TSWitness, hp.2.1 j]
  · intro i j hj; simp [implicit7Order7TSWitness, hp.2.2.1 i j hj]
  · intro j hj; simp [implicit7Order7TSWitness, hp.2.2.2.1 j hj]
  · intro i j hi
    simpa [implicit7Order7TSWitness] using Rat.cast_le (K := ℝ).mpr (hp.2.2.2.2.1 i j hi)
  · intro j
    simpa [implicit7Order7TSWitness] using Rat.cast_le (K := ℝ).mpr (hp.2.2.2.2.2.1 j)
  · intro i hi
    simpa [implicit7Order7TSWitness] using Rat.cast_le (K := ℝ).mpr (hp.2.2.2.2.2.2.1 i hi)
  · simpa [implicit7Order7TSWitness] using Rat.cast_le (K := ℝ).mpr hp.2.2.2.2.2.2.2.1
  · intro i
    simpa [implicit7Order7TSWitness] using Rat.cast_le (K := ℝ).mpr (hp.2.2.2.2.2.2.2.2.1 i)
  · simpa [implicit7Order7TSWitness] using Rat.cast_le (K := ℝ).mpr hp.2.2.2.2.2.2.2.2.2.1
  · intro i
    simpa [implicit7Order7TSWitness] using Rat.cast_le (K := ℝ).mpr (hp.2.2.2.2.2.2.2.2.2.2.1 i)
  · simpa [implicit7Order7TSWitness] using congrArg ((↑) : ℚ → ℝ) hp.2.2.2.2.2.2.2.2.2.2.2

/-- Counterexample showing that Theorem 3 (`not_hasBSeriesOrder_seven_of_ts`) fails without the
explicitness hypothesis `M.IsExplicit`. -/
theorem not_ts_order_barrier_without_explicit :
    ∃ (s : ℕ) (M : MDRKMethod s) (κ r : ℝ),
      0 < κ ∧ 0 < r ∧ SatisfiesTSMatrixConds M κ r ∧ M.HasBSeriesOrder 7 ∧ ¬ M.IsExplicit :=
  ⟨7, implicit7Order7TSWitness, 1, 1 / 1000000, one_pos, by norm_num,
    implicit7Order7TSWitness_satisfiesTSMatrixConds,
    implicit7Order7TSWitness_hasBSeriesOrder_seven,
    implicit7Order7TSWitness_not_isExplicit⟩

end Witness

end Papers.arxiv_2412_15142
