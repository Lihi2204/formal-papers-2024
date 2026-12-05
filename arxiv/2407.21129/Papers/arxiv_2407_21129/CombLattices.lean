module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Paré, "Taut functors and the
   difference operator", arXiv:2407.21129, https://arxiv.org/abs/2407.21129, DOI:
   https://doi.org/10.70930/tac/6c9naj3e. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Topology.Order.Monotone

/-!
# Closed $[0, 1]$-Subset Comb Lattices $L$ and $M$

Formalization of the closed $[0, 1]$-subset complete lattices $L$ and $M$ from Section 2.6 of
Robert Paré, *Taut functors and the difference operator* (`arXiv:2407.21129`,
`Section2.tex`, lines 1731–1767), together with their closedness,
bounds, complete linear order structures, and non-isomorphism proof.

## Main declarations

- `combLatticeL`, `combLatticeM`, `isClosed_combLatticeL`, `isClosed_combLatticeM`
- `combLatticeL_subset_Icc`, `combLatticeM_subset_Icc`
- `instBoundedOrderCombLatticeL`, `instCompleteLinearOrderCombLatticeL`
- `instBoundedOrderCombLatticeM`, `instCompleteLinearOrderCombLatticeM`
- `not_nonempty_orderIso_combLatticeL_combLatticeM`

## Source correspondence

- `Section2.tex` (lines 1731–1767): `combLatticeL`,
  `combLatticeM`, `isClosed_combLatticeL`, `isClosed_combLatticeM`,
  `not_nonempty_orderIso_combLatticeL_combLatticeM`.

## Formalization Notes

None on the statements formalized; note that `Section2.tex` (lines 1734–1757) writes real
intervals with endpoints in decreasing order (`[b, a]` for `[a, b]` and `[d, c)` for `(c, d]`).
-/

@[expose] public section

namespace Papers.arxiv_2407_21129

section CombLattices

/-- The closed subset $L \subseteq [0, 1]$ defined by
$\{0\} \cup \bigcup_{n \ge 0} (\{1/(3n+1)\} \cup [1/(3n+3), 1/(3n+2)])$. -/
noncomputable def combLatticeL : Set ℝ :=
  {0} ∪ ⋃ n : ℕ, ({1 / (3 * n + 1 : ℝ)} ∪ Set.Icc (1 / (3 * n + 3 : ℝ)) (1 / (3 * n + 2 : ℝ)))

/-- The closed subset $M \subseteq [0, 1]$ defined by
$\{0\} \cup \bigcup_{n \ge 0} ([1/(3n+2), 1/(3n+1)] \cup \{1/(3n+3)\})$. -/
noncomputable def combLatticeM : Set ℝ :=
  {0} ∪ ⋃ n : ℕ, (Set.Icc (1 / (3 * n + 2 : ℝ)) (1 / (3 * n + 1 : ℝ)) ∪ {1 / (3 * n + 3 : ℝ)})

/-- Membership characterization for `combLatticeL`. -/
lemma mem_combLatticeL_iff (x : ℝ) :
    x ∈ combLatticeL ↔ x = 0 ∨ ∃ n : ℕ,
      x = 1 / (3 * n + 1 : ℝ) ∨ x ∈ Set.Icc (1 / (3 * n + 3 : ℝ)) (1 / (3 * n + 2 : ℝ)) := by
  simp [combLatticeL]

/-- Membership characterization for `combLatticeM`. -/
lemma mem_combLatticeM_iff (y : ℝ) :
    y ∈ combLatticeM ↔ y = 0 ∨ ∃ n : ℕ,
      y ∈ Set.Icc (1 / (3 * n + 2 : ℝ)) (1 / (3 * n + 1 : ℝ)) ∨ y = 1 / (3 * n + 3 : ℝ) := by
  simp only [combLatticeM, Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion]

private lemma isClosed_zero_union_iUnion_of_Icc {B : ℕ → Set ℝ} (hB_closed : ∀ n, IsClosed (B n))
    (hB_sub : ∀ n, B n ⊆ Set.Icc 0 (1 / (3 * (n : ℝ) + 1))) :
    IsClosed ({0} ∪ ⋃ n : ℕ, B n) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  have hx0 : x ≠ 0 := fun h ↦ hx (Or.inl h)
  rcases lt_or_gt_of_ne hx0 with hxneg | hxpos
  · refine mem_nhds_iff.mpr ⟨Set.Iio 0, fun y hy hmem ↦ ?_, isOpen_Iio, hxneg⟩
    rcases hmem with rfl | hmem
    · exact lt_irrefl 0 hy
    · obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hmem; exact not_le_of_gt hy (hB_sub n hn).1
  · obtain ⟨N, hN⟩ := exists_nat_one_div_lt hxpos
    have hN' : 1 / (3 * (N : ℝ) + 1) < x :=
      lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by linarith)) hN
    let S : Set ℝ := ⋃ n ∈ Finset.range N, B n
    let V : Set ℝ := Set.Ioi (1 / (3 * (N : ℝ) + 1)) ∩ Sᶜ
    have hV_open : IsOpen V :=
      isOpen_Ioi.inter (isClosed_biUnion_finset fun n _ ↦ hB_closed n).isOpen_compl
    have hxV : x ∈ V := ⟨hN', fun hS ↦ hx (Or.inr <| by
      obtain ⟨n, _, hn⟩ := Set.mem_iUnion₂.mp hS; exact Set.mem_iUnion.mpr ⟨n, hn⟩)⟩
    refine mem_nhds_iff.mpr ⟨V, fun y hy hmem ↦ ?_, hV_open, hxV⟩
    rcases hmem with rfl | hmem
    · exact not_lt_of_gt hy.1 (by positivity)
    · obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hmem
      rcases lt_or_ge n N with hlt | hge
      · exact hy.2 (Set.mem_biUnion (Finset.mem_range.mpr hlt) hn)
      · exact not_le_of_gt hy.1 ((hB_sub n hn).2.trans (one_div_le_one_div_of_le (by positivity)
          (by have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hge; linarith)))

/-- `combLatticeL` is a closed subset of `ℝ`. -/
theorem isClosed_combLatticeL : IsClosed combLatticeL := by
  refine isClosed_zero_union_iUnion_of_Icc
    (fun _ ↦ isClosed_singleton.union isClosed_Icc) fun n x hx ↦ ?_
  rcases hx with rfl | ⟨h1, h2⟩
  · exact ⟨by positivity, le_rfl⟩
  · exact ⟨(by positivity : (0 : ℝ) ≤ 1 / (3 * (n : ℝ) + 3)).trans h1,
      h2.trans (one_div_le_one_div_of_le (by positivity) (by linarith))⟩

/-- `combLatticeM` is a closed subset of `ℝ`. -/
theorem isClosed_combLatticeM : IsClosed combLatticeM := by
  refine isClosed_zero_union_iUnion_of_Icc
    (fun _ ↦ isClosed_Icc.union isClosed_singleton) fun n x hx ↦ ?_
  rcases hx with ⟨h1, h2⟩ | rfl
  · exact ⟨(by positivity : (0 : ℝ) ≤ 1 / (3 * (n : ℝ) + 2)).trans h1, h2⟩
  · exact ⟨by positivity, one_div_le_one_div_of_le (by positivity) (by linarith)⟩

/-- Every element of `combLatticeL` lies in the unit interval `[0, 1]`. -/
theorem combLatticeL_subset_Icc : combLatticeL ⊆ Set.Icc 0 1 := by
  rintro x (rfl | hx)
  · exact ⟨le_rfl, zero_le_one⟩
  · obtain ⟨n, rfl | ⟨h1, h2⟩⟩ := Set.mem_iUnion.mp hx
    · exact ⟨by positivity, div_le_self zero_le_one (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
    · exact ⟨(by positivity : (0 : ℝ) ≤ 1 / (3 * (n : ℝ) + 3)).trans h1,
        h2.trans (div_le_self zero_le_one (by linarith [Nat.cast_nonneg (α := ℝ) n]))⟩

/-- Every element of `combLatticeM` lies in the unit interval `[0, 1]`. -/
theorem combLatticeM_subset_Icc : combLatticeM ⊆ Set.Icc 0 1 := by
  rintro x (rfl | hx)
  · exact ⟨le_rfl, zero_le_one⟩
  · obtain ⟨n, ⟨h1, h2⟩ | rfl⟩ := Set.mem_iUnion.mp hx
    · exact ⟨(by positivity : (0 : ℝ) ≤ 1 / (3 * (n : ℝ) + 2)).trans h1,
        h2.trans (div_le_self zero_le_one (by linarith [Nat.cast_nonneg (α := ℝ) n]))⟩
    · exact ⟨by positivity, div_le_self zero_le_one (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩

/-- `combLatticeL` is bounded by `⊥ = 0` and `⊤ = 1`. -/
instance instBoundedOrderCombLatticeL : BoundedOrder combLatticeL where
  bot := ⟨0, Or.inl rfl⟩
  bot_le x := (combLatticeL_subset_Icc x.2).1
  top := ⟨1, Or.inr (Set.mem_iUnion.mpr ⟨0, Or.inl (by norm_num)⟩)⟩
  le_top x := (combLatticeL_subset_Icc x.2).2

/-- `combLatticeL` is a complete linear order (and hence a complete lattice). -/
noncomputable instance instCompleteLinearOrderCombLatticeL : CompleteLinearOrder combLatticeL where
  __ := instBoundedOrderCombLatticeL
  __ := (inferInstance : LinearOrder combLatticeL)
  __ := LinearOrder.toBiheytingAlgebra combLatticeL
  sSup T := by
    classical
    exact if hT : T.Nonempty then
      ⟨sSup (Subtype.val '' T), (closure_minimal (Subtype.coe_image_subset _ T)
        isClosed_combLatticeL) (csSup_mem_closure (hT.image Subtype.val)
          ⟨1, fun _ ⟨y, _, hy⟩ ↦ hy ▸ (combLatticeL_subset_Icc y.2).2⟩)⟩
    else ⟨0, Or.inl rfl⟩
  isLUB_sSup T := by
    classical
    by_cases hT : T.Nonempty
    · simp only [dite_eq_left hT]
      exact .of_image Subtype.coe_le_coe <| isLUB_csSup (hT.image Subtype.val)
        ⟨1, fun _ ⟨y, _, hy⟩ ↦ hy ▸ (combLatticeL_subset_Icc y.2).2⟩
    · have hTe : T = ∅ := Set.not_nonempty_iff_eq_empty.mp hT
      subst hTe; simp only [dite_eq_right hT, isLUB_empty_iff]
      exact fun x ↦ (combLatticeL_subset_Icc x.2).1
  sInf T := by
    classical
    exact if hT : T.Nonempty then
      ⟨sInf (Subtype.val '' T), (closure_minimal (Subtype.coe_image_subset _ T)
        isClosed_combLatticeL) (csInf_mem_closure (hT.image Subtype.val)
          ⟨0, fun _ ⟨y, _, hy⟩ ↦ hy ▸ (combLatticeL_subset_Icc y.2).1⟩)⟩
    else ⟨1, Or.inr (Set.mem_iUnion.mpr ⟨0, Or.inl (by norm_num)⟩)⟩
  isGLB_sInf T := by
    classical
    by_cases hT : T.Nonempty
    · simp only [dite_eq_left hT]
      exact .of_image Subtype.coe_le_coe <| isGLB_csInf (hT.image Subtype.val)
        ⟨0, fun _ ⟨y, _, hy⟩ ↦ hy ▸ (combLatticeL_subset_Icc y.2).1⟩
    · have hTe : T = ∅ := Set.not_nonempty_iff_eq_empty.mp hT
      subst hTe; simp only [dite_eq_right hT, isGLB_empty_iff]
      exact fun x ↦ (combLatticeL_subset_Icc x.2).2

/-- `combLatticeM` is bounded by `⊥ = 0` and `⊤ = 1`. -/
instance instBoundedOrderCombLatticeM : BoundedOrder combLatticeM where
  bot := ⟨0, Or.inl rfl⟩
  bot_le x := (combLatticeM_subset_Icc x.2).1
  top := ⟨1, Or.inr (Set.mem_iUnion.mpr ⟨0, Or.inl ⟨by norm_num, by norm_num⟩⟩)⟩
  le_top x := (combLatticeM_subset_Icc x.2).2

/-- `combLatticeM` is a complete linear order (and hence a complete lattice). -/
noncomputable instance instCompleteLinearOrderCombLatticeM : CompleteLinearOrder combLatticeM where
  __ := instBoundedOrderCombLatticeM
  __ := (inferInstance : LinearOrder combLatticeM)
  __ := LinearOrder.toBiheytingAlgebra combLatticeM
  sSup T := by
    classical
    exact if hT : T.Nonempty then
      ⟨sSup (Subtype.val '' T), (closure_minimal (Subtype.coe_image_subset _ T)
        isClosed_combLatticeM) (csSup_mem_closure (hT.image Subtype.val)
          ⟨1, fun _ ⟨y, _, hy⟩ ↦ hy ▸ (combLatticeM_subset_Icc y.2).2⟩)⟩
    else ⟨0, Or.inl rfl⟩
  isLUB_sSup T := by
    classical
    by_cases hT : T.Nonempty
    · simp only [dite_eq_left hT]
      exact .of_image Subtype.coe_le_coe <| isLUB_csSup (hT.image Subtype.val)
        ⟨1, fun _ ⟨y, _, hy⟩ ↦ hy ▸ (combLatticeM_subset_Icc y.2).2⟩
    · have hTe : T = ∅ := Set.not_nonempty_iff_eq_empty.mp hT
      subst hTe; simp only [dite_eq_right hT, isLUB_empty_iff]
      exact fun x ↦ (combLatticeM_subset_Icc x.2).1
  sInf T := by
    classical
    exact if hT : T.Nonempty then
      ⟨sInf (Subtype.val '' T), (closure_minimal (Subtype.coe_image_subset _ T)
        isClosed_combLatticeM) (csInf_mem_closure (hT.image Subtype.val)
          ⟨0, fun _ ⟨y, _, hy⟩ ↦ hy ▸ (combLatticeM_subset_Icc y.2).1⟩)⟩
    else ⟨1, Or.inr (Set.mem_iUnion.mpr ⟨0, Or.inl ⟨by norm_num, by norm_num⟩⟩)⟩
  isGLB_sInf T := by
    classical
    by_cases hT : T.Nonempty
    · simp only [dite_eq_left hT]
      exact .of_image Subtype.coe_le_coe <| isGLB_csInf (hT.image Subtype.val)
        ⟨0, fun _ ⟨y, _, hy⟩ ↦ hy ▸ (combLatticeM_subset_Icc y.2).1⟩
    · have hTe : T = ∅ := Set.not_nonempty_iff_eq_empty.mp hT
      subst hTe; simp only [dite_eq_right hT, isGLB_empty_iff]
      exact fun x ↦ (combLatticeM_subset_Icc x.2).2

@[simp, grind =] theorem combLatticeL_coe_bot : ((⊥ : combLatticeL) : ℝ) = 0 := rfl
@[simp, grind =] theorem combLatticeL_coe_top : ((⊤ : combLatticeL) : ℝ) = 1 := rfl
@[simp, grind =] theorem combLatticeM_coe_bot : ((⊥ : combLatticeM) : ℝ) = 0 := rfl
@[simp, grind =] theorem combLatticeM_coe_top : ((⊤ : combLatticeM) : ℝ) = 1 := rfl

private lemma combLatticeL_le_half_of_lt_top {x : combLatticeL} (hx : x < ⊤) :
    (x : ℝ) ≤ 1 / 2 := by
  have hx1 : (x : ℝ) < 1 := Subtype.coe_lt_coe.mpr hx
  rcases x.2 with h0 | hxU
  · rw [Set.mem_singleton_iff] at h0; linarith
  · obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hxU
    rcases n with _ | k
    · rcases hn with hEq | hIcc
      · rw [Set.mem_singleton_iff] at hEq; norm_num at hEq; linarith
      · exact hIcc.2.trans (by norm_num)
    · have hk : 1 / (3 * ((k + 1 : ℕ) : ℝ) + 1) ≤ 1 / 2 := by
        apply one_div_le_one_div_of_le (by norm_num)
        push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
      rcases hn with hEq | hIcc
      · rw [Set.mem_singleton_iff] at hEq; exact hEq.symm ▸ hk
      · exact (hIcc.2.trans (one_div_le_one_div_of_le (by positivity)
          (by linarith [show (0 : ℝ) ≤ (k + 1 : ℕ) by positivity]))).trans hk

/-- The complete lattices `combLatticeL` and `combLatticeM` are not order-isomorphic, because
`1` has immediate predecessor `1 / 2` in `combLatticeL` whereas `1` is a limit from below in
`combLatticeM`. -/
theorem not_nonempty_orderIso_combLatticeL_combLatticeM :
    IsEmpty (combLatticeL ≃o combLatticeM) := by
  refine ⟨fun φ ↦ ?_⟩
  let halfL : combLatticeL :=
    ⟨1 / 2, Or.inr (Set.mem_iUnion.mpr ⟨0, Or.inr ⟨by norm_num, by norm_num⟩⟩)⟩
  have hy_lt : φ halfL < ⊤ := by
    rw [← φ.map_top]; exact φ.lt_iff_lt.mpr (Subtype.mk_lt_mk.mpr (by norm_num))
  let z : ℝ := max (φ halfL : ℝ) (1 / 2)
  have hz_ge : 1 / 2 ≤ z := le_max_right _ _
  have hz1 : z < 1 := max_lt (Subtype.coe_lt_coe.mpr hy_lt) (by norm_num)
  let w : ℝ := (z + 1) / 2
  have hw_lo : (1 / (3 * (0 : ℕ) + 2 : ℝ)) ≤ w := by dsimp [w]; norm_num; linarith
  have hw_hi : w ≤ (1 / (3 * (0 : ℕ) + 1 : ℝ)) := by dsimp [w]; norm_num; linarith
  have hw_lt : w < 1 := by dsimp [w]; linarith
  let b : combLatticeM := ⟨w, Or.inr (Set.mem_iUnion.mpr ⟨0, Or.inl ⟨hw_lo, hw_hi⟩⟩)⟩
  have hb_gt : φ halfL < b := by
    have hzw : z < w := by dsimp [w]; linarith
    exact Subtype.coe_lt_coe.mp (lt_of_le_of_lt (le_max_left _ _) hzw)
  have hpre_gt : halfL < φ.symm b := by rw [← φ.lt_iff_lt, φ.apply_symm_apply]; exact hb_gt
  have hpre_lt : φ.symm b < ⊤ := by
    rw [← φ.lt_iff_lt, φ.apply_symm_apply, φ.map_top]
    exact Subtype.mk_lt_mk.mpr hw_lt
  exact not_le_of_gt hpre_gt (combLatticeL_le_half_of_lt_top hpre_lt)


end CombLattices

end Papers.arxiv_2407_21129
