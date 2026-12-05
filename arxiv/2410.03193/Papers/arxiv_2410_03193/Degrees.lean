module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luka Podrug, "Horadam cubes",
   arXiv:2410.03193, https://arxiv.org/abs/2410.03193. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_03193.Decomposition
public import Mathlib.Algebra.Polynomial.Basic

import Mathlib.Tactic

/-!
# Distribution of Degrees in Horadam Cubes (Theorems 9 and 10)

This module formalizes the vertex-degree analysis and degree-distribution recurrences from
Section 6 of Luka Podrug, *"Horadam cubes"* (`arXiv:2410.03193v1`), under standard Lean axioms
(the bivariate generating functions and Table 2 verification appear in `DegreesGF.lean`):

* vertex degree formulas in $\Pi^{a,b}_{n+2}$ under canonical decomposition
  (`pathGraph_degree_eq`, `degree_horadamVertexConsSingle`, `degree_horadamVertexConsPair`);
* degree counts `degreeCount` ($\Delta_{n,k}$), integer-indexed counts `degreeCountInt` (avoiding
  $\mathbb{N}$ truncation at $k - 1, k - 2, k - 3$), `StartsWithZeroSingle`, and the degree
  polynomials `degreePoly` and `degreeZeroPoly`;
* **Theorem 9** (`degreeCount_init_two_le`, `degreeCountInt_recurrence_two_le`) for
  $a \ge 2, b \ge 1$ and the repaired **Theorem 10** (`degreeCount_init_one`,
  `degreeCountInt_recurrence_one`) for $a = 1, b \ge 1$, plus source-discrepancy witnesses.

## Main declarations

* `Papers.arxiv_2410_03193.pathGraph_degree_eq`,
  `Papers.arxiv_2410_03193.degree_horadamVertexConsSingle`,
  `Papers.arxiv_2410_03193.degree_horadamVertexConsPair`
* `Papers.arxiv_2410_03193.degreeCount`, `Papers.arxiv_2410_03193.degreeCountInt`,
  `Papers.arxiv_2410_03193.StartsWithZeroSingle`,
  `Papers.arxiv_2410_03193.degreePoly`, `Papers.arxiv_2410_03193.degreeZeroPoly`
* `Papers.arxiv_2410_03193.degreeCount_init_two_le`,
  `Papers.arxiv_2410_03193.degreeCountInt_recurrence_two_le`,
  `Papers.arxiv_2410_03193.degreeCount_init_one`,
  `Papers.arxiv_2410_03193.degreeCountInt_recurrence_one`
* `Papers.arxiv_2410_03193.discrepancy_thm10_init_witness`,
  `Papers.arxiv_2410_03193.discrepancy_table2_one_two_row1`,
  `Papers.arxiv_2410_03193.discrepancy_thm9_b_zero_counterexample`

## Source correspondence

Corresponds to Section 6 (`main.tex` lines 770–885) of `main.tex`
(`arXiv:2410.03193v1`), including Theorems `\label{tm: Horadam_distribution of degrees a>=2}`
and `\label{tm: Horadam_distribution of degrees a=1}`.

## Formalization notes

* In `main.tex` line 882 (Theorem 10, $a = 1$), the source omits $\Delta_{1,0} = 1$ and misprints
  $\Delta_{2,2} = b - 2$; the true initial values for $b \ge 1$ are $\Delta_{0,0} = 1$,
  $\Delta_{1,0} = 1$, $\Delta_{1,1} = 0$, $\Delta_{2,1} = 2$, and $\Delta_{2,2} = b - 1$
  (`discrepancy_thm10_init_witness`).
* In `main.tex` line 932 (Table 2, $a = 1, b = 2$, row $n = 1$), $\Delta_{1,1}$ is misprinted as
  $1$; the true values are $\Delta_{1,0} = 1$ and $\Delta_{1,1} = 0$
  (`discrepancy_table2_one_two_row1`).
* Theorems 9 and 10 implicitly assume $b \ge 1$; at $b = 0$, Theorem 9 fails for $a = 2, n = 2,
  k = 2$ (`discrepancy_thm9_b_zero_counterexample`).
-/

public section

namespace Papers.arxiv_2410_03193

open SimpleGraph

/-! ### 1. Vertex degrees under canonical decomposition -/

/-- The degree of vertex `k : Fin m` in `pathGraph m` is
`(if 0 < k.val then 1 else 0) + (if k.val + 1 < m then 1 else 0)`. -/
theorem pathGraph_degree_eq (m : ℕ) (k : Fin m) :
    (pathGraph m).degree k =
      (if 0 < k.val then 1 else 0) + (if k.val + 1 < m then 1 else 0) := by
  have hdisj :
      Disjoint (Finset.univ.filter fun j : Fin m ↦ j.val + 1 = k.val)
        (Finset.univ.filter fun j : Fin m ↦ k.val + 1 = j.val) := by
    rw [Finset.disjoint_filter]
    intro j _ h1 h2
    omega
  have hnf :
      (pathGraph m).neighborFinset k =
        (Finset.univ.filter fun j : Fin m ↦ j.val + 1 = k.val) ∪
          (Finset.univ.filter fun j : Fin m ↦ k.val + 1 = j.val) := by
    ext j
    simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact or_comm
  have hleft :
      (Finset.univ.filter fun j : Fin m ↦ j.val + 1 = k.val).card =
        if 0 < k.val then 1 else 0 := by
    split_ifs with hk
    · have hsing :
          (Finset.univ.filter fun j : Fin m ↦ j.val + 1 = k.val) = {⟨k.val - 1, by omega⟩} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
        omega
      rw [hsing, Finset.card_singleton]
    · have hemp : (Finset.univ.filter fun j : Fin m ↦ j.val + 1 = k.val) = ∅ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        omega
      rw [hemp, Finset.card_empty]
  have hright :
      (Finset.univ.filter fun j : Fin m ↦ k.val + 1 = j.val).card =
        if k.val + 1 < m then 1 else 0 := by
    split_ifs with hk
    · have hsing :
          (Finset.univ.filter fun j : Fin m ↦ k.val + 1 = j.val) = {⟨k.val + 1, hk⟩} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
        omega
      rw [hsing, Finset.card_singleton]
    · have hemp : (Finset.univ.filter fun j : Fin m ↦ k.val + 1 = j.val) = ∅ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        omega
      rw [hemp, Finset.card_empty]
  rw [← card_neighborFinset_eq_degree, hnf, Finset.card_union_of_disjoint hdisj, hleft, hright]

private lemma horadamVertexConsSingle_inj {a b n x : ℕ} (hx : x < a) :
    Function.Injective (horadamVertexConsSingle (b := b) (n := n) hx) := by
  intro u v huv
  apply Subtype.ext
  ext i
  have h := congrFun (congrArg Subtype.val huv) i.succ
  simpa [horadamVertexConsSingle_apply] using h

/-- Exact vertex degree of `horadamVertexConsSingle x.isLt α` in `horadamCube a b (n + 2)` for
`1 ≤ a`: it equals `(pathGraph a).degree x + (horadamCube a b (n + 1)).degree α`, plus `1` for
the cross edge `0 (a - 1) β ~ 0 a β` whenever `x = 0`, `1 ≤ b`, and `α = (a - 1) β`. -/
theorem degree_horadamVertexConsSingle {a b n : ℕ} (ha : 1 ≤ a) (x : Fin a)
    (α : HoradamVertex a b (n + 1)) :
    (horadamCube a b (n + 2)).degree (horadamVertexConsSingle x.isLt α) =
      (pathGraph a).degree x + (horadamCube a b (n + 1)).degree α +
        if x.val = 0 ∧ 1 ≤ b ∧
            ∃ β : HoradamVertex a b n,
              α = horadamVertexConsSingle (Nat.sub_lt ha zero_lt_one) β then
          1
        else 0 := by
  classical
  set e := horadamVertexDecompEquiv a b n
  set u := horadamVertexConsSingle x.isLt α
  set S := ((horadamCube a b (n + 2)).neighborFinset u).map e.toEmbedding
  have hu : e u = Sum.inl (x, α) := horadamVertexDecompEquiv_apply_consSingle x.isLt α
  have hcard : (horadamCube a b (n + 2)).degree u = S.card := by
    rw [← card_neighborFinset_eq_degree, Finset.card_map]
  have hsplit := Finset.card_filter_add_card_filter_not (s := S) (p := fun z ↦ z.isLeft)
  have hleft :
      S.filter (fun z ↦ z.isLeft) =
        ((pathGraph a □ horadamCube a b (n + 1)).neighborFinset (x, α)).map
          ⟨Sum.inl, Sum.inl_injective⟩ := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_map, mem_neighborFinset, Equiv.toEmbedding_apply,
      Function.Embedding.coeFn_mk, S]
    constructor
    · rintro ⟨⟨v, hadj, rfl⟩, hleft⟩
      rcases hv : e v with ⟨x', α'⟩ | ⟨y', β'⟩
      · refine ⟨(x', α'), ?_, rfl⟩
        have hadj' := (horadamCube_decomp_adj_iff a b n u v).mp hadj
        rw [hu, hv] at hadj'
        rcases hadj' with hsum | ⟨_, _, _, hs⟩
        · simpa using hsum
        · rcases Sym2.eq_iff.mp hs with ⟨_, hc⟩ | ⟨hc, _⟩ <;> cases hc
      · simp [hv] at hleft
    · rintro ⟨⟨x', α'⟩, hadj, rfl⟩
      refine ⟨⟨e.symm (Sum.inl (x', α')), ?_, e.apply_symm_apply _⟩, rfl⟩
      apply (horadamCube_decomp_adj_iff a b n u _).mpr
      rw [hu, e.apply_symm_apply]
      exact Or.inl (by simpa using hadj)
  have hcard_left :
      (S.filter fun z ↦ z.isLeft).card =
        (pathGraph a).degree x + (horadamCube a b (n + 1)).degree α := by
    rw [hleft, Finset.card_map, card_neighborFinset_eq_degree, degree_boxProd]
  have hcard_right :
      (S.filter fun z ↦ ¬ z.isLeft).card =
        if x.val = 0 ∧ 1 ≤ b ∧
            ∃ β : HoradamVertex a b n,
              α = horadamVertexConsSingle (Nat.sub_lt ha zero_lt_one) β then
          1
        else 0 := by
    split_ifs with hcross
    · rcases hcross with ⟨hx0, hb, β, hα⟩
      have hsing : S.filter (fun z ↦ ¬ z.isLeft) = {Sum.inr (⟨0, hb⟩, β)} := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_map, mem_neighborFinset, Equiv.toEmbedding_apply,
          Finset.mem_singleton, S]
        constructor
        · rintro ⟨⟨v, hadj, rfl⟩, hnot⟩
          rcases hv : e v with ⟨x', α'⟩ | ⟨y', β'⟩
          · simp [hv] at hnot
          · have hv_eq : v = e.symm (Sum.inr (y', β')) := e.eq_symm_apply.mpr hv
            rw [hv_eq, horadamVertexDecompEquiv_symm_inr] at hadj
            obtain ⟨_, _, _, hy, hα'⟩ :=
              (horadamCube_decomp_cross_edges a b n x α y' β').mp hadj
            have hy0 : y' = ⟨0, hb⟩ := Fin.ext (congrArg Fin.val hy)
            have hβ : β' = β :=
              horadamVertexConsSingle_inj (Nat.sub_lt ha zero_lt_one) (hα'.symm.trans hα)
            subst hy0 hβ
            rfl
        · rintro rfl
          refine ⟨⟨e.symm (Sum.inr (⟨0, hb⟩, β)), ?_, e.apply_symm_apply _⟩, by simp⟩
          rw [horadamVertexDecompEquiv_symm_inr]
          exact (horadamCube_decomp_cross_edges a b n x α ⟨0, hb⟩ β).mpr
            ⟨ha, hb, Fin.ext hx0, rfl, hα⟩
      rw [hsing, Finset.card_singleton]
    · have hemp : S.filter (fun z ↦ ¬ z.isLeft) = ∅ := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_map, mem_neighborFinset, Equiv.toEmbedding_apply,
          Finset.notMem_empty, iff_false, not_and, S]
        rintro ⟨v, hadj, rfl⟩ hnot
        rcases hv : e v with ⟨x', α'⟩ | ⟨y', β'⟩
        · simp [hv] at hnot
        · have hv_eq : v = e.symm (Sum.inr (y', β')) := e.eq_symm_apply.mpr hv
          rw [hv_eq, horadamVertexDecompEquiv_symm_inr] at hadj
          obtain ⟨_, hb, hx, _, hα⟩ := (horadamCube_decomp_cross_edges a b n x α y' β').mp hadj
          exact hcross ⟨congrArg Fin.val hx, hb, β', hα⟩
      rw [hemp, Finset.card_empty]
  rw [hcard, ← hsplit, hcard_left, hcard_right]

/-- Exact vertex degree of `horadamVertexConsPair _ _ β` in `horadamCube a b (n + 2)` for
`1 ≤ a, 1 ≤ b`: it equals `(pathGraph b).degree y + (horadamCube a b n).degree β`, plus `1` for
the cross edge `0 (a - 1) β ~ 0 a β` when `y = 0`. -/
theorem degree_horadamVertexConsPair {a b n : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (y : Fin b)
    (β : HoradamVertex a b n) :
    (horadamCube a b (n + 2)).degree
        (horadamVertexConsPair (Nat.le_add_right a y.val) (Nat.add_lt_add_left y.isLt a) β) =
      (pathGraph b).degree y + (horadamCube a b n).degree β +
        if y.val = 0 then 1 else 0 := by
  classical
  set e := horadamVertexDecompEquiv a b n
  set u := horadamVertexConsPair (Nat.le_add_right a y.val) (Nat.add_lt_add_left y.isLt a) β
  set S := ((horadamCube a b (n + 2)).neighborFinset u).map e.toEmbedding
  have hu : e u = Sum.inr (y, β) := by
    rw [horadamVertexDecompEquiv_apply_consPair]
    congr 2
    ext
    dsimp only
    omega
  have hcard : (horadamCube a b (n + 2)).degree u = S.card := by
    rw [← card_neighborFinset_eq_degree, Finset.card_map]
  have hsplit := Finset.card_filter_add_card_filter_not (s := S) (p := fun z ↦ z.isRight)
  have hright :
      S.filter (fun z ↦ z.isRight) =
        ((pathGraph b □ horadamCube a b n).neighborFinset (y, β)).map
          ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_map, mem_neighborFinset, Equiv.toEmbedding_apply,
      Function.Embedding.coeFn_mk, S]
    constructor
    · rintro ⟨⟨v, hadj, rfl⟩, hright⟩
      rcases hv : e v with ⟨x', α'⟩ | ⟨y', β'⟩
      · simp [hv] at hright
      · refine ⟨(y', β'), ?_, rfl⟩
        have hadj' := (horadamCube_decomp_adj_iff a b n u v).mp hadj
        rw [hu, hv] at hadj'
        rcases hadj' with hsum | ⟨_, _, _, hs⟩
        · simpa using hsum
        · rcases Sym2.eq_iff.mp hs with ⟨hc, _⟩ | ⟨_, hc⟩ <;> cases hc
    · rintro ⟨⟨y', β'⟩, hadj, rfl⟩
      refine ⟨⟨e.symm (Sum.inr (y', β')), ?_, e.apply_symm_apply _⟩, rfl⟩
      apply (horadamCube_decomp_adj_iff a b n u _).mpr
      rw [hu, e.apply_symm_apply]
      exact Or.inl (by simpa using hadj)
  have hcard_right :
      (S.filter fun z ↦ z.isRight).card =
        (pathGraph b).degree y + (horadamCube a b n).degree β := by
    rw [hright, Finset.card_map, card_neighborFinset_eq_degree, degree_boxProd]
  have hcard_left :
      (S.filter fun z ↦ ¬ z.isRight).card = if y.val = 0 then 1 else 0 := by
    split_ifs with hy0
    · have hsing :
          S.filter (fun z ↦ ¬ z.isRight) =
            {Sum.inl (⟨0, ha⟩, horadamVertexConsSingle (Nat.sub_lt ha zero_lt_one) β)} := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_map, mem_neighborFinset, Equiv.toEmbedding_apply,
          Finset.mem_singleton, S]
        constructor
        · rintro ⟨⟨v, hadj, rfl⟩, hnot⟩
          rcases hv : e v with ⟨x', α'⟩ | ⟨y', β'⟩
          · have hv_eq : v = e.symm (Sum.inl (x', α')) := e.eq_symm_apply.mpr hv
            rw [hv_eq, horadamVertexDecompEquiv_symm_inl, adj_comm] at hadj
            obtain ⟨hx', _, hα'⟩ :=
              (horadamCube_consSingle_adj_consPair_iff ha hb x' α' y β).mp hadj
            subst hx' hα'
            rfl
          · simp [hv] at hnot
        · rintro rfl
          refine ⟨⟨e.symm (Sum.inl (⟨0, ha⟩,
              horadamVertexConsSingle (Nat.sub_lt ha zero_lt_one) β)), ?_, e.apply_symm_apply _⟩,
            by simp⟩
          rw [horadamVertexDecompEquiv_symm_inl, adj_comm]
          exact (horadamCube_consSingle_adj_consPair_iff ha hb ⟨0, ha⟩ _ y β).mpr
            ⟨rfl, Fin.ext hy0, rfl⟩
      rw [hsing, Finset.card_singleton]
    · have hemp : S.filter (fun z ↦ ¬ z.isRight) = ∅ := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_map, mem_neighborFinset, Equiv.toEmbedding_apply,
          Finset.notMem_empty, iff_false, not_and, S]
        rintro ⟨v, hadj, rfl⟩ hnot
        rcases hv : e v with ⟨x', α'⟩ | ⟨y', β'⟩
        · have hv_eq : v = e.symm (Sum.inl (x', α')) := e.eq_symm_apply.mpr hv
          rw [hv_eq, horadamVertexDecompEquiv_symm_inl, adj_comm] at hadj
          obtain ⟨_, hy, _⟩ := (horadamCube_consSingle_adj_consPair_iff ha hb x' α' y β).mp hadj
          exact hy0 (congrArg Fin.val hy)
        · simp [hv] at hnot
      rw [hemp, Finset.card_empty]
  rw [hcard, ← hsplit, hcard_right, hcard_left]

private lemma pair_degree_shift {b : ℕ} (hb : 1 ≤ b) (y : Fin b) :
    (pathGraph b).degree y + (if y.val = 0 then 1 else 0) =
      if y.val = b - 1 then 1 else 2 := by
  rw [pathGraph_degree_eq]
  have hy := y.isLt
  split_ifs <;> omega

private lemma degree_consSingle_last {a b n : ℕ} (ha : 2 ≤ a) (β : HoradamVertex a b n) :
    (horadamCube a b (n + 1)).degree
        (horadamVertexConsSingle (Nat.sub_lt (by omega : 1 ≤ a) zero_lt_one) β) =
      (horadamCube a b n).degree β + 1 := by
  cases n with
  | zero =>
    have hiso := SimpleGraph.Iso.degree_eq (horadamCubeOneIsoPathGraph a b)
      (horadamVertexConsSingle (Nat.sub_lt (by omega : 1 ≤ a) zero_lt_one) β)
    have hbot : (horadamCube a b 0).degree β = 0 := SimpleGraph.degree_eq_zero_of_subsingleton β
    have hval : (horadamCubeOneIsoPathGraph a b
        (horadamVertexConsSingle (Nat.sub_lt (by omega : 1 ≤ a) zero_lt_one) β) : ℕ) = a - 1 := by
      rw [horadamCubeOneIsoPathGraph_apply, horadamVertexConsSingle_apply, Fin.cons_zero]
    have h1 : (horadamCube a b (0 + 1)).degree
        (horadamVertexConsSingle (Nat.sub_lt (by omega : 1 ≤ a) zero_lt_one) β) = 1 := by
      change (horadamCube a b 1).degree _ = 1
      rw [← hiso, pathGraph_degree_eq, hval]
      split_ifs <;> omega
    rw [h1, hbot, zero_add]
  | succ m =>
    rw [degree_horadamVertexConsSingle (by omega : 1 ≤ a)
      ⟨a - 1, Nat.sub_lt (by omega) zero_lt_one⟩ β, pathGraph_degree_eq]
    have hval : (⟨a - 1, Nat.sub_lt (by omega) zero_lt_one⟩ : Fin a).val = a - 1 := rfl
    rw [hval]
    split_ifs <;> omega

/-! ### 2. Degree distribution counts and degree polynomials -/

/-- Number of vertices in `horadamCube a b n` of degree `k` ($\Delta_{n,k}$). -/
def degreeCount (a b n k : ℕ) : ℕ :=
  (Finset.univ.filter fun v : HoradamVertex a b n ↦ (horadamCube a b n).degree v = k).card

/-- Definitional unfolding of `degreeCount`. -/
theorem degreeCount_def (a b n k : ℕ) :
    degreeCount a b n k =
      (Finset.univ.filter fun v : HoradamVertex a b n ↦
        (horadamCube a b n).degree v = k).card := by
  rfl

/-- Integer-indexed degree distribution count $\Delta_{n,k}$ for $k \in \mathbb{Z}$, returning `0`
for `k < 0` so shifts `k - 1`, `k - 2`, `k - 3` never suffer $\mathbb{N}$ truncation. -/
def degreeCountInt (a b n : ℕ) (k : ℤ) : ℕ :=
  if 0 ≤ k then degreeCount a b n k.toNat else 0

/-- Definitional unfolding of `degreeCountInt`. -/
theorem degreeCountInt_def (a b n : ℕ) (k : ℤ) :
    degreeCountInt a b n k = if 0 ≤ k then degreeCount a b n k.toNat else 0 := by
  rfl

/-- Evaluation of `degreeCountInt` at nonnegative integer `(k : ℤ)`. -/
@[simp, grind =]
theorem degreeCountInt_ofNat (a b n k : ℕ) :
    degreeCountInt a b n (k : ℤ) = degreeCount a b n k := by
  rw [degreeCountInt_def, ite_eq_left_iff.mpr (fun h ↦ False.elim (h (Int.natCast_nonneg k)))]
  simp

/-- Vanishing of `degreeCountInt` at negative integers `k < 0`. -/
@[simp, grind =]
theorem degreeCountInt_of_neg {a b n : ℕ} {k : ℤ} (hk : k < 0) :
    degreeCountInt a b n k = 0 := by
  rw [degreeCountInt_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (by omega))]

/-- Predicate characterizing Horadam vertices of length `n ≥ 1` starting with `0` and not
starting with a two-letter primitive block `0 l` (`a ≤ l < a + b`). -/
def StartsWithZeroSingle {a b n : ℕ} (v : HoradamVertex a b n) : Prop :=
  ∃ (hn : 0 < n), v.1 ⟨0, hn⟩ = 0 ∧ ∀ (h1 : 1 < n), v.1 ⟨1, h1⟩ < a

/-- Definitional unfolding of `StartsWithZeroSingle`. -/
theorem startsWithZeroSingle_def {a b n : ℕ} (v : HoradamVertex a b n) :
    StartsWithZeroSingle v ↔
      ∃ (hn : 0 < n), v.1 ⟨0, hn⟩ = 0 ∧ ∀ (h1 : 1 < n), v.1 ⟨1, h1⟩ < a := by
  rfl

/-- Decidable predicate instance for `StartsWithZeroSingle`. -/
instance instDecidablePredStartsWithZeroSingle (a b n : ℕ) :
    DecidablePred (StartsWithZeroSingle (a := a) (b := b) (n := n)) :=
  fun v ↦ inferInstanceAs <| Decidable
    (∃ (hn : 0 < n), v.1 ⟨0, hn⟩ = 0 ∧ ∀ (h1 : 1 < n), v.1 ⟨1, h1⟩ < a)

/-- No length-`0` vertex satisfies `StartsWithZeroSingle`. -/
@[simp, grind =]
theorem startsWithZeroSingle_zero {a b : ℕ} (v : HoradamVertex a b 0) :
    StartsWithZeroSingle v ↔ False := by
  rw [startsWithZeroSingle_def]
  simp

/-- A single-letter cons vertex `x :: α` satisfies `StartsWithZeroSingle` iff `x = 0`. -/
@[simp, grind =]
theorem startsWithZeroSingle_consSingle_iff {a b n x : ℕ} (ha : 1 ≤ a) (hx : x < a)
    (α : HoradamVertex a b n) :
    StartsWithZeroSingle (horadamVertexConsSingle hx α) ↔ x = 0 := by
  rw [startsWithZeroSingle_def]
  constructor
  · rintro ⟨_, h0, _⟩
    simpa [horadamVertexConsSingle_apply] using h0
  · rintro rfl
    refine ⟨Nat.succ_pos n, by simp [horadamVertexConsSingle_apply], fun h1 ↦ ?_⟩
    cases n with
    | zero => omega
    | succ m =>
      have hhead : α.1 0 < a := by
        have hw := (isHoradamList_ofFn_iff ha α.1).mp α.2
        by_contra hge
        push Not at hge
        obtain ⟨j, hj, _⟩ := hw.2 ⟨0, Nat.succ_pos m⟩ hge
        dsimp only at hj
        omega
      simpa [horadamVertexConsSingle_apply] using hhead

/-- A two-letter primitive-block cons vertex `0 :: l :: β` (`a ≤ l`) never satisfies
`StartsWithZeroSingle`. -/
@[simp, grind =]
theorem startsWithZeroSingle_consPair_iff {a b n l : ℕ} (hla : a ≤ l) (hlb : l < a + b)
    (β : HoradamVertex a b n) :
    StartsWithZeroSingle (horadamVertexConsPair hla hlb β) ↔ False := by
  rw [startsWithZeroSingle_def]
  refine ⟨fun ⟨_, _, h1⟩ ↦ ?_, False.elim⟩
  have hlt := h1 (by omega)
  simp only [horadamVertexConsPair_apply] at hlt
  change l < a at hlt
  omega

/-- The degree polynomial $\sum_{v \in \Pi^{a,b}_n} Y^{\deg v}$ in `Polynomial ℤ`. -/
noncomputable def degreePoly (a b n : ℕ) : Polynomial ℤ :=
  ∑ v : HoradamVertex a b n, Polynomial.X ^ (horadamCube a b n).degree v

/-- Definitional unfolding of `degreePoly`. -/
theorem degreePoly_def (a b n : ℕ) :
    degreePoly a b n = ∑ v : HoradamVertex a b n, Polynomial.X ^ (horadamCube a b n).degree v := by
  rfl

/-- The `k`-th coefficient of `degreePoly a b n` equals `(degreeCount a b n k : ℤ)`. -/
@[simp, grind =]
theorem coeff_degreePoly (a b n k : ℕ) :
    (degreePoly a b n).coeff k = (degreeCount a b n k : ℤ) := by
  rw [degreePoly_def]
  change (Polynomial.lcoeff ℤ k) (∑ v : HoradamVertex a b n,
    (Polynomial.X : Polynomial ℤ) ^ (horadamCube a b n).degree v) = (degreeCount a b n k : ℤ)
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_X_pow]
  rw [Finset.sum_boole, degreeCount_def]
  congr 2
  ext v
  simp [eq_comm]

private noncomputable def coeffInt (P : Polynomial ℤ) (k : ℤ) : ℤ :=
  if 0 ≤ k then P.coeff k.toNat else 0

private lemma coeffInt_degreePoly (a b n : ℕ) (k : ℤ) :
    coeffInt (degreePoly a b n) k = (degreeCountInt a b n k : ℤ) := by
  rw [coeffInt, degreeCountInt_def]
  split_ifs <;> simp

private lemma coeffInt_add (P Q : Polynomial ℤ) (k : ℤ) :
    coeffInt (P + Q) k = coeffInt P k + coeffInt Q k := by
  simp only [coeffInt, Polynomial.coeff_add]
  split_ifs <;> simp

private lemma coeffInt_sub (P Q : Polynomial ℤ) (k : ℤ) :
    coeffInt (P - Q) k = coeffInt P k - coeffInt Q k := by
  simp only [coeffInt, Polynomial.coeff_sub]
  split_ifs <;> simp

private lemma coeffInt_C_mul (c : ℤ) (P : Polynomial ℤ) (k : ℤ) :
    coeffInt (Polynomial.C c * P) k = c * coeffInt P k := by
  simp only [coeffInt, Polynomial.coeff_C_mul]
  split_ifs <;> simp

private lemma coeffInt_X_pow_mul (d : ℕ) (P : Polynomial ℤ) (k : ℤ) :
    coeffInt (Polynomial.X ^ d * P) k = coeffInt P (k - (d : ℤ)) := by
  rw [coeffInt, coeffInt, Polynomial.coeff_X_pow_mul']
  by_cases hk : 0 ≤ k
  · have hiff : d ≤ k.toNat ↔ 0 ≤ k - (d : ℤ) := by omega
    by_cases hd : d ≤ k.toNat
    · have hkd : 0 ≤ k - (d : ℤ) := hiff.mp hd
      have hnat : k.toNat - d = (k - (d : ℤ)).toNat := by omega
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hk)),
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h hd)),
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h hkd)), hnat]
    · have hkd : ¬ (0 ≤ k - (d : ℤ)) := mt hiff.mpr hd
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hk)),
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hd h)),
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hkd h))]
  · have hkd : ¬ (0 ≤ k - (d : ℤ)) := by omega
    rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hk h)),
      ite_eq_right_iff.mpr (fun h ↦ False.elim (hkd h))]

/-- The partial degree polynomial $\sum_{v \in \Pi^{a,b}_n,\, v \text{ starts with } 0
\text{ single}} Y^{\deg v}$ corresponding to $\Delta^0(x, y)$. -/
noncomputable def degreeZeroPoly (a b n : ℕ) : Polynomial ℤ :=
  ∑ v ∈ Finset.univ.filter (StartsWithZeroSingle (a := a) (b := b) (n := n)),
    Polynomial.X ^ (horadamCube a b n).degree v

/-- Definitional unfolding of `degreeZeroPoly`. -/
theorem degreeZeroPoly_def (a b n : ℕ) :
    degreeZeroPoly a b n =
      ∑ v ∈ Finset.univ.filter (StartsWithZeroSingle (a := a) (b := b) (n := n)),
        Polynomial.X ^ (horadamCube a b n).degree v := by
  rfl

/-- At length `n = 0`, `degreeZeroPoly a b 0 = 0`. -/
@[simp, grind =]
theorem degreeZeroPoly_zero (a b : ℕ) : degreeZeroPoly a b 0 = 0 := by
  rw [degreeZeroPoly_def]
  simp

/-- Base value of $\Delta^0$ at $n = 1$ for $a \ge 2$: `degreeZeroPoly a b 1 = Y`. -/
theorem degreeZeroPoly_one_of_two_le {a : ℕ} (ha : 2 ≤ a) (b : ℕ) :
    degreeZeroPoly a b 1 = Polynomial.X := by
  rw [degreeZeroPoly_def]
  have hfilt :
      (Finset.univ.filter fun v : HoradamVertex a b 1 ↦ StartsWithZeroSingle v) =
        {horadamVertexConsSingle (by omega : 0 < a) (horadamVertexEmpty a b)} := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      startsWithZeroSingle_def]
    constructor
    · rintro ⟨_, h0, _⟩
      apply Subtype.ext
      ext i
      rw [Fin.eq_zero i, horadamVertexConsSingle_apply, Fin.cons_zero]
      exact h0
    · rintro rfl
      refine ⟨Nat.one_pos, ?_, fun h1 ↦ by omega⟩
      simp [horadamVertexConsSingle_apply]
  rw [hfilt, Finset.sum_singleton]
  have hiso := SimpleGraph.Iso.degree_eq (horadamCubeOneIsoPathGraph a b)
    (horadamVertexConsSingle (by omega : 0 < a) (horadamVertexEmpty a b))
  have hval : (horadamCubeOneIsoPathGraph a b
      (horadamVertexConsSingle (by omega : 0 < a) (horadamVertexEmpty a b)) : ℕ) = 0 := by
    rw [horadamCubeOneIsoPathGraph_apply, horadamVertexConsSingle_apply, Fin.cons_zero]
  rw [← hiso, pathGraph_degree_eq, hval, ite_eq_right_iff.mpr (by omega),
    ite_eq_left_iff.mpr (by omega)]
  simp

/-- Base value of $\Delta^0$ at $n = 1$ for $a = 1$: `degreeZeroPoly 1 b 1 = 1`. -/
theorem degreeZeroPoly_one_of_one (b : ℕ) : degreeZeroPoly 1 b 1 = 1 := by
  rw [degreeZeroPoly_def]
  have hfilt :
      (Finset.univ.filter fun v : HoradamVertex 1 b 1 ↦ StartsWithZeroSingle v) =
        {horadamVertexConsSingle Nat.zero_lt_one (horadamVertexEmpty 1 b)} := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      startsWithZeroSingle_def]
    constructor
    · rintro ⟨_, h0, _⟩
      apply Subtype.ext
      ext i
      rw [Fin.eq_zero i, horadamVertexConsSingle_apply, Fin.cons_zero]
      exact h0
    · rintro rfl
      refine ⟨Nat.one_pos, ?_, fun h1 ↦ by omega⟩
      simp [horadamVertexConsSingle_apply]
  rw [hfilt, Finset.sum_singleton]
  have hiso := SimpleGraph.Iso.degree_eq (horadamCubeOneIsoPathGraph 1 b)
    (horadamVertexConsSingle Nat.zero_lt_one (horadamVertexEmpty 1 b))
  have hval : (horadamCubeOneIsoPathGraph 1 b
      (horadamVertexConsSingle Nat.zero_lt_one (horadamVertexEmpty 1 b)) : ℕ) = 0 := by
    rw [horadamCubeOneIsoPathGraph_apply, horadamVertexConsSingle_apply, Fin.cons_zero]
  rw [← hiso, pathGraph_degree_eq, hval]
  simp

/-- Expression for `degreeZeroPoly a b (n + 1)` via `horadamVertexConsSingle` for $a \ge 1$. -/
theorem degreeZeroPoly_succ {a b n : ℕ} (ha : 1 ≤ a) :
    degreeZeroPoly a b (n + 1) =
      ∑ α : HoradamVertex a b n,
        Polynomial.X ^ (horadamCube a b (n + 1)).degree
          (horadamVertexConsSingle (by omega : 0 < a) α) := by
  rw [degreeZeroPoly_def]
  let emb : HoradamVertex a b n ↪ HoradamVertex a b (n + 1) :=
    ⟨horadamVertexConsSingle (by omega : 0 < a), horadamVertexConsSingle_inj (by omega)⟩
  have hfilt :
      (Finset.univ.filter fun v : HoradamVertex a b (n + 1) ↦ StartsWithZeroSingle v) =
        Finset.univ.map emb := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb,
      Function.Embedding.coeFn_mk]
    constructor
    · intro hv
      rw [startsWithZeroSingle_def] at hv
      obtain ⟨_, hv0, hv1⟩ := hv
      cases n with
      | zero =>
        refine ⟨horadamVertexEmpty a b, Subtype.ext ?_⟩
        ext i
        rw [Fin.eq_zero i, horadamVertexConsSingle_apply, Fin.cons_zero]
        exact hv0.symm
      | succ m =>
        have hnot : ¬ (v.1 0 = 0 ∧ a ≤ v.1 1) := fun h ↦ by
          have h1 := hv1 (by omega)
          change v.1 1 < a at h1
          omega
        obtain ⟨hx, α, _, hveq⟩ := horadamVertex_eq_consSingle_of_not_pair v hnot
        refine ⟨α, ?_⟩
        rw [hveq]
        apply Subtype.ext
        ext i
        cases i using Fin.cases with
        | zero =>
          have h0 : v.1 0 = 0 := hv0
          rw [hveq, horadamVertexConsSingle_apply, Fin.cons_zero] at h0
          simp [horadamVertexConsSingle_apply, h0]
        | succ j => simp [horadamVertexConsSingle_apply]
    · rintro ⟨α, rfl⟩
      exact (startsWithZeroSingle_consSingle_iff ha (by omega) α).mpr rfl
  rw [hfilt, Finset.sum_map]
  rfl

/-! ### 3. Initial values and degree recurrences (Theorems 9 and 10) -/

/-- Initial polynomial `degreePoly a b 0 = 1`. -/
theorem degreePoly_zero (a b : ℕ) : degreePoly a b 0 = 1 := by
  rw [degreePoly_def, Fintype.sum_unique]
  have hbot : (horadamCube a b 0).degree default = 0 :=
    SimpleGraph.degree_eq_zero_of_subsingleton _
  rw [hbot, pow_zero]

/-- Initial polynomial for $a \ge 2$: `degreePoly a b 1 = 2 Y + (a - 2) Y^2`. -/
theorem degreePoly_one_of_two_le {a : ℕ} (ha : 2 ≤ a) (b : ℕ) :
    degreePoly a b 1 = 2 * Polynomial.X + Polynomial.C ((a : ℤ) - 2) * Polynomial.X ^ 2 := by
  rw [degreePoly_def]
  have hsum :
      (∑ v : HoradamVertex a b 1, Polynomial.X ^ (horadamCube a b 1).degree v) =
        ∑ x : Fin a, (Polynomial.X : Polynomial ℤ) ^ (pathGraph a).degree x := by
    refine Fintype.sum_equiv (horadamCubeOneIsoPathGraph a b).toEquiv _ _ fun v ↦ ?_
    rw [← SimpleGraph.Iso.degree_eq (horadamCubeOneIsoPathGraph a b) v]
    rfl
  rw [hsum]
  let x0 : Fin a := ⟨0, by omega⟩
  let x1 : Fin a := ⟨a - 1, by omega⟩
  have hne : x1 ≠ x0 := by simp [Fin.ext_iff, x0, x1]; omega
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x0)]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ x1⟩)]
  have hx0 : (pathGraph a).degree x0 = 1 := by
    rw [pathGraph_degree_eq]; dsimp [x0]; split_ifs <;> omega
  have hx1 : (pathGraph a).degree x1 = 1 := by
    rw [pathGraph_degree_eq]; dsimp [x1]; split_ifs <;> omega
  have hrest :
      ∑ x ∈ (Finset.univ.erase x0).erase x1,
          (Polynomial.X : Polynomial ℤ) ^ (pathGraph a).degree x =
        ∑ _x ∈ (Finset.univ.erase x0).erase x1, (Polynomial.X : Polynomial ℤ) ^ 2 := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [Finset.mem_erase, Finset.mem_erase] at hx
    have h0 : x.val ≠ 0 := fun h ↦ hx.2.1 (Fin.ext h)
    have h1 : x.val ≠ a - 1 := fun h ↦ hx.1 (Fin.ext h)
    have hdeg : (pathGraph a).degree x = 2 := by
      rw [pathGraph_degree_eq]; split_ifs <;> omega
    rw [hdeg]
  rw [hx0, hx1, hrest, Finset.sum_const, nsmul_eq_mul]
  have hcard :
      (((Finset.univ.erase x0).erase x1).card : Polynomial ℤ) = (a : Polynomial ℤ) - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ x1⟩),
      Finset.card_erase_of_mem (Finset.mem_univ x0), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    ring
  rw [hcard]
  simp only [map_sub, map_natCast, map_ofNat]
  ring

/-- Initial polynomial for $a = 1$: `degreePoly 1 b 1 = 1`. -/
theorem degreePoly_one_of_one (b : ℕ) : degreePoly 1 b 1 = 1 := by
  rw [degreePoly_def]
  have hsum :
      (∑ v : HoradamVertex 1 b 1, Polynomial.X ^ (horadamCube 1 b 1).degree v) =
        ∑ x : Fin 1, (Polynomial.X : Polynomial ℤ) ^ (pathGraph 1).degree x := by
    refine Fintype.sum_equiv (horadamCubeOneIsoPathGraph 1 b).toEquiv _ _ fun v ↦ ?_
    rw [← SimpleGraph.Iso.degree_eq (horadamCubeOneIsoPathGraph 1 b) v]
    rfl
  rw [hsum, Fintype.sum_unique]
  have hdeg : (pathGraph 1).degree default = 0 := by rw [pathGraph_degree_eq]; simp
  rw [hdeg, pow_zero]

private lemma sum_pairShift_fin {b : ℕ} (hb : 1 ≤ b) :
    ∑ y : Fin b,
        (Polynomial.X : Polynomial ℤ) ^
          ((pathGraph b).degree y + if y.val = 0 then 1 else 0) =
      Polynomial.X + Polynomial.C ((b : ℤ) - 1) * Polynomial.X ^ 2 := by
  let ylast : Fin b := ⟨b - 1, Nat.sub_lt hb zero_lt_one⟩
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ylast)]
  have hlast : (pathGraph b).degree ylast + (if ylast.val = 0 then 1 else 0) = 1 := by
    rw [pair_degree_shift hb]; simp [ylast]
  have hrest :
      ∑ y ∈ Finset.univ.erase ylast,
          (Polynomial.X : Polynomial ℤ) ^ ((pathGraph b).degree y + if y.val = 0 then 1 else 0) =
        ∑ _y ∈ Finset.univ.erase ylast, (Polynomial.X : Polynomial ℤ) ^ 2 := by
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    rw [Finset.mem_erase] at hy
    have hne : y.val ≠ b - 1 := fun h ↦ hy.1 (Fin.ext h)
    rw [pair_degree_shift hb, ite_eq_right_iff.mpr (fun h ↦ False.elim (hne h))]
  rw [hlast, hrest, Finset.sum_const, nsmul_eq_mul]
  have hcard : ((Finset.univ.erase ylast).card : Polynomial ℤ) = (b : Polynomial ℤ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ ylast), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub hb, Nat.cast_one]
  rw [hcard]
  simp only [pow_one, map_sub, map_natCast, map_one]

private lemma sum_decomp_horadamVertex {a b n : ℕ}
    (f : HoradamVertex a b (n + 2) → Polynomial ℤ) :
    (∑ v : HoradamVertex a b (n + 2), f v) =
      (∑ x : Fin a, ∑ α : HoradamVertex a b (n + 1), f (horadamVertexConsSingle x.isLt α)) +
        (∑ y : Fin b, ∑ β : HoradamVertex a b n,
          f (horadamVertexConsPair (Nat.le_add_right a y.val)
            (Nat.add_lt_add_left y.isLt a) β)) := by
  rw [← Equiv.sum_comp (horadamVertexDecompEquiv a b n).symm f, Fintype.sum_sum_type,
    Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp

/-- Initial polynomial for $a = 1, b \ge 1$ at $n = 2$:
`degreePoly 1 b 2 = 2 Y + (b - 1) Y^2`. -/
theorem degreePoly_two_of_one {b : ℕ} (hb : 1 ≤ b) :
    degreePoly 1 b 2 = 2 * Polynomial.X + Polynomial.C ((b : ℤ) - 1) * Polynomial.X ^ 2 := by
  rw [degreePoly_def, sum_decomp_horadamVertex]
  have hleft :
      (∑ x : Fin 1, ∑ α : HoradamVertex 1 b 1,
          (Polynomial.X : Polynomial ℤ) ^
            (horadamCube 1 b 2).degree (horadamVertexConsSingle x.isLt α)) =
        Polynomial.X := by
    rw [Fintype.sum_unique, ← Equiv.sum_comp (horadamVertexOneEquiv 1 b).symm, Fintype.sum_unique]
    let α₀ : HoradamVertex 1 b 1 := (horadamVertexOneEquiv 1 b).symm 0
    have hα₀ : α₀ = horadamVertexConsSingle Nat.zero_lt_one (horadamVertexEmpty 1 b) := by
      apply Subtype.ext
      ext i
      rw [Fin.eq_zero i, horadamVertexOneEquiv_symm_apply, horadamVertexConsSingle_apply,
        Fin.cons_zero]
      rfl
    have hdeg1 : (pathGraph 1).degree (default : Fin 1) = 0 := by rw [pathGraph_degree_eq]; simp
    have hdeg2 : (horadamCube 1 b 1).degree α₀ = 0 := by
      have hiso := SimpleGraph.Iso.degree_eq (horadamCubeOneIsoPathGraph 1 b) α₀
      rw [← hiso, pathGraph_degree_eq]
      simp [Fin.eq_zero]
    have hcond : (default : Fin 1).val = 0 ∧ 1 ≤ b ∧
        ∃ β : HoradamVertex 1 b 0, α₀ = horadamVertexConsSingle Nat.zero_lt_one β :=
      ⟨congrArg Fin.val (Fin.eq_zero (default : Fin 1)), hb, horadamVertexEmpty 1 b, hα₀⟩
    change (Polynomial.X : Polynomial ℤ) ^
        (horadamCube 1 b 2).degree (horadamVertexConsSingle (default : Fin 1).isLt α₀) =
      Polynomial.X
    rw [degree_horadamVertexConsSingle le_rfl default α₀, hdeg1, hdeg2,
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h hcond)), zero_add, zero_add, pow_one]
  have hright :
      (∑ y : Fin b, ∑ β : HoradamVertex 1 b 0,
          (Polynomial.X : Polynomial ℤ) ^
            (horadamCube 1 b 2).degree
              (horadamVertexConsPair (Nat.le_add_right 1 y.val)
                (Nat.add_lt_add_left y.isLt 1) β)) =
        Polynomial.X + Polynomial.C ((b : ℤ) - 1) * Polynomial.X ^ 2 := by
    have hterm : ∀ y : Fin b,
        (∑ β : HoradamVertex 1 b 0,
          (Polynomial.X : Polynomial ℤ) ^
            (horadamCube 1 b 2).degree
              (horadamVertexConsPair (Nat.le_add_right 1 y.val)
                (Nat.add_lt_add_left y.isLt 1) β)) =
          (Polynomial.X : Polynomial ℤ) ^
            ((pathGraph b).degree y + if y.val = 0 then 1 else 0) := by
      intro y
      rw [Fintype.sum_unique, degree_horadamVertexConsPair le_rfl hb y default]
      have hbot : (horadamCube 1 b 0).degree (default : HoradamVertex 1 b 0) = 0 :=
        SimpleGraph.degree_eq_zero_of_subsingleton _
      rw [hbot, add_zero]
    simp_rw [hterm]
    exact sum_pairShift_fin hb
  rw [hleft, hright]
  ring

/-- Recurrence for `degreeZeroPoly` when $a \ge 2, b \ge 1$:
`degreeZeroPoly a b (n + 2) = Y * degreePoly a b (n + 1) + (Y^3 - Y^2) * degreePoly a b n`. -/
theorem degreeZeroPoly_two_le_succ {a b : ℕ} (ha : 2 ≤ a) (hb : 1 ≤ b) (n : ℕ) :
    degreeZeroPoly a b (n + 2) =
      Polynomial.X * degreePoly a b (n + 1) +
        (Polynomial.X ^ 3 - Polynomial.X ^ 2) * degreePoly a b n := by
  rw [degreeZeroPoly_succ (by omega : 1 ≤ a)]
  let emb : HoradamVertex a b n ↪ HoradamVertex a b (n + 1) :=
    ⟨horadamVertexConsSingle (Nat.sub_lt (by omega : 1 ≤ a) zero_lt_one),
      horadamVertexConsSingle_inj (Nat.sub_lt (by omega : 1 ≤ a) zero_lt_one)⟩
  let S : Finset (HoradamVertex a b (n + 1)) := Finset.univ.map emb
  have hmem : ∀ α : HoradamVertex a b (n + 1),
      α ∈ S ↔
        ∃ β : HoradamVertex a b n,
          α = horadamVertexConsSingle (Nat.sub_lt (by omega : 1 ≤ a) zero_lt_one) β := by
    intro α
    simp [S, emb, eq_comm]
  have hp1 : (pathGraph a).degree ⟨0, by omega⟩ = 1 := by
    rw [pathGraph_degree_eq]; dsimp; split_ifs <;> omega
  have hterm : ∀ α : HoradamVertex a b (n + 1),
      (Polynomial.X : Polynomial ℤ) ^
          (horadamCube a b (n + 2)).degree (horadamVertexConsSingle (by omega : 0 < a) α) =
        Polynomial.X * (Polynomial.X : Polynomial ℤ) ^ (horadamCube a b (n + 1)).degree α +
          if α ∈ S then
            (Polynomial.X : Polynomial ℤ) ^ ((horadamCube a b (n + 1)).degree α + 2) -
              (Polynomial.X : Polynomial ℤ) ^ ((horadamCube a b (n + 1)).degree α + 1)
          else 0 := by
    intro α
    rw [degree_horadamVertexConsSingle (by omega : 1 ≤ a) ⟨0, by omega⟩ α, hp1]
    have hiff : ((⟨0, by omega⟩ : Fin a).val = 0 ∧ 1 ≤ b ∧
        ∃ β : HoradamVertex a b n,
          α = horadamVertexConsSingle (Nat.sub_lt (by omega : 1 ≤ a) zero_lt_one) β) ↔ α ∈ S := by
      constructor
      · rintro ⟨_, _, h⟩; exact (hmem α).mpr h
      · intro h; exact ⟨rfl, hb, (hmem α).mp h⟩
    by_cases hα : α ∈ S
    · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h (hiff.mpr hα))),
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h hα))]
      simp only [pow_add, pow_one]
      ring
    · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hα (hiff.mp h))),
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hα h))]
      simp only [add_zero, pow_add, pow_one]
  simp_rw [hterm, Finset.sum_add_distrib]
  rw [← Finset.mul_sum, ← degreePoly_def]
  congr 1
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_map]
  rw [degreePoly_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  have hdeg := degree_consSingle_last ha β
  change (Polynomial.X : Polynomial ℤ) ^
        ((horadamCube a b (n + 1)).degree
          (horadamVertexConsSingle (Nat.sub_lt (by omega : 1 ≤ a) zero_lt_one) β) + 2) -
      (Polynomial.X : Polynomial ℤ) ^
        ((horadamCube a b (n + 1)).degree
          (horadamVertexConsSingle (Nat.sub_lt (by omega : 1 ≤ a) zero_lt_one) β) + 1) =
    (Polynomial.X ^ 3 - Polynomial.X ^ 2) * (Polynomial.X : Polynomial ℤ) ^
      (horadamCube a b n).degree β
  rw [hdeg]
  ring

/-- Polynomial degree recurrence for $a \ge 2, b \ge 1$:
`degreePoly a b (n + 2) =
  (2Y + (a - 2)Y^2) degreePoly a b (n + 1) + (Y + (b - 2)Y^2 + Y^3) degreePoly a b n`. -/
theorem degreePoly_recurrence_two_le {a b : ℕ} (ha : 2 ≤ a) (hb : 1 ≤ b) (n : ℕ) :
    degreePoly a b (n + 2) =
      (2 * Polynomial.X + Polynomial.C ((a : ℤ) - 2) * Polynomial.X ^ 2) *
          degreePoly a b (n + 1) +
        (Polynomial.X + Polynomial.C ((b : ℤ) - 2) * Polynomial.X ^ 2 + Polynomial.X ^ 3) *
          degreePoly a b n := by
  rw [degreePoly_def, sum_decomp_horadamVertex]
  let x0 : Fin a := ⟨0, by omega⟩
  let x1 : Fin a := ⟨a - 1, by omega⟩
  have hne : x1 ≠ x0 := by simp [Fin.ext_iff, x0, x1]; omega
  have hinl :
      (∑ x : Fin a, ∑ α : HoradamVertex a b (n + 1),
          (Polynomial.X : Polynomial ℤ) ^
            (horadamCube a b (n + 2)).degree (horadamVertexConsSingle x.isLt α)) =
        degreeZeroPoly a b (n + 2) +
          (Polynomial.X + Polynomial.C ((a : ℤ) - 2) * Polynomial.X ^ 2) *
            degreePoly a b (n + 1) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x0)]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ x1⟩)]
    have hx0 :
        (∑ α : HoradamVertex a b (n + 1),
            (Polynomial.X : Polynomial ℤ) ^
              (horadamCube a b (n + 2)).degree (horadamVertexConsSingle x0.isLt α)) =
          degreeZeroPoly a b (n + 2) := by
      rw [degreeZeroPoly_succ (by omega : 1 ≤ a)]
    have hx1 :
        (∑ α : HoradamVertex a b (n + 1),
            (Polynomial.X : Polynomial ℤ) ^
              (horadamCube a b (n + 2)).degree (horadamVertexConsSingle x1.isLt α)) =
          Polynomial.X * degreePoly a b (n + 1) := by
      rw [degreePoly_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [degree_horadamVertexConsSingle (by omega : 1 ≤ a) x1 α, pathGraph_degree_eq]
      have hne0 : x1.val ≠ 0 := by dsimp [x1]; omega
      have hp1 : (if 0 < x1.val then 1 else 0) + (if x1.val + 1 < a then 1 else 0) = 1 := by
        dsimp [x1]; split_ifs <;> omega
      rw [hp1, ite_eq_right_iff.mpr (fun h ↦ False.elim (hne0 h.1)), add_zero, pow_add, pow_one]
    have hmid :
        (∑ x ∈ (Finset.univ.erase x0).erase x1, ∑ α : HoradamVertex a b (n + 1),
            (Polynomial.X : Polynomial ℤ) ^
              (horadamCube a b (n + 2)).degree (horadamVertexConsSingle x.isLt α)) =
          Polynomial.C ((a : ℤ) - 2) * Polynomial.X ^ 2 * degreePoly a b (n + 1) := by
      have hterm : ∀ x ∈ (Finset.univ.erase x0).erase x1,
          (∑ α : HoradamVertex a b (n + 1),
              (Polynomial.X : Polynomial ℤ) ^
                (horadamCube a b (n + 2)).degree (horadamVertexConsSingle x.isLt α)) =
            Polynomial.X ^ 2 * degreePoly a b (n + 1) := by
        intro x hx
        rw [Finset.mem_erase, Finset.mem_erase] at hx
        have h0 : x.val ≠ 0 := fun h ↦ hx.2.1 (Fin.ext h)
        have h1 : x.val ≠ a - 1 := fun h ↦ hx.1 (Fin.ext h)
        rw [degreePoly_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [degree_horadamVertexConsSingle (by omega : 1 ≤ a) x α, pathGraph_degree_eq]
        have hp2 : (if 0 < x.val then 1 else 0) + (if x.val + 1 < a then 1 else 0) = 2 := by
          split_ifs <;> omega
        rw [hp2, ite_eq_right_iff.mpr (fun h ↦ False.elim (h0 h.1)), add_zero, pow_add]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
      have hcard :
          (((Finset.univ.erase x0).erase x1).card : Polynomial ℤ) = (a : Polynomial ℤ) - 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ x1⟩),
          Finset.card_erase_of_mem (Finset.mem_univ x0), Finset.card_univ, Fintype.card_fin,
          Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
        ring
      rw [hcard]
      simp only [map_sub, map_natCast, map_ofNat]
      ring
    rw [hx0, hx1, hmid]
    ring
  have hinr :
      (∑ y : Fin b, ∑ β : HoradamVertex a b n,
          (Polynomial.X : Polynomial ℤ) ^
            (horadamCube a b (n + 2)).degree
              (horadamVertexConsPair (Nat.le_add_right a y.val)
                (Nat.add_lt_add_left y.isLt a) β)) =
        (Polynomial.X + Polynomial.C ((b : ℤ) - 1) * Polynomial.X ^ 2) * degreePoly a b n := by
    have hterm : ∀ y : Fin b,
        (∑ β : HoradamVertex a b n,
            (Polynomial.X : Polynomial ℤ) ^
              (horadamCube a b (n + 2)).degree
                (horadamVertexConsPair (Nat.le_add_right a y.val)
                  (Nat.add_lt_add_left y.isLt a) β)) =
          (Polynomial.X : Polynomial ℤ) ^ ((pathGraph b).degree y + if y.val = 0 then 1 else 0) *
            degreePoly a b n := by
      intro y
      rw [degreePoly_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      rw [degree_horadamVertexConsPair (by omega : 1 ≤ a) hb y β]
      have hassoc :
          (pathGraph b).degree y + (horadamCube a b n).degree β + (if y.val = 0 then 1 else 0) =
            ((pathGraph b).degree y + if y.val = 0 then 1 else 0) +
              (horadamCube a b n).degree β := by
        omega
      rw [hassoc, pow_add]
    simp_rw [hterm, ← Finset.sum_mul, sum_pairShift_fin hb]
  rw [hinl, hinr, degreeZeroPoly_two_le_succ ha hb n]
  simp only [map_sub, map_natCast, map_one, map_ofNat]
  ring

/-- Recurrence for `degreeZeroPoly` when $a = 1, b \ge 1$:
`degreeZeroPoly 1 b (n + 3) =
  Y * degreeZeroPoly 1 b (n + 2) + (Y + (b - 1)Y^2) * degreePoly 1 b n`. -/
theorem degreeZeroPoly_one_step {b : ℕ} (hb : 1 ≤ b) (n : ℕ) :
    degreeZeroPoly 1 b (n + 3) =
      Polynomial.X * degreeZeroPoly 1 b (n + 2) +
        (Polynomial.X + Polynomial.C ((b : ℤ) - 1) * Polynomial.X ^ 2) * degreePoly 1 b n := by
  rw [degreeZeroPoly_succ le_rfl, ← Equiv.sum_comp (horadamVertexDecompEquiv 1 b n).symm,
    Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  have hleft :
      (∑ x : Fin 1, ∑ γ : HoradamVertex 1 b (n + 1),
          (Polynomial.X : Polynomial ℤ) ^
            (horadamCube 1 b (n + 3)).degree
              (horadamVertexConsSingle Nat.zero_lt_one
                ((horadamVertexDecompEquiv 1 b n).symm (Sum.inl (x, γ))))) =
        Polynomial.X * degreeZeroPoly 1 b (n + 2) := by
    rw [Fintype.sum_unique, degreeZeroPoly_succ le_rfl, Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    have hdef : (default : Fin 1) = ⟨0, Nat.zero_lt_one⟩ := Subsingleton.elim _ _
    rw [horadamVertexDecompEquiv_symm_inl,
      degree_horadamVertexConsSingle le_rfl ⟨0, Nat.zero_lt_one⟩
        (horadamVertexConsSingle (default : Fin 1).isLt γ)]
    have hp0 : (pathGraph 1).degree ⟨0, Nat.zero_lt_one⟩ = 0 := by rw [pathGraph_degree_eq]; simp
    have hcond : (⟨0, Nat.zero_lt_one⟩ : Fin 1).val = 0 ∧ 1 ≤ b ∧
        ∃ β : HoradamVertex 1 b (n + 1),
          horadamVertexConsSingle (default : Fin 1).isLt γ =
            horadamVertexConsSingle Nat.zero_lt_one β :=
      ⟨rfl, hb, γ, by rw [hdef]⟩
    rw [hp0, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hcond)), zero_add, hdef,
      add_comm ((horadamCube 1 b (n + 2)).degree _) 1, pow_add, pow_one]
  have hright :
      (∑ y : Fin b, ∑ δ : HoradamVertex 1 b n,
          (Polynomial.X : Polynomial ℤ) ^
            (horadamCube 1 b (n + 3)).degree
              (horadamVertexConsSingle Nat.zero_lt_one
                ((horadamVertexDecompEquiv 1 b n).symm (Sum.inr (y, δ))))) =
        (Polynomial.X + Polynomial.C ((b : ℤ) - 1) * Polynomial.X ^ 2) * degreePoly 1 b n := by
    have hterm : ∀ y : Fin b,
        (∑ δ : HoradamVertex 1 b n,
            (Polynomial.X : Polynomial ℤ) ^
              (horadamCube 1 b (n + 3)).degree
                (horadamVertexConsSingle Nat.zero_lt_one
                  ((horadamVertexDecompEquiv 1 b n).symm (Sum.inr (y, δ))))) =
          (Polynomial.X : Polynomial ℤ) ^ ((pathGraph b).degree y + if y.val = 0 then 1 else 0) *
            degreePoly 1 b n := by
      intro y
      rw [degreePoly_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun δ _ ↦ ?_
      rw [horadamVertexDecompEquiv_symm_inr,
        degree_horadamVertexConsSingle le_rfl ⟨0, Nat.zero_lt_one⟩ _]
      have hp0 : (pathGraph 1).degree ⟨0, Nat.zero_lt_one⟩ = 0 := by rw [pathGraph_degree_eq]; simp
      have hnot : ¬ ((⟨0, Nat.zero_lt_one⟩ : Fin 1).val = 0 ∧ 1 ≤ b ∧
          ∃ β : HoradamVertex 1 b (n + 1),
            horadamVertexConsPair (Nat.le_add_right 1 y.val) (Nat.add_lt_add_left y.isLt 1) δ =
              horadamVertexConsSingle Nat.zero_lt_one β) := by
        rintro ⟨_, _, β, heq⟩
        have he := congrArg (horadamVertexDecompEquiv 1 b n) heq
        rw [horadamVertexDecompEquiv_apply_consPair,
          horadamVertexDecompEquiv_apply_consSingle] at he
        cases he
      rw [hp0, ite_eq_right_iff.mpr (fun h ↦ False.elim (hnot h)), zero_add, add_zero,
        degree_horadamVertexConsPair le_rfl hb y δ]
      have hassoc :
          (pathGraph b).degree y + (horadamCube 1 b n).degree δ + (if y.val = 0 then 1 else 0) =
            ((pathGraph b).degree y + if y.val = 0 then 1 else 0) +
              (horadamCube 1 b n).degree δ := by
        omega
      rw [hassoc, pow_add]
    simp_rw [hterm, ← Finset.sum_mul, sum_pairShift_fin hb]
  rw [hleft, hright]

/-- Canonical decomposition identity for `degreePoly 1 b (n + 2)` ($b \ge 1$):
`degreePoly 1 b (n + 2) = degreeZeroPoly 1 b (n + 2) + (Y + (b - 1)Y^2) * degreePoly 1 b n`. -/
theorem degreePoly_one_split {b : ℕ} (hb : 1 ≤ b) (n : ℕ) :
    degreePoly 1 b (n + 2) =
      degreeZeroPoly 1 b (n + 2) +
        (Polynomial.X + Polynomial.C ((b : ℤ) - 1) * Polynomial.X ^ 2) * degreePoly 1 b n := by
  rw [degreePoly_def, sum_decomp_horadamVertex]
  have hleft :
      (∑ x : Fin 1, ∑ α : HoradamVertex 1 b (n + 1),
          (Polynomial.X : Polynomial ℤ) ^
            (horadamCube 1 b (n + 2)).degree (horadamVertexConsSingle x.isLt α)) =
        degreeZeroPoly 1 b (n + 2) := by
    rw [Fintype.sum_unique, degreeZeroPoly_succ le_rfl]
  have hright :
      (∑ y : Fin b, ∑ β : HoradamVertex 1 b n,
          (Polynomial.X : Polynomial ℤ) ^
            (horadamCube 1 b (n + 2)).degree
              (horadamVertexConsPair (Nat.le_add_right 1 y.val)
                (Nat.add_lt_add_left y.isLt 1) β)) =
        (Polynomial.X + Polynomial.C ((b : ℤ) - 1) * Polynomial.X ^ 2) * degreePoly 1 b n := by
    have hterm : ∀ y : Fin b,
        (∑ β : HoradamVertex 1 b n,
            (Polynomial.X : Polynomial ℤ) ^
              (horadamCube 1 b (n + 2)).degree
                (horadamVertexConsPair (Nat.le_add_right 1 y.val)
                  (Nat.add_lt_add_left y.isLt 1) β)) =
          (Polynomial.X : Polynomial ℤ) ^ ((pathGraph b).degree y + if y.val = 0 then 1 else 0) *
            degreePoly 1 b n := by
      intro y
      rw [degreePoly_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      rw [degree_horadamVertexConsPair le_rfl hb y β]
      have hassoc :
          (pathGraph b).degree y + (horadamCube 1 b n).degree β + (if y.val = 0 then 1 else 0) =
            ((pathGraph b).degree y + if y.val = 0 then 1 else 0) +
              (horadamCube 1 b n).degree β := by
        omega
      rw [hassoc, pow_add]
    simp_rw [hterm, ← Finset.sum_mul, sum_pairShift_fin hb]
  rw [hleft, hright]

/-- Polynomial degree recurrence for $a = 1, b \ge 1$:
`degreePoly 1 b (n + 3) = Y * degreePoly 1 b (n + 2) + (Y + (b - 1)Y^2) * degreePoly 1 b (n + 1) +
(Y + (b - 2)Y^2 - (b - 1)Y^3) * degreePoly 1 b n`. -/
theorem degreePoly_recurrence_one {b : ℕ} (hb : 1 ≤ b) (n : ℕ) :
    degreePoly 1 b (n + 3) =
      Polynomial.X * degreePoly 1 b (n + 2) +
        (Polynomial.X + Polynomial.C ((b : ℤ) - 1) * Polynomial.X ^ 2) * degreePoly 1 b (n + 1) +
        (Polynomial.X + Polynomial.C ((b : ℤ) - 2) * Polynomial.X ^ 2 -
          Polynomial.C ((b : ℤ) - 1) * Polynomial.X ^ 3) * degreePoly 1 b n := by
  have h1 := degreePoly_one_split hb (n + 1)
  have h2 := degreeZeroPoly_one_step hb n
  have h3 := degreePoly_one_split hb n
  simp only [map_sub, map_natCast, map_one, map_ofNat] at h1 h2 h3 ⊢
  linear_combination h1 + h2 - Polynomial.X * h3

/-- **Theorem 9 (initial values)**: for $a \ge 2$, $\Delta_{0,0} = 1$, $\Delta_{1,1} = 2$,
$\Delta_{1,2} = a - 2$, and $\Delta_{1,k} = 0$ for $k \neq 1, 2$. -/
theorem degreeCount_init_two_le {a : ℕ} (ha : 2 ≤ a) (b : ℕ) :
    degreeCount a b 0 0 = 1 ∧
      degreeCount a b 1 1 = 2 ∧
      degreeCount a b 1 2 = a - 2 ∧
      ∀ k : ℕ, k ≠ 1 → k ≠ 2 → degreeCount a b 1 k = 0 := by
  have h0 : (degreeCount a b 0 0 : ℤ) = 1 := by
    rw [← coeff_degreePoly, degreePoly_zero, Polynomial.coeff_one]; simp
  have h1 : ∀ k : ℕ, (degreeCount a b 1 k : ℤ) =
      (2 * (Polynomial.X : Polynomial ℤ) + Polynomial.C ((a : ℤ) - 2) * Polynomial.X ^ 2).coeff
        k := by
    intro k
    rw [← coeff_degreePoly, degreePoly_one_of_two_le ha b]
  refine ⟨by omega, ?_, ?_, ?_⟩
  · have := h1 1
    simp only [Polynomial.coeff_add, Polynomial.coeff_ofNat_mul, Polynomial.coeff_X,
      Polynomial.coeff_C_mul_X_pow] at this
    norm_num at this
    omega
  · have := h1 2
    simp only [Polynomial.coeff_add, Polynomial.coeff_ofNat_mul, Polynomial.coeff_X,
      Polynomial.coeff_C_mul_X_pow] at this
    norm_num at this
    omega
  · intro k hk1 hk2
    have := h1 k
    simp only [Polynomial.coeff_add, Polynomial.coeff_ofNat_mul, Polynomial.coeff_X,
      Polynomial.coeff_C_mul_X_pow] at this
    split_ifs at this <;> omega

/-- **Theorem 9 (recurrence, $a \ge 2, b \ge 1$)**: for $n \in \mathbb{N}$ and $k \in \mathbb{Z}$,
$\Delta_{n+2, k} = 2\Delta_{n+1, k-1} + (a - 2)\Delta_{n+1, k-2} + \Delta_{n, k-1} +
(b - 2)\Delta_{n, k-2} + \Delta_{n, k-3}$. -/
theorem degreeCountInt_recurrence_two_le {a b : ℕ} (ha : 2 ≤ a) (hb : 1 ≤ b) (n : ℕ) (k : ℤ) :
    (degreeCountInt a b (n + 2) k : ℤ) =
      2 * degreeCountInt a b (n + 1) (k - 1) +
        ((a : ℤ) - 2) * degreeCountInt a b (n + 1) (k - 2) +
        degreeCountInt a b n (k - 1) +
        ((b : ℤ) - 2) * degreeCountInt a b n (k - 2) +
        degreeCountInt a b n (k - 3) := by
  have h := congrArg (fun P ↦ coeffInt P k) (degreePoly_recurrence_two_le ha hb n)
  have hexp :
      (2 * Polynomial.X + Polynomial.C ((a : ℤ) - 2) * Polynomial.X ^ 2) *
            degreePoly a b (n + 1) +
          (Polynomial.X + Polynomial.C ((b : ℤ) - 2) * Polynomial.X ^ 2 + Polynomial.X ^ 3) *
            degreePoly a b n =
        Polynomial.C (2 : ℤ) * (Polynomial.X ^ 1 * degreePoly a b (n + 1)) +
          Polynomial.C ((a : ℤ) - 2) * (Polynomial.X ^ 2 * degreePoly a b (n + 1)) +
          (Polynomial.X ^ 1 * degreePoly a b n +
            Polynomial.C ((b : ℤ) - 2) * (Polynomial.X ^ 2 * degreePoly a b n) +
            Polynomial.X ^ 3 * degreePoly a b n) := by
    simp only [map_ofNat]
    ring
  rw [hexp] at h
  simp only [coeffInt_add, coeffInt_C_mul, coeffInt_X_pow_mul, coeffInt_degreePoly,
    Nat.cast_one, Nat.cast_ofNat] at h
  linarith

/-- **Theorem 10 (repaired initial values, $a = 1, b \ge 1$)**: $\Delta_{0,0} = 1$,
$\Delta_{1,0} = 1$, $\Delta_{1,1} = 0$, $\Delta_{2,1} = 2$, and $\Delta_{2,2} = b - 1$. -/
theorem degreeCount_init_one {b : ℕ} (hb : 1 ≤ b) :
    degreeCount 1 b 0 0 = 1 ∧
      degreeCount 1 b 1 0 = 1 ∧
      degreeCount 1 b 1 1 = 0 ∧
      degreeCount 1 b 2 1 = 2 ∧
      degreeCount 1 b 2 2 = b - 1 := by
  have h0 : (degreeCount 1 b 0 0 : ℤ) = 1 := by
    rw [← coeff_degreePoly, degreePoly_zero, Polynomial.coeff_one]; simp
  have h10 : (degreeCount 1 b 1 0 : ℤ) = 1 := by
    rw [← coeff_degreePoly, degreePoly_one_of_one, Polynomial.coeff_one]; simp
  have h11 : (degreeCount 1 b 1 1 : ℤ) = 0 := by
    rw [← coeff_degreePoly, degreePoly_one_of_one, Polynomial.coeff_one]
    simp
  have h2 : ∀ k : ℕ, (degreeCount 1 b 2 k : ℤ) =
      (2 * (Polynomial.X : Polynomial ℤ) + Polynomial.C ((b : ℤ) - 1) * Polynomial.X ^ 2).coeff
        k := by
    intro k
    rw [← coeff_degreePoly, degreePoly_two_of_one hb]
  refine ⟨by omega, by omega, by omega, ?_, ?_⟩
  · have := h2 1
    simp only [Polynomial.coeff_add, Polynomial.coeff_ofNat_mul, Polynomial.coeff_X,
      Polynomial.coeff_C_mul_X_pow] at this
    norm_num at this
    omega
  · have := h2 2
    simp only [Polynomial.coeff_add, Polynomial.coeff_ofNat_mul, Polynomial.coeff_X,
      Polynomial.coeff_C_mul_X_pow] at this
    norm_num at this
    omega

/-- **Theorem 10 (recurrence, $a = 1, b \ge 1$)**: for all $n \in \mathbb{N}$ and
$k \in \mathbb{Z}$, $\Delta_{n+3, k} = \Delta_{n+2, k-1} + \Delta_{n+1, k-1} +
(b - 1)\Delta_{n+1, k-2} + \Delta_{n, k-1} + (b - 2)\Delta_{n, k-2} - (b - 1)\Delta_{n, k-3}$. -/
theorem degreeCountInt_recurrence_one {b : ℕ} (hb : 1 ≤ b) (n : ℕ) (k : ℤ) :
    (degreeCountInt 1 b (n + 3) k : ℤ) =
      degreeCountInt 1 b (n + 2) (k - 1) +
        degreeCountInt 1 b (n + 1) (k - 1) +
        ((b : ℤ) - 1) * degreeCountInt 1 b (n + 1) (k - 2) +
        degreeCountInt 1 b n (k - 1) +
        ((b : ℤ) - 2) * degreeCountInt 1 b n (k - 2) -
        ((b : ℤ) - 1) * degreeCountInt 1 b n (k - 3) := by
  have h := congrArg (fun P ↦ coeffInt P k) (degreePoly_recurrence_one hb n)
  have hexp :
      Polynomial.X * degreePoly 1 b (n + 2) +
          (Polynomial.X + Polynomial.C ((b : ℤ) - 1) * Polynomial.X ^ 2) * degreePoly 1 b (n + 1) +
          (Polynomial.X + Polynomial.C ((b : ℤ) - 2) * Polynomial.X ^ 2 -
            Polynomial.C ((b : ℤ) - 1) * Polynomial.X ^ 3) * degreePoly 1 b n =
        Polynomial.X ^ 1 * degreePoly 1 b (n + 2) +
          Polynomial.X ^ 1 * degreePoly 1 b (n + 1) +
          Polynomial.C ((b : ℤ) - 1) * (Polynomial.X ^ 2 * degreePoly 1 b (n + 1)) +
          Polynomial.X ^ 1 * degreePoly 1 b n +
          Polynomial.C ((b : ℤ) - 2) * (Polynomial.X ^ 2 * degreePoly 1 b n) -
          Polynomial.C ((b : ℤ) - 1) * (Polynomial.X ^ 3 * degreePoly 1 b n) := by
    ring
  rw [hexp] at h
  simp only [coeffInt_add, coeffInt_sub, coeffInt_C_mul, coeffInt_X_pow_mul,
    coeffInt_degreePoly, Nat.cast_one, Nat.cast_ofNat] at h
  linarith

/-- Discrepancy witness for `main.tex` line 882 (Theorem 10): for $a = 1, b = 1$ and $a = 1, b = 2$,
$\Delta_{1,0} = 1$ and $\Delta_{2,2} = b - 1$ (refuting the printed $\Delta_{2,2} = b - 2$). -/
theorem discrepancy_thm10_init_witness :
    degreeCount 1 1 1 0 = 1 ∧ degreeCount 1 1 2 2 = 0 ∧
      degreeCount 1 2 1 0 = 1 ∧ degreeCount 1 2 2 2 = 1 := by
  have h1 := degreeCount_init_one (b := 1) le_rfl
  have h2 := degreeCount_init_one (b := 2) (by decide)
  exact ⟨h1.2.1, by simpa using h1.2.2.2.2, h2.2.1, by simpa using h2.2.2.2.2⟩

/-- Discrepancy witness for `main.tex` line 932 (Table 2, $a = 1, b = 2$, row $n = 1$):
$\Delta_{1,0} = 1$ and $\Delta_{1,1} = 0$ (refuting the printed $\Delta_{1,1} = 1$). -/
theorem discrepancy_table2_one_two_row1 :
    degreeCount 1 2 1 0 = 1 ∧ degreeCount 1 2 1 1 = 0 := by
  have h := degreeCount_init_one (b := 2) (by decide)
  exact ⟨h.2.1, h.2.2.1⟩

/-- Boundary witness showing why $b \ge 1$ is required in Theorem 9: for $a = 2, b = 0, n = 2$,
$\Pi^{2,0}_2 \cong P_2 \square P_2$ is a $4$-cycle with $\Delta_{2,2} = 4$, whereas the recurrence
RHS at $b = 0$ evaluates to $2 \cdot \Delta_{1,1} + 0 - 2 \cdot \Delta_{0,0} = 2$. -/
theorem discrepancy_thm9_b_zero_counterexample :
    degreeCount 2 0 2 2 = 4 ∧
      (2 * (degreeCountInt 2 0 1 1 : ℤ) + ((2 : ℤ) - 2) * degreeCountInt 2 0 1 0 +
        degreeCountInt 2 0 0 1 + ((0 : ℤ) - 2) * degreeCountInt 2 0 0 0 +
        degreeCountInt 2 0 0 (-1) = 2) := by
  have hdeg2 : ∀ v : HoradamVertex 2 0 2, (horadamCube 2 0 2).degree v = 2 := by
    intro v
    have hiso := SimpleGraph.Iso.degree_eq (horadamCubeZeroIsoBoxPower 2 2) v
    rw [← hiso]
    set f := horadamCubeZeroIsoBoxPower 2 2 v
    let g0 : Fin 2 → Fin 2 := ![⟨1 - (f 0).val, by omega⟩, f 1]
    let g1 : Fin 2 → Fin 2 := ![f 0, ⟨1 - (f 1).val, by omega⟩]
    have hgne : g0 ≠ g1 := by
      intro h
      have h0 := congrArg Fin.val (congrFun h 0)
      have hf0 := (f 0).isLt
      dsimp [g0, g1] at h0
      omega
    have hnf : (boxPower 2 (pathGraph 2)).neighborFinset f = {g0, g1} := by
      ext g
      simp only [mem_neighborFinset, boxPower_adj, pathGraph_adj, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨i, hi, hj⟩
        rcases (by decide : ∀ x : Fin 2, x = 0 ∨ x = 1) i with rfl | rfl
        · left
          funext j
          rcases (by decide : ∀ x : Fin 2, x = 0 ∨ x = 1) j with rfl | rfl
          · have hf0 := (f 0).isLt
            have hg0 := (g 0).isLt
            apply Fin.ext
            dsimp [g0]
            omega
          · exact (hj 1 (by decide)).symm
        · right
          funext j
          rcases (by decide : ∀ x : Fin 2, x = 0 ∨ x = 1) j with rfl | rfl
          · exact (hj 0 (by decide)).symm
          · have hf1 := (f 1).isLt
            have hg1 := (g 1).isLt
            apply Fin.ext
            dsimp [g1]
            omega
      · rintro (rfl | rfl)
        · refine ⟨0, ?_, fun j hj ↦ ?_⟩
          · have hf0 := (f 0).isLt
            dsimp [g0]
            omega
          · rcases (by decide : ∀ x : Fin 2, x = 0 ∨ x = 1) j with rfl | rfl
            · exact False.elim (hj rfl)
            · rfl
        · refine ⟨1, ?_, fun j hj ↦ ?_⟩
          · have hf1 := (f 1).isLt
            dsimp [g1]
            omega
          · rcases (by decide : ∀ x : Fin 2, x = 0 ∨ x = 1) j with rfl | rfl
            · rfl
            · exact False.elim (hj rfl)
    rw [← card_neighborFinset_eq_degree, hnf, Finset.card_pair hgne]
  have hdc : degreeCount 2 0 2 2 = 4 := by
    rw [degreeCount_def]
    have hfilt :
        (Finset.univ.filter fun v : HoradamVertex 2 0 2 ↦ (horadamCube 2 0 2).degree v = 2) =
          Finset.univ := by
      ext v
      simp [hdeg2 v]
    rw [hfilt, Finset.card_univ, card_horadamVertex, horadamCount_add_two, horadamCount_one,
      horadamCount_zero]
  have hinit := degreeCount_init_two_le (a := 2) le_rfl 0
  have hdc01 : degreeCount 2 0 0 1 = 0 := by
    rw [← Int.ofNat_inj, ← coeff_degreePoly, degreePoly_zero, Polynomial.coeff_one]
    simp
  refine ⟨hdc, ?_⟩
  rw [degreeCountInt_of_neg (by omega : (-1 : ℤ) < 0),
    show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl]
  simp only [degreeCountInt_ofNat]
  rw [hinit.1, hinit.2.1, hdc01]
  norm_num

end Papers.arxiv_2410_03193
