module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aidan Carlson, Brian Hopkins, James A.
   Sellers, "Enumeration modulo 4 of overpartitions wherein only even parts can be overlined",
   arXiv:2411.03077, https://arxiv.org/abs/2411.03077, DOI:
   https://doi.org/10.47443/dml.2024.130. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_03077.Defs
public import Papers.arxiv_2411_03077.Franklin
public import Papers.arxiv_2411_03077.GlaisherSylvester

/-!
# Half-Conjugation, Self-Half-Conjugate Overpartitions, and Parity of $d_2(n)$

This module formalizes half-conjugation on overpartitions, the explicit bijection between
self-half-conjugate even-part overpartitions $H(n)$ and distinct-part partitions $Q(n)$, and the
resulting combinatorial parity characterization of $d_2(n) = |D_2(n)|$ modulo $2$, proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2411_03077.halfConjugate`, `Papers.arxiv_2411_03077.halfConjugate_snd`,
  `Papers.arxiv_2411_03077.parts_halfConjugate_of_isOverpartition`,
  `Papers.arxiv_2411_03077.parts_halfConjugate_eq`,
  `Papers.arxiv_2411_03077.halfConjugate_mem_overpartitions`,
  `Papers.arxiv_2411_03077.halfConjugate_mem_evenOverpartitions_iff`,
  `Papers.arxiv_2411_03077.halfConjugate_involutive`,
  `Papers.arxiv_2411_03077.halfConjugate_halfConjugate`,
  `Papers.arxiv_2411_03077.halfConjugate_six_example`:
  half-conjugation on overpartitions, closure on `Nat.Partition.overpartitions n` and
  `evenOverpartitions n`, unconditional involution property, and worked example at $n = 6$.
- `Papers.arxiv_2411_03077.selfHalfConjugates`, `Papers.arxiv_2411_03077.hCount`,
  `Papers.arxiv_2411_03077.mem_selfHalfConjugates_iff_isSelfConjugate`,
  `Papers.arxiv_2411_03077.selfHalfConjugatesEquivDistincts`,
  `Papers.arxiv_2411_03077.hCount_eq_card_distincts`,
  `Papers.arxiv_2411_03077.hCount_eight`:
  self-half-conjugate overpartitions $H(n)$, their bipartition characterization via
  `Nat.Partition.IsSelfConjugate`, explicit bijection $H(n) \simeq Q(n)$ via Sylvester's
  diagonal-hook map, enumeration identity $h(n) = q(n)$, and worked evaluations for $n = 8$.
- `Papers.arxiv_2411_03077.evenOverpartitionCount_mod_two_eq_hCount_mod_two`,
  `Papers.arxiv_2411_03077.evenOverpartitionCount_mod_two_eq_card_distincts_mod_two`,
  `Papers.arxiv_2411_03077.card_distincts_mod_two`,
  `Papers.arxiv_2411_03077.evenOverpartitionCount_omega_mod_two`,
  `Papers.arxiv_2411_03077.evenOverpartitionCount_mod_two_of_not_omega`,
  `Papers.arxiv_2411_03077.evenOverpartitionCount_mod_two`:
  involution-fixed-point parity reduction $d_2(n) \equiv h(n) \equiv q(n) \pmod{2}$ and the
  Munagi--Sellers parity characterization $d_2(n) \equiv 1 \pmod{2}$ iff $n = \omega_m$.

## Source correspondence

Source file: `main.tex` (arXiv:2411.03077v1):

- §3 Definition 1 and inline example (lines 318–323): `halfConjugate`,
  `parts_halfConjugate_of_isOverpartition`, `halfConjugate_mem_evenOverpartitions_iff`,
  `halfConjugate_halfConjugate`, and $(3, \overline{2}, 1) \mapsto (\overline{2}, 2, 1, 1)$
  (`halfConjugate_six_example`).
- §3 $H(n)$, Theorem 3 (`\label{hq}`, lines 323–339), and Table 5 (`\label{hctab}`,
  lines 341–355): `selfHalfConjugates`, `hCount`, `mem_selfHalfConjugates_iff_isSelfConjugate`,
  `selfHalfConjugatesEquivDistincts`, `hCount_eq_card_distincts`, `hCount_eight`, and explicit
  Table 5 pairings (`selfHalfConjugatesEquivDistincts_eight_four_two_two`,
  `selfHalfConjugatesEquivDistincts_eight_three_two_two_one`,
  `selfHalfConjugatesEquivDistincts_eight_four_two_one_one`,
  `selfHalfConjugatesEquivDistincts_eight_three_three_two`).
- §1 Theorem 1 (`\label{d2mod2}`, lines 139–146) and §3 combinatorial proof (lines 357–360):
  `evenOverpartitionCount_mod_two_eq_hCount_mod_two`,
  `evenOverpartitionCount_mod_two_eq_card_distincts_mod_two`, `card_distincts_mod_two`,
  `evenOverpartitionCount_omega_mod_two`, `evenOverpartitionCount_mod_two_of_not_omega`, and
  `evenOverpartitionCount_mod_two`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2411_03077

/-! ### Private Multiset, Partition, and Parity Helpers -/

private def ofList (n : ℕ) (l : List ℕ) (hl : ∀ a ∈ l, 0 < a) (hs : l.sum = n) :
    Nat.Partition n where
  parts := l
  parts_pos ha := hl _ (Multiset.mem_coe.mp ha)
  parts_sum := (Multiset.sum_coe l).trans hs

private theorem sort_coe_of_pairwise {l : List ℕ} (h : l.Pairwise (· ≥ ·)) :
    (l : Multiset ℕ).sort (· ≥ ·) = l :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ by omega)
    (Multiset.pairwise_sort _ _) h (Multiset.coe_eq_coe.mp (Multiset.sort_eq (l : Multiset ℕ) _))

private theorem parts_ofSums_eq {n : ℕ} {l : Multiset ℕ} (hl : l.sum = n)
    (hne : ∀ x ∈ l, x ≠ 0) :
    (Nat.Partition.ofSums n l hl).parts = l := by
  simp only [Nat.Partition.ofSums_parts]
  exact Multiset.filter_eq_self.mpr hne

private theorem val_le_parts_of_subset {n : ℕ} {p : Nat.Partition n} {S : Finset ℕ}
    (hS : S ⊆ p.parts.toFinset) : S.val ≤ p.parts :=
  (Multiset.le_iff_subset S.nodup).mpr fun _ ha ↦ Multiset.mem_toFinset.mp (hS ha)

private theorem sum_sub_add_of_le {s t : Multiset ℕ} (h : t ≤ s) :
    (s - t).sum + t.sum = s.sum := by
  rw [← Multiset.sum_add, Multiset.sub_add_cancel h]

private theorem sigma_sub_both_ext {α : Type*} {f g : α → ℕ}
    {P : ∀ a, Nat.Partition (f a) → Prop} {Q : ∀ a, Nat.Partition (g a) → Prop}
    {x y : Σ a : α, {p : Nat.Partition (f a) // P a p} × {q : Nat.Partition (g a) // Q a q}}
    (h1 : x.1 = y.1) (h2 : x.2.1.1.parts = y.2.1.1.parts) (h3 : x.2.2.1.parts = y.2.2.1.parts) :
    x = y := by
  obtain ⟨a₁, ⟨p₁, _⟩, ⟨q₁, _⟩⟩ := x
  obtain ⟨a₂, ⟨p₂, _⟩, ⟨q₂, _⟩⟩ := y
  dsimp at h1 h2 h3
  subst h1
  exact congrArg (Sigma.mk a₁)
    (Prod.ext (Subtype.ext (Nat.Partition.ext h2)) (Subtype.ext (Nat.Partition.ext h3)))

private theorem conjugate_eq_of_sort {m N : ℕ} {μ ν : Nat.Partition m} {l₁ l₂ : List ℕ}
    (h₁ : μ.parts.sort (· ≥ ·) = l₁) (h₂ : ν.parts.sort (· ≥ ·) = l₂)
    (hlen₁ : l₁.length ≤ N) (hlen₂ : l₂.length ≤ N)
    (hmax₁ : ∀ x ∈ l₁, x ≤ N) (hmax₂ : ∀ x ∈ l₂, x ≤ N)
    (hcheck : ∀ i ∈ Finset.range N, ∀ j ∈ Finset.range N,
      (i < l₁.getD j 0 ↔ j < l₂.getD i 0)) :
    μ.conjugate = ν := by
  apply YoungDiagram.ofPartition_injective
  rw [YoungDiagram.ofPartition_conjugate, YoungDiagram.ext_iff, Finset.ext_iff]
  intro ⟨i, j⟩
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, YoungDiagram.mem_transpose]
  dsimp only [Prod.swap]
  rw [YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen,
    YoungDiagram.rowLen_ofPartition, YoungDiagram.rowLen_ofPartition, h₁, h₂]
  by_cases hi : i < N <;> by_cases hj : j < N
  · exact hcheck i (Finset.mem_range.mpr hi) j (Finset.mem_range.mpr hj)
  · have h1 : l₁.getD j 0 = 0 := List.getD_eq_default _ _ (by omega)
    have h2 : l₂.getD i 0 ≤ N := by
      rcases lt_or_ge i l₂.length with hilt | hige
      · rw [List.getD_eq_getElem _ _ hilt]
        exact hmax₂ _ (List.getElem_mem hilt)
      · rw [List.getD_eq_default _ _ hige]
        exact Nat.zero_le N
    omega
  · have h2 : l₂.getD i 0 = 0 := List.getD_eq_default _ _ (by omega)
    have h1 : l₁.getD j 0 ≤ N := by
      rcases lt_or_ge j l₁.length with hjlt | hjge
      · rw [List.getD_eq_getElem _ _ hjlt]
        exact hmax₁ _ (List.getElem_mem hjlt)
      · rw [List.getD_eq_default _ _ hjge]
        exact Nat.zero_le N
    omega
  · have h1 : l₁.getD j 0 = 0 := List.getD_eq_default _ _ (by omega)
    have h2 : l₂.getD i 0 = 0 := List.getD_eq_default _ _ (by omega)
    omega

private theorem isSelfConjugate_of_sort {m N : ℕ} {μ : Nat.Partition m} {l : List ℕ}
    (h : μ.parts.sort (· ≥ ·) = l) (hlen : l.length ≤ N) (hmax : ∀ x ∈ l, x ≤ N)
    (hcheck : ∀ i ∈ Finset.range N, ∀ j ∈ Finset.range N,
      (i < l.getD j 0 ↔ j < l.getD i 0)) :
    μ.IsSelfConjugate :=
  Nat.Partition.isSelfConjugate_iff.mpr
    (conjugate_eq_of_sort h h hlen hlen hmax hmax hcheck)

private theorem even_card_of_involutive_ne_aux {α : Type*} (f : α → α) :
    ∀ k : ℕ, ∀ T : Finset α, T.card = k →
      (∀ x ∈ T, f x ∈ T) → (∀ x ∈ T, f (f x) = x) → (∀ x ∈ T, f x ≠ x) → Even T.card := by
  classical
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro T hk hmem hinv hne
    rcases T.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · simp
    · have hfa_mem : f a ∈ T := hmem a ha
      have hfa_ne : f a ≠ a := hne a ha
      let T' := (T.erase a).erase (f a)
      have hfa_erase : f a ∈ T.erase a := Finset.mem_erase.mpr ⟨hfa_ne, hfa_mem⟩
      have hcard1 : (T.erase a).card + 1 = T.card := Finset.card_erase_add_one ha
      have hcard2 : T'.card + 1 = (T.erase a).card := Finset.card_erase_add_one hfa_erase
      have hlt : T'.card < k := by omega
      have hmem' : ∀ x ∈ T', f x ∈ T' := by
        intro x hx
        rw [Finset.mem_erase, Finset.mem_erase] at hx
        rcases hx with ⟨hx_fa, hx_a, hxT⟩
        refine Finset.mem_erase.mpr ⟨fun hfx_fa ↦ hx_a ?_,
          Finset.mem_erase.mpr ⟨fun hfx_a ↦ hx_fa ?_, hmem x hxT⟩⟩
        · have hfx := congrArg f hfx_fa
          rwa [hinv x hxT, hinv a ha] at hfx
        · have hfx := congrArg f hfx_a
          rwa [hinv x hxT] at hfx
      have hinv' : ∀ x ∈ T', f (f x) = x := fun x hx ↦
        hinv x (Finset.erase_subset _ _ (Finset.erase_subset _ _ hx))
      have hne' : ∀ x ∈ T', f x ≠ x := fun x hx ↦
        hne x (Finset.erase_subset _ _ (Finset.erase_subset _ _ hx))
      obtain ⟨r, hr⟩ := ih T'.card hlt T' rfl hmem' hinv' hne'
      refine ⟨r + 1, ?_⟩
      omega

private theorem even_card_of_involutive_ne {α : Type*} {f : α → α}
    {T : Finset α} (hmem : ∀ x ∈ T, f x ∈ T) (hinv : ∀ x ∈ T, f (f x) = x)
    (hne : ∀ x ∈ T, f x ≠ x) : Even T.card :=
  even_card_of_involutive_ne_aux f T.card T rfl hmem hinv hne

/-! ### Half-Conjugation on Overpartitions -/

/-- The **half-conjugate** of an overpartition `x = (p, S)` fixes the overlined part sizes `S` and
conjugates the subpartition of nonoverlined parts `p.parts - S.val`, recombining
`(μ.conjugate.parts + S.val, S)`. Outside `Nat.Partition.IsOverpartition`, it acts as the
identity so that `halfConjugate` is an unconditional involution on `Nat.Partition n × Finset ℕ`.
-/
def halfConjugate {n : ℕ} (x : Nat.Partition n × Finset ℕ) : Nat.Partition n × Finset ℕ :=
  if hx : Nat.Partition.IsOverpartition x.1 x.2 then
    let μ : Nat.Partition (x.1.parts - x.2.val).sum :=
      Nat.Partition.ofSums (x.1.parts - x.2.val).sum (x.1.parts - x.2.val) rfl
    let p' : Nat.Partition n :=
      ⟨μ.conjugate.parts + x.2.val,
        fun ha ↦ (Multiset.mem_add.mp ha).elim μ.conjugate.parts_pos fun hmem ↦
          x.1.parts_pos (Multiset.mem_toFinset.mp
            ((Nat.Partition.isOverpartition_iff.mp hx) (Finset.mem_val.mp hmem))),
        by
          have hle : x.2.val ≤ x.1.parts :=
            val_le_parts_of_subset (Nat.Partition.isOverpartition_iff.mp hx)
          rw [Multiset.sum_add, μ.conjugate.parts_sum, sum_sub_add_of_le hle, x.1.parts_sum]⟩
    (p', x.2)
  else x

/-- Outside `Nat.Partition.IsOverpartition`, `halfConjugate` acts as the identity. -/
theorem halfConjugate_of_not_isOverpartition {n : ℕ} {x : Nat.Partition n × Finset ℕ}
    (hx : ¬ Nat.Partition.IsOverpartition x.1 x.2) : halfConjugate x = x := by
  unfold halfConjugate
  exact dite_eq_right_of_eq_false (eq_false hx)

/-- `halfConjugate` leaves the set of overlined parts unchanged. -/
@[simp]
theorem halfConjugate_snd {n : ℕ} (x : Nat.Partition n × Finset ℕ) :
    (halfConjugate x).2 = x.2 := by
  unfold halfConjugate
  split_ifs <;> rfl

/-- On any overpartition `(x.1, x.2)`, the parts of `(halfConjugate x).1` equal the conjugate of
the nonoverlined subpartition `x.1.parts - x.2.val` plus `x.2.val`. -/
theorem parts_halfConjugate_of_isOverpartition {n : ℕ} {x : Nat.Partition n × Finset ℕ}
    (hx : Nat.Partition.IsOverpartition x.1 x.2) :
    (halfConjugate x).1.parts =
      (Nat.Partition.ofSums (x.1.parts - x.2.val).sum (x.1.parts - x.2.val) rfl).conjugate.parts +
        x.2.val := by
  unfold halfConjugate
  rw [dite_eq_left_of_eq_true (eq_true hx)]

/-- Characterization of `(halfConjugate x).1.parts` relative to any partition `μ` whose parts
equal the nonoverlined parts `x.1.parts - x.2.val`. -/
theorem parts_halfConjugate_eq {n m : ℕ} {x : Nat.Partition n × Finset ℕ}
    (hx : Nat.Partition.IsOverpartition x.1 x.2) {μ : Nat.Partition m}
    (hμ : μ.parts = x.1.parts - x.2.val) :
    (halfConjugate x).1.parts = μ.conjugate.parts + x.2.val := by
  rw [parts_halfConjugate_of_isOverpartition hx]
  have hparts :
      (Nat.Partition.ofSums (x.1.parts - x.2.val).sum (x.1.parts - x.2.val) rfl).parts =
        μ.parts := by
    rw [hμ]
    exact parts_ofSums_eq rfl fun _ ha ↦
      (x.1.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) ha)).ne'
  have hm : (x.1.parts - x.2.val).sum = m := by rw [← hμ, μ.parts_sum]
  subst hm
  rw [Nat.Partition.ext hparts]

/-- `halfConjugate` preserves the `IsOverpartition` predicate. -/
theorem halfConjugate_isOverpartition_iff {n : ℕ} {x : Nat.Partition n × Finset ℕ} :
    Nat.Partition.IsOverpartition (halfConjugate x).1 (halfConjugate x).2 ↔
      Nat.Partition.IsOverpartition x.1 x.2 := by
  by_cases hx : Nat.Partition.IsOverpartition x.1 x.2
  · simp only [hx, iff_true]
    rw [Nat.Partition.isOverpartition_iff, halfConjugate_snd,
      parts_halfConjugate_of_isOverpartition hx]
    intro a ha
    rw [Multiset.mem_toFinset, Multiset.mem_add]
    exact Or.inr (Finset.mem_val.mpr ha)
  · rw [halfConjugate_of_not_isOverpartition hx]

/-- `Nat.Partition.overpartitions n` is closed under `halfConjugate`. -/
theorem halfConjugate_mem_overpartitions {n : ℕ} {x : Nat.Partition n × Finset ℕ}
    (hx : x ∈ Nat.Partition.overpartitions n) :
    halfConjugate x ∈ Nat.Partition.overpartitions n := by
  rw [Nat.Partition.mem_overpartitions] at hx ⊢
  exact halfConjugate_isOverpartition_iff.mpr hx

/-- Membership in `Nat.Partition.overpartitions n` is invariant under `halfConjugate`. -/
theorem halfConjugate_mem_overpartitions_iff {n : ℕ} {x : Nat.Partition n × Finset ℕ} :
    halfConjugate x ∈ Nat.Partition.overpartitions n ↔ x ∈ Nat.Partition.overpartitions n := by
  simp only [Nat.Partition.mem_overpartitions, halfConjugate_isOverpartition_iff]

/-- Membership in `evenOverpartitions n` ($D_2(n)$) is invariant under `halfConjugate`. -/
theorem halfConjugate_mem_evenOverpartitions_iff {n : ℕ} {x : Nat.Partition n × Finset ℕ} :
    halfConjugate x ∈ evenOverpartitions n ↔ x ∈ evenOverpartitions n := by
  have hover := halfConjugate_isOverpartition_iff (x := x)
  simp only [Nat.Partition.isOverpartition_iff, halfConjugate_snd] at hover
  simp only [mem_evenOverpartitions, isEvenOverpartition_iff, halfConjugate_snd, hover]

/-- `evenOverpartitions n` ($D_2(n)$) is closed under `halfConjugate`. -/
theorem halfConjugate_mem_evenOverpartitions {n : ℕ} {x : Nat.Partition n × Finset ℕ}
    (hx : x ∈ evenOverpartitions n) : halfConjugate x ∈ evenOverpartitions n :=
  halfConjugate_mem_evenOverpartitions_iff.mpr hx

/-- `halfConjugate` is an unconditional involution on `Nat.Partition n × Finset ℕ`. -/
@[simp]
theorem halfConjugate_halfConjugate {n : ℕ} (x : Nat.Partition n × Finset ℕ) :
    halfConjugate (halfConjugate x) = x := by
  by_cases hx : Nat.Partition.IsOverpartition x.1 x.2
  · have hx' : Nat.Partition.IsOverpartition (halfConjugate x).1 (halfConjugate x).2 :=
      halfConjugate_isOverpartition_iff.mpr hx
    let μ : Nat.Partition (x.1.parts - x.2.val).sum :=
      Nat.Partition.ofSums (x.1.parts - x.2.val).sum (x.1.parts - x.2.val) rfl
    have hμ : μ.parts = x.1.parts - x.2.val :=
      parts_ofSums_eq rfl fun _ ha ↦
        (x.1.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) ha)).ne'
    have hparts1 : (halfConjugate x).1.parts = μ.conjugate.parts + x.2.val :=
      parts_halfConjugate_eq hx hμ
    have hμ' : μ.conjugate.parts = (halfConjugate x).1.parts - (halfConjugate x).2.val := by
      rw [halfConjugate_snd, hparts1, Multiset.add_sub_cancel_right]
    have hle : x.2.val ≤ x.1.parts :=
      val_le_parts_of_subset (Nat.Partition.isOverpartition_iff.mp hx)
    refine Prod.ext (Nat.Partition.ext ?_) (by simp)
    rw [parts_halfConjugate_eq hx' hμ', halfConjugate_snd, Nat.Partition.conjugate_conjugate, hμ,
      Multiset.sub_add_cancel hle]
  · rw [halfConjugate_of_not_isOverpartition hx, halfConjugate_of_not_isOverpartition hx]

/-- `halfConjugate` is an involution on `Nat.Partition n × Finset ℕ`. -/
theorem halfConjugate_involutive (n : ℕ) : Function.Involutive (halfConjugate (n := n)) :=
  halfConjugate_halfConjugate

/-- Concrete half-conjugation example at $n = 6$: `(3, \overline{2}, 1)` maps to
`(\overline{2}, 2, 1, 1)`. -/
theorem halfConjugate_six_example :
    halfConjugate (Nat.Partition.ofSums 6 {3, 2, 1} (by decide), ({2} : Finset ℕ)) =
      (Nat.Partition.ofSums 6 {2, 2, 1, 1} (by decide), ({2} : Finset ℕ)) := by
  let p := Nat.Partition.ofSums 6 {3, 2, 1} (by decide)
  let q := Nat.Partition.ofSums 6 {2, 2, 1, 1} (by decide)
  have hp_parts : p.parts = {3, 2, 1} := parts_ofSums_eq (by decide) (by decide)
  have hq_parts : q.parts = {2, 2, 1, 1} := parts_ofSums_eq (by decide) (by decide)
  have hx : Nat.Partition.IsOverpartition p ({2} : Finset ℕ) := by
    rw [Nat.Partition.isOverpartition_iff, hp_parts]
    decide
  let μ := Nat.Partition.ofSums 4 {3, 1} (by decide)
  let ν := Nat.Partition.ofSums 4 {2, 1, 1} (by decide)
  have hμ_parts : μ.parts = {3, 1} := parts_ofSums_eq (by decide) (by decide)
  have hν_parts : ν.parts = {2, 1, 1} := parts_ofSums_eq (by decide) (by decide)
  have hμ_sub : μ.parts = p.parts - ({2} : Finset ℕ).val := by
    rw [hμ_parts, hp_parts]
    decide
  have hμ_sort : μ.parts.sort (· ≥ ·) = [3, 1] := by
    rw [hμ_parts]
    exact sort_coe_of_pairwise (l := [3, 1]) (by decide)
  have hν_sort : ν.parts.sort (· ≥ ·) = [2, 1, 1] := by
    rw [hν_parts]
    exact sort_coe_of_pairwise (l := [2, 1, 1]) (by decide)
  have hconj : μ.conjugate = ν :=
    conjugate_eq_of_sort (N := 4) hμ_sort hν_sort (by decide) (by decide) (by decide) (by decide)
      (by decide)
  refine Prod.ext (Nat.Partition.ext ?_) (halfConjugate_snd _)
  rw [parts_halfConjugate_eq hx hμ_sub, hconj, hν_parts, hq_parts]
  decide

/-! ### Self-Half-Conjugate Partitions $H(n)$ and Bijection with $Q(n)$ -/

/-- The finite set $H(n)$ of self-half-conjugate overpartitions in $D_2(n)$. -/
def selfHalfConjugates (n : ℕ) : Finset (Nat.Partition n × Finset ℕ) :=
  (evenOverpartitions n).filter fun x ↦ halfConjugate x = x

/-- Definitional unfolding of `selfHalfConjugates`. -/
theorem selfHalfConjugates_def (n : ℕ) :
    selfHalfConjugates n = (evenOverpartitions n).filter fun x ↦ halfConjugate x = x :=
  rfl

/-- Membership characterization for `selfHalfConjugates n`. -/
@[simp, grind =]
theorem mem_selfHalfConjugates {n : ℕ} {x : Nat.Partition n × Finset ℕ} :
    x ∈ selfHalfConjugates n ↔ x ∈ evenOverpartitions n ∧ halfConjugate x = x :=
  Finset.mem_filter

/-- The counting function $h(n) = |H(n)|$ of self-half-conjugate overpartitions in $D_2(n)$. -/
def hCount (n : ℕ) : ℕ :=
  (selfHalfConjugates n).card

/-- Definitional unfolding of `hCount`. -/
theorem hCount_def (n : ℕ) : hCount n = (selfHalfConjugates n).card :=
  rfl

/-- Under `evenOverpartitionsEquiv n`, `halfConjugate x` corresponds to conjugating the
nonoverlined subpartition `μ` while keeping `ν` fixed. -/
theorem halfConjugate_eq_symm_evenOverpartitionsEquiv {n : ℕ}
    (x : {x // x ∈ evenOverpartitions n}) :
    halfConjugate x.1 =
      ((evenOverpartitionsEquiv n).symm
        ⟨(evenOverpartitionsEquiv n x).1,
          (evenOverpartitionsEquiv n x).2.1.conjugate,
          (evenOverpartitionsEquiv n x).2.2⟩).1 := by
  have hx : Nat.Partition.IsOverpartition x.1.1 x.1.2 :=
    (mem_evenOverpartitions.mp x.2).isOverpartition
  refine Prod.ext (Nat.Partition.ext ?_) ?_
  · rw [evenOverpartitionsEquiv_symm_apply_fst_parts,
      evenOverpartitionsEquiv_apply_snd_snd_parts]
    exact parts_halfConjugate_eq hx (evenOverpartitionsEquiv_apply_snd_fst_parts n x)
  · rw [halfConjugate_snd, evenOverpartitionsEquiv_symm_apply_snd,
      evenOverpartitionsEquiv_apply_snd_snd_parts]
    ext a
    simp

/-- Applying `evenOverpartitionsEquiv n` to `halfConjugate x` conjugates the nonoverlined component
and leaves the weight index and overlined component fixed. -/
theorem evenOverpartitionsEquiv_halfConjugate {n : ℕ}
    (x : {x // x ∈ evenOverpartitions n}) :
    evenOverpartitionsEquiv n ⟨halfConjugate x.1, halfConjugate_mem_evenOverpartitions x.2⟩ =
      ⟨(evenOverpartitionsEquiv n x).1,
        (evenOverpartitionsEquiv n x).2.1.conjugate,
        (evenOverpartitionsEquiv n x).2.2⟩ := by
  have hsub :
      (⟨halfConjugate x.1, halfConjugate_mem_evenOverpartitions x.2⟩ :
        {x // x ∈ evenOverpartitions n}) =
        (evenOverpartitionsEquiv n).symm
          ⟨(evenOverpartitionsEquiv n x).1,
            (evenOverpartitionsEquiv n x).2.1.conjugate,
            (evenOverpartitionsEquiv n x).2.2⟩ :=
    Subtype.ext (halfConjugate_eq_symm_evenOverpartitionsEquiv x)
  rw [hsub, Equiv.apply_symm_apply]

/-- Bipartition characterization of $H(n)$: an overpartition `x ∈ evenOverpartitions n` is
self-half-conjugate if and only if its nonoverlined subpartition under `evenOverpartitionsEquiv n`
is self-conjugate. -/
theorem mem_selfHalfConjugates_iff_isSelfConjugate {n : ℕ}
    (x : {x // x ∈ evenOverpartitions n}) :
    x.1 ∈ selfHalfConjugates n ↔ (evenOverpartitionsEquiv n x).2.1.IsSelfConjugate := by
  rw [mem_selfHalfConjugates]
  refine ⟨fun ⟨_, hhc⟩ ↦ ?_, fun hsc ↦ ⟨x.2, ?_⟩⟩
  · have heq :
        evenOverpartitionsEquiv n ⟨halfConjugate x.1, halfConjugate_mem_evenOverpartitions x.2⟩ =
          evenOverpartitionsEquiv n x :=
      congrArg (evenOverpartitionsEquiv n) (Subtype.ext hhc)
    rw [evenOverpartitionsEquiv_halfConjugate] at heq
    have heq2 :
        ((evenOverpartitionsEquiv n x).2.1.conjugate, (evenOverpartitionsEquiv n x).2.2) =
          ((evenOverpartitionsEquiv n x).2.1, (evenOverpartitionsEquiv n x).2.2) :=
      eq_of_heq (Sigma.ext_iff.mp heq).2
    exact Nat.Partition.isSelfConjugate_iff.mpr (Prod.mk.inj heq2).1
  · have h := halfConjugate_eq_symm_evenOverpartitionsEquiv x
    rw [Nat.Partition.isSelfConjugate_iff.mp hsc] at h
    exact h.trans (congrArg Subtype.val ((evenOverpartitionsEquiv n).symm_apply_apply x))

/-- For `x ∈ selfHalfConjugates n`, its nonoverlined subpartition under `evenOverpartitionsEquiv n`
lies in `selfConjugates`. -/
theorem evenOverpartitionsEquiv_mem_selfConjugates_of_mem_selfHalfConjugates {n : ℕ}
    {x : Nat.Partition n × Finset ℕ} (hx : x ∈ selfHalfConjugates n) :
    (evenOverpartitionsEquiv n ⟨x, (mem_selfHalfConjugates.mp hx).1⟩).2.1 ∈
      selfConjugates
        (evenOverpartitionsEquiv n ⟨x, (mem_selfHalfConjugates.mp hx).1⟩).1.1 :=
  mem_selfConjugates.mpr
    ((mem_selfHalfConjugates_iff_isSelfConjugate ⟨x, (mem_selfHalfConjugates.mp hx).1⟩).mp hx)

private theorem evenOverpartitionsEquiv_symm_sylvester_eq {n : ℕ}
    {m₁ m₂ : Fin (n + 1)} (hm : m₁ = m₂)
    (ρ₁ : {r // r ∈ Nat.Partition.oddDistincts m₁.1})
    (ρ₂ : {r // r ∈ Nat.Partition.oddDistincts m₂.1})
    (hρ : ρ₁.1.parts = ρ₂.1.parts)
    (σ₁ : {s // s ∈ evenDistincts (n - m₁.1)})
    (σ₂ : {s // s ∈ evenDistincts (n - m₂.1)})
    (hσ : σ₁.1.parts = σ₂.1.parts) :
    (evenOverpartitionsEquiv n).symm ⟨m₁, ((sylvesterEquiv m₁.1).symm ρ₁).1, σ₁⟩ =
      (evenOverpartitionsEquiv n).symm ⟨m₂, ((sylvesterEquiv m₂.1).symm ρ₂).1, σ₂⟩ := by
  subst hm
  obtain rfl : ρ₁ = ρ₂ := Subtype.ext (Nat.Partition.ext hρ)
  obtain rfl : σ₁ = σ₂ := Subtype.ext (Nat.Partition.ext hσ)
  rfl

private theorem sigma_eq_components {n : ℕ}
    {w₁ w₂ : Σ m : Fin (n + 1), Nat.Partition m.1 × {ν // ν ∈ evenDistincts (n - m.1)}}
    (h : w₁ = w₂) :
    w₁.1.1 = w₂.1.1 ∧ w₁.2.1.parts = w₂.2.1.parts ∧ w₁.2.2.1.parts = w₂.2.2.1.parts := by
  subst h
  exact ⟨rfl, rfl, rfl⟩

private theorem sylvesterEquiv_parts_congr {m₁ m₂ : ℕ} (hm : m₁ = m₂)
    {μ₁ : {p // p ∈ selfConjugates m₁}} {μ₂ : {p // p ∈ selfConjugates m₂}}
    (hp : μ₁.1.parts = μ₂.1.parts) :
    (sylvesterEquiv m₁ μ₁).1.parts = (sylvesterEquiv m₂ μ₂).1.parts := by
  subst hm
  exact congrArg (fun z ↦ (sylvesterEquiv m₁ z).1.parts) (Subtype.ext (Nat.Partition.ext hp))

private theorem sylvester_evenOverpartitionsEquiv_roundtrip {n : ℕ}
    (m : Fin (n + 1)) (ρ : {r // r ∈ Nat.Partition.oddDistincts m.1})
    (σ : {s // s ∈ evenDistincts (n - m.1)})
    (x : {x // x ∈ selfHalfConjugates n})
    (hx : x.1 = ((evenOverpartitionsEquiv n).symm ⟨m, ((sylvesterEquiv m.1).symm ρ).1, σ⟩).1) :
    (sylvesterEquiv
      (evenOverpartitionsEquiv n ⟨x.1, (mem_selfHalfConjugates.mp x.2).1⟩).1.1
      ⟨(evenOverpartitionsEquiv n ⟨x.1, (mem_selfHalfConjugates.mp x.2).1⟩).2.1,
        evenOverpartitionsEquiv_mem_selfConjugates_of_mem_selfHalfConjugates x.2⟩).1.parts +
      (evenOverpartitionsEquiv n ⟨x.1, (mem_selfHalfConjugates.mp x.2).1⟩).2.2.1.parts =
      ρ.1.parts + σ.1.parts := by
  let x' := (evenOverpartitionsEquiv n).symm ⟨m, ((sylvesterEquiv m.1).symm ρ).1, σ⟩
  have hsub : (⟨x.1, (mem_selfHalfConjugates.mp x.2).1⟩ : {x // x ∈ evenOverpartitions n}) = x' :=
    Subtype.ext hx
  have hback : evenOverpartitionsEquiv n ⟨x.1, (mem_selfHalfConjugates.mp x.2).1⟩ =
      ⟨m, ((sylvesterEquiv m.1).symm ρ).1, σ⟩ := by
    rw [hsub]
    exact (evenOverpartitionsEquiv n).apply_symm_apply _
  obtain ⟨hm, hμ_parts, hσ_parts⟩ := sigma_eq_components hback
  rw [sylvesterEquiv_parts_congr hm (μ₂ := (sylvesterEquiv m.1).symm ρ) hμ_parts, hσ_parts,
    congrArg (fun z ↦ z.1.parts) ((sylvesterEquiv m.1).apply_symm_apply ρ)]

/-- Explicit bijection between self-half-conjugate overpartitions `selfHalfConjugates n` ($H(n)$)
and distinct-part partitions `Nat.Partition.distincts n` ($Q(n)$): each overpartition `(μ, ν)` with
self-conjugate nonoverlined part `μ` and even-distinct overlined part `ν` maps to the disjoint
union of `sylvesterEquiv _ μ` (distinct odd parts) and `ν` (distinct even parts). -/
def selfHalfConjugatesEquivDistincts (n : ℕ) :
    {x // x ∈ selfHalfConjugates n} ≃ {q // q ∈ Nat.Partition.distincts n} where
  toFun x :=
    let x' : {x // x ∈ evenOverpartitions n} := ⟨x.1, (mem_selfHalfConjugates.mp x.2).1⟩
    let y := evenOverpartitionsEquiv n x'
    let μ : {p // p ∈ selfConjugates y.1.1} :=
      ⟨y.2.1, evenOverpartitionsEquiv_mem_selfConjugates_of_mem_selfHalfConjugates x.2⟩
    let ρ := sylvesterEquiv y.1.1 μ
    let σ := y.2.2
    have hm : y.1.1 ≤ n := Nat.lt_succ_iff.mp y.1.2
    have hρ_mem := Finset.mem_inter.mp ρ.2
    have hρ_odd : ∀ a ∈ ρ.1.parts, ¬ Even a := by
      simpa [Nat.Partition.odds, Nat.Partition.restricted] using hρ_mem.1
    have hρ_nodup : ρ.1.parts.Nodup := by
      simpa [Nat.Partition.distincts] using hρ_mem.2
    have hσ_mem := mem_evenDistincts.mp σ.2
    have hdisj : Disjoint ρ.1.parts σ.1.parts :=
      Multiset.disjoint_left.mpr fun {a} haρ haσ ↦ hρ_odd a haρ (hσ_mem.1 a haσ)
    ⟨⟨ρ.1.parts + σ.1.parts,
      fun ha ↦ (Multiset.mem_add.mp ha).elim ρ.1.parts_pos σ.1.parts_pos,
      by rw [Multiset.sum_add, ρ.1.parts_sum, σ.1.parts_sum, Nat.add_sub_of_le hm]⟩,
      by
        simp only [Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ, true_and]
        exact Multiset.nodup_add.mpr ⟨hρ_nodup, hσ_mem.2, hdisj⟩⟩
  invFun q :=
    let oParts := q.1.parts.filter (¬ Even ·)
    let eParts := q.1.parts.filter Even
    have hsum : oParts.sum + eParts.sum = n := by
      rw [← Multiset.sum_add, add_comm, Multiset.filter_add_not, q.1.parts_sum]
    let m : Fin (n + 1) := ⟨oParts.sum, Nat.lt_succ_of_le (by omega)⟩
    have hq_nodup : q.1.parts.Nodup := by
      simpa [Nat.Partition.distincts] using q.2
    let ρ : {ρ : Nat.Partition m.1 // ρ ∈ Nat.Partition.oddDistincts m.1} :=
      ⟨⟨oParts, fun ha ↦ q.1.parts_pos (Multiset.mem_of_mem_filter ha), rfl⟩,
        Finset.mem_inter.mpr
          ⟨by
            simp only [Nat.Partition.odds, Nat.Partition.restricted, Finset.mem_filter,
              Finset.mem_univ, true_and]
            exact fun a ha ↦ (Multiset.mem_filter.mp ha).2,
          by
            simp only [Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ, true_and]
            exact hq_nodup.filter _⟩⟩
    let μ := (sylvesterEquiv m.1).symm ρ
    let σ : {σ : Nat.Partition (n - m.1) // σ ∈ evenDistincts (n - m.1)} :=
      ⟨⟨eParts, fun ha ↦ q.1.parts_pos (Multiset.mem_of_mem_filter ha),
          by change eParts.sum = n - oParts.sum; omega⟩,
        mem_evenDistincts.mpr
          ⟨fun a ha ↦ (Multiset.mem_filter.mp ha).2, hq_nodup.filter _⟩⟩
    let x' := (evenOverpartitionsEquiv n).symm ⟨m, μ.1, σ⟩
    ⟨x'.1, (mem_selfHalfConjugates_iff_isSelfConjugate x').mpr (by
      rw [Equiv.apply_symm_apply]
      exact mem_selfConjugates.mp μ.2)⟩
  left_inv x := Subtype.ext <| by
    dsimp only
    let x' : {x // x ∈ evenOverpartitions n} := ⟨x.1, (mem_selfHalfConjugates.mp x.2).1⟩
    let y := evenOverpartitionsEquiv n x'
    let μ : {p // p ∈ selfConjugates y.1.1} :=
      ⟨y.2.1, evenOverpartitionsEquiv_mem_selfConjugates_of_mem_selfHalfConjugates x.2⟩
    let ρ := sylvesterEquiv y.1.1 μ
    let σ := y.2.2
    have hρ_odd : ∀ a ∈ ρ.1.parts, ¬ Even a := by
      simpa [Nat.Partition.odds, Nat.Partition.restricted] using (Finset.mem_inter.mp ρ.2).1
    have hσ_even : ∀ a ∈ σ.1.parts, Even a := (mem_evenDistincts.mp σ.2).1
    have hfilt_odd : (ρ.1.parts + σ.1.parts).filter (¬ Even ·) = ρ.1.parts := by
      rw [Multiset.filter_add, Multiset.filter_eq_self.mpr hρ_odd,
        Multiset.filter_eq_nil.mpr (fun a ha ↦ not_not.mpr (hσ_even a ha)), add_zero]
    have hfilt_even : (ρ.1.parts + σ.1.parts).filter Even = σ.1.parts := by
      rw [Multiset.filter_add, Multiset.filter_eq_nil.mpr hρ_odd, zero_add,
        Multiset.filter_eq_self.mpr hσ_even]
    have hm_eq : ((ρ.1.parts + σ.1.parts).filter (¬ Even ·)).sum = y.1.1 := by
      rw [hfilt_odd, ρ.1.parts_sum]
    let oParts := (ρ.1.parts + σ.1.parts).filter (¬ Even ·)
    let eParts := (ρ.1.parts + σ.1.parts).filter Even
    let m' : Fin (n + 1) := ⟨oParts.sum, Nat.lt_succ_of_le (by
      rw [show oParts.sum = y.1.1 from hm_eq]
      exact Nat.lt_succ_iff.mp y.1.2)⟩
    let ρ' : {r // r ∈ Nat.Partition.oddDistincts m'.1} :=
      ⟨⟨oParts, fun ha ↦ (Multiset.mem_add.mp (Multiset.mem_of_mem_filter ha)).elim
          ρ.1.parts_pos σ.1.parts_pos, rfl⟩,
        Finset.mem_inter.mpr
          ⟨by
            simp only [Nat.Partition.odds, Nat.Partition.restricted, Finset.mem_filter,
              Finset.mem_univ, true_and]
            exact fun a ha ↦ (Multiset.mem_filter.mp ha).2,
          by
            simp only [Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ, true_and]
            rw [show oParts = ρ.1.parts from hfilt_odd]
            simpa [Nat.Partition.distincts] using (Finset.mem_inter.mp ρ.2).2⟩⟩
    let σ' : {s // s ∈ evenDistincts (n - m'.1)} :=
      ⟨⟨eParts, fun ha ↦ (Multiset.mem_add.mp (Multiset.mem_of_mem_filter ha)).elim
          ρ.1.parts_pos σ.1.parts_pos,
          by
            change eParts.sum = n - oParts.sum
            rw [show eParts = σ.1.parts from hfilt_even, show oParts.sum = y.1.1 from hm_eq]
            exact σ.1.parts_sum⟩,
        mem_evenDistincts.mpr
          ⟨fun a ha ↦ (Multiset.mem_filter.mp ha).2, by
            change eParts.Nodup
            rw [show eParts = σ.1.parts from hfilt_even]
            exact (mem_evenDistincts.mp σ.2).2⟩⟩
    have hround := congrArg Subtype.val
      (evenOverpartitionsEquiv_symm_sylvester_eq (n := n) (Fin.ext hm_eq) ρ' ρ hfilt_odd σ' σ
        hfilt_even)
    have hμ : ((sylvesterEquiv y.1.1).symm ρ).1 = y.2.1 :=
      congrArg Subtype.val ((sylvesterEquiv y.1.1).symm_apply_apply μ)
    have hx' : ((evenOverpartitionsEquiv n).symm ⟨y.1, y.2.1, σ⟩).1 = x.1 :=
      congrArg Subtype.val ((evenOverpartitionsEquiv n).symm_apply_apply x')
    rw [hμ] at hround
    exact hround.trans hx'
  right_inv q := Subtype.ext <| Nat.Partition.ext <| by
    let oParts := q.1.parts.filter (¬ Even ·)
    let eParts := q.1.parts.filter Even
    have hsum : oParts.sum + eParts.sum = n := by
      rw [← Multiset.sum_add, add_comm, Multiset.filter_add_not, q.1.parts_sum]
    let m : Fin (n + 1) := ⟨oParts.sum, Nat.lt_succ_of_le (by omega)⟩
    have hq_nodup : q.1.parts.Nodup := by
      simpa [Nat.Partition.distincts] using q.2
    let ρ : {ρ : Nat.Partition m.1 // ρ ∈ Nat.Partition.oddDistincts m.1} :=
      ⟨⟨oParts, fun ha ↦ q.1.parts_pos (Multiset.mem_of_mem_filter ha), rfl⟩,
        Finset.mem_inter.mpr
          ⟨by
            simp only [Nat.Partition.odds, Nat.Partition.restricted, Finset.mem_filter,
              Finset.mem_univ, true_and]
            exact fun a ha ↦ (Multiset.mem_filter.mp ha).2,
          by
            simp only [Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ, true_and]
            exact hq_nodup.filter _⟩⟩
    let σ : {σ : Nat.Partition (n - m.1) // σ ∈ evenDistincts (n - m.1)} :=
      ⟨⟨eParts, fun ha ↦ q.1.parts_pos (Multiset.mem_of_mem_filter ha),
          by change eParts.sum = n - oParts.sum; omega⟩,
        mem_evenDistincts.mpr
          ⟨fun a ha ↦ (Multiset.mem_filter.mp ha).2, hq_nodup.filter _⟩⟩
    let invq : {x // x ∈ selfHalfConjugates n} :=
      ⟨((evenOverpartitionsEquiv n).symm ⟨m, ((sylvesterEquiv m.1).symm ρ).1, σ⟩).1,
        (mem_selfHalfConjugates_iff_isSelfConjugate _).mpr (by
          rw [Equiv.apply_symm_apply]
          exact mem_selfConjugates.mp ((sylvesterEquiv m.1).symm ρ).2)⟩
    have hrt := sylvester_evenOverpartitionsEquiv_roundtrip m ρ σ invq rfl
    exact hrt.trans (by rw [add_comm, Multiset.filter_add_not])

/-- The parts of `selfHalfConjugatesEquivDistincts n x` are the sum of the odd distinct parts
obtained from Sylvester's bijection on the nonoverlined subpartition and the overlined even parts
`x.1.2.val`. -/
@[simp]
theorem selfHalfConjugatesEquivDistincts_apply_parts {n : ℕ}
    (x : {x // x ∈ selfHalfConjugates n}) :
    (selfHalfConjugatesEquivDistincts n x).1.parts =
      (sylvesterEquiv
        (evenOverpartitionsEquiv n ⟨x.1, (mem_selfHalfConjugates.mp x.2).1⟩).1.1
        ⟨(evenOverpartitionsEquiv n ⟨x.1, (mem_selfHalfConjugates.mp x.2).1⟩).2.1,
          evenOverpartitionsEquiv_mem_selfConjugates_of_mem_selfHalfConjugates x.2⟩).1.parts +
        x.1.2.val := by
  change
    (sylvesterEquiv
      (evenOverpartitionsEquiv n ⟨x.1, (mem_selfHalfConjugates.mp x.2).1⟩).1.1
      ⟨(evenOverpartitionsEquiv n ⟨x.1, (mem_selfHalfConjugates.mp x.2).1⟩).2.1,
        evenOverpartitionsEquiv_mem_selfConjugates_of_mem_selfHalfConjugates x.2⟩).1.parts +
      (evenOverpartitionsEquiv n ⟨x.1, (mem_selfHalfConjugates.mp x.2).1⟩).2.2.1.parts = _
  rw [evenOverpartitionsEquiv_apply_snd_snd_parts]

/-- Under the inverse bijection `(selfHalfConjugatesEquivDistincts n).symm q`, the overlined part
sizes are precisely the even parts of `q`. -/
@[simp]
theorem selfHalfConjugatesEquivDistincts_symm_apply_snd {n : ℕ}
    (q : {q // q ∈ Nat.Partition.distincts n}) :
    ((selfHalfConjugatesEquivDistincts n).symm q).1.2 = q.1.parts.toFinset.filter Even := by
  change ((evenOverpartitionsEquiv n).symm _).1.2 = _
  rw [evenOverpartitionsEquiv_symm_apply_snd]
  exact Multiset.toFinset_filter _ _

/-- Enumeration identity $h(n) = q(n)$ for all `n : ℕ`: the number of self-half-conjugate
overpartitions in $D_2(n)$ equals the number of partitions of `n` into distinct parts. -/
theorem hCount_eq_card_distincts (n : ℕ) : hCount n = (Nat.Partition.distincts n).card := by
  rw [hCount_def, ← Fintype.card_coe, Fintype.card_congr (selfHalfConjugatesEquivDistincts n),
    Fintype.card_coe]

/-- At `n = 0`, $h(0) = 1$. -/
@[simp]
theorem hCount_zero : hCount 0 = 1 := by
  rw [hCount_eq_card_distincts]
  have heq : Nat.Partition.distincts 0 = {default} := by
    ext p
    simp [Nat.Partition.distincts, Subsingleton.elim p default]
  rw [heq, Finset.card_singleton]

/-! ### Worked Evaluation and Explicit Pairings at $n = 8$ -/

private theorem image_sort_parts_distincts_eight :
    (Nat.Partition.distincts 8).image (fun p ↦ p.parts.sort (· ≥ ·)) =
      {[8], [7, 1], [6, 2], [5, 3], [5, 2, 1], [4, 3, 1]} := by
  ext w
  simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨p, hp, rfl⟩
    have hnodup : (p.parts.sort (· ≥ ·)).Nodup := by
      rw [← Multiset.coe_nodup, Multiset.sort_eq]
      simpa [Nat.Partition.distincts] using hp
    have hge := Multiset.pairwise_sort p.parts (· ≥ ·)
    have hpw : (p.parts.sort (· ≥ ·)).Pairwise (· > ·) :=
      (hge.and hnodup).imp fun h ↦ Nat.lt_of_le_of_ne h.1 h.2.symm
    have hpos : ∀ a ∈ p.parts.sort (· ≥ ·), 0 < a := fun _ ha ↦
      p.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp ha)
    have hsum : (p.parts.sort (· ≥ ·)).sum = 8 := Nat.Partition.sum_sort_parts p
    generalize p.parts.sort (· ≥ ·) = l at hpw hpos hsum ⊢
    rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> simp_all <;> omega
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;>
      exact ⟨ofList 8 _ (by decide) rfl,
        by simp only [Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ, true_and]
           decide,
        sort_coe_of_pairwise (by decide)⟩

/-- Exact evaluation $h(8) = 6$. -/
theorem hCount_eight : hCount 8 = 6 := by
  rw [hCount_eq_card_distincts,
    ← Finset.card_image_of_injective _ (Nat.Partition.sort_parts_injective (n := 8)),
    image_sort_parts_distincts_eight]
  decide

private theorem isSelfConjugate_of_parts_eq {m₁ m₂ : ℕ} (hm : m₁ = m₂)
    {μ₁ : Nat.Partition m₁} {μ₂ : Nat.Partition m₂}
    (hp : μ₁.parts = μ₂.parts) (hμ₂ : μ₂.IsSelfConjugate) :
    μ₁.IsSelfConjugate := by
  subst hm
  obtain rfl : μ₁ = μ₂ := Nat.Partition.ext hp
  exact hμ₂

private theorem sylvesterEquiv_parts_of_durfee_two {m : ℕ}
    (p : {p // p ∈ selfConjugates m}) {l : List ℕ} (hl : p.1.parts.sort (· ≥ ·) = l)
    (h1 : 1 < l.getD 1 0) (h2 : l.getD 2 0 ≤ 2)
    (hne : 2 * l.getD 0 0 - 1 ≠ 2 * (l.getD 1 0 - 1) - 1) :
    (sylvesterEquiv m p).1.parts = {2 * l.getD 0 0 - 1, 2 * (l.getD 1 0 - 1) - 1} := by
  let μ := YoungDiagram.ofPartition p.1
  have hμ : μ.IsSelfConjugate :=
    Nat.Partition.isSelfConjugate_iff_ofPartition.mp (mem_selfConjugates.mp p.2)
  have hrow0 : μ.rowLen 0 = l.getD 0 0 := by simp [μ, YoungDiagram.rowLen_ofPartition, hl]
  have hrow1 : μ.rowLen 1 = l.getD 1 0 := by simp [μ, YoungDiagram.rowLen_ofPartition, hl]
  have hrow2 : μ.rowLen 2 = l.getD 2 0 := by simp [μ, YoungDiagram.rowLen_ofPartition, hl]
  have hd_ge : 2 ≤ μ.durfee := by
    have hlt : 1 < μ.durfee :=
      YoungDiagram.lt_durfee_iff.mpr (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega))
    omega
  have hd_le : μ.durfee ≤ 2 := by
    by_contra! hgt
    have hmem : (2, 2) ∈ μ := YoungDiagram.lt_durfee_iff.mp hgt
    rw [YoungDiagram.mem_iff_lt_rowLen] at hmem
    omega
  have hd : μ.durfee = 2 := le_antisymm hd_le hd_ge
  have hh0 : μ.hookLength (0, 0) = 2 * l.getD 0 0 - 1 := by
    have := hμ.mainDiagHook_add_two_mul_add_one (i := 0) (by omega)
    rw [YoungDiagram.mainDiagHook_apply] at this
    omega
  have hh1 : μ.hookLength (1, 1) = 2 * (l.getD 1 0 - 1) - 1 := by
    have := hμ.mainDiagHook_add_two_mul_add_one (i := 1) (by omega)
    rw [YoungDiagram.mainDiagHook_apply] at this
    omega
  have hhooks : μ.mainDiagHooks = {2 * l.getD 0 0 - 1, 2 * (l.getD 1 0 - 1) - 1} := by
    rw [YoungDiagram.mainDiagHooks_def, hd]
    change (({0, 1} : Finset ℕ).image μ.mainDiagHook) =
      {2 * l.getD 0 0 - 1, 2 * (l.getD 1 0 - 1) - 1}
    simp [hh0, hh1]
  rw [sylvesterEquiv_apply_parts]
  change μ.mainDiagHooks.val = {2 * l.getD 0 0 - 1, 2 * (l.getD 1 0 - 1) - 1}
  rw [hhooks, Finset.insert_val, Multiset.ndinsert_of_notMem (by simpa using hne),
    Multiset.insert_eq_cons]
  rfl

private theorem mem_selfHalfConjugates_durfee_two {n m : ℕ}
    {lp lμ : Multiset ℕ} {S : Finset ℕ} {ls : List ℕ}
    (hp_sum : lp.sum = n) (hp_ne : ∀ a ∈ lp, a ≠ 0)
    (hS_sub : S ⊆ lp.toFinset) (hS_even : ∀ a ∈ S, Even a)
    (hμ_sum : lμ.sum = m) (hμ_ne : ∀ a ∈ lμ, a ≠ 0)
    (hμ_sub : lμ = lp - S.val)
    (hμ_sort : lμ.sort (· ≥ ·) = ls)
    (hlen : ls.length ≤ 4) (hmax : ∀ a ∈ ls, a ≤ 4)
    (hcheck : ∀ i ∈ Finset.range 4, ∀ j ∈ Finset.range 4,
      (i < ls.getD j 0 ↔ j < ls.getD i 0)) :
    (Nat.Partition.ofSums n lp hp_sum, S) ∈ selfHalfConjugates n := by
  let p := Nat.Partition.ofSums n lp hp_sum
  have hp_parts : p.parts = lp := parts_ofSums_eq hp_sum hp_ne
  have hx_ev : (p, S) ∈ evenOverpartitions n := by
    rw [mem_evenOverpartitions, isEvenOverpartition_iff, hp_parts]
    exact ⟨hS_sub, hS_even⟩
  let x' : {x // x ∈ evenOverpartitions n} := ⟨(p, S), hx_ev⟩
  let μ := Nat.Partition.ofSums m lμ hμ_sum
  have hμ_parts : μ.parts = lμ := parts_ofSums_eq hμ_sum hμ_ne
  have hμ_sc : μ.IsSelfConjugate :=
    isSelfConjugate_of_sort (N := 4) (hμ_parts ▸ hμ_sort) hlen hmax hcheck
  have hfst_parts : (evenOverpartitionsEquiv n x').2.1.parts = μ.parts := by
    rw [evenOverpartitionsEquiv_apply_snd_fst_parts, hμ_parts, hp_parts, hμ_sub]
  have hm_eq : (evenOverpartitionsEquiv n x').1.1 = m := by
    rw [← (evenOverpartitionsEquiv n x').2.1.parts_sum, hfst_parts, μ.parts_sum]
  exact (mem_selfHalfConjugates_iff_isSelfConjugate x').mpr
    (isSelfConjugate_of_parts_eq hm_eq hfst_parts hμ_sc)

private theorem eval_selfHalfConjugatesEquivDistincts_durfee_two {n m : ℕ}
    {lp lμ lq : Multiset ℕ} {S : Finset ℕ} {ls : List ℕ}
    (x : {x // x ∈ selfHalfConjugates n})
    (hx1 : x.1.1.parts = lp) (hx2 : x.1.2 = S)
    (hq_sum : lq.sum = n) (hq_ne : ∀ a ∈ lq, a ≠ 0)
    (hμ_sum : lμ.sum = m) (hμ_ne : ∀ a ∈ lμ, a ≠ 0)
    (hμ_sub : lμ = lp - S.val)
    (hμ_sort : lμ.sort (· ≥ ·) = ls)
    (hlen : ls.length ≤ 4) (hmax : ∀ a ∈ ls, a ≤ 4)
    (hcheck : ∀ i ∈ Finset.range 4, ∀ j ∈ Finset.range 4,
      (i < ls.getD j 0 ↔ j < ls.getD i 0))
    (h1 : 1 < ls.getD 1 0) (h2 : ls.getD 2 0 ≤ 2)
    (hne : 2 * ls.getD 0 0 - 1 ≠ 2 * (ls.getD 1 0 - 1) - 1)
    (hsum_eq : ({2 * ls.getD 0 0 - 1, 2 * (ls.getD 1 0 - 1) - 1} : Multiset ℕ) + S.val = lq) :
    (selfHalfConjugatesEquivDistincts n x).1 = Nat.Partition.ofSums n lq hq_sum := by
  let q := Nat.Partition.ofSums n lq hq_sum
  have hq_parts : q.parts = lq := parts_ofSums_eq hq_sum hq_ne
  let μ := Nat.Partition.ofSums m lμ hμ_sum
  have hμ_parts : μ.parts = lμ := parts_ofSums_eq hμ_sum hμ_ne
  have hμ_sc : μ.IsSelfConjugate :=
    isSelfConjugate_of_sort (N := 4) (hμ_parts ▸ hμ_sort) hlen hmax hcheck
  have hfst_parts :
      (evenOverpartitionsEquiv n ⟨x.1, (mem_selfHalfConjugates.mp x.2).1⟩).2.1.parts = μ.parts := by
    rw [evenOverpartitionsEquiv_apply_snd_fst_parts, hμ_parts, hx1, hx2, hμ_sub]
  have hm_eq :
      (evenOverpartitionsEquiv n ⟨x.1, (mem_selfHalfConjugates.mp x.2).1⟩).1.1 = m := by
    rw [← (evenOverpartitionsEquiv n ⟨x.1, (mem_selfHalfConjugates.mp x.2).1⟩).2.1.parts_sum,
      hfst_parts, μ.parts_sum]
  apply Nat.Partition.ext
  rw [selfHalfConjugatesEquivDistincts_apply_parts,
    sylvesterEquiv_parts_congr hm_eq (μ₂ := ⟨μ, mem_selfConjugates.mpr hμ_sc⟩) hfst_parts,
    sylvesterEquiv_parts_of_durfee_two _ (hμ_parts ▸ hμ_sort) h1 h2 hne, hx2, hq_parts]
  exact hsum_eq

private theorem symm_selfHalfConjugatesEquivDistincts_durfee_two {n m : ℕ}
    {lp lμ lq : Multiset ℕ} {S : Finset ℕ} {ls : List ℕ}
    (hp_sum : lp.sum = n) (hp_ne : ∀ a ∈ lp, a ≠ 0)
    (hS_sub : S ⊆ lp.toFinset) (hS_even : ∀ a ∈ S, Even a)
    (hq_sum : lq.sum = n) (hq_ne : ∀ a ∈ lq, a ≠ 0)
    (hq_mem : Nat.Partition.ofSums n lq hq_sum ∈ Nat.Partition.distincts n)
    (hμ_sum : lμ.sum = m) (hμ_ne : ∀ a ∈ lμ, a ≠ 0)
    (hμ_sub : lμ = lp - S.val)
    (hμ_sort : lμ.sort (· ≥ ·) = ls)
    (hlen : ls.length ≤ 4) (hmax : ∀ a ∈ ls, a ≤ 4)
    (hcheck : ∀ i ∈ Finset.range 4, ∀ j ∈ Finset.range 4,
      (i < ls.getD j 0 ↔ j < ls.getD i 0))
    (h1 : 1 < ls.getD 1 0) (h2 : ls.getD 2 0 ≤ 2)
    (hne : 2 * ls.getD 0 0 - 1 ≠ 2 * (ls.getD 1 0 - 1) - 1)
    (hsum_eq : ({2 * ls.getD 0 0 - 1, 2 * (ls.getD 1 0 - 1) - 1} : Multiset ℕ) + S.val = lq) :
    ((selfHalfConjugatesEquivDistincts n).symm ⟨Nat.Partition.ofSums n lq hq_sum, hq_mem⟩).1 =
      (Nat.Partition.ofSums n lp hp_sum, S) := by
  let x : {x // x ∈ selfHalfConjugates n} :=
    ⟨(Nat.Partition.ofSums n lp hp_sum, S),
      mem_selfHalfConjugates_durfee_two hp_sum hp_ne hS_sub hS_even hμ_sum hμ_ne hμ_sub hμ_sort
        hlen hmax hcheck⟩
  have hfwd : selfHalfConjugatesEquivDistincts n x =
      ⟨Nat.Partition.ofSums n lq hq_sum, hq_mem⟩ :=
    Subtype.ext (eval_selfHalfConjugatesEquivDistincts_durfee_two x
      (parts_ofSums_eq hp_sum hp_ne) rfl hq_sum hq_ne hμ_sum hμ_ne hμ_sub hμ_sort
      hlen hmax hcheck h1 h2 hne hsum_eq)
  exact congrArg Subtype.val (((selfHalfConjugatesEquivDistincts n).symm_apply_eq).mpr hfwd.symm)

/-- Explicit bijection pairing at $n = 8$: `(\overline{4}, 2, 2) \leftrightarrow (4, 3, 1)`. -/
theorem selfHalfConjugatesEquivDistincts_eight_four_two_two :
    ((selfHalfConjugatesEquivDistincts 8).symm
      ⟨Nat.Partition.ofSums 8 {4, 3, 1} rfl, by
        simp only [Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ, true_and]
        decide⟩).1 =
      (Nat.Partition.ofSums 8 {4, 2, 2} rfl, ({4} : Finset ℕ)) := by
  apply symm_selfHalfConjugatesEquivDistincts_durfee_two (n := 8) (m := 4)
    (lp := {4, 2, 2}) (lμ := {2, 2}) (lq := {4, 3, 1}) (S := {4}) (ls := [2, 2])
  all_goals first | rfl | exact sort_coe_of_pairwise (l := [2, 2]) (by decide) | decide

/-- Explicit bijection pairing at $n = 8$: `(3, \overline{2}, 2, 1) \leftrightarrow (5, 2, 1)`. -/
theorem selfHalfConjugatesEquivDistincts_eight_three_two_two_one :
    ((selfHalfConjugatesEquivDistincts 8).symm
      ⟨Nat.Partition.ofSums 8 {5, 2, 1} rfl, by
        simp only [Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ, true_and]
        decide⟩).1 =
      (Nat.Partition.ofSums 8 {3, 2, 2, 1} rfl, ({2} : Finset ℕ)) := by
  apply symm_selfHalfConjugatesEquivDistincts_durfee_two (n := 8) (m := 6)
    (lp := {3, 2, 2, 1}) (lμ := {3, 2, 1}) (lq := {5, 2, 1}) (S := {2}) (ls := [3, 2, 1])
  all_goals first | rfl | exact sort_coe_of_pairwise (l := [3, 2, 1]) (by decide) | decide

/-- Explicit bijection pairing at $n = 8$: `(4, 2, 1, 1) \leftrightarrow (7, 1)`. -/
theorem selfHalfConjugatesEquivDistincts_eight_four_two_one_one :
    ((selfHalfConjugatesEquivDistincts 8).symm
      ⟨Nat.Partition.ofSums 8 {7, 1} rfl, by
        simp only [Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ, true_and]
        decide⟩).1 =
      (Nat.Partition.ofSums 8 {4, 2, 1, 1} rfl, (∅ : Finset ℕ)) := by
  apply symm_selfHalfConjugatesEquivDistincts_durfee_two (n := 8) (m := 8)
    (lp := {4, 2, 1, 1}) (lμ := {4, 2, 1, 1}) (lq := {7, 1}) (S := ∅) (ls := [4, 2, 1, 1])
  all_goals first | rfl | exact sort_coe_of_pairwise (l := [4, 2, 1, 1]) (by decide) | decide

/-- Explicit bijection pairing at $n = 8$: `(3, 3, 2) \leftrightarrow (5, 3)`. -/
theorem selfHalfConjugatesEquivDistincts_eight_three_three_two :
    ((selfHalfConjugatesEquivDistincts 8).symm
      ⟨Nat.Partition.ofSums 8 {5, 3} rfl, by
        simp only [Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ, true_and]
        decide⟩).1 =
      (Nat.Partition.ofSums 8 {3, 3, 2} rfl, (∅ : Finset ℕ)) := by
  apply symm_selfHalfConjugatesEquivDistincts_durfee_two (n := 8) (m := 8)
    (lp := {3, 3, 2}) (lμ := {3, 3, 2}) (lq := {5, 3}) (S := ∅) (ls := [3, 3, 2])
  all_goals first | rfl | exact sort_coe_of_pairwise (l := [3, 3, 2]) (by decide) | decide

/-! ### Combinatorial Parity Characterization of $d_2(n)$ Modulo $2$ -/

/-- Removing the half-conjugate pairs from $D_2(n)$ leaves an even-cardinality set, so
$d_2(n) \equiv h(n) \pmod{2}$. -/
theorem evenOverpartitionCount_mod_two_eq_hCount_mod_two (n : ℕ) :
    evenOverpartitionCount n % 2 = hCount n % 2 := by
  let nonFixed := (evenOverpartitions n).filter fun x ↦ halfConjugate x ≠ x
  have hdisj : Disjoint (selfHalfConjugates n) nonFixed := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_filter.mp hx2).2 (mem_selfHalfConjugates.mp hx1).2
  have hunion : selfHalfConjugates n ∪ nonFixed = evenOverpartitions n := by
    ext x
    simp only [Finset.mem_union, mem_selfHalfConjugates, nonFixed, Finset.mem_filter]
    tauto
  have hcard : evenOverpartitionCount n = hCount n + nonFixed.card := by
    rw [evenOverpartitionCount_def, hCount_def, ← hunion,
      Finset.card_union_of_disjoint hdisj]
  have heven : Even nonFixed.card := by
    refine even_card_of_involutive_ne (f := halfConjugate) (fun x hx ↦ ?_) (fun x _ ↦ ?_)
      (fun x hx ↦ ?_)
    · rw [Finset.mem_filter] at hx ⊢
      refine ⟨halfConjugate_mem_evenOverpartitions hx.1, fun heq ↦ hx.2 ?_⟩
      simpa using congrArg halfConjugate heq
    · exact halfConjugate_halfConjugate x
    · exact (Finset.mem_filter.mp hx).2
  obtain ⟨k, hk⟩ := heven
  omega

/-- Combining the half-conjugation parity reduction with the bijection $H(n) \simeq Q(n)$ yields
$d_2(n) \equiv q(n) \pmod{2}$ for all `n : ℕ`. -/
theorem evenOverpartitionCount_mod_two_eq_card_distincts_mod_two (n : ℕ) :
    evenOverpartitionCount n % 2 = (Nat.Partition.distincts n).card % 2 := by
  rw [evenOverpartitionCount_mod_two_eq_hCount_mod_two, hCount_eq_card_distincts]

/-- Parity of the distinct-part partition count $q(n)$ via Legendre's identity:
$q(n) \equiv 1 \pmod{2}$ if `n = omega m` for some integer `m`, and $0$ otherwise. -/
theorem card_distincts_mod_two (n : ℕ) :
    (Nat.Partition.distincts n).card % 2 = if ∃ m : ℤ, n = omega m then 1 else 0 := by
  have hadd : ((Nat.Partition.distincts n).card : ℤ) = (qeCount n : ℤ) + (qoCount n : ℤ) := by
    exact_mod_cast (qeCount_add_qoCount n).symm
  split_ifs with h
  · obtain ⟨m, rfl⟩ := h
    have hsub := qeCount_sub_qoCount_omega m
    rcases Int.even_or_odd m with hm | hm
    · rw [Int.negOnePow_even m hm, Units.val_one] at hsub
      omega
    · rw [Int.negOnePow_odd m hm, Units.val_neg, Units.val_one] at hsub
      omega
  · have hsub := qeCount_sub_qoCount_of_not_omega h
    omega

/-- At every generalized pentagonal number `omega m`, $d_2(\omega_m) \equiv 1 \pmod{2}$. -/
theorem evenOverpartitionCount_omega_mod_two (m : ℤ) :
    evenOverpartitionCount (omega m) % 2 = 1 := by
  rw [evenOverpartitionCount_mod_two_eq_card_distincts_mod_two, card_distincts_mod_two,
    ite_eq_left_iff]
  intro hnot
  exact absurd ⟨m, rfl⟩ hnot

/-- Away from generalized pentagonal numbers, $d_2(n) \equiv 0 \pmod{2}$. -/
theorem evenOverpartitionCount_mod_two_of_not_omega {n : ℕ} (hn : ¬ ∃ m : ℤ, n = omega m) :
    evenOverpartitionCount n % 2 = 0 := by
  rw [evenOverpartitionCount_mod_two_eq_card_distincts_mod_two, card_distincts_mod_two,
    ite_eq_right_iff]
  intro hex
  exact absurd hex hn

/-- Combinatorial parity characterization of $d_2(n)$: for all `n : ℕ`,
`evenOverpartitionCount n % 2 = 1` if `n = omega m` for some integer `m`, and `0` otherwise. -/
theorem evenOverpartitionCount_mod_two (n : ℕ) :
    evenOverpartitionCount n % 2 =
      if ∃ m : ℤ, n = omega m then 1 else 0 := by
  rw [evenOverpartitionCount_mod_two_eq_card_distincts_mod_two, card_distincts_mod_two]

end Papers.arxiv_2411_03077
