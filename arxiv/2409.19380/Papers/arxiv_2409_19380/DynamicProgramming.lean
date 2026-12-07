module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Bernal, Jim Lawrence, Gunay Dogan,
   Charles Hagwood, "On Computing Elastic Shape Distances between Curves in d-dimensional
   Space", arXiv:2409.19380, https://arxiv.org/abs/2409.19380, DOI:
   https://doi.org/10.6028/NIST.TN.2164. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_19380.GridChains

/-!
# Trailing-Neighborhood Dynamic Programming and Diffeomorphism Backtracking

Trailing `ω × ω` square neighborhood dynamic programming (`Procedure DP`), optimal pointer
backtracking (`Procedure opt-diffeom`), `ω`-admissible optimality on `Γ(R)`, and exact diagonal
self-alignment under standard Lean axioms.

## Main declarations

* `topOmega`, `card_topOmega_le`, `precedingFirstCoords`, `precedingSecondCoords`,
  `trailingNeighborhood`, `trailingNeighborhood_nonempty`, `card_trailingNeighborhood_le`,
  `sum_card_trailingNeighborhood_le`, `IsOmegaAdmissibleChain`
* `dpCost`, `dpCost_origin`, `dpCost_eq_min'`, `dpCost_nonneg`, `dpParent`,
  `dpParent_mem_trailingNeighborhood`, `dpCost_eq_dpParent`
* `dpBacktrackChain`, `isOmegaAdmissibleChain_dpBacktrackChain`,
  `adjPathEnergy_dpBacktrackChain_eq_dpCost`, `adjPathEnergy_dpBacktrackChain_le`,
  `adjPathEnergy_dpBacktrackChain_le_of_max_le`
* `optDiffeom`, `optDiffeom_eq_eval_dpBacktrackChain`, `optDiffeom_zero`, `optDiffeom_last`,
  `optDiffeom_strictMono`, `optDiffeom_mem_Icc`, `dpCost_diag_self_eq_zero`,
  `adjPathEnergy_dpBacktrackChain_diag_self`, `optDiffeom_diag_self`,
  `dpCost_diag_self_eq_zero_of_subgrid`, `dpBacktrackChain_diag_of_subgrid`

## Source correspondence

* `paperesdistd.tex` (arXiv:2409.19380v1):
  - Section 2, lines 339–388: trailing `ω × ω` square neighborhood `N(i, j)` with corner fallback,
    `O(ω^2 |R|)` transition work bound, and `Procedure DP`.
  - Section 2, lines 390–413: pointer backtracking and barycentric nodal interpolation in
    `Procedure opt-diffeom`.

## Formalization Notes

None.
-/

public section

open Set

namespace Papers.arxiv_2409_19380

/-! ### 1. Trailing Square Neighborhood, Procedure `DP`, and Procedure `opt-diffeom` -/

/-- Subset of `S` consisting of its `ω` largest elements (those exceeded by `< ω` elements). -/
@[expose] def topOmega {α : Type*} [LinearOrder α] (S : Finset α) (ω : ℕ) : Finset α :=
  S.filter fun x ↦ (S.filter (x < ·)).card < ω

/-- Definitional unfolding of `topOmega`. -/
theorem topOmega_def {α : Type*} [LinearOrder α] (S : Finset α) (ω : ℕ) :
    topOmega S ω = S.filter fun x ↦ (S.filter (x < ·)).card < ω := rfl

/-- Membership characterization for `topOmega`. -/
@[simp, grind =]
theorem mem_topOmega {α : Type*} [LinearOrder α] (S : Finset α) (ω : ℕ) (x : α) :
    x ∈ topOmega S ω ↔ x ∈ S ∧ (S.filter (x < ·)).card < ω :=
  Finset.mem_filter

/-- Cardinality bound `(topOmega S ω).card ≤ ω`. -/
theorem card_topOmega_le {α : Type*} [LinearOrder α] (S : Finset α) (ω : ℕ) :
    (topOmega S ω).card ≤ ω := by
  have hmaps : ∀ x ∈ topOmega S ω, (S.filter (x < ·)).card ∈ Finset.range ω :=
    fun _ hx ↦ Finset.mem_range.mpr ((mem_topOmega S ω _).mp hx).2
  have hinj : Set.InjOn (fun x ↦ (S.filter (x < ·)).card) (topOmega S ω : Set α) := by
    intro x hx y hy hxy
    have hxS : x ∈ S := ((mem_topOmega S ω _).mp hx).1
    have hyS : y ∈ S := ((mem_topOmega S ω _).mp hy).1
    rcases lt_trichotomy x y with hlt | rfl | hgt
    · exfalso
      have hssub : S.filter (y < ·) ⊂ S.filter (x < ·) := by
        rw [Finset.ssubset_iff_of_subset (fun z hz ↦ Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp hz).1, hlt.trans (Finset.mem_filter.mp hz).2⟩)]
        exact ⟨y, Finset.mem_filter.mpr ⟨hyS, hlt⟩, by simp⟩
      exact (Finset.card_lt_card hssub).ne hxy.symm
    · rfl
    · exfalso
      have hssub : S.filter (x < ·) ⊂ S.filter (y < ·) := by
        rw [Finset.ssubset_iff_of_subset (fun z hz ↦ Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp hz).1, hgt.trans (Finset.mem_filter.mp hz).2⟩)]
        exact ⟨x, Finset.mem_filter.mpr ⟨hxS, hgt⟩, by simp⟩
      exact (Finset.card_lt_card hssub).ne hxy
  simpa using Finset.card_le_card_of_injOn _ hmaps hinj

/-- When `S.card ≤ ω`, `topOmega S ω` retains all of `S`. -/
theorem topOmega_eq_self_of_card_le {α : Type*} [LinearOrder α] {S : Finset α} {ω : ℕ}
    (h : S.card ≤ ω) : topOmega S ω = S := by
  ext x
  simp only [mem_topOmega, and_iff_left_iff_imp]
  intro hx
  have hsub : S.filter (x < ·) ⊆ S.erase x := fun y hy ↦
    Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hy).2.ne', (Finset.mem_filter.mp hy).1⟩
  exact ((Finset.card_le_card hsub).trans_lt (Finset.card_erase_lt_of_mem hx)).trans_le h

/-- For `1 ≤ ω`, the maximum element of any nonempty `S` belongs to `topOmega S ω`. -/
theorem max'_mem_topOmega {α : Type*} [LinearOrder α] {S : Finset α} (hS : S.Nonempty)
    {ω : ℕ} (hω : 1 ≤ ω) : S.max' hS ∈ topOmega S ω := by
  rw [mem_topOmega]
  refine ⟨Finset.max'_mem S hS, ?_⟩
  have hemp : S.filter (S.max' hS < ·) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    exact fun y hy ↦ not_lt.mpr (Finset.le_max' S y hy)
  rw [hemp, Finset.card_empty]
  omega

/-- First coordinates `< i` occurring among vertices of `R`. -/
@[expose] def precedingFirstCoords {N M : ℕ} (R : Finset (Fin N × Fin M)) (i : Fin N) :
    Finset (Fin N) :=
  Finset.univ.filter fun k ↦ k < i ∧ ∃ l : Fin M, (k, l) ∈ R

/-- Definitional unfolding of `precedingFirstCoords`. -/
theorem precedingFirstCoords_def {N M : ℕ} (R : Finset (Fin N × Fin M)) (i : Fin N) :
    precedingFirstCoords R i = Finset.univ.filter fun k ↦ k < i ∧ ∃ l : Fin M, (k, l) ∈ R := rfl

/-- Second coordinates `< j` occurring among vertices of `R`. -/
@[expose] def precedingSecondCoords {N M : ℕ} (R : Finset (Fin N × Fin M)) (j : Fin M) :
    Finset (Fin M) :=
  Finset.univ.filter fun l ↦ l < j ∧ ∃ k : Fin N, (k, l) ∈ R

/-- Definitional unfolding of `precedingSecondCoords`. -/
theorem precedingSecondCoords_def {N M : ℕ} (R : Finset (Fin N × Fin M)) (j : Fin M) :
    precedingSecondCoords R j = Finset.univ.filter fun l ↦ l < j ∧ ∃ k : Fin N, (k, l) ∈ R := rfl

/-- Trailing `ω × ω` square neighborhood `N(i, j)` of `p = (i, j)` in `R`, with corner fallback
`{(0, 0)}` whenever the `ω × ω` intersection is empty and `(0, 0) ∈ R` with `0 < p.1, 0 < p.2`. -/
@[expose] def trailingNeighborhood {N M : ℕ} (hN : 2 ≤ N) (hM : 2 ≤ M)
    (R : Finset (Fin N × Fin M)) (ω : ℕ) (p : Fin N × Fin M) : Finset (Fin N × Fin M) :=
  let W := R.filter fun q ↦
    q.1 ∈ topOmega (precedingFirstCoords R p.1) ω ∧
      q.2 ∈ topOmega (precedingSecondCoords R p.2) ω
  if W.Nonempty then W
  else if gridOrigin hN hM ∈ R ∧ 0 < p.1.1 ∧ 0 < p.2.1 then {gridOrigin hN hM}
  else ∅

/-- Definitional unfolding of `trailingNeighborhood`. -/
theorem trailingNeighborhood_def {N M : ℕ} (hN : 2 ≤ N) (hM : 2 ≤ M)
    (R : Finset (Fin N × Fin M)) (ω : ℕ) (p : Fin N × Fin M) :
    trailingNeighborhood hN hM R ω p =
      let W := R.filter fun q ↦
        q.1 ∈ topOmega (precedingFirstCoords R p.1) ω ∧
          q.2 ∈ topOmega (precedingSecondCoords R p.2) ω
      if W.Nonempty then W
      else if gridOrigin hN hM ∈ R ∧ 0 < p.1.1 ∧ 0 < p.2.1 then {gridOrigin hN hM}
      else ∅ := rfl

/-- Every candidate `q ∈ trailingNeighborhood hN hM R ω p` belongs to `R` and strictly precedes
`p` in both grid coordinates. -/
theorem mem_trailingNeighborhood {N M : ℕ} {hN : 2 ≤ N} {hM : 2 ≤ M}
    {R : Finset (Fin N × Fin M)} {ω : ℕ} {p q : Fin N × Fin M}
    (hq : q ∈ trailingNeighborhood hN hM R ω p) :
    q ∈ R ∧ q.1 < p.1 ∧ q.2 < p.2 := by
  rw [trailingNeighborhood_def] at hq
  dsimp only at hq
  split_ifs at hq with hW hfb
  · rcases Finset.mem_filter.mp hq with ⟨hqR, hq1, hq2⟩
    have h1 := (Finset.mem_filter.mp ((mem_topOmega _ _ _).mp hq1).1).2.1
    have h2 := (Finset.mem_filter.mp ((mem_topOmega _ _ _).mp hq2).1).2.1
    exact ⟨hqR, h1, h2⟩
  · rw [Finset.mem_singleton] at hq
    subst hq
    exact ⟨hfb.1, Fin.lt_def.mpr hfb.2.1, Fin.lt_def.mpr hfb.2.2⟩
  · exact absurd hq (Finset.notMem_empty q)

/-- At `gridOrigin`, `trailingNeighborhood` is empty. -/
@[simp, grind =]
theorem trailingNeighborhood_origin {N M : ℕ} (hN : 2 ≤ N) (hM : 2 ≤ M)
    (R : Finset (Fin N × Fin M)) (ω : ℕ) :
    trailingNeighborhood hN hM R ω (gridOrigin hN hM) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro q hq
  exact Nat.not_lt_zero q.1.1 (mem_trailingNeighborhood hq).2.1

/-- Nonemptiness of `trailingNeighborhood` whenever `gridOrigin ∈ R` and `0 < p.1, 0 < p.2`. -/
theorem trailingNeighborhood_nonempty_of_pos {N M : ℕ} {hN : 2 ≤ N} {hM : 2 ≤ M}
    {R : Finset (Fin N × Fin M)} {ω : ℕ} {p : Fin N × Fin M}
    (horig : gridOrigin hN hM ∈ R) (hp1 : 0 < p.1.1) (hp2 : 0 < p.2.1) :
    (trailingNeighborhood hN hM R ω p).Nonempty := by
  rw [trailingNeighborhood_def]
  dsimp only
  split_ifs with hW hfb
  · exact hW
  · exact Finset.singleton_nonempty _
  · exact absurd ⟨horig, hp1, hp2⟩ hfb

/-- For any valid grid set `R` and `p ∈ R` with `p ≠ gridOrigin`, `trailingNeighborhood` is
nonempty. -/
theorem trailingNeighborhood_nonempty {N M : ℕ} {hN : 2 ≤ N} {hM : 2 ≤ M}
    {R : Finset (Fin N × Fin M)} (hR : IsValidGridSet hN hM R) (ω : ℕ)
    {p : Fin N × Fin M} (hp : p ∈ R) (hne : p ≠ gridOrigin hN hM) :
    (trailingNeighborhood hN hM R ω p).Nonempty := by
  rcases hR.pos_of_ne_origin hp hne with ⟨hp1, hp2⟩
  exact trailingNeighborhood_nonempty_of_pos hR.1 hp1 hp2

/-- Cardinality bound `(trailingNeighborhood hN hM R ω p).card ≤ ω ^ 2` for `1 ≤ ω`. -/
theorem card_trailingNeighborhood_le {N M : ℕ} (hN : 2 ≤ N) (hM : 2 ≤ M)
    (R : Finset (Fin N × Fin M)) {ω : ℕ} (hω : 1 ≤ ω) (p : Fin N × Fin M) :
    (trailingNeighborhood hN hM R ω p).card ≤ ω ^ 2 := by
  rw [trailingNeighborhood_def]
  dsimp only
  split_ifs
  · have hsub : (R.filter fun q ↦
        q.1 ∈ topOmega (precedingFirstCoords R p.1) ω ∧
          q.2 ∈ topOmega (precedingSecondCoords R p.2) ω) ⊆
        topOmega (precedingFirstCoords R p.1) ω ×ˢ topOmega (precedingSecondCoords R p.2) ω :=
      fun q hq ↦ Finset.mem_product.mpr (Finset.mem_filter.mp hq).2
    calc _ ≤ (topOmega (precedingFirstCoords R p.1) ω ×ˢ
          topOmega (precedingSecondCoords R p.2) ω).card := Finset.card_le_card hsub
      _ = (topOmega (precedingFirstCoords R p.1) ω).card *
          (topOmega (precedingSecondCoords R p.2) ω).card := Finset.card_product _ _
      _ ≤ ω * ω := Nat.mul_le_mul (card_topOmega_le _ ω) (card_topOmega_le _ ω)
      _ = ω ^ 2 := (sq ω).symm
  · rw [Finset.card_singleton]; nlinarith
  · simp

/-- Total transition work bound `O(ω^2 |R|)` for Procedure `DP` across all `p ∈ R \ {(0, 0)}`. -/
theorem sum_card_trailingNeighborhood_le {N M : ℕ} (hN : 2 ≤ N) (hM : 2 ≤ M)
    (R : Finset (Fin N × Fin M)) {ω : ℕ} (hω : 1 ≤ ω) :
    ∑ p ∈ R.erase (gridOrigin hN hM), (trailingNeighborhood hN hM R ω p).card ≤ ω ^ 2 * R.card := by
  calc ∑ p ∈ R.erase (gridOrigin hN hM), (trailingNeighborhood hN hM R ω p).card
      ≤ ∑ _ ∈ R.erase (gridOrigin hN hM), ω ^ 2 :=
        Finset.sum_le_sum fun p _ ↦ card_trailingNeighborhood_le hN hM R hω p
    _ = (R.erase (gridOrigin hN hM)).card * ω ^ 2 := by simp
    _ ≤ R.card * ω ^ 2 := Nat.mul_le_mul_right _ (Finset.card_erase_le)
    _ = ω ^ 2 * R.card := Nat.mul_comm _ _

/-- Full-DP specialization: when `max N M ≤ ω`, `trailingNeighborhood` equals the set of all
strictly preceding vertices `{q ∈ R | q.1 < p.1 ∧ q.2 < p.2}`. -/
theorem trailingNeighborhood_eq_filter_of_max_le {N M : ℕ} (hN : 2 ≤ N) (hM : 2 ≤ M)
    (R : Finset (Fin N × Fin M)) {ω : ℕ} (hω : max N M ≤ ω) (p : Fin N × Fin M) :
    trailingNeighborhood hN hM R ω p = R.filter fun q ↦ q.1 < p.1 ∧ q.2 < p.2 := by
  have h1 : topOmega (precedingFirstCoords R p.1) ω = precedingFirstCoords R p.1 :=
    topOmega_eq_self_of_card_le ((Finset.card_le_univ _).trans (by simp; omega))
  have h2 : topOmega (precedingSecondCoords R p.2) ω = precedingSecondCoords R p.2 :=
    topOmega_eq_self_of_card_le ((Finset.card_le_univ _).trans (by simp; omega))
  have hW : (R.filter fun q ↦
      q.1 ∈ topOmega (precedingFirstCoords R p.1) ω ∧
        q.2 ∈ topOmega (precedingSecondCoords R p.2) ω) =
      R.filter fun q ↦ q.1 < p.1 ∧ q.2 < p.2 := by
    rw [h1, h2]
    ext q
    simp only [Finset.mem_filter, precedingFirstCoords, precedingSecondCoords, Finset.mem_univ,
      true_and]
    exact ⟨fun ⟨hq, ⟨hl1, _⟩, ⟨hl2, _⟩⟩ ↦ ⟨hq, hl1, hl2⟩,
      fun ⟨hq, hl1, hl2⟩ ↦ ⟨hq, ⟨hl1, q.2, hq⟩, ⟨hl2, q.1, hq⟩⟩⟩
  rw [trailingNeighborhood_def]
  dsimp only
  rw [hW]
  split_ifs with hne hfb
  · rfl
  · exfalso
    exact hne ⟨gridOrigin hN hM, Finset.mem_filter.mpr
      ⟨hfb.1, Fin.lt_def.mpr hfb.2.1, Fin.lt_def.mpr hfb.2.2⟩⟩
  · exact (Finset.not_nonempty_iff_eq_empty.mp hne).symm

/-- `ω`-neighborhood admissibility of a `GridChain`: every step
`c.verts s.castSucc → c.verts s.succ` belongs to `trailingNeighborhood`. -/
@[expose] def IsOmegaAdmissibleChain {N M : ℕ} {hN : 2 ≤ N} {hM : 2 ≤ M}
    {R : Finset (Fin N × Fin M)} (ω : ℕ) (c : GridChain hN hM R) : Prop :=
  ∀ s : Fin (c.numInterior + 1),
    c.verts s.castSucc ∈ trailingNeighborhood hN hM R ω (c.verts s.succ)

/-- Definitional unfolding of `IsOmegaAdmissibleChain`. -/
theorem isOmegaAdmissibleChain_def {N M : ℕ} {hN : 2 ≤ N} {hM : 2 ≤ M}
    {R : Finset (Fin N × Fin M)} (ω : ℕ) (c : GridChain hN hM R) :
    IsOmegaAdmissibleChain ω c ↔
      ∀ s : Fin (c.numInterior + 1),
        c.verts s.castSucc ∈ trailingNeighborhood hN hM R ω (c.verts s.succ) := by rfl

/-- When `max N M ≤ ω`, every chain in `GridChain hN hM R` is `ω`-admissible. -/
theorem isOmegaAdmissibleChain_of_max_le {N M : ℕ} {hN : 2 ≤ N} {hM : 2 ≤ M}
    {R : Finset (Fin N × Fin M)} {ω : ℕ} (hω : max N M ≤ ω) (c : GridChain hN hM R) :
    IsOmegaAdmissibleChain ω c := fun s ↦ by
  rw [trailingNeighborhood_eq_filter_of_max_le hN hM R hω]
  exact Finset.mem_filter.mpr ⟨c.verts_mem s.castSucc, c.step_lt s⟩

/-- Dynamic-programming minimum cost table `E(i, j)` computed by Procedure `DP`. -/
noncomputable def dpCost {d N M : ℕ} (P₁ : UnitPartition N) (P₂ : UnitPartition M)
    (R : Finset (Fin N × Fin M)) (ω : ℕ)
    (q₁ : Fin N → EuclideanSpace ℝ (Fin d)) (q₂Interp : ℝ → EuclideanSpace ℝ (Fin d))
    (p : Fin N × Fin M) : ℝ :=
  let Np := trailingNeighborhood P₁.hN P₂.hN R ω p
  if hNp : Np.Nonempty then
    (Np.attach.image fun q ↦
      dpCost P₁ P₂ R ω q₁ q₂Interp q.1 +
        adjSegmentEnergy P₁ P₂ R q₁ q₂Interp q.1 p).min' (hNp.attach.image _)
  else 0
termination_by p.1.1
decreasing_by
  exact (mem_trailingNeighborhood q.2).2.1

/-- Base-case cost `dpCost ... (0, 0) = 0`. -/
@[simp, grind =]
theorem dpCost_origin {d N M : ℕ} (P₁ : UnitPartition N) (P₂ : UnitPartition M)
    (R : Finset (Fin N × Fin M)) (ω : ℕ)
    (q₁ : Fin N → EuclideanSpace ℝ (Fin d)) (q₂Interp : ℝ → EuclideanSpace ℝ (Fin d)) :
    dpCost P₁ P₂ R ω q₁ q₂Interp (gridOrigin P₁.hN P₂.hN) = 0 := by
  rw [dpCost]
  simp [trailingNeighborhood_origin]

/-- Bellman recurrence for `dpCost` at any vertex `p` with nonempty `trailingNeighborhood`. -/
theorem dpCost_eq_min' {d N M : ℕ} (P₁ : UnitPartition N) (P₂ : UnitPartition M)
    (R : Finset (Fin N × Fin M)) (ω : ℕ)
    (q₁ : Fin N → EuclideanSpace ℝ (Fin d)) (q₂Interp : ℝ → EuclideanSpace ℝ (Fin d))
    {p : Fin N × Fin M} (hNp : (trailingNeighborhood P₁.hN P₂.hN R ω p).Nonempty) :
    dpCost P₁ P₂ R ω q₁ q₂Interp p =
      ((trailingNeighborhood P₁.hN P₂.hN R ω p).image fun q ↦
        dpCost P₁ P₂ R ω q₁ q₂Interp q +
          adjSegmentEnergy P₁ P₂ R q₁ q₂Interp q p).min' (hNp.image _) := by
  conv_lhs => rw [dpCost]
  rw [dite_eq_left hNp]
  congr 1
  ext x
  simp

/-- Bellman inequality `dpCost p ≤ dpCost q + adjSegmentEnergy q p` for every `q ∈ N(p)`. -/
theorem dpCost_le_of_mem_trailingNeighborhood {d N M : ℕ}
    (P₁ : UnitPartition N) (P₂ : UnitPartition M) (R : Finset (Fin N × Fin M)) (ω : ℕ)
    (q₁ : Fin N → EuclideanSpace ℝ (Fin d)) (q₂Interp : ℝ → EuclideanSpace ℝ (Fin d))
    {p q : Fin N × Fin M} (hq : q ∈ trailingNeighborhood P₁.hN P₂.hN R ω p) :
    dpCost P₁ P₂ R ω q₁ q₂Interp p ≤
      dpCost P₁ P₂ R ω q₁ q₂Interp q + adjSegmentEnergy P₁ P₂ R q₁ q₂Interp q p := by
  rw [dpCost_eq_min' P₁ P₂ R ω q₁ q₂Interp ⟨q, hq⟩]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hq)

/-- Nonnegativity of `dpCost` everywhere on the grid. -/
theorem dpCost_nonneg {d N M : ℕ} (P₁ : UnitPartition N) (P₂ : UnitPartition M)
    (R : Finset (Fin N × Fin M)) (ω : ℕ)
    (q₁ : Fin N → EuclideanSpace ℝ (Fin d)) (q₂Interp : ℝ → EuclideanSpace ℝ (Fin d))
    (p : Fin N × Fin M) :
    0 ≤ dpCost P₁ P₂ R ω q₁ q₂Interp p := by
  induction h : p.1.1 using Nat.strong_induction_on generalizing p with
  | _ k ih =>
    by_cases hNp : (trailingNeighborhood P₁.hN P₂.hN R ω p).Nonempty
    · rw [dpCost_eq_min' P₁ P₂ R ω q₁ q₂Interp hNp, Finset.le_min'_iff]
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨q, hq, rfl⟩
      have hlt : q.1.1 < k := h ▸ (mem_trailingNeighborhood hq).2.1
      exact add_nonneg (ih q.1.1 hlt q rfl) (adjSegmentEnergy_nonneg P₁ P₂ R q₁ q₂Interp q p)
    · rw [dpCost]; simp [hNp]

private def dpTieKey {N M : ℕ} (q : Fin N × Fin M) : ℕ :=
  ((q.1.1 : ℤ) - (q.2.1 : ℤ)).natAbs * (N * M + 1) + (q.1.1 * M + q.2.1)

/-- Backtracking parent pointer `P(i, j)` of Procedure `DP`, selecting an `arg min` in
`trailingNeighborhood` with diagonal-preserving deterministic tie-breaking. -/
noncomputable def dpParent {d N M : ℕ} (P₁ : UnitPartition N) (P₂ : UnitPartition M)
    (R : Finset (Fin N × Fin M)) (ω : ℕ)
    (q₁ : Fin N → EuclideanSpace ℝ (Fin d)) (q₂Interp : ℝ → EuclideanSpace ℝ (Fin d))
    (p : Fin N × Fin M) : Fin N × Fin M :=
  let Np := trailingNeighborhood P₁.hN P₂.hN R ω p
  if hNp : Np.Nonempty then
    let f := fun q ↦ dpCost P₁ P₂ R ω q₁ q₂Interp q + adjSegmentEnergy P₁ P₂ R q₁ q₂Interp q p
    let cmin := (Np.image f).min' (hNp.image f)
    let Mmin := Np.filter fun q ↦ f q = cmin
    have hMmin : Mmin.Nonempty := by
      rcases Finset.mem_image.mp (Finset.min'_mem (Np.image f) (hNp.image f)) with ⟨q, hq, hfq⟩
      exact ⟨q, Finset.mem_filter.mpr ⟨hq, hfq⟩⟩
    Classical.choose (Finset.exists_min_image Mmin dpTieKey hMmin)
  else
    gridOrigin P₁.hN P₂.hN

private lemma dpParent_spec {d N M : ℕ} (P₁ : UnitPartition N) (P₂ : UnitPartition M)
    (R : Finset (Fin N × Fin M)) (ω : ℕ)
    (q₁ : Fin N → EuclideanSpace ℝ (Fin d)) (q₂Interp : ℝ → EuclideanSpace ℝ (Fin d))
    {p : Fin N × Fin M} (hNp : (trailingNeighborhood P₁.hN P₂.hN R ω p).Nonempty) :
    let q := dpParent P₁ P₂ R ω q₁ q₂Interp p
    let f := fun r ↦ dpCost P₁ P₂ R ω q₁ q₂Interp r + adjSegmentEnergy P₁ P₂ R q₁ q₂Interp r p
    q ∈ trailingNeighborhood P₁.hN P₂.hN R ω p ∧
      f q = dpCost P₁ P₂ R ω q₁ q₂Interp p ∧
      ∀ r ∈ trailingNeighborhood P₁.hN P₂.hN R ω p,
        f r = dpCost P₁ P₂ R ω q₁ q₂Interp p → dpTieKey q ≤ dpTieKey r := by
  dsimp only [dpParent]
  rw [dite_eq_left hNp]
  set Np := trailingNeighborhood P₁.hN P₂.hN R ω p
  set f := fun r ↦ dpCost P₁ P₂ R ω q₁ q₂Interp r + adjSegmentEnergy P₁ P₂ R q₁ q₂Interp r p
  set cmin := (Np.image f).min' (hNp.image f)
  set Mmin := Np.filter fun r ↦ f r = cmin
  have hMmin : Mmin.Nonempty := by
    rcases Finset.mem_image.mp (Finset.min'_mem (Np.image f) (hNp.image f)) with ⟨q, hq, hfq⟩
    exact ⟨q, Finset.mem_filter.mpr ⟨hq, hfq⟩⟩
  rcases Classical.choose_spec (Finset.exists_min_image Mmin dpTieKey hMmin) with ⟨hmem, hmin⟩
  rcases Finset.mem_filter.mp hmem with ⟨hqNp, hfq⟩
  have hcmin : cmin = dpCost P₁ P₂ R ω q₁ q₂Interp p :=
    (dpCost_eq_min' P₁ P₂ R ω q₁ q₂Interp hNp).symm
  exact ⟨hqNp, hfq.trans hcmin, fun r hr hfr ↦
    hmin r (Finset.mem_filter.mpr ⟨hr, hfr.trans hcmin.symm⟩)⟩

/-- `dpParent` belongs to `trailingNeighborhood` whenever `trailingNeighborhood` is nonempty. -/
theorem dpParent_mem_trailingNeighborhood {d N M : ℕ}
    (P₁ : UnitPartition N) (P₂ : UnitPartition M) (R : Finset (Fin N × Fin M)) (ω : ℕ)
    (q₁ : Fin N → EuclideanSpace ℝ (Fin d)) (q₂Interp : ℝ → EuclideanSpace ℝ (Fin d))
    {p : Fin N × Fin M} (hNp : (trailingNeighborhood P₁.hN P₂.hN R ω p).Nonempty) :
    dpParent P₁ P₂ R ω q₁ q₂Interp p ∈ trailingNeighborhood P₁.hN P₂.hN R ω p :=
  (dpParent_spec P₁ P₂ R ω q₁ q₂Interp hNp).1

/-- `dpParent` achieves the Bellman minimum in `trailingNeighborhood`. -/
theorem dpCost_eq_dpParent {d N M : ℕ}
    (P₁ : UnitPartition N) (P₂ : UnitPartition M) (R : Finset (Fin N × Fin M)) (ω : ℕ)
    (q₁ : Fin N → EuclideanSpace ℝ (Fin d)) (q₂Interp : ℝ → EuclideanSpace ℝ (Fin d))
    {p : Fin N × Fin M} (hNp : (trailingNeighborhood P₁.hN P₂.hN R ω p).Nonempty) :
    dpCost P₁ P₂ R ω q₁ q₂Interp p =
      dpCost P₁ P₂ R ω q₁ q₂Interp (dpParent P₁ P₂ R ω q₁ q₂Interp p) +
        adjSegmentEnergy P₁ P₂ R q₁ q₂Interp (dpParent P₁ P₂ R ω q₁ q₂Interp p) p :=
  (dpParent_spec P₁ P₂ R ω q₁ q₂Interp hNp).2.1.symm

private lemma dpParent_diag_of_diag_minimizer {d N : ℕ} (P : UnitPartition N)
    (R : Finset (Fin N × Fin N)) (ω : ℕ)
    (q₁ : Fin N → EuclideanSpace ℝ (Fin d)) (q₂Interp : ℝ → EuclideanSpace ℝ (Fin d))
    {p : Fin N × Fin N} {k : Fin N}
    (hk : (k, k) ∈ trailingNeighborhood P.hN P.hN R ω p)
    (hmin : dpCost P P R ω q₁ q₂Interp (k, k) +
      adjSegmentEnergy P P R q₁ q₂Interp (k, k) p = dpCost P P R ω q₁ q₂Interp p) :
    (dpParent P P R ω q₁ q₂Interp p).1 = (dpParent P P R ω q₁ q₂Interp p).2 := by
  have hle := (dpParent_spec P P R ω q₁ q₂Interp ⟨(k, k), hk⟩).2.2 (k, k) hk hmin
  set q := dpParent P P R ω q₁ q₂Interp p
  dsimp [dpTieKey] at hle
  have hk_bound : k.1 * N + k.1 < N * N + 1 := by
    have hkN : k.1 + 1 ≤ N := k.2
    nlinarith
  have hdist0 : ((q.1.1 : ℤ) - (q.2.1 : ℤ)).natAbs = 0 := by
    rw [sub_self, Int.natAbs_zero, zero_mul, zero_add] at hle
    by_contra hne
    have hge1 : 1 ≤ ((q.1.1 : ℤ) - (q.2.1 : ℤ)).natAbs := Nat.pos_of_ne_zero hne
    nlinarith
  exact Fin.ext (by omega)

private noncomputable def dpBacktrackList {d N M : ℕ}
    (P₁ : UnitPartition N) (P₂ : UnitPartition M) (R : Finset (Fin N × Fin M)) (ω : ℕ)
    (q₁ : Fin N → EuclideanSpace ℝ (Fin d)) (q₂Interp : ℝ → EuclideanSpace ℝ (Fin d))
    (p : Fin N × Fin M) : List (Fin N × Fin M) :=
  let Np := trailingNeighborhood P₁.hN P₂.hN R ω p
  if _hNp : Np.Nonempty then
    dpBacktrackList P₁ P₂ R ω q₁ q₂Interp (dpParent P₁ P₂ R ω q₁ q₂Interp p) ++ [p]
  else [gridOrigin P₁.hN P₂.hN]
termination_by p.1.1
decreasing_by
  exact (mem_trailingNeighborhood
    (dpParent_mem_trailingNeighborhood P₁ P₂ R ω q₁ q₂Interp _hNp)).2.1

private lemma dpBacktrackList_eq_append {d N M : ℕ}
    (P₁ : UnitPartition N) (P₂ : UnitPartition M) (R : Finset (Fin N × Fin M)) (ω : ℕ)
    (q₁ : Fin N → EuclideanSpace ℝ (Fin d)) (q₂Interp : ℝ → EuclideanSpace ℝ (Fin d))
    {p : Fin N × Fin M} (hNp : (trailingNeighborhood P₁.hN P₂.hN R ω p).Nonempty) :
    dpBacktrackList P₁ P₂ R ω q₁ q₂Interp p =
      dpBacktrackList P₁ P₂ R ω q₁ q₂Interp (dpParent P₁ P₂ R ω q₁ q₂Interp p) ++ [p] := by
  conv_lhs => rw [dpBacktrackList]
  exact dite_eq_left hNp

private lemma dpBacktrackList_props {d N M : ℕ}
    (P₁ : UnitPartition N) (P₂ : UnitPartition M) {R : Finset (Fin N × Fin M)}
    (hR : IsValidGridSet P₁.hN P₂.hN R) (ω : ℕ)
    (q₁ : Fin N → EuclideanSpace ℝ (Fin d)) (q₂Interp : ℝ → EuclideanSpace ℝ (Fin d))
    {p : Fin N × Fin M} (hp : p ∈ R) :
    let L := dpBacktrackList P₁ P₂ R ω q₁ q₂Interp p
    ∃ (h0 : L ≠ []) (_hlast : L.getLast h0 = p),
      L.head h0 = gridOrigin P₁.hN P₂.hN ∧
      (∀ q ∈ L, q ∈ R) ∧
      L.IsChain (fun a b ↦
        a = dpParent P₁ P₂ R ω q₁ q₂Interp b ∧
        a ∈ trailingNeighborhood P₁.hN P₂.hN R ω b) ∧
      (∑ i ∈ Finset.range (L.length - 1),
        adjSegmentEnergy P₁ P₂ R q₁ q₂Interp
          (L.getD i (gridOrigin P₁.hN P₂.hN))
          (L.getD (i + 1) (gridOrigin P₁.hN P₂.hN))) =
        dpCost P₁ P₂ R ω q₁ q₂Interp p := by
  induction hk : p.1.1 using Nat.strong_induction_on generalizing p with
  | _ k ih =>
    by_cases hne : p = gridOrigin P₁.hN P₂.hN
    · subst hne
      have hemp : ¬ (trailingNeighborhood P₁.hN P₂.hN R ω (gridOrigin P₁.hN P₂.hN)).Nonempty := by
        simp [trailingNeighborhood_origin]
      have hunf : dpBacktrackList P₁ P₂ R ω q₁ q₂Interp (gridOrigin P₁.hN P₂.hN) =
          [gridOrigin P₁.hN P₂.hN] := by
        conv_lhs => rw [dpBacktrackList]
        exact dite_eq_right hemp
      dsimp only
      rw [hunf]
      refine ⟨by simp, by simp, rfl, fun r hr ↦ ?_, List.isChain_singleton _, ?_⟩
      · rw [List.mem_singleton] at hr
        exact hr ▸ hR.isEndpointGridSet.1
      · simp [dpCost_origin]
    · have hNp : (trailingNeighborhood P₁.hN P₂.hN R ω p).Nonempty :=
        trailingNeighborhood_nonempty hR ω hp hne
      set q := dpParent P₁ P₂ R ω q₁ q₂Interp p
      have hqNp : q ∈ trailingNeighborhood P₁.hN P₂.hN R ω p :=
        dpParent_mem_trailingNeighborhood P₁ P₂ R ω q₁ q₂Interp hNp
      rcases mem_trailingNeighborhood hqNp with ⟨hqR, hq1, _⟩
      rcases ih q.1.1 (hk ▸ hq1) hqR rfl with ⟨h0, hlast, hhead, hmem, hchain, hsum⟩
      have hunf := dpBacktrackList_eq_append P₁ P₂ R ω q₁ q₂Interp hNp
      dsimp only
      rw [hunf]
      set L := dpBacktrackList P₁ P₂ R ω q₁ q₂Interp q
      have hLlen : 1 ≤ L.length := List.length_pos_iff_ne_nil.mpr h0
      refine ⟨by simp, by simp, ?_, ?_, ?_, ?_⟩
      · rw [List.head_append_of_ne_nil h0, hhead]
      · intro r hr
        rcases List.mem_append.mp hr with hrL | hrp
        · exact hmem r hrL
        · rw [List.mem_singleton] at hrp; exact hrp ▸ hp
      · exact hchain.append (List.isChain_singleton p) fun x hx y hy ↦ by
          rw [List.getLast?_eq_some_getLast h0, Option.mem_some_iff] at hx
          rw [List.head?_singleton, Option.mem_some_iff] at hy
          rw [← hx, ← hy, hlast]
          exact ⟨rfl, hqNp⟩
      · have hlen : (L ++ [p]).length - 1 = (L.length - 1) + 1 := by simp; omega
        rw [hlen, Finset.sum_range_succ]
        have hprefix : (∑ i ∈ Finset.range (L.length - 1),
            adjSegmentEnergy P₁ P₂ R q₁ q₂Interp
              ((L ++ [p]).getD i (gridOrigin P₁.hN P₂.hN))
              ((L ++ [p]).getD (i + 1) (gridOrigin P₁.hN P₂.hN))) =
            ∑ i ∈ Finset.range (L.length - 1),
              adjSegmentEnergy P₁ P₂ R q₁ q₂Interp
                (L.getD i (gridOrigin P₁.hN P₂.hN))
                (L.getD (i + 1) (gridOrigin P₁.hN P₂.hN)) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [Finset.mem_range] at hi
          have hi1 : i < L.length := by omega
          have hi2 : i + 1 < L.length := by omega
          simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi1,
            List.getElem?_append_left hi2]
        have hLlast : (L ++ [p]).getD (L.length - 1) (gridOrigin P₁.hN P₂.hN) = q := by
          have hltL : L.length - 1 < L.length := by omega
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hltL,
            List.getElem?_eq_getElem hltL, Option.getD_some, ← List.getLast_eq_getElem h0, hlast]
        have hp_elem : (L ++ [p]).getD (L.length - 1 + 1) (gridOrigin P₁.hN P₂.hN) = p := by
          rw [show L.length - 1 + 1 = L.length by omega, List.getD_eq_getElem?_getD,
            List.getElem?_append_right (le_refl L.length)]
          simp
        rw [hprefix, hLlast, hp_elem, hsum, dpCost_eq_dpParent P₁ P₂ R ω q₁ q₂Interp hNp]

private lemma dpBacktrackList_tail_length {d N M : ℕ}
    (P₁ : UnitPartition N) (P₂ : UnitPartition M) {R : Finset (Fin N × Fin M)}
    (hR : IsValidGridSet P₁.hN P₂.hN R) (ω : ℕ)
    (q₁ : Fin N → EuclideanSpace ℝ (Fin d)) (q₂Interp : ℝ → EuclideanSpace ℝ (Fin d)) :
    2 ≤ (dpBacktrackList P₁ P₂ R ω q₁ q₂Interp (gridTerminal P₁.hN P₂.hN)).length := by
  have hNp : (trailingNeighborhood P₁.hN P₂.hN R ω (gridTerminal P₁.hN P₂.hN)).Nonempty :=
    trailingNeighborhood_nonempty hR ω hR.2.1 (gridOrigin_ne_gridTerminal P₁.hN P₂.hN).symm
  have hqR := (mem_trailingNeighborhood
    (dpParent_mem_trailingNeighborhood P₁ P₂ R ω q₁ q₂Interp hNp)).1
  rcases dpBacktrackList_props P₁ P₂ hR ω q₁ q₂Interp hqR with ⟨h0, _⟩
  rw [dpBacktrackList_eq_append P₁ P₂ R ω q₁ q₂Interp hNp,
    List.length_append, List.length_singleton]
  have hlen : 1 ≤ (dpBacktrackList P₁ P₂ R ω q₁ q₂Interp
      (dpParent P₁ P₂ R ω q₁ q₂Interp (gridTerminal P₁.hN P₂.hN))).length :=
    List.length_pos_iff_ne_nil.mpr h0
  omega

/-- Optimal chain in `GridChain P₁.hN P₂.hN R` reconstructed by backtracking `dpParent` from
`(N - 1, M - 1)` to `(0, 0)`. -/
noncomputable def dpBacktrackChain {d N M : ℕ}
    (P₁ : UnitPartition N) (P₂ : UnitPartition M) (R : Finset (Fin N × Fin M)) (ω : ℕ)
    (q₁ : Fin N → EuclideanSpace ℝ (Fin d)) (q₂Interp : ℝ → EuclideanSpace ℝ (Fin d))
    (hR : IsValidGridSet P₁.hN P₂.hN R) : GridChain P₁.hN P₂.hN R :=
  let L := dpBacktrackList P₁ P₂ R ω q₁ q₂Interp (gridTerminal P₁.hN P₂.hN)
  have hlen2 : 2 ≤ L.length := dpBacktrackList_tail_length P₁ P₂ hR ω q₁ q₂Interp
  have hprops := dpBacktrackList_props P₁ P₂ hR ω q₁ q₂Interp hR.2.1
  let h0 : L ≠ [] := hprops.choose
  let hrest := hprops.choose_spec
  let hlast : L.getLast h0 = gridTerminal P₁.hN P₂.hN := hrest.choose
  have hspec := hrest.choose_spec
  { numInterior := L.length - 2
    verts := fun s ↦ L[s.1]'(by have := s.2; omega)
    verts_zero := by
      have hh := hspec.1
      rw [List.head_eq_getElem] at hh
      exact hh
    verts_last := by
      have hl := hlast
      rw [List.getLast_eq_getElem] at hl
      convert hl using 2
      dsimp; omega
    verts_mem := fun s ↦ hspec.2.1 _ (List.getElem_mem _)
    step_lt := fun s ↦ by
      have hrel := (List.isChain_iff_getElem.mp hspec.2.2.1) s.1
        (by change s.1 + 1 < L.length; have := s.2; omega)
      exact (mem_trailingNeighborhood hrel.2).2 }

/-- Backtracking terminates in strictly fewer than `N` segments (`numInterior + 1 < N`). -/
theorem dpBacktrackChain_numSegments_lt {d N M : ℕ}
    (P₁ : UnitPartition N) (P₂ : UnitPartition M) (R : Finset (Fin N × Fin M)) (ω : ℕ)
    (q₁ : Fin N → EuclideanSpace ℝ (Fin d)) (q₂Interp : ℝ → EuclideanSpace ℝ (Fin d))
    (hR : IsValidGridSet P₁.hN P₂.hN R) :
    (dpBacktrackChain P₁ P₂ R ω q₁ q₂Interp hR).numInterior + 1 < N := by
  have hle := (dpBacktrackChain P₁ P₂ R ω q₁ q₂Interp hR).numInterior_add_two_le_left
  omega

/-- Every consecutive step of `dpBacktrackChain` belongs to `trailingNeighborhood`
(`IsOmegaAdmissibleChain`). -/
theorem isOmegaAdmissibleChain_dpBacktrackChain {d N M : ℕ}
    (P₁ : UnitPartition N) (P₂ : UnitPartition M) (R : Finset (Fin N × Fin M)) (ω : ℕ)
    (q₁ : Fin N → EuclideanSpace ℝ (Fin d)) (q₂Interp : ℝ → EuclideanSpace ℝ (Fin d))
    (hR : IsValidGridSet P₁.hN P₂.hN R) :
    IsOmegaAdmissibleChain ω (dpBacktrackChain P₁ P₂ R ω q₁ q₂Interp hR) := by
  intro s
  have hlen2 : 2 ≤ (dpBacktrackList P₁ P₂ R ω q₁ q₂Interp (gridTerminal P₁.hN P₂.hN)).length :=
    dpBacktrackList_tail_length P₁ P₂ hR ω q₁ q₂Interp
  have hchain :=
    (dpBacktrackList_props P₁ P₂ hR ω q₁ q₂Interp hR.2.1).choose_spec.choose_spec.2.2.1
  have hidx : s.1 + 1 <
      (dpBacktrackList P₁ P₂ R ω q₁ q₂Interp (gridTerminal P₁.hN P₂.hN)).length := by
    have := s.2; dsimp [dpBacktrackChain] at this; omega
  exact ((List.isChain_iff_getElem.mp hchain) s.1 hidx).2

/-- Consecutive vertices of `dpBacktrackChain` follow `dpParent` exactly. -/
theorem dpBacktrackChain_step_eq_dpParent {d N M : ℕ}
    (P₁ : UnitPartition N) (P₂ : UnitPartition M) (R : Finset (Fin N × Fin M)) (ω : ℕ)
    (q₁ : Fin N → EuclideanSpace ℝ (Fin d)) (q₂Interp : ℝ → EuclideanSpace ℝ (Fin d))
    (hR : IsValidGridSet P₁.hN P₂.hN R)
    (s : Fin ((dpBacktrackChain P₁ P₂ R ω q₁ q₂Interp hR).numInterior + 1)) :
    (dpBacktrackChain P₁ P₂ R ω q₁ q₂Interp hR).verts s.castSucc =
      dpParent P₁ P₂ R ω q₁ q₂Interp
        ((dpBacktrackChain P₁ P₂ R ω q₁ q₂Interp hR).verts s.succ) := by
  have hlen2 : 2 ≤ (dpBacktrackList P₁ P₂ R ω q₁ q₂Interp (gridTerminal P₁.hN P₂.hN)).length :=
    dpBacktrackList_tail_length P₁ P₂ hR ω q₁ q₂Interp
  have hchain :=
    (dpBacktrackList_props P₁ P₂ hR ω q₁ q₂Interp hR.2.1).choose_spec.choose_spec.2.2.1
  have hidx : s.1 + 1 <
      (dpBacktrackList P₁ P₂ R ω q₁ q₂Interp (gridTerminal P₁.hN P₂.hN)).length := by
    have := s.2; dsimp [dpBacktrackChain] at this; omega
  exact ((List.isChain_iff_getElem.mp hchain) s.1 hidx).1

/-- The `R`-adjusted path energy of `dpBacktrackChain` equals `dpCost` at `(N - 1, M - 1)`. -/
theorem adjPathEnergy_dpBacktrackChain_eq_dpCost {d N M : ℕ}
    (P₁ : UnitPartition N) (P₂ : UnitPartition M) (R : Finset (Fin N × Fin M)) (ω : ℕ)
    (q₁ : Fin N → EuclideanSpace ℝ (Fin d)) (q₂Interp : ℝ → EuclideanSpace ℝ (Fin d))
    (hR : IsValidGridSet P₁.hN P₂.hN R) :
    adjPathEnergy P₁ P₂ q₁ q₂Interp (dpBacktrackChain P₁ P₂ R ω q₁ q₂Interp hR) =
      dpCost P₁ P₂ R ω q₁ q₂Interp (gridTerminal P₁.hN P₂.hN) := by
  let L := dpBacktrackList P₁ P₂ R ω q₁ q₂Interp (gridTerminal P₁.hN P₂.hN)
  have hlen2 : 2 ≤ L.length := dpBacktrackList_tail_length P₁ P₂ hR ω q₁ q₂Interp
  have hsum :=
    (dpBacktrackList_props P₁ P₂ hR ω q₁ q₂Interp hR.2.1).choose_spec.choose_spec.2.2.2
  change (∑ i ∈ Finset.range (L.length - 1),
    adjSegmentEnergy P₁ P₂ R q₁ q₂Interp
      (L.getD i (gridOrigin P₁.hN P₂.hN)) (L.getD (i + 1) (gridOrigin P₁.hN P₂.hN))) =
    dpCost P₁ P₂ R ω q₁ q₂Interp (gridTerminal P₁.hN P₂.hN) at hsum
  have hlen : (dpBacktrackChain P₁ P₂ R ω q₁ q₂Interp hR).numInterior + 1 = L.length - 1 := by
    have hdp : (dpBacktrackChain P₁ P₂ R ω q₁ q₂Interp hR).numInterior = L.length - 2 := rfl
    omega
  rw [adjPathEnergy_def, ← hsum]
  refine Finset.sum_bij (fun s _ ↦ s.1) (fun s _ ↦ Finset.mem_range.mpr (hlen ▸ s.2))
    (fun _ _ _ _ h ↦ Fin.ext h) (fun i hi ↦ ?_) (fun s _ ↦ ?_)
  · rw [Finset.mem_range] at hi
    exact ⟨⟨i, hlen.symm ▸ hi⟩, Finset.mem_univ _, rfl⟩
  · have hs1 : s.1 < L.length := by have := s.2; omega
    have hs2 : s.1 + 1 < L.length := by have := s.2; omega
    have hL1 : L.getD s.1 (gridOrigin P₁.hN P₂.hN) = L[s.1] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs1, Option.getD_some]
    have hL2 : L.getD (s.1 + 1) (gridOrigin P₁.hN P₂.hN) = L[s.1 + 1] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs2, Option.getD_some]
    rw [hL1, hL2]
    rfl

/-- Bellman optimality theorem: `dpBacktrackChain` minimizes `adjPathEnergy` over all
`ω`-neighborhood admissible chains in `GridChain P₁.hN P₂.hN R`. -/
theorem adjPathEnergy_dpBacktrackChain_le {d N M : ℕ}
    (P₁ : UnitPartition N) (P₂ : UnitPartition M) (R : Finset (Fin N × Fin M)) (ω : ℕ)
    (q₁ : Fin N → EuclideanSpace ℝ (Fin d)) (q₂Interp : ℝ → EuclideanSpace ℝ (Fin d))
    (hR : IsValidGridSet P₁.hN P₂.hN R)
    {c : GridChain P₁.hN P₂.hN R} (hadm : IsOmegaAdmissibleChain ω c) :
    adjPathEnergy P₁ P₂ q₁ q₂Interp (dpBacktrackChain P₁ P₂ R ω q₁ q₂Interp hR) ≤
      adjPathEnergy P₁ P₂ q₁ q₂Interp c := by
  rw [adjPathEnergy_dpBacktrackChain_eq_dpCost]
  have hind : ∀ k : ℕ, (hk : k ≤ c.numInterior + 1) →
      dpCost P₁ P₂ R ω q₁ q₂Interp (c.verts ⟨k, by omega⟩) ≤
        ∑ i ∈ Finset.range k,
          if hi : i < c.numInterior + 1 then
            adjSegmentEnergy P₁ P₂ R q₁ q₂Interp
              (c.verts (⟨i, hi⟩ : Fin (c.numInterior + 1)).castSucc)
              (c.verts (⟨i, hi⟩ : Fin (c.numInterior + 1)).succ)
          else 0 := by
    intro k
    induction k with
    | zero =>
      intro _
      have h0 : c.verts ⟨0, by omega⟩ = gridOrigin P₁.hN P₂.hN := c.verts_zero
      rw [h0, dpCost_origin, Finset.sum_range_zero]
    | succ k ih =>
      intro hk
      rw [Finset.sum_range_succ, dite_eq_left (by omega)]
      let s : Fin (c.numInterior + 1) := ⟨k, hk⟩
      have hstep := dpCost_le_of_mem_trailingNeighborhood P₁ P₂ R ω q₁ q₂Interp (hadm s)
      exact hstep.trans (add_le_add (ih (Nat.le_of_succ_le hk)) le_rfl)
  have hlast := hind (c.numInterior + 1) le_rfl
  have hvlast : c.verts ⟨c.numInterior + 1, by omega⟩ = gridTerminal P₁.hN P₂.hN := c.verts_last
  rw [hvlast] at hlast
  refine hlast.trans_eq ?_
  rw [adjPathEnergy_def]
  symm
  refine Finset.sum_bij (fun s _ ↦ s.1) (fun s _ ↦ Finset.mem_range.mpr s.2)
    (fun _ _ _ _ h ↦ Fin.ext h) (fun i hi ↦ ⟨⟨i, Finset.mem_range.mp hi⟩, Finset.mem_univ _, rfl⟩)
    (fun s _ ↦ by rw [dite_eq_left s.2])

/-- Global full-DP optimality corollary: when `max N M ≤ ω`, `dpBacktrackChain` globally minimizes
`adjPathEnergy` over ALL chains `c : GridChain P₁.hN P₂.hN R`. -/
theorem adjPathEnergy_dpBacktrackChain_le_of_max_le {d N M : ℕ}
    (P₁ : UnitPartition N) (P₂ : UnitPartition M) (R : Finset (Fin N × Fin M))
    {ω : ℕ} (hω : max N M ≤ ω)
    (q₁ : Fin N → EuclideanSpace ℝ (Fin d)) (q₂Interp : ℝ → EuclideanSpace ℝ (Fin d))
    (hR : IsValidGridSet P₁.hN P₂.hN R) (c : GridChain P₁.hN P₂.hN R) :
    adjPathEnergy P₁ P₂ q₁ q₂Interp (dpBacktrackChain P₁ P₂ R ω q₁ q₂Interp hR) ≤
      adjPathEnergy P₁ P₂ q₁ q₂Interp c :=
  adjPathEnergy_dpBacktrackChain_le P₁ P₂ R ω q₁ q₂Interp hR
    (isOmegaAdmissibleChain_of_max_le hω c)

private noncomputable def optDiffeomLoop {d N M : ℕ}
    (P₁ : UnitPartition N) (P₂ : UnitPartition M) (R : Finset (Fin N × Fin M)) (ω : ℕ)
    (q₁ : Fin N → EuclideanSpace ℝ (Fin d)) (q₂Interp : ℝ → EuclideanSpace ℝ (Fin d))
    (p : Fin N × Fin M) (m : Fin N) : ℝ :=
  let Np := trailingNeighborhood P₁.hN P₂.hN R ω p
  if _hNp : Np.Nonempty then
    let kl := dpParent P₁ P₂ R ω q₁ q₂Interp p
    if m < kl.1 then
      optDiffeomLoop P₁ P₂ R ω q₁ q₂Interp kl m
    else
      ((P₁.pts p.1 - P₁.pts m) / (P₁.pts p.1 - P₁.pts kl.1)) * P₂.pts kl.2 +
        ((P₁.pts m - P₁.pts kl.1) / (P₁.pts p.1 - P₁.pts kl.1)) * P₂.pts p.2
  else 0
termination_by p.1.1
decreasing_by
  exact (mem_trailingNeighborhood
    (dpParent_mem_trailingNeighborhood P₁ P₂ R ω q₁ q₂Interp _hNp)).2.1

/-- Discretized optimal diffeomorphism `γ^* : Fin N → ℝ` computed by Procedure `opt-diffeom` via
pointer backtracking and linear nodal interpolation. -/
noncomputable def optDiffeom {d N M : ℕ}
    (P₁ : UnitPartition N) (P₂ : UnitPartition M) (R : Finset (Fin N × Fin M)) (ω : ℕ)
    (q₁ : Fin N → EuclideanSpace ℝ (Fin d)) (q₂Interp : ℝ → EuclideanSpace ℝ (Fin d))
    (m : Fin N) : ℝ :=
  optDiffeomLoop P₁ P₂ R ω q₁ q₂Interp (gridTerminal P₁.hN P₂.hN) m

/-- Exact agreement between Procedure `opt-diffeom` and nodal evaluation of `dpBacktrackChain`. -/
theorem optDiffeom_eq_eval_dpBacktrackChain {d N M : ℕ}
    (P₁ : UnitPartition N) (P₂ : UnitPartition M) (R : Finset (Fin N × Fin M)) (ω : ℕ)
    (q₁ : Fin N → EuclideanSpace ℝ (Fin d)) (q₂Interp : ℝ → EuclideanSpace ℝ (Fin d))
    (hR : IsValidGridSet P₁.hN P₂.hN R) (m : Fin N) :
    optDiffeom P₁ P₂ R ω q₁ q₂Interp m =
      (dpBacktrackChain P₁ P₂ R ω q₁ q₂Interp hR).eval P₁ P₂ (P₁.pts m) := by
  let c := dpBacktrackChain P₁ P₂ R ω q₁ q₂Interp hR
  suffices hloop : ∀ (s : Fin (c.numInterior + 2)), m ≤ (c.verts s).1 →
      optDiffeomLoop P₁ P₂ R ω q₁ q₂Interp (c.verts s) m = c.eval P₁ P₂ (P₁.pts m) by
    have hm : m ≤ (c.verts (Fin.last (c.numInterior + 1))).1 := by
      rw [c.verts_last, gridTerminal_def]
      exact Fin.le_def.mpr (Nat.le_sub_one_of_lt m.2)
    simpa [optDiffeom, c.verts_last] using hloop (Fin.last (c.numInterior + 1)) hm
  intro s
  induction s using Fin.induction with
  | zero =>
    intro hm
    have hm0 : m = ⟨0, by have := P₁.hN; omega⟩ := by
      rw [c.verts_zero, gridOrigin_def] at hm
      exact Fin.ext (Nat.eq_zero_of_le_zero hm)
    rw [hm0, c.verts_zero, optDiffeomLoop]
    simp [trailingNeighborhood_origin, P₁.pts_zero, c.eval_zero]
  | succ i ih =>
    intro hm
    have hparent : c.verts i.castSucc = dpParent P₁ P₂ R ω q₁ q₂Interp (c.verts i.succ) :=
      dpBacktrackChain_step_eq_dpParent P₁ P₂ R ω q₁ q₂Interp hR i
    have hadm : c.verts i.castSucc ∈ trailingNeighborhood P₁.hN P₂.hN R ω (c.verts i.succ) :=
      isOmegaAdmissibleChain_dpBacktrackChain P₁ P₂ R ω q₁ q₂Interp hR i
    have hNp : (trailingNeighborhood P₁.hN P₂.hN R ω (c.verts i.succ)).Nonempty := ⟨_, hadm⟩
    conv_lhs => rw [optDiffeomLoop]
    dsimp only
    rw [dite_eq_left hNp, ← hparent]
    by_cases hlt : m < (c.verts i.castSucc).1
    · rw [ite_eq_left hlt]
      exact ih hlt.le
    · rw [ite_eq_right hlt]
      have hkm : (c.verts i.castSucc).1 ≤ m := not_lt.mp hlt
      have ht : P₁.pts m ∈ Icc (P₁.pts (c.verts i.castSucc).1) (P₁.pts (c.verts i.succ).1) :=
        ⟨P₁.strictMono.monotone hkm, P₁.strictMono.monotone hm⟩
      rw [c.eval_eq_gridLinearSeg P₁ P₂ i ht,
        gridLinearSeg_eq_barycentric P₁ P₂ (c.step_lt i).1 (P₁.pts m)]

/-- Initial boundary value `optDiffeom ... ⟨0, _⟩ = 0` for any valid grid set `R`. -/
@[simp, grind =]
theorem optDiffeom_zero {d N M : ℕ}
    (P₁ : UnitPartition N) (P₂ : UnitPartition M) (R : Finset (Fin N × Fin M)) (ω : ℕ)
    (q₁ : Fin N → EuclideanSpace ℝ (Fin d)) (q₂Interp : ℝ → EuclideanSpace ℝ (Fin d))
    (hR : IsValidGridSet P₁.hN P₂.hN R) :
    optDiffeom P₁ P₂ R ω q₁ q₂Interp ⟨0, by have := P₁.hN; omega⟩ = 0 := by
  rw [optDiffeom_eq_eval_dpBacktrackChain P₁ P₂ R ω q₁ q₂Interp hR, P₁.pts_zero,
    GridChain.eval_zero]

/-- Terminal boundary value `optDiffeom ... ⟨N - 1, _⟩ = 1` for any valid grid set `R`. -/
@[simp, grind =]
theorem optDiffeom_last {d N M : ℕ}
    (P₁ : UnitPartition N) (P₂ : UnitPartition M) (R : Finset (Fin N × Fin M)) (ω : ℕ)
    (q₁ : Fin N → EuclideanSpace ℝ (Fin d)) (q₂Interp : ℝ → EuclideanSpace ℝ (Fin d))
    (hR : IsValidGridSet P₁.hN P₂.hN R) :
    optDiffeom P₁ P₂ R ω q₁ q₂Interp ⟨N - 1, by have := P₁.hN; omega⟩ = 1 := by
  rw [optDiffeom_eq_eval_dpBacktrackChain P₁ P₂ R ω q₁ q₂Interp hR, P₁.pts_last,
    GridChain.eval_one]

/-- Strict monotonicity of `optDiffeom` for any valid grid set `R`. -/
theorem optDiffeom_strictMono {d N M : ℕ}
    (P₁ : UnitPartition N) (P₂ : UnitPartition M) (R : Finset (Fin N × Fin M)) (ω : ℕ)
    (q₁ : Fin N → EuclideanSpace ℝ (Fin d)) (q₂Interp : ℝ → EuclideanSpace ℝ (Fin d))
    (hR : IsValidGridSet P₁.hN P₂.hN R) :
    StrictMono (optDiffeom P₁ P₂ R ω q₁ q₂Interp) := by
  have heq : optDiffeom P₁ P₂ R ω q₁ q₂Interp =
      fun m ↦ (dpBacktrackChain P₁ P₂ R ω q₁ q₂Interp hR).eval P₁ P₂ (P₁.pts m) :=
    funext (optDiffeom_eq_eval_dpBacktrackChain P₁ P₂ R ω q₁ q₂Interp hR)
  rw [heq]
  exact ((dpBacktrackChain P₁ P₂ R ω q₁ q₂Interp hR).strictMono_eval P₁ P₂).comp P₁.strictMono

/-- Range containment `optDiffeom ... m ∈ [0, 1]` for any valid grid set `R`. -/
theorem optDiffeom_mem_Icc {d N M : ℕ}
    (P₁ : UnitPartition N) (P₂ : UnitPartition M) (R : Finset (Fin N × Fin M)) (ω : ℕ)
    (q₁ : Fin N → EuclideanSpace ℝ (Fin d)) (q₂Interp : ℝ → EuclideanSpace ℝ (Fin d))
    (hR : IsValidGridSet P₁.hN P₂.hN R) (m : Fin N) :
    optDiffeom P₁ P₂ R ω q₁ q₂Interp m ∈ Icc (0 : ℝ) 1 := by
  rw [optDiffeom_eq_eval_dpBacktrackChain P₁ P₂ R ω q₁ q₂Interp hR]
  exact (dpBacktrackChain P₁ P₂ R ω q₁ q₂Interp hR).eval_mem_Icc P₁ P₂ (P₁.pts_mem_Icc m)

/-- Diagonal self-alignment optimality: when `P₁ = P₂ = P`, `q₁ l = q₂Interp (P.pts l)`, `R`
contains every diagonal vertex `(m, m)`, and `1 ≤ ω`, `dpCost` vanishes along the diagonal. -/
theorem dpCost_diag_self_eq_zero {d N : ℕ} (P : UnitPartition N)
    (R : Finset (Fin N × Fin N)) {ω : ℕ} (hω : 1 ≤ ω)
    {q₁ : Fin N → EuclideanSpace ℝ (Fin d)} {q₂Interp : ℝ → EuclideanSpace ℝ (Fin d)}
    (hdiag : ∀ m : Fin N, (m, m) ∈ R)
    (hself : ∀ m : Fin N, q₁ m = q₂Interp (P.pts m)) (m : Fin N) :
    dpCost P P R ω q₁ q₂Interp (m, m) = 0 := by
  induction hm : m.1 using Nat.strong_induction_on generalizing m with
  | _ k ih =>
    by_cases hk0 : k = 0
    · have hm0 : m = ⟨0, by have := P.hN; omega⟩ := Fin.ext (hm.trans hk0)
      rw [hm0]
      exact dpCost_origin P P R ω q₁ q₂Interp
    · refine le_antisymm ?_ (dpCost_nonneg P P R ω q₁ q₂Interp (m, m))
      let p : Fin N := ⟨m.1 - 1, by omega⟩
      have hp_lt : p < m := Fin.lt_def.mpr (by change m.1 - 1 < m.1; omega)
      have hsub1 : (precedingFirstCoords R m).filter (fun y ↦ p < y) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro y hy
        rw [Finset.mem_filter, precedingFirstCoords, Finset.mem_filter] at hy
        have hy1 : y.1 < m.1 := hy.1.2.1
        have hy2 : m.1 - 1 < y.1 := hy.2
        omega
      have hsub2 : (precedingSecondCoords R m).filter (fun y ↦ p < y) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro y hy
        rw [Finset.mem_filter, precedingSecondCoords, Finset.mem_filter] at hy
        have hy1 : y.1 < m.1 := hy.1.2.1
        have hy2 : m.1 - 1 < y.1 := hy.2
        omega
      have hS1 : p ∈ topOmega (precedingFirstCoords R m) ω := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hp_lt, p, hdiag p⟩, ?_⟩
        rw [hsub1, Finset.card_empty]
        exact hω
      have hS2 : p ∈ topOmega (precedingSecondCoords R m) ω := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hp_lt, p, hdiag p⟩, ?_⟩
        rw [hsub2, Finset.card_empty]
        exact hω
      have hp_mem : (p, p) ∈ trailingNeighborhood P.hN P.hN R ω (m, m) := by
        have hcand : (p, p) ∈ R.filter fun q ↦
            q.1 ∈ topOmega (precedingFirstCoords R m) ω ∧
            q.2 ∈ topOmega (precedingSecondCoords R m) ω :=
          Finset.mem_filter.mpr ⟨hdiag p, hS1, hS2⟩
        rw [trailingNeighborhood_def]
        dsimp only
        rw [ite_eq_left ⟨(p, p), hcand⟩]
        exact hcand
      have hcost := dpCost_le_of_mem_trailingNeighborhood P P R ω q₁ q₂Interp hp_mem
      have hplt : p.1 < k := by change m.1 - 1 < k; omega
      rw [ih p.1 hplt p rfl, adjSegmentEnergy_diag_self P R hp_lt hself, zero_add] at hcost
      exact hcost

/-- When `P₁ = P₂ = P`, `q₁ l = q₂Interp (P.pts l)`, `R` contains the grid diagonal, and `1 ≤ ω`,
Procedure `DP` attains zero cost at `(N - 1, N - 1)`. -/
theorem adjPathEnergy_dpBacktrackChain_diag_self {d N : ℕ} (P : UnitPartition N)
    (R : Finset (Fin N × Fin N)) {ω : ℕ} (hω : 1 ≤ ω)
    {q₁ : Fin N → EuclideanSpace ℝ (Fin d)} {q₂Interp : ℝ → EuclideanSpace ℝ (Fin d)}
    (hR : IsValidGridSet P.hN P.hN R) (hdiag : ∀ m : Fin N, (m, m) ∈ R)
    (hself : ∀ m : Fin N, q₁ m = q₂Interp (P.pts m)) :
    adjPathEnergy P P q₁ q₂Interp (dpBacktrackChain P P R ω q₁ q₂Interp hR) = 0 := by
  rw [adjPathEnergy_dpBacktrackChain_eq_dpCost]
  exact dpCost_diag_self_eq_zero P R hω hdiag hself ⟨N - 1, by have := P.hN; omega⟩

/-- When `P₁ = P₂ = P`, `q₁ l = q₂Interp (P.pts l)`, `R` contains the grid diagonal, and `1 ≤ ω`,
every step of `dpBacktrackChain` stays on the diagonal `(k, k)` by diagonal tie-breaking, so
`optDiffeom P P R ω q₁ q₂Interp m = P.pts m` for every node `m`. -/
theorem optDiffeom_diag_self {d N : ℕ} (P : UnitPartition N)
    (R : Finset (Fin N × Fin N)) {ω : ℕ} (hω : 1 ≤ ω)
    {q₁ : Fin N → EuclideanSpace ℝ (Fin d)} {q₂Interp : ℝ → EuclideanSpace ℝ (Fin d)}
    (hR : IsValidGridSet P.hN P.hN R) (hdiag : ∀ m : Fin N, (m, m) ∈ R)
    (hself : ∀ m : Fin N, q₁ m = q₂Interp (P.pts m)) (m : Fin N) :
    optDiffeom P P R ω q₁ q₂Interp m = P.pts m := by
  let c := dpBacktrackChain P P R ω q₁ q₂Interp hR
  have hdiag_verts : ∀ s : Fin (c.numInterior + 2), (c.verts s).1 = (c.verts s).2 := by
    intro s
    refine Fin.reverseInduction (motive := fun s ↦ (c.verts s).1 = (c.verts s).2) ?_ ?_ s
    · rw [c.verts_last]; rfl
    · intro i hi
      have hparent := dpBacktrackChain_step_eq_dpParent P P R ω q₁ q₂Interp hR i
      have hsucc_pos : 0 < (c.verts i.succ).1.1 := by
        have hs0 : (0 : Fin (c.numInterior + 2)) < i.succ := Fin.succ_pos i
        have hlt : (c.verts 0).1 < (c.verts i.succ).1 := c.strictMono_fst hs0
        rw [c.verts_zero] at hlt
        exact hlt
      let k : Fin N := ⟨(c.verts i.succ).1.1 - 1, by omega⟩
      have hsub : (precedingFirstCoords R (c.verts i.succ).1).filter (fun y ↦ k < y) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro y hy
        rw [Finset.mem_filter, precedingFirstCoords, Finset.mem_filter] at hy
        have hy1 : y.1 < (c.verts i.succ).1.1 := hy.1.2.1
        have hy2 : (c.verts i.succ).1.1 - 1 < y.1 := hy.2
        omega
      have hk_top : k ∈ topOmega (precedingFirstCoords R (c.verts i.succ).1) ω := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Fin.lt_def.mpr (by dsimp [k]; omega), k, hdiag k⟩, ?_⟩
        rw [hsub, Finset.card_empty]
        exact hω
      have hk_mem : (k, k) ∈ trailingNeighborhood P.hN P.hN R ω (c.verts i.succ) := by
        have htop2 : k ∈ topOmega (precedingSecondCoords R (c.verts i.succ).2) ω := by
          rw [← hi]
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, Fin.lt_def.mpr (by dsimp [k]; omega), k, hdiag k⟩, ?_⟩
          have hsub2 : (precedingSecondCoords R (c.verts i.succ).1).filter
              (fun y ↦ k < y) = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro y hy
            rw [Finset.mem_filter, precedingSecondCoords, Finset.mem_filter] at hy
            have hy1 : y.1 < (c.verts i.succ).1.1 := hy.1.2.1
            have hy2 : (c.verts i.succ).1.1 - 1 < y.1 := hy.2
            omega
          rw [hsub2, Finset.card_empty]
          exact hω
        have hcand : (k, k) ∈ R.filter fun q ↦
            q.1 ∈ topOmega (precedingFirstCoords R (c.verts i.succ).1) ω ∧
            q.2 ∈ topOmega (precedingSecondCoords R (c.verts i.succ).2) ω :=
          Finset.mem_filter.mpr ⟨hdiag k, hk_top, htop2⟩
        rw [trailingNeighborhood_def]
        dsimp only
        rw [ite_eq_left ⟨(k, k), hcand⟩]
        exact hcand
      have hdiag_vert : c.verts i.succ = ((c.verts i.succ).1, (c.verts i.succ).1) :=
        Prod.ext rfl hi.symm
      have hk_min : dpCost P P R ω q₁ q₂Interp (k, k) +
          adjSegmentEnergy P P R q₁ q₂Interp (k, k) (c.verts i.succ) =
          dpCost P P R ω q₁ q₂Interp (c.verts i.succ) := by
        rw [hdiag_vert, dpCost_diag_self_eq_zero P R hω hdiag hself k,
          dpCost_diag_self_eq_zero P R hω hdiag hself (c.verts i.succ).1,
          adjSegmentEnergy_diag_self P R (mem_trailingNeighborhood hk_mem).2.1 hself, zero_add]
      rw [hparent]
      exact dpParent_diag_of_diag_minimizer P R ω q₁ q₂Interp hk_mem hk_min
  rw [optDiffeom_eq_eval_dpBacktrackChain P P R ω q₁ q₂Interp hR]
  exact GridChain.eval_eq_id_of_diag P c hdiag_verts (P.pts m)

/-- Subgrid diagonal self-alignment optimality: if `S ⊆ Fin N` contains `0`, `(m, m) ∈ R` for all
`m ∈ S`, and every vertex of `R` has both coordinates in `S`, then `dpCost` vanishes on `(m, m)`
for all `m ∈ S` whenever `1 ≤ ω` and `q₁` matches `q₂Interp` at all nodes of `P`. -/
theorem dpCost_diag_self_eq_zero_of_subgrid {d N : ℕ} (P : UnitPartition N)
    (R : Finset (Fin N × Fin N)) (S : Finset (Fin N)) {ω : ℕ} (hω : 1 ≤ ω)
    {q₁ : Fin N → EuclideanSpace ℝ (Fin d)} {q₂Interp : ℝ → EuclideanSpace ℝ (Fin d)}
    (hS0 : ⟨0, by have := P.hN; omega⟩ ∈ S)
    (hSdiag : ∀ m ∈ S, (m, m) ∈ R)
    (hR1 : ∀ p ∈ R, p.1 ∈ S)
    (hR2 : ∀ p ∈ R, p.2 ∈ S)
    (hself : ∀ m : Fin N, q₁ m = q₂Interp (P.pts m))
    {m : Fin N} (hmS : m ∈ S) :
    dpCost P P R ω q₁ q₂Interp (m, m) = 0 := by
  induction hk : m.1 using Nat.strong_induction_on generalizing m with
  | _ k ih =>
    by_cases hk0 : k = 0
    · have hm0 : m = ⟨0, by have := P.hN; omega⟩ := Fin.ext (hk.trans hk0)
      rw [hm0]
      exact dpCost_origin P P R ω q₁ q₂Interp
    · refine le_antisymm ?_ (dpCost_nonneg P P R ω q₁ q₂Interp (m, m))
      let Slt := S.filter (· < m)
      have hSlt : Slt.Nonempty := ⟨⟨0, by have := P.hN; omega⟩, Finset.mem_filter.mpr
        ⟨hS0, Fin.lt_def.mpr (by dsimp; omega)⟩⟩
      let p := Slt.max' hSlt
      have hp_mem_Slt : p ∈ Slt := Finset.max'_mem Slt hSlt
      have hp_S : p ∈ S := (Finset.mem_filter.mp hp_mem_Slt).1
      have hp_lt : p < m := (Finset.mem_filter.mp hp_mem_Slt).2
      have hp_max : ∀ y ∈ S, y < m → y ≤ p := fun y hyS hym ↦
        Finset.le_max' Slt y (Finset.mem_filter.mpr ⟨hyS, hym⟩)
      have hsub1 : (precedingFirstCoords R m).filter (fun y ↦ p < y) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro y hy
        rw [Finset.mem_filter, precedingFirstCoords, Finset.mem_filter] at hy
        rcases hy with ⟨⟨_, hy_lt, b, hR⟩, hpy⟩
        exact absurd (hp_max y (hR1 (y, b) hR) hy_lt) (not_le.mpr hpy)
      have hsub2 : (precedingSecondCoords R m).filter (fun y ↦ p < y) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro y hy
        rw [Finset.mem_filter, precedingSecondCoords, Finset.mem_filter] at hy
        rcases hy with ⟨⟨_, hy_lt, a, hR⟩, hpy⟩
        exact absurd (hp_max y (hR2 (a, y) hR) hy_lt) (not_le.mpr hpy)
      have hS1 : p ∈ topOmega (precedingFirstCoords R m) ω := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hp_lt, p, hSdiag p hp_S⟩, ?_⟩
        rw [hsub1, Finset.card_empty]
        exact hω
      have hS2 : p ∈ topOmega (precedingSecondCoords R m) ω := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hp_lt, p, hSdiag p hp_S⟩, ?_⟩
        rw [hsub2, Finset.card_empty]
        exact hω
      have hp_mem : (p, p) ∈ trailingNeighborhood P.hN P.hN R ω (m, m) := by
        have hcand : (p, p) ∈ R.filter fun q ↦
            q.1 ∈ topOmega (precedingFirstCoords R m) ω ∧
            q.2 ∈ topOmega (precedingSecondCoords R m) ω :=
          Finset.mem_filter.mpr ⟨hSdiag p hp_S, hS1, hS2⟩
        rw [trailingNeighborhood_def]
        dsimp only
        rw [ite_eq_left ⟨(p, p), hcand⟩]
        exact hcand
      have hcost := dpCost_le_of_mem_trailingNeighborhood P P R ω q₁ q₂Interp hp_mem
      have hplt : p.1 < k := by rw [← hk]; exact Fin.lt_def.mp hp_lt
      rw [ih p.1 hplt hp_S rfl, adjSegmentEnergy_diag_self P R hp_lt hself, zero_add] at hcost
      exact hcost

/-- Subgrid diagonal backtracking invariance: under the hypotheses of
`dpCost_diag_self_eq_zero_of_subgrid`, every vertex of `dpBacktrackChain P P R ω q₁ q₂Interp hR`
lies on the grid diagonal. -/
theorem dpBacktrackChain_diag_of_subgrid {d N : ℕ} (P : UnitPartition N)
    (R : Finset (Fin N × Fin N)) (S : Finset (Fin N)) {ω : ℕ} (hω : 1 ≤ ω)
    {q₁ : Fin N → EuclideanSpace ℝ (Fin d)} {q₂Interp : ℝ → EuclideanSpace ℝ (Fin d)}
    (hR : IsValidGridSet P.hN P.hN R)
    (hS0 : ⟨0, by have := P.hN; omega⟩ ∈ S)
    (hSdiag : ∀ m ∈ S, (m, m) ∈ R)
    (hR1 : ∀ p ∈ R, p.1 ∈ S)
    (hR2 : ∀ p ∈ R, p.2 ∈ S)
    (hself : ∀ m : Fin N, q₁ m = q₂Interp (P.pts m))
    (s : Fin ((dpBacktrackChain P P R ω q₁ q₂Interp hR).numInterior + 2)) :
    ((dpBacktrackChain P P R ω q₁ q₂Interp hR).verts s).1 =
      ((dpBacktrackChain P P R ω q₁ q₂Interp hR).verts s).2 := by
  let c := dpBacktrackChain P P R ω q₁ q₂Interp hR
  change (c.verts s).1 = (c.verts s).2
  refine Fin.reverseInduction (motive := fun s ↦ (c.verts s).1 = (c.verts s).2) ?_ ?_ s
  · rw [c.verts_last]; rfl
  · intro i hi
    have hparent := dpBacktrackChain_step_eq_dpParent P P R ω q₁ q₂Interp hR i
    have hsucc_pos : 0 < (c.verts i.succ).1.1 := by
      have hs0 : (0 : Fin (c.numInterior + 2)) < i.succ := Fin.succ_pos i
      have hlt : (c.verts 0).1 < (c.verts i.succ).1 := c.strictMono_fst hs0
      rw [c.verts_zero] at hlt
      exact hlt
    have hsucc_S : (c.verts i.succ).1 ∈ S := hR1 _ (c.verts_mem i.succ)
    let Slt := S.filter (· < (c.verts i.succ).1)
    have hSlt : Slt.Nonempty := ⟨⟨0, by have := P.hN; omega⟩, Finset.mem_filter.mpr
      ⟨hS0, Fin.lt_def.mpr hsucc_pos⟩⟩
    let k := Slt.max' hSlt
    have hk_mem_Slt : k ∈ Slt := Finset.max'_mem Slt hSlt
    have hk_S : k ∈ S := (Finset.mem_filter.mp hk_mem_Slt).1
    have hk_lt : k < (c.verts i.succ).1 := (Finset.mem_filter.mp hk_mem_Slt).2
    have hk_max : ∀ y ∈ S, y < (c.verts i.succ).1 → y ≤ k := fun y hyS hym ↦
      Finset.le_max' Slt y (Finset.mem_filter.mpr ⟨hyS, hym⟩)
    have hsub : (precedingFirstCoords R (c.verts i.succ).1).filter (fun y ↦ k < y) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro y hy
      rw [Finset.mem_filter, precedingFirstCoords, Finset.mem_filter] at hy
      rcases hy with ⟨⟨_, hy_lt, b, hRb⟩, hky⟩
      exact absurd (hk_max y (hR1 (y, b) hRb) hy_lt) (not_le.mpr hky)
    have hk_top : k ∈ topOmega (precedingFirstCoords R (c.verts i.succ).1) ω := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hk_lt, k, hSdiag k hk_S⟩, ?_⟩
      rw [hsub, Finset.card_empty]
      exact hω
    have hk_mem : (k, k) ∈ trailingNeighborhood P.hN P.hN R ω (c.verts i.succ) := by
      have htop2 : k ∈ topOmega (precedingSecondCoords R (c.verts i.succ).2) ω := by
        rw [← hi]
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hk_lt, k, hSdiag k hk_S⟩, ?_⟩
        have hsub2 : (precedingSecondCoords R (c.verts i.succ).1).filter
            (fun y ↦ k < y) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro y hy
          rw [Finset.mem_filter, precedingSecondCoords, Finset.mem_filter] at hy
          rcases hy with ⟨⟨_, hy_lt, a, hRa⟩, hky⟩
          exact absurd (hk_max y (hR2 (a, y) hRa) hy_lt) (not_le.mpr hky)
        rw [hsub2, Finset.card_empty]
        exact hω
      have hcand : (k, k) ∈ R.filter fun q ↦
          q.1 ∈ topOmega (precedingFirstCoords R (c.verts i.succ).1) ω ∧
          q.2 ∈ topOmega (precedingSecondCoords R (c.verts i.succ).2) ω :=
        Finset.mem_filter.mpr ⟨hSdiag k hk_S, hk_top, htop2⟩
      rw [trailingNeighborhood_def]
      dsimp only
      rw [ite_eq_left ⟨(k, k), hcand⟩]
      exact hcand
    have hdiag_vert : c.verts i.succ = ((c.verts i.succ).1, (c.verts i.succ).1) :=
      Prod.ext rfl hi.symm
    have hk_min : dpCost P P R ω q₁ q₂Interp (k, k) +
        adjSegmentEnergy P P R q₁ q₂Interp (k, k) (c.verts i.succ) =
        dpCost P P R ω q₁ q₂Interp (c.verts i.succ) := by
      rw [hdiag_vert,
        dpCost_diag_self_eq_zero_of_subgrid P R S hω hS0 hSdiag hR1 hR2 hself hk_S,
        dpCost_diag_self_eq_zero_of_subgrid P R S hω hS0 hSdiag hR1 hR2 hself hsucc_S,
        adjSegmentEnergy_diag_self P R (mem_trailingNeighborhood hk_mem).2.1 hself, zero_add]
    rw [hparent]
    exact dpParent_diag_of_diag_minimizer P R ω q₁ q₂Interp hk_mem hk_min

end Papers.arxiv_2409_19380
