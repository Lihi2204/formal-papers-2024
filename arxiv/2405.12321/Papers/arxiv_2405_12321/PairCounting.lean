module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaston A. Brouwer, Jonathan Joe,
   Abby A. Noble, Matt Noble, "Problems on the Triangular Lattice", arXiv:2405.12321 (v1),
   https://arxiv.org/abs/2405.12321v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2405_12321.Defs

import Papers.arxiv_2405_12321.SeparationRegions

/-!
# Pair Extension Counts and 60°-120° Rhombi in the Triangular Lattice

Formalization of Section 3 of Gaston A. Brouwer, Jonathan Joe, Abby A. Noble, and Matt Noble,
*Problems on the Triangular Lattice* (`arXiv:2405.12321v1`), in `EuclideanSpace ℝ (Fin 2)`:
pair extension counts $a_0(n), a_1(n), a_2(n)$, Euclidean $60^\circ$–$120^\circ$ rhombi,
minimal containment in $T_k$, upright subtriangle decomposition, and closed-form formulas.

## Main declarations

* `pairEquilateralCount`, `pairEquilateralCount_le_two`,
  `Papers.arxiv_2405_12321.pairCountByExt`, `Papers.arxiv_2405_12321.pairCountZero`,
  `Papers.arxiv_2405_12321.pairCountOne`, `Papers.arxiv_2405_12321.pairCountTwo`
* `Papers.arxiv_2405_12321.pairCountZero_add_one_add_two`,
  `Papers.arxiv_2405_12321.pairCountOne_add_two_mul_pairCountTwo`,
  `Papers.arxiv_2405_12321.pairCountZero_four`, `Papers.arxiv_2405_12321.pairCountOne_four`,
  `Papers.arxiv_2405_12321.pairCountTwo_four`
* `Papers.arxiv_2405_12321.IsSixtyRhombusWithObtuse`, `Papers.arxiv_2405_12321.IsSixtyRhombus`,
  `Papers.arxiv_2405_12321.sixtyRhombiIn`, `Papers.arxiv_2405_12321.card_sixtyRhombiIn`
* `IsMinimallyContainedRhombus`, `minimalRhombusCount`,
  `Papers.arxiv_2405_12321.triangularSideMidpoints`,
  `Papers.arxiv_2405_12321.obtuse_mem_triangularSideMidpoints_of_minimal`,
  `Papers.arxiv_2405_12321.minimalRhombusCount_of_odd`,
  `Papers.arxiv_2405_12321.minimalRhombusCount_of_even`
* `Papers.arxiv_2405_12321.subtriangleMultiplicity`,
  `Papers.arxiv_2405_12321.pairCountTwo_eq_sum_minimalRhombusCount`,
  `Papers.arxiv_2405_12321.pairCountTwo_of_odd`, `Papers.arxiv_2405_12321.pairCountTwo_of_even`,
  `Papers.arxiv_2405_12321.pairCountOne_of_odd`, `Papers.arxiv_2405_12321.pairCountOne_of_even`,
  `Papers.arxiv_2405_12321.pairCountZero_eq_pairCountTwo`,
  `Papers.arxiv_2405_12321.nonempty_equiv_zeroPairs_twoPairs`

## Source correspondence

* Section 3 (`lines 315–345`): $a_0(n), a_1(n), a_2(n)$, $T_4$ warmup, and $60^\circ$–$120^\circ$
  rhombi $|\mathcal{R}_n| = a_2(n)$.
* Lemma 3.1 (`\label{midpointtheorem}`, `lines 349–364`):
  `Papers.arxiv_2405_12321.obtuse_mem_triangularSideMidpoints_of_minimal`.
* Lemma 3.2 (`\label{mofncount}`, `lines 368–374`):
  `minimalRhombusCount_of_odd`, `minimalRhombusCount_of_even`.
* Theorem 3.3 (`\label{paircounttheorem}`, `lines 386–394`):
  `Papers.arxiv_2405_12321.pairCountTwo_of_odd`, `Papers.arxiv_2405_12321.pairCountTwo_of_even`.
* Theorem 3.4 (`\label{paircounttheorempart2}`, `lines 399–403`):
  `Papers.arxiv_2405_12321.pairCountOne_of_odd`, `Papers.arxiv_2405_12321.pairCountOne_of_even`.
* Theorem 3.5 (`\label{paircounttheorempart3}`, `lines 406–415`):
  `Papers.arxiv_2405_12321.pairCountZero_eq_pairCountTwo`,
  `Papers.arxiv_2405_12321.nonempty_equiv_zeroPairs_twoPairs`.
-/

@[expose] public section

open scoped Finset EuclideanGeometry RealInnerProductSpace

namespace Papers.arxiv_2405_12321

/-! ### Pair extension counts $a_0(n), a_1(n), a_2(n)$ and incidence identities -/

/-- Number of equilateral $3$-subsets in $T_n$ containing the point set $P$. -/
noncomputable def pairEquilateralCount (n : ℕ) (P : Finset (EuclideanSpace ℝ (Fin 2))) : ℕ := by
  classical exact #((equilateralHyperedges n).filter (P ⊆ ·))

/-- Definitional unfolding of `Combinatorics.Grid.pairEquilateralCount`. -/
theorem pairEquilateralCount_def (n : ℕ) (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    pairEquilateralCount n P = by
      classical exact #((equilateralHyperedges n).filter (P ⊆ ·)) := rfl

private def pairCoordsEquilateralCount (n : ℕ) (Q : Finset (ℤ × ℤ)) : ℕ :=
  #((equilateralCoordsHyperedges n).filter (Q ⊆ ·))

private lemma latticeRotCCW_ne_latticeRotCW {p q : ℤ × ℤ} (hpq : p ≠ q) :
    latticeRotCCW p q ≠ latticeRotCW p q := by
  intro h; apply hpq
  have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
  simp only [latticeRotCCW_fst, latticeRotCCW_snd, latticeRotCW_fst, latticeRotCW_snd] at h1 h2
  exact Prod.ext (by omega) (by omega)

private lemma eq_latticeRot_of_isEquilateralCoords {S : Finset (ℤ × ℤ)} {p q : ℤ × ℤ}
    (hS : IsEquilateralCoords S) (hpq : p ≠ q) (hp : p ∈ S) (hq : q ∈ S) :
    S = {p, q, latticeRotCCW p q} ∨ S = {p, q, latticeRotCW p q} := by
  rcases isEquilateralTriple_iff_exists_dist_pos.mp
    (isEquilateralTriple_map_triangularPoint_iff.mpr hS) with ⟨hcard, r, _, hdist⟩
  rw [Finset.card_map] at hcard
  have hsub : {p, q} ⊆ S := fun x hx ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hsdiff : #(S \ {p, q}) = 1 := by
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_pair hpq, hcard]
  rcases Finset.card_eq_one.mp hsdiff with ⟨z, hz⟩
  have hzm : z ∈ S \ {p, q} := hz ▸ Finset.mem_singleton_self z
  rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hzm
  rcases hzm with ⟨hz_mem, hzp, hzq⟩
  have hS_eq : S = {p, q, z} := by
    ext w; have hw : w ∈ S \ {p, q} ↔ w = z := by rw [hz, Finset.mem_singleton]
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hw ⊢
    exact ⟨fun hwS ↦ if hwp : w = p then Or.inl hwp else if hwq : w = q then Or.inr (Or.inl hwq)
      else Or.inr (Or.inr (hw.mp ⟨hwS, by tauto⟩)),
      fun h ↦ by rcases h with rfl | rfl | rfl; exacts [hp, hq, hz_mem]⟩
  have hdpq : dist (triangularPoint p) (triangularPoint q) = r :=
    hdist _ (Finset.mem_map_of_mem _ hp) _ (Finset.mem_map_of_mem _ hq)
      (triangularPoint_injective.ne hpq)
  have hdpz : dist (triangularPoint p) (triangularPoint z) =
      dist (triangularPoint p) (triangularPoint q) :=
    hdpq ▸ hdist _ (Finset.mem_map_of_mem _ hp) _ (Finset.mem_map_of_mem _ hz_mem)
      (triangularPoint_injective.ne (Ne.symm hzp))
  have hdqz : dist (triangularPoint q) (triangularPoint z) =
      dist (triangularPoint p) (triangularPoint q) :=
    hdpq ▸ hdist _ (Finset.mem_map_of_mem _ hq) _ (Finset.mem_map_of_mem _ hz_mem)
      (triangularPoint_injective.ne (Ne.symm hzq))
  rcases (dist_triangularPoint_eq_iff_latticeRot hpq).mp ⟨hdpz, hdqz⟩ with hccw | hcw
  · exact Or.inl (by rw [hS_eq, triangularPoint_inj.mp hccw])
  · exact Or.inr (by rw [hS_eq, triangularPoint_inj.mp hcw])

private lemma mem_filter_equilateralCoords_triple {n : ℕ} {p q z : ℤ × ℤ}
    (hp : p ∈ triangularRowCoords n) (hq : q ∈ triangularRowCoords n)
    (hEq : IsEquilateralCoords {p, q, z}) :
    ({p, q, z} : Finset (ℤ × ℤ)) ∈ (equilateralCoordsHyperedges n).filter ({p, q} ⊆ ·) ↔
      z ∈ triangularRowCoords n := by
  rw [Finset.mem_filter, mem_equilateralCoordsHyperedges]
  refine ⟨fun h ↦ h.1.1 (by simp), fun hz ↦ ⟨⟨fun w hw ↦ ?_, hEq⟩, fun w hw ↦ ?_⟩⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> assumption
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hw; rcases hw with rfl | rfl <;> simp

private lemma pairCoordsEquilateralCount_pair {n : ℕ} {p q : ℤ × ℤ} (hpq : p ≠ q)
    (hp : p ∈ triangularRowCoords n) (hq : q ∈ triangularRowCoords n) :
    pairCoordsEquilateralCount n {p, q} =
      (if latticeRotCCW p q ∈ triangularRowCoords n then 1 else 0) +
        (if latticeRotCW p q ∈ triangularRowCoords n then 1 else 0) := by
  classical
  let s₁ : Finset (ℤ × ℤ) := {p, q, latticeRotCCW p q}
  let s₂ : Finset (ℤ × ℤ) := {p, q, latticeRotCW p q}
  have hs₁₂ : s₁ ≠ s₂ := fun h ↦ by
    have hm : latticeRotCCW p q ∈ s₂ := h ▸ by simp [s₁]
    simp only [s₂, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h1 | h2 | h3
    exacts [latticeRotCCW_ne_left hpq h1, latticeRotCCW_ne_right hpq h2,
      latticeRotCCW_ne_latticeRotCW hpq h3]
  have hs₁_mem := mem_filter_equilateralCoords_triple hp hq
    (isEquilateralCoords_iff_ccw.mpr ⟨p, q, hpq, rfl⟩)
  have hs₂_mem := mem_filter_equilateralCoords_triple hp hq
    ((isEquilateralCoords_def _).mpr ⟨p, q, hpq, Or.inr rfl⟩)
  have hsub : (equilateralCoordsHyperedges n).filter ({p, q} ⊆ ·) =
      ({s₁, s₂} : Finset (Finset (ℤ × ℤ))).filter
        (· ∈ (equilateralCoordsHyperedges n).filter ({p, q} ⊆ ·)) := by
    ext S; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun h ↦ ⟨eq_latticeRot_of_isEquilateralCoords
      (mem_equilateralCoordsHyperedges.mp h.1).2 hpq (h.2 (Finset.mem_insert_self p _))
      (h.2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self q))), h⟩, fun h ↦ h.2⟩
  rw [pairCoordsEquilateralCount, hsub, Finset.card_filter, Finset.sum_pair hs₁₂]
  simp only [s₁, s₂, hs₁_mem, hs₂_mem]

private lemma pairEquilateralCount_map_triangularPoint (n : ℕ) (Q : Finset (ℤ × ℤ)) :
    pairEquilateralCount n (Q.map ⟨triangularPoint, triangularPoint_injective⟩) =
      pairCoordsEquilateralCount n Q := by
  classical
  rw [pairEquilateralCount_def, equilateralHyperedges_def, pairCoordsEquilateralCount]; symm
  refine Finset.card_nbij (fun S ↦ S.map ⟨triangularPoint, triangularPoint_injective⟩)
    (fun S hS ↦ ?_) (fun a _ b _ h ↦ by dsimp only at h; exact Finset.map_inj.mp h)
    (fun E hE ↦ ?_)
  · rw [Finset.mem_coe, Finset.mem_filter] at hS ⊢
    exact ⟨Finset.mem_map_of_mem _ hS.1, Finset.map_subset_map.mpr hS.2⟩
  · rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_map] at hE
    rcases hE with ⟨⟨S, hS, rfl⟩, hsub⟩
    exact ⟨S, Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨hS, Finset.map_subset_map.mp hsub⟩), rfl⟩

/-- Every $2$-element subset of $T_n$ belongs to at most two equilateral triples in $T_n$. -/
theorem pairEquilateralCount_le_two {n : ℕ} {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hP : P ∈ (triangularRowLattice n).powersetCard 2) : pairEquilateralCount n P ≤ 2 := by
  classical
  rw [Finset.mem_powersetCard] at hP
  rcases Finset.card_eq_two.mp hP.2 with ⟨x, y, hxy, rfl⟩
  rcases mem_triangularRowLattice.mp (hP.1 (Finset.mem_insert_self x _)) with ⟨p, hp, rfl⟩
  rcases mem_triangularRowLattice.mp
    (hP.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))) with ⟨q, hq, rfl⟩
  have hpq : p ≠ q := fun h ↦ hxy (congrArg triangularPoint h)
  have hmap : ({p, q} : Finset (ℤ × ℤ)).map ⟨triangularPoint, triangularPoint_injective⟩ =
      {triangularPoint p, triangularPoint q} := by simp
  rw [← hmap, pairEquilateralCount_map_triangularPoint, pairCoordsEquilateralCount_pair hpq hp hq]
  split_ifs <;> omega

/-- Number of $2$-element subsets of $T_n$ belonging to exactly $i$ equilateral triples in $T_n$. -/
noncomputable def pairCountByExt (i n : ℕ) : ℕ := by
  classical
  exact #(((triangularRowLattice n).powersetCard 2).filter fun P ↦ pairEquilateralCount n P = i)

/-- Definitional unfolding of `Combinatorics.Grid.pairCountByExt`. -/
theorem pairCountByExt_def (i n : ℕ) :
    pairCountByExt i n = by
      classical
      exact #(((triangularRowLattice n).powersetCard 2).filter
        fun P ↦ pairEquilateralCount n P = i) := rfl

/-- Number $a_0(n)$ of point pairs in $T_n$ extending to zero equilateral triangles in $T_n$. -/
noncomputable def pairCountZero (n : ℕ) : ℕ := pairCountByExt 0 n
/-- Definitional unfolding of `Combinatorics.Grid.pairCountZero`. -/
theorem pairCountZero_def (n : ℕ) : pairCountZero n = pairCountByExt 0 n := rfl
/-- Number $a_1(n)$ of point pairs in $T_n$ extending to one equilateral triangle in $T_n$. -/
noncomputable def pairCountOne (n : ℕ) : ℕ := pairCountByExt 1 n
/-- Definitional unfolding of `Combinatorics.Grid.pairCountOne`. -/
theorem pairCountOne_def (n : ℕ) : pairCountOne n = pairCountByExt 1 n := rfl
/-- Number $a_2(n)$ of point pairs in $T_n$ extending to two equilateral triangles in $T_n$. -/
noncomputable def pairCountTwo (n : ℕ) : ℕ := pairCountByExt 2 n
/-- Definitional unfolding of `Combinatorics.Grid.pairCountTwo`. -/
theorem pairCountTwo_def (n : ℕ) : pairCountTwo n = pairCountByExt 2 n := rfl

private def pairCoordsCountByExt (i n : ℕ) : ℕ :=
  #(((triangularRowCoords n).powersetCard 2).filter fun Q ↦ pairCoordsEquilateralCount n Q = i)

private lemma pairCountByExt_eq_pairCoordsCountByExt (i n : ℕ) :
    pairCountByExt i n = pairCoordsCountByExt i n := by
  classical
  rw [pairCountByExt_def, pairCoordsCountByExt, triangularRowLattice_def]; symm
  refine Finset.card_nbij (fun Q ↦ Q.map ⟨triangularPoint, triangularPoint_injective⟩)
    (fun Q hQ ↦ ?_) (fun a _ b _ h ↦ by dsimp only at h; exact Finset.map_inj.mp h)
    (fun P hP ↦ ?_)
  · rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hQ ⊢
    refine ⟨⟨Finset.map_subset_map.mpr hQ.1.1, by rw [Finset.card_map, hQ.1.2]⟩, ?_⟩
    rw [pairEquilateralCount_map_triangularPoint, hQ.2]
  · rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hP
    let f : ℤ × ℤ ↪ EuclideanSpace ℝ (Fin 2) := ⟨triangularPoint, triangularPoint_injective⟩
    rcases Finset.subset_map_iff.mp hP.1.1 with ⟨Q, hQsub, hQmap⟩
    refine ⟨Q, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨hQsub, ?_⟩, ?_⟩), hQmap.symm⟩
    · have hc : #(Q.map f) = #Q := Finset.card_map f
      rw [← hc, ← hQmap, hP.1.2]
    · rw [← pairEquilateralCount_map_triangularPoint n Q, ← hQmap, hP.2]

/-- Partition identity $a_0(n) + a_1(n) + a_2(n) = \gamma(n)$ over all point pairs of $T_n$. -/
theorem pairCountZero_add_one_add_two (n : ℕ) :
    pairCountZero n + pairCountOne n + pairCountTwo n = triangularPairCount n := by
  classical
  rw [pairCountZero_def, pairCountOne_def, pairCountTwo_def, pairCountByExt_def,
    pairCountByExt_def, pairCountByExt_def, triangularPairCount_def, ← Finset.card_powersetCard]
  let pairs := (triangularRowLattice n).powersetCard 2
  have hsum : ∀ P ∈ pairs, (if pairEquilateralCount n P = 0 then 1 else 0) +
      (if pairEquilateralCount n P = 1 then 1 else 0) +
      (if pairEquilateralCount n P = 2 then 1 else 0) = 1 := fun P hP ↦ by
    have hle := pairEquilateralCount_le_two hP; split_ifs <;> omega
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact (Finset.sum_congr rfl hsum).trans (by rw [Finset.sum_const, smul_eq_mul, mul_one])

/-- Double-counting identity $a_1(n) + 2 a_2(n) = 3 \alpha(n)$ between pair extensions and
equilateral triangles in $T_n$. -/
theorem pairCountOne_add_two_mul_pairCountTwo (n : ℕ) :
    pairCountOne n + 2 * pairCountTwo n = 3 * triangularEquilateralCount n := by
  classical
  rw [pairCountOne_def, pairCountTwo_def, pairCountByExt_def, pairCountByExt_def,
    triangularEquilateralCount_def]
  let pairs := (triangularRowLattice n).powersetCard 2; let edges := equilateralHyperedges n
  have hleft : #(pairs.filter fun P ↦ pairEquilateralCount n P = 1) +
      2 * #(pairs.filter fun P ↦ pairEquilateralCount n P = 2) =
      ∑ P ∈ pairs, ∑ E ∈ edges, if P ⊆ E then 1 else 0 := by
    simp only [Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun P hP ↦ ?_
    have hle := pairEquilateralCount_le_two hP
    have hcard : (∑ E ∈ edges, if P ⊆ E then 1 else 0) = pairEquilateralCount n P := by
      rw [pairEquilateralCount_def]; simp [edges]
    rw [hcard]; split_ifs <;> omega
  have hright : (∑ E ∈ edges, ∑ P ∈ pairs, if P ⊆ E then 1 else 0) = 3 * #edges := by
    have hE_sum : ∀ E ∈ edges, (∑ P ∈ pairs, if P ⊆ E then 1 else 0) = 3 := fun E hE ↦ by
      rw [mem_equilateralHyperedges] at hE
      have hfilt : pairs.filter (· ⊆ E) = E.powersetCard 2 := by
        ext P; simp only [pairs, Finset.mem_filter, Finset.mem_powersetCard]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h1.2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1.trans hE.1, h2⟩, h1⟩⟩
      rw [← Finset.card_filter, hfilt, Finset.card_powersetCard, hE.2.card_eq_three]; decide
    rw [Finset.sum_congr rfl hE_sum, Finset.sum_const, smul_eq_mul, mul_comm]
  exact hleft.trans ((Finset.sum_comm).trans hright)

/-! ### Euclidean $60^\circ$–$120^\circ$ rhombi and minimal containment in $T_k$ -/

/-- Predicate that `R` is the $4$-vertex set of a $60^\circ$–$120^\circ$ Euclidean rhombus whose
short diagonal joins the obtuse vertices `b₁` and `b₂`. -/
def IsSixtyRhombusWithObtuse (R : Finset (EuclideanSpace ℝ (Fin 2)))
    (b₁ b₂ : EuclideanSpace ℝ (Fin 2)) : Prop :=
  b₁ ≠ b₂ ∧ ∃ (a₁ a₂ : EuclideanSpace ℝ (Fin 2))
    (E₁ E₂ : Finset (EuclideanSpace ℝ (Fin 2))),
    a₁ ≠ a₂ ∧ IsEquilateralTriple E₁ ∧ IsEquilateralTriple E₂ ∧
      (E₁ : Set (EuclideanSpace ℝ (Fin 2))) = {b₁, b₂, a₁} ∧
      (E₂ : Set (EuclideanSpace ℝ (Fin 2))) = {b₁, b₂, a₂} ∧
      (R : Set (EuclideanSpace ℝ (Fin 2))) = {b₁, b₂, a₁, a₂}

/-- Definitional unfolding of `Combinatorics.Grid.IsSixtyRhombusWithObtuse`. -/
theorem isSixtyRhombusWithObtuse_def (R : Finset (EuclideanSpace ℝ (Fin 2)))
    (b₁ b₂ : EuclideanSpace ℝ (Fin 2)) :
    IsSixtyRhombusWithObtuse R b₁ b₂ ↔
      b₁ ≠ b₂ ∧ ∃ (a₁ a₂ : EuclideanSpace ℝ (Fin 2))
        (E₁ E₂ : Finset (EuclideanSpace ℝ (Fin 2))),
        a₁ ≠ a₂ ∧ IsEquilateralTriple E₁ ∧ IsEquilateralTriple E₂ ∧
          (E₁ : Set (EuclideanSpace ℝ (Fin 2))) = {b₁, b₂, a₁} ∧
          (E₂ : Set (EuclideanSpace ℝ (Fin 2))) = {b₁, b₂, a₂} ∧
          (R : Set (EuclideanSpace ℝ (Fin 2))) = {b₁, b₂, a₁, a₂} := Iff.rfl

/-- Predicate that `R` is the $4$-vertex set of a Euclidean $60^\circ$–$120^\circ$ rhombus. -/
def IsSixtyRhombus (R : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∃ b₁ b₂, IsSixtyRhombusWithObtuse R b₁ b₂
/-- Definitional unfolding of `Combinatorics.Grid.IsSixtyRhombus`. -/
theorem isSixtyRhombus_def (R : Finset (EuclideanSpace ℝ (Fin 2))) :
    IsSixtyRhombus R ↔ ∃ b₁ b₂, IsSixtyRhombusWithObtuse R b₁ b₂ := Iff.rfl

private lemma dist_rotSixtyCCW_rotSixtyCW (x y : EuclideanSpace ℝ (Fin 2)) :
    dist (rotSixtyCCW x y) (rotSixtyCW x y) =
      Real.sqrt 3 * dist x y := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by positivity)
  have hsq : dist (rotSixtyCCW x y) (rotSixtyCW x y) ^ 2 =
      (Real.sqrt 3 * dist x y) ^ 2 := by
    rw [dist_eq_norm, dist_eq_norm, mul_pow, EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Fin.isValue, PiLp.sub_apply, rotSixtyCCW_apply_zero,
      rotSixtyCCW_apply_one, rotSixtyCW_apply_zero,
      rotSixtyCW_apply_one]
    nlinarith [h3]
  exact (sq_eq_sq₀ dist_nonneg (by positivity)).mp hsq

private lemma eq_rotSixty_of_isEquilateralTriple {E : Finset (EuclideanSpace ℝ (Fin 2))}
    {b₁ b₂ a : EuclideanSpace ℝ (Fin 2)} (hE : IsEquilateralTriple E) (hb : b₁ ≠ b₂)
    (hset : (E : Set (EuclideanSpace ℝ (Fin 2))) = {b₁, b₂, a}) :
    a ≠ b₁ ∧ a ≠ b₂ ∧ dist b₁ a = dist b₁ b₂ ∧ dist b₂ a = dist b₁ b₂ ∧
      (a = rotSixtyCCW b₁ b₂ ∨ a = rotSixtyCW b₁ b₂) := by
  classical
  have hcard := hE.card_eq_three
  have hab₁ : a ≠ b₁ := fun h ↦ by
    subst h; have hE' : E = {a, b₂} := Finset.coe_injective (by simp [hset, Set.pair_comm])
    have hle : #E ≤ 2 := hE' ▸ Finset.card_le_two; omega
  have hab₂ : a ≠ b₂ := fun h ↦ by
    subst h; have hE' : E = {b₁, a} := Finset.coe_injective (by simp [hset])
    have hle : #E ≤ 2 := hE' ▸ Finset.card_le_two; omega
  rcases isEquilateralTriple_iff_exists_dist_pos.mp hE with ⟨_, r, _, hdist⟩
  have hdb : dist b₁ b₂ = r := hdist b₁ (by rw [← Finset.mem_coe, hset]; simp)
    b₂ (by rw [← Finset.mem_coe, hset]; simp) hb
  have hda₁ : dist b₁ a = dist b₁ b₂ := hdb ▸ hdist b₁ (by rw [← Finset.mem_coe, hset]; simp)
    a (by rw [← Finset.mem_coe, hset]; simp) hab₁.symm
  have hda₂ : dist b₂ a = dist b₁ b₂ := hdb ▸ hdist b₂ (by rw [← Finset.mem_coe, hset]; simp)
    a (by rw [← Finset.mem_coe, hset]; simp) hab₂.symm
  exact ⟨hab₁, hab₂, hda₁, hda₂,
    (dist_eq_and_dist_eq_iff_eq_rotSixty hb).mp ⟨hda₁, hda₂⟩⟩

private lemma isSixtyRhombusWithObtuse_rotSixty_set {R : Finset (EuclideanSpace ℝ (Fin 2))}
    {b₁ b₂ : EuclideanSpace ℝ (Fin 2)} (hR : IsSixtyRhombusWithObtuse R b₁ b₂) :
    (R : Set (EuclideanSpace ℝ (Fin 2))) =
      {b₁, b₂, rotSixtyCCW b₁ b₂, rotSixtyCW b₁ b₂} := by
  rcases hR with ⟨hb, a₁, a₂, E₁, E₂, ha₁₂, hE₁, hE₂, hset₁, hset₂, hsetR⟩
  rcases (eq_rotSixty_of_isEquilateralTriple hE₁ hb hset₁).2.2.2.2 with rfl | rfl <;>
    rcases (eq_rotSixty_of_isEquilateralTriple hE₂ hb hset₂).2.2.2.2 with rfl | rfl
  · exact (ha₁₂ rfl).elim
  · exact hsetR
  · rw [hsetR]; ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  · exact (ha₁₂ rfl).elim

private lemma law_cos_fin2 (p₁ p₂ p₃ : EuclideanSpace ℝ (Fin 2)) :
    dist p₁ p₃ ^ 2 = dist p₁ p₂ ^ 2 + dist p₃ p₂ ^ 2 -
      2 * dist p₁ p₂ * dist p₃ p₂ * Real.cos (∠ p₁ p₂ p₃) := by
  have h1 : (p₁ - p₂) - (p₃ - p₂) = p₁ - p₃ := by abel
  have hsq := norm_sub_sq_real (p₁ - p₂) (p₃ - p₂); rw [h1] at hsq
  have hcos := InnerProductGeometry.cos_angle_mul_norm_mul_norm (p₁ - p₂) (p₃ - p₂)
  change Real.cos (∠ p₁ p₂ p₃) * (‖p₁ - p₂‖ * ‖p₃ - p₂‖) = ⟪p₁ - p₂, p₃ - p₂⟫ at hcos
  simp only [dist_eq_norm]; nlinarith [hsq, hcos]

private lemma angle_obtuse_of_rhombus_dists {b₁ b₂ a₁ a₂ : EuclideanSpace ℝ (Fin 2)}
    (hb : b₁ ≠ b₂) (h1 : dist b₁ a₁ = dist b₁ b₂) (h2 : dist b₁ a₂ = dist b₁ b₂)
    (hdiag : dist a₁ a₂ = Real.sqrt 3 * dist b₁ b₂) : ∠ a₁ b₁ a₂ = 2 * Real.pi / 3 := by
  have hcos_law := law_cos_fin2 a₁ b₁ a₂
  rw [dist_comm a₁ b₁, dist_comm a₂ b₁, h1, h2, hdiag] at hcos_law
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by positivity)
  have hpos : 0 < dist b₁ b₂ ^ 2 := sq_pos_of_pos (_root_.dist_pos.mpr hb)
  have hcos : Real.cos (∠ a₁ b₁ a₂) = Real.cos (2 * Real.pi / 3) := by
    rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
    have hsq : (Real.sqrt 3 * dist b₁ b₂) ^ 2 = 3 * dist b₁ b₂ ^ 2 := by nlinarith [h3]
    nlinarith
  exact Real.injOn_cos ⟨EuclideanGeometry.angle_nonneg _ _ _, EuclideanGeometry.angle_le_pi _ _ _⟩
    ⟨by positivity, by linarith [Real.pi_pos]⟩ hcos

private lemma angle_acute_of_rhombus_dists {b₁ b₂ a : EuclideanSpace ℝ (Fin 2)}
    (hb : b₁ ≠ b₂) (h1 : dist b₁ a = dist b₁ b₂) (h2 : dist b₂ a = dist b₁ b₂) :
    ∠ b₁ a b₂ = Real.pi / 3 := by
  have hcos_law := law_cos_fin2 b₁ a b₂; rw [h1, h2] at hcos_law
  have hpos : 0 < dist b₁ b₂ ^ 2 := sq_pos_of_pos (_root_.dist_pos.mpr hb)
  have hcos : Real.cos (∠ b₁ a b₂) = Real.cos (Real.pi / 3) := by
    rw [Real.cos_pi_div_three]; nlinarith
  exact Real.injOn_cos ⟨EuclideanGeometry.angle_nonneg _ _ _, EuclideanGeometry.angle_le_pi _ _ _⟩
    ⟨by positivity, by linarith [Real.pi_pos]⟩ hcos

/-- Symmetric swap of obtuse vertices in `Combinatorics.Grid.IsSixtyRhombusWithObtuse`. -/
theorem IsSixtyRhombusWithObtuse.symm {R : Finset (EuclideanSpace ℝ (Fin 2))}
    {b₁ b₂ : EuclideanSpace ℝ (Fin 2)} (hR : IsSixtyRhombusWithObtuse R b₁ b₂) :
    IsSixtyRhombusWithObtuse R b₂ b₁ := by
  rcases hR with ⟨hb, a₁, a₂, E₁, E₂, ha₁₂, hE₁, hE₂, hset₁, hset₂, hsetR⟩
  refine ⟨hb.symm, a₁, a₂, E₁, E₂, ha₁₂, hE₁, hE₂, ?_, ?_, ?_⟩ <;>
    (first | rw [hset₁] | rw [hset₂] | rw [hsetR];
     ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto)

/-- The first obtuse vertex belongs to `R`. -/
theorem IsSixtyRhombusWithObtuse.mem_left {R : Finset (EuclideanSpace ℝ (Fin 2))}
    {b₁ b₂ : EuclideanSpace ℝ (Fin 2)} (hR : IsSixtyRhombusWithObtuse R b₁ b₂) : b₁ ∈ R := by
  rcases hR with ⟨_, _, _, _, _, _, _, _, _, _, hsetR⟩; rw [← Finset.mem_coe, hsetR]; simp

/-- The second obtuse vertex belongs to `R`. -/
theorem IsSixtyRhombusWithObtuse.mem_right {R : Finset (EuclideanSpace ℝ (Fin 2))}
    {b₁ b₂ : EuclideanSpace ℝ (Fin 2)} (hR : IsSixtyRhombusWithObtuse R b₁ b₂) : b₂ ∈ R :=
  hR.symm.mem_left

/-- Positive short diagonal / side length `0 < dist b₁ b₂` for a $60^\circ$–$120^\circ$ rhombus. -/
theorem IsSixtyRhombusWithObtuse.dist_pos {R : Finset (EuclideanSpace ℝ (Fin 2))}
    {b₁ b₂ : EuclideanSpace ℝ (Fin 2)} (hR : IsSixtyRhombusWithObtuse R b₁ b₂) :
    0 < dist b₁ b₂ := _root_.dist_pos.mpr hR.1

/-- Complete metric and angular characterization of a $60^\circ$–$120^\circ$ rhombus with obtuse
diagonal `{b₁, b₂}`: all four sides equal `dist b₁ b₂ > 0`, the long diagonal has length
$\sqrt{3}\,\mathrm{dist}(b_1, b_2)$, the interior angles at `b₁, b₂` are $2\pi/3$, and the acute
angles are $\pi/3$. -/
theorem IsSixtyRhombusWithObtuse.geometry {R : Finset (EuclideanSpace ℝ (Fin 2))}
    {b₁ b₂ : EuclideanSpace ℝ (Fin 2)} (hR : IsSixtyRhombusWithObtuse R b₁ b₂) :
    ∃ a₁ a₂ : EuclideanSpace ℝ (Fin 2),
      a₁ ≠ a₂ ∧ a₁ ≠ b₁ ∧ a₁ ≠ b₂ ∧ a₂ ≠ b₁ ∧ a₂ ≠ b₂ ∧
      (R : Set (EuclideanSpace ℝ (Fin 2))) = {b₁, b₂, a₁, a₂} ∧ 0 < dist b₁ b₂ ∧
      dist b₁ a₁ = dist b₁ b₂ ∧ dist b₂ a₁ = dist b₁ b₂ ∧
      dist b₁ a₂ = dist b₁ b₂ ∧ dist b₂ a₂ = dist b₁ b₂ ∧
      dist a₁ a₂ = Real.sqrt 3 * dist b₁ b₂ ∧
      ∠ a₁ b₁ a₂ = 2 * Real.pi / 3 ∧ ∠ a₁ b₂ a₂ = 2 * Real.pi / 3 ∧
      ∠ b₁ a₁ b₂ = Real.pi / 3 ∧ ∠ b₁ a₂ b₂ = Real.pi / 3 := by
  have hb := hR.1; rcases hR with ⟨_, a₁, a₂, E₁, E₂, ha₁₂, hE₁, hE₂, hset₁, hset₂, hsetR⟩
  rcases eq_rotSixty_of_isEquilateralTriple hE₁ hb hset₁ with ⟨ha₁b₁, ha₁b₂, hd11, hd21, hrot1⟩
  rcases eq_rotSixty_of_isEquilateralTriple hE₂ hb hset₂ with ⟨ha₂b₁, ha₂b₂, hd12, hd22, hrot2⟩
  have hdiag : dist a₁ a₂ = Real.sqrt 3 * dist b₁ b₂ := by
    rcases hrot1 with h1 | h1 <;> rcases hrot2 with h2 | h2
    · exact (ha₁₂ (h1.trans h2.symm)).elim
    · rw [h1, h2]; exact dist_rotSixtyCCW_rotSixtyCW b₁ b₂
    · rw [h1, h2, dist_comm]; exact dist_rotSixtyCCW_rotSixtyCW b₁ b₂
    · exact (ha₁₂ (h1.trans h2.symm)).elim
  exact ⟨a₁, a₂, ha₁₂, ha₁b₁, ha₁b₂, ha₂b₁, ha₂b₂, hsetR, _root_.dist_pos.mpr hb,
    hd11, hd21, hd12, hd22, hdiag, angle_obtuse_of_rhombus_dists hb hd11 hd12 hdiag,
    angle_obtuse_of_rhombus_dists hb.symm (hd21.trans (dist_comm _ _))
      (hd22.trans (dist_comm _ _)) (hdiag.trans (congrArg (Real.sqrt 3 * ·) (dist_comm _ _))),
    angle_acute_of_rhombus_dists hb hd11 hd21, angle_acute_of_rhombus_dists hb hd12 hd22⟩

/-- Every $60^\circ$–$120^\circ$ rhombus with given obtuse diagonal has cardinality $4$. -/
theorem IsSixtyRhombusWithObtuse.card_eq_four {R : Finset (EuclideanSpace ℝ (Fin 2))}
    {b₁ b₂ : EuclideanSpace ℝ (Fin 2)} (hR : IsSixtyRhombusWithObtuse R b₁ b₂) : #R = 4 := by
  classical
  rcases hR.geometry with ⟨a₁, a₂, ha₁₂, ha₁b₁, ha₁b₂, ha₂b₁, ha₂b₂, hset, _⟩
  have hR_eq : R = {b₁, b₂, a₁, a₂} := Finset.coe_injective (by simp [hset])
  rw [hR_eq, Finset.card_insert_of_notMem (by simp [hR.1, ha₁b₁.symm, ha₂b₁.symm]),
    Finset.card_insert_of_notMem (by simp [ha₁b₂.symm, ha₂b₂.symm]), Finset.card_pair ha₁₂]

/-- Every $60^\circ$–$120^\circ$ rhombus has cardinality $4$. -/
theorem IsSixtyRhombus.card_eq_four {R : Finset (EuclideanSpace ℝ (Fin 2))}
    (hR : IsSixtyRhombus R) : #R = 4 := by rcases hR with ⟨b₁, b₂, h⟩; exact h.card_eq_four

private lemma rhombus_dist_cases {R : Finset (EuclideanSpace ℝ (Fin 2))}
    {b₁ b₂ a₁ a₂ x y : EuclideanSpace ℝ (Fin 2)}
    (hset : (R : Set (EuclideanSpace ℝ (Fin 2))) = {b₁, b₂, a₁, a₂})
    (hd11 : dist b₁ a₁ = dist b₁ b₂) (hd21 : dist b₂ a₁ = dist b₁ b₂)
    (hd12 : dist b₁ a₂ = dist b₁ b₂) (hd22 : dist b₂ a₂ = dist b₁ b₂)
    (hx : x ∈ R) (hy : y ∈ R) :
    dist x y = 0 ∨ dist x y = dist b₁ b₂ ∨ ((x = a₁ ∧ y = a₂) ∨ (x = a₂ ∧ y = a₁)) := by
  rw [← Finset.mem_coe, hset] at hx hy
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
  exacts [Or.inl (dist_self _), Or.inr (Or.inl rfl), Or.inr (Or.inl hd11), Or.inr (Or.inl hd12),
    Or.inr (Or.inl (dist_comm _ _)), Or.inl (dist_self _), Or.inr (Or.inl hd21),
    Or.inr (Or.inl hd22), Or.inr (Or.inl ((dist_comm _ _).trans hd11)),
    Or.inr (Or.inl ((dist_comm _ _).trans hd21)), Or.inl (dist_self _),
    Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), Or.inr (Or.inl ((dist_comm _ _).trans hd12)),
    Or.inr (Or.inl ((dist_comm _ _).trans hd22)), Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)),
    Or.inl (dist_self _)]

private lemma rhombus_dist_le_long_diag {R : Finset (EuclideanSpace ℝ (Fin 2))}
    {b₁ b₂ : EuclideanSpace ℝ (Fin 2)} (hR : IsSixtyRhombusWithObtuse R b₁ b₂)
    {x y : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ R) (hy : y ∈ R) :
    dist x y ≤ Real.sqrt 3 * dist b₁ b₂ := by
  rcases hR.geometry with ⟨a₁, a₂, _, _, _, _, _, hset, hr, hd11, hd21, hd12, hd22, hdiag, _⟩
  have hs3 : (1 : ℝ) < Real.sqrt 3 := by
    have h1 : (1 : ℝ) ^ 2 < Real.sqrt 3 ^ 2 := by rw [Real.sq_sqrt (by positivity)]; norm_num
    nlinarith [Real.sqrt_nonneg 3]
  rcases rhombus_dist_cases hset hd11 hd21 hd12 hd22 hx hy with
    h0 | hside | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [h0]; positivity
  · rw [hside]; nlinarith [hr, hs3]
  · rw [hdiag]
  · rw [dist_comm, hdiag]

/-- Intrinsic uniqueness of the obtuse vertex pair `{b₁, b₂}` of a $60^\circ$–$120^\circ$ rhombus:
`{b₁, b₂}` is uniquely determined as a subset of `R` because the opposite pair `{a₁, a₂}` is the
unique diameter pair at distance $\sqrt{3}\,r$. -/
theorem IsSixtyRhombusWithObtuse.obtuse_pair_unique {R : Finset (EuclideanSpace ℝ (Fin 2))}
    {b₁ b₂ b₁' b₂' : EuclideanSpace ℝ (Fin 2)} (hR : IsSixtyRhombusWithObtuse R b₁ b₂)
    (hR' : IsSixtyRhombusWithObtuse R b₁' b₂') :
    ({b₁, b₂} : Set (EuclideanSpace ℝ (Fin 2))) = {b₁', b₂'} := by
  rcases hR.geometry with ⟨a₁, a₂, _, ha₁b₁, ha₁b₂, ha₂b₁, ha₂b₂, hset, hr,
    hd11, hd21, hd12, hd22, hdiag, _⟩
  rcases hR'.geometry with ⟨a₁', a₂', ha₁₂', ha₁b₁', ha₁b₂', ha₂b₁', ha₂b₂', hset', _,
    _, _, _, _, hdiag', _⟩
  have hs3 : (1 : ℝ) < Real.sqrt 3 := by
    have h1 : (1 : ℝ) ^ 2 < Real.sqrt 3 ^ 2 := by rw [Real.sq_sqrt (by positivity)]; norm_num
    nlinarith [Real.sqrt_nonneg 3]
  have ha₁'m : a₁' ∈ R := by rw [← Finset.mem_coe, hset']; simp
  have ha₂'m : a₂' ∈ R := by rw [← Finset.mem_coe, hset']; simp
  have hrr' : dist b₁ b₂ = dist b₁' b₂' := by
    have h1 := hdiag' ▸ rhombus_dist_le_long_diag hR ha₁'m ha₂'m
    have h2 := hdiag ▸ rhombus_dist_le_long_diag hR'
      (by rw [← Finset.mem_coe, hset]; simp) (by rw [← Finset.mem_coe, hset]; simp)
    have hpos : 0 < Real.sqrt 3 := by positivity
    nlinarith
  have ha_sub : ∀ x ∈ R, ∀ y ∈ R, dist x y = Real.sqrt 3 * dist b₁ b₂ → x = a₁ ∨ x = a₂ := by
    intro x hx y hy hdxy
    rcases rhombus_dist_cases hset hd11 hd21 hd12 hd22 hx hy with
      h0 | hside | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [h0] at hdxy; nlinarith [hr, hs3]
    · rw [hside] at hdxy; nlinarith [hr, hs3]
    · exact Or.inl rfl
    · exact Or.inr rfl
  have ha₁'_in := ha_sub a₁' ha₁'m a₂' ha₂'m (hdiag'.trans (by rw [hrr']))
  have ha₂'_in := ha_sub a₂' ha₂'m a₁' ha₁'m (by rw [dist_comm, hdiag', hrr'])
  have hacute_eq : ({a₁, a₂} : Set (EuclideanSpace ℝ (Fin 2))) = {a₁', a₂'} := by
    ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨?_, by rintro (rfl | rfl); exacts [ha₁'_in, ha₂'_in]⟩
    rintro (rfl | rfl) <;> rcases ha₁'_in with h1 | h1 <;> rcases ha₂'_in with h2 | h2 <;>
      first | exact Or.inl h1.symm | exact Or.inr h2.symm | exact (ha₁₂' (h1.trans h2.symm)).elim
  have hsdiff : ∀ {u v p q : EuclideanSpace ℝ (Fin 2)}, p ≠ u → p ≠ v → q ≠ u → q ≠ v →
      ({u, v, p, q} : Set (EuclideanSpace ℝ (Fin 2))) \ {p, q} = {u, v} := fun hpu hpv hqu hqv ↦ by
    ext x; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨by rintro ⟨rfl | rfl | rfl | rfl, hp, hq⟩; exacts [Or.inl rfl, Or.inr rfl,
      (hp rfl).elim, (hq rfl).elim], by rintro (rfl | rfl); exacts [⟨Or.inl rfl, hpu.symm,
      hqu.symm⟩, ⟨Or.inr (Or.inl rfl), hpv.symm, hqv.symm⟩]⟩
  calc ({b₁, b₂} : Set (EuclideanSpace ℝ (Fin 2)))
      = (R : Set (EuclideanSpace ℝ (Fin 2))) \ {a₁, a₂} := by
        rw [hset, hsdiff ha₁b₁ ha₁b₂ ha₂b₁ ha₂b₂]
    _ = (R : Set (EuclideanSpace ℝ (Fin 2))) \ {a₁', a₂'} := by rw [hacute_eq]
    _ = {b₁', b₂'} := by rw [hset', hsdiff ha₁b₁' ha₁b₂' ha₂b₁' ha₂b₂']

/-- Finset of all $4$-vertex subsets of $T_n$ forming a Euclidean $60^\circ$–$120^\circ$ rhombus. -/
noncomputable def sixtyRhombiIn (n : ℕ) : Finset (Finset (EuclideanSpace ℝ (Fin 2))) := by
  classical exact ((triangularRowLattice n).powersetCard 4).filter IsSixtyRhombus

/-- Definitional unfolding of `Combinatorics.Grid.sixtyRhombiIn`. -/
theorem sixtyRhombiIn_def (n : ℕ) :
    sixtyRhombiIn n = by
      classical exact ((triangularRowLattice n).powersetCard 4).filter IsSixtyRhombus := rfl

/-- Membership characterization for `Combinatorics.Grid.sixtyRhombiIn`. -/
@[simp, grind =] theorem mem_sixtyRhombiIn {n : ℕ} {R : Finset (EuclideanSpace ℝ (Fin 2))} :
    R ∈ sixtyRhombiIn n ↔ R ⊆ triangularRowLattice n ∧ IsSixtyRhombus R := by
  classical
  rw [sixtyRhombiIn_def, Finset.mem_filter, Finset.mem_powersetCard]
  exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun ⟨hsub, hR⟩ ↦ ⟨⟨hsub, hR.card_eq_four⟩, hR⟩⟩

private lemma triangularPoint_latticeRotCCW (p q : ℤ × ℤ) :
    triangularPoint (latticeRotCCW p q) =
      rotSixtyCCW (triangularPoint p) (triangularPoint q) := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by positivity)
  ext c; fin_cases c
  · simp only [Fin.zero_eta, Fin.isValue, triangularPoint_apply_zero, latticeRotCCW_fst,
      latticeRotCCW_snd, Int.cast_sub, Int.cast_add, rotSixtyCCW_apply_zero,
      triangularPoint_apply_one]; linear_combination 1 / 4 * ((q.2 : ℝ) - (p.2 : ℝ)) * h3
  · simp only [Fin.mk_one, Fin.isValue, triangularPoint_apply_one, latticeRotCCW_snd,
      Int.cast_add, Int.cast_sub, rotSixtyCCW_apply_one,
      triangularPoint_apply_zero]; ring

private lemma triangularPoint_latticeRotCW (p q : ℤ × ℤ) :
    triangularPoint (latticeRotCW p q) =
      rotSixtyCW (triangularPoint p) (triangularPoint q) := by
  rw [latticeRotCW_eq_latticeRotCCW_swap, rotSixtyCW_eq_rotSixtyCCW_swap,
    triangularPoint_latticeRotCCW]

private def rhombusCoords (p₁ p₂ : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  {p₁, p₂, latticeRotCCW p₁ p₂, latticeRotCW p₁ p₂}

private lemma rhombusCoords_symm (p₁ p₂ : ℤ × ℤ) : rhombusCoords p₁ p₂ = rhombusCoords p₂ p₁ := by
  simp only [rhombusCoords, ← latticeRotCW_eq_latticeRotCCW_swap]
  rw [latticeRotCW_eq_latticeRotCCW_swap p₂ p₁, latticeRotCW_eq_latticeRotCCW_swap p₁ p₂]
  ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private def IsSixtyRhombusCoords (S : Finset (ℤ × ℤ)) : Prop :=
  ∃ p₁ ∈ S, ∃ p₂ ∈ S, p₁ ≠ p₂ ∧ S = rhombusCoords p₁ p₂

private lemma isSixtyRhombusWithObtuse_map_triangularPoint_iff
    {S : Finset (ℤ × ℤ)} {p₁ p₂ : ℤ × ℤ} :
    IsSixtyRhombusWithObtuse (S.map ⟨triangularPoint, triangularPoint_injective⟩)
      (triangularPoint p₁) (triangularPoint p₂) ↔ p₁ ≠ p₂ ∧ S = rhombusCoords p₁ p₂ := by
  refine ⟨fun hR ↦ ?_, fun ⟨hp₁₂, hS⟩ ↦ ?_⟩
  · have hset := isSixtyRhombusWithObtuse_rotSixty_set hR
    rw [← triangularPoint_latticeRotCCW, ← triangularPoint_latticeRotCW] at hset
    refine ⟨fun h ↦ hR.1 (congrArg triangularPoint h), Finset.coe_injective ?_⟩
    have hmap : ((rhombusCoords p₁ p₂).map ⟨triangularPoint, triangularPoint_injective⟩ :
        Set (EuclideanSpace ℝ (Fin 2))) = {triangularPoint p₁, triangularPoint p₂,
          triangularPoint (latticeRotCCW p₁ p₂), triangularPoint (latticeRotCW p₁ p₂)} := by
      simp [rhombusCoords]
    ext p; simpa using (by rw [hset, hmap] : triangularPoint p ∈
      (S.map ⟨triangularPoint, triangularPoint_injective⟩ : Set (EuclideanSpace ℝ (Fin 2))) ↔
      triangularPoint p ∈ ((rhombusCoords p₁ p₂).map ⟨triangularPoint, triangularPoint_injective⟩ :
        Set (EuclideanSpace ℝ (Fin 2))))
  · exact ⟨triangularPoint_injective.ne hp₁₂, triangularPoint (latticeRotCCW p₁ p₂),
      triangularPoint (latticeRotCW p₁ p₂),
      ({p₁, p₂, latticeRotCCW p₁ p₂} : Finset _).map ⟨triangularPoint, triangularPoint_injective⟩,
      ({p₁, p₂, latticeRotCW p₁ p₂} : Finset _).map ⟨triangularPoint, triangularPoint_injective⟩,
      triangularPoint_injective.ne (latticeRotCCW_ne_latticeRotCW hp₁₂),
      isEquilateralTriple_map_triangularPoint_iff.mpr
        (isEquilateralCoords_iff_ccw.mpr ⟨p₁, p₂, hp₁₂, rfl⟩),
      isEquilateralTriple_map_triangularPoint_iff.mpr
        ((isEquilateralCoords_def _).mpr ⟨p₁, p₂, hp₁₂, Or.inr rfl⟩),
      by simp, by simp, by simp [hS, rhombusCoords]⟩

private lemma isSixtyRhombus_map_triangularPoint_iff {S : Finset (ℤ × ℤ)} :
    IsSixtyRhombus (S.map ⟨triangularPoint, triangularPoint_injective⟩) ↔
      IsSixtyRhombusCoords S := by
  refine ⟨fun ⟨b₁, b₂, hR⟩ ↦ ?_, fun ⟨p₁, _, p₂, _, hS⟩ ↦ ⟨triangularPoint p₁,
    triangularPoint p₂, isSixtyRhombusWithObtuse_map_triangularPoint_iff.mpr hS⟩⟩
  rcases Finset.mem_map.mp hR.mem_left with ⟨p₁, hp₁, rfl⟩
  rcases Finset.mem_map.mp hR.mem_right with ⟨p₂, hp₂, rfl⟩
  exact ⟨p₁, hp₁, p₂, hp₂, isSixtyRhombusWithObtuse_map_triangularPoint_iff.mp hR⟩

private lemma rhombusCoords_obtuse_unique {p₁ p₂ p₁' p₂' : ℤ × ℤ} (hp : p₁ ≠ p₂) (hp' : p₁' ≠ p₂')
    (heq : rhombusCoords p₁ p₂ = rhombusCoords p₁' p₂') :
    ({p₁, p₂} : Finset (ℤ × ℤ)) = {p₁', p₂'} := by
  have h1 := isSixtyRhombusWithObtuse_map_triangularPoint_iff.mpr ⟨hp, rfl⟩
  have h2 : IsSixtyRhombusWithObtuse ((rhombusCoords p₁ p₂).map
      ⟨triangularPoint, triangularPoint_injective⟩) (triangularPoint p₁') (triangularPoint p₂') :=
    heq ▸ isSixtyRhombusWithObtuse_map_triangularPoint_iff.mpr ⟨hp', rfl⟩
  have hset := h1.obtuse_pair_unique h2
  ext z; simpa using (by rw [hset] : triangularPoint z ∈ ({triangularPoint p₁,
    triangularPoint p₂} : Set (EuclideanSpace ℝ (Fin 2))) ↔
    triangularPoint z ∈ ({triangularPoint p₁', triangularPoint p₂'} :
      Set (EuclideanSpace ℝ (Fin 2))))

private noncomputable def sixtyRhombiCoordsIn (n : ℕ) : Finset (Finset (ℤ × ℤ)) := by
  classical exact ((triangularRowCoords n).powersetCard 4).filter IsSixtyRhombusCoords

private lemma mem_sixtyRhombiCoordsIn {n : ℕ} {S : Finset (ℤ × ℤ)} :
    S ∈ sixtyRhombiCoordsIn n ↔ S ⊆ triangularRowCoords n ∧ IsSixtyRhombusCoords S := by
  classical
  rw [sixtyRhombiCoordsIn, Finset.mem_filter, Finset.mem_powersetCard]
  refine ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun ⟨hsub, hS⟩ ↦ ⟨⟨hsub, ?_⟩, hS⟩⟩
  have hcard := (isSixtyRhombus_map_triangularPoint_iff.mpr hS).card_eq_four
  rwa [Finset.card_map] at hcard

private lemma sixtyRhombiIn_eq_map (n : ℕ) :
    sixtyRhombiIn n = (sixtyRhombiCoordsIn n).map
      ⟨fun S ↦ S.map ⟨triangularPoint, triangularPoint_injective⟩,
        map_triangularPoint_injective⟩ := by
  ext R; rw [mem_sixtyRhombiIn, Finset.mem_map]
  refine ⟨fun ⟨hsub, hR⟩ ↦ ?_, fun ⟨S, hS, hSR⟩ ↦ ?_⟩
  · have hsub' : R ⊆ (triangularRowCoords n).map ⟨triangularPoint, triangularPoint_injective⟩ :=
      triangularRowLattice_def n ▸ hsub
    rcases Finset.subset_map_iff.mp hsub' with ⟨S, hSsub, hSR⟩
    exact ⟨S, mem_sixtyRhombiCoordsIn.mpr
      ⟨hSsub, isSixtyRhombus_map_triangularPoint_iff.mp (hSR ▸ hR)⟩, hSR.symm⟩
  · rw [mem_sixtyRhombiCoordsIn] at hS; rw [triangularRowLattice_def, ← hSR]
    exact ⟨Finset.map_subset_map.mpr hS.1, isSixtyRhombus_map_triangularPoint_iff.mpr hS.2⟩

private lemma latticeRotCCW_self (p : ℤ × ℤ) : latticeRotCCW p p = p := by ext <;> simp

private lemma biUnion_latticeRotCCW_pair (p₁ p₂ : ℤ × ℤ) :
    ({p₁, p₂} : Finset (ℤ × ℤ)).biUnion
        (fun p ↦ ({p₁, p₂} : Finset (ℤ × ℤ)).image (latticeRotCCW p)) =
      rhombusCoords p₁ p₂ := by
  ext z; simp only [rhombusCoords, Finset.mem_biUnion, Finset.mem_image, Finset.mem_insert,
    Finset.mem_singleton]
  refine ⟨fun ⟨p, hp, q, hq, hzq⟩ ↦ ?_, fun h ↦ ?_⟩
  · rw [← hzq]; rcases hp with hp | hp <;> rcases hq with hq | hq <;> rw [hp, hq]
    · rw [latticeRotCCW_self]; exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inl rfl))
    · rw [← latticeRotCW_eq_latticeRotCCW_swap]; exact Or.inr (Or.inr (Or.inr rfl))
    · rw [latticeRotCCW_self]; exact Or.inr (Or.inl rfl)
  · rcases h with hz | hz | hz | hz <;> rw [hz]
    exacts [⟨p₁, Or.inl rfl, p₁, Or.inl rfl, latticeRotCCW_self p₁⟩,
      ⟨p₂, Or.inr rfl, p₂, Or.inr rfl, latticeRotCCW_self p₂⟩,
      ⟨p₁, Or.inl rfl, p₂, Or.inr rfl, rfl⟩,
      ⟨p₂, Or.inr rfl, p₁, Or.inl rfl, (latticeRotCW_eq_latticeRotCCW_swap p₁ p₂).symm⟩]

/-- Bijection between $60^\circ$–$120^\circ$ rhombi in $T_n$ and point pairs in $T_n$ extending
to two equilateral triangles: $|\mathcal{R}_n| = a_2(n)$. -/
theorem card_sixtyRhombiIn (n : ℕ) : #(sixtyRhombiIn n) = pairCountTwo n := by
  rw [sixtyRhombiIn_eq_map, Finset.card_map, pairCountTwo_def,
    pairCountByExt_eq_pairCoordsCountByExt, pairCoordsCountByExt]; symm
  let f : Finset (ℤ × ℤ) → Finset (ℤ × ℤ) := fun Q ↦ Q.biUnion fun p ↦ Q.image (latticeRotCCW p)
  refine Finset.card_nbij f (fun Q hQ ↦ ?_) (fun Q₁ hQ₁ Q₂ hQ₂ heq ↦ ?_) (fun S hS ↦ ?_)
  · rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hQ
    rcases Finset.card_eq_two.mp hQ.1.2 with ⟨p₁, p₂, hp₁₂, rfl⟩
    have hcnt := pairCoordsEquilateralCount_pair hp₁₂ (hQ.1.1 (by simp)) (hQ.1.1 (by simp))
    rw [hQ.2] at hcnt
    have hccw : latticeRotCCW p₁ p₂ ∈ triangularRowCoords n := by split_ifs at hcnt <;> omega
    have hcw : latticeRotCW p₁ p₂ ∈ triangularRowCoords n := by split_ifs at hcnt <;> omega
    dsimp only [f]; rw [Finset.mem_coe, biUnion_latticeRotCCW_pair, mem_sixtyRhombiCoordsIn]
    refine ⟨fun z hz ↦ ?_, ⟨p₁, by simp [rhombusCoords], p₂, by simp [rhombusCoords], hp₁₂, rfl⟩⟩
    have hp₁ := hQ.1.1 (by simp : p₁ ∈ {p₁, p₂}); have hp₂ := hQ.1.1 (by simp : p₂ ∈ {p₁, p₂})
    simp only [rhombusCoords, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> assumption
  · rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hQ₁ hQ₂
    rcases Finset.card_eq_two.mp hQ₁.1.2 with ⟨p₁, p₂, hp₁₂, rfl⟩
    rcases Finset.card_eq_two.mp hQ₂.1.2 with ⟨p₁', p₂', hp₁₂', rfl⟩
    dsimp only [f] at heq; rw [biUnion_latticeRotCCW_pair, biUnion_latticeRotCCW_pair] at heq
    exact rhombusCoords_obtuse_unique hp₁₂ hp₁₂' heq
  · rw [Finset.mem_coe, mem_sixtyRhombiCoordsIn] at hS
    rcases hS with ⟨hSsub, p₁, hp₁, p₂, hp₂, hp₁₂, hSeq⟩
    have hccw : latticeRotCCW p₁ p₂ ∈ triangularRowCoords n :=
      hSsub (hSeq ▸ by simp [rhombusCoords])
    have hcw : latticeRotCW p₁ p₂ ∈ triangularRowCoords n :=
      hSsub (hSeq ▸ by simp [rhombusCoords])
    refine ⟨{p₁, p₂}, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨fun z hz ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                     rcases hz with rfl | rfl; exacts [hSsub hp₁, hSsub hp₂],
        Finset.card_pair hp₁₂⟩, ?_⟩), ?_⟩
    · rw [pairCoordsEquilateralCount_pair hp₁₂ (hSsub hp₁) (hSsub hp₂)]; simp [hccw, hcw]
    · exact (biUnion_latticeRotCCW_pair p₁ p₂).trans hSeq.symm

/-- Predicate that `R` is a $60^\circ$–$120^\circ$ rhombus contained in $T_k$ with no planar
translate contained in $T_{k-1}$. -/
def IsMinimallyContainedRhombus (k : ℕ) (R : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  R ⊆ triangularRowLattice k ∧ IsSixtyRhombus R ∧
    ¬ ∃ t : EuclideanSpace ℝ (Fin 2), ∀ x ∈ R, x + t ∈ triangularRowLattice (k - 1)

/-- Definitional unfolding of `Combinatorics.Grid.IsMinimallyContainedRhombus`. -/
theorem isMinimallyContainedRhombus_def (k : ℕ) (R : Finset (EuclideanSpace ℝ (Fin 2))) :
    IsMinimallyContainedRhombus k R ↔
      R ⊆ triangularRowLattice k ∧ IsSixtyRhombus R ∧
        ¬ ∃ t : EuclideanSpace ℝ (Fin 2), ∀ x ∈ R, x + t ∈ triangularRowLattice (k - 1) := Iff.rfl

/-- Number $m(k)$ of $60^\circ$–$120^\circ$ rhombi minimally contained in $T_k$. -/
noncomputable def minimalRhombusCount (k : ℕ) : ℕ := by
  classical exact #((sixtyRhombiIn k).filter (IsMinimallyContainedRhombus k))

/-- Definitional unfolding of `Combinatorics.Grid.minimalRhombusCount`. -/
theorem minimalRhombusCount_def (k : ℕ) :
    minimalRhombusCount k = by
      classical exact #((sixtyRhombiIn k).filter (IsMinimallyContainedRhombus k)) := rfl

/-- Set of the three Euclidean side midpoints of $T_k$ for $k \ge 1$. -/
noncomputable def triangularSideMidpoints (k : ℕ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {midpoint ℝ (triangularPoint (0, 0)) (triangularPoint ((k : ℤ) - 1, 0)),
   midpoint ℝ (triangularPoint (0, 0)) (triangularPoint (0, (k : ℤ) - 1)),
   midpoint ℝ (triangularPoint ((k : ℤ) - 1, 0)) (triangularPoint (0, (k : ℤ) - 1))}

/-- Definitional unfolding of `Combinatorics.Grid.triangularSideMidpoints`. -/
theorem triangularSideMidpoints_def (k : ℕ) :
    triangularSideMidpoints k =
      {midpoint ℝ (triangularPoint (0, 0)) (triangularPoint ((k : ℤ) - 1, 0)),
       midpoint ℝ (triangularPoint (0, 0)) (triangularPoint (0, (k : ℤ) - 1)),
       midpoint ℝ (triangularPoint ((k : ℤ) - 1, 0)) (triangularPoint (0, (k : ℤ) - 1))} := rfl

private lemma triangularPoint_eq_midpoint_iff (p a b : ℤ × ℤ) :
    triangularPoint p = midpoint ℝ (triangularPoint a) (triangularPoint b) ↔
      2 * p.1 = a.1 + b.1 ∧ 2 * p.2 = a.2 + b.2 := by
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  have hmid0 : (midpoint ℝ (triangularPoint a) (triangularPoint b)) 0 =
      (((a.1 : ℝ) + (b.1 : ℝ)) + ((a.2 : ℝ) + (b.2 : ℝ)) / 2) / 2 := by
    simp only [midpoint, AffineMap.lineMap_apply, invOf_eq_inv, vadd_eq_add, vsub_eq_sub,
      PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, triangularPoint_apply_zero]
    ring
  have hmid1 : (midpoint ℝ (triangularPoint a) (triangularPoint b)) 1 =
      Real.sqrt 3 / 2 * (((a.2 : ℝ) + (b.2 : ℝ)) / 2) := by
    simp only [midpoint, AffineMap.lineMap_apply, invOf_eq_inv, vadd_eq_add, vsub_eq_sub,
      PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, triangularPoint_apply_one]; ring
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
  · have c0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    have c1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    rw [triangularPoint_apply_zero, hmid0] at c0; rw [triangularPoint_apply_one, hmid1] at c1
    have hp2 : (2 : ℝ) * (p.2 : ℝ) = (a.2 : ℝ) + (b.2 : ℝ) := by
      have hm : Real.sqrt 3 * ((p.2 : ℝ) - ((a.2 : ℝ) + (b.2 : ℝ)) / 2) = 0 := by linarith
      linarith [(mul_eq_zero.mp hm).resolve_left h3]
    exact ⟨by exact_mod_cast (show (2 : ℝ) * (p.1 : ℝ) = (a.1 : ℝ) + (b.1 : ℝ) by linarith),
      by exact_mod_cast hp2⟩
  · have h1r : (2 : ℝ) * (p.1 : ℝ) = (a.1 : ℝ) + (b.1 : ℝ) := by exact_mod_cast h1
    have h2r : (2 : ℝ) * (p.2 : ℝ) = (a.2 : ℝ) + (b.2 : ℝ) := by exact_mod_cast h2
    ext c; fin_cases c
    · change triangularPoint p 0 = midpoint ℝ (triangularPoint a) (triangularPoint b) 0
      rw [triangularPoint_apply_zero, hmid0]; linarith
    · change triangularPoint p 1 = midpoint ℝ (triangularPoint a) (triangularPoint b) 1
      rw [triangularPoint_apply_one, hmid1]; exact congrArg (Real.sqrt 3 / 2 * ·) (by linarith)

/-- Coordinate characterization of membership in `Combinatorics.Grid.triangularSideMidpoints`. -/
theorem triangularPoint_mem_triangularSideMidpoints_iff {k : ℕ} {p : ℤ × ℤ} :
    triangularPoint p ∈ triangularSideMidpoints k ↔
      (2 * p.1 = (k : ℤ) - 1 ∧ p.2 = 0) ∨
      (p.1 = 0 ∧ 2 * p.2 = (k : ℤ) - 1) ∨
      (2 * p.1 = (k : ℤ) - 1 ∧ 2 * p.2 = (k : ℤ) - 1) := by
  rw [triangularSideMidpoints_def]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, triangularPoint_eq_midpoint_iff]; omega

private def IsMinimallyContainedRhombusCoords (k : ℕ) (S : Finset (ℤ × ℤ)) : Prop :=
  S ⊆ triangularRowCoords k ∧ IsSixtyRhombusCoords S ∧
    (∃ p ∈ S, p.1 = 0) ∧ (∃ p ∈ S, p.2 = 0) ∧ (∃ p ∈ S, p.1 + p.2 = (k : ℤ) - 1)

private lemma three_le_of_subset_triangularRowCoords_four {k : ℕ} {S : Finset (ℤ × ℤ)}
    (hsub : S ⊆ triangularRowCoords k) (hcard : #S = 4) : 3 ≤ k := by
  have hle : 4 ≤ #(triangularRowCoords k) := hcard ▸ Finset.card_le_card hsub
  have h2 := two_mul_card_triangularRowCoords k; nlinarith

private lemma shift_in_triangularRowLattice_pred {k : ℕ} {S : Finset (ℤ × ℤ)} (τ : ℤ × ℤ)
    (hτ : ∀ p ∈ S, p + τ ∈ triangularRowCoords (k - 1)) :
    ∃ t : EuclideanSpace ℝ (Fin 2), ∀ x ∈ S.map ⟨triangularPoint, triangularPoint_injective⟩,
      x + t ∈ triangularRowLattice (k - 1) := by
  refine ⟨triangularPoint τ, fun x hx ↦ ?_⟩
  rcases Finset.mem_map.mp hx with ⟨p, hp, rfl⟩
  refine mem_triangularRowLattice.mpr ⟨p + τ, hτ p hp, ?_⟩
  change triangularPoint (p + τ) = triangularPoint p + triangularPoint τ
  exact triangularPoint_add p τ

private lemma isMinimallyContainedRhombus_map_triangularPoint_iff
    {k : ℕ} {S : Finset (ℤ × ℤ)} :
    IsMinimallyContainedRhombus k (S.map ⟨triangularPoint, triangularPoint_injective⟩) ↔
      IsMinimallyContainedRhombusCoords k S := by
  rw [isMinimallyContainedRhombus_def, IsMinimallyContainedRhombusCoords, triangularRowLattice_def,
    Finset.map_subset_map, isSixtyRhombus_map_triangularPoint_iff]
  refine and_congr_right fun hsub ↦ and_congr_right fun hR ↦ ?_
  have hcard : #S = 4 := by
    have := (isSixtyRhombus_map_triangularPoint_iff.mpr hR).card_eq_four
    rwa [Finset.card_map] at this
  have hk3 : 3 ≤ k := three_le_of_subset_triangularRowCoords_four hsub hcard
  have hcast : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
  refine ⟨fun hnot ↦ ?_, fun ⟨⟨pL, hpL, hpL0⟩, ⟨pB, hpB, hpB0⟩, ⟨pD, hpD, hpD0⟩⟩ ↦ ?_⟩
  · by_contra hfail; apply hnot
    by_cases h1 : ∃ p ∈ S, p.1 = 0
    · by_cases h2 : ∃ p ∈ S, p.2 = 0
      · exact shift_in_triangularRowLattice_pred (0, 0) fun p hp ↦ by
          have hpm := mem_triangularRowCoords.mp (hsub hp)
          have hne : p.1 + p.2 ≠ (k : ℤ) - 1 := fun heq ↦ hfail ⟨h1, h2, ⟨p, hp, heq⟩⟩
          rw [mem_triangularRowCoords]; dsimp; omega
      · exact shift_in_triangularRowLattice_pred (0, -1) fun p hp ↦ by
          have hpm := mem_triangularRowCoords.mp (hsub hp)
          have hne : p.2 ≠ 0 := fun heq ↦ h2 ⟨p, hp, heq⟩
          rw [mem_triangularRowCoords]; dsimp; omega
    · exact shift_in_triangularRowLattice_pred (-1, 0) fun p hp ↦ by
        have hpm := mem_triangularRowCoords.mp (hsub hp)
        have hne : p.1 ≠ 0 := fun heq ↦ h1 ⟨p, hp, heq⟩
        rw [mem_triangularRowCoords]; dsimp; omega
  · rintro ⟨t, ht⟩
    rcases mem_triangularRowLattice.mp (ht _ (Finset.mem_map_of_mem _ hpL)) with ⟨qL, hqL, hqLeq⟩
    let τ : ℤ × ℤ := qL - pL
    have ht_eq : t = triangularPoint τ := by
      rw [← show triangularPoint qL - triangularPoint pL = t from by rw [hqLeq]; simp,
        ← triangularPoint_sub]
    have hτL : 0 ≤ τ.1 := by have := (mem_triangularRowCoords.mp hqL).1; dsimp [τ] at this ⊢; omega
    have hτB : 0 ≤ τ.2 := by
      rcases mem_triangularRowLattice.mp (ht _ (Finset.mem_map_of_mem _ hpB)) with ⟨qB, hqB, hqBeq⟩
      have hqB_eq : qB = pB + τ :=
        triangularPoint_injective (by rw [hqBeq, ht_eq, triangularPoint_add]; rfl)
      have := (mem_triangularRowCoords.mp hqB).2.1; rw [hqB_eq] at this; dsimp at this; omega
    have hτD : τ.1 + τ.2 < 0 := by
      rcases mem_triangularRowLattice.mp (ht _ (Finset.mem_map_of_mem _ hpD)) with ⟨qD, hqD, hqDeq⟩
      have hqD_eq : qD = pD + τ :=
        triangularPoint_injective (by rw [hqDeq, ht_eq, triangularPoint_add]; rfl)
      have := (mem_triangularRowCoords.mp hqD).2.2; rw [hqD_eq] at this; dsimp at this; omega
    omega

private lemma minimal_coords_midpoint_case1 {K i₁ j₁ i₂ j₂ : ℤ}
    (h1 : 0 ≤ i₁ ∧ 0 ≤ j₁ ∧ i₁ + j₁ ≤ K) (h2 : 0 ≤ i₂ ∧ 0 ≤ j₂ ∧ i₂ + j₂ ≤ K)
    (h3 : 0 ≤ i₁ + j₁ - j₂ ∧ 0 ≤ i₂ + j₂ - i₁ ∧ i₂ + j₁ ≤ K)
    (h4 : 0 ≤ i₂ + j₂ - j₁ ∧ 0 ≤ i₁ + j₁ - i₂ ∧ i₁ + j₂ ≤ K) (hL : i₁ = 0 ∨ i₂ = 0)
    (hB : j₁ = 0 ∨ j₂ = 0 ∨ i₂ + j₂ - i₁ = 0 ∨ i₁ + j₁ - i₂ = 0)
    (hD : i₁ + j₁ = K ∨ i₂ + j₂ = K ∨ i₂ + j₁ = K ∨ i₁ + j₂ = K) :
    (2 * i₁ = K ∧ j₁ = 0) ∨ (i₁ = 0 ∧ 2 * j₁ = K) ∨ (2 * i₁ = K ∧ 2 * j₁ = K) ∨
      (2 * i₂ = K ∧ j₂ = 0) ∨ (i₂ = 0 ∧ 2 * j₂ = K) ∨ (2 * i₂ = K ∧ 2 * j₂ = K) := by
  rcases hL with hL | hL <;> rcases hB with hB | hB | hB | hB <;>
    rcases hD with hD | hD | hD | hD <;> omega

private lemma minimal_coords_midpoint_case2 {K i₁ j₁ i₂ j₂ : ℤ}
    (h1 : 0 ≤ i₁ ∧ 0 ≤ j₁ ∧ i₁ + j₁ ≤ K) (h2 : 0 ≤ i₂ ∧ 0 ≤ j₂ ∧ i₂ + j₂ ≤ K)
    (h3 : 0 ≤ i₁ + j₁ - j₂ ∧ 0 ≤ i₂ + j₂ - i₁ ∧ i₂ + j₁ ≤ K)
    (h4 : 0 ≤ i₂ + j₂ - j₁ ∧ 0 ≤ i₁ + j₁ - i₂ ∧ i₁ + j₂ ≤ K)
    (hL : i₁ + j₁ - j₂ = 0 ∨ i₂ + j₂ - j₁ = 0)
    (hB : j₁ = 0 ∨ j₂ = 0 ∨ i₂ + j₂ - i₁ = 0 ∨ i₁ + j₁ - i₂ = 0)
    (hD : i₁ + j₁ = K ∨ i₂ + j₂ = K ∨ i₂ + j₁ = K ∨ i₁ + j₂ = K) :
    (2 * i₁ = K ∧ j₁ = 0) ∨ (i₁ = 0 ∧ 2 * j₁ = K) ∨ (2 * i₁ = K ∧ 2 * j₁ = K) ∨
      (2 * i₂ = K ∧ j₂ = 0) ∨ (i₂ = 0 ∧ 2 * j₂ = K) ∨ (2 * i₂ = K ∧ 2 * j₂ = K) := by
  rcases hL with hL | hL <;> rcases hB with hB | hB | hB | hB <;>
    rcases hD with hD | hD | hD | hD <;> omega

/-- If `R` is a $60^\circ$–$120^\circ$ rhombus minimally contained in $T_k$, then at least one of
its obtuse vertices `b₁, b₂` is a Euclidean side midpoint of $T_k$. -/
theorem obtuse_mem_triangularSideMidpoints_of_minimal {k : ℕ}
    {R : Finset (EuclideanSpace ℝ (Fin 2))} {b₁ b₂ : EuclideanSpace ℝ (Fin 2)}
    (hmin : IsMinimallyContainedRhombus k R) (hobt : IsSixtyRhombusWithObtuse R b₁ b₂) :
    b₁ ∈ triangularSideMidpoints k ∨ b₂ ∈ triangularSideMidpoints k := by
  rcases mem_triangularRowLattice.mp (hmin.1 hobt.mem_left) with ⟨p₁, hp₁, rfl⟩
  rcases mem_triangularRowLattice.mp (hmin.1 hobt.mem_right) with ⟨p₂, hp₂, rfl⟩
  let S : Finset (ℤ × ℤ) := rhombusCoords p₁ p₂
  have hmap : S.map ⟨triangularPoint, triangularPoint_injective⟩ = R := by
    apply Finset.coe_injective
    have hs := isSixtyRhombusWithObtuse_rotSixty_set hobt
    rw [← triangularPoint_latticeRotCCW, ← triangularPoint_latticeRotCW] at hs
    simp only [S, rhombusCoords, Finset.coe_map, Function.Embedding.coeFn_mk, Finset.coe_insert,
      Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton]
    exact hs.symm
  have hmc : IsMinimallyContainedRhombusCoords k S :=
    isMinimallyContainedRhombus_map_triangularPoint_iff.mp (hmap.symm ▸ hmin)
  rcases hmc with ⟨hsub, _, ⟨pL, hpL, hpL0⟩, ⟨pB, hpB, hpB0⟩, ⟨pD, hpD, hpD0⟩⟩
  have hp₃ : latticeRotCCW p₁ p₂ ∈ triangularRowCoords k := hsub (by simp [S, rhombusCoords])
  have hp₄ : latticeRotCW p₁ p₂ ∈ triangularRowCoords k := hsub (by simp [S, rhombusCoords])
  rw [mem_triangularRowCoords] at hp₁ hp₂ hp₃ hp₄
  simp only [latticeRotCCW_fst, latticeRotCCW_snd, latticeRotCW_fst, latticeRotCW_snd] at hp₃ hp₄
  have hmem : ∀ p ∈ S, p = p₁ ∨ p = p₂ ∨ p = latticeRotCCW p₁ p₂ ∨ p = latticeRotCW p₁ p₂ := by
    intro p hp; dsimp only [S, rhombusCoords] at hp
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hp
  have hL : (p₁.1 = 0 ∨ p₂.1 = 0) ∨ (p₁.1 + p₁.2 - p₂.2 = 0 ∨ p₂.1 + p₂.2 - p₁.2 = 0) := by
    rcases hmem pL hpL with rfl | rfl | rfl | rfl <;>
      ((try simp only [latticeRotCCW_fst, latticeRotCW_fst] at hpL0); omega)
  have hB : p₁.2 = 0 ∨ p₂.2 = 0 ∨ p₂.1 + p₂.2 - p₁.1 = 0 ∨ p₁.1 + p₁.2 - p₂.1 = 0 := by
    rcases hmem pB hpB with rfl | rfl | rfl | rfl <;>
      ((try simp only [latticeRotCCW_snd, latticeRotCW_snd] at hpB0); omega)
  have hD : p₁.1 + p₁.2 = (k : ℤ) - 1 ∨ p₂.1 + p₂.2 = (k : ℤ) - 1 ∨
      p₂.1 + p₁.2 = (k : ℤ) - 1 ∨ p₁.1 + p₂.2 = (k : ℤ) - 1 := by
    rcases hmem pD hpD with rfl | rfl | rfl | rfl <;>
      ((try simp only [latticeRotCCW_fst, latticeRotCCW_snd,
        latticeRotCW_fst, latticeRotCW_snd] at hpD0); omega)
  have hmid := match hL with
    | Or.inl hL1 => minimal_coords_midpoint_case1 ⟨hp₁.1, hp₁.2.1, by omega⟩
        ⟨hp₂.1, hp₂.2.1, by omega⟩ ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩
        hL1 hB hD
    | Or.inr hL2 => minimal_coords_midpoint_case2 ⟨hp₁.1, hp₁.2.1, by omega⟩
        ⟨hp₂.1, hp₂.2.1, by omega⟩ ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩
        hL2 hB hD
  rw [triangularPoint_mem_triangularSideMidpoints_iff,
    triangularPoint_mem_triangularSideMidpoints_iff]
  rcases hmid with h | h | h | h | h | h
  exacts [Or.inl (Or.inl h), Or.inl (Or.inr (Or.inl h)), Or.inl (Or.inr (Or.inr h)),
    Or.inr (Or.inl h), Or.inr (Or.inr (Or.inl h)), Or.inr (Or.inr (Or.inr h))]

private noncomputable def minimalRhombiCoordsIn (k : ℕ) : Finset (Finset (ℤ × ℤ)) := by
  classical exact (sixtyRhombiCoordsIn k).filter (IsMinimallyContainedRhombusCoords k)

private lemma minimalRhombusCount_eq_coords (k : ℕ) :
    minimalRhombusCount k = #(minimalRhombiCoordsIn k) := by
  classical
  rw [minimalRhombusCount_def, sixtyRhombiIn_eq_map, minimalRhombiCoordsIn]; symm
  refine Finset.card_nbij (fun S ↦ S.map ⟨triangularPoint, triangularPoint_injective⟩)
    (fun S hS ↦ ?_) (fun a _ b _ h ↦ by dsimp only at h; exact Finset.map_inj.mp h)
    (fun R hR ↦ ?_)
  · rw [Finset.mem_coe, Finset.mem_filter] at hS ⊢
    exact ⟨Finset.mem_map_of_mem _ hS.1,
      isMinimallyContainedRhombus_map_triangularPoint_iff.mpr hS.2⟩
  · rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_map] at hR
    rcases hR with ⟨⟨S, hS, rfl⟩, hmin⟩
    exact ⟨S, Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨hS, isMinimallyContainedRhombus_map_triangularPoint_iff.mp hmin⟩), rfl⟩

/-- When `k` is even, no $60^\circ$–$120^\circ$ rhombus is minimally contained in $T_k$, so
$m(k) = 0$. -/
theorem minimalRhombusCount_of_even {k : ℕ} (hk : Even k) : minimalRhombusCount k = 0 := by
  classical
  rw [minimalRhombusCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro R _ hmin; rcases hmin.2.1 with ⟨b₁, b₂, hobt⟩
  rcases mem_triangularRowLattice.mp (hmin.1 hobt.mem_left) with ⟨p₁, _, rfl⟩
  rcases mem_triangularRowLattice.mp (hmin.1 hobt.mem_right) with ⟨p₂, _, rfl⟩
  rcases hk with ⟨m, rfl⟩
  rcases obtuse_mem_triangularSideMidpoints_of_minimal hmin hobt with h1 | h2 <;>
    [rw [triangularPoint_mem_triangularSideMidpoints_iff] at h1;
     rw [triangularPoint_mem_triangularSideMidpoints_iff] at h2] <;> omega

private def minimalBranchRhombus (r : ℕ) (x : Fin 3 × ℕ) : Finset (ℤ × ℤ) :=
  match x.1 with
  | 0 => rhombusCoords ((r : ℤ), 0) ((x.2 : ℤ), (r : ℤ))
  | 1 => rhombusCoords (0, (r : ℤ)) ((r : ℤ), (x.2 : ℤ) + 1)
  | 2 => rhombusCoords ((r : ℤ), (r : ℤ)) ((x.2 : ℤ) + 1, (r : ℤ) - ((x.2 : ℤ) + 1))

private lemma minimalBranchRhombus_obtuse_pair {r : ℕ} {x : Fin 3 × ℕ} (hx : x.2 < r) :
    ∃ p₁ p₂ : ℤ × ℤ, p₁ ≠ p₂ ∧ minimalBranchRhombus r x = rhombusCoords p₁ p₂ ∧
      ((x.1 = 0 ∧ p₁ = ((r : ℤ), 0) ∧ p₂ = ((x.2 : ℤ), (r : ℤ))) ∨
       (x.1 = 1 ∧ p₁ = (0, (r : ℤ)) ∧ p₂ = ((r : ℤ), (x.2 : ℤ) + 1)) ∨
       (x.1 = 2 ∧ p₁ = ((r : ℤ), (r : ℤ)) ∧ p₂ = ((x.2 : ℤ) + 1, (r : ℤ) - ((x.2 : ℤ) + 1)))) := by
  rcases x with ⟨c, u⟩; fin_cases c
  · exact ⟨((r : ℤ), 0), ((u : ℤ), (r : ℤ)),
      fun h ↦ by have := congrArg Prod.fst h; dsimp at this; omega, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
  · exact ⟨(0, (r : ℤ)), ((r : ℤ), (u : ℤ) + 1),
      fun h ↦ by have := congrArg Prod.fst h; dsimp at this; omega, rfl,
      Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩
  · exact ⟨((r : ℤ), (r : ℤ)), ((u : ℤ) + 1, (r : ℤ) - ((u : ℤ) + 1)),
      fun h ↦ by have := congrArg Prod.snd h; dsimp at this; omega, rfl,
      Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)⟩

private lemma minimalBranchRhombus_mem {r : ℕ} {x : Fin 3 × ℕ} (hx : x.2 < r) :
    minimalBranchRhombus r x ∈ minimalRhombiCoordsIn (2 * r + 1) := by
  classical
  rw [minimalRhombiCoordsIn, Finset.mem_filter, mem_sixtyRhombiCoordsIn]
  rcases minimalBranchRhombus_obtuse_pair hx with ⟨p₁, p₂, hp₁₂, hEq, hbr⟩; rw [hEq]
  have hsub : rhombusCoords p₁ p₂ ⊆ triangularRowCoords (2 * r + 1) := fun z hz ↦ by
    simp only [rhombusCoords, Finset.mem_insert, Finset.mem_singleton] at hz
    rw [mem_triangularRowCoords]
    rcases hbr with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;>
      rcases hz with rfl | rfl | rfl | rfl <;>
      simp only [latticeRotCCW_fst, latticeRotCCW_snd, latticeRotCW_fst, latticeRotCW_snd] <;> omega
  have hR : IsSixtyRhombusCoords (rhombusCoords p₁ p₂) :=
    ⟨p₁, by simp [rhombusCoords], p₂, by simp [rhombusCoords], hp₁₂, rfl⟩
  rcases hbr with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
  · exact ⟨⟨hsub, hR⟩, hsub, hR,
      ⟨latticeRotCCW ((r : ℤ), 0) ((x.2 : ℤ), (r : ℤ)), by simp [rhombusCoords],
        by simp only [latticeRotCCW_fst]; omega⟩,
      ⟨((r : ℤ), 0), by simp [rhombusCoords], rfl⟩,
      ⟨latticeRotCW ((r : ℤ), 0) ((x.2 : ℤ), (r : ℤ)), by simp [rhombusCoords],
        by simp only [latticeRotCW_fst, latticeRotCW_snd]; omega⟩⟩
  · exact ⟨⟨hsub, hR⟩, hsub, hR, ⟨(0, (r : ℤ)), by simp [rhombusCoords], rfl⟩,
      ⟨latticeRotCW (0, (r : ℤ)) ((r : ℤ), (x.2 : ℤ) + 1), by simp [rhombusCoords],
        by simp only [latticeRotCW_snd]; omega⟩,
      ⟨latticeRotCCW (0, (r : ℤ)) ((r : ℤ), (x.2 : ℤ) + 1), by simp [rhombusCoords],
        by simp only [latticeRotCCW_fst, latticeRotCCW_snd]; omega⟩⟩
  · exact ⟨⟨hsub, hR⟩, hsub, hR,
      ⟨latticeRotCW ((r : ℤ), (r : ℤ)) ((x.2 : ℤ) + 1, (r : ℤ) - ((x.2 : ℤ) + 1)),
        by simp [rhombusCoords], by simp only [latticeRotCW_fst]; omega⟩,
      ⟨latticeRotCCW ((r : ℤ), (r : ℤ)) ((x.2 : ℤ) + 1, (r : ℤ) - ((x.2 : ℤ) + 1)),
        by simp [rhombusCoords], by simp only [latticeRotCCW_snd]; omega⟩,
      ⟨((r : ℤ), (r : ℤ)), by simp [rhombusCoords], by omega⟩⟩

private lemma minimalBranchRhombus_inj {r : ℕ} {x y : Fin 3 × ℕ} (hx : x.2 < r) (hy : y.2 < r)
    (heq : minimalBranchRhombus r x = minimalBranchRhombus r y) : x = y := by
  rcases minimalBranchRhombus_obtuse_pair hx with ⟨p₁, p₂, hp₁₂, hEx, hbx⟩
  rcases minimalBranchRhombus_obtuse_pair hy with ⟨q₁, q₂, hq₁₂, hEy, hby⟩
  rw [hEx, hEy] at heq
  have hpair := rhombusCoords_obtuse_unique hp₁₂ hq₁₂ heq
  have hmem1 : p₁ ∈ ({q₁, q₂} : Finset (ℤ × ℤ)) := hpair ▸ by simp
  have hmem2 : p₂ ∈ ({q₁, q₂} : Finset (ℤ × ℤ)) := hpair ▸ by simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2
  rcases hbx with ⟨hx0, rfl, rfl⟩ | ⟨hx0, rfl, rfl⟩ | ⟨hx0, rfl, rfl⟩ <;>
    rcases hby with ⟨hy0, rfl, rfl⟩ | ⟨hy0, rfl, rfl⟩ | ⟨hy0, rfl, rfl⟩ <;>
    simp only [Prod.mk.injEq] at hmem1 hmem2
  all_goals exact Prod.ext (Fin.ext (by
    have h1 := congrArg Fin.val hx0; have h2 := congrArg Fin.val hy0; omega)) (by omega)

private lemma minimalBranchRhombus_surj_aux {r : ℕ} {S : Finset (ℤ × ℤ)}
    (hsub : S ⊆ triangularRowCoords (2 * r + 1)) (hL : ∃ p ∈ S, p.1 = 0)
    (hB : ∃ p ∈ S, p.2 = 0) (hD : ∃ p ∈ S, p.1 + p.2 = ((2 * r + 1 : ℕ) : ℤ) - 1)
    {p₁ p₂ : ℤ × ℤ} (hp₁₂ : p₁ ≠ p₂) (hS_eq : S = rhombusCoords p₁ p₂)
    (hp₁_mid : triangularPoint p₁ ∈ triangularSideMidpoints (2 * r + 1)) :
    ∃ x ∈ (Finset.univ : Finset (Fin 3)) ×ˢ (Finset.range r), minimalBranchRhombus r x = S := by
  rcases hL with ⟨pL, hpL, hpL0⟩; rcases hB with ⟨pB, hpB, hpB0⟩; rcases hD with ⟨pD, hpD, hpD0⟩
  rw [triangularPoint_mem_triangularSideMidpoints_iff] at hp₁_mid
  have hp₁m : p₁ ∈ triangularRowCoords (2 * r + 1) := hsub (by rw [hS_eq]; simp [rhombusCoords])
  have hp₂m : p₂ ∈ triangularRowCoords (2 * r + 1) := hsub (by rw [hS_eq]; simp [rhombusCoords])
  have hp₃m : latticeRotCCW p₁ p₂ ∈ triangularRowCoords (2 * r + 1) :=
    hsub (by rw [hS_eq]; simp [rhombusCoords])
  have hp₄m : latticeRotCW p₁ p₂ ∈ triangularRowCoords (2 * r + 1) :=
    hsub (by rw [hS_eq]; simp [rhombusCoords])
  rw [mem_triangularRowCoords] at hp₁m hp₂m hp₃m hp₄m
  simp only [latticeRotCCW_fst, latticeRotCCW_snd, latticeRotCW_fst, latticeRotCW_snd] at hp₃m hp₄m
  have hr0 : 0 < r := by
    by_contra h0; have : r = 0 := by omega
    subst this; apply hp₁₂; ext <;> omega
  have hmem : ∀ p ∈ S, p = p₁ ∨ p = p₂ ∨ p = latticeRotCCW p₁ p₂ ∨ p = latticeRotCW p₁ p₂ :=
    fun p hp ↦ by rw [hS_eq] at hp; simpa only [rhombusCoords, Finset.mem_insert,
      Finset.mem_singleton] using hp
  rcases hp₁_mid with ⟨hm1, hm2⟩ | ⟨hm1, hm2⟩ | ⟨hm1, hm2⟩
  · have hp₁e : p₁ = ((r : ℤ), 0) := Prod.ext (by omega) hm2; rw [hp₁e] at hp₃m hp₄m
    have hyr : p₂.2 = (r : ℤ) := by
      rcases hmem pL hpL with h | h | h | h <;> rcases hmem pD hpD with k | k | k | k <;>
        rw [h] at hpL0 <;> rw [k] at hpD0 <;>
        ((try simp only [latticeRotCCW_fst, latticeRotCCW_snd, latticeRotCW_fst, latticeRotCW_snd,
          hp₁e] at hpL0 hpD0); omega)
    by_cases hxr : p₂.1 < (r : ℤ)
    · let k := p₂.1.toNat
      refine ⟨(0, k), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr (by omega)⟩,
        by rw [hS_eq, hp₁e, show p₂ = ((k : ℤ), (r : ℤ)) from Prod.ext (by omega) hyr]; rfl⟩
    · refine ⟨(2, r - 1), Finset.mem_product.mpr ⟨Finset.mem_univ _,
        Finset.mem_range.mpr (by omega)⟩, ?_⟩
      rw [hS_eq, rhombusCoords_symm, hp₁e,
        show p₂ = ((r : ℤ), (r : ℤ)) from Prod.ext (by omega) hyr]
      simp only [minimalBranchRhombus]; congr 2 <;> omega
  · have hp₁e : p₁ = (0, (r : ℤ)) := Prod.ext hm1 (by omega); rw [hp₁e] at hp₃m hp₄m
    have hxr : p₂.1 = (r : ℤ) := by
      rcases hmem pB hpB with h | h | h | h <;> rcases hmem pD hpD with k | k | k | k <;>
        rw [h] at hpB0 <;> rw [k] at hpD0 <;>
        ((try simp only [latticeRotCCW_fst, latticeRotCCW_snd, latticeRotCW_fst, latticeRotCW_snd,
          hp₁e] at hpB0 hpD0); omega)
    by_cases hy0 : p₂.2 = 0
    · refine ⟨(0, 0), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr hr0⟩, ?_⟩
      rw [hS_eq, rhombusCoords_symm, hp₁e, show p₂ = ((r : ℤ), 0) from Prod.ext hxr hy0]; rfl
    · let k := (p₂.2 - 1).toNat
      refine ⟨(1, k), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr (by omega)⟩,
        by rw [hS_eq, hp₁e, show p₂ = ((r : ℤ), (k : ℤ) + 1) from Prod.ext hxr (by omega)]; rfl⟩
  · have hp₁e : p₁ = ((r : ℤ), (r : ℤ)) := Prod.ext (by omega) (by omega); rw [hp₁e] at hp₃m hp₄m
    have hsum : p₂.1 + p₂.2 = (r : ℤ) := by
      rcases hmem pL hpL with h | h | h | h <;> rcases hmem pB hpB with k | k | k | k <;>
        rw [h] at hpL0 <;> rw [k] at hpB0 <;>
        ((try simp only [latticeRotCCW_fst, latticeRotCCW_snd, latticeRotCW_fst, latticeRotCW_snd,
          hp₁e] at hpL0 hpB0); omega)
    by_cases hx0 : p₂.1 = 0
    · refine ⟨(1, r - 1), Finset.mem_product.mpr ⟨Finset.mem_univ _,
        Finset.mem_range.mpr (by omega)⟩, ?_⟩
      rw [hS_eq, rhombusCoords_symm, hp₁e, show p₂ = (0, (r : ℤ)) from Prod.ext hx0 (by omega)]
      simp only [minimalBranchRhombus]; congr 2; omega
    · let k := (p₂.1 - 1).toNat
      refine ⟨(2, k), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr (by omega)⟩,
        by rw [hS_eq, hp₁e, show p₂ = ((k : ℤ) + 1, (r : ℤ) - ((k : ℤ) + 1)) from
          Prod.ext (by omega) (by omega)]; rfl⟩

private lemma minimalBranchRhombus_surj {r : ℕ} {S : Finset (ℤ × ℤ)}
    (hS : S ∈ minimalRhombiCoordsIn (2 * r + 1)) :
    ∃ x ∈ (Finset.univ : Finset (Fin 3)) ×ˢ (Finset.range r), minimalBranchRhombus r x = S := by
  classical
  rw [minimalRhombiCoordsIn, Finset.mem_filter, mem_sixtyRhombiCoordsIn] at hS
  rcases hS with ⟨_, hsub, ⟨q₁, _, q₂, _, hq₁₂, hSeq⟩, hL, hB, hD⟩
  have hminR : IsMinimallyContainedRhombus (2 * r + 1)
      (S.map ⟨triangularPoint, triangularPoint_injective⟩) :=
    isMinimallyContainedRhombus_map_triangularPoint_iff.mpr
      ⟨hsub, ⟨q₁, hSeq ▸ by simp [rhombusCoords], q₂, hSeq ▸ by simp [rhombusCoords], hq₁₂, hSeq⟩,
        hL, hB, hD⟩
  have hobtR : IsSixtyRhombusWithObtuse (S.map ⟨triangularPoint, triangularPoint_injective⟩)
      (triangularPoint q₁) (triangularPoint q₂) :=
    isSixtyRhombusWithObtuse_map_triangularPoint_iff.mpr ⟨hq₁₂, hSeq⟩
  rcases obtuse_mem_triangularSideMidpoints_of_minimal hminR hobtR with h1 | h2
  · exact minimalBranchRhombus_surj_aux hsub hL hB hD hq₁₂ hSeq h1
  · exact minimalBranchRhombus_surj_aux hsub hL hB hD hq₁₂.symm
      (hSeq.trans (rhombusCoords_symm q₁ q₂)) h2

/-- When `k` is odd, $2 m(k) = 3 (k - 1)$. -/
theorem two_mul_minimalRhombusCount_of_odd {k : ℕ} (hk : Odd k) :
    2 * minimalRhombusCount k = 3 * (k - 1) := by
  rcases hk with ⟨r, rfl⟩; rw [minimalRhombusCount_eq_coords]
  have hcard : #(minimalRhombiCoordsIn (2 * r + 1)) =
      #((Finset.univ : Finset (Fin 3)) ×ˢ (Finset.range r)) := by
    symm; refine Finset.card_nbij (minimalBranchRhombus r) ?_ ?_ ?_
    · intro x hx; rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at hx
      exact minimalBranchRhombus_mem hx.2
    · intro x hx y hy heq; rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at hx hy
      exact minimalBranchRhombus_inj hx.2 hy.2 heq
    · intro S hS; rw [Finset.mem_coe] at hS
      rcases minimalBranchRhombus_surj hS with ⟨x, hx, heq⟩
      exact ⟨x, Finset.mem_coe.mpr hx, heq⟩
  rw [hcard, Finset.card_product, Finset.card_univ, Fintype.card_fin, Finset.card_range]; omega

/-- When `k` is odd, $m(k) = 3 (k - 1) / 2$. -/
theorem minimalRhombusCount_of_odd {k : ℕ} (hk : Odd k) :
    minimalRhombusCount k = 3 * (k - 1) / 2 := by
  have h := two_mul_minimalRhombusCount_of_odd hk; omega

/-! ### Minimal upright subtriangle decomposition and closed-form pair counts -/

/-- Number $h(k) = \frac{(n + 1 - k)(n + 2 - k)}{2}$ of upright $k$-row subtriangles of $T_n$. -/
def subtriangleMultiplicity (n k : ℕ) : ℕ := (n + 1 - k) * (n + 2 - k) / 2
/-- Definitional unfolding of `Combinatorics.Grid.subtriangleMultiplicity`. -/
theorem subtriangleMultiplicity_def (n k : ℕ) :
    subtriangleMultiplicity n k = (n + 1 - k) * (n + 2 - k) / 2 := rfl

private lemma isSixtyRhombusCoords_shift {S : Finset (ℤ × ℤ)} (t : ℤ × ℤ) :
    IsSixtyRhombusCoords (S.image (· + t)) ↔ IsSixtyRhombusCoords S := by
  have hccw : ∀ p q : ℤ × ℤ, latticeRotCCW (p + t) (q + t) = latticeRotCCW p q + t := fun p q ↦ by
    ext <;> simp <;> omega
  have hcw : ∀ p q : ℤ × ℤ, latticeRotCW (p + t) (q + t) = latticeRotCW p q + t := fun p q ↦ by
    ext <;> simp <;> omega
  have hrhomb : ∀ p₁ p₂ : ℤ × ℤ,
      rhombusCoords (p₁ + t) (p₂ + t) = (rhombusCoords p₁ p₂).image (· + t) := fun p₁ p₂ ↦ by
    ext z; simp only [rhombusCoords, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton,
      hccw, hcw]
    exact ⟨by rintro (rfl | rfl | rfl | rfl); exacts [⟨p₁, Or.inl rfl, rfl⟩,
      ⟨p₂, Or.inr (Or.inl rfl), rfl⟩, ⟨latticeRotCCW p₁ p₂, Or.inr (Or.inr (Or.inl rfl)), rfl⟩,
      ⟨latticeRotCW p₁ p₂, Or.inr (Or.inr (Or.inr rfl)), rfl⟩],
      by rintro ⟨w, rfl | rfl | rfl | rfl, rfl⟩; exacts [Or.inl rfl, Or.inr (Or.inl rfl),
      Or.inr (Or.inr (Or.inl rfl)), Or.inr (Or.inr (Or.inr rfl))]⟩
  refine ⟨fun ⟨q₁, hq₁, q₂, hq₂, hq₁₂, hSeq⟩ ↦ ?_, fun ⟨p₁, hp₁, p₂, hp₂, hp₁₂, hSeq⟩ ↦ ?_⟩
  · rcases Finset.mem_image.mp hq₁ with ⟨p₁, hp₁, rfl⟩
    rcases Finset.mem_image.mp hq₂ with ⟨p₂, hp₂, rfl⟩
    refine ⟨p₁, hp₁, p₂, hp₂, fun h ↦ hq₁₂ (congrArg (· + t) h), ?_⟩
    rw [hrhomb] at hSeq; exact Finset.image_injective (add_left_injective t) hSeq
  · exact ⟨p₁ + t, Finset.mem_image_of_mem _ hp₁, p₂ + t, Finset.mem_image_of_mem _ hp₂,
      fun h ↦ hp₁₂ (add_right_cancel h), by rw [hrhomb, ← hSeq]⟩

private lemma shift_image_bounds {S : Finset (ℤ × ℤ)} {k : ℕ} {t : ℤ × ℤ}
    (hsub : S ⊆ triangularRowCoords k) {p : ℤ × ℤ} (hp : p ∈ S.image (· + t)) :
    t.1 ≤ p.1 ∧ t.2 ≤ p.2 ∧ p.1 + p.2 ≤ t.1 + t.2 + (k : ℤ) - 1 := by
  rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
  have hqm := mem_triangularRowCoords.mp (hsub hq); dsimp; omega

/-- Decomposition of $a_2(n)$ over minimally contained $60^\circ$–$120^\circ$ rhombi in upright
subtriangles $T_k \subseteq T_n$ ($3 \le k \le n$):
$a_2(n) = \sum_{k=3}^{n} h(k)\,m(k)$. -/
theorem pairCountTwo_eq_sum_minimalRhombusCount (n : ℕ) :
    pairCountTwo n = ∑ k ∈ Finset.Icc 3 n, subtriangleMultiplicity n k * minimalRhombusCount k := by
  classical
  rw [← card_sixtyRhombiIn, sixtyRhombiIn_eq_map, Finset.card_map]
  let B : Finset (Σ _k : ℕ, (ℤ × ℤ) × Finset (ℤ × ℤ)) :=
    (Finset.Icc 3 n).sigma fun k ↦ (triangularRowCoords (n + 1 - k)) ×ˢ (minimalRhombiCoordsIn k)
  have hB_card :
      #B = ∑ k ∈ Finset.Icc 3 n, subtriangleMultiplicity n k * minimalRhombusCount k := by
    rw [Finset.card_sigma]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    rw [Finset.card_product, card_triangularRowCoords, subtriangleMultiplicity_def,
      minimalRhombusCount_eq_coords, show n + 1 - k + 1 = n + 2 - k by omega]
  rw [← hB_card]; symm
  refine Finset.card_nbij (fun x ↦ x.2.2.image (· + x.2.1)) ?_ ?_ ?_
  · rintro ⟨k, t, S₀⟩ hx
    simp only [B, Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_product] at hx
    rcases hx with ⟨_, ht, hS₀⟩
    rw [minimalRhombiCoordsIn, Finset.mem_filter, mem_sixtyRhombiCoordsIn] at hS₀
    rw [mem_triangularRowCoords] at ht; rw [Finset.mem_coe, mem_sixtyRhombiCoordsIn]
    refine ⟨fun z hz ↦ ?_, (isSixtyRhombusCoords_shift t).mpr hS₀.1.2⟩
    rcases Finset.mem_image.mp hz with ⟨p, hp, rfl⟩
    have hpm := mem_triangularRowCoords.mp (hS₀.2.1 hp)
    rw [mem_triangularRowCoords]; simp only [Prod.fst_add, Prod.snd_add]; omega
  · rintro ⟨k₁, t₁, S₁⟩ hx₁ ⟨k₂, t₂, S₂⟩ hx₂ heq; dsimp only at heq
    simp only [B, Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_product] at hx₁ hx₂
    have hS₁ := hx₁.2.2; have hS₂ := hx₂.2.2
    rw [minimalRhombiCoordsIn, Finset.mem_filter, mem_sixtyRhombiCoordsIn] at hS₁ hS₂
    rcases hS₁ with ⟨_, hsub₁, _, ⟨pL₁, hpL₁, hpL₁0⟩, ⟨pB₁, hpB₁, hpB₁0⟩, ⟨pD₁, hpD₁, hpD₁0⟩⟩
    rcases hS₂ with ⟨_, hsub₂, _, ⟨pL₂, hpL₂, hpL₂0⟩, ⟨pB₂, hpB₂, hpB₂0⟩, ⟨pD₂, hpD₂, hpD₂0⟩⟩
    have ht_eq : t₁ = t₂ := Prod.ext (by
      have h12 := (shift_image_bounds hsub₂ (heq ▸ Finset.mem_image_of_mem _ hpL₁)).1
      have h21 := (shift_image_bounds hsub₁ (heq.symm ▸ Finset.mem_image_of_mem _ hpL₂)).1
      dsimp at h12 h21; omega) (by
      have h12 := (shift_image_bounds hsub₂ (heq ▸ Finset.mem_image_of_mem _ hpB₁)).2.1
      have h21 := (shift_image_bounds hsub₁ (heq.symm ▸ Finset.mem_image_of_mem _ hpB₂)).2.1
      dsimp at h12 h21; omega)
    have hk_eq : k₁ = k₂ := by
      have h12 := (shift_image_bounds hsub₂ (heq ▸ Finset.mem_image_of_mem _ hpD₁)).2.2
      have h21 := (shift_image_bounds hsub₁ (heq.symm ▸ Finset.mem_image_of_mem _ hpD₂)).2.2
      rw [ht_eq] at h12 h21; dsimp at h12 h21; omega
    subst hk_eq
    have hS_eq : S₁ = S₂ := by
      rw [← ht_eq] at heq; exact Finset.image_injective (add_left_injective t₁) heq
    rw [ht_eq, hS_eq]
  · intro S hS; rw [Finset.mem_coe, mem_sixtyRhombiCoordsIn] at hS
    have hSR := hS.2; rcases hS with ⟨hSsub, p₁, hp₁, _⟩
    have hne : S.Nonempty := ⟨p₁, hp₁⟩
    let t₁ := (S.image Prod.fst).min' (hne.image _); let t₂ := (S.image Prod.snd).min' (hne.image _)
    let M := (S.image fun p : ℤ × ℤ ↦ p.1 + p.2).max' (hne.image _)
    let k := (M - t₁ - t₂ + 1).toNat; let S₀ := S.image (· - (t₁, t₂))
    rcases Finset.mem_image.mp (Finset.min'_mem _ (hne.image Prod.fst)) with ⟨pL, hpL, hpL_eq⟩
    rcases Finset.mem_image.mp (Finset.min'_mem _ (hne.image Prod.snd)) with ⟨pB, hpB, hpB_eq⟩
    rcases Finset.mem_image.mp (Finset.max'_mem _ (hne.image fun p : ℤ × ℤ ↦ p.1 + p.2))
      with ⟨pD, hpD, hpD_eq⟩
    have hle_t₁ : ∀ p ∈ S, t₁ ≤ p.1 := fun p hp ↦ Finset.min'_le _ _ (Finset.mem_image_of_mem _ hp)
    have hle_t₂ : ∀ p ∈ S, t₂ ≤ p.2 := fun p hp ↦ Finset.min'_le _ _ (Finset.mem_image_of_mem _ hp)
    have hle_M : ∀ p ∈ S, p.1 + p.2 ≤ M := fun p hp ↦
      Finset.le_max' _ (p.1 + p.2) (Finset.mem_image_of_mem (fun q : ℤ × ℤ ↦ q.1 + q.2) hp)
    have hp₁t := hle_t₁ p₁ hp₁; have hp₂t := hle_t₂ p₁ hp₁; have hp₁M := hle_M p₁ hp₁
    have hk_cast : (k : ℤ) = M - t₁ - t₂ + 1 := by dsimp [k]; omega
    have hpLm := mem_triangularRowCoords.mp (hSsub hpL)
    have hpBm := mem_triangularRowCoords.mp (hSsub hpB)
    have hpDm := mem_triangularRowCoords.mp (hSsub hpD)
    have hS₀_sub : S₀ ⊆ triangularRowCoords k := fun z hz ↦ by
      rcases Finset.mem_image.mp hz with ⟨p, hp, rfl⟩
      have h1 := hle_t₁ p hp; have h2 := hle_t₂ p hp; have h3 := hle_M p hp
      rw [mem_triangularRowCoords]; dsimp; omega
    have him : S₀.image (· + (t₁, t₂)) = S := by
      ext p; simp only [S₀, Finset.mem_image]
      exact ⟨fun ⟨q, ⟨r, hr, hrq⟩, hq⟩ ↦ by rw [← hq, ← hrq, sub_add_cancel]; exact hr,
        fun hp ↦ ⟨p - (t₁, t₂), ⟨p, hp, rfl⟩, sub_add_cancel p (t₁, t₂)⟩⟩
    have hR₀ : IsSixtyRhombusCoords S₀ := by
      rw [← isSixtyRhombusCoords_shift (t₁, t₂), him]; exact hSR
    have hk3 : 3 ≤ k := three_le_of_subset_triangularRowCoords_four hS₀_sub (by
      have := (isSixtyRhombus_map_triangularPoint_iff.mpr hR₀).card_eq_four
      rwa [Finset.card_map] at this)
    refine ⟨⟨k, (t₁, t₂), S₀⟩, ?_, him⟩
    simp only [B, Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_product,
      minimalRhombiCoordsIn, Finset.mem_filter, mem_sixtyRhombiCoordsIn]
    exact ⟨⟨hk3, by omega⟩, mem_triangularRowCoords.mpr (by dsimp; omega),
      ⟨⟨hS₀_sub, hR₀⟩, hS₀_sub, hR₀,
        ⟨pL - (t₁, t₂), Finset.mem_image_of_mem _ hpL, by dsimp; omega⟩,
        ⟨pB - (t₁, t₂), Finset.mem_image_of_mem _ hpB, by dsimp; omega⟩,
        ⟨pD - (t₁, t₂), Finset.mem_image_of_mem _ hpD, by dsimp; omega⟩⟩⟩

private lemma odd_poly_sum_aux (r : ℕ) :
    3 * (∑ i ∈ Finset.range r, (2 * i + 1) * (2 * i + 2)) = 4 * r ^ 3 + 3 * r ^ 2 - r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have h1 : r ≤ 4 * r ^ 3 + 3 * r ^ 2 := by nlinarith
    have h2 : r + 1 ≤ 4 * (r + 1) ^ 3 + 3 * (r + 1) ^ 2 := by nlinarith
    zify [h1, h2] at ih ⊢; linarith

private lemma odd_weighted_sum_aux (r : ℕ) :
    ∑ i ∈ Finset.range r, (2 * i + 1) * (2 * i + 2) * (6 * (r - i)) =
      2 * r ^ 2 * (r + 1) * (r + 2) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, show r + 1 - r = 1 by omega, mul_one]
    have hsplit : ∑ i ∈ Finset.range r, (2 * i + 1) * (2 * i + 2) * (6 * (r + 1 - i)) =
        (∑ i ∈ Finset.range r, (2 * i + 1) * (2 * i + 2) * (6 * (r - i))) +
          6 * ∑ i ∈ Finset.range r, (2 * i + 1) * (2 * i + 2) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i hi ↦ by
        rw [Finset.mem_range] at hi; rw [show r + 1 - i = (r - i) + 1 by omega]; ring
    rw [hsplit, ih]; have hT := odd_poly_sum_aux r
    have hle : r ≤ 4 * r ^ 3 + 3 * r ^ 2 := by nlinarith
    zify [hle] at hT ⊢; linarith

private lemma even_poly_sum_aux (s : ℕ) :
    3 * (∑ i ∈ Finset.range s, (2 * i + 2) * (2 * i + 3)) = 4 * s ^ 3 + 9 * s ^ 2 + 5 * s := by
  induction s with | zero => simp | succ s ih => rw [Finset.sum_range_succ, mul_add, ih]; ring

private lemma even_weighted_sum_aux (s : ℕ) :
    ∑ i ∈ Finset.range s, (2 * i + 2) * (2 * i + 3) * (6 * (s - i)) =
      2 * s * (s + 1) * (s + 2) ^ 2 := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Finset.sum_range_succ, show s + 1 - s = 1 by omega, mul_one]
    have hsplit : ∑ i ∈ Finset.range s, (2 * i + 2) * (2 * i + 3) * (6 * (s + 1 - i)) =
        (∑ i ∈ Finset.range s, (2 * i + 2) * (2 * i + 3) * (6 * (s - i))) +
          6 * ∑ i ∈ Finset.range s, (2 * i + 2) * (2 * i + 3) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i hi ↦ by
        rw [Finset.mem_range] at hi; rw [show s + 1 - i = (s - i) + 1 by omega]; ring
    rw [hsplit, ih]; have hT := even_poly_sum_aux s; zify at hT ⊢; linarith

private lemma sum_Icc_three_filter_odd (n : ℕ) (g : ℕ → ℕ) :
    ∑ k ∈ (Finset.Icc 3 n).filter Odd, g k =
      ∑ i ∈ Finset.range ((n - 1) / 2), g (2 * ((n - 1) / 2 - i) + 1) := by
  refine Finset.sum_nbij' (fun k ↦ (n - 1) / 2 - (k - 1) / 2)
    (fun i ↦ 2 * ((n - 1) / 2 - i) + 1) ?_ ?_ ?_ ?_ ?_
  · intro k hk; rw [Finset.mem_filter, Finset.mem_Icc] at hk; rw [Finset.mem_range]
    rcases hk.2 with ⟨j, rfl⟩; omega
  · intro i hi; rw [Finset.mem_range] at hi; rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by omega, by omega⟩, ⟨(n - 1) / 2 - i, rfl⟩⟩
  · intro k hk; rw [Finset.mem_filter, Finset.mem_Icc] at hk; rcases hk.2 with ⟨j, rfl⟩; omega
  · intro i hi; rw [Finset.mem_range] at hi; omega
  · intro k hk; rw [Finset.mem_filter, Finset.mem_Icc] at hk; rcases hk.2 with ⟨j, rfl⟩
    exact congrArg g (by omega)

private lemma four_mul_pairCountTwo_eq_sum (n : ℕ) :
    4 * pairCountTwo n =
      ∑ i ∈ Finset.range ((n - 1) / 2),
        (n - 2 * ((n - 1) / 2 - i)) * (n + 1 - 2 * ((n - 1) / 2 - i)) *
          (6 * ((n - 1) / 2 - i)) := by
  rw [pairCountTwo_eq_sum_minimalRhombusCount, Finset.mul_sum]
  have hterm : ∑ k ∈ Finset.Icc 3 n, 4 * (subtriangleMultiplicity n k * minimalRhombusCount k) =
      ∑ k ∈ Finset.Icc 3 n, (if Odd k then (n + 1 - k) * (n + 2 - k) * (3 * (k - 1)) else 0) :=
    Finset.sum_congr rfl fun k hk ↦ by
      rw [Finset.mem_Icc] at hk
      have hsub : 2 * subtriangleMultiplicity n k = (n + 1 - k) * (n + 2 - k) := by
        rw [subtriangleMultiplicity_def, show n + 2 - k = n + 1 - k + 1 by omega,
          ← card_triangularRowCoords, two_mul_card_triangularRowCoords]
      by_cases hk_odd : Odd k
      · simp only [hk_odd, ↓reduceIte]; have hm := two_mul_minimalRhombusCount_of_odd hk_odd
        calc 4 * (subtriangleMultiplicity n k * minimalRhombusCount k)
            = (2 * subtriangleMultiplicity n k) * (2 * minimalRhombusCount k) := by ring
          _ = (n + 1 - k) * (n + 2 - k) * (3 * (k - 1)) := by rw [hsub, hm]
      · simp only [hk_odd, ↓reduceIte,
          minimalRhombusCount_of_even (Nat.not_odd_iff_even.mp hk_odd)]; ring
  rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, sum_Icc_three_filter_odd]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [show n + 1 - (2 * ((n - 1) / 2 - i) + 1) = n - 2 * ((n - 1) / 2 - i) by omega,
      show n + 2 - (2 * ((n - 1) / 2 - i) + 1) = n + 1 - 2 * ((n - 1) / 2 - i) by omega,
      show 3 * (2 * ((n - 1) / 2 - i) + 1 - 1) = 6 * ((n - 1) / 2 - i) by omega]

/-- For odd $n$, $32\,a_2(n) = (n - 1)^2 (n + 1) (n + 3)$. -/
theorem thirtyTwo_mul_pairCountTwo_of_odd {n : ℕ} (hn : Odd n) :
    32 * pairCountTwo n = (n - 1) ^ 2 * (n + 1) * (n + 3) := by
  rcases hn with ⟨r, rfl⟩; have hsum := four_mul_pairCountTwo_eq_sum (2 * r + 1)
  rw [show (2 * r + 1 - 1) / 2 = r by omega] at hsum
  have hcongr : ∑ i ∈ Finset.range r,
        (2 * r + 1 - 2 * (r - i)) * (2 * r + 1 + 1 - 2 * (r - i)) * (6 * (r - i)) =
      ∑ i ∈ Finset.range r, (2 * i + 1) * (2 * i + 2) * (6 * (r - i)) :=
    Finset.sum_congr rfl fun i hi ↦ by
      rw [Finset.mem_range] at hi; rw [show 2 * r + 1 - 2 * (r - i) = 2 * i + 1 by omega,
        show 2 * r + 1 + 1 - 2 * (r - i) = 2 * i + 2 by omega]
  rw [hcongr, odd_weighted_sum_aux] at hsum
  have hmul : 32 * pairCountTwo (2 * r + 1) = 8 * (4 * pairCountTwo (2 * r + 1)) := by ring
  rw [hmul, hsum, show 2 * r + 1 - 1 = 2 * r by omega]; ring

/-- Divisibility $32 \mid (n - 1)^2 (n + 1) (n + 3)$ for odd $n$. -/
theorem thirtyTwo_dvd_pairCountTwo_odd_numer {n : ℕ} (hn : Odd n) :
    32 ∣ (n - 1) ^ 2 * (n + 1) * (n + 3) :=
  ⟨pairCountTwo n, (thirtyTwo_mul_pairCountTwo_of_odd hn).symm⟩

/-- Closed-form formula $a_2(n) = (n - 1)^2 (n + 1) (n + 3) / 32$ for odd $n$. -/
theorem pairCountTwo_of_odd {n : ℕ} (hn : Odd n) :
    pairCountTwo n = (n - 1) ^ 2 * (n + 1) * (n + 3) / 32 := by
  rw [← thirtyTwo_mul_pairCountTwo_of_odd hn, Nat.mul_div_right _ (by decide)]

/-- For even $n$, $32\,a_2(n) = n (n - 2) (n + 2)^2$. -/
theorem thirtyTwo_mul_pairCountTwo_of_even {n : ℕ} (hn : Even n) :
    32 * pairCountTwo n = n * (n - 2) * (n + 2) ^ 2 := by
  rcases hn with ⟨r, rfl⟩; cases r with
  | zero =>
    have hsum := four_mul_pairCountTwo_eq_sum 0
    simp only [Nat.zero_sub, Nat.zero_div, Finset.range_zero, Finset.sum_empty] at hsum
    simp only [add_zero, show pairCountTwo 0 = 0 by omega]; decide
  | succ s =>
    rw [show s + 1 + (s + 1) = 2 * s + 2 by omega]
    have hsum := four_mul_pairCountTwo_eq_sum (2 * s + 2)
    rw [show (2 * s + 2 - 1) / 2 = s by omega] at hsum
    have hcongr : ∑ i ∈ Finset.range s,
          (2 * s + 2 - 2 * (s - i)) * (2 * s + 2 + 1 - 2 * (s - i)) * (6 * (s - i)) =
        ∑ i ∈ Finset.range s, (2 * i + 2) * (2 * i + 3) * (6 * (s - i)) :=
      Finset.sum_congr rfl fun i hi ↦ by
        rw [Finset.mem_range] at hi; rw [show 2 * s + 2 - 2 * (s - i) = 2 * i + 2 by omega,
          show 2 * s + 2 + 1 - 2 * (s - i) = 2 * i + 3 by omega]
    rw [hcongr, even_weighted_sum_aux] at hsum
    have hmul : 32 * pairCountTwo (2 * s + 2) = 8 * (4 * pairCountTwo (2 * s + 2)) := by ring
    rw [hmul, hsum, show 2 * s + 2 - 2 = 2 * s by omega]; ring

/-- Divisibility $32 \mid n (n - 2) (n + 2)^2$ for even $n$. -/
theorem thirtyTwo_dvd_pairCountTwo_even_numer {n : ℕ} (hn : Even n) :
    32 ∣ n * (n - 2) * (n + 2) ^ 2 :=
  ⟨pairCountTwo n, (thirtyTwo_mul_pairCountTwo_of_even hn).symm⟩

/-- Closed-form formula $a_2(n) = n (n - 2) (n + 2)^2 / 32$ for even $n$. -/
theorem pairCountTwo_of_even {n : ℕ} (hn : Even n) :
    pairCountTwo n = n * (n - 2) * (n + 2) ^ 2 / 32 := by
  rw [← thirtyTwo_mul_pairCountTwo_of_even hn, Nat.mul_div_right _ (by decide)]

/-- For odd $n$, $16\,a_1(n) = (n^2 - 1)(n^2 + 2n + 3)$. -/
theorem sixteen_mul_pairCountOne_of_odd {n : ℕ} (hn : Odd n) :
    16 * pairCountOne n = (n ^ 2 - 1) * (n ^ 2 + 2 * n + 3) := by
  have h1 := pairCountOne_add_two_mul_pairCountTwo n
  have h2 := triangularPairCount_eq_three_mul_triangularEquilateralCount n
  have h8 := eight_mul_triangularPairCount n; have h32 := thirtyTwo_mul_pairCountTwo_of_odd hn
  have hpos : 1 ≤ n := by rcases hn with ⟨r, rfl⟩; omega
  have hnsq : 1 ≤ n ^ 2 := by nlinarith
  have hle := sq_add_two_mul_le_pow_four_add_two_mul_cube n; rw [Nat.sub_sub] at h8
  zify [hpos, hnsq, hle] at h1 h2 h8 h32 ⊢; nlinarith

/-- Divisibility $16 \mid (n^2 - 1)(n^2 + 2n + 3)$ for odd $n$. -/
theorem sixteen_dvd_pairCountOne_odd_numer {n : ℕ} (hn : Odd n) :
    16 ∣ (n ^ 2 - 1) * (n ^ 2 + 2 * n + 3) :=
  ⟨pairCountOne n, (sixteen_mul_pairCountOne_of_odd hn).symm⟩

/-- Closed-form formula $a_1(n) = (n^2 - 1)(n^2 + 2n + 3) / 16$ for odd $n$. -/
theorem pairCountOne_of_odd {n : ℕ} (hn : Odd n) :
    pairCountOne n = (n ^ 2 - 1) * (n ^ 2 + 2 * n + 3) / 16 := by
  rw [← sixteen_mul_pairCountOne_of_odd hn, Nat.mul_div_right _ (by decide)]

/-- For even $n$, $16\,a_1(n) = n (n + 2) (n^2 + 2)$. -/
theorem sixteen_mul_pairCountOne_of_even {n : ℕ} (hn : Even n) :
    16 * pairCountOne n = n * (n + 2) * (n ^ 2 + 2) := by
  have h1 := pairCountOne_add_two_mul_pairCountTwo n
  have h2 := triangularPairCount_eq_three_mul_triangularEquilateralCount n
  have h8 := eight_mul_triangularPairCount n; have h32 := thirtyTwo_mul_pairCountTwo_of_even hn
  have hle := sq_add_two_mul_le_pow_four_add_two_mul_cube n; rw [Nat.sub_sub] at h8
  rcases eq_or_ne n 0 with rfl | _
  · zify [hle] at h1 h2 h8 h32 ⊢; nlinarith
  · have h2n : 2 ≤ n := by rcases hn with ⟨r, rfl⟩; omega
    zify [h2n, hle] at h1 h2 h8 h32 ⊢; nlinarith

/-- Divisibility $16 \mid n (n + 2) (n^2 + 2)$ for even $n$. -/
theorem sixteen_dvd_pairCountOne_even_numer {n : ℕ} (hn : Even n) :
    16 ∣ n * (n + 2) * (n ^ 2 + 2) :=
  ⟨pairCountOne n, (sixteen_mul_pairCountOne_of_even hn).symm⟩

/-- Closed-form formula $a_1(n) = n (n + 2) (n^2 + 2) / 16$ for even $n$. -/
theorem pairCountOne_of_even {n : ℕ} (hn : Even n) :
    pairCountOne n = n * (n + 2) * (n ^ 2 + 2) / 16 := by
  rw [← sixteen_mul_pairCountOne_of_even hn, Nat.mul_div_right _ (by decide)]

/-- Equality $a_0(n) = a_2(n)$ for all $n \in \mathbb{N}$. -/
theorem pairCountZero_eq_pairCountTwo (n : ℕ) : pairCountZero n = pairCountTwo n := by
  have hsum := pairCountZero_add_one_add_two n
  have hinc := pairCountOne_add_two_mul_pairCountTwo n
  have havg := triangularPairCount_eq_three_mul_triangularEquilateralCount n; omega

/-- Existence of a bijection between the $0$-triangle pairs and $2$-triangle pairs of $T_n$. -/
theorem nonempty_equiv_zeroPairs_twoPairs (n : ℕ) :
    Nonempty
      ({P : Finset (EuclideanSpace ℝ (Fin 2)) //
          P ∈ (triangularRowLattice n).powersetCard 2 ∧ pairEquilateralCount n P = 0} ≃
       {P : Finset (EuclideanSpace ℝ (Fin 2)) //
          P ∈ (triangularRowLattice n).powersetCard 2 ∧ pairEquilateralCount n P = 2}) := by
  classical
  let s₀ := ((triangularRowLattice n).powersetCard 2).filter fun P ↦ pairEquilateralCount n P = 0
  let s₂ := ((triangularRowLattice n).powersetCard 2).filter fun P ↦ pairEquilateralCount n P = 2
  have hcard : Fintype.card s₀ = Fintype.card s₂ := by
    simp only [Fintype.card_coe]; exact pairCountZero_eq_pairCountTwo n
  refine ⟨(Equiv.subtypeEquivRight fun P ↦ by simp [s₀]).trans
    ((Fintype.equivOfCardEq hcard).trans (Equiv.subtypeEquivRight fun P ↦ by simp [s₂]))⟩

/-- Warmup count $a_2(4) = 9$ for $T_4$. -/
theorem pairCountTwo_four : pairCountTwo 4 = 9 := by rw [pairCountTwo_of_even (by decide)]; decide
/-- Warmup count $a_1(4) = 27$ for $T_4$. -/
theorem pairCountOne_four : pairCountOne 4 = 27 := by rw [pairCountOne_of_even (by decide)]; decide
/-- Warmup count $a_0(4) = 9$ for $T_4$. -/
theorem pairCountZero_four : pairCountZero 4 = 9 := by
  rw [pairCountZero_eq_pairCountTwo, pairCountTwo_four]

end Papers.arxiv_2405_12321
