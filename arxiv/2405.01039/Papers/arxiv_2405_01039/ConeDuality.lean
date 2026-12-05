module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yasuko Matsui, Takeshi Naitoh, Ping Zhan,
   "A first efficient algorithm for enumerating all the extreme points of a bisubmodular
   polyhedron", arXiv:2405.01039, https://arxiv.org/abs/2405.01039. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_01039.SignedPoset

import CslibFrontier.Foundations.LinearAlgebra.Matrix.Farkas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cone Duality, Level-Set Decomposition, and Hasse Diagram Uniqueness

This module develops the polyhedral cone duality and Hasse diagram uniqueness results underlying
Section 2.2 of Yasuko Matsui, Takeshi Naitoh, and Ping Zhan, *"A first efficient algorithm for
enumerating all the extreme points of a bisubmodular polyhedron"* (`arXiv:2405.01039`):

## Main definitions

* `arcReal`: coercion `ℤ^N → ℝ^N` of a bidirected arc boundary vector.
* `allBidirectedBoundaries`, `BidirectedGraph.arcFinset`: finite enumeration of valid arc
  boundaries in `ℤ^N` and of `G.arcs`.
* `arcCone`: the finitely generated convex cone spanned by `{arcReal v | v ∈ G.arcs}`.
* `strictExtVec`, `BidirectedGraph.extremeRays`: strict linear extension and cone-extreme arcs.

## Main results

* `level_set_decomposition`: every real vector `u` with `⟨v, u⟩ ≤ 0` for all `v ∈ G.arcs` is a
  nonnegative linear combination of characteristic vectors of ideals in `G.ideals`.
* `mem_arcCone_iff_forall_ideals`: via Farkas' lemma
  (`CslibFrontier.Foundations.LinearAlgebra.Matrix.Farkas`),
  `w ∈ arcCone G ↔ ∀ A ∈ G.ideals, evalSigned w A ≤ 0`.
* `hasseDiagram_eq_extremeRays`, `isHasseDiagramOf_hasseDiagram`,
  `eq_hasseDiagram_of_isHasseDiagramOf`: every signed poset `G` admits a unique minimum generating
  subgraph `G.hasseDiagram`, coinciding with its cone-extreme rays.
* `exists_separating_functional_of_mem_hasseDiagram`, `eq_or_neg_of_mem_tc_addNegArc_dot_zero`:
  separating linear functional for a Hasse arc `a` showing that `±a` is the unique opposing pair
  in the transitive closure of `G ∪ {-a}`.
-/

public section

namespace Papers.arxiv_2405_01039

open Finset Set

private lemma sum_neg_of_nonpos_of_exists_neg {ι : Type*} {s : Finset ι} {g : ι → ℝ}
    (hle : ∀ i ∈ s, g i ≤ 0) (hex : ∃ i ∈ s, g i < 0) : ∑ i ∈ s, g i < 0 := by
  have hlt : ∑ i ∈ s, g i < ∑ _i ∈ s, (0 : ℝ) :=
    Finset.sum_lt_sum (fun i hi => hle i hi) hex
  simpa using hlt

/-! ### Finite arc enumeration, `arcCone`, level-set decomposition, and Farkas bipolar -/

section ConeDuality

variable {N : Type*}

/-- Real vector corresponding to an integer arc boundary `v : N → ℤ`. -/
def arcReal (v : N → ℤ) : N → ℝ :=
  fun k => (v k : ℝ)

theorem arcReal_apply (v : N → ℤ) (k : N) : arcReal v k = (v k : ℝ) := by rfl

theorem arcReal_add (v w : N → ℤ) : arcReal (v + w) = arcReal v + arcReal w := by
  funext k; simp [arcReal]

theorem arcReal_neg (v : N → ℤ) : arcReal (-v) = -arcReal v := by
  funext k; simp [arcReal]

theorem arcReal_ne_zero {v : N → ℤ} (hv : v ≠ 0) : arcReal v ≠ 0 := by
  intro h; apply hv; funext k
  have hk := congrFun h k
  simp only [arcReal, Pi.zero_apply, Int.cast_eq_zero] at hk
  exact hk

theorem evalSigned_arcReal [Fintype N] [DecidableEq N] (v : N → ℤ) (A : SignedSubset N) :
    evalSigned (arcReal v) A = (dotInt v A.charVec : ℝ) :=
  evalSigned_castInt_eq_dotInt v A

variable [DecidableEq N]

/-- Delete a single arc `a` from a bidirected graph `G`. -/
def BidirectedGraph.eraseArc (G : BidirectedGraph N) (a : N → ℤ) : BidirectedGraph N where
  arcs := G.arcs \ {a}
  valid := fun v hv => G.valid v hv.1

theorem BidirectedGraph.mem_eraseArc_iff {G : BidirectedGraph N} {a v : N → ℤ} :
    v ∈ (G.eraseArc a).arcs ↔ v ∈ G.arcs ∧ v ≠ a := Iff.rfl

/-- Every valid bidirected boundary vector has `L¹`-norm equal to `2`. -/
theorem sum_abs_eq_two_of_isBidirectedBoundary [Fintype N] {v : N → ℤ}
    (hv : IsBidirectedBoundary v) : ∑ k : N, |(v k : ℝ)| = 2 := by
  rcases isBidirectedBoundary_iff.1 hv with ⟨i, j, hij, rfl⟩ | ⟨i, j, rfl⟩ | ⟨i, j, rfl⟩
  · have hsum : ∑ k : N, |(arcDiff i j k : ℝ)| =
        (∑ k : N, if k = i then (1 : ℝ) else 0) + ∑ k : N, if k = j then (1 : ℝ) else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [arcDiff_apply]
      by_cases hki : k = i <;> by_cases hkj : k = j
      · exact absurd (hki.symm.trans hkj) hij
      · subst hki; simp [hij]
      · subst hkj; simp [Ne.symm hij]
      · simp [hki, hkj]
    rw [hsum]; simp; norm_num
  · have hsum : ∑ k : N, |(arcPos i j k : ℝ)| =
        (∑ k : N, if k = i then (1 : ℝ) else 0) + ∑ k : N, if k = j then (1 : ℝ) else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [arcPos_apply]
      by_cases hki : k = i <;> by_cases hkj : k = j
      · subst hki; subst hkj; simp; norm_num
      · subst hki; simp [hkj]
      · subst hkj; simp [hki]
      · simp [hki, hkj]
    rw [hsum]; simp; norm_num
  · have hsum : ∑ k : N, |(arcNeg i j k : ℝ)| =
        (∑ k : N, if k = i then (1 : ℝ) else 0) + ∑ k : N, if k = j then (1 : ℝ) else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [arcNeg_apply]
      by_cases hki : k = i <;> by_cases hkj : k = j
      · subst hki; subst hkj; simp; norm_num
      · subst hki; simp [hkj]
      · subst hkj; simp [hki]
      · simp [hki, hkj]
    rw [hsum]; simp; norm_num

/-- No two distinct valid bidirected boundary vectors are positive scalar multiples. -/
theorem eq_of_isBidirectedBoundary_smul_eq [Finite N] {u v : N → ℤ} (hu : IsBidirectedBoundary u)
    (hv : IsBidirectedBoundary v) {t : ℝ} (ht : 0 < t) (heq : arcReal u = t • arcReal v) :
    u = v := by
  have := Fintype.ofFinite N
  have h1 := sum_abs_eq_two_of_isBidirectedBoundary hu
  have h2 := sum_abs_eq_two_of_isBidirectedBoundary hv
  have hnorm : ∑ k : N, |(u k : ℝ)| = t * ∑ k : N, |(v k : ℝ)| := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk := congrFun heq k
    simp only [arcReal_apply, Pi.smul_apply, smul_eq_mul] at hk
    rw [hk, abs_mul, abs_of_pos ht]
  rw [h1, h2] at hnorm
  have ht1 : t = 1 := by linarith
  funext k
  have hk := congrFun heq k
  simp only [arcReal_apply, Pi.smul_apply, smul_eq_mul, ht1, one_mul] at hk
  exact_mod_cast hk

end ConeDuality

section AllBidirectedBoundaries

/-- Finite set of all valid bidirected arc boundary vectors in `ℤ^N`. -/
def allBidirectedBoundaries (N : Type*) [Fintype N] [DecidableEq N] : Finset (N → ℤ) :=
  (((Finset.univ ×ˢ Finset.univ).filter fun p : N × N => p.1 ≠ p.2).image
      fun p => arcDiff p.1 p.2) ∪
    ((Finset.univ ×ˢ Finset.univ).image fun p : N × N => arcPos p.1 p.2) ∪
    ((Finset.univ ×ˢ Finset.univ).image fun p : N × N => arcNeg p.1 p.2)

end AllBidirectedBoundaries

section ConeDuality

variable {N : Type*} [DecidableEq N] [Fintype N]

theorem mem_allBidirectedBoundaries_iff {v : N → ℤ} :
    v ∈ allBidirectedBoundaries N ↔ IsBidirectedBoundary v := by
  rw [allBidirectedBoundaries, isBidirectedBoundary_iff]
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
    Finset.mem_univ, true_and, Prod.exists]
  constructor
  · rintro ((⟨i, j, hij, rfl⟩ | ⟨i, j, rfl⟩) | ⟨i, j, rfl⟩)
    · exact Or.inl ⟨i, j, hij, rfl⟩
    · exact Or.inr (Or.inl ⟨i, j, rfl⟩)
    · exact Or.inr (Or.inr ⟨i, j, rfl⟩)
  · rintro (⟨i, j, hij, rfl⟩ | ⟨i, j, rfl⟩ | ⟨i, j, rfl⟩)
    · exact Or.inl (Or.inl ⟨i, j, hij, rfl⟩)
    · exact Or.inl (Or.inr ⟨i, j, rfl⟩)
    · exact Or.inr ⟨i, j, rfl⟩

/-- The finite set of arcs of a bidirected graph `G`. -/
noncomputable def BidirectedGraph.arcFinset (G : BidirectedGraph N) : Finset (N → ℤ) := by
  classical
  exact (allBidirectedBoundaries N).filter fun v => v ∈ G.arcs

theorem BidirectedGraph.mem_arcFinset_iff {G : BidirectedGraph N} {v : N → ℤ} :
    v ∈ G.arcFinset ↔ v ∈ G.arcs := by
  classical
  rw [BidirectedGraph.arcFinset, Finset.mem_filter, mem_allBidirectedBoundaries_iff]
  exact ⟨fun h => h.2, fun h => ⟨G.valid v h, h⟩⟩

/-- The finitely generated convex cone spanned by `{arcReal v | v ∈ G.arcs}`. -/
noncomputable def arcCone (G : BidirectedGraph N) : Set (N → ℝ) :=
  {w | ∃ c : G.arcFinset → ℝ, (∀ v, 0 ≤ c v) ∧ w = ∑ v : G.arcFinset, c v • arcReal v.1}

theorem mem_arcCone_iff {G : BidirectedGraph N} {w : N → ℝ} :
    w ∈ arcCone G ↔
      ∃ c : G.arcFinset → ℝ, (∀ v, 0 ≤ c v) ∧ w = ∑ v : G.arcFinset, c v • arcReal v.1 :=
  Iff.rfl

theorem zero_mem_arcCone (G : BidirectedGraph N) : (0 : N → ℝ) ∈ arcCone G :=
  ⟨fun _ => 0, fun _ => le_refl 0, by simp⟩

theorem mem_arcCone_of_mem_arcs {G : BidirectedGraph N} {v : N → ℤ} (hv : v ∈ G.arcs) :
    arcReal v ∈ arcCone G := by
  classical
  let v₀ : G.arcFinset := ⟨v, BidirectedGraph.mem_arcFinset_iff.2 hv⟩
  refine ⟨fun u => if u = v₀ then 1 else 0, fun u => ?_, ?_⟩
  · dsimp only; split_ifs <;> norm_num
  · simp [v₀]

theorem arcCone_add_mem {G : BidirectedGraph N} {w₁ w₂ : N → ℝ}
    (h₁ : w₁ ∈ arcCone G) (h₂ : w₂ ∈ arcCone G) : w₁ + w₂ ∈ arcCone G := by
  obtain ⟨c₁, hc₁, rfl⟩ := h₁
  obtain ⟨c₂, hc₂, rfl⟩ := h₂
  refine ⟨fun v => c₁ v + c₂ v, fun v => add_nonneg (hc₁ v) (hc₂ v), ?_⟩
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => (add_smul _ _ _).symm

theorem arcCone_smul_mem {G : BidirectedGraph N} {w : N → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (hw : w ∈ arcCone G) : t • w ∈ arcCone G := by
  obtain ⟨c, hc, rfl⟩ := hw
  refine ⟨fun v => t * c v, fun v => mul_nonneg ht (hc v), ?_⟩
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun v _ => (mul_smul _ _ _).symm

theorem arcCone_subset_of_arcs_subset_arcCone {G H : BidirectedGraph N}
    (hsub : ∀ v ∈ G.arcs, arcReal v ∈ arcCone H) : arcCone G ⊆ arcCone H := by
  intro w hw
  obtain ⟨c, hc, rfl⟩ := hw
  suffices ∀ S : Finset G.arcFinset, (∑ v ∈ S, c v • arcReal v.1) ∈ arcCone H from
    this Finset.univ
  intro S
  induction S using Finset.induction with
  | empty => simpa using zero_mem_arcCone H
  | insert a T haT ih =>
    rw [Finset.sum_insert haT]
    exact arcCone_add_mem
      (arcCone_smul_mem (hc a) (hsub a.1 (BidirectedGraph.mem_arcFinset_iff.1 a.2))) ih

theorem arcCone_mono {G H : BidirectedGraph N} (hsub : G.arcs ⊆ H.arcs) :
    arcCone G ⊆ arcCone H :=
  arcCone_subset_of_arcs_subset_arcCone fun _ hv => mem_arcCone_of_mem_arcs (hsub hv)

theorem arcCone_transitiveClosure (G : BidirectedGraph N) :
    arcCone G.transitiveClosure = arcCone G := by
  refine Subset.antisymm (arcCone_subset_of_arcs_subset_arcCone fun v hv => ?_)
    (arcCone_mono G.subset_transitiveClosure)
  rw [BidirectedGraph.mem_transitiveClosure_iff] at hv
  induction hv with
  | base h => exact mem_arcCone_of_mem_arcs h
  | add _ _ _ _ _ ihv ihw =>
    rw [arcReal_add]
    exact arcCone_add_mem ihv ihw
  | @half_selfloops v w u _ _ _ h2 ihv ihw =>
    have hu : arcReal u = (1 / 2 : ℝ) • (arcReal v + arcReal w) := by
      funext k
      have hk := congrFun h2 k
      simp only [Pi.smul_apply, nsmul_eq_mul, Pi.add_apply] at hk
      simp only [arcReal_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      have hkR : (2 : ℝ) * (u k : ℝ) = (v k : ℝ) + (w k : ℝ) := by exact_mod_cast hk
      linarith
    rw [hu]
    exact arcCone_smul_mem (by norm_num) (arcCone_add_mem ihv ihw)

/-- Farkas characterization of `arcCone G` via
`CslibFrontier.Foundations.LinearAlgebra.Matrix.Farkas`. -/
theorem mem_arcCone_iff_farkas {G : BidirectedGraph N} {w : N → ℝ} :
    w ∈ arcCone G ↔
      ∀ u : N → ℝ, (∀ v ∈ G.arcs, ∑ k : N, (v k : ℝ) * u k ≤ 0) →
        ∑ k : N, w k * u k ≤ 0 := by
  let A : Matrix N G.arcFinset ℝ := fun k v => (v.1 k : ℝ)
  have hcone : w ∈ arcCone G ↔ ∃ c : G.arcFinset → ℝ, 0 ≤ c ∧ Matrix.mulVec A c = w := by
    rw [mem_arcCone_iff]
    constructor
    · rintro ⟨c, hc, rfl⟩
      refine ⟨c, hc, ?_⟩
      funext k
      simp only [Matrix.mulVec, dotProduct, A, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        arcReal_apply]
      refine Finset.sum_congr rfl fun v _ => mul_comm _ _
    · rintro ⟨c, hc, hAc⟩
      refine ⟨c, hc, ?_⟩
      funext k
      have hk := congrFun hAc k
      simp only [Matrix.mulVec, dotProduct, A] at hk
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, arcReal_apply]
      rw [← hk]
      refine Finset.sum_congr rfl fun v _ => mul_comm _ _
  rw [hcone, Matrix.exists_nonneg_mulVec_eq_iff]
  constructor
  · intro hfarkas u hu
    have hy : 0 ≤ Matrix.vecMul (-u) A := by
      intro v
      simp only [Matrix.vecMul, dotProduct, Pi.neg_apply, A, Pi.zero_apply]
      have hv := hu v.1 (BidirectedGraph.mem_arcFinset_iff.1 v.2)
      have hsum : ∑ k : N, -u k * (v.1 k : ℝ) = -∑ k : N, (v.1 k : ℝ) * u k := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hsum]; linarith
    have hdot := hfarkas (-u) hy
    simp only [dotProduct, Pi.neg_apply] at hdot
    have hsum : ∑ k : N, -u k * w k = -∑ k : N, w k * u k := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hsum] at hdot
    linarith
  · intro hall y hy
    have hu : ∀ v ∈ G.arcs, ∑ k : N, (v k : ℝ) * (-y k) ≤ 0 := by
      intro v hv
      have hyv := hy ⟨v, BidirectedGraph.mem_arcFinset_iff.2 hv⟩
      simp only [Matrix.vecMul, dotProduct, A, Pi.zero_apply] at hyv
      have hsum : ∑ k : N, (v k : ℝ) * (-y k) = -∑ k : N, y k * (v k : ℝ) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hsum]; linarith
    have hle := hall (-y) hu
    simp only [dotProduct]
    have hsum : ∑ k : N, w k * (-y) k = -∑ k : N, y k * w k := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => by simp [Pi.neg_apply]; ring
    rw [hsum] at hle
    linarith

/-- **Level-set decomposition**: every vector `u : N → ℝ` satisfying `⟨v, u⟩ ≤ 0` for all
`v ∈ G.arcs` is a nonnegative combination of characteristic vectors of ideals in `G.ideals`. -/
theorem level_set_decomposition (G : BidirectedGraph N) {u : N → ℝ}
    (hu : ∀ v ∈ G.arcs, ∑ k : N, (v k : ℝ) * u k ≤ 0) :
    ∃ c : SignedSubset N → ℝ, (∀ A, 0 ≤ c A) ∧ (∀ A, c A ≠ 0 → A ∈ G.ideals) ∧
      u = ∑ A : SignedSubset N, c A • arcReal A.charVec := by
  classical
  suffices hmain : ∀ m : ℕ, ∀ u : N → ℝ,
      ((Finset.univ.image fun k : N => |u k|).filter (0 < ·)).card = m →
      (∀ v ∈ G.arcs, ∑ k : N, (v k : ℝ) * u k ≤ 0) →
      ∃ c : SignedSubset N → ℝ, (∀ A, 0 ≤ c A) ∧ (∀ A, c A ≠ 0 → A ∈ G.ideals) ∧
        u = ∑ A : SignedSubset N, c A • arcReal A.charVec from
    hmain _ u rfl hu
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro u hcard hu
    let L : Finset ℝ := (Finset.univ.image fun k : N => |u k|).filter (0 < ·)
    by_cases hL : L.Nonempty
    · let t : ℝ := L.min' hL
      have ht_mem : t ∈ L := L.min'_mem hL
      have ht_pos : 0 < t := (Finset.mem_filter.1 ht_mem).2
      have ht_le : ∀ k : N, u k ≠ 0 → t ≤ |u k| := by
        intro k hk
        refine L.min'_le |u k| ?_
        exact Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨k, Finset.mem_univ k, rfl⟩, abs_pos.2 hk⟩
      have hdisj : Disjoint (Finset.univ.filter fun k : N => 0 < u k)
          (Finset.univ.filter fun k : N => u k < 0) := by
        rw [Finset.disjoint_left]
        intro k h1 h2
        have hp := (Finset.mem_filter.1 h1).2
        have hn := (Finset.mem_filter.1 h2).2
        linarith
      let A : SignedSubset N :=
        { pos := Finset.univ.filter fun k : N => 0 < u k
          neg := Finset.univ.filter fun k : N => u k < 0
          disjoint := hdisj }
      have hA_char : ∀ k : N, A.charVec k =
          if 0 < u k then 1 else if u k < 0 then -1 else 0 := by
        intro k
        by_cases hp : 0 < u k
        · have hmem : k ∈ A.pos := Finset.mem_filter.2 ⟨Finset.mem_univ k, hp⟩
          simp [hp, SignedSubset.charVec_of_mem_pos hmem]
        · by_cases hn : u k < 0
          · have hmem : k ∈ A.neg := Finset.mem_filter.2 ⟨Finset.mem_univ k, hn⟩
            simp [hp, hn, SignedSubset.charVec_of_mem_neg hmem]
          · have hnp : k ∉ A.pos := fun h => hp (Finset.mem_filter.1 h).2
            have hnn : k ∉ A.neg := fun h => hn (Finset.mem_filter.1 h).2
            simp [hp, hn, SignedSubset.charVec_eq_zero_iff.2 ⟨hnp, hnn⟩]
      have hA_ideal : A ∈ G.ideals := by
        rw [BidirectedGraph.mem_ideals_iff]
        intro v hv
        have hvu := hu v hv
        rcases isBidirectedBoundary_iff.1 (G.valid v hv) with
          ⟨i, j, _, rfl⟩ | ⟨i, j, rfl⟩ | ⟨i, j, rfl⟩
        · have hle : u i ≤ u j := by
            have : ∑ k : N, (arcDiff i j k : ℝ) * u k = u i - u j := by
              simp [arcDiff_apply, sub_mul]
            linarith
          rw [dotInt_arcDiff, hA_char i, hA_char j]
          split_ifs <;> first | omega | linarith
        · have hle : u i + u j ≤ 0 := by
            have : ∑ k : N, (arcPos i j k : ℝ) * u k = u i + u j := by
              simp [arcPos_apply, add_mul, Finset.sum_add_distrib]
            linarith
          rw [dotInt_arcPos, hA_char i, hA_char j]
          split_ifs <;> first | omega | linarith
        · have hle : 0 ≤ u i + u j := by
            have : ∑ k : N, (arcNeg i j k : ℝ) * u k = -(u i + u j) := by
              simp [arcNeg_apply, add_mul, Finset.sum_add_distrib]
            linarith
          rw [dotInt_arcNeg, hA_char i, hA_char j]
          split_ifs <;> first | omega | linarith
      let u' : N → ℝ := u - t • arcReal A.charVec
      have hu'_apply : ∀ k : N, u' k =
          if 0 < u k then u k - t else if u k < 0 then u k + t else 0 := by
        intro k
        simp only [u', Pi.sub_apply, Pi.smul_apply, smul_eq_mul, arcReal_apply, hA_char k]
        split_ifs with hp hn
        · ring
        · ring
        · have hz : u k = 0 := by linarith
          simp [hz]
      have hu'_pos : ∀ k : N, 0 < u k → u' k = u k - t ∧ 0 ≤ u' k := by
        intro k hk
        have heq : u' k = u k - t := by simp [hu'_apply k, hk]
        have hge := ht_le k (ne_of_gt hk)
        rw [abs_of_pos hk] at hge
        exact ⟨heq, by linarith⟩
      have hu'_neg : ∀ k : N, u k < 0 → u' k = u k + t ∧ u' k ≤ 0 := by
        intro k hk
        have heq : u' k = u k + t := by simp [hu'_apply k, not_lt.2 hk.le, hk]
        have hge := ht_le k (ne_of_lt hk)
        rw [abs_of_neg hk] at hge
        exact ⟨heq, by linarith⟩
      have hu'_zero : ∀ k : N, u k = 0 → u' k = 0 := by
        intro k hk; simp [hu'_apply k, hk]
      have hu'_valid : ∀ v ∈ G.arcs, ∑ k : N, (v k : ℝ) * u' k ≤ 0 := by
        intro v hv
        have hvu := hu v hv
        rcases isBidirectedBoundary_iff.1 (G.valid v hv) with
          ⟨i, j, _, rfl⟩ | ⟨i, j, rfl⟩ | ⟨i, j, rfl⟩
        · have hle : u i ≤ u j := by
            have : ∑ k : N, (arcDiff i j k : ℝ) * u k = u i - u j := by
              simp [arcDiff_apply, sub_mul]
            linarith
          have hsum : ∑ k : N, (arcDiff i j k : ℝ) * u' k = u' i - u' j := by
            simp [arcDiff_apply, sub_mul]
          rw [hsum]
          rcases lt_trichotomy (u i) 0 with hni | hzi | hpi <;>
            rcases lt_trichotomy (u j) 0 with hnj | hzj | hpj
          · linarith [(hu'_neg i hni).1, (hu'_neg j hnj).1]
          · linarith [(hu'_neg i hni).2, hu'_zero j hzj]
          · linarith [(hu'_neg i hni).2, (hu'_pos j hpj).2]
          · linarith
          · linarith [hu'_zero i hzi, hu'_zero j hzj]
          · linarith [hu'_zero i hzi, (hu'_pos j hpj).2]
          · linarith
          · linarith
          · linarith [(hu'_pos i hpi).1, (hu'_pos j hpj).1]
        · have hle : u i + u j ≤ 0 := by
            have : ∑ k : N, (arcPos i j k : ℝ) * u k = u i + u j := by
              simp [arcPos_apply, add_mul, Finset.sum_add_distrib]
            linarith
          have hsum : ∑ k : N, (arcPos i j k : ℝ) * u' k = u' i + u' j := by
            simp [arcPos_apply, add_mul, Finset.sum_add_distrib]
          rw [hsum]
          rcases lt_trichotomy (u i) 0 with hni | hzi | hpi <;>
            rcases lt_trichotomy (u j) 0 with hnj | hzj | hpj
          · linarith [(hu'_neg i hni).2, (hu'_neg j hnj).2]
          · linarith [(hu'_neg i hni).2, hu'_zero j hzj]
          · linarith [(hu'_neg i hni).1, (hu'_pos j hpj).1]
          · linarith [hu'_zero i hzi, (hu'_neg j hnj).2]
          · linarith [hu'_zero i hzi, hu'_zero j hzj]
          · linarith
          · linarith [(hu'_pos i hpi).1, (hu'_neg j hnj).1]
          · linarith
          · linarith
        · have hle : 0 ≤ u i + u j := by
            have : ∑ k : N, (arcNeg i j k : ℝ) * u k = -(u i + u j) := by
              simp [arcNeg_apply, add_mul, Finset.sum_add_distrib]
            linarith
          have hsum : ∑ k : N, (arcNeg i j k : ℝ) * u' k = -(u' i + u' j) := by
            simp [arcNeg_apply, add_mul, Finset.sum_add_distrib]
          rw [hsum]
          rcases lt_trichotomy (u i) 0 with hni | hzi | hpi <;>
            rcases lt_trichotomy (u j) 0 with hnj | hzj | hpj
          · linarith
          · linarith
          · linarith [(hu'_neg i hni).1, (hu'_pos j hpj).1]
          · linarith
          · linarith [hu'_zero i hzi, hu'_zero j hzj]
          · linarith [hu'_zero i hzi, (hu'_pos j hpj).2]
          · linarith [(hu'_pos i hpi).1, (hu'_neg j hnj).1]
          · linarith [(hu'_pos i hpi).2, hu'_zero j hzj]
          · linarith [(hu'_pos i hpi).2, (hu'_pos j hpj).2]
      let L' : Finset ℝ := (Finset.univ.image fun k : N => |u' k|).filter (0 < ·)
      have hL'_sub : L' ⊆ (L.erase t).image (· - t) := by
        intro r hr
        obtain ⟨hr_img, hr_pos⟩ := Finset.mem_filter.1 hr
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.1 hr_img
        rw [Finset.mem_image]
        refine ⟨|u k|, Finset.mem_erase.2 ⟨?_, ?_⟩, ?_⟩
        · intro heq
          rw [hu'_apply k] at hr_pos
          split_ifs at hr_pos with hp hn
          · rw [abs_of_pos hp] at heq; simp [heq] at hr_pos
          · rw [abs_of_neg hn] at heq; simp [show u k + t = 0 by linarith] at hr_pos
          · simp at hr_pos
        · refine Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨k, Finset.mem_univ k, rfl⟩, ?_⟩
          rw [hu'_apply k] at hr_pos
          split_ifs at hr_pos with hp hn
          · exact abs_pos.2 (by linarith)
          · exact abs_pos.2 (by linarith)
          · simp at hr_pos
        · rw [hu'_apply k] at hr_pos ⊢
          split_ifs at hr_pos ⊢ with hp hn
          · have hge := ht_le k (by linarith); rw [abs_of_pos hp] at hge ⊢
            rw [abs_of_nonneg (by linarith)]
          · have hge := ht_le k (by linarith); rw [abs_of_neg hn] at hge ⊢
            rw [abs_of_nonpos (by linarith)]; ring
          · simp at hr_pos
      have hcard_lt : L'.card < m := by
        calc L'.card ≤ ((L.erase t).image (· - t)).card := Finset.card_le_card hL'_sub
          _ ≤ (L.erase t).card := Finset.card_image_le
          _ = L.card - 1 := Finset.card_erase_of_mem ht_mem
          _ < L.card := Nat.sub_lt (Finset.Nonempty.card_pos hL) Nat.zero_lt_one
          _ = m := hcard
      obtain ⟨c', hc'_nn, hc'_ideal, hu'_eq⟩ := ih L'.card hcard_lt u' rfl hu'_valid
      refine ⟨fun B => c' B + if B = A then t else 0,
        fun B => by dsimp only; split_ifs <;> linarith [hc'_nn B],
        fun B hB => by
          by_cases hBA : B = A
          · exact hBA ▸ hA_ideal
          · simp only [hBA, ↓reduceIte, add_zero] at hB
            exact hc'_ideal B hB,
        ?_⟩
      have hu_eq : u = u' + t • arcReal A.charVec := by simp [u']
      rw [hu_eq, hu'_eq]
      have hsum_add : ∑ B : SignedSubset N, (c' B + if B = A then t else 0) • arcReal B.charVec =
          (∑ B : SignedSubset N, c' B • arcReal B.charVec) +
            ∑ B : SignedSubset N, (if B = A then t else 0) • arcReal B.charVec := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun B _ => add_smul _ _ _
      rw [hsum_add]
      congr 1
      simp
    · have hu0 : u = 0 := by
        funext k
        by_contra hk
        exact hL ⟨|u k|, Finset.mem_filter.2
          ⟨Finset.mem_image.2 ⟨k, Finset.mem_univ k, rfl⟩, abs_pos.2 hk⟩⟩
      exact ⟨fun _ => 0, fun _ => le_refl 0, fun _ h => absurd rfl h, by simp [hu0]⟩

/-- **Cone bipolar duality**: `w ∈ arcCone G ↔ ∀ A ∈ G.ideals, evalSigned w A ≤ 0`. -/
theorem mem_arcCone_iff_forall_ideals {G : BidirectedGraph N} {w : N → ℝ} :
    w ∈ arcCone G ↔ ∀ A ∈ G.ideals, evalSigned w A ≤ 0 := by
  constructor
  · intro hw A hA
    obtain ⟨c, hc, rfl⟩ := hw
    have hlin : evalSigned (∑ v : G.arcFinset, c v • arcReal v.1) A =
        ∑ v : G.arcFinset, c v * (dotInt v.1 A.charVec : ℝ) := by
      rw [evalSigned_eq_sum_charVec]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, arcReal_apply]
      calc ∑ k : N, (A.charVec k : ℝ) * ∑ v : G.arcFinset, c v * (v.1 k : ℝ)
          = ∑ k : N, ∑ v : G.arcFinset, c v * ((v.1 k : ℝ) * (A.charVec k : ℝ)) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun v _ => by ring
        _ = ∑ v : G.arcFinset, ∑ k : N, c v * ((v.1 k : ℝ) * (A.charVec k : ℝ)) :=
            Finset.sum_comm
        _ = ∑ v : G.arcFinset, c v * (dotInt v.1 A.charVec : ℝ) := by
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [← Finset.mul_sum, dotInt_eq_sum]
            push_cast; rfl
    rw [hlin]
    refine Finset.sum_nonpos fun v _ => mul_nonpos_of_nonneg_of_nonpos (hc v) ?_
    exact_mod_cast BidirectedGraph.mem_ideals_iff.1 hA v.1 (BidirectedGraph.mem_arcFinset_iff.1 v.2)
  · intro hall
    rw [mem_arcCone_iff_farkas]
    intro u hu
    obtain ⟨c, hc_nn, hc_ideal, rfl⟩ := level_set_decomposition G hu
    have hdot : ∑ k : N, w k * (∑ A : SignedSubset N, c A • arcReal A.charVec) k =
        ∑ A : SignedSubset N, c A * evalSigned w A := by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, arcReal_apply]
      calc ∑ k : N, w k * ∑ A : SignedSubset N, c A * (A.charVec k : ℝ)
          = ∑ k : N, ∑ A : SignedSubset N, c A * ((A.charVec k : ℝ) * w k) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun A _ => by ring
        _ = ∑ A : SignedSubset N, ∑ k : N, c A * ((A.charVec k : ℝ) * w k) := Finset.sum_comm
        _ = ∑ A : SignedSubset N, c A * evalSigned w A := by
            refine Finset.sum_congr rfl fun A _ => ?_
            rw [← Finset.mul_sum, evalSigned_eq_sum_charVec]
    rw [hdot]
    refine Finset.sum_nonpos fun A _ => ?_
    by_cases h0 : c A = 0
    · simp [h0]
    · exact mul_nonpos_of_nonneg_of_nonpos (hc_nn A) (hall A (hc_ideal A h0))

end ConeDuality

/-! ### Strict linear extension, extreme rays, and uniqueness of the Hasse diagram -/

section HasseDiagram

variable {N : Type*} [DecidableEq N]

/-- Strict linear extension vector `z_G = ∑_{A ∈ ℐ(G)} χ_A` of a signed poset `G`. -/
noncomputable def strictExtVec [Fintype N] (G : BidirectedGraph N) : N → ℝ := by
  classical
  exact fun k => ∑ A ∈ Finset.univ.filter (· ∈ G.ideals), (A.charVec k : ℝ)

/-- Every arc `v ∈ G.arcs` of a signed poset `G` satisfies `⟨v, z_G⟩ < 0` strictly. -/
theorem strictExtVec_dot_neg [Fintype N] {G : BidirectedGraph N} (hG : G.IsSignedPoset)
    {v : N → ℤ} (hv : v ∈ G.arcs) :
    ∑ k : N, (v k : ℝ) * strictExtVec G k < 0 := by
  classical
  let S : Finset (SignedSubset N) := Finset.univ.filter (· ∈ G.ideals)
  have hsum : ∑ k : N, (v k : ℝ) * strictExtVec G k =
      ∑ A ∈ S, (dotInt v A.charVec : ℝ) := by
    simp only [strictExtVec, S]
    calc ∑ k : N, (v k : ℝ) * ∑ A ∈ S, (A.charVec k : ℝ)
        = ∑ k : N, ∑ A ∈ S, (v k : ℝ) * (A.charVec k : ℝ) := by
          refine Finset.sum_congr rfl fun k _ => Finset.mul_sum _ _ _
      _ = ∑ A ∈ S, ∑ k : N, (v k : ℝ) * (A.charVec k : ℝ) := Finset.sum_comm
      _ = ∑ A ∈ S, (dotInt v A.charVec : ℝ) := by
          refine Finset.sum_congr rfl fun A _ => by rw [dotInt_eq_sum]; push_cast; rfl
  rw [hsum]
  have hle : ∀ A ∈ S, (dotInt v A.charVec : ℝ) ≤ 0 := fun A hA => by
    have hAid := (Finset.mem_filter.1 hA).2
    exact_mod_cast BidirectedGraph.mem_ideals_iff.1 hAid v hv
  have hneg_not : -v ∉ G.arcs := BidirectedGraph.noOpposingArcs_iff.1 hG.noOpposingArcs v hv
  rw [← familyBidirectedGraph_ideals_eq_self hG.isTransitive,
    mem_familyBidirectedGraph_iff] at hneg_not
  push Not at hneg_not
  obtain ⟨A₀, hA₀, hgt⟩ := hneg_not (G.valid v hv).neg
  rw [dotInt_neg_left] at hgt
  have hA₀S : A₀ ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ A₀, hA₀⟩
  have hlt : (dotInt v A₀.charVec : ℝ) < 0 := by
    exact_mod_cast (show dotInt v A₀.charVec < 0 by omega)
  exact sum_neg_of_nonpos_of_exists_neg hle ⟨A₀, hA₀S, hlt⟩

/-- For a signed poset `G`, `arcCone G` is pointed: `⟨w, z_G⟩ < 0` for every nonzero
`w ∈ arcCone G`. -/
theorem strictExtVec_dot_neg_of_mem_arcCone [Fintype N] {G : BidirectedGraph N}
    (hG : G.IsSignedPoset) {w : N → ℝ} (hw : w ∈ arcCone G) (hne : w ≠ 0) :
    ∑ k : N, w k * strictExtVec G k < 0 := by
  obtain ⟨c, hc, rfl⟩ := hw
  have hsum : ∑ k : N, (∑ v : G.arcFinset, c v • arcReal v.1) k * strictExtVec G k =
      ∑ v : G.arcFinset, c v * ∑ k : N, (v.1 k : ℝ) * strictExtVec G k := by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, arcReal_apply]
    calc ∑ k : N, (∑ v : G.arcFinset, c v * (v.1 k : ℝ)) * strictExtVec G k
        = ∑ k : N, ∑ v : G.arcFinset, c v * ((v.1 k : ℝ) * strictExtVec G k) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun v _ => by ring
      _ = ∑ v : G.arcFinset, ∑ k : N, c v * ((v.1 k : ℝ) * strictExtVec G k) := Finset.sum_comm
      _ = ∑ v : G.arcFinset, c v * ∑ k : N, (v.1 k : ℝ) * strictExtVec G k := by
          refine Finset.sum_congr rfl fun v _ => (Finset.mul_sum _ _ _).symm
  rw [hsum]
  have hex : ∃ v : G.arcFinset, 0 < c v := by
    by_contra hall
    push Not at hall
    apply hne
    refine Finset.sum_eq_zero fun v _ => ?_
    have hc0 : c v = 0 := le_antisymm (hall v) (hc v)
    simp [hc0]
  obtain ⟨v₀, hv₀⟩ := hex
  refine sum_neg_of_nonpos_of_exists_neg
    (fun v _ => mul_nonpos_of_nonneg_of_nonpos (hc v)
      (strictExtVec_dot_neg hG (BidirectedGraph.mem_arcFinset_iff.1 v.2)).le)
    ⟨v₀, Finset.mem_univ v₀,
      mul_neg_of_pos_of_neg hv₀
        (strictExtVec_dot_neg hG (BidirectedGraph.mem_arcFinset_iff.1 v₀.2))⟩

/-- Cone-extreme arcs of a signed poset `G`: arcs `v ∈ G.arcs` outside `arcCone (G.eraseArc v)`. -/
def BidirectedGraph.extremeRays [Fintype N] (G : BidirectedGraph N) : BidirectedGraph N where
  arcs := {v ∈ G.arcs | arcReal v ∉ arcCone (G.eraseArc v)}
  valid := fun v hv => G.valid v hv.1

theorem BidirectedGraph.mem_extremeRays_iff [Fintype N] {G : BidirectedGraph N} {v : N → ℤ} :
    v ∈ G.extremeRays.arcs ↔ v ∈ G.arcs ∧ arcReal v ∉ arcCone (G.eraseArc v) := Iff.rfl

/-- For a signed poset `G`, `G.extremeRays` generates the same cone `arcCone G`. -/
theorem arcCone_extremeRays_eq [Fintype N] {G : BidirectedGraph N} (hG : G.IsSignedPoset) :
    arcCone G.extremeRays = arcCone G := by
  classical
  have hmin : ∀ m : ℕ, ∀ H : BidirectedGraph N,
      H.arcs ⊆ G.arcs → arcCone H = arcCone G → H.arcFinset.card = m →
      ∃ K : BidirectedGraph N, K.arcs ⊆ G.arcs ∧ arcCone K = arcCone G ∧
        ∀ v ∈ K.arcs, arcReal v ∉ arcCone (K.eraseArc v) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro H hHG hcone hcard
      by_cases hred : ∃ v ∈ H.arcs, arcReal v ∈ arcCone (H.eraseArc v)
      · obtain ⟨v, hvH, hvin⟩ := hred
        let H' := H.eraseArc v
        have hH'G : H'.arcs ⊆ G.arcs := fun u hu => hHG (BidirectedGraph.mem_eraseArc_iff.1 hu).1
        have hcone' : arcCone H' = arcCone G := by
          rw [← hcone]
          refine Subset.antisymm
            (arcCone_mono fun u hu => (BidirectedGraph.mem_eraseArc_iff.1 hu).1)
            (arcCone_subset_of_arcs_subset_arcCone fun u hu => ?_)
          by_cases huv : u = v
          · exact huv ▸ hvin
          · exact mem_arcCone_of_mem_arcs (BidirectedGraph.mem_eraseArc_iff.2 ⟨hu, huv⟩)
        have hlt : H'.arcFinset.card < m := by
          rw [← hcard]
          refine Finset.card_lt_card ?_
          rw [Finset.ssubset_iff_of_subset (fun u hu =>
            BidirectedGraph.mem_arcFinset_iff.2
              (BidirectedGraph.mem_eraseArc_iff.1 (BidirectedGraph.mem_arcFinset_iff.1 hu)).1)]
          exact ⟨v, BidirectedGraph.mem_arcFinset_iff.2 hvH, fun hv' =>
            (BidirectedGraph.mem_eraseArc_iff.1 (BidirectedGraph.mem_arcFinset_iff.1 hv')).2 rfl⟩
        exact ih H'.arcFinset.card hlt H' hH'G hcone' rfl
      · push Not at hred
        exact ⟨H, hHG, hcone, hred⟩
  obtain ⟨K, hKG, hKcone, hKmin⟩ := hmin G.arcFinset.card G Subset.rfl rfl rfl
  have hK_sub : K.arcs ⊆ G.extremeRays.arcs := by
    intro v hvK
    refine ⟨hKG hvK, fun hvin => ?_⟩
    obtain ⟨c, hc, hv_eq⟩ := hvin
    have hsubK : ∀ u : (G.eraseArc v).arcFinset, ∃ d : K.arcFinset → ℝ,
        (∀ s, 0 ≤ d s) ∧ arcReal u.1 = ∑ s : K.arcFinset, d s • arcReal s.1 := fun u => by
      have huG : u.1 ∈ G.arcs :=
        (BidirectedGraph.mem_eraseArc_iff.1 (BidirectedGraph.mem_arcFinset_iff.1 u.2)).1
      have hmem : arcReal u.1 ∈ arcCone K := hKcone.symm ▸ mem_arcCone_of_mem_arcs huG
      exact mem_arcCone_iff.1 hmem
    choose d hd_nn hd_eq using hsubK
    let vK : K.arcFinset := ⟨v, BidirectedGraph.mem_arcFinset_iff.2 hvK⟩
    let α : ℝ := ∑ u : (G.eraseArc v).arcFinset, c u * d u vK
    let β : K.arcFinset → ℝ := fun s => ∑ u : (G.eraseArc v).arcFinset, c u * d u s
    have hβ_nn : ∀ s, 0 ≤ β s := fun s =>
      Finset.sum_nonneg fun u _ => mul_nonneg (hc u) (hd_nn u s)
    have hv_comb : arcReal v = ∑ s : K.arcFinset, β s • arcReal s.1 := by
      rw [hv_eq]
      calc ∑ u : (G.eraseArc v).arcFinset, c u • arcReal u.1
          = ∑ u : (G.eraseArc v).arcFinset,
              ∑ s : K.arcFinset, (c u * d u s) • arcReal s.1 := by
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [hd_eq u, Finset.smul_sum]
            refine Finset.sum_congr rfl fun s _ => (mul_smul _ _ _).symm
        _ = ∑ s : K.arcFinset, ∑ u : (G.eraseArc v).arcFinset, (c u * d u s) • arcReal s.1 :=
            Finset.sum_comm
        _ = ∑ s : K.arcFinset, β s • arcReal s.1 := by
            refine Finset.sum_congr rfl fun s _ => by rw [Finset.sum_smul]
    have hv_split : arcReal v = α • arcReal v +
        ∑ s ∈ Finset.univ.erase vK, β s • arcReal s.1 := by
      conv_lhs => rw [hv_comb, ← Finset.add_sum_erase _ _ (Finset.mem_univ vK)]
    have hα_lt : α < 1 := by
      by_contra hge
      push Not at hge
      let w0 : N → ℝ := (α - 1) • arcReal v + ∑ s ∈ Finset.univ.erase vK, β s • arcReal s.1
      have hw0_zero : w0 = 0 := by
        have h := sub_eq_zero.2 hv_split.symm
        funext k
        have hk := congrFun h k
        simp only [w0, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          Pi.zero_apply] at hk ⊢
        linarith
      have hdot0 : ∑ k : N, w0 k * strictExtVec G k = 0 := by simp [hw0_zero]
      have hdot_expand : ∑ k : N, w0 k * strictExtVec G k =
          (α - 1) * (∑ k : N, (v k : ℝ) * strictExtVec G k) +
            ∑ s ∈ Finset.univ.erase vK, β s * ∑ k : N, (s.1 k : ℝ) * strictExtVec G k := by
        simp only [w0, Pi.add_apply, Pi.smul_apply, smul_eq_mul, arcReal_apply, Finset.sum_apply,
          add_mul, Finset.sum_add_distrib]
        congr 1
        · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
        · calc ∑ k : N, (∑ s ∈ Finset.univ.erase vK, β s * (s.1 k : ℝ)) * strictExtVec G k
              = ∑ k : N, ∑ s ∈ Finset.univ.erase vK,
                  β s * ((s.1 k : ℝ) * strictExtVec G k) := by
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun s _ => by ring
            _ = ∑ s ∈ Finset.univ.erase vK,
                  ∑ k : N, β s * ((s.1 k : ℝ) * strictExtVec G k) := Finset.sum_comm
            _ = ∑ s ∈ Finset.univ.erase vK,
                  β s * ∑ k : N, (s.1 k : ℝ) * strictExtVec G k := by
                refine Finset.sum_congr rfl fun s _ => (Finset.mul_sum _ _ _).symm
      have hv_neg := strictExtVec_dot_neg hG (hKG hvK)
      have hterm1 : (α - 1) * (∑ k : N, (v k : ℝ) * strictExtVec G k) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) hv_neg.le
      have hterm2 : ∀ s ∈ Finset.univ.erase vK,
          β s * ∑ k : N, (s.1 k : ℝ) * strictExtVec G k ≤ 0 := fun s _ =>
        mul_nonpos_of_nonneg_of_nonpos (hβ_nn s)
          (strictExtVec_dot_neg hG (hKG (BidirectedGraph.mem_arcFinset_iff.1 s.2))).le
      have hsum2_le : ∑ s ∈ Finset.univ.erase vK,
          β s * ∑ k : N, (s.1 k : ℝ) * strictExtVec G k ≤ 0 := Finset.sum_nonpos hterm2
      have hα1 : α = 1 := by
        by_contra hne1
        have hpos : 0 < α - 1 := lt_of_le_of_ne (by linarith) (Ne.symm (sub_ne_zero.2 hne1))
        have hlt : (α - 1) * (∑ k : N, (v k : ℝ) * strictExtVec G k) < 0 :=
          mul_neg_of_pos_of_neg hpos hv_neg
        linarith
      have hβ0 : ∀ s ∈ Finset.univ.erase vK, β s = 0 := by
        intro s hs
        by_contra hne0
        have hpos : 0 < β s := lt_of_le_of_ne (hβ_nn s) (Ne.symm hne0)
        have hlt : β s * ∑ k : N, (s.1 k : ℝ) * strictExtVec G k < 0 :=
          mul_neg_of_pos_of_neg hpos
            (strictExtVec_dot_neg hG (hKG (BidirectedGraph.mem_arcFinset_iff.1 s.2)))
        have hsum_neg := sum_neg_of_nonpos_of_exists_neg hterm2 ⟨s, hs, hlt⟩
        linarith
      have hex_u : ∃ u : (G.eraseArc v).arcFinset, 0 < c u * d u vK := by
        by_contra hall
        push Not at hall
        have hα0 : α = 0 := Finset.sum_eq_zero fun u _ =>
          le_antisymm (hall u) (mul_nonneg (hc u) (hd_nn u vK))
        linarith
      obtain ⟨u, hu_pos⟩ := hex_u
      have hcu_pos : 0 < c u := by
        rcases mul_pos_iff.1 hu_pos with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact h1
        · linarith [hc u]
      have hdu_pos : 0 < d u vK := by
        rcases mul_pos_iff.1 hu_pos with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact h2
        · linarith [hd_nn u vK]
      have hdu_other : ∀ s ∈ Finset.univ.erase vK, d u s = 0 := by
        intro s hs
        have hβs0 := hβ0 s hs
        have hprod0 : c u * d u s = 0 := by
          have hle := Finset.single_le_sum (f := fun u' => c u' * d u' s)
            (fun u' _ => mul_nonneg (hc u') (hd_nn u' s)) (Finset.mem_univ u)
          have hge := mul_nonneg (hc u) (hd_nn u s)
          linarith
        rcases mul_eq_zero.1 hprod0 with h | h
        · linarith
        · exact h
      have hu_eq : arcReal u.1 = d u vK • arcReal v := by
        rw [hd_eq u, ← Finset.add_sum_erase _ _ (Finset.mem_univ vK)]
        have hrest : ∑ s ∈ Finset.univ.erase vK, d u s • arcReal s.1 = 0 :=
          Finset.sum_eq_zero fun s hs => by simp [hdu_other s hs]
        rw [hrest, add_zero]
      have huv_eq : u.1 = v := eq_of_isBidirectedBoundary_smul_eq
        ((G.eraseArc v).valid u.1 (BidirectedGraph.mem_arcFinset_iff.1 u.2))
        (G.valid v (hKG hvK)) hdu_pos hu_eq
      exact (BidirectedGraph.mem_eraseArc_iff.1 (BidirectedGraph.mem_arcFinset_iff.1 u.2)).2 huv_eq
    apply hKmin v hvK
    have h1a : 0 < 1 - α := by linarith
    have hveq : arcReal v = (1 - α)⁻¹ • ∑ s ∈ Finset.univ.erase vK, β s • arcReal s.1 := by
      funext k
      have hk := congrFun hv_split k
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply] at hk ⊢
      have hdiff : (1 - α) * arcReal v k = ∑ s ∈ Finset.univ.erase vK, β s * arcReal s.1 k := by
        linarith
      rw [← hdiff, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt h1a), one_mul]
    rw [hveq]
    refine arcCone_smul_mem (inv_nonneg.2 h1a.le) ?_
    suffices ∀ S : Finset K.arcFinset, vK ∉ S →
        (∑ s ∈ S, β s • arcReal s.1) ∈ arcCone (K.eraseArc v) from
      this (Finset.univ.erase vK) (Finset.notMem_erase vK _)
    intro S hS
    induction S using Finset.induction with
    | empty => simpa using zero_mem_arcCone (K.eraseArc v)
    | insert a T haT ih =>
      rw [Finset.sum_insert haT]
      have hav : a ≠ vK := fun h => hS (h ▸ Finset.mem_insert_self a T)
      have ha_ne : a.1 ≠ v := fun h => hav (Subtype.ext h)
      have ha_mem : a.1 ∈ (K.eraseArc v).arcs :=
        BidirectedGraph.mem_eraseArc_iff.2 ⟨BidirectedGraph.mem_arcFinset_iff.1 a.2, ha_ne⟩
      exact arcCone_add_mem (arcCone_smul_mem (hβ_nn a) (mem_arcCone_of_mem_arcs ha_mem))
        (ih fun hvT => hS (Finset.mem_insert_of_mem hvT))
  exact Subset.antisymm (arcCone_mono fun v hv => hv.1) (hKcone ▸ arcCone_mono hK_sub)

/-- Every signed poset `G` satisfies `G.hasseDiagram = G.extremeRays`. -/
theorem hasseDiagram_eq_extremeRays [Fintype N] {G : BidirectedGraph N} (hG : G.IsSignedPoset) :
    G.hasseDiagram = G.extremeRays := by
  have htc_eq : G.extremeRays.transitiveClosure = G := by
    apply transitive_eq_of_ideals_eq G.extremeRays.isTransitive_transitiveClosure hG.isTransitive
    rw [ideals_transitiveClosure]
    ext A
    simp only [BidirectedGraph.mem_ideals_iff]
    constructor
    · intro hA v hv
      have hv_cone : arcReal v ∈ arcCone G.extremeRays :=
        arcCone_extremeRays_eq hG ▸ mem_arcCone_of_mem_arcs hv
      have hle := (mem_arcCone_iff_forall_ideals.1 hv_cone) A
        (BidirectedGraph.mem_ideals_iff.2 hA)
      rw [evalSigned_arcReal] at hle
      exact_mod_cast hle
    · intro hA v hv
      exact hA v hv.1
  apply BidirectedGraph.ext
  ext v
  rw [BidirectedGraph.mem_hasseDiagram_iff, G.transitiveClosure_eq_self hG.isTransitive,
    BidirectedGraph.mem_extremeRays_iff]
  constructor
  · rintro ⟨hvG, hnotred⟩
    refine ⟨hvG, ?_⟩
    by_contra hvin
    have hv_not_ext : v ∉ G.extremeRays.arcs := fun h => h.2 hvin
    have hv_tc : TransitiveClosureMem G.extremeRays.arcs v := by
      have : v ∈ G.extremeRays.transitiveClosure.arcs := htc_eq.symm ▸ hvG
      exact BidirectedGraph.mem_transitiveClosure_iff.1 this
    cases hv_tc with
    | base h => exact hv_not_ext h
    | add hw₁ hw₂ hns hopp _ =>
      have h1 : _ ∈ G.arcs := htc_eq ▸ BidirectedGraph.mem_transitiveClosure_iff.2 hw₁
      have h2 : _ ∈ G.arcs := htc_eq ▸ BidirectedGraph.mem_transitiveClosure_iff.2 hw₂
      exact hnotred (BidirectedGraph.isReducibleArc_iff.2 (Or.inl ⟨_, h1, _, h2, hns, hopp, rfl⟩))
    | half_selfloops hw₁ hw₂ hd h2 =>
      have h1 : _ ∈ G.arcs := htc_eq ▸ BidirectedGraph.mem_transitiveClosure_iff.2 hw₁
      have h2' : _ ∈ G.arcs := htc_eq ▸ BidirectedGraph.mem_transitiveClosure_iff.2 hw₂
      exact hnotred (BidirectedGraph.isReducibleArc_iff.2 (Or.inr ⟨_, h1, _, h2', hd, h2⟩))
  · rintro ⟨hvG, hnotcone⟩
    refine ⟨hvG, fun hred => hnotcone ?_⟩
    rcases BidirectedGraph.isReducibleArc_iff.1 hred with
      ⟨w₁, hw₁, w₂, hw₂, _, _, rfl⟩ | ⟨w₁, hw₁, w₂, hw₂, hd, h2⟩
    · have hne1 : w₁ ≠ w₁ + w₂ := fun h =>
        (G.valid w₂ hw₂).ne_zero (by have := eq_sub_of_add_eq' h.symm; simpa using this)
      have hne2 : w₂ ≠ w₁ + w₂ := fun h =>
        (G.valid w₁ hw₁).ne_zero (by have := eq_sub_of_add_eq h.symm; simpa using this)
      rw [arcReal_add]
      exact arcCone_add_mem
        (mem_arcCone_of_mem_arcs (BidirectedGraph.mem_eraseArc_iff.2 ⟨hw₁, hne1⟩))
        (mem_arcCone_of_mem_arcs (BidirectedGraph.mem_eraseArc_iff.2 ⟨hw₂, hne2⟩))
    · have hne1 : w₁ ≠ v := by
        rintro rfl
        obtain ⟨i, j, hij, hw₁s, hw₂s⟩ := diffVertexSelfloops_iff.1 hd
        have heq : w₂ = w₁ := by
          funext k
          have hk := congrFun h2 k
          simp only [Pi.smul_apply, nsmul_eq_mul, Pi.add_apply] at hk
          omega
        subst heq
        rcases hw₁s with rfl | rfl <;> rcases hw₂s with h | h
        · have := congrFun h i; simp [arcPos_apply, hij] at this
        · have := congrFun h i; simp [arcPos_apply, arcNeg_apply, hij] at this
        · have := congrFun h i; simp [arcNeg_apply, arcPos_apply, hij] at this
        · have := congrFun h i; simp [arcNeg_apply, hij] at this
      have hne2 : w₂ ≠ v := by
        rintro rfl
        obtain ⟨i, j, hij, hw₁s, hw₂s⟩ := diffVertexSelfloops_iff.1 hd
        have heq : w₁ = w₂ := by
          funext k
          have hk := congrFun h2 k
          simp only [Pi.smul_apply, nsmul_eq_mul, Pi.add_apply] at hk
          omega
        subst heq
        rcases hw₁s with h | h <;> rcases hw₂s with rfl | rfl
        · have := congrFun h j; simp [arcPos_apply, hij.symm] at this
        · have := congrFun h j; simp [arcPos_apply, arcNeg_apply, hij.symm] at this
        · have := congrFun h j; simp [arcNeg_apply, arcPos_apply, hij.symm] at this
        · have := congrFun h j; simp [arcNeg_apply, hij.symm] at this
      have hv_eq : arcReal v = (1 / 2 : ℝ) • (arcReal w₁ + arcReal w₂) := by
        funext k
        have hk := congrFun h2 k
        simp only [Pi.smul_apply, nsmul_eq_mul, Pi.add_apply] at hk
        simp only [arcReal_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
        have hkR : (2 : ℝ) * (v k : ℝ) = (w₁ k : ℝ) + (w₂ k : ℝ) := by exact_mod_cast hk
        linarith
      rw [hv_eq]
      exact arcCone_smul_mem (by norm_num)
        (arcCone_add_mem
          (mem_arcCone_of_mem_arcs (BidirectedGraph.mem_eraseArc_iff.2 ⟨hw₁, hne1⟩))
          (mem_arcCone_of_mem_arcs (BidirectedGraph.mem_eraseArc_iff.2 ⟨hw₂, hne2⟩)))

/-- `G.hasseDiagram` is a Hasse diagram (minimum generating subgraph) of any signed poset `G`. -/
theorem isHasseDiagramOf_hasseDiagram [Finite N] {G : BidirectedGraph N} (hG : G.IsSignedPoset) :
    G.hasseDiagram.IsHasseDiagramOf G := by
  have := Fintype.ofFinite N
  rw [BidirectedGraph.isHasseDiagramOf_iff, G.transitiveClosure_eq_self hG.isTransitive,
    hasseDiagram_eq_extremeRays hG]
  constructor
  · apply transitive_eq_of_ideals_eq G.extremeRays.isTransitive_transitiveClosure hG.isTransitive
    rw [ideals_transitiveClosure]
    ext A
    simp only [BidirectedGraph.mem_ideals_iff]
    constructor
    · intro hA v hv
      have hv_cone : arcReal v ∈ arcCone G.extremeRays :=
        arcCone_extremeRays_eq hG ▸ mem_arcCone_of_mem_arcs hv
      have hle := (mem_arcCone_iff_forall_ideals.1 hv_cone) A
        (BidirectedGraph.mem_ideals_iff.2 hA)
      rw [evalSigned_arcReal] at hle
      exact_mod_cast hle
    · intro hA v hv
      exact hA v hv.1
  · intro K hK v hv
    by_contra hvK
    have hKsub : K.arcs ⊆ (G.eraseArc v).arcs := fun u hu =>
      BidirectedGraph.mem_eraseArc_iff.2 ⟨hK ▸ K.subset_transitiveClosure hu, fun h => hvK (h ▸ hu)⟩
    have hv_in : arcReal v ∈ arcCone (G.eraseArc v) := by
      have : arcReal v ∈ arcCone K.transitiveClosure := hK ▸ mem_arcCone_of_mem_arcs hv.1
      rw [arcCone_transitiveClosure] at this
      exact arcCone_mono hKsub this
    exact hv.2 hv_in

/-- Uniqueness of the Hasse diagram: any minimum generating subgraph of a signed poset `G`
equals `G.hasseDiagram`. -/
theorem eq_hasseDiagram_of_isHasseDiagramOf [Finite N] {H G : BidirectedGraph N}
    (hG : G.IsSignedPoset) (hH : H.IsHasseDiagramOf G) : H = G.hasseDiagram := by
  have h1 := BidirectedGraph.isHasseDiagramOf_iff.1 (isHasseDiagramOf_hasseDiagram hG)
  have hH' := BidirectedGraph.isHasseDiagramOf_iff.1 hH
  exact BidirectedGraph.ext (Subset.antisymm (hH'.2 G.hasseDiagram h1.1) (h1.2 H hH'.1))

theorem arcCone_hasseDiagram_eq [Fintype N] {G : BidirectedGraph N} (hG : G.IsSignedPoset) :
    arcCone G.hasseDiagram = arcCone G := by
  rw [hasseDiagram_eq_extremeRays hG]
  exact arcCone_extremeRays_eq hG

/-- The Hasse diagram of the raw graph `vertexGraphRaw f x` equals `vertexHasse f x`. -/
theorem hasseDiagram_vertexGraphRaw_eq_vertexHasse [Fintype N] {f : SignedSubset N → ℝ}
    (hf : IsBisubmodular f) {x : N → ℝ} (hx : x ∈ bisubmodularPolyhedron f) :
    (vertexGraphRaw f x).hasseDiagram = vertexHasse f x := by
  have htc := transitiveClosure_vertexGraphRaw_eq_vertexSignedPoset hf hx
  have htr : (vertexSignedPoset f x).IsTransitive := by
    rw [vertexSignedPoset_eq_familyBidirectedGraph]
    exact isTransitive_familyBidirectedGraph _
  apply BidirectedGraph.ext
  ext v
  rw [vertexHasse_eq_hasseDiagram, BidirectedGraph.mem_hasseDiagram_iff,
    BidirectedGraph.mem_hasseDiagram_iff, htc,
    (vertexSignedPoset f x).transitiveClosure_eq_self htr]

/-- Separating functional for a Hasse arc `a ∈ G.hasseDiagram.arcs` of a signed poset `G`:
there exists `y : N → ℝ` with `⟨a, y⟩ = 0` and `⟨v, y⟩ < 0` strictly for all `v ∈ G.arcs \ {a}`. -/
theorem exists_separating_functional_of_mem_hasseDiagram [Fintype N] {G : BidirectedGraph N}
    (hG : G.IsSignedPoset) {a : N → ℤ} (ha : a ∈ G.hasseDiagram.arcs) :
    ∃ y : N → ℝ, (∑ k : N, (a k : ℝ) * y k = 0) ∧
      ∀ v ∈ G.arcs, v ≠ a → ∑ k : N, (v k : ℝ) * y k < 0 := by
  rw [hasseDiagram_eq_extremeRays hG, BidirectedGraph.mem_extremeRays_iff] at ha
  have hnot := ha.2
  rw [mem_arcCone_iff_farkas] at hnot
  push Not at hnot
  obtain ⟨u, hu, hua⟩ := hnot
  let z := strictExtVec G
  have hza : ∑ k : N, (a k : ℝ) * z k < 0 := strictExtVec_dot_neg hG ha.1
  let ca : ℝ := ∑ k : N, (a k : ℝ) * u k
  let cz : ℝ := -(∑ k : N, (a k : ℝ) * z k)
  refine ⟨fun k => ca * z k + cz * u k, ?_, ?_⟩
  · have hsum : ∑ k : N, (a k : ℝ) * (ca * z k + cz * u k) =
        ca * (∑ k : N, (a k : ℝ) * z k) + cz * (∑ k : N, (a k : ℝ) * u k) := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun k _ => by ring
    rw [hsum]; simp only [ca, cz]; ring
  · intro v hv hne
    have hsum : ∑ k : N, (v k : ℝ) * (ca * z k + cz * u k) =
        ca * (∑ k : N, (v k : ℝ) * z k) + cz * (∑ k : N, (v k : ℝ) * u k) := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun k _ => by ring
    rw [hsum]
    have hca_pos : 0 < ca := hua
    have hcz_pos : 0 < cz := by simp only [cz]; linarith
    have hvz : ∑ k : N, (v k : ℝ) * z k < 0 := strictExtVec_dot_neg hG hv
    have hvu : ∑ k : N, (v k : ℝ) * u k ≤ 0 := hu v (BidirectedGraph.mem_eraseArc_iff.2 ⟨hv, hne⟩)
    have h1 : ca * (∑ k : N, (v k : ℝ) * z k) < 0 := mul_neg_of_pos_of_neg hca_pos hvz
    have h2 : cz * (∑ k : N, (v k : ℝ) * u k) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hcz_pos.le hvu
    linarith

/-- For a signed poset `G` and Hasse arc `a ∈ G.hasseDiagram.arcs`, any `u ∈ (G.addNegArc a).tc`
that is annihilated by the separating functional `y` must equal `a` or `-a`. -/
theorem eq_or_neg_of_mem_tc_addNegArc_dot_zero [Fintype N] {G : BidirectedGraph N}
    {a : N → ℤ} (ha : IsBidirectedBoundary a) {y : N → ℝ}
    (hya : ∑ k : N, (a k : ℝ) * y k = 0)
    (hyv : ∀ v ∈ G.arcs, v ≠ a → ∑ k : N, (v k : ℝ) * y k < 0) :
    (∀ v ∈ (G.addNegArc a ha).transitiveClosure.arcs, ∑ k : N, (v k : ℝ) * y k ≤ 0) ∧
    (∀ v ∈ (G.addNegArc a ha).transitiveClosure.arcs,
      ∑ k : N, (v k : ℝ) * y k = 0 → v = a ∨ v = -a) := by
  have hle : ∀ v ∈ (G.addNegArc a ha).transitiveClosure.arcs, ∑ k : N, (v k : ℝ) * y k ≤ 0 := by
    intro v hv
    rw [BidirectedGraph.mem_transitiveClosure_iff] at hv
    induction hv with
    | @base v' h =>
      rcases (BidirectedGraph.mem_addNegArc_iff ha).1 h with rfl | hvG
      · have hneg : ∑ k : N, ((-a) k : ℝ) * y k = -(∑ k : N, (a k : ℝ) * y k) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun k _ => by simp
        rw [hneg, hya, neg_zero]
      · by_cases hva : v' = a
        · rw [hva, hya]
        · exact (hyv v' hvG hva).le
    | @add v₁ v₂ _ _ _ _ _ ihv ihw =>
      have hadd : ∑ k : N, ((v₁ + v₂) k : ℝ) * y k =
          (∑ k : N, (v₁ k : ℝ) * y k) + ∑ k : N, (v₂ k : ℝ) * y k := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => by simp [add_mul]
      rw [hadd]; linarith
    | @half_selfloops v₁ v₂ u _ _ _ h2 ihv ihw =>
      have hsum : 2 * ∑ k : N, (u k : ℝ) * y k =
          (∑ k : N, (v₁ k : ℝ) * y k) + ∑ k : N, (v₂ k : ℝ) * y k := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hk := congrFun h2 k
        simp only [Pi.smul_apply, nsmul_eq_mul, Pi.add_apply] at hk
        have hkR : (2 : ℝ) * (u k : ℝ) = (v₁ k : ℝ) + (v₂ k : ℝ) := by exact_mod_cast hk
        calc (2 : ℝ) * ((u k : ℝ) * y k) = ((2 : ℝ) * (u k : ℝ)) * y k := by ring
          _ = ((v₁ k : ℝ) + (v₂ k : ℝ)) * y k := by rw [hkR]
          _ = (v₁ k : ℝ) * y k + (v₂ k : ℝ) * y k := by ring
      linarith
  refine ⟨hle, ?_⟩
  intro v hv h0
  rw [BidirectedGraph.mem_transitiveClosure_iff] at hv
  induction hv with
  | @base v' h =>
    rcases (BidirectedGraph.mem_addNegArc_iff ha).1 h with rfl | hvG
    · exact Or.inr rfl
    · by_cases hva : v' = a
      · exact Or.inl hva
      · linarith [hyv v' hvG hva]
  | @add v₁ v₂ hv₁ hv₂ _ hopp hne ihv₁ ihv₂ =>
    have h1 := hle v₁ (BidirectedGraph.mem_transitiveClosure_iff.2 hv₁)
    have h2 := hle v₂ (BidirectedGraph.mem_transitiveClosure_iff.2 hv₂)
    have hadd : ∑ k : N, ((v₁ + v₂) k : ℝ) * y k =
        (∑ k : N, (v₁ k : ℝ) * y k) + ∑ k : N, (v₂ k : ℝ) * y k := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by simp [add_mul]
    rw [hadd] at h0
    have h10 : ∑ k : N, (v₁ k : ℝ) * y k = 0 := by linarith
    have h20 : ∑ k : N, (v₂ k : ℝ) * y k = 0 := by linarith
    rcases ihv₁ h10 with h1a | h1a <;> rcases ihv₂ h20 with h2a | h2a
    · rw [h1a, h2a] at hopp
      obtain ⟨k, hk⟩ := oppositelyIncident_iff.1 hopp
      have : 0 ≤ a k * a k := mul_self_nonneg (a k)
      omega
    · rw [h1a, h2a] at hne; exact absurd (add_neg_cancel a) hne
    · rw [h1a, h2a] at hne; exact absurd (neg_add_cancel a) hne
    · rw [h1a, h2a] at hopp
      obtain ⟨k, hk⟩ := oppositelyIncident_iff.1 hopp
      have : 0 ≤ (-a) k * (-a) k := mul_self_nonneg ((-a) k)
      omega
  | @half_selfloops v₁ v₂ u hv₁ hv₂ hd h2 ihv₁ ihv₂ =>
    have h1 := hle v₁ (BidirectedGraph.mem_transitiveClosure_iff.2 hv₁)
    have h2' := hle v₂ (BidirectedGraph.mem_transitiveClosure_iff.2 hv₂)
    have hsum : 2 * ∑ k : N, (u k : ℝ) * y k =
        (∑ k : N, (v₁ k : ℝ) * y k) + ∑ k : N, (v₂ k : ℝ) * y k := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk := congrFun h2 k
      simp only [Pi.smul_apply, nsmul_eq_mul, Pi.add_apply] at hk
      have hkR : (2 : ℝ) * (u k : ℝ) = (v₁ k : ℝ) + (v₂ k : ℝ) := by exact_mod_cast hk
      calc (2 : ℝ) * ((u k : ℝ) * y k) = ((2 : ℝ) * (u k : ℝ)) * y k := by ring
        _ = ((v₁ k : ℝ) + (v₂ k : ℝ)) * y k := by rw [hkR]
        _ = (v₁ k : ℝ) * y k + (v₂ k : ℝ) * y k := by ring
    have h10 : ∑ k : N, (v₁ k : ℝ) * y k = 0 := by linarith
    have h20 : ∑ k : N, (v₂ k : ℝ) * y k = 0 := by linarith
    exfalso
    obtain ⟨i, j, hij, hv₁s, hv₂s⟩ := diffVertexSelfloops_iff.1 hd
    have hsupp : v₁ = v₂ ∨ v₁ = -v₂ := by
      rcases ihv₁ h10 with h1a | h1a <;> rcases ihv₂ h20 with h2a | h2a
      · exact Or.inl (h1a.trans h2a.symm)
      · exact Or.inr (by rw [h1a, h2a, neg_neg])
      · exact Or.inr (by rw [h1a, h2a])
      · exact Or.inl (h1a.trans h2a.symm)
    rcases hv₁s with rfl | rfl <;> rcases hv₂s with rfl | rfl <;> rcases hsupp with h | h
    · have := congrFun h i; simp [arcPos_apply, hij] at this
    · have := congrFun h i; simp [arcPos_apply, hij] at this
    · have := congrFun h i; simp [arcPos_apply, arcNeg_apply, hij] at this
    · have := congrFun h i; simp [arcPos_apply, arcNeg_apply, hij] at this
    · have := congrFun h i; simp [arcNeg_apply, arcPos_apply, hij] at this
    · have := congrFun h i; simp [arcNeg_apply, arcPos_apply, hij] at this
    · have := congrFun h i; simp [arcNeg_apply, hij] at this
    · have := congrFun h i; simp [arcNeg_apply, hij] at this

end HasseDiagram

end Papers.arxiv_2405_01039
