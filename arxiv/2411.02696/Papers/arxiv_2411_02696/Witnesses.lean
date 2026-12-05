module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shilei Fan, Mamateli Kadir, Peishan Li,
   "The structure of tiles in $\mathbb{Z}_{p^n}\times \mathbb{Z}_q$ and $\mathbb{Z}_{p^n}\times
   \mathbb{Z}_p$", arXiv:2411.02696, https://arxiv.org/abs/2411.02696v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_02696.Defs
public import Papers.arxiv_2411_02696.PHomogeneous
public import Papers.arxiv_2411_02696.PHomogeneousTiles
public import Papers.arxiv_2411_02696.Preliminaries
public import Papers.arxiv_2411_02696.ZpnZpFourier

import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Counterexamples, Vacuity Proofs, and Non-Vacuity Witnesses

This module proves, under standard Lean axioms only, the literal-statement counterexamples,
vacuity proof, and standing-hypothesis non-vacuity witnesses for Fan–Kadir–Li (2024),
`arXiv:2411.02696v1`:

* **Standing-hypothesis non-vacuity**: `nonvacuity_zpnZq_tile_pow`,
  `nonvacuity_zpnZq_tile_pow_mul`, `nonvacuity_zpnZp_case1`,
  `nonvacuity_zpnZp_case2_repaired`, and `nonvacuity_zpnZp_case3_repaired` jointly inhabit all
  standing hypotheses on non-degenerate tiles in
  $\mathbb{Z}/p^n\mathbb{Z} \times \mathbb{Z}/q\mathbb{Z}$ and
  $\mathbb{Z}/p^n\mathbb{Z} \times \mathbb{Z}/p\mathbb{Z}$.
* **Literal `\label{2}` counterexample**: `lem2_literal_counterexample` shows that for any
  prime `p` and `1 ≤ n`, the constant vector `fun _ ↦ 1` lies in `rootRelationModule p` yet
  does not satisfy the claimed `p ^ n` congruence after any permutation.
* **Literal `\label{main2}`(2) vacuity**: `main2_part2_literal_vacuous` proves from
  `gammaCandidates_nonempty` that the hypothesis of literal `\label{main2}`(2) never holds.
* **Literal `\label{lem4.9}` and `\label{main2}`(3) counterexamples**: `ceTileOmega`/`ceTileT`
  (in $\mathbb{Z}/8\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$) refute literal `\label{lem4.9}` and
  the slice conclusion of `\label{main2}`(3), while `ceDegOmega`/`ceDegT` (in
  $\mathbb{Z}/4\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$, with `j₀ = n = 2`) refutes the tilted-set
  size conclusion of literal `\label{main2}`(3).
-/

public section

namespace Papers.arxiv_2411_02696

section Helpers

private lemma mem_prodZeroSet_iff_plane_filter {p n : ℕ} [NeZero (p ^ n)] [NeZero p]
    (hp : p.Prime) (hn : 1 ≤ n) (A : Finset (ZMod (p ^ n) × ZMod p))
    (d : ZMod (p ^ n) × ZMod p) :
    d ∈ prodZeroSet A ↔
      ∀ t t' : ZMod (p ^ n), t.val % p ^ (n - 1) = t'.val % p ^ (n - 1) →
        (A.filter fun x ↦
          x.1 * d.1 + ((p ^ (n - 1) * x.2.val * d.2.val : ℕ) : ZMod (p ^ n)) = t).card =
          (A.filter fun x ↦
            x.1 * d.1 + ((p ^ (n - 1) * x.2.val * d.2.val : ℕ) : ZMod (p ^ n)) = t').card := by
  have htfae := (prodZeroSet_equidistribution_tfae hp hn A d).out 1 3
  have hfilt : ∀ t : ZMod (p ^ n), A ∩ zpPlane p n d t = A.filter fun x ↦
      x.1 * d.1 + ((p ^ (n - 1) * x.2.val * d.2.val : ℕ) : ZMod (p ^ n)) = t := fun t ↦ by
    ext x
    simp only [Finset.mem_inter, Finset.mem_filter, mem_zpPlane_iff, zpInnerProd_apply]
  simpa [hfilt] using htfae

private lemma isPHomogeneousWith_of_range2 {p : ℕ} {C : Finset (ZMod (p ^ 2))}
    {I : Finset ℕ} (hCne : C.Nonempty) (hIsub : I ⊆ Finset.range 2)
    (h0 : ∀ u ∈ C.image (fun c : ZMod (p ^ 2) ↦ (c.val : ZMod (p ^ 0))),
      ((C.image fun c : ZMod (p ^ 2) ↦ (c.val : ZMod (p ^ 1))).filter
        fun v ↦ (v.val : ZMod (p ^ 0)) = u).card = if 0 ∈ I then p else 1)
    (h1 : ∀ u ∈ C.image (fun c : ZMod (p ^ 2) ↦ (c.val : ZMod (p ^ 1))),
      ((C.image fun c : ZMod (p ^ 2) ↦ (c.val : ZMod (p ^ 2))).filter
        fun v ↦ (v.val : ZMod (p ^ 1)) = u).card = if 1 ∈ I then p else 1) :
    IsPHomogeneousWith p 2 C I := by
  rw [isPHomogeneousWith_iff]
  refine ⟨hCne, hIsub, fun i hi u hu ↦ ?_⟩
  have hi_lt : i < 2 := Finset.mem_range.mp hi
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · simpa [descendantCount_def, levelModSet_def] using h0 u (by simpa [levelModSet_def] using hu)
  · simpa [descendantCount_def, levelModSet_def] using h1 u (by simpa [levelModSet_def] using hu)

private lemma isPHomogeneousWith_of_range3 {p : ℕ} {C : Finset (ZMod (p ^ 3))}
    {I : Finset ℕ} (hCne : C.Nonempty) (hIsub : I ⊆ Finset.range 3)
    (h0 : ∀ u ∈ C.image (fun c : ZMod (p ^ 3) ↦ (c.val : ZMod (p ^ 0))),
      ((C.image fun c : ZMod (p ^ 3) ↦ (c.val : ZMod (p ^ 1))).filter
        fun v ↦ (v.val : ZMod (p ^ 0)) = u).card = if 0 ∈ I then p else 1)
    (h1 : ∀ u ∈ C.image (fun c : ZMod (p ^ 3) ↦ (c.val : ZMod (p ^ 1))),
      ((C.image fun c : ZMod (p ^ 3) ↦ (c.val : ZMod (p ^ 2))).filter
        fun v ↦ (v.val : ZMod (p ^ 1)) = u).card = if 1 ∈ I then p else 1)
    (h2 : ∀ u ∈ C.image (fun c : ZMod (p ^ 3) ↦ (c.val : ZMod (p ^ 2))),
      ((C.image fun c : ZMod (p ^ 3) ↦ (c.val : ZMod (p ^ 3))).filter
        fun v ↦ (v.val : ZMod (p ^ 2)) = u).card = if 2 ∈ I then p else 1) :
    IsPHomogeneousWith p 3 C I := by
  rw [isPHomogeneousWith_iff]
  refine ⟨hCne, hIsub, fun i hi u hu ↦ ?_⟩
  have hi_lt : i < 3 := Finset.mem_range.mp hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
  · simpa [descendantCount_def, levelModSet_def] using h0 u (by simpa [levelModSet_def] using hu)
  · simpa [descendantCount_def, levelModSet_def] using h1 u (by simpa [levelModSet_def] using hu)
  · simpa [descendantCount_def, levelModSet_def] using h2 u (by simpa [levelModSet_def] using hu)

end Helpers

section CounterexampleTiles

/-- Explicit counterexample tile $\Omega_{\mathrm{ce}} = \{(0,0),(1,0),(2,0),(1,1)\}
\subseteq \mathbb{Z}/8\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$ refuting literal `\label{lem4.9}`
and the slice statement of literal `\label{main2}`(3). -/
def ceTileOmega : Finset (ZMod (2 ^ 3) × ZMod 2) :=
  {(0, 0), (1, 0), (2, 0), (1, 1)}

theorem ceTileOmega_def :
    ceTileOmega = {(0, 0), (1, 0), (2, 0), (1, 1)} := by
  rfl

/-- Explicit tiling complement $T_{\mathrm{ce}} = \{(0,0),(4,0),(2,1),(6,1)\}
\subseteq \mathbb{Z}/8\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$ for `ceTileOmega`. -/
def ceTileT : Finset (ZMod (2 ^ 3) × ZMod 2) :=
  {(0, 0), (4, 0), (2, 1), (6, 1)}

theorem ceTileT_def :
    ceTileT = {(0, 0), (4, 0), (2, 1), (6, 1)} := by
  rfl

/-- `(ceTileOmega, ceTileT)` is a tiling pair in `ZMod (2 ^ 3) × ZMod 2`. -/
theorem ceTile_isTilingPair : IsTilingPair ceTileOmega ceTileT := by
  rw [isTilingPair_iff_card_and_sub_inter, ceTileOmega_def, ceTileT_def]
  exact ⟨by decide, by decide⟩

/-- Cardinality of `ceTileOmega` is `2 ^ 2`. -/
theorem ceTileOmega_card : ceTileOmega.card = 2 ^ 2 := by
  rw [ceTileOmega_def]
  decide

/-- The branch-level index set `prodBranchSet 2 3 2 ceTileOmega` equals `{2}`. -/
theorem prodBranchSet_ceTileOmega : prodBranchSet 2 3 2 ceTileOmega = {2} := by
  ext i
  rw [mem_prodBranchSet_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨hi, hmem⟩
    rw [mem_prodZeroSet_iff_plane_filter Nat.prime_two (by decide), ceTileOmega_def] at hmem
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
    · exact absurd hmem (by decide)
    · exact absurd hmem (by decide)
    · rfl
  · rintro rfl
    refine ⟨by decide, ?_⟩
    rw [mem_prodZeroSet_iff_plane_filter Nat.prime_two (by decide), ceTileOmega_def]
    decide

/-- The minimal off-branch index `gammaOmega 2 3 ceTileOmega` equals `1`. -/
theorem gammaOmega_ceTileOmega : gammaOmega 2 3 ceTileOmega = 1 := by
  have hmem1 : 1 ∈ gammaCandidates 2 3 ceTileOmega := by
    rw [mem_gammaCandidates_iff, prodBranchSet_ceTileOmega]
    refine ⟨by decide, by decide, 1, by decide, ?_⟩
    rw [mem_prodZeroSet_iff_plane_filter Nat.prime_two (by decide), ceTileOmega_def]
    decide
  have hnot0 : 0 ∉ gammaCandidates 2 3 ceTileOmega := by
    intro h0
    rcases (mem_gammaCandidates_iff.mp h0).2.2 with ⟨b, _, hmem⟩
    rw [mem_prodZeroSet_iff_plane_filter Nat.prime_two (by decide), ceTileOmega_def] at hmem
    revert b
    decide
  have hmem_g := gammaOmega_mem ⟨1, hmem1⟩
  have hle : gammaOmega 2 3 ceTileOmega ≤ 1 := gammaOmega_le hmem1
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
  · exact absurd (h0 ▸ hmem_g) hnot0
  · exact h1

/-- Explicit boundary tile $\Omega_{\mathrm{deg}} = \{(0,0),(1,0),(0,1),(3,1)\}
\subseteq \mathbb{Z}/4\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$ attaining `gammaOmega 2 2 = 2`. -/
def ceDegOmega : Finset (ZMod (2 ^ 2) × ZMod 2) :=
  {(0, 0), (1, 0), (0, 1), (3, 1)}

theorem ceDegOmega_def :
    ceDegOmega = {(0, 0), (1, 0), (0, 1), (3, 1)} := by
  rfl

/-- Explicit tiling complement $T_{\mathrm{deg}} = \{(0,0),(2,0)\}
\subseteq \mathbb{Z}/4\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$ for `ceDegOmega`. -/
def ceDegT : Finset (ZMod (2 ^ 2) × ZMod 2) :=
  {(0, 0), (2, 0)}

theorem ceDegT_def :
    ceDegT = {(0, 0), (2, 0)} := by
  rfl

/-- `(ceDegOmega, ceDegT)` is a tiling pair in `ZMod (2 ^ 2) × ZMod 2`. -/
theorem ceDeg_isTilingPair : IsTilingPair ceDegOmega ceDegT := by
  rw [isTilingPair_iff_card_and_sub_inter, ceDegOmega_def, ceDegT_def]
  exact ⟨by decide, by decide⟩

/-- Cardinality of `ceDegOmega` is `2 ^ 2`. -/
theorem ceDegOmega_card : ceDegOmega.card = 2 ^ 2 := by
  rw [ceDegOmega_def]
  decide

/-- The branch-level index set `prodBranchSet 2 2 2 ceDegOmega` equals `{1}`. -/
theorem prodBranchSet_ceDegOmega : prodBranchSet 2 2 2 ceDegOmega = {1} := by
  ext i
  rw [mem_prodBranchSet_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨hi, hmem⟩
    rw [mem_prodZeroSet_iff_plane_filter Nat.prime_two (by decide), ceDegOmega_def] at hmem
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · exact absurd hmem (by decide)
    · rfl
  · rintro rfl
    refine ⟨by decide, ?_⟩
    rw [mem_prodZeroSet_iff_plane_filter Nat.prime_two (by decide), ceDegOmega_def]
    decide

/-- The minimal off-branch index `gammaOmega 2 2 ceDegOmega` equals `2`. -/
theorem gammaOmega_ceDegOmega : gammaOmega 2 2 ceDegOmega = 2 := by
  have hmem2 : 2 ∈ gammaCandidates 2 2 ceDegOmega := by
    rw [mem_gammaCandidates_iff, prodBranchSet_ceDegOmega]
    refine ⟨by decide, by decide, 1, by decide, ?_⟩
    rw [mem_prodZeroSet_iff_plane_filter Nat.prime_two (by decide), ceDegOmega_def]
    decide
  have hnot0 : 0 ∉ gammaCandidates 2 2 ceDegOmega := by
    intro h0
    rcases (mem_gammaCandidates_iff.mp h0).2.2 with ⟨b, _, hmem⟩
    rw [mem_prodZeroSet_iff_plane_filter Nat.prime_two (by decide), ceDegOmega_def] at hmem
    revert b
    decide
  have hnot1 : 1 ∉ gammaCandidates 2 2 ceDegOmega := by
    intro h1
    have h1' := (mem_gammaCandidates_iff.mp h1).2.1
    rw [prodBranchSet_ceDegOmega] at h1'
    exact h1' (Finset.mem_singleton_self 1)
  have hmem_g := gammaOmega_mem ⟨2, hmem2⟩
  have hle : gammaOmega 2 2 ceDegOmega ≤ 2 := gammaOmega_le hmem2
  rcases (show gammaOmega 2 2 ceDegOmega = 0 ∨ gammaOmega 2 2 ceDegOmega = 1 ∨
      gammaOmega 2 2 ceDegOmega = 2 by omega) with h0 | h1 | h2
  · rw [h0] at hmem_g
    exact absurd hmem_g hnot0
  · rw [h1] at hmem_g
    exact absurd hmem_g hnot1
  · exact h2

end CounterexampleTiles

section NonVacuity

/-- Standing-hypothesis non-vacuity witness for `\label{main1}`(1): a tiling pair in
`ZMod (2 ^ 2) × ZMod 3` of cardinality `2 ^ 2` with disjoint slices and `2`-homogeneous first
projection. -/
theorem nonvacuity_zpnZq_tile_pow :
    ∃ (Ω T : Finset (ZMod (2 ^ 2) × ZMod 3)),
      Nat.Prime 2 ∧ Nat.Prime 3 ∧ (2 : ℕ) ≠ 3 ∧ 1 ≤ 2 ∧
        IsTilingPair Ω T ∧ Ω.card = 2 ^ 2 ∧
        Pairwise (fun j₁ j₂ : ZMod 3 ↦ Disjoint (prodSlice Ω j₁) (prodSlice Ω j₂)) ∧
        IsPHomogeneous 2 2 (Ω.image Prod.fst) := by
  let Ω : Finset (ZMod (2 ^ 2) × ZMod 3) := {(0, 0), (1, 1), (2, 2), (3, 0)}
  let T : Finset (ZMod (2 ^ 2) × ZMod 3) := {(0, 0), (0, 1), (0, 2)}
  refine ⟨Ω, T, Nat.prime_two, Nat.prime_three, by decide, by decide, ?_, by decide, ?_, ?_⟩
  · rw [isTilingPair_iff_card_and_sub_inter]
    exact ⟨by decide, by decide⟩
  · intro j₁ j₂ hne
    rw [prodSlice_def, prodSlice_def]
    revert j₁ j₂ hne
    decide
  · refine isPHomogeneous_iff.mpr ⟨{0, 1}, ?_⟩
    exact isPHomogeneousWith_of_range2 (by decide) (by decide) (by decide) (by decide)

/-- Standing-hypothesis non-vacuity witness for `\label{main1}`(2): a tiling pair in
`ZMod (2 ^ 2) × ZMod 3` of cardinality `2 ^ 1 * 3` whose slices are all `2`-homogeneous with
common branched level set `{1}`. -/
theorem nonvacuity_zpnZq_tile_pow_mul :
    ∃ (Ω T : Finset (ZMod (2 ^ 2) × ZMod 3)),
      Nat.Prime 2 ∧ Nat.Prime 3 ∧ (2 : ℕ) ≠ 3 ∧ 1 ≤ 2 ∧
        IsTilingPair Ω T ∧ Ω.card = 2 ^ 1 * 3 ∧
        ∀ j : ZMod 3,
          (prodSlice Ω j).card = 2 ^ 1 ∧ IsPHomogeneousWith 2 2 (prodSlice Ω j) {1} := by
  let Ω : Finset (ZMod (2 ^ 2) × ZMod 3) := {(0, 0), (2, 0), (1, 1), (3, 1), (0, 2), (2, 2)}
  let T : Finset (ZMod (2 ^ 2) × ZMod 3) := {(0, 0), (1, 0)}
  refine ⟨Ω, T, Nat.prime_two, Nat.prime_three, by decide, by decide, ?_, by decide, fun j ↦ ?_⟩
  · rw [isTilingPair_iff_card_and_sub_inter]
    exact ⟨by decide, by decide⟩
  · refine ⟨by rw [prodSlice_def]; revert j; decide, ?_⟩
    rw [prodSlice_def]
    refine isPHomogeneousWith_of_range2 ?_ (by decide) ?_ ?_
    · revert j; decide
    · revert j; decide
    · revert j; decide

/-- Standing-hypothesis non-vacuity witness for `\label{main2}`(1): a tiling pair in
`ZMod (2 ^ 2) × ZMod 2` with `|I_Ω| = t = 2` and `2`-homogeneous first projection of size
`2 ^ 2`. -/
theorem nonvacuity_zpnZp_case1 :
    ∃ (Ω T : Finset (ZMod (2 ^ 2) × ZMod 2)),
      Nat.Prime 2 ∧ 1 ≤ 2 ∧ 1 ≤ 2 ∧
        IsTilingPair Ω T ∧ Ω.card = 2 ^ 2 ∧
        (prodBranchSet 2 2 2 Ω).card = 2 ∧
        IsPHomogeneous 2 2 (Ω.image Prod.fst) ∧ (Ω.image Prod.fst).card = 2 ^ 2 := by
  let Ω : Finset (ZMod (2 ^ 2) × ZMod 2) := {(0, 0), (1, 0), (2, 1), (3, 1)}
  let T : Finset (ZMod (2 ^ 2) × ZMod 2) := {(0, 0), (0, 1)}
  have hI : prodBranchSet 2 2 2 Ω = {0, 1} := by
    ext i
    rw [mem_prodBranchSet_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hi, _⟩
      omega
    · rintro (rfl | rfl)
      · refine ⟨by decide, ?_⟩
        rw [mem_prodZeroSet_iff_plane_filter Nat.prime_two (by decide)]
        decide
      · refine ⟨by decide, ?_⟩
        rw [mem_prodZeroSet_iff_plane_filter Nat.prime_two (by decide)]
        decide
  refine ⟨Ω, T, Nat.prime_two, by decide, by decide, ?_, by decide, ?_, ?_, by decide⟩
  · rw [isTilingPair_iff_card_and_sub_inter]
    exact ⟨by decide, by decide⟩
  · rw [hI]
    decide
  · refine isPHomogeneous_iff.mpr ⟨{0, 1}, ?_⟩
    exact isPHomogeneousWith_of_range2 (by decide) (by decide) (by decide) (by decide)

/-- Standing-hypothesis non-vacuity witness for repaired `\label{main2}`(2): `ceDegOmega` and
`ceDegT` in `ZMod (2 ^ 2) × ZMod 2` satisfy `|I_Ω| = t - 1 = 1` and `gammaOmega 2 2 Ω = 2 = n`,
and every slice `prodSlice Ω y` is `2`-homogeneous of size `2 ^ 1` with common branched level
set. -/
theorem nonvacuity_zpnZp_case2_repaired :
    ∃ (Ω T : Finset (ZMod (2 ^ 2) × ZMod 2)),
      Nat.Prime 2 ∧ 1 ≤ 2 ∧ 1 ≤ 2 ∧ 2 ≤ 2 ∧
        IsTilingPair Ω T ∧ Ω.card = 2 ^ 2 ∧
        (prodBranchSet 2 2 2 Ω).card = 2 - 1 ∧
        gammaOmega 2 2 Ω = 2 ∧
        ∀ y : ZMod 2,
          (prodSlice Ω y).card = 2 ^ (2 - 1) ∧
            IsPHomogeneousWith 2 2 (prodSlice Ω y)
              ((prodBranchSet 2 2 2 Ω).image fun i ↦ 2 - 1 - i) := by
  refine ⟨ceDegOmega, ceDegT, Nat.prime_two, by decide, by decide, by decide,
    ceDeg_isTilingPair, ceDegOmega_card, ?_, gammaOmega_ceDegOmega, fun y ↦ ?_⟩
  · rw [prodBranchSet_ceDegOmega]
    decide
  · rw [prodBranchSet_ceDegOmega]
    have himg : ({1} : Finset ℕ).image (fun i ↦ 2 - 1 - i) = {0} := by decide
    rw [himg, prodSlice_def, ceDegOmega_def]
    refine ⟨by revert y; decide, ?_⟩
    refine isPHomogeneousWith_of_range2 ?_ (by decide) ?_ ?_
    · revert y; decide
    · revert y; decide
    · revert y; decide

/-- Standing-hypothesis non-vacuity witness for repaired `\label{lem4.9}` and repaired
`\label{main2}`(3): `ceTileOmega` and `ceTileT` in `ZMod (2 ^ 3) × ZMod 2` satisfy
`|I_Ω| = t - 1 = 1` and `gammaOmega 2 3 Ω = 1 < 3`, with `tiltedSet` of size `2 ^ 2` being
`2`-homogeneous and every repaired `congrSlice` being `2`-homogeneous with the common filtered
branched level set. -/
theorem nonvacuity_zpnZp_case3_repaired :
    ∃ (Ω T : Finset (ZMod (2 ^ 3) × ZMod 2)),
      Nat.Prime 2 ∧ 1 ≤ 3 ∧ 1 ≤ 2 ∧ 2 ≤ 3 ∧
        IsTilingPair Ω T ∧ Ω.card = 2 ^ 2 ∧
        (prodBranchSet 2 3 2 Ω).card = 2 - 1 ∧
        gammaOmega 2 3 Ω < 3 ∧
        ∃ b₀ : ZMod 2, b₀ ≠ 0 ∧
          (((2 ^ gammaOmega 2 3 Ω : ℕ) : ZMod (2 ^ 3)), b₀) ∈ prodZeroSet Ω ∧
          (tiltedSet 2 3 (gammaOmega 2 3 Ω) b₀ Ω).card = 2 ^ 2 ∧
          IsPHomogeneousWith 2 3 (tiltedSet 2 3 (gammaOmega 2 3 Ω) b₀ Ω)
            ((insert (gammaOmega 2 3 Ω) (prodBranchSet 2 3 2 Ω)).image fun i ↦ 3 - 1 - i) ∧
          ∀ x y, (x, y) ∈ Ω →
            IsPHomogeneousWith 2 3 (congrSlice 2 3 (gammaOmega 2 3 Ω) Ω x y)
              (((prodBranchSet 2 3 2 Ω).filter (· < gammaOmega 2 3 Ω)).image
                fun i ↦ 3 - 1 - i) := by
  refine ⟨ceTileOmega, ceTileT, Nat.prime_two, by decide, by decide, by decide,
    ceTile_isTilingPair, ceTileOmega_card, ?_, ?_, 1, by decide, ?_, ?_, ?_, ?_⟩
  · rw [prodBranchSet_ceTileOmega]
    decide
  · rw [gammaOmega_ceTileOmega]
    decide
  · rw [gammaOmega_ceTileOmega, mem_prodZeroSet_iff_plane_filter Nat.prime_two (by decide),
      ceTileOmega_def]
    decide
  · rw [gammaOmega_ceTileOmega, tiltedSet_def, ceTileOmega_def]
    simp only [Finset.image_insert, Finset.image_singleton, tiltMap_apply]
    decide
  · rw [gammaOmega_ceTileOmega, prodBranchSet_ceTileOmega]
    have himg : (insert 1 ({2} : Finset ℕ)).image (fun i ↦ 3 - 1 - i) = {0, 1} := by decide
    rw [himg, tiltedSet_def, ceTileOmega_def]
    simp only [Finset.image_insert, Finset.image_singleton, tiltMap_apply]
    exact isPHomogeneousWith_of_range3 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro x y hxy
    rw [gammaOmega_ceTileOmega, prodBranchSet_ceTileOmega]
    have hemp : (({2} : Finset ℕ).filter (· < 1)).image (fun i ↦ 3 - 1 - i) = ∅ := by decide
    have hsing : ∀ a : ZMod (2 ^ 3), IsPHomogeneousWith 2 3 {a} ∅ :=
      isPHomogeneousWith_singleton
    rw [hemp, congrSlice_def, prodSlice_def, ceTileOmega_def]
    rw [ceTileOmega_def] at hxy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxy
    rcases hxy with h | h | h | h <;> rcases Prod.ext_iff.mp h with ⟨rfl, rfl⟩
    · convert hsing 0 using 1; decide
    · convert hsing 1 using 1; decide
    · convert hsing 2 using 1; decide
    · convert hsing 1 using 1; decide

end NonVacuity

section LiteralCounterexamples

/-- Literal `\label{2}` counterexample (`p-homogenous1105arxiv.tex:613-617`): for any prime `p`
and `1 ≤ n`, the constant tuple `fun _ : Fin p ↦ (1 : ℤ)` lies in `rootRelationModule p`, yet
fails to satisfy the claimed permutation congruence modulo `p ^ n`. -/
theorem lem2_literal_counterexample {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) :
    let b : Fin p → ℤ := fun _ ↦ 1
    b ∈ rootRelationModule p ∧
      ¬ ∃ (σ : Equiv.Perm (Fin p)) (r : ℕ), r < p ^ (n - 1) ∧
        ∀ j : Fin p,
          b (σ j) ≡ (r : ℤ) + (j : ℤ) * (p ^ (n - 1) : ℤ) [ZMOD (p ^ n : ℕ)] := by
  dsimp only
  refine ⟨?_, ?_⟩
  · rw [mem_rootRelationModule_iff]
    have hζ : IsPrimitiveRoot (primRootExp p) p := by
      rw [primRootExp_def]
      exact Complex.isPrimitiveRoot_exp p hp.ne_zero
    simp only [Int.cast_one, one_mul]
    rw [Fin.sum_univ_eq_sum_range]
    exact hζ.geom_sum_eq_zero hp.one_lt
  · rintro ⟨σ, r, _, hcong⟩
    have h0 := hcong ⟨0, hp.pos⟩
    have h1 := hcong ⟨1, hp.one_lt⟩
    simp only at h0 h1
    have hz0 : ((1 : ℤ) : ZMod (p ^ n)) =
        (((r : ℤ) + (0 : ℤ) * (p ^ (n - 1) : ℤ) : ℤ) : ZMod (p ^ n)) :=
      (ZMod.intCast_eq_intCast_iff _ _ _).mpr h0
    have hz1 : ((1 : ℤ) : ZMod (p ^ n)) =
        (((r : ℤ) + (1 : ℤ) * (p ^ (n - 1) : ℤ) : ℤ) : ZMod (p ^ n)) :=
      (ZMod.intCast_eq_intCast_iff _ _ _).mpr h1
    have hp_zero : ((p ^ (n - 1) : ℕ) : ZMod (p ^ n)) = 0 := by
      have heq : (r : ZMod (p ^ n)) + 0 =
          (r : ZMod (p ^ n)) + ((p ^ (n - 1) : ℕ) : ZMod (p ^ n)) := by
        calc (r : ZMod (p ^ n)) + 0
            = (((r : ℤ) + (0 : ℤ) * (p ^ (n - 1) : ℤ) : ℤ) : ZMod (p ^ n)) := by
                push_cast; ring
          _ = ((1 : ℤ) : ZMod (p ^ n)) := hz0.symm
          _ = (((r : ℤ) + (1 : ℤ) * (p ^ (n - 1) : ℤ) : ℤ) : ZMod (p ^ n)) := hz1
          _ = (r : ZMod (p ^ n)) + ((p ^ (n - 1) : ℕ) : ZMod (p ^ n)) := by push_cast; ring
      exact (add_left_cancel heq).symm
    have hdvd : p ^ n ∣ p ^ (n - 1) := (ZMod.natCast_eq_zero_iff (p ^ (n - 1)) (p ^ n)).mp hp_zero
    exact absurd (Nat.le_of_dvd (pow_pos hp.pos (n - 1)) hdvd)
      (Nat.pow_lt_pow_right hp.one_lt (Nat.sub_lt hn Nat.one_pos)).not_ge

/-- Literal `\label{main2}`(2) vacuity (`p-homogenous1105arxiv.tex:380-381`): whenever `(Ω, T)`
tiles `ZMod (p ^ n) × ZMod p` with `Ω.card = p ^ t` and `(prodBranchSet p n p Ω).card = t - 1`,
the literal assumption that no `(p ^ j, b)` with `j ∈ {0, ..., n} \ prodBranchSet` and `b ≠ 0`
lies in `prodZeroSet Ω` is always false. -/
theorem main2_part2_literal_vacuous {p n t : ℕ} [NeZero (p ^ n)] [NeZero p]
    (hp : p.Prime) (hn : 1 ≤ n) (ht1 : 1 ≤ t) (htn : t ≤ n)
    {Ω T : Finset (ZMod (p ^ n) × ZMod p)}
    (hTil : IsTilingPair Ω T) (hcard : Ω.card = p ^ t)
    (hI : (prodBranchSet p n p Ω).card = t - 1) :
    ¬ (∀ j ∈ Finset.range (n + 1) \ prodBranchSet p n p Ω,
      ∀ b : ZMod p, b ≠ 0 → (((p ^ j : ℕ) : ZMod (p ^ n)), b) ∉ prodZeroSet Ω) := by
  intro hnot
  obtain ⟨j, hj⟩ := gammaCandidates_nonempty hp hn hTil hcard ht1 htn hI
  rcases mem_gammaCandidates_iff.mp hj with ⟨hj_le, hj_notI, b, hb, hb_mem⟩
  exact hnot j (Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hj_le), hj_notI⟩)
    b hb hb_mem

/-- Literal `\label{lem4.9}` counterexample (`p-homogenous1105arxiv.tex:1060-1063`): `ceTileOmega`
in `ZMod (2 ^ 3) × ZMod 2` satisfies all hypotheses of `\label{lem4.9}`, yet its literal
congruent slice at `(0, 0)` modulo `2 ^ (3 - 1 - 1)` is `{0, 2}` of cardinality `2`, which cannot
be `2`-homogeneous with branched level set `∅`. -/
theorem lem4_9_literal_counterexample :
    ∃ (p n t : ℕ) (hp : p.Prime) (_ : 1 ≤ n) (_ : 1 ≤ t) (_ : t ≤ n)
      (Ω T : Finset (ZMod (p ^ n) × ZMod p)),
      let _ : NeZero p := ⟨hp.ne_zero⟩
      let _ : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
      IsTilingPair Ω T ∧ Ω.card = p ^ t ∧ (prodBranchSet p n p Ω).card = t - 1 ∧
        gammaOmega p n Ω < n ∧
        ∃ x y, (x, y) ∈ Ω ∧
          ¬ IsPHomogeneousWith p n (congrSliceLiteral p n (gammaOmega p n Ω) Ω x y)
            (((prodBranchSet p n p Ω).filter (· < gammaOmega p n Ω)).image
              fun i ↦ n - 1 - i) := by
  refine ⟨2, 3, 2, Nat.prime_two, by decide, by decide, by decide, ceTileOmega, ceTileT,
    ceTile_isTilingPair, ceTileOmega_card, ?_, ?_, 0, 0, ?_, ?_⟩
  · rw [prodBranchSet_ceTileOmega]
    decide
  · rw [gammaOmega_ceTileOmega]
    decide
  · rw [ceTileOmega_def]
    decide
  · rw [gammaOmega_ceTileOmega, prodBranchSet_ceTileOmega]
    intro hhom
    have hcard := hhom.card Nat.prime_two
    have heq : (congrSliceLiteral 2 3 1 ceTileOmega 0 0).card = 2 := by
      rw [congrSliceLiteral_def, prodSlice_def, ceTileOmega_def]
      decide
    have hemp : (({2} : Finset ℕ).filter (· < 1)).image (fun i ↦ 3 - 1 - i) = ∅ := by decide
    rw [heq, hemp, Finset.card_empty, pow_zero] at hcard
    omega

/-- Literal `\label{main2}`(3) slice counterexample (`p-homogenous1105arxiv.tex:386-387`): for
`ceTileOmega` (`j₀ = 1 < 3`), there is no common branched level set `I` for the literal
congruent slices `congrSliceLiteral 2 3 1 ceTileOmega x y` across `(x, y) ∈ ceTileOmega`, since
`(0, 0)` has slice `{0, 2}` of cardinality `2` while `(1, 0)` has slice `{1}` of cardinality `1`.
-/
theorem main2_part3_literal_counterexample_slices :
    ¬ ∃ I : Finset ℕ, ∀ x y, (x, y) ∈ ceTileOmega →
      IsPHomogeneousWith 2 3 (congrSliceLiteral 2 3 1 ceTileOmega x y) I := by
  rintro ⟨I, hI⟩
  have h00 : ((0 : ZMod (2 ^ 3)), (0 : ZMod 2)) ∈ ceTileOmega := by
    rw [ceTileOmega_def]
    decide
  have h10 : ((1 : ZMod (2 ^ 3)), (0 : ZMod 2)) ∈ ceTileOmega := by
    rw [ceTileOmega_def]
    decide
  have hc00 := (hI 0 0 h00).card Nat.prime_two
  have hc10 := (hI 1 0 h10).card Nat.prime_two
  have heq00 : (congrSliceLiteral 2 3 1 ceTileOmega 0 0).card = 2 := by
    rw [congrSliceLiteral_def, prodSlice_def, ceTileOmega_def]
    decide
  have heq10 : (congrSliceLiteral 2 3 1 ceTileOmega 1 0).card = 1 := by
    rw [congrSliceLiteral_def, prodSlice_def, ceTileOmega_def]
    decide
  rw [heq00] at hc00
  rw [heq10] at hc10
  omega

/-- Literal `\label{main2}`(3) tilted-set counterexample (`p-homogenous1105arxiv.tex:382-385`):
`ceDegOmega` tiles `ZMod (2 ^ 2) × ZMod 2` with `ceDegT`, has cardinality `2 ^ 2` and
`prodBranchSet = {1}`, and satisfies the literal hypothesis of `\label{main2}`(3) with
minimal `j₀ = 2 ∈ {0, 1, 2} \ {1}` (witnessed by `b₀ = 1`), yet `tiltedSet 2 2 2 1 ceDegOmega`
has cardinality `2 ≠ 2 ^ 2`. -/
theorem main2_part3_literal_counterexample_tilted :
    IsTilingPair ceDegOmega ceDegT ∧
      ceDegOmega.card = 2 ^ 2 ∧
      prodBranchSet 2 2 2 ceDegOmega = {1} ∧
      gammaOmega 2 2 ceDegOmega = 2 ∧
      (1 : ZMod 2) ≠ 0 ∧
      (((2 ^ 2 : ℕ) : ZMod (2 ^ 2)), (1 : ZMod 2)) ∈ prodZeroSet ceDegOmega ∧
      (∀ j ∈ Finset.range (2 + 1) \ {1},
        (∃ b : ZMod 2, b ≠ 0 ∧ (((2 ^ j : ℕ) : ZMod (2 ^ 2)), b) ∈ prodZeroSet ceDegOmega) →
        2 ≤ j) ∧
      (tiltedSet 2 2 2 1 ceDegOmega).card = 2 ∧
      (tiltedSet 2 2 2 1 ceDegOmega).card ≠ 2 ^ 2 := by
  refine ⟨ceDeg_isTilingPair, ceDegOmega_card, prodBranchSet_ceDegOmega, gammaOmega_ceDegOmega,
    by decide, ?_, ?_, ?_, ?_⟩
  · rw [mem_prodZeroSet_iff_plane_filter Nat.prime_two (by decide), ceDegOmega_def]
    decide
  · intro j hj ⟨b, hb0, hmem⟩
    have hj_mem : j ∈ gammaCandidates 2 2 ceDegOmega := by
      rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_singleton] at hj
      rw [mem_gammaCandidates_iff, prodBranchSet_ceDegOmega, Finset.mem_singleton]
      exact ⟨Nat.lt_succ_iff.mp hj.1, hj.2, b, hb0, hmem⟩
    have hle := gammaOmega_le hj_mem
    rwa [gammaOmega_ceDegOmega] at hle
  · rw [tiltedSet_def, ceDegOmega_def]
    simp only [Finset.image_insert, Finset.image_singleton, tiltMap_apply]
    decide
  · rw [tiltedSet_def, ceDegOmega_def]
    simp only [Finset.image_insert, Finset.image_singleton, tiltMap_apply]
    decide

end LiteralCounterexamples

end Papers.arxiv_2411_02696
