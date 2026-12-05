module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: LeRoy B. Beasley, "Graph Cordiality --
   Extremes and Preservers", arXiv:2408.13853, https://arxiv.org/abs/2408.13853. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2408_13853/README.md.
-/

public import Papers.arxiv_2408_13853.LinearOperators
public import Papers.arxiv_2408_13853.Preservers

/-!
# Main Linear Preserver Classification (Theorem 4.1)

Combines the bijectivity theorems of `LinearOperators.lean` with the $2$-star and vertex
permutation results of `Preservers.lean` to establish Theorem 4.1(a), (b), and (c) of LeRoy B.
Beasley, *Graph Cordiality -- Extremes and Preservers* (`arXiv:2408.13853`, Section 4), together
with the `Fin 4` counterexample to Part (a) (`octahedronSwitch`), the remark that nonsingularity
need not imply bijectivity, and intended-domain joint non-vacuity checks under standard Lean axioms.

## Main declarations

- `stronglyPreserves_addCordialSet_iff_isVertexPermutation` (Theorem 4.1(a), repaired for `n ≥ 5`)
- `stronglyPreserves_prodCordialSet_iff_isVertexPermutation` (Theorem 4.1(b), `n ≥ 5`)
- `stronglyPreserves_twoThreeOrientableSet_iff_isVertexPermutation` (Theorem 4.1(c), `n ≥ 6`)
- `exists_stronglyPreserves_addCordialSet_fin4_not_isVertexPermutation` (Erratum 5 summary)
- `exists_isNonsingular_not_bijective_fin3` (Section 4 remark on nonsingularity vs invertibility)
- `exists_nontrivial_stronglyPreserves_all_fin6` (joint intended-domain non-vacuity witness)
-/

public section

namespace Papers.arxiv_2408_13853

open Function

variable {V : Type*}

/-- Unlike linear maps on vector spaces over fields, a nonsingular Boolean linear operator on
`SimpleGraph V` need not be bijective (even on `Fin 3`). -/
theorem exists_isNonsingular_not_bijective_fin3 :
    ∃ T : LinearOp (Fin 3), IsNonsingular T ∧ ¬ Bijective T := by
  classical
  let T : LinearOp (Fin 3) :=
    { toFun := fun G ↦ if G = ⊥ then ⊥ else ⊤
      map_sup' := fun G H ↦ by
        by_cases hG : G = ⊥ <;> by_cases hH : H = ⊥ <;> simp [hG, hH]
      map_bot' := by simp }
  refine ⟨T, ?_, ?_⟩
  · rw [isNonsingular_iff]
    intro G hTG
    by_contra hne
    simp [T, hne] at hTG
  · intro hbij
    let E₁ : SimpleGraph (Fin 3) := SimpleGraph.fromEdgeSet {s(0, 1)}
    let E₂ : SimpleGraph (Fin 3) := SimpleGraph.fromEdgeSet {s(0, 2)}
    have hE₁ : E₁ ≠ ⊥ := fun hbot ↦ by
      have hadj : E₁.Adj 0 1 := by simp [E₁]
      rw [hbot] at hadj
      exact hadj
    have hE₂ : E₂ ≠ ⊥ := fun hbot ↦ by
      have hadj : E₂.Adj 0 2 := by simp [E₂]
      rw [hbot] at hadj
      exact hadj
    have heq : T E₁ = T E₂ := by simp [T, hE₁, hE₂]
    have hE : E₁ = E₂ := hbij.injective heq
    have hadj : E₁.Adj 0 1 := by simp [E₁]
    rw [hE] at hadj
    have hbad : ¬ E₂.Adj 0 1 := by decide
    exact hbad hadj

/-- For `5 ≤ Fintype.card V`, a linear operator `T : LinearOp V` strongly preserves
`(ZMod 2, +)`-cordial graphs if and only if `T` is a vertex permutation. (At `n = 4`,
`octahedronSwitch` is a counterexample.) -/
theorem stronglyPreserves_addCordialSet_iff_isVertexPermutation [Fintype V]
    (hn : 5 ≤ Fintype.card V) (T : LinearOp V) :
    StronglyPreserves T (addCordialSet V) ↔ IsVertexPermutation T := by
  constructor
  · intro hsp
    have hbij : Bijective T := LinearOp.bijective_of_stronglyPreserves_addCordialSet (by omega) hsp
    exact isVertexPermutation_of_bijective_addCordialSet hn hbij hsp
  · exact IsVertexPermutation.stronglyPreserves_addCordialSet

/-- For `5 ≤ Fintype.card V`, a linear operator `T : LinearOp V` strongly preserves
`(ZMod 2, ×)`-cordial graphs if and only if `T` is a vertex permutation. -/
theorem stronglyPreserves_prodCordialSet_iff_isVertexPermutation [Fintype V]
    (hn : 5 ≤ Fintype.card V) (T : LinearOp V) :
    StronglyPreserves T (prodCordialSet V) ↔ IsVertexPermutation T := by
  constructor
  · intro hsp
    have hbij : Bijective T := LinearOp.bijective_of_stronglyPreserves_prodCordialSet (by omega) hsp
    exact isVertexPermutation_of_bijective_prodCordialSet hn hbij hsp
  · exact IsVertexPermutation.stronglyPreserves_prodCordialSet

/-- For `6 ≤ Fintype.card V`, a linear operator `T : LinearOp V` strongly preserves
`(2,3)`-orientable graphs if and only if `T` is a vertex permutation. -/
theorem stronglyPreserves_twoThreeOrientableSet_iff_isVertexPermutation [Fintype V]
    (hn : 6 ≤ Fintype.card V) (T : LinearOp V) :
    StronglyPreserves T (twoThreeOrientableSet V) ↔ IsVertexPermutation T := by
  constructor
  · intro hsp
    have hbij : Bijective T := LinearOp.bijective_of_stronglyPreserves_twoThreeOrientableSet hn hsp
    exact isVertexPermutation_of_bijective_twoThreeOrientableSet hn hbij hsp
  · exact IsVertexPermutation.stronglyPreserves_twoThreeOrientableSet

/-- `octahedronSwitch` is a bijective linear operator on `Fin 4` that preserves `2`-stars and
strongly preserves both `addCordialSet (Fin 4)` and `prodCordialSet (Fin 4)`, yet is not a
vertex permutation. -/
theorem exists_stronglyPreserves_addCordialSet_fin4_not_isVertexPermutation :
    ∃ T : LinearOp (Fin 4), Bijective T ∧ StronglyPreserves T (addCordialSet (Fin 4)) ∧
      StronglyPreserves T (prodCordialSet (Fin 4)) ∧ (∀ G, IsTwoStar G → IsTwoStar (T G)) ∧
      ¬ IsVertexPermutation T :=
  ⟨octahedronSwitch, bijective_octahedronSwitch, stronglyPreserves_addCordialSet_octahedronSwitch,
    stronglyPreserves_prodCordialSet_octahedronSwitch, isTwoStar_octahedronSwitch,
    not_isVertexPermutation_octahedronSwitch⟩

/-- Joint intended-domain non-vacuity witness on `Fin 6`: a non-identity linear operator
simultaneously strongly preserving `addCordialSet`, `prodCordialSet`, and
`twoThreeOrientableSet`. -/
theorem exists_nontrivial_stronglyPreserves_all_fin6 :
    ∃ T : LinearOp (Fin 6), T ≠ SupBotHom.id _ ∧
      StronglyPreserves T (addCordialSet (Fin 6)) ∧
      StronglyPreserves T (prodCordialSet (Fin 6)) ∧
      StronglyPreserves T (twoThreeOrientableSet (Fin 6)) ∧
      IsVertexPermutation T := by
  obtain ⟨T, hne, _, hvp, h23⟩ := exists_nontrivial_preserver_fin6
  exact ⟨T, hne, (stronglyPreserves_addCordialSet_iff_isVertexPermutation (by decide) T).mpr hvp,
    (stronglyPreserves_prodCordialSet_iff_isVertexPermutation (by decide) T).mpr hvp,
    h23, hvp⟩

end Papers.arxiv_2408_13853
