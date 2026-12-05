module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John M. Campbell, "A Schur-Weyl duality
   analogue based on a commutative bilinear operation", arXiv:2406.02478v1,
   https://arxiv.org/abs/2406.02478v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_02478.ComponentMatrices
public import Papers.arxiv_2406_02478.DiagramOrbits
public import Papers.arxiv_2406_02478.DimensionFormula
public import Papers.arxiv_2406_02478.MatchingFormula
public import Papers.arxiv_2406_02478.Partitions
public import Papers.arxiv_2406_02478.SymmetricTensorCentralizer

/-!
# Benchmark Examples and Additional Counterexample Corollaries

This module collects the remaining explicit benchmark evaluations from John M. Campbell's preprint
*"A Schur--Weyl duality analogue based on a commutative bilinear operation"*
(`arXiv:2406.02478`, `CommutativeTensorV91.tex`):

1. `exampleK2N4_endMatrix_elemUnit_p21_p11`: the `k = 2, n = 4` matrix entry evaluation for the
   matrix unit `E^{(2,1)}_{(1,1)}` (`CommutativeTensorV91.tex`, lines 360--373).
2. `exampleK2N4Rep9Basis`: explicit 9-element orbit-sum basis of
   `End_{S_4}(Sym[ℂ]^2 (Fin 4 → ℂ))` indexed by `rep9OrbitClass`
   (`CommutativeTensorV91.tex`, lines 549--567).
3. `exampleK5_pairSim_ten` and `exampleK5_orbitSum_eq_ten`: for `k = 5, n = 10`, the
   relabeling-equivalent partitions `exampleK5First` and `exampleK5Second` induce
   `pairSim`-equivalent row-partition pairs and equal orbit sums
   (`CommutativeTensorV91.tex`, lines 763--775).
4. `missingSetPartitionK3A_not_lozenge_K3B` and `campbell_formula_counterexample_k4`:
   distinctness of the two omitted `k = 3` diagram classes and the `k = 4, n = 8`
   matching-formula counterexample (`109 ≠ 94`).

## Source correspondence

* `CommutativeTensorV91.tex`, lines 360--373 (Example 1): `exampleK2N4_endMatrix_elemUnit_p21_p11`.
* `CommutativeTensorV91.tex`, lines 549--567 (Example 3, `\label{dimension9example}`):
  `exampleK2N4Rep9Basis`, `exampleK2N4Rep9Basis_apply`.
* `CommutativeTensorV91.tex`, lines 763--775 (Example 7): `exampleK5_pairSim_ten`,
  `exampleK5_orbitSum_eq_ten`.
* `CommutativeTensorV91.tex`, lines 886--894, 940--1395 (`\label{dimensiontheorem}`, Example 8,
  `\eqref{notoeis}`): `missingSetPartitionK3A_not_lozenge_K3B`,
  `campbell_formula_counterexample_k4`.
-/

@[expose] public section

namespace Papers.arxiv_2406_02478

/-- Explicit matrix entry check for `E^{(2,1)}_{(1,1)}` when `k = 2, n = 4`: its `((2, 1),
(1, 1))`-entry is `1` and all other entries vanish. -/
theorem exampleK2N4_endMatrix_elemUnit_p21_p11 (gam nu : BoundedPartition 2 4) :
    endMatrix (Pi.basisFun ℂ (Fin 4)) 2 (elemUnit (Pi.basisFun ℂ (Fin 4)) 2 p21 p11) gam nu =
      if nu = p21 ∧ gam = p11 then 1 else 0 :=
  endMatrix_elemUnit (Pi.basisFun ℂ (Fin 4)) 2 p21 p11 gam nu

/-- Explicit 9-element orbit-sum basis of `End_{S_4}(Sym[ℂ]^2 (Fin 4 → ℂ))` indexed by the
representatives `rep9OrbitClass`. -/
noncomputable def exampleK2N4Rep9Basis :
    Module.Basis (Fin 9) ℂ (centralizerAlg (Pi.basisFun ℂ (Fin 4)) 2) :=
  (orbitBasis (Pi.basisFun ℂ (Fin 4)) 2).reindex
    (Equiv.ofBijective rep9OrbitClass rep9OrbitClass_bijective).symm

/-- Evaluation of `exampleK2N4Rep9Basis` at `r : Fin 9` gives `orbitBasisFun` at
`rep9OrbitClass r`. -/
@[simp]
theorem exampleK2N4Rep9Basis_apply (r : Fin 9) :
    exampleK2N4Rep9Basis r = orbitBasisFun (Pi.basisFun ℂ (Fin 4)) 2 (rep9OrbitClass r) := by
  simp [exampleK2N4Rep9Basis]

/-- For `k = 5, n = 10`, `exampleK5First \wasylozenge exampleK5Second` induces a `pairSim`-
equivalence between their upper/lower row-partition pairs `(λ(S), μ(S)) ∼ (λ(T), μ(T))`. -/
theorem exampleK5_pairSim_ten :
    pairSim 5 10
      (upperBoundedPartition (by decide) exampleK5First,
        lowerBoundedPartition (by decide) exampleK5First)
      (upperBoundedPartition (by decide) exampleK5Second,
        lowerBoundedPartition (by decide) exampleK5Second) := by
  rw [pairSim_iff_orbitMultisetPos_eq, orbitMultisetPos_upper_lower, orbitMultisetPos_upper_lower]
  exact (lozengeRel_iff_blockTypeMultiset_eq exampleK5First exampleK5Second).1 exampleK5_lozenge

/-- For `k = 5, n = 10` (`V = Fin 10 → ℂ`), the orbit-sum basis elements corresponding to
`exampleK5First` and `exampleK5Second` coincide (`T^{λ(S)}_{μ(S)} = T^{λ(T)}_{μ(T)}`). -/
theorem exampleK5_orbitSum_eq_ten :
    let v := Pi.basisFun ℂ (Fin 10)
    orbitSum v 5
        (upperBoundedPartition (by decide) exampleK5First)
        (lowerBoundedPartition (by decide) exampleK5First) =
      orbitSum v 5
        (upperBoundedPartition (by decide) exampleK5Second)
        (lowerBoundedPartition (by decide) exampleK5Second) :=
  orbitSum_eq_of_pairSim (Pi.basisFun ℂ (Fin 10)) 5 exampleK5_pairSim_ten

/-- The two `k = 3` set partitions `missingSetPartitionK3A` and `missingSetPartitionK3B` belong to
distinct `\wasylozenge`-orbits. -/
theorem missingSetPartitionK3A_not_lozenge_K3B :
    ¬ LozengeRel 3 missingSetPartitionK3A missingSetPartitionK3B := by
  rw [lozengeRel_iff_blockTypeMultiset_eq, blockTypeMultiset_missingSetPartitionK3A,
    blockTypeMultiset_missingSetPartitionK3B]
  decide

/-- Counterexample refuting Campbell's matching formula at `k = 4, n = 8` (`0 < 4`, `2 * 4 ≤ 8`):
`Module.finrank ℂ (centralizerAlg (Pi.basisFun ℂ (Fin 8)) 4) = 109` whereas
`campbellFormula 4 = 94`. -/
theorem campbell_formula_counterexample_k4 :
    let v := Pi.basisFun ℂ (Fin 8)
    0 < (4 : ℕ) ∧ 2 * 4 ≤ 8 ∧ Module.finrank ℂ (centralizerAlg v 4) = 109 ∧
      campbellFormula 4 = 94 ∧ Module.finrank ℂ (centralizerAlg v 4) ≠ campbellFormula 4 := by
  intro v
  have hfin : Module.finrank ℂ (centralizerAlg v 4) = 109 :=
    finrank_centralizerAlg_k4 v (by decide)
  exact ⟨by decide, by decide, hfin, campbellFormula_four,
    by rw [hfin, campbellFormula_four]; decide⟩

end Papers.arxiv_2406_02478
