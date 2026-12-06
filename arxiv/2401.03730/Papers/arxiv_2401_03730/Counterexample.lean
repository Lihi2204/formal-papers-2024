module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sara Checcoli, Arno Fehm, "On Widmer’s
   criteria for the Northcott property", arXiv:2401.03730, https://arxiv.org/abs/2401.03730,
   DOI: https://doi.org/10.1090/proc/16926. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_03730.CompositumBound
public import Papers.arxiv_2401_03730.GaloisCriterion
public import Papers.arxiv_2401_03730.PrimeSplittingTower

/-!
# Infinite Galois Extensions with the Northcott Property Resisting Widmer's Criterion

This module completes Section 3 of Sara Checcoli and Arno Fehm, *On Widmer's criteria for the
Northcott property*, `arXiv:2401.03730`, proving Theorem 2 under standard Lean
axioms.

Combining the Checcoli–Fehm prime-splitting tower `cyclicTowerField` (`PrimeSplittingTower`), the
coprime-discriminant compositum upper bound of Proposition 6 (`CompositumBound`), and the Galois
simplification of Widmer's invariant in Corollary 5 (`GaloisCriterion`), we prove that the
infinite abelian Galois compositum $L = \bigsqcup_{i \in \mathbb{N}} F_i \subseteq
\overline{\mathbb{Q}}$ has the Northcott property while satisfying
\[
  \liminf_{K \subseteq M \subset L} \gamma(M / K)
    = \liminf_{K \subseteq M \subset L} \gamma'(M / K) \le 3 < \infty
\]
for every number field $K \subseteq L$.

## Main declarations

- `Papers.arxiv_2401_03730.counterexampleField`: the infinite abelian Galois extension
  $L = \bigsqcup_{i \in \mathbb{N}} F_i$ of $\mathbb{Q}$ inside `AlgebraicClosure ℚ`.
- `Papers.arxiv_2401_03730.hasNorthcottProperty_counterexampleField`,
  `Papers.arxiv_2401_03730.not_finiteDimensional_counterexampleField`: $L / \mathbb{Q}$ is
  infinite-dimensional and satisfies the Northcott property.
- `Papers.arxiv_2401_03730.widmerSubLiminf_counterexampleField_le_three`,
  `Papers.arxiv_2401_03730.widmerLiminf_counterexampleField_eq_widmerSubLiminf`,
  `Papers.arxiv_2401_03730.widmerLiminf_counterexampleField_le_three`,
  `Papers.arxiv_2401_03730.widmerLiminf_counterexampleField_ne_top`: equation `(3.1)`, equality of
  the unrestricted and subfield-restricted cofinite lower limits over every intermediate field
  $K \subseteq L$, and failure of Widmer's condition `(1.1)` for every number field
  $K \subseteq L$.
- `Papers.arxiv_2401_03730.exists_infinite_galois_northcott_not_widmerLiminf`,
  `Papers.arxiv_2401_03730.exists_infinite_galois_northcott_not_liminf_strictSubextension`,
  `Papers.arxiv_2401_03730.exists_infinite_abelian_galois_northcott_widmerLiminf_le_three`:
  Theorem 2.

## Source correspondence

- `main.tex`:
  - Theorem 2 (`\label{main-th}`, lines 122–126) and its proof in Section 3 (lines 305–329),
    including equation `(3.1)` (`\label{eq:leq3}`, line 316) and the Galois equality (line 322).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_03730

open scoped NumberField
open Filter IntermediateField Module NumberField

/-! ### The infinite abelian Galois Northcott field `counterexampleField` -/

/-- The infinite Galois compositum $L = \bigsqcup_{i \in \mathbb{N}} F_i$ inside
`AlgebraicClosure ℚ` constructed from the cyclic prime-degree sequence `cyclicTowerField`. -/
noncomputable def counterexampleField : IntermediateField ℚ (AlgebraicClosure ℚ) :=
  ⨆ i : ℕ, cyclicTowerField i

theorem counterexampleField_def :
    counterexampleField = ⨆ i : ℕ, cyclicTowerField i := by
  rfl

/-- `counterexampleField` is Galois over $\mathbb{Q}$. -/
instance instIsGaloisCounterexampleField : IsGalois ℚ counterexampleField := by
  rw [counterexampleField_def]
  infer_instance

/-- `counterexampleField` is an abelian Galois extension of $\mathbb{Q}$. -/
instance instIsAbelianGaloisCounterexampleField : IsAbelianGalois ℚ counterexampleField := by
  rw [counterexampleField_def]
  have : IsMulCommutative
      (↥(⨆ i : ℕ, cyclicTowerField i) ≃ₐ[ℚ] ↥(⨆ i : ℕ, cyclicTowerField i)) :=
    ⟨⟨mul_comm_aut_iSup_of_isCyclic cyclicTowerField⟩⟩
  exact {}

/-- Over any intermediate field $K \subseteq L$, `counterexampleField` remains an abelian Galois
extension. -/
theorem isAbelianGalois_extendScalars_counterexampleField
    {K : IntermediateField ℚ (AlgebraicClosure ℚ)} (hKL : K ≤ counterexampleField) :
    IsAbelianGalois K ↥(IntermediateField.extendScalars hKL) := by
  let L_K := IntermediateField.extendScalars hKL
  have : IsGalois ℚ ↥L_K := by
    change IsGalois ℚ counterexampleField
    infer_instance
  have : IsScalarTower ℚ K ↥L_K := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  have : IsGalois K ↥L_K := IsGalois.tower_top_of_isGalois ℚ K ↥L_K
  have hcomm : ∀ σ τ : ↥L_K ≃ₐ[K] ↥L_K, σ * τ = τ * σ := by
    intro σ τ
    ext x
    let σ' : counterexampleField ≃ₐ[ℚ] counterexampleField := σ.restrictScalars ℚ
    let τ' : counterexampleField ≃ₐ[ℚ] counterexampleField := τ.restrictScalars ℚ
    have hmul : σ' * τ' = τ' * σ' := IsMulCommutative.is_comm.comm σ' τ'
    exact congrArg (fun f : counterexampleField ≃ₐ[ℚ] counterexampleField ↦ (f x).1) hmul
  have : IsMulCommutative (↥L_K ≃ₐ[K] ↥L_K) := ⟨⟨hcomm⟩⟩
  exact {}

/-- `counterexampleField` is an infinite extension of $\mathbb{Q}$. -/
theorem not_finiteDimensional_counterexampleField :
    ¬ FiniteDimensional ℚ counterexampleField := by
  rw [counterexampleField_def]
  exact not_finiteDimensional_iSup_cyclicTowerField

/-- `counterexampleField` satisfies `Northcott` for the absolute logarithmic Weil height
`NumberField.absLogHeight₁`. -/
theorem northcott_counterexampleField :
    Northcott (absLogHeight₁ (K := counterexampleField)) := by
  rw [counterexampleField_def]
  exact northcott_iSup_cyclicTowerField

/-- `counterexampleField` has the Northcott property. -/
theorem hasNorthcottProperty_counterexampleField :
    HasNorthcottProperty counterexampleField :=
  (hasNorthcottProperty_iff_northcott counterexampleField).mpr northcott_counterexampleField

/-! ### Uniform upper bound $\le 3$ on Widmer's invariants and Proof of Theorem 2 -/

/-- Every finite intermediate extension $K \subseteq M \subseteq L$ inside `counterexampleField`
satisfies $\gamma'(M / K) \le 3$. -/
theorem widmerGammaSub_counterexampleField_le_three
    {K M : IntermediateField ℚ (AlgebraicClosure ℚ)} (hKM : K ≤ M)
    (hML : M ≤ counterexampleField) [FiniteDimensional ℚ M] :
    widmerGammaSub K M ≤ 3 :=
  widmerGammaSub_le_of_forall_le_of_cyclic_coprime cyclicTowerField
    prime_cyclicTowerPrime strictMono_cyclicTowerPrime.injective finrank_cyclicTowerField
    pairwise_isCoprime_discr_cyclicTowerField abs_discr_rpow_le_three_cyclicTowerField
    hKM (counterexampleField_def ▸ hML)

/-- Equation `(3.1)` in the proof of Theorem 2: for every number field
$K \subseteq L$, the restricted cofinite lower limit satisfies
$\liminf_{K \subseteq M \subset L} \gamma'(M / K) \le 3$. -/
theorem widmerSubLiminf_counterexampleField_le_three
    {K : IntermediateField ℚ (AlgebraicClosure ℚ)} (hKL : K ≤ counterexampleField)
    [FiniteDimensional ℚ K] :
    widmerSubLiminf K counterexampleField ≤ ((3 : ℝ) : EReal) :=
  widmerSubLiminf_le_of_forall_le hKL not_finiteDimensional_counterexampleField fun M ↦
    widmerGammaSub_counterexampleField_le_three M.le_left M.le_right

/-- Every finite intermediate extension $K \subseteq M \subseteq L$ inside `counterexampleField`
is Galois over $K$, and hence satisfies $\gamma(M / K) = \gamma'(M / K)$ by Corollary 5. -/
theorem widmerGamma_counterexampleField_eq_widmerGammaSub
    {K M : IntermediateField ℚ (AlgebraicClosure ℚ)} (hKM : K ≤ M)
    (hML : M ≤ counterexampleField) [FiniteDimensional ℚ M] :
    widmerGamma K M = widmerGammaSub K M := by
  have : IsGalois K ↥(IntermediateField.extendScalars hKM) :=
    isGalois_extendScalars_of_le_iSup_of_isCyclic cyclicTowerField hKM
      (counterexampleField_def ▸ hML)
  exact (widmerGammaSub_eq_widmerGamma hKM).symm

/-- For every intermediate field $K$, Widmer's cofinite lower limit on `counterexampleField`
coincides with its subfield-restricted counterpart:
$\liminf_{K \subseteq M \subset L} \gamma(M / K) =
\liminf_{K \subseteq M \subset L} \gamma'(M / K)$. -/
theorem widmerLiminf_counterexampleField_eq_widmerSubLiminf
    (K : IntermediateField ℚ (AlgebraicClosure ℚ)) :
    widmerLiminf K counterexampleField = widmerSubLiminf K counterexampleField :=
  widmerLiminf_eq_widmerSubLiminf_of_isAbelianGalois K counterexampleField

/-- For every number field $K \subseteq L$, Widmer's cofinite lower limit on `counterexampleField`
satisfies $\liminf_{K \subseteq M \subset L} \gamma(M / K) \le 3$. -/
theorem widmerLiminf_counterexampleField_le_three
    {K : IntermediateField ℚ (AlgebraicClosure ℚ)} (hKL : K ≤ counterexampleField)
    [FiniteDimensional ℚ K] :
    widmerLiminf K counterexampleField ≤ ((3 : ℝ) : EReal) := by
  rw [widmerLiminf_counterexampleField_eq_widmerSubLiminf]
  exact widmerSubLiminf_counterexampleField_le_three hKL

/-- For every number field $K \subseteq L$, Widmer's cofinite lower limit on `counterexampleField`
is strictly less than $\infty$. -/
theorem widmerLiminf_counterexampleField_lt_top
    {K : IntermediateField ℚ (AlgebraicClosure ℚ)} (hKL : K ≤ counterexampleField)
    [FiniteDimensional ℚ K] :
    widmerLiminf K counterexampleField < ⊤ :=
  (widmerLiminf_counterexampleField_le_three hKL).trans_lt (EReal.coe_lt_top 3)

/-- For every number field $K \subseteq L$, `counterexampleField` does not satisfy condition
`(1.1)` of Widmer's criterion (`widmerLiminf K L ≠ ⊤`). -/
theorem widmerLiminf_counterexampleField_ne_top
    {K : IntermediateField ℚ (AlgebraicClosure ℚ)} (hKL : K ≤ counterexampleField)
    [FiniteDimensional ℚ K] :
    widmerLiminf K counterexampleField ≠ ⊤ :=
  (widmerLiminf_counterexampleField_lt_top hKL).ne

/-- Strict-subextension formulation of `widmerLiminf_counterexampleField_ne_top` indexed over
proper number-field subextensions $K \subseteq M \subsetneq L$. -/
theorem liminf_strictSubextension_counterexampleField_ne_top
    {K : IntermediateField ℚ (AlgebraicClosure ℚ)} (hKL : K ≤ counterexampleField)
    [FiniteDimensional ℚ K] :
    Filter.liminf
      (fun M : {M : IntermediateField ℚ (AlgebraicClosure ℚ) //
          K ≤ M ∧ M < counterexampleField ∧ FiniteDimensional ℚ M} ↦
        (widmerGamma K M.1 : EReal))
      Filter.cofinite ≠ ⊤ := by
  rw [← widmerLiminf_eq_liminf_strictSubextension K counterexampleField
    not_finiteDimensional_counterexampleField]
  exact widmerLiminf_counterexampleField_ne_top hKL

/-- **Theorem 2**: There exists an infinite Galois extension
$L / \mathbb{Q}$ (inside $\overline{\mathbb{Q}}$) with the Northcott property that does not
satisfy condition `(1.1)` of Theorem 1 for any number field
$K \subseteq L$. -/
theorem exists_infinite_galois_northcott_not_widmerLiminf :
    ∃ L : IntermediateField ℚ (AlgebraicClosure ℚ),
      IsGalois ℚ L ∧
      ¬ FiniteDimensional ℚ L ∧
      HasNorthcottProperty L ∧
      ∀ K : IntermediateField ℚ (AlgebraicClosure ℚ),
        K ≤ L → FiniteDimensional ℚ K → widmerLiminf K L ≠ ⊤ :=
  ⟨counterexampleField, inferInstance, not_finiteDimensional_counterexampleField,
    hasNorthcottProperty_counterexampleField, fun _ hKL _ ↦
      widmerLiminf_counterexampleField_ne_top hKL⟩

/-- Formulation of Theorem 2 phrased directly with the cofinite lower limit
over strict number-field subextensions $K \subseteq M \subsetneq L$. -/
theorem exists_infinite_galois_northcott_not_liminf_strictSubextension :
    ∃ L : IntermediateField ℚ (AlgebraicClosure ℚ),
      IsGalois ℚ L ∧
      ¬ FiniteDimensional ℚ L ∧
      HasNorthcottProperty L ∧
      ∀ K : IntermediateField ℚ (AlgebraicClosure ℚ),
        K ≤ L → FiniteDimensional ℚ K →
          Filter.liminf
            (fun M : {M : IntermediateField ℚ (AlgebraicClosure ℚ) //
                K ≤ M ∧ M < L ∧ FiniteDimensional ℚ M} ↦
              (widmerGamma K M.1 : EReal))
            Filter.cofinite ≠ ⊤ :=
  ⟨counterexampleField, inferInstance, not_finiteDimensional_counterexampleField,
    hasNorthcottProperty_counterexampleField, fun _ hKL _ ↦
      liminf_strictSubextension_counterexampleField_ne_top hKL⟩

/-- Strengthened Theorem 2 recording abelianity of $\mathrm{Gal}(L / \mathbb{Q})$, equivalence
with `Northcott`, and the explicit uniform bound $\liminf_{K \subseteq M \subset L} \gamma(M / K)
\le 3$ over every number field $K \subseteq L$. -/
theorem exists_infinite_abelian_galois_northcott_widmerLiminf_le_three :
    ∃ L : IntermediateField ℚ (AlgebraicClosure ℚ),
      IsAbelianGalois ℚ L ∧
      ¬ FiniteDimensional ℚ L ∧
      Northcott (absLogHeight₁ (K := L)) ∧
      HasNorthcottProperty L ∧
      ∀ K : IntermediateField ℚ (AlgebraicClosure ℚ),
        K ≤ L → FiniteDimensional ℚ K → widmerLiminf K L ≤ ((3 : ℝ) : EReal) :=
  ⟨counterexampleField, inferInstance, not_finiteDimensional_counterexampleField,
    northcott_counterexampleField, hasNorthcottProperty_counterexampleField,
    fun _ hKL _ ↦ widmerLiminf_counterexampleField_le_three hKL⟩

end Papers.arxiv_2401_03730
