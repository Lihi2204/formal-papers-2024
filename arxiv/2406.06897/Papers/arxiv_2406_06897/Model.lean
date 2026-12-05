module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrus Giraldo, Deok-Sun Lee, "Bifurcations
   and multistability in empirical mutualistic networks", arXiv:2406.06897 (v1),
   https://arxiv.org/abs/2406.06897v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Flow.LotkaVolterra.Basic
public import PaperLib.Dynamics.Flow.LotkaVolterra.GohLyapunov

import Mathlib.Algebra.Order.Star.Real
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Topology.Instances.Matrix

/-!
# Bipartite Competitive–Mutualistic Lotka–Volterra Network Model

Formalization of the plant–pollinator competitive–mutualistic Lotka–Volterra network model of
Giraldo and Lee (`arXiv:2406.06897v1`, Sections II–III and Appendix A) under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Bipartite network model**: `0`/`1` mutualism adjacency predicate `IsMutualismAdjacency`,
   intragroup all-ones matrix `groupAllOnesBlock`, bipartite mutualism adjacency matrix
   `mutualismBlock`, interaction matrix
   `bipartiteInteractionMatrix A c m = -(1 - c) I - c J + m A_bipartite`, uniform self-growth
   rate `uniformGrowth`, and the smooth vector field `lvNetField`.
2. **Self-growth and time rescaling**: exact `α`-rescaling of `α = 1` solutions to arbitrary `α`
   (`hasDerivWithinAt_lvNetField_comp_smul`) and inverse rescaling for `α ≠ 0`
   (`hasDerivWithinAt_lvNetField_rescaled_inv`), together with a counterexample showing the
   Section II rescaling factor must be `α⁻¹` rather than `α`.
3. **Coordinate-face equilibria and singular dichotomy**: surviving-species submatrix
   `survivingMatrix B J`, coordinate-face equilibrium `faceEquilibrium B J`, existence and
   uniqueness when `survivingMatrix B J` is invertible, and the zero-or-infinitely-many
   equilibria dichotomy when `survivingMatrix B J` is singular.
4. **Goh global attractivity, small-mutualism persistence, and multistability exclusion**:
   negative definiteness and global attractivity of `noMutualismInteriorEq np na c` for `m = 0`
   and `0 ≤ c < 1`, open persistence of global attractivity of the positive equilibrium for
   `|m| < m₀`, and exclusion of any other Lyapunov-stable feasible point whenever a globally
   attracting trajectory limit exists on the positive orthant.

## Main declarations

* `IsMutualismAdjacency`, `groupAllOnesBlock`, `mutualismBlock`, `bipartiteInteractionMatrix`,
  `bipartiteInteractionMatrix_zero_zero`, `uniformGrowth`, `lvNetField`,
  `lvNetField_zero_zero_apply`.
* `hasDerivWithinAt_lvNetField_comp_smul`, `hasDerivWithinAt_lvNetField_rescaled_inv`,
  `hasDerivWithinAt_lvNetField_rescaled_inv_Ici`, `sec2_rescaling_erratum_counterexample`.
* `survivingMatrix`, `faceEquilibrium`, `one_add_mulVec_faceEquilibrium_eq_zero_of_notMem`,
  `isLotkaVolterraEquilibrium_faceEquilibrium_of_isUnit`, `eq_faceEquilibrium_of_isUnit`,
  `det_lvNetJacobian_faceEquilibrium`, `singular_survivingMatrix_zero_or_infinite_roots`,
  `singular_survivingMatrix_exact_extinct_zero_or_infinite`.
* `noMutualismInteriorEq`, `posDef_neg_bipartiteInteractionMatrix_zero_m`,
  `globalAttr_of_zero_mutualism`, `not_isLyapunovStable_of_ne_of_globalAttr`,
  `globalAttr_and_no_multistability_of_neg_posDef_of_pos`,
  `exists_pos_small_mutualism_globalAttr`,
  `exists_pos_small_mutualism_no_other_lyapunovStable`.

## Source correspondence

- Source: `arXiv:2406.06897v1` (`GL_LVNetworks.tex`), Sections II–III, V, and Appendix A:
  - `\label{eq:LVNet}`, species independence at `c = m = 0` (line 156):
    `IsMutualismAdjacency`, `groupAllOnesBlock`, `mutualismBlock`, `bipartiteInteractionMatrix`,
    `bipartiteInteractionMatrix_zero_zero`, `uniformGrowth`, `lvNetField`,
    `lvNetField_zero_zero_apply`.
  - Section II rescaling (line 156): `hasDerivWithinAt_lvNetField_comp_smul`,
    `hasDerivWithinAt_lvNetField_rescaled_inv`.
  - `\label{eq:LVNetZeros}`, singular exact-extinct
    dichotomy (lines 207–208): `survivingMatrix`, `faceEquilibrium`,
    `isLotkaVolterraEquilibrium_faceEquilibrium_of_isUnit`, `eq_faceEquilibrium_of_isUnit`,
    `det_lvNetJacobian_faceEquilibrium`, `singular_survivingMatrix_zero_or_infinite_roots`,
    `singular_survivingMatrix_exact_extinct_zero_or_infinite`.
  - `\label{app:Goh}`, small-`m` persistence (line 210), and negative
    definite coexistence region without multistability (line 381):
    `noMutualismInteriorEq`, `posDef_neg_bipartiteInteractionMatrix_zero_m`,
    `globalAttr_of_zero_mutualism`, `not_isLyapunovStable_of_ne_of_globalAttr`,
    `globalAttr_and_no_multistability_of_neg_posDef_of_pos`,
    `exists_pos_small_mutualism_globalAttr`,
    `exists_pos_small_mutualism_no_other_lyapunovStable`.

## Formalization Notes

- Section II of `arXiv:2406.06897v1` (`GL_LVNetworks.tex`, line 156) writes that if
  `x(t)` solves the system for growth rate `α`, then `α • x (α * t)` solves the system with
  growth rate `1`. In fact, `α • x (α * t)` maps a solution for growth rate `1` to a solution for
  `α` (`hasDerivWithinAt_lvNetField_comp_smul`), whereas for `α ≠ 0` the inverse rescaling
  `α⁻¹ • x (α⁻¹ * t)` maps a solution for `α` to a solution for `1`
  (`hasDerivWithinAt_lvNetField_rescaled_inv`). See `sec2_rescaling_erratum_counterexample`.
-/

@[expose] public section

open Filter Matrix PaperLib Set
open scoped Topology

namespace Papers.arxiv_2406_06897

/-! ### 1. Bipartite Network Model -/

section BipartiteModel

/-- A `np × na` matrix `A` is a **mutualism adjacency matrix** if every entry is `0` or `1`,
encoding whether plant species `i` and animal species `j` share a mutualistic link. -/
def IsMutualismAdjacency {np na : ℕ} (A : Matrix (Fin np) (Fin na) ℝ) : Prop :=
  ∀ i j, A i j = 0 ∨ A i j = 1

/-- Definitional unfolding of `IsMutualismAdjacency`. -/
theorem isMutualismAdjacency_def {np na : ℕ} (A : Matrix (Fin np) (Fin na) ℝ) :
    IsMutualismAdjacency A = (∀ i j, A i j = 0 ∨ A i j = 1) := rfl

/-- Equational characterization of `IsMutualismAdjacency`. -/
@[simp, grind =]
theorem isMutualismAdjacency_iff {np na : ℕ} {A : Matrix (Fin np) (Fin na) ℝ} :
    IsMutualismAdjacency A ↔ ∀ i j, A i j = 0 ∨ A i j = 1 := Iff.rfl

/-- Every entry of a mutualism adjacency matrix is nonnegative. -/
theorem IsMutualismAdjacency.nonneg {np na : ℕ} {A : Matrix (Fin np) (Fin na) ℝ}
    (hA : IsMutualismAdjacency A) (i : Fin np) (j : Fin na) : 0 ≤ A i j := by
  rcases hA i j with h0 | h1
  · rw [h0]
  · rw [h1]; exact zero_le_one

/-- The block-diagonal all-ones intragroup competition matrix on `Fin np ⊕ Fin na`. -/
def groupAllOnesBlock (np na : ℕ) : Matrix (Fin np ⊕ Fin na) (Fin np ⊕ Fin na) ℝ :=
  Matrix.fromBlocks (Matrix.of fun _ _ ↦ 1) 0 0 (Matrix.of fun _ _ ↦ 1)

/-- Definitional unfolding of `groupAllOnesBlock`. -/
theorem groupAllOnesBlock_def (np na : ℕ) :
    groupAllOnesBlock np na =
      Matrix.fromBlocks (Matrix.of fun _ _ ↦ 1) 0 0 (Matrix.of fun _ _ ↦ 1) := rfl

/-- Plant–plant entry of `groupAllOnesBlock`. -/
@[simp, grind =]
theorem groupAllOnesBlock_inl_inl (np na : ℕ) (i j : Fin np) :
    groupAllOnesBlock np na (Sum.inl i) (Sum.inl j) = 1 := rfl

/-- Animal–animal entry of `groupAllOnesBlock`. -/
@[simp, grind =]
theorem groupAllOnesBlock_inr_inr (np na : ℕ) (i j : Fin na) :
    groupAllOnesBlock np na (Sum.inr i) (Sum.inr j) = 1 := rfl

/-- Plant–animal entry of `groupAllOnesBlock`. -/
@[simp, grind =]
theorem groupAllOnesBlock_inl_inr (np na : ℕ) (i : Fin np) (j : Fin na) :
    groupAllOnesBlock np na (Sum.inl i) (Sum.inr j) = 0 := rfl

/-- Animal–plant entry of `groupAllOnesBlock`. -/
@[simp, grind =]
theorem groupAllOnesBlock_inr_inl (np na : ℕ) (i : Fin na) (j : Fin np) :
    groupAllOnesBlock np na (Sum.inr i) (Sum.inl j) = 0 := rfl

/-- `groupAllOnesBlock np na` is symmetric. -/
theorem isSymm_groupAllOnesBlock (np na : ℕ) : (groupAllOnesBlock np na).IsSymm := by
  rw [Matrix.IsSymm]; ext (i | i) (j | j) <;> simp

/-- The symmetric bipartite off-diagonal block matrix `fromBlocks 0 A Aᵀ 0` generated by
`A : Matrix (Fin np) (Fin na) ℝ`. -/
def mutualismBlock {np na : ℕ} (A : Matrix (Fin np) (Fin na) ℝ) :
    Matrix (Fin np ⊕ Fin na) (Fin np ⊕ Fin na) ℝ :=
  Matrix.fromBlocks 0 A Aᵀ 0

/-- Definitional unfolding of `mutualismBlock`. -/
theorem mutualismBlock_def {np na : ℕ} (A : Matrix (Fin np) (Fin na) ℝ) :
    mutualismBlock A = Matrix.fromBlocks 0 A Aᵀ 0 := rfl

/-- Plant–plant entry of `mutualismBlock`. -/
@[simp, grind =]
theorem mutualismBlock_inl_inl {np na : ℕ} (A : Matrix (Fin np) (Fin na) ℝ) (i j : Fin np) :
    mutualismBlock A (Sum.inl i) (Sum.inl j) = 0 := rfl

/-- Animal–animal entry of `mutualismBlock`. -/
@[simp, grind =]
theorem mutualismBlock_inr_inr {np na : ℕ} (A : Matrix (Fin np) (Fin na) ℝ) (i j : Fin na) :
    mutualismBlock A (Sum.inr i) (Sum.inr j) = 0 := rfl

/-- Plant–animal entry of `mutualismBlock`. -/
@[simp, grind =]
theorem mutualismBlock_inl_inr {np na : ℕ} (A : Matrix (Fin np) (Fin na) ℝ) (i : Fin np)
    (j : Fin na) : mutualismBlock A (Sum.inl i) (Sum.inr j) = A i j := rfl

/-- Animal–plant entry of `mutualismBlock`. -/
@[simp, grind =]
theorem mutualismBlock_inr_inl {np na : ℕ} (A : Matrix (Fin np) (Fin na) ℝ) (i : Fin na)
    (j : Fin np) : mutualismBlock A (Sum.inr i) (Sum.inl j) = A j i := rfl

/-- `mutualismBlock A` is symmetric for any matrix `A`. -/
theorem isSymm_mutualismBlock {np na : ℕ} (A : Matrix (Fin np) (Fin na) ℝ) :
    (mutualismBlock A).IsSymm := by
  rw [Matrix.IsSymm]; ext (i | i) (j | j) <;> simp

/-- The bipartite interaction matrix
`-(1 - c) • 1 - c • groupAllOnesBlock np na + m • mutualismBlock A` with uniform intragroup
competition strength `c` and uniform intergroup mutualism strength `m`. -/
def bipartiteInteractionMatrix {np na : ℕ} (A : Matrix (Fin np) (Fin na) ℝ) (c m : ℝ) :
    Matrix (Fin np ⊕ Fin na) (Fin np ⊕ Fin na) ℝ :=
  -(1 - c) • (1 : Matrix (Fin np ⊕ Fin na) (Fin np ⊕ Fin na) ℝ) -
    c • groupAllOnesBlock np na + m • mutualismBlock A

/-- Definitional unfolding of `bipartiteInteractionMatrix`. -/
theorem bipartiteInteractionMatrix_def {np na : ℕ} (A : Matrix (Fin np) (Fin na) ℝ)
    (c m : ℝ) :
    bipartiteInteractionMatrix A c m =
      -(1 - c) • (1 : Matrix (Fin np ⊕ Fin na) (Fin np ⊕ Fin na) ℝ) -
        c • groupAllOnesBlock np na + m • mutualismBlock A := rfl

/-- Every diagonal entry of `bipartiteInteractionMatrix A c m` equals `-1`. -/
@[simp]
theorem bipartiteInteractionMatrix_self {np na : ℕ} (A : Matrix (Fin np) (Fin na) ℝ)
    (c m : ℝ) (i : Fin np ⊕ Fin na) : bipartiteInteractionMatrix A c m i i = -1 := by
  rcases i with i | i <;> simp [bipartiteInteractionMatrix_def]

/-- Distinct plant–plant entries of `bipartiteInteractionMatrix A c m` equal `-c`. -/
@[simp]
theorem bipartiteInteractionMatrix_inl_inl_of_ne {np na : ℕ} (A : Matrix (Fin np) (Fin na) ℝ)
    (c m : ℝ) {i j : Fin np} (hij : i ≠ j) :
    bipartiteInteractionMatrix A c m (Sum.inl i) (Sum.inl j) = -c := by
  simp [bipartiteInteractionMatrix_def, hij]

/-- Distinct animal–animal entries of `bipartiteInteractionMatrix A c m` equal `-c`. -/
@[simp]
theorem bipartiteInteractionMatrix_inr_inr_of_ne {np na : ℕ} (A : Matrix (Fin np) (Fin na) ℝ)
    (c m : ℝ) {i j : Fin na} (hij : i ≠ j) :
    bipartiteInteractionMatrix A c m (Sum.inr i) (Sum.inr j) = -c := by
  simp [bipartiteInteractionMatrix_def, hij]

/-- Plant–animal entries of `bipartiteInteractionMatrix A c m` equal `m * A i j`. -/
@[simp, grind =]
theorem bipartiteInteractionMatrix_inl_inr {np na : ℕ} (A : Matrix (Fin np) (Fin na) ℝ)
    (c m : ℝ) (i : Fin np) (j : Fin na) :
    bipartiteInteractionMatrix A c m (Sum.inl i) (Sum.inr j) = m * A i j := by
  simp [bipartiteInteractionMatrix_def]

/-- Animal–plant entries of `bipartiteInteractionMatrix A c m` equal `m * A j i`. -/
@[simp, grind =]
theorem bipartiteInteractionMatrix_inr_inl {np na : ℕ} (A : Matrix (Fin np) (Fin na) ℝ)
    (c m : ℝ) (i : Fin na) (j : Fin np) :
    bipartiteInteractionMatrix A c m (Sum.inr i) (Sum.inl j) = m * A j i := by
  simp [bipartiteInteractionMatrix_def]

/-- `bipartiteInteractionMatrix A c m` is symmetric for all `A`, `c`, and `m`. -/
theorem isSymm_bipartiteInteractionMatrix {np na : ℕ} (A : Matrix (Fin np) (Fin na) ℝ)
    (c m : ℝ) : (bipartiteInteractionMatrix A c m).IsSymm := by
  rw [Matrix.IsSymm]
  ext (i | i) (j | j)
  · by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  · simp
  · simp
  · by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]

/-- For fixed `A` and `c`, `m ↦ bipartiteInteractionMatrix A c m` is continuous. -/
theorem continuous_bipartiteInteractionMatrix {np na : ℕ} (A : Matrix (Fin np) (Fin na) ℝ)
    (c : ℝ) : Continuous (bipartiteInteractionMatrix A c) := by
  refine continuous_matrix fun i j ↦ ?_
  change Continuous fun m : ℝ ↦
    (-(1 - c) • (1 : Matrix (Fin np ⊕ Fin na) (Fin np ⊕ Fin na) ℝ) -
      c • groupAllOnesBlock np na) i j + m * mutualismBlock A i j
  exact continuous_const.add (continuous_id.mul continuous_const)

/-- Specialization of `bipartiteInteractionMatrix` at `m = 0`. -/
theorem bipartiteInteractionMatrix_zero_m {np na : ℕ} (A : Matrix (Fin np) (Fin na) ℝ) (c : ℝ) :
    bipartiteInteractionMatrix A c 0 =
      -(1 - c) • (1 : Matrix (Fin np ⊕ Fin na) (Fin np ⊕ Fin na) ℝ) -
        c • groupAllOnesBlock np na := by
  simp [bipartiteInteractionMatrix_def]

/-- Without interspecific competition or mutualism (`c = 0`, `m = 0`), the interaction matrix
reduces to `-I`. -/
@[simp]
theorem bipartiteInteractionMatrix_zero_zero {np na : ℕ} (A : Matrix (Fin np) (Fin na) ℝ) :
    bipartiteInteractionMatrix A 0 0 =
      -(1 : Matrix (Fin np ⊕ Fin na) (Fin np ⊕ Fin na) ℝ) := by
  simp [bipartiteInteractionMatrix_def]

/-- The uniform intrinsic growth rate vector `fun _ ↦ α` on `Fin np ⊕ Fin na`. -/
def uniformGrowth (np na : ℕ) (α : ℝ) : Fin np ⊕ Fin na → ℝ := fun _ ↦ α

/-- Definitional unfolding of `uniformGrowth`. -/
theorem uniformGrowth_def (np na : ℕ) (α : ℝ) : uniformGrowth np na α = fun _ ↦ α := rfl

/-- Coordinatewise evaluation of `uniformGrowth`. -/
@[simp, grind =]
theorem uniformGrowth_apply (np na : ℕ) (α : ℝ) (i : Fin np ⊕ Fin na) :
    uniformGrowth np na α i = α := rfl

/-- Scaling identity `uniformGrowth np na α = α • uniformGrowth np na 1`. -/
theorem uniformGrowth_eq_smul (np na : ℕ) (α : ℝ) :
    uniformGrowth np na α = α • uniformGrowth np na 1 := by
  ext i; simp

/-- The bipartite competitive–mutualistic Lotka–Volterra vector field on `Fin np ⊕ Fin na → ℝ`. -/
def lvNetField {np na : ℕ} (A : Matrix (Fin np) (Fin na) ℝ) (c m α : ℝ) :
    (Fin np ⊕ Fin na → ℝ) → (Fin np ⊕ Fin na → ℝ) :=
  Dynamics.lotkaVolterraField (uniformGrowth np na α) (bipartiteInteractionMatrix A c m)

/-- Definitional unfolding of `lvNetField`. -/
theorem lvNetField_def {np na : ℕ} (A : Matrix (Fin np) (Fin na) ℝ) (c m α : ℝ) :
    lvNetField A c m α =
      Dynamics.lotkaVolterraField (uniformGrowth np na α)
        (bipartiteInteractionMatrix A c m) := rfl

/-- Coordinatewise evaluation of `lvNetField`. -/
@[simp, grind =]
theorem lvNetField_apply {np na : ℕ} (A : Matrix (Fin np) (Fin na) ℝ) (c m α : ℝ)
    (x : Fin np ⊕ Fin na → ℝ) (i : Fin np ⊕ Fin na) :
    lvNetField A c m α x i =
      x i * (α + (bipartiteInteractionMatrix A c m *ᵥ x) i) := by
  rw [lvNetField_def, Dynamics.lotkaVolterraField_apply, uniformGrowth_apply]

/-- Without interspecific interactions (`c = 0`, `m = 0`), every species evolves independently
according to the decoupled logistic law `lvNetField A 0 0 α x i = x i * (α - x i)`. -/
theorem lvNetField_zero_zero_apply {np na : ℕ} (A : Matrix (Fin np) (Fin na) ℝ) (α : ℝ)
    (x : Fin np ⊕ Fin na → ℝ) (i : Fin np ⊕ Fin na) :
    lvNetField A 0 0 α x i = x i * (α - x i) := by
  rw [lvNetField_apply, bipartiteInteractionMatrix_zero_zero, Matrix.neg_mulVec,
    Matrix.one_mulVec, Pi.neg_apply, ← sub_eq_add_neg]

/-- Smoothness (`C^n`) of `lvNetField A c m α`. -/
theorem contDiff_lvNetField {np na : ℕ} (A : Matrix (Fin np) (Fin na) ℝ) (c m α : ℝ)
    {n : WithTop ℕ∞} : ContDiff ℝ n (lvNetField A c m α) :=
  Dynamics.contDiff_lotkaVolterraField _ _

/-- Fréchet derivative of `lvNetField A c m α` at `x`. -/
theorem hasFDerivAt_lvNetField {np na : ℕ} (A : Matrix (Fin np) (Fin na) ℝ) (c m α : ℝ)
    (x : Fin np ⊕ Fin na → ℝ) :
    HasFDerivAt (lvNetField A c m α)
      (LinearMap.toContinuousLinearMap
        (Dynamics.lotkaVolterraJacobian (uniformGrowth np na α)
          (bipartiteInteractionMatrix A c m) x).mulVecLin)
      x :=
  Dynamics.hasFDerivAt_lotkaVolterraField _ _ x

end BipartiteModel

/-! ### 2. Self-Growth and Time Rescaling -/

section Rescaling

/-- Rescaling a unit-growth solution `x` by `t ↦ α • x (α * t)` yields a solution with growth
rate `α`. -/
theorem hasDerivWithinAt_lvNetField_comp_smul {np na : ℕ} {A : Matrix (Fin np) (Fin na) ℝ}
    {c m α : ℝ} {x : ℝ → Fin np ⊕ Fin na → ℝ} {s s' : Set ℝ}
    (hs : Set.MapsTo (fun t ↦ α * t) s' s)
    (hx : ∀ t ∈ s, HasDerivWithinAt x (lvNetField A c m 1 (x t)) s t) :
    ∀ t ∈ s', HasDerivWithinAt (fun τ ↦ α • x (α * τ))
      (lvNetField A c m α (α • x (α * t))) s' t := by
  simpa only [lvNetField_def, ← uniformGrowth_eq_smul] using
    Dynamics.hasDerivWithinAt_lotkaVolterra_comp_smul hs hx

/-- For `α ≠ 0`, the inverse rescaling `t ↦ α⁻¹ • x (α⁻¹ * t)` maps a solution with growth
rate `α` to a solution with unit growth rate `1`. -/
theorem hasDerivWithinAt_lvNetField_rescaled_inv {np na : ℕ} {A : Matrix (Fin np) (Fin na) ℝ}
    {c m α : ℝ} (hα : α ≠ 0) {x : ℝ → Fin np ⊕ Fin na → ℝ} {s s' : Set ℝ}
    (hs : Set.MapsTo (fun t ↦ α⁻¹ * t) s' s)
    (hx : ∀ t ∈ s, HasDerivWithinAt x (lvNetField A c m α (x t)) s t) :
    ∀ t ∈ s', HasDerivWithinAt (fun τ ↦ α⁻¹ • x (α⁻¹ * τ))
      (lvNetField A c m 1 (α⁻¹ • x (α⁻¹ * t))) s' t := by
  rw [lvNetField_def, uniformGrowth_eq_smul np na α] at hx
  simpa only [lvNetField_def] using
    Dynamics.hasDerivWithinAt_lotkaVolterra_rescaled_inv hα hs hx

/-- Forward-time specialization on `[0, ∞)` of `hasDerivWithinAt_lvNetField_rescaled_inv` for
`α > 0`. -/
theorem hasDerivWithinAt_lvNetField_rescaled_inv_Ici {np na : ℕ}
    {A : Matrix (Fin np) (Fin na) ℝ} {c m α : ℝ} (hα : 0 < α)
    {x : ℝ → Fin np ⊕ Fin na → ℝ}
    (hx : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x (lvNetField A c m α (x t)) (Set.Ici 0) t) :
    ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt (fun τ ↦ α⁻¹ • x (α⁻¹ * τ))
      (lvNetField A c m 1 (α⁻¹ • x (α⁻¹ * t))) (Set.Ici 0) t :=
  hasDerivWithinAt_lvNetField_rescaled_inv hα.ne'
    (fun _ ht ↦ mul_nonneg (inv_nonneg.mpr hα.le) ht) hx

/-- Counterexample showing the direct rescaling factor `α • x (α * t)` need not solve the
unit-growth system (contrasting with the valid inverse rescaling `α⁻¹ • x (α⁻¹ * t)`): under
`np = 1`, `na = 1`, `A = Matrix.of fun _ _ ↦ 1`, `c = 1 / 2`, `m = 1 / 4`, `α = 2 > 0`, the
strictly positive stationary trajectory `x(t) = 8 / 3` solves the `α = 2` system on `[0, ∞)`,
whereas `τ ↦ 2 • x (2 * τ) = 16 / 3` fails the `α = 1` ODE at `t = 0` (derivative `0` vs vector
field value `-16`), while `τ ↦ 2⁻¹ • x (2⁻¹ * τ) = 4 / 3` solves the `α = 1` ODE on `[0, ∞)`. -/
theorem sec2_rescaling_erratum_counterexample :
    let np : ℕ := 1
    let na : ℕ := 1
    let A : Matrix (Fin np) (Fin na) ℝ := Matrix.of fun _ _ ↦ 1
    let c : ℝ := 1 / 2
    let m : ℝ := 1 / 4
    let α : ℝ := 2
    let x : ℝ → Fin np ⊕ Fin na → ℝ := fun _ _ ↦ 8 / 3
    IsMutualismAdjacency A ∧ (∃ i j, A i j = 1) ∧ 0 < c ∧ c < 1 ∧ 0 < m ∧ 0 < α ∧
      (∀ t i, 0 < x t i) ∧
      (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x (lvNetField A c m α (x t)) (Set.Ici 0) t) ∧
      ¬ HasDerivWithinAt (fun τ ↦ α • x (α * τ))
          (lvNetField A c m 1 (α • x (α * 0))) (Set.Ici 0) 0 ∧
      lvNetField A c m 1 (α • x (α * 0)) (Sum.inl 0) = -16 ∧
      (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt (fun τ ↦ α⁻¹ • x (α⁻¹ * τ))
        (lvNetField A c m 1 (α⁻¹ • x (α⁻¹ * t))) (Set.Ici 0) t) := by
  intro np na A c m α x
  have hA : IsMutualismAdjacency A := fun _ _ ↦ Or.inr rfl
  have hfx : ∀ t, lvNetField A c m α (x t) = 0 := fun t ↦ by
    ext (i | i) <;>
      · have hi : i = 0 := Subsingleton.elim i 0
        subst hi
        rw [lvNetField_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_one,
          Fin.sum_univ_one]
        simp only [bipartiteInteractionMatrix_self, bipartiteInteractionMatrix_inl_inr,
          bipartiteInteractionMatrix_inr_inl, Pi.zero_apply, A, c, m, α, x, Matrix.of_apply]
        norm_num
  have hsol : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt x (lvNetField A c m α (x t)) (Set.Ici 0) t := fun t _ ↦ by
    rw [hfx t]
    exact hasDerivWithinAt_const t (Set.Ici (0 : ℝ)) (fun _ ↦ (8 / 3 : ℝ))
  have hrhs_val : lvNetField A c m 1 (α • x (α * 0)) (Sum.inl 0) = -16 := by
    rw [lvNetField_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_one]
    simp only [Pi.smul_apply, smul_eq_mul, bipartiteInteractionMatrix_self,
      bipartiteInteractionMatrix_inl_inr, A, c, m, α, x, Matrix.of_apply]
    norm_num
  have hfail : ¬ HasDerivWithinAt (fun τ ↦ α • x (α * τ))
      (lvNetField A c m 1 (α • x (α * 0))) (Set.Ici 0) 0 := by
    intro hderiv
    have hconst : HasDerivWithinAt (fun τ ↦ α • x (α * τ)) (0 : Fin np ⊕ Fin na → ℝ)
        (Set.Ici (0 : ℝ)) 0 := by
      simpa [x, α] using
        hasDerivWithinAt_const (0 : ℝ) (Set.Ici (0 : ℝ)) (α • (fun _ ↦ (8 / 3 : ℝ)))
    have heq := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ hderiv hconst
    have h0 := congrFun heq (Sum.inl 0)
    rw [hrhs_val, Pi.zero_apply] at h0
    norm_num at h0
  exact ⟨hA, ⟨0, 0, rfl⟩, by norm_num, by norm_num, by norm_num, zero_lt_two,
    fun _ _ ↦ by norm_num, hsol, hfail, hrhs_val,
    hasDerivWithinAt_lvNetField_rescaled_inv_Ici zero_lt_two hsol⟩

end Rescaling

/-! ### 3. Coordinate-Face Equilibria and Singular Dichotomy -/

section FaceEquilibria

/-- The surviving-species interaction submatrix `B^+` obtained by restricting `B` to rows and
columns outside the extinct set `J`. -/
def survivingMatrix {np na : ℕ} (B : Matrix (Fin np ⊕ Fin na) (Fin np ⊕ Fin na) ℝ)
    (J : Finset (Fin np ⊕ Fin na)) :
    Matrix {i : Fin np ⊕ Fin na // i ∉ J} {i : Fin np ⊕ Fin na // i ∉ J} ℝ :=
  B.submatrix Subtype.val Subtype.val

/-- Definitional unfolding of `survivingMatrix`. -/
theorem survivingMatrix_def {np na : ℕ} (B : Matrix (Fin np ⊕ Fin na) (Fin np ⊕ Fin na) ℝ)
    (J : Finset (Fin np ⊕ Fin na)) :
    survivingMatrix B J = B.submatrix Subtype.val Subtype.val := rfl

/-- Entrywise evaluation of `survivingMatrix`. -/
@[simp, grind =]
theorem survivingMatrix_apply {np na : ℕ} (B : Matrix (Fin np ⊕ Fin na) (Fin np ⊕ Fin na) ℝ)
    (J : Finset (Fin np ⊕ Fin na)) (i j : {k : Fin np ⊕ Fin na // k ∉ J}) :
    survivingMatrix B J i j = B i.1 j.1 := rfl

/-- Symmetry passes from `B` to `survivingMatrix B J`. -/
theorem isSymm_survivingMatrix_of_isSymm {np na : ℕ}
    {B : Matrix (Fin np ⊕ Fin na) (Fin np ⊕ Fin na) ℝ} (hB : B.IsSymm)
    (J : Finset (Fin np ⊕ Fin na)) : (survivingMatrix B J).IsSymm :=
  hB.submatrix Subtype.val

/-- The candidate coordinate-face equilibrium `x^*_J` vanishing on `J` and given by
`-((survivingMatrix B J)⁻¹ *ᵥ 1)` on `{i // i ∉ J}`. Meaningful whenever
`IsUnit (survivingMatrix B J)`. -/
noncomputable def faceEquilibrium {np na : ℕ}
    (B : Matrix (Fin np ⊕ Fin na) (Fin np ⊕ Fin na) ℝ)
    (J : Finset (Fin np ⊕ Fin na)) : Fin np ⊕ Fin na → ℝ :=
  fun i ↦ if hi : i ∈ J then 0 else -(((survivingMatrix B J)⁻¹ *ᵥ (fun _ ↦ 1)) ⟨i, hi⟩)

/-- Definitional unfolding of `faceEquilibrium`. -/
theorem faceEquilibrium_def {np na : ℕ} (B : Matrix (Fin np ⊕ Fin na) (Fin np ⊕ Fin na) ℝ)
    (J : Finset (Fin np ⊕ Fin na)) :
    faceEquilibrium B J =
      fun i ↦ if hi : i ∈ J then 0 else -(((survivingMatrix B J)⁻¹ *ᵥ (fun _ ↦ 1)) ⟨i, hi⟩) :=
  rfl

/-- `faceEquilibrium B J` vanishes on `J`. -/
@[simp]
theorem faceEquilibrium_apply_mem {np na : ℕ}
    (B : Matrix (Fin np ⊕ Fin na) (Fin np ⊕ Fin na) ℝ)
    (J : Finset (Fin np ⊕ Fin na)) {i : Fin np ⊕ Fin na} (hi : i ∈ J) :
    faceEquilibrium B J i = 0 := by
  simp [faceEquilibrium_def, hi]

/-- On `i ∉ J`, `faceEquilibrium B J i` equals `-(((survivingMatrix B J)⁻¹ *ᵥ 1) ⟨i, hi⟩)`. -/
@[simp]
theorem faceEquilibrium_apply_notMem {np na : ℕ}
    (B : Matrix (Fin np ⊕ Fin na) (Fin np ⊕ Fin na) ℝ)
    (J : Finset (Fin np ⊕ Fin na)) {i : Fin np ⊕ Fin na} (hi : i ∉ J) :
    faceEquilibrium B J i = -(((survivingMatrix B J)⁻¹ *ᵥ (fun _ ↦ 1)) ⟨i, hi⟩) := by
  simp [faceEquilibrium_def, hi]

private lemma submatrix_mulVec_eq_of_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℝ) (J : Finset ι) {x : ι → ℝ} (hxJ : ∀ i ∈ J, x i = 0)
    (i : {k : ι // k ∉ J}) :
    ((B.submatrix (Subtype.val : {k : ι // k ∉ J} → ι) Subtype.val) *ᵥ
      (fun j : {k : ι // k ∉ J} ↦ x j.1)) i = (B *ᵥ x) i.1 := by
  rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct]
  simp only [Matrix.submatrix_apply]
  have h0 : ∑ j ∈ J, B i.1 j * x j = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by rw [hxJ j hj, mul_zero]
  rw [← Finset.sum_sdiff (Finset.subset_univ J), h0, add_zero]
  symm
  exact Finset.sum_subtype (Finset.univ \ J) (by simp) (fun j ↦ B i.1 j * x j)

/-- When `survivingMatrix B J` is invertible, `faceEquilibrium B J` solves
`1 + (B *ᵥ x) i = 0` at every surviving coordinate `i ∉ J`. -/
theorem one_add_mulVec_faceEquilibrium_eq_zero_of_notMem {np na : ℕ}
    {B : Matrix (Fin np ⊕ Fin na) (Fin np ⊕ Fin na) ℝ} {J : Finset (Fin np ⊕ Fin na)}
    (hunit : IsUnit (survivingMatrix B J)) {i : Fin np ⊕ Fin na} (hi : i ∉ J) :
    1 + (B *ᵥ faceEquilibrium B J) i = 0 := by
  let _ : Invertible (survivingMatrix B J) := hunit.invertible
  have hxJ : ∀ j ∈ J, faceEquilibrium B J j = 0 := fun j hj ↦ faceEquilibrium_apply_mem B J hj
  have hsub_eq : (fun j : {k : Fin np ⊕ Fin na // k ∉ J} ↦ faceEquilibrium B J j.1) =
      -((survivingMatrix B J)⁻¹ *ᵥ (fun _ ↦ 1)) := by
    ext j; exact faceEquilibrium_apply_notMem B J j.2
  have hmul : (B *ᵥ faceEquilibrium B J) i =
      (survivingMatrix B J *ᵥ -((survivingMatrix B J)⁻¹ *ᵥ (fun _ ↦ 1))) ⟨i, hi⟩ := by
    rw [← hsub_eq]
    exact (submatrix_mulVec_eq_of_eq_zero B J hxJ ⟨i, hi⟩).symm
  have hcancel : survivingMatrix B J *ᵥ -((survivingMatrix B J)⁻¹ *ᵥ (fun _ ↦ (1 : ℝ))) =
      -(fun _ ↦ 1) := by
    rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible, Matrix.one_mulVec]
  rw [hmul, hcancel, Pi.neg_apply, add_neg_cancel]

/-- When `survivingMatrix B J` is invertible, `faceEquilibrium B J` is an equilibrium of the
unit-growth Lotka–Volterra system with interaction matrix `B`. -/
theorem isLotkaVolterraEquilibrium_faceEquilibrium_of_isUnit {np na : ℕ}
    {B : Matrix (Fin np ⊕ Fin na) (Fin np ⊕ Fin na) ℝ} {J : Finset (Fin np ⊕ Fin na)}
    (hunit : IsUnit (survivingMatrix B J)) :
    Dynamics.IsLotkaVolterraEquilibrium (uniformGrowth np na 1) B (faceEquilibrium B J) := by
  rw [Dynamics.isLotkaVolterraEquilibrium_iff, Dynamics.lotkaVolterraField_eq_zero_iff]
  intro i
  by_cases hi : i ∈ J
  · exact Or.inl (faceEquilibrium_apply_mem B J hi)
  · exact Or.inr (by
      simpa only [uniformGrowth_apply] using
        one_add_mulVec_faceEquilibrium_eq_zero_of_notMem hunit hi)

/-- Any vector vanishing on `J` and solving `1 + (B *ᵥ x) i = 0` on `Jᶜ` equals
`faceEquilibrium B J` when `survivingMatrix B J` is invertible. -/
theorem eq_faceEquilibrium_of_isUnit_of_one_add_mulVec_eq_zero {np na : ℕ}
    {B : Matrix (Fin np ⊕ Fin na) (Fin np ⊕ Fin na) ℝ} {J : Finset (Fin np ⊕ Fin na)}
    (hunit : IsUnit (survivingMatrix B J)) {x : Fin np ⊕ Fin na → ℝ}
    (hxJ : ∀ i ∈ J, x i = 0) (hgS : ∀ i ∉ J, 1 + (B *ᵥ x) i = 0) :
    x = faceEquilibrium B J := by
  have hS := Dynamics.eq_on_compl_of_faceEquilibrium (r := uniformGrowth np na 1) J hunit hxJ
    (fun i hi ↦ by simpa only [uniformGrowth_apply] using hgS i hi)
  ext i
  by_cases hi : i ∈ J
  · rw [hxJ i hi, faceEquilibrium_apply_mem B J hi]
  · rw [faceEquilibrium_apply_notMem B J hi]
    exact congrFun hS ⟨i, hi⟩

/-- Any Lotka–Volterra equilibrium with exact zero set `J` equals `faceEquilibrium B J` when
`survivingMatrix B J` is invertible. -/
theorem eq_faceEquilibrium_of_isUnit {np na : ℕ}
    {B : Matrix (Fin np ⊕ Fin na) (Fin np ⊕ Fin na) ℝ} {J : Finset (Fin np ⊕ Fin na)}
    (hunit : IsUnit (survivingMatrix B J)) {x : Fin np ⊕ Fin na → ℝ}
    (hxJ : ∀ i ∈ J, x i = 0) (hxS : ∀ i ∉ J, x i ≠ 0)
    (hx_eq : Dynamics.IsLotkaVolterraEquilibrium (uniformGrowth np na 1) B x) :
    x = faceEquilibrium B J := by
  refine eq_faceEquilibrium_of_isUnit_of_one_add_mulVec_eq_zero hunit hxJ fun i hi ↦ ?_
  have h0 := (Dynamics.lotkaVolterraField_eq_zero_iff (uniformGrowth np na 1) B x).mp
    ((Dynamics.isLotkaVolterraEquilibrium_iff).mp hx_eq) i
  simpa only [uniformGrowth_apply] using h0.resolve_left (hxS i hi)

/-- Block-determinant factorization of the Lotka–Volterra Jacobian at `faceEquilibrium B J`. -/
theorem det_lvNetJacobian_faceEquilibrium {np na : ℕ}
    {B : Matrix (Fin np ⊕ Fin na) (Fin np ⊕ Fin na) ℝ} {J : Finset (Fin np ⊕ Fin na)}
    (hunit : IsUnit (survivingMatrix B J)) :
    (Dynamics.lotkaVolterraJacobian (uniformGrowth np na 1) B (faceEquilibrium B J)).det =
      (∏ i : {i : Fin np ⊕ Fin na // i ∈ J}, (1 + (B *ᵥ faceEquilibrium B J) i.1)) *
        (∏ i : {i : Fin np ⊕ Fin na // i ∉ J}, faceEquilibrium B J i.1) *
        (survivingMatrix B J).det := by
  simpa only [uniformGrowth_apply, survivingMatrix_def] using
    Dynamics.det_lotkaVolterraJacobian_eq (uniformGrowth np na 1) B J
      (fun i hi ↦ faceEquilibrium_apply_mem B J hi)
      (fun i hi ↦ one_add_mulVec_faceEquilibrium_eq_zero_of_notMem hunit hi)

/-- **Singular face dichotomy**: when `survivingMatrix B J` is singular, there exists a nonzero
vector `v` supported on `{i // i ∉ J}` in the kernel of `survivingMatrix B J`, so either no vector
`x` satisfies `(∀ i ∈ J, x i = 0) ∧ (∀ i ∉ J, 1 + (B *ᵥ x) i = 0)`, or every solution `x₀`
generates an injective line `t ↦ x₀ + t • v` of infinitely many distinct Lotka–Volterra
equilibria vanishing on `J`. -/
theorem singular_survivingMatrix_zero_or_infinite_roots {np na : ℕ}
    (B : Matrix (Fin np ⊕ Fin na) (Fin np ⊕ Fin na) ℝ) (J : Finset (Fin np ⊕ Fin na))
    (hsing : ¬ IsUnit (survivingMatrix B J)) :
    ∃ v : Fin np ⊕ Fin na → ℝ,
      v ≠ 0 ∧
      (∀ i ∈ J, v i = 0) ∧
      survivingMatrix B J *ᵥ (fun i : {i : Fin np ⊕ Fin na // i ∉ J} ↦ v i.1) = 0 ∧
      (∀ i ∉ J, (B *ᵥ v) i = 0) ∧
      (∀ x₀ : Fin np ⊕ Fin na → ℝ,
        (∀ i ∈ J, x₀ i = 0) → (∀ i ∉ J, 1 + (B *ᵥ x₀) i = 0) →
        Function.Injective (fun t : ℝ ↦ x₀ + t • v) ∧
        ∀ t : ℝ, (∀ i ∈ J, (x₀ + t • v) i = 0) ∧
          (∀ i ∉ J, 1 + (B *ᵥ (x₀ + t • v)) i = 0) ∧
          Dynamics.IsLotkaVolterraEquilibrium (uniformGrowth np na 1) B (x₀ + t • v)) ∧
      ((∀ x : Fin np ⊕ Fin na → ℝ,
          ¬ ((∀ i ∈ J, x i = 0) ∧ (∀ i ∉ J, 1 + (B *ᵥ x) i = 0))) ∨
        Set.Infinite {x : Fin np ⊕ Fin na → ℝ |
          (∀ i ∈ J, x i = 0) ∧ (∀ i ∉ J, 1 + (B *ᵥ x) i = 0) ∧
          Dynamics.IsLotkaVolterraEquilibrium (uniformGrowth np na 1) B x}) := by
  have hdet : (survivingMatrix B J).det = 0 := by
    by_contra hne
    exact hsing ((Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit hne))
  obtain ⟨vS, hvS_ne, hvS_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let v : Fin np ⊕ Fin na → ℝ := fun i ↦ if hi : i ∈ J then 0 else vS ⟨i, hi⟩
  have hvJ : ∀ i ∈ J, v i = 0 := fun i hi ↦ by simp [v, hi]
  have hvS_eq : (fun i : {i : Fin np ⊕ Fin na // i ∉ J} ↦ v i.1) = vS := by
    ext i; simp [v, i.2]
  have hv_ne : v ≠ 0 := fun hv0 ↦ hvS_ne <| by
    rw [← hvS_eq]; ext i; simp [hv0]
  have hker_sub : survivingMatrix B J *ᵥ (fun i : {i : Fin np ⊕ Fin na // i ∉ J} ↦ v i.1) = 0 := by
    rwa [hvS_eq]
  have hBv : ∀ i ∉ J, (B *ᵥ v) i = 0 := fun i hi ↦ by
    have h := congrFun hker_sub ⟨i, hi⟩
    simpa only [survivingMatrix_def, submatrix_mulVec_eq_of_eq_zero B J hvJ ⟨i, hi⟩,
      Pi.zero_apply] using h
  have hline : ∀ x₀ : Fin np ⊕ Fin na → ℝ,
      (∀ i ∈ J, x₀ i = 0) → (∀ i ∉ J, 1 + (B *ᵥ x₀) i = 0) →
      Function.Injective (fun t : ℝ ↦ x₀ + t • v) ∧
      ∀ t : ℝ, (∀ i ∈ J, (x₀ + t • v) i = 0) ∧
        (∀ i ∉ J, 1 + (B *ᵥ (x₀ + t • v)) i = 0) ∧
        Dynamics.IsLotkaVolterraEquilibrium (uniformGrowth np na 1) B (x₀ + t • v) := by
    intro x₀ hx₀J hx₀S
    refine ⟨fun t₁ t₂ ht ↦ ?_, fun t ↦ ?_⟩
    · have hsub : (t₁ - t₂) • v = 0 := by
        rw [sub_smul]
        have h' : x₀ + t₁ • v - (x₀ + t₂ • v) = 0 := sub_eq_zero.mpr ht
        simpa [add_sub_add_left_eq_sub] using h'
      exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hv_ne)
    · have htJ : ∀ i ∈ J, (x₀ + t • v) i = 0 := fun i hi ↦ by
        simp [hx₀J i hi, hvJ i hi]
      have htS : ∀ i ∉ J, 1 + (B *ᵥ (x₀ + t • v)) i = 0 := fun i hi ↦ by
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          hBv i hi, mul_zero, add_zero]
        exact hx₀S i hi
      have hteq : Dynamics.IsLotkaVolterraEquilibrium (uniformGrowth np na 1) B (x₀ + t • v) := by
        rw [Dynamics.isLotkaVolterraEquilibrium_iff, Dynamics.lotkaVolterraField_eq_zero_iff]
        intro i
        by_cases hi : i ∈ J
        · exact Or.inl (htJ i hi)
        · exact Or.inr (by simpa only [uniformGrowth_apply] using htS i hi)
      exact ⟨htJ, htS, hteq⟩
  refine ⟨v, hv_ne, hvJ, hker_sub, hBv, hline, ?_⟩
  by_cases hex : ∃ x₀ : Fin np ⊕ Fin na → ℝ,
      (∀ i ∈ J, x₀ i = 0) ∧ (∀ i ∉ J, 1 + (B *ᵥ x₀) i = 0)
  · right
    obtain ⟨x₀, hx₀J, hx₀S⟩ := hex
    obtain ⟨hinj, hmem⟩ := hline x₀ hx₀J hx₀S
    refine (Set.infinite_range_of_injective hinj).mono ?_
    rintro _ ⟨t, rfl⟩
    exact hmem t
  · left
    exact fun x ⟨hxJ, hxS⟩ ↦ hex ⟨x, hxJ, hxS⟩

/-- **Exact-extinct singular dichotomy**: when `survivingMatrix B J` is singular, the set of
unit-growth Lotka–Volterra equilibria whose extinct species set is *exactly* `J` (`x i = 0` on `J`
and `x i ≠ 0` outside `J`) is either empty or infinite. -/
theorem singular_survivingMatrix_exact_extinct_zero_or_infinite {np na : ℕ}
    (B : Matrix (Fin np ⊕ Fin na) (Fin np ⊕ Fin na) ℝ) (J : Finset (Fin np ⊕ Fin na))
    (hsing : ¬ IsUnit (survivingMatrix B J)) :
    (∀ x : Fin np ⊕ Fin na → ℝ,
      ¬ ((∀ i ∈ J, x i = 0) ∧ (∀ i ∉ J, x i ≠ 0) ∧
        Dynamics.IsLotkaVolterraEquilibrium (uniformGrowth np na 1) B x)) ∨
    Set.Infinite {x : Fin np ⊕ Fin na → ℝ |
      (∀ i ∈ J, x i = 0) ∧ (∀ i ∉ J, x i ≠ 0) ∧
      Dynamics.IsLotkaVolterraEquilibrium (uniformGrowth np na 1) B x} := by
  classical
  by_cases hex : ∃ x₀ : Fin np ⊕ Fin na → ℝ,
      (∀ i ∈ J, x₀ i = 0) ∧ (∀ i ∉ J, x₀ i ≠ 0) ∧
      Dynamics.IsLotkaVolterraEquilibrium (uniformGrowth np na 1) B x₀
  · right
    obtain ⟨x₀, hx₀J, hx₀S, hx₀_eq⟩ := hex
    have hx₀_root : ∀ i ∉ J, 1 + (B *ᵥ x₀) i = 0 := fun i hi ↦ by
      have h0 := (Dynamics.lotkaVolterraField_eq_zero_iff (uniformGrowth np na 1) B x₀).mp
        ((Dynamics.isLotkaVolterraEquilibrium_iff).mp hx₀_eq) i
      simpa only [uniformGrowth_apply] using h0.resolve_left (hx₀S i hi)
    obtain ⟨v, _, _, _, _, hline, _⟩ := singular_survivingMatrix_zero_or_infinite_roots B J hsing
    obtain ⟨hinj, hmem⟩ := hline x₀ hx₀J hx₀_root
    let bad : Set ℝ :=
      ⋃ i : {k : Fin np ⊕ Fin na // k ∉ J}, if v i.1 = 0 then (∅ : Set ℝ) else {-x₀ i.1 / v i.1}
    have hbad_fin : bad.Finite := Set.finite_iUnion fun i ↦ by
      split_ifs
      · exact Set.finite_empty
      · exact Set.finite_singleton _
    have hinf_dom : (Set.univ \ bad).Infinite := Set.infinite_univ.sdiff hbad_fin
    refine (hinf_dom.image hinj.injOn).mono ?_
    rintro _ ⟨t, ⟨_, ht_not_bad⟩, rfl⟩
    obtain ⟨htJ, _, hteq⟩ := hmem t
    refine ⟨htJ, fun i hi hzero ↦ ht_not_bad ?_, hteq⟩
    rw [Set.mem_iUnion]
    refine ⟨⟨i, hi⟩, ?_⟩
    by_cases hvi : v i = 0
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hvi, mul_zero, add_zero] at hzero
      exact (hx₀S i hi hzero).elim
    · simp only [hvi, ↓reduceIte, Set.mem_singleton_iff]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hzero
      rw [eq_div_iff hvi]
      linarith
  · left
    exact fun x hx ↦ hex ⟨x, hx⟩

end FaceEquilibria

/-! ### 4. Goh Global Attractivity, Small-Mutualism Persistence, and Multistability Exclusion -/

section GlobalAttractivity

/-- The explicit full-coexistence equilibrium at zero mutualism (`m = 0`), with plant abundance
`(1 + c * (np - 1))⁻¹` and animal abundance `(1 + c * (na - 1))⁻¹`. -/
noncomputable def noMutualismInteriorEq (np na : ℕ) (c : ℝ) : Fin np ⊕ Fin na → ℝ :=
  Sum.elim (fun _ ↦ (1 + c * ((np : ℝ) - 1))⁻¹) (fun _ ↦ (1 + c * ((na : ℝ) - 1))⁻¹)

/-- Definitional unfolding of `noMutualismInteriorEq`. -/
theorem noMutualismInteriorEq_def (np na : ℕ) (c : ℝ) :
    noMutualismInteriorEq np na c =
      Sum.elim (fun _ ↦ (1 + c * ((np : ℝ) - 1))⁻¹)
        (fun _ ↦ (1 + c * ((na : ℝ) - 1))⁻¹) := rfl

/-- Plant coordinate of `noMutualismInteriorEq`. -/
@[simp, grind =]
theorem noMutualismInteriorEq_inl (np na : ℕ) (c : ℝ) (i : Fin np) :
    noMutualismInteriorEq np na c (Sum.inl i) = (1 + c * ((np : ℝ) - 1))⁻¹ := rfl

/-- Animal coordinate of `noMutualismInteriorEq`. -/
@[simp, grind =]
theorem noMutualismInteriorEq_inr (np na : ℕ) (c : ℝ) (j : Fin na) :
    noMutualismInteriorEq np na c (Sum.inr j) = (1 + c * ((na : ℝ) - 1))⁻¹ := rfl

private lemma one_add_mul_nat_sub_one_pos {n : ℕ} {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    0 < 1 + c * ((n : ℝ) - 1) := by
  have heq : 1 + c * ((n : ℝ) - 1) = (1 - c) + c * (n : ℝ) := by ring
  rw [heq]
  exact add_pos_of_pos_of_nonneg (sub_pos.mpr hc1) (mul_nonneg hc0 (Nat.cast_nonneg n))

/-- Every coordinate of `noMutualismInteriorEq np na c` is strictly positive for `0 ≤ c < 1`. -/
theorem noMutualismInteriorEq_pos {np na : ℕ} {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (i : Fin np ⊕ Fin na) : 0 < noMutualismInteriorEq np na c i := by
  rcases i with i | j
  · exact inv_pos.mpr (one_add_mul_nat_sub_one_pos hc0 hc1)
  · exact inv_pos.mpr (one_add_mul_nat_sub_one_pos hc0 hc1)

/-- At `m = 0` and `0 ≤ c < 1`, `noMutualismInteriorEq np na c` solves `B *ᵥ x = -1`. -/
theorem bipartiteInteractionMatrix_zero_m_mulVec_noMutualismInteriorEq {np na : ℕ}
    (A : Matrix (Fin np) (Fin na) ℝ) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    bipartiteInteractionMatrix A c 0 *ᵥ noMutualismInteriorEq np na c =
      -uniformGrowth np na 1 := by
  ext (i | j)
  · have hpos : 0 < 1 + c * ((np : ℝ) - 1) := one_add_mul_nat_sub_one_pos hc0 hc1
    rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    have hright : ∑ k : Fin na, bipartiteInteractionMatrix A c 0 (Sum.inl i) (Sum.inr k) *
        noMutualismInteriorEq np na c (Sum.inr k) = 0 := by
      simp
    have hleft : ∑ k : Fin np, bipartiteInteractionMatrix A c 0 (Sum.inl i) (Sum.inl k) *
        noMutualismInteriorEq np na c (Sum.inl k) = -1 := by
      have hterm (k : Fin np) :
          bipartiteInteractionMatrix A c 0 (Sum.inl i) (Sum.inl k) *
            noMutualismInteriorEq np na c (Sum.inl k) =
          (if k = i then -(1 - c) * (1 + c * ((np : ℝ) - 1))⁻¹ else 0) -
            c * (1 + c * ((np : ℝ) - 1))⁻¹ := by
        by_cases hki : k = i
        · subst hki; simp; ring
        · simp [hki, Ne.symm hki]
      simp only [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hpos.ne']
      ring
    rw [hleft, hright, add_zero, Pi.neg_apply, uniformGrowth_apply]
  · have hpos : 0 < 1 + c * ((na : ℝ) - 1) := one_add_mul_nat_sub_one_pos hc0 hc1
    rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    have hleft : ∑ k : Fin np, bipartiteInteractionMatrix A c 0 (Sum.inr j) (Sum.inl k) *
        noMutualismInteriorEq np na c (Sum.inl k) = 0 := by
      simp
    have hright : ∑ k : Fin na, bipartiteInteractionMatrix A c 0 (Sum.inr j) (Sum.inr k) *
        noMutualismInteriorEq np na c (Sum.inr k) = -1 := by
      have hterm (k : Fin na) :
          bipartiteInteractionMatrix A c 0 (Sum.inr j) (Sum.inr k) *
            noMutualismInteriorEq np na c (Sum.inr k) =
          (if k = j then -(1 - c) * (1 + c * ((na : ℝ) - 1))⁻¹ else 0) -
            c * (1 + c * ((na : ℝ) - 1))⁻¹ := by
        by_cases hkj : k = j
        · subst hkj; simp; ring
        · simp [hkj, Ne.symm hkj]
      simp only [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hpos.ne']
      ring
    rw [hleft, hright, zero_add, Pi.neg_apply, uniformGrowth_apply]

/-- Quadratic form identity for `-bipartiteInteractionMatrix A c 0`:
`u ⬝ᵥ (-B₀) *ᵥ u = (1 - c) ∑ u_i^2 + c ((∑_{plants} u_i)^2 + (∑_{animals} u_j)^2)`. -/
theorem dotProduct_neg_bipartiteInteractionMatrix_zero_m_mulVec {np na : ℕ}
    (A : Matrix (Fin np) (Fin na) ℝ) (c : ℝ) (u : Fin np ⊕ Fin na → ℝ) :
    u ⬝ᵥ (-(bipartiteInteractionMatrix A c 0)) *ᵥ u =
      (1 - c) * ∑ i : Fin np ⊕ Fin na, u i ^ 2 +
        c * ((∑ i : Fin np, u (Sum.inl i)) ^ 2 + (∑ j : Fin na, u (Sum.inr j)) ^ 2) := by
  have hneg : -(bipartiteInteractionMatrix A c 0) =
      (1 - c) • (1 : Matrix (Fin np ⊕ Fin na) (Fin np ⊕ Fin na) ℝ) +
        c • groupAllOnesBlock np na := by
    rw [bipartiteInteractionMatrix_zero_m]
    module
  rw [hneg, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have hid : u ⬝ᵥ u = ∑ i : Fin np ⊕ Fin na, u i ^ 2 := by
    simp [dotProduct, sq]
  have hall : u ⬝ᵥ (groupAllOnesBlock np na *ᵥ u) =
      (∑ i : Fin np, u (Sum.inl i)) ^ 2 + (∑ j : Fin na, u (Sum.inr j)) ^ 2 := by
    rw [dotProduct, Fintype.sum_sum_type]
    have hL : (∑ i : Fin np, u (Sum.inl i) * (groupAllOnesBlock np na *ᵥ u) (Sum.inl i)) =
        (∑ i : Fin np, u (Sum.inl i)) ^ 2 := by
      have hrow (i : Fin np) : (groupAllOnesBlock np na *ᵥ u) (Sum.inl i) =
          ∑ k : Fin np, u (Sum.inl k) := by
        rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
        simp
      simp_rw [hrow, ← Finset.sum_mul, sq]
    have hR : (∑ j : Fin na, u (Sum.inr j) * (groupAllOnesBlock np na *ᵥ u) (Sum.inr j)) =
        (∑ j : Fin na, u (Sum.inr j)) ^ 2 := by
      have hrow (j : Fin na) : (groupAllOnesBlock np na *ᵥ u) (Sum.inr j) =
          ∑ k : Fin na, u (Sum.inr k) := by
        rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
        simp
      simp_rw [hrow, ← Finset.sum_mul, sq]
    rw [hL, hR]
  rw [hid, hall]

/-- For `0 ≤ c < 1`, the negated zero-mutualism interaction matrix
`-(bipartiteInteractionMatrix A c 0)` is positive definite. -/
theorem posDef_neg_bipartiteInteractionMatrix_zero_m {np na : ℕ}
    (A : Matrix (Fin np) (Fin na) ℝ) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    (-(bipartiteInteractionMatrix A c 0)).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_bipartiteInteractionMatrix A c 0).neg)
    fun u hu ↦ ?_
  rw [star_trivial, dotProduct_neg_bipartiteInteractionMatrix_zero_m_mulVec]
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hu
  have hsum_pos : 0 < ∑ i : Fin np ⊕ Fin na, u i ^ 2 :=
    lt_of_lt_of_le (sq_pos_of_ne_zero hi₀)
      (Finset.single_le_sum (fun j _ ↦ sq_nonneg (u j)) (Finset.mem_univ i₀))
  have h1c : 0 < 1 - c := sub_pos.mpr hc1
  have hnonneg : 0 ≤ c * ((∑ i : Fin np, u (Sum.inl i)) ^ 2 +
      (∑ j : Fin na, u (Sum.inr j)) ^ 2) := by positivity
  exact add_pos_of_pos_of_nonneg (mul_pos h1c hsum_pos) hnonneg

private lemma isUnit_of_neg_posDef {ι : Type*} [Fintype ι] [DecidableEq ι] {B : Matrix ι ι ℝ}
    (hB : (-B).PosDef) : IsUnit B := by
  have hdet_neg_pos : 0 < (-B).det := hB.det_pos
  have hdet_ne : B.det ≠ 0 := by
    intro h0
    rw [Matrix.det_neg, h0, mul_zero] at hdet_neg_pos
    exact lt_irrefl 0 hdet_neg_pos
  exact (Matrix.isUnit_iff_isUnit_det B).mpr (Ne.isUnit hdet_ne)

private lemma goh_diag_one_posDef_of_symm_neg_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} (hBs : B.IsSymm) (hB : (-B).PosDef) :
    (-(B * Matrix.diagonal (fun _ : ι ↦ (1 : ℝ)) +
      Matrix.diagonal (fun _ : ι ↦ (1 : ℝ)) * Bᵀ)).PosDef := by
  have hdiag : Matrix.diagonal (fun _ : ι ↦ (1 : ℝ)) = 1 := by
    ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  have htwo : -(B * 1 + 1 * Bᵀ) = (2 : ℝ) • (-B) := by
    rw [Matrix.mul_one, Matrix.one_mul, hBs.eq, smul_neg, two_smul, neg_add]
  rw [hdiag, htwo]
  exact hB.smul zero_lt_two

/-- **Global attractivity at zero mutualism**: for `0 ≤ c < 1` and `m = 0`, the interior
equilibrium `noMutualismInteriorEq np na c` equals
`faceEquilibrium (bipartiteInteractionMatrix A c 0) ∅`, is strictly positive, Hurwitz stable,
nonlinearly Lyapunov stable, locally asymptotically stable, locally exponentially attracting, and
globally asymptotically stable in `ℝ^(np+na)_{>0}`. -/
theorem globalAttr_of_zero_mutualism {np na : ℕ} (A : Matrix (Fin np) (Fin na) ℝ)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    let B := bipartiteInteractionMatrix A c 0
    let r := uniformGrowth np na 1
    let xStar := noMutualismInteriorEq np na c
    (∀ i, 0 < xStar i) ∧
    Dynamics.IsLotkaVolterraEquilibrium r B xStar ∧
    IsUnit (survivingMatrix B ∅) ∧
    xStar = faceEquilibrium B ∅ ∧
    (Dynamics.lotkaVolterraJacobian r B xStar).IsHurwitzStable ∧
    ODE.IsLyapunovStable (lvNetField A c 0 1) xStar ∧
    ODE.IsLocallyAsymptoticallyStable (lvNetField A c 0 1) xStar ∧
    ODE.IsGloballyAsymptoticallyStableIn (lvNetField A c 0 1) {z | ∀ i, 0 < z i} xStar ∧
    (∀ ρ > (0 : ℝ), ∃ δ ∈ Set.Ioo (0 : ℝ) ρ, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ y : ℝ → Fin np ⊕ Fin na → ℝ, ContinuousOn y (Set.Ici 0) →
        (∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt y (lvNetField A c 0 1 (y t)) (Set.Ici 0) t) →
        ‖y 0 - xStar‖ < δ →
        ∀ t ≥ (0 : ℝ), ‖y t - xStar‖ < ρ ∧
          ‖y t - xStar‖ ≤ K * Real.exp (-α * t) * ‖y 0 - xStar‖) ∧
    (∀ x₀ : Fin np ⊕ Fin na → ℝ, (∀ i, 0 < x₀ i) →
      ∃ x : ℝ → Fin np ⊕ Fin na → ℝ,
        ODE.IsGlobalForwardODESol (lvNetField A c 0 1) {z | ∀ i, 0 < z i} x₀ x ∧
        (∀ y : ℝ → Fin np ⊕ Fin na → ℝ,
          ODE.IsGlobalForwardODESol (lvNetField A c 0 1) Set.univ x₀ y →
          Set.EqOn y x (Set.Ici 0)) ∧
        Tendsto x atTop (𝓝 xStar)) ∧
    (∀ x : ℝ → Fin np ⊕ Fin na → ℝ, (∀ i, 0 < x 0 i) →
      (∀ t ∈ Set.Ici (0 : ℝ),
        HasDerivWithinAt x (lvNetField A c 0 1 (x t)) (Set.Ici 0) t) →
      Tendsto x atTop (𝓝 xStar)) := by
  intro B r xStar
  have hB_pd : (-B).PosDef := posDef_neg_bipartiteInteractionMatrix_zero_m A hc0 hc1
  have hB_symm : B.IsSymm := isSymm_bipartiteInteractionMatrix A c 0
  have hD : (-(B * Matrix.diagonal (fun _ ↦ (1 : ℝ)) +
      Matrix.diagonal (fun _ ↦ (1 : ℝ)) * Bᵀ)).PosDef :=
    goh_diag_one_posDef_of_symm_neg_posDef hB_symm hB_pd
  have hx_pos : ∀ i, 0 < xStar i := noMutualismInteriorEq_pos hc0 hc1
  have hBx : B *ᵥ xStar = -r :=
    bipartiteInteractionMatrix_zero_m_mulVec_noMutualismInteriorEq A hc0 hc1
  have hunit_sub : IsUnit (survivingMatrix B ∅) :=
    isUnit_of_neg_posDef (hB_pd.submatrix Subtype.val_injective)
  obtain ⟨_, hpart2, heq, hJ, hstab, hloc, hgas, hexp, hconv⟩ :=
    Dynamics.goh_globalAttractivity r B xStar (fun _ ↦ 1) hx_pos hBx (fun _ ↦ zero_lt_one) hD
  have hface_eq : xStar = faceEquilibrium B ∅ :=
    eq_faceEquilibrium_of_isUnit hunit_sub (fun _ hi ↦ (Finset.notMem_empty _ hi).elim)
      (fun i _ ↦ (hx_pos i).ne') heq
  refine ⟨hx_pos, heq, hunit_sub, hface_eq, hJ, hstab, hloc, hgas, hexp, fun x₀ hx₀ ↦ ?_, hconv⟩
  obtain ⟨x, hx, _, huniq⟩ := hpart2 x₀ hx₀
  exact ⟨x, hx, huniq, hconv x (hx.apply_zero ▸ hx₀) hx.2.2⟩

/-- **Exclusion of other Lyapunov-stable feasible states under global attraction**: if every
positive initial condition generates a global forward solution converging to `xStar`, then no
distinct nonnegative point `yStar ≠ xStar` can be Lyapunov stable (`ODE.IsLyapunovStable`). -/
theorem not_isLyapunovStable_of_ne_of_globalAttr {ι : Type*} [Fintype ι]
    {r : ι → ℝ} {B : Matrix ι ι ℝ} {xStar yStar : ι → ℝ}
    (hglob : ∀ x₀ : ι → ℝ, (∀ i, 0 < x₀ i) →
      ∃ x : ℝ → ι → ℝ,
        ODE.IsGlobalForwardODESol (Dynamics.lotkaVolterraField r B) {z | ∀ i, 0 < z i} x₀ x ∧
        Tendsto x atTop (𝓝 xStar))
    (hyStar_nonneg : ∀ i, 0 ≤ yStar i) (hne : yStar ≠ xStar) :
    ¬ ODE.IsLyapunovStable (Dynamics.lotkaVolterraField r B) yStar := by
  intro hstab
  have hnorm_pos : 0 < ‖yStar - xStar‖ := norm_sub_pos_iff.mpr hne
  let ε : ℝ := ‖yStar - xStar‖ / 2
  have hε : 0 < ε := half_pos hnorm_pos
  obtain ⟨δ, hδ_pos, hδ⟩ := hstab.norm_lt_of_global hε
  let η : ℝ := min (δ / 2) 1
  have hη_pos : 0 < η := lt_min (half_pos hδ_pos) zero_lt_one
  let y₀ : ι → ℝ := yStar + η • (fun _ ↦ 1)
  have hy₀_pos : ∀ i, 0 < y₀ i := fun i ↦ by
    dsimp only [y₀, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith [hyStar_nonneg i]
  have hones_norm : ‖(fun _ : ι ↦ (1 : ℝ))‖ ≤ 1 :=
    (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by simp
  have hy₀_dist : ‖y₀ - yStar‖ < δ := by
    calc ‖y₀ - yStar‖ = ‖η • (fun _ : ι ↦ (1 : ℝ))‖ := by simp [y₀]
      _ = ‖η‖ * ‖(fun _ : ι ↦ (1 : ℝ))‖ := norm_smul _ _
      _ = η * ‖(fun _ : ι ↦ (1 : ℝ))‖ := by rw [Real.norm_of_nonneg hη_pos.le]
      _ ≤ η * 1 := mul_le_mul_of_nonneg_left hones_norm hη_pos.le
      _ = η := mul_one η
      _ ≤ δ / 2 := min_le_left _ _
      _ < δ := half_lt_self hδ_pos
  obtain ⟨x, hx_sol, hx_lim⟩ := hglob y₀ hy₀_pos
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp hx_lim ε hε
  let T : ℝ := max T₀ 0
  have hT_nonneg : 0 ≤ T := le_max_right T₀ 0
  have hT_ge : T₀ ≤ T := le_max_left T₀ 0
  have hxT_xStar : ‖x T - xStar‖ < ε := by
    simpa only [dist_eq_norm] using hT₀ T hT_ge
  have hx_univ : ODE.IsGlobalForwardODESol (Dynamics.lotkaVolterraField r B) Set.univ (x 0) x := by
    simpa only [hx_sol.apply_zero] using hx_sol.mono_domain (Set.subset_univ _)
  have hxT_yStar : ‖x T - yStar‖ < ε :=
    hδ x hx_univ (by simpa only [hx_sol.apply_zero] using hy₀_dist) T hT_nonneg
  have htri : ‖yStar - xStar‖ ≤ ‖yStar - x T‖ + ‖x T - xStar‖ :=
    norm_sub_le_norm_sub_add_norm_sub _ _ _
  rw [norm_sub_rev yStar (x T)] at htri
  have hε2 : ε + ε = ‖yStar - xStar‖ := add_halves _
  linarith

/-- **Global attractivity and absence of multistability in the negative-definite full-coexistence
region**: whenever `-(bipartiteInteractionMatrix A c m)` is positive definite and
`faceEquilibrium (bipartiteInteractionMatrix A c m) ∅` is strictly positive, the full-coexistence
equilibrium is globally asymptotically stable in `ℝ^(np+na)_{>0}` and is the unique Lyapunov-stable
feasible state. -/
theorem globalAttr_and_no_multistability_of_neg_posDef_of_pos {np na : ℕ}
    {A : Matrix (Fin np) (Fin na) ℝ} {c m : ℝ}
    (hB_pd : (-(bipartiteInteractionMatrix A c m)).PosDef)
    (hx_pos : ∀ i, 0 < faceEquilibrium (bipartiteInteractionMatrix A c m) ∅ i) :
    let B := bipartiteInteractionMatrix A c m
    let r := uniformGrowth np na 1
    let xStar := faceEquilibrium B ∅
    IsUnit B ∧
    IsUnit (survivingMatrix B ∅) ∧
    Dynamics.IsLotkaVolterraEquilibrium r B xStar ∧
    (Dynamics.lotkaVolterraJacobian r B xStar).IsHurwitzStable ∧
    ODE.IsLyapunovStable (lvNetField A c m 1) xStar ∧
    ODE.IsLocallyAsymptoticallyStable (lvNetField A c m 1) xStar ∧
    ODE.IsGloballyAsymptoticallyStableIn (lvNetField A c m 1) {z | ∀ i, 0 < z i} xStar ∧
    (∀ x₀ : Fin np ⊕ Fin na → ℝ, (∀ i, 0 < x₀ i) →
      ∃ x : ℝ → Fin np ⊕ Fin na → ℝ,
        ODE.IsGlobalForwardODESol (lvNetField A c m 1) {z | ∀ i, 0 < z i} x₀ x ∧
        (∀ y : ℝ → Fin np ⊕ Fin na → ℝ,
          ODE.IsGlobalForwardODESol (lvNetField A c m 1) Set.univ x₀ y →
          Set.EqOn y x (Set.Ici 0)) ∧
        Tendsto x atTop (𝓝 xStar)) ∧
    ∀ yStar : Fin np ⊕ Fin na → ℝ, (∀ i, 0 ≤ yStar i) →
      ODE.IsLyapunovStable (lvNetField A c m 1) yStar → yStar = xStar := by
  intro B r xStar
  have hB_symm : B.IsSymm := isSymm_bipartiteInteractionMatrix A c m
  have hB_unit : IsUnit B := isUnit_of_neg_posDef hB_pd
  have hBsub_unit : IsUnit (survivingMatrix B ∅) :=
    isUnit_of_neg_posDef (hB_pd.submatrix Subtype.val_injective)
  have heq : Dynamics.IsLotkaVolterraEquilibrium r B xStar :=
    isLotkaVolterraEquilibrium_faceEquilibrium_of_isUnit hBsub_unit
  have hBx : B *ᵥ xStar = -r := by
    ext i
    have h1 := one_add_mulVec_faceEquilibrium_eq_zero_of_notMem hBsub_unit (Finset.notMem_empty i)
    dsimp only [r, xStar]
    rw [Pi.neg_apply, uniformGrowth_apply]
    linarith
  have hD : (-(B * Matrix.diagonal (fun _ ↦ (1 : ℝ)) +
      Matrix.diagonal (fun _ ↦ (1 : ℝ)) * Bᵀ)).PosDef :=
    goh_diag_one_posDef_of_symm_neg_posDef hB_symm hB_pd
  obtain ⟨_, hpart2, _, hJ, hstab, hloc, hgas, _, hconv⟩ :=
    Dynamics.goh_globalAttractivity r B xStar (fun _ ↦ 1) hx_pos hBx (fun _ ↦ zero_lt_one) hD
  have hglob_sol : ∀ x₀ : Fin np ⊕ Fin na → ℝ, (∀ i, 0 < x₀ i) →
      ∃ x : ℝ → Fin np ⊕ Fin na → ℝ,
        ODE.IsGlobalForwardODESol (lvNetField A c m 1) {z | ∀ i, 0 < z i} x₀ x ∧
        (∀ y : ℝ → Fin np ⊕ Fin na → ℝ,
          ODE.IsGlobalForwardODESol (lvNetField A c m 1) Set.univ x₀ y →
          Set.EqOn y x (Set.Ici 0)) ∧
        Tendsto x atTop (𝓝 xStar) := fun x₀ hx₀ ↦ by
    obtain ⟨x, hx, _, huniq⟩ := hpart2 x₀ hx₀
    exact ⟨x, hx, huniq, hconv x (hx.apply_zero ▸ hx₀) hx.2.2⟩
  refine ⟨hB_unit, hBsub_unit, heq, hJ, hstab, hloc, hgas, hglob_sol,
    fun yStar hy_nonneg hy_stab ↦ ?_⟩
  by_contra hne
  exact not_isLyapunovStable_of_ne_of_globalAttr
    (fun x₀ hx₀ ↦ by
      obtain ⟨x, hx, _, hx_lim⟩ := hglob_sol x₀ hx₀
      exact ⟨x, hx, hx_lim⟩)
    hy_nonneg hne hy_stab

/-- **Small-mutualism persistence of global attractivity**: for any matrix `A` and `0 ≤ c < 1`,
there exists `m₀ > 0` such that whenever `|m| < m₀`, `-(bipartiteInteractionMatrix A c m)` is
positive definite, `bipartiteInteractionMatrix A c m` is invertible, and its full-coexistence
equilibrium `faceEquilibrium (bipartiteInteractionMatrix A c m) ∅` is strictly positive, Hurwitz
stable, nonlinearly Lyapunov stable, locally asymptotically stable, locally exponentially
attracting, and globally asymptotically stable in `ℝ^(np+na)_{>0}`. -/
theorem exists_pos_small_mutualism_globalAttr {np na : ℕ} (A : Matrix (Fin np) (Fin na) ℝ)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    ∃ m₀ > (0 : ℝ), ∀ m : ℝ, |m| < m₀ →
      let B := bipartiteInteractionMatrix A c m
      let r := uniformGrowth np na 1
      let xStar := faceEquilibrium B ∅
      (-B).PosDef ∧
      IsUnit B ∧
      IsUnit (survivingMatrix B ∅) ∧
      (∀ i, 0 < xStar i) ∧
      Dynamics.IsLotkaVolterraEquilibrium r B xStar ∧
      (Dynamics.lotkaVolterraJacobian r B xStar).IsHurwitzStable ∧
      ODE.IsLyapunovStable (lvNetField A c m 1) xStar ∧
      ODE.IsLocallyAsymptoticallyStable (lvNetField A c m 1) xStar ∧
      ODE.IsGloballyAsymptoticallyStableIn (lvNetField A c m 1) {z | ∀ i, 0 < z i} xStar ∧
      (∀ ρ > (0 : ℝ), ∃ δ ∈ Set.Ioo (0 : ℝ) ρ, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
        ∀ y : ℝ → Fin np ⊕ Fin na → ℝ, ContinuousOn y (Set.Ici 0) →
          (∀ t ∈ Set.Ici (0 : ℝ),
            HasDerivWithinAt y (lvNetField A c m 1 (y t)) (Set.Ici 0) t) →
          ‖y 0 - xStar‖ < δ →
          ∀ t ≥ (0 : ℝ), ‖y t - xStar‖ < ρ ∧
            ‖y t - xStar‖ ≤ K * Real.exp (-α * t) * ‖y 0 - xStar‖) ∧
      (∀ x₀ : Fin np ⊕ Fin na → ℝ, (∀ i, 0 < x₀ i) →
        ∃ x : ℝ → Fin np ⊕ Fin na → ℝ,
          ODE.IsGlobalForwardODESol (lvNetField A c m 1) {z | ∀ i, 0 < z i} x₀ x ∧
          (∀ y : ℝ → Fin np ⊕ Fin na → ℝ,
            ODE.IsGlobalForwardODESol (lvNetField A c m 1) Set.univ x₀ y →
            Set.EqOn y x (Set.Ici 0)) ∧
          Tendsto x atTop (𝓝 xStar)) ∧
      (∀ x : ℝ → Fin np ⊕ Fin na → ℝ, (∀ i, 0 < x 0 i) →
        (∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt x (lvNetField A c m 1 (x t)) (Set.Ici 0) t) →
        Tendsto x atTop (𝓝 xStar)) := by
  let Bfn : ℝ → Matrix (Fin np ⊕ Fin na) (Fin np ⊕ Fin na) ℝ := bipartiteInteractionMatrix A c
  let S := {i : Fin np ⊕ Fin na // i ∉ (∅ : Finset (Fin np ⊕ Fin na))}
  let Bsub : ℝ → Matrix S S ℝ := fun m ↦ survivingMatrix (Bfn m) ∅
  have hB_cont : Continuous Bfn := continuous_bipartiteInteractionMatrix A c
  have hopen_pos : IsOpen {M : Matrix (Fin np ⊕ Fin na) (Fin np ⊕ Fin na) ℝ |
      ∀ x : Fin np ⊕ Fin na → ℝ, x ≠ 0 → 0 < x ⬝ᵥ M *ᵥ x} := by
    simpa only [RCLike.re_to_real, star_trivial] using
      TauCeti.isOpen_setOfPred_re_dotProduct_pos (ι := Fin np ⊕ Fin na) (𝕜 := ℝ)
  have h0_mem : -Bfn 0 ∈ {M : Matrix (Fin np ⊕ Fin na) (Fin np ⊕ Fin na) ℝ |
      ∀ x : Fin np ⊕ Fin na → ℝ, x ≠ 0 → 0 < x ⬝ᵥ M *ᵥ x} := fun x hx ↦ by
    have h := (posDef_neg_bipartiteInteractionMatrix_zero_m A hc0 hc1).dotProduct_mulVec_pos hx
    rwa [star_trivial] at h
  have hev_posDef : ∀ᶠ m in 𝓝 (0 : ℝ), (-Bfn m).PosDef := by
    have hev : ∀ᶠ m in 𝓝 (0 : ℝ),
        ∀ x : Fin np ⊕ Fin na → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (-Bfn m) *ᵥ x :=
      (hopen_pos.preimage hB_cont.neg).mem_nhds h0_mem
    filter_upwards [hev] with m hm
    exact Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.isHermitian_iff_isSymm.mpr (isSymm_bipartiteInteractionMatrix A c m).neg)
      fun x hx ↦ by simpa only [star_trivial] using hm x hx
  have hBsub_cont : Continuous Bsub :=
    continuous_matrix fun i j ↦ (hB_cont.matrix_elem i.1 j.1)
  have hB0_pd : (-(Bfn 0)).PosDef := posDef_neg_bipartiteInteractionMatrix_zero_m A hc0 hc1
  have hBsub0_unit : IsUnit (Bsub 0) :=
    isUnit_of_neg_posDef (hB0_pd.submatrix Subtype.val_injective)
  have hBsub_det0 : (Bsub 0).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp hBsub0_unit).ne_zero
  have hev_face_pos : ∀ᶠ m in 𝓝 (0 : ℝ), ∀ i : Fin np ⊕ Fin na,
      0 < faceEquilibrium (Bfn m) ∅ i := by
    rw [eventually_all]
    intro i
    let f_i : ℝ → ℝ := fun m ↦ -(((Bsub m)⁻¹ *ᵥ (fun _ ↦ 1)) ⟨i, Finset.notMem_empty i⟩)
    have hf_eq_sum : f_i = fun m ↦ -∑ l : S, (Bsub m)⁻¹ ⟨i, Finset.notMem_empty i⟩ l := by
      ext m; simp [f_i, Matrix.mulVec, dotProduct]
    have hf_cont : ContinuousAt f_i 0 := by
      rw [hf_eq_sum]
      exact (tendsto_finsetSum Finset.univ fun l _ ↦
        hBsub_cont.continuousAt.matrix_inv_apply hBsub_det0 ⟨i, Finset.notMem_empty i⟩ l).neg
    have hf0 : 0 < f_i 0 := by
      have hBx0 : ∀ k ∉ (∅ : Finset (Fin np ⊕ Fin na)),
          1 + (Bfn 0 *ᵥ noMutualismInteriorEq np na c) k = 0 := fun k _ ↦ by
        have hk := congrFun
          (bipartiteInteractionMatrix_zero_m_mulVec_noMutualismInteriorEq A hc0 hc1) k
        rw [Pi.neg_apply, uniformGrowth_apply] at hk
        linarith
      have hface0 : noMutualismInteriorEq np na c = faceEquilibrium (Bfn 0) ∅ :=
        eq_faceEquilibrium_of_isUnit_of_one_add_mulVec_eq_zero hBsub0_unit
          (fun _ hk ↦ (Finset.notMem_empty _ hk).elim) hBx0
      have h0eq : f_i 0 = faceEquilibrium (Bfn 0) ∅ i :=
        (faceEquilibrium_apply_notMem (Bfn 0) ∅ (Finset.notMem_empty i)).symm
      rw [h0eq, ← hface0]
      exact noMutualismInteriorEq_pos hc0 hc1 i
    have hev_i : ∀ᶠ m in 𝓝 (0 : ℝ), 0 < f_i m := hf_cont.eventually (Ioi_mem_nhds hf0)
    filter_upwards [hev_i] with m hm
    rwa [faceEquilibrium_apply_notMem (Bfn m) ∅ (Finset.notMem_empty i)]
  obtain ⟨m₀, hm₀_pos, hm₀⟩ := Metric.eventually_nhds_iff.mp (hev_posDef.and hev_face_pos)
  refine ⟨m₀, hm₀_pos, fun m hm ↦ ?_⟩
  have hdist : dist m (0 : ℝ) < m₀ := by simpa only [Real.dist_eq, sub_zero] using hm
  obtain ⟨hB_pd, hx_pos⟩ := hm₀ hdist
  have hB_symm : (Bfn m).IsSymm := isSymm_bipartiteInteractionMatrix A c m
  have hB_unit : IsUnit (Bfn m) := isUnit_of_neg_posDef hB_pd
  have hBsub_unit : IsUnit (survivingMatrix (Bfn m) ∅) :=
    isUnit_of_neg_posDef (hB_pd.submatrix Subtype.val_injective)
  have heq : Dynamics.IsLotkaVolterraEquilibrium (uniformGrowth np na 1) (Bfn m)
      (faceEquilibrium (Bfn m) ∅) :=
    isLotkaVolterraEquilibrium_faceEquilibrium_of_isUnit hBsub_unit
  have hBx : Bfn m *ᵥ faceEquilibrium (Bfn m) ∅ = -uniformGrowth np na 1 := by
    ext i
    have h1 := one_add_mulVec_faceEquilibrium_eq_zero_of_notMem hBsub_unit (Finset.notMem_empty i)
    rw [Pi.neg_apply, uniformGrowth_apply]
    linarith
  have hD : (-(Bfn m * Matrix.diagonal (fun _ ↦ (1 : ℝ)) +
      Matrix.diagonal (fun _ ↦ (1 : ℝ)) * (Bfn m)ᵀ)).PosDef :=
    goh_diag_one_posDef_of_symm_neg_posDef hB_symm hB_pd
  obtain ⟨_, hpart2, _, hJ, hstab, hloc, hgas, hexp, hconv⟩ :=
    Dynamics.goh_globalAttractivity (uniformGrowth np na 1) (Bfn m) (faceEquilibrium (Bfn m) ∅)
      (fun _ ↦ 1) hx_pos hBx (fun _ ↦ zero_lt_one) hD
  refine ⟨hB_pd, hB_unit, hBsub_unit, hx_pos, heq, hJ, hstab, hloc, hgas, hexp,
    fun x₀ hx₀ ↦ ?_, hconv⟩
  obtain ⟨x, hx, _, huniq⟩ := hpart2 x₀ hx₀
  exact ⟨x, hx, huniq, hconv x (hx.apply_zero ▸ hx₀) hx.2.2⟩

/-- **Uniqueness of the Lyapunov-stable feasible equilibrium in the weak-mutualism regime**: for
any `A` and `0 ≤ c < 1`, there exists `m₀ > 0` such that for all `|m| < m₀`, the full-coexistence
equilibrium `faceEquilibrium (bipartiteInteractionMatrix A c m) ∅` is the unique Lyapunov-stable
feasible state (and hence no multistability of feasible equilibria can occur). -/
theorem exists_pos_small_mutualism_no_other_lyapunovStable {np na : ℕ}
    (A : Matrix (Fin np) (Fin na) ℝ) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    ∃ m₀ > (0 : ℝ), ∀ m : ℝ, |m| < m₀ →
      let B := bipartiteInteractionMatrix A c m
      let r := uniformGrowth np na 1
      let xStar := faceEquilibrium B ∅
      (∀ i, 0 < xStar i) ∧
      Dynamics.IsLotkaVolterraEquilibrium r B xStar ∧
      ODE.IsLyapunovStable (lvNetField A c m 1) xStar ∧
      ∀ yStar : Fin np ⊕ Fin na → ℝ, (∀ i, 0 ≤ yStar i) →
        ODE.IsLyapunovStable (lvNetField A c m 1) yStar → yStar = xStar := by
  obtain ⟨m₀, hm₀_pos, hm₀⟩ := exists_pos_small_mutualism_globalAttr A hc0 hc1
  refine ⟨m₀, hm₀_pos, fun m hm ↦ ?_⟩
  obtain ⟨hB_pd, _, _, hx_pos, _⟩ := hm₀ m hm
  obtain ⟨_, _, heq, _, hstab, _, _, _, huniq⟩ :=
    globalAttr_and_no_multistability_of_neg_posDef_of_pos hB_pd hx_pos
  exact ⟨hx_pos, heq, hstab, huniq⟩

end GlobalAttractivity

end Papers.arxiv_2406_06897
