module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alice Petrov, "The Essence of de Rham
   Cohomology", arXiv:2411.06296, https://arxiv.org/abs/2411.06296. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Manifold.DeRham.PoincareDuality
public import PaperLib.Geometry.Manifold.DeRham.PoincareDualityCorollaries
public import PaperLib.Geometry.Manifold.DeRham.PoincarePairing
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.LinearAlgebra.Dual.Defs
public import TauCeti.Geometry.Manifold.DeRham.Basic
public import TauCeti.Geometry.Manifold.DeRham.Circle
public import TauCeti.Geometry.Manifold.DeRham.CompactSupport
public import TauCeti.Geometry.Manifold.DeRham.PoincarePairing
public import TauCeti.Geometry.Manifold.Instances.Sigma
public import TauCeti.Geometry.Manifold.Orientation.Basic

import PaperLib.Geometry.Manifold.DeRham.CompactFiniteDimensional
import PaperLib.Geometry.Manifold.DeRham.DisjointUnion
import Mathlib.Algebra.DirectSum.Finsupp
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.ErdosKaplansky
import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.Geometry.Manifold.DeRham.DegreeZero
import TauCeti.Geometry.Manifold.DeRham.NormedSpace

/-!
# Poincaré Duality and Compact / Connected Consequences

This module formalizes Section 2.3 (`sections/tools/poincare_duality.tex`) and Section 3.3
(`sections/proofs/poincare_duality_proof.tex`) of Alice Petrov, *The Essence of de Rham
Cohomology* (`arXiv:2411.06296`), using canonical manifold, orientation, Poincaré pairing, and
cohomology carriers from `Mathlib`, `TauCeti`, and `PaperLib` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2411_06296.poincare_pairing_bilinear`, `poincare_pairing_mk`,
  `poincare_pairing_bilinear_sub`: the natural bilinear Poincaré pairing
  `H^k(M) →ₗ[ℝ] H^l_c(M) →ₗ[ℝ] ℝ` (`k + l = dim M`) induced by `(φ, ψ) ↦ ∫_M φ ∧ ψ`.
* `Papers.arxiv_2411_06296.compact_deRhamCohomology_finiteDimensional`,
  `compact_oriented_finiteDimensional`, `compact_poincare_duality`, `compact_betti_symmetry`:
  finite-dimensionality of `H^k(M)` and `H^{n-k}_c(M)` on compact oriented manifolds, compact
  Poincaré duality `H^k(M) ≃ₗ[ℝ] H^l(M)^*`, and Betti number symmetry.
* `Papers.arxiv_2411_06296.thm_3_3_poincare_duality`, `thm_3_3_poincare_duality_int`:
  Theorem 3.3 (Poincaré duality) in complementary `ℕ`-degrees and for all `k : ℤ`, together with
  vanishing lemmas for `k < 0` and `k > dim M`.
* `Papers.arxiv_2411_06296.dual_directSum_equiv_pi_dual`,
  `reverse_poincare_duality_not_surjective`, `reverse_poincare_duality_no_linear_equiv`:
  the dual-of-direct-sum isomorphism and failure of reverse Poincaré duality
  `H^n_c(M) ≅ H^0(M)^*` on `Σ _ : ℕ, E`, including the strict Erdős–Kaplansky rank gap on
  `Σ _ : ℕ, ℝ`.
* `Papers.arxiv_2411_06296.cor_3_3_1_connected_compact_support`,
  `cor_3_3_1_compact_connected`: Corollary 3.3.1 characterizing top-degree cohomology
  `H^n_c(M) ≃ₗ[ℝ] ℝ` and `H^n(M) ≃ₗ[ℝ] ℝ` for connected and compact connected oriented manifolds,
  instantiated on `Circle` and `ℝ`.

## Source correspondence

- `sections/proofs/poincare_duality_proof.tex`: natural bilinear
  pairing `H^k(M) × H^{n-k}_c(M) → ℝ`, finite-dimensionality on compact oriented manifolds, and
  reduction to the linear map `H^k(M) → H^{n-k}_c(M)^*`.
- `sections/tools/poincare_duality.tex`: Theorem 3.3 (Poincaré
  duality `H^k(M) ≅ H^{n-k}_c(M)^*` for `k ∈ ℤ`), the non-symmetry remark
  (`H^k_c(M) ≅ H^{n-k}(M)^*` fails in general), and Corollary 3.3.1 (connected and compact
  connected oriented manifolds).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2411_06296

open Set TopologicalSpace Topology TauCeti Manifold.DeRham
open scoped ContDiff DirectSum Manifold

/-! ### Natural Bilinear Pairing and Compact Finite-Dimensionality -/

section PoincarePairingAndCompact

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The natural bilinear Poincaré pairing `H^k(M) →ₗ[ℝ] H^l_c(M) →ₗ[ℝ] ℝ` on an oriented
boundaryless Hausdorff σ-compact `C^∞` manifold of dimension `k + l`, given by integration of
the wedge product `([φ], [ψ]) ↦ ∫_M φ ∧ ψ`. -/
def poincare_pairing_bilinear [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
    {k l : ℕ} (o : Manifold.Orientation I M (Fin (k + l))) :
    deRhamCohomology I M k →ₗ[ℝ] compactlySupportedDeRhamCohomology I M l →ₗ[ℝ] ℝ :=
  TauCeti.poincarePairing I M o

/-- Unapplied definitional equation for `poincare_pairing_bilinear`. -/
theorem poincare_pairing_bilinear_def [BoundarylessManifold I M] [T2Space M]
    [SigmaCompactSpace M] {k l : ℕ} (o : Manifold.Orientation I M (Fin (k + l))) :
    poincare_pairing_bilinear o = TauCeti.poincarePairing I M o := by
  rw [poincare_pairing_bilinear]

/-- Evaluation of `poincare_pairing_bilinear` as the integral of the cohomology wedge product. -/
theorem poincare_pairing_bilinear_apply [BoundarylessManifold I M] [T2Space M]
    [SigmaCompactSpace M] {k l : ℕ} (o : Manifold.Orientation I M (Fin (k + l)))
    (x : deRhamCohomology I M k) (y : compactlySupportedDeRhamCohomology I M l) :
    poincare_pairing_bilinear o x y =
      compactlySupportedDeRhamCohomology.integral o
        (compactlySupportedDeRhamCohomology.wedge I M k l x y) := by
  rw [poincare_pairing_bilinear_def, TauCeti.poincarePairing_apply]

/-- Evaluation of the Poincaré pairing on cohomology representatives `([φ], [ψ])` as the
top-form integral `∫_M φ ∧ ψ`. -/
@[simp]
theorem poincare_pairing_mk [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
    {k l : ℕ} (o : Manifold.Orientation I M (Fin (k + l)))
    (φ : closedForms I M k) (ψ : compactlySupportedClosedForms I M l) :
    poincare_pairing_bilinear o (deRhamCohomology.mk I k φ)
        (compactlySupportedDeRhamCohomology.mk I l ψ) =
      integralTopForm o (RoughForm.wedge φ.1.1 ψ.1.1) := by
  rw [poincare_pairing_bilinear_def, TauCeti.poincarePairing_mk]

/-- Pairing a constant degree-`0` class `[r]` with `y ∈ H^l_c(M)` yields `r * ∫_M y`. -/
theorem poincare_pairing_const [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
    {l : ℕ} (o : Manifold.Orientation I M (Fin (0 + l))) (r : ℝ)
    (y : compactlySupportedDeRhamCohomology I M l) :
    poincare_pairing_bilinear o (deRhamCohomology.const I M r) y =
      r * compactlySupportedDeRhamCohomology.integral (o.reindex (finCongr (zero_add l))) y := by
  rw [poincare_pairing_bilinear_def]
  exact Manifold.DeRham.poincarePairing_const o r y

/-- The natural bilinear Poincaré pairing indexed by dimension `n` and degree `k ≤ n`:
`H^k(M) →ₗ[ℝ] H_c^{n - k}(M) →ₗ[ℝ] ℝ`. -/
def poincare_pairing_bilinear_sub [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
    {n k : ℕ} (hk : k ≤ n) (o : Manifold.Orientation I M (Fin n)) :
    deRhamCohomology I M k →ₗ[ℝ] compactlySupportedDeRhamCohomology I M (n - k) →ₗ[ℝ] ℝ :=
  poincare_pairing_bilinear (o.reindex (finCongr (by omega : n = k + (n - k))))

/-- Unapplied definitional equation for `poincare_pairing_bilinear_sub`. -/
theorem poincare_pairing_bilinear_sub_def [BoundarylessManifold I M] [T2Space M]
    [SigmaCompactSpace M] {n k : ℕ} (hk : k ≤ n) (o : Manifold.Orientation I M (Fin n)) :
    poincare_pairing_bilinear_sub hk o =
      poincare_pairing_bilinear (o.reindex (finCongr (by omega : n = k + (n - k)))) := by
  rw [poincare_pairing_bilinear_sub]

/-- Evaluation of `poincare_pairing_bilinear_sub` on cohomology classes. -/
theorem poincare_pairing_bilinear_sub_apply [BoundarylessManifold I M] [T2Space M]
    [SigmaCompactSpace M] {n k : ℕ} (hk : k ≤ n) (o : Manifold.Orientation I M (Fin n))
    (x : deRhamCohomology I M k) (y : compactlySupportedDeRhamCohomology I M (n - k)) :
    poincare_pairing_bilinear_sub hk o x y =
      poincare_pairing_bilinear (o.reindex (finCongr (by omega : n = k + (n - k)))) x y := by
  rw [poincare_pairing_bilinear_sub_def]

/-- On any compact Hausdorff finite-dimensional `C^∞` manifold `M`, every de Rham cohomology
group `H^k(M)` is finite-dimensional over `ℝ`. -/
theorem compact_deRhamCohomology_finiteDimensional [T2Space M] [CompactSpace M] (k : ℕ) :
    Module.Finite ℝ (deRhamCohomology I M k) :=
  Manifold.DeRham.finiteDimensional_deRhamCohomology_of_compact I k

/-- **Finite-dimensionality on compact oriented manifolds**: on a compact, oriented,
boundaryless, Hausdorff, finite-dimensional `n`-manifold `M`, both `H^k(M)` and `H_c^{n-k}(M)`
are finite-dimensional over `ℝ`. -/
theorem compact_oriented_finiteDimensional [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
    {n : ℕ} (o : Manifold.Orientation I M (Fin n)) (k : ℕ) :
    Module.Finite ℝ (deRhamCohomology I M k) ∧
      Module.Finite ℝ (compactlySupportedDeRhamCohomology I M (n - k)) := by
  have hk : Module.Finite ℝ (deRhamCohomology I M k) :=
    Manifold.DeRham.finiteDimensional_of_compact_oriented o k
  have hnk : Module.Finite ℝ (deRhamCohomology I M (n - k)) :=
    Manifold.DeRham.finiteDimensional_of_compact_oriented o (n - k)
  let e : compactlySupportedDeRhamCohomology I M (n - k) ≃ₗ[ℝ] deRhamCohomology I M (n - k) :=
    LinearEquiv.ofBijective (compactlySupportedDeRhamCohomology.toDeRhamCohomology I M (n - k))
      (compactlySupportedDeRhamCohomology.toDeRhamCohomology_bijective I (n - k))
  exact ⟨hk, Module.Finite.equiv e.symm⟩

/-- **Compact Poincaré duality**: for a compact, oriented, boundaryless, Hausdorff,
finite-dimensional `C^∞` manifold `M` of dimension `k + l`, `H^k(M) ≃ₗ[ℝ] Module.Dual ℝ (H^l(M))`.
-/
def compact_poincare_duality [BoundarylessManifold I M] [T2Space M] [CompactSpace M] {k l : ℕ}
    (o : Manifold.Orientation I M (Fin (k + l))) :
    deRhamCohomology I M k ≃ₗ[ℝ] Module.Dual ℝ (deRhamCohomology I M l) :=
  Manifold.DeRham.poincareDualityCompactEquiv o

/-- Unapplied definitional equation for `compact_poincare_duality`. -/
theorem compact_poincare_duality_def [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
    {k l : ℕ} (o : Manifold.Orientation I M (Fin (k + l))) :
    compact_poincare_duality o = Manifold.DeRham.poincareDualityCompactEquiv o := by
  rw [compact_poincare_duality]

/-- Compatibility of `compact_poincare_duality` with `toDeRhamCohomology` and the Poincaré
pairing. -/
@[simp]
theorem compact_poincare_duality_toDeRhamCohomology [BoundarylessManifold I M] [T2Space M]
    [CompactSpace M] {k l : ℕ} (o : Manifold.Orientation I M (Fin (k + l)))
    (c : deRhamCohomology I M k) (d : compactlySupportedDeRhamCohomology I M l) :
    compact_poincare_duality o c (compactlySupportedDeRhamCohomology.toDeRhamCohomology I M l d) =
      poincare_pairing_bilinear o c d := by
  rw [compact_poincare_duality_def, poincare_pairing_bilinear_def]
  exact Manifold.DeRham.poincareDualityCompactEquiv_toDeRhamCohomology o c d

/-- Evaluation of `compact_poincare_duality` on cohomology representatives `([φ], [ψ])`. -/
theorem compact_poincare_duality_mk [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
    {k l : ℕ} (o : Manifold.Orientation I M (Fin (k + l)))
    (φ : closedForms I M k) (ψ : closedForms I M l) :
    compact_poincare_duality o (deRhamCohomology.mk I k φ) (deRhamCohomology.mk I l ψ) =
      integralTopForm o (RoughForm.wedge φ.1.1 ψ.1.1) := by
  rw [compact_poincare_duality_def]
  exact Manifold.DeRham.poincareDualityCompactEquiv_mk o φ ψ

/-- **Symmetry of Betti numbers**: on a compact, oriented, boundaryless, Hausdorff,
finite-dimensional `C^∞` manifold `M` of dimension `k + l`,
`dim_ℝ H^k(M) = dim_ℝ H^l(M)`. -/
theorem compact_betti_symmetry [BoundarylessManifold I M] [T2Space M] [CompactSpace M] {k l : ℕ}
    (o : Manifold.Orientation I M (Fin (k + l))) :
    Module.finrank ℝ (deRhamCohomology I M k) = Module.finrank ℝ (deRhamCohomology I M l) :=
  Manifold.DeRham.finrank_deRhamCohomology_eq_complementary o

end PoincarePairingAndCompact

/-! ### Theorem 3.3: Poincaré Duality -/

section PoincareDualityTheorem

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

/-- **Theorem 3.3 (Poincaré Duality, complementary `ℕ`-degrees)**: for an oriented, boundaryless,
Hausdorff, σ-compact, finite-dimensional `C^∞` manifold `M` of dimension `k + l`, the Poincaré
pairing induces a linear isomorphism `H^k(M) ≃ₗ[ℝ] Module.Dual ℝ (H^l_c(M))`. -/
def thm_3_3_poincare_duality {k l : ℕ} (o : Manifold.Orientation I M (Fin (k + l))) :
    deRhamCohomology I M k ≃ₗ[ℝ] Module.Dual ℝ (compactlySupportedDeRhamCohomology I M l) :=
  Manifold.DeRham.poincareDualityEquiv o

/-- Unapplied definitional equation for `thm_3_3_poincare_duality`. -/
theorem thm_3_3_poincare_duality_def {k l : ℕ} (o : Manifold.Orientation I M (Fin (k + l))) :
    thm_3_3_poincare_duality o = Manifold.DeRham.poincareDualityEquiv o := by
  rw [thm_3_3_poincare_duality]

/-- Applying `thm_3_3_poincare_duality o` to a class `c ∈ H^k(M)` gives the linear functional
`poincare_pairing_bilinear o c` on `H^l_c(M)`. -/
@[simp]
theorem thm_3_3_poincare_duality_apply {k l : ℕ} (o : Manifold.Orientation I M (Fin (k + l)))
    (c : deRhamCohomology I M k) :
    thm_3_3_poincare_duality o c = poincare_pairing_bilinear o c := by
  rw [thm_3_3_poincare_duality_def, poincare_pairing_bilinear_def,
    Manifold.DeRham.poincareDualityEquiv_apply]

/-- Evaluation of `thm_3_3_poincare_duality` on representatives `([φ], [ψ])` equals
`∫_M φ ∧ ψ`. -/
theorem thm_3_3_poincare_duality_mk {k l : ℕ} (o : Manifold.Orientation I M (Fin (k + l)))
    (φ : closedForms I M k) (ψ : compactlySupportedClosedForms I M l) :
    thm_3_3_poincare_duality o (deRhamCohomology.mk I k φ)
        (compactlySupportedDeRhamCohomology.mk I l ψ) =
      integralTopForm o (RoughForm.wedge φ.1.1 ψ.1.1) := by
  rw [thm_3_3_poincare_duality_apply, poincare_pairing_mk]

/-- The natural Poincaré pairing map `H^k(M) →ₗ[ℝ] Module.Dual ℝ (H^l_c(M))` is bijective. -/
theorem thm_3_3_poincare_duality_bijective {k l : ℕ}
    (o : Manifold.Orientation I M (Fin (k + l))) :
    Function.Bijective (poincare_pairing_bilinear o) := by
  rw [poincare_pairing_bilinear_def]
  exact Manifold.DeRham.poincarePairing_bijective o

/-- **Theorem 3.3 (Poincaré Duality, `ℕ`-subtraction indexing `k ≤ n`)**: for an oriented,
boundaryless, Hausdorff, σ-compact, finite-dimensional `C^∞` `n`-manifold `M` and `k ≤ n`,
`H^k(M) ≃ₗ[ℝ] Module.Dual ℝ (H^{n - k}_c(M))`. -/
def thm_3_3_poincare_duality_sub {n k : ℕ} (hk : k ≤ n) (o : Manifold.Orientation I M (Fin n)) :
    deRhamCohomology I M k ≃ₗ[ℝ]
      Module.Dual ℝ (compactlySupportedDeRhamCohomology I M (n - k)) :=
  Manifold.DeRham.poincareDualityEquiv (o.reindex (finCongr (by omega : n = k + (n - k))))

/-- Unapplied definitional equation for `thm_3_3_poincare_duality_sub`. -/
theorem thm_3_3_poincare_duality_sub_def {n k : ℕ} (hk : k ≤ n)
    (o : Manifold.Orientation I M (Fin n)) :
    thm_3_3_poincare_duality_sub hk o =
      Manifold.DeRham.poincareDualityEquiv (o.reindex (finCongr (by omega : n = k + (n - k)))) := by
  rw [thm_3_3_poincare_duality_sub]

/-- Applying `thm_3_3_poincare_duality_sub hk o` gives `poincare_pairing_bilinear_sub hk o c`. -/
@[simp]
theorem thm_3_3_poincare_duality_sub_apply {n k : ℕ} (hk : k ≤ n)
    (o : Manifold.Orientation I M (Fin n)) (c : deRhamCohomology I M k) :
    thm_3_3_poincare_duality_sub hk o c = poincare_pairing_bilinear_sub hk o c := by
  rw [thm_3_3_poincare_duality_sub_def, poincare_pairing_bilinear_sub_def,
    poincare_pairing_bilinear_def, Manifold.DeRham.poincareDualityEquiv_apply]

/-- **Theorem 3.3 (Poincaré Duality, `ℤ`-graded)**: for an oriented, boundaryless, Hausdorff,
σ-compact, finite-dimensional `C^∞` `n`-manifold `M` and every integer `k : ℤ`,
`H^k(M) ≃ₗ[ℝ] Module.Dual ℝ (H^{n - k}_c(M))`. -/
def thm_3_3_poincare_duality_int {n : ℕ} (o : Manifold.Orientation I M (Fin n)) (k : ℤ) :
    Manifold.DeRham.deRhamCohomologyInt I M k ≃ₗ[ℝ]
      Module.Dual ℝ (Manifold.DeRham.csDeRhamCohomologyInt I M ((n : ℤ) - k)) :=
  Manifold.DeRham.poincareDualityEquivInt o k

/-- Unapplied definitional equation for `thm_3_3_poincare_duality_int`. -/
theorem thm_3_3_poincare_duality_int_def {n : ℕ} (o : Manifold.Orientation I M (Fin n))
    (k : ℤ) :
    thm_3_3_poincare_duality_int o k = Manifold.DeRham.poincareDualityEquivInt o k := by
  rw [thm_3_3_poincare_duality_int]

end PoincareDualityTheorem

section IntVanishing

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- In negative integer degrees `k < 0`, `ℤ`-graded de Rham cohomology vanishes. -/
theorem deRhamCohomologyInt_subsingleton_of_lt_zero {k : ℤ} (hk : k < 0) :
    Subsingleton (Manifold.DeRham.deRhamCohomologyInt I M k) := by
  cases k with
  | ofNat m => change (m : ℤ) < 0 at hk; exact absurd hk (by omega)
  | negSucc _ => change Subsingleton PUnit; infer_instance

/-- In negative integer degrees `k < 0`, `ℤ`-graded compactly supported de Rham cohomology
vanishes. -/
theorem csDeRhamCohomologyInt_subsingleton_of_lt_zero {k : ℤ} (hk : k < 0) :
    Subsingleton (Manifold.DeRham.csDeRhamCohomologyInt I M k) := by
  cases k with
  | ofNat m => change (m : ℤ) < 0 at hk; exact absurd hk (by omega)
  | negSucc _ => change Subsingleton PUnit; infer_instance

variable [FiniteDimensional ℝ E]

/-- Above the manifold dimension `(n : ℤ) < k`, `ℤ`-graded de Rham cohomology vanishes. -/
theorem deRhamCohomologyInt_subsingleton_of_dim_lt {n : ℕ}
    (o : Manifold.Orientation I M (Fin n)) {k : ℤ} (hk : (n : ℤ) < k) :
    Subsingleton (Manifold.DeRham.deRhamCohomologyInt I M k) := by
  cases k with
  | ofNat m =>
    change (n : ℤ) < (m : ℤ) at hk
    have hcard : n = Module.finrank ℝ E := by simpa only [Fintype.card_fin] using o.card_eq
    exact TauCeti.subsingleton_deRhamCohomology_of_finrank_lt I M (by omega)
  | negSucc _ => exact absurd hk (by omega)

/-- Above the manifold dimension `(n : ℤ) < k`, `ℤ`-graded compactly supported de Rham cohomology
vanishes. -/
theorem csDeRhamCohomologyInt_subsingleton_of_dim_lt {n : ℕ}
    (o : Manifold.Orientation I M (Fin n)) {k : ℤ} (hk : (n : ℤ) < k) :
    Subsingleton (Manifold.DeRham.csDeRhamCohomologyInt I M k) := by
  cases k with
  | ofNat m =>
    change (n : ℤ) < (m : ℤ) at hk
    have hcard : n = Module.finrank ℝ E := by simpa only [Fintype.card_fin] using o.card_eq
    exact TauCeti.subsingleton_compactlySupportedDeRhamCohomology_of_finrank_lt I M (by omega)
  | negSucc _ => exact absurd hk (by omega)

private theorem subsingleton_dual_of_subsingleton {V : Type*} [AddCommGroup V] [Module ℝ V]
    (hV : Subsingleton V) : Subsingleton (Module.Dual ℝ V) :=
  subsingleton_of_forall_eq 0 fun f ↦ LinearMap.ext fun y ↦ by
    rw [@Subsingleton.elim _ hV y 0, map_zero, LinearMap.zero_apply]

/-- Vanishing branch of `ℤ`-graded Poincaré duality for `k < 0`: both `H^k(M)` and
`H^{n - k}_c(M)` (hence its dual) vanish, since `n - k > n`. -/
theorem thm_3_3_poincare_duality_int_vanishing_neg {n : ℕ}
    (o : Manifold.Orientation I M (Fin n)) {k : ℤ} (hk : k < 0) :
    Subsingleton (Manifold.DeRham.deRhamCohomologyInt I M k) ∧
      Subsingleton (Manifold.DeRham.csDeRhamCohomologyInt I M ((n : ℤ) - k)) ∧
      Subsingleton (Module.Dual ℝ (Manifold.DeRham.csDeRhamCohomologyInt I M ((n : ℤ) - k))) :=
  let h2 := csDeRhamCohomologyInt_subsingleton_of_dim_lt o (by omega : (n : ℤ) < (n : ℤ) - k)
  ⟨deRhamCohomologyInt_subsingleton_of_lt_zero hk, h2, subsingleton_dual_of_subsingleton h2⟩

/-- Vanishing branch of `ℤ`-graded Poincaré duality above dimension `(n : ℤ) < k`: both `H^k(M)`
and `H^{n - k}_c(M)` (hence its dual) vanish, since `n - k < 0`. -/
theorem thm_3_3_poincare_duality_int_vanishing_above_dim {n : ℕ}
    (o : Manifold.Orientation I M (Fin n)) {k : ℤ} (hk : (n : ℤ) < k) :
    Subsingleton (Manifold.DeRham.deRhamCohomologyInt I M k) ∧
      Subsingleton (Manifold.DeRham.csDeRhamCohomologyInt I M ((n : ℤ) - k)) ∧
      Subsingleton (Module.Dual ℝ (Manifold.DeRham.csDeRhamCohomologyInt I M ((n : ℤ) - k))) :=
  let h2 := csDeRhamCohomologyInt_subsingleton_of_lt_zero (I := I) (M := M)
    (by omega : (n : ℤ) - k < 0)
  ⟨deRhamCohomologyInt_subsingleton_of_dim_lt o hk, h2, subsingleton_dual_of_subsingleton h2⟩

end IntVanishing

/-! ### Non-Symmetry of the Reverse Pairing -/

section ReversePoincareDualityFailure

/-- The algebraic dual of a direct sum `⨁ i, V i` is linearly isomorphic to the direct product
`∀ i, Module.Dual ℝ (V i)` of the duals. -/
def dual_directSum_equiv_pi_dual {ι : Type*} [DecidableEq ι] (V : ι → Type*)
    [∀ i, AddCommMonoid (V i)] [∀ i, Module ℝ (V i)] :
    Module.Dual ℝ (⨁ i, V i) ≃ₗ[ℝ] ∀ i, Module.Dual ℝ (V i) :=
  Manifold.DeRham.dualDirectSumEquivPiDual V

/-- Unapplied definitional equation for `dual_directSum_equiv_pi_dual`. -/
theorem dual_directSum_equiv_pi_dual_def {ι : Type*} [DecidableEq ι] (V : ι → Type*)
    [∀ i, AddCommMonoid (V i)] [∀ i, Module ℝ (V i)] :
    dual_directSum_equiv_pi_dual V = Manifold.DeRham.dualDirectSumEquivPiDual V := by
  rw [dual_directSum_equiv_pi_dual]

/-- Evaluation of `dual_directSum_equiv_pi_dual` on a component inclusion `DirectSum.lof`. -/
@[simp]
theorem dual_directSum_equiv_pi_dual_apply {ι : Type*} [DecidableEq ι] {V : ι → Type*}
    [∀ i, AddCommMonoid (V i)] [∀ i, Module ℝ (V i)]
    (φ : Module.Dual ℝ (⨁ i, V i)) (i : ι) (x : V i) :
    dual_directSum_equiv_pi_dual V φ i x = φ (DirectSum.lof ℝ ι V i x) := by
  rw [dual_directSum_equiv_pi_dual_def]
  exact Manifold.DeRham.dualDirectSumEquivPiDual_apply φ i x

/-- Inverse evaluation of `dual_directSum_equiv_pi_dual` on `DirectSum.lof`. -/
@[simp]
theorem dual_directSum_equiv_pi_dual_symm_apply {ι : Type*} [DecidableEq ι] {V : ι → Type*}
    [∀ i, AddCommMonoid (V i)] [∀ i, Module ℝ (V i)]
    (ψ : ∀ i, Module.Dual ℝ (V i)) (i : ι) (x : V i) :
    (dual_directSum_equiv_pi_dual V).symm ψ (DirectSum.lof ℝ ι V i x) = ψ i x := by
  rw [dual_directSum_equiv_pi_dual_def]
  exact Manifold.DeRham.dualDirectSumEquivPiDual_symm_apply ψ i x

/-- **Failure of reverse Poincaré duality**: on the countable disjoint union `Σ _ : ℕ, E` with
constant orientation `sigmaConstOrientation o`, the reverse pairing map
`H^n_c(Σ _, E) →ₗ[ℝ] Module.Dual ℝ (H^0(Σ _, E))` is injective yet not surjective. -/
theorem reverse_poincare_duality_not_surjective {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ}
    (o : Manifold.Orientation 𝓘(ℝ, E) E (Fin (0 + n))) :
    Function.Injective
        (TauCeti.poincarePairing 𝓘(ℝ, E) (Σ _ : ℕ, E)
          (Manifold.DeRham.sigmaConstOrientation o)).flip ∧
      ¬Function.Surjective
        (TauCeti.poincarePairing 𝓘(ℝ, E) (Σ _ : ℕ, E)
          (Manifold.DeRham.sigmaConstOrientation o)).flip :=
  Manifold.DeRham.reversePoincareDuality_not_surjective_sigma o

/-- On `Σ _ : ℕ, ℝ`, top compactly supported cohomology `H¹_c(Σ _ : ℕ, ℝ)` is linearly isomorphic
to the countable direct sum `⨁ _ : ℕ, ℝ`. -/
def sigma_real_csDeRham_one_equiv_directSum :
    compactlySupportedDeRhamCohomology 𝓘(ℝ, ℝ) (Σ _ : ℕ, ℝ) 1 ≃ₗ[ℝ] (⨁ _ : ℕ, ℝ) :=
  (Manifold.DeRham.csDeRhamSigmaEquiv (I := 𝓘(ℝ, ℝ)) (fun _ : ℕ ↦ ℝ) 1).trans
    (DirectSum.congrLinearEquiv fun _ ↦
      Manifold.DeRham.compactlySupportedTopEquivOfConnected TauCeti.Manifold.Orientation.real)

/-- `H¹_c(Σ _ : ℕ, ℝ)` has countable rank `ℵ₀`. -/
theorem rank_sigma_real_csDeRham_one :
    Module.rank ℝ (compactlySupportedDeRhamCohomology 𝓘(ℝ, ℝ) (Σ _ : ℕ, ℝ) 1) =
      Cardinal.aleph0 := by
  have e : compactlySupportedDeRhamCohomology 𝓘(ℝ, ℝ) (Σ _ : ℕ, ℝ) 1 ≃ₗ[ℝ] (ℕ →₀ ℝ) :=
    sigma_real_csDeRham_one_equiv_directSum.trans (finsuppLEquivDirectSum ℝ ℝ ℕ).symm
  rw [e.rank_eq, rank_finsupp_self]
  simp

/-- On `Σ _ : ℕ, ℝ`, degree-zero cohomology `H⁰(Σ _ : ℕ, ℝ)` is linearly isomorphic to the
direct product `ℕ → ℝ`. -/
def sigma_real_deRham_zero_equiv_pi :
    deRhamCohomology 𝓘(ℝ, ℝ) (Σ _ : ℕ, ℝ) 0 ≃ₗ[ℝ] (ℕ → ℝ) :=
  let eConst : deRhamCohomology 𝓘(ℝ, ℝ) ℝ 0 ≃ₗ[ℝ] ℝ :=
    (LinearEquiv.ofBijective (deRhamCohomology.const 𝓘(ℝ, ℝ) ℝ)
      ⟨deRhamCohomology.const_injective,
        fun c ↦ (deRhamCohomology.exists_eq_const c).imp fun _ h ↦ h.symm⟩).symm
  (Manifold.DeRham.deRhamCohomologySigmaEquiv (I := 𝓘(ℝ, ℝ)) (fun _ : ℕ ↦ ℝ) 0).trans
    (LinearEquiv.piCongrRight fun _ ↦ eConst)

/-- By the Erdős–Kaplansky theorem applied to `H⁰(Σ _ : ℕ, ℝ) ≃ₗ[ℝ] (ℕ → ℝ)`, the algebraic
dual `Module.Dual ℝ (H⁰(Σ _ : ℕ, ℝ))` has strictly uncountable rank `> ℵ₀`. -/
theorem aleph0_lt_rank_dual_sigma_real_deRham_zero :
    Cardinal.aleph0 <
      Module.rank ℝ (Module.Dual ℝ (deRhamCohomology 𝓘(ℝ, ℝ) (Σ _ : ℕ, ℝ) 0)) := by
  have hge : Cardinal.aleph0 ≤
      Module.rank ℝ (deRhamCohomology 𝓘(ℝ, ℝ) (Σ _ : ℕ, ℝ) 0) := by
    rw [sigma_real_deRham_zero_equiv_pi.rank_eq]
    exact le_trans (le_max_left _ _) (max_aleph0_card_le_rank_fun_nat ℝ)
  exact lt_of_le_of_lt hge (rank_lt_rank_dual hge)

/-- **Strict non-symmetry of Poincaré duality**: there is no `ℝ`-linear isomorphism
`H¹_c(Σ _ : ℕ, ℝ) ≃ₗ[ℝ] Module.Dual ℝ (H⁰(Σ _ : ℕ, ℝ))`, because `rank H¹_c = ℵ₀` whereas
`rank (H⁰)^* > ℵ₀`. -/
theorem reverse_poincare_duality_no_linear_equiv :
    ¬ Nonempty
      (compactlySupportedDeRhamCohomology 𝓘(ℝ, ℝ) (Σ _ : ℕ, ℝ) 1 ≃ₗ[ℝ]
        Module.Dual ℝ (deRhamCohomology 𝓘(ℝ, ℝ) (Σ _ : ℕ, ℝ) 0)) := by
  rintro ⟨e⟩
  have heq : Cardinal.aleph0 =
      Module.rank ℝ (Module.Dual ℝ (deRhamCohomology 𝓘(ℝ, ℝ) (Σ _ : ℕ, ℝ) 0)) := by
    rw [← rank_sigma_real_csDeRham_one, e.rank_eq]
  exact ne_of_lt aleph0_lt_rank_dual_sigma_real_deRham_zero heq

end ReversePoincareDualityFailure

/-! ### Corollary 3.3.1: Connected and Compact Connected Manifolds -/

section ConnectedCompactSupportTop

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

/-- **Corollary 3.3.1 (Connected Manifolds, compact support)**: if `M` is a connected, oriented,
boundaryless, Hausdorff, σ-compact, finite-dimensional `C^∞` `n`-manifold, integration induces a
linear isomorphism `H^n_c(M) ≃ₗ[ℝ] ℝ`. -/
def cor_3_3_1_connected_compact_support [ConnectedSpace M] {n : ℕ}
    (o : Manifold.Orientation I M (Fin n)) :
    compactlySupportedDeRhamCohomology I M n ≃ₗ[ℝ] ℝ :=
  Manifold.DeRham.compactlySupportedTopEquivOfConnected o

/-- Unapplied definitional equation for `cor_3_3_1_connected_compact_support`. -/
theorem cor_3_3_1_connected_compact_support_def [ConnectedSpace M] {n : ℕ}
    (o : Manifold.Orientation I M (Fin n)) :
    cor_3_3_1_connected_compact_support o =
      Manifold.DeRham.compactlySupportedTopEquivOfConnected o := by
  rw [cor_3_3_1_connected_compact_support]

/-- Applying `cor_3_3_1_connected_compact_support o` evaluates the compactly supported integral. -/
@[simp]
theorem cor_3_3_1_connected_compact_support_apply [ConnectedSpace M] {n : ℕ}
    (o : Manifold.Orientation I M (Fin n)) (c : compactlySupportedDeRhamCohomology I M n) :
    cor_3_3_1_connected_compact_support o c =
      compactlySupportedDeRhamCohomology.integral o c := by
  rw [cor_3_3_1_connected_compact_support_def,
    Manifold.DeRham.compactlySupportedTopEquivOfConnected_apply]

/-- On a connected, oriented, boundaryless, Hausdorff, σ-compact `n`-manifold,
`dim_ℝ H^n_c(M) = 1`. -/
theorem cor_3_3_1_connected_compact_support_finrank [ConnectedSpace M] {n : ℕ}
    (o : Manifold.Orientation I M (Fin n)) :
    Module.finrank ℝ (compactlySupportedDeRhamCohomology I M n) = 1 := by
  rw [(cor_3_3_1_connected_compact_support o).finrank_eq, Module.finrank_self]

end ConnectedCompactSupportTop

section CompactConnectedTop

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]

/-- **Corollary 3.3.1 (Compact Connected Manifolds)**: if `M` is a compact, connected, oriented,
boundaryless, Hausdorff, finite-dimensional `C^∞` `n`-manifold, then `H^n(M) ≃ₗ[ℝ] ℝ`. -/
def cor_3_3_1_compact_connected [ConnectedSpace M] {n : ℕ}
    (o : Manifold.Orientation I M (Fin n)) :
    deRhamCohomology I M n ≃ₗ[ℝ] ℝ :=
  Manifold.DeRham.deRhamTopEquivOfCompactConnected o

/-- Unapplied definitional equation for `cor_3_3_1_compact_connected`. -/
theorem cor_3_3_1_compact_connected_def [ConnectedSpace M] {n : ℕ}
    (o : Manifold.Orientation I M (Fin n)) :
    cor_3_3_1_compact_connected o =
      Manifold.DeRham.deRhamTopEquivOfCompactConnected o := by
  rw [cor_3_3_1_compact_connected]

/-- Compatibility of `cor_3_3_1_compact_connected` with `toDeRhamCohomology` and integration. -/
@[simp]
theorem cor_3_3_1_compact_connected_toDeRhamCohomology [ConnectedSpace M] {n : ℕ}
    (o : Manifold.Orientation I M (Fin n)) (c : compactlySupportedDeRhamCohomology I M n) :
    cor_3_3_1_compact_connected o
        (compactlySupportedDeRhamCohomology.toDeRhamCohomology I M n c) =
      compactlySupportedDeRhamCohomology.integral o c := by
  rw [cor_3_3_1_compact_connected_def,
    Manifold.DeRham.deRhamTopEquivOfCompactConnected_toDeRhamCohomology]

/-- On a compact, connected, oriented, boundaryless, Hausdorff `n`-manifold,
`dim_ℝ H^n(M) = 1`. -/
theorem cor_3_3_1_compact_connected_finrank [ConnectedSpace M] {n : ℕ}
    (o : Manifold.Orientation I M (Fin n)) :
    Module.finrank ℝ (deRhamCohomology I M n) = 1 := by
  rw [(cor_3_3_1_compact_connected o).finrank_eq, Module.finrank_self]

end CompactConnectedTop

/-! ### Non-Vacuity Witnesses: `Circle` (`S¹`) and `ℝ` -/

section Witnesses

/-- **Witness on `S¹` (`Circle`)**: compact Poincaré duality `H^k(S¹) ≃ₗ[ℝ] H^l(S¹)^*` for any
complementary degrees `k + l = 1` with respect to `TauCeti.circleOrientation`. -/
def circle_poincare_duality {k l : ℕ} (hkl : k + l = 1) :
    deRhamCohomology (𝓡 1) Circle k ≃ₗ[ℝ] Module.Dual ℝ (deRhamCohomology (𝓡 1) Circle l) :=
  compact_poincare_duality (TauCeti.circleOrientation.reindex (finCongr hkl.symm))

/-- **Witness on `S¹` (`Circle`)**: top compactly supported cohomology `H¹_c(S¹) ≃ₗ[ℝ] ℝ` via
Corollary 3.3.1. -/
def circle_top_csDeRhamCohomology_equiv :
    compactlySupportedDeRhamCohomology (𝓡 1) Circle 1 ≃ₗ[ℝ] ℝ :=
  cor_3_3_1_connected_compact_support TauCeti.circleOrientation

/-- **Witness on `S¹` (`Circle`)**: top de Rham cohomology `H¹(S¹) ≃ₗ[ℝ] ℝ` via
Corollary 3.3.1. -/
def circle_top_deRhamCohomology_equiv : deRhamCohomology (𝓡 1) Circle 1 ≃ₗ[ℝ] ℝ :=
  cor_3_3_1_compact_connected TauCeti.circleOrientation

/-- Under the top-cohomology isomorphism `circle_top_deRhamCohomology_equiv`, the angular `1`-form
class `[dθ]` evaluates to `2π ≠ 0`, witnessing nontriviality of `H¹(S¹)`. -/
theorem circle_top_deRhamCohomology_angularForm :
    circle_top_deRhamCohomology_equiv (deRhamCohomology.mk (𝓡 1) 1 circleAngularClosedForm) =
      2 * Real.pi := by
  let ψc : compactlySupportedClosedForms (𝓡 1) Circle 1 :=
    ⟨circleAngularClosedForm.1, (mem_compactlySupportedClosedForms (𝓡 1)).mpr
      ⟨by rw [compactlySupportedForms_eq_top]; trivial, circleAngularClosedForm.2⟩⟩
  have hto : compactlySupportedDeRhamCohomology.toDeRhamCohomology (𝓡 1) Circle 1
      (compactlySupportedDeRhamCohomology.mk (𝓡 1) 1 ψc) =
      deRhamCohomology.mk (𝓡 1) 1 circleAngularClosedForm :=
    compactlySupportedDeRhamCohomology.toDeRhamCohomology_mk (𝓡 1) 1 ψc
  rw [← hto, circle_top_deRhamCohomology_equiv,
    cor_3_3_1_compact_connected_toDeRhamCohomology,
    compactlySupportedDeRhamCohomology.integral_mk]
  change integralTopForm circleOrientation
    ((circleAngularClosedForm : SmoothForm (𝓡 1) Circle ℝ 1) : RoughForm (𝓡 1) Circle ℝ 1) =
    2 * Real.pi
  rw [coe_circleAngularClosedForm]
  exact integralTopForm_circleOrientation_circleAngularForm

/-- **Witness on `ℝ`**: top compactly supported cohomology `H¹_c(ℝ) ≃ₗ[ℝ] ℝ` for the connected
noncompact oriented `1`-manifold `ℝ` via Corollary 3.3.1. -/
def real_top_csDeRhamCohomology_equiv :
    compactlySupportedDeRhamCohomology 𝓘(ℝ, ℝ) ℝ 1 ≃ₗ[ℝ] ℝ :=
  cor_3_3_1_connected_compact_support TauCeti.Manifold.Orientation.real

/-- **Witness on `ℝ`**: noncompact Poincaré duality `H^0(ℝ) ≃ₗ[ℝ] Module.Dual ℝ (H^1_c(ℝ))`. -/
def real_poincare_duality_degree_zero :
    deRhamCohomology 𝓘(ℝ, ℝ) ℝ 0 ≃ₗ[ℝ]
      Module.Dual ℝ (compactlySupportedDeRhamCohomology 𝓘(ℝ, ℝ) ℝ 1) :=
  thm_3_3_poincare_duality (TauCeti.Manifold.Orientation.real.reindex (finCongr (zero_add 1).symm))

/-- **Witness on `ℝ`**: noncompact Poincaré duality `H^1(ℝ) ≃ₗ[ℝ] Module.Dual ℝ (H^0_c(ℝ))`. -/
def real_poincare_duality_degree_one :
    deRhamCohomology 𝓘(ℝ, ℝ) ℝ 1 ≃ₗ[ℝ]
      Module.Dual ℝ (compactlySupportedDeRhamCohomology 𝓘(ℝ, ℝ) ℝ 0) :=
  thm_3_3_poincare_duality (TauCeti.Manifold.Orientation.real.reindex (finCongr (add_zero 1).symm))

end Witnesses

end Papers.arxiv_2411_06296
