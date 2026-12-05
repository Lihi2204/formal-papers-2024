module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Cullinan, "Unisingular Specht
   Modules", arXiv:2406.16558, https://arxiv.org/abs/2406.16558. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import PaperLib.RepresentationTheory.RepresentationRing.LambdaRing
public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2406_16558.Defs
public import TauCeti.RepresentationTheory.LinearCharacter.Basic
public import TauCeti.RepresentationTheory.Symmetric.SignCharacter

import PaperLib.LinearAlgebra.Charpoly.ExteriorPower
import PaperLib.LinearAlgebra.Charpoly.SylvesterResultant.Splits
import PaperLib.RepresentationTheory.Symmetric.Alternating
import PaperLib.RepresentationTheory.Symmetric.ExteriorStandard
import PaperLib.RepresentationTheory.Symmetric.TwoRowPermutation
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.Polynomial.ScaleRoots
import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.GroupTheory.Perm.Partition
import TauCeti.RepresentationTheory.CharacterTable.Determined
import TauCeti.RepresentationTheory.FDRep.Basic
import TauCeti.RepresentationTheory.Symmetric.PermutationModule.Basic
import TauCeti.RepresentationTheory.Symmetric.Specht.Extremes
import TauCeti.RepresentationTheory.Symmetric.Specht.SignTranspose
import TauCeti.RepresentationTheory.Symmetric.YoungSubgroup

/-!
# Section 2: Representation Decompositions, Linear Algebra, and Standard Eigenvalues

This module formalizes the background decompositions and linear-algebraic spectral tools used
throughout `arXiv:2406.16558`:

1. **Specht and permutation module decompositions**: trivial and sign identifications
   (`M^{(n)} ≅ S^{(n)} ≅ 1`, `S^{(1^n)} ≅ sgn`), two-row splittings
   (`M^{(n-1, 1)} ≅ S^{(n-1, 1)} ⊕ S^{(n)}`, `M^{(n-2, 2)} ≅ S^{(n-2, 2)} ⊕ M^{(n-1, 1)}`),
   conjugate twisting (`sgn ⊗ S^λ ≅ S^{λ'}`), alternating-group restriction and Clifford
   splitting, and exterior powers of the standard representation
   (`⋀^k S^{(n-1, 1)} ≅ S^{(n-k, 1^k)}`).
2. **Characteristic polynomials and eigenvalues of tensor and exterior powers**: tensor-product
   eigenvalue products (`charpoly_tensorProduct_map_of_splits`, `charpoly_tensor_fdrep`,
   `hasEigenvalue_tensor_fdrep_iff`), exterior-power eigenvalue products
   (`charpoly_exteriorPower_fdrep`, `hasEigenvalue_exteriorPower_fdrep_iff`), and sign twists.
3. **Standard permutation spectrum and conjugate eigenvalue comparisons**: explicit multiset
   `stdEigenvalues μ` of eigenvalues of permutations on `S^{(n-1, 1)}`, multiplicity of `1` and
   `-1`, odd-permutation sign twist on `S^{(n-1, 1)} ⊗ sgn`, and conjugate eigenvalue criteria on
   even and odd permutations.

## Source correspondence

Formalizes `main.tex` (`arXiv:2406.16558`), Section 2
(`Notation and Background`, lines 231–324):
* Section 2.2 (lines 232–256): Specht/permutation decompositions, conjugate sign twist,
  alternating-group restriction, and exterior powers of the standard representation (note: line 254
  states `⋀^n 1 = ⋀^n S^{(n)} = S^{(1^n)} = sgn`, whose intended extreme exterior power identity is
  `⋀^{n-1} S^{(n-1, 1)} ≅ sgn` for `2 ≤ n`).
* Section 2.3 (lines 261–322): equations `(tensor_evalue)`, `(ext_evalue)`, `(char_poly_std)`,
  Proposition `std_evalue`, Corollary `neg_cor`, Proposition `same_even`, and Lemma `switch`.

## Formalization Notes

Line 254 writes `⋀^n 1 = ⋀^n S^{(n)} = S^{(1^n)} = sgn`; for `n ≥ 2`, `dim ⋀^n S^{(n)} = 0 ≠ 1`
(`isEmpty_iso_exteriorPower_indiscrete_sign`), while the `k = n - 1` specialization of `(wedge)`
is `⋀^{n-1} S^{(n-1,1)} ≅ sgn` (`nonempty_iso_exteriorPower_top_spechtModuleℂ_hookPartition_one`).
See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2406_16558

open CategoryTheory Limits MonoidalCategory Polynomial PaperLib
open scoped Kronecker

/-! ### 1. Specht and Permutation Module Decompositions -/

section Decompositions

/-- For `n ≥ 2`, `Nat.Partition.twoRow n 1 hn` equals `Nat.Partition.hookPartition n 1`. -/
theorem twoRow_one_eq_hookPartition_one {n : ℕ} (hn : 2 ≤ n) :
    Nat.Partition.twoRow n 1 hn = Nat.Partition.hookPartition n 1 := by
  apply Nat.Partition.ext
  rw [Nat.Partition.twoRow_parts, ite_eq_left (by omega : 0 < 1),
    Nat.Partition.hookPartition_parts (by omega : 1 < n), Multiset.replicate_one,
    Multiset.insert_eq_cons]

/-- The trivial Specht module `TauCeti.spechtModuleℂ (Nat.Partition.indiscrete n)` is isomorphic
to the monoidal unit representation `𝟙_ (FDRep ℂ (Equiv.Perm (Fin n)))`. -/
theorem nonempty_iso_spechtModuleℂ_indiscrete_tensorUnit (n : ℕ) :
    Nonempty (TauCeti.spechtModuleℂ (Nat.Partition.indiscrete n) ≅
      𝟙_ (FDRep ℂ (Equiv.Perm (Fin n)))) := by
  refine FDRep.nonempty_iso_of_character_eq _ _ (funext fun σ ↦ ?_)
  rw [TauCeti.character_spechtModuleℂ_intCast, TauCeti.spechtChar_indiscrete,
    FDRep.char_tensorUnit]
  simp

/-- The permutation module `M^{(n)}` over `ℂ` is isomorphic to the trivial Specht module
`S^{(n)}`. -/
theorem nonempty_iso_permutationModuleFDRep_indiscrete_ℂ (n : ℕ) :
    Nonempty (TauCeti.permutationModuleFDRep (R := ℂ) (Nat.Partition.indiscrete n) ≅
      TauCeti.spechtModuleℂ (Nat.Partition.indiscrete n)) := by
  refine FDRep.nonempty_iso_of_character_eq _ _ (funext fun σ ↦ ?_)
  rw [TauCeti.char_permutationModuleFDRep, TauCeti.character_spechtModuleℂ_intCast,
    TauCeti.spechtChar_indiscrete]
  have hq_eq : ∀ q : Equiv.Perm (Fin n) ⧸
      TauCeti.youngSubgroup (Nat.Partition.indiscrete n), q = QuotientGroup.mk 1 :=
    fun q ↦ Quotient.inductionOn q fun g ↦ by
      change QuotientGroup.mk g = QuotientGroup.mk 1
      rw [QuotientGroup.eq, TauCeti.youngSubgroup_indiscrete]
      trivial
  have huniq : Unique {q : Equiv.Perm (Fin n) ⧸
      TauCeti.youngSubgroup (Nat.Partition.indiscrete n) // σ • q = q} :=
    { default := ⟨QuotientGroup.mk 1, by
        change QuotientGroup.mk (σ * 1) = QuotientGroup.mk 1
        rw [QuotientGroup.eq, TauCeti.youngSubgroup_indiscrete]
        trivial⟩
      uniq := fun ⟨q, _⟩ ↦ Subtype.ext (hq_eq q) }
  rw [Nat.card_unique]
  norm_num

/-- The permutation module `M^{(n)}` over `ℂ` is isomorphic to the trivial representation
`𝟙_ (FDRep ℂ (Equiv.Perm (Fin n)))`. -/
theorem nonempty_iso_permutationModuleFDRep_indiscrete_tensorUnit_ℂ (n : ℕ) :
    Nonempty (TauCeti.permutationModuleFDRep (R := ℂ) (Nat.Partition.indiscrete n) ≅
      𝟙_ (FDRep ℂ (Equiv.Perm (Fin n)))) := by
  obtain ⟨e₁⟩ := nonempty_iso_permutationModuleFDRep_indiscrete_ℂ n
  obtain ⟨e₂⟩ := nonempty_iso_spechtModuleℂ_indiscrete_tensorUnit n
  exact ⟨e₁.trans e₂⟩

/-- The trivial representation `𝟙_ (FDRep k G)` is unisingular over any field `k` and monoid `G`.
-/
theorem isUnisingular_tensorUnit {k : Type*} {G : Type*} [Field k] [Monoid G] :
    IsUnisingular (𝟙_ (FDRep k G)) := by
  rw [isUnisingular_def]
  intro g
  rw [FDRep.tensorUnit_ρ, ← Module.End.one_eq_id, sub_self, LinearMap.det_zero]
  have hfin : Module.finrank k (𝟙_ (FDRep k G)) = 1 := by
    change Module.finrank k k = 1
    exact Module.finrank_self k
  rw [hfin, pow_one]

/-- The trivial Specht module `TauCeti.spechtModuleℂ (Nat.Partition.indiscrete n)` is unisingular
for every `n : ℕ`. -/
theorem isUnisingular_spechtModuleℂ_indiscrete (n : ℕ) :
    IsUnisingular (TauCeti.spechtModuleℂ (Nat.Partition.indiscrete n)) :=
  (isUnisingular_iff_of_nonempty_iso
    (nonempty_iso_spechtModuleℂ_indiscrete_tensorUnit n)).mpr isUnisingular_tensorUnit

/-- Standard permutation splitting `M^{(n-1,1)} ≅ S^{(n-1,1)} ⊕ S^{(n)}` over `ℂ` for
`n ≥ 2`. -/
theorem nonempty_iso_permutationModuleFDRep_twoRow_one_ℂ {n : ℕ} (hn : 2 ≤ n) :
    Nonempty (TauCeti.permutationModuleFDRep (R := ℂ) (Nat.Partition.twoRow n 1 hn) ≅
      TauCeti.spechtModuleℂ (Nat.Partition.twoRow n 1 hn) ⊞
        TauCeti.spechtModuleℂ (Nat.Partition.indiscrete n)) :=
  FDRep.nonempty_iso_permutationModuleFDRep_twoRow_one_ℂ hn

/-- Standard permutation splitting `M^{(n-1,1)} ≅ 1 ⊕ S^{(n-1,1)}` over `ℂ` for `n ≥ 2`, with
the standard representation indexed by `Nat.Partition.hookPartition n 1`. -/
theorem nonempty_iso_permutationModuleFDRep_twoRow_one_tensorUnit_ℂ {n : ℕ} (hn : 2 ≤ n) :
    Nonempty (TauCeti.permutationModuleFDRep (R := ℂ) (Nat.Partition.twoRow n 1 hn) ≅
      𝟙_ (FDRep ℂ (Equiv.Perm (Fin n))) ⊞
        TauCeti.spechtModuleℂ (Nat.Partition.hookPartition n 1)) := by
  obtain ⟨e⟩ := nonempty_iso_permutationModuleFDRep_twoRow_one_ℂ hn
  obtain ⟨e₁⟩ := nonempty_iso_spechtModuleℂ_indiscrete_tensorUnit n
  have hpart : Nat.Partition.twoRow n 1 hn = Nat.Partition.hookPartition n 1 :=
    twoRow_one_eq_hookPartition_one hn
  refine ⟨e.trans ((biprod.mapIso (Iso.refl _) e₁).trans (biprod.braiding _ _)) |>.trans ?_⟩
  rw [hpart]

/-- Two-row permutation splitting `M^{(n-2,2)} ≅ S^{(n-2,2)} ⊕ M^{(n-1,1)}` over `ℂ` for
`n ≥ 4`. -/
theorem nonempty_iso_permutationModuleFDRep_twoRow_two_ℂ {n : ℕ} (hn : 4 ≤ n) :
    Nonempty (TauCeti.permutationModuleFDRep (R := ℂ) (Nat.Partition.twoRow n 2 hn) ≅
      TauCeti.spechtModuleℂ (Nat.Partition.twoRow n 2 hn) ⊞
        TauCeti.permutationModuleFDRep (R := ℂ) (Nat.Partition.twoRow n 1 (by omega))) :=
  FDRep.nonempty_iso_permutationModuleFDRep_twoRow_two_ℂ hn

/-- Full two-row permutation decomposition
`M^{(n-2,2)} ≅ S^{(n-2,2)} ⊕ (S^{(n-1,1)} ⊕ S^{(n)})` over `ℂ` for `n ≥ 4`. -/
theorem nonempty_iso_permutationModuleFDRep_twoRow_two_split_ℂ {n : ℕ} (hn : 4 ≤ n) :
    Nonempty (TauCeti.permutationModuleFDRep (R := ℂ) (Nat.Partition.twoRow n 2 hn) ≅
      TauCeti.spechtModuleℂ (Nat.Partition.twoRow n 2 hn) ⊞
        (TauCeti.spechtModuleℂ (Nat.Partition.hookPartition n 1) ⊞
          TauCeti.spechtModuleℂ (Nat.Partition.indiscrete n))) := by
  obtain ⟨e₁⟩ := nonempty_iso_permutationModuleFDRep_twoRow_two_ℂ hn
  obtain ⟨e₂⟩ := nonempty_iso_permutationModuleFDRep_twoRow_one_ℂ (by omega : 2 ≤ n)
  have hpart : Nat.Partition.twoRow n 1 (by omega : 2 ≤ n) = Nat.Partition.hookPartition n 1 :=
    twoRow_one_eq_hookPartition_one (by omega : 2 ≤ n)
  refine ⟨e₁.trans (biprod.mapIso (Iso.refl _) ?_)⟩
  rw [← hpart]
  exact e₂

/-- The one-column Specht module `S^{(1^n)}` over `ℂ` is isomorphic to the sign representation
`sgn`. -/
theorem nonempty_iso_spechtModuleℂ_ones_sign (n : ℕ) :
    Nonempty (TauCeti.spechtModuleℂ (TauCeti.Nat.Partition.ones n) ≅
      FDRep.ofLinearCharacter (TauCeti.signLinearCharacter ℂ (Fin n))) :=
  FDRep.nonempty_iso_spechtModuleℂ_ones_ofLinearCharacter_sign n

/-- Tensoring a complex Specht module `S^λ` on the left with `sgn` yields the conjugate Specht
module `S^{λ'}`. -/
theorem nonempty_iso_sign_tensor_spechtModuleℂ {n : ℕ} (lam : n.Partition) :
    Nonempty (FDRep.ofLinearCharacter (TauCeti.signLinearCharacter ℂ (Fin n)) ⊗
        TauCeti.spechtModuleℂ lam ≅
      TauCeti.spechtModuleℂ lam.conjugate) := by
  refine FDRep.nonempty_iso_of_character_eq _ _ (funext fun σ ↦ ?_)
  rw [FDRep.char_tensor, Pi.mul_apply, FDRep.char_ofLinearCharacter,
    TauCeti.coe_signLinearCharacter_apply, TauCeti.character_spechtModuleℂ_intCast,
    TauCeti.character_spechtModuleℂ_intCast, TauCeti.spechtChar_conjugate]
  push_cast
  rfl

/-- Tensoring a complex Specht module `S^λ` on the right with `sgn` yields the conjugate Specht
module `S^{λ'}`. -/
theorem nonempty_iso_spechtModuleℂ_tensor_sign {n : ℕ} (lam : n.Partition) :
    Nonempty (TauCeti.spechtModuleℂ lam ⊗
        FDRep.ofLinearCharacter (TauCeti.signLinearCharacter ℂ (Fin n)) ≅
      TauCeti.spechtModuleℂ lam.conjugate) := by
  refine FDRep.nonempty_iso_of_character_eq _ _ (funext fun σ ↦ ?_)
  rw [FDRep.char_tensor, Pi.mul_apply, FDRep.char_ofLinearCharacter,
    TauCeti.coe_signLinearCharacter_apply, TauCeti.character_spechtModuleℂ_intCast,
    TauCeti.character_spechtModuleℂ_intCast, TauCeti.spechtChar_conjugate]
  push_cast
  ring

/-- Tensoring a rational Specht module `S^λ` on the left with `sgn` yields the conjugate Specht
module `S^{λ'}`. -/
theorem nonempty_iso_sign_tensor_spechtModuleℚ {n : ℕ} (lam : n.Partition) :
    Nonempty (FDRep.ofLinearCharacter (TauCeti.signLinearCharacter ℚ (Fin n)) ⊗
        TauCeti.spechtModule (R := ℚ) lam ≅
      TauCeti.spechtModule (R := ℚ) lam.conjugate) := by
  refine FDRep.nonempty_iso_of_character_eq _ _ (funext fun σ ↦ ?_)
  rw [FDRep.char_tensor, Pi.mul_apply, FDRep.char_ofLinearCharacter,
    TauCeti.coe_signLinearCharacter_apply, ← TauCeti.spechtChar_cast,
    ← TauCeti.spechtChar_cast, TauCeti.spechtChar_conjugate]
  push_cast
  rfl

/-- Restricting conjugate complex Specht modules `S^λ` and `S^{λ'}` to `A_n` produces isomorphic
representations. -/
theorem nonempty_iso_resAlternating_spechtModuleℂ_conjugate {n : ℕ} (lam : n.Partition) :
    Nonempty ((alternatingGroup (Fin n)).resFDRep (TauCeti.spechtModuleℂ lam) ≅
      (alternatingGroup (Fin n)).resFDRep (TauCeti.spechtModuleℂ lam.conjugate)) :=
  TauCeti.nonempty_iso_resAlternating_spechtModuleℂ_conjugate lam

/-- Irreducibility criterion for restriction of `S^λ` to the alternating group `A_n`. -/
theorem simple_resAlternating_spechtModuleℂ_iff {n : ℕ} (lam : n.Partition) :
    Simple ((alternatingGroup (Fin n)).resFDRep (TauCeti.spechtModuleℂ lam)) ↔
      n ≤ 1 ∨ lam ≠ lam.conjugate :=
  TauCeti.simple_resAlternating_spechtModuleℂ_iff lam

/-- Clifford splitting of a self-conjugate complex Specht module upon restriction to `A_n`
(`n ≥ 2`): it splits as a direct sum of two non-isomorphic simple `A_n`-modules of equal
dimension. -/
theorem exists_clifford_splitting_resAlternating_spechtModuleℂ {n : ℕ} (hn : 2 ≤ n)
    {lam : n.Partition} (hlam : lam.conjugate = lam) :
    ∃ Wplus Wminus : FDRep ℂ (alternatingGroup (Fin n)),
      Simple Wplus ∧ Simple Wminus ∧
      Nonempty ((alternatingGroup (Fin n)).resFDRep (TauCeti.spechtModuleℂ lam) ≅
        Wplus ⊞ Wminus) ∧
      IsEmpty (Wplus ≅ Wminus) ∧
      Module.finrank ℂ Wplus = Module.finrank ℂ Wminus ∧
      2 * Module.finrank ℂ Wplus = Module.finrank ℂ (TauCeti.spechtModuleℂ lam) := by
  obtain ⟨Wplus, Wminus, hWp, hWm, hiso, hne, -, hdim1, hdim2⟩ :=
    TauCeti.exists_clifford_splitting_resAlternating_spechtModuleℂ hn hlam
  refine ⟨Wplus, Wminus, hWp, hWm, hiso, hne, ?_, ?_⟩
  · omega
  · rw [TauCeti.finrank_spechtModuleℂ]; exact hdim1

/-- Exterior powers of the complex standard representation `S^{(n-1,1)}` are the Gamma-shaped
hook Specht modules `S^{(n-k, 1^k)}` for `n ≥ 2` and `k < n`. -/
theorem nonempty_iso_exteriorPower_spechtModuleℂ_hookPartition_one {n k : ℕ}
    (hn : 2 ≤ n) (hk : k < n) :
    Nonempty (FDRep.exteriorPower (TauCeti.spechtModuleℂ (Nat.Partition.hookPartition n 1)) k ≅
      TauCeti.spechtModuleℂ (Nat.Partition.hookPartition n k)) :=
  FDRep.nonempty_iso_exteriorPower_spechtModuleℂ_hookPartition_one hn hk

/-- Top exterior power of the complex standard representation: for `n ≥ 2`,
`⋀^{n-1} S^{(n-1,1)} ≅ sgn`. -/
theorem nonempty_iso_exteriorPower_top_spechtModuleℂ_hookPartition_one {n : ℕ} (hn : 2 ≤ n) :
    Nonempty (FDRep.exteriorPower
        (TauCeti.spechtModuleℂ (Nat.Partition.hookPartition n 1)) (n - 1) ≅
      FDRep.ofLinearCharacter (TauCeti.signLinearCharacter ℂ (Fin n))) :=
  FDRep.nonempty_iso_exteriorPower_top_spechtModuleℂ_hookPartition_one hn

/-- Disproof of the literal Section 2.2 display equation `⋀^n 1 = ⋀^n S^{(n)} = S^{(1^n)} = sgn`
(`main.tex:254`) for `n ≥ 2`: `S^{(n)}` is `1`-dimensional, so its `n`-th exterior power is
`0`-dimensional and cannot be isomorphic to `1`-dimensional `sgn` (whereas `⋀^{n-1} S^{(n-1,1)} ≅
sgn` above is the intended `k = n - 1` specialization of `(wedge)`). -/
theorem isEmpty_iso_exteriorPower_indiscrete_sign {n : ℕ} (hn : 2 ≤ n) :
    IsEmpty (FDRep.exteriorPower (TauCeti.spechtModuleℂ (Nat.Partition.indiscrete n)) n ≅
      FDRep.ofLinearCharacter (TauCeti.signLinearCharacter ℂ (Fin n))) := by
  refine ⟨fun iso ↦ ?_⟩
  have hdim := (FDRep.isoToEquiv iso).toLinearEquiv.finrank_eq
  rw [FDRep.finrank_exteriorPower, TauCeti.finrank_spechtModuleℂ,
    TauCeti.finrank_spechtModule_indiscrete, Nat.choose_eq_zero_of_lt (by omega : 1 < n),
    FDRep.finrank_ofLinearCharacter] at hdim
  omega

end Decompositions

/-! ### 2. Characteristic Polynomials and Eigenvalues of Tensor and Exterior Powers -/

section GeneralLinearAlgebra

/-- Characteristic polynomial of the tensor product `TensorProduct.map f g` when both `f.charpoly`
and `g.charpoly` split over a field `K`. -/
theorem charpoly_tensorProduct_map_of_splits {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    {f : Module.End K V} {g : Module.End K W}
    (hf : f.charpoly.Splits) (hg : g.charpoly.Splits) :
    (TensorProduct.map f g).charpoly =
      ((f.charpoly.roots ×ˢ g.charpoly.roots).map fun pq ↦ X - C (pq.1 * pq.2)).prod := by
  let bV := Module.finBasis K V
  let bW := Module.finBasis K W
  let b := bV.tensorProduct bW
  have hmat := TensorProduct.toMatrix_map bV bW bV bW f g
  have hfcp : (LinearMap.toMatrix bV bV f).charpoly = f.charpoly :=
    LinearMap.charpoly_toMatrix f bV
  have hgcp : (LinearMap.toMatrix bW bW g).charpoly = g.charpoly :=
    LinearMap.charpoly_toMatrix g bW
  rw [← LinearMap.charpoly_toMatrix (TensorProduct.map f g) b, hmat,
    Matrix.charpoly_kronecker_of_splits (hfcp.symm ▸ hf) (hgcp.symm ▸ hg), hfcp, hgcp]

/-- Over an algebraically closed field `k`, the characteristic polynomial of `(U ⊗ V).ρ g` factors
over all pairwise products of characteristic roots of `U.ρ g` and `V.ρ g`. -/
theorem charpoly_tensor_fdrep {k G : Type*} [Field k] [IsAlgClosed k] [Monoid G]
    (U V : FDRep k G) (g : G) :
    ((U ⊗ V).ρ g).charpoly =
      (((U.ρ g).charpoly.roots ×ˢ (V.ρ g).charpoly.roots).map
        fun pq ↦ X - C (pq.1 * pq.2)).prod := by
  rw [FDRep.tensor_ρ]
  exact charpoly_tensorProduct_map_of_splits (IsAlgClosed.splits _) (IsAlgClosed.splits _)

/-- Over an algebraically closed field `k`, the characteristic roots of `(U ⊗ V).ρ g` are the
pairwise products of the characteristic roots of `U.ρ g` and `V.ρ g`. -/
theorem roots_charpoly_tensor_fdrep {k G : Type*} [Field k] [IsAlgClosed k] [Monoid G]
    (U V : FDRep k G) (g : G) :
    ((U ⊗ V).ρ g).charpoly.roots =
      ((U.ρ g).charpoly.roots ×ˢ (V.ρ g).charpoly.roots).map fun pq ↦ pq.1 * pq.2 := by
  rw [charpoly_tensor_fdrep]
  have hmap : (((U.ρ g).charpoly.roots ×ˢ (V.ρ g).charpoly.roots).map
        fun pq ↦ X - C (pq.1 * pq.2)) =
      (((U.ρ g).charpoly.roots ×ˢ (V.ρ g).charpoly.roots).map fun pq ↦ pq.1 * pq.2).map
        fun a ↦ X - C a := by
    rw [Multiset.map_map]; rfl
  rw [hmap, Polynomial.roots_multiset_prod_X_sub_C]

/-- Over an algebraically closed field `k`, `μ` is an eigenvalue of `(U ⊗ V).ρ g` if and only if
`μ = α * β` for eigenvalues `α` of `U.ρ g` and `β` of `V.ρ g`. -/
theorem hasEigenvalue_tensor_fdrep_iff {k G : Type*} [Field k] [IsAlgClosed k] [Monoid G]
    (U V : FDRep k G) (g : G) (μ : k) :
    Module.End.HasEigenvalue ((U ⊗ V).ρ g) μ ↔
      ∃ α ∈ (U.ρ g).charpoly.roots, ∃ β ∈ (V.ρ g).charpoly.roots, α * β = μ := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, charpoly_tensor_fdrep,
    Polynomial.IsRoot.def, Polynomial.eval_multiset_prod, Multiset.prod_eq_zero_iff]
  simp only [Multiset.mem_map, Multiset.mem_product]
  constructor
  · rintro ⟨q, ⟨⟨α, β⟩, ⟨hα, hβ⟩, rfl⟩, hq⟩
    simp only [eval_sub, eval_X, eval_C, sub_eq_zero] at hq
    exact ⟨α, hα, β, hβ, hq.symm⟩
  · rintro ⟨α, hα, β, hβ, rfl⟩
    exact ⟨X - C (α * β), ⟨(α, β), ⟨hα, hβ⟩, rfl⟩, by simp⟩

/-- Over an algebraically closed field `k`, the characteristic polynomial of the `p`-th exterior
power `(V.exteriorPower p).ρ g` factors over `p`-fold products of roots of `(V.ρ g).charpoly`. -/
theorem charpoly_exteriorPower_fdrep {k G : Type*} [Field k] [IsAlgClosed k] [Monoid G]
    (V : FDRep k G) (p : ℕ) (g : G) :
    ((V.exteriorPower p).ρ g).charpoly =
      (((V.ρ g).charpoly.roots.powersetCard p).map fun s ↦ X - C s.prod).prod := by
  rw [FDRep.exteriorPower_ρ_apply]
  exact LinearMap.charpoly_exteriorPower_map (V.ρ g) p

/-- Over an algebraically closed field `k`, the characteristic roots of `(V.exteriorPower p).ρ g`
are the `p`-fold products of characteristic roots of `V.ρ g`. -/
theorem roots_charpoly_exteriorPower_fdrep {k G : Type*} [Field k] [IsAlgClosed k] [Monoid G]
    (V : FDRep k G) (p : ℕ) (g : G) :
    ((V.exteriorPower p).ρ g).charpoly.roots =
      ((V.ρ g).charpoly.roots.powersetCard p).map Multiset.prod := by
  rw [FDRep.exteriorPower_ρ_apply]
  exact LinearMap.roots_charpoly_exteriorPower_map (V.ρ g) p

/-- Over an algebraically closed field `k`, `μ` is an eigenvalue of `(V.exteriorPower p).ρ g` if
and only if `μ` is the product of a `p`-element submultiset of `(V.ρ g).charpoly.roots`. -/
theorem hasEigenvalue_exteriorPower_fdrep_iff {k G : Type*} [Field k] [IsAlgClosed k] [Monoid G]
    (V : FDRep k G) (p : ℕ) (g : G) (μ : k) :
    Module.End.HasEigenvalue ((V.exteriorPower p).ρ g) μ ↔
      ∃ s ∈ (V.ρ g).charpoly.roots.powersetCard p, s.prod = μ := by
  rw [FDRep.exteriorPower_ρ_apply]
  exact LinearMap.hasEigenvalue_exteriorPower_map_iff (V.ρ g) p μ

/-- Characteristic polynomial of a one-dimensional representation `FDRep.ofLinearCharacter χ` at
`g` is `X - C (χ g : k)`. -/
theorem charpoly_ofLinearCharacter {k G : Type*} [Field k] [Monoid G] (χ : G →* kˣ) (g : G) :
    ((FDRep.ofLinearCharacter (k := k) χ).ρ g).charpoly = X - C (χ g : k) := by
  let b := Module.finBasisOfFinrankEq k (FDRep.ofLinearCharacter (k := k) χ)
    (FDRep.finrank_ofLinearCharacter χ)
  let A := LinearMap.toMatrix b b ((FDRep.ofLinearCharacter (k := k) χ).ρ g)
  have htr : A 0 0 = (χ g : k) := by
    have h1 := LinearMap.trace_eq_matrix_trace k b ((FDRep.ofLinearCharacter (k := k) χ).ρ g)
    have h2 : Matrix.trace A = A 0 0 := by simp [Matrix.trace]
    have h3 : LinearMap.trace k (FDRep.ofLinearCharacter (k := k) χ)
        ((FDRep.ofLinearCharacter (k := k) χ).ρ g) = (χ g : k) := by
      simpa [FDRep.character] using FDRep.char_ofLinearCharacter (k := k) χ g
    rw [← h2, ← h1, h3]
  rw [← LinearMap.charpoly_toMatrix _ b]
  change A.charpoly = X - C (χ g : k)
  rw [Matrix.charpoly, Matrix.det_fin_one]
  simp [Matrix.charmatrix, htr]

/-- Characteristic roots of `FDRep.ofLinearCharacter χ` at `g` are `{(χ g : k)}`. -/
theorem roots_charpoly_ofLinearCharacter {k G : Type*} [Field k] [Monoid G]
    (χ : G →* kˣ) (g : G) :
    ((FDRep.ofLinearCharacter (k := k) χ).ρ g).charpoly.roots = {(χ g : k)} := by
  rw [charpoly_ofLinearCharacter, Polynomial.roots_X_sub_C]

/-- Characteristic polynomial of the trivial representation `𝟙_ (FDRep k G)` at `g` is `X - 1`. -/
theorem charpoly_tensorUnit {k G : Type*} [Field k] [Monoid G] (g : G) :
    ((𝟙_ (FDRep k G)).ρ g).charpoly = X - 1 := by
  have hdim : Module.finrank k (𝟙_ (FDRep k G)) = 1 := by
    change Module.finrank k k = 1
    exact Module.finrank_self k
  let b := Module.finBasisOfFinrankEq k (𝟙_ (FDRep k G)) hdim
  let A := LinearMap.toMatrix b b ((𝟙_ (FDRep k G)).ρ g)
  have hA : A = 1 := by
    dsimp [A]
    rw [FDRep.tensorUnit_ρ, LinearMap.toMatrix_id]
  rw [← LinearMap.charpoly_toMatrix _ b]
  change A.charpoly = X - 1
  rw [hA, Matrix.charpoly, Matrix.det_fin_one]
  simp [Matrix.charmatrix]

private theorem prod_map_X_sub_C_scale {k : Type*} [Field k] (p : k[X])
    (hp_splits : p.Splits) (hp_monic : p.Monic) {c : k} (hc : IsUnit c) :
    (p.roots.map fun β ↦ X - C (c * β)).prod = p.scaleRoots c := by
  have hmonic : (p.scaleRoots c).Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_scaleRoots]
    exact hp_monic.leadingCoeff
  have hsplits : (p.scaleRoots c).Splits := by
    rw [Polynomial.splits_iff_card_roots, Polynomial.roots_scaleRoots p hc,
      Multiset.card_map, Polynomial.natDegree_scaleRoots, ← Polynomial.splits_iff_card_roots]
    exact hp_splits
  have hroots : (p.scaleRoots c).roots = p.roots.map (c * ·) :=
    Polynomial.roots_scaleRoots p hc
  have heq := hsplits.eq_prod_roots_of_monic hmonic
  rw [hroots, Multiset.map_map] at heq
  exact heq.symm

/-- Characteristic polynomial of `(FDRep.ofLinearCharacter χ ⊗ V).ρ g` equals
`(V.ρ g).charpoly.scaleRoots (χ g : k)` whenever `(V.ρ g).charpoly` splits. -/
theorem charpoly_ofLinearCharacter_tensor_of_splits {k G : Type*} [Field k] [Monoid G]
    (χ : G →* kˣ) (V : FDRep k G) {g : G} (hV : (V.ρ g).charpoly.Splits) :
    ((FDRep.ofLinearCharacter (k := k) χ ⊗ V).ρ g).charpoly =
      (V.ρ g).charpoly.scaleRoots (χ g : k) := by
  rw [FDRep.tensor_ρ]
  have hcp := charpoly_tensorProduct_map_of_splits
    (by rw [charpoly_ofLinearCharacter (k := k) χ g]; exact Polynomial.Splits.X_sub_C _) hV
  rw [hcp, roots_charpoly_ofLinearCharacter (k := k) χ g]
  have hprod : (({(χ g : k)} ×ˢ (V.ρ g).charpoly.roots).map fun pq ↦ X - C (pq.1 * pq.2)) =
      ((V.ρ g).charpoly.roots.map fun β ↦ X - C ((χ g : k) * β)) := by
    simp [SProd.sprod, Multiset.product]
  rw [hprod]
  exact prod_map_X_sub_C_scale _ hV (LinearMap.charpoly_monic _) (Units.isUnit (χ g))

/-- Characteristic polynomial of `(V ⊗ FDRep.ofLinearCharacter χ).ρ g` equals
`(V.ρ g).charpoly.scaleRoots (χ g : k)` whenever `(V.ρ g).charpoly` splits. -/
theorem charpoly_tensor_ofLinearCharacter_of_splits {k G : Type*} [Field k] [Monoid G]
    (V : FDRep k G) (χ : G →* kˣ) {g : G} (hV : (V.ρ g).charpoly.Splits) :
    ((V ⊗ FDRep.ofLinearCharacter (k := k) χ).ρ g).charpoly =
      (V.ρ g).charpoly.scaleRoots (χ g : k) := by
  rw [FDRep.tensor_ρ]
  have hcp := charpoly_tensorProduct_map_of_splits hV
    (by rw [charpoly_ofLinearCharacter (k := k) χ g]; exact Polynomial.Splits.X_sub_C _)
  rw [hcp, roots_charpoly_ofLinearCharacter (k := k) χ g]
  have hprod : (((V.ρ g).charpoly.roots ×ˢ {(χ g : k)}).map fun pq ↦ X - C (pq.1 * pq.2)) =
      ((V.ρ g).charpoly.roots.map fun α ↦ X - C ((χ g : k) * α)) := by
    simp [SProd.sprod, Multiset.product, mul_comm]
  rw [hprod]
  exact prod_map_X_sub_C_scale _ hV (LinearMap.charpoly_monic _) (Units.isUnit (χ g))

/-- Twisting a complex `S_n`-representation `V` by `sgn` on the left leaves the characteristic
polynomial of an even permutation unchanged. -/
theorem charpoly_signTwist_of_pos {n : ℕ} (V : FDRep ℂ (Equiv.Perm (Fin n)))
    {σ : Equiv.Perm (Fin n)} (hσ : Equiv.Perm.sign σ = 1) :
    ((FDRep.ofLinearCharacter (TauCeti.signLinearCharacter ℂ (Fin n)) ⊗ V).ρ σ).charpoly =
      (V.ρ σ).charpoly := by
  rw [charpoly_ofLinearCharacter_tensor_of_splits _ _ (IsAlgClosed.splits _),
    TauCeti.coe_signLinearCharacter_apply, hσ]
  simp

/-- Twisting a complex `S_n`-representation `V` by `sgn` on the left preserves eigenvalues of
even permutations. -/
theorem hasEigenvalue_sign_tensor_iff_pos {n : ℕ} (V : FDRep ℂ (Equiv.Perm (Fin n)))
    {σ : Equiv.Perm (Fin n)} (hσ : Equiv.Perm.sign σ = 1) (μ : ℂ) :
    Module.End.HasEigenvalue
        ((FDRep.ofLinearCharacter (TauCeti.signLinearCharacter ℂ (Fin n)) ⊗ V).ρ σ) μ ↔
      Module.End.HasEigenvalue (V.ρ σ) μ := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly,
    Module.End.hasEigenvalue_iff_isRoot_charpoly, charpoly_signTwist_of_pos V hσ]

/-- For an odd permutation `σ`, twisting a complex `S_n`-representation `V` by `sgn` on the left
scales the characteristic polynomial of `V.ρ σ` by `-1`. -/
theorem charpoly_signTwist_of_neg {n : ℕ} (V : FDRep ℂ (Equiv.Perm (Fin n)))
    {σ : Equiv.Perm (Fin n)} (hσ : Equiv.Perm.sign σ = -1) :
    ((FDRep.ofLinearCharacter (TauCeti.signLinearCharacter ℂ (Fin n)) ⊗ V).ρ σ).charpoly =
      (V.ρ σ).charpoly.scaleRoots (-1) := by
  rw [charpoly_ofLinearCharacter_tensor_of_splits _ _ (IsAlgClosed.splits _),
    TauCeti.coe_signLinearCharacter_apply, hσ]
  simp

/-- For an odd permutation `σ`, the characteristic roots of `sgn ⊗ V` at `σ` are the negatives of
the characteristic roots of `V.ρ σ`. -/
theorem roots_charpoly_sign_tensor_of_neg {n : ℕ} (V : FDRep ℂ (Equiv.Perm (Fin n)))
    {σ : Equiv.Perm (Fin n)} (hσ : Equiv.Perm.sign σ = -1) :
    ((FDRep.ofLinearCharacter (TauCeti.signLinearCharacter ℂ (Fin n)) ⊗ V).ρ σ).charpoly.roots =
      (V.ρ σ).charpoly.roots.map (- ·) := by
  rw [charpoly_signTwist_of_neg V hσ,
    Polynomial.roots_scaleRoots _ (isUnit_one.neg)]
  refine Multiset.map_congr rfl fun α _ ↦ ?_
  ring

/-- For an odd permutation `σ`, `μ` is an eigenvalue of `sgn ⊗ V` at `σ` if and only if `-μ` is
an eigenvalue of `V.ρ σ`. -/
theorem hasEigenvalue_sign_tensor_iff_neg {n : ℕ} (V : FDRep ℂ (Equiv.Perm (Fin n)))
    {σ : Equiv.Perm (Fin n)} (hσ : Equiv.Perm.sign σ = -1) (μ : ℂ) :
    Module.End.HasEigenvalue
        ((FDRep.ofLinearCharacter (TauCeti.signLinearCharacter ℂ (Fin n)) ⊗ V).ρ σ) μ ↔
      Module.End.HasEigenvalue (V.ρ σ) (-μ) := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly,
    Module.End.hasEigenvalue_iff_isRoot_charpoly,
    ← Polynomial.mem_roots (LinearMap.charpoly_monic _).ne_zero,
    ← Polynomial.mem_roots (LinearMap.charpoly_monic _).ne_zero,
    roots_charpoly_sign_tensor_of_neg V hσ, Multiset.mem_map]
  constructor
  · rintro ⟨α, hα, hneg⟩
    rw [← hneg, neg_neg]
    exact hα
  · intro h
    exact ⟨-μ, h, neg_neg μ⟩

/-- For an odd permutation `σ`, the multiplicity of `μ` as a root of `(sgn ⊗ V).ρ σ` equals the
multiplicity of `-μ` as a root of `V.ρ σ`. -/
theorem rootMultiplicity_sign_tensor_of_neg {n : ℕ} (V : FDRep ℂ (Equiv.Perm (Fin n)))
    {σ : Equiv.Perm (Fin n)} (hσ : Equiv.Perm.sign σ = -1) (μ : ℂ) :
    Polynomial.rootMultiplicity μ
        ((FDRep.ofLinearCharacter (TauCeti.signLinearCharacter ℂ (Fin n)) ⊗
          V).ρ σ).charpoly =
      Polynomial.rootMultiplicity (-μ) (V.ρ σ).charpoly := by
  rw [← Polynomial.count_roots, ← Polynomial.count_roots,
    roots_charpoly_sign_tensor_of_neg V hσ]
  nth_rw 1 [← neg_neg μ]
  exact Multiset.count_map_eq_count' (- ·) _ neg_injective (-μ)

/-- For an odd permutation `σ`, the characteristic roots of `V ⊗ sgn` at `σ` are the negatives of
the characteristic roots of `V.ρ σ`. -/
theorem roots_charpoly_tensor_sign_of_neg {n : ℕ} (V : FDRep ℂ (Equiv.Perm (Fin n)))
    {σ : Equiv.Perm (Fin n)} (hσ : Equiv.Perm.sign σ = -1) :
    ((V ⊗ FDRep.ofLinearCharacter (TauCeti.signLinearCharacter ℂ (Fin n))).ρ σ).charpoly.roots =
      (V.ρ σ).charpoly.roots.map (- ·) := by
  rw [charpoly_tensor_ofLinearCharacter_of_splits _ _ (IsAlgClosed.splits _),
    TauCeti.coe_signLinearCharacter_apply, hσ]
  rw [show ((((-1 : ℤˣ) : ℤ) : ℂ)) = -1 by norm_num,
    Polynomial.roots_scaleRoots _ (isUnit_one.neg)]
  refine Multiset.map_congr rfl fun α _ ↦ ?_
  ring

/-- For an odd permutation `σ`, the multiplicity of `μ` as a root of `(V ⊗ sgn).ρ σ` equals the
multiplicity of `-μ` as a root of `V.ρ σ`. -/
theorem rootMultiplicity_tensor_sign_of_neg {n : ℕ} (V : FDRep ℂ (Equiv.Perm (Fin n)))
    {σ : Equiv.Perm (Fin n)} (hσ : Equiv.Perm.sign σ = -1) (μ : ℂ) :
    Polynomial.rootMultiplicity μ
        ((V ⊗ FDRep.ofLinearCharacter
          (TauCeti.signLinearCharacter ℂ (Fin n))).ρ σ).charpoly =
      Polynomial.rootMultiplicity (-μ) (V.ρ σ).charpoly := by
  rw [← Polynomial.count_roots, ← Polynomial.count_roots,
    roots_charpoly_tensor_sign_of_neg V hσ]
  nth_rw 1 [← neg_neg μ]
  exact Multiset.count_map_eq_count' (- ·) _ neg_injective (-μ)

end GeneralLinearAlgebra

/-! ### 3. Permutation and Standard Characteristic Polynomials and Conjugate Criteria -/

section StandardAndConjugate

/-- For `n ≥ 2` and `σ ∈ S_n`, the characteristic polynomial of `σ` on the permutation module
`M^{(n-1, 1)}` is `∏ d ∈ σ.partition.parts, (X ^ d - 1)`. -/
theorem charpoly_permutationModuleFDRep_twoRow_one_ℂ {n : ℕ} (hn : 2 ≤ n)
    (σ : Equiv.Perm (Fin n)) :
    ((TauCeti.permutationModuleFDRep (R := ℂ) (Nat.Partition.twoRow n 1 hn)).ρ σ).charpoly =
      (σ.partition.parts.map fun d ↦ X ^ d - 1).prod := by
  rw [FDRep.of_ρ', Representation.charpoly_permutationModule_twoRow_one ℂ hn σ,
    Equiv.Perm.fullCycleType_def]

/-- The multiset of complex eigenvalues of a permutation of cycle type `μ` on the standard
representation `S^{(n-1, 1)}`: `1` with multiplicity `μ.parts.card - 1`, together with all
non-trivial `d`-th roots of unity `exp (2 * π * i / d) ^ j` (`1 ≤ j < d`) for each part `d` of
`μ`. -/
noncomputable def stdEigenvalues {n : ℕ} (μ : n.Partition) : Multiset ℂ :=
  Multiset.replicate (μ.parts.card - 1) 1 +
    μ.parts.bind fun (d : ℕ) ↦ (Finset.Ico 1 d).val.map fun j ↦
      (Complex.exp (2 * Real.pi * Complex.I / d)) ^ j

/-- Defining formula for `stdEigenvalues`. -/
theorem stdEigenvalues_def {n : ℕ} (μ : n.Partition) :
    stdEigenvalues μ =
      Multiset.replicate (μ.parts.card - 1) 1 +
        μ.parts.bind fun (d : ℕ) ↦ (Finset.Ico 1 d).val.map fun j ↦
          (Complex.exp (2 * Real.pi * Complex.I / d)) ^ j := by
  rfl

private theorem card_bind_add {α β : Type*} (s : Multiset α) (f : α → Multiset β) :
    (s.bind f).card = (s.map fun a ↦ (f a).card).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]

private theorem count_bind_eq {α β : Type*} [DecidableEq β] (s : Multiset α)
    (f : α → Multiset β) (b : β) :
    (s.bind f).count b = (s.map fun a ↦ (f a).count b).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]

/-- The cardinality of `stdEigenvalues μ` is `n - 1`. -/
theorem card_stdEigenvalues {n : ℕ} (μ : n.Partition) :
    (stdEigenvalues μ).card = n - 1 := by
  rw [stdEigenvalues_def, Multiset.card_add, Multiset.card_replicate, card_bind_add]
  have hsum : (μ.parts.map fun (d : ℕ) ↦
      ((Finset.Ico 1 d).val.map fun j ↦
        (Complex.exp (2 * Real.pi * Complex.I / d)) ^ j).card).sum + μ.parts.card = n := by
    have hadd : ∀ s : Multiset ℕ, (∀ d ∈ s, 0 < d) →
        (s.map fun d ↦ d - 1).sum + s.card = s.sum := by
      intro s hs
      induction s using Multiset.induction_on with
      | empty => simp
      | cons d t ih =>
        have hd : 0 < d := hs d (Multiset.mem_cons_self _ _)
        have ht : ∀ x ∈ t, 0 < x := fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx)
        simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
        have := ih ht
        omega
    have hmap : (μ.parts.map fun (d : ℕ) ↦
        ((Finset.Ico 1 d).val.map fun j ↦
          (Complex.exp (2 * Real.pi * Complex.I / d)) ^ j).card) =
        μ.parts.map fun d ↦ d - 1 := by
      refine Multiset.map_congr rfl fun d _ ↦ ?_
      simp [Nat.card_Ico]
    rw [hmap, hadd μ.parts fun d hd ↦ μ.parts_pos hd, μ.parts_sum]
  rcases Nat.eq_zero_or_pos μ.parts.card with hc | hc
  · have hparts : μ.parts = 0 := Multiset.card_eq_zero.mp hc
    have hn : n = 0 := by simpa [hparts] using μ.parts_sum.symm
    subst hn
    simp
  · omega

/-- The multiplicity of `1` in `stdEigenvalues μ` is `μ.parts.card - 1`. -/
theorem count_one_stdEigenvalues {n : ℕ} (μ : n.Partition) :
    (stdEigenvalues μ).count 1 = μ.parts.card - 1 := by
  rw [stdEigenvalues_def, Multiset.count_add, Multiset.count_replicate, ite_eq_left rfl,
    count_bind_eq]
  have hzero : (μ.parts.map fun (d : ℕ) ↦
      ((Finset.Ico 1 d).val.map fun j ↦
        (Complex.exp (2 * Real.pi * Complex.I / d)) ^ j).count 1).sum = 0 := by
    rw [Multiset.sum_eq_zero_iff]
    intro c hc
    obtain ⟨d, hd, rfl⟩ := Multiset.mem_map.mp hc
    rw [Multiset.count_eq_zero]
    intro hmem
    obtain ⟨j, hj, hj1⟩ := Multiset.mem_map.mp hmem
    rw [Finset.mem_val, Finset.mem_Ico] at hj
    have hpos : d ≠ 0 := (μ.parts_pos hd).ne'
    have hζ := Complex.isPrimitiveRoot_exp d hpos
    exact hζ.pow_ne_one_of_pos_of_lt (by omega) hj.2 hj1
  rw [hzero, add_zero]

private theorem count_neg_one_ico_roots {d : ℕ} (hd : 0 < d) :
    ((Finset.Ico 1 d).val.map fun j ↦
        (Complex.exp (2 * Real.pi * Complex.I / d)) ^ j).count (-1) =
      if Even d then 1 else 0 := by
  by_cases hev : Even d
  · rw [ite_eq_left hev]
    rcases hev with ⟨m, rfl⟩
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (m + m : ℕ))
    have hζ : IsPrimitiveRoot ζ (m + m) := Complex.isPrimitiveRoot_exp (m + m) hd.ne'
    have hnodup : ((Finset.Ico 1 (m + m)).val.map (ζ ^ ·)).Nodup := by
      refine Multiset.Nodup.map_on ?_ (Finset.Ico 1 (m + m)).nodup
      intro a ha b hb hab
      rw [Finset.mem_val, Finset.mem_Ico] at ha hb
      exact hζ.pow_inj ha.2 hb.2 hab
    have hle : ((Finset.Ico 1 (m + m)).val.map (ζ ^ ·)).count (-1) ≤ 1 :=
      Multiset.nodup_iff_count_le_one.mp hnodup (-1)
    have hm : 1 ≤ m := by omega
    have hhalf : m ∈ Finset.Ico 1 (m + m) := by
      rw [Finset.mem_Ico]; omega
    have hneg1 : ζ ^ m = -1 := by
      have hsq : (ζ ^ m) ^ 2 = 1 := by
        rw [← pow_mul, show m * 2 = m + m by omega]
        exact hζ.pow_eq_one
      have hne1 : ζ ^ m ≠ 1 := hζ.pow_ne_one_of_pos_of_lt (by omega) (by omega)
      exact (sq_eq_one_iff.mp hsq).resolve_left hne1
    have hmem : (-1 : ℂ) ∈ (Finset.Ico 1 (m + m)).val.map (ζ ^ ·) :=
      Multiset.mem_map.mpr ⟨m, Finset.mem_val.mpr hhalf, hneg1⟩
    have hpos : 0 < ((Finset.Ico 1 (m + m)).val.map (ζ ^ ·)).count (-1) :=
      Multiset.count_pos.mpr hmem
    exact Nat.le_antisymm hle hpos
  · rw [ite_eq_right hev, Multiset.count_eq_zero]
    intro hmem
    obtain ⟨j, hj, hj1⟩ := Multiset.mem_map.mp hmem
    rw [Finset.mem_val, Finset.mem_Ico] at hj
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / d)
    have hζ : IsPrimitiveRoot ζ d := Complex.isPrimitiveRoot_exp d hd.ne'
    have hsq : ζ ^ (2 * j) = 1 := by
      dsimp [ζ]
      rw [mul_comm 2 j, pow_mul, hj1]; norm_num
    have hdvd : d ∣ 2 * j := (hζ.pow_eq_one_iff_dvd (2 * j)).mp hsq
    obtain ⟨q, hq⟩ := hdvd
    have hq1 : q = 1 := by nlinarith
    subst hq1
    exact hev ⟨j, by omega⟩

/-- The multiplicity of `-1` in `stdEigenvalues μ` equals `evenPartCount μ`. -/
theorem count_neg_one_stdEigenvalues {n : ℕ} (μ : n.Partition) :
    (stdEigenvalues μ).count (-1) = evenPartCount μ := by
  rw [stdEigenvalues_def, Multiset.count_add, Multiset.count_replicate,
    ite_eq_right (by norm_num : (1 : ℂ) ≠ -1), zero_add, count_bind_eq, evenPartCount_def]
  have hmap : ∀ s : Multiset ℕ, (∀ d ∈ s, 0 < d) →
      (s.map fun (d : ℕ) ↦
        ((Finset.Ico 1 d).val.map fun j ↦
          (Complex.exp (2 * Real.pi * Complex.I / d)) ^ j).count (-1)).sum =
      (s.filter Even).card := by
    intro s hs
    induction s using Multiset.induction_on with
    | empty => simp
    | cons d t ih =>
      have hd : 0 < d := hs d (Multiset.mem_cons_self _ _)
      have ht : ∀ x ∈ t, 0 < x := fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx)
      rw [Multiset.map_cons, Multiset.sum_cons, count_neg_one_ico_roots hd, ih ht,
        Multiset.filter_cons]
      by_cases hev : Even d
      · rw [ite_eq_left hev, ite_eq_left hev, Multiset.singleton_add, Multiset.card_cons]
        omega
      · rw [ite_eq_right hev, ite_eq_right hev, zero_add, zero_add]
  exact hmap μ.parts fun d hd ↦ μ.parts_pos hd

private theorem X_pow_sub_one_eq_prod_Ico {d : ℕ} (hd : 0 < d) :
    (X ^ d - 1 : ℂ[X]) =
      (X - 1) * ((Finset.Ico 1 d).val.map fun j ↦
        X - C ((Complex.exp (2 * Real.pi * Complex.I / d)) ^ j)).prod := by
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / d)
  have hζ : IsPrimitiveRoot ζ d := Complex.isPrimitiveRoot_exp d hd.ne'
  have himg : (Finset.range d).image (ζ ^ ·) = nthRootsFinset d (1 : ℂ) := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
      rw [mem_nthRootsFinset hd]
      rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    · rw [Finset.card_image_of_injOn (by simpa [Set.InjOn] using hζ.injOn_pow),
        Finset.card_range]
      exact hζ.card_nthRootsFinset.le
  rw [Polynomial.X_pow_sub_one_eq_prod hd hζ, ← himg, Finset.prod_image]
  · have hrange : Finset.range d = insert 0 (Finset.Ico 1 d) := by
      ext j
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [hrange, Finset.prod_insert (by simp), pow_zero, C_1]
    rfl
  · intro a ha b hb hab
    rw [Finset.coe_range, Set.mem_Iio] at ha hb
    exact hζ.pow_inj ha hb hab

/-- Characteristic polynomial of `σ ∈ S_n` on the complex standard representation `S^{(n-1, 1)}`
(`n ≥ 2`) factors linearly over `stdEigenvalues σ.partition`. -/
theorem charpoly_spechtModuleℂ_hookPartition_one {n : ℕ} (hn : 2 ≤ n)
    (σ : Equiv.Perm (Fin n)) :
    ((TauCeti.spechtModuleℂ (Nat.Partition.hookPartition n 1)).ρ σ).charpoly =
      ((stdEigenvalues σ.partition).map fun z ↦ X - C z).prod := by
  obtain ⟨e⟩ := nonempty_iso_permutationModuleFDRep_twoRow_one_tensorUnit_ℂ hn
  have hperm_cp := charpoly_permutationModuleFDRep_twoRow_one_ℂ hn σ
  have hconj := FDRep.Iso.conj_ρ e σ
  have hcp := congrArg LinearMap.charpoly hconj
  rw [LinearEquiv.charpoly_conj] at hcp
  have hsplit : ((TauCeti.permutationModuleFDRep (R := ℂ)
      (Nat.Partition.twoRow n 1 hn)).ρ σ).charpoly =
      (X - 1) * ((TauCeti.spechtModuleℂ (Nat.Partition.hookPartition n 1)).ρ σ).charpoly := by
    rw [← hcp, FDRep.charpoly_biprod, charpoly_tensorUnit]
  have hprod_parts : (σ.partition.parts.map fun (d : ℕ) ↦ (X ^ d - 1 : ℂ[X])).prod =
      (X - 1) * ((stdEigenvalues σ.partition).map fun z ↦ X - C z).prod := by
    have hparts_prod : (σ.partition.parts.map fun (d : ℕ) ↦ (X ^ d - 1 : ℂ[X])).prod =
        (X - 1) ^ σ.partition.parts.card *
          ((σ.partition.parts.bind fun (d : ℕ) ↦ (Finset.Ico 1 d).val.map fun j ↦
            (Complex.exp (2 * Real.pi * Complex.I / d)) ^ j).map fun z ↦ X - C z).prod := by
      have hind : ∀ s : Multiset ℕ, (∀ d ∈ s, 0 < d) →
          (s.map fun (d : ℕ) ↦ (X ^ d - 1 : ℂ[X])).prod =
            (X - 1) ^ s.card *
              ((s.bind fun (d : ℕ) ↦ (Finset.Ico 1 d).val.map fun j ↦
                (Complex.exp (2 * Real.pi * Complex.I / d)) ^ j).map fun z ↦ X - C z).prod := by
        intro s hs
        induction s using Multiset.induction_on with
        | empty => simp
        | cons d t ih =>
          have hd : 0 < d := hs d (Multiset.mem_cons_self _ _)
          have ht : ∀ x ∈ t, 0 < x := fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx)
          rw [Multiset.map_cons, Multiset.prod_cons, X_pow_sub_one_eq_prod_Ico hd, ih ht,
            Multiset.card_cons, pow_succ', Multiset.cons_bind, Multiset.map_add,
            Multiset.prod_add, Multiset.map_map]
          have hcomp : ((Finset.Ico 1 d).val.map
              ((fun z ↦ X - C z) ∘
                fun j ↦ Complex.exp (2 * Real.pi * Complex.I / d) ^ j)).prod =
              ((Finset.Ico 1 d).val.map
                fun j ↦ X - C (Complex.exp (2 * Real.pi * Complex.I / d) ^ j)).prod := rfl
          rw [hcomp]
          ring
      exact hind σ.partition.parts fun d hd ↦ σ.partition.parts_pos hd
    have hcard_pos : 1 ≤ σ.partition.parts.card := by
      by_contra h0
      have hnil : σ.partition.parts = 0 := Multiset.card_eq_zero.mp (by omega)
      have hn0 : n = 0 := by simpa [hnil] using σ.partition.parts_sum.symm
      omega
    rw [hparts_prod, stdEigenvalues_def, Multiset.map_add, Multiset.prod_add,
      Multiset.map_replicate, Multiset.prod_replicate, C_1, ← mul_assoc, ← pow_succ',
      Nat.sub_add_cancel hcard_pos]
  have hne : (X - 1 : ℂ[X]) ≠ 0 := Polynomial.X_sub_C_ne_zero 1
  exact mul_left_cancel₀ hne (hsplit.symm.trans (hperm_cp.trans hprod_parts))

/-- The characteristic roots of `σ ∈ S_n` on `S^{(n-1, 1)}` (`n ≥ 2`) equal
`stdEigenvalues σ.partition`. -/
theorem roots_charpoly_spechtModuleℂ_hookPartition_one {n : ℕ} (hn : 2 ≤ n)
    (σ : Equiv.Perm (Fin n)) :
    ((TauCeti.spechtModuleℂ (Nat.Partition.hookPartition n 1)).ρ σ).charpoly.roots =
      stdEigenvalues σ.partition := by
  rw [charpoly_spechtModuleℂ_hookPartition_one hn σ, Polynomial.roots_multiset_prod_X_sub_C]

/-- A complex scalar `μ` is an eigenvalue of `σ ∈ S_n` on `S^{(n-1, 1)}` (`n ≥ 2`) if and only if
`μ ∈ stdEigenvalues σ.partition`. -/
theorem hasEigenvalue_spechtModuleℂ_hookPartition_one_iff {n : ℕ} (hn : 2 ≤ n)
    (σ : Equiv.Perm (Fin n)) (μ : ℂ) :
    Module.End.HasEigenvalue
        ((TauCeti.spechtModuleℂ (Nat.Partition.hookPartition n 1)).ρ σ) μ ↔
      μ ∈ stdEigenvalues σ.partition := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly,
    ← Polynomial.mem_roots (LinearMap.charpoly_monic _).ne_zero,
    roots_charpoly_spechtModuleℂ_hookPartition_one hn σ]

/-- The multiplicity of `1` as an eigenvalue of `σ ∈ S_n` on `S^{(n-1, 1)}` (`n ≥ 2`) equals
`σ.partition.parts.card - 1`. -/
theorem rootMultiplicity_one_charpoly_spechtModuleℂ_hookPartition_one {n : ℕ} (hn : 2 ≤ n)
    (σ : Equiv.Perm (Fin n)) :
    Polynomial.rootMultiplicity 1
        ((TauCeti.spechtModuleℂ (Nat.Partition.hookPartition n 1)).ρ σ).charpoly =
      σ.partition.parts.card - 1 := by
  rw [← Polynomial.count_roots, roots_charpoly_spechtModuleℂ_hookPartition_one hn σ,
    count_one_stdEigenvalues]

/-- The multiplicity of `-1` as an eigenvalue of `σ ∈ S_n` on `S^{(n-1, 1)}` (`n ≥ 2`) equals
`evenPartCount σ.partition`. -/
theorem rootMultiplicity_neg_one_charpoly_spechtModuleℂ_hookPartition_one {n : ℕ} (hn : 2 ≤ n)
    (σ : Equiv.Perm (Fin n)) :
    Polynomial.rootMultiplicity (-1)
        ((TauCeti.spechtModuleℂ (Nat.Partition.hookPartition n 1)).ρ σ).charpoly =
      evenPartCount σ.partition := by
  rw [← Polynomial.count_roots, roots_charpoly_spechtModuleℂ_hookPartition_one hn σ,
    count_neg_one_stdEigenvalues]

/-- `1` is an eigenvalue of `σ ∈ S_n` on `S^{(n-1, 1)}` (`n ≥ 2`) if and only if `σ` has at least
`2` cycles (including fixed points). -/
theorem hasEigenvalue_one_spechtModuleℂ_hookPartition_one_iff {n : ℕ} (hn : 2 ≤ n)
    (σ : Equiv.Perm (Fin n)) :
    Module.End.HasEigenvalue
        ((TauCeti.spechtModuleℂ (Nat.Partition.hookPartition n 1)).ρ σ) 1 ↔
      2 ≤ σ.partition.parts.card := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly,
    ← Polynomial.rootMultiplicity_pos (LinearMap.charpoly_monic _).ne_zero,
    rootMultiplicity_one_charpoly_spechtModuleℂ_hookPartition_one hn σ]
  omega

/-- For an odd permutation `σ ∈ S_n` (`n ≥ 2`), `-1` is a root of the characteristic polynomial
of `σ` on `sgn ⊗ S^{(n-1, 1)}` with multiplicity `σ.partition.parts.card - 1`. -/
theorem rootMultiplicity_neg_one_spechtModuleℂ_twoRow_one_odd {n : ℕ} (hn : 2 ≤ n)
    {σ : Equiv.Perm (Fin n)} (hσ : Equiv.Perm.sign σ = -1) :
    Polynomial.rootMultiplicity (-1)
        ((FDRep.ofLinearCharacter (TauCeti.signLinearCharacter ℂ (Fin n)) ⊗
          TauCeti.spechtModuleℂ (Nat.Partition.hookPartition n 1)).ρ σ).charpoly =
      σ.partition.parts.card - 1 := by
  rw [rootMultiplicity_sign_tensor_of_neg _ hσ, neg_neg,
    rootMultiplicity_one_charpoly_spechtModuleℂ_hookPartition_one hn σ]

/-- For an odd permutation `σ ∈ S_n` (`n ≥ 2`), `-1` is a root of the characteristic polynomial
of `σ` on `S^{(n-1, 1)} ⊗ sgn` with multiplicity `σ.partition.parts.card - 1`. -/
theorem rootMultiplicity_neg_one_spechtModuleℂ_hookPartition_one_tensor_sign_odd {n : ℕ}
    (hn : 2 ≤ n) {σ : Equiv.Perm (Fin n)} (hσ : Equiv.Perm.sign σ = -1) :
    Polynomial.rootMultiplicity (-1)
        ((TauCeti.spechtModuleℂ (Nat.Partition.hookPartition n 1) ⊗
          FDRep.ofLinearCharacter (TauCeti.signLinearCharacter ℂ (Fin n))).ρ σ).charpoly =
      σ.partition.parts.card - 1 := by
  rw [rootMultiplicity_tensor_sign_of_neg _ hσ, neg_neg,
    rootMultiplicity_one_charpoly_spechtModuleℂ_hookPartition_one hn σ]

/-- For an odd permutation `σ ∈ S_n` (`n ≥ 2`), `-1` is a root of the characteristic polynomial
of `σ` on `S^{(2, 1^{n-2})} = S^{(n-1,1)'}` with multiplicity `σ.partition.parts.card - 1`. -/
theorem rootMultiplicity_neg_one_spechtModuleℂ_hookPartition_sub_two_odd {n : ℕ} (hn : 2 ≤ n)
    {σ : Equiv.Perm (Fin n)} (hσ : Equiv.Perm.sign σ = -1) :
    Polynomial.rootMultiplicity (-1)
        ((TauCeti.spechtModuleℂ (Nat.Partition.hookPartition n (n - 2))).ρ σ).charpoly =
      σ.partition.parts.card - 1 := by
  have hconj : (Nat.Partition.hookPartition n 1).conjugate =
      Nat.Partition.hookPartition n (n - 2) := by
    rw [Nat.Partition.conjugate_hookPartition (by omega : 1 < n)]
    congr 1
  rw [← hconj, ← charpoly_eq_of_nonempty_iso
    (nonempty_iso_sign_tensor_spechtModuleℂ (Nat.Partition.hookPartition n 1)) σ]
  exact rootMultiplicity_neg_one_spechtModuleℂ_twoRow_one_odd hn hσ

/-- For an odd permutation `σ ∈ S_n` (`n ≥ 2`), `-1` is an eigenvalue of `σ` on
`sgn ⊗ S^{(n-1, 1)}` if and only if `σ` has at least `2` cycles (including fixed points). -/
theorem hasEigenvalue_neg_one_spechtModuleℂ_twoRow_one_odd_iff {n : ℕ} (hn : 2 ≤ n)
    {σ : Equiv.Perm (Fin n)} (hσ : Equiv.Perm.sign σ = -1) :
    Module.End.HasEigenvalue
        ((FDRep.ofLinearCharacter (TauCeti.signLinearCharacter ℂ (Fin n)) ⊗
          TauCeti.spechtModuleℂ (Nat.Partition.hookPartition n 1)).ρ σ) (-1) ↔
      2 ≤ σ.partition.parts.card := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly,
    ← Polynomial.rootMultiplicity_pos (LinearMap.charpoly_monic _).ne_zero,
    rootMultiplicity_neg_one_spechtModuleℂ_twoRow_one_odd hn hσ]
  omega

/-- Characteristic polynomials of an even permutation on `S^λ` and `S^{λ'}` are identical. -/
theorem charpoly_spechtModuleℂ_conjugate_of_even {n : ℕ} (lam : n.Partition)
    {σ : Equiv.Perm (Fin n)} (hσ : Equiv.Perm.sign σ = 1) :
    ((TauCeti.spechtModuleℂ lam.conjugate).ρ σ).charpoly =
      ((TauCeti.spechtModuleℂ lam).ρ σ).charpoly := by
  rw [← charpoly_eq_of_nonempty_iso (nonempty_iso_sign_tensor_spechtModuleℂ lam) σ]
  exact charpoly_signTwist_of_pos (TauCeti.spechtModuleℂ lam) hσ

/-- An even permutation `σ` has eigenvalue `μ` on `S^λ` if and only if it has eigenvalue `μ` on
`S^{λ'}`. -/
theorem hasEigenvalue_spechtModuleℂ_conjugate_iff_of_even {n : ℕ} (lam : n.Partition)
    {σ : Equiv.Perm (Fin n)} (hσ : Equiv.Perm.sign σ = 1) (μ : ℂ) :
    Module.End.HasEigenvalue ((TauCeti.spechtModuleℂ lam).ρ σ) μ ↔
      Module.End.HasEigenvalue ((TauCeti.spechtModuleℂ lam.conjugate).ρ σ) μ := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly,
    Module.End.hasEigenvalue_iff_isRoot_charpoly,
    charpoly_spechtModuleℂ_conjugate_of_even lam hσ]

/-- An even permutation `σ` has eigenvalue `1` on `S^λ` if and only if it has eigenvalue `1` on
`S^{λ'}`. -/
theorem hasEigenvalue_conjugate_of_even {n : ℕ} (lam : n.Partition)
    {σ : Equiv.Perm (Fin n)} (hσ : Equiv.Perm.sign σ = 1) :
    Module.End.HasEigenvalue ((TauCeti.spechtModuleℂ lam).ρ σ) 1 ↔
      Module.End.HasEigenvalue ((TauCeti.spechtModuleℂ lam.conjugate).ρ σ) 1 :=
  hasEigenvalue_spechtModuleℂ_conjugate_iff_of_even lam hσ 1

/-- Characteristic roots of an odd permutation `σ` on `S^{λ'}` are the negatives of those on `S^λ`.
-/
theorem roots_charpoly_spechtModuleℂ_conjugate_of_odd {n : ℕ} (lam : n.Partition)
    {σ : Equiv.Perm (Fin n)} (hσ : Equiv.Perm.sign σ = -1) :
    ((TauCeti.spechtModuleℂ lam.conjugate).ρ σ).charpoly.roots =
      ((TauCeti.spechtModuleℂ lam).ρ σ).charpoly.roots.map (- ·) := by
  rw [← charpoly_eq_of_nonempty_iso (nonempty_iso_sign_tensor_spechtModuleℂ lam) σ]
  exact roots_charpoly_sign_tensor_of_neg (TauCeti.spechtModuleℂ lam) hσ

/-- An odd permutation `σ` has eigenvalue `μ` on `S^λ` if and only if it has eigenvalue `-μ` on
`S^{λ'}`. -/
theorem hasEigenvalue_spechtModuleℂ_conjugate_iff_of_odd {n : ℕ} (lam : n.Partition)
    {σ : Equiv.Perm (Fin n)} (hσ : Equiv.Perm.sign σ = -1) (μ : ℂ) :
    Module.End.HasEigenvalue ((TauCeti.spechtModuleℂ lam).ρ σ) μ ↔
      Module.End.HasEigenvalue ((TauCeti.spechtModuleℂ lam.conjugate).ρ σ) (-μ) := by
  rw [← hasEigenvalue_iff_of_nonempty_iso (nonempty_iso_sign_tensor_spechtModuleℂ lam) σ (-μ)]
  nth_rw 1 [← neg_neg μ]
  exact (hasEigenvalue_sign_tensor_iff_neg (TauCeti.spechtModuleℂ lam) hσ (-μ)).symm

/-- An odd permutation `σ` has eigenvalue `1` on `S^λ` if and only if it has eigenvalue `-1` on
`S^{λ'}`. -/
theorem hasEigenvalue_one_iff_neg_one_conjugate_of_odd {n : ℕ} (lam : n.Partition)
    {σ : Equiv.Perm (Fin n)} (hσ : Equiv.Perm.sign σ = -1) :
    Module.End.HasEigenvalue ((TauCeti.spechtModuleℂ lam).ρ σ) 1 ↔
      Module.End.HasEigenvalue ((TauCeti.spechtModuleℂ lam.conjugate).ρ σ) (-1) :=
  hasEigenvalue_spechtModuleℂ_conjugate_iff_of_odd lam hσ 1

end StandardAndConjugate

end Papers.arxiv_2406_16558
