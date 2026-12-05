module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kieran Calvert, Karmen Grizelj, Andrey
   Krutov, Pavle Pandžić, "Clifford algebras and Littlewood-Richardson coefficients",
   arXiv:2411.11663 (v1), https://arxiv.org/abs/2411.11663v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Topology.Grassmannian.Homogeneous
public import Papers.arxiv_2411_11663.HarishChandra
public import Papers.arxiv_2411_11663.SpinDecomposition
public import Papers.arxiv_2411_11663.TypeASchubertBridge
public import TauCeti.LinearAlgebra.CliffordAlgebra.FiltrationGradedEquiv

import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.LinearCombination
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction

/-!
# Clifford Invariants and Filtered Structure Theorem on Complex Grassmannians

This module proves, under standard Lean axioms, the homogeneous Grassmannian identifications,
the central Harish-Chandra / Weyl-orbit evaluation square, and the strict filtered algebra
isomorphism for the `𝔨`-invariant Clifford algebra `Cl(𝔭)^𝔨` of the Grassmannian symmetric pair
`(𝔤𝔩ₙ(ℂ), 𝔤𝔩ₖ(ℂ) ⊕ 𝔤𝔩ₙ₋ₖ(ℂ))`:

- the compact homogeneous Grassmannian identification
  `U(n) / Stab_{U(n)}(E_{k, n}) ≃ₜ Gr(k, ℂ^n)` (`grassmannCompactQuotientHomeomorph`) together
  with the compact isotropy group and topological identifications
  `U(k) × U(m) ≃* Stab_{U(k + m)}(E_{k, k + m})` (`grassmannStabilizerMulEquiv`) and
  `U(k) × U(m) ≃ₜ Stab_{U(k + m)}(E_{k, k + m})` (`grassmannStabilizerHomeomorph`),
- the filtered Levi Harish-Chandra isomorphism `leviHarishChandra`, the central Clifford algebra
  homomorphism `alphaCenterHom : Z(U(𝔨)) →ₐ[ℂ] Cl(𝔭)^𝔨`, the commutative square
  `cliffordInvariantsEquivShufflePi_alphaCenterHom` comparing `alphaCenterHom` with Weyl-orbit
  evaluation `typeAOrbitEval`, the Grassmannian witness
  `lemma22_normalized_interpolator_ne_one_four_two` for the `1 / |W_𝔨|` prefactor in the
  Lagrange interpolator, and the disjoint-orbit surjectivity theorem
  `disjointOrbitEval_surjective` for commutative projection subalgebras without stabilizer
  restrictions,
- the strict filtered algebra isomorphism
  `weylInvariants ℂ k (n - k) ⧸ I_ρ ≃ₐ[ℂ] cliffordInvariants n k` (`structureAlgEquiv`), the
  box-Schur basis `alphaSchur` / `alphaSchurBasis` of `Cl(𝔭)^𝔨`, parity stabilization
  `cliffordInvariants_inf_filtration_two_mul_add_one` (`Cl^{≤ 2d + 1}(𝔭)^𝔨 = Cl^{≤ 2d}(𝔭)^𝔨`),
  eigenvalue injectivity on bounded box diagrams
  `eq_zero_of_mem_filtration_two_mul_of_cliffordInvariantsEquivPi_eq_zero`, the Schur-coordinate
  filtration characterization `mem_filtration_two_mul_iff_alphaSchurBasis_repr`, the filtered
  dimension formula `finrank_cliffordInvariants_inf_filtration_two_mul`, and the two-sided
  degree-filtration equivalence `structureAlgEquiv_mem_filtration_two_mul_iff`.

## Main declarations

- `Papers.arxiv_2411_11663.grassmannCompactQuotientHomeomorph`,
  `Papers.arxiv_2411_11663.grassmannStabilizerMulEquiv`,
  `Papers.arxiv_2411_11663.grassmannStabilizerHomeomorph`.
- `Papers.arxiv_2411_11663.leviHarishChandra`,
  `Papers.arxiv_2411_11663.alphaCenterHom`,
  `Papers.arxiv_2411_11663.cliffordInvariantsEquivShufflePi`,
  `Papers.arxiv_2411_11663.cliffordInvariantsEquivShufflePi_alphaCenterHom`,
  `Papers.arxiv_2411_11663.lemma22_normalized_interpolator_ne_one_four_two`,
  `Papers.arxiv_2411_11663.disjointOrbitEval`,
  `Papers.arxiv_2411_11663.disjointOrbitEval_surjective`.
- `Papers.arxiv_2411_11663.structureAlgEquiv`,
  `Papers.arxiv_2411_11663.alphaSchur`,
  `Papers.arxiv_2411_11663.alphaSchurBasis`,
  `Papers.arxiv_2411_11663.cliffordInvariants_inf_filtration_two_mul_add_one`,
  `Papers.arxiv_2411_11663.mem_filtration_two_mul_iff_alphaSchurBasis_repr`,
  `Papers.arxiv_2411_11663.finrank_cliffordInvariants_inf_filtration_two_mul`,
  `Papers.arxiv_2411_11663.structureAlgEquiv_mem_filtration_two_mul_iff`, and
`Papers.arxiv_2411_11663.eq_zero_of_mem_filtration_two_mul_of_cliffordInvariantsEquivPi_eq_zero`.

## Source correspondence

- `main.tex` (`arXiv:2411.11663v1`):
  - Section 1, compact symmetric space `U(n)/(U(k) × U(n - k)) ≅ Gr(k, ℂ^n)`:
    `grassmannCompactQuotientHomeomorph`, `grassmannStabilizerMulEquiv`,
    `grassmannStabilizerHomeomorph`.
  - Section 1, `\label{thm:structure}` (Theorem 1.4): `structureAlgEquiv`, `alphaSchur`,
    `alphaSchurBasis`, `cliffordInvariants_inf_filtration_two_mul_add_one`,
    `eq_zero_of_mem_filtration_two_mul_of_cliffordInvariantsEquivPi_eq_zero`,
    `mem_filtration_two_mul_iff_alphaSchurBasis_repr`,
    `finrank_cliffordInvariants_inf_filtration_two_mul`,
    `structureAlgEquiv_mem_filtration_two_mul_iff`.
  - Section 2, commutative `tikzcd` square, Lemma 2.2, Lemma 2.3, and unlabeled Remark 2.4
    (`main.tex:758–761`): `leviHarishChandra`, `alphaCenterHom`,
    `cliffordInvariantsEquivShufflePi`, `cliffordInvariantsEquivShufflePi_alphaCenterHom`,
    `alphaCenterHom_surjective`, `map_ker_alphaCenterHom_eq_typeAShiftedIdeal`,
    `disjointOrbitEval`, `disjointOrbitEval_surjective`.
  - Grassmannian normal-ordered Clifford filtration proof of Theorem 1.4:
    `cliffordInvariants_inf_filtration_two_mul_add_one`,
    `eq_zero_of_mem_filtration_two_mul_of_cliffordInvariantsEquivPi_eq_zero`,
    `structureAlgEquiv_mem_filtration_two_mul_iff`.

## Formalization Notes

- In Lemma 2.2 (`main.tex`, line 725, `arXiv:2411.11663v1`), the
  prefactor `1 / |W_𝔨|` in `P_σ = (1 / |W_𝔨|) ∑_{w ∈ W_𝔨} w Q_σ` scales `P_σ(σ ρ)` to
  `1 / |W_𝔨|` rather than `1` (`lemma22_normalized_interpolator_ne_one_four_two`).
-/

public section

namespace Papers.arxiv_2411_11663

open Matrix Module CliffordAlgebra
open scoped DirectSum TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Section 1: Compact Symmetric Space Model of the Complex Grassmannian -/

/-- Compact homogeneous quotient homeomorphism
`U(n) / Stab_{U(n)}(E_{k, n}) ≃ₜ Gr(k, ℂ^n)` for `k ≤ n`. -/
noncomputable def grassmannCompactQuotientHomeomorph {n k : ℕ} (hk : k ≤ n) :
    Matrix.unitaryGroup (Fin n) ℂ ⧸ TauCeti.finiteGrassmannian.unitaryPlaneStabilizer ℂ hk ≃ₜ
      TauCeti.finiteGrassmannian ℂ k n :=
  TauCeti.finiteGrassmannian.unitaryPlaneQuotientHomeomorph ℂ hk

/-- Evaluation of `grassmannCompactQuotientHomeomorph` on a coset `QuotientGroup.mk A`. -/
@[simp, grind =] theorem grassmannCompactQuotientHomeomorph_mk {n k : ℕ} (hk : k ≤ n)
    (A : Matrix.unitaryGroup (Fin n) ℂ) :
    grassmannCompactQuotientHomeomorph hk (QuotientGroup.mk A) =
      A • TauCeti.finiteGrassmannian.basePlane ℂ hk :=
  TauCeti.finiteGrassmannian.unitaryPlaneQuotientHomeomorph_mk hk A

/-- Group isomorphism `U(k) × U(m) ≃* Stab_{U(k + m)}(E_{k, k + m})` identifying the compact
isotropy subgroup of the standard `k`-plane in `ℂ^{k + m}` with `U(k) × U(m)`. -/
noncomputable def grassmannStabilizerMulEquiv (k m : ℕ) :
    Matrix.unitaryGroup (Fin k) ℂ × Matrix.unitaryGroup (Fin m) ℂ ≃*
      TauCeti.finiteGrassmannian.unitaryPlaneStabilizer ℂ (Nat.le_add_right k m) :=
  TauCeti.finiteGrassmannian.unitaryPlaneStabilizerMulEquiv ℂ k m

/-- Homeomorphism `U(k) × U(m) ≃ₜ Stab_{U(k + m)}(E_{k, k + m})` underlying
`grassmannStabilizerMulEquiv`. -/
noncomputable def grassmannStabilizerHomeomorph (k m : ℕ) :
    Matrix.unitaryGroup (Fin k) ℂ × Matrix.unitaryGroup (Fin m) ℂ ≃ₜ
      TauCeti.finiteGrassmannian.unitaryPlaneStabilizer ℂ (Nat.le_add_right k m) :=
  TauCeti.finiteGrassmannian.unitaryPlaneStabilizerHomeomorph ℂ k m

/-! ### Section 2: Levi Harish-Chandra Isomorphism, Weyl-Orbit Square, and Disjoint Orbits -/

/-- Algebra isomorphism identifying `prodGlInvariants k m` (in `Fin k ⊕ Fin m` variables) with
`weylInvariants ℂ k m` (in `Fin (k + m)` variables) along `finSumFinEquiv`. -/
noncomputable def prodGlInvariantsEquivWeylInvariants (k m : ℕ) :
    prodGlInvariants k m ≃ₐ[ℂ] weylInvariants ℂ k m :=
  let e := MvPolynomial.renameEquiv ℂ (finSumFinEquiv : Fin k ⊕ Fin m ≃ Fin (k + m))
  (e.subalgebraMap _).trans <| Subalgebra.equivOfEq _ _ <| by
    have hcomap : prodGlInvariants k m = (weylInvariants ℂ k m).comap e.toAlgHom := by
      ext p
      rw [mem_prodGlInvariants_iff, Subalgebra.mem_comap, mem_weylInvariants_iff]
      refine ⟨fun ⟨hp₁, hp₂⟩ w hw ↦ ?_, fun hp ↦ ⟨fun w₁ ↦ ?_, fun w₂ ↦ ?_⟩⟩
      · obtain ⟨⟨w₁, w₂⟩, hw_eq⟩ := (youngSubgroupMulEquiv k m).surjective ⟨w, hw⟩
        have hw_val : w = finSumFinEquiv.permCongr (Equiv.Perm.sumCongr w₁ w₂) := by
          have h := congrArg Subtype.val hw_eq
          simpa only [coe_youngSubgroupMulEquiv_apply] using h.symm
        change MvPolynomial.rename w (MvPolynomial.rename finSumFinEquiv p) =
          MvPolynomial.rename finSumFinEquiv p
        rw [← AlgHom.comp_apply, MvPolynomial.rename_comp_rename]
        have hcomp : w ∘ finSumFinEquiv = finSumFinEquiv ∘ Equiv.Perm.sumCongr w₁ w₂ := by
          funext x; simp [hw_val, Equiv.permCongr_apply]
        have hsum : (Equiv.Perm.sumCongr w₁ w₂ : Fin k ⊕ Fin m → Fin k ⊕ Fin m) =
            Equiv.sumCongr w₁ (Equiv.refl (Fin m)) ∘
              Equiv.sumCongr (Equiv.refl (Fin k)) w₂ := by
          funext x; cases x <;> rfl
        rw [hcomp, ← MvPolynomial.rename_comp_rename, AlgHom.comp_apply, hsum,
          ← MvPolynomial.rename_comp_rename, AlgHom.comp_apply, hp₂ w₂, hp₁ w₁]
      · apply e.injective
        change MvPolynomial.rename finSumFinEquiv
            (MvPolynomial.rename (Equiv.sumCongr w₁ (Equiv.refl (Fin m))) p) =
          MvPolynomial.rename finSumFinEquiv p
        rw [← AlgHom.comp_apply, MvPolynomial.rename_comp_rename]
        let u := youngSubgroupMulEquiv k m (w₁, 1)
        have hcomp : (finSumFinEquiv : Fin k ⊕ Fin m → Fin (k + m)) ∘
            Equiv.sumCongr w₁ (Equiv.refl (Fin m)) = u.1 ∘ finSumFinEquiv := by
          funext x; cases x <;> simp [u, coe_youngSubgroupMulEquiv_apply, Equiv.permCongr_apply]
        rw [hcomp, ← MvPolynomial.rename_comp_rename, AlgHom.comp_apply]
        exact hp u.1 u.2
      · apply e.injective
        change MvPolynomial.rename finSumFinEquiv
            (MvPolynomial.rename (Equiv.sumCongr (Equiv.refl (Fin k)) w₂) p) =
          MvPolynomial.rename finSumFinEquiv p
        rw [← AlgHom.comp_apply, MvPolynomial.rename_comp_rename]
        let u := youngSubgroupMulEquiv k m (1, w₂)
        have hcomp : (finSumFinEquiv : Fin k ⊕ Fin m → Fin (k + m)) ∘
            Equiv.sumCongr (Equiv.refl (Fin k)) w₂ = u.1 ∘ finSumFinEquiv := by
          funext x; cases x <;> simp [u, coe_youngSubgroupMulEquiv_apply, Equiv.permCongr_apply]
        rw [hcomp, ← MvPolynomial.rename_comp_rename, AlgHom.comp_apply]
        exact hp u.1 u.2
    rw [hcomap]
    exact Subalgebra.map_comap_eq_self_of_surjective e.surjective _

/-- Coercion of `prodGlInvariantsEquivWeylInvariants` to the ambient polynomial ring. -/
@[simp, grind =] theorem coe_prodGlInvariantsEquivWeylInvariants_apply (k m : ℕ)
    (p : prodGlInvariants k m) :
    (prodGlInvariantsEquivWeylInvariants k m p : MvPolynomial (Fin (k + m)) ℂ) =
      MvPolynomial.rename finSumFinEquiv p.1 := (rfl)

private theorem totalDegree_rename_equiv {σ τ R : Type*} [CommSemiring R] (e : σ ≃ τ)
    (p : MvPolynomial σ R) :
    (MvPolynomial.rename e p).totalDegree = p.totalDegree := by
  refine le_antisymm (MvPolynomial.totalDegree_rename_le e p) ?_
  have h : p = MvPolynomial.rename e.symm (MvPolynomial.rename e p) := by
    rw [← AlgHom.comp_apply, MvPolynomial.rename_comp_rename]
    have hid : (e.symm : τ → σ) ∘ e = id := funext e.symm_apply_apply
    rw [hid, MvPolynomial.rename_id, AlgHom.id_apply]
  conv_lhs => rw [h]
  exact MvPolynomial.totalDegree_rename_le e.symm (MvPolynomial.rename e p)

/-- Filtered Harish-Chandra algebra isomorphism
`Z(U(𝔨)) ≃ₐ[ℂ] ℂ[x_0, …, x_{k + (n - k) - 1}]^{S_k × S_{n - k}}` for the Grassmannian Levi
subalgebra `𝔨 = leviSubalgebra n k`. -/
noncomputable def leviHarishChandra {n k : ℕ} (hk : k ≤ n) :
    Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (leviSubalgebra n k)) ≃ₐ[ℂ]
      weylInvariants ℂ k (n - k) :=
  ((centerMapEquiv (leviEquivProd hk)).symm.trans (prodGlHarishChandra k (n - k))).trans
    (prodGlInvariantsEquivWeylInvariants k (n - k))

/-- Unfolds `leviHarishChandra`. -/
theorem leviHarishChandra_def {n k : ℕ} (hk : k ≤ n) :
    leviHarishChandra hk =
      ((centerMapEquiv (leviEquivProd hk)).symm.trans (prodGlHarishChandra k (n - k))).trans
        (prodGlInvariantsEquivWeylInvariants k (n - k)) := (rfl)

/-- Strict PBW filtration compatibility for `leviHarishChandra`: `z ∈ Z(U(𝔨))` lies in PBW
filtration degree `≤ d` if and only if `(leviHarishChandra hk z).1` has total degree `≤ d`. -/
@[simp, grind =] theorem leviHarishChandra_mem_pbwFiltration_iff {n k : ℕ} (hk : k ≤ n) (d : ℕ)
    (z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (leviSubalgebra n k))) :
    (z : UniversalEnvelopingAlgebra ℂ (leviSubalgebra n k)) ∈
        TauCeti.UniversalEnvelopingAlgebra.pbwFiltration ℂ (leviSubalgebra n k) d ↔
      (leviHarishChandra hk z : MvPolynomial (Fin (k + (n - k))) ℂ).totalDegree ≤ d := by
  let z' := (centerMapEquiv (leviEquivProd hk)).symm z
  have hz : centerMapEquiv (leviEquivProd hk) z' = z :=
    (centerMapEquiv (leviEquivProd hk)).apply_symm_apply z
  rw [← hz, centerMapEquiv_mem_pbwFiltration_iff, prodGlHarishChandra_mem_pbwFiltration_iff,
    leviHarishChandra_def, AlgEquiv.trans_apply, AlgEquiv.trans_apply,
    AlgEquiv.symm_apply_apply, coe_prodGlInvariantsEquivWeylInvariants_apply,
    totalDegree_rename_equiv]

/-- Restriction of `alphaAlg n k : U(𝔨) →ₐ[ℂ] Cl(𝔭)` to the center `Z(U(𝔨))`, landing in
`cliffordInvariants n k = Cl(𝔭)^𝔨`. -/
noncomputable def alphaCenterHom (n k : ℕ) :
    Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (leviSubalgebra n k)) →ₐ[ℂ]
      cliffordInvariants n k where
  toFun z := ⟨alphaAlg n k z.1, by
    rw [mem_cliffordInvariants_iff]; intro X
    rw [← alphaAlg_ι, ← map_mul, ← map_mul, (Subalgebra.mem_center_iff.mp z.2) _]⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  commutes' r := Subtype.ext ((alphaAlg n k).commutes r)

/-- Coercion of `alphaCenterHom` to the ambient Clifford algebra. -/
@[simp, grind =] theorem coe_alphaCenterHom_apply (n k : ℕ)
    (z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (leviSubalgebra n k))) :
    (alphaCenterHom n k z : CliffordAlgebra (isotropyQuadraticForm n k)) = alphaAlg n k z.1 :=
  (rfl)

/-- Algebra isomorphism `Cl(𝔭)^𝔨 ≃ₐ[ℂ] (shuffles k (n - k) → ℂ)` transporting
`cliffordInvariantsEquivPi hk` along `boxDiagramEquivShuffle k (n - k)`. -/
noncomputable def cliffordInvariantsEquivShufflePi {n k : ℕ} (hk : k ≤ n) :
    cliffordInvariants n k ≃ₐ[ℂ] (shuffles k (n - k) → ℂ) :=
  (cliffordInvariantsEquivPi hk).trans
    { toFun := fun f σ ↦ f ((boxDiagramEquivShuffle k (n - k)).symm σ)
      invFun := fun g lam ↦ g (boxDiagramEquivShuffle k (n - k) lam)
      left_inv := fun f ↦ funext fun _ ↦ congrArg f
        ((boxDiagramEquivShuffle k (n - k)).symm_apply_apply _)
      right_inv := fun g ↦ funext fun _ ↦ congrArg g
        ((boxDiagramEquivShuffle k (n - k)).apply_symm_apply _)
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      commutes' := fun _ ↦ rfl }

/-- Evaluation of `cliffordInvariantsEquivShufflePi` at a shuffle `σ`. -/
@[simp, grind =] theorem cliffordInvariantsEquivShufflePi_apply {n k : ℕ} (hk : k ≤ n)
    (c : cliffordInvariants n k) (σ : shuffles k (n - k)) :
    cliffordInvariantsEquivShufflePi hk c σ =
      cliffordInvariantsEquivPi hk c ((boxDiagramEquivShuffle k (n - k)).symm σ) := (rfl)

private theorem spinWeight_sum_elim_eq_shuffle_weylVector {n k : ℕ}
    (lam : YoungDiagram.BoxDiagram k (n - k)) :
    Sum.elim (spinRowWeight n k lam + glHalfSum ℂ k)
        (spinColWeight n k lam + glHalfSum ℂ (n - k)) =
      permWeightAction ℂ (k + (n - k)) (boxDiagramEquivShuffle k (n - k) lam).1
        (weylVector ℂ (k + (n - k))) ∘ finSumFinEquiv := by
  funext x; cases x with
  | inl r =>
    simp only [Sum.elim_inl, Pi.add_apply, spinRowWeight_apply, glHalfSum_apply,
      Function.comp_apply, permWeightAction_boxDiagramEquivShuffle_weylVector_inl]
    push_cast; ring
  | inr p =>
    simp only [Sum.elim_inr, Pi.add_apply, spinColWeight_apply, glHalfSum_apply,
      Function.comp_apply, permWeightAction_boxDiagramEquivShuffle_weylVector_inr]
    push_cast; ring

/-- Infinitesimal-character eigenvalue of `alphaCenterHom n k z` on `spinComponent hk lam`:
it equals `(leviHarishChandra hk z)(σ_λ • ρ)`. -/
theorem cliffordInvariantsEquivPi_alphaCenterHom {n k : ℕ} (hk : k ≤ n)
    (z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (leviSubalgebra n k)))
    (lam : YoungDiagram.BoxDiagram k (n - k)) :
    cliffordInvariantsEquivPi hk (alphaCenterHom n k z) lam =
      typeAOrbitEval ℂ k (n - k) (weylVector ℂ (k + (n - k))) (leviHarishChandra hk z)
        (boxDiagramEquivShuffle k (n - k) lam) := by
  let L := Matrix (Fin k) (Fin k) ℂ × Matrix (Fin (n - k)) (Fin (n - k)) ℂ
  let _ : LieRingModule L (SpinModule hk) :=
    LieRingModule.compLieHom (SpinModule hk) (leviEquivProd hk).toLieHom
  let _ : LieModule ℂ L (SpinModule hk) :=
    LieModule.compLieHom (SpinModule hk) (leviEquivProd hk).toLieHom
  have hrep : ∀ u : UniversalEnvelopingAlgebra ℂ L,
      TauCeti.UniversalEnvelopingAlgebra.representation ℂ L (SpinModule hk) u =
        TauCeti.UniversalEnvelopingAlgebra.representation ℂ (leviSubalgebra n k) (SpinModule hk)
          (TauCeti.UniversalEnvelopingAlgebra.map ℂ (leviEquivProd hk : L →ₗ⁅ℂ⁆ _) u) := by
    have hhom : TauCeti.UniversalEnvelopingAlgebra.representation ℂ L (SpinModule hk) =
        (TauCeti.UniversalEnvelopingAlgebra.representation ℂ (leviSubalgebra n k)
          (SpinModule hk)).comp
          (TauCeti.UniversalEnvelopingAlgebra.map ℂ (leviEquivProd hk : L →ₗ⁅ℂ⁆ _)) := by
      apply UniversalEnvelopingAlgebra.hom_ext; refine LieHom.ext fun y ↦ LinearMap.ext fun s ↦ ?_
      change TauCeti.UniversalEnvelopingAlgebra.representation ℂ L (SpinModule hk)
          (UniversalEnvelopingAlgebra.ι ℂ y) s =
        TauCeti.UniversalEnvelopingAlgebra.representation ℂ (leviSubalgebra n k) (SpinModule hk)
          (TauCeti.UniversalEnvelopingAlgebra.map ℂ (leviEquivProd hk : L →ₗ⁅ℂ⁆ _)
            (UniversalEnvelopingAlgebra.ι ℂ y)) s
      rw [TauCeti.UniversalEnvelopingAlgebra.map_ι,
        TauCeti.UniversalEnvelopingAlgebra.representation_ι_apply,
        TauCeti.UniversalEnvelopingAlgebra.representation_ι_apply]
      rfl
    exact fun u ↦ AlgHom.congr_fun hhom u
  let z' := (centerMapEquiv (leviEquivProd hk)).symm z
  have hz'_map : TauCeti.UniversalEnvelopingAlgebra.map ℂ (leviEquivProd hk : L →ₗ⁅ℂ⁆ _) z'.1 =
      z.1 := by
    rw [← coe_centerMapEquiv_apply, (centerMapEquiv (leviEquivProd hk)).apply_symm_apply]
  have hact1 : ((cliffordInvariantsEquivEnd hk (alphaCenterHom n k z) : spinLieEnd hk) :
        Module.End ℂ (SpinModule hk)) (spinHighestWeightVector hk lam) =
      cliffordInvariantsEquivPi hk (alphaCenterHom n k z) lam •
        spinHighestWeightVector hk lam := by
    rw [cliffordInvariantsEquivPi_apply]
    exact coe_endSpinEquivPi_smul_of_mem hk (cliffordInvariantsEquivEnd hk (alphaCenterHom n k z))
      lam (spinHighestWeightVector_mem_spinComponent hk lam)
  have hact2 : ((cliffordInvariantsEquivEnd hk (alphaCenterHom n k z) : spinLieEnd hk) :
        Module.End ℂ (SpinModule hk)) (spinHighestWeightVector hk lam) =
      typeAOrbitEval ℂ k (n - k) (weylVector ℂ (k + (n - k))) (leviHarishChandra hk z)
        (boxDiagramEquivShuffle k (n - k) lam) • spinHighestWeightVector hk lam := by
    rw [coe_cliffordInvariantsEquivEnd_apply, coe_alphaCenterHom_apply,
      ← representation_spinModule_eq, ← hz'_map, ← hrep z'.1]
    have haev := representation_prod_center_eq_aeval (M := SpinModule hk)
      (μ₁ := spinRowWeight n k lam) (μ₂ := spinColWeight n k lam)
      (v := spinHighestWeightVector hk lam)
      (fun r ↦ lie_leviEquivProd_single_left_self_spinHighestWeightVector hk lam r)
      (fun r₁ r₂ hr ↦
        lie_leviEquivProd_single_left_spinHighestWeightVector_eq_zero_of_lt hk lam hr)
      (fun p ↦ lie_leviEquivProd_single_right_self_spinHighestWeightVector hk lam p)
      (fun p₁ p₂ hp ↦
        lie_leviEquivProd_single_right_spinHighestWeightVector_eq_zero_of_lt hk lam hp)
      z' (LieSubmodule.subset_lieSpan (Set.mem_singleton _))
    rw [haev, spinWeight_sum_elim_eq_shuffle_weylVector]
    congr 1
    rw [typeAOrbitEval_apply, leviHarishChandra_def]
    change _ = MvPolynomial.aeval _
      (prodGlInvariantsEquivWeylInvariants k (n - k) (prodGlHarishChandra k (n - k) z')).1
    rw [coe_prodGlInvariantsEquivWeylInvariants_apply, MvPolynomial.aeval_rename]
  exact smul_left_injective ℂ (spinHighestWeightVector_ne_zero hk lam) (hact1.symm.trans hact2)

/-- Commutativity of the central Harish-Chandra / Clifford / Weyl-orbit evaluation square:
`cliffordInvariantsEquivShufflePi hk (alphaCenterHom n k z)` equals
`typeAOrbitEval ℂ k (n - k) (weylVector ℂ (k + (n - k))) (leviHarishChandra hk z)`. -/
theorem cliffordInvariantsEquivShufflePi_alphaCenterHom {n k : ℕ} (hk : k ≤ n)
    (z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (leviSubalgebra n k))) :
    cliffordInvariantsEquivShufflePi hk (alphaCenterHom n k z) =
      typeAOrbitEval ℂ k (n - k) (weylVector ℂ (k + (n - k))) (leviHarishChandra hk z) := by
  funext σ
  rw [cliffordInvariantsEquivShufflePi_apply, cliffordInvariantsEquivPi_alphaCenterHom,
    (boxDiagramEquivShuffle k (n - k)).apply_symm_apply]

/-- Surjectivity of `alphaCenterHom n k : Z(U(𝔨)) → Cl(𝔭)^𝔨` for `k ≤ n`. -/
theorem alphaCenterHom_surjective {n k : ℕ} (hk : k ≤ n) :
    Function.Surjective (alphaCenterHom n k) := fun c ↦ by
  obtain ⟨p, hp⟩ := typeAOrbitEval_surjective ℂ k (n - k) (weylVector_injective ℂ (k + (n - k)))
    (cliffordInvariantsEquivShufflePi hk c)
  refine ⟨(leviHarishChandra hk).symm p, (cliffordInvariantsEquivShufflePi hk).injective ?_⟩
  rw [cliffordInvariantsEquivShufflePi_alphaCenterHom, (leviHarishChandra hk).apply_symm_apply, hp]

/-- Kernel of `alphaCenterHom n k` transported along `leviHarishChandra hk` equals
`typeAShiftedIdeal ℂ k (n - k) (weylVector ℂ (k + (n - k)))`. -/
theorem map_ker_alphaCenterHom_eq_typeAShiftedIdeal {n k : ℕ} (hk : k ≤ n) :
    Ideal.map (leviHarishChandra hk).toRingHom (RingHom.ker (alphaCenterHom n k).toRingHom) =
      typeAShiftedIdeal ℂ k (n - k) (weylVector ℂ (k + (n - k))) := by
  rw [← ker_typeAOrbitEval_eq_typeAShiftedIdeal ℂ k (n - k) (weylVector_injective ℂ (k + (n - k)))]
  ext p
  rw [Ideal.mem_map_iff_of_surjective (leviHarishChandra hk).toRingHom
    (leviHarishChandra hk).surjective]
  refine ⟨?_, ?_⟩
  · rintro ⟨z, hz, rfl⟩
    rw [RingHom.mem_ker] at hz ⊢
    change alphaCenterHom n k z = 0 at hz
    change typeAOrbitEval ℂ k (n - k) (weylVector ℂ (k + (n - k))) (leviHarishChandra hk z) = 0
    rw [← cliffordInvariantsEquivShufflePi_alphaCenterHom, hz, map_zero]
  · intro hp
    rw [RingHom.mem_ker] at hp
    refine ⟨(leviHarishChandra hk).symm p, ?_, (leviHarishChandra hk).apply_symm_apply p⟩
    rw [RingHom.mem_ker]
    change alphaCenterHom n k ((leviHarishChandra hk).symm p) = 0
    apply (cliffordInvariantsEquivShufflePi hk).injective
    rw [map_zero, cliffordInvariantsEquivShufflePi_alphaCenterHom,
      (leviHarishChandra hk).apply_symm_apply]
    exact hp

/-- Concrete Grassmannian witness (`n = 4, k = 2`, `|W_𝔨| = 4`) showing that scaling
`orbitLagrangeBasis` by `1 / |W_𝔨|` evaluates at `σ` to `1 / 4 ≠ 1`. -/
theorem lemma22_normalized_interpolator_ne_one_four_two :
    let ρ := Module.Dual.eval ℂ (Fin 4 → ℂ) (weylVector ℂ 4)
    let hReg := injective_dual_dual_eval (weylVector_injective ℂ 4)
    ∀ σ : shuffles 2 2,
      orbitEval (permWeightAction ℂ 4).dual (youngSubgroup 2 2) (shuffles 2 2) ρ
        ((Nat.card (youngSubgroup 2 2) : ℂ)⁻¹ •
          orbitLagrangeBasis (permWeightAction ℂ 4).dual (youngSubgroup 2 2) (shuffles 2 2) ρ
            hReg σ) σ = (1 / 4 : ℂ) ∧ (1 / 4 : ℂ) ≠ 1 := by
  intro ρ hReg σ
  have hcard : Nat.card (youngSubgroup 2 2) = 4 := by
    rw [Nat.card_congr (youngSubgroupMulEquiv 2 2).symm.toEquiv, Nat.card_prod,
      Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    decide
  refine ⟨?_, by norm_num⟩
  rw [orbitEval_inv_card_smul_orbitLagrangeBasis_self _ _ _ _
    (existsUnique_youngSubgroup_mul_shuffle 2 2) hReg σ, hcard]
  norm_num

/-- Evaluation of `Wk`-invariant polynomials on an arbitrary indexed family of weights `γ : I → V^*`
(modeling the commutative projection subalgebra `Pr(S)` of pairwise non-isomorphic summands with
disjoint `Wk`-orbits when `rank 𝔨 < rank 𝔤` or `S` is not multiplicity-free). -/
noncomputable def disjointOrbitEval {K Wk V I : Type*} [CommRing K] [Group Wk]
    [AddCommGroup V] [Module K V] (ρWk : Representation K Wk V) (γ : I → Module.Dual K V) :
    ρWk.symmetricAlgebraInvariants →ₐ[K] (I → K) :=
  AlgHom.pi fun i : I ↦ (SymmetricAlgebra.lift (γ i)).comp ρWk.symmetricAlgebraInvariants.val

/-- Evaluation of `disjointOrbitEval` at an index `i`. -/
@[simp, grind =] theorem disjointOrbitEval_apply {K Wk V I : Type*} [CommRing K] [Group Wk]
    [AddCommGroup V] [Module K V] (ρWk : Representation K Wk V) (γ : I → Module.Dual K V)
    (p : ρWk.symmetricAlgebraInvariants) (i : I) :
    disjointOrbitEval ρWk γ p i = SymmetricAlgebra.lift (γ i) p.1 := (rfl)

/-- Surjectivity of `disjointOrbitEval` over any field of characteristic zero whenever the weights
`{γ i | i : I}` lie in pairwise disjoint `Wk`-orbits (without assuming trivial `Wk`-stabilizers). -/
theorem disjointOrbitEval_surjective {K Wk V I : Type*} [Field K] [CharZero K] [Group Wk]
    [Finite Wk] [Finite I] [AddCommGroup V] [Module K V] (ρWk : Representation K Wk V)
    (γ : I → Module.Dual K V) (hDisj : ∀ {i j : I} (w : Wk), ρWk.dual w (γ i) = γ j → i = j) :
    Function.Surjective (disjointOrbitEval ρWk γ) := by
  classical
  let _ := Fintype.ofFinite Wk
  let _ := Fintype.ofFinite I
  let S : Finset (Module.Dual K V) := Finset.univ.image fun q : Wk × I ↦ ρWk.dual q.1 (γ q.2)
  have hQ : ∀ i : I, ∃ Q : SymmetricAlgebra K V,
      SymmetricAlgebra.lift (γ i) Q = 1 ∧
        ∀ μ ∈ S.erase (γ i), SymmetricAlgebra.lift μ Q = 0 := fun i ↦ by
    have hsep : ∀ μ : {μ // μ ∈ S.erase (γ i)}, ∃ v : V, γ i v ≠ μ.1 v := fun μ ↦ by
      by_contra! hall
      exact (Finset.mem_erase.mp μ.2).1 (LinearMap.ext fun v ↦ (hall v).symm)
    choose v_sep hv_sep using hsep
    let factor (μ : {μ // μ ∈ S.erase (γ i)}) : SymmetricAlgebra K V :=
      (γ i (v_sep μ) - μ.1 (v_sep μ))⁻¹ •
        (SymmetricAlgebra.ι K V (v_sep μ) - algebraMap K _ (μ.1 (v_sep μ)))
    refine ⟨∏ μ ∈ (S.erase (γ i)).attach, factor μ, ?_, ?_⟩
    · rw [map_prod]; refine Finset.prod_eq_one fun μ _ ↦ ?_
      simp only [factor, map_smul, map_sub, SymmetricAlgebra.lift_ι_apply, AlgHom.commutes,
        Algebra.algebraMap_self_apply, smul_eq_mul]
      exact inv_mul_cancel₀ (sub_ne_zero.mpr (hv_sep μ))
    · intro ν hν; rw [map_prod]
      refine Finset.prod_eq_zero (Finset.mem_attach _ ⟨ν, hν⟩) ?_
      simp [factor]
  choose Q hQ1 hQ0 using hQ
  have hsum_eval (i j : I) :
      SymmetricAlgebra.lift (γ j) (∑ w : Wk, ρWk.symmetricAlgebra w (Q i)) =
        if j = i then ((Finset.univ.filter fun w : Wk ↦ ρWk.dual w⁻¹ (γ i) = γ i).card : K)
        else 0 := by
    rw [map_sum]
    have hterm (w : Wk) :
        SymmetricAlgebra.lift (γ j) (ρWk.symmetricAlgebra w (Q i)) =
          if ρWk.dual w⁻¹ (γ j) = γ i then 1 else 0 := by
      have hg : γ j = ρWk.dual 1 (γ j) := by rw [map_one, one_apply_eq_self]
      conv_lhs => rw [hg]
      rw [lift_dual_symmetricAlgebra, mul_one]
      split_ifs with heq
      · rw [heq, hQ1 i]
      · exact hQ0 i _ (Finset.mem_erase.mpr ⟨heq, Finset.mem_image.mpr ⟨(w⁻¹, j), by simp⟩⟩)
    simp_rw [hterm]
    split_ifs with hji
    · subst hji; rw [Finset.sum_boole]
    · refine Finset.sum_eq_zero fun w _ ↦ ite_eq_right fun heq ↦ hji (hDisj w⁻¹ heq)
  let P (i : I) : ρWk.symmetricAlgebraInvariants :=
    ⟨((Finset.univ.filter fun w : Wk ↦ ρWk.dual w⁻¹ (γ i) = γ i).card : K)⁻¹ •
      ∑ w : Wk, ρWk.symmetricAlgebra w (Q i), by
      rw [Representation.mem_symmetricAlgebraInvariants]; intro u; rw [map_smul, map_sum]
      congr 1
      refine Fintype.sum_equiv (Equiv.mulLeft u) _ _ fun w ↦ ?_
      change ρWk.symmetricAlgebra u (ρWk.symmetricAlgebra w (Q i)) =
        ρWk.symmetricAlgebra (u * w) (Q i)
      rw [map_mul, mul_apply_eq_comp]⟩
  have hP_eval (i j : I) : disjointOrbitEval ρWk γ (P i) j = if j = i then 1 else 0 := by
    rw [disjointOrbitEval_apply]; dsimp only [P]
    rw [map_smul, hsum_eval, smul_eq_mul]
    split_ifs with hji
    · have hne : (Finset.univ.filter fun w : Wk ↦ ρWk.dual w⁻¹ (γ i) = γ i).Nonempty :=
        ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [inv_one, map_one, one_apply_eq_self]⟩⟩
      exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hne.card_ne_zero)
    · exact mul_zero _
  intro a; refine ⟨∑ i : I, a i • P i, ?_⟩
  ext j; rw [map_sum, Finset.sum_apply]
  simp_rw [map_smul, Pi.smul_apply, hP_eval, smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hne; rw [ite_eq_right (Ne.symm hne), mul_zero]
  · exact fun h ↦ absurd (Finset.mem_univ j) h

/-! ### Filtered Structure Theorem for `Cl(𝔭)^𝔨` (Theorem 1.4) -/

/-- Algebra homomorphism `weylInvariants ℂ k (n - k) →ₐ[ℂ] cliffordInvariants n k` obtained by
composing `(leviHarishChandra hk).symm` with `alphaCenterHom n k`. -/
noncomputable def alphaWeylHom {n k : ℕ} (hk : k ≤ n) :
    weylInvariants ℂ k (n - k) →ₐ[ℂ] cliffordInvariants n k :=
  (alphaCenterHom n k).comp (leviHarishChandra hk).symm.toAlgHom

/-- Evaluates `alphaWeylHom` on a Weyl-invariant polynomial `p`. -/
@[simp, grind =] theorem alphaWeylHom_apply {n k : ℕ} (hk : k ≤ n)
    (p : weylInvariants ℂ k (n - k)) :
    alphaWeylHom hk p = alphaCenterHom n k ((leviHarishChandra hk).symm p) := (rfl)

/-- Transporting `alphaWeylHom hk p` along `cliffordInvariantsEquivShufflePi` yields Weyl-orbit
evaluation `typeAOrbitEval`. -/
theorem cliffordInvariantsEquivShufflePi_alphaWeylHom {n k : ℕ} (hk : k ≤ n)
    (p : weylInvariants ℂ k (n - k)) :
    cliffordInvariantsEquivShufflePi hk (alphaWeylHom hk p) =
      typeAOrbitEval ℂ k (n - k) (weylVector ℂ (k + (n - k))) p := by
  rw [alphaWeylHom_apply, cliffordInvariantsEquivShufflePi_alphaCenterHom,
    (leviHarishChandra hk).apply_symm_apply]

/-- Filtered algebra isomorphism
`weylInvariants ℂ k (n - k) ⧸ typeAShiftedIdeal ℂ k (n - k) ρ ≃ₐ[ℂ] cliffordInvariants n k`
induced by the Harish-Chandra isomorphism and `α : U(𝔨) → Cl(𝔭)`. -/
noncomputable def structureAlgEquiv {n k : ℕ} (hk : k ≤ n) :
    (weylInvariants ℂ k (n - k) ⧸
      typeAShiftedIdeal ℂ k (n - k) (weylVector ℂ (k + (n - k)))) ≃ₐ[ℂ]
      cliffordInvariants n k :=
  (typeAShiftedQuotientAlgEquiv ℂ k (n - k) (weylVector_injective ℂ (k + (n - k)))).trans
    (cliffordInvariantsEquivShufflePi hk).symm

/-- Evaluates `structureAlgEquiv hk` on a quotient class `Ideal.Quotient.mk _ p`. -/
@[simp, grind =] theorem structureAlgEquiv_mk {n k : ℕ} (hk : k ≤ n)
    (p : weylInvariants ℂ k (n - k)) :
    structureAlgEquiv hk
        (Ideal.Quotient.mk (typeAShiftedIdeal ℂ k (n - k) (weylVector ℂ (k + (n - k)))) p) =
      alphaWeylHom hk p := by
  apply (cliffordInvariantsEquivShufflePi hk).injective
  rw [structureAlgEquiv, AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply,
    typeAShiftedQuotientAlgEquiv_mk, cliffordInvariantsEquivShufflePi_alphaWeylHom]

/-- Forward filtration inclusion for `alphaWeylHom`: a polynomial of total degree `≤ d` maps into
`CliffordAlgebra.filtration (isotropyQuadraticForm n k) (2 * d)`. -/
theorem alphaWeylHom_mem_filtration_two_mul {n k d : ℕ} (hk : k ≤ n)
    {p : weylInvariants ℂ k (n - k)} (hp : p.1.totalDegree ≤ d) :
    (alphaWeylHom hk p : CliffordAlgebra (isotropyQuadraticForm n k)) ∈
      CliffordAlgebra.filtration (isotropyQuadraticForm n k) (2 * d) := by
  rw [alphaWeylHom_apply, coe_alphaCenterHom_apply]
  refine alphaAlg_mem_filtration_two_mul ?_
  rw [leviHarishChandra_mem_pbwFiltration_iff hk d, (leviHarishChandra hk).apply_symm_apply]
  exact hp

/-- Image `α(s_λ) ∈ Cl(𝔭)^𝔨` of the box Schur polynomial `firstVarsSchur ℂ k (n - k) lam.1`. -/
noncomputable def alphaSchur {n k : ℕ} (hk : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k)) : cliffordInvariants n k :=
  alphaWeylHom hk (firstVarsSchur ℂ k (n - k) lam.1)

/-- Unfolds `alphaSchur`. -/
theorem alphaSchur_def {n k : ℕ} (hk : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k)) :
    alphaSchur hk lam = alphaWeylHom hk (firstVarsSchur ℂ k (n - k) lam.1) := (rfl)

/-- Each `alphaSchur hk lam` has Clifford filtration degree at most `2 * |λ|`. -/
theorem alphaSchur_mem_filtration {n k : ℕ} (hk : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k)) :
    (alphaSchur hk lam : CliffordAlgebra (isotropyQuadraticForm n k)) ∈
      CliffordAlgebra.filtration (isotropyQuadraticForm n k) (2 * lam.1.card) := by
  refine alphaWeylHom_mem_filtration_two_mul hk ?_
  have hhom : (firstVarsSchur ℂ k (n - k) lam.1).1.IsHomogeneous lam.1.card := by
    rw [coe_firstVarsSchur]
    exact TauCeti.isHomogeneous_diagramSchurPoly.rename_isHomogeneous
  by_cases h0 : (firstVarsSchur ℂ k (n - k) lam.1).1 = 0
  · rw [h0, MvPolynomial.totalDegree_zero]; exact Nat.zero_le _
  · exact (hhom.totalDegree h0).le

/-- `{alphaSchur hk lam | λ ∈ ℬ(k, n - k)}` is a `ℂ`-basis of `cliffordInvariants n k`. -/
noncomputable def alphaSchurBasis {n k : ℕ} (hk : k ≤ n) :
    Module.Basis (YoungDiagram.BoxDiagram k (n - k)) ℂ (cliffordInvariants n k) :=
  (basisQuotientTypeAShiftedIdeal ℂ k (n - k) (weylVector_injective ℂ (k + (n - k)))).map
    (structureAlgEquiv hk).toLinearEquiv

/-- Evaluates `alphaSchurBasis` on a box diagram `lam`. -/
@[simp, grind =] theorem alphaSchurBasis_apply {n k : ℕ} (hk : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k)) :
    alphaSchurBasis hk lam = alphaSchur hk lam := by
  rw [alphaSchurBasis, Module.Basis.map_apply, basisQuotientTypeAShiftedIdeal_apply,
    AlgEquiv.toLinearEquiv_apply, structureAlgEquiv_mk, alphaSchur_def]

section NormalOrderedFiltration

private def cliffordPlusRange (n k : ℕ) :
    Submodule ℂ (CliffordAlgebra (isotropyQuadraticForm n k)) :=
  LinearMap.range ((ι (isotropyQuadraticForm n k)).comp (isotropyPlus n k).subtype)

private def cliffordMinusRange (n k : ℕ) :
    Submodule ℂ (CliffordAlgebra (isotropyQuadraticForm n k)) :=
  LinearMap.range ((ι (isotropyQuadraticForm n k)).comp (isotropyMinus n k).subtype)

private def normalOrderedStep (n k : ℕ) (m : ℕ) :
    Submodule ℂ (CliffordAlgebra (isotropyQuadraticForm n k)) :=
  ⨆ p : {ab : ℕ × ℕ // ab.1 + ab.2 ≤ m},
    (cliffordPlusRange n k ^ p.1.1) * (cliffordMinusRange n k ^ p.1.2)

private theorem normalOrderedStep_mono {n k : ℕ} : Monotone (normalOrderedStep n k) :=
  fun _ _ h ↦ iSup_le fun p ↦ le_iSup_of_le ⟨p.1, p.2.trans h⟩ le_rfl

private theorem plus_mul_normalOrderedStep {n k m : ℕ} (u : isotropyPlus n k)
    {z : CliffordAlgebra (isotropyQuadraticForm n k)} (hz : z ∈ normalOrderedStep n k m) :
    ι (isotropyQuadraticForm n k) u.1 * z ∈ normalOrderedStep n k (m + 1) := by
  have hle : normalOrderedStep n k m ≤ (normalOrderedStep n k (m + 1)).comap
      (LinearMap.mulLeft ℂ (ι (isotropyQuadraticForm n k) u.1)) := by
    refine iSup_le fun p ↦ Submodule.mul_le.mpr fun x hx y hy ↦ ?_
    rw [Submodule.mem_comap, LinearMap.mulLeft_apply, ← mul_assoc]
    have hu : ι (isotropyQuadraticForm n k) u.1 ∈ cliffordPlusRange n k := ⟨u, rfl⟩
    have hux : ι (isotropyQuadraticForm n k) u.1 * x ∈ cliffordPlusRange n k ^ (p.1.1 + 1) := by
      rw [pow_succ']; exact Submodule.mul_mem_mul hu hx
    exact Submodule.mem_iSup_of_mem ⟨(p.1.1 + 1, p.1.2), by omega⟩ (Submodule.mul_mem_mul hux hy)
  exact hle hz

private theorem minus_mul_plus_pow_mul_minus_pow {n k : ℕ} :
    ∀ (a b : ℕ) (v : isotropyMinus n k) {x y : CliffordAlgebra (isotropyQuadraticForm n k)},
      x ∈ cliffordPlusRange n k ^ a → y ∈ cliffordMinusRange n k ^ b →
      ι (isotropyQuadraticForm n k) v.1 * (x * y) ∈ normalOrderedStep n k (a + b + 1)
  | 0, b, v, x, y, hx, hy => by
    rw [pow_zero] at hx
    obtain ⟨r, rfl⟩ := Submodule.mem_one.mp hx
    rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, mul_smul_comm]
    refine Submodule.smul_mem _ r ?_
    have hv : ι (isotropyQuadraticForm n k) v.1 ∈ cliffordMinusRange n k := ⟨v, rfl⟩
    have hvy : ι (isotropyQuadraticForm n k) v.1 * y ∈ cliffordMinusRange n k ^ (b + 1) := by
      rw [pow_succ']; exact Submodule.mul_mem_mul hv hy
    refine Submodule.mem_iSup_of_mem ⟨(0, b + 1), by omega⟩ ?_
    dsimp only
    rw [pow_zero, one_mul]
    exact hvy
  | a + 1, b, v, x, y, hx, hy => by
    rw [pow_succ'] at hx
    have hlin : cliffordPlusRange n k * cliffordPlusRange n k ^ a ≤
        (normalOrderedStep n k (a + 1 + b + 1)).comap
          ((LinearMap.mulLeft ℂ (ι (isotropyQuadraticForm n k) v.1)).comp
            (LinearMap.mulRight ℂ y)) := by
      refine Submodule.mul_le.mpr fun w hw x' hx' ↦ ?_
      obtain ⟨u, rfl⟩ := hw
      rw [Submodule.mem_comap, LinearMap.comp_apply, LinearMap.mulLeft_apply,
        LinearMap.mulRight_apply, LinearMap.comp_apply, Submodule.coe_subtype]
      have hcomm : ι (isotropyQuadraticForm n k) v.1 * ι (isotropyQuadraticForm n k) u.1 =
          algebraMap ℂ _ (2 * isotropyBilinForm n k v.1 u.1) -
            ι (isotropyQuadraticForm n k) u.1 * ι (isotropyQuadraticForm n k) v.1 :=
        eq_sub_of_add_eq' (ι_mul_ι_add_swap_isotropyQuadraticForm n k u.1 v.1 ▸
          by rw [isotropyBilinForm_comm n k u.1 v.1])
      rw [mul_assoc (ι _ u.1) x' y, ← mul_assoc (ι _ v.1), hcomm, sub_mul, mul_assoc]
      refine sub_mem ?_ ?_
      · rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
        exact Submodule.smul_mem _ _ <| normalOrderedStep_mono (by omega) <|
          Submodule.mem_iSup_of_mem ⟨(a, b), le_rfl⟩ (Submodule.mul_mem_mul hx' hy)
      · have hih := minus_mul_plus_pow_mul_minus_pow a b v hx' hy
        simpa [Nat.add_right_comm, Nat.add_assoc] using plus_mul_normalOrderedStep u hih
    exact hlin hx

private theorem filtration_le_normalOrderedStep {n k : ℕ} (hk : k ≤ n) :
    ∀ m : ℕ, CliffordAlgebra.filtration (isotropyQuadraticForm n k) m ≤ normalOrderedStep n k m
  | 0 => by
    rw [CliffordAlgebra.filtration_le_iff]
    intro l hl
    have hnil : l = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hl)
    subst hnil; simp only [List.map_nil, List.prod_nil]
    exact Submodule.mem_iSup_of_mem ⟨(0, 0), le_rfl⟩
      (by dsimp only; rw [pow_zero, pow_zero, mul_one]; exact Submodule.mem_one.mpr ⟨1, map_one _⟩)
  | m + 1 => by
    rw [CliffordAlgebra.filtration_le_iff]
    intro l hl
    rcases l with _ | ⟨w, tail⟩
    · simp only [List.map_nil, List.prod_nil]
      exact normalOrderedStep_mono (Nat.zero_le _)
        (filtration_le_normalOrderedStep hk 0
          (CliffordAlgebra.prod_map_ι_mem_filtration _ (l := []) le_rfl))
    · simp only [List.map_cons, List.prod_cons]
      have htail : (tail.map (ι (isotropyQuadraticForm n k))).prod ∈ normalOrderedStep n k m :=
        filtration_le_normalOrderedStep hk m
          (CliffordAlgebra.prod_map_ι_mem_filtration _ (by simpa using hl))
      obtain ⟨⟨⟨up, vm⟩, z⟩, hw⟩ := (grassmannPolarization hk).decompositionEquiv.surjective w
      obtain ⟨u₀, rfl⟩ := (isotropyPlusEquivW hk).surjective up
      obtain ⟨v₀, rfl⟩ := (isotropyMinusEquivW' hk).surjective vm
      have hz : z = 0 := grassmannPolarization_line_eq_zero hk z
      subst hz
      rw [← hw, TauCeti.SpinPolarizationData.decompositionEquiv_apply, ZeroMemClass.coe_zero,
        add_zero, coe_isotropyPlusEquivW, coe_isotropyMinusEquivW', map_add, add_mul]
      refine add_mem (plus_mul_normalOrderedStep u₀ htail) ?_
      have hvm_le : normalOrderedStep n k m ≤ (normalOrderedStep n k (m + 1)).comap
          (LinearMap.mulLeft ℂ (ι (isotropyQuadraticForm n k) v₀.1)) := by
        refine iSup_le fun p ↦ Submodule.mul_le.mpr fun x hx y hy ↦ ?_
        rw [Submodule.mem_comap, LinearMap.mulLeft_apply]
        exact normalOrderedStep_mono (by have := p.2; omega)
          (minus_mul_plus_pow_mul_minus_pow p.1.1 p.1.2 v₀ hx hy)
      exact hvm_le htail

private theorem blockDiagMatrix_one_zero (n k : ℕ) :
    blockDiagMatrix (1 : Matrix (Fin k) (Fin k) ℂ)
      (0 : Matrix (Fin (n - k)) (Fin (n - k)) ℂ) =
      Matrix.diagonal (fun a : Fin n ↦ if (a : ℕ) < k then (1 : ℂ) else 0) := by
  ext a b
  rw [blockDiagMatrix_apply, Matrix.diagonal_apply]
  by_cases ha : (a : ℕ) < k
  · by_cases hb : (b : ℕ) < k
    · simp [ha, hb, Matrix.one_apply, Fin.ext_iff]
    · have hab : a ≠ b := fun h ↦ hb (h ▸ ha)
      simp [ha, hb, hab]
  · simp [ha]

private theorem isotropyBracket_one_left_plus {n k : ℕ} (hk : k ≤ n) (u : isotropyPlus n k) :
    isotropyBracket (leviEquivProd hk (1, 0)) u.1 = u.1 := by
  apply Subtype.ext; ext i j
  rw [coe_isotropyBracket, coe_leviEquivProd_apply, Ring.lie_def, Matrix.sub_apply,
    blockDiagMatrix_one_zero, Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases hij : (i : ℕ) < k ∧ k ≤ (j : ℕ)
  · have hnj : ¬ (j : ℕ) < k := not_lt.mpr hij.2
    simp [hij.1, hnj]
  · have hu0 := mem_isotropyPlus_iff.mp u.2 i j hij
    simp [hu0]

private theorem isotropyBracket_one_left_minus {n k : ℕ} (hk : k ≤ n) (v : isotropyMinus n k) :
    isotropyBracket (leviEquivProd hk (1, 0)) v.1 = -v.1 := by
  apply Subtype.ext; ext i j
  rw [coe_isotropyBracket, coe_leviEquivProd_apply, Ring.lie_def, Matrix.sub_apply,
    Submodule.coe_neg, Matrix.neg_apply, blockDiagMatrix_one_zero, Matrix.diagonal_mul,
    Matrix.mul_diagonal]
  by_cases hij : k ≤ (i : ℕ) ∧ (j : ℕ) < k
  · have hni : ¬ (i : ℕ) < k := not_lt.mpr hij.1
    simp [hni, hij.2]
  · have hv0 := mem_isotropyMinus_iff.mp v.2 i j hij
    simp [hv0]

private theorem lie_assoc_mul {A : Type*} [Ring A] (z x y : A) :
    ⁅z, x * y⁆ = ⁅z, x⁆ * y + x * ⁅z, y⁆ := by
  simp only [Ring.lie_def]; noncomm_ring

private theorem alphaLie_one_left_mem_normalOrdered {n k : ℕ} (hk : k ≤ n) (a b : ℕ)
    {z : CliffordAlgebra (isotropyQuadraticForm n k)}
    (hz : z ∈ (cliffordPlusRange n k ^ a) * (cliffordMinusRange n k ^ b)) :
    ⁅alphaLie n k (leviEquivProd hk (1, 0)), z⁆ = ((a : ℂ) - (b : ℂ)) • z := by
  let X₀ := leviEquivProd hk (1, 0)
  have hplus : ∀ (m : ℕ) {x}, x ∈ cliffordPlusRange n k ^ m →
      ⁅alphaLie n k X₀, x⁆ = (m : ℂ) • x := by
    intro m x hx
    induction hx using Submodule.pow_induction_on_left' with
    | algebraMap r =>
      rw [Ring.lie_def, Algebra.commutes, sub_self, Nat.cast_zero, zero_smul]
    | add _ _ _ _ _ ih₁ ih₂ => rw [lie_add, ih₁, ih₂, smul_add]
    | mem_mul w hw m x' _ ih =>
      obtain ⟨u, rfl⟩ := hw
      dsimp only [LinearMap.comp_apply, Submodule.coe_subtype]
      rw [lie_assoc_mul, alphaLie_lie_ι, isotropyBracket_one_left_plus hk u, ih,
        mul_smul_comm, Nat.cast_succ, add_smul, one_smul, add_comm]
  have hminus : ∀ (m : ℕ) {y}, y ∈ cliffordMinusRange n k ^ m →
      ⁅alphaLie n k X₀, y⁆ = -(m : ℂ) • y := by
    intro m y hy
    induction hy using Submodule.pow_induction_on_left' with
    | algebraMap r =>
      rw [Ring.lie_def, Algebra.commutes, sub_self, Nat.cast_zero, neg_zero, zero_smul]
    | add _ _ _ _ _ ih₁ ih₂ => rw [lie_add, ih₁, ih₂, smul_add]
    | mem_mul w hw m y' _ ih =>
      obtain ⟨v, rfl⟩ := hw
      dsimp only [LinearMap.comp_apply, Submodule.coe_subtype]
      rw [lie_assoc_mul, alphaLie_lie_ι, isotropyBracket_one_left_minus hk v, map_neg, neg_mul,
        ih, mul_smul_comm, Nat.cast_succ, neg_add_rev, add_smul, neg_smul, neg_smul, one_smul]
  refine Submodule.mul_induction_on hz (fun x hx y hy ↦ ?_) (fun u v ihu ihv ↦ ?_)
  · rw [lie_assoc_mul, hplus a hx, hminus b hy, smul_mul_assoc, mul_smul_comm,
      sub_eq_add_neg, add_smul]
  · rw [lie_add, ihu, ihv, smul_add]

private theorem ker_inter_biSup_eigenspace {ι W : Type*} [AddCommGroup W] [Module ℂ W]
    (T : Module.End ℂ W) (S₀ : Submodule ℂ W) (hS₀ : ∀ w ∈ S₀, T w = 0)
    (N : ι → Submodule ℂ W) (eig : ι → ℂ) :
    ∀ (t : Finset ι), (∀ j ∈ t, eig j ≠ 0) → (∀ j ∈ t, ∀ w ∈ N j, T w = eig j • w) →
      ∀ c ∈ S₀ ⊔ ⨆ j ∈ t, N j, T c = 0 → c ∈ S₀ := by
  classical
  intro t
  induction t using Finset.induction_on with
  | empty =>
    intro _ _ c hc _
    simpa using hc
  | insert j₀ t' hj₀ ih =>
    intro hne heig c hc hTc
    rw [Finset.iSup_insert, ← sup_assoc, sup_comm S₀ (N j₀), sup_assoc] at hc
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hc
    have hT_keep : ∀ z ∈ S₀ ⊔ ⨆ j ∈ t', N j, T z ∈ S₀ ⊔ ⨆ j ∈ t', N j := by
      have hle : S₀ ⊔ (⨆ j ∈ t', N j) ≤ (S₀ ⊔ ⨆ j ∈ t', N j).comap T := by
        refine sup_le (fun w hw ↦ ?_) (iSup₂_le fun j hj w hw ↦ ?_)
        · rw [Submodule.mem_comap, hS₀ w hw]; exact Submodule.zero_mem _
        · rw [Submodule.mem_comap, heig j (Finset.mem_insert_of_mem hj) w hw]
          exact Submodule.mem_sup_right
            (Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem hj (Submodule.smul_mem _ _ hw)))
      exact fun z hz ↦ hle hz
    have hTx : T x = eig j₀ • x := heig j₀ (Finset.mem_insert_self _ _) x hx
    have hdiff_eq : T y - eig j₀ • y = -(eig j₀ • (x + y)) := by
      have hTy : T y = -T x := eq_neg_of_add_eq_zero_right (by rwa [← map_add])
      rw [hTy, hTx, smul_add]; abel
    have hmem' : -(eig j₀ • (x + y)) ∈ S₀ ⊔ ⨆ j ∈ t', N j := by
      rw [← hdiff_eq]
      exact sub_mem (hT_keep y hy) (Submodule.smul_mem _ _ hy)
    have hT_zero' : T (-(eig j₀ • (x + y))) = 0 := by
      rw [map_neg, map_smul, hTc, smul_zero, neg_zero]
    have hinS₀ := ih (fun j hj ↦ hne j (Finset.mem_insert_of_mem hj))
      (fun j hj ↦ heig j (Finset.mem_insert_of_mem hj)) _ hmem' hT_zero'
    have hnz : -eig j₀ ≠ 0 := neg_ne_zero.mpr (hne j₀ (Finset.mem_insert_self _ _))
    have hscale : (-eig j₀)⁻¹ • (-(eig j₀ • (x + y))) = x + y := by
      rw [← neg_smul, inv_smul_smul₀ hnz]
    exact hscale ▸ S₀.smul_mem _ hinS₀

private theorem cliffordInvariants_inf_filtration_le_diag {n k : ℕ} (hk : k ≤ n) (d : ℕ) :
    CliffordAlgebra.filtration (isotropyQuadraticForm n k) (2 * d + 1) ⊓
        (cliffordInvariants n k).toSubmodule ≤
      ⨆ a ∈ Finset.range (d + 1),
        (cliffordPlusRange n k ^ a) * (cliffordMinusRange n k ^ a) := by
  classical
  rintro c ⟨hcF, hcInv⟩
  have hcStep := filtration_le_normalOrderedStep hk (2 * d + 1) hcF
  let U : Finset (ℕ × ℕ) :=
    ((Finset.range (2 * d + 2)) ×ˢ (Finset.range (2 * d + 2))).filter
      fun ab ↦ ab.1 + ab.2 ≤ 2 * d + 1
  let N (ab : ℕ × ℕ) : Submodule ℂ (CliffordAlgebra (isotropyQuadraticForm n k)) :=
    (cliffordPlusRange n k ^ ab.1) * (cliffordMinusRange n k ^ ab.2)
  let eig (ab : ℕ × ℕ) : ℂ := (ab.1 : ℂ) - (ab.2 : ℂ)
  let S₀ := ⨆ a ∈ Finset.range (d + 1), N (a, a)
  let t := U.filter fun ab ↦ ab.1 ≠ ab.2
  have hc_sup : c ∈ S₀ ⊔ ⨆ ab ∈ t, N ab := by
    have hle : normalOrderedStep n k (2 * d + 1) ≤ S₀ ⊔ ⨆ ab ∈ t, N ab := by
      refine iSup_le fun p ↦ ?_
      by_cases hab : p.1.1 = p.1.2
      · have ha : p.1.1 ∈ Finset.range (d + 1) := by
          have := p.2; rw [Finset.mem_range]; omega
        rw [← hab]
        exact le_sup_of_le_left (le_biSup (fun a ↦ N (a, a)) ha)
      · have hmem : p.1 ∈ t := by
          have := p.2
          simp only [t, U, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
          exact ⟨⟨⟨by omega, by omega⟩, this⟩, hab⟩
        exact le_sup_of_le_right (le_biSup N hmem)
    exact hle hcStep
  let T : Module.End ℂ (CliffordAlgebra (isotropyQuadraticForm n k)) :=
    { toFun := fun z ↦ ⁅alphaLie n k (leviEquivProd hk (1, 0)), z⁆
      map_add' := fun _ _ ↦ lie_add _ _ _
      map_smul' := fun _ _ ↦ lie_smul _ _ _ }
  have hS₀ : ∀ w ∈ S₀, T w = 0 := by
    have hle : S₀ ≤ LinearMap.ker T := iSup₂_le fun a _ w hw ↦ by
      rw [LinearMap.mem_ker]
      change ⁅alphaLie n k (leviEquivProd hk (1, 0)), w⁆ = 0
      rw [alphaLie_one_left_mem_normalOrdered hk a a hw, sub_self, zero_smul]
    exact fun w hw ↦ hle hw
  have hTc : T c = 0 := mem_cliffordInvariants_iff_lie_eq_zero.mp hcInv _
  exact ker_inter_biSup_eigenspace T S₀ hS₀ N eig t
    (fun ab hab ↦ sub_ne_zero.mpr (Nat.cast_injective.ne (Finset.mem_filter.mp hab).2))
    (fun ab _ w hw ↦ alphaLie_one_left_mem_normalOrdered hk ab.1 ab.2 hw) c hc_sup hTc

private theorem plus_ι_sq_eq_zero {n k : ℕ} (u : isotropyPlus n k) :
    ι (isotropyQuadraticForm n k) u.1 * ι (isotropyQuadraticForm n k) u.1 = 0 := by
  rw [ι_sq_scalar, isotropyQuadraticForm_apply]
  have h0 : ((u.1 : Matrix (Fin n) (Fin n) ℂ) * (u.1 : Matrix (Fin n) (Fin n) ℂ)).trace = 0 := by
    rw [Matrix.trace]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]; refine Finset.sum_eq_zero fun l _ ↦ ?_
    by_cases hi : (i : ℕ) < k
    · rw [mem_isotropyPlus_iff.mp u.2 l i (by omega), mul_zero]
    · rw [mem_isotropyPlus_iff.mp u.2 i l (by omega), zero_mul]
  rw [h0, map_zero]

private theorem minus_ι_sq_eq_zero {n k : ℕ} (v : isotropyMinus n k) :
    ι (isotropyQuadraticForm n k) v.1 * ι (isotropyQuadraticForm n k) v.1 = 0 := by
  rw [ι_sq_scalar, isotropyQuadraticForm_apply]
  have h0 : ((v.1 : Matrix (Fin n) (Fin n) ℂ) * (v.1 : Matrix (Fin n) (Fin n) ℂ)).trace = 0 := by
    rw [Matrix.trace]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]; refine Finset.sum_eq_zero fun l _ ↦ ?_
    by_cases hi : (i : ℕ) < k
    · rw [mem_isotropyMinus_iff.mp v.2 i l (by omega), zero_mul]
    · rw [mem_isotropyMinus_iff.mp v.2 l i (by omega), mul_zero]
  rw [h0, map_zero]

private theorem spinAction_cliffordMinusRange_pow_mem {n k : ℕ} (hk : k ≤ n) :
    ∀ (a b : ℕ) {y : CliffordAlgebra (isotropyQuadraticForm n k)},
      y ∈ cliffordMinusRange n k ^ a →
      ∀ {w : ExteriorAlgebra ℂ (grassmannPolarization hk).W},
        w ∈ ⋀[ℂ]^b (grassmannPolarization hk).W →
        (if b < a then
          TauCeti.spinAction (isotropyQuadraticForm n k) (grassmannPolarization hk) y w = 0
         else
          TauCeti.spinAction (isotropyQuadraticForm n k) (grassmannPolarization hk) y w ∈
            ⋀[ℂ]^(b - a) (grassmannPolarization hk).W) := by
  intro a
  induction a with
  | zero =>
    intro b y hy w hw
    rw [pow_zero] at hy
    obtain ⟨r, rfl⟩ := Submodule.mem_one.mp hy
    rw [ite_eq_right (Nat.not_lt_zero b), Nat.sub_zero, Algebra.algebraMap_eq_smul_one,
      map_smul, map_one, LinearMap.smul_apply, one_apply_eq_self]
    exact Submodule.smul_mem _ r hw
  | succ a ih =>
    intro b y hy w hw
    rw [pow_succ'] at hy
    let P : CliffordAlgebra (isotropyQuadraticForm n k) → Prop := fun z ↦
      if b < a + 1 then
        TauCeti.spinAction (isotropyQuadraticForm n k) (grassmannPolarization hk) z w = 0
      else
        TauCeti.spinAction (isotropyQuadraticForm n k) (grassmannPolarization hk) z w ∈
          ⋀[ℂ]^(b - (a + 1)) (grassmannPolarization hk).W
    change P y
    have hadd : ∀ z₁ z₂, P z₁ → P z₂ → P (z₁ + z₂) := fun z₁ z₂ h₁ h₂ ↦ by
      dsimp only [P] at h₁ h₂ ⊢
      split_ifs with hlt
      · rw [ite_eq_left hlt] at h₁ h₂; rw [map_add, LinearMap.add_apply, h₁, h₂, add_zero]
      · rw [ite_eq_right hlt] at h₁ h₂; rw [map_add, LinearMap.add_apply]; exact add_mem h₁ h₂
    refine Submodule.mul_induction_on hy (fun v₀ hv₀ y' hy' ↦ ?_) hadd
    obtain ⟨v, rfl⟩ := hv₀
    dsimp only [P]
    change if b < a + 1 then
        TauCeti.spinAction _ _ (ι _ v.1 * y') w = 0
      else TauCeti.spinAction _ _ (ι _ v.1 * y') w ∈ _
    have hv_eq : v.1 = ((isotropyMinusEquivW' hk v : (grassmannPolarization hk).W') :
        isotropySubspace n k) := (coe_isotropyMinusEquivW' hk v).symm
    rw [map_mul, mul_apply_eq_comp, hv_eq, TauCeti.spinAction_ι_contract]
    have hih := ih b hy' hw
    split_ifs with hlt
    · by_cases hba : b < a
      · rw [ite_eq_left hba] at hih; rw [hih, map_zero]
      · have hbeqa : b = a := by omega
        subst hbeqa
        rw [ite_eq_right (lt_irrefl b), Nat.sub_self] at hih
        exact TauCeti.ExteriorAlgebra.contractLeft_eq_zero_of_mem_exteriorPower_zero _ hih
    · have hge : a < b := by omega
      rw [ite_eq_right (by omega : ¬ b < a)] at hih
      obtain ⟨c, hc⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_pos_of_lt hge).ne'
      rw [hc] at hih
      have hsub : b - (a + 1) = c := by omega
      rw [hsub]
      exact TauCeti.ExteriorAlgebra.contractLeft_mem_exteriorPower _ hih

private theorem spinAction_normalOrdered_eq_zero_of_lt {n k a b : ℕ} (hk : k ≤ n) (hba : b < a)
    {z : CliffordAlgebra (isotropyQuadraticForm n k)}
    (hz : z ∈ (cliffordPlusRange n k ^ a) * (cliffordMinusRange n k ^ a))
    {s : SpinModule hk} (hs : s ∈ spinExteriorPower hk b) :
    cliffordEquivEndSpin hk z s = 0 := by
  apply (spinModuleEquivExterior hk).injective
  rw [map_zero, spinModuleEquivExterior_cliffordEquivEndSpin_apply]
  have hw : spinModuleEquivExterior hk s ∈ ⋀[ℂ]^b (grassmannPolarization hk).W :=
    mem_spinExteriorPower_iff.mp hs
  refine Submodule.mul_induction_on hz (fun x _ y hy ↦ ?_)
    (fun z₁ z₂ h₁ h₂ ↦ by rw [map_add, LinearMap.add_apply, h₁, h₂, add_zero])
  have hy0 := spinAction_cliffordMinusRange_pow_mem hk a b hy hw
  rw [ite_eq_left hba] at hy0
  rw [map_mul, mul_apply_eq_comp, hy0, map_zero]

private theorem spinAction_list_minus_basis {n k : ℕ} (hk : k ≤ n) :
    ∀ (L : List (Lex (Fin k × Fin (n - k)))) (C : Finset (Lex (Fin k × Fin (n - k)))),
      ∃ sign : ℤˣ,
        TauCeti.spinAction (isotropyQuadraticForm n k) (grassmannPolarization hk)
          ((L.map fun y ↦ ι (isotropyQuadraticForm n k) (isotropyMinusUnit hk (ofLex y)).1).prod)
          ((isotropyPlusBasisW hk).ExteriorAlgebra C) =
        if (L.Nodup ∧ ∀ y ∈ L, y ∈ C) then
          ((2 : ℂ) ^ L.length * (sign : ℂ)) •
            (isotropyPlusBasisW hk).ExteriorAlgebra (C \ L.toFinset)
        else 0
  | [], C => ⟨1, by simp⟩
  | y :: L, C => by
    classical
    obtain ⟨signL, hL⟩ := spinAction_list_minus_basis hk L C
    simp only [List.map_cons, List.prod_cons, map_mul, mul_apply_eq_comp]
    have hy : ((isotropyMinusEquivW' hk (isotropyMinusUnit hk (ofLex y)) :
        (grassmannPolarization hk).W') : isotropySubspace n k) =
        (isotropyMinusUnit hk (ofLex y)).1 := coe_isotropyMinusEquivW' hk _
    rw [← hy, TauCeti.spinAction_ι_contract, pairingEquiv_isotropyMinusUnit, map_smul,
      LinearMap.smul_apply, hL]
    by_cases hcond : L.Nodup ∧ ∀ z ∈ L, z ∈ C
    · rw [ite_eq_left hcond, map_smul, TauCeti.ExteriorAlgebra.contractLeft_coord_basis]
      by_cases hyC : y ∈ C \ L.toFinset
      · have hy_not_L : y ∉ L := by
          rw [Finset.mem_sdiff, List.mem_toFinset] at hyC; exact hyC.2
        have hy_in_C : y ∈ C := (Finset.mem_sdiff.mp hyC).1
        have hcond' : (y :: L).Nodup ∧ ∀ z ∈ y :: L, z ∈ C :=
          ⟨List.nodup_cons.mpr ⟨hy_not_L, hcond.1⟩, fun z hz ↦ by
            rcases List.mem_cons.mp hz with rfl | hzL; exacts [hy_in_C, hcond.2 z hzL]⟩
        refine ⟨signL * TauCeti.ExteriorAlgebra.basisEraseSign y (C \ L.toFinset), ?_⟩
        rw [ite_eq_left hyC, ite_eq_left hcond']
        have hsdiff : (C \ L.toFinset).erase y = C \ (y :: L).toFinset := by
          ext z; simp [Finset.mem_erase, Finset.mem_sdiff, and_left_comm]
        rw [hsdiff, Units.smul_def, ← Int.cast_smul_eq_zsmul ℂ, smul_smul, smul_smul]
        congr 1; simp only [List.length_cons, pow_succ, Units.val_mul, Int.cast_mul]; ring
      · have hcond_false : ¬ ((y :: L).Nodup ∧ ∀ z ∈ y :: L, z ∈ C) := by
          rintro ⟨hnodup, hall⟩
          exact hyC (Finset.mem_sdiff.mpr ⟨hall y List.mem_cons_self,
            List.mem_toFinset.not.mpr (List.nodup_cons.mp hnodup).1⟩)
        refine ⟨1, ?_⟩
        rw [ite_eq_right hyC, smul_zero, smul_zero, ite_eq_right hcond_false]
    · have hcond_false : ¬ ((y :: L).Nodup ∧ ∀ z ∈ y :: L, z ∈ C) := by
        rintro ⟨hnodup, hall⟩
        exact hcond ⟨(List.nodup_cons.mp hnodup).2, fun z hz ↦ hall z (List.mem_cons_of_mem y hz)⟩
      exact ⟨1, by rw [ite_eq_right hcond, map_zero, smul_zero, ite_eq_right hcond_false]⟩

private theorem spinAction_list_plus_one {n k : ℕ} (hk : k ≤ n)
    (A : Finset (Lex (Fin k × Fin (n - k)))) :
    TauCeti.spinAction (isotropyQuadraticForm n k) (grassmannPolarization hk)
        (((A.sort.map fun x ↦
          ι (isotropyQuadraticForm n k) (isotropyPlusUnit hk (ofLex x)).1)).prod) 1 =
      (isotropyPlusBasisW hk).ExteriorAlgebra A := by
  rw [(isotropyPlusBasisW hk).exteriorAlgebra_eq_prod_map_sort]
  have hl : ∀ L : List (Lex (Fin k × Fin (n - k))),
      TauCeti.spinAction (isotropyQuadraticForm n k) (grassmannPolarization hk)
        ((L.map fun x ↦ ι (isotropyQuadraticForm n k) (isotropyPlusUnit hk (ofLex x)).1).prod) 1 =
      ((L.map (isotropyPlusBasisW hk)).map (ExteriorAlgebra.ι ℂ)).prod := by
    intro L; induction L with
    | nil => simp
    | cons x L ih =>
      simp only [List.map_cons, List.prod_cons, map_mul, mul_apply_eq_comp, ih]
      have hx : ((isotropyPlusBasisW hk x : (grassmannPolarization hk).W) :
          isotropySubspace n k) =
          (isotropyPlusUnit hk (ofLex x)).1 := coe_isotropyPlusBasisW_apply hk x
      rw [← hx, TauCeti.spinAction_ι_wedge]
  exact hl A.sort

private theorem range_pow_le_span_sort_prod {I U A : Type*} [LinearOrder I] [AddCommGroup U]
    [Module ℂ U] [Ring A] [Algebra ℂ A] (g : U →ₗ[ℂ] A) (hg : ∀ u : U, g u * g u = 0)
    (b : Module.Basis I ℂ U) (a : ℕ) :
    LinearMap.range g ^ a ≤ Submodule.span ℂ
      (Set.range fun S : {S : Finset I // S.card = a} ↦ (S.1.sort.map fun i ↦ g (b i)).prod) := by
  let extHom : ExteriorAlgebra ℂ U →ₐ[ℂ] A := ExteriorAlgebra.lift ℂ ⟨g, hg⟩
  have h1 : LinearMap.range g =
      (LinearMap.range (ExteriorAlgebra.ι ℂ (M := U))).map extHom.toLinearMap := by
    ext w
    simp only [Submodule.mem_map, LinearMap.mem_range, AlgHom.toLinearMap_apply]
    refine ⟨fun ⟨u, hu⟩ ↦ ⟨ExteriorAlgebra.ι ℂ u, ⟨u, rfl⟩, ?_⟩,
      fun ⟨_, ⟨u, rfl⟩, hw⟩ ↦ ⟨u, ?_⟩⟩
    · rw [← hu]; exact ExteriorAlgebra.lift_ι_apply ℂ g hg u
    · rw [← hw]; exact (ExteriorAlgebra.lift_ι_apply ℂ g hg u).symm
  have hmap : LinearMap.range g ^ a ≤ (⋀[ℂ]^a U).map extHom.toLinearMap := by
    rw [h1, ExteriorAlgebra.exteriorPower]
    clear h1
    induction a with
    | zero =>
      rw [pow_zero, pow_zero]
      rintro _ ⟨r, rfl⟩
      refine ⟨algebraMap ℂ _ r, Submodule.mem_one.mpr ⟨r, rfl⟩, ?_⟩
      rw [AlgHom.toLinearMap_apply, LinearMap.toSpanSingleton_apply,
        ← Algebra.algebraMap_eq_smul_one]
      exact extHom.commutes r
    | succ m ih =>
      rw [pow_succ', pow_succ']
      refine Submodule.mul_le.mpr fun x hx y hy ↦ ?_
      obtain ⟨u, hu, rfl⟩ := hx
      obtain ⟨v, hv, rfl⟩ := ih hy
      exact ⟨u * v, Submodule.mul_mem_mul hu hv, map_mul extHom u v⟩
  have hext : ⋀[ℂ]^a U ≤
      Submodule.span ℂ {w | ∃ S : Finset I, S.card = a ∧ w = b.ExteriorAlgebra S} := by
    clear h1 hmap extHom
    induction a with
    | zero =>
      rw [ExteriorAlgebra.exteriorPower, pow_zero]
      refine Submodule.one_le.mpr ?_
      have h0 : b.ExteriorAlgebra ∅ = 1 := by simp [Module.Basis.ExteriorAlgebra]
      rw [← h0]; exact Submodule.subset_span ⟨∅, Finset.card_empty, rfl⟩
    | succ m ih =>
      rw [ExteriorAlgebra.exteriorPower, pow_succ', Submodule.mul_le]
      rintro _ ⟨u, rfl⟩ x hx
      have hx_span := ih hx
      clear hx
      induction hx_span using Submodule.span_induction with
      | mem w hw =>
        rcases hw with ⟨s, rfl, rfl⟩
        rw [← b.linearCombination_repr u, Finsupp.linearCombination_apply, Finsupp.sum,
          map_sum, Finset.sum_mul]
        refine Submodule.sum_mem _ fun i _ ↦ ?_
        rw [map_smul, smul_mul_assoc, TauCeti.ExteriorAlgebra.ι_mul_basis]
        split_ifs with hi
        · rw [smul_zero]; exact Submodule.zero_mem _
        · exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
            (Submodule.subset_span ⟨insert i s, Finset.card_insert_of_notMem hi, rfl⟩))
      | zero => rw [mul_zero]; exact Submodule.zero_mem _
      | add u₁ u₂ _ _ ih₁ ih₂ => rw [mul_add]; exact add_mem ih₁ ih₂
      | smul c u₀ _ ih₀ => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ ih₀
  refine hmap.trans ?_
  rw [Submodule.map_le_iff_le_comap]
  refine hext.trans ?_
  rw [Submodule.span_le]
  rintro _ ⟨S, hS, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, AlgHom.toLinearMap_apply,
    b.exteriorAlgebra_eq_prod_map_sort, map_list_prod]
  refine Submodule.subset_span ⟨⟨S, hS⟩, ?_⟩
  apply congrArg List.prod
  simp only [List.map_map]
  refine List.map_congr_left fun i _ ↦ ?_
  simp only [Function.comp_apply]
  exact (ExteriorAlgebra.lift_ι_apply ℂ g hg (b i)).symm

private theorem normalOrdered_diag_eq_zero_of_kill_exteriorPower {n k a : ℕ} (hk : k ≤ n)
    {z : CliffordAlgebra (isotropyQuadraticForm n k)}
    (hz : z ∈ (cliffordPlusRange n k ^ a) * (cliffordMinusRange n k ^ a))
    (hkill : ∀ s ∈ spinExteriorPower hk a, cliffordEquivEndSpin hk z s = 0) :
    z = 0 := by
  let I := Lex (Fin k × Fin (n - k))
  have hbPlus_pow : cliffordPlusRange n k ^ a ≤ Submodule.span ℂ
      (Set.range fun A : {A : Finset I // A.card = a} ↦
        ((A.1.sort.map fun x ↦
          ι (isotropyQuadraticForm n k) (isotropyPlusUnit hk (ofLex x)).1).prod)) := by
    refine (range_pow_le_span_sort_prod
      ((ι (isotropyQuadraticForm n k)).comp (isotropyPlus n k).subtype)
      plus_ι_sq_eq_zero (isotropyPlusBasis hk) a).trans (Submodule.span_mono ?_)
    rintro _ ⟨A, rfl⟩
    refine ⟨A, ?_⟩
    simp only [LinearMap.comp_apply, Submodule.coe_subtype, isotropyPlusBasis_apply]; rfl
  have hbMinus_pow : cliffordMinusRange n k ^ a ≤ Submodule.span ℂ
      (Set.range fun B : {B : Finset I // B.card = a} ↦
        ((B.1.sort.map fun y ↦
          ι (isotropyQuadraticForm n k) (isotropyMinusUnit hk (ofLex y)).1).prod)) := by
    refine (range_pow_le_span_sort_prod
      ((ι (isotropyQuadraticForm n k)).comp (isotropyMinus n k).subtype)
      minus_ι_sq_eq_zero ((isotropyPlusBasis hk).map (isotropyTransposeEquiv n k)) a).trans
      (Submodule.span_mono ?_)
    rintro _ ⟨B, rfl⟩
    refine ⟨B, ?_⟩
    simp only [LinearMap.comp_apply, Submodule.coe_subtype, Module.Basis.map_apply,
      isotropyPlusBasis_apply, isotropyTransposeEquiv_isotropyPlusUnit]; rfl
  let gen (AB : {A : Finset I // A.card = a} × {B : Finset I // B.card = a}) :
      CliffordAlgebra (isotropyQuadraticForm n k) :=
    ((AB.1.1.sort.map fun x ↦
        ι (isotropyQuadraticForm n k) (isotropyPlusUnit hk (ofLex x)).1).prod) *
      ((AB.2.1.sort.map fun y ↦
        ι (isotropyQuadraticForm n k) (isotropyMinusUnit hk (ofLex y)).1).prod)
  have hz_span : z ∈ Submodule.span ℂ (Set.range gen) := by
    have hmul := mul_le_mul' hbPlus_pow hbMinus_pow
    rw [Submodule.span_mul_span] at hmul
    refine (hmul.trans (Submodule.span_mono ?_)) hz
    rintro _ ⟨_, ⟨A, rfl⟩, _, ⟨B, rfl⟩, rfl⟩
    exact ⟨(A, B), rfl⟩
  classical
  obtain ⟨α, hα⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hz_span
  rw [Finsupp.sum_fintype α (fun i c ↦ c • gen i) (fun i ↦ zero_smul ℂ (gen i))] at hα
  suffices hα0 : ∀ AB, α AB = 0 by
    rw [← hα]; exact Finset.sum_eq_zero fun AB _ ↦ by rw [hα0 AB, zero_smul]
  intro ⟨A₀, B₀⟩
  let s_B : SpinModule hk :=
    (spinModuleEquivExterior hk).symm ((isotropyPlusBasisW hk).ExteriorAlgebra B₀.1)
  have hs_B : s_B ∈ spinExteriorPower hk a := by
    rw [mem_spinExteriorPower_iff]
    dsimp only [s_B]
    rw [LinearEquiv.apply_symm_apply, ExteriorAlgebra.basis_eq_coe_basis (isotropyPlusBasisW hk) B₀]
    exact Subtype.prop _
  have hzero := congrArg (spinModuleEquivExterior hk) (hkill s_B hs_B)
  rw [map_zero, ← hα, map_sum, LinearMap.sum_apply, map_sum] at hzero
  have hterm (AB : {A : Finset I // A.card = a} × {B : Finset I // B.card = a}) :
      ∃ sign : ℤˣ,
        spinModuleEquivExterior hk (cliffordEquivEndSpin hk (α AB • gen AB) s_B) =
          if AB.2 = B₀ then
            (α AB * ((2 : ℂ) ^ a * (sign : ℂ))) • (isotropyPlusBasisW hk).ExteriorAlgebra AB.1.1
          else 0 := by
    rw [map_smul, LinearMap.smul_apply, map_smul,
      spinModuleEquivExterior_cliffordEquivEndSpin_apply]
    dsimp only [s_B, gen]
    rw [LinearEquiv.apply_symm_apply, map_mul, mul_apply_eq_comp]
    obtain ⟨sign, hminus_act⟩ := spinAction_list_minus_basis hk AB.2.1.sort B₀.1
    refine ⟨sign, ?_⟩
    rw [hminus_act]
    by_cases hB : AB.2 = B₀
    · subst hB
      have hcond : AB.2.1.sort.Nodup ∧ ∀ y ∈ AB.2.1.sort, y ∈ AB.2.1 :=
        ⟨Finset.sort_nodup _ _, fun y hy ↦ (Finset.mem_sort _).mp hy⟩
      have hsdiff : AB.2.1 \ AB.2.1.sort.toFinset = ∅ := by
        rw [Finset.sort_toFinset, sdiff_self, Finset.bot_eq_empty]
      have hemp : (isotropyPlusBasisW hk).ExteriorAlgebra ∅ = 1 := by
        simp [Module.Basis.ExteriorAlgebra]
      rw [ite_eq_left hcond, hsdiff, hemp, map_smul, spinAction_list_plus_one,
        Finset.length_sort, AB.2.2, ite_eq_left rfl, smul_smul]
    · have hnot : ¬ (AB.2.1.sort.Nodup ∧ ∀ y ∈ AB.2.1.sort, y ∈ B₀.1) := by
        rintro ⟨_, hall⟩
        have hsub : AB.2.1 ⊆ B₀.1 := fun y hy ↦ hall y ((Finset.mem_sort _).mpr hy)
        exact hB (Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by rw [AB.2.2, B₀.2])))
      rw [ite_eq_right hnot, map_zero, smul_zero, ite_eq_right hB]
  choose signs hsigns using hterm
  simp_rw [hsigns] at hzero
  rw [Fintype.sum_prod_type_right] at hzero
  have hzero' : ∑ A : {A : Finset I // A.card = a},
      (α (A, B₀) * ((2 : ℂ) ^ a * (signs (A, B₀) : ℂ))) •
        (isotropyPlusBasisW hk).ExteriorAlgebra A.1 = 0 := by
    rw [← hzero]; symm
    rw [Finset.sum_eq_single B₀]
    · simp
    · intro B _ hne; exact Finset.sum_eq_zero fun A _ ↦ ite_eq_right hne
    · exact fun h ↦ absurd (Finset.mem_univ B₀) h
  have hli : LinearIndependent ℂ
      (fun A : {A : Finset I // A.card = a} ↦ (isotropyPlusBasisW hk).ExteriorAlgebra A.1) :=
    (isotropyPlusBasisW hk).ExteriorAlgebra.linearIndependent.comp Subtype.val Subtype.val_injective
  have hcoeff := (Fintype.linearIndependent_iff.mp hli) _ hzero' A₀
  have hnz : (2 : ℂ) ^ a * (signs (A₀, B₀) : ℂ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero a two_ne_zero)
      (Int.cast_ne_zero.mpr (Units.ne_zero (signs (A₀, B₀))))
  exact (mul_eq_zero.mp hcoeff).resolve_right hnz

private theorem diag_sum_eq_zero_of_kill_le {n k : ℕ} (hk : k ≤ n) :
    ∀ (d : ℕ) {c : CliffordAlgebra (isotropyQuadraticForm n k)},
      c ∈ (⨆ a ∈ Finset.range (d + 1),
        (cliffordPlusRange n k ^ a) * (cliffordMinusRange n k ^ a)) →
      (∀ b ≤ d, ∀ s ∈ spinExteriorPower hk b, cliffordEquivEndSpin hk c s = 0) →
      c = 0 := by
  intro d c hc hkill
  have hstep : ∀ m ≤ d + 1,
      c ∈ ⨆ a ∈ Finset.Ico m (d + 1),
        (cliffordPlusRange n k ^ a) * (cliffordMinusRange n k ^ a) := by
    intro m hm
    induction m with
    | zero =>
      simpa only [Nat.Ico_zero_eq_range] using hc
    | succ m ih =>
      have hprev := ih (Nat.le_of_succ_le hm)
      have hIco : Finset.Ico m (d + 1) = insert m (Finset.Ico (m + 1) (d + 1)) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hIco, Finset.iSup_insert] at hprev
      obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hprev
      have hy_kill : ∀ s ∈ spinExteriorPower hk m, cliffordEquivEndSpin hk y s = 0 := by
        intro s hs
        have hle : (⨆ a ∈ Finset.Ico (m + 1) (d + 1),
            (cliffordPlusRange n k ^ a) * (cliffordMinusRange n k ^ a)) ≤
            LinearMap.ker (LinearMap.applyₗ s ∘ₗ (cliffordEquivEndSpin hk).toLinearMap) := by
          refine iSup₂_le fun a ha z hz ↦ ?_
          rw [LinearMap.mem_ker]; change cliffordEquivEndSpin hk z s = 0
          exact spinAction_normalOrdered_eq_zero_of_lt hk (by
            have := (Finset.mem_Ico.mp ha).1; omega) hz hs
        exact hle hy
      have hx_kill : ∀ s ∈ spinExteriorPower hk m, cliffordEquivEndSpin hk x s = 0 := by
        intro s hs
        have hxy := hkill m (by omega) s hs
        rw [map_add, LinearMap.add_apply, hy_kill s hs, add_zero] at hxy
        exact hxy
      rw [normalOrdered_diag_eq_zero_of_kill_exteriorPower hk hx hx_kill, zero_add]
      exact hy
  have htop := hstep (d + 1) le_rfl
  simpa using htop

end NormalOrderedFiltration

/-- Odd Clifford filtration steps add no new `𝔨`-invariants:
`Cl^{≤ 2d + 1}(𝔭)^𝔨 = Cl^{≤ 2d}(𝔭)^𝔨`. -/
theorem cliffordInvariants_inf_filtration_two_mul_add_one {n k : ℕ} (hk : k ≤ n) (d : ℕ) :
    CliffordAlgebra.filtration (isotropyQuadraticForm n k) (2 * d + 1) ⊓
        (cliffordInvariants n k).toSubmodule =
      CliffordAlgebra.filtration (isotropyQuadraticForm n k) (2 * d) ⊓
        (cliffordInvariants n k).toSubmodule := by
  refine le_antisymm ?_ (inf_le_inf_right _ (CliffordAlgebra.filtration_mono _ (by omega)))
  rintro c ⟨hcF, hcInv⟩
  refine ⟨?_, hcInv⟩
  have hcDiag := cliffordInvariants_inf_filtration_le_diag hk d ⟨hcF, hcInv⟩
  have hle : (⨆ a ∈ Finset.range (d + 1),
      (cliffordPlusRange n k ^ a) * (cliffordMinusRange n k ^ a)) ≤
      CliffordAlgebra.filtration (isotropyQuadraticForm n k) (2 * d) := by
    refine iSup₂_le fun a ha ↦ ?_
    have ha_le : a ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    have hp : cliffordPlusRange n k ≤ CliffordAlgebra.filtration (isotropyQuadraticForm n k) 1 := by
      rintro _ ⟨u, rfl⟩; exact CliffordAlgebra.ι_mem_filtration_one _ u.1
    have hm : cliffordMinusRange n k ≤ CliffordAlgebra.filtration (isotropyQuadraticForm n k) 1 :=
      by rintro _ ⟨v, rfl⟩; exact CliffordAlgebra.ι_mem_filtration_one _ v.1
    refine (mul_le_mul' (pow_le_pow_left' hp a) (pow_le_pow_left' hm a)).trans ?_
    rw [CliffordAlgebra.filtration_pow, one_mul, CliffordAlgebra.filtration_mul]
    exact CliffordAlgebra.filtration_mono _ (by omega)
  exact hle hcDiag

/-- If `c ∈ Cl^{≤ 2d}(𝔭)^𝔨` acts trivially on `spinComponent hk lam` for every `λ` with
`|λ| ≤ d`, then `c = 0`. -/
theorem eq_zero_of_mem_filtration_two_mul_of_cliffordInvariantsEquivPi_eq_zero
    {n k d : ℕ} (hk : k ≤ n) {c : cliffordInvariants n k}
    (hc : c.1 ∈ CliffordAlgebra.filtration (isotropyQuadraticForm n k) (2 * d))
    (hvan : ∀ lam : YoungDiagram.BoxDiagram k (n - k), lam.1.card ≤ d →
      cliffordInvariantsEquivPi hk c lam = 0) :
    c = 0 := by
  apply Subtype.ext
  have hcDiag := cliffordInvariants_inf_filtration_le_diag hk d
    ⟨CliffordAlgebra.filtration_mono _ (by omega) hc, c.2⟩
  refine diag_sum_eq_zero_of_kill_le hk d hcDiag fun b hb s hs ↦ ?_
  have hInt := isInternal_spinComponent_exteriorPower hk b
  have htop : (⟨s, hs⟩ : (spinExteriorPower hk b).toSubmodule) ∈
      ⨆ lam : {l : YoungDiagram.BoxDiagram k (n - k) // l.1.card = b},
        (spinComponent hk lam.1).toSubmodule.comap (spinExteriorPower hk b).toSubmodule.subtype :=
    hInt.submodule_iSup_eq_top ▸ Submodule.mem_top
  have hle : (⨆ lam : {l : YoungDiagram.BoxDiagram k (n - k) // l.1.card = b},
      (spinComponent hk lam.1).toSubmodule.comap (spinExteriorPower hk b).toSubmodule.subtype) ≤
      LinearMap.ker ((cliffordEquivEndSpin hk c.1).comp
        (spinExteriorPower hk b).toSubmodule.subtype) := by
    refine iSup_le fun lam x hx ↦ ?_
    have hxm : (x : SpinModule hk) ∈ spinComponent hk lam.1 := hx
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype,
      coe_cliffordInvariantsEquivPi_smul_of_mem hk c lam.1 hxm, hvan lam.1 (lam.2.trans_le hb),
      zero_smul]
  exact hle htop

/-- Exact characterization of the `2d`-th Clifford filtration step inside `cliffordInvariants n k`:
it is spanned by `{alphaSchur hk lam | |λ| ≤ d}`. -/
theorem mem_filtration_two_mul_iff_alphaSchurBasis_repr {n k d : ℕ} (hk : k ≤ n)
    (c : cliffordInvariants n k) :
    c.1 ∈ CliffordAlgebra.filtration (isotropyQuadraticForm n k) (2 * d) ↔
      ∀ lam : YoungDiagram.BoxDiagram k (n - k), d < lam.1.card →
        (alphaSchurBasis hk).repr c lam = 0 := by
  classical
  refine ⟨fun hc ↦ ?_, fun hrepr ↦ ?_⟩
  · let V_d : Submodule ℂ (cliffordInvariants n k) :=
      (CliffordAlgebra.filtration (isotropyQuadraticForm n k) (2 * d)).comap
        (cliffordInvariants n k).val.toLinearMap
    let S_le := {lam : YoungDiagram.BoxDiagram k (n - k) // lam.1.card ≤ d}
    let Φ : V_d →ₗ[ℂ] (S_le → ℂ) :=
      { toFun := fun x i ↦ cliffordInvariantsEquivPi hk x.1 i.1
        map_add' := fun _ _ ↦ funext fun _ ↦ by simp
        map_smul' := fun _ _ ↦ funext fun _ ↦ by simp }
    have hΦ_inj : Function.Injective Φ := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro x hx; apply Subtype.ext
      exact eq_zero_of_mem_filtration_two_mul_of_cliffordInvariantsEquivPi_eq_zero hk x.2
        fun lam hle ↦ congrFun hx ⟨lam, hle⟩
    let ψ : S_le → V_d := fun i ↦ ⟨alphaSchur hk i.1, alphaSchur_mem_filtration hk i.1 |>
      CliffordAlgebra.filtration_mono _ (Nat.mul_le_mul_left 2 i.2)⟩
    have hψ_li : LinearIndependent ℂ ψ := by
      have hcomp := (alphaSchurBasis hk).linearIndependent.comp (Subtype.val : S_le → _)
        Subtype.val_injective
      rw [Fintype.linearIndependent_iff] at hcomp ⊢
      intro g hg
      exact hcomp g <| by
        have hval := congrArg Subtype.val hg
        rw [AddSubmonoidClass.coe_finsetSum, ZeroMemClass.coe_zero] at hval
        simpa only [SetLike.val_smul, Function.comp_apply, alphaSchurBasis_apply] using hval
    have hfin_le : Module.finrank ℂ V_d ≤ Fintype.card S_le :=
      (LinearMap.finrank_le_finrank_of_injective hΦ_inj).trans_eq (Module.finrank_pi (R := ℂ))
    have hspan_top : Submodule.span ℂ (Set.range ψ) = ⊤ :=
      Submodule.eq_top_of_finrank_eq
        (le_antisymm (Submodule.finrank_le _)
          (hfin_le.trans (finrank_span_eq_card hψ_li).symm.le))
    have hc_mem : (⟨c, hc⟩ : V_d) ∈ Submodule.span ℂ (Set.range ψ) :=
      hspan_top ▸ Submodule.mem_top
    obtain ⟨g, hg⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hc_mem
    rw [Finsupp.sum_fintype g (fun i a ↦ a • ψ i) (fun i ↦ zero_smul ℂ (ψ i))] at hg
    have hc_eq : c = ∑ i : S_le, g i • alphaSchurBasis hk i.1 := by
      have hval := congrArg Subtype.val hg.symm
      rw [AddSubmonoidClass.coe_finsetSum] at hval
      simpa only [SetLike.val_smul, ψ, alphaSchurBasis_apply] using hval
    intro lam hgt
    rw [← Module.Basis.coord_apply, hc_eq, map_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hne : i.1 ≠ lam := fun h ↦ (not_le_of_gt hgt) (h ▸ i.2)
    rw [map_smul, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_eq_of_ne hne.symm, smul_zero]
  · have hc_sum : c = ∑ lam, (alphaSchurBasis hk).repr c lam • alphaSchurBasis hk lam :=
      ((alphaSchurBasis hk).sum_repr c).symm
    rw [hc_sum, AddSubmonoidClass.coe_finsetSum]
    refine Submodule.sum_mem _ fun lam _ ↦ ?_
    rw [SetLike.val_smul, alphaSchurBasis_apply]
    by_cases hle : lam.1.card ≤ d
    · exact Submodule.smul_mem _ _
        (CliffordAlgebra.filtration_mono _ (Nat.mul_le_mul_left 2 hle)
          (alphaSchur_mem_filtration hk lam))
    · rw [hrepr lam (not_le.mp hle), zero_smul]
      exact Submodule.zero_mem _

/-- Dimension of the `2d`-th filtered piece of `Cl(𝔭)^𝔨`:
`dim_ℂ (Cl^{≤ 2d}(𝔭)^𝔨) = #{λ ∈ ℬ(k, n - k) | |λ| ≤ d}`. -/
theorem finrank_cliffordInvariants_inf_filtration_two_mul {n k d : ℕ} (hk : k ≤ n) :
    Module.finrank ℂ
      ((CliffordAlgebra.filtration (isotropyQuadraticForm n k) (2 * d)).comap
        (cliffordInvariants n k).val.toLinearMap) =
      (Finset.univ.filter fun lam : YoungDiagram.BoxDiagram k (n - k) ↦ lam.1.card ≤ d).card := by
  classical
  let V_d : Submodule ℂ (cliffordInvariants n k) :=
    (CliffordAlgebra.filtration (isotropyQuadraticForm n k) (2 * d)).comap
      (cliffordInvariants n k).val.toLinearMap
  let S_le := {lam : YoungDiagram.BoxDiagram k (n - k) // lam.1.card ≤ d}
  let v : S_le → V_d := fun i ↦ ⟨alphaSchur hk i.1,
    CliffordAlgebra.filtration_mono _ (Nat.mul_le_mul_left 2 i.2)
      (alphaSchur_mem_filtration hk i.1)⟩
  have hli : LinearIndependent ℂ v := by
    have hcomp := (alphaSchurBasis hk).linearIndependent.comp (Subtype.val : S_le → _)
      Subtype.val_injective
    rw [Fintype.linearIndependent_iff] at hcomp ⊢
    intro g hg; exact hcomp g <| by
      have hval := congrArg Subtype.val hg
      rw [AddSubmonoidClass.coe_finsetSum, ZeroMemClass.coe_zero] at hval
      simpa only [SetLike.val_smul, Function.comp_apply, alphaSchurBasis_apply] using hval
  have hspan : ⊤ ≤ Submodule.span ℂ (Set.range v) := by
    rintro ⟨c, hc⟩ _
    have hrepr := (mem_filtration_two_mul_iff_alphaSchurBasis_repr hk c).mp hc
    have hsum : (⟨c, hc⟩ : V_d) = ∑ i : S_le, (alphaSchurBasis hk).repr c i.1 • v i := by
      apply Subtype.ext
      simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, v, ← alphaSchurBasis_apply]
      conv_lhs => rw [← (alphaSchurBasis hk).sum_repr c]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun lam : YoungDiagram.BoxDiagram k (n - k) ↦ lam.1.card ≤ d)]
      have hzero : ∑ lam ∈ Finset.univ.filter
            (fun lam : YoungDiagram.BoxDiagram k (n - k) ↦ ¬ lam.1.card ≤ d),
          (alphaSchurBasis hk).repr c lam • alphaSchurBasis hk lam = 0 :=
        Finset.sum_eq_zero fun lam hlam ↦ by
          rw [hrepr lam (not_le.mp (Finset.mem_filter.mp hlam).2), zero_smul]
      rw [hzero, add_zero]
      exact Finset.sum_bij (fun lam hlam ↦ (⟨lam, (Finset.mem_filter.mp hlam).2⟩ : S_le))
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun i _ ↦ ⟨i.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hsum]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let bV : Module.Basis S_le ℂ V_d := Module.Basis.mk hli hspan
  rw [Module.finrank_eq_card_basis bV, Fintype.card_subtype]

/-- Strict filtration compatibility of `structureAlgEquiv hk`: a quotient class `q` maps into
`Cl^{≤ 2d}(𝔭)^𝔨` if and only if `q` has a representative `p ∈ weylInvariants ℂ k (n - k)` of
polynomial total degree at most `d`. -/
theorem structureAlgEquiv_mem_filtration_two_mul_iff {n k d : ℕ} (hk : k ≤ n)
    (q : weylInvariants ℂ k (n - k) ⧸
      typeAShiftedIdeal ℂ k (n - k) (weylVector ℂ (k + (n - k)))) :
    (structureAlgEquiv hk q : CliffordAlgebra (isotropyQuadraticForm n k)) ∈
        CliffordAlgebra.filtration (isotropyQuadraticForm n k) (2 * d) ↔
      ∃ p : weylInvariants ℂ k (n - k), p.1.totalDegree ≤ d ∧
        Ideal.Quotient.mk (typeAShiftedIdeal ℂ k (n - k) (weylVector ℂ (k + (n - k)))) p = q := by
  refine ⟨fun hmem ↦ ?_, ?_⟩
  · have hrepr := (mem_filtration_two_mul_iff_alphaSchurBasis_repr hk (structureAlgEquiv hk q)).mp
      hmem
    let bQ := basisQuotientTypeAShiftedIdeal ℂ k (n - k) (weylVector_injective ℂ (k + (n - k)))
    let p : weylInvariants ℂ k (n - k) :=
      ∑ lam : YoungDiagram.BoxDiagram k (n - k),
        bQ.repr q lam • firstVarsSchur ℂ k (n - k) lam.1
    have hp_mk : Ideal.Quotient.mk
        (typeAShiftedIdeal ℂ k (n - k) (weylVector ℂ (k + (n - k)))) p = q := by
      dsimp only [p]
      rw [← Ideal.Quotient.mkₐ_eq_mk ℂ, map_sum]
      conv_rhs => rw [← bQ.sum_repr q]
      refine Finset.sum_congr rfl fun lam _ ↦ ?_
      rw [map_smul, Ideal.Quotient.mkₐ_eq_mk, basisQuotientTypeAShiftedIdeal_apply]
    refine ⟨p, ?_, hp_mk⟩
    rw [← MvPolynomial.mem_restrictTotalDegree]
    dsimp only [p]
    rw [AddSubmonoidClass.coe_finsetSum]
    refine Submodule.sum_mem _ fun lam _ ↦ ?_
    rw [SetLike.val_smul]
    by_cases hle : lam.1.card ≤ d
    · refine Submodule.smul_mem _ _ ?_
      rw [MvPolynomial.mem_restrictTotalDegree]
      have hhom : (firstVarsSchur ℂ k (n - k) lam.1).1.IsHomogeneous lam.1.card := by
        rw [coe_firstVarsSchur]
        exact TauCeti.isHomogeneous_diagramSchurPoly.rename_isHomogeneous
      by_cases h0 : (firstVarsSchur ℂ k (n - k) lam.1).1 = 0
      · rw [h0, MvPolynomial.totalDegree_zero]; exact Nat.zero_le _
      · exact (hhom.totalDegree h0).le.trans hle
    · have hb_eq : bQ.repr q lam = (alphaSchurBasis hk).repr (structureAlgEquiv hk q) lam := by
        simp [alphaSchurBasis, bQ]
      rw [hb_eq, hrepr lam (not_le.mp hle), zero_smul]
      exact Submodule.zero_mem _
  · rintro ⟨p, hp, rfl⟩
    rw [structureAlgEquiv_mk]
    exact alphaWeylHom_mem_filtration_two_mul hk hp

end Papers.arxiv_2411_11663
