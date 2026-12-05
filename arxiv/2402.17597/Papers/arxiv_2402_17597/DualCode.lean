module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prairie Wentworth-Nice, "A duality for
   nonabelian group codes", arXiv:2402.17597, https://arxiv.org/abs/2402.17597. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RepresentationTheory.Tensor.ExternalPi
public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2402_17597.Basic
public import TauCeti.RepresentationTheory.CharacterTable.Table
public import TauCeti.RepresentationTheory.Induction.FrobeniusReciprocity
public import TauCeti.RepresentationTheory.Induction.Permutation

import Mathlib.Algebra.Group.Subgroup.Lattice
import TauCeti.GroupTheory.Perm.FinThree.Basic
import TauCeti.RepresentationTheory.CharacterTable.Determined
import TauCeti.RepresentationTheory.Rep.DirectSum.Character


/-!
# Representation-Theoretic Duals of Group Codes

Formalizes Section 2.1 and the enumerator foundations of Section 2.2 of *A duality for nonabelian
group codes* (`arXiv:2402.17597v1`): the three cryptomorphic presentations
$\mathcal{R}_1(\mathcal{H})$ (left-coset-constant subrepresentation of $\mathbb{C}[\mathcal{G}]$),
$\mathcal{R}_2(\mathcal{H})$ (permutation representation on left cosets $\mathcal{G}/\mathcal{H}$),
and $\mathcal{R}(\mathcal{H})$ (multiset of irreducible constituents, equivalently
$\mathrm{Ind}_{\mathcal{H}}^{\mathcal{G}}(1)$), Frobenius reciprocity multiplicities, the
Extension Lemma (Lemma 2.2) with exact multiplicity conservation, dual weight enumerators
$W_{\mathcal{R}(\mathcal{H})}(z)$ and $\mathrm{cwe}_{\mathcal{R}(\mathcal{H})}$, character
table matrix $T$, and counterexamples documenting the left-versus-right coset prose discrepancy in
Definition 2.1.

## Main declarations

* `Papers.arxiv_2402_17597.constOnLeftCosetsSubrep`,
  `Papers.arxiv_2402_17597.cosetPermRep`,
  `Papers.arxiv_2402_17597.constOnLeftCosetsSubrepEquivCosetPermRep`,
  `Papers.arxiv_2402_17597.dualFDRep`,
  `Papers.arxiv_2402_17597.dualFDRepIsoIndTrivial`: Definition 2.1 models and equivalences.
* `Papers.arxiv_2402_17597.dualMult`, `Papers.arxiv_2402_17597.natCard_mul_dualMult`,
  `Papers.arxiv_2402_17597.dualCodeRepMultiset`,
  `Papers.arxiv_2402_17597.sum_dualMult_mul_dim_eq_index`: Frobenius reciprocity
  multiplicity formula, irreducible decomposition, and dimension sum.
* `Papers.arxiv_2402_17597.extendIndex`, `Papers.arxiv_2402_17597.dualMult_extendIndex_eq`,
  `Papers.arxiv_2402_17597.mem_dualCodeRepMultiset_extendIndex_iff`,
  `Papers.arxiv_2402_17597.sum_dualMult_mul_dim_of_isTrivialOn`: Lemma 2.2 (Swartz
  Lemma 9.11) and its weighted-sum specialization.
* `Papers.arxiv_2402_17597.dualWeightPoly`, `Papers.arxiv_2402_17597.dualCodeCWE`,
  `Papers.arxiv_2402_17597.charTableMatrix`: dual weight enumerators and character table matrix.

## Source correspondence

* `MacWilliamsPaper_V3.tex` (`arXiv:2402.17597v1`, Sections 2.1 and
  2.2): Definition 2.1, Lemma 2.2, dual weight enumerators, and character table matrix.

## Formalization notes

Definition 2.1 in `arXiv:2402.17597v1` (lines 165 and 168) describes cosets in prose as "right
cosets" while writing the left-coset condition $c_g = c_{gh}$ and left cosets
$g'\cdot (g\mathcal{H}) = (g'g)\mathcal{H}$. See `rightCosetConstSet_not_invariant` and
`rightCoset_leftAction_not_wellDefined`, and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2402_17597

open CategoryTheory TauCeti
open scoped MonoidAlgebra TensorProduct

/-! ### Definition 2.1: Cryptomorphic Duals and Left-vs-Right Coset Analysis -/

section CosetRepresentations

/-- The subrepresentation `R₁(H)` of `k[G]` consisting of elements whose coefficients are constant
on the left cosets `gH` (`f.coeff (g * h) = f.coeff g` for all `h ∈ H`). -/
def constOnLeftCosetsSubrep (k G : Type*) [CommRing k] [Group G] (H : Subgroup G) :
    Subrepresentation (Representation.leftRegular k G) where
  toSubmodule :=
    { carrier := {f : MonoidAlgebra k G | ∀ (g : G) (h : H), f.coeff (g * h) = f.coeff g}
      add_mem' ha hb g h := by simp [ha g h, hb g h]
      zero_mem' _ _ := rfl
      smul_mem' c f hf g h := by simp [hf g h] }
  apply_mem_toSubmodule g' f hf g h := by
    change (Representation.leftRegular k G g' f).coeff (g * h) =
      (Representation.leftRegular k G g' f).coeff g
    rw [Representation.coeff_ofMulAction, Representation.coeff_ofMulAction]
    change f.coeff (g'⁻¹ * (g * h)) = f.coeff (g'⁻¹ * g)
    rw [← mul_assoc]
    exact hf (g'⁻¹ * g) h

/-- Membership characterization for `constOnLeftCosetsSubrep`. -/
@[simp]
theorem mem_constOnLeftCosetsSubrep_iff {k G : Type*} [CommRing k] [Group G]
    (H : Subgroup G) (f : MonoidAlgebra k G) :
    f ∈ constOnLeftCosetsSubrep k G H ↔ ∀ (g : G) (h : H), f.coeff (g * h) = f.coeff g :=
  Iff.rfl

/-- The permutation representation `R₂(H)` of `G` on left cosets `k[G ⧸ H]`. -/
noncomputable def cosetPermRep (k G : Type*) [CommRing k] [Group G] (H : Subgroup G) :
    Representation k G (MonoidAlgebra k (G ⧸ H)) :=
  Representation.ofMulAction k G (G ⧸ H)

/-- Sum of basis vectors over a left coset `q : G ⧸ H` inside `k[G]`. -/
private noncomputable def cosetOrbitSum (k : Type*) [CommRing k] {G : Type*} [Group G]
    (H : Subgroup G) [Finite H] (q : G ⧸ H) : MonoidAlgebra k G := by
  classical
  let _ : Fintype H := Fintype.ofFinite H
  exact Quotient.liftOn' q (fun g : G ↦ ∑ h : H, MonoidAlgebra.single (g * (h : G)) (1 : k))
    fun a b hab ↦ by
      let s : H := ⟨a⁻¹ * b, QuotientGroup.leftRel_apply.mp hab⟩
      have hb : b = a * (s : G) := by simp [s]
      rw [hb]
      refine (Fintype.sum_equiv (Equiv.mulLeft s) _ _ fun h ↦ ?_).symm
      simp [mul_assoc]

private theorem cosetOrbitSum_mk {k G : Type*} [CommRing k] [Group G] (H : Subgroup G)
    [Finite H] (g : G) :
    cosetOrbitSum k H (QuotientGroup.mk g) =
      let _ : Fintype H := Fintype.ofFinite H
      ∑ h : H, MonoidAlgebra.single (g * (h : G)) (1 : k) := by
  classical
  rfl

private theorem cosetOrbitSum_coeff {k G : Type*} [CommRing k] [Group G] (H : Subgroup G)
    [Finite H] [DecidableEq (G ⧸ H)] (q : G ⧸ H) (x : G) :
    (cosetOrbitSum k H q).coeff x = if (QuotientGroup.mk x : G ⧸ H) = q then 1 else 0 := by
  classical
  let _ : Fintype H := Fintype.ofFinite H
  induction q using QuotientGroup.induction_on with
  | H g =>
    rw [cosetOrbitSum_mk]
    simp only [MonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply,
      MonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases hq : (QuotientGroup.mk x : G ⧸ H) = QuotientGroup.mk g
    · rw [ite_eq_left hq]
      have hmem : g⁻¹ * x ∈ H := QuotientGroup.leftRel_apply.mp (Quotient.exact' hq.symm)
      let h₀ : H := ⟨g⁻¹ * x, hmem⟩
      rw [Finset.sum_eq_single h₀]
      · simp [h₀]
      · intro h _ hne
        refine ite_eq_right fun heq ↦ hne (Subtype.ext (mul_left_cancel (heq.trans ?_)))
        simp [h₀]
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ h₀))
    · rw [ite_eq_right hq]
      refine Finset.sum_eq_zero fun h _ ↦ ite_eq_right fun heq ↦ hq ?_
      subst heq
      exact Quotient.sound' (QuotientGroup.leftRel_apply.mpr (by simp))

private theorem cosetOrbitSum_mem {k G : Type*} [CommRing k] [Group G] (H : Subgroup G)
    [Finite H] (q : G ⧸ H) :
    cosetOrbitSum k H q ∈ constOnLeftCosetsSubrep k G H := by
  classical
  rw [mem_constOnLeftCosetsSubrep_iff]
  intro x h
  rw [cosetOrbitSum_coeff, cosetOrbitSum_coeff]
  have heq : (QuotientGroup.mk (x * (h : G)) : G ⧸ H) = QuotientGroup.mk x :=
    (Quotient.sound' (QuotientGroup.leftRel_apply.mpr (by simp))).symm
  rw [heq]

private noncomputable def constOnLeftCosetsToPerm (k G : Type*) [CommRing k] [Group G]
    (H : Subgroup G) :
    (constOnLeftCosetsSubrep k G H).toSubmodule →ₗ[k] MonoidAlgebra k (G ⧸ H) where
  toFun f := by
    classical
    exact MonoidAlgebra.ofCoeff <|
      Finsupp.onFinset (f.1.coeff.support.image QuotientGroup.mk) (fun q ↦ f.1.coeff q.out)
        fun q hq ↦ by
          rw [Finset.mem_image]
          refine ⟨q.out, Finsupp.mem_support_iff.mpr hq, Quotient.out_eq' q⟩
  map_add' f₁ f₂ := by
    ext q
    simp
  map_smul' c f := by
    ext q
    simp

private theorem constOnLeftCosetsToPerm_apply {k G : Type*} [CommRing k] [Group G]
    (H : Subgroup G) (f : (constOnLeftCosetsSubrep k G H).toSubmodule) (q : G ⧸ H) :
    (constOnLeftCosetsToPerm k G H f).coeff q = f.1.coeff q.out := by
  classical
  dsimp [constOnLeftCosetsToPerm]

private theorem mem_coset_eq_of_mk {G : Type*} [Group G] (H : Subgroup G) {x y : G}
    (h : (QuotientGroup.mk x : G ⧸ H) = QuotientGroup.mk y) :
    ∃ s : H, y = x * (s : G) := by
  have hs : x⁻¹ * y ∈ H := QuotientGroup.leftRel_apply.mp (Quotient.exact' h)
  exact ⟨⟨x⁻¹ * y, hs⟩, by simp⟩

private theorem bwd_coeff {k G : Type*} [CommRing k] [Group G] (H : Subgroup G) [Finite H]
    (s : G ⧸ H →₀ k) (x : G) :
    ((Finsupp.linearCombination k (fun q : G ⧸ H ↦
        (⟨cosetOrbitSum k H q, cosetOrbitSum_mem H q⟩ :
          (constOnLeftCosetsSubrep k G H).toSubmodule)) s :
        (constOnLeftCosetsSubrep k G H).toSubmodule) : MonoidAlgebra k G).coeff x =
      s (QuotientGroup.mk x) := by
  classical
  rw [Finsupp.linearCombination_apply, Finsupp.sum]
  change (∑ q ∈ s.support, s q •
      (⟨cosetOrbitSum k H q, cosetOrbitSum_mem H q⟩ :
        (constOnLeftCosetsSubrep k G H).toSubmodule)).1.coeff x = s (QuotientGroup.mk x)
  rw [AddSubmonoidClass.coe_finsetSum, MonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum,
    Finset.sum_apply]
  have hterm : ∀ q : G ⧸ H,
      ((s q • (⟨cosetOrbitSum k H q, cosetOrbitSum_mem H q⟩ :
        (constOnLeftCosetsSubrep k G H).toSubmodule) :
        (constOnLeftCosetsSubrep k G H).toSubmodule) : MonoidAlgebra k G).coeff x =
        if (QuotientGroup.mk x : G ⧸ H) = q then s q else 0 := by
    intro q
    rw [SetLike.val_smul, MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul,
      cosetOrbitSum_coeff]
    by_cases hq : (QuotientGroup.mk x : G ⧸ H) = q <;> simp [hq]
  simp_rw [hterm]
  by_cases hx : (QuotientGroup.mk x : G ⧸ H) ∈ s.support
  · rw [Finset.sum_eq_single (QuotientGroup.mk x)]
    · simp
    · intro q _ hne
      exact ite_eq_right hne.symm
    · intro hnot
      exact False.elim (hnot hx)
  · rw [Finsupp.notMem_support_iff.mp hx]
    refine Finset.sum_eq_zero fun q hq ↦ ite_eq_right fun heq ↦ hx ?_
    rwa [heq]

/-- Equivalence between `R₁(H)` (functions constant on left cosets) and `R₂(H)` (permutation
representation on left cosets `G ⧸ H`) for any finite subgroup `H ≤ G`. -/
noncomputable def constOnLeftCosetsSubrepEquivCosetPermRep (k G : Type*) [CommRing k] [Group G]
    (H : Subgroup G) [Finite H] :
    (constOnLeftCosetsSubrep k G H).toRepresentation.Equiv (cosetPermRep k G H) := by
  classical
  let bwd : MonoidAlgebra k (G ⧸ H) →ₗ[k] (constOnLeftCosetsSubrep k G H).toSubmodule :=
    Finsupp.linearCombination k (fun q ↦ ⟨cosetOrbitSum k H q, cosetOrbitSum_mem H q⟩) ∘ₗ
      (MonoidAlgebra.coeffLinearEquiv k).toLinearMap
  refine Representation.Equiv.mk
    (LinearEquiv.ofLinearMap (constOnLeftCosetsToPerm k G H) bwd ?_ ?_) ?_
  · refine LinearMap.ext fun f ↦ MonoidAlgebra.ext <| Finsupp.ext fun q ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.id_apply, constOnLeftCosetsToPerm_apply]
    change (bwd f).1.coeff q.out = f.coeff q
    simp only [bwd, LinearMap.comp_apply, LinearEquiv.coe_coe, MonoidAlgebra.coeffLinearEquiv_apply]
    rw [bwd_coeff]
    exact congrArg f.coeff (Quotient.out_eq' q)
  · refine LinearMap.ext fun f ↦ Subtype.ext <| MonoidAlgebra.ext <| Finsupp.ext fun x ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.id_apply, bwd,
      LinearEquiv.coe_coe, MonoidAlgebra.coeffLinearEquiv_apply]
    change (Finsupp.linearCombination k (fun q : G ⧸ H ↦
        (⟨cosetOrbitSum k H q, cosetOrbitSum_mem H q⟩ :
          (constOnLeftCosetsSubrep k G H).toSubmodule))
        (constOnLeftCosetsToPerm k G H f).coeff :
        (constOnLeftCosetsSubrep k G H).toSubmodule).1.coeff x = f.1.coeff x
    rw [bwd_coeff, constOnLeftCosetsToPerm_apply]
    obtain ⟨s, hs⟩ := mem_coset_eq_of_mk H (Quotient.out_eq' (QuotientGroup.mk x : G ⧸ H))
    conv_rhs => rw [hs]
    exact (f.2 _ s).symm
  · intro g
    ext f q
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    change (Representation.leftRegular k G g f.1).coeff q.out =
      (cosetPermRep k G H g (constOnLeftCosetsToPerm k G H f)).coeff q
    rw [Representation.coeff_ofMulAction, cosetPermRep, Representation.coeff_ofMulAction,
      constOnLeftCosetsToPerm_apply]
    have hmk : (QuotientGroup.mk (g⁻¹ • q.out) : G ⧸ H) = g⁻¹ • q := by
      conv_rhs => rw [← Quotient.out_eq' q]
      rfl
    obtain ⟨s, hs⟩ := mem_coset_eq_of_mk H ((Quotient.out_eq' (g⁻¹ • q)).trans hmk.symm)
    conv_lhs => rw [hs]
    exact f.2 _ s

/-- Canonical equivalence between `Ind_H^G(1)` and `cosetPermRep k G H` (`R₂(H)`). -/
noncomputable def indTrivialEquivCosetPermRep (k G : Type*) [CommRing k] [Group G]
    (H : Subgroup G) :
    ((Representation.trivial k H k).ind H.subtype).Equiv (cosetPermRep k G H) :=
  TauCeti.indTrivialEquiv k H

/-- Bundled `FDRep ℂ G` object for the representation-based dual `R(H)` of a finite group
code `H ≤ G`. -/
noncomputable def dualFDRep {G : Type*} [Group G] [Finite G] (H : Subgroup G) : FDRep ℂ G :=
  have : Module.Finite ℂ (MonoidAlgebra ℂ (G ⧸ H)) := by
    let _ := Fintype.ofFinite (G ⧸ H)
    exact Module.Finite.of_basis (MonoidAlgebra.basis (G ⧸ H) ℂ)
  FDRep.ofShrink (cosetPermRep ℂ G H)

/-- Equivalence between `(dualFDRep H).ρ` and `cosetPermRep ℂ G H`. -/
noncomputable def dualFDRepEquivCosetPermRep {G : Type*} [Group G] [Finite G] (H : Subgroup G) :
    Representation.Equiv (dualFDRep H).ρ (cosetPermRep ℂ G H) :=
  have : Module.Finite ℂ (MonoidAlgebra ℂ (G ⧸ H)) := by
    let _ := Fintype.ofFinite (G ⧸ H)
    exact Module.Finite.of_basis (MonoidAlgebra.basis (G ⧸ H) ℂ)
  FDRep.ofShrinkEquiv (cosetPermRep ℂ G H)

/-- Equivalence between `R₁(H)` (functions constant on left cosets) and `(dualFDRep H).ρ`. -/
noncomputable def constOnLeftCosetsSubrepEquivDualFDRep {G : Type*} [Group G] [Finite G]
    (H : Subgroup G) :
    (constOnLeftCosetsSubrep ℂ G H).toRepresentation.Equiv (dualFDRep H).ρ :=
  (constOnLeftCosetsSubrepEquivCosetPermRep ℂ G H).trans (dualFDRepEquivCosetPermRep H).symm

/-- Canonical isomorphism `dualFDRep H ≅ Ind_H^G (1)` in `FDRep ℂ G`. -/
noncomputable def dualFDRepIsoIndTrivial {G : Type*} [Group G] [Finite G] (H : Subgroup G) :
    dualFDRep H ≅ TauCeti.indFDRep (FDRep.of (Representation.trivial ℂ H ℂ)) :=
  let e1 := dualFDRepEquivCosetPermRep H
  let e2 := (indTrivialEquivCosetPermRep ℂ G H).symm
  let e3 := (TauCeti.indFDRepForgetEquiv (FDRep.of (Representation.trivial ℂ H ℂ))).symm
  let e := (e1.trans e2).trans e3
  e.toLinearEquiv.toFDRepIso fun g x ↦
    LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' g) x

/-- Dimension of `dualFDRep H` equals `|G ⧸ H|`. -/
@[simp]
theorem finrank_dualFDRep {G : Type*} [Group G] [Finite G] (H : Subgroup G) :
    Module.finrank ℂ (dualFDRep H) = Nat.card (G ⧸ H) := by
  let _ := Fintype.ofFinite (G ⧸ H)
  rw [(dualFDRepEquivCosetPermRep H).toLinearEquiv.finrank_eq]
  change Module.finrank ℂ (MonoidAlgebra ℂ (G ⧸ H)) = Nat.card (G ⧸ H)
  rw [Module.finrank_eq_card_basis (MonoidAlgebra.basis (G ⧸ H) ℂ), Nat.card_eq_fintype_card]

/-- `finrank ℂ (dualFDRep H) * |H| = |G|`. -/
theorem finrank_dualFDRep_mul_natCard {G : Type*} [Group G] [Finite G] (H : Subgroup G) :
    Module.finrank ℂ (dualFDRep H) * Nat.card H = Nat.card G := by
  rw [finrank_dualFDRep, ← Subgroup.index_eq_card, Subgroup.index_mul_card]

/-- Character of `dualFDRep H` at `g` counts fixed left cosets in `G ⧸ H`. -/
@[simp]
theorem character_dualFDRep {G : Type*} [Group G] [Finite G] (H : Subgroup G) (g : G) :
    (dualFDRep H).character g = Nat.card {q : G ⧸ H // g • q = q} := by
  rw [← FDRep.character_ρ, Representation.char_iso (dualFDRepEquivCosetPermRep H)]
  exact TauCeti.char_ofMulAction ℂ (G ⧸ H) g

/-- Counterexample witnessing Definition 2.1's prose mismatch: the subspace of `ℂ[S₃]` constant
on right cosets `Hg` (with `H = ⟨(0 1)⟩`) is not preserved by left multiplication by `(0 1 2)`. -/
theorem rightCosetConstSet_not_invariant :
    let H : Subgroup (Equiv.Perm (Fin 3)) := Subgroup.zpowers (Equiv.swap 0 1)
    let S : Set (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))) :=
      {f | ∀ (g : Equiv.Perm (Fin 3)) (h : H), f.coeff ((h : Equiv.Perm (Fin 3)) * g) = f.coeff g}
    ∃ f ∈ S, Representation.leftRegular ℂ (Equiv.Perm (Fin 3)) (finRotate 3) f ∉ S := by
  intro H S
  let f : MonoidAlgebra ℂ (Equiv.Perm (Fin 3)) :=
    MonoidAlgebra.single 1 1 + MonoidAlgebra.single (Equiv.swap 0 1) 1
  have hstab : Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1) =
      MulAction.stabilizer (Equiv.Perm (Fin 3)) (2 : Fin 3) :=
    (TauCeti.stabilizer_perm_fin_three_eq_zpowers 2).symm
  refine ⟨f, fun g h ↦ ?_, fun hf ↦ ?_⟩
  · have hmem : (h : Equiv.Perm (Fin 3)) = 1 ∨ (h : Equiv.Perm (Fin 3)) = Equiv.swap 0 1 := by
      have hm := h.2
      change (h : Equiv.Perm (Fin 3)) ∈ Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1) at hm
      rw [hstab, TauCeti.mem_stabilizer_perm_fin_three_iff (2 : Fin 3)] at hm
      exact hm
    rcases hmem with h1 | h01
    · simp [h1]
    · simp only [h01, f, MonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply,
        MonoidAlgebra.coeff_single, Finsupp.single_apply]
      have hid : (1 : Equiv.Perm (Fin 3)) = Equiv.swap 0 1 * g ↔ Equiv.swap 0 1 = g := by
        constructor <;> intro heq
        · simpa using congrArg (Equiv.swap (0 : Fin 3) 1 * ·) heq
        · simp [← heq]
      have hsw : Equiv.swap (0 : Fin 3) 1 = Equiv.swap 0 1 * g ↔ 1 = g := by
        constructor <;> intro heq
        · simpa [← mul_assoc] using congrArg (Equiv.swap (0 : Fin 3) 1 * ·) heq
        · simp [← heq]
      simp only [hid, hsw]
      rw [add_comm]
  · have hgen : Equiv.swap (0 : Fin 3) 1 ∈ H := Subgroup.mem_zpowers _
    have hval := hf (finRotate 3) ⟨Equiv.swap 0 1, hgen⟩
    rw [Representation.coeff_ofMulAction, Representation.coeff_ofMulAction] at hval
    have h1 : (finRotate 3)⁻¹ • (Equiv.swap (0 : Fin 3) 1 * finRotate 3) = Equiv.swap 0 2 := by
      decide
    have h2 : (finRotate 3)⁻¹ • (finRotate 3 : Equiv.Perm (Fin 3)) = 1 := by decide
    rw [h1, h2] at hval
    have hne2 : Equiv.swap (0 : Fin 3) 1 ≠ Equiv.swap 0 2 := by decide
    have hne3 : Equiv.swap (0 : Fin 3) 1 ≠ 1 := by decide
    simp [f, hne2, hne3] at hval

/-- Counterexample witnessing Definition 2.1's prose mismatch: left multiplication on `S₃` does
not descend to right cosets `H \ S₃` for `H = ⟨(0 1)⟩`. -/
theorem rightCoset_leftAction_not_wellDefined :
    let H : Subgroup (Equiv.Perm (Fin 3)) := Subgroup.zpowers (Equiv.swap 0 1)
    ∃ a b g' : Equiv.Perm (Fin 3),
      QuotientGroup.rightRel H a b ∧ ¬ QuotientGroup.rightRel H (g' * a) (g' * b) := by
  intro H
  have hstab : Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1) =
      MulAction.stabilizer (Equiv.Perm (Fin 3)) (2 : Fin 3) :=
    (TauCeti.stabilizer_perm_fin_three_eq_zpowers 2).symm
  refine ⟨1, Equiv.swap 0 1, finRotate 3, ?_, ?_⟩
  · rw [QuotientGroup.rightRel_apply, inv_one, mul_one]
    exact Subgroup.mem_zpowers (Equiv.swap (0 : Fin 3) 1)
  · rw [QuotientGroup.rightRel_apply]
    change (finRotate 3 * Equiv.swap 0 1) * (finRotate 3 * 1)⁻¹ ∉
      Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)
    rw [hstab, TauCeti.mem_stabilizer_perm_fin_three_iff (2 : Fin 3)]
    decide

end CosetRepresentations

/-! ### Irreducible Multiplicities, Decomposition, and Lemma 2.2 -/

section DualMultiplicities

/-- Multiplicity `⟨R(H), V⟩` of a representation `V : FDRep ℂ G` in `dualFDRep H`. -/
@[expose] noncomputable def dualMult {G : Type*} [Group G] [Finite G] (H : Subgroup G)
    (V : FDRep ℂ G) : ℕ :=
  Module.finrank ℂ (V ⟶ dualFDRep H)

/-- Definitional unfolding of `dualMult`. -/
theorem dualMult_def {G : Type*} [Group G] [Finite G] (H : Subgroup G) (V : FDRep ℂ G) :
    dualMult H V = Module.finrank ℂ (V ⟶ dualFDRep H) :=
  rfl

/-- Multiplicity as normalized character pairing over `G`. -/
theorem dualMult_eq_characterPairing {G : Type*} [Group G] [Fintype G] (H : Subgroup G)
    (V : FDRep ℂ G) :
    (dualMult H V : ℂ) =
      ClassFunction.characterPairing (ClassFunction.ofFDRep (dualFDRep H))
        (ClassFunction.ofFDRep V) := by
  let _ : Invertible (Nat.card G : ℂ) := invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  exact (ClassFunction.characterPairing_ofFDRep_eq_finrank (dualFDRep H) V).symm

/-- Frobenius reciprocity formula for `dualMult H V`: `|H| * mult = ∑ h ∈ H, χ_V(h)`. -/
theorem natCard_mul_dualMult {G : Type*} [Group G] [Finite G] (H : Subgroup G) (V : FDRep ℂ G) :
    (Nat.card H : ℂ) * (dualMult H V : ℂ) = ∑ᶠ h : H, V.character h.1 := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  have hG : IsUnit (Nat.card G : ℂ) :=
    isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have hH : IsUnit (Nat.card H : ℂ) :=
    isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have hmult : dualMult H V =
      Module.finrank ℂ (V ⟶ TauCeti.indFDRep (FDRep.of (Representation.trivial ℂ H ℂ))) :=
    (Linear.homCongr ℂ (Iso.refl V) (dualFDRepIsoIndTrivial H)).finrank_eq
  have hchar : (dualMult H V : ℂ) =
      (Nat.card G : ℂ)⁻¹ *
        ∑ g : G, (TauCeti.indFDRep (FDRep.of (Representation.trivial ℂ H ℂ))).character g *
          V.character g⁻¹ := by
    let _ : Invertible (Nat.card G : ℂ) := hG.invertible
    rw [hmult, ← ClassFunction.characterPairing_ofFDRep_eq_finrank,
      ClassFunction.characterPairing_ofFDRep]
  have hfrob := TauCeti.frobenius_reciprocity hG (FDRep.of (Representation.trivial ℂ H ℂ)) V
  rw [← hchar] at hfrob
  simp only [FDRep.character_of_trivial, one_mul] at hfrob
  rw [hfrob, ← mul_assoc, mul_inv_cancel₀ hH.ne_zero, one_mul, finsum_eq_sum_of_fintype]
  exact Fintype.sum_equiv (Equiv.inv (↥H)) (fun s : H ↦ V.character (s : G)⁻¹)
    (fun s : H ↦ V.character s.1) fun s ↦ by simp

/-- Divided Frobenius reciprocity formula for `dualMult H V`. -/
theorem dualMult_eq_card_inv_mul_sum_character {G : Type*} [Group G] [Finite G]
    (H : Subgroup G) (V : FDRep ℂ G) :
    (dualMult H V : ℂ) = (Nat.card H : ℂ)⁻¹ * ∑ᶠ h : H, V.character h.1 := by
  have h := natCard_mul_dualMult H V
  have hH : (Nat.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [← h, ← mul_assoc, inv_mul_cancel₀ hH, one_mul]

section ExtensionIndex

/-- Canonical index of the trivial representation in `Fin (Nat.card (ConjClasses Γ))`. -/
@[expose] noncomputable def trivIndex (Γ : Type*) [Group Γ] [Finite Γ] :
    Fin (Nat.card (ConjClasses Γ)) :=
  (TauCeti.exists_irreducibleCharacter_eq_one ℂ Γ).choose

variable {Γ : Type*} [Group Γ] [Finite Γ]

/-- `TauCeti.irreducibleCharacter ℂ (trivIndex Γ)` is the constant function `1`. -/
@[simp]
theorem irreducibleCharacter_trivIndex (g : Γ) :
    TauCeti.irreducibleCharacter ℂ (trivIndex Γ) g = 1 :=
  congrFun (TauCeti.exists_irreducibleCharacter_eq_one ℂ Γ).choose_spec g

/-- Characterization of the trivial character index. -/
@[simp]
theorem irreducibleCharacter_eq_one_iff {i : Fin (Nat.card (ConjClasses Γ))} :
    TauCeti.irreducibleCharacter ℂ i = (fun _ : Γ ↦ (1 : ℂ)) ↔ i = trivIndex Γ := by
  refine ⟨fun h ↦ TauCeti.irreducibleCharacter_injective ℂ ?_, fun h ↦ by subst h; ext; simp⟩
  rw [h]
  ext g
  simp

/-- The degree of `trivIndex Γ` is `1`. -/
@[simp]
theorem characterDegree_trivIndex :
    TauCeti.characterDegree ℂ (trivIndex Γ) = 1 := by
  have h1 := TauCeti.irreducibleCharacter_one ℂ (trivIndex Γ)
  rw [irreducibleCharacter_trivIndex] at h1
  exact_mod_cast h1.symm

/-- Extension of an index tuple on `S` to `ι` by `trivIndex Γ` outside `S`. -/
@[expose] noncomputable def extendIndex {ι : Type*} (S : Set ι) [DecidablePred (· ∈ S)]
    (j : ↥S → Fin (Nat.card (ConjClasses Γ))) :
    ι → Fin (Nat.card (ConjClasses Γ)) :=
  fun m ↦ if hm : m ∈ S then j ⟨m, hm⟩ else trivIndex Γ

@[simp]
theorem extendIndex_apply_mem {ι : Type*} (S : Set ι) [DecidablePred (· ∈ S)]
    (j : ↥S → Fin (Nat.card (ConjClasses Γ))) {m : ι} (hm : m ∈ S) :
    extendIndex S j m = j ⟨m, hm⟩ :=
  dite_eq_left hm

@[simp]
theorem extendIndex_apply_notMem {ι : Type*} (S : Set ι) [DecidablePred (· ∈ S)]
    (j : ↥S → Fin (Nat.card (ConjClasses Γ))) {m : ι} (hm : m ∉ S) :
    extendIndex S j m = trivIndex Γ :=
  dite_eq_right hm

end ExtensionIndex

section ProductGroup

variable {ι Γ : Type*} [Fintype ι] [Group Γ] [Finite Γ]

/-- Canonical bundled irreducible representation `⨂ m, ρ_{j m}` of `ι → Γ` in `FDRep ℂ (ι → Γ)`. -/
@[expose] noncomputable def externalIrrepFDRep (j : ι → Fin (Nat.card (ConjClasses Γ))) :
    FDRep ℂ (ι → Γ) :=
  FDRep.externalPiTensor fun m ↦ FDRep.of (TauCeti.irreducibleRepresentation ℂ (j m))

/-- Every `externalIrrepFDRep j` is simple in `FDRep ℂ (ι → Γ)`. -/
instance instSimpleExternalIrrepFDRep (j : ι → Fin (Nat.card (ConjClasses Γ))) :
    Simple (externalIrrepFDRep j) := by
  rw [FDRep.simple_iff_isIrreducible]
  have hirr : Representation.IsIrreducible (Representation.externalPiTensor fun m : ι ↦
      (FDRep.of (TauCeti.irreducibleRepresentation ℂ (j m))).ρ) :=
    Representation.isIrreducible_externalPiTensor _ fun m ↦ by
      simpa only [FDRep.of_ρ'] using
        (inferInstance : (TauCeti.irreducibleRepresentation ℂ (j m)).IsIrreducible)
  let e := (FDRep.externalPiTensorEquiv (k := ℂ) (G := fun _ : ι ↦ Γ)
    fun m ↦ FDRep.of (TauCeti.irreducibleRepresentation ℂ (j m))).symm
  exact Representation.isIrreducible_of_linearEquiv e.toLinearEquiv
    (fun g v ↦ LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' g) v) hirr

/-- Character of `externalIrrepFDRep j` factors as the product of factor irreducible characters. -/
@[simp]
theorem character_externalIrrepFDRep (j : ι → Fin (Nat.card (ConjClasses Γ))) (g : ι → Γ) :
    (externalIrrepFDRep j).character g = ∏ m : ι, TauCeti.irreducibleCharacter ℂ (j m) (g m) := by
  rw [← FDRep.character_ρ, externalIrrepFDRep,
    Representation.char_iso (FDRep.externalPiTensorEquiv (k := ℂ) (G := fun _ : ι ↦ Γ)
      fun m ↦ FDRep.of (TauCeti.irreducibleRepresentation ℂ (j m))),
    Representation.char_externalPiTensor]
  refine Finset.prod_congr rfl fun m _ ↦ ?_
  rw [FDRep.character_ρ, FDRep.character_of, TauCeti.character_irreducibleRepresentation]

/-- Dimension of `externalIrrepFDRep j` equals the product of factor irreducible degrees. -/
@[simp]
theorem finrank_externalIrrepFDRep (j : ι → Fin (Nat.card (ConjClasses Γ))) :
    Module.finrank ℂ (externalIrrepFDRep j) = ∏ m : ι, TauCeti.characterDegree ℂ (j m) := by
  have h1 := (externalIrrepFDRep j).char_one
  rw [character_externalIrrepFDRep] at h1
  simp only [Pi.one_apply, TauCeti.irreducibleCharacter_one, ← Nat.cast_prod, Nat.cast_inj] at h1
  exact h1.symm

/-- Distinct index tuples `j₁ ≠ j₂` yield inequivalent representations `externalIrrepFDRep j`. -/
theorem pairwise_isEmpty_equiv_externalIrrepFDRep :
    Pairwise fun j₁ j₂ : ι → Fin (Nat.card (ConjClasses Γ)) ↦
      IsEmpty (Representation.Equiv (externalIrrepFDRep j₁).ρ (externalIrrepFDRep j₂).ρ) := by
  intro j₁ j₂ hne
  rw [← not_nonempty_iff]
  rintro ⟨e⟩
  have h1 : ∀ m : ι, Representation.IsIrreducible
      (FDRep.of (TauCeti.irreducibleRepresentation ℂ (j₁ m))).ρ := fun m ↦ by
    simpa only [FDRep.of_ρ'] using
      (inferInstance : (TauCeti.irreducibleRepresentation ℂ (j₁ m)).IsIrreducible)
  have h2 : ∀ m : ι, Representation.IsIrreducible
      (FDRep.of (TauCeti.irreducibleRepresentation ℂ (j₂ m))).ρ := fun m ↦ by
    simpa only [FDRep.of_ρ'] using
      (inferInstance : (TauCeti.irreducibleRepresentation ℂ (j₂ m)).IsIrreducible)
  have e' := ((FDRep.externalPiTensorEquiv (k := ℂ) (G := fun _ : ι ↦ Γ)
      fun m ↦ FDRep.of (TauCeti.irreducibleRepresentation ℂ (j₁ m))).symm.trans e).trans
    (FDRep.externalPiTensorEquiv (k := ℂ) (G := fun _ : ι ↦ Γ)
      fun m ↦ FDRep.of (TauCeti.irreducibleRepresentation ℂ (j₂ m)))
  have hfac := (Representation.nonempty_equiv_externalPiTensor_iff
    (fun m ↦ (FDRep.of (TauCeti.irreducibleRepresentation ℂ (j₁ m))).ρ)
    (fun m ↦ (FDRep.of (TauCeti.irreducibleRepresentation ℂ (j₂ m))).ρ)).mp ⟨e'⟩
  apply hne
  funext m
  obtain ⟨em⟩ := hfac m
  let _ : Invertible (Nat.card Γ : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have hchar := Representation.char_iso em
  rw [FDRep.of_ρ', FDRep.of_ρ', TauCeti.character_irreducibleRepresentation ℂ,
    TauCeti.character_irreducibleRepresentation ℂ] at hchar
  exact TauCeti.irreducibleCharacter_injective ℂ hchar

omit [Fintype ι] [Finite Γ] in
private theorem card_pi_fin_eq_card_conjClasses [Finite ι] :
    Nat.card (ι → Fin (Nat.card (ConjClasses Γ))) = Nat.card (ConjClasses (ι → Γ)) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [Nat.card_pi, ConjClasses.natCard_pi, finprod_eq_prod_of_fintype]
  simp

/-- Completeness character expansion of `dualFDRep H` in the irreducible basis
`externalIrrepFDRep j`. -/
theorem sum_dualMult_smul_character [DecidableEq ι] (H : Subgroup (ι → Γ)) (g : ι → Γ) :
    (dualFDRep H).character g =
      ∑ j : ι → Fin (Nat.card (ConjClasses Γ)),
        (dualMult H (externalIrrepFDRep j) : ℂ) * (externalIrrepFDRep j).character g := by
  classical
  let _ : Fintype (ι → Γ) := Fintype.ofFinite _
  let _ : Invertible (Nat.card (ι → Γ) : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have hirr : ∀ j, Representation.IsIrreducible (externalIrrepFDRep (ι := ι) (Γ := Γ) j).ρ :=
    fun j ↦ FDRep.isIrreducible_of_simple (externalIrrepFDRep j)
  have hexp := ClassFunction.sum_characterPairing_smul_ofCharacter
    (fun j ↦ (externalIrrepFDRep (ι := ι) (Γ := Γ) j).ρ)
    (pairwise_isEmpty_equiv_externalIrrepFDRep) (card_pi_fin_eq_card_conjClasses)
    (ClassFunction.ofFDRep (dualFDRep H))
  have hg := congrArg (fun f : ClassFunction ℂ (ι → Γ) ↦ f.1 g) hexp
  simp only [ClassFunction.ofFDRep_apply, AddSubmonoidClass.coe_finsetSum,
    SetLike.val_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    ClassFunction.ofCharacter_apply, FDRep.character_ρ] at hg
  rw [← hg]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hpair :
      ClassFunction.characterPairing (ClassFunction.ofCharacter (externalIrrepFDRep j).ρ)
          (ClassFunction.ofFDRep (dualFDRep H)) =
        (dualMult H (externalIrrepFDRep j) : ℂ) := by
    have heq : ClassFunction.ofCharacter (externalIrrepFDRep j).ρ =
        ClassFunction.ofFDRep (externalIrrepFDRep j) := Subtype.ext (funext fun _ ↦ by simp)
    rw [heq, ClassFunction.characterPairing_symm, dualMult_eq_characterPairing]
  rw [hpair]

/-- Explicit direct-sum `FDRep` model of `R(H)` assembled from `dualMult` copies of each
irreducible `externalIrrepFDRep j`. -/
@[expose] noncomputable def dualDirectSum (H : Subgroup (ι → Γ)) :
    FDRep ℂ (ι → Γ) :=
  FDRep.ofShrink (Representation.directSum
    fun p : (Σ j : ι → Fin (Nat.card (ConjClasses Γ)),
        Fin (dualMult H (externalIrrepFDRep j))) ↦ (externalIrrepFDRep p.1).ρ)

/-- `dualFDRep H` is isomorphic in `FDRep ℂ (ι → Γ)` to `dualDirectSum H`. -/
theorem nonempty_iso_dualDirectSum (H : Subgroup (ι → Γ)) :
    Nonempty (dualFDRep H ≅ dualDirectSum H) := by
  classical
  refine FDRep.nonempty_iso_of_character_eq _ _ (funext fun g ↦ ?_)
  rw [sum_dualMult_smul_character H g, dualDirectSum, FDRep.character_ofShrink,
    Representation.char_directSum, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [FDRep.character_ρ]

/-- Dimension identity: `∑ ρ ∈ R(H), dim ρ = |G ⧸ H|`. -/
theorem sum_dualMult_mul_dim_eq_index [DecidableEq ι] (H : Subgroup (ι → Γ)) :
    ∑ j : ι → Fin (Nat.card (ConjClasses Γ)),
        dualMult H (externalIrrepFDRep j) * ∏ m : ι, TauCeti.characterDegree ℂ (j m) =
      Nat.card ((ι → Γ) ⧸ H) := by
  have h1 := sum_dualMult_smul_character H 1
  simp only [FDRep.char_one, finrank_dualFDRep, finrank_externalIrrepFDRep] at h1
  exact_mod_cast h1.symm

/-- Explicit multiset `R(H)` of irreducible constituent tuples `j : ι → Fin k`. -/
@[expose] noncomputable def dualCodeRepMultiset (H : Subgroup (ι → Γ)) :
    Multiset (ι → Fin (Nat.card (ConjClasses Γ))) := by
  classical
  exact Finset.univ.sum fun j ↦ Multiset.replicate (dualMult H (externalIrrepFDRep j)) j

/-- Definitional unfolding of `dualCodeRepMultiset`. -/
theorem dualCodeRepMultiset_def [DecidableEq ι] (H : Subgroup (ι → Γ)) :
    dualCodeRepMultiset H =
      Finset.univ.sum fun j ↦ Multiset.replicate (dualMult H (externalIrrepFDRep j)) j := by
  classical
  rw [dualCodeRepMultiset]
  convert rfl

/-- Multiplicity of `j` in `dualCodeRepMultiset H` equals `dualMult H (externalIrrepFDRep j)`. -/
@[simp]
theorem count_dualCodeRepMultiset (H : Subgroup (ι → Γ))
    (j : ι → Fin (Nat.card (ConjClasses Γ))) :
    (dualCodeRepMultiset H).count j = dualMult H (externalIrrepFDRep j) := by
  classical
  rw [dualCodeRepMultiset_def, Multiset.count_sum']
  rw [Finset.sum_eq_single j]
  · simp
  · intro j' _ hne
    rw [Multiset.count_replicate, ite_eq_right fun h ↦ hne h]
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ j))

omit [Fintype ι] in
private theorem sum_comp_projResHom [Finite ι] (H : Subgroup (ι → Γ)) (S : Set ι)
    {M : Type*} [AddCommMonoid M] (f : projSubgroup H S → M) :
    ∑ᶠ h : H, f (projResHom H S h) = Nat.card (projKernel H S) • ∑ᶠ y : projSubgroup H S, f y := by
  classical
  let _ : Fintype H := Fintype.ofFinite H
  let _ : Fintype (projSubgroup H S) := Fintype.ofFinite (projSubgroup H S)
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  rw [← Finset.sum_fiberwise_of_maps_to (g := projResHom H S) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hconst : ∑ h ∈ Finset.univ.filter (fun h : H ↦ projResHom H S h = y),
      f (projResHom H S h) =
      ∑ _h ∈ Finset.univ.filter (fun h : H ↦ projResHom H S h = y), f y :=
    Finset.sum_congr rfl fun h hh ↦ congrArg f (Finset.mem_filter.mp hh).2
  rw [hconst, Finset.sum_const]
  congr 1
  obtain ⟨h₀, hh₀⟩ := projResHom_surjective H S y
  let e : projKernel H S ≃ {h : H // projResHom H S h = y} :=
    { toFun := fun k ↦ ⟨h₀ * k.1, by
        rw [map_mul, hh₀, (k.2 : projResHom H S k.1 = 1), mul_one]⟩
      invFun := fun h ↦ ⟨h₀⁻¹ * h.1, by
        rw [projKernel_def, MonoidHom.mem_ker, map_mul, map_inv, hh₀, h.2, inv_mul_cancel]⟩
      left_inv := fun k ↦ Subtype.ext (inv_mul_cancel_left h₀ k.1)
      right_inv := fun h ↦ Subtype.ext (mul_inv_cancel_left h₀ h.1) }
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact (Nat.card_congr e).symm

/-- **Exact multiplicity conservation under extension (Lemma 2.2 quantitative form)**:
the multiplicity of `overline{ρ}` in `R(H)` equals the multiplicity of `ρ` in `R(π_S(H))`. -/
theorem dualMult_extendIndex_eq (H : Subgroup (ι → Γ)) (S : Set ι) [DecidablePred (· ∈ S)]
    (j : ↥S → Fin (Nat.card (ConjClasses Γ))) :
    dualMult H (externalIrrepFDRep (extendIndex S j)) =
      dualMult (projSubgroup H S) (externalIrrepFDRep j) := by
  classical
  let _ : Fintype H := Fintype.ofFinite H
  let _ : Fintype (projSubgroup H S) := Fintype.ofFinite (projSubgroup H S)
  have h1 := natCard_mul_dualMult H (externalIrrepFDRep (extendIndex S j))
  have h2 := natCard_mul_dualMult (projSubgroup H S) (externalIrrepFDRep j)
  have hsum : (∑ᶠ h : H, (externalIrrepFDRep (extendIndex S j)).character h.1) =
      (Nat.card (projKernel H S) : ℂ) *
        ∑ᶠ y : projSubgroup H S, (externalIrrepFDRep j).character y.1 := by
    have hpt : ∀ h : H, (externalIrrepFDRep (extendIndex S j)).character h.1 =
        (externalIrrepFDRep j).character (projResHom H S h).1 := by
      intro h
      rw [character_externalIrrepFDRep, character_externalIrrepFDRep]
      have hprod :
          (∏ m : ι, TauCeti.irreducibleCharacter ℂ (extendIndex S j m) (h.1 m)) =
            (∏ m : {m : ι // m ∈ S},
              TauCeti.irreducibleCharacter ℂ (extendIndex S j m.1) (h.1 m.1)) *
            (∏ m : {m : ι // ¬ m ∈ S},
              TauCeti.irreducibleCharacter ℂ (extendIndex S j m.1) (h.1 m.1)) :=
        (Fintype.prod_subtype_mul_prod_subtype (fun m ↦ m ∈ S)
          (fun m ↦ TauCeti.irreducibleCharacter ℂ (extendIndex S j m) (h.1 m))).symm
      rw [hprod]
      have hnot : (∏ m : {m : ι // ¬ m ∈ S},
          TauCeti.irreducibleCharacter ℂ (extendIndex S j m.1) (h.1 m.1)) = 1 :=
        Finset.prod_eq_one fun m _ ↦ by
          rw [extendIndex_apply_notMem S j m.2, irreducibleCharacter_trivIndex]
      rw [hnot, mul_one]
      refine Finset.prod_congr rfl fun m _ ↦ ?_
      rw [extendIndex_apply_mem S j m.2, projResHom_apply]
    simp_rw [hpt]
    rw [sum_comp_projResHom H S (fun y ↦ (externalIrrepFDRep j).character y.1), nsmul_eq_mul]
  have hcard : (Nat.card (projSubgroup H S) : ℂ) * Nat.card (projKernel H S) = Nat.card H := by
    exact_mod_cast natCard_projSubgroup_mul_natCard_projKernel H S
  rw [hsum, ← h2, ← mul_assoc, mul_comm (Nat.card (projKernel H S) : ℂ) _, hcard] at h1
  have hH : (Nat.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  exact_mod_cast mul_left_cancel₀ hH h1

/-- **Lemma 2.2 (Swartz Lemma 9.11)**: `ρ ∈ R(π_S(H)) ↔ overline{ρ} ∈ R(H)`. -/
theorem mem_dualCodeRepMultiset_extendIndex_iff (H : Subgroup (ι → Γ)) (S : Set ι)
    [DecidablePred (· ∈ S)] (j : ↥S → Fin (Nat.card (ConjClasses Γ))) :
    extendIndex S j ∈ dualCodeRepMultiset H ↔ j ∈ dualCodeRepMultiset (projSubgroup H S) := by
  rw [← Multiset.count_pos, ← Multiset.count_pos, count_dualCodeRepMultiset,
    count_dualCodeRepMultiset, dualMult_extendIndex_eq]

/-- Categorical factorwise extension of a `S`-indexed family of representations to `ι`, trivial off
`S`. -/
@[expose] noncomputable def extendFactorFDRep (S : Set ι) [DecidablePred (· ∈ S)]
    (W : ↥S → FDRep ℂ Γ) : FDRep ℂ (ι → Γ) :=
  FDRep.externalPiTensor fun m ↦
    if hm : m ∈ S then W ⟨m, hm⟩ else FDRep.of (Representation.trivial ℂ Γ ℂ)

/-- Multiplicity conservation for arbitrary factorwise extensions `extendFactorFDRep`. -/
theorem dualMult_extendFactorFDRep_eq (H : Subgroup (ι → Γ)) (S : Set ι)
    [DecidablePred (· ∈ S)] (W : ↥S → FDRep ℂ Γ) :
    dualMult H (extendFactorFDRep S W) =
      dualMult (projSubgroup H S) (FDRep.externalPiTensor W) := by
  classical
  let _ : Fintype H := Fintype.ofFinite H
  let _ : Fintype (projSubgroup H S) := Fintype.ofFinite (projSubgroup H S)
  have h1 := natCard_mul_dualMult H (extendFactorFDRep S W)
  have h2 := natCard_mul_dualMult (projSubgroup H S) (FDRep.externalPiTensor W)
  have hsum : (∑ᶠ h : H, (extendFactorFDRep S W).character h.1) =
      (Nat.card (projKernel H S) : ℂ) *
        ∑ᶠ y : projSubgroup H S, (FDRep.externalPiTensor W).character y.1 := by
    have hpt : ∀ h : H, (extendFactorFDRep S W).character h.1 =
        (FDRep.externalPiTensor W).character (projResHom H S h).1 := by
      intro h
      rw [← FDRep.character_ρ, extendFactorFDRep,
        Representation.char_iso (FDRep.externalPiTensorEquiv _),
        Representation.char_externalPiTensor, ← FDRep.character_ρ,
        Representation.char_iso (FDRep.externalPiTensorEquiv _),
        Representation.char_externalPiTensor]
      have hprod := (Fintype.prod_subtype_mul_prod_subtype (fun m ↦ m ∈ S)
        (fun m ↦ (if hm : m ∈ S then W ⟨m, hm⟩
          else FDRep.of (Representation.trivial ℂ Γ ℂ)).character (h.1 m))).symm
      simp_rw [FDRep.character_ρ] at hprod ⊢
      rw [hprod]
      have hnot : (∏ m : {m : ι // ¬ m ∈ S},
          (if hm : m.1 ∈ S then W ⟨m.1, hm⟩
            else FDRep.of (Representation.trivial ℂ Γ ℂ)).character (h.1 m.1)) = 1 :=
        Finset.prod_eq_one fun m _ ↦ by
          rw [dite_eq_right m.2, FDRep.character_of_trivial]
      rw [hnot, mul_one]
      refine Finset.prod_congr rfl fun m _ ↦ ?_
      rw [dite_eq_left m.2, projResHom_apply]
    simp_rw [hpt]
    rw [sum_comp_projResHom H S (fun y ↦ (FDRep.externalPiTensor W).character y.1), nsmul_eq_mul]
  have hcard : (Nat.card (projSubgroup H S) : ℂ) * Nat.card (projKernel H S) = Nat.card H := by
    exact_mod_cast natCard_projSubgroup_mul_natCard_projKernel H S
  rw [hsum, ← h2, ← mul_assoc, mul_comm (Nat.card (projKernel H S) : ℂ) _, hcard] at h1
  have hH : (Nat.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  exact_mod_cast mul_left_cancel₀ hH h1

/-- Swartz Lemma 9.11 for any factor family: `W ∈ R(π_S(H)) ↔ overline{W} ∈ R(H)`. -/
theorem dualMult_extendFactorFDRep_ne_zero_iff (H : Subgroup (ι → Γ)) (S : Set ι)
    [DecidablePred (· ∈ S)] (W : ↥S → FDRep ℂ Γ) :
    dualMult H (extendFactorFDRep S W) ≠ 0 ↔
      dualMult (projSubgroup H S) (FDRep.externalPiTensor W) ≠ 0 := by
  rw [dualMult_extendFactorFDRep_eq]

/-- Weighted multiplicity sum over representations trivial on `S : Finset ι` equals
`|G_{Sᶜ} / π_{Sᶜ}(H)|` (used in Theorem 3.3, Greene's theorem for `R(H)`). -/
theorem sum_dualMult_mul_dim_of_isTrivialOn [DecidableEq ι] (H : Subgroup (ι → Γ))
    (S : Finset ι) :
    ∑ j ∈ Finset.univ.filter (fun j : ι → Fin (Nat.card (ConjClasses Γ)) ↦
        ∀ m ∈ S, j m = trivIndex Γ),
        dualMult H (externalIrrepFDRep j) * ∏ m : ι, TauCeti.characterDegree ℂ (j m) =
      Nat.card ((↥((Sᶜ : Finset ι) : Set ι) → Γ) ⧸
        projSubgroup H ((Sᶜ : Finset ι) : Set ι)) := by
  classical
  let Sc : Set ι := ((Sᶜ : Finset ι) : Set ι)
  let T : Finset (ι → Fin (Nat.card (ConjClasses Γ))) :=
    Finset.univ.filter fun j ↦ ∀ m ∈ S, j m = trivIndex Γ
  let fwd : (↥Sc → Fin (Nat.card (ConjClasses Γ))) → T :=
    fun j' ↦ ⟨extendIndex Sc j', Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun m hm ↦ by
      have hm_not : m ∉ Sc := by simpa [Sc] using hm
      exact extendIndex_apply_notMem Sc j' hm_not⟩⟩
  let bwd : T → (↥Sc → Fin (Nat.card (ConjClasses Γ))) :=
    fun j m ↦ j.1 m.1
  let e : (↥Sc → Fin (Nat.card (ConjClasses Γ))) ≃ T :=
    { toFun := fwd
      invFun := bwd
      left_inv := fun j' ↦ funext fun m ↦ extendIndex_apply_mem Sc j' m.2
      right_inv := fun j ↦ Subtype.ext <| funext fun m ↦ by
        change extendIndex Sc (bwd j) m = j.1 m
        by_cases hm : m ∈ Sc
        · exact extendIndex_apply_mem Sc (bwd j) hm
        · have hmS : m ∈ S := by
            by_contra hmS
            exact hm (by simp [Sc, hmS])
          rw [extendIndex_apply_notMem Sc (bwd j) hm]
          exact ((Finset.mem_filter.mp j.2).2 m hmS).symm }
  rw [← Finset.sum_coe_sort T]
  rw [← (Fintype.sum_equiv e _ (fun j : T ↦
      dualMult H (externalIrrepFDRep j.1) *
        ∏ m : ι, TauCeti.characterDegree ℂ (j.1 m)) fun _ ↦ rfl)]
  rw [← sum_dualMult_mul_dim_eq_index (projSubgroup H Sc)]
  refine Finset.sum_congr rfl fun j' _ ↦ ?_
  change dualMult H (externalIrrepFDRep (extendIndex Sc j')) *
      ∏ m : ι, TauCeti.characterDegree ℂ (extendIndex Sc j' m) =
    dualMult (projSubgroup H Sc) (externalIrrepFDRep j') *
      ∏ m : ↥Sc, TauCeti.characterDegree ℂ (j' m)
  rw [dualMult_extendIndex_eq H Sc j']
  congr 1
  rw [← (Fintype.prod_subtype_mul_prod_subtype (fun m ↦ m ∈ Sc)
    (fun m ↦ TauCeti.characterDegree ℂ (extendIndex Sc j' m)))]
  have hnot : (∏ m : {m : ι // ¬ m ∈ Sc},
      TauCeti.characterDegree ℂ (extendIndex Sc j' m.1)) = 1 :=
    Finset.prod_eq_one fun m _ ↦ by
      rw [extendIndex_apply_notMem Sc j' m.2, characterDegree_trivIndex]
  rw [hnot, mul_one]
  convert Fintype.prod_equiv (Equiv.refl ↥Sc)
    (fun m : ↥Sc ↦ TauCeti.characterDegree ℂ (extendIndex Sc j' m.1))
    (fun m : ↥Sc ↦ TauCeti.characterDegree ℂ (j' m))
    fun m ↦ congrArg (TauCeti.characterDegree ℂ) (extendIndex_apply_mem Sc j' m.2)

end ProductGroup

end DualMultiplicities

/-! ### Dual Weight Enumerator, Complete Weight Enumerator, and Character Table Matrix -/

section DualWeightEnumerators

variable {ι Γ : Type*} [Fintype ι] [Group Γ] [Finite Γ]

/-- Weight `w(j) = n - |triv(j)|` of a dual codeword `j : ι → Fin k`. -/
@[expose] noncomputable def dualWordWeight (j : ι → Fin (Nat.card (ConjClasses Γ))) : ℕ := by
  classical
  exact Fintype.card {m : ι // j m ≠ trivIndex Γ}

/-- `dualWordWeight j` equals `n - |{m | j m = trivIndex Γ}|`. -/
theorem dualWordWeight_eq_card_sub_triv
    (j : ι → Fin (Nat.card (ConjClasses Γ))) :
    dualWordWeight j = Fintype.card ι -
      (Finset.univ.filter fun m ↦ j m = trivIndex Γ).card := by
  classical
  rw [dualWordWeight, Fintype.card_subtype_compl, Fintype.card_subtype]

/-- `dualWordWeight j ≤ Fintype.card ι`. -/
theorem dualWordWeight_le_card (j : ι → Fin (Nat.card (ConjClasses Γ))) :
    dualWordWeight j ≤ Fintype.card ι := by
  classical
  rw [dualWordWeight_eq_card_sub_triv]
  exact Nat.sub_le _ _

/-- One-variable weight enumerator `W_{R(H)}(z) = ∑_{ρ ∈ R(H)} (dim ρ) z^{w(ρ)}`. -/
@[expose] noncomputable def dualWeightPoly (H : Subgroup (ι → Γ)) : Polynomial ℤ := by
  classical
  exact ∑ j : ι → Fin (Nat.card (ConjClasses Γ)),
    ((dualMult H (externalIrrepFDRep j) * ∏ m : ι, TauCeti.characterDegree ℂ (j m) : ℕ) : ℤ) •
      Polynomial.X ^ dualWordWeight j

/-- Definitional unfolding of `dualWeightPoly`. -/
theorem dualWeightPoly_def [DecidableEq ι] (H : Subgroup (ι → Γ)) :
    dualWeightPoly H =
      ∑ j : ι → Fin (Nat.card (ConjClasses Γ)),
        ((dualMult H (externalIrrepFDRep j) * ∏ m : ι, TauCeti.characterDegree ℂ (j m) : ℕ) : ℤ) •
          Polynomial.X ^ dualWordWeight j := by
  classical
  rw [dualWeightPoly]
  convert rfl

/-- Evaluating `dualWeightPoly H` in any commutative ring `R`. -/
@[simp]
theorem dualWeightPoly_aeval [DecidableEq ι] {R : Type*} [CommRing R] (H : Subgroup (ι → Γ))
    (z : R) :
    Polynomial.aeval z (dualWeightPoly H) =
      ∑ j : ι → Fin (Nat.card (ConjClasses Γ)),
        (dualMult H (externalIrrepFDRep j) * ∏ m : ι, TauCeti.characterDegree ℂ (j m) : R) *
          z ^ dualWordWeight j := by
  rw [dualWeightPoly_def, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Algebra.smul_def, map_mul, map_pow, Polynomial.aeval_X]
  simp

/-- Evaluating `dualWeightPoly H` at `1` gives `|(ι → Γ) ⧸ H|`. -/
@[simp]
theorem dualWeightPoly_aeval_one {R : Type*} [CommRing R] (H : Subgroup (ι → Γ)) :
    Polynomial.aeval (1 : R) (dualWeightPoly H) = (Nat.card ((ι → Γ) ⧸ H) : R) := by
  classical
  rw [dualWeightPoly_aeval]
  simp only [one_pow, mul_one, ← Nat.cast_mul, ← Nat.cast_sum]
  rw [sum_dualMult_mul_dim_eq_index]

/-- `dualWeightPoly H` equals the multiset sum `∑ j ∈ dualCodeRepMultiset H, (dim j) X^{w(j)}`. -/
theorem dualWeightPoly_eq_multiset_sum (H : Subgroup (ι → Γ)) :
    dualWeightPoly H =
      ((dualCodeRepMultiset H).map fun j ↦
        ((∏ m : ι, TauCeti.characterDegree ℂ (j m) : ℕ) : ℤ) •
          Polynomial.X ^ dualWordWeight j).sum := by
  classical
  rw [dualWeightPoly_def, dualCodeRepMultiset_def]
  change _ = Multiset.sumAddMonoidHom (Multiset.mapAddMonoidHom (fun j ↦
    ((∏ m : ι, TauCeti.characterDegree ℂ (j m) : ℕ) : ℤ) •
      Polynomial.X ^ dualWordWeight j)
    (∑ j, Multiset.replicate (dualMult H (externalIrrepFDRep j)) j))
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change _ = (Multiset.map (fun j ↦
    ((∏ m : ι, TauCeti.characterDegree ℂ (j m) : ℕ) : ℤ) • Polynomial.X ^ dualWordWeight j)
    (Multiset.replicate (dualMult H (externalIrrepFDRep j)) j)).sum
  simp only [Multiset.map_replicate, Multiset.sum_replicate, zsmul_eq_mul, nsmul_eq_mul,
    Nat.cast_mul, Int.cast_mul, Int.cast_natCast, mul_assoc]

/-- Complete weight enumerator `cwe_{R(H)}` relative to an ordering
`r : Fin k ≃ Fin |ConjClasses Γ|` of the irreducible representations of `Γ`. -/
@[expose] noncomputable def dualCodeCWE {k : ℕ} (H : Subgroup (ι → Γ))
    (r : Fin k ≃ Fin (Nat.card (ConjClasses Γ))) : MvPolynomial (Fin k) ℤ := by
  classical
  exact ∑ j : ι → Fin k,
    MvPolynomial.C (dualMult H (externalIrrepFDRep (r ∘ j)) : ℤ) * ∏ m : ι, MvPolynomial.X (j m)

/-- Definitional unfolding of `dualCodeCWE`. -/
theorem dualCodeCWE_def {k : ℕ} [DecidableEq ι] (H : Subgroup (ι → Γ))
    (r : Fin k ≃ Fin (Nat.card (ConjClasses Γ))) :
    dualCodeCWE H r =
      ∑ j : ι → Fin k,
        MvPolynomial.C (dualMult H (externalIrrepFDRep (r ∘ j)) : ℤ) *
          ∏ m : ι, MvPolynomial.X (j m) := by
  classical
  rw [dualCodeCWE]
  convert rfl

omit [Fintype ι] in
/-- Character table matrix `T_{p, j} = χ_{r(p)}(c_j)` relative to conjugacy-class ordering `c`
and irreducible ordering `r`. -/
@[expose] noncomputable def charTableMatrix {k : ℕ} (c : Fin k ≃ ConjClasses Γ)
    (r : Fin k ≃ Fin (Nat.card (ConjClasses Γ))) : Matrix (Fin k) (Fin k) ℂ :=
  fun p j ↦ TauCeti.characterTable ℂ Γ (r p) (c j)

omit [Fintype ι] in
/-- Definitional unfolding of `charTableMatrix`. -/
theorem charTableMatrix_def {k : ℕ} (c : Fin k ≃ ConjClasses Γ)
    (r : Fin k ≃ Fin (Nat.card (ConjClasses Γ))) (p j : Fin k) :
    charTableMatrix c r p j = TauCeti.characterTable ℂ Γ (r p) (c j) :=
  rfl

end DualWeightEnumerators

end Papers.arxiv_2402_17597
