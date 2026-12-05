module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jouni Järvinen, Sándor Radeleczki, "The
   structure of rough sets defined by reflexive relations", arXiv:2412.10863,
   https://arxiv.org/abs/2412.10863, DOI: https://doi.org/10.1016/j.ijar.2025.109471. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Lattice.NelsonAlgebra
public import Papers.arxiv_2412_10863.CompleteDistributivity

/-!
# Nelson Algebra Structure of Rough Set Completions

This module formalizes Section 5 (`\label{Sec:NelsonAlgebras}`, lines 1809–2416) of
Jouni Järvinen and Sándor Radeleczki, *The structure of rough sets defined by reflexive relations*
(`arXiv:2412.10863`). It equips `RoughDM R` with its canonical pseudo-Kleene, Kleene, complete
Kleene, and quasi-Nelson structures, determines the Kleene partition $J^- / J^0 / J^+$ of
completely join-irreducible elements and Monteiro's involution $g$, establishes the
pre-interpolation lemma and the Järvinen--Radeleczki characterization of when `RoughDM R` forms a
Nelson algebra, and verifies the `joinRSRel` (`Fin 3`) and `complDistrRel` (`Fin 4`) witnesses,
the nonempty-core sufficient condition, the quasiorder specialization, and the inverse-relation
transfer proposition.

## Main declarations

- `RoughSet.RoughDM.instPseudoKleeneAlgebra`, `RoughSet.RoughDM.inv_eq_dmInv`,
  `RoughSet.RoughDM.kleeneLatticeOfDistrib`, `RoughSet.RoughDM.completeKleeneLatticeOfDistrib`,
  `RoughSet.RoughDM.completeKleeneLatticeOfCompletelyDistrib`,
  `RoughSet.RoughDM.quasiNelsonAlgebraOfCompletelyDistrib`, and
  `RoughSet.roughDM_nonempty_quasiNelson_of_completelyDistrib_any`: pseudo-Kleene, Kleene, complete
  Kleene, and quasi-Nelson structures on `RoughDM R` for reflexive `R`.
- `RoughSet.kleeneIrredNeg_roughDM_eq`, `RoughSet.deMorganDualIrred_ofSet_singleton_eq`,
  `RoughSet.kleeneIrredPos_roughDM_eq`, and `RoughSet.kleeneIrredZero_roughDM_eq`: exact
  description of the $J^- / J^0 / J^+$ partition and Monteiro's map $g$ on `RoughDM R`.
- `RoughSet.exists_upperApprox_singleton_superset_iff_le_deMorganDualIrred`,
  `RoughSet.isNelson_roughDM_iff`, and `RoughSet.isNelson_roughDM_iff_exists_nelsonAlgebra`:
  pre-interpolation lemma and characterization of when `RoughDM R` forms a Nelson algebra.
- `RoughSet.joinRSRel_isSupSpatial`, `RoughSet.joinRSRel_completelyDistrib`,
  `RoughSet.joinRSRel_isNelson`, and `RoughSet.joinRSRelNelsonAlgebra`: verification that
  `RoughDM joinRSRel` forms a Nelson algebra.
- `RoughSet.complDistrRel_isSupSpatial`, `RoughSet.complDistrRel_completelyDistrib`,
  `RoughSet.complDistrRel_sup_singletons`, `RoughSet.complDistrRel_inf_sets`,
  `RoughSet.complDistrRel_dmInv_set`, `RoughSet.complDistrRel_deMorganDualIrred_eq`,
  `RoughSet.complDistrRel_kleeneIrredNeg_eq`, `RoughSet.complDistrRel_kleeneIrredZero_eq`,
  `RoughSet.complDistrRel_kleeneIrredPos_eq`, `RoughSet.complDistrRel_not_isNelson`, and
  `RoughSet.complDistrRel_not_exists_nelsonAlgebra`: explicit calculations, $g$-values, Kleene
  partition, and failure of the Nelson identity on `RoughDM complDistrRel`.
- `RoughSet.isNelson_roughDM_of_nonempty_nbhdCore` and
  `RoughSet.nonempty_nelsonAlgebra_roughDM_of_nonempty_nbhdCore`: sufficient condition for
  `RoughDM R` to form a Nelson algebra when all cores of `R` and `flip R` are nonempty.
- `RoughSet.relNbh_subset_iff_of_quasiorder`, `RoughSet.nbhdCore_eq_of_quasiorder`,
  `RoughSet.nonempty_nbhdCore_of_quasiorder`, `RoughSet.isNelson_roughDM_of_quasiorder`, and
  `RoughSet.nonempty_nelsonAlgebra_roughDM_of_quasiorder`: quasiorder specialization.
- `RoughSet.roughDM_flip_completelyDistrib_iff`, `RoughSet.roughDM_flip_isSupSpatial_iff`,
  `RoughSet.isNelson_roughDM_and_flip_of_nonempty_nbhdCore`, and
  `RoughSet.nonempty_nelsonAlgebra_roughDM_and_flip_of_nonempty_nbhdCore`: transfer of complete
  distributivity, spatiality, and Nelson algebra structure between `RoughDM R` and
  `RoughDM (flip R)`.

## Source correspondence

- `main.tex`, Section 5 (`\label{Sec:NelsonAlgebras}`,
  lines 1809–2416):
  - `Eq:Gee` / `(J1)`–`(J3)` & `lem:KleeneNeg` (lines 1830–1892): proved generally in
    `PaperLib.Order.Lattice.NelsonAlgebra` (`Order.deMorganDualIrred`,
    `Order.deMorganDualIrred_anti`, `Order.deMorganDualIrred_deMorganDualIrred`,
    `Order.le_deMorganDualIrred_or_deMorganDualIrred_le`,
    `Order.mem_kleeneIrredNeg_iff_deMorganDualIrred_mem_pos`,
    `Order.kleeneIrredNeg_eq_setOf_le_inv`).
  - `Prop:Kleene` (lines 1894–1902): `RoughSet.RoughDM.instPseudoKleeneAlgebra`,
    `RoughSet.RoughDM.inv_eq_dmInv`, `RoughSet.RoughDM.kleeneLatticeOfDistrib`,
    `RoughSet.RoughDM.completeKleeneLatticeOfDistrib`.
  - `prop:partition_of_J` (lines 1908–2035): `RoughSet.kleeneIrredNeg_roughDM_eq`,
    `RoughSet.deMorganDualIrred_ofSet_singleton_eq`, `RoughSet.kleeneIrredPos_roughDM_eq`,
    `RoughSet.kleeneIrredZero_roughDM_eq`.
  - `def:quasi-Nelson` (lines 2047–2055): proved generally in
    `PaperLib.Order.Lattice.NelsonAlgebra` (`QuasiNelsonAlgebra`,
    `QuasiNelsonAlgebra.ofCompletelyDistrib`).
  - `cor:quasi_nelson` (lines 2059–2064):
    `RoughSet.RoughDM.completeKleeneLatticeOfCompletelyDistrib`,
    `RoughSet.RoughDM.quasiNelsonAlgebraOfCompletelyDistrib`,
    `RoughSet.roughDM_nonempty_quasiNelson_of_completelyDistrib_any`.
  - `lem:pre_interpolation` (lines 2088–2140):
    `RoughSet.exists_upperApprox_singleton_superset_iff_le_deMorganDualIrred`.
  - `thm:characterization` (lines 2144–2224): `RoughSet.isNelson_roughDM_iff`,
    `RoughSet.isNelson_roughDM_iff_exists_nelsonAlgebra`.
  - `Exa:NelsonEquivalence` (lines 2230–2247): `RoughSet.joinRSRel_isSupSpatial`,
    `RoughSet.joinRSRel_completelyDistrib`, `RoughSet.joinRSRel_isNelson`,
    `RoughSet.joinRSRelNelsonAlgebra`.
  - `Exa:NelsonSimilar` (lines 2249–2315): `RoughSet.complDistrRel_isSupSpatial`,
    `RoughSet.complDistrRel_completelyDistrib`, `RoughSet.complDistrRel_sup_singletons`,
    `RoughSet.complDistrRel_inf_sets`, `RoughSet.complDistrRel_dmInv_set`,
    `RoughSet.complDistrRel_deMorganDualIrred_eq`, `RoughSet.complDistrRel_kleeneIrredNeg_eq`,
    `RoughSet.complDistrRel_kleeneIrredZero_eq`, `RoughSet.complDistrRel_kleeneIrredPos_eq`,
    `RoughSet.complDistrRel_not_isNelson`, `RoughSet.complDistrRel_not_exists_nelsonAlgebra`.
  - `prop:impl_Nelson` (lines 2320–2338): `RoughSet.isNelson_roughDM_of_nonempty_nbhdCore`,
    `RoughSet.nonempty_nelsonAlgebra_roughDM_of_nonempty_nbhdCore`.
  - Quasiorder remarks (lines 2367–2379): `RoughSet.relNbh_subset_iff_of_quasiorder`,
    `RoughSet.nbhdCore_eq_of_quasiorder`, `RoughSet.nonempty_nbhdCore_of_quasiorder`,
    `RoughSet.isNelson_roughDM_of_quasiorder`,
    `RoughSet.nonempty_nelsonAlgebra_roughDM_of_quasiorder`.
  - Final Proposition (lines 2387–2415): `RoughSet.roughDM_flip_completelyDistrib_iff`,
    `RoughSet.roughDM_flip_isSupSpatial_iff`,
    `RoughSet.isNelson_roughDM_and_flip_of_nonempty_nbhdCore`,
    `RoughSet.nonempty_nelsonAlgebra_roughDM_and_flip_of_nonempty_nbhdCore`.
-/

@[expose] public section

open Function OrderDual Set

namespace Papers.arxiv_2412_10863

namespace RoughSet

section KleeneAndQuasiNelson

namespace RoughDM

private lemma fst_inf_dmInv_of_refl {U : Type*} {R : U → U → Prop} [Std.Refl R]
    (a : RoughDM R) : (a ⊓ a.dmInv).fst = ⊥ := by
  apply SetLike.coe_injective
  rw [fst_inf, LowerApproxSet.coe_inf, fst_dmInv, LowerApproxSet.coe_bot_of_refl,
    eq_empty_iff_forall_notMem]
  rintro x ⟨hxa, hna⟩
  exact hna (a.fst_subset_snd_of_refl hxa)

private lemma snd_sup_dmInv_of_refl {U : Type*} {R : U → U → Prop} [Std.Refl R]
    (b : RoughDM R) : (b ⊔ b.dmInv).snd = ⊤ := by
  apply SetLike.coe_injective
  rw [snd_sup, UpperApproxSet.coe_sup, snd_dmInv, UpperApproxSet.coe_top_of_refl,
    eq_univ_iff_forall]
  intro x
  by_cases hxf : x ∈ (b.fst : Set U)
  · exact Or.inl (b.fst_subset_snd_of_refl hxf)
  · exact Or.inr hxf

/-- For any reflexive relation `R`, `RoughDM R` with `dmInv` is a `PseudoKleeneAlgebra` sharing
`RoughDM.instCompleteLattice.toLattice` and `RoughDM.instCompleteLattice.toBoundedOrder`. -/
instance instPseudoKleeneAlgebra {U : Type*} (R : U → U → Prop) [Std.Refl R] :
    PseudoKleeneAlgebra (RoughDM R) where
  __ := (inferInstance : CompleteLattice (RoughDM R)).toLattice
  __ := (inferInstance : CompleteLattice (RoughDM R)).toBoundedOrder
  inv := dmInv
  inv_antitone _ _ h := dmInv_antitone h
  inv_inv := dmInv_dmInv
  kleene_cond a b := by
    rw [le_iff, fst_inf_dmInv_of_refl a, snd_sup_dmInv_of_refl b]
    exact ⟨bot_le, le_top⟩

/-- On `RoughDM R` with `[Std.Refl R]`, `InvolutionLattice.inv` agrees with `RoughDM.dmInv`. -/
@[simp, grind =]
theorem inv_eq_dmInv {U : Type*} {R : U → U → Prop} [Std.Refl R] (p : RoughDM R) :
    InvolutionLattice.inv p = p.dmInv :=
  rfl

/-- If `R` is reflexive and `RoughDM R` is distributive, then `RoughDM R` is a `KleeneLattice`
sharing `RoughDM.instCompleteLattice`'s lattice and bounded order. -/
@[instance_reducible]
def kleeneLatticeOfDistrib {U : Type*} (R : U → U → Prop) [Std.Refl R]
    (h_distrib : ∀ x y z : RoughDM R, (x ⊔ y) ⊓ (x ⊔ z) ≤ x ⊔ (y ⊓ z)) :
    KleeneLattice (RoughDM R) where
  __ := instPseudoKleeneAlgebra R
  le_sup_inf := h_distrib

/-- Definitional unfolding of `RoughDM.kleeneLatticeOfDistrib`. -/
lemma kleeneLatticeOfDistrib_def {U : Type*} (R : U → U → Prop) [Std.Refl R]
    (h_distrib : ∀ x y z : RoughDM R, (x ⊔ y) ⊓ (x ⊔ z) ≤ x ⊔ (y ⊓ z)) :
    kleeneLatticeOfDistrib R h_distrib =
      { instPseudoKleeneAlgebra R with le_sup_inf := h_distrib } :=
  rfl

/-- Evaluation of `InvolutionLattice.inv` on `RoughDM.kleeneLatticeOfDistrib`. -/
@[simp]
lemma inv_kleeneLatticeOfDistrib {U : Type*} (R : U → U → Prop) [Std.Refl R]
    (h_distrib : ∀ x y z : RoughDM R, (x ⊔ y) ⊓ (x ⊔ z) ≤ x ⊔ (y ⊓ z)) (p : RoughDM R) :
    @InvolutionLattice.inv (RoughDM R)
      (kleeneLatticeOfDistrib R h_distrib).toInvolutionLattice p = p.dmInv :=
  rfl

/-- Complete Kleene lattice structure on `RoughDM R` for a reflexive relation `R` with
distributive `RoughDM R`, sharing `RoughDM.instCompleteLattice` and `instPseudoKleeneAlgebra R`. -/
@[instance_reducible]
def completeKleeneLatticeOfDistrib {U : Type*} (R : U → U → Prop) [Std.Refl R]
    (h_distrib : ∀ x y z : RoughDM R, (x ⊔ y) ⊓ (x ⊔ z) ≤ x ⊔ (y ⊓ z)) :
    CompleteKleeneLattice (RoughDM R) where
  __ := (inferInstance : CompleteLattice (RoughDM R))
  __ := kleeneLatticeOfDistrib R h_distrib

/-- Definitional unfolding of `RoughDM.completeKleeneLatticeOfDistrib`. -/
lemma completeKleeneLatticeOfDistrib_def {U : Type*} (R : U → U → Prop) [Std.Refl R]
    (h_distrib : ∀ x y z : RoughDM R, (x ⊔ y) ⊓ (x ⊔ z) ≤ x ⊔ (y ⊓ z)) :
    completeKleeneLatticeOfDistrib R h_distrib =
      { (inferInstance : CompleteLattice (RoughDM R)), kleeneLatticeOfDistrib R h_distrib with } :=
  rfl

/-- Evaluation of `InvolutionLattice.inv` on `RoughDM.completeKleeneLatticeOfDistrib`. -/
@[simp]
lemma inv_completeKleeneLatticeOfDistrib {U : Type*} (R : U → U → Prop) [Std.Refl R]
    (h_distrib : ∀ x y z : RoughDM R, (x ⊔ y) ⊓ (x ⊔ z) ≤ x ⊔ (y ⊓ z)) (p : RoughDM R) :
    @InvolutionLattice.inv (RoughDM R)
      (completeKleeneLatticeOfDistrib R h_distrib).toInvolutionLattice p = p.dmInv :=
  rfl

/-- Complete Kleene lattice structure on `RoughDM R` from complete distributivity. -/
@[instance_reducible]
noncomputable def completeKleeneLatticeOfCompletelyDistrib {U : Type*} (R : U → U → Prop)
    [Std.Refl R] (hCD : CompletelyDistribLattice.MinimalAxioms (RoughDM R)) :
    CompleteKleeneLattice (RoughDM R) :=
  completeKleeneLatticeOfDistrib R fun x y z ↦ by
    let _ := CompletelyDistribLattice.ofMinimalAxioms hCD
    exact le_sup_inf

/-- Definitional unfolding of `RoughDM.completeKleeneLatticeOfCompletelyDistrib`. -/
lemma completeKleeneLatticeOfCompletelyDistrib_def {U : Type*} (R : U → U → Prop)
    [Std.Refl R] (hCD : CompletelyDistribLattice.MinimalAxioms (RoughDM R)) :
    completeKleeneLatticeOfCompletelyDistrib R hCD =
      completeKleeneLatticeOfDistrib R (fun x y z ↦ by
        let _ := CompletelyDistribLattice.ofMinimalAxioms hCD
        exact le_sup_inf) :=
  rfl

/-- Evaluation of `InvolutionLattice.inv` on
`RoughDM.completeKleeneLatticeOfCompletelyDistrib`. -/
@[simp]
lemma inv_completeKleeneLatticeOfCompletelyDistrib {U : Type*} (R : U → U → Prop)
    [Std.Refl R] (hCD : CompletelyDistribLattice.MinimalAxioms (RoughDM R)) (p : RoughDM R) :
    @InvolutionLattice.inv (RoughDM R)
      (completeKleeneLatticeOfCompletelyDistrib R hCD).toInvolutionLattice p = p.dmInv :=
  rfl

/-- Canonical `QuasiNelsonAlgebra` structure on a completely distributive `RoughDM R` for
reflexive `R`. -/
@[instance_reducible]
noncomputable def quasiNelsonAlgebraOfCompletelyDistrib {U : Type*} (R : U → U → Prop)
    [Std.Refl R] (hCD : CompletelyDistribLattice.MinimalAxioms (RoughDM R)) :
    QuasiNelsonAlgebra (RoughDM R) :=
  @QuasiNelsonAlgebra.ofCompletelyDistrib (RoughDM R)
    (completeKleeneLatticeOfCompletelyDistrib R hCD) hCD

/-- Definitional unfolding of `RoughDM.quasiNelsonAlgebraOfCompletelyDistrib`. -/
lemma quasiNelsonAlgebraOfCompletelyDistrib_def {U : Type*} (R : U → U → Prop) [Std.Refl R]
    (hCD : CompletelyDistribLattice.MinimalAxioms (RoughDM R)) :
    quasiNelsonAlgebraOfCompletelyDistrib R hCD =
      @QuasiNelsonAlgebra.ofCompletelyDistrib (RoughDM R)
        (completeKleeneLatticeOfCompletelyDistrib R hCD) hCD :=
  rfl

/-- Evaluation of weak implication on `RoughDM.quasiNelsonAlgebraOfCompletelyDistrib`. -/
@[simp]
lemma wimp_quasiNelsonAlgebraOfCompletelyDistrib {U : Type*} (R : U → U → Prop) [Std.Refl R]
    (hCD : CompletelyDistribLattice.MinimalAxioms (RoughDM R)) (a b : RoughDM R) :
    @QuasiNelsonAlgebra.wimp (RoughDM R) (quasiNelsonAlgebraOfCompletelyDistrib R hCD) a b =
      @CompleteKleeneLattice.wimp (RoughDM R)
        (completeKleeneLatticeOfCompletelyDistrib R hCD) a b :=
  rfl

/-- Evaluation of `InvolutionLattice.inv` on `RoughDM.quasiNelsonAlgebraOfCompletelyDistrib`. -/
@[simp]
lemma inv_quasiNelsonAlgebraOfCompletelyDistrib {U : Type*} (R : U → U → Prop) [Std.Refl R]
    (hCD : CompletelyDistribLattice.MinimalAxioms (RoughDM R)) (p : RoughDM R) :
    @InvolutionLattice.inv (RoughDM R)
      (quasiNelsonAlgebraOfCompletelyDistrib R hCD).toInvolutionLattice p = p.dmInv :=
  rfl

end RoughDM

/-- For a reflexive relation `R` on `U`, if any of `UpperApproxSet R`, `LowerApproxSet R`,
`UpperApproxSet (flip R)`, or `LowerApproxSet (flip R)` is completely distributive, then
`RoughDM R` admits a `QuasiNelsonAlgebra` structure. -/
theorem roughDM_nonempty_quasiNelson_of_completelyDistrib_any {U : Type*} (R : U → U → Prop)
    [Std.Refl R]
    (h : Nonempty (CompletelyDistribLattice.MinimalAxioms (UpperApproxSet R)) ∨
      Nonempty (CompletelyDistribLattice.MinimalAxioms (LowerApproxSet R)) ∨
      Nonempty (CompletelyDistribLattice.MinimalAxioms (UpperApproxSet (flip R))) ∨
      Nonempty (CompletelyDistribLattice.MinimalAxioms (LowerApproxSet (flip R)))) :
    Nonempty (QuasiNelsonAlgebra (RoughDM R)) := by
  have hCD : Nonempty (CompletelyDistribLattice.MinimalAxioms (RoughDM R)) := by
    rcases h with h1 | h2 | h3 | h4
    · exact (roughDM_completelyDistrib_iff_upperApproxSet R).mpr h1
    · exact (roughDM_completelyDistrib_iff_lowerApproxSet R).mpr h2
    · exact (roughDM_completelyDistrib_iff_upperApproxSet_flip R).mpr h3
    · exact (roughDM_completelyDistrib_iff_lowerApproxSet_flip R).mpr h4
  rcases hCD with ⟨minAx⟩
  exact ⟨RoughDM.quasiNelsonAlgebraOfCompletelyDistrib R minAx⟩

end KleeneAndQuasiNelson

section PartitionOfJ

private lemma frame_upperApproxSet_of_roughDM {U : Type*} {R : U → U → Prop}
    (hCD : CompletelyDistribLattice.MinimalAxioms (RoughDM R)) :
    Nonempty (Order.Frame.MinimalAxioms (UpperApproxSet R)) := by
  obtain ⟨minUp⟩ := (roughDM_completelyDistrib_iff_upperApproxSet R).mp ⟨hCD⟩
  exact ⟨minUp.toCompleteDistribLattice.toFrame⟩

private lemma frame_upperApproxSet_flip_of_roughDM {U : Type*} {R : U → U → Prop}
    (hCD : CompletelyDistribLattice.MinimalAxioms (RoughDM R)) :
    Nonempty (Order.Frame.MinimalAxioms (UpperApproxSet (flip R))) := by
  obtain ⟨minFlip⟩ := (roughDM_completelyDistrib_iff_upperApproxSet_flip R).mp ⟨hCD⟩
  exact ⟨minFlip.toCompleteDistribLattice.toFrame⟩

private lemma completeSupPrime_upperApproxSet_of_roughDM {U : Type*} {R : U → U → Prop}
    (hCD : CompletelyDistribLattice.MinimalAxioms (RoughDM R)) {B : UpperApproxSet R}
    (hB : CompleteSupIrred B) : CompleteSupPrime B := by
  obtain ⟨hF⟩ := frame_upperApproxSet_of_roughDM hCD
  let _ : Order.Frame (UpperApproxSet R) := Order.Frame.ofMinimalAxioms hF
  exact CompleteSupPrime.of_completeSupIrred hB

private lemma completeSupPrime_upperApproxSet_flip_of_roughDM {U : Type*} {R : U → U → Prop}
    (hCD : CompletelyDistribLattice.MinimalAxioms (RoughDM R)) {B : UpperApproxSet (flip R)}
    (hB : CompleteSupIrred B) : CompleteSupPrime B := by
  obtain ⟨hF⟩ := frame_upperApproxSet_flip_of_roughDM hCD
  let _ : Order.Frame (UpperApproxSet (flip R)) := Order.Frame.ofMinimalAxioms hF
  exact CompleteSupPrime.of_completeSupIrred hB

private lemma not_mem_singletonSet_of_ofSet_singleton_eq {U : Type*} {R : U → U → Prop}
    [Std.Refl R] {x y : U} (hEq : RoughDM.ofSet R {x} = RoughDM.ofSet R {y})
    (hy : y ∉ singletonSet R) : x ∉ singletonSet R := by
  intro hx
  have hfst := congrArg (fun p : RoughDM R ↦ (p.fst : Set U)) hEq
  rw [RoughDM.fst_ofSet, LowerApproxSet.coe_ofSet, RoughDM.fst_ofSet,
    LowerApproxSet.coe_ofSet, lowerApprox_singleton_of_mem_singletonSet hx,
    lowerApprox_singleton_of_not_mem_singletonSet hy] at hfst
  have hxMem : x ∈ (∅ : Set U) := hfst ▸ mem_singleton x
  exact hxMem

/-- For a reflexive relation `R` with completely distributive `RoughDM R`, `kleeneIrredNeg`
consists precisely of `RoughDM.ofSet R {x}` for `x ∉ singletonSet R` with completely
join-irreducible `UpperApproxSet.ofSet R {x}`. -/
theorem kleeneIrredNeg_roughDM_eq {U : Type*} (R : U → U → Prop) [Std.Refl R]
    (hCD : CompletelyDistribLattice.MinimalAxioms (RoughDM R)) :
    @Order.kleeneIrredNeg (RoughDM R)
        (RoughDM.completeKleeneLatticeOfCompletelyDistrib R hCD) =
      {RoughDM.ofSet R {x} | (x : U)
        (_ : CompleteSupIrred (UpperApproxSet.ofSet R {x}) ∧ x ∉ singletonSet R)} := by
  let _ := RoughDM.completeKleeneLatticeOfCompletelyDistrib R hCD
  have hF : Order.Frame.MinimalAxioms (RoughDM R) := hCD.toCompleteDistribLattice.toFrame
  rw [Order.kleeneIrredNeg_eq_setOf_le_inv hF]
  ext j
  simp only [mem_ofPred_eq]
  constructor
  · rintro ⟨hjIrr, hjLe⟩
    have hjEq : j ⊓ j.dmInv = j := inf_eq_left.mpr hjLe
    have hjFst : j.fst = ⊥ := by
      have hfst : j.fst ⊓ j.dmInv.fst = ⊥ := by
        rw [← RoughDM.fst_inf]
        exact RoughDM.fst_inf_dmInv_of_refl j
      calc
        j.fst = (j ⊓ j.dmInv).fst := congrArg RoughDM.fst hjEq.symm
        _ = j.fst ⊓ j.dmInv.fst := rfl
        _ = ⊥ := hfst
    have hjMem : j ∈ {p : RoughDM R | CompleteSupIrred p} := hjIrr
    rw [setOf_completeSupIrred_roughDM_eq] at hjMem
    rcases hjMem with (⟨x, _, rfl⟩ | ⟨x, hx, rfl⟩)
    · exfalso
      have hcoe := congrArg (fun p : LowerApproxSet R ↦ (p : Set U)) hjFst
      rw [RoughDM.fst_ofSet, LowerApproxSet.coe_ofSet, LowerApproxSet.coe_bot_of_refl] at hcoe
      have hxMem : x ∈ (∅ : Set U) :=
        hcoe ▸ subset_lowerApprox_upperApprox_flip R {x} (mem_singleton x)
      exact hxMem
    · exact ⟨x, hx, rfl⟩
  · rintro ⟨x, ⟨hxIrr, hxNs⟩, rfl⟩
    refine ⟨completeSupIrred_roughDM_ofSet_singleton_of_not_mem_singletonSet hxNs hxIrr, ?_⟩
    rw [RoughDM.inv_completeKleeneLatticeOfCompletelyDistrib, RoughDM.le_iff_coe,
      RoughDM.fst_dmInv, RoughDM.snd_dmInv, RoughDM.fst_ofSet, LowerApproxSet.coe_ofSet,
      lowerApprox_singleton_of_not_mem_singletonSet hxNs]
    exact ⟨empty_subset _, by simp⟩

private lemma inter_upperApprox_singleton_nonempty_iff {U : Type*} (R : U → U → Prop) (a x : U) :
    (lowerApprox R (upperApprox (flip R) {a}) ∩ upperApprox R {x}).Nonempty ↔
      a ∈ relNbh (flip R) x := by
  constructor
  · rintro ⟨b, hbLow, hbUp⟩
    rw [upperApprox_singleton] at hbUp
    rw [mem_lowerApprox, upperApprox_flip_singleton] at hbLow
    have hxb : x ∈ relNbh R b := hbUp
    exact hbLow hxb
  · intro hax
    refine ⟨a, subset_lowerApprox_upperApprox_flip R {a} (mem_singleton a), ?_⟩
    rw [upperApprox_singleton]
    exact hax

/-- If `RoughDM.ofSet R {x}` belongs to `kleeneIrredNeg` and `z ∈ nbhdCore (flip R) x`, then
`deMorganDualIrred (RoughDM.ofSet R {x})` equals `RoughDM.ofSet R (upperApprox (flip R) {z})`,
`z ∉ singletonSet R`, and `UpperApproxSet.ofSet (flip R) {z}` is completely join-irreducible. -/
theorem deMorganDualIrred_ofSet_singleton_eq {U : Type*} {R : U → U → Prop} [Std.Refl R]
    (hCD : CompletelyDistribLattice.MinimalAxioms (RoughDM R)) {x z : U}
    (hx : RoughDM.ofSet R {x} ∈ @Order.kleeneIrredNeg (RoughDM R)
      (RoughDM.completeKleeneLatticeOfCompletelyDistrib R hCD))
    (hz : z ∈ nbhdCore (flip R) x) :
    @Order.deMorganDualIrred (RoughDM R)
        (RoughDM.completeKleeneLatticeOfCompletelyDistrib R hCD).toCompleteDeMorganAlgebra
        (RoughDM.ofSet R {x}) =
      RoughDM.ofSet R (upperApprox (flip R) {z}) ∧
      z ∉ singletonSet R ∧ CompleteSupIrred (UpperApproxSet.ofSet (flip R) {z}) := by
  let _ := RoughDM.completeKleeneLatticeOfCompletelyDistrib R hCD
  have hF : Order.Frame.MinimalAxioms (RoughDM R) := hCD.toCompleteDistribLattice.toFrame
  have hxNeg := hx
  rw [kleeneIrredNeg_roughDM_eq R hCD] at hxNeg
  rcases hxNeg with ⟨x', ⟨_, hx'Ns⟩, hxEq⟩
  have hxNs : x ∉ singletonSet R := not_mem_singletonSet_of_ofSet_singleton_eq hxEq.symm hx'Ns
  have hpIrr : CompleteSupIrred (RoughDM.ofSet R {x}) :=
    (Order.mem_kleeneIrredNeg_iff.mp hx).1
  have hgpPos : Order.deMorganDualIrred (RoughDM.ofSet R {x}) ∈
      Order.kleeneIrredPos (RoughDM R) :=
    (Order.mem_kleeneIrredNeg_iff_deMorganDualIrred_mem_pos hF hpIrr).mp hx
  have hgpIrr : CompleteSupIrred (Order.deMorganDualIrred (RoughDM.ofSet R {x})) :=
    (Order.mem_kleeneIrredPos_iff.mp hgpPos).1
  have hgpMem : Order.deMorganDualIrred (RoughDM.ofSet R {x}) ∈
      {p : RoughDM R | CompleteSupIrred p} := hgpIrr
  rw [setOf_completeSupIrred_roughDM_eq] at hgpMem
  obtain ⟨w, _, hwEq⟩ :
      ∃ w : U, CompleteSupIrred (UpperApproxSet.ofSet (flip R) {w}) ∧
        Order.deMorganDualIrred (RoughDM.ofSet R {x}) =
          RoughDM.ofSet R (upperApprox (flip R) {w}) := by
    rcases hgpMem with ⟨w, hw, hwEq⟩ | ⟨w, hw, hwEq⟩
    · exact ⟨w, hw, hwEq.symm⟩
    · exfalso
      have hwNeg : Order.deMorganDualIrred (RoughDM.ofSet R {x}) ∈
          Order.kleeneIrredNeg (RoughDM R) := by
        rw [kleeneIrredNeg_roughDM_eq R hCD]
        exact ⟨w, hw, hwEq⟩
      exact Set.disjoint_left.mp Order.disjoint_kleeneIrredNeg_pos hwNeg hgpPos
  have hInv : ∀ a : U,
      ¬ RoughDM.ofSet R (upperApprox (flip R) {a}) ≤
          InvolutionLattice.inv (RoughDM.ofSet R {x}) ↔
        a ∈ relNbh (flip R) x := by
    intro a
    rw [RoughDM.inv_completeKleeneLatticeOfCompletelyDistrib R hCD, RoughDM.le_iff_coe,
      RoughDM.fst_dmInv, RoughDM.snd_dmInv, RoughDM.fst_ofSet, LowerApproxSet.coe_ofSet,
      RoughDM.snd_ofSet, UpperApproxSet.coe_ofSet, RoughDM.fst_ofSet, LowerApproxSet.coe_ofSet,
      lowerApprox_singleton_of_not_mem_singletonSet hxNs, compl_empty]
    simp only [subset_univ, and_true, subset_compl_iff_disjoint_right,
      not_disjoint_iff_nonempty_inter]
    exact inter_upperApprox_singleton_nonempty_iff R a x
  have hwMem : w ∈ relNbh (flip R) x := by
    rw [← hInv w, ← hwEq]
    exact Order.deMorganDualIrred_not_le_inv hF hpIrr
  have hzMem : z ∈ relNbh (flip R) x := (mem_nbhdCore.mp hz).1
  have hgpLeZ : Order.deMorganDualIrred (RoughDM.ofSet R {x}) ≤
      RoughDM.ofSet R (upperApprox (flip R) {z}) :=
    (Order.deMorganDualIrred_le_iff hF hpIrr _).mpr ((hInv z).mpr hzMem)
  have hzLeGp : RoughDM.ofSet R (upperApprox (flip R) {z}) ≤
      Order.deMorganDualIrred (RoughDM.ofSet R {x}) := by
    rw [hwEq]
    refine RoughDM.ofSet_mono R ?_
    rw [upperApprox_flip_singleton, upperApprox_flip_singleton]
    exact (mem_nbhdCore_iff_relNbh_flip_subset.mp hz).2 w hwMem
  refine ⟨le_antisymm hgpLeZ hzLeGp, ?_, ?_⟩
  · intro hzs
    have hxz : x ∈ relNbh R z := hzMem
    rw [mem_singletonSet_iff_refl.mp hzs, mem_singleton_iff] at hxz
    exact hxNs (hxz ▸ hzs)
  · have hxz : x ∈ nbhdCore R z := mem_nbhdCore_flip_of_mem_nbhdCore hz
    exact ((completeSupPrime_relNbh_iff_nonempty_nbhdCore R z).mpr ⟨x, hxz⟩).completeSupIrred

/-- For a reflexive relation `R` with completely distributive `RoughDM R`, `kleeneIrredPos`
consists precisely of `RoughDM.ofSet R (upperApprox (flip R) {x})` for `x ∉ singletonSet R`
with completely join-irreducible `UpperApproxSet.ofSet (flip R) {x}`. -/
theorem kleeneIrredPos_roughDM_eq {U : Type*} (R : U → U → Prop) [Std.Refl R]
    (hCD : CompletelyDistribLattice.MinimalAxioms (RoughDM R)) :
    @Order.kleeneIrredPos (RoughDM R)
        (RoughDM.completeKleeneLatticeOfCompletelyDistrib R hCD) =
      {RoughDM.ofSet R (upperApprox (flip R) {x}) | (x : U)
        (_ : CompleteSupIrred (UpperApproxSet.ofSet (flip R) {x}) ∧ x ∉ singletonSet R)} := by
  let _ := RoughDM.completeKleeneLatticeOfCompletelyDistrib R hCD
  have hF : Order.Frame.MinimalAxioms (RoughDM R) := hCD.toCompleteDistribLattice.toFrame
  ext j
  simp only [mem_ofPred_eq]
  constructor
  · intro hjPos
    have hjIrr : CompleteSupIrred j := (Order.mem_kleeneIrredPos_iff.mp hjPos).1
    have hgjIrr : CompleteSupIrred (Order.deMorganDualIrred j) :=
      Order.completeSupIrred_deMorganDualIrred hF hjIrr
    have hggj : Order.deMorganDualIrred (Order.deMorganDualIrred j) = j :=
      Order.deMorganDualIrred_deMorganDualIrred hF hjIrr
    have hgjNeg : Order.deMorganDualIrred j ∈ Order.kleeneIrredNeg (RoughDM R) :=
      (Order.mem_kleeneIrredNeg_iff_deMorganDualIrred_mem_pos hF hgjIrr).mpr
        (by rw [hggj]; exact hjPos)
    have hgjMem := hgjNeg
    rw [kleeneIrredNeg_roughDM_eq R hCD] at hgjMem
    rcases hgjMem with ⟨y, ⟨hyIrr, hyNs⟩, hyEq⟩
    have hyPrime : CompleteSupPrime (UpperApproxSet.ofSet R {y}) :=
      completeSupPrime_upperApproxSet_of_roughDM hCD hyIrr
    obtain ⟨z, hz⟩ := (completeSupPrime_relNbh_flip_iff_nonempty_nbhdCore R y).mp hyPrime
    have hyNeg : RoughDM.ofSet R {y} ∈ Order.kleeneIrredNeg (RoughDM R) := hyEq ▸ hgjNeg
    obtain ⟨hzEq, hzNs, hzIrr⟩ := deMorganDualIrred_ofSet_singleton_eq hCD hyNeg hz
    refine ⟨z, ⟨hzIrr, hzNs⟩, ?_⟩
    calc
      RoughDM.ofSet R (upperApprox (flip R) {z})
          = Order.deMorganDualIrred (RoughDM.ofSet R {y}) := hzEq.symm
      _ = Order.deMorganDualIrred (Order.deMorganDualIrred j) := by rw [hyEq]
      _ = j := hggj
  · rintro ⟨x, ⟨hxIrr, hxNs⟩, rfl⟩
    have hxPrime : CompleteSupPrime (UpperApproxSet.ofSet (flip R) {x}) :=
      completeSupPrime_upperApproxSet_flip_of_roughDM hCD hxIrr
    obtain ⟨y, hy⟩ := (completeSupPrime_relNbh_iff_nonempty_nbhdCore R x).mp hxPrime
    have hxy : x ∈ nbhdCore (flip R) y := mem_nbhdCore_flip_of_mem_nbhdCore hy
    have hyNs : y ∉ singletonSet R := by
      intro hys
      have hsub := relNbh_subset_of_mem_nbhdCore_of_refl hy
      rw [mem_singletonSet_iff_refl.mp hys] at hsub
      have hxyEq : x = y := mem_singleton_iff.mp (hsub (mem_relNbh_self R x))
      exact hxNs (hxyEq ▸ hys)
    have hyIrr : CompleteSupIrred (UpperApproxSet.ofSet R {y}) :=
      ((completeSupPrime_relNbh_flip_iff_nonempty_nbhdCore R y).mpr ⟨x, hxy⟩).completeSupIrred
    have hyNeg : RoughDM.ofSet R {y} ∈ Order.kleeneIrredNeg (RoughDM R) := by
      rw [kleeneIrredNeg_roughDM_eq R hCD]
      exact ⟨y, ⟨hyIrr, hyNs⟩, rfl⟩
    obtain ⟨hgEq, _, _⟩ := deMorganDualIrred_ofSet_singleton_eq hCD hyNeg hxy
    rw [← hgEq]
    exact (Order.mem_kleeneIrredNeg_iff_deMorganDualIrred_mem_pos hF
      (Order.mem_kleeneIrredNeg_iff.mp hyNeg).1).mp hyNeg

/-- For a reflexive relation `R` with completely distributive `RoughDM R`, `kleeneIrredZero`
consists precisely of `RoughDM.ofSet R {x}` for `x ∈ singletonSet R`. -/
theorem kleeneIrredZero_roughDM_eq {U : Type*} (R : U → U → Prop) [Std.Refl R]
    (hCD : CompletelyDistribLattice.MinimalAxioms (RoughDM R)) :
    @Order.kleeneIrredZero (RoughDM R)
        (RoughDM.completeKleeneLatticeOfCompletelyDistrib R hCD) =
      {RoughDM.ofSet R {x} | (x : U) (_ : x ∈ singletonSet R)} := by
  let _ := RoughDM.completeKleeneLatticeOfCompletelyDistrib R hCD
  have hF : Order.Frame.MinimalAxioms (RoughDM R) := hCD.toCompleteDistribLattice.toFrame
  ext j
  simp only [mem_ofPred_eq]
  constructor
  · intro hjZero
    have hjIrr : CompleteSupIrred j := (Order.mem_kleeneIrredZero_iff.mp hjZero).1
    have hjMem : j ∈ {p : RoughDM R | CompleteSupIrred p} := hjIrr
    rw [setOf_completeSupIrred_roughDM_eq] at hjMem
    rcases hjMem with (⟨x, hxIrr, rfl⟩ | ⟨x, hx, rfl⟩)
    · by_cases hxs : x ∈ singletonSet R
      · refine ⟨x, hxs, ?_⟩
        rw [upperApprox_flip_singleton, mem_singletonSet_iff_refl.mp hxs]
      · exfalso
        have hjPos : RoughDM.ofSet R (upperApprox (flip R) {x}) ∈
            Order.kleeneIrredPos (RoughDM R) := by
          rw [kleeneIrredPos_roughDM_eq R hCD]
          exact ⟨x, ⟨hxIrr, hxs⟩, rfl⟩
        exact Set.disjoint_left.mp Order.disjoint_kleeneIrredZero_pos hjZero hjPos
    · exfalso
      have hjNeg : RoughDM.ofSet R {x} ∈ Order.kleeneIrredNeg (RoughDM R) := by
        rw [kleeneIrredNeg_roughDM_eq R hCD]
        exact ⟨x, hx, rfl⟩
      exact Set.disjoint_left.mp Order.disjoint_kleeneIrredNeg_zero hjNeg hjZero
  · rintro ⟨x, hxs, rfl⟩
    have hxIrr : CompleteSupIrred (UpperApproxSet.ofSet R {x}) :=
      completeSupIrred_upperApproxSet_singleton_of_mem_singletonSet hxs
    have hjIrr : CompleteSupIrred (RoughDM.ofSet R {x}) :=
      completeSupIrred_roughDM_ofSet_singleton hxIrr
    rcases Order.mem_kleeneIrredNeg_or_zero_or_pos hF hjIrr with hjNeg | hjZero | hjPos
    · exfalso
      rw [kleeneIrredNeg_roughDM_eq R hCD] at hjNeg
      rcases hjNeg with ⟨y, ⟨_, hyNs⟩, hyEq⟩
      have hfst := congrArg (fun p : RoughDM R ↦ (p.fst : Set U)) hyEq
      rw [RoughDM.fst_ofSet, LowerApproxSet.coe_ofSet, RoughDM.fst_ofSet,
        LowerApproxSet.coe_ofSet, lowerApprox_singleton_of_mem_singletonSet hxs,
        lowerApprox_singleton_of_not_mem_singletonSet hyNs] at hfst
      have hxMem : x ∈ (∅ : Set U) := hfst ▸ mem_singleton x
      exact hxMem
    · exact hjZero
    · exfalso
      rw [kleeneIrredPos_roughDM_eq R hCD] at hjPos
      rcases hjPos with ⟨y, ⟨_, hyNs⟩, hyEq⟩
      have hfst := congrArg (fun p : RoughDM R ↦ (p.fst : Set U)) hyEq
      rw [RoughDM.fst_ofSet, LowerApproxSet.coe_ofSet, RoughDM.fst_ofSet,
        LowerApproxSet.coe_ofSet, lowerApprox_singleton_of_mem_singletonSet hxs] at hfst
      have hyMem : y ∈ ({x} : Set U) :=
        hfst ▸ subset_lowerApprox_upperApprox_flip R {y} (mem_singleton y)
      rw [mem_singleton_iff] at hyMem
      exact hyNs (hyMem ▸ hxs)

end PartitionOfJ

section Characterization

/-- For `x, y ∉ singletonSet R` with completely join-irreducible singleton upper approximations in
a completely distributive `RoughDM R`, there exists `u : U` with `{x}^\UP, {y}^\UP ≤ {u}^\UP`
if and only if `p, q ≤ g p, g q`, where `p = RoughDM.ofSet R {x}` and `q = RoughDM.ofSet R {y}`.
-/
theorem exists_upperApprox_singleton_superset_iff_le_deMorganDualIrred {U : Type*}
    {R : U → U → Prop} [Std.Refl R] (hCD : CompletelyDistribLattice.MinimalAxioms (RoughDM R))
    {x y : U} (hx_irr : CompleteSupIrred (UpperApproxSet.ofSet R {x}))
    (hy_irr : CompleteSupIrred (UpperApproxSet.ofSet R {y}))
    (hx_ns : x ∉ singletonSet R) (hy_ns : y ∉ singletonSet R) :
    (∃ u : U, UpperApproxSet.ofSet R {x} ≤ UpperApproxSet.ofSet R {u} ∧
        UpperApproxSet.ofSet R {y} ≤ UpperApproxSet.ofSet R {u}) ↔
      let _ := (RoughDM.completeKleeneLatticeOfCompletelyDistrib R hCD).toCompleteDeMorganAlgebra
      RoughDM.ofSet R {x} ≤ Order.deMorganDualIrred (RoughDM.ofSet R {x}) ∧
        RoughDM.ofSet R {x} ≤ Order.deMorganDualIrred (RoughDM.ofSet R {y}) ∧
        RoughDM.ofSet R {y} ≤ Order.deMorganDualIrred (RoughDM.ofSet R {x}) ∧
        RoughDM.ofSet R {y} ≤ Order.deMorganDualIrred (RoughDM.ofSet R {y}) := by
  let _ := RoughDM.completeKleeneLatticeOfCompletelyDistrib R hCD
  let p := RoughDM.ofSet R {x}
  let q := RoughDM.ofSet R {y}
  have hpNeg : p ∈ Order.kleeneIrredNeg (RoughDM R) := by
    rw [kleeneIrredNeg_roughDM_eq R hCD]
    exact ⟨x, ⟨hx_irr, hx_ns⟩, rfl⟩
  have hqNeg : q ∈ Order.kleeneIrredNeg (RoughDM R) := by
    rw [kleeneIrredNeg_roughDM_eq R hCD]
    exact ⟨y, ⟨hy_irr, hy_ns⟩, rfl⟩
  have hxPrime : CompleteSupPrime (UpperApproxSet.ofSet R {x}) :=
    completeSupPrime_upperApproxSet_of_roughDM hCD hx_irr
  have hyPrime : CompleteSupPrime (UpperApproxSet.ofSet R {y}) :=
    completeSupPrime_upperApproxSet_of_roughDM hCD hy_irr
  obtain ⟨vx, hvx⟩ := (completeSupPrime_relNbh_flip_iff_nonempty_nbhdCore R x).mp hxPrime
  obtain ⟨vy, hvy⟩ := (completeSupPrime_relNbh_flip_iff_nonempty_nbhdCore R y).mp hyPrime
  obtain ⟨hgpx, _, _⟩ := deMorganDualIrred_ofSet_singleton_eq hCD hpNeg hvx
  obtain ⟨hgqy, _, _⟩ := deMorganDualIrred_ofSet_singleton_eq hCD hqNeg hvy
  constructor
  · rintro ⟨u, hxu, hyu⟩
    have hpGp : p ≤ Order.deMorganDualIrred p := (Order.mem_kleeneIrredNeg_iff.mp hpNeg).2.le
    have hqGq : q ≤ Order.deMorganDualIrred q := (Order.mem_kleeneIrredNeg_iff.mp hqNeg).2.le
    have hleOf : ∀ ⦃a b : U⦄, a ∉ singletonSet R →
        UpperApproxSet.ofSet R {a} ≤ UpperApproxSet.ofSet R {u} →
        UpperApproxSet.ofSet R {b} ≤ UpperApproxSet.ofSet R {u} →
        ∀ ⦃v : U⦄, v ∈ nbhdCore (flip R) b →
        RoughDM.ofSet R {a} ≤ RoughDM.ofSet R (upperApprox (flip R) {v}) := by
      intro a b haNs hau hbu v hv
      have hvu : v ∈ relNbh (flip R) u := by
        have hvb : v ∈ relNbh (flip R) b := (mem_nbhdCore.mp hv).1
        have hsub : relNbh (flip R) b ⊆ relNbh (flip R) u := by
          simpa [UpperApproxSet.le_iff_subset, upperApprox_singleton] using hbu
        exact hsub hvb
      have huv : ({u} : Set U) ⊆ upperApprox (flip R) {v} := by
        rw [upperApprox_flip_singleton, singleton_subset_iff]
        exact hvu
      simp only [RoughDM.le_iff, RoughDM.fst_ofSet, RoughDM.snd_ofSet]
      refine ⟨?_, hau.trans ?_⟩
      · rw [LowerApproxSet.le_iff_subset, LowerApproxSet.coe_ofSet,
          lowerApprox_singleton_of_not_mem_singletonSet haNs]
        exact empty_subset _
      · rw [UpperApproxSet.le_iff_subset, UpperApproxSet.coe_ofSet, UpperApproxSet.coe_ofSet]
        exact upperApprox_mono R huv
    refine ⟨hpGp, ?_, ?_, hqGq⟩
    · rw [hgqy]; exact hleOf hx_ns hxu hyu hvy
    · rw [hgpx]; exact hleOf hy_ns hyu hxu hvx
  · rintro ⟨_, _, hqGp, _⟩
    rw [hgpx] at hqGp
    have hSnd : UpperApproxSet.ofSet R {y} ≤
        UpperApproxSet.ofSet R (upperApprox (flip R) {vx}) := hqGp.2
    conv_rhs at hSnd => rw [UpperApproxSet.ofSet_eq_biSup]
    have hBiSup : (⨆ u ∈ upperApprox (flip R) {vx}, UpperApproxSet.ofSet R {u}) =
        sSup ((fun u ↦ UpperApproxSet.ofSet R {u}) '' upperApprox (flip R) {vx}) := by
      rw [sSup_image]
    rw [hBiSup] at hSnd
    obtain ⟨B, ⟨u, hu, rfl⟩, hyu⟩ := hyPrime _ hSnd
    rw [upperApprox_flip_singleton] at hu
    refine ⟨u, ?_, hyu⟩
    rw [UpperApproxSet.le_iff_subset, UpperApproxSet.coe_ofSet, UpperApproxSet.coe_ofSet,
      upperApprox_singleton, upperApprox_singleton]
    exact (mem_nbhdCore.mp hvx).2 u hu

/-- For a reflexive relation `R` such that `RoughDM R` is completely distributive and spatial,
`RoughDM R` satisfies `QuasiNelsonAlgebra.IsNelson` if and only if for all `x, y ∉ singletonSet R`
with completely join-irreducible `UpperApproxSet.ofSet R {x}` and `UpperApproxSet.ofSet R {y}`
below some `UpperApproxSet.ofSet R {u}`, there exists `z : U` with completely join-irreducible
`UpperApproxSet.ofSet R {z}` above both. -/
theorem isNelson_roughDM_iff {U : Type*} (R : U → U → Prop) [Std.Refl R]
    (hCD : CompletelyDistribLattice.MinimalAxioms (RoughDM R)) [Order.IsSupSpatial (RoughDM R)] :
    @QuasiNelsonAlgebra.IsNelson (RoughDM R)
        (RoughDM.quasiNelsonAlgebraOfCompletelyDistrib R hCD) ↔
      ∀ ⦃x y u : U⦄, x ∉ singletonSet R → y ∉ singletonSet R →
        CompleteSupIrred (UpperApproxSet.ofSet R {x}) →
        CompleteSupIrred (UpperApproxSet.ofSet R {y}) →
        UpperApproxSet.ofSet R {x} ≤ UpperApproxSet.ofSet R {u} →
        UpperApproxSet.ofSet R {y} ≤ UpperApproxSet.ofSet R {u} →
        ∃ z : U, CompleteSupIrred (UpperApproxSet.ofSet R {z}) ∧
          UpperApproxSet.ofSet R {x} ≤ UpperApproxSet.ofSet R {z} ∧
          UpperApproxSet.ofSet R {y} ≤ UpperApproxSet.ofSet R {z} := by
  let _ := RoughDM.completeKleeneLatticeOfCompletelyDistrib R hCD
  have hF : Order.Frame.MinimalAxioms (RoughDM R) := hCD.toCompleteDistribLattice.toFrame
  change @QuasiNelsonAlgebra.IsNelson (RoughDM R)
      (@QuasiNelsonAlgebra.ofCompletelyDistrib (RoughDM R)
        (RoughDM.completeKleeneLatticeOfCompletelyDistrib R hCD) hCD) ↔ _
  rw [QuasiNelsonAlgebra.isNelson_ofCompletelyDistrib_iff_hasKleeneInterpolation hCD,
    Order.hasKleeneInterpolation_iff]
  constructor
  · intro hInterp x y u hxNs hyNs hxIrr hyIrr hxu hyu
    let p := RoughDM.ofSet R {x}
    let q := RoughDM.ofSet R {y}
    have hpIrr : CompleteSupIrred p :=
      completeSupIrred_roughDM_ofSet_singleton_of_not_mem_singletonSet hxNs hxIrr
    have hqIrr : CompleteSupIrred q :=
      completeSupIrred_roughDM_ofSet_singleton_of_not_mem_singletonSet hyNs hyIrr
    obtain ⟨hpp, hpq, hqp, hqq⟩ :=
      (exists_upperApprox_singleton_superset_iff_le_deMorganDualIrred
        hCD hxIrr hyIrr hxNs hyNs).mp ⟨u, hxu, hyu⟩
    obtain ⟨k, hkIrr, hpk, hqk, hkgp, hkgq⟩ := hInterp hpIrr hqIrr hpp hpq hqp hqq
    have hpgk : p ≤ Order.deMorganDualIrred k := by
      have hanti := Order.deMorganDualIrred_anti (L := RoughDM R) hkgp
      rwa [Order.deMorganDualIrred_deMorganDualIrred hF hpIrr] at hanti
    have hqgk : q ≤ Order.deMorganDualIrred k := by
      have hanti := Order.deMorganDualIrred_anti (L := RoughDM R) hkgq
      rwa [Order.deMorganDualIrred_deMorganDualIrred hF hqIrr] at hanti
    rcases Order.mem_kleeneIrredNeg_or_zero_or_pos hF hkIrr with hkNeg | hkZero | hkPos
    · rw [kleeneIrredNeg_roughDM_eq R hCD] at hkNeg
      rcases hkNeg with ⟨z, ⟨hzIrr, _⟩, rfl⟩
      exact ⟨z, hzIrr, hpk.2, hqk.2⟩
    · rw [kleeneIrredZero_roughDM_eq R hCD] at hkZero
      rcases hkZero with ⟨z, hzs, rfl⟩
      exact ⟨z, completeSupIrred_upperApproxSet_singleton_of_mem_singletonSet hzs, hpk.2, hqk.2⟩
    · have hgkIrr : CompleteSupIrred (Order.deMorganDualIrred k) :=
        Order.completeSupIrred_deMorganDualIrred hF hkIrr
      have hgkNeg : Order.deMorganDualIrred k ∈ Order.kleeneIrredNeg (RoughDM R) :=
        (Order.mem_kleeneIrredNeg_iff_deMorganDualIrred_mem_pos hF hgkIrr).mpr
          (by rwa [Order.deMorganDualIrred_deMorganDualIrred hF hkIrr])
      rw [kleeneIrredNeg_roughDM_eq R hCD] at hgkNeg
      rcases hgkNeg with ⟨z, ⟨hzIrr, _⟩, hzEq⟩
      rw [← hzEq] at hpgk hqgk
      exact ⟨z, hzIrr, hpgk.2, hqgk.2⟩
  · intro hCond p q hpIrr hqIrr hpp hpq hqp hqq
    by_cases hpeq : p = Order.deMorganDualIrred p
    · refine ⟨p, hpIrr, le_rfl, ?_, hpp, hpq⟩
      rwa [← hpeq] at hqp
    · by_cases hqeq : q = Order.deMorganDualIrred q
      · refine ⟨q, hqIrr, ?_, le_rfl, hqp, hqq⟩
        rwa [← hqeq] at hpq
      · have hpNeg : p ∈ Order.kleeneIrredNeg (RoughDM R) := ⟨hpIrr, lt_of_le_of_ne hpp hpeq⟩
        have hqNeg : q ∈ Order.kleeneIrredNeg (RoughDM R) := ⟨hqIrr, lt_of_le_of_ne hqq hqeq⟩
        rw [kleeneIrredNeg_roughDM_eq R hCD] at hpNeg hqNeg
        rcases hpNeg with ⟨x, ⟨hxIrr, hxNs⟩, rfl⟩
        rcases hqNeg with ⟨y, ⟨hyIrr, hyNs⟩, rfl⟩
        obtain ⟨u, hxu, hyu⟩ :=
          (exists_upperApprox_singleton_superset_iff_le_deMorganDualIrred
            hCD hxIrr hyIrr hxNs hyNs).mpr ⟨hpp, hpq, hqp, hqq⟩
        obtain ⟨z, hzIrr, hxz, hyz⟩ := hCond hxNs hyNs hxIrr hyIrr hxu hyu
        let k := RoughDM.ofSet R {z}
        have hkIrr : CompleteSupIrred k := completeSupIrred_roughDM_ofSet_singleton hzIrr
        have hxk : RoughDM.ofSet R {x} ≤ k := by
          rw [RoughDM.le_iff, RoughDM.fst_ofSet, LowerApproxSet.le_iff_subset,
            LowerApproxSet.coe_ofSet, lowerApprox_singleton_of_not_mem_singletonSet hxNs]
          exact ⟨empty_subset _, hxz⟩
        have hyk : RoughDM.ofSet R {y} ≤ k := by
          rw [RoughDM.le_iff, RoughDM.fst_ofSet, LowerApproxSet.le_iff_subset,
            LowerApproxSet.coe_ofSet, lowerApprox_singleton_of_not_mem_singletonSet hyNs]
          exact ⟨empty_subset _, hyz⟩
        have hkLeGk : k ≤ Order.deMorganDualIrred k := by
          by_cases hzs : z ∈ singletonSet R
          · have hkZero : k ∈ Order.kleeneIrredZero (RoughDM R) := by
              rw [kleeneIrredZero_roughDM_eq R hCD]
              exact ⟨z, hzs, rfl⟩
            exact (Order.mem_kleeneIrredZero_iff.mp hkZero).2.le
          · have hkNeg : k ∈ Order.kleeneIrredNeg (RoughDM R) := by
              rw [kleeneIrredNeg_roughDM_eq R hCD]
              exact ⟨z, ⟨hzIrr, hzs⟩, rfl⟩
            exact (Order.mem_kleeneIrredNeg_iff.mp hkNeg).2.le
        exact ⟨k, hkIrr, hxk, hyk, hkLeGk.trans (Order.deMorganDualIrred_anti hxk),
          hkLeGk.trans (Order.deMorganDualIrred_anti hyk)⟩

/-- `RoughDM R` satisfies `QuasiNelsonAlgebra.IsNelson` (with respect to its canonical
quasi-Nelson structure) if and only if it admits a `WeakImpNelsonAlgebra` structure extending the
same `KleeneLattice`. -/
theorem isNelson_roughDM_iff_exists_nelsonAlgebra {U : Type*} (R : U → U → Prop) [Std.Refl R]
    (hCD : CompletelyDistribLattice.MinimalAxioms (RoughDM R)) :
    @QuasiNelsonAlgebra.IsNelson (RoughDM R)
        (RoughDM.quasiNelsonAlgebraOfCompletelyDistrib R hCD) ↔
      ∃ N : WeakImpNelsonAlgebra (RoughDM R),
        N.toKleeneLattice =
          (RoughDM.completeKleeneLatticeOfCompletelyDistrib R hCD).toKleeneLattice := by
  constructor
  · intro hN
    let _ := RoughDM.quasiNelsonAlgebraOfCompletelyDistrib R hCD
    exact ⟨QuasiNelsonAlgebra.toWeakImpNelsonAlgebra hN, rfl⟩
  · rintro ⟨N, hK⟩
    let Q := RoughDM.quasiNelsonAlgebraOfCompletelyDistrib R hCD
    have hKQ : N.toQuasiNelsonAlgebra.toKleeneLattice = Q.toKleeneLattice := hK
    have hwimp : ∀ a b : RoughDM R,
        @QuasiNelsonAlgebra.wimp (RoughDM R) N.toQuasiNelsonAlgebra a b =
          @QuasiNelsonAlgebra.wimp (RoughDM R) Q a b :=
      QuasiNelsonAlgebra.wimp_unique N.toQuasiNelsonAlgebra Q hKQ
    have hmin : ∀ x y : RoughDM R,
        @Min.min (RoughDM R) N.toMin x y = @Min.min (RoughDM R) Q.toMin x y := fun x y ↦
      congrArg (fun K : KleeneLattice (RoughDM R) ↦ @Min.min (RoughDM R) K.toMin x y) hKQ
    intro a b c
    have hN := N.wimp_inf_eq a b c
    change @QuasiNelsonAlgebra.wimp (RoughDM R) N.toQuasiNelsonAlgebra
        (@Min.min (RoughDM R) N.toMin a b) c =
      @QuasiNelsonAlgebra.wimp (RoughDM R) N.toQuasiNelsonAlgebra a
        (@QuasiNelsonAlgebra.wimp (RoughDM R) N.toQuasiNelsonAlgebra b c) at hN
    rwa [hwimp, hwimp, hwimp, hmin] at hN

end Characterization

section ExamplesAndCorollaries

private lemma fin3_cases {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (x : Fin 3) :
    P x := by
  match x with
  | ⟨0, _⟩ => exact h0
  | ⟨1, _⟩ => exact h1
  | ⟨2, _⟩ => exact h2

private lemma fin4_cases {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (x : Fin 4) : P x := by
  match x with
  | ⟨0, _⟩ => exact h0
  | ⟨1, _⟩ => exact h1
  | ⟨2, _⟩ => exact h2
  | ⟨3, _⟩ => exact h3

private lemma joinRSRel_iff (x y : Fin 3) :
    joinRSRel x y ↔ (x = 0) ∨ (x = 1 ∧ y = 1) ∨ (x = 2 ∧ (y = 0 ∨ y = 2)) :=
  by rw [joinRSRel_def]

private lemma relNbh_joinRSRel_zero : relNbh joinRSRel 0 = univ := by
  ext y; simp [mem_relNbh, joinRSRel_iff]

private lemma relNbh_joinRSRel_one : relNbh joinRSRel 1 = {1} := by
  ext y; simp [mem_relNbh, joinRSRel_iff]

private lemma relNbh_joinRSRel_two : relNbh joinRSRel 2 = {0, 2} := by
  ext y; simp [mem_relNbh, joinRSRel_iff]

private lemma relNbh_flip_joinRSRel_zero : relNbh (flip joinRSRel) 0 = {0, 2} := by
  ext y; simp only [mem_relNbh, flip, joinRSRel_iff, mem_insert_iff, mem_singleton_iff]
  revert y; refine fin3_cases ?_ ?_ ?_ <;> decide

private lemma relNbh_flip_joinRSRel_one : relNbh (flip joinRSRel) 1 = {0, 1} := by
  ext y; simp only [mem_relNbh, flip, joinRSRel_iff, mem_insert_iff, mem_singleton_iff]
  revert y; refine fin3_cases ?_ ?_ ?_ <;> decide

private lemma relNbh_flip_joinRSRel_two : relNbh (flip joinRSRel) 2 = {0, 2} := by
  ext y; simp only [mem_relNbh, flip, joinRSRel_iff, mem_insert_iff, mem_singleton_iff]
  revert y; refine fin3_cases ?_ ?_ ?_ <;> decide

private lemma joinRSRel_nbhdCore_one : (1 : Fin 3) ∈ nbhdCore joinRSRel 1 := by
  refine mem_nbhdCore.mpr ⟨by rw [relNbh_joinRSRel_one]; rfl, fun y hy ↦ ?_⟩
  revert y hy
  refine fin3_cases ?_ ?_ ?_
  · rw [relNbh_joinRSRel_zero, relNbh_joinRSRel_one]; exact fun _ _ _ ↦ trivial
  · intro _; exact Subset.rfl
  · rw [relNbh_joinRSRel_two]; intro h; simp at h

private lemma joinRSRel_nbhdCore_two : (2 : Fin 3) ∈ nbhdCore joinRSRel 2 := by
  refine mem_nbhdCore.mpr ⟨by rw [relNbh_joinRSRel_two]; exact Or.inr rfl, fun y hy ↦ ?_⟩
  revert y hy
  refine fin3_cases ?_ ?_ ?_
  · rw [relNbh_joinRSRel_zero]; exact fun _ _ _ ↦ trivial
  · rw [relNbh_joinRSRel_one]; intro h; simp at h
  · intro _; exact Subset.rfl

private lemma joinRSRel_nbhdCore_flip_one : (1 : Fin 3) ∈ nbhdCore (flip joinRSRel) 1 := by
  refine mem_nbhdCore.mpr ⟨by rw [relNbh_flip_joinRSRel_one]; exact Or.inr rfl, fun y hy ↦ ?_⟩
  revert y hy
  refine fin3_cases ?_ ?_ ?_
  · rw [relNbh_flip_joinRSRel_zero]; intro h; simp at h
  · intro _; exact Subset.rfl
  · rw [relNbh_flip_joinRSRel_two]; intro h; simp at h

private lemma joinRSRel_nbhdCore_flip_two : (2 : Fin 3) ∈ nbhdCore (flip joinRSRel) 2 := by
  refine mem_nbhdCore.mpr ⟨by rw [relNbh_flip_joinRSRel_two]; exact Or.inr rfl, fun y hy ↦ ?_⟩
  revert y hy
  refine fin3_cases ?_ ?_ ?_
  · intro _; rw [relNbh_flip_joinRSRel_zero, relNbh_flip_joinRSRel_two]
  · rw [relNbh_flip_joinRSRel_one]; intro h; simp at h
  · intro _; exact Subset.rfl

private lemma joinRSRel_spatial_and_distrib :
    Order.IsSupSpatial (RoughDM joinRSRel) ∧
      Nonempty (CompletelyDistribLattice.MinimalAxioms (RoughDM joinRSRel)) := by
  rw [isSupSpatial_and_completelyDistrib_roughDM_iff]
  refine ⟨fin3_cases ?_ ?_ ?_, fin3_cases ?_ ?_ ?_⟩
  · refine subset_antisymm ?_ (iUnion₂_subset fun _ hy ↦ hy.1)
    rw [relNbh_joinRSRel_zero]
    intro z _
    rcases fin3_cases (P := fun w : Fin 3 ↦ w = 0 ∨ w = 1 ∨ w = 2)
      (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) z with rfl | rfl | rfl
    · refine mem_iUnion₂.mpr ⟨2, ⟨subset_univ _, ⟨2, joinRSRel_nbhdCore_two⟩⟩, ?_⟩
      rw [relNbh_joinRSRel_two]; exact Or.inl rfl
    · refine mem_iUnion₂.mpr ⟨1, ⟨subset_univ _, ⟨1, joinRSRel_nbhdCore_one⟩⟩, ?_⟩
      rw [relNbh_joinRSRel_one]; rfl
    · refine mem_iUnion₂.mpr ⟨2, ⟨subset_univ _, ⟨2, joinRSRel_nbhdCore_two⟩⟩, ?_⟩
      rw [relNbh_joinRSRel_two]; exact Or.inr rfl
  · refine subset_antisymm ?_ (iUnion₂_subset fun _ hy ↦ hy.1)
    exact fun _ hz ↦ mem_iUnion₂.mpr ⟨1, ⟨Subset.rfl, ⟨1, joinRSRel_nbhdCore_one⟩⟩, hz⟩
  · refine subset_antisymm ?_ (iUnion₂_subset fun _ hy ↦ hy.1)
    exact fun _ hz ↦ mem_iUnion₂.mpr ⟨2, ⟨Subset.rfl, ⟨2, joinRSRel_nbhdCore_two⟩⟩, hz⟩
  · refine subset_antisymm ?_ (iUnion₂_subset fun _ hy ↦ hy.1)
    have hcore0 : (2 : Fin 3) ∈ nbhdCore (flip joinRSRel) 0 := by
      have hEq : relNbh (flip joinRSRel) 0 = relNbh (flip joinRSRel) 2 :=
        relNbh_flip_joinRSRel_zero.trans relNbh_flip_joinRSRel_two.symm
      rw [nbhdCore_eq_of_relNbh_eq hEq]
      exact joinRSRel_nbhdCore_flip_two
    exact fun _ hz ↦ mem_iUnion₂.mpr ⟨0, ⟨Subset.rfl, ⟨2, hcore0⟩⟩, hz⟩
  · refine subset_antisymm ?_ (iUnion₂_subset fun _ hy ↦ hy.1)
    exact fun _ hz ↦ mem_iUnion₂.mpr ⟨1, ⟨Subset.rfl, ⟨1, joinRSRel_nbhdCore_flip_one⟩⟩, hz⟩
  · refine subset_antisymm ?_ (iUnion₂_subset fun _ hy ↦ hy.1)
    exact fun _ hz ↦ mem_iUnion₂.mpr ⟨2, ⟨Subset.rfl, ⟨2, joinRSRel_nbhdCore_flip_two⟩⟩, hz⟩

/-- `RoughDM joinRSRel` is join-irreducibly spatial. -/
theorem joinRSRel_isSupSpatial : Order.IsSupSpatial (RoughDM joinRSRel) :=
  joinRSRel_spatial_and_distrib.1

/-- `RoughDM joinRSRel` is completely distributive. -/
theorem joinRSRel_completelyDistrib :
    CompletelyDistribLattice.MinimalAxioms (RoughDM joinRSRel) :=
  Classical.choice joinRSRel_spatial_and_distrib.2

/-- `RoughDM joinRSRel` satisfies `QuasiNelsonAlgebra.IsNelson`. -/
theorem joinRSRel_isNelson :
    @QuasiNelsonAlgebra.IsNelson (RoughDM joinRSRel)
      (RoughDM.quasiNelsonAlgebraOfCompletelyDistrib joinRSRel joinRSRel_completelyDistrib) := by
  let _ := joinRSRel_isSupSpatial
  rw [isNelson_roughDM_iff]
  intro x y u hxNs hyNs _ _ _ _
  have hirr0 : CompleteSupIrred (UpperApproxSet.ofSet joinRSRel {0}) := by
    have hmem : UpperApproxSet.ofSet joinRSRel {0} ∈
        {B : UpperApproxSet joinRSRel | CompleteSupIrred B} := by
      rw [setOf_completeSupIrred_upperApproxSet_joinRSRel]
      exact Or.inr rfl
    exact hmem
  have hle : ∀ ⦃w : Fin 3⦄, w ∉ singletonSet joinRSRel →
      UpperApproxSet.ofSet joinRSRel {w} ≤ UpperApproxSet.ofSet joinRSRel {0} := by
    intro w hwNs
    revert w hwNs
    refine fin3_cases (fun _ ↦ le_rfl) ?_ ?_
    · intro h1
      exfalso
      apply h1
      rw [singletonSet_joinRSRel]
      rfl
    · intro _
      rw [UpperApproxSet.le_iff_subset, UpperApproxSet.coe_ofSet, UpperApproxSet.coe_ofSet,
        upperApprox_joinRSRel_singletons.1, upperApprox_joinRSRel_singletons.2.2]
  exact ⟨0, hirr0, hle hxNs, hle hyNs⟩

/-- `RoughDM joinRSRel` forms a `WeakImpNelsonAlgebra`. -/
@[instance_reducible]
noncomputable def joinRSRelNelsonAlgebra : WeakImpNelsonAlgebra (RoughDM joinRSRel) :=
  let _ := RoughDM.quasiNelsonAlgebraOfCompletelyDistrib joinRSRel joinRSRel_completelyDistrib
  QuasiNelsonAlgebra.toWeakImpNelsonAlgebra joinRSRel_isNelson

/-- `RoughDM complDistrRel` is join-irreducibly spatial. -/
theorem complDistrRel_isSupSpatial : Order.IsSupSpatial (RoughDM complDistrRel) := by
  have h := complDistrRel_isSupSpatial_and_completelyDistrib
  exact (isSupSpatial_roughDM_iff complDistrRel).mpr ⟨h.2.1, h.1.1⟩

/-- `RoughDM complDistrRel` is completely distributive. -/
theorem complDistrRel_completelyDistrib :
    CompletelyDistribLattice.MinimalAxioms (RoughDM complDistrRel) :=
  Classical.choice
    ((roughDM_completelyDistrib_iff_upperApproxSet complDistrRel).mpr
      complDistrRel_isSupSpatial_and_completelyDistrib.2.2)

private lemma relNbh_complDistrRel_0 : relNbh complDistrRel 0 = ({0, 1} : Set (Fin 4)) := by
  ext y; simp [mem_relNbh, complDistrRel_iff]

private lemma relNbh_complDistrRel_1 : relNbh complDistrRel 1 = ({0, 1, 2} : Set (Fin 4)) := by
  ext y; simp [mem_relNbh, complDistrRel_iff]

private lemma relNbh_complDistrRel_2 : relNbh complDistrRel 2 = ({2} : Set (Fin 4)) := by
  ext y; simp [mem_relNbh, complDistrRel_iff]

private lemma relNbh_complDistrRel_3 : relNbh complDistrRel 3 = ({0, 2, 3} : Set (Fin 4)) := by
  ext y; simp [mem_relNbh, complDistrRel_iff]

private lemma relNbh_flip_complDistrRel_0 :
    relNbh (flip complDistrRel) 0 = ({0, 1, 3} : Set (Fin 4)) := by
  ext y; revert y
  refine fin4_cases ?_ ?_ ?_ ?_ <;> simp [mem_relNbh, flip, complDistrRel_iff]

private lemma relNbh_flip_complDistrRel_1 :
    relNbh (flip complDistrRel) 1 = ({0, 1} : Set (Fin 4)) := by
  ext y; revert y
  refine fin4_cases ?_ ?_ ?_ ?_ <;> simp [mem_relNbh, flip, complDistrRel_iff]

private lemma relNbh_flip_complDistrRel_2 :
    relNbh (flip complDistrRel) 2 = ({1, 2, 3} : Set (Fin 4)) := by
  ext y; revert y
  refine fin4_cases ?_ ?_ ?_ ?_ <;> simp [mem_relNbh, flip, complDistrRel_iff]

private lemma relNbh_flip_complDistrRel_3 :
    relNbh (flip complDistrRel) 3 = ({3} : Set (Fin 4)) := by
  ext y; revert y
  refine fin4_cases ?_ ?_ ?_ ?_ <;> simp [mem_relNbh, flip, complDistrRel_iff]

private lemma mem_lowerApprox_complDistrRel (X : Set (Fin 4)) (x : Fin 4) :
    x ∈ lowerApprox complDistrRel X ↔
      (x = 0 → (0 : Fin 4) ∈ X ∧ (1 : Fin 4) ∈ X) ∧
      (x = 1 → (0 : Fin 4) ∈ X ∧ (1 : Fin 4) ∈ X ∧ (2 : Fin 4) ∈ X) ∧
      (x = 2 → (2 : Fin 4) ∈ X) ∧
      (x = 3 → (0 : Fin 4) ∈ X ∧ (2 : Fin 4) ∈ X ∧ (3 : Fin 4) ∈ X) := by
  rw [mem_lowerApprox]
  revert x
  refine fin4_cases ?_ ?_ ?_ ?_
  · rw [relNbh_complDistrRel_0]; simp [subset_def]
  · rw [relNbh_complDistrRel_1]; simp [subset_def]
  · rw [relNbh_complDistrRel_2]; simp [subset_def]
  · rw [relNbh_complDistrRel_3]; simp [subset_def]

private lemma mem_upperApprox_complDistrRel (X : Set (Fin 4)) (y : Fin 4) :
    y ∈ upperApprox complDistrRel X ↔
      (y = 0 → (0 : Fin 4) ∈ X ∨ (1 : Fin 4) ∈ X) ∧
      (y = 1 → (0 : Fin 4) ∈ X ∨ (1 : Fin 4) ∈ X ∨ (2 : Fin 4) ∈ X) ∧
      (y = 2 → (2 : Fin 4) ∈ X) ∧
      (y = 3 → (0 : Fin 4) ∈ X ∨ (2 : Fin 4) ∈ X ∨ (3 : Fin 4) ∈ X) := by
  rw [mem_upperApprox, Set.Nonempty]
  revert y
  refine fin4_cases ?_ ?_ ?_ ?_ <;> simp [mem_relNbh, complDistrRel_iff]

private lemma complDistrRel_ofSet_coords {X A B : Set (Fin 4)}
    (hA : ∀ x : Fin 4,
      ((x = 0 → (0 : Fin 4) ∈ X ∧ (1 : Fin 4) ∈ X) ∧
        (x = 1 → (0 : Fin 4) ∈ X ∧ (1 : Fin 4) ∈ X ∧ (2 : Fin 4) ∈ X) ∧
        (x = 2 → (2 : Fin 4) ∈ X) ∧
        (x = 3 → (0 : Fin 4) ∈ X ∧ (2 : Fin 4) ∈ X ∧ (3 : Fin 4) ∈ X)) ↔ x ∈ A)
    (hB : ∀ y : Fin 4,
      ((y = 0 → (0 : Fin 4) ∈ X ∨ (1 : Fin 4) ∈ X) ∧
        (y = 1 → (0 : Fin 4) ∈ X ∨ (1 : Fin 4) ∈ X ∨ (2 : Fin 4) ∈ X) ∧
        (y = 2 → (2 : Fin 4) ∈ X) ∧
        (y = 3 → (0 : Fin 4) ∈ X ∨ (2 : Fin 4) ∈ X ∨ (3 : Fin 4) ∈ X)) ↔ y ∈ B) :
    (((RoughDM.ofSet complDistrRel X).fst : Set (Fin 4)),
      ((RoughDM.ofSet complDistrRel X).snd : Set (Fin 4))) = (A, B) :=
  Prod.ext
    (Set.ext fun x ↦ (mem_lowerApprox_complDistrRel X x).trans (hA x))
    (Set.ext fun y ↦ (mem_upperApprox_complDistrRel X y).trans (hB y))

private lemma singletonSet_complDistrRel : singletonSet complDistrRel = {2} := by
  let _ := complDistrRel_refl
  ext x
  rw [mem_singletonSet_iff_refl]
  revert x
  refine fin4_cases ?_ ?_ ?_ ?_
  · rw [relNbh_complDistrRel_0]
    exact iff_of_false
      (fun h ↦ by have h1 : (1 : Fin 4) ∈ ({0} : Set (Fin 4)) := h ▸ Or.inr rfl; simp at h1)
      (by decide)
  · rw [relNbh_complDistrRel_1]
    exact iff_of_false
      (fun h ↦ by have h0 : (0 : Fin 4) ∈ ({1} : Set (Fin 4)) := h ▸ Or.inl rfl; simp at h0)
      (by decide)
  · rw [relNbh_complDistrRel_2]; exact iff_of_true rfl rfl
  · rw [relNbh_complDistrRel_3]
    exact iff_of_false
      (fun h ↦ by have h0 : (0 : Fin 4) ∈ ({3} : Set (Fin 4)) := h ▸ Or.inl rfl; simp at h0)
      (by decide)

private lemma complDistrRel_coords_3 :
    (((RoughDM.ofSet complDistrRel {3}).fst : Set (Fin 4)),
      ((RoughDM.ofSet complDistrRel {3}).snd : Set (Fin 4))) = (∅, {3}) := by
  refine complDistrRel_ofSet_coords (fin4_cases ?_ ?_ ?_ ?_) (fin4_cases ?_ ?_ ?_ ?_) <;>
    · simp only [mem_empty_iff_false, mem_singleton_iff]; decide

private lemma complDistrRel_coords_1 :
    (((RoughDM.ofSet complDistrRel {1}).fst : Set (Fin 4)),
      ((RoughDM.ofSet complDistrRel {1}).snd : Set (Fin 4))) = (∅, {0, 1}) := by
  refine complDistrRel_ofSet_coords (fin4_cases ?_ ?_ ?_ ?_) (fin4_cases ?_ ?_ ?_ ?_) <;>
    · simp only [mem_empty_iff_false, mem_insert_iff, mem_singleton_iff]; decide

private lemma complDistrRel_coords_13 :
    (((RoughDM.ofSet complDistrRel {1, 3}).fst : Set (Fin 4)),
      ((RoughDM.ofSet complDistrRel {1, 3}).snd : Set (Fin 4))) = (∅, {0, 1, 3}) := by
  refine complDistrRel_ofSet_coords (fin4_cases ?_ ?_ ?_ ?_) (fin4_cases ?_ ?_ ?_ ?_) <;>
    · simp only [mem_empty_iff_false, mem_insert_iff, mem_singleton_iff]; decide

private lemma complDistrRel_coords_023 :
    (((RoughDM.ofSet complDistrRel {0, 2, 3}).fst : Set (Fin 4)),
      ((RoughDM.ofSet complDistrRel {0, 2, 3}).snd : Set (Fin 4))) = ({2, 3}, univ) := by
  refine complDistrRel_ofSet_coords (fin4_cases ?_ ?_ ?_ ?_) (fin4_cases ?_ ?_ ?_ ?_) <;>
    · simp only [mem_insert_iff, mem_singleton_iff, mem_univ]; decide

private lemma complDistrRel_coords_012 :
    (((RoughDM.ofSet complDistrRel {0, 1, 2}).fst : Set (Fin 4)),
      ((RoughDM.ofSet complDistrRel {0, 1, 2}).snd : Set (Fin 4))) = ({0, 1, 2}, univ) := by
  refine complDistrRel_ofSet_coords (fin4_cases ?_ ?_ ?_ ?_) (fin4_cases ?_ ?_ ?_ ?_) <;>
    · simp only [mem_insert_iff, mem_singleton_iff, mem_univ]; decide

private lemma complDistrRel_coords_02 :
    (((RoughDM.ofSet complDistrRel {0, 2}).fst : Set (Fin 4)),
      ((RoughDM.ofSet complDistrRel {0, 2}).snd : Set (Fin 4))) = ({2}, univ) := by
  refine complDistrRel_ofSet_coords (fin4_cases ?_ ?_ ?_ ?_) (fin4_cases ?_ ?_ ?_ ?_) <;>
    · simp only [mem_insert_iff, mem_singleton_iff, mem_univ]; decide

private lemma complDistrRel_coords_01 :
    (((RoughDM.ofSet complDistrRel {0, 1}).fst : Set (Fin 4)),
      ((RoughDM.ofSet complDistrRel {0, 1}).snd : Set (Fin 4))) = ({0}, {0, 1, 3}) := by
  refine complDistrRel_ofSet_coords (fin4_cases ?_ ?_ ?_ ?_) (fin4_cases ?_ ?_ ?_ ?_) <;>
    · simp only [mem_insert_iff, mem_singleton_iff]; decide

private lemma complDistrRel_coords_2 :
    (((RoughDM.ofSet complDistrRel {2}).fst : Set (Fin 4)),
      ((RoughDM.ofSet complDistrRel {2}).snd : Set (Fin 4))) = ({2}, {1, 2, 3}) := by
  refine complDistrRel_ofSet_coords (fin4_cases ?_ ?_ ?_ ?_) (fin4_cases ?_ ?_ ?_ ?_) <;>
    · simp only [mem_insert_iff, mem_singleton_iff]; decide

/-- The join of `RoughDM.ofSet complDistrRel {3}` (with coordinates `(∅, {3})`) and
`RoughDM.ofSet complDistrRel {1}` (with coordinates `(∅, {0, 1})`) equals
`RoughDM.ofSet complDistrRel {1, 3}` (with coordinates `(∅, {0, 1, 3})`). -/
theorem complDistrRel_sup_singletons :
    (((RoughDM.ofSet complDistrRel {3}).fst : Set (Fin 4)),
        ((RoughDM.ofSet complDistrRel {3}).snd : Set (Fin 4))) = (∅, {3}) ∧
      (((RoughDM.ofSet complDistrRel {1}).fst : Set (Fin 4)),
        ((RoughDM.ofSet complDistrRel {1}).snd : Set (Fin 4))) = (∅, {0, 1}) ∧
      RoughDM.ofSet complDistrRel {3} ⊔ RoughDM.ofSet complDistrRel {1} =
        RoughDM.ofSet complDistrRel {1, 3} ∧
      (((RoughDM.ofSet complDistrRel {1, 3}).fst : Set (Fin 4)),
        ((RoughDM.ofSet complDistrRel {1, 3}).snd : Set (Fin 4))) = (∅, {0, 1, 3}) := by
  let _ := complDistrRel_refl
  have ⟨hf3, hs3⟩ := Prod.mk.inj complDistrRel_coords_3
  have ⟨hf1, hs1⟩ := Prod.mk.inj complDistrRel_coords_1
  have ⟨hf13, hs13⟩ := Prod.mk.inj complDistrRel_coords_13
  refine ⟨complDistrRel_coords_3, complDistrRel_coords_1, ?_, complDistrRel_coords_13⟩
  apply RoughDM.ext <;> apply SetLike.coe_injective
  · rw [RoughDM.fst_sup, LowerApproxSet.coe_sup, hf3, hf1, hf13, union_empty,
      upperApprox_empty, lowerApprox_empty_of_refl]
  · rw [RoughDM.snd_sup, UpperApproxSet.coe_sup, hs3, hs1, hs13]
    ext y; revert y; refine fin4_cases ?_ ?_ ?_ ?_ <;> simp

/-- The meet of `RoughDM.ofSet complDistrRel {0, 2, 3}` (with coordinates `({2, 3}, univ)`) and
`RoughDM.ofSet complDistrRel {0, 1, 2}` (with coordinates `({0, 1, 2}, univ)`) equals
`RoughDM.ofSet complDistrRel {0, 2}` (with coordinates `({2}, univ)`). -/
theorem complDistrRel_inf_sets :
    (((RoughDM.ofSet complDistrRel {0, 2, 3}).fst : Set (Fin 4)),
        ((RoughDM.ofSet complDistrRel {0, 2, 3}).snd : Set (Fin 4))) = ({2, 3}, univ) ∧
      (((RoughDM.ofSet complDistrRel {0, 1, 2}).fst : Set (Fin 4)),
        ((RoughDM.ofSet complDistrRel {0, 1, 2}).snd : Set (Fin 4))) = ({0, 1, 2}, univ) ∧
      RoughDM.ofSet complDistrRel {0, 2, 3} ⊓ RoughDM.ofSet complDistrRel {0, 1, 2} =
        RoughDM.ofSet complDistrRel {0, 2} ∧
      (((RoughDM.ofSet complDistrRel {0, 2}).fst : Set (Fin 4)),
        ((RoughDM.ofSet complDistrRel {0, 2}).snd : Set (Fin 4))) = ({2}, univ) := by
  let _ := complDistrRel_refl
  have ⟨hf023, hs023⟩ := Prod.mk.inj complDistrRel_coords_023
  have ⟨hf012, hs012⟩ := Prod.mk.inj complDistrRel_coords_012
  have ⟨hf02, hs02⟩ := Prod.mk.inj complDistrRel_coords_02
  refine ⟨complDistrRel_coords_023, complDistrRel_coords_012, ?_, complDistrRel_coords_02⟩
  apply RoughDM.ext <;> apply SetLike.coe_injective
  · rw [RoughDM.fst_inf, LowerApproxSet.coe_inf, hf023, hf012, hf02]
    ext y; revert y; refine fin4_cases ?_ ?_ ?_ ?_ <;> simp
  · rw [RoughDM.snd_inf, UpperApproxSet.coe_inf, hs023, hs012, hs02,
      inter_univ, lowerApprox_univ, upperApprox_univ_of_refl]

/-- The De Morgan complement `dmInv` of `RoughDM.ofSet complDistrRel {1, 3}` equals
`RoughDM.ofSet complDistrRel {0, 2}` (with coordinates `({2}, univ)`). -/
theorem complDistrRel_dmInv_set :
    (RoughDM.ofSet complDistrRel {1, 3}).dmInv = RoughDM.ofSet complDistrRel {0, 2} ∧
      (((RoughDM.ofSet complDistrRel {1, 3}).dmInv.fst : Set (Fin 4)),
        ((RoughDM.ofSet complDistrRel {1, 3}).dmInv.snd : Set (Fin 4))) = ({2}, univ) := by
  have ⟨hf13, hs13⟩ := Prod.mk.inj complDistrRel_coords_13
  have ⟨hf02, hs02⟩ := Prod.mk.inj complDistrRel_coords_02
  have heq : (RoughDM.ofSet complDistrRel {1, 3}).dmInv = RoughDM.ofSet complDistrRel {0, 2} := by
    apply RoughDM.ext <;> apply SetLike.coe_injective
    · rw [RoughDM.fst_dmInv, hs13, hf02]
      ext y; revert y; refine fin4_cases ?_ ?_ ?_ ?_ <;> simp
    · rw [RoughDM.snd_dmInv, hf13, hs02, compl_empty]
  exact ⟨heq, by rw [heq]; exact complDistrRel_coords_02⟩

private lemma complDistrRel_upperApproxSet_completeSupIrred_iff (x : Fin 4) :
    CompleteSupIrred (UpperApproxSet.ofSet complDistrRel {x}) ↔ x = 1 ∨ x = 2 ∨ x = 3 := by
  obtain ⟨minUp⟩ := complDistrRel_isSupSpatial_and_completelyDistrib.2.2
  let _ : Order.Frame (UpperApproxSet complDistrRel) :=
    Order.Frame.ofMinimalAxioms minUp.toCompleteDistribLattice.toFrame
  rw [← completeSupPrime_iff_completeSupIrred, completeSupPrime_relNbh_flip_iff_nonempty_nbhdCore]
  have hflip := complDistrRel_nbhdCore_flip_eq
  revert x
  refine fin4_cases ?_ ?_ ?_ ?_
  · rw [hflip.1]; simp
  · rw [hflip.2.1]; simp
  · rw [hflip.2.2.1]; simp
  · rw [hflip.2.2.2]; simp

private lemma complDistrRel_upperApproxSet_flip_completeSupIrred_iff (x : Fin 4) :
    CompleteSupIrred (UpperApproxSet.ofSet (flip complDistrRel) {x}) ↔
      x = 0 ∨ x = 2 ∨ x = 3 := by
  obtain ⟨minFlip⟩ := complDistrRel_isSupSpatial_and_completelyDistrib.1.2
  let _ : Order.Frame (UpperApproxSet (flip complDistrRel)) :=
    Order.Frame.ofMinimalAxioms minFlip.toCompleteDistribLattice.toFrame
  rw [← completeSupPrime_iff_completeSupIrred, completeSupPrime_relNbh_iff_nonempty_nbhdCore]
  have hcore := complDistrRel_nbhdCore_eq
  revert x
  refine fin4_cases ?_ ?_ ?_ ?_
  · rw [hcore.1]; simp
  · rw [hcore.2.1]; simp
  · rw [hcore.2.2.1]; simp
  · rw [hcore.2.2.2]; simp

/-- The negative join-irreducibles `J^-` of `RoughDM complDistrRel` are
`RoughDM.ofSet complDistrRel {3}` and `RoughDM.ofSet complDistrRel {1}` (i.e., `(∅, {3})` and
`(∅, {0, 1})`). -/
theorem complDistrRel_kleeneIrredNeg_eq :
    @Order.kleeneIrredNeg (RoughDM complDistrRel)
        (@RoughDM.completeKleeneLatticeOfCompletelyDistrib _ complDistrRel complDistrRel_refl
          complDistrRel_completelyDistrib) =
      {RoughDM.ofSet complDistrRel {3}, RoughDM.ofSet complDistrRel {1}} := by
  let _ := complDistrRel_refl
  rw [kleeneIrredNeg_roughDM_eq]
  ext p
  simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨x, ⟨hxIrr, hxNs⟩, rfl⟩
    rw [complDistrRel_upperApproxSet_completeSupIrred_iff] at hxIrr
    rcases hxIrr with rfl | rfl | rfl
    · exact Or.inr rfl
    · exact False.elim (hxNs (by rw [singletonSet_complDistrRel]; rfl))
    · exact Or.inl rfl
  · rintro (rfl | rfl)
    · refine ⟨3, ⟨(complDistrRel_upperApproxSet_completeSupIrred_iff 3).mpr (Or.inr (Or.inr rfl)),
        by rw [singletonSet_complDistrRel]; simp⟩, rfl⟩
    · refine ⟨1, ⟨(complDistrRel_upperApproxSet_completeSupIrred_iff 1).mpr (Or.inl rfl),
        by rw [singletonSet_complDistrRel]; simp⟩, rfl⟩

/-- The self-dual join-irreducibles `J^0` of `RoughDM complDistrRel` consist solely of
`RoughDM.ofSet complDistrRel {2}` (i.e., `({2}, {1, 2, 3})`). -/
theorem complDistrRel_kleeneIrredZero_eq :
    @Order.kleeneIrredZero (RoughDM complDistrRel)
        (@RoughDM.completeKleeneLatticeOfCompletelyDistrib _ complDistrRel complDistrRel_refl
          complDistrRel_completelyDistrib) =
      {RoughDM.ofSet complDistrRel {2}} := by
  let _ := complDistrRel_refl
  rw [kleeneIrredZero_roughDM_eq, singletonSet_complDistrRel]
  ext p
  simp

/-- The positive join-irreducibles `J^+` of `RoughDM complDistrRel` are
`RoughDM.ofSet complDistrRel {0, 2, 3}` and `RoughDM.ofSet complDistrRel {0, 1}` (i.e.,
`({2, 3}, univ)` and `({0}, {0, 1, 3})`). -/
theorem complDistrRel_kleeneIrredPos_eq :
    @Order.kleeneIrredPos (RoughDM complDistrRel)
        (@RoughDM.completeKleeneLatticeOfCompletelyDistrib _ complDistrRel complDistrRel_refl
          complDistrRel_completelyDistrib) =
      {RoughDM.ofSet complDistrRel {0, 2, 3}, RoughDM.ofSet complDistrRel {0, 1}} := by
  let _ := complDistrRel_refl
  rw [kleeneIrredPos_roughDM_eq]
  have h3eq : upperApprox (flip complDistrRel) {3} = {0, 2, 3} := by
    rw [upperApprox_flip_singleton, relNbh_complDistrRel_3]
  have h0eq : upperApprox (flip complDistrRel) {0} = {0, 1} := by
    rw [upperApprox_flip_singleton, relNbh_complDistrRel_0]
  ext p
  simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨x, ⟨hxIrr, hxNs⟩, rfl⟩
    rw [complDistrRel_upperApproxSet_flip_completeSupIrred_iff] at hxIrr
    rcases hxIrr with rfl | rfl | rfl
    · exact Or.inr (by rw [h0eq])
    · exact False.elim (hxNs (by rw [singletonSet_complDistrRel]; rfl))
    · exact Or.inl (by rw [h3eq])
  · rintro (rfl | rfl)
    · refine ⟨3, ⟨(complDistrRel_upperApproxSet_flip_completeSupIrred_iff 3).mpr
        (Or.inr (Or.inr rfl)), by rw [singletonSet_complDistrRel]; simp⟩, ?_⟩
      rw [h3eq]
    · refine ⟨0, ⟨(complDistrRel_upperApproxSet_flip_completeSupIrred_iff 0).mpr (Or.inl rfl),
        by rw [singletonSet_complDistrRel]; simp⟩, ?_⟩
      rw [h0eq]

/-- Explicit values of Monteiro's map `Order.deMorganDualIrred` on
`RoughDM.ofSet complDistrRel {3}`, `{1}`, and `{2}` together with their coordinate pairs. -/
theorem complDistrRel_deMorganDualIrred_eq :
    let _ := (@RoughDM.completeKleeneLatticeOfCompletelyDistrib _ complDistrRel
      complDistrRel_refl complDistrRel_completelyDistrib).toCompleteDeMorganAlgebra
    (Order.deMorganDualIrred (RoughDM.ofSet complDistrRel {3}) =
        RoughDM.ofSet complDistrRel {0, 2, 3} ∧
      (((Order.deMorganDualIrred (RoughDM.ofSet complDistrRel {3})).fst : Set (Fin 4)),
        ((Order.deMorganDualIrred (RoughDM.ofSet complDistrRel {3})).snd : Set (Fin 4))) =
          ({2, 3}, univ)) ∧
    (Order.deMorganDualIrred (RoughDM.ofSet complDistrRel {1}) =
        RoughDM.ofSet complDistrRel {0, 1} ∧
      (((Order.deMorganDualIrred (RoughDM.ofSet complDistrRel {1})).fst : Set (Fin 4)),
        ((Order.deMorganDualIrred (RoughDM.ofSet complDistrRel {1})).snd : Set (Fin 4))) =
          ({0}, {0, 1, 3})) ∧
    (Order.deMorganDualIrred (RoughDM.ofSet complDistrRel {2}) =
        RoughDM.ofSet complDistrRel {2} ∧
      (((Order.deMorganDualIrred (RoughDM.ofSet complDistrRel {2})).fst : Set (Fin 4)),
        ((Order.deMorganDualIrred (RoughDM.ofSet complDistrRel {2})).snd : Set (Fin 4))) =
          ({2}, {1, 2, 3})) := by
  let _ := complDistrRel_refl
  let K := RoughDM.completeKleeneLatticeOfCompletelyDistrib complDistrRel
    complDistrRel_completelyDistrib
  have h3Neg : RoughDM.ofSet complDistrRel {3} ∈ @Order.kleeneIrredNeg _ K := by
    rw [complDistrRel_kleeneIrredNeg_eq]; exact Or.inl rfl
  have h1Neg : RoughDM.ofSet complDistrRel {1} ∈ @Order.kleeneIrredNeg _ K := by
    rw [complDistrRel_kleeneIrredNeg_eq]; exact Or.inr rfl
  have h2Zero : RoughDM.ofSet complDistrRel {2} ∈ @Order.kleeneIrredZero _ K := by
    rw [complDistrRel_kleeneIrredZero_eq]; rfl
  have h3Core : (3 : Fin 4) ∈ nbhdCore (flip complDistrRel) 3 := by
    rw [complDistrRel_nbhdCore_flip_eq.2.2.2]; rfl
  have h0Core : (0 : Fin 4) ∈ nbhdCore (flip complDistrRel) 1 := by
    rw [complDistrRel_nbhdCore_flip_eq.2.1]; rfl
  have hg3 : @Order.deMorganDualIrred _ K.toCompleteDeMorganAlgebra
      (RoughDM.ofSet complDistrRel {3}) = RoughDM.ofSet complDistrRel {0, 2, 3} := by
    have h := (deMorganDualIrred_ofSet_singleton_eq complDistrRel_completelyDistrib h3Neg h3Core).1
    rwa [upperApprox_flip_singleton, relNbh_complDistrRel_3] at h
  have hg1 : @Order.deMorganDualIrred _ K.toCompleteDeMorganAlgebra
      (RoughDM.ofSet complDistrRel {1}) = RoughDM.ofSet complDistrRel {0, 1} := by
    have h := (deMorganDualIrred_ofSet_singleton_eq complDistrRel_completelyDistrib h1Neg h0Core).1
    rwa [upperApprox_flip_singleton, relNbh_complDistrRel_0] at h
  have hg2 : @Order.deMorganDualIrred _ K.toCompleteDeMorganAlgebra
      (RoughDM.ofSet complDistrRel {2}) = RoughDM.ofSet complDistrRel {2} :=
    (@Order.mem_kleeneIrredZero_iff _ K _ |>.mp h2Zero).2.symm
  refine ⟨⟨hg3, ?_⟩, ⟨hg1, ?_⟩, ⟨hg2, ?_⟩⟩
  · rw [hg3]; exact complDistrRel_coords_023
  · rw [hg1]; exact complDistrRel_coords_01
  · rw [hg2]; exact complDistrRel_coords_2

/-- `RoughDM complDistrRel` does not satisfy `QuasiNelsonAlgebra.IsNelson`. -/
theorem complDistrRel_not_isNelson :
    ¬ @QuasiNelsonAlgebra.IsNelson (RoughDM complDistrRel)
      (@RoughDM.quasiNelsonAlgebraOfCompletelyDistrib _ complDistrRel complDistrRel_refl
        complDistrRel_completelyDistrib) := by
  let _ := complDistrRel_refl
  let _ := complDistrRel_isSupSpatial
  rw [isNelson_roughDM_iff]
  intro hCond
  have h3ns : (3 : Fin 4) ∉ singletonSet complDistrRel := by rw [singletonSet_complDistrRel]; simp
  have h1ns : (1 : Fin 4) ∉ singletonSet complDistrRel := by rw [singletonSet_complDistrRel]; simp
  have h3irr : CompleteSupIrred (UpperApproxSet.ofSet complDistrRel {3}) :=
    (complDistrRel_upperApproxSet_completeSupIrred_iff 3).mpr (Or.inr (Or.inr rfl))
  have h1irr : CompleteSupIrred (UpperApproxSet.ofSet complDistrRel {1}) :=
    (complDistrRel_upperApproxSet_completeSupIrred_iff 1).mpr (Or.inl rfl)
  have h30 : UpperApproxSet.ofSet complDistrRel {3} ≤ UpperApproxSet.ofSet complDistrRel {0} := by
    rw [UpperApproxSet.le_iff_subset, UpperApproxSet.coe_ofSet, UpperApproxSet.coe_ofSet,
      upperApprox_singleton, upperApprox_singleton, relNbh_flip_complDistrRel_3,
      relNbh_flip_complDistrRel_0]
    rintro y rfl; exact Or.inr (Or.inr rfl)
  have h10 : UpperApproxSet.ofSet complDistrRel {1} ≤ UpperApproxSet.ofSet complDistrRel {0} := by
    rw [UpperApproxSet.le_iff_subset, UpperApproxSet.coe_ofSet, UpperApproxSet.coe_ofSet,
      upperApprox_singleton, upperApprox_singleton, relNbh_flip_complDistrRel_1,
      relNbh_flip_complDistrRel_0]
    rintro y (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  obtain ⟨z, hzirr, h3z, h1z⟩ := hCond h3ns h1ns h3irr h1irr h30 h10
  rw [complDistrRel_upperApproxSet_completeSupIrred_iff] at hzirr
  rw [UpperApproxSet.le_iff_subset, UpperApproxSet.coe_ofSet, UpperApproxSet.coe_ofSet,
    upperApprox_singleton, upperApprox_singleton, relNbh_flip_complDistrRel_3] at h3z
  rw [UpperApproxSet.le_iff_subset, UpperApproxSet.coe_ofSet, UpperApproxSet.coe_ofSet,
    upperApprox_singleton, upperApprox_singleton, relNbh_flip_complDistrRel_1] at h1z
  rcases hzirr with rfl | rfl | rfl
  · have h3mem : (3 : Fin 4) ∈ relNbh (flip complDistrRel) 1 := h3z rfl
    rw [relNbh_flip_complDistrRel_1] at h3mem
    simp at h3mem
  · have h0mem : (0 : Fin 4) ∈ relNbh (flip complDistrRel) 2 := h1z (Or.inl rfl)
    rw [relNbh_flip_complDistrRel_2] at h0mem
    simp at h0mem
  · have h0mem : (0 : Fin 4) ∈ relNbh (flip complDistrRel) 3 := h1z (Or.inl rfl)
    rw [relNbh_flip_complDistrRel_3] at h0mem
    simp at h0mem

/-- `RoughDM complDistrRel` admits no `WeakImpNelsonAlgebra` structure extending its canonical
`KleeneLattice`. -/
theorem complDistrRel_not_exists_nelsonAlgebra :
    ¬ ∃ N : WeakImpNelsonAlgebra (RoughDM complDistrRel),
      N.toKleeneLattice =
        (@RoughDM.completeKleeneLatticeOfCompletelyDistrib _ complDistrRel complDistrRel_refl
          complDistrRel_completelyDistrib).toKleeneLattice := by
  let _ := complDistrRel_refl
  rw [← isNelson_roughDM_iff_exists_nelsonAlgebra complDistrRel complDistrRel_completelyDistrib]
  exact complDistrRel_not_isNelson

end ExamplesAndCorollaries

section CoreAndQuasiorderResults

private lemma isSupSpatial_and_completelyDistrib_of_nonempty_nbhdCore {U : Type*}
    (R : U → U → Prop) (hR : ∀ x : U, (nbhdCore R x).Nonempty)
    (hFlip : ∀ x : U, (nbhdCore (flip R) x).Nonempty) :
    Order.IsSupSpatial (RoughDM R) ∧
      Nonempty (CompletelyDistribLattice.MinimalAxioms (RoughDM R)) := by
  rw [isSupSpatial_and_completelyDistrib_roughDM_iff]
  constructor <;> intro x
  · refine subset_antisymm ?_ (iUnion₂_subset fun _ hy ↦ hy.1)
    exact fun _ hz ↦ mem_iUnion₂.mpr ⟨x, ⟨Subset.rfl, hR x⟩, hz⟩
  · refine subset_antisymm ?_ (iUnion₂_subset fun _ hy ↦ hy.1)
    exact fun _ hz ↦ mem_iUnion₂.mpr ⟨x, ⟨Subset.rfl, hFlip x⟩, hz⟩

/-- If `R` is reflexive and `nbhdCore R x` and `nbhdCore (flip R) x` are nonempty for every
`x : U`, then `RoughDM R` is completely distributive, spatial, and satisfies
`QuasiNelsonAlgebra.IsNelson`. -/
theorem isNelson_roughDM_of_nonempty_nbhdCore {U : Type*} (R : U → U → Prop) [Std.Refl R]
    (hR : ∀ x : U, (nbhdCore R x).Nonempty)
    (hFlip : ∀ x : U, (nbhdCore (flip R) x).Nonempty) :
    ∃ (hCD : CompletelyDistribLattice.MinimalAxioms (RoughDM R))
      (_ : Order.IsSupSpatial (RoughDM R)),
      @QuasiNelsonAlgebra.IsNelson (RoughDM R)
        (RoughDM.quasiNelsonAlgebraOfCompletelyDistrib R hCD) := by
  obtain ⟨hSp, ⟨hCD⟩⟩ := isSupSpatial_and_completelyDistrib_of_nonempty_nbhdCore R hR hFlip
  refine ⟨hCD, hSp, ?_⟩
  rw [isNelson_roughDM_iff]
  intro x y u _ _ _ _ hxu hyu
  refine ⟨u, ?_, hxu, hyu⟩
  exact ((completeSupPrime_relNbh_flip_iff_nonempty_nbhdCore R u).mpr (hFlip u)).completeSupIrred

/-- If `R` is reflexive and `nbhdCore R x` and `nbhdCore (flip R) x` are nonempty for every
`x : U`, then `RoughDM R` admits a `WeakImpNelsonAlgebra` structure. -/
theorem nonempty_nelsonAlgebra_roughDM_of_nonempty_nbhdCore {U : Type*} (R : U → U → Prop)
    [Std.Refl R] (hR : ∀ x : U, (nbhdCore R x).Nonempty)
    (hFlip : ∀ x : U, (nbhdCore (flip R) x).Nonempty) :
    Nonempty (WeakImpNelsonAlgebra (RoughDM R)) := by
  obtain ⟨hCD, _, hN⟩ := isNelson_roughDM_of_nonempty_nbhdCore R hR hFlip
  let _ := RoughDM.quasiNelsonAlgebraOfCompletelyDistrib R hCD
  exact ⟨QuasiNelsonAlgebra.toWeakImpNelsonAlgebra hN⟩

/-- For a quasiorder `R`, `relNbh R y ⊆ relNbh R x` if and only if `R x y`. -/
theorem relNbh_subset_iff_of_quasiorder {U : Type*} (R : U → U → Prop) [Std.Refl R]
    [IsTrans U R] (x y : U) : relNbh R y ⊆ relNbh R x ↔ R x y :=
  ⟨fun h ↦ h (mem_relNbh_self R y), fun hxy _ hyz ↦ trans_of R hxy hyz⟩

/-- For a quasiorder `R`, `nbhdCore R x = {w : U | R x w ∧ R w x}`. -/
theorem nbhdCore_eq_of_quasiorder {U : Type*} (R : U → U → Prop) [Std.Refl R] [IsTrans U R]
    (x : U) : nbhdCore R x = {w : U | R x w ∧ R w x} := by
  ext w
  simp only [mem_nbhdCore, mem_ofPred_eq]
  constructor
  · intro hw
    refine ⟨hw.1, ?_⟩
    exact (relNbh_subset_iff_of_quasiorder R w x).mp (relNbh_subset_of_mem_nbhdCore_of_refl hw)
  · rintro ⟨hxw, hwx⟩
    refine ⟨hxw, fun y hyw ↦ ?_⟩
    rw [relNbh_subset_iff_of_quasiorder]
    exact trans_of R hyw hwx

/-- For a quasiorder `R`, `nbhdCore R x` is nonempty for every `x : U` (witnessed by `x`). -/
theorem nonempty_nbhdCore_of_quasiorder {U : Type*} (R : U → U → Prop) [Std.Refl R]
    [IsTrans U R] (x : U) : (nbhdCore R x).Nonempty := by
  refine ⟨x, ?_⟩
  rw [nbhdCore_eq_of_quasiorder]
  exact ⟨refl_of R x, refl_of R x⟩

/-- Every quasiorder `R` on `U` induces a completely distributive, spatial `RoughDM R`
satisfying `QuasiNelsonAlgebra.IsNelson`. -/
theorem isNelson_roughDM_of_quasiorder {U : Type*} (R : U → U → Prop) [Std.Refl R]
    [IsTrans U R] :
    ∃ (hCD : CompletelyDistribLattice.MinimalAxioms (RoughDM R))
      (_ : Order.IsSupSpatial (RoughDM R)),
      @QuasiNelsonAlgebra.IsNelson (RoughDM R)
        (RoughDM.quasiNelsonAlgebraOfCompletelyDistrib R hCD) := by
  let _ : Std.Refl (flip R) := refl_flip
  let _ : IsTrans U (flip R) := ⟨fun _ _ _ h₁ h₂ ↦ trans_of R h₂ h₁⟩
  exact isNelson_roughDM_of_nonempty_nbhdCore R (nonempty_nbhdCore_of_quasiorder R)
    (nonempty_nbhdCore_of_quasiorder (flip R))

/-- Every quasiorder `R` on `U` induces a `WeakImpNelsonAlgebra` structure on `RoughDM R`. -/
theorem nonempty_nelsonAlgebra_roughDM_of_quasiorder {U : Type*} (R : U → U → Prop) [Std.Refl R]
    [IsTrans U R] : Nonempty (WeakImpNelsonAlgebra (RoughDM R)) := by
  obtain ⟨hCD, _, hN⟩ := isNelson_roughDM_of_quasiorder R
  let _ := RoughDM.quasiNelsonAlgebraOfCompletelyDistrib R hCD
  exact ⟨QuasiNelsonAlgebra.toWeakImpNelsonAlgebra hN⟩

/-- For any binary relation `R` on `U`, `RoughDM (flip R)` is completely distributive if and only
if `RoughDM R` is completely distributive. -/
theorem roughDM_flip_completelyDistrib_iff {U : Type*} (R : U → U → Prop) :
    Nonempty (CompletelyDistribLattice.MinimalAxioms (RoughDM (flip R))) ↔
      Nonempty (CompletelyDistribLattice.MinimalAxioms (RoughDM R)) :=
  (roughDM_completelyDistrib_iff_upperApproxSet (flip R)).trans
    (roughDM_completelyDistrib_iff_upperApproxSet_flip R).symm

/-- For any binary relation `R` on `U`, `RoughDM (flip R)` is join-irreducibly spatial if and
only if `RoughDM R` is join-irreducibly spatial. -/
theorem roughDM_flip_isSupSpatial_iff {U : Type*} (R : U → U → Prop) :
    Order.IsSupSpatial (RoughDM (flip R)) ↔ Order.IsSupSpatial (RoughDM R) := by
  rw [isSupSpatial_roughDM_iff, isSupSpatial_roughDM_iff, and_comm]
  rfl

/-- If `R` is reflexive and `nbhdCore R x` and `nbhdCore (flip R) x` are nonempty for every
`x : U`, then both `RoughDM R` and `RoughDM (flip R)` are completely distributive, spatial, and
satisfy `QuasiNelsonAlgebra.IsNelson`. -/
theorem isNelson_roughDM_and_flip_of_nonempty_nbhdCore {U : Type*} (R : U → U → Prop)
    [Std.Refl R] (hR : ∀ x : U, (nbhdCore R x).Nonempty)
    (hFlip : ∀ x : U, (nbhdCore (flip R) x).Nonempty) :
    (∃ (hCD : CompletelyDistribLattice.MinimalAxioms (RoughDM R))
        (_ : Order.IsSupSpatial (RoughDM R)),
        @QuasiNelsonAlgebra.IsNelson (RoughDM R)
          (RoughDM.quasiNelsonAlgebraOfCompletelyDistrib R hCD)) ∧
      (∃ (hCD' : CompletelyDistribLattice.MinimalAxioms (RoughDM (flip R)))
        (_ : Order.IsSupSpatial (RoughDM (flip R))),
        @QuasiNelsonAlgebra.IsNelson (RoughDM (flip R))
          (@RoughDM.quasiNelsonAlgebraOfCompletelyDistrib U (flip R) refl_flip hCD')) := by
  let _ : Std.Refl (flip R) := refl_flip
  exact ⟨isNelson_roughDM_of_nonempty_nbhdCore R hR hFlip,
    isNelson_roughDM_of_nonempty_nbhdCore (flip R) hFlip hR⟩

/-- If `R` is reflexive and `nbhdCore R x` and `nbhdCore (flip R) x` are nonempty for every
`x : U`, then both `RoughDM R` and `RoughDM (flip R)` admit `WeakImpNelsonAlgebra` structures. -/
theorem nonempty_nelsonAlgebra_roughDM_and_flip_of_nonempty_nbhdCore {U : Type*}
    (R : U → U → Prop) [Std.Refl R] (hR : ∀ x : U, (nbhdCore R x).Nonempty)
    (hFlip : ∀ x : U, (nbhdCore (flip R) x).Nonempty) :
    Nonempty (WeakImpNelsonAlgebra (RoughDM R)) ∧
      Nonempty (WeakImpNelsonAlgebra (RoughDM (flip R))) := by
  let _ : Std.Refl (flip R) := refl_flip
  exact ⟨nonempty_nelsonAlgebra_roughDM_of_nonempty_nbhdCore R hR hFlip,
    nonempty_nelsonAlgebra_roughDM_of_nonempty_nbhdCore (flip R) hFlip hR⟩

end CoreAndQuasiorderResults

end RoughSet

end Papers.arxiv_2412_10863
